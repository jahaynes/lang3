// Runs a lang3 program compiled to WebAssembly, in Node or a browser.
//
//     import { main } from "./main.mjs"
//     const result = await main()
//
// gives main's result, an Int, as a BigInt, or throws an L3Error with the
// message a failing program gives. Foreign functions are given by module:
//
//     foreign greet : (Bytes, Int) ->IO Bytes      in Main
//
//     await main({ Main: { greet: (name, n) => new TextDecoder().decode(name).repeat(Number(n)) } })
//
// Bytes are a Uint8Array of their own, and a function can give back a
// Uint8Array or a string, which is given as its UTF-8. An Int or a Word is a
// BigInt, a Bool is a boolean, and () is undefined. These replace Core's own,
// which are here.

export class L3Error extends Error {}

const isNode = typeof process !== "undefined" && process.versions?.node !== undefined
const fs = isNode ? await import("node:fs") : undefined
const encoder = new TextEncoder()
const decoder = new TextDecoder()

// The program is the runtime, then its modules, each after those it imports.
export async function load(program, host = {}) {
    const [runtimeWasm, ...unitWasms] = await compiled(program)
    const heap = new Heap()
    const fail = p => { throw new L3Error(heap.text(p)) }

    const runtime = (await WebAssembly.instantiate(runtimeWasm, { lang3: { fail } })).exports
    heap.exports = runtime
    const core = coreHost(heap, runtime)
    const units = {}
    const values = {}
    let main

    for (const module of unitWasms) {
        const imports = { lang3: { fail, alloc: runtime.alloc, strcmp: runtime.strcmp, memory: runtime.memory } }

        const [hosts] = WebAssembly.Module.customSections(module, "lang3.hosts")
        for (const f of JSON.parse(decoder.decode(hosts))) {
            const given = host[f.module]?.[f.name]
            const impl = given !== undefined ? marshalled(heap, f, given) : core[f.module]?.[f.name]
            if (impl === undefined)
                throw new Error(`foreign function ${f.module}.${f.name} has no implementation`)
            ;(imports[f.module] ??= {})[f.name] = impl
        }

        const [layout] = WebAssembly.Module.customSections(module, "lang3.layout")
        const { name, memory, tables } = JSON.parse(decoder.decode(layout))
        imports.lang3.memory_base = Number(runtime.alloc(BigInt(memory)))
        for (const { module: from, name: field, kind } of WebAssembly.Module.imports(module)) {
            if (kind === "table") {
                const arity = field.slice("table_".length)
                imports.lang3[field] = runtime[field]
                imports.lang3[`table_base_${arity}`] = runtime[field].grow(tables[arity] ?? 0)
            } else if (from === "lang3.values")
                (imports[from] ??= {})[field] = values[field] ??= cell(runtime)
            else if (from.startsWith("l3:"))
                (imports[from] ??= {})[field] = units[from.slice("l3:".length)][field]
        }

        const unit = (await WebAssembly.instantiate(module, imports)).exports
        units[name] = unit
        main = unit.main ?? main
    }

    return { main: () => main() }
}

// Where a top-level value is kept once it's evaluated: zeroed, as it isn't
// yet.
function cell(runtime) {
    const at = Number(runtime.alloc(16n))
    new BigInt64Array(runtime.memory.buffer, at, 2).fill(0n)
    return at
}

// Run by node, exits with main's result, as a native program does: one past
// what an exit status can hold, negative ones too, is 255.
export async function runIfMain(moduleUrl, program) {
    if (!isNode || process.argv[1] === undefined)
        return
    const { pathToFileURL } = await import("node:url")
    if (pathToFileURL(fs.realpathSync(process.argv[1])).href !== moduleUrl)
        return
    try {
        const result = await (await load(program)).main()
        process.exitCode = result >= 0n && result <= 255n ? Number(result) : 255
    } catch (e) {
        if (!(e instanceof L3Error || e instanceof RangeError || e instanceof WebAssembly.RuntimeError))
            throw e
        fs.writeSync(2, `${e.message}\n`)
        process.exitCode = 1
    }
}

// Each run of a program has its own instances, and memory, but the modules
// are fetched and compiled once.
const compiledPrograms = new WeakMap()

function compiled(program) {
    if (!compiledPrograms.has(program)) {
        const modules = Promise.all(program.map(async p => WebAssembly.compile(await read(p))))
        compiledPrograms.set(program, modules)
        modules.catch(() => compiledPrograms.delete(program))
    }
    return compiledPrograms.get(program)
}

async function read(program) {
    if (program instanceof URL && program.protocol === "file:")
        return fs.promises.readFile(program)
    if (program instanceof URL || typeof program === "string")
        return (await fetch(program)).arrayBuffer()
    return program
}

// The program's memory, where Bytes are their length, then the bytes.
class Heap {
    bytes(p) {
        const at = Number(p)
        const length = Number(new DataView(this.exports.memory.buffer).getBigInt64(at, true))
        return new Uint8Array(this.exports.memory.buffer, at + 8, length)
    }

    text(p) {
        return decoder.decode(this.bytes(p))
    }

    store(bytes) {
        const p = this.exports.alloc(BigInt(8 + bytes.length + 7 & ~7))
        const at = Number(p)
        new DataView(this.exports.memory.buffer).setBigInt64(at, BigInt(bytes.length), true)
        new Uint8Array(this.exports.memory.buffer, at + 8, bytes.length).set(bytes)
        return p
    }
}

function marshalled(heap, f, impl) {
    const param = {
        Bytes:  p => heap.bytes(p).slice(),
        Int:    n => n,
        Word:   n => BigInt.asUintN(64, n),
        Bool:   b => b !== 0n,
        Unit:   () => undefined,
    }
    const result = {
        Bytes:  s => heap.store(typeof s === "string" ? encoder.encode(s) : s),
        Int:    n => inRange(BigInt(n), -(2n ** 63n), 2n ** 63n),
        Word:   n => inRange(BigInt(n), 0n, 2n ** 64n),
        Bool:   b => b ? 1n : 0n,
        Unit:   () => undefined,
    }
    const inRange = (n, low, high) => {
        if (n < low || n >= high)
            throw new RangeError(`${f.module}.${f.name} gave ${n}, which isn't a${f.result === "Int" ? "n Int" : " Word"}`)
        return n
    }
    return (...args) => result[f.result](impl(...args.map((a, k) => param[f.params[k]](a))))
}

function coreHost(heap, runtime) {
    return {
        "Core.IO": {
            putLine: p => {
                output.write(heap.bytes(p))
                output.write(newline)
            },
            isEOF: () => input.atEnd() ? 1n : 0n,
            readLine: () => {
                if (input.atEnd())
                    throw new L3Error("end of input")
                return heap.store(input.line())
            },
        },
        // In the runtime, as a call out to JS for each byte would be slow.
        "Core.Bytes": {
            append: runtime.bytes_append,
            length: runtime.bytes_length,
            byteAt: runtime.bytes_byteAt,
            copyRange: runtime.bytes_copyRange,
            toLinear: p => runtime.bytes_copyRange(p, 0n, runtime.bytes_length(p)),
            release: () => undefined,
        },
        "Core.Word": {
            toWord: n => n,
            toInt: n => {
                if (n < 0n)
                    throw new L3Error("Int overflow")
                return n
            },
        },
        // Nothing is freed here yet: every arena is the one heap.
        "Core.Allocator": {
            arenaNew: () => 0n,
            arenaEnter: () => 0n,
            arenaLeave: () => undefined,
            arenaFree: () => undefined,
            bytesHeld: () => -1n,
            linearHeld: () => -1n,
        },
        "Core.Error": {
            fail: p => { throw new L3Error(heap.text(p)) },
        },
    }
}

const newline = encoder.encode("\n")

const output = isNode
    ? { write: bytes => { for (let k = 0; k < bytes.length; k += fs.writeSync(1, bytes, k)); } }
    : { line: [], write(bytes) {
            if (bytes === newline) {
                console.log(decoder.decode(new Uint8Array(this.line.flatMap(b => [...b]))))
                this.line = []
            } else
                this.line.push(bytes.slice())
        } }

// Standard input, read as it's needed. A browser has none.
const input = {
    buffer: new Uint8Array(0),
    ended: !isNode,

    fill() {
        const chunk = new Uint8Array(65536)
        for (;;) {
            try {
                const n = fs.readSync(0, chunk, 0, chunk.length, null)
                if (n === 0)
                    this.ended = true
                else
                    this.buffer = concat(this.buffer, chunk.subarray(0, n))
                return
            } catch (e) {
                if (e.code === "EOF") {
                    this.ended = true
                    return
                }
                if (e.code !== "EAGAIN")
                    throw e
            }
        }
    },

    atEnd() {
        if (this.buffer.length === 0 && !this.ended)
            this.fill()
        return this.buffer.length === 0
    },

    // A last line doesn't need a newline.
    line() {
        let end
        while ((end = this.buffer.indexOf(10)) < 0 && !this.ended)
            this.fill()
        const line = this.buffer.subarray(0, end < 0 ? this.buffer.length : end)
        this.buffer = this.buffer.subarray(end < 0 ? this.buffer.length : end + 1)
        return line
    },
}

function concat(a, b) {
    const c = new Uint8Array(a.length + b.length)
    c.set(a)
    c.set(b, a.length)
    return c
}
