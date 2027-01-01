#!/usr/bin/env python3
"""loops.py FIRSTSEED COUNT: makes COUNT programs, each of random loops that take their state
apart, and says where one gives something else, or leaves linear cells, with
Optimisation.LoopState than without. Fuzz and Linear hardly ever make such a loop.

Freed memory is overwritten, as they're built with --debug. Needs l3c in L3C, and
LANG3_STDLIB. Programs are left in $TMPDIR/l3loops."""
import os, random, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

HEAD = """import Core.Int qualified as I
import Core.Allocator qualified as A (linearHeld)
data Box = One Int | Two Int Int | In Int (Int, Int)
linear data Lin = End Int | Pair Int Int | Wrap Int Lin | Both Lin Int Lin

sumP : (Int, (Int, Int)) -> Int
sumP _ p = case p of
    (a, b) -> a * 3 + b
sumN : (Int, (Int, (Int, Int))) -> Int
sumN _ p = case p of
    (a, q) -> a * 5 + sumP 0 q
sumB : Box -> Int
sumB p = case p of
    One a -> a
    Two a b -> a * 7 + b
    In a q -> a * 11 + sumP 0 q
sumL : Lin -> Int
sumL l = open l of
    End a -> a
    Pair a b -> a * 13 + b
    Wrap a m -> a * 17 + sumL m
    Both m a n -> sumL m + a * 19 + sumL n
lookL : view Lin -> Int
lookL l = view l of
    End a -> a
    Pair a b -> a - b
    Wrap a m -> a - lookL m
    Both m a n -> lookL m + a - lookL n
"""
# Each type's patterns, as a constructor and its fields' types.
CONS = {"(Int, Int)": [("(%s, %s)", ["Int", "Int"])],
        "(Int, (Int, Int))": [("(%s, %s)", ["Int", "(Int, Int)"])],
        "Box": [("One %s", ["Int"]), ("Two %s %s", ["Int", "Int"]), ("In %s %s", ["Int", "(Int, Int)"])],
        "Lin": [("End %s", ["Int"]), ("Pair %s %s", ["Int", "Int"]), ("Wrap %s %s", ["Int", "Lin"]), ("Both %s %s %s", ["Lin", "Int", "Lin"])]}
SUM = {"(Int, Int)": "sumP 0", "(Int, (Int, Int))": "sumN 0", "Box": "sumB", "Lin": "sumL"}

class Gen:
    def __init__(self, r): self.r, self.n = r, 0
    def name(self): self.n += 1; return "v%d" % self.n
    def int(self, ints):
        r = self.r; a, b = r.choice(ints), r.choice(ints + [str(r.randrange(9))])
        return r.choice([a, "(%s + %s)" % (a, b), "(%s - %s)" % (a, b), str(r.randrange(20))])
    def cond(self, ints): return "%s %s %s" % (self.r.choice(ints), self.r.choice(["<", ">", "==", "<="]), self.int(ints))
    # lins has to be used up: each once.
    def build(self, t, ints, vals, lins, depth=0):
        r = self.r
        if t == "Int": return self.int(ints)
        if t != "Lin":
            have = [v for v, u in vals if u == t]
            if have and r.random() < .3: return r.choice(have)
            c, fs = r.choice(CONS[t])
            return "(%s)" % (c % tuple(self.build(f, ints, vals, [], depth + 1) for f in fs)).strip()
        if len(lins) == 1 and r.random() < .5: return lins[0]
        if not lins:
            if depth < 2 and r.random() < .3: return "(Wrap %s %s)" % (self.int(ints), self.build(t, ints, vals, [], depth + 1))
            return r.choice(["(End %s)" % self.int(ints), "(Pair %s %s)" % (self.int(ints), self.int(ints))])
        if len(lins) == 1:
            return r.choice(["(Wrap %s %s)" % (self.int(ints), lins[0]), "(Pair (sumL %s) %s)" % (lins[0], self.int(ints)), "(End (sumL %s))" % lins[0]])
        return "(Both %s %s %s)" % (lins[0], self.int(ints), self.build(t, ints, vals, lins[1:], depth + 1))
    def turn(self, f, t, res, ints, vals, lins, ind, arena):
        r, pad = self.r, "    " * ind
        k = r.random()
        if k < .25:
            v = self.name()
            return "%slet %s = %s\n" % (pad, v, self.int(ints)) + self.turn(f, t, res, ints + [v], vals, lins, ind, arena)
        if k < .5:
            return "%sif %s\n%s    then\n%s%s    else\n%s" % (pad, self.cond(ints), pad, self.turn(f, t, res, ints, vals, lins, ind + 2, arena), pad, self.turn(f, t, res, ints, vals, lins, ind + 2, arena))
        # One that's viewed before it's given has to be made, unlike one that's only given.
        if k < .55 and lins:
            v = self.name()
            return "%slet %s = lookL %s\n" % (pad, v, r.choice(lins)) + self.turn(f, t, res, ints + [v], vals, lins, ind, arena)
        if k < .65:
            v = self.name(); a, b = (self.build(t, ints, vals, lins) for _ in "ab")
            made = "%slet %s = %s\n" % (pad, v, a if r.random() < .5 else "if %s then %s else %s" % (self.cond(ints), a, b))
            if t == "Lin" and r.random() < .7:
                w = self.name()
                made += "%slet %s = lookL %s\n" % (pad, w, v)
                if r.random() < .5: return made + "%sif %s\n%s    then %s\n%s    else %s\n" % (pad, self.cond([w]), pad, self.call(f, v, res, arena), pad, self.call(f, v, res, arena))
            return made + pad + self.call(f, v, res, arena) + "\n"
        if k < .75:
            return pad + self.base(t, res, ints, vals, lins) + "\n"
        return pad + self.call(f, self.build(t, ints, vals, lins), res, arena) + "\n"
    def call(self, f, arg, res, arena):
        if arena: return ("%s @t %s (x - 1)" if res == "Int" else "copy (%s @t %s (x - 1))") % (f, arg)
        c = "%s %s (x - 1)" % (f, arg)
        return "1 + " + c if res == "Int" and self.r.random() < .15 else c
    def base(self, t, res, ints, vals, lins):
        if res == "Int" and t != "Lin": return self.int(ints)
        s = self.build(t, ints, vals, lins)
        return s if res != "Int" else "%s %s" % (SUM[t], s)
    def loop(self, f):
        r = self.r; t = r.choice(list(CONS)); res = r.choice(["Int", t])
        arena = r.random() < .3 and t in ("(Int, Int)", "(Int, (Int, Int))")
        view = [("st", t)] if t != "Lin" else []
        end = "st" if res != "Int" else "%s st" % SUM[t]
        if t == "Lin" or r.random() < .7: out = "    if x <= 0 then %s else\n" % end; ind = 2
        else: out = ""; ind = 1
        if arena: out += "    " * ind + "@t\n" + "    " * ind + "let waste = I.toDecimal @t x\n"
        out += "    " * ind + ("open" if t == "Lin" else "case") + " st of\n"
        for c, fs in CONS[t]:
            vs = [self.name() for _ in fs]
            ints = ["x"] + [v for v, u in zip(vs, fs) if u == "Int"]
            out += "    " * (ind + 1) + c % tuple(vs) + " ->\n"
            if ind == 1:
                out += "    " * 3 + "if x <= 0 then %s else\n" % self.base(t, res, ints, view, [])
            out += self.turn(f, t, res, ints, view + [(v, u) for v, u in zip(vs, fs) if u not in ("Int", "Lin")], [v for v, u in zip(vs, fs) if u == "Lin"], ind + 2 + (ind == 1), arena)
        text = "%s : (%s, Int) -> %s\n%s st x =\n%s" % (f, t, res, f, out)
        main = ""
        for x in (0, 1, 2, 7, 12):
            e = "%s %s %d" % (f, self.build(t, ["1", "4"], [], []), x)
            main += "    putLine (I.toDecimal (%s))\n" % (e if res == "Int" else "%s (%s)" % (SUM[t], e))
        return text, main

def program(seed):
    g = Gen(random.Random(seed)); loops = [g.loop("f%d" % k) for k in range(6)]
    return HEAD + "\n" + "\n".join(t for t, _ in loops) + "\nmain () =\n" + "".join(m for _, m in loops) + "    putLine (I.toDecimal (A.linearHeld ()))\n"

def run(seed):
    b = os.path.join(out, "loops%d" % seed); open(b + ".l3", "w").write(program(seed))
    got, asm = [], []
    for name, flags in (("none", ["--no-inline", "--no-loop-state", "--no-unwrap"]), ("off", ["--no-loop-state"]), ("alone", ["--no-inline", "--no-unwrap"]), ("all", [])):
        p = subprocess.run([os.environ["L3C"], "--debug", *flags, "-I", os.environ["LANG3_STDLIB"], "-o", b + "." + name, b + ".l3"], capture_output=True, text=True)
        if p.returncode: return seed, "doesn't build, %s: %s" % (name, p.stderr[:300]), False
        try: q = subprocess.run([b + "." + name], capture_output=True, text=True, timeout=10); got.append((q.returncode, q.stdout, q.stderr))
        except subprocess.TimeoutExpired: got.append("timeout")
        asm.append(subprocess.run([os.environ["L3C"], "--debug", *flags, "-S", "-I", os.environ["LANG3_STDLIB"], "-o", b + ".s", b + ".l3"]).returncode or open(b + ".s").read())
    bad = [n for n, g in zip(("off", "alone", "all"), got[1:]) if g != got[0]]
    if bad: return seed, "differs: %s" % ", ".join(bad), True
    if got[0] == "timeout" or got[0][0] or got[0][1].split()[-1] != "0": return seed, "ends with %s" % str(got[0])[-200:], True
    return seed, None, asm[1] != asm[3]

if __name__ == "__main__":
    out = os.path.join(tempfile.gettempdir(), "l3loops"); os.makedirs(out, exist_ok=True)
    first, count = int(sys.argv[1]), int(sys.argv[2])
    with ThreadPoolExecutor(int(os.environ.get("JOBS", "4"))) as pool: rs = list(pool.map(run, range(first, first + count)))
    for seed, why, _ in rs:
        if why: print("FAULT %d %s" % (seed, why))
    print("%d programs, %d that it changed" % (count, sum(c for _, _, c in rs)))
