# The collection classes, in Lean

These check the design in ["lang3 collection classes"](https://claude.ai/artifact/VBVFFdWwydFnLUE5EHYzNF), which the compiler
and the standard library follow. Nothing in the core proof needs them. `./check.sh` checks all of it.

- `Laws.lean` has a small model of what the functions compute, with effects as a list of what was said. It proves the laws
  of `map`, `traverse` and `>>=`, for a list, which runs now, and for what runs later. It knows nothing of lang3's types.
- `Signatures.lean` puts the signatures and instances through the core language's own inference and checker. These are
  examples and not theorems, though what the checker accepts is covered by the core's soundness proof.

What's stood in for, or left out:

- A Stream or a Parser is the core's `Gen e a`, which only holds a function with effects `e`. The real ones' other type
  arguments, and a stream's arenas, aren't here.
- Map isn't here.
