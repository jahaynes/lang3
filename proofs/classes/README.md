# The collection classes, in Lean

These check the design in ["lang3 collection classes"](https://claude.ai/artifact/VBVFFdWwydFnLUE5EHYzNF), which the compiler
and the standard library follow. Nothing in the core proof needs them. `./check.sh` checks all of it.

- `Laws.lean` has a small model of what the functions compute, with effects as a list of what was said. It proves the laws
  of `map`, `traverse` and `>>=`, for a list, which runs now, and for what runs later. It knows nothing of lang3's types.
- `Library.lean` has the laws again, for Stream and Parser as the library writes them, so with streams that stop early and
  parsers that fail. `end_take`: a take gives the first n, and nothing's run for any after them. `join_assoc`, `bind_assoc`
  and `or_assoc` are for `<>`, `>>=` and `<|>`. It was copied by hand, so it has to be changed when the library is.
- `Signatures.lean` puts the signatures and instances through the core language's own inference and checker. These are
  examples and not theorems, though what the checker accepts is covered by the core's soundness proof.

What's stood in for, or left out:

- A Stream or a Parser is the core's `Gen e a`, which only holds a function with effects `e`. The real ones' other type
  arguments, and a stream's arenas, aren't here.
- Map isn't here, and nor are streams that aren't from a list, but for the laws that are for any stream.
