# Lean formalization

This directory proves, in Lean 4 with Mathlib, Theorem 1, Corollary 5 and the
lemmas behind them in [the paper](../paper/main.pdf). The proofs depend only on
Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

- [Subpower/Defs.lean](Subpower/Defs.lean) defines square binary paraunitary
  matrices through aperiodic correlations (`corr`, `SquareCode`, `InC`).
- [Subpower/Basic.lean](Subpower/Basic.lean) is copied from Joshua Mark's
  [HadamardBound](https://github.com/L-iet/HadamardBound) library. It defines a
  Hadamard order, through Mathlib's `Matrix.IsHadamard`, and the least exponent
  `tau`.
- [Subpower/Statement.lean](Subpower/Statement.lean) lists every public
  statement. They include Theorem 1 with `C = 26` for every `m ≥ 4`
  (`subpowerBound_explicit`) and the corollary with `C' = 26`
  (`gap_bound_explicit`).
- [SubpowerAudit.lean](SubpowerAudit.lean) pins Theorem 1 against an independent
  restatement and prints the axioms of every principal theorem.
- [Subpower/SCOPE.md](Subpower/SCOPE.md) maps each statement to the paper and
  lists every difference.

From the repository root, `make lean` downloads the Mathlib build cache, builds
the library, and compares the axiom report with `evidence/lean.txt`. It needs
[elan](https://github.com/leanprover/elan); Lean 4.35.0 and Mathlib v4.35.0 are
pinned. The cache takes several gigabytes. Continuous integration runs the same
target on every change to these files.

The files in this directory are licensed under the Apache License 2.0; see
[LICENSE](LICENSE) and [NOTICE](NOTICE). AI assistance: the Lean sources were
written with Claude (Anthropic) under the author's direction.
