# Verification

Version 0.2.1 candidate. Run `make paper verify lean` in the repository root. Each target compares its output with tracked evidence.

**Paper.** `make paper` builds with GNU make and pdfLaTeX, using two passes and a fixed timestamp, and fails on any warning. Candidate PDF SHA-256: `d11f4417a9c33e8341eb1313ffb5049c0960ea9039f47293c9afc0307d44a8c1`. All embedded fonts are Type 1. The reference build used pdfTeX 1.40.22 (TeX Live 2021, MacPorts 2021.58693_2) and GNU Make 3.81.

**Finite checks.** `make verify` runs the dependency-free checker `code/check.mjs` with Node.js and compares its output with `evidence/check.txt`. It exercises the polynomial Gram at each ordered row pair and lag, the direct circulant transfer at order 24, the 2003 formula comparison, and the one-sign negative control. All accumulators are integers below the exact integer limit of JavaScript numbers. The checker and its evidence are unchanged from version 0.1.0, and the Lean sources and evidence are unchanged from version 0.2.0. Continuous integration runs this target, since Node.js is not installed on the author's machine.

**Lean.** `make lean` downloads the Mathlib build cache, builds the `Subpower` library with Lean 4.35.0 and Mathlib v4.35.0, checks the pinned restatement of Theorem 1, and compares the axiom report with `evidence/lean.txt`. Every listed theorem depends only on `propext`, `Classical.choice` and `Quot.sound`; the sources contain no `sorry`, `admit`, `native_decide` or declared axiom. The recorded report came from run 47463868420 in the author's private development repository at commit 6bfb034, whose Lean sources match `lean/` except for documentation comments in `Statement.lean`. Continuous integration in this repository runs the same target on every change to `lean/`; run [47465020894](https://github.com/jeff-kline/hadamard-subpower-doublings/actions/runs/47465020894) passed both `make verify` and `make lean` on the v0.2.0 tagged commit. The statement review is in [audit/lean-fidelity.md](audit/lean-fidelity.md).

**Version 0.2.0.** The tagged v0.2.0 release keeps its own verification record, with candidate PDF SHA-256 `abbf24620004f201981ba86b1aa62711e519547fe33d7153d895432153ab0fde`. [Version 0.2.0](https://github.com/jeff-kline/hadamard-subpower-doublings/releases/tag/v0.2.0)

**Version 0.1.0.** The tagged v0.1.0 release keeps its own verification record, with candidate PDF SHA-256 `7cd64ff77e624ed1a67cfbb8512024d5a6175989686e324ac66e120017b9b55e`. [Version 0.1.0](https://github.com/jeff-kline/hadamard-subpower-doublings/releases/tag/v0.1.0)
