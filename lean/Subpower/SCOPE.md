# Lean scope: Hadamard orders with subpower doublings

Target: `paper/main.tex` of jeff-kline/hadamard-subpower-doublings. The plan
was written against v0.1.0 (commit a5acc6adad6c, SHA-256
`58e2a4f887a70b71171c1b735b5e8219309ffbf325f4830e36a7c037c824767e`). Version
0.2.0 keeps those theorem, lemma and corollary statements and adds Section 5 on
this formalization. A process-separated statement review is recorded in
`audit/lean-fidelity.md` at the repository root.

The proof is elementary throughout, so every item is in scope and the final
theorem can be unconditional. No external theorem is assumed.

| # | Statement (Lean name) | Draft location | Difficulty | Status |
|---|---|---|---|---|
| 1 | `1 ∈ C_{2^e}` (`one_mem`) | §2, Sylvester | easy | proved (CI run 47444847662) |
| 2 | Doubling at fixed width (`double_mem`) | §2 | easy–medium | proved (CI run 47444847662) |
| 3 | Promotion by a Walsh tensor (`promote_mem`) | §2 | medium (Kronecker indices) | proved (CI run 47444847662) |
| 4 | Delayed product `D l n ∈ C_D` (`prod_mem`) | Lemma 2 | medium–hard (mixed radix) | proved after adding `0 < D` (CI run 47445581631) |
| 5 | Sum `a + b ∈ C_{2D²}` (`sum_mem`) | Lemma 1 | hard (blocks, fibre Walsh, supports) | proved (CI run 47444847662) |
| 6 | Circulant transfer to `HadamardOrder (D m)` | §4 | medium | proved (CI run 47444847662) |
| 7 | Approximation lemma (`ApproxAt`, `approxAt_all`, `approx_nat`) | Lemma 3 | medium (real inequalities) | proved (CI run 47449816163) |
| 8 | Exact representation and balanced tree (`rep`, `tree_mem`, `hadamard_of_c`) | §4 | medium | proved (CI run 47449816163) |
| 9 | `E(m) ≤ 2^{C √(log log m)}` and `subpowerBound` (`q_bound`, `U_bound`) | §4 | tedious analysis | proved (CI run 47449816163) |
| 10 | `tau_bound`, `gap_bound` (`M_bound`) | Theorem 1, Corollary | easy given 9 | proved (CI run 47449816163) |

Order of work: items 1–3, then 6 (gives a non-vacuity instance, H(24) from
3 = 2 + 1), then 4 and 5, then 7–10.

Acceptance (release skill, Lean reference): clean `lake build` in CI with the
pinned toolchain; no `sorry`, `admit` or `native_decide`; `#print axioms` shows
only `propext`, `Classical.choice`, `Quot.sound`; a cold statement-fidelity
table by the other platform; a non-vacuity instance.

Known statement differences:

- `sum_mem` and `double_mem` take `1 ≤ e`, matching the paper's dyadic
  `D ≥ 2`. The hypothesis is needed for `double_mem` and unused in the proof
  of `sum_mem`.
- `one_mem`, `promote_mem`, `prod_mem` and `hadamardOrder_of_mem` are more
  general than the paper: they allow `D = 1` or any positive `D`.
- `tau_bound` quantifies over every proof of `HasExponent m`;
  `subpowerBound` supplies one for every `m ≥ 4`.
- Not formalized: the remark `U*U = DnI`, which no formal step needs, and
  the consequence `1 + τ(m) = (log m)^{o(1)}`, which follows by real analysis.
- `prod_mem` takes `0 < D` (the draft uses dyadic `D ≥ 2`). The first
  pinned version omitted it and was false at `D = 0`, since `InC 0 1` holds
  vacuously and `InC 0 0` fails (`prod_mem_counterexample`). The coordinator
  corrected the pin on 2026-12-04; the change moves the statement closer to the
  paper.
- `gap_bound` uses natural `x` and `y`; the paper allows real `0 ≤ y ≤ x`.
  Rounding both down gives the real statement with the same `C'`: an integer
  above `⌊y⌋` is above `y`, and the bound is monotone in `x`. That step is
  not formalized.
- Logarithms are `Real.logb 2`, as in the draft.
- Items 7–10 follow the draft's construction (same `J_i`, `e_i`, `T_i`, band
  count, balanced tree) with a different final parameter choice: `b = 2^c` and
  top level `k = c`, where `c = ⌈√(log₂ log₂ x)⌉ + 2`, instead of
  `b = max(4, 2^{⌈√log(L+2)⌉})`, `k = ⌊log_b L⌋`. Lemma `approx` is proved on
  the closed interval `1 ≤ y ≤ 2` (the draft states `1 ≤ y < 2`). The proofs
  give `C = C' = 26` and `N = 4`, and do not use that `m` is odd.
