# Lean statement review

A fresh-context AI auditor compared the Lean definitions and statements with the paper on 4 December 2026. It was read-only and did not see the formalization plan's list of differences before forming its own judgement. It reviewed `lean/Subpower/Defs.lean`, `Basic.lean`, `Statement.lean`, `Examples.lean` and `SubpowerAudit.lean` against `paper/main.tex` of version 0.1.0, whose theorem, lemma and corollary statements version 0.2.0 keeps. The Lean kernel, not this review, checks the proofs. The auditor was a Claude model, like the agents that wrote the formalization; it is a process-separated AI review, not an independent expert review.

## Definitions

| Lean | Paper | Verdict |
|---|---|---|
| `corr a b s` | coefficient of $z^s$ in $a(z)b(z^{-1})$ | Equal. The integer shift covers every lag. |
| `SquareCode D n` | $D\times D$ matrix with sign coefficients at all $n$ positions and $UU^*=DnI$ | Equal. The Gram condition is the row Gram $UU^*$. |
| `InC D n` | $n\in\mathcal C_D$, $n$ positive | Equal for $D\geq1$. $D=0$ gives junk values; the paper uses dyadic $D\geq2$, and every statement guards $D$. |
| `HadamardOrder n` | order of a square sign matrix with $HH^{\mathsf T}=nI$ | Equal. The index type has exactly $n$ elements; entries are $\pm1$. |
| `HasExponent`, `tau` | $\tau(m)$, the least $t$ | Equal. `Nat.find` gives the least exponent. |
| `Real.logb 2` | $\log=\log_2$ | Equal. For $m\geq4$, $\log_2\log_2 m\geq1$, so no junk values arise. |

## Statements

| Lean | Paper | Verdict |
|---|---|---|
| `one_mem` | Section 2, Sylvester | Stronger: also width 1. |
| `double_mem` | Section 2, doubling | Equal; `1 ≤ e` is needed. |
| `promote_mem` | Section 2, promotion | Equal. |
| `sum_mem` | Lemma 2 | Equal for dyadic $D\geq2$. |
| `prod_mem` | Lemma 3 | Stronger: any positive $D$. |
| `hadamardOrder_of_mem` | Section 4, circulant transfer | Stronger: any positive $D$. |
| `subpowerBound` | Theorem 1 | Equal. The sentence $1+\tau(m)=(\log m)^{o(1)}$ is not formalized; it follows by real analysis. |
| `tau_bound` | Theorem 1 with $\tau$ | Equal together with `subpowerBound`, which supplies the exponent's existence. |
| `gap_bound` | Corollary 5 | Equal in substance, for integer $x,y$. |
| `subpowerBound_explicit` | Section 5, $C=26$ | Stronger than Theorem 1: every $m\geq4$, oddness not used. |
| `tau_bound_explicit` | Section 5 | Stronger than Theorem 1 with $\tau$. |
| `gap_bound_explicit` | Section 5, $C'=26$ | Implies Corollary 5 for integer $x,y$; real values follow by rounding down. |

Every hypothesis can be met. `three_mem_eight` and `hadamardOrder_24` instantiate the sum, doubling and transfer statements, and `one_mem` supplies inputs for promotion and the product. `subpowerBound_explicit` supplies `HasExponent m` for every $m\geq4$, so the $\tau$ bounds are not vacuous. No public statement is false as intended or true only for a degenerate reason.

Auditor's verdict: the definitions match the paper, and every public statement is equal to or stronger than its paper counterpart.

## Findings and dispositions

| Finding | Disposition |
|---|---|
| Real $x,y$ in the corollary are not formalized. | Documentation. Section 5 states the integer form and gives the one-line rounding argument. |
| A comment labelled the explicit theorems "version 0.2.0" before that version existed. | Documentation. The comment now cites Section 5. |
| The paper hash pinned in the Lean files was stale. | Documentation. The Lean files now refer to the paper in the same release. |
| The plan's list of differences missed the generalizations, the conditional form of `tau_bound`, the two unformalized remarks, and natural $x$. | Documentation. `lean/Subpower/SCOPE.md` now lists them. |
| With $C=26$ the explicit bound beats Seberry Wallis's $2\log_2 m$ only once $\log_2\log_2 m$ exceeds about 674. | Documentation. The README and Section 5 say so; the abstract does not state the constant. |
| `sum_mem` carries an unused hypothesis `1 ≤ e`. | No change. It matches the paper's dyadic $D\geq2$. |
