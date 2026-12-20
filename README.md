# A subpower bound on the doublings needed for Hadamard orders

Jeffery Kline

**Status: version 0.2.1 admitted 5 December 2026.** Independent expert review is pending. [Tagged preprint](https://github.com/jeff-kline/hadamard-subpower-doublings/releases/tag/v0.2.1) · [Version DOI](https://doi.org/10.5281/zenodo.24867900) · [All versions](https://doi.org/10.5281/zenodo.24846997) · [Admission record](ADMISSION.md)

**Later result.** On the same day, Alexander Kolpakov posted a stronger bound using an independent method, $\tau(m)\leq C\cdot 3^{\log^* m}$, where $\log^* m$ counts the base-two logarithms needed to reach 2. His proof writes integers as sums of three numbers with small prime factors (Drappeau and Shao). The theorem and Lean proof here are unchanged. A later paper here lowers the base to 2, assuming Dirichlet GRH. [Kolpakov, Hexagon 2612.00445](https://hexagonmath.org/abs/2612.00445) · [Base-two bound](https://doi.org/10.5281/zenodo.24873383)

For odd $m$, let $\tau(m)$ be the fewest times $m$ must be doubled to obtain the order of a real Hadamard matrix. We give an elementary construction proving $\tau(m)\leq\exp(O(\sqrt{\log\log m}))$. In particular, every fixed positive power of $\log m$ eventually exceeds $\tau(m)$. We construct a square binary paraunitary matrix of length $a+b$ and width $2D^2$ from two such matrices of lengths $a,b$ and common dyadic width $D$. A known product construction then absorbs many corrections at that same width. Iterating the two operations and accounting for the width at every level gives the bound. Substituting a cyclic shift into the final polynomial matrix produces the ordinary Hadamard matrix. A Lean formalization proves the bound of the theorem, and the corollary for integer $x$ and $y$.

## What is new

Du and Jiang proved that $6\lfloor(\log_2 m)/40\rfloor+10$ doublings suffice for every positive odd $m$. Mark then showed that the number of doublings grows at most as $O(\log m/\log\log m)$. The preceding paper reduced that upper bound to $O(\sqrt{\log m/\log\log m})$. Here the number of doublings grows more slowly than every fixed positive power of $\log m$. The bound holds for every sufficiently large odd multiplier. [Du and Jiang](https://arxiv.org/abs/2401.15381) · [Mark’s preprint](https://aixiv.online/abs/2611.00465) · [Preceding paper](https://doi.org/10.5281/zenodo.24842654)

The sum lemma constructs a full square code at the sum of two lengths. Each completed approximation can then supply a correction at the next level. Accounting for the resulting widths lets the number of levels grow with the multiplier. A grid of Hadamard orders also gives the interval bound in Corollary 5.

Version 0.2.0 adds a Lean proof of the bound of the theorem, and of the corollary for integer $x$ and $y$. It makes the constants explicit: $\tau(m)\leq2^{26\sqrt{\log_2\log_2 m}}$ for every odd $m\geq4$, and every interval $(y,y+\exp(\exp(26\sqrt{\log_2\log_2 x}))]$ with integers $0\leq y\leq x$ and $x\geq4$ contains a Hadamard order; the paper obtains real $x$ and $y$ by rounding down. The explicit subpower bound improves on Du and Jiang’s bound only at about $\log_2\log_2 m=682$ and above. The Lean files reuse Mark's definitions of a Hadamard order and of $\tau$. [Lean formalization](lean/README.md)

## Earlier work and scope

Das, Majhi, Budišin and Liu give the fixed-width product. Phoong and Chang give the conversion from a binary paraunitary matrix to an ordinary block-circulant Hadamard matrix. Phoong and Lin considered adding lengths at width $2D$. The off-diagonal Gram block in their displayed matrix on page VI-510 vanishes for equal input lengths. The general unequal-length question at that width remains unresolved here. The proof uses width $2D^2$. [Product](https://doi.org/10.1109/TSP.2019.2908137) · [Circulant transfer](https://doi.org/10.1109/TSP.2005.843735) · [Phoong and Lin](https://doi.org/10.1109/ICASSP.2003.1201730)

The sources screened yielded no earlier statement of this uniform bound. The manuscript attributed to W. D. Smith remains unavailable. [Priority record](audit/priority.md)

## Paper and verification

[Paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Verification](VERIFICATION.md) · [Review](audit/review.md) · [Lean statement review](audit/lean-fidelity.md)

| Result | Proof in the paper | Formalized in Lean 4 |
|---|---|---|
| Theorem 1 | yes | yes, except the sentence $1+\tau(m)=(\log m)^{o(1)}$ |
| Lemma 2 (sum) | yes | yes |
| Lemma 3 (delayed product) | yes | yes |
| Lemma 4 (approximation) | yes | yes |
| Corollary 5 | yes | yes, except non-integer $x$ or $y$ |

Process-separated AI reviews checked the proofs and certificates; they are not independent expert peer review.

The directory [`lean/`](lean/) holds a Lean 4 formalization with Mathlib. Every formal theorem listed in `lean/SubpowerAudit.lean` depends only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). [Lean README](lean/README.md)

- **Theorem 1.** `Subpower.subpowerBound` and `Subpower.tau_bound` (`lean/Subpower/Statement.lean`) state it for all large odd $m$, with an absolute constant $C$. `subpowerBound_explicit` and `tau_bound_explicit` give $C=26$ for every $m\geq4$; they do not use that $m$ is odd. The sentence $1+\tau(m)=(\log m)^{o(1)}$ is not formalized.
- **Lemma 2 (sum) and Lemma 3 (delayed product).** `sum_mem` and `prod_mem` in `lean/Subpower/Statement.lean`. `prod_mem` holds for every positive width $D$, not only dyadic $D\geq2$.
- **Lemma 4 (approximation).** `approxAt_all` and `approx_nat` in `lean/Subpower/Approx.lean`, scaled by $2^{T_i}$ (Lean's length $u$ is the paper's $2^{T_i}P$), for every $b$ and on the closed interval $1\leq y\leq2$.
- **Corollary 5.** `gap_bound` and `gap_bound_explicit` (`lean/Subpower/Statement.lean`), for natural $x$ and $y$ with $0\leq y\leq x$; `gap_bound_explicit` gives $C'=26$ for every $x\geq4$. The step from integer to real $x$ and $y$ is not formalized; the paper gives the rounding argument.
- **Steps between the numbered results.** Doubling, promotion, the circulant transfer to a Hadamard order and the exact representation of Section 4 (`double_mem`, `promote_mem`, `hadamardOrder_of_mem`, `rep`, `tree_mem`, `hadamard_of_c`) are also formalized.
- **From another formalization.** The definitions of a Hadamard order and of $\tau$ are copied from Mark's Lean library (`lean/Subpower/Basic.lean`).
- **Not formalized.** The sentence in Theorem 1 and the non-integer case of Corollary 5 noted above; the remark, proved in the paper, that Phoong and Lin's display requires equal lengths; and the finite examples (five polynomial matrices up to width 128 and a Hadamard matrix of order 24), checked by exact computation with `make verify`. Lean separately proves, by the paper's construction, that a Hadamard matrix of order 24 exists (`three_mem_eight`, `hadamardOrder_24` in `lean/Subpower/Examples.lean`); it does not check the explicit matrices.

Run `make paper` to rebuild the paper and `make verify` to check the finite examples. Run `make lean` to build the Lean proofs and compare their axiom report with the recorded one; it needs [elan](https://github.com/leanprover/elan) and downloads several gigabytes of Mathlib build files. Continuous integration runs `make lean` on every change to the Lean files. AI assisted with the mathematics, checks, Lean proofs and exposition under the author’s direction. The finite examples test the construction.

The Lean files in `lean/` are licensed under Apache-2.0 because they include code from Mark’s library; see `lean/NOTICE`. The rest of the repository is licensed under GPL-3.0-only. The paper itself (`paper/main.tex` and `paper/main.pdf`) is also available under CC BY 4.0.

## Citation

Jeffery Kline. *A subpower bound on the doublings needed for Hadamard orders*. Version 0.2.1, 5 December 2026. [DOI 10.5281/zenodo.24867900](https://doi.org/10.5281/zenodo.24867900)

[Citation metadata](CITATION.cff) · [Corrections and version history](CORRECTIONS.md)
