# A subpower bound on the doublings needed for Hadamard orders

Jeffery Kline

**Version 0.1.0 was released as a preprint on 4 December 2026.** Independent expert review is pending. [Tagged release](https://github.com/jeff-kline/hadamard-subpower-doublings/releases/tag/v0.1.0) · [Version DOI](https://doi.org/10.5281/zenodo.24846998) · [All versions](https://doi.org/10.5281/zenodo.24846997) · [Admission record](ADMISSION.md)

For odd $m$, let $\tau(m)$ be the fewest times $m$ must be doubled to obtain the order of a real Hadamard matrix. We give an elementary construction proving $\tau(m)\leq\exp(O(\sqrt{\log\log m}))$. In particular, every fixed positive power of $\log m$ eventually exceeds $\tau(m)$. We construct a square binary paraunitary matrix of length $a+b$ and width $2D^2$ from two such matrices of lengths $a,b$ and common dyadic width $D$. A known product construction then absorbs many corrections at that same width. Iterating the two operations and accounting for the width at every level gives the bound. Substituting a cyclic shift into the final polynomial matrix produces the ordinary Hadamard matrix.

## What is new

Mark showed that the number of doublings grows at most as $O(\log m/\log\log m)$. The preceding paper reduced that upper bound to $O(\sqrt{\log m/\log\log m})$. Here the number of doublings grows more slowly than every fixed positive power of $\log m$. The bound holds for every sufficiently large odd multiplier. [Mark’s preprint](https://aixiv.online/abs/2611.00465) · [Preceding paper](https://doi.org/10.5281/zenodo.24842654)

The sum lemma constructs a full square code at the sum of two lengths. Each completed approximation can then supply a correction at the next level. Accounting for the resulting widths lets the number of levels grow with the multiplier. A grid of Hadamard orders also gives the interval bound in Corollary 5.

## Earlier work and scope

Das, Majhi, Budišin and Liu give the fixed-width product. Phoong and Chang give the conversion from a binary paraunitary matrix to an ordinary block-circulant Hadamard matrix. Phoong and Lin considered adding lengths at width $2D$. The off-diagonal Gram block in their displayed matrix on page VI-510 vanishes for equal input lengths. The general unequal-length question at that width remains unresolved here. The proof uses width $2D^2$. [Product](https://doi.org/10.1109/TSP.2019.2908137) · [Circulant transfer](https://doi.org/10.1109/TSP.2005.843735) · [Phoong and Lin](https://doi.org/10.1109/ICASSP.2003.1201730)

The sources screened yielded no earlier statement of this uniform bound. The manuscript attributed to W. D. Smith remains unavailable. [Priority record](audit/priority.md)

## Paper and verification

[Paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Verification](VERIFICATION.md) · [Review](audit/review.md)

Run `make paper` to rebuild the paper and `make verify` to check the finite examples. AI assisted with the mathematics, checks and exposition under the author’s direction. The paper proves the asymptotic bound. The finite examples test the construction.

## Citation

Jeffery Kline. *A subpower bound on the doublings needed for Hadamard orders*. Version 0.1.0, 4 December 2026. [DOI 10.5281/zenodo.24846998](https://doi.org/10.5281/zenodo.24846998)

[Citation metadata](CITATION.cff) · [Corrections and version history](CORRECTIONS.md)
