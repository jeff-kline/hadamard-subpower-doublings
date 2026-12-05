# Corrections

After publication, material changes to the theorem, proof, or priority record should receive a dated explanation, an identifiable version and a link to the affected release. A withdrawal should explain which conclusions are affected. Prior public versions should remain available with their correction notices.

## 5 December 2026 · README comparison and later result

The README now credits Du and Jiang's explicit bound $6\lfloor(\log_2 m)/40\rfloor+10$ and compares the explicit subpower bound with it; the crossover is at about $\log_2\log_2 m=682$. It previously compared with Seberry Wallis's printed bound of about $2\log_2 m$ (crossover about 674), whose proof Jensen found to have a gap. The paper's Section 6 still states the Seberry Wallis comparison; that sentence is true as written and will be updated in the next version. The README also links the later base-two paper. [Jensen](https://arxiv.org/abs/0706.1720) · [Base-two bound](https://doi.org/10.5281/zenodo.24873383)

## 5 December 2026 · v0.2.1

Version 0.2.1 was released, archived and admitted after verification of the archive and the updated Public Work listing. The default-branch citation and title page give its version DOI; the tagged files retain their candidate wording. [Tagged release](https://github.com/jeff-kline/hadamard-subpower-doublings/releases/tag/v0.2.1) · [Version DOI](https://doi.org/10.5281/zenodo.24867900) · [Site entry](https://jeff-kline.github.io/#project-hadamard-subpower-doublings)

Version 0.2.1 adds a note at the end of Section 1, and one sentence in the abstract, recording that Kolpakov posted the stronger bound $\tau(m)\leq C\cdot 3^{\log^* m}$ on the day this paper was first released, by an independent method. It adds references to Kolpakov and to Drappeau and Shao. No theorem, lemma, proof or Lean file changed. [Kolpakov, Hexagon 2612.00445](https://hexagonmath.org/abs/2612.00445)

## 4 December 2026 · v0.2.0

Version 0.2.0 was released, archived and admitted after verification of the archive and the updated Public Work listing. The default-branch citation and title page give its version DOI; the tagged files retain their candidate wording. [Tagged release](https://github.com/jeff-kline/hadamard-subpower-doublings/releases/tag/v0.2.0) · [Version DOI](https://doi.org/10.5281/zenodo.24851448) · [Site entry](https://jeff-kline.github.io/#project-hadamard-subpower-doublings)

Version 0.2.0 adds a Lean formalization of Theorem 1, Corollary 5 and the lemmas behind them in `lean/`, with explicit constants $C=C'=26$ for every $m\geq4$ and $x\geq4$. The paper gains Section 5 on the formalization, a sentence after Theorem 1 and in the abstract, citations for Lean and Mathlib, and the standard statement on the role of AI. No theorem, lemma or proof of version 0.1.0 changed. [Lean statement review](audit/lean-fidelity.md)

## 4 December 2026 · v0.1.0

The public release and Zenodo archive preserve the audited preprint. The default-branch citation and title page now give its version DOI. [Tagged release](https://github.com/jeff-kline/hadamard-subpower-doublings/releases/tag/v0.1.0) · [Version DOI](https://doi.org/10.5281/zenodo.24846998) · [Admission record](ADMISSION.md)

Version 0.1.0 was admitted after verification of the archive and the deployed Public Work listing. [Site entry](https://jeff-kline.github.io/#project-hadamard-subpower-doublings)
