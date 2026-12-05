# Admission record

Current verdict: ADMITTED for version 0.1.0. Version 0.2.0 is a release candidate and is not yet admitted.

## Version 0.2.0 candidate

The author approved the new abstract sentence, README text and Section 5 on 4 December 2026. The intended DOI route is the GitHub–Zenodo integration used for version 0.1.0.

| Gate | Candidate status |
|---|---|
| P1 · Prior work and credit | Pass. Version 0.2.0 makes no new priority claim; a rescan found no conflicting work. Mark's Lean definitions are credited in the paper and in `lean/NOTICE`. [Priority record](audit/priority.md) |
| A1 · Claims and proof | Pass. The theorem, lemma and corollary statements of version 0.1.0 are unchanged. A process-separated AI review found every Lean statement equal to or stronger than its paper counterpart; its findings were resolved as documentation. [Lean statement review](audit/lean-fidelity.md) |
| R1 · Reproducibility and archive | Pending. The Lean axiom report is pinned in `evidence/lean.txt`. Continuous integration in this repository must pass `make verify` and `make lean` on the candidate commit before the tag. [Verification](VERIFICATION.md) |

## Version 0.1.0

Version 0.1.0 was released, archived and admitted on 4 December 2026 under the project's public research standard. Admission records the release checks below. Independent expert peer review and external certification of correctness remain outstanding. [Public research standard](https://jeff-kline.github.io/posts/research-program/index.html)

| Gate | Decision and evidence |
|---|---|
| P1 · Prior work and credit | Pass within the sources screened. The 2003 proposal for width $2D$ receives credit. Its displayed formula requires equal lengths. The review located no general construction at that width for unequal lengths. W. D. Smith’s unpublished manuscript remains unavailable. [Priority record](audit/priority.md) |
| A1 · Claims and proof | Pass. The proof uses width $2D^2$ for unequal lengths. Internal reviewers checked the sum, product, iteration, width growth, transfer and interval bound. Independent expert review is pending. [Proof review](audit/review.md) |
| R1 · Reproducibility and archive | Pass. The exact polynomial Gram and transfer checks matched the tracked evidence, including the one-sign negative control. The public release PDF matched the audited PDF. The archived-state audit passed all 11 checks, including the internal manifest and the Zenodo archive comparison. The deployed Public Work entry links the canonical repository and the version DOI, which resolves to record 24846998. [Verification](VERIFICATION.md) · [Site entry](https://jeff-kline.github.io/#project-hadamard-subpower-doublings) |

## Archived preprint

| Item | Verified value |
|---|---|
| Release | [v0.1.0](https://github.com/jeff-kline/hadamard-subpower-doublings/releases/tag/v0.1.0) at [a5acc6adad6c6a19cb426e0d1b6d2225f3639e69](https://github.com/jeff-kline/hadamard-subpower-doublings/commit/a5acc6adad6c6a19cb426e0d1b6d2225f3639e69) |
| Version DOI | [10.5281/zenodo.24846998](https://doi.org/10.5281/zenodo.24846998) |
| All-versions DOI | [10.5281/zenodo.24846997](https://doi.org/10.5281/zenodo.24846997) |
| Zenodo file | `jeff-kline/hadamard-subpower-doublings-v0.1.0.zip`, 256,661 bytes. [Public record](https://zenodo.org/records/24846998) |
| SHA-256 | `7ee62a616cc18a60290c4971a5f580b9b1dcb4469bd93fdb69916095ad10ed82` |
| Provider MD5 | `00684ff1761aad813f4254dfea10d4f8` |
| Public Work listing | [Site commit 7ef07fd](https://github.com/jeff-kline/jeff-kline.github.io/commit/7ef07fdb69789a05d99dffb53341297dc51ed2e4) · [Successful Pages deployment](https://github.com/jeff-kline/jeff-kline.github.io/actions/runs/47434055268) |
| Living citation metadata | [DOI-bearing README, citation file and reading copy](https://github.com/jeff-kline/hadamard-subpower-doublings/commit/d005160) · [Admission history](https://github.com/jeff-kline/hadamard-subpower-doublings/commits/main/ADMISSION.md) |

Zenodo lists Jeffery Kline as the creator and classifies the repository snapshot as software. Its download matched two downloads of GitHub’s tag archive byte for byte. The tagged files retain their candidate wording. The default branch gives the active version DOI. [Version history](CORRECTIONS.md)
