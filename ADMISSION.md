# Admission record

Current verdict: ADMITTED

Version 0.2.1 was released, archived and admitted on 5 December 2026 under the project's public research standard. It adds a note on Kolpakov's same-day stronger bound to version 0.2.0; no theorem, lemma, proof or Lean file changed. Admission records the release checks below. Independent expert peer review and external certification of correctness remain outstanding. [Public research standard](https://jeff-kline.github.io/posts/research-program/index.html)

## Version 0.2.1

Version 0.2.1 adds a note on Kolpakov's same-day bound $\tau(m)\leq C\cdot 3^{\log^* m}$, one sentence in the abstract, and references to Kolpakov and to Drappeau and Shao. The author approved the new sentences on 5 December 2026. The intended DOI route is the GitHub–Zenodo integration used for earlier versions.

| Gate | Decision and evidence |
|---|---|
| P1 · Prior work and credit | Pass. The note credits the stronger same-day result; a rescan on 5 December found no other conflicting work. [Priority record](audit/priority.md) |
| A1 · Claims and proof | Pass. No theorem, lemma, proof or Lean file changed. The note restates Kolpakov's own statement and makes no claim about his proof. |
| R1 · Reproducibility and archive | Pass. Continuous integration passed `make verify` and `make lean` on the tagged commit: the finite checks and the Lean axiom report matched the tracked evidence. The archived-state audit passed all 12 checks, including the internal manifest and the Zenodo archive comparison. The deployed Public Work entry links the canonical repository and the version DOI. [Verification](VERIFICATION.md) · [Checks run](https://github.com/jeff-kline/hadamard-subpower-doublings/actions/runs/47542983122) · [Site entry](https://jeff-kline.github.io/#project-hadamard-subpower-doublings) |

| Item | Verified value |
|---|---|
| Release | [v0.2.1](https://github.com/jeff-kline/hadamard-subpower-doublings/releases/tag/v0.2.1) at [fb3aaf23d9ca9c9205958a8c9af7cae790f6f1aa](https://github.com/jeff-kline/hadamard-subpower-doublings/commit/fb3aaf23d9ca9c9205958a8c9af7cae790f6f1aa) |
| Version DOI | [10.5281/zenodo.24867900](https://doi.org/10.5281/zenodo.24867900) |
| All-versions DOI | [10.5281/zenodo.24846997](https://doi.org/10.5281/zenodo.24846997) |
| Zenodo file | `jeff-kline/hadamard-subpower-doublings-v0.2.1.zip`, 320,458 bytes. [Public record](https://zenodo.org/records/24867900) |
| SHA-256 | `fefb7d2f922aa1748ba57b42878ab7125fa2f163f4832185c799a8f16c302340` |
| Provider MD5 | `9a22deb3210d9e85edd6cf5950a218dd` |
| Secondary `git archive` | 2 identical builds, SHA-256 `9850a997bfcaafe4f04b7377d09ec91c9e68e91f6c43cd329221ccf9e71d1c0b` (not compared with the provider file) |
| Public Work listing | [Site commit 7bbf5a7](https://github.com/jeff-kline/jeff-kline.github.io/commit/7bbf5a75e0a72549092e06c3c6f61fdfb41ee044) · [Successful Pages deployment](https://github.com/jeff-kline/jeff-kline.github.io/actions/runs/47548732933) |

Zenodo lists Jeffery Kline as the creator, GPL-3.0 as the licence, and classifies the repository snapshot as software. Its download matched two downloads of GitHub's tag archive byte for byte. The tagged files retain their candidate wording. The default branch gives the active version DOI. The paper is also available under CC BY 4.0. [Version history](CORRECTIONS.md)

## Version 0.2.0

Version 0.2.0 was released, archived and admitted on 4 December 2026 under the project's public research standard. It adds a Lean formalization and explicit constants to version 0.1.0; the theorems, lemmas and proofs of version 0.1.0 are unchanged. Admission records the release checks below. Independent expert peer review and external certification of correctness remain outstanding. [Public research standard](https://jeff-kline.github.io/posts/research-program/index.html)

| Gate | Decision and evidence |
|---|---|
| P1 · Prior work and credit | Pass. Version 0.2.0 makes no new priority claim; a rescan before the tag found no conflicting work. Mark's Lean definitions are credited in the paper and in `lean/NOTICE`. [Priority record](audit/priority.md) |
| A1 · Claims and proof | Pass. The author approved the new abstract sentence, README text and Section 5. A process-separated AI review found every Lean statement equal to or stronger than its paper counterpart; its findings were resolved as documentation. The abstract does not state the explicit constant, which matters only for astronomically large multipliers. [Lean statement review](audit/lean-fidelity.md) |
| R1 · Reproducibility and archive | Pass. Continuous integration passed `make verify` and `make lean` on the tagged commit: the finite checks and the Lean axiom report matched the tracked evidence. The archived-state audit passed all 11 checks, including the internal manifest and the Zenodo archive comparison. The deployed Public Work entry links the canonical repository and the version DOI. [Verification](VERIFICATION.md) · [Checks run](https://github.com/jeff-kline/hadamard-subpower-doublings/actions/runs/47465020894) · [Site entry](https://jeff-kline.github.io/#project-hadamard-subpower-doublings) |

| Item | Verified value |
|---|---|
| Release | [v0.2.0](https://github.com/jeff-kline/hadamard-subpower-doublings/releases/tag/v0.2.0) at [09eac594d83ba3569c9e0a7911245cb3e52cc196](https://github.com/jeff-kline/hadamard-subpower-doublings/commit/09eac594d83ba3569c9e0a7911245cb3e52cc196) |
| Version DOI | [10.5281/zenodo.24851448](https://doi.org/10.5281/zenodo.24851448) |
| All-versions DOI | [10.5281/zenodo.24846997](https://doi.org/10.5281/zenodo.24846997) |
| Zenodo file | `jeff-kline/hadamard-subpower-doublings-v0.2.0.zip`, 315,908 bytes. [Public record](https://zenodo.org/records/24851448) |
| SHA-256 | `1920dbd7a4d6b75bc4c06ba4fdc6644b54132c63dc8c1da7d4b94cd7c80eeeff` |
| Provider MD5 | `939d7406f1d37699fe1f78aeb38db8ac` |
| Secondary `git archive` | 2 identical builds, SHA-256 `155e589fbcd2763b1d64ceffc1d06f18f5791730b86073b57e33e573c89e8ec4` (not compared with the provider file) |
| Public Work listing | [Site commit 91d5213](https://github.com/jeff-kline/jeff-kline.github.io/commit/91d5213ad603d70560f9e09e71dc2303fdd42e3d) · [Successful Pages deployment](https://github.com/jeff-kline/jeff-kline.github.io/actions/runs/47465459927) |

Zenodo lists Jeffery Kline as the creator, GPL-3.0 as the licence, and classifies the repository snapshot as software. It dates the record 5 December 2026 in UTC; the tag and title page give the author's local date, 4 December. Its download matched two downloads of GitHub's tag archive byte for byte. The tagged files retain their candidate wording. The default branch gives the active version DOI. The `lean/` directory is licensed under Apache-2.0 within the GPL-3.0-only distribution. [Version history](CORRECTIONS.md)

## Version 0.1.0

Version 0.1.0 was released, archived and admitted on 4 December 2026.

| Gate | Decision and evidence |
|---|---|
| P1 · Prior work and credit | Pass within the sources screened. The 2003 proposal for width $2D$ receives credit. Its displayed formula requires equal lengths. The review located no general construction at that width for unequal lengths. W. D. Smith’s unpublished manuscript remains unavailable. [Priority record](audit/priority.md) |
| A1 · Claims and proof | Pass. The proof uses width $2D^2$ for unequal lengths. Internal reviewers checked the sum, product, iteration, width growth, transfer and interval bound. Independent expert review is pending. [Proof review](audit/review.md) |
| R1 · Reproducibility and archive | Pass. The exact polynomial Gram and transfer checks matched the tracked evidence, including the one-sign negative control. The public release PDF matched the audited PDF. The archived-state audit passed all 11 checks, including the internal manifest and the Zenodo archive comparison. The deployed Public Work entry links the canonical repository and the version DOI, which resolves to record 24846998. [Verification](VERIFICATION.md) · [Site entry](https://jeff-kline.github.io/#project-hadamard-subpower-doublings) |

## Archived preprint, version 0.1.0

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
