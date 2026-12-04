# Candidate verification

Build with GNU make and pdfLaTeX. Run the dependency-free checker with Node.js. Use `make paper verify` in the repository root. The build uses two TeX passes and a fixed timestamp. The checker compares its output with evidence/check.txt, exercising the polynomial Gram at each ordered row pair and lag, direct circulant transfer, and the one-sign negative control. All test accumulators are integers smaller than the exact integer limit of JavaScript Number.

The proof audit used source SHA-256 `7d29afc2d8ec8229d73a251e59835f50b919ae0c0ad89da297c046e52ccd91a7`. The release source sets the PDF title and author, identifies v0.1.0 on the title page, adds the original 1976 Seberry Wallis reference and spells out Section 4 in a citation to eliminate a bitmap glyph. The approved abstract and README opening match verbatim. Candidate PDF SHA-256: `7cd64ff77e624ed1a67cfbb8512024d5a6175989686e324ac66e120017b9b55e`. All embedded fonts are Type 1. The reference build used pdfTeX 1.40.22 (TeX Live 2021, MacPorts 2021.58693_2), GNU Make 3.81 and Node.js 24.22.3.

The default-branch reading copy adds the version DOI to the title page. Its SHA-256 is `263fb8f59079203f36a585c4b813ec3212c0ef5fd4b6d8196722c7292bc623d6`. The release asset retains the candidate PDF hash above.
