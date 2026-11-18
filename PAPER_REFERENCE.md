# Manuscript and edition history

**Non-Degenerate Construction and the Kernel of Admissibility**  
Amos Jay Maley · v51.4 · 18 November 2026  
50 pages, 60 numbered items · Lean companion v0.3.3

The main text develops the constitutive argument, reconstructs the four governance roles and proves the exact-realization, conservation and exclusion results. Theorem 5.1 assembles the conclusions. Appendices A–G contain the supporting semantic and mathematical developments and their relationship to Lean.

- [Publication PDF](papers/Non_Degenerate_Construction_Kernel_Admissibility_v51_4.pdf), SHA-256 `11ca6cf6869a176147417982d44c2f99f048c689856b42efddb8eb3594fb08df`
- [Editable manuscript and local LaTeX assets](papers/source/)
- [Manuscript statements and formal correspondence](KERNEL_PAPER_FORMALIZATION_STATUS.md)
- [Verification of the Lean companion](validation/RELEASE_VERIFICATION.md)

The work DOI identifies the manuscript’s archival record. This repository identifies the exact v51.4 file by its SHA-256 digest. [Work DOI](https://doi.org/10.5281/zenodo.19324199)

## Reproduce the PDF

In the source directory, run the following command three times to resolve citations, cross-references and bookmarks.

```text
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error LLP_blinded_manuscript.tex
```

The resulting file is named `LLP_blinded_manuscript.pdf`. PDF metadata and platform-specific TeX details can affect the binary digest of a rebuild.

## Previous editions

The [v51.2 manuscript](papers/Non_Degenerate_Construction_Kernel_Admissibility_v51_2.pdf) and [v0.3.2 release](https://github.com/somamaley-ux/non-degenerate-construction-kernel-admissibility/releases/tag/v0.3.2) preserve the previous public edition, its editable project and its audit. Its 71-page PDF has SHA-256 `0deb632c52c6dfcfc39f3a04a3ae66776bf1436755d101ffe6ba9f5e20bb93ef`.

The [v51.1 PDF](papers/Non_Degenerate_Construction_Kernel_Admissibility_v51_1.pdf) and [v0.3.1 release](https://github.com/somamaley-ux/non-degenerate-construction-kernel-admissibility/releases/tag/v0.3.1) remain available. Its PDF has SHA-256 `21ffd75f796e0ebf7e12d9bd08a6dc9dc92485f63daba9d363bd919993b715dd`. The [v51 PDF](papers/Non_Degenerate_Construction_Kernel_Admissibility_v51.pdf) and [v50 PDF](papers/Non_Degenerate_Construction_Kernel_Admissibility_v50.pdf) retain their original files.
