# Verification of the v0.3.3 Lean companion

The project’s full build and verification procedure was run against the v0.3.3 sources for the v51.4 manuscript. The machine-readable result identifies the exact proof sources, project configuration, audit script, theorem inventory, axiom dependencies, and toolchain. [Audit JSON](v0.3.3-audit.json)

| Check | Result |
| --- | --- |
| Project Lean sources scanned | 58 |
| Project library modules built and imported | 55 |
| Project constants inspected, including private helpers | 3,130 |
| Exact transitive axiom reports for public theorem declarations | 978 of 978 |
| Original named anchors reported exactly once | 15 of 15 |
| Accepted foundations found | `propext`, `Classical.choice`, `Quot.sound` |
| Semantic checks and axiom-report parser fixtures | Passed |

The audit inspected declarations for prohibited axioms, unsafe definitions and placeholders. Its public inventory includes generated equation lemmas. The 60 numbered items in the manuscript include definitions, examples and propositions as well as theorems. The [correspondence](../KERNEL_PAPER_FORMALIZATION_STATUS.md) identifies the statements and their scopes.

## Manuscript checks

All 60 numbered statements and all 45 attached proofs were compared against the accepted LaTeX source and matched exactly. All 13 citations and 123 internal PDF links resolved. The PDF was compiled in three passes and all 50 pages were rendered for inspection. The [manuscript correspondence](../KERNEL_PAPER_FORMALIZATION_STATUS.md) accounts for all 60 items. All 110 distinct Lean declarations cited in that correspondence were checked by name and type through the public project import.

## Artifacts

- [Publication manuscript](../papers/Non_Degenerate_Construction_Kernel_Admissibility_v51_4.pdf), SHA-256 `11ca6cf6869a176147417982d44c2f99f048c689856b42efddb8eb3594fb08df`
- [Formal verification record](v0.3.3-audit.json), SHA-256 `ec03c68362dd0e05158bdb331c04af65416af769205e2e3ebdd8838f432f1d13`

## Reproduce

Use the pinned Lean 4.28.0 toolchain and mathlib commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. From the repository root:

```text
lake exe cache get
pwsh -NoProfile -File scripts/check-kernel-paper.ps1
```

The procedure writes the new audit to `validation/run/audit.json`. The source hashes and theorem dependency lists identify the formal surface checked. The manuscript gives the constitutive interpretation in Section 2. Subject identity, completeness of the observation family and an instrument’s connection to the claimed event require independent domain grounds.

## Historical verification

The public v0.3.2 companion was checked against its own sources on 25 September 2026. It recorded 911 of 911 public axiom reports across 51 modules for v51.2. Earlier versioned audit and verification files remain available. [v0.3.2 audit](v0.3.2-audit.json) · [v0.3.1 verification](v0.3.1-verification.md)
