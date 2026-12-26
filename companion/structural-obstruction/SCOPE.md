# Structural obstruction for a fixed use

Run this optional target from the repository root with the existing Lean 4.28.0 pin.

```sh
lake -d companion/structural-obstruction build ObstructionChecks
```

The package has no external dependencies. Its modules stay outside the v0.3.3
release imports and audit. Theorem 3.1 and §§3.2, 5.2 below refer to the
structural-obstruction revision. The public [v51.4 paper](../../PAPER_REFERENCE.md)
has its own numbering.

## What a substitution defeats

Fix the source identity, the use and its witness rule before choosing a code.
Theorem 3.1 concerns fidelity to that singular performance in that use.
Occupation alone gives no distinguishing pair. These are mathematical failure
tests, with the precise Lean checks indicated below.

| Function | Failure exhibit | Checked scope |
| --- | --- | --- |
| Reference | Change the bearer from L to R at equal readings. Binding to L now refuses. | `KernelRoleTrial.step` tests the bearer. In the bank model, full attribution determines the bearer by projection. |
| Standing | Both readings 8 and 12 may be properly acquired. Only 12 passes threshold 10. An acquisition bit loses that verdict. | `qualification` equates a positive bank verdict with existence of an instance. `false_is_defined` separates a matching low verdict from refusal. |
| Admissibility | Two requirements can hold in different slots without a joint witness. Conversely, two qualifying banks can have disjoint sets of passing routes. | `split_slots` and `verdict_does_not_select` check these two failures. Split slots also change joint qualification. |
| Irreversibility | Keep the three readings at 12 and vary the incoming origin between 0 and 2. Certification at 2 refuses the first and returns true on the second. | `ReportTest.incoming_pair` checks every relay count. The claim concerns attribution to a fixed occurrence. |

## What can be lost alone

In `FixedSource` (§3.2), a bank consists of a bearer bit, an occasion bit and two
route bits. All sixteen preparations are allowed. `J` tests the named route.
`occupied` and `nonconstant` certify a positive instance and a change in verdict.

* `Covers e P` means equal codes imply equal values of profile P. The Init-only
  `collision` tests a value reader directly. The released
  [predicate reader API](../../KernelReference/NecessityRealization.lean)
  remains separate. `drop_iff` quantifies over codes and compares a disputed
  profile with the entire retained profile.
* `R` is the bearer, `A` the untagged route mask, `S` its nonemptiness and
  `I` the full triple. Complete same-use membership determines qualification
  (`member_to_exists`, `standing_from_membership`). Full attribution determines
  all three other profiles (`history_supplies`).
* Keeping only the bearer and mask loses **only attribution**
  (`lose_only_attribution`). The two cases have bearer 0, just route 0 open
  and opposite occasions. In this model none of the other profiles can be lost
  alone. `pairwise_meet` and `no_selector` also show why pairwise intersections
  cannot ensure a single witness for three cases.

In §5.2, `ReportTest.all_remaining` proves agreement for every finite word
without certification on an all-true history, with only the initial origin
varied. `RoleTrial` supplies just the trace and command semantics needed for
that induction. The [equal-log example](../../KernelReference/AuthorizationExample.lean)
concerns raw reports. Here the comparison includes the entire restricted command language.

The target prints the axiom dependencies of sixteen named results. These
checks establish the specified projections and examples. Four-way logical
independence and the full semantic Theorem 3.1 are outside this target.
