# Triage of open PRs in lana-agents/elliptic-curves

Against `origin/main` = `5f1a8d7`. All 40 open PRs are from this repo (no fork PRs). Merge-cleanliness is from `git merge-tree --write-tree origin/main <head>`. Nothing was built with Lake; "VALUABLE" is by diff and `git grep` only.

Classes: SUPERSEDED = already on `main` or respun elsewhere; OBSOLETE = README/meta-documentation about review rounds or census methodology, or `main` went another way; VALUABLE = real content not on `main`.

| PR | title (short) | class | reason / superseding ref | size | clean merge? | stack |
|---|---|---|---|---|---|---|
| 961 | fix FreeThreeCharTwo: 7 call sites after `#2356` rename | SUPERSEDED | Hotfix `3daba9b` is on `main` and makes the identical 7-line rename (`..._three_pow_mul_self_of_two_eq_zero`). | 1 file, +7/-7 | clean | none |
| 931 | Torsion: refute `n=1` halved rung in char 2 (`not_nsmulEqDiv_one_of_two_eq_zero`, `(1,1)` on `curveCharTwoOne`) | VALUABLE | None of its new decls are on `main`. Only touches `NsmulLadderOmega*`. Title and body are stale: the last commit dropped `OddCharTwoLadderObstruction`, so the title/body need rewriting. Not compiled here. | 3 files, +48/-11 | clean | none; 5 commits incl. a main merge, so squash |
| 887 | docs SubfieldAut: prefix-census rekey (`#2303`) | SUPERSEDED | `ab3d3ab` (`#2303` round 2, paid by subtraction) is on `main`. | 1 file, +51/-20 | conflict | duplicate-topic with 883 |
| 883 | docs SubfieldAut: closure-table row (`#2300`) | SUPERSEDED | `e7813f8` fixed this row. `main` already has `107 / 2838 / 159` and "factor of 18" (`SubfieldAut.lean` lines 50, 107). | 1 file, +52/-19 | conflict | duplicate-topic with 887 |
| 876 | docs README: re-key `## Main *` absence census | OBSOLETE | Census-methodology churn. | README +36/-1 | conflict | none |
| 819 | feat PullbackPrincipalityNRationalTorsion: general-`n` Galois package | SUPERSEDED | All 18 of its new theorems are on `main`. The file exists on `main` via `3f9e323`, `8ce611b` and `7fd2822`. | 3 files, +935/-1 | conflict | none |
| 817 | docs README + PullbackPrincipalityTwoRationalTorsion: hypothesis-absence clause | OBSOLETE | The one false row it repaired is already repaired on `main` (`PullbackPrincipalityTwoRationalTorsion.lean:121` now names `residueDegreeTwo_eq_one_of_residueDegreeProj_eq_one`). The rest is README ruling churn. | 2 files, +152/-1 | clean | none |
| 812 | docs DivisorBaseChange: recogniser blind spots | OBSOLETE | Census-recogniser meta-doc inside a module docstring. | 1 file, +164/-1 | clean | none |
| 811 | docs README: cross-branch quotation exposure | OBSOLETE | Review-process meta-doc. | +241 | clean | README-only |
| 810 | docs README: neighbour-population stem census | OBSOLETE | Review-process meta-doc. | +81/-4 | conflict | README-only; refers to 792 |
| 809 | docs README: hunk-coordinate frame | OBSOLETE | Review-process meta-doc. | +158 | clean | README-only; names the PR #792 head |
| 802 | docs README: reviewing touch-test | OBSOLETE | Review-process meta-doc. | +193/-4 | conflict | README-only |
| 792 | docs README: merge gate instrument | OBSOLETE | Review-process meta-doc. | +211 | clean | README-only |
| 791 | docs README: render-gate parser pin | OBSOLETE | Review-process meta-doc. | +135/-1 | clean | README-only |
| 787 | docs README: gate-line right end | OBSOLETE | Review-process meta-doc. | +154 | clean | README-only |
| 783 | docs README: seven-char sha not fetchable | OBSOLETE | Review-process meta-doc. | +155/-9 | conflict | README-only |
| 780 | docs README: squash-concatenation landing mode | OBSOLETE | Review-process meta-doc. | +116 | clean | README-only |
| 777 | docs README: seed fence atom rule | OBSOLETE | Review-process meta-doc. | +44 | clean | README-only |
| 774 | docs README: commit-message provenance | OBSOLETE | Review-process meta-doc. | +68 | clean | README-only |
| 765 | docs README: 3-smooth index axis | OBSOLETE | Census meta-doc. | +39 | clean | README-only |
| 756 | docs README: `[NeZero n]` register | OBSOLETE | Census meta-doc. | +128 | clean | README-only |
| 754 | docs README: owner-keyed population claims | OBSOLETE | Census meta-doc. | +131 | clean | README-only |
| 752 | docs README: "arbitrary field" census recogniser | OBSOLETE | Census meta-doc. | +82/-16 | clean | README-only |
| 749 | docs README: in-bucket span test | OBSOLETE | Census meta-doc. | +132 | clean | README-only |
| 746 | docs README: nosource bucket | OBSOLETE | Census meta-doc. | +202 | clean | README-only |
| 741 | docs WeilPairingTranslationSlotHprinN: `ωₙ` census unit | OBSOLETE | Census-unit clarification of a docstring paragraph. The census it clarifies is itself meta. | 1 file, +17/-5 | clean | none |
| 668 | docs README: module-block bullet house form | OBSOLETE | README ruling churn; 274 commits behind. | +69/-5 | conflict | README-only |
| 648 | docs WeilPairingAlternatingBaseChangeN data-argument clearance | SUPERSEDED | `3dfb529` (same title text, on `main`). | 1 file, +8/-3 | conflict | none |
| 645 | docs WronskianSeparable block repair (fix round) | SUPERSEDED | `e148e56` on `main`. | 1 file, +41/-12 | conflict | 645 contains 644's commit plus 2 more; duplicate of 644 |
| 644 | docs WronskianSeparable block repair | SUPERSEDED | `e148e56` on `main`, and 645 is its respin. | 1 file, +34/-9 | conflict | see 645 |
| 541 | docs Fixtures: thirteen of fourteen | SUPERSEDED | `cb2901b` on `main`. `Fixtures.lean` already says "thirteen". | 1 file, +23/-9 | conflict | none |
| 514 | refactor: collapse `ℚ` non-vacuity blocks | SUPERSEDED | `1c01542` (rung 5 `ℚ` certificate via splitting cubic and root-halving) is on `main`. | 2 files, +172/-140 | conflict | none |
| 507 | feat: `hprin` at `n=2` over arbitrary field | SUPERSEDED | `dcc912e` (same title) is on `main`. The general-`n` form is in `PullbackPrincipalityNRationalTorsionHprin` (`3f9e323`). The `_of_card_torsion_two` names are absent but redundant. | 2 files, +600 | conflict | none |
| 504 | feat: alternating assembly at general `n` | SUPERSEDED | `WeilPairingAlternatingAssemblyN.lean` is on `main`. `4ad5475` landed the `μ`-valued twins and the smooth corollary (`#1334`). | 2 files, +438 | conflict | none |
| 499 | feat: alternating workhorse at general `n` | SUPERSEDED | `fd9f997` is on `main`. Its decls (`translatePointEndo_algebraMap_base`, `translateEndo_eq_self_of_mul_algebraMap_*`) are in `WeilPairingAlternatingWorkhorseN` and `ConsumerN`. It merges clean but would duplicate declarations. | 2 files, +488 | clean (but duplicates) | none |
| 493 | docs: 23 scope bullets blame `#404`'s `ωₙ` | SUPERSEDED | `8b6571b` (`ωₙ` is not the rung-6 gate where `hprin` is a hypothesis) is on `main`. 23 files, conflicts everywhere. | 23 files, +251/-30 | conflict | none |
| 484 | docs README: `Basic.lean` not entry point | OBSOLETE | `main`'s `Basic.lean` docstring already says it is not the root module. Only a README tree-line remains. | +14/-1 | conflict | pair with 481 |
| 483 | docs SubfieldAut import census | SUPERSEDED | `e3c0db2` and `dfc2d17` landed it. `60e3031` states "PR #483 is a SUPERSEDED ROUND". | +96 | conflict | none |
| 481 | docs Basic: module docstring claims consumption | SUPERSEDED | `main`'s `Basic.lean` docstring has been rewritten with the same correction. | 2 files, +40/-11 | conflict | pair with 484 |
| 471 | refactor: `Subfield.autMulEquivOfEq` to a leaf | SUPERSEDED | `autMulEquivOfEq` is already defined in `Galois/SubfieldAut.lean:499`. `MulByNGaloisGroup` docs on `main` describe it as curve-free. | 4 files, +187/-52 | conflict | none |

## Counts
- SUPERSEDED: 16 (961, 887, 883, 819, 648, 645, 644, 541, 514, 507, 504, 499, 493, 483, 481, 471).
- OBSOLETE: 23 (the 19 README-only PRs listed under Stacks, plus 812, 817, 741, 484).
- VALUABLE: 1 (931). Total 40.
- UNSURE: 0.

## Stacks
No PR's head is another PR's base, since all target `main`. The overlaps are:
- 644 and 645 are the same change (645 contains 644's commit); both are superseded.
- 883 and 887 both edit `SubfieldAut.lean`; both are superseded.
- 481 and 484 are the same `#1291` fix; both are superseded or obsolete.
- The README-only PRs (876, 811, 810, 809, 802, 792, 791, 787, 783, 780, 777, 774, 765, 756, 754, 752, 749, 746, 668) cross-reference each other, e.g. 809 names the 792 head. They would conflict pairwise if landed, which is another reason to close the lot.

## VALUABLE, recommended landing order
1. **#931**: small and clean, in `Torsion/NsmulLadderOmega*`. Before landing, retitle it to the actual content (the `n=1` refutation), squash it, and run `lake build` on the three files. This was not compiled during triage.

Caveats: the SUPERSEDED rows for 507/504/499/819 rest on declaration-name greps plus same-title commits on `main`. A few names, such as `*_of_card_torsion_two` in 507 and `exists_weilPairingMu_self_eq_one_of_hprin_of_nsmul_eq` in 504, are absent from `main`. I judged them redundant given the general-`n` replacements (`3f9e323`, `4ad5475`). Re-check only if someone needs those exact names.
