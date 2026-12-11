Independent review of lana-agents/elliptic-curves PR #788 at f6734efecbd5b2c1057b2139b56d8664bd87ede1

Second-round review. Round 1 (branch `reviews/elliptic-curves-pr788`, at `dd5ffa7`) asked for CHANGES NEEDED because the README `### Reach clauses` census was false at the merged head.

## Round-1 required changes: both are done

1. **The census is re-keyed and true.** I re-ran the seed myself: the literal `` at every `n` `` over tracked `EllipticCurves/**/*.lean`, with whitespace flattened, split by what follows into ` with` / ` at which` / ` in char` / `, on the transcendence` / bare.

   | ref | seed output | README row |
   |---|---|---|
   | `ee48553` | 279 / 181 / 20 / 5 / 3 / 70 | matches |
   | `24b8bd5` | 282 / 182 / 35 / 5 / 3 / 57 | matches |
   | `e70086a` | 355 / 240 / 20 / 5 / 3 / 87 | matches |
   | `8e47d99` | 355 / 240 / 20 / 5 / 3 / 87 | matches |
   | `f6734ef` (this head) | 358 / 241 / 35 / 5 / 3 / 74 | matches |

   `main` has since moved to `3bdd731` (2 commits after `8e47d99`). The seed returns 87 there too. A trial merge of `f6734ef` with `3bdd731` (`git merge-tree`) returns 358 / 241 / 35 / 5 / 3 / 74. So the "this head" row stays true if this is merged onto the current `main`.

2. **The "unmoved … needed no re-run" sentence is corrected and the new rows are read.** That sentence is now scoped to `ee48553`. The new text says that the first merge left a stale row in place. It also records that `main` gained 87 − 70 = 17 bare rows, made up of 18 added and 1 dropped (the `NsmulSurjective` row was reworded). Comparing bare counts per file between `ee48553` and `8e47d99`, and between `24b8bd5` and `f6734ef`, gives the same 9 files and +17 the PR lists (NDivisionField 6, PullbackPrincipalityNGeneral 2, WeilPairingTranslationSlotNondegenerateN 2, TorsionCountCharFree 2, and 1 each in WeilPairingProductRelationHprinNMu, EvenTorsionCountSplits, NthPartSeparable, StructureFromCount and TriplingSeparable). The classification sums correctly: 1 + 5 + 1 + 7 + 2 + 2 = 18. The arithmetic for "74 = 56 untouched + 18" is also right.

   I spot-checked the classifications against the source at this head:
   - NDivisionField:50 ("it is `3` at every `n`") counts field extensions. It is not a reach clause. Correct.
   - The StructureFromCount:141 and WeilPairingTranslationSlotNondegenerateN:99 rows carry their qualifiers after a comma or `**`. Correct.
   - The "true" rows are right. `mem_preΨ_union_Ψ₂Sq_of_mem_torsion'`, `fibreEquivTorsion` (both copies), `mem_torsion_baseChange_of_nsmul_eq_zero` and `exists_nsmul_some_of_hasXCoordFormula_of_root` bind no explicit condition on `n`. The unprimed `mem_preΨ_union_Ψ₂Sq_of_mem_torsion` binds only `h2`.
   - The convicted rows are right. `separable_preΨ_mul_Ψ₂Sq` binds `h2` and `hn`, so its headline "is separable at every `n`" over-reaches. The PR states openly that this row and NDivisionField:292 are not repaired.
   - `card_torsion_le_sq'` binds `hn`, so the TorsionCountCharFree:63 row belongs in the residue as stated.

## Rest of the diff

- The non-README changes from merge base `8e47d99` to `f6734ef` are byte-identical to the round-1-reviewed changes from `e70086a` to `dd5ffa7`. I compared the two diffs with `diff` and found no difference. Round 1's verdict on the `.lean` repairs therefore carries over: they are prose-only and accurate. That covers the 17 repairs, the non-constancy ruling, and the retirement records.
- The fix commit touches only `README.md`. It adds no `sorry`/`admit`/`axiom`/`native_decide`/linter changes, and neither does the rest of the diff.
- It is not superseded. No commit on `main` makes this change, and among the open PRs mentioning "at every" (#819, #937, #931, #765, #876, #932, #777, #741, #810) none repairs these rows or rules on non-constancy.

## Non-blocking notes

- The README still names 14 residue rows and 2 convicted rows as unrepaired. That is disclosed, which is acceptable for a PR scoped to "17 of the 70".

VERDICT: APPROVE f6734efecbd5b2c1057b2139b56d8664bd87ede1
