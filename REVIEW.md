Independent review of lana-agents/elliptic-curves PR #788 at dd5ffa75a4d0e8604135feac1c0e51298e9eb1d2

## Scope checked

- Read the PR description and the whole diff (`git diff origin/main...dd5ffa7`: 15 files, +294/−71). All 14 `.lean` files change only docstring/comment prose. No statement, signature, proof, `variable`, or `import` changes. No `sorry`/`admit`/`axiom`/`native_decide`/linter toggles added. CI is green.
- Not superseded: on `main` (`e70086a`), the phrase "at every `n` at which `[n]` is non-constant" and the retirement records do not exist. No other open PR repairs these rows. Related open PRs (#756 on `[NeZero n]` clauses, #765, #817) touch other parts of `### Reach clauses`. They don't conflict with this PR's rule that an explicit propositional binder must be named and an instance argument need not. That rule matches the existing *"Instance arguments are ambient"* text on `main`.

## The `.lean` repairs are correct

- `mulByNEndo` and `nsmul_genericPoint_eq` (`MulByNPullback.lean:349, :407`) take `hn : Transcendental F (n • genericPoint).xCoord` as an explicit argument, and that hypothesis fails at `n = 0`. So the 12 copied sentences, rewritten as "at every `n` at which `[n]` is non-constant", are accurate. I counted 12 sentences in 11 files.
- `weilPairingElt_pow_eq_one_of_gS_n_torsion` and `weilPairingTorsionMuHom_n` take the same explicit `hn`, so their headline repairs are accurate. The 131-column figure for the joined section heading is right (128 without ` -/`); I recomputed both.
- `nsmul_surjective_of_two_ne_zero` takes `[IsAlgClosed F]`, `(h2 : (2 : F) ≠ 0)` and `(hn : n ≠ 0)`. The new title "`[n]`-surjectivity on `E(F̄)`" is true and takes the "names none" branch. The quotations the retirement record makes from the `## Main statements` bullet and from the headline both exist verbatim.
- `PullbackPrincipalityN`: the `## Main statements` list has 8 entries. Seven take `hn : ((n : ℤ) : F) ≠ 0`. `exists_nonsingular_mem_torsion` takes `(n : F) ≠ 0`, and also `n ≠ 1`, which the record leaves out; that omission is harmless. The quoted module-block reach clause exists verbatim. The new title is true.
- The 14 files and 17 repairs add up (11 + 2 titles + 3 in `WeilPairingTranslationSlotHprinN`).
- The README ruling is internally consistent. The non-constancy fails at `n = 0` via `xCoord_zero`. Retiring the "not a condition on the index" clause and the "those four are durable" clause follows from the section's own conviction of `ramificationIdxN_pos`. The citation `MulByNInertia` "names … whole hypothesis list itself or names none of it" exists.

## The defect: the README census is false at the head that would be merged

I re-implemented the seed: the literal `` at every `n` `` over tracked `EllipticCurves/**/*.lean`, with whitespace flattened, split by what follows. It reproduces the PR's table **exactly** at `08096d3` and `ee48553` (279 / 181 / 20 / 5 / 3 / 70). It also gives the "this head" row (282 / 182 / 35 / 5 / 3 / 57) **at `24b8bd5`**, the branch tip before the merge.

But `dd5ffa7` is a merge of `upstream/main` (`e70086a`, 169 commits after `ee48553`) into that tip, and at `dd5ffa7` the same seed returns **358 / 241 / 35 / 5 / 3 / 74**. On `main` itself it returns 355 / 240 / 20 / 5 / 3 / **87** bare. So, as merged:

1. The table row labelled `this head` (282 … 57) is false at the head being merged. The row labelled `(this round's base)` names `ee48553`, but the merge base is `e70086a`.
2. *"The population is unmoved across the three landings … which is why the base row is dated to the last of them and the reading below … needed no re-run"* no longer holds: `main` has gained **17** bare rows since `ee48553`.
3. *"All 70 bare rows … are read"* and *"The residue is 12 rows and it is named"* present the residue as complete. They leave out the 17 bare rows `main` gained after the read, none of which were read. The table and the 70→57 claim both depend on those figures. These are the files whose bare count rises between `ee48553` and `dd5ffa7`, as `ee48553 → dd5ffa7`:
   `Torsion/NDivisionField` 0→6, `FunctionField/PullbackPrincipalityNGeneral` 0→2, `FunctionField/WeilPairingTranslationSlotNondegenerateN` 0→2, `Torsion/TorsionCountCharFree` 0→2, `FunctionField/WeilPairingProductRelationHprinNMu` 0→1, `Torsion/EvenTorsionCountSplits` 0→1, `Torsion/NthPartSeparable` 0→1, `Torsion/StructureFromCount` 0→1, `Torsion/TriplingSeparable` 0→1, and `Torsion/TwoTorsionOrder` 1→2 (one new row from `main`, plus this PR's quotation replacing the repaired title).

In a section that exists to publish falsifiable, sha-keyed figures, a row reading "this head" that the merged head contradicts is the same kind of defect the PR is repairing elsewhere.

## Required changes

1. Fix the `### Reach clauses` census so it is true at the merged head. Either:
   - (a) re-run the seed at the merged base (`e70086a`) and at the new head, and update the table rows; or
   - (b) key the last row to `24b8bd5` (or to the pre-merge base `ee48553` plus this diff) instead of "this head", add a row for the actual merge base `e70086a` (bare **87**), and change "this round's base" accordingly.
2. Correct the "population is unmoved … needed no re-run" sentence. Then either read and classify the 17 bare rows `main` gained after `ee48553`, or name them explicitly as unread residue next to the existing 12.

The `.lean` docstring repairs need no change.

VERDICT: CHANGES NEEDED
