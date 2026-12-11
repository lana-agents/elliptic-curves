Independent review of lana-agents/elliptic-curves PR #767 at b08bbdb3a3e4f17c311fc717b127756c13d4bfff

## Scope reviewed
I read the whole diff of `origin/main...b08bbdb` (merge-base `e70086a`, which is the current `main`): 8 files, +372 / −19.
- New module `EllipticCurves/FunctionField/DivisorProjBaseChange.lean` (+277) and its `import` line in `EllipticCurves.lean`.
- Docstring-only edits to 6 existing files: `FunctionFieldBaseChange`, `WeilPairingAlternating`,
  `WeilPairingAlternatingAssemblyN`, `WeilPairingAlternatingBaseChange`, `WeilPairingAlternatingTwo`,
  `WeilPairingEltBaseChange`. These edits change no code.

## Mathematics / statements
- `norm_map`: `Algebra.norm S[X] (CoordinateRing.map W' f a) = (Algebra.norm R[X] a).map f` for any ring hom
  `f : R →+* S`. This is correct and general, and the proof is honest (`exists_smul_basis_eq` + `norm_smul_basis` + `simp` with `map_*`).
- `deg_map`: `deg` is invariant under base change along a field hom. Correct (it uses `natDegree_map` for an injective map).
- `ordInfty_functionFieldMap`: `ordInfty (functionFieldMap g) = ordInfty g` with no hypotheses. Correct. The proof goes
  through `ordInfty_eq_sub` with a mapped `IsLocalization.sec` witness, so it is not definitional junk. At `g = 0` both
  sides are `0`, as the docstring says.
- `projUnder` / `ramificationIdxProj` are defined by `Option.map`/`Option.elim` over `HeightOneSpectrum.under`, with the factor `1` at infinity.
  `divisorProj_functionFieldMap` (LiesOver form), `_under_apply_some` and `divisorProj_functionFieldMap_under`
  (all points) are the right statements. They are not weakened: `g ≠ 0` matches the hypothesis of the merged affine
  `ord_functionFieldMap`, and `[Module.Finite F K]` is needed for `under`, as in `DivisorBaseChange`. No hypothesis makes
  anything trivial.

## Trust / checks
- No `sorry`, `admit`, `axiom`, `native_decide`, `nolint` or `set_option linter` anywhere in the diff.
- I built it locally: `lake build EllipticCurves.FunctionField.DivisorProjBaseChange` succeeded.
  `#print axioms` on `divisorProj_functionFieldMap_under` and `norm_map` gives `[propext, Classical.choice, Quot.sound]`.
- I checked the module docstring's census on the elaborated environment. The module has 16 constants (13 source declarations +
  `projUnder._proof_{1,2,3}`). `IsElliptic` appears in 11 of the 16 and in 10 of the 13 source declarations. That is exactly what the docstring claims.
- The `@[simp]` omission on `divisorProj_functionFieldMap_apply_none` is explained, and no linter is disabled for it.

## Prose edits in existing files
I spot-checked them and they are accurate:
- The declarations named in `WeilPairingAlternatingAssemblyN` exist (`WeilPairingAlternatingTwo:308`, `...Three:323`). Replacing
  line-number anchors with declaration names is an improvement.
- `DivisorBaseChange`'s `under`-forms do write `[Module.Finite F K]`.
- `DivisorBaseChange:196` does contain "no statement below has a `W.Point` in it".
- `FunctionFieldBaseChangeN` does carry the `Point.map` bridge.
The added paragraphs are verbose, but they follow the "retired clause" convention the surrounding files already use.

## Supersession
- None of `ordInfty_functionFieldMap`, `projUnder`, `ramificationIdxProj`, `divisorProj_functionFieldMap*`, `deg_map` or
  `CoordinateRing.norm_map` exists on `main`.
- No other open PR transports `divisorProj` or `ordInfty`. I scanned the open PR list and found only docs and torsion PRs; `#812`
  touches `DivisorBaseChange` docs only.

## Non-blocking issue: the PR description is inaccurate about scope
The description says *"Two files, one hunk each, `+273 / −0` against `046022d` … No existing file is edited"*.
That is false at this head. The branch also edits the docstrings of the 6 existing files listed above (+372 / −19 in total
against current `main`), and the base it quotes (`046022d`) is stale. All the extra edits are docstring-only and correct,
so this does not affect what lands in the tree. But if the description becomes the squash commit message, the
manager should correct those sentences (or not reuse them).

VERDICT: APPROVE b08bbdb3a3e4f17c311fc717b127756c13d4bfff
