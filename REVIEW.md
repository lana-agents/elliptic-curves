Independent review of lana-agents/elliptic-curves PR #931 at 92eee499b8feb02a2a4ccf9221423ee9cc00a04f

## What I checked
- Read the PR description and the whole diff: one new module, `EllipticCurves/Torsion/OddCharTwoLadderObstruction.lean` (392 lines), plus one root import line.
- Hygiene is clean. There is no `sorry`, `admit`, `axiom` or `native_decide`, and no linter is disabled. `decide +kernel` is used only for the
  `IsElliptic` instance over `ZMod 2`, which matches the recipe in `TwoTorsionCharTwo`. I built locally: the module and
  `NsmulLadderOmega` both build, and a file importing both elaborates. `#print axioms` on
  `not_nsmul_one_eq_div_of_two_eq_zero` and `addY_self_div_eq_zero_of_two_eq_zero` gives
  `[propext, Classical.choice, Quot.sound]`. CI is green.
- The Lean statements are true and not weakened. They are also mathematically trivial: each is `rw [divY, h2, div_zero]`
  or follows from it in a line or two.

## Findings

### 1. The headline theorem is already on `main`, verbatim
`WeierstrassCurve.Affine.divY_eq_zero_of_two_eq_zero` is already declared at
`EllipticCurves/Torsion/NsmulLadderOmega.lean:176` (landed in #866). It has the same namespace, the same signature
(`(h2 : (2 : F) = 0) (n : ℤ) : W.divY x y n = 0`) and the same proof. The PR declares it again at
`OddCharTwoLadderObstruction.lean:239`, and the root `EllipticCurves.lean` imports both modules. Lean accepts this
(I checked: no import clash), but the tree now has two declarations of one theorem under one fully-qualified name in two
modules, and the PR never mentions the existing one.

### 2. The "route (a) is impossible at `divY`" finding is already on `main`, and so is the refutation of `addY_self_eq_div`
- `NsmulLadderOmega`'s module docstring already says that the `(2 : F) ≠ 0` comes from the `/ 2` in `divY`'s
  definition. It says `divY` "is identically `0`, at every index and at every point", and that `divT` carries no sign
  information at `2 = 0`. It already proposes the replacement representation `divYω = ωNumₙ/ψₙ³`, and it proves both
  base cases (`nsmulEqDivω_one`, `nsmulEqDivω_two`) with no `h2`. It also refutes `NsmulEqDiv` at `n = 2` on
  `curveCharTwoOne` (`not_nsmulEqDiv_two_curveCharTwoOne`).
- `DoublingOmega.addY_self_eq_div_ne_curveCharTwoOne` already refutes `addY_self_eq_div` at `2 = 0` at a concrete point,
  using the same right-hand-side expression. The PR's `addY_self_div_eq_zero_of_two_eq_zero` plus `addY_self_zero_zero`
  repeat this on a different curve.
- The `NsmulLadderOmegaStep*` modules already run route step 3 of #2250 (the `ω` ladder step), and the open PR #941
  (`NsmulLadderOmegaY`) continues it.

The PR's prose presents the obstruction as new ("this file is that answer", "the obstruction as a theorem rather than
as a remark"). It says a route (b) "must therefore replace the REPRESENTATION of the `y`-coordinate" as if that work
were unopened. In fact the tree is already doing exactly that, and the file cites none of `NsmulLadderOmega`,
`divYω`, `DoublingOmega`, `NsmulLadderOmegaStep` or `TorsionCountCharFree`: grep finds 0 occurrences. A future
round reading this file would be misled about where the work stands.

### 3. The `h2`-walk and route analysis leave out obstructions `main` already has
- `TorsionCountCharFree.not_isCoprime_preΨ_preΩ_of_two_eq_zero` already shows that the landed separability route
  (`isCoprime_preΨ_preΩ_of_odd`, which is in the PR's own cone) is false at `2 = 0`. That docstring addresses
  `#2340` directly. It also points to `separable_Ψ₃_of_two_eq_zero` as a working alternative.
- `FreeThreeCharTwo` and `MatrixRepThreeCharTwo` already deliver the `ℓ = 3` characteristic-2 Tate-module and matrix
  statements.

The PR's route decision rests on the claim that "46 of the 49 reach a ladder leaf … the `y`-halving is … the route".
It does not take into account that a second, independent route-(a) obstruction (the coprimality step) and an `h2`-free
`y`-representation already exist. So the "route decision" section is incomplete, and the obstruction it claims to
establish is already known.

### 4. Smaller points
- The module docstring says "⚠️ **Nothing here is a defect report.**" and then, a few lines later, "Three of the four
  are ONE defect". These contradict each other.
- The leaf table and the cone partition are a textual measurement keyed to `a10ead64` with `file:line` coordinates.
  The PR itself says the method is a lower bound. Publishing 49 coordinates in a module docstring is fragile, and it
  repeats work the `NsmulLadderOmegaStep` docstrings already do (that file already names the leaf set `divY_one`,
  `addY_self_eq_div`, `nsmul_step`'s `hT`/`hY`).
- Genuinely new material, all small: `divY_eq_divY_of_two_eq_zero`, `divY_ne_of_two_eq_zero`,
  `not_nsmul_one_eq_div_of_two_eq_zero` (base case `n = 1` refuted at a point with `y ≠ 0`), the `y² + y = x³` / `ZMod 2`
  certificates, the `equation_iff_sq` counterexample at `x = 1`, and the item-6 observation about
  `continuous_galoisRepMatrix`, which I checked: it is parametric in `b` and binds neither hypothesis. These are correct
  but marginal. I checked the certificate arithmetic: `2 • (0,0) = (0,1)` on `y² + y = x³` over `ZMod 2`, so the `y`-coordinate is `1`.

## Required changes
1. Delete the duplicate `divY_eq_zero_of_two_eq_zero` and import and use `NsmulLadderOmega`'s declaration instead (or
   do not restate it at all).
2. Rewrite the module docstring so it builds on what `main` already has, citing `NsmulLadderOmega` (with
   `divYω`, `nsmulEqDivω_one/two`, `not_nsmulEqDiv_two_curveCharTwoOne`), `DoublingOmega.addY_self_eq_div_ne_curveCharTwoOne`,
   `NsmulLadderOmegaStep*` (and the open PR #941), and `TorsionCountCharFree.not_isCoprime_preΨ_preΩ_of_two_eq_zero`. Stop presenting
   the `divY` obstruction and the "replace the representation" route as new or unopened. Either fold the route
   decision into the existing `divYω` programme or say plainly where it differs.
3. Drop `addY_self_div_eq_zero_of_two_eq_zero` and `addY_self_zero_zero`, or justify them against the existing
   `addY_self_eq_div_ne_curveCharTwoOne`.
4. Fix the self-contradiction "Nothing here is a defect report" / "ONE defect".
5. After 1–3, the genuinely new content is the `n = 1` refutation at `y ≠ 0`, the `equation_iff_sq` counterexample
   and the `fibreY_injective`/item-6 remarks. Put them where they belong, for example next to `NsmulLadderOmega`'s
   non-vacuity section, with a docstring sized to them.

VERDICT: CHANGES NEEDED
