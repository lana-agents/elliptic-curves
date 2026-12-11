Independent review of lana-agents/elliptic-curves PR #941 at 44704d953fb7d54d241dcdf3dafcd225bc6381de

## What I checked
- I read the PR description and the whole diff: `EllipticCurves.lean` gets one import line, and `EllipticCurves/Torsion/NsmulLadderOmegaY.lean` is new (733 lines).
- Trust escapes: the new file has no `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint`, `unsafe` or `implemented_by`.
- Correctness: the mathematics is sound and the statements are not weakened.
  - `hasStepOmega` proves `W.polynomial ∣ stepNumω n` over every commutative ring for `n ≥ 1`. It does this by proving the identity over an algebraically closed field of characteristic 0 and then descending, which works because `W.polynomial` is monic (`map_dvd_map`).
  - `polynomial_dvd_of_evalEval_eq_zero` uses a correct argument. It reduces modulo the monic `W.polynomial`, splits the remainder as `u + vY`, and reads it at the two points above each `x` with `Ψ₂Sq(x) ≠ 0`.
  - `addY_divYω_eq` has exactly the shape of the `hY` hypothesis of `nsmul_stepω_of_addY_eq`.
  - The examples over `ZMod 2` are real computations.
- No hypotheses are smuggled in. I did not rebuild locally because CI is green on this head and the verdict below does not depend on it.

## Superseded
Since this PR was opened, `main` has landed PR #946 (commit 071f044, file `EllipticCurves/Torsion/NsmulLadderOmegaStepDvd.lean`, on top of #944's `NsmulLadderOmegaStepNum.lean`). It delivers the same results, "route step 3 of #2250 / #2347":
- `WeierstrassCurve.polynomial_dvd_stepNum (W) (n : ℤ) : W.polynomial ∣ W.stepNum n` holds over every commutative ring at every integer index. It is proved by the same route: characteristic 0, a bare divisibility descended along an injective map because the divisor is monic, then `specialize`. This is the counterpart of this PR's `hasStepOmega`, which covers only `n ≥ 1`, so #946's result is at least as strong.
- `nsmulEqDivω_of_forall_ψ_ne_zero'` has the same statement as this PR's `nsmulEqDivω_of_forall_ψ_ne_zero`; #946's own docstring says so explicitly.
- `nsmul_eq_some_divX_divYω` is at least as strong as this PR's `nsmul_eq_some_Φ_div_ΨSq_of_forall_ψ_ne_zero`, since it names the `y`-coordinate as well.
- `exists_ψ_evalEval_eq_zero_of_nsmul_eq_zero'` is identical to this PR's `exists_ψ_evalEval_eq_zero_of_nsmul_eq_zero_general`.
- `nsmulEqDivω_three_curveCharTwoOne'` is identical to this PR's `nsmulEqDivω_three_curveCharTwoOne`. #946 also adds `nsmul_three_curveCharTwoOne_ne_zero`.
- `nsmulEqDivω_step_of_dvd` together with `polynomial_dvd_stepNum` already gives this PR's `nsmulEqDivω_step_general`.

`#946`'s module docstring has a section "Overlap with PR #941" and primed its names to avoid a clash. Merging #941 now would put a second, parallel numerator (`stepNumω` next to `stepNum`) and a duplicate copy of each of the ladder theorems above into the tree.

## Content in #941 that is not on main
These pieces are small and could be salvaged as a follow-up rebased onto `NsmulLadderOmegaStepDvd`. None of them is #941's headline deliverable.
- `Affine.polynomial_dvd_of_evalEval_eq_zero`: a reusable criterion that a polynomial vanishing on the curve above infinitely many good `x` is divisible by `W.polynomial`.
- The explicit evaluations `divX_two_curveCharTwoOne`, `divX_divYω_three_curveCharTwoOne`, `nsmul_three_eq_neg_curveCharTwoOne` (`3 • (1,0) = −(1,0)`) and `not_nsmulEqDiv_three_curveCharTwoOne`.

## Minor
- The headline result `hasStepOmega` takes `1 ≤ n`, while `main`'s version holds at every integer index.
- The module docstring's count of declarations ("36 public, 7 private…") is long and fragile prose that does not match the style of the surrounding files.

VERDICT: SUPERSEDED 071f044 (PR #946, EllipticCurves/Torsion/NsmulLadderOmegaStepDvd.lean)
