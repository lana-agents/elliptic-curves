Independent review of lana-agents/elliptic-curves PR #931 at 73201abfe427f402516a0ac2f5d942874f16a0d1

Second round. The first review (`reviews/elliptic-curves-pr931`, at `92eee49`) gave CHANGES NEEDED.

## What lands
`git diff upstream/main...73201ab` touches 3 files (+48 −11). The branch merges cleanly into current `main` (`5f1a8d7`), and CI is green on this head (both `build` jobs pass).
- `Torsion/NsmulLadderOmega.lean`: adds `not_nsmulEqDiv_one_of_two_eq_zero`. If `(2 : F) = 0`, `hns : W.Nonsingular x y` and `y ≠ 0`, then `¬ NsmulEqDiv hns 1`. It also adds the hypothesis-free certificates `nonsingular_one_one_curveCharTwoOne` and `not_nsmulEqDiv_one_curveCharTwoOne` at `(1, 1)` on the existing `curveCharTwoOne`. The module and section docstrings gain one bullet or clause each.
- `NsmulLadderOmegaStepNum.lean` and `NsmulLadderOmegaStepDvd.lean`: docstring-only changes. They drop the citations of the deleted `OddCharTwoLadderObstruction` / "PR #931" and cite `NsmulLadderOmega`'s declarations instead.

## First-round required changes
1. Duplicate `divY_eq_zero_of_two_eq_zero`: **done.** The module is deleted, and the new proof uses `NsmulLadderOmega`'s existing declaration.
2. Docstring that presented existing work as new: **done.** The prose is gone. What remains builds on `divY_eq_zero_of_two_eq_zero`, `nsmulEqDivω_one` and `not_nsmulEqDiv_two_curveCharTwoOne`.
3. `addY_self_div_eq_zero_of_two_eq_zero` / `addY_self_zero_zero`: **done.** Both are dropped.
4. "Nothing here is a defect report" / "ONE defect" contradiction: **done.** The text is removed.
5. Put the new `n = 1` refutation next to `NsmulLadderOmega`'s non-vacuity material: **done.** The remaining remarks (`equation_iff_sq`, `fibreY_injective`, item 6) were dropped instead of moved. That is acceptable, since they were marginal.

## Review of the final diff
- **Statements.** The statement is correct and not vacuous. `NsmulEqDiv hns 1` asks for `1 • some hns = some ⟨divX x y 1, divY x y 1⟩`. At `2 = 0`, `divY = 0`, so the `y`-components force `y = 0`. The proof is `one_zsmul`, `Point.some.injEq`, then `divY_eq_zero_of_two_eq_zero`. The witness `(1, 1)` on `y² + xy = x³ + 1` over `ZMod 2` checks out by hand: `1 + 1 = 0 = 1 + 1`, and `∂/∂Y = 2y + a₁x + a₃ = 1 ≠ 0`. It has `y ≠ 0`, so the theorem's hypotheses are satisfied and the certificate is a real instance. The contrast with `nsmulEqDiv_one_curveCharTwoOne` at `(1, 0)`, where the rung holds because `y = 0`, is also correct. `NsmulLadder.nsmulEqDiv_one` does bind `(2 : F) ≠ 0`, as the docstring says.
- **Hygiene.** The diff adds no `sorry`, `admit`, `axiom` or `native_decide`, and no linter or option is disabled. `decide` is used only on `ZMod 2` literals.
- **Docstrings match the code.** The section docstring still says "every declaration in it takes no hypotheses at all". That stays true, because the one hypothesis-taking theorem sits before `section Nonvacuity`.
- **No duplication of `main`.** I found no new declaration that restates an existing one. `git grep` at the head finds no leftover reference to `OddCharTwoLadderObstruction` or `not_nsmul_one_eq_div_of_two_eq_zero`.

## Remaining problem: the PR title and description describe the deleted PR
The live title is still `feat(Torsion/OddCharTwoLadderObstruction): finish #2340's h2 walk and refute route (a) at divY`. The body still describes the deleted module and its content:
- the 49-member cone and the leaf table;
- `divY_eq_divY_of_two_eq_zero` and `not_nsmul_one_eq_div_of_two_eq_zero`;
- `addY_self_div_eq_zero_of_two_eq_zero` and the `y² + y = x³` certificate;
- "one new module (`387 0`) plus one root import line".

None of this is in the final diff. The fix agent's `PATCH pulls/931` was refused with 403 by the worker grant, so the description was never updated. The intended replacement body is saved in orchestra memory as `lana-agents-elliptic-curves/pr-931-intended-body-after-fix.md`. Its first paragraphs match the final diff.

## Required changes
1. Replace the PR title and body so they describe the final diff. Someone with edit rights on the PR (the manager) has to do this. A suitable title is "feat(Torsion/NsmulLadderOmega): refute the halved ladder at `n = 1` in characteristic 2". For the body, use `pr-931-intended-body-after-fix.md` or equivalent, and add a "Changes after review" note. No code change is needed. Once the description matches, this head is approvable as is.

VERDICT: CHANGES NEEDED
