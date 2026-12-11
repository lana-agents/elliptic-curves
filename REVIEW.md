Independent review of lana-agents/elliptic-curves PR #932 at 2a66345e60baf6fa2f231e6eaaf68d1eaa927e44

## Scope read

Whole diff `origin/main...2a66345e` (merge base `e70086a`): `EllipticCurves.lean` (+2 imports),
new `EllipticCurves/Torsion/NthPartGaloisTower.lean` (849 lines), new
`EllipticCurves/FunctionField/PullbackPrincipalityNTower.lean` (234 lines), and a 7/4-line docstring
edit to the existing `EllipticCurves/Torsion/NDivisionField.lean`. `git merge-tree --write-tree`
against current `main` (`8e47d99`, which only touches README / PlaceResidueComap prose) is clean.
CI is green on this head; I did not rebuild locally.

## Mathematics and statements: good

* `nthPartX n x₀ = Φₙ − C x₀·ΨSqₙ`; tower `F ⊆ nDivisionField ⊆ nthPartTower ⊆ normalClosure`.
  The three facts consumed by rung 3 (`isGalois_/finiteDimensional_nthPartGaloisField`,
  `card_torsion_eq_sq_nthPartGaloisField`, `exists_nsmul_eq_nthPartGaloisField`) are stated with
  honest hypotheses; nothing vacuous.
* The new argument `eval_Ψ₂Sq_ne_zero_of_root_nthPartX` is correct: a root `r` of `Ψ₂Sq` gives an
  `F`-rational 2-torsion point `P=(r,y)`, `ΨSqₙ(r) ≠ 0` (coprimality) makes `n•P` affine with
  x-coordinate `x₀`; even n ⇒ `n•P=0` contradiction, odd n ⇒ `x₀=r` contradicting `Ψ₂Sq(x₀)≠0`.
* Headlines `exists_nsmul_divisor_eq_divisor_mulByNEndo_general` / `exists_gS_n_general` instantiate
  `…_of_galois` / `exists_gS_n` directly. The extra hypothesis `Ψ₂Sq(x) ≠ 0` is genuine (separability
  of the first floor fails at 2-torsion x₀ for n=2) and is openly scoped; the `…_of_odd` forms
  discharge it via `eval_Ψ₂Sq_ne_zero_of_eval_preΨ_eq_zero_of_odd`, so at odd n no hypothesis on the
  point beyond n-torsion remains. The `Transcendental` argument is data appearing in the conclusion
  (`mulByNEndo n h`), not a smuggled assumption.
* The two `example`s really do restate `exists_nsmul_divisor_eq_divisor_mulByThreeEndo_general` /
  `exists_gS_three_general` and derive them via `mulByNEndo_three`.
* Non-vacuity: n=4 and n=6 on `y² + y = x³` at `(0,0)`; the n=6 negative over ℚ
  (`X⁹ − 24X⁶ + 3X³ + 1` has no rational root, via integrality and `d ∣ 1`) is a real proof.
* Census claims checked: 42 public, 23 named private + 2 anonymous private instances in the tower
  file — matches source.

## Trust / hygiene: clean

No `sorry`, `admit`, `axiom`, `native_decide`, `set_option` or linter disabling in the diff
(`decide` only on `Odd 3` / `4 ≠ 0` / `6 ≠ 0`; `monicity!` once). The `NDivisionField` edit fixes a
genuinely false sentence on main (`TriplingGaloisTower.lean` has 0 `set_option`s; the 400000 note
is in `PullbackPrincipalityThreeGeneral.lean:61`).

## Supersession

Not on `main` (main's README only mentions these names when describing the clash with #937).
**However, open PR #937 (`EllipticCurves/Torsion/NthPartTower.lean`, head `6ae2b3f5`) builds the
same tower with 36 identical public names in `WeierstrassCurve.Affine`**; main's own README
documents that merging both breaks the build (`environment already contains
'WeierstrassCurve.Affine.nthPartYPoly'`). #932 is the superset (tower + rung-4 headline), so I do
not consider #932 superseded, but the manager must not land both: if #932 lands, #937 should be
closed (or vice versa).

## Problems that must be fixed (prose contradicts the diff)

1. `NthPartGaloisTower.lean`, `## ⚠️ What is *not* here`, last bullet: *"**Nothing is re-proved and
   no landed file is edited.**  The only change outside these two new modules is the two `import`
   lines `EllipticCurves.lean` needs."* — false at this head: the PR also edits the landed
   `EllipticCurves/Torsion/NDivisionField.lean` (one docstring paragraph). Reword to name that
   edit (e.g. "...and, outside them, one docstring paragraph of `NDivisionField` correcting a
   mis-attributed heartbeat note"), or drop the clause.
2. PR description: *"Three paths, 1083 lines added and 0 removed; both new files are pure
   additions and `EllipticCurves.lean` takes two pure-insertion `import` lines"* — false at this
   head (four paths, +1092/−4, `NDivisionField.lean` modified). Update the description so the
   merged record is accurate.

Optional (non-blocking): in the new `NDivisionField` paragraph, "the heartbeat cost the five-layer
tower records" is confusing, since the very next sentence says the tower file records no such cost;
"the heartbeat cost recorded for the five-layer `n = 3` tower" (or naming
`PullbackPrincipalityThreeGeneral` up front) would read correctly.

VERDICT: CHANGES NEEDED
