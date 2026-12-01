import Lib.Shimura.ThetaModuli.UniversalFamily

/-!
# Peak charts of a theta torus at a complex point

The construction of a family of theta-embedded abelian schemes from points
(`New.Variety.exists_thetaFamily_of_points`) asks, at every point of the base, for the peak pattern
of the charts: for every torsion class `s` an index `o` such that the point lies in the chart `k`
of the bundle of `l` whenever `l + k` is `o`, `-o` or `s - o`. Over an arithmetic base this is
proved at closed points by good reduction. Here it is proved at a complex point, with no
arithmetic: the trivial valuation of `ℂ` has good reduction
(`New.ThetaTori.ThetaTorus.hasGoodReduction_one`), so the theta constants of largest valuation
(`New.ThetaTori.ThetaTorus.exists_forall_valuation_thetaCoord_zero_le`) are the nonzero ones.

## Main statement

* `New.Variety.ThetaNull.hasPeakCharts_of_isHomogeneousCoords`: if the theta values of a theta
  torus at the lifts of the level points are homogeneous coordinates of a complex point `t` for the
  bundles `c ω`, then the charts cover `t` in the peak pattern.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New ThetaTori

namespace New.Variety.ThetaNull

variable {E V : Type} [Field E] [CMBase E] [FinComplexSpace V] {D : PEL E}
  {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ}

/-- **Peak charts at a complex point.** Let `x` be a theta torus and `t` a complex point of `S`
at which, for each level torsion point `ω`, the theta values of `x` at the lift of `ω` are
homogeneous coordinates for the bundle `c ω`. Then for every `s` in the torsion group there is
`o` such that `t` lies in the chart `k` of the bundle of `l` whenever `l + k` is `o`, `-o` or
`s - o`: the theta constants of index `o`, `-o`, `s - o` do not vanish. -/
theorem hasPeakCharts_of_isHomogeneousCoords (x : ThetaTorus D g ℓ V) {S : Scheme}
    {t : Spec (CommRingCat.of ℂ) ⟶ S} {c : D.levelTorsion → LineBundle S D.dualTorsion}
    (hx : ∀ ω : D.levelTorsion,
      (c ω).IsHomogeneousCoords t fun j : D.dualTorsion ↦ x.thetaCoord j (x.torsionLift ω)) :
    HasPeakCharts c t := by
  intro s
  -- for the trivial valuation the theta constants of largest valuation are the nonzero ones
  let v : Valuation ℂ NNReal := 1
  have hvT : v (Nat.card D.dualTorsion) = 1 := by
    refine Valuation.one_apply_of_ne_zero ?_
    exact_mod_cast (Nat.card_pos (α := D.dualTorsion)).ne'
  obtain ⟨o, ho⟩ := x.exists_forall_valuation_thetaCoord_zero_le x.hasGoodReduction_one hvT s
  obtain ⟨j₀, hj₀⟩ : ∃ j : D.dualTorsion, x.thetaCoord j 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact x.thetaCoord_vector_ne_zero 0 (funext h)
  have h_ne (b : D.dualTorsion) (hb : b ∈ [o, -o, s - o]) : x.thetaCoord b 0 ≠ 0 := by
    intro h0
    have h := ho b hb j₀
    rw [h0, map_zero, Valuation.one_apply_of_ne_zero hj₀] at h
    exact one_ne_zero (le_antisymm h zero_le_one)
  refine ⟨o, fun l k hk ↦ ?_⟩
  set ω : D.levelTorsion := ⟨l, D.dualTorsion_le_levelTorsion l.property⟩
  -- the shift formula at `0`: the coordinate `k` of the level point `l` is, up to a nonzero
  -- factor, the theta constant of index `l + k`
  let e : ℂ := Complex.exp (-(x.automorphyForm (x.torsionLift ω) (x.torsionLift ω) / 2))
  have h_law (j : D.dualTorsion) :
      v e * v (x.thetaCoord j (x.torsionLift ω)) = v (x.thetaCoord (l + j) 0) := by
    simpa [e, ω, thetaShift, PeriodMap.valuation_multiplier_mul_bicharacter_eq_one,
      PeriodMap.torsionLift]
      using
      congrArg (fun f ↦ v (f 0)) (x.thetaShift_thetaCoord (frameTorsionClass_ratLift l.val) j)
  have hk_ne : x.thetaCoord k (x.torsionLift ω) ≠ 0 := by
    intro h0
    have h := h_law k
    rw [h0, map_zero, mul_zero] at h
    exact (Valuation.ne_zero_iff v).2 (h_ne (l + k) hk) h.symm
  exact (hx ω k).left.mpr (isUnit_iff_ne_zero.2 hk_ne)

end New.Variety.ThetaNull
