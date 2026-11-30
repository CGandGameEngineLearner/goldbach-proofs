import Lib.CM.Integrality.ThetaChartOfMultiplication

/-!
# Transporting `[p]`-Multiplication and Similitudes Along the Exponential Chart

Lifts the `[p]`-multiplication identity and logarithmic similitude law from formal parameters `Fc`
to scaled Lie coordinates `Θ = Fc(Y(z))` along the unique integral equivariant exponential chart
`Y` constructed in `Lib.CM.Integrality.ThetaChartOfMultiplication`.
-/

namespace New.Raynaud

open MvPowerSeries

variable {σ : Type} {p : ℕ} [Fact p.Prime]

/-- From `Fc(p · (X + N(X))) = G(X)` and the functional equation of the chart, `Θ(p z) = G(Y(z))`
for `Θ = Fc(Y(z))`. -/
theorem rescale_subst_chart [Finite σ] (Fc : MvPowerSeries σ ℂ_[p])
    (N : σ → MvPowerSeries σ (valRingCp p)) (hN0 : ∀ j, constantCoeff (N j) = 0)
    (G : MvPowerSeries σ ℂ_[p])
    (hFmul : (rescale (fun _ ↦ (p : ℂ_[p])) Fc).subst (fun j ↦ seriesToCp (X j + N j)) = G)
    (Yc : σ → MvPowerSeries σ ℂ_[p]) (hY0 : ∀ j, constantCoeff (Yc j) = 0)
    (hfe : ∀ j, rescale (fun _ ↦ (p : ℂ_[p])) (Yc j) =
      (p : ℂ_[p]) • (Yc j + (seriesToCp (N j)).subst Yc)) :
    rescale (fun _ ↦ (p : ℂ_[p])) (Fc.subst Yc) = G.subst Yc := by
  have hYs : HasSubst Yc := hasSubst_of_constantCoeff_zero hY0
  have hH0 : ∀ j, constantCoeff (seriesToCp (X j + N j)) = 0 := fun j ↦ by
    change ((constantCoeff (X j + N j) : valRingCp p) : ℂ_[p]) = 0
    rw [map_add, constantCoeff_X, zero_add, hN0 j]
    rfl
  have hHs : HasSubst (fun j ↦ seriesToCp (X j + N j)) := hasSubst_of_constantCoeff_zero hH0
  have hHY : ∀ j, (seriesToCp (X j + N j)).subst Yc = Yc j + (seriesToCp (N j)).subst Yc := fun j ↦ by
    rw [map_add, map_X, ← coe_substAlgHom hYs, map_add, coe_substAlgHom hYs, subst_X hYs]
  have hHY0 : ∀ j, constantCoeff ((seriesToCp (X j + N j)).subst Yc) = 0 := fun j ↦
    constantCoeff_subst_eq_zero hYs hY0 (hH0 j)
  have hHYs : HasSubst (fun j ↦ (seriesToCp (X j + N j)).subst Yc) :=
    hasSubst_of_constantCoeff_zero hHY0
  rw [rescale_subst_eq _ hYs]
  have h1 : (fun i ↦ rescale (fun _ ↦ (p : ℂ_[p])) (Yc i)) =
      fun i ↦ (p : ℂ_[p]) • (seriesToCp (X i + N i)).subst Yc := by
    funext i
    rw [hfe i, hHY i]
  rw [h1, ← subst_rescale_eq (fun _ ↦ (p : ℂ_[p])) hHYs, ← subst_comp_subst_apply hHs hYs, hFmul]

/-- Transport of a logarithmic similitude from formal parameters to scaled Lie coordinates along an
integral equivariant chart `Y`. -/
theorem exists_mvLogOf_subst_chart [Finite σ] (Fc : MvPowerSeries σ ℂ_[p])
    (hFc1 : constantCoeff Fc = 1) (Y : σ → MvPowerSeries σ (valRingCp p))
    (hY0 : ∀ j, constantCoeff (Y j) = 0) (a : σ → ℂ_[p])
    (hYa : ∀ i, rescale a (seriesToCp (Y i)) = a i • seriesToCp (Y i)) (r : ℂ_[p])
    (V : MvPowerSeries σ (valRingCp p)) (hV1 : constantCoeff V = 1)
    (hV : rescale a (mvLogOf Fc) = r • mvLogOf Fc + mvLogOf (seriesToCp V)) :
    ∃ V' : MvPowerSeries σ (valRingCp p), constantCoeff V' = 1 ∧
      rescale a (mvLogOf (Fc.subst fun i ↦ seriesToCp (Y i))) =
        r • mvLogOf (Fc.subst fun i ↦ seriesToCp (Y i)) + mvLogOf (seriesToCp V') := by
  have hVc1 : constantCoeff (seriesToCp V) = 1 := congrArg (fun z : valRingCp p ↦ (z : ℂ_[p])) hV1
  have hYc0 : ∀ j, constantCoeff (seriesToCp (Y j)) = 0 := fun j ↦
    congrArg (fun z : valRingCp p ↦ (z : ℂ_[p])) (hY0 j)
  have hYs : HasSubst (fun i ↦ seriesToCp (Y i)) := hasSubst_of_constantCoeff_zero hYc0
  have hYsO : HasSubst Y := hasSubst_of_constantCoeff_zero hY0
  have hVY : seriesToCp (V.subst Y) = (seriesToCp V).subst fun i ↦ seriesToCp (Y i) :=
    map_subst hYsO _
  refine ⟨V.subst Y, ?_, ?_⟩
  · have h1 : constantCoeff (seriesToCp (V.subst Y)) = 1 := by
      rw [hVY]
      exact constantCoeff_subst_of_one hVc1 hYc0
    exact Subtype.ext h1
  · rw [hVY, mvLogOf_subst hVc1 hYs, mvLogOf_subst hFc1 hYs, rescale_subst_of_equivariant _ hYs hYa,
      hV, ← coe_substAlgHom hYs, map_add, coe_substAlgHom hYs, subst_smul hYs]

end New.Raynaud
