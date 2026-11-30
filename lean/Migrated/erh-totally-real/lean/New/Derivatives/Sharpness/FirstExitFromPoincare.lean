import New.Derivatives.Sharpness.H1Allocation
import New.Derivatives.Sharpness.FiveCopyFromCube
import New.Derivatives.Sharpness.PoincareDerivative

/-!
# The first-exit field of `DirectLargePrimeData` from the Poincaré series

This file supplies the field `h_firstExit` of `DirectLargePrimeData` from: the cubical frame
(erh-30's `HasCubicalFrameAt`), and integral scaled logarithmic derivatives `N j` of `TM.U` whose
least-degree unit monomial is `Z_τ ^ p` for the partner — the conclusion of
`Tate.LieVariableBridge.isLeastDegUnit_all_variables`.

It is an assembly of two finished theorems: `exists_fiveCopy_poincare` (the five-copy element
whose restriction to a plane is the Poincaré series of `TM.U`) and
`exists_derivative_of_poincare` (the derivatives of the rescaled Poincaré series).

## Main result

* `ERH.GeometricSuppliers.firstExit_of_cubicalFrame`: the conclusion of the field `h_firstExit`
  of `DirectLargePrimeData`.
-/

open MvPowerSeries

namespace ERH.GeometricSuppliers

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
variable {P : New.Parameters kBase}

/-- **The first-exit field from the cubical frame (node H1.G4).** If the theta model `TM` has a
cubical frame at `p`, the constant coefficient of `TM.U` is a `p`-adic unit, and the scaled
logarithmic derivatives `κ₀⁻¹ * t j * (Lg j (t z) - Lg j (0))` of `TM.U` are integral series `N j`
whose least-degree unit monomial, for the partner of each place `τ` of `D.bPlaces`, is `Z_τ ^ p`,
then the conclusion of the field `h_firstExit` of `DirectLargePrimeData` holds. -/
theorem firstExit_of_cubicalFrame {D : New.Data P} (TM : ERH.ThetaModel P D.towerExp) {p : ℕ}
    [Fact p.Prime] [New.PadicPlace p]
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (H : HasCubicalFrameAt TM p)
    {t : D.Φ → ℂ_[p]} {ρ : D.Φ → ℝ} (ht : ∀ i, ‖t i‖ = (p : ℝ) ^ (-ρ i)) (hρ : ∀ i, 0 ≤ ρ i)
    {κ₀ : ℂ_[p]} (hκ : ‖κ₀‖ = (p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)))
    {Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p]}
    (hLg : ∀ j, Lg j * TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) =
      MvPowerSeries.pderiv j (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)))
    {N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)}
    (hN : ∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
      MvPowerSeries.C (κ₀⁻¹ * t j) *
        MvPowerSeries.rescale t (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j))))
    (hunit : ∀ τ ∈ D.bPlaces,
      IsLeastDegUnitModMax (N (P.partner D.towerExp p 1 τ)) (Finsupp.single τ p)) :
    ∃ (Ψ₁ : MvPowerSeries (D.Φ × Fin 5) ℂ_[p]) (c₁ c₂ : Fin 5 → ℂ_[p])
      (t : D.Φ → ℂ_[p]) (ρ : D.Φ → ℝ) (κ₀ : ℂ_[p])
      (A : D.Φ → MvPowerSeries (D.Φ ⊕ D.Φ) (New.valRingCp p)),
      IsFiveCopyFormalElem (D := D) TM Ψ₁ ∧
      (∀ r : Fin 5, ‖c₁ r‖ ≤ 1) ∧ (∀ r : Fin 5, ‖c₂ r‖ ≤ 1) ∧
      (∀ i : D.Φ, ‖t i‖ = (p : ℝ) ^ (-ρ i)) ∧ (∀ i : D.Φ, 0 ≤ ρ i) ∧
      ‖κ₀‖ = (p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)) ∧
      (let twoVarSubst : D.Φ × Fin 5 → MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p] :=
          fun y ↦ c₁ y.2 • MvPowerSeries.X (Sum.inl y.1) + c₂ y.2 • MvPowerSeries.X (Sum.inr y.1);
        evalYZero ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)) = 1 ∧
        ∀ j : D.Φ, MvPowerSeries.pderiv (Sum.inr j)
            ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)) =
          κ₀ • ((A j).map (algebraMap (New.valRingCp p) ℂ_[p]) *
            ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)))) ∧
      ∀ τ ∈ D.bPlaces,
        IsLeastDegUnitModMax (evalYZero (A (P.partner D.towerExp p 1 τ)))
          (Finsupp.single τ p) := by
  obtain ⟨Ψ₁, c₁, c₂, hΨ, hc₁, hc₂, hK, -⟩ := exists_fiveCopy_poincare TM hU0 H
  have hU0' : (New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p]) ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hU0
    exact zero_ne_one hU0
  have hU : constantCoeff (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) :
      MvPowerSeries D.Φ ℂ_[p]) ≠ 0 := by
    rw [constantCoeff_map]
    exact hU0'
  have hκ0 : κ₀ ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hκ
    exact (Real.rpow_pos_of_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _).ne hκ
  obtain ⟨A, hP0, hderiv, hA⟩ := exists_derivative_of_poincare hU hK hLg t hκ0 hN
  refine ⟨Ψ₁, c₁, c₂, t, ρ, κ₀, A, hΨ, hc₁, hc₂, ht, hρ, hκ, ⟨hP0, hderiv⟩, fun τ hτ ↦ ?_⟩
  rw [hA]
  exact hunit τ hτ

end ERH.GeometricSuppliers
