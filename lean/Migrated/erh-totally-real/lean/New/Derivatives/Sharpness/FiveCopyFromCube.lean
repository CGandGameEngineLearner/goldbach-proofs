import New.Derivatives.Sharpness.GeometricSuppliers
import New.Derivatives.Vacuum.MarkedTangentFrameDescent
import Lib.GroupScheme.Cubical.FiveCopy

/-!
# Five-copy formal elements of a theta model from a cubical frame

The lower-witness engines (`DirectLargePrimeData`, `DirectSmallPrimeData`,
`DirectBadSupportData` in `H1Allocation.lean`) ask for elements `Ψ` of the five-copy power-one
formal module of a theta model `TM` at a prime `p` (`IsFiveCopyFormalElem TM Ψ`) with a
prescribed restriction to a line or to a plane.  This file produces them from one hypothesis on
`TM` at `p`, `HasCubicalFrameAt TM p`: the series `TM.U` and the coordinates `TM.X`, read in
`ℂ_[p]`, form a cubical frame over the valuation ring (`Cubical.CubicalFrame`): the coordinates
are parameters of a formal group, and the cube quotient and the symmetry quotient of `TM.U` are
integral in them.

## Main results

* `ERH.GeometricSuppliers.exists_fiveCopy_of_integral`: every series `g(TM.X)`, `g` integral, is
  the restriction of a five-copy element to a line `(b₀ z, …, b₃ z, z)`.
* `ERH.GeometricSuppliers.exists_fiveCopy_poincare`: the series
  `K(z, z') = U(0) U(z + z') / (U(z) U(z'))` is the restriction of a five-copy element to a plane,
  and `evalYZero` of every rescaling of `K` is `1` (the field `hP0` of the consumer).
* `ERH.GeometricSuppliers.hasCubicalFrameAt_of_group_cube_symm`: the hypothesis from its three
  geometric clauses alone; the inverse of the coordinates comes from `TM.hX_lin`.
-/

open MvPowerSeries

namespace ERH.GeometricSuppliers

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
variable {P : New.Parameters kBase}

/-- **Cubical frame of a theta model at `p`.** The normalised series `TM.U / TM.U(0)` and the
coordinates `TM.X`, read in `ℂ_[p]`, form a cubical frame over the valuation ring of `ℂ_[p]`. -/
def HasCubicalFrameAt {D : New.Data P} (TM : ERH.ThetaModel P D.towerExp) (p : ℕ)
    [Fact p.Prime] [New.PadicPlace p] : Prop :=
  Cubical.CubicalFrame (New.valRingCp p)
    (C (constantCoeff (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)))⁻¹ *
      TM.U.map (New.ιₚ.comp TM.K.val.toRingHom))
    (fun τ ↦ (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))

variable {D : New.Data P} (TM : ERH.ThetaModel P D.towerExp) {p : ℕ} [Fact p.Prime]
  [New.PadicPlace p]

theorem constantCoeff_coord_map (τ : D.Φ) :
    constantCoeff ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom) :
      MvPowerSeries D.Φ ℂ_[p]) = 0 := by
  rw [constantCoeff_map, TM.hX₀, map_zero]

/-- **The cubical frame of a theta model from its three geometric clauses.** The coordinates
`TM.X` have an inverse because their linear part is invertible (`TM.hX_lin`); the remaining
clauses are facts about `ℂ_[p]`. What is left to supply at `p`: the integrality of the formal
group law in the coordinates (`group`), of the cube quotient of `TM.U` (`cube`) and of its
symmetry quotient (`symm`). -/
theorem hasCubicalFrameAt_of_group_cube_symm
    (group : ∀ τ, ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom) : MvPowerSeries D.Φ ℂ_[p]).subst
        (fun τ' ↦ MvPowerSeries.X (τ', (0 : Fin 2)) + MvPowerSeries.X (τ', 1)) ∈
      (Cubical.intHom (New.valRingCp p)
        (Cubical.constantCoeff_copies (constantCoeff_coord_map (p := p) TM) (Fin 2))).range)
    (cube : ∃ u ∈ (Cubical.intHom (New.valRingCp p)
        (Cubical.constantCoeff_copies (constantCoeff_coord_map (p := p) TM) (Fin 3))).range,
      (C (constantCoeff (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)))⁻¹ *
          TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)).subst
            (Cubical.lin (![1, 1, 1] : Fin 3 → ℂ_[p])) *
        (C (constantCoeff (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)))⁻¹ *
          TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)).subst
            (Cubical.lin (![1, 0, 0] : Fin 3 → ℂ_[p])) *
        (C (constantCoeff (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)))⁻¹ *
          TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)).subst
            (Cubical.lin (![0, 1, 0] : Fin 3 → ℂ_[p])) *
        (C (constantCoeff (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)))⁻¹ *
          TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)).subst
            (Cubical.lin (![0, 0, 1] : Fin 3 → ℂ_[p])) =
      (C (constantCoeff (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)))⁻¹ *
          TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)).subst
            (Cubical.lin (![1, 1, 0] : Fin 3 → ℂ_[p])) *
        (C (constantCoeff (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)))⁻¹ *
          TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)).subst
            (Cubical.lin (![1, 0, 1] : Fin 3 → ℂ_[p])) *
        (C (constantCoeff (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)))⁻¹ *
          TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)).subst
            (Cubical.lin (![0, 1, 1] : Fin 3 → ℂ_[p])) * u)
    (symm : ∃ s ∈ (Cubical.intHom (New.valRingCp p) (constantCoeff_coord_map (p := p) TM)).range,
      (C (constantCoeff (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)))⁻¹ *
          TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)).subst
            (fun τ ↦ (-1 : ℂ_[p]) • (MvPowerSeries.X τ : MvPowerSeries D.Φ ℂ_[p])) =
        C (constantCoeff (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)))⁻¹ *
          TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) * s) :
    HasCubicalFrameAt TM p := by
  classical
  have hJ : IsUnit (Matrix.of fun τ τ' : D.Φ ↦ coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom) : MvPowerSeries D.Φ ℂ_[p])).det := by
    have h := TM.hX_lin.map (New.ιₚ.comp TM.K.val.toRingHom)
    rw [RingHom.map_det] at h
    convert h using 2
    ext τ τ'
    simp [coeff_map]
  obtain ⟨y, hy0, hxy, hyx⟩ := New.MarkedFrame.exists_subst_inv_of_isUnit_det
    (fun τ ↦ ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom) : MvPowerSeries D.Φ ℂ_[p]))
    (constantCoeff_coord_map TM) hJ
  have hU0 : constantCoeff (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) :
      MvPowerSeries D.Φ ℂ_[p]) ≠ 0 := by
    rw [constantCoeff_map]
    exact (map_ne_zero _).2 TM.hU₀
  exact
    { theta_one := by rw [map_mul, constantCoeff_C, inv_mul_cancel₀ hU0]
      x_zero := constantCoeff_coord_map TM
      inverse := ⟨y, hy0, hxy, hyx⟩
      group := group
      cube := cube
      symm := symm
      closed := New.valRingCp.isClosed
      neg_one := Cubical.neg_one_mem_natClosure_padicComplex }

private theorem inv_constantCoeff_mem
    (hU0 : ‖(New.ιₚ (TM.K.val (constantCoeff TM.U)) : ℂ_[p])‖ = 1) :
    (constantCoeff (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)))⁻¹ ∈ New.valRingCp p := by
  rw [New.mem_valRingCp, norm_inv, constantCoeff_map]
  change ‖(New.ιₚ (TM.K.val (constantCoeff TM.U)) : ℂ_[p])‖⁻¹ ≤ 1
  rw [hU0, inv_one]

/-- Restriction to `Y = 0` is the homomorphism that kills the second set of variables. -/
theorem evalYZero_eq_killCompl {Φ R : Type} [CommRing R] (F : MvPowerSeries (Φ ⊕ Φ) R) :
    evalYZero F = killCompl (⟨Sum.inl, Sum.inl_injective⟩ : Φ ↪ Φ ⊕ Φ) F := by
  ext β
  have h : Finsupp.sumElim β (0 : Φ →₀ ℕ) =
      Finsupp.embDomain (⟨Sum.inl, Sum.inl_injective⟩ : Φ ↪ Φ ⊕ Φ) β := by
    ext x
    rcases x with τ | τ
    · exact (Finsupp.embDomain_apply_self (⟨Sum.inl, Sum.inl_injective⟩ : Φ ↪ Φ ⊕ Φ) β τ).symm
    · exact (Finsupp.embDomain_of_notMem_range _ _ _ (by simp)).symm
  rw [coeff_evalYZero, coeff_killCompl, h]

/-- Restriction to `Y = 0` commutes with a rescaling of both sets of variables. -/
theorem evalYZero_rescale {Φ R : Type} [CommRing R] (t : Φ → R) (F : MvPowerSeries (Φ ⊕ Φ) R) :
    evalYZero (rescale (Sum.elim t t) F) = rescale t (evalYZero F) := by
  ext β
  simp only [coeff_evalYZero, coeff_rescale]
  congr 1
  rw [Finsupp.prod_sumElim]
  simp [Function.comp_def]

/-- **Five copies, a line.** Every series integral in the coordinates of the theta model is the
restriction of an element of the five-copy power-one formal module to a line
`(b₀ z, b₁ z, b₂ z, b₃ z, z)` with `‖b r‖ ≤ 1`. -/
theorem exists_fiveCopy_of_integral
    (hU0 : ‖(New.ιₚ (TM.K.val (constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (H : HasCubicalFrameAt TM p) (g : MvPowerSeries D.Φ (New.valRingCp p)) :
    ∃ (Ψ₂ : MvPowerSeries (D.Φ × Fin 5) ℂ_[p]) (b : Fin 5 → ℂ_[p]),
      IsFiveCopyFormalElem (D := D) TM Ψ₂ ∧ (∀ r : Fin 5, ‖b r‖ ≤ 1) ∧
      Ψ₂.subst (fun y : D.Φ × Fin 5 ↦ b y.2 • (MvPowerSeries.X y.1 : MvPowerSeries D.Φ ℂ_[p])) =
        (g.map (algebraMap (New.valRingCp p) ℂ_[p])).subst
          (fun τ ↦ (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom)) := by
  obtain ⟨b, hb, hsq⟩ := Cubical.exists_four_squares_padicComplex (p := p)
  obtain ⟨G, hG⟩ := Cubical.CubicalFrame.exists_diag_five_of_unit (inv_constantCoeff_mem TM hU0)
    H b hb hsq g
  rw [Cubical.intHom_apply, Cubical.intHom_apply] at hG
  exact ⟨_, ![b 0, b 1, b 2, b 3, 1], ⟨G, rfl⟩,
    fun r ↦ Cubical.norm_le_one_of_mem_natClosure
      (Cubical.vec5_mem_natClosure (hb 0) (hb 1) (hb 2) (hb 3) (one_mem _) r), hG⟩

/-- **Five copies, a plane: the Poincaré element.** There are an element `Ψ₁` of the five-copy
power-one formal module and coefficients `c₁`, `c₂` of norm at most `1` such that the
restriction `K(z, z') = Ψ₁(c₁ z + c₂ z')` satisfies `K(z, z') U(z) U(z') = U(0) U(z + z')`. -/
theorem exists_fiveCopy_poincare
    (hU0 : ‖(New.ιₚ (TM.K.val (constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (H : HasCubicalFrameAt TM p) :
    ∃ (Ψ₁ : MvPowerSeries (D.Φ × Fin 5) ℂ_[p]) (c₁ c₂ : Fin 5 → ℂ_[p]),
      IsFiveCopyFormalElem (D := D) TM Ψ₁ ∧ (∀ r : Fin 5, ‖c₁ r‖ ≤ 1) ∧
      (∀ r : Fin 5, ‖c₂ r‖ ≤ 1) ∧
      Ψ₁.subst (fun y : D.Φ × Fin 5 ↦
          c₁ y.2 • (MvPowerSeries.X (Sum.inl y.1) : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p]) +
          c₂ y.2 • (MvPowerSeries.X (Sum.inr y.1) : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p])) *
        (rename Sum.inl (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)) *
          rename Sum.inr (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom))) =
      C (constantCoeff (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom))) *
        (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)).subst
          (fun τ ↦ (MvPowerSeries.X (Sum.inl τ) + MvPowerSeries.X (Sum.inr τ) :
            MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p])) ∧
      ∀ t : D.Φ → ℂ_[p], evalYZero ((Ψ₁.subst (fun y : D.Φ × Fin 5 ↦
          c₁ y.2 • (MvPowerSeries.X (Sum.inl y.1) : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p]) +
          c₂ y.2 • (MvPowerSeries.X (Sum.inr y.1) : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p]))).rescale
            (Sum.elim t t)) = 1 := by
  obtain ⟨b, hb, hsq⟩ := Cubical.exists_four_squares_padicComplex (p := p)
  have hn : ∀ r, -b r ∈ Cubical.natClosure ℂ_[p] := fun r ↦ by
    have := mul_mem (Cubical.neg_one_mem_natClosure_padicComplex (p := p)) (hb r)
    simpa using this
  obtain ⟨G, hG⟩ := Cubical.CubicalFrame.exists_poincare_five_of_unit
    (inv_constantCoeff_mem TM hU0) H b hb hsq
  rw [Cubical.intHom_apply] at hG
  have hU0' : constantCoeff (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) :
      MvPowerSeries D.Φ ℂ_[p]) ≠ 0 := by
    rw [constantCoeff_map]
    exact (map_ne_zero _).2 TM.hU₀
  refine ⟨_, ![b 0, b 1, b 2, b 3, 1], ![-b 1, b 0, b 3, -b 2, 1], ⟨G, rfl⟩,
    fun r ↦ Cubical.norm_le_one_of_mem_natClosure
      (Cubical.vec5_mem_natClosure (hb 0) (hb 1) (hb 2) (hb 3) (one_mem _) r),
    fun r ↦ Cubical.norm_le_one_of_mem_natClosure
      (Cubical.vec5_mem_natClosure (hn 1) (hb 0) (hb 3) (hn 2) (one_mem _) r), hG, fun t ↦ ?_⟩
  rw [evalYZero_rescale, evalYZero_eq_killCompl]
  exact (congrArg (rescale t) (Cubical.killCompl_inl_eq_one hU0' hG)).trans (map_one _)

end ERH.GeometricSuppliers
