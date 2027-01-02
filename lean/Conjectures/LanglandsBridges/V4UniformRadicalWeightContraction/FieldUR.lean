import Mathlib

noncomputable section
open Filter Topology

namespace UniformRad

variable {F : Type} [Field F]

private theorem grid_base (v : ValuationSubring F) [IsDiscreteValuationRing v]
    (V : ValuationSubring (AlgebraicClosure F)) (hv : V.comap (algebraMap F _) = v) :
    ∃ π : F, π ≠ 0 ∧ V.valuation (algebraMap F _ π) < 1 ∧
      ∀ b : AlgebraicClosure F, b ≠ 0 → ∃ (m : ℕ) (z : ℤ),
        0 < m ∧ m ≤ (minpoly F b).natDegree ∧
          V.valuation b ^ m = V.valuation (algebraMap F _ π) ^ z := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible v
  have h0 : (π : F) ≠ 0 := by simpa using hπ.ne_zero
  have hcomp (x : F) : V.valuation (algebraMap F _ x) ≤ 1 ↔ v.valuation x ≤ 1 := by
    rw [V.valuation_le_one_iff, v.valuation_le_one_iff, ← ValuationSubring.mem_comap, hv]
  have hunit (x : F) (hx : x ≠ 0) :
      V.valuation (algebraMap F _ x) = 1 ↔ v.valuation x = 1 := by
    have hi := hcomp x⁻¹
    rw [map_inv₀, map_inv₀, map_inv₀, inv_le_one₀ (pos_iff_ne_zero.mpr
      ((map_ne_zero V.valuation).mpr ((map_ne_zero _).mpr hx))),
      inv_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero v.valuation).mpr hx))] at hi
    rw [le_antisymm_iff, hcomp, hi, le_antisymm_iff]
  refine ⟨π, h0, lt_of_le_of_ne ((hcomp _).mpr (v.valuation_le_one π)) ?_, ?_⟩
  · exact fun he => hπ.not_isUnit ((v.valuation_eq_one_iff π).mpr ((hunit π h0).mp he))
  intro b hb
  obtain ⟨m,r,hm,hm',hr⟩ := V.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := F) b)
  have hr0 : r ≠ 0 := by
    intro he
    apply pow_ne_zero m ((map_ne_zero V.valuation).mpr hb)
    rw [hr, he, map_zero, map_zero]
  obtain ⟨z,u,hu⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ hr0
  refine ⟨m,z,hm,hm',?_⟩
  have hu1 := (hunit (u.val : F) (by simpa using u.ne_zero)).mpr
    ((v.valuation_eq_one_iff _).mp u.isUnit)
  change V.valuation (algebraMap F _ (algebraMap v F u.val)) = 1 at hu1
  rw [hr, hu, Units.smul_def, Algebra.smul_def, map_mul, map_mul, hu1, one_mul, map_zpow₀,
    map_zpow₀]
  rfl

private theorem grid_arch {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {t : Γ}
    (ht : 0 < t) (ht1 : t < 1)
    (h : ∀ x : Γ, x ≠ 0 → ∃ (m : ℕ) (z : ℤ), 0 < m ∧ x ^ m = t ^ z) :
    MulArchimedean Γ := by
  constructor
  intro x y hy
  by_cases hx : x ≤ 1
  · exact ⟨0, by simpa using hx⟩
  obtain ⟨m,z,hm,hz⟩ := h x (by exact (lt_trans zero_lt_one (not_le.mp hx)).ne')
  obtain ⟨k,u,hk,hu⟩ := h y (by exact (lt_trans zero_lt_one hy).ne')
  have hu0 : u < 0 := by
    apply (zpow_lt_zpow_iff_right_of_lt_one₀ ht ht1).mp
    rw [zpow_zero, ← hu]
    exact one_lt_pow₀ hy hk.ne'
  refine ⟨k*z.natAbs, ?_⟩
  rw [pow_mul, hu, ← zpow_natCast, ← zpow_mul]
  refine le_trans (le_self_pow₀ (not_le.mp hx).le hm.ne') ?_
  rw [hz, zpow_le_zpow_iff_right_of_lt_one₀ ht ht1]
  apply le_trans (mul_le_mul_of_nonneg_right (show u ≤ -1 by omega)
    (show 0 ≤ (z.natAbs : ℤ) by omega))
  omega

abbrev unitInc (V : ValuationSubring (AlgebraicClosure F)) (s : Fˣ) :
    V.valuation.Completionˣ :=
  Units.map ((UniformSpace.Completion.coeRingHom.comp
    (WithVal.equiv V.valuation).symm.toRingHom).comp (algebraMap F _)).toMonoidHom s

theorem unitInc_zpow (V : ValuationSubring (AlgebraicClosure F)) (s : Fˣ) (m : ℤ) :
    (↑(WithVal.toVal V.valuation (algebraMap F (AlgebraicClosure F) (↑(s^m):F))) :
      V.valuation.Completion) = (unitInc V s).val ^ m := by
  change (unitInc V (s ^ m)).val = _
  unfold unitInc
  rw [map_zpow, Units.val_zpow_eq_zpow_val]

theorem unitInc_val (V : ValuationSubring (AlgebraicClosure F)) (s : Fˣ) :
    Valued.v (unitInc V s).val = V.valuation (algebraMap F _ s.val) :=
  Valued.valuedCompletion_apply (WithVal.toVal V.valuation (algebraMap F _ s.val))

theorem unitInc_le (v : ValuationSubring F) (V : ValuationSubring (AlgebraicClosure F))
    (hv : V.comap (algebraMap F _) = v) (s : Fˣ) (hs : s.val ∈ v) :
    Valued.v (unitInc V s).val ≤ 1 := by
  rw [unitInc_val, V.valuation_le_one_iff, ← ValuationSubring.mem_comap, hv]
  exact hs

theorem unitInc_lt (v : ValuationSubring F) (V : ValuationSubring (AlgebraicClosure F))
    (hv : V.comap (algebraMap F _) = v) (s : Fˣ) (hs : (↑(s⁻¹) : F) ∉ v) :
    Valued.v (unitInc V s).val < 1 := by
  have hh : ¬ V.valuation (algebraMap F _ s.val⁻¹) ≤ 1 := by
    rw [V.valuation_le_one_iff, ← ValuationSubring.mem_comap, hv, ← Units.val_inv_eq_inv_val]
    exact hs
  rw [map_inv₀, map_inv₀, inv_le_one₀ (pos_iff_ne_zero.mpr
    ((map_ne_zero _).mpr ((map_ne_zero _).mpr s.ne_zero)))] at hh
  rw [unitInc_val]
  exact not_le.mp hh

theorem unitInc_tendsto (v : ValuationSubring F) [IsDiscreteValuationRing v]
    (V : ValuationSubring (AlgebraicClosure F)) (hv : V.comap (algebraMap F _) = v)
    (s : Fˣ) (hs : (↑(s⁻¹) : F) ∉ v) :
    Tendsto (fun m : ℕ => (unitInc V s).val ^ m) atTop (𝓝 0) := by
  obtain ⟨π,hπ,hvπ,hb⟩ := grid_base v V hv
  have ht0 := pos_iff_ne_zero.mpr ((map_ne_zero V.valuation).mpr
    ((map_ne_zero (algebraMap F _)).mpr hπ))
  letI : MulArchimedean V.ValueGroup := grid_arch ht0 hvπ (by
    intro x hx
    obtain ⟨b,rfl⟩ := V.valuation_surjective x
    obtain ⟨m,z,hm,_,hz⟩ := hb b ((map_ne_zero V.valuation).mp hx)
    exact ⟨m,z,hm,hz⟩)
  exact Valued.tendsto_zero_pow_of_v_lt_one (unitInc_lt v V hv s hs)

end UniformRad
