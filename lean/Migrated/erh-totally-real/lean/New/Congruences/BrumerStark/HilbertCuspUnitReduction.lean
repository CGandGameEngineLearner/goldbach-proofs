import New.BrumerStark.HilbertOrdinaryCuspNumberField
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne

/-! # Balancing the imaginary coordinates by square units

Every point of sufficiently large product height admits a totally positive
unit square taking all its imaginary coordinates to height at least two.
Both the height and the coefficient field are preserved.
-/

noncomputable section

open New New.BrumerStark NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  NumberField.mixedEmbedding.fundamentalCone
open scoped Classical

namespace ERH.DKRibet

variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => {v : InfinitePlace F // InfinitePlace.IsReal v}

/-- The unit is in the original field. Its square balances the imaginary parts
simultaneously without changing their product. -/
theorem hilbert_exists_balancing_unit :
    ∃ T : ℝ, 0 < T ∧ ∀ y : V → ℝ, (∀ v, 0 < y v) → T ≤ ∏ v, y v →
      ∃ u : (𝓞 F)ˣ, (∀ v, 2 ≤ (realEmb F v ((u : 𝓞 F) : F)) ^ 2 * y v) ∧
        (∏ v, (realEmb F v ((u : 𝓞 F) : F)) ^ 2 * y v) = ∏ v, y v := by
  obtain ⟨C, hC, hbound⟩ :
      ∃ C > (0 : ℝ), ∀ x ∈ normLeOne F, ∀ v : InfinitePlace F, normAtPlace v x < C := by
    simpa only [norm_eq_sup'_normAtPlace, Finset.sup'_lt_iff, Finset.mem_univ, true_imp_iff]
      using (isBounded_normLeOne F).exists_pos_norm_lt
  let A := 2 * C ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A ^ Fintype.card V, pow_pos hA _, fun y hy hY ↦ ?_⟩
  let b (w : InfinitePlace F) := Real.sqrt (A / y ⟨w, IsTotallyReal.isReal w⟩)
  let x : mixedSpace F := mixedSpaceOfRealSpace b
  have hb (w : InfinitePlace F) : 0 < b w := Real.sqrt_pos.mpr (div_pos hA (hy _))
  have hx (w : InfinitePlace F) : normAtPlace w x = b w := normAtPlace_mixedSpaceOfRealSpace (hb w).le
  have hn : mixedEmbedding.norm x ≤ 1 := by
    rw [mixedEmbedding.norm_apply]
    simp_rw [hx, mult_isReal ⟨_, IsTotallyReal.isReal _⟩, pow_one]
    have he := (Equiv.subtypeUnivEquiv (fun w : InfinitePlace F ↦ IsTotallyReal.isReal w)).prod_comp b
    rw [← he]
    change ∏ v, Real.sqrt (A / y v) ≤ 1
    rw [← Real.sqrt_prod _ (fun v _ ↦ (div_pos hA (hy v)).le), Finset.prod_div_distrib,
      Finset.prod_const, Finset.card_univ]
    exact Real.sqrt_le_one.mpr ((div_le_one (Finset.prod_pos fun v _ ↦ hy v)).mpr hY)
  obtain ⟨u,hu⟩ := exists_unit_smul_mem (x := x)
    (mixedEmbedding.norm_ne_zero_iff.mpr fun w ↦ (hx w).symm ▸ (hb w).ne')
  have hux : u • x ∈ normLeOne F := ⟨hu, (norm_unit_smul u x).trans_le hn⟩
  let t : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom u
  have huval (v : V) : ‖realEmb F v t.val‖ = v.val t.val := norm_embedding_of_isReal v.prop _
  have hpp (v : V) : 2 ≤ (realEmb F v t.val⁻¹) ^ 2 * y v := by
    have h := hbound (u • x) hux v.val
    rw [unitSMul_smul, map_mul, normAtPlace_apply, hx] at h
    change v.val t.val * b v.val < C at h
    rw [← huval] at h
    change |realEmb F v t.val| * Real.sqrt (A / y v) < C at h
    have hs := Real.sq_sqrt (div_pos hA (hy v)).le
    have h2 := sq_lt_sq' ((neg_neg_of_pos hC).trans_le (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) : -C < |realEmb F v t.val| * Real.sqrt (A / y v)) h
    rw [mul_pow, sq_abs, hs] at h2
    rw [← mul_div_assoc, div_lt_iff₀ (hy v)] at h2
    have hnz : realEmb F v t.val ≠ 0 := (map_ne_zero (realEmb F v)).mpr t.ne_zero
    rw [map_inv₀, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_ne_zero hnz)]
    dsimp [A] at h2
    exact (lt_of_mul_lt_mul_left (a := C^2) (by nlinarith only [h2]) (sq_nonneg C)).le
  refine ⟨u⁻¹, ?_, ?_⟩
  · intro v
    have he := congrArg Units.val (map_inv (Units.map (algebraMap (𝓞 F) F).toMonoidHom) u)
    change (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) = t⁻¹.val at he
    rw [he, Units.val_inv_eq_inv_val]
    exact hpp v
  · let w := u⁻¹ ^ 2
    have hp (v : V) : 0 < realEmb F v (w : F) := by
      rw [NumberField.Units.coe_pow, map_pow]
      exact sq_pos_of_ne_zero ((map_ne_zero _).mpr (NumberField.Units.coe_ne_zero _))
    have he := prod_realEmb_eq_abs_norm F hp
    rw [NumberField.Units.norm, Rat.cast_one] at he
    rw [Finset.prod_mul_distrib]
    simp only [w, NumberField.Units.coe_pow, map_pow] at he
    exact congrArg (· * ∏ v, y v) he |>.trans (one_mul _)

end ERH.DKRibet
