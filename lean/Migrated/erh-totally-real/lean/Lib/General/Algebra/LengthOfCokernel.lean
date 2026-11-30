import Lib.General.Algebra.FittingIdealsAndLengths

/-!
# The length of the cokernel of a square matrix over a discrete valuation ring

For a square matrix `M` over a discrete valuation ring `O`, the cokernel `O^n / M O^n` has length
`addVal O (det M)` (`New.length_quotient_range_toLin'`), by the Smith normal form
`New.IsValuationPair.smith_normal_form`. This is the counting step behind "an inclusion of ideals
of the same index is an equality" for Fitting ideals of square presentations.
-/

namespace New

open Matrix Module Submodule LinearMap IsDiscreteValuationRing

variable {O n : Type} [CommRing O] [DVR O] [Fintype n] [DecidableEq n]

omit [DVR O] in
/-- The range of a diagonal matrix is the product of the principal ideals of its entries. -/
lemma range_toLin'_diagonal (a : n → O) :
    LinearMap.range (toLin' (diagonal a)) =
      Submodule.pi Set.univ fun i : n ↦ (Ideal.span {a i} : Submodule O O) := by
  ext v
  simp only [LinearMap.mem_range, toLin'_apply, Submodule.mem_pi, Set.mem_univ, forall_true_left]
  constructor
  · rintro ⟨w, rfl⟩ i
    rw [mulVec_diagonal]
    exact Ideal.mem_span_singleton'.2 ⟨w i, mul_comm _ _⟩
  · intro h
    choose w hw using fun i ↦ Ideal.mem_span_singleton'.1 (h i)
    refine ⟨w, funext fun i ↦ ?_⟩
    rw [mulVec_diagonal, mul_comm, hw]

/-- **The length of the cokernel.** For a square matrix `M` over a discrete valuation ring `O`,
`O^n / M O^n` has length `addVal O (det M)` (infinite exactly when `det M = 0`). -/
theorem length_quotient_range_toLin' (M : Matrix n n O) :
    length O ((n → O) ⧸ LinearMap.range (toLin' M)) = addVal O M.det := by
  obtain ⟨Q, -, P, -, a, rfl⟩ := isValuationPair_top.smith_normal_form M
  -- `P` is surjective and `Q` is an automorphism of `O^n`
  have hP : Function.Surjective (toLin' (P : Matrix n n O)) := fun v ↦
    ⟨toLin' ((P⁻¹ : GL n O) : Matrix n n O) v, by
      rw [← LinearMap.comp_apply, ← toLin'_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        toLin'_one, LinearMap.id_apply]⟩
  let eQ : (n → O) ≃ₗ[O] (n → O) :=
    LinearEquiv.ofLinearMap (toLin' (Q : Matrix n n O)) (toLin' ((Q⁻¹ : GL n O) : Matrix n n O))
      (by rw [← toLin'_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, toLin'_one])
      (by rw [← toLin'_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, toLin'_one])
  have h_range : (LinearMap.range (toLin' (diagonal a))).map (eQ : (n → O) →ₗ[O] (n → O)) =
      LinearMap.range (toLin' ((Q : Matrix n n O) * diagonal a * (P : Matrix n n O))) := by
    rw [toLin'_mul, toLin'_mul, LinearMap.range_comp, LinearMap.range_eq_top.2 hP,
      Submodule.map_top, LinearMap.range_comp]
    rfl
  have e1 := Submodule.Quotient.equiv _ _ eQ h_range
  have e2 := Submodule.quotientPi (R := O) fun i : n ↦ (Ideal.span {a i} : Submodule O O)
  have h_len : length O (∀ i : n, QuotSpan (a i)) = addVal O (∏ i, a i) := by simp [addVal_prod]
  have h_det : addVal O ((Q : Matrix n n O) * diagonal a * (P : Matrix n n O)).det =
      addVal O (∏ i, a i) := by
    have hQ : IsUnit (Q : Matrix n n O).det := (Matrix.isUnit_iff_isUnit_det _).1 Q.isUnit
    have hP' : IsUnit (P : Matrix n n O).det := (Matrix.isUnit_iff_isUnit_det _).1 P.isUnit
    rw [det_mul, det_mul, det_diagonal, addVal_mul, addVal_mul,
      ← hQ.unit_spec, ← hP'.unit_spec, addVal_eq_zero_of_unit, addVal_eq_zero_of_unit, zero_add,
      add_zero]
  have h3 : length O ((n → O) ⧸ LinearMap.range (toLin' (diagonal a))) =
      length O (∀ i : n, QuotSpan (a i)) := by
    rw [range_toLin'_diagonal]
    exact e2.length_eq
  rw [h_det, ← h_len, ← h3]
  exact e1.length_eq.symm

end New
