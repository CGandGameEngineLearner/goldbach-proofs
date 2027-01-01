import Conjectures.Cuts.Refuteca18b2982c9ad09cac8958d0.Upper
import Conjectures.Cuts.Refuteca18b2982c9ad09cac8958d0.Diagonal
namespace TS

variable {E : Type} [Field E] (A : Subfield E) (O : ValuationSubring E)
    (H : Subgroup (M E)ˣ) (K : Subgroup H)
    (hh : ∀ x, x ∈ H ↔ ∀ i j, x.val i j ∈ A)
    (hk : ∀ x : H, x ∈ K ↔ ∀ i j, x.val.val i j ∈ O ∧ x.val.inv i j ∈ O)


theorem weight (e : Fin 2 → ℤ) (i : Fin 2) : ∑ j, w i j * e j = e i := by
  simp [w]

include hh hk in
theorem iwasawa (t : E) (ht : t ∈ A) (ht0 : t ≠ 0)
    (hv : ∀ x ∈ A, x ≠ 0 → ∃ a : ℤ, x / t ^ a ∈ O ∧ (x / t ^ a)⁻¹ ∈ O) (x : H) :
    ∃ b : H, ∃ e : Fin 2 → ℤ,
      (∀ i j, (∑ l, w i l * h l) ≤ ∑ l, w j l * h l →
        b.val.val i j = if i = j then t ^ (∑ l, w i l * e l) else 0) ∧
      ∃ a ∈ K, x = b * a := by
  obtain ⟨c,hc,k,hk',hx⟩ := upperGL A O H K hh hk x
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp c.val.isUnit
  rw [Matrix.det_fin_two,hc,mul_zero,sub_zero] at hd
  have hn (i : Fin 2) : c.val.val i i ≠ 0 := by
    fin_cases i
    · exact left_ne_zero_of_mul hd.ne_zero
    · exact right_ne_zero_of_mul hd.ne_zero
  have ha (i : Fin 2) := (hh _).mp c.property i i
  choose e he using fun i => hv _ (ha i) (hn i)
  let u (i : Fin 2) := c.val.val i i / t ^ e i
  obtain ⟨a,ha1,ha2⟩ := diagonalH A H hh u (fun i => div_ne_zero (hn i) (zpow_ne_zero _ ht0))
    (fun i => A.div_mem (ha i) (A.zpow_mem ht _))
  have hak := diagonalK O H K hk a u ha1 ha2 he
  refine ⟨c*a⁻¹,e,?_,a*k,K.mul_mem hak hk',?_⟩
  · intro i j hij
    rw [weight,weight] at hij
    change (c.val.val * a.val.inv) i j = _
    rw [ha2,Matrix.mul_diagonal,weight]
    by_cases h' : i = j
    · subst j
      rw [if_pos rfl]
      dsimp only [u]
      rw [inv_div,← mul_div_assoc,mul_comm, mul_div_cancel_right₀ _ (hn i)]
    · rw [if_neg h']
      have hc' : c.val.val i j = 0 := by
        fin_cases i <;> fin_cases j
        · exact (h' rfl).elim
        · exact (show ¬ h 0 ≤ h 1 by decide) hij |>.elim
        · exact hc
        · exact (h' rfl).elim
      rw [hc',zero_mul]
  · rw [hx,mul_assoc,inv_mul_cancel_left]

end TS
