import Mathlib

namespace NegativePlace
open NumberField Real

theorem average {ι : Type} [Fintype ι] (f : ι → ℝ) {H : ℝ} (hp : 0 < H)
    (he : H = ∑ i, max 0 (f i)) : ∃ i, 0 < f i ∧ H ≤ Fintype.card ι * f i := by
  have pos : ∃ i, 0 < f i := by
    by_contra! hn
    simp [max_eq_left (hn _)] at he
    exact hp.ne he.symm
  obtain ⟨i,hi⟩ := pos
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image f ⟨i,Finset.mem_univ _⟩
  have h := hi.trans_le (hj i (Finset.mem_univ _))
  refine ⟨j,h,?_⟩
  rw [he,← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun k hk => max_le h.le (hj k hk)

variable {K : Type} [Field K] [NumberField K] (T : Finset (FinitePlace K))

noncomputable def localLog (x : K) : InfinitePlace K ⊕ ↥T → ℝ :=
  Sum.elim (fun v => v.mult * log (v x)) (fun v => log (v.val x))

theorem total (x : K) (hx : ∀ v : FinitePlace K, v ∉ T → v x = 1) :
    Height.logHeight₁ x = ∑ i, max 0 (localLog T x i) := by
  have hs : Function.support (fun v : FinitePlace K => posLog (v x)) ⊆ ↑T := by
    intro v hv
    by_contra h
    exact hv (by simp [hx v h])
  rw [NumberField.logHeight₁_eq,finsum_eq_sum_of_support_subset _ hs,Fintype.sum_sum_type]
  simp only [localLog, Sum.elim_inl, Sum.elim_inr]
  rw [← Finset.sum_attach T (fun v => posLog (v x))]
  simp [Real.posLog_def,mul_max_of_nonneg _ _ (Nat.cast_nonneg _)]

end NegativePlace

open NegativePlace NumberField

theorem Conjectures.CenterManuscripts.UnitSmallPlace : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K], ∀ T : Finset (NumberField.FinitePlace K), let s := Nat.card (NumberField.InfinitePlace K) + T.card; let U := fun z : K => z ≠ 0 ∧ ∀ v : NumberField.FinitePlace K, v ∉ T → v z = 1; ∀ x : K, U x → 0 < Height.logHeight₁ x → 2 ≤ s ∧ ((∃ v : NumberField.InfinitePlace K, Height.logHeight₁ x ≤ -(s : ℝ) * v.mult * Real.log (v x)) ∨ (∃ v ∈ T, Height.logHeight₁ x ≤ -(s : ℝ) * Real.log (v x)))) := by
  classical
  intro K _ _ T s U x hx hp
  obtain ⟨i,hi,_⟩ := average _ hp (total T x hx.2)
  have hn : Height.logHeight₁ x = ∑ i, max 0 (-localLog T x i) := by
    rw [← Height.logHeight₁_inv, total T x⁻¹ (by intro v hv; simp [hx.2 v hv])]
    apply Finset.sum_congr rfl
    rintro (v|v) _ <;> simp [localLog,Real.log_inv]
  obtain ⟨j,hj,h⟩ := average (fun i => -localLog T x i) hp hn
  have cs : Fintype.card (InfinitePlace K ⊕ ↥T) = s := by
    simp [s,Nat.card_eq_fintype_card]
  have ne : i ≠ j := by
    rintro rfl
    exact (neg_pos.mp hj).not_ge hi.le
  rw [cs] at h
  refine ⟨cs ▸ Fintype.one_lt_card_iff.mpr ⟨i,j,ne⟩,?_⟩
  cases j with
  | inl v => exact Or.inl ⟨v,by simpa [localLog, mul_assoc] using h⟩
  | inr v => exact Or.inr ⟨v.val,v.property,by simpa [localLog] using h⟩
