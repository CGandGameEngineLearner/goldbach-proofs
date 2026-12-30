import Mass155
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {x : I → E} {D A F : Finset I} {M δ : ℝ}

theorem edge_bound (h : Flat x D M) (h' : Flat x F M) (hm : 0 < M)
    (ha : A ⊆ F) (hd : 0 < (D.card : ℝ)) (he : F.card = D.card)
    (hp : 0 < δ) (hr : 1 - δ^2 < (A.card : ℝ)/D.card) :
    ‖(∑ i ∈ F, x i) - ∑ i ∈ A, x i‖ ≤ δ * ‖∑ i ∈ D, x i‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [h'.edge ha,he,mul_pow,h.sum_norm,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hm.le
  have ht := (lt_div_iff₀ hd).mp hr
  linarith

theorem shifted_bound (h : Flat x D M) (h' : Flat x F M) (hm : 0 < M)
    (ha : A ⊆ F) (hb : A ⊆ D) (hd : 0 < (D.card : ℝ)) (he : F.card = D.card)
    (hp : 0 < δ) (hr : 1 - δ^2 < (A.card : ℝ)/D.card) :
    ‖(∑ i ∈ F, x i) - ∑ i ∈ D, x i‖ ≤ (2*δ) * ‖∑ i ∈ D, x i‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ i ∈ A, x i) _).trans ?_
  rw [norm_sub_rev (∑ i ∈ A, x i),mul_assoc,two_mul]
  exact add_le_add (edge_bound h h' hm ha hd he hp hr) (edge_bound h h hm hb hd rfl hp hr)

#print axioms shifted_bound
