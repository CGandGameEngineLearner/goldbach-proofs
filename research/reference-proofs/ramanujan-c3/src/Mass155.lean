import Ratio155
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open scoped InnerProductSpace
structure Flat (x : I → E) (D : Finset I) (M : ℝ) : Prop where
  orth : Orthogonal D x
  mass : ∀ i ∈ D, ‖x i‖^2 = M

variable {x : I → E} {D A : Finset I} {M : ℝ}

theorem Flat.sum_norm (h : Flat x D M) :
    ‖∑ i ∈ D, x i‖^2 = (D.card : ℝ)*M := by
  rw [parseval h.orth,Finset.sum_congr rfl h.mass,Finset.sum_const,nsmul_eq_mul]

theorem Flat.edge (h : Flat x D M) (ha : A ⊆ D) :
    ‖(∑ i ∈ D, x i) - ∑ i ∈ A, x i‖^2 = ((D.card : ℝ)-A.card)*M := by
  classical
  have hd : Flat x (D \ A) M :=
    ⟨fun i hi j hj => h.orth i (Finset.mem_sdiff.mp hi).1 j (Finset.mem_sdiff.mp hj).1,
      fun i hi => h.mass i (Finset.mem_sdiff.mp hi).1⟩
  rw [← Finset.sum_sdiff_eq_sub ha,hd.sum_norm,Finset.card_sdiff_of_subset ha,
    Nat.cast_sub (Finset.card_le_card ha)]

theorem Flat.positive (h : Flat x D M) (hm : 0 < M) (hd : 0 < (D.card : ℝ)) :
    0 < ‖∑ i ∈ D, x i‖ := by
  have hp := h.sum_norm.symm ▸ mul_pos hd hm
  exact lt_of_le_of_ne (norm_nonneg _) (fun he => by rw [← he] at hp;norm_num at hp)

#print axioms Flat.edge
#print axioms Flat.positive
