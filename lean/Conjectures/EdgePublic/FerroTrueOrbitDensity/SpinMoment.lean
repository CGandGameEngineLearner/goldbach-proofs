import Conjectures.EdgePublic.FerroTrueOrbitDensity.Basic
import Conjectures.EdgePublic.FerroTrueOrbitDensity.SpinBlock

noncomputable section
namespace FTOD
open Matrix Finset
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]

theorem spinT_mul (σ : Equiv.Perm A) (D : SpinOp A) (u v : A → Bool) :
    (FSM.T σ * D) u v = D (u ∘ σ) v := by
  simp only [Matrix.mul_apply,FSM.T,ite_mul,one_mul,zero_mul,sum_ite_eq',
    mem_univ,ite_true]

theorem spinZ_covariant (σ : Equiv.Perm A) (i : A) :
    SemiconjBy (FSM.T σ) (spinZ i) (spinZ (σ i)) := by
  unfold SemiconjBy
  ext u v
  rw [spinT_mul,spinZ_mul,spinZ,diagonal_apply,FSM.T]
  simp [eq_comm]

theorem spinX_covariant (σ : Equiv.Perm A) (i : A) :
    SemiconjBy (FSM.T σ) (spinX i) (spinX (σ i)) := by
  unfold SemiconjBy
  ext u v
  rw [spinT_mul,spinX_mul]
  simp [spinX,FSM.T,spinFlip_perm]

theorem spinJ_covariant (σ : Equiv.Perm A) (i : A) :
    SemiconjBy (FSM.T σ) (spinJ i) (spinJ (σ i)) := by
  unfold SemiconjBy
  ext u v
  rw [spinT_mul,spinJ_mul]
  simp [spinJ,FSM.T,spinFlip_perm]

private theorem block_covariant (σ : Equiv.Perm A) (B : Finset A)
    (D : A → SpinOp A) (h : ∀ i, SemiconjBy (FSM.T σ) (D i) (D (σ i))) :
    SemiconjBy (FSM.T σ) (∑ i ∈ B, D i) (∑ i ∈ B.map σ.toEmbedding, D i) := by
  unfold SemiconjBy
  rw [sum_map,mul_sum,sum_mul]
  exact sum_congr rfl fun i _ => h i

theorem blockZ_covariant (σ : Equiv.Perm A) (B : Finset A) :
    SemiconjBy (FSM.T σ) (blockZ B) (blockZ (B.map σ.toEmbedding)) :=
  block_covariant σ B _ (spinZ_covariant σ)

theorem blockX_covariant (σ : Equiv.Perm A) (B : Finset A) :
    SemiconjBy (FSM.T σ) (blockX B) (blockX (B.map σ.toEmbedding)) :=
  block_covariant σ B _ (spinX_covariant σ)

theorem blockJ_covariant (σ : Equiv.Perm A) (B : Finset A) :
    SemiconjBy (FSM.T σ) (blockJ B) (blockJ (B.map σ.toEmbedding)) :=
  block_covariant σ B _ (spinJ_covariant σ)

theorem spinK_covariant (σ : Equiv.Perm A) (B : Finset A) :
    SemiconjBy (FSM.T σ) (spinK B) (spinK (B.map σ.toEmbedding)) :=
  (((blockZ_covariant σ B).pow_right 2).add_right
    ((blockX_covariant σ B).pow_right 2)).sub_right ((blockJ_covariant σ B).pow_right 2)

theorem commute_totalX (σ : Equiv.Perm A) :
    Commute (FSM.T σ) (blockX univ) := by
  have h := blockX_covariant σ univ
  rw [Finset.map_univ_equiv] at h
  exact h

theorem commute_totalJ (σ : Equiv.Perm A) :
    Commute (FSM.T σ) (blockJ univ) := by
  have h := blockJ_covariant σ univ
  rw [Finset.map_univ_equiv] at h
  exact h

theorem spinK_commute_totalX (B : Finset A) :
    Commute (spinK B) (blockX univ) :=
  spinK_commute_of_swaps B _ fun _ _ => commute_totalX _

theorem spinK_commute_totalJ (B : Finset A) :
    Commute (spinK B) (blockJ univ) :=
  spinK_commute_of_swaps B _ fun _ _ => commute_totalJ _

end FTOD

end

noncomputable section
namespace FTOD
open Matrix Finset
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]

private theorem spinXZ (i j : A) :
    spinX i * spinZ j - spinZ j * spinX i = if i = j then -spinJ j else 0 := by
  ext u v
  rw [Matrix.sub_apply,spinZ,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl,Matrix.neg_apply]
    by_cases e : v = spinFlip i u
    · subst v
      simp only [spinX,spinJ,ite_true,spinFlip_self,spinValue_not]
      ring
    · simp [spinX,spinJ,e]
  · rw [ite_eq_right h,Matrix.zero_apply]
    by_cases e : v = spinFlip i u
    · subst v
      rw [spinFlip_other (Ne.symm h)]
      ring
    · simp [spinX,e]

private theorem spinJZ (i j : A) :
    spinJ i * spinZ j - spinZ j * spinJ i = if i = j then -spinX j else 0 := by
  ext u v
  rw [Matrix.sub_apply,spinZ,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl,Matrix.neg_apply]
    by_cases e : v = spinFlip i u
    · subst v
      simp only [spinX,spinJ,ite_true,spinFlip_self,spinValue_not,mul_neg,spinValue_sq]
      norm_num
    · simp [spinX,spinJ,e]
  · rw [ite_eq_right h,Matrix.zero_apply]
    by_cases e : v = spinFlip i u
    · subst v
      rw [spinFlip_other (Ne.symm h)]
      ring
    · simp [spinJ,e]

private theorem spinXJ (i j : A) :
    spinX i * spinJ j - spinJ j * spinX i = if i = j then -spinZ j else 0 := by
  ext u v
  rw [Matrix.sub_apply,spinX_mul,spinJ_mul]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl,Matrix.neg_apply,spinZ,Matrix.diagonal_apply]
    by_cases e : u = v
    · subst v
      simp only [spinX,spinJ,ite_true,spinFlip_twice,spinFlip_self,spinValue_not]
      ring
    · simp [spinX,spinJ,spinFlip_twice,e,Ne.symm e]
  · rw [ite_eq_right h,Matrix.zero_apply,spinJ,spinX,spinFlip_other (Ne.symm h),
      spinFlip_comm j i]
    split <;> ring

private theorem sum_spin_comm (D F H : A → SpinOp A)
    (h : ∀ i j, D i * F j - F j * D i = if i = j then -H j else 0)
    (B : Finset A) :
    (∑ i, D i) * (∑ j ∈ B, F j) - (∑ j ∈ B, F j) * (∑ i, D i) = -∑ j ∈ B, H j := by
  rw [mul_sum,sum_mul,← sum_sub_distrib,← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul,mul_sum,← sum_sub_distrib]
  simp only [h,sum_ite_eq',mem_univ,ite_true]

theorem totalX_comm_Z (B : Finset A) :
    blockX univ * blockZ B - blockZ B * blockX univ = -blockJ B :=
  sum_spin_comm spinX spinZ spinJ spinXZ B

theorem totalX_comm_J (B : Finset A) :
    blockX univ * blockJ B - blockJ B * blockX univ = -blockZ B :=
  sum_spin_comm spinX spinJ spinZ spinXJ B

theorem totalJ_comm_Z (B : Finset A) :
    blockJ univ * blockZ B - blockZ B * blockJ univ = -blockX B :=
  sum_spin_comm spinJ spinZ spinX spinJZ B

theorem totalJ_comm_X (B : Finset A) :
    blockJ univ * blockX B - blockX B * blockJ univ = blockZ B := by
  have h (i j : A) :
      spinJ i * spinX j - spinX j * spinJ i =
        if i = j then -(-spinZ j) else 0 := by
    rw [← neg_sub,spinXJ]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij,Ne.symm hij]
  simpa only [blockJ,blockX,blockZ,sum_neg_distrib,neg_neg] using sum_spin_comm spinJ spinX (fun i => -spinZ i) h B
end FTOD

end

noncomputable section
namespace FTOD
open Matrix Finset NormedSpace
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]

theorem trace_spin_derivation {D G : SpinOp A} (h : Commute D G) (P Q : SpinOp A) :
    trace ((G*P - P*G)*Q*D) + trace (P*(G*Q-Q*G)*D) = 0 := by
  have he : (G*P - P*G)*Q + P*(G*Q-Q*G) = G*(P*Q) - P*Q*G := by
    rw [sub_mul,mul_sub,Matrix.mul_assoc G,Matrix.mul_assoc P G,← Matrix.mul_assoc P Q]
    abel
  rw [← trace_add,← add_mul,he,sub_mul,trace_sub,sub_eq_zero]
  rw [Matrix.mul_assoc G,trace_mul_comm G,Matrix.mul_assoc (P*Q),h.eq,
    Matrix.mul_assoc (P*Q)]

theorem trace_spinK (B : Finset A) (D : SpinOp A)
    (hx : Commute D (blockX univ)) (hj : Commute D (blockJ univ)) :
    trace (spinK B * D) = 3 * trace ((blockZ B)^2 * D) := by
  have h1 := trace_spin_derivation hx (blockJ B) (blockZ B)
  have h2 := trace_spin_derivation hj (blockX B) (blockZ B)
  rw [totalX_comm_J,totalX_comm_Z,neg_mul,mul_neg,neg_mul,neg_mul,trace_neg,trace_neg] at h1
  rw [totalJ_comm_X,totalJ_comm_Z,mul_neg,neg_mul,trace_neg] at h2
  rw [spinK,sub_mul,add_mul,trace_sub,trace_add,pow_two,pow_two,pow_two]
  linarith only [h1,h2]

theorem trace_spinK_perm (B : Finset A) (σ : Equiv.Perm A) :
    trace (spinK B * FSM.T σ) =
      3 * ∑ u : A → Bool, if u ∘ σ = u then (∑ i ∈ B, spinValue (u i))^2 else 0 := by
  rw [trace_spinK B _ (commute_totalX σ) (commute_totalJ σ),FSM.trace_MT]
  refine congrArg (fun z : ℝ => 3 * z) (sum_congr rfl fun u _ => ?_)
  rw [pow_two,blockZ_diag,Matrix.diagonal_mul,Matrix.diagonal_apply]
  by_cases h : u ∘ σ = u
  · rw [ite_eq_left h,ite_eq_left h,h,pow_two]
  · rw [ite_eq_right h,ite_eq_right h,mul_zero]

theorem trace_spinK_exp (l : ℕ) (β : ℝ) (B : Finset (X l)) :
    trace (spinK B * exp (spinH l β)) =
      3 * total l β (fun σ =>
        ∑ u : X l → Bool, if u ∘ σ = u then (∑ i ∈ B, spinValue (u i))^2 else 0) := by
  rw [spinH,FSM.trace_exp,total,FSM.tot_eq,Finset.mul_sum]
  exact sum_congr rfl fun σ _ => by rw [trace_spinK_perm,mul_assoc]

end FTOD

end
