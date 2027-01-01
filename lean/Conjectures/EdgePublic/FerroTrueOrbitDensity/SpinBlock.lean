import Conjectures.EdgePublic.FerroTrueOrbitDensity.Basic
import Conjectures.EdgePublic.FerroTrueOrbitDensity.SpinTrace

noncomputable section
namespace FTOD
open Matrix
open scoped Classical

abbrev SpinOp (A : Type) := FSM.Mat (A → Bool)

variable {A : Type}

def spinZ [Fintype A] (i : A) : SpinOp A := diagonal fun u => spinValue (u i)

theorem spinZ_transpose [Fintype A] (i : A) : (spinZ i)ᵀ = spinZ i := by
  simp [spinZ]

variable [DecidableEq A]

def spinFlip (i : A) (u : A → Bool) : A → Bool :=
  fun a => if a = i then !(u a) else u a

theorem spinFlip_self (i : A) (u : A → Bool) : spinFlip i u i = !(u i) := by
  simp [spinFlip]

theorem spinFlip_other {i j : A} (h : j ≠ i) (u : A → Bool) :
    spinFlip i u j = u j := by
  simp [spinFlip, h]

theorem spinFlip_twice (i : A) (u : A → Bool) :
    spinFlip i (spinFlip i u) = u := by
  funext a
  by_cases h : a = i <;> simp [spinFlip,h]

theorem spinFlip_comm (i j : A) (u : A → Bool) :
    spinFlip i (spinFlip j u) = spinFlip j (spinFlip i u) := by
  funext a
  by_cases h : a = i <;> by_cases h' : a = j <;> simp_all [spinFlip]

theorem spinValue_not (b : Bool) : spinValue (!b) = -spinValue b := by
  cases b <;> norm_num [spinValue]

theorem spinValue_sq (b : Bool) : spinValue b * spinValue b = 1/4 := by
  cases b <;> norm_num [spinValue]

theorem spinFlip_perm (σ : Equiv.Perm A) (i : A) (u : A → Bool) :
    spinFlip i (u ∘ σ) = spinFlip (σ i) u ∘ σ := by
  funext a
  simp [spinFlip,σ.injective.eq_iff]

theorem spin_perm_same {i j : A} {u : A → Bool} (h : u i = u j) :
    u ∘ Equiv.swap i j = u := by
  funext a
  by_cases hi : a = i
  · subst a
    simp [h]
  by_cases hj : a = j
  · subst a
    simp [h]
  simp only [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hi hj]

theorem spin_perm_diff {i j : A} {u : A → Bool} (h : u i ≠ u j) :
    u ∘ Equiv.swap i j = spinFlip j (spinFlip i u) := by
  have hij : i ≠ j := fun e => h (congrArg u e)
  have hs : u j = !(u i) := by
    cases hi : u i <;> cases hj : u j <;> simp_all
  funext a
  by_cases hi : a = i
  · subst a
    simp [spinFlip,hij,hs]
  by_cases hj : a = j
  · subst a
    simp [spinFlip,hij.symm,hs]
  simp [spinFlip,Equiv.swap_apply_of_ne_of_ne hi hj,hi,hj]

variable [Fintype A]

def spinX (i : A) : SpinOp A := fun u v => if v = spinFlip i u then 1/2 else 0
def spinJ (i : A) : SpinOp A := fun u v => if v = spinFlip i u then spinValue (u i) else 0

theorem spinZ_mul (i : A) (D : SpinOp A) (u v : A → Bool) :
    (spinZ i * D) u v = spinValue (u i) * D u v :=
  Matrix.diagonal_mul _ _ _ _

theorem spinX_mul (i : A) (D : SpinOp A) (u v : A → Bool) :
    (spinX i * D) u v = (1/2:ℝ) * D (spinFlip i u) v := by
  simp only [Matrix.mul_apply,spinX,ite_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]

theorem spinJ_mul (i : A) (D : SpinOp A) (u v : A → Bool) :
    (spinJ i * D) u v = spinValue (u i) * D (spinFlip i u) v := by
  simp only [Matrix.mul_apply,spinJ,ite_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]

theorem spinX_transpose (i : A) : (spinX i)ᵀ = spinX i := by
  ext u v
  have h : u = spinFlip i v ↔ v = spinFlip i u := by
    constructor <;> rintro rfl <;> rw [spinFlip_twice]
  simp [Matrix.transpose_apply,spinX,h]

theorem spinJ_transpose (i : A) : (spinJ i)ᵀ = -spinJ i := by
  ext u v
  by_cases h : v = spinFlip i u
  · subst v
    simp [Matrix.transpose_apply,spinJ,spinFlip_twice,spinFlip_self,spinValue_not]
  · have hh : u ≠ spinFlip i v := fun hu => h (by rw [hu,spinFlip_twice])
    simp [Matrix.transpose_apply,spinJ,h,hh]

end FTOD

end

noncomputable section
namespace FTOD
open Matrix Finset
open scoped Classical

variable {A : Type} [Fintype A]

def blockZ (B : Finset A) : SpinOp A := ∑ i ∈ B, spinZ i

theorem blockZ_diag (B : Finset A) :
    blockZ B = diagonal (fun u : A → Bool => ∑ i ∈ B, spinValue (u i)) := by
  ext u v
  rw [blockZ,Matrix.sum_apply]
  by_cases e : u = v <;> simp [spinZ,e]

theorem blockZ_univ : blockZ (univ : Finset A) = spinM A := blockZ_diag _

variable [DecidableEq A]

def blockX (B : Finset A) : SpinOp A := ∑ i ∈ B, spinX i
def blockJ (B : Finset A) : SpinOp A := ∑ i ∈ B, spinJ i

def spinK (B : Finset A) : SpinOp A :=
  (blockZ B)^2 + (blockX B)^2 - (blockJ B)^2

def spinPair (i j : A) : SpinOp A := spinZ i * spinZ j + spinX i * spinX j - spinJ i * spinJ j

theorem spinPair_self (i : A) : spinPair i i = (3/4:ℝ) • (1 : SpinOp A) := by
  ext u v
  rw [spinPair,Matrix.sub_apply,Matrix.add_apply,spinZ_mul,spinX_mul,spinJ_mul,spinZ,diagonal_apply]
  simp only [spinX,spinJ,spinFlip_twice,spinFlip_self,spinValue_not,
    Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases h : u = v
  · subst v
    simp only [ite_true, mul_neg, spinValue_sq]
    norm_num
  · simp [h,Ne.symm h]

theorem spinPair_ne {i j : A} (h : i ≠ j) :
    spinPair i j = (-(1/4:ℝ)) • (1 : SpinOp A) + (1/2:ℝ) • FSM.T (Equiv.swap i j) := by
  ext u v
  rw [spinPair,Matrix.sub_apply,Matrix.add_apply,spinZ_mul,spinX_mul,spinJ_mul,spinZ,diagonal_apply]
  simp only [spinX,spinJ,spinFlip_other h.symm,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,FSM.T]
  by_cases e : u i = u j
  · rw [spin_perm_same e,e]
    by_cases huv : u = v
    · subst v
      simp only [ite_true,spinValue_sq]
      split_ifs <;> norm_num [spinValue_sq]
    · simp only [ite_eq_right huv,ite_eq_right (Ne.symm huv)]
      split_ifs <;> norm_num [spinValue_sq]
  · have es : spinValue (u i) * spinValue (u j) = -(1/4:ℝ) := by
      cases hi : u i <;> cases hj : u j <;> simp_all [spinValue] <;> norm_num
    rw [spin_perm_diff e]
    split_ifs <;> norm_num [es]

theorem spinPair_eq (i j : A) :
    spinPair i j = ((if j = i then (1:ℝ) else 0) - 1/4) • (1 : SpinOp A) +
      (1/2:ℝ) • (if j = i then 0 else FSM.T (Equiv.swap i j)) := by
  by_cases h : j = i
  · subst j
    rw [spinPair_self,ite_eq_left rfl,ite_eq_left rfl,smul_zero,add_zero]
    norm_num
  · rw [spinPair_ne (Ne.symm h),ite_eq_right h,ite_eq_right h,zero_sub]

theorem spinK_sum (B : Finset A) :
    spinK B = ∑ i ∈ B, ∑ j ∈ B, spinPair i j := by
  simp only [spinK,blockZ,blockX,blockJ,spinPair,pow_two,sum_mul_sum,
    sum_add_distrib,sum_sub_distrib]

theorem spinK_eq (B : Finset A) :
    spinK B = ((B.card:ℝ) - (B.card:ℝ)^2 / 4) • (1 : SpinOp A) +
      (1/2:ℝ) • ∑ i ∈ B, ∑ j ∈ B, if j = i then 0 else FSM.T (Equiv.swap i j) := by
  rw [spinK_sum]
  simp_rw [spinPair_eq]
  simp only [sum_add_distrib,← Finset.sum_smul, ← Finset.smul_sum]
  have hc : (∑ i ∈ B, ∑ j ∈ B, ((if j = i then (1:ℝ) else 0) - 1/4)) =
      (B.card:ℝ) - (B.card:ℝ)^2/4 := by
    simp_rw [sum_sub_distrib,Finset.sum_ite_eq']
    rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (fun i hi => ite_eq_left hi)]
    simp only [sum_const,nsmul_eq_mul]
    ring
  rw [hc]

theorem spinK_commute_of_swaps (B : Finset A) (D : SpinOp A)
    (h : ∀ i j : A, Commute (FSM.T (Equiv.swap i j)) D) :
    Commute (spinK B) D := by
  rw [spinK_eq]
  refine ((Commute.one_left _).smul_left _).add_left (Commute.smul_left ?_ _)
  refine Commute.sum_left _ _ _ (fun i _ => Commute.sum_left _ _ _ (fun j _ => ?_))
  split
  · exact Commute.zero_left _
  · exact h _ _

theorem spinK_commute (B : Finset A) : Commute (spinK B) (spinM A) :=
  spinK_commute_of_swaps B _ (fun _ _ => spin_commute _)

end FTOD

end

noncomputable section
namespace FTOD
open Matrix Finset
open scoped Classical

variable {A : Type} [Fintype A]

theorem blockZ_transpose (B : Finset A) : (blockZ B)ᵀ = blockZ B := by
  simp only [blockZ,transpose_sum,spinZ_transpose]

variable [DecidableEq A]

theorem blockX_transpose (B : Finset A) : (blockX B)ᵀ = blockX B := by
  simp only [blockX,transpose_sum,spinX_transpose]

theorem blockJ_transpose (B : Finset A) : (blockJ B)ᵀ = -blockJ B := by
  simp only [blockJ,transpose_sum,spinJ_transpose,sum_neg_distrib]

theorem spinK_transpose (B : Finset A) : (spinK B)ᵀ = spinK B := by
  simp only [spinK,transpose_add,transpose_sub,transpose_pow,blockZ_transpose,
    blockX_transpose,blockJ_transpose,neg_sq]

theorem spinK_shift_pos (B : Finset A) (t : ℝ) :
    (spinK B - (2*t) • blockZ B + t^2 • (1 : SpinOp A)).PosSemidef := by
  have h := ((FSM.psd_tm (blockZ B - t • (1 : SpinOp A))).add
    (FSM.psd_tm (blockX B))).add (FSM.psd_tm (blockJ B))
  rw [transpose_sub,transpose_smul,transpose_one,blockZ_transpose,blockX_transpose,
    blockJ_transpose,neg_mul] at h
  have he : (blockZ B - t • (1 : SpinOp A)) * (blockZ B - t • (1 : SpinOp A)) =
      (blockZ B)^2 - (2*t) • blockZ B + t^2 • (1 : SpinOp A) := by
    rw [sub_mul,mul_sub,mul_sub,mul_smul_comm,mul_one,smul_mul_assoc,one_mul,
      smul_mul_assoc,one_mul,smul_smul,two_mul,add_smul,pow_two,pow_two]
    abel
  rw [he] at h
  have eq : spinK B - (2*t) • blockZ B + t^2 • (1 : SpinOp A) =
      ((blockZ B)^2 - (2*t) • blockZ B + t^2 • (1 : SpinOp A)) +
        blockX B * blockX B + -(blockJ B * blockJ B) := by
    simp only [spinK,pow_two]
    abel
  rw [eq]
  exact h

theorem spinK_pos (B : Finset A) : (spinK B).PosSemidef := by
  simpa using spinK_shift_pos B 0

end FTOD

end
