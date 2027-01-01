import Conjectures.EdgePublic.FerroDisjointBlockDeficit.Window

noncomputable section
namespace FTOD.EndWindow.Upper
open Finset
open scoped Classical

def tilt (q : ℕ) (s m : ℝ) := s * q * m^(2*(q-1))

def liftCost (q : ℕ) (s m : ℝ) := s * ((q:ℝ)-1) * m^(2*q)

theorem tangent_aux {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    (((n:ℝ)+1) * y^n) * (x-y) ≤ x^(n+1)-y^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh : 0 ≤ (x^(n+1)-y^(n+1))*(x-y) := by
      rcases le_total x y with h|h
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (pow_le_pow_left₀ hx h _)) (sub_nonpos.mpr h)
      · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy h _)) (sub_nonneg.mpr h)
    rw [Nat.cast_succ]
    simp only [pow_succ] at ih hh ⊢
    linarith only [mul_le_mul_of_nonneg_left ih hy,hh]

theorem tangent {x m s : ℝ} {q : ℕ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hq : 1 ≤ q) :
    -(s*x^q) ≤ liftCost q s m + (-tilt q s m) * x := by
  cases q with
  | zero => omega
  | succ q =>
    rw [tilt,liftCost,Nat.cast_succ,Nat.succ_sub_one,pow_mul m 2,pow_mul m 2]
    have ht := mul_le_mul_of_nonneg_left (tangent_aux hx (sq_nonneg m) q) hs
    simp only [pow_succ] at ht ⊢
    linarith only [ht]

variable {J : Type} [Fintype J] [DecidableEq J]

def coeff (A : Finset J) (x : J → ℝ) (q : ℕ) (s : ℝ) : ℝ :=
  ∑ I : Finset J, if A ⊆ I then ∏ i ∈ I, (-s) * (x i)^q else 0

lemma full_filter (A I : Finset J) :
    (∏ i ∈ (univ \ I), if i ∈ A then (0:ℝ) else 1) =
      if A ⊆ I then 1 else 0 := by
  by_cases h : A ⊆ I
  · rw [ite_eq_left h]
    exact prod_eq_one fun i hi => ite_eq_right (fun e => (mem_sdiff.mp hi).2 (h e))
  · rw [ite_eq_right h]
    obtain ⟨i,hi,hj⟩ := not_subset.mp h
    exact prod_eq_zero (mem_sdiff.mpr ⟨mem_univ i,hj⟩) (ite_eq_left hi)

lemma coeff_prod (A : Finset J) (x : J → ℝ) (q : ℕ) (s : ℝ) :
    coeff A x q s =
      ∏ i : J, ((-s) * (x i)^q + if i ∈ A then 0 else 1) := by
  rw [coeff,prod_add]
  have he : (univ : Finset J).powerset = univ := by ext; simp
  rw [he]
  refine sum_congr rfl fun I _ => ?_
  rw [full_filter]
  split <;> simp

theorem coeff_bound {q : ℕ} (hq : 1 ≤ q) {s : ℝ}
    (hs : 0 ≤ s) (hs' : 2*s ≤ 1) (m : ℝ) (A : Finset J)
    (x : J → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    |coeff A x q s| ≤ (2*s)^A.card * Real.exp (Fintype.card J * liftCost q s m) *
      Real.exp ((-tilt q s m) * ∑ i, x i) := by
  have hi (i : J) :
      |(-s)*(x i)^q + if i ∈ A then 0 else 1| ≤
      (if i ∈ A then 2*s else 1) * Real.exp (liftCost q s m + (-tilt q s m) * x i) := by
    have hn := pow_nonneg (hx i).1 q
    have hh := pow_le_one₀ (hx i).1 (hx i).2 (n:=q)
    have ht := (Real.add_one_le_exp _).trans
      (Real.exp_le_exp.mpr (tangent (m:=m) hs (hx i).1 hq))
    have ht' := mul_le_of_le_one_right hs hh
    split
    · rw [add_zero,abs_mul,abs_neg,abs_of_nonneg hs,abs_of_nonneg hn]
      exact ht'.trans (by nlinarith only [hs,
        mul_le_mul_of_nonneg_left (show 1/2 ≤ Real.exp
          (liftCost q s m + (-tilt q s m) * x i) by linarith) hs])
    · rw [one_mul,neg_mul,abs_of_nonneg (by linarith only [hs',ht'])]
      exact ht
  rw [coeff_prod,Finset.abs_prod]
  refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hi i)).trans_eq ?_
  rw [prod_mul_distrib,← Real.exp_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,
    ← mul_sum,Real.exp_add,← prod_filter,filter_mem_eq_inter,univ_inter,prod_const,mul_assoc]

end FTOD.EndWindow.Upper
