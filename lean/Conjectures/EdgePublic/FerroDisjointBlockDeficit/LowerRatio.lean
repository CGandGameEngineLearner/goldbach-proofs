import Conjectures.EdgePublic.FerroDisjointBlockDeficit.LowerLift

noncomputable section
namespace FTOD.EndWindow.Last
open Finset Equiv Matrix NormedSpace
open scoped Classical Matrix.Norms.L2Operator

variable {l : ℕ} {B G : Finset (X l)} {q N : ℕ} {C : ℝ}
variable (P : Expansion B G q C N)

abbrev letters (j : ↥G) := fun e : ↥(P.inside j) => tau l e.val

def ratio (t : ℝ) (j : ↥G) (y : Perm (X l)) : ℝ :=
  ∑ i ∈ P.terms j, if y = P.perm j i then P.coeff j i / FSM.ww (letters P j) t (P.perm j i)
    else 0

def pay (t : ℝ) (j : ↥G) (x : State l G) : ℝ :=
  match x.2 j with
  | none => 0
  | some y => ratio P t j y

def factor (t : ℝ) (I : Finset ↥G) (x : State l G) : ℝ :=
  ∏ j ∈ I, pay P t j x

def insertOne (j : ↥G) (F : Perm (X l) → ℝ) (x : Perm (X l)) : ℝ :=
  ∑ i ∈ P.terms j, P.coeff j i * F (x * P.perm j i)

theorem word_lower {t : ℝ} (ht : 0 < t) (j : ↥G) (i : P.K) (hi : i ∈ P.terms j) :
    ∃ n : ℕ, n ≤ N ∧ t^n / (n.factorial:ℝ) ≤ FSM.ww (letters P j) t (P.perm j i) := by
  obtain ⟨n, hn, p, hp⟩ := P.word j i hi
  refine ⟨n, hn, ?_⟩
  let f : Perm (X l) → ℝ := fun y => if y = P.perm j i then 1 else 0
  have hf (y : Perm (X l)) : 0 ≤ f y := by unfold f; split <;> norm_num
  have hs : 1 ≤ ∑ z : Fin n → ↥(P.inside j), f (FSM.net (letters P j) z) := by
    have hu := single_le_sum (f := fun z : Fin n → ↥(P.inside j) =>
      f (FSM.net (letters P j) z)) (fun z _ => hf _) (mem_univ p)
    change FSM.net (letters P j) p = _ at hp
    simpa only [hp, f, ite_true] using hu
  calc
    _ ≤ t^n / (n.factorial:ℝ) * (∑ z : Fin n → ↥(P.inside j), f (FSM.net (letters P j) z)) :=
      le_mul_of_one_le_right (by positivity) hs
    _ ≤ _ := (FSM.tot_summable (letters P j) t f).le_tsum n
      (fun _ _ => mul_nonneg (by positivity) (sum_nonneg fun _ _ => hf _))

theorem denom_pos {t : ℝ} (ht : 0 < t) (j : ↥G) (i : P.K) (hi : i ∈ P.terms j) :
    0 < FSM.ww (letters P j) t (P.perm j i) := by
  obtain ⟨n, _, hn⟩ := word_lower P ht j i hi
  exact lt_of_lt_of_le (by positivity) hn

theorem ratio_bd {t : ℝ} (ht : 0 < t) (j : ↥G) (y : Perm (X l)) :
    |ratio P t j y| ≤ envelope t C N := by
  let R := ∑ n ∈ range (N+1), (n.factorial:ℝ) / t^n
  have hr : 0 ≤ R := sum_nonneg fun _ _ => by positivity
  unfold ratio
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ P.terms j, |P.coeff j i| * R := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨n, hn, h⟩ := word_lower P ht j i hi
      have hw := denom_pos P ht j i hi
      split
      · rw [abs_div, abs_of_pos hw, div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have hx := one_div_le_one_div_of_le (by positivity) h
        rw [one_div, one_div, inv_div] at hx
        exact hx.trans (single_le_sum (f := fun n : ℕ => (n.factorial:ℝ) / t^n)
          (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hn)))
      · rw [abs_zero]
        exact mul_nonneg (abs_nonneg _) hr
    _ ≤ C * R := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (P.bd j) hr

theorem pay_bd {t : ℝ} (ht : 0 < t) (hC : 0 ≤ C) (j : ↥G) (x : State l G) :
    |pay P t j x| ≤ envelope t C N := by
  unfold pay
  split
  · rw [abs_zero]
    exact mul_nonneg hC (sum_nonneg fun _ _ => by positivity)
  · exact ratio_bd P ht j _

theorem ratio_sum {t : ℝ} (ht : 0 < t) (j : ↥G) (F : Perm (X l) → ℝ) :
    FSM.totf (letters P j) t (fun y => F y * ratio P t j y) =
      ∑ i ∈ P.terms j, P.coeff j i * F (P.perm j i) := by
  rw [FSM.tot_eq]
  simp only [ratio, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, sum_ite_eq', mem_univ, ite_true]
  have hw := (denom_pos P ht j i hi).ne'
  field_simp

end FTOD.EndWindow.Last
