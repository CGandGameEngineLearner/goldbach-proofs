import Conjectures.ArxivProblems.JudiciousUniform.Last

/-!
A known outside item may only decrease the remaining waiting time.
-/

noncomputable section
namespace UniformPartition
open Finset
open scoped Classical

variable {V : Type} [DecidableEq V]

variable {F : Finset V → Prop} {S : Finset V} {x : V}

lemma advance (up : Up F) (hx : x ∈ S) : wait (give F x) (S.erase x) ≤ wait F S := by
  induction S using Finset.strongInductionOn generalizing F with
  | _ S ih =>
    have l : loss (give F x ∅) ≤ loss (F ∅) := loss_le (up (empty_subset _))
    have t (y) (hy : y ∈ S.erase x) :
        wait (give (give F x) y) ((S.erase x).erase y) ≤ wait (give F y) (S.erase y) := by
      obtain ⟨ne,m⟩ := mem_erase.mp hy
      rw [give_comm,erase_right_comm]
      exact ih (S.erase y) (erase_ssubset m) (up.give y) (mem_erase.mpr ⟨ne.symm,hx⟩)
    have e := first (give F x) (S.erase x)
    rw [smaller hx] at e
    have r := first F S
    rw [←sum_erase_add _ _ hx] at r
    rw [← mul_le_mul_iff_right₀ (show (0:ℝ)<S.card+1 by positivity),r,add_mul,
      one_mul,e,← add_assoc]
    exact add_le_add_left (add_le_add l (sum_le_sum t)) _

lemma budget (F : Finset V → Prop) (S : Finset V) :
    ∑ x ∈ S, (wait F S - wait (give F x) (S.erase x)) = loss (F ∅) - wait F S := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith [first F S]

lemma stays (up : Up F) (hx : x ∈ S) (h : wait F S = 1) :
    wait (give F x) (S.erase x) = 1 := by
  have hs := single_le_sum (f:=fun y => wait F S - wait (give F y) (S.erase y))
    (fun y hy => sub_nonneg.mpr (advance up hy)) hx
  rw [budget,h] at hs
  have l : loss (F ∅) ≤ 1 := by unfold loss; split <;> norm_num
  linarith [(bounds (give F x) (S.erase x)).2]

lemma wait_pos (F : Finset V → Prop) (S : Finset V) (h : ¬ F ∅) :
    0 < wait F S := by
  rw [← mul_lt_mul_iff_right₀ (show (0:ℝ)<S.card+1 by positivity),mul_zero,first]
  exact add_pos_of_pos_of_nonneg (by simp [loss,h])
    (sum_nonneg fun _ _ => (bounds _ _).1)

end UniformPartition

