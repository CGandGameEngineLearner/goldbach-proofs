import Mathlib

/-!
The mean failure probability before a random mark. We define it by
conditioning on the first item. No probability theory is required.
-/

noncomputable section
namespace UniformPartition
open Finset
open scoped Classical

variable {V : Type} [DecidableEq V]

def loss (P : Prop) : ℝ := if P then 0 else 1

def Up (F : Finset V → Prop) : Prop :=
  ∀ ⦃S T⦄, S ⊆ T → F S → F T

def give (F : Finset V → Prop) (x : V) (T : Finset V) := F (insert x T)

lemma Up.give {F : Finset V → Prop} (h : Up F) (x : V) : Up (UniformPartition.give F x) :=
  fun _ _ hs => h (insert_subset_insert _ hs)

lemma give_comm (F : Finset V → Prop) (x y : V) :
    give (give F x) y = give (give F y) x := by
  funext T
  simp only [give,insert_comm x y T]

def wait (F : Finset V → Prop) (S : Finset V) : ℝ :=
  (loss (F ∅) + ∑ x ∈ S.attach, wait (give F x.val) (S.erase x.val)) / (S.card + 1 : ℝ)
termination_by S.card
decreasing_by exact card_erase_lt_of_mem (by simp)

lemma first (F : Finset V → Prop) (S : Finset V) :
    (S.card + 1 : ℝ) * wait F S =
      loss (F ∅) + ∑ x ∈ S, wait (give F x) (S.erase x) := by
  rw [wait,sum_attach S (fun x => wait (give F x) (S.erase x)), mul_div_cancel₀ _ (by positivity)]

lemma loss_le {A B : Prop} (h : A → B) : loss B ≤ loss A := by
  unfold loss
  split_ifs <;> norm_num; tauto

lemma bounds (F : Finset V → Prop) (S : Finset V) : 0 ≤ wait F S ∧ wait F S ≤ 1 := by
  induction S using Finset.strongInductionOn generalizing F with
  | _ S ih =>
    have h (x) (hx : x ∈ S) := ih (S.erase x) (erase_ssubset hx) (give F x)
    have l : 0 ≤ loss (F ∅) ∧ loss (F ∅) ≤ 1 := by unfold loss; split <;> norm_num
    have p : 0 < (S.card + 1 : ℝ) := by positivity
    constructor
    · rw [← mul_le_mul_iff_right₀ p,first,mul_zero]
      exact add_nonneg l.1 (sum_nonneg fun x hx => (h x hx).1)
    rw [← mul_le_mul_iff_right₀ p,first,mul_one,add_comm (S.card:ℝ)]
    refine add_le_add l.2 ?_
    simpa using sum_le_sum (s:=S) (fun x hx => (h x hx).2)

lemma wait_zero {F : Finset V → Prop} (up : Up F) (hf : F ∅) (S : Finset V) :
    wait F S = 0 := by
  induction S using Finset.strongInductionOn generalizing F with
  | _ S ih =>
    apply mul_left_cancel₀ (show (S.card+1:ℝ) ≠ 0 by positivity)
    rw [first,mul_zero,show loss (F ∅) = 0 by simp [loss,hf],zero_add]
    exact sum_eq_zero fun x hx =>
      ih (S.erase x) (erase_ssubset hx) (up.give x) (up (empty_subset _) hf)

end UniformPartition
