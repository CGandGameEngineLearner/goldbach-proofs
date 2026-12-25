import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- A finite-horizon proof of synchronization for a growing block.
The scalar coordinates are adapted from David Leen, Exact rates in
Collatz synchronization, and the crossing scale is inspired by
Lyapunov Weaver, Synchronization of growing Collatz blocks and
selected references, Theorem 1. All arguments below are finite.
We charge inactive steps by a truncated divisibility potential, and
count images directly at the crossing instead of counting runs. -/

open Finset
noncomputable section
namespace AnchorFusion

/-- With the lower odd count first, the two current values are z and 3^k z + c. -/
structure St where
  k : ℕ
  c : ℤ

def pack (k : ℕ) (c : ℤ) : St := ⟨k, if k = 0 then |c| else c⟩

def left (x : St) : St :=
  if x.c % 2 = 0 then ⟨x.k, x.c / 2⟩ else ⟨x.k + 1, (3*x.c+1) / 2⟩

def right (x : St) : St :=
  if x.c % 2 = 0 then ⟨x.k, (3*x.c+1-3^x.k)/2⟩
  else if x.k = 0 then ⟨1, (1-3*x.c)/2⟩
  else pack (x.k-1) ((x.c-3^(x.k-1))/2)

def live (x : St) : ℝ := if x.k = 0 ∧ x.c = 0 then 0 else 1

def av (f : St → ℝ) (x : St) : ℝ := (f (left x) + f (right x)) / 2

def ev : ℕ → (St → ℝ) → St → ℝ
  | 0, f => f
  | n+1, f => av (ev n f)

def cost (n : ℕ) (f : St → ℝ) (x : St) : ℝ :=
  ∑ j ∈ range n, ev j f x

def tail (n : ℕ) := ev n live

theorem live_bounds (x : St) : 0 ≤ live x ∧ live x ≤ 1 := by
  unfold live
  split <;> norm_num

theorem move_level (x : St) :
    (left x).k ≤ x.k+1 ∧ (right x).k ≤ x.k+1 ∧ x.k ≤ (left x).k+1 ∧ x.k ≤ (right x).k+1 := by
  unfold left right pack
  split_ifs <;> simp only <;> omega

theorem ev_mono {f g : St → ℝ} (h : ∀ x, f x ≤ g x) (n : ℕ) (x : St) :
    ev n f x ≤ ev n g x := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih =>
    rw [ev,ev,av,av]
    exact div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num)

theorem ev_const (n : ℕ) (b : ℝ) (x : St) : ev n (fun _ => b) x = b := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [ev,av,ih,ih]; ring

theorem ev_add (i j : ℕ) (f : St → ℝ) (x : St) :
    ev (i+j) f x = ev i (ev j f) x := by
  induction i generalizing x with
  | zero => rw [zero_add]; rfl
  | succ i ih => rw [Nat.succ_add,ev,ev,av,av,ih,ih]

theorem ev_plus (n : ℕ) (f g : St → ℝ) (x : St) :
    ev n (fun y => f y + g y) x = ev n f x + ev n g x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [ev,ev,ev,av,av,av,ih,ih]; ring

theorem ev_scale (n : ℕ) (a : ℝ) (f : St → ℝ) (x : St) :
    ev n (fun y => a * f y) x = a * ev n f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [ev,ev,av,av,ih,ih]; ring

theorem ev_nn {f : St → ℝ} (h : ∀ x, 0 ≤ f x) (n : ℕ) (x : St) :
    0 ≤ ev n f x := by
  exact (ev_const n 0 x).symm.le.trans (ev_mono (f := fun _ => 0) h n x)

theorem cost_nn {f : St → ℝ} (h : ∀ x, 0 ≤ f x) (n : ℕ) (x : St) :
    0 ≤ cost n f x := sum_nonneg fun j _ => ev_nn h j x

theorem cost_plus (n : ℕ) (f g : St → ℝ) (x : St) :
    cost n (fun y => f y + g y) x = cost n f x + cost n g x := by
  simp only [cost,ev_plus,sum_add_distrib]

theorem cost_scale (n : ℕ) (a : ℝ) (f : St → ℝ) (x : St) :
    cost n (fun y => a * f y) x = a * cost n f x := by
  simp only [cost,ev_scale,mul_sum]

theorem cost_mono {f g : St → ℝ} (h : ∀ x, f x ≤ g x) (n : ℕ) (x : St) :
    cost n f x ≤ cost n g x := sum_le_sum fun j _ => ev_mono h j x

theorem cost_add (n m : ℕ) (f : St → ℝ) (x : St) :
    cost (n+m) f x = cost n f x + cost m (ev n f) x := by
  unfold cost
  rw [sum_range_add]
  congr 1
  exact sum_congr rfl fun j _ => by rw [Nat.add_comm n j,ev_add]

theorem cost_next (n : ℕ) (f : St → ℝ) (x : St) :
    cost n (av f) x + f x = cost n f x + ev n f x := by
  have e := cost_add 1 n f x
  rw [Nat.add_comm 1 n] at e
  have e' : cost (n+1) f x = cost n f x + ev n f x := sum_range_succ _ _
  rw [← e',add_comm]
  simpa only [cost,sum_range_one,ev] using e.symm

theorem cost_drift (n : ℕ) (f g v : St → ℝ) (x : St)
    (hv : ∀ y, 0 ≤ v y) (h : ∀ y, f y + av v y ≤ g y + v y) :
    cost n f x ≤ cost n g x + v x := by
  have z := cost_mono (f := fun y => f y + av v y) (g := fun y => g y + v y) h n x
  rw [cost_plus, cost_plus] at z
  linarith only [z,cost_next n v x,ev_nn hv n x]

theorem tail_bounds (n : ℕ) (x : St) : 0 ≤ tail n x ∧ tail n x ≤ 1 := by
  refine ⟨ev_nn (fun y => (live_bounds y).1) _ _, ?_⟩
  exact (ev_mono (g := fun _ => 1) (fun y => (live_bounds y).2) n x).trans
    (ev_const n 1 x).le

theorem tail_mono (x : St) : Antitone (fun n => tail n x) := by
  apply antitone_nat_of_succ_le
  intro n
  unfold tail
  rw [ev_add n 1]
  apply ev_mono
  rintro ⟨j,c⟩
  by_cases h : j = 0 ∧ c = 0
  · obtain ⟨rfl,rfl⟩ := h
    norm_num [ev,av,left,right,live]
  · have h1 : live ⟨j,c⟩ = 1 := by simp [live,h]
    rw [h1]
    exact (tail_bounds 1 _).2

theorem tail_cost (n : ℕ) (x : St) : (n:ℝ) * tail n x ≤ cost n live x := by
  calc
    _ = ∑ _j ∈ range n, tail n x := by simp
    _ ≤ _ := sum_le_sum fun j hj => tail_mono x (mem_range.mp hj).le

end AnchorFusion
end
