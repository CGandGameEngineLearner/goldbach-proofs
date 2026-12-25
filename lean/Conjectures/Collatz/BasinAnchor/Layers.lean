import Conjectures.Collatz.BasinAnchor.Depth

open Finset
noncomputable section
namespace AnchorFusion

def layer (r : ℕ) (x : St) : ℝ := if x.k = r then live x else 0

def jump (r : ℕ) (x : St) : ℝ := if x.k = r ∧ x.c % 2 ≠ 0 then 1 else 0

def height (x : St) := (x.k : ℝ)

def budget (n : ℕ) (x : St) := 1 + height x + cost n (layer 0) x

lemma layer_nn (r : ℕ) (x : St) : 0 ≤ layer r x := by
  rw [layer]
  split
  · exact (live_bounds x).1
  · exact le_rfl

lemma height_nn (x : St) : 0 ≤ height x := Nat.cast_nonneg _

lemma one_le_budget (n : ℕ) (x : St) : 1 ≤ budget n x := by
  unfold budget
  linarith only [height_nn x, cost_nn (layer_nn 0) n x]

lemma budget_mono {n m : ℕ} (h : n ≤ m) (x : St) : budget n x ≤ budget m x := by
  unfold budget cost
  exact add_le_add_right (sum_le_sum_of_subset_of_nonneg (range_mono h)
    (fun _ _ _ => ev_nn (layer_nn 0) _ _)) _

lemma height_step (x : St) : av height x ≤ height x + layer 0 x := by
  by_cases he : x.c % 2 = 0
  · have hh : av height x = height x := by
      simp only [av,height,left,right,he,ite_true]
      ring
    rw [hh]
    exact le_add_of_nonneg_right (layer_nn 0 x)
  by_cases hz : x.k = 0
  · have hc : x.c ≠ 0 := by omega
    norm_num [av,height,layer,live,left,right,he,hz,hc]
  · simp only [av,height,layer,left,right,he,ite_false,hz,pack,Nat.cast_add,Nat.cast_one,
      Nat.cast_sub (by omega : 1 ≤ x.k)]
    ring_nf
    exact le_rfl

lemma ev_height_le (n : ℕ) (x : St) :
    ev n height x ≤ height x + cost n (layer 0) x := by
  induction n with
  | zero => simp [cost,ev]
  | succ n ih =>
    have h := ev_mono (f := av height) (g := fun y => height y + layer 0 y) height_step n x
    rw [ev_plus] at h
    rw [ev_add n 1]
    change ev n (av height) x ≤ _
    have hc : cost (n+1) (layer 0) x = cost n (layer 0) x + ev n (layer 0) x :=
      sum_range_succ _ _
    linarith only [ih,h,hc]

lemma cost_height_le (n : ℕ) (x : St) : cost n height x ≤ n * budget n x := by
  calc
    _ ≤ ∑ _j ∈ range n, budget n x := by
      refine sum_le_sum fun j hj => ?_
      apply le_trans _ (budget_mono (mem_range.mp hj).le x)
      unfold budget
      linarith only [ev_height_le j x]
    _ = _ := by simp

def cap (r : ℕ) (x : St) : ℝ := 2 * (min x.k r : ℕ)

lemma cap_step {r : ℕ} (hr : 0 < r) (x : St) :
    jump r x + av (cap r) x ≤ 2 * layer 0 x + cap r x := by
  by_cases he : x.c % 2 = 0
  · have hh : av (cap r) x = cap r x := by
      simp only [av,cap,left,right,he,ite_true]
      ring
    rw [hh,show jump r x = 0 by simp [jump,he]]
    linarith only [layer_nn 0 x]
  by_cases hz : x.k = 0
  · have hc : x.c ≠ 0 := by omega
    norm_num [av,cap,jump,layer,left,right,he,hz,hc,live,hr.ne', Ne.symm hr.ne',
      min_eq_left (show (1:ℝ) ≤ r by exact_mod_cast (show 1 ≤ r from hr))]
  · have h : jump r x + (min (x.k+1) r : ℕ) + (min (x.k-1) r : ℕ) ≤
        2 * (min x.k r : ℕ) := by
      unfold jump
      split <;> exact_mod_cast (by omega)
    simp only [av,cap,left,right,he,ite_false,hz,pack]
    linarith only [h,layer_nn 0 x]

lemma cost_jump {r : ℕ} (hr : 0 < r) (n : ℕ) (x : St) :
    cost n (jump r) x ≤ 2 * budget n x := by
  have h := cost_drift n (jump r) (fun y => 2 * layer 0 y) (cap r) x
    (fun y => by unfold cap; positivity) (cap_step hr)
  rw [cost_scale] at h
  have e : (min x.k r : ℕ) ≤ height x := by
    unfold height
    exact_mod_cast min_le_left x.k r
  unfold cap at h
  unfold budget
  linarith only [e,h]

def waitCredit (r : ℕ) (x : St) : ℝ :=
  2 * (if x.k = r then credit (depth r) x.c else depth r : ℕ)

lemma wait_bounds (r : ℕ) (x : St) :
    0 ≤ waitCredit r x ∧ waitCredit r x ≤ 2 * (depth r : ℝ) := by
  unfold waitCredit
  constructor
  · positivity
  · gcongr
    split
    · exact credit_le _ _
    · exact le_rfl

lemma wait_step {r : ℕ} (hr : 0 < r) (x : St) :
    layer r x + av (waitCredit r) x ≤
      (2 * (depth r : ℝ) + 1) * jump r x + waitCredit r x := by
  have hm := (wait_bounds r (left x)).2
  have hn := (wait_bounds r (right x)).2
  by_cases h : x.k = r
  · have hl : layer r x = 1 := by simp [layer,h,live,hr.ne']
    by_cases he : x.c % 2 = 0
    · have hc := credit_fall r hr x.c he
      have hs : (credit (depth r) (x.c/2) : ℝ) +
          credit (depth r) ((3*x.c+1-3^r)/2) + 1 ≤ 2 * credit (depth r) x.c := by
        exact_mod_cast hc
      rw [hl]
      simp only [av,waitCredit,left,right,h,he,ite_true,jump,ne_eq,not_true_eq_false,
        and_false,ite_false]
      linarith only [hs]
    · rw [hl,show jump r x = 1 by simp [jump,h,he],av]
      linarith only [hm,hn,(wait_bounds r x).1]
  · have w : waitCredit r x = 2 * (depth r : ℝ) := by simp [waitCredit,h]
    rw [av,w,show layer r x = 0 by simp [layer,h],show jump r x = 0 by simp [jump,h]]
    linarith only [hm,hn]

lemma cost_layer {r : ℕ} (hr : 0 < r) (n : ℕ) (x : St) :
    cost n (layer r) x ≤ 6 * ((depth r : ℝ) + 1) * budget n x := by
  have h := cost_drift n (layer r) (fun y => (2 * (depth r : ℝ) + 1) * jump r y)
    (waitCredit r) x (fun y => (wait_bounds r y).1) (wait_step hr)
  rw [cost_scale] at h
  have hm := mul_le_mul_of_nonneg_left (cost_jump hr n x)
    (by positivity : 0 ≤ 2 * (depth r : ℝ) + 1)
  have h1 := one_le_budget n x
  have hd := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (depth r))
  linarith only [h,hm,(wait_bounds r x).2,hd,h1]

end AnchorFusion
end
