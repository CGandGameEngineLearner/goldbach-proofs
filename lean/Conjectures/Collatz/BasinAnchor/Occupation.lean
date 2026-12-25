import Conjectures.Collatz.BasinAnchor.Layers

open Finset
noncomputable section
namespace AnchorFusion

lemma cost_sum (n m : ℕ) (f : ℕ → St → ℝ) (x : St) :
    cost n (fun y => ∑ i ∈ range m, f i y) x = ∑ i ∈ range m, cost n (f i) x := by
  induction m with
  | zero =>
    simp only [range_zero,sum_empty]
    simp [cost,ev_const]
  | succ m ih =>
    simp only [sum_range_succ]
    rw [cost_plus, ih]

lemma cost_layer_zero (n : ℕ) (x : St) : cost n (layer 0) x ≤ budget n x := by
  unfold budget
  linarith only [height_nn x]

lemma low_cost (n r : ℕ) (x : St) :
    cost n (fun y => ∑ i ∈ range (r+1), layer i y) x ≤
      31 * ((r:ℝ)+1) * budget n x := by
  have b : 0 ≤ budget n x := le_trans zero_le_one (one_le_budget _ _)
  rw [cost_sum n _ layer, sum_range_succ']
  have ds : (∑ i ∈ range r, ((depth (i+1):ℝ) + 1)) ≤ 5 * (r:ℝ) := by
    exact_mod_cast depth_sum r
  have h : (∑ i ∈ range r, cost n (layer (i+1)) x) ≤ 6 * (5*r) * budget n x := by
    calc
      _ ≤ ∑ i ∈ range r, 6 * ((depth (i+1):ℝ) + 1) * budget n x :=
        sum_le_sum fun i _ => cost_layer (r := i+1) (by omega) n x
      _ ≤ _ := by
        rw [← sum_mul,← mul_sum]
        gcongr
  linarith only [h,cost_layer_zero n x,b,mul_nonneg (Nat.cast_nonneg r) b]

lemma split_cost (n r : ℕ) (x : St) :
    ((r:ℝ)+1) * ((n:ℝ) * tail n x) ≤
      ((r:ℝ)+1) * (31 * ((r:ℝ)+1) * budget n x) + n * budget n x := by
  have h (y : St) : ((r:ℝ)+1) * live y ≤
      ((r:ℝ)+1) * (∑ i ∈ range (r+1), layer i y) + height y := by
    by_cases h : y.k ≤ r
    · have e : (∑ i ∈ range (r+1), layer i y) = live y := by
        simp [layer,show y.k < r+1 by omega]
      rw [e]
      exact le_add_of_nonneg_right (height_nn _)
    · have e : (r:ℝ)+1 ≤ height y := by unfold height; exact_mod_cast (by omega : r+1 ≤ y.k)
      have a := mul_le_mul_of_nonneg_left (live_bounds y).2 (by positivity : 0 ≤ (r:ℝ)+1)
      have b : 0 ≤ ∑ i ∈ range (r+1), layer i y := sum_nonneg fun i _ => layer_nn i y
      linarith only [e,a,mul_nonneg (by positivity : 0 ≤ (r:ℝ)+1) b]
  have h' := cost_mono h n x
  rw [cost_scale,cost_plus,cost_scale] at h'
  apply (mul_le_mul_of_nonneg_left (tail_cost n x) (by positivity : 0 ≤ (r:ℝ)+1)).trans
  exact h'.trans (add_le_add (mul_le_mul_of_nonneg_left (low_cost n r x) (by positivity))
    (cost_height_le n x))

/-- The linear-in-cutoff estimate uses the sum of the depths, not their maximum. -/
lemma tail_of_budget (n : ℕ) (x : St) : tail n x * Real.sqrt n ≤ 125 * budget n x := by
  have hb := one_le_budget n x
  by_cases hn : n = 0
  · subst n
    norm_num
    linarith
  let r := ⌊Real.sqrt n⌋₊
  have he := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have ho : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hs := Real.sqrt_nonneg (n:ℝ)
  have hr : (r:ℝ) ≤ Real.sqrt n := Nat.floor_le hs
  have hr' : Real.sqrt n ≤ (r:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hu : ((r:ℝ)+1)^2 ≤ 4 * n := by
    have h1 : 1 ≤ Real.sqrt n := by nlinarith only [he,ho,hs]
    nlinarith only [sq_le_sq₀ (by positivity : 0 ≤ (r:ℝ)+1)
      (by positivity : 0 ≤ 2 * Real.sqrt n) |>.mpr (by linarith only [hr,h1]),he]
  have hl := mul_le_mul_of_nonneg_right hr'
    (mul_nonneg (Nat.cast_nonneg n) (tail_bounds n x).1)
  have hh := mul_le_mul_of_nonneg_right hu (le_trans zero_le_one hb)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < n)
  linarith only [split_cost n r x,hh,hl]

def rho : ℝ := 99 / 100
def weight (x : St) : ℝ := rho^x.k * live x

lemma rho_pos : 0 < rho := by norm_num [rho]
lemma rho_le : rho ≤ 1 := by norm_num [rho]

lemma moment_sum (m : ℕ) :
    ∑ i ∈ range m, rho^i * ((i:ℝ)+1) ≤ 10000 := by
  suffices h : (∑ i ∈ range m, rho^i * ((i:ℝ)+1)) +
      rho^m * (100 * m + 10000) = 10000 by
    have h0 := rho_pos
    exact le_trans (le_add_of_nonneg_right (by positivity)) h.le
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,pow_succ,Nat.cast_succ]
    unfold rho at *
    linarith only [ih]

lemma ev_local {n : ℕ} {x : St} {f g : St → ℝ}
    (h : ∀ y : St, y.k ≤ x.k + n → f y = g y) : ev n f x = ev n g x := by
  induction n generalizing x with
  | zero => exact h x (by omega)
  | succ n ih =>
    have h' := move_level x
    rw [ev,ev,av,av,ih (x := left x) (fun y hy => h y (by omega)),
      ih (x := right x) (fun y hy => h y (by omega))]

lemma weight_cost (n : ℕ) (x : St) :
    cost n weight x ≤ 300001 * budget n x := by
  let m := x.k + n
  have h0 := rho_pos
  have hb : 0 ≤ budget n x := le_trans zero_le_one (one_le_budget n x)
  have split : cost n weight x =
      cost n (fun y => ∑ i ∈ range (m+1), rho^i * layer i y) x := by
    refine sum_congr rfl fun j hj => ev_local ?_
    intro y hy
    have h := mem_range.mp hj
    have hi : y.k < m+1 := by unfold m; omega
    simp [weight,layer,hi]
  rw [split, cost_sum n _ (fun i y => rho^i * layer i y)]
  simp only [cost_scale]
  rw [sum_range_succ',pow_zero,one_mul]
  have hp : (∑ i ∈ range m, rho^(i+1) * cost n (layer (i+1)) x) ≤
      10000 * (30 * budget n x) := by
    calc
      _ ≤ ∑ i ∈ range m, (rho^i * ((i:ℝ)+1)) * (30 * budget n x) := by
        refine sum_le_sum fun i _ => ?_
        have e : (depth (i+1) : ℝ) + 1 ≤ 5 * ((i:ℝ)+1) := by exact_mod_cast depth_single i
        calc
          _ ≤ rho^i * (6 * (5 * ((i:ℝ)+1)) * budget n x) := by
            apply mul_le_mul (pow_le_pow_of_le_one h0.le rho_le (by omega)) _
              (cost_nn (layer_nn _) _ _) (by positivity)
            exact (cost_layer (r := i+1) (by omega) n x).trans (by gcongr)
          _ = _ := by ring
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (moment_sum m) (by positivity)
  linarith only [hp,cost_layer_zero n x]

end AnchorFusion
end
