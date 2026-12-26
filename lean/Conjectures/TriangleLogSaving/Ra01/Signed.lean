import Conjectures.TriangleLogSaving.Ra01.LogCompare

/-!
A signed substitute for a doubly stochastic scaling. The only
order assumption on the auxiliary matrix is contraction on ℓ².
The scalar comparison is by completing two squares.
-/
namespace RAOne.LB
noncomputable section
open Finset Real

variable {ι : Type} [Fintype ι]

def push (A : ι → ι → ℝ) (x : ι → ℝ) (j : ι) := ∑ i, A i j * x i

structure Witness (Q W : ι → ι → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ Q i j
  col : ∀ j, ∑ i, Q i j = 1
  sup : ∀ i j, Q i j = 0 → W i j = 0
  row : ∀ i, ∑ j, W i j = 1
  norm : ∀ u, ∑ j, push W u j ^ 2 ≤ ∑ i, u i ^ 2

def charge (Q W : ι → ι → ℝ) (i : ι) := ∑ j, W i j ^ 2 / Q i j

variable {Q W : ι → ι → ℝ}

lemma Witness.charge_pos (h : Witness Q W) (i : ι) : 0 < charge Q W i := by
  obtain ⟨j,hj⟩ : ∃ j, W i j ≠ 0 := by
    by_contra! hs
    simpa [hs] using h.row i
  have hq : 0 < Q i j := (h.nn i j).lt_of_ne (fun he => hj (h.sup _ _ he.symm))
  exact sum_pos' (fun j _ => div_nonneg (sq_nonneg _) (h.nn i j))
    ⟨j, mem_univ _, div_pos (sq_pos_of_ne_zero hj) hq⟩

lemma Witness.push_pos (h : Witness Q W) {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    (j : ι) : 0 < push Q x j := by
  obtain ⟨i,hi⟩ : ∃ i, Q i j ≠ 0 := by
    by_contra! hs
    simpa [hs] using h.col j
  exact sum_pos' (fun i _ => mul_nonneg (h.nn i j) (hx i).le)
    ⟨i, mem_univ _, mul_pos ((h.nn i j).lt_of_ne hi.symm) (hx i)⟩

lemma tangent_quad {a w x : ℝ} (ha : 0 ≤ a) (hw : a = 0 → w = 0)
    (hx : 0 < x) (u v : ℝ) :
    2 * (w*u) * v ≤ a*x*v^2 + (w^2/a)*(u^2/x) := by
  rcases ha.eq_or_lt with he|hp
  · rw [hw he.symm, ← he]; simp
  field_simp
  nlinarith only [sq_nonneg (a*x*v - w*u)]

lemma aux_sat {z : ℝ} (hz : 0 < z) (y e : ℝ)
    (h : ∀ v, 2*y*v ≤ z*v^2 + e) : 2*y - y^2 - e ≤ sat z := by
  have hp : 0 < 1+z := by positivity
  have hid : (1-1/(1+z))^2 + z*(1/(1+z))^2 = sat z := by
    unfold sat
    field_simp
    ring
  rw [← hid]
  nlinarith only [h (1/(1+z)), sq_nonneg (y-(1-1/(1+z)))]

lemma Witness.quad (h : Witness Q W) {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    (u : ι → ℝ) (j : ι) :
    2 * push W u j - push W u j ^ 2 -
      ∑ i, W i j ^ 2 / Q i j * (u i ^ 2 / x i) ≤ sat (push Q x j) := by
  apply aux_sat (h.push_pos hx j)
  intro v
  unfold push
  rw [mul_sum, sum_mul, sum_mul, ← sum_add_distrib]
  exact sum_le_sum fun i _ => tangent_quad (h.nn i j) (h.sup i j) (hx i) _ _

lemma Witness.aggregate (h : Witness Q W) {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    (u : ι → ℝ) :
    ∑ i, (2*u i - u i ^ 2 - charge Q W i * (u i ^ 2 / x i)) ≤
      ∑ j, sat (push Q x j) := by
  refine le_trans ?_ (sum_le_sum (s := univ) fun j _ => h.quad hx u j)
  have hsum : ∑ j, push W u j = ∑ i, u i := by
    unfold push
    rw [sum_comm]
    simp_rw [← sum_mul, h.row, one_mul]
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib,
    ← mul_sum, ← mul_sum, hsum, sum_comm (f := fun j i => W i j ^ 2 / Q i j * (u i ^ 2 / x i))]
  simp_rw [← sum_mul, charge]
  exact sub_le_sub_left_right (h.norm u)
where
  sub_le_sub_left_right {a b c d : ℝ} (h : a ≤ b) : c-b-d ≤ c-a-d := by linarith

lemma sat_opt {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    sat (x/b) = 2 * sat (x/b) - sat (x/b)^2 - b * (sat (x/b)^2 / x) := by
  unfold sat
  field_simp
  ring

theorem Witness.compare (h : Witness Q W) {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    ∑ i, log (x i / charge Q W i) ≤ ∑ j, log (push Q x j) := by
  apply log_compare _ _ (fun i => div_pos (hx i) (h.charge_pos i)) (h.push_pos hx)
  intro c hc
  let v := fun i => c * x i
  have hv : ∀ i, 0 < v i := fun i => mul_pos hc (hx i)
  have HE (j : ι) : c * push Q x j = push Q v j := by
    unfold push
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  simp_rw [HE, ← mul_div_assoc]
  refine le_trans ?_ (h.aggregate hv (fun i => sat (v i / charge Q W i)))
  exact sum_le_sum fun i _ => (sat_opt (h.charge_pos i) (hv i)).le

lemma Witness.log_charge_le (h : Witness Q W) :
    ∑ i, log (charge Q W i) ≤ ∑ i, ∑ j, (W i j - Q i j)^2 / Q i j := by
  have hi (i j : ι) :
      W i j ^ 2 / Q i j - 2 * W i j + Q i j = (W i j - Q i j)^2 / Q i j := by
    by_cases hz : Q i j = 0
    · simp [hz, h.sup _ _ hz]
    field_simp
    ring
  have ht : ∑ i, ∑ j, Q i j = ∑ _ : ι, (1 : ℝ) := by
    rw [sum_comm]
    simp_rw [h.col]
  refine (sum_le_sum (s := univ) fun i _ => log_le_sub_one_of_pos (h.charge_pos i)).trans_eq ?_
  simp_rw [← hi, sum_add_distrib, sum_sub_distrib, ← mul_sum, h.row, charge]
  rw [ht]
  ring

theorem Witness.cost (h : Witness Q W) {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    ∑ i, log (x i) - (∑ i, ∑ j, (W i j - Q i j)^2 / Q i j) ≤
      ∑ j, log (push Q x j) := by
  have hc := h.compare hx
  simp_rw [fun i => log_div (hx i).ne' (h.charge_pos i).ne', sum_sub_distrib] at hc
  exact (sub_le_sub_left h.log_charge_le _).trans hc

end
end RAOne.LB
