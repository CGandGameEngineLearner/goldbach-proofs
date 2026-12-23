import Conjectures.TriangleLogSaving.Bn03.BoxStrip

/-! A repeated average loses one power of the frequency scale at each
horizontal boundary. The left boundary stays controlled throughout. -/

noncomputable section
namespace WindowBN.Box

open MeasureTheory Set VariationBI

variable {F : ℝ × ℝ → ℂ} {h σ R L M a n : ℝ}

private theorem run_left (hh : 0 < h)
    (hl : ∀ t : ℝ, |t| + h ≤ R → ‖avg h F (σ,t)‖ ≤ L)
    (k : ℕ) (t : ℝ) (ht : |t| + (↑(k+1) : ℝ)*h ≤ R) :
    ‖run h F (k+1) (σ,t)‖ ≤ L := by
  induction k generalizing t with
  | zero => exact hl t (by simpa using ht)
  | succ k ih =>
    rw [run]
    apply avg_bound hh
    intro v hv
    apply ih
    push_cast at ht ⊢
    linarith only [ht, hv, abs_add_le t v]

private theorem at_step (hh : 0 < h) (hs : 0 < σ)
    (hr : rect F σ R h) (hM : 0 ≤ M)
    (hb : ∀ x t : ℝ, σ ≤ x → x ≤ 4 → |t| ≤ R → ‖F (x,t)‖ ≤ M)
    (x t : ℝ) (hx : σ ≤ x) (hx' : x ≤ 4) (ht : |t| + h ≤ R)
    (hl : ‖avg h F (σ,t)‖ ≤ L) :
    ‖avg h F (x,t)‖ ≤ L + 4/h * M := by
  obtain ⟨hu,hv⟩ := endpoints hh.le ht
  have hu' : ‖across F σ x (t-h)‖ ≤ M*4 :=
    across_bound hs hx hx' hM (fun r hr hr' => hb r _ hr hr' hu)
  have hv' : ‖across F σ x (t+h)‖ ≤ M*4 :=
    across_bound hs hx hx' hM (fun r hr hr' => hb r _ hr hr' hv)
  rw [hr x t hx hx' ht]
  refine (norm_add_le _ _).trans (add_le_add hl ?_)
  rw [norm_mul, norm_div, norm_den hh, Complex.norm_I]
  calc
    _ ≤ 1/(2*h) * (M*4 + M*4) := mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add hu' hv')) (by positivity)
    _ = _ := by ring

def fac (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => 1/(2*a) + 4/a * fac a k

theorem fac_pos (ha : 0 < a) (k : ℕ) : 0 < fac a k := by
  induction k with
  | zero => exact zero_lt_one
  | succ k ih => rw [fac]; positivity

private theorem fac_step (ha : 0 < a) (hn : 1 ≤ n) (hl : 0 ≤ L) (hm : 0 ≤ M) (k : ℕ) :
    L/(2*a) + 4/(a*n)*(fac a k*(L + M*n^4/n^k)) ≤
      fac a (k+1)*(L + M*n^4/n^(k+1)) := by
  have hp : 0 < n := by linarith
  have hk := fac_pos ha k
  conv_rhs => rw [fac, add_mul]
  refine add_le_add ?_ ?_
  · rw [one_div, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have he : 4/(a*n)*(fac a k*(L + M*n^4/n^k)) =
        (4/a * fac a k)*(L/n + M*n^4/n^(k+1)) := by
      rw [pow_succ]
      field_simp
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (div_le_self hl hn) le_rfl) (by positivity)

theorem run_bound (ha : 0 < a) (hn : 1 ≤ n) (hs : 0 < σ)
    (hm : 0 ≤ M) (hl : 0 ≤ L)
    (hc : Continuous F) (hr : rect F σ R (a*n))
    (hzero : ∀ x t : ℝ, σ ≤ x → x ≤ 4 → |t| ≤ R → ‖F (x,t)‖ ≤ M*n^4)
    (hleft : ∀ t : ℝ, |t| + a*n ≤ R → ‖avg (a*n) F (σ,t)‖ ≤ L/(2*a))
    (k : ℕ) (x t : ℝ) (hx : σ ≤ x) (hx' : x ≤ 4) (ht : |t| + k*(a*n) ≤ R) :
    ‖run (a*n) F k (x,t)‖ ≤ fac a k*(L + M*n^4/n^k) := by
  have hh : 0 < a*n := mul_pos ha (by linarith)
  induction k generalizing x t with
  | zero =>
    simp only [run, fac, one_mul, pow_zero, div_one]
    exact (hzero x t hx hx' (by simpa using ht)).trans (le_add_of_nonneg_left hl)
  | succ k ih =>
    have hb := run_left hh hleft k t ht
    have hr' := rect_run hc hh.le hr k
    have hs' : |t| + a*n ≤ R - k*(a*n) := by push_cast at ht; linarith only [ht]
    have hy : 0 ≤ fac a k * (L + M*n^4/n^k) := by
      have := fac_pos ha k
      have : 0 < n := by linarith
      positivity
    refine (at_step hh hs hr' hy ?_ x t hx hx' hs' hb).trans (fac_step ha hn hl hm k)
    exact fun y u hy hy' hu => ih y u hy hy' (by linarith only [hu])

def cost (a : ℝ) : ℝ := ∑ k ∈ Finset.range 13, fac a k

theorem cost_pos (ha : 0 < a) : 0 < cost a :=
  Finset.sum_pos (fun k _ => fac_pos ha k) (by simp)

theorem cost_bound (ha : 0 < a) (hn : 1 ≤ n) (hl : 0 ≤ L) (hm : 0 ≤ M)
    (k : ℕ) (hk : 10 ≤ k) (hk' : k ≤ 12) :
    fac a k*(L + M*n^4/n^k) ≤ cost a * (L + M/n) := by
  have hp : 0 < n := by linarith
  have hle : fac a k ≤ cost a :=
    Finset.single_le_sum (fun i _ => (fac_pos ha i).le)
      (show k ∈ Finset.range 13 from Finset.mem_range.mpr (by omega))
  have hineq : M*n^4/n^k ≤ M/n := by
    rw [div_le_div_iff₀ (by positivity : 0 < n^k) hp, mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (by omega)) hm
  exact mul_le_mul hle (add_le_add le_rfl hineq) (by positivity) (cost_pos ha).le

end WindowBN.Box
end
