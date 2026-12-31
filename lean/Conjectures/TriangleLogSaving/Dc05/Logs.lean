import Conjectures.TriangleLogSaving.Dc05.Bounds

open Finset Real
namespace Wdg

private theorem logCmp {z t y r : ℝ} (hz : 0 < z) (hl : 100 ≤ log z)
    (ht : 0 < t) (h : z ≤ t^4) (hr : t ≤ r) (hy : 1 < y)
    (h1 : y ≤ 2*r) (h2 : r ≤ 2*y) :
    0 < log r ∧ log y ≤ 2*log r ∧ |log y - log r| * log z ≤ 4*log r := by
  have rp := ht.trans_le hr
  have yp : 0 < y := by linarith
  have ha := log_le_log hz (h.trans (pow_le_pow_left₀ ht.le hr 4))
  rw [log_pow] at ha
  norm_num at ha
  have hx := log_le_log yp h1
  have hb := log_le_log rp h2
  rw [log_mul (by norm_num) rp.ne'] at hx
  rw [log_mul (by norm_num) yp.ne'] at hb
  have hc : |log y - log r| ≤ 1 := abs_le.mpr
    ⟨by linarith [log_two_lt_d9], by linarith [log_two_lt_d9]⟩
  exact ⟨by linarith, by linarith [log_two_lt_d9],
    (mul_le_of_le_one_left (by linarith : 0 ≤ log z) hc).trans ha⟩

private theorem logTel {u v w p q r L : ℝ} (hl : 0 ≤ L)
    (hv : 0 < v) (hw : 0 < w)
    (hp : 0 < p ∧ u ≤ 2*p ∧ |u-p| * L ≤ 4*p)
    (hq : 0 < q ∧ v ≤ 2*q ∧ |v-q| * L ≤ 4*q)
    (hr : 0 < r ∧ w ≤ 2*r ∧ |w-r| * L ≤ 4*r) :
    0 ≤ p*(q*r) ∧ |u*v*w - p*(q*r)| * L ≤ 64 * (p*(q*r)) := by
  obtain ⟨pp, -, ep⟩ := hp
  obtain ⟨qp, vq, eq⟩ := hq
  obtain ⟨rp, wr, er⟩ := hr
  refine ⟨by positivity, ?_⟩
  rw [show u*v*w - p*(q*r) = (u-p)*(v*w) + p*((v-q)*w) + p*q*(w-r) by ring]
  apply le_trans (mul_le_mul_of_nonneg_right
    ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) hl)
  simp only [abs_mul, abs_of_pos pp, abs_of_pos qp, abs_of_pos hv, abs_of_pos hw]
  have h1 := mul_le_mul ep (mul_le_mul vq wr hw.le (by positivity)) (by positivity) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul eq wr hw.le (by positivity)) pp.le
  have h3 := mul_le_mul_of_nonneg_left er (mul_pos pp qp).le
  linarith only [h1, h2, h3, show 0 < p*q*r by positivity]

variable {Z N D : ℕ} {X V d δ : ℝ}
theorem logs (g : Geo Z N D X V d δ) {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ δ) (hc : 0 ≤ c) (hc' : c ≤ δ) :
    0 < rate X V d ∧ ∀ e ∈ stripe Z N D V d a b c,
    let w := log e.1 * (log e.2 * log (N-e.1*e.2 : ℕ))
    0 ≤ w ∧ |rate X V d - w| * log Z ≤ 64 * w := by
  have hv := g.wide
  have hd := g.gap
  have hx : V ≤ X := by rw [← g.prod]; nlinarith
  have hz : (0:ℝ) < Z := by linarith [(cap g).1]
  have vl := log_pos (by linarith : 1 < V)
  have dl := log_pos (by linarith : 1 < d)
  have xl := log_pos (by linarith : 1 < X)
  refine ⟨mul_pos (mul_pos vl dl) xl, ?_⟩
  rintro ⟨p,q⟩ h
  obtain ⟨lp, -, up, lq, -, -, uq⟩ := framed g ha hab hb hc hc'
  obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp h).1
  obtain ⟨-,pl,pu⟩ := (mem_filter.mp hp).2
  obtain ⟨-,ql,qu⟩ := (mem_filter.mp hq).2
  have ep : (p:ℝ) ≤ V := pu.le.trans up
  have eq : d ≤ q := lq.trans ql
  have lo : X/2 ≤ (p:ℝ)*q := by
    rw [← g.prod, ← div_mul_eq_mul_div]
    exact mul_le_mul (by linarith) eq (by linarith) (by positivity)
  have hi : (p:ℝ)*q ≤ 8/7*X := by
    rw [← g.prod, ← mul_assoc, mul_comm (8/7:ℝ), mul_assoc]
    exact mul_le_mul ep (qu.le.trans uq) (by positivity) (by linarith)
  have le : p*q ≤ N := by
    exact_mod_cast (show (p:ℝ)*q ≤ N by linarith [g.half])
  have sub : (↑(N-p*q : ℕ) : ℝ) = 2*X - p*q := by
    rw [Nat.cast_sub le, Nat.cast_mul, g.half]
  have cmp {y r : ℝ} := logCmp (y := y) (r := r) hz g.large (by linarith : 0 < V/2) g.big
  dsimp only [rate] at *
  apply logTel (by linarith [g.large] : 0 ≤ log Z) dl xl
  · apply cmp <;> linarith
  · apply cmp <;> linarith
  · apply cmp <;> linarith

end Wdg
