import Conjectures.TriangleLogSaving.Dc09.Frame

-- Uses our DC06 site and DC05 geometry.
noncomputable section
namespace Dike
open Finset Real Filter Wdg Lanes
open scoped Classical Topology
variable {K Z N D : ℕ} {X V d δ u : ℝ}

private theorem expSmall {h : ℝ} (ha : 0 ≤ h) (hb : h ≤ 1/100000) : exp h ≤ 1+1/100 := by
  have he := Real.abs_exp_sub_one_sub_id_le (x := h) (by rw [abs_of_nonneg ha]; linarith)
  nlinarith [(abs_le.mp he).2]

private theorem dyH (g : Region K Z N D X V d δ u) : (2:ℝ)^K * V = 2*d := by
  have hk := g.k
  rw [g.dy, show K = (K-1)+1 from by omega] -- simplify the exponent
  rw [Nat.add_sub_cancel, pow_succ]
  ring

theorem scaleH (g : Region K Z N D X V d δ u) {i : ℕ} (hi : i ≤ 2*K+1) {s : ℝ}
    (hl : -u ≤ s) (hr : s ≤ H+u) : V/3 ≤ atH V d i s ∧ atH V d i s ≤ 3*d := by
  have hv := g.vp
  have hd : 0 < d := by linarith [g.gap]
  have hx := expSmall g.up.le g.us
  have hs : exp s ≤ 3 := by
    apply (exp_le_exp.mpr hr).trans
    rw [H, exp_add, exp_log (by norm_num)]
    linarith
  have ht : 2/3 ≤ exp s := by
    apply le_trans _ (exp_le_exp.mpr hl)
    rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)]
    norm_num
    linarith
  have h1 : (1:ℝ) ≤ 2^(i/2) := one_le_pow₀ (by norm_num)
  have h2 : (2:ℝ)^(i/2)*V ≤ 2*d := by
    rw [← dyH g]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hv.le
  unfold atH
  split
  · have h3 : V/2 ≤ d / 2^(i/2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    constructor
    · nlinarith [mul_le_mul h3 ht (by norm_num) (by positivity)]
    · exact (mul_le_mul (div_le_self hd.le h1) hs (exp_pos _).le hd.le).trans (by linarith)
  · rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), div_le_iff₀ (exp_pos _)]
    constructor <;> nlinarith

theorem upperH (g : Region K Z N D X V d δ u) : 3*d ≤ (Z:ℝ) := by
  have hn : 8*(N:ℝ) ≤ 9*Z := by exact_mod_cast g.zn
  have hh : 10*(D:ℝ) < N := by exact_mod_cast g.lowD
  linarith [g.low, g.gap, g.vp]

theorem rectOK (g : Region K Z N D X V d δ u) {i : ℕ} (hi : i ≤ 2*K+1) {s h : ℝ}
    (hl : -u ≤ s) (hr : s+h ≤ H+u) (ha : 1 ≤ h*(log Z)^3) (hh : h ≤ u) :
    ok Z (spanH h) (lo V d i s h) := by
  have hv := g.vp
  have hlz : 0 < log Z := by linarith [g.large]
  have hh0 : 0 ≤ h := by
    by_contra! he
    linarith [mul_neg_of_neg_of_pos he (pow_pos hlz 3)]
  have hU : 300 ≤ V := by
    have hL : (100:ℝ)^8 ≤ (log Z)^8 := pow_le_pow_left₀ (by norm_num) g.large _
    linarith [g.room]
  have hlow : V/3 ≤ lo V d i s h := by
    apply (scaleH g hi _ _).1 <;> split <;> linarith
  have hZ : (Z:ℝ) ≤ V^3 := by
    refine le_trans (by exact_mod_cast g.nz : (Z:ℝ) ≤ N) ?_
    rw [← g.cube]
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_of_le_one_right hv.le (exp_le_one_iff.mpr (neg_nonpos.mpr g.pos))
  refine ⟨ha.trans (mul_le_mul_of_nonneg_right (by unfold spanH; linarith [add_one_le_exp h])
    (by positivity)), by unfold spanH; linarith [expSmall hh0 (hh.trans g.us)], by linarith, ?_, ?_⟩
  · refine hZ.trans (le_trans ?_ (pow_le_pow_left₀ (by positivity) hlow 4))
    linarith [mul_le_mul_of_nonneg_right hU (pow_nonneg hv.le 3), pow_pos hv 3]
  · rw [spanH, add_sub_cancel]
    have he : exp h * lo V d i s h = atH V d i (if i % 2 = 0 then s+h else s) := by
      unfold lo atH
      split
      · rw [exp_add]
        ring
      · rw [neg_add, exp_add, exp_neg h]
        field_simp
    rw [he]
    refine le_trans (scaleH g hi ?_ ?_).2 (upperH g) <;> split <;> linarith

private theorem evenSupport (g : Region K Z N D X V d δ u) {i p : ℕ}
    (hi : i ≤ 2*K+1) (hp : 0 < p) (he : i % 2 = 0)
    (ha : 1/((K:ℝ)^4) ≤ height V d i p) (hb : height V d i p ≤ H-1/((K:ℝ)^4))
    (hc : i = 2*K → H-δ < height V d i p) :
    N < p^3 ∧ (D < p ↔ i = 0) := by
  have hk := g.k
  have hv := g.vp
  have hd : 0 < d := by linarith [g.gap]
  have hk1 : 1 ≤ (K:ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  have ht : 0 < 1 / (K:ℝ)^4 := by positivity
  let y := height V d i p
  have hy : 0 < y := ht.trans_le ha
  have hl : 1 < exp y := one_lt_exp_iff.mpr hy
  have hu : exp y < 2 := by
    rw [← lt_log_iff_exp_lt (by norm_num)]
    exact lt_of_le_of_lt hb (sub_lt_self _ ht)
  have ep : (p:ℝ) = d / 2^(i/2) * exp y := by
    simpa only [atH, he, ↓reduceIte] using (heq g.toSite i hp).symm
  constructor
  · suffices V * exp (-δ) < (p:ℝ) by
      have hq := pow_lt_pow_left₀ this (by positivity) (show 3 ≠ 0 by decide)
      rw [g.cube] at hq
      exact_mod_cast hq
    rw [ep]
    by_cases h : i = 2*K
    · have hh := exp_lt_exp.mpr (hc h)
      rw [H, sub_eq_add_neg, exp_add, exp_log (by norm_num)] at hh
      rw [show i/2 = K by omega, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
      nlinarith [congrArg (fun t : ℝ => t * exp (-δ)) (dyH g)]
    · have h1 : V ≤ d/2^(i/2) := by
        rw [le_div_iff₀ (by positivity), g.dy, mul_comm V]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hv.le
      exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h1
        ((exp_le_one_iff.mpr (neg_nonpos.mpr g.pos)).trans_lt hl) (exp_pos _).le
        (by positivity)
  · rw [← Nat.cast_lt (α := ℝ), ep]
    constructor
    · intro h
      by_contra hn
      have h2 : (2:ℝ) ≤ 2^(i/2) := by
        simpa using (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ i/2 by omega))
      have h3 : d/2^(i/2) ≤ d/2 := div_le_div_of_nonneg_left hd.le (by norm_num) h2
      nlinarith [g.low, mul_le_mul h3 hu.le (exp_pos y).le (by positivity)]
    · rintro rfl
      norm_num
      have hr : (K:ℝ)^4 < d := by
        have h4 := pow_le_pow_left₀ (by positivity) g.l 4
        have h8 := pow_le_pow_right₀ (hk1.trans g.l) (show 4 ≤ 8 by decide)
        linarith [g.room, g.gap]
      have ht' : 1 < d * (1 / (K:ℝ)^4) := by
        rw [← mul_div_assoc, mul_one, lt_div_iff₀ (by positivity)]
        simpa using hr
      have he' : 1/(K:ℝ)^4 + 1 ≤ exp (height V d 0 p) :=
        le_trans (add_le_add_left ha 1) (add_one_le_exp _)
      linarith [g.high, mul_le_mul_of_nonneg_left he' hd.le]

theorem supportH (g : Region K Z N D X V d δ u) {i p : ℕ} (hi : i ≤ 2*K+1) (hp : 0 < p)
    (ha : 1/((K:ℝ)^4) ≤ height V d i p) (hb : height V d i p ≤ H-1/((K:ℝ)^4))
    (hc : i = 1 → height V d i p < δ)
    (hd : i = 2*K → H-δ < height V d i p) :
    N < p^3 ∧ (D < p ↔ i = 0 ∨ i = 2*K+1) := by
  by_cases he : i % 2 = 0
  · obtain ⟨a, b⟩ := evenSupport g hi hp he ha hb hd
    exact ⟨a, b.trans (by omega)⟩
  · have hh := echoH g.toSite hi hp
    obtain ⟨a, b⟩ := evenSupport g (i := 2*K+1-i) (by omega) hp (by omega)
      (by linarith) (by linarith) (fun h => by linarith [hc (by omega)])
    exact ⟨a, b.trans (by omega)⟩

end Dike
