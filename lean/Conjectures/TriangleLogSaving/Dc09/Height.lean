import Conjectures.TriangleLogSaving.Dc06.Arc

-- Uses our verified DC06 bands and site parameters.
noncomputable section
namespace Dike
open Finset Real Filter Lanes Wdg
open scoped Classical Topology

abbrev H : ℝ := log 2
def height (V d : ℝ) (i p : ℕ) := if i % 2 = 0 then log (2^(i/2)*(p:ℝ)/d) else log (2^(i/2)*V/p)
def atH (V d : ℝ) (i : ℕ) (s : ℝ) := if i % 2 = 0 then (d/2^(i/2))*exp s else 2^(i/2)*V*exp (-s)
def lo (V d : ℝ) (i : ℕ) (s h : ℝ) := atH V d i (if i % 2 = 0 then s else s+h)
def spanH (h : ℝ) := exp h - 1

variable {K Z N D : ℕ} {X V d δ : ℝ}

theorem heq (g : Site K Z N D X V d δ) (i : ℕ) {p : ℕ} (hp : 0 < p) :
    atH V d i (height V d i p) = p := by
  have hv := g.vp
  have hd : 0 < d := by linarith [g.gap]
  unfold atH height
  split
  · rw [exp_log (by positivity)]
    field_simp
  · rw [exp_neg, exp_log (by positivity)]
    field_simp

private theorem linH (g : Site K Z N D X V d δ) (i : ℕ) {p : ℕ} (hp : 0 < p) :
    height V d i p = if i % 2 = 0 then ((i/2:ℕ):ℝ)*H + log p - log d
      else ((i/2:ℕ):ℝ)*H + log V - log p := by
  have hv := g.vp
  have hd : 0 < d := by linarith [g.gap]
  unfold height
  split <;> rw [log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow]

theorem echoH (g : Site K Z N D X V d δ) {i p : ℕ} (hi : i ≤ 2*K+1) (hp : 0 < p) :
    height V d (2*K+1-i) p = H-height V d i p := by
  have hk := g.k
  have hd : log d = ((K-1:ℕ):ℝ)*H + log V := by
    rw [g.dy, log_mul (by positivity) g.vp.ne', log_pow]
  have hh : (((2*K+1-i)/2:ℕ):ℝ) + ((i/2:ℕ):ℝ) = ((K-1:ℕ):ℝ) + 1 := by
    exact_mod_cast (show (2*K+1-i)/2 + i/2 = K-1+1 by omega)
  rw [linH g _ hp, linH g _ hp, hd]
  split_ifs <;> first | omega | linarith [congrArg (fun x : ℝ => x * H) hh]

private theorem evenH (g : Site K Z N D X V d δ) {i j p : ℕ} (hp : 0 < p)
    (hi : i % 2 = 0) (hj : j % 2 = 0)
    (ha : 0 < height V d i p) (hb : height V d j p < H) : j ≤ i := by
  rw [linH g _ hp, ite_eq_left hi] at ha
  rw [linH g _ hp, ite_eq_left hj] at hb
  by_contra! hn
  have h : ((i/2:ℕ):ℝ) + 1 ≤ ((j/2:ℕ):ℝ) := by
    exact_mod_cast (show i/2+1 ≤ j/2 by omega)
  have hH : 0 < H := log_pos (by norm_num)
  linarith [mul_le_mul_of_nonneg_right h hH.le]

theorem sameH (g : Site K Z N D X V d δ) {i j p : ℕ} (hi : i ≤ 2*K+1) (hj : j ≤ 2*K+1) (hp : 0 < p)
    (ha : 0 < height V d i p ∧ height V d i p < H)
    (hb : 0 < height V d j p ∧ height V d j p < H) : i=j ∨ i+j=2*K+1 := by
  let f := fun i : ℕ => if i % 2 = 0 then i else 2*K+1-i
  have aux (k : ℕ) (hk : k ≤ 2*K+1)
      (a : 0 < height V d k p ∧ height V d k p < H) :
      f k % 2 = 0 ∧ 0 < height V d (f k) p ∧ height V d (f k) p < H := by
    unfold f
    split
    · exact ⟨by omega, a⟩
    · rw [echoH g hk hp]
      exact ⟨by omega, by linarith, by linarith⟩
  obtain ⟨ei, ai, bi⟩ := aux i hi ha
  obtain ⟨ej, aj, bj⟩ := aux j hj hb
  have he := le_antisymm (evenH g hp ej ei aj bi) (evenH g hp ei ej ai bj)
  unfold f at he
  split_ifs at he <;> omega

private theorem logLo (g : Site K Z N D X V d δ) (i : ℕ) (s h : ℝ) {p : ℕ} (hp : 0 < p) :
    0 < lo V d i s h ∧
    log p - log (lo V d i s h) =
      if i % 2 = 0 then height V d i p - s else s+h-height V d i p := by
  have hv := g.vp
  have hd : 0 < d := by linarith [g.gap]
  rw [linH g i hp]
  unfold lo atH
  split
  · refine ⟨by positivity, ?_⟩
    rw [log_mul (by positivity) (by positivity), log_exp,
      log_div (by positivity) (by positivity), log_pow]
    unfold H
    ring
  · refine ⟨by positivity, ?_⟩
    rw [log_mul (by positivity) (by positivity), log_exp,
      log_mul (by positivity) (by positivity), log_pow]
    unfold H
    ring

theorem bnd (g : Site K Z N D X V d δ) (i : ℕ) (s h : ℝ) {p : ℕ}
    (hp : p ∈ band Z (spanH h) (lo V d i s h)) :
    p.Prime ∧ s ≤ height V d i p ∧ height V d i p ≤ s+h := by
  obtain ⟨_, hpr, ha, hb⟩ := mem_filter.mp hp
  obtain ⟨hl, he⟩ := logLo g i s h hpr.pos
  rw [spanH, add_sub_cancel, ← log_lt_log_iff (by exact_mod_cast hpr.pos) (by positivity),
    log_mul (by positivity) hl.ne', log_exp] at hb
  have hw := Real.log_le_log hl ha
  refine ⟨hpr, ?_⟩
  split at he <;> constructor <;> linarith

theorem memberH (g : Site K Z N D X V d δ) (i : ℕ) (s h : ℝ) {p : ℕ}
    (hp : p.Prime) (hz : p ≤ Z) (ha : s < height V d i p) (hb : height V d i p < s+h) :
    p ∈ band Z (spanH h) (lo V d i s h) := by
  obtain ⟨hl, he⟩ := logLo g i s h hp.pos
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hz⟩, hp, ?_⟩
  have hpos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [spanH, add_sub_cancel, ← log_le_log_iff hl hpos,
    ← log_lt_log_iff hpos (by positivity), log_mul (by positivity) hl.ne', log_exp]
  split at he <;> constructor <;> linarith

end Dike
