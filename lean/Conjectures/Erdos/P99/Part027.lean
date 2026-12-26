import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part015
import Conjectures.Erdos.P99.Part023
import Conjectures.Erdos.P99.Part026

/-!
Port of HAClinton/erdos99-lean (v1.2.0, commit 9b6fb00edb36e2997ea757fab97ef02ad00e53ec)
Copyright 2026 Hunter Clinton. Licensed under the Apache License, Version 2.0.
Includes files from factory-ahmet-demirbas/erdos99-reduction (commit 6ac62e9, Apache-2.0),
which adapts Naveen18888/Erdos-99-Partial (commit d2bab08, Apache-2.0) and a lemma by
sanchan in lefttosolve2/open-math-agents (Apache-2.0).
Statement matches google-deepmind/formal-conjectures ErdosProblems/99 (commit 9097e2f,
Apache-2.0) and the frozen Goldbach task L-erdos-p99.
Adaptations: bundled and split for file-size and file-count limits, comments stripped,
inline FC99 defs, scoped limit options, instance fields exposed directly, root-prefixed
declarations placed at root scope, add-prefixed continuation lines joined, module-local
helper names disambiguated. Mathematical content unchanged.
-/

section -- Reduction.Core03#s2
section PolygonCycle
open scoped BigOperators Real
open EstablishedExternalResults Set Complex Filter Topology
noncomputable section
open Classical
namespace Erdos99
namespace PolyCycle
def tcr (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re
def tdot (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im
lemma wc_im_eq (a b z : ℂ) : (wc a b z).im = tcr (b - a) (z - a) / normSq (b - a) := by
  simp only [wc, div_im, tcr, sub_re, sub_im]; ring
lemma tdot_sq_add_tcr_sq (Y V : ℂ) : tdot Y V ^ 2 + tcr Y V ^ 2 = normSq Y * normSq V := by
  simp only [tdot, tcr, normSq_apply]; ring
def pang (y1 y2 : ℝ) : ℝ := -y1 / (|y1| + y2)
lemma pang_lt {y1 y2 z1 z2 : ℝ} (hy2 : 0 ≤ y2) (hz2 : 0 ≤ z2) (hy : y1 ≠ 0 ∨ y2 ≠ 0)
    (hz : z1 ≠ 0 ∨ z2 ≠ 0) (h : y2 * z1 < y1 * z2) : pang y1 y2 < pang z1 z2 := by
  have hpy : 0 < |y1| + y2 := by
    rcases hy with h | h
    · have := abs_pos.2 h; linarith
    · have : 0 < y2 := lt_of_le_of_ne hy2 (Ne.symm h); positivity
  have hpz : 0 < |z1| + z2 := by
    rcases hz with h | h
    · have := abs_pos.2 h; linarith
    · have : 0 < z2 := lt_of_le_of_ne hz2 (Ne.symm h); positivity
  unfold pang
  rw [div_lt_div_iff₀ hpy hpz]
  rcases le_or_gt 0 y1 with h1 | h1 <;> rcases le_or_gt 0 z1 with h2 | h2
  · rw [abs_of_nonneg h1, abs_of_nonneg h2]; nlinarith
  · rw [abs_of_nonneg h1] at hpy ⊢
    rw [abs_of_neg h2]
    nlinarith [mul_pos (neg_pos.2 h2) hpy, mul_nonneg h1 hz2]
  · nlinarith [mul_nonneg (neg_nonneg.2 h1.le) hz2, mul_nonneg hy2 h2]
  · rw [abs_of_neg h1, abs_of_neg h2]; nlinarith
lemma no_cycle_halfplane {V : ℂ} (hV : V ≠ 0) {A : ℕ → ℂ} {m : ℕ} (hm : 0 < m)
    (hper : A m = A 0) (hturn : ∀ i < m, 0 < tcr (A i) (A (i + 1)))
    (hT : ∀ i ≤ m, A i ≠ 0 ∧ tcr (A i) V ≤ 0) : False := by
  set f : ℕ → ℝ := fun i => pang (tdot (A i) V) (-tcr (A i) V) with hf
  have hnz : ∀ i ≤ m, tdot (A i) V ≠ 0 ∨ -tcr (A i) V ≠ 0 := by
    intro i hi
    by_contra hcon
    push_neg at hcon
    have h := tdot_sq_add_tcr_sq (A i) V
    rw [hcon.1, neg_eq_zero.1 hcon.2] at h
    have hV' : normSq V ≠ 0 := by rwa [Ne, normSq_eq_zero]
    have : normSq (A i) = 0 := by
      have : normSq (A i) * normSq V = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hV'
    exact (hT i hi).1 (normSq_eq_zero.1 this)
  have hstep : ∀ i < m, f i < f (i + 1) := by
    intro i hi
    refine pang_lt (neg_nonneg.2 (hT i hi.le).2) (neg_nonneg.2 (hT (i + 1) hi).2) (hnz i hi.le)
      (hnz (i + 1) hi) ?_
    have hV' : 0 < normSq V := normSq_pos.2 hV
    have e : tdot (A i) V * -tcr (A (i + 1)) V - -tcr (A i) V * tdot (A (i + 1)) V =
        tcr (A i) (A (i + 1)) * normSq V := by
      simp only [tdot, tcr, normSq_apply]; ring
    nlinarith [hturn i hi]
  have hmono : ∀ j, 0 < j → j ≤ m → f 0 < f j := by
    intro j hj hjm
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact hstep 0 hm
      · exact (ih hj0 (by omega)).trans (hstep j (by omega))
  have := hmono m hm le_rfl
  rw [hf] at this
  simp only [hper] at this
  exact lt_irrefl _ this
lemma tdot_pos_of_collinear {W U U' : ℂ} (h1 : 0 < tcr W U) (h2 : 0 < tcr W U')
    (h0 : tcr U U' = 0) : 0 < tdot U U' := by
  have e : tcr W U' * normSq U = tdot U U' * tcr W U + tcr U U' * tdot W U := by
    simp only [tdot, tcr, normSq_apply]; ring
  rw [h0, zero_mul, add_zero] at e
  have hU : U ≠ 0 := by rintro rfl; simp [tcr] at h1
  have := normSq_pos.2 hU
  by_contra hneg
  push_neg at hneg
  nlinarith [mul_pos h2 this]
section Polygon
variable {S : Finset ℂ} (hext : ∀ s ∈ S, s ∈ extremePoints ℝ (convexHull ℝ (S : Set ℂ)))
  {c : ℂ} (hc : c ∈ interior (convexHull ℝ (S : Set ℂ)))
include hext
lemma extreme_eq {x p q : ℂ} (hx : x ∈ S) (hp : p ∈ convexHull ℝ (S : Set ℂ))
    (hq : q ∈ convexHull ℝ (S : Set ℂ)) (h : x ∈ openSegment ℝ p q) : p = x ∧ q = x :=
  (mem_extremePoints.1 (hext x hx)).2 p hp q hq h
include hc
lemma center_ne {x : ℂ} (hx : x ∈ S) : x ≠ c := by
  rintro rfl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hc
  have h1 : x + ((ε / 2 : ℝ) : ℂ) ∈ convexHull ℝ (S : Set ℂ) := interior_subset (hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]; linarith))
  have h2 : x - ((ε / 2 : ℝ) : ℂ) ∈ convexHull ℝ (S : Set ℂ) := interior_subset (hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith))
  have hseg : x ∈ openSegment ℝ (x - ((ε / 2 : ℝ) : ℂ)) (x + ((ε / 2 : ℝ) : ℂ)) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      simp only [Complex.real_smul]; push_cast; ring⟩
  have := (extreme_eq hext hx h2 h1 hseg).1
  have h3 : ((ε / 2 : ℝ) : ℂ) = 0 := by linear_combination -this
  have : (ε / 2 : ℝ) = 0 := by exact_mod_cast h3
  linarith
omit hext in
lemma tcr_pos_of_side {a b : ℂ} (hs : IsCSide S a b) : 0 < tcr (a - c) (b - c) := by
  have h := side_pos hs hc
  rw [wc_im_eq] at h
  have hn : 0 < normSq (b - a) := normSq_pos.2 (sub_ne_zero.2 hs.2.2.1.symm)
  have h' : 0 < tcr (b - a) (c - a) := by
    by_contra hneg; push_neg at hneg
    exact absurd h (not_lt.2 (div_nonpos_of_nonpos_of_nonneg hneg hn.le))
  have e : tcr (b - a) (c - a) = tcr (a - c) (b - c) := by
    simp only [tcr, sub_re, sub_im]; ring
  linarith
lemma not_mem_cone {a b x : ℂ} (hs : IsCSide S a b) (hx : x ∈ S)
    (h1 : 0 < tcr (a - c) (x - c)) (h2 : 0 < tcr (x - c) (b - c)) : False := by
  set A := a - c
  set B := b - c
  set X := x - c
  have hAB := tcr_pos_of_side hc hs
  set l := tcr X B / tcr A B with hl
  set μ := tcr A X / tcr A B with hμ
  have hl0 : 0 < l := div_pos h2 hAB
  have hμ0 : 0 < μ := div_pos h1 hAB
  have key : X * (tcr A B : ℂ) = (tcr X B : ℂ) * A + (tcr A X : ℂ) * B := by
    apply Complex.ext <;>
    simp only [tcr, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im] <;> ring
  have hABne : (tcr A B : ℂ) ≠ 0 := by exact_mod_cast hAB.ne'
  have hX : X = (l : ℂ) * A + (μ : ℂ) * B := by
    rw [hl, hμ]; push_cast
    field_simp
    linear_combination key
  have hleft := hs.2.2.2 x hx
  rw [wc_im_eq] at hleft
  have hn : 0 < normSq (b - a) := normSq_pos.2 (sub_ne_zero.2 hs.2.2.1.symm)
  have hcr : 0 ≤ tcr (b - a) (x - a) := by
    by_contra hneg; push_neg at hneg
    exact absurd hleft (not_le.2 (div_neg_of_neg_of_pos hneg hn))
  have e1 : b - a = B - A := by simp [A, B]
  have e2 : x - a = X - A := by simp [A, X]
  have hsum : l + μ ≤ 1 := by
    rw [e1, e2, hX] at hcr
    have : tcr (B - A) ((l : ℂ) * A + (μ : ℂ) * B - A) = (1 - l - μ) * tcr A B := by
      simp only [tcr, sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
      ring
    rw [this] at hcr
    by_contra hlt; push_neg at hlt
    nlinarith
  have hl1 : l < 1 := by linarith
  set y := c + ((μ / (1 - l) : ℝ) : ℂ) * B with hy
  have hyK : y ∈ convexHull ℝ (S : Set ℂ) := by
    have hcK : c ∈ convexHull ℝ (S : Set ℂ) := interior_subset hc
    have hbK : b ∈ convexHull ℝ (S : Set ℂ) := subset_convexHull ℝ _ hs.2.1
    have ht0 : 0 ≤ μ / (1 - l) := div_nonneg hμ0.le (by linarith)
    have ht1 : μ / (1 - l) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have := (convex_convexHull ℝ (S : Set ℂ)) hcK hbK (sub_nonneg.2 ht1) ht0 (by ring)
    convert this using 1
    simp only [hy, B, Complex.real_smul]; push_cast; ring
  have haK : a ∈ convexHull ℝ (S : Set ℂ) := subset_convexHull ℝ _ hs.1
  have hseg : x ∈ openSegment ℝ a y := by
    refine ⟨l, 1 - l, hl0, by linarith, by ring, ?_⟩
    have hx' : x = c + X := by simp [X]
    rw [hx', hX]
    simp only [hy, A, Complex.real_smul]
    have : ((1 - l : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (1 - l) ≠ 0 by linarith)
    push_cast at this ⊢
    field_simp
    ring
  have hax := (extreme_eq hext hx haK hyK hseg).1
  have : tcr A X = 0 := by simp only [A, X, hax, tcr]; ring
  linarith
lemma eq_of_same_ray {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) (h0 : tcr (x - c) (y - c) = 0)
    (hd : 0 < tdot (x - c) (y - c)) : x = y := by
  set X := x - c
  set Y := y - c
  have hYne : Y ≠ 0 := sub_ne_zero.2 (center_ne hext hc hy)
  have hY : 0 < normSq Y := normSq_pos.2 hYne
  set t := tdot X Y / normSq Y with ht
  have ht0 : 0 < t := div_pos hd hY
  have h0' : X.re * Y.im - X.im * Y.re = 0 := h0
  have key : X * (normSq Y : ℂ) = (tdot X Y : ℂ) * Y := by
    apply Complex.ext
    · simp only [tdot, normSq_apply, mul_re, ofReal_re, ofReal_im]
      linear_combination Y.im * h0'
    · simp only [tdot, normSq_apply, mul_im, ofReal_re, ofReal_im]
      linear_combination (-Y.re) * h0'
  have hYc : (normSq Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have hXt : X = (t : ℂ) * Y := by
    rw [ht]; push_cast
    field_simp
    linear_combination key
  have hcK : c ∈ convexHull ℝ (S : Set ℂ) := interior_subset hc
  have hxK : x ∈ convexHull ℝ (S : Set ℂ) := subset_convexHull ℝ _ hx
  have hyK : y ∈ convexHull ℝ (S : Set ℂ) := subset_convexHull ℝ _ hy
  have hxe : x = c + (t : ℂ) * (y - c) := by rw [← hXt]; simp [X]
  rcases lt_trichotomy t 1 with hlt | heq | hgt
  ·
    have hseg : x ∈ openSegment ℝ c y := by
      refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
      rw [hxe]; simp only [Complex.real_smul]; push_cast; ring
    exact absurd (extreme_eq hext hx hcK hyK hseg).1 (center_ne hext hc hx).symm
  · rw [hxe, heq]; simp
  ·
    have hseg : y ∈ openSegment ℝ c x := by
      refine ⟨1 - 1 / t, 1 / t, by rw [sub_pos, div_lt_one ht0]; exact hgt, by positivity,
        by ring, ?_⟩
      rw [hxe]; simp only [Complex.real_smul]
      have : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      push_cast
      field_simp
      ring
    exact absurd (extreme_eq hext hy hcK hxK hseg).1 (center_ne hext hc hy).symm
lemma side_succ_unique {a b b' : ℂ} (hs : IsCSide S a b) (hs' : IsCSide S a b') : b = b' := by
  have h1 := tcr_pos_of_side hc hs
  have h2 := tcr_pos_of_side hc hs'
  rcases lt_trichotomy (tcr (b - c) (b' - c)) 0 with hlt | heq | hgt
  · exact (not_mem_cone hext hc hs hs'.2.1 h2 (by
      have : tcr (b' - c) (b - c) = -tcr (b - c) (b' - c) := by simp only [tcr]; ring
      linarith)).elim
  · exact eq_of_same_ray hext hc hs.2.1 hs'.2.1 heq (tdot_pos_of_collinear h1 h2 heq)
  · exact (not_mem_cone hext hc hs' hs.2.1 h1 hgt).elim
lemma side_pred_unique {a a' b : ℂ} (hs : IsCSide S a b) (hs' : IsCSide S a' b) : a = a' := by
  have h1 := tcr_pos_of_side hc hs
  have h2 := tcr_pos_of_side hc hs'
  rcases lt_trichotomy (tcr (a - c) (a' - c)) 0 with hlt | heq | hgt
  · exact (not_mem_cone hext hc hs' hs.1 (by
      have : tcr (a' - c) (a - c) = -tcr (a - c) (a' - c) := by simp only [tcr]; ring
      linarith) h1).elim
  · have k1 : 0 < tcr (-(b - c)) (a - c) := by
      have : tcr (-(b - c)) (a - c) = tcr (a - c) (b - c) := by simp only [tcr, neg_re, neg_im]; ring
      linarith
    have k2 : 0 < tcr (-(b - c)) (a' - c) := by
      have : tcr (-(b - c)) (a' - c) = tcr (a' - c) (b - c) := by
        simp only [tcr, neg_re, neg_im]; ring
      linarith
    exact eq_of_same_ray hext hc hs.1 hs'.1 heq (tdot_pos_of_collinear k1 k2 heq)
  · exact (not_mem_cone hext hc hs hs'.1 hgt h2).elim
end Polygon
section Cycle
variable {S : Finset ℂ} (hext : ∀ s ∈ S, s ∈ extremePoints ℝ (convexHull ℝ (S : Set ℂ)))
  (hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty)
include hext hint
lemma exists_side {a : ℂ} (ha : a ∈ S) : ∃ b, IsCSide S a b := by
  obtain ⟨c, hc⟩ := hint
  set OS := (S ×ˢ S).filter (fun p => IsCSide S p.1 p.2) with hOS
  have h1 : (cSides S).card = S.card := card_cSides hext ⟨c, hc⟩
  have h2 : S.card ≤ OS.card := by
    rw [← h1]; exact Finset.card_image_le
  have h3 : (OS.image Prod.fst).card = OS.card := by
    refine Finset.card_image_of_injOn ?_
    rintro ⟨p1, p2⟩ hp ⟨q1, q2⟩ hq (h : p1 = q1)
    have hp' : IsCSide S p1 p2 := (Finset.mem_filter.1 hp).2
    have hq' : IsCSide S q1 q2 := (Finset.mem_filter.1 hq).2
    subst h
    rw [side_succ_unique hext hc hp' hq']
  have hsub : OS.image Prod.fst ⊆ S := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    exact (Finset.mem_filter.1 hp).2.1
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [h3]; exact h2)
  rw [← heq] at ha
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
  exact ⟨p.2, (Finset.mem_filter.1 hp).2⟩
omit hext hint in
def nxt (S : Finset ℂ) (a : ℂ) : ℂ := if h : ∃ b, IsCSide S a b then h.choose else a
lemma nxt_side {a : ℂ} (ha : a ∈ S) : IsCSide S a (nxt S a) := by
  have h := exists_side hext hint ha
  rw [nxt, dif_pos h]; exact h.choose_spec
lemma nxt_mem {a : ℂ} (ha : a ∈ S) : nxt S a ∈ S := (nxt_side hext hint ha).2.1
lemma iterate_nxt_mem {a : ℂ} (ha : a ∈ S) (i : ℕ) : (nxt S)^[i] a ∈ S := by
  induction i with
  | zero => exact ha
  | succ i ih => rw [Function.iterate_succ_apply']; exact nxt_mem hext hint ih
lemma nxt_injOn {a a' : ℂ} (ha : a ∈ S) (ha' : a' ∈ S) (h : nxt S a = nxt S a') : a = a' := by
  obtain ⟨c, hc⟩ := hint
  have h1 := nxt_side hext ⟨c, hc⟩ ha
  have h2 := nxt_side hext ⟨c, hc⟩ ha'
  rw [← h] at h2
  exact side_pred_unique hext hc h1 h2
lemma iterate_nxt_cancel {p q : ℂ} (hp : p ∈ S) (hq : q ∈ S) (i : ℕ)
    (h : (nxt S)^[i] p = (nxt S)^[i] q) : p = q := by
  induction i generalizing p q with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    exact nxt_injOn hext hint hp hq (ih (nxt_mem hext hint hp) (nxt_mem hext hint hq) h)
lemma exists_return {a : ℂ} (ha : a ∈ S) : ∃ m, 0 < m ∧ (nxt S)^[m] a = a := by
  obtain ⟨i, hi, j, hj, hij, h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (S.card + 1)) (t := S) (f := fun i => (nxt S)^[i] a)
    (by simp) (fun i _ => iterate_nxt_mem hext hint ha i)
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · refine ⟨j - i, by omega, ?_⟩
    have e : j = i + (j - i) := by omega
    rw [e, Function.iterate_add_apply] at h
    exact (iterate_nxt_cancel hext hint ha (iterate_nxt_mem hext hint ha _) i h).symm
  · refine ⟨i - j, by omega, ?_⟩
    have e : i = j + (i - j) := by omega
    rw [e, Function.iterate_add_apply] at h
    exact iterate_nxt_cancel hext hint (iterate_nxt_mem hext hint ha _) ha j h
lemma orbit_covers {a0 : ℂ} (ha0 : a0 ∈ S) {m : ℕ} (hm : 0 < m) (hret : (nxt S)^[m] a0 = a0)
    {x : ℂ} (hx : x ∈ S) : ∃ i < m, (nxt S)^[i] a0 = x := by
  obtain ⟨c, hc⟩ := hint
  by_contra hcon
  push_neg at hcon
  have hper : ∀ i, (nxt S)^[i + m] a0 = (nxt S)^[i] a0 := by
    intro i; rw [Function.iterate_add_apply, hret]
  have hne : ∀ i, (nxt S)^[i] a0 ≠ x := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      rcases lt_or_ge i m with hi | hi
      · exact hcon i hi
      · have e : i = (i - m) + m := by omega
        rw [e, hper]; exact ih _ (by omega)
  set A : ℕ → ℂ := fun i => (nxt S)^[i] a0 - c with hA
  have hmem : ∀ i, (nxt S)^[i] a0 ∈ S := iterate_nxt_mem hext ⟨c, hc⟩ ha0
  have hturn : ∀ i, 0 < tcr (A i) (A (i + 1)) := by
    intro i
    simp only [hA, Function.iterate_succ_apply']
    exact tcr_pos_of_side hc (nxt_side hext ⟨c, hc⟩ (hmem i))
  have hA0 : ∀ i, A i ≠ 0 := fun i => sub_ne_zero.2 (center_ne hext hc (hmem i))
  have hX0 : x - c ≠ 0 := sub_ne_zero.2 (center_ne hext hc hx)
  have hAper : A m = A 0 := by simp only [hA, hret, Function.iterate_zero, id]
  have hstep : ∀ i, 0 < tcr (A i) (x - c) → 0 < tcr (A (i + 1)) (x - c) := by
    intro i h1
    have hs := nxt_side hext ⟨c, hc⟩ (hmem i)
    have hAB := tcr_pos_of_side hc hs
    have e1 : A (i + 1) = nxt S ((nxt S)^[i] a0) - c := by
      simp only [hA, Function.iterate_succ_apply']
    rw [e1]
    rcases lt_trichotomy (tcr (nxt S ((nxt S)^[i] a0) - c) (x - c)) 0 with hlt | heq | hgt
    · exact (not_mem_cone hext hc hs hx h1 (by
        have : tcr (x - c) (nxt S ((nxt S)^[i] a0) - c) =
            -tcr (nxt S ((nxt S)^[i] a0) - c) (x - c) := by simp only [tcr]; ring
        linarith)).elim
    · have hd := tdot_pos_of_collinear hAB h1 heq
      have := eq_of_same_ray hext hc (nxt_mem hext ⟨c, hc⟩ (hmem i)) hx heq hd
      exact absurd (by rw [Function.iterate_succ_apply']; exact this) (hne (i + 1))
    · exact hgt
  by_cases hcase : ∃ i ≤ m, 0 < tcr (A i) (x - c)
  · obtain ⟨i, him, hi⟩ := hcase
    have hall : ∀ j, i ≤ j → 0 < tcr (A j) (x - c) := by
      intro j hij
      induction j, hij using Nat.le_induction with
      | base => exact hi
      | succ j _ ih => exact hstep j ih
    refine no_cycle_halfplane (V := -(x - c)) (neg_ne_zero.2 hX0) hm hAper
      (fun i _ => hturn i) (fun j _ => ⟨hA0 j, ?_⟩)
    have hj := hall (j + m) (by omega)
    have e : A (j + m) = A j := by simp only [hA, hper]
    rw [e] at hj
    have : tcr (A j) (-(x - c)) = -tcr (A j) (x - c) := by simp only [tcr, neg_re, neg_im]; ring
    linarith
  · push_neg at hcase
    exact no_cycle_halfplane hX0 hm hAper (fun i _ => hturn i) (fun j hj => ⟨hA0 j, hcase j hj⟩)
theorem exists_cyclic_enum : ∃ v : ℕ → ℂ, (∀ i, v (i + S.card) = v i) ∧ (∀ i, v i ∈ S) ∧
    Set.InjOn v (Set.Iio S.card) ∧ ∀ a b, IsCSide S a b ↔ ∃ i, v i = a ∧ v (i + 1) = b := by
  have h3 := three_le_card_of_interior hint
  obtain ⟨a0, ha0⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  have hex : ∃ m, 0 < m ∧ (nxt S)^[m] a0 = a0 := exists_return hext hint ha0
  set m := Nat.find hex with hmdef
  have hm : 0 < m ∧ (nxt S)^[m] a0 = a0 := Nat.find_spec hex
  have hmin : ∀ k, 0 < k → k < m → (nxt S)^[k] a0 ≠ a0 := fun k hk hkm h =>
    Nat.find_min hex hkm ⟨hk, h⟩
  set v : ℕ → ℂ := fun i => (nxt S)^[i] a0 with hv
  have hmem : ∀ i, v i ∈ S := iterate_nxt_mem hext hint ha0
  have hinj : Set.InjOn v (Set.Iio m) := by
    intro i hi j hj h
    simp only [Set.mem_Iio] at hi hj
    by_contra hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have e : j = i + (j - i) := by omega
      simp only [hv] at h
      rw [e, Function.iterate_add_apply] at h
      exact hmin (j - i) (by omega) (by omega)
        (iterate_nxt_cancel hext hint (iterate_nxt_mem hext hint ha0 _) ha0 i h.symm)
    · have e : i = j + (i - j) := by omega
      simp only [hv] at h
      rw [e, Function.iterate_add_apply] at h
      exact hmin (i - j) (by omega) (by omega)
        (iterate_nxt_cancel hext hint (iterate_nxt_mem hext hint ha0 _) ha0 j h)
  have hcard : S.card = m := by
    have himg : (Finset.range m).image v = S := by
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact hmem i
      · refine Finset.card_le_card (fun x hx => ?_)
        obtain ⟨i, hi, rfl⟩ := orbit_covers hext hint ha0 hm.1 hm.2 hx
        exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩
    rw [← himg, Finset.card_image_of_injOn (fun i hi j hj h => hinj (by simpa using hi)
      (by simpa using hj) h), Finset.card_range]
  refine ⟨v, fun i => ?_, hmem, hcard ▸ hinj, fun a b => ⟨fun hs => ?_, ?_⟩⟩
  · simp only [hv, hcard, Function.iterate_add_apply, hm.2]
  · obtain ⟨i, -, hi⟩ := orbit_covers hext hint ha0 hm.1 hm.2 hs.1
    refine ⟨i, hi, ?_⟩
    obtain ⟨c, hc⟩ := hint
    simp only [hv, Function.iterate_succ_apply']
    rw [hi]
    exact side_succ_unique hext hc (nxt_side hext ⟨c, hc⟩ hs.1) hs
  · rintro ⟨i, rfl, rfl⟩
    simp only [hv, Function.iterate_succ_apply']
    exact nxt_side hext hint (hmem i)
end Cycle
end PolyCycle
end Erdos99
end
end PolygonCycle
section FaceCapacity
open scoped BigOperators Real
open EstablishedExternalResults Set Complex Filter Topology
noncomputable section
open Classical
namespace Erdos99
open Propagation
def orientedSides (X : Finset Plane) (F : Set ℂ) : Finset (ℂ × ℂ) :=
  ((cVerts X) ×ˢ (cVerts X)).filter (fun ab => s(ab.1, ab.2) ∈ bdryEdges (cUnitEdges X) F ∧
    ∀ z ∈ F, 0 < (wc ab.1 ab.2 z).im)
lemma isCSide_of_mem_orientedSides {X : Finset Plane} {F : Set ℂ} {S : Finset ℂ}
    (hFint : F = interior (convexHull ℝ (S : Set ℂ))) (hbd : bdryEdges (cUnitEdges X) F = cSides S)
    (hne : F.Nonempty) {ab : ℂ × ℂ} (h : ab ∈ orientedSides X F) : IsCSide S ab.1 ab.2 := by
  obtain ⟨-, hmem, hleft⟩ := Finset.mem_filter.1 h
  rw [hbd] at hmem
  obtain ⟨⟨p, q⟩, hpq, he⟩ := Finset.mem_image.1 hmem
  have hs : IsCSide S p q := (Finset.mem_filter.1 hpq).2
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hs
  · exfalso
    obtain ⟨z, hz⟩ := hne
    have h1 := side_pos hs (hFint ▸ hz)
    have h2 := hleft z hz
    rw [wc_im_swap] at h1
    linarith
lemma periodic_mod {v : ℕ → ℂ} {k : ℕ} (hper : ∀ i, v (i + k) = v i) (n : ℕ) :
    v (n % k) = v n := by
  conv_rhs => rw [← Nat.mod_add_div n k]
  generalize n / k = q
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← add_assoc, hper, ih]
theorem exceptionalFace_unitPolygon :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X → ∀ F ∈ exceptionalFaces X,
      ∃ (h : NeZero (faceSize X F)) (Q : @UnitPolygon (faceSize X F) h),
        ∀ ab ∈ orientedSides X F, ∃ i : Fin (faceSize X F),
          toC (Q.P i) = ab.1 ∧ toC (Q.P (i + 1)) = ab.2 := by
  filter_upwards [contactFace_polygon] with n hpoly hfm X hX F hF
  obtain ⟨S, hSV, h3, hext, hFint, hbd, hsize⟩ := hpoly hfm X hX F hF.1
  have hne : F.Nonempty := by
    obtain ⟨x, hx, rfl⟩ := mem_faces_iff.1 hF.1.1
    exact ⟨x, mem_connectedComponentIn hx⟩
  have hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty := hFint ▸ hne
  obtain ⟨v, hper, hvS, hinj, hside⟩ := PolyCycle.exists_cyclic_enum hext hint
  rw [hsize]
  have hk : NeZero S.card := ⟨by omega⟩
  have hmod := periodic_mod hper
  have hsucc : ∀ i : Fin S.card, v ((i + 1 : Fin S.card) : ℕ) = v ((i : ℕ) + 1) := by
    intro i
    rw [Fin.val_add, hmod, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hvX : ∀ i, toC.symm (v i) ∈ X := by
    intro i
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 (hSV (hvS i))
    rw [← hxe, LinearIsometryEquiv.symm_apply_apply]; exact hx
  let Q : UnitPolygon S.card :=
    { P := fun i => toC.symm (v i)
      unit_edge := by
        intro i
        rw [hsucc]
        have hs : IsCSide S (v i) (v (i + 1)) := (hside _ _).2 ⟨i, rfl, rfl⟩
        have hmem : s(v i, v (i + 1)) ∈ cUnitEdges X := by
          have : s(v i, v (i + 1)) ∈ cSides S :=
            Finset.mem_image.2 ⟨(v i, v (i + 1)),
              Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hs.1, hs.2.1⟩, hs⟩, rfl⟩
          rw [← hbd] at this
          exact (Finset.mem_filter.1 this).1
        have hd := (mem_unitPairs.1 hmem).2.2
        rw [← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm, dist_comm]
        exact hd
      sep := by
        intro i j hij
        have hne' : v i ≠ v j := fun h => hij (Fin.ext (hinj (Set.mem_Iio.2 i.2)
          (Set.mem_Iio.2 j.2) h))
        exact hX.1.2 _ (hvX i) _ (hvX j) (fun h => hne' (toC.symm.injective h)) }
  refine ⟨hk, Q, fun ab hab => ?_⟩
  obtain ⟨i, hi1, hi2⟩ := (hside _ _).1 (isCSide_of_mem_orientedSides hFint hbd hne hab)
  refine ⟨⟨i % S.card, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
  · show toC (toC.symm (v (i % S.card))) = ab.1
    rw [LinearIsometryEquiv.apply_symm_apply, hmod, hi1]
  · show toC (toC.symm (v ((⟨i % S.card, _⟩ + 1 : Fin S.card) : ℕ))) = ab.2
    rw [LinearIsometryEquiv.apply_symm_apply, hsucc, ← hmod, Nat.add_mod, Nat.mod_mod,
      ← Nat.add_mod, hmod, hi2]
theorem exceptionalFace_marked_card_le :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X → ∀ F ∈ exceptionalFaces X,
      ∀ e : ℂ, ‖e‖ = 1 → ∀ M ⊆ orientedSides X F,
        (∀ ab ∈ M, 19 / 20 ≤ inner ℝ (ab.2 - ab.1) e) →
          (M.card : ℝ) ≤ markedCap (faceSize X F) := by
  filter_upwards [exceptionalFace_unitPolygon] with n hpoly hfm X hX F hF e he M hM hmark
  obtain ⟨hk, Q, hQ⟩ := hpoly hfm X hX F hF
  set k := faceSize X F
  set M' : Finset (Fin k) := Finset.univ.filter
    (fun i => (toC (Q.P i), toC (Q.P (i + 1))) ∈ M) with hM'
  have hsub : M ⊆ M'.image (fun i => (toC (Q.P i), toC (Q.P (i + 1)))) := by
    intro ab hab
    obtain ⟨i, h1, h2⟩ := hQ ab (hM hab)
    refine Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [h1, h2]; exact hab
    · rw [h1, h2]
  have hcard : M.card ≤ M'.card := (Finset.card_le_card hsub).trans Finset.card_image_le
  have he' : ‖toC.symm e‖ = 1 := by rw [LinearIsometryEquiv.norm_map]; exact he
  have hmark' : ∀ i ∈ M', 19 / 20 ≤ inner ℝ (Q.edge i) (toC.symm e) := by
    intro i hi
    have := hmark _ (Finset.mem_filter.1 hi).2
    dsimp only at this
    rw [← map_sub, ← LinearIsometryEquiv.apply_symm_apply toC e,
      LinearIsometryEquiv.inner_map_map] at this
    simpa [UnitPolygon.edge] using this
  have := Q.marked_card_le_markedCap hF.2 he' le_rfl hmark'
  calc (M.card : ℝ) ≤ M'.card := by exact_mod_cast hcard
    _ ≤ markedCap k := this
end Erdos99
end
end FaceCapacity
section TokenRouting
open scoped BigOperators Real
open Filter Topology
noncomputable section
open Classical
namespace Erdos99
open Propagation
namespace TokenProcess
variable {X : Finset Plane} (P : TokenProcess X)
def arrivals (j : ℕ) (F : Set ℂ) : Finset ((Plane × Plane) ⊕ Set ℂ) :=
  ((unitHullSides X).filter (fun p => P.start p = .face F)).disjSum
    (P.fin.toFinset.filter (fun G => P.out G = .face F ∧ emitted (faceSize X G) (P.faceArr j G) = 1))
lemma emitted_eq_zero_or_one (k a : ℕ) : emitted k a = 0 ∨ emitted k a = 1 := by
  unfold emitted; split_ifs <;> simp
theorem faceArr_succ_eq_card (j : ℕ) (F : Set ℂ) :
    P.faceArr (j + 1) F = (P.arrivals j F).card := by
  rw [arrivals, Finset.card_disjSum, Finset.card_filter, Finset.card_filter]
  show ∑ p ∈ unitHullSides X, toFace (P.start p) F +
      ∑ G ∈ P.fin.toFinset, toFace (P.out G) F * emitted (faceSize X G) (P.faceArr j G) = _
  congr 1
  refine Finset.sum_congr rfl (fun G _ => ?_)
  unfold toFace
  rcases emitted_eq_zero_or_one (faceSize X G) (P.faceArr j G) with h | h <;>
    · rw [h]; split_ifs <;> simp_all
structure Entry (X : Finset Plane) where
  src : Plane × Plane → ℂ × ℂ
  emit : Set ℂ → ℂ × ℂ
def Entry.edge {X : Finset Plane} (E : Entry X) : (Plane × Plane) ⊕ Set ℂ → ℂ × ℂ :=
  Sum.elim E.src E.emit
def MarkedArrivals (E : Entry X) (j : ℕ) (F : Set ℂ) : Prop :=
  Set.InjOn E.edge (P.arrivals j F) ∧ ∃ e : ℂ, ‖e‖ = 1 ∧ ∀ t ∈ P.arrivals j F,
    E.edge t ∈ orientedSides X F ∧ 19 / 20 ≤ inner ℝ ((E.edge t).2 - (E.edge t).1) e
end TokenProcess
theorem TokenProcess.faceArr_le_markedCap :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X → ∀ (P : TokenProcess X)
      (E : TokenProcess.Entry X) (j : ℕ), ∀ F ∈ exceptionalFaces X, P.MarkedArrivals E j F →
        (P.faceArr (j + 1) F : ℝ) ≤ markedCap (faceSize X F) := by
  filter_upwards [exceptionalFace_marked_card_le] with n hcap hfm X hX P E j F hF hmk
  obtain ⟨hinj, e, he, hmark⟩ := hmk
  rw [P.faceArr_succ_eq_card, ← Finset.card_image_of_injOn hinj]
  refine hcap hfm X hX F hF e he _ (fun ab hab => ?_) (fun ab hab => ?_)
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hab
    exact (hmark t ht).1
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hab
    exact (hmark t ht).2
theorem exists_tokenProcess_of_marked (K : ℕ) (η : ℝ)
    (h : ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X → ¬ HasUnitTriangle X →
      ∃ (P : TokenProcess X) (E : TokenProcess.Entry X),
        (∀ F ∈ exceptionalFaces X, P.MarkedArrivals E K F) ∧
        (P.capArr (K + 1) : ℝ) ≤ 2 * (returnExcess X : ℝ) / 3 + η * diam X ∧
        (P.lostArr (K + 1) : ℝ) ≤ (((unitHullSides X).filter
          (fun p => diam X ^ (19 / 20 : ℝ) ≤ srcLen X s(p.1, p.2))).card : ℝ) + η * diam X) :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X → ¬ HasUnitTriangle X →
      ∃ P : TokenProcess X,
        (∀ F ∈ exceptionalFaces X, (P.faceArr (K + 1) F : ℝ) ≤ markedCap (faceSize X F)) ∧
        (P.capArr (K + 1) : ℝ) ≤ 2 * (returnExcess X : ℝ) / 3 + η * diam X ∧
        (P.lostArr (K + 1) : ℝ) ≤ (((unitHullSides X).filter
          (fun p => diam X ^ (19 / 20 : ℝ) ≤ srcLen X s(p.1, p.2))).card : ℝ) + η * diam X := by
  filter_upwards [h, TokenProcess.faceArr_le_markedCap] with n hn hcap hfm X hX htri
  obtain ⟨P, E, hmk, hc, hl⟩ := hn hfm X hX htri
  exact ⟨P, fun F hF => hcap hfm X hX P E K F hF (hmk F hF), hc, hl⟩
def TokenProcess.trivial {X : Finset Plane} (hX : IsSeparated X) : TokenProcess X where
  fin := exceptionalFaces_finite hX
  start _ := .lost
  out _ := .lost
end Erdos99
end
end TokenRouting
end

section -- E99Hoop.SecOne.Hop
open scoped BigOperators Real
open Classical
open Erdos99 (Plane IsSeparated HasUnitTriangle rhombi OppositeSides rhombusEdges trackOf tracks trackLength srcLen
  Crosses det2 det2_neg_neg det2_sub_right inner_rot_eq_det2 rhombus_diagonals_gt_one norm_sub_lt_one_of_same_side
  mem_trackOf mem_trackOf_self oppositeSides_symm unitHullSides)
noncomputable section
namespace E99Hoop.SecOne
def LeftStep (X : Finset Plane) (p q : Plane × Plane) : Prop :=
  ({p.1, p.2, q.2, q.1} : Finset Plane) ∈ rhombi X ∧ dist p.1 p.2 = 1 ∧ dist p.2 q.2 = 1 ∧
    dist q.2 q.1 = 1 ∧ dist q.1 p.1 = 1 ∧ q.2 - q.1 = p.2 - p.1 ∧
    0 < det2 (p.2 - p.1) (q.1 - p.1)
def Initial (X : Finset Plane) (p : Plane × Plane) : Prop := ¬ ∃ q, LeftStep X q p
lemma det2_neg_right (u v : Plane) : det2 u (-v) = -det2 u v := by
  unfold det2; simp; ring
lemma det2_neg_left (u v : Plane) : det2 (-u) v = -det2 u v := by
  unfold det2; simp; ring
lemma det2_self' (u : Plane) : det2 u u = 0 := by unfold det2; ring
lemma det2_add_right_hop (d a b : Plane) : det2 d (a + b) = det2 d a + det2 d b := by
  unfold det2; simp; ring
section
variable {X : Finset Plane}
lemma LeftStep.mem {p q : Plane × Plane} (h : LeftStep X p q) :
    p.1 ∈ X ∧ p.2 ∈ X ∧ q.1 ∈ X ∧ q.2 ∈ X := by
  have hsub := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 h.1).1).1
  exact ⟨hsub (by simp), hsub (by simp), hsub (by simp), hsub (by simp)⟩
lemma LeftStep.rev {p q : Plane × Plane} (h : LeftStep X p q) :
    LeftStep X (q.2, q.1) (p.2, p.1) := by
  obtain ⟨hR, h1, h2, h3, h4, hpar, hdet⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : ({q.2, q.1, p.1, p.2} : Finset Plane) = {p.1, p.2, q.2, q.1} := by
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    simpa [this] using hR
  · simpa [dist_comm] using h3
  · simpa [dist_comm] using h4
  · simpa [dist_comm] using h1
  · simpa [dist_comm] using h2
  · show p.1 - p.2 = q.1 - q.2
    rw [← neg_sub p.2, ← neg_sub q.2, hpar]
  · show 0 < det2 (q.1 - q.2) (p.2 - q.2)
    have e1 : q.1 - q.2 = -(p.2 - p.1) := by rw [← hpar]; abel
    have e2 : p.2 - q.2 = -(q.1 - p.1) := by
      have : q.2 = q.1 + (p.2 - p.1) := by rw [← hpar]; abel
      rw [this]; abel
    rw [e1, e2, det2_neg_neg]; exact hdet
variable (hX : IsSeparated X) (htri : ¬ HasUnitTriangle X)
include hX htri
lemma LeftStep.unique {p q q' : Plane × Plane} (h : LeftStep X p q) (h' : LeftStep X p q') :
    q = q' := by
  obtain ⟨hR, h1, h2, h3, h4, hpar, hdet⟩ := h
  obtain ⟨hR', -, h2', h3', h4', hpar', hdet'⟩ := h'
  obtain ⟨-, -, hq1, hq2⟩ := LeftStep.mem ⟨hR, h1, h2, h3, h4, hpar, hdet⟩
  obtain ⟨-, -, hq1', -⟩ := LeftStep.mem ⟨hR', h1, h2', h3', h4', hpar', hdet'⟩
  set u := p.2 - p.1 with hu_def
  have hu : ‖u‖ = 1 := by rw [hu_def, ← dist_eq_norm, dist_comm]; exact h1
  have key : ∀ {c d : Plane}, ({p.1, p.2, d, c} : Finset Plane) ∈ rhombi X → dist p.2 d = 1 →
      dist d c = 1 → dist c p.1 = 1 → d - c = u →
      ‖c - p.1‖ = 1 ∧ |inner ℝ (c - p.1) u| < 1 / 2 := by
    intro c d hR h2 h3 h4 hpar
    obtain ⟨d1, d2⟩ := rhombus_diagonals_gt_one hX htri hR h1 h2 h3 h4
    have hw : ‖c - p.1‖ = 1 := by rw [← dist_eq_norm]; exact h4
    have hd : d = p.1 + (c - p.1) + u := by rw [← hpar]; abel
    have hbc : p.2 = p.1 + u := by rw [hu_def]; abel
    rw [dist_eq_norm, hd, show p.1 - (p.1 + (c - p.1) + u) = -((c - p.1) + u) by abel,
      norm_neg] at d1
    rw [dist_eq_norm, hbc, show p.1 + u - c = u - (c - p.1) by abel] at d2
    have e1 : ‖(c - p.1) + u‖ ^ 2 = 2 + 2 * inner ℝ (c - p.1) u := by
      rw [norm_add_sq_real, hw, hu]; ring
    have e2 : ‖u - (c - p.1)‖ ^ 2 = 2 - 2 * inner ℝ (c - p.1) u := by
      rw [norm_sub_sq_real, hw, hu, real_inner_comm]; ring
    have s1 : 1 < ‖(c - p.1) + u‖ ^ 2 := by nlinarith
    have s2 : 1 < ‖u - (c - p.1)‖ ^ 2 := by nlinarith
    refine ⟨hw, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  obtain ⟨n1, i1⟩ := key hR h2 h3 h4 hpar
  obtain ⟨n2, i2⟩ := key hR' h2' h3' h4' hpar'
  have hs : 0 < inner ℝ (q.1 - p.1) (Erdos99.rot u) * inner ℝ (q'.1 - p.1) (Erdos99.rot u) := by
    rw [inner_rot_eq_det2, inner_rot_eq_det2]; exact mul_pos hdet hdet'
  have hclose := norm_sub_lt_one_of_same_side u _ _ hu n1 n2 i1 i2 hs
  have hc : q.1 = q'.1 := by
    by_contra hne
    have := hX _ hq1 _ hq1' hne
    rw [dist_eq_norm, show q.1 - q'.1 = (q.1 - p.1) - (q'.1 - p.1) by abel] at this
    linarith
  have hd : q.2 = q'.2 := by
    rw [show q.2 = q.1 + (q.2 - q.1) by abel, show q'.2 = q'.1 + (q'.2 - q'.1) by abel, hpar,
      hpar', hc]
  exact Prod.ext hc hd
lemma LeftStep.unique_pred {p p' q : Plane × Plane} (h : LeftStep X p q) (h' : LeftStep X p' q) :
    p = p' := by
  have := LeftStep.unique hX htri h.rev h'.rev
  simp only [Prod.mk.injEq] at this
  exact Prod.ext this.2 this.1
end
def stepL (X : Finset Plane) (p : Plane × Plane) : Plane × Plane :=
  if h : ∃ q, LeftStep X p q then h.choose else p
def hopEnd (X : Finset Plane) (p : Plane × Plane) : Plane × Plane :=
  (stepL X)^[(X ×ˢ X).card] p
section
variable {X : Finset Plane}
lemma stepL_spec {p : Plane × Plane} (h : ∃ q, LeftStep X p q) : LeftStep X p (stepL X p) := by
  simp only [stepL, dif_pos h]; exact h.choose_spec
lemma stepL_of_not {p : Plane × Plane} (h : ¬ ∃ q, LeftStep X p q) : stepL X p = p := by
  simp only [stepL, dif_neg h]
lemma stepL_sub (p : Plane × Plane) : (stepL X p).2 - (stepL X p).1 = p.2 - p.1 := by
  by_cases h : ∃ q, LeftStep X p q
  · exact (stepL_spec h).2.2.2.2.2.1
  · rw [stepL_of_not h]
lemma iterate_stepL_sub (p : Plane × Plane) (k : ℕ) :
    ((stepL X)^[k] p).2 - ((stepL X)^[k] p).1 = p.2 - p.1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', stepL_sub, ih]
lemma hopEnd_sub (p : Plane × Plane) : (hopEnd X p).2 - (hopEnd X p).1 = p.2 - p.1 :=
  iterate_stepL_sub p _
lemma stepL_mem {p : Plane × Plane} (hp : p ∈ X ×ˢ X) : stepL X p ∈ X ×ˢ X := by
  by_cases h : ∃ q, LeftStep X p q
  · obtain ⟨-, -, h1, h2⟩ := (stepL_spec h).mem
    exact Finset.mem_product.2 ⟨h1, h2⟩
  · rwa [stepL_of_not h]
lemma iterate_stepL_mem {p : Plane × Plane} (hp : p ∈ X ×ˢ X) (k : ℕ) :
    (stepL X)^[k] p ∈ X ×ˢ X := by
  induction k with
  | zero => exact hp
  | succ k ih => rw [Function.iterate_succ_apply']; exact stepL_mem ih
lemma hopEnd_mem {p : Plane × Plane} (hp : p ∈ X ×ˢ X) : hopEnd X p ∈ X ×ˢ X :=
  iterate_stepL_mem hp _
lemma iterate_stepL_stuck {p : Plane × Plane} {k : ℕ} (h : ¬ ∃ q, LeftStep X ((stepL X)^[k] p) q)
    (j : ℕ) (hj : k ≤ j) : (stepL X)^[j] p = (stepL X)^[k] p := by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j _ ih => rw [Function.iterate_succ_apply', ih, stepL_of_not h]
lemma det2_iterate_stepL_lt (p : Plane × Plane) {i j : ℕ} (hij : i < j)
    (hmove : ∀ k < j, ∃ q, LeftStep X ((stepL X)^[k] p) q) :
    det2 (p.2 - p.1) ((stepL X)^[i] p).1 < det2 (p.2 - p.1) ((stepL X)^[j] p).1 := by
  induction j, hij using Nat.le_induction with
  | base =>
    rw [Function.iterate_succ_apply']
    have hs := stepL_spec (hmove i (by omega))
    have := hs.2.2.2.2.2.2
    rw [iterate_stepL_sub, det2_sub_right] at this
    linarith
  | succ j hij ih =>
    have ih := ih (fun k hk => hmove k (by omega))
    rw [Function.iterate_succ_apply']
    have hs := stepL_spec (hmove j (by omega))
    have := hs.2.2.2.2.2.2
    rw [iterate_stepL_sub, det2_sub_right] at this
    linarith
lemma hopEnd_terminal {p : Plane × Plane} (hp : p ∈ X ×ˢ X) : ¬ ∃ q, LeftStep X (hopEnd X p) q := by
  set N := (X ×ˢ X).card
  by_cases hall : ∀ k < N + 1, ∃ q, LeftStep X ((stepL X)^[k] p) q
  · exfalso
    have hinj : Set.InjOn (fun k => (stepL X)^[k] p) (Finset.range (N + 1) : Set ℕ) := by
      intro i hi j hj hij
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := det2_iterate_stepL_lt p h (fun k hk => hall k (by omega))
        simp only at hij; rw [hij] at this; exact lt_irrefl _ this
      · have := det2_iterate_stepL_lt p h (fun k hk => hall k (by omega))
        simp only at hij; rw [hij] at this; exact lt_irrefl _ this
    have := Finset.card_le_card_of_injOn _ (fun k _ => iterate_stepL_mem hp k) hinj
    simp only [Finset.card_range] at this
    omega
  · push_neg at hall
    obtain ⟨k, hk, hstuck⟩ := hall
    have hstuck' : ¬ ∃ q, LeftStep X ((stepL X)^[k] p) q := fun ⟨q, hq⟩ => hstuck q hq
    unfold hopEnd
    rw [iterate_stepL_stuck hstuck' N (by omega)]
    exact hstuck'
lemma exists_hopLen {p : Plane × Plane} (hp : p ∈ X ×ˢ X) :
    ∃ m, (stepL X)^[m] p = hopEnd X p ∧ (∀ k < m, ∃ q, LeftStep X ((stepL X)^[k] p) q) ∧
      ¬ ∃ q, LeftStep X ((stepL X)^[m] p) q := by
  have hex : ∃ m, ¬ ∃ q, LeftStep X ((stepL X)^[m] p) q := ⟨_, hopEnd_terminal hp⟩
  refine ⟨Nat.find hex, ?_, fun k hk => not_not.1 (Nat.find_min hex hk), Nat.find_spec hex⟩
  have hle : Nat.find hex ≤ (X ×ˢ X).card := Nat.find_min' hex (hopEnd_terminal hp)
  unfold hopEnd
  rw [iterate_stepL_stuck (Nat.find_spec hex) _ hle]
end
section
variable {X : Finset Plane} (hX : IsSeparated X) (htri : ¬ HasUnitTriangle X)
include hX htri
theorem hopEnd_injOn {p p' : Plane × Plane} (hp : p ∈ X ×ˢ X) (hp' : p' ∈ X ×ˢ X)
    (hi : Initial X p) (hi' : Initial X p') (h : hopEnd X p = hopEnd X p') : p = p' := by
  obtain ⟨m, hm, hmv, -⟩ := exists_hopLen hp
  obtain ⟨m', hm', hmv', -⟩ := exists_hopLen hp'
  have back : ∀ i, i ≤ m → i ≤ m' → (stepL X)^[m - i] p = (stepL X)^[m' - i] p' := by
    intro i
    induction i with
    | zero => intro _ _; simp only [Nat.sub_zero]; rw [hm, hm', h]
    | succ i ih =>
      intro hi1 hi2
      have e := ih (by omega) (by omega)
      have s1 := stepL_spec (hmv (m - (i + 1)) (by omega))
      have s2 := stepL_spec (hmv' (m' - (i + 1)) (by omega))
      rw [← Function.iterate_succ_apply' (stepL X), show (m - (i + 1)).succ = m - i by omega,
        e] at s1
      rw [← Function.iterate_succ_apply' (stepL X), show (m' - (i + 1)).succ = m' - i by omega]
        at s2
      exact LeftStep.unique_pred hX htri s1 s2
  rcases le_total m m' with hle | hle
  · have e := back m le_rfl hle
    simp only [Nat.sub_self, Function.iterate_zero, id] at e
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · rw [e, heq, Nat.sub_self]; rfl
    · exfalso
      apply hi
      refine ⟨(stepL X)^[m' - m - 1] p', ?_⟩
      have s := stepL_spec (hmv' (m' - m - 1) (by omega))
      rwa [← Function.iterate_succ_apply' (stepL X), show (m' - m - 1).succ = m' - m by omega,
        ← e] at s
  · have e := back m' hle le_rfl
    simp only [Nat.sub_self, Function.iterate_zero, id] at e
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · rw [← e, heq, Nat.sub_self]; rfl
    · exfalso
      apply hi'
      refine ⟨(stepL X)^[m - m' - 1] p, ?_⟩
      have s := stepL_spec (hmv (m - m' - 1) (by omega))
      rwa [← Function.iterate_succ_apply' (stepL X), show (m - m' - 1).succ = m - m' by omega,
        e] at s
end
section
variable {X : Finset Plane}
lemma LeftStep.opp {p q : Plane × Plane} (h : LeftStep X p q) :
    OppositeSides X s(p.1, p.2) s(q.1, q.2) := by
  obtain ⟨hR, h1, h2, h3, h4, -, -⟩ := h
  exact ⟨p.1, p.2, q.2, q.1, hR, h1, h2, h3, h4, rfl, Sym2.eq_swap⟩
lemma LeftStep.rhombusEdge {p q : Plane × Plane} (h : LeftStep X p q) :
    s(p.1, p.2) ∈ rhombusEdges X := by
  obtain ⟨h1, h2, -, -⟩ := h.mem
  refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨p, ?_, rfl⟩, _, h.opp⟩
  simp [h1, h2, h.2.1]
lemma LeftStep.dist {p q : Plane × Plane} (h : LeftStep X p q) : dist q.1 p.1 = 1 := h.2.2.2.2.1
lemma iterate_mem_trackOf {p : Plane × Plane} {m : ℕ}
    (hmv : ∀ k < m, ∃ q, LeftStep X ((stepL X)^[k] p) q) (k : ℕ) (hk : k ≤ m) (hm : 0 < m) :
    s(((stepL X)^[k] p).1, ((stepL X)^[k] p).2) ∈ trackOf X s(p.1, p.2) := by
  have h0 : s(p.1, p.2) ∈ rhombusEdges X := (stepL_spec (hmv 0 hm)).rhombusEdge
  induction k with
  | zero => exact mem_trackOf_self h0
  | succ k ih =>
    have ih := ih (by omega)
    have s := stepL_spec (hmv k (by omega))
    rw [Function.iterate_succ_apply']
    obtain ⟨hr, heq⟩ := mem_trackOf.1 ih
    refine mem_trackOf.2 ⟨?_, Relation.EqvGen.trans _ _ _ heq (Relation.EqvGen.rel _ _ s.opp)⟩
    obtain ⟨-, -, h1, h2⟩ := s.mem
    refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨_, ?_, rfl⟩, _,
      oppositeSides_symm s.opp⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨h1, h2⟩, by rw [dist_comm]; exact s.2.2.2.1⟩
lemma hopLen_le_srcLen {p : Plane × Plane} {m : ℕ}
    (hmv : ∀ k < m, ∃ q, LeftStep X ((stepL X)^[k] p) q) : m ≤ srcLen X s(p.1, p.2) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.zero_le _
  set R : ℕ → Finset Plane := fun k =>
    {((stepL X)^[k] p).1, ((stepL X)^[k] p).2, ((stepL X)^[k + 1] p).2, ((stepL X)^[k + 1] p).1}
  have hR : ∀ k < m, LeftStep X ((stepL X)^[k] p) ((stepL X)^[k + 1] p) := fun k hk => by
    rw [Function.iterate_succ_apply']; exact stepL_spec (hmv k hk)
  unfold srcLen trackLength
  have hinj : Set.InjOn R (Finset.range m : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    have hgt : ∀ k < m, ∀ z ∈ R k, det2 (p.2 - p.1) z = det2 (p.2 - p.1) ((stepL X)^[k] p).1 ∨
        det2 (p.2 - p.1) z = det2 (p.2 - p.1) ((stepL X)^[k + 1] p).1 := by
      intro k hk z hz
      have e1 : ((stepL X)^[k] p).2 = ((stepL X)^[k] p).1 + (p.2 - p.1) := by
        rw [← iterate_stepL_sub (X := X) p k]; abel
      have e2 : ((stepL X)^[k + 1] p).2 = ((stepL X)^[k + 1] p).1 + (p.2 - p.1) := by
        rw [← iterate_stepL_sub (X := X) p (k + 1)]; abel
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · left; rfl
      · left; rw [e1, det2_add_right_hop, det2_self', add_zero]
      · right; rw [e2, det2_add_right_hop, det2_self', add_zero]
      · right; rfl
    have hmv' : ∀ k < m, ∃ q, LeftStep X ((stepL X)^[k] p) q := hmv
    rcases lt_or_gt_of_ne hne with h | h
    · have hz : ((stepL X)^[i] p).1 ∈ R j := by rw [← hij]; simp [R]
      have a1 := det2_iterate_stepL_lt p h (fun k hk => hmv' k (by omega))
      have a2 := det2_iterate_stepL_lt p (Nat.lt_succ_self j) (fun k hk => hmv' k (by omega))
      rcases hgt j hj _ hz with e | e <;> linarith
    · have hz : ((stepL X)^[j] p).1 ∈ R i := by rw [hij]; simp [R]
      have a1 := det2_iterate_stepL_lt p h (fun k hk => hmv' k (by omega))
      have a2 := det2_iterate_stepL_lt p (Nat.lt_succ_self i) (fun k hk => hmv' k (by omega))
      rcases hgt i hi _ hz with e | e <;> linarith
  have hc := Finset.card_le_card_of_injOn (s := Finset.range m)
    (t := (rhombi X).filter (Crosses (trackOf X s(p.1, p.2)))) R (fun k hk => by
    have hk' : k < m := Finset.mem_range.1 hk
    refine Finset.mem_filter.2 ⟨(hR k hk').1, ?_⟩
    refine ⟨_, iterate_mem_trackOf hmv k hk'.le hm, fun x hx => ?_⟩
    rcases Sym2.mem_iff.1 hx with rfl | rfl <;> simp [R]) hinj
  rw [Finset.card_range] at hc
  exact hc
theorem dist_hopEnd_le {p : Plane × Plane} (hp : p ∈ X ×ˢ X) :
    dist (hopEnd X p).1 p.1 ≤ srcLen X s(p.1, p.2) := by
  obtain ⟨m, hm, hmv, -⟩ := exists_hopLen hp
  have hle := hopLen_le_srcLen hmv
  have hd : ∀ k ≤ m, dist ((stepL X)^[k] p).1 p.1 ≤ k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have ih := ih (by omega)
      rw [Function.iterate_succ_apply']
      have := (stepL_spec (hmv k (by omega))).dist
      calc dist (stepL X ((stepL X)^[k] p)).1 p.1
          ≤ dist (stepL X ((stepL X)^[k] p)).1 ((stepL X)^[k] p).1 +
            dist ((stepL X)^[k] p).1 p.1 := dist_triangle _ _ _
        _ ≤ 1 + k := by rw [this]; linarith
        _ = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [← hm]
  exact (hd m le_rfl).trans (by exact_mod_cast hle)
end
lemma initial_of_mem_unitHullSides {X : Finset Plane} {p : Plane × Plane}
    (hp : p ∈ unitHullSides X) : Initial X p := by
  rintro ⟨q, hq⟩
  obtain ⟨h1, -⟩ := Finset.mem_filter.1 hp
  obtain ⟨-, -, -, -, hl⟩ := Finset.mem_filter.1 h1
  obtain ⟨hq1, -, -, -⟩ := hq.mem
  have hdet := hq.2.2.2.2.2.2
  have hpar := hq.2.2.2.2.2.1
  have := hl q.1 hq1
  have e : q.1 - p.1 = -(p.1 - q.1) := by abel
  rw [hpar, e, det2_neg_right] at this
  linarith
end E99Hoop.SecOne
end
end
