import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part012
import Conjectures.Erdos.P99.Part029
import Conjectures.Erdos.P99.Part058
import Conjectures.Erdos.P99.Part082
import Conjectures.Erdos.P99.Part083
import Conjectures.Erdos.P99.Part084
import Conjectures.Erdos.P99.Part087
import Conjectures.Erdos.P99.Part088
import Conjectures.Erdos.P99.Part089
import Conjectures.Erdos.P99.Part097
import Conjectures.Erdos.P99.Part099
import Conjectures.Erdos.P99.Part101
import Conjectures.Erdos.P99.Part103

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

section -- E99Hoop.LargeCell.Profile
open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsSide IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT hullCentre)
open E99Hoop.SecOne
namespace E99Hoop.LargeC
variable (S : LexSeq)
theorem pf_plus (ω : ℝ) : e (ω + 2 * Real.pi / 3) = (-(1 / 2) : ℝ) • e ω + (√3 / 2) • J (e ω) := by
  have c3 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have s3 : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [← rot_e, rot, c3, s3]
theorem pf_minus (ω : ℝ) : e (ω - 2 * Real.pi / 3) = (-(1 / 2) : ℝ) • e ω - (√3 / 2) • J (e ω) := by
  have c3 : Real.cos (-(2 * Real.pi / 3)) = -(1 / 2) := by
    rw [Real.cos_neg, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have s3 : Real.sin (-(2 * Real.pi / 3)) = -(√3 / 2) := by
    rw [Real.sin_neg, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [sub_eq_add_neg ω, ← rot_e, rot, c3, s3, neg_smul (√3 / 2), ← sub_eq_add_neg]
theorem pf_coord {ω a b : ℝ} (h : EqOne S ω a b) :
    Tendsto (fun k => (S.R k)⁻¹ * (S.net k ω (cone a b) - (S.net k (ω + 2 * Real.pi / 3) (cone a b) +
      S.net k (ω - 2 * Real.pi / 3) (cone a b)) / 2)) U (nhds (Real.cos (b - ω) - Real.cos (a - ω))) ∧
    Tendsto (fun k => (S.R k)⁻¹ * (√3 / 2 * (S.net k (ω + 2 * Real.pi / 3) (cone a b) -
      S.net k (ω - 2 * Real.pi / 3) (cone a b)))) U (nhds (Real.sin (b - ω) - Real.sin (a - ω))) := by
  have hc : ‖e ω‖ = 1 := norm_e ω
  have hcc : inner ℝ (e ω) (e ω) = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hc]; norm_num
  have hcJ : cross (e ω) (J (e ω)) = 1 := by rw [← hcc, inner_eq]; simp [cross]
  have h1 := ((continuous_inner_right (e ω)).tendsto _).comp h
  have h2 := ((continuous_cross_right (e ω)).tendsto _).comp h
  have e1 : inner ℝ (e ω) (e b - e a) = Real.cos (b - ω) - Real.cos (a - ω) := by
    rw [inner_sub_right, inner_e_e, inner_e_e, ← Real.cos_neg, ← Real.cos_neg (ω - a), neg_sub, neg_sub]
  have e2 : cross (e ω) (e b - e a) = Real.sin (b - ω) - Real.sin (a - ω) := by
    rw [← inner_J_left, inner_sub_right, inner_J_left, inner_J_left, cross_e_e, cross_e_e]
  rw [e1] at h1
  rw [e2] at h2
  constructor
  · refine h1.congr fun k => ?_
    simp only [Function.comp, pf_plus, pf_minus, real_inner_smul_right, inner_add_right, inner_sub_right, inner_J_self, hcc]
    ring
  · refine h2.congr fun k => ?_
    simp only [Function.comp, pf_plus, pf_minus, ← inner_J_left, real_inner_smul_right, inner_add_right, inner_sub_right]
    simp only [inner_J_left, cross_self, hcJ]
    ring
theorem pf_case1 {ω a b s : ℝ} (hs : s = 1 ∨ s = -1) (h : EqOne S ω a b) (h' : EqTwo S ω a b s (-s) (-s)) :
    Tendsto (fun k => (S.R k)⁻¹ * S.net k ω (cone a b)) U (nhds (2 * (Real.cos (b - ω) - Real.cos (a - ω)))) := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h2 := ((pf_coord S h).1.const_mul 2).sub (h'.const_mul s)
  rw [mul_zero, sub_zero] at h2
  refine h2.congr fun k => ?_
  linear_combination (-(S.R k)⁻¹ * (S.net k ω (cone a b) - S.net k (ω + 2 * Real.pi / 3) (cone a b) -
    S.net k (ω - 2 * Real.pi / 3) (cone a b))) * hs2
theorem pf_case2 {ω a b s : ℝ} (hs : s = 1 ∨ s = -1) (h : EqOne S ω a b) (h' : EqTwo S ω a b s (-s) s) :
    Tendsto (fun k => (S.R k)⁻¹ * S.net k ω (cone a b)) U (nhds (2 / √3 * (Real.sin (b - ω) - Real.sin (a - ω)))) := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h3 : 2 / √3 * (√3 / 2) = 1 := by field_simp
  have h2 := ((pf_coord S h).2.const_mul (2 / √3)).add (h'.const_mul s)
  rw [mul_zero, add_zero] at h2
  refine h2.congr fun k => ?_
  linear_combination ((S.R k)⁻¹ * (S.net k ω (cone a b) - S.net k (ω + 2 * Real.pi / 3) (cone a b) +
    S.net k (ω - 2 * Real.pi / 3) (cone a b))) * hs2 +
    ((S.R k)⁻¹ * (S.net k (ω + 2 * Real.pi / 3) (cone a b) - S.net k (ω - 2 * Real.pi / 3) (cone a b))) * h3
theorem pf_case3 {ω a b s : ℝ} (hs : s = 1 ∨ s = -1) (h : EqOne S ω a b) (h' : EqTwo S ω a b s s (-s)) :
    Tendsto (fun k => (S.R k)⁻¹ * S.net k ω (cone a b)) U (nhds (-(2 / √3 * (Real.sin (b - ω) - Real.sin (a - ω))))) := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h3 : 2 / √3 * (√3 / 2) = 1 := by field_simp
  have h2 := ((pf_coord S h).2.const_mul (2 / √3)).neg.add (h'.const_mul s)
  rw [mul_zero, add_zero] at h2
  refine h2.congr fun k => ?_
  linear_combination ((S.R k)⁻¹ * (S.net k ω (cone a b) + S.net k (ω + 2 * Real.pi / 3) (cone a b) -
    S.net k (ω - 2 * Real.pi / 3) (cone a b))) * hs2 -
    ((S.R k)⁻¹ * (S.net k (ω + 2 * Real.pi / 3) (cone a b) - S.net k (ω - 2 * Real.pi / 3) (cone a b))) * h3
theorem pf_ind_add {a b c : ℝ} (hab : a < b) (hbc : b < c) (hac : c ≤ a + Real.pi / 2) (y : R2d) :
    ind (cone a c) y = ind (cone a b) y + ind (cone b c) y := by
  have hpi := Real.pi_pos
  have p1 : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have p2 : 0 < Real.sin (c - b) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have p3 : 0 < Real.sin (c - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have key : Real.sin (b - a) * cross y (e c) = Real.sin (c - a) * cross y (e b) + Real.sin (c - b) * cross (e a) y := by
    simp only [Real.sin_sub, cross, e_zero_coord, e_one_coord]
    ring
  have hsw : cross (e b) y = -cross y (e b) := cross_swap y (e b)
  have m1 : (y ∈ cone a c) = (0 ≤ cross (e a) y ∧ 0 < cross y (e c)) := rfl
  have m2 : (y ∈ cone a b) = (0 ≤ cross (e a) y ∧ 0 < cross y (e b)) := rfl
  have m3 : (y ∈ cone b c) = (0 ≤ cross (e b) y ∧ 0 < cross y (e c)) := rfl
  rw [ind_eq, ind_eq, ind_eq, m1, m2, m3, hsw]
  rcases lt_or_ge 0 (cross y (e b)) with h1 | h1
  · rw [spI_false (P := 0 ≤ -cross y (e b) ∧ _) (fun h => by linarith [h.1]), add_zero]
    by_cases h2 : 0 ≤ cross (e a) y
    · have h3 : 0 < cross y (e c) := by
        by_contra h4
        push Not at h4
        nlinarith [mul_pos p3 h1, mul_nonneg p2.le h2, mul_nonneg p1.le (neg_nonneg.2 h4)]
      rw [spI_true ⟨h2, h3⟩, spI_true ⟨h2, h1⟩]
    · rw [spI_false (fun h => h2 h.1), spI_false (fun h => h2 h.1)]
  · rw [spI_false (P := 0 ≤ cross (e a) y ∧ 0 < cross y (e b)) (fun h => by linarith [h.2]), zero_add]
    by_cases h2 : 0 < cross y (e c)
    · have h3 : 0 ≤ cross (e a) y := by
        by_contra h4
        push Not at h4
        nlinarith [mul_pos p1 h2, mul_nonneg p3.le (neg_nonneg.2 h1), mul_pos p2 (neg_pos.2 h4)]
      rw [spI_true ⟨h3, h2⟩, spI_true ⟨by linarith, h2⟩]
    · rw [spI_false (fun h => h2 h.2), spI_false (fun h => h2 h.2)]
theorem pf_net_add (k : ℕ) (ω : ℝ) {a b c : ℝ} (hab : a < b) (hbc : b < c) (hac : c ≤ a + Real.pi / 2) :
    S.net k ω (cone a c) = S.net k ω (cone a b) + S.net k ω (cone b c) := by
  unfold LexSeq.net
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pf_ind_add hab hbc hac, pf_ind_add hab hbc hac]
  ring
theorem pf_net_close {ω : ℝ} {K K' : Set R2d} (h : ∀ w > 0, ∃ z : R2d, ‖z‖ = 1 ∧ ∃ τ > 0, ∀ y, ¬ ‖y‖ ≤ 1 - τ → ‖y‖ ≤ 1 + τ →
      ¬ (y ∈ K ↔ y ∈ K') → ‖y - z‖ ≤ w) :
    Tendsto (fun k => (S.R k)⁻¹ * (S.net k ω K - S.net k ω K')) U (nhds 0) := by
  refine LexSeq.Negl.tendsto (S := S) fun ε hε => ?_
  obtain ⟨z, hz1, τ, hτ, hzτ⟩ := h (ε / 800) (by positivity)
  have hr : 1 - τ < 1 := by linarith
  filter_upwards [S.pl_st_le hτ, S.inner_start hr (ε / 4) (by positivity), S.inner_end hr (ε / 4) (by positivity),
    S.ball_start hz1 (w := ε / 800) (by positivity), S.ball_end hz1 (w := ε / 800) (by positivity)] with k e4 e5 e6 e7 e8
  have key : ∀ y : R2d, ‖y‖ ≤ 1 + τ → |ind K y - ind K' y| ≤ spI (‖y‖ ≤ 1 - τ) + spI (‖y - z‖ ≤ ε / 800) := by
    intro y hy
    have n1 := spI_nonneg (‖y‖ ≤ 1 - τ)
    have n2 := spI_nonneg (‖y - z‖ ≤ ε / 800)
    have h1 : ∀ P P' : Prop, |spI P - spI P'| ≤ 1 := by
      intro P P'
      unfold spI
      split_ifs <;> norm_num
    rw [ind_eq, ind_eq]
    by_cases h2 : ‖y‖ ≤ 1 - τ
    · rw [spI_true h2]
      linarith [h1 (y ∈ K) (y ∈ K')]
    · by_cases h3 : y ∈ K ↔ y ∈ K'
      · simp only [h3, sub_self, abs_zero]
        linarith
      · rw [spI_true (hzτ y h2 hy h3)]
        linarith [h1 (y ∈ K) (y ∈ K')]
  unfold LexSeq.net
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsub : S.fam k ω ⊆ S.st k := Finset.filter_subset _ _
  calc _ ≤ ∑ p ∈ S.fam k ω, ((spI (‖S.pl k p‖ ≤ 1 - τ) + spI (‖S.pl k p - z‖ ≤ ε / 800)) +
        (spI (‖S.pl k (S.fin k p)‖ ≤ 1 - τ) + spI (‖S.pl k (S.fin k p) - z‖ ≤ ε / 800))) := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨h1, h2⟩ := e4 p (hsub hp)
        have k1 := key _ h1
        have k2 := key _ h2
        rw [abs_le] at k1 k2 ⊢
        constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
    _ ≤ ∑ p ∈ S.st k, ((spI (‖S.pl k p‖ ≤ 1 - τ) + spI (‖S.pl k p - z‖ ≤ ε / 800)) +
        (spI (‖S.pl k (S.fin k p)‖ ≤ 1 - τ) + spI (‖S.pl k (S.fin k p) - z‖ ≤ ε / 800))) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => add_nonneg (add_nonneg (spI_nonneg _) (spI_nonneg _))
          (add_nonneg (spI_nonneg _) (spI_nonneg _)))
    _ ≤ ε * S.R k := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_spI, sum_spI, sum_spI, sum_spI]
        linarith
theorem pf_aux {u h x r t : ℝ} (hu : 0 ≤ u) (hr : 0 < r) (hrx : r ^ 2 = 1 - x ^ 2) (hx : x ≤ 0) (h1 : u ^ 2 + h ^ 2 ≤ 1 + t)
    (h2 : 1 - t ≤ u ^ 2 + h ^ 2) (hd : (h ≤ x ∧ u * x ≤ h * r) ∨ (x ≤ h ∧ h * r ≤ u * x)) : (h - x) ^ 2 ≤ t := by
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have hx0 := sq_nonneg x
  have ht : 0 ≤ t := by linarith
  have hux : u * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu hx
  have e1 : (h * r) ^ 2 = h ^ 2 - h ^ 2 * x ^ 2 := by rw [mul_pow, hrx]; ring
  have e2 : (u * x) ^ 2 = (u ^ 2 + h ^ 2) * x ^ 2 - h ^ 2 * x ^ 2 := by ring
  rcases hd with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have h5 : h ≤ 0 := h3.trans hx
    have h6 : h * r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h5 hr.le
    have h7 : (h * r) ^ 2 ≤ (u * x) ^ 2 := by nlinarith only [h4, h6, hux]
    have h8 : (u ^ 2 + h ^ 2) * x ^ 2 ≤ (1 + t) * x ^ 2 := mul_le_mul_of_nonneg_right h1 hx0
    have h9 : t * x ^ 2 ≤ t := mul_le_of_le_one_right ht hx2
    have h10 : (h - x) ^ 2 = h ^ 2 - x ^ 2 - 2 * ((-x) * (x - h)) := by ring
    have h11 := mul_nonneg (neg_nonneg.2 hx) (sub_nonneg.2 h3)
    linarith
  · have h5 : h ≤ 0 := by
      by_contra hc
      push Not at hc
      linarith [mul_pos hc hr]
    have h7 : (u * x) ^ 2 ≤ (h * r) ^ 2 := by nlinarith only [h4, hux]
    have h8 : (1 - t) * x ^ 2 ≤ (u ^ 2 + h ^ 2) * x ^ 2 := mul_le_mul_of_nonneg_right h2 hx0
    have h9 : t * x ^ 2 ≤ t := mul_le_of_le_one_right ht hx2
    have h10 : (h - x) ^ 2 = x ^ 2 - h ^ 2 - 2 * ((-h) * (h - x)) := by ring
    have h11 := mul_nonneg (neg_nonneg.2 h5) (sub_nonneg.2 h3)
    linarith
theorem pf_close {ω x s : ℝ} (hs : s = 1 ∨ s = -1) (h0 : -1 < x) (h1 : x ≤ 0) {K K' : Set R2d}
    (hK : ∀ y, ¬ (y ∈ K ↔ y ∈ K') → 0 ≤ s * inner ℝ (e ω) y ∧
      ((cross (e ω) y ≤ x ∧ s * inner ℝ (e ω) y * x ≤ cross (e ω) y * √(1 - x ^ 2)) ∨
       (x ≤ cross (e ω) y ∧ cross (e ω) y * √(1 - x ^ 2) ≤ s * inner ℝ (e ω) y * x))) :
    ∀ w > 0, ∃ z : R2d, ‖z‖ = 1 ∧ ∃ τ > 0, ∀ y, ¬ ‖y‖ ≤ 1 - τ → ‖y‖ ≤ 1 + τ → ¬ (y ∈ K ↔ y ∈ K') → ‖y - z‖ ≤ w := by
  intro w hw
  obtain ⟨z, hz, τ, hτ, H⟩ := sp_side_point ω hs h0 h1 hw
  have hx2 : 0 < 1 - x ^ 2 := by nlinarith
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have t0 : 0 < min (min 1 τ) (τ ^ 2 / 3) := by positivity
  refine ⟨z, hz, min (min 1 τ) (τ ^ 2 / 3), t0, fun y h2 h3 h4 => ?_⟩
  have t1 : min (min 1 τ) (τ ^ 2 / 3) ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have t2 : min (min 1 τ) (τ ^ 2 / 3) ≤ τ := (min_le_left _ _).trans (min_le_right _ _)
  have t3 : min (min 1 τ) (τ ^ 2 / 3) ≤ τ ^ 2 / 3 := min_le_right _ _
  set τ' := min (min 1 τ) (τ ^ 2 / 3)
  push Not at h2
  obtain ⟨h5, h6⟩ := hK y h4
  have hn := norm_nonneg y
  have b1 : ‖y‖ ^ 2 ≤ 1 + 3 * τ' := by
    have : ‖y‖ ^ 2 ≤ (1 + τ') ^ 2 := pow_le_pow_left₀ hn h3 2
    nlinarith only [this, t0, t1]
  have b2 : 1 - 3 * τ' ≤ ‖y‖ ^ 2 := by
    have : (1 - τ') ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (by linarith) h2.le 2
    nlinarith only [this, t0, t1]
  have b3 : ‖y‖ ^ 2 = (s * inner ℝ (e ω) y) ^ 2 + cross (e ω) y ^ 2 := by
    rw [mul_pow, hs2, one_mul]; exact sp_norm_sq (norm_e ω) y
  rw [b3] at b1 b2
  have b4 := pf_aux h5 (Real.sqrt_pos.2 hx2) (Real.sq_sqrt hx2.le) h1 b1 b2 h6
  exact H y h5 (abs_le_of_sq_le_sq (by linarith) hτ.le) (by push Not; linarith) (by linarith)
theorem pf_neg {t : ℝ} (h : 0 < Real.cos (t - Real.pi)) : 0 < -1 * Real.cos t := by
  rw [Real.cos_sub_pi] at h; linarith
theorem pf_neg' {t : ℝ} (h : 0 < Real.cos (t + Real.pi)) : 0 < -1 * Real.cos t := by
  rw [Real.cos_add_pi] at h; linarith
theorem pf_cos {t : ℝ} (h1 : -(Real.pi / 2) < t) (h2 : t < Real.pi / 2) : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
variable {S} in
theorem pf_right {ω : ℝ} (h1 : ∀ a b : ℝ, a < b → b ≤ a + Real.pi / 2 → EqOne S ω a b)
    (h2 : ∀ a b s₀ s₁ s₂ : ℝ, a < b → b ≤ a + Real.pi / 2 → (s₀ = 1 ∨ s₀ = -1) → (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
      (∀ θ ∈ Set.Ioo a b, 0 < s₀ * Real.cos (θ - ω) ∧ 0 < s₁ * Real.cos (θ - (ω + 2 * Real.pi / 3)) ∧
      0 < s₂ * Real.cos (θ - (ω - 2 * Real.pi / 3))) → EqTwo S ω a b s₀ s₁ s₂) {φ : ℝ} (hφ : -(Real.pi / 2) < φ) (hφ0 : φ ≤ 0) :
    Tendsto (fun k => (S.R k)⁻¹ * S.net k ω (cone (ω - Real.pi / 2) (ω + φ))) U (nhds (prof (Real.sin φ))) := by
  have hpi := Real.pi_pos
  have hs6 : Real.sin (-(Real.pi / 6)) = -(1 / 2) := by rw [Real.sin_neg, Real.sin_pi_div_six]
  have hc6 : Real.cos (-(Real.pi / 6)) = √3 / 2 := by rw [Real.cos_neg, Real.cos_pi_div_six]
  have low : ∀ ψ, -(Real.pi / 2) < ψ → ψ ≤ -(Real.pi / 6) →
      Tendsto (fun k => (S.R k)⁻¹ * S.net k ω (cone (ω - Real.pi / 2) (ω + ψ))) U (nhds (2 / √3 * (1 + Real.sin ψ))) := by
    intro ψ g1 g2
    have := pf_case2 S (Or.inl rfl) (h1 (ω - Real.pi / 2) (ω + ψ) (by linarith) (by linarith))
      (h2 (ω - Real.pi / 2) (ω + ψ) 1 (-1) 1 (by linarith) (by linarith) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (fun θ hθ => by
        obtain ⟨g3, g4⟩ := hθ
        refine ⟨?_, pf_neg' (pf_cos (by linarith) (by linarith)), ?_⟩
        · rw [one_mul]; exact pf_cos (by linarith) (by linarith)
        · rw [one_mul]; exact pf_cos (by linarith) (by linarith)))
    rwa [show ω + ψ - ω = ψ by ring, show ω - Real.pi / 2 - ω = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two,
      sub_neg_eq_add, add_comm (Real.sin ψ)] at this
  rcases le_or_gt φ (-(Real.pi / 6)) with h3 | h3
  · have h4 : Real.sin φ ≤ -(1 / 2) := by
      rw [← hs6]; exact Real.sin_le_sin_of_le_of_le_pi_div_two hφ.le (by linarith) h3
    rw [prof, if_pos h4]
    exact low φ hφ h3
  · have h4 : ¬ Real.sin φ ≤ -(1 / 2) := by
      rw [← hs6, not_le]; exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) h3
    have h5 := low (-(Real.pi / 6)) (by linarith) le_rfl
    have h6 := pf_case1 S (Or.inl rfl) (h1 (ω + -(Real.pi / 6)) (ω + φ) (by linarith) (by linarith))
      (h2 (ω + -(Real.pi / 6)) (ω + φ) 1 (-1) (-1) (by linarith) (by linarith) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (fun θ hθ => by
        obtain ⟨g3, g4⟩ := hθ
        refine ⟨?_, pf_neg' (pf_cos (by linarith) (by linarith)), pf_neg (pf_cos (by linarith) (by linarith))⟩
        rw [one_mul]; exact pf_cos (by linarith) (by linarith)))
    have h7 := h5.add h6
    have e1 : 2 / √3 * (1 + Real.sin (-(Real.pi / 6))) + 2 * (Real.cos (ω + φ - ω) - Real.cos (ω + -(Real.pi / 6) - ω)) = prof (Real.sin φ) := by
      rw [prof, if_neg h4, show ω + φ - ω = φ by ring, show ω + -(Real.pi / 6) - ω = -(Real.pi / 6) by ring, hs6, hc6,
        ← Real.cos_eq_sqrt_one_sub_sin_sq hφ.le (by linarith)]
      have : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      field_simp
      linarith
    rw [e1] at h7
    refine h7.congr fun k => ?_
    rw [pf_net_add S k ω (a := ω - Real.pi / 2) (b := ω + -(Real.pi / 6)) (c := ω + φ) (by linarith) (by linarith) (by linarith)]
    ring
variable {S} in
theorem pf_left {ω : ℝ} (h1 : ∀ a b : ℝ, a < b → b ≤ a + Real.pi / 2 → EqOne S ω a b)
    (h2 : ∀ a b s₀ s₁ s₂ : ℝ, a < b → b ≤ a + Real.pi / 2 → (s₀ = 1 ∨ s₀ = -1) → (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
      (∀ θ ∈ Set.Ioo a b, 0 < s₀ * Real.cos (θ - ω) ∧ 0 < s₁ * Real.cos (θ - (ω + 2 * Real.pi / 3)) ∧
      0 < s₂ * Real.cos (θ - (ω - 2 * Real.pi / 3))) → EqTwo S ω a b s₀ s₁ s₂) {φ : ℝ} (hφ : -(Real.pi / 2) < φ) (hφ0 : φ ≤ 0) :
    Tendsto (fun k => (S.R k)⁻¹ * S.net k ω (cone (ω + (Real.pi - φ)) (ω + 3 * Real.pi / 2))) U (nhds (prof (Real.sin φ))) := by
  have hpi := Real.pi_pos
  have hs6 : Real.sin (-(Real.pi / 6)) = -(1 / 2) := by rw [Real.sin_neg, Real.sin_pi_div_six]
  have hc6 : Real.cos (-(Real.pi / 6)) = √3 / 2 := by rw [Real.cos_neg, Real.cos_pi_div_six]
  have h32 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have pos2 : ∀ {t : ℝ}, 0 < Real.cos (t - 2 * Real.pi) → 0 < 1 * Real.cos t := fun h => by
    rwa [Real.cos_sub_two_pi, ← one_mul (Real.cos _)] at h
  have low : ∀ ψ, -(Real.pi / 2) < ψ → ψ ≤ -(Real.pi / 6) →
      Tendsto (fun k => (S.R k)⁻¹ * S.net k ω (cone (ω + (Real.pi - ψ)) (ω + 3 * Real.pi / 2))) U (nhds (2 / √3 * (1 + Real.sin ψ))) := by
    intro ψ g1 g2
    have := pf_case3 S (Or.inr rfl) (h1 (ω + (Real.pi - ψ)) (ω + 3 * Real.pi / 2) (by linarith) (by linarith))
      (by
        rw [neg_neg]
        exact h2 (ω + (Real.pi - ψ)) (ω + 3 * Real.pi / 2) (-1) (-1) 1 (by linarith) (by linarith) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (fun θ hθ => by
          obtain ⟨g3, g4⟩ := hθ
          exact ⟨pf_neg (pf_cos (by linarith) (by linarith)), pf_neg (pf_cos (by linarith) (by linarith)),
            pos2 (pf_cos (by linarith) (by linarith))⟩))
    rwa [show ω + (Real.pi - ψ) - ω = Real.pi - ψ by ring, show ω + 3 * Real.pi / 2 - ω = 3 * Real.pi / 2 by ring, h32, Real.sin_pi_sub,
      ← mul_neg, show -(-1 - Real.sin ψ) = 1 + Real.sin ψ by ring] at this
  rcases le_or_gt φ (-(Real.pi / 6)) with h3 | h3
  · have h4 : Real.sin φ ≤ -(1 / 2) := by
      rw [← hs6]; exact Real.sin_le_sin_of_le_of_le_pi_div_two hφ.le (by linarith) h3
    rw [prof, if_pos h4]
    exact low φ hφ h3
  · have h4 : ¬ Real.sin φ ≤ -(1 / 2) := by
      rw [← hs6, not_le]; exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) h3
    have h5 := low (-(Real.pi / 6)) (by linarith) le_rfl
    have h6 := pf_case1 S (Or.inr rfl) (h1 (ω + (Real.pi - φ)) (ω + (Real.pi - -(Real.pi / 6))) (by linarith) (by linarith))
      (by
        rw [neg_neg]
        exact h2 (ω + (Real.pi - φ)) (ω + (Real.pi - -(Real.pi / 6))) (-1) 1 1 (by linarith) (by linarith) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (fun θ hθ => by
          obtain ⟨g3, g4⟩ := hθ
          refine ⟨pf_neg (pf_cos (by linarith) (by linarith)), ?_, pos2 (pf_cos (by linarith) (by linarith))⟩
          rw [one_mul]; exact pf_cos (by linarith) (by linarith)))
    have h7 := h6.add h5
    have e1 : 2 * (Real.cos (ω + (Real.pi - -(Real.pi / 6)) - ω) - Real.cos (ω + (Real.pi - φ) - ω)) + 2 / √3 * (1 + Real.sin (-(Real.pi / 6))) =
        prof (Real.sin φ) := by
      rw [prof, if_neg h4, show ω + (Real.pi - φ) - ω = Real.pi - φ by ring,
        show ω + (Real.pi - -(Real.pi / 6)) - ω = Real.pi - -(Real.pi / 6) by ring, Real.cos_pi_sub, Real.cos_pi_sub, hs6, hc6,
        ← Real.cos_eq_sqrt_one_sub_sin_sq hφ.le (by linarith)]
      have : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      field_simp
      linarith
    rw [e1] at h7
    refine h7.congr fun k => ?_
    rw [pf_net_add S k ω (a := ω + (Real.pi - φ)) (b := ω + (Real.pi - -(Real.pi / 6))) (c := ω + 3 * Real.pi / 2) (by linarith) (by linarith) (by linarith)]
    ring
theorem hasProfile {ω : ℝ} (h1 : ∀ a b : ℝ, a < b → b ≤ a + Real.pi / 2 → EqOne S ω a b)
    (h2 : ∀ a b s₀ s₁ s₂ : ℝ, a < b → b ≤ a + Real.pi / 2 → (s₀ = 1 ∨ s₀ = -1) → (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
      (∀ θ ∈ Set.Ioo a b, 0 < s₀ * Real.cos (θ - ω) ∧ 0 < s₁ * Real.cos (θ - (ω + 2 * Real.pi / 3)) ∧
      0 < s₂ * Real.cos (θ - (ω - 2 * Real.pi / 3))) → EqTwo S ω a b s₀ s₁ s₂) : HasProfile S ω := by
  intro x hx0 hx1
  have hφ : -(Real.pi / 2) < Real.arcsin x := Real.neg_pi_div_two_lt_arcsin.2 hx0
  have hφ0 : Real.arcsin x ≤ 0 := Real.arcsin_nonpos.2 hx1
  have hsin : Real.sin (Real.arcsin x) = x := Real.sin_arcsin hx0.le (by linarith)
  have hcos : Real.cos (Real.arcsin x) = √(1 - x ^ 2) := Real.cos_arcsin x
  have ec : ∀ (t : ℝ) (y : R2d), cross y (e (ω + t)) = inner ℝ (e ω) y * Real.sin t - cross (e ω) y * Real.cos t := by
    intro t y
    have h : Real.sin ω ^ 2 + Real.cos ω ^ 2 = 1 := Real.sin_sq_add_cos_sq ω
    simp only [cross, inner_eq, e_zero_coord, e_one_coord, Real.sin_add, Real.cos_add]
    ring
  have ec' : ∀ (t : ℝ) (y : R2d), cross (e (ω + t)) y = cross (e ω) y * Real.cos t - inner ℝ (e ω) y * Real.sin t := by
    intro t y
    rw [cross_swap y, ec]
    ring
  have hL := pf_left h1 h2 hφ hφ0
  have hR := pf_right h1 h2 hφ hφ0
  rw [hsin] at hL hR
  constructor
  · have hd := pf_net_close S (ω := ω) (K := lowL ω x) (K' := cone (ω + (Real.pi - Real.arcsin x)) (ω + 3 * Real.pi / 2))
      (pf_close (ω := ω) (s := -1) (Or.inr rfl) hx0 hx1 (fun y hy => by
        have m1 : (y ∈ lowL ω x) = (inner ℝ (e ω) y < 0 ∧ cross (e ω) y ≤ x) := rfl
        have m2 : (y ∈ cone (ω + (Real.pi - Real.arcsin x)) (ω + 3 * Real.pi / 2)) =
          (0 ≤ cross (e (ω + (Real.pi - Real.arcsin x))) y ∧ 0 < cross y (e (ω + 3 * Real.pi / 2))) := rfl
        have s1 : Real.sin (3 * Real.pi / 2) = -1 := by
          rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
        have s2 : Real.cos (3 * Real.pi / 2) = 0 := by
          rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
        rw [m1, m2, show ω + 3 * Real.pi / 2 = ω + (3 * Real.pi / 2) by ring, ec, ec', s1, s2, Real.sin_pi_sub, Real.cos_pi_sub,
          hsin, hcos] at hy
        by_cases g1 : inner ℝ (e ω) y < 0
        · refine ⟨by linarith, ?_⟩
          rcases le_or_gt (cross (e ω) y) x with g2 | g2
          · left
            refine ⟨g2, ?_⟩
            by_contra g3
            push Not at g3
            exact hy ⟨fun _ => ⟨by linarith, by linarith⟩, fun _ => ⟨g1, g2⟩⟩
          · right
            refine ⟨g2.le, ?_⟩
            by_contra g3
            push Not at g3
            exact hy ⟨fun h => absurd h.2 (not_le.2 g2), fun h => by linarith [h.1]⟩
        · exact absurd ⟨fun h => absurd h.1 g1, fun h => absurd (by linarith [h.2]) g1⟩ hy))
    have := hL.add hd
    rw [add_zero] at this
    exact this.congr fun k => by ring
  · have hd := pf_net_close S (ω := ω) (K := lowR ω x) (K' := cone (ω - Real.pi / 2) (ω + Real.arcsin x))
      (pf_close (ω := ω) (s := 1) (Or.inl rfl) hx0 hx1 (fun y hy => by
        have m1 : (y ∈ lowR ω x) = (0 ≤ inner ℝ (e ω) y ∧ cross (e ω) y ≤ x) := rfl
        have m2 : (y ∈ cone (ω - Real.pi / 2) (ω + Real.arcsin x)) =
          (0 ≤ cross (e (ω - Real.pi / 2)) y ∧ 0 < cross y (e (ω + Real.arcsin x))) := rfl
        rw [m1, m2, sub_eq_add_neg ω, ec, ec', Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two,
          hsin, hcos] at hy
        by_cases g1 : 0 ≤ inner ℝ (e ω) y
        · refine ⟨by linarith, ?_⟩
          rcases le_or_gt (cross (e ω) y) x with g2 | g2
          · left
            refine ⟨g2, ?_⟩
            by_contra g3
            push Not at g3
            exact hy ⟨fun _ => ⟨by linarith, by linarith⟩, fun _ => ⟨g1, g2⟩⟩
          · right
            refine ⟨g2.le, ?_⟩
            by_contra g3
            push Not at g3
            exact hy ⟨fun h => absurd h.2 (not_le.2 g2), fun h => by linarith [h.2]⟩
        · exact absurd ⟨fun h => absurd h.1 g1, fun h => absurd (by linarith [h.1]) g1⟩ hy))
    have := hR.add hd
    rw [add_zero] at this
    exact this.congr fun k => by ring
end E99Hoop.LargeC
end

section -- E99Hoop.LargeCell.Phase
open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsLexMinimalOptimum core edgesT)
open E99Hoop.SecOne
namespace E99Hoop.LargeC
noncomputable section
variable (S : LexSeq)
open LexSeq
theorem ph_one (hF : ShortSides S) (hS : SmallCells S) : ∃ p : ℂ, ‖p‖ = 1 ∧ ∀ r < 1, ∀ η > 0,
    S.Negl2 (fun k => (((S.rh k).filter (fun Q => S.phIn k 0 r Q ∧ S.phFar k p η Q)).card : ℝ)) := by
  obtain ⟨p, hp, h⟩ := ph_disk S hF hS (r := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨p, hp, fun r hr η hη => ?_⟩
  have hr' : max r (1 / 2) < 1 := max_lt hr (by norm_num)
  obtain ⟨q, hq, h'⟩ := ph_disk S hF hS (r := max r (1 / 2)) (by positivity) hr'
  have hpq : p = q := by
    by_contra hne
    have hd : 0 < ‖p - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    refine ph_fill_not S hF hS (x := 0) (s := 1 / 2) (by norm_num) (by norm_num) ?_
    refine ((h (‖p - q‖ / 3) (by positivity)).add (h' (‖p - q‖ / 3) (by positivity))).mono (Eventually.of_forall fun k => ?_)
    have hsub : (S.rh k).filter (S.phIn k 0 (1 / 2)) ⊆
        (S.rh k).filter (fun Q => S.phIn k 0 (1 / 2) Q ∧ S.phFar k p (‖p - q‖ / 3) Q) ∪
        (S.rh k).filter (fun Q => S.phIn k 0 (max r (1 / 2)) Q ∧ S.phFar k q (‖p - q‖ / 3) Q) := by
      intro Q hQ
      obtain ⟨hQ1, hQ2⟩ := Finset.mem_filter.1 hQ
      obtain ⟨s, hs, hsQ⟩ := ph_exists_on_st S k hQ1
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h1 : ‖p - q‖ / 3 < ‖phDir s - p‖
      · exact Or.inl ⟨hQ1, hQ2, s, hs, hsQ, h1⟩
      · refine Or.inr ⟨hQ1, fun v hv => (hQ2 v hv).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (S.R_pos k).le),
          s, hs, hsQ, ?_⟩
        have h2 : ‖p - q‖ ≤ ‖phDir s - p‖ + ‖phDir s - q‖ := by
          rw [norm_sub_rev (phDir s) p]
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        push Not at h1
        linarith
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  subst hpq
  refine (h' η hη).mono (Eventually.of_forall fun k => Nat.cast_le.2 (Finset.card_le_card (fun Q hQ => ?_)))
  obtain ⟨hQ1, hQ2, hQ3⟩ := Finset.mem_filter.1 hQ
  exact Finset.mem_filter.2 ⟨hQ1, fun v hv => (hQ2 v hv).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (S.R_pos k).le), hQ3⟩
theorem ph_ring (hF : ShortSides S) (hS : SmallCells S) {ε : ℝ} (hε : 0 < ε) : ∃ r < 1, ∀ᶠ k in U,
    (((S.rh k).filter (fun Q => ¬ S.phIn k 0 r Q)).card : ℝ) ≤ ε * S.R k ^ 2 := by
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_four
  set t : ℝ := min (ε / 100) (1 / 4) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ ε / 100 := min_le_left _ _
  have ht2 : t ≤ 1 / 4 := min_le_right _ _
  refine ⟨1 - t, by linarith, ?_⟩
  have h1 := ph_fill S hF hS (x := 0) (s := 1 - 2 * t) (ε := t) (by linarith) (by rw [norm_zero]; linarith) ht0
  filter_upwards [h1, ph_total_le S ht0] with k h1 h2
  rw [show 1 - 2 * t + t = 1 - t by ring] at h1
  have hR := S.R_pos k
  have h3 := Finset.sum_filter_add_sum_filter_not (S.rh k) (S.phIn k 0 (1 - t)) rhombusArea
  have h4 : (((S.rh k).filter (fun Q => ¬ S.phIn k 0 (1 - t) Q)).card : ℝ) * (1 / 2) ≤
      ∑ Q ∈ (S.rh k).filter (fun Q => ¬ S.phIn k 0 (1 - t) Q), rhombusArea Q := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ (fun Q hQ => ?_)
    have h5 := (ph_area_bounds S k (Finset.mem_filter.1 hQ).1).1
    have h6 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
    linarith
  have h7 : (Real.pi + t) * S.R k ^ 2 - (Real.pi * (1 - 2 * t) ^ 2 - t) * S.R k ^ 2 ≤ (18 * t) * S.R k ^ 2 := by
    rw [← sub_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have i1 : 0 ≤ t * (4 - Real.pi) := mul_nonneg ht0.le (by linarith)
    have i2 : 0 ≤ Real.pi * t ^ 2 := by positivity
    linarith [show Real.pi + t - (Real.pi * (1 - 2 * t) ^ 2 - t) = 18 * t - 4 * (t * (4 - Real.pi)) - 4 * (Real.pi * t ^ 2) by ring]
  have h8 : 36 * t * S.R k ^ 2 ≤ ε * S.R k ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith
theorem exists_phase (hF : ShortSides S) (hS : SmallCells S) : ∃ ω, IsPhase S ω := by
  obtain ⟨p, hp, hone⟩ := ph_one S hF hS
  obtain ⟨ω, rfl⟩ := ph_exists_angle hp
  refine ⟨ω, fun θ hθ c hc ε hε => ?_⟩
  obtain ⟨r, hr, hring⟩ := ph_ring S hF hS (ε := c * ε / 32) (by positivity)
  filter_upwards [hring, hone r hr (θ ^ 6 / 2) (by positivity) (c * ε / 32) (by positivity)] with k h1 h2
  have hR := S.R_pos k
  set M := (S.st k).filter (fun p => c * S.R k ≤ S.len k p ∧ ∀ m : ℤ, θ < ‖edir p - e (ω + m * (Real.pi / 3))‖) with hM
  set V := (S.rh k).filter (fun Q => S.phFar k (Erdos99.dir6 (e ω)) (θ ^ 6 / 2) Q) with hV
  have hVle : (V.card : ℝ) ≤ c * ε / 32 * S.R k ^ 2 + c * ε / 32 * S.R k ^ 2 := by
    refine le_trans ?_ (add_le_add h2 h1)
    have hsub : V ⊆ (S.rh k).filter (fun Q => S.phIn k 0 r Q ∧ S.phFar k (Erdos99.dir6 (e ω)) (θ ^ 6 / 2) Q) ∪
        (S.rh k).filter (fun Q => ¬ S.phIn k 0 r Q) := by
      intro Q hQ
      obtain ⟨hQ1, hQ2⟩ := Finset.mem_filter.1 hQ
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h : S.phIn k 0 r Q
      · exact Or.inl ⟨hQ1, h, hQ2⟩
      · exact Or.inr ⟨hQ1, h⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hdc : (M.card : ℝ) * (c * S.R k) ≤ 16 * V.card := by
    have h3 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := M) (t := V)
      (fun s Q => phOn (core (S.A k)) s Q)
    have h4 : (M.card : ℝ) * (c * S.R k) ≤
        ((∑ s ∈ M, (V.bipartiteAbove (fun s Q => phOn (core (S.A k)) s Q) s).card : ℕ) : ℝ) := by
      rw [← nsmul_eq_mul, Nat.cast_sum]
      refine Finset.card_nsmul_le_sum _ _ _ (fun s hs => ?_)
      obtain ⟨hs1, hs2, hs3⟩ := Finset.mem_filter.1 hs
      refine hs2.trans (Nat.cast_le.2 ?_)
      have hcard : ((S.rh k).filter (phOn (core (S.A k)) s)).card = S.len k s := ph_card_on (S.sep k) (S.tri k)
      rw [← hcard]
      refine Finset.card_le_card (fun Q hQ => ?_)
      obtain ⟨hQ1, hQ2⟩ := Finset.mem_filter.1 hQ
      rw [Finset.mem_bipartiteAbove]
      refine ⟨Finset.mem_filter.2 ⟨hQ1, s, hs1, hQ2, ?_⟩, hQ2⟩
      have := ph_dir6_far (S.norm_edir hs1) hθ hs3
      have h6 : 0 < θ ^ 6 := by positivity
      unfold phDir
      linarith
    have h5 : ∑ Q ∈ V, (M.bipartiteBelow (fun s Q => phOn (core (S.A k)) s Q) Q).card ≤ V.card * 16 := by
      rw [← smul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ (fun Q _ => le_trans (Finset.card_le_card (fun s hs => ?_)) (ph_card_on_le (S.sep k) (S.tri k) (S.st k) (fun s hs => S.mem_st.1 hs) Q))
      rw [Finset.mem_bipartiteBelow] at hs
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs.1).1, hs.2⟩
    rw [h3] at h4
    refine h4.trans ?_
    have : ((∑ Q ∈ V, (M.bipartiteBelow (fun s Q => phOn (core (S.A k)) s Q) Q).card : ℕ) : ℝ) ≤ ((V.card * 16 : ℕ) : ℝ) :=
      Nat.cast_le.2 h5
    push_cast at this ⊢
    linarith
  have h9 : (M.card : ℝ) * (c * S.R k) ≤ ε * S.R k * (c * S.R k) := by
    nlinarith
  exact le_of_mul_le_mul_right h9 (by positivity)
end
end E99Hoop.LargeC
end

section -- E99Hoop.LargeCell.EqTwo
open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsSide IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT hullCentre)
open E99Hoop.SecOne
namespace E99Hoop.LargeC
noncomputable section
theorem et_angle {a b : ℝ} (hab : a < b) {x : ℝ} (hx : e x ∈ cone a b) :
    ∃ t, a ≤ t ∧ t < b ∧ e x = e t := by
  have hpi := Real.pi_pos
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos x a
  obtain ⟨h1, h2⟩ := hn
  rw [zsmul_eq_mul] at h1 h2
  have he : e x = e (x + n * (2 * Real.pi)) := (e_add_int_two_pi x n).symm
  rw [he] at hx
  generalize x + n * (2 * Real.pi) = t at h1 h2 he hx
  obtain ⟨h3, h4⟩ := hx
  rw [cross_e_e] at h3 h4
  have h5 : t ≤ a + Real.pi := by
    by_contra hn
    push Not at hn
    have := Real.sin_neg_of_neg_of_neg_pi_lt (x := t - a - 2 * Real.pi) (by linarith) (by linarith)
    rw [Real.sin_sub_two_pi] at this
    linarith
  refine ⟨t, h1, ?_, he⟩
  by_contra hn
  push Not at hn
  have := Real.sin_nonneg_of_nonneg_of_le_pi (x := t - b) (by linarith) (by linarith)
  rw [show b - t = -(t - b) by ring, Real.sin_neg] at h4
  linarith
theorem et_norm_e_sub (s t : ℝ) : ‖e s - e t‖ ≤ |s - t| := by
  refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
  rw [norm_sub_sq_real, norm_e, norm_e, inner_e_e, sq_abs]
  have := Real.one_sub_sq_div_two_le_cos (x := s - t)
  linarith
theorem et_margin {a b w α τ : ℝ} (hab : a < b) (hw : 0 < w)
    (h : ∀ t ∈ Set.Ioo a b, 0 < τ * Real.cos (t - α)) :
    ∃ m > 0, ∀ x : ℝ, e x ∈ cone a b → w < ‖e x - e a‖ → w < ‖e x - e b‖ → m ≤ τ * inner ℝ (e x) (e α) := by
  obtain ⟨m, hm, hm'⟩ := (isCompact_Icc (a := a + w) (b := b - w)).exists_forall_le' (f := fun t => τ * Real.cos (t - α))
    (a := 0) (by fun_prop) (fun t ht => h t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  refine ⟨m, hm, fun x hx ha hb' => ?_⟩
  obtain ⟨t, h1, h2, he⟩ := et_angle hab hx
  rw [he] at ha hb' ⊢
  rw [inner_e_e]
  have h3 := ha.trans_le (et_norm_e_sub t a)
  have h4 := hb'.trans_le (et_norm_e_sub t b)
  rw [abs_of_nonneg (by linarith)] at h3
  rw [abs_of_neg (by linarith)] at h4
  exact hm' t ⟨by linarith, by linarith⟩
def etS (s₀ s₁ s₂ : ℝ) : ℕ → ℝ
  | 0 => s₀
  | 1 => -s₂
  | 2 => s₁
  | 3 => -s₀
  | 4 => s₂
  | _ => -s₁
theorem etS_cases {s₀ s₁ s₂ : ℝ} (h0 : s₀ = 1 ∨ s₀ = -1) (h1 : s₁ = 1 ∨ s₁ = -1) (h2 : s₂ = 1 ∨ s₂ = -1) (j : ℕ) :
    etS s₀ s₁ s₂ j = 1 ∨ etS s₀ s₁ s₂ j = -1 := by
  unfold etS
  split <;> rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> norm_num
theorem et_six_angles (ω : ℝ) : ω + ((0 : ℕ) : ℝ) * (Real.pi / 3) = ω ∧
    ω + ((1 : ℕ) : ℝ) * (Real.pi / 3) = ω - 2 * Real.pi / 3 + Real.pi ∧
    ω + ((2 : ℕ) : ℝ) * (Real.pi / 3) = ω + 2 * Real.pi / 3 ∧ ω + ((3 : ℕ) : ℝ) * (Real.pi / 3) = ω + Real.pi ∧
    ω + ((4 : ℕ) : ℝ) * (Real.pi / 3) = ω - 2 * Real.pi / 3 + Real.pi + Real.pi ∧
    ω + ((5 : ℕ) : ℝ) * (Real.pi / 3) = ω + 2 * Real.pi / 3 + Real.pi := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring
theorem etS_pos {ω s₀ s₁ s₂ t : ℝ} (h : 0 < s₀ * Real.cos (t - ω) ∧ 0 < s₁ * Real.cos (t - (ω + 2 * Real.pi / 3)) ∧
      0 < s₂ * Real.cos (t - (ω - 2 * Real.pi / 3))) {j : ℕ} (hj : j < 6) :
    0 < etS s₀ s₁ s₂ j * Real.cos (t - (ω + (j : ℕ) * (Real.pi / 3))) := by
  obtain ⟨g0, g1, g2⟩ := h
  have hc : ∀ α, Real.cos (t - (α + Real.pi)) = -Real.cos (t - α) := fun α => by
    rw [← sub_sub, Real.cos_sub_pi]
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := et_six_angles ω
  interval_cases j
  · rw [a0]; exact g0
  · rw [a1, hc]; simp only [etS]; linarith
  · rw [a2]; exact g1
  · rw [a3, hc]; simp only [etS]; linarith
  · rw [a4, hc, hc, neg_neg]; exact g2
  · rw [a5, hc]; simp only [etS]; linarith
theorem et_six (S : LexSeq) (k : ℕ) (K : Set R2d) (ω s₀ s₁ s₂ : ℝ) :
    s₀ * S.net k ω K + s₁ * S.net k (ω + 2 * Real.pi / 3) K + s₂ * S.net k (ω - 2 * Real.pi / 3) K =
      1 / 2 * ∑ j ∈ Finset.range 6, etS s₀ s₁ s₂ j * S.net k (ω + (j : ℕ) * (Real.pi / 3)) K := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := et_six_angles ω
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, a0, a1, a2, a3, a4, a5]
  simp only [eo_net_add_pi, etS]
  ring
def etSgn (f : ℕ → ℝ) (ω : ℝ) (v : R2d) : ℝ :=
  ∑ j ∈ Finset.range 6, if ‖v - e (ω + (j : ℕ) * (Real.pi / 3))‖ ≤ 1 / 20 then f j else 0
theorem et_sgn_le {f : ℕ → ℝ} (hf : ∀ j, f j = 1 ∨ f j = -1) (ω : ℝ) (v : R2d) : |etSgn f ω v| ≤ 6 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => (1 : ℝ)) (fun j _ => ?_)).trans (by simp))
  split_ifs
  · rcases hf j with h | h <;> rw [h] <;> norm_num
  · rw [abs_zero]
    exact zero_le_one
theorem et_sgn_near (f : ℕ → ℝ) (ω : ℝ) {v : R2d} {θ : ℝ} (hθ : θ ≤ 1 / 20) {m : ℤ} (h : ‖v - e (ω + m * (Real.pi / 3))‖ ≤ θ) :
    ∃ j < 6, ‖v - e (ω + (j : ℕ) * (Real.pi / 3))‖ ≤ θ ∧ etSgn f ω v = f j := by
  obtain ⟨j, hj, hm⟩ : ∃ j : ℕ, j < 6 ∧ m = 6 * (m / 6) + j := by
    have h0 := Int.emod_nonneg m (by norm_num : (6 : ℤ) ≠ 0)
    have h6 := Int.emod_lt_of_pos m (by norm_num : (0 : ℤ) < 6)
    refine ⟨(m % 6).toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg h0]
    exact (Int.mul_ediv_add_emod m 6).symm
  have he : e (ω + m * (Real.pi / 3)) = e (ω + (j : ℕ) * (Real.pi / 3)) := by
    rw [← e_add_int_two_pi (ω + (j : ℕ) * (Real.pi / 3)) (m / 6)]
    congr 1
    have hm' : (m : ℝ) = 6 * ((m / 6 : ℤ) : ℝ) + (j : ℕ) := by exact_mod_cast hm
    linear_combination (Real.pi / 3) * hm'
  rw [he] at h
  refine ⟨j, hj, h, ?_⟩
  unfold etSgn
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hj), if_pos (h.trans hθ)]
  intro i hi hij
  rw [if_neg]
  intro h'
  have h1 := eo_dir_far ω (Finset.mem_range.1 hi) hj hij
  have h2 : e (ω + (i : ℕ) * (Real.pi / 3)) - e (ω + (j : ℕ) * (Real.pi / 3)) =
      (v - e (ω + (j : ℕ) * (Real.pi / 3))) - (v - e (ω + (i : ℕ) * (Real.pi / 3))) := by abel
  rw [h2] at h1
  linarith [norm_sub_le (v - e (ω + (j : ℕ) * (Real.pi / 3))) (v - e (ω + (i : ℕ) * (Real.pi / 3)))]
theorem et_sum_sgn (S : LexSeq) (k : ℕ) (K : Set R2d) (ω : ℝ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range 6, f j * S.net k (ω + (j : ℕ) * (Real.pi / 3)) K =
      ∑ p ∈ S.st k, (ind K (S.pl k p) - ind K (S.pl k (S.fin k p))) * etSgn f ω (edir p) := by
  unfold etSgn
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold LexSeq.net LexSeq.fam
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  split_ifs
  · rw [mul_comm]
  · rw [mul_zero]
def etV (δ a b w : ℝ) : Finset ℕ :=
  (Finset.range (rimM δ)).filter (fun j => rimPt δ j ∈ cone a b ∧ w < ‖rimPt δ j - e a‖ ∧ w < ‖rimPt δ j - e b‖)
def etExc (δ a b w : ℝ) (y : R2d) : Prop := ‖y‖ ≤ 1 - δ / 4 ∨ ‖y - e a‖ ≤ 2 * w ∨ ‖y - e b‖ ≤ 2 * w
theorem et_sum_range_le {δ : ℝ} (hT : TentFacts δ) {y : R2d} (hy : ‖y‖ ≤ 1 + δ / 4) :
    ∑ j ∈ Finset.range (rimM δ), tent δ j y ≤ 1 := by
  have := hT.sum_eq y hy
  linarith [hT.coreTent_nonneg y]
theorem et_sumV_mem {δ a b w : ℝ} (hT : TentFacts δ) {y : R2d} (hy : ‖y‖ ≤ 1 + δ / 4) :
    0 ≤ ∑ j ∈ etV δ a b w, tent δ j y ∧ ∑ j ∈ etV δ a b w, tent δ j y ≤ 1 :=
  ⟨Finset.sum_nonneg (fun j _ => hT.tent_nonneg j y), (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun j _ _ => hT.tent_nonneg j y)).trans (et_sum_range_le hT hy)⟩
theorem et_sum_tent {δ a b w : ℝ} (hT : TentFacts δ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 10) (hδw : 4 * δ ≤ w) (hab : a < b)
    (hb : b ≤ a + Real.pi / 2) {y : R2d} (hy : ‖y‖ ≤ 1 + δ / 4) (hx : ¬ etExc δ a b w y) :
    ∑ j ∈ etV δ a b w, tent δ j y = ind (cone a b) y := by
  unfold etExc at hx
  push Not at hx
  obtain ⟨h1, h2, h3⟩ := hx
  have hsum : ∑ j ∈ Finset.range (rimM δ), tent δ j y = 1 := by
    have := hT.sum_eq y hy
    rwa [hT.core_zero y h1.le, zero_add] at this
  have hj : ∀ j, tent δ j y ≠ 0 → ind (cone a b) (rimPt δ j) = ind (cone a b) y ∧ w < ‖rimPt δ j - e a‖ ∧ w < ‖rimPt δ j - e b‖ := by
    intro j hne
    have hs := hT.supp j y hne
    have hn : ‖rimPt δ j‖ = 1 := norm_e _
    have ht : ∀ u : R2d, 2 * w < ‖y - u‖ → w < ‖rimPt δ j - u‖ := fun u hu => by
      have : y - u = (y - rimPt δ j) + (rimPt δ j - u) := by abel
      rw [this] at hu
      linarith [norm_add_le (y - rimPt δ j) (rimPt δ j - u)]
    refine ⟨?_, ht _ h2, ht _ h3⟩
    by_contra hne'
    rcases cone_boundary hab hb hδ.le hδ1 (y := y) (y' := rimPt δ j) (abs_le.2 ⟨by linarith, by linarith⟩)
      (by rw [hn, sub_self, abs_zero]; exact hδ.le) hs.le (Ne.symm hne') with h | h
    · linarith
    · linarith
  by_cases hc : y ∈ cone a b
  · rw [ind, if_pos hc, ← hsum]
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun j hj1 hj2 => ?_)
    by_contra hne
    obtain ⟨g1, g2, g3⟩ := hj j hne
    refine hj2 (Finset.mem_filter.2 ⟨hj1, ?_, g2, g3⟩)
    by_contra hn
    rw [ind, ind, if_neg hn, if_pos hc] at g1
    exact zero_ne_one g1
  · rw [ind, if_neg hc]
    refine Finset.sum_eq_zero (fun j hj1 => ?_)
    by_contra hne
    obtain ⟨g1, -, -⟩ := hj j hne
    rw [ind, ind, if_neg hc, if_pos (Finset.mem_filter.1 hj1).2.1] at g1
    exact one_ne_zero g1
theorem et_abs_ind_sub {δ a b w : ℝ} (hT : TentFacts δ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 10) (hδw : 4 * δ ≤ w) (hab : a < b)
    (hb : b ≤ a + Real.pi / 2) {y : R2d} (hy : ‖y‖ ≤ 1 + δ / 4) :
    |ind (cone a b) y - ∑ j ∈ etV δ a b w, tent δ j y| ≤ if etExc δ a b w y then 1 else 0 := by
  split_ifs with hx
  · obtain ⟨h1, h2⟩ := et_sumV_mem (a := a) (b := b) (w := w) hT hy
    have h3 : 0 ≤ ind (cone a b) y ∧ ind (cone a b) y ≤ 1 := by
      unfold ind
      split_ifs <;> norm_num
    rw [abs_le]
    constructor <;> linarith [h3.1, h3.2]
  · rw [et_sum_tent hT hδ hδ1 hδw hab hb hy hx, sub_self, abs_zero]
theorem et_sign {δ a b w α τ m : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (hm : ∀ x : ℝ, e x ∈ cone a b → w < ‖e x - e a‖ → w < ‖e x - e b‖ → m ≤ τ * inner ℝ (e x) (e α))
    {v : R2d} (hv : ‖v - e α‖ < m) {j : ℕ} (hj : j ∈ etV δ a b w) : Real.sign (cross (rimTan δ j) v) = -τ := by
  obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hj
  have h4 := hm _ h1 h2 h3
  have h5 : cross (rimTan δ j) v = -(inner ℝ (rimPt δ j) (e α) + inner ℝ (rimPt δ j) (v - e α)) := by
    rw [← inner_add_right, add_sub_cancel]
    unfold rimTan
    simp only [cross, inner_eq, J_zero_coord, J_one_coord]
    ring
  have h6 := abs_le.1 (abs_real_inner_le_norm (rimPt δ j) (v - e α))
  have hn : ‖rimPt δ j‖ = 1 := norm_e _
  rw [hn, one_mul] at h6
  change m ≤ τ * inner ℝ (rimPt δ j) (e α) at h4
  rcases hτ with rfl | rfl
  · exact Real.sign_of_neg (by rw [h5]; linarith [h6.1])
  · rw [neg_neg]
    exact Real.sign_of_pos (by rw [h5]; linarith [h6.2])
theorem et_sum_rimNet {A : Finset R2d} {o : R2d} {R δ : ℝ} (V : Finset ℕ) : ∑ j ∈ V, rimNet A o R δ j =
    1 / 2 * ∑ p ∈ strips A, ∑ j ∈ V, (tent δ j (place o R p) - tent δ j (place o R (hopEnd (core A) p))) *
      Real.sign (cross (rimTan δ j) (edir p)) := by
  unfold rimNet
  rw [← Finset.mul_sum, Finset.sum_comm]
theorem et_rimNet_le {A : Finset R2d} {o : R2d} {R δ B : ℝ} (hT : TentFacts δ) (hδ : 0 < δ)
    (hpl : ∀ p ∈ strips A, ‖place o R p‖ ≤ 1 + δ / 4 ∧ ‖place o R (hopEnd (core A) p)‖ ≤ 1 + δ / 4) (j : ℕ)
    (h1 : (((strips A).filter (fun p => ‖place o R p - rimPt δ j‖ ≤ δ)).card : ℝ) ≤ B)
    (h2 : (((strips A).filter (fun p => ‖place o R (hopEnd (core A) p) - rimPt δ j‖ ≤ δ)).card : ℝ) ≤ B) :
    |rimNet A o R δ j| ≤ B := by
  have ht : ∀ y : R2d, ‖y‖ ≤ 1 + δ / 4 → tent δ j y ≤ if ‖y - rimPt δ j‖ ≤ δ then 1 else 0 := fun y hy => by
    split_ifs with h
    · exact tent_le_one hT hδ j hy
    · by_contra hn
      push Not at hn
      exact h (hT.supp j y hn.ne').le
  unfold rimNet
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h3 : |∑ p ∈ strips A, (tent δ j (place o R p) - tent δ j (place o R (hopEnd (core A) p))) *
      Real.sign (cross (rimTan δ j) (edir p))| ≤ ∑ p ∈ strips A, ((if ‖place o R p - rimPt δ j‖ ≤ δ then 1 else 0) +
        if ‖place o R (hopEnd (core A) p) - rimPt δ j‖ ≤ δ then 1 else 0) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun p hp => ?_))
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (abs_real_sign_le_one _)).trans ?_
    have g1 := ht _ (hpl p hp).1
    have g2 := ht _ (hpl p hp).2
    have g3 := hT.tent_nonneg j (place o R p)
    have g4 := hT.tent_nonneg j (place o R (hopEnd (core A) p))
    rw [abs_le]
    constructor <;> linarith
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole] at h3
  linarith
theorem et_sum_rimNet_le {A : Finset R2d} {o : R2d} {R δ B ε : ℝ} {V Bad : Finset ℕ} (hV : V ⊆ Finset.range (rimM δ))
    (hB : Bad ⊆ Finset.range (rimM δ)) (hone : ∀ j ∈ Finset.range (rimM δ), |rimNet A o R δ j| ≤ B)
    (hsat : ∑ j ∈ Finset.range (rimM δ) \ Bad, |rimNet A o R δ j| ≤ ε) : |∑ j ∈ V, rimNet A o R δ j| ≤ ε + Bad.card * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg hV (fun _ _ _ => abs_nonneg _)).trans ?_
  rw [← Finset.sum_sdiff hB]
  refine add_le_add hsat ((Finset.sum_le_card_nsmul _ _ B (fun j hj => hone j (hB hj))).trans (le_of_eq ?_))
  rw [nsmul_eq_mul]
def etTerm (δ a b w ω : ℝ) (f : ℕ → ℝ) (y y' v : R2d) : ℝ := (ind (cone a b) y - ind (cone a b) y') * etSgn f ω v +
  ∑ j ∈ etV δ a b w, (tent δ j y - tent δ j y') * Real.sign (cross (rimTan δ j) v)
theorem et_term_near {δ a b w ω θ m : ℝ} {f : ℕ → ℝ} (hT : TentFacts δ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 10) (hδw : 4 * δ ≤ w)
    (hab : a < b) (hb : b ≤ a + Real.pi / 2) (hf : ∀ j, f j = 1 ∨ f j = -1)
    (hm : ∀ i < 6, ∀ x : ℝ, e x ∈ cone a b → w < ‖e x - e a‖ → w < ‖e x - e b‖ →
      m ≤ f i * inner ℝ (e x) (e (ω + (i : ℕ) * (Real.pi / 3)))) (hθ : θ ≤ 1 / 20) (hθm : θ < m)
    {y y' v : R2d} (hy : ‖y‖ ≤ 1 + δ / 4) (hy' : ‖y'‖ ≤ 1 + δ / 4) {n : ℤ} (hv : ‖v - e (ω + n * (Real.pi / 3))‖ ≤ θ) :
    |etTerm δ a b w ω f y y' v| ≤ (if etExc δ a b w y then 1 else 0) + if etExc δ a b w y' then 1 else 0 := by
  obtain ⟨i, hi, h1, h2⟩ := et_sgn_near f ω hθ hv
  have h3 : ∑ j ∈ etV δ a b w, (tent δ j y - tent δ j y') * Real.sign (cross (rimTan δ j) v) =
      -(f i * (∑ j ∈ etV δ a b w, tent δ j y - ∑ j ∈ etV δ a b w, tent δ j y')) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [et_sign (hf i) (hm i hi) (h1.trans_lt hθm) hj]
    ring
  have h4 : etTerm δ a b w ω f y y' v = f i * ((ind (cone a b) y - ∑ j ∈ etV δ a b w, tent δ j y) -
      (ind (cone a b) y' - ∑ j ∈ etV δ a b w, tent δ j y')) := by
    unfold etTerm
    rw [h2, h3]
    ring
  have h5 : |f i| = 1 := by rcases hf i with h | h <;> rw [h] <;> norm_num
  rw [h4, abs_mul, h5, one_mul]
  exact (abs_sub _ _).trans (add_le_add (et_abs_ind_sub hT hδ hδ1 hδw hab hb hy) (et_abs_ind_sub hT hδ hδ1 hδw hab hb hy'))
theorem et_term_le {δ a b w ω : ℝ} {f : ℕ → ℝ} (hf : ∀ j, f j = 1 ∨ f j = -1) {y y' v : R2d} :
    |etTerm δ a b w ω f y y' v| ≤ 6 * |ind (cone a b) y - ind (cone a b) y'| + ∑ j ∈ etV δ a b w, |tent δ j y - tent δ j y'| := by
  unfold etTerm
  refine (abs_add_le _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))))
  · rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (et_sgn_le hf ω v) (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_real_sign_le_one _)
theorem et_term_long {δ a b w ω : ℝ} {f : ℕ → ℝ} (hT : TentFacts δ) (hf : ∀ j, f j = 1 ∨ f j = -1) {y y' v : R2d}
    (hy : ‖y‖ ≤ 1 + δ / 4) (hy' : ‖y'‖ ≤ 1 + δ / 4) : |etTerm δ a b w ω f y y' v| ≤ 8 := by
  have h1 := et_term_le (δ := δ) (a := a) (b := b) (w := w) (ω := ω) hf (y := y) (y' := y') (v := v)
  have h2 := eo_abs_ind_sub_le (cone a b) y y'
  have h3 : ∑ j ∈ etV δ a b w, |tent δ j y - tent δ j y'| ≤ ∑ j ∈ etV δ a b w, tent δ j y + ∑ j ∈ etV δ a b w, tent δ j y' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have g1 := hT.tent_nonneg j y
    have g2 := hT.tent_nonneg j y'
    rw [abs_le]
    constructor <;> linarith
  linarith [(et_sumV_mem (a := a) (b := b) (w := w) hT hy).2, (et_sumV_mem (a := a) (b := b) (w := w) hT hy').2]
theorem et_term_short {δ a b w ω l : ℝ} {f : ℕ → ℝ} (hT : TentFacts δ) (hδ : 0 < δ) (hf : ∀ j, f j = 1 ∨ f j = -1) {y y' v : R2d}
    (hy : ‖y‖ ≤ 1 + δ / 4) (hy' : ‖y'‖ ≤ 1 + δ / 4) (hl : ‖y - y'‖ ≤ l) :
    |etTerm δ a b w ω f y y' v| ≤ (if ind (cone a b) y ≠ ind (cone a b) y' then 6 else 0) + rimM δ * (tentLip δ * l) := by
  refine (et_term_le hf).trans (add_le_add ?_ ?_)
  · split_ifs with h
    · linarith [eo_abs_ind_sub_le (cone a b) y y']
    · rw [not_not.1 h, sub_self, abs_zero, mul_zero]
  · have h1 : ∑ j ∈ etV δ a b w, |tent δ j y - tent δ j y'| ≤ ∑ _j ∈ Finset.range (rimM δ), tentLip δ * l := by
      refine (Finset.sum_le_sum (fun j _ => ?_)).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => ?_))
      · exact (hT.lip j y y' hy hy').trans (mul_le_mul_of_nonneg_left hl (tentLip_nonneg hδ))
      · exact mul_nonneg (tentLip_nonneg hδ) ((norm_nonneg _).trans hl)
    rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
theorem et_point {δ a b w ω θ m c l : ℝ} {f : ℕ → ℝ} (hT : TentFacts δ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 10) (hδw : 4 * δ ≤ w)
    (hab : a < b) (hb : b ≤ a + Real.pi / 2) (hf : ∀ j, f j = 1 ∨ f j = -1)
    (hm : ∀ i < 6, ∀ x : ℝ, e x ∈ cone a b → w < ‖e x - e a‖ → w < ‖e x - e b‖ →
      m ≤ f i * inner ℝ (e x) (e (ω + (i : ℕ) * (Real.pi / 3)))) (hθ : θ ≤ 1 / 20) (hθm : θ < m) (hc : 0 ≤ c)
    {y y' v : R2d} (hy : ‖y‖ ≤ 1 + δ / 4) (hy' : ‖y'‖ ≤ 1 + δ / 4) (hl : l < c → ‖y - y'‖ ≤ c) :
    |etTerm δ a b w ω f y y' v| ≤ (if etExc δ a b w y then 1 else 0) + (if etExc δ a b w y' then 1 else 0) +
      (if c ≤ l ∧ ∀ n : ℤ, θ < ‖v - e (ω + n * (Real.pi / 3))‖ then 8 else 0) +
      (if l < c ∧ ind (cone a b) y ≠ ind (cone a b) y' then 6 else 0) + rimM δ * (tentLip δ * c) := by
  have g0 : 0 ≤ rimM δ * (tentLip δ * c) := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (tentLip_nonneg hδ) hc)
  have g1 : (0 : ℝ) ≤ if etExc δ a b w y then 1 else 0 := by split_ifs <;> norm_num
  have g2 : (0 : ℝ) ≤ if etExc δ a b w y' then 1 else 0 := by split_ifs <;> norm_num
  have g3 : (0 : ℝ) ≤ if c ≤ l ∧ ∀ n : ℤ, θ < ‖v - e (ω + n * (Real.pi / 3))‖ then 8 else 0 := by split_ifs <;> norm_num
  have g4 : (0 : ℝ) ≤ if l < c ∧ ind (cone a b) y ≠ ind (cone a b) y' then 6 else 0 := by split_ifs <;> norm_num
  by_cases hnear : ∃ n : ℤ, ‖v - e (ω + n * (Real.pi / 3))‖ ≤ θ
  · obtain ⟨n, hn⟩ := hnear
    linarith [et_term_near hT hδ hδ1 hδw hab hb hf hm hθ hθm hy hy' hn]
  · push Not at hnear
    rcases lt_or_ge l c with h | h
    · have h1 := et_term_short (a := a) (b := b) (w := w) (ω := ω) (v := v) hT hδ hf hy hy' (hl h)
      have h2 : (if ind (cone a b) y ≠ ind (cone a b) y' then (6 : ℝ) else 0) =
          if l < c ∧ ind (cone a b) y ≠ ind (cone a b) y' then 6 else 0 := by simp only [h, true_and]
      rw [h2] at h1
      linarith
    · rw [if_pos (⟨h, hnear⟩ : c ≤ l ∧ _)] at g3 ⊢
      linarith [et_term_long (a := a) (b := b) (w := w) (ω := ω) (v := v) hT hf hy hy']
theorem et_card_exc {ι : Type*} (s : Finset ι) (g : ι → R2d) {δ a b w B C : ℝ}
    (h1 : ((s.filter (fun p => ‖g p‖ ≤ 1 - δ / 4)).card : ℝ) ≤ B) (h2 : ((s.filter (fun p => ‖g p - e a‖ ≤ 2 * w)).card : ℝ) ≤ C)
    (h3 : ((s.filter (fun p => ‖g p - e b‖ ≤ 2 * w)).card : ℝ) ≤ C) :
    ((s.filter (fun p => etExc δ a b w (g p))).card : ℝ) ≤ B + 2 * C := by
  have h : ((s.filter (fun p => etExc δ a b w (g p))).card : ℝ) ≤ (s.filter (fun p => ‖g p‖ ≤ 1 - δ / 4)).card +
      ((s.filter (fun p => ‖g p - e a‖ ≤ 2 * w)).card + (s.filter (fun p => ‖g p - e b‖ ≤ 2 * w)).card) := by
    have hsub : s.filter (fun p => etExc δ a b w (g p)) ⊆ s.filter (fun p => ‖g p‖ ≤ 1 - δ / 4) ∪
        (s.filter (fun p => ‖g p - e a‖ ≤ 2 * w) ∪ s.filter (fun p => ‖g p - e b‖ ≤ 2 * w)) := fun p hp => by
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      simp only [Finset.mem_union, Finset.mem_filter, hp1, true_and]
      exact hp2
    exact_mod_cast (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  linarith
theorem et_margins {a b w ω : ℝ} {f : ℕ → ℝ} (hab : a < b) (hw : 0 < w)
    (h : ∀ i < 6, ∀ t ∈ Set.Ioo a b, 0 < f i * Real.cos (t - (ω + (i : ℕ) * (Real.pi / 3)))) :
    ∃ m > 0, ∀ i < 6, ∀ x : ℝ, e x ∈ cone a b → w < ‖e x - e a‖ → w < ‖e x - e b‖ →
      m ≤ f i * inner ℝ (e x) (e (ω + (i : ℕ) * (Real.pi / 3))) := by
  have h1 : ∀ i : Fin 6, ∃ m > 0, ∀ x : ℝ, e x ∈ cone a b → w < ‖e x - e a‖ → w < ‖e x - e b‖ →
      m ≤ f i * inner ℝ (e x) (e (ω + ((i : ℕ) : ℝ) * (Real.pi / 3))) := fun i => et_margin hab hw (h i i.2)
  choose m hm hm' using h1
  refine ⟨Finset.univ.inf' Finset.univ_nonempty m, (Finset.lt_inf'_iff _).2 (fun i _ => hm i), fun i hi x h1 h2 h3 => ?_⟩
  exact (Finset.inf'_le _ (Finset.mem_univ (⟨i, hi⟩ : Fin 6))).trans (hm' ⟨i, hi⟩ x h1 h2 h3)
end
theorem eqTwo (S : LexSeq) {ω : ℝ} (hP : IsPhase S ω) {a b : ℝ} (hab : a < b) (hb : b ≤ a + Real.pi / 2) {s₀ s₁ s₂ : ℝ}
    (h0 : s₀ = 1 ∨ s₀ = -1) (h1 : s₁ = 1 ∨ s₁ = -1) (h2 : s₂ = 1 ∨ s₂ = -1)
    (h : ∀ θ ∈ Set.Ioo a b, 0 < s₀ * Real.cos (θ - ω) ∧ 0 < s₁ * Real.cos (θ - (ω + 2 * Real.pi / 3)) ∧
      0 < s₂ * Real.cos (θ - (ω - 2 * Real.pi / 3))) : EqTwo S ω a b s₀ s₁ s₂ := by
  unfold EqTwo
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hf := etS_cases h0 h1 h2
  obtain ⟨w, hw0, hw1⟩ : ∃ w > 0, w = ε / 10000 := ⟨_, by positivity, rfl⟩
  obtain ⟨m, hm0, hm⟩ := et_margins (f := etS s₀ s₁ s₂) (ω := ω) hab hw0 (fun i hi t ht => etS_pos (h t ht) hi)
  obtain ⟨ε', hε0, hε1, hε2, hε3⟩ : ∃ ε' > 0, ε' ≤ ε / 1000 ∧ ε' ≤ w ∧ ε' ≤ 1 :=
    ⟨min (min (ε / 1000) w) 1, lt_min (lt_min (by positivity) hw0) one_pos, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  obtain ⟨δ, κ, c₀, hδ, hδε, -, -, -, hT, hsat⟩ := S.sat hε0 hε3
  have hδ1 : δ ≤ 1 / 10 := by linarith
  have hδw : 4 * δ ≤ w := by linarith
  obtain ⟨θ, hθ0, hθ1, hθm⟩ : ∃ θ > 0, θ ≤ 1 / 20 ∧ θ < m :=
    ⟨min (1 / 20) (m / 2), lt_min (by norm_num) (by linarith), min_le_left _ _, (min_le_right _ _).trans_lt (by linarith)⟩
  obtain ⟨c₁, hc₁, hshort⟩ := cone_cross_short S hab hb (η := ε / 100) (by linarith)
  have hL : 0 ≤ (rimM δ : ℝ) * tentLip δ := mul_nonneg (Nat.cast_nonneg _) (tentLip_nonneg hδ)
  obtain ⟨c, hc0, hc1, hc2⟩ : ∃ c > 0, c ≤ c₁ ∧ (rimM δ : ℝ) * (tentLip δ * c) ≤ ε / 100 := by
    have hq : 0 < ε / 100 / (rimM δ * tentLip δ + 1) := by positivity
    refine ⟨min c₁ (ε / 100 / (rimM δ * tentLip δ + 1)), lt_min hc₁ hq, min_le_left _ _, ?_⟩
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hL).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have hballs : ∀ᶠ k in U, ∀ j ∈ Finset.range (rimM δ),
      (((S.st k).filter (fun p => ‖S.pl k p - rimPt δ j‖ ≤ δ)).card : ℝ) ≤ 200 * δ * S.R k ∧
      (((S.st k).filter (fun p => ‖S.pl k (S.fin k p) - rimPt δ j‖ ≤ δ)).card : ℝ) ≤ 200 * δ * S.R k :=
    (Filter.eventually_all_finset _).2 (fun j _ => (S.ball_start (norm_e _) hδ).and (S.ball_end (norm_e _) hδ))
  filter_upwards [hsat, hballs, hshort, hP θ hθ0 c hc0 (ε / 100) (by linarith), S.pl_st_le (κ := δ / 4) (by linarith),
    S.inner_start (r := 1 - δ / 4) (by linarith) (ε / 100) (by linarith),
    S.inner_end (r := 1 - δ / 4) (by linarith) (ε / 100) (by linarith),
    (S.ball_start (norm_e a) (w := 2 * w) (by linarith)).and (S.ball_start (norm_e b) (w := 2 * w) (by linarith)),
    (S.ball_end (norm_e a) (w := 2 * w) (by linarith)).and (S.ball_end (norm_e b) (w := 2 * w) (by linarith))]
    with k hk hball hsh hph hpl hin1 hin2 hst hen
  have hR := S.R_pos k
  obtain ⟨-, Bad, hBad, hBc, -, -, hnet⟩ := hk
  have hV : |∑ j ∈ etV δ a b w, rimNet (S.A k) (S.o k) (S.R k) δ j| ≤ ε' * S.R k + Bad.card * (200 * δ * S.R k) :=
    et_sum_rimNet_le (Finset.filter_subset _ _) hBad
      (fun j hj => et_rimNet_le hT hδ hpl j (hball j hj).1 (hball j hj).2) hnet
  have hV' : (Bad.card : ℝ) * (200 * δ * S.R k) ≤ 200 * (ε' * S.R k) := by
    have := mul_le_mul_of_nonneg_right hBc hR.le
    linarith
  have hV'' : ε' * S.R k ≤ ε / 1000 * S.R k := mul_le_mul_of_nonneg_right hε1 hR.le
  have hid : s₀ * S.net k ω (cone a b) + s₁ * S.net k (ω + 2 * Real.pi / 3) (cone a b) + s₂ * S.net k (ω - 2 * Real.pi / 3) (cone a b) +
      ∑ j ∈ etV δ a b w, rimNet (S.A k) (S.o k) (S.R k) δ j =
      1 / 2 * ∑ p ∈ S.st k, etTerm δ a b w ω (etS s₀ s₁ s₂) (S.pl k p) (S.pl k (S.fin k p)) (edir p) := by
    rw [et_six, et_sum_sgn, et_sum_rimNet, ← mul_add]
    unfold etTerm
    rw [Finset.sum_add_distrib]
    rfl
  have hterm : ∀ p ∈ S.st k, |etTerm δ a b w ω (etS s₀ s₁ s₂) (S.pl k p) (S.pl k (S.fin k p)) (edir p)| ≤
      (if etExc δ a b w (S.pl k p) then 1 else 0) + (if etExc δ a b w (S.pl k (S.fin k p)) then 1 else 0) +
      (if c * S.R k ≤ S.len k p ∧ ∀ n : ℤ, θ < ‖edir p - e (ω + n * (Real.pi / 3))‖ then 8 else 0) +
      (if (S.len k p : ℝ) < c₁ * S.R k ∧ ind (cone a b) (S.pl k p) ≠ ind (cone a b) (S.pl k (S.fin k p)) then 6 else 0) + ε / 100 := by
    intro p hp
    have g := et_point (l := S.len k p / S.R k) hT hδ hδ1 hδw hab hb hf hm hθ1 hθm hc0.le (hpl p hp).1 (hpl p hp).2 (v := edir p)
      (fun hl => (S.norm_pl_sub_le hp).trans hl.le)
    have g4 : (if c ≤ S.len k p / S.R k ∧ ∀ n : ℤ, θ < ‖edir p - e (ω + n * (Real.pi / 3))‖ then (8 : ℝ) else 0) =
        if c * S.R k ≤ S.len k p ∧ ∀ n : ℤ, θ < ‖edir p - e (ω + n * (Real.pi / 3))‖ then 8 else 0 := by
      simp only [le_div_iff₀ hR]
    rw [g4] at g
    have g5 : (if (S.len k p : ℝ) / S.R k < c ∧ ind (cone a b) (S.pl k p) ≠ ind (cone a b) (S.pl k (S.fin k p)) then (6 : ℝ) else 0) ≤
        if (S.len k p : ℝ) < c₁ * S.R k ∧ ind (cone a b) (S.pl k p) ≠ ind (cone a b) (S.pl k (S.fin k p)) then 6 else 0 := by
      by_cases hq : (S.len k p : ℝ) / S.R k < c ∧ ind (cone a b) (S.pl k p) ≠ ind (cone a b) (S.pl k (S.fin k p))
      · rw [if_pos hq, if_pos ⟨((div_lt_iff₀ hR).1 hq.1).trans_le (mul_le_mul_of_nonneg_right hc1 hR.le), hq.2⟩]
      · rw [if_neg hq]
        split_ifs <;> norm_num
    linarith
  have hsum := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
    ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, Finset.sum_const,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at hsum
  have c1 := et_card_exc (S.st k) (fun p => S.pl k p) hin1 hst.1 hst.2
  have c2 := et_card_exc (S.st k) (fun p => S.pl k (S.fin k p)) hin2 hen.1 hen.2
  have c3 := mul_le_mul_of_nonneg_right (S.card_st_le k) (by positivity : 0 ≤ ε / 100)
  have hw' : w * S.R k = ε / 10000 * S.R k := by rw [hw1]
  have hpos : 0 < ε * S.R k := mul_pos hε hR
  have hT1 := abs_le.1 hV
  have hT2 := abs_le.1 hsum
  rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hR, inv_mul_lt_iff₀ hR, abs_lt]
  constructor <;> linarith [hT1.1, hT1.2, hT2.1, hT2.2]
end E99Hoop.LargeC
end

section -- E99Hoop.Exchange.DTile
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop.Exchange
noncomputable section
namespace DTile
abbrev cut0 (θ : ℝ) : Cut := ⟨θ, 0, 0, 0, 0, 0, 0⟩
theorem dT_eq (θ : ℝ) (d : R2d) : dT θ d = (cut0 θ).D d 0 := rfl
theorem mid_zero {Q : Cut} {d : R2d} : Q.Mid d 0 ↔ cross d (e Q.θ) * cross d (e (Q.θ + π / 3)) < 0 := by
  rw [Cut.mid_iff, Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul]
theorem cross_two (θ : ℝ) (d : R2d) : cross d (e (θ + (2 : ℕ) * (π / 3))) = cross d (e (θ + π / 3)) - cross d (e θ) := by
  have h := e_step θ 0
  rw [Nat.cast_zero, zero_mul, add_zero, zero_add, zero_add, Nat.cast_one, one_mul] at h
  rw [h, sub_eq_add_neg, cross_add_right, cross_neg_right, ← sub_eq_add_neg]
theorem mid_one {Q : Cut} {d : R2d} : Q.Mid d 1 ↔ cross d (e (Q.θ + π / 3)) * (cross d (e (Q.θ + π / 3)) - cross d (e Q.θ)) < 0 := by
  rw [Cut.mid_iff, Nat.cast_one, one_mul, show 1 + 1 = 2 from rfl, cross_two]
theorem mid_two {Q : Cut} {d : R2d} : Q.Mid d 2 ↔ (cross d (e (Q.θ + π / 3)) - cross d (e Q.θ)) * -cross d (e Q.θ) < 0 := by
  have h := e_opp Q.θ 0
  rw [Nat.cast_zero, zero_mul, add_zero, zero_add] at h
  rw [Cut.mid_iff, show 2 + 1 = 3 from rfl, cross_two, h, cross_neg_right]
theorem mid_mod {Q : Cut} {d : R2d} (k : ℕ) : Q.Mid d k ↔ Q.Mid d (k % 3) := by
  have h : ∀ s m : ℕ, Q.Mid d (s + 3 * m) ↔ Q.Mid d s := by
    intro s m
    induction m with
    | zero => rfl
    | succ m ih => rw [← ih, show s + 3 * (m + 1) = s + 3 * m + 3 by ring, Cut.mid_add_three]
  rw [← h (k % 3) (k / 3), Nat.mod_add_div]
theorem skew_mid (θ : ℝ) (j : ℕ) : (cut0 θ).Skew (e (θ + π / 6 + j * (π / 3))) := by
  refine ⟨norm_e _, fun k => ?_⟩
  have hpi := Real.pi_pos
  have h1 := tiltDist_le_sin θ (θ + π / 6 + j * (π / 3)) k
  have h2 : tiltDist (θ + π / 6 + j * (π / 3)) θ = π / 6 := by
    have h3 := tiltDist_add_int (θ + π / 6) θ j
    rw [Int.cast_natCast] at h3
    rw [h3, tiltDist, add_sub_cancel_left, AddCircle.norm_coe_eq_abs_iff (π / 3) (by positivity) |>.2, abs_of_pos (by positivity)]
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
    linarith
  have h5 : 2 / π * (π / 6) = 1 / 3 := by field_simp; norm_num
  rw [h2, h5] at h1
  change 1 / 10 ≤ |cross (e (θ + π / 6 + j * (π / 3))) (e (θ + k * (π / 3)))|
  linarith
theorem exists_skew_same {θ : ℝ} {d : R2d} (h : ∀ k : ℕ, cross d (e (θ + k * (π / 3))) ≠ 0) :
    ∃ d', (cut0 θ).Skew d' ∧ ∀ k, (cut0 θ).Mid d k ↔ (cut0 θ).Mid d' k := by
  have h0 : cross d (e θ) ≠ 0 := by simpa using h 0
  have h1 : cross d (e (θ + π / 3)) ≠ 0 := by simpa using h 1
  have h2 : cross d (e (θ + π / 3)) - cross d (e θ) ≠ 0 := cross_two θ d ▸ h 2
  have key : ∀ d' : R2d, ((cut0 θ).Mid d 0 ↔ (cut0 θ).Mid d' 0) → ((cut0 θ).Mid d 1 ↔ (cut0 θ).Mid d' 1) → ((cut0 θ).Mid d 2 ↔ (cut0 θ).Mid d' 2) →
      ∀ k, (cut0 θ).Mid d k ↔ (cut0 θ).Mid d' k := by
    intro d' e0 e1 e2 k
    rw [mid_mod k, mid_mod (d := d') k]
    have hk := Nat.mod_lt k (show 0 < 3 by norm_num)
    interval_cases k % 3
    · exact e0
    · exact e1
    · exact e2
  have v0 : ∀ j : ℕ, cross (e (θ + π / 6 + j * (π / 3))) (e θ) = -Real.sin (π / 6 + j * (π / 3)) := by
    intro j
    rw [cross_e_e, ← Real.sin_neg]
    congr 1
    ring
  have v1 : ∀ j : ℕ, cross (e (θ + π / 6 + j * (π / 3))) (e (θ + π / 3)) = Real.sin (π / 6 - j * (π / 3)) := by
    intro j
    rw [cross_e_e]
    congr 1
    ring
  have s1 : Real.sin (π / 6 + (1 : ℕ) * (π / 3)) = 1 := by
    rw [show π / 6 + (1 : ℕ) * (π / 3) = π / 2 by push_cast; ring, Real.sin_pi_div_two]
  have s2 : Real.sin (π / 6 - (1 : ℕ) * (π / 3)) = -(1 / 2) := by
    rw [show π / 6 - (1 : ℕ) * (π / 3) = -(π / 6) by push_cast; ring, Real.sin_neg, Real.sin_pi_div_six]
  have s3 : Real.sin (π / 6 + (2 : ℕ) * (π / 3)) = 1 / 2 := by
    rw [show π / 6 + (2 : ℕ) * (π / 3) = π - π / 6 by push_cast; ring, Real.sin_pi_sub, Real.sin_pi_div_six]
  have s4 : Real.sin (π / 6 - (2 : ℕ) * (π / 3)) = -1 := by
    rw [show π / 6 - (2 : ℕ) * (π / 3) = -(π / 2) by push_cast; ring, Real.sin_neg, Real.sin_pi_div_two]
  rcases Cut.mid_cases h0 h1 h2 with hc | hc | hc
  · refine ⟨_, skew_mid θ 0, key _ ?_ ?_ ?_⟩
    · rw [mid_zero, mid_zero, v0, v1]
      simp only [Nat.cast_zero, zero_mul, add_zero, sub_zero, Real.sin_pi_div_six]
      exact iff_of_true hc (by norm_num)
    · rw [mid_one, mid_one, v0, v1]
      simp only [Nat.cast_zero, zero_mul, add_zero, sub_zero, Real.sin_pi_div_six]
      exact iff_of_false (by nlinarith [sq_nonneg (cross d (e (θ + π / 3)))]) (by norm_num)
    · rw [mid_two, mid_two, v0, v1]
      simp only [Nat.cast_zero, zero_mul, add_zero, sub_zero, Real.sin_pi_div_six]
      exact iff_of_false (by nlinarith [sq_nonneg (cross d (e θ))]) (by norm_num)
  · refine ⟨_, skew_mid θ 2, key _ ?_ ?_ ?_⟩
    · rw [mid_zero, mid_zero, v0, v1, s3, s4]
      exact iff_of_false (by nlinarith [sq_nonneg (cross d (e θ))]) (by norm_num)
    · rw [mid_one, mid_one, v0, v1, s3, s4]
      exact iff_of_false (by nlinarith [sq_nonneg (cross d (e (θ + π / 3)) - cross d (e θ))]) (by norm_num)
    · rw [mid_two, mid_two, v0, v1, s3, s4]
      exact iff_of_true hc (by norm_num)
  · refine ⟨_, skew_mid θ 1, key _ ?_ ?_ ?_⟩
    · rw [mid_zero, mid_zero, v0, v1, s1, s2]
      exact iff_of_false (by nlinarith [sq_nonneg (cross d (e (θ + π / 3)))]) (by norm_num)
    · rw [mid_one, mid_one, v0, v1, s1, s2]
      exact iff_of_true (by linarith) (by norm_num)
    · rw [mid_two, mid_two, v0, v1, s1, s2]
      exact iff_of_false (by nlinarith [sq_nonneg (cross d (e (θ + π / 3)) - cross d (e θ))]) (by norm_num)
theorem utri_eq_image (θ : ℝ) (a : R2d) (k : ℕ) : utri θ a k = (fun z => a + z) '' utri θ 0 k := by
  have h := (AffineEquiv.constVAdd ℝ R2d a).toAffineMap.image_convexHull ({0, nbr θ 0 k, nbr θ 0 (k + 1)} : Set R2d)
  have h2 : ((AffineEquiv.constVAdd ℝ R2d a).toAffineMap : R2d → R2d) = fun z => a + z := rfl
  rw [h2] at h
  rw [utri, utri, h]
  congr 1
  simp only [Set.image_insert_eq, Set.image_singleton, nbr, zero_add, add_zero]
theorem mem_utri_iff (θ : ℝ) (a z : R2d) (k : ℕ) : z ∈ utri θ a k ↔ z - a ∈ utri θ 0 k := by
  rw [utri_eq_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · exact fun h => ⟨_, h, add_sub_cancel a z⟩
theorem rot_utri (θ t : ℝ) (k : ℕ) : rot t '' utri θ 0 k = utri (θ + t) 0 k := by
  have h := (rotLI t).toLinearEquiv.toLinearMap.image_convexHull ({0, nbr θ 0 k, nbr θ 0 (k + 1)} : Set R2d)
  have h2 : ((rotLI t).toLinearEquiv.toLinearMap : R2d → R2d) = rot t := rfl
  rw [h2] at h
  have h0 : rot t 0 = 0 := (rotLI t).map_zero
  rw [utri, utri, h]
  congr 1
  simp only [Set.image_insert_eq, Set.image_singleton, nbr, zero_add, rot_e, h0, add_right_comm]
open scoped Pointwise in
theorem neg_mem_utri {θ : ℝ} {k : ℕ} {z : R2d} (h : z ∈ utri θ 0 k) : -z ∈ utri θ 0 (k + 3) := by
  have h1 : -z ∈ -convexHull ℝ ({0, nbr θ 0 k, nbr θ 0 (k + 1)} : Set R2d) := by
    rw [Set.mem_neg, neg_neg]
    exact h
  rw [← convexHull_neg] at h1
  rw [utri]
  convert h1 using 2
  rw [← Set.image_neg_eq_neg]
  simp only [Set.image_insert_eq, Set.image_singleton, neg_zero, nbr, zero_add]
  rw [show k + 3 + 1 = k + 1 + 3 by ring, e_opp, e_opp]
theorem cross_dir_rot (θ t : ℝ) (d : R2d) (k : ℕ) : cross (rot t d) (e (θ + t + k * (π / 3))) = cross d (e (θ + k * (π / 3))) := by
  rw [add_right_comm, ← rot_e, cross_rot]
theorem mid_rot (θ t : ℝ) (d : R2d) (k : ℕ) : (cut0 (θ + t)).Mid (rot t d) k ↔ (cut0 θ).Mid d k := by
  rw [Cut.mid_iff, Cut.mid_iff]
  change cross (rot t d) (e (θ + t + k * (π / 3))) * cross (rot t d) (e (θ + t + (k + 1 : ℕ) * (π / 3))) < 0 ↔ _
  rw [cross_dir_rot, cross_dir_rot]
end DTile
open DTile
theorem mem_D_iff (Q : Cut) (d a z : R2d) : z ∈ Q.D d a ↔ z - a ∈ dT Q.θ d := by
  rw [dT_eq, Cut.mem_D, Cut.mem_D]
  exact exists_congr fun k => and_congr Iff.rfl (mem_utri_iff Q.θ a z k)
theorem tile_dT (θ : ℝ) (d : R2d) (h : ∀ k : ℕ, cross d (e (θ + k * (π / 3))) ≠ 0) : Tile θ (dT θ d) := by
  obtain ⟨d', hs, hm⟩ := exists_skew_same h
  have hd : dT θ d = dT θ d' := by
    ext z
    rw [dT_eq, dT_eq, Cut.mem_D, Cut.mem_D]
    exact exists_congr fun k => and_congr_left fun _ => hm k
  rw [hd]
  refine ⟨Cut.measurableSet_D 0, ?_, fun z hz => ?_, Cut.volume_D hs 0, fun o z => ?_, fun v hv hv0 => ?_⟩
  · intro z hz
    rw [dT_eq, Cut.mem_D] at hz ⊢
    obtain ⟨k, hk, hz⟩ := hz
    exact ⟨k + 3, (Cut.mid_add_three k).2 hk, neg_mem_utri hz⟩
  · have h1 := Cut.dist_le_of_mem_D (Q := cut0 θ) hz
    rwa [dist_zero_right] at h1
  · have h1 : z ∈ ⋃ a ∈ (⟨θ, o, 0, 0, 0, 0, 0⟩ : Cut).lat, (⟨θ, o, 0, 0, 0, 0, 0⟩ : Cut).D d' a := by
      rw [Cut.iUnion_D (Q := ⟨θ, o, 0, 0, 0, 0, 0⟩) hs]
      trivial
    obtain ⟨a, ha, hz⟩ := Set.mem_iUnion₂.1 h1
    exact ⟨a, ha, (mem_D_iff ⟨θ, o, 0, 0, 0, 0, 0⟩ d' a z).1 hz⟩
  · have hv' : v ∈ (cut0 θ).lat := mem_unitLattice_iff_sub.2 (by rwa [sub_zero])
    have h1 := Cut.aedisjoint_D (Q := cut0 θ) (d := d') (self_mem_unitLattice θ 0) hv' hv0.symm
    refine measure_mono_null ?_ h1
    rintro z ⟨hz1, hz2⟩
    exact ⟨hz1, (mem_D_iff (cut0 θ) d' v z).2 hz2⟩
theorem rot_dT (θ t : ℝ) (d : R2d) : rot t '' dT θ d = dT (θ + t) (rot t d) := by
  ext z
  rw [mem_rot_image, dT_eq, dT_eq, Cut.mem_D, Cut.mem_D]
  refine exists_congr fun k => and_congr (mid_rot θ t d k).symm ?_
  rw [← mem_rot_image, rot_utri]
theorem skew_iff (Q : Cut) (d : R2d) : Q.Skew d ↔ (⟨Q.θ, 0, 0, 0, 0, 0, 0⟩ : Cut).Skew d := Iff.rfl
theorem skew_rot (θ t : ℝ) (d : R2d) : (⟨θ + t, 0, 0, 0, 0, 0, 0⟩ : Cut).Skew (rot t d) ↔ (⟨θ, 0, 0, 0, 0, 0, 0⟩ : Cut).Skew d := by
  refine and_congr (by rw [norm_rot]) (forall_congr' fun k => ?_)
  change 1 / 10 ≤ |cross (rot t d) (e (θ + t + k * (π / 3)))| ↔ _
  rw [cross_dir_rot]
theorem tile_of_skew {θ : ℝ} {d : R2d} (h : (⟨θ, 0, 0, 0, 0, 0, 0⟩ : Cut).Skew d) : Tile θ (dT θ d) := tile_dT θ d h.ne
theorem exists_generic (Y : Finset R2d) (θ : ℝ) (T : Finset ℝ) :
    ∃ d : R2d, (⟨θ, 0, 0, 0, 0, 0, 0⟩ : Cut).Skew d ∧ (∀ t ∈ T, (⟨θ + t, 0, 0, 0, 0, 0, 0⟩ : Cut).Skew (rot t d)) ∧ ∀ t ∈ T, GenDir Y (rot t d) := by
  classical
  obtain ⟨d, h1, h2⟩ := exists_skew ((T ×ˢ Y).image fun x => rot (-x.1) x.2) (cut0 θ)
  refine ⟨d, h1, fun t _ => (skew_rot θ t d).2 h1, fun t ht p hp q hq hne => ?_⟩
  have hm : ∀ p ∈ Y, rot (-t) p ∈ (T ×ˢ Y).image fun x => rot (-x.1) x.2 := fun p hp =>
    Finset.mem_image.2 ⟨(t, p), Finset.mem_product.2 ⟨ht, hp⟩, rfl⟩
  have h3 := h2 _ (hm p hp) _ (hm q hq) ((rotLI (-t)).injective.ne hne)
  rwa [← cross_rot t, rot_sub, rot_rot_neg, rot_rot_neg] at h3
end
end E99Hoop.Exchange
end

section -- E99Hoop.Exchange.WindowAt
open scoped EuclideanGeometry Topology
open Real MeasureTheory Filter
namespace E99Hoop.Exchange
noncomputable section
namespace WinAt
theorem ae_goodTilt (β : ℝ) : ∀ᵐ x : ℝ, GoodTilt (β - (x - π / 2)) := by
  have h : ((fun x : ℝ => β - (x - π / 2)) ⁻¹' {τ | ¬ GoodTilt τ}).Countable :=
    countable_not_goodTilt.preimage fun x y hxy => by
      linarith
  filter_upwards [h.ae_notMem volume] with x hx
  by_contra hn
  exact hx hn
theorem exIn_le {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} (hdel : IsDelaunay Y 𝒯) (hadm : ∀ T ∈ 𝒯, AdmissibleF T) (U : Set R2d) :
    exIn 𝒯 U ≤ exMeet 𝒯 U := by
  classical
  unfold exIn exMeet
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun T hT _ => (hadm T (Finset.mem_filter.1 hT).1).exF_nonneg
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hT
  exact Finset.mem_filter.2 ⟨h1, _, Limit.centroid_mem (hdel.triple T h1).2.1, h2⟩
theorem skew_congr {Q Q' : Cut} {d : R2d} (h : Q.θ = Q'.θ) (hd : Q.Skew d) : Q'.Skew d :=
  ⟨hd.1, fun k => h ▸ hd.2 k⟩
theorem step {A : Finset R2d} {o : R2d} {𝒯 : Finset (Finset R2d)} {x ρ h κ κ₀ S C₁ C₂ θ β m : ℝ} (hκ : κ ≤ κ₀ / 2)
    (hL1 : 1 ≤ radius A * ρ) (hL2 : 12 < h * (radius A * ρ)) (hθ : |θ - β| ≤ κ₀ / 2)
    {θl : ℝ} {ol : R2d} (hfit : Fits (unitLattice θl ol) (A : Set R2d) (slab (o + radius A • e x) (x - π / 2) (3 / 5 * (radius A * ρ))
        (-(3 * h * (radius A * ρ))) (-(h / 2 * (radius A * ρ)))) κ (κ * (radius A * ρ) ^ 2))
    (htl : radius A * ρ * tiltDist θl θ ≤ κ)
    (hkept : ∀ (θl : ℝ) (ol : R2d),
      Fits (unitLattice θl ol) (A : Set R2d) (slab (o + radius A • e x) (x - π / 2) (3 / 5 * (radius A * ρ))
        (-(3 * h * (radius A * ρ))) (-(h / 2 * (radius A * ρ)))) κ (κ * (radius A * ρ) ^ 2) →
      ∃ Q : Cut, InWindow A o x ρ h κ Q ∧ Q.θ = θl ∧ ∀ d : R2d, Q.Skew d → GenDir A d →
        volume.real (topPart A Q \ Q.lowD d) - √3 / 2 * ((kept A Q).card : ℝ) + √3 / 4 * ((keptRim A Q).card : ℝ) ≤
          exIn 𝒯 (Metric.closedBall (o + radius A • e x) (radius A * ((1 / 2 + 8 * h) * ρ))) + C₁ * h * (radius A * ρ))
    (hmove : ∀ (x' : ℝ) (Q : Cut), InWindow A o x' ρ h κ Q → tiltDist Q.θ (x' - π / 2 + (β - (x - π / 2))) ≤ κ₀ → ∀ (θ : ℝ) (o₀ d : R2d),
      |θ - Q.θ| * (radius A * ρ) ≤ κ₀ → Q.Skew (rot (Q.θ - θ) d) →
        ∃ (K : Finset R2d) (Kb : Set R2d), Sep (K : Set R2d) ∧ K.card = (kept A Q).card ∧ (∀ p ∈ K, p ∈ interior (hull A)) ∧
          (∀ p ∈ K, |wpos A o x' p| ≤ radius A * ρ * (1 / 2 - h) + S + 1 ∧ -(4 * h * (radius A * ρ)) ≤ wlvl A o x' p) ∧ volume Kb ≠ ⊤ ∧
          (∀ z ∈ hull A, ∀ y ∈ unitLattice θ o₀, z - y ∈ dT θ d → (∃ p ∈ K, dist y p < 1) → z ∈ Kb) ∧
          (∀ z ∈ hull A, ∀ y ∈ unitLattice θ o₀, z - y ∈ dT θ d → y ∉ interior (hull A) → |wpos A o x' z| ≤ radius A * ρ * (1 / 2 - h) →
            -(h / 4 * (radius A * ρ)) ≤ wlvl A o x' z → z ∈ Kb) ∧
          volume.real Kb ≤ volume.real (topPart A Q \ Q.lowD (rot (Q.θ - θ) d)) + C₂ * (h + h) * (radius A * ρ))
    (hm : exIn 𝒯 (Metric.closedBall (o + radius A • e x) (radius A * ((1 / 2 + 8 * h) * ρ))) ≤ (m + h * ρ) * radius A) :
    WindowStep A o x ρ h S θ (m + (C₁ + 2 * C₂ + 1) * h * ρ) := by
  classical
  obtain ⟨y, j, hy1, hy2⟩ := exists_offset θl θ
  rw [hy1, unitLattice_add_int_mul] at hfit
  rw [hy2] at htl
  obtain ⟨Q, hQ, hQθ, hcount⟩ := hkept (θ + y) ol hfit
  have hyκ : |y| ≤ κ := by
    have := mul_le_mul_of_nonneg_right hL1 (abs_nonneg y)
    linarith
  have hκ0 : 0 ≤ κ := (abs_nonneg y).trans hyκ
  have htilt : tiltDist Q.θ (x - π / 2 + (β - (x - π / 2))) ≤ κ₀ := by
    rw [hQθ, add_sub_cancel]
    refine (tiltDist_le_abs _ _).trans ?_
    rw [show θ + y - β = y + (θ - β) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hturn : |θ - Q.θ| * (radius A * ρ) ≤ κ₀ := by
    rw [hQθ, sub_add_cancel_left, abs_neg, mul_comm]
    linarith
  refine ⟨Q.θ - θ, fun o₀ d hsk hgen => ?_⟩
  have hskQ : Q.Skew (rot (Q.θ - θ) d) := skew_congr (Q' := Q) (add_sub_cancel θ Q.θ) hsk
  obtain ⟨K, Kb, k1, k2, k3, k4, k5, k6, k7, k8⟩ := hmove x Q hQ htilt θ o₀ d hturn hskQ
  refine ⟨K, Kb, keptRim A Q, k1, k3, k4, k5, k6, k7, fun p hp hpf hp1 hp2 => ?_, ?_⟩
  · rw [Mv.wpos_eq hQ, ← Mv.half_eq hQ] at hp1
    rw [Mv.wlvl_eq hQ] at hp2
    refine Finset.mem_filter.2 ⟨hp, ⟨hp1, Or.inl ?_⟩, hpf⟩
    have := hQ.hi
    linarith
  · have h1 := hcount _ hskQ hgen
    rw [k2]
    have h2 : (m + (C₁ + 2 * C₂ + 1) * h * ρ) * radius A =
        (m + h * ρ) * radius A + C₁ * h * (radius A * ρ) + C₂ * (h + h) * (radius A * ρ) := by ring
    rw [h2]
    linarith
end WinAt
theorem windowAt : WindowAt := by
  obtain ⟨C₁, hC₁, H₁⟩ := keptCount
  obtain ⟨C₂, hC₂, H₂⟩ := windowMove
  refine ⟨C₁ + 2 * C₂ + 1, by positivity, fun h hh hh8 A hA L hround i θ hθ hθd => ?_⟩
  obtain ⟨κ₁, hκ₁, H₁⟩ := H₁ h hh hh8
  filter_upwards [collarSmall h hh hh8 A hA L i, WinAt.ae_goodTilt (L.θ i)] with x hcol hgood hx
  obtain ⟨κ₀, hκ₀, S, hS, ρ₀, hρ₀, H₂⟩ := H₂ _ h h hgood hh hh8 hh hh8
  obtain ⟨κ, hκd⟩ : ∃ κ, κ = min κ₁ (κ₀ / 2) := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκd]; exact lt_min hκ₁ (by positivity)
  have hκ1 : κ ≤ κ₁ := by rw [hκd]; exact min_le_left _ _
  have hκ2 : κ ≤ κ₀ / 2 := by rw [hκd]; exact min_le_right _ _
  filter_upwards [hcol hx κ hκ, Ioc_mem_nhdsGT (lt_min hρ₀ (show 0 < h / 10 by positivity))] with ρ hfit hρ
  have hρ1 : 0 < ρ := hρ.1
  obtain ⟨D₁, H₁⟩ := H₁ κ ρ hκ hκ1 hρ1 (hρ.2.trans (min_le_right _ _))
  obtain ⟨D₂, H₂⟩ := H₂ κ ρ hκ (hκ2.trans (by linarith)) hρ1 (hρ.2.trans (min_le_left _ _))
  have hlim := hA.limData L
  refine ⟨S, hS, ?_⟩
  filter_upwards [hfit, hround, hA.diam.eventually_ge_atTop D₁, hA.diam.eventually_ge_atTop D₂, hA.radius_top.eventually_ge_atTop (1 / ρ),
    hA.radius_top.eventually_gt_atTop (12 / (h * ρ)), Metric.tendsto_nhds.1 hθ (κ₀ / 2) (by positivity),
    hlim.exMeet_lt (y := e x) (s := (1 / 2 + 8 * h) * ρ) (η := h * ρ) (by positivity) (by positivity)]
    with n ⟨θl, ol, hf, htl⟩ hr hD1 hD2 hR1 hR2 hθn hm
  obtain ⟨k, v, hH⟩ := isBareHoop_iff.1 (hA.bare n)
  rw [div_le_iff₀ hρ1] at hR1
  rw [div_lt_iff₀ (by positivity)] at hR2
  rw [Real.dist_eq] at hθn
  refine WinAt.step (κ := κ) (κ₀ := κ₀) (𝒯 := L.tri n) (β := L.θ i) hκ2 hR1 (by linarith) hθn.le hf (le_trans ?_ htl)
    (H₁ (A n) k v (L.o n) (L.tri n) hH (hA.opt n) hr (L.del n) hD1 x) (H₂ (A n) k v (L.o n) hH hr hD2)
    ((WinAt.exIn_le (L.del n) (hlim.adm n) _).trans hm.le)
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have h1 := tiltDist_triangle θl (L.dir i n) (θ n)
  rw [tiltDist_comm (L.dir i n) (θ n), hθd n, add_zero] at h1
  exact h1
end
end E99Hoop.Exchange
end

section -- E99Hoop.Price.Closed
open scoped EuclideanGeometry
namespace E99Hoop
theorem pairPrice_of_wave {b : ℝ} (hb : 0 < b) (hw : ExistsWave b) : PairPrice b := pairPrice hb hw oneLatticeChain latticeUnique
theorem rimFloor_of_wave {b : ℝ} (hw : ExistsWave b) : RimFloor b := rimFloor hw oneLatticeDisk_large oneLatticeChain latticeUnique
theorem erdos_99_of_wave (h1 : OneLargeCell) (h2 : CommonCorner) (h3 : HoopOfCommonCorner) (hw : ExistsWave 0.2044)
    (hE : Exchange) (hP : RimPrice 0.2044) (hG : RimPrice30)
    (hW : WallBasics) (hC : WallCert) (hS : CStarFloor 0.2044) (hN : WallNear30Half) : Erdos99.erdos_99_prop :=
  erdos_99_of_waves h1 h2 h3 oneLatticeDisk_large oneLatticeChain latticeUnique hw hE hP hG hW hC hS hN
end E99Hoop
end

section -- E99Hoop.Zigzag.Supply
open scoped EuclideanGeometry
open Real Filter
namespace E99Hoop
namespace Zigzag
noncomputable section
namespace Rd
variable {S : Para} {ν : R2d}
theorem Win.mono {n : ℕ} {α c c' : ℝ} (h : S.Win n α c) (hc : c ≤ c') : S.Win n α c' := by
  obtain ⟨Y, 𝒯, ℓ, h1, h2, h3, h4, h5⟩ := h
  exact ⟨Y, 𝒯, ℓ, h1, h2, h3, h4, h5.trans (mul_le_mul_of_nonneg_right hc (by linarith))⟩
theorem Supplied.mono {c c' : ℝ} (h : S.Supplied ν c) (hc : c ≤ c') : S.Supplied ν c' := by
  intro ε hε
  filter_upwards [h ε hε] with n ⟨α, h1, h2⟩
  exact ⟨α, h1, Win.mono h2 (by linarith)⟩
theorem supplied_price (hne : ∃ c, S.Supplied ν c) : S.Supplied ν (S.price ν) := by
  intro ε hε
  obtain ⟨c, hc, h1⟩ := exists_lt_of_csInf_lt (s := {c | S.Supplied ν c}) hne (show S.price ν < S.price ν + ε / 2 by linarith)
  have hc' : S.Supplied ν c := hc
  filter_upwards [hc' (ε / 2) (by linarith)] with n ⟨α, h2, h3⟩
  exact ⟨α, by linarith, Win.mono h3 (by linarith)⟩
theorem not_supplied {c : ℝ} (hb : BddBelow {c | S.Supplied ν c}) (hc : c < S.price ν) : ¬ S.Supplied ν c :=
  fun h => absurd (csInf_le hb h) (not_le.2 hc)
theorem floor_of_lt {c : ℝ} (hb : BddBelow {c | S.Supplied ν c}) (hc : c < S.price ν) :
    ∃ ε > 0, ∀ᶠ n in (S.𝒰 : Filter ℕ), ∀ α : ℝ, dist (e (α + π / 2)) ν ≤ ε → ¬ S.Win n α (c + ε) := by
  have h := not_supplied hb hc
  unfold Para.Supplied at h
  push Not at h
  obtain ⟨ε, hε, h1⟩ := h
  exact ⟨ε, hε, h1⟩
theorem price_lsc {c : ℝ} (hb : BddBelow {c | S.Supplied ν c}) (hc : c < S.price ν) :
    ∃ ε > 0, ∀ ν' : R2d, (∃ c', S.Supplied ν' c') → dist ν' ν ≤ ε → c ≤ S.price ν' := by
  obtain ⟨ε, hε, h1⟩ := floor_of_lt hb hc
  refine ⟨ε / 2, by linarith, fun ν' hne hd => le_csInf hne fun c' hc' => ?_⟩
  by_contra h2
  have h3 : S.Supplied ν' c' := hc'
  obtain ⟨n, h4, α, h5, h6⟩ := (Filter.Eventually.and h1 (h3 (ε / 2) (by linarith))).exists
  exact h4 α ((dist_triangle _ ν' _).trans (by linarith)) (Win.mono h6 (by linarith))
theorem Ok.mono {τ₀ η₁ L₁ r η₁' L₁' r' : ℝ} (h : S.Ok τ₀ η₁ L₁ r) (h1 : η₁ ≤ η₁') (h2 : L₁' ≤ L₁) (h3 : r ≤ r') : S.Ok τ₀ η₁' L₁' r' where
  η_pos := h.η_pos
  η_le := h.η_le.trans h1
  h_pos := h.h_pos
  h_le := h.h_le
  le_h := h.le_h
  L_ge := h2.trans h.L_ge
  B_nonneg := h.B_nonneg
  H_top := h.H_top
  tilt := h.tilt.mono fun _ h4 => h4.trans h3
theorem tilt_pos {τ₀ : ℝ} (h : NoCoincidence τ₀) : 0 < tiltDist τ₀ 0 := by
  refine lt_of_le_of_ne (tiltDist_nonneg _ _) fun h0 => ?_
  obtain ⟨x, k, h1, h2⟩ := exists_offset τ₀ 0
  rw [← h0] at h2
  have hx : x = 0 := abs_eq_zero.1 h2.symm
  have h3 : latVec τ₀ = latVec 0 := by rw [h1, hx, add_zero, latVec_add_int_mul]
  have h4 : (!₂[0, 2 / √3] : R2d) ∈ dualLat 0 := by
    rw [mem_dualLat_iff]
    refine ⟨⟨0, ?_⟩, 1, ?_⟩
    · rw [inner_eq]
      simp
    · rw [inner_eq]
      simp [Real.sin_pi_div_three]
  have h6 : (!₂[0, 2 / √3] : R2d) ∈ dualLat τ₀ := by
    rw [mem_dualLat, h3]
    exact h4
  have h7 := congrArg (fun v : R2d => v 1) (h _ h4 h6)
  simp at h7
def CheapWindow : Prop :=
  ∃ C L : ℝ, 0 ≤ C ∧ ∀ (α ℓ h η t : ℝ), 0 < h → h ≤ 1 → 0 ≤ η → 1 ≤ ℓ → L ≤ h * ℓ →
    ∃ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)), IsWindow Y 𝒯 α ℓ h η t ∧ windowEx 𝒯 α ℓ h ≤ C * ℓ
theorem low_numbers {b K C ω ω₀ η h ℓ x : ℝ} (hb : 0 < b) (hK : K = |C|) (hω₀ : 0 < ω₀) (hω : ω₀ / 2 ≤ ω) (hh : 0 < h) (hhη : h ≤ η)
    (hη : η * (16 * (K + 1)) ≤ b) (hℓ : 4 * K * (2 / ω₀ + 1) / b ≤ ℓ) (hℓ1 : 1 ≤ ℓ)
    (hx : b * ℓ - C * (1 / ω + η * ℓ + η * h * ℓ ^ 2 / (h * ℓ) + h * ℓ + 1) ≤ x) : b / 2 * ℓ ≤ x := by
  have hK0 : 0 ≤ K := hK ▸ abs_nonneg C
  have h0 : 0 < ℓ := by linarith
  have h1 : η * h * ℓ ^ 2 / (h * ℓ) = η * ℓ := by field_simp
  have h2 : 1 / ω ≤ 2 / ω₀ := by
    rw [div_le_div_iff₀ (by linarith) hω₀]
    linarith
  have h3 : h * ℓ ≤ η * ℓ := mul_le_mul_of_nonneg_right hhη h0.le
  have h4 : 0 ≤ 1 / ω := one_div_nonneg.2 (by linarith)
  have h5 : 0 < h * ℓ := mul_pos hh h0
  rw [h1] at hx
  set E := 1 / ω + η * ℓ + η * ℓ + h * ℓ + 1 with hE
  have h6 : E ≤ 2 / ω₀ + 1 + 3 * (η * ℓ) := by linarith
  have h7 : C * E ≤ K * (2 / ω₀ + 1 + 3 * (η * ℓ)) :=
    (mul_le_mul_of_nonneg_right (hK ▸ le_abs_self C) (by linarith)).trans (mul_le_mul_of_nonneg_left h6 hK0)
  rw [div_le_iff₀ hb] at hℓ
  have h8 : η * (16 * (K + 1)) * ℓ ≤ b * ℓ := mul_le_mul_of_nonneg_right hη h0.le
  have h9 : 0 ≤ η * ℓ := by linarith
  have h10 : K * (2 / ω₀ + 1 + 3 * (η * ℓ)) = K * (2 / ω₀ + 1) + 3 * (K * (η * ℓ)) := by ring
  have h11 : η * (16 * (K + 1)) * ℓ = 16 * (K * (η * ℓ)) + 16 * (η * ℓ) := by ring
  have h12 : 4 * K * (2 / ω₀ + 1) = 4 * (K * (2 / ω₀ + 1)) := by ring
  have h13 : 0 ≤ K * (η * ℓ) := mul_nonneg hK0 h9
  rw [h12] at hℓ
  rw [h11] at h8
  rw [h10] at h7
  linarith
theorem tilt_ge {θ θ' t τ₀ ω₀ x r : ℝ} (hω : ω₀ = tiltDist τ₀ 0) (h1 : tiltDist θ 0 ≤ x) (h2 : tiltDist θ' t ≤ x) (h3 : |t - τ₀| ≤ r)
    (h4 : 2 * x + r ≤ ω₀ / 2) : ω₀ / 2 ≤ tiltDist θ θ' := by
  have h5 := tiltDist_triangle τ₀ t 0
  have h6 := tiltDist_triangle t θ' 0
  have h7 := tiltDist_triangle θ' θ 0
  have h8 := tiltDist_le_abs t τ₀
  rw [tiltDist_comm τ₀ t] at h5
  rw [tiltDist_comm t θ'] at h6
  rw [tiltDist_comm θ' θ] at h7
  linarith
end Rd
end
end Zigzag
end E99Hoop
noncomputable section
open E99Hoop
open E99Hoop.Zigzag
open E99Hoop.Zigzag.Rd
variable {S : Para} {ν : R2d}
theorem E99Hoop.Zigzag.priceBounds_of {b : ℝ} (hb : 0 < b) (hlow : WindowLower b) (hcheap : CheapWindow) : PriceBounds b := by
  obtain ⟨σ₀, hσ₀, C, hlow⟩ := hlow
  obtain ⟨Cc, Lc, hCc, hcheap⟩ := hcheap
  obtain ⟨K, hK⟩ : ∃ K, K = |C| := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ abs_nonneg C
  refine ⟨min (min (1 / 8) σ₀) (b / (16 * (K + 1))), by positivity, Cc, fun τ₀ hτ₀ η hη hη1 => ?_⟩
  obtain ⟨ω₀, hω⟩ : ∃ ω₀, ω₀ = tiltDist τ₀ 0 := ⟨_, rfl⟩
  have hω₀ : 0 < ω₀ := hω ▸ tilt_pos hτ₀
  have hη8 : η ≤ 1 / 8 := hη1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hησ : η ≤ σ₀ := hη1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hηb : η * (16 * (K + 1)) ≤ b := (le_div_iff₀ (by positivity)).1 (hη1.trans (min_le_right _ _))
  have p1 : 0 < 8 / ω₀ := by positivity
  have p2 : 0 ≤ 4 * K * (2 / ω₀ + 1) / b := by positivity
  refine ⟨100 + 8 / ω₀ + 4 * K * (2 / ω₀ + 1) / b, ω₀ / 4, by linarith, fun S hSη hS ν hν => ?_⟩
  have hh := hS.h_pos
  have hhη : S.h ≤ η := hSη ▸ hS.h_le
  have hL := hS.L_ge
  have hsup : S.Supplied ν Cc := by
    intro ε hε
    obtain ⟨β, -, hβ⟩ := exists_e_eq hν
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = max 1 (max S.L Lc / S.h) := ⟨_, rfl⟩
    have h1 : 1 ≤ ℓ := hℓ ▸ le_max_left _ _
    have h2 : max S.L Lc ≤ S.h * ℓ := by
      rw [mul_comm]
      exact (div_le_iff₀ hh).1 (hℓ ▸ le_max_right _ _)
    filter_upwards [hS.H_top.eventually_ge_atTop (ℓ * (1 + S.B) / S.η)] with n hn
    obtain ⟨Y, 𝒯, h3, h4⟩ := hcheap (β - π / 2) ℓ S.h S.η (S.t n) hh (by linarith) hS.η_pos.le h1 ((le_max_right _ _).trans h2)
    refine ⟨β - π / 2, ?_, Y, 𝒯, ℓ, h1, (le_max_left _ _).trans h2, ?_, h3, h4.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))⟩
    · rw [sub_add_cancel, ← hβ, dist_self]
      exact hε.le
    · rw [mul_comm S.η]
      exact (div_le_iff₀ hS.η_pos).1 hn
  have hlb : ∀ c, S.Supplied ν c → b / 2 ≤ c := by
    intro c hc
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, ⟨α, -, Y, 𝒯, ℓ, h1, h2, -, h4, h5⟩, h6⟩ := ((hc ε hε).and hS.tilt).exists
    rw [hSη] at h4
    have h7 : S.h * ℓ ≤ ℓ := mul_le_of_le_one_left (by linarith) (by linarith)
    have h8 : 0 < ℓ := by linarith
    obtain ⟨θ, o, h9, h10⟩ := h4.up
    obtain ⟨θ', o', h11, h12⟩ := h4.low
    have h13 : η / ℓ ≤ ω₀ / 8 := by
      have q1 : 8 / ω₀ ≤ ℓ := by linarith
      rw [div_le_iff₀ hω₀] at q1
      rw [div_le_iff₀ h8]
      nlinarith
    have h14 : ω₀ / 2 ≤ tiltDist θ θ' := tilt_ge hω h9 h11 h6 (by linarith)
    have h15 := hlow Y 𝒯 h4.sep h4.del 0 α ℓ S.h η (η * S.h * ℓ ^ 2) θ θ' o o' h1 hh (by linarith) (by linarith) hη.le hησ (by positivity)
      (by linarith) h4.clean h10 h12
    have h16 : b / 2 * ℓ ≤ (c + ε) * ℓ := (low_numbers hb hK hω₀ h14 hh hhη hηb (by linarith) h1 h15).trans h5
    exact le_of_mul_le_mul_right h16 h8
  exact ⟨supplied_price ⟨_, hsup⟩, le_csInf ⟨_, hsup⟩ hlb, csInf_le ⟨b / 2, hlb⟩ hsup⟩
end
namespace E99Hoop
namespace Zigzag
noncomputable section
namespace Rd
variable {S : Para} {ν : R2d}
end Rd
end
end Zigzag
end E99Hoop
end

section -- E99Hoop.Zigzag.WallCount
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Zigzag
namespace Wc
open Exchange
noncomputable section
variable {τ : ℝ} {P₀ P₁ : Set R2d} {g : R2d → ℝ} {W : Set R2d} {D : ℝ}
theorem useQ_low (hS : SawData g W D) {q : R2d} (hq : q ∈ useQ τ g W) : q 1 < -2 := by
  by_contra h
  have h1 := hS.top q (not_lt.1 h)
  have h2 := hq.2.1
  linarith
theorem useP_high (hS : SawData g W D) {p : R2d} (hp : p ∈ useP g W) : -D < p 1 := by
  by_contra h
  have h1 := hS.bot p (not_lt.1 h)
  have h2 := hp.2.2.1
  linarith
theorem dist_useP_useQ (hS : SawData g W D) {p q : R2d} (hp : p ∈ useP g W) (hq : q ∈ useQ τ g W) : 1 ≤ dist p q := by
  have h1 := (le_abs_self _).trans (hS.lip p q)
  have h2 := hp.2.2.1
  have h3 := hq.2.1
  linarith
theorem sep_sawX (hS : SawData g W D) : Sep (sawX τ g W) := by
  rintro p (hp | hp | hp) q (hq | hq | hq) hne
  · exact hS.sep p hp q hq hne
  · rw [dist_comm]
    exact hq.2.2.2 p hp
  · rw [dist_comm]
    exact hq.2.2 p hp
  · exact hp.2.2.2 q hq
  · exact sep_unitLattice 0 0 p hp.1 q hq.1 hne
  · exact dist_useP_useQ hS hp hq
  · exact hp.2.2 q hq
  · rw [dist_comm]
    exact dist_useP_useQ hS hq hp
  · exact sep_unitLattice τ 0 p hp.1 q hq.1 hne
theorem sawX_nonpos (hS : SawData g W D) {p : R2d} (hp : p ∈ sawX τ g W) : p 1 ≤ 0 := by
  rcases hp with hp | hp | hp
  · linarith [hS.deep p hp]
  · exact hp.2.1
  · linarith [useQ_low hS hp]
theorem mem_useQ_of_deep (hS : SawData g W D) {q : R2d} (hq : q ∈ unitLattice τ 0) (h : q 1 < -D) : q ∈ useQ τ g W := by
  refine ⟨hq, hS.bot q h.le, fun w hw => ?_⟩
  have h1 := hS.high w hw
  have h2 := (LatK.abs_coord_le (q - w)).2
  rw [PiLp.sub_apply, ← dist_eq_norm] at h2
  linarith [neg_abs_le (q 1 - w 1)]
theorem isWall_sawX (hS : SawData g W D) : IsWallBelow (unitLattice τ 0) (sawX τ g W) D := by
  refine ⟨sep_sawX hS, fun p hp => sawX_nonpos hS hp, fun p hp => ⟨?_, fun h => Or.inr (Or.inr (mem_useQ_of_deep hS h hp))⟩⟩
  rintro (h | h | h)
  · linarith [hS.high p h]
  · linarith [useP_high hS h]
  · exact h.1
theorem row_mem (m : ℤ) : (!₂[(m : ℝ), 0] : R2d) ∈ unitLattice 0 0 := by
  rw [mem_unitLattice]
  refine ⟨m, 0, ?_⟩
  refine ext2 ?_ ?_ <;> simp
theorem row_mem_useP (hS : SawData g W D) (m : ℤ) : (!₂[(m : ℝ), 0] : R2d) ∈ useP g W := by
  have h0 : (!₂[(m : ℝ), 0] : R2d) 1 = 0 := rfl
  refine ⟨row_mem m, h0.le, hS.top _ (by rw [h0]; norm_num), fun w hw => ?_⟩
  have h1 := hS.deep w hw
  have h2 := (LatK.abs_coord_le ((!₂[(m : ℝ), 0] : R2d) - w)).2
  rw [PiLp.sub_apply, ← dist_eq_norm, h0] at h2
  linarith [le_abs_self (0 - w 1)]
theorem hasRow_sawX (hS : SawData g W D) : HasRow (sawX τ g W) := fun m => Or.inr (Or.inl (row_mem_useP hS m))
def uncS (τ : ℝ) (P₀ P₁ : Set R2d) (g : R2d → ℝ) (W : Set R2d) (N : ℝ) : Set R2d := unc τ P₀ P₁ g W ∩ {z | 0 ≤ z 0 ∧ z 0 ≤ N}
theorem uncS_ne_top (h1 : Tile τ P₁) (hS : SawData g W D) (N : ℝ) : volume (uncS τ P₀ P₁ g W N) ≠ ⊤ := by
  have hsub : uncS τ P₀ P₁ g W N ⊆ rect 0 N (-(D + 1)) 0 := by
    rintro z ⟨⟨h2, -, h3⟩, h4⟩
    refine ⟨h4, ?_, h2.le⟩
    by_contra h5
    obtain ⟨q, hq, hzq⟩ := h1.cover 0 z
    have h6 := abs_le.1 (h1.coord_le (x := q) (z := z) hzq).2
    exact h3 q (mem_useQ_of_deep hS hq (by linarith [h6.1])) hzq
  refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
  rw [volume_rect]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
theorem area_le (h0 : Tile 0 P₀) (h1 : Tile τ P₁) (hS : SawData g W D) {K N : ℝ} (hK : 1 ≤ K) (hN : 0 ≤ N) {AP AQ : Finset R2d}
    (mP : ∀ p ∈ useP g W, p ∈ rect (-1) (N + 1) (-(D + K + 1)) 0 → p ∈ AP) (mQ : ∀ q ∈ useQ τ g W, q ∈ rect (-1) (N + 1) (-(D + K + 1)) 0 → q ∈ AQ) :
    N * (D + K / 2) ≤ volume.real (uncS τ P₀ P₁ g W N) + ∑ x ∈ AP, (∫ z in cellAt P₀ x ∩ low, rmp D K z) + ∑ x ∈ AQ, ∫ z in cellAt P₁ x ∩ low, rmp D K z := by
  have k0 : 0 < K := by linarith
  have hD := hS.D_ge
  have hUfin := uncS_ne_top (P₀ := P₀) h1 hS N
  set U := toMeasurable volume (uncS τ P₀ P₁ g W N) with hU
  have hUm : MeasurableSet U := measurableSet_toMeasurable _ _
  have hUv : volume U = volume (uncS τ P₀ P₁ g W N) := measure_toMeasurable _
  have hUi : Integrable (U.indicator fun _ => (1 : ℝ)) := (integrable_indicator_iff hUm).2 (integrableOn_const (by rw [hUv]; exact hUfin))
  have cellI : ∀ {θ : ℝ} {P : Set R2d}, Tile θ P → ∀ x, MeasurableSet (cellAt P x ∩ low) ∧ Integrable ((cellAt P x ∩ low).indicator (rmp D K)) := fun h x => by
    have m := (h.measurableSet_cellAt x).inter measurableSet_low
    exact ⟨m, (integrable_indicator_iff m).2 (integrableOn_rmp D K (ne_top_of_le_ne_top (cell_ne_top h x) (measure_mono Set.inter_subset_left)))⟩
  have hPi : Integrable fun z => ∑ x ∈ AP, (cellAt P₀ x ∩ low).indicator (rmp D K) z := integrable_finsetSum AP fun x _ => (cellI h0 x).2
  have hQi : Integrable fun z => ∑ x ∈ AQ, (cellAt P₁ x ∩ low).indicator (rmp D K) z := integrable_finsetSum AQ fun x _ => (cellI h1 x).2
  have hu := integral_under_ramp (T := D) (K := K) (D := D + K) (by linarith) k0 le_rfl 0 hN
  have hline : ∀ᵐ z : R2d, z ∉ rect 0 N 0 0 := by
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    rw [volume_rect, sub_self, ENNReal.ofReal_zero, mul_zero]
  have nn : ∀ (S : Set R2d) (z : R2d), 0 ≤ S.indicator (rmp D K) z := fun S z => Set.indicator_nonneg (fun z _ => rmp_nonneg D K z) z
  have key : ∀ᵐ z : R2d, (Set.Ico 0 (0 + N)).indicator (fun _ => (1 : ℝ)) (z 0) * (Set.Icc (-(D + K)) 0).indicator (fun y => ramp D K (-y)) (z 1) ≤
      U.indicator (fun _ => (1 : ℝ)) z + ∑ x ∈ AP, (cellAt P₀ x ∩ low).indicator (rmp D K) z + ∑ x ∈ AQ, (cellAt P₁ x ∩ low).indicator (rmp D K) z := by
    filter_upwards [hline] with z hz
    have a1 : 0 ≤ U.indicator (fun _ => (1 : ℝ)) z := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have a2 : 0 ≤ ∑ x ∈ AP, (cellAt P₀ x ∩ low).indicator (rmp D K) z := Finset.sum_nonneg fun x _ => nn _ z
    have a3 : 0 ≤ ∑ x ∈ AQ, (cellAt P₁ x ∩ low).indicator (rmp D K) z := Finset.sum_nonneg fun x _ => nn _ z
    by_cases c0 : z 0 ∈ Set.Ico 0 (0 + N)
    swap
    · rw [Set.indicator_of_notMem c0, zero_mul]
      linarith
    by_cases c1 : z 1 ∈ Set.Icc (-(D + K)) 0
    swap
    · rw [Set.indicator_of_notMem c1, mul_zero]
      linarith
    rw [Set.indicator_of_mem c0, Set.indicator_of_mem c1, one_mul]
    rw [zero_add] at c0
    have hz1 : z 1 < 0 := lt_of_le_of_ne c1.2 fun h => hz ⟨⟨c0.1, c0.2.le⟩, h.ge, h.le⟩
    change rmp D K z ≤ _
    have near : ∀ {θ : ℝ} {P : Set R2d}, Tile θ P → ∀ x : R2d, x 1 ≤ 0 → z - x ∈ P → x ∈ rect (-1) (N + 1) (-(D + K + 1)) 0 := fun h x hx hzx => by
      obtain ⟨d0, d1⟩ := h.coord_le (x := x) (z := z) hzx
      rw [abs_le] at d0 d1
      exact ⟨⟨by linarith [c0.1, d0.2], by linarith [c0.2, d0.1]⟩, by linarith [c1.1, d1.2], hx⟩
    by_cases hP : ∃ p ∈ useP g W, z - p ∈ P₀
    · obtain ⟨p, hp, hzp⟩ := hP
      have h2 := Finset.single_le_sum (f := fun x => (cellAt P₀ x ∩ low).indicator (rmp D K) z) (fun x _ => nn _ z) (mP p hp (near h0 p hp.2.1 hzp))
      have h3 : (cellAt P₀ p ∩ low).indicator (rmp D K) z = rmp D K z := Set.indicator_of_mem (show z ∈ cellAt P₀ p ∩ low from ⟨hzp, hz1⟩) _
      simp only [h3] at h2
      linarith
    · by_cases hQ : ∃ q ∈ useQ τ g W, z - q ∈ P₁
      · obtain ⟨q, hq, hzq⟩ := hQ
        have h2 := Finset.single_le_sum (f := fun x => (cellAt P₁ x ∩ low).indicator (rmp D K) z) (fun x _ => nn _ z)
          (mQ q hq (near h1 q (by linarith [useQ_low hS hq]) hzq))
        have h3 : (cellAt P₁ q ∩ low).indicator (rmp D K) z = rmp D K z := Set.indicator_of_mem (show z ∈ cellAt P₁ q ∩ low from ⟨hzq, hz1⟩) _
        simp only [h3] at h2
        linarith
      · push Not at hP hQ
        have h2 : z ∈ U := subset_toMeasurable _ _ ⟨⟨hz1, hP, hQ⟩, c0.1, c0.2.le⟩
        rw [Set.indicator_of_mem h2]
        linarith [rmp_le_one D K z]
  have hHi : Integrable fun z : R2d => (Set.Ico 0 (0 + N)).indicator (fun _ => (1 : ℝ)) (z 0) * (Set.Icc (-(D + K)) 0).indicator (fun y => ramp D K (-y)) (z 1) := by
    have c0 : Measurable fun z : R2d => z 0 := by fun_prop
    have c1 : Measurable fun z : R2d => z 1 := by fun_prop
    have c : Continuous fun y => ramp D K (-y) := (continuous_ramp D K).comp continuous_neg
    have m := ((measurable_const.indicator measurableSet_Ico : Measurable ((Set.Ico 0 (0 + N)).indicator fun _ => (1 : ℝ))).comp c0).mul
      ((c.measurable.indicator (measurableSet_Icc (a := -(D + K)) (b := 0))).comp c1)
    refine ((hUi.add hPi).add hQi).mono' m.aestronglyMeasurable ?_
    filter_upwards [key] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (Set.indicator_nonneg (fun _ _ => ramp_nonneg _ _ _) _))]
    exact hz
  have hint := integral_mono_ae hHi ((hUi.add hPi).add hQi) key
  rw [hu] at hint
  refine hint.trans (le_of_eq ?_)
  refine (integral_add (hUi.add hPi) hQi).trans ?_
  congr 1
  · refine (integral_add hUi hPi).trans ?_
    congr 1
    · rw [integral_indicator hUm, setIntegral_const, smul_eq_mul, mul_one, measureReal_def, hUv, measureReal_def]
    · rw [integral_finsetSum _ fun x _ => (cellI h0 x).2]
      exact Finset.sum_congr rfl fun x _ => integral_indicator (cellI h0 x).1
  · rw [integral_finsetSum _ fun x _ => (cellI h1 x).2]
    exact Finset.sum_congr rfl fun x _ => integral_indicator (cellI h1 x).1
theorem row_count (hS : SawData g W D) {N H : ℝ} (hH : 0 ≤ H) {AP : Finset R2d} (mP : ∀ p ∈ useP g W, p ∈ rect (-1) (N + 1) (-H) 0 → p ∈ AP) :
    N ≤ ∑ x ∈ AP, onRow x := by
  classical
  set f : ℕ → R2d := fun m => !₂[(m : ℝ), 0] with hf
  have hinj : Function.Injective f := fun a b h => by
    have h1 := congrArg (fun v : R2d => v 0) h
    have h2 : (a : ℝ) = b := h1
    exact_mod_cast h2
  have hsub : (Finset.range ⌈N⌉₊).image f ⊆ AP.filter fun x => x 1 = 0 := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hx
    have h1 : (m : ℝ) < N := Nat.lt_ceil.1 (Finset.mem_range.1 hm)
    have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h3 : f m 0 = m := rfl
    have h4 : f m 1 = 0 := rfl
    have h5 : f m ∈ useP g W := by
      have := row_mem_useP hS (m : ℤ)
      rwa [Int.cast_natCast] at this
    refine Finset.mem_filter.2 ⟨mP _ h5 ⟨⟨?_, ?_⟩, ?_, ?_⟩, h4⟩
    · rw [h3]; linarith
    · rw [h3]; linarith
    · rw [h4]; linarith
    · exact h4.le
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at h1
  have h2 : ∑ x ∈ AP, onRow x = ((AP.filter fun x => x 1 = 0).card : ℝ) := by
    unfold onRow
    rw [Finset.sum_boole]
  rw [h2]
  exact (Nat.le_ceil N).trans (by exact_mod_cast h1)
theorem stretch_le (h0 : Tile 0 P₀) (h1 : Tile τ P₁) (hS : SawData g W D) {K N : ℝ} (hK : 1 ≤ K) (hN : 0 ≤ N) :
    stretchCost (sawX τ g W) D K 0 N ≤
      volume.real (uncS τ P₀ P₁ g W N) - √3 / 2 * ({p ∈ W | 0 ≤ p 0 ∧ p 0 < N}.ncard : ℝ) + (28 * (N / K) + 6 * (D + K) + 100) := by
  classical
  have k0 : 0 < K := by linarith
  have hD := hS.D_ge
  have hsep := sep_sawX (τ := τ) hS
  have sP : useP g W ⊆ sawX τ g W := fun p hp => Or.inr (Or.inl hp)
  have sQ : useQ τ g W ⊆ sawX τ g W := fun p hp => Or.inr (Or.inr hp)
  have fP := rect_finite (hsep.mono sP) (-1) (N + 1) (-(D + K + 1)) 0
  have fQ := rect_finite (hsep.mono sQ) (-1) (N + 1) (-(D + K + 1)) 0
  have fW : {p ∈ W | 0 ≤ p 0 ∧ p 0 < N}.Finite := by
    refine (rect_finite hS.sep 0 N (-D) 0).subset ?_
    rintro p ⟨hp, h2, h3⟩
    exact ⟨hp, ⟨h2, h3.le⟩, by linarith [hS.high p hp], by linarith [hS.deep p hp]⟩
  have fB := strip_finite hsep (fun p hp => sawX_nonpos hS hp) 0 N (D + K)
  set AP := fP.toFinset with hAP
  set AQ := fQ.toFinset with hAQ
  set WN := fW.toFinset with hWN
  set B := fB.toFinset with hB
  have mP : ∀ p, p ∈ AP ↔ p ∈ useP g W ∧ p ∈ rect (-1) (N + 1) (-(D + K + 1)) 0 := fun p => by rw [hAP, Set.Finite.mem_toFinset]; rfl
  have mQ : ∀ p, p ∈ AQ ↔ p ∈ useQ τ g W ∧ p ∈ rect (-1) (N + 1) (-(D + K + 1)) 0 := fun p => by rw [hAQ, Set.Finite.mem_toFinset]; rfl
  have mW : ∀ p, p ∈ WN ↔ p ∈ W ∧ 0 ≤ p 0 ∧ p 0 < N := fun p => by rw [hWN, Set.Finite.mem_toFinset]; rfl
  have mB : ∀ p, p ∈ B ↔ p ∈ sawX τ g W ∧ 0 ≤ p 0 ∧ p 0 < 0 + N ∧ -(D + K) ≤ p 1 := fun p => by rw [hB, Set.Finite.mem_toFinset]; rfl
  have area := area_le h0 h1 hS hK hN (fun p hp h => (mP p).2 ⟨hp, h⟩) fun q hq h => (mQ q).2 ⟨hq, h⟩
  have sumP := sites_sum h0 (T := D) (by linarith) hK hN (hsep.mono fun x hx => sP ((mP x).1 hx).1) fun x hx => ((mP x).1 hx).2.1
  have sumQ := sites_sum h1 (T := D) (by linarith) hK hN (hsep.mono fun x hx => sQ ((mQ x).1 hx).1) fun x hx => ((mQ x).1 hx).2.1
  have row := row_count hS (H := D + K + 1) (by linarith) fun p hp h => (mP p).2 ⟨hp, h⟩
  have rowQ : 0 ≤ ∑ x ∈ AQ, onRow x := Finset.sum_nonneg fun x _ => by
    unfold onRow
    split_ifs <;> norm_num
  have dPQ : Disjoint AP AQ := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have h2 := dist_useP_useQ hS ((mP p).1 hp).1 ((mQ p).1 hq).1
    rw [dist_self] at h2
    linarith
  have dW : Disjoint WN (AP ∪ AQ) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have hw := ((mW p).1 hp).1
    rcases Finset.mem_union.1 hq with hq | hq
    · have h2 := ((mP p).1 hq).1.2.2.2 p hw
      rw [dist_self] at h2
      linarith
    · have h2 := ((mQ p).1 hq).1.2.2 p hw
      rw [dist_self] at h2
      linarith
  have hWr : ∑ x ∈ WN, ramp D K (-x 1) = ({p ∈ W | 0 ≤ p 0 ∧ p 0 < N}.ncard : ℝ) := by
    rw [Set.ncard_eq_toFinset_card _ fW, Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun p hp => ?_]
    · simp [hWN]
    · exact ramp_eq_one k0 (by linarith [hS.high p ((mW p).1 hp).1])
  set A := WN ∪ (AP ∪ AQ) with hA
  have hAs : ∑ x ∈ A, ramp D K (-x 1) = ({p ∈ W | 0 ≤ p 0 ∧ p 0 < N}.ncard : ℝ) + (∑ x ∈ AP, ramp D K (-x 1) + ∑ x ∈ AQ, ramp D K (-x 1)) := by
    rw [hA, Finset.sum_union dW, Finset.sum_union dPQ, hWr]
  have hAin : ∀ x ∈ A, x ∈ sawX τ g W ∧ x ∈ rect (-1) (N + 1) (-(D + K + 1)) 0 := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨hw, h2, h3⟩ := (mW x).1 hx
      exact ⟨Or.inl hw, ⟨by linarith, by linarith⟩, by linarith [hS.high x hw], by linarith [hS.deep x hw]⟩
    · rcases Finset.mem_union.1 hx with hx | hx
      · exact ⟨sP ((mP x).1 hx).1, ((mP x).1 hx).2⟩
      · exact ⟨sQ ((mQ x).1 hx).1, ((mQ x).1 hx).2⟩
  have ends : ∀ (x₀ : ℝ) (E : Finset R2d), E ⊆ A → (∀ x ∈ E, x₀ ≤ x 0 ∧ x 0 ≤ x₀ + 1) → (E.card : ℝ) ≤ 4 / 3 * ((1 + 1) * (D + K + 1 + 1)) := fun x₀ E hE h => by
    refine card_rect_le (x₀ := x₀) (y₀ := -(D + K + 1)) (hsep.mono fun x hx => (hAin x (hE hx)).1) (by norm_num) (by linarith) fun x hx => ?_
    obtain ⟨-, -, h2, h3⟩ := hAin x (hE hx)
    exact ⟨h x hx, h2, by linarith⟩
  have hpt : ∑ x ∈ A, ramp D K (-x 1) ≤ ∑ x ∈ B, ramp D K (-x 1) + 16 / 3 * (D + K + 2) := by
    set E₁ := A.filter fun x => x 0 < 0 with hE₁
    set E₂ := A.filter fun x => N ≤ x 0 with hE₂
    have e1 := ends (-1) E₁ (Finset.filter_subset _ _) fun x hx => by
      obtain ⟨hx, h2⟩ := Finset.mem_filter.1 hx
      exact ⟨(hAin x hx).2.1.1, by linarith⟩
    have e2 := ends N E₂ (Finset.filter_subset _ _) fun x hx => by
      obtain ⟨hx, h2⟩ := Finset.mem_filter.1 hx
      exact ⟨h2, (hAin x hx).2.1.2⟩
    have hle : ∑ x ∈ A, ramp D K (-x 1) ≤ ∑ x ∈ B ∪ (E₁ ∪ E₂), ramp D K (-x 1) := by
      rw [← Finset.sum_filter_ne_zero A]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => ramp_nonneg _ _ _
      obtain ⟨hx, hne⟩ := Finset.mem_filter.1 hx
      by_cases c1 : x 0 < 0
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, c1⟩))
      by_cases c2 : N ≤ x 0
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, c2⟩))
      refine Finset.mem_union_left _ ((mB x).2 ⟨(hAin x hx).1, not_lt.1 c1, by linarith [not_le.1 c2], ?_⟩)
      by_contra c3
      exact hne (ramp_eq_zero k0 (by linarith [not_le.1 c3]))
    have hu : ∑ x ∈ B ∪ (E₁ ∪ E₂), ramp D K (-x 1) ≤ ∑ x ∈ B, ramp D K (-x 1) + ∑ x ∈ E₁ ∪ E₂, ramp D K (-x 1) := by
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => ramp_nonneg _ _ _)
    have hc : ∑ x ∈ E₁ ∪ E₂, ramp D K (-x 1) ≤ ((E₁ ∪ E₂).card : ℝ) := by
      refine (Finset.sum_le_card_nsmul _ _ 1 fun x _ => ramp_le_one _ _ _).trans ?_
      rw [nsmul_eq_mul, mul_one]
    have hc2 : ((E₁ ∪ E₂).card : ℝ) ≤ E₁.card + E₂.card := by exact_mod_cast Finset.card_union_le _ _
    linarith
  rw [hAs] at hpt
  have h30 : 0 ≤ √3 / 2 := by positivity
  have hpt2 := mul_le_mul_of_nonneg_left hpt h30
  have hend : √3 / 2 * (16 / 3 * (D + K + 2)) ≤ 16 / 3 * (D + K + 2) := mul_le_of_le_one_left (by linarith) half_sqrt3_le
  have hrow := mul_le_mul_of_nonneg_left row (show 0 ≤ √3 / 4 by positivity)
  have hrowQ := mul_nonneg (show 0 ≤ √3 / 4 by positivity) rowQ
  rw [stretchCost, finsum_mem_eq_finite_toFinset_sum _ fB, ← hB]
  rw [mul_add, mul_add, mul_add] at hpt2
  have e : N * (√3 / 4 + D + K / 2) = √3 / 4 * N + N * (D + K / 2) := by ring
  rw [e]
  linarith
end
end Wc
noncomputable section
theorem wallCount : WallCount := by
  intro τ P₀ P₁ g W D c C h0 _ h1 hS hunc
  have hD := hS.D_ge
  have hbdd : BddBelow (rimCosts τ) := (bddBelow_wallCosts τ).mono (rimCosts_subset τ)
  refine csInf_le hbdd ⟨0, sawX τ g W, Wc.hasRow_sawX hS, ?_⟩
  refine costLE_of_forall (Wc.isWall_sawX hS) (by linarith) fun ε hε => ?_
  set K := max 1 (56 / ε) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK2 : 56 / ε ≤ K := le_max_right _ _
  have k0 : 0 < K := by linarith
  refine ⟨D, K, le_rfl, hK1, le_trans (div_le_div_of_nonneg_right (by norm_num) hε.le) hK2, fun M => ?_⟩
  set Q := C + (6 * (D + K) + 100) with hQ
  set N := max (max M 1) (2 * Q / ε) with hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have hN2 : 2 * Q / ε ≤ N := le_max_right _ _
  refine ⟨0, N, (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  have a1 := Wc.stretch_le h0 h1 hS hK1 (by linarith : 0 ≤ N)
  have a2 := hunc N hN1
  have a3 : 28 * (N / K) ≤ ε / 2 * N := by
    rw [div_le_iff₀ hε] at hK2
    rw [← mul_div_assoc, div_le_iff₀ k0]
    have := mul_le_mul_of_nonneg_right hK2 (show 0 ≤ N by linarith)
    linarith
  have a4 : Q ≤ ε / 2 * N := by
    rw [div_le_iff₀ hε] at hN2
    linarith
  change volume.real (Wc.uncS τ P₀ P₁ g W N) - _ ≤ _ at a2
  linarith
end
end Zigzag
end E99Hoop
end

section -- E99Hoop.ShortRun.LongStep
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace ShortRun
namespace Lg
open Rim Price
noncomputable section
variable {A : Finset R2d}
theorem fin_bound (S : ℕ) (f : ℕ → ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ s < S, f s ≤ B :=
  ⟨∑ s ∈ Finset.range S, |f s|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun _ hs =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun s => |f s|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hs))⟩
theorem top_mult {x d : ℝ} (hx : 0 < x) (T : Finset ℕ) (h : ∀ t ∈ T, x / 2 ^ t / 128 ≤ d ∧ d ≤ 6 * (x / 2 ^ t)) : T.card ≤ 10 := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  set t₀ := T.min' hne with ht₀
  have h0 := (h t₀ (T.min'_mem hne)).1
  have hsub : T ⊆ Finset.Icc t₀ (t₀ + 9) := by
    intro t ht
    refine Finset.mem_Icc.2 ⟨T.min'_le t ht, ?_⟩
    by_contra hcon
    have h1 : t₀ + 10 ≤ t := by omega
    have h2 := (h t ht).2
    have h3 : (2 : ℝ) ^ t₀ * 1024 ≤ 2 ^ t := by
      have : (2 : ℝ) ^ (t₀ + 10) ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) h1
      rw [pow_add] at this
      norm_num at this
      exact this
    have h4 : x / 2 ^ t ≤ x / 2 ^ t₀ / 1024 := by
      rw [div_div]
      exact div_le_div_of_nonneg_left hx.le (by positivity) h3
    have h5 : 0 < x / 2 ^ t₀ := by positivity
    linarith
  refine (Finset.card_le_card hsub).trans ?_
  rw [Nat.card_Icc]
  omega
def topEx (H : RimData A) (ι : ℝ) (a : ℤ) (N t : ℕ) : ℝ := exIn H.tri (H.band a N (ι * N / 2 ^ t / 128) (6 * (ι * N / 2 ^ t)))
theorem top_sum (H : RimData A) {ι : ℝ} (hι : 0 < ι) (a : ℤ) {N : ℕ} (hN : (0 : ℝ) < N) (T : Finset ℕ) (hT : ∀ t ∈ T, 1 ≤ t) :
    ∑ t ∈ T, topEx H ι a N t ≤ 10 * H.cost ι a N := by
  have hιN : 0 < ι * N := by positivity
  have h := level_sum_le H T (fun t => H.band a N (ι * N / 2 ^ t / 128) (6 * (ι * N / 2 ^ t))) (H.band a N 0 (3 * ι * N)) 10
    (fun t ht => band_sub H le_rfl le_rfl (by positivity) (by
      have h1 : (2 : ℝ) ≤ 2 ^ t := by
        have : (2 : ℝ) ^ 1 ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) (hT t ht)
        rwa [pow_one] at this
      have h2 : ι * N / 2 ^ t ≤ ι * N / 2 := div_le_div_of_nonneg_left hιN.le (by norm_num) h1
      linarith))
    fun z s _ hz => top_mult hιN (d := depth A z) s fun t ht => (hz t ht).2.2
  rw [Nat.cast_ofNat] at h
  exact h
theorem lev_le_top (H : RimData A) {ι : ℝ} (hι : 0 < ι) (a : ℤ) {N m q : ℕ} (hN : 2 ^ m * 2 ^ q ≤ N) :
    ∑ l ∈ Finset.range (q + 1), exIn H.tri (lev H a N (ι * (N / (2 ^ m * 2 ^ q) : ℕ)) l) ≤ ∑ t ∈ Finset.Icc m (m + q), topEx H ι a N t := by
  have e : ∑ t ∈ Finset.Icc m (m + q), topEx H ι a N t = ∑ l ∈ Finset.range (q + 1), topEx H ι a N (m + q - l) := by
    refine Finset.sum_nbij' (fun t => m + q - t) (fun l => m + q - l) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_Icc] at ht
      rw [Finset.mem_range]
      omega
    · intro l hl
      rw [Finset.mem_range] at hl
      rw [Finset.mem_Icc]
      omega
    · intro t ht
      rw [Finset.mem_Icc] at ht
      omega
    · intro l hl
      rw [Finset.mem_range] at hl
      omega
    · intro t ht
      rw [Finset.mem_Icc] at ht
      rw [show m + q - (m + q - t) = t by omega]
  rw [e]
  refine Finset.sum_le_sum fun l hl => ?_
  have hl : l ≤ q := by have := Finset.mem_range.1 hl; omega
  set n := N / (2 ^ m * 2 ^ q) with hn
  have hQ : 0 < 2 ^ m * 2 ^ q := by positivity
  have hn1 : 1 ≤ n := (Nat.one_le_div_iff hQ).2 hN
  have h1 : 2 ^ m * 2 ^ q * n ≤ N := Nat.mul_div_le N _
  have h2 : N ≤ 2 * (2 ^ m * 2 ^ q * n) := by
    have h3 := Nat.div_add_mod N (2 ^ m * 2 ^ q)
    have h4 := Nat.mod_lt N hQ
    have h5 : 2 ^ m * 2 ^ q ≤ 2 ^ m * 2 ^ q * n := Nat.le_mul_of_pos_right _ hn1
    rw [← hn] at h3
    omega
  have h1' : (2 : ℝ) ^ m * 2 ^ q * n ≤ N := by exact_mod_cast h1
  have h2' : (N : ℝ) ≤ 2 * (2 ^ m * 2 ^ q * n) := by exact_mod_cast h2
  have h3 : (2 : ℝ) ^ m * 2 ^ q = 2 ^ l * 2 ^ (m + q - l) := by rw [← pow_add, ← pow_add]; congr 1; omega
  rw [h3] at h1' h2'
  have hp : (0 : ℝ) < 2 ^ (m + q - l) := by positivity
  have k1 : (n : ℝ) * 2 ^ l ≤ N / 2 ^ (m + q - l) := by rw [le_div_iff₀ hp]; linarith
  have k2 : (N : ℝ) / 2 ^ (m + q - l) ≤ 2 * (n * 2 ^ l) := by rw [div_le_iff₀ hp]; linarith
  have k3 := mul_le_mul_of_nonneg_left k1 hι.le
  have k4 := mul_le_mul_of_nonneg_left k2 hι.le
  refine exIn_mono H (band_sub H le_rfl le_rfl ?_ ?_)
  · rw [mul_div_assoc]
    linarith
  · rw [mul_div_assoc]
    linarith
end
end Lg
open Rim Price
noncomputable section
set_option maxHeartbeats 1600000 in
theorem longStep_of {b : ℝ} (hb : 0 < b) (hSL : Rim.StripLattice) (hFW : FlatWindow) (hRP : RimPay b) (hSP : StripPrice b) : LongStep b := by
  obtain ⟨C, hC, hRP⟩ := hRP
  obtain ⟨σ₀, hσ₀, hSt⟩ := Lg.stripAt_of hSP
  refine ⟨min (min (1 / 200) σ₀) (b / (100 * (C + 1))), lt_min (lt_min (by norm_num) hσ₀) (by positivity), fun ι hι hι₀ η σ ϑ N₀ hη _ hσ hσι hϑ hϑb hU => ?_⟩
  have hι1 : ι ≤ 1 / 200 := hι₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hσ1 : σ ≤ σ₀ := hσι.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hσ2 : σ ≤ 1 / 200 := hσι.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hCι : C * ι ≤ b / 100 := by
    have h1 := hι₀.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨ϑA, hϑA, XA, hA⟩ := Lg.halves hSL hι hι1 hη hσ hϑ hU
  obtain ⟨ϑR, hϑR, ΛR, ρR, hρR, DR, hR⟩ := hRP ι hι hι1 (b / 100) (by positivity)
  obtain ⟨ϑL, hϑL, NL, hL⟩ := hSL (ι / 32) (4 * ι) (by positivity) (by linarith) (by linarith) σ hσ (σ * ι ^ 2 / 8) (by positivity)
  obtain ⟨ϑ₂, hϑ₂0, hϑ₂1, hϑ₂2, hϑ₂3, hϑ₂4⟩ : ∃ ϑ₂ > 0, ϑ₂ ≤ ϑ ∧ ϑ₂ ≤ ι * b / 40 ∧ ϑ₂ ≤ ϑR ∧ ϑ₂ ≤ ϑL :=
    ⟨min (min ϑ (ι * b / 40)) (min ϑR ϑL), lt_min (lt_min hϑ (by positivity)) (lt_min hϑR hϑL), (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hLat : ∀ (A : Finset R2d) (H : RimData A) (a : ℤ) (N : ℕ), NL ≤ N → (N : ℝ) ≤ H.D / 1000 →
      exIn H.tri (H.band a N (ι * N / 64) (6 * (ι * N))) ≤ ϑ₂ * N → ∃ (θ : ℝ) (p : R2d), Lg.WideFit H ι σ a N θ p := by
    intro A H a N h1 h2 h3
    refine hL A H a N h1 h2 ((Lg.exIn_mono H (Lg.band_sub H le_rfl le_rfl ?_ ?_)).trans (h3.trans (mul_le_mul_of_nonneg_right hϑ₂4 (Nat.cast_nonneg _))))
    · exact le_of_eq (by ring)
    · exact le_of_eq (by ring)
  have hRim : ∀ (A : Finset R2d) (H : RimData A) (a : ℤ) (N : ℕ), DR ≤ H.D → ΛR * √H.D ≤ N → (N : ℝ) ≤ ρR * H.D →
      exIn H.tri (H.band a N (ι * N / 64) (6 * (ι * N))) ≤ ϑ₂ * N → 98 / 100 * b * N ≤ exIn H.tri (H.band a N 0 (ι * N / 2)) := by
    intro A H a N h1 h2 h3 h4
    have h5 : 0 ≤ ι * N := by positivity
    have h6 := hR A H a N h1 h2 h3 ((Lg.exIn_mono H (Lg.band_sub H le_rfl le_rfl le_rfl (by linarith))).trans
      (h4.trans (mul_le_mul_of_nonneg_right hϑ₂3 (Nat.cast_nonneg _))))
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) h6
    linarith
  obtain ⟨m₁, hm₁⟩ := pow_unbounded_of_one_lt (160 * b / ϑA) (one_lt_two (α := ℝ))
  have hscale : ∀ m : ℕ, ∃ q : ℕ, ∃ X Λ ρ : ℝ, 0 < ρ ∧ (m₁ + 3 ≤ m → ∀ (A : Finset R2d) (H : RimData A) (g θr : ℝ) (V : Finset ℤ) (a : ℤ) (N : ℕ), DR ≤ H.D →
      X ≤ N → Λ * √H.D ≤ N → (N : ℝ) ≤ ρ * H.D → 0 ≤ g → g ≤ √3 * b → Right H ι σ ϑ η θr a N → Lg.Shorter H ι σ ϑ η θr g N₀ V a N →
      ϑA * N < exIn H.tri (H.band a N (ι * N / 6) (3 * ι * N)) →
      ∑ l ∈ Finset.range (q + 1), exIn H.tri (Lg.lev H a N (ι * (N / (2 ^ m * 2 ^ q) : ℕ)) l) ≤ ϑ₂ * (ϑA / (160 * b)) * N → NotBad H ι g V a N) := by
    intro m
    by_cases hm : m₁ + 3 ≤ m
    · have h8 : 8 ≤ 2 ^ m := by
        have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
        simpa using this
      have hbm : 160 * b / ϑA ≤ ((2 ^ m : ℕ) : ℝ) := by
        push_cast
        exact hm₁.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      obtain ⟨q, X, Λ, ρ, hρ, h⟩ := Lg.one_scale hb hι hι1 hσ hσ1 hσ2 hη hϑb hϑ₂0 hϑ₂1 hϑ₂2 hSt hFW hU hLat hρR hRim hϑA (2 ^ m) h8 hbm
      exact ⟨q, X, Λ, ρ, hρ, fun _ => h⟩
    · exact ⟨0, 0, 0, 1, one_pos, fun h => absurd h hm⟩
  choose q X Λ ρ hρ hsc using hscale
  obtain ⟨S, hS⟩ := exists_nat_gt (20 * b / (ϑ₂ * (ϑA / (160 * b))))
  have hβ : 0 < ϑ₂ * (ϑA / (160 * b)) := by positivity
  have hS0 : (0 : ℝ) < S := lt_trans (by positivity) hS
  set st := Lg.start q (m₁ + 3) with hst
  obtain ⟨BX, hBX0, hBX⟩ := Lg.fin_bound S fun s => X (st s)
  obtain ⟨BQ, hBQ0, hBQ⟩ := Lg.fin_bound S fun s => (2 : ℝ) ^ st s * 2 ^ q (st s)
  obtain ⟨BΛ, hBΛ0, hBΛ⟩ := Lg.fin_bound S fun s => Λ (st s)
  obtain ⟨Bρ, hBρ0, hBρ⟩ := Lg.fin_bound S fun s => 1 / ρ (st s)
  set Y := BX + BQ + |XA| + 1 with hY
  have hY1 : 1 ≤ Y := by have := abs_nonneg XA; linarith
  refine ⟨BΛ + 1, min (1 / 1000) (1 / (Bρ + 1)), lt_min (by norm_num) (by positivity), max DR (Y ^ 2), fun A H g θr V a N hg0 hg hD hΛN hρN hQ hsh => ?_⟩
  have hD0 : 0 < H.D := by have := H.D_ge; linarith
  have hYD : Y ≤ √H.D := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hD)
  have hsD := Real.sqrt_nonneg H.D
  have hYN : Y ≤ N := by
    have : 0 ≤ BΛ * √H.D := by positivity
    linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hND : (N : ℝ) ≤ H.D / 1000 := by
    have := mul_le_mul_of_nonneg_right (min_le_left (1 / 1000 : ℝ) (1 / (Bρ + 1))) hD0.le
    linarith
  by_cases hcase : exIn H.tri (H.band a N (ι * N / 6) (3 * ι * N)) ≤ ϑA * N
  · exact hA A H g θr V a N (by linarith [le_abs_self XA]) hND hQ hsh hcase
  rw [not_le] at hcase
  by_contra hbad
  have hcost : H.cost ι a N ≤ 2 * b * N := by
    unfold NotBad at hbad
    rw [not_lt] at hbad
    have h1 : 0 ≤ share V a N := by unfold share; positivity
    have h2 : √3 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    have h3 : g * N ≤ 2 * b * N := mul_le_mul_of_nonneg_right (hg.trans (mul_le_mul_of_nonneg_right h2 hb.le)) hN0.le
    linarith
  have hst0 : ∀ s, m₁ + 3 ≤ st s := fun s => Lg.start_mono q (m₁ + 3) (Nat.zero_le s)
  obtain ⟨s, hs, hsum⟩ := Lg.exists_scale q (m₁ + 3) S (Nat.cast_pos.1 hS0) (f := Lg.topEx H ι a N) (B := 20 * b * N) (by
    refine (Lg.top_sum H hι a hN0 _ fun t ht => ?_).trans (by linarith)
    have := (Finset.mem_Ico.1 ht).1
    omega)
  rw [← hst] at hsum
  refine hbad (hsc (st s) (hst0 s) A H g θr V a N ((le_max_left _ _).trans hD) ?_ ?_ ?_ hg0 hg hQ hsh hcase ?_)
  · have := hBX s hs
    linarith [abs_nonneg XA]
  · have h1 := mul_le_mul_of_nonneg_right (hBΛ s hs) hsD
    linarith
  · refine hρN.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans ?_) hD0.le)
    rw [one_div_le (by positivity) (hρ _)]
    linarith [hBρ s hs]
  · refine (Lg.lev_le_top H hι a ?_).trans (hsum.trans ?_)
    · have h1 := hBQ s hs
      have h2 : ((2 ^ st s * 2 ^ q (st s) : ℕ) : ℝ) ≤ N := by
        push_cast
        linarith [abs_nonneg XA]
      exact Nat.cast_le.1 h2
    · rw [div_le_iff₀ hS0]
      rw [div_lt_iff₀ hβ] at hS
      have := mul_le_mul_of_nonneg_right hS.le hN0.le
      linarith
end
end ShortRun
end E99Hoop
end
