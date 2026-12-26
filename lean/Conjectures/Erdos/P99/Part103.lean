import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part005
import Conjectures.Erdos.P99.Part012
import Conjectures.Erdos.P99.Part058
import Conjectures.Erdos.P99.Part080
import Conjectures.Erdos.P99.Part087
import Conjectures.Erdos.P99.Part088
import Conjectures.Erdos.P99.Part091
import Conjectures.Erdos.P99.Part095
import Conjectures.Erdos.P99.Part098
import Conjectures.Erdos.P99.Part100
import Conjectures.Erdos.P99.Part101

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

section -- E99Hoop.LargeCell.NoThree
open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsSide IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT hullCentre)
open E99Hoop.SecOne
namespace E99Hoop.LargeC
variable {S : LexSeq}
theorem sp_turn {c c' : R2d} (hc' : ‖c'‖ = 1) (v : R2d) :
    inner ℝ c v = inner ℝ c c' * inner ℝ c' v - cross c c' * cross c' v ∧
    cross c v = inner ℝ c c' * cross c' v + cross c c' * inner ℝ c' v := by
  have h : c' 0 ^ 2 + c' 1 ^ 2 = 1 := by rw [← norm_sq_eq, hc', one_pow]
  simp only [inner_eq, cross]
  constructor
  · linear_combination -(c 0 * v 0 + c 1 * v 1) * h
  · linear_combination -(c 0 * v 1 - c 1 * v 0) * h
theorem sp_near_axis {c y : R2d} (hc : ‖c‖ = 1) (hy : ‖y‖ ≤ 1 + 1 / 1000) (h : 1 - 1 / 1000 ≤ |cross c y|) :
    |inner ℝ c y| ≤ 7 / 100 ∧ |cross c y| ≤ 1 + 1 / 1000 := by
  have h1 := dist_sq_frame hc y 0
  have h2 : ‖y‖ ^ 2 = inner ℝ c y ^ 2 + cross c y ^ 2 := by simpa [cross] using h1
  have h3 : ‖y‖ ^ 2 ≤ (1 + 1 / 1000) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have h4 : (1 - 1 / 1000) ^ 2 ≤ |cross c y| ^ 2 := pow_le_pow_left₀ (by norm_num) h 2
  rw [sq_abs] at h4
  constructor
  · refine abs_le_of_sq_le_sq ?_ (by norm_num)
    norm_num at h3 h4 ⊢
    linarith
  · refine abs_le_of_sq_le_sq ?_ (by norm_num)
    linarith [sq_nonneg (inner ℝ c y : ℝ)]
theorem sp_cross_q {k : ℕ} {q : R2d × R2d} (hq : q ∈ S.st k) {c c' : R2d} (hc' : ‖c'‖ = 1)
    (hi : inner ℝ c c' = -(1 / 2 : ℝ)) (hx : cross c c' = -(√3 / 2)) (hcq : ‖edir q - c'‖ ≤ 1 / 20)
    (hB : ∀ p ∈ S.st k, ‖S.pl k p‖ ≤ 1 + 1 / 1000 ∧ ‖S.pl k (S.fin k p)‖ ≤ 1 + 1 / 1000)
    (hq0 : cross c' (S.pl k q) ≤ -1 + 1 / 1000) (hq1 : 1 - 1 / 1000 ≤ cross c' (S.pl k (S.fin k q))) :
    (inner ℝ c (spT S k q 0) ≤ -0.8 ∧ 0.8 ≤ inner ℝ c (spT S k q (S.len k q))) ∧
    (∀ s ∈ Set.Icc 0 (S.len k q : ℝ), |cross c (spT S k q s)| ≤ 0.8) ∧
    0.43 ≤ cross c (spT S k q 0) ∧ cross c (spT S k q (S.len k q)) ≤ -0.43 := by
  obtain ⟨a3, a4⟩ := sp_near_axis hc' (hB q hq).1 (by rw [abs_of_neg (by linarith)]; linarith)
  obtain ⟨b3, b4⟩ := sp_near_axis hc' (hB q hq).2 (by rw [abs_of_pos (by linarith)]; linarith)
  rw [← spT_zero] at a3 a4 hq0
  rw [← spT_len S hq] at b3 b4 hq1
  rw [abs_le] at a3 a4 b3 b4
  have s1 : 1.732 < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : √3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set r := √3 / 2 with hr
  have r1 : 0.866 < r := by rw [hr]; linarith
  have r2 : r < 0.86605 := by rw [hr]; linarith
  have mr : ∀ {x m : ℝ}, |x| ≤ m → |r * x| ≤ 0.86605 * m := by
    intro x m h
    rw [abs_mul, abs_of_pos (by linarith)]
    exact mul_le_mul r2.le h (abs_nonneg _) (by norm_num)
  have t : ∀ v : R2d, inner ℝ c v = -(1 / 2) * inner ℝ c' v + r * cross c' v ∧ cross c v = -(1 / 2) * cross c' v - r * inner ℝ c' v := by
    intro v
    obtain ⟨h1, h2⟩ := sp_turn (c := c) hc' v
    rw [hi, hx] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have m0 := abs_le.1 (mr (abs_le.2 a3))
  have m1 := abs_le.1 (mr (abs_le.2 b3))
  have q0 : inner ℝ c (spT S k q 0) ≤ -0.8 := by rw [(t _).1]; nlinarith
  have q1 : 0.8 ≤ inner ℝ c (spT S k q (S.len k q)) := by rw [(t _).1]; nlinarith
  refine ⟨⟨q0, q1⟩, ?_, by rw [(t _).2]; linarith [m0.2], by rw [(t _).2]; linarith [m1.1]⟩
  have hh : ∀ s ∈ Set.Icc 0 (S.len k q : ℝ), |cross c (spT S k q s)| ≤ 0.8 := by
    intro s hs
    have l1 := sp_lip (S := S) hcq le_rfl hs.1 hs.2
    have l2 := sp_lip (S := S) hcq hs.1 hs.2 le_rfl
    have n1 := abs_le.1 (mr l1)
    have n2 := abs_le.1 (mr l2)
    have w1 := (abs_nonneg _).trans l1
    have w2 := (abs_nonneg _).trans l2
    rw [mul_sub] at n1 n2
    rw [abs_le, (t _).2]
    constructor <;> linarith [n1.1, n1.2, n2.1, n2.2, m0.1, m0.2, m1.1, m1.2, a4.1, a4.2, b4.1, b4.2]
  exact hh
theorem sp_cross {k : ℕ} {p q : R2d × R2d} (hp : p ∈ S.st k) (hq : q ∈ S.st k) {c c' : R2d} (hc : ‖c‖ = 1) (hc' : ‖c'‖ = 1)
    (hi : inner ℝ c c' = -(1 / 2 : ℝ)) (hx : cross c c' = -(√3 / 2)) (hcp : ‖edir p - c‖ ≤ 1 / 20) (hcq : ‖edir q - c'‖ ≤ 1 / 20)
    (hB : ∀ p ∈ S.st k, ‖S.pl k p‖ ≤ 1 + 1 / 1000 ∧ ‖S.pl k (S.fin k p)‖ ≤ 1 + 1 / 1000)
    (hp0 : cross c (S.pl k p) ≤ -1 + 1 / 1000) (hp1 : 1 - 1 / 1000 ≤ cross c (S.pl k (S.fin k p)))
    (hq0 : cross c' (S.pl k q) ≤ -1 + 1 / 1000) (hq1 : 1 - 1 / 1000 ≤ cross c' (S.pl k (S.fin k q))) :
    ShareRhombus (dart (core (S.A k)) q) (S.len k q) (dart (core (S.A k)) p) (S.len k p) := by
  have hR := S.R_pos k
  have hlp : (0 : ℝ) ≤ S.len k p := Nat.cast_nonneg _
  have hlq : (0 : ℝ) ≤ S.len k q := Nat.cast_nonneg _
  obtain ⟨a1, a2⟩ := sp_near_axis hc (hB p hp).1 (by rw [abs_of_neg (by linarith)]; linarith)
  obtain ⟨b1, b2⟩ := sp_near_axis hc (hB p hp).2 (by rw [abs_of_pos (by linarith)]; linarith)
  rw [← spT_zero] at a1 a2 hp0
  rw [← spT_len S hp] at b1 b2 hp1
  rw [abs_le] at a1 a2 b1 b2
  obtain ⟨⟨q0, q1⟩, hh, hh0, hh1⟩ := sp_cross_q hq hc' hi hx hcq hB hq0 hq1
  have ho : ∀ (p : R2d × R2d) (s : ℝ), inner ℝ (J c) (midline (dart (core (S.A k)) p) s) = cross c (S.o k) + S.R k * cross c (spT S k p s) := by
    intro p s
    rw [sp_midline S, inner_J_left, cross_add_right, cross_smul_right]
  have hu : ∀ (p : R2d × R2d) (s : ℝ), cross (J c) (midline (dart (core (S.A k)) p) s) = -inner ℝ c (S.o k) - S.R k * inner ℝ c (spT S k p s) := by
    intro p s
    rw [sp_midline S, ← inner_J_left, J_J, inner_neg_left, inner_add_right, real_inner_smul_right]
    ring
  refine IsStrip.share_of_over (S.sep k) (S.tri k) (S.mem_st.1 hp) (σ₀ := 0) (σ₁ := S.len k q) (τ₀ := 0) (τ₁ := S.len k p)
    le_rfl hlq le_rfl le_rfl hlp le_rfl (c := J c) (by rw [norm_J, hc]) ?_ ?_ ?_ ?_
  · intro s hs s' hs' hlt
    have h1 : cross c (spT S k p s) < cross c (spT S k p s') := sp_height (S := S) hcp hs hs' hlt
    have h2 := mul_lt_mul_of_pos_left h1 hR
    show inner ℝ (J c) (midline (dart (core (S.A k)) p) s) < inner ℝ (J c) (midline (dart (core (S.A k)) p) s')
    rw [ho, ho]
    linarith
  · intro s hs
    have h1 := abs_le.1 (hh s hs)
    rw [ho, ho, ho]
    constructor
    · have := mul_le_mul_of_nonneg_left (show cross c (spT S k p 0) ≤ cross c (spT S k q s) by linarith [h1.1]) hR.le
      linarith
    · have := mul_le_mul_of_nonneg_left (show cross c (spT S k q s) ≤ cross c (spT S k p (S.len k p)) by linarith [h1.2]) hR.le
      linarith
  · intro s hs he
    rw [ho, ho] at he
    have he' : cross c (spT S k p s) = cross c (spT S k q 0) := mul_left_cancel₀ hR.ne' (by linarith)
    have l := abs_le.1 (sp_lip (S := S) hcp hs.1 hs.2 le_rfl)
    rw [he'] at l
    rw [hu, hu]
    have : inner ℝ c (spT S k q 0) < inner ℝ c (spT S k p s) := by linarith [l.1, l.2, b1.1, b2.2]
    have := mul_lt_mul_of_pos_left this hR
    linarith
  · intro s hs he
    rw [ho, ho] at he
    have he' : cross c (spT S k p s) = cross c (spT S k q (S.len k q)) := mul_left_cancel₀ hR.ne' (by linarith)
    have l := abs_le.1 (sp_lip (S := S) hcp le_rfl hs.1 hs.2)
    rw [he'] at l
    rw [hu, hu]
    have : inner ℝ c (spT S k p s) < inner ℝ c (spT S k q (S.len k q)) := by linarith [l.1, l.2, a1.2, a2.1]
    have := mul_lt_mul_of_pos_left this hR
    linarith
theorem sp_adj {k : ℕ} {p q : R2d × R2d} (hp : p ∈ S.st k) (hq : q ∈ S.st k) {c c' : R2d} (hc : ‖c‖ = 1) (hc' : ‖c'‖ = 1)
    (hi : inner ℝ c c' = -(1 / 2 : ℝ)) (hcp : ‖edir p - c‖ ≤ 1 / 20) (hcq : ‖edir q - c'‖ ≤ 1 / 20)
    (h : ShareRhombus (dart (core (S.A k)) q) (S.len k q) (dart (core (S.A k)) p) (S.len k p)) :
    (Erdos99.crossingGraph (core (S.A k))).Adj (stripEdges (core (S.A k)) q) (stripEdges (core (S.A k)) p) := by
  have hp' := S.mem_st.1 hp
  have hq' := S.mem_st.1 hq
  obtain ⟨Q, hQ, hQ1, hQ2⟩ := h.crosses
  refine ⟨fun hT => ?_, IsStrip.stripEdges_mem (S.sep k) (S.tri k) hq', IsStrip.stripEdges_mem (S.sep k) (S.tri k) hp', Q, hQ, hQ1, hQ2⟩
  have h0 : s(q.1, q.2) ∈ stripEdges (core (S.A k)) p := by
    rw [← hT]
    exact mem_stripEdges.2 ⟨0, Nat.zero_le _, rfl⟩
  rcases IsStrip.eq_or_eq_rev hp' hq' h0 with h1 | h1
  · have h2 : ‖c - c'‖ ≤ 1 / 10 := by
      calc ‖c - c'‖ = ‖(edir q - c') - (edir p - c)‖ := by rw [h1]; congr 1; abel
        _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
    have h3 := norm_sub_sq_real c c'
    rw [hc, hc', hi] at h3
    nlinarith [norm_nonneg (c - c')]
  · have h4 : edir q = -edir p := by rw [h1]; exact S.edir_rv k p
    have h2 : ‖c + c'‖ ≤ 1 / 10 := by
      calc ‖c + c'‖ = ‖-(edir q - c') - (edir p - c)‖ := by rw [h4]; congr 1; abel
        _ ≤ _ := (norm_sub_le _ _).trans (by rw [norm_neg]; linarith)
    have h3 := norm_add_sq_real c c'
    rw [hc, hc', hi] at h3
    nlinarith [norm_nonneg (c + c')]
variable (S)
theorem no_three {ω : ℝ} (h0 : Spans S ω) (h1 : Spans S (ω + 2 * Real.pi / 3)) (h2 : Spans S (ω - 2 * Real.pi / 3)) : False := by
  have hη : (0 : ℝ) < 1 / 1000 := by norm_num
  obtain ⟨k, ⟨p, hp, p0, p1⟩, ⟨q, hq, q0, q1⟩, ⟨r, hr, r0, r1⟩, hB⟩ :=
    ((h0 _ hη).and ((h1 _ hη).and ((h2 _ hη).and (S.pl_st_le hη)))).exists
  obtain ⟨hp, hcp⟩ := Finset.mem_filter.1 hp
  obtain ⟨hq, hcq⟩ := Finset.mem_filter.1 hq
  obtain ⟨hr, hcr⟩ := Finset.mem_filter.1 hr
  have c3 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have s3 : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have c4 : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]
  have s4 : Real.sin (4 * Real.pi / 3) = -(√3 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]
  have i02 : inner ℝ (e ω) (e (ω - 2 * Real.pi / 3)) = -(1 / 2 : ℝ) := by
    rw [inner_e_e, show ω - (ω - 2 * Real.pi / 3) = 2 * Real.pi / 3 by ring, c3]
  have x02 : cross (e ω) (e (ω - 2 * Real.pi / 3)) = -(√3 / 2) := by
    rw [cross_e_e, show ω - 2 * Real.pi / 3 - ω = -(2 * Real.pi / 3) by ring, Real.sin_neg, s3]
  have i10 : inner ℝ (e (ω + 2 * Real.pi / 3)) (e ω) = -(1 / 2 : ℝ) := by
    rw [inner_e_e, show ω + 2 * Real.pi / 3 - ω = 2 * Real.pi / 3 by ring, c3]
  have x10 : cross (e (ω + 2 * Real.pi / 3)) (e ω) = -(√3 / 2) := by
    rw [cross_e_e, show ω - (ω + 2 * Real.pi / 3) = -(2 * Real.pi / 3) by ring, Real.sin_neg, s3]
  have i21 : inner ℝ (e (ω - 2 * Real.pi / 3)) (e (ω + 2 * Real.pi / 3)) = -(1 / 2 : ℝ) := by
    rw [inner_e_e, show ω - 2 * Real.pi / 3 - (ω + 2 * Real.pi / 3) = -(4 * Real.pi / 3) by ring, Real.cos_neg, c4]
  have x21 : cross (e (ω - 2 * Real.pi / 3)) (e (ω + 2 * Real.pi / 3)) = -(√3 / 2) := by
    rw [cross_e_e, show ω + 2 * Real.pi / 3 - (ω - 2 * Real.pi / 3) = 4 * Real.pi / 3 by ring, s4]
  have a1 := sp_adj hp hr (norm_e _) (norm_e _) i02 hcp hcr (sp_cross hp hr (norm_e _) (norm_e _) i02 x02 hcp hcr hB p0 p1 r0 r1)
  have a2 := sp_adj hq hp (norm_e _) (norm_e _) i10 hcq hcp (sp_cross hq hp (norm_e _) (norm_e _) i10 x10 hcq hcp hB q0 q1 p0 p1)
  have a3 := sp_adj hr hq (norm_e _) (norm_e _) i21 hcr hcq (sp_cross hr hq (norm_e _) (norm_e _) i21 x21 hcr hcq hB r0 r1 q0 q1)
  exact Erdos99.crossingGraph_cliqueFree_of_separated (S.sep k) (S.tri k) _ (SimpleGraph.is3Clique_triple_iff.2 ⟨a2, a1.symm, a3⟩)
end E99Hoop.LargeC
end

section -- E99Hoop.LargeCell.Span
open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsSide IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT hullCentre)
open E99Hoop.SecOne
namespace E99Hoop.LargeC
variable (S : LexSeq)
theorem prof_cont : Continuous prof := by
  unfold prof
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const (fun x hx => ?_)
  have hx' : x = -(1 / 2) := hx
  have h3 : √(1 - (-(1 / 2) : ℝ) ^ 2) = √3 / 2 := by
    rw [show (1 - (-(1 / 2) : ℝ) ^ 2) = 3 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have h4 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h5 : (0 : ℝ) < √3 := by positivity
  rw [hx', h3]
  field_simp
  linarith
theorem sp_norm_sq {c : R2d} (hc : ‖c‖ = 1) (y : R2d) : ‖y‖ ^ 2 = inner ℝ c y ^ 2 + cross c y ^ 2 := by
  have := dist_sq_frame hc y 0
  simpa [cross] using this
theorem ind_eq (J : Set R2d) (y : R2d) : ind J y = spI (y ∈ J) := rfl
theorem sp_uniform_side {ω : ℝ} {Q : R2d → Prop} (hz : ∀ x, -1 < x → x ≤ 0 → ∀ w > 0, ∃ z : R2d, ‖z‖ = 1 ∧ ∃ τ > 0, ∀ y, Q y →
      |cross (e ω) y - x| ≤ τ → ¬ ‖y‖ ≤ 1 - τ → ‖y‖ ≤ 1 + τ → ‖y - z‖ ≤ w)
    (h : ∀ x, -1 < x → x ≤ 0 → Tendsto (fun k => (S.R k)⁻¹ * S.net k ω {y | Q y ∧ cross (e ω) y ≤ x}) U (nhds (prof x)))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ k in U, ∀ x, -1 + η ≤ x → x ≤ 0 → |S.net k ω {y | Q y ∧ cross (e ω) y ≤ x} - S.R k * prof x| ≤ ε * S.R k := by
  by_contra hno
  rw [not_eventually_U] at hno
  have hno' : ∀ᶠ k in U, ∃ x : ℝ, x ∈ Set.Icc (-1 + η) 0 ∧
      ε * S.R k < |S.net k ω {y | Q y ∧ cross (e ω) y ≤ x} - S.R k * prof x| := hno.mono (fun k hk => by
    push Not at hk
    obtain ⟨x, h1, h2, h3⟩ := hk
    exact ⟨x, ⟨h1, h2⟩, h3⟩)
  obtain ⟨X, hX⟩ := hno'.choice
  obtain ⟨x₀, hx₀, hlim⟩ := exists_lim_U isCompact_Icc (hX.mono fun k hk => hk.1)
  have hx1 : -1 < x₀ := by linarith [hx₀.1]
  obtain ⟨z, hz1, τ, hτ, hzτ⟩ := hz x₀ hx1 hx₀.2 (ε / 1600) (by positivity)
  have hr : 1 - τ < 1 := by linarith
  have e1 := (Metric.tendsto_nhds.1 hlim) τ hτ
  have e2 := (Metric.tendsto_nhds.1 ((prof_cont.tendsto x₀).comp hlim)) (ε / 8) (by positivity)
  have e3 := (Metric.tendsto_nhds.1 (h x₀ hx1 hx₀.2)) (ε / 8) (by positivity)
  have e4 := S.pl_st_le hτ
  have e5 := S.inner_start hr (ε / 8) (by positivity)
  have e6 := S.inner_end hr (ε / 8) (by positivity)
  have e7 := S.ball_start hz1 (w := ε / 1600) (by positivity)
  have e8 := S.ball_end hz1 (w := ε / 1600) (by positivity)
  obtain ⟨k, ⟨-, hk⟩, e1, e2, e3, e4, e5, e6, e7, e8⟩ :=
    (hX.and (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and (e7.and e8)))))))).exists
  have hR := S.R_pos k
  rw [Real.dist_eq] at e1 e2 e3
  have e2' : |prof (X k) - prof x₀| < ε / 8 := e2
  have key : ∀ y : R2d, ‖y‖ ≤ 1 + τ → |ind {y | Q y ∧ cross (e ω) y ≤ X k} y - ind {y | Q y ∧ cross (e ω) y ≤ x₀} y| ≤
      spI (‖y‖ ≤ 1 - τ) + spI (‖y - z‖ ≤ ε / 1600) := by
    intro y hy
    have n1 := spI_nonneg (‖y‖ ≤ 1 - τ)
    have n2 := spI_nonneg (‖y - z‖ ≤ ε / 1600)
    rw [ind_eq, ind_eq]
    have m1 : ∀ x, (y ∈ {y | Q y ∧ cross (e ω) y ≤ x}) = (Q y ∧ cross (e ω) y ≤ x) := fun _ => rfl
    rw [m1, m1]
    by_cases hQ : Q y
    · by_cases h1 : ‖y‖ ≤ 1 - τ
      · rw [spI_true h1]
        have : ∀ P P' : Prop, |spI P - spI P'| ≤ 1 := by
          intro P P'
          unfold spI
          split_ifs <;> norm_num
        linarith [this (Q y ∧ cross (e ω) y ≤ X k) (Q y ∧ cross (e ω) y ≤ x₀)]
      · by_cases h2 : |cross (e ω) y - x₀| ≤ τ
        · rw [spI_true (hzτ y hQ h2 h1 hy)]
          have : ∀ P P' : Prop, |spI P - spI P'| ≤ 1 := by
            intro P P'
            unfold spI
            split_ifs <;> norm_num
          linarith [this (Q y ∧ cross (e ω) y ≤ X k) (Q y ∧ cross (e ω) y ≤ x₀)]
        · have : (Q y ∧ cross (e ω) y ≤ X k) ↔ (Q y ∧ cross (e ω) y ≤ x₀) := by
            rw [abs_lt] at e1
            rw [abs_le] at h2
            constructor
            · rintro ⟨-, h3⟩
              refine ⟨hQ, ?_⟩
              by_contra h4
              exact h2 ⟨by linarith, by linarith [e1.2]⟩
            · rintro ⟨-, h3⟩
              refine ⟨hQ, ?_⟩
              by_contra h4
              exact h2 ⟨by linarith [e1.1], by linarith⟩
          simp only [this, sub_self, abs_zero]
          linarith
    · simp only [hQ, false_and, sub_self, abs_zero]
      linarith
  have hdiff : |S.net k ω {y | Q y ∧ cross (e ω) y ≤ X k} - S.net k ω {y | Q y ∧ cross (e ω) y ≤ x₀}| ≤ ε / 2 * S.R k := by
    unfold LexSeq.net
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsub : S.fam k ω ⊆ S.st k := Finset.filter_subset _ _
    calc _ ≤ ∑ p ∈ S.fam k ω, ((spI (‖S.pl k p‖ ≤ 1 - τ) + spI (‖S.pl k p - z‖ ≤ ε / 1600)) +
          (spI (‖S.pl k (S.fin k p)‖ ≤ 1 - τ) + spI (‖S.pl k (S.fin k p) - z‖ ≤ ε / 1600))) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨h1, h2⟩ := e4 p (hsub hp)
          have k1 := key _ h1
          have k2 := key _ h2
          rw [abs_le] at k1 k2 ⊢
          constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
      _ ≤ ∑ p ∈ S.st k, ((spI (‖S.pl k p‖ ≤ 1 - τ) + spI (‖S.pl k p - z‖ ≤ ε / 1600)) +
          (spI (‖S.pl k (S.fin k p)‖ ≤ 1 - τ) + spI (‖S.pl k (S.fin k p) - z‖ ≤ ε / 1600))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => add_nonneg (add_nonneg (spI_nonneg _) (spI_nonneg _))
            (add_nonneg (spI_nonneg _) (spI_nonneg _)))
      _ ≤ ε / 2 * S.R k := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_spI, sum_spI, sum_spI, sum_spI]
          linarith
  have h3 : |S.net k ω {y | Q y ∧ cross (e ω) y ≤ x₀} - S.R k * prof x₀| ≤ ε / 8 * S.R k := by
    have : S.net k ω {y | Q y ∧ cross (e ω) y ≤ x₀} - S.R k * prof x₀ =
        S.R k * ((S.R k)⁻¹ * S.net k ω {y | Q y ∧ cross (e ω) y ≤ x₀} - prof x₀) := by
      field_simp
    rw [this, abs_mul, abs_of_pos hR]
    nlinarith
  have h4 : |S.R k * prof (X k) - S.R k * prof x₀| ≤ ε / 8 * S.R k := by
    rw [← mul_sub, abs_mul, abs_of_pos hR]
    nlinarith
  rw [abs_le] at h3 h4 hdiff
  refine absurd hk (not_lt.2 (abs_le.2 ⟨?_, ?_⟩)) <;> nlinarith [h3.1, h3.2, h4.1, h4.2, hdiff.1, hdiff.2]
theorem sp_side_point (ω : ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1) {x : ℝ} (h0 : -1 < x) (h1 : x ≤ 0) {w : ℝ} (hw : 0 < w) :
    ∃ z : R2d, ‖z‖ = 1 ∧ ∃ τ > 0, ∀ y : R2d, 0 ≤ s * inner ℝ (e ω) y →
      |cross (e ω) y - x| ≤ τ → ¬ ‖y‖ ≤ 1 - τ → ‖y‖ ≤ 1 + τ → ‖y - z‖ ≤ w := by
  have hc : ‖e ω‖ = 1 := norm_e ω
  have hx2 : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hr := Real.sq_sqrt hx2
  set r := √(1 - x ^ 2) with hrdef
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hcc : inner ℝ (e ω) (e ω) = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hc]; norm_num
  have hcJ : cross (e ω) (J (e ω)) = 1 := by rw [← hcc, inner_eq]; simp [cross]
  let z : R2d := (s * r) • e ω + x • J (e ω)
  have z1 : inner ℝ (e ω) z = s * r := by
    simp only [z, inner_add_right, real_inner_smul_right, inner_J_self, hcc]; ring
  have z2 : cross (e ω) z = x := by
    simp only [z, cross_add_right, cross_smul_right, cross_self, hcJ]; ring
  refine ⟨z, ?_, min 1 (w ^ 2 / 20), by positivity, fun y hy h2 h3 h4 => ?_⟩
  · have := sp_norm_sq hc z
    rw [z1, z2, mul_pow, hs2, hr] at this
    have h5 : ‖z‖ ^ 2 = 1 := by linarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h5
  · set τ := min 1 (w ^ 2 / 20) with hτ
    have t1 : τ ≤ 1 := min_le_left _ _
    have t2 : τ ≤ w ^ 2 / 20 := min_le_right _ _
    have t0 : 0 < τ := by positivity
    push Not at h3
    have n1 := sp_norm_sq hc y
    set u := inner ℝ (e ω) y with hu
    set v := cross (e ω) y with hv
    have n2 := dist_sq_frame hc y z
    rw [z1, z2, ← hu, ← hv, dist_eq_norm] at n2
    have a1 : (s * u) ^ 2 = u ^ 2 := by rw [mul_pow, hs2, one_mul]
    have a2 : (u - s * r) ^ 2 = (s * u - r) ^ 2 := by
      rcases hs with h | h <;> rw [h] <;> ring
    set t := s * u with ht
    have hn := norm_nonneg y
    have b1 : ‖y‖ ^ 2 ≤ 1 + 3 * τ := by
      have : ‖y‖ ^ 2 ≤ (1 + τ) ^ 2 := pow_le_pow_left₀ hn h4 2
      nlinarith only [this, t0, t1]
    have b2 : 1 - 3 * τ ≤ ‖y‖ ^ 2 := by
      have : (1 - τ) ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (by linarith) h3.le 2
      nlinarith only [this, t0, t1]
    have b0 : |v ^ 2 - x ^ 2| ≤ τ * 3 := by
      rw [sq_sub_sq, mul_comm, abs_mul]
      have h5 := abs_le.1 h2
      exact mul_le_mul h2 (abs_le.2 ⟨by linarith [h5.1], by linarith [h5.2]⟩) (abs_nonneg _) t0.le
    rw [abs_le] at h2 b0
    have b3 : v ^ 2 - x ^ 2 ≤ 3 * τ := by linarith [b0.2]
    have b4 : -(3 * τ) ≤ v ^ 2 - x ^ 2 := by linarith [b0.1]
    have b5 : (t - r) ^ 2 ≤ 6 * τ := by
      have b7 : t ^ 2 - r ^ 2 ≤ 6 * τ := by linarith
      have b8 : r ^ 2 - t ^ 2 ≤ 6 * τ := by linarith
      rcases le_total r t with h5 | h5
      · have h6 := mul_nonneg hr0 (sub_nonneg.2 h5)
        have h7 : (t - r) ^ 2 = t ^ 2 - r ^ 2 - 2 * (r * (t - r)) := by ring
        linarith
      · have h6 := mul_nonneg hy (sub_nonneg.2 h5)
        have h7 : (t - r) ^ 2 = r ^ 2 - t ^ 2 - 2 * (t * (r - t)) := by ring
        linarith
    have b6 : (v - x) ^ 2 ≤ τ := by nlinarith only [h2.1, h2.2, t0, t1]
    refine le_of_sq_le_sq ?_ hw.le
    rw [n2, a2]
    linarith [sq_nonneg w]
theorem sp_uniform {ω : ℝ} (h : HasProfile S ω) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ k in U, ∀ x, -1 + η ≤ x → x ≤ 0 → |S.net k ω (lowL ω x) - S.R k * prof x| ≤ ε * S.R k ∧
      |S.net k ω (lowR ω x) - S.R k * prof x| ≤ ε * S.R k := by
  have h1 := sp_uniform_side S (ω := ω) (Q := fun y => inner ℝ (e ω) y < 0) (fun x hx0 hx1 w hw => by
    obtain ⟨z, hz, τ, hτ, H⟩ := sp_side_point ω (s := -1) (Or.inr rfl) hx0 hx1 hw
    exact ⟨z, hz, τ, hτ, fun y hy => H y (by linarith)⟩) (fun x hx0 hx1 => (h x hx0 hx1).1) hε hη
  have h2 := sp_uniform_side S (ω := ω) (Q := fun y => 0 ≤ inner ℝ (e ω) y) (fun x hx0 hx1 w hw => by
    obtain ⟨z, hz, τ, hτ, H⟩ := sp_side_point ω (s := 1) (Or.inl rfl) hx0 hx1 hw
    exact ⟨z, hz, τ, hτ, fun y hy => H y (by linarith)⟩) (fun x hx0 hx1 => (h x hx0 hx1).2) hε hη
  filter_upwards [h1, h2] with k k1 k2 x hx0 hx1
  exact ⟨k1 x hx0 hx1, k2 x hx0 hx1⟩
variable {S}
theorem sp_levels {k : ℕ} {ω ρ ε : ℝ} (hρ1 : ρ ≤ 1)
    (hB : ∀ p : R2d × R2d, p.1 ∈ core (S.A k) → p.2 ∈ core (S.A k) → ‖S.pl k p‖ ≤ 1 + ρ)
    (h1 : (((S.st k).filter (fun p => ‖S.pl k p‖ ≤ 1 - ρ)).card : ℝ) ≤ ε * S.R k)
    (h2 : (((S.st k).filter (fun p => ‖S.pl k (S.fin k p)‖ ≤ 1 - ρ)).card : ℝ) ≤ ε * S.R k) :
    ∃ u : R2d × R2d → ℝ → ℝ, SpLevels (S.fam k ω) (fun p => cross (e ω) (S.pl k p)) (fun p => cross (e ω) (S.pl k (S.fin k p))) u
      (S.R k) ρ ε 196 ∧ (∀ p ∈ S.fam k ω, u p (cross (e ω) (S.pl k p)) = inner ℝ (e ω) (S.pl k p)) ∧
      ∀ p ∈ S.fam k ω, u p (cross (e ω) (S.pl k (S.fin k p))) = inner ℝ (e ω) (S.pl k (S.fin k p)) := by
  have hc : ‖e ω‖ = 1 := norm_e ω
  have hF : ∀ p ∈ S.fam k ω, p ∈ S.st k ∧ ‖edir p - e ω‖ ≤ 1 / 20 := fun p hp => Finset.mem_filter.1 hp
  have hu : ∀ p ∈ S.fam k ω, ∃ g : ℝ → ℝ, Continuous g ∧ ∀ x, cross (e ω) (S.pl k p) ≤ x → x ≤ cross (e ω) (S.pl k (S.fin k p)) →
      ∃ t ∈ Set.Icc 0 (S.len k p : ℝ), cross (e ω) (spT S k p t) = x ∧ inner ℝ (e ω) (spT S k p t) = g x :=
    fun p hp => sp_exists_u (hF p hp).1 (hF p hp).2
  choose! u hu1 hu2 using hu
  have hlt : ∀ p ∈ S.fam k ω, cross (e ω) (S.pl k p) < cross (e ω) (S.pl k (S.fin k p)) := by
    intro p hp
    have h3 : (0 : ℝ) < S.len k p := by
      have : 1 ≤ S.len k p := (S.mem_st.1 (hF p hp).1).one_le_hopLen
      exact_mod_cast this
    have := sp_height (hF p hp).2 (S := S) (k := k) ⟨le_rfl, h3.le⟩ ⟨h3.le, le_rfl⟩ h3
    simpa only [spT_zero, spT_len S (hF p hp).1] using this
  have hinj : ∀ p ∈ S.fam k ω, ∀ t ∈ Set.Icc 0 (S.len k p : ℝ), ∀ s ∈ Set.Icc 0 (S.len k p : ℝ),
      cross (e ω) (spT S k p t) = cross (e ω) (spT S k p s) → t = s :=
    fun p hp t ht s hs he => (sp_height (hF p hp).2 (S := S) (k := k)).injOn ht hs he
  have hua : ∀ p ∈ S.fam k ω, u p (cross (e ω) (S.pl k p)) = inner ℝ (e ω) (S.pl k p) := by
    intro p hp
    obtain ⟨t, ht, h3, h4⟩ := hu2 p hp _ le_rfl (hlt p hp).le
    have h0 : (0 : ℝ) ∈ Set.Icc 0 (S.len k p : ℝ) := ⟨le_rfl, Nat.cast_nonneg _⟩
    have := hinj p hp t ht 0 h0 (by rw [h3, spT_zero])
    rw [← h4, this, spT_zero]
  have hub : ∀ p ∈ S.fam k ω, u p (cross (e ω) (S.pl k (S.fin k p))) = inner ℝ (e ω) (S.pl k (S.fin k p)) := by
    intro p hp
    obtain ⟨t, ht, h3, h4⟩ := hu2 p hp _ (hlt p hp).le le_rfl
    have h0 : (S.len k p : ℝ) ∈ Set.Icc 0 (S.len k p : ℝ) := ⟨Nat.cast_nonneg _, le_rfl⟩
    have := hinj p hp t ht _ h0 (by rw [h3, spT_len S (hF p hp).1])
    rw [← h4, this, spT_len S (hF p hp).1]
  refine ⟨u, ⟨hlt, hu1, ?_, ?_, ?_, ?_, ?_⟩, hua, hub⟩
  · intro p hp q hq hpq x x1 x2 x3 x4 he
    obtain ⟨t, ht, h3, h4⟩ := hu2 p hp x x1 x2
    obtain ⟨s, hs, h5, h6⟩ := hu2 q hq x x3 x4
    exact hpq (sp_meet (hF p hp).1 (hF q hq).1 (hF p hp).2 (hF q hq).2 ht hs (eq_of_frame hc (by rw [h4, h6, he]) (by rw [h3, h5])))
  · intro p hp x x1 x2
    obtain ⟨t, ht, h3, h4⟩ := hu2 p hp x x1 x2
    have h5 := sp_norm_sq hc (spT S k p t)
    rw [h3, h4] at h5
    rw [← h5]
    exact pow_le_pow_left₀ (norm_nonneg _) (sp_norm_le (hF p hp).1 hB ht) 2
  · refine le_trans ?_ h1
    exact_mod_cast Finset.card_le_card (fun p hp => by
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hp
      rw [hua p h3, ← sp_norm_sq hc] at h4
      exact Finset.mem_filter.2 ⟨(hF p h3).1, le_of_sq_le_sq h4 (by linarith)⟩)
  · refine le_trans ?_ h2
    exact_mod_cast Finset.card_le_card (fun p hp => by
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hp
      rw [hub p h3, ← sp_norm_sq hc] at h4
      exact Finset.mem_filter.2 ⟨(hF p h3).1, le_of_sq_le_sq h4 (by linarith)⟩)
  · intro x v l hl
    refine sp_few (S := S) (k := k) hc (fun p hp => hF p (Finset.mem_filter.1 hp).1) hl (x := x) (v := v) (fun p hp => ?_)
    obtain ⟨h3, h4, h5, h6, h7⟩ := Finset.mem_filter.1 hp
    obtain ⟨t, ht, h8, h9⟩ := hu2 p h3 x h4 h5
    exact ⟨t, ht, h8, by rw [h9]; exact h6, by rw [h9]; exact h7⟩
theorem sp_fam_pi (k : ℕ) (ω : ℝ) (f : R2d × R2d → ℝ) : ∑ p ∈ S.fam k (ω + Real.pi), f p = ∑ p ∈ S.fam k ω, f (S.rv k p) := by
  have h1 : ∀ p, edir (S.rv k p) - -e ω = -(edir p - e ω) := fun p => by rw [S.edir_rv]; abel
  have h2 : ∀ p, edir (S.rv k p) - e ω = -(edir p - -e ω) := fun p => by rw [S.edir_rv]; abel
  refine Finset.sum_bij' (fun p _ => S.rv k p) (fun p _ => S.rv k p) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hp
    rw [e_add_pi] at h4
    exact Finset.mem_filter.2 ⟨S.rv_mem h3, by rw [h2, norm_neg]; exact h4⟩
  · intro p hp
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_filter.2 ⟨S.rv_mem h3, by rw [e_add_pi, h1, norm_neg]; exact h4⟩
  · exact fun p hp => S.rv_rv (Finset.mem_filter.1 hp).1
  · exact fun p hp => S.rv_rv (Finset.mem_filter.1 hp).1
  · exact fun p hp => by rw [S.rv_rv (Finset.mem_filter.1 hp).1]
variable (S)
theorem spans {ω : ℝ} (h : HasProfile S ω) (h' : HasProfile S (ω + Real.pi)) : Spans S ω := by
  intro η₀ hη₀
  set η := min 1 η₀ with hηdef
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηle : η ≤ η₀ := min_le_right _ _
  have hρ : 0 < (η / 20000) ^ 2 := by positivity
  have hsq : √((η / 20000) ^ 2) = η / 20000 := Real.sqrt_sq (by positivity)
  set ρ := (η / 20000) ^ 2 with hρdef
  have hρle : ρ ≤ η / 20000 := by rw [hρdef]; nlinarith
  have hρ1 : ρ < 1 := by linarith
  filter_upwards [sp_uniform S h (ε := η / 1000) (by positivity) hη, sp_uniform S h' (ε := η / 1000) (by positivity) hη,
    S.pl_le hρ, S.inner_start (r := 1 - ρ) (by linarith) (η / 1000) (by positivity),
    S.inner_end (r := 1 - ρ) (by linarith) (η / 1000) (by positivity), S.R_ge (20000 / η)] with k k1 k2 k3 k4 k5 k6
  have hR := S.R_pos k
  have hηR : 20000 ≤ η * S.R k := by
    rw [div_le_iff₀ hη] at k6
    linarith
  obtain ⟨u, hu, hua, hub⟩ := sp_levels (S := S) (k := k) (ω := ω) hρ1.le k3 k4 k5
  have hc0 : ∀ y : R2d, cross (e (ω + Real.pi)) y = -cross (e ω) y := fun y => by rw [e_add_pi]; simp [cross]; ring
  have hi0 : ∀ y : R2d, inner ℝ (e (ω + Real.pi)) y = -inner ℝ (e ω) y := fun y => by rw [e_add_pi, inner_neg_left]
  suffices hs : ∃ p ∈ S.fam k ω, cross (e ω) (S.pl k p) ≤ -1 + η ∧ 1 - η ≤ cross (e ω) (S.pl k (S.fin k p)) by
    obtain ⟨p, hp, h1, h2⟩ := hs
    exact ⟨p, hp, by linarith, by linarith⟩
  refine spSpan hu (η := η) ?_ ?_ hR hρ.le hρ1 (by norm_num) (by positivity) hη.le hη1 ?_
  · intro x hx0 hx1
    have eL : spNetL (S.fam k ω) (fun p => cross (e ω) (S.pl k p)) (fun p => cross (e ω) (S.pl k (S.fin k p))) u x =
        S.net k ω (lowL ω x) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [hua p hp, hub p hp]
      rfl
    have eR : spNetR (S.fam k ω) (fun p => cross (e ω) (S.pl k p)) (fun p => cross (e ω) (S.pl k (S.fin k p))) u x =
        S.net k ω (lowR ω x) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [hua p hp, hub p hp]
      rfl
    rw [eL, eR]
    exact k1 x hx0 hx1
  · intro x hx0 hx1
    have mL : ∀ y, ind (lowL (ω + Real.pi) x) y = spI (-inner ℝ (e ω) y < 0 ∧ -cross (e ω) y ≤ x) := fun y => by
      rw [← hc0, ← hi0]; rfl
    have mR : ∀ y, ind (lowR (ω + Real.pi) x) y = spI (0 ≤ -inner ℝ (e ω) y ∧ -cross (e ω) y ≤ x) := fun y => by
      rw [← hc0, ← hi0]; rfl
    have eL : spNetL (S.fam k ω) (fun q => -cross (e ω) (S.pl k (S.fin k q))) (fun q => -cross (e ω) (S.pl k q))
        (fun q x => -u q (-x)) x = S.net k (ω + Real.pi) (lowL (ω + Real.pi) x) := by
      unfold LexSeq.net
      rw [sp_fam_pi]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [neg_neg, hua p hp, hub p hp, S.pl_rv, S.pl_fin_rv (Finset.mem_filter.1 hp).1, mL]
    have eR : spNetR (S.fam k ω) (fun q => -cross (e ω) (S.pl k (S.fin k q))) (fun q => -cross (e ω) (S.pl k q))
        (fun q x => -u q (-x)) x = S.net k (ω + Real.pi) (lowR (ω + Real.pi) x) := by
      unfold LexSeq.net
      rw [sp_fam_pi]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [neg_neg, hua p hp, hub p hp, S.pl_rv, S.pl_fin_rv (Finset.mem_filter.1 hp).1, mR]
    rw [eL, eR]
    exact k2 x hx0 hx1
  · rw [hsq]
    have h3 : ρ * S.R k ≤ η / 20000 * S.R k := mul_le_mul_of_nonneg_right hρle hR.le
    nlinarith
end E99Hoop.LargeC
end

section -- E99Hoop.LargeCell.PhaseDisk
open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsLexMinimalOptimum core edgesT)
open E99Hoop.SecOne
namespace E99Hoop.LargeC
noncomputable section
variable (S : LexSeq)
open LexSeq
theorem ph_fill_not (hF : ShortSides S) (hS : SmallCells S) {x : R2d} {s : ℝ} (hs : 0 < s) (hx : ‖x‖ + s < 1) :
    ¬ S.Negl2 (fun k => (((S.rh k).filter (S.phIn k x s)).card : ℝ)) := by
  intro h
  have hπ := Real.pi_gt_three
  have h1 := ph_fill S hF hS (x := x) (s := s / 2) (ε := min (s / 2) (s ^ 2 / 4)) (by positivity) (by linarith) (by positivity)
  obtain ⟨k, h1, h2⟩ := (h1.and (h (s ^ 2 / 8) (by positivity))).exists
  have hR := S.R_pos k
  have h3 : ∑ Q ∈ (S.rh k).filter (S.phIn k x (s / 2 + min (s / 2) (s ^ 2 / 4))), rhombusArea Q ≤
      (((S.rh k).filter (S.phIn k x s)).card : ℝ) := by
    calc _ ≤ ∑ Q ∈ (S.rh k).filter (S.phIn k x (s / 2 + min (s / 2) (s ^ 2 / 4))), (1 : ℝ) :=
          Finset.sum_le_sum (fun Q hQ => (ph_area_bounds S k (Finset.mem_filter.1 hQ).1).2)
      _ = (((S.rh k).filter (S.phIn k x (s / 2 + min (s / 2) (s ^ 2 / 4)))).card : ℝ) := by simp
      _ ≤ _ := by
        refine Nat.cast_le.2 (Finset.card_le_card (fun Q hQ => ?_))
        obtain ⟨hQ1, hQ2⟩ := Finset.mem_filter.1 hQ
        refine Finset.mem_filter.2 ⟨hQ1, fun v hv => (hQ2 v hv).trans ?_⟩
        have := min_le_left (s / 2) (s ^ 2 / 4)
        exact mul_le_mul_of_nonneg_right (by linarith) hR.le
  have h4 := min_le_right (s / 2) (s ^ 2 / 4)
  have h5 : (s ^ 2 / 4) * S.R k ^ 2 ≤ (Real.pi * (s / 2) ^ 2 - min (s / 2) (s ^ 2 / 4)) * S.R k ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg s]) (by positivity)
  have h6 : 0 < s ^ 2 * S.R k ^ 2 := by positivity
  linarith
theorem ph_apart (P : Finset ℂ) : ∃ κ > 0, ∀ p ∈ P, ∀ q ∈ P, p ≠ q → κ ≤ ‖p - q‖ := by
  rcases (P.offDiag).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun p hp q hq hne => ?_⟩
    have : (p, q) ∈ P.offDiag := Finset.mem_offDiag.2 ⟨hp, hq, hne⟩
    rw [h] at this
    exact absurd this (Finset.notMem_empty _)
  · obtain ⟨t, ht, hmin⟩ := P.offDiag.exists_min_image (fun t => ‖t.1 - t.2‖) h
    refine ⟨‖t.1 - t.2‖, norm_pos_iff.2 (sub_ne_zero.2 (Finset.mem_offDiag.1 ht).2.2), fun p hp q hq hne => ?_⟩
    exact hmin (p, q) (Finset.mem_offDiag.2 ⟨hp, hq, hne⟩)
theorem ph_classified {r : ℝ} (hr : r < 1) : ∃ P : Finset ℂ, (∀ p ∈ P, ‖p‖ = 1) ∧ ∀ η > 0, ∃ B : (k : ℕ) → Finset (Finset R2d),
    S.Negl2 (fun k => ((B k).card : ℝ)) ∧ ∀ᶠ k in U, ∀ Q ∈ S.rh k, Q ∉ B k → ∀ x : R2d, ‖x‖ ≤ r → S.phIn k x ((1 - r) / 8) Q →
      ∀ s ∈ S.st k, phOn (core (S.A k)) s Q → ∃ p ∈ P, ‖phDir s - p‖ ≤ η := by
  have hρ : 0 < (1 - r) / 4 := by linarith
  obtain ⟨P, hP1, hP⟩ := ph_clusters S hρ
  refine ⟨P, hP1, fun η hη => ?_⟩
  let T : (k : ℕ) → Finset (R2d × R2d) := fun k =>
    (S.st k).filter (fun s => (1 - r) / 4 * S.R k ≤ S.len k s ∧ ∀ p ∈ P, η < ‖phDir s - p‖)
  have h2 := ph_negl_on S (T := T) (fun k => Finset.filter_subset _ _) (hP η hη)
  have h3 := ph_bad S (m := 1) (r' := (1 + r) / 2) one_pos (by linarith)
  refine ⟨fun k => (S.rh k).filter (fun Q => ∃ s ∈ T k, phOn (core (S.A k)) s Q) ∪
    (S.rh k).filter (fun Q => ¬ phGood S k 1 ((1 + r) / 2) Q), ?_, ?_⟩
  · exact (h2.add h3).mono (Eventually.of_forall fun k => by exact_mod_cast Finset.card_union_le _ _)
  · filter_upwards [S.R_ge (8 / (1 - r))] with k hk Q hQ hB x hx hin s hs ho
    have hR := S.R_pos k
    rw [div_le_iff₀ (by linarith)] at hk
    rw [Finset.mem_union, not_or, Finset.mem_filter, Finset.mem_filter] at hB
    obtain ⟨b1, b2⟩ := hB
    have hg : phGood S k 1 ((1 + r) / 2) Q := by
      by_contra h
      exact b2 ⟨hQ, h⟩
    obtain ⟨g1, g2⟩ := hg.2 s hs ho
    obtain ⟨i, hi, i1, -, -⟩ := ph_index S hs ho hx hin g1 g2
    by_contra hno
    push Not at hno
    refine b1 ⟨hQ, s, Finset.mem_filter.2 ⟨hs, ?_, hno⟩, ho⟩
    have : (i : ℝ) ≤ S.len k s := Nat.cast_le.2 hi
    linarith
theorem ph_disk (hF : ShortSides S) (hS : SmallCells S) {r : ℝ} (hr0 : 0 < r) (hr : r < 1) :
    ∃ p : ℂ, ‖p‖ = 1 ∧ ∀ η > 0, S.Negl2 (fun k => (((S.rh k).filter (fun Q => S.phIn k 0 r Q ∧ S.phFar k p η Q)).card : ℝ)) := by
  obtain ⟨P, hP1, hP⟩ := ph_classified S hr
  obtain ⟨κ, hκ, hap⟩ := ph_apart P
  obtain ⟨δ, hδ, hδ1, hex⟩ := ph_exclude S hr hκ
  let H : ℝ → R2d → ℂ → Prop := fun t x p => ¬ S.Negl2 (fun k => (((S.rh k).filter (fun Q => S.phIn k x t Q ∧ S.phNear k p (κ / 3) Q)).card : ℝ))
  have hmono : ∀ x y : R2d, ‖x - y‖ ≤ δ / 2 → ∀ p, H (δ / 2) y p → H δ x p := by
    intro x y hxy p h1 h2
    refine h1 (h2.mono (Eventually.of_forall fun k => Nat.cast_le.2 (Finset.card_le_card (fun Q hQ => ?_))))
    obtain ⟨q1, q2, q3⟩ := Finset.mem_filter.1 hQ
    refine Finset.mem_filter.2 ⟨q1, fun v hv => ?_, q3⟩
    have hR := S.R_pos k
    have e : v - S.o k - S.R k • x = (v - S.o k - S.R k • y) - S.R k • (x - y) := by module
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hR.le]
    have := q2 v hv
    have h3 : S.R k * ‖x - y‖ ≤ S.R k * (δ / 2) := mul_le_mul_of_nonneg_left hxy hR.le
    linarith
  have huniq : ∀ x : R2d, ‖x‖ ≤ r → ∀ p ∈ P, ∀ q ∈ P, H δ x p → H δ x q → p = q := by
    intro x hx p hp q hq h1 h2
    by_contra hne
    rcases hex x hx p q (hap p hp q hq hne) with h | h
    · exact h1 h
    · exact h2 h
  have hexi : ∀ x : R2d, ‖x‖ ≤ r → ∃ p ∈ P, H (δ / 2) x p := by
    intro x hx
    by_contra hno
    push Not at hno
    have hno' : ∀ p ∈ P, S.Negl2 (fun k => (((S.rh k).filter (fun Q => S.phIn k x (δ / 2) Q ∧ S.phNear k p (κ / 3) Q)).card : ℝ)) :=
      fun p hp => not_not.1 (hno p hp)
    obtain ⟨B, hB1, hB2⟩ := hP (κ / 3) (by positivity)
    refine ph_fill_not S hF hS (x := x) (s := δ / 2) (by positivity) (by linarith) ?_
    refine (hB1.add (ph_negl2_sum S P _ hno')).mono ?_
    filter_upwards [hB2] with k hk
    have hR := S.R_pos k
    have hsub : (S.rh k).filter (S.phIn k x (δ / 2)) ⊆ B k ∪ P.biUnion (fun p =>
        (S.rh k).filter (fun Q => S.phIn k x (δ / 2) Q ∧ S.phNear k p (κ / 3) Q)) := by
      intro Q hQ
      obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hQ
      rw [Finset.mem_union]
      by_cases hb : Q ∈ B k
      · exact Or.inl hb
      · obtain ⟨s, hs, ho⟩ := ph_exists_on_st S k q1
        obtain ⟨p, hp, hd⟩ := hk Q q1 hb x hx (fun v hv => (q2 v hv).trans (mul_le_mul_of_nonneg_right (by linarith) hR.le)) s hs ho
        exact Or.inr (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_filter.2 ⟨q1, q2, s, hs, ho, hd⟩⟩)
    have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    exact_mod_cast h1
  choose! φ hφ1 hφ2 using hexi
  have hconst : ∀ x : R2d, ‖x‖ ≤ r → φ x = φ 0 := by
    let D : Set R2d := Metric.closedBall 0 r
    have : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.1 (convex_closedBall (0 : R2d) r).isPreconnected
    have hloc : IsLocallyConstant (fun x : D => φ x) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      have hx : ‖(x : R2d)‖ ≤ r := mem_closedBall_zero_iff.1 x.2
      have hn : ∀ᶠ y : D in nhds x, dist y x < δ / 2 := Metric.ball_mem_nhds x (by positivity)
      filter_upwards [hn] with y hy
      have hy' : ‖(y : R2d)‖ ≤ r := mem_closedBall_zero_iff.1 y.2
      have hd : ‖(x : R2d) - y‖ ≤ δ / 2 := by
        rw [← dist_eq_norm, dist_comm]
        exact hy.le
      exact huniq x hx _ (hφ1 y hy') _ (hφ1 x hx) (hmono x y hd _ (hφ2 y hy'))
        (hmono x x (by rw [sub_self, norm_zero]; positivity) _ (hφ2 x hx))
    intro x hx
    have h0 : (0 : R2d) ∈ D := Metric.mem_closedBall_self hr0.le
    exact hloc.apply_eq_of_preconnectedSpace (⟨x, mem_closedBall_zero_iff.2 hx⟩ : D) ⟨0, h0⟩
  have h00 : ‖(0 : R2d)‖ ≤ r := by rw [norm_zero]; exact hr0.le
  refine ⟨φ 0, hP1 _ (hφ1 0 h00), fun η hη => ?_⟩
  have hlight : ∀ x : R2d, ‖x‖ ≤ r → ∀ q ∈ P, q ≠ φ 0 →
      S.Negl2 (fun k => (((S.rh k).filter (fun Q => S.phIn k x δ Q ∧ S.phNear k q (κ / 3) Q)).card : ℝ)) := by
    intro x hx q hq hne
    by_contra h
    refine hne ?_
    rw [← hconst x hx]
    exact huniq x hx q hq _ (hφ1 x hx) h (hmono x x (by rw [sub_self, norm_zero]; positivity) _ (hφ2 x hx))
  obtain ⟨F, hF1, hF2, hF3⟩ := (isCompact_closedBall (0 : R2d) r).finite_cover_balls (show 0 < δ / 2 by positivity)
  obtain ⟨B, hB1, hB2⟩ := hP (min η (κ / 3)) (by positivity)
  have hsum := ph_negl2_sum S (hF2.toFinset ×ˢ P.erase (φ 0))
    (fun t k => (((S.rh k).filter (fun Q => S.phIn k t.1 δ Q ∧ S.phNear k t.2 (κ / 3) Q)).card : ℝ)) (by
      rintro ⟨x, q⟩ ht
      obtain ⟨t1, t2⟩ := Finset.mem_product.1 ht
      obtain ⟨t3, t4⟩ := Finset.mem_erase.1 t2
      exact hlight x (mem_closedBall_zero_iff.1 (hF1 (hF2.mem_toFinset.1 t1))) q t4 t3)
  refine (hB1.add hsum).mono ?_
  filter_upwards [hB2, S.R_ge (4 / δ)] with k hk hRk
  have hR := S.R_pos k
  rw [div_le_iff₀ hδ] at hRk
  have hsub : (S.rh k).filter (fun Q => S.phIn k 0 r Q ∧ S.phFar k (φ 0) η Q) ⊆ B k ∪ (hF2.toFinset ×ˢ P.erase (φ 0)).biUnion
      (fun t => (S.rh k).filter (fun Q => S.phIn k t.1 δ Q ∧ S.phNear k t.2 (κ / 3) Q)) := by
    intro Q hQ
    obtain ⟨q1, q2, s, hs, ho, hfar⟩ := Finset.mem_filter.1 hQ
    rw [Finset.mem_union]
    by_cases hb : Q ∈ B k
    · exact Or.inl hb
    · obtain ⟨-, -, v, hv, -⟩ := phOn_near (S.sep k) (S.tri k) (S.mem_st.1 hs) ho
      have hv1 := q2 v hv
      rw [smul_zero, sub_zero] at hv1
      have hv2 : (S.R k)⁻¹ • (v - S.o k) ∈ Metric.closedBall (0 : R2d) r := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_le_iff₀ hR]
        linarith
      obtain ⟨x, hx, hxv⟩ := Set.mem_iUnion₂.1 (hF3 hv2)
      have hxr : ‖x‖ ≤ r := mem_closedBall_zero_iff.1 (hF1 hx)
      have hv3 : ‖v - S.o k - S.R k • x‖ ≤ δ / 2 * S.R k := by
        have e : v - S.o k - S.R k • x = S.R k • ((S.R k)⁻¹ • (v - S.o k) - x) := by
          rw [smul_sub, smul_inv_smul₀ hR.ne']
        rw [e, norm_smul, Real.norm_of_nonneg hR.le, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ hR.le
        rw [← dist_eq_norm]
        exact (Metric.mem_ball.1 hxv).le
      have hin : S.phIn k x δ Q := by
        intro w hw
        have h1 := ph_diam S k q1 hw hv
        have e : w - S.o k - S.R k • x = (w - v) + (v - S.o k - S.R k • x) := by abel
        rw [e]
        refine (norm_add_le _ _).trans ?_
        linarith
      obtain ⟨q, hq, hd⟩ := hk Q q1 hb x hxr (fun w hw => (hin w hw).trans (mul_le_mul_of_nonneg_right hδ1 hR.le)) s hs ho
      have hne : q ≠ φ 0 := by
        rintro rfl
        exact absurd (hd.trans (min_le_left _ _)) (not_le.2 hfar)
      refine Or.inr (Finset.mem_biUnion.2 ⟨(x, q), Finset.mem_product.2 ⟨hF2.mem_toFinset.2 hx, Finset.mem_erase.2 ⟨hne, hq⟩⟩, ?_⟩)
      exact Finset.mem_filter.2 ⟨q1, hin, s, hs, ho, hd.trans (min_le_right _ _)⟩
  have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  exact_mod_cast h1
end
end E99Hoop.LargeC
end

section -- E99Hoop.LargeCell.EqOne
open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsSide IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT hullCentre)
open E99Hoop.SecOne
namespace E99Hoop.LargeC
variable (S : LexSeq)
theorem eo_sum_dist_le {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) {X : Finset R2d} (hX : IsCell A X) :
    ∑ p ∈ ccwSides X, dist p.1 p.2 ≤ 2 * (X.card : ℝ) := by
  have h1 : ∀ p ∈ ccwSides X, dist p.1 p.2 ≤ 1 + if dist p.1 p.2 ≠ 1 then (X.card : ℝ) else 0 := fun p hp => by
    have hs := mem_ccwSides.1 hp
    split_ifs with hd
    · have := IsCell.dist_corner_le_card h hX hs.1 hs.2.1
      linarith
    · rw [not_not.1 hd, add_zero]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
    card_ccwSides hX.2.1 hX.three_le]
  have h2 : (((ccwSides X).filter (fun p => dist p.1 p.2 ≠ 1)).card : ℝ) ≤ 1 := by
    exact_mod_cast IsCell.card_added_le_one h hX
  have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) X.card)
  linarith
theorem eo_cell_le {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) {X : Finset R2d} (hX : IsCell A X) {o : R2d} {R s a b : ℝ}
    (hR : 0 < R) (hab : a < b) (hb : b ≤ a + Real.pi / 2) (hs : s ≤ 1 / 20) (hsm : (X.card : ℝ) ≤ s * R)
    (hpl : ∀ p ∈ ccwSides X, ‖place o R p‖ ≤ 1 + s) :
    ‖∑ p ∈ ccwSides X, ind (cone a b) (place o R p) • edir p‖ ≤ 2 * (((ccwSides X).filter (fun p => ‖place o R p‖ ≤ 1 - s ∨
      ‖place o R p - e a‖ ≤ 8 * s ∨ ‖place o R p - e b‖ ≤ 8 * s)).card : ℝ) := by
  by_cases hall : ∀ p ∈ ccwSides X, ∀ q ∈ ccwSides X, ind (cone a b) (place o R p) = ind (cone a b) (place o R q)
  · have h0 : ∑ p ∈ ccwSides X, ind (cone a b) (place o R p) • edir p = 0 := by
      rcases (ccwSides X).eq_empty_or_nonempty with h1 | ⟨q, hq⟩
      · rw [h1, Finset.sum_empty]
      · rw [Finset.sum_congr rfl (fun p hp => by rw [hall p hp q hq]), ← Finset.smul_sum]
        have : ∑ p ∈ ccwSides X, edir p = 0 := sum_ccwSides_sub hX.2.1 hX.three_le
        rw [this, smul_zero]
    rw [h0, norm_zero]
    positivity
  · push Not at hall
    obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := hall
    have hP : (ccwSides X).filter (fun p => ‖place o R p‖ ≤ 1 - s ∨
        ‖place o R p - e a‖ ≤ 8 * s ∨ ‖place o R p - e b‖ ≤ 8 * s) = ccwSides X := by
      refine Finset.filter_true_of_mem (fun p hp => ?_)
      by_cases hin : ‖place o R p‖ ≤ 1 - s
      · exact Or.inl hin
      right
      push Not at hin
      obtain ⟨q, hq, hpq⟩ : ∃ q ∈ ccwSides X, ind (cone a b) (place o R p) ≠ ind (cone a b) (place o R q) := by
        by_contra hno
        push Not at hno
        exact hne ((hno p₁ hp₁).symm.trans (hno p₂ hp₂))
      have hd : ‖place o R p - place o R q‖ ≤ s := by
        unfold place
        rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR, inv_mul_le_iff₀ hR, mul_comm R]
        exact (IsCell.dist_midpt_le_card h hX hp hq).trans hsm
      have h1 := hpl p hp
      have h2 := hpl q hq
      have h3 := abs_le.1 ((abs_norm_sub_norm_le _ _).trans hd)
      have h4 := cone_boundary hab hb (s := 2 * s) (by linarith) (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩)
        (abs_le.2 ⟨by linarith [h3.1, h3.2], by linarith [h3.1, h3.2]⟩) (hd.trans (by linarith)) hpq
      rcases h4 with h4 | h4
      · exact Or.inl (h4.trans (by linarith))
      · exact Or.inr (h4.trans (by linarith))
    rw [hP, card_ccwSides hX.2.1 hX.three_le]
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum (fun p _ => ?_)) (eo_sum_dist_le h hX))
    refine (eo_norm_ind_smul_le _ _ _).trans (le_of_eq ?_)
    rw [dist_comm, dist_eq_norm]
    rfl
theorem eo_cells (hS : SmallCells S) {a b : ℝ} (hab : a < b) (hb : b ≤ a + Real.pi / 2) :
    S.Negl (fun k => ‖∑ X ∈ excCells (S.A k), ∑ p ∈ ccwSides X, ind (cone a b) (S.pl k p) • edir p‖) := by
  intro ε hε
  obtain ⟨s, hs0, hs1, hs2⟩ : ∃ s > 0, s ≤ ε / 12800 ∧ s ≤ 1 / 20 :=
    ⟨min (ε / 12800) (1 / 20), lt_min (by linarith) (by norm_num), min_le_left _ _, min_le_right _ _⟩
  filter_upwards [hS s hs0, S.pl_le hs0, S.inner_exc (r := 1 - s) (by linarith) (ε / 4) (by linarith),
    S.ball_exc (norm_e a) (w := 8 * s) (by linarith), S.ball_exc (norm_e b) (w := 8 * s) (by linarith)] with k h1 h2 h3 h4 h5
  have hR := S.R_pos k
  have hc : ∀ X ∈ excCells (S.A k), ‖∑ p ∈ ccwSides X, ind (cone a b) (S.pl k p) • edir p‖ ≤
      2 * (((ccwSides X).filter (fun p => ‖S.pl k p‖ ≤ 1 - s ∨ ‖S.pl k p - e a‖ ≤ 8 * s ∨ ‖S.pl k p - e b‖ ≤ 8 * s)).card : ℝ) := by
    intro X hX
    have hX' := isCell_of_exc hX
    exact eo_cell_le (S.lex k) hX' hR hab hb hs2 (h1 X hX)
      (fun p hp => h2 p (hX'.1 (mem_ccwSides.1 hp).1) (hX'.1 (mem_ccwSides.1 hp).2.1))
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hc).trans ?_)
  rw [← Finset.mul_sum]
  have h6 : ∑ X ∈ excCells (S.A k), (((ccwSides X).filter (fun p => ‖S.pl k p‖ ≤ 1 - s ∨ ‖S.pl k p - e a‖ ≤ 8 * s ∨
      ‖S.pl k p - e b‖ ≤ 8 * s)).card : ℝ) = (((S.exS k).filter (fun x => ‖S.pl k x.2‖ ≤ 1 - s ∨ ‖S.pl k x.2 - e a‖ ≤ 8 * s ∨
      ‖S.pl k x.2 - e b‖ ≤ 8 * s)).card : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    simp only [Finset.card_filter]
    unfold LexSeq.exS
    rw [Finset.sum_sigma]
  have h7 : (((S.exS k).filter (fun x => ‖S.pl k x.2‖ ≤ 1 - s ∨ ‖S.pl k x.2 - e a‖ ≤ 8 * s ∨
      ‖S.pl k x.2 - e b‖ ≤ 8 * s)).card : ℝ) ≤ ((S.exS k).filter (fun x => ‖S.pl k x.2‖ ≤ 1 - s)).card +
      (((S.exS k).filter (fun x => ‖S.pl k x.2 - e a‖ ≤ 8 * s)).card + ((S.exS k).filter (fun x => ‖S.pl k x.2 - e b‖ ≤ 8 * s)).card) := by
    rw [Finset.filter_or, Finset.filter_or]
    exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
  rw [h6]
  have h8 : s * S.R k ≤ ε / 12800 * S.R k := mul_le_mul_of_nonneg_right hs1 hR.le
  linarith
theorem eo_net_add_pi (k : ℕ) (J : Set R2d) (α : ℝ) : S.net k (α + Real.pi) J = -S.net k α J := by
  unfold LexSeq.net
  rw [← Finset.sum_neg_distrib]
  have hmem : ∀ β, ∀ p ∈ S.fam k (β + Real.pi), S.rv k p ∈ S.fam k β := fun β p hp => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    refine Finset.mem_filter.2 ⟨S.rv_mem h1, ?_⟩
    rw [e_add_pi] at h2
    have h3 : -edir p - e β = -(edir p - -e β) := by abel
    rw [S.edir_rv, h3, norm_neg]
    exact h2
  have hst : ∀ β, ∀ p ∈ S.fam k β, p ∈ S.st k := fun β p hp => (Finset.mem_filter.1 hp).1
  refine Finset.sum_nbij' (S.rv k) (S.rv k) (hmem α) (fun p hp => hmem (α + Real.pi) p ?_) (fun p hp => S.rv_rv (hst _ p hp))
    (fun p hp => S.rv_rv (hst _ p hp)) (fun p hp => ?_)
  · have h : e (α + Real.pi + Real.pi) = e α := by rw [e_add_pi, e_add_pi, neg_neg]
    unfold LexSeq.fam at hp ⊢
    rwa [h]
  · rw [S.pl_rv, S.pl_fin_rv (hst _ p hp)]
    ring
theorem eo_pair (k : ℕ) (J : Set R2d) (α : ℝ) : S.net k (α + Real.pi) J • e (α + Real.pi) = S.net k α J • e α := by
  rw [eo_net_add_pi, e_add_pi, smul_neg, neg_smul, neg_neg]
theorem eo_six (k : ℕ) (J : Set R2d) (ω : ℝ) : S.net k ω J • e ω + S.net k (ω + 2 * Real.pi / 3) J • e (ω + 2 * Real.pi / 3) +
    S.net k (ω - 2 * Real.pi / 3) J • e (ω - 2 * Real.pi / 3) =
    (1 / 2 : ℝ) • ∑ j ∈ Finset.range 6, S.net k (ω + (j : ℕ) * (Real.pi / 3)) J • e (ω + (j : ℕ) * (Real.pi / 3)) := by
  have h0 : ω + ((0 : ℕ) : ℝ) * (Real.pi / 3) = ω := by push_cast; ring
  have h1 : ω + ((1 : ℕ) : ℝ) * (Real.pi / 3) = ω - 2 * Real.pi / 3 + Real.pi := by push_cast; ring
  have h2 : ω + ((2 : ℕ) : ℝ) * (Real.pi / 3) = ω + 2 * Real.pi / 3 := by push_cast; ring
  have h3 : ω + ((3 : ℕ) : ℝ) * (Real.pi / 3) = ω + Real.pi := by push_cast; ring
  have h4 : ω + ((4 : ℕ) : ℝ) * (Real.pi / 3) = ω - 2 * Real.pi / 3 + Real.pi + Real.pi := by push_cast; ring
  have h5 : ω + ((5 : ℕ) : ℝ) * (Real.pi / 3) = ω + 2 * Real.pi / 3 + Real.pi := by push_cast; ring
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, h0, h1, h2, h3, h4, h5]
  simp only [eo_pair]
  module
theorem eo_cos_le {t : ℕ} (h1 : 1 ≤ t) (h5 : t ≤ 5) : Real.cos (t * (Real.pi / 3)) ≤ 1 / 2 := by
  have hc := Real.cos_pi_div_three
  interval_cases t
  · rw [Nat.cast_one, one_mul, hc]
  · rw [show ((2 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 by push_cast; ring, Real.cos_pi_sub, hc]
    norm_num
  · rw [show ((3 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi by push_cast; ring, Real.cos_pi]
    norm_num
  · rw [show ((4 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi / 3 + Real.pi by push_cast; ring, Real.cos_add_pi, hc]
    norm_num
  · rw [show ((5 : ℕ) : ℝ) * (Real.pi / 3) = 2 * Real.pi - Real.pi / 3 by push_cast; ring, Real.cos_two_pi_sub, hc]
theorem eo_dir_far (ω : ℝ) {i j : ℕ} (hi : i < 6) (hj : j < 6) (hij : i ≠ j) :
    1 ≤ ‖e (ω + i * (Real.pi / 3)) - e (ω + j * (Real.pi / 3))‖ := by
  have hc : Real.cos (ω + i * (Real.pi / 3) - (ω + j * (Real.pi / 3))) ≤ 1 / 2 := by
    rcases lt_or_gt_of_ne hij with h | h
    · rw [← Real.cos_neg, show -(ω + i * (Real.pi / 3) - (ω + j * (Real.pi / 3))) = ((j - i : ℕ) : ℝ) * (Real.pi / 3) by
        rw [Nat.cast_sub h.le]; ring]
      exact eo_cos_le (by omega) (by omega)
    · rw [show ω + i * (Real.pi / 3) - (ω + j * (Real.pi / 3)) = ((i - j : ℕ) : ℝ) * (Real.pi / 3) by
        rw [Nat.cast_sub (le_of_lt h)]; ring]
      exact eo_cos_le (by omega) (by omega)
  have h2 := @norm_sub_sq_real _ _ _ (e (ω + i * (Real.pi / 3))) (e (ω + j * (Real.pi / 3)))
  rw [inner_e_e, norm_e, norm_e] at h2
  have h0 := norm_nonneg (e (ω + i * (Real.pi / 3)) - e (ω + j * (Real.pi / 3)))
  nlinarith
noncomputable def eoDir (ω : ℝ) (v : R2d) : R2d :=
  ∑ j ∈ Finset.range 6, if ‖v - e (ω + (j : ℕ) * (Real.pi / 3))‖ ≤ 1 / 20 then e (ω + (j : ℕ) * (Real.pi / 3)) else 0
theorem eo_dir_le (ω : ℝ) {v : R2d} (hv : ‖v‖ = 1) : ‖v - eoDir ω v‖ ≤ 7 := by
  have h1 : ‖eoDir ω v‖ ≤ 6 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (1 : ℝ)) (fun j _ => ?_)).trans (by simp))
    split_ifs
    · rw [norm_e]
    · rw [norm_zero]
      exact zero_le_one
  linarith [norm_sub_le v (eoDir ω v)]
theorem eo_dir_near (ω : ℝ) {v : R2d} {θ : ℝ} (hθ : θ ≤ 1 / 20) {m : ℤ} (h : ‖v - e (ω + m * (Real.pi / 3))‖ ≤ θ) :
    ‖v - eoDir ω v‖ ≤ θ := by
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
  have hd : eoDir ω v = e (ω + (j : ℕ) * (Real.pi / 3)) := by
    unfold eoDir
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hj), if_pos (h.trans hθ)]
    intro i hi hij
    rw [if_neg]
    intro h'
    have h1 := eo_dir_far ω (Finset.mem_range.1 hi) hj hij
    have h2 : e (ω + (i : ℕ) * (Real.pi / 3)) - e (ω + (j : ℕ) * (Real.pi / 3)) =
        (v - e (ω + (j : ℕ) * (Real.pi / 3))) - (v - e (ω + (i : ℕ) * (Real.pi / 3))) := by abel
    rw [h2] at h1
    linarith [norm_sub_le (v - e (ω + (j : ℕ) * (Real.pi / 3))) (v - e (ω + (i : ℕ) * (Real.pi / 3)))]
  rwa [hd]
theorem eo_sum_dir (k : ℕ) (J : Set R2d) (ω : ℝ) :
    ∑ j ∈ Finset.range 6, S.net k (ω + (j : ℕ) * (Real.pi / 3)) J • e (ω + (j : ℕ) * (Real.pi / 3)) =
      ∑ p ∈ S.st k, (ind J (S.pl k p) - ind J (S.pl k (S.fin k p))) • eoDir ω (edir p) := by
  unfold eoDir
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold LexSeq.net LexSeq.fam
  rw [Finset.sum_smul, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  split_ifs
  · rfl
  · rw [smul_zero]
theorem eo_abs_ind_sub_le (J : Set R2d) (y y' : R2d) : |ind J y - ind J y'| ≤ 1 := by
  unfold ind
  split_ifs <;> norm_num
theorem eo_strips {ω : ℝ} (hP : IsPhase S ω) {a b : ℝ} (hab : a < b) (hb : b ≤ a + Real.pi / 2) :
    S.Negl (fun k => ‖(1 / 2 : ℝ) • ∑ p ∈ S.st k, (ind (cone a b) (S.pl k p) - ind (cone a b) (S.pl k (S.fin k p))) • edir p -
      (S.net k ω (cone a b) • e ω + S.net k (ω + 2 * Real.pi / 3) (cone a b) • e (ω + 2 * Real.pi / 3) +
        S.net k (ω - 2 * Real.pi / 3) (cone a b) • e (ω - 2 * Real.pi / 3))‖) := by
  intro ε hε
  obtain ⟨θ, hθ0, hθ1, hθ2⟩ : ∃ θ > 0, θ ≤ ε / 100 ∧ θ ≤ 1 / 20 :=
    ⟨min (ε / 100) (1 / 20), lt_min (by linarith) (by norm_num), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨c, hc, hshort⟩ := cone_cross_short S hab hb (η := ε / 20) (by linarith)
  filter_upwards [hshort, hP θ hθ0 c hc (ε / 20) (by linarith)] with k h1 h2
  have hR := S.R_pos k
  rw [eo_six, eo_sum_dir, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul]
  have hpt : ∀ p ∈ S.st k, ‖(ind (cone a b) (S.pl k p) - ind (cone a b) (S.pl k (S.fin k p))) • edir p -
      (ind (cone a b) (S.pl k p) - ind (cone a b) (S.pl k (S.fin k p))) • eoDir ω (edir p)‖ ≤
      θ + ((if (S.len k p : ℝ) < c * S.R k ∧ ind (cone a b) (S.pl k p) ≠ ind (cone a b) (S.pl k (S.fin k p)) then 7 else 0) +
        if c * S.R k ≤ S.len k p ∧ ∀ m : ℤ, θ < ‖edir p - e (ω + m * (Real.pi / 3))‖ then 7 else 0) := by
    intro p hp
    have hv := S.norm_edir hp
    have g1 : (0 : ℝ) ≤ if (S.len k p : ℝ) < c * S.R k ∧ ind (cone a b) (S.pl k p) ≠ ind (cone a b) (S.pl k (S.fin k p)) then 7 else 0 := by
      split_ifs <;> norm_num
    have g2 : (0 : ℝ) ≤ if c * S.R k ≤ S.len k p ∧ ∀ m : ℤ, θ < ‖edir p - e (ω + m * (Real.pi / 3))‖ then 7 else 0 := by
      split_ifs <;> norm_num
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    have hd := eo_abs_ind_sub_le (cone a b) (S.pl k p) (S.pl k (S.fin k p))
    have hle : |ind (cone a b) (S.pl k p) - ind (cone a b) (S.pl k (S.fin k p))| * ‖edir p - eoDir ω (edir p)‖ ≤
        ‖edir p - eoDir ω (edir p)‖ := mul_le_of_le_one_left (norm_nonneg _) hd
    by_cases hnear : ∃ m : ℤ, ‖edir p - e (ω + m * (Real.pi / 3))‖ ≤ θ
    · obtain ⟨m, hm⟩ := hnear
      have := eo_dir_near ω hθ2 hm
      linarith
    · push Not at hnear
      by_cases heq : ind (cone a b) (S.pl k p) = ind (cone a b) (S.pl k (S.fin k p))
      · have h0 : |ind (cone a b) (S.pl k p) - ind (cone a b) (S.pl k (S.fin k p))| = 0 := by rw [heq, sub_self, abs_zero]
        rw [h0, zero_mul]
        linarith
      · have h7 := eo_dir_le ω hv
        rcases lt_or_ge (S.len k p : ℝ) (c * S.R k) with hl | hl
        · rw [if_pos ⟨hl, heq⟩]
          linarith
        · rw [if_pos (⟨hl, hnear⟩ : c * S.R k ≤ S.len k p ∧ _)]
          linarith
  have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at hsum
  have h3 : ((S.st k).card : ℝ) * θ ≤ 42 * S.R k * (ε / 100) :=
    mul_le_mul (S.card_st_le k) hθ1 hθ0.le (by linarith)
  have h4 : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
  rw [h4]
  have h5 : 0 < ε * S.R k := mul_pos hε hR
  linarith
theorem eo_identity (k : ℕ) (J : Set R2d) : ∑ p ∈ edgesT (S.A k), ind J (S.pl k p) • edir p =
    ∑ X ∈ excCells (S.A k), ∑ p ∈ ccwSides X, ind J (S.pl k p) • edir p +
      (1 / 2 : ℝ) • ∑ p ∈ S.st k, (ind J (S.pl k p) - ind J (S.pl k (S.fin k p))) • edir p := by
  have key : ∀ i : Fin 2, (∑ p ∈ edgesT (S.A k), ind J (S.pl k p) • edir p) i =
      (∑ X ∈ excCells (S.A k), ∑ p ∈ ccwSides X, ind J (S.pl k p) • edir p +
      (1 / 2 : ℝ) • ∑ p ∈ S.st k, (ind J (S.pl k p) - ind J (S.pl k (S.fin k p))) • edir p) i := by
    intro i
    have h := sum_edgesT_eq (S.lex k) (S.three k) (fun p => ind J (S.pl k p) * edir p i) (fun p => by
      show ind J (place _ _ (revDart p)) * edir (revDart p) i = -(ind J (place _ _ p) * edir p i)
      rw [place_revDart, revDart_edir, PiLp.neg_apply, mul_neg])
    simp only [PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
    rw [h]
    congr 2
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have h1 : edir (hopEnd (core (S.A k)) p) = edir p := edir_hopEnd _ _
    rw [h1, sub_mul]
    rfl
  exact ext2 (key 0) (key 1)
theorem eo_tendsto_zero {g : ℕ → R2d} (h : S.Negl (fun k => ‖g k‖)) : Tendsto (fun k => (S.R k)⁻¹ • g k) U (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / 2) (by positivity)] with k hk
  have hR := S.R_pos k
  rw [dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR, inv_mul_lt_iff₀ hR]
  nlinarith
theorem eqOne (hF : ShortSides S) (hS : SmallCells S) {ω : ℝ} (hP : IsPhase S ω) {a b : ℝ} (hab : a < b) (hb : b ≤ a + Real.pi / 2) :
    EqOne S ω a b := by
  have h1 := eo_rimArc S hF hab hb
  have h2 := eo_tendsto_zero S (eo_cells S hS hab hb)
  have h3 := eo_tendsto_zero S (eo_strips S hP hab hb)
  have h4 := (h1.sub h2).sub h3
  rw [sub_zero, sub_zero] at h4
  refine h4.congr (fun k => ?_)
  rw [eo_identity S k (cone a b), ← smul_sub, ← smul_sub]
  congr 1
  abel
end E99Hoop.LargeC
end

section -- E99Hoop.Cut.Example
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
noncomputable section
theorem tiltDist_le_sin (θ α : ℝ) (k : ℕ) : 2 / π * tiltDist α θ ≤ |cross (e α) (e (θ + k * (π / 3)))| := by
  rw [cross_e_e]
  set x := θ + k * (π / 3) - α with hx
  set n := round (x / π) with hn
  have hpi := Real.pi_pos
  have h1 : |x - n * π| ≤ π / 2 := by
    have h2 := abs_sub_round (x / π)
    have h3 : x - n * π = (x / π - n) * π := by field_simp
    rw [h3, abs_mul, abs_of_pos hpi]
    calc |x / π - n| * π ≤ 1 / 2 * π := by gcongr
      _ = π / 2 := by ring
  have h4 := Real.mul_abs_le_abs_sin h1
  have h5 : |Real.sin (x - n * π)| = |Real.sin x| := by
    rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [h5] at h4
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h4
  have h6 := tiltDist_add_int α θ (3 * n - k)
  rw [← h6]
  refine (tiltDist_le_abs _ _).trans (le_of_eq ?_)
  rw [abs_sub_comm, hx]
  congr 1
  push_cast
  ring
theorem exists_far_angle (θ θ' : ℝ) : ∃ α, π / 12 ≤ tiltDist α θ ∧ π / 12 ≤ tiltDist α θ' := by
  have hpi := Real.pi_pos
  have val : ∀ {t : ℝ}, 0 ≤ t → t ≤ π / 6 → ∀ β, tiltDist (β + t) β = t := by
    intro t h0 h1 β
    rw [tiltDist, add_sub_cancel_left, AddCircle.norm_coe_eq_abs_iff (π / 3) (by positivity) |>.2, abs_of_nonneg h0]
    rw [abs_of_nonneg h0, abs_of_pos (by positivity)]
    linarith
  have h1 := val (t := π / 12) (by positivity) (by linarith) θ
  have h2 : tiltDist (θ + π / 4) θ = π / 12 := by
    have h3 := val (t := π / 12) (by positivity) (by linarith) (θ + π / 4)
    rw [show θ + π / 4 + π / 12 = θ + (1 : ℤ) * (π / 3) by push_cast; ring, tiltDist_add_int, tiltDist_comm] at h3
    exact h3
  have h3 : tiltDist (θ + π / 4) (θ + π / 12) = π / 6 := by
    have h4 := val (t := π / 6) (by positivity) le_rfl (θ + π / 12)
    rwa [show θ + π / 12 + π / 6 = θ + π / 4 by ring] at h4
  by_cases h : π / 12 ≤ tiltDist (θ + π / 12) θ'
  · exact ⟨θ + π / 12, h1.ge, h⟩
  · refine ⟨θ + π / 4, h2.ge, ?_⟩
    have h4 := tiltDist_triangle (θ + π / 4) θ' (θ + π / 12)
    rw [h3, tiltDist_comm θ'] at h4
    linarith [not_le.1 h]
theorem exists_skew_two (Y : Finset R2d) (Q Q' : Cut) : ∃ d, Q.Skew d ∧ Q'.Skew d ∧ GenDir Y d := by
  have hpi := Real.pi_pos
  obtain ⟨α, h1, h2⟩ := exists_far_angle Q.θ Q'.θ
  have hc : ∀ v : R2d, Continuous fun d : R2d => |cross d v| := fun v => by
    unfold cross
    fun_prop
  have hopen : ∀ θ : ℝ, IsOpen (⋂ k ∈ Finset.range 6, {d : R2d | ‖d‖ / 10 < |cross d (e (θ + (k : ℕ) * (π / 3)))|}) := fun θ =>
    isOpen_biInter_finset fun k _ => isOpen_lt (by fun_prop) (hc _)
  have hmem : ∀ θ : ℝ, π / 12 ≤ tiltDist α θ → e α ∈ ⋂ k ∈ Finset.range 6, {d : R2d | ‖d‖ / 10 < |cross d (e (θ + (k : ℕ) * (π / 3)))|} := by
    intro θ hθ
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro k _
    have h3 := tiltDist_le_sin θ α k
    have h4 : 2 / π * (π / 12) ≤ 2 / π * tiltDist α θ := by gcongr
    have h5 : 2 / π * (π / 12) = 1 / 6 := by field_simp; norm_num
    rw [norm_e]
    linarith
  obtain ⟨d, ⟨hd1, hd2⟩, hgen⟩ := exists_genDir Y ((hopen Q.θ).inter (hopen Q'.θ)) ⟨e α, hmem _ h1, hmem _ h2⟩
  have hn : 0 < ‖d‖ := by
    have h3 := Set.mem_iInter₂.1 hd1 0 (by simp)
    rw [Set.mem_ofPred_eq] at h3
    by_contra h4
    have h5 : d = 0 := norm_le_zero_iff.1 (not_lt.1 h4)
    rw [h5] at h3
    simp [cross] at h3
  have skew : ∀ P : Cut, d ∈ ⋂ k ∈ Finset.range 6, {d : R2d | ‖d‖ / 10 < |cross d (e (P.θ + (k : ℕ) * (π / 3)))|} → P.Skew (‖d‖⁻¹ • d) := by
    intro P hP
    refine ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'], fun k => ?_⟩
    have h3 := Set.mem_iInter₂.1 hP (k % 6) (Finset.mem_range.2 (Nat.mod_lt _ (by norm_num)))
    rw [Set.mem_ofPred_eq] at h3
    have h4 : e (P.θ + ((k % 6 : ℕ) : ℝ) * (π / 3)) = e (P.θ + k * (π / 3)) := by
      rw [← e_add_int_two_pi (P.θ + ((k % 6 : ℕ) : ℝ) * (π / 3)) ((k / 6 : ℕ) : ℤ)]
      congr 1
      have h5 : ((k % 6 : ℕ) : ℝ) + 6 * ((k / 6 : ℕ) : ℝ) = k := by exact_mod_cast Nat.mod_add_div k 6
      rw [← h5, Int.cast_natCast]
      ring
    rw [h4] at h3
    rw [cross_smul_left, abs_mul, abs_of_pos (inv_pos.2 hn), ← div_eq_inv_mul, le_div_iff₀ hn]
    linarith
  refine ⟨‖d‖⁻¹ • d, skew Q hd1, skew Q' hd2, fun p hp q hq hne h0 => hgen p hp q hq hne ?_⟩
  rw [cross_smul_left] at h0
  exact (mul_eq_zero.1 h0).resolve_left (inv_pos.2 hn).ne'
theorem exists_skew (Y : Finset R2d) (Q : Cut) : ∃ d, Q.Skew d ∧ GenDir Y d := by
  obtain ⟨d, h1, -, h2⟩ := exists_skew_two Y Q Q
  exact ⟨d, h1, h2⟩
theorem Cut.TopPath.le_length {Q : Cut} {z : ℕ → R2d} {m : ℕ} (h : Q.TopPath z m) : Q.ℓ - 2 ≤ m := by
  have key : ∀ j ≤ m, Q.ps (z j) - Q.ps (z 0) ≤ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := (abs_le.1 (abs_pos_sub_le Q.z₀ Q.φ (z (j + 1)) (z j))).2
      rw [dist_comm, h.step j (by omega)] at h2
      change Q.ps (z (j + 1)) - Q.ps (z j) ≤ 1 at h2
      push_cast
      linarith
  linarith [key m le_rfl, h.first.2, h.last.1]
theorem cut_example : ∃ C : ℝ, ∀ θ φ ℓ : ℝ, 1 ≤ ℓ → ∃ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (c : ℝ),
    (Y : Set R2d) ⊆ unitLattice θ 0 ∧ Sep (Y : Set R2d) ∧ IsDelaunay Y 𝒯 ∧ CleanOn 𝒯 (slab 0 φ (ℓ / 2 + 10) (-50) 50) ∧
      Fits (unitLattice θ 0) Y (slab 0 φ (ℓ / 2 + 10) (-50) 50) 0 0 ∧ IsCut Y 𝒯 ⟨θ, 0, 0, φ, ℓ, 0, c⟩ C ∧
      ℓ - 2 - 2 * C ≤ ((Cut.lowEdges ⟨θ, 0, 0, φ, ℓ, 0, c⟩ 𝒯).card : ℝ) := by
  obtain ⟨C, hC⟩ := cutLemma
  refine ⟨C, fun θ φ ℓ hℓ => ?_⟩
  set U := slab 0 φ (ℓ / 2 + 10) (-50) 50 with hU
  have hcov : ∀ z ∈ U, ∀ x : R2d, dist x z ≤ 11 / 10 → ∃ y ∈ unitLattice θ 0, dist x y ≤ 1 := fun _ _ x _ => unitLattice_cover θ 0 x
  have hUb : U ⊆ Metric.closedBall 0 (ℓ / 2 + 60) := by
    rintro z ⟨h1, h2, h3⟩
    have h4 := dist_sq_pos_lvl 0 φ z 0
    have e1 : pos 0 φ (0 : R2d) = 0 := by rw [pos, sub_self, inner_zero_left]
    have e2 : lvl 0 φ (0 : R2d) = 0 := by rw [lvl, sub_self, inner_zero_left]
    rw [e1, e2, sub_zero, sub_zero] at h4
    have h5 : pos 0 φ z ^ 2 ≤ (ℓ / 2 + 10) ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    have h6 : lvl 0 φ z ^ 2 ≤ 50 ^ 2 := sq_le_sq' h2 h3
    rw [Metric.mem_closedBall]
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [h4]
    nlinarith
  have h0U : (0 : R2d) ∈ U := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [sub_self, inner_zero_left] <;> [rw [abs_zero]; skip; skip] <;> linarith
  obtain ⟨Y, 𝒯, hY, hd⟩ := exists_region (sep_unitLattice θ 0) ⟨0, h0U⟩ hUb (le_refl (ℓ / 2 + 60 + 3)) hcov
  have hreg := hd.region (sep_unitLattice θ 0) hUb (le_refl _) hcov hY
  have hsub : (Y : Set R2d) ⊆ unitLattice θ 0 := fun y hy => ((hY y).1 (Finset.mem_coe.1 hy)).1
  have hsep := (sep_unitLattice θ 0).mono hsub
  have hclean : CleanOn 𝒯 U := by
    refine ⟨fun T hT hne => (hreg.2 T hT hne).1, fun z hz => ?_⟩
    obtain ⟨T, hT, hzT⟩ := hreg.1 z hz
    exact Set.mem_iUnion₂.2 ⟨T, hT, hzT⟩
  have hfit : Fits (unitLattice θ 0) Y U 0 0 := by
    refine ⟨∅, ∅, by simp, by simp, fun y hy _ => ⟨y, hsub hy.1, by simp⟩, fun x hx _ => ⟨x, ?_, by simp⟩⟩
    refine Finset.mem_coe.2 ((hY x).2 ⟨hx.1, ?_⟩)
    linarith [Metric.mem_closedBall.1 (hUb hx.2)]
  obtain ⟨c, -, -, hcut⟩ := hC Y 𝒯 hsep hd 0 φ ℓ (-50) 50 0 0 θ 0 hℓ (by norm_num) le_rfl (by norm_num) le_rfl hclean hfit
  rw [zero_mul, zero_div, zero_add, zero_add, mul_one] at hcut
  refine ⟨Y, 𝒯, c, hsub, hsep, hd, hclean, hfit, hcut, ?_⟩
  obtain ⟨z, m, hz, I, g, hI, hg, hIg, hm, -⟩ := hcut.edges
  have h1 := hz.le_length
  have h2 : (I.card : ℝ) ≤ ((Cut.lowEdges ⟨θ, 0, 0, φ, ℓ, 0, c⟩ 𝒯).card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn g (fun j hj => Finset.mem_coe.2 (hIg j (Finset.mem_coe.1 hj)).1) hg
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg.trans hcut.below
  change ℓ - 2 ≤ m at h1
  linarith
end
end E99Hoop
end

section -- E99Hoop.Exchange.KeptCount
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop.Exchange
noncomputable section
namespace Win
variable {A : Finset R2d} {o : R2d}
theorem pos_centre (o : R2d) (R x : ℝ) : pos (o + R • e x) (x - π / 2) o = 0 := by
  rw [pos, sub_add_cancel_left, inner_neg_left, real_inner_smul_left, inner_e_e, sub_sub_cancel, Real.cos_pi_div_two, mul_zero, neg_zero]
theorem lvl_centre (o : R2d) (R x : ℝ) : lvl (o + R • e x) (x - π / 2) o = -R := by
  rw [lvl, sub_add_cancel_left, inner_neg_left, real_inner_smul_left, sub_add_cancel, inner_e_e, sub_self, Real.cos_zero, mul_one]
theorem dist_sq (o : R2d) (R x : ℝ) (z : R2d) :
    dist z o ^ 2 = pos (o + R • e x) (x - π / 2) z ^ 2 + (lvl (o + R • e x) (x - π / 2) z + R) ^ 2 := by
  rw [dist_sq_pos_lvl (o + R • e x) (x - π / 2) z o, pos_centre, lvl_centre, sub_zero, sub_neg_eq_add]
theorem lvl_le (h : RoundAt A o) (x : ℝ) {z : R2d} (hz : z ∈ hull A) :
    lvl (o + radius A • e x) (x - π / 2) z ≤ 11 / 10 * √(Metric.diam (A : Set R2d)) := by
  have h1 := h.outer z hz
  have h2 := (abs_le.1 (abs_lvl_sub_le (o + radius A • e x) (x - π / 2) z o)).2
  rw [lvl_centre, sub_neg_eq_add] at h2
  rw [radius] at *
  linarith
theorem slab_subset_hull (h : RoundAt A o) (x : ℝ) {η ρ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 8) (hρ : 0 < ρ) (hρ1 : ρ ≤ η / 10)
    (hD : 5 ≤ η * ρ * √(Metric.diam (A : Set R2d))) :
    slab (o + radius A • e x) (x - π / 2) (3 / 5 * (radius A * ρ)) (-(3 * η * (radius A * ρ))) (-(η / 2 * (radius A * ρ))) ⊆ hull A := by
  intro z hz
  obtain ⟨h1, h2, h3⟩ := mem_slab.1 hz
  apply h.inside
  have h4 := dist_sq o (radius A) x z
  have hD0 : 0 ≤ Metric.diam (A : Set R2d) := Metric.diam_nonneg
  have hs := Real.sq_sqrt hD0
  have hs0 := Real.sqrt_nonneg (Metric.diam (A : Set R2d))
  have hR : radius A = √(Metric.diam (A : Set R2d)) ^ 2 / 2 := by rw [radius, hs]
  change dist z o ≤ radius A - _
  generalize pos (o + radius A • e x) (x - π / 2) z = p at *
  generalize lvl (o + radius A • e x) (x - π / 2) z = l at *
  generalize √(Metric.diam (A : Set R2d)) = s at *
  generalize radius A = R at *
  have hηρ0 : 0 < η * ρ := mul_pos hη hρ
  have hηρ : η * ρ ≤ 1 / 640 := by
    calc η * ρ ≤ 1 / 8 * (1 / 80) := mul_le_mul hη1 (by linarith) hρ.le (by norm_num)
      _ = _ := by norm_num
  have hs1 : 3200 ≤ s := by linarith [mul_le_mul_of_nonneg_right hηρ hs0]
  have hR0 : 0 < R := by rw [hR]; positivity
  have hRs : 11 / 10 * s ≤ R := by rw [hR]; linarith [mul_le_mul_of_nonneg_right hs1 hs0, sq s]
  have e1 : p ^ 2 ≤ (3 / 5 * (R * ρ)) ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have e2 : 0 ≤ l + R := by
    have := mul_le_mul_of_nonneg_right hηρ hR0.le
    linarith
  have e3 : (l + R) ^ 2 ≤ (R - η / 2 * (R * ρ)) ^ 2 := pow_le_pow_left₀ e2 (by linarith) 2
  have e4 : 11 / 5 * s ≤ 9 / 10 * (η * ρ) * R := by
    rw [hR]
    have := mul_le_mul_of_nonneg_right hD hs0
    linarith [sq s]
  have e5 : (3 / 5 * (R * ρ)) ^ 2 + (R - η / 2 * (R * ρ)) ^ 2 ≤ R ^ 2 * (1 - 9 / 10 * (η * ρ)) := by
    have k1 : ρ ^ 2 ≤ η * ρ / 10 := by linarith [mul_le_mul_of_nonneg_right hρ1 hρ.le, sq ρ]
    have k2 : (η * ρ) ^ 2 ≤ η * ρ / 640 := by linarith [mul_le_mul_of_nonneg_right hηρ hηρ0.le, sq (η * ρ)]
    have k3 : (3 / 5 * (R * ρ)) ^ 2 + (R - η / 2 * (R * ρ)) ^ 2 = R ^ 2 * (9 / 25 * ρ ^ 2 + (1 - η * ρ + (η * ρ) ^ 2 / 4)) := by ring
    rw [k3]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg R)
  refine le_of_sq_le_sq ?_ (by linarith)
  rw [h4]
  have e6 := mul_le_mul_of_nonneg_left e4 hR0.le
  have e7 : (R - 11 / 10 * s) ^ 2 = R ^ 2 - R * (11 / 5 * s) + (11 / 10 * s) ^ 2 := by ring
  have e8 : R ^ 2 * (1 - 9 / 10 * (η * ρ)) = R ^ 2 - R * (9 / 10 * (η * ρ) * R) := by ring
  rw [e7]
  rw [e8] at e5
  linarith [sq_nonneg (11 / 10 * s)]
theorem le_of_sq_eq {r a b t : ℝ} (h : r ^ 2 = a ^ 2 + b ^ 2) (h1 : |a| + |b| ≤ t) : r ≤ t := by
  have h2 := abs_nonneg a
  have h3 := abs_nonneg b
  refine le_trans (abs_le_of_sq_le_sq ?_ (add_nonneg h2 h3) |> (le_abs_self r).trans) h1
  rw [h, ← sq_abs a, ← sq_abs b, add_sq]
  linarith [mul_nonneg h2 h3]
end Win
open Win
set_option maxHeartbeats 800000 in
theorem keptCount : KeptCount := by
  obtain ⟨C₁, H₁⟩ := cutLemma
  obtain ⟨C₂, hC₂, H₂⟩ := IsCut.count_above
  refine ⟨6 * C₂, by positivity, fun h hh hh1 => ?_⟩
  set c₁ := |C₁| + 1 with hc₁
  have hc0 : 1 ≤ c₁ := by linarith [abs_nonneg C₁]
  refine ⟨min (1 / 100) (h ^ 2 / (4 * c₁)), by positivity, fun κ ρ hκ hκ1 hρ hρ1 => ?_⟩
  have hκ2 : κ ≤ 1 / 100 := hκ1.trans (min_le_left _ _)
  have hκ3 : κ * (4 * c₁) ≤ h ^ 2 := (le_div_iff₀ (by positivity)).1 (hκ1.trans (min_le_right _ _))
  have hhρ : 0 < h * ρ := mul_pos hh hρ
  refine ⟨max 400 (max ((5 / (h * ρ)) ^ 2) ((800 + 4 * c₁) / (h * ρ))), ?_⟩
  intro A k v o 𝒯 hA hopt hround hdel hD x θl ol hfit
  have hD1 : 400 ≤ Metric.diam (A : Set R2d) := (le_max_left _ _).trans hD
  have hD2 : (5 / (h * ρ)) ^ 2 ≤ Metric.diam (A : Set R2d) := ((le_max_left _ _).trans (le_max_right _ _)).trans hD
  have hD3 : (800 + 4 * c₁) / (h * ρ) ≤ Metric.diam (A : Set R2d) := ((le_max_right _ _).trans (le_max_right _ _)).trans hD
  have hsq : 5 ≤ h * ρ * √(Metric.diam (A : Set R2d)) := by
    have h1 := Real.le_sqrt_of_sq_le hD2
    rwa [div_le_iff₀ hhρ, mul_comm] at h1
  have hadm := (hA.admissible hopt hdel).1
  have hcollar := slab_subset_hull hround x hh hh1 hρ hρ1 hsq
  have hlvl : ∀ z ∈ hull A, lvl (o + radius A • e x) (x - π / 2) z ≤ h * (radius A * ρ) := by
    intro z hz
    refine (lvl_le hround x hz).trans ?_
    have h1 := Real.sq_sqrt (Metric.diam_nonneg (s := (A : Set R2d)))
    have h2 := Real.sqrt_nonneg (Metric.diam (A : Set R2d))
    have h3 : h * (radius A * ρ) = h * ρ * √(Metric.diam (A : Set R2d)) * √(Metric.diam (A : Set R2d)) / 2 := by
      rw [radius]
      nth_rewrite 1 [← h1]
      ring
    rw [h3]
    nlinarith
  set L := radius A * ρ with hL
  have hLh : 400 + 2 * c₁ ≤ h * L := by
    rw [div_le_iff₀ hhρ] at hD3
    rw [hL, radius]
    linarith
  have hL1 : 3200 ≤ L := by nlinarith
  have hsub : ∀ (a b : ℝ), slab (o + radius A • e x) (x - π / 2) (L * (1 - 2 * h) / 2 + 10) a b ⊆ slab (o + radius A • e x) (x - π / 2) (3 / 5 * L) a b :=
    fun a b z hz => ⟨hz.1.trans (by nlinarith), hz.2⟩
  have hclean : CleanOn 𝒯 (slab (o + radius A • e x) (x - π / 2) (L * (1 - 2 * h) / 2 + 10) (-(3 * h * L)) (-(h / 2 * L))) := by
    refine ⟨fun T hT _ => hadm T hT, ?_⟩
    rw [hdel.cover]
    exact (hsub _ _).trans hcollar
  obtain ⟨c, hc1, hc2, hcut⟩ := H₁ A 𝒯 (fun p hp q hq => hA.sep p hp q hq) hdel (o + radius A • e x) (x - π / 2) (L * (1 - 2 * h)) (-(3 * h * L)) (-(h / 2 * L))
    κ (κ * L ^ 2) θl ol (by nlinarith) (by nlinarith) hκ.le hκ2 (by positivity) hclean (hfit.mono (hsub _ _) le_rfl le_rfl)
  set Q : Cut := ⟨θl, ol, o + radius A • e x, x - π / 2, L * (1 - 2 * h), κ, c⟩ with hQ
  refine ⟨Q, ⟨rfl, rfl, rfl, rfl, by change _ ≤ c; linarith, by change c ≤ _; linarith⟩, rfl, fun d hsk hgen => ?_⟩
  have hE : C₁ * (κ * (L * (1 - 2 * h)) + κ * L ^ 2 / (-(h / 2 * L) - -(3 * h * L)) + 1) ≤ h * L := by
    have h1 : κ * L ^ 2 / (-(h / 2 * L) - -(3 * h * L)) = κ * L / (5 / 2 * h) := by
      have : -(h / 2 * L) - -(3 * h * L) = 5 / 2 * h * L := by ring
      rw [this]
      field_simp
    rw [h1]
    have hκL : 0 < κ * L := by positivity
    have h2 : κ * (L * (1 - 2 * h)) ≤ κ * L := by nlinarith
    have h3 : 0 ≤ κ * (L * (1 - 2 * h)) := mul_nonneg hκ.le (mul_nonneg (by linarith) (by linarith))
    have h4 : c₁ * (κ * L) ≤ h * L / 32 := by
      have : κ * (4 * c₁) * L ≤ h ^ 2 * L := mul_le_mul_of_nonneg_right hκ3 (by linarith)
      nlinarith
    have h5 : c₁ * (κ * L / (5 / 2 * h)) ≤ h * L / 10 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      have : κ * (4 * c₁) * L ≤ h ^ 2 * L := mul_le_mul_of_nonneg_right hκ3 (by linarith)
      linarith
    have h6 : 0 ≤ κ * L / (5 / 2 * h) := by positivity
    have h7 : C₁ ≤ c₁ := (le_abs_self C₁).trans (by linarith)
    calc _ ≤ c₁ * (κ * (L * (1 - 2 * h)) + κ * L / (5 / 2 * h) + 1) := mul_le_mul_of_nonneg_right h7 (by linarith)
      _ ≤ c₁ * (κ * L + κ * L / (5 / 2 * h) + 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ h * L := by
        rw [mul_add, mul_add]
        linarith
  have hcount := H₂ A 𝒯 Q _ (4 * (h * L)) (fun p hp q hq => hA.sep p hp q hq) hdel (by change 1 ≤ L * (1 - 2 * h); nlinarith) hκ.le hκ2 (by linarith) hcut
    (fun T hT _ => hadm T hT) (fun y hy _ _ => by
      have h1 := hlvl y (subset_convexHull ℝ _ (Finset.mem_coe.2 hy))
      change lvl _ _ y ≤ c + _
      linarith) d hsk hgen
  have hsum : ∑ T ∈ Q.up 𝒯, exF T ≤ exIn 𝒯 (Metric.closedBall (o + radius A • e x) (radius A * ((1 / 2 + 8 * h) * ρ))) := by
    classical
    unfold exIn
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun T hT _ => (hadm T (Finset.mem_filter.1 hT).1).exF_nonneg
    obtain ⟨hT1, hTA, hTc, p, hp, hpa⟩ := Cut.mem_up.1 hT
    refine Finset.mem_filter.2 ⟨hT1, ?_⟩
    have hT3 := (hdel.triple T hT1).2.1
    have hcen := Limit.centroid_mem hT3
    have h1 : |pos (o + radius A • e x) (x - π / 2) (centroid T)| ≤ L * (1 - 2 * h) / 2 := hTc
    have h2 := hlvl _ (convexHull_mono (Finset.coe_subset.2 (hdel.triple T hT1).1) hcen)
    have h3 : c - 1 / 100 < lvl (o + radius A • e x) (x - π / 2) p := by
      have h3' := hpa.lv_gt (show Q.σ ≤ 1 / 100 by rw [hQ]; exact hκ2)
      simpa only [hQ, Cut.lv] using h3'
    have h4 := (abs_le.1 (abs_lvl_sub_le (o + radius A • e x) (x - π / 2) p (centroid T))).2
    have h5 := hTA.dist_le_two_of_mem (subset_convexHull ℝ _ (Finset.mem_coe.2 hp)) hcen
    have h6 := dist_sq_pos_lvl (o + radius A • e x) (x - π / 2) (centroid T) (o + radius A • e x)
    have k1 : pos (o + radius A • e x) (x - π / 2) (o + radius A • e x) = 0 := by rw [pos, sub_self, inner_zero_left]
    have k2 : lvl (o + radius A • e x) (x - π / 2) (o + radius A • e x) = 0 := by rw [lvl, sub_self, inner_zero_left]
    rw [k1, k2, sub_zero, sub_zero] at h6
    generalize pos (o + radius A • e x) (x - π / 2) (centroid T) = a at *
    generalize lvl (o + radius A • e x) (x - π / 2) (centroid T) = b at *
    have h7 : |b| ≤ 3 * (h * L) := abs_le.2 ⟨by linarith, by linarith⟩
    rw [Metric.mem_closedBall]
    have h8 : radius A * ((1 / 2 + 8 * h) * ρ) = L / 2 + 8 * (h * L) := by rw [hL]; ring
    rw [h8]
    exact le_of_sq_eq h6 (by linarith)
  have hfin : C₂ * (C₁ * (κ * (L * (1 - 2 * h)) + κ * L ^ 2 / (-(h / 2 * L) - -(3 * h * L)) + 1) + 4 * (h * L) + 1) ≤ 6 * C₂ * h * L := by
    calc _ ≤ C₂ * (h * L + 4 * (h * L) + h * L) := mul_le_mul_of_nonneg_left (by linarith) hC₂
      _ = _ := by ring
  refine le_trans (le_of_eq ?_) (hcount.trans (add_le_add hsum hfin))
  simp only [topPart, kept, keptRim, measureReal_def]
end
end E99Hoop.Exchange
end

section -- E99Hoop.Price.Main
open scoped EuclideanGeometry
open Real
namespace E99Hoop
theorem windowPrice {b : ℝ} (hw : ExistsWave b) : WindowPrice b := windowPrice_of cutLemma hw
theorem rimWindowPrice {b : ℝ} (hw : ExistsWave b) : RimWindowPrice b := rimWindowPrice_of cutLemma hw
theorem pairPrice {b : ℝ} (hb : 0 < b) (hw : ExistsWave b) (D3 : OneLatticeChain) (D5 : LatticeUnique) : PairPrice b :=
  pairPrice_of (Price.collar_of D3 D5) hb (windowPrice hw)
theorem rimFloor {b : ℝ} (hw : ExistsWave b) (D2 : Lat.OneLatticeDiskLarge) (D3 : OneLatticeChain) (D5 : LatticeUnique) : RimFloor b :=
  rimFloor_of (Price.collar_of D3 D5) (rimWindowPrice hw) (traceCover_of (classesIso D2 D5))
theorem erdos_99_of_waves (h1 : OneLargeCell) (h2 : CommonCorner) (h3 : HoopOfCommonCorner)
    (D2 : Lat.OneLatticeDiskLarge) (D3 : OneLatticeChain) (D5 : LatticeUnique) (hw : ExistsWave 0.2044)
    (hE : Exchange) (hP : RimPrice 0.2044) (hG : RimPrice30)
    (hW : WallBasics) (hC : WallCert) (hS : CStarFloor 0.2044) (hN : WallNear30Half) : Erdos99.erdos_99_prop :=
  erdos_99_of_lattices h1 h2 h3 D2 D5 (pairPrice (by norm_num) hw D3 D5) (rimFloor hw D2 D3 D5) hE hP hG hW hC hS hN
theorem prices_zero : WindowPrice 0 ∧ RimWindowPrice 0 := ⟨windowPrice existsWave_zero, rimWindowPrice existsWave_zero⟩
end E99Hoop
end

section -- E99Hoop.Zigzag.Lower
open scoped EuclideanGeometry
open Real
namespace E99Hoop
namespace Zigzag
noncomputable section
def WindowLower (b : ℝ) : Prop :=
  ∃ σ₀ > 0, ∃ C : ℝ, ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)), Sep (Y : Set R2d) → IsDelaunay Y 𝒯 →
    ∀ (z₀ : R2d) (φ ℓ h σ m θ θ' : ℝ) (o o' : R2d), 1 ≤ ℓ → 0 < h → h ≤ 1 / 8 → 100 ≤ h * ℓ → 0 ≤ σ → σ ≤ σ₀ → 0 ≤ m → 0 < tiltDist θ θ' →
      CleanOn 𝒯 (slab z₀ φ (ℓ / 2 + 10) (-(4 * h * ℓ) - 10) (4 * h * ℓ + 10)) →
      Fits (unitLattice θ o) Y (slab z₀ φ (ℓ / 2 + 10) (h * ℓ) (4 * h * ℓ)) σ m →
      Fits (unitLattice θ' o') Y (slab z₀ φ (ℓ / 2 + 10) (-(4 * h * ℓ)) (-(h * ℓ))) σ m →
      b * ℓ - C * (1 / tiltDist θ θ' + σ * ℓ + m / (h * ℓ) + h * ℓ + 1) ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) (-(4 * h * ℓ)) (4 * h * ℓ))
open E99Hoop.Price in
theorem windowLower {b : ℝ} (hwave : ExistsWave b) : WindowLower b := by
  classical
  obtain ⟨K, hcut⟩ := cutLemma
  obtain ⟨C, hwave⟩ := hwave
  refine ⟨1 / 100, by norm_num, 100000 * (1 + |b| + C) * (1 + |K|), ?_⟩
  intro Y 𝒯 hs hd z₀ φ ℓ h σ m θ θ' o o' hℓ hh hh8 hhℓ hσ hσ1 hm hω hU hfit hfit'
  set X := h * ℓ with hX
  have hX5 : 4 * h * ℓ = 4 * X := by rw [hX]; ring
  rw [hX5] at hU hfit hfit' ⊢
  obtain ⟨Φ, P, hw, hP⟩ := hwave θ' o' (e (φ + π / 2)) (norm_e _)
  have hC := hw.hp_C_nonneg
  obtain ⟨c₁, h1, h2, hc₁⟩ := hcut Y 𝒯 hs hd z₀ φ ℓ (-(4 * X)) (-X) σ m θ' o' hℓ (by linarith) hσ hσ1 hm
    (hU.hp_mono (slab_mono le_rfl (by linarith) (by linarith))) hfit'
  have hfl : slab z₀ (φ + π) (ℓ / 2 + 10) (-(4 * X)) (-X) = slab z₀ φ (ℓ / 2 + 10) X (4 * X) := slab_flip _ _ _ _ _
  obtain ⟨c₂, h3, h4, hc₂⟩ := hcut Y 𝒯 hs hd z₀ (φ + π) ℓ (-(4 * X)) (-X) σ m θ o hℓ (by linarith) hσ hσ1 hm
    (by rw [hfl]; exact hU.hp_mono (slab_mono le_rfl (by linarith) (by linarith))) (by rw [hfl]; exact hfit)
  set E := K * (σ * ℓ + m / (-X - -(4 * X)) + 1) with hE
  have F := facing_of (Cut.mk θ' o' z₀ φ ℓ σ c₁) (Cut.mk θ o z₀ (φ + π) ℓ σ c₂) rfl rfl rfl rfl hσ1 rfl rfl rfl rfl hσ1 𝒯
  set Q₁ := Cut.mk θ' o' z₀ φ ℓ σ c₁ with hQ₁
  set Q₂ := Cut.mk θ o z₀ (φ + π) ℓ σ c₂ with hQ₂
  obtain ⟨z, n, hz, hs1⟩ := hc₁.hp_low_sum hd hw hσ hσ1
  obtain ⟨z', n', hz', hs2⟩ := hc₂.hp_low_sum hd hw hσ hσ1
  have hp1 : b * ℓ - 2 * |b| - 2 * C ≤ _ := hz.hp_frame_le (Φ := Φ) (P := P) (C := C) hw hP
  have hp2 : _ ≤ 2 * (C / tiltDist θ θ') := hz'.hp_turned_le hw hω
  have hsum := F.between_sum (Φ := Φ) (H := 4 * X) hd hC hw.bdd hU (by linarith) (by linarith) (by linarith) (by linarith)
  have hsub : Q₁.up 𝒯 ∩ Q₂.up 𝒯 ⊆ 𝒯 := fun T hT => (F.m1.1 (Finset.mem_inter.1 hT).1).1
  have hex := hw.sum_bdry_le hd hsub fun T hT => (F.m1.1 (Finset.mem_inter.1 hT).1).2.1
  have hcen : ∀ T ∈ 𝒯, centroid T ∈ hull T := fun T hT => centroid_mem_hull (hd.triple T hT).2.1
  have hexIn : Ex (Q₁.up 𝒯 ∩ Q₂.up 𝒯) ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) (-(4 * X)) (4 * X)) := by
    refine Ex_le_exIn (fun T hT => ?_) fun T hT hTU => hU.1 T hT ⟨_, hcen T hT, slab_mono (by linarith) (by linarith) (by linarith) hTU⟩
    obtain ⟨hT1, hT2⟩ := Finset.mem_inter.1 hT
    obtain ⟨h5, -, h6, -⟩ := F.m1.1 hT1
    have h7 : -(4 * X) + 17 ≤ lvl z₀ φ (centroid T) ∧ lvl z₀ φ (centroid T) ≤ 4 * X - 17 :=
      F.lvl_mem (H := 4 * X) (by linarith) (by linarith) hT1 hT2 (hcen T h5)
    have h8 := h7.1
    have h9 := h7.2
    exact ⟨h5, mem_slab.2 ⟨h6, by linarith, by linarith⟩⟩
  have q1 : -(C * (4 * σ * ℓ + 2 * E)) ≤ _ := (abs_le.1 hs1).1
  have q2 : -(C * (4 * σ * ℓ + 2 * E)) ≤ _ := (abs_le.1 hs2).1
  have q3 := (abs_le.1 hp2).1
  have q4 := (abs_le.1 hsum).1
  have q6 : C * (15552 * (2 * (4 * X) / 8 + 1)) ≤ C * (90000 * (X + 1)) := mul_le_mul_of_nonneg_left (by linarith) hC
  refine price_numbers (E := E) hC (mul_nonneg hσ (by linarith)) (div_nonneg hm (by linarith)) (by linarith) (by positivity)
    (err_le (mul_nonneg hσ (by linarith)) hm (by linarith) (by linarith)) ?_
  have e1 : C * (1 / tiltDist θ θ') = C / tiltDist θ θ' := by ring
  have e2 : 4 * σ * ℓ = 4 * (σ * ℓ) := by ring
  rw [e2] at q1 q2
  rw [e1]
  clear_value E
  clear hs1 hs2 hp2 hsum hcut hwave
  linarith
end
end Zigzag
end E99Hoop
end

section -- E99Hoop.Zigzag.Setup
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Zigzag
noncomputable section
def useP (g : R2d → ℝ) (W : Set R2d) : Set R2d := {p | p ∈ unitLattice 0 0 ∧ p 1 ≤ 0 ∧ 1 / 2 ≤ g p ∧ ∀ w ∈ W, 1 ≤ dist p w}
def useQ (τ : ℝ) (g : R2d → ℝ) (W : Set R2d) : Set R2d := {q | q ∈ unitLattice τ 0 ∧ g q ≤ -(1 / 2) ∧ ∀ w ∈ W, 1 ≤ dist q w}
def sawX (τ : ℝ) (g : R2d → ℝ) (W : Set R2d) : Set R2d := W ∪ (useP g W ∪ useQ τ g W)
structure SawData (g : R2d → ℝ) (W : Set R2d) (D : ℝ) : Prop where
  lip : ∀ p q, |g p - g q| ≤ dist p q
  top : ∀ p : R2d, -2 ≤ p 1 → 1 / 2 ≤ g p
  bot : ∀ p : R2d, p 1 ≤ -D → g p ≤ -(1 / 2)
  sep : Sep W
  deep : ∀ p ∈ W, p 1 ≤ -3
  high : ∀ p ∈ W, -(D - 2) ≤ p 1
  D_ge : 3 ≤ D
def unc (τ : ℝ) (P₀ P₁ : Set R2d) (g : R2d → ℝ) (W : Set R2d) : Set R2d :=
  {z | z 1 < 0 ∧ (∀ p ∈ useP g W, z - p ∉ P₀) ∧ ∀ q ∈ useQ τ g W, z - q ∉ P₁}
def WallCount : Prop :=
  ∀ (τ : ℝ) (P₀ P₁ : Set R2d) (g : R2d → ℝ) (W : Set R2d) (D c C : ℝ), Exchange.Tile 0 P₀ → (∀ z ∈ P₀, |z 1| ≤ √3 / 2) → Exchange.Tile τ P₁ → SawData g W D →
    (∀ N : ℝ, 1 ≤ N → volume.real (unc τ P₀ P₁ g W ∩ {z | 0 ≤ z 0 ∧ z 0 ≤ N}) - √3 / 2 * ({p ∈ W | 0 ≤ p 0 ∧ p 0 < N}.ncard : ℝ) ≤ c * N + C) →
    eRim τ ≤ c
def badSet (τ : ℝ) (P₀ P₁ : Set R2d) (φ ℓ k : ℝ) (V : Finset R2d) (v : R2d) : Set R2d :=
  {z | z ∈ slab v φ (ℓ / 2) (-(4 * k)) (4 * k) ∧
    (∀ p ∈ unitLattice 0 0, k ≤ lvl v φ p → (∀ w ∈ V, 1 ≤ dist p (w + v)) → z - p ∉ P₀) ∧
    ∀ q ∈ unitLattice τ 0, lvl v φ q ≤ -k → (∀ w ∈ V, 1 ≤ dist q (w + v)) → z - q ∉ P₁}
structure Piece (τ : ℝ) (P₀ P₁ : Set R2d) (φ ℓ k R A : ℝ) (V : Finset R2d) (G : R2d → Prop) : Prop where
  sep : Sep (V : Set R2d)
  mem : ∀ p ∈ V, |pos 0 φ p| ≤ ℓ / 2 ∧ |lvl 0 φ p| ≤ 4 * k
  near : ∀ c : R2d, ∃ v, dist v c ≤ R ∧ G v
  bad : ∀ v, G v → volume.real (badSet τ P₀ P₁ φ ℓ k V v) ≤ √3 / 2 * (V.card : ℝ) + A
def SawGeom : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℝ) (P₀ P₁ : Set R2d) (φ φ' ℓ ℓ' k k' R A A' lam lam' : ℝ) (V V' : Finset R2d) (G G' : R2d → Prop),
    Exchange.Tile 0 P₀ → (∀ z ∈ P₀, |z 1| ≤ √3 / 2) → Exchange.Tile τ P₁ → 1 ≤ ℓ → 1 ≤ ℓ' → 0 ≤ R → R + 10 ≤ k → R + 10 ≤ k' → 0 ≤ A → 0 ≤ A' →
    Piece τ P₀ P₁ φ ℓ k R A V G → Piece τ P₀ P₁ φ' ℓ' k' R A' V' G' →
    0 ≤ lam → 0 ≤ lam' → lam • e (φ + π / 2) + lam' • e (φ' + π / 2) = e (π / 2) →
      eRim τ ≤ lam * ((A + C * k) / ℓ) + lam' * ((A' + C * k') / ℓ')
def Far (θ : ℝ) (d : R2d) : Prop := ‖d‖ = 1 ∧ ∀ k : ℕ, 1 / 8 ≤ |cross d (e (θ + k * (π / 3)))|
def cellD (θ : ℝ) (d : R2d) : Set R2d := Cut.D ⟨θ, 0, 0, 0, 0, 0, 0⟩ d 0
def CopyCount : Prop :=
  ∃ η₁ > 0, ∃ L C : ℝ, 0 ≤ C ∧ ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (φ ℓ h η τ : ℝ), 0 < h → h ≤ η → η ≤ η₁ → 1 ≤ ℓ → L ≤ h * ℓ →
    IsWindow Y 𝒯 φ ℓ h η τ → ∃ (V : Finset R2d) (x y : R2d), V ⊆ Y ∧ (∀ p ∈ V, |pos 0 φ p| ≤ ℓ / 2 ∧ |lvl 0 φ p| ≤ 4 * (h * ℓ) - 2) ∧
      ∀ d : R2d, Far 0 d → Far τ d → GenDir Y d → ∀ v : R2d, (∃ p ∈ latVec 0, ‖v - x - p‖ ≤ η) → (∃ q ∈ latVec τ, ‖v - y - q‖ ≤ η) →
        volume.real (badSet τ (cellD 0 d) (cellD τ d) φ ℓ (h * ℓ) V v) ≤ √3 / 2 * (V.card : ℝ) + (windowEx 𝒯 φ ℓ h + C * (√η * ℓ + 1))
end
end Zigzag
end E99Hoop
end

section -- E99Hoop.ShortRun.LongScale
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace ShortRun
namespace Lg
open Rim Price
noncomputable section
variable {A : Finset R2d}
theorem final_arith {b g ϑA N nG B w Q T sh cG cW E C : ℝ} (hb : 0 < b) (hg0 : 0 ≤ g) (hg : g ≤ 17321 / 10000 * b) (hu : 0 < ϑA * N) (hw : 0 ≤ w) (hB0 : 0 ≤ B)
    (hQ0 : 0 ≤ Q) (hN : N ≤ nG + B + w + Q) (hB : b * B ≤ ϑA * N / 160) (hQ : b * Q ≤ ϑA * N / 160) (hT : b * T ≤ ϑA * N / 160) (h1 : g * nG - sh ≤ cG)
    (h2 : 98 / 100 * b * w ≤ cW) (h3 : ϑA * N < E) (h4 : 98 / 100 * b * w - 296 / 100 * (b * T) ≤ E) (h5 : cG + cW + E ≤ C) : g * N - sh < C := by
  have k1 := mul_le_mul_of_nonneg_left hN hg0
  have k2 := mul_le_mul_of_nonneg_right hg (add_nonneg hB0 hQ0)
  have k3 := mul_le_mul_of_nonneg_right hg hw
  have k4 : 0 ≤ b * w := mul_nonneg hb.le hw
  rcases le_total (b * w) (ϑA * N / 4) with h | h
  · linarith
  · linarith
theorem count_leaves (K q : ℕ) (W G B : Finset ℕ) (h : ∀ j < K * 2 ^ q, j / 2 ^ q ∈ W ∨ j ∈ G ∨ j ∈ B) : K * 2 ^ q ≤ G.card + B.card + 2 ^ q * W.card := by
  classical
  have hpos : 0 < 2 ^ q := by positivity
  set R := (Finset.range (K * 2 ^ q)).filter fun j => j / 2 ^ q ∈ W with hR
  have h1 : R.card ≤ 2 ^ q * W.card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := fun j => j / 2 ^ q) (fun j hj => (Finset.mem_filter.1 hj).2) _ fun k _ => ?_
    have h2 : R.filter (fun j => j / 2 ^ q = k) ⊆ Finset.Ico (k * 2 ^ q) (k * 2 ^ q + 2 ^ q) := by
      intro j hj
      have h3 := (Finset.mem_filter.1 hj).2
      rw [Finset.mem_Ico]
      have h4 := Nat.div_add_mod j (2 ^ q)
      have h5 := Nat.mod_lt j hpos
      have h6 := Nat.zero_le (j % 2 ^ q)
      rw [h3, mul_comm] at h4
      constructor <;> linarith
    refine (Finset.card_le_card h2).trans ?_
    rw [Nat.card_Ico]
    omega
  have h2 : Finset.range (K * 2 ^ q) ⊆ (G ∪ B) ∪ R := by
    intro j hj
    rw [Finset.mem_union, Finset.mem_union]
    rcases h j (Finset.mem_range.1 hj) with h3 | h3
    · exact Or.inr (Finset.mem_filter.2 ⟨hj, h3⟩)
    · exact Or.inl h3
  have h3 := (Finset.card_le_card h2).trans ((Finset.card_union_le _ _).trans (add_le_add (Finset.card_union_le G B) h1))
  rwa [Finset.card_range] at h3
def NodeClean (H : RimData A) (ι ϑ₂ : ℝ) (a : ℤ) (n l k : ℕ) : Prop :=
  exIn H.tri (H.band (node a n l k) (2 ^ l * n) (ι * (2 ^ l * n : ℕ) / 64) (6 * (ι * (2 ^ l * n : ℕ)))) ≤ ϑ₂ * (2 ^ l * n : ℕ)
theorem good_leaf {H : RimData A} {ι σ ϑ ϑ₂ η θr θ N₀ M : ℝ} (hι : 0 < ι) (hσ : 0 < σ) (hη : 0 < η) (hU : Unique ι σ η N₀) (hϑ₂ : ϑ₂ ≤ ϑ) {a : ℤ} {n q N : ℕ} (hn : 1 ≤ n)
    (hN₀ : N₀ ≤ n) (hD : (2 ^ q * n : ℝ) ≤ H.D / 1000) (hN : 2 * n ≤ N) (hM : M ≤ η * 2 ^ q) {Λ : ℕ → ℕ → ℝ} {p : ℕ → ℕ → R2d} {j : ℕ}
    (hΛ : ∀ l ≤ q, WideFit H ι σ (node a n l (j / 2 ^ l)) (2 ^ l * n) (Λ l (j / 2 ^ l)) (p l (j / 2 ^ l))) (hcl : NodeClean H ι ϑ₂ a n 0 j)
    (hθ : tiltDist θ θr ≤ 4 * η / N) (hj : ((2 ^ q * n : ℕ) : ℝ) * tiltDist (Λ q (j / 2 ^ q)) θ < M) : Right H ι σ ϑ η θr (node a n 0 j) n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hιn : 0 < ι * n := by positivity
  have hNR : 2 * (n : ℝ) ≤ N := by exact_mod_cast hN
  have e0 : 2 ^ 0 * n = n := by rw [pow_zero, one_mul]
  have ej : j / 2 ^ 0 = j := by rw [pow_zero, Nat.div_one]
  refine ⟨?_, Λ 0 j, p 0 j, ?_, ?_⟩
  · unfold NodeClean at hcl
    rw [e0] at hcl
    refine (exIn_mono H (band_sub H le_rfl le_rfl ?_ ?_)).trans (hcl.trans (mul_le_mul_of_nonneg_right hϑ₂ hn0.le))
    · linarith
    · linarith
  · have h1 := hΛ 0 (Nat.zero_le _)
    rw [e0, ej] at h1
    exact h1.strip hι hσ
  · have h1 := chain hι hσ hη hU hn hN₀ hD hΛ
    rw [ej] at h1
    have h2 : tiltDist (Λ q (j / 2 ^ q)) θ ≤ η / n := by
      rw [le_div_iff₀ hn0]
      push_cast at hj
      have h3 : (2 : ℝ) ^ q * (tiltDist (Λ q (j / 2 ^ q)) θ * n) ≤ 2 ^ q * η := by linarith
      exact le_of_mul_le_mul_left h3 (by positivity)
    have h3 := tiltDist_triangle (Λ 0 j) (Λ q (j / 2 ^ q)) θr
    have h4 := tiltDist_triangle (Λ q (j / 2 ^ q)) θ θr
    rw [tiltDist_comm (Λ 0 j) (Λ q (j / 2 ^ q))] at h3
    have h5 : 4 * η / N ≤ 2 * (η / n) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) hn0]
      nlinarith
    have h6 : 4 * η / (n : ℝ) = 4 * (η / n) := by ring
    rw [h6]
    linarith
set_option maxHeartbeats 1600000 in
theorem one_scale {b ι σ η ϑ ϑ₂ N₀ ϑA σ₀ NL ΛR ρR DR : ℝ} (hb : 0 < b) (hι : 0 < ι) (hι1 : ι ≤ 1 / 200) (hσ : 0 < σ) (hσ1 : σ ≤ σ₀) (hσ2 : σ ≤ 1 / 200) (hη : 0 < η)
    (hϑ : ϑ ≤ ι * b / 8) (hϑ₂0 : 0 < ϑ₂) (hϑ₂ϑ : ϑ₂ ≤ ϑ) (hϑ₂ : ϑ₂ ≤ ι * b / 40) (hSt : StripAt b σ₀) (hFW : FlatWindow) (hU : Unique ι σ η N₀)
    (hLat : ∀ (A : Finset R2d) (H : RimData A) (a : ℤ) (N : ℕ), NL ≤ N → (N : ℝ) ≤ H.D / 1000 → exIn H.tri (H.band a N (ι * N / 64) (6 * (ι * N))) ≤ ϑ₂ * N →
      ∃ (θ : ℝ) (p : R2d), WideFit H ι σ a N θ p)
    (hρR : 0 < ρR) (hRim : ∀ (A : Finset R2d) (H : RimData A) (a : ℤ) (N : ℕ), DR ≤ H.D → ΛR * √H.D ≤ N → (N : ℝ) ≤ ρR * H.D →
      exIn H.tri (H.band a N (ι * N / 64) (6 * (ι * N))) ≤ ϑ₂ * N → 98 / 100 * b * N ≤ exIn H.tri (H.band a N 0 (ι * N / 2)))
    (hϑA : 0 < ϑA) (K : ℕ) (hK : 8 ≤ K) (hKϑ : 160 * b / ϑA ≤ K) :
    ∃ q : ℕ, ∃ X Λ : ℝ, ∃ ρ > 0, ∀ (A : Finset R2d) (H : RimData A) (g θr : ℝ) (V : Finset ℤ) (a : ℤ) (N : ℕ), DR ≤ H.D → X ≤ N → Λ * √H.D ≤ N → (N : ℝ) ≤ ρ * H.D →
      0 ≤ g → g ≤ √3 * b → Right H ι σ ϑ η θr a N → Shorter H ι σ ϑ η θr g N₀ V a N → ϑA * N < exIn H.tri (H.band a N (ι * N / 6) (3 * ι * N)) →
      ∑ l ∈ Finset.range (q + 1), exIn H.tri (lev H a N (ι * (N / (K * 2 ^ q) : ℕ)) l) ≤ ϑ₂ * (ϑA / (160 * b)) * N → NotBad H ι g V a N := by
  classical
  have hK0 : (8 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by linarith
  obtain ⟨M, XS, hS⟩ := strip_use hb hSt hι hι1 hσ hσ1 hσ2 hϑ hϑ₂ K hK
  obtain ⟨ρF, hρF, NF, hF⟩ := hFW (ι / (25 * K)) (by positivity) (by
    rw [div_le_iff₀ (by positivity)]
    linarith)
  obtain ⟨q₀, hq₀⟩ := pow_unbounded_of_one_lt (M / η) (one_lt_two (α := ℝ))
  set q := q₀ + 3 with hq
  have h2q : (8 : ℝ) ≤ 2 ^ q := by
    have : (1 : ℝ) ≤ 2 ^ q₀ := one_le_pow₀ (by norm_num)
    rw [hq, pow_add]
    linarith
  have hMq : M ≤ η * 2 ^ q := by
    have h1 := (div_lt_iff₀ hη).1 hq₀
    have h2 : (2 : ℝ) ^ q₀ ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 := mul_le_mul_of_nonneg_left h2 hη.le
    linarith
  set Q : ℝ := K * 2 ^ q with hQ
  have hQ0 : 0 < Q := by positivity
  set X : ℝ := Q * (|N₀| + |NL| + |XS| + 102) + 160 * b * Q / ϑA + |NF| with hX
  refine ⟨q, X, 2 * K * |ΛR|, min (min (1 / 1000) ρR) ρF, lt_min (lt_min (by norm_num) hρR) hρF, fun A H g θr V a N hDR hN hΛN hρN hg0 hg hR hsh hex hlev => ?_⟩
  have hD := H.D_ge
  have hD0 : 0 < H.D := by linarith
  have hN1 : (N : ℝ) ≤ H.D / 1000 := by
    have := mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left (1 / 1000 : ℝ) ρR) : min (min (1 / 1000) ρR) ρF ≤ 1 / 1000) hD0.le
    linarith
  have hN2 : (N : ℝ) ≤ ρR * H.D := hρN.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hD0.le)
  have hN3 : (N : ℝ) ≤ ρF * H.D := hρN.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hD0.le)
  set n := N / (K * 2 ^ q) with hn
  have hKq : 0 < K * 2 ^ q := by positivity
  have hnN : K * 2 ^ q * n ≤ N := Nat.mul_div_le N _
  have hNn : N < K * 2 ^ q * n + K * 2 ^ q := by
    have h1 := Nat.div_add_mod N (K * 2 ^ q)
    have h2 := Nat.mod_lt N hKq
    rw [← hn] at h1
    omega
  have hnN' : Q * n ≤ N := by
    have : ((K * 2 ^ q * n : ℕ) : ℝ) ≤ N := Nat.cast_le.2 hnN
    push_cast at this
    exact this
  have hNn' : (N : ℝ) < Q * n + Q := by
    have : (N : ℝ) < ((K * 2 ^ q * n + K * 2 ^ q : ℕ) : ℝ) := Nat.cast_lt.2 hNn
    push_cast at this
    exact this
  have hx1 : 0 ≤ 160 * b * Q / ϑA := by positivity
  have hx2 : 0 ≤ Q * (|N₀| + |NL| + |XS|) := by positivity
  have hnX : |N₀| + |NL| + |XS| + 101 < n := by
    have h1 : Q * (|N₀| + |NL| + |XS| + 102) < Q * (n + 1) := by
      have := abs_nonneg NF
      linarith
    have := lt_of_mul_lt_mul_left h1 hQ0.le
    linarith
  have a1 := abs_nonneg N₀
  have a2 := abs_nonneg NL
  have a3 := abs_nonneg XS
  have hnN₀ : N₀ ≤ n := by linarith [le_abs_self N₀]
  have hnNL : NL ≤ n := by linarith [le_abs_self NL]
  have hnXS : XS ≤ n := by linarith [le_abs_self XS]
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : 1 ≤ n := Nat.cast_pos.1 hn0
  have hN0 : (0 : ℝ) < N := by
    have : 0 < Q * n := by positivity
    linarith
  set S := 2 ^ q * n with hSdef
  have hSc : (S : ℝ) = 2 ^ q * n := by rw [hSdef]; push_cast; ring
  have hKS : K * S ≤ N := by rw [hSdef, ← mul_assoc]; exact hnN
  have hQS : Q * n = K * S := by rw [hSc, hQ]; ring
  have hnS : (n : ℝ) ≤ S := by rw [hSc]; nlinarith
  have hS0 : (0 : ℝ) < S := hn0.trans_le hnS
  have hS1 : 1 ≤ S := Nat.cast_pos.1 hS0
  have hNKS : (N : ℝ) ≤ 103 / 100 * (K * S) := by
    rw [← hQS]
    have h1 : Q * 101 ≤ Q * n := mul_le_mul_of_nonneg_left (by linarith) hQ0.le
    linarith
  have hKS' : (K : ℝ) * S ≤ N := hQS ▸ hnN'
  have hSN : (S : ℝ) ≤ N := by nlinarith
  have hbQ : b * Q ≤ ϑA * N / 160 := by
    have h1 : 160 * b * Q / ϑA ≤ N := by
      have : 0 ≤ Q * (|N₀| + |NL| + |XS| + 102) := by positivity
      linarith [abs_nonneg NF]
    rw [div_le_iff₀ hϑA] at h1
    linarith
  have hbS : b * S ≤ ϑA * N / 160 := by
    rw [div_le_iff₀ hϑA] at hKϑ
    have h1 := mul_le_mul_of_nonneg_right hKϑ hS0.le
    have h2 := mul_le_mul_of_nonneg_left hKS' hϑA.le
    linarith
  have hlev_le : ∀ l ≤ q, ((2 ^ l * n : ℕ) : ℝ) ≤ S := by
    intro l hl
    exact Nat.cast_le.2 (Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by norm_num) hl))
  have hlev_ge : ∀ l : ℕ, (n : ℝ) ≤ ((2 ^ l * n : ℕ) : ℝ) := by
    intro l
    exact Nat.cast_le.2 (Nat.le_mul_of_pos_left n (by positivity))
  have hex_lat : ∀ l k : ℕ, ∃ (θ : ℝ) (p : R2d), l ≤ q → NodeClean H ι ϑ₂ a n l k → WideFit H ι σ (node a n l k) (2 ^ l * n) θ p := by
    intro l k
    by_cases h : l ≤ q ∧ NodeClean H ι ϑ₂ a n l k
    · obtain ⟨θ, p, h1⟩ := hLat A H (node a n l k) (2 ^ l * n) (hnNL.trans (hlev_ge l)) (((hlev_le l h.1).trans hSN).trans hN1) h.2
      exact ⟨θ, p, fun _ _ => h1⟩
    · exact ⟨0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Λ p hΛ using hex_lat
  obtain ⟨θ, pθ, hθ, hθr⟩ := hR.lat
  obtain ⟨B, hBmem, hBcard⟩ : ∃ B : Finset ℕ, (∀ j < K * 2 ^ q, (∃ l ≤ q, ¬ NodeClean H ι ϑ₂ a n l (j / 2 ^ l)) → j ∈ B) ∧
      ϑ₂ * (n * B.card) ≤ ∑ l ∈ Finset.range (q + 1), exIn H.tri (lev H a N (ι * n) l) := by
    refine ⟨_, fun j hj h => Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, h⟩, bad_le H a N K q n hnN (by linarith) (NodeClean H ι ϑ₂ a n) (fun l k _ _ h => ?_) hϑ₂0⟩
    have h1 := (not_le.1 h).le
    have e1 : ι * ((2 ^ l * n : ℕ) : ℝ) = ι * n * 2 ^ l := by push_cast; ring
    rw [e1] at h1
    push_cast at h1
    exact h1
  have hBN : b * (n * B.card) ≤ ϑA * N / 160 := by
    have h1 := hBcard.trans hlev
    rw [mul_assoc] at h1
    have h2 := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left h1 hϑ₂0) hb.le
    refine h2.trans (le_of_eq ?_)
    field_simp
  set W := (Finset.range K).filter fun k => NodeClean H ι ϑ₂ a n q k ∧ M ≤ S * tiltDist (Λ q k) θ with hW
  set G := (Finset.range (K * 2 ^ q)).filter fun j => (∀ l ≤ q, NodeClean H ι ϑ₂ a n l (j / 2 ^ l)) ∧ j / 2 ^ q ∉ W with hG
  have hWK : ∀ k ∈ W, k < K := fun k hk => Finset.mem_range.1 (Finset.mem_filter.1 hk).1
  have hcount := count_leaves K q W G B fun j hj => by
    by_cases h1 : j / 2 ^ q ∈ W
    · exact Or.inl h1
    · by_cases h2 : ∀ l ≤ q, NodeClean H ι ϑ₂ a n l (j / 2 ^ l)
      · exact Or.inr (Or.inl (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, h2, h1⟩))
      · push Not at h2
        exact Or.inr (Or.inr (hBmem j hj h2))
  have hcount' : Q ≤ G.card + B.card + 2 ^ q * W.card := by
    have : ((K * 2 ^ q : ℕ) : ℝ) ≤ ((G.card + B.card + 2 ^ q * W.card : ℕ) : ℝ) := Nat.cast_le.2 hcount
    push_cast at this
    exact this
  have h2n : 2 * n ≤ N := by
    have h1 : 2 ≤ K * 2 ^ q := by
      have : 1 ≤ 2 ^ q := Nat.one_le_two_pow
      nlinarith
    exact (Nat.mul_le_mul_right n h1).trans hnN
  have hleafend : ∀ j ∈ G, j * n + n ≤ N := fun j hj => by
    have h1 := Nat.mul_le_mul_right n (Finset.mem_range.1 (Finset.mem_filter.1 hj).1)
    rw [Nat.succ_mul] at h1
    omega
  have hnode0 : ∀ j, node a n 0 j = a + ((j * n : ℕ) : ℤ) := fun j => by rw [node, pow_zero, one_mul]
  have hgood : ∀ j ∈ G, g * n - share V (node a n 0 j) n ≤ H.cost ι (node a n 0 j) n := by
    intro j hj
    obtain ⟨hj1, hj2, hj3⟩ := Finset.mem_filter.1 hj
    have hjK : j / 2 ^ q < K := (Nat.div_lt_iff_lt_mul (by positivity)).2 (Finset.mem_range.1 hj1)
    have hj4 : ((2 ^ q * n : ℕ) : ℝ) * tiltDist (Λ q (j / 2 ^ q)) θ < M := by
      by_contra hcon
      exact hj3 (Finset.mem_filter.2 ⟨Finset.mem_range.2 hjK, hj2 q le_rfl, not_lt.1 hcon⟩)
    have hc0 := hj2 0 (Nat.zero_le _)
    rw [pow_zero, Nat.div_one] at hc0
    have hr := good_leaf hι hσ hη hU hϑ₂ϑ hn1 hnN₀ (by rw [← hSc]; exact hSN.trans hN1) h2n hMq (fun l hl => hΛ l _ hl (hj2 l hl)) hc0 hθr hj4
    have h1 := hleafend j hj
    exact (hsh (node a n 0 j) n (by rw [hnode0]; omega) (by rw [hnode0]; omega) (by omega) hnN₀ hr).le
  have hshare : ∑ j ∈ G, share V (node a n 0 j) n ≤ share V a N := by
    refine sum_share_le V G (fun j => node a n 0 j) (fun _ => n) a N (fun j hj => ?_) fun i hi j hj hij => ?_
    · have h1 := hleafend j hj
      simp only [hnode0]
      constructor <;> omega
    · simp only [hnode0]
      rcases lt_or_gt_of_ne hij with h | h
      · left
        have h1 := Nat.mul_le_mul_right n h
        rw [Nat.succ_mul] at h1
        omega
      · right
        have h1 := Nat.mul_le_mul_right n h
        rw [Nat.succ_mul] at h1
        omega
  have hsumG : g * (n * G.card) - share V a N ≤ ∑ j ∈ G, H.cost ι (node a n 0 j) n := by
    have h1 := Finset.sum_le_sum hgood
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  have hrimΛ : ΛR * √H.D ≤ S := by
    have h1 : ΛR * √H.D ≤ |ΛR| * √H.D := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)
    have h2 : K * (2 * (|ΛR| * √H.D)) ≤ K * (103 / 100 * S) := by linarith
    have h3 := le_of_mul_le_mul_left h2 hKpos
    linarith
  have hsumW : 98 / 100 * b * (S * W.card) ≤ ∑ k ∈ W, exIn H.tri (H.band (node a n q k) S 0 (ι * S / 2)) := by
    have h1 : ∑ _k ∈ W, 98 / 100 * b * (S : ℝ) ≤ ∑ k ∈ W, exIn H.tri (H.band (node a n q k) S 0 (ι * S / 2)) :=
      Finset.sum_le_sum fun k hk => hRim A H (node a n q k) S hDR hrimΛ (hSN.trans hN2) (Finset.mem_filter.1 hk).2.1
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  have hdeep := hS A H a N S θ pθ W (Λ q) (p q) (hnXS.trans hnS) hS1 hKS hNKS
    (hF A H a N (by
      have : 0 ≤ Q * (|N₀| + |NL| + |XS| + 102) := by positivity
      linarith [le_abs_self NF]) hN3) hθ hR.clean fun k hk => by
        obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hk
        exact ⟨Finset.mem_range.1 h1, hΛ q k le_rfl h2, h2, h3⟩
  have hιS : 0 < ι * S := by positivity
  have hιSN : 8 * (ι * S) ≤ ι * N := by
    have h1 : 8 * (S : ℝ) ≤ N := (mul_le_mul_of_nonneg_right hK0 hS0.le).trans hKS'
    have := mul_le_mul_of_nonneg_left h1 hι.le
    linarith
  have hE : ϑA * N < exIn H.tri (H.band a N (6 / 10 * (ι * S)) (3 * ι * N)) :=
    hex.trans_le (exIn_mono H (band_sub H le_rfl le_rfl (by linarith) le_rfl))
  have hsplit := cost_split H (X := ι * S / 2) (Y := 6 / 10 * (ι * S)) (a := a) (N := N) (K := K) (q := q) (n := n) hι (by linarith) hnN W G hWK
    (fun j hj => ⟨Finset.mem_range.1 (Finset.mem_filter.1 hj).1, (Finset.mem_filter.1 hj).2.2⟩)
    (by
      have h1 : 8 * (n : ℝ) ≤ S := by rw [hSc]; exact mul_le_mul_of_nonneg_right h2q hn0.le
      have := mul_le_mul_of_nonneg_left h1 hι.le
      linarith) le_rfl (by linarith) (by linarith)
  have h3b : g ≤ 17321 / 10000 * b := by
    have h1 : √3 ≤ 17321 / 10000 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    exact hg.trans (mul_le_mul_of_nonneg_right h1 hb.le)
  refine final_arith (nG := n * G.card) (B := n * B.card) (w := S * W.card) (Q := Q) (T := S) hb hg0 h3b (by positivity) (by positivity) (by positivity) hQ0.le ?_ hBN hbQ hbS
    hsumG hsumW hE ?_ hsplit
  · have h1 := mul_le_mul_of_nonneg_left hcount' hn0.le
    have h2 : (n : ℝ) * (G.card + B.card + 2 ^ q * W.card) = n * G.card + n * B.card + S * W.card := by rw [hSc]; ring
    linarith
  · refine le_trans (le_of_eq ?_) hdeep
    ring
end
end Lg
end ShortRun
end E99Hoop
end

section -- E99Hoop.Block.Geo
namespace E99Hoop.Block
theorem geometry : HullLocal ∧ Column ∧ SideDir ∧ FlatRim := ⟨hullLocal, column, sideDir, flatRim⟩
end E99Hoop.Block
end

section -- E99Hoop.Box.BoxLimit
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Box
noncomputable section
namespace Cl
def inBox (α β : ℝ) : Set R2d := {w | 0 ≤ w 0 ∧ w 0 < 1 ∧ α ≤ w 1 ∧ w 1 < β}
theorem mem_boxPart {a z : R2d} {ℓ y₁ y₂ : ℝ} (hℓ : 0 < ℓ) : z ∈ boxPart a 0 ℓ y₁ y₂ ↔ ℓ⁻¹ • (z - a) ∈ inBox (y₁ / ℓ) (y₂ / ℓ) := by
  have h0 : (inner ℝ (z - a) (e 0) : ℝ) = (z - a) 0 := by simp [inner_eq]
  have h1 : (inner ℝ (z - a) (e (0 + π / 2)) : ℝ) = (z - a) 1 := by simp [inner_eq]
  have h2 : ∀ i, (ℓ⁻¹ • (z - a)) i = (z - a) i / ℓ := fun i => by
    rw [PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div]
  simp only [boxPart, inBox, Set.mem_ofPred_eq, h0, h1, h2]
  rw [le_div_iff₀ hℓ, zero_mul, div_lt_one hℓ, div_le_div_iff_of_pos_right hℓ, div_lt_div_iff_of_pos_right hℓ]
theorem continuous_coord (i : Fin 2) : Continuous fun w : R2d => w i := by fun_prop
theorem compact_gap {S : Set R2d} (hS : IsCompact S) {g : R2d → ℝ} (hg : Continuous g) {c : ℝ} (h : ∀ w ∈ S, c < g w) {β : ℕ → ℝ}
    (hβ : Tendsto β atTop (𝓝 c)) : ∀ᶠ n in atTop, ∀ w ∈ S, β n < g w := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact Eventually.of_forall fun _ _ h => h.elim
  obtain ⟨w₀, h₀, hmin⟩ := hS.exists_isMinOn hne hg.continuousOn
  filter_upwards [hβ.eventually_lt_const (h w₀ h₀)] with n hn w hw
  exact hn.trans_le (hmin hw)
theorem compact_band {S : Set R2d} (hS : IsCompact S) {y₁ y₂ : ℝ} (h : S ⊆ band y₁ y₂) {α β : ℕ → ℝ} (hα : Tendsto α atTop (𝓝 y₁))
    (hβ : Tendsto β atTop (𝓝 y₂)) : ∀ᶠ n in atTop, S ⊆ inBox (α n) (β n) := by
  filter_upwards [compact_gap hS (continuous_coord 1) (fun w hw => (h hw).2.2.1) hα,
    compact_gap hS (continuous_coord 1).neg (fun w hw => neg_lt_neg (h hw).2.2.2) hβ.neg] with n h1 h2 w hw
  exact ⟨(h hw).1.le, (h hw).2.1, (h1 w hw).le, neg_lt_neg_iff.1 (h2 w hw)⟩
theorem isOpen_band (y₁ y₂ : ℝ) : IsOpen (band y₁ y₂) :=
  (isOpen_lt (continuous_const (y := (0 : ℝ))) (continuous_coord 0)).inter
    ((isOpen_lt (continuous_coord 0) (continuous_const (y := (1 : ℝ)))).inter
      ((isOpen_lt (continuous_const (y := y₁)) (continuous_coord 1)).inter
        (isOpen_lt (continuous_coord 1) (continuous_const (y := y₂)))))
structure Boxes (κ b M η η₂ : ℝ) (Y : ℕ → Finset R2d) (tri : ℕ → Finset (Finset R2d)) (a : ℕ → R2d) (ℓ H x : ℕ → ℝ) : Prop where
  sep : ∀ n, Sep (Y n : Set R2d)
  del : ∀ n, IsDelaunay (Y n) (tri n)
  one : ∀ n, 1 ≤ ℓ n
  top : Tendsto ℓ atTop atTop
  xs : ∀ n, |x n| ≤ 1 / 100
  good : ∀ n, GoodBox κ (κ * b / 16) η₂ η (x n) (Y n) (tri n) (a n) 0 (ℓ n) (H n)
  ex : ∀ n, exIn (tri n) (boxPart (a n) 0 (ℓ n) 0 (H n)) ≤ M * ℓ n
structure Pre (κ b M η η₂ Hb : ℝ) (Y : ℕ → Finset R2d) (tri : ℕ → Finset (Finset R2d)) (a : ℕ → R2d) (ℓ H x : ℕ → ℝ) (μ : Measure R2d) : Prop where
  boxes : Boxes κ b M η η₂ Y tri a ℓ H x
  height : Tendsto (fun n => H n / ℓ n) atTop (𝓝 Hb)
  weakBox : ∀ f : R2d → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun n => (ℓ n)⁻¹ * exWith (tri n) (boxPart (a n) 0 (ℓ n) 0 (H n)) fun T => f ((ℓ n)⁻¹ • (centroid T - a n))) atTop (𝓝 (∫ z, f z ∂μ))
section
variable {κ b M η η₂ Hb : ℝ} {Y : ℕ → Finset R2d} {tri : ℕ → Finset (Finset R2d)} {a : ℕ → R2d} {ℓ H x : ℕ → ℝ} {μ : Measure R2d}
theorem Boxes.comp (h : Boxes κ b M η η₂ Y tri a ℓ H x) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Boxes κ b M η η₂ (Y ∘ φ) (tri ∘ φ) (a ∘ φ) (ℓ ∘ φ) (H ∘ φ) (x ∘ φ) :=
  ⟨fun n => h.sep (φ n), fun n => h.del (φ n), fun n => h.one (φ n), h.top.comp hφ.tendsto_atTop, fun n => h.xs (φ n), fun n => h.good (φ n), fun n => h.ex (φ n)⟩
theorem Pre.comp (h : Pre κ b M η η₂ Hb Y tri a ℓ H x μ) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Pre κ b M η η₂ Hb (Y ∘ φ) (tri ∘ φ) (a ∘ φ) (ℓ ∘ φ) (H ∘ φ) (x ∘ φ) μ :=
  ⟨h.boxes.comp hφ, h.height.comp hφ.tendsto_atTop, fun f h1 h2 => (h.weakBox f h1 h2).comp hφ.tendsto_atTop⟩
theorem Boxes.pos (h : Boxes κ b M η η₂ Y tri a ℓ H x) (n : ℕ) : 0 < ℓ n := one_pos.trans_le (h.one n)
theorem Boxes.adm (h : Boxes κ b M η η₂ Y tri a ℓ H x) {n : ℕ} {T : Finset R2d} (hT : T ∈ tri n) (hc : centroid T ∈ boxPart (a n) 0 (ℓ n) 0 (H n)) :
    AdmissibleF T :=
  (h.good n).clean.1 T hT ⟨_, Price.centroid_mem_hull ((h.del n).triple T hT).2.1, Metric.self_subset_cthickening _ hc⟩
theorem Boxes.height_mem (h : Boxes κ b M η η₂ Y tri a ℓ H x) (n : ℕ) : H n / ℓ n ∈ Set.Icc (4 * κ) 200 :=
  ⟨(le_div_iff₀ (h.pos n)).2 (h.good n).low, (div_le_iff₀ (h.pos n)).2 (h.good n).high⟩
theorem exists_pre (h : Boxes κ b M η η₂ Y tri a ℓ H x) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Hb : ℝ) (μ : Measure R2d), IsFiniteMeasure μ ∧
    Pre κ b M η η₂ Hb (Y ∘ φ) (tri ∘ φ) (a ∘ φ) (ℓ ∘ φ) (H ∘ φ) (x ∘ φ) μ := by
  classical
  obtain ⟨Hb, -, φ, hφ, hH⟩ := isCompact_Icc.tendsto_subseq h.height_mem
  have h' := h.comp hφ
  obtain ⟨ψ, hψ, ν, hν, hlim⟩ := Limit.exists_weak_limit (fun n => ((tri ∘ φ) n).filter fun T => centroid T ∈ boxPart ((a ∘ φ) n) 0 ((ℓ ∘ φ) n) 0 ((H ∘ φ) n))
    (fun n T => ((ℓ ∘ φ) n)⁻¹ * exF T) (fun n T => (200 : ℝ)⁻¹ • ((ℓ ∘ φ) n)⁻¹ • (centroid T - (a ∘ φ) n)) (K := M)
    (fun n T hT => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hT
      exact mul_nonneg (inv_pos.2 (h'.pos n)).le (h'.adm h1 h2).exF_nonneg)
    (fun n => by
      rw [← Finset.mul_sum, inv_mul_le_iff₀ (h'.pos n), mul_comm]
      exact h'.ex n)
    (Eventually.of_forall fun n T hT => by
      obtain ⟨-, h2⟩ := Finset.mem_filter.1 hT
      rw [mem_boxPart (h'.pos n)] at h2
      obtain ⟨h3, h4, h5, h6⟩ := h2
      have h7 := (h'.height_mem n).2
      rw [zero_div] at h5
      set w := ((ℓ ∘ φ) n)⁻¹ • (centroid T - (a ∘ φ) n)
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), inv_mul_le_iff₀ (by norm_num)]
      have h8 : ‖w‖ ^ 2 ≤ 600 ^ 2 := by
        rw [norm_sq_eq]
        nlinarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg w) (by norm_num) two_ne_zero).1 (h8.trans (by norm_num)))
  have hc : Continuous fun z : R2d => (200 : ℝ) • z := continuous_const_smul _
  refine ⟨φ ∘ ψ, hφ.comp hψ, Hb, ν.map fun z => (200 : ℝ) • z, inferInstance, h.comp (hφ.comp hψ), hH.comp hψ.tendsto_atTop, fun f hf hfc => ?_⟩
  rw [integral_map hc.aemeasurable hf.aestronglyMeasurable]
  refine (hlim (fun z => f ((200 : ℝ) • z)) (hf.comp hc) (hfc.comp_smul (by norm_num))).congr fun n => ?_
  rw [exWith, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [Function.comp_apply, mul_assoc]
  rw [smul_inv_smul₀ (by norm_num : (200 : ℝ) ≠ 0)]
theorem Pre.Hb_mem (h : Pre κ b M η η₂ Hb Y tri a ℓ H x μ) : Hb ∈ Set.Icc (4 * κ) 200 :=
  isClosed_Icc.mem_of_tendsto h.height (Eventually.of_forall h.boxes.height_mem)
theorem Pre.lim (h : Pre κ b M η η₂ Hb Y tri a ℓ H x μ) : Lim (rect Hb) ℓ Y a tri μ where
  isOpen := isOpen_band 0 Hb
  sep := h.boxes.sep
  del := h.boxes.del
  top := h.boxes.top
  clean := fun y s _ hG => by
    filter_upwards [compact_band (α := fun n => 0 / ℓ n) (isCompact_closedBall y s) (show _ ⊆ band 0 Hb from hG)
      (by simp only [zero_div]; exact tendsto_const_nhds) h.height] with n hn
    refine cleanOn_mono (h.boxes.good n).clean (Set.Subset.trans (fun z hz => ?_) (Metric.self_subset_cthickening _))
    exact (mem_boxPart (h.boxes.pos n)).2 (hn ((mem_disk (h.boxes.pos n)).1 hz))
  weak := fun f hf hfc hfG => by
    classical
    refine (h.weakBox f hf hfc).congr' ?_
    filter_upwards [compact_band (α := fun n => 0 / ℓ n) hfc (show _ ⊆ band 0 Hb from hfG)
      (by simp only [zero_div]; exact tendsto_const_nhds) h.height] with n hn
    congr 1
    rw [exWith]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun T hT hT' => ?_
    have h1 : (ℓ n)⁻¹ • (centroid T - a n) ∉ tsupport f := fun hcon =>
      hT' (Finset.mem_filter.2 ⟨hT, (mem_boxPart (h.boxes.pos n)).2 (hn hcon)⟩)
    rw [image_eq_zero_of_notMem_tsupport h1, mul_zero]
end
end Cl
end
end E99Hoop.Box
end
