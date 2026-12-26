import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part038
import Conjectures.Erdos.P99.Part041
import Conjectures.Erdos.P99.Part042
import Conjectures.Erdos.P99.Part043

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

section -- E99Hoop.SecOne.RoundWalk
open scoped EuclideanGeometry
open Real
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc polySucc_mem polySucc_iterate_mem polySucc_cycle
  polySucc_minimalPeriod iterate_card)
namespace E99Hoop.SecOne
theorem e_eq_iff {α β : ℝ} : e α = e β ↔ ∃ k : ℤ, α = β + k * (2 * π) := by
  constructor
  · intro h
    have hc : Real.cos α = Real.cos β := congrArg (fun v : R2d => v 0) h
    have hs : Real.sin α = Real.sin β := congrArg (fun v : R2d => v 1) h
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
    exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩
    exact e_add_int_two_pi β k
theorem exists_polar {v : R2d} (hv : v ≠ 0) : ∃ φ, v = ‖v‖ • e φ := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  obtain ⟨φ, -, h⟩ := exists_e_eq (v := ‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
  exact ⟨φ, by rw [← h, smul_smul, mul_inv_cancel₀ hn, one_smul]⟩
theorem norm_mul_sq (v w : R2d) : (‖v‖ * ‖w‖) ^ 2 = (inner ℝ v w) ^ 2 + (cross v w) ^ 2 := by
  rw [mul_pow, norm_sq_eq, norm_sq_eq, inner_eq, cross]
  ring
theorem inner_split (v w : R2d) {u : R2d} (hu : ‖u‖ = 1) :
    inner ℝ v w = inner ℝ v (-J u) * inner ℝ w (-J u) + inner ℝ v u * inner ℝ w u := by
  have hn : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_eq, hu, one_pow]
  rw [inner_neg_J, inner_neg_J, inner_eq v w, inner_eq v u, inner_eq w u, cross, cross]
  linear_combination (-(v 0 * w 0) - v 1 * w 1) * hn
theorem exists_turn {v w : R2d} (hc : 0 < cross v w) :
    ∃ D : ℝ, 0 < D ∧ D < π ∧ ∀ θ, v = ‖v‖ • e θ → w = ‖w‖ • e (θ + D) := by
  have hv : 0 < ‖v‖ := by
    rw [norm_pos_iff]
    rintro rfl
    simp [cross] at hc
  have hw : 0 < ‖w‖ := by
    rw [norm_pos_iff]
    rintro rfl
    simp [cross] at hc
  have hvw := mul_pos hv hw
  have hsq := norm_mul_sq v w
  set z : R2d := !₂[inner ℝ v w / (‖v‖ * ‖w‖), cross v w / (‖v‖ * ‖w‖)] with hz
  have hz1 : ‖z‖ = 1 := by
    have : ‖z‖ ^ 2 = 1 := by
      rw [norm_sq_eq]
      show (inner ℝ v w / (‖v‖ * ‖w‖)) ^ 2 + (cross v w / (‖v‖ * ‖w‖)) ^ 2 = 1
      rw [div_pow, div_pow, ← add_div, ← hsq, div_self (pow_pos hvw 2).ne']
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  obtain ⟨D, hD, hzD⟩ := exists_e_eq hz1
  have hC : inner ℝ v w / (‖v‖ * ‖w‖) = Real.cos D := congrArg (fun v : R2d => v 0) hzD
  have hS : cross v w / (‖v‖ * ‖w‖) = Real.sin D := congrArg (fun v : R2d => v 1) hzD
  have hSpos : 0 < Real.sin D := by rw [← hS]; exact div_pos hc hvw
  have hD0 : 0 < D := by
    by_contra h
    exact absurd (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 h) hD.1.le) (not_le.2 hSpos)
  have hDpi : D < π := by
    rcases hD.2.lt_or_eq with h | h
    · exact h
    · rw [h, Real.sin_pi] at hSpos
      exact absurd hSpos (lt_irrefl _)
  refine ⟨D, hD0, hDpi, fun θ hθ => ?_⟩
  rw [div_eq_iff hvw.ne', inner_eq] at hC
  rw [div_eq_iff hvw.ne', cross] at hS
  have hN := norm_sq_eq v
  have h0 : v 0 = ‖v‖ * Real.cos θ := congrArg (fun v : R2d => v 0) hθ
  have h1 : v 1 = ‖v‖ * Real.sin θ := congrArg (fun v : R2d => v 1) hθ
  generalize ‖v‖ = N at *
  generalize ‖w‖ = M at *
  have hN2 : N ^ 2 ≠ 0 := (pow_pos hv 2).ne'
  rw [h0, h1] at hN hC hS
  apply ext2
  · rw [PiLp.smul_apply, e_zero_coord, smul_eq_mul, Real.cos_add]
    apply mul_left_cancel₀ hN2
    linear_combination w 0 * hN + N * Real.cos θ * hC - N * Real.sin θ * hS
  · rw [PiLp.smul_apply, e_one_coord, smul_eq_mul, Real.sin_add]
    apply mul_left_cancel₀ hN2
    linear_combination w 1 * hN + N * Real.sin θ * hC + N * Real.cos θ * hS
theorem e_between {α β φ : ℝ} (h1 : α ≤ φ) (h2 : φ ≤ β) (h3 : α < β) (h4 : β - α < π) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ e φ = s • e α + t • e β := by
  have hS : 0 < Real.sin (β - α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) h4
  refine ⟨Real.sin (β - φ) / Real.sin (β - α), Real.sin (φ - α) / Real.sin (β - α),
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hS.le,
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hS.le, ?_⟩
  apply ext2
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hS.ne', Real.sin_sub, Real.sin_sub, Real.sin_sub]
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hS.ne', Real.sin_sub, Real.sin_sub, Real.sin_sub]
    ring
structure AngleWalk (X : Finset R2d) (o a₀ : R2d) (θ : ℕ → ℝ) : Prop where
  mono : StrictMono θ
  polar : ∀ i, (polySucc X)^[i] a₀ - o = dist ((polySucc X)^[i] a₀) o • e (θ i)
  turn : ∀ i, θ (i + X.card) = θ i + 2 * π
  step_lt : ∀ i, θ (i + 1) - θ i < π
namespace NearRound
variable {X : Finset R2d} {o : R2d} {R δ : ℝ}
theorem eq_or_eq_of_cone (h : NearRound X o R δ) {a b c : R2d} (hs : IsSide X a b) (hc : c ∈ X) {s t : ℝ}
    (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) (hcone : c - o = s • (a - o) + t • (b - o)) : c = a ∨ c = b := by
  have hD := h.cross_pos hs
  have hl : 0 ≤ cross (b - a) (c - a) := hs.2.2.2 c hc
  have hceq : c = (1 - s - t) • o + s • a + t • b := by
    rw [← sub_add_cancel c o, hcone]
    module
  have hst : 0 ≤ 1 - s - t := by
    have h1 : cross (b - a) (c - a) = (1 - s - t) * cross (a - o) (b - o) := by
      rw [hceq]
      simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [h1] at hl
    exact nonneg_of_mul_nonneg_left hl hD
  have hoX : o ∈ convexHull ℝ (X : Set R2d) := h.inner (Metric.mem_closedBall_self h.sub_pos.le)
  have hsub : convexHull ℝ ({o, a, b} : Set R2d) ⊆ convexHull ℝ (X : Set R2d) := by
    apply convexHull_min _ (convex_convexHull ℝ _)
    rintro y (rfl | rfl | rfl)
    · exact hoX
    · exact subset_convexHull ℝ _ hs.1
    · exact subset_convexHull ℝ _ hs.2.1
  have hmem : c ∈ convexHull ℝ ({o, a, b} : Set R2d) := by
    have hconv := convex_convexHull ℝ ({o, a, b} : Set R2d)
    have := hconv.sum_mem (t := Finset.univ) (w := ![1 - s - t, s, t]) (z := ![o, a, b])
      (by intro i _; fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three]; ring)
      (by intro i _; apply subset_convexHull ℝ _; fin_cases i <;> simp)
    rw [Fin.sum_univ_three] at this
    rw [hceq]
    simpa using this
  have hext := extremePoints_convexHull_subset
    (inter_extremePoints_subset_extremePoints_of_subset hsub ⟨hmem, h.conv c hc⟩)
  rcases hext with h1 | h1 | h1
  · exfalso
    have := h.dist_corner_pos hc
    rw [h1, dist_self] at this
    exact lt_irrefl _ this
  · exact Or.inl h1
  · exact Or.inr h1
theorem eq_or_eq_of_angle (h : NearRound X o R δ) {a b c : R2d} (hs : IsSide X a b) (hc : c ∈ X) {α β φ : ℝ}
    (ha : a - o = dist a o • e α) (hb : b - o = dist b o • e β) (hcφ : c - o = dist c o • e φ)
    (h1 : α ≤ φ) (h2 : φ ≤ β) (h3 : α < β) (h4 : β - α < π) : c = a ∨ c = b := by
  obtain ⟨s, t, hs0, ht0, hst⟩ := e_between h1 h2 h3 h4
  have hra := h.dist_corner_pos hs.1
  have hrb := h.dist_corner_pos hs.2.1
  apply h.eq_or_eq_of_cone hs hc (s := dist c o * s / dist a o) (t := dist c o * t / dist b o)
    (by positivity) (by positivity)
  rw [hcφ, hst]
  conv_rhs => rw [ha, hb]
  rw [smul_smul, smul_smul, div_mul_cancel₀ _ hra.ne', div_mul_cancel₀ _ hrb.ne', smul_add, smul_smul, smul_smul]
theorem eq_of_same_direction (h : NearRound X o R δ) {a c : R2d} (ha : a ∈ X) (hc : c ∈ X) {α : ℝ}
    (haα : a - o = dist a o • e α) (hcα : c - o = dist c o • e α) : a = c := by
  have hs := isSide_polySucc h.conv h.three ha
  have hra := h.dist_corner_pos ha
  rcases h.eq_or_eq_of_cone hs hc (s := dist c o / dist a o) (t := 0) (by positivity) le_rfl
    (by conv_rhs => rw [haα]
        rw [smul_smul, div_mul_cancel₀ _ hra.ne', zero_smul, add_zero, hcα]) with h1 | h1
  · exact h1.symm
  · exfalso
    have := h.cross_pos hs
    rw [← h1, haα, hcα, cross_smul_left, cross_smul_right, cross_self, mul_zero, mul_zero] at this
    exact lt_irrefl _ this
theorem exists_angleWalk (h : NearRound X o R δ) {a₀ : R2d} (ha₀ : a₀ ∈ X) : ∃ θ, AngleWalk X o a₀ θ := by
  have hstep : ∀ a ∈ X, ∃ D : ℝ, 0 < D ∧ D < π ∧ ∀ θ, a - o = dist a o • e θ →
      polySucc X a - o = dist (polySucc X a) o • e (θ + D) := by
    intro a ha
    obtain ⟨D, h1, h2, h3⟩ := exists_turn (h.cross_pos (isSide_polySucc h.conv h.three ha))
    refine ⟨D, h1, h2, ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact h3
  choose! D hD using hstep
  have hmem := polySucc_iterate_mem h.conv h.three ha₀
  obtain ⟨θ₀, hθ₀⟩ := exists_polar (v := a₀ - o) (by
    rw [← norm_pos_iff, ← dist_eq_norm]
    exact h.dist_corner_pos ha₀)
  rw [← dist_eq_norm] at hθ₀
  set f := polySucc X with hf
  obtain ⟨θ, hθ0, hθs⟩ : ∃ θ : ℕ → ℝ, θ 0 = θ₀ ∧ ∀ i, θ (i + 1) = θ i + D (f^[i] a₀) :=
    ⟨fun i => θ₀ + ∑ k ∈ Finset.range i, D (f^[k] a₀), by simp, fun i => by
      simp only [Finset.sum_range_succ]
      ring⟩
  have hpolar : ∀ i, f^[i] a₀ - o = dist (f^[i] a₀) o • e (θ i) := by
    intro i
    induction i with
    | zero => rw [hθ0]; exact hθ₀
    | succ i ih =>
      rw [Function.iterate_succ_apply', hθs]
      exact (hD _ (hmem i)).2.2 _ ih
  have hmono : StrictMono θ := strictMono_nat_of_lt_succ fun i => by
    rw [hθs]
    linarith [(hD _ (hmem i)).1]
  have hlt : ∀ i, θ (i + 1) - θ i < π := fun i => by
    rw [hθs]
    linarith [(hD _ (hmem i)).2.1]
  have hcard := iterate_card h.conv h.three ha₀
  have hshift : ∀ i, θ (i + X.card) = θ i + (θ X.card - θ 0) := by
    intro i
    induction i with
    | zero => rw [Nat.zero_add]; ring
    | succ i ih =>
      rw [show i + 1 + X.card = i + X.card + 1 by omega, hθs, ih, hθs, Function.iterate_add_apply, hcard]
      ring
  have hpos : 0 < X.card := by have := h.three; omega
  obtain ⟨k, hk⟩ : ∃ k : ℤ, θ X.card = θ 0 + k * (2 * π) := by
    apply e_eq_iff.1
    have h1 := hpolar X.card
    rw [hcard] at h1
    have h2 := hpolar 0
    rw [Function.iterate_zero_apply] at h2
    exact smul_right_injective _ (h.dist_corner_pos ha₀).ne' (h1.symm.trans h2)
  have hpi := Real.pi_pos
  have hk1 : 0 < k := by
    have h1 := hmono hpos
    rw [hk] at h1
    have h2 : (0 : ℝ) < k := by
      by_contra hno
      nlinarith [not_lt.1 hno]
    exact_mod_cast h2
  have hk2 : k = 1 := by
    by_contra hne
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show (2 : ℤ) ≤ k by omega)
    have hbig : θ 0 + 4 * π ≤ θ X.card := by rw [hk]; nlinarith
    classical
    have hex : ∃ j, θ 0 + 2 * π ≤ θ j := ⟨X.card, by linarith⟩
    obtain ⟨j, hj, hjmin⟩ : ∃ j, θ 0 + 2 * π ≤ θ j ∧ ∀ m < j, θ m < θ 0 + 2 * π :=
      ⟨Nat.find hex, Nat.find_spec hex, fun m hm => not_le.1 (Nat.find_min hex hm)⟩
    obtain _ | i := j
    · linarith
    have hi := hjmin i (Nat.lt_succ_self i)
    have hli := hlt i
    have hin : i + 1 < X.card := hmono.lt_iff_lt.1 (by linarith)
    have hmin := polySucc_minimalPeriod h.conv h.three ha₀
    have hno : ∀ m, 0 < m → m < X.card → f^[m] a₀ ≠ a₀ := fun m hm0 hm heq => by
      have := Function.IsPeriodicPt.minimalPeriod_le hm0 heq
      rw [hmin] at this
      omega
    have hside : IsSide X (f^[i] a₀) (f^[i + 1] a₀) := by
      rw [Function.iterate_succ_apply']
      exact isSide_polySucc h.conv h.three (hmem i)
    rcases h.eq_or_eq_of_angle hside ha₀ (φ := θ 0 + 2 * π) (hpolar i) (hpolar (i + 1))
      (by rw [e_add_two_pi]; exact hpolar 0) hi.le hj (hmono (Nat.lt_succ_self i)) hli with h1 | h1
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · linarith
      · exact hno i hi0 (by omega) h1.symm
    · exact hno (i + 1) (Nat.succ_pos i) hin h1.symm
  refine ⟨θ, hmono, hpolar, fun i => ?_, hlt⟩
  rw [hshift, hk, hk2]
  push_cast
  ring
theorem arctan_sub_le {x y : ℝ} (hxy : x ≤ y) : Real.arctan y - Real.arctan x ≤ y - x := by
  have h : Monotone fun t : ℝ => t - Real.arctan t := by
    apply monotone_of_deriv_nonneg (fun t => ((hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)).differentiableAt)
    intro t
    have hd : HasDerivAt (fun t : ℝ => t - Real.arctan t) (1 - 1 / (1 + t ^ 2)) t :=
      (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
    refine le_of_le_of_eq ?_ hd.deriv.symm
    rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith [sq_nonneg t]
  have := h hxy
  simp only at this
  linarith
theorem step_lower (h : NearRound X o R δ) {a b : R2d} (hs : IsSide X a b) {α β : ℝ}
    (ha : a - o = dist a o • e α) (hb : b - o = dist b o • e β) (h1 : α < β) (_h2 : β - α < π) :
    dist a b * (1 - 3 * (δ / R)) ≤ R * (β - α) := by
  have hR := h.pos
  have hδ := h.nonneg
  have hc := h.le_cross hs
  rw [ha, hb, cross_smul_left, cross_smul_right, cross_e_e] at hc
  have hsin : Real.sin (β - α) ≤ β - α := Real.sin_le (by linarith)
  have hrr : dist a o * dist b o ≤ (R + δ) ^ 2 := by
    rw [sq]
    exact mul_le_mul (h.outer a hs.1) (h.outer b hs.2.1) dist_nonneg (by positivity)
  have h3 : dist a o * (dist b o * Real.sin (β - α)) ≤ (R + δ) ^ 2 * (β - α) := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hsin (by positivity)).trans
      (mul_le_mul_of_nonneg_right hrr (by linarith))
  have h4 : (R - 3 * δ) * (R + δ) ^ 2 ≤ (R - δ) * R ^ 2 := by
    have : 0 ≤ R * δ ^ 2 := by positivity
    have : 0 ≤ δ ^ 3 := by positivity
    nlinarith
  have hl : 0 ≤ dist a b := dist_nonneg
  have h5 : dist a b * (R - 3 * δ) * (R + δ) ^ 2 ≤ R ^ 2 * (β - α) * (R + δ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h4 hl, mul_le_mul_of_nonneg_left (hc.trans h3) (sq_nonneg R)]
  have h6 := le_of_mul_le_mul_right h5 (by positivity)
  have h7 : dist a b * (1 - 3 * (δ / R)) * R ≤ R * (β - α) * R := by
    have : dist a b * (1 - 3 * (δ / R)) * R = dist a b * (R - 3 * δ) := by field_simp
    rw [this]
    linarith
  exact le_of_mul_le_mul_right h7 hR
theorem step_upper (h : NearRound X o R δ) {a b : R2d} (hs : IsSide X a b) {α β : ℝ}
    (ha : a - o = dist a o • e α) (hb : b - o = dist b o • e β) (h1 : α < β) (h2 : β - α < π) :
    R * (β - α) ≤ dist a b * (1 + 2 * (δ / R)) := by
  have hR := h.pos
  have hδ := h.nonneg
  have hu := norm_sideDir hs.2.2.1
  have hp := h.le_inner_normal hs (left_mem_segment ℝ a b)
  have sa := norm_sq_split (a - o) hu
  have sb := norm_sq_split (b - o) hu
  rw [← dist_eq_norm] at sa sb
  have hnb := inner_normal_eq (o := o) (right_mem_segment ℝ a b)
  have hAB := inner_dir_sub (o := o) hs.2.2.1
  have hin : inner ℝ (a - o) (b - o) = inner ℝ (a - o) (-J (sideDir a b)) * inner ℝ (b - o) (-J (sideDir a b)) +
      inner ℝ (a - o) (sideDir a b) * inner ℝ (b - o) (sideDir a b) := inner_split _ _ hu
  have hcos : inner ℝ (a - o) (b - o) = dist a o * dist b o * Real.cos (β - α) := by
    rw [real_inner_comm]
    conv_lhs => rw [ha, hb]
    rw [real_inner_smul_left, real_inner_smul_right, inner_e_e]
    ring
  rw [hnb] at sb hin
  set p := inner ℝ (a - o) (-J (sideDir a b))
  set A := inner ℝ (a - o) (sideDir a b)
  set B := inner ℝ (b - o) (sideDir a b)
  have hp0 : 0 < p := h.sub_pos.trans_le hp
  have hl : 0 < dist a b := dist_pos.2 hs.2.2.1
  have hroot : ∀ (r C : ℝ), 0 ≤ r → r ^ 2 = p ^ 2 + C ^ 2 → r = p * √(1 + (C / p) ^ 2) := by
    intro r C hr hrC
    rw [← Real.sqrt_sq hr, hrC, show p ^ 2 + C ^ 2 = p ^ 2 * (1 + (C / p) ^ 2) by field_simp,
      Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp0.le]
  have hra := hroot _ A dist_nonneg sa
  have hrb := hroot _ B dist_nonneg sb
  have hxy : A / p < B / p := div_lt_div_of_pos_right (by linarith) hp0
  have hat := Real.arctan_strictMono hxy
  have hbounds : Real.arctan (B / p) - Real.arctan (A / p) < π := by
    linarith [Real.arctan_lt_pi_div_two (B / p), Real.neg_pi_div_two_lt_arctan (A / p)]
  have hsA : 0 < √(1 + (A / p) ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hsB : 0 < √(1 + (B / p) ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hcos2 : Real.cos (β - α) = Real.cos (Real.arctan (B / p) - Real.arctan (A / p)) := by
    have hrr : dist a o * dist b o ≠ 0 :=
      (mul_pos (h.dist_corner_pos hs.1) (h.dist_corner_pos hs.2.1)).ne'
    apply mul_left_cancel₀ hrr
    rw [← hcos, hin, Real.cos_sub, Real.cos_arctan, Real.cos_arctan, Real.sin_arctan, Real.sin_arctan, hra, hrb]
    field_simp
  have heq := Real.injOn_cos ⟨by linarith, h2.le⟩ ⟨by linarith, hbounds.le⟩ hcos2
  have h3 := arctan_sub_le hxy.le
  rw [← heq, ← sub_div, hAB] at h3
  have h4 : (β - α) * (R - δ) ≤ dist a b := by
    rw [le_div_iff₀ hp0] at h3
    exact (mul_le_mul_of_nonneg_left hp (by linarith)).trans h3
  have h5 : R ≤ (1 + 2 * (δ / R)) * (R - δ) := by
    have h7 : δ / R * R = δ := div_mul_cancel₀ _ hR.ne'
    have h8 : δ / R ≤ 1 / 100 := by rw [div_le_iff₀ hR]; linarith [h.small]
    have h9 : 0 ≤ δ / R := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h8 hδ]
  have h6 : 0 ≤ 1 + 2 * (δ / R) := by positivity
  calc R * (β - α) ≤ (1 + 2 * (δ / R)) * (R - δ) * (β - α) := mul_le_mul_of_nonneg_right h5 (by linarith)
    _ = (1 + 2 * (δ / R)) * ((β - α) * (R - δ)) := by ring
    _ ≤ (1 + 2 * (δ / R)) * dist a b := mul_le_mul_of_nonneg_left h4 h6
    _ = dist a b * (1 + 2 * (δ / R)) := by ring
end NearRound
noncomputable def runLength (X : Finset R2d) (a₀ : R2d) (i j : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico i j, dist ((polySucc X)^[k] a₀) ((polySucc X)^[k + 1] a₀)
theorem sum_walk {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {a₀ : R2d} (ha₀ : a₀ ∈ X)
    {M : Type*} [AddCommMonoid M] (g : R2d → M) :
    ∑ k ∈ Finset.range X.card, g ((polySucc X)^[k] a₀) = ∑ a ∈ X, g a := by
  classical
  have hmin := polySucc_minimalPeriod hX h3 ha₀
  have hinj : Set.InjOn (fun k => (polySucc X)^[k] a₀) (Finset.range X.card : Set ℕ) := by
    intro i hi j hj hij
    have hi' : i < X.card := Finset.mem_range.1 (Finset.mem_coe.1 hi)
    have hj' : j < X.card := Finset.mem_range.1 (Finset.mem_coe.1 hj)
    rw [← hmin] at hi' hj'
    exact Function.iterate_injOn_Iio_minimalPeriod hi' hj' hij
  have himg : (Finset.range X.card).image (fun k => (polySucc X)^[k] a₀) = X := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
      exact polySucc_iterate_mem hX h3 ha₀ k
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  conv_rhs => rw [← himg]
  rw [Finset.sum_image hinj]
theorem runLength_unit {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card)
    (hunit : ∀ a b, IsSide X a b → dist a b = 1) {a₀ : R2d} (ha₀ : a₀ ∈ X) {i j : ℕ} (hij : i ≤ j) :
    runLength X a₀ i j = (j : ℝ) - i := by
  unfold runLength
  rw [Finset.sum_congr rfl fun k _ => ?_, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hij]
  rw [Function.iterate_succ_apply']
  exact hunit _ _ (isSide_polySucc hX h3 (polySucc_iterate_mem hX h3 ha₀ k))
namespace AngleWalk
variable {X : Finset R2d} {o a₀ : R2d} {R δ : ℝ} {θ : ℕ → ℝ}
theorem isSide (h : NearRound X o R δ) (ha₀ : a₀ ∈ X) (i : ℕ) :
    IsSide X ((polySucc X)^[i] a₀) ((polySucc X)^[i + 1] a₀) := by
  rw [Function.iterate_succ_apply']
  exact isSide_polySucc h.conv h.three (polySucc_iterate_mem h.conv h.three ha₀ i)
theorem step (w : AngleWalk X o a₀ θ) (h : NearRound X o R δ) (ha₀ : a₀ ∈ X) (i : ℕ) :
    dist ((polySucc X)^[i] a₀) ((polySucc X)^[i + 1] a₀) * (1 - 3 * (δ / R)) ≤ R * (θ (i + 1) - θ i) ∧
    R * (θ (i + 1) - θ i) ≤ dist ((polySucc X)^[i] a₀) ((polySucc X)^[i + 1] a₀) * (1 + 2 * (δ / R)) :=
  ⟨h.step_lower (isSide h ha₀ i) (w.polar i) (w.polar (i + 1)) (w.mono (Nat.lt_succ_self i)) (w.step_lt i),
    h.step_upper (isSide h ha₀ i) (w.polar i) (w.polar (i + 1)) (w.mono (Nat.lt_succ_self i)) (w.step_lt i)⟩
theorem run (w : AngleWalk X o a₀ θ) (h : NearRound X o R δ) (ha₀ : a₀ ∈ X) {i j : ℕ} (hij : i ≤ j) :
    runLength X a₀ i j * (1 - 3 * (δ / R)) ≤ R * (θ j - θ i) ∧
    R * (θ j - θ i) ≤ runLength X a₀ i j * (1 + 2 * (δ / R)) := by
  unfold runLength
  rw [← Finset.sum_Ico_sub θ hij, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  exact ⟨Finset.sum_le_sum fun k _ => (w.step h ha₀ k).1, Finset.sum_le_sum fun k _ => (w.step h ha₀ k).2⟩
theorem abs_runLength_sub_le (w : AngleWalk X o a₀ θ) (h : NearRound X o R δ) (ha₀ : a₀ ∈ X) {i j : ℕ}
    (hij : i ≤ j) : |runLength X a₀ i j - R * (θ j - θ i)| ≤ 4 * δ * (θ j - θ i) := by
  have hR := h.pos
  have hδ := h.nonneg
  obtain ⟨h1, h2⟩ := w.run h ha₀ hij
  have hL : 0 ≤ runLength X a₀ i j := Finset.sum_nonneg fun k _ => dist_nonneg
  have hθ : 0 ≤ θ j - θ i := sub_nonneg.2 (w.mono.monotone hij)
  have ht0 : 0 ≤ δ / R := by positivity
  have ht1 : δ / R ≤ 1 / 100 := by rw [div_le_iff₀ hR]; linarith [h.small]
  have hδt : 4 * δ * (θ j - θ i) = 4 * (δ / R) * (R * (θ j - θ i)) := by field_simp
  rw [hδt]
  set S := R * (θ j - θ i)
  set L := runLength X a₀ i j
  set t := δ / R
  have h3 : L * ((1 - 3 * t) * (1 + 4 * t)) ≤ S * (1 + 4 * t) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (by linarith)
  have h4 : S * (1 - 4 * t) ≤ L * ((1 + 2 * t) * (1 - 4 * t)) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (by linarith)
  have h5 : L * 1 ≤ L * ((1 - 3 * t) * (1 + 4 * t)) := mul_le_mul_of_nonneg_left (by nlinarith) hL
  have h6 : L * ((1 + 2 * t) * (1 - 4 * t)) ≤ L * 1 := mul_le_mul_of_nonneg_left (by nlinarith) hL
  rw [abs_le]
  constructor <;> linarith
theorem abs_perimeter_sub_le (w : AngleWalk X o a₀ θ) (h : NearRound X o R δ) (ha₀ : a₀ ∈ X) :
    |∑ a ∈ X, dist a (polySucc X a) - 2 * π * R| ≤ 8 * π * δ := by
  have h1 := w.abs_runLength_sub_le h ha₀ (Nat.zero_le X.card)
  have h2 := w.turn 0
  rw [Nat.zero_add] at h2
  have h3 : runLength X a₀ 0 X.card = ∑ a ∈ X, dist a (polySucc X a) := by
    rw [← sum_walk h.conv h.three ha₀ (fun a => dist a (polySucc X a))]
    unfold runLength
    rw [← Finset.range_eq_Ico]
    exact Finset.sum_congr rfl fun k _ => by rw [Function.iterate_succ_apply']
  rw [h2, h3, add_sub_cancel_left] at h1
  rw [show 2 * π * R = R * (2 * π) by ring, show 8 * π * δ = 4 * δ * (2 * π) by ring]
  exact h1
theorem abs_run_sub_le (w : AngleWalk X o a₀ θ) (h : NearRound X o R δ) (ha₀ : a₀ ∈ X)
    (hunit : ∀ a b, IsSide X a b → dist a b = 1) {i j : ℕ} (hij : i ≤ j) :
    |((j : ℝ) - i) - R * (θ j - θ i)| ≤ 4 * δ * (θ j - θ i) := by
  rw [← runLength_unit h.conv h.three hunit ha₀ hij]
  exact w.abs_runLength_sub_le h ha₀ hij
theorem eq_of_e_eq (w : AngleWalk X o a₀ θ) (h : NearRound X o R δ) (ha₀ : a₀ ∈ X) {i j : ℕ}
    (hij : e (θ i) = e (θ j)) : (polySucc X)^[i] a₀ = (polySucc X)^[j] a₀ := by
  have hj := w.polar j
  rw [← hij] at hj
  exact h.eq_of_same_direction (polySucc_iterate_mem h.conv h.three ha₀ i)
    (polySucc_iterate_mem h.conv h.three ha₀ j) (w.polar i) hj
theorem exists_between_angle (w : AngleWalk X o a₀ θ) (φ : ℝ) :
    ∃ i < X.card, ∃ ψ, e ψ = e φ ∧ θ i ≤ ψ ∧ ψ < θ (i + 1) := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  set ψ := toIcoMod hpi (θ 0) φ with hψ
  have hmem : ψ ∈ Set.Ico (θ 0) (θ 0 + 2 * π) := toIcoMod_mem_Ico hpi (θ 0) φ
  have he : e ψ = e φ := by
    apply e_eq_iff.2
    refine ⟨-toIcoDiv hpi (θ 0) φ, ?_⟩
    have h1 := toIcoMod_add_toIcoDiv_zsmul hpi (θ 0) φ
    rw [zsmul_eq_mul, ← hψ] at h1
    push_cast
    linarith
  have hturn := w.turn 0
  rw [Nat.zero_add] at hturn
  classical
  have hex : ∃ j, ψ < θ j := ⟨X.card, by rw [hturn]; exact hmem.2⟩
  obtain ⟨j, hj, hjmin⟩ : ∃ j, ψ < θ j ∧ ∀ m < j, θ m ≤ ψ :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => not_lt.1 (Nat.find_min hex hm)⟩
  obtain _ | i := j
  · exact absurd hj (not_lt.2 hmem.1)
  have hi := hjmin i (Nat.lt_succ_self i)
  refine ⟨i, ?_, ψ, he, hi, hj⟩
  apply w.mono.lt_iff_lt.1
  rw [hturn]
  exact hi.trans_lt hmem.2
theorem exists_between (w : AngleWalk X o a₀ θ) {x : R2d} (hx : x ≠ o) :
    ∃ i < X.card, ∃ ψ, x - o = dist x o • e ψ ∧ θ i ≤ ψ ∧ ψ < θ (i + 1) := by
  obtain ⟨φ, hφ⟩ := exists_polar (sub_ne_zero.2 hx)
  obtain ⟨i, hi, ψ, he, h1, h2⟩ := w.exists_between_angle φ
  refine ⟨i, hi, ψ, ?_, h1, h2⟩
  rw [he, dist_eq_norm]
  exact hφ
theorem exists_index (h : NearRound X o R δ) (ha₀ : a₀ ∈ X) {c : R2d} (hc : c ∈ X) :
    ∃ i < X.card, (polySucc X)^[i] a₀ = c := by
  obtain ⟨i, hi⟩ := polySucc_cycle h.conv h.three ha₀ hc
  have hpos : 0 < X.card := by have := h.three; omega
  refine ⟨i % X.card, Nat.mod_lt _ hpos, ?_⟩
  rw [← polySucc_minimalPeriod h.conv h.three ha₀, Function.iterate_mod_minimalPeriod_eq]
  exact hi
end AngleWalk
theorem NearRound.abs_perimeter_sub_le {X : Finset R2d} {o : R2d} {R δ : ℝ} (h : NearRound X o R δ) :
    |∑ a ∈ X, dist a (polySucc X a) - 2 * π * R| ≤ 8 * π * δ := by
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.1 (show 0 < X.card by have := h.three; omega)
  obtain ⟨θ, w⟩ := h.exists_angleWalk ha₀
  exact w.abs_perimeter_sub_le h ha₀
theorem NearRound.abs_card_sub_le {X : Finset R2d} {o : R2d} {R δ : ℝ} (h : NearRound X o R δ)
    (hunit : ∀ a b, IsSide X a b → dist a b = 1) : |(X.card : ℝ) - 2 * π * R| ≤ 8 * π * δ := by
  have h1 := h.abs_perimeter_sub_le
  rwa [Finset.sum_congr rfl fun a ha => hunit _ _ (isSide_polySucc h.conv h.three ha), Finset.sum_const,
    nsmul_eq_mul, mul_one] at h1
theorem norm_sub_support_le {K : Set R2d} {o x ν : R2d} {R δ : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R) (hsm : 100 * δ ≤ R)
    (hin : Metric.closedBall o (R - δ) ⊆ K) (hx : dist x o ≤ R + δ) (hν : ‖ν‖ = 1)
    (hsup : ∀ y ∈ K, inner ℝ (y - x) ν ≤ 0) : ‖x - o - R • ν‖ ≤ 21 / 10 * √(δ * R) := by
  have h1 : R - δ ≤ inner ℝ (x - o) ν := by
    have h2 := hsup (o + (R - δ) • ν) (hin (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hν, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]))
    have h3 : o + (R - δ) • ν - x = (R - δ) • ν - (x - o) := by abel
    rw [h3, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν] at h2
    linarith
  have hsq : ‖x - o - R • ν‖ ^ 2 ≤ (21 / 10 * √(δ * R)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), norm_sub_sq_real, inner_smul_right, norm_smul, hν, mul_one,
      Real.norm_eq_abs, sq_abs, ← dist_eq_norm]
    have h3 : dist x o ^ 2 ≤ (R + δ) ^ 2 := pow_le_pow_left₀ dist_nonneg hx 2
    have h4 : R * (R - δ) ≤ R * inner ℝ (x - o) ν := mul_le_mul_of_nonneg_left h1 hR.le
    nlinarith [mul_le_mul_of_nonneg_left hsm hδ, mul_nonneg hδ hR.le]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
theorem cap_half {t n ν z : R2d} (ht : ‖t‖ = 1) (hn : n = -J t ∨ n = J t) (hν : ‖ν‖ = 1) (h1 : inner ℝ ν t ≤ 0)
    (h2 : -(31 / 50) ≤ inner ℝ ν t) (h3 : -(21 / 100) ≤ inner ℝ ν n) (hz : inner ℝ z ν ≤ 0) (hk : 0 < inner ℝ z n)
    (hs : inner ℝ z t ≤ 1 / 2) : ‖z‖ ≤ 2 / 3 := by
  have hsp : ∀ v w : R2d, inner ℝ v w = inner ℝ v n * inner ℝ w n + inner ℝ v t * inner ℝ w t := by
    intro v w
    rw [inner_split v w ht]
    rcases hn with rfl | rfl
    · rfl
    · rw [inner_neg_right, inner_neg_right]
      ring
  have hz2 := hsp z z
  have hν2 := hsp ν ν
  rw [real_inner_self_eq_norm_sq] at hz2 hν2
  rw [hν] at hν2
  rw [hsp z ν] at hz
  generalize inner ℝ z n = k at *
  generalize inner ℝ z t = s at *
  generalize inner ℝ ν n = m at *
  generalize inner ℝ ν t = c at *
  have hm : 39 / 50 ≤ m := by
    by_contra hno
    push Not at hno
    nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 hno.le),
      mul_nonneg (sub_nonneg.2 h2) (neg_nonneg.2 h1)]
  have hkm : k * (39 / 50) ≤ k * m := mul_le_mul_of_nonneg_left hm hk.le
  have hs0 : 0 ≤ s := by
    by_contra hno
    push Not at hno
    have := mul_nonneg_of_nonpos_of_nonpos hno.le h1
    linarith
  have hsc : s * -(31 / 50) ≤ s * c := mul_le_mul_of_nonneg_left h2 hs0
  have hks : k ≤ 31 / 39 * s := by linarith
  have hk2 : k ^ 2 ≤ (31 / 39 * s) ^ 2 := pow_le_pow_left₀ hk.le hks 2
  have hs2 : s ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hs0 hs 2
  have : ‖z‖ ^ 2 ≤ (2 / 3) ^ 2 := by nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 this
theorem cap_of_normals {K : Set R2d} {o x x' ν ν' y : R2d} {R δ : ℝ} (hδ : 0 ≤ δ) (hsm : 100 * δ ≤ R) (hR5 : 5 ≤ R)
    (hin : Metric.closedBall o (R - δ) ⊆ K) (hxK : x ∈ K) (hxK' : x' ∈ K)
    (hx : dist x o ≤ R + δ) (hx' : dist x' o ≤ R + δ) (hxx : dist x x' = 1)
    (hν : ‖ν‖ = 1) (hν' : ‖ν'‖ = 1) (hsup : ∀ y ∈ K, inner ℝ (y - x) ν ≤ 0)
    (hsup' : ∀ y ∈ K, inner ℝ (y - x') ν' ≤ 0) (ho : 0 ≤ cross (x' - x) (o - x)) (hy : y ∈ K)
    (hout : cross (x' - x) (y - x) < 0) : dist y x ≤ 2 / 3 ∨ dist y x' ≤ 2 / 3 := by
  have hR : 0 < R := by linarith
  have hroot : √(δ * R) ≤ R / 10 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have e1 : ‖x - o - R • ν‖ ≤ 21 / 100 * R :=
    (norm_sub_support_le hδ hR hsm hin hx hν hsup).trans (by linarith)
  have e2 : ‖x' - o - R • ν'‖ ≤ 21 / 100 * R :=
    (norm_sub_support_le hδ hR hsm hin hx' hν' hsup').trans (by linarith)
  obtain ⟨t, ht⟩ : ∃ t, t = x' - x := ⟨_, rfl⟩
  have ht1 : ‖t‖ = 1 := by rw [ht, ← dist_eq_norm, dist_comm, hxx]
  have htt : inner ℝ t t = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, ht1, one_pow]
  have hJ1 : ‖-J t‖ = 1 := by rw [norm_neg, norm_J, ht1]
  rw [← ht] at ho hout
  have hdiff : ‖ν' - ν‖ ≤ 31 / 50 := by
    have h1 : R • (ν' - ν) = t + (x - o - R • ν) - (x' - o - R • ν') := by
      rw [ht]
      module
    have h2 : ‖R • (ν' - ν)‖ ≤ 1 + 21 / 100 * R + 21 / 100 * R := by
      rw [h1]
      exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ht1.le e1)) e2)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR] at h2
    nlinarith
  have h1 : inner ℝ ν t ≤ (0 : ℝ) := by
    rw [real_inner_comm, ht]
    exact hsup x' hxK'
  have h1' : 0 ≤ (inner ℝ ν' t : ℝ) := by
    have h := hsup' x hxK
    rw [show x - x' = -t by rw [ht]; abel, inner_neg_left, real_inner_comm] at h
    linarith
  have hd := (abs_le.1 (abs_real_inner_le_norm (ν' - ν) t)).2
  rw [ht1, mul_one, inner_sub_left] at hd
  have side : ∀ p μ : R2d, 0 ≤ (inner ℝ (p - o) (-J t) : ℝ) → ‖p - o - R • μ‖ ≤ 21 / 100 * R →
      -(21 / 100) ≤ (inner ℝ μ (-J t) : ℝ) := by
    intro p μ hp he
    have h2 := (abs_le.1 (abs_real_inner_le_norm (p - o - R • μ) (-J t))).2
    rw [hJ1, mul_one, inner_sub_left, real_inner_smul_left] at h2
    have h3 : R * -(21 / 100) ≤ R * inner ℝ μ (-J t) := by linarith
    exact le_of_mul_le_mul_left h3 hR
  have hox : 0 ≤ (inner ℝ (x - o) (-J t) : ℝ) := by
    rw [inner_neg_J, show cross (x - o) t = cross t (o - x) by simp only [cross, PiLp.sub_apply]; ring]
    exact ho
  have hox' : 0 ≤ (inner ℝ (x' - o) (-J t) : ℝ) := by
    rw [show x' - o = (x - o) + t by rw [ht]; abel, inner_add_left, inner_neg_J t, cross_self, add_zero]
    exact hox
  have hk : 0 < (inner ℝ (y - x) (-J t) : ℝ) := by
    rw [inner_neg_J, cross_swap]
    linarith
  have hyx' : y - x' = (y - x) - t := by rw [ht]; abel
  have hk' : 0 < (inner ℝ (y - x') (-J t) : ℝ) := by
    rw [hyx', inner_sub_left, inner_neg_J t, cross_self, sub_zero]
    exact hk
  rcases le_total (inner ℝ (y - x) t : ℝ) (1 / 2) with hs | hs
  · left
    rw [dist_eq_norm]
    exact cap_half ht1 (Or.inl rfl) hν h1 (by linarith) (side x ν hox e1) (hsup y hy) hk hs
  · right
    rw [dist_eq_norm]
    refine cap_half (t := -t) (by rw [norm_neg, ht1]) (Or.inr (J_neg t).symm) hν' ?_ ?_ (side x' ν' hox' e2)
      (hsup' y hy) hk' ?_
    · rw [inner_neg_right]
      linarith
    · rw [inner_neg_right]
      linarith
    · rw [hyx', inner_neg_right, inner_sub_left, htt]
      linarith
theorem exists_support {K : Set R2d} (hK : Convex ℝ K) (hne : (interior K).Nonempty) {x : R2d}
    (hx : x ∈ frontier K) : ∃ ν : R2d, ‖ν‖ = 1 ∧ ∀ y ∈ K, inner ℝ (y - x) ν ≤ (0 : ℝ) := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hK.interior isOpen_interior hx.2
  set v := (InnerProductSpace.toDual ℝ R2d).symm f with hv
  have hfv : ∀ y, f y = inner ℝ v y := fun y => (InnerProductSpace.toDual_symm_apply).symm
  have hv0 : v ≠ 0 := by
    intro h0
    obtain ⟨p, hp⟩ := hne
    have := hf p hp
    rw [hfv, hfv, h0, inner_zero_left, inner_zero_left] at this
    exact lt_irrefl _ this
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  refine ⟨‖v‖⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'], fun y hy => ?_⟩
  have hcl : y ∈ closure (interior K) := by
    rw [hK.closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure hy
  have hle : f y ≤ f x := by
    have hsub : closure (interior K) ⊆ {z | f z ≤ f x} :=
      closure_minimal (fun z hz => (hf z hz).le) (isClosed_le f.continuous continuous_const)
    exact hsub hcl
  rw [hfv, hfv] at hle
  rw [inner_smul_right, real_inner_comm, inner_sub_right]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hn.le) (by linarith)
theorem cap_of_frontier {K : Set R2d} {o x x' y : R2d} {R δ : ℝ} (hK : Convex ℝ K) (hδ : 0 ≤ δ) (hsm : 100 * δ ≤ R)
    (hR5 : 5 ≤ R) (hin : Metric.closedBall o (R - δ) ⊆ K) (hout : K ⊆ Metric.closedBall o (R + δ))
    (hxK : x ∈ K) (hxK' : x' ∈ K) (hx : x ∈ frontier K) (hx' : x' ∈ frontier K) (hxx : dist x x' = 1)
    (ho : 0 ≤ cross (x' - x) (o - x)) (hy : y ∈ K) (hyo : cross (x' - x) (y - x) < 0) :
    dist y x ≤ 2 / 3 ∨ dist y x' ≤ 2 / 3 := by
  have hne : (interior K).Nonempty :=
    ⟨o, interior_mono hin (Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (by linarith)))⟩
  obtain ⟨ν, hν, hs⟩ := exists_support hK hne hx
  obtain ⟨ν', hν', hs'⟩ := exists_support hK hne hx'
  exact cap_of_normals hδ hsm hR5 hin hxK hxK' (hout hxK) (hout hxK') hxx hν hν' hs hs' ho hy hyo
theorem NearRound.cap {X : Finset R2d} {o x x' y : R2d} {R δ : ℝ} (h : NearRound X o R δ) (hR5 : 5 ≤ R)
    (hx : x ∈ X) (hx' : x' ∈ X) (hxx : dist x x' = 1) (ho : 0 ≤ cross (x' - x) (o - x))
    (hy : y ∈ convexHull ℝ (X : Set R2d)) (hyo : cross (x' - x) (y - x) < 0) :
    dist y x ≤ 2 / 3 ∨ dist y x' ≤ 2 / 3 := by
  have hsup : ∀ a ∈ X, ‖-J (sideDir a (polySucc X a))‖ = 1 ∧
      ∀ p ∈ convexHull ℝ (X : Set R2d), inner ℝ (p - a) (-J (sideDir a (polySucc X a))) ≤ (0 : ℝ) := by
    intro a ha
    have hs := isSide_polySucc h.conv h.three ha
    refine ⟨by rw [norm_neg, norm_J, norm_sideDir hs.2.2.1], fun p hp => ?_⟩
    have hc := cross_nonneg_of_mem_hull hs hp
    rw [← dist_smul_sideDir hs.2.2.1, cross_smul_left] at hc
    have hc' := nonneg_of_mul_nonneg_right hc (dist_pos.2 hs.2.2.1)
    rw [inner_neg_J, cross_swap]
    linarith
  exact cap_of_normals h.nonneg h.small hR5 h.inner (subset_convexHull ℝ _ hx) (subset_convexHull ℝ _ hx')
    (h.outer x hx) (h.outer x' hx') hxx (hsup x hx).1 (hsup x' hx').1 (hsup x hx).2 (hsup x' hx').2 ho hy hyo
noncomputable def regular (N : ℕ) (r : ℝ) : Finset R2d :=
  (Finset.range N).image fun k : ℕ => r • e (2 * π * k / N)
theorem nearRound_regular {N : ℕ} (hN : 32 ≤ N) {r : ℝ} (hr : 0 < r) :
    NearRound (regular N r) 0 r (r * (1 - Real.cos (π / N))) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN32 : (32 : ℝ) ≤ N := by exact_mod_cast hN
  have hpi := Real.pi_pos
  have hx0 : 0 ≤ π / N := by positivity
  have hx1 : π / N ≤ 1 / 10 := by
    rw [div_le_iff₀ hN0]
    linarith [Real.pi_lt_d2]
  have hcos : 1 - Real.cos (π / N) ≤ 1 / 100 := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := π / N)
    nlinarith
  have hnorm : ∀ x ∈ regular N r, ‖x‖ = r := by
    intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have hcard : (regular N r).card = N := by
    unfold regular
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    have hi' : i < N := Finset.mem_range.1 (Finset.mem_coe.1 hi)
    have hj' : j < N := Finset.mem_range.1 (Finset.mem_coe.1 hj)
    obtain ⟨m, hm⟩ := e_eq_iff.1 (smul_right_injective _ hr.ne' hij)
    have h1 : (i : ℝ) = j + m * N := by
      field_simp at hm
      linarith
    have h2 : (i : ℤ) = j + m * N := by exact_mod_cast h1
    have h3 : m = 0 := by
      rcases lt_trichotomy m 0 with h | h | h
      · nlinarith
      · exact h
      · nlinarith
    rw [h3] at h2
    omega
  refine ⟨?_, by rw [hcard]; omega, mul_nonneg hr.le (sub_nonneg.2 (Real.cos_le_one _)), by nlinarith, hr, ?_, ?_⟩
  · intro x hx
    have hsub : convexHull ℝ (regular N r : Set R2d) ⊆ Metric.closedBall 0 r :=
      convexHull_min (fun y hy => by rw [mem_closedBall_zero_iff, hnorm y hy]) (convex_closedBall _ _)
    apply inter_extremePoints_subset_extremePoints_of_subset hsub
    refine ⟨subset_convexHull ℝ _ hx, ?_⟩
    apply (strictConvex_closedBall ℝ (0 : R2d) r).sdiff_interior_subset_extremePoints
    rw [interior_closedBall _ hr.ne']
    exact ⟨by rw [mem_closedBall_zero_iff, hnorm x hx], by rw [mem_ball_zero_iff, hnorm x hx]; exact lt_irrefl _⟩
  · intro p hp
    rw [mem_closedBall_zero_iff] at hp
    by_contra hno
    obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (regular N r : Set R2d))
      ((regular N r).finite_toSet.isClosed_convexHull ℝ) hno
    set v := (InnerProductSpace.toDual ℝ R2d).symm f with hv
    have hfv : ∀ y, f y = inner ℝ v y := fun y => (InnerProductSpace.toDual_symm_apply).symm
    obtain ⟨φ, hφ⟩ : ∃ φ, v = ‖v‖ • e φ := by
      by_cases hv0 : v = 0
      · exact ⟨0, by rw [hv0, norm_zero, zero_smul]⟩
      · exact exists_polar hv0
    set k := round (φ * N / (2 * π)) with hk
    have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg k hNz)
    have hmN : m < N := by
      have := Int.emod_lt_of_pos k (show (0 : ℤ) < N by omega)
      omega
    have hkm : (k : ℝ) = m + N * (k / (N : ℤ) : ℤ) := by
      have := Int.emod_add_mul_ediv k N
      rw [hm] at this
      exact_mod_cast this.symm
    have hcorner : r • e (2 * π * k / N) ∈ regular N r := by
      refine Finset.mem_image.2 ⟨m, Finset.mem_range.2 hmN, ?_⟩
      show r • e (2 * π * m / N) = r • e (2 * π * k / N)
      apply congrArg (r • ·)
      apply e_eq_iff.2
      refine ⟨-(k / (N : ℤ)), ?_⟩
      rw [hkm]
      push_cast
      field_simp
      ring
    have hround : |φ - 2 * π * k / N| ≤ π / N := by
      have h3 := abs_sub_round (φ * N / (2 * π))
      rw [← hk] at h3
      have h4 : φ - 2 * π * k / N = 2 * π / N * (φ * N / (2 * π) - k) := by field_simp
      rw [h4, abs_mul, abs_of_pos (by positivity)]
      calc 2 * π / N * |φ * N / (2 * π) - k| ≤ 2 * π / N * (1 / 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = π / N := by ring
    have hcosle : Real.cos (π / N) ≤ Real.cos (φ - 2 * π * k / N) := by
      rw [← Real.cos_abs (φ - 2 * π * k / N)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_gt_three]) hround
    have h5 := h1 _ (subset_convexHull ℝ _ hcorner)
    have h6 : f (r • e (2 * π * k / N)) = ‖v‖ * (r * Real.cos (φ - 2 * π * k / N)) := by
      rw [hfv, inner_smul_right]
      conv_lhs => rw [hφ]
      rw [real_inner_smul_left, inner_e_e]
      ring
    have h7 : f p ≤ ‖v‖ * (r * Real.cos (π / N)) := by
      rw [hfv]
      refine (real_inner_le_norm v p).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      linarith
    have h8 : ‖v‖ * (r * Real.cos (π / N)) ≤ ‖v‖ * (r * Real.cos (φ - 2 * π * k / N)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcosle hr.le) (norm_nonneg _)
    linarith
  · intro x hx
    rw [dist_zero_right, hnorm x hx]
    linarith [mul_nonneg hr.le (sub_nonneg.2 (Real.cos_le_one (π / N)))]
end E99Hoop.SecOne
end

section -- E99Hoop.Cert.XStage
namespace E99Hoop.PairCert
def TabHolds (P : Par) (groups : List (List Wave)) (c : List (List (List Tr))) (A N I : ℕ → ℕ → ℕ → ℕ → ℤ) : Prop :=
  Shp groups c ∧ ∀ p < 5, ∀ i < waveNum groups p, ((c.getD p []).getD i []).length = P.nc ∧
    ∀ z < P.nc, TrHolds P (((c.getD p []).getD i []).getD z ⟨0, 0, 0⟩) (A p i z) (N p i z) (I p i z)
theorem addC_pack {P : Par} {groups : List (List Wave)} {c c' : List (List (List Tr))} {A N I A' N' I' : ℕ → ℕ → ℕ → ℕ → ℤ} (h : TabHolds P groups c A N I)
    (h' : TabHolds P groups c' A' N' I') :
    TabHolds P groups (addC c c') (fun p i z t => A p i z t + A' p i z t) (fun p i z t => N p i z t + N' p i z t) (fun p i z t => I p i z t + I' p i z t) := by
  obtain ⟨s1, h⟩ := h
  obtain ⟨s2, h'⟩ := h'
  obtain ⟨z1, z2⟩ := zip2 (groups := groups) (fun (u v : List Tr) => zipL addT u v) [] [] [] s1 s2
  refine ⟨z1, ?_⟩
  intro p hp i hi
  obtain ⟨l1, t1⟩ := h p hp i hi
  obtain ⟨l2, t2⟩ := h' p hp i hi
  have e : ((addC c c').getD p []).getD i [] = List.zipWith addT ((c.getD p []).getD i []) ((c'.getD p []).getD i []) := by
    rw [← zipL_eq]; exact z2 p hp i hi
  rw [e]
  refine ⟨by rw [List.length_zipWith, l1, l2, min_self], ?_⟩
  intro z hz
  rw [getD_zip' _ _ _ z (Tr.mk 0 0 0) (Tr.mk 0 0 0) (Tr.mk 0 0 0) (by omega) (by omega)]
  exact (t1 z hz).add (t2 z hz)
def eC (P : Par) (ed : Dig) (C : Corner) (p i j : ℕ) : ℤ × ℤ := ed C.e p i ((j + C.rot) % P.n)
theorem eC_bd {P : Par} (h : P.Good) {groups : List (List Wave)} {ed : Dig} {C : Corner} (hE : EBd P groups (ed C.e)) {p i : ℕ} (hp : p < 5) (hi : i < waveNum groups p) :
    ∀ j < P.n, 16 * |(eC P ed C p i j).1| ≤ 17 * 2 ^ P.se ∧ 16 * |(eC P ed C p i j).2| ≤ 17 * 2 ^ P.se :=
  fun _ _ => hE p hp i hi _ (Nat.mod_lt _ h.n_pos)
theorem cornerT_pack {P : Par} (h : P.Good) {groups : List (List Wave)} (hg : groups.length = 5) {T : Circ} {td ed : Dig} (hT : CircHolds P groups T td)
    (hB : CircBd P groups td) {Es : List (List (List (List Pr)))} {C : Corner} (hC : CornerFine P C) (hE : ETabHolds P groups (Es.getD C.e []) (ed C.e))
    (hEb : EBd P groups (ed C.e)) :
    TabHolds P groups (cornerT P.con (twice P.con T) groups Es C) (fun p i => dA P (Gint P td C p i) (eC P ed C p i)) (fun p i => dN P (Gint P td C p i) (eC P ed C p i))
      (fun p i => dI P (Gint P td C p i) (eC P ed C p i)) := by
  obtain ⟨s2, g2⟩ := cornerG_pack h hg hT hB hC
  have s1 : Shp groups (Es.getD C.e []) := ⟨hE.1, fun p hp => (hE.2 p hp).1⟩
  obtain ⟨z1, z2⟩ := zip2 (groups := groups) (fun (es : List Pr) (x : Pr) => prodC P.con x (turnE P.con C.rot es)) [] (Pr.mk 0 0) [] s1 s2
  have e0 : cornerT P.con (twice P.con T) groups Es C = zipL (fun (e : List (List Pr)) (g : List Pr) => zipL (fun (es : List Pr) (x : Pr) =>
      prodC P.con x (turnE P.con C.rot es)) e g) (Es.getD C.e []) (cornerG P.con (twice P.con T) groups C) := by rw [← nthL_eq]; rfl
  rw [e0]
  refine ⟨z1, ?_⟩
  intro p hp i hi
  rw [z2 p hp i hi]
  obtain ⟨t1, t2⟩ := turnE_pack h (e := ed C.e p i) ((hE.2 p hp).2 i hi) (hEb p hp i hi) hC.rot
  exact prodC_pack h (g := Gint P td C p i) (e := eC P ed C p i) (fun j _ => gint_one h hB hC hp hi j) (g2 p hp i hi) t1 t2
theorem xStage_packs (P : Par) (groups : List (List Wave)) (T : Circ) (td : Dig) (Es : List (List (List (List Pr)))) (ed : Dig) (a : ℕ) (offs : List Off) (s : Shape)
    (h : P.Good) (hg : groups.length = 5) (hT : CircHolds P groups T td) (hB : CircBd P groups td) (hl : Es.length = offs.length)
    (hE : ∀ e < Es.length, ETabHolds P groups (Es.getD e []) (ed e) ∧ EBd P groups (ed e)) (hs : ShapeFits P a offs s) :
    (∀ C ∈ corners P.con a s, CornerGood P C) ∧ XTabHolds P groups (prods P T groups Es a s) (Xint P td ed (corners P.con a s)) := by
  obtain ⟨C0, C1, C2, eC3, hC⟩ := corners_fine h a offs s hs
  refine ⟨fun C hm => (hC C hm).1.toCornerGood, ?_⟩
  have ep : prods P T groups Es a s = addC (cornerT P.con (twice P.con T) groups Es C0) (addC (cornerT P.con (twice P.con T) groups Es C1)
      (cornerT P.con (twice P.con T) groups Es C2)) := by
    unfold prods
    rw [eC3]
    rfl
  rw [ep, eC3]
  rw [eC3] at hC
  obtain ⟨c0, i0⟩ := hC C0 (by simp)
  obtain ⟨c1, i1⟩ := hC C1 (by simp)
  obtain ⟨c2, i2⟩ := hC C2 (by simp)
  obtain ⟨t0, b0⟩ := hE C0.e (by omega)
  obtain ⟨t1, b1⟩ := hE C1.e (by omega)
  obtain ⟨t2, b2⟩ := hE C2.e (by omega)
  obtain ⟨s1, k⟩ := addC_pack (cornerT_pack h hg hT hB c0 t0 b0) (addC_pack (cornerT_pack h hg hT hB c1 t1 b1) (cornerT_pack h hg hT hB c2 t2 b2))
  refine ⟨s1.1, ?_⟩
  intro p hp
  refine ⟨s1.2 p hp, ?_⟩
  intro i hi
  obtain ⟨l1, k⟩ := k p hp i hi
  refine ⟨l1, ?_⟩
  intro z hz
  have cc := h.c_hi
  have d0 := d_bd (e := eC P ed C0 p i) (fun j _ => gint_one h hB c0 hp hi j) (eC_bd h b0 hp hi) hz
  have d1 := d_bd (e := eC P ed C1 p i) (fun j _ => gint_one h hB c1 hp hi j) (eC_bd h b1 hp hi) hz
  have d2 := d_bd (e := eC P ed C2 p i) (fun j _ => gint_one h hB c2 hp hi j) (eC_bd h b2 hp hi) hz
  obtain ⟨r1, r2⟩ := cutX_pack h (k z hz) (by
    intro t
    have x0 := d0 t
    have x1 := d1 t
    have x2 := d2 t
    dsimp only
    generalize dA P (Gint P td C0 p i) (eC P ed C0 p i) z t = A0 at *
    generalize dA P (Gint P td C1 p i) (eC P ed C1 p i) z t = A1 at *
    generalize dA P (Gint P td C2 p i) (eC P ed C2 p i) z t = A2 at *
    generalize dN P (Gint P td C0 p i) (eC P ed C0 p i) z t = N0 at *
    generalize dN P (Gint P td C1 p i) (eC P ed C1 p i) z t = N1 at *
    generalize dN P (Gint P td C2 p i) (eC P ed C2 p i) z t = N2 at *
    generalize dI P (Gint P td C0 p i) (eC P ed C0 p i) z t = I0 at *
    generalize dI P (Gint P td C1 p i) (eC P ed C1 p i) z t = I1 at *
    generalize dI P (Gint P td C2 p i) (eC P ed C2 p i) z t = I2 at *
    have e1 : A0 + (A1 + A2) - (N0 + (N1 + N2)) = (A0 - N0) + ((A1 - N1) + (A2 - N2)) := by ring
    have v1 := abs_add_le (A0 - N0) ((A1 - N1) + (A2 - N2))
    have v2 := abs_add_le (A1 - N1) (A2 - N2)
    have v3 := abs_add_le I0 (I1 + I2)
    have v4 := abs_add_le I1 I2
    rw [e1]
    constructor <;> linarith [x0.1, x0.2, x1.1, x1.2, x2.1, x2.2])
  refine ⟨r1.congr ?_, r2.congr ?_⟩
  · intro l hl'
    simp only [dA, dN, pr_diag cc hl', Xint, eC, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    congr 2
    ring
  · intro l hl'
    simp only [dI, pr_diag cc hl', Xint, eC, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    congr 2
    ring
def XStage9 : Prop :=
  ∀ (P : Par) (groups : List (List Wave)) (T : Circ) (td : Dig) (Es : List (List (List (List Pr)))) (ed : Dig) (a : ℕ) (offs : List Off) (s : Shape),
    P.Good → groups.length = 5 → (∀ g ∈ groups, g.length ≤ 9) → CircHolds P groups T td → CircBd P groups td → Es.length = offs.length →
    (∀ e < Es.length, ETabHolds P groups (Es.getD e []) (ed e) ∧ EBd P groups (ed e)) → ShapeFits P a offs s →
    (∀ C ∈ corners P.con a s, CornerGood P C) ∧ XTabHolds P groups (prods P T groups Es a s) (Xint P td ed (corners P.con a s)) ∧
      XBd P groups (Xint P td ed (corners P.con a s))
theorem xStage9 : XStage9 := by
  intro P groups T td Es ed a offs s h hg h9 hT hB hl hE hs
  obtain ⟨k1, k2⟩ := xStage_packs P groups T td Es ed a offs s h hg hT hB hl hE hs
  refine ⟨k1, k2, ?_⟩
  obtain ⟨C0, C1, C2, eC3, hC⟩ := corners_fine h a offs s hs
  rw [eC3] at hC ⊢
  refine xBd_of h hB ?_ C0 C1 C2 fun C hm => ⟨(hC C hm).1, (hE C.e (by rw [hl]; exact (hC C hm).2)).2⟩
  intro p hp
  unfold waveNum
  rw [List.getD_eq_getElem _ _ (by rw [hg]; exact hp)]
  exact h9 _ (List.getElem_mem _)
end E99Hoop.PairCert
end

section -- E99Hoop.Sound.BoundsGrid
open scoped EuclideanGeometry
open Real E99Hoop.PairCert
namespace E99Hoop.Sound.Bounds
noncomputable section
def wsum (g : IntWave → ℝ) (T : List IntWave) (j : ℕ) (t : ℝ) : ℝ := (T.map fun r : IntWave => g r * ‖iteratedDeriv j (wt r.toCoef) t‖).sum
theorem wsum_cons (g : IntWave → ℝ) (r : IntWave) (T : List IntWave) (j : ℕ) (t : ℝ) :
    wsum g (r :: T) j t = g r * ‖iteratedDeriv j (wt r.toCoef) t‖ + wsum g T j t := by simp [wsum]
theorem wsum_le_wsum {g h : IntWave → ℝ} {T : List IntWave} (c : ℝ) (hgh : ∀ r ∈ T, g r ≤ c * h r) (j : ℕ) (t : ℝ) :
    wsum g T j t ≤ c * wsum h T j t := by
  induction T with
  | nil => simp [wsum]
  | cons r T ih =>
    rw [wsum_cons, wsum_cons]
    have h1 := mul_le_mul_of_nonneg_right (hgh r (by simp)) (norm_nonneg (iteratedDeriv j (wt r.toCoef) t))
    have h2 := ih fun r' hr' => hgh r' (by simp [hr'])
    linarith
theorem touch (g : IntWave → ℝ) (T : List IntWave) (hg : ∀ r ∈ T, 0 ≤ g r) (j : ℕ) (x : ℝ) : ∃ G G1 G2 : ℝ → ℝ, (∀ I : Set ℝ, Path2 I G G1 G2) ∧
    G x = wsum g T j x ∧ (∀ t : ℝ, G t ≤ wsum g T j t) ∧ ∀ t : ℝ, -wsum g T (j + 2) t ≤ G2 t := by
  induction T with
  | nil => exact ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => Path2.const 0, by simp [wsum], by simp [wsum], by simp [wsum]⟩
  | cons r T ih =>
    obtain ⟨G, G1, G2, h1, h2, h3, h4⟩ := ih fun r' hr' => hg r' (by simp [hr'])
    have hr := hg r (by simp)
    obtain ⟨u, hu, hux⟩ : ∃ u : ℂ, ‖u‖ ≤ 1 ∧ (u * iteratedDeriv j (wt r.toCoef) x).re = ‖iteratedDeriv j (wt r.toCoef) x‖ := by
      generalize iteratedDeriv j (wt r.toCoef) x = z
      by_cases hz : z = 0
      · exact ⟨0, by simp, by simp [hz]⟩
      · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
        refine ⟨(starRingEnd ℂ) z / (‖z‖ : ℂ), ?_, ?_⟩
        · rw [norm_div, Complex.norm_conj, Complex.norm_real, norm_norm, div_self hn]
        · rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_div, Complex.ofReal_re]
          field_simp
    have hb : ∀ (i : ℕ) (t : ℝ), |(u * iteratedDeriv i (wt r.toCoef) t).re| ≤ ‖iteratedDeriv i (wt r.toCoef) t‖ := fun i t => by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hu
    have hd : ∀ (i : ℕ) (t : ℝ), HasDerivAt (fun t : ℝ => g r * (u * iteratedDeriv i (wt r.toCoef) t).re)
        (g r * (u * iteratedDeriv (i + 1) (wt r.toCoef) t).re) t := fun i t =>
      (hasDerivAt_re ((hasDerivAt_wt r.toCoef i t).const_mul u)).const_mul (g r)
    refine ⟨fun t => g r * (u * iteratedDeriv j (wt r.toCoef) t).re + G t, fun t => g r * (u * iteratedDeriv (j + 1) (wt r.toCoef) t).re + G1 t,
      fun t => g r * (u * iteratedDeriv (j + 2) (wt r.toCoef) t).re + G2 t, fun I => ?_, ?_, fun t => ?_, fun t => ?_⟩
    · exact Path2.add ⟨fun s _ => hd j s, fun s _ => hd (j + 1) s⟩ (h1 I)
    · simp only [wsum_cons, hux, h2]
    · rw [wsum_cons]
      exact add_le_add (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb j t)) hr) (h3 t)
    · rw [wsum_cons, neg_add]
      refine add_le_add ?_ (h4 t)
      have h5 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hb (j + 2) t)) hr
      linarith
theorem wsum_between {g : IntWave → ℝ} {T : List IntWave} (hg : ∀ r ∈ T, 0 ≤ g r) {j : ℕ} {M K a b x : ℝ} (hM : ∀ t : ℝ, wsum g T (j + 2) t ≤ M)
    (hab : a < b) (ha : wsum g T j a ≤ K) (hb : wsum g T j b ≤ K) (h0 : a ≤ x) (h1 : x ≤ b) : wsum g T j x ≤ K + (b - a) ^ 2 / 8 * M := by
  obtain ⟨G, G1, G2, k1, k2, k3, k4⟩ := touch g T hg j x
  have hM0 : 0 ≤ M := le_trans (List.sum_nonneg fun y hy => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
    exact mul_nonneg (hg r hr) (norm_nonneg _)) (hM 0)
  have hc : ContinuousOn G (Set.Icc a b) := fun s _ => ((k1 Set.univ).d1 s trivial).continuousAt.continuousWithinAt
  have h2 := (k1 (Set.Ioo a b)).le_interp hab hc (M := M) (fun s _ => (neg_le_neg (hM s)).trans (k4 s)) x h0 h1
  have h3 : ((b - x) * G a + (x - a) * G b) / (b - a) ≤ K := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [(k3 a).trans ha, (k3 b).trans hb]
  have h4 : (x - a) * (b - x) ≤ (b - a) ^ 2 / 4 := by nlinarith [sq_nonneg ((x - a) - (b - x))]
  rw [← k2]
  nlinarith
theorem norm_iter_add_pi (w : WaveCoef) (j : ℕ) (t : ℝ) : ‖iteratedDeriv j (wt w) (t + π)‖ = ‖iteratedDeriv j (wt w) t‖ := by
  have h1 : (fun x : ℝ => wt w (x + π)) = fun x : ℝ => -wt w x := by
    funext x
    have : e (x + π) = -e x := by apply ext2 <;> simp
    rw [wt, wt, this, WaveCoef.W_neg]
  have h2 := congrFun (iteratedDeriv_comp_add_const j (wt w) π) t
  rw [h1, iteratedDeriv_fun_neg] at h2
  rw [← h2, norm_neg]
theorem wsum_periodic (g : IntWave → ℝ) (T : List IntWave) (j : ℕ) : Function.Periodic (wsum g T j) π := by
  intro t
  simp only [wsum, norm_iter_add_pi]
set_option maxRecDepth 20000 in
theorem dotJ_ge {N : Node} {t : ℝ} (hN : NodeAp N t) (hs0 : 3022314549036572936766 ≤ N.z3.im.natAbs) {g : IntWave → ℝ} (W : IntWave → ℕ) (j : ℕ)
    (hj : j ≤ 4) (T : List IntWave) (hT : ∀ r ∈ T, RowOK r) (hP : ∀ r ∈ T, PolSize r.toCoef t) (hW : ∀ r ∈ T, g r * 2 ^ 24 ≤ (W r : ℝ)) :
    wsum g T j t * 2 ^ 64 ≤ (dotJ j (T.map W) (T.map (waveJ N)) : ℝ) := by
  induction T with
  | nil => simp [wsum, dotJ]
  | cons r T ih =>
    have h1 := ih (fun r' h => hT r' (by simp [h])) (fun r' h => hP r' (by simp [h])) fun r' h => hW r' (by simp [h])
    have h2 := waveJ_le hN hs0 (hT r (by simp)) (hP r (by simp)) j hj
    have h3 := hW r (by simp)
    have e1 : dotJ j ((r :: T).map W) ((r :: T).map (waveJ N)) = W r * (waveJ N r).get j + dotJ j (T.map W) (T.map (waveJ N)) := rfl
    rw [e1, wsum_cons]
    push_cast
    have h4 := mul_le_mul h3 h2 (by positivity) (Nat.cast_nonneg _)
    nlinarith
def chain : List (ℤ × ℕ) → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => decide (a.1 < b.1 ∧ b.1 - a.1 ≤ a.2 ∧ b.1 - a.1 ≤ b.2) && chain (b :: l)
theorem chain_cover (l : List (ℤ × ℕ)) (a : ℤ × ℕ) (h : chain (a :: l) = true) (x : ℝ) (h0 : (a.1 : ℝ) ≤ x)
    (h1 : x ≤ (((a :: l).getLast (by simp)).1 : ℝ)) (hl : l ≠ []) :
    ∃ u ∈ a :: l, ∃ v ∈ a :: l, (u.1 : ℝ) ≤ x ∧ x ≤ (v.1 : ℝ) ∧ u.1 < v.1 ∧ v.1 - u.1 ≤ u.2 ∧ v.1 - u.1 ≤ v.2 := by
  induction l generalizing a with
  | nil => exact absurd rfl hl
  | cons b l ih =>
    rw [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases le_total x (b.1 : ℝ) with hx | hx
    · exact ⟨a, by simp, b, by simp, h0, hx, h.1.1, h.1.2.1, h.1.2.2⟩
    · rcases eq_or_ne l [] with rfl | hl'
      · simp only [List.getLast_cons_cons, List.getLast_singleton] at h1
        exact ⟨a, by simp, b, by simp, h0, h1, h.1.1, h.1.2.1, h.1.2.2⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := ih b h.2 hx (by rwa [List.getLast_cons_cons] at h1) hl'
        exact ⟨u, List.mem_cons_of_mem _ hu, v, List.mem_cons_of_mem _ hv, huv⟩
def spans (ns : List (ℤ × ℕ)) : Prop :=
  chain ns = true ∧ ∃ a b l, ns = a :: b :: l ∧ a.1 ≤ 0 ∧ 3294199 ≤ ((a :: b :: l).getLast (by simp)).1 ∧ -100000 ≤ a.1 ∧
    ∀ n ∈ ns, |n.1| ≤ 4000000
theorem grid {T : List IntWave} {keys : List Key} {ns : List (ℤ × ℕ)} (hns : spans ns) (hok : ∀ n ∈ ns, nodeOK T keys n = true)
    (hT : ∀ r ∈ T, RowOK r) (hP : ∀ r ∈ T, ∀ t : ℝ, PolSize r.toCoef t) {g : IntWave → ℝ} (hg : ∀ r ∈ T, 0 ≤ g r) (W : IntWave → ℕ)
    (hW : ∀ r ∈ T, g r * 2 ^ 24 ≤ (W r : ℝ)) {κ : Key} (hκ : κ ∈ keys) (hj : κ.j ≤ 4) (hκW : κ.W = T.map W) {M : ℝ} (hM' : M * 2 ^ 21 ≤ (κ.M : ℝ))
    (hM : ∀ t : ℝ, wsum g T (κ.j + 2) t ≤ M) (t : ℝ) : wsum g T κ.j t * 2 ^ 64 ≤ (κ.C : ℝ) := by
  have hnode : ∀ n ∈ ns, wsum g T κ.j ((n.1 : ℝ) / 2 ^ 20) * 2 ^ 64 + (n.2 : ℝ) ^ 2 * κ.M ≤ κ.C := by
    intro n hn
    have h1 := hok n hn
    simp only [nodeOK, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq] at h1
    obtain ⟨h2, h3⟩ := h1
    have h4 := h3 κ hκ
    have hb : |((n.1 : ℤ) : ℝ) / 2 ^ 20| ≤ 39 / 10 := by
      obtain ⟨-, -, -, -, -, -, -, -, h5⟩ := hns
      have h6 : |((n.1 : ℤ) : ℝ)| ≤ 4000000 := by exact_mod_cast h5 n hn
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 20), div_le_iff₀ (by positivity)]
      exact h6.trans (by norm_num)
    have h7 := dotJ_ge (mkNode_ap n.1 hb) h2 W κ.j hj T hT (fun r hr => hP r hr _) hW
    rw [hκW] at h4
    have h8 : ((dotJ κ.j (T.map W) (T.map (waveJ (mkNode n.1))) : ℕ) : ℝ) + (n.2 : ℝ) * n.2 * κ.M ≤ κ.C := by exact_mod_cast h4
    nlinarith
  obtain ⟨hch, a, b, l, rfl, ha, hlast, -, -⟩ := hns
  obtain ⟨y, hy, hty⟩ := (wsum_periodic g T κ.j).exists_mem_Ico₀ Real.pi_pos t
  rw [hty]
  have hpi : π * 2 ^ 20 ≤ 3294199 := by
    have h := Real.pi_lt_d20
    norm_num at h ⊢
    linarith
  have hy0 : ((a.1 : ℤ) : ℝ) ≤ y * 2 ^ 20 := by
    have h1 : ((a.1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast ha
    have h2 : 0 ≤ y * 2 ^ 20 := mul_nonneg hy.1 (by positivity)
    linarith
  have hy1 : y * 2 ^ 20 ≤ ((((a :: b :: l).getLast (by simp)).1 : ℤ) : ℝ) := by
    have h1 : (3294199 : ℝ) ≤ ((((a :: b :: l).getLast (by simp)).1 : ℤ) : ℝ) := by exact_mod_cast hlast
    have h2 : y * 2 ^ 20 ≤ π * 2 ^ 20 := mul_le_mul_of_nonneg_right hy.2.le (by positivity)
    exact h2.trans (hpi.trans h1)
  obtain ⟨u, hu, v, hv, hux, hxv, huv, h1, h2⟩ := chain_cover (b :: l) a hch (y * 2 ^ 20) hy0 hy1 (by simp)
  have ku := hnode u hu
  have kv := hnode v hv
  have hM0 : (0 : ℝ) ≤ κ.M := Nat.cast_nonneg _
  set d : ℝ := (v.1 : ℝ) - u.1 with hd
  have hd0 : 0 < d := by
    have : (u.1 : ℝ) < v.1 := by exact_mod_cast huv
    rw [hd]; linarith
  have hdu : d ≤ u.2 := by rw [hd]; exact_mod_cast h1
  have hdv : d ≤ v.2 := by rw [hd]; exact_mod_cast h2
  have ku' : wsum g T κ.j ((u.1 : ℝ) / 2 ^ 20) ≤ (κ.C - d ^ 2 * κ.M) / 2 ^ 64 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd0.le hdu 2) hM0
    linarith
  have kv' : wsum g T κ.j ((v.1 : ℝ) / 2 ^ 20) ≤ (κ.C - d ^ 2 * κ.M) / 2 ^ 64 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd0.le hdv 2) hM0
    linarith
  have h20 : (0 : ℝ) < 2 ^ 20 := by positivity
  have h3 := wsum_between hg hM (a := (u.1 : ℝ) / 2 ^ 20) (b := (v.1 : ℝ) / 2 ^ 20) (x := y)
    (by rw [div_lt_div_iff_of_pos_right h20]; linarith) ku' kv' (by rw [div_le_iff₀ h20]; exact hux) (by rw [le_div_iff₀ h20]; exact hxv)
  have h4 : ((v.1 : ℝ) / 2 ^ 20 - (u.1 : ℝ) / 2 ^ 20) ^ 2 / 8 * M = d ^ 2 * (M * 2 ^ 21) / 2 ^ 64 := by
    rw [← sub_div, ← hd]
    ring
  rw [h4] at h3
  have h5 : d ^ 2 * (M * 2 ^ 21) ≤ d ^ 2 * κ.M := mul_le_mul_of_nonneg_left hM' (sq_nonneg _)
  have h6 : wsum g T κ.j y ≤ κ.C / 2 ^ 64 := by
    refine h3.trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rwa [le_div_iff₀ (by positivity)] at h6
end
end E99Hoop.Sound.Bounds
end

section -- E99Hoop.Sound.LineAWalk
open scoped EuclideanGeometry
open Real E99Hoop.PairCert
namespace E99Hoop.Sound.LineAH
noncomputable section
def LongSide (ws : List WaveCoef) (C : StepConst) : Prop :=
  ∀ (m : R2d) (t : ℝ) {I : Set ℝ}, IsOpen I → ∀ {c c1 c2 : ℝ → ℝ}, Path2 I c c1 c2 → (∀ s ∈ I, 1 / 2 ≤ c s) → (∀ s ∈ I, c s < 1) →
    ∃ F1 F2 : ℝ → ℝ, Path2 I (fun s : ℝ => sideVal ws m t (Real.arccos (c s))) F1 F2 ∧
      ∀ s ∈ I, ∀ c₀ P Q : ℝ, c s ≤ c₀ → |c1 s| ≤ P → |c2 s| ≤ Q → |F2 s| ≤ longCost C c₀ P Q
def sumA (ws : List WaveCoef) (m₃ : R2d) (ψ b₁ b₂ a : ℝ) : ℝ :=
  sideVal ws m₃ (ψ + π / 2) (Real.arccos (cL (b₁ + b₂) a)) +
    sideVal ws (m₃ + (-1 * cS b₂ a) • e (ψ + 3 * π / 2 + b₁ + 1 * a)) (ψ + 3 * π / 2 - b₂ + -1 * a) (Real.arccos (cS b₁ a)) +
    sideVal ws (m₃ + (1 * cS b₁ a) • e (ψ + 3 * π / 2 - b₂ + -1 * a)) (ψ + 3 * π / 2 + b₁ + 1 * a) (Real.arccos (cS b₂ a)) -
    (2 * (cS b₁ a * cS b₂ a * Real.sin (b₁ + b₂ + 2 * a)) - √3 / 4)
theorem shape {a b₁ b₂ : ℝ} (h0 : π / 6 ≤ a) (h1 : 0 ≤ b₁) (h2 : 0 ≤ b₂) (h3 : 3 * a + (b₁ + b₂) ≤ π) :
    AngleShape a (a + b₁) (a + b₂) (π - (a + b₁) - (a + b₂)) :=
  ⟨h0, by linarith, by linarith, by linarith, by ring⟩
theorem sin_third (a b₁ b₂ : ℝ) : Real.sin (π - (a + b₁) - (a + b₂)) = Real.sin (2 * a + (b₁ + b₂)) := by
  rw [← Real.sin_pi_sub]
  congr 1
  ring
theorem sumA_eq (ws : List WaveCoef) (m₃ : R2d) (ψ : ℝ) {a b₁ b₂ : ℝ} (h0 : π / 6 ≤ a) (h1 : 0 ≤ b₁) (h2 : 0 ≤ b₂)
    (h3 : 3 * a + (b₁ + b₂) ≤ π) :
    circSum (tablePhi ws) (m₃ - (circR a * Real.cos (π - (a + b₁) - (a + b₂))) • e ψ) (ψ - (π - (a + b₁) - (a + b₂))) a (a + b₁)
      (π - (a + b₁) - (a + b₂)) - excess a (a + b₁) (a + b₂) = sumA ws m₃ ψ b₁ b₂ a := by
  have hs := shape h0 h1 h2 h3
  obtain ⟨-, p, -⟩ := hs.basic
  have p0 : 0 < Real.sin a := by linarith
  obtain ⟨⟨u1, u2⟩, ⟨v1, v2⟩, w1, w2⟩ := hs.side
  have e3 : circR a * Real.sin (π - (a + b₁) - (a + b₂)) = cL (b₁ + b₂) a := by rw [cL_eq _ p0, sin_third]
  rw [e3] at w1 w2
  obtain ⟨-, -, x1, y1⟩ := arccos_side u1 u2
  obtain ⟨-, -, x2, y2⟩ := arccos_side v1 v2
  obtain ⟨-, -, x3, y3⟩ := arccos_side w1 w2
  rw [circSum_sides ws _ _ a hs.2.2.2.2 x1 x2 x3 y1 y2 (y3.trans e3.symm), sumA]
  have k3 : m₃ - (circR a * Real.cos (π - (a + b₁) - (a + b₂))) • e ψ + (circR a * Real.cos (π - (a + b₁) - (a + b₂))) •
      e (ψ - (π - (a + b₁) - (a + b₂)) + (π - (a + b₁) - (a + b₂))) = m₃ := by
    rw [sub_add_cancel, sub_add_cancel]
  have t3 : ψ - (π - (a + b₁) - (a + b₂)) + (π - (a + b₁) - (a + b₂)) + π / 2 = ψ + π / 2 := by ring
  have t1 : ψ - (π - (a + b₁) - (a + b₂)) + 2 * (π - (a + b₁) - (a + b₂)) + (a + b₁) + π / 2 = ψ + 3 * π / 2 - b₂ + -1 * a := by ring
  have t2 : ψ - (π - (a + b₁) - (a + b₂)) + 2 * (π - (a + b₁) - (a + b₂)) + 2 * (a + b₁) + (a + b₂) + π / 2 =
      ψ + 3 * π / 2 + b₁ + 1 * a := by ring
  have c3 : Real.cos (π - (a + b₁) - (a + b₂)) = Real.sin (a + b₁) * Real.sin (a + b₂) - Real.cos (a + b₁) * Real.cos (a + b₂) := by
    rw [show π - (a + b₁) - (a + b₂) = π - ((a + b₁) + (a + b₂)) by ring, Real.cos_pi_sub, Real.cos_add]
    ring
  have d1 : ψ - (π - (a + b₁) - (a + b₂)) + 2 * (π - (a + b₁) - (a + b₂)) + (a + b₁) = ψ + (π - (a + b₂)) := by ring
  have d2 : ψ - (π - (a + b₁) - (a + b₂)) + 2 * (π - (a + b₁) - (a + b₂)) + 2 * (a + b₁) + (a + b₂) = ψ + (a + b₁ + π) := by ring
  have g1 : ψ + 3 * π / 2 + b₁ + 1 * a = ψ + (a + b₁ + π + π / 2) := by ring
  have g2 : ψ + 3 * π / 2 - b₂ + -1 * a = ψ + (π - (a + b₂) + π / 2) := by ring
  have k1 : m₃ - (circR a * Real.cos (π - (a + b₁) - (a + b₂))) • e ψ + (circR a * Real.cos (a + b₁)) •
      e (ψ - (π - (a + b₁) - (a + b₂)) + 2 * (π - (a + b₁) - (a + b₂)) + (a + b₁)) =
      m₃ + (-1 * cS b₂ a) • e (ψ + 3 * π / 2 + b₁ + 1 * a) := by
    rw [d1, g1, c3, cS]
    apply ext2
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_add ψ, Real.cos_pi_sub, Real.sin_pi_sub,
        Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_add_pi, Real.sin_add_pi]
      ring
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_add ψ, Real.cos_pi_sub, Real.sin_pi_sub,
        Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_add_pi, Real.sin_add_pi]
      ring
  have k2 : m₃ - (circR a * Real.cos (π - (a + b₁) - (a + b₂))) • e ψ + (circR a * Real.cos (a + b₂)) •
      e (ψ - (π - (a + b₁) - (a + b₂)) + 2 * (π - (a + b₁) - (a + b₂)) + 2 * (a + b₁) + (a + b₂)) =
      m₃ + (1 * cS b₁ a) • e (ψ + 3 * π / 2 - b₂ + -1 * a) := by
    rw [d2, g2, c3, cS]
    apply ext2
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_add ψ, Real.cos_pi_sub, Real.sin_pi_sub,
        Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_add_pi, Real.sin_add_pi]
      ring
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_add ψ, Real.cos_pi_sub, Real.sin_pi_sub,
        Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_add_pi, Real.sin_add_pi]
      ring
  rw [k1, k2, k3, t1, t2, t3, excess, sin_third, show b₁ + b₂ + 2 * a = 2 * a + (b₁ + b₂) by ring]
  simp only [cS]
  ring
theorem sumA_cont (ws : List WaveCoef) (m₃ : R2d) (ψ b₁ b₂ : ℝ) {J' : Set ℝ} (hJ : ∀ a ∈ J', 0 < Real.sin a) :
    ContinuousOn (sumA ws m₃ ψ b₁ b₂) J' := by
  have hS : ∀ b : ℝ, ContinuousOn (cS b) J' := fun b a ha => ((cS_path b hJ).d1 a ha).continuousAt.continuousWithinAt
  have hL : ContinuousOn (cL (b₁ + b₂)) J' := fun a ha => ((cL_path (b₁ + b₂) hJ).d1 a ha).continuousAt.continuousWithinAt
  have hl : ∀ x y : ℝ, ContinuousOn (fun a : ℝ => x + y * a) J' := fun x y => by fun_prop
  have he : ∀ x y : ℝ, ContinuousOn (fun a : ℝ => e (x + y * a)) J' := fun x y => continuous_e'.comp_continuousOn (hl x y)
  have hm : ∀ r b x y : ℝ, ContinuousOn (fun a : ℝ => m₃ + (r * cS b a) • e (x + y * a)) J' := fun r b x y =>
    continuousOn_const.add ((continuousOn_const.mul (hS b)).smul (he x y))
  have hv := continuous_sideVal ws
  have k3 := hv.comp_continuousOn ((continuousOn_const (c := m₃)).prodMk
    ((continuousOn_const (c := ψ + π / 2)).prodMk (Real.continuous_arccos.comp_continuousOn hL)))
  have k1 := hv.comp_continuousOn ((hm (-1) b₂ (ψ + 3 * π / 2 + b₁) 1).prodMk
    ((hl (ψ + 3 * π / 2 - b₂) (-1)).prodMk (Real.continuous_arccos.comp_continuousOn (hS b₁))))
  have k2 := hv.comp_continuousOn ((hm 1 b₁ (ψ + 3 * π / 2 - b₂) (-1)).prodMk
    ((hl (ψ + 3 * π / 2 + b₁) 1).prodMk (Real.continuous_arccos.comp_continuousOn (hS b₂))))
  have kx : ContinuousOn (fun a : ℝ => 2 * (cS b₁ a * cS b₂ a * Real.sin (b₁ + b₂ + 2 * a)) - √3 / 4) J' :=
    (continuousOn_const.mul (((hS b₁).mul (hS b₂)).mul (Real.continuous_sin.comp_continuousOn (hl _ _)))).sub continuousOn_const
  exact ((k3.add k1).add k2).sub kx
theorem sumA_path {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (hL : LongSide ws C) (m₃ : R2d) (ψ : ℝ)
    {α₀ α₁ b₁ b₂ u v s₀ s₁ : ℝ} (h0 : π / 6 ≤ α₀) (hb₁ : 0 ≤ b₁) (hu : b₁ ≤ u) (hb₂ : 0 ≤ b₂) (hv : b₂ ≤ v) (hs : 0 ≤ s₀)
    (hs0 : s₀ ≤ b₁ + b₂) (hs1 : b₁ + b₂ ≤ s₁) (hau : α₀ + u < π / 2) (hav : α₀ + v < π / 2) (h3 : 3 * α₁ + s₁ ≤ π) :
    ∃ F1 F2 : ℝ → ℝ, Path2 (Set.Ioo α₀ α₁) (sumA ws m₃ ψ b₁ b₂) F1 F2 ∧ ∀ a ∈ Set.Ioo α₀ α₁, -boundA C α₀ α₁ u v s₀ s₁ ≤ F2 a := by
  have hpi := Real.pi_pos
  have i1 : ∀ a ∈ Set.Ioo α₀ α₁, a ≤ π / 3 := fun a ha => by linarith [ha.2]
  have hI : ∀ a ∈ Set.Ioo α₀ α₁, 0 < Real.sin a := fun a ha => (base h0 ha.1.le (i1 a ha)).1
  rcases (Set.Ioo α₀ α₁).eq_empty_or_nonempty with hE | ⟨x, hx⟩
  · rw [hE]
    exact ⟨fun _ => 0, fun _ => 0, ⟨fun s hs => absurd hs (Set.notMem_empty s), fun s hs => absurd hs (Set.notMem_empty s)⟩,
      fun s hs => absurd hs (Set.notMem_empty s)⟩
  have p1 := cS_path b₁ hI
  have p2 := cS_path b₂ hI
  have c1 := fun a (ha : a ∈ Set.Ioo α₀ α₁) => cS_le h0 ha.1.le (i1 a ha) hb₁ hu hau
  have c2 := fun a (ha : a ∈ Set.Ioo α₀ α₁) => cS_le h0 ha.1.le (i1 a ha) hb₂ hv hav
  have q1 := fun a (ha : a ∈ Set.Ioo α₀ α₁) => cH_le h0 ha.1.le (i1 a ha) hb₁ hu hau
  have q2 := fun a (ha : a ∈ Set.Ioo α₀ α₁) => cH_le h0 ha.1.le (i1 a ha) hb₂ hv hav
  have r1 := fun a (ha : a ∈ Set.Ioo α₀ α₁) => cK_le h0 ha.1.le (i1 a ha) hb₁ hu hau
  have r2 := fun a (ha : a ∈ Set.Ioo α₀ α₁) => cK_le h0 ha.1.le (i1 a ha) hb₂ hv hav
  have l1 := cS_lt h0 hx.1.le (i1 x hx) hb₁ hu hau
  have l2 := cS_lt h0 hx.1.le (i1 x hx) hb₂ hv hav
  have n1 : ∀ a ∈ Set.Ioo α₀ α₁, |-cH b₁ a| ≤ 2 * circR α₀ ^ 2 * Real.sin u := fun a ha => by
    rw [abs_neg, abs_of_nonneg (q1 a ha).1]
    exact (q1 a ha).2
  have n2 : ∀ a ∈ Set.Ioo α₀ α₁, |-cH b₂ a| ≤ 2 * circR α₀ ^ 2 * Real.sin v := fun a ha => by
    rw [abs_neg, abs_of_nonneg (q2 a ha).1]
    exact (q2 a ha).2
  obtain ⟨F1, F2, hF, bF⟩ := short_side hC m₃ (ρ := -1) (σ := -1) (τ := 1) (by norm_num) (by norm_num) (by norm_num)
    (ψ + 3 * π / 2 - b₂) (ψ + 3 * π / 2 + b₁) p1 p2 l1 c1 n1 r1 c2 n2 r2
  obtain ⟨G1, G2, hG, bG⟩ := short_side hC m₃ (ρ := 1) (σ := 1) (τ := -1) (by norm_num) (by norm_num) (by norm_num)
    (ψ + 3 * π / 2 + b₁) (ψ + 3 * π / 2 - b₂) p2 p1 l2 c2 n2 r2 c1 n1 r1
  have hside : ∀ a ∈ Set.Ioo α₀ α₁, 1 / 2 ≤ cL (b₁ + b₂) a ∧ cL (b₁ + b₂) a < 1 := by
    intro a ha
    have hs' := shape (a := a) (h0.trans ha.1.le) hb₁ hb₂ (by linarith [ha.2])
    have e3 : circR a * Real.sin (π - (a + b₁) - (a + b₂)) = cL (b₁ + b₂) a := by rw [cL_eq _ (hI a ha), sin_third]
    refine ⟨e3 ▸ hs'.side.2.2.1, ?_⟩
    rw [cL_eq _ (hI a ha)]
    have g1 : circR a < 1 := by
      have g2 : 1 / 2 < Real.sin a := by
        rw [← Real.sin_pi_div_six]
        exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith [i1 a ha]) (h0.trans_lt ha.1)
      rw [circR, div_lt_one (by linarith)]
      linarith
    have g3 := mul_le_mul_of_nonneg_left (Real.sin_le_one (2 * a + (b₁ + b₂))) (circR_pos (hI a ha)).le
    linarith
  obtain ⟨L1, L2, hL', bL⟩ := hL m₃ (ψ + π / 2) isOpen_Ioo (cL_path (b₁ + b₂) hI) (fun a ha => (hside a ha).1) fun a ha => (hside a ha).2
  obtain ⟨X1, X2, hX, bX⟩ := excess_path (b₁ + b₂) p1 p2 (μ := Real.cos (2 * α₁ + s₁)) c1 q1 r1 c2 q2 r2
    (fun a ha => Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ha.1]) (by linarith [ha.1, ha.2]))
    (fun a ha => Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [ha.1]) (by linarith [ha.1, ha.2]) (by linarith [ha.2]))
  refine ⟨_, _, ((hL'.add hF).add hG).sub hX, fun a ha => ?_⟩
  have z1 := neg_le_of_abs_le (bF a ha)
  have z2 := neg_le_of_abs_le (bG a ha)
  have z3 := neg_le_of_abs_le (bL a ha _ _ _ (cL_le h0 ha.1.le ha.2.le hs hs0 hs1 h3) (cP_le h0 ha.1.le ha.2.le hs hs0 hs1 h3)
    (cQ_le h0 ha.1.le ha.2.le hs hs0 hs1 h3))
  have z4 := bX a ha
  simp only [boundA]
  linarith
theorem lineA_of_long {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (hL : LongSide ws C) : LineALemma ws C := by
  intro α₀ α₁ b₁ b₂ u v s₀ s₁ m₀ m₁ h0 h01 hb₁ hu hb₂ hv hs hs0 hs1 hau hav h3 H0 H1 α ha0 ha1 O ω
  have hpi := Real.pi_pos
  set A₃ : ℝ := π - (α + b₁) - (α + b₂) with hA
  set ψ : ℝ := ω + A₃ with hψ
  set m₃ : R2d := O + (circR α * Real.cos A₃) • e ψ with hm
  have hI : ∀ a ∈ Set.Icc α₀ α₁, 0 < Real.sin a := fun a ha => (base h0 ha.1 (by linarith [ha.2])).1
  obtain ⟨F1, F2, hF, bF⟩ := sumA_path (α₁ := α₁) hC hL m₃ ψ h0 hb₁ hu hb₂ hv hs hs0 hs1 hau hav h3
  have key := Path2.le_interp h01 (sumA_cont ws m₃ ψ b₁ b₂ hI) hF bF α ha0 ha1
  have e := sumA_eq ws m₃ ψ (h0.trans ha0) hb₁ hb₂ (by linarith : 3 * α + (b₁ + b₂) ≤ π)
  have e0 := sumA_eq ws m₃ ψ h0 hb₁ hb₂ (by linarith : 3 * α₀ + (b₁ + b₂) ≤ π)
  have e1 := sumA_eq ws m₃ ψ (h0.trans h01.le) hb₁ hb₂ (by linarith : 3 * α₁ + (b₁ + b₂) ≤ π)
  rw [← hA, show ψ - A₃ = ω by rw [hψ]; ring, show m₃ - (circR α * Real.cos A₃) • E99Hoop.e ψ = O by rw [hm, add_sub_cancel_right]] at e
  have k0 : sumA ws m₃ ψ b₁ b₂ α₀ ≤ -m₀ := by
    rw [← e0]
    linarith [H0 (m₃ - (circR α₀ * Real.cos (π - (α₀ + b₁) - (α₀ + b₂))) • E99Hoop.e ψ) (ψ - (π - (α₀ + b₁) - (α₀ + b₂)))]
  have k1 : sumA ws m₃ ψ b₁ b₂ α₁ ≤ -m₁ := by
    rw [← e1]
    linarith [H1 (m₃ - (circR α₁ * Real.cos (π - (α₁ + b₁) - (α₁ + b₂))) • E99Hoop.e ψ) (ψ - (π - (α₁ + b₁) - (α₁ + b₂)))]
  have hd : 0 < α₁ - α₀ := by linarith
  have k2 : ((α₁ - α) * sumA ws m₃ ψ b₁ b₂ α₀ + (α - α₀) * sumA ws m₃ ψ b₁ b₂ α₁) / (α₁ - α₀) ≤
      -(((α₁ - α) * m₀ + (α - α₀) * m₁) / (α₁ - α₀)) := by
    rw [← neg_div]
    refine div_le_div_of_nonneg_right ?_ hd.le
    have w0 := mul_le_mul_of_nonneg_left k0 (by linarith : 0 ≤ α₁ - α)
    have w1 := mul_le_mul_of_nonneg_left k1 (by linarith : 0 ≤ α - α₀)
    linarith
  rw [← e] at key
  linarith
end
end E99Hoop.Sound.LineAH
end

section -- E99Hoop.Sound.TipMotion
open scoped EuclideanGeometry
open Real E99Hoop.PairCert
namespace E99Hoop.Sound.TipH
noncomputable section
theorem norm_sq_mix (x y θ : ℝ) : ‖x • J (e θ) + y • e θ‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_sq_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord, e_zero_coord, e_one_coord]
  linear_combination (x ^ 2 + y ^ 2) * Real.sin_sq_add_cos_sq θ
def cst (C : StepConst) (t t' p q : ℝ) : ℝ :=
  C.s0 * (2 * (p ^ 2 + 0.1117 * t ^ 2)) + 8 * C.a02 * ((0.2893 * t') ^ 2 + 0.2504 * q ^ 2) +
    2 * C.a11 * (0.7 * (2 * (p ^ 2 + 0.1117 * t ^ 2)) +
      (2 * ((0.2893 * t') ^ 2 + 0.2504 * q ^ 2) + 2 * (p ^ 2 + 0.1117 * t ^ 2) / 4) / 0.7) +
    C.l0 * (0.52 * t - 0.51 * t ^ 2 + 0.002) + 4 * C.a01 * (0.4449 * t' - 0.4999 * t' ^ 2 + 0.5003 * q ^ 2 + 0.5786 * t' * |q|)
theorem sqrt_mean {P Y : ℝ} (hP : 0 ≤ P) (hY : 0 ≤ Y) : √(P * Y) ≤ (0.7 * P + Y / 0.7) / 2 := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h := sq_nonneg ((0.7 * P - Y / 0.7) / 2)
  have e1 : ((0.7 * P + Y / 0.7) / 2) ^ 2 - ((0.7 * P - Y / 0.7) / 2) ^ 2 = P * Y := by
    field_simp
    ring
  linarith
theorem cost_le {C : StepConst} (h0 : 0 ≤ C.s0) (hl : 0 ≤ C.l0) (h11 : 0 ≤ C.a11) (h02 : 0 ≤ C.a02) (h01 : 0 ≤ C.a01)
    {x P N M B D n W : ℝ} (hx : 0 ≤ x) (hP : 2 * x ≤ P) (hN : N ^ 2 ≤ M) (hD : |B| ≤ D) (hW : n ≤ W) :
    C.s0 * (2 * x) + 8 * C.a02 * N ^ 2 + 4 * C.a11 * √(2 * x * (2 * N ^ 2 + 2 * x / 4)) + C.l0 * |B| + 4 * C.a01 * n ≤
      C.s0 * P + 8 * C.a02 * M + 2 * C.a11 * (0.7 * P + (2 * M + P / 4) / 0.7) + C.l0 * D + 4 * C.a01 * W := by
  have h1 := sqrt_mean (by positivity : 0 ≤ 2 * x) (by positivity : 0 ≤ 2 * N ^ 2 + 2 * x / 4)
  have h2 : √(2 * x * (2 * N ^ 2 + 2 * x / 4)) ≤ (0.7 * P + (2 * M + P / 4) / 0.7) / 2 := by
    refine h1.trans ?_
    have h3 : (2 * N ^ 2 + 2 * x / 4) / 0.7 ≤ (2 * M + P / 4) / 0.7 := div_le_div_of_nonneg_right (by linarith) (by norm_num)
    linarith
  have a1 := mul_le_mul_of_nonneg_left hP h0
  have a2 := mul_le_mul_of_nonneg_left hN h02
  have a3 := mul_le_mul_of_nonneg_left h2 h11
  have a4 := mul_le_mul_of_nonneg_left hD hl
  have a5 := mul_le_mul_of_nonneg_left hW h01
  linarith
theorem const_nonneg {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) :
    0 ≤ C.s0 ∧ 0 ≤ C.l0 ∧ 0 ≤ C.a11 ∧ 0 ≤ C.a02 ∧ 0 ≤ C.a01 := by
  obtain ⟨h20, h10, h11, h02, h01⟩ := StepBounds.nonneg hC
  refine ⟨?_, ?_, h11, h02, h01⟩
  · rw [StepConst.s0]
    linarith
  · rw [StepConst.l0]
    linarith
theorem moving_side {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (m : R2d) (θ₀ q φ₀ p : ℝ) {t t' : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (t0' : 0 ≤ t') (t1' : t' ≤ 1 / 2) :
    ∃ F1 F2 : ℝ → ℝ, Path2 Ip (fun s : ℝ => sideVal ws (m - hc t' s • e (θ₀ + q * s)) (φ₀ + p * s) (Real.arccos (hc t s))) F1 F2 ∧
      ∀ s ∈ Ip, |F2 s| ≤ cst C t t' p q := by
  obtain ⟨h0, hl, h11, h02, h01⟩ := const_nonneg hC
  have hY := (Path2.const (I := Ip) m).sub ((hc_path t').smul (Path2.lin (I := Ip) θ₀ q).e)
  obtain ⟨F1, F2, hF, hb, -⟩ := sideVal_path hC hY (Path2.lin φ₀ p) (arccos_path (hc_path t) fun s hs => hc_lt_one hs t0 t1)
  refine ⟨F1, F2, hF, fun s hs => (hb s).trans ?_⟩
  obtain ⟨b1, b2⟩ := arc_bounds hs t0 t1
  obtain ⟨⟨c0, c1⟩, ⟨d0, d1⟩, f0, f1⟩ := rate_bounds hs t0' (by linarith : t' ≤ 1)
  have d0' : 0 ≤ hc1 t' s := le_trans (by positivity) d0
  have f0' : 0 ≤ hc2 t' s := le_trans (by nlinarith) f0
  have hc0 : 0 ≤ hc t' s := by linarith
  refine cost_le h0 hl h11 h02 h01 (by positivity) (by linarith) ?_ b2 ?_
  · rw [zero_sub, norm_neg, smul_smul, norm_sq_mix, mul_pow]
    have k1 := pow_le_pow_left₀ hc0 c1 2
    have k2 := pow_le_pow_left₀ d0' d1 2
    have k3 := mul_le_mul_of_nonneg_right k1 (sq_nonneg q)
    nlinarith [sq_nonneg q]
  · rw [zero_sub, norm_neg, zero_smul, zero_sub]
    have n1 : ‖hc t' s • -(q ^ 2 • e (θ₀ + q * s))‖ = hc t' s * q ^ 2 := by
      rw [norm_smul, norm_neg, norm_e_mul, Real.norm_eq_abs, abs_of_nonneg hc0, abs_of_nonneg (sq_nonneg q)]
    have n2 : ‖(2 * hc1 t' s) • q • J (e (θ₀ + q * s))‖ = 2 * hc1 t' s * |q| := by
      rw [norm_smul, norm_Je_mul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 2 * hc1 t' s)]
    have n3 : ‖hc2 t' s • e (θ₀ + q * s)‖ = hc2 t' s := by rw [norm_e_mul, abs_of_nonneg f0']
    refine (norm_add₃_le).trans ?_
    rw [n1, n2, n3]
    have k1 := mul_le_mul_of_nonneg_right c1 (sq_nonneg q)
    have k2 := mul_le_mul_of_nonneg_right d1 (abs_nonneg q)
    linarith
theorem fixed_side {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (m : R2d) (φ₀ : ℝ) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    ∃ F1 F2 : ℝ → ℝ, Path2 Ip (fun s : ℝ => sideVal ws m φ₀ (Real.arccos (hc t s))) F1 F2 ∧
      ∀ s ∈ Ip, |F2 s| ≤ C.g2 * 0.1117 + C.l0 * (0.52 * t - 0.51 * t ^ 2 + 0.002) := by
  obtain ⟨h0, hl, h11, h02, h01⟩ := const_nonneg hC
  obtain ⟨F1, F2, hF, -, hb⟩ := sideVal_path hC (Path2.const (I := Ip) m) (Path2.const (I := Ip) φ₀)
    (arccos_path (hc_path t) fun s hs => hc_lt_one hs t0 t1)
  refine ⟨F1, F2, hF, fun s hs => (hb s rfl).trans ?_⟩
  obtain ⟨b1, b2⟩ := arc_bounds hs t0 t1
  have hg : 0 ≤ C.g2 := by
    rw [StepConst.g2]
    linarith
  have b0 := sq_nonneg (-(hc1 t s / √(1 - hc t s ^ 2)))
  generalize (-(hc1 t s / √(1 - hc t s ^ 2))) ^ 2 = b at *
  have b3 : b ≤ 0.1117 := by nlinarith
  have k1 := mul_le_mul_of_nonneg_left b3 hg
  have k2 := mul_le_mul_of_nonneg_left b2 hl
  have e1 : |(0 : ℝ) ^ 2 - b| = b := by
    rw [show (0 : ℝ) ^ 2 - b = -b by ring, abs_neg, abs_of_nonneg b0]
  rw [e1, norm_zero]
  rw [StepConst.g2] at k1 ⊢
  linarith
theorem area_path {t₁ t₂ : ℝ} (h1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ 1 - t₁ - t₂) :
    ∃ E1 E2 : ℝ → ℝ, Path2 Ip (fun s : ℝ => 2 * (hc t₁ s * hc t₂ s * Real.sin (π / 3 + (2 / 3 - t₁ - t₂) * s)) - √3 / 4) E1 E2 ∧
      ∀ s ∈ Ip, E2 s ≤ 0.5 := by
  have h := ((((hc_path t₁).mul (hc_path t₂)).mul (Path2.lin (I := Ip) (π / 3) (2 / 3 - t₁ - t₂)).sin).const_smul (2 : ℝ)).sub
    (Path2.const (√3 / 4))
  refine ⟨_, _, h, fun s hs => ?_⟩
  obtain ⟨⟨c0, c1⟩, ⟨d0, d1⟩, f0, f1⟩ := rate_bounds hs h1 (by linarith)
  obtain ⟨⟨c0', c1'⟩, ⟨d0', d1'⟩, f0', f1'⟩ := rate_bounds hs (h1.trans h12) (by linarith)
  have g0 : 0 ≤ hc2 t₁ s := le_trans (by nlinarith) f0
  have g0' : 0 ≤ hc2 t₂ s := le_trans (by nlinarith) f0'
  have h2 : 0 ≤ t₂ := h1.trans h12
  have q0 : 0 ≤ 2 / 3 - t₁ - t₂ := by linarith
  have q1 : 2 / 3 - t₁ - t₂ ≤ 1 := by linarith
  have hpi := Real.pi_gt_three
  have x0 : 0 ≤ (2 / 3 - t₁ - t₂) * s := mul_nonneg q0 hs.1
  have x1 : (2 / 3 - t₁ - t₂) * s ≤ 1 * (1 / 1000) := mul_le_mul q1 hs.2 hs.1 (by norm_num)
  have S0 : 0 ≤ Real.sin (π / 3 + (2 / 3 - t₁ - t₂) * s) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have S1 := Real.sin_le_one (π / 3 + (2 / 3 - t₁ - t₂) * s)
  have X1 : Real.cos (π / 3 + (2 / 3 - t₁ - t₂) * s) ≤ 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  simp only [smul_eq_mul]
  generalize Real.sin (π / 3 + (2 / 3 - t₁ - t₂) * s) = S at *
  generalize Real.cos (π / 3 + (2 / 3 - t₁ - t₂) * s) = X at *
  have d0a : 0 ≤ hc1 t₁ s := le_trans (by positivity) d0
  have d0b : 0 ≤ hc1 t₂ s := le_trans (by positivity) d0'
  generalize hc t₁ s = c at *
  generalize hc t₂ s = c' at *
  generalize hc1 t₁ s = d at *
  generalize hc1 t₂ s = d' at *
  generalize hc2 t₁ s = f at *
  generalize hc2 t₂ s = f' at *
  have p2 : f * c' + 2 * d * d' + c * f' ≤ 0.5003 * (0.4449 * (t₁ + t₂) - 0.4999 * (t₁ ^ 2 + t₂ ^ 2)) + 0.1674 * (t₁ * t₂) := by
    have a1 : f * c' ≤ (0.4449 * t₁ - 0.4999 * t₁ ^ 2) * 0.5003 := mul_le_mul f1 c1' (by linarith) (g0.trans f1)
    have a2 : c * f' ≤ 0.5003 * (0.4449 * t₂ - 0.4999 * t₂ ^ 2) := mul_le_mul c1 f1' g0' (by norm_num)
    have a3 : d * d' ≤ (0.2893 * t₁) * (0.2893 * t₂) := mul_le_mul d1 d1' d0b (by positivity)
    have a4 : 0 ≤ t₁ * t₂ := mul_nonneg h1 h2
    linarith
  have p20 : 0 ≤ f * c' + 2 * d * d' + c * f' := by
    have : 0 ≤ c := by linarith
    have : 0 ≤ c' := by linarith
    positivity
  have p1 : d * c' + c * d' ≤ 0.1448 * (t₁ + t₂) := by
    have a1 : d * c' ≤ (0.2893 * t₁) * 0.5003 := mul_le_mul d1 c1' (by linarith) (by positivity)
    have a2 : c * d' ≤ 0.5003 * (0.2893 * t₂) := mul_le_mul c1 d1' d0b (by norm_num)
    linarith
  have p10 : 0 ≤ d * c' + c * d' := by
    have : 0 ≤ c := by linarith
    have : 0 ≤ c' := by linarith
    positivity
  have cc : 0 ≤ c * c' := mul_nonneg (by linarith) (by linarith)
  generalize f * c' + 2 * d * d' + c * f' = Q at *
  generalize d * c' + c * d' = R at *
  have k1 : Q * S ≤ Q * 1 := mul_le_mul_of_nonneg_left S1 p20
  have k2 : R * ((2 / 3 - t₁ - t₂) * X) ≤ R * ((2 / 3 - t₁ - t₂) * (1 / 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left X1 q0) p10
  have k3 : R * ((2 / 3 - t₁ - t₂) * (1 / 2)) ≤ 0.1448 * (t₁ + t₂) * ((2 / 3 - t₁ - t₂) * (1 / 2)) :=
    mul_le_mul_of_nonneg_right p1 (by positivity)
  have k4 : 0 ≤ c * c' * ((2 / 3 - t₁ - t₂) ^ 2 * S) := mul_nonneg cc (mul_nonneg (sq_nonneg _) S0)
  have k5 : 0.5003 * (0.4449 * (t₁ + t₂) - 0.4999 * (t₁ ^ 2 + t₂ ^ 2)) + 0.1674 * (t₁ * t₂) +
      2 * (0.1448 * (t₁ + t₂) * ((2 / 3 - t₁ - t₂) * (1 / 2))) ≤ 0.25 := by
    nlinarith [sq_nonneg (t₁ - t₂), sq_nonneg (t₁ + t₂ - 2 / 3), mul_nonneg h1 h2]
  have e1 : 2 * (Q * S + 2 * R * ((2 / 3 - t₁ - t₂) * X) + c * c' * (0 * X - (2 / 3 - t₁ - t₂) ^ 2 * S)) - 0 =
      2 * (Q * S) + 4 * (R * ((2 / 3 - t₁ - t₂) * X)) - 2 * (c * c' * ((2 / 3 - t₁ - t₂) ^ 2 * S)) := by ring
  rw [e1]
  linarith
theorem total_le {C : StepConst} (h0 : 0 ≤ C.s0) (hl : 0 ≤ C.l0) (h11 : 0 ≤ C.a11) (h02 : 0 ≤ C.a02) (h01 : 0 ≤ C.a01)
    {t₁ t₂ : ℝ} (h1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ 1 - t₁ - t₂) :
    (C.g2 * 0.1117 + C.l0 * (0.52 * (1 - t₁ - t₂) - 0.51 * (1 - t₁ - t₂) ^ 2 + 0.002)) + cst C t₁ t₂ (-(t₂ - 1 / 3)) (t₁ - 1 / 3) +
      cst C t₂ t₁ (t₁ - 1 / 3) (-(t₂ - 1 / 3)) + 0.5 ≤ boundTip C := by
  have hg : 0 ≤ C.g2 := by
    rw [StepConst.g2]
    linarith
  have hb : 0 ≤ t₂ - t₁ := by linarith
  have ha : 0 ≤ 1 - t₁ - 2 * t₂ := by linarith
  have ab := mul_nonneg ha hb
  have ac := mul_nonneg ha h1
  have bc := mul_nonneg hb h1
  have aq1 : |t₁ - 1 / 3| = 1 / 3 - t₁ := by
    rw [abs_of_nonpos (by linarith)]
    ring
  have aq2 : |-(t₂ - 1 / 3)| ≤ 1 / 3 := abs_le.2 ⟨by linarith, by linarith⟩
  have aq3 := mul_le_mul_of_nonneg_left aq2 h1
  have i1 : 2 * ((-(t₂ - 1 / 3)) ^ 2 + 0.1117 * t₁ ^ 2) + 2 * ((t₁ - 1 / 3) ^ 2 + 0.1117 * t₂ ^ 2) ≤ 0.57 := by nlinarith
  have i2 : 8 * ((0.2893 * t₂) ^ 2 + 0.2504 * (t₁ - 1 / 3) ^ 2) + 8 * ((0.2893 * t₁) ^ 2 + 0.2504 * (-(t₂ - 1 / 3)) ^ 2) ≤ 0.82 := by nlinarith
  have i3 : 2 * (0.7 * (2 * ((-(t₂ - 1 / 3)) ^ 2 + 0.1117 * t₁ ^ 2)) +
        (2 * ((0.2893 * t₂) ^ 2 + 0.2504 * (t₁ - 1 / 3) ^ 2) + 2 * ((-(t₂ - 1 / 3)) ^ 2 + 0.1117 * t₁ ^ 2) / 4) / 0.7) +
      2 * (0.7 * (2 * ((t₁ - 1 / 3) ^ 2 + 0.1117 * t₂ ^ 2)) +
        (2 * ((0.2893 * t₁) ^ 2 + 0.2504 * (-(t₂ - 1 / 3)) ^ 2) + 2 * ((t₁ - 1 / 3) ^ 2 + 0.1117 * t₂ ^ 2) / 4) / 0.7) ≤ 1.8 := by
    have j1 : (2 * ((0.2893 * t₂) ^ 2 + 0.2504 * (t₁ - 1 / 3) ^ 2) + 2 * ((-(t₂ - 1 / 3)) ^ 2 + 0.1117 * t₁ ^ 2) / 4) +
        (2 * ((0.2893 * t₁) ^ 2 + 0.2504 * (-(t₂ - 1 / 3)) ^ 2) + 2 * ((t₁ - 1 / 3) ^ 2 + 0.1117 * t₂ ^ 2) / 4) ≤ 0.25 := by nlinarith
    have j2 : ∀ x : ℝ, x / 0.7 = 10 / 7 * x := fun x => by
      rw [div_eq_iff (by norm_num)]
      ring
    rw [j2, j2]
    linarith
  have i4 : (0.52 * (1 - t₁ - t₂) - 0.51 * (1 - t₁ - t₂) ^ 2 + 0.002) + (0.52 * t₁ - 0.51 * t₁ ^ 2 + 0.002) +
      (0.52 * t₂ - 0.51 * t₂ ^ 2 + 0.002) ≤ 0.5 := by
    nlinarith [sq_nonneg (t₁ - 1 / 3), sq_nonneg (t₂ - 1 / 3), sq_nonneg (t₁ + t₂ - 2 / 3)]
  have i5 : 4 * (0.4449 * t₂ - 0.4999 * t₂ ^ 2 + 0.5003 * (t₁ - 1 / 3) ^ 2 + 0.5786 * t₂ * |t₁ - 1 / 3|) +
      4 * (0.4449 * t₁ - 0.4999 * t₁ ^ 2 + 0.5003 * (-(t₂ - 1 / 3)) ^ 2 + 0.5786 * t₁ * |-(t₂ - 1 / 3)|) ≤ 1.7 := by
    rw [aq1]
    nlinarith [mul_nonneg h1 (h1.trans h12)]
  have k1 := mul_le_mul_of_nonneg_left i1 h0
  have k2 := mul_le_mul_of_nonneg_left i2 h02
  have k3 := mul_le_mul_of_nonneg_left i3 h11
  have k4 := mul_le_mul_of_nonneg_left i4 hl
  have k5 := mul_le_mul_of_nonneg_left i5 h01
  rw [cst, cst, boundTip]
  linarith
end
end E99Hoop.Sound.TipH
end

section -- E99Hoop.Cert.Interp
open scoped EuclideanGeometry
open Real
namespace E99Hoop.PairCert
noncomputable section
theorem ChBounds.four {ws : List WaveCoef} {C : StepConst} {D1 : ℝ} (h : ChBounds ws C D1) : Sound.FourBounds ws C :=
  ⟨h.k40, h.k31, h.k22, h.k21, h.k13, h.k12, h.k11, h.k04, h.k03, h.k02, h.k01⟩
theorem lag4_eq (N : ℕ) (g : ℝ → ℂ) (β : ℝ) (i x : ℝ) (hi : i = (⌊β * N / (2 * π)⌋ : ℝ)) (hx : x = β * N / (2 * π) - i) :
    lag4 N g β = ((-(x * (1 - x) * (2 - x) / 6) : ℝ) : ℂ) * g (2 * π * (i - 1) / N) + (((1 + x) * (1 - x) * (2 - x) / 2 : ℝ) : ℂ) * g (2 * π * i / N) +
      (((1 + x) * x * (2 - x) / 2 : ℝ) : ℂ) * g (2 * π * (i + 1) / N) + ((-((1 + x) * x * (1 - x) / 6) : ℝ) : ℂ) * g (2 * π * (i + 2) / N) := by
  subst hi
  subst hx
  rfl
theorem sumW_lag4 (ws : List WaveCoef) (N : ℕ) (β : ℝ) (z : R2d) (i x : ℝ) (hi : i = (⌊β * N / (2 * π)⌋ : ℝ)) (hx : x = β * N / (2 * π) - i) :
    sumW ws (fun w : WaveCoef => lag4 N (gw w)) β z = Sound.TurnH.cub (sumW ws gw (2 * π * (i - 1) / N) z) (sumW ws gw (2 * π * i / N) z)
      (sumW ws gw (2 * π * (i + 1) / N) z) (sumW ws gw (2 * π * (i + 2) / N) z) x := by
  induction ws with
  | nil => simp [sumW, Sound.TurnH.cub]
  | cons w ws ih =>
    have h : (lag4 N (gw w) β * w.E z).re = Sound.TurnH.cub (gw w (2 * π * (i - 1) / N) * w.E z).re (gw w (2 * π * i / N) * w.E z).re
        (gw w (2 * π * (i + 1) / N) * w.E z).re (gw w (2 * π * (i + 2) / N) * w.E z).re x := by
      rw [lag4_eq N (gw w) β i x hi hx]
      simp only [add_mul, mul_assoc, Complex.add_re, Complex.re_ofReal_mul, Sound.TurnH.cub]
      ring
    simp only [sumW_cons]
    rw [ih, h]
    simp only [Sound.TurnH.cub]
    ring
theorem sumW_chain {ws : List WaveCoef} {C : StepConst} (hF : Sound.FourBounds ws C) (z : R2d) :
    ∃ F1 F2 F3 F4 : ℝ → ℝ, Sound.TurnH.Chain4 (fun γ : ℝ => sumW ws gw γ z) F1 F2 F3 F4 ∧ ∀ s : ℝ, |F4 s| ≤ C.d4 (1 / 2) := by
  obtain ⟨F1, F2, F3, F4, hc, hb⟩ := Sound.TurnH.stepU_chain hF z 0 0 (σ := 1) (τ := 1) (r := 1 / 2) (by simp) (by simp) (by norm_num)
  refine ⟨F1, F2, F3, F4, hc.congr fun s => ?_, hb⟩
  rw [sumW_gw, zero_add, one_mul]
theorem lag4_err {ws : List WaveCoef} {C : StepConst} (hF : Sound.FourBounds ws C) {N : ℕ} (hN : 0 < N) (β : ℝ) (z : R2d) :
    |sumW ws (fun w : WaveCoef => lag4 N (gw w)) β z - sumW ws gw β z| ≤ 3 / 128 * (2 * π / N) ^ 4 * C.d4 (1 / 2) := by
  have hpi := Real.pi_pos
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  obtain ⟨i, hi⟩ : ∃ i : ℝ, i = (⌊β * N / (2 * π)⌋ : ℝ) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = β * N / (2 * π) - i := ⟨_, rfl⟩
  have h0 : 0 ≤ x := by rw [hx, hi]; linarith [Int.floor_le (β * N / (2 * π))]
  have h1 : x ≤ 1 := by rw [hx, hi]; linarith [Int.lt_floor_add_one (β * N / (2 * π))]
  rw [sumW_lag4 ws N β z i x hi hx]
  obtain ⟨F1, F2, F3, F4, hc, hb⟩ := sumW_chain hF z
  have hg := hc.comp_lin (2 * π * i / N) (2 * π / N)
  have hM : ∀ s : ℝ, |(2 * π / (N : ℝ)) ^ 4 * F4 (2 * π * i / N + 2 * π / N * s)| ≤ (2 * π / (N : ℝ)) ^ 4 * C.d4 (1 / 2) := by
    intro s
    rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * π / (N : ℝ)) ^ 4)]
    exact mul_le_mul_of_nonneg_left (hb _) (by positivity)
  have hM' : ∀ s : ℝ, |-1 * ((2 * π / (N : ℝ)) ^ 4 * F4 (2 * π * i / N + 2 * π / N * s))| ≤ (2 * π / (N : ℝ)) ^ 4 * C.d4 (1 / 2) := by
    intro s
    rw [neg_one_mul, abs_neg]
    exact hM s
  have k1 := Sound.TurnH.cubic_error hg hM h0 h1
  have k2 := Sound.TurnH.cubic_error (hg.const_mul (-1)) hM' h0 h1
  have eβ : 2 * π * i / N + 2 * π / N * x = β := by
    rw [hx]
    field_simp
    ring
  have em : 2 * π * i / N + 2 * π / N * (-1) = 2 * π * (i - 1) / N := by ring
  have ea : 2 * π * i / N + 2 * π / N * 0 = 2 * π * i / N := by ring
  have eb : 2 * π * i / N + 2 * π / N * 1 = 2 * π * (i + 1) / N := by ring
  have ed : 2 * π * i / N + 2 * π / N * 2 = 2 * π * (i + 2) / N := by ring
  simp only [eβ, em, ea, eb, ed] at k1 k2
  rw [abs_le]
  simp only [Sound.TurnH.cub] at k1 k2 ⊢
  constructor <;> linarith
theorem sumW_deriv (ws : List WaveCoef) (z : R2d) : ∃ F1 : ℝ → ℝ, (∀ s : ℝ, HasDerivAt (fun γ : ℝ => sumW ws gw γ z) (F1 s) s) ∧
    ∀ s : ℝ, |F1 s| ≤ derivSum ws 1 0 s + derivSum ws 0 1 s := by
  induction ws with
  | nil => exact ⟨fun _ => 0, fun s => by simpa [sumW] using hasDerivAt_const s (0 : ℝ), fun s => by simp [derivSum]⟩
  | cons w ws ih =>
    obtain ⟨F1, hF, hb⟩ := ih
    have dZ : ∀ s : ℝ, HasDerivAt (fun x : ℝ => z + (1 / 2 : ℝ) • e x) ((1 / 2 : ℝ) • J (e s)) s := fun s =>
      ((Sound.hasDerivAt_e s).const_smul (1 / 2 : ℝ)).const_add z
    have dE : ∀ s : ℝ, HasDerivAt (fun x : ℝ => w.E (z + (1 / 2 : ℝ) • e x))
        (w.E (z + (1 / 2 : ℝ) • e s) * Sound.TurnH.D w.k ((1 / 2 : ℝ) • J (e s))) s := fun s => (Sound.TurnH.hasDerivAt_D w.k (dZ s)).cexp
    have dW : ∀ s : ℝ, HasDerivAt (Sound.wt w) (iteratedDeriv 1 (Sound.wt w) s) s := fun s => by
      have := Sound.hasDerivAt_wt w 0 s
      rwa [iteratedDeriv_zero] at this
    have hG : ∀ γ : ℝ, (gw w γ * w.E z).re = (Sound.wt w γ * w.E (z + (1 / 2 : ℝ) • e γ)).re := fun γ => by
      rw [gw, Sound.wt, w.E_add, mul_assoc, mul_comm (w.E z)]
    refine ⟨fun s => (iteratedDeriv 1 (Sound.wt w) s * w.E (z + (1 / 2 : ℝ) • e s) +
      Sound.wt w s * (w.E (z + (1 / 2 : ℝ) • e s) * Sound.TurnH.D w.k ((1 / 2 : ℝ) • J (e s)))).re + F1 s, fun s => ?_, fun s => ?_⟩
    · have h1 := (Sound.hasDerivAt_re ((dW s).mul (dE s))).add (hF s)
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
      simp only [sumW_cons, hG]
      rfl
    · have hD : ‖Sound.TurnH.D w.k ((1 / 2 : ℝ) • J (e s))‖ ≤ π * ‖w.k‖ := by
        refine (Sound.TurnH.norm_D_le _ _).trans (le_of_eq ?_)
        rw [Sound.norm_Je_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        ring
      have h2 : |(iteratedDeriv 1 (Sound.wt w) s * w.E (z + (1 / 2 : ℝ) • e s) +
          Sound.wt w s * (w.E (z + (1 / 2 : ℝ) • e s) * Sound.TurnH.D w.k ((1 / 2 : ℝ) • J (e s)))).re| ≤
          ‖iteratedDeriv 1 (Sound.wt w) s‖ + π * ‖w.k‖ * ‖Sound.wt w s‖ := by
        refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
        · rw [norm_mul, w.norm_E, mul_one]
        · rw [norm_mul, norm_mul, w.norm_E, one_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right hD (norm_nonneg _)
      refine (abs_add_le _ _).trans ((add_le_add h2 (hb s)).trans (le_of_eq ?_))
      simp only [Sound.derivSum_eq, List.map_cons, List.sum_cons, iteratedDeriv_zero, pow_zero, pow_one, one_mul]
      ring
theorem sumW_lip {ws : List WaveCoef} {C : StepConst} {D1 : ℝ} (h : ChBounds ws C D1) (z : R2d) (β γ : ℝ) :
    |sumW ws gw β z - sumW ws gw γ z| ≤ D1 * |β - γ| := by
  obtain ⟨F1, hF, hb⟩ := sumW_deriv ws z
  have k := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x : ℝ => sumW ws gw x z) (f' := F1) (C := D1) (s := Set.univ) (x := γ)
    (y := β) (fun x _ => (hF x).hasDerivWithinAt) (fun x _ => by rw [Real.norm_eq_abs]; exact (hb x).trans (h.first x)) (Set.mem_univ _) (Set.mem_univ _)
  simpa only [Real.norm_eq_abs] using k
theorem value_err {ws : List WaveCoef} {C : StepConst} {D1 : ℝ} (h : ChBounds ws C D1) (hD : 0 ≤ D1) {N : ℕ} (hN : 0 < N) (z : R2d) {β γ δ : ℝ}
    (hβ : |β - γ| ≤ δ) : |sumW ws (fun w : WaveCoef => lag4 N (gw w)) β z - sumW ws gw γ z| ≤ 3 / 128 * (2 * π / N) ^ 4 * C.d4 (1 / 2) + D1 * δ := by
  have h1 := lag4_err h.four hN β z
  have h2 := (sumW_lip h z β γ).trans (mul_le_mul_of_nonneg_left hβ hD)
  have h3 := abs_add_le (sumW ws (fun w : WaveCoef => lag4 N (gw w)) β z - sumW ws gw β z) (sumW ws gw β z - sumW ws gw γ z)
  rw [sub_add_sub_cancel] at h3
  linarith
theorem corner4_err {ws : List WaveCoef} {C : StepConst} {D1 : ℝ} (h : ChBounds ws C D1) (hD : 0 ≤ D1) {N : ℕ} (hN : 0 < N) (z : R2d)
    (θ Al Ac : ℝ) {Bl Bl' Bc Bc' δ : ℝ} (hl : |Bl - Bl'| ≤ δ) (hc : |Bc - Bc'| ≤ δ) :
    |corner4 ws (fun w : WaveCoef => lag4 N (gw w)) z θ Al Bl Ac Bc - corner4 ws gw z θ Al Bl' Ac Bc'| ≤
      4 * (3 / 128 * (2 * π / N) ^ 4 * C.d4 (1 / 2) + D1 * δ) := by
  have k1 := value_err h hD hN z (β := θ + Al + π / 2 + Bl) (γ := θ + Al + π / 2 + Bl') (δ := δ) (by rwa [add_sub_add_left_eq_sub])
  have k2 := value_err h hD hN z (β := θ + Al + π / 2 - Bl) (γ := θ + Al + π / 2 - Bl') (δ := δ) (by rwa [sub_sub_sub_cancel_left, abs_sub_comm])
  have k3 := value_err h hD hN z (β := θ + 3 * π / 2 - Ac + Bc) (γ := θ + 3 * π / 2 - Ac + Bc') (δ := δ) (by rwa [add_sub_add_left_eq_sub])
  have k4 := value_err h hD hN z (β := θ + 3 * π / 2 - Ac - Bc) (γ := θ + 3 * π / 2 - Ac - Bc') (δ := δ)
    (by rwa [sub_sub_sub_cancel_left, abs_sub_comm])
  rw [corner4, corner4]
  rw [abs_le] at k1 k2 k3 k4 ⊢
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2]
theorem sum_groups (Ws : List (List WaveCoef)) (F : WaveCoef → ℝ) (d : WaveCoef) :
    ∑ p ∈ Finset.range Ws.length, ∑ i ∈ Finset.range (Ws.getD p []).length, F ((Ws.getD p []).getD i d) = (Ws.flatten.map F).sum := by
  have h1 : ∀ g : List WaveCoef, ∑ i ∈ Finset.range g.length, F (g.getD i d) = (g.map F).sum := by
    intro g
    induction g with
    | nil => simp
    | cons w g ih =>
      rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← ih, add_comm]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
  induction Ws with
  | nil => simp
  | cons g Ws ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.flatten_cons, List.map_append, List.sum_append, ← ih, add_comm]
    simp only [List.getD_cons_zero, List.getD_cons_succ, h1]
theorem Par.nn_pos (P : Par) : 0 < P.nn := by
  rw [Par.nn]
  positivity
theorem Vreal_eq (P : Par) (Ws : List (List WaveCoef)) (hW : Ws.length = 5) (a : ℕ) (s : Shape) (σ : ℤ) (x y j : ℕ) :
    Vreal P Ws a s σ x y j = (Ws.flatten.map fun w : WaveCoef => (w.E ((σ * (x : ℝ) / 48) • e 0 + ((y : ℝ) / 48) • e (π / 3)) *
      cornerX' w (lag4 P.nn (gw w)) (2 * π * j / P.n) (circR (π / 6 + ang a)) (π / 6 + ang a + ang s.b1) (π / 6 + ang a + ang s.b2)
        (π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2)) (fine P s.B1) (fine P s.B2) (fine P s.B3)).re).sum := by
  rw [← sum_groups Ws _ ⟨0, 0, 0, 0, fun _ => 0, fun _ => 0⟩, hW]
  rfl
theorem interpStage : InterpStage := by
  intro P Ws C D1 a offs s δ _ hW hC _ _ hs h1 h2 h3 σ x y j _
  have hD : 0 ≤ D1 := (add_nonneg (Sound.derivSum_nonneg _ 1 0 0) (Sound.derivSum_nonneg _ 0 1 0)).trans (hC.first 0)
  rw [Vreal_eq P Ws hW.1, cornerSum Ws.flatten (fun w : WaveCoef => lag4 P.nn (gw w)), circSum_corner4 Ws.flatten _ _ _ _ _ _ hs]
  generalize Real.arccos (circR (π / 6 + ang a) * Real.sin (π / 6 + ang a + ang s.b1)) = B₁ at *
  generalize Real.arccos (circR (π / 6 + ang a) * Real.sin (π / 6 + ang a + ang s.b2)) = B₂ at *
  generalize Real.arccos (circR (π / 6 + ang a) * Real.sin (π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2))) = B₃ at *
  generalize π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2) = A₃ at *
  generalize π / 6 + ang a + ang s.b1 = A₁ at *
  generalize π / 6 + ang a + ang s.b2 = A₂ at *
  generalize circR (π / 6 + ang a) = R at *
  generalize (σ * (x : ℝ) / 48) • e 0 + ((y : ℝ) / 48) • e (π / 3) = O
  generalize 2 * π * (j : ℝ) / (P.n : ℝ) = ω
  have k1 := corner4_err hC hD P.nn_pos (O + R • e ω) ω A₃ A₂ h3 h2
  have k2 := corner4_err hC hD P.nn_pos (O + R • e (ω + 2 * A₃)) (ω + 2 * A₃) A₁ A₃ h1 h3
  have k3 := corner4_err hC hD P.nn_pos (O + R • e (ω + 2 * A₃ + 2 * A₁)) (ω + 2 * A₃ + 2 * A₁) A₂ A₁ h2 h1
  rw [abs_le] at k1 k2 k3 ⊢
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]
end
end E99Hoop.PairCert
end

section -- E99Hoop.Slim.S01.Spline
open Real
namespace E99Hoop.Slim.S01
noncomputable section
def bw0 (u : ℝ) : ℝ := (1 - u) ^ 3 / 6
def bw1 (u : ℝ) : ℝ := (3 * u ^ 3 - 6 * u ^ 2 + 4) / 6
def bw2 (u : ℝ) : ℝ := (-3 * u ^ 3 + 3 * u ^ 2 + 3 * u + 1) / 6
def bw3 (u : ℝ) : ℝ := u ^ 3 / 6
def ctl (a b c : ℝ) : ℝ := b - (c - 2 * b + a) / 6
theorem bw_sum (u : ℝ) : bw0 u + bw1 u + bw2 u + bw3 u = 1 := by
  simp only [bw0, bw1, bw2, bw3]
  ring
theorem bw0_nonneg {u : ℝ} (h1 : u ≤ 1) : 0 ≤ bw0 u := by
  rw [bw0]
  exact div_nonneg (pow_nonneg (by linarith) 3) (by norm_num)
theorem bw3_nonneg {u : ℝ} (h0 : 0 ≤ u) : 0 ≤ bw3 u := by
  rw [bw3]
  exact div_nonneg (pow_nonneg h0 3) (by norm_num)
theorem bw1_nonneg {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : 0 ≤ bw1 u := by
  have h2 : 0 ≤ (1 - u) * (1 + u * (1 - u)) := mul_nonneg (by linarith) (add_nonneg zero_le_one (mul_nonneg h0 (by linarith)))
  have e : 3 * u ^ 3 - 6 * u ^ 2 + 4 = 1 + 3 * ((1 - u) * (1 + u * (1 - u))) := by ring
  rw [bw1, e]
  exact div_nonneg (by linarith) (by norm_num)
theorem bw2_nonneg {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : 0 ≤ bw2 u := by
  have h2 : 0 ≤ u * (1 + u * (1 - u)) := mul_nonneg h0 (add_nonneg zero_le_one (mul_nonneg h0 (by linarith)))
  have e : -3 * u ^ 3 + 3 * u ^ 2 + 3 * u + 1 = 1 + 3 * (u * (1 + u * (1 - u))) := by ring
  rw [bw2, e]
  exact div_nonneg (by linarith) (by norm_num)
theorem cubic_error_factor {g G1 G2 G3 G4 : ℝ → ℝ} (h : Sound.TurnH.Chain4 g G1 G2 G3 G4) {M : ℝ} (hM : ∀ s : ℝ, |G4 s| ≤ M) {u : ℝ}
    (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    g u ≤ Sound.TurnH.cub (g (-1)) (g 0) (g 1) (g 2) u + (u + 1) * u * (1 - u) * (2 - u) / 24 * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rcases h0.eq_or_lt with rfl | h0
  · rw [Sound.TurnH.cub]
    linarith
  rcases h1.eq_or_lt with rfl | h1
  · rw [Sound.TurnH.cub]
    linarith
  have hw : 0 < (u + 1) * u * (1 - u) * (2 - u) :=
    mul_pos (mul_pos (mul_pos (by linarith) h0) (by linarith)) (by linarith)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, g u - Sound.TurnH.cub (g (-1)) (g 0) (g 1) (g 2) u = K * ((u + 1) * u * (1 - u) * (2 - u)) :=
    ⟨(g u - Sound.TurnH.cub (g (-1)) (g 0) (g 1) (g 2) u) / ((u + 1) * u * (1 - u) * (2 - u)), (div_mul_cancel₀ _ hw.ne').symm⟩
  generalize hm : g (-1) = m at *
  generalize ha : g 0 = a at *
  generalize hb : g 1 = b at *
  generalize hd : g 2 = d at *
  have hc := h.add (Sound.TurnH.chain4_poly (-a) (-(-m / 3 - a / 2 + b - d / 6) - 2 * K) (-(m / 2 - a + b / 2) + K)
    (-(d / 6 - b / 2 + a / 2 - m / 6) + 2 * K) (-K))
  obtain ⟨x, hx⟩ := hc.exists_zero (a := -1) (b := 0) (c := u) (d := 1) (f := 2) (by norm_num) h0 h1 (by norm_num)
    (by rw [hm]; ring) (by rw [ha]; ring) (by rw [Sound.TurnH.cub] at hK; linear_combination hK) (by rw [hb]; ring) (by rw [hd]; ring)
  have h3 : K ≤ M / 24 := by
    have h4 := (le_abs_self _).trans (hM x)
    linarith
  have h8 : K * ((u + 1) * u * (1 - u) * (2 - u)) ≤ M / 24 * ((u + 1) * u * (1 - u) * (2 - u)) := mul_le_mul_of_nonneg_right h3 hw.le
  linarith
theorem fourth_diff_le {g G1 G2 G3 G4 : ℝ → ℝ} (h : Sound.TurnH.Chain4 g G1 G2 G3 G4) {M : ℝ} (hM : ∀ s : ℝ, |G4 s| ≤ M) :
    |g (-2) - 4 * g (-1) + 6 * g 0 - 4 * g 1 + g 2| ≤ M := by
  generalize hm2 : g (-2) = m2
  generalize hm : g (-1) = m
  generalize ha : g 0 = a
  generalize hb : g 1 = b
  generalize hd : g 2 = d
  have hc := h.add (Sound.TurnH.chain4_poly (-a) (-((-d + 8 * b - 8 * m + m2) / 12)) (-((-d + 16 * b - 30 * a + 16 * m - m2) / 24))
    (-((d - 2 * b + 2 * m - m2) / 12)) (-((m2 - 4 * m + 6 * a - 4 * b + d) / 24)))
  obtain ⟨x, hx⟩ := hc.exists_zero (a := -2) (b := -1) (c := 0) (d := 1) (f := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hm2]; ring) (by rw [hm]; ring) (by rw [ha]; ring) (by rw [hb]; ring) (by rw [hd]; ring)
  have h4 := hM x
  have e : m2 - 4 * m + 6 * a - 4 * b + d = G4 x := by linarith
  rw [e]
  exact h4
theorem spline_unit {g G1 G2 G3 G4 : ℝ → ℝ} (h : Sound.TurnH.Chain4 g G1 G2 G3 G4) {M : ℝ} (hM : ∀ s : ℝ, |G4 s| ≤ M) {u : ℝ}
    (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    g u ≤ bw0 u * ctl (g (-2)) (g (-1)) (g 0) + bw1 u * ctl (g (-1)) (g 0) (g 1) + bw2 u * ctl (g 0) (g 1) (g 2) +
      bw3 u * ctl (g 1) (g 2) (g 3) + (1 / 36 + (u * (1 - u)) ^ 2 / 24) * M := by
  have k := cubic_error_factor h hM h0 h1
  have d0 := fourth_diff_le h hM
  have d1 : |g (-1) - 4 * g 0 + 6 * g 1 - 4 * g 2 + g 3| ≤ M := by
    have d := fourth_diff_le (h.comp_lin 1 1) (M := M) (fun s => by simpa using hM (1 + 1 * s))
    convert d using 2
    norm_num
  have e : bw0 u * ctl (g (-2)) (g (-1)) (g 0) + bw1 u * ctl (g (-1)) (g 0) (g 1) + bw2 u * ctl (g 0) (g 1) (g 2) +
      bw3 u * ctl (g 1) (g 2) (g 3) = Sound.TurnH.cub (g (-1)) (g 0) (g 1) (g 2) u -
        ((1 - u) ^ 3 * (g (-2) - 4 * g (-1) + 6 * g 0 - 4 * g 1 + g 2) + u ^ 3 * (g (-1) - 4 * g 0 + 6 * g 1 - 4 * g 2 + g 3)) / 36 := by
    simp only [bw0, bw1, bw2, bw3, ctl, Sound.TurnH.cub]
    ring
  have b0 : (1 - u) ^ 3 * (g (-2) - 4 * g (-1) + 6 * g 0 - 4 * g 1 + g 2) ≤ (1 - u) ^ 3 * M :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans d0) (pow_nonneg (by linarith) 3)
  have b1 : u ^ 3 * (g (-1) - 4 * g 0 + 6 * g 1 - 4 * g 2 + g 3) ≤ u ^ 3 * M :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans d1) (pow_nonneg h0 3)
  have e2 : ((1 - u) ^ 3 * M + u ^ 3 * M) / 36 + (u + 1) * u * (1 - u) * (2 - u) / 24 * M = (1 / 36 + (u * (1 - u)) ^ 2 / 24) * M := by
    ring
  rw [e]
  linarith
theorem spline_unit_le {g G1 G2 G3 G4 : ℝ → ℝ} (h : Sound.TurnH.Chain4 g G1 G2 G3 G4) {M : ℝ} (hM : ∀ s : ℝ, |G4 s| ≤ M) {u : ℝ}
    (h0 : 0 ≤ u) (h1 : u ≤ 1) {t : ℝ} (c0 : ctl (g (-2)) (g (-1)) (g 0) ≤ t) (c1 : ctl (g (-1)) (g 0) (g 1) ≤ t)
    (c2 : ctl (g 0) (g 1) (g 2) ≤ t) (c3 : ctl (g 1) (g 2) (g 3) ≤ t) : g u ≤ t + 35 / 1152 * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have k := spline_unit h hM h0 h1
  have e0 := mul_le_mul_of_nonneg_left c0 (bw0_nonneg h1)
  have e1 := mul_le_mul_of_nonneg_left c1 (bw1_nonneg h0 h1)
  have e2 := mul_le_mul_of_nonneg_left c2 (bw2_nonneg h0 h1)
  have e3 := mul_le_mul_of_nonneg_left c3 (bw3_nonneg h0)
  have es : bw0 u * t + bw1 u * t + bw2 u * t + bw3 u * t = t := by linear_combination t * bw_sum u
  have h2 : 0 ≤ u * (1 - u) := mul_nonneg h0 (by linarith)
  have h3 : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have hq : (u * (1 - u)) ^ 2 ≤ 1 / 16 := by
    rw [sq]
    calc u * (1 - u) * (u * (1 - u)) ≤ 1 / 4 * (1 / 4) := mul_le_mul h3 h3 h2 (by norm_num)
      _ = 1 / 16 := by norm_num
  have hb : (1 / 36 + (u * (1 - u)) ^ 2 / 24) * M ≤ 35 / 1152 * M := mul_le_mul_of_nonneg_right (by linarith) hM0
  linarith
theorem spline_cell {g G1 G2 G3 G4 : ℝ → ℝ} (h : Sound.TurnH.Chain4 g G1 G2 G3 G4) {M : ℝ} (hM : ∀ s : ℝ, |G4 s| ≤ M) {u : ℝ}
    (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    g u ≤ (1 - u) ^ 3 * g 0 + (1 - u) * u * (2 - u) * ctl (g (-1)) (g 0) (g 1) + u ^ 3 * g 1 +
      u * (1 - u) * (1 + u) * ctl (g 0) (g 1) (g 2) + (u + 1) * u * (1 - u) * (2 - u) / 24 * M := by
  have k := cubic_error_factor h hM h0 h1
  have e : Sound.TurnH.cub (g (-1)) (g 0) (g 1) (g 2) u = (1 - u) ^ 3 * g 0 + (1 - u) * u * (2 - u) * ctl (g (-1)) (g 0) (g 1) +
      u ^ 3 * g 1 + u * (1 - u) * (1 + u) * ctl (g 0) (g 1) (g 2) := by
    simp only [ctl, Sound.TurnH.cub]
    ring
  rw [e] at k
  exact k
theorem spline_cell_le {g G1 G2 G3 G4 : ℝ → ℝ} (h : Sound.TurnH.Chain4 g G1 G2 G3 G4) {M : ℝ} (hM : ∀ s : ℝ, |G4 s| ≤ M) {u : ℝ}
    (h0 : 0 ≤ u) (h1 : u ≤ 1) {t : ℝ} (a0 : g 0 ≤ t) (a1 : g 1 ≤ t) (c0 : ctl (g (-1)) (g 0) (g 1) ≤ t)
    (c1 : ctl (g 0) (g 1) (g 2) ≤ t) : g u ≤ t + 3 / 128 * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have s0 : 0 ≤ 1 - u := by linarith
  have k := spline_cell h hM h0 h1
  have e0 := mul_le_mul_of_nonneg_left a0 (pow_nonneg s0 3)
  have e1 := mul_le_mul_of_nonneg_left c0 (mul_nonneg (mul_nonneg s0 h0) (by linarith : (0 : ℝ) ≤ 2 - u))
  have e2 := mul_le_mul_of_nonneg_left a1 (pow_nonneg h0 3)
  have e3 := mul_le_mul_of_nonneg_left c1 (mul_nonneg (mul_nonneg h0 s0) (by linarith : (0 : ℝ) ≤ 1 + u))
  have es : (1 - u) ^ 3 * t + (1 - u) * u * (2 - u) * t + u ^ 3 * t + u * (1 - u) * (1 + u) * t = t := by ring
  have h5 : (u + 1) * u * (1 - u) * (2 - u) ≤ 9 / 16 := by
    have h6 : (u + 1) * u * (1 - u) * (2 - u) = 9 / 16 - (u - 1 / 2) ^ 2 * (5 / 2 - (u - 1 / 2) ^ 2) := by ring
    have h7 : (u - 1 / 2) ^ 2 ≤ 1 := by nlinarith
    rw [h6]
    nlinarith [mul_nonneg (sq_nonneg (u - 1 / 2)) (by linarith : (0 : ℝ) ≤ 5 / 2 - (u - 1 / 2) ^ 2)]
  have hb : (u + 1) * u * (1 - u) * (2 - u) / 24 * M ≤ 3 / 128 * M := mul_le_mul_of_nonneg_right (by linarith) hM0
  linarith
def SplineLE (v : ℤ → ℝ) (t : ℝ) : Prop := ∀ j : ℤ, ctl (v (j - 1)) (v j) (v (j + 1)) ≤ t
def CellLE (v : ℤ → ℝ) (t : ℝ) : Prop := ∀ j : ℤ, v j ≤ t ∧ ctl (v (j - 1)) (v j) (v (j + 1)) ≤ t
theorem le_of_splineLE {f F1 F2 F3 F4 : ℝ → ℝ} (h : Sound.TurnH.Chain4 f F1 F2 F3 F4) {M : ℝ} (hM : ∀ s : ℝ, |F4 s| ≤ M) (ω₀ t : ℝ) {η : ℝ}
    (hη : 0 < η) (hc : SplineLE (fun j : ℤ => f (ω₀ + η * (j : ℝ))) t) (ω : ℝ) : f ω ≤ t + 35 / 1152 * η ^ 4 * M := by
  have hc' : ∀ j : ℤ, ctl (f (ω₀ + η * ((j - 1 : ℤ) : ℝ))) (f (ω₀ + η * (j : ℝ))) (f (ω₀ + η * ((j + 1 : ℤ) : ℝ))) ≤ t := hc
  set j : ℤ := ⌊(ω - ω₀) / η⌋ with hj
  set u : ℝ := (ω - ω₀) / η - (j : ℝ) with hu
  have h0 : 0 ≤ u := by rw [hu]; linarith [Int.floor_le ((ω - ω₀) / η)]
  have h1 : u ≤ 1 := by rw [hu]; linarith [Int.lt_floor_add_one ((ω - ω₀) / η)]
  have hω : ω₀ + η * (j : ℝ) + η * u = ω := by
    rw [hu]
    field_simp
    ring
  have hg := h.comp_lin (ω₀ + η * (j : ℝ)) η
  have hM' : ∀ s : ℝ, |η ^ 4 * F4 (ω₀ + η * (j : ℝ) + η * s)| ≤ η ^ 4 * M := fun s => by
    rw [abs_mul, abs_of_pos (by positivity : 0 < η ^ 4)]
    exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
  have c0 : ctl (f (ω₀ + η * (j : ℝ) + η * (-2))) (f (ω₀ + η * (j : ℝ) + η * (-1))) (f (ω₀ + η * (j : ℝ) + η * 0)) ≤ t := by
    convert hc' (j - 1) using 3 <;> push_cast <;> ring
  have c1 : ctl (f (ω₀ + η * (j : ℝ) + η * (-1))) (f (ω₀ + η * (j : ℝ) + η * 0)) (f (ω₀ + η * (j : ℝ) + η * 1)) ≤ t := by
    convert hc' j using 3 <;> push_cast <;> ring
  have c2 : ctl (f (ω₀ + η * (j : ℝ) + η * 0)) (f (ω₀ + η * (j : ℝ) + η * 1)) (f (ω₀ + η * (j : ℝ) + η * 2)) ≤ t := by
    convert hc' (j + 1) using 3 <;> push_cast <;> ring
  have c3 : ctl (f (ω₀ + η * (j : ℝ) + η * 1)) (f (ω₀ + η * (j : ℝ) + η * 2)) (f (ω₀ + η * (j : ℝ) + η * 3)) ≤ t := by
    convert hc' (j + 2) using 3 <;> push_cast <;> ring
  have k := spline_unit_le hg hM' h0 h1 c0 c1 c2 c3
  simp only [hω] at k
  linarith
theorem le_of_cellLE {f F1 F2 F3 F4 : ℝ → ℝ} (h : Sound.TurnH.Chain4 f F1 F2 F3 F4) {M : ℝ} (hM : ∀ s : ℝ, |F4 s| ≤ M) (ω₀ t : ℝ) {η : ℝ}
    (hη : 0 < η) (hc : CellLE (fun j : ℤ => f (ω₀ + η * (j : ℝ))) t) (ω : ℝ) : f ω ≤ t + 3 / 128 * η ^ 4 * M := by
  have hv : ∀ j : ℤ, f (ω₀ + η * (j : ℝ)) ≤ t := fun j => (hc j).1
  have hc' : ∀ j : ℤ, ctl (f (ω₀ + η * ((j - 1 : ℤ) : ℝ))) (f (ω₀ + η * (j : ℝ))) (f (ω₀ + η * ((j + 1 : ℤ) : ℝ))) ≤ t := fun j => (hc j).2
  set j : ℤ := ⌊(ω - ω₀) / η⌋ with hj
  set u : ℝ := (ω - ω₀) / η - (j : ℝ) with hu
  have h0 : 0 ≤ u := by rw [hu]; linarith [Int.floor_le ((ω - ω₀) / η)]
  have h1 : u ≤ 1 := by rw [hu]; linarith [Int.lt_floor_add_one ((ω - ω₀) / η)]
  have hω : ω₀ + η * (j : ℝ) + η * u = ω := by
    rw [hu]
    field_simp
    ring
  have hg := h.comp_lin (ω₀ + η * (j : ℝ)) η
  have hM' : ∀ s : ℝ, |η ^ 4 * F4 (ω₀ + η * (j : ℝ) + η * s)| ≤ η ^ 4 * M := fun s => by
    rw [abs_mul, abs_of_pos (by positivity : 0 < η ^ 4)]
    exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
  have a0 : f (ω₀ + η * (j : ℝ) + η * 0) ≤ t := by
    convert hv j using 2
    ring
  have a1 : f (ω₀ + η * (j : ℝ) + η * 1) ≤ t := by
    convert hv (j + 1) using 2
    push_cast
    ring
  have c0 : ctl (f (ω₀ + η * (j : ℝ) + η * (-1))) (f (ω₀ + η * (j : ℝ) + η * 0)) (f (ω₀ + η * (j : ℝ) + η * 1)) ≤ t := by
    convert hc' j using 3 <;> push_cast <;> ring
  have c1 : ctl (f (ω₀ + η * (j : ℝ) + η * 0)) (f (ω₀ + η * (j : ℝ) + η * 1)) (f (ω₀ + η * (j : ℝ) + η * 2)) ≤ t := by
    convert hc' (j + 1) using 3 <;> push_cast <;> ring
  have k := spline_cell_le hg hM' h0 h1 a0 a1 c0 c1
  simp only [hω] at k
  linarith
end
end E99Hoop.Slim.S01
end

section -- Erdos99Lean.DiscPacking
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem card_le_of_separated_ball {X : Finset R2d}
    (hX : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → 1 ≤ dist p q) (c : R2d) (R : ℝ) (hR : 0 ≤ R)
    (hin : ∀ p ∈ X, dist p c < R) :
    (X.card : ℝ) ≤ (2 * R + 1) ^ 2 := by
  have hdisj : (X : Set R2d).PairwiseDisjoint (fun p => Metric.ball p (1 / 2 : ℝ)) := by
    intro p hp q hq hpq
    have h1 := hX p (Finset.mem_coe.1 hp) q (Finset.mem_coe.1 hq) hpq
    exact Metric.ball_disjoint_ball (by linarith)
  have hsub : (⋃ p ∈ X, Metric.ball p (1 / 2 : ℝ)) ⊆ Metric.ball c (R + 1 / 2) := by
    refine Set.iUnion₂_subset fun p hp => Metric.ball_subset_ball' ?_
    have := hin p hp
    linarith
  have hmeas := MeasureTheory.measure_biUnion_finset (μ := (MeasureTheory.volume : MeasureTheory.Measure R2d))
    hdisj (fun p _ => measurableSet_ball)
  have hle := MeasureTheory.measure_mono (μ := (MeasureTheory.volume : MeasureTheory.Measure R2d)) hsub
  rw [hmeas] at hle
  have hball : ∀ (x : R2d) (r : ℝ), 0 ≤ r →
      (MeasureTheory.volume : MeasureTheory.Measure R2d) (Metric.ball x r) =
        ENNReal.ofReal (r ^ 2) * (MeasureTheory.volume : MeasureTheory.Measure R2d) (Metric.ball 0 1) := by
    intro x r hr
    rw [MeasureTheory.Measure.addHaar_ball (MeasureTheory.volume : MeasureTheory.Measure R2d) x hr,
      finrank_euclideanSpace_fin]
  rw [Finset.sum_congr rfl (fun p _ => hball p (1 / 2) (by norm_num)), Finset.sum_const, nsmul_eq_mul,
    hball c (R + 1 / 2) (by linarith), ← mul_assoc] at hle
  have hm0 : (MeasureTheory.volume : MeasureTheory.Measure R2d) (Metric.ball 0 1) ≠ 0 :=
    (Metric.measure_ball_pos (MeasureTheory.volume : MeasureTheory.Measure R2d) (0 : R2d) one_pos).ne'
  have hmt : (MeasureTheory.volume : MeasureTheory.Measure R2d) (Metric.ball 0 1) ≠ ⊤ :=
    MeasureTheory.measure_ball_lt_top.ne
  have h2 := (ENNReal.mul_le_mul_iff_left hm0 hmt).1 hle
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  nlinarith
theorem card_coreDisc_le_sq {A : Finset R2d} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (x : R2d) (r : ℝ) (hr : 0 ≤ r) :
    ((coreDisc A x r).card : ℝ) ≤ (2 * r + 1) ^ 2 := by
  have hsub : coreDisc A x r ⊆ A := fun v hv => core_subset A ((mem_coreDisc A x r v).1 hv).1
  exact card_le_of_separated_ball (fun p hp q hq hpq => hsep p (hsub hp) q (hsub hq) hpq) x r hr
    (fun p hp => ((mem_coreDisc A x r p).1 hp).2)
theorem card_discEdges_le_sq {A : Finset R2d} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) (x : R2d) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ((discEdges A x ρ).card : ℝ) ≤ 2 * (2 * ρ + 3) ^ 2 - 4 := by
  rcases le_or_gt 2 (discEdges A x ρ).card with h2 | h2
  · have hE := card_discEdges_add_four_le hsep htf x ρ h2
    have hE' : ((discEdges A x ρ).card : ℝ) + 4 ≤ 2 * ((coreDisc A x (ρ + 1)).card : ℝ) := by
      exact_mod_cast hE
    have hN := card_coreDisc_le_sq hsep x (ρ + 1) (by linarith)
    nlinarith
  · have h1 : (discEdges A x ρ).card ≤ 1 := by omega
    have hE : ((discEdges A x ρ).card : ℝ) ≤ 1 := by exact_mod_cast h1
    nlinarith [sq_nonneg ρ]
theorem IsPinned.disc_faces_le_exact {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) (x : R2d) (ρ : ℝ)
    (hρ : 0 < ρ) (hT : ∀ t ∈ diamPoints A, ρ ≤ dist x t) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        dist (Erdos99.toC.symm z) x < ρ / 2) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      32 * ρ + 90 + 56 / ρ := by
  have hpos : 0 < 32 * ρ + 90 + 56 / ρ := by positivity
  rcases 𝓨.eq_empty_or_nonempty with h0 | hne
  · rw [h0, Finset.sum_empty]
    exact hpos.le
  have h := hA.disc_faces_sharp hsep htf x ρ hρ hT 𝓨 h𝓨 hne
  have hE := card_discEdges_le_sq hsep htf x ρ hρ.le
  have e : 32 * ρ + 90 + 56 / ρ = (32 * ρ ^ 2 + 90 * ρ + 56) / ρ := by
    field_simp
  rw [e, le_div_iff₀ hρ]
  nlinarith
theorem IsPinned.disc_faces_le_walls2_all {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) (x : R2d) (ρ : ℝ)
    (hρ : 0 < ρ) (hT : ∀ t ∈ diamPoints A, ρ ≤ dist x t) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        dist (Erdos99.toC.symm z) x < ρ / 2) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      32 * ρ + 96 + 72 / ρ := by
  have h := hA.disc_faces_le_exact hsep htf x ρ hρ hT 𝓨 h𝓨
  have h16 : 56 / ρ ≤ 72 / ρ := div_le_div_of_nonneg_right (by norm_num) hρ.le
  linarith
theorem IsNormalForm.disc_faces_le_walls2_all {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) (x : R2d) (ρ : ℝ)
    (hρ : 0 < ρ) (hT : ∀ t ∈ diamPoints A, ρ ≤ dist x t) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        dist (Erdos99.toC.symm z) x < ρ / 2) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      32 * ρ + 96 + 72 / ρ :=
  hA.isPinned.disc_faces_le_walls2_all hsep htf x ρ hρ hT 𝓨 h𝓨
theorem IsMinimalOptimum.disc_faces_le_walls2_all {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A)
    (x : R2d) (ρ : ℝ) (hρ : 0 < ρ) (hT : ∀ t ∈ diamPoints A, ρ ≤ dist x t) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        dist (Erdos99.toC.symm z) x < ρ / 2) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      32 * ρ + 96 + 72 / ρ :=
  h.isNormalForm.disc_faces_le_walls2_all h.isOptimal.sep h.triangleFree x ρ hρ hT 𝓨 h𝓨
end Erdos99Lean
end
