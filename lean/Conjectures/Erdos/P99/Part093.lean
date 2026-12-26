import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part008
import Conjectures.Erdos.P99.Part029
import Conjectures.Erdos.P99.Part032
import Conjectures.Erdos.P99.Part058
import Conjectures.Erdos.P99.Part080
import Conjectures.Erdos.P99.Part086
import Conjectures.Erdos.P99.Part087
import Conjectures.Erdos.P99.Part090
import Conjectures.Erdos.P99.Part091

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

section -- E99Hoop.ShortRun.FlatWindow
open scoped EuclideanGeometry
open Real
namespace E99Hoop
namespace ShortRun
open Rim Price
noncomputable section
namespace Fl
variable {A : Finset R2d} {H : RimData A} {δ : ℝ} {a : ℤ} {N : ℕ}
structure Near (H : RimData A) (δ : ℝ) (a : ℤ) (N : ℕ) : Prop where
  pos : 0 < δ
  le : δ ≤ 1 / 100
  one : (1 : ℝ) ≤ N
  big : 1000 * (N : ℝ) ≤ H.D
  up : ∀ j : ℕ, j ≤ 4 * N → H.α (a + j) - H.α a ≤ δ
  down : ∀ j : ℕ, j ≤ 4 * N → H.α a - H.α (a - j) ≤ δ
  polar : ∀ j : ℕ, j ≤ 4 * N → |H.φ (a + j) - (H.α a - π / 2)| ≤ δ
theorem exists_near (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) :
    ∃ ρ₀ > 0, ∃ N₀ : ℝ, ∀ (A : Finset R2d) (H : RimData A) (a : ℤ) (N : ℕ), N₀ ≤ N → (N : ℝ) ≤ ρ₀ * H.D → Near H δ a N := by
  refine ⟨δ / 100, by positivity, (14 / δ) ^ 4 + 1, fun A H a N h1 h2 => ?_⟩
  have hD := H.D_ge
  have hN : (1 : ℝ) ≤ N := by linarith [show 0 ≤ (14 / δ) ^ 4 by positivity]
  have h3 : δ / 100 * H.D ≤ H.D / 1000 := by nlinarith
  have hDN : (14 / δ) ^ 4 ≤ H.D := by nlinarith
  obtain ⟨s1, s2⟩ := sqrt_facts hD
  have h4 : 14 / δ ≤ √√H.D := by
    refine Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le ?_)
    rw [← pow_mul]
    exact hDN
  have h5 : 33 / 10 / √√H.D ≤ δ / 4 := by
    have h6 : 0 < 14 / δ := by positivity
    rw [div_le_iff₀ (h6.trans_le h4)]
    have h7 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ δ / 4)
    have h8 : δ / 4 * (14 / δ) = 14 / 4 := by field_simp
    linarith
  have h9 : 9 / √H.D ≤ 9 / 20 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) s1
  have hD0 : 0 < H.D := by linarith
  have key : ∀ (i : ℤ) (j : ℕ), j ≤ 4 * N → H.α (i + j) - H.α i ≤ 3 / 4 * δ := by
    intro i j hj
    have hj' : (j : ℝ) ≤ 4 * N := by exact_mod_cast hj
    have t1 := H.turn_le i j
    have t2 : 2 * (j : ℝ) / H.D ≤ 8 * δ / 100 := by
      rw [div_le_iff₀ hD0]
      linarith
    have t3 : 2 * (j : ℝ) / H.D * (1 + 9 / √H.D) ≤ 8 * δ / 100 * (1 + 9 / 20) := mul_le_mul t2 (by linarith) (by positivity) (by positivity)
    linarith
  refine ⟨hδ, hδ1, hN, by linarith, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · linarith [key a j hj]
  · have := key (a - j) j hj
    rw [sub_add_cancel] at this
    linarith
  · have h6 := abs_le.1 (H.polar.near (a + j))
    change -(33 / 10 / √√H.D) ≤ _ ∧ _ ≤ 33 / 10 / √√H.D at h6
    have h7 := key a j hj
    have h8 : H.α a ≤ H.α (a + j) := H.α_mono.monotone (by omega)
    rw [abs_le]
    constructor <;> linarith [h6.1, h6.2]
theorem cos_ge {x : ℝ} (hδ1 : δ ≤ 1 / 100) (hx : |x| ≤ δ) : 1 - δ ≤ Real.cos x := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := x)
  have h2 := abs_nonneg x
  have h3 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  nlinarith
theorem abs_sin_le' {x : ℝ} (hx : |x| ≤ δ) : |Real.sin x| ≤ δ := Real.abs_sin_le_abs.trans hx
namespace Near
variable (h : Near H δ a N)
include h
theorem fwd {j : ℕ} (hj : j ≤ 4 * N) : ((1 - δ) * j ≤ E99Hoop.pos (H.c a) (H.α a) (H.c (a + j)) ∧ E99Hoop.pos (H.c a) (H.α a) (H.c (a + j)) ≤ j) ∧
    0 ≤ lvl (H.c a) (H.α a) (H.c (a + j)) ∧ lvl (H.c a) (H.α a) (H.c (a + j)) ≤ δ * j := by
  have hr : ∀ i, a ≤ i → i < a + j → 0 ≤ H.α i - H.α a ∧ H.α i - H.α a ≤ δ := fun i h1 h2 => by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = a + m := ⟨(i - a).toNat, by omega⟩
    exact ⟨by linarith [H.α_mono.monotone (show a ≤ a + m by omega)], h.up m (by omega)⟩
  have hs : ∀ i, a ≤ i → i < a + j → 0 ≤ Real.sin (H.α i - H.α a) ∧ Real.sin (H.α i - H.α a) ≤ δ := fun i h1 h2 => by
    obtain ⟨h3, h4⟩ := hr i h1 h2
    have := h.le
    exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi h3 (by linarith [Real.pi_gt_three]), (Real.sin_le h3).trans h4⟩
  have e1 := H.angles.le_inner_chord (e (H.α a)) (1 - δ) a j fun i h1 h2 => by
    rw [inner_e_e]
    exact cos_ge h.le (abs_le.2 ⟨by linarith [(hr i h1 h2).1, h.pos], (hr i h1 h2).2⟩)
  have e2 := H.angles.le_inner_chord (-e (H.α a)) (-1) a j fun i h1 h2 => by
    rw [inner_neg_right, inner_e_e]
    linarith [Real.cos_le_one (H.α i - H.α a)]
  have e3 := H.angles.le_inner_chord (e (H.α a + π / 2)) 0 a j fun i h1 h2 => by
    rw [inner_e_e, ← sub_sub, Real.cos_sub_pi_div_two]
    exact (hs i h1 h2).1
  have e4 := H.angles.le_inner_chord (-e (H.α a + π / 2)) (-δ) a j fun i h1 h2 => by
    rw [inner_neg_right, inner_e_e, ← sub_sub, Real.cos_sub_pi_div_two]
    linarith [(hs i h1 h2).2]
  rw [inner_neg_right] at e2 e4
  change _ ≤ E99Hoop.pos (H.c a) (H.α a) (H.c (a + j)) at e1
  change _ ≤ -E99Hoop.pos (H.c a) (H.α a) (H.c (a + j)) at e2
  change _ ≤ lvl (H.c a) (H.α a) (H.c (a + j)) at e3
  change _ ≤ -lvl (H.c a) (H.α a) (H.c (a + j)) at e4
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
theorem bwd {j : ℕ} (hj : j ≤ 4 * N) : E99Hoop.pos (H.c a) (H.α a) (H.c (a - j)) ≤ -((1 - δ) * j) ∧
    0 ≤ lvl (H.c a) (H.α a) (H.c (a - j)) ∧ lvl (H.c a) (H.α a) (H.c (a - j)) ≤ δ * j := by
  have hr : ∀ i, a - j ≤ i → i < a - j + j → -δ ≤ H.α i - H.α a ∧ H.α i - H.α a ≤ 0 := fun i h1 h2 => by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = a - m := ⟨(a - i).toNat, by omega⟩
    exact ⟨by linarith [h.down m (by omega)], by linarith [H.α_mono.monotone (show a - m ≤ a by omega)]⟩
  have hs : ∀ i, a - j ≤ i → i < a - j + j → Real.sin (H.α i - H.α a) ≤ 0 ∧ -δ ≤ Real.sin (H.α i - H.α a) := fun i h1 h2 => by
    obtain ⟨h3, h4⟩ := hr i h1 h2
    have := h.le
    exact ⟨Real.sin_nonpos_of_nonpos_of_neg_pi_le h4 (by linarith [Real.pi_gt_three]),
      (abs_le.1 (abs_sin_le' (abs_le.2 ⟨h3, by linarith [h.pos]⟩))).1⟩
  have e1 := H.angles.le_inner_chord (e (H.α a)) (1 - δ) (a - j) j fun i h1 h2 => by
    rw [inner_e_e]
    exact cos_ge h.le (abs_le.2 ⟨(hr i h1 h2).1, by linarith [(hr i h1 h2).2, h.pos]⟩)
  have e3 := H.angles.le_inner_chord (e (H.α a + π / 2)) (-δ) (a - j) j fun i h1 h2 => by
    rw [inner_e_e, ← sub_sub, Real.cos_sub_pi_div_two]
    exact (hs i h1 h2).2
  have e4 := H.angles.le_inner_chord (-e (H.α a + π / 2)) 0 (a - j) j fun i h1 h2 => by
    rw [inner_neg_right, inner_e_e, ← sub_sub, Real.cos_sub_pi_div_two]
    linarith [(hs i h1 h2).1]
  rw [sub_add_cancel] at e1 e3 e4
  have hn : ∀ u : R2d, (inner ℝ (H.v (a : ZMod H.k) - H.v ((a - j : ℤ) : ZMod H.k)) u : ℝ) = -inner ℝ (H.c (a - j) - H.c a) u := fun u => by
    rw [← inner_neg_left, neg_sub]
    rfl
  rw [hn] at e1 e3 e4
  rw [inner_neg_right] at e4
  change _ ≤ -E99Hoop.pos (H.c a) (H.α a) (H.c (a - j)) at e1
  change _ ≤ -lvl (H.c a) (H.α a) (H.c (a - j)) at e3
  change _ ≤ - -lvl (H.c a) (H.α a) (H.c (a - j)) at e4
  exact ⟨by linarith, by linarith, by linarith⟩
theorem centre : |E99Hoop.pos (H.c a) (H.α a) H.o| ≤ H.D / 100 ∧ 2 / 5 * H.D ≤ lvl (H.c a) (H.α a) H.o := by
  obtain ⟨s1, s2⟩ := sqrt_facts H.D_ge
  obtain ⟨r1, r2⟩ := H.radius_bounds a
  have hD := H.D_ge
  change 20 ≤ √H.D at s1
  change √H.D ^ 2 = H.D at s2
  have s3 : √H.D ≤ H.D / 20 := by nlinarith
  have hη := h.polar 0 (by omega)
  rw [Nat.cast_zero, add_zero] at hη
  have ho : H.o - H.c a = -(‖H.c a - H.o‖ • e (H.φ a)) := by rw [← H.c_polar a, neg_sub]
  have hr : 0 ≤ ‖H.c a - H.o‖ := norm_nonneg _
  have hle := h.le
  constructor
  · rw [E99Hoop.pos, ho, inner_neg_left, real_inner_smul_left, inner_e_e, abs_neg, abs_mul, abs_of_nonneg hr,
      show H.φ a - H.α a = (H.φ a - (H.α a - π / 2)) - π / 2 by ring, Real.cos_sub_pi_div_two]
    have := mul_le_mul_of_nonneg_left ((abs_sin_le' hη).trans hle) hr
    linarith
  · rw [lvl, ho, inner_neg_left, real_inner_smul_left, inner_e_e, show H.φ a - (H.α a + π / 2) = (H.φ a - (H.α a - π / 2)) - π by ring, Real.cos_sub_pi]
    have := mul_le_mul_of_nonneg_left (cos_ge h.le hη) hr
    have h2 : ‖H.c a - H.o‖ * (1 - 1 / 100) ≤ ‖H.c a - H.o‖ * (1 - δ) := mul_le_mul_of_nonneg_left (by linarith) hr
    linarith
omit h in
theorem convex_hull : Convex ℝ (hull A) := convex_convexHull ℝ _
omit h in
theorem lvl_nonneg {z : R2d} (hz : z ∈ hull A) : 0 ≤ lvl (H.c a) (H.α a) z := by
  have h1 := H.side_normal a (left_mem_segment ℝ _ _) hz
  rw [show H.α a - π / 2 = H.α a + π / 2 - π by ring, show e (H.α a + π / 2 - π) = -e (H.α a + π / 2) by rw [← neg_eq_iff_eq_neg, ← e_add_pi, sub_add_cancel],
    inner_neg_right] at h1
  change -lvl (H.c a) (H.α a) z ≤ 0 at h1
  linarith
theorem mem_hull {z : R2d} (h1 : -(2 * (N : ℝ)) ≤ E99Hoop.pos (H.c a) (H.α a) z) (h2 : E99Hoop.pos (H.c a) (H.α a) z ≤ 3 * N) (h3 : 4 * δ * N ≤ lvl (H.c a) (H.α a) z)
    (h4 : lvl (H.c a) (H.α a) z ≤ N) : z ∈ hull A := by
  have hN := h.one
  have hb := h.big
  have hδ := h.le
  have hδ0 := h.pos
  obtain ⟨p1, p2, p3⟩ := h.bwd (j := 3 * N) (by omega)
  obtain ⟨⟨q1, q2⟩, q3, q4⟩ := h.fwd (j := 4 * N) (by omega)
  obtain ⟨o1, o2⟩ := h.centre
  push_cast at p1 p2 p3 q1 q2 q3 q4
  have hδN : δ * N ≤ 1 / 100 * N := mul_le_mul_of_nonneg_right hδ (by linarith)
  have hδN0 : 0 ≤ δ * N := by positivity
  obtain ⟨s, s0, s1, hs, hsx⟩ := exists_at_pos (z₀ := H.c a) (φ := H.α a) (x := E99Hoop.pos (H.c a) (H.α a) z) convex_hull (H.c_mem_hull (a - (3 * N : ℕ)))
    (H.c_mem_hull (a + (4 * N : ℕ))) (by push_cast; linarith) (by push_cast; linarith)
  have hw : pt (H.c a) (H.α a) (E99Hoop.pos (H.c a) (H.α a) z) (lvl (H.c a) (H.α a) H.o) ∈ hull A := by
    refine H.round.inside ?_
    rw [Metric.mem_closedBall]
    refine (dist_le_pos_lvl (H.c a) (H.α a) _ _).trans ?_
    rw [pos_pt, lvl_pt, sub_self, abs_zero, add_zero]
    change _ ≤ H.D / 2 - 11 / 10 * √H.D
    obtain ⟨t1, t2⟩ := sqrt_facts H.D_ge
    change 20 ≤ √H.D at t1
    change √H.D ^ 2 = H.D at t2
    have t3 : √H.D ≤ H.D / 20 := by nlinarith
    have t4 := abs_le.1 o1
    rw [abs_le]
    constructor <;> linarith [t4.1, t4.2]
  refine mem_of_between (z₀ := H.c a) (φ := H.α a) convex_hull hs hw hsx (pos_pt _ _ _ _) ?_ ?_
  · rw [lvl_comb]
    push_cast
    have e1 := mul_le_mul_of_nonneg_left (show lvl (H.c a) (H.α a) (H.c (a - 3 * N)) ≤ 4 * δ * N by linarith) (by linarith : 0 ≤ 1 - s)
    have e2 := mul_le_mul_of_nonneg_left (show lvl (H.c a) (H.α a) (H.c (a + 4 * N)) ≤ 4 * δ * N by linarith) s0
    linarith
  · rw [lvl_pt]
    linarith
theorem depth_ge {z : R2d} (h1 : -(N : ℝ) ≤ E99Hoop.pos (H.c a) (H.α a) z) (h2 : E99Hoop.pos (H.c a) (H.α a) z ≤ 2 * N) (h4 : lvl (H.c a) (H.α a) z ≤ N / 2) :
    lvl (H.c a) (H.α a) z - 4 * δ * N ≤ depth A z := by
  refine le_depth H.frontier_nonempty fun y hy => ?_
  rw [Metric.mem_ball] at hy
  have h5 := abs_le.1 ((abs_pos_sub_le (H.c a) (H.α a) y z).trans hy.le)
  have h6 := abs_le.1 ((abs_lvl_sub_le (H.c a) (H.α a) y z).trans hy.le)
  have hδN : 0 ≤ 4 * δ * N := by have := h.pos; positivity
  exact h.mem_hull (by linarith [h5.1]) (by linarith [h5.2]) (by linarith [h6.1]) (by linarith [h6.2])
omit h in
theorem depth_le_lvl {z : R2d} (hz : z ∈ hull A) : depth A z ≤ lvl (H.c a) (H.α a) z := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine (Rim.depth_le (w := pt (H.c a) (H.α a) (E99Hoop.pos (H.c a) (H.α a) z) (-ε)) hz fun hw => ?_).trans ?_
  · have := lvl_nonneg (H := H) (a := a) hw
    rw [lvl_pt] at this
    linarith
  · refine (dist_le_pos_lvl (H.c a) (H.α a) _ _).trans ?_
    have := lvl_nonneg (H := H) (a := a) hz
    rw [pos_pt, lvl_pt, sub_self, abs_zero, zero_add, sub_neg_eq_add, abs_of_nonneg (by linarith)]
omit h in
theorem inner_turn (w : R2d) (x η : ℝ) : (inner ℝ (e (x + η)) w : ℝ) = Real.cos η * inner ℝ w (e x) + Real.sin η * inner ℝ w (e (x + π / 2)) := by
  simp only [inner_eq, e_zero_coord, e_one_coord, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  rw [Real.cos_add, Real.sin_add]
  ring
theorem cross_near {z : R2d} {j : ℕ} (hj : j ≤ 4 * N) (h1 : |E99Hoop.pos (H.c a) (H.α a) z| ≤ 2 * N) (h3 : 0 ≤ lvl (H.c a) (H.α a) z)
    (h4 : lvl (H.c a) (H.α a) z ≤ N / 2) : |cross (e (H.φ (a + j))) (z - H.o) - (E99Hoop.pos (H.c a) (H.α a) z - j)| ≤ 12 * δ * N := by
  have hj' : (j : ℝ) ≤ 4 * N := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have hN := h.one
  have hδ := h.le
  have hδ0 := h.pos
  obtain ⟨⟨q1, q2⟩, q3, q4⟩ := h.fwd hj
  have hη := h.polar j hj
  have h5 : cross (e (H.φ (a + j))) (z - H.o) = cross (e (H.φ (a + j))) (z - H.c (a + j)) := by
    rw [show z - H.o = (z - H.c (a + j)) + (H.c (a + j) - H.o) by abel, cross_add_right, H.c_polar, cross_smul_right, cross_self, mul_zero, add_zero]
  set η := H.φ (a + j) - (H.α a - π / 2) with hηd
  have h6 : cross (e (H.φ (a + j))) (z - H.c (a + j)) = Real.cos η * (E99Hoop.pos (H.c a) (H.α a) z - E99Hoop.pos (H.c a) (H.α a) (H.c (a + j))) +
      Real.sin η * (lvl (H.c a) (H.α a) z - lvl (H.c a) (H.α a) (H.c (a + j))) := by
    rw [← inner_J_left, J_e, show H.φ (a + j) + π / 2 = H.α a + η by rw [hηd]; ring, inner_turn]
    have hsub : ∀ u : R2d, (inner ℝ (z - H.c (a + j)) u : ℝ) = inner ℝ (z - H.c a) u - inner ℝ (H.c (a + j) - H.c a) u := fun u => by
      rw [← inner_sub_left, sub_sub_sub_cancel_right]
    rw [hsub, hsub]
    rfl
  rw [h5, h6]
  set P := E99Hoop.pos (H.c a) (H.α a) z
  set Pj := E99Hoop.pos (H.c a) (H.α a) (H.c (a + j))
  set L := lvl (H.c a) (H.α a) z
  set Lj := lvl (H.c a) (H.α a) (H.c (a + j))
  have hδj : δ * j ≤ 4 * δ * N := by nlinarith
  have hδN : δ * N ≤ 1 / 100 * N := mul_le_mul_of_nonneg_right hδ (by linarith)
  have c1 := cos_ge hδ hη
  have c2 := Real.cos_le_one η
  have b1 := abs_le.1 h1
  have hX : |P - Pj| ≤ 6 * N := abs_le.2 ⟨by linarith [b1.1], by nlinarith [b1.2]⟩
  have hY : |L - Lj| ≤ N := abs_le.2 ⟨by linarith, by linarith⟩
  have t1 : |(Real.cos η - 1) * (P - Pj)| ≤ δ * (6 * N) := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) hX (abs_nonneg _) hδ0.le
  have t2 : |Real.sin η * (L - Lj)| ≤ δ * N := by
    rw [abs_mul]
    exact mul_le_mul (abs_sin_le' hη) hY (abs_nonneg _) hδ0.le
  have t3 := abs_le.1 t1
  have t4 := abs_le.1 t2
  rw [abs_le]
  constructor <;> linarith [t3.1, t3.2, t4.1, t4.2]
theorem in_column {κ : ℝ} (hκ : 40 * δ ≤ κ) (hκN : 20 ≤ κ * N) {u v : ℕ} {z : R2d} (huv : u + v ≤ N) (h1 : u + κ * N ≤ E99Hoop.pos (H.c a) (H.α a) z)
    (h2 : E99Hoop.pos (H.c a) (H.α a) z ≤ u + v - κ * N) (h3 : 0 ≤ lvl (H.c a) (H.α a) z) (h4 : lvl (H.c a) (H.α a) z ≤ N / 2) :
    z ∈ sector H.o (H.φ (a + u)) (H.φ (a + u + v)) ∧ z ∈ H.ends (a + u) v := by
  have huv' : (u : ℝ) + v ≤ N := by exact_mod_cast huv
  have hu0 : (0 : ℝ) ≤ u := u.cast_nonneg
  have hv0 : (0 : ℝ) ≤ v := v.cast_nonneg
  have hN := h.one
  have hP : |E99Hoop.pos (H.c a) (H.α a) z| ≤ 2 * N := abs_le.2 ⟨by linarith, by linarith⟩
  have hδN : 40 * (δ * N) ≤ κ * N := by nlinarith
  have k1 := abs_le.1 (h.cross_near (j := u) (by omega) hP h3 h4)
  have k2 := abs_le.1 (h.cross_near (j := u + v) (by omega) hP h3 h4)
  have hcast : a + ((u + v : ℕ) : ℤ) = a + u + v := by push_cast; ring
  have p1 := abs_le.1 (h.polar u (by omega))
  have p2 := abs_le.1 (h.polar (u + v) (by omega))
  rw [hcast] at k2 p2
  push_cast at k2
  have hv : (0 : ℝ) < v := by linarith
  have hv1 : 0 < v := by exact_mod_cast hv
  have hδ := h.le
  have hpi := Real.pi_gt_three
  refine ⟨mem_sector (H.φ_mono (by omega)) (by linarith [p1.1, p2.2]) (by linarith [k1.1]) ?_, ?_, ?_⟩
  · rw [cross_swap]
    linarith [k2.2]
  · refine le_infDist_ray (H.c_polar _) ?_
    exact le_abs.2 (Or.inl (by linarith [k1.1]))
  · refine le_infDist_ray (H.c_polar _) ?_
    exact le_abs.2 (Or.inr (by linarith [k2.2]))
theorem flat {κ : ℝ} (hκ : 40 * δ ≤ κ) (hκN : 20 ≤ κ * N) : Flat H κ a N := by
  have hN := h.one
  have hδ0 := h.pos
  have hδN : 40 * (δ * N) ≤ κ * N := by nlinarith
  have hδN0 : 0 ≤ δ * N := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u v z huv h1 h2 h3 h4
    have huv' : (u : ℝ) + v ≤ N := by exact_mod_cast huv
    have hu0 : (0 : ℝ) ≤ u := u.cast_nonneg
    obtain ⟨c1, c2⟩ := h.in_column hκ hκN huv h1 h2 (by linarith) (by linarith)
    have hz : z ∈ hull A := h.mem_hull (by linarith) (by linarith) (by linarith) (by linarith)
    have d1 := h.depth_ge (z := z) (by linarith) (by linarith) (by linarith)
    have d2 := depth_le_lvl (H := H) (a := a) hz
    exact ⟨⟨hz, c1, by linarith, by linarith⟩, c2⟩
  · intro u v z y huv h1 h2 hz h3 h4 h5
    have d2 := depth_le_lvl (H := H) (a := a) hz
    exact ⟨hz, (h.in_column hκ hκN huv h1 h2 (lvl_nonneg hz) (by linarith)).1, depth_nonneg z, by linarith⟩
  · intro z hz _ _
    linarith [lvl_nonneg (H := H) (a := a) hz]
  · intro j hj
    have hj' : (j : ℝ) ≤ N := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
    obtain ⟨⟨q1, q2⟩, q3, q4⟩ := h.fwd (j := j) (by omega)
    have hδj : δ * j ≤ δ * N := mul_le_mul_of_nonneg_left hj' hδ0.le
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · intro j hj
    exact ⟨by linarith [H.α_mono.monotone (show a ≤ a + j by omega)], by linarith [h.up j (by omega)]⟩
end Near
end Fl
theorem flatWindow : FlatWindow := by
  intro κ hκ hκ1
  obtain ⟨ρ₀, hρ, N₀, h⟩ := Fl.exists_near (δ := κ / 40) (by positivity) (by linarith)
  refine ⟨ρ₀, hρ, max N₀ (20 / κ), fun A H a N h1 h2 => ?_⟩
  refine (h A H a N ((le_max_left _ _).trans h1) h2).flat (by linarith) ?_
  have := (div_le_iff₀ hκ).1 ((le_max_right _ _).trans h1)
  linarith
end
end ShortRun
end E99Hoop
end

section -- E99Hoop.ShortRun.Parts
open scoped EuclideanGeometry Topology
open Real MeasureTheory Filter
namespace E99Hoop
namespace ShortRun
open Rim Price
noncomputable section
def scaled (S : ℝ) (U : Set R2d) : Set R2d := {z | S⁻¹ • z ∈ U}
def FluxLe (b : ℝ) (G : Set R2d) (μ : Measure R2d) (E : Set R2d) : Prop :=
  ∀ f : R2d → ℝ, Dens.IsTest G f → (∀ z, 0 ≤ f z) → ∀ v : R2d, ‖v‖ ≤ 1 → |∫ z in E, fderiv ℝ f z v| ≤ 1 / b * ∫ z, f z ∂μ
def BlockFlux (b : ℝ) : Prop :=
  ∀ (Y : ℕ → Finset R2d) (tri : ℕ → Finset (Finset R2d)) (S d : ℕ → ℝ) (G : Set R2d) (B : ℝ), IsOpen G → Bornology.IsBounded G → (∀ n, Sep (Y n : Set R2d)) →
    (∀ n, IsDelaunay (Y n) (tri n)) → (∀ n, ∀ T ∈ tri n, AdmissibleF T) → Tendsto S atTop atTop → (∀ n, scaled (S n) G ⊆ hull (Y n)) →
    (∀ n, exIn (tri n) (scaled (S n) G) ≤ B * S n) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : Measure R2d, IsFiniteMeasure μ ∧ ∃ E : Set R2d, MeasurableSet E ∧ E ⊆ G ∧ FluxLe b G μ E ∧
      (∀ U : Set R2d, IsOpen U → U ⊆ G → ∀ δ > 0, ∀ᶠ n in atTop, (μ.real U - δ) * S (φ n) ≤ exIn (tri (φ n)) (scaled (S (φ n)) U)) ∧
      (∀ᵐ x, x ∈ E → ∀ σ > 0, ∀ ε > 0, ∃ s₀ > 0, ∀ s, 0 < s → s ≤ s₀ → ∃ C : ℝ, ∀ᶠ n in atTop, ∃ (θ : ℝ) (o : R2d),
        Fits (unitLattice θ o) (Y (φ n) : Set R2d) (Metric.closedBall (S (φ n) • x) (S (φ n) * s)) σ (ε * (S (φ n) * s) ^ 2) ∧ S (φ n) * tiltDist θ (d (φ n)) ≤ C) ∧
      (∀ᵐ x, x ∈ G \ E → ∀ σ > 0, ∀ ε > 0, ∃ s₀ > 0, ∀ s, 0 < s → s ≤ s₀ → ∀ C : ℝ, ∀ᶠ n in atTop, ∃ (θ : ℝ) (o : R2d),
        Fits (unitLattice θ o) (Y (φ n) : Set R2d) (Metric.closedBall (S (φ n) • x) (S (φ n) * s)) σ (ε * (S (φ n) * s) ^ 2) ∧ C ≤ S (φ n) * tiltDist θ (d (φ n)))
def box (t₁ t₂ y₁ y₂ : ℝ) : Set R2d := {z | (t₁ < z 0 ∧ z 0 < t₂) ∧ y₁ < z 1 ∧ z 1 < y₂}
def ColumnVar : Prop :=
  ∀ (b : ℝ) (μ : Measure R2d) (E : Set R2d) (t₁ t₂ y₁ y₂ : ℝ), 0 < b → IsFiniteMeasure μ → MeasurableSet E → t₁ < t₂ → y₁ < y₂ → FluxLe b (box t₁ t₂ y₁ y₂) μ E →
    (∀ T : Set ℝ, MeasurableSet T → T ⊆ Set.Ioo t₁ t₂ →
      (∀ᵐ t, t ∈ T → volume {y ∈ Set.Ioo y₁ y₂ | !₂[t, y] ∈ E} ≠ 0 ∧ volume {y ∈ Set.Ioo y₁ y₂ | !₂[t, y] ∉ E} ≠ 0) →
      b * volume.real T ≤ μ.real (box t₁ t₂ y₁ y₂)) ∧
    (∀ T : Set ℝ, MeasurableSet T → T ⊆ Set.Ioo y₁ y₂ →
      (∀ᵐ y, y ∈ T → volume {t ∈ Set.Ioo t₁ t₂ | !₂[t, y] ∈ E} ≠ 0 ∧ volume {t ∈ Set.Ioo t₁ t₂ | !₂[t, y] ∉ E} ≠ 0) →
      b * volume.real T ≤ μ.real (box t₁ t₂ y₁ y₂))
end
end ShortRun
end E99Hoop
end

section -- E99Hoop.Block.CalibFn
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Block.Ca
noncomputable section
def up (a b t : ℝ) : ℝ := Real.smoothTransition ((t - a) / (b - a))
variable {a b t : ℝ}
theorem up_contDiff (a b : ℝ) : ContDiff ℝ 1 (up a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
theorem up_diff (a b : ℝ) : Differentiable ℝ (up a b) := (up_contDiff a b).differentiable one_ne_zero
theorem up_nonneg (a b t : ℝ) : 0 ≤ up a b t := Real.smoothTransition.nonneg _
theorem up_le_one (a b t : ℝ) : up a b t ≤ 1 := Real.smoothTransition.le_one _
theorem up_zero (h : a < b) (ht : t ≤ a) : up a b t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
theorem up_one (h : a < b) (ht : b ≤ t) : up a b t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
theorem up_mono (h : a < b) : Monotone (up a b) := fun s t hst =>
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))
theorem deriv_up_nonneg (h : a < b) (t : ℝ) : 0 ≤ deriv (up a b) t := (up_mono h).deriv_nonneg
theorem deriv_up_left (h : a < b) (ht : t ≤ a) : deriv (up a b) t = 0 := by
  refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => ?_)
  rw [up_zero h ht]
  exact up_nonneg a b s
theorem deriv_up_right (h : a < b) (ht : b ≤ t) : deriv (up a b) t = 0 := by
  refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s => ?_)
  rw [up_one h ht]
  exact up_le_one a b s
theorem deriv_up_continuous (a b : ℝ) : Continuous (deriv (up a b)) := (up_contDiff a b).continuous_deriv le_rfl
theorem exists_deriv_up_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ a b t : ℝ, a < b → deriv (up a b) t ≤ C / (b - a) := by
  have hc : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn (hc.continuous_deriv le_rfl).continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by constructor <;> norm_num))
  refine ⟨C, hC0, fun a b t h => ?_⟩
  have hab : 0 < b - a := by linarith
  by_cases h1 : t ≤ a
  · rw [deriv_up_left h h1]
    positivity
  by_cases h2 : b ≤ t
  · rw [deriv_up_right h h2]
    positivity
  push Not at h1 h2
  have h3 : HasDerivAt (fun t : ℝ => (t - a) / (b - a)) (1 / (b - a)) t := ((hasDerivAt_id t).sub_const a).div_const _
  have h4 := ((hc.differentiable one_ne_zero) ((t - a) / (b - a))).hasDerivAt.comp t h3
  have h5 : deriv (up a b) t = deriv Real.smoothTransition ((t - a) / (b - a)) * (1 / (b - a)) := h4.deriv
  have h6 := hC ((t - a) / (b - a)) ⟨div_nonneg (by linarith) hab.le, (div_le_one hab).2 (by linarith)⟩
  rw [h5, mul_one_div]
  exact div_le_div_of_nonneg_right ((le_abs_self _).trans h6) hab.le
theorem integral_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {l r : ℝ} (hlr : l ≤ r) : ∫ t in Set.Ioo l r, deriv f t = f r - f l := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlr]
  exact intervalIntegral.integral_deriv_eq_sub (fun x _ => hf.differentiable one_ne_zero x)
    ((hf.continuous_deriv le_rfl).intervalIntegrable _ _)
theorem integrable_Ioo {f : ℝ → ℝ} (hf : Continuous f) (l r : ℝ) : IntegrableOn f (Set.Ioo l r) :=
  (hf.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
theorem isFrame_e (φ : ℝ) : Dens.IsFrame (e φ) (e (φ + π / 2)) := by
  obtain ⟨τ, hτ⟩ := Dens.exists_frame (norm_e (φ + π / 2))
  have h0 : (inner ℝ (e φ) (e (φ + π / 2)) : ℝ) = 0 := by
    rw [inner_e_e, sub_add_cancel_left, Real.cos_neg, Real.cos_pi_div_two]
  have h1 := hτ.expand (e φ)
  rw [real_inner_comm (e φ) (e (φ + π / 2)), h0, zero_smul, add_zero] at h1
  set c : ℝ := inner ℝ τ (e φ) with hc
  have h2 : c = 1 ∨ c = -1 := by
    have := congrArg norm h1
    rw [norm_smul, hτ.norm_left, norm_e, mul_one, Real.norm_eq_abs] at this
    exact eq_or_eq_neg_of_abs_eq this.symm
  have hcc : c * c = 1 := by rcases h2 with h | h <;> rw [h] <;> norm_num
  refine ⟨norm_e _, norm_e _, h0, fun z => ?_, ?_⟩
  · have h3 : (inner ℝ (e φ) z : ℝ) • e φ = (inner ℝ τ z : ℝ) • τ := by
      rw [h1, real_inner_smul_left, smul_smul, show c * inner ℝ τ z * c = c * c * inner ℝ τ z by ring, hcc, one_mul]
    rw [h3]
    exact hτ.expand z
  · rcases h2 with h | h
    · rw [h1, h, one_smul]
      exact hτ.mp
    · have h4 : MeasurePreserving (fun p : ℝ × ℝ => (-p.1, p.2)) volume volume :=
        (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id volume)
      have h5 := hτ.mp.comp h4
      convert h5 using 1
      ext1 p
      simp only [Function.comp_apply]
      rw [h1, h]
      module
theorem continuous_pos (φ : ℝ) : Continuous (pos 0 φ) := (continuous_id.sub continuous_const).inner continuous_const
theorem continuous_lvl (φ : ℝ) : Continuous (lvl 0 φ) := (continuous_id.sub continuous_const).inner continuous_const
def rect (φ l r c d : ℝ) : Set R2d := {z | pos 0 φ z ∈ Set.Ioo l r ∧ lvl 0 φ z ∈ Set.Ioo c d}
theorem isOpen_rect (φ l r c d : ℝ) : IsOpen (rect φ l r c d) :=
  (isOpen_Ioo.preimage (continuous_pos φ)).inter (isOpen_Ioo.preimage (continuous_lvl φ))
theorem integral_rect (φ l r c d : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ z in rect φ l r c d, f (pos 0 φ z) * g (lvl 0 φ z) = (∫ t in Set.Ioo l r, f t) * ∫ t in Set.Ioo c d, g t := by
  have hF := isFrame_e φ
  have hm := (isOpen_rect φ l r c d).measurableSet
  have hFm : Continuous fun z => f (pos 0 φ z) * g (lvl 0 φ z) := (hf.comp (continuous_pos φ)).mul (hg.comp (continuous_lvl φ))
  have hp : ∀ p : ℝ × ℝ, pos 0 φ (p.1 • e φ + p.2 • e (φ + π / 2)) = p.1 := fun p => by rw [pos, sub_zero, hF.inner_left]
  have hl : ∀ p : ℝ × ℝ, lvl 0 φ (p.1 • e φ + p.2 • e (φ + π / 2)) = p.2 := fun p => by rw [lvl, sub_zero, hF.inner_right]
  have h1 : ∫ z, (rect φ l r c d).indicator (fun z => f (pos 0 φ z) * g (lvl 0 φ z)) z =
      ∫ p : ℝ × ℝ, (rect φ l r c d).indicator (fun z => f (pos 0 φ z) * g (lvl 0 φ z)) (p.1 • e φ + p.2 • e (φ + π / 2)) := by
    rw [← integral_map (μ := volume) hF.mp.measurable.aemeasurable (by rw [hF.mp.map_eq]; exact (hFm.stronglyMeasurable.indicator hm).aestronglyMeasurable),
      hF.mp.map_eq]
  have h2 : ∀ p : ℝ × ℝ, (rect φ l r c d).indicator (fun z => f (pos 0 φ z) * g (lvl 0 φ z)) (p.1 • e φ + p.2 • e (φ + π / 2)) =
      (Set.Ioo l r ×ˢ Set.Ioo c d).indicator (fun p : ℝ × ℝ => f p.1 * g p.2) p := by
    intro p
    have h3 : p.1 • e φ + p.2 • e (φ + π / 2) ∈ rect φ l r c d ↔ p ∈ Set.Ioo l r ×ˢ Set.Ioo c d := by
      rw [rect, Set.mem_ofPred_eq, hp, hl]
      rfl
    by_cases h : p ∈ Set.Ioo l r ×ˢ Set.Ioo c d
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (h3.2 h), hp, hl]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h (h3.1 h')]
  rw [← integral_indicator hm, h1]
  simp_rw [h2]
  rw [integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo), Measure.volume_eq_prod, setIntegral_prod_mul]
end
end E99Hoop.Block.Ca
end

section -- E99Hoop.Block.GeoDefs
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Block
noncomputable section
def HullLocal : Prop :=
  ∀ (S : Runs) (M ε : ℝ), 0 < M → 0 < ε → ∀ᶠ n in atTop, ∀ z : R2d, |pos (S.o n) S.φ z| ≤ M * S.R n →
    (-(M * S.R n) ≤ lvl (S.o n) S.φ z → lvl (S.o n) S.φ z ≤ -(ε * S.R n) → z ∈ hull (S.A n)) ∧ (z ∈ hull (S.A n) → lvl (S.o n) S.φ z ≤ ε * S.R n)
def Column : Prop :=
  ∀ (S : Runs) (M ε : ℝ), 0 < M → 0 < ε → ∀ᶠ n in atTop, ∀ z ∈ hull (S.A n), ε * S.R n ≤ pos (S.o n) S.φ z → pos (S.o n) S.φ z ≤ (S.lam - ε) * S.R n →
    -(M * S.R n) ≤ lvl (S.o n) S.φ z →
    z ∈ Rim.sector (S.H n).o ((S.H n).φ (S.a n)) ((S.H n).φ (S.a n + S.N n)) ∧ z ∈ (S.H n).ends (S.a n) (S.N n) ∧ |depth (S.A n) z + lvl (S.o n) S.φ z| ≤ ε * S.R n
def SideDir : Prop :=
  ∀ S : Runs, ∃ K : ℝ, 0 ≤ K ∧ ∀ (M ε : ℝ), 0 < M → 0 < ε → ∀ᶠ n in atTop, ∀ q ∈ S.A n, ∀ γ : ℝ, q + e γ ∈ S.A n →
    ε * S.R n ≤ pos (S.o n) S.φ q → pos (S.o n) S.φ q ≤ (S.lam - ε) * S.R n → -(M * S.R n) ≤ lvl (S.o n) S.φ q → S.R n * tiltDist γ (S.β n) ≤ K
def FlatRim : Prop :=
  ∀ S : Runs, ∃ K : ℝ, 0 < K ∧ ∀ (x ρ ε : ℝ), 0 < x → x < S.lam → 0 < ρ → 2 * ρ ≤ x → 2 * ρ ≤ S.lam - x → 0 < ε → ∀ᶠ n in atTop, ∃ (z₀ : R2d) (φ' : ℝ) (m : ℕ),
    dist z₀ (S.o n + (S.R n * x) • e S.φ) ≤ ε * S.R n ∧ dist (e φ') (e S.φ) ≤ ε ∧ S.R n * tiltDist φ' (S.β n) ≤ K ∧
    (∀ z ∈ hull (S.A n), |pos z₀ φ' z| ≤ S.R n * ρ / 2 + 10 → lvl z₀ φ' z ≤ K * ρ) ∧
    slab z₀ φ' (S.R n * ρ / 2 + 10) (-(S.R n * ρ)) (-(K * ρ)) ⊆ hull (S.A n) ∧
    |S.R n * ρ - m| ≤ ε * S.R n * ρ ∧
    (m : ℝ) ≤ {q ∈ (S.A n : Set R2d) | |pos z₀ φ' q| ≤ S.R n * ρ / 2 ∧ q ∈ frontier (hull (S.A n)) ∧ -(K * ρ) ≤ lvl z₀ φ' q}.ncard
end
end E99Hoop.Block
end

section -- E99Hoop.Slim.S12.Statements
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Slim.S12
noncomputable section
def RimFlat : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ η₀ > 0, ∀ τ₀ : ℝ, NoCoincidence τ₀ → ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ r > 0, ∃ R₁ : ℝ,
    ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (ℓ k m θ τ x₀ : ℝ) (o : R2d), Sep (Y : Set R2d) → IsDelaunay Y 𝒯 → (∀ T ∈ 𝒯, AdmissibleF T) →
      R₁ ≤ k → 4 * k ≤ ℓ → 0 ≤ m →
      (∀ z ∈ hull Y, |z 0| ≤ ℓ / 2 + 10 → z 1 ≤ k + 1 + η) →
      (∀ z : R2d, |z 0| ≤ ℓ / 2 + 10 → -(3 * k) ≤ z 1 → z 1 ≤ k + 1 - η → z ∈ hull Y) →
      Fits (unitLattice θ o) (Y : Set R2d) (slab 0 0 (ℓ / 2 + 10) (10 - 3 * k) (-k)) η m →
      (∀ j : ℤ, |j + x₀| ≤ ℓ / 2 + 2 → ∃ q ∈ Y, q ∈ frontier (hull Y) ∧ |q 0 - (j + x₀)| ≤ η ∧ k + 1 - η ≤ q 1) →
      |τ - τ₀| ≤ r → tiltDist θ τ ≤ 10 * η / ℓ →
      eRim τ * ℓ ≤ exIn 𝒯 (slab 0 0 (ℓ / 2) (-(3 * k)) (k + 1 + η)) + C * (√η * ℓ + m / k + k + 1)
def RimSlab : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ η₀ > 0, ∀ τ₀ : ℝ, NoCoincidence τ₀ → ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ r > 0, ∃ R₁ : ℝ,
    ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (z₀ : R2d) (φ ℓ k m θ τ x₀ : ℝ) (o : R2d), Sep (Y : Set R2d) → IsDelaunay Y 𝒯 → (∀ T ∈ 𝒯, AdmissibleF T) →
      R₁ ≤ k → 4 * k ≤ ℓ → 0 ≤ m →
      (∀ z ∈ hull Y, |pos z₀ φ z| ≤ ℓ / 2 + 10 → lvl z₀ φ z ≤ η) →
      slab z₀ φ (ℓ / 2 + 10) (-(4 * k + 1)) (-η) ⊆ hull Y →
      Fits (unitLattice θ o) (Y : Set R2d) (slab z₀ φ (ℓ / 2 + 10) (9 - 4 * k) (-(2 * k + 1))) η m →
      (∀ j : ℤ, |j + x₀| ≤ ℓ / 2 + 2 → ∃ q ∈ Y, q ∈ frontier (hull Y) ∧ |pos z₀ φ q - (j + x₀)| ≤ η ∧ -η ≤ lvl z₀ φ q) →
      |τ - τ₀| ≤ r → tiltDist (θ - φ) τ ≤ 10 * η / ℓ →
      eRim τ * ℓ ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) (-(4 * k + 1)) η) + C * (√η * ℓ + m / k + k + 1)
def SkinCount : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℝ) (o : R2d) (X : Set R2d) (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (T K s N : ℝ),
    0 ≤ T → 1 ≤ K → 1 ≤ N → IsWallBelow (unitLattice τ o) X T → Sep (Y : Set R2d) → IsDelaunay Y 𝒯 →
    CleanOn 𝒯 {z | (s - 20 ≤ z 0 ∧ z 0 ≤ s + N + 20) ∧ -(T + K + 20) ≤ z 1 ∧ z 1 ≤ 20} →
    (∀ p : R2d, s - 20 ≤ p 0 → p 0 ≤ s + N + 20 → -(T + K + 20) ≤ p 1 → p 1 ≤ 20 →
      (p ∈ X ∨ p ∈ unitLattice 0 0 ∧ 0 < p 1 → p ∈ Y) ∧ (p ∈ Y → p 1 < -(T + 2) → p ∈ unitLattice τ o) ∧ (p ∈ Y → 2 ≤ p 1 → p ∈ unitLattice 0 0)) →
    exIn 𝒯 {z | (s ≤ z 0 ∧ z 0 ≤ s + N) ∧ -(T + 8) ≤ z 1 ∧ z 1 ≤ 8} ≤ stretchCost X T K s N + C * (N / K + T + K + 1)
def WallWindow : Prop :=
  ∀ (τ c : ℝ) (o : R2d) (X : Set R2d), HasRow X → CostLE (unitLattice τ o) X c → ∀ δ κ B M : ℝ, 0 < δ → 0 < κ → κ ≤ B →
    ∃ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (z₀ : R2d) (ℓ : ℝ), M ≤ ℓ ∧ 1 ≤ ℓ ∧ Sep (Y : Set R2d) ∧ IsDelaunay Y 𝒯 ∧
      CleanOn 𝒯 (slab z₀ 0 (ℓ / 2 + 10) (-(B * ℓ) - 10) (B * ℓ + 10)) ∧
      (∀ y ∈ slab z₀ 0 (ℓ / 2 + 10) (κ * ℓ) (B * ℓ + 10), y ∈ Y ↔ y ∈ unitLattice 0 0) ∧
      (∀ y ∈ slab z₀ 0 (ℓ / 2 + 10) (-(B * ℓ) - 10) (-(κ * ℓ)), y ∈ Y ↔ y ∈ unitLattice τ o) ∧
      (∀ T ∈ 𝒯, centroid T ∈ slab z₀ 0 (ℓ / 2) (-(B * ℓ)) (B * ℓ) → κ * ℓ ≤ |lvl z₀ 0 (centroid T)| → exF T = 0) ∧
      exIn 𝒯 (slab z₀ 0 (ℓ / 2) (-(B * ℓ)) (B * ℓ)) ≤ (c + δ) * ℓ
def EAt30 : Prop := ∀ ε > 0, ∃ x₀ > 0, ∀ x : ℝ, |x| ≤ x₀ → cStar - ε ≤ eRim (π / 6 + x)
def FlatRun : Prop :=
  ∃ C : ℝ, ∃ η₀ > 0, ∀ τ₀ : ℝ, NoCoincidence τ₀ → ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ r > 0, ∃ R₁ : ℝ,
    ∀ (A : Finset R2d) (H : Rim.RimData A) (a : ℤ) (N : ℕ) (h β d τ θ W : ℝ) (p : R2d), R₁ ≤ h * N → (N : ℝ) ≤ H.D / 4 → 0 < h → h ≤ 1 / 8 →
      0 < d → H.c (a + N) - H.c a = d • e β → (∀ i, a ≤ i → i < a + N → |H.α i - β| ≤ η / N) →
      Fits (unitLattice θ p) (A : Set R2d) (H.band a N (h * N) (2 * h * N) ∩ H.ends a N) η (η * h * (N : ℝ) ^ 2) →
      tiltDist τ τ₀ ≤ 2 * r → tiltDist θ (β - τ) ≤ 10 * η / N → W ≤ 1 / 2 → W ≤ eRim τ →
      (W - C * (h + √η)) * N ≤ H.cost h a N
def ShortRun : Prop :=
  ∃ C : ℝ, ∃ η₀ > 0, ∀ ι : ℝ, 0 < ι → ι ≤ 1 / 100 → ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ τ₀ : ℝ, NoCoincidence τ₀ → ∃ r > 0, ∃ N₀ : ℝ, ∀ K : ℝ, ∃ s₀ > 0,
    ∀ (A : Finset R2d) (H : Rim.RimData A) (a : ℤ) (N : ℕ) (i : ℤ) (θ τ W : ℝ) (p : R2d), N₀ ≤ N → (N : ℝ) ≤ s₀ * √H.D → H.turn a N ≤ K * N / H.D →
      H.FitsStrip ι (ι * η) a N θ p → a ≤ i → i < a + N → tiltDist (H.α i - θ) τ₀ ≤ r → tiltDist τ (H.α i - θ) ≤ 5 * η / N → W ≤ 1 / 2 → W ≤ eRim τ →
      (W - C * (ι + √η)) * N ≤ H.cost ι a N
def RimOwn : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ η₀ > 0, ∀ τ₀ : ℝ, NoCoincidence τ₀ → ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ r > 0,
    ∀ (S : Block.Runs) (ι : ℝ) (θ τ : ℕ → ℝ) (B : Block.Blk S ι θ) (x : R2d) (D W B₀ : ℝ), 0 < ι → Block.RimPoint S ι B.μ (B.K.E B.p) x →
      Tendsto (fun r : ℝ => B.μ.real (Metric.closedBall x r) / (2 * r)) (𝓝[>] 0) (𝓝 D) →
      (∀ n, tiltDist (S.β n - θ n) τ₀ ≤ r) → (∀ n, S.R n * tiltDist (τ n) (S.β n - θ n) ≤ B₀) → W ≤ 1 / 2 → (∀ᶠ n in atTop, W ≤ eRim (τ n)) →
      W - C * √η ≤ D
def BlockPrice (b : ℝ) : Prop :=
  ∃ C : ℝ, ∀ ι : ℝ, 0 < ι → ι ≤ 1 / 100 → ∃ η₀ > 0, ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ τ₀ : ℝ, NoCoincidence τ₀ → ∃ r > 0, ∃ ϑ > 0,
    ∀ K Λ B : ℝ, ∃ D₀ : ℝ, ∀ (A : Finset R2d) (H : Rim.RimData A) (a : ℤ) (N : ℕ) (i : ℤ) (θ τ W : ℝ) (p : R2d), D₀ ≤ H.D →
      √H.D ≤ Λ * N → (N : ℝ) ≤ Λ * √H.D → H.turn a N ≤ K * N / H.D → H.Clean ι ϑ a N → H.FitsStrip ι (ι * η) a N θ p →
      a ≤ i → i < a + N → tiltDist (H.α i - θ) τ₀ ≤ r → √H.D * tiltDist τ (H.α i - θ) ≤ B → 0 ≤ W → W ≤ √3 * b → W ≤ eRim τ →
      (W - C * (ι + √η)) * N ≤ H.cost ι a N
def ExcFew (u : ℝ → ℝ) : Prop :=
  ∀ᵐ τ₀ : ℝ, NoCoincidence τ₀ ∧ ∀ ε > 0, ∃ ρ₁ > 0, ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₁ → ∃ D₀ : ℝ,
    ∀ (A : Finset R2d) (H : Rim.RimData A) (a : ℤ) (N : ℕ) (θr : ℝ), D₀ ≤ H.D → ρ / 2 * H.D ≤ N → (N : ℝ) ≤ ρ * H.D →
      (∀ j, a ≤ j → j < a + N → tiltDist (H.α j - θr) τ₀ ≤ 3 * ρ) →
      ∃ V : Finset ℤ, (V.card : ℝ) ≤ ε * N ∧ ∀ j, a ≤ j → j < a + N → j ∉ V →
        ∃ τ, √H.D * tiltDist τ (H.α j - θr) ≤ 1 ∧ u τ₀ - ε ≤ u τ
def RimAll (b : ℝ) : Prop :=
  ∀ u : ℝ → ℝ, Measurable u → (∀ τ (k : ℤ), u (τ + k * (π / 3)) = u τ) → (∀ τ, 0 ≤ u τ) → (∀ τ, u τ ≤ eRim τ) →
    ∀ A : ℕ → Finset R2d, HoopSeq A → ∀ (L : HoopLimit A) (i : L.ι), ∀ᵐ α, α ∈ L.K i → min (u (L.tilt i α)) (√3 * b) ≤ L.a α
end
end E99Hoop.Slim.S12
end

section -- E99Hoop.Lattice.ConcStep
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Lat
noncomputable section
theorem sum_net (θ : ℝ) (x : R2d) (r : ℝ) (f : R2d → ℝ) : ∑ z ∈ net θ x r, f z = ∑ n ∈ HX r, f (nd θ x n) := by
  classical
  rw [net, Finset.sum_image fun _ _ _ _ h => (netFacts θ x r).2.2.2 h]
theorem goodOn_of_nodes {Y : Set R2d} {θ : ℝ} {o : R2d} {θ₁ : ℝ} {x : R2d} {r m : ℝ} (f : G → ℝ) (h0 : ∀ n ∈ HX r, 0 ≤ f n)
    (h1 : ∀ n ∈ HX r, LocFit Y (nd θ₁ x n) θ o (f n)) (hm : ∑ n ∈ HX r, f n ≤ m) : GoodOn Y θ o (net θ₁ x r) m := by
  classical
  have hinj := (netFacts θ₁ x r).2.2.2
  refine ⟨fun z => f (Function.invFun (nd θ₁ x) z), ?_, ?_⟩
  · intro z hz
    rw [net, Finset.mem_image] at hz
    obtain ⟨n, hn, rfl⟩ := hz
    simp only [Function.leftInverse_invFun hinj n]
    exact ⟨h0 n hn, h1 n hn⟩
  · rw [sum_net]
    simp only [Function.leftInverse_invFun hinj _]
    exact hm
theorem norm_e_sub_le (a b : ℝ) : ‖e a - e b‖ ≤ |a - b| := by
  have h1 : ‖e a - e b‖ ^ 2 = 2 - 2 * Real.cos (a - b) := by
    rw [norm_sq_eq, Real.cos_sub]
    simp only [PiLp.sub_apply, e_zero_coord, e_one_coord]
    linear_combination Real.sin_sq_add_cos_sq a + Real.sin_sq_add_cos_sq b
  have h2 := Real.one_sub_sq_div_two_le_cos (x := a - b)
  refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
  rw [h1, sq_abs]
  linarith
theorem dist_nd_turn (θ ω : ℝ) (x : R2d) {n : G} {r : ℝ} (hr : 0 ≤ r) (hn : n ∈ HX r) : dist (nd (θ + ω) x n) (nd θ x n) ≤ 2 * r * |ω| := by
  obtain ⟨h1, h2⟩ := HX_coord hn
  have e1 : nd (θ + ω) x n - nd θ x n = (n.1 : ℝ) • (dv (θ + ω) 0 - dv θ 0) + (n.2 : ℝ) • (dv (θ + ω) 1 - dv θ 1) := by
    rw [nd, nd]
    module
  have h3 : ∀ i, ‖dv (θ + ω) i - dv θ i‖ ≤ |ω| := fun i => by
    rw [dv, dv]
    refine (norm_e_sub_le _ _).trans (le_of_eq ?_)
    congr 1
    ring
  rw [dist_eq_norm, e1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have a1 := mul_le_mul h1 (h3 0) (norm_nonneg _) (by positivity)
  have a2 := mul_le_mul h2 (h3 1) (norm_nonneg _) (by positivity)
  have a3 : 0 ≤ r * |ω| := by positivity
  linarith
theorem cover_turn {θ ω : ℝ} {x : R2d} {r s : ℝ} (hr : 0 ≤ r) (hω : 2 * r * |ω| ≤ 1) (hs : r + 16 ≤ s) :
    ∀ z ∈ net (θ + ω) x r, ∀ w : R2d, dist w z ≤ 6 → ∃ a ∈ net θ x s, dist w a ≤ 1 := by
  classical
  intro z hz w hw
  rw [net, Finset.mem_image] at hz
  obtain ⟨n, hn, rfl⟩ := hz
  obtain ⟨p, hp, hwp⟩ := unitLattice_cover (θ + π / 2) x w
  obtain ⟨k, rfl⟩ := exists_nd_of_mem hp
  refine ⟨nd θ x k, Finset.mem_image_of_mem _ ?_, hwp⟩
  have h1 := dist_nd_turn θ ω x hr hn
  have h2 : dist (nd θ x k) (nd θ x n) ≤ 8 := by
    have t1 := dist_triangle (nd θ x k) w (nd θ x n)
    have t2 := dist_triangle w (nd (θ + ω) x n) (nd θ x n)
    rw [dist_comm (nd θ x k) w] at t1
    linarith
  have h3 := hN_le_dist θ x (k - n)
  have h4 : dist (nd θ x (k - n)) x = dist (nd θ x k) (nd θ x n) := by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    simp only [nd, Prod.fst_sub, Prod.snd_sub]
    push_cast
    module
  rw [h4] at h3
  have h5 := hN_add n (k - n)
  rw [add_sub_cancel] at h5
  have h6 : (hN k : ℝ) ≤ hN n + hN (k - n) := by exact_mod_cast h5
  rw [mem_HX] at hn ⊢
  linarith
theorem sum_succ_le {f : G → ℝ} (hf : ∀ n, 0 ≤ f n) (j : Fin 3) {r s : ℝ} (h : r + 2 ≤ s) : ∑ n ∈ HX r, f (n + E j) ≤ ∑ n ∈ HX s, f n := by
  refine sum_shift_le f hf (E j) ?_
  have := hN_smul_E 1 j
  rw [one_smul] at this
  rw [this]
  push_cast
  linarith
set_option maxHeartbeats 800000 in
theorem conc_step : ∃ ε₁ > 0, ∃ Λ₁ : ℝ, 0 < Λ₁ ∧ ∀ B : ℝ, 1 ≤ B → ∃ C κ₀ : ℝ, 0 ≤ C ∧ 0 < κ₀ ∧ ∀ κ R r' : ℝ, 0 < κ → κ ≤ κ₀ → 1 ≤ B * κ * R → 1600 ≤ R →
    0 ≤ r' → r' ≤ 101 / 100 * R →
    ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (x : R2d) (θ : ℝ) (o : R2d), Sep (Y : Set R2d) → IsDelaunay Y 𝒯 → CleanOn 𝒯 (Metric.closedBall x R) →
    Λ₁ * exMeet 𝒯 (Metric.closedBall x R) ≤ κ ^ 2 * R → GoodOn Y θ o (net θ x R) (ε₁ * R ^ 2) →
    ∃ (θ' : ℝ) (o' : R2d), GoodOn Y θ' o' (net θ' x r') (C * (κ * R ^ 2)) := by
  obtain ⟨Kw, hKw, hwav⟩ := wavesExist locRigid coverOfClean
  obtain ⟨Cs, hCs, hsum⟩ := sumLocEx
  obtain ⟨Kt, hKt, hturn⟩ := turnLattice
  obtain ⟨Ct, hCt, htrans⟩ := transfer
  obtain ⟨ε₀, hε₀, habs⟩ := abs_step
  have hKw0 : 0 < Kw := by linarith
  refine ⟨ε₀ / (2 * Kw), by positivity, Kw * Cs + 1, by positivity, fun B hB => ?_⟩
  obtain ⟨C0, κ₀, hC0, hκ₀, hstep⟩ := habs B hB
  have hB0 : 0 < B := by linarith
  set C1 : ℝ := C0 + 7 * (Kt * 2 * B) with hC1
  have hC10 : 0 ≤ C1 := by positivity
  refine ⟨Ct * (Kw * (12 * C1 + 1)), min κ₀ (min 1 (ε₀ / (2 * Kw))), by positivity, by positivity, ?_⟩
  intro κ R r' hκ hκ0 hR hR16 hr0 hr' Y 𝒯 x θ o hY hD hcl hex hgood
  have k1 : κ ≤ κ₀ := hκ0.trans (min_le_left _ _)
  have k2 : κ ≤ 1 := hκ0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have k3 : κ ≤ ε₀ / (2 * Kw) := hκ0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hR0 : 0 < R := by linarith
  have hsub : Metric.closedBall x (3 / 5 * (6 / 5 * R) + 62) ⊆ Metric.closedBall x R := Metric.closedBall_subset_closedBall (by linarith)
  have hcl' : CleanOn 𝒯 (Metric.closedBall x (3 / 5 * (6 / 5 * R) + 62)) := WB.CleanOn.mono hcl hsub
  obtain ⟨δ, u, μ, hW, hμ, hfit, hconv⟩ := hwav Y 𝒯 x θ o (6 / 5 * R) (by linarith) hY hD hcl'
  have hex0 : 0 ≤ exMeet 𝒯 (Metric.closedBall x R) := exMeet_nonneg hcl
  have hM : ∑ n ∈ HX (6 / 5 * R), μ n ≤ κ ^ 2 * R := by
    refine le_trans ?_ hex
    rw [Finset.sum_congr rfl hμ, ← Finset.mul_sum]
    have h1 := hsum Y 𝒯 x θ (6 / 5 * R) (by linarith) hD hcl'
    have h2 := WB.exMeet_mono hcl hsub
    calc Kw * _ ≤ Kw * (Cs * exMeet 𝒯 (Metric.closedBall x R)) := by
          refine mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hCs)) hKw0.le
      _ ≤ _ := by linarith
  have hκR : κ ^ 2 * R ≤ κ * R ^ 2 := by
    calc κ ^ 2 * R = κ * (κ * R) := by ring
      _ ≤ κ * (1 * R * R) := by
        have : κ * R ≤ 1 * R * R := by nlinarith
        gcongr
      _ = _ := by ring
  have hin : ∀ {s : ℝ}, s ≤ 6 / 5 * R → ∑ n ∈ HX s, μ n ≤ κ ^ 2 * R := fun hs =>
    (Finset.sum_le_sum_of_subset_of_nonneg (HX_mono hs) fun n _ _ => hW.nonneg n).trans hM
  have hone : ∀ i, ∑ n ∈ HX R, ‖wv δ u i n - 1‖ ≤ ε₀ * R ^ 2 := by
    intro i
    obtain ⟨d, hd1, hd2⟩ := hgood
    rw [sum_net] at hd2
    have h1 : ∀ n ∈ HX R, ‖wv δ u i n - 1‖ ≤ Kw * (d (nd θ x n) + μ n) := by
      intro n hn
      have hz : nd θ x n ∈ net θ x R := mem_net.2 ⟨n, hn, rfl⟩
      exact (hfit n (HX_mono (by linarith) hn) _ (hd1 _ hz).1 (hd1 _ hz).2).2 i
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have h2 := hin (s := R) (by linarith)
    have h3 : κ * R ^ 2 ≤ ε₀ / (2 * Kw) * R ^ 2 := by gcongr
    calc Kw * _ ≤ Kw * (ε₀ / (2 * Kw) * R ^ 2 + ε₀ / (2 * Kw) * R ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hKw0.le
          linarith
      _ = ε₀ * R ^ 2 := by field_simp; ring
  obtain ⟨l, c, hc1, hc2, hl, hs⟩ := hstep κ R hκ k1 hR δ u μ hW hM hone
  have hl1 : |l| ≤ 1 / 100 := by
    refine le_trans ?_ hl
    exact le_mul_of_one_le_right (abs_nonneg l) (by linarith)
  obtain ⟨ω, o', hω, hrel⟩ := hturn θ o x l c hl1 hc1 hc2
  have hl2 : l ^ 2 * R ≤ B * κ := by
    have a1 : l ^ 2 * R * R ≤ B * κ * R := by
      calc l ^ 2 * R * R = (|l| * R) ^ 2 := by rw [mul_pow, sq_abs]; ring
        _ ≤ 1 := pow_le_one₀ (by positivity) (hl.trans (by norm_num))
        _ ≤ _ := hR
    exact le_of_mul_le_mul_right a1 hR0
  set T : G → ℝ := fun n => ∑ i, ‖wv δ u i n - rel θ o (θ + ω) o' i (nd θ x n)‖ with hT
  have hT0 : ∀ n, 0 ≤ T n := fun n => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hTi : ∀ i n, ‖wv δ u i n - rel θ o (θ + ω) o' i (nd θ x n)‖ ≤ T n := fun i n =>
    Finset.single_le_sum (f := fun i => ‖wv δ u i n - rel θ o (θ + ω) o' i (nd θ x n)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have hTs : ∑ n ∈ HX (105 / 100 * R), T n ≤ 3 * C1 * (κ * R ^ 2) := by
    rw [hT, Finset.sum_comm]
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ∑ n ∈ HX (105 / 100 * R), ‖wv δ u i n - rel θ o (θ + ω) o' i (nd θ x n)‖ ≤ C1 * (κ * R ^ 2) := by
      intro i _
      have h2 : ∀ n ∈ HX (105 / 100 * R), ‖wv δ u i n - rel θ o (θ + ω) o' i (nd θ x n)‖ ≤ ‖wv δ u i n - plane l c i n‖ + Kt * 2 * (B * κ) := by
        intro n hn
        refine (norm_sub_le_norm_sub_add_norm_sub _ (plane l c i n) _).trans (add_le_add le_rfl ?_)
        rw [norm_sub_rev]
        refine (hrel n i).trans ?_
        rw [mem_HX] at hn
        calc Kt * l ^ 2 * hN n ≤ Kt * l ^ 2 * (2 * R) := by gcongr; linarith
          _ = Kt * 2 * (l ^ 2 * R) := by ring
          _ ≤ _ := by gcongr
      refine (Finset.sum_le_sum h2).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have h3 := card_HX_le (r := 105 / 100 * R) (by linarith)
      have h4 : ((HX (105 / 100 * R)).card : ℝ) ≤ 7 * R ^ 2 := by nlinarith
      have h5 : ((HX (105 / 100 * R)).card : ℝ) * (Kt * 2 * (B * κ)) ≤ 7 * R ^ 2 * (Kt * 2 * (B * κ)) := by gcongr
      have := hs i
      rw [hC1]
      linarith
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  clear_value T
  have hsz : ∀ j, ∀ n ∈ HX (104 / 100 * R), n + E j ∈ HX (105 / 100 * R) := by
    intro j n hn
    have := add_smul_E_mem hn 1 j
    rw [one_smul] at this
    exact HX_mono (by push_cast; linarith) this
  have hgood' : GoodOn Y (θ + ω) o' (net θ x (104 / 100 * R)) (Kw * (12 * C1 + 1) * (κ * R ^ 2)) := by
    refine goodOn_of_nodes (fun n => Kw * ((T n + ∑ j, T (n + E j)) + μ n)) (fun n _ => ?_) (fun n hn => ?_) ?_
    · exact mul_nonneg hKw0.le (add_nonneg (add_nonneg (hT0 n) (Finset.sum_nonneg fun _ _ => hT0 _)) (hW.nonneg n))
    · have hs0 : 0 ≤ ∑ j, T (n + E j) := Finset.sum_nonneg fun _ _ => hT0 _
      refine hconv (θ + ω) o' ?_ n (HX_mono (by linarith) hn) (fun j => HX_mono (by linarith) (hsz j n hn)) _ (add_nonneg (hT0 n) hs0) (fun i => ?_) (fun i j => ?_)
      · rw [add_sub_cancel_left]
        exact hω.trans hl1
      · exact (hTi i n).trans (le_add_of_nonneg_right hs0)
      · refine (hTi i (n + E j)).trans ?_
        have := Finset.single_le_sum (f := fun j => T (n + E j)) (fun _ _ => hT0 _) (Finset.mem_univ j)
        have := hT0 n
        linarith
    · rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
      have a1 : ∑ n ∈ HX (104 / 100 * R), T n ≤ 3 * C1 * (κ * R ^ 2) :=
        (Finset.sum_le_sum_of_subset_of_nonneg (HX_mono (by linarith)) fun n _ _ => hT0 n).trans hTs
      have a2 : ∀ j ∈ (Finset.univ : Finset (Fin 3)), ∑ n ∈ HX (104 / 100 * R), T (n + E j) ≤ 3 * C1 * (κ * R ^ 2) := fun j _ =>
        (sum_succ_le hT0 j (s := 105 / 100 * R) (by linarith)).trans hTs
      have a3 := Finset.sum_le_sum a2
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at a3
      have a4 := hin (s := 104 / 100 * R) (by linarith)
      push_cast at a3
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hKw0.le
      linarith
  refine ⟨θ + ω, o', ?_⟩
  have hfin := htrans Y (θ + ω) o' (net θ x (104 / 100 * R)) (net (θ + ω) x r') _ (netFacts _ _ _).1 (netFacts _ _ _).1
    (cover_turn hr0 (by
      calc 2 * r' * |ω| ≤ 2 * (101 / 100 * R) * |l| := by gcongr
        _ = 202 / 100 * (|l| * R) := by ring
        _ ≤ 202 / 100 * (1 / 100) := by gcongr
        _ ≤ 1 := by norm_num) (by linarith)) hgood'
  rw [← mul_assoc] at hfin
  exact hfin
end
end E99Hoop.Lat
end

section -- E99Hoop.Lattice.Explicit
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Lat
noncomputable section
theorem exists_cover {η r : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hr : 0 ≤ r) (hr1 : r ≤ 1) : ∃ P : Finset R2d, (P : Set R2d) ⊆ Metric.closedBall 0 r ∧
    Metric.closedBall (0 : R2d) r ⊆ ⋃ x ∈ P, Metric.ball x η ∧ (P.card : ℝ) ≤ 121 / η ^ 2 := by
  classical
  have hsep := sep_unitLattice 0 (0 : R2d)
  have hfin := hsep.finite_inter (U := Metric.closedBall (0 : R2d) (4 / η + 1)) Metric.isBounded_closedBall
  let f : R2d → R2d := fun p => if h : ∃ w ∈ Metric.closedBall (0 : R2d) r, dist w ((η / 4) • p) ≤ η / 4 then h.choose else 0
  have hf0 : ∀ p, f p ∈ Metric.closedBall (0 : R2d) r := by
    intro p
    by_cases h : ∃ w ∈ Metric.closedBall (0 : R2d) r, dist w ((η / 4) • p) ≤ η / 4
    · simp only [f, dif_pos h]
      exact h.choose_spec.1
    · simp only [f, dif_neg h]
      exact Metric.mem_closedBall_self hr
  have hf1 : ∀ p, (∃ w ∈ Metric.closedBall (0 : R2d) r, dist w ((η / 4) • p) ≤ η / 4) → dist (f p) ((η / 4) • p) ≤ η / 4 := by
    intro p h
    simp only [f, dif_pos h]
    exact h.choose_spec.2
  refine ⟨hfin.toFinset.image f, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact hf0 p
  · intro x hx
    obtain ⟨p, hp, hd⟩ := unitLattice_cover 0 (0 : R2d) ((4 / η) • x)
    have h1 : dist x ((η / 4) • p) ≤ η / 4 := by
      have e1 : x - (η / 4) • p = (η / 4) • ((4 / η) • x - p) := by
        rw [smul_sub, smul_smul, show η / 4 * (4 / η) = 1 by field_simp, one_smul]
      rw [dist_eq_norm, e1, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
      exact mul_le_of_le_one_right (by positivity) hd
    have h2 : p ∈ Metric.closedBall (0 : R2d) (4 / η + 1) := by
      rw [Metric.mem_closedBall]
      have h3 : dist ((4 / η) • x) 0 ≤ 4 / η := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
        have : ‖x‖ ≤ 1 := by
          rw [Metric.mem_closedBall, dist_zero_right] at hx
          exact hx.trans hr1
        exact mul_le_of_le_one_right (by positivity) this
      have := dist_triangle_left p 0 ((4 / η) • x)
      linarith
    refine Set.mem_iUnion₂.2 ⟨f p, Finset.mem_image_of_mem f (hfin.mem_toFinset.2 ⟨hp, h2⟩), ?_⟩
    have h3 := hf1 p ⟨x, hx, h1⟩
    rw [Metric.mem_ball]
    linarith [dist_triangle_right x (f p) ((η / 4) • p)]
  · have h1 : (hfin.toFinset.card : ℝ) ≤ (2 * (4 / η + 1) + 1) ^ 2 :=
      card_le_of_sep (hsep.mono fun p hp => (hfin.mem_toFinset.1 (Finset.mem_coe.1 hp)).1) (z := 0) (by positivity)
        fun p hp => (hfin.mem_toFinset.1 hp).2
    have h2 : ((hfin.toFinset.image f).card : ℝ) ≤ hfin.toFinset.card := by exact_mod_cast Finset.card_image_le
    have h3 : 2 * (4 / η + 1) + 1 ≤ 11 / η := by
      have : 1 ≤ 1 / η := by rwa [le_div_iff₀ hη, one_mul]
      have e1 : 2 * (4 / η + 1) + 1 = 8 * (1 / η) + 3 := by ring
      have e2 : 11 / η = 11 * (1 / η) := by ring
      linarith
    calc _ ≤ (2 * (4 / η + 1) + 1) ^ 2 := h2.trans h1
      _ ≤ (11 / η) ^ 2 := by gcongr
      _ = 121 / η ^ 2 := by rw [div_pow]; norm_num
def CoreD2Explicit : Prop := ∃ c > 0, ∃ C > 0, ∀ σ ε : ℝ, 0 < σ → σ ≤ 1 → 0 < ε → ε ≤ 1 → ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (p : R2d) (H : ℝ),
  C / (σ * ε) ≤ H → Sep (Y : Set R2d) → IsDelaunay Y 𝒯 → CleanOn 𝒯 (Metric.closedBall p H) → exMeet 𝒯 (Metric.closedBall p H) ≤ c * (σ * ε) ^ 2 * H →
  ∃ (θ : ℝ) (o : R2d), Fits (unitLattice θ o) Y (Metric.closedBall p (H / 10)) σ (ε * H ^ 2)
def OneLatticeDiskExplicit : Prop := ∃ c > 0, ∃ C > 0, ∀ σ ε : ℝ, 0 < σ → σ ≤ 1 → 0 < ε → ε ≤ 1 →
  ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (p : R2d) (H : ℝ), C / (σ * ε ^ 6) ≤ H → Sep (Y : Set R2d) → IsDelaunay Y 𝒯 → CleanOn 𝒯 (Metric.closedBall p H) →
  exMeet 𝒯 (Metric.closedBall p H) ≤ c * (σ ^ 2 * ε ^ 11) * H → ∃ (θ : ℝ) (o : R2d), Fits (unitLattice θ o) Y (Metric.closedBall p H) σ (ε * H ^ 2)
theorem disk_explicit (h : CoreD2Explicit) : OneLatticeDiskExplicit := by
  obtain ⟨c, hc, C, hC, h⟩ := h
  obtain ⟨k, hk, hkd⟩ : ∃ k > (0 : ℝ), k = 1 / (24000000 * 320 ^ 4) := ⟨_, by positivity, rfl⟩
  refine ⟨c * k ^ 2 / 32, by positivity, 32 * C / k + 100000000000, by positivity, ?_⟩
  intro σ ε hσ hσ1 hε hε1 Y 𝒯 p H hH hY hD hcl hex
  obtain ⟨η, hη⟩ : ∃ η, η = ε / 320 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1 / 320 := by rw [hη]; linarith
  have hη2 : η ^ 2 ≤ 1 / 102400 := by
    calc η ^ 2 ≤ (1 / 320) ^ 2 := by gcongr
      _ = _ := by norm_num
  obtain ⟨P, hPs, hPc, hPn⟩ := exists_cover (r := 1 - ε / 32) hη0 (by linarith) (by linarith) (by linarith)
  obtain ⟨n, hn1, hn3⟩ : ∃ n : ℕ, 2 / η ≤ (n : ℝ) ∧ (n : ℝ) < 2 / η + 1 := ⟨⌈2 / η⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have hσε : 0 < σ * ε ^ 6 := by positivity
  have he5 : σ * η ^ 2 / 40000 * (ε * η ^ 2 / 600) = k * (σ * ε ^ 5) := by rw [hη, hkd]; ring
  have g1 : σ * η ^ 2 / 40000 * (2 * (1152 * ((n : ℝ) + 1) / η) + 25) ≤ σ / 4 := by
    have h0 : 320 ≤ 1 / η := by
      rw [le_div_iff₀ hη0]
      linarith
    have h1 : (n : ℝ) + 1 ≤ 4 / η := by
      have e1 : 4 / η = 2 / η + 2 * (1 / η) := by ring
      linarith
    have h2 : 2 * (1152 * ((n : ℝ) + 1) / η) + 25 ≤ 9241 / η ^ 2 := by
      have h3 : 1152 * ((n : ℝ) + 1) / η ≤ 1152 * (4 / η) / η := by gcongr
      have h4 : 1 ≤ 1 / η ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have e1 : 1152 * (4 / η) / η = 4608 * (1 / η ^ 2) := by
        field_simp
        norm_num
      have e2 : 9241 / η ^ 2 = 9241 * (1 / η ^ 2) := by ring
      linarith
    calc _ ≤ σ * η ^ 2 / 40000 * (9241 / η ^ 2) := by gcongr
      _ = σ * (9241 / 40000) := by field_simp
      _ ≤ σ / 4 := by linarith
  have g2 : ε * η ^ 2 / 600 ≤ 1 / 40000 := by
    have h1 : ε * η ^ 2 ≤ 1 * (1 / 102400) := by gcongr
    linarith
  have g3 : (P.card : ℝ) * (ε * η ^ 2 / 600) ≤ ε / 4 := by
    calc (P.card : ℝ) * (ε * η ^ 2 / 600) ≤ 121 / η ^ 2 * (ε * η ^ 2 / 600) := by gcongr
      _ = ε * (121 / 600) := by field_simp
      _ ≤ ε / 4 := by linarith
  have s1 : σ * η ^ 2 / 40000 ≤ 1 := by
    have h1 : σ * η ^ 2 ≤ 1 * (1 / 102400) := by gcongr
    linarith
  have g4 : 1 + |C / (k * (σ * ε ^ 5))| / (ε / 32) + 200 / η + 64 * P.card / ε + 32 / ε ≤ H := by
    refine le_trans ?_ hH
    have pw : ∀ m : ℕ, m ≤ 6 → 1 / ε ^ m ≤ 1 / (σ * ε ^ 6) := by
      intro m hm
      refine one_div_le_one_div_of_le hσε ?_
      calc σ * ε ^ 6 ≤ 1 * ε ^ 6 := by gcongr
        _ = ε ^ 6 := one_mul _
        _ ≤ ε ^ m := pow_le_pow_of_le_one hε.le hε1 hm
    have t1 : |C / (k * (σ * ε ^ 5))| / (ε / 32) = 32 * C / k * (1 / (σ * ε ^ 6)) := by
      rw [abs_of_pos (by positivity)]
      field_simp
    have t2 : 200 / η = 64000 * (1 / ε ^ 1) := by
      rw [hη]
      field_simp
      norm_num
    have t3 : 64 * (P.card : ℝ) / ε ≤ 792985600 * (1 / ε ^ 3) := by
      calc 64 * (P.card : ℝ) / ε ≤ 64 * (121 / η ^ 2) / ε := by gcongr
        _ = _ := by
          rw [hη]
          field_simp
          norm_num
    have t4 : 32 / ε = 32 * (1 / ε ^ 1) := by
      rw [pow_one]
      ring
    have e1 : (32 * C / k + 100000000000) / (σ * ε ^ 6) = 32 * C / k * (1 / (σ * ε ^ 6)) + 100000000000 * (1 / (σ * ε ^ 6)) := by ring
    rw [t1, t2, t4, e1]
    have p0 := pw 0 (by norm_num)
    rw [pow_zero, div_one] at p0
    have p1 := pw 1 (by norm_num)
    have p3 := pw 3 (by norm_num)
    linarith
  have h' : ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (q : R2d) (H : ℝ), C / (k * (σ * ε ^ 5)) ≤ H → Sep (Y : Set R2d) → IsDelaunay Y 𝒯 →
      CleanOn 𝒯 (Metric.closedBall q H) → exMeet 𝒯 (Metric.closedBall q H) ≤ c * (k * (σ * ε ^ 5)) ^ 2 * H →
      ∃ (θ : ℝ) (o : R2d), Fits (unitLattice θ o) Y (Metric.closedBall q (H / 10)) (σ * η ^ 2 / 40000) (ε * η ^ 2 / 600 * H ^ 2) := by
    intro Y 𝒯 q H h1 h2 h3 h4 h5
    exact h _ _ (by positivity) s1 (by positivity) (g2.trans (by norm_num)) Y 𝒯 q H (by rwa [he5]) h2 h3 h4 (by rwa [he5])
  obtain ⟨θ, o, hf⟩ := disk_at (a := ε / 32) (by linarith) hε (by positivity) (by linarith) le_rfl (by rw [hη]; ring) (by rwa [div_le_iff₀ hη0] at hn1)
    hPs hPc (by positivity) g1 (by positivity) g2 g3 h' Y 𝒯 p H g4 hY hD hcl (hex.trans (le_of_eq (by ring)))
  exact ⟨θ, o, hf.mono subset_rfl (by linarith) le_rfl⟩
theorem large_of_explicit (h : OneLatticeDiskExplicit) : OneLatticeDiskLarge := by
  obtain ⟨c, hc, C, hC, h⟩ := h
  intro σ hσ ε hε
  refine ⟨c * ((min σ 1) ^ 2 * (min ε 1) ^ 11), by positivity, C / (min σ 1 * (min ε 1) ^ 6), fun Y 𝒯 p H hH hY hD hcl hex => ?_⟩
  obtain ⟨θ, o, hf⟩ := h (min σ 1) (min ε 1) (by positivity) (min_le_right _ _) (by positivity) (min_le_right _ _) Y 𝒯 p H hH hY hD hcl hex
  exact ⟨θ, o, hf.mono subset_rfl (min_le_left _ _) (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg H))⟩
end
end E99Hoop.Lat
end

section -- E99Hoop.Wall.FloorCount
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop.Floor
noncomputable section
variable {M : Set R2d} {o : R2d} {D₁ s N D : ℝ} {A : Finset R2d} {𝒯 : Finset (Finset R2d)}
theorem fam_top (hF : Filled M o D₁) (ht : Tri M s N D A 𝒯) (hD0 : 0 ≤ D) {T : Finset R2d} (hT : T ∈ fam 𝒯 s N D) {v : R2d} (hv : v ∈ T) :
    v 1 ≤ 5 * (√3 / 2) := by
  have h30 := s3_pos
  have hlo := s3_lo
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨hb, hvM, -⟩ := fam_vertex ht hD0 hT hv
  obtain ⟨j, hj⟩ := up_height hF hvM (by linarith)
  have hj6 : 5 < j := by
    rw [hj] at hlt
    have : (5 : ℝ) < j := lt_of_mul_lt_mul_right hlt (by positivity)
    exact_mod_cast this
  obtain ⟨k, hk, h1⟩ := up_struct hF ht (fam_sub hT) hv hb (by linarith)
  have h2 := (mem_fam.1 hT).2.2.2.2
  rw [(cen_up hk h1).2, hj, cen_up_int] at h2
  interval_cases k <;> simp only [uy] at h2 <;> omega
theorem fam_low (hF : Filled M o D₁) (ht : Tri M s N D A 𝒯) (hD : D₁ + 6 ≤ D) (hl : OnLine o D) {T : Finset R2d} (hT : T ∈ fam 𝒯 s N D) {v : R2d}
    (hv : v ∈ T) (hv1 : v 1 < -D) :
    v 1 = -D - 1 / 2 ∧ ∃ k < 2, TriOf T v (nbr (π / 6) v k) (nbr (π / 6) v (k + 1)) := by
  have hD0 : 0 ≤ D := by linarith [hF.pos]
  obtain ⟨hb, hvM, -⟩ := fam_vertex ht hD0 hT hv
  obtain ⟨j, hj⟩ := low_height hF hl hvM (by linarith)
  obtain ⟨k, hk, h1⟩ := low_struct hF ht (fam_sub hT) hv hb (by linarith)
  have h2 := (mem_fam.1 hT).2.2.2.1
  rw [(cen_low hk h1).2, hj] at h2
  have j0 : j < 0 := by
    have : (j : ℝ) < 0 := by linarith
    exact_mod_cast this
  have h3 : -3 < 2 * (3 * j + (ly k + ly (k + 1))) := by
    have : (-3 : ℝ) < 2 * (3 * j + ((ly k + ly (k + 1) : ℤ) : ℝ)) := by linarith
    exact_mod_cast this
  have h4 : j = -1 ∧ k < 2 := by
    interval_cases k <;> simp only [ly] at h3 <;> omega
  obtain ⟨rfl, hk2⟩ := h4
  refine ⟨by rw [hj]; push_cast; ring, k, hk2, h1⟩
theorem exists_comb {T : Finset R2d} {a b c z : R2d} (h : TriOf T a b c) (hz : z ∈ convexHull ℝ (T : Set R2d)) :
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ z = α • a + β • b + γ • c := by
  obtain ⟨h1, h2, h3⟩ := h.mem_hull.1 hz
  obtain ⟨h4, h5⟩ := eq_bary h.2.ne' z
  exact ⟨_, _, _, div_nonneg h2 h.2.le, div_nonneg h3 h.2.le, div_nonneg h1 h.2.le, h5, h4⟩
theorem comb_le {α β γ x y z m : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (hc : 0 ≤ γ) (h : α + β + γ = 1) (hx : x ≤ m) (hy : y ≤ m) (hz : z ≤ m) :
    α * x + β * y + γ * z ≤ m := by
  have : α * x + β * y + γ * z ≤ α * m + β * m + γ * m := by gcongr
  calc _ ≤ _ := this
    _ = (α + β + γ) * m := by ring
    _ = m := by rw [h, one_mul]
theorem hull_le {T : Finset R2d} {a b c z : R2d} (h : TriOf T a b c) (hz : z ∈ convexHull ℝ (T : Set R2d)) (i : Fin 2) {l m : ℝ}
    (hl : ∀ v ∈ T, l ≤ v i) (hm : ∀ v ∈ T, v i ≤ m) : l ≤ z i ∧ z i ≤ m := by
  obtain ⟨α, β, γ, h1, h2, h3, h4, h5⟩ := exists_comb h hz
  have hzi : z i = α * a i + β * b i + γ * c i := by
    rw [h5]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hzi]
  refine ⟨?_, comb_le h1 h2 h3 h4 (hm a h.ha) (hm b h.hb) (hm c h.hc)⟩
  have := comb_le h1 h2 h3 h4 (neg_le_neg (hl a h.ha)) (neg_le_neg (hl b h.hb)) (neg_le_neg (hl c h.hc))
  linarith
theorem half_volume {S : Set R2d} {v p q : R2d} (hp1 : p 1 = v 1 + 1 / 2) (hq0 : q 0 = v 0) (hq1 : q 1 = v 1 + 1) (hp0 : |p 0 - v 0| = √3 / 2)
    (hS : ∀ z ∈ S, ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ z = α • v + β • p + γ • q) :
    volume (S ∩ {z : R2d | z 1 < v 1 + 1 / 2}) ≤ ENNReal.ofReal (√3 / 8) := by
  set m : R2d := (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • q with hm
  have hsub : S ∩ {z : R2d | z 1 < v 1 + 1 / 2} ⊆ convexHull ℝ ({v, p, m} : Set R2d) := by
    rintro z ⟨hz, hz1⟩
    obtain ⟨α, β, γ, h1, h2, h3, h4, h5⟩ := hS z hz
    have hz1' : z 1 < v 1 + 1 / 2 := hz1
    have h6 : z 1 = α * v 1 + β * p 1 + γ * q 1 := by
      rw [h5]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h7 : γ < α := by
      rw [h6, hp1, hq1] at hz1'
      have : (α + β + γ) * v 1 + β / 2 + γ < v 1 + 1 / 2 := by linarith
      rw [h4] at this
      linarith
    have h8 : z = (α - γ) • v + β • p + (2 * γ) • m := by
      rw [h5, hm]
      module
    have hs := subset_convexHull ℝ ({v, p, m} : Set R2d)
    rw [h8]
    exact comb3_mem (convex_convexHull ℝ _) (hs (by simp)) (hs (by simp)) (hs (by simp)) (by linarith) h2 (by linarith) (by linarith)
  refine (measure_mono hsub).trans ?_
  rw [volume_convexHull_tri]
  apply ENNReal.ofReal_le_ofReal
  have e1 : cross (p - v) (m - v) = (p 0 - v 0) * (1 / 2) := by
    simp only [cross, hm, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp1, hq0, hq1]
    ring
  rw [triArea, e1, abs_mul, hp0, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith
theorem fam_low_volume {T : Finset R2d} {v : R2d} (hv1 : v 1 = -D - 1 / 2) {k : ℕ} (hk : k < 2)
    (h : TriOf T v (nbr (π / 6) v k) (nbr (π / 6) v (k + 1))) :
    volume (convexHull ℝ (T : Set R2d) ∩ {z : R2d | z 1 < -D}) ≤ ENNReal.ofReal (√3 / 8) := by
  have h30 := s3_pos
  have hD : -D = v 1 + 1 / 2 := by linarith
  rw [hD]
  interval_cases k
  · obtain ⟨a0, a1⟩ := nbr_low v (by norm_num : 0 < 7)
    obtain ⟨b0, b1⟩ := nbr_low v (by norm_num : 1 < 7)
    simp only [lx, ly] at a0 a1 b0 b1
    push_cast at a0 a1 b0 b1
    refine half_volume (p := nbr (π / 6) v 0) (q := nbr (π / 6) v 1) a1 (by rw [b0]; ring) (by rw [b1]; ring) ?_ fun z hz => exists_comb h hz
    rw [a0, one_mul, add_sub_cancel_left, abs_of_pos (by positivity)]
  · obtain ⟨a0, a1⟩ := nbr_low v (by norm_num : 2 < 7)
    obtain ⟨b0, b1⟩ := nbr_low v (by norm_num : 1 < 7)
    simp only [lx, ly] at a0 a1 b0 b1
    push_cast at a0 a1 b0 b1
    refine half_volume (p := nbr (π / 6) v 2) (q := nbr (π / 6) v 1) a1 (by rw [b0]; ring) (by rw [b1]; ring) ?_ fun z hz => ?_
    · rw [a0, add_sub_cancel_left, neg_one_mul, abs_neg, abs_of_pos (by positivity)]
    · obtain ⟨α, β, γ, h1, h2, h3, h4, h5⟩ := exists_comb h hz
      exact ⟨α, γ, β, h1, h3, h2, by linarith, by rw [h5]; abel⟩
theorem line_card {F : Finset R2d} {x W y : ℝ} (hW : 0 ≤ W) (h : ∀ p ∈ F, p ∈ unitLattice (π / 6) o ∧ p 1 = y ∧ x ≤ p 0 ∧ p 0 ≤ x + W) :
    (F.card : ℝ) ≤ W / √3 + 1 := by
  have h30 := s3_pos
  have h1 : F.card ≤ (Finset.range (⌊W / √3⌋₊ + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun p => ⌊(p 0 - x) / √3⌋₊) ?_ ?_
    · intro p hp
      obtain ⟨-, -, h3, h4⟩ := h p hp
      refine Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor ?_)))
      gcongr
      linarith
    · intro p hp q hq hpq
      obtain ⟨p1, p2, p3, -⟩ := h p hp
      obtain ⟨q1, q2, q3, -⟩ := h q hq
      obtain ⟨a, b, a0, a1⟩ := mem_L1.1 p1
      obtain ⟨c, d, c0, c1⟩ := mem_L1.1 q1
      have hpq' : ⌊(p 0 - x) / √3⌋₊ = ⌊(q 0 - x) / √3⌋₊ := hpq
      have e1 := Nat.floor_le (show 0 ≤ (p 0 - x) / √3 from div_nonneg (by linarith) h30.le)
      have e2 := Nat.lt_floor_add_one ((p 0 - x) / √3)
      have e3 := Nat.floor_le (show 0 ≤ (q 0 - x) / √3 from div_nonneg (by linarith) h30.le)
      have e4 := Nat.lt_floor_add_one ((q 0 - x) / √3)
      rw [hpq'] at e1 e2
      have e5 : (p 0 - x) / √3 - (q 0 - x) / √3 = ((a : ℝ) - c) / 2 := by
        rw [a0, c0]
        field_simp
        ring
      have e6 : ((a : ℝ) - c) = 2 * (d - b) := by linarith
      have e7 : a - c = 2 * (d - b) := by exact_mod_cast e6
      have e8 : ((a - c : ℤ) : ℝ) < 2 := by push_cast; linarith
      have e9 : (-2 : ℝ) < ((a - c : ℤ) : ℝ) := by push_cast; linarith
      have e10 : a - c < 2 := by exact_mod_cast e8
      have e11 : -2 < a - c := by exact_mod_cast e9
      have hac : a = c := by omega
      apply ext2
      · rw [a0, c0, hac]
      · rw [p2, q2]
  rw [Finset.card_range] at h1
  have h2 : (F.card : ℝ) ≤ (⌊W / √3⌋₊ : ℝ) + 1 := by exact_mod_cast h1
  linarith [Nat.floor_le (show 0 ≤ W / √3 by positivity)]
theorem rect_volume (x y a c : ℝ) (ha : 0 ≤ a) :
    volume {z : R2d | (x ≤ z 0 ∧ z 0 ≤ x + a) ∧ (y ≤ z 1 ∧ z 1 ≤ y + c)} = ENNReal.ofReal (a * c) := by
  have c0 : Continuous fun z : R2d => z 0 := by fun_prop
  have c1 : Continuous fun z : R2d => z 1 := by fun_prop
  have hm : MeasurableSet {z : R2d | (x ≤ z 0 ∧ z 0 ≤ x + a) ∧ (y ≤ z 1 ∧ z 1 ≤ y + c)} :=
    ((measurableSet_le measurable_const c0.measurable).inter (measurableSet_le c0.measurable measurable_const)).inter
      ((measurableSet_le measurable_const c1.measurable).inter (measurableSet_le c1.measurable measurable_const))
  rw [← mp_coords.measure_preimage hm.nullMeasurableSet]
  have : (fun p : ℝ × ℝ => (!₂[p.1, p.2] : R2d)) ⁻¹' {z : R2d | (x ≤ z 0 ∧ z 0 ≤ x + a) ∧ (y ≤ z 1 ∧ z 1 ≤ y + c)} =
      Set.Icc x (x + a) ×ˢ Set.Icc y (y + c) := by
    ext p
    change ((x ≤ p.1 ∧ p.1 ≤ x + a) ∧ (y ≤ p.2 ∧ p.2 ≤ y + c)) ↔ _
    rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, add_sub_cancel_left, add_sub_cancel_left,
    ← ENNReal.ofReal_mul ha]
open Classical in
theorem area_le (hF : Filled M o D₁) (ht : Tri M s N D A 𝒯) (hD : D₁ + 6 ≤ D) (hl : OnLine o D) (hN : 0 ≤ N) :
    ∑ T ∈ fam 𝒯 s N D, triVol T ≤ (N + 4) * (D + 5 * (√3 / 2) + 1 / 4) + √3 / 4 := by
  have h30 := s3_pos
  have hD0 : 0 ≤ D := by linarith [hF.pos]
  set 𝒮 := fam 𝒯 s N D with h𝒮
  set B := 𝒮.filter fun T => ∃ v ∈ T, v 1 < -D with hB
  set R : Set R2d := {z | (s - 2 ≤ z 0 ∧ z 0 ≤ s - 2 + (N + 4)) ∧ (-D ≤ z 1 ∧ z 1 ≤ -D + (D + 5 * (√3 / 2)))} with hR
  have hsub : (⋃ T ∈ 𝒮, convexHull ℝ (T : Set R2d)) ⊆ R ∪ ⋃ T ∈ B, (convexHull ℝ (T : Set R2d) ∩ {z : R2d | z 1 < -D}) := by
    intro z hz
    obtain ⟨T, hT, hzT⟩ := Set.mem_iUnion₂.1 hz
    obtain ⟨a, b, c, h1⟩ := ht.del.exists_triOf (fam_sub hT)
    by_cases hz1 : z 1 < -D
    · right
      refine Set.mem_iUnion₂.2 ⟨T, Finset.mem_filter.2 ⟨hT, ?_⟩, hzT, hz1⟩
      by_contra hcon
      push Not at hcon
      have := (hull_le h1 hzT 1 (l := -D) (m := 5 * (√3 / 2)) hcon fun v hv => fam_top hF ht hD0 hT hv).1
      linarith
    · left
      have h2 := hull_le h1 hzT 0 (l := s - 2) (m := s + N + 2) (fun v hv => by linarith [(fam_vertex ht hD0 hT hv).2.2.1])
        (fun v hv => by linarith [(fam_vertex ht hD0 hT hv).2.2.2.1])
      have h3 := hull_le h1 hzT 1 (l := -D - 19 / 12) (m := 5 * (√3 / 2)) (fun v hv => (fam_vertex ht hD0 hT hv).2.2.2.2.1.le)
        (fun v hv => fam_top hF ht hD0 hT hv)
      exact ⟨⟨h2.1, by linarith [h2.2]⟩, not_lt.1 hz1, by linarith [h3.2]⟩
  have hBc : (B.card : ℝ) ≤ 2 * ((N + 4) / √3 + 1) := by
    set L := A.filter fun v => v ∈ unitLattice (π / 6) o ∧ v 1 = -D - 1 / 2 ∧ s - 2 ≤ v 0 ∧ v 0 ≤ s - 2 + (N + 4) with hL
    have hLc : (L.card : ℝ) ≤ (N + 4) / √3 + 1 := line_card (o := o) (x := s - 2) (y := -D - 1 / 2) (by linarith) fun p hp => (Finset.mem_filter.1 hp).2
    have hBL : B ⊆ (L ×ˢ Finset.range 2).image fun t : R2d × ℕ => ({t.1, nbr (π / 6) t.1 t.2, nbr (π / 6) t.1 (t.2 + 1)} : Finset R2d) := by
      intro T hT
      obtain ⟨hT1, v, hv, hv1⟩ := Finset.mem_filter.1 hT
      obtain ⟨g1, k, hk, g2⟩ := fam_low hF ht hD hl hT1 hv hv1
      obtain ⟨-, hvM, g3, g4, -⟩ := fam_vertex ht hD0 hT1 hv
      refine Finset.mem_image.2 ⟨(v, k), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨(ht.del.dtri (fam_sub hT1)).sub hv,
        (hF.low v (by linarith)).1 hvM, g1, by linarith, by linarith⟩, Finset.mem_range.2 hk⟩, ?_⟩
      apply Finset.coe_injective
      rw [g2.1]
      simp
    have h1 := (Finset.card_le_card hBL).trans Finset.card_image_le
    rw [Finset.card_product, Finset.card_range] at h1
    have h2 : (B.card : ℝ) ≤ L.card * 2 := by exact_mod_cast h1
    linarith
  have hvol : volume (⋃ T ∈ 𝒮, convexHull ℝ (T : Set R2d)) ≤ ENNReal.ofReal ((N + 4) * (D + 5 * (√3 / 2)) + B.card * (√3 / 8)) := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ?_ ?_
    · rw [hR, rect_volume _ _ _ _ (by linarith)]
    · refine (measure_biUnion_finset_le _ _).trans ?_
      have h1 : ∀ T ∈ B, volume (convexHull ℝ (T : Set R2d) ∩ {z : R2d | z 1 < -D}) ≤ ENNReal.ofReal (√3 / 8) := by
        intro T hT
        obtain ⟨hT1, v, hv, hv1⟩ := Finset.mem_filter.1 hT
        obtain ⟨g1, k, hk, g2⟩ := fam_low hF ht hD hl hT1 hv hv1
        exact fam_low_volume g1 hk g2
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [ht.del.sum_triVol_sub fam_sub]
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  rw [ENNReal.toReal_ofReal (by positivity)] at h1
  have h2 : (B.card : ℝ) * (√3 / 8) ≤ 2 * ((N + 4) / √3 + 1) * (√3 / 8) := by gcongr
  have h3 : 2 * ((N + 4) / √3 + 1) * (√3 / 8) = (N + 4) / 4 + √3 / 4 := by
    field_simp
    ring
  linarith
theorem enters_fam (hF : Filled M o D₁) (ht : Tri M s N D A 𝒯) (hD : D₁ + 6 ≤ D) (hl : OnLine o D) {v d : R2d} (hvA : v ∈ A) (h0 : s + 2 ≤ v 0)
    (h0' : v 0 < s + N - 2) (h1 : -D ≤ v 1) (h1' : v 1 ≤ 4 * (√3 / 2)) (hg : GenDir A d)
    (hd : (0 < d 0 ∧ -d 0 < 2 * d 1 ∧ 2 * d 1 < d 0) ∨ (d 0 < 0 ∧ d 0 < 2 * d 1 ∧ 2 * d 1 < -d 0)) : ∃ T ∈ fam 𝒯 s N D, Enters T v d := by
  have h30 := s3_pos
  have hlo := s3_lo
  have hhi := s3_hi
  have hp := hF.pos
  have hb : v ∈ box s N D := ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hvM := ht.sub v hvA
  have hball : Metric.closedBall v (1 / 20) ⊆ convexHull ℝ (A : Set R2d) := closedBall_subset_hull_of_cover fun x hx => by
    obtain ⟨y, hy, hxy⟩ := hF.cov x
    refine ⟨y, ht.near v hb y hy ?_, hxy⟩
    rw [dist_comm] at hxy
    linarith [dist_triangle y x v]
  obtain ⟨T, hT, hTv⟩ := (ht.del.exists_enters_iff hg hvA).2 (by
    obtain ⟨η, hη, hmv⟩ := exists_move Metric.isOpen_ball (Metric.mem_ball_self (x := v) (by norm_num : (0 : ℝ) < 1 / 20)) d
    exact ⟨η, hη, hball (Metric.ball_subset_closedBall (hmv η (by rw [abs_of_pos hη])))⟩)
  refine ⟨T, ?_, hTv⟩
  obtain ⟨p, q, k1, k2, k3⟩ := hTv
  obtain ⟨n0, n1⟩ := cen_near k1 (ht.adm_vertex hT k1.ha hb) k1.ha
  rw [abs_le] at n0 n1
  refine mem_fam.2 ⟨hT, by linarith [n0.1], by linarith [n0.2], ?_, ?_⟩
  · by_cases hv : v 1 < -D + 2
    · obtain ⟨j, hj⟩ := low_height hF hl hvM (by linarith)
      obtain ⟨k, hk, s1⟩ := low_struct hF ht hT k1.ha hb (by linarith)
      have j0 : 0 ≤ j := by
        have : (0 : ℝ) ≤ j := by linarith
        exact_mod_cast this
      rw [(cen_low hk s1).2, hj]
      have key : -3 < 2 * (3 * j + (ly k + ly (k + 1))) := by
        obtain ⟨u1, u2⟩ := k1.unique_first s1
        rcases (show k = 3 ∨ k = 4 ∨ (k ≠ 3 ∧ k ≠ 4) by omega) with rfl | rfl | ⟨hk3, hk4⟩
        · exfalso
          obtain ⟨a0, a1⟩ := nbr_low v (by norm_num : 3 < 7)
          obtain ⟨b0, b1⟩ := nbr_low v (by norm_num : 3 + 1 < 7)
          simp only [lx, ly] at a0 a1 b0 b1
          push_cast at a0 a1 b0 b1
          simp only [cross, PiLp.sub_apply, ← u1, ← u2, a0, a1, b0, b1] at k2 k3
          rcases hd with ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩
          · linarith
          · nlinarith
        · exfalso
          obtain ⟨a0, a1⟩ := nbr_low v (by norm_num : 4 < 7)
          obtain ⟨b0, b1⟩ := nbr_low v (by norm_num : 4 + 1 < 7)
          simp only [lx, ly] at a0 a1 b0 b1
          push_cast at a0 a1 b0 b1
          simp only [cross, PiLp.sub_apply, ← u1, ← u2, a0, a1, b0, b1] at k2 k3
          rcases hd with ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩
          · nlinarith
          · linarith
        · interval_cases k <;> simp only [ly] <;> omega
      have key' : (-3 : ℝ) < 2 * (3 * j + ((ly k + ly (k + 1) : ℤ) : ℝ)) := by exact_mod_cast key
      linarith
    · linarith [n1.1]
  · by_cases hv : 3 ≤ v 1
    · obtain ⟨j, hj⟩ := up_height hF hvM (by linarith)
      obtain ⟨k, hk, s1⟩ := up_struct hF ht hT k1.ha hb hv
      have j4 : j ≤ 4 := by
        rw [hj] at h1'
        have : (j : ℝ) ≤ 4 := le_of_mul_le_mul_right h1' (by positivity)
        exact_mod_cast this
      rw [(cen_up hk s1).2, hj, cen_up_int]
      interval_cases k <;> simp only [uy] <;> omega
    · by_cases hv0 : 0 ≤ v 1
      · obtain ⟨j, hj⟩ := up_height hF hvM hv0
        have j3 : j ≤ 3 := by
          by_contra hlt
          have : (4 : ℝ) ≤ j := by exact_mod_cast (by omega : 4 ≤ j)
          nlinarith
        have j3' : (j : ℝ) ≤ 3 := by exact_mod_cast j3
        have : v 1 ≤ 3 * (√3 / 2) := by
          rw [hj]
          gcongr
        linarith [n1.2]
      · linarith [n1.2]
def pts (A : Finset R2d) (s N D : ℝ) : Finset R2d := by
  classical exact A.filter fun p => s ≤ p 0 ∧ p 0 < s + N ∧ -D ≤ p 1 ∧ p 1 ≤ 0
theorem mem_pts {p : R2d} : p ∈ pts A s N D ↔ p ∈ A ∧ s ≤ p 0 ∧ p 0 < s + N ∧ -D ≤ p 1 ∧ p 1 ≤ 0 := by
  classical
  exact Finset.mem_filter
def rowSites (s N : ℝ) (r : ℕ) : Finset R2d := by
  classical exact (Finset.Icc ⌈s + 2 - r / 2⌉ ⌊s + N - 3 - r / 2⌋).image (rowPt r)
theorem mem_rowSites {r : ℕ} {p : R2d} (h : p ∈ rowSites s N r) :
    p ∈ unitLattice 0 0 ∧ p 1 = r * (√3 / 2) ∧ s + 2 ≤ p 0 ∧ p 0 ≤ s + N - 3 := by
  classical
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h
  obtain ⟨m1, m2⟩ := Finset.mem_Icc.1 hm
  have m1' := Int.ceil_le.1 m1
  have m2' := Int.le_floor.1 m2
  refine ⟨rowPt_mem r m, rowPt_one r m, ?_, ?_⟩ <;> rw [rowPt_zero] <;> linarith
theorem card_rowSites (s N : ℝ) (r : ℕ) : N - 6 ≤ ((rowSites s N r).card : ℝ) := by
  classical
  rw [rowSites, Finset.card_image_of_injective _ (rowPt_inj r)]
  have := card_ints (s + 2 - r / 2) (s + N - 3 - r / 2)
  linarith
theorem card_ge (hF : Filled M o D₁) (ht : Tri M s N D A 𝒯) (hD : D₁ + 6 ≤ D) (hl : OnLine o D) :
    2 * ((pts A s N D).card : ℝ) + 9 * (N - 6) - 40 * (D + 1) ≤ ((fam 𝒯 s N D).card : ℝ) := by
  classical
  have h30 := s3_pos
  have hlo := s3_lo
  have hhi := s3_hi
  have hp := hF.pos
  have hD0 : 0 ≤ D := by linarith
  have hAs : Sep (A : Set R2d) := hF.sep.mono fun y hy => ht.sub y (Finset.mem_coe.1 hy)
  have hUo : IsOpen {d : R2d | 0 < d 1 ∧ 2 * d 1 < d 0} := by
    have c0 : Continuous fun z : R2d => z 0 := by fun_prop
    have c1 : Continuous fun z : R2d => z 1 := by fun_prop
    have c2 : Continuous fun z : R2d => 2 * z 1 := continuous_const.mul c1
    exact (isOpen_lt (continuous_const (y := (0 : ℝ))) c1).inter (isOpen_lt c2 c0)
  obtain ⟨d, ⟨d1, d2⟩, hg⟩ := exists_genDir A hUo ⟨!₂[(3 : ℝ), 1], by
    constructor <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> norm_num⟩
  set V := A.filter fun v => s + 2 ≤ v 0 ∧ v 0 < s + N - 2 ∧ -D ≤ v 1 ∧ v 1 ≤ 4 * (√3 / 2) with hV
  have rowA : ∀ r : ℕ, r ≤ 5 → ∀ p ∈ rowSites s N r, p ∈ A := by
    intro r hr p hpr
    obtain ⟨p1, p2, p3, p4⟩ := mem_rowSites hpr
    have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have r5 : (r : ℝ) ≤ 5 := by exact_mod_cast hr
    have r1 : 0 ≤ p 1 := by rw [p2]; positivity
    have r2 : p 1 ≤ 5 * (√3 / 2) := by rw [p2]; gcongr
    exact ht.mem ((hF.up p r1).2 p1) ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hcount : V.card + (V ∪ rowSites s N 5).card ≤ (fam 𝒯 s N D).card := by
    refine ht.del.local_le_card fam_sub hg (fun v hv => ?_) fun v hv => ?_
    · obtain ⟨g0, g1, g2, g3, g4⟩ := Finset.mem_filter.1 hv
      exact enters_fam hF ht hD hl g0 g1 g2 g3 g4 hg (Or.inl ⟨by linarith, by linarith, d2⟩)
    · rcases Finset.mem_union.1 hv with hv | hv
      · obtain ⟨g0, g1, g2, g3, g4⟩ := Finset.mem_filter.1 hv
        refine enters_fam hF ht hD hl g0 g1 g2 g3 g4 hg.neg (Or.inr ?_)
        simp only [PiLp.neg_apply]
        exact ⟨by linarith, by linarith, by linarith⟩
      · obtain ⟨g1, g2, g3, g4⟩ := mem_rowSites hv
        push_cast at g2
        have hb : v ∈ box s N D := ⟨by linarith, by linarith, by linarith, by linarith⟩
        have hvM := ht.sub v (rowA 5 le_rfl v hv)
        obtain ⟨T, hT, hs⟩ := exists_struct ht (up_match hF ht hvM hb (by linarith)) hvM hb 3
        obtain ⟨c0, c1⟩ := cen_up (by norm_num) hs
        simp only [ux, uy] at c0 c1
        push_cast at c0 c1
        refine ⟨T, mem_fam.2 ⟨hT, by rw [c0]; linarith, by rw [c0]; linarith, by rw [c1]; linarith, by rw [c1]; linarith⟩, _, _, hs, ?_, ?_⟩
        · obtain ⟨a0, a1⟩ := nbr_up v (by norm_num : 3 < 7)
          simp only [ux, uy] at a0 a1
          push_cast at a0 a1
          simp only [cross, PiLp.sub_apply, PiLp.neg_apply, a0, a1]
          linarith
        · obtain ⟨a0, a1⟩ := nbr_up v (by norm_num : 3 + 1 < 7)
          simp only [ux, uy] at a0 a1
          push_cast at a0 a1
          simp only [cross, PiLp.sub_apply, PiLp.neg_apply, a0, a1]
          nlinarith
  have hdisj5 : Disjoint V (rowSites s N 5) := by
    rw [Finset.disjoint_left]
    intro v hv hv5
    obtain ⟨-, -, -, -, g4⟩ := Finset.mem_filter.1 hv
    have g2 := (mem_rowSites hv5).2.1
    push_cast at g2
    linarith
  rw [Finset.card_union_of_disjoint hdisj5] at hcount
  set P₀ := (pts A s N D).filter fun p => s + 2 ≤ p 0 ∧ p 0 < s + N - 2 with hP₀
  set Rw := (Finset.Icc 1 4).biUnion (rowSites s N) with hRw
  have hVge : P₀.card + Rw.card ≤ V.card := by
    have hdis : Disjoint P₀ Rw := by
      rw [Finset.disjoint_left]
      intro v hv hv5
      obtain ⟨r, hr, hv6⟩ := Finset.mem_biUnion.1 hv5
      have g2 := (mem_rowSites hv6).2.1
      have g3 := (mem_pts.1 (Finset.mem_filter.1 hv).1).2.2.2.2
      have r1 : (1 : ℝ) ≤ r := by exact_mod_cast (Finset.mem_Icc.1 hr).1
      have : 0 < v 1 := by rw [g2]; positivity
      linarith
    rw [← Finset.card_union_of_disjoint hdis]
    refine Finset.card_le_card fun v hv => ?_
    rcases Finset.mem_union.1 hv with hv | hv
    · obtain ⟨g1, g2, g3⟩ := Finset.mem_filter.1 hv
      obtain ⟨g4, -, -, g5, g6⟩ := mem_pts.1 g1
      exact Finset.mem_filter.2 ⟨g4, g2, g3, g5, by linarith⟩
    · obtain ⟨r, hr, hv6⟩ := Finset.mem_biUnion.1 hv
      obtain ⟨r1, r4⟩ := Finset.mem_Icc.1 hr
      obtain ⟨-, g2, g3, g4⟩ := mem_rowSites hv6
      have r4' : (r : ℝ) ≤ 4 := by exact_mod_cast r4
      have g5 : 0 ≤ v 1 := by rw [g2]; positivity
      have g6 : v 1 ≤ 4 * (√3 / 2) := by rw [g2]; gcongr
      exact Finset.mem_filter.2 ⟨rowA r (by omega) v hv6, g3, by linarith, by linarith, g6⟩
  have hRwc : 4 * (N - 6) ≤ (Rw.card : ℝ) := by
    have : Rw.card = ∑ r ∈ Finset.Icc 1 4, (rowSites s N r).card := by
      refine Finset.card_biUnion fun r _ r' _ hne => ?_
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv hv'
      have g2 := (mem_rowSites hv).2.1
      rw [(mem_rowSites hv').2.1] at g2
      have : (r' : ℝ) = r := mul_right_cancel₀ (by positivity) g2
      exact hne (by exact_mod_cast this.symm)
    rw [this]
    push_cast
    have h1 : ∑ r ∈ Finset.Icc 1 4, (N - 6) ≤ ∑ r ∈ Finset.Icc 1 4, ((rowSites s N r).card : ℝ) :=
      Finset.sum_le_sum fun r _ => card_rowSites s N r
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h1
    push_cast at h1
    linarith
  have hends : ((pts A s N D).card : ℝ) ≤ P₀.card + 10 * (2 * D + 1) := by
    have part : ∀ x : ℝ, (((pts A s N D).filter fun p => x ≤ p 0 ∧ p 0 ≤ x + 2).card : ℝ) ≤ 5 * (2 * D + 1) := by
      intro x
      have hr := card_rect_le (F := (pts A s N D).filter fun p => x ≤ p 0 ∧ p 0 ≤ x + 2)
        (hAs.mono fun y hy => (mem_pts.1 (Finset.mem_filter.1 hy).1).1) (x := x) (y := -D) (a := 2) (c := D) (by norm_num) hD0 (by
          intro p hpp
          obtain ⟨g1, g2, g3⟩ := Finset.mem_filter.1 hpp
          obtain ⟨-, -, -, g4, g5⟩ := mem_pts.1 g1
          exact ⟨g2, g3, g4, by linarith⟩)
      linarith
    have hsub : pts A s N D ⊆ P₀ ∪ (((pts A s N D).filter fun p => s ≤ p 0 ∧ p 0 ≤ s + 2) ∪
        ((pts A s N D).filter fun p => s + N - 2 ≤ p 0 ∧ p 0 ≤ s + N - 2 + 2)) := by
      intro p hpp
      obtain ⟨-, g1, g2, -⟩ := mem_pts.1 hpp
      by_cases k1 : s + 2 ≤ p 0
      · by_cases k2 : p 0 < s + N - 2
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hpp, k1, k2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hpp, not_lt.1 k2, by linarith⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hpp, g1, by linarith⟩))
    have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have h2 : ((pts A s N D).card : ℝ) ≤ P₀.card + (((pts A s N D).filter fun p => s ≤ p 0 ∧ p 0 ≤ s + 2).card +
        ((pts A s N D).filter fun p => s + N - 2 ≤ p 0 ∧ p 0 ≤ s + N - 2 + 2).card) := by exact_mod_cast h1
    linarith [part s, part (s + N - 2)]
  have h1 : (V.card : ℝ) + (V.card + (rowSites s N 5).card) ≤ (fam 𝒯 s N D).card := by exact_mod_cast hcount
  have h2 : (P₀.card : ℝ) + Rw.card ≤ V.card := by exact_mod_cast hVge
  have h3 := card_rowSites s N 5
  linarith
theorem level {b : ℝ} (hw : ExistsWave b) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : Set R2d) (o : R2d) (D₁ s N D : ℝ), Filled M o D₁ → D₁ + 6 ≤ D → OnLine o D → 0 ≤ N →
      √3 / 2 * ((M ∩ {p : R2d | s ≤ p 0 ∧ p 0 < s + N ∧ -D ≤ p 1 ∧ p 1 ≤ 0}).ncard : ℝ) ≤ N * (D + 1 / 4 + √3 / 4 - b) + C * (D + 1) := by
  obtain ⟨C, hC⟩ := hw
  obtain ⟨Φ, P, hW, hP⟩ := hC 0 0 !₂[(0 : ℝ), -1] (by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq]
    simp)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hW.bdd 0 0 (by rw [dist_self]; norm_num))
  set B := C + 2 * (C / tiltDist (π / 6) 0) with hB
  have hB0 : 0 ≤ B := add_nonneg hC0 (mul_nonneg (by norm_num) (div_nonneg hC0 tilt_pos.le))
  refine ⟨7 * b + B * 34000 + 100, by positivity, fun M o D₁ s N D hF hD hl hN => ?_⟩
  have h30 := s3_pos
  have hhi := s3_hi
  have hD0 : 0 ≤ D := by linarith [hF.pos]
  obtain ⟨A, 𝒯, ht⟩ := exists_tri (s := s) (N := N) (D := D) hF hN hD0
  have hn : (M ∩ {p : R2d | s ≤ p 0 ∧ p 0 < s + N ∧ -D ≤ p 1 ∧ p 1 ≤ 0}).ncard = (pts A s N D).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    rw [Finset.mem_coe, mem_pts]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨ht.mem h1 ⟨by linarith, by linarith, by linarith, by linarith⟩, h2, h3, h4, h5⟩
    · rintro ⟨h1, h2⟩
      exact ⟨ht.sub p h1, h2⟩
  rw [hn]
  have a1 := wave_le hW hb hP hF ht hD
  have a2 := area_le hF ht hD hl hN
  have a3 := card_ge hF ht hD hl
  have a4 : ∑ T ∈ fam 𝒯 s N D, exF T = ∑ T ∈ fam 𝒯 s N D, triVol T - (fam 𝒯 s N D).card * (√3 / 4) := by
    simp only [exF]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [a4, ← hB] at a1
  have a5 := mul_le_mul_of_nonneg_right a3 (show 0 ≤ √3 / 4 by positivity)
  have a6 : √3 * D ≤ 1.7321 * D := by gcongr
  nlinarith [mul_nonneg hb hD0]
end
end E99Hoop.Floor
end
