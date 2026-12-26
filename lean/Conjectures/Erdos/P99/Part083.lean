import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part008
import Conjectures.Erdos.P99.Part009
import Conjectures.Erdos.P99.Part010
import Conjectures.Erdos.P99.Part011
import Conjectures.Erdos.P99.Part041
import Conjectures.Erdos.P99.Part052
import Conjectures.Erdos.P99.Part075
import Conjectures.Erdos.P99.Part079
import Conjectures.Erdos.P99.Part080
import Conjectures.Erdos.P99.Part081
import Conjectures.Erdos.P99.Part082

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

section -- E99Hoop.Wall.Slides
open scoped EuclideanGeometry
open Real
namespace E99Hoop
noncomputable section
namespace Slides
def heights (τ : ℝ) : AddSubgroup ℝ :=
  { carrier := {y | ∃ v ∈ latVec τ, v 1 = y}
    zero_mem' := ⟨0, zero_mem _, rfl⟩, add_mem' := by
      rintro _ _ ⟨v, hv, rfl⟩ ⟨u, hu, rfl⟩
      exact ⟨v + u, add_mem hv hu, rfl⟩
    neg_mem' := by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨-v, neg_mem hv, rfl⟩ }
theorem mem_heights {τ y : ℝ} : y ∈ heights τ ↔ ∃ v ∈ latVec τ, v 1 = y := Iff.rfl
theorem e_mem (τ : ℝ) : e τ ∈ latVec τ := ⟨1, 0, by simp⟩
theorem e_mem' (τ : ℝ) : e (τ + π / 3) ∈ latVec τ := ⟨0, 1, by simp⟩
theorem zsmul_coord (n : ℤ) (v : R2d) (i : Fin 2) : (n • v) i = n * v i := by
  rw [← Int.cast_smul_eq_zsmul ℝ, PiLp.smul_apply, smul_eq_mul]
theorem e_ne_zero (τ : ℝ) : e τ ≠ 0 := by
  intro h
  have h1 := norm_e τ
  rw [h, norm_zero] at h1
  exact zero_ne_one h1
theorem dense_heights {τ : ℝ} (hτ : GoodTilt τ) : Dense (heights τ : Set ℝ) := by
  rcases AddSubgroup.dense_or_isCyclic (heights τ) with h | ⟨⟨g, _⟩, hg⟩
  · exact h
  exfalso
  have h1 : e τ 1 ∈ heights τ := ⟨_, e_mem τ, rfl⟩
  have h2 : e (τ + π / 3) 1 ∈ heights τ := ⟨_, e_mem' τ, rfl⟩
  obtain ⟨m, hm⟩ := hg ⟨_, h1⟩
  obtain ⟨n, hn⟩ := hg ⟨_, h2⟩
  replace hm : (m : ℝ) * g = e τ 1 := by simpa [zsmul_eq_mul] using congrArg Subtype.val hm
  replace hn : (n : ℝ) * g = e (τ + π / 3) 1 := by simpa [zsmul_eq_mul] using congrArg Subtype.val hn
  have h3 : ((n : ℝ) • e τ + ((-m : ℤ) : ℝ) • e (τ + π / 3) : R2d) = 0 := by
    refine hτ _ ⟨n, -m, rfl⟩ ?_
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, ← hm, ← hn, smul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have h4 : ((n : ℝ) • e τ + ((-m : ℤ) : ℝ) • e (τ + π / 3) : R2d) = (0 : ℝ) • e τ + (0 : ℝ) • e (τ + π / 3) := by
    rw [h3]
    simp
  obtain ⟨-, h5⟩ := lat_coord_unique h4
  have h6 : (m : ℝ) = 0 := by
    push_cast at h5
    linarith
  rw [h6, zero_mul] at hm
  exact e_ne_zero τ (hτ _ (e_mem τ) hm.symm)
theorem exists_latVec_height_small {τ : ℝ} (hτ : GoodTilt τ) {δ : ℝ} (hδ : 0 < δ) : ∃ l ∈ latVec τ, 0 < l 1 ∧ l 1 < δ := by
  obtain ⟨y, hy, h1, h2⟩ := (dense_heights hτ).exists_between hδ
  obtain ⟨l, hl, rfl⟩ := hy
  exact ⟨l, hl, h1, h2⟩
theorem abs_coord_le (v : R2d) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  have h := PiLp.norm_apply_le v i
  rwa [Real.norm_eq_abs] at h
theorem exists_near (τ : ℝ) (v : R2d) : ∃ l ∈ latVec τ, ‖v + l‖ ≤ 2 := by
  obtain ⟨p, hp, hz⟩ := exists_cell τ 0 v
  refine ⟨-p, neg_mem ?_, ?_⟩
  · have h := mem_unitLattice_iff_sub.1 hp
    rwa [sub_zero] at h
  · rw [← sub_eq_add_neg, ← dist_eq_norm]
    exact dist_of_mem_cell hz
theorem slides_coord {τ : ℝ} (hτ : GoodTilt τ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ v : R2d, ∃ l ∈ latVec τ, 0 ≤ (v + l) 0 ∧ (v + l) 0 ≤ S ∧ |(v + l) 1| ≤ ε := by
  obtain ⟨d, hd, hd0, hd1⟩ := exists_latVec_height_small hτ (half_pos hε)
  set R : ℝ := 2 + (2 / d 1 + 1) * |d 0| with hR
  have hR0 : 2 ≤ R := by
    have : 0 ≤ (2 / d 1 + 1) * |d 0| := by positivity
    linarith
  set m : ℤ := ⌈2 * R⌉ with hm
  have hm1 : 2 * R ≤ m := Int.le_ceil _
  have hm2 : (m : ℝ) < 2 * R + 1 := Int.ceil_lt_add_one _
  have hm0 : (0 : ℝ) < m := by linarith
  obtain ⟨c, hc, hc0, hc1⟩ : ∃ c ∈ latVec τ, 1 / 2 ≤ c 0 ∧ |c 1| ≤ ε / (2 * m) := by
    obtain ⟨c, hc, h1, h2⟩ := exists_latVec_height_small hτ (show 0 < min (1 / 2) (ε / (2 * m)) by positivity)
    have h3 := lt_min_iff.1 h2
    have h4 : c ≠ 0 := fun h => by
      rw [h] at h1
      exact lt_irrefl _ h1
    have h5 := one_le_norm_of_mem_latVec hc h4
    have h6 : 1 ≤ c 0 ^ 2 + c 1 ^ 2 := by
      rw [← norm_sq_eq]
      nlinarith
    have h7 : (1 / 2) ^ 2 ≤ c 0 ^ 2 := by nlinarith
    rcases le_total 0 (c 0) with h | h
    · exact ⟨c, hc, by nlinarith, by rw [abs_of_pos h1]; exact h3.2.le⟩
    · refine ⟨-c, neg_mem hc, ?_, ?_⟩
      · rw [PiLp.neg_apply]
        nlinarith
      · rw [PiLp.neg_apply, abs_neg, abs_of_pos h1]
        exact h3.2.le
  refine ⟨R + m * c 0, by positivity, fun v => ?_⟩
  obtain ⟨l, hl, hvl⟩ := exists_near τ v
  have a0 := abs_le.1 ((abs_coord_le (v + l) 0).trans hvl)
  have a1 := abs_le.1 ((abs_coord_le (v + l) 1).trans hvl)
  set k : ℤ := -⌊(v + l) 1 / d 1⌋ with hk
  have k1 : ((-k : ℤ) : ℝ) ≤ (v + l) 1 / d 1 := by
    rw [hk, neg_neg]
    exact Int.floor_le _
  have k2 : (v + l) 1 / d 1 < ((-k : ℤ) : ℝ) + 1 := by
    rw [hk, neg_neg]
    exact Int.lt_floor_add_one _
  push_cast at k1 k2
  have k3 : -k * d 1 ≤ (v + l) 1 := (le_div_iff₀ hd0).1 k1
  have k4 : (v + l) 1 < (-k + 1) * d 1 := (div_lt_iff₀ hd0).1 k2
  have k5 : |(k : ℝ)| ≤ 2 / d 1 + 1 := by
    have b1 : (v + l) 1 / d 1 ≤ 2 / d 1 := div_le_div_of_nonneg_right a1.2 hd0.le
    have b2 : -(2 / d 1) ≤ (v + l) 1 / d 1 := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right a1.1 hd0.le
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have k6 : |(k : ℝ) * d 0| ≤ (2 / d 1 + 1) * |d 0| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right k5 (abs_nonneg _)
  have k7 := abs_le.1 k6
  have c2 : |(m : ℝ) * c 1| ≤ ε / 2 := by
    rw [abs_mul, abs_of_pos hm0]
    calc (m : ℝ) * |c 1| ≤ m * (ε / (2 * m)) := mul_le_mul_of_nonneg_left hc1 hm0.le
      _ = ε / 2 := by field_simp
  have c3 := abs_le.1 c2
  have c4 : R ≤ m * c 0 := by nlinarith
  refine ⟨l + (k • d + m • c), add_mem hl (add_mem (zsmul_mem hd k) (zsmul_mem hc m)), ?_⟩
  have e0 : ∀ i, (v + (l + (k • d + m • c))) i = (v + l) i + (k * d i + m * c i) := by
    intro i
    simp only [PiLp.add_apply, zsmul_coord]
    ring
  rw [e0, e0]
  refine ⟨by linarith [a0.1, k7.1], by linarith [a0.2, k7.2], abs_le.2 ⟨by linarith [c3.1], by linarith [c3.2]⟩⟩
end Slides
open Slides
theorem slides {τ : ℝ} (hτ : GoodTilt τ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ v : R2d, ∃ t : ℝ, 0 ≤ t ∧ t ≤ S ∧ ∃ l ∈ latVec τ, ‖(!₂[t, 0] : R2d) - v - l‖ ≤ ε := by
  obtain ⟨S, hS, h⟩ := slides_coord hτ hε
  refine ⟨S, hS, fun v => ?_⟩
  obtain ⟨l, hl, h0, h1, h2⟩ := h v
  refine ⟨(v + l) 0, h0, h1, l, hl, ?_⟩
  have h3 : ‖(!₂[(v + l) 0, 0] : R2d) - v - l‖ ^ 2 = |(v + l) 1| ^ 2 := by
    rw [norm_sq_eq, sq_abs]
    simp
    ring
  rw [(sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 h3]
  exact h2
theorem slides_from {τ : ℝ} (hτ : GoodTilt τ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (t₀ : ℝ) (v : R2d), ∃ t : ℝ, t₀ ≤ t ∧ t ≤ t₀ + S ∧ ∃ l ∈ latVec τ, ‖(!₂[t, 0] : R2d) - v - l‖ ≤ ε := by
  obtain ⟨S, hS, h⟩ := slides hτ hε
  refine ⟨S, hS, fun t₀ v => ?_⟩
  obtain ⟨t, h0, h1, l, hl, h2⟩ := h (v - !₂[t₀, 0])
  refine ⟨t₀ + t, by linarith, by linarith, l, hl, ?_⟩
  have h3 : (!₂[t₀ + t, 0] : R2d) - v - l = !₂[t, 0] - (v - !₂[t₀, 0]) - l := by
    apply ext2
    · simp
      ring
    · simp
  rw [h3]
  exact h2
theorem norm_rot_sub_le (θ : ℝ) (v : R2d) : ‖rot θ v - v‖ ≤ |θ| * ‖v‖ := by
  have h1 : ‖rot θ v - v‖ ^ 2 = (2 - 2 * Real.cos θ) * ‖v‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    simp only [rot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord]
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.sin_sq_add_cos_sq θ
  have h2 : 2 - 2 * Real.cos θ ≤ θ ^ 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have h3 : ‖rot θ v - v‖ ^ 2 ≤ (|θ| * ‖v‖) ^ 2 := by
    rw [h1, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h3
theorem slides_near {τ : ℝ} (hτ : GoodTilt τ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℝ, 0 ≤ S ∧ ∃ η > 0, ∀ τ' : ℝ, |τ' - τ| ≤ η → ∀ (t₀ : ℝ) (v : R2d), ∃ t : ℝ, t₀ ≤ t ∧ t ≤ t₀ + S ∧
      ∃ l ∈ latVec τ', ‖(!₂[t, 0] : R2d) - v - l‖ ≤ ε := by
  obtain ⟨S, hS, h⟩ := slides hτ (half_pos hε)
  have hP : 0 < S + 2 + ε := by linarith
  refine ⟨S, hS, ε / 2 / (S + 2 + ε), by positivity, fun τ' hτ' t₀ v => ?_⟩
  obtain ⟨l₀, hl₀, hv⟩ := Slides.exists_near τ' (v - !₂[t₀, 0])
  set v₁ := v - !₂[t₀, 0] + l₀ with hv₁
  obtain ⟨t, h0, h1, l, hl, h2⟩ := h v₁
  have ht : ‖(!₂[t, 0] : R2d)‖ = t := by
    refine (sq_eq_sq₀ (norm_nonneg _) h0).1 ?_
    rw [norm_sq_eq]
    simp
  have hl1 : ‖l‖ ≤ S + 2 + ε := by
    have h3 : l = !₂[t, 0] - v₁ - (!₂[t, 0] - v₁ - l) := by abel
    rw [h3]
    refine (norm_sub_le _ _).trans ?_
    have := norm_sub_le (!₂[t, 0] : R2d) v₁
    linarith
  have hl' : rot (τ' - τ) l ∈ latVec τ' := by
    obtain ⟨a, b, rfl⟩ := hl
    refine ⟨a, b, ?_⟩
    rw [rot_add, rot_smul, rot_smul, rot_e, rot_e]
    congr 3 <;> ring
  refine ⟨t₀ + t, by linarith, by linarith, rot (τ' - τ) l + l₀, add_mem hl' hl₀, ?_⟩
  have h4 : (!₂[t₀ + t, 0] : R2d) - v - (rot (τ' - τ) l + l₀) = (!₂[t, 0] - v₁ - l) - (rot (τ' - τ) l - l) := by
    have h5 : (!₂[t₀ + t, 0] : R2d) = !₂[t₀, 0] + !₂[t, 0] := by apply ext2 <;> simp
    rw [h5, hv₁]
    abel
  rw [h4]
  have h6 : ‖rot (τ' - τ) l - l‖ ≤ ε / 2 := by
    refine (norm_rot_sub_le _ _).trans ?_
    calc |τ' - τ| * ‖l‖ ≤ ε / 2 / (S + 2 + ε) * (S + 2 + ε) := mul_le_mul hτ' hl1 (norm_nonneg _) (by positivity)
      _ = ε / 2 := div_mul_cancel₀ _ hP.ne'
  linarith [norm_sub_le (!₂[t, 0] - v₁ - l) (rot (τ' - τ) l - l)]
end
end E99Hoop
end

section -- E99Hoop.Poly.Seq
open scoped EuclideanGeometry
open Real Set Filter Topology MeasureTheory
namespace E99Hoop
theorem HoopSeq.exists_round_tri {A : ℕ → Finset R2d} (hA : HoopSeq A) :
    ∃ (o : ℕ → R2d) (tri : ℕ → Finset (Finset R2d)), (∀ n, IsDelaunay (A n) (tri n)) ∧
      (∀ n, ∀ T ∈ tri n, AdmissibleF T) ∧
      (∀ n, 0 ≤ Ex (tri n) ∧ Ex (tri n) ≤ √3 / 4 * (2 * π * radius (A n) + 2)) ∧
      (∀ n, 400 ≤ Metric.diam (A n : Set R2d) → RoundAt (A n) (o n)) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, Metric.closedBall (o n) ((1 - ε) * radius (A n)) ⊆ convexHull ℝ (A n : Set R2d) ∧
        convexHull ℝ (A n : Set R2d) ⊆ Metric.closedBall (o n) ((1 + ε) * radius (A n)) := by
  have h1 : ∀ n, ∃ 𝒯, IsDelaunay (A n) 𝒯 ∧ (∀ T ∈ 𝒯, AdmissibleF T) ∧
      0 ≤ Ex 𝒯 ∧ Ex 𝒯 ≤ √3 / 4 * (2 * π * radius (A n) + 2) := by
    intro n
    obtain ⟨k, v, h⟩ := isBareHoop_iff.1 (hA.bare n)
    obtain ⟨𝒯, h2, h3, -, -, h4, h5⟩ := h.triangulated (hA.opt n)
    refine ⟨𝒯, h2, h3, h4, h5.trans (le_of_eq ?_)⟩
    rw [radius]
    ring
  have h2 : ∀ n, ∃ o, 400 ≤ Metric.diam (A n : Set R2d) → RoundAt (A n) o := by
    intro n
    by_cases hD : 400 ≤ Metric.diam (A n : Set R2d)
    · obtain ⟨k, v, h⟩ := isBareHoop_iff.1 (hA.bare n)
      obtain ⟨o, ho⟩ := h.exists_roundAt_opt (hA.opt n).1 hD
      exact ⟨o, fun _ => ho⟩
    · exact ⟨0, fun h => absurd h hD⟩
  choose tri t1 t2 t3 using h1
  choose o ho using h2
  refine ⟨o, tri, t1, t2, t3, ho, fun ε hε => ?_⟩
  filter_upwards [hA.diam.eventually_ge_atTop 400, (Real.tendsto_sqrt_atTop.comp hA.diam).eventually_ge_atTop (11 / 5 / ε)] with n hn hn'
  have hr := ho n hn
  obtain ⟨-, hs⟩ := sqrt_facts hn
  have h3 : 11 / 10 * √(Metric.diam (A n : Set R2d)) ≤ ε * radius (A n) := by
    rw [Function.comp_apply, div_le_iff₀ hε] at hn'
    have h4 := mul_le_mul_of_nonneg_right hn' (Real.sqrt_nonneg (Metric.diam (A n : Set R2d)))
    have h5 : √(Metric.diam (A n : Set R2d)) * ε * √(Metric.diam (A n : Set R2d)) = ε * Metric.diam (A n : Set R2d) := by
      rw [mul_right_comm, ← sq, hs, mul_comm]
    rw [radius]
    linarith
  constructor
  · refine (Metric.closedBall_subset_closedBall ?_).trans hr.inside
    rw [radius] at h3 ⊢
    linarith
  · intro x hx
    have h4 := hr.outer x hx
    rw [Metric.mem_closedBall]
    rw [radius] at h3 ⊢
    linarith
end E99Hoop
end

section -- E99Hoop.Close.Near
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc det2_pos_of_isSide IsLexMinimalOptimum core diamPoints IsEdgeT
  primeEdges primeFaces)
namespace E99Hoop.Close
open E99Hoop.SecOne
theorem exists_near_hull {K : Set R2d} (hK : Convex ℝ K) {o z y : R2d} {R δ : ℝ} (hsm : 10000 * δ ≤ R) (hR : 40 ≤ R)
    (hin : Metric.closedBall o (R - δ) ⊆ K) (hz : z ∈ K) (hz1 : R - δ ≤ dist z o) (hz2 : dist z o ≤ R + δ)
    (hyz : dist y z ≤ 2) (hlow : inner ℝ (y - z) (z - o) ≤ dist z o / 12) : ∃ q ∈ K, dist y q ≤ 1 / 3 := by
  set r := dist z o with hr
  have hr0 : 0 < r := by linarith
  have hrn : ‖z - o‖ = r := by rw [hr, dist_eq_norm]
  set u : R2d := r⁻¹ • (z - o) with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_smul, hrn, norm_inv, Real.norm_eq_abs, abs_of_pos hr0, inv_mul_cancel₀ hr0.ne']
  set q : R2d := y - (1 / 3 : ℝ) • u with hq
  have hyq : dist y q = 1 / 3 := by
    rw [dist_eq_norm, hq, sub_sub_cancel, norm_smul, hu1]
    norm_num
  have hqz : ‖q - z‖ ≤ 7 / 3 := by
    have h1 : q - z = (y - z) - (1 / 3 : ℝ) • u := by rw [hq]; abel
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, hu1, ← dist_eq_norm]
    norm_num
    linarith
  have hinq : inner ℝ (q - z) (z - o) ≤ -(r / 4) := by
    have h1 : q - z = (y - z) - (1 / 3 : ℝ) • u := by rw [hq]; abel
    have h2 : inner ℝ u (z - o) = r := by
      rw [hu, real_inner_smul_left, real_inner_self_eq_norm_sq, hrn]
      field_simp
    rw [h1, inner_sub_left, real_inner_smul_left, h2]
    linarith
  set L := R / 20 with hL
  have hL1 : 1 ≤ L := by rw [hL]; linarith
  set c : R2d := z + L • (q - z) with hc
  have hcK : c ∈ K := by
    apply hin
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : c - o = (z - o) + L • (q - z) := by rw [hc]; abel
    have h2 : ‖c - o‖ ^ 2 ≤ (R - δ) ^ 2 := by
      rw [h1, norm_add_sq_real, inner_smul_right, real_inner_comm, norm_smul, hrn, Real.norm_eq_abs, abs_of_pos (by linarith)]
      have h3 : ‖q - z‖ ^ 2 ≤ (7 / 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hqz 2
      have h4 : L * inner ℝ (q - z) (z - o) ≤ L * (-(r / 4)) := mul_le_mul_of_nonneg_left hinq (by linarith)
      have h5 : (L * ‖q - z‖) ^ 2 ≤ L ^ 2 * (7 / 3) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      have h6 : r ^ 2 ≤ (R + δ) ^ 2 := pow_le_pow_left₀ hr0.le hz2 2
      have h7 : R * (R - δ) ≤ R * r := mul_le_mul_of_nonneg_left hz1 (by linarith)
      have h8 : R * (10000 * δ) ≤ R * R := mul_le_mul_of_nonneg_left hsm (by linarith)
      rw [hL] at h4 h5 ⊢
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1 h2
  refine ⟨q, ?_, hyq.le⟩
  have h1 : q = (1 - L⁻¹) • z + L⁻¹ • c := by
    rw [hc, smul_add, smul_smul, inv_mul_cancel₀ (by linarith)]
    module
  rw [h1]
  exact hK hz hcK (sub_nonneg.2 (inv_le_one_of_one_le₀ hL1)) (by positivity) (by ring)
theorem exists_third {X : Finset R2d} (h3 : 3 ≤ X.card) (a b : R2d) : ∃ c ∈ X, c ≠ a ∧ c ≠ b := by
  by_contra hno
  push Not at hno
  have hsub : X ⊆ {a, b} := by
    intro c hc
    by_cases h : c = a
    · rw [h]
      exact Finset.mem_insert_self _ _
    · rw [hno c hc h]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have h1 := Finset.card_le_card hsub
  have h2 : ({a, b} : Finset R2d).card ≤ 2 := Finset.card_le_two
  omega
theorem eq_zero_of_normal {d w p : R2d} (hd : d ≠ 0) (h1 : inner ℝ w d = 0) (h2 : 0 ≤ cross d w) (h3 : 0 < cross d p)
    (h4 : inner ℝ w p ≤ 0) : w = 0 := by
  have hd2 : 0 < d 0 ^ 2 + d 1 ^ 2 := by rw [← norm_sq_eq]; exact pow_pos (norm_pos_iff.2 hd) 2
  rw [inner_eq] at h1 h4
  unfold cross at h2 h3
  have h5 : (d 0 ^ 2 + d 1 ^ 2) * (w 0 * p 0 + w 1 * p 1) = (d 0 * w 1 - d 1 * w 0) * (d 0 * p 1 - d 1 * p 0) := by
    linear_combination (d 0 * p 0 + d 1 * p 1) * h1
  have h6 : (d 0 * w 1 - d 1 * w 0) * (d 0 * p 1 - d 1 * p 0) ≤ 0 := by
    rw [← h5]
    exact mul_nonpos_of_nonneg_of_nonpos hd2.le h4
  have h7 : d 0 * w 1 - d 1 * w 0 = 0 := by
    rcases h2.lt_or_eq with h | h
    · exact absurd (mul_pos h h3) (not_lt.2 h6)
    · exact h.symm
  apply ext2
  · have : (d 0 ^ 2 + d 1 ^ 2) * w 0 = 0 := by linear_combination d 0 * h1 - d 1 * h7
    exact (mul_eq_zero.1 this).resolve_left hd2.ne'
  · have : (d 0 ^ 2 + d 1 ^ 2) * w 1 = 0 := by linear_combination d 1 * h1 + d 0 * h7
    exact (mul_eq_zero.1 this).resolve_left hd2.ne'
section Lex
variable {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
include h
theorem mem_of_mem_hull {X : Finset R2d} (hX : IsCell A X) {y : R2d} (hy : y ∈ core A)
    (hyX : y ∈ convexHull ℝ (X : Set R2d)) : y ∈ X := by
  have hyV : Erdos99.toC y ∈ Erdos99.cVerts (core A) := by
    rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply]
    exact hy
  by_cases hi : y ∈ interior (convexHull ℝ (X : Set R2d))
  · exfalso
    have h1 : Erdos99.toC y ∈ Erdos99.cInterior X := by
      have h2 : (Erdos99.toC.toHomeomorph : R2d → ℂ) '' interior (convexHull ℝ (X : Set R2d)) =
          interior ((Erdos99.toC.toHomeomorph : R2d → ℂ) '' convexHull ℝ (X : Set R2d)) := Homeomorph.image_interior _ _
      have h3 : (Erdos99.toC.toHomeomorph : R2d → ℂ) '' convexHull ℝ (X : Set R2d) = convexHull ℝ (Erdos99.toC '' (X : Set R2d)) :=
        LinearMap.image_convexHull Erdos99.toC.toLinearEquiv.toLinearMap _
      unfold Erdos99.cInterior
      rw [← h3, ← h2]
      exact ⟨y, hi, rfl⟩
    exact Erdos99Lean.face_subset_compl' hX.2.2 h1 (Or.inl (Finset.mem_coe.2 hyV))
  · obtain ⟨a, ha, hya⟩ := Erdos99Lean.frontier_subset_sides hX.2.1 hX.three_le ⟨subset_closure hyX, hi⟩
    have hs := isSide_polySucc hX.2.1 hX.three_le ha
    have he := IsCell.side_edge h hX hs
    have hseg : Erdos99.toC y ∈ EstablishedExternalResults.edgeSeg s(Erdos99.toC a, Erdos99.toC (polySucc X a)) := by
      rw [EstablishedExternalResults.edgeSeg_mk]
      obtain ⟨s, t, hs', ht', hst, rfl⟩ := hya
      exact ⟨s, t, hs', ht', hst, by rw [map_add, map_smul, map_smul]⟩
    rcases Sym2.mem_iff.1 ((lex_plane h).vertex_mem _ he _ hyV hseg) with h1 | h1
    · rw [Erdos99.toC.injective h1]
      exact ha
    · rw [Erdos99.toC.injective h1]
      exact hs.2.1
theorem mem_of_near_hull {X : Finset R2d} (hX : IsCell A X) {y q : R2d} (hy : y ∈ core A)
    (hq : q ∈ convexHull ℝ (X : Set R2d)) (hyq : dist y q ≤ 1 / 3) : y ∈ X := by
  by_cases hyX : y ∈ convexHull ℝ (X : Set R2d)
  · exact mem_of_mem_hull h hX hy hyX
  exfalso
  have h3 := hX.three_le
  obtain ⟨p, hp, hmin, hvar⟩ := Erdos99Lean.exists_nearest (Finset.card_pos.1 (by omega : 0 < X.card)) y
  have hyp : ‖y - p‖ ≤ 1 / 3 := (hmin q hq).trans (by rw [← dist_eq_norm]; exact hyq)
  have hw : y - p ≠ 0 := by
    intro h0
    rw [sub_eq_zero.1 h0] at hyX
    exact hyX hp
  have hfr : p ∈ frontier (convexHull ℝ (X : Set R2d)) := by
    refine ⟨subset_closure hp, fun hi => ?_⟩
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hi
    have hn := norm_pos_iff.2 hw
    have h1 : p + (ρ / 2 / ‖y - p‖) • (y - p) ∈ convexHull ℝ (X : Set R2d) := by
      apply interior_subset (hball _)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        div_mul_cancel₀ _ hn.ne']
      linarith
    have h2 := hvar _ h1
    rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at h2
    have h4 : 0 < ρ / 2 / ‖y - p‖ * ‖y - p‖ ^ 2 := by positivity
    linarith
  obtain ⟨a, ha, hpa⟩ := Erdos99Lean.frontier_subset_sides hX.2.1 h3 hfr
  have hs := isSide_polySucc hX.2.1 h3 ha
  set b := polySucc X a with hb
  have hyA : ∀ x ∈ X, 1 ≤ dist y x := by
    intro x hx
    apply lex_sepCore h y hy x (hX.1 hx)
    rintro rfl
    exact hyX (subset_convexHull ℝ _ (Finset.mem_coe.2 hx))
  have hya := hyA a ha
  have hyb := hyA b hs.2.1
  have hyp' : dist y p ≤ 1 / 3 := by rw [dist_eq_norm]; exact hyp
  have hda : dist y a ≤ dist y p + dist a p := by rw [dist_comm a p]; exact dist_triangle _ _ _
  have hdb : dist y b ≤ dist y p + dist p b := dist_triangle _ _ _
  rcases (Finset.mem_filter.1 (IsCell.side_mem h hX hs)).2.1 with hunit | hedge
  · have h1 := dist_add_dist_of_mem_segment hpa
    simp only at hunit
    linarith
  · obtain ⟨s, t, hs0, ht0, hst, hpe⟩ := hpa
    have hs1 : 0 < s := by
      rcases hs0.lt_or_eq with h1 | h1
      · exact h1
      · exfalso
        have h2 : p = b := by rw [← hpe, ← h1, show t = 1 by linarith, zero_smul, one_smul, zero_add]
        rw [h2] at hyp'
        linarith
    have ht1 : 0 < t := by
      rcases ht0.lt_or_eq with h1 | h1
      · exact h1
      · exfalso
        have h2 : p = a := by rw [← hpe, ← h1, show s = 1 by linarith, zero_smul, one_smul, add_zero]
        rw [h2] at hyp'
        linarith
    obtain ⟨c, hc, hca, hcb⟩ := exists_third h3 a b
    have hcl : 0 < cross (b - a) (c - a) := det2_pos_of_isSide hX.2.1 hs hc hca hcb
    have hyl : 0 ≤ cross (b - a) (y - a) := ((isHull_iff h).2 hedge).2.2.2 y hy
    have ea : a - p = (-t) • (b - a) := by
      rw [← hpe, show s = 1 - t by linarith]
      module
    have eb : b - p = s • (b - a) := by
      rw [← hpe, show t = 1 - s by linarith]
      module
    have v1 := hvar a (subset_convexHull ℝ _ (Finset.mem_coe.2 ha))
    have v2 := hvar b (subset_convexHull ℝ _ (Finset.mem_coe.2 hs.2.1))
    have v3 := hvar c (subset_convexHull ℝ _ (Finset.mem_coe.2 hc))
    rw [ea, real_inner_smul_right] at v1
    rw [eb, real_inner_smul_right] at v2
    have hperp : inner ℝ (y - p) (b - a) = 0 := by
      apply le_antisymm
      · exact nonpos_of_mul_nonpos_right v2 hs1
      · by_contra hneg
        push Not at hneg
        have := mul_pos_of_neg_of_neg (neg_lt_zero.2 ht1) hneg
        linarith
    have hpl : ∀ x : R2d, cross (b - a) (x - p) = cross (b - a) (x - a) := by
      intro x
      have h1 : x - p = (x - a) + (-t) • (b - a) := by rw [← ea]; abel
      rw [h1, cross_add_right, cross_smul_right, cross_self, mul_zero, add_zero]
    exact hw (eq_zero_of_normal (sub_ne_zero.2 hs.2.2.1.symm) hperp (by rw [hpl]; exact hyl) (by rw [hpl]; exact hcl) v3)
omit h in
theorem inner_partner_le {o z z' y : R2d} {R δ : ℝ} (hδ : 0 ≤ δ) (hsm : 10000 * δ ≤ R) (hR : 40 ≤ R)
    (hD : Metric.diam (A : Set R2d) = 2 * R) (hz' : z' ∈ A) (hzz : dist z z' = Metric.diam (A : Set R2d))
    (hy : y ∈ A) (hz1 : R - δ ≤ dist z o) (hz2 : dist z o ≤ R + δ) (hz3 : dist z' o ≤ R + δ) (hyz : dist y z ≤ 2) :
    ‖(z - o) + (z' - o)‖ ≤ 3 / 100 * R ∧ inner ℝ (y - z) (z - o) ≤ dist z o / 12 := by
  have hs : ‖(z - o) + (z' - o)‖ ≤ 3 / 100 * R := by
    have hpar := parallelogram_law_with_norm ℝ (z - o) (z' - o)
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm z z', ← dist_eq_norm z o, ← dist_eq_norm z' o, hzz, hD] at hpar
    have h1 : dist z o * dist z o ≤ (R + δ) * (R + δ) := mul_self_le_mul_self dist_nonneg hz2
    have h2 : dist z' o * dist z' o ≤ (R + δ) * (R + δ) := mul_self_le_mul_self dist_nonneg hz3
    have h8 : R * (10000 * δ) ≤ R * R := mul_le_mul_of_nonneg_left hsm (by linarith)
    have h9 : δ * (10000 * δ) ≤ δ * R := mul_le_mul_of_nonneg_left hsm hδ
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1
    nlinarith
  refine ⟨hs, ?_⟩
  have h1 := inner_partner_nonneg hy hz' hzz
  have h2 : z - z' = (2 : ℝ) • (z - o) - ((z - o) + (z' - o)) := by module
  have h3 : z - y = -(y - z) := by abel
  rw [h2, h3, inner_sub_left, real_inner_smul_left, inner_neg_right, inner_neg_right, real_inner_comm] at h1
  have h4 := abs_le.1 (abs_real_inner_le_norm ((z - o) + (z' - o)) (y - z))
  have h5 : ‖(z - o) + (z' - o)‖ * ‖y - z‖ ≤ 3 / 100 * R * 2 :=
    mul_le_mul hs (by rw [← dist_eq_norm]; exact hyz) (norm_nonneg _) (by linarith)
  linarith [h4.2]
theorem mem_of_near_corner {X : Finset R2d} (hX : IsCell A X) {o : R2d} {R δ : ℝ} (hδ : 0 ≤ δ) (hsm : 10000 * δ ≤ R) (hR : 40 ≤ R)
    (hD : Metric.diam (A : Set R2d) = 2 * R) (hin : Metric.closedBall o (R - δ) ⊆ convexHull ℝ (X : Set R2d))
    (hout : ∀ x ∈ A, dist x o ≤ R + δ) (hN : NearRound X o R δ) {z y : R2d} (hz : z ∈ X) (hzF : z ∈ diamPoints A)
    (hy : y ∈ core A) (hyz : dist y z ≤ 2) : y ∈ X := by
  obtain ⟨hzA, z', hz', hzz⟩ := (Erdos99Lean.mem_diamPoints A z).1 hzF
  have hz1 := hN.le_dist_corner hz
  obtain ⟨-, hlow⟩ := inner_partner_le hδ hsm hR hD hz' hzz (Erdos99Lean.core_subset A hy) hz1 (hout z hzA) (hout z' hz') hyz
  obtain ⟨q, hq, hyq⟩ := exists_near_hull (convex_convexHull ℝ _) hsm hR hin (subset_convexHull ℝ _ (Finset.mem_coe.2 hz)) hz1
    (hout z hzA) hyz hlow
  exact mem_of_near_hull h hX hy hq hyq
end Lex
end E99Hoop.Close
end

section -- E99Hoop.SecOne.SatDefs
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT)
namespace E99Hoop.SecOne
noncomputable section
def rimM (δ : ℝ) : ℕ := ⌈32 / δ⌉₊
def rimPt (δ : ℝ) (j : ℕ) : R2d := e (2 * Real.pi * j / rimM δ)
def rimBump (δ : ℝ) (j : ℕ) (y : R2d) : ℝ := max 0 (δ - ‖y - rimPt δ j‖)
def coreBump (δ : ℝ) (y : R2d) : ℝ := max 0 (1 - δ / 4 - ‖y‖)
def bumpSum (δ : ℝ) (y : R2d) : ℝ := coreBump δ y + ∑ j ∈ Finset.range (rimM δ), rimBump δ j y
def tent (δ : ℝ) (j : ℕ) (y : R2d) : ℝ := rimBump δ j y / bumpSum δ y
def coreTent (δ : ℝ) (y : R2d) : ℝ := coreBump δ y / bumpSum δ y
def tentLip (δ : ℝ) : ℝ := 4 * (rimM δ + 2) / δ
def place (o : R2d) (R : ℝ) (p : R2d × R2d) : R2d := R⁻¹ • (midpt p - o)
def edir (p : R2d × R2d) : R2d := p.2 - p.1
def rimTan (δ : ℝ) (j : ℕ) : R2d := J (rimPt δ j)
def cutPos (δ : ℝ) (j : ℕ) : R2d := rimTan δ j + (4 * δ) • J (rimTan δ j)
def cutNeg (δ : ℝ) (j : ℕ) : R2d := rimTan δ j - (4 * δ) • J (rimTan δ j)
def cutFun (o : R2d) (R δ : ℝ) (j : ℕ) (ξ : R2d) (p : R2d × R2d) : ℝ := tent δ j (place o R p) * Real.sign (cross ξ (edir p))
def share (X : Finset R2d) : ℝ := (wt X : ℝ) / X.card
def rimF (A : Finset R2d) (o : R2d) (R δ : ℝ) (j : ℕ) : ℝ := ∑ p ∈ edgesT A, tent δ j (place o R p)
def rimW (A : Finset R2d) (o : R2d) (R δ : ℝ) (j : ℕ) : ℝ := ∑ X ∈ excCells A, ∑ p ∈ ccwSides X, share X * tent δ j (place o R p)
def innerW (A : Finset R2d) (o : R2d) (R δ : ℝ) : ℝ := ∑ X ∈ excCells A, ∑ p ∈ ccwSides X, share X * coreTent δ (place o R p)
def rimNet (A : Finset R2d) (o : R2d) (R δ : ℝ) (j : ℕ) : ℝ :=
  1 / 2 * ∑ p ∈ strips A, (tent δ j (place o R p) - tent δ j (place o R (hopEnd (core A) p))) * Real.sign (cross (rimTan δ j) (edir p))
structure TentFacts (δ : ℝ) : Prop where
  tent_nonneg : ∀ j y, 0 ≤ tent δ j y
  coreTent_nonneg : ∀ y, 0 ≤ coreTent δ y
  sum_eq : ∀ y : R2d, ‖y‖ ≤ 1 + δ / 4 → coreTent δ y + ∑ j ∈ Finset.range (rimM δ), tent δ j y = 1
  core_zero : ∀ y : R2d, 1 - δ / 4 ≤ ‖y‖ → coreTent δ y = 0
  core_one : ∀ y : R2d, ‖y‖ ≤ 1 - δ → coreTent δ y = 1
  lip : ∀ j, ∀ y y' : R2d, ‖y‖ ≤ 1 + δ / 4 → ‖y'‖ ≤ 1 + δ / 4 → |tent δ j y - tent δ j y'| ≤ tentLip δ * ‖y - y'‖
  supp : ∀ j y, tent δ j y ≠ 0 → ‖y - rimPt δ j‖ < δ
  near : ∀ v : R2d, ‖v‖ = 1 → ∀ s : ℝ, 0 ≤ s →
    (((Finset.range (rimM δ)).filter (fun j => ‖rimPt δ j - v‖ ≤ s)).card : ℝ) ≤ 40 * s / δ + 4
  crit : ∀ c : ℂ, ‖c‖ = 1 → (((Finset.range (rimM δ)).filter
    (fun j => ∃ u : R2d, ‖u‖ = 1 ∧ ‖Erdos99.dir6 u - c‖ ≤ 2 * δ ∧ |cross (rimTan δ j) u| ≤ 8 * δ)).card : ℝ) ≤ 10000
  cutPos_ne : ∀ j, cutPos δ j ≠ 0
  cutNeg_ne : ∀ j, cutNeg δ j ≠ 0
  sign_pos_near : ∀ j, ∀ u : R2d, ‖u‖ = 1 → ‖u - rimTan δ j‖ ≤ 2 * δ → Real.sign (cross (cutPos δ j) u) = -1
  sign_neg_near : ∀ j, ∀ u : R2d, ‖u‖ = 1 → ‖u - rimTan δ j‖ ≤ 2 * δ → Real.sign (cross (cutNeg δ j) u) = 1
  sign_pos_far : ∀ j, ∀ u : R2d, ‖u‖ = 1 → 8 * δ < |cross (rimTan δ j) u| →
    Real.sign (cross (cutPos δ j) u) = Real.sign (cross (rimTan δ j) u)
  sign_neg_far : ∀ j, ∀ u : R2d, ‖u‖ = 1 → 8 * δ < |cross (rimTan δ j) u| →
    Real.sign (cross (cutNeg δ j) u) = Real.sign (cross (rimTan δ j) u)
def rimLong (A : Finset R2d) (o : R2d) (R δ c : ℝ) (j : ℕ) : ℝ :=
  ∑ p ∈ (edgesT A).filter (fun p => c * Metric.diam (A : Set R2d) < dist p.1 p.2), tent δ j (place o R p)
def stripCut (A : Finset R2d) (o : R2d) (R δ : ℝ) (j : ℕ) (ξ : R2d) : ℝ :=
  1 / 2 * ∑ p ∈ strips A, (cutFun o R δ j ξ p - cutFun o R δ j ξ (hopEnd (core A) p))
structure RimRound (A : Finset R2d) (o : R2d) (κ c : ℝ) : Prop where
  corner : ∀ v ∈ diamPoints A, (1 / 2 - κ) * Metric.diam (A : Set R2d) ≤ dist v o ∧ dist v o ≤ (1 / 2 + κ) * Metric.diam (A : Set R2d)
  ball : ∀ x ∈ A, dist x o ≤ (1 / 2 + κ) * Metric.diam (A : Set R2d)
  dir : ∀ v w, IsEdgeT A v w → dist v w ≤ c * Metric.diam (A : Set R2d) → ∀ x ∈ segment ℝ v w,
    ‖sideDir v w - J (‖x - o‖⁻¹ • (x - o))‖ ≤ κ
theorem RimRound.mono {A : Finset R2d} {o : R2d} {κ c c' : ℝ} (h : RimRound A o κ c) (hc : c' ≤ c) : RimRound A o κ c' :=
  ⟨h.corner, h.ball, fun v w hs hd => h.dir v w hs (hd.trans (mul_le_mul_of_nonneg_right hc Metric.diam_nonneg))⟩
theorem exists_rimRound {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 200) :
    ∃ c > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset R2d, IsLexMinimalOptimum n A → ∃ o : R2d, RimRound A o κ c := by
  obtain ⟨c, hc, N, hN⟩ := exists_round hκ0 hκ1
  refine ⟨c, hc, N, fun n hn A h => ?_⟩
  obtain ⟨o, h1, h2, -, h4⟩ := hN n hn A h.isMinimalOptimum.isOptimal
  refine ⟨o, h2, fun x hx => ?_, h4⟩
  have hsub : convexHull ℝ (Erdos99.hullVertices A : Set R2d) ⊆ Metric.closedBall o ((1 / 2 + κ) * Metric.diam (A : Set R2d)) := by
    refine convexHull_min (fun v hv => ?_) (convex_closedBall _ _)
    have := h1.outer v (Finset.mem_coe.1 hv)
    rw [Metric.mem_closedBall]
    linarith
  have hx' : x ∈ convexHull ℝ (Erdos99.hullVertices A : Set R2d) := by
    rw [Erdos99.convexHull_hullVertices]
    exact subset_convexHull ℝ _ (Finset.mem_coe.2 hx)
  exact Metric.mem_closedBall.1 (hsub hx')
theorem revDart_edir (p : R2d × R2d) : edir (revDart p) = -edir p := by
  unfold edir
  rw [revDart_fst, revDart_snd, neg_sub]
theorem place_revDart (o : R2d) (R : ℝ) (p : R2d × R2d) : place o R (revDart p) = place o R p := by
  unfold place
  rw [midpt_revDart]
theorem cutFun_revDart (o : R2d) (R δ : ℝ) (j : ℕ) (ξ : R2d) (p : R2d × R2d) :
    cutFun o R δ j ξ (revDart p) = -cutFun o R δ j ξ p := by
  unfold cutFun
  have h1 : cross ξ (-edir p) = -cross ξ (edir p) := by
    unfold cross
    simp only [PiLp.neg_apply]
    ring
  rw [place_revDart, revDart_edir, h1, Real.sign_neg, mul_neg]
end
end E99Hoop.SecOne
end

section -- E99Hoop.Delaunay.Main
open scoped EuclideanGeometry
open Real Set MeasureTheory
namespace E99Hoop
noncomputable section
namespace IsDelaunay
variable {Y : Finset R2d} {𝒯 𝒮 : Finset (Finset R2d)}
open Classical in
theorem card_edge_eq_two (h : IsDelaunay Y 𝒯) {T : Finset R2d} (hT : T ∈ 𝒯) {a b c : R2d} (h1 : TriOf T a b c)
    (hy : ∃ y ∈ convexHull ℝ (Y : Set R2d), ori a b y < 0) : (𝒯.filter fun S => a ∈ S ∧ b ∈ S).card = 2 := by
  obtain ⟨T', ⟨hT', hne, ha, hb⟩, hu⟩ := h.existsUnique_across hT h1 hy
  rw [Finset.card_eq_two]
  refine ⟨T, T', hne.symm, ?_⟩
  ext S
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hS, haS, hbS⟩
    by_cases hST : S = T
    · exact Or.inl hST
    · exact Or.inr (hu S ⟨hS, hST, haS, hbS⟩)
  · rintro (rfl | rfl)
    · exact ⟨hT, h1.ha, h1.hb⟩
    · exact ⟨hT', ha, hb⟩
theorem exists_across_of_cover (h : IsDelaunay Y 𝒯) {T : Finset R2d} (hT : T ∈ 𝒯) {a b c z : R2d} (h1 : TriOf T a b c)
    (hz : z ∈ segment ℝ a b) (hcov : ∀ x : R2d, dist x z ≤ 11 / 10 → ∃ y ∈ Y, dist x y ≤ 1) : ∃ T' ∈ 𝒯, ∃ d, TriOf T' b a d := by
  obtain ⟨hab, -, -⟩ := ne_of_ori_pos h1.2
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  have hn : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hab.symm)
  refine h.exists_across hT h1 ⟨s • a + t • b + (-(1 / 20 / ‖b - a‖)) • J (b - a), ?_, ?_⟩
  · refine closedBall_subset_hull_of_cover hcov ?_
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_J, norm_neg, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hn.ne']
  · rw [ori_add_smul, ori_comb2 _ _ _ _ hst, ori_left, ori_right, mul_zero, mul_zero, add_zero, zero_add, neg_mul]
    exact neg_neg_of_pos (mul_pos (by positivity) (cross_sub_J_pos hab))
theorem card_meeting_le (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯) {z : R2d} {r : ℝ} (hr : 0 ≤ r) (hA : ∀ T ∈ 𝒮, AdmissibleF T)
    (hm : ∀ T ∈ 𝒮, (convexHull ℝ (T : Set R2d) ∩ Metric.closedBall z r).Nonempty) : (𝒮.card : ℝ) ≤ 8 * (r + 2) ^ 2 := by
  have h1 := h.card_mul_le h𝒮 (z := z) (R := r + 2) (by linarith) (fun T hT => (hA T hT).le_triVol) (by
    intro T hT t ht
    obtain ⟨x, hx, hxz⟩ := hm T hT
    have h2 := (hA T hT).dist_le_two_of_mem (subset_convexHull ℝ _ (Finset.mem_coe.2 ht)) hx
    have h3 := Metric.mem_closedBall.1 hxz
    linarith [dist_triangle t x z])
  have h2 : (1.732 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h3 : π ≤ 3.15 := Real.pi_lt_d2.le
  have h4 : π * (r + 2) ^ 2 ≤ 3.15 * (r + 2) ^ 2 := by gcongr
  have h5 : (𝒮.card : ℝ) * (1.732 / 4) ≤ 𝒮.card * (√3 / 4) := by gcongr
  have h6 : 0 ≤ (r + 2) ^ 2 := sq_nonneg _
  linarith
end IsDelaunay
theorem ori_lat_pos (θ : ℝ) : 0 < ori 0 (e θ) (e (θ + π / 3)) := by
  rw [ori, sub_zero, sub_zero, cross_e_e, add_sub_cancel_left, Real.sin_pi_div_three]
  positivity
theorem unitLattice_cover (θ : ℝ) (o x : R2d) : ∃ s ∈ unitLattice θ o, dist x s ≤ 1 := by
  obtain ⟨hz, -⟩ := eq_bary (ori_lat_pos θ).ne' (x - o)
  set α := ori (e (θ + π / 3)) 0 (x - o) / ori 0 (e θ) (e (θ + π / 3))
  set β := ori 0 (e θ) (x - o) / ori 0 (e θ) (e (θ + π / 3))
  refine ⟨o + ((round α : ℝ) • e θ + (round β : ℝ) • e (θ + π / 3)), ⟨round α, round β, rfl⟩, ?_⟩
  have e1 : x - (o + ((round α : ℝ) • e θ + (round β : ℝ) • e (θ + π / 3))) =
      (α - round α) • e θ + (β - round β) • e (θ + π / 3) := by
    rw [← sub_sub, hz]
    module
  have h1 := abs_le.1 (abs_sub_round α)
  have h2 := abs_le.1 (abs_sub_round β)
  have h3 : dist x (o + ((round α : ℝ) • e θ + (round β : ℝ) • e (θ + π / 3))) ^ 2 ≤ 1 := by
    rw [dist_eq_norm, e1, norm_sq_lat]
    obtain ⟨a1, a2⟩ := h1
    obtain ⟨b1, b2⟩ := h2
    nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b2),
      sq_nonneg (α - round α - (β - round β))]
  exact (sq_le_one_iff₀ dist_nonneg).1 h3
theorem lattice_example (θ : ℝ) (a : R2d) : ∃ (A : Finset R2d) (𝒯 : Finset (Finset R2d)), (A : Set R2d) ⊆ unitLattice θ a ∧ IsDelaunay A 𝒯 ∧
    Match A θ a 0 ∧ ∀ k : ℕ, ∃ T ∈ 𝒯, TriOf T a (nbr θ a k) (nbr θ a (k + 1)) := by
  have hcov : ∀ z ∈ ({a} : Set R2d), ∀ x : R2d, dist x z ≤ 11 / 10 → ∃ y ∈ unitLattice θ a, dist x y ≤ 1 :=
    fun _ _ x _ => unitLattice_cover θ a x
  have hU : ({a} : Set R2d) ⊆ Metric.closedBall a 0 := by
    rintro x rfl
    simp
  obtain ⟨A, 𝒯, hA, h⟩ := exists_region (R := 3) (sep_unitLattice θ a) (singleton_nonempty a) hU (by norm_num) hcov
  have hreg := (h.region (sep_unitLattice θ a) hU (by norm_num) hcov hA).2
  have haA : a ∈ A := (hA a).2 ⟨self_mem_unitLattice θ a, by rw [dist_self]; norm_num⟩
  have hm : Match A θ a 0 :=
    ⟨by norm_num, fun y hy _ => ⟨y, ((hA y).1 hy).1, by rw [dist_self]⟩, fun x hx hd => ⟨x, (hA x).2 ⟨hx, by linarith⟩, by rw [dist_self]⟩⟩
  refine ⟨A, 𝒯, fun y hy => ((hA y).1 (Finset.mem_coe.1 hy)).1, h, hm, fun k => ?_⟩
  obtain ⟨T, hT, p, q, h1, h2, h3⟩ := h.six_triangles hm haA (by rw [dist_self]) (fun T hT haT =>
    (hreg T hT ⟨a, subset_convexHull ℝ _ (Finset.mem_coe.2 haT), rfl⟩).1) k
  rw [dist_le_zero] at h2 h3
  rw [h2, h3] at h1
  exact ⟨T, hT, h1⟩
theorem short_sides_example : ∃ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)), IsDelaunay Y 𝒯 ∧ Y.Nonempty ∧ Sep (Y : Set R2d) ∧
    (∀ x ∈ frontier (convexHull ℝ (Y : Set R2d)), ∃ a ∈ Y, ∃ b ∈ Y, x ∈ segment ℝ a b ∧ dist a b ≤ 1) ∧
    ∀ x ∈ convexHull ℝ (Y : Set R2d), ∃ y ∈ Y, dist x y ≤ 1 := by
  obtain ⟨Y, hY⟩ := exists_triOf_of_ori (ori_lat_pos 0)
  obtain ⟨𝒯, h⟩ := exists_isDelaunay hY.int_nonempty
  have d1 : dist (0 : R2d) (e 0) = 1 := by rw [dist_zero_left, norm_e]
  have d2 : dist (0 : R2d) (e (0 + π / 3)) = 1 := by rw [dist_zero_left, norm_e]
  have d3 : dist (e 0) (e (0 + π / 3)) = 1 := by rw [dist_comm, dist_eq_norm, ← e_add_two_pi_div_three, norm_e]
  have hd : ∀ s ∈ Y, ∀ t ∈ Y, s ≠ t → dist s t = 1 := by
    intro s hs t ht hst
    rcases hY.mem_iff.1 hs with rfl | rfl | rfl
    · rcases hY.mem_iff.1 ht with rfl | rfl | rfl
      · exact absurd rfl hst
      · exact d1
      · exact d2
    · rcases hY.mem_iff.1 ht with rfl | rfl | rfl
      · rw [dist_comm]; exact d1
      · exact absurd rfl hst
      · exact d3
    · rcases hY.mem_iff.1 ht with rfl | rfl | rfl
      · rw [dist_comm]; exact d2
      · rw [dist_comm]; exact d3
      · exact absurd rfl hst
  have hd' : ∀ s ∈ Y, ∀ t ∈ Y, dist s t ≤ 1 := by
    intro s hs t ht
    by_cases hst : s = t
    · rw [hst, dist_self]
      norm_num
    · exact (hd s hs t ht hst).le
  refine ⟨Y, 𝒯, h, ⟨_, hY.ha⟩, fun s hs t ht hst => (hd s (Finset.mem_coe.1 hs) t (Finset.mem_coe.1 ht) hst).ge, ?_, ?_⟩
  · intro x hx
    have hxK := (Y.finite_toSet.isClosed_convexHull ℝ).frontier_subset hx
    by_cases hxY : x ∈ Y
    · exact ⟨x, hxY, x, hxY, left_mem_segment ℝ x x, hd' x hxY x hxY⟩
    · obtain ⟨p, q, r, l, h1, l0, l1, hl⟩ := hY.exists_edge hxK hx.2 hxY
      exact ⟨p, h1.ha, q, h1.hb, ⟨1 - l, l, by linarith, l0.le, by ring, hl.symm⟩, hd' p h1.ha q h1.hb⟩
  · intro x hx
    refine ⟨0, hY.ha, ?_⟩
    have : convexHull ℝ (Y : Set R2d) ⊆ Metric.closedBall 0 1 :=
      convexHull_min (fun t ht => hd' t (Finset.mem_coe.1 ht) 0 hY.ha) (convex_closedBall 0 1)
    exact this hx
end
end E99Hoop
end

section -- E99Hoop.Box.VertMain
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory Set
namespace E99Hoop.Box
noncomputable section
namespace Ve
open Dens
theorem flat_neg {m : Measure R2d} {x c : R2d} (h : FlatAt m x c) : FlatAt m x (-c) := by
  refine ⟨by rw [norm_neg]; exact h.dens, fun t ht => ?_⟩
  refine (h.off t ht).congr fun r => ?_
  simp only [norm_neg, smul_neg, inner_neg_right, abs_neg]
theorem point {ι : Type} {m : Measure R2d} {E : ι → Set R2d} {g : ι → R2d → R2d} {P L : ι} {b s : ℝ} {x : R2d} (hb : 0 < b) (hs : 0 < s) (hsb : s ≤ 2 * b) (hne : P ≠ L)
    (hp : (∀ i, g i x = 0) ∨ ∃ i j, PairAt m E g x i j)
    (hA : ∀ (i j : ι) (c : R2d), i ≠ j → c ≠ 0 → FlatAt m x c → FillsHalf (E i) x (-c) → FillsHalf (E j) x c → b * ‖c‖ ≤ 1)
    (hPL : ∀ c : R2d, c ≠ 0 → FlatAt m x c → FillsHalf (E L) x (-c) → FillsHalf (E P) x c → s * c 1 ≤ 1) :
    (∀ i, ‖g i x‖ ≤ 1 / b) ∧ (g L x 1 - g P x 1) / 2 ≤ 1 / s ∧ (s < 2 * b → (g L x 1 - g P x 1) / 2 = 1 / s → g P x 1 = -(1 / s)) := by
  have hb' : 0 < 1 / b := by positivity
  have hs' : 0 < 1 / s := by positivity
  rcases hp with h0 | ⟨i, j, h⟩
  · refine ⟨fun i => by rw [h0 i, norm_zero]; exact hb'.le, ?_, ?_⟩
    · rw [h0 L, h0 P, sub_self, zero_div]
      exact hs'.le
    · intro _ h1
      rw [h0 L, h0 P, sub_self, zero_div] at h1
      exact absurd h1 hs'.ne
  have h1 := hA i j (g i x) h.ne h.ne_zero h.flat h.fills_left h.fills_right
  have h2 : ‖g i x‖ ≤ 1 / b := by
    rw [le_div_iff₀ hb]
    linarith
  have hall : ∀ l, ‖g l x‖ ≤ 1 / b := fun l => by
    by_cases hi : l = i
    · rw [hi]
      exact h2
    · by_cases hj : l = j
      · rw [hj, h.opp, norm_neg]
        exact h2
      · rw [h.other l hi hj, norm_zero]
        exact hb'.le
  refine ⟨hall, ?_⟩
  have h3 : 1 / b / 2 ≤ 1 / s := by
    rw [div_div, one_div_le_one_div (by positivity) hs]
    linarith
  have h3' : s < 2 * b → 1 / b / 2 < 1 / s := fun h4 => by
    rw [div_div, one_div_lt_one_div (by positivity) hs]
    linarith
  have hco : ∀ l, |g l x 1| ≤ 1 / b := fun l => by
    have h5 := (PiLp.norm_apply_le (g l x) 1).trans (hall l)
    rwa [Real.norm_eq_abs] at h5
  have hone : g L x = 0 ∨ g P x = 0 → (g L x 1 - g P x 1) / 2 ≤ 1 / s ∧ (s < 2 * b → (g L x 1 - g P x 1) / 2 = 1 / s → g P x 1 = -(1 / s)) := by
    intro h4
    have h5 : (g L x 1 - g P x 1) / 2 ≤ 1 / b / 2 := by
      have a1 := abs_le.1 (hco L)
      have a2 := abs_le.1 (hco P)
      rcases h4 with h4 | h4
      · have a3 : g L x 1 = 0 := by rw [h4]; rfl
        linarith [a2.1]
      · have a3 : g P x 1 = 0 := by rw [h4]; rfl
        linarith [a1.2]
    exact ⟨h5.trans h3, fun h6 h7 => absurd h7 (h5.trans_lt (h3' h6)).ne⟩
  by_cases hLi : L = i
  · by_cases hPj : P = j
    ·
      subst hLi hPj
      have h4 := hPL (g L x) h.ne_zero h.flat h.fills_left h.fills_right
      have h5 : g L x 1 ≤ 1 / s := by
        rw [le_div_iff₀ hs]
        linarith
      have h6 : g P x 1 = -g L x 1 := by rw [h.opp]; rfl
      rw [h6]
      exact ⟨by linarith, fun _ h7 => by linarith⟩
    · exact hone (Or.inr (h.other P (fun h4 => hne (h4.trans hLi.symm)) hPj))
  · by_cases hLj : L = j
    · by_cases hPi : P = i
      · subst hLj hPi
        have h4 := hPL (-g P x) (neg_ne_zero.2 h.ne_zero) (flat_neg h.flat) (by rw [neg_neg]; exact h.fills_right) h.fills_left
        have h6 : g L x 1 = -g P x 1 := by rw [h.opp]; rfl
        have h7 : (-g P x) 1 = -g P x 1 := rfl
        have h5 : -g P x 1 ≤ 1 / s := by
          rw [le_div_iff₀ hs, ← h7]
          linarith
        rw [h6]
        exact ⟨by linarith, fun _ h7 => by linarith⟩
      · exact hone (Or.inr (h.other P hPi fun h4 => hne (h4.trans hLj.symm)))
    · exact hone (Or.inl (h.other L hLi hLj))
theorem notfull_le {m : Measure R2d} [IsFiniteMeasure m] {G A : Set R2d} (hA : MeasurableSet A) (hAs : ∀ y, slice A y ⊆ Ioo 0 1) {g : R2d → R2d} (hgi : Integrable g m)
    (hg : HasFlux G m A g) {y₁ y₂ : ℝ} (hWG : band y₁ y₂ ⊆ G) {K : ℝ} (hK : ∀ᵐ z ∂m, z ∈ band y₁ y₂ → ‖g z‖ ≤ K) :
    volume {y | y ∈ Ioo y₁ y₂ ∧ volume (Ioo (0 : ℝ) 1 \ slice A y) ≠ 0} ≤ volume (band y₁ y₂ \ A) + ENNReal.ofReal (K * m.real (band y₁ y₂)) := by
  have hS : MeasurableSet (band y₁ y₂ \ A) := (isOpen_band y₁ y₂).measurableSet.diff hA
  have h1 : volume {y : ℝ | 1 ≤ volume {x : ℝ | pt x y ∈ band y₁ y₂ \ A}} ≤ volume (band y₁ y₂ \ A) := by
    have h2 := mul_meas_ge_le_lintegral (μ := (volume : Measure ℝ)) (measurable_slice hS) 1
    rwa [one_mul, ← volume_eq_slices hS] at h2
  have h3 := mixed_le hA hAs hgi hg hWG hK
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add h1 h3))
  rintro y ⟨hy, h4⟩
  by_cases h5 : volume (slice A y) = 0
  · refine Or.inl ?_
    have h6 : {x : ℝ | pt x y ∈ band y₁ y₂ \ A} = Ioo (0 : ℝ) 1 \ slice A y := by
      ext x
      simp only [band, slice, mem_ofPred_eq, Set.mem_sdiff, mem_Ioo, pt_zero, pt_one]
      have := hy.1
      have := hy.2
      tauto
    change 1 ≤ volume {x : ℝ | pt x y ∈ band y₁ y₂ \ A}
    rw [h6, measure_sdiff_null h5]
    simp
  · exact Or.inr ⟨hy, h5, h4⟩
theorem exists_full {A : Set R2d} {y₁ y₂ δ : ℝ} (hδ : volume {y | y ∈ Ioo y₁ y₂ ∧ volume (Ioo (0 : ℝ) 1 \ slice A y) ≠ 0} ≤ ENNReal.ofReal δ)
    {u v : ℝ} (hu : y₁ ≤ u) (hv : v ≤ y₂) (h0 : 0 ≤ δ) (huv : δ < v - u) {Q : ℝ → Prop} (hQ : ∀ᵐ y : ℝ, Q y) :
    ∃ y, u < y ∧ y < v ∧ volume (Ioo (0 : ℝ) 1 \ slice A y) = 0 ∧ Q y := by
  by_contra hcon
  push Not at hcon
  have h1 : volume (Ioo u v) ≤ ENNReal.ofReal δ := by
    refine le_trans (measure_mono_ae ?_) hδ
    filter_upwards [hQ] with y hy hyI
    exact ⟨⟨hu.trans_lt hyI.1, hyI.2.trans_le hv⟩, fun h2 => hcon y hyI.1 hyI.2 h2 hy⟩
  rw [Real.volume_Ioo, ENNReal.ofReal_le_ofReal_iff h0] at h1
  linarith
theorem slice_full {A : Set R2d} {y : ℝ} (hs : slice A y ⊆ Ioo 0 1) (h : volume (Ioo (0 : ℝ) 1 \ slice A y) = 0) : volume.real (slice A y) = 1 := by
  have h1 : volume (slice A y) = volume (Ioo (0 : ℝ) 1) :=
    le_antisymm (measure_mono hs) (by
      calc volume (Ioo (0 : ℝ) 1) ≤ volume (Ioo (0 : ℝ) 1 \ slice A y ∪ slice A y) := measure_mono fun x hx => by
            by_cases h2 : x ∈ slice A y
            · exact Or.inr h2
            · exact Or.inl ⟨hx, h2⟩
        _ ≤ volume (Ioo (0 : ℝ) 1 \ slice A y) + volume (slice A y) := measure_union_le _ _
        _ = volume (slice A y) := by rw [h, zero_add])
  rw [measureReal_def, h1]
  simp
theorem slice_empty {A B : Set R2d} (hd : Disjoint A B) {y : ℝ} (hs : slice B y ⊆ Ioo 0 1) (h : volume (Ioo (0 : ℝ) 1 \ slice A y) = 0) :
    volume.real (slice B y) = 0 := by
  have h1 : volume (slice B y) = 0 := measure_mono_null
    (show slice B y ⊆ Ioo (0 : ℝ) 1 \ slice A y from fun x hx => ⟨hs hx, fun h2 => Set.disjoint_left.1 hd h2 hx⟩) h
  rw [measureReal_def, h1, ENNReal.toReal_zero]
def above (Hb y : ℝ) : Set R2d := {z | z ∈ rect Hb ∧ y ≤ z 1}
structure Core (κ b s Hb : ℝ) (m : Measure R2d) (EP EL : Set R2d) (gP gL : R2d → R2d) : Prop where
  intP : Integrable (fun z => gP z 1) m
  intL : Integrable (fun z => gL z 1) m
  subP : EP ⊆ rect Hb
  subL : EL ⊆ rect Hb
  disj : Disjoint EL EP
  q_le : ∀ᵐ z ∂m, z ∈ rect Hb → (gL z 1 - gP z 1) / 2 ≤ 1 / s
  q_eq : s < 2 * b → ∀ᵐ z ∂m, z ∈ rect Hb → (gL z 1 - gP z 1) / 2 = 1 / s → gP z 1 = -(1 / s)
  levP : ∃ c : ℝ, ∀ᵐ y : ℝ, y ∈ Ioo 0 Hb → volume.real (slice EP y) = c + ∫ z in above Hb y, gP z 1 ∂m
  levL : ∃ c : ℝ, ∀ᵐ y : ℝ, y ∈ Ioo 0 Hb → volume.real (slice EL y) = c + ∫ z in above Hb y, gL z 1 ∂m
  mixP : volume {y | y ∈ Ioo 0 Hb ∧ volume (slice EP y) ≠ 0 ∧ volume (Ioo (0 : ℝ) 1 \ slice EP y) ≠ 0} ≤ ENNReal.ofReal (1 / b * m.real (rect Hb))
  colP : volume {y | y ∈ Ioo (Hb - κ) Hb ∧ volume (Ioo (0 : ℝ) 1 \ slice EP y) ≠ 0} ≤ ENNReal.ofReal (κ / 8)
  colL : volume {y | y ∈ Ioo 0 κ ∧ volume (Ioo (0 : ℝ) 1 \ slice EL y) ≠ 0} ≤ ENNReal.ofReal (κ / 8)
theorem slice_sub {Hb : ℝ} {A : Set R2d} (hAs : A ⊆ rect Hb) (y : ℝ) : slice A y ⊆ Ioo 0 1 := fun x hx => by
  have h1 := hAs hx
  rw [← pt_zero x y]
  exact ⟨h1.1, h1.2.1⟩
theorem measurableSet_above (Hb y : ℝ) : MeasurableSet (above Hb y) :=
  (isOpen_band 0 Hb).measurableSet.inter (isClosed_le continuous_const (continuous_coord 1)).measurableSet
theorem exists_core {κ b s Hb : ℝ} {ι : Type} [Countable ι] {m : Measure R2d} [IsFiniteMeasure m] {E : ι → Set R2d} {P L : ι} (h : Vert κ b s Hb m E P L)
    (hsb : s ≤ 2 * b) : ∃ gP gL : R2d → R2d, Core κ b s Hb m (E P) (E L) gP gL := by
  have hκ := h.κ_pos
  have hb := h.b_pos
  have hs := h.s_pos
  have hHb : 0 < Hb := by linarith [h.height]
  obtain ⟨C, hC, hiso⟩ := h.iso
  obtain ⟨C₁, _, h1⟩ := pair_of_iso.{0} C hC
  obtain ⟨g, hg, _, hpair⟩ := h1 (isOpen_band 0 Hb) h.part hiso
  have hpt : ∀ᵐ z ∂m, z ∈ rect Hb → (∀ i, ‖g i z‖ ≤ 1 / b) ∧ (g L z 1 - g P z 1) / 2 ≤ 1 / s ∧
      (s < 2 * b → (g L z 1 - g P z 1) / 2 = 1 / s → g P z 1 = -(1 / s)) := by
    filter_upwards [hpair, h.priceAll, h.pricePL] with z a1 a2 a3 hz
    exact point hb hs hsb h.ne (a1 hz) (a2 hz) (a3 hz)
  have hint : ∀ i, Integrable (fun z => g i z 1) m := fun i => (EuclideanSpace.proj 1 : R2d →L[ℝ] ℝ).integrable_comp (hg.int i)
  have hlev : ∀ i, ∃ c : ℝ, ∀ᵐ y : ℝ, y ∈ Ioo 0 Hb → volume.real (slice (E i) y) = c + ∫ z in above Hb y, g i z 1 ∂m := fun i => by
    obtain ⟨c, hc⟩ := level_formula hHb (h.part.sub i) (h.part.meas i) (hg.meas i) (hg.int i) (hg.flux i)
    refine ⟨c, hc.mono fun y hy hyI => ?_⟩
    rw [hy hyI, setIntegral_indicator (isClosed_le continuous_const (continuous_coord 1)).measurableSet]
    rfl
  have hcol : ∀ i y₁ y₂, 0 ≤ y₁ → y₂ ≤ Hb → volume.real (band y₁ y₂ \ E i) ≤ κ / 16 → m.real (band y₁ y₂) ≤ κ * b / 16 →
      volume {y | y ∈ Ioo y₁ y₂ ∧ volume (Ioo (0 : ℝ) 1 \ slice (E i) y) ≠ 0} ≤ ENNReal.ofReal (κ / 8) := by
    intro i y₁ y₂ h2 h3 h4 h5
    have hW : band y₁ y₂ ⊆ rect Hb := band_mono h2 h3
    refine (notfull_le (h.part.meas i) (slice_sub (h.part.sub i)) (hg.int i) (hg.flux i) hW (hpt.mono fun z hz hzW => (hz (hW hzW)).1 i)).trans ?_
    have h6 : volume (band y₁ y₂ \ E i) ≠ ⊤ := ((measure_mono sdiff_subset).trans_lt (isBounded_band y₁ y₂).measure_lt_top).ne
    rw [← ENNReal.ofReal_toReal h6, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h7 : 1 / b * m.real (band y₁ y₂) ≤ 1 / b * (κ * b / 16) := mul_le_mul_of_nonneg_left h5 (by positivity)
    have h8 : 1 / b * (κ * b / 16) = κ / 16 := by field_simp
    rw [measureReal_def] at h4
    linarith
  refine ⟨g P, g L, hint P, hint L, h.part.sub P, h.part.sub L, h.part.disj h.ne.symm, hpt.mono fun z hz hzR => (hz hzR).2.1,
    fun h2 => hpt.mono fun z hz hzR => (hz hzR).2.2 h2, hlev P, hlev L, ?_, ?_, ?_⟩
  · exact mixed_le (h.part.meas P) (slice_sub (h.part.sub P)) (hg.int P) (hg.flux P) (subset_refl (band 0 Hb)) (hpt.mono fun z hz hzW => (hz hzW).1 P)
  · exact hcol P _ _ (by linarith [h.height]) le_rfl h.areaP h.massP
  · exact hcol L _ _ le_rfl (by linarith [h.height]) h.areaL h.massL
namespace Core
variable {κ b s Hb : ℝ} {m : Measure R2d} {EP EL : Set R2d} {gP gL : R2d → R2d}
theorem flux_one (h : Core κ b s Hb m EP EL gP gL) : ∀ᵐ ya : ℝ, ∀ᵐ yb : ℝ, ya ∈ Ioo 0 Hb → yb ∈ Ioo 0 Hb → ya ≤ yb →
    volume (Ioo (0 : ℝ) 1 \ slice EL ya) = 0 → volume (Ioo (0 : ℝ) 1 \ slice EP yb) = 0 →
    ∫ z in above Hb ya \ above Hb yb, (gL z 1 - gP z 1) / 2 ∂m = 1 := by
  obtain ⟨cP, hP⟩ := h.levP
  obtain ⟨cL, hL⟩ := h.levL
  filter_upwards [hP, hL] with y a1 a2
  filter_upwards [hP, hL] with y' a3 a4 hy hy' hyy hf hf'
  have b1 := a1 hy
  have b2 := a2 hy
  have b3 := a3 hy'
  have b4 := a4 hy'
  rw [slice_empty h.disj (slice_sub h.subP y) hf] at b1
  rw [slice_full (slice_sub h.subL y) hf] at b2
  rw [slice_full (slice_sub h.subP y') hf'] at b3
  rw [slice_empty h.disj.symm (slice_sub h.subL y') hf'] at b4
  have hsub : above Hb y' ⊆ above Hb y := fun z hz => ⟨hz.1, hyy.trans hz.2⟩
  have hi : Integrable (fun z => (gL z 1 - gP z 1) / 2) m := (h.intL.sub h.intP).div_const 2
  have hq : ∀ S : Set R2d, ∫ z in S, (gL z 1 - gP z 1) / 2 ∂m = ((∫ z in S, gL z 1 ∂m) - ∫ z in S, gP z 1 ∂m) / 2 := fun S => by
    rw [integral_div, integral_sub h.intL.integrableOn h.intP.integrableOn]
  rw [setIntegral_sdiff (measurableSet_above Hb y') hi.integrableOn hsub, hq, hq]
  linarith
theorem exists_levels (h : Core κ b s Hb m EP EL gP gL) (hκ : 0 < κ) (hH : 4 * κ ≤ Hb) {Q : ℝ → Prop} (hQ : ∀ᵐ y : ℝ, Q y) :
    ∃ ya yb : ℝ, 3 * κ / 4 < ya ∧ ya < κ ∧ Hb - κ < yb ∧ yb < Hb - 3 * κ / 4 ∧ Q yb ∧ volume (Ioo (0 : ℝ) 1 \ slice EP yb) = 0 ∧
      ∫ z in above Hb ya \ above Hb yb, (gL z 1 - gP z 1) / 2 ∂m = 1 := by
  obtain ⟨y, h1, h2, h3, h4⟩ := exists_full h.colL (u := 3 * κ / 4) (v := κ) (by linarith) le_rfl (by linarith) (by linarith) h.flux_one
  obtain ⟨y', h5, h6, h7, h8, h9⟩ := exists_full h.colP (u := Hb - κ) (v := Hb - 3 * κ / 4) le_rfl (by linarith) (by linarith) (by linarith) (h4.and hQ)
  exact ⟨y, y', h1, h2, h5, h6, h9, h7, h8 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) h3 h7⟩
theorem le_mass [IsFiniteMeasure m] (h : Core κ b s Hb m EP EL gP gL) (hs : 0 < s) {ya yb : ℝ} (hf : ∫ z in above Hb ya \ above Hb yb, (gL z 1 - gP z 1) / 2 ∂m = 1) :
    s ≤ m.real (above Hb ya \ above Hb yb) := by
  have hT : MeasurableSet (above Hb ya \ above Hb yb) := (measurableSet_above Hb _).diff (measurableSet_above Hb _)
  have hi : Integrable (fun z => (gL z 1 - gP z 1) / 2) m := (h.intL.sub h.intP).div_const 2
  have h1 : ∫ z in above Hb ya \ above Hb yb, (gL z 1 - gP z 1) / 2 ∂m ≤ ∫ _z in above Hb ya \ above Hb yb, 1 / s ∂m :=
    setIntegral_mono_on_ae hi.integrableOn (integrableOn_const (measure_ne_top _ _)) hT (h.q_le.mono fun z hz hzT => hz hzT.1.1)
  rw [hf, setIntegral_const, smul_eq_mul, mul_one_div, le_div_iff₀ hs, one_mul] at h1
  exact h1
end Core
end Ve
open Ve in
theorem vertFloor : VertFloor := by
  intro κ b s Hb ι _ m _ E P L h hsb
  obtain ⟨gP, gL, hc⟩ := exists_core h hsb
  obtain ⟨y, y', _, _, _, _, _, _, hf⟩ := hc.exists_levels h.κ_pos h.height (Q := fun _ => True) (ae_of_all _ fun _ => trivial)
  exact (hc.le_mass h.s_pos hf).trans (measureReal_mono fun z hz => hz.1.1)
open Ve in
theorem vertStrip : VertStrip := by
  intro κ b s Hb ι _ m _ E P L h hsb hm
  have hκ := h.κ_pos
  have hs := h.s_pos
  have hb := h.b_pos
  have hH := h.height
  obtain ⟨gP, gL, hc⟩ := exists_core h hsb.le
  obtain ⟨cP, hP⟩ := hc.levP
  obtain ⟨ya, yb, hy1, hy2, hy3, hy4, hQ, hfull, hf⟩ := hc.exists_levels hκ hH hP
  set T : Set R2d := above Hb ya \ above Hb yb
  have hT : MeasurableSet T := (measurableSet_above Hb _).diff (measurableSet_above Hb _)
  have hTR : T ⊆ rect Hb := fun z hz => hz.1.1
  have h1 : s ≤ m.real T := hc.le_mass hs hf
  have h2 : m.real T ≤ m.real (rect Hb) := measureReal_mono hTR
  have hTs : m.real T = s := by linarith
  have hRs : m.real (rect Hb) = s := by linarith
  have h3 : m (rect Hb \ T) = 0 := by
    have h4 : m.real (rect Hb \ T) = 0 := by rw [measureReal_sdiff hTR hT, hTs, hRs, sub_self]
    exact (measureReal_eq_zero_iff).1 h4
  have hgP : ∀ᵐ z ∂m, z ∈ rect Hb → gP z 1 = -(1 / s) := by
    have hi : Integrable (fun z => (gL z 1 - gP z 1) / 2) m := (hc.intL.sub hc.intP).div_const 2
    have h4 : ∫ z in T, (1 / s - (gL z 1 - gP z 1) / 2) ∂m = 0 := by
      rw [integral_sub (integrable_const (1 / s)) hi.integrableOn, hf, setIntegral_const, smul_eq_mul, hTs, mul_one_div_cancel hs.ne', sub_self]
    have h5 : ∀ᵐ z ∂m.restrict T, 0 ≤ 1 / s - (gL z 1 - gP z 1) / 2 :=
      (ae_restrict_iff' hT).2 (hc.q_le.mono fun z hz hzT => sub_nonneg.2 (hz (hTR hzT)))
    have h6 := (integral_eq_zero_iff_of_nonneg_ae h5 ((integrable_const _).sub hi.integrableOn)).1 h4
    filter_upwards [(ae_restrict_iff' hT).1 h6, hc.q_eq hsb, measure_eq_zero_iff_ae_notMem.1 h3] with z a1 a2 a3 hz
    have hzT : z ∈ T := by_contra fun h7 => a3 ⟨hz, h7⟩
    have a4 := a1 hzT
    simp only [Pi.zero_apply] at a4
    exact a2 hz (by linarith)
  set n : ℝ → ℝ := fun y => m.real (above Hb y) with hn
  have hN : ∀ y, ∫ z in above Hb y, gP z 1 ∂m = -(n y / s) := fun y => by
    rw [setIntegral_congr_ae (g := fun _ => -(1 / s)) (measurableSet_above Hb y) (hgP.mono fun z hz hzy => hz hzy.1), setIntegral_const, smul_eq_mul]
    ring
  have hanti : ∀ {y y' : ℝ}, y ≤ y' → n y' ≤ n y := fun hyy => measureReal_mono fun z hz => ⟨hz.1, hyy.trans hz.2⟩
  have hn0 : ∀ y, 0 ≤ n y := fun y => measureReal_nonneg
  have hns : ∀ y, n y ≤ s := fun y => (measureReal_mono (show above Hb y ⊆ rect Hb from fun z hz => hz.1)).trans hRs.le
  have hnp : n yb = 0 := by
    have h4 : m (above Hb yb) = 0 := measure_mono_null (show above Hb yb ⊆ rect Hb \ T from fun z hz => ⟨hz.1, fun h5 => h5.2 hz⟩) h3
    rw [hn]
    simp only [measureReal_def, h4, ENNReal.toReal_zero]
  have hnm : n ya = s := by
    refine le_antisymm (hns _) (h1.trans (measureReal_mono sdiff_subset))
  have hcP : cP = 1 := by
    have h4 := hQ ⟨by linarith, by linarith⟩
    rw [slice_full (slice_sub hc.subP yb) hfull, hN, hnp, zero_div, neg_zero, add_zero] at h4
    exact h4.symm
  set S₁ : Set ℝ := {y | ya ≤ y ∧ n y = 0} with hS₁
  set S₂ : Set ℝ := {y | y ≤ yb ∧ n y = s} with hS₂
  have m1 : yb ∈ S₁ := ⟨by linarith, hnp⟩
  have m2 : ya ∈ S₂ := ⟨by linarith, hnm⟩
  have b1 : BddBelow S₁ := ⟨ya, fun y hy => hy.1⟩
  have b2 : BddAbove S₂ := ⟨yb, fun y hy => hy.1⟩
  have l1 : sInf S₁ ≤ yb := csInf_le b1 m1
  have l2 : ya ≤ sInf S₁ := le_csInf ⟨_, m1⟩ fun y hy => hy.1
  have l3 : ya ≤ sSup S₂ := le_csSup b2 m2
  have l4 : sSup S₂ ≤ sInf S₁ := by
    refine csSup_le ⟨_, m2⟩ fun y hy => le_csInf ⟨_, m1⟩ fun y' hy' => ?_
    by_contra h4
    have h5 := hanti (not_le.1 h4).le
    rw [hy.2, hy'.2] at h5
    linarith
  refine ⟨sSup S₂, sInf S₁, by linarith, l4, by linarith, ?_, ?_, ?_⟩
  ·
    have h4 : volume (Ioo (sSup S₂) (sInf S₁)) ≤ ENNReal.ofReal (1 / b * m.real (rect Hb)) := by
      refine (measure_mono_ae ?_).trans hc.mixP
      filter_upwards [hP] with y hy hyI
      have hyI2 : y ∈ Ioo 0 Hb := ⟨by linarith [hyI.1], by linarith [hyI.2]⟩
      have h5 := hy hyI2
      rw [hN, hcP] at h5
      have h6 : 0 < n y := lt_of_le_of_ne (hn0 y) fun h7 => absurd (csInf_le b1 (show y ∈ S₁ from ⟨by linarith [hyI.1], h7.symm⟩)) (not_le.2 hyI.2)
      have h8 : n y < s := lt_of_le_of_ne (hns y) fun h7 => absurd (le_csSup b2 (show y ∈ S₂ from ⟨by linarith [hyI.2], h7⟩)) (not_le.2 hyI.1)
      have h9 : 0 < n y / s := by positivity
      have h10 : n y / s < 1 := (div_lt_one hs).2 h8
      refine ⟨hyI2, fun h11 => ?_, fun h11 => ?_⟩
      · rw [measureReal_def, h11, ENNReal.toReal_zero] at h5
        linarith
      · rw [slice_full (slice_sub hc.subP y) h11] at h5
        linarith
    rw [Real.volume_Ioo, ENNReal.ofReal_le_ofReal_iff (by positivity), hRs] at h4
    refine h4.trans (le_of_eq ?_)
    ring
  ·
    have h4 : band 0 (sSup S₂) ⊆ ⋃ k : ℕ, rect Hb \ above Hb (sSup S₂ - 1 / ((k : ℝ) + 1)) := fun z hz => by
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < sSup S₂ - z 1 by linarith [hz.2.2.2])
      exact mem_iUnion.2 ⟨k, ⟨hz.1, hz.2.1, hz.2.2.1, by linarith [hz.2.2.2]⟩, fun h5 => by linarith [h5.2]⟩
    refine measure_mono_null h4 (measure_iUnion_null fun k => ?_)
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨y', hy', hlt⟩ := exists_lt_of_lt_csSup ⟨_, m2⟩ (show sSup S₂ - 1 / ((k : ℝ) + 1) < sSup S₂ by linarith)
    have h5 : m.real (rect Hb \ above Hb y') = 0 := by
      rw [measureReal_sdiff (show above Hb y' ⊆ rect Hb from fun z hz => hz.1) (measurableSet_above Hb y'), hRs]
      exact sub_eq_zero.2 hy'.2.symm
    exact measure_mono_null (show rect Hb \ above Hb (sSup S₂ - 1 / ((k : ℝ) + 1)) ⊆ rect Hb \ above Hb y' from
      fun z hz => ⟨hz.1, fun h6 => hz.2 ⟨hz.1, hlt.le.trans h6.2⟩⟩) ((measureReal_eq_zero_iff).1 h5)
  ·
    have h4 : band (sInf S₁) Hb ⊆ ⋃ k : ℕ, above Hb (sInf S₁ + 1 / ((k : ℝ) + 1)) := fun z hz => by
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < z 1 - sInf S₁ by linarith [hz.2.2.1])
      exact mem_iUnion.2 ⟨k, ⟨hz.1, hz.2.1, by linarith [hz.2.2.1], hz.2.2.2⟩, by linarith⟩
    refine measure_mono_null h4 (measure_iUnion_null fun k => ?_)
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨y', hy', hlt⟩ := exists_lt_of_csInf_lt ⟨_, m1⟩ (show sInf S₁ < sInf S₁ + 1 / ((k : ℝ) + 1) by linarith)
    exact measure_mono_null (show above Hb (sInf S₁ + 1 / ((k : ℝ) + 1)) ⊆ above Hb y' from fun z hz => ⟨hz.1, hlt.le.trans hz.2⟩)
      ((measureReal_eq_zero_iff).1 hy'.2)
end
end E99Hoop.Box
end

section -- E99Hoop.Exchange.RimApart
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Exchange
noncomputable section
variable {A : Finset R2d} {k : ℕ} {v : ZMod k → R2d} {α φ : ℤ → ℝ} {o : R2d}
namespace RimBlock
theorem abs_cross_e_le (a : ℝ) (w : R2d) : |cross (e a) w| ≤ ‖w‖ := by
  have h := abs_real_inner_le_norm (J (e a)) w
  rwa [inner_J_left, norm_J, norm_e, one_mul] at h
theorem exists_angle {a b : ℝ} (hab : a < b) {w : R2d} (h1 : 0 < cross (e a) w) (h2 : cross (e b) w < 0) :
    ∃ t, a < t ∧ t < b ∧ w = ‖w‖ • e t := by
  have h0 : 0 < ‖w‖ := by
    rw [norm_pos_iff]
    rintro rfl
    simp [cross] at h1
  have hu : ‖‖w‖⁻¹ • w‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
  obtain ⟨t, t1, t2, t3⟩ := exists_e_eq_Ico hu a
  have hw : w = ‖w‖ • e t := by rw [← t3, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
  rw [hw, cross_smul_right, cross_e_e] at h1 h2
  have s1 : 0 < Real.sin (t - a) := pos_of_mul_pos_right h1 h0.le
  have s2 : Real.sin (t - b) < 0 := by
    by_contra hc
    linarith [mul_nonneg h0.le (not_lt.1 hc)]
  have ha : a < t := by
    refine lt_of_le_of_ne t1 ?_
    rintro rfl
    simp at s1
  have hpi : t < a + π := by
    by_contra hc
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := t - a - π) (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at this
    linarith
  refine ⟨t, ha, ?_, hw⟩
  by_contra hc
  have := Real.sin_nonneg_of_nonneg_of_le_pi (x := t - b) (by linarith) (by linarith)
  linarith
theorem sector_disjoint {a b a' b' : ℝ} (hab : a < b) (hab' : a' < b') (h1 : b ≤ a') (h2 : b' ≤ a + 2 * π) {w : R2d} (w1 : 0 < cross (e a) w) (w2 : cross (e b) w < 0) (w3 : 0 < cross (e a') w)
    (w4 : cross (e b') w < 0) : False := by
  obtain ⟨t, t1, t2, t3⟩ := exists_angle hab w1 w2
  obtain ⟨t', t1', t2', t3'⟩ := exists_angle hab' w3 w4
  have h0 : ‖w‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    rintro rfl
    simp [cross] at w1
  have h3 : e t = e t' := smul_right_injective _ h0 (t3.symm.trans t3')
  have h4 : t = t' := by
    apply eq_of_e_eq h3
    rw [abs_lt]
    constructor <;> linarith
  linarith
theorem near_sector {a b : ℝ} {p m : R2d} (h1 : 1 / 2 ≤ cross (e a) (p - o)) (h2 : cross (e b) (p - o) ≤ -(1 / 2)) (hm : dist m p < 1 / 2) :
    0 < cross (e a) (m - o) ∧ cross (e b) (m - o) < 0 := by
  have h3 : m - o = (m - p) + (p - o) := by abel
  rw [dist_eq_norm] at hm
  have h4 := abs_le.1 (abs_cross_e_le a (m - p))
  have h5 := abs_le.1 (abs_cross_e_le b (m - p))
  rw [h3, cross_add_right, cross_add_right]
  constructor <;> linarith
end RimBlock
open RimBlock
theorem block_apart : ∀ (N : ℕ) (B η : ℝ), 4 ≤ N → 0 ≤ B → 0 < η → η ≤ 1 / 8 → ∃ β₁ > 0, ∃ D₀ : ℝ, 400 ≤ D₀ ∧ ∀ β, 0 < β → β ≤ β₁ →
    ∀ (A : Finset R2d) (k : ℕ) (v : ZMod k → R2d) (α : ℤ → ℝ) (o : R2d) (φ : ℤ → ℝ), Hoop A k v → IsAngles k v α → RoundAt A o → IsPolar A v α o φ →
      D₀ ≤ Metric.diam (A : Set R2d) →
      (∀ i j, i < k / N → j < k / N → i ≠ j → Flat α N β i → Flat α N β j → ∀ p q, 1 ≤ bf v α N η i p 0 → bf v α N η i p 0 ≤ N - 1 →
        -B ≤ bf v α N η i p 1 → bf v α N η i p 1 ≤ 0 → 1 ≤ bf v α N η j q 0 → bf v α N η j q 0 ≤ N - 1 →
        -B ≤ bf v α N η j q 1 → bf v α N η j q 1 ≤ 0 → 1 ≤ dist p q) := by
  intro N B η hN4 hB hη0 hη
  obtain ⟨κ, hκ0, hκ⟩ := exists_small N hB hη0
  obtain ⟨D₀, hD1, hD2⟩ := exists_diam hκ0
  refine ⟨κ, hκ0, D₀, hD1, fun β hβ0 hβ A k v α o φ h hα ho hφ hD => ?_⟩
  have hD' := hD1.trans hD
  have hN : 0 < N := by omega
  have key : ∀ j, Flat α N β j → ∀ p m, 1 ≤ bf v α N η j p 0 → bf v α N η j p 0 ≤ N - 1 → -B ≤ bf v α N η j p 1 → bf v α N η j p 1 ≤ 0 →
      dist m p < 1 / 2 → 0 < cross (e (φ ((j * N : ℕ) : ℤ))) (m - o) ∧ cross (e (φ (((j + 1) * N : ℕ) : ℤ))) (m - o) < 0 := by
    intro j hf p m h1 h2 h3 h4 hm
    obtain ⟨s1, s2⟩ := block_sector hα hφ hB hη0 hη hκ0 hκ hβ0 hβ (hD2 _ hD) hf (by norm_num) le_rfl h1 h2 (by linarith) h4
    exact near_sector (by linarith) (by linarith) hm
  have main : ∀ i j, j < k / N → i < j → Flat α N β i → Flat α N β j → ∀ p q, 1 ≤ bf v α N η i p 0 → bf v α N η i p 0 ≤ N - 1 →
      -B ≤ bf v α N η i p 1 → bf v α N η i p 1 ≤ 0 → 1 ≤ bf v α N η j q 0 → bf v α N η j q 0 ≤ N - 1 →
      -B ≤ bf v α N η j q 1 → bf v α N η j q 1 ≤ 0 → 1 ≤ dist p q := by
    intro i j hj hij fi fj p q p1 p2 p3 p4 q1 q2 q3 q4
    by_contra hlt
    rw [not_le] at hlt
    have m1 : dist (midpoint ℝ p q) p < 1 / 2 := by
      rw [dist_midpoint_left, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have m2 : dist (midpoint ℝ p q) q < 1 / 2 := by
      rw [dist_midpoint_right, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    obtain ⟨w1, w2⟩ := key i fi p _ p1 p2 p3 p4 m1
    obtain ⟨w3, w4⟩ := key j fj q _ q1 q2 q3 q4 m2
    have inc : ∀ l : ℕ, φ ((l * N : ℕ) : ℤ) < φ (((l + 1) * N : ℕ) : ℤ) := fun l => hφ.strictMono hD' (by rw [succ_block]; omega)
    have mono := (hφ.strictMono hD').monotone
    refine sector_disjoint (inc i) (inc j) (mono ?_) ?_ w1 w2 w3 w4
    · exact_mod_cast Nat.mul_le_mul_right N hij
    · rw [← hφ.period]
      refine mono ?_
      have h1 : (j + 1) * N ≤ k := (Nat.mul_le_mul_right N hj).trans (Nat.div_mul_le_self k N)
      have h2 : (j + 1) * N ≤ i * N + k := by omega
      exact_mod_cast h2
  intro i j hi hj hij fi fj p q p1 p2 p3 p4 q1 q2 q3 q4
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact main i j hj hlt fi fj p q p1 p2 p3 p4 q1 q2 q3 q4
  · rw [dist_comm]
    exact main j i hi hlt fj fi q p q1 q2 q3 q4 p1 p2 p3 p4
end
end Exchange
end E99Hoop
end

section -- E99Hoop.Wall.Packing
open scoped EuclideanGeometry ENNReal
open Real MeasureTheory
namespace E99Hoop.WallPack
noncomputable section
theorem continuous_ramp (T K : ℝ) : Continuous (ramp T K) := by
  unfold ramp
  fun_prop
theorem ramp_step {T K x y : ℝ} (hK : 0 < K) (h : y ≤ x + 1) : ramp T K x - 1 / K ≤ ramp T K y := by
  have h0 : 0 < 1 / K := by positivity
  have h1 : (T + K - x) / K - 1 / K ≤ (T + K - y) / K := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hK.le
  rw [sub_le_iff_le_add]
  refine max_le (add_nonneg (ramp_nonneg _ _ _) h0.le) ?_
  rcases le_total 1 ((T + K - y) / K) with h2 | h2
  · refine (min_le_left _ _).trans ?_
    rw [ramp, min_eq_left h2, max_eq_right zero_le_one]
    linarith
  · refine (min_le_right _ _).trans ?_
    have h3 : (T + K - y) / K ≤ ramp T K y := by
      rw [ramp, min_eq_right h2]
      exact le_max_right _ _
    linarith
theorem ramp_mid {T K x : ℝ} (hK : 0 < K) (h1 : T ≤ x) (h2 : x ≤ T + K) : ramp T K x = (T + K - x) / K := by
  rw [ramp, min_eq_right ((div_le_one hK).2 (by linarith)), max_eq_right (div_nonneg (by linarith) hK.le)]
def rampAt (T K : ℝ) (z : R2d) : ℝ := ramp T K (-z 1)
theorem continuous_rampAt (T K : ℝ) : Continuous (rampAt T K) := (continuous_ramp T K).comp (by fun_prop)
theorem integrableOn_rampAt (T K : ℝ) {S : Set R2d} (hS : volume S ≠ ⊤) : IntegrableOn (rampAt T K) S := by
  refine Measure.integrableOn_of_bounded (M := 1) hS (continuous_rampAt T K).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, rampAt, abs_of_nonneg (ramp_nonneg _ _ _)]
    exact ramp_le_one _ _ _
section
variable {F : Finset R2d} (hF : Sep (F : Set R2d)) (hy : ∀ q ∈ F, q 1 ≤ 0) {T K : ℝ} {p : R2d} (hp : p ∈ F)
include hF hy hp
theorem plot_const {c : ℝ} (hc : 0 ≤ c) (h : ∀ z ∈ plot F p, c ≤ rampAt T K z) : √3 / 2 * c ≤ ∫ z in plot F p, rampAt T K z := by
  have hfin := volume_plot_ne_top F p
  calc √3 / 2 * c ≤ volume.real (plot F p) * c := mul_le_mul_of_nonneg_right (real_plot_ge hF hy hp) hc
    _ = ∫ _z in plot F p, c := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ z in plot F p, rampAt T K z :=
        setIntegral_mono_on (integrableOn_const hfin) (integrableOn_rampAt T K hfin) (measurableSet_plot F p) h
theorem plot_any (hK : 0 < K) : √3 / 2 * rampAt T K p ≤ (∫ z in plot F p, rampAt T K z) + 1 / K := by
  have h0 : 0 < 1 / K := by positivity
  have h1 := plot_const (T := T) (K := K) (c := max 0 (rampAt T K p - 1 / K)) hF hy hp (le_max_left _ _) fun z hz => by
    refine max_le (ramp_nonneg _ _ _) (ramp_step hK ?_)
    have := abs_lt.1 ((abs_coord1_le z p).trans_lt hz.1)
    linarith [this.1]
  have h2 := mul_le_mul_of_nonneg_left (le_max_right 0 (rampAt T K p - 1 / K)) (show 0 ≤ √3 / 2 by positivity)
  have h3 : √3 / 2 * (1 / K) ≤ 1 / K := by
    have := sqrt3_bounds.2
    nlinarith
  linarith
theorem plot_top (hK : 0 < K) (h : -p 1 ≤ T - 1) : √3 / 2 * rampAt T K p ≤ ∫ z in plot F p, rampAt T K z := by
  have e : rampAt T K p = 1 := ramp_eq_one hK (by linarith)
  rw [e]
  refine plot_const hF hy hp zero_le_one fun z hz => ?_
  have := abs_lt.1 ((abs_coord1_le z p).trans_lt hz.1)
  exact (ramp_eq_one hK (by linarith [this.1])).ge
theorem plot_symm (hK : 0 < K) (hT : 0 ≤ T) (h1 : T + 2 ≤ -p 1) (h2 : -p 1 ≤ T + K - 2) (hsym : ∀ q ∈ F, dist p q < 2 → p + p - q ∈ F) :
    √3 / 2 * rampAt T K p ≤ ∫ z in plot F p, rampAt T K z := by
  have hfin := volume_plot_ne_top F p
  have hint := integrableOn_rampAt T K hfin
  set σ : R2d → R2d := fun z => p + p - z with hσ
  have dσ : ∀ z w : R2d, dist (σ z) (σ w) = dist z w := fun z w => by
    simp only [hσ]
    rw [dist_sub_left]
  have σp : σ p = p := add_sub_cancel_right p p
  have σσ : ∀ z, σ (σ z) = z := fun z => sub_sub_cancel _ _
  have maps : ∀ z ∈ plot F p, σ z ∈ plot F p := by
    intro z hz
    have hd : dist (σ z) p = dist z p := by
      conv_lhs => rw [← σp]
      exact dσ z p
    refine ⟨by rw [hd]; exact hz.1, ?_, fun q hq hne => ?_⟩
    · have h3 := abs_lt.1 ((abs_coord1_le (σ z) p).trans_lt (by rw [hd]; exact hz.1))
      linarith [h3.2, Real.sqrt_nonneg 3]
    · rw [hd]
      rcases lt_or_ge (dist p q) 2 with h | h
      · have h4 := hz.2.2 _ (hsym q hq h) fun h5 => hne (by
          have h6 : σ (σ q) = σ p := congrArg σ h5
          rwa [σσ, σp] at h6)
        have h7 : dist (σ z) q = dist z (σ q) := by
          rw [← dσ (σ z) q, σσ]
        rw [h7]
        exact h4
      · have h4 := dist_triangle p (σ z) q
        rw [dist_comm p (σ z), hd] at h4
        linarith [hz.1]
  have pre : σ ⁻¹' plot F p = plot F p := by
    ext z
    exact ⟨fun h => by have := maps _ h; rwa [σσ] at this, fun h => maps z h⟩
  have mp : MeasurePreserving σ volume volume := Measure.measurePreserving_sub_left volume (p + p)
  have emb : MeasurableEmbedding σ := (Homeomorph.subLeft (p + p)).measurableEmbedding
  have e1 : ∫ z in plot F p, rampAt T K (σ z) = ∫ z in plot F p, rampAt T K z := by
    have h := mp.setIntegral_preimage_emb emb (rampAt T K) (plot F p)
    rwa [pre] at h
  have hint2 : IntegrableOn (fun z => rampAt T K (σ z)) (plot F p) := by
    have h := (mp.integrableOn_comp_preimage emb (f := rampAt T K) (s := plot F p)).2 hint
    rwa [pre] at h
  have e2 : (∫ z in plot F p, rampAt T K z) + ∫ z in plot F p, rampAt T K (σ z) = ∫ _z in plot F p, 2 * rampAt T K p := by
    rw [← integral_add hint hint2]
    refine setIntegral_congr_fun (measurableSet_plot F p) fun z hz => ?_
    have h3 := abs_lt.1 ((abs_coord1_le z p).trans_lt hz.1)
    have h4 : (σ z) 1 = p 1 + p 1 - z 1 := by simp [hσ]
    simp only [rampAt]
    rw [h4, ramp_mid hK (by linarith [h3.2]) (by linarith [h3.1]), ramp_mid hK (by linarith [h3.1]) (by linarith [h3.2]),
      ramp_mid hK (by linarith) (by linarith)]
    field_simp
    ring
  rw [e1, setIntegral_const, smul_eq_mul] at e2
  have h5 := mul_le_mul_of_nonneg_right (real_plot_ge hF hy hp) (ramp_nonneg T K (-p 1))
  have e3 : rampAt T K p = ramp T K (-p 1) := rfl
  rw [e3] at e2 ⊢
  linarith
end
theorem integral_ramp {T K : ℝ} (hK : 0 < K) (hT : 0 ≤ T) :
    ∫ y in Set.Icc (-(T + K + 1)) (√3 / 4), ramp T K (-y) = √3 / 4 + T + K / 2 := by
  have h3 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hc : Continuous fun y => ramp T K (-y) := (continuous_ramp T K).comp continuous_neg
  have hi : ∀ a b, IntervalIntegrable (fun y => ramp T K (-y)) volume a b := fun a b => hc.intervalIntegrable a b
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (hi _ (-(T + K))) (hi _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-(T + K)) (-T)) (hi _ _)]
  have i1 : ∫ y in (-(T + K + 1))..(-(T + K)), ramp T K (-y) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro y hy
      rw [Set.uIcc_of_le (by linarith)] at hy
      exact ramp_eq_zero hK (by linarith [hy.2])
  have i2 : ∫ y in (-(T + K))..(-T), ramp T K (-y) = K / 2 := by
    rw [intervalIntegral.integral_congr (g := fun y => (T + K + y) / K)]
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => (T + K + y) ^ 2 / (2 * K))]
      · field_simp
        ring
      · intro y _
        have h5 : HasDerivAt (fun y : ℝ => T + K + y) 1 y := (hasDerivAt_id y).const_add (T + K)
        refine ((h5.pow 2).div_const (2 * K)).congr_deriv ?_
        field_simp
        norm_num
        ring
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · intro y hy
      rw [Set.uIcc_of_le (by linarith)] at hy
      simp only
      rw [ramp_mid hK (by linarith [hy.2]) (by linarith [hy.1]), sub_neg_eq_add]
  have i3 : ∫ y in (-T)..(√3 / 4), ramp T K (-y) = √3 / 4 + T := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
    · simp
    · intro y hy
      rw [Set.uIcc_of_le (by linarith)] at hy
      exact ramp_eq_one hK (by linarith [hy.1])
  rw [i1, i2, i3]
  ring
theorem integral_box {T K N : ℝ} (hK : 0 < K) (hT : 0 ≤ T) (hN : 0 ≤ N) :
    ∫ z in box (-1) (N + 1) (-(T + K + 1)) (√3 / 4), rampAt T K z = (N + 2) * (√3 / 4 + T + K / 2) := by
  have emb : MeasurableEmbedding (fun p : ℝ × ℝ => (!₂[p.1, p.2] : R2d)) := by
    refine mp_coords.measurable.measurableEmbedding fun p q h => ?_
    have h0 := congrFun (congrArg (fun v : R2d => (v : Fin 2 → ℝ)) h) 0
    have h1 := congrFun (congrArg (fun v : R2d => (v : Fin 2 → ℝ)) h) 1
    exact Prod.ext (by simpa using h0) (by simpa using h1)
  rw [← mp_coords.setIntegral_preimage_emb emb, coords_preimage_box]
  have h := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) (fun _ : ℝ => (1 : ℝ)) (fun y : ℝ => ramp T K (-y))
    (Set.Icc (-1) (N + 1)) (Set.Icc (-(T + K + 1)) (√3 / 4))
  rw [integral_ramp hK hT, setIntegral_const, Real.volume_real_Icc_of_le (by linarith)] at h
  simp only [one_mul, smul_eq_mul, mul_one] at h
  rw [Measure.volume_eq_prod]
  refine Eq.trans ?_ (h.trans (by ring))
  rfl
theorem lattice_reflect {τ : ℝ} {o p q : R2d} (hp : p ∈ unitLattice τ o) (hq : q ∈ unitLattice τ o) : p + p - q ∈ unitLattice τ o := by
  rw [mem_unitLattice] at *
  obtain ⟨a, b, rfl⟩ := hp
  obtain ⟨c, d, rfl⟩ := hq
  refine ⟨2 * a - c, 2 * b - d, ?_⟩
  push_cast
  module
open Classical in
def ci (P : R2d → Prop) (p : R2d) : ℝ := if P p then 1 else 0
theorem ci_nonneg (P : R2d → Prop) (p : R2d) : 0 ≤ ci P p := by
  unfold ci
  split_ifs <;> norm_num
theorem ci_eq_one {P : R2d → Prop} {p : R2d} (h : P p) : ci P p = 1 := if_pos h
open Classical in
theorem sum_ci (P : R2d → Prop) (S : Finset R2d) : ∑ p ∈ S, ci P p = ((S.filter P).card : ℝ) := by
  unfold ci
  rw [Finset.sum_boole]
theorem sum_ci_le {F S : Finset R2d} (hF : Sep (F : Set R2d)) (hy : ∀ q ∈ F, q 1 ≤ 0) (hS : S ⊆ F) {P : R2d → Prop} {x₀ a y₀ b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hin : ∀ p ∈ S, P p → (x₀ ≤ p 0 ∧ p 0 ≤ x₀ + a) ∧ y₀ ≤ p 1 ∧ p 1 ≤ y₀ + b) : ∑ p ∈ S, ci P p ≤ 2 * (a + 2) * (b + 2) := by
  classical
  rw [sum_ci]
  refine card_le_box (x₀ := x₀) (y₀ := y₀) hF hy ((Finset.filter_subset _ _).trans hS) ha hb fun p hp => ?_
  exact hin p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2
theorem packing_sum {τ N K T : ℝ} {o : R2d} {X : Set R2d} (hN : 0 < N) (hK : 0 < K) (hT : 0 ≤ T) (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0)
    (hl : ∀ p : R2d, 0 ≤ p 0 → p 0 < N → -(T + K) ≤ p 1 → p 1 < -T → (p ∈ X ↔ p ∈ unitLattice τ o)) :
    √3 / 2 * ∑ᶠ p ∈ strip X 0 N (T + K), ramp T K (-p 1) ≤
      (N + 2) * (√3 / 4 + T + K / 2) + (18 * (N + 2) + 16 * (T + K + 2)) * (1 / K) := by
  classical
  have h0K : 0 < 1 / K := by positivity
  have hfS := strip_finite hs hy 0 N (T + K)
  have hfF := strip_finite hs hy (-3) (N + 6) (T + K + 3)
  rw [finsum_mem_eq_finite_toFinset_sum _ hfS]
  set S := hfS.toFinset with hS
  set F := hfF.toFinset with hFdef
  have mS : ∀ p, p ∈ S ↔ p ∈ X ∧ 0 ≤ p 0 ∧ p 0 < 0 + N ∧ -(T + K) ≤ p 1 := fun p => by rw [hS, Set.Finite.mem_toFinset]; rfl
  have mF : ∀ p, p ∈ F ↔ p ∈ X ∧ -3 ≤ p 0 ∧ p 0 < -3 + (N + 6) ∧ -(T + K + 3) ≤ p 1 := fun p => by rw [hFdef, Set.Finite.mem_toFinset]; rfl
  have hSF : S ⊆ F := fun p hp => by
    obtain ⟨h1, h2, h3, h4⟩ := (mS p).1 hp
    exact (mF p).2 ⟨h1, by linarith, by linarith, by linarith⟩
  have hFs : Sep (F : Set R2d) := hs.mono fun p hp => ((mF p).1 hp).1
  have hFy : ∀ q ∈ F, q 1 ≤ 0 := fun q hq => hy q ((mF q).1 hq).1
  set P1 : R2d → Prop := fun p => T - 1 ≤ -p 1 ∧ -p 1 ≤ T + 2 with hP1
  set P2 : R2d → Prop := fun p => T + K - 2 ≤ -p 1 with hP2
  set P3 : R2d → Prop := fun p => p 0 ≤ 2 with hP3
  set P4 : R2d → Prop := fun p => N - 2 ≤ p 0 with hP4
  have term : ∀ p ∈ S, √3 / 2 * ramp T K (-p 1) ≤ (∫ z in plot F p, rampAt T K z) +
      (ci P1 p + ci P2 p + ci P3 p + ci P4 p) * (1 / K) := by
    intro p hp
    obtain ⟨hpX, hp1, hp2, hp3⟩ := (mS p).1 hp
    have i1 := ci_nonneg P1 p
    have i2 := ci_nonneg P2 p
    have i3 := ci_nonneg P3 p
    have i4 := ci_nonneg P4 p
    have any := plot_any (T := T) (K := K) hFs hFy (hSF hp) hK
    change √3 / 2 * rampAt T K p ≤ _
    by_cases hbad : P1 p ∨ P2 p ∨ P3 p ∨ P4 p
    · have h1 : (1 : ℝ) ≤ ci P1 p + ci P2 p + ci P3 p + ci P4 p := by
        rcases hbad with h | h | h | h
        · rw [ci_eq_one h]
          linarith
        · rw [ci_eq_one h]
          linarith
        · rw [ci_eq_one h]
          linarith
        · rw [ci_eq_one h]
          linarith
      have h2 := mul_le_mul_of_nonneg_right h1 h0K.le
      linarith
    · simp only [hP1, hP2, hP3, hP4, not_or, not_and_or, not_le] at hbad
      obtain ⟨b1, b2, b3, b4⟩ := hbad
      refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (by linarith) h0K.le))
      rcases b1 with b1 | b1
      · exact plot_top hFs hFy (hSF hp) hK b1.le
      · refine plot_symm hFs hFy (hSF hp) hK hT b1.le b2.le fun q hq hd => ?_
        have d0 := abs_lt.1 ((abs_coord0_le p q).trans_lt hd)
        have d1 := abs_lt.1 ((abs_coord1_le p q).trans_lt hd)
        have hqX := ((mF q).1 hq).1
        have hpL := (hl p (by linarith) (by linarith) (by linarith) (by linarith)).1 hpX
        have hqL := (hl q (by linarith [d0.2]) (by linarith [d0.1]) (by linarith [d1.2]) (by linarith [d1.1])).1 hqX
        have e0 : (p + p - q) 0 = p 0 + p 0 - q 0 := by simp
        have e1 : (p + p - q) 1 = p 1 + p 1 - q 1 := by simp
        have g1 : 0 ≤ (p + p - q) 0 := by rw [e0]; linarith [d0.1]
        have g2 : (p + p - q) 0 < N := by rw [e0]; linarith [d0.2]
        have g3 : -(T + K) ≤ (p + p - q) 1 := by rw [e1]; linarith [d1.1]
        have g4 : (p + p - q) 1 < -T := by rw [e1]; linarith [d1.2]
        exact (mF _).2 ⟨(hl _ g1 g2 g3 g4).2 (lattice_reflect hpL hqL), by linarith, by linarith, by linarith⟩
  have n1 : ∑ p ∈ S, ci P1 p ≤ 2 * (N + 2) * (3 + 2) := by
    refine sum_ci_le (x₀ := 0) (y₀ := -(T + 2)) hFs hFy hSF hN.le (by norm_num) fun p hp h => ?_
    obtain ⟨-, g1, g2, g3⟩ := (mS p).1 hp
    obtain ⟨h1, h2⟩ : T - 1 ≤ -p 1 ∧ -p 1 ≤ T + 2 := h
    exact ⟨⟨g1, g2.le⟩, by linarith, by linarith⟩
  have n2 : ∑ p ∈ S, ci P2 p ≤ 2 * (N + 2) * (2 + 2) := by
    refine sum_ci_le (x₀ := 0) (y₀ := -(T + K)) hFs hFy hSF hN.le (by norm_num) fun p hp h => ?_
    obtain ⟨-, g1, g2, g3⟩ := (mS p).1 hp
    have h1 : T + K - 2 ≤ -p 1 := h
    exact ⟨⟨g1, g2.le⟩, by linarith, by linarith⟩
  have n3 : ∑ p ∈ S, ci P3 p ≤ 2 * (2 + 2) * (T + K + 2) := by
    refine sum_ci_le (x₀ := 0) (y₀ := -(T + K)) hFs hFy hSF (by norm_num) (by linarith) fun p hp h => ?_
    obtain ⟨g0, g1, g2, g3⟩ := (mS p).1 hp
    have h1 : p 0 ≤ 2 := h
    exact ⟨⟨g1, by linarith⟩, by linarith, by linarith [hy p g0]⟩
  have n4 : ∑ p ∈ S, ci P4 p ≤ 2 * (2 + 2) * (T + K + 2) := by
    refine sum_ci_le (x₀ := N - 2) (y₀ := -(T + K)) hFs hFy hSF (by norm_num) (by linarith) fun p hp h => ?_
    obtain ⟨g0, g1, g2, g3⟩ := (mS p).1 hp
    exact ⟨⟨h, by linarith⟩, by linarith, by linarith [hy p g0]⟩
  have big : ∑ p ∈ S, ∫ z in plot F p, rampAt T K z ≤ (N + 2) * (√3 / 4 + T + K / 2) := by
    rw [← integral_biUnion_finset S (fun p _ => measurableSet_plot F p) (fun p hp q hq hne => plot_disjoint (hSF hp) (hSF hq) hne)
      (fun p _ => integrableOn_rampAt T K (volume_plot_ne_top F p)), ← integral_box hK hT hN.le]
    have hbox : volume (box (-1) (N + 1) (-(T + K + 1)) (√3 / 4)) ≠ ⊤ := by
      rw [volume_box]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    refine setIntegral_mono_set (integrableOn_rampAt T K hbox) (Filter.Eventually.of_forall fun z => ramp_nonneg _ _ _) ?_
    refine Filter.Eventually.of_forall fun z hz => Set.iUnion₂_subset (fun p hp z hz => ?_) hz
    obtain ⟨-, g1, g2, g3⟩ := (mS p).1 hp
    have d0 := abs_lt.1 ((abs_coord0_le z p).trans_lt hz.1)
    have d1 := abs_lt.1 ((abs_coord1_le z p).trans_lt hz.1)
    exact ⟨⟨by linarith [d0.1], by linarith [d0.2]⟩, by linarith [d1.1], hz.2.1⟩
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum term).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine add_le_add big (mul_le_mul_of_nonneg_right ?_ h0K.le)
  linarith
end
end E99Hoop.WallPack
namespace E99Hoop
theorem wallPacking : WallPacking := by
  intro τ δ hδ
  refine ⟨max 1 (18 / δ), 70, fun N K T o X hN hK hK0 hT hs hy hl => ?_⟩
  have hK1 : 1 ≤ K := (le_max_left _ _).trans hK0
  have hK2 : 18 / δ ≤ K := (le_max_right _ _).trans hK0
  have h1 := WallPack.packing_sum hN hK hT hs hy hl
  have h3 := WallPack.sqrt3_bounds.2
  have h4 : 18 * N * (1 / K) ≤ δ * N := by
    rw [div_le_iff₀ hδ] at hK2
    rw [mul_one_div, div_le_iff₀ hK]
    nlinarith
  have h5 : (36 + 16 * (T + K + 2)) * (1 / K) ≤ 36 + 16 * (T + K + 2) :=
    mul_le_of_le_one_right (by linarith) (by rw [div_le_one hK]; exact hK1)
  have h6 : (18 * (N + 2) + 16 * (T + K + 2)) * (1 / K) = 18 * N * (1 / K) + (36 + 16 * (T + K + 2)) * (1 / K) := by ring
  unfold stretchCost
  linarith
theorem w_nonneg (τ : ℝ) : 0 ≤ w τ := wallPacking.w_nonneg τ
theorem bddBelow_wallCosts (τ : ℝ) : BddBelow (wallCosts τ) := wallPacking.bddBelow τ
theorem w_le_eRim (τ : ℝ) : w τ ≤ eRim τ := wallPacking.w_le_eRim τ
end E99Hoop
end

section -- E99Hoop.Wall.Near30Rim
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Near30
noncomputable section
structure RimSet (P : Set R2d) (o : R2d) (D : ℝ) : Prop where
  sep : Sep P
  neg : ∀ p ∈ P, p 1 ≤ 0
  row : HasRow P
  height : o 1 = -D
  lat : ∀ p : R2d, p 1 < -D + 2 → (p ∈ P ↔ p ∈ unitLattice (π / 6) o)
def top (P : Set R2d) (D s N : ℝ) : Set R2d := {p ∈ P | s ≤ p 0 ∧ p 0 < s + N ∧ -D < p 1}
theorem top_finite {P : Set R2d} (hs : Sep P) (hy : ∀ p ∈ P, p 1 ≤ 0) (D s N : ℝ) : (top P D s N).Finite :=
  (strip_finite hs hy s N D).subset fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.le⟩
def dn : R2d := !₂[1 / 2, -(√3 / 2)]
@[simp] theorem dn_zero : dn 0 = 1 / 2 := rfl
@[simp] theorem dn_one : dn 1 = -(√3 / 2) := rfl
def addRow (P : Set R2d) : Set R2d := {p | (∃ m : ℤ, p = !₂[(m : ℝ), 0]) ∨ p - dn ∈ P}
theorem row_far {P : Set R2d} (hs : Sep P) (hy : ∀ p ∈ P, p 1 ≤ 0) (hr : HasRow P) {z : R2d} (hz : z ∈ P) (m : ℤ) :
    1 ≤ dist (!₂[(m : ℝ), 0] : R2d) (z + dn) := by
  by_contra hlt
  rw [not_le] at hlt
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h30 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have h1 : dist (!₂[(m : ℝ), 0] : R2d) (z + dn) ^ 2 < 1 := by
    have := dist_nonneg (x := (!₂[(m : ℝ), 0] : R2d)) (y := z + dn)
    nlinarith
  rw [dist_sq_eq] at h1
  simp only [PiLp.add_apply, dn_zero, dn_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
  have hz1 := hy z hz
  have h4 : 0 ≤ √3 * (-z 1) := mul_nonneg h30 (by linarith)
  have a1 : dist z (!₂[((m - 1 : ℤ) : ℝ), 0] : R2d) ^ 2 < z 0 - (m - 1) := by
    rw [dist_sq_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast
    nlinarith
  have a2 : dist z (!₂[(m : ℝ), 0] : R2d) ^ 2 < m - z 0 := by
    rw [dist_sq_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith
  have b1 := sq_nonneg (dist z (!₂[((m - 1 : ℤ) : ℝ), 0] : R2d))
  have b2 := sq_nonneg (dist z (!₂[(m : ℝ), 0] : R2d))
  have c1 : z = !₂[((m - 1 : ℤ) : ℝ), 0] := hs.eq_of_dist_lt hz (hr _) (by nlinarith [dist_nonneg (x := z) (y := (!₂[((m - 1 : ℤ) : ℝ), 0] : R2d))])
  have c2 : z 0 = m - 1 := by
    rw [c1]
    simp
  rw [c2] at a1
  linarith
theorem RimSet.addRow {P : Set R2d} {o : R2d} {D : ℝ} (h : RimSet P o D) (hD : 3 ≤ D) : RimSet (addRow P) (o + dn) (D + √3 / 2) := by
  have h30 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have e1 : ∀ p : R2d, (p - dn) 1 = p 1 + √3 / 2 := fun p => by simp
  refine ⟨?_, ?_, fun m => Or.inl ⟨m, rfl⟩, ?_, ?_⟩
  · rintro p (⟨m, rfl⟩ | hp) q (⟨k, rfl⟩ | hq) hne
    · exact h.sep _ (h.row m) _ (h.row k) hne
    · have := row_far h.sep h.neg h.row hq m
      rwa [sub_add_cancel] at this
    · have := row_far h.sep h.neg h.row hp k
      rwa [sub_add_cancel, dist_comm] at this
    · have := h.sep _ hp _ hq fun h => hne (sub_left_injective h)
      rwa [dist_sub_right] at this
  · rintro p (⟨m, rfl⟩ | hp)
    · simp
    · have := h.neg _ hp
      rw [e1] at this
      linarith
  · rw [PiLp.add_apply, h.height, dn_one]
    ring
  · intro p hp
    have h1 := h.lat (p - dn) (by rw [e1]; linarith)
    have h2 := add_mem_unitLattice_add (θ := π / 6) (o := o) (p := p - dn) dn
    rw [sub_add_cancel] at h2
    rw [h2, ← h1]
    constructor
    · rintro (⟨m, rfl⟩ | hp')
      · simp at hp
        linarith
      · exact hp'
    · exact Or.inr
theorem card_top_addRow {P : Set R2d} {o : R2d} {D : ℝ} (h : RimSet P o D) (hD : 3 ≤ D) (s : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    ((top P D s N).ncard : ℝ) + (N - 1) ≤ (top (Near30.addRow P) (D + √3 / 2) (s + 1 / 2) N).ncard := by
  have h30 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hf := top_finite h.sep h.neg D s N
  have hf' := top_finite (h.addRow hD).sep (h.addRow hD).neg (D + √3 / 2) (s + 1 / 2) N
  set R : Finset ℤ := Finset.Ico ⌈s + 1 / 2⌉ ⌈s + 1 / 2 + N⌉ with hR
  have hRc : N - 1 ≤ (R.card : ℝ) := by
    have a1 := Int.ceil_lt_add_one (s + 1 / 2)
    have a2 := Int.le_ceil (s + 1 / 2 + N)
    have a3 : ⌈s + 1 / 2⌉ ≤ ⌈s + 1 / 2 + N⌉ := Int.ceil_le_ceil (by linarith)
    have : ((R.card : ℕ) : ℤ) = ⌈s + 1 / 2 + N⌉ - ⌈s + 1 / 2⌉ := by
      rw [hR, Int.card_Ico, Int.toNat_of_nonneg (by linarith)]
    have h2 : (R.card : ℝ) = (⌈s + 1 / 2 + N⌉ : ℝ) - ⌈s + 1 / 2⌉ := by exact_mod_cast this
    rw [h2]
    linarith
  have i1 : Function.Injective fun p : R2d => p + dn := fun p q h => add_right_cancel h
  have i2 : Function.Injective fun m : ℤ => (!₂[(m : ℝ), 0] : R2d) := by
    intro m k hmk
    have := congrArg (fun p : R2d => p 0) hmk
    simpa using this
  have hsub : (fun p : R2d => p + dn) '' top P D s N ∪ (fun m : ℤ => (!₂[(m : ℝ), 0] : R2d)) '' (R : Set ℤ) ⊆
      top (Near30.addRow P) (D + √3 / 2) (s + 1 / 2) N := by
    rintro _ (⟨p, ⟨h1, h2, h3, h4⟩, rfl⟩ | ⟨m, hm, rfl⟩)
    · refine ⟨Or.inr (by rwa [add_sub_cancel_right]), ?_, ?_, ?_⟩
      · rw [PiLp.add_apply, dn_zero]
        linarith
      · rw [PiLp.add_apply, dn_zero]
        linarith
      · rw [PiLp.add_apply, dn_one]
        linarith
    · rw [hR, Finset.mem_coe, Finset.mem_Ico, Int.ceil_le, Int.lt_ceil] at hm
      refine ⟨Or.inl ⟨m, rfl⟩, ?_, ?_, ?_⟩
      · simpa using hm.1
      · simpa using hm.2
      · simp
        linarith
  have hdis : Disjoint ((fun p : R2d => p + dn) '' top P D s N) ((fun m : ℤ => (!₂[(m : ℝ), 0] : R2d)) '' (R : Set ℤ)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨m, -, hm⟩
    have h1 := congrArg (fun p : R2d => p 1) hm
    simp at h1
    have h2 := h.neg p hp.1
    linarith
  have h1 := Set.ncard_le_ncard hsub hf'
  rw [Set.ncard_union_eq hdis (hf.image _) (R.finite_toSet.image _), Set.ncard_image_of_injective _ i1, Set.ncard_image_of_injective _ i2,
    Set.ncard_coe_finset] at h1
  have h2 : ((top P D s N).ncard : ℝ) + R.card ≤ (top (Near30.addRow P) (D + √3 / 2) (s + 1 / 2) N).ncard := by exact_mod_cast h1
  linarith
theorem rows {P : Set R2d} {o : R2d} {D : ℝ} (h : RimSet P o D) (hD : 3 ≤ D) (j : ℕ) :
    ∃ (P' : Set R2d) (o' : R2d), RimSet P' o' (D + j * (√3 / 2)) ∧
      ∀ s N : ℝ, 0 ≤ N → ((top P D s N).ncard : ℝ) + j * (N - 1) ≤ (top P' (D + j * (√3 / 2)) (s + j / 2) N).ncard := by
  have h30 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  induction j with
  | zero => exact ⟨P, o, by simpa using h, fun s N _ => by simp⟩
  | succ j ih =>
    obtain ⟨P', o', h1, h2⟩ := ih
    have hD' : 3 ≤ D + j * (√3 / 2) := by
      have : 0 ≤ (j : ℝ) * (√3 / 2) := by positivity
      linarith
    have e1 : D + j * (√3 / 2) + √3 / 2 = D + ((j + 1 : ℕ) : ℝ) * (√3 / 2) := by
      push_cast
      ring
    refine ⟨Near30.addRow P', o' + dn, e1 ▸ h1.addRow hD', fun s N hN => ?_⟩
    have h3 := card_top_addRow h1 hD' (s + j / 2) hN
    rw [e1, show s + (j : ℝ) / 2 + 1 / 2 = s + ((j + 1 : ℕ) : ℝ) / 2 by push_cast; ring] at h3
    have h4 := h2 s N hN
    push_cast at h3 ⊢
    linarith
theorem exists_rimSet {η : ℝ} (hη : 0 < η) : ∃ (P : Set R2d) (o : R2d) (D : ℝ), RimSet P o D ∧ 3 ≤ D ∧
    ∀ M : ℝ, ∃ s N : ℝ, M ≤ N ∧ N * (D + C0 - cStar - 4 * η) ≤ √3 / 2 * (top P D s N).ncard := by
  have h30 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have h32 : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  obtain ⟨c, ⟨o₀, X, hrow, hcost⟩, hc⟩ := exists_lt_of_csInf_lt (rimCosts_nonempty (π / 6)) (show sInf (rimCosts (π / 6)) < cStar + η by
    change cStar < cStar + η
    linarith)
  obtain ⟨T₀, _, _, _, hT₀, _, _, _, _, hw₀, _⟩ := hcost 1 one_pos 0
  obtain ⟨o, ho, hoz⟩ := exists_cell (π / 6) o₀ !₂[0, -(T₀ + 5)]
  have hod := dist_of_mem_cell hoz
  have ho1 : |-(T₀ + 5) - o 1| ≤ 2 := by
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    have h1 := dist_sq_eq (!₂[0, -(T₀ + 5)] : R2d) o
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    have h2 := pow_le_pow_left₀ dist_nonneg hod 2
    nlinarith [sq_nonneg (0 - o 0)]
  obtain ⟨ho1, ho2⟩ := abs_le.1 ho1
  set D := -o 1 with hD
  have hDT : T₀ + 3 ≤ D := by linarith
  have hD3 : 3 ≤ D := by linarith
  have hlat : ∀ p : R2d, p 1 < -D + 2 → (p ∈ X ↔ p ∈ unitLattice (π / 6) o) := by
    intro p hp
    rw [hw₀.2.2 p (by linarith), unitLattice_eq_of_mem ho]
  refine ⟨X, o, D, ⟨hw₀.1, hw₀.2.1, hrow, by rw [hD, neg_neg], hlat⟩, hD3, fun M => ?_⟩
  set M' := max (max M 1) (max ((1 + D ^ 2) / η) (2 / η)) with hM'
  have m1 : M ≤ M' := (le_max_left _ _).trans (le_max_left _ _)
  have m2 : 1 ≤ M' := (le_max_right _ _).trans (le_max_left _ _)
  have m3 : (1 + D ^ 2) / η ≤ M' := (le_max_left _ _).trans (le_max_right _ _)
  have m4 : 2 / η ≤ M' := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨T, K, s, N, hT, hK, hN, hMK, hMN, hw, hcs⟩ := hcost η hη (max M' D)
  have hK1 : M' ≤ K := (le_max_left _ _).trans hMK
  have hK2 : D ≤ K := (le_max_right _ _).trans hMK
  have hP : 0 < T + K + 1 := by linarith
  have hN1 : M' * (T + K + 1) ≤ N := (mul_le_mul_of_nonneg_right (le_max_left _ _) hP.le).trans hMN
  have hMN' : M' ≤ N := by nlinarith
  refine ⟨s, N, m1.trans hMN', ?_⟩
  have hfin := strip_finite hw.1 hw.2.1 s N (T + K)
  have hftop := top_finite hw.1 hw.2.1 D s N
  set I : ℕ := ⌈2 * (T + K)⌉₊ + 1 with hI
  have hIc : 2 * (T + K) < I := by
    rw [hI]
    push_cast
    linarith [Nat.le_ceil (2 * (T + K))]
  have hsub : hfin.toFinset ⊆ hftop.toFinset ∪ low 0 o s N I := by
    intro p hp
    rw [Set.Finite.mem_toFinset] at hp
    obtain ⟨p1, p2, p3, p4⟩ := hp
    rw [Finset.mem_union, Set.Finite.mem_toFinset]
    by_cases hpD : -D < p 1
    · exact Or.inl ⟨p1, p2, p3, hpD⟩
    · right
      rw [not_lt] at hpD
      have hpL : p ∈ unitLattice (π / 6 + 0) o := by
        rw [add_zero]
        exact (hlat p (by linarith)).1 p1
      have hcr : cross (e 0) (p - o) = p 1 + D := by
        simp only [cross, hD, e_zero_coord, e_one_coord, Real.cos_zero, Real.sin_zero, PiLp.sub_apply]
        ring
      obtain ⟨⟨i, b⟩, hpt⟩ := exists_pt hpL (by rw [hcr]; linarith)
      have h1 := cross_pt 0 o (i, b)
      rw [← hpt, hcr] at h1
      rw [mem_low]
      refine ⟨i, ?_, b, ?_, hpt.symm⟩
      · have : (i : ℝ) < I := by linarith
        exact_mod_cast this
      · rw [mem_col (by simp), ← hpt]
        exact ⟨p2, p3⟩
  have hsum : ∑ᶠ p ∈ strip X s N (T + K), ramp T K (-p 1) ≤ (top X D s N).ncard + (N / √3 + 1) * (2 * (T - D) + K + 1 / 2 + (1 + D ^ 2) / K) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    have a1 : ∑ p ∈ hftop.toFinset, ramp T K (-p 1) ≤ (top X D s N).ncard := by
      calc _ ≤ ∑ p ∈ hftop.toFinset, (1 : ℝ) := Finset.sum_le_sum fun p _ => ramp_le_one _ _ _
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card _ hftop]
    have a2 := low_sum_le (q := o) (c := s) (T := T) (K := K) (D := D) I hN.le (m2.trans hK1) hT (by linarith) (by linarith) (by rw [hD, neg_neg])
    calc _ ≤ ∑ p ∈ hftop.toFinset ∪ low 0 o s N I, ramp T K (-p 1) := Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => ramp_nonneg _ _ _
      _ ≤ ∑ p ∈ hftop.toFinset, ramp T K (-p 1) + ∑ p ∈ low 0 o s N I, ramp T K (-p 1) := by
        rw [← Finset.sum_union_inter]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => ramp_nonneg _ _ _)
      _ ≤ _ := add_le_add a1 a2
  set E := (1 + D ^ 2) / K with hE
  have hE0 : 0 ≤ E := by positivity
  have hE1 : E ≤ η := by
    rw [hE, div_le_iff₀ hK]
    rw [div_le_iff₀ hη] at m3
    nlinarith
  have hE2 : E ≤ D + 1 := by
    rw [hE, div_le_iff₀ hK]
    nlinarith
  have hhN : √3 / 2 * (N / √3) = N / 2 := by
    field_simp
  unfold stretchCost at hcs
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 * (T - D) + K + 1 / 2 + E := ⟨_, rfl⟩
  rw [← hQ] at hsum
  generalize (∑ᶠ p ∈ strip X s N (T + K), ramp T K (-p 1)) = S at hsum hcs
  generalize ((top X D s N).ncard : ℝ) = n at hsum ⊢
  have b1 := mul_le_mul_of_nonneg_left hsum (show 0 ≤ √3 / 2 by positivity)
  have b2 : √3 / 2 * (n + (N / √3 + 1) * Q) = √3 / 2 * n + N / 2 * Q + √3 / 2 * Q := by
    linear_combination Q * hhN
  have b3 : √3 / 2 * Q ≤ 2 * (T + K + 1) := by
    have h1 : Q ≤ 2 * (T + K + 1) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ √3 / 2 by positivity)
    have h3 := mul_le_mul_of_nonneg_right (show √3 / 2 ≤ 1 by linarith) (show 0 ≤ 2 * (T + K + 1) by linarith)
    linarith
  have b4 : 2 * (T + K + 1) ≤ η * N := by
    rw [div_le_iff₀ hη] at m4
    have h1 := mul_le_mul_of_nonneg_right m4 hP.le
    have h2 := mul_le_mul_of_nonneg_left hN1 hη.le
    linarith
  have b5 : N * E ≤ N * η := mul_le_mul_of_nonneg_left hE1 hN.le
  have b6 : c * N ≤ (cStar + η) * N := mul_le_mul_of_nonneg_right hc.le hN.le
  have b7 : 0 ≤ N * η := by positivity
  have b8 : N / 2 * Q = N * T - N * D + N * K / 2 + N / 4 + N * E / 2 := by
    rw [hQ]
    ring
  rw [b2, b8] at b1
  unfold C0
  linarith
theorem heights {η : ℝ} (hη : 0 < η) : ∃ J : ℕ, ∀ y : ℝ, ∃ j ≤ J, ∃ l : ℤ, |y + j * (√3 / 2) - l / 2| ≤ η := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 * η))
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := lt_trans (by positivity) hn
    exact_mod_cast this
  obtain ⟨k, hk0, hkn, hk⟩ := Real.exists_nat_abs_mul_sub_round_le (√3) hn0
  set r := (k : ℝ) * √3 - round ((k : ℝ) * √3) with hr
  have hr0 : r ≠ 0 := by
    have h1 : Irrational ((k : ℝ) * √3) := (Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 3)).natCast_mul hk0.ne'
    exact sub_ne_zero.2 fun h => h1.ne_int _ h
  have hra : 0 < |r| := abs_pos.2 hr0
  have hr1 : |r| ≤ 2 * η := by
    refine hk.trans ?_
    rw [div_lt_iff₀ (by positivity)] at hn
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨⌊1 / |r|⌋₊ * k, fun y => ?_⟩
  have main : ∀ t : ℝ, 0 ≤ t → t < 1 → ∃ i ≤ ⌊1 / |r|⌋₊, |(i : ℝ) * |r| - t| ≤ 2 * η := by
    intro t ht0 ht1
    refine ⟨⌊t / |r|⌋₊, Nat.floor_le_floor (by gcongr), ?_⟩
    have a1 := Nat.floor_le (show 0 ≤ t / |r| by positivity)
    have a2 := Nat.lt_floor_add_one (t / |r|)
    rw [le_div_iff₀ hra] at a1
    rw [div_lt_iff₀ hra] at a2
    rw [abs_le]
    constructor <;> linarith
  rcases lt_or_gt_of_ne hr0 with hneg | hpos
  · obtain ⟨i, hi, h1⟩ := main _ (Int.fract_nonneg (2 * y)) (Int.fract_lt_one _)
    refine ⟨i * k, Nat.mul_le_mul_right _ hi, i * round ((k : ℝ) * √3) + ⌊2 * y⌋, ?_⟩
    have h2 : (i : ℝ) * r = i * (k * √3) - i * round ((k : ℝ) * √3) := by rw [hr]; ring
    have h3 := Int.floor_add_fract (2 * y)
    rw [abs_of_neg hneg] at h1
    rw [show y + ((i * k : ℕ) : ℝ) * (√3 / 2) - ((i * round ((k : ℝ) * √3) + ⌊2 * y⌋ : ℤ) : ℝ) / 2 = -((i : ℝ) * -r - Int.fract (2 * y)) / 2 by
      push_cast
      linarith, abs_div, abs_neg, abs_two]
    linarith
  · obtain ⟨i, hi, h1⟩ := main _ (Int.fract_nonneg (-(2 * y))) (Int.fract_lt_one _)
    refine ⟨i * k, Nat.mul_le_mul_right _ hi, i * round ((k : ℝ) * √3) - ⌊-(2 * y)⌋, ?_⟩
    have h2 : (i : ℝ) * r = i * (k * √3) - i * round ((k : ℝ) * √3) := by rw [hr]; ring
    have h3 := Int.floor_add_fract (-(2 * y))
    rw [abs_of_pos hpos] at h1
    rw [show y + ((i * k : ℕ) : ℝ) * (√3 / 2) - ((i * round ((k : ℝ) * √3) - ⌊-(2 * y)⌋ : ℤ) : ℝ) / 2 = ((i : ℝ) * r - Int.fract (-(2 * y))) / 2 by
      push_cast
      linarith, abs_div, abs_two]
    linarith
end
end E99Hoop.Near30
end

section -- E99Hoop.Wall.CertNumbers
open Real MeasureTheory
namespace E99Hoop.Cert
noncomputable section
def ang (r : ℕ) : ℝ := Real.arctan (√3 * ((r : ℝ) / 49152))
theorem ang_strictMono : StrictMono ang := by
  intro a b h
  apply Real.arctan_strictMono
  have h1 : (a : ℝ) < b := by exact_mod_cast h
  have h3 : 0 < √3 := by positivity
  gcongr
theorem ang_zero : ang 0 = 0 := by simp [ang]
theorem ang_end : ang 16384 = π / 6 := by
  rw [ang, ← Real.arctan_inv_sqrt_three]
  congr 1
  have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3 : √3 ≠ 0 := by positivity
  field_simp
  push_cast
  linarith
theorem arctan_sub_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : Real.arctan b - Real.arctan a ≤ (b - a) / (1 + a ^ 2) := by
  have h := (convex_Ici a).image_sub_le_mul_sub_of_deriv_le (f := Real.arctan) (C := 1 / (1 + a ^ 2)) Real.continuous_arctan.continuousOn
    Real.differentiable_arctan.differentiableOn (by
      intro x hx
      rw [interior_Ici] at hx
      have hx' : a < x := hx
      rw [Real.deriv_arctan]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith) a (Set.self_mem_Ici) b hab hab
  calc _ ≤ 1 / (1 + a ^ 2) * (b - a) := h
    _ = _ := by ring
def gap (S p q m : ℕ) : ℕ := (max p q - min p q) * m * (17320509 * S) / (m ^ 2 + 3 * (min p q) ^ 2) + 1
theorem sqrt3_lt : √3 < 1.7320509 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num
theorem lt_sqrt3 : 1.7320508 < √3 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num
theorem div_le_cast (A : ℕ) {B : ℕ} (hB : 0 < B) : (A : ℝ) / B ≤ ((A / B + 1 : ℕ) : ℝ) := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  rw [div_le_iff₀ hB']
  have h := Nat.lt_div_mul_add (a := A) hB
  have h1 : (A : ℝ) < ((A / B * B + B : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h1 ⊢
  linarith
theorem gap_comm (S p q m : ℕ) : gap S p q m = gap S q p m := by simp only [gap, max_comm, min_comm]
theorem gap_le {S p q m : ℕ} (hS : 0 < S) (hm : 0 < m) (h : p ≤ q) :
    Real.arctan (√3 * ((q : ℝ) / m)) - Real.arctan (√3 * ((p : ℝ) / m)) ≤ (gap S p q m : ℝ) / (10 ^ 7 * S) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hpq : (p : ℝ) ≤ q := by exact_mod_cast h
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 := arctan_sub_le (a := √3 * ((p : ℝ) / m)) (b := √3 * ((q : ℝ) / m)) (by positivity) (by gcongr)
  refine h1.trans ?_
  have h2 := div_le_cast ((q - p) * m * (17320509 * S)) (B := m ^ 2 + 3 * p ^ 2) (by positivity)
  have e1 : gap S p q m = (q - p) * m * (17320509 * S) / (m ^ 2 + 3 * p ^ 2) + 1 := by rw [gap, max_eq_right h, min_eq_left h]
  rw [← e1] at h2
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ h2
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h]
  push_cast
  have e2 : (√3 * ((q : ℝ) / m) - √3 * ((p : ℝ) / m)) / (1 + (√3 * ((p : ℝ) / m)) ^ 2) * (10 ^ 7 * S) =
      ((q : ℝ) - p) * m * (√3 * 10 ^ 7 * S) / ((m : ℝ) ^ 2 + 3 * (p : ℝ) ^ 2) := by
    rw [mul_pow, h3]
    field_simp
  rw [e2]
  have h4 : √3 * 10 ^ 7 ≤ 17320509 := by linarith [sqrt3_lt]
  have h5 : (0 : ℝ) ≤ (q : ℝ) - p := by linarith
  gcongr
theorem abs_gap_le {S p q m : ℕ} (hS : 0 < S) (hm : 0 < m) :
    |Real.arctan (√3 * ((q : ℝ) / m)) - Real.arctan (√3 * ((p : ℝ) / m))| ≤ (gap S p q m : ℝ) / (10 ^ 7 * S) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have key : ∀ {p q : ℕ}, p ≤ q → 0 ≤ Real.arctan (√3 * ((q : ℝ) / m)) - Real.arctan (√3 * ((p : ℝ) / m)) := by
    intro p q h
    have h1 : (p : ℝ) ≤ q := by exact_mod_cast h
    exact sub_nonneg.2 (Real.arctan_strictMono.monotone (by gcongr))
  rcases le_total p q with h | h
  · rw [abs_of_nonneg (key h)]
    exact gap_le hS hm h
  · rw [abs_sub_comm, abs_of_nonneg (key h), gap_comm]
    exact gap_le hS hm h
structure Pc where
  r : ℕ
  v : ℕ
  src : ℕ
  val : ℕ
def fam : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ
  | 0 => (1, 0, 3597800, 879, 262)
  | 1 => (4, 1, 3590400, 2898, 99)
  | 2 => (3, 1, 3671800, 2598, 92)
  | 3 => (5, 2, 3629100, 2486, 93)
  | 4 => (2, 1, 3704500, 1470, 154)
  | 5 => (3, 2, 3683300, 3577, 67)
  | 6 => (4, 3, 3783300, 2670, 51)
  | _ => (1, 1, 3744000, 616, 264)
def FamOK (i : ℕ) : Prop :=
  FamCost (fam i).1 (fam i).2.1 (((fam i).2.2.1 : ℝ) / 10 ^ 7) (((fam i).2.2.2.1 : ℝ) / 100) (((fam i).2.2.2.2 : ℝ) / 10 ^ 5)
def dst (a b r : ℕ) : ℕ := gap 100 (b * 49152) (r * (2 * a + b)) (49152 * (2 * a + b))
def chk (r0 : ℕ) (p : Pc) : Bool :=
  bif Nat.beq p.src 0 then
    Nat.ble p.v 4330128 && Nat.ble ((4330128 - p.v) ^ 2 * (4 * 16384 ^ 2 * (49152 ^ 2 + 3 * p.r ^ 2))) (3 * p.val ^ 2 * 49152 ^ 2 * 10 ^ 14)
  else
    (fun q : ℕ × ℕ × ℕ × ℕ × ℕ => (fun x : ℕ =>
        Nat.ble 1 (2 * q.1 + q.2.1) && (Nat.ble x (q.2.2.2.2 * 10 ^ 4) && Nat.ble (q.2.2.1 * 10 ^ 4 + q.2.2.2.1 * x) (p.v * 10 ^ 4)))
      (max (dst q.1 q.2.1 r0) (dst q.1 q.2.1 p.r))) (fam (p.src - 1))
def certGood : ℕ → List Pc → Bool
  | _, [] => true
  | r0, p :: t => Nat.blt r0 p.r && (chk r0 p && certGood p.r t)
def cellsOf : ℕ → List Pc → List (ℕ × ℕ × ℕ)
  | _, [] => []
  | r0, p :: t => bif Nat.beq p.src 0 then (r0, p.r, p.val) :: cellsOf p.r t else cellsOf p.r t
def endR : ℕ → List Pc → ℕ
  | r0, [] => r0
  | _, p :: t => endR p.r t
def stepA : List Pc → ℝ → ℝ
  | [], _ => 0
  | p :: t, x => if x ≤ ang p.r then (p.v : ℝ) / 10 ^ 7 else stepA t x
theorem stepA_nonneg : ∀ (L : List Pc) (x : ℝ), 0 ≤ stepA L x
  | [], _ => le_rfl
  | p :: t, x => by
    rw [stepA]
    split_ifs
    · positivity
    · exact stepA_nonneg t x
theorem stepA_le {V : ℕ} : ∀ {L : List Pc}, (L.all fun p => Nat.ble p.v V) = true → ∀ x : ℝ, stepA L x ≤ (V : ℝ) / 10 ^ 7
  | [], _, x => by
    rw [stepA]
    positivity
  | p :: t, h, x => by
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [stepA]
    split_ifs
    · have h1 : (p.v : ℝ) ≤ V := by exact_mod_cast Nat.le_of_ble_eq_true h.1
      gcongr
    · exact stepA_le h.2 x
theorem measurable_stepA : ∀ L : List Pc, Measurable (stepA L)
  | [] => measurable_const
  | p :: t => by
    have h : stepA (p :: t) = fun x => if x ≤ ang p.r then (p.v : ℝ) / 10 ^ 7 else stepA t x := by
      funext x
      rw [stepA]
    rw [h]
    exact Measurable.ite measurableSet_Iic measurable_const (measurable_stepA t)
theorem tan_le_of_le_ang {τ : ℝ} (h0 : 0 < τ) (h6 : τ < π / 6) {r : ℕ} (h : τ ≤ ang r) : Real.tan τ ≤ √3 * ((r : ℝ) / 49152) := by
  have h1 : Real.arctan (Real.tan τ) = τ := Real.arctan_tan (by linarith) (by linarith [Real.pi_pos])
  rw [← Real.arctan_strictMono.le_iff_le, h1]
  exact h
theorem le_tan_of_ang_le {τ : ℝ} (h0 : 0 < τ) (h6 : τ < π / 6) {r : ℕ} (h : ang r ≤ τ) : √3 * ((r : ℝ) / 49152) ≤ Real.tan τ := by
  have h1 : Real.arctan (Real.tan τ) = τ := Real.arctan_tan (by linarith) (by linarith [Real.pi_pos])
  rw [← Real.arctan_strictMono.le_iff_le, h1]
  exact h
theorem sqrt3_div_four_le : √3 / 4 ≤ (4330128 : ℝ) / 10 ^ 7 := by linarith [sqrt3_lt]
theorem list_value {τ : ℝ} (h0 : 0 < τ) (h6 : τ < π / 6) {r v val : ℕ} (h : τ ≤ ang r) (hv : v ≤ 4330128)
    (hc : (4330128 - v) ^ 2 * (4 * 16384 ^ 2 * (49152 ^ 2 + 3 * r ^ 2)) ≤ 3 * val ^ 2 * 49152 ^ 2 * 10 ^ 14) :
    √3 / 4 - √3 / 2 * Real.cos τ * ((val : ℝ) / 16384) ≤ (v : ℝ) / 10 ^ 7 := by
  have hcos : 0 < Real.cos τ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht := tan_le_of_le_ang h0 h6 h
  have ht0 : 0 ≤ Real.tan τ := (Real.tan_pos_of_pos_of_lt_pi_div_two h0 (by linarith [Real.pi_pos])).le
  have h1 : 1 ≤ Real.cos τ ^ 2 * (1 + 3 * ((r : ℝ) / 49152) ^ 2) := by
    have h2 : Real.tan τ ^ 2 ≤ 3 * ((r : ℝ) / 49152) ^ 2 := by
      calc Real.tan τ ^ 2 ≤ (√3 * ((r : ℝ) / 49152)) ^ 2 := pow_le_pow_left₀ ht0 ht 2
        _ = _ := by rw [mul_pow, h3]
    have h4 : Real.cos τ ^ 2 * (1 + Real.tan τ ^ 2) = 1 := by
      rw [Real.tan_eq_sin_div_cos]
      field_simp
      linarith [Real.sin_sq_add_cos_sq τ]
    nlinarith [sq_nonneg (Real.cos τ)]
  have hc' : ((4330128 : ℝ) - v) ^ 2 * (4 * 16384 ^ 2 * (49152 ^ 2 + 3 * (r : ℝ) ^ 2)) ≤ 3 * (val : ℝ) ^ 2 * 49152 ^ 2 * 10 ^ 14 := by
    have := (Nat.cast_le (α := ℝ)).2 hc
    push_cast [Nat.cast_sub hv] at this
    linarith
  have hv' : (v : ℝ) ≤ 4330128 := by exact_mod_cast hv
  have key : ((4330128 : ℝ) - v) / 10 ^ 7 ≤ √3 / 2 * Real.cos τ * ((val : ℝ) / 16384) := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    have e1 : (√3 / 2 * Real.cos τ * ((val : ℝ) / 16384)) ^ 2 = 3 / 4 * Real.cos τ ^ 2 * ((val : ℝ) / 16384) ^ 2 := by
      rw [mul_pow, mul_pow, div_pow, h3]
      ring
    rw [e1]
    have hq : (0 : ℝ) < 1 + 3 * ((r : ℝ) / 49152) ^ 2 := by positivity
    have h5 : (((4330128 : ℝ) - v) / 10 ^ 7) ^ 2 * (1 + 3 * ((r : ℝ) / 49152) ^ 2) ≤ 3 / 4 * ((val : ℝ) / 16384) ^ 2 := by
      have e2 : (((4330128 : ℝ) - v) / 10 ^ 7) ^ 2 * (1 + 3 * ((r : ℝ) / 49152) ^ 2) =
          ((4330128 : ℝ) - v) ^ 2 * (4 * 16384 ^ 2 * (49152 ^ 2 + 3 * (r : ℝ) ^ 2)) / (4 * 16384 ^ 2 * 49152 ^ 2 * 10 ^ 14) := by
        field_simp
      have e3 : 3 / 4 * ((val : ℝ) / 16384) ^ 2 = 3 * (val : ℝ) ^ 2 * 49152 ^ 2 * 10 ^ 14 / (4 * 16384 ^ 2 * 49152 ^ 2 * 10 ^ 14) := by
        field_simp
      rw [e2, e3]
      gcongr
    calc (((4330128 : ℝ) - v) / 10 ^ 7) ^ 2 ≤ (((4330128 : ℝ) - v) / 10 ^ 7) ^ 2 * (Real.cos τ ^ 2 * (1 + 3 * ((r : ℝ) / 49152) ^ 2)) :=
          le_mul_of_one_le_right (sq_nonneg _) h1
      _ = Real.cos τ ^ 2 * ((((4330128 : ℝ) - v) / 10 ^ 7) ^ 2 * (1 + 3 * ((r : ℝ) / 49152) ^ 2)) := by ring
      _ ≤ Real.cos τ ^ 2 * (3 / 4 * ((val : ℝ) / 16384) ^ 2) := by gcongr
      _ = _ := by ring
  have e4 : ((4330128 : ℝ) - v) / 10 ^ 7 = 4330128 / 10 ^ 7 - (v : ℝ) / 10 ^ 7 := by ring
  linarith [sqrt3_div_four_le]
theorem dst_le {a b : ℕ} (h : 1 ≤ 2 * a + b) (r : ℕ) : |ang r - vecAngle a b| ≤ (dst a b r : ℝ) / 10 ^ 9 := by
  have hd : (0 : ℝ) < ((2 * a + b : ℕ) : ℝ) := by exact_mod_cast h
  have h1 := abs_gap_le (S := 100) (p := b * 49152) (q := r * (2 * a + b)) (m := 49152 * (2 * a + b)) (by norm_num) (by omega)
  have e1 : ((r * (2 * a + b) : ℕ) : ℝ) / ((49152 * (2 * a + b) : ℕ) : ℝ) = (r : ℝ) / 49152 := by
    rw [Nat.cast_mul, Nat.cast_mul]
    field_simp
    norm_num
  have e2 : ((b * 49152 : ℕ) : ℝ) / ((49152 * (2 * a + b) : ℕ) : ℝ) = (b : ℝ) / (2 * a + b) := by
    rw [Nat.cast_mul, Nat.cast_mul]
    push_cast at hd ⊢
    field_simp
  rw [e1, e2] at h1
  calc _ ≤ _ := h1
    _ = _ := by
      rw [dst]
      norm_num
theorem certGood_sound (hF : ∀ i, FamOK i) {τ : ℝ} (hG : GoodTilt τ) (h0 : 0 < τ) (h6 : τ < π / 6)
    (hne : ∀ i, τ ≠ vecAngle (fam i).1 (fam i).2.1) :
    ∀ (L : List Pc) (r0 : ℕ), certGood r0 L = true → (∀ c ∈ cellsOf r0 L, CellCost 16384 49152 c.1 c.2.1 c.2.2) → ang r0 < τ → τ ≤ ang (endR r0 L) →
      ∃ c ∈ wallCosts τ, c ≤ stepA L τ
  | [], r0, _, _, h1, h2 => absurd h2 (not_le.2 h1)
  | p :: t, r0, hL, hE, h1, h2 => by
    rw [certGood, Bool.and_eq_true, Bool.and_eq_true] at hL
    obtain ⟨-, hp, ht⟩ := hL
    rw [stepA]
    split_ifs with h
    · rw [chk] at hp
      by_cases hs : p.src = 0
      ·
        rw [hs] at hp
        simp only [Nat.beq, cond_true, Bool.and_eq_true] at hp
        have hm : CellCost 16384 49152 r0 p.r p.val := hE (r0, p.r, p.val) (by simp [cellsOf, hs])
        have h3 : (0 : ℝ) < √3 := by positivity
        obtain ⟨c, hc, hle⟩ := hm τ hG h0 h6 (by
            rw [le_div_iff₀ h3]
            push_cast
            linarith [le_tan_of_ang_le h0 h6 h1.le]) (by
            rw [div_le_iff₀ h3]
            push_cast
            linarith [tan_le_of_le_ang h0 h6 h])
        refine ⟨c, hc, hle.trans ?_⟩
        exact_mod_cast list_value h0 h6 h (Nat.le_of_ble_eq_true hp.1) (Nat.le_of_ble_eq_true hp.2)
      ·
        have hs' : Nat.beq p.src 0 = false := by
          rw [← Bool.not_eq_true, Nat.beq_eq]
          exact hs
        rw [hs', cond_false] at hp
        simp only [Bool.and_eq_true] at hp
        generalize hi : p.src - 1 = i at hp
        have hf := hF i
        have hn := hne i
        unfold FamOK at hf
        generalize fam i = q at hp hf hn
        obtain ⟨a, b, F, C, X⟩ := q
        obtain ⟨p1, p2, p3⟩ := hp
        have p1 := Nat.le_of_ble_eq_true p1
        have p2 := Nat.le_of_ble_eq_true p2
        have p3 := Nat.le_of_ble_eq_true p3
        dsimp only at p1 p2 p3 hf hn
        set x := max (dst a b r0) (dst a b p.r) with hx
        have d0 : |ang r0 - vecAngle a b| ≤ (x : ℝ) / 10 ^ 9 := (dst_le p1 r0).trans (by gcongr; exact le_max_left _ _)
        have d1 : |ang p.r - vecAngle a b| ≤ (x : ℝ) / 10 ^ 9 := (dst_le p1 p.r).trans (by gcongr; exact le_max_right _ _)
        have hd : |τ - vecAngle a b| ≤ (x : ℝ) / 10 ^ 9 := by
          rw [abs_le] at d0 d1 ⊢
          constructor <;> linarith [d0.1, d1.2]
        have p2' : (x : ℝ) ≤ X * 10 ^ 4 := by exact_mod_cast p2
        have p3' : (F : ℝ) * 10 ^ 4 + C * x ≤ p.v * 10 ^ 4 := by exact_mod_cast p3
        obtain ⟨c, hc, hle⟩ := hf τ hG (abs_pos.2 (sub_ne_zero.2 hn)) (hd.trans (by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith))
        refine ⟨c, hc, hle.trans ?_⟩
        have hC : (0 : ℝ) ≤ (C : ℝ) / 100 := by positivity
        calc _ ≤ (F : ℝ) / 10 ^ 7 + C / 100 * ((x : ℝ) / 10 ^ 9) := by gcongr
          _ = ((F : ℝ) * 10 ^ 4 + C * x) / 10 ^ 11 := by ring
          _ ≤ (p.v * 10 ^ 4) / 10 ^ 11 := by gcongr
          _ = _ := by ring
    · refine certGood_sound hF hG h0 h6 hne t p.r ht (fun c hc => hE c ?_) (not_le.1 h) h2
      rw [cellsOf]
      cases Nat.beq p.src 0
      · exact hc
      · exact List.mem_cons_of_mem _ hc
def tot (c : ℕ) : ℕ → List Pc → ℕ
  | _, [] => 0
  | r0, p :: t => gap 100000 r0 p.r 49152 * (p.v - c) + tot c p.r t
theorem le_endR : ∀ (L : List Pc) (r0 : ℕ), certGood r0 L = true → r0 ≤ endR r0 L
  | [], _, _ => le_rfl
  | p :: t, r0, h => by
    rw [certGood, Bool.and_eq_true, Bool.and_eq_true] at h
    have h1 : r0 < p.r := by simpa [Nat.blt_eq] using h.1
    exact h1.le.trans (le_endR t p.r h.2.2)
theorem int_step (c : ℕ) : ∀ (L : List Pc) (r0 : ℕ), certGood r0 L = true →
    IntervalIntegrable (fun x => max (stepA L x - (c : ℝ) / 10 ^ 7) 0) volume (ang r0) (ang (endR r0 L)) ∧
      ∫ x in (ang r0)..(ang (endR r0 L)), max (stepA L x - (c : ℝ) / 10 ^ 7) 0 ≤ (tot c r0 L : ℝ) / 10 ^ 19
  | [], r0, _ => by
    simp [endR, tot]
  | p :: t, r0, h => by
    have h' := h
    rw [certGood, Bool.and_eq_true, Bool.and_eq_true] at h'
    have h1 : r0 < p.r := by simpa [Nat.blt_eq] using h'.1
    obtain ⟨i1, i2⟩ := int_step c t p.r h'.2.2
    have hab : ang r0 ≤ ang p.r := (ang_strictMono h1).le
    have hbd : ang p.r ≤ ang (endR p.r t) := ang_strictMono.monotone (le_endR t p.r h'.2.2)
    set A : ℝ := max ((p.v : ℝ) / 10 ^ 7 - (c : ℝ) / 10 ^ 7) 0 with hA
    have e1 : Set.EqOn (fun _ => A) (fun x => max (stepA (p :: t) x - (c : ℝ) / 10 ^ 7) 0) (Set.uIoc (ang r0) (ang p.r)) := by
      intro x hx
      rw [Set.uIoc_of_le hab] at hx
      simp only [stepA, if_pos hx.2, hA]
    have e2 : Set.EqOn (fun x => max (stepA t x - (c : ℝ) / 10 ^ 7) 0) (fun x => max (stepA (p :: t) x - (c : ℝ) / 10 ^ 7) 0)
        (Set.uIoc (ang p.r) (ang (endR p.r t))) := by
      intro x hx
      rw [Set.uIoc_of_le hbd] at hx
      simp only [stepA, if_neg (not_le.2 hx.1)]
    have j1 := (intervalIntegrable_const (μ := volume) (a := ang r0) (b := ang p.r) (c := A)).congr e1
    have j2 := i1.congr e2
    refine ⟨j1.trans j2, ?_⟩
    rw [endR, ← intervalIntegral.integral_add_adjacent_intervals j1 j2, ← intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall e1),
      ← intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall e2), intervalIntegral.integral_const, tot]
    have hw := gap_le (S := 100000) (m := 49152) (by norm_num) (by norm_num) h1.le
    have hA' : A = ((p.v - c : ℕ) : ℝ) / 10 ^ 7 := by
      rw [hA, ← sub_div]
      rcases le_total c p.v with h2 | h2
      · have h3 : (c : ℝ) ≤ p.v := by exact_mod_cast h2
        rw [Nat.cast_sub h2, max_eq_left (div_nonneg (by linarith) (by positivity))]
      · have h3 : (p.v : ℝ) ≤ c := by exact_mod_cast h2
        rw [Nat.sub_eq_zero_of_le h2, max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))]
        simp
    have hA0 : 0 ≤ A := le_max_right _ _
    have hw' : ang p.r - ang r0 ≤ (gap 100000 r0 p.r 49152 : ℝ) / 10 ^ 12 := by
      refine le_trans (by simpa [ang] using hw) (le_of_eq ?_)
      norm_num
    rw [smul_eq_mul]
    calc _ ≤ (gap 100000 r0 p.r 49152 : ℝ) / 10 ^ 12 * A + (tot c p.r t : ℝ) / 10 ^ 19 := by gcongr
      _ = _ := by
        rw [hA']
        push_cast
        ring
end
end E99Hoop.Cert
end

section -- E99Hoop.Wall.ListData
namespace E99Hoop.WallChk
def listData : List Cell := listData01 ++ (listData02 ++ (listData03 ++ (listData04 ++ (listData05 ++ (listData06 ++ (listData07 ++ listData08))))))
theorem listData_ok : checkAll 16384 49152 listData = true :=
  checkAll_append listData01_ok (checkAll_append listData02_ok (checkAll_append listData03_ok (checkAll_append listData04_ok (checkAll_append listData05_ok (checkAll_append listData06_ok (checkAll_append listData07_ok (listData08_ok)))))))
theorem lists_cost (hL : ListBound) : ∀ c ∈ listData, Cert.CellCost 16384 49152 c.r0 c.r1 c.val :=
  fun _ hc _ hg h0 h6 hl hr => checkAll_bound hL listData_ok hc hg h0 h6 hl hr
end E99Hoop.WallChk
end
