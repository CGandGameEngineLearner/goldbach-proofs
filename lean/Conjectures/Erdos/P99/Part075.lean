import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part038
import Conjectures.Erdos.P99.Part055
import Conjectures.Erdos.P99.Part059
import Conjectures.Erdos.P99.Part066
import Conjectures.Erdos.P99.Part067
import Conjectures.Erdos.P99.Part074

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

section -- E99Hoop.Poly.Example
open scoped EuclideanGeometry
open scoped Classical
open Real Set
namespace E99Hoop
theorem norm_e_sub_e (x y : ℝ) : ‖e x - e y‖ = 2 * |Real.sin ((x - y) / 2)| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_sub_sq_real, norm_e, norm_e, inner_e_e, mul_pow, sq_abs, Real.sin_sq_eq_half_sub]
  rw [show 2 * ((x - y) / 2) = x - y by ring]
  ring
theorem cross_chords (x u w : ℝ) :
    cross (e (x + 2 * w) - e x) (e (x + 2 * u) - e x) = 4 * Real.sin w * Real.sin u * Real.sin (u - w) := by
  have h1 : cross (e (x + 2 * w) - e x) (e (x + 2 * u) - e x) =
      cross (e (x + 2 * w)) (e (x + 2 * u)) - cross (e (x + 2 * w)) (e x) - cross (e x) (e (x + 2 * u)) + cross (e x) (e x) := by
    simp only [cross, PiLp.sub_apply]
    ring
  rw [h1, cross_e_e, cross_e_e, cross_e_e, cross_self, show x + 2 * u - (x + 2 * w) = 2 * (u - w) by ring,
    show x - (x + 2 * w) = -(2 * w) by ring, show x + 2 * u - x = 2 * u by ring, Real.sin_neg, Real.sin_two_mul, Real.sin_two_mul,
    Real.sin_two_mul, Real.sin_sub, Real.cos_sub]
  linear_combination (2 * Real.sin u * Real.cos u) * Real.sin_sq_add_cos_sq w
    - (2 * Real.sin w * Real.cos w) * Real.sin_sq_add_cos_sq u
noncomputable def th (k : ℕ) : ℝ := π / k
noncomputable def regV (k : ℕ) (i : ZMod k) : R2d := (2 * Real.sin (th k))⁻¹ • e (2 * th k * ((i.cast : ℤ) : ℝ))
section Reg
variable {k : ℕ} (hk : 3 ≤ k)
include hk
theorem th_pos : 0 < th k := div_pos pi_pos (by exact_mod_cast (by omega : 0 < k))
theorem th_mul : th k * k = π := div_mul_cancel₀ _ (by exact_mod_cast (by omega : k ≠ 0))
theorem th_le : th k ≤ π / 3 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by exact_mod_cast hk)
theorem sin_th_pos : 0 < Real.sin (th k) :=
  Real.sin_pos_of_pos_of_lt_pi (th_pos hk) (by linarith [th_le hk, pi_pos])
theorem regV_int (j : ℤ) : regV k (j : ZMod k) = (2 * Real.sin (th k))⁻¹ • e (2 * th k * j) := by
  unfold regV
  refine congrArg ((2 * Real.sin (th k))⁻¹ • ·) ?_
  rw [ZMod.coe_intCast]
  have h1 : (((j % k : ℤ)) : ℝ) = j - k * ((j / k : ℤ) : ℝ) := by
    have := Int.emod_add_mul_ediv j k
    have h2 : ((j % k + k * (j / k) : ℤ) : ℝ) = j := by rw [this]
    push_cast at h2 ⊢
    linarith
  rw [h1, ← e_add_int_two_pi _ (j / k)]
  congr 1
  linear_combination (-2 * ((j / k : ℤ) : ℝ)) * th_mul hk
theorem dist_reg (a d : ℤ) :
    dist (regV k ((a + d : ℤ) : ZMod k)) (regV k (a : ZMod k)) = |Real.sin (th k * d)| / Real.sin (th k) := by
  have hs := sin_th_pos hk
  rw [dist_eq_norm, regV_int hk, regV_int hk, ← smul_sub, norm_smul, norm_e_sub_e, Real.norm_eq_abs, abs_of_pos (by positivity),
    show (2 * th k * ((a + d : ℤ) : ℝ) - 2 * th k * a) / 2 = th k * d by push_cast; ring]
  field_simp
theorem exists_index_step (i j : ZMod k) : ∃ (a d : ℤ), 0 ≤ d ∧ d < k ∧ i = (a : ZMod k) ∧ j = ((a + d : ℤ) : ZMod k) := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective i
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective j
  refine ⟨a, (b - a) % k, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega), rfl, ?_⟩
  push_cast
  ring
theorem angle_bounds {d : ℤ} (h1 : 1 ≤ d) (h2 : d < k) : th k ≤ th k * d ∧ th k * d ≤ π - th k := by
  have h0 := th_pos hk
  have h3 : (1 : ℝ) ≤ d := by exact_mod_cast h1
  have h4 : (d : ℝ) ≤ k - 1 := by
    have : d ≤ (k : ℤ) - 1 := by omega
    exact_mod_cast this
  constructor
  · nlinarith
  · rw [← th_mul hk]
    nlinarith
theorem sin_step_pos {d : ℤ} (h1 : 1 ≤ d) (h2 : d < k) : 0 < Real.sin (th k * d) := by
  have h0 := th_pos hk
  obtain ⟨h3, h4⟩ := angle_bounds hk h1 h2
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
theorem sin_step_ge {d : ℤ} (h1 : 1 ≤ d) (h2 : d < k) : Real.sin (th k) ≤ Real.sin (th k * d) := by
  have h0 := th_pos hk
  obtain ⟨h3, h4⟩ := angle_bounds hk h1 h2
  have h5 := Real.sin_sub_sin (th k * d) (th k)
  have h6 := Real.sin_nonneg_of_nonneg_of_le_pi (x := (th k * d - th k) / 2) (by linarith) (by linarith)
  have h7 := Real.cos_nonneg_of_mem_Icc (x := (th k * d + th k) / 2) ⟨by linarith, by linarith⟩
  have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h6) h7
  linarith
theorem sin_step_gt {d : ℤ} (h1 : 2 ≤ d) (h2 : d < k - 1) : Real.sin (th k) < Real.sin (th k * d) := by
  have h0 := th_pos hk
  have h3 : (2 : ℝ) ≤ d := by exact_mod_cast h1
  have h4 : (d : ℝ) ≤ k - 2 := by
    have : d ≤ (k : ℤ) - 2 := by omega
    exact_mod_cast this
  have h5 : th k * 2 ≤ th k * d := mul_le_mul_of_nonneg_left h3 h0.le
  have h6 : th k * d ≤ π - 2 * th k := by
    have := mul_le_mul_of_nonneg_left h4 h0.le
    rw [mul_sub, th_mul hk] at this
    linarith
  have h7 := Real.sin_sub_sin (th k * d) (th k)
  have h8 := Real.sin_pos_of_pos_of_lt_pi (x := (th k * d - th k) / 2) (by linarith) (by linarith)
  have h9 := Real.cos_pos_of_mem_Ioo (x := (th k * d + th k) / 2) ⟨by linarith, by linarith⟩
  have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) h8) h9
  linarith
theorem sin_step_le (hodd : Odd k) {d : ℤ} (h1 : 0 ≤ d) (h2 : d < k) : Real.sin (th k * d) ≤ Real.cos (th k / 2) := by
  have h0 := th_pos hk
  obtain ⟨m, hm⟩ := hodd
  have hkm : (k : ℝ) = 2 * m + 1 := by exact_mod_cast hm
  have hpi : π = th k * (2 * m + 1) := by rw [← hkm, th_mul hk]
  rw [← Real.cos_pi_div_two_sub]
  rcases le_or_gt d m with h3 | h3
  · have h4 : (d : ℝ) ≤ m := by exact_mod_cast h3
    have h5 := mul_le_mul_of_nonneg_left h4 h0.le
    have h6 : 0 ≤ th k * d := mul_nonneg h0.le (by exact_mod_cast h1)
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)
  · have h4 : (m : ℝ) + 1 ≤ d := by exact_mod_cast h3
    have h5 := mul_le_mul_of_nonneg_left h4 h0.le
    have h6 : th k * d ≤ π := by
      rw [← th_mul hk]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h2.le) h0.le
    rw [← Real.cos_neg]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)
theorem inj_reg : Function.Injective (regV k) := by
  intro i j hij
  obtain ⟨a, d, h1, h2, rfl, rfl⟩ := exists_index_step hk i j
  rcases h1.eq_or_lt with h3 | h3
  · rw [← h3, add_zero]
  · exfalso
    have h4 := dist_reg hk a d
    rw [← hij, dist_self] at h4
    have h5 := sin_step_pos hk (by omega : 1 ≤ d) h2
    have := div_pos (abs_pos.2 h5.ne') (sin_th_pos hk)
    linarith
variable [NeZero k]
theorem diam_reg (hodd : Odd k) : Metric.diam (corners (regV k) : Set R2d) = Real.cos (th k / 2) / Real.sin (th k) := by
  have h0 := th_pos hk
  have h0' := th_le hk
  have hs := sin_th_pos hk
  have hc : 0 ≤ Real.cos (th k / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (by positivity)
    intro x hx y hy
    obtain ⟨i, rfl⟩ := mem_corners.1 (Finset.mem_coe.1 hx)
    obtain ⟨j, rfl⟩ := mem_corners.1 (Finset.mem_coe.1 hy)
    obtain ⟨a, d, h1, h2, rfl, rfl⟩ := exists_index_step hk i j
    rw [dist_comm, dist_reg hk]
    apply div_le_div_of_nonneg_right _ hs.le
    have h3 : 0 ≤ Real.sin (th k * d) := by
      rcases h1.eq_or_lt with h3 | h3
      · rw [← h3]
        simp
      · exact (sin_step_pos hk h3 h2).le
    rw [abs_of_nonneg h3]
    exact sin_step_le hk hodd h1 h2
  · obtain ⟨m, hm⟩ := hodd
    have hkm : (k : ℝ) = 2 * m + 1 := by exact_mod_cast hm
    have hpi : π = th k * (2 * m + 1) := by rw [← hkm, th_mul hk]
    have h1 := dist_reg hk 0 m
    have h2 : Real.sin (th k * ((m : ℤ) : ℝ)) = Real.cos (th k / 2) := by
      rw [← Real.cos_pi_div_two_sub]
      congr 1
      push_cast
      linarith
    rw [h2, abs_of_nonneg hc] at h1
    rw [← h1]
    exact Metric.dist_le_diam_of_mem (corners (regV k)).finite_toSet.isBounded (Finset.mem_coe.2 (mem_corners.2 ⟨_, rfl⟩))
      (Finset.mem_coe.2 (mem_corners.2 ⟨_, rfl⟩))
theorem hoop_reg (hodd : Odd k) : Hoop (corners (regV k)) k (regV k) := by
  have h0 := th_pos hk
  have hs := sin_th_pos hk
  have hside : ∀ a : ℤ, dist (regV k ((a + 1 : ℤ) : ZMod k)) (regV k (a : ZMod k)) = 1 := by
    intro a
    rw [dist_reg hk, Int.cast_one, mul_one, abs_of_pos hs, div_self hs.ne']
  refine ⟨?_, hk, inj_reg hk, fun i => mem_corners.2 ⟨i, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq hpq
    obtain ⟨i, rfl⟩ := mem_corners.1 hp
    obtain ⟨j, rfl⟩ := mem_corners.1 hq
    obtain ⟨a, d, h1, h2, rfl, rfl⟩ := exists_index_step hk i j
    have h3 : 1 ≤ d := by
      rcases h1.eq_or_lt with h3 | h3
      · exact absurd (by rw [← h3, add_zero]) hpq
      · exact h3
    rw [dist_comm, dist_reg hk, abs_of_pos (sin_step_pos hk h3 h2), le_div_iff₀ hs, one_mul]
    exact sin_step_ge hk h3 h2
  · intro i
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective i
    have := hside a
    rwa [dist_comm, Int.cast_add, Int.cast_one] at this
  · intro i p hp hp1 hp2
    obtain ⟨j, rfl⟩ := mem_corners.1 hp
    obtain ⟨a, d, h1, h2, rfl, rfl⟩ := exists_index_step hk i j
    have h3 : 2 ≤ d := by
      by_contra hlt
      rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
      · exact hp1 (by rw [add_zero])
      · exact hp2 (by rw [Int.cast_add, Int.cast_one])
    have e1 : ((a : ZMod k) + 1) = ((a + 1 : ℤ) : ZMod k) := by rw [Int.cast_add, Int.cast_one]
    rw [e1, regV_int hk, regV_int hk, regV_int hk, ← smul_sub, ← smul_sub, cross_smul_left, cross_smul_right,
      show 2 * th k * ((a + 1 : ℤ) : ℝ) = 2 * th k * a + 2 * th k by push_cast; ring,
      show 2 * th k * ((a + d : ℤ) : ℝ) = 2 * th k * a + 2 * (th k * d) by push_cast; ring, cross_chords]
    have h4 := sin_step_pos hk (by omega : 1 ≤ d) h2
    have h5 := sin_step_pos hk (by omega : 1 ≤ d - 1) (by omega)
    rw [show th k * ((d - 1 : ℤ) : ℝ) = th k * d - th k by push_cast; ring] at h5
    positivity
  · intro i
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective i
    obtain ⟨m, hm⟩ := id hodd
    refine ⟨regV k ((a + m : ℤ) : ZMod k), mem_corners.2 ⟨_, rfl⟩, ?_⟩
    have hkm : (k : ℝ) = 2 * m + 1 := by exact_mod_cast hm
    have hpi : π = th k * (2 * m + 1) := by rw [← hkm, th_mul hk]
    rw [dist_comm, dist_reg hk, diam_reg hk hodd]
    congr 1
    rw [abs_of_pos (sin_step_pos hk (by omega) (by omega)), ← Real.cos_pi_div_two_sub]
    congr 1
    push_cast
    linarith
  · intro p hp q hq hpq
    obtain ⟨i, rfl⟩ := mem_corners.1 hp
    obtain ⟨j, rfl⟩ := mem_corners.1 hq
    obtain ⟨a, d, h1, h2, rfl, rfl⟩ := exists_index_step hk i j
    rw [dist_comm, dist_reg hk, div_eq_one_iff_eq hs.ne'] at hpq
    have h3 : 1 ≤ d := by
      rcases h1.eq_or_lt with h3 | h3
      · rw [← h3] at hpq
        simp at hpq
        linarith
      · exact h3
    rw [abs_of_pos (sin_step_pos hk h3 h2)] at hpq
    have h4 : d = 1 ∨ d = k - 1 := by
      by_contra hno
      have := sin_step_gt hk (by omega : 2 ≤ d) (by omega)
      linarith
    rcases h4 with rfl | rfl
    · exact ⟨a, Or.inl ⟨rfl, by rw [Int.cast_add, Int.cast_one]⟩⟩
    · refine ⟨((a + (k - 1) : ℤ) : ZMod k), Or.inr ⟨rfl, ?_⟩⟩
      congr 1
      push_cast
      simp
theorem smallDisk_reg (hodd : Odd k) : SmallDisk (corners (regV k)) := by
  have h0 := th_pos hk
  have h0' := th_le hk
  have hs := sin_th_pos hk
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d4
  have hH := hoop_reg hk hodd
  have hne : (corners (regV k)).Nonempty := ⟨regV k 0, hH.mem 0⟩
  have h1 : Erdos99Lean.hullRadius (corners (regV k)) ≤ (2 * Real.sin (th k))⁻¹ := by
    refine Erdos99Lean.encRadius_le (c := 0) ⟨_, subset_convexHull ℝ _ (Finset.mem_coe.2 hne.choose_spec)⟩ ?_
    refine convexHull_min (fun x hx => ?_) (convex_closedBall 0 _)
    obtain ⟨i, rfl⟩ := mem_corners.1 (Finset.mem_coe.1 hx)
    rw [Metric.mem_closedBall, dist_zero_right, regV, norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h2 := hH.one_le_diam
  have h3 : 1 ≤ √(2 * Metric.diam (corners (regV k) : Set R2d) / √3) := by
    apply Real.le_sqrt_of_sq_le
    have h4 : √3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h5 : (2 * Real.sin (th k))⁻¹ - Real.cos (th k / 2) / Real.sin (th k) / 2 ≤ 1 := by
    have e1 : (2 * Real.sin (th k))⁻¹ - Real.cos (th k / 2) / Real.sin (th k) / 2 =
        (1 - Real.cos (th k / 2)) / (2 * Real.sin (th k)) := by
      field_simp
    rw [e1, div_le_one (by positivity)]
    have h6 := Real.one_sub_sq_div_two_le_cos (x := th k / 2)
    have h7 := Real.mul_le_sin h0.le (by linarith)
    have h8 : 1 / 2 * th k ≤ 2 / π * th k := by
      apply mul_le_mul_of_nonneg_right _ h0.le
      rw [div_le_div_iff₀ (by norm_num) pi_pos]
      linarith
    nlinarith
  unfold SmallDisk
  rw [← diam_reg hk hodd] at h5
  linarith
end Reg
theorem exists_instance : ∃ (A : Finset R2d) (k : ℕ) (v : ZMod k → R2d) (o : R2d) (α φ : ℤ → ℝ), Hoop A k v ∧
    400 ≤ Metric.diam (A : Set R2d) ∧ SmallDisk A ∧ RoundAt A o ∧ IsAngles k v α ∧ IsPolar A v α o φ := by
  have hk : 3 ≤ 2001 := by norm_num
  have : NeZero 2001 := ⟨by norm_num⟩
  have hodd : Odd 2001 := ⟨1000, by norm_num⟩
  have h := hoop_reg hk hodd
  have hS := smallDisk_reg hk hodd
  have hD : 400 ≤ Metric.diam (corners (regV 2001) : Set R2d) := by
    have h0 := th_pos hk
    have hs := sin_th_pos hk
    have h1 : th 2001 ≤ 1 / 600 := by
      unfold th
      push_cast
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      linarith [Real.pi_lt_d4]
    have h2 := Real.sin_le h0.le
    have h3 := Real.one_sub_sq_div_two_le_cos (x := th 2001 / 2)
    rw [diam_reg hk hodd, le_div_iff₀ hs]
    nlinarith
  obtain ⟨o, ho⟩ := h.exists_roundAt hS hD
  obtain ⟨α, hα⟩ := h.exists_angles
  obtain ⟨φ, hφ⟩ := ho.exists_polar h hα hD
  exact ⟨_, _, _, o, α, φ, h, hD, hS, ho, hα, hφ⟩
end E99Hoop
end

section -- E99Hoop.Rim.Statement
open scoped EuclideanGeometry
open Real
namespace E99Hoop
namespace Rim
noncomputable section
def sector (o : R2d) (x y : ℝ) : Set R2d := {z | ∃ ρ : ℝ, 0 < ρ ∧ ∃ ψ : ℝ, x < ψ ∧ ψ ≤ y ∧ z = o + ρ • e ψ}
structure RimData (A : Finset R2d) where
  k : ℕ
  v : ZMod k → R2d
  α : ℤ → ℝ
  o : R2d
  φ : ℤ → ℝ
  tri : Finset (Finset R2d)
  hoop : Hoop A k v
  angles : IsAngles k v α
  round : RoundAt A o
  polar : IsPolar A v α o φ
  big : 400 ≤ Metric.diam (A : Set R2d)
  del : IsDelaunay A tri
  adm : ∀ T ∈ tri, AdmissibleF T
namespace RimData
variable {A : Finset R2d} (H : RimData A)
def D (_ : RimData A) : ℝ := Metric.diam (A : Set R2d)
def c (i : ℤ) : R2d := H.v (i : ZMod H.k)
def band (a : ℤ) (N : ℕ) (lo hi : ℝ) : Set R2d :=
  {z | z ∈ hull A ∧ z ∈ sector H.o (H.φ a) (H.φ (a + N)) ∧ lo ≤ depth A z ∧ depth A z ≤ hi}
def ends (a : ℤ) (N : ℕ) : Set R2d :=
  {z | 10 ≤ Metric.infDist z (segment ℝ H.o (H.c a)) ∧ 10 ≤ Metric.infDist z (segment ℝ H.o (H.c (a + N)))}
def cost (ι : ℝ) (a : ℤ) (N : ℕ) : ℝ := exIn H.tri (H.band a N 0 (3 * ι * N))
def Clean (ι ϑ : ℝ) (a : ℤ) (N : ℕ) : Prop := exIn H.tri (H.band a N (ι * N / 2) (3 * ι * N)) ≤ ϑ * N
def FitsStrip (ι σ : ℝ) (a : ℤ) (N : ℕ) (θ : ℝ) (p : R2d) : Prop :=
  Fits (unitLattice θ p) (A : Set R2d) (H.band a N (ι * N) (2 * ι * N) ∩ H.ends a N) σ (σ * ι ^ 2 * (N : ℝ) ^ 2)
def turn (a : ℤ) (N : ℕ) : ℝ := H.α (a + N - 1) - H.α a
end RimData
def StripLattice : Prop :=
  ∀ lo hi : ℝ, 0 < lo → lo < hi → hi ≤ 1 / 50 → ∀ σ > 0, ∀ ε > 0, ∃ ϑ > 0, ∃ N₀ : ℝ,
    ∀ (A : Finset R2d) (H : RimData A) (a : ℤ) (N : ℕ), N₀ ≤ N → (N : ℝ) ≤ H.D / 1000 →
      exIn H.tri (H.band a N (lo * N / 2) (3 / 2 * hi * N)) ≤ ϑ * N →
      ∃ (θ : ℝ) (p : R2d), Fits (unitLattice θ p) (A : Set R2d) (H.band a N (lo * N) (hi * N) ∩ H.ends a N) σ (ε * (N : ℝ) ^ 2)
def RunLattice : Prop :=
  ∃ c₁ > 0, c₁ ≤ 1 ∧ ∀ ι : ℝ, 0 < ι → ι ≤ 1 / 100 → ∀ η : ℝ, 0 < η → η < 1 / 100 → ∃ ϑ > 0, ∃ N₀ : ℝ,
    ∀ (A : Finset R2d) (H : RimData A) (a : ℤ) (N : ℕ), N₀ ≤ N → (N : ℝ) ≤ H.D / 1000 →
      (H.Clean ι ϑ a N → ∃ (θ : ℝ) (p : R2d), H.FitsStrip ι (c₁ * ι * η) a N θ p) ∧
      ∀ (θ θ' : ℝ) (p p' : R2d), H.FitsStrip ι (c₁ * ι * η) a N θ p → H.FitsStrip ι (c₁ * ι * η) a N θ' p' → tiltDist θ θ' ≤ η / (2 * N)
def FlatRun : Prop :=
  ∃ C : ℝ, ∃ η₀ > 0, ∀ τ₀ : ℝ, GoodTilt τ₀ → ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ r > 0, ∃ R₁ : ℝ,
    ∀ (A : Finset R2d) (H : RimData A) (a : ℤ) (N : ℕ) (h β d τ θ : ℝ) (p : R2d), R₁ ≤ N → (N : ℝ) ≤ H.D / 4 → 0 < h → h ≤ 1 / 8 → 110 ≤ h * N →
      0 < d → H.c (a + N) - H.c a = d • e β → (∀ i, a ≤ i → i ≤ a + N → |cross (e β) (H.c i - H.c a)| ≤ η) →
      Fits (unitLattice θ p) (A : Set R2d) (H.band a N (h * N) (2 * h * N) ∩ H.ends a N) η (η * h * (N : ℝ) ^ 2) →
      GoodTilt τ → tiltDist τ τ₀ ≤ 2 * r → tiltDist θ (β - τ) ≤ 10 * η / N →
      (w τ - C * (h + √η)) * N ≤ H.cost h a N
def ShortRun : Prop :=
  ∃ C : ℝ, ∃ η₀ > 0, ∀ ι : ℝ, 0 < ι → ι ≤ 1 / 100 → ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ τ₀ : ℝ, GoodTilt τ₀ → ∃ r > 0, ∃ N₀ : ℝ, ∀ K : ℝ, ∃ s₀ > 0,
    ∀ (A : Finset R2d) (H : RimData A) (a : ℤ) (N : ℕ) (i : ℤ) (θ τ : ℝ) (p : R2d), N₀ ≤ N → (N : ℝ) ≤ s₀ * √H.D → H.turn a N ≤ K * N / H.D →
      H.FitsStrip ι (ι * η) a N θ p → a ≤ i → i < a + N → tiltDist (H.α i - θ) τ₀ ≤ r → GoodTilt τ → tiltDist τ (H.α i - θ) ≤ 5 * η / N →
      (w τ - C * (ι + √η)) * N ≤ H.cost ι a N
def BlockPrice (b : ℝ) : Prop :=
  ∃ C : ℝ, ∀ ι : ℝ, 0 < ι → ι ≤ 1 / 100 → ∃ η₀ > 0, ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ τ₀ : ℝ, GoodTilt τ₀ → NoCoincidence τ₀ → ∃ r > 0, ∃ ϑ > 0,
    ∀ K Λ B : ℝ, ∃ D₀ : ℝ, ∀ (A : Finset R2d) (H : RimData A) (a : ℤ) (N : ℕ) (i : ℤ) (θ τ : ℝ) (p : R2d), D₀ ≤ H.D →
      √H.D ≤ Λ * N → (N : ℝ) ≤ Λ * √H.D → H.turn a N ≤ K * N / H.D → H.Clean ι ϑ a N → H.FitsStrip ι (ι * η) a N θ p →
      a ≤ i → i < a + N → tiltDist (H.α i - θ) τ₀ ≤ r → GoodTilt τ → √H.D * tiltDist τ (H.α i - θ) ≤ B →
      (min (w τ) (√3 * b) - C * (ι + √η)) * N ≤ H.cost ι a N
end
end Rim
end E99Hoop
end

section -- Erdos99Lean.LC16Caps
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem lt_or_lt_neg_of_sq_lt {a x : ℝ} (ha : 0 ≤ a) (h : a ^ 2 < x ^ 2) : a < x ∨ x < -a := by
  have ha' : 0 ≤ a := ha
  rcases lt_or_ge x 0 with hx | hx
  · right
    by_contra hc
    have hc' : -a ≤ x := not_lt.1 hc
    have h1 : (-x) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : (-x) ^ 2 = x ^ 2 := by ring
    linarith
  · left
    by_contra hc
    have h1 : x ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hx (not_lt.1 hc) 2
    linarith
theorem det2_eq_frame {u : R2d} (hu : ‖u‖ = 1) (a b : R2d) :
    Erdos99.det2 a b = inner ℝ u a * Erdos99.det2 u b - Erdos99.det2 u a * inner ℝ u b := by
  have h := unit_coord hu
  rw [Erdos99.inner_coord, Erdos99.inner_coord]
  unfold Erdos99.det2
  linear_combination (-(a 0 * b 1 - a 1 * b 0)) * h
theorem exists_bridge (T : Finset R2d) (X Y : R2d → ℝ) (hpos : ∃ v ∈ T, 0 < X v) (hneg : ∃ w ∈ T, X w < 0)
    (hne : ∀ y ∈ T, X y ≠ 0) :
    ∃ v ∈ T, ∃ w ∈ T, 0 < X v ∧ X w < 0 ∧
      ∀ y ∈ T, (X v - X w) * (Y y - Y w) - (Y v - Y w) * (X y - X w) ≤ 0 := by
  obtain ⟨v0, hv0, hv0X⟩ := hpos
  obtain ⟨w0, hw0, hw0X⟩ := hneg
  have hPne : ((T.filter (fun v => 0 < X v)) ×ˢ (T.filter (fun w => X w < 0))).Nonempty :=
    ⟨(v0, w0), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hv0, hv0X⟩, Finset.mem_filter.2 ⟨hw0, hw0X⟩⟩⟩
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image ((T.filter (fun v => 0 < X v)) ×ˢ (T.filter (fun w => X w < 0)))
    (fun q : R2d × R2d => (X q.1 * Y q.2 - X q.2 * Y q.1) / (X q.1 - X q.2)) hPne
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
  obtain ⟨hvT, hvX⟩ := Finset.mem_filter.1 hp1
  obtain ⟨hwT, hwX⟩ := Finset.mem_filter.1 hp2
  refine ⟨p.1, hvT, p.2, hwT, hvX, hwX, fun y hy => ?_⟩
  have hd : 0 < X p.1 - X p.2 := by linarith
  rcases lt_or_gt_of_ne (hne y hy) with hyX | hyX
  ·
    have hmem : (p.1, y) ∈ (T.filter (fun v => 0 < X v)) ×ˢ (T.filter (fun w => X w < 0)) :=
      Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hvT, hvX⟩, Finset.mem_filter.2 ⟨hy, hyX⟩⟩
    have h1 : (X p.1 * Y y - X y * Y p.1) / (X p.1 - X y) ≤
        (X p.1 * Y p.2 - X p.2 * Y p.1) / (X p.1 - X p.2) := hmax (p.1, y) hmem
    have hd' : 0 < X p.1 - X y := by linarith
    rw [div_le_div_iff₀ hd' hd] at h1
    have key : X p.1 * ((X p.1 - X p.2) * (Y y - Y p.2) - (Y p.1 - Y p.2) * (X y - X p.2)) =
        (X p.1 * Y y - X y * Y p.1) * (X p.1 - X p.2) - (X p.1 * Y p.2 - X p.2 * Y p.1) * (X p.1 - X y) := by
      ring
    by_contra hcon
    have hpos' := mul_pos hvX (not_le.1 hcon)
    linarith
  ·
    have hmem : (y, p.2) ∈ (T.filter (fun v => 0 < X v)) ×ˢ (T.filter (fun w => X w < 0)) :=
      Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hy, hyX⟩, Finset.mem_filter.2 ⟨hwT, hwX⟩⟩
    have h1 : (X y * Y p.2 - X p.2 * Y y) / (X y - X p.2) ≤
        (X p.1 * Y p.2 - X p.2 * Y p.1) / (X p.1 - X p.2) := hmax (y, p.2) hmem
    have hd' : 0 < X y - X p.2 := by linarith
    rw [div_le_div_iff₀ hd' hd] at h1
    have key : (-(X p.2)) * ((X p.1 - X p.2) * (Y y - Y p.2) - (Y p.1 - Y p.2) * (X y - X p.2)) =
        (X y * Y p.2 - X p.2 * Y y) * (X p.1 - X p.2) - (X p.1 * Y p.2 - X p.2 * Y p.1) * (X y - X p.2) := by
      ring
    by_contra hcon
    have hpos' := mul_pos (neg_pos.2 hwX) (not_le.1 hcon)
    linarith
theorem exists_support_ge {T : Finset R2d} {o u : R2d} {r ρ L : ℝ} (hu : ‖u‖ = 1) (hT : T.Nonempty)
    (hρ : 0 ≤ ρ) (hρL : 2 * ρ ≤ L) (hLr : L / 2 ≤ r)
    (hpair : ∀ t ∈ T, ∃ t' ∈ T, ‖(t - o) + (t' - o)‖ ≤ 2 * ρ)
    (hr : ∀ t ∈ T, r ≤ dist t o)
    (hedge : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (∀ y ∈ T, 0 ≤ Erdos99.det2 (b - a) (y - a)) → dist a b ≤ L) :
    ∃ t ∈ T, Real.sqrt (r ^ 2 - L ^ 2 / 4) - 2 * ρ ≤ inner ℝ u (t - o) := by
  by_contra hcon
  have hYlt : ∀ t ∈ T, inner ℝ u (t - o) < Real.sqrt (r ^ 2 - L ^ 2 / 4) - 2 * ρ := by
    intro t ht
    by_contra hge
    exact hcon ⟨t, ht, not_lt.1 hge⟩
  have hL0 : 0 ≤ L := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hq : (L / 2) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by linarith) hLr 2
  have hq' : L ^ 2 / 4 ≤ r ^ 2 := by
    have e : (L / 2) ^ 2 = L ^ 2 / 4 := by ring
    rw [← e]
    exact hq
  have hS0 : 0 ≤ Real.sqrt (r ^ 2 - L ^ 2 / 4) := Real.sqrt_nonneg _
  have hSsq : Real.sqrt (r ^ 2 - L ^ 2 / 4) ^ 2 = r ^ 2 - L ^ 2 / 4 := Real.sq_sqrt (by linarith)
  generalize Real.sqrt (r ^ 2 - L ^ 2 / 4) = S at hYlt hS0 hSsq
  have hXY : ∀ y : R2d, dist y o ^ 2 = Erdos99.det2 u (y - o) ^ 2 + inner ℝ u (y - o) ^ 2 := by
    intro y
    rw [dist_eq_norm, norm_sq_eq_frame hu (y - o), inner_rot_eq_det2]
  have hYgt : ∀ t ∈ T, -S < inner ℝ u (t - o) := by
    intro t ht
    obtain ⟨t', ht', hn⟩ := hpair t ht
    have h1 := abs_real_inner_le_norm u ((t - o) + (t' - o))
    rw [hu, one_mul, inner_add_right] at h1
    have h2 := neg_abs_le (inner ℝ u (t - o) + inner ℝ u (t' - o))
    have h3 := hYlt t' ht'
    linarith
  have hXbig : ∀ t ∈ T, (L / 2) ^ 2 < Erdos99.det2 u (t - o) ^ 2 := by
    intro t ht
    have h1 := hXY t
    have h3 : r ^ 2 ≤ dist t o ^ 2 := pow_le_pow_left₀ hr0 (hr t ht) 2
    have h4 := hYlt t ht
    have h6 : inner ℝ u (t - o) ^ 2 < S ^ 2 := sq_lt_sq' (hYgt t ht) (by linarith)
    have h7 : (L / 2) ^ 2 = L ^ 2 / 4 := by ring
    linarith
  have hXside : ∀ t ∈ T, L / 2 < Erdos99.det2 u (t - o) ∨ Erdos99.det2 u (t - o) < -(L / 2) :=
    fun t ht => lt_or_lt_neg_of_sq_lt (by linarith) (hXbig t ht)
  obtain ⟨t0, ht0⟩ := hT
  obtain ⟨t1, ht1, hn01⟩ := hpair t0 ht0
  have hsum : |Erdos99.det2 u (t0 - o) + Erdos99.det2 u (t1 - o)| ≤ 2 * ρ := by
    have h1 := abs_det2_le u ((t0 - o) + (t1 - o))
    rw [hu, one_mul] at h1
    have h2 : Erdos99.det2 u ((t0 - o) + (t1 - o)) = Erdos99.det2 u (t0 - o) + Erdos99.det2 u (t1 - o) := by
      simp only [Erdos99.det2, PiLp.add_apply]
      ring
    rw [h2] at h1
    exact h1.trans hn01
  obtain ⟨hsum1, hsum2⟩ := abs_le.1 hsum
  have hpos : ∃ v ∈ T, 0 < Erdos99.det2 u (v - o) := by
    rcases hXside t0 ht0 with h | h
    · exact ⟨t0, ht0, by linarith⟩
    · rcases hXside t1 ht1 with h' | h'
      · exact ⟨t1, ht1, by linarith⟩
      · exfalso
        linarith
  have hneg : ∃ w ∈ T, Erdos99.det2 u (w - o) < 0 := by
    rcases hXside t0 ht0 with h | h
    · rcases hXside t1 ht1 with h' | h'
      · exfalso
        linarith
      · exact ⟨t1, ht1, by linarith⟩
    · exact ⟨t0, ht0, by linarith⟩
  have hne : ∀ y ∈ T, Erdos99.det2 u (y - o) ≠ 0 := by
    intro y hy h0
    rcases hXside y hy with h | h
    · linarith
    · linarith
  obtain ⟨v, hv, w, hw, hvX, hwX, hbr⟩ := exists_bridge T (fun y : R2d => Erdos99.det2 u (y - o))
    (fun y : R2d => inner ℝ u (y - o)) hpos hneg hne
  have hvX' : 0 < Erdos99.det2 u (v - o) := hvX
  have hwX' : Erdos99.det2 u (w - o) < 0 := hwX
  have hbr' : ∀ y ∈ T, (Erdos99.det2 u (v - o) - Erdos99.det2 u (w - o)) * (inner ℝ u (y - o) - inner ℝ u (w - o)) -
      (inner ℝ u (v - o) - inner ℝ u (w - o)) * (Erdos99.det2 u (y - o) - Erdos99.det2 u (w - o)) ≤ 0 := hbr
  have hwv : w ≠ v := by
    intro h
    rw [h] at hwX'
    linarith
  have hlin : ∀ a b : R2d, Erdos99.det2 u (a - b) = Erdos99.det2 u (a - o) - Erdos99.det2 u (b - o) := by
    intro a b
    rw [show a - b = (a - o) - (b - o) by abel, Erdos99.det2_sub_right]
  have hlin' : ∀ a b : R2d, inner ℝ u (a - b) = inner ℝ u (a - o) - inner ℝ u (b - o) := by
    intro a b
    rw [show a - b = (a - o) - (b - o) by abel, inner_sub_right]
  have hdet : ∀ y ∈ T, 0 ≤ Erdos99.det2 (v - w) (y - w) := by
    intro y hy
    have h1 := hbr' y hy
    rw [det2_eq_frame hu (v - w) (y - w), hlin v w, hlin y w, hlin' v w, hlin' y w]
    linarith
  have hle := hedge w hw v hv hwv hdet
  have hvL : L / 2 < Erdos99.det2 u (v - o) := by
    rcases hXside v hv with h | h
    · exact h
    · linarith
  have hwL : Erdos99.det2 u (w - o) < -(L / 2) := by
    rcases hXside w hw with h | h
    · linarith
    · exact h
  have h7 : dist w v ^ 2 = Erdos99.det2 u (w - v) ^ 2 + inner ℝ u (w - v) ^ 2 := by
    rw [dist_eq_norm, norm_sq_eq_frame hu (w - v), inner_rot_eq_det2]
  have h8 : L ^ 2 < dist w v ^ 2 := by
    rw [h7, hlin w v]
    have hp := mul_pos (show 0 < Erdos99.det2 u (v - o) - Erdos99.det2 u (w - o) - L by linarith)
      (show 0 < Erdos99.det2 u (v - o) - Erdos99.det2 u (w - o) + L by linarith)
    nlinarith [sq_nonneg (inner ℝ u (w - v))]
  have h9 : dist w v ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ dist_nonneg hle 2
  linarith
theorem ball_subset_convexHull_of_support {T : Finset R2d} {o : R2d} {c : ℝ}
    (h : ∀ u : R2d, ‖u‖ = 1 → ∃ t ∈ T, c ≤ inner ℝ u (t - o)) :
    Metric.ball o c ⊆ convexHull ℝ (T : Set R2d) := by
  intro y hy
  by_contra hyT
  obtain ⟨f, c0, hfT, hfy⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (T : Set R2d))
    (T.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed hyT
  have hwf : ∀ x : R2d, inner ℝ ((InnerProductSpace.toDual ℝ R2d).symm f) x = f x :=
    fun x => InnerProductSpace.toDual_symm_apply
  have hneg : ∀ t ∈ T, inner ℝ ((InnerProductSpace.toDual ℝ R2d).symm f) (t - y) < 0 := by
    intro t ht
    rw [inner_sub_right, hwf, hwf]
    have := hfT t (subset_convexHull ℝ _ (Finset.mem_coe.2 ht))
    linarith
  generalize (InnerProductSpace.toDual ℝ R2d).symm f = w at hneg
  obtain ⟨e, he⟩ := exists_norm_eq R2d (zero_le_one (α := ℝ))
  by_cases hw0 : w = 0
  · obtain ⟨t, ht, -⟩ := h e he
    have h0 := hneg t ht
    rw [hw0, inner_zero_left] at h0
    exact lt_irrefl 0 h0
  · have hun : ‖‖w‖⁻¹ • w‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
    obtain ⟨t, ht, htc⟩ := h (‖w‖⁻¹ • w) hun
    have h1 : inner ℝ (‖w‖⁻¹ • w) (t - y) < 0 := by
      rw [real_inner_smul_left]
      exact mul_neg_of_pos_of_neg (inv_pos.2 (norm_pos_iff.2 hw0)) (hneg t ht)
    have h2 : inner ℝ (‖w‖⁻¹ • w) (y - o) ≤ ‖‖w‖⁻¹ • w‖ * ‖y - o‖ := real_inner_le_norm _ _
    rw [hun, one_mul, ← dist_eq_norm] at h2
    have h3 : inner ℝ (‖w‖⁻¹ • w) (t - o) =
        inner ℝ (‖w‖⁻¹ • w) (t - y) + inner ℝ (‖w‖⁻¹ • w) (y - o) := by
      rw [← inner_add_right, sub_add_sub_cancel]
    have h4 := Metric.mem_ball.1 hy
    linarith
theorem ball_subset_hull_diamPoints {A : Finset R2d} (hA : A.Nonempty) {L : ℝ}
    (hedge : ∀ v w : R2d, IsEdgeT A v w → dist v w ≤ L) (h1 : 2 * hullRho A ≤ L)
    (h2 : L / 2 ≤ Metric.diam (A : Set R2d) / 2 - hullRho A) :
    Metric.ball (hullCentre A)
      (Real.sqrt ((Metric.diam (A : Set R2d) / 2 - hullRho A) ^ 2 - L ^ 2 / 4) - 2 * hullRho A) ⊆
      convexHull ℝ (diamPoints A : Set R2d) := by
  apply ball_subset_convexHull_of_support
  intro u hu
  have hρ0 : 0 ≤ hullRho A := by
    unfold hullRho
    exact Real.sqrt_nonneg _
  obtain ⟨t0, ht0, w0, hw0, htw0⟩ := exists_dist_eq_diam A hA
  have hT : (diamPoints A).Nonempty := ⟨t0, (mem_diamPoints A t0).2 ⟨ht0, w0, hw0, htw0⟩⟩
  have hmid : ∀ t ∈ diamPoints A, ∃ t' ∈ diamPoints A, dist t t' = Metric.diam (A : Set R2d) ∧
      dist (midpoint ℝ t t') (hullCentre A) ≤ hullRho A := by
    intro t ht
    obtain ⟨htA, q, hq, htq⟩ := (mem_diamPoints A t).1 ht
    have hqt : dist q t = Metric.diam (A : Set R2d) := by
      rw [dist_comm]
      exact htq
    exact ⟨q, (mem_diamPoints A q).2 ⟨hq, t, htA, hqt⟩, htq, (s0b_hull htA hq htq).1⟩
  refine exists_support_ge hu hT hρ0 h1 h2 ?_ ?_ ?_
  · intro t ht
    obtain ⟨t', ht', -, hm⟩ := hmid t ht
    refine ⟨t', ht', ?_⟩
    have e : (t - hullCentre A) + (t' - hullCentre A) = (2 : ℝ) • (midpoint ℝ t t' - hullCentre A) := by
      rw [Erdos99.plane_ext_iff]
      constructor
      · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, midpoint_apply]
        ring
      · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, midpoint_apply]
        ring
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← dist_eq_norm]
    linarith
  · intro t ht
    obtain ⟨t', ht', htt', hm⟩ := hmid t ht
    have e3 : (1 / 2 : ℝ) • (t - t') = (t - hullCentre A) - (midpoint ℝ t t' - hullCentre A) := by
      rw [Erdos99.plane_ext_iff]
      constructor
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, midpoint_apply]
        ring
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, midpoint_apply]
        ring
    have h4 := norm_sub_le (t - hullCentre A) (midpoint ℝ t t' - hullCentre A)
    rw [← e3, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← dist_eq_norm,
      ← dist_eq_norm, ← dist_eq_norm, htt'] at h4
    linarith
  · intro a ha b hb hab hdet
    have hT' : IsEdgeT A a b := by
      unfold IsEdgeT
      exact ⟨ha, hb, hab, hdet⟩
    exact hedge a b hT'
theorem card_annulus_le {A Y : Finset R2d} (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y) (hYA : Y ⊆ A)
    {o : R2d} {R c : ℝ} (hc : Real.sqrt 3 / 3 ≤ c) (hcR : c ≤ R)
    (hout : ∀ y ∈ Y, dist y o ≤ R) (hin : ∀ y ∈ Y, c ≤ dist y o) :
    (Y.card : ℝ) * (Real.sqrt 3 / 2) + Real.pi * (c - Real.sqrt 3 / 3) ^ 2 ≤
      Real.pi * (R + Real.sqrt 3 / 3) ^ 2 := by
  have hr0 : (0 : ℝ) ≤ Real.sqrt 3 / 3 := by positivity
  have hBm : MeasurableSet (Metric.ball o (c - Real.sqrt 3 / 3)) := Metric.isOpen_ball.measurableSet
  have hcells : ∀ y ∈ Y, E99.DensityBound.voronoiCell A y ⊆
      Metric.closedBall o (R + Real.sqrt 3 / 3) \ Metric.ball o (c - Real.sqrt 3 / 3) := by
    intro y hy z hz
    have hzy := dist_lt_of_mem_voronoiCell hz
    have h1 := hout y hy
    have h2 := hin y hy
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall]
      have h3 := dist_triangle z y o
      linarith
    · rw [Metric.mem_ball, not_lt]
      have h3 := dist_triangle y z o
      rw [dist_comm y z] at h3
      linarith
  have hcount := card_mul_le_volume hsep hYA hcells
  have hsub : Metric.ball o (c - Real.sqrt 3 / 3) ⊆
      Metric.closedBall o (R + Real.sqrt 3 / 3) ∩ Metric.ball o (c - Real.sqrt 3 / 3) := by
    intro z hz
    refine ⟨?_, hz⟩
    rw [Metric.mem_closedBall]
    have h1 := Metric.mem_ball.1 hz
    linarith
  have hmono : MeasureTheory.volume (Metric.ball o (c - Real.sqrt 3 / 3)) ≤
      MeasureTheory.volume (Metric.closedBall o (R + Real.sqrt 3 / 3) ∩ Metric.ball o (c - Real.sqrt 3 / 3)) :=
    MeasureTheory.measure_mono hsub
  have htot : ENNReal.ofReal ((Y.card : ℝ) * (Real.sqrt 3 / 2)) +
      MeasureTheory.volume (Metric.ball o (c - Real.sqrt 3 / 3)) ≤
      MeasureTheory.volume (Metric.closedBall o (R + Real.sqrt 3 / 3)) := by
    have hadd := add_le_add hcount hmono
    rw [MeasureTheory.measure_sdiff_add_inter _ hBm] at hadd
    exact hadd
  rw [EuclideanSpace.volume_ball_fin_two, EuclideanSpace.volume_closedBall_fin_two] at htot
  have hc0 : (0 : ℝ) ≤ c - Real.sqrt 3 / 3 := by linarith
  have hR0 : (0 : ℝ) ≤ R + Real.sqrt 3 / 3 := by linarith
  have hN0 : (0 : ℝ) ≤ (Y.card : ℝ) * (Real.sqrt 3 / 2) := by positivity
  have hfin1 : ENNReal.ofReal (c - Real.sqrt 3 / 3) ^ 2 * ENNReal.ofReal Real.pi ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hfin2 : ENNReal.ofReal (R + Real.sqrt 3 / 3) ^ 2 * ENNReal.ofReal Real.pi ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono hfin2 htot
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hfin1, ENNReal.toReal_ofReal hN0] at hreal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hc0, ENNReal.toReal_ofReal hR0,
    ENNReal.toReal_ofReal Real.pi_pos.le] at hreal
  linarith
theorem caps_annulus_arith {N D R ρ ε κ : ℝ} (hD0 : 0 < D) (hρ0 : 0 ≤ ρ) (hε0 : 0 < ε) (hκ0 : 0 < κ)
    (hκ40 : 40 * κ ≤ 1 - ε ^ 2) (hρ : ρ ≤ κ * D) (hRge : D / 2 ≤ R) (hR : R ≤ D / 2 + κ * D)
    (h3 : Real.sqrt 3 / 3 ≤ κ * D) (h2 : ε * D / 2 ≤ D / 2 - ρ) :
    Real.sqrt 3 / 3 ≤ Real.sqrt ((D / 2 - ρ) ^ 2 - (ε * D) ^ 2 / 4) - 2 * ρ ∧
    Real.sqrt ((D / 2 - ρ) ^ 2 - (ε * D) ^ 2 / 4) - 2 * ρ ≤ R ∧
    (N * (Real.sqrt 3 / 2) +
        Real.pi * (Real.sqrt ((D / 2 - ρ) ^ 2 - (ε * D) ^ 2 / 4) - 2 * ρ - Real.sqrt 3 / 3) ^ 2 ≤
        Real.pi * (R + Real.sqrt 3 / 3) ^ 2 →
      N * (Real.sqrt 3 / 2) ≤ Real.pi * D ^ 2 * (ε ^ 2 / 4 + 10 * κ)) := by
  have hs0 : (0 : ℝ) < Real.sqrt 3 / 3 := by positivity
  have hκ1 : κ ≤ 1 := by nlinarith [sq_nonneg ε]
  have hεD : 0 ≤ ε * D / 2 := by positivity
  have hq : (ε * D / 2) ^ 2 ≤ (D / 2 - ρ) ^ 2 := pow_le_pow_left₀ hεD h2 2
  have hx : 0 ≤ (D / 2 - ρ) ^ 2 - (ε * D) ^ 2 / 4 := by
    have e : (ε * D / 2) ^ 2 = (ε * D) ^ 2 / 4 := by ring
    linarith
  have hS0 : 0 ≤ Real.sqrt ((D / 2 - ρ) ^ 2 - (ε * D) ^ 2 / 4) := Real.sqrt_nonneg _
  have hSsq : Real.sqrt ((D / 2 - ρ) ^ 2 - (ε * D) ^ 2 / 4) ^ 2 = (D / 2 - ρ) ^ 2 - (ε * D) ^ 2 / 4 :=
    Real.sq_sqrt hx
  generalize Real.sqrt ((D / 2 - ρ) ^ 2 - (ε * D) ^ 2 / 4) = S at hS0 hSsq ⊢
  have hDD : 0 < D * D := mul_pos hD0 hD0
  have p1 : D * ρ ≤ κ * (D * D) := by
    have h := mul_le_mul_of_nonneg_left hρ hD0.le
    linarith
  have p2 : 10 * κ * (D * D) ≤ (1 - ε ^ 2) / 4 * (D * D) := by
    have h := mul_le_mul_of_nonneg_right hκ40 hDD.le
    linarith
  have p3 : κ * κ * (D * D) ≤ κ * (D * D) := by
    have h := mul_le_mul_of_nonneg_right hκ1 (mul_nonneg hκ0.le hDD.le)
    linarith
  have hS1 : D * D / 4 - κ * (D * D) - ε ^ 2 * (D * D) / 4 ≤ S ^ 2 := by
    rw [hSsq]
    nlinarith [sq_nonneg ρ]
  have hb0 : 0 ≤ 2 * ρ + Real.sqrt 3 / 3 := by linarith
  have hb1 : 2 * ρ + Real.sqrt 3 / 3 ≤ 3 * κ * D := by linarith
  have hb2 : (2 * ρ + Real.sqrt 3 / 3) ^ 2 ≤ 9 * (κ * κ * (D * D)) := by
    have h := pow_le_pow_left₀ hb0 hb1 2
    have e : (3 * κ * D) ^ 2 = 9 * (κ * κ * (D * D)) := by ring
    linarith
  have hbS : 2 * ρ + Real.sqrt 3 / 3 ≤ S := by
    apply le_of_sq_le_sq' hS0
    linarith
  have hr0 : 0 ≤ D / 2 - ρ := by linarith
  have hSD : S ≤ D / 2 := by
    apply le_of_sq_le_sq' (by linarith)
    have h4 : (D / 2 - ρ) ^ 2 ≤ (D / 2) ^ 2 := pow_le_pow_left₀ hr0 (by linarith) 2
    rw [hSsq]
    nlinarith [sq_nonneg (ε * D)]
  refine ⟨by linarith, by linarith, fun hcnt => ?_⟩
  have q1 : (R + Real.sqrt 3 / 3) ^ 2 ≤ (D / 2 + 2 * κ * D) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have q2 : (D / 2 + 2 * κ * D) ^ 2 ≤ D * D / 4 + 6 * κ * (D * D) := by
    have e : (D / 2 + 2 * κ * D) ^ 2 = D * D / 4 + 2 * κ * (D * D) + 4 * (κ * κ * (D * D)) := by ring
    linarith
  have q3 : S * (2 * ρ + Real.sqrt 3 / 3) ≤ D / 2 * (3 * κ * D) := mul_le_mul hSD hb1 hb0 (by linarith)
  have q4 : S ^ 2 - 3 * κ * (D * D) ≤ (S - 2 * ρ - Real.sqrt 3 / 3) ^ 2 := by
    have e : (S - 2 * ρ - Real.sqrt 3 / 3) ^ 2 =
        S ^ 2 - 2 * (S * (2 * ρ + Real.sqrt 3 / 3)) + (2 * ρ + Real.sqrt 3 / 3) ^ 2 := by ring
    have e2 : D / 2 * (3 * κ * D) = 3 / 2 * κ * (D * D) := by ring
    nlinarith [sq_nonneg (2 * ρ + Real.sqrt 3 / 3)]
  have q5 : (R + Real.sqrt 3 / 3) ^ 2 - (S - 2 * ρ - Real.sqrt 3 / 3) ^ 2 ≤ D * D * (ε ^ 2 / 4 + 10 * κ) := by
    have e : D * D * (ε ^ 2 / 4 + 10 * κ) = ε ^ 2 * (D * D) / 4 + 10 * κ * (D * D) := by ring
    linarith
  have q6 := mul_le_mul_of_nonneg_left q5 Real.pi_pos.le
  have e6 : Real.pi * ((R + Real.sqrt 3 / 3) ^ 2 - (S - 2 * ρ - Real.sqrt 3 / 3) ^ 2) =
      Real.pi * (R + Real.sqrt 3 / 3) ^ 2 - Real.pi * (S - 2 * ρ - Real.sqrt 3 / 3) ^ 2 := by ring
  have e7 : Real.pi * (D * D * (ε ^ 2 / 4 + 10 * κ)) = Real.pi * D ^ 2 * (ε ^ 2 / 4 + 10 * κ) := by ring
  linarith
theorem capRattlers_card_mul_le {A : Finset R2d} (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y)
    (hA : A.Nonempty) {ε κ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hκ0 : 0 < κ) (hκε : 2 * κ ≤ ε)
    (hκ40 : 40 * κ ≤ 1 - ε ^ 2)
    (hedge : ∀ v w : R2d, IsEdgeT A v w → dist v w ≤ ε * Metric.diam (A : Set R2d))
    (hρ : hullRho A ≤ κ * Metric.diam (A : Set R2d))
    (hR : hullRadius A ≤ Metric.diam (A : Set R2d) / 2 + κ * Metric.diam (A : Set R2d))
    (h3 : Real.sqrt 3 / 3 ≤ κ * Metric.diam (A : Set R2d)) :
    ((capRattlers A).card : ℝ) * (Real.sqrt 3 / 2) ≤
      Real.pi * Metric.diam (A : Set R2d) ^ 2 * (ε ^ 2 / 4 + 10 * κ) := by
  have hs0 : (0 : ℝ) < Real.sqrt 3 / 3 := by positivity
  have hD0 : 0 < Metric.diam (A : Set R2d) := by
    by_contra hle
    have h0 := mul_nonpos_of_nonneg_of_nonpos hκ0.le (not_lt.1 hle)
    linarith
  have hρ0 : 0 ≤ hullRho A := by
    unfold hullRho
    exact Real.sqrt_nonneg _
  have hRge := hullRadius_ge hA
  have hε1' : 0 ≤ 1 - ε := sub_nonneg.2 hε1.le
  have hκ20 : 20 * κ ≤ 1 - ε := by
    nlinarith [mul_nonneg hε1' hε1']
  have h1 : 2 * hullRho A ≤ ε * Metric.diam (A : Set R2d) := by
    have h := mul_le_mul_of_nonneg_right hκε hD0.le
    linarith
  have h2 : ε * Metric.diam (A : Set R2d) / 2 ≤ Metric.diam (A : Set R2d) / 2 - hullRho A := by
    have h := mul_le_mul_of_nonneg_right (show ε / 2 + κ ≤ 1 / 2 by linarith) hD0.le
    linarith
  have hball := ball_subset_hull_diamPoints hA hedge h1 h2
  obtain ⟨hc1, hc2, hfin⟩ := caps_annulus_arith (N := ((capRattlers A).card : ℝ)) hD0 hρ0 hε0 hκ0 hκ40 hρ hRge
    hR h3 h2
  apply hfin
  obtain ⟨-, -, -, -, hsubA, hballA⟩ := hull_facts hA
  have hmem : ∀ y ∈ capRattlers A,
      y ∈ rattlers A ∧ y ∉ interior (convexHull ℝ (diamPoints A : Set R2d)) := by
    intro y hy
    unfold capRattlers at hy
    exact Finset.mem_filter.1 hy
  have hYA : capRattlers A ⊆ A := fun y hy => ((mem_rattlers A y).1 (hmem y hy).1).1
  refine card_annulus_le (o := hullCentre A) hsep hYA hc1 hc2 (fun y hy => ?_) (fun y hy => ?_)
  · exact Metric.mem_closedBall.1 (hballA (hsubA (Finset.mem_coe.2 (hYA hy))))
  · by_contra hlt
    have hyI : y ∈ interior (convexHull ℝ (diamPoints A : Set R2d)) :=
      interior_maximal hball Metric.isOpen_ball (Metric.mem_ball.2 (not_le.1 hlt))
    exact (hmem y hy).2 hyI
theorem rho_radius_le {D R κ : ℝ} (hD1 : 1 ≤ D) (hκ0 : 0 < κ) (hD4 : (2 / κ) ^ 4 ≤ D) (hRge : D / 2 ≤ R)
    (hM : R - D / 2 ≤ Real.sqrt (2 * D / Real.sqrt 3)) :
    Real.sqrt ((R - D / 2) * (R + D / 2)) ≤ κ * D ∧ R ≤ D / 2 + κ * D ∧ Real.sqrt 3 / 3 ≤ κ * D := by
  have hD0 : 0 ≤ D := by linarith
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = Real.sqrt (Real.sqrt D) := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := by
    rw [hv]
    exact Real.sqrt_nonneg _
  have hv2 : v ^ 2 = Real.sqrt D := by
    rw [hv]
    exact Real.sq_sqrt (Real.sqrt_nonneg D)
  have hv4 : v ^ 4 = D := by
    have e : v ^ 4 = (v ^ 2) ^ 2 := by ring
    rw [e, hv2, Real.sq_sqrt hD0]
  have hsD : 1 ≤ Real.sqrt D := by
    have h := Real.sqrt_le_sqrt hD1
    rwa [Real.sqrt_one] at h
  have hv1 : 1 ≤ v := by
    have h := Real.sqrt_le_sqrt hsD
    rw [Real.sqrt_one] at h
    rw [hv]
    exact h
  have hv2' : 1 ≤ v ^ 2 := one_le_pow₀ hv1
  have hv3 : 1 ≤ v ^ 3 := one_le_pow₀ hv1
  have hv23 : v ^ 2 ≤ v ^ 3 := by
    have h := mul_le_mul_of_nonneg_left hv1 (sq_nonneg v)
    have e : v ^ 2 * v = v ^ 3 := by ring
    linarith
  have hv24 : v ^ 2 ≤ v ^ 4 := by
    have h := mul_le_mul_of_nonneg_left hv2' (sq_nonneg v)
    have e : v ^ 2 * v ^ 2 = v ^ 4 := by ring
    linarith
  have hκv : 2 / κ ≤ v := by
    refine (pow_le_pow_iff_left₀ (by positivity) hv0 (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
    rw [hv4]
    exact hD4
  have hκv' : 2 ≤ v * κ := (div_le_iff₀ hκ0).1 hκv
  have hκD : 2 * v ^ 3 ≤ κ * D := by
    have h := mul_le_mul_of_nonneg_right hκv' (pow_nonneg hv0 3)
    have e : v * κ * v ^ 3 = κ * v ^ 4 := by ring
    rw [e, hv4] at h
    exact h
  have hs1 : 1 ≤ Real.sqrt 3 := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 3 by norm_num)
    rwa [Real.sqrt_one] at h
  have hs3 : Real.sqrt 3 ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hM2 : Real.sqrt (2 * D / Real.sqrt 3) ≤ 3 / 2 * v ^ 2 := by
    have e : (3 / 2 * v ^ 2) ^ 2 = 9 / 4 * D := by
      rw [← hv4]
      ring
    have h1 : 2 * D / Real.sqrt 3 ≤ 2 * D := div_le_self (by linarith) hs1
    have h := Real.sqrt_le_sqrt (show 2 * D / Real.sqrt 3 ≤ (3 / 2 * v ^ 2) ^ 2 by rw [e]; linarith)
    rwa [Real.sqrt_sq (by positivity)] at h
  have hm0 : 0 ≤ R - D / 2 := by linarith
  have hm1 : R - D / 2 ≤ 3 / 2 * v ^ 2 := hM.trans hM2
  have hκD0 : 0 ≤ κ * D := mul_nonneg hκ0.le hD0
  refine ⟨?_, by linarith, by linarith⟩
  have hp1 : R + D / 2 ≤ 5 / 2 * v ^ 4 := by linarith
  have hprod : (R - D / 2) * (R + D / 2) ≤ 3 / 2 * v ^ 2 * (5 / 2 * v ^ 4) :=
    mul_le_mul hm1 hp1 (by linarith) (by positivity)
  have h4 : 3 / 2 * v ^ 2 * (5 / 2 * v ^ 4) ≤ (2 * v ^ 3) ^ 2 := by
    have e1 : 3 / 2 * v ^ 2 * (5 / 2 * v ^ 4) = 15 / 4 * v ^ 6 := by ring
    have e2 : (2 * v ^ 3) ^ 2 = 4 * v ^ 6 := by ring
    have h6 : 0 ≤ v ^ 6 := pow_nonneg hv0 6
    linarith
  have h5 : (2 * v ^ 3) ^ 2 ≤ (κ * D) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg hv0 3)) hκD 2
  exact Real.sqrt_le_iff.2 ⟨hκD0, by linarith⟩
theorem pi_mul_sq_le_of_diamUpper {D n : ℝ} (hn0 : 0 ≤ n) (hD2 : 2 * (Real.sqrt 3 / 3) ≤ D)
    (hD : D ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) + 2 / Real.sqrt 3) :
    Real.pi * (D - 2 * (Real.sqrt 3 / 3)) ^ 2 ≤ 2 * Real.sqrt 3 * n := by
  have hs0 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h2s : 2 / Real.sqrt 3 = 2 * (Real.sqrt 3 / 3) := by
    rw [div_eq_iff hs0.ne']
    nlinarith
  rw [h2s] at hD
  have hnn : 0 ≤ 2 * Real.sqrt 3 * n / Real.pi :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs0.le) hn0) Real.pi_pos.le
  have hSsq := Real.mul_self_sqrt hnn
  have hDS : D - 2 * (Real.sqrt 3 / 3) ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) := by linarith
  have hsq := mul_self_le_mul_self (by linarith) hDS
  have hSsq' : Real.pi * (2 * Real.sqrt 3 * n / Real.pi) = 2 * Real.sqrt 3 * n := by
    field_simp
  calc Real.pi * (D - 2 * (Real.sqrt 3 / 3)) ^ 2
      = Real.pi * ((D - 2 * (Real.sqrt 3 / 3)) * (D - 2 * (Real.sqrt 3 / 3))) := by ring
    _ ≤ Real.pi * (Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) * Real.sqrt (2 * Real.sqrt 3 * n / Real.pi)) :=
        mul_le_mul_of_nonneg_left hsq Real.pi_pos.le
    _ = 2 * Real.sqrt 3 * n := by rw [hSsq, hSsq']
theorem caps_final_arith {N n D ε θ κ : ℝ}
    (hN : N * (Real.sqrt 3 / 2) ≤ Real.pi * D ^ 2 * (ε ^ 2 / 4 + 10 * κ)) (hD0 : 0 < D)
    (hn : Real.pi * (D - 2 * (Real.sqrt 3 / 3)) ^ 2 ≤ 2 * Real.sqrt 3 * n)
    (h3 : Real.sqrt 3 / 3 ≤ κ * D) (hκ0 : 0 < κ) (hκθ : κ * (44 + 4 * θ) ≤ θ) (hε : ε ^ 2 ≤ 1) (hθ : 0 < θ) :
    N ≤ (ε ^ 2 + θ) * n := by
  have hs0 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hpi := Real.pi_pos
  have hDD : 0 < D * D := mul_pos hD0 hD0
  have a1 : Real.sqrt 3 / 3 * D ≤ κ * D * D := mul_le_mul_of_nonneg_right h3 hD0.le
  have a2 : Real.pi * (Real.sqrt 3 / 3 * D) ≤ Real.pi * (κ * D * D) := mul_le_mul_of_nonneg_left a1 hpi.le
  have a3 : 0 ≤ Real.pi * (Real.sqrt 3 / 3) ^ 2 := by positivity
  have e2 : Real.pi * (D * D) * (1 - 4 * κ) ≤ 2 * Real.sqrt 3 * n := by
    have e : Real.pi * (D - 2 * (Real.sqrt 3 / 3)) ^ 2 =
        Real.pi * (D * D) - 4 * (Real.pi * (Real.sqrt 3 / 3 * D)) + 4 * (Real.pi * (Real.sqrt 3 / 3) ^ 2) := by
      ring
    have e' : Real.pi * (D * D) * (1 - 4 * κ) = Real.pi * (D * D) - 4 * (Real.pi * (κ * D * D)) := by ring
    linarith
  have a4 : ε ^ 2 + 40 * κ ≤ (ε ^ 2 + θ) * (1 - 4 * κ) := by
    have e : (ε ^ 2 + θ) * (1 - 4 * κ) - (ε ^ 2 + 40 * κ) = (θ - κ * (44 + 4 * θ)) + 4 * (κ * (1 - ε ^ 2)) := by
      ring
    have h0 : 0 ≤ κ * (1 - ε ^ 2) := mul_nonneg hκ0.le (sub_nonneg.2 hε)
    linarith
  have a5 : Real.pi * (D * D) * (ε ^ 2 + 40 * κ) ≤ Real.pi * (D * D) * ((ε ^ 2 + θ) * (1 - 4 * κ)) :=
    mul_le_mul_of_nonneg_left a4 (mul_nonneg hpi.le hDD.le)
  have a6 : (ε ^ 2 + θ) * (Real.pi * (D * D) * (1 - 4 * κ)) ≤ (ε ^ 2 + θ) * (2 * Real.sqrt 3 * n) :=
    mul_le_mul_of_nonneg_left e2 (by positivity)
  have key : 2 * Real.sqrt 3 * N ≤ 2 * Real.sqrt 3 * ((ε ^ 2 + θ) * n) := by
    have e1 : 2 * Real.sqrt 3 * N = 4 * (N * (Real.sqrt 3 / 2)) := by ring
    have e3 : 4 * (Real.pi * D ^ 2 * (ε ^ 2 / 4 + 10 * κ)) = Real.pi * (D * D) * (ε ^ 2 + 40 * κ) := by ring
    have e4 : Real.pi * (D * D) * ((ε ^ 2 + θ) * (1 - 4 * κ)) =
        (ε ^ 2 + θ) * (Real.pi * (D * D) * (1 - 4 * κ)) := by ring
    have e5 : (ε ^ 2 + θ) * (2 * Real.sqrt 3 * n) = 2 * Real.sqrt 3 * ((ε ^ 2 + θ) * n) := by ring
    linarith
  exact le_of_mul_le_mul_left key (by positivity)
theorem capRattlers_card_le_sq (hBon : Bonnesen) {ε θ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hθ : 0 < θ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset R2d, IsLexMinimalOptimum n A →
      (∀ v w : R2d, IsEdgeT A v w → dist v w ≤ ε * Metric.diam (A : Set R2d)) →
      ((capRattlers A).card : ℝ) ≤ (ε ^ 2 + θ) * (n : ℝ) := by
  have hε2 : ε ^ 2 < 1 := by nlinarith
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = min (min (θ / (44 + 4 * θ)) ((1 - ε ^ 2) / 40)) (ε / 2) := ⟨_, rfl⟩
  have h44 : (0 : ℝ) < 44 + 4 * θ := by linarith
  have hκ0 : 0 < κ := by
    rw [hκdef]
    exact lt_min (lt_min (div_pos hθ h44) (div_pos (by linarith) (by norm_num))) (by linarith)
  have hκ1 : κ ≤ θ / (44 + 4 * θ) := by
    rw [hκdef]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hκ2 : κ ≤ (1 - ε ^ 2) / 40 := by
    rw [hκdef]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hκ3 : κ ≤ ε / 2 := by
    rw [hκdef]
    exact min_le_right _ _
  have hκθ : κ * (44 + 4 * θ) ≤ θ := by
    calc κ * (44 + 4 * θ) ≤ θ / (44 + 4 * θ) * (44 + 4 * θ) := mul_le_mul_of_nonneg_right hκ1 h44.le
      _ = θ := div_mul_cancel₀ θ h44.ne'
  have hκε : 2 * κ ≤ ε := by linarith
  have hκ40 : 40 * κ ≤ 1 - ε ^ 2 := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = max 2 ((2 / κ) ^ 4) := ⟨_, rfl⟩
  have hm2 : 2 ≤ m := by
    rw [hm]
    exact le_max_left _ _
  have hm4 : (2 / κ) ^ 4 ≤ m := by
    rw [hm]
    exact le_max_right _ _
  refine ⟨Nat.ceil (9 * m ^ 2) + 2, fun n hn A h hedge => ?_⟩
  have hopt : IsOptimal n A := h.1.1
  have hsep := hopt.sep
  have hcard : A.card = n := hopt.1
  have hD1 : 1 ≤ Metric.diam (A : Set R2d) := one_le_diam A hopt.2.1
  have hA : A.Nonempty := nonempty_of_diam_pos (by linarith)
  have hn9 : (A.card : ℝ) ≤ 9 * Metric.diam (A : Set R2d) ^ 2 := card_le_nine_diam_sq A hsep hD1
  rw [hcard] at hn9
  have hceil : 9 * m ^ 2 ≤ (n : ℝ) := by
    have h1 : 9 * m ^ 2 ≤ ((Nat.ceil (9 * m ^ 2) : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (9 * m ^ 2) : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 ((Nat.le_add_right _ 2).trans hn)
    linarith
  have hDm : m ≤ Metric.diam (A : Set R2d) := le_of_sq_le_sq' (by linarith) (by linarith)
  have hD2 : 2 ≤ Metric.diam (A : Set R2d) := hm2.trans hDm
  have hD4 : (2 / κ) ^ 4 ≤ Metric.diam (A : Set R2d) := hm4.trans hDm
  have hM := hopt.s0a_hull_bon hBon hD2
  obtain ⟨hρκ, hRκ, h3κ⟩ := rho_radius_le hD1 hκ0 hD4 (hullRadius_ge hA) hM
  have hρκ' : hullRho A ≤ κ * Metric.diam (A : Set R2d) := hρκ
  have hcnt := capRattlers_card_mul_le hsep hA hε0 hε1 hκ0 hκε hκ40 hedge hρκ' hRκ h3κ
  have hDU : Metric.diam (A : Set R2d) ≤
      Real.sqrt (2 * Real.sqrt 3 * (A.card : ℝ) / Real.pi) + 2 / Real.sqrt 3 := diamUpper n A hopt
  rw [hcard] at hDU
  have hs3 : Real.sqrt 3 ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hn' := pi_mul_sq_le_of_diamUpper (Nat.cast_nonneg n) (by linarith) hDU
  exact caps_final_arith hcnt (by linarith) hn' h3κ hκ0 hκθ hε2.le hθ
theorem c5aCaps_of_bonnesen (hBon : Bonnesen) : C5aCaps := by
  intro ε hε0 hε1 θ hθ
  obtain ⟨N, hN⟩ := capRattlers_card_le_sq hBon hε0 hε1 hθ
  refine ⟨N, fun n hn A h hedge => ?_⟩
  have h1 := hN n hn A h hedge
  have hx : 0 < 1 - ε ^ 2 := by nlinarith
  have hsq0 : 0 < Real.sqrt (1 - ε ^ 2) := Real.sqrt_pos.2 hx
  have hsq1 : Real.sqrt (1 - ε ^ 2) ≤ 1 := Real.sqrt_le_iff.2 ⟨zero_le_one, by nlinarith [sq_nonneg ε]⟩
  have htan : ε ≤ Real.tan (Real.arcsin ε) := by
    rw [Real.tan_arcsin, le_div_iff₀ hsq0]
    have h2 := mul_le_mul_of_nonneg_left hsq1 hε0.le
    linarith
  have hmul : ε ^ 2 ≤ ε * Real.tan (Real.arcsin ε) := by
    have h2 := mul_le_mul_of_nonneg_left htan hε0.le
    have e : ε * ε = ε ^ 2 := by ring
    linarith
  calc ((capRattlers A).card : ℝ) ≤ (ε ^ 2 + θ) * (n : ℝ) := h1
    _ ≤ (ε * Real.tan (Real.arcsin ε) + θ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
theorem k5Outer_of_bonnesen_b42 (hBon : Bonnesen) (hB42 : B42Pockets) : K5Outer :=
  k5Outer_of_b42 hBon (c5aCaps_of_bonnesen hBon) hB42
end Erdos99Lean
end

section -- E99Hoop.SecOne.CellFace
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc det2_pos_of_isSide IsLexMinimalOptimum IsNormalForm core
  diamPoints IsEdgeT primeEdges primeFaces leftFace IsLeftFace)
namespace E99Hoop.SecOne
theorem coe_cVerts (X : Finset R2d) : (Erdos99.cVerts X : Set ℂ) = Erdos99.toC '' (X : Set R2d) := by
  unfold Erdos99.cVerts
  rw [Finset.coe_image]
theorem cInterior_eq (X : Finset R2d) :
    Erdos99.cInterior X = interior (convexHull ℝ (Erdos99.cVerts X : Set ℂ)) := by
  unfold Erdos99.cInterior
  rw [coe_cVerts]
theorem isCSide_cVerts {X : Finset R2d} {a b : R2d} :
    Erdos99.IsCSide (Erdos99.cVerts X) (Erdos99.toC a) (Erdos99.toC b) ↔ IsSide X a b := by
  unfold Erdos99.IsCSide IsSide
  rw [Erdos99.mem_cVerts, Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  have hne : Erdos99.toC a ≠ Erdos99.toC b ↔ a ≠ b := Erdos99.toC.injective.ne_iff
  rw [hne]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hab => ?_
  have hn : 0 < Complex.normSq (Erdos99.toC b - Erdos99.toC a) :=
    Complex.normSq_pos.2 (sub_ne_zero.2 (hne.2 hab).symm)
  constructor
  · intro h c hc
    have h1 := h (Erdos99.toC c) (by rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply]; exact hc)
    rw [Erdos99.im_wc_toC] at h1
    have h2 := mul_nonneg h1 hn.le
    rwa [div_mul_cancel₀ _ hn.ne'] at h2
  · intro h c hc
    rw [Erdos99.mem_cVerts] at hc
    have h1 := h _ hc
    rw [← Erdos99.toC.apply_symm_apply c, Erdos99.im_wc_toC]
    exact div_nonneg h1 hn.le
theorem inConvexPosition_iff {X : Finset R2d} : InConvexPosition X ↔
    ∀ s ∈ Erdos99.cVerts X, s ∈ Set.extremePoints ℝ (convexHull ℝ (Erdos99.cVerts X : Set ℂ)) := by
  have e : Erdos99.toC '' convexHull ℝ (X : Set R2d) = convexHull ℝ (Erdos99.toC '' (X : Set R2d)) :=
    LinearMap.image_convexHull Erdos99.toC.toLinearEquiv.toLinearMap _
  have key : ∀ x : R2d, Erdos99.toC x ∈ Set.extremePoints ℝ (convexHull ℝ (Erdos99.cVerts X : Set ℂ)) ↔
      x ∈ Set.extremePoints ℝ (convexHull ℝ (X : Set R2d)) := by
    intro x
    rw [coe_cVerts, ← e, ← image_extremePoints]
    exact Erdos99.toC.injective.mem_set_image
  constructor
  · intro h s hs
    rw [Erdos99.mem_cVerts] at hs
    rw [← Erdos99.toC.apply_symm_apply s]
    exact (key _).2 (h _ hs)
  · intro h x hx
    exact (key x).1 (h _ (by rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply]; exact hx))
theorem interior_nonempty {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) :
    (interior (convexHull ℝ (Erdos99.cVerts X : Set ℂ))).Nonempty := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < X.card)
  have hs := isSide_polySucc hX h3 ha
  obtain ⟨c, hc, hca, hcb⟩ : ∃ c ∈ X, c ≠ a ∧ c ≠ polySucc X a := by
    by_contra hno
    push Not at hno
    have hsub : X ⊆ {a, polySucc X a} := by
      intro c hc
      by_cases h : c = a
      · rw [h]
        exact Finset.mem_insert_self _ _
      · rw [hno c hc h]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have h1 := Finset.card_le_card hsub
    have h2 : ({a, polySucc X a} : Finset R2d).card ≤ 2 := Finset.card_le_two
    omega
  have hd := det2_pos_of_isSide hX hs hc hca hcb
  have hab : Erdos99.toC a ≠ Erdos99.toC (polySucc X a) := Erdos99.toC.injective.ne hs.2.2.1
  have hn : 0 < Complex.normSq (Erdos99.toC (polySucc X a) - Erdos99.toC a) :=
    Complex.normSq_pos.2 (sub_ne_zero.2 hab.symm)
  have him : (EstablishedExternalResults.wc (Erdos99.toC a) (Erdos99.toC (polySucc X a)) (Erdos99.toC c)).im ≠ 0 := by
    rw [Erdos99.im_wc_toC]
    exact (div_pos hd hn).ne'
  have hm : ∀ x ∈ X, Erdos99.toC x ∈ (Erdos99.cVerts X : Set ℂ) := by
    intro x hx
    rw [coe_cVerts]
    exact ⟨x, hx, rfl⟩
  exact Erdos99Lean.interior_convexHull_nonempty_of_not_collinear
    (Erdos99Lean.not_collinear_of_wc_im_ne (hm a ha) (hm _ hs.2.1) (hm c hc) hab him)
section Lex
variable {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
include h
theorem lex_sep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q := h.1.1.2.1.1
theorem lex_sepCore : Erdos99.IsSeparated (core A) :=
  Erdos99Lean.isSeparated_of_subset (lex_sep h) (Erdos99Lean.core_subset A)
theorem lex_triCore : ¬ Erdos99.HasUnitTriangle (core A) :=
  Erdos99Lean.not_hasUnitTriangle_of_subset h.1.2.1 (Erdos99Lean.core_subset A)
theorem lex_plane : EstablishedExternalResults.IsPlaneGraph (Erdos99.cVerts (core A)) (primeEdges A) :=
  h.isNormalForm.primeEdges_isPlaneGraph (lex_sep h)
theorem lex_diam_core : diamPoints A ⊆ core A := Erdos99Lean.diamPoints_subset_core n A h
theorem inConvexPosition_diamPoints : InConvexPosition (diamPoints A) := by
  intro t ht
  have h1 := Erdos99Lean.diamPoint_extreme_core A t (lex_diam_core h ht) ht
  rwa [h.isNormalForm.convexHull_core_eq (lex_diam_core h)] at h1
omit h in
theorem isSide_diamPoints_iff {v w : R2d} : IsSide (diamPoints A) v w ↔ IsEdgeT A v w := Iff.rfl
omit h in
theorem ccwSides_diamPoints : ccwSides (diamPoints A) = Erdos99Lean.edgesT A := rfl
theorem isHull_iff {v w : R2d} : Erdos99.IsCcwHullSide (core A) v w ↔ IsEdgeT A v w :=
  h.isCcwHullSide_core_iff_edgeT v w
theorem hull_cVerts_eq : convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ) =
    convexHull ℝ (Erdos99.cVerts (diamPoints A) : Set ℂ) := by
  ext z
  rw [← Erdos99.toC.apply_symm_apply z, Erdos99Lean.toC_mem_convexHull_iff, Erdos99Lean.toC_mem_convexHull_iff,
    h.isNormalForm.convexHull_core_eq (lex_diam_core h)]
theorem mk_mem_primeEdges {a b : R2d} : s(Erdos99.toC a, Erdos99.toC b) ∈ primeEdges A ↔
    (a ∈ core A ∧ b ∈ core A ∧ dist a b = 1) ∨ IsEdgeT A a b ∨ IsEdgeT A b a := by
  rw [Erdos99Lean.mem_primeEdges]
  constructor
  · rintro (⟨p, hp, q, hq, hd, he⟩ | ⟨v, w, hs, he⟩)
    · left
      rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Erdos99.toC.injective h1, Erdos99.toC.injective h2]
        exact ⟨hp, hq, hd⟩
      · rw [Erdos99.toC.injective h1, Erdos99.toC.injective h2]
        exact ⟨hq, hp, by rw [dist_comm]; exact hd⟩
    · right
      rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Erdos99.toC.injective h1, Erdos99.toC.injective h2]
        exact Or.inl ((isHull_iff h).1 hs)
      · rw [Erdos99.toC.injective h1, Erdos99.toC.injective h2]
        exact Or.inr ((isHull_iff h).1 hs)
  · rintro (⟨ha, hb, hd⟩ | hs | hs)
    · exact Or.inl ⟨a, ha, b, hb, hd, rfl⟩
    · exact Or.inr ⟨a, b, (isHull_iff h).2 hs, rfl⟩
    · exact Or.inr ⟨b, a, (isHull_iff h).2 hs, Sym2.eq_swap⟩
theorem mem_core_of_primeEdge {a b : R2d} (he : s(Erdos99.toC a, Erdos99.toC b) ∈ primeEdges A) :
    a ∈ core A ∧ b ∈ core A := by
  rcases (mk_mem_primeEdges h).1 he with h1 | h1 | h1
  · exact ⟨h1.1, h1.2.1⟩
  · exact ⟨lex_diam_core h h1.1, lex_diam_core h h1.2.1⟩
  · exact ⟨lex_diam_core h h1.2.1, lex_diam_core h h1.1⟩
theorem face_subset_interior {f : Set ℂ} (hf : f ∈ primeFaces A) {y : ℂ} (hy : y ∈ f)
    (hyK : y ∈ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ))) :
    f ⊆ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) := by
  have hfD := Erdos99Lean.face_subset_compl' hf
  have hKc : IsCompact (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) :=
    (Erdos99.cVerts (core A)).finite_toSet.isCompact_convexHull ℝ
  have hsplit : f ⊆ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) ∪
      (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ))ᶜ := by
    intro q hq
    by_cases hqK : q ∈ convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)
    · left
      by_contra hqi
      exact hfD hq (h.isNormalForm.mem_primeDrawing_of_frontier ⟨y, hyK⟩ hqK hqi)
    · exact Or.inr hqK
  have hfpre : IsPreconnected f := by
    obtain ⟨x, -, hx⟩ := EstablishedExternalResults.mem_faces_iff.1 hf
    rw [hx]
    exact isPreconnected_connectedComponentIn
  exact hfpre.subset_left_of_subset_union isOpen_interior hKc.isClosed.isOpen_compl
    (Set.disjoint_left.2 (fun x hx hxc => hxc (interior_subset hx))) hsplit ⟨y, hy, hyK⟩
variable (hn : 3 ≤ n)
include hn
theorem three_le_diam : 3 ≤ (diamPoints A).card := h.three_le_card_diamPoints hn
theorem hull_interior_nonempty : (interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ))).Nonempty := by
  rw [hull_cVerts_eq h]
  exact interior_nonempty (inConvexPosition_diamPoints h) (three_le_diam h hn)
theorem mem_interior_of_not_edgeT {a b : R2d} (ha : a ∈ core A) (hb : b ∈ core A) (hd : dist a b = 1)
    (h1 : ¬ IsEdgeT A a b) (h2 : ¬ IsEdgeT A b a) {z : ℂ} (hz : z ∈ openSegment ℝ (Erdos99.toC a) (Erdos99.toC b)) :
    z ∈ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) := by
  have hTC := lex_diam_core h
  set x := Erdos99.toC.symm z with hx
  have hzx : z = Erdos99.toC x := (Erdos99.toC.apply_symm_apply z).symm
  have hxo : x ∈ openSegment ℝ a b := Erdos99Lean.mem_openSegment_toC.1 hz
  have hxs : x ∈ segment ℝ a b := openSegment_subset_segment ℝ a b hxo
  have hK := h.isNormalForm.convexHull_core_eq hTC
  have hxK : x ∈ convexHull ℝ (diamPoints A : Set R2d) := by
    rw [← hK]
    exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (Finset.mem_coe.2 ha))
      (subset_convexHull ℝ _ (Finset.mem_coe.2 hb)) hxs
  rw [hzx, Erdos99Lean.toC_mem_interior_hull_iff h.isNormalForm hTC]
  by_contra hni
  have hfr : x ∈ frontier (convexHull ℝ (diamPoints A : Set R2d)) := ⟨subset_closure hxK, hni⟩
  obtain ⟨v, hv, hxv⟩ := Erdos99Lean.frontier_subset_sides (inConvexPosition_diamPoints h) (three_le_diam h hn) hfr
  have hs : IsEdgeT A v (polySucc (diamPoints A) v) :=
    isSide_polySucc (inConvexPosition_diamPoints h) (three_le_diam h hn) hv
  have hab : a ≠ b := by
    intro hab
    rw [hab, dist_self] at hd
    exact zero_ne_one hd
  have hnot : ∀ t ∈ diamPoints A, x ≠ t := by
    intro t ht hxt
    have hext := Erdos99Lean.diamPoint_extreme_core A t (hTC ht) ht
    have h3 := (mem_extremePoints.1 hext).2 a (subset_convexHull ℝ _ (Finset.mem_coe.2 ha)) b
      (subset_convexHull ℝ _ (Finset.mem_coe.2 hb)) (hxt ▸ hxo)
    exact hab (h3.1.trans h3.2.symm)
  have hxo' : x ∈ openSegment ℝ v (polySucc (diamPoints A) v) := by
    rw [← insert_endpoints_openSegment] at hxv
    rcases Set.mem_insert_iff.1 hxv with h3 | h3
    · exact absurd h3 (hnot _ hs.1)
    · rcases Set.mem_insert_iff.1 h3 with h4 | h4
      · exact absurd h4 (hnot _ hs.2.1)
      · exact h4
  have he := h.isNormalForm.eq_of_unit_segment_meets_openSegment ((isHull_iff h).2 hs)
    (Erdos99Lean.core_subset A ha) (Erdos99Lean.core_subset A hb) hd hxs hxo'
  rcases Sym2.eq_iff.1 he with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact h1 (by rw [e1, e2]; exact hs)
  · exact h2 (by rw [e1, e2]; exact hs)
theorem leftFace_subset_interior {a b : R2d} (he : s(Erdos99.toC a, Erdos99.toC b) ∈ primeEdges A)
    (hba : ¬ IsEdgeT A b a) :
    leftFace (Erdos99.cVerts (core A)) (primeEdges A) (Erdos99.toC a) (Erdos99.toC b) ⊆
      interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) := by
  have hP := lex_plane h
  have hab : Erdos99.toC a ≠ Erdos99.toC b := Erdos99Lean.ne_of_mem_edges hP he
  obtain ⟨hf, z, hz, ρ, hρ, hleft⟩ := Erdos99Lean.isLeftFace_leftFace hP he
  by_cases hs : IsEdgeT A a b
  ·
    obtain ⟨c, hc⟩ := hull_interior_nonempty h hn
    have hcs : Erdos99.IsCSide (Erdos99.cVerts (diamPoints A)) (Erdos99.toC a) (Erdos99.toC b) := isCSide_cVerts.2 hs
    have hcl : 0 < (EstablishedExternalResults.wc (Erdos99.toC a) (Erdos99.toC b) c).im := by
      refine Erdos99.side_pos hcs ?_
      rw [← hull_cVerts_eq h]
      exact hc
    have hzK : z ∈ convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ) := by
      rw [hull_cVerts_eq h]
      exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (Finset.mem_coe.2 hcs.1))
        (subset_convexHull ℝ _ (Finset.mem_coe.2 hcs.2.1)) (openSegment_subset_segment ℝ _ _ hz)
    have hz0 : (EstablishedExternalResults.wc (Erdos99.toC a) (Erdos99.toC b) z).im = 0 :=
      (Erdos99.mem_openSegment_wc hab hz).1
    have hcont : Filter.Tendsto (fun t : ℝ => z + t • (c - z)) (nhdsWithin 0 (Set.Ioi 0)) (nhds z) := by
      have h1 : Continuous (fun t : ℝ => z + t • (c - z)) := by fun_prop
      have h2 := h1.tendsto 0
      rw [zero_smul, add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have hev := (hcont.eventually (Metric.ball_mem_nhds z hρ)).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨t, htb, ht0, ht1⟩ := hev.exists
    have hyo : z + t • (c - z) ∈ openSegment ℝ z c := by
      refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
      rw [sub_smul, one_smul, smul_sub]
      abel
    refine face_subset_interior h hf (hleft _ htb ?_)
      ((convex_convexHull ℝ _).openSegment_self_interior_subset_interior hzK hc hyo)
    have hw := EstablishedExternalResults.wc_combo z c (1 - t) t (by ring) (a := Erdos99.toC a) (b := Erdos99.toC b)
    have hy : z + t • (c - z) = (1 - t) • z + t • c := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    change 0 < (EstablishedExternalResults.wc (Erdos99.toC a) (Erdos99.toC b) (z + t • (c - z))).im
    rw [hy, hw, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, hz0, mul_zero, zero_add]
    exact mul_pos ht0 hcl
  · obtain ⟨ha, hb, hd⟩ : a ∈ core A ∧ b ∈ core A ∧ dist a b = 1 := by
      rcases (mk_mem_primeEdges h).1 he with h1 | h1 | h1
      · exact h1
      · exact absurd h1 hs
      · exact absurd h1 hba
    have hzi := mem_interior_of_not_edgeT h hn ha hb hd hs hba hz
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hzi
    obtain ⟨y, hy, hyl⟩ := Erdos99Lean.exists_left_point hab hz (lt_min hρ hr)
    exact face_subset_interior h hf (hleft y (Metric.ball_subset_ball (min_le_left _ _) hy) hyl)
      (hball (Metric.ball_subset_ball (min_le_right _ _) hy))
theorem leftFace_bounded {a b : R2d} (he : s(Erdos99.toC a, Erdos99.toC b) ∈ primeEdges A) (hba : ¬ IsEdgeT A b a) :
    Bornology.IsBounded (leftFace (Erdos99.cVerts (core A)) (primeEdges A) (Erdos99.toC a) (Erdos99.toC b)) :=
  ((Erdos99.cVerts (core A)).finite_toSet.isCompact_convexHull ℝ).isBounded.subset
    ((leftFace_subset_interior h hn he hba).trans interior_subset)
end Lex
end E99Hoop.SecOne
end

section -- E99Hoop.Slim.W4.CombQ
namespace E99Hoop.Slim.W4.Q
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 (lenL slot0)
open E99Hoop.Slim.S02.Lev
open E99Hoop.Slim.W4.H E99Hoop.Slim.W4.E
variable {n : ℕ}
set_option maxRecDepth 100000 in
theorem loQ_eq (n : ℕ) : (cqOf n).lo = 2 ^ (42 * 0) * (2 ^ (42 * 9) - 1) * rep 1024 n := by
  show Nat.sub (Nat.shiftLeft 1 378) 1 * repR n n = _
  rw [repR_eq, show Nat.sub (Nat.shiftLeft 1 378) 1 = 2 ^ (42 * 0) * (2 ^ (42 * 9) - 1) by decide +kernel]
set_option maxRecDepth 100000 in
theorem miQ_eq (n : ℕ) : (cqOf n).mi = 2 ^ (42 * 1) * (2 ^ (42 * 8) - 1) * rep 1024 n := by
  show Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 336) 1) 42 * repR n n = _
  rw [repR_eq, show Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 336) 1) 42 = 2 ^ (42 * 1) * (2 ^ (42 * 8) - 1) by decide +kernel]
set_option maxRecDepth 100000 in
theorem hiQ_eq (n : ℕ) : (cqOf n).hi = 2 ^ (42 * 9) * (2 ^ (42 * 8) - 1) * rep 1024 n := by
  show Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 336) 1) 378 * repR n n = _
  rw [repR_eq, show Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 336) 1) 378 = 2 ^ (42 * 9) * (2 ^ (42 * 8) - 1) by decide +kernel]
set_option maxRecDepth 100000 in
def o8 : ℤ := pz 42 8 fun _ => 1
set_option maxRecDepth 100000 in
def o7 : ℤ := pz 42 7 fun _ => 1
set_option maxRecDepth 100000 in
theorem kpQ_val (n : ℕ) : (((cqOf n).kp : ℕ) : ℤ) = pz 1024 n fun _ => 2 ^ 42 * (2 ^ 41 * o8) + 2 ^ 714 * (2 ^ 41 * o7) :=
  cst_val (κ := Nat.add (Nat.shiftLeft (Nat.mul 2199023255552 (repS 42 8)) 42) (Nat.shiftLeft (Nat.mul 2199023255552 (repS 42 7)) 714)) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem knQ_val (n : ℕ) : (((cqOf n).kn : ℕ) : ℤ) = pz 1024 n fun _ => 2 ^ 378 * (2 ^ 41 * o8) :=
  cst_val (κ := Nat.shiftLeft (Nat.mul 2199023255552 (repS 42 8)) 378) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem jpQ_val (n : ℕ) : (((cqOf n).jp : ℕ) : ℤ) = pz 1024 n fun _ => 2 ^ 378 * (2 ^ 41 * o8) + 2 ^ 714 * (2 ^ 41 * o7) :=
  cst_val (κ := Nat.add (Nat.shiftLeft (Nat.mul 2199023255552 (repS 42 8)) 378) (Nat.shiftLeft (Nat.mul 2199023255552 (repS 42 7)) 714)) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem jnQ_val (n : ℕ) : (((cqOf n).jn : ℕ) : ℤ) = pz 1024 n fun _ => 2 ^ 42 * (2 ^ 41 * o8) :=
  cst_val (κ := Nat.shiftLeft (Nat.mul 2199023255552 (repS 42 8)) 42) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem rdQ_val (n : ℕ) : (((cqOf n).rd : ℕ) : ℤ) = pn n fun _ _ => 2 ^ 16 :=
  cst_val (κ := Nat.mul 65536 (repS 42 24)) (t := pz 42 24 fun _ => 2 ^ 16) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem tpD_val (n : ℕ) : (((cmD n).tp : ℕ) : ℤ) = pn n fun _ _ => 2 ^ 41 := by
  have e : (cmD n).tp = 2199023255552 * (rep 42 24 * rep 1024 n) := by
    show Nat.mul 2199023255552 (Nat.mul (repS 42 24) (repR n n)) = _
    rw [repS_eq, repR_eq]; rfl
  rw [e, pn_const, Nat.cast_mul, Nat.cast_mul]; norm_num
set_option maxRecDepth 100000 in
theorem split9 (f : ℕ → ℤ) : pz 42 9 f = f 0 + 2 ^ 42 * pz 42 8 (fun i => f (1 + i)) := by
  have hsp : ∀ a b (g : ℕ → ℤ), pz 42 (a + b) g = pz 42 a g + 2 ^ (42 * a) * pz 42 b (fun i => g (a + i)) := fun a b g => by
    simp only [pz, Finset.sum_range_add, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, pow_add]; ring
  rw [show (9 : ℕ) = 1 + 8 by rfl, hsp 1 8]
  simp only [pz, Finset.sum_range_one, mul_zero, pow_zero, mul_one, add_zero]
set_option maxRecDepth 100000 in
theorem split24Q (f : ℕ → ℤ) : pz 42 24 f = f 0 + 2 ^ 42 * pz 42 8 (fun i => f (1 + i)) + 2 ^ 378 * pz 42 8 (fun i => f (9 + i)) + 2 ^ 714 * pz 42 7 (fun i => f (17 + i)) := by
  have hsp : ∀ a b (g : ℕ → ℤ), pz 42 (a + b) g = pz 42 a g + 2 ^ (42 * a) * pz 42 b (fun i => g (a + i)) := fun a b g => by
    simp only [pz, Finset.sum_range_add, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, pow_add]; ring
  rw [show (24 : ℕ) = 17 + 7 by rfl, hsp 17 7, show (17 : ℕ) = 9 + 8 by rfl, hsp 9 8, split9]
set_option maxRecDepth 100000 in
theorem c8 (c : ℤ) (g : ℕ → ℤ) : pz 42 8 (fun i => c + g i) = c * o8 + pz 42 8 g := by
  rw [pz_add]; congr 1
  rw [o8, ← pz_smul]; exact pz_congr fun _ _ => by ring
set_option maxRecDepth 100000 in
theorem blkQ_eq {a b r : ℕ → ℤ} {σ : ℤ} (h0 : r 0 = a 0) (h1 : ∀ y < 8, r (1 + y) = a (1 + y) + σ * b (9 + y)) (h2 : ∀ y < 8, r (9 + y) = a (1 + y) - σ * b (9 + y))
    (h3 : ∀ y < 7, r (17 + y) = 0) :
    pz 42 24 (fun l => 2 ^ 41 + r l) = pz 42 9 (fun l => 2 ^ 41 + a l) + 2 ^ 336 * (2 ^ 42 * pz 42 8 fun i => 2 ^ 41 + a (1 + i)) + 2 ^ 714 * (2 ^ 41 * o7) +
      σ * (2 ^ 42 * (pz 42 8 fun i => 2 ^ 41 + b (9 + i)) - 2 ^ 378 * (pz 42 8 fun i => 2 ^ 41 + b (9 + i))) - σ * (2 ^ 42 * (2 ^ 41 * o8) - 2 ^ 378 * (2 ^ 41 * o8)) := by
  rw [split24Q, split9]
  have e1 : pz 42 8 (fun i => 2 ^ 41 + r (1 + i)) = 2 ^ 41 * o8 + (pz 42 8 (fun i => a (1 + i)) + σ * pz 42 8 (fun i => b (9 + i))) := by
    rw [c8, ← pz_smul, ← pz_add]; exact congrArg _ (pz_congr h1)
  have e2 : pz 42 8 (fun i => 2 ^ 41 + r (9 + i)) = 2 ^ 41 * o8 + (pz 42 8 (fun i => a (1 + i)) - σ * pz 42 8 (fun i => b (9 + i))) := by
    rw [c8, ← pz_smul, ← pz_sub]; exact congrArg _ (pz_congr h2)
  have e3 : pz 42 7 (fun i => 2 ^ 41 + r (17 + i)) = 2 ^ 41 * o7 := by
    rw [o7, ← pz_smul]; exact pz_congr fun y hy => by rw [h3 y hy]; ring
  beta_reduce
  rw [e1, e2, e3, c8, c8, h0]
  rw [show (2 : ℤ) ^ 378 = 2 ^ 336 * 2 ^ 42 by rw [← pow_add]]
  ring
set_option maxRecDepth 100000 in
theorem natsub_val {p q : ℕ} {t : ℤ} (h : (p : ℤ) - (q : ℤ) = t) (h0 : 0 ≤ t) : ((p - q : ℕ) : ℤ) = t := by
  have hle : q ≤ p := by
    have : (q : ℤ) ≤ p := by linarith
    exact_mod_cast this
  rw [Nat.cast_sub hle, h]
set_option maxRecDepth 100000 in
theorem lanesQ (c : ℤ) {r : ℕ → ℕ → ℤ} (h : ∀ j < n, ∀ l < 24, 0 ≤ c + r j l) : 0 ≤ pn n fun j l => c + r j l := by
  have h2 : ∀ (w m : ℕ) (f : ℕ → ℤ), (∀ i < m, 0 ≤ f i) → 0 ≤ pz w m f := fun w m f h =>
    Finset.sum_nonneg fun i hi => mul_nonneg (h i (Finset.mem_range.1 hi)) (pow_nonneg (by norm_num) _)
  exact h2 1024 n _ fun j hj => h2 42 24 _ fun l hl => h j hj l hl
set_option maxRecDepth 100000 in
theorem hi_halfQ {x : ℕ} {G : ℤ} {b : ℕ → ℕ → ℤ} (hx : (x : ℤ) = G * 2 ^ (1024 * n) + pn n (fun j l => 2 ^ 41 + b j l)) (hb : ∀ j < n, ∀ l < 24, |b j l| ≤ 2 ^ 40) :
    ((x &&& (cqOf n).hi : ℕ) : ℤ) = pz 1024 n (fun j => 2 ^ 378 * pz 42 8 fun i => 2 ^ 41 + b j (9 + i)) ∧
      (((x &&& (cqOf n).hi) >>> 336 : ℕ) : ℤ) = pz 1024 n (fun j => 2 ^ 42 * pz 42 8 fun i => 2 ^ 41 + b j (9 + i)) := by
  have hB := bias_bd hb
  have p := land_blk hx hB (s := 9) (c := 8) (by norm_num)
  rw [← hiQ_eq] at p
  refine ⟨p, ?_⟩
  have hT0 : 0 ≤ pz 1024 n (fun j => 2 ^ 42 * pz 42 8 fun i => 2 ^ 41 + b j (9 + i)) := Finset.sum_nonneg fun j hj => mul_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i hi => mul_nonneg (hB j (Finset.mem_range.1 hj) _ (by have := Finset.mem_range.1 hi; omega)).1 (by positivity))) (by positivity)
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le hT0
  have h : (x &&& (cqOf n).hi) = 2 ^ 336 * t := by
    have h' : ((x &&& (cqOf n).hi : ℕ) : ℤ) = ((2 ^ 336 * t : ℕ) : ℤ) := by
      rw [p, Nat.cast_mul, ← ht, Nat.cast_pow, Nat.cast_ofNat, ← pz_smul]
      exact pz_congr fun j _ => by
        rw [← mul_assoc, ← pow_add]
    exact_mod_cast h'
  rw [h, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (by positivity), ht]
section Comb
variable {U W : ℕ} {G G' : ℤ} {a b r : ℕ → ℕ → ℤ}
set_option maxRecDepth 100000 in
theorem reQ_val (hU : (U : ℤ) = G * 2 ^ (1024 * n) + pn n (fun j l => 2 ^ 41 + a j l)) (hW : (W : ℤ) = G' * 2 ^ (1024 * n) + pn n (fun j l => 2 ^ 41 + b j l))
    (ha : ∀ j < n, ∀ l < 24, |a j l| ≤ 2 ^ 40) (hb : ∀ j < n, ∀ l < 24, |b j l| ≤ 2 ^ 40) (hr : ∀ j < n, ∀ l < 24, |r j l| ≤ 2 ^ 40) (h0 : ∀ j < n, r j 0 = a j 0)
    (h1 : ∀ j < n, ∀ y < 8, r j (1 + y) = a j (1 + y) - b j (9 + y) ∧ r j (9 + y) = a j (1 + y) + b j (9 + y)) (h3 : ∀ j < n, ∀ y < 7, r j (17 + y) = 0) :
    ((reQ (cqOf n) U W : ℕ) : ℤ) = pn n fun j l => 2 ^ 41 + r j l := by
  have p1 := land_blk hU (bias_bd ha) (s := 0) (c := 9) (by norm_num)
  have p2 := land_blk hU (bias_bd ha) (s := 1) (c := 8) (by norm_num)
  rw [← loQ_eq] at p1
  rw [← miQ_eq] at p2
  obtain ⟨p3, p4⟩ := hi_halfQ hW hb
  have e : reQ (cqOf n) U W = ((U &&& (cqOf n).lo) + (U &&& (cqOf n).mi) <<< 336 + (W &&& (cqOf n).hi) + (cqOf n).kp) - ((W &&& (cqOf n).hi) >>> 336 + (cqOf n).kn) := rfl
  rw [e, Nat.shiftLeft_eq]
  refine natsub_val ?_ (lanesQ _ fun j hj l hl => (bias_bd hr j hj l hl).1)
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, p1, p2, p3, p4, kpQ_val, knQ_val, mul_comm (pz 1024 n _) (2 ^ 336), ← pz_smul, ← pz_add,
    ← pz_add, ← pz_add, ← pz_add, ← pz_sub]
  refine pz_congr fun j hj => ?_
  rw [blkQ_eq (a := a j) (b := b j) (r := r j) (σ := -1) (h0 j hj) (fun y hy => by rw [(h1 j hj y hy).1]; ring) (fun y hy => by rw [(h1 j hj y hy).2]; ring) (h3 j hj)]
  simp only [Nat.zero_add, mul_zero, pow_zero, one_mul, mul_one]
  ring
set_option maxRecDepth 100000 in
theorem imQ_val (hU : (U : ℤ) = G * 2 ^ (1024 * n) + pn n (fun j l => 2 ^ 41 + a j l)) (hW : (W : ℤ) = G' * 2 ^ (1024 * n) + pn n (fun j l => 2 ^ 41 + b j l))
    (ha : ∀ j < n, ∀ l < 24, |a j l| ≤ 2 ^ 40) (hb : ∀ j < n, ∀ l < 24, |b j l| ≤ 2 ^ 40) (hr : ∀ j < n, ∀ l < 24, |r j l| ≤ 2 ^ 40) (h0 : ∀ j < n, r j 0 = b j 0)
    (h1 : ∀ j < n, ∀ y < 8, r j (1 + y) = b j (1 + y) + a j (9 + y) ∧ r j (9 + y) = b j (1 + y) - a j (9 + y)) (h3 : ∀ j < n, ∀ y < 7, r j (17 + y) = 0) :
    ((imQ (cqOf n) U W : ℕ) : ℤ) = pn n fun j l => 2 ^ 41 + r j l := by
  have p1 := land_blk hW (bias_bd hb) (s := 0) (c := 9) (by norm_num)
  have p2 := land_blk hW (bias_bd hb) (s := 1) (c := 8) (by norm_num)
  rw [← loQ_eq] at p1
  rw [← miQ_eq] at p2
  obtain ⟨p3, p4⟩ := hi_halfQ hU ha
  have e : imQ (cqOf n) U W = ((W &&& (cqOf n).lo) + (W &&& (cqOf n).mi) <<< 336 + (U &&& (cqOf n).hi) >>> 336 + (cqOf n).jp) - ((U &&& (cqOf n).hi) + (cqOf n).jn) := rfl
  rw [e, Nat.shiftLeft_eq]
  refine natsub_val ?_ (lanesQ _ fun j hj l hl => (bias_bd hr j hj l hl).1)
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, p1, p2, p3, p4, jpQ_val, jnQ_val, mul_comm (pz 1024 n _) (2 ^ 336), ← pz_smul, ← pz_add,
    ← pz_add, ← pz_add, ← pz_add, ← pz_sub]
  refine pz_congr fun j hj => ?_
  rw [blkQ_eq (a := b j) (b := a j) (r := r j) (σ := 1) (h0 j hj) (fun y hy => by rw [(h1 j hj y hy).1]; ring) (fun y hy => by rw [(h1 j hj y hy).2]; ring) (h3 j hj)]
  simp only [Nat.zero_add, mul_zero, pow_zero, one_mul, mul_one]
  ring
set_option maxRecDepth 100000 in
theorem halfQ_val {A B : ℕ} {r0 r1 : ℕ → ℕ → ℤ} (hA : (A : ℤ) = pn n fun j l => 2 ^ 41 + r0 j l) (hB : (B : ℤ) = pn n fun j l => 2 ^ 41 + r1 j l) (f : Bool)
    (h : ∀ j < n, ∀ l < 24, |if f = true then r0 j l - r1 j l else r0 j l + r1 j l| ≤ 2 ^ 40) :
    ((halfQ (cqOf n) (cmD n) f A B : ℕ) : ℤ) = pn n fun j l => 2 ^ 41 + 2 ^ 16 + if f = true then r0 j l - r1 j l else r0 j l + r1 j l := by
  have h0 : 0 ≤ pn n fun j l => 2 ^ 41 + 2 ^ 16 + if f = true then r0 j l - r1 j l else r0 j l + r1 j l := lanesQ _ fun j hj l hl => by
    have := abs_le.1 (h j hj l hl)
    linarith [this.1]
  cases f
  · have e : halfQ (cqOf n) (cmD n) false A B = (A + B + (cqOf n).rd) - (cmD n).tp := rfl
    rw [e]
    refine natsub_val ?_ h0
    rw [Nat.cast_add, Nat.cast_add, hA, hB, rdQ_val, tpD_val, ← pn_add, ← pn_add, ← pn_sub]
    exact pn_congr fun j _ l _ => by simp only [Bool.false_eq_true, if_false]; ring
  · have e : halfQ (cqOf n) (cmD n) true A B = (A + (cmD n).tp + (cqOf n).rd) - B := rfl
    rw [e]
    refine natsub_val ?_ h0
    rw [Nat.cast_add, Nat.cast_add, hA, hB, rdQ_val, tpD_val, ← pn_add, ← pn_add, ← pn_sub]
    exact pn_congr fun j _ l _ => by simp only [if_true]; ring
end Comb
set_option maxRecDepth 100000 in
def rPar (d : ℕ → ℕ → ℤ) (par : ℕ) (g : List PairCert.Wave) (st j l : ℕ) : ℤ := gsum (fun i w => if w.q % 2 = par then d (2 * i + 0) j * cl0 w l + d (2 * i + 1) j * cl1 w l else 0) g st
set_option maxRecDepth 100000 in
def iPar (d : ℕ → ℕ → ℤ) (par : ℕ) (g : List PairCert.Wave) (st j l : ℕ) : ℤ := gsum (fun i w => if w.q % 2 = par then d (2 * i + 1) j * cl0 w l - d (2 * i + 0) j * cl1 w l else 0) g st
set_option maxRecDepth 100000 in
theorem cl_0 (w : PairCert.Wave) : cl0 w 0 = clQ w 0 ∧ cl1 w 0 = 0 := ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem cl_lo (w : PairCert.Wave) {y : ℕ} (hy : y < 8) : cl0 w (1 + y) = clQ w (1 + y) ∧ cl1 w (1 + y) = -clQ w (9 + y) := by
  unfold cl0 cl1
  rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show 8 + (1 + y) = 9 + y by omega]
  exact ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem cl_hi (w : PairCert.Wave) {y : ℕ} (hy : y < 8) : cl0 w (9 + y) = clQ w (1 + y) ∧ cl1 w (9 + y) = clQ w (9 + y) := by
  unfold cl0 cl1
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), show 9 + y - 8 = 1 + y by omega]
  exact ⟨rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem cl_no (w : PairCert.Wave) (y : ℕ) : cl0 w (17 + y) = 0 ∧ cl1 w (17 + y) = 0 := by
  unfold cl0 cl1
  rw [if_pos (by omega), if_pos (by omega)]
  exact ⟨rfl, rfl⟩
variable {d : ℕ → ℕ → ℤ}
set_option maxRecDepth 100000 in
theorem rPar_0 (par : ℕ) (g : List PairCert.Wave) (st j : ℕ) : rPar d par g st j 0 = rowP d par 0 g st j 0 :=
  gsum_congr g st fun i w _ _ _ => by rw [(cl_0 w).1, (cl_0 w).2]; split_ifs <;> ring
set_option maxRecDepth 100000 in
theorem iPar_0 (par : ℕ) (g : List PairCert.Wave) (st j : ℕ) : iPar d par g st j 0 = rowP d par 1 g st j 0 :=
  gsum_congr g st fun i w _ _ _ => by rw [(cl_0 w).1, (cl_0 w).2]; split_ifs <;> ring
set_option maxRecDepth 100000 in
theorem rPar_1 (par : ℕ) (g : List PairCert.Wave) (st j : ℕ) {y : ℕ} (hy : y < 8) :
    rPar d par g st j (1 + y) = rowP d par 0 g st j (1 + y) - rowP d par 1 g st j (9 + y) ∧ rPar d par g st j (9 + y) = rowP d par 0 g st j (1 + y) + rowP d par 1 g st j (9 + y) := by
  constructor
  · unfold rPar rowP; rw [← gsum_sub]
    exact gsum_congr g st fun i w _ _ _ => by rw [(cl_lo w hy).1, (cl_lo w hy).2]; split_ifs <;> ring
  · unfold rPar rowP; rw [← gsum_add]
    exact gsum_congr g st fun i w _ _ _ => by rw [(cl_hi w hy).1, (cl_hi w hy).2]; split_ifs <;> ring
set_option maxRecDepth 100000 in
theorem iPar_1 (par : ℕ) (g : List PairCert.Wave) (st j : ℕ) {y : ℕ} (hy : y < 8) :
    iPar d par g st j (1 + y) = rowP d par 1 g st j (1 + y) + rowP d par 0 g st j (9 + y) ∧ iPar d par g st j (9 + y) = rowP d par 1 g st j (1 + y) - rowP d par 0 g st j (9 + y) := by
  constructor
  · unfold iPar rowP; rw [← gsum_add]
    exact gsum_congr g st fun i w _ _ _ => by rw [(cl_lo w hy).1, (cl_lo w hy).2]; split_ifs <;> ring
  · unfold iPar rowP; rw [← gsum_sub]
    exact gsum_congr g st fun i w _ _ _ => by rw [(cl_hi w hy).1, (cl_hi w hy).2]; split_ifs <;> ring
set_option maxRecDepth 100000 in
theorem gsum_zero (g : List PairCert.Wave) (s : ℕ) : gsum (fun _ _ => 0) g s = 0 := by
  rw [gsum_eq]; exact Finset.sum_const_zero
set_option maxRecDepth 100000 in
theorem rPar_no (par : ℕ) (g : List PairCert.Wave) (st j y : ℕ) : rPar d par g st j (17 + y) = 0 ∧ iPar d par g st j (17 + y) = 0 := by
  constructor
  · rw [← gsum_zero g st]; exact gsum_congr g st fun i w _ _ _ => by rw [(cl_no w y).1, (cl_no w y).2]; split_ifs <;> ring
  · rw [← gsum_zero g st]; exact gsum_congr g st fun i w _ _ _ => by rw [(cl_no w y).1, (cl_no w y).2]; split_ifs <;> ring
set_option maxRecDepth 100000 in
def reP (d : ℕ → ℕ → ℤ) (g : List PairCert.Wave) (st j y : ℕ) : ℤ :=
  gsum (fun i w => d (2 * i + 0) j * cq (w.q * y) - d (2 * i + 1) j * (if w.up = true then sq (w.q * y) else -sq (w.q * y))) g st
set_option maxRecDepth 100000 in
def imP (d : ℕ → ℕ → ℤ) (g : List PairCert.Wave) (st j y : ℕ) : ℤ :=
  gsum (fun i w => d (2 * i + 1) j * cq (w.q * y) + d (2 * i + 0) j * (if w.up = true then sq (w.q * y) else -sq (w.q * y))) g st
set_option maxRecDepth 100000 in
def ypQ (f : Bool) (l : ℕ) : ℕ := if l ≤ 8 then (if f = true then l + 16 else l) else if f = true then 24 - l else 40 - l
set_option maxRecDepth 100000 in
theorem trigQ {w : PairCert.Wave} (hq : w.q < 4) (f : Bool) {l : ℕ} (hl : l < 16) :
    (if f = true ∧ w.q % 2 = 1 then -1 else 1) * cl0 w l = cq (w.q * ypQ f l) ∧
      (if f = true ∧ w.q % 2 = 1 then -1 else 1) * cl1 w l = -(if w.up = true then sq (w.q * ypQ f l) else -sq (w.q * ypQ f l)) := by
  obtain ⟨q, up⟩ := w
  have h : ∀ q < 4, ∀ up f : Bool, ∀ l < 16, (if f = true ∧ q % 2 = 1 then -1 else 1) * cl0 ⟨q, up⟩ l = cq (q * ypQ f l) ∧
      (if f = true ∧ q % 2 = 1 then -1 else 1) * cl1 ⟨q, up⟩ l = -(if up = true then sq (q * ypQ f l) else -sq (q * ypQ f l)) := by decide +kernel
  exact h q hq up f l hl
set_option maxRecDepth 100000 in
theorem half_re {g : List PairCert.Wave} (hq : ∀ w ∈ g, w.q < 4) (f : Bool) (st j : ℕ) {l : ℕ} (hl : l < 16) :
    (if f = true then rPar d 0 g st j l - rPar d 1 g st j l else rPar d 0 g st j l + rPar d 1 g st j l) = reP d g st j (ypQ f l) := by
  cases f
  · simp only [Bool.false_eq_true, if_false]
    unfold rPar reP; rw [← gsum_add]
    refine gsum_congr g st fun i w hw _ _ => ?_
    have t := trigQ (hq w hw) false hl
    simp only [Bool.false_eq_true, false_and, if_false, one_mul] at t
    rw [← t.1, ← neg_eq_iff_eq_neg.2 t.2]
    rcases Nat.mod_two_eq_zero_or_one w.q with h | h <;> simp [h]
  · simp only [if_true]
    unfold rPar reP; rw [← gsum_sub]
    refine gsum_congr g st fun i w hw _ _ => ?_
    have t := trigQ (hq w hw) true hl
    rw [← t.1, ← neg_eq_iff_eq_neg.2 t.2]
    rcases Nat.mod_two_eq_zero_or_one w.q with h | h
    · simp [h]
    · simp [h]; ring
set_option maxRecDepth 100000 in
theorem half_im {g : List PairCert.Wave} (hq : ∀ w ∈ g, w.q < 4) (f : Bool) (st j : ℕ) {l : ℕ} (hl : l < 16) :
    (if f = true then iPar d 0 g st j l - iPar d 1 g st j l else iPar d 0 g st j l + iPar d 1 g st j l) = imP d g st j (ypQ f l) := by
  cases f
  · simp only [Bool.false_eq_true, if_false]
    unfold iPar imP; rw [← gsum_add]
    refine gsum_congr g st fun i w hw _ _ => ?_
    have t := trigQ (hq w hw) false hl
    simp only [Bool.false_eq_true, false_and, if_false, one_mul] at t
    rw [← t.1, ← neg_eq_iff_eq_neg.2 t.2]
    rcases Nat.mod_two_eq_zero_or_one w.q with h | h <;> simp [h] <;> ring
  · simp only [if_true]
    unfold iPar imP; rw [← gsum_sub]
    refine gsum_congr g st fun i w hw _ _ => ?_
    have t := trigQ (hq w hw) true hl
    rw [← t.1, ← neg_eq_iff_eq_neg.2 t.2]
    rcases Nat.mod_two_eq_zero_or_one w.q with h | h
    · simp [h]; ring
    · simp [h]; ring
variable {gs : List (List PairCert.Wave)} {z : ℕ → ℕ → ℕ → ℤ × ℤ}
set_option maxRecDepth 100000 in
theorem reP_eq {p st : ℕ} (hz : ∀ i < waveNum gs p, ∀ j < n, d (2 * (st + i)) j = (z p i j).1 ∧ d (2 * (st + i) + 1) j = (z p i j).2) {y j : ℕ} (hj : j < n) :
    reP d (gs.getD p []) st j y = (Yint gs (ctN 32421 32) (snN 32421 32) z p y j).1 := by
  rw [reP, gsum_eq, Yint]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := hz i (Finset.mem_range.1 hi) j hj
  simp only [add_zero, h.1, h.2, cqN_eq, sqN_eq, Wave.sg]
  split_ifs <;> ring
set_option maxRecDepth 100000 in
theorem imP_eq {p st : ℕ} (hz : ∀ i < waveNum gs p, ∀ j < n, d (2 * (st + i)) j = (z p i j).1 ∧ d (2 * (st + i) + 1) j = (z p i j).2) {y j : ℕ} (hj : j < n) :
    imP d (gs.getD p []) st j y = (Yint gs (ctN 32421 32) (snN 32421 32) z p y j).2 := by
  rw [imP, gsum_eq, Yint]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := hz i (Finset.mem_range.1 hi) j hj
  simp only [add_zero, h.1, h.2, cqN_eq, sqN_eq, Wave.sg]
  split_ifs <;> ring
end E99Hoop.Slim.W4.Q
end

section -- E99Hoop.Slim.W3.UnitA198
open E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.W3
set_option maxRecDepth 1000000 in
def RUA : List Rec := [
  ⟨977956, 0, 81920, 0, 81920, 261857859547624⟩,
  ⟨977956, 0, 65536, 81920, 114688, 598564506620299⟩,
  ⟨987058, 0, 57344, 73728, 106496, 476718406462322⟩,
  ⟨987058, 0, 73728, 0, 73728, 207362549197519⟩,
  ⟨994986, 0, 65536, 0, 65536, 160063154646963⟩,
  ⟨994986, 0, 49152, 65536, 90112, 383453335785284⟩,
  ⟨1001226, 0, 40960, 57344, 81920, 305341747444538⟩,
  ⟨1001226, 0, 57344, 0, 57344, 98204445416375⟩,
  ⟨1008550, 0, 49152, 0, 57344, 173016940834305⟩,
  ⟨1008550, 0, 16384, 57344, 65536, 391992939431784⟩,
  ⟨1019189, 0, 32768, 0, 40960, 104275527102689⟩,
  ⟨1019189, 0, 16384, 40960, 49152, 265962896461941⟩,
  ⟨1029439, 0, 21108, 0, 26385, 71014920590037⟩,
  ⟨1029439, 0, 10554, 26385, 31662, 178039191935625⟩,
  ⟨1038140, 0, 12230, 0, 18345, 27930551884036⟩,
  ⟨1045542, 0, 3746, 0, 5619, 11142687831667⟩,
  ⟨1048506, 0, 70, 0, 105, 246000705036⟩]
set_option maxRecDepth 1000000 in
theorem bA : raysB lA15 RUA 70 [] = true := by decide +kernel
set_option maxRecDepth 1000000 in
def tA0 : BT := .l 63 0
set_option maxRecDepth 1000000 in
theorem sA0 : unitB kAq (Cov_.insRecs RUA) 70 3034 tA0 = true := N.unitB_of_N N.kAN_up (by decide +kernel)
set_option maxRecDepth 1000000 in
def tA1 : BT := .v 1 (.l 69 0) (.v 7827 (.l 69 0) (.l 69 0))
set_option maxRecDepth 1000000 in
theorem sA1 : unitB kAq (Cov_.insRecs RUA) 3034 10436 tA1 = true := N.unitB_of_N N.kAN_up (by decide +kernel)
set_option maxRecDepth 1000000 in
def tA2 : BT := .v 26385 (.v 1 (.u 2 (.l 59 0) (.o)) (.v 13193 (.u 13194 (.u 6597 (.v 6597 (.l 59 0) (.l 59 0)) (.l 59 0)) (.o)) (.l 59 0))) (.u 4642 (.l 45 0) (.o))
set_option maxRecDepth 1000000 in
theorem sA2 : unitB kAq (Cov_.insRecs RUA) 10436 19137 tA2 = true := N.unitB_of_N N.kAN_up (by decide +kernel)
set_option maxRecDepth 1000000 in
def tA3 : BT := .v 40960 (.v 1 (.u 2 (.l 65 0) (.o)) (.v 40517 (.v 20259 (.u 20260 (.u 10130 (.v 10130 (.u 5065 (.v 5065 (.u 2532 (.l 65 0) (.l 65 0)) (.l 65 0)) (.l 65 0)) (.l 65 0)) (.l 65 0)) (.o)) (.u 14693 (.l 65 0) (.l 65 0))) (.u 7128 (.l 65 26385) (.o)))) (.u 6242 (.l 64 0) (.o))
set_option maxRecDepth 1000000 in
theorem sA3 : unitB kAq (Cov_.insRecs RUA) 19137 29387 tA3 = true := N.unitB_of_N N.kAN_up (by decide +kernel)
set_option maxRecDepth 1000000 in
def tA4 : BT := .v 57344 (.v 1 (.u 2 (.l 61 0) (.o)) (.v 55788 (.v 27894 (.u 27895 (.u 13947 (.v 13947 (.u 6973 (.v 6974 (.v 3487 (.l 61 0) (.l 61 0)) (.l 61 0)) (.l 61 0)) (.l 61 0)) (.l 61 0)) (.o)) (.u 20013 (.l 61 0) (.l 61 0))) (.u 8503 (.l 61 40960) (.o)))) (.u 5391 (.l 63 0) (.o))
set_option maxRecDepth 1000000 in
theorem sA4 : unitB kAq (Cov_.insRecs RUA) 29387 40026 tA4 = true := N.unitB_of_N N.kAN_up (by decide +kernel)
set_option maxRecDepth 1000000 in
def tA5 : BT := .v 57344 (.v 1 (.l 76 0) (.v 28672 (.l 76 0) (.l 76 0))) (.u 27363 (.v 67836 (.l 58 0) (.u 6379 (.l 58 57344) (.o))) (.o))
set_option maxRecDepth 1000000 in
theorem sA5 : unitB kAq (Cov_.insRecs RUA) 40026 47350 tA5 = true := N.unitB_of_N N.kAN_up (by decide +kernel)
set_option maxRecDepth 1000000 in
def tA6 : BT := .v 65536 (.v 64901 (.v 1 (.l 58 0) (.v 32451 (.l 58 0) (.l 58 0))) (.u 30969 (.l 58 57344) (.o))) (.u 29699 (.l 62 0) (.o))
set_option maxRecDepth 1000000 in
theorem sA6 : unitB kAq (Cov_.insRecs RUA) 47350 53590 tA6 = true := N.unitB_of_N N.kAN_up (by decide +kernel)
set_option maxRecDepth 1000000 in
def tA7 : BT := .v 73728 (.v 1 (.l 62 0) (.v 36864 (.u 36865 (.u 18432 (.l 62 0) (.l 62 0)) (.o)) (.l 62 0))) (.u 37099 (.l 49 65536) (.o))
set_option maxRecDepth 1000000 in
theorem sA7 : unitB kAq (Cov_.insRecs RUA) 53590 61518 tA7 = true := N.unitB_of_N N.kAN_up (by decide +kernel)
set_option maxRecDepth 1000000 in
def tA8 : BT := .v 81920 (.v 1 (.u 2 (.l 62 0) (.o)) (.v 40960 (.u 40961 (.u 20480 (.v 20480 (.l 62 0) (.l 62 0)) (.l 62 0)) (.o)) (.l 62 0))) (.u 48021 (.l 50 73728) (.o))
set_option maxRecDepth 1000000 in
theorem sA8 : unitB kAq (Cov_.insRecs RUA) 61518 70620 tA8 = true := N.unitB_of_N N.kAN_up (by decide +kernel)
variable (hR : ∀ r ∈ RUA, r.Claim (tablePhi (W15b198.tableA.map IntWave.toCoef)))
include hR in
set_option maxRecDepth 1000000 in
theorem topA : Ray_.Top (tablePhi (W15b198.tableA.map IntWave.toCoef)) 70620 :=
  unit_step three_A15 hR sA8 (unit_step three_A15 hR sA7 (unit_step three_A15 hR sA6 (unit_step three_A15 hR sA5 (unit_step three_A15 hR sA4 (unit_step three_A15 hR sA3 (unit_step three_A15 hR sA2 (unit_step three_A15 hR sA1 (unit_step three_A15 hR sA0 (top_of_raysB lA15_is stepBounds_A15 hR (by decide) bA)))))))))
include hR in
set_option maxRecDepth 1000000 in
theorem covA : Cov (tablePhi (W15b198.tableA.map IntWave.toCoef)) 977956 1048576 0 1572864 0 1572864 :=
  cov_of_top (w := 70620) (by decide) (topA hR) _ _ _ _ _
end E99Hoop.Slim.W3
end

section -- E99Hoop.Slim.W3.UnitR198
open E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.W3
set_option maxRecDepth 1000000 in
def RUR : List Rec := [
  ⟨983040, 49152, 81920, 49152, 81920, 72825465470976⟩,
  ⟨983040, 0, 16384, 0, 16384, 306007829905408⟩,
  ⟨983040, 0, 32768, 16384, 32768, 114108691120128⟩,
  ⟨983040, 0, 49152, 32768, 65536, 163689793585152⟩,
  ⟨983040, 0, 49152, 65536, 114688, 192002218000384⟩,
  ⟨983040, 0, 65536, 0, 98304, 304859170336858⟩,
  ⟨992432, 0, 65536, 0, 90112, 232214979967996⟩,
  ⟨1001796, 0, 50850, 0, 76275, 147550749288008⟩,
  ⟨1010300, 0, 49152, 0, 49152, 85501515838098⟩,
  ⟨1010300, 0, 32768, 49152, 65536, 221083023774056⟩,
  ⟨1018921, 0, 32768, 0, 40960, 108040294584456⟩,
  ⟨1018921, 0, 16384, 40960, 49152, 238399164508650⟩,
  ⟨1028935, 0, 10832, 27080, 32496, 168692972371960⟩,
  ⟨1028935, 0, 21664, 0, 27080, 73782519048439⟩,
  ⟨1039480, 0, 10916, 0, 16374, 28489843338129⟩,
  ⟨1048506, 0, 70, 0, 105, 264338567662⟩]
set_option maxRecDepth 1000000 in
theorem bR : raysB lR15 RUR 70 [] = true := by decide +kernel
set_option maxRecDepth 1000000 in
def tR0 : BT := .v 1 (.l 67 0) (.v 6822 (.u 6823 (.u 3411 (.l 67 0) (.l 67 0)) (.o)) (.l 67 0))
set_option maxRecDepth 1000000 in
theorem sR0 : unitB kRq (Cov_.insRecs RUR) 70 9096 tR0 = true := N.unitB_of_N N.kRN_up (by decide +kernel)
set_option maxRecDepth 1000000 in
def tR1 : BT := .v 27080 (.v 1 (.u 2 (.l 61 0) (.o)) (.v 13540 (.u 13541 (.u 6770 (.v 6770 (.u 3385 (.v 3385 (.u 1692 (.v 1693 (.l 61 0) (.l 61 0)) (.l 61 0)) (.l 61 0)) (.l 61 0)) (.l 61 0)) (.l 61 0)) (.o)) (.u 9820 (.l 61 0) (.l 61 0)))) (.u 4764 (.l 48 0) (.o))
set_option maxRecDepth 1000000 in
theorem sR1 : unitB kRq (Cov_.insRecs RUR) 9096 19641 tR1 = true := N.unitB_of_N N.kRN_up (by decide +kernel)
set_option maxRecDepth 1000000 in
def tR2 : BT := .v 40960 (.v 40886 (.v 1 (.u 2 (.l 64 0) (.o)) (.v 20443 (.u 20444 (.u 10222 (.v 10222 (.u 5111 (.l 64 0) (.l 64 0)) (.l 64 0)) (.l 64 0)) (.o)) (.l 64 0))) (.u 7194 (.l 64 27080) (.o))) (.u 7046 (.l 65 0) (.o))
set_option maxRecDepth 1000000 in
theorem sR2 : unitB kRq (Cov_.insRecs RUR) 19641 29655 tR2 = true := N.unitB_of_N N.kRN_up (by decide +kernel)
set_option maxRecDepth 1000000 in
def tR3 : BT := .v 49152 (.v 1 (.u 2 (.l 72 0) (.o)) (.v 24576 (.u 24577 (.u 12288 (.v 12288 (.l 72 0) (.l 72 0)) (.l 72 0)) (.o)) (.l 72 0))) (.u 16525 (.l 57 40960) (.o))
set_option maxRecDepth 1000000 in
theorem sR3 : unitB kRq (Cov_.insRecs RUR) 29655 38276 tR3 = true := N.unitB_of_N N.kRN_up (by decide +kernel)
set_option maxRecDepth 1000000 in
def tR4 : BT := .v 1 (.u 2 (.l 58 0) (.o)) (.v 60072 (.v 30036 (.u 30037 (.u 15018 (.v 15018 (.u 7509 (.l 58 0) (.l 58 0)) (.l 58 0)) (.l 58 0)) (.o)) (.l 58 0)) (.u 20197 (.l 58 49152) (.o)))
set_option maxRecDepth 1000000 in
theorem sR4 : unitB kRq (Cov_.insRecs RUR) 38276 46780 tR4 = true := N.unitB_of_N N.kRN_up (by decide +kernel)
set_option maxRecDepth 1000000 in
def tR5 : BT := .v 1 (.u 2 (.l 60 0) (.o)) (.v 42108 (.u 42109 (.u 21054 (.v 21054 (.l 60 0) (.l 60 0)) (.l 60 0)) (.o)) (.u 28072 (.l 60 0) (.l 60 0)))
set_option maxRecDepth 1000000 in
theorem sR5 : unitB kRq (Cov_.insRecs RUR) 46780 56144 tR5 = true := N.unitB_of_N N.kRN_up (by decide +kernel)
set_option maxRecDepth 1000000 in
def tR6 : BT := .v 49152 (.u 49153 (.v 16384 (.l 62 0) (.l 62 0)) (.o)) (.l 62 0)
set_option maxRecDepth 1000000 in
theorem sR6 : unitB kRq (Cov_.insRecs RUR) 56144 65536 tR6 = true := N.unitB_of_N N.kRN_up (by decide +kernel)
variable (hR : ∀ r ∈ RUR, r.Claim (tablePhi (W15b198.tableR.map IntWave.toCoef)))
include hR in
set_option maxRecDepth 1000000 in
theorem topR : Ray_.Top (tablePhi (W15b198.tableR.map IntWave.toCoef)) 65536 :=
  unit_step three_R15 hR sR6 (unit_step three_R15 hR sR5 (unit_step three_R15 hR sR4 (unit_step three_R15 hR sR3 (unit_step three_R15 hR sR2 (unit_step three_R15 hR sR1 (unit_step three_R15 hR sR0 (top_of_raysB lR15_is stepBounds_R15 hR (by decide) bR)))))))
include hR in
set_option maxRecDepth 1000000 in
theorem covR : Cov (tablePhi (W15b198.tableR.map IntWave.toCoef)) 983040 1048576 0 1572864 0 1572864 :=
  cov_of_top (w := 65536) (by decide) (topR hR) _ _ _ _ _
end E99Hoop.Slim.W3
end

section -- E99Hoop.Slim.W3.ZeroA198
open E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.W3
set_option maxRecDepth 1000000 in
def RZA : List Rec := [
  ⟨0, 0, 0, 70, 70, 1581485866288⟩,
  ⟨0, 70, 70, 0, 0, 1531020000560⟩,
  ⟨0, 70, 70, 70, 70, 5881686030944⟩,
  ⟨88, 0, 0, 0, 0, 327690567424⟩,
  ⟨88, 0, 0, 70, 70, 2127414459440⟩,
  ⟨88, 70, 70, 0, 0, 1934946237488⟩,
  ⟨88, 70, 70, 70, 70, 6230582999392⟩,
  ⟨0, 0, 8284, 4142, 8284, 11759433626183⟩,
  ⟨921, 0, 4190, 2095, 4190, 12775482658341⟩,
  ⟨2087, 0, 8284, 4142, 8284, 24556285736686⟩,
  ⟨3679, 0, 8284, 4142, 8284, 32023217101314⟩,
  ⟨4236, 0, 2118, 0, 2118, 11156817225040⟩,
  ⟨4830, 0, 4190, 2095, 4190, 31726486730488⟩,
  ⟨5271, 0, 2118, 0, 2118, 16613430250920⟩,
  ⟨5483, 0, 8284, 4142, 8284, 42693004077816⟩,
  ⟨6107, 0, 4189, 0, 4189, 14463197805100⟩]
set_option maxRecDepth 1000000 in
def tinyA : Tiny := ⟨88, 70, 1581485866288, 1531020000560, 5881686030944, 327690567424, 2127414459440, 1934946237488, 6230582999392, 66529618203, 151274349781, 151274349781⟩
set_option maxRecDepth 1000000 in
def zxA : ZT := .v 2082 (.u 2083 (.u 1041 (.v 1041 (.v 520 (.u 521 (.u 260 (.v 260 (.v 130 (.u 131 (.t) (.o)) (.t)) (.t)) (.v 260 (.t) (.t))) (.o)) (.u 520 (.v 780 (.t) (.t)) (.t))) (.v 1561 (.u 520 (.t) (.t)) (.t))) (.v 1041 (.u 1042 (.t) (.o)) (.t))) (.o)) (.u 2082 (.v 3123 (.u 1041 (.v 2602 (.t) (.t)) (.t)) (.u 1041 (.t) (.t))) (.v 3123 (.t) (.t)))
set_option maxRecDepth 1000000 in
def zvA : ZT := .v 2082 (.u 2618 (.t) (.u 3927 (.t) (.t))) (.t)
set_option maxRecDepth 1000000 in
def sxA : List Strip := [⟨4236, 5271, 2118, 0, 2118, 64⟩, ⟨4830, 6107, 4165, 2095, 4189, 64⟩]
set_option maxRecDepth 1000000 in
def svA : List Strip := [⟨0, 921, 4165, 4142, 4190, 64⟩, ⟨921, 2087, 4165, 4142, 4190, 64⟩, ⟨2087, 3679, 4165, 4142, 8284, 64⟩, ⟨3679, 5483, 4165, 4142, 8284, 64⟩]
set_option maxRecDepth 1000000 in
theorem zBA : zeroB lA15 kAq (Cov_.insRecs RZA) tinyA 5236 4165 zxA zvA sxA svA = true := N.zeroB_of_N N.kAN_up (by decide +kernel)
set_option maxRecDepth 1000000 in
theorem zeroA (hR : ∀ r ∈ RZA, r.Claim (tablePhi (W15b198.tableA.map IntWave.toCoef))) : Cov (tablePhi (W15b198.tableA.map IntWave.toCoef)) 0 5236 0 4165 0 4165 :=
  cov_of_zeroB three_A15 lA15_is stepBounds_A15 good_A15 deg4_A15 hR zBA
end E99Hoop.Slim.W3
end

section -- E99Hoop.Slim.W3.ZeroR198
open E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.W3
set_option maxRecDepth 1000000 in
def RZR : List Rec := [
  ⟨0, 0, 0, 80, 80, 1233729355776⟩,
  ⟨0, 80, 80, 0, 0, 1224334114816⟩,
  ⟨0, 80, 80, 80, 80, 2888902377472⟩,
  ⟨88, 0, 0, 0, 0, 334739013632⟩,
  ⟨88, 0, 0, 80, 80, 2007897210880⟩,
  ⟨88, 80, 80, 0, 0, 1589137899520⟩,
  ⟨88, 80, 80, 80, 80, 3253437726720⟩,
  ⟨0, 0, 8424, 4212, 8424, 4543001657344⟩,
  ⟨842, 0, 8424, 4212, 8424, 27101243637760⟩,
  ⟨2122, 0, 8424, 4212, 8424, 20671677595648⟩,
  ⟨3300, 0, 8424, 4212, 8424, 26109106192384⟩,
  ⟨4009, 0, 4332, 2166, 4332, 24348169601024⟩,
  ⟨4454, 0, 2227, 0, 2227, 13593571491840⟩,
  ⟨4790, 0, 8424, 4212, 8424, 33711198306304⟩,
  ⟨5404, 0, 4332, 2166, 4332, 31954556682240⟩,
  ⟨5716, 0, 2227, 0, 2227, 20250770800640⟩]
set_option maxRecDepth 1000000 in
def tinyR : Tiny := ⟨88, 80, 1233729355776, 1224334114816, 2888902377472, 334739013632, 2007897210880, 1589137899520, 3253437726720, 66031420199, 195819554767, 195819554767⟩
set_option maxRecDepth 1000000 in
def zxR : ZT := .v 2165 (.u 2166 (.u 1083 (.v 1082 (.u 541 (.v 541 (.v 270 (.t) (.t)) (.t)) (.v 541 (.u 542 (.t) (.o)) (.t))) (.v 1623 (.u 541 (.t) (.t)) (.t))) (.v 1082 (.o) (.v 1623 (.u 1624 (.t) (.o)) (.t)))) (.o)) (.u 2165 (.v 3247 (.u 1082 (.v 2706 (.t) (.t)) (.u 1623 (.t) (.t))) (.u 1082 (.t) (.t))) (.v 3247 (.u 3248 (.u 2706 (.t) (.t)) (.o)) (.u 3247 (.v 3788 (.t) (.t)) (.v 3788 (.t) (.t)))))
set_option maxRecDepth 1000000 in
def zvR : ZT := .v 2165 (.u 2381 (.t) (.u 3572 (.t) (.t))) (.u 2381 (.t) (.u 3572 (.t) (.v 3247 (.t) (.t))))
set_option maxRecDepth 1000000 in
def sxR : List Strip := [⟨4454, 5716, 2227, 0, 2227, 63⟩, ⟨4009, 5404, 4330, 2166, 4332, 64⟩]
set_option maxRecDepth 1000000 in
def svR : List Strip := [⟨0, 842, 4330, 4212, 4332, 54⟩, ⟨842, 2122, 4330, 4212, 8424, 64⟩, ⟨2122, 3300, 4330, 4212, 8424, 64⟩, ⟨3300, 4790, 4330, 4212, 8424, 64⟩]
set_option maxRecDepth 1000000 in
theorem zBR : zeroB lR15 kRq (Cov_.insRecs RZR) tinyR 4763 4330 zxR zvR sxR svR = true := N.zeroB_of_N N.kRN_up (by decide +kernel)
set_option maxRecDepth 1000000 in
theorem zeroR (hR : ∀ r ∈ RZR, r.Claim (tablePhi (W15b198.tableR.map IntWave.toCoef))) : Cov (tablePhi (W15b198.tableR.map IntWave.toCoef)) 0 4763 0 4330 0 4330 :=
  cov_of_zeroB three_R15 lR15_is stepBounds_R15 good_R15 deg4_R15 hR zBR
end E99Hoop.Slim.W3
end

section -- E99Hoop.Slim.W6.Test
namespace E99Hoop.Slim.W6.L
abbrev test : Nat → List (List PairCert.Wave) → Nat → Nat → Nat → Bool := W4.E.posGE
theorem test_ok : W5.TestOK test := W4.E.posGE_sound
end E99Hoop.Slim.W6.L
end

section -- Erdos99Lean.LC16Chain
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem rattlersPerFace : RattlersPerFace := by
  intro n A h F hF hFb
  have hsep := h.1.1.sep
  have hsub : (rattlers A).filter (fun x => Erdos99.toC x ∈ F) ⊆ A :=
    fun y hy => ((mem_rattlers A y).1 (Finset.mem_filter.1 hy).1).1
  have hcells : ∀ y ∈ (rattlers A).filter (fun x => Erdos99.toC x ∈ F),
      E99.DensityBound.voronoiCell A y ⊆ Erdos99.toC ⁻¹' F := by
    intro y hy z hz
    obtain ⟨hyR, hyF⟩ := Finset.mem_filter.1 hy
    have hz' : Erdos99.toC z ∈ F := voronoiCell_subset_face hsep hyR hF hyF ⟨z, hz, rfl⟩
    exact hz'
  have hcount := card_mul_le_volume hsep hsub hcells
  have hbdd : Bornology.IsBounded (Erdos99.toC ⁻¹' F) :=
    Erdos99.toC.isometry.antilipschitz.isBounded_preimage hFb
  have hfin : MeasureTheory.volume (Erdos99.toC ⁻¹' F) ≠ ⊤ := hbdd.measure_lt_top.ne
  have hs0 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hN0 : (0 : ℝ) ≤ (((rattlers A).filter (fun x => Erdos99.toC x ∈ F)).card : ℝ) * (Real.sqrt 3 / 2) := by
    positivity
  have hreal := ENNReal.toReal_mono hfin hcount
  rw [ENNReal.toReal_ofReal hN0] at hreal
  show (((rattlers A).filter (fun x => Erdos99.toC x ∈ F)).card : ℝ) ≤ 2 / Real.sqrt 3 * cArea F
  unfold cArea
  rw [div_mul_eq_mul_div, le_div_iff₀ hs0]
  linarith
theorem isoperimetric_of_bonnesen (hBon : Bonnesen) : Isoperimetric := by
  intro S hS
  have hpre : ∀ s : Set ℂ, (Erdos99.toC.toHomeomorph : R2d → ℂ) ⁻¹' s = Erdos99.toC ⁻¹' s := fun s => rfl
  have hKc : IsCompact (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)) := by
    rw [← hpre]
    exact Erdos99.toC.toHomeomorph.isCompact_preimage.2 (S.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
  have hKconv : Convex ℝ (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)) := by
    intro x hx y hy a b ha hb hab
    show Erdos99.toC (a • x + b • y) ∈ convexHull ℝ (S : Set ℂ)
    rw [map_add, map_smul, map_smul]
    exact (convex_convexHull ℝ (S : Set ℂ)) hx hy ha hb hab
  have hKint : (interior (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ))).Nonempty := by
    obtain ⟨z, hz⟩ := hS
    have h := Erdos99.toC.toHomeomorph.preimage_interior (convexHull ℝ (S : Set ℂ))
    rw [hpre, hpre] at h
    refine ⟨Erdos99.toC.symm z, ?_⟩
    rw [← h]
    show Erdos99.toC (Erdos99.toC.symm z) ∈ interior (convexHull ℝ (S : Set ℂ))
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hz
  have hB : Real.pi ^ 2 * (encRadius (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)) -
      inRadius (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ))) ^ 2 ≤
      convexPerimeter (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)) ^ 2 -
        4 * Real.pi * planeArea (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)) := hBon _ hKc hKconv hKint
  rw [convexPerimeter_hull_eq hS] at hB
  have hmono : cArea (interior (convexHull ℝ (S : Set ℂ))) ≤
      planeArea (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)) := by
    unfold cArea planeArea
    exact ENNReal.toReal_mono hKc.measure_lt_top.ne
      (MeasureTheory.measure_mono (Set.preimage_mono interior_subset))
  have h1 : 0 ≤ Real.pi ^ 2 * (encRadius (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)) -
      inRadius (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ))) ^ 2 := by positivity
  have h4 : (0 : ℝ) ≤ 4 * Real.pi := by positivity
  have h2 := mul_le_mul_of_nonneg_left hmono h4
  linarith
theorem isCaseH_of_lexMin_seq_LC16 (hR7 : RattlerFaceSeven) (hBon : Bonnesen) (hB42 : B42Pockets)
    {ν : ℕ → ℕ} {A : ℕ → Finset R2d} (hν : Filter.Tendsto ν Filter.atTop Filter.atTop)
    (hA : ∀ k, IsLexMinimalOptimum (ν k) (A k))
    (hδ : Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
      Filter.atTop (nhds 0)) :
    IsCaseH A :=
  isCaseH_of_lexMin_seq_LC15 hR7 hBon (c5aCaps_of_bonnesen hBon) hB42 rattlersPerFace
    (isoperimetric_of_bonnesen hBon) hν hA hδ
theorem caseH_of_not_G3oLex_LC16 (hR7 : RattlerFaceSeven) (hBon : Bonnesen) (hB42 : B42Pockets)
    (hG : ¬ G3oLex) :
    ∃ (ν : ℕ → ℕ) (A : ℕ → Finset R2d), Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      (∀ k, IsLexMinimalOptimum (ν k) (A k)) ∧
      Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
        Filter.atTop (nhds 0) ∧
      IsCaseH A :=
  caseH_of_not_G3oLex_LC15 hR7 hBon (c5aCaps_of_bonnesen hBon) hB42 rattlersPerFace
    (isoperimetric_of_bonnesen hBon) hG
end Erdos99Lean
end

section -- E99Hoop.SecOne.Cells
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc det2_pos_of_isSide IsLexMinimalOptimum IsNormalForm core
  diamPoints IsEdgeT primeEdges primeFaces leftFace IsLeftFace)
namespace E99Hoop.SecOne
def IsCell (A X : Finset R2d) : Prop :=
  X ⊆ core A ∧ InConvexPosition X ∧ Erdos99.cInterior X ∈ primeFaces A
noncomputable def cells (A : Finset R2d) : Finset (Finset R2d) := (core A).powerset.filter (IsCell A)
theorem mem_cells {A X : Finset R2d} : X ∈ cells A ↔ IsCell A X := by
  unfold cells
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
noncomputable def innerDarts (A : Finset R2d) : Finset (R2d × R2d) :=
  (core A ×ˢ core A).filter (fun p => (dist p.1 p.2 = 1 ∨ IsEdgeT A p.1 p.2) ∧ ¬ IsEdgeT A p.2 p.1)
theorem cVerts_injective : Function.Injective Erdos99.cVerts := by
  intro X Y h
  unfold Erdos99.cVerts at h
  exact Finset.image_injective Erdos99.toC.injective h
theorem IsCell.interior_nonempty {A X : Finset R2d} (hX : IsCell A X) :
    (interior (convexHull ℝ (Erdos99.cVerts X : Set ℂ))).Nonempty := by
  have h := hX.2.2
  rw [cInterior_eq] at h
  exact Erdos99Lean.face_nonempty h
theorem IsCell.three_le {A X : Finset R2d} (hX : IsCell A X) : 3 ≤ X.card := by
  have h := Erdos99.three_le_card_of_interior hX.interior_nonempty
  unfold Erdos99.cVerts at h
  rwa [Finset.card_image_of_injective _ Erdos99.toC.injective] at h
theorem isBounded_cInterior (X : Finset R2d) : Bornology.IsBounded (Erdos99.cInterior X) := by
  rw [cInterior_eq]
  exact ((Erdos99.cVerts X).finite_toSet.isCompact_convexHull ℝ).isBounded.subset interior_subset
theorem corners_unique {S S' : Finset ℂ} (hS : ∀ s ∈ S, s ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set ℂ)))
    (hS' : ∀ s ∈ S', s ∈ Set.extremePoints ℝ (convexHull ℝ (S' : Set ℂ)))
    (hne : (interior (convexHull ℝ (S : Set ℂ))).Nonempty)
    (he : interior (convexHull ℝ (S : Set ℂ)) = interior (convexHull ℝ (S' : Set ℂ))) : S = S' := by
  have hne' : (interior (convexHull ℝ (S' : Set ℂ))).Nonempty := he ▸ hne
  have h1 : convexHull ℝ (S : Set ℂ) = convexHull ℝ (S' : Set ℂ) := by
    rw [← (S.finite_toSet.isClosed_convexHull ℝ).closure_eq, ← (S'.finite_toSet.isClosed_convexHull ℝ).closure_eq,
      ← (convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hne,
      ← (convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hne', he]
  ext s
  constructor
  · intro hs
    have h2 := hS s hs
    rw [h1] at h2
    exact Finset.mem_coe.1 (extremePoints_convexHull_subset h2)
  · intro hs
    have h2 := hS' s hs
    rw [← h1] at h2
    exact Finset.mem_coe.1 (extremePoints_convexHull_subset h2)
theorem IsCell.unique {A X Y : Finset R2d} (hX : IsCell A X) (hY : IsCell A Y)
    (he : Erdos99.cInterior X = Erdos99.cInterior Y) : X = Y := by
  rw [cInterior_eq, cInterior_eq] at he
  exact cVerts_injective (corners_unique (inConvexPosition_iff.1 hX.2.1) (inConvexPosition_iff.1 hY.2.1)
    hX.interior_nonempty he)
section Lex
variable {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
include h
theorem exists_cell_of_face {F : Set ℂ} (hF : F ∈ primeFaces A) (hb : Bornology.IsBounded F) :
    ∃ X, IsCell A X ∧ F = Erdos99.cInterior X ∧
      EstablishedExternalResults.bdryEdges (primeEdges A) F = Erdos99.cSides (Erdos99.cVerts X) := by
  obtain ⟨S, hS, hext, hFS, hbd, -⟩ := h.b1.2.2 F hF hb
  have hc : Erdos99.cVerts (S.image Erdos99.toC.symm) = S := Erdos99.cVerts_image_symm S
  have hF' : F = Erdos99.cInterior (S.image Erdos99.toC.symm) := by rw [cInterior_eq, hc]; exact hFS
  refine ⟨S.image Erdos99.toC.symm, ⟨?_, ?_, hF' ▸ hF⟩, hF', by rw [hc]; exact hbd⟩
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    exact Erdos99.mem_cVerts.1 (hS hz)
  · rw [inConvexPosition_iff, hc]
    exact hext
theorem IsCell.bdry {X : Finset R2d} (hX : IsCell A X) :
    EstablishedExternalResults.bdryEdges (primeEdges A) (Erdos99.cInterior X) = Erdos99.cSides (Erdos99.cVerts X) := by
  obtain ⟨Y, hY, he, hbd⟩ := exists_cell_of_face h hX.2.2 (isBounded_cInterior X)
  rw [hbd, hX.unique hY he]
omit h in
theorem mem_cSides_cVerts {X : Finset R2d} {a b : R2d} :
    s(Erdos99.toC a, Erdos99.toC b) ∈ Erdos99.cSides (Erdos99.cVerts X) ↔ IsSide X a b ∨ IsSide X b a := by
  constructor
  · intro he
    obtain ⟨⟨p, q⟩, hpq, he'⟩ := Finset.mem_image.1 he
    have hs : Erdos99.IsCSide (Erdos99.cVerts X) p q := (Finset.mem_filter.1 hpq).2
    rcases Sym2.eq_iff.1 he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only at h1 h2
      rw [h1, h2] at hs
      exact Or.inl (isCSide_cVerts.1 hs)
    · simp only at h1 h2
      rw [h1, h2] at hs
      exact Or.inr (isCSide_cVerts.1 hs)
  · rintro (hs | hs)
    · have h1 := isCSide_cVerts.2 hs
      exact Finset.mem_image.2 ⟨(_, _), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1.1, h1.2.1⟩, h1⟩, rfl⟩
    · have h1 := isCSide_cVerts.2 hs
      exact Finset.mem_image.2 ⟨(_, _), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1.1, h1.2.1⟩, h1⟩, Sym2.eq_swap⟩
theorem IsCell.side_edge {X : Finset R2d} (hX : IsCell A X) {a b : R2d} (hs : IsSide X a b) :
    s(Erdos99.toC a, Erdos99.toC b) ∈ primeEdges A := by
  have h1 := mem_cSides_cVerts.2 (Or.inl hs)
  rw [← IsCell.bdry h hX] at h1
  exact (Finset.mem_filter.1 h1).1
theorem IsCell.leftFace_eq {X : Finset R2d} (hX : IsCell A X) {a b : R2d} (hs : IsSide X a b) :
    leftFace (Erdos99.cVerts (core A)) (primeEdges A) (Erdos99.toC a) (Erdos99.toC b) = Erdos99.cInterior X := by
  have hP := lex_plane h
  have he := IsCell.side_edge h hX hs
  have h1 := mem_cSides_cVerts.2 (Or.inl hs)
  rw [← IsCell.bdry h hX] at h1
  rcases (Erdos99Lean.mem_bdryEdges_iff hP he hX.2.2).1 h1 with h2 | h2
  · exact h2
  · exfalso
    obtain ⟨-, z, hz, ρ, hρ, hleft⟩ := Erdos99Lean.isLeftFace_leftFace hP (Erdos99Lean.swap_mem_edges he)
    have hab : Erdos99.toC a ≠ Erdos99.toC b := Erdos99Lean.ne_of_mem_edges hP he
    obtain ⟨y, hy, hyl⟩ := Erdos99Lean.exists_left_point hab.symm hz hρ
    have h3 := hleft y hy hyl
    rw [h2, cInterior_eq] at h3
    have h4 := Erdos99.side_pos (isCSide_cVerts.2 hs) h3
    rw [Erdos99.wc_im_swap] at h4
    linarith
theorem IsCell.side_of_leftFace {X : Finset R2d} (hX : IsCell A X) {a b : R2d}
    (he : s(Erdos99.toC a, Erdos99.toC b) ∈ primeEdges A)
    (hl : leftFace (Erdos99.cVerts (core A)) (primeEdges A) (Erdos99.toC a) (Erdos99.toC b) = Erdos99.cInterior X) :
    IsSide X a b := by
  have hP := lex_plane h
  have h1 := (Erdos99Lean.mem_bdryEdges_iff hP he hX.2.2).2 (Or.inl hl)
  rw [IsCell.bdry h hX] at h1
  rcases mem_cSides_cVerts.1 h1 with h2 | h2
  · exact h2
  · exfalso
    obtain ⟨-, z, hz, ρ, hρ, hleft⟩ := Erdos99Lean.isLeftFace_leftFace hP he
    have hab : Erdos99.toC a ≠ Erdos99.toC b := Erdos99Lean.ne_of_mem_edges hP he
    obtain ⟨y, hy, hyl⟩ := Erdos99Lean.exists_left_point hab hz hρ
    have h3 := hleft y hy hyl
    rw [hl, cInterior_eq] at h3
    have h4 := Erdos99.side_pos (isCSide_cVerts.2 h2) h3
    rw [Erdos99.wc_im_swap] at h4
    linarith
omit h in
theorem not_edgeT_of_side (hK : ∀ v w, IsEdgeT A v w → Erdos99.IsCcwHullSide (core A) v w)
    {X : Finset R2d} (hXc : X ⊆ core A) (hX : InConvexPosition X) (h3 : 3 ≤ X.card)
    {a b : R2d} (hs : IsSide X a b) : ¬ IsEdgeT A b a := by
  intro hba
  obtain ⟨c, hc, hca, hcb⟩ : ∃ c ∈ X, c ≠ a ∧ c ≠ b := by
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
  have h1 := det2_pos_of_isSide hX hs hc hca hcb
  have h2 := (hK b a hba).2.2.2 c (hXc hc)
  unfold Erdos99.det2 at h1 h2
  simp only [PiLp.sub_apply] at h1 h2
  linarith
theorem IsCell.side_mem {X : Finset R2d} (hX : IsCell A X) {a b : R2d} (hs : IsSide X a b) : (a, b) ∈ innerDarts A := by
  have hba := not_edgeT_of_side (fun v w => (isHull_iff h).2) hX.1 hX.2.1 hX.three_le hs
  refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hX.1 hs.1, hX.1 hs.2.1⟩, ?_, hba⟩
  rcases (mk_mem_primeEdges h).1 (IsCell.side_edge h hX hs) with h1 | h1 | h1
  · exact Or.inl h1.2.2
  · exact Or.inr h1
  · exact absurd h1 hba
theorem innerDart_edge {p : R2d × R2d} (hp : p ∈ innerDarts A) :
    s(Erdos99.toC p.1, Erdos99.toC p.2) ∈ primeEdges A := by
  obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hp
  obtain ⟨ha, hb⟩ := Finset.mem_product.1 h1
  rcases h2 with h2 | h2
  · exact (mk_mem_primeEdges h).2 (Or.inl ⟨ha, hb, h2⟩)
  · exact (mk_mem_primeEdges h).2 (Or.inr (Or.inl h2))
theorem IsCell.eq_of_side {X Y : Finset R2d} (hX : IsCell A X) (hY : IsCell A Y) {a b : R2d} (hs : IsSide X a b)
    (hs' : IsSide Y a b) : X = Y :=
  hX.unique hY ((IsCell.leftFace_eq h hX hs).symm.trans (IsCell.leftFace_eq h hY hs'))
variable (hn : 3 ≤ n)
include hn
theorem exists_unique_cell {p : R2d × R2d} (hp : p ∈ innerDarts A) : ∃! X, X ∈ cells A ∧ IsSide X p.1 p.2 := by
  have he := innerDart_edge h hp
  have hb := leftFace_bounded h hn he (Finset.mem_filter.1 hp).2.2
  obtain ⟨X, hX, hF, -⟩ := exists_cell_of_face h (Erdos99Lean.leftFace_mem_faces (lex_plane h) he) hb
  have hs := IsCell.side_of_leftFace h hX he hF
  exact ⟨X, ⟨mem_cells.2 hX, hs⟩, fun Y hY => IsCell.eq_of_side h (mem_cells.1 hY.1) hX hY.2 hs⟩
theorem biUnion_ccwSides : (cells A).biUnion ccwSides = innerDarts A := by
  ext p
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨X, hX, hp⟩
    exact IsCell.side_mem h (mem_cells.1 hX) (mem_ccwSides.1 hp)
  · intro hp
    obtain ⟨X, ⟨hX, hs⟩, -⟩ := exists_unique_cell h hn hp
    exact ⟨X, hX, mem_ccwSides.2 hs⟩
theorem sum_cells {M : Type*} [AddCommMonoid M] (f : R2d × R2d → M) :
    ∑ X ∈ cells A, ∑ p ∈ ccwSides X, f p = ∑ p ∈ innerDarts A, f p := by
  rw [← biUnion_ccwSides h hn, Finset.sum_biUnion]
  intro X hX Y hY hXY
  rw [Function.onFun, Finset.disjoint_left]
  intro p hp hp'
  exact hXY (IsCell.eq_of_side h (mem_cells.1 hX) (mem_cells.1 hY) (mem_ccwSides.1 hp) (mem_ccwSides.1 hp'))
omit hn in
theorem exists_unbounded_primeFace : ∃ f ∈ primeFaces A, ¬ Bornology.IsBounded f := by
  by_contra hno
  push Not at hno
  have hfin : (primeFaces A).Finite := EstablishedExternalResults.faces_finite (lex_plane h)
  have hb : Bornology.IsBounded (⋃ f ∈ primeFaces A, f) := (Bornology.isBounded_biUnion hfin).2 hno
  have hD := (Erdos99.isCompact_drawing (Erdos99.cVerts (core A)) (primeEdges A)).isBounded
  refine NormedSpace.unbounded_univ ℝ ℂ ((hb.union hD).subset fun z _ => ?_)
  by_cases hz : z ∈ EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (primeEdges A)
  · exact Or.inr hz
  · exact Or.inl (Set.mem_iUnion₂.2 ⟨_, EstablishedExternalResults.mem_faces_iff.2 ⟨z, hz, rfl⟩,
      mem_connectedComponentIn hz⟩)
omit hn in
theorem card_cells : (cells A).card + (core A).card = (primeEdges A).card + 1 := by
  obtain ⟨hfin, heul⟩ := EstablishedExternalResults.euler_formula (lex_plane h) h.b1.2.1
  obtain ⟨f0, hf0, hf0b⟩ := exists_unbounded_primeFace h
  have himg : (cells A).image Erdos99.cInterior = hfin.toFinset.erase f0 := by
    ext F
    rw [Finset.mem_image, Finset.mem_erase, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact ⟨fun he => hf0b (he ▸ isBounded_cInterior X), (mem_cells.1 hX).2.2⟩
    · rintro ⟨hne, hF⟩
      have hb : Bornology.IsBounded F := by
        by_contra hFb
        exact hne (Erdos99Lean.unbounded_face_unique hF hf0 hFb hf0b)
      obtain ⟨X, hX, he, -⟩ := exists_cell_of_face h hF hb
      exact ⟨X, mem_cells.2 hX, he.symm⟩
  have h1 : (cells A).card = (hfin.toFinset.erase f0).card := by
    rw [← himg, Finset.card_image_of_injOn]
    intro X hX Y hY he
    exact (mem_cells.1 hX).unique (mem_cells.1 hY) he
  rw [Finset.card_erase_of_mem (hfin.mem_toFinset.2 hf0), ← Set.ncard_eq_toFinset_card _ hfin] at h1
  have h2 : 0 < (EstablishedExternalResults.faces (Erdos99.cVerts (core A)) (primeEdges A)).ncard :=
    (Set.ncard_pos hfin).2 ⟨f0, hf0⟩
  have h3 : (Erdos99.cVerts (core A)).card = (core A).card := Finset.card_image_of_injective _ Erdos99.toC.injective
  rw [h3] at heul
  omega
end Lex
end E99Hoop.SecOne
end
