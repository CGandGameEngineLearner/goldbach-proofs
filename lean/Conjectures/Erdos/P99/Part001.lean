import Mathlib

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

section -- FC99
abbrev R2d := EuclideanSpace ℝ (Fin 2)

open Set Metric EuclideanGeometry

namespace Erdos99

def HasMinDist1 (A : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q ≥ 1) ∧
  (∃ p ∈ A, ∃ q ∈ A, dist p q = 1)

def FormsEquilateralTriangle (p q r : EuclideanSpace ℝ (Fin 2)) : Prop :=
  dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1

def erdos_99_prop : Prop :=
  ∀ᶠ n in Filter.atTop, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
    A.card = n → HasMinDist1 A →
    (IsMinOn (fun B : Finset (EuclideanSpace ℝ (Fin 2)) => diam (B : Set (EuclideanSpace ℝ (Fin 2))))
      {B : Finset (EuclideanSpace ℝ (Fin 2)) | B.card = n ∧ HasMinDist1 B} A) →
    ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, FormsEquilateralTriangle p q r

end Erdos99
end

section -- E99Hoop.Basic
open scoped EuclideanGeometry
open Real
namespace E99Hoop
noncomputable section
def e (α : ℝ) : R2d := !₂[Real.cos α, Real.sin α]
def J (v : R2d) : R2d := !₂[-v 1, v 0]
def cross (v w : R2d) : ℝ := v 0 * w 1 - v 1 * w 0
def rot (θ : ℝ) (v : R2d) : R2d := Real.cos θ • v + Real.sin θ • J v
@[simp] theorem e_zero_coord (α : ℝ) : e α 0 = Real.cos α := rfl
@[simp] theorem e_one_coord (α : ℝ) : e α 1 = Real.sin α := rfl
@[simp] theorem J_zero_coord (v : R2d) : J v 0 = -v 1 := rfl
@[simp] theorem J_one_coord (v : R2d) : J v 1 = v 0 := rfl
theorem ext2 {v w : R2d} (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
theorem inner_eq (v w : R2d) : inner ℝ v w = v 0 * w 0 + v 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
theorem norm_sq_eq (v : R2d) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  ring
theorem dist_sq_eq (p q : R2d) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq]
  rfl
@[simp] theorem norm_e (α : ℝ) : ‖e α‖ = 1 := by
  have h : ‖e α‖ ^ 2 = 1 := by
    rw [norm_sq_eq]
    simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
theorem e_add_pi (α : ℝ) : e (α + π) = -e α := by
  apply ext2 <;> simp [Real.cos_add_pi, Real.sin_add_pi]
theorem e_add_two_pi (α : ℝ) : e (α + 2 * π) = e α := by
  apply ext2 <;> simp
theorem e_add_int_two_pi (α : ℝ) (k : ℤ) : e (α + k * (2 * π)) = e α := by
  apply ext2 <;> simp
theorem inner_e_e (α β : ℝ) : inner ℝ (e α) (e β) = Real.cos (α - β) := by
  rw [inner_eq, Real.cos_sub]
  simp
theorem cross_e_e (α β : ℝ) : cross (e α) (e β) = Real.sin (β - α) := by
  rw [Real.sin_sub]
  simp [cross]
  ring
theorem J_e (α : ℝ) : J (e α) = e (α + π / 2) := by
  apply ext2 <;> simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
theorem exists_e_eq {v : R2d} (hv : ‖v‖ = 1) : ∃ α ∈ Set.Ioc (-π) π, v = e α := by
  have h : v 0 ^ 2 + v 1 ^ 2 = 1 := by rw [← norm_sq_eq, hv, one_pow]
  have hz : ‖(⟨v 0, v 1⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, show v 0 * v 0 + v 1 * v 1 = 1 by linarith [h, sq (v 0), sq (v 1)], Real.sqrt_one]
  have hne : (⟨v 0, v 1⟩ : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz
    exact zero_ne_one hz
  refine ⟨Complex.arg ⟨v 0, v 1⟩, Complex.arg_mem_Ioc _, ?_⟩
  apply ext2
  · rw [e_zero_coord, Complex.cos_arg hne, hz, div_one]
  · rw [e_one_coord, Complex.sin_arg, hz, div_one]
theorem J_add (v w : R2d) : J (v + w) = J v + J w := by
  apply ext2 <;> simp <;> ring
theorem J_smul (c : ℝ) (v : R2d) : J (c • v) = c • J v := by
  apply ext2 <;> simp
theorem J_neg (v : R2d) : J (-v) = -J v := by
  apply ext2 <;> simp
theorem J_sub (v w : R2d) : J (v - w) = J v - J w := by
  apply ext2 <;> simp <;> ring
@[simp] theorem J_zero : J 0 = 0 := by
  apply ext2 <;> simp
theorem J_J (v : R2d) : J (J v) = -v := by
  apply ext2 <;> simp
theorem inner_J_J (v w : R2d) : inner ℝ (J v) (J w) = inner ℝ v w := by
  simp only [inner_eq, J_zero_coord, J_one_coord]
  ring
theorem norm_J (v : R2d) : ‖J v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq, J_zero_coord, J_one_coord]
  ring
theorem inner_J_left (v w : R2d) : inner ℝ (J v) w = cross v w := by
  simp only [inner_eq, J_zero_coord, J_one_coord, cross]
  ring
theorem inner_J_self (v : R2d) : inner ℝ v (J v) = 0 := by
  simp only [inner_eq, J_zero_coord, J_one_coord]
  ring
theorem cross_self (v : R2d) : cross v v = 0 := by simp [cross, mul_comm]
theorem cross_swap (v w : R2d) : cross w v = -cross v w := by simp only [cross]; ring
theorem cross_add_left (u v w : R2d) : cross (u + v) w = cross u w + cross v w := by simp [cross]; ring
theorem cross_add_right (u v w : R2d) : cross u (v + w) = cross u v + cross u w := by simp [cross]; ring
theorem cross_smul_left (c : ℝ) (v w : R2d) : cross (c • v) w = c * cross v w := by simp [cross]; ring
theorem cross_smul_right (c : ℝ) (v w : R2d) : cross v (c • w) = c * cross v w := by simp [cross]; ring
theorem rot_e (θ α : ℝ) : rot θ (e α) = e (α + θ) := by
  apply ext2 <;> simp [rot, Real.cos_add, Real.sin_add] <;> ring
theorem rot_add (θ : ℝ) (v w : R2d) : rot θ (v + w) = rot θ v + rot θ w := by
  simp only [rot, J_add, smul_add]
  abel
theorem rot_sub (θ : ℝ) (v w : R2d) : rot θ (v - w) = rot θ v - rot θ w := by
  simp only [rot, J_sub, smul_sub]
  abel
theorem rot_smul (θ c : ℝ) (v : R2d) : rot θ (c • v) = c • rot θ v := by
  simp only [rot, J_smul, smul_add, smul_comm c]
theorem norm_rot (θ : ℝ) (v : R2d) : ‖rot θ v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq]
  simp only [rot, PiLp.add_apply, PiLp.smul_apply, J_zero_coord, J_one_coord, smul_eq_mul]
  nlinarith [Real.sin_sq_add_cos_sq θ]
theorem dist_rot (θ : ℝ) (p q : R2d) : dist (rot θ p) (rot θ q) = dist p q := by
  rw [dist_eq_norm, dist_eq_norm, ← rot_sub, norm_rot]
def Sep (X : Set R2d) : Prop := ∀ p ∈ X, ∀ q ∈ X, p ≠ q → 1 ≤ dist p q
theorem Sep.mono {X Y : Set R2d} (h : Sep Y) (hXY : X ⊆ Y) : Sep X :=
  fun p hp q hq hne => h p (hXY hp) q (hXY hq) hne
theorem Sep.eq_of_dist_lt {X : Set R2d} (h : Sep X) {p q : R2d} (hp : p ∈ X) (hq : q ∈ X) (hd : dist p q < 1) : p = q := by
  by_contra hne
  exact absurd (h p hp q hq hne) (not_le.2 hd)
theorem Sep.image {X : Set R2d} (h : Sep X) {f : R2d → R2d} (hf : ∀ p q, dist (f p) (f q) = dist p q) : Sep (f '' X) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
  rw [hf]
  exact h p hp q hq (fun h' => hne (by rw [h']))
theorem Sep.finite_inter {X U : Set R2d} (h : Sep X) (hU : Bornology.IsBounded U) : (X ∩ U).Finite := by
  have hc : IsCompact (closure U) := hU.isCompact_closure
  obtain ⟨t, -, ht, hcov⟩ := hc.finite_cover_balls (show (0 : ℝ) < 1 / 2 by norm_num)
  have hsub : X ∩ U ⊆ ⋃ c ∈ t, (X ∩ Metric.ball c (1 / 2)) := by
    rintro x ⟨hx, hxU⟩
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 (hcov (subset_closure hxU))
    exact Set.mem_iUnion₂.2 ⟨c, hc, hx, hxc⟩
  refine (ht.biUnion fun c _ => Set.Subsingleton.finite ?_).subset hsub
  rintro p ⟨hp, hpc⟩ q ⟨hq, hqc⟩
  refine h.eq_of_dist_lt hp hq ?_
  have h1 := dist_triangle_right p q c
  rw [Metric.mem_ball] at hpc hqc
  linarith
def unitLattice (θ : ℝ) (o : R2d) : Set R2d :=
  {p | ∃ a b : ℤ, p = o + ((a : ℝ) • e θ + (b : ℝ) • e (θ + π / 3))}
def IsUnitLattice (Λ : Set R2d) : Prop := ∃ θ o, Λ = unitLattice θ o
def latVec (θ : ℝ) : AddSubgroup R2d :=
  { carrier := {v | ∃ a b : ℤ, v = (a : ℝ) • e θ + (b : ℝ) • e (θ + π / 3)}
    zero_mem' := ⟨0, 0, by simp⟩, add_mem' := by
      rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
      refine ⟨a + c, b + d, ?_⟩
      push_cast
      module
    neg_mem' := by
      rintro _ ⟨a, b, rfl⟩
      refine ⟨-a, -b, ?_⟩
      push_cast
      module }
theorem mem_unitLattice {θ : ℝ} {o p : R2d} :
    p ∈ unitLattice θ o ↔ ∃ a b : ℤ, p = o + ((a : ℝ) • e θ + (b : ℝ) • e (θ + π / 3)) := Iff.rfl
theorem mem_latVec {θ : ℝ} {v : R2d} :
    v ∈ latVec θ ↔ ∃ a b : ℤ, v = (a : ℝ) • e θ + (b : ℝ) • e (θ + π / 3) := Iff.rfl
theorem mem_unitLattice_iff_sub {θ : ℝ} {o p : R2d} : p ∈ unitLattice θ o ↔ p - o ∈ latVec θ := by
  rw [mem_unitLattice, mem_latVec]
  simp only [sub_eq_iff_eq_add']
theorem self_mem_unitLattice (θ : ℝ) (o : R2d) : o ∈ unitLattice θ o := by
  rw [mem_unitLattice_iff_sub, sub_self]
  exact zero_mem _
theorem isUnitLattice_unitLattice (θ : ℝ) (o : R2d) : IsUnitLattice (unitLattice θ o) := ⟨θ, o, rfl⟩
theorem unitLattice_eq_of_mem {θ : ℝ} {o o' : R2d} (h : o' ∈ unitLattice θ o) : unitLattice θ o' = unitLattice θ o := by
  rw [mem_unitLattice_iff_sub] at h
  ext p
  rw [mem_unitLattice_iff_sub, mem_unitLattice_iff_sub]
  constructor
  · intro hp
    have := add_mem hp h
    rwa [sub_add_sub_cancel] at this
  · intro hp
    have := sub_mem hp h
    rwa [sub_sub_sub_cancel_right] at this
theorem sub_mem_latVec {θ : ℝ} {o p q : R2d} (hp : p ∈ unitLattice θ o) (hq : q ∈ unitLattice θ o) : p - q ∈ latVec θ := by
  rw [mem_unitLattice_iff_sub] at hp hq
  have := sub_mem hp hq
  rwa [sub_sub_sub_cancel_right] at this
theorem add_mem_unitLattice {θ : ℝ} {o p v : R2d} (hp : p ∈ unitLattice θ o) (hv : v ∈ latVec θ) : p + v ∈ unitLattice θ o := by
  rw [mem_unitLattice_iff_sub] at hp ⊢
  have := add_mem hp hv
  rwa [sub_add_eq_add_sub] at this
theorem e_add_two_pi_div_three (θ : ℝ) : e (θ + π / 3 + π / 3) = e (θ + π / 3) - e θ := by
  apply ext2
  · simp only [e_zero_coord, PiLp.sub_apply]
    rw [Real.cos_add (θ + π / 3), Real.cos_add θ, Real.sin_add θ, Real.cos_pi_div_three, Real.sin_pi_div_three]
    linear_combination (-(Real.cos θ) / 4) * Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  · simp only [e_one_coord, PiLp.sub_apply]
    rw [Real.sin_add (θ + π / 3), Real.cos_add θ, Real.sin_add θ, Real.cos_pi_div_three, Real.sin_pi_div_three]
    linear_combination (-(Real.sin θ) / 4) * Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
theorem latVec_add_pi_div_three (θ : ℝ) : latVec (θ + π / 3) = latVec θ := by
  ext v
  rw [mem_latVec, mem_latVec, e_add_two_pi_div_three]
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨-b, a + b, ?_⟩
    push_cast
    module
  · rintro ⟨a, b, rfl⟩
    refine ⟨a + b, -a, ?_⟩
    push_cast
    module
theorem unitLattice_add_pi_div_three (θ : ℝ) (o : R2d) : unitLattice (θ + π / 3) o = unitLattice θ o := by
  ext p
  rw [mem_unitLattice_iff_sub, mem_unitLattice_iff_sub, latVec_add_pi_div_three]
theorem latVec_add_int_mul (θ : ℝ) (k : ℤ) : latVec (θ + k * (π / 3)) = latVec θ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [← ih, ← latVec_add_pi_div_three (θ + ((n : ℤ) : ℝ) * (π / 3))]
    congr 1
    push_cast
    ring
  | pred n ih =>
    rw [← ih, ← latVec_add_pi_div_three (θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (π / 3))]
    congr 1
    push_cast
    ring
theorem unitLattice_add_int_mul (θ : ℝ) (o : R2d) (k : ℤ) : unitLattice (θ + k * (π / 3)) o = unitLattice θ o := by
  ext p
  rw [mem_unitLattice_iff_sub, mem_unitLattice_iff_sub, latVec_add_int_mul]
theorem e_mem_latVec (θ : ℝ) (k : ℤ) : e (θ + k * (π / 3)) ∈ latVec θ := by
  rw [← latVec_add_int_mul θ k]
  exact ⟨1, 0, by simp⟩
theorem add_mem_unitLattice_add {θ : ℝ} {o p : R2d} (v : R2d) : p + v ∈ unitLattice θ (o + v) ↔ p ∈ unitLattice θ o := by
  rw [mem_unitLattice_iff_sub, mem_unitLattice_iff_sub, add_sub_add_right_eq_sub]
theorem rot_mem_unitLattice {θ : ℝ} {o p : R2d} (β : ℝ) (hp : p ∈ unitLattice θ o) : rot β p ∈ unitLattice (θ + β) (rot β o) := by
  obtain ⟨a, b, rfl⟩ := hp
  refine ⟨a, b, ?_⟩
  rw [rot_add, rot_add, rot_smul, rot_smul, rot_e, rot_e, add_right_comm θ (π / 3) β]
theorem norm_sq_lat (θ a b : ℝ) : ‖a • e θ + b • e (θ + π / 3)‖ ^ 2 = a ^ 2 + a * b + b ^ 2 := by
  have h : Real.cos θ * Real.cos (θ + π / 3) + Real.sin θ * Real.sin (θ + π / 3) = 1 / 2 := by
    rw [← Real.cos_sub, show θ - (θ + π / 3) = -(π / 3) by ring, Real.cos_neg, Real.cos_pi_div_three]
  rw [norm_sq_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, e_zero_coord, e_one_coord, smul_eq_mul]
  linear_combination a ^ 2 * Real.sin_sq_add_cos_sq θ + b ^ 2 * Real.sin_sq_add_cos_sq (θ + π / 3) + 2 * a * b * h
theorem lat_coord_unique {θ a b c d : ℝ} (h : a • e θ + b • e (θ + π / 3) = c • e θ + d • e (θ + π / 3)) : a = c ∧ b = d := by
  have h1 : (a - c) • e θ + (b - d) • e (θ + π / 3) = 0 := by
    rw [sub_smul, sub_smul, ← sub_eq_zero.2 h]
    abel
  have h2 := norm_sq_lat θ (a - c) (b - d)
  rw [h1, norm_zero] at h2
  constructor <;> nlinarith [sq_nonneg (a - c + (b - d)), sq_nonneg (a - c), sq_nonneg (b - d)]
theorem one_le_norm_of_mem_latVec {θ : ℝ} {v : R2d} (hv : v ∈ latVec θ) (h0 : v ≠ 0) : 1 ≤ ‖v‖ := by
  obtain ⟨a, b, rfl⟩ := hv
  have h1 := norm_sq_lat θ a b
  have h2 : (0 : ℤ) < a ^ 2 + a * b + b ^ 2 := by
    by_contra hle
    have hs : a ^ 2 + a * b + b ^ 2 ≤ 0 := not_lt.1 hle
    have ha : a = 0 := by
      have : a ^ 2 ≤ 0 := by nlinarith [sq_nonneg (a + b), sq_nonneg (a + 2 * b)]
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg a))
    have hb : b = 0 := by
      rw [ha] at hs
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg b))
    exact h0 (by simp [ha, hb])
  have h3 : (1 : ℝ) ≤ (a : ℝ) ^ 2 + a * b + (b : ℝ) ^ 2 := by exact_mod_cast h2
  rw [← h1] at h3
  exact (one_le_sq_iff₀ (norm_nonneg _)).1 h3
theorem sep_unitLattice (θ : ℝ) (o : R2d) : Sep (unitLattice θ o) := by
  intro p hp q hq hne
  rw [dist_eq_norm]
  exact one_le_norm_of_mem_latVec (sub_mem_latVec hp hq) (sub_ne_zero.2 hne)
theorem IsUnitLattice.sep {Λ : Set R2d} (h : IsUnitLattice Λ) : Sep Λ := by
  obtain ⟨θ, o, rfl⟩ := h
  exact sep_unitLattice θ o
theorem exists_e_of_mem_latVec {θ : ℝ} {v : R2d} (hv : v ∈ latVec θ) (h1 : ‖v‖ = 1) : ∃ k : ℕ, k < 6 ∧ v = e (θ + k * (π / 3)) := by
  obtain ⟨a, b, rfl⟩ := hv
  have h2 := norm_sq_lat θ a b
  rw [h1, one_pow] at h2
  have h3 : a ^ 2 + a * b + b ^ 2 = 1 := by exact_mod_cast h2.symm
  have ha : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg (a + 2 * b)]
  have hb : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * a + b)]
  have ha1 : -1 ≤ a ∧ a ≤ 1 := abs_le.1 (by rwa [← sq_le_one_iff_abs_le_one])
  have hb1 : -1 ≤ b ∧ b ≤ 1 := abs_le.1 (by rwa [← sq_le_one_iff_abs_le_one])
  have e2 := e_add_two_pi_div_three θ
  have e3 : e (θ + 3 * (π / 3)) = -e θ := by rw [show θ + 3 * (π / 3) = θ + π by ring, e_add_pi]
  have e4 : e (θ + 4 * (π / 3)) = -e (θ + π / 3) := by rw [show θ + 4 * (π / 3) = θ + π / 3 + π by ring, e_add_pi]
  have e5 : e (θ + 5 * (π / 3)) = -(e (θ + π / 3) - e θ) := by
    rw [show θ + 5 * (π / 3) = θ + π / 3 + π / 3 + π by ring, e_add_pi, e2]
  obtain ⟨ha1, ha2⟩ := ha1
  obtain ⟨hb1, hb2⟩ := hb1
  interval_cases a <;> interval_cases b <;> norm_num at h3
  · exact ⟨3, by norm_num, by push_cast; rw [e3]; module⟩
  · exact ⟨2, by norm_num, by push_cast; rw [show θ + 2 * (π / 3) = θ + π / 3 + π / 3 by ring, e2]; module⟩
  · exact ⟨4, by norm_num, by push_cast; rw [e4]; module⟩
  · exact ⟨1, by norm_num, by push_cast; rw [one_mul]; module⟩
  · exact ⟨5, by norm_num, by push_cast; rw [e5]; module⟩
  · exact ⟨0, by norm_num, by push_cast; rw [zero_mul, add_zero]; module⟩
def dualLat (θ : ℝ) : AddSubgroup R2d :=
  { carrier := {k | ∀ v ∈ latVec θ, ∃ n : ℤ, inner ℝ k v = n}
    zero_mem' := fun v _ => ⟨0, by simp⟩, add_mem' := by
      intro k l hk hl v hv
      obtain ⟨m, hm⟩ := hk v hv
      obtain ⟨n, hn⟩ := hl v hv
      exact ⟨m + n, by rw [inner_add_left, hm, hn]; push_cast; ring⟩
    neg_mem' := by
      intro k hk v hv
      obtain ⟨m, hm⟩ := hk v hv
      exact ⟨-m, by rw [inner_neg_left, hm]; push_cast; ring⟩ }
theorem mem_dualLat {θ : ℝ} {k : R2d} : k ∈ dualLat θ ↔ ∀ v ∈ latVec θ, ∃ n : ℤ, inner ℝ k v = n := Iff.rfl
theorem mem_dualLat_iff {θ : ℝ} {k : R2d} :
    k ∈ dualLat θ ↔ (∃ m : ℤ, inner ℝ k (e θ) = m) ∧ ∃ n : ℤ, inner ℝ k (e (θ + π / 3)) = n := by
  constructor
  · intro h
    exact ⟨h _ ⟨1, 0, by simp⟩, h _ ⟨0, 1, by simp⟩⟩
  · rintro ⟨⟨m, hm⟩, n, hn⟩ v ⟨a, b, rfl⟩
    refine ⟨a * m + b * n, ?_⟩
    rw [inner_add_right, inner_smul_right, inner_smul_right, hm, hn]
    push_cast
    ring
def tiltDist (α β : ℝ) : ℝ := ‖((α - β : ℝ) : AddCircle (π / 3))‖
theorem tiltDist_nonneg (α β : ℝ) : 0 ≤ tiltDist α β := norm_nonneg _
@[simp] theorem tiltDist_self (α : ℝ) : tiltDist α α = 0 := by simp [tiltDist]
theorem tiltDist_comm (α β : ℝ) : tiltDist α β = tiltDist β α := by
  rw [tiltDist, tiltDist, ← neg_sub β α, AddCircle.coe_neg, norm_neg]
theorem tiltDist_triangle (α β γ : ℝ) : tiltDist α γ ≤ tiltDist α β + tiltDist β γ := by
  rw [tiltDist, tiltDist, tiltDist, ← sub_add_sub_cancel α β γ, AddCircle.coe_add]
  exact norm_add_le _ _
theorem tiltDist_le_abs (α β : ℝ) : tiltDist α β ≤ |α - β| := by
  have h := AddCircle.norm_eq (p := π / 3) (x := α - β)
  rw [tiltDist, h]
  have h1 := round_le ((π / 3)⁻¹ * (α - β)) 0
  have hp : (0 : ℝ) < π / 3 := by positivity
  have h2 : α - β - (round ((π / 3)⁻¹ * (α - β)) : ℝ) * (π / 3) =
      ((π / 3)⁻¹ * (α - β) - (round ((π / 3)⁻¹ * (α - β)) : ℝ)) * (π / 3) := by
    field_simp
  rw [h2, abs_mul, abs_of_pos hp]
  calc _ ≤ |(π / 3)⁻¹ * (α - β) - ((0 : ℤ) : ℝ)| * (π / 3) := by gcongr
    _ = |α - β| := by
      rw [Int.cast_zero, sub_zero, abs_mul, abs_of_pos (inv_pos.2 hp)]
      field_simp
def GoodTilt (τ : ℝ) : Prop := ∀ v ∈ latVec τ, v 1 = 0 → v = 0
def Fits (L Y U : Set R2d) (σ m : ℝ) : Prop :=
  ∃ B B' : Finset R2d, (B.card : ℝ) ≤ m ∧ (B'.card : ℝ) ≤ m ∧
    (∀ y ∈ Y ∩ U, y ∉ B → ∃ x ∈ L, dist y x ≤ σ) ∧ (∀ x ∈ L ∩ U, x ∉ B' → ∃ y ∈ Y, dist x y ≤ σ)
theorem Fits.mono {L Y U V : Set R2d} {σ m σ' m' : ℝ} (h : Fits L Y U σ m) (hV : V ⊆ U) (hσ : σ ≤ σ') (hm : m ≤ m') :
    Fits L Y V σ' m' := by
  obtain ⟨B, B', h1, h2, h3, h4⟩ := h
  refine ⟨B, B', h1.trans hm, h2.trans hm, fun y hy hB => ?_, fun x hx hB => ?_⟩
  · obtain ⟨x, hx, hd⟩ := h3 y ⟨hy.1, hV hy.2⟩ hB
    exact ⟨x, hx, hd.trans hσ⟩
  · obtain ⟨y, hy', hd⟩ := h4 x ⟨hx.1, hV hx.2⟩ hB
    exact ⟨y, hy', hd.trans hσ⟩
theorem fits_self (L U : Set R2d) : Fits L L U 0 0 :=
  ⟨∅, ∅, by simp, by simp, fun y hy _ => ⟨y, hy.1, by simp⟩, fun x hx _ => ⟨x, hx.1, by simp⟩⟩
def triArea (p q r : R2d) : ℝ := |cross (q - p) (r - p)| / 2
def Ccw (p q r : R2d) : Prop := 0 < cross (q - p) (r - p)
def Admissible (p q r : R2d) : Prop :=
  1 ≤ dist p q ∧ 1 ≤ dist q r ∧ 1 ≤ dist r p ∧ ∃ c : R2d, ∃ ρ : ℝ, ρ ≤ 1 ∧ dist p c = ρ ∧ dist q c = ρ ∧ dist r c = ρ
def ex (p q r : R2d) : ℝ := triArea p q r - √3 / 4
theorem triArea_nonneg (p q r : R2d) : 0 ≤ triArea p q r := by unfold triArea; positivity
theorem cross_rotate (p q r : R2d) : cross (r - q) (p - q) = cross (q - p) (r - p) := by
  simp only [cross, PiLp.sub_apply]
  ring
theorem cross_flip (p q r : R2d) : cross (r - p) (q - p) = -cross (q - p) (r - p) := cross_swap _ _
theorem triArea_rotate (p q r : R2d) : triArea q r p = triArea p q r := by rw [triArea, triArea, cross_rotate]
theorem triArea_flip (p q r : R2d) : triArea p r q = triArea p q r := by rw [triArea, triArea, cross_flip, abs_neg]
theorem ex_rotate (p q r : R2d) : ex q r p = ex p q r := by rw [ex, ex, triArea_rotate]
theorem ex_flip (p q r : R2d) : ex p r q = ex p q r := by rw [ex, ex, triArea_flip]
theorem Ccw.rotate {p q r : R2d} (h : Ccw p q r) : Ccw q r p := by unfold Ccw at *; rwa [cross_rotate]
theorem Ccw.triArea_eq {p q r : R2d} (h : Ccw p q r) : triArea p q r = cross (q - p) (r - p) / 2 := by
  rw [triArea, abs_of_pos h]
theorem Admissible.rotate {p q r : R2d} (h : Admissible p q r) : Admissible q r p := by
  obtain ⟨h1, h2, h3, c, ρ, hρ, hp, hq, hr⟩ := h
  exact ⟨h2, h3, h1, c, ρ, hρ, hq, hr, hp⟩
theorem Admissible.flip {p q r : R2d} (h : Admissible p q r) : Admissible p r q := by
  obtain ⟨h1, h2, h3, c, ρ, hρ, hp, hq, hr⟩ := h
  exact ⟨by rwa [dist_comm], by rwa [dist_comm], by rwa [dist_comm], c, ρ, hρ, hp, hr, hq⟩
theorem sixteen_triArea_sq (p q r : R2d) :
    16 * triArea p q r ^ 2 = 4 * dist p q ^ 2 * dist r p ^ 2 - (dist p q ^ 2 + dist r p ^ 2 - dist q r ^ 2) ^ 2 := by
  rw [triArea, div_pow, sq_abs, dist_sq_eq, dist_sq_eq, dist_sq_eq]
  simp only [cross, PiLp.sub_apply]
  ring
theorem triArea_congr {p q r p' q' r' : R2d} (h1 : dist p q = dist p' q') (h2 : dist q r = dist q' r') (h3 : dist r p = dist r' p') :
    triArea p q r = triArea p' q' r' := by
  have h := sixteen_triArea_sq p q r
  rw [h1, h2, h3, ← sixteen_triArea_sq] at h
  exact (sq_eq_sq₀ (triArea_nonneg _ _ _) (triArea_nonneg _ _ _)).1 (by linarith)
theorem triArea_isometry (f : R2d → R2d) (hf : ∀ p q, dist (f p) (f q) = dist p q) (p q r : R2d) :
    triArea (f p) (f q) (f r) = triArea p q r := triArea_congr (hf _ _) (hf _ _) (hf _ _)
theorem ex_isometry (f : R2d → R2d) (hf : ∀ p q, dist (f p) (f q) = dist p q) (p q r : R2d) :
    ex (f p) (f q) (f r) = ex p q r := by rw [ex, ex, triArea_isometry f hf]
theorem Admissible.map (f : R2d → R2d) (hf : ∀ p q, dist (f p) (f q) = dist p q) {p q r : R2d} (h : Admissible p q r) :
    Admissible (f p) (f q) (f r) := by
  obtain ⟨h1, h2, h3, c, ρ, hρ, hp, hq, hr⟩ := h
  exact ⟨by rwa [hf], by rwa [hf], by rwa [hf], f c, ρ, hρ, by rwa [hf], by rwa [hf], by rwa [hf]⟩
def triVol (T : Finset R2d) : ℝ := (MeasureTheory.volume (convexHull ℝ (T : Set R2d))).toReal
def exF (T : Finset R2d) : ℝ := triVol T - √3 / 4
def AdmissibleF (T : Finset R2d) : Prop := ∃ p q r : R2d, (T : Set R2d) = {p, q, r} ∧ Admissible p q r
structure IsDelaunay (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) : Prop where
  triple : ∀ T ∈ 𝒯, T ⊆ Y ∧ T.card = 3 ∧ (interior (convexHull ℝ (T : Set R2d))).Nonempty
  cover : ⋃ T ∈ 𝒯, convexHull ℝ (T : Set R2d) = convexHull ℝ (Y : Set R2d)
  disj : ∀ S ∈ 𝒯, ∀ T ∈ 𝒯, S ≠ T → Disjoint (interior (convexHull ℝ (S : Set R2d))) (interior (convexHull ℝ (T : Set R2d)))
  empty : ∀ T ∈ 𝒯, ∀ (c : R2d) (r : ℝ), (∀ t ∈ T, dist t c = r) → ∀ y ∈ Y, r ≤ dist y c
def Ex (𝒯 : Finset (Finset R2d)) : ℝ := ∑ T ∈ 𝒯, exF T
def IsWallBelow (Λ X : Set R2d) (T : ℝ) : Prop :=
  Sep X ∧ (∀ p ∈ X, p 1 ≤ 0) ∧ ∀ p : R2d, p 1 < -T → (p ∈ X ↔ p ∈ Λ)
theorem IsWallBelow.mono {Λ X : Set R2d} {T T' : ℝ} (h : IsWallBelow Λ X T) (hT : T ≤ T') : IsWallBelow Λ X T' :=
  ⟨h.1, h.2.1, fun p hp => h.2.2 p (by linarith)⟩
def ramp (T K d : ℝ) : ℝ := max 0 (min 1 ((T + K - d) / K))
theorem ramp_nonneg (T K d : ℝ) : 0 ≤ ramp T K d := le_max_left _ _
theorem ramp_le_one (T K d : ℝ) : ramp T K d ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem ramp_eq_one {T K d : ℝ} (hK : 0 < K) (hd : d ≤ T) : ramp T K d = 1 := by
  have h : 1 ≤ (T + K - d) / K := by
    rw [le_div_iff₀ hK]
    linarith
  rw [ramp, min_eq_left h, max_eq_right zero_le_one]
theorem ramp_eq_zero {T K d : ℝ} (hK : 0 < K) (hd : T + K ≤ d) : ramp T K d = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hK.le))
def strip (X : Set R2d) (s N D : ℝ) : Set R2d := {p ∈ X | s ≤ p 0 ∧ p 0 < s + N ∧ -D ≤ p 1}
def stretchCost (X : Set R2d) (T K s N : ℝ) : ℝ :=
  N * (√3 / 4 + T + K / 2) - √3 / 2 * ∑ᶠ p ∈ strip X s N (T + K), ramp T K (-p 1)
def CostLE (Λ X : Set R2d) (c : ℝ) : Prop :=
  ∀ δ > 0, ∀ M : ℝ, ∃ T K s N : ℝ, 0 ≤ T ∧ 0 < K ∧ 0 < N ∧ M ≤ K ∧ M * (T + K + 1) ≤ N ∧ IsWallBelow Λ X T ∧
    stretchCost X T K s N ≤ (c + δ) * N
def wallCosts (τ : ℝ) : Set ℝ := {c | ∃ (o : R2d) (X : Set R2d), CostLE (unitLattice τ o) X c}
def w (τ : ℝ) : ℝ := sInf (wallCosts τ)
def HasRow (X : Set R2d) : Prop := ∀ m : ℤ, (!₂[(m : ℝ), 0] : R2d) ∈ X
def rimCosts (τ : ℝ) : Set ℝ := {c | ∃ (o : R2d) (X : Set R2d), HasRow X ∧ CostLE (unitLattice τ o) X c}
def eRim (τ : ℝ) : ℝ := sInf (rimCosts τ)
def cStar : ℝ := eRim (π / 6)
def WallBound (τ c : ℝ) : Prop :=
  ∀ δ > 0, ∃ K₀ C : ℝ, ∀ (N K T : ℝ) (o : R2d) (X : Set R2d), 0 < N → 0 < K → K₀ ≤ K → 0 ≤ T → Sep X → (∀ p ∈ X, p 1 ≤ 0) →
    (∀ p : R2d, 0 ≤ p 0 → p 0 < N → -(T + K) ≤ p 1 → p 1 < -T → (p ∈ X ↔ p ∈ unitLattice τ o)) →
    (c - δ) * N - C * (T + K + 1) ≤ stretchCost X T K 0 N
def RowBound (τ c : ℝ) : Prop :=
  ∀ δ > 0, ∃ K₀ C : ℝ, ∀ (N K T : ℝ) (o : R2d) (X : Set R2d), 0 < N → 0 < K → K₀ ≤ K → 0 ≤ T → Sep X → (∀ p ∈ X, p 1 ≤ 0) →
    (∀ m : ℤ, 0 ≤ (m : ℝ) → (m : ℝ) < N → (!₂[(m : ℝ), 0] : R2d) ∈ X) →
    (∀ p : R2d, 0 ≤ p 0 → p 0 < N → -(T + K) ≤ p 1 → p 1 < -T → (p ∈ X ↔ p ∈ unitLattice τ o)) →
    (c - δ) * N - C * (T + K + 1) ≤ stretchCost X T K 0 N
theorem WallBound.rowBound {τ c : ℝ} (h : WallBound τ c) : RowBound τ c := by
  intro δ hδ
  obtain ⟨K₀, C, h⟩ := h δ hδ
  exact ⟨K₀, C, fun N K T o X hN hK hK0 hT hs hy _ hl => h N K T o X hN hK hK0 hT hs hy hl⟩
theorem rimCosts_subset (τ : ℝ) : rimCosts τ ⊆ wallCosts τ := fun _ ⟨o, X, _, h⟩ => ⟨o, X, h⟩
end
end E99Hoop
end

section -- Erdos99Lean.BandSplit
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean.BandSplit
noncomputable section
abbrev Tri := Fin 3 → R2d
theorem coord_sub (x y : R2d) (i : Fin 2) : (x - y) i = x i - y i := rfl
theorem coord_add (x y : R2d) (i : Fin 2) : (x + y) i = x i + y i := rfl
theorem dist_sq_coord (x y : R2d) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
theorem inner_coord (x y : R2d) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring
def cross (v w : R2d) : ℝ := v 0 * w 1 - v 1 * w 0
def area (t : Tri) : ℝ := |cross (t 1 - t 0) (t 2 - t 0)| / 2
def ex (t : Tri) : ℝ := area t - Real.sqrt 3 / 4
def longest (t : Tri) : ℝ := max (max (dist (t 0) (t 1)) (dist (t 1) (t 2))) (dist (t 2) (t 0))
def InT1 (t : Tri) : Prop :=
  (∀ i j : Fin 3, i ≠ j → 1 ≤ dist (t i) (t j)) ∧ ∃ O : R2d, ∃ R : ℝ, R ≤ 1 ∧ ∀ i, dist O (t i) = R
def Obtuse (t : Tri) : Prop :=
  inner ℝ (t 1 - t 0) (t 2 - t 0) < 0 ∨ inner ℝ (t 2 - t 1) (t 0 - t 1) < 0 ∨
    inner ℝ (t 0 - t 2) (t 1 - t 2) < 0
def Bad (τ₀ : ℝ) (t : Tri) : Prop := Obtuse t ∨ τ₀ < ex t
def Dirty (τ₀ : ℝ) (t : Tri) : Prop := τ₀ ≤ ex t
def kappa (τ₀ : ℝ) : ℝ := τ₀ / (Real.sqrt 3 + 4 * τ₀)
def proj (u x : R2d) : ℝ := inner ℝ x u
def lo (u : R2d) (t : Tri) : ℝ := min (min (proj u (t 0)) (proj u (t 1))) (proj u (t 2))
def hi (u : R2d) (t : Tri) : ℝ := max (max (proj u (t 0)) (proj u (t 1))) (proj u (t 2))
def width (u : R2d) (t : Tri) : ℝ := hi u t - lo u t
def HasVertex (t : Tri) (x : R2d) : Prop := ∃ i, t i = x
def SharesVertex (s t : Tri) : Prop := ∃ i j, s i = t j
def SharesEdge (s t : Tri) : Prop :=
  ∃ x y : R2d, x ≠ y ∧ HasVertex s x ∧ HasVertex s y ∧ HasVertex t x ∧ HasVertex t y
def TwoPerEdge (D : Set Tri) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, a ≠ b → b ≠ c → a ≠ c → ∀ x y : R2d, x ≠ y →
    ¬ (HasVertex a x ∧ HasVertex a y ∧ HasVertex b x ∧ HasVertex b y ∧ HasVertex c x ∧ HasVertex c y)
def shift (t : Tri) (v : R2d) : Tri := fun k => t k + v
def IsWrapChain (X : Set Tri) (P : R2d) (m : ℕ) (T : ℕ → Tri) (n : ℤ) : Prop :=
  n ≠ 0 ∧ (∀ l ≤ m, T l ∈ X) ∧ (∀ l < m, SharesVertex (T l) (T (l + 1))) ∧
    T m = shift (T 0) ((n : ℝ) • P)
theorem alg_circum (r1 r2 r3 p q s c : ℝ)
    (hc : c ^ 2 = r1 * r2 + r2 * r3 + r3 * r1 - p ^ 2 - q ^ 2 - s ^ 2 + 2 * (p * q + q * s + s * p) -
      2 * (s * r2 + p * r3 + q * r1))
    (hG : r1 * r2 * r3 + 2 * p * q * s - r1 * q ^ 2 - r2 * s ^ 2 - r3 * p ^ 2 = 0)
    (h2 : r2 = r1) (h3 : r3 = r1) :
    4 * r1 * c ^ 2 = (r1 + r2 - 2 * p) * (r2 + r3 - 2 * q) * (r3 + r1 - 2 * s) := by
  rw [h2, h3] at hc hG ⊢
  linear_combination (4 * r1) * hc + 4 * hG
theorem circum_identity (a b c O : R2d) (hb : dist O b = dist O a) (hc : dist O c = dist O a) :
    4 * dist O a ^ 2 * cross (b - a) (c - a) ^ 2 = dist a b ^ 2 * dist b c ^ 2 * dist c a ^ 2 := by
  have hb2 : dist O b ^ 2 = dist O a ^ 2 := by rw [hb]
  have hc2 : dist O c ^ 2 = dist O a ^ 2 := by rw [hc]
  simp only [dist_sq_coord] at hb2 hc2 ⊢
  simp only [cross, coord_sub]
  have key := alg_circum ((a 0 - O 0) ^ 2 + (a 1 - O 1) ^ 2) ((b 0 - O 0) ^ 2 + (b 1 - O 1) ^ 2)
    ((c 0 - O 0) ^ 2 + (c 1 - O 1) ^ 2)
    ((a 0 - O 0) * (b 0 - O 0) + (a 1 - O 1) * (b 1 - O 1))
    ((b 0 - O 0) * (c 0 - O 0) + (b 1 - O 1) * (c 1 - O 1))
    ((c 0 - O 0) * (a 0 - O 0) + (c 1 - O 1) * (a 1 - O 1))
    ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) (by ring) (by ring)
    (by linear_combination hb2) (by linear_combination hc2)
  linear_combination key
theorem cross_cycle (a b c : R2d) : cross (c - b) (a - b) = cross (b - a) (c - a) := by
  simp only [cross, coord_sub]
  ring
theorem side_le_two_abs_cross (a b c O : R2d) (R : ℝ) (hR : R ≤ 1) (ha : dist O a = R)
    (hb : dist O b = R) (hc : dist O c = R) (hbc : 1 ≤ dist b c) (hca : 1 ≤ dist c a) :
    dist a b ≤ 2 * |cross (b - a) (c - a)| := by
  have key := circum_identity a b c O (hb.trans ha.symm) (hc.trans ha.symm)
  rw [ha] at key
  have hR0 : 0 ≤ R := ha ▸ dist_nonneg
  have hR2 : R ^ 2 ≤ 1 := by nlinarith
  have hb1 : 1 ≤ dist b c ^ 2 := by nlinarith
  have hc1 : 1 ≤ dist c a ^ 2 := by nlinarith
  have h1 : 1 ≤ dist b c ^ 2 * dist c a ^ 2 := by nlinarith
  have hx := sq_nonneg (cross (b - a) (c - a))
  have h2 : dist a b ^ 2 ≤ (2 * |cross (b - a) (c - a)|) ^ 2 := by
    rw [mul_pow, sq_abs]
    nlinarith [mul_nonneg (sq_nonneg (dist a b)) (sub_nonneg.2 h1), mul_nonneg hx (sub_nonneg.2 hR2)]
  have hd := dist_nonneg (x := a) (y := b)
  have hab := abs_nonneg (cross (b - a) (c - a))
  nlinarith
theorem bspT_points (a b c O : R2d) (R : ℝ) (hR : R ≤ 1) (ha : dist O a = R) (hb : dist O b = R)
    (hc : dist O c = R) (hab : 1 ≤ dist a b) (hbc : 1 ≤ dist b c) (hca : 1 ≤ dist c a) :
    max (max (dist a b) (dist b c)) (dist c a) / 4 ≤ |cross (b - a) (c - a)| / 2 := by
  have h01 := side_le_two_abs_cross a b c O R hR ha hb hc hbc hca
  have h12 := side_le_two_abs_cross b c a O R hR hb hc ha hca hab
  have h20 := side_le_two_abs_cross c a b O R hR hc ha hb hab hbc
  rw [cross_cycle] at h12
  rw [cross_cycle, cross_cycle] at h20
  have := max_le (max_le h01 h12) h20
  linarith
theorem longest_le_four_mul_area (t : Tri) (ht : InT1 t) : longest t ≤ 4 * area t := by
  obtain ⟨hs, O, R, hR, hO⟩ := ht
  have := bspT_points (t 0) (t 1) (t 2) O R hR (hO 0) (hO 1) (hO 2) (hs 0 1 (by decide))
    (hs 1 2 (by decide)) (hs 2 0 (by decide))
  unfold longest area
  linarith
theorem heron (a b c : R2d) : 4 * cross (b - a) (c - a) ^ 2 =
    2 * (dist a b ^ 2 * dist b c ^ 2 + dist b c ^ 2 * dist c a ^ 2 + dist c a ^ 2 * dist a b ^ 2) -
      (dist a b ^ 2) ^ 2 - (dist b c ^ 2) ^ 2 - (dist c a ^ 2) ^ 2 := by
  simp only [dist_sq_coord, cross, coord_sub]
  ring
theorem ex_nonneg (t : Tri) (ht : InT1 t) : 0 ≤ ex t := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hL := longest_le_four_mul_area t ht
  unfold ex
  by_cases hbig : Real.sqrt 3 ≤ longest t
  · linarith
  · push_neg at hbig
    obtain ⟨hs, -⟩ := ht
    unfold longest at hbig
    have d01 := hs 0 1 (by decide)
    have d12 := hs 1 2 (by decide)
    have d20 := hs 2 0 (by decide)
    have l01 : dist (t 0) (t 1) < Real.sqrt 3 :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hbig
    have l12 : dist (t 1) (t 2) < Real.sqrt 3 :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hbig
    have l20 : dist (t 2) (t 0) < Real.sqrt 3 := lt_of_le_of_lt (le_max_right _ _) hbig
    have e01 := dist_nonneg (x := t 0) (y := t 1)
    have e12 := dist_nonneg (x := t 1) (y := t 2)
    have e20 := dist_nonneg (x := t 2) (y := t 0)
    have hA1 : 1 ≤ dist (t 0) (t 1) ^ 2 := by nlinarith
    have hB1 : 1 ≤ dist (t 1) (t 2) ^ 2 := by nlinarith
    have hC1 : 1 ≤ dist (t 2) (t 0) ^ 2 := by nlinarith
    have hA3 : dist (t 0) (t 1) ^ 2 ≤ 3 := by nlinarith
    have hB3 : dist (t 1) (t 2) ^ 2 ≤ 3 := by nlinarith
    have hC3 : dist (t 2) (t 0) ^ 2 ≤ 3 := by nlinarith
    have hH := heron (t 0) (t 1) (t 2)
    have hf : 3 ≤ 4 * cross (t 1 - t 0) (t 2 - t 0) ^ 2 := by
      rw [hH]
      nlinarith [mul_nonneg (sub_nonneg.2 hC1) (sub_nonneg.2 hC3),
        mul_nonneg (sub_nonneg.2 hA1)
          (show (0 : ℝ) ≤ 2 * dist (t 2) (t 0) ^ 2 - dist (t 0) (t 1) ^ 2 + 1 by linarith),
        mul_nonneg (sub_nonneg.2 hB1)
          (show (0 : ℝ) ≤ 2 * dist (t 2) (t 0) ^ 2 - dist (t 1) (t 2) ^ 2 + 1 by linarith),
        mul_nonneg (sub_nonneg.2 hA1) (sub_nonneg.2 hB1)]
    have hsq := sq_abs (cross (t 1 - t 0) (t 2 - t 0))
    have habs0 := abs_nonneg (cross (t 1 - t 0) (t 2 - t 0))
    have habs : Real.sqrt 3 / 2 ≤ |cross (t 1 - t 0) (t 2 - t 0)| := by nlinarith
    unfold area
    linarith
theorem kappa_pos (τ₀ : ℝ) (hτ : 0 < τ₀) : 0 < kappa τ₀ :=
  div_pos hτ (by linarith [Real.sqrt_nonneg 3])
theorem kappa_le (τ₀ : ℝ) (hτ : 0 < τ₀) : kappa τ₀ ≤ τ₀ := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have h1 : 1 ≤ Real.sqrt 3 + 4 * τ₀ := by nlinarith
  exact div_le_self hτ.le h1
theorem kappa_mul_le (τ₀ c e : ℝ) (hτ : 0 < τ₀) (he1 : τ₀ ≤ e) (he2 : c - Real.sqrt 3 ≤ 4 * e) :
    kappa τ₀ * c ≤ e := by
  have hs := Real.sqrt_nonneg 3
  have hD : 0 < Real.sqrt 3 + 4 * τ₀ := by linarith
  unfold kappa
  rw [div_mul_eq_mul_div, div_le_iff₀ hD]
  by_cases hc : c ≤ Real.sqrt 3 + 4 * τ₀
  · nlinarith [mul_le_mul_of_nonneg_left hc hτ.le]
  · push_neg at hc
    nlinarith [mul_nonneg hs (sub_nonneg.2 hc.le)]
theorem proj_sub_le (u x y : R2d) (hu : ‖u‖ = 1) : proj u x - proj u y ≤ dist x y := by
  have h := abs_real_inner_le_norm (x - y) u
  rw [hu, mul_one, ← dist_eq_norm, inner_sub_left] at h
  exact (le_abs_self _).trans h
theorem lo_le (u : R2d) (t : Tri) (j : Fin 3) : lo u t ≤ proj u (t j) := by
  unfold lo
  fin_cases j
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact min_le_right _ _
theorem le_hi (u : R2d) (t : Tri) (j : Fin 3) : proj u (t j) ≤ hi u t := by
  unfold hi
  fin_cases j
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact le_max_right _ _
theorem width_le_longest (u : R2d) (hu : ‖u‖ = 1) (t : Tri) : width u t ≤ longest t := by
  have d01 : dist (t 0) (t 1) ≤ longest t := (le_max_left _ _).trans (le_max_left _ _)
  have d12 : dist (t 1) (t 2) ≤ longest t := (le_max_right _ _).trans (le_max_left _ _)
  have d20 : dist (t 2) (t 0) ≤ longest t := le_max_right _ _
  have hL0 : 0 ≤ longest t := dist_nonneg.trans d01
  have hd : ∀ i j : Fin 3, dist (t i) (t j) ≤ longest t := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact d01 | exact d12 | exact d20
      | (rw [dist_comm]; exact d01) | (rw [dist_comm]; exact d12) | (rw [dist_comm]; exact d20)
      | (rw [dist_self]; exact hL0)
  have key : ∀ i j : Fin 3, proj u (t i) - longest t ≤ proj u (t j) := fun i j => by
    have h1 := proj_sub_le u (t i) (t j) hu
    have h2 := hd i j
    linarith
  have hlo : ∀ i : Fin 3, proj u (t i) - longest t ≤ lo u t := fun i => by
    unfold lo
    exact le_min (le_min (key i 0) (key i 1)) (key i 2)
  have hhi : hi u t ≤ longest t + lo u t := by
    unfold hi
    have a0 := hlo 0
    have a1 := hlo 1
    have a2 := hlo 2
    exact max_le (max_le (by linarith) (by linarith)) (by linarith)
  unfold width
  linarith
theorem longest_le_two (t : Tri) (ht : InT1 t) : longest t ≤ 2 := by
  obtain ⟨-, O, R, hR, hO⟩ := ht
  have hd : ∀ i j, dist (t i) (t j) ≤ 2 := fun i j => by
    have h := dist_triangle (t i) O (t j)
    rw [dist_comm (t i) O, hO i, hO j] at h
    linarith
  exact max_le (max_le (hd 0 1) (hd 1 2)) (hd 2 0)
theorem bspT (t : Tri) (ht : InT1 t) :
    (longest t - Real.sqrt 3) / 4 ≤ ex t ∧
      ∀ τ₀ : ℝ, 0 < τ₀ → τ₀ ≤ ex t →
        kappa τ₀ * longest t ≤ ex t ∧ ∀ u : R2d, ‖u‖ = 1 → kappa τ₀ * width u t ≤ ex t := by
  have hL := longest_le_four_mul_area t ht
  have h1 : (longest t - Real.sqrt 3) / 4 ≤ ex t := by
    unfold ex
    linarith
  refine ⟨h1, fun τ₀ hτ he => ?_⟩
  have hk := kappa_mul_le τ₀ (longest t) (ex t) hτ he (by linarith)
  refine ⟨hk, fun u hu => le_trans ?_ hk⟩
  exact mul_le_mul_of_nonneg_left (width_le_longest u hu t) (kappa_pos τ₀ hτ).le
theorem bspCQ (L1 : AddSubgroup R2d) (Rψ : R2d → R2d) (tr μ lam : R2d) (hμ : μ ∈ L1) (hlam : lam ∈ L1) :
    (Rψ μ + tr - lam) - ((Rψ μ - μ) + tr) = μ - lam ∧ μ - lam ∈ L1 ∧
      Metric.infDist ((Rψ μ - μ) + tr) (L1 : Set R2d) ≤ ‖Rψ μ + tr - lam‖ := by
  refine ⟨by abel, L1.sub_mem hμ hlam, ?_⟩
  have hmem : lam - μ ∈ (L1 : Set R2d) := L1.sub_mem hlam hμ
  refine (Metric.infDist_le_dist_of_mem hmem).trans (le_of_eq ?_)
  rw [dist_eq_norm]
  congr 1
  abel
theorem payer_sum {ι β : Type*} [DecidableEq β] (s : Finset ι) (payer : ι → β) (cond : ι → Prop)
    [DecidablePred cond] (w : ι → ℝ)
    (e : β → ℝ) (M P0 : ℝ)
    (hself1 : ∀ U, (s.filter (fun i => ¬ cond i ∧ payer i = U)).card ≤ 1)
    (hnb3 : ∀ U, (s.filter (fun i => cond i ∧ payer i = U)).card ≤ 3)
    (hw : ∀ i ∈ s, w i ≤ M) (hM : 4 * M ≤ P0) (hM0 : 0 ≤ M)
    (hself : ∀ i ∈ s, ¬ cond i → w i ≤ e (payer i))
    (hnb : ∀ i ∈ s, cond i → P0 ≤ e (payer i)) :
    ∑ i ∈ s, w i ≤ ∑ U ∈ s.image payer, e U := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem payer hi) w]
  apply Finset.sum_le_sum
  intro U hU
  by_cases hc : ∃ i ∈ s, cond i ∧ payer i = U
  · obtain ⟨i, hi, hci, hpi⟩ := hc
    have hsplit : s.filter (fun j => payer j = U) ⊆
        s.filter (fun j => ¬ cond j ∧ payer j = U) ∪ s.filter (fun j => cond j ∧ payer j = U) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_union] at hj ⊢
      by_cases h : cond j
      · exact Or.inr ⟨hj.1, h, hj.2⟩
      · exact Or.inl ⟨hj.1, h, hj.2⟩
    have hcard : (s.filter (fun j => payer j = U)).card ≤ 4 :=
      calc (s.filter (fun j => payer j = U)).card
          ≤ (s.filter (fun j => ¬ cond j ∧ payer j = U) ∪ s.filter (fun j => cond j ∧ payer j = U)).card :=
            Finset.card_le_card hsplit
        _ ≤ (s.filter (fun j => ¬ cond j ∧ payer j = U)).card +
              (s.filter (fun j => cond j ∧ payer j = U)).card := Finset.card_union_le _ _
        _ ≤ 1 + 3 := Nat.add_le_add (hself1 U) (hnb3 U)
    have hP0 : P0 ≤ e U := by
      rw [← hpi]
      exact hnb i hi hci
    have hsum := Finset.sum_le_card_nsmul (s.filter (fun j => payer j = U)) w M
      (fun j hj => hw j (Finset.mem_filter.1 hj).1)
    rw [nsmul_eq_mul] at hsum
    have hc4 : ((s.filter (fun j => payer j = U)).card : ℝ) ≤ 4 := by exact_mod_cast hcard
    nlinarith
  · push_neg at hc
    have hsub : s.filter (fun j => payer j = U) = s.filter (fun j => ¬ cond j ∧ payer j = U) := by
      ext j
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hj, hp⟩
        exact ⟨hj, fun hcj => hc j hj hcj hp, hp⟩
      · rintro ⟨hj, -, hp⟩
        exact ⟨hj, hp⟩
    rw [hsub]
    obtain ⟨i, hi, hpi⟩ := Finset.mem_image.1 hU
    have hmem : i ∈ s.filter (fun j => ¬ cond j ∧ payer j = U) :=
      Finset.mem_filter.2 ⟨hi, fun hci => hc i hi hci hpi, hpi⟩
    have hone : s.filter (fun j => ¬ cond j ∧ payer j = U) = {i} :=
      Finset.eq_singleton_iff_unique_mem.2
        ⟨hmem, fun j hj => Finset.card_le_one.1 (hself1 U) j hj i hmem⟩
    rw [hone, Finset.sum_singleton, ← hpi]
    exact hself i hi (fun hci => hc i hi hci hpi)
theorem InT1.vert_ne {t : Tri} (ht : InT1 t) (i j : Fin 3) (hij : i ≠ j) : t i ≠ t j := by
  intro h
  have := ht.1 i j hij
  rw [h, dist_self] at this
  linarith
theorem card_across_le_three (D : Set Tri) (hD : TwoPerEdge D) (U : Tri) (hU : U ∈ D)
    (hUinj : ∀ i j : Fin 3, i ≠ j → U i ≠ U j) (S : Finset Tri)
    (hS : ∀ T ∈ S, T ∈ D ∧ T ≠ U ∧ SharesEdge T U) : S.card ≤ 3 := by
  have hone : ∀ a b : Fin 3, a ≠ b →
      (S.filter (fun T => HasVertex T (U a) ∧ HasVertex T (U b))).card ≤ 1 := by
    intro a b hab
    rw [Finset.card_le_one]
    intro T₁ h₁ T₂ h₂
    rw [Finset.mem_filter] at h₁ h₂
    by_contra hne
    obtain ⟨hD1, hne1, -⟩ := hS T₁ h₁.1
    obtain ⟨hD2, hne2, -⟩ := hS T₂ h₂.1
    exact hD T₁ hD1 T₂ hD2 U hU hne hne2 hne1 (U a) (U b) (hUinj a b hab)
      ⟨h₁.2.1, h₁.2.2, h₂.2.1, h₂.2.2, ⟨a, rfl⟩, ⟨b, rfl⟩⟩
  have hcover : S ⊆ S.filter (fun T => HasVertex T (U 0) ∧ HasVertex T (U 1)) ∪
      S.filter (fun T => HasVertex T (U 1) ∧ HasVertex T (U 2)) ∪
      S.filter (fun T => HasVertex T (U 0) ∧ HasVertex T (U 2)) := by
    intro T hT
    obtain ⟨-, -, x, y, hxy, hTx, hTy, ⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hS T hT
    have hab : a ≠ b := fun h => hxy (congrArg U h)
    have key : ∀ a b : Fin 3, a ≠ b → HasVertex T (U a) → HasVertex T (U b) →
        (HasVertex T (U 0) ∧ HasVertex T (U 1)) ∨ (HasVertex T (U 1) ∧ HasVertex T (U 2)) ∨
        (HasVertex T (U 0) ∧ HasVertex T (U 2)) := by
      intro a b hab ha hb
      fin_cases a <;> fin_cases b
      all_goals first
        | exact absurd rfl hab
        | exact Or.inl ⟨ha, hb⟩ | exact Or.inl ⟨hb, ha⟩
        | exact Or.inr (Or.inl ⟨ha, hb⟩) | exact Or.inr (Or.inl ⟨hb, ha⟩)
        | exact Or.inr (Or.inr ⟨ha, hb⟩) | exact Or.inr (Or.inr ⟨hb, ha⟩)
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases key a b hab hTx hTy with h | h | h
    · exact Or.inl (Or.inl ⟨hT, h⟩)
    · exact Or.inl (Or.inr ⟨hT, h⟩)
    · exact Or.inr ⟨hT, h⟩
  calc S.card
      ≤ (S.filter (fun T => HasVertex T (U 0) ∧ HasVertex T (U 1)) ∪
          S.filter (fun T => HasVertex T (U 1) ∧ HasVertex T (U 2)) ∪
          S.filter (fun T => HasVertex T (U 0) ∧ HasVertex T (U 2))).card := Finset.card_le_card hcover
    _ ≤ (S.filter (fun T => HasVertex T (U 0) ∧ HasVertex T (U 1)) ∪
          S.filter (fun T => HasVertex T (U 1) ∧ HasVertex T (U 2))).card +
        (S.filter (fun T => HasVertex T (U 0) ∧ HasVertex T (U 2))).card := Finset.card_union_le _ _
    _ ≤ ((S.filter (fun T => HasVertex T (U 0) ∧ HasVertex T (U 1))).card +
          (S.filter (fun T => HasVertex T (U 1) ∧ HasVertex T (U 2))).card) +
        (S.filter (fun T => HasVertex T (U 0) ∧ HasVertex T (U 2))).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ (1 + 1) + 1 := Nat.add_le_add (Nat.add_le_add (hone 0 1 (by decide)) (hone 1 2 (by decide)))
          (hone 0 2 (by decide))
    _ = 3 := rfl
theorem card_le_three_of_injOn {ι : Type*} (D : Set Tri) (hD : TwoPerEdge D) (U : Tri) (hU : U ∈ D)
    (hUinj : ∀ i j : Fin 3, i ≠ j → U i ≠ U j) (F : Finset ι) (g : ι → Tri) (hg : Set.InjOn g F)
    (hS : ∀ l ∈ F, g l ∈ D ∧ g l ≠ U ∧ SharesEdge (g l) U) : F.card ≤ 3 := by
  rw [← Finset.card_image_of_injOn hg]
  refine card_across_le_three D hD U hU hUinj _ ?_
  intro V hV
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hV
  exact hS l hl
theorem payer_sum_geom {ι : Type*} (D : Set Tri) (hD : TwoPerEdge D) (nb : Tri → Tri) (s : Finset ι)
    (T : ι → Tri) (hinj : Set.InjOn T s) (cond : ι → Prop) (w : ι → ℝ) (M P0 : ℝ)
    (hw : ∀ i ∈ s, w i ≤ M) (hM : 4 * M ≤ P0) (hM0 : 0 ≤ M) (hT : ∀ i ∈ s, T i ∈ D)
    (hself : ∀ i ∈ s, ¬ cond i → w i ≤ ex (T i))
    (hnb : ∀ i ∈ s, cond i → nb (T i) ∈ D ∧ nb (T i) ≠ T i ∧ SharesEdge (T i) (nb (T i)) ∧
      InT1 (nb (T i)) ∧ P0 ≤ ex (nb (T i))) :
    ∑ i ∈ s, w i ≤ ∑ U ∈ s.image (fun i => if cond i then nb (T i) else T i), ex U := by
  refine payer_sum s (fun i => if cond i then nb (T i) else T i) cond w ex M P0 ?_ ?_ hw hM hM0 ?_ ?_
  · intro U
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [Finset.mem_filter] at hi hj
    rw [if_neg hi.2.1] at hi
    rw [if_neg hj.2.1] at hj
    exact hinj (Finset.mem_coe.2 hi.1) (Finset.mem_coe.2 hj.1) (hi.2.2.trans hj.2.2.symm)
  · intro U
    by_cases hne : ∃ i ∈ s, cond i ∧ nb (T i) = U
    · obtain ⟨i₀, hi₀, hc₀, hU₀⟩ := hne
      obtain ⟨hU, -, -, hU1, -⟩ := hnb i₀ hi₀ hc₀
      rw [hU₀] at hU hU1
      refine card_le_three_of_injOn D hD U hU (fun i j hij => hU1.vert_ne i j hij) _ T ?_ ?_
      · intro a ha b hb hab
        exact hinj (Finset.mem_coe.2 (Finset.mem_filter.1 ha).1) (Finset.mem_coe.2 (Finset.mem_filter.1 hb).1) hab
      · intro i hi
        have hi' := Finset.mem_filter.1 hi
        rw [if_pos hi'.2.1] at hi'
        obtain ⟨-, hne', hedge, -, -⟩ := hnb i hi'.1 hi'.2.1
        refine ⟨hT i hi'.1, fun h => hne' (hi'.2.2.trans h.symm), ?_⟩
        rw [← hi'.2.2]
        exact hedge
    · push_neg at hne
      refine le_trans (Finset.card_le_card (show _ ⊆ (∅ : Finset _) from ?_)) (by simp)
      intro i hi
      have hi' := Finset.mem_filter.1 hi
      rw [if_pos hi'.2.1] at hi'
      exact absurd hi'.2.2 (hne i hi'.1 hi'.2.1)
  · intro i hi hci
    rw [if_neg hci]
    exact hself i hi hci
  · intro i hi hci
    rw [if_pos hci]
    exact (hnb i hi hci).2.2.2.2
theorem bspBC (D : Set Tri) (hD : TwoPerEdge D) (nb : Tri → Tri) (C : Finset Tri)
    (hC : ∀ T ∈ C, T ∈ D ∧ InT1 T ∧ Bad (8 / 1000) T)
    (hpay : ∀ T ∈ C, Obtuse T → ex T ≤ (8 / 1000) →
      nb T ∈ D ∧ nb T ≠ T ∧ SharesEdge T (nb T) ∧ InT1 (nb T))
    (hRG7b : ∀ t ∈ D, InT1 t → Obtuse t → ex t ≤ (8 / 1000) → InT1 (nb t) → (3986 / 10000) ≤ ex (nb t)) :
    (4 / 1000) * ∑ T ∈ C, longest T ≤
      ∑ U ∈ C ∪ (C.filter (fun T => Obtuse T ∧ ex T ≤ (8 / 1000))).image nb, ex U := by
  have hmain := payer_sum_geom D hD nb C id (Set.injOn_id _) (fun T => Obtuse T ∧ ex T ≤ (8 / 1000))
    (fun T => (4 / 1000) * longest T) (8 / 1000) (3986 / 10000)
    (fun T hT => by
      have := longest_le_two T (hC T hT).2.1
      show (4 / 1000 : ℝ) * longest T ≤ 8 / 1000
      linarith)
    (by norm_num) (by norm_num) (fun T hT => (hC T hT).1)
    (fun T hT hc => by
      obtain ⟨-, h1, hbad⟩ := hC T hT
      have h2 := longest_le_two T h1
      have hex : (8 / 1000) < ex T := by
        rcases hbad with hob | hlt
        · by_contra hle
          push_neg at hle
          exact hc ⟨hob, hle⟩
        · exact hlt
      show (4 / 1000 : ℝ) * longest T ≤ ex T
      linarith)
    (fun T hT hc => by
      obtain ⟨hD1, hne, hedge, h1⟩ := hpay T hT hc.1 hc.2
      exact ⟨hD1, hne, hedge, h1, hRG7b T (hC T hT).1 (hC T hT).2.1 hc.1 hc.2 h1⟩)
  rw [Finset.mul_sum]
  refine hmain.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro U hU
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hU
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, id]
    by_cases hc : Obtuse T ∧ ex T ≤ (8 / 1000)
    · rw [if_pos hc]
      exact Or.inr ⟨T, ⟨hT, hc⟩, rfl⟩
    · rw [if_neg hc]
      exact Or.inl hT
  · intro U hU _
    rcases Finset.mem_union.1 hU with h | h
    · exact ex_nonneg U (hC U h).2.1
    · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨hT', hc⟩ := Finset.mem_filter.1 hT
      exact ex_nonneg _ (hpay T hT' hc.1 hc.2).2.2.2
theorem shift_shift (t : Tri) (v w : R2d) : shift (shift t v) w = shift t (v + w) := by
  funext k
  simp only [shift, add_assoc]
theorem shift_zero (t : Tri) : shift t 0 = t := by
  funext k
  simp only [shift, add_zero]
theorem ex_shift (t : Tri) (v : R2d) : ex (shift t v) = ex t := by
  simp only [ex, area, shift, add_sub_add_right_eq_sub]
theorem proj_add (u x v : R2d) : proj u (x + v) = proj u x + proj u v := inner_add_left x v u
theorem lo_shift (u : R2d) (t : Tri) (v : R2d) : lo u (shift t v) = lo u t + proj u v := by
  simp only [lo, shift, proj_add, min_add_add_right]
theorem hi_shift (u : R2d) (t : Tri) (v : R2d) : hi u (shift t v) = hi u t + proj u v := by
  simp only [hi, shift, proj_add, max_add_add_right]
theorem width_shift (u : R2d) (t : Tri) (v : R2d) : width u (shift t v) = width u t := by
  simp only [width, lo_shift, hi_shift]
  ring
theorem InT1_shift (t : Tri) (v : R2d) (ht : InT1 t) : InT1 (shift t v) := by
  obtain ⟨hs, O, R, hR, hO⟩ := ht
  refine ⟨fun i j hij => ?_, O + v, R, hR, fun i => ?_⟩
  · simp only [shift, dist_add_right]
    exact hs i j hij
  · simp only [shift, dist_add_right]
    exact hO i
theorem hasVertex_shift (t : Tri) (v x : R2d) (h : HasVertex t x) : HasVertex (shift t v) (x + v) := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨i, rfl⟩
theorem sharesEdge_shift (s t : Tri) (v : R2d) (h : SharesEdge s t) :
    SharesEdge (shift s v) (shift t v) := by
  obtain ⟨x, y, hxy, h1, h2, h3, h4⟩ := h
  exact ⟨x + v, y + v, fun h => hxy (add_right_cancel h), hasVertex_shift s v x h1,
    hasVertex_shift s v y h2, hasVertex_shift t v x h3, hasVertex_shift t v y h4⟩
theorem lo_le_hi_of_shares (u : R2d) (s t : Tri) (h : SharesVertex s t) : lo u t ≤ hi u s := by
  obtain ⟨i, j, hij⟩ := h
  calc lo u t ≤ proj u (t j) := lo_le u t j
    _ = proj u (s i) := by rw [hij]
    _ ≤ hi u s := le_hi u s i
theorem chain_up (u : R2d) (T : ℕ → Tri) (m : ℕ) (h : ∀ l < m, SharesVertex (T l) (T (l + 1))) :
    hi u (T m) - lo u (T 0) ≤ ∑ l ∈ Finset.range (m + 1), width u (T l) := by
  induction m with
  | zero =>
    rw [Finset.sum_range_one]
    exact le_rfl
  | succ m ih =>
    have ih' := ih (fun l hl => h l (by omega))
    have hs := lo_le_hi_of_shares u (T m) (T (m + 1)) (h m (by omega))
    have hw : width u (T (m + 1)) = hi u (T (m + 1)) - lo u (T (m + 1)) := rfl
    rw [Finset.sum_range_succ]
    linarith
theorem chain_down (u : R2d) (T : ℕ → Tri) (m : ℕ) (h : ∀ l < m, SharesVertex (T l) (T (l + 1))) :
    hi u (T 0) - lo u (T m) ≤ ∑ l ∈ Finset.range (m + 1), width u (T l) := by
  induction m with
  | zero =>
    rw [Finset.sum_range_one]
    exact le_rfl
  | succ m ih =>
    have ih' := ih (fun l hl => h l (by omega))
    obtain ⟨i, j, hij⟩ := h m (by omega)
    have hs := lo_le_hi_of_shares u (T (m + 1)) (T m) ⟨j, i, hij.symm⟩
    have hw : width u (T (m + 1)) = hi u (T (m + 1)) - lo u (T (m + 1)) := rfl
    rw [Finset.sum_range_succ]
    linarith
theorem proj_convexOn (u : R2d) : ConvexOn ℝ Set.univ (proj u) :=
  ⟨convex_univ, fun x _ y _ a b _ _ _ => le_of_eq (by
    simp only [proj, inner_add_left, real_inner_smul_left, smul_eq_mul])⟩
theorem proj_concaveOn (u : R2d) : ConcaveOn ℝ Set.univ (proj u) :=
  ⟨convex_univ, fun x _ y _ a b _ _ _ => le_of_eq (by
    simp only [proj, inner_add_left, real_inner_smul_left, smul_eq_mul])⟩
theorem lo_le_of_mem_convexHull (u : R2d) (t : Tri) (x : R2d) (hx : x ∈ convexHull ℝ (Set.range t)) :
    lo u t ≤ proj u x := by
  obtain ⟨y, ⟨j, rfl⟩, hy⟩ := (proj_concaveOn u).exists_le_of_mem_convexHull (Set.subset_univ _) hx
  exact (lo_le u t j).trans hy
theorem le_hi_of_mem_convexHull (u : R2d) (t : Tri) (x : R2d) (hx : x ∈ convexHull ℝ (Set.range t)) :
    proj u x ≤ hi u t := by
  obtain ⟨y, ⟨j, rfl⟩, hy⟩ := (proj_convexOn u).exists_ge_of_mem_convexHull (Set.subset_univ _) hx
  exact hy.trans (le_hi u t j)
theorem norm_unit (P : R2d) (hP : P ≠ 0) : ‖(‖P‖)⁻¹ • P‖ = 1 := by
  have hℓ : 0 < ‖P‖ := norm_pos_iff.2 hP
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hℓ.ne']
theorem wrap_width (X : Set Tri) (P : R2d) (hP : P ≠ 0) (m : ℕ) (T : ℕ → Tri) (n : ℤ)
    (hw : IsWrapChain X P m T n) :
    ‖P‖ ≤ ∑ l ∈ Finset.range m, width ((‖P‖)⁻¹ • P) (T l) := by
  obtain ⟨hn, -, hsh, hend⟩ := hw
  have hℓ : 0 < ‖P‖ := norm_pos_iff.2 hP
  set u := (‖P‖)⁻¹ • P with hu
  have hPu : proj u P = ‖P‖ := by
    simp only [proj, hu, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [sq, ← mul_assoc, inv_mul_cancel₀ hℓ.ne', one_mul]
  have hnP : proj u ((n : ℝ) • P) = n * ‖P‖ := by
    rw [← hPu]
    exact real_inner_smul_left P u (n : ℝ)
  have up := chain_up u T m hsh
  have down := chain_down u T m hsh
  have hhi : hi u (T m) = hi u (T 0) + n * ‖P‖ := by rw [hend, hi_shift, hnP]
  have hlo : lo u (T m) = lo u (T 0) + n * ‖P‖ := by rw [hend, lo_shift, hnP]
  have hwm : width u (T m) = width u (T 0) := by rw [hend, width_shift]
  rw [Finset.sum_range_succ, hwm] at up down
  rw [hhi] at up
  rw [hlo] at down
  have hw0 : width u (T 0) = hi u (T 0) - lo u (T 0) := rfl
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have h1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    nlinarith
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hpos
    nlinarith
theorem exists_minimal_wrap (X : Set Tri) (P : R2d) (hP : P ≠ 0)
    (hex : ∃ m T n, IsWrapChain X P m T n) :
    ∃ m T n, IsWrapChain X P m T n ∧
      ∀ i j, i < j → j < m → ∀ a : ℤ, T j ≠ shift (T i) ((a : ℝ) • P) := by
  have hex' : ∃ m, ∃ T n, IsWrapChain X P m T n := hex
  obtain ⟨T, n, hw⟩ := Nat.find_spec hex'
  refine ⟨Nat.find hex', T, n, hw, ?_⟩
  intro i j hij hjm a hT
  obtain ⟨hn, hX, hsh, hend⟩ := hw
  by_cases ha : a = 0
  · have hTij : T j = T i := by rw [hT, ha, Int.cast_zero, zero_smul, shift_zero]
    have hc : IsWrapChain X P (Nat.find hex' - (j - i))
        (fun l => if l ≤ i then T l else T (l + (j - i))) n := by
      refine ⟨hn, ?_, ?_, ?_⟩
      · intro l hl
        dsimp only
        split_ifs with h
        · exact hX l (by omega)
        · exact hX _ (by omega)
      · intro l hl
        dsimp only
        split_ifs with h1 h2 h2
        · exact hsh l (by omega)
        · have e1 : l + 1 + (j - i) = j + 1 := by omega
          have e2 : l = i := by omega
          rw [e1, e2, ← hTij]
          exact hsh j hjm
        · omega
        · have e : l + 1 + (j - i) = l + (j - i) + 1 := by omega
          rw [e]
          exact hsh _ (by omega)
      · dsimp only
        rw [if_neg (show ¬ (Nat.find hex' - (j - i) ≤ i) by omega), if_pos (Nat.zero_le i)]
        have e : Nat.find hex' - (j - i) + (j - i) = Nat.find hex' := by omega
        rw [e]
        exact hend
    have hmin := Nat.find_min' hex' ⟨_, n, hc⟩
    omega
  · have hc : IsWrapChain X P (j - i) (fun l => T (i + l)) a := by
      refine ⟨ha, ?_, ?_, ?_⟩
      · intro l hl
        exact hX _ (by omega)
      · intro l hl
        exact hsh (i + l) (by omega)
      · dsimp only
        have e : i + (j - i) = j := by omega
        rw [e]
        exact hT
    have hmin := Nat.find_min' hex' ⟨_, a, hc⟩
    omega
theorem bspA (Tset : Set Tri) (hT1 : ∀ t ∈ Tset, InT1 t) (P : R2d) (hP : P ≠ 0) (τ₀ : ℝ) (hτ : 0 < τ₀)
    (R : Finset Tri) (hR : ∀ r ∈ R, r ∈ Tset)
    (hcov : ∀ t ∈ Tset, ∃ r ∈ R, ∃ a : ℤ, t = shift r ((a : ℝ) • P))
    (hwrap : ∃ m T n, IsWrapChain {t | t ∈ Tset ∧ Dirty τ₀ t} P m T n) :
    kappa τ₀ * ‖P‖ ≤ ∑ r ∈ R, ex r := by
  obtain ⟨m, T, n, hw, hdist⟩ := exists_minimal_wrap _ P hP hwrap
  have hwidth := wrap_width _ P hP m T n hw
  obtain ⟨-, hX, -, -⟩ := hw
  have hX' : ∀ l ≤ m, T l ∈ Tset ∧ Dirty τ₀ (T l) := fun l hl => hX l hl
  have hunit := norm_unit P hP
  have hex : ∀ l ∈ Finset.range m, kappa τ₀ * width ((‖P‖)⁻¹ • P) (T l) ≤ ex (T l) := by
    intro l hl
    have hl' : l ≤ m := (Finset.mem_range.1 hl).le
    exact ((bspT (T l) (hT1 _ (hX' l hl').1)).2 τ₀ hτ (hX' l hl').2).2 _ hunit
  choose! rep hrepR a ha using hcov
  have key : ∀ i j, i < j → j < m → rep (T i) = rep (T j) → False := by
    intro i j hij hjm heq
    have hmi : T i ∈ Tset := (hX' i (by omega)).1
    have hmj : T j ∈ Tset := (hX' j (by omega)).1
    apply hdist i j hij hjm (a (T j) - a (T i))
    calc T j = shift (rep (T j)) ((a (T j) : ℝ) • P) := ha (T j) hmj
      _ = shift (shift (rep (T i)) ((a (T i) : ℝ) • P)) (((a (T j) - a (T i) : ℤ) : ℝ) • P) := by
          rw [shift_shift, heq]
          congr 1
          rw [Int.cast_sub, sub_smul]
          abel
      _ = shift (T i) (((a (T j) - a (T i) : ℤ) : ℝ) • P) := by rw [← ha (T i) hmi]
  have hinj : Set.InjOn (fun l => rep (T l)) (Finset.range m) := by
    intro i hi j hj hij
    have hi' := Finset.mem_range.1 (Finset.mem_coe.1 hi)
    have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj)
    rcases lt_trichotomy i j with h | h | h
    · exact (key i j h hj' hij).elim
    · exact h
    · exact (key j i h hi' hij.symm).elim
  calc kappa τ₀ * ‖P‖ ≤ kappa τ₀ * ∑ l ∈ Finset.range m, width ((‖P‖)⁻¹ • P) (T l) :=
        mul_le_mul_of_nonneg_left hwidth (kappa_pos τ₀ hτ).le
    _ = ∑ l ∈ Finset.range m, kappa τ₀ * width ((‖P‖)⁻¹ • P) (T l) := Finset.mul_sum _ _ _
    _ ≤ ∑ l ∈ Finset.range m, ex (T l) := Finset.sum_le_sum hex
    _ = ∑ l ∈ Finset.range m, ex (rep (T l)) := by
        refine Finset.sum_congr rfl (fun l hl => ?_)
        have hm : T l ∈ Tset := (hX' l (Finset.mem_range.1 hl).le).1
        exact (congrArg ex (ha (T l) hm)).trans (ex_shift _ _)
    _ = ∑ r ∈ (Finset.range m).image (fun l => rep (T l)), ex r := (Finset.sum_image hinj).symm
    _ ≤ ∑ r ∈ R, ex r := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r hr _ => ex_nonneg r (hT1 r (hR r hr)))
        intro r hr
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hr
        exact hrepR (T l) (hX' l (Finset.mem_range.1 hl).le).1
theorem bspAW (D : Set Tri) (hD : TwoPerEdge D) (nb : Tri → Tri) (u : R2d) (hu : ‖u‖ = 1)
    (s₁ s₂ τ₀ : ℝ) (hτ : 0 < τ₀) (hτ8 : τ₀ ≤ (8 / 1000)) (k : ℕ) (hk : 1 ≤ k) (T : ℕ → Tri)
    (hinj : Set.InjOn T (Finset.range k))
    (hT : ∀ i < k, T i ∈ D ∧ InT1 (T i) ∧ Bad τ₀ (T i))
    (hchain : ∀ i, i + 1 < k → SharesVertex (T i) (T (i + 1)))
    (hfirst : ∃ x ∈ convexHull ℝ (Set.range (T 0)), inner ℝ x u ≤ s₁)
    (hlast : ∃ x ∈ convexHull ℝ (Set.range (T (k - 1))), s₂ ≤ inner ℝ x u)
    (hnb : ∀ i < k, Obtuse (T i) → ex (T i) < τ₀ →
      nb (T i) ∈ D ∧ nb (T i) ≠ T i ∧ SharesEdge (T i) (nb (T i)) ∧ InT1 (nb (T i)))
    (hRG7b : ∀ t ∈ D, InT1 t → Obtuse t → ex t ≤ (8 / 1000) → InT1 (nb t) → (3986 / 10000) ≤ ex (nb t)) :
    kappa τ₀ * (s₂ - s₁) ≤
      ∑ U ∈ (Finset.range k).image T ∪
        ((Finset.range k).filter (fun i => Obtuse (T i) ∧ ex (T i) < τ₀)).image (fun i => nb (T i)), ex U := by
  have hκ := kappa_pos τ₀ hτ
  have hκ8 : kappa τ₀ ≤ (8 / 1000) := (kappa_le τ₀ hτ).trans hτ8
  have hspread : s₂ - s₁ ≤ ∑ l ∈ Finset.range k, width u (T l) := by
    obtain ⟨x, hx, hxs⟩ := hfirst
    obtain ⟨y, hy, hys⟩ := hlast
    have h1 := lo_le_of_mem_convexHull u (T 0) x hx
    have h2 := le_hi_of_mem_convexHull u (T (k - 1)) y hy
    have hup := chain_up u T (k - 1) (fun l hl => hchain l (by omega))
    rw [Nat.sub_add_cancel hk] at hup
    unfold proj at h1 h2
    linarith
  have hmain := payer_sum_geom D hD nb (Finset.range k) T hinj (fun i => Obtuse (T i) ∧ ex (T i) < τ₀)
    (fun i => kappa τ₀ * width u (T i)) (2 * kappa τ₀) (3986 / 10000)
    (fun i hi => by
      have h1 := width_le_longest u hu (T i)
      have h2 := longest_le_two (T i) (hT i (Finset.mem_range.1 hi)).2.1
      show kappa τ₀ * width u (T i) ≤ 2 * kappa τ₀
      nlinarith)
    (by linarith) (by linarith) (fun i hi => (hT i (Finset.mem_range.1 hi)).1)
    (fun i hi hc => by
      obtain ⟨-, h1, hbad⟩ := hT i (Finset.mem_range.1 hi)
      have hd : τ₀ ≤ ex (T i) := by
        rcases hbad with hob | hlt
        · by_contra hle
          push_neg at hle
          exact hc ⟨hob, hle⟩
        · exact hlt.le
      exact ((bspT (T i) h1).2 τ₀ hτ hd).2 u hu)
    (fun i hi hc => by
      have hi' := Finset.mem_range.1 hi
      obtain ⟨hD1, hne, hedge, h1⟩ := hnb i hi' hc.1 hc.2
      exact ⟨hD1, hne, hedge, h1,
        hRG7b (T i) (hT i hi').1 (hT i hi').2.1 hc.1 (hc.2.le.trans hτ8) h1⟩)
  calc kappa τ₀ * (s₂ - s₁) ≤ kappa τ₀ * ∑ l ∈ Finset.range k, width u (T l) :=
        mul_le_mul_of_nonneg_left hspread hκ.le
    _ = ∑ l ∈ Finset.range k, kappa τ₀ * width u (T l) := Finset.mul_sum _ _ _
    _ ≤ _ := hmain
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro U hU
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hU
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
          by_cases hc : Obtuse (T i) ∧ ex (T i) < τ₀
          · rw [if_pos hc]
            exact Or.inr ⟨i, ⟨hi, hc⟩, rfl⟩
          · rw [if_neg hc]
            exact Or.inl ⟨i, hi, rfl⟩
        · intro U hU _
          rcases Finset.mem_union.1 hU with h | h
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
            exact ex_nonneg _ (hT i (Finset.mem_range.1 hi)).2.1
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
            obtain ⟨hi', hc⟩ := Finset.mem_filter.1 hi
            exact ex_nonneg _ (hnb i (Finset.mem_range.1 hi') hc.1 hc.2).2.2.2
theorem bspSA (D : Set Tri) (hD : TwoPerEdge D) (nb : Tri → Tri) (P : R2d) (hP : P ≠ 0)
    (hDshift : ∀ t ∈ D, ∀ a : ℤ, shift t ((a : ℝ) • P) ∈ D)
    (Tset : Set Tri) (hTD : Tset ⊆ D) (hT1 : ∀ t ∈ Tset, InT1 t) (τ₀ : ℝ) (hτ : 0 < τ₀)
    (hτ8 : τ₀ ≤ (8 / 1000))
    (hnb : ∀ t ∈ Tset, Obtuse t → ex t < τ₀ → nb t ∈ D ∧ nb t ≠ t ∧ SharesEdge t (nb t) ∧ InT1 (nb t))
    (hRG7b : ∀ t ∈ D, InT1 t → Obtuse t → ex t ≤ (8 / 1000) → InT1 (nb t) → (3986 / 10000) ≤ ex (nb t))
    (R : Finset Tri)
    (hR : ∀ r ∈ R, r ∈ Tset ∪ {t' | ∃ t ∈ Tset, Obtuse t ∧ ex t < τ₀ ∧ t' = nb t})
    (hcov : ∀ t ∈ Tset ∪ {t' | ∃ t ∈ Tset, Obtuse t ∧ ex t < τ₀ ∧ t' = nb t},
      ∃ r ∈ R, ∃ a : ℤ, t = shift r ((a : ℝ) • P))
    (hwrap : ∃ m T n, IsWrapChain {t | t ∈ Tset ∧ Bad τ₀ t} P m T n) :
    kappa τ₀ * ‖P‖ ≤ ∑ r ∈ R, ex r := by
  obtain ⟨m, T, n, hw, hdist⟩ := exists_minimal_wrap _ P hP hwrap
  have hwidth := wrap_width _ P hP m T n hw
  obtain ⟨-, hX, -, -⟩ := hw
  have hX' : ∀ l ≤ m, T l ∈ Tset ∧ Bad τ₀ (T l) := fun l hl => hX l hl
  have hunit := norm_unit P hP
  have hκ := kappa_pos τ₀ hτ
  have hκ8 : kappa τ₀ ≤ (8 / 1000) := (kappa_le τ₀ hτ).trans hτ8
  choose! rep hrepR a ha using hcov
  have hmemT : ∀ l < m, T l ∈ Tset ∪ {t' | ∃ t ∈ Tset, Obtuse t ∧ ex t < τ₀ ∧ t' = nb t} :=
    fun l hl => Or.inl (hX' l hl.le).1
  have hmemN : ∀ l < m, Obtuse (T l) → ex (T l) < τ₀ →
      nb (T l) ∈ Tset ∪ {t' | ∃ t ∈ Tset, Obtuse t ∧ ex t < τ₀ ∧ t' = nb t} :=
    fun l hl ho he => Or.inr ⟨T l, (hX' l hl.le).1, ho, he, rfl⟩
  have hRD : ∀ r ∈ R, r ∈ D ∧ InT1 r := by
    intro r hr
    rcases hR r hr with h | ⟨t, ht, ho, he, rfl⟩
    · exact ⟨hTD h, hT1 r h⟩
    · exact ⟨(hnb t ht ho he).1, (hnb t ht ho he).2.2.2⟩
  have hmod : ∀ i j, i < m → j < m → ∀ x y : ℤ,
      shift (T i) ((x : ℝ) • P) = shift (T j) ((y : ℝ) • P) → i = j := by
    have key : ∀ i j, i < j → j < m → ∀ x y : ℤ,
        shift (T i) ((x : ℝ) • P) = shift (T j) ((y : ℝ) • P) → False := by
      intro i j hij hjm x y h
      apply hdist i j hij hjm (x - y)
      calc T j = shift (shift (T j) ((y : ℝ) • P)) (((-y : ℤ) : ℝ) • P) := by
            rw [shift_shift, Int.cast_neg, neg_smul, add_neg_cancel, shift_zero]
        _ = shift (shift (T i) ((x : ℝ) • P)) (((-y : ℤ) : ℝ) • P) := by rw [h]
        _ = shift (T i) (((x - y : ℤ) : ℝ) • P) := by
            rw [shift_shift]
            congr 1
            rw [Int.cast_neg, Int.cast_sub, sub_smul, neg_smul]
            abel
    intro i j hi hj x y h
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (key i j hlt hj x y h).elim
    · exact heq
    · exact (key j i hgt hi y x h.symm).elim
  have hback : ∀ t ∈ Tset ∪ {t' | ∃ t ∈ Tset, Obtuse t ∧ ex t < τ₀ ∧ t' = nb t},
      shift t (((-a t : ℤ) : ℝ) • P) = rep t := by
    intro t ht
    have e : shift t (((-a t : ℤ) : ℝ) • P) =
        shift (shift (rep t) ((a t : ℝ) • P)) (((-a t : ℤ) : ℝ) • P) :=
      congrArg (fun s => shift s (((-a t : ℤ) : ℝ) • P)) (ha t ht)
    rw [e, shift_shift, Int.cast_neg, neg_smul, add_neg_cancel, shift_zero]
  have h1 : ∀ U, ((Finset.range m).filter (fun l => ¬ (Obtuse (T l) ∧ ex (T l) < τ₀) ∧
      rep (if Obtuse (T l) ∧ ex (T l) < τ₀ then nb (T l) else T l) = U)).card ≤ 1 := by
    intro U
    rw [Finset.card_le_one]
    intro i hi j hj
    have hi' := Finset.mem_filter.1 hi
    have hj' := Finset.mem_filter.1 hj
    rw [if_neg hi'.2.1] at hi'
    rw [if_neg hj'.2.1] at hj'
    have him := Finset.mem_range.1 hi'.1
    have hjm := Finset.mem_range.1 hj'.1
    refine hmod i j him hjm (-a (T i)) (-a (T j)) ?_
    rw [hback _ (hmemT i him), hback _ (hmemT j hjm), hi'.2.2, hj'.2.2]
  have h3 : ∀ U, ((Finset.range m).filter (fun l => (Obtuse (T l) ∧ ex (T l) < τ₀) ∧
      rep (if Obtuse (T l) ∧ ex (T l) < τ₀ then nb (T l) else T l) = U)).card ≤ 3 := by
    intro U
    by_cases hne : ∃ l < m, (Obtuse (T l) ∧ ex (T l) < τ₀) ∧ rep (nb (T l)) = U
    · obtain ⟨i₀, hi₀, hc₀, hr₀⟩ := hne
      have hU : U ∈ R := by
        rw [← hr₀]
        exact hrepR _ (hmemN i₀ hi₀ hc₀.1 hc₀.2)
      obtain ⟨hUD, hU1⟩ := hRD U hU
      have memF : ∀ l ∈ (Finset.range m).filter (fun l => (Obtuse (T l) ∧ ex (T l) < τ₀) ∧
          rep (if Obtuse (T l) ∧ ex (T l) < τ₀ then nb (T l) else T l) = U),
          l < m ∧ (Obtuse (T l) ∧ ex (T l) < τ₀) ∧ rep (nb (T l)) = U := by
        intro l hl
        have hl' := Finset.mem_filter.1 hl
        rw [if_pos hl'.2.1] at hl'
        exact ⟨Finset.mem_range.1 hl'.1, hl'.2.1, hl'.2.2⟩
      refine card_le_three_of_injOn D hD U hUD (fun i j hij => hU1.vert_ne i j hij) _
        (fun l => shift (T l) (((-a (nb (T l)) : ℤ) : ℝ) • P)) ?_ ?_
      · intro i hi j hj hij
        exact hmod i j (memF i hi).1 (memF j hj).1 _ _ hij
      · intro l hl
        obtain ⟨hlm, hc, hrep⟩ := memF l hl
        have hTl : T l ∈ Tset := (hX' l hlm.le).1
        obtain ⟨-, hne', hedge, -⟩ := hnb (T l) hTl hc.1 hc.2
        have hgU : shift (nb (T l)) (((-a (nb (T l)) : ℤ) : ℝ) • P) = U := by
          rw [hback _ (hmemN l hlm hc.1 hc.2), hrep]
        refine ⟨hDshift _ (hTD hTl) _, fun h => hne' ?_, ?_⟩
        · have h1 : shift (T l) (((-a (nb (T l)) : ℤ) : ℝ) • P) =
              shift (nb (T l)) (((-a (nb (T l)) : ℤ) : ℝ) • P) := h.trans hgU.symm
          funext k
          have h2 := congrFun h1 k
          simp only [shift] at h2
          exact (add_right_cancel h2).symm
        · rw [← hgU]
          exact sharesEdge_shift _ _ _ hedge
    · push_neg at hne
      refine le_trans (Finset.card_le_card (show _ ⊆ (∅ : Finset ℕ) from ?_)) (by simp)
      intro l hl
      have hl' := Finset.mem_filter.1 hl
      rw [if_pos hl'.2.1] at hl'
      exact absurd hl'.2.2 (hne l (Finset.mem_range.1 hl'.1) hl'.2.1)
  have hw : ∀ l ∈ Finset.range m, kappa τ₀ * width ((‖P‖)⁻¹ • P) (T l) ≤ 2 * kappa τ₀ := by
    intro l hl
    have h1 := width_le_longest _ hunit (T l)
    have h2 := longest_le_two (T l) (hT1 _ (hX' l (Finset.mem_range.1 hl).le).1)
    nlinarith
  have hself : ∀ l ∈ Finset.range m, ¬ (Obtuse (T l) ∧ ex (T l) < τ₀) →
      kappa τ₀ * width ((‖P‖)⁻¹ • P) (T l) ≤
        ex (rep (if Obtuse (T l) ∧ ex (T l) < τ₀ then nb (T l) else T l)) := by
    intro l hl hc
    have hl' := Finset.mem_range.1 hl
    obtain ⟨hTl, hbad⟩ := hX' l hl'.le
    have hd : τ₀ ≤ ex (T l) := by
      rcases hbad with hob | hlt
      · by_contra hle
        push_neg at hle
        exact hc ⟨hob, hle⟩
      · exact hlt.le
    rw [if_neg hc, ← ex_shift (rep (T l)) (((a (T l)) : ℝ) • P), ← ha (T l) (hmemT l hl')]
    exact ((bspT (T l) (hT1 _ hTl)).2 τ₀ hτ hd).2 _ hunit
  have hpay : ∀ l ∈ Finset.range m, (Obtuse (T l) ∧ ex (T l) < τ₀) →
      (3986 / 10000 : ℝ) ≤ ex (rep (if Obtuse (T l) ∧ ex (T l) < τ₀ then nb (T l) else T l)) := by
    intro l hl hc
    have hl' := Finset.mem_range.1 hl
    have hTl : T l ∈ Tset := (hX' l hl'.le).1
    obtain ⟨-, -, -, h1⟩ := hnb (T l) hTl hc.1 hc.2
    rw [if_pos hc, ← ex_shift (rep (nb (T l))) (((a (nb (T l))) : ℝ) • P),
      ← ha (nb (T l)) (hmemN l hl' hc.1 hc.2)]
    exact hRG7b (T l) (hTD hTl) (hT1 _ hTl) hc.1 (hc.2.le.trans hτ8) h1
  have hmain := payer_sum (Finset.range m)
    (fun l => rep (if Obtuse (T l) ∧ ex (T l) < τ₀ then nb (T l) else T l))
    (fun l => Obtuse (T l) ∧ ex (T l) < τ₀) (fun l => kappa τ₀ * width ((‖P‖)⁻¹ • P) (T l)) ex
    (2 * kappa τ₀) (3986 / 10000) h1 h3 hw (by linarith) (by linarith) hself hpay
  calc kappa τ₀ * ‖P‖ ≤ kappa τ₀ * ∑ l ∈ Finset.range m, width ((‖P‖)⁻¹ • P) (T l) :=
        mul_le_mul_of_nonneg_left hwidth hκ.le
    _ = ∑ l ∈ Finset.range m, kappa τ₀ * width ((‖P‖)⁻¹ • P) (T l) := Finset.mul_sum _ _ _
    _ ≤ _ := hmain
    _ ≤ ∑ r ∈ R, ex r := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r hr _ => ex_nonneg r (hRD r hr).2)
        intro r hr
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hr
        have hl' := Finset.mem_range.1 hl
        by_cases hc : Obtuse (T l) ∧ ex (T l) < τ₀
        · rw [if_pos hc]
          exact hrepR _ (hmemN l hl' hc.1 hc.2)
        · rw [if_neg hc]
          exact hrepR _ (hmemT l hl')
end
end Erdos99Lean.BandSplit
end

section -- Erdos99Lean.Defs
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
def IsOptimal (n : ℕ) (A : Finset R2d) : Prop :=
  A.card = n ∧ Erdos99.HasMinDist1 A ∧
    IsMinOn (fun B : Finset R2d => Metric.diam (B : Set R2d))
      {B : Finset R2d | B.card = n ∧ Erdos99.HasMinDist1 B} A
def HasUnitTriangle (A : Finset R2d) : Prop :=
  ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, Erdos99.FormsEquilateralTriangle p q r
def TriangleFree (A : Finset R2d) : Prop := ¬ HasUnitTriangle A
noncomputable def unitPairs (A : Finset R2d) : Finset (R2d × R2d) :=
  (A ×ˢ A).filter (fun pq => dist pq.1 pq.2 = 1)
noncomputable def numUnitPairs (A : Finset R2d) : ℕ := (unitPairs A).card
noncomputable def core (A : Finset R2d) : Finset R2d :=
  A.filter (fun p => ∃ q ∈ A, dist p q = 1)
noncomputable def rattlers (A : Finset R2d) : Finset R2d := A \ core A
noncomputable def diamPairs (A : Finset R2d) : Finset (R2d × R2d) :=
  (A ×ˢ A).filter (fun pq => dist pq.1 pq.2 = Metric.diam (A : Set R2d))
noncomputable def numDiamPairs (A : Finset R2d) : ℕ := (diamPairs A).card
noncomputable def diamPoints (A : Finset R2d) : Finset R2d :=
  A.filter (fun p => ∃ q ∈ A, dist p q = Metric.diam (A : Set R2d))
def IsMinimalOptimum (n : ℕ) (A : Finset R2d) : Prop :=
  IsOptimal n A ∧ TriangleFree A ∧
    ∀ B : Finset R2d, IsOptimal n B → TriangleFree B → numUnitPairs A ≤ numUnitPairs B
def IsLexMinimalOptimum (n : ℕ) (A : Finset R2d) : Prop :=
  IsMinimalOptimum n A ∧
    ∀ B : Finset R2d, IsMinimalOptimum n B → numDiamPairs A ≤ numDiamPairs B
theorem erdos_99_iff_isOptimal :
    Erdos99.erdos_99_prop ↔
      ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset R2d, IsOptimal n A → HasUnitTriangle A := by
  constructor
  · intro h
    filter_upwards [h] with n hn A hA
    exact hn A hA.1 hA.2.1 hA.2.2
  · intro h
    filter_upwards [h] with n hn A h1 h2 h3
    exact hn A ⟨h1, h2, h3⟩
theorem isOptimal_iff (n : ℕ) (A : Finset R2d) :
    IsOptimal n A ↔
      A.card = n ∧ Erdos99.HasMinDist1 A ∧
        ∀ B : Finset R2d, B.card = n → Erdos99.HasMinDist1 B →
          Metric.diam (A : Set R2d) ≤ Metric.diam (B : Set R2d) := by
  unfold IsOptimal
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun B hB1 hB2 => h3 ⟨hB1, hB2⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun B hB => h3 B hB.1 hB.2⟩
theorem mem_unitPairs (A : Finset R2d) (p q : R2d) :
    (p, q) ∈ unitPairs A ↔ p ∈ A ∧ q ∈ A ∧ dist p q = 1 := by
  simp [unitPairs, and_assoc]
theorem mem_core (A : Finset R2d) (p : R2d) :
    p ∈ core A ↔ p ∈ A ∧ ∃ q ∈ A, dist p q = 1 := by
  simp [core]
theorem mem_rattlers (A : Finset R2d) (p : R2d) :
    p ∈ rattlers A ↔ p ∈ A ∧ ∀ q ∈ A, dist p q ≠ 1 := by
  unfold rattlers
  rw [Finset.mem_sdiff, mem_core]
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun q hq hd => h ⟨hp, q, hq, hd⟩⟩
  · rintro ⟨hp, h⟩
    refine ⟨hp, ?_⟩
    rintro ⟨_, q, hq, hd⟩
    exact h q hq hd
theorem mem_diamPairs (A : Finset R2d) (p q : R2d) :
    (p, q) ∈ diamPairs A ↔ p ∈ A ∧ q ∈ A ∧ dist p q = Metric.diam (A : Set R2d) := by
  simp [diamPairs, and_assoc]
theorem mem_diamPoints (A : Finset R2d) (p : R2d) :
    p ∈ diamPoints A ↔ p ∈ A ∧ ∃ q ∈ A, dist p q = Metric.diam (A : Set R2d) := by
  simp [diamPoints]
theorem core_subset (A : Finset R2d) : core A ⊆ A := Finset.filter_subset _ _
theorem diamPoints_subset (A : Finset R2d) : diamPoints A ⊆ A := Finset.filter_subset _ _
theorem card_core_le (A : Finset R2d) : (core A).card ≤ A.card :=
  Finset.card_le_card (core_subset A)
theorem swap_mem_unitPairs (A : Finset R2d) (p q : R2d) (h : (p, q) ∈ unitPairs A) :
    (q, p) ∈ unitPairs A := by
  rw [mem_unitPairs] at h ⊢
  exact ⟨h.2.1, h.1, by rw [dist_comm]; exact h.2.2⟩
theorem ne_of_mem_unitPairs (A : Finset R2d) (p q : R2d) (h : (p, q) ∈ unitPairs A) : p ≠ q := by
  rw [mem_unitPairs] at h
  intro hpq
  have h1 := h.2.2
  rw [hpq, dist_self] at h1
  exact zero_ne_one h1
theorem mem_core_iff_exists_unitPair (A : Finset R2d) (p : R2d) :
    p ∈ core A ↔ ∃ q, (p, q) ∈ unitPairs A := by
  rw [mem_core]
  constructor
  · rintro ⟨hp, q, hq, hd⟩
    exact ⟨q, (mem_unitPairs A p q).2 ⟨hp, hq, hd⟩⟩
  · rintro ⟨q, h⟩
    rw [mem_unitPairs] at h
    exact ⟨h.1, q, h.2.1, h.2.2⟩
theorem dist_le_diam (A : Finset R2d) (p q : R2d) (hp : p ∈ A) (hq : q ∈ A) :
    dist p q ≤ Metric.diam (A : Set R2d) :=
  Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
theorem exists_dist_eq_diam (A : Finset R2d) (hA : A.Nonempty) :
    ∃ p ∈ A, ∃ q ∈ A, dist p q = Metric.diam (A : Set R2d) := by
  obtain ⟨pq, hpq, hmax⟩ :=
    Finset.exists_max_image (A ×ˢ A) (fun pq : R2d × R2d => dist pq.1 pq.2) (hA.product hA)
  rw [Finset.mem_product] at hpq
  refine ⟨pq.1, hpq.1, pq.2, hpq.2, le_antisymm (dist_le_diam A _ _ hpq.1 hpq.2) ?_⟩
  refine Metric.diam_le_of_forall_dist_le dist_nonneg ?_
  intro x hx y hy
  exact hmax (x, y) (Finset.mem_product.2 ⟨hx, hy⟩)
theorem one_le_diam (A : Finset R2d) (h : Erdos99.HasMinDist1 A) :
    1 ≤ Metric.diam (A : Set R2d) := by
  obtain ⟨p, hp, q, hq, hd⟩ := h.2
  rw [← hd]
  exact dist_le_diam A p q hp hq
theorem numUnitPairs_pos (A : Finset R2d) (h : Erdos99.HasMinDist1 A) : 0 < numUnitPairs A := by
  obtain ⟨p, hp, q, hq, hd⟩ := h.2
  exact Finset.card_pos.2 ⟨(p, q), (mem_unitPairs A p q).2 ⟨hp, hq, hd⟩⟩
theorem core_nonempty (A : Finset R2d) (h : Erdos99.HasMinDist1 A) : (core A).Nonempty := by
  obtain ⟨p, hp, q, hq, hd⟩ := h.2
  exact ⟨p, (mem_core A p).2 ⟨hp, q, hq, hd⟩⟩
theorem two_le_card (A : Finset R2d) (h : Erdos99.HasMinDist1 A) : 2 ≤ A.card := by
  obtain ⟨p, hp, q, hq, hd⟩ := h.2
  have hne : p ≠ q := by
    intro hpq
    rw [hpq, dist_self] at hd
    exact zero_ne_one hd
  exact Finset.one_lt_card.2 ⟨p, hp, q, hq, hne⟩
theorem IsMinimalOptimum.isOptimal {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A) :
    IsOptimal n A := h.1
theorem IsMinimalOptimum.triangleFree {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A) :
    TriangleFree A := h.2.1
theorem IsLexMinimalOptimum.isMinimalOptimum {n : ℕ} {A : Finset R2d}
    (h : IsLexMinimalOptimum n A) : IsMinimalOptimum n A := h.1
theorem exists_isMinimalOptimum (n : ℕ)
    (h : ∃ A : Finset R2d, IsOptimal n A ∧ TriangleFree A) :
    ∃ A : Finset R2d, IsMinimalOptimum n A := by
  have hex : ∃ m : ℕ, ∃ A : Finset R2d, IsOptimal n A ∧ TriangleFree A ∧ numUnitPairs A = m := by
    obtain ⟨A, hA1, hA2⟩ := h
    exact ⟨numUnitPairs A, A, hA1, hA2, rfl⟩
  obtain ⟨A, hA1, hA2, hA3⟩ := Nat.find_spec hex
  refine ⟨A, hA1, hA2, ?_⟩
  intro B hB1 hB2
  rw [hA3]
  exact Nat.find_min' hex ⟨B, hB1, hB2, rfl⟩
theorem exists_isLexMinimalOptimum (n : ℕ)
    (h : ∃ A : Finset R2d, IsOptimal n A ∧ TriangleFree A) :
    ∃ A : Finset R2d, IsLexMinimalOptimum n A := by
  have hex : ∃ m : ℕ, ∃ A : Finset R2d, IsMinimalOptimum n A ∧ numDiamPairs A = m := by
    obtain ⟨A, hA⟩ := exists_isMinimalOptimum n h
    exact ⟨numDiamPairs A, A, hA, rfl⟩
  obtain ⟨A, hA1, hA2⟩ := Nat.find_spec hex
  refine ⟨A, hA1, ?_⟩
  intro B hB
  rw [hA2]
  exact Nat.find_min' hex ⟨B, hB, rfl⟩
end Erdos99Lean
end

section -- Reduction.DensityBound
namespace E99.DensityBound
section Basic
open scoped BigOperators Real
open Filter
noncomputable section
open Classical
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def IsSeparated (X : Finset Plane) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y
def diam (X : Finset Plane) : ℝ := Metric.diam (X : Set Plane)
lemma dist_le_diam {X : Finset Plane} {x y : Plane} (hx : x ∈ X) (hy : y ∈ X) :
    dist x y ≤ diam X :=
  Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hx hy
def cDensity : ℝ := π / (2 * Real.sqrt 3)
end
end Basic
section DiamGraph
open scoped BigOperators Real
open Filter
noncomputable section
open Classical
lemma dist_sq_coord (p q : Plane) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]
end
end DiamGraph
section Isodiametric
open scoped Real
open MeasureTheory Set
noncomputable section
lemma lintegral_ray_le {S : Set ℝ} {a : ℝ} (ha : 0 ≤ a) (hS : ∀ r ∈ S, 0 < r → r ≤ a) :
    ∫⁻ r in Ioi 0, ENNReal.ofReal r * S.indicator 1 r ≤ ENNReal.ofReal (a ^ 2 / 2) := by
  calc ∫⁻ r in Ioi 0, ENNReal.ofReal r * S.indicator 1 r
      ≤ ∫⁻ r in Ioi 0, (Iic a).indicator (fun r => ENNReal.ofReal r) r := by
        refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
        by_cases hrS : r ∈ S
        · have : r ∈ Iic a := hS r hrS hr
          simp [hrS, this]
        · simp [hrS]
    _ = ∫⁻ r in Ioc 0 a, ENNReal.ofReal r := by
        rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
          Set.Iic_inter_Ioi]
    _ = ENNReal.ofReal (a ^ 2 / 2) := by
        rw [← ofReal_integral_eq_lintegral_ofReal]
        · rw [← intervalIntegral.integral_of_le ha, integral_id]; ring_nf
        · exact (continuous_id.integrableOn_Icc).mono_set Ioc_subset_Icc_self
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr using hr.1.le
lemma sSup_sq_add_sSup_sq_le {S T : Set ℝ} {d : ℝ} (hd : 0 ≤ d) (hS : ∀ r ∈ S, 0 < r ∧ r ≤ d)
    (hT : ∀ r ∈ T, 0 < r ∧ r ≤ d) (hST : ∀ r ∈ S, ∀ s ∈ T, r ^ 2 + s ^ 2 ≤ d ^ 2) :
    sSup S ^ 2 + sSup T ^ 2 ≤ d ^ 2 ∧ 0 ≤ sSup S ∧ 0 ≤ sSup T := by
  have h0S : 0 ≤ sSup S := Real.sSup_nonneg fun r hr => (hS r hr).1.le
  have h0T : 0 ≤ sSup T := Real.sSup_nonneg fun r hr => (hT r hr).1.le
  have hleS : sSup S ≤ d := by
    rcases S.eq_empty_or_nonempty with h | h
    · rw [h, Real.sSup_empty]; exact hd
    · exact csSup_le h fun r hr => (hS r hr).2
  have hleT : sSup T ≤ d := by
    rcases T.eq_empty_or_nonempty with h | h
    · rw [h, Real.sSup_empty]; exact hd
    · exact csSup_le h fun r hr => (hT r hr).2
  refine ⟨?_, h0S, h0T⟩
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · rw [hSe, Real.sSup_empty]; nlinarith
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · rw [hTe, Real.sSup_empty]; nlinarith
  have key : ∀ s ∈ T, s ^ 2 ≤ d ^ 2 - sSup S ^ 2 := by
    intro s hs
    have : sSup S ≤ √(d ^ 2 - s ^ 2) :=
      csSup_le hSne fun r hr => Real.le_sqrt_of_sq_le (by linarith [hST r hr s hs])
    have h2 := pow_le_pow_left₀ h0S this 2
    rw [Real.sq_sqrt (by nlinarith [hST _ hSne.some_mem s hs, sq_nonneg (hSne.some)])] at h2
    linarith
  have : sSup T ≤ √(d ^ 2 - sSup S ^ 2) :=
    csSup_le hTne fun s hs => Real.le_sqrt_of_sq_le (key s hs)
  have h2 := pow_le_pow_left₀ h0T this 2
  rw [Real.sq_sqrt (by nlinarith)] at h2
  linarith
theorem volume_le_of_sq_dist_le {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) {d : ℝ} (hd : 0 ≤ d)
    (hdist : ∀ p ∈ A, ∀ q ∈ A, (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ d ^ 2)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ A) (hlow : ∀ p ∈ A, x₀.2 ≤ p.2) :
    volume A ≤ ENNReal.ofReal (π * d ^ 2 / 4) := by
  set A' := (fun p => p + x₀) ⁻¹' A with hA'def
  have hA' : MeasurableSet A' := hA.preimage (measurable_id.add_const _)
  have hvol : volume A' = volume A := measure_preimage_add_right _ _ _
  have h0 : (0 : ℝ × ℝ) ∈ A' := by simp [A', hx₀]
  have hup : ∀ p ∈ A', 0 ≤ p.2 := fun p hp => by
    have := hlow _ hp; simp at this; linarith
  have hd' : ∀ p ∈ A', ∀ q ∈ A', (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ d ^ 2 := by
    intro p hp q hq
    have := hdist _ hp _ hq
    simp only [Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub] at this
    exact this
  set P : ℝ → ℝ → ℝ × ℝ := fun r θ => (r * Real.cos θ, r * Real.sin θ) with hP
  set F : ℝ → ENNReal := fun θ =>
    ∫⁻ r in Ioi 0, ENNReal.ofReal r * {r | P r θ ∈ A'}.indicator 1 r with hF
  have hmeas : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal q.1 * A'.indicator 1 (P q.1 q.2)) := by
    refine (ENNReal.measurable_ofReal.comp measurable_fst).mul ?_
    exact (measurable_one.indicator hA').comp (by fun_prop)
  have hpolar : volume A' = ∫⁻ θ in Ioo (-π) π, F θ := by
    classical
    rw [← lintegral_indicator_one hA', ← lintegral_comp_polarCoord_symm, polarCoord_target,
      Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ ?_]
    · rw [lintegral_lintegral_swap]
      · refine lintegral_congr fun θ => lintegral_congr fun r => ?_
        simp only [polarCoord_symm_apply, smul_eq_mul, P, Set.indicator, Set.mem_setOf_eq,
          Pi.one_apply]
      · exact hmeas.aemeasurable.congr
          (Filter.Eventually.of_forall fun q => by
            simp only [Function.uncurry, polarCoord_symm_apply, smul_eq_mul, P])
    · exact hmeas.aemeasurable.congr (Filter.Eventually.of_forall fun q => by
        simp only [polarCoord_symm_apply, smul_eq_mul, P])
  have hray : ∀ θ r, P r θ ∈ A' → 0 < r → r ≤ d := by
    intro θ r hr hr0
    have := hd' _ hr _ h0
    simp only [P, Prod.fst_zero, Prod.snd_zero, sub_zero] at this
    have e : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [e] at this
    exact (pow_le_pow_iff_left₀ hr0.le hd two_ne_zero).1 this
  have hneg : ∀ θ ∈ Ioo (-π) 0, F θ = 0 := by
    intro θ hθ
    have hs : Real.sin θ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hθ.2 hθ.1
    refine setLIntegral_eq_zero_iff' measurableSet_Ioi ?_ |>.2 ?_
    · exact (ENNReal.measurable_ofReal.mul ((measurable_one.indicator hA').comp
        (by fun_prop))).aemeasurable
    · refine Filter.Eventually.of_forall fun r hr => ?_
      have : P r θ ∉ A' := fun h => by
        have := hup _ h; simp only [P] at this; nlinarith [mem_Ioi.1 hr]
      simp [Set.indicator, this]
  have hpair : ∀ θ, F θ + F (θ + π / 2) ≤ ENNReal.ofReal (d ^ 2 / 2) := by
    intro θ
    set S := {r | P r θ ∈ A'} ∩ Ioi 0
    set T := {r | P r (θ + π / 2) ∈ A'} ∩ Ioi 0
    obtain ⟨hsum, h0S, h0T⟩ := sSup_sq_add_sSup_sq_le (S := S) (T := T) hd
      (fun r hr => ⟨hr.2, hray θ r hr.1 hr.2⟩)
      (fun r hr => ⟨hr.2, hray _ r hr.1 hr.2⟩) (by
        intro r hr s hs
        have := hd' _ hr.1 _ hs.1
        simp only [P, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at this
        nlinarith [Real.sin_sq_add_cos_sq θ])
    have b1 : F θ ≤ ENNReal.ofReal (sSup S ^ 2 / 2) := lintegral_ray_le h0S fun r hr hr0 =>
      le_csSup ⟨d, fun x hx => hray θ x hx.1 hx.2⟩ ⟨hr, hr0⟩
    have b2 : F (θ + π / 2) ≤ ENNReal.ofReal (sSup T ^ 2 / 2) :=
      lintegral_ray_le h0T fun r hr hr0 =>
        le_csSup ⟨d, fun x hx => hray _ x hx.1 hx.2⟩ ⟨hr, hr0⟩
    calc F θ + F (θ + π / 2) ≤ ENNReal.ofReal (sSup S ^ 2 / 2) + ENNReal.ofReal (sSup T ^ 2 / 2) := add_le_add b1 b2
      _ = ENNReal.ofReal (sSup S ^ 2 / 2 + sSup T ^ 2 / 2) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal (d ^ 2 / 2) := ENNReal.ofReal_le_ofReal (by linarith)
  rw [← hvol, hpolar]
  have hsplit : Ioo (-π) π = Ioo (-π) 0 ∪ (Ico 0 (π / 2) ∪ Ico (π / 2) π) := by
    ext θ; simp only [mem_Ioo, mem_union, mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : θ < 0
      · left; exact ⟨h1, h⟩
      · right; by_cases h' : θ < π / 2
        · left; exact ⟨le_of_not_gt h, h'⟩
        · right; exact ⟨le_of_not_gt h', h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith [Real.pi_pos]
  have hshift : ∫⁻ θ in Ico (π / 2) π, F θ = ∫⁻ θ in Ico 0 (π / 2), F (θ + π / 2) := by
    rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico,
      ← lintegral_add_right_eq_self (μ := volume) _ (π / 2)]
    refine lintegral_congr fun θ => ?_
    by_cases h : θ ∈ Ico 0 (π / 2)
    · have h' : θ + π / 2 ∈ Ico (π / 2) π := by
        obtain ⟨h1, h2⟩ := h; constructor <;> linarith
      simp [Set.indicator, h, h']
    · have h' : θ + π / 2 ∉ Ico (π / 2) π := by
        intro ⟨h1, h2⟩; exact h ⟨by linarith, by linarith⟩
      simp [Set.indicator, h, h']
  calc ∫⁻ θ in Ioo (-π) π, F θ
      ≤ (∫⁻ θ in Ioo (-π) 0, F θ) + ((∫⁻ θ in Ico 0 (π / 2), F θ) +
          ∫⁻ θ in Ico (π / 2) π, F θ) := by
        rw [hsplit]
        exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl (lintegral_union_le _ _ _))
    _ = (∫⁻ θ in Ico 0 (π / 2), F θ) + ∫⁻ θ in Ico 0 (π / 2), F (θ + π / 2) := by
        rw [setLIntegral_congr_fun measurableSet_Ioo hneg, lintegral_zero, zero_add, hshift]
    _ ≤ ∫⁻ θ in Ico 0 (π / 2), (F θ + F (θ + π / 2)) := le_lintegral_add _ _
    _ ≤ ∫⁻ θ in Ico 0 (π / 2), ENNReal.ofReal (d ^ 2 / 2) := lintegral_mono fun θ => hpair θ
    _ = ENNReal.ofReal (π * d ^ 2 / 4) := by
        rw [setLIntegral_const, Real.volume_Ico, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
        ring_nf
theorem volume_le_of_isCompact {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty) {d : ℝ}
    (hd : 0 ≤ d) (hdist : ∀ p ∈ K, ∀ q ∈ K, dist p q ≤ d) :
    volume K ≤ ENNReal.ofReal (π * d ^ 2 / 4) := by
  set e : Plane → ℝ × ℝ := fun p => (p 0, p 1) with he
  have hpres : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (ι := Fin 2))
  have hcont : Continuous e := by fun_prop
  have hinj : Function.Injective e := fun p q h => by
    simp only [e, Prod.mk.injEq] at h
    ext i; fin_cases i
    · exact h.1
    · exact h.2
  set A := e '' K
  have hA : IsCompact A := hK.image hcont
  obtain ⟨x₀, hx₀, hmin⟩ := hA.exists_isMinOn (hne.image e) continuous_snd.continuousOn
  have hpre : e ⁻¹' A = K := hinj.preimage_image K
  rw [← hpre, hpres.measure_preimage hA.isClosed.measurableSet.nullMeasurableSet]
  refine volume_le_of_sq_dist_le hA.isClosed.measurableSet hd ?_ hx₀ fun p hp => hmin hp
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  have h := dist_sq_coord p q
  have h2 := pow_le_pow_left₀ dist_nonneg (hdist p hp q hq) 2
  simp only [e]
  linarith
end
end Isodiametric
section Density
open Real MeasureTheory Set
noncomputable section
def tdot (θ : ℝ) (y : ℝ × ℝ) : ℝ := cos θ * y.1 + sin θ * y.2
def nsq (y : ℝ × ℝ) : ℝ := y.1 ^ 2 + y.2 ^ 2
def capLoss (y : ℝ × ℝ) (θ : ℝ) : ℝ :=
  if √3 / 2 * nsq y < tdot θ y then 1 / 6 - nsq y ^ 2 / (8 * tdot θ y ^ 2) else 0
def capAct (y : ℝ × ℝ) (θ : ℝ) : ℝ := if √3 / 2 * nsq y < tdot θ y then 1 else 0
lemma cos_gt_iff {α x : ℝ} (hα0 : 0 ≤ α) (hαπ : α ≤ π) (hx1 : -π ≤ x) (hx2 : x ≤ π) :
    cos α < cos x ↔ x ∈ Ioo (-α) α := by
  have key : ∀ y, 0 ≤ y → y ≤ π → (cos α < cos y ↔ y < α) := by
    intro y hy0 hyπ
    constructor
    · intro h; by_contra hc; push_neg at hc
      rcases hc.lt_or_eq with hc | rfl
      · exact absurd h (not_lt.2 (cos_lt_cos_of_nonneg_of_le_pi hα0 hyπ hc).le)
      · exact lt_irrefl _ h
    · intro h; exact cos_lt_cos_of_nonneg_of_le_pi hy0 hαπ h
  rcases le_total 0 x with hx | hx
  · rw [key x hx hx2]; constructor
    · intro h; exact ⟨by linarith, h⟩
    · intro h; exact h.2
  · rw [← cos_neg x, key (-x) (by linarith) (by linarith)]; constructor
    · intro h; exact ⟨by linarith, by linarith⟩
    · intro h; linarith [h.1]
lemma integral_indicator_Ioo {α : ℝ} (hα0 : 0 ≤ α) (hαπ : α ≤ π) (F : ℝ → ℝ) :
    ∫ x in (-π)..π, (if cos α < cos x then F x else 0) = ∫ x in (-α)..α, F x := by
  have hπ := pi_pos
  rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
  have h1 : ∀ x ∈ Ioc (-π) π, (if cos α < cos x then F x else 0) = (Ioo (-α) α).indicator F x := by
    intro x hx
    by_cases h : cos α < cos x
    · rw [if_pos h, indicator_of_mem ((cos_gt_iff hα0 hαπ hx.1.le hx.2).1 h)]
    · rw [if_neg h, indicator_of_notMem (fun hm => h ((cos_gt_iff hα0 hαπ hx.1.le hx.2).2 hm))]
  rw [setIntegral_congr_fun measurableSet_Ioc h1, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo]
  have : Ioo (-α) α ∩ Ioc (-π) π = Ioo (-α) α := by
    ext x; simp only [mem_inter_iff, mem_Ioo, mem_Ioc]; constructor
    · intro h; exact h.1
    · intro h; exact ⟨h, by linarith [h.1], by linarith [h.2]⟩
  rw [this, integral_Ioc_eq_integral_Ioo]
lemma cap_integral_le {c : ℝ} (hc1 : √3 / 2 ≤ c) (hc2 : c < 1) :
    ∫ x in (-π)..π, (if c < cos x then 1 / 6 - c ^ 2 / (6 * cos x ^ 2) else 0) ≤
      (2 * π - 3 * √3) / (12 * π) * ∫ x in (-π)..π, (if c < cos x then (1 : ℝ) else 0) := by
  have hπ := pi_pos
  have h3 : (0 : ℝ) < √3 := by positivity
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc0 : 0 < c := by linarith
  set α := arccos c with hαdef
  have hcα : cos α = c := cos_arccos (by linarith) hc2.le
  have hα0 : 0 < α := arccos_pos.2 hc2
  have hα6 : α ≤ π / 6 := by
    have : arccos c ≤ arccos (√3 / 2) := arccos_le_arccos hc1
    rwa [show √3 / 2 = cos (π / 6) by rw [cos_pi_div_six], arccos_cos (by positivity)
      (by linarith)] at this
  have hαπ : α ≤ π := by linarith
  have e1 := integral_indicator_Ioo hα0.le hαπ (fun x => 1 / 6 - c ^ 2 / (6 * cos x ^ 2))
  have e2 := integral_indicator_Ioo hα0.le hαπ (fun _ => (1 : ℝ))
  rw [hcα] at e1 e2
  rw [e1, e2]
  have hcos : ∀ x ∈ uIcc (-α) α, 0 < cos x := by
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have htan : ∫ x in (-α)..α, 1 / cos x ^ 2 = tan α - tan (-α) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x hx; exact hasDerivAt_tan (hcos x hx).ne'
    · apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.div continuousOn_const (continuous_cos.pow 2).continuousOn
      intro x hx; exact pow_ne_zero _ (hcos x hx).ne'
  have hint : ∫ x in (-α)..α, (1 / 6 - c ^ 2 / (6 * cos x ^ 2)) =
      α / 3 - c ^ 2 / 6 * (2 * tan α) := by
    have hi : IntervalIntegrable (fun x => 1 / cos x ^ 2) volume (-α) α := by
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.div continuousOn_const (continuous_cos.pow 2).continuousOn
      intro x hx; exact pow_ne_zero _ (hcos x hx).ne'
    have : (fun x => 1 / 6 - c ^ 2 / (6 * cos x ^ 2)) =
        fun x => 1 / 6 - c ^ 2 / 6 * (1 / cos x ^ 2) := by
      ext x; field_simp
    rw [this, intervalIntegral.integral_sub intervalIntegrable_const (hi.const_mul _),
      intervalIntegral.integral_const_mul, htan, intervalIntegral.integral_const, tan_neg]
    simp; ring
  rw [hint, intervalIntegral.integral_const]
  simp only [smul_eq_mul, mul_one, sub_neg_eq_add]
  rw [hαdef, tan_arccos]
  have hs : 0 ≤ √(1 - c ^ 2) := Real.sqrt_nonneg _
  have hsin : sin (2 * α) = 2 * c * √(1 - c ^ 2) := by
    rw [sin_two_mul, hαdef, sin_arccos, cos_arccos (by linarith) hc2.le]; ring
  have hconc : 3 * √3 / π * α ≤ sin (2 * α) := by
    have hcon := strictConcaveOn_sin_Icc.concaveOn
    have ht0 : 0 ≤ 6 * α / π := by positivity
    have ht1 : 6 * α / π ≤ 1 := by rw [div_le_one hπ]; linarith
    have := hcon.2 (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl, hπ.le⟩)
      (show π / 3 ∈ Icc 0 π from ⟨by positivity, by linarith⟩)
      (show 0 ≤ 1 - 6 * α / π by linarith) ht0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, sin_zero, sin_pi_div_three] at this
    have e : 6 * α / π * (π / 3) = 2 * α := by field_simp; ring
    rw [e] at this
    have e2 : 3 * √3 / π * α = 6 * α / π * (√3 / 2) := by field_simp; ring
    linarith
  rw [hsin] at hconc
  rw [← hαdef]
  have e3 : c ^ 2 / 6 * (2 * (√(1 - c ^ 2) / c)) = c * √(1 - c ^ 2) / 3 := by
    field_simp; ring
  rw [e3]
  have e4 : (2 * π - 3 * √3) / (12 * π) * (α + α) = α / 3 - √3 / (2 * π) * α := by
    field_simp; ring
  rw [e4]
  have e5 : 3 * √3 / π * α = 6 * (√3 / (2 * π) * α) := by field_simp; ring
  linarith
lemma exists_polar (y : ℝ × ℝ) : ∃ φ, y.1 = √(nsq y) * cos φ ∧ y.2 = √(nsq y) * sin φ := by
  refine ⟨Complex.arg ⟨y.1, y.2⟩, ?_, ?_⟩
  · have := Complex.norm_mul_cos_arg (⟨y.1, y.2⟩ : ℂ)
    rw [Complex.norm_eq_sqrt_sq_add_sq] at this
    simpa [nsq] using this.symm
  · have := Complex.norm_mul_sin_arg (⟨y.1, y.2⟩ : ℂ)
    rw [Complex.norm_eq_sqrt_sq_add_sq] at this
    simpa [nsq] using this.symm
lemma tdot_polar {y : ℝ × ℝ} {φ R : ℝ} (h1 : y.1 = R * cos φ) (h2 : y.2 = R * sin φ)
    (θ : ℝ) : tdot θ y = R * cos (θ - φ) := by
  rw [tdot, h1, h2, cos_sub]; ring
lemma periodic_shift_integral {G : ℝ → ℝ} (hG : Function.Periodic G (2 * π)) (φ : ℝ) :
    ∫ θ in (-π)..π, G (θ - φ) = ∫ x in (-π)..π, G x := by
  rw [intervalIntegral.integral_comp_sub_right]
  have e1 : π - φ = (-π - φ) + 2 * π := by ring
  have e2 : π = -π + 2 * π := by ring
  rw [e1, hG.intervalIntegral_add_eq (-π - φ) (-π), ← e2]
lemma capLoss_integral_le {y : ℝ × ℝ} (hy : 1 ≤ nsq y) :
    ∫ θ in (-π)..π, capLoss y θ ≤
      (2 * π - 3 * √3) / (12 * π) * ∫ θ in (-π)..π, capAct y θ := by
  obtain ⟨φ, h1, h2⟩ := exists_polar y
  set R := √(nsq y) with hR
  have hR1 : 1 ≤ R := by rw [hR]; exact Real.one_le_sqrt.2 hy
  have hRsq : nsq y = R ^ 2 := by rw [hR, Real.sq_sqrt (by linarith)]
  clear_value R
  have h3 : (0 : ℝ) < √3 := by positivity
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3ge : √3 / 2 ≤ √3 / 2 * R := by nlinarith
  have hcond : ∀ θ, (√3 / 2 * nsq y < tdot θ y ↔ √3 / 2 * R < cos (θ - φ)) := by
    intro θ
    rw [tdot_polar h1 h2, hRsq]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  by_cases hc : 1 ≤ √3 / 2 * R
  · have hz : ∀ θ, ¬ (√3 / 2 * nsq y < tdot θ y) := by
      intro θ h; rw [hcond] at h; linarith [cos_le_one (θ - φ)]
    simp [capLoss, capAct, hz]
  push_neg at hc
  set c := √3 / 2 * R with hcdef
  set G : ℝ → ℝ := fun x => if c < cos x then 1 / 6 - c ^ 2 / (6 * cos x ^ 2) else 0
  set A : ℝ → ℝ := fun x => if c < cos x then 1 else 0
  have hL : ∀ θ, capLoss y θ = G (θ - φ) := by
    intro θ
    simp only [capLoss, G]
    by_cases h : c < cos (θ - φ)
    · rw [if_pos ((hcond θ).2 h), if_pos h, tdot_polar h1 h2, hRsq, hcdef]
      have hcos : 0 < cos (θ - φ) := by linarith
      field_simp
      rw [h33]; ring
    · rw [if_neg (fun h' => h ((hcond θ).1 h')), if_neg h]
  have hA : ∀ θ, capAct y θ = A (θ - φ) := by
    intro θ
    simp only [capAct, A]
    by_cases h : c < cos (θ - φ)
    · rw [if_pos ((hcond θ).2 h), if_pos h]
    · rw [if_neg (fun h' => h ((hcond θ).1 h')), if_neg h]
  have hGp : Function.Periodic G (2 * π) := fun x => by simp only [G, cos_add_two_pi]
  have hAp : Function.Periodic A (2 * π) := fun x => by simp only [A, cos_add_two_pi]
  simp_rw [hL, hA]
  rw [periodic_shift_integral hGp, periodic_shift_integral hAp]
  exact cap_integral_le h3ge hc
lemma act_unique {y1 y2 : ℝ × ℝ} {θ : ℝ} (hn1 : 1 ≤ nsq y1) (hn2 : 1 ≤ nsq y2)
    (h12 : 1 ≤ nsq (y1 - y2)) (ha1 : √3 / 2 * nsq y1 < tdot θ y1)
    (ha2 : √3 / 2 * nsq y2 < tdot θ y2) : False := by
  have hs : (0 : ℝ) < √3 := by positivity
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcs := sin_sq_add_cos_sq θ
  have m1 := mul_lt_mul_of_pos_left ha1 hs
  have m2 := mul_lt_mul_of_pos_left ha2 hs
  have hsq := add_nonneg (sq_nonneg (3 * cos θ - √3 * (y1.1 + y2.1)))
    (sq_nonneg (3 * sin θ - √3 * (y1.2 + y2.2)))
  simp only [nsq, tdot, Prod.fst_sub, Prod.snd_sub] at *
  nlinarith
lemma not_act_lt {y : ℝ × ℝ} {θ r : ℝ} (hn : 1 ≤ nsq y) (hr : 0 < r) (hr3 : r ^ 2 < 1 / 3)
    (hna : ¬ √3 / 2 * nsq y < tdot θ y) : 2 * r * tdot θ y < nsq y := by
  push_neg at hna
  have hs : (0 : ℝ) < √3 := by positivity
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases le_or_gt (tdot θ y) 0 with ht | ht
  · nlinarith
  · have h1 : √3 * r < 1 := by nlinarith
    nlinarith
lemma capLoss_nonneg (y : ℝ × ℝ) (θ : ℝ) (hn : 1 ≤ nsq y) : 0 ≤ capLoss y θ := by
  unfold capLoss
  split_ifs with h
  · have hs : (0 : ℝ) < √3 := by positivity
    have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have ht : 0 < tdot θ y := by nlinarith
    have h2 : 3 * nsq y ^ 2 < 4 * tdot θ y ^ 2 := by
      have h0 : 0 ≤ √3 * nsq y := by nlinarith
      have := pow_lt_pow_left₀ (show √3 * nsq y < 2 * tdot θ y by linarith) h0 two_ne_zero
      nlinarith
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith
  · exact le_rfl
lemma capLoss_le (y : ℝ × ℝ) (θ : ℝ) : capLoss y θ ≤ 1 / 6 := by
  unfold capLoss
  split_ifs with h
  · have : 0 ≤ nsq y ^ 2 / (8 * tdot θ y ^ 2) := by positivity
    linarith
  · norm_num
lemma measurable_capLoss (y : ℝ × ℝ) : Measurable (capLoss y) := by
  unfold capLoss tdot
  refine Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop)
    measurable_const
lemma measurable_capAct (y : ℝ × ℝ) : Measurable (capAct y) := by
  unfold capAct tdot
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const
    measurable_const
lemma intervalIntegrable_of_bdd {f : ℝ → ℝ} (hf : Measurable f) (M : ℝ) (hM : ∀ x, |f x| ≤ M)
    (a b : ℝ) : IntervalIntegrable f volume a b := by
  refine (intervalIntegrable_iff).2 ?_
  refine Measure.integrableOn_of_bounded (M := M) (by simp) hf.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by simpa using hM x
lemma ray_ge {S : Set ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hS : Ioo 0 ρ ⊆ S) :
    ENNReal.ofReal (ρ ^ 2 / 2) ≤ ∫⁻ r in Ioi 0, ENNReal.ofReal r * S.indicator 1 r := by
  calc ENNReal.ofReal (ρ ^ 2 / 2) = ∫⁻ r in Ioo 0 ρ, ENNReal.ofReal r := by
        rw [← ofReal_integral_eq_lintegral_ofReal]
        · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ, integral_id]
          ring_nf
        · exact (continuous_id.integrableOn_Icc).mono_set Ioo_subset_Icc_self
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using hr.1.le
    _ = ∫⁻ r in Ioi 0, (Ioo 0 ρ).indicator (fun r => ENNReal.ofReal r) r := by
        rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          Set.inter_eq_left.2 Ioo_subset_Ioi_self]
    _ ≤ _ := by
        refine lintegral_mono fun r => ?_
        by_cases hr : r ∈ Ioo 0 ρ
        · simp [hr, hS hr]
        · simp [hr]
def cellSet (Y : Finset (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {z | nsq z < 1 / 3 ∧ ∀ y ∈ Y, 2 * (z.1 * y.1 + z.2 * y.2) < nsq y}
lemma mem_cellSet_ray (Y : Finset (ℝ × ℝ)) (r θ : ℝ) :
    (r * cos θ, r * sin θ) ∈ cellSet Y ↔ r ^ 2 < 1 / 3 ∧ ∀ y ∈ Y, 2 * r * tdot θ y < nsq y := by
  have e1 : nsq (r * cos θ, r * sin θ) = r ^ 2 := by
    simp only [nsq]; nlinarith [sin_sq_add_cos_sq θ]
  have e2 : ∀ y : ℝ × ℝ, 2 * ((r * cos θ, r * sin θ).1 * y.1 + (r * cos θ, r * sin θ).2 * y.2) =
      2 * r * tdot θ y := fun y => by simp only [tdot]; ring
  simp only [cellSet, mem_setOf_eq, e1, e2]
section
variable {Y : Finset (ℝ × ℝ)} (hY1 : ∀ y ∈ Y, 1 ≤ nsq y)
  (hY2 : ∀ y1 ∈ Y, ∀ y2 ∈ Y, y1 ≠ y2 → 1 ≤ nsq (y1 - y2))
include hY1 hY2
lemma not_act_of_act {y y' : ℝ × ℝ} {θ : ℝ} (hy : y ∈ Y) (hy' : y' ∈ Y) (hne : y' ≠ y)
    (ha : √3 / 2 * nsq y < tdot θ y) : ¬ √3 / 2 * nsq y' < tdot θ y' := fun ha' =>
  act_unique (hY1 y' hy') (hY1 y hy) (hY2 y' hy' y hy hne) ha' ha
lemma exists_rho (θ : ℝ) : ∃ ρ, 0 ≤ ρ ∧ Ioo 0 ρ ⊆ {r | (r * cos θ, r * sin θ) ∈ cellSet Y} ∧
    ρ ^ 2 / 2 = 1 / 6 - ∑ y ∈ Y, capLoss y θ := by
  have hs : (0 : ℝ) < √3 := by positivity
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  by_cases h : ∃ y ∈ Y, √3 / 2 * nsq y < tdot θ y
  · obtain ⟨y, hy, ha⟩ := h
    have hn := hY1 y hy
    have ht : 0 < tdot θ y := by nlinarith
    have hlt : √3 * nsq y < 2 * tdot θ y := by linarith
    have hsum : ∑ y' ∈ Y, capLoss y' θ = capLoss y θ := by
      refine Finset.sum_eq_single_of_mem y hy fun y' hy' hne => ?_
      simp only [capLoss, if_neg (not_act_of_act hY1 hY2 hy hy' hne ha)]
    refine ⟨nsq y / (2 * tdot θ y), by positivity, ?_, ?_⟩
    · intro r hr
      obtain ⟨hr0, hr1⟩ := hr
      rw [lt_div_iff₀ (by positivity)] at hr1
      have hr3 : r ^ 2 < 1 / 3 := by
        have : √3 * r < 1 := by nlinarith
        nlinarith
      refine (mem_cellSet_ray Y r θ).2 ⟨hr3, fun y' hy' => ?_⟩
      by_cases hne : y' = y
      · subst hne; linarith
      · exact not_act_lt (hY1 y' hy') hr0 hr3 (not_act_of_act hY1 hY2 hy hy' hne ha)
    · rw [hsum, capLoss, if_pos ha]
      field_simp
      ring
  · push_neg at h
    have hsum : ∑ y' ∈ Y, capLoss y' θ = 0 :=
      Finset.sum_eq_zero fun y' hy' => by simp only [capLoss, if_neg (not_lt.2 (h y' hy'))]
    refine ⟨1 / √3, by positivity, ?_, ?_⟩
    · intro r hr
      obtain ⟨hr0, hr1⟩ := hr
      rw [lt_div_iff₀ hs] at hr1
      have hr3 : r ^ 2 < 1 / 3 := by nlinarith
      exact (mem_cellSet_ray Y r θ).2 ⟨hr3, fun y' hy' =>
        not_act_lt (hY1 y' hy') hr0 hr3 (not_lt.2 (h y' hy'))⟩
    · rw [hsum, div_pow, h33]; ring
lemma sum_capAct_le (θ : ℝ) : ∑ y ∈ Y, capAct y θ ≤ 1 := by
  by_cases h : ∃ y ∈ Y, √3 / 2 * nsq y < tdot θ y
  · obtain ⟨y, hy, ha⟩ := h
    rw [Finset.sum_eq_single_of_mem y hy fun y' hy' hne => by
      simp only [capAct, if_neg (not_act_of_act hY1 hY2 hy hy' hne ha)]]
    simp only [capAct, if_pos ha, le_refl]
  · push_neg at h
    rw [Finset.sum_eq_zero fun y' hy' => by simp only [capAct, if_neg (not_lt.2 (h y' hy'))]]
    norm_num
end
theorem volume_cellSet_ge {Y : Finset (ℝ × ℝ)} (hY1 : ∀ y ∈ Y, 1 ≤ nsq y)
    (hY2 : ∀ y1 ∈ Y, ∀ y2 ∈ Y, y1 ≠ y2 → 1 ≤ nsq (y1 - y2)) :
    ENNReal.ofReal (√3 / 2) ≤ volume (cellSet Y) := by
  have hπ := pi_gt_three
  have hs : (0 : ℝ) < √3 := by positivity
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hmeas : MeasurableSet (cellSet Y) := by
    have : cellSet Y = {z | nsq z < 1 / 3} ∩
        ⋂ y ∈ Y, {z : ℝ × ℝ | 2 * (z.1 * y.1 + z.2 * y.2) < nsq y} := by
      ext z; simp [cellSet]
    rw [this]
    exact (measurableSet_lt (by unfold nsq; fun_prop) measurable_const).inter
      (Finset.measurableSet_biInter Y fun y _ => measurableSet_lt (by fun_prop) measurable_const)
  set A' := cellSet Y
  set P : ℝ → ℝ → ℝ × ℝ := fun r θ => (r * Real.cos θ, r * Real.sin θ) with hP
  set F : ℝ → ENNReal := fun θ =>
    ∫⁻ r in Ioi 0, ENNReal.ofReal r * {r | P r θ ∈ A'}.indicator 1 r with hF
  have hmeas2 : Measurable
      (fun q : ℝ × ℝ => ENNReal.ofReal q.1 * A'.indicator 1 (P q.1 q.2)) := by
    refine (ENNReal.measurable_ofReal.comp measurable_fst).mul ?_
    exact (measurable_one.indicator hmeas).comp (by fun_prop)
  have hpolar : volume A' = ∫⁻ θ in Ioo (-π) π, F θ := by
    classical
    rw [← lintegral_indicator_one hmeas, ← lintegral_comp_polarCoord_symm, polarCoord_target,
      Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ ?_]
    · rw [lintegral_lintegral_swap]
      · refine lintegral_congr fun θ => lintegral_congr fun r => ?_
        simp only [polarCoord_symm_apply, smul_eq_mul, P, Set.indicator, Set.mem_setOf_eq,
          Pi.one_apply]
      · exact hmeas2.aemeasurable.congr
          (Filter.Eventually.of_forall fun q => by
            simp only [Function.uncurry, polarCoord_symm_apply, smul_eq_mul, P])
    · exact hmeas2.aemeasurable.congr (Filter.Eventually.of_forall fun q => by
        simp only [polarCoord_symm_apply, smul_eq_mul, P])
  set h : ℝ → ℝ := fun θ => 1 / 6 - ∑ y ∈ Y, capLoss y θ with hhdef
  have hFge : ∀ θ, ENNReal.ofReal (h θ) ≤ F θ := by
    intro θ
    obtain ⟨ρ, hρ0, hS, hρ⟩ := exists_rho hY1 hY2 θ
    show ENNReal.ofReal (1 / 6 - ∑ y ∈ Y, capLoss y θ) ≤ F θ
    rw [← hρ]; exact ray_ge hρ0 hS
  have hh0 : ∀ θ, 0 ≤ h θ := by
    intro θ
    obtain ⟨ρ, hρ0, hS, hρ⟩ := exists_rho hY1 hY2 θ
    show 0 ≤ 1 / 6 - ∑ y ∈ Y, capLoss y θ
    rw [← hρ]; positivity
  have hLi : ∀ y ∈ Y, IntervalIntegrable (capLoss y) volume (-π) π := fun y hy =>
    intervalIntegrable_of_bdd (measurable_capLoss y) (1 / 6) (fun θ => by
      rw [abs_of_nonneg (capLoss_nonneg y θ (hY1 y hy))]; exact capLoss_le y θ) _ _
  have hAi : ∀ y ∈ Y, IntervalIntegrable (capAct y) volume (-π) π := fun y _ =>
    intervalIntegrable_of_bdd (measurable_capAct y) 1 (fun θ => by
      unfold capAct; split_ifs <;> norm_num) _ _
  have hSi : IntervalIntegrable (fun θ => ∑ y ∈ Y, capLoss y θ) volume (-π) π := by
    have := IntervalIntegrable.sum Y hLi
    rw [Finset.sum_fn] at this; exact this
  have hSA : IntervalIntegrable (fun θ => ∑ y ∈ Y, capAct y θ) volume (-π) π := by
    have := IntervalIntegrable.sum Y hAi
    rw [Finset.sum_fn] at this; exact this
  have hint : IntervalIntegrable h volume (-π) π :=
    IntervalIntegrable.sub intervalIntegrable_const hSi
  have hK : 0 ≤ (2 * π - 3 * √3) / (12 * π) := by
    apply div_nonneg _ (by positivity)
    nlinarith
  have hcalc : √3 / 2 ≤ ∫ θ in (-π)..π, h θ := by
    show √3 / 2 ≤ ∫ θ in (-π)..π, (1 / 6 - ∑ y ∈ Y, capLoss y θ)
    rw [intervalIntegral.integral_sub intervalIntegrable_const hSi,
      intervalIntegral.integral_finsetSum hLi, intervalIntegral.integral_const]
    have h1 : ∑ y ∈ Y, ∫ θ in (-π)..π, capLoss y θ ≤
        (2 * π - 3 * √3) / (12 * π) * ∫ θ in (-π)..π, ∑ y ∈ Y, capAct y θ := by
      rw [intervalIntegral.integral_finsetSum hAi, Finset.mul_sum]
      exact Finset.sum_le_sum fun y hy => capLoss_integral_le (hY1 y hy)
    have h2 : ∫ θ in (-π)..π, ∑ y ∈ Y, capAct y θ ≤ ∫ θ in (-π)..π, (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith) hSA
        intervalIntegrable_const fun θ _ => sum_capAct_le hY1 hY2 θ
    rw [intervalIntegral.integral_const] at h2
    simp only [smul_eq_mul, mul_one, sub_neg_eq_add] at h2 ⊢
    have h3 := mul_le_mul_of_nonneg_left h2 hK
    have e : (2 * π - 3 * √3) / (12 * π) * (π + π) = π / 3 - √3 / 2 := by
      field_simp; ring
    rw [e] at h3
    linarith
  have hIoo : IntegrableOn h (Ioo (-π) π) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).1 hint
  calc ENNReal.ofReal (√3 / 2) ≤ ENNReal.ofReal (∫ θ in Ioo (-π) π, h θ) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
        exact hcalc
    _ = ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (h θ) :=
        ofReal_integral_eq_lintegral_ofReal hIoo (Filter.Eventually.of_forall hh0)
    _ ≤ ∫⁻ θ in Ioo (-π) π, F θ := lintegral_mono hFge
    _ = volume A' := hpolar.symm
lemma measurableSet_cellSet (Y : Finset (ℝ × ℝ)) : MeasurableSet (cellSet Y) := by
  have : cellSet Y = {z | nsq z < 1 / 3} ∩
      ⋂ y ∈ Y, {z : ℝ × ℝ | 2 * (z.1 * y.1 + z.2 * y.2) < nsq y} := by
    ext z; simp [cellSet]
  rw [this]
  exact (measurableSet_lt (by unfold nsq; fun_prop) measurable_const).inter
    (Finset.measurableSet_biInter Y fun y _ => measurableSet_lt (by fun_prop) measurable_const)
def voronoiCell (X : Finset Plane) (p : Plane) : Set Plane :=
  {z | dist z p ^ 2 < 1 / 3 ∧ ∀ q ∈ X, q ≠ p → dist z p < dist z q}
def toR2 (z : Plane) : ℝ × ℝ := (z 0, z 1)
lemma nsq_toR2_sub (z p : Plane) : nsq (toR2 (z - p)) = dist z p ^ 2 := by
  rw [dist_sq_coord]; simp [nsq, toR2]
lemma measurableSet_voronoiCell (X : Finset Plane) (p : Plane) :
    MeasurableSet (voronoiCell X p) := by
  have : voronoiCell X p = {z | dist z p ^ 2 < 1 / 3} ∩
      ⋂ q ∈ X.erase p, {z : Plane | dist z p < dist z q} := by
    ext z; simp only [voronoiCell, mem_setOf_eq, mem_inter_iff, mem_iInter, Finset.mem_erase]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun q ⟨hq, hqX⟩ => h2 q hqX hq⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun q hqX hq => h2 q ⟨hq, hqX⟩⟩
  rw [this]
  exact (measurableSet_lt (by fun_prop) measurable_const).inter
    (Finset.measurableSet_biInter _ fun q _ => measurableSet_lt (by fun_prop) (by fun_prop))
theorem volume_voronoiCell_ge {X : Finset Plane} (hX : IsSeparated X) {p : Plane} (hp : p ∈ X) :
    ENNReal.ofReal (√3 / 2) ≤ volume (voronoiCell X p) := by
  set Y := (X.erase p).image (fun q => toR2 (q - p)) with hYdef
  have hY1 : ∀ y ∈ Y, 1 ≤ nsq y := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hqp, hqX⟩ := Finset.mem_erase.1 hq
    rw [nsq_toR2_sub]
    have := hX q hqX p hp hqp
    nlinarith
  have hY2 : ∀ y1 ∈ Y, ∀ y2 ∈ Y, y1 ≠ y2 → 1 ≤ nsq (y1 - y2) := by
    intro y1 h1 y2 h2 hne
    obtain ⟨q1, hq1, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨q2, hq2, rfl⟩ := Finset.mem_image.1 h2
    have hq : q1 ≠ q2 := by rintro rfl; exact hne rfl
    have e : toR2 (q1 - p) - toR2 (q2 - p) = toR2 (q1 - q2) := by
      simp only [toR2, PiLp.sub_apply, Prod.mk_sub_mk]; congr 1 <;> ring
    rw [e, nsq_toR2_sub]
    have := hX q1 (Finset.mem_erase.1 hq1).2 q2 (Finset.mem_erase.1 hq2).2 hq
    nlinarith
  set g : Plane → ℝ × ℝ := fun z => toR2 (z - p) with hg
  have hgm : MeasurePreserving g volume volume :=
    ((volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (ι := Fin 2))).comp
      (measurePreserving_sub_right volume p)
  have hsub : g ⁻¹' cellSet Y ⊆ voronoiCell X p := by
    intro z hz
    obtain ⟨h1, h2⟩ := hz
    simp only [g] at h1 h2
    rw [nsq_toR2_sub] at h1
    refine ⟨h1, fun q hqX hqp => ?_⟩
    have hy : toR2 (q - p) ∈ Y := Finset.mem_image.2 ⟨q, Finset.mem_erase.2 ⟨hqp, hqX⟩, rfl⟩
    have h3 := h2 _ hy
    rw [nsq_toR2_sub] at h3
    have e1 := dist_sq_coord z p
    have e2 := dist_sq_coord z q
    have e3 := dist_sq_coord q p
    simp only [toR2, PiLp.sub_apply] at h3
    have : dist z p ^ 2 < dist z q ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 dist_nonneg this
  calc ENNReal.ofReal (√3 / 2) ≤ volume (cellSet Y) := volume_cellSet_ge hY1 hY2
    _ = volume (g ⁻¹' cellSet Y) :=
        (hgm.measure_preimage (measurableSet_cellSet Y).nullMeasurableSet).symm
    _ ≤ volume (voronoiCell X p) := measure_mono hsub
theorem card_mul_le_of_separated {X : Finset Plane} (hX : IsSeparated X) (hne : X.Nonempty) :
    (X.card : ℝ) * (√3 / 2) ≤ π * (diam X + 2) ^ 2 / 4 := by
  have hdisj : (X : Set Plane).PairwiseDisjoint (voronoiCell X) := by
    intro p hp q hq hpq
    rw [Function.onFun, Set.disjoint_left]
    intro z hzp hzq
    have a := hzp.2 q hq (Ne.symm hpq)
    have b := hzq.2 p hp hpq
    linarith
  set K := ⋃ p ∈ X, Metric.closedBall p 1 with hK
  have hKc : IsCompact K := X.finite_toSet.isCompact_biUnion fun p _ => isCompact_closedBall p 1
  obtain ⟨p0, hp0⟩ := hne
  have hKne : K.Nonempty := ⟨p0, mem_biUnion hp0 (Metric.mem_closedBall_self zero_le_one)⟩
  have hD : 0 ≤ diam X := Metric.diam_nonneg
  have hKd : ∀ a ∈ K, ∀ b ∈ K, dist a b ≤ diam X + 2 := by
    intro a ha b hb
    obtain ⟨p, hp, hap⟩ := mem_iUnion₂.1 ha
    obtain ⟨q, hq, hbq⟩ := mem_iUnion₂.1 hb
    have h1 := Metric.mem_closedBall.1 hap
    have h2 := Metric.mem_closedBall.1 hbq
    have h3 := dist_le_diam hp hq
    have := dist_triangle4 a p q b
    rw [dist_comm q b] at this
    linarith
  have hsub : (⋃ p ∈ X, voronoiCell X p) ⊆ K := by
    refine iUnion₂_mono fun p _ z hz => Metric.mem_closedBall.2 ?_
    have h := hz.1
    have : dist z p < 1 := by nlinarith [dist_nonneg (x := z) (y := p)]
    exact this.le
  have hvol := (measure_mono (μ := volume) hsub).trans (volume_le_of_isCompact hKc hKne
    (by linarith) hKd)
  rw [measure_biUnion_finset hdisj fun p _ => measurableSet_voronoiCell X p] at hvol
  have hcard : X.card • ENNReal.ofReal (√3 / 2) ≤ ∑ p ∈ X, volume (voronoiCell X p) :=
    Finset.card_nsmul_le_sum _ _ _ fun p hp => volume_voronoiCell_ge hX hp
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hcard
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hcard.trans hvol)
theorem card_le_density_of_separated {X : Finset Plane} (hX : IsSeparated X)
    (hcard : 2 ≤ X.card) :
    (X.card : ℝ) ≤ cDensity * diam X ^ 2 + 8 * cDensity * diam X := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (by omega : 1 < X.card)
  have hD : 1 ≤ diam X := (hX x hx y hy hxy).trans (dist_le_diam hx hy)
  have h := card_mul_le_of_separated hX ⟨x, hx⟩
  have hs : (0 : ℝ) < √3 := by positivity
  have hc : 0 < cDensity := by unfold cDensity; positivity
  have e : π * (diam X + 2) ^ 2 / 4 = cDensity * (diam X + 2) ^ 2 * (√3 / 2) := by
    unfold cDensity; field_simp; norm_num
  rw [e] at h
  have h2 : (X.card : ℝ) ≤ cDensity * (diam X + 2) ^ 2 :=
    le_of_mul_le_mul_right h (by positivity)
  nlinarith
end
end Density
section Target
open scoped Real
open EuclideanGeometry
theorem card_le_density_mul_sq (A : Finset R2d)
    (hA : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) :
    (A.card : ℝ) ≤ π / (2 * √3) * (Metric.diam (A : Set R2d) + 2) ^ 2 := by
  have hs : (0 : ℝ) < √3 := by positivity
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  · have h : (A.card : ℝ) * (√3 / 2) ≤ π * (Metric.diam (A : Set R2d) + 2) ^ 2 / 4 :=
      card_mul_le_of_separated (X := A) hA hne
    have e : π * (Metric.diam (A : Set R2d) + 2) ^ 2 / 4
        = π / (2 * √3) * (Metric.diam (A : Set R2d) + 2) ^ 2 * (√3 / 2) := by
      field_simp; norm_num
    rw [e] at h
    exact le_of_mul_le_mul_right h (by positivity)
theorem card_le_density (A : Finset R2d)
    (hA : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) :
    (A.card : ℝ) ≤ π / (2 * √3) * Metric.diam (A : Set R2d) ^ 2
      + 2 * π / √3 * Metric.diam (A : Set R2d) + 2 * π / √3 := by
  have h := card_le_density_mul_sq A hA
  have e : π / (2 * √3) * (Metric.diam (A : Set R2d) + 2) ^ 2
      = π / (2 * √3) * Metric.diam (A : Set R2d) ^ 2
        + 2 * π / √3 * Metric.diam (A : Set R2d) + 2 * π / √3 := by ring
  exact h.trans_eq e
theorem card_le_density_of_hasMinDist1 (A : Finset R2d) (hA : Erdos99.HasMinDist1 A) :
    (A.card : ℝ) ≤ π / (2 * √3) * Metric.diam (A : Set R2d) ^ 2
      + 2 * π / √3 * Metric.diam (A : Set R2d) + 2 * π / √3 :=
  card_le_density A fun p hp q hq hpq => hA.1 p hp q hq hpq
theorem card_le_density_of_two_le (A : Finset R2d)
    (hA : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (h2 : 2 ≤ A.card) :
    (A.card : ℝ) ≤ π / (2 * √3) * Metric.diam (A : Set R2d) ^ 2
      + 4 * π / √3 * Metric.diam (A : Set R2d) := by
  have h : (A.card : ℝ) ≤ cDensity * diam A ^ 2 + 8 * cDensity * diam A :=
    card_le_density_of_separated (X := A) hA h2
  have e : cDensity * diam A ^ 2 + 8 * cDensity * diam A
      = π / (2 * √3) * Metric.diam (A : Set R2d) ^ 2
        + 4 * π / √3 * Metric.diam (A : Set R2d) := by
    unfold cDensity diam; ring
  exact h.trans_eq e
theorem sqrt_card_le_diam_add_two (A : Finset R2d)
    (hA : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) :
    √(2 * √3 / π * (A.card : ℝ)) ≤ Metric.diam (A : Set R2d) + 2 := by
  have h := card_le_density_mul_sq A hA
  have hD : 0 ≤ Metric.diam (A : Set R2d) := Metric.diam_nonneg
  have hs : (0 : ℝ) < √3 := by positivity
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hk : (0 : ℝ) ≤ 2 * √3 / π := by positivity
  have h2 := mul_le_mul_of_nonneg_left h hk
  have e : 2 * √3 / π * (π / (2 * √3) * (Metric.diam (A : Set R2d) + 2) ^ 2)
      = (Metric.diam (A : Set R2d) + 2) ^ 2 := by
    field_simp
  rw [e] at h2
  exact Real.sqrt_le_iff.2 ⟨by positivity, h2⟩
theorem sqrt_sub_two_le_diam_of_hasMinDist1 {n : ℕ} {A : Finset R2d} (hn : A.card = n)
    (hA : Erdos99.HasMinDist1 A) :
    √(2 * √3 / π * (n : ℝ)) - 2 ≤ Metric.diam (A : Set R2d) := by
  have h := sqrt_card_le_diam_add_two A fun p hp q hq hpq => hA.1 p hp q hq hpq
  rw [hn] at h
  linarith
end Target
end E99.DensityBound
end

section -- SkeletonChain.Interface
section Interface
open scoped BigOperators Real
open Filter
noncomputable section
open Classical
namespace Erdos99
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def IsSeparated (X : Finset Plane) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y
def diam (X : Finset Plane) : ℝ := Metric.diam (X : Set Plane)
def HasUnitTriangle (X : Finset Plane) : Prop :=
  ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, dist a b = 1 ∧ dist b c = 1 ∧ dist a c = 1
def unitEdges (X : Finset Plane) : Finset (Sym2 Plane) :=
  ((X ×ˢ X).filter (fun p => dist p.1 p.2 = 1)).image (fun p => s(p.1, p.2))
def diamPairs (X : Finset Plane) : Finset (Sym2 Plane) :=
  ((X ×ˢ X).filter (fun p => p.1 ≠ p.2 ∧ dist p.1 p.2 = diam X)).image (fun p => s(p.1, p.2))
def hullVertices (X : Finset Plane) : Finset Plane :=
  X.filter (fun x => x ∈ Set.extremePoints ℝ (convexHull ℝ (X : Set Plane)))
def contactGraph (X : Finset Plane) : SimpleGraph X where
  Adj x y := dist (x : Plane) y = 1
  symm := ⟨fun x y h => by simpa [dist_comm] using h⟩
  loopless := ⟨fun x h => by simp at h⟩
structure EHyp (X : Finset Plane) : Prop where
  separated : IsSeparated X
  noUnitTriangle : ¬ HasUnitTriangle X
  density : π / (2 * Real.sqrt 3) * diam X ^ 2 ≤ (X.card : ℝ)
  notCollinear : ¬ Collinear ℝ (X : Set Plane)
  boundary : ∀ x ∈ X, x ∈ frontier (convexHull ℝ (X : Set Plane)) → ∃ y ∈ X, dist x y = diam X
  fan : ∀ x ∈ X, x ∉ hullVertices X → ∀ ν : Plane, ν ≠ 0 →
    ∃ y ∈ X, dist x y = 1 ∧ 0 < inner ℝ (y - x) ν
  connected : (contactGraph X).Connected
  pinnedCount : (hullVertices X).card < X.card →
    2 * (X.card - (hullVertices X).card) + 1 +
      ((unitEdges X).filter (fun e => ∀ x ∈ e, x ∈ hullVertices X)).card ≤ (unitEdges X).card
  rowCount : 2 * X.card ≤ (unitEdges X).card + (diamPairs X).card + 2
def TheoremE : Prop :=
  ∃ N : ℕ, ∀ X : Finset Plane, N ≤ X.card → ¬ EHyp X
end Erdos99
end
end Interface
end
