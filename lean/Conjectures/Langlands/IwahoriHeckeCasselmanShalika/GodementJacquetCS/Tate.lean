
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.Restriction


/-! # Explicit Tate factors of translated balls -/
noncomputable section
open Finset Filter MeasureTheory
open LanglandsAutomorphic.GodementJacquetCS.MatrixFourier
namespace LanglandsAutomorphic.GodementJacquetCS.GJ
open scoped MatrixFourier MatrixFourier.Data

variable {n : ℕ} {F : Type*} [NontriviallyNormedField F] [MeasurableSpace F]
  (D : Data F n)

def shell1 (k : ℤ) (a : F) (j : ℤ) : ℂ :=
  (diagonalBall D k a j - (D.q : ℂ)⁻¹ * diagonalBall D k a (j + 1)) / (1 - (D.q : ℂ)⁻¹)

theorem residue_ne : 1 - (D.q : ℂ)⁻¹ ≠ 0 := by
  have h : (D.q : ℂ) ≠ 1 := by exact_mod_cast D.q_gt.ne'
  rw [sub_ne_zero, ne_comm, Ne, inv_eq_one]
  exact h

theorem inside (k : ℤ) (a : F) (ha : ‖a‖ ≤ ‖D.π‖ ^ k) (j : ℤ) :
    shell1 D k a j = if k ≤ j then 1 else 0 := by
  have hh (l : ℤ) : ‖a‖ ≤ ‖D.π‖ ^ min k l := ha.trans (shrink D (min_le_left _ _))
  simp only [shell1, diagonalBall, ite_eq_left (hh _)]
  by_cases h : k ≤ j
  · simp only [ite_eq_left h, max_eq_right h, max_eq_right (show k ≤ j + 1 by omega),
      sub_self, zpow_zero, mul_one, div_self (residue_ne D)]
  · rw [ite_eq_right h, max_eq_left (by omega), max_eq_left (by omega),
      show j + 1 - k = (j - k) + 1 by omega, zpow_add₀ D.q_ne, zpow_one,
      mul_left_comm, inv_mul_cancel₀ D.q_ne, mul_one, sub_self, zero_div]

theorem level {a : F} {k : ℤ} (ha : ¬ ‖a‖ ≤ ‖D.π‖ ^ k) :
    ∃ d : ℤ, d < k ∧ ∀ j : ℤ, ‖a‖ ≤ ‖D.π‖ ^ j ↔ j ≤ d := by
  have hp := (D.radius_pos k).trans (lt_of_not_ge ha)
  have hq : (1 : ℝ) < D.q := by exact_mod_cast D.q_gt
  obtain ⟨j, hj⟩ := exists_mem_Ioc_zpow hp hq
  have he (l : ℤ) : ‖a‖ ≤ ‖D.π‖ ^ l ↔ l ≤ -(j + 1) := by
    rw [D.norm_π, inv_zpow, ← zpow_neg]
    constructor
    · intro h
      have := (zpow_right_strictMono₀ hq).lt_iff_lt.mp (hj.1.trans_le h)
      omega
    · intro h
      exact hj.2.trans (zpow_right_mono₀ hq.le (by omega))
  exact ⟨_, lt_of_not_ge (mt (he k).mpr ha), he⟩

theorem outside {a : F} {k d : ℤ} (hd : d < k)
    (ha : ∀ j : ℤ, ‖a‖ ≤ ‖D.π‖ ^ j ↔ j ≤ d) (j : ℤ) :
    shell1 D k a j = if j = d then (D.q : ℂ) ^ (d - k) / (1 - (D.q : ℂ)⁻¹) else 0 := by
  simp only [shell1, diagonalBall, ha]
  rcases lt_trichotomy j d with h|h|h
  · rw [ite_eq_right h.ne, ite_eq_left (by omega), ite_eq_left (by omega),
      max_eq_left (by omega), max_eq_left (by omega),
      show j + 1 - k = (j - k) + 1 by omega, zpow_add₀ D.q_ne, zpow_one,
      mul_left_comm, inv_mul_cancel₀ D.q_ne, mul_one, sub_self, zero_div]
  · subst j
    simp [max_eq_left hd.le, show ¬ min k (d + 1) ≤ d by omega]
  · simp only [ite_eq_right h.ne', ite_eq_right (show ¬min k j ≤ d by omega),
      ite_eq_right (show ¬min k (j + 1) ≤ d by omega), mul_zero, sub_zero, zero_div]

def jump (a : ℤ → ℂ) (j : ℤ) := a j - a (j - 1)

def tate (t : ℂ) (k : ℤ) (a : F) : ℂ := ∑' j, t ^ j * jump (shell1 D k a) j

theorem finite_jump (k : ℤ) (a : F) :
    (Function.support (jump (shell1 D k a))).Finite := by
  by_cases h : ‖a‖ ≤ ‖D.π‖ ^ k
  · refine (Set.finite_singleton k).subset fun j hj => ?_
    by_contra e
    change j ≠ k at e
    apply hj
    simp only [jump, inside D k a h, show k ≤ j - 1 ↔ k ≤ j by omega, sub_self]
  · obtain ⟨d, hd, he⟩ := level D h
    refine (Set.finite_Icc d (d + 1)).subset fun j hj => ?_
    by_contra e
    change ¬(d ≤ j ∧ j ≤ d + 1) at e
    apply hj
    simp [jump, outside D hd he, show j ≠ d by omega, show j - 1 ≠ d by omega]

theorem jump_series (t : ℂ) (k : ℤ) (a : F) :
    HasSum (fun j => t ^ j * jump (shell1 D k a) j) (tate D t k a) :=
  (summable_of_hasFiniteSupport ((finite_jump D k a).subset
    (Function.support_mul_subset_right (fun j => t ^ j) _))).hasSum

theorem tate_inside (t : ℂ) (k : ℤ) (a : F) (ha : ‖a‖ ≤ ‖D.π‖ ^ k) :
    tate D t k a = t ^ k := by
  refine (jump_series D t k a).unique ((hasSum_ite_eq k (t ^ k)).congr_fun ?_)
  intro j
  by_cases h : j = k
  · subst j
    simp [jump, inside D k a ha]
  · simp only [jump, inside D k a ha, show k ≤ j - 1 ↔ k ≤ j by omega, sub_self,
      ite_eq_right h, mul_zero]

theorem tate_outside {t : ℂ} (ht : t ≠ 0) {a : F} {k d : ℤ} (hd : d < k)
    (ha : ∀ j : ℤ, ‖a‖ ≤ ‖D.π‖ ^ j ↔ j ≤ d) :
    tate D t k a = (1 - t) * (t ^ d * ((D.q : ℂ) ^ (d - k) / (1 - (D.q : ℂ)⁻¹))) := by
  let v := (D.q : ℂ) ^ (d - k) / (1 - (D.q : ℂ)⁻¹)
  rw [sub_mul, one_mul]
  refine (jump_series D t k a).unique
    (((hasSum_ite_eq d (t ^ d * v)).sub (hasSum_ite_eq (d+1) (t * (t ^ d * v)))).congr_fun ?_)
  intro j
  simp only [jump, outside D hd ha, mul_sub, mul_ite, mul_zero, v]
  by_cases h : j = d
  · subst j; simp
  by_cases h' : j = d + 1
  · subst j; simp [zpow_add₀ ht]; ring
  simp [h, h', show j - 1 ≠ d by omega]

theorem tate_series {t : ℂ} (ht : t ≠ 0) (hu : ‖t‖ < 1) (k : ℤ) (a : F) :
    HasSum (fun j => t ^ j * shell1 D k a j) (tate D t k a * (1 - t)⁻¹) := by
  by_cases ha : ‖a‖ ≤ ‖D.π‖ ^ k
  · rw [tate_inside D t k a ha]
    have hi : Function.Injective (fun i : ℕ => k + (i : ℤ)) := by
      intro x y h; dsimp at h; omega
    apply (hi.hasSum_iff ?_).mp
    · refine ((hasSum_geometric_of_norm_lt_one hu).mul_left (t ^ k)).congr_fun fun i => ?_
      simp [inside D k a ha, zpow_add₀ ht]
    · intro j hj
      have h : ¬k ≤ j := fun h => hj ⟨(j - k).toNat, by dsimp; omega⟩
      simp [inside D k a ha, h]
  · obtain ⟨d, hd, he⟩ := level D ha
    have hn : 1 - t ≠ 0 := sub_ne_zero.mpr (fun h => by rw [← h, norm_one] at hu; exact lt_irrefl _ hu)
    rw [tate_outside D ht hd he, mul_comm (1 - t), mul_assoc, mul_inv_cancel₀ hn, mul_one]
    refine (hasSum_ite_eq d _).congr_fun fun j => ?_
    by_cases h : j = d <;> simp [outside D hd he, h]

end LanglandsAutomorphic.GodementJacquetCS.GJ
