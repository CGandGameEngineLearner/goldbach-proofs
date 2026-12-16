module

public import EHP.AngularRootEnergy
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section

noncomputable section

open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace EHP

def realQuadraticZeroCount (a b c : ℝ) : ℝ≥0∞ :=
  ({x : ℝ | a * (x * x) + b * x + c = 0}.encard : ℝ≥0∞)

theorem realQuadraticZeroCount_discrim_neg (a b c : ℝ)
    (hd : discrim a b c < 0) : realQuadraticZeroCount a b c = 0 := by
  have he : {x : ℝ | a * (x * x) + b * x + c = 0} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hh := discrim_eq_sq_of_quadratic_eq_zero hx
    exact (not_le_of_gt hd) (hh ▸ sq_nonneg _)
  simp [realQuadraticZeroCount, he]

theorem realQuadraticZeroCount_discrim_pos (a b c : ℝ)
    (ha : a ≠ 0) (hd : 0 < discrim a b c) :
    realQuadraticZeroCount a b c = 2 := by
  let d := Real.sqrt (discrim a b c)
  have hdp : 0 < d := Real.sqrt_pos.mpr hd
  have hsq : discrim a b c = d * d := by
    simpa only [sq] using (Real.sq_sqrt hd.le).symm
  have he : {x : ℝ | a * (x * x) + b * x + c = 0} =
      {(-b + d) / (2 * a), (-b - d) / (2 * a)} := by
    ext x
    simp only [Set.mem_ofPred_eq, quadratic_eq_zero_iff ha hsq,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  have hne : (-b + d) / (2 * a) ≠ (-b - d) / (2 * a) := by
    intro hh
    have heq := (div_left_inj₀ (mul_ne_zero (by norm_num) ha)).mp hh
    linarith
  simp only [realQuadraticZeroCount, he, Set.encard_pair hne]
  norm_num

theorem realQuadraticZeroCount_ae_parameter (a b c : ℝ) (ha : a ≠ 0)
    (hab : a ^ 2 + b ^ 2 = 1) :
    ∀ᵐ h : ℝ,
      (2 : ℝ≥0∞) - realQuadraticZeroCount a (2 * b * h) (c - a * h ^ 2) =
        (Ioo (-Real.sqrt (a * c)) (Real.sqrt (a * c))).indicator
          (fun _ => (2 : ℝ≥0∞)) h := by
  have hex : ({h : ℝ | h ^ 2 = a * c} : Set ℝ).Finite := by
    apply (show ({h : ℝ | (Polynomial.X ^ 2 - Polynomial.C (a*c) : ℝ[X]).IsRoot h} :
      Set ℝ).Finite from Polynomial.finite_setOfPred_isRoot (by
        intro he
        have hh := congrArg (fun Q : ℝ[X] => Q.coeff 2) he
        norm_num at hh)).subset
    intro h hh
    simpa using sub_eq_zero.mpr hh
  have hae : ∀ᵐ h : ℝ, h ^ 2 ≠ a * c := by
    rw [ae_iff]
    simpa using hex.measure_zero volume
  filter_upwards [hae] with h hh
  have he : discrim a (2*b*h) (c-a*h^2) = 4 * (h^2-a*c) := by
    unfold discrim
    nlinarith [hab]
  by_cases hk : 0 < a*c
  · have hs : (Real.sqrt (a*c))^2 = a*c := Real.sq_sqrt hk.le
    have hsp : 0 < Real.sqrt (a*c) := Real.sqrt_pos.mpr hk
    by_cases hl : h^2 < a*c
    · have hi : h ∈ Ioo (-Real.sqrt (a*c)) (Real.sqrt (a*c)) := by
        constructor <;> nlinarith [sq_nonneg (h + Real.sqrt (a*c)),
          sq_nonneg (h - Real.sqrt (a*c))]
      rw [realQuadraticZeroCount_discrim_neg a _ _ (by rw [he]; linarith),
        Set.indicator_of_mem hi]
      simp
    · have hi : h ∉ Ioo (-Real.sqrt (a*c)) (Real.sqrt (a*c)) := by
        intro hi
        nlinarith [hi.1, hi.2, mul_pos (sub_pos.mpr hi.2) (sub_pos.mpr hi.1)]
      rw [realQuadraticZeroCount_discrim_pos a _ _ ha (by rw [he]; rcases lt_or_gt_of_ne hh with hlt | hgt <;> linarith),
        Set.indicator_of_notMem hi]
      simp
  · have hs : Real.sqrt (a*c) = 0 := Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hk)
    rw [hs, neg_zero, Set.Ioo_self, Set.indicator_empty]
    rw [realQuadraticZeroCount_discrim_pos a _ _ ha (by
      rw [he]
      rcases lt_or_gt_of_ne hh with hl | hg <;> linarith [sq_nonneg h])]
    simp

end EHP

