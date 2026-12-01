import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.Tactic

/-!
# Multiplicative sector separation of multivariate formal power series

Over any commutative ring `R`, any partition of the nonzero multidegrees `σ →₀ ℕ` into a predicate
`S` and its complement uniquely factors every normalized multivariate formal power series
`F : MvPowerSeries σ R` (`constantCoeff F = 1`) as `factor S F * factor (fun d ↦ ¬ S d) F`,
with no coefficient division.

When both `S` and its complement are closed under addition, `factor S` commutes with
multiplication (`factor_mul`). It always commutes with diagonal dilations (`factor_rescale`),
preserves any coefficient subring (`coeff_factor_mem`), and preserves any additive support
restriction (`Supported.factor`).

## Main definitions and results

* `New.PowerSeriesSector.Supported`: nonconstant coefficients outside `S` vanish.
* `New.PowerSeriesSector.factor`, `factor_spec`, `mul_complement`: canonical normalized factor
  supported on `S`, satisfying `factor S F * factor (¬ S ·) F = F`.
* `New.PowerSeriesSector.factor_mul`, `factor_rescale`, `coeff_factor_mem`, `Supported.factor`:
  multiplicativity on complementary additive cones, equivariance under rescaling, coefficient-ring
  preservation, and iterated face isolation.
-/

namespace New.PowerSeriesSector

open MvPowerSeries Finset
open scoped Classical

variable {σ R : Type*} [CommRing R]

/-- The coefficient of the factor to which a nonzero multidegree belongs. -/
private noncomputable def entry (S : (σ →₀ ℕ) → Prop) (F : MvPowerSeries σ R) :
    (σ →₀ ℕ) → R
  | d => by
    classical
    exact if d = 0 then 0 else coeff d F - ∑ x ∈ antidiagonal d,
      if h : x.1 < d ∧ x.2 < d ∧ S x.1 ∧ ¬ S x.2 then
        entry S F x.1 * entry S F x.2 else 0
termination_by d => d
decreasing_by all_goals first | exact h.1 | exact h.2.1

private noncomputable def part (S : (σ →₀ ℕ) → Prop) (f : (σ →₀ ℕ) → R) :
    MvPowerSeries σ R := by
  classical
  exact fun d ↦ if S d then f d else 0

private theorem coeff_parts_mul (S : (σ →₀ ℕ) → Prop) (f : (σ →₀ ℕ) → R) (hf : f 0 = 0)
    (d : σ →₀ ℕ) :
    coeff d (part S f * part (fun i ↦ ¬ S i) f) =
      ∑ x ∈ antidiagonal d, if x.1 < d ∧ x.2 < d ∧ S x.1 ∧ ¬ S x.2 then
        f x.1 * f x.2 else 0 := by
  classical
  rw [coeff_mul]
  apply sum_congr rfl
  rintro ⟨a, b⟩ hab
  obtain rfl := mem_antidiagonal.mp hab
  simp only [coeff_apply, part]
  by_cases ha : a = 0
  · subst a
    simp [hf]
  by_cases hb : b = 0
  · subst b
    simp [hf]
  have h₁ : a < a + b := lt_add_of_pos_right _ (pos_iff_ne_zero.mpr hb)
  have h₂ : b < a + b := lt_add_of_pos_left _ (pos_iff_ne_zero.mpr ha)
  by_cases hsa : S a <;> by_cases hsb : S b <;> simp [h₁, h₂, hsa, hsb]

private theorem coeff_part (S : (σ →₀ ℕ) → Prop) (f : (σ →₀ ℕ) → R) (d : σ →₀ ℕ) :
    coeff d (part S f) = if S d then f d else 0 := rfl

private theorem entry_zero (S : (σ →₀ ℕ) → Prop) (F : MvPowerSeries σ R) :
    entry S F 0 = 0 := by
  rw [entry]
  simp

/-- Nonconstant coefficients outside the sector `S` vanish. -/
def Supported (S : (σ →₀ ℕ) → Prop) (F : MvPowerSeries σ R) : Prop :=
  ∀ d, d ≠ 0 → ¬ S d → coeff d F = 0

/-- The normalized factor supported on a prescribed sector `S`. -/
noncomputable def factor (S : (σ →₀ ℕ) → Prop) (F : MvPowerSeries σ R) :
    MvPowerSeries σ R := 1 + part S (entry S F)

private noncomputable def other (S : (σ →₀ ℕ) → Prop) (F : MvPowerSeries σ R) :
    MvPowerSeries σ R := 1 + part (fun d ↦ ¬ S d) (entry S F)

private theorem part_spec (S T : (σ →₀ ℕ) → Prop) (F : MvPowerSeries σ R) :
    constantCoeff (1 + part T (entry S F)) = 1 ∧ Supported T (1 + part T (entry S F)) := by
  classical
  constructor
  · rw [← coeff_zero_eq_constantCoeff_apply, map_add, coeff_one, coeff_part, entry_zero]
    simp
  · intro d hd h
    simp [map_add, coeff_one, hd, coeff_part, h]

/-- `factor S F` has constant term `1` and is supported on `S`. -/
theorem factor_spec (S : (σ →₀ ℕ) → Prop) (F : MvPowerSeries σ R) :
    constantCoeff (factor S F) = 1 ∧ Supported S (factor S F) := part_spec S S F

private theorem factor_mul_other (S : (σ →₀ ℕ) → Prop) {F : MvPowerSeries σ R}
    (hF : constantCoeff F = 1) : factor S F * other S F = F := by
  classical
  ext d
  by_cases hd : d = 0
  · subst d
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_mul,
      (factor_spec S F).1, show constantCoeff (other S F) = 1 from (part_spec S _ F).1, one_mul, hF]
  rw [factor, other, add_mul, one_mul, mul_add, mul_one]
  simp only [map_add, coeff_one, ite_eq_right hd, zero_add]
  rw [coeff_parts_mul S _ (by rw [entry]; simp)]
  rw [coeff_part, coeff_part]
  by_cases h : S d <;> simp only [h, not_true_eq_false, not_false_eq_true, ite_true, ite_false,
    zero_add] <;> rw [entry] <;> simp [hd, dite_eq_ite]

private theorem factor_of_mul (S : (σ →₀ ℕ) → Prop) {A B : MvPowerSeries σ R}
    (ha : constantCoeff A = 1) (hb : constantCoeff B = 1)
    (hA : Supported S A) (hB : Supported (fun d ↦ ¬ S d) B) :
    factor S (A * B) = A := by
  classical
  let f (d : σ →₀ ℕ) := if d = 0 then 0 else if S d then coeff d A else coeff d B
  have hf : f 0 = 0 := by simp [f]
  have eA : A = 1 + part S f := by
    ext d
    by_cases hd : d = 0
    · subst d
      simp [map_add, coeff_one, coeff_part, hf, coeff_zero_eq_constantCoeff_apply A, ha]
    · by_cases h : S d <;> simp [map_add, coeff_one, coeff_part, f, hd, h, hA d hd]
  have eB : B = 1 + part (fun i ↦ ¬ S i) f := by
    ext d
    by_cases hd : d = 0
    · subst d
      simp [map_add, coeff_one, coeff_part, hf, coeff_zero_eq_constantCoeff_apply B, hb]
    · by_cases h : S d <;> simp [map_add, coeff_one, coeff_part, f, hd, h, hB d hd]
  have he (d) : entry S (A * B) d = f d := by
    induction d using WellFoundedLT.induction with
    | ind d ih =>
      rw [entry]
      by_cases hd : d = 0
      · simp [hd, hf]
      rw [ite_eq_right hd]
      have heq := congrArg (coeff d) (congrArg₂ (· * ·) eA eB)
      rw [add_mul, one_mul, mul_add, mul_one] at heq
      simp only [map_add, coeff_one, ite_eq_right hd, zero_add] at heq
      rw [coeff_parts_mul S _ hf] at heq
      rw [heq]
      have hs : (∑ x ∈ antidiagonal d, if h : x.1 < d ∧ x.2 < d ∧ S x.1 ∧ ¬ S x.2
           then entry S (A * B) x.1 * entry S (A * B) x.2 else 0) =
          ∑ x ∈ antidiagonal d, if x.1 < d ∧ x.2 < d ∧ S x.1 ∧ ¬ S x.2 then
           f x.1 * f x.2 else 0 := by
        apply sum_congr rfl
        intro x _
        split_ifs with h
        · rw [ih _ h.1, ih _ h.2.1]
        · rfl
      rw [hs]
      by_cases h : S d <;> simp [coeff_apply, part, h]
  rw [factor, funext he]
  exact eA.symm

/-- Every normalized series factors as the product of its `S`-factor and its `(¬ S)`-factor. -/
theorem mul_complement (S : (σ →₀ ℕ) → Prop) {F : MvPowerSeries σ R}
    (hF : constantCoeff F = 1) : factor S F * factor (fun i ↦ ¬ S i) F = F := by
  have hs := factor_spec S F
  have ht : constantCoeff (other S F) = 1 ∧ Supported (fun i ↦ ¬ S i) (other S F) :=
    part_spec S _ F
  have h := factor_of_mul (fun i ↦ ¬ S i) ht.1 hs.1 ht.2
    (show Supported (fun i ↦ ¬¬ S i) (factor S F) by simpa only [not_not] using hs.2)
  rw [mul_comm, factor_mul_other S hF] at h
  rw [h, factor_mul_other S hF]

private theorem supported_mul {S : (σ →₀ ℕ) → Prop}
    (add : ∀ a b, S a → S b → S (a + b)) {F G : MvPowerSeries σ R}
    (hF : Supported S F) (hG : Supported S G) : Supported S (F * G) := by
  classical
  intro d hd hS
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨a, b⟩ hab
  obtain rfl := mem_antidiagonal.mp hab
  by_cases ha : a = 0
  · subst a
    simp only [zero_add] at hd hS
    simp [hG b hd hS]
  by_cases hb : b = 0
  · subst b
    simp only [add_zero] at hd hS
    simp [hF a hd hS]
  by_cases h : S a
  · rw [hG b hb (fun k ↦ hS (add a b h k)), mul_zero]
  · rw [hF a ha h, zero_mul]

/-- The factor projection is multiplicative when both sectors are closed under addition. -/
theorem factor_mul (S : (σ →₀ ℕ) → Prop)
    (addS : ∀ a b, S a → S b → S (a + b)) (addT : ∀ a b, ¬ S a → ¬ S b → ¬ S (a + b))
    {F G : MvPowerSeries σ R} (hF : constantCoeff F = 1) (hG : constantCoeff G = 1) :
    factor S (F * G) = factor S F * factor S G := by
  let T := fun i ↦ ¬ S i
  have h : F * G = (factor S F * factor S G) * (factor T F * factor T G) := by
    rw [mul_mul_mul_comm, mul_complement S hF, mul_complement S hG]
  rw [h]
  apply factor_of_mul
  · simp [(factor_spec S F).1, (factor_spec S G).1]
  · simp [(factor_spec T F).1, (factor_spec T G).1]
  · exact supported_mul addS (factor_spec S F).2 (factor_spec S G).2
  · exact supported_mul addT (factor_spec T F).2 (factor_spec T G).2

private theorem supported_rescale {S : (σ →₀ ℕ) → Prop} {F : MvPowerSeries σ R}
    (hF : Supported S F) (c : σ → R) : Supported S (rescale c F) := by
  intro d hd h
  simp [coeff_rescale, hF d hd h]

/-- Diagonal dilations commute with sector factorization, including nonunit dilations. -/
theorem factor_rescale (S : (σ →₀ ℕ) → Prop) (c : σ → R) {F : MvPowerSeries σ R}
    (hF : constantCoeff F = 1) : factor S (rescale c F) = rescale c (factor S F) := by
  have h := congrArg (rescale c) (mul_complement S hF)
  rw [map_mul] at h
  rw [← h]
  apply factor_of_mul
  · change coeff 0 (rescale c (factor S F)) = 1
    rw [coeff_rescale, Finsupp.prod_zero_index, one_mul, coeff_zero_eq_constantCoeff_apply,
      (factor_spec S F).1]
  · change coeff 0 (rescale c (factor (fun i ↦ ¬ S i) F)) = 1
    rw [coeff_rescale, Finsupp.prod_zero_index, one_mul, coeff_zero_eq_constantCoeff_apply,
      (factor_spec _ F).1]
  · exact supported_rescale (factor_spec S F).2 c
  · exact supported_rescale (factor_spec _ F).2 c

/-- Each projected coefficient belongs to the original coefficient subring. -/
theorem coeff_factor_mem (A : Subring R) (S : (σ →₀ ℕ) → Prop) {F : MvPowerSeries σ R}
    (hF : ∀ d, coeff d F ∈ A) (d : σ →₀ ℕ) : coeff d (factor S F) ∈ A := by
  classical
  have he (n) : entry S F n ∈ A := by
    induction n using WellFoundedLT.induction with
    | ind n ih =>
      rw [entry]
      split_ifs
      · exact A.zero_mem
      apply A.sub_mem (hF n)
      apply A.sum_mem
      intro x _
      split_ifs with h
      · exact A.mul_mem (ih _ h.1) (ih _ h.2.1)
      · exact A.zero_mem
  rw [factor, map_add, coeff_one]
  apply A.add_mem
  · split_ifs <;> simp
  · change (if S d then entry S F d else 0) ∈ A
    split_ifs <;> simp [he]

/-- Sector projection preserves every additive support restriction already satisfied by the input. -/
theorem Supported.factor {T : (σ →₀ ℕ) → Prop} {F : MvPowerSeries σ R}
    (hF : Supported T F) (add : ∀ a b, T a → T b → T (a + b))
    (S : (σ →₀ ℕ) → Prop) : Supported T (factor S F) := by
  classical
  have he (d) (ht : ¬ T d) : entry S F d = 0 := by
    induction d using WellFoundedLT.induction with
    | ind d ih =>
      rw [entry]
      split_ifs with hd
      · rfl
      rw [hF d hd ht]
      suffices h : (∑ x ∈ antidiagonal d,
          if x.1 < d ∧ x.2 < d ∧ S x.1 ∧ ¬ S x.2 then entry S F x.1 * entry S F x.2
          else 0) = 0 by simp only [dite_eq_ite, h, sub_zero]
      apply sum_eq_zero
      intro x hx
      split_ifs with h
      · by_cases ha : T x.1
        · rw [ih x.2 h.2.1 (fun hb ↦ ht (mem_antidiagonal.mp hx ▸ add _ _ ha hb)), mul_zero]
        · rw [ih x.1 h.1 ha, zero_mul]
      · rfl
  intro d hd ht
  rw [New.PowerSeriesSector.factor, map_add, coeff_one, ite_eq_right hd, zero_add, coeff_part,
    he d ht]
  simp

end New.PowerSeriesSector
