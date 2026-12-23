import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Normed.Unbundled.SeminormFromConst
import Mathlib.Analysis.Normed.Unbundled.SmoothingSeminorm
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Order.Filter.CountableInter
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Quotient
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book001
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book002
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book003

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math (https://github.com/openai/math).
-- Modules combined and updated for version 4.36.0 and Mathlib.

private abbrev _OaiProj {T : Sort _} (_ : T) := T



-- >>> OAI.Analysis.Nonarchimedean.Ultrametric.Basic
section
/-!
# Ultrametric norm estimates

* `Ultrametric`: concise lemmas for proving norm inequalities.
* `RelativelyClose u x y r`: two elements of norm at most `r` agree up to error
  `u * r`. When `‖1‖ ≤ 1` and `u ≥ 0`, such comparisons pass to products and
  finite sums at natural bounds.
-/

section

namespace OAI.Analysis.Nonarchimedean.Ultrametric

variable {A E ι : Type*} {u v r s : ℝ}

section

variable [SeminormedAddCommGroup E] [IsUltrametricDist E] {x y z : E}

theorem add (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem add_lt (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x + y‖ < r :=
  (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)

theorem sub (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact add hx ((norm_neg y).le.trans hy)

theorem sub_lt (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x - y‖ < r := by
  rw [sub_eq_add_neg]
  exact add_lt hx ((norm_neg y).trans_lt hy)

theorem trans (hxy : ‖x - y‖ ≤ r) (hyz : ‖y - z‖ ≤ r) : ‖x - z‖ ≤ r :=
  sub_add_sub_cancel x y z ▸ add hxy hyz

theorem trans_lt (hxy : ‖x - y‖ < r) (hyz : ‖y - z‖ < r) : ‖x - z‖ < r :=
  sub_add_sub_cancel x y z ▸ add_lt hxy hyz

theorem norm_le (h : ‖x - y‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x‖ ≤ r := by
  simpa only [sub_add_cancel] using add h hy

theorem norm_eq (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  refine (norm_le h.le le_rfl).eq_of_not_lt ?_
  intro hxy
  have := sub_lt hxy h
  rw [sub_sub_cancel] at this
  exact lt_irrefl _ this

theorem norm_eq_of_le (h : ‖x - y‖ ≤ u * ‖y‖) (hu : u < 1) : ‖x‖ = ‖y‖ := by
  rcases (norm_nonneg y).eq_or_lt with hy | hy
  · refine le_antisymm (norm_le (h.trans ?_) le_rfl) (hy.ge.trans (norm_nonneg _))
    rw [← hy, mul_zero]
  · exact norm_eq (h.trans_lt (mul_lt_of_lt_one_left hy hu))

theorem sum {s : Finset ι} {x : ι → E} (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖x i‖ ≤ r) :
    ‖∑ i ∈ s, x i‖ ≤ r :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr h

theorem sum_lt {s : Finset ι} {x : ι → E} (hr : 0 < r) (h : ∀ i ∈ s, ‖x i‖ < r) :
    ‖∑ i ∈ s, x i‖ < r := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rwa [Finset.sum_empty, norm_zero]
  · obtain ⟨i, hi, hi'⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs x
    exact hi'.trans_lt (h i hi)

theorem tsum {x : ι → E} (hr : 0 ≤ r) (h : ∀ i, ‖x i‖ ≤ r) : ‖∑' i, x i‖ ≤ r :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hr h

end

theorem smul [SeminormedAddGroup A] [SeminormedAddGroup E] [SMulZeroClass A E]
    [IsBoundedSMul A E] {a : A} {x : E} (ha : ‖a‖ ≤ r) (hx : ‖x‖ ≤ s) :
    ‖a • x‖ ≤ r * s :=
  (norm_smul_le _ _).trans (mul_le_mul ha hx (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem mul [NonUnitalSeminormedRing A] {x y : A} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ s) :
    ‖x * y‖ ≤ r * s :=
  (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

theorem pow [SeminormedRing A] (h1 : ‖(1 : A)‖ ≤ 1) {x : A} (hx : ‖x‖ ≤ r) (n : ℕ) :
    ‖x ^ n‖ ≤ r ^ n := by
  induction n with
  | zero => rwa [pow_zero, pow_zero]
  | succ n ih => rw [pow_succ, pow_succ]; exact mul ih hx

theorem prod [SeminormedCommRing A] (h1 : ‖(1 : A)‖ ≤ 1) {s : Finset ι}
    {x : ι → A} {r : ι → ℝ} (h : ∀ i ∈ s, ‖x i‖ ≤ r i) :
    ‖∏ i ∈ s, x i‖ ≤ ∏ i ∈ s, r i := by
  induction s using Finset.cons_induction with
  | empty => rwa [Finset.prod_empty, Finset.prod_empty]
  | cons i s _ ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact mul (h i (Finset.mem_cons_self _ _)) (ih fun j hj ↦ h j (Finset.mem_cons_of_mem hj))

/-- Agreement within a factor `u` at bound `r`. -/
structure RelativelyClose [SeminormedAddCommGroup E] (u : ℝ) (x y : E) (r : ℝ) : Prop where
  left : ‖x‖ ≤ r
  right : ‖y‖ ≤ r
  error : ‖x - y‖ ≤ u * r

namespace RelativelyClose

section
variable [SeminormedAddCommGroup E] {x y z w : E}

theorem nonneg (h : RelativelyClose u x y r) : 0 ≤ r :=
  (norm_nonneg _).trans h.left

theorem symm (h : RelativelyClose u x y r) : RelativelyClose u y x r :=
  ⟨h.right, h.left, (norm_sub_rev y x).le.trans h.error⟩

theorem refl (hu : 0 ≤ u) (hx : ‖x‖ ≤ r) : RelativelyClose u x x r := by
  refine ⟨hx, hx, ?_⟩
  rw [sub_self, norm_zero]
  exact mul_nonneg hu ((norm_nonneg _).trans hx)

theorem zero (hu : 0 ≤ u) (hr : 0 ≤ r) : RelativelyClose u (0 : E) 0 r :=
  refl hu (by rwa [norm_zero])

theorem mono (h : RelativelyClose u x y r) (hu : 0 ≤ u) (hrs : r ≤ s) : RelativelyClose u x y s :=
  ⟨h.left.trans hrs, h.right.trans hrs, h.error.trans (mul_le_mul_of_nonneg_left hrs hu)⟩

theorem of_le (h : RelativelyClose u x y r) (hu : u ≤ v) : RelativelyClose v x y r :=
  ⟨h.left, h.right, h.error.trans (mul_le_mul_of_nonneg_right hu h.nonneg)⟩

theorem neg (h : RelativelyClose u x y r) : RelativelyClose u (-x) (-y) r := by
  refine ⟨(norm_neg x).le.trans h.left, (norm_neg y).le.trans h.right, ?_⟩
  rw [neg_sub_neg]
  exact h.symm.error

variable [IsUltrametricDist E]

theorem of_right (hu : u ≤ 1) (hy : ‖y‖ ≤ r) (he : ‖x - y‖ ≤ u * r) : RelativelyClose u x y r :=
  ⟨Ultrametric.norm_le (he.trans (mul_le_of_le_one_left ((norm_nonneg _).trans hy) hu)) hy, hy, he⟩

theorem of_left (hu : u ≤ 1) (hx : ‖x‖ ≤ r) (he : ‖x - y‖ ≤ u * r) : RelativelyClose u x y r :=
  (of_right hu hx ((norm_sub_rev y x).le.trans he)).symm

theorem trans (hx : RelativelyClose u x y r) (hy : RelativelyClose u y z r) : RelativelyClose u x z r :=
  ⟨hx.left, hy.right, Ultrametric.trans hx.error hy.error⟩

theorem add (hx : RelativelyClose u x y r) (hz : RelativelyClose u z w r) :
    RelativelyClose u (x + z) (y + w) r := by
  refine ⟨Ultrametric.add hx.left hz.left, Ultrametric.add hx.right hz.right, ?_⟩
  rw [add_sub_add_comm]
  exact Ultrametric.add hx.error hz.error

theorem sub (hx : RelativelyClose u x y r) (hz : RelativelyClose u z w r) :
    RelativelyClose u (x - z) (y - w) r := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact add hx hz.neg

theorem sum (hu : 0 ≤ u) (hr : 0 ≤ r) {s : Finset ι} {x y : ι → E}
    (h : ∀ i ∈ s, RelativelyClose u (x i) (y i) r) :
    RelativelyClose u (∑ i ∈ s, x i) (∑ i ∈ s, y i) r := by
  refine ⟨Ultrametric.sum hr fun i hi ↦ (h i hi).left,
    Ultrametric.sum hr fun i hi ↦ (h i hi).right, ?_⟩
  rw [← Finset.sum_sub_distrib]
  exact Ultrametric.sum (mul_nonneg hu hr) fun i hi ↦ (h i hi).error

theorem tsum (hu : 0 ≤ u) (hr : 0 ≤ r) {x y : ι → E} (hx : Summable x) (hy : Summable y)
    (h : ∀ i, RelativelyClose u (x i) (y i) r) [T2Space E] :
    RelativelyClose u (∑' i, x i) (∑' i, y i) r := by
  refine ⟨Ultrametric.tsum hr fun i ↦ (h i).left, Ultrametric.tsum hr fun i ↦ (h i).right, ?_⟩
  rw [← hx.tsum_sub hy]
  exact Ultrametric.tsum (mul_nonneg hu hr) fun i ↦ (h i).error

theorem norm_eq (hu : u < 1) (h : RelativelyClose u x y ‖y‖) : ‖x‖ = ‖y‖ :=
  Ultrametric.norm_eq_of_le h.error hu

theorem smul [SeminormedRing A] [Module A E] [IsBoundedSMul A E] {a b : A}
    (ha : RelativelyClose u a b r) (hx : RelativelyClose u x y s) :
    RelativelyClose u (a • x) (b • y) (r * s) := by
  refine ⟨Ultrametric.smul ha.left hx.left, Ultrametric.smul ha.right hx.right,
    Ultrametric.trans (y := b • x) ?_ ?_⟩
  · rw [← sub_smul, ← mul_assoc]
    exact Ultrametric.smul ha.error hx.left
  · rw [← smul_sub, mul_left_comm u r]
    exact Ultrametric.smul ha.right hx.error

end

theorem mul [SeminormedRing A] [IsUltrametricDist A] {a b x y : A}
    (ha : RelativelyClose u a b r) (hx : RelativelyClose u x y s) :
    RelativelyClose u (a * x) (b * y) (r * s) :=
  smul ha hx

theorem one [SeminormedRing A] (h1 : ‖(1 : A)‖ ≤ 1) (hu : 0 ≤ u) :
    RelativelyClose u (1 : A) 1 1 :=
  refl hu h1

theorem pow [SeminormedRing A] [IsUltrametricDist A] (h1 : ‖(1 : A)‖ ≤ 1)
    (hu : 0 ≤ u) {x y : A} (h : RelativelyClose u x y r) (n : ℕ) :
    RelativelyClose u (x ^ n) (y ^ n) (r ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero]; exact one h1 hu
  | succ n ih => rw [pow_succ, pow_succ, pow_succ]; exact mul ih h

theorem prod [SeminormedCommRing A] [IsUltrametricDist A] (h1 : ‖(1 : A)‖ ≤ 1)
    (hu : 0 ≤ u) {s : Finset ι} {x y : ι → A} {r : ι → ℝ}
    (h : ∀ i ∈ s, RelativelyClose u (x i) (y i) (r i)) :
    RelativelyClose u (∏ i ∈ s, x i) (∏ i ∈ s, y i) (∏ i ∈ s, r i) := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, Finset.prod_empty]; exact one h1 hu
  | cons i s _ ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Finset.prod_cons]
    exact mul (h i (Finset.mem_cons_self _ _)) (ih fun j hj ↦ h j (Finset.mem_cons_of_mem hj))

theorem inv [NormedDivisionRing A] [IsUltrametricDist A] {x y : A}
    (hu : u < 1) (h : RelativelyClose u x y ‖y‖) : RelativelyClose u x⁻¹ y⁻¹ ‖y‖⁻¹ := by
  refine of_right hu.le (norm_inv y).le ?_
  have he := h.norm_eq hu
  by_cases hy : y = 0
  · subst y; rw [norm_zero, norm_eq_zero] at he; simp [he]
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (he ▸ norm_ne_zero_iff.mpr hy)
  rw [inv_sub_inv' hx hy, norm_mul, norm_mul, norm_inv, norm_inv, he]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (norm_nonneg _))
  rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hy), mul_comm]
  exact h.symm.error

end RelativelyClose

theorem mul_sub [SeminormedRing A] [IsUltrametricDist A] {a b x y : A}
    (ha : ‖a‖ ≤ r) (hy : ‖y‖ ≤ s) (hab : ‖a - b‖ ≤ u * r) (hxy : ‖x - y‖ ≤ u * s) :
    ‖a * x - b * y‖ ≤ u * (r * s) := by
  apply trans (y := a * y)
  · rw [← mul_sub_left_distrib, mul_left_comm u r]
    exact mul ha hxy
  · rw [← sub_mul, ← mul_assoc]
    exact mul hab hy

theorem prod_sub [SeminormedCommRing A] [IsUltrametricDist A] (h1 : ‖(1 : A)‖ ≤ 1)
    (hu : 0 ≤ u) {s : Finset ι} {x y : ι → A} {r : ι → ℝ}
    (hx : ∀ i ∈ s, ‖x i‖ ≤ r i) (hy : ∀ i ∈ s, ‖y i‖ ≤ r i)
    (he : ∀ i ∈ s, ‖x i - y i‖ ≤ u * r i) :
    ‖(∏ i ∈ s, x i) - ∏ i ∈ s, y i‖ ≤ u * ∏ i ∈ s, r i :=
  (RelativelyClose.prod h1 hu fun i hi ↦ ⟨hx i hi, hy i hi, he i hi⟩).error

theorem pow_sub [SeminormedRing A] [IsUltrametricDist A] (h1 : ‖(1 : A)‖ ≤ 1)
    (hu : 0 ≤ u) {x y : A} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (he : ‖x - y‖ ≤ u * r) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ u * r ^ n :=
  (RelativelyClose.pow h1 hu ⟨hx, hy, he⟩ n).error

end OAI.Analysis.Nonarchimedean.Ultrametric
end
-- <<< OAI.Analysis.Nonarchimedean.Ultrametric.Basic

-- >>> OAI.Analysis.Nonarchimedean.BoundedSeries.Filtration
section
/-!
# Two filtrations of bounded power series

Fix a real number `0 < r < 1`. The subring `jet` bounds the first `n`
positive-degree coefficients of integral series by `r`. The subring `tube`
consists of integral series within `r ^ (n + 1)` of a given subring `Q`.

In the jet filtration, the product of two series with zero constant term
belongs to the next subring. The same holds for the tube filtration after
intersecting with `jetLimit`. In positive characteristic this property,
called `FiltrationStep`, puts every `p`-th power in the next subring.

`ImprovesFiltration.dist_lt_one_and_mem` applies these filtrations successively
to a homomorphism `β` and a tuple of series. The jet filtration bounds the
distance from `β` to the coefficient embedding by `r`. The tubes shrink to
the closed Tate subring `Q`, forcing the tuple and the image under `β` of
the source Tate subring to lie in `Q`.
-/

section

noncomputable section

namespace OAI.Analysis.Nonarchimedean.BoundedSeries

variable {L : Type*} [NormedField L] [IsUltrametricDist L]

/-- Going from `T` to the next subring `S`, all products of two elements
with zero constant term land in `S`. -/
structure FiltrationStep (T S : Subring (BoundedSeries L)) : Prop where
  le : S ≤ T
  norm {x} : x ∈ T → ‖x‖ ≤ 1
  const {x : L} : ‖x‖ ≤ 1 → C x ∈ S
  mul {x y} : x ∈ T → y ∈ T → constantCoeff x = 0 → constantCoeff y = 0 → x * y ∈ S

namespace FiltrationStep

variable {T S : Subring (BoundedSeries L)} (h : FiltrationStep T S)
variable (p : ℕ) [Fact p.Prime] [CharP L p]
include h

lemma pow_diff_mul_mem {x y} (hx : x ∈ T) (hy : y ∈ T) :
    (x ^ p - C (constantCoeff x) ^ p) * y ∈ S := by
  rw [← sub_pow_char]
  set t := x - C (constantCoeff x)
  have ht : t ∈ T :=
    T.sub_mem hx (h.le (h.const ((constantCoeff.norm_le _).trans (h.norm hx))))
  have ht0 : constantCoeff t = 0 := by simp [t]
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (Fact.out : p.Prime).two_le
  rw [hn, pow_add, sq, mul_assoc, mul_assoc]
  exact h.mul ht (T.mul_mem ht (T.mul_mem (T.pow_mem ht n) hy)) ht0 (by rw [map_mul, ht0, zero_mul])

lemma pow_mem {x} (hx : x ∈ T) : x ^ p ∈ S := by
  rw [← sub_add_cancel (x ^ p) (C (constantCoeff x) ^ p)]
  exact S.add_mem (by simpa only [mul_one] using h.pow_diff_mul_mem p hx T.one_mem)
    (S.pow_mem (h.const ((constantCoeff.norm_le _).trans (h.norm hx))) _)

lemma mem_of_pow_mul_mem {x y} (hx : x ∈ T) (hx0 : ‖constantCoeff x‖ = 1) (hy : y ∈ T)
    (hxy : x ^ p * y ∈ S) : y ∈ S := by
  have h1 := S.mul_mem (S.pow_mem (h.const (x := (constantCoeff x)⁻¹) (by simp [hx0])) p)
    (S.sub_mem hxy (h.pow_diff_mul_mem p hx hy))
  rw [sub_mul, sub_sub_cancel, ← mul_assoc, ← mul_pow, ← map_mul] at h1
  simpa only [inv_mul_cancel₀ (norm_ne_zero_iff.mp (hx0 ▸ one_ne_zero)), map_one, one_pow, one_mul]
    using h1

end FiltrationStep

section Bounds

variable {R : Type*} [NormedCommRing R] {a b : ℝ} {x y : R}

lemma norm_mul_le_of_left (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ b) : ‖x * y‖ ≤ b :=
  (Ultrametric.mul hx hy).trans (one_mul _).le

lemma norm_mul_le_of_right (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ a :=
  (Ultrametric.mul hx hy).trans (mul_one _).le

end Bounds

section Jet

variable {r : ℝ} (hr : 0 < r)

/-- Series with positive-degree coefficients bounded by `r` through degree `n`. -/
def jet (_hr : 0 < r) (n : ℕ) : Subring (BoundedSeries L) := {
  carrier := {x | ‖x‖ ≤ 1 ∧ ∀ i, 0 < i → i ≤ n → ‖coeff i x‖ ≤ r}
  zero_mem' := ⟨by simp, by simp [_hr.le]⟩
  one_mem' := by
    refine ⟨by simp, fun i hi _ => ?_⟩
    rw [← map_one C, coeff_C, ite_eq_right hi.ne', norm_zero]
    exact _hr.le
, add_mem' hx hy := ⟨Ultrametric.add hx.1 hy.1, fun i hi h => by
    rw [map_add]
    exact Ultrametric.add (hx.2 i hi h) (hy.2 i hi h)⟩
  neg_mem' hx := ⟨(norm_neg _).trans_le hx.1, fun i hi h => by
    rw [map_neg, norm_neg]; exact hx.2 i hi h⟩
  mul_mem' hx hy := ⟨norm_mul_le_of_left hx.1 hy.1, fun i hi h => by
    rw [coeff_mul]
    apply Ultrametric.sum _hr.le
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    by_cases hi' : 0 < p.1
    · exact norm_mul_le_of_right (hx.2 _ hi' (by omega)) ((norm_coeff_le ..).trans hy.1)
    · exact norm_mul_le_of_left ((norm_coeff_le ..).trans hx.1) (hy.2 _ (by omega) (by omega))⟩
}

lemma filtrationStep_jet (n : ℕ) : FiltrationStep (jet (L := L) hr n) (jet hr (n + 1)) where
  le _ hx := ⟨hx.1, fun i hi h => hx.2 i hi (Nat.le_succ_of_le h)⟩
  norm hx := hx.1
  const hx := ⟨(C.norm_le _).trans hx, fun i hi _ => by simp [coeff_C, hi.ne', hr.le]⟩
  mul hx hy hx0 hy0 := ⟨norm_mul_le_of_left hx.1 hy.1, fun i hi h => by
    rw [coeff_mul]
    apply Ultrametric.sum hr.le
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp₁ : p.1 = 0
    · rw [hp₁, coeff_zero_eq, hx0, zero_mul, norm_zero]; exact hr.le
    by_cases hp₂ : p.2 = 0
    · rw [hp₂, coeff_zero_eq, hy0, mul_zero, norm_zero]; exact hr.le
    exact norm_mul_le_of_left ((norm_coeff_le ..).trans hx.1) (hy.2 _ (by omega) (by omega))⟩

lemma mem_jet_zero {x : BoundedSeries L} (hx : ‖x‖ ≤ 1) : x ∈ jet hr 0 :=
  ⟨hx, fun _ _ _ => by omega⟩

lemma mem_jet_of_norm_le (hr' : r ≤ 1) (n : ℕ) {x : BoundedSeries L} (hx : ‖x‖ ≤ r) :
    x ∈ jet hr n :=
  ⟨hx.trans hr', fun _ _ _ => (norm_coeff_le ..).trans hx⟩

/-- Integral series `r`-close to constants. -/
def jetLimit (hr : 0 < r) : Subring (BoundedSeries L) :=
  ⨅ n, jet hr n

lemma const_mem_jetLimit {x : L} (hx : ‖x‖ ≤ 1) : C x ∈ jetLimit hr :=
  Subring.mem_iInf.mpr fun n => (filtrationStep_jet hr n).le ((filtrationStep_jet hr n).const hx)

lemma mem_jetLimit {x : BoundedSeries L} (hx : ∀ n, x ∈ jet hr n) : x ∈ jetLimit hr :=
  Subring.mem_iInf.mpr hx

variable {hr}

lemma norm_of_mem_jetLimit {x : BoundedSeries L} (hx : x ∈ jetLimit hr) : ‖x‖ ≤ 1 :=
  (Subring.mem_iInf.mp hx 0).1

lemma close_of_mem_jetLimit {x : BoundedSeries L} (hx : x ∈ jetLimit hr) :
    ‖x - C (constantCoeff x)‖ ≤ r := by
  rw [norm_le_iff]
  intro n
  rw [map_sub, coeff_C]
  split
  · subst n
    rw [coeff_zero_eq, sub_self, norm_zero]; exact hr.le
  · rw [sub_zero]
    exact (Subring.mem_iInf.mp hx n).2 n (by omega) le_rfl

end Jet

section Tube

variable (Q : Subring (BoundedSeries L)) {r : ℝ}

private lemma mul_error {x x' y y' : BoundedSeries L} {s t : ℝ} (hst : s ≤ t)
    (hx : ‖x‖ ≤ t) (hx' : ‖x'‖ ≤ t) (h : ‖x - y‖ ≤ s) (h' : ‖x' - y'‖ ≤ s) :
    ‖x * x' - y * y'‖ ≤ s * t := by
  apply Ultrametric.trans (y := y * x')
  · rw [← sub_mul]; exact Ultrametric.mul h hx'
  · rw [← mul_sub, mul_comm s]
    exact Ultrametric.mul (Ultrametric.norm_le ((norm_sub_rev y x).trans_le (h.trans hst)) hx) h'

/-- Integral series within `r^(n + 1)` of `Q`. -/
def tube (hr : r ∈ Set.Ioo 0 1) (n : ℕ) : Subring (BoundedSeries L) := {
  carrier := {x | ‖x‖ ≤ 1 ∧ ∃ y ∈ Q, ‖x - y‖ ≤ r ^ (n + 1)}
  zero_mem' := ⟨by simp, 0, Q.zero_mem, by rw [sub_zero, norm_zero]; exact pow_nonneg hr.1.le _⟩
  one_mem' := ⟨by simp, 1, Q.one_mem, by rw [sub_self, norm_zero]; exact pow_nonneg hr.1.le _⟩
, add_mem' := by
    rintro x x' ⟨hx, y, hy, h⟩ ⟨hx', y', hy', h'⟩
    exact ⟨Ultrametric.add hx hx', _, Q.add_mem hy hy', by rw [add_sub_add_comm]; exact Ultrametric.add h h'⟩
  neg_mem' := by
    rintro x ⟨hx, y, hy, h⟩
    exact ⟨(norm_neg _).trans_le hx, _, Q.neg_mem hy, by simpa only [neg_sub_neg, norm_sub_rev y]⟩
  mul_mem' := by
    rintro x x' ⟨hx, y, hy, h⟩ ⟨hx', y', hy', h'⟩
    refine ⟨norm_mul_le_of_left hx hx', _, Q.mul_mem hy hy', ?_⟩
    simpa using mul_error (pow_le_one₀ hr.1.le hr.2.le) hx hx' h h'
}

variable {Q} (hr : r ∈ Set.Ioo 0 1)

lemma mem_tube {x : BoundedSeries L} (n : ℕ) (hx : x ∈ Q) (hx' : ‖x‖ ≤ 1) :
    x ∈ tube Q hr n :=
  ⟨hx', x, hx, by rw [sub_self, norm_zero]; exact pow_nonneg hr.1.le _⟩

lemma closed_tube (n : ℕ) : IsClosed (tube Q hr n : Set (BoundedSeries L)) := by
  let G := (tube Q hr n).toAddSubgroup
  apply G.isClosed_of_isOpen (G.isOpen_of_mem_nhds (g := 0) ?_)
  refine Metric.mem_nhds_iff.mpr ⟨_, pow_pos hr.1 (n + 1), ?_⟩
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  exact ⟨hx.le.trans (pow_le_one₀ hr.1.le hr.2.le), 0, Q.zero_mem, by rw [sub_zero]; exact hx.le⟩

lemma tube_succ_le (n : ℕ) : tube Q hr (n + 1) ≤ tube Q hr n := by
  rintro x ⟨hx, y, hy, h⟩
  exact ⟨hx, y, hy, h.trans (pow_lt_pow_right_of_lt_one₀ hr.1 hr.2 (Nat.lt_succ_self _)).le⟩

variable {hr}

lemma mem_of_mem_tubes (hQ : IsClosed (Q : Set (BoundedSeries L))) {x : BoundedSeries L}
    (hx : ∀ n, x ∈ tube Q hr n) : x ∈ Q := by
  apply show closure (Q : Set (BoundedSeries L)) ⊆ _ from hQ.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hr.2
  obtain ⟨y, hy, h⟩ := (hx n).2
  exact ⟨y, hy, by rw [dist_eq_norm_sub]; exact (h.trans_lt
    (pow_lt_pow_right_of_lt_one₀ hr.1 hr.2 (Nat.lt_succ_self _))).trans hn⟩

lemma tube_mul {n : ℕ} {x x' : BoundedSeries L} (hx : x ∈ tube Q hr n) (hx' : x' ∈ tube Q hr n)
    (hs : ‖x‖ ≤ r) (hs' : ‖x'‖ ≤ r) : x * x' ∈ tube Q hr (n + 1) := by
  obtain ⟨y, hy, h⟩ := hx.2
  obtain ⟨y', hy', h'⟩ := hx'.2
  refine ⟨norm_mul_le_of_left hx.1 hx'.1, _, Q.mul_mem hy hy', ?_⟩
  rw [pow_succ]
  exact mul_error (pow_le_of_le_one hr.1.le hr.2.le (Nat.succ_ne_zero _)) hs hs' h h'

lemma tube_mul_small {n : ℕ} {x c : BoundedSeries L} (hc : c ∈ Q) (hs : ‖c‖ ≤ r)
    (hx : x ∈ tube Q hr n) :
    c * x ∈ tube Q hr (n + 1) := by
  obtain ⟨y, hy, h⟩ := hx.2
  refine ⟨norm_mul_le_of_left (hs.trans hr.2.le) hx.1, _, Q.mul_mem hc hy, ?_⟩
  rw [← mul_sub, pow_succ']
  exact Ultrametric.mul hs h

lemma tube_pow (p : ℕ) [Fact p.Prime] [CharP L p] {n : ℕ} {x : BoundedSeries L}
    (hx : x ∈ tube Q hr n) : x ^ p ∈ tube Q hr (n + 1) := by
  obtain ⟨y, hy, h⟩ := hx.2
  refine ⟨((tube Q hr n).pow_mem hx p).1, _, Q.pow_mem hy p, ?_⟩
  rw [← sub_pow_char]
  calc
    _ ≤ ‖x - y‖ ^ p := norm_pow_le ..
    _ ≤ (r ^ (n + 1)) ^ p := pow_le_pow_left₀ (norm_nonneg _) h _
    _ ≤ _ := by
      rw [← pow_mul]
      apply pow_le_pow_of_le_one hr.1.le hr.2.le
      exact le_trans (show n + 1 + 1 ≤ (n + 1) * 2 by omega)
        (Nat.mul_le_mul_left _ (Fact.out : p.Prime).two_le)

lemma jetLimit_le_tube_zero (hQ : ∀ x, C x ∈ Q) : jetLimit hr.1 ≤ tube Q hr 0 := by
  intro x hx
  exact ⟨norm_of_mem_jetLimit hx, _, hQ (constantCoeff x), by simpa using close_of_mem_jetLimit hx⟩

lemma filtrationStep_tube (hQ : ∀ x, C x ∈ Q) (n : ℕ) :
    FiltrationStep (jetLimit hr.1 ⊓ tube Q hr n) (jetLimit hr.1 ⊓ tube Q hr (n + 1)) where
  le := inf_le_inf_left _ (tube_succ_le hr n)
  norm hx := hx.2.1
  const hx := ⟨const_mem_jetLimit hr.1 hx, mem_tube hr _ (hQ _) ((C.norm_le _).trans hx)⟩
  mul hx hy hx0 hy0 :=
    ⟨(jetLimit hr.1).mul_mem hx.1 hy.1, tube_mul hx.2 hy.2
      (by simpa [hx0] using close_of_mem_jetLimit hx.1)
      (by simpa [hy0] using close_of_mem_jetLimit hy.1)⟩

end Tube

/-- A closed subring containing constants and the variable, with unit
ball generated topologically by integral constants, `X` and `p`-th
powers from its unit ball. -/
structure IsTateSubring (p : ℕ) (Q : Subring (BoundedSeries L)) : Prop where
  closed : IsClosed (Q : Set (BoundedSeries L))
  const : ∀ x, C x ∈ Q
  var : X ∈ Q
  induction (T : Subring (BoundedSeries L)) :
    IsClosed (T : Set (BoundedSeries L)) → X ∈ T → (∀ x, ‖x‖ ≤ 1 → C x ∈ T) →
    (∀ x ∈ Q, ‖x‖ ≤ 1 → x ^ p ∈ T) → ∀ x ∈ Q, ‖x‖ ≤ 1 → x ∈ T

section Maps

variable {D : Type*} [NormedField D] [IsUltrametricDist D]

/-- Every positive norm occurs on a scalar whose image under `β` is constant. -/
def PreservesScales (β :ContractiveHom (BoundedSeries D) (BoundedSeries L)) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ d : D, ‖d‖ = r ∧ ∃ l : L, β (C d) = C l

variable {P : Subring (BoundedSeries D)} {Q : Subring (BoundedSeries L)}
  {β :ContractiveHom (BoundedSeries D) (BoundedSeries L)} {r : ℝ}

lemma PreservesScales.scale (hs : PreservesScales β) (hP : ∀ x, C x ∈ P) (hr : 0 < r)
    {x : BoundedSeries D} (hx : x ∈ P) (hxr : ‖x‖ ≤ r) :
    ∃ y ∈ P, ‖y‖ ≤ 1 ∧ ∃ l : L, ‖l‖ ≤ r ∧ β x = C l * β y := by
  obtain ⟨d, hd, l, hl⟩ := hs r hr
  refine ⟨_, P.mul_mem (hP d⁻¹) hx, ?_, l, ?_, ?_⟩
  · exact (Ultrametric.mul ((C.norm_le _).trans (by rw [norm_inv, hd])) hxr).trans
      (inv_mul_cancel₀ hr.ne').le
  · rw [← C.norm_map l, ← hl]
    exact (β.norm_le _).trans ((C.norm_le d).trans hd.le)
  · rw [← hl, ← map_mul, ← mul_assoc, ← map_mul, mul_inv_cancel₀
      (norm_pos_iff.mp (hd.symm ▸ hr)), map_one, one_mul]

lemma PreservesScales.dist_le (hs : PreservesScales β) {ι :ContractiveHom D L}
    (hb : ∀ x, constantCoeff (β (C x)) = ι x)
    (hr : 0 < r) (h : ∀ x : D, ‖x‖ ≤ 1 → β (C x) ∈ jetLimit hr) :
    dist (β.comp C) (C.comp ι) ≤ r := by
  rw [ContractiveHom.dist_le_iff hr.le]
  intro x
  rcases eq_or_ne x 0 with rfl|hx
  · simp
  obtain ⟨d, hd, l, hl⟩ := hs ‖x‖ (norm_pos_iff.mpr hx)
  have hd' : d ≠ 0 := norm_ne_zero_iff.mp (hd.symm ▸ norm_ne_zero_iff.mpr hx)
  have hd'' : (β.comp C) d = (C.comp ι) d := by
    simp [hl, ← hb]
  rw [← hd, ← div_mul_cancel₀ x hd', map_mul, map_mul, hd'', ← sub_mul]
  refine Ultrametric.mul ?_ ((C.comp ι).norm_le d)
  simpa only [hb, ContractiveHom.comp_apply] using close_of_mem_jetLimit
    (h (x / d) (by rw [norm_div, hd, div_self (norm_ne_zero_iff.mpr hx)]))

/-- The homomorphism `β` carries the unit ball of `P` into `S`. -/
def MapsIntegralInto (β :ContractiveHom (BoundedSeries D) (BoundedSeries L)) (P : Subring (BoundedSeries D))
    (S : Subring (BoundedSeries L)) : Prop :=
  ∀ x ∈ P, ‖x‖ ≤ 1 → β x ∈ S

variable {hr : r ∈ Set.Ioo 0 1}

lemma mapsIntegralInto_zero {γ :ContractiveHom (BoundedSeries D) (BoundedSeries L)} (h : ∀ x ∈ P, γ x ∈ Q)
    (hβ : dist β γ ≤ r) :
    MapsIntegralInto β P (tube Q hr 0) := by
  intro x hx hx'
  refine ⟨(β.norm_le _).trans hx', _, h x hx, ?_⟩
  rw [pow_one]
  exact ((β.norm_sub_le _ x).trans (mul_le_of_le_one_right dist_nonneg hx')).trans hβ

/-- Multiplication of anything in the current tube by the image of a
small error term. -/
lemma MapsIntegralInto.error {p n : ℕ} (h : MapsIntegralInto β P (tube Q hr n))
    (hP : IsTateSubring p P) (hQ : IsTateSubring p Q) (hs : PreservesScales β)
    {e : BoundedSeries D} (he : e ∈ P) (he' : ‖e‖ ≤ r)
    {x : BoundedSeries L} (hx : x ∈ tube Q hr n) :
    β e * x ∈ jetLimit hr.1 ⊓ tube Q hr (n + 1) := by
  constructor
  · exact mem_jetLimit _ fun _ => mem_jet_of_norm_le _ hr.2.le _
      (norm_mul_le_of_right ((β.norm_le _).trans he') hx.1)
  · obtain ⟨y, hy, hy', l, hl, heq⟩ := hs.scale hP.const hr.1 he he'
    rw [heq, mul_assoc]
    exact tube_mul_small (hQ.const _) ((C.norm_le _).trans hl)
      ((tube Q hr n).mul_mem (h y hy hy') hx)

lemma mapsIntegralInto_limit {p : ℕ} (hP : IsTateSubring p P) (hQ : IsTateSubring p Q)
    (hs : PreservesScales β) (h : ∀ n, MapsIntegralInto β P (tube Q hr n)) (x) (hx : x ∈ P) :
    β x ∈ Q := by
  obtain ⟨s, hs'⟩ := exists_gt ‖x‖
  obtain ⟨y, hy, hy', l, -, heq⟩ := hs.scale hP.const ((norm_nonneg _).trans_lt hs') hx hs'.le
  rw [heq]
  exact Q.mul_mem (hQ.const _) (mem_of_mem_tubes hQ.closed fun n => h n y hy hy')

lemma MapsIntegralInto.succ {p n : ℕ} [Fact p.Prime] [CharP L p]
    (h : MapsIntegralInto β P (tube Q hr n))
    (hP : IsTateSubring p P) (hQ : IsTateSubring p Q) (hx : β X = X)
    (hc : ∀ d : D, ‖d‖ ≤ 1 → β (C d) ∈ tube Q hr (n + 1)) :
    MapsIntegralInto β P (tube Q hr (n + 1)) := by
  apply hP.induction ((tube Q hr (n + 1)).comap β.toRingHom)
    ((closed_tube hr _).preimage β.continuous) _ hc
  · intro y hy hy'
    change β (y ^ p) ∈ tube Q hr (n + 1)
    rw [map_pow]
    exact tube_pow p (h y hy hy')
  · show β X ∈ tube Q hr _
    rw [hx]
    exact mem_tube _ _ hQ.var norm_X.le

lemma IsTateSubring.preserved {p : ℕ} [Fact p.Prime] [CharP L p]
    (hQ : IsTateSubring p Q) {f :ContractiveHom (BoundedSeries L) (BoundedSeries L)}
    (hs : PreservesScales f) (hd : dist f (.id _) < 1) (hx : f X = X)
    (hc : ∀ c : L, f (C c) ∈ Q) (x) (hx' : x ∈ Q) :
    f x ∈ Q := by
  obtain ⟨s, h₁, h₂⟩ := exists_between hd
  have hs' : s ∈ Set.Ioo 0 1 := ⟨dist_nonneg.trans_lt h₁, h₂⟩
  refine mapsIntegralInto_limit (hr := hs') hQ hQ hs ?_ x hx'
  intro n
  induction n with
  | zero => exact mapsIntegralInto_zero (fun _ h => h) h₁.le
  | succ n ih =>
    exact ih.succ hQ hQ hx fun c h => mem_tube _ _ (hc c) ((f.comp C).norm_le c |>.trans h)

end Maps

/-- A strict perturbation preserving a closed subring also reflects
membership, by contraction on the quotient. -/
lemma mem_of_map_mem_of_dist_lt_one {R : Type*} [NormedRing R] {Q : Subring R}
    (hQ : IsClosed (Q : Set R))
    {f :ContractiveHom R R} (hd : dist f (.id _) < 1) (hp : ∀ x ∈ Q, f x ∈ Q)
    (x) (hx : f x ∈ Q) : x ∈ Q := by
  obtain ⟨r, hr, hr'⟩ := exists_between hd
  have hr0 : 0 < r := dist_nonneg.trans_lt hr
  let d := Metric.infDist x Q
  have hn : (Q : Set R).Nonempty := ⟨0, Q.zero_mem⟩
  have h : d ≤ r * d := by
    apply (div_le_iff₀' hr0).mp
    apply (Metric.le_infDist hn).mpr
    intro y hy
    apply (div_le_iff₀' hr0).mpr
    have hy' : y + f (x - y) ∈ Q := Q.add_mem hy (by rw [map_sub]; exact Q.sub_mem hx (hp y hy))
    refine (Metric.infDist_le_dist_of_mem hy').trans ?_
    rw [dist_eq_norm_sub, ← sub_sub, norm_sub_rev, dist_eq_norm_sub]
    exact (ContractiveHom.dist_le_iff hr0.le).mp hr.le (x - y)
  apply hQ.closure_subset
  rw [Metric.mem_closure_iff_infDist_zero hn]
  by_contra hd'
  exact not_lt_of_ge h (mul_lt_of_lt_one_left (Metric.infDist_nonneg.lt_of_ne (Ne.symm hd')) hr')

variable {D : Type*} [NormedField D] [IsUltrametricDist D] {n : ℕ}

/-- The simultaneous improvement used for the two filtrations.
`P` will be the subring on the source over which our equations are
given. `Y` consists of certain integral series given on the target. -/
def ImprovesFiltration (P : Subring (BoundedSeries D)) (β :ContractiveHom (BoundedSeries D) (BoundedSeries L))
    (Y : Fin n → BoundedSeries L) (r : ℝ) : Prop :=
  ∀ (T S : Subring (BoundedSeries L)), FiltrationStep T S →
  (∀ e ∈ P, ‖e‖ ≤ r → ∀ t ∈ T, β e * t ∈ S) →
  (∀ x, ‖x‖ ≤ 1 → β (C x) ∈ T) → (∀ j, Y j ∈ T) →
  (∀ x, ‖x‖ ≤ 1 → β (C x) ∈ S) ∧ (∀ j, Y j ∈ S)

/-- If the images of integral constants and a tuple of integral series improve
at each filtration step, the coefficient embedding and `β` are strictly
less than one apart. Both the image of `P` and the tuple lie in `Q`, and
the tuple is strictly less than one away from its constant term. -/
theorem ImprovesFiltration.dist_lt_one_and_mem
    {P : Subring (BoundedSeries D)} {Q : Subring (BoundedSeries L)}
    {β :ContractiveHom (BoundedSeries D) (BoundedSeries L)} {Y : Fin n → BoundedSeries L} {r : ℝ}
    (h : ImprovesFiltration P β Y r) (hY : ∀ j, ‖Y j‖ ≤ 1)
    {p} [Fact p.Prime] [CharP L p] (hP : IsTateSubring p P) (hQ : IsTateSubring p Q)
    {ι :ContractiveHom D L} (hs : PreservesScales β) (hb : ∀ x, constantCoeff (β (C x)) = ι x)
    (hx : β X = X) (hi : ∀ x ∈ P, BoundedSeries.map ι x ∈ Q)
    (hd : dist β (BoundedSeries.map ι) ≤ dist (β.comp C) (C.comp ι))
    (hr : r ∈ Set.Ioo 0 1) :
    dist β (BoundedSeries.map ι) < 1 ∧
    (∀ x ∈ P, β x ∈ Q) ∧ (∀ j, Y j ∈ Q) ∧
    (∀ j, ‖Y j - C (constantCoeff (Y j))‖ < 1) := by
  -- First strictly close, by the jet filtration.
  let R := jetLimit (L := L) hr.1
  have hj (k) :
      (∀ x, ‖x‖ ≤ 1 → β (C x) ∈ jet hr.1 k) ∧ (∀ j, Y j ∈ jet hr.1 k) := by
    induction k with
    | zero =>
      exact ⟨fun x hx => mem_jet_zero _ (((β.comp C).norm_le _).trans hx),
        fun j => mem_jet_zero _ (hY j)⟩
    | succ k ih =>
      exact h _ _ (filtrationStep_jet hr.1 k) (fun _ _ he _ hx =>
        mem_jet_of_norm_le _ hr.2.le _ (norm_mul_le_of_right ((β.norm_le _).trans he) hx.1)) ih.1 ih.2
  have hβ0 x (hx : ‖x‖ ≤ 1) : β (C x) ∈ R := mem_jetLimit _ fun k => (hj k).1 x hx
  have hY0 j : Y j ∈ R := mem_jetLimit _ fun k => (hj k).2 j
  have hd' : dist β (BoundedSeries.map ι) ≤ r := hd.trans (hs.dist_le hb hr.1 hβ0)
  -- Then in the subring, by the tube filtration.
  have ht (k) : MapsIntegralInto β P (tube Q hr k) ∧ ∀ j, Y j ∈ tube Q hr k := by
    induction k with
    | zero => exact ⟨mapsIntegralInto_zero hi hd', fun j => jetLimit_le_tube_zero hQ.const (hY0 j)⟩
    | succ k ih =>
      have hh := h _ _ (filtrationStep_tube (hr := hr) hQ.const k)
        (fun _ he he' _ hx => ih.1.error hP hQ hs he he' hx.2)
        (fun x hx => ⟨hβ0 x hx, ih.1 _ (hP.const _) ((C.norm_le _).trans hx)⟩)
        (fun j => ⟨hY0 j, ih.2 j⟩)
      exact ⟨ih.1.succ hP hQ hx (fun x hx => (hh.1 x hx).2), fun j => (hh.2 j).2⟩
  exact ⟨hd'.trans_lt hr.2, mapsIntegralInto_limit hP hQ hs (fun k => (ht k).1),
    fun j => mem_of_mem_tubes hQ.closed fun k => (ht k).2 j,
    fun j => (close_of_mem_jetLimit (hY0 j)).trans_lt hr.2⟩

end OAI.Analysis.Nonarchimedean.BoundedSeries
end
-- <<< OAI.Analysis.Nonarchimedean.BoundedSeries.Filtration


-- >>> OAI.Analysis.Nonarchimedean.Ultrametric.Units
section
/-!
# Perturbing units

Let `A` be a complete ultrametric normed ring, not necessarily commutative.
Any approximate right inverse of a unit to error < 1 gives the norm of its inverse
exactly. We record this and the standard geometric-series perturbation lemma
with the exact norm. Use `Ring.inverse`, denoted `x⁻¹ʳ` with `open scoped Ring`.
-/

section

open scoped Ring

namespace OAI.Analysis.Nonarchimedean.Ultrametric

variable {A : Type*} {x y : A} {r s t u : ℝ}

section
variable [SeminormedRing A]

theorem norm_inverse_sub_inverse_le (hx : IsUnit x) (hy : IsUnit y) :
    ‖x⁻¹ʳ - y⁻¹ʳ‖ ≤ ‖x⁻¹ʳ‖ * ‖x - y‖ * ‖y⁻¹ʳ‖ := by
  have hh : x⁻¹ʳ * (y - x) * y⁻¹ʳ = x⁻¹ʳ - y⁻¹ʳ := by
    rw [mul_sub_left_distrib, sub_mul, Ring.mul_inverse_cancel_right _ _ hy,
      Ring.inverse_mul_cancel _ hx, one_mul]
  rw [← hh, norm_sub_rev x y]
  exact mul (norm_mul_le _ _) le_rfl

theorem norm_inverse_sub_le (hx : IsUnit x) (y : A) :
    ‖x⁻¹ʳ - y‖ ≤ ‖x * y - 1‖ * ‖x⁻¹ʳ‖ := by
  rw [norm_sub_rev, mul_comm]
  have h := norm_mul_le x⁻¹ʳ (x * y - 1)
  rwa [mul_sub_left_distrib, Ring.inverse_mul_cancel_left _ _ hx, mul_one] at h

theorem norm_inverse_eq [IsUltrametricDist A] (hx : IsUnit x) (h : ‖x * y - 1‖ < 1) :
    ‖x⁻¹ʳ‖ = ‖y‖ :=
  (norm_eq_of_le ((norm_sub_rev _ _).le.trans (norm_inverse_sub_le hx y)) h).symm

end

variable [NormedRing A] [HasSummableGeomSeries A]

theorem isUnit_near_one (h : ‖x - 1‖ < 1) : IsUnit x := by
  have := isUnit_one_sub_of_norm_lt_one ((norm_sub_rev _ _).trans_lt h)
  rwa [sub_sub_cancel] at this

variable [IsUltrametricDist A]

/-- Approximate right inverse, when the monoid is Dedekind-finite (in
particular for commutative rings or square matrices over such rings). -/
theorem isUnit_of_approx_right_inverse [IsDedekindFiniteMonoid A] (h : ‖x * y - 1‖ < 1) :
    IsUnit x ∧ ‖x⁻¹ʳ‖ = ‖y‖ :=
  have hx := isUnit_of_mul_isUnit_left (isUnit_near_one h)
  ⟨hx, norm_inverse_eq hx h⟩

/-- A left and a right inverse up to error less than one suffice in an
ultrametric ring with summable geometric series. -/
theorem isUnit_of_approx_inverses {z : A} (h : ‖x * y - 1‖ < 1) (h' : ‖z * x - 1‖ < 1) :
    IsUnit x ∧ ‖x⁻¹ʳ‖ = ‖y‖ := by
  have hx : IsUnit x := by
    obtain ⟨w, hw⟩ := (isUnit_near_one h).exists_right_inv
    obtain ⟨v, hv⟩ := (isUnit_near_one h').exists_left_inv
    exact isUnit_iff_exists_and_exists.mpr
      ⟨⟨y * w, by rwa [← mul_assoc]⟩, ⟨v * z, by rwa [mul_assoc]⟩⟩
  exact ⟨hx, norm_inverse_eq hx h⟩

theorem norm_inverse_le_one_of_near_one [NormOneLeOne A] (h : ‖x - 1‖ < 1) :
    IsUnit x ∧ ‖x⁻¹ʳ‖ ≤ 1 :=
  have hx := isUnit_near_one h
  ⟨hx, (norm_inverse_eq (y := 1) hx (by rwa [mul_one])).le.trans norm_one_le⟩

/-- Standard perturbation lemma, with exact inverse norm. -/
theorem norm_inverse_eq_of_near (hy : IsUnit y) (h : ‖x - y‖ * ‖y⁻¹ʳ‖ < 1) :
    IsUnit x ∧ ‖x⁻¹ʳ‖ = ‖y⁻¹ʳ‖ := by
  have h' : ‖x * y⁻¹ʳ - 1‖ < 1 := by
    rw [← Ring.mul_inverse_cancel _ hy, ← sub_mul]
    exact (norm_mul_le _ _).trans_lt h
  have hx := hy.ringInverse.mul_right_iff.mp (isUnit_near_one h')
  exact ⟨hx, norm_inverse_eq hx h'⟩

theorem norm_inverse_le_of_near (hy : IsUnit y) (hy' : ‖y⁻¹ʳ‖ ≤ r) (h : ‖x - y‖ * r < 1) :
    IsUnit x ∧ ‖x⁻¹ʳ‖ ≤ r := by
  obtain ⟨hx, hx'⟩ := norm_inverse_eq_of_near hy
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy' (norm_nonneg _)) h)
  exact ⟨hx, hx'.le.trans hy'⟩

theorem relativelyClose_inverse (hy : IsUnit y) (hy' : ‖y⁻¹ʳ‖ ≤ r) (hu : u < 1)
    (h : ‖x - y‖ * r ≤ u) :
    IsUnit x ∧ RelativelyClose u x⁻¹ʳ y⁻¹ʳ r := by
  obtain ⟨hx, hx'⟩ := norm_inverse_le_of_near hy hy' (h.trans_lt hu)
  refine ⟨hx, hx', hy', (norm_inverse_sub_inverse_le hx hy).trans ?_⟩
  have hr := (norm_nonneg _).trans hy'
  have h₁ : ‖x⁻¹ʳ‖ * ‖x - y‖ ≤ u := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hx' (norm_nonneg _)).trans h
  exact mul_le_mul h₁ hy' (norm_nonneg _) ((mul_nonneg (norm_nonneg _) hr).trans h)

end OAI.Analysis.Nonarchimedean.Ultrametric
end
-- <<< OAI.Analysis.Nonarchimedean.Ultrametric.Units

-- >>> OAI.Analysis.Nonarchimedean.Ultraproduct.Basic
section
/-!
# Metric ultraproduct of normed rings

Given an ultrafilter `U` and a family `R` of seminormed commutative rings
with `‖1‖ ≤ 1`, form the subring of families whose norms are eventually
bounded along `U`. The ultralimit of the norms defines a seminorm on the
subring. Its separation quotient is the metric ultraproduct `Ultraproduct U R`.

The quotient map is `Ultraproduct.mk`. The predicate `Ultraproduct.Represents x a`
asserts that the family `x` is eventually bounded with image `a`. Representative
families respect addition and multiplication, and their norms converge to the
norm of their image. For families of normed fields, inversion transfers when
the image is nonzero, so the ultraproduct itself is a normed field.
-/

noncomputable section

open Filter
open scoped Topology

namespace OAI.Analysis.Nonarchimedean

universe u v

section

namespace Ultraproduct

variable {ι : Type*} {R : ι → Type*} {U : Ultrafilter ι} {x y : ∀ i, R i}

/-- Bounded in norm on some ultrafilter-large set. -/
def EventuallyNormBounded [∀ i, Norm (R i)] (U : Ultrafilter ι) (x : ∀ i, R i) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in U, ‖x i‖ ≤ C

namespace EventuallyNormBounded

section Basic

variable [∀ i, SeminormedAddCommGroup (R i)]

lemma congr (hx : EventuallyNormBounded U x) (h : ∀ᶠ i in U, x i = y i) : EventuallyNormBounded U y := by
  obtain ⟨C, hC⟩ := hx
  exact ⟨C, (hC.and h).mono fun i hi => by rw [← hi.2]; exact hi.1⟩

lemma of_tendsto {r : ℝ} (h : Tendsto (fun i => ‖x i‖) U (𝓝 r)) : EventuallyNormBounded U x := by
  obtain ⟨s, hs⟩ := exists_gt r
  exact ⟨s, ((tendsto_order.mp h).2 s hs).mono fun _ => le_of_lt⟩

lemma zero : EventuallyNormBounded U (fun i => (0 : R i)) :=
  ⟨0, Eventually.of_forall fun _ => (norm_zero).le⟩

lemma add (hx : EventuallyNormBounded U x) (hy : EventuallyNormBounded U y) :
    EventuallyNormBounded U (fun i => x i + y i) := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨D, hD⟩ := hy
  exact ⟨C + D, (hC.and hD).mono fun i hi =>
    (norm_add_le _ _).trans (add_le_add hi.1 hi.2)⟩

lemma neg (hx : EventuallyNormBounded U x) : EventuallyNormBounded U (fun i => -x i) := by
  obtain ⟨C, hC⟩ := hx
  exact ⟨C, hC.mono fun i hi => by rw [norm_neg]; exact hi⟩

lemma sub (hx : EventuallyNormBounded U x) (hy : EventuallyNormBounded U y) :
    EventuallyNormBounded U (fun i => x i - y i) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

lemma tendsto (hx : EventuallyNormBounded U x) :
    Tendsto (fun i => ‖x i‖) U (𝓝 (limUnder U (fun i => ‖x i‖))) := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨r, -, hr⟩ := isCompact_iff_ultrafilter_le_nhds.mp
    (isCompact_Icc (a := 0) (b := C)) (U.map (fun i => ‖x i‖))
    (le_principal_iff.mpr (mem_map.mpr (hC.mono fun i hi => ⟨norm_nonneg _, hi⟩)))
  exact tendsto_nhds_limUnder ⟨r, hr⟩

end Basic

variable [∀ i, SeminormedRing (R i)]

lemma one [∀ i, NormOneLeOne (R i)] : EventuallyNormBounded U (fun i => (1 : R i)) :=
  ⟨1, Eventually.of_forall fun _ => norm_one_le⟩

lemma mul (hx : EventuallyNormBounded U x) (hy : EventuallyNormBounded U y) :
    EventuallyNormBounded U (fun i => x i * y i) := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨D, hD⟩ := hy
  exact ⟨C * D, (hC.and hD).mono fun i hi => (norm_mul_le _ _).trans
    (mul_le_mul hi.1 hi.2 (norm_nonneg _) ((norm_nonneg _).trans hi.1))⟩

end EventuallyNormBounded

variable (U R) [∀ i, SeminormedCommRing (R i)] [∀ i, NormOneLeOne (R i)]

/-- Subring of eventually bounded sequences. -/
def boundedSubring (U : Ultrafilter ι) (R : ι → Type*)
    [∀ i, SeminormedCommRing (R i)] [∀ i, NormOneLeOne (R i)] : Subring (∀ i, R i) := {
  carrier := {x | EventuallyNormBounded U x}
, add_mem' := EventuallyNormBounded.add
  neg_mem' := EventuallyNormBounded.neg
  mul_mem' := EventuallyNormBounded.mul
  zero_mem' := EventuallyNormBounded.zero
  one_mem' := EventuallyNormBounded.one
}

lemma mem_boundedSubring : x ∈ boundedSubring U R ↔ EventuallyNormBounded U x :=
  Iff.rfl

end Ultraproduct

end

section Quotient

/-- A presentation of a normed quotient. Used to keep the implementation abstract. -/
structure Ultraproduct.NormedQuotient {A : Type v} [CommRing A] (p : A → ℝ) where
  carrier : Type v
  [normedCommRing : NormedCommRing carrier]
  mkHom : A →+* carrier
  surjective : Function.Surjective mkHom
  norm_mk (x : A) : ‖mkHom x‖ = p x

private def normedQuotient {A : Type v} [CommRing A] (p : RingSeminorm A) :
    Ultraproduct.NormedQuotient (A := A) p :=
  letI : SeminormedCommRing A := { p.toSeminormedRing, ‹CommRing A› with }
  { carrier := SeparationQuotient A
    mkHom := SeparationQuotient.mkRingHom
    surjective := SeparationQuotient.surjective_mk
    norm_mk := fun x => SeparationQuotient.norm_mk _ }

variable {ι : Type u} (U : Ultrafilter ι) (R : ι → Type v)
  [∀ i, SeminormedCommRing (R i)] [∀ i, NormOneLeOne (R i)]

private def limitSeminorm : RingSeminorm (Ultraproduct.boundedSubring U R) := {
  toFun x := limUnder U (fun i => ‖x.val i‖)
  map_zero' := by
    have h0 : Tendsto (fun i => ‖(0 : Ultraproduct.boundedSubring U R).val i‖) U (𝓝 0) :=
      tendsto_const_nhds.congr (fun i => (norm_zero (E := R i)).symm)
    exact h0.limUnder_eq
, add_le' x y := by
    have hx := (Ultraproduct.EventuallyNormBounded.tendsto (U := U) (R := R) x.property)
    have hy := (Ultraproduct.EventuallyNormBounded.tendsto (U := U) (R := R) y.property)
    have hxy := (Ultraproduct.EventuallyNormBounded.tendsto (U := U) (R := R) (x + y).property)
    exact le_of_tendsto_of_tendsto' hxy (hx.add hy) (fun i => norm_add_le (x.val i) (y.val i))
  neg' x := by
    have hx := (Ultraproduct.EventuallyNormBounded.tendsto (U := U) (R := R) x.property)
    have hnx := (Ultraproduct.EventuallyNormBounded.tendsto (U := U) (R := R) (-x).property)
    exact tendsto_nhds_unique hnx (hx.congr fun i => (norm_neg (x.val i)).symm)
  mul_le' x y := by
    have hx := (Ultraproduct.EventuallyNormBounded.tendsto (U := U) (R := R) x.property)
    have hy := (Ultraproduct.EventuallyNormBounded.tendsto (U := U) (R := R) y.property)
    have hxy := (Ultraproduct.EventuallyNormBounded.tendsto (U := U) (R := R) (x * y).property)
    exact le_of_tendsto_of_tendsto' hxy (hx.mul hy) (fun i => norm_mul_le (x.val i) (y.val i))
}

/-- The normed quotient for the ultralimit seminorm on bounded families. -/
def Ultraproduct.limitQuotient : Ultraproduct.NormedQuotient
    (fun x : Ultraproduct.boundedSubring U R => limUnder U (fun i => ‖x.val i‖)) :=
  normedQuotient (limitSeminorm U R)

/-- Metric ultraproduct. -/
def Ultraproduct : Type (max u v) := (Ultraproduct.limitQuotient U R).carrier

instance Ultraproduct.instNormedCommRing : NormedCommRing (Ultraproduct U R) :=
  (Ultraproduct.limitQuotient U R).normedCommRing

variable {U R}

/-- The canonical map from eventually bounded sequences. -/
def Ultraproduct.mk : Ultraproduct.boundedSubring U R →+* Ultraproduct U R :=
  (Ultraproduct.limitQuotient U R).mkHom

lemma Ultraproduct.mk_surjective : Function.Surjective (mk (U := U) (R := R)) :=
  (Ultraproduct.limitQuotient U R).surjective

lemma Ultraproduct.norm_mk (x : Ultraproduct.boundedSubring U R) :
    ‖Ultraproduct.mk x‖ = limUnder U (fun i => ‖x.val i‖) :=
  (Ultraproduct.limitQuotient U R).norm_mk x

end Quotient

namespace Ultraproduct

section

section Rep

variable {ι : Type*} {U : Ultrafilter ι} {R : ι → Type*}
  [∀ i, SeminormedCommRing (R i)] [∀ i, NormOneLeOne (R i)]

/-- A sequence represents an element of the metric ultraproduct. -/
def Represents (x : ∀ i, R i) (a : Ultraproduct U R) : Prop :=
  ∃ h : EventuallyNormBounded U x, Ultraproduct.mk ⟨x, h⟩ = a

variable {x y : ∀ i, R i} {a b : Ultraproduct U R}

lemma EventuallyNormBounded.exists_rep (hx : EventuallyNormBounded U x) :
    ∃ a : Ultraproduct U R, Represents x a :=
  ⟨_, hx, rfl⟩

lemma exists_rep (a : Ultraproduct U R) : ∃ x, Represents x a := by
  obtain ⟨⟨x, hx⟩, h⟩ := mk_surjective a
  exact ⟨x, hx, h⟩

/-- A chosen representative sequence. -/
def rep (a : Ultraproduct U R) : ∀ i, R i := (exists_rep a).choose

lemma represents (a : Ultraproduct U R) : Represents a.rep a := (exists_rep a).choose_spec

namespace Represents

lemma mk (x : Ultraproduct.boundedSubring U R) : Represents x.val (Ultraproduct.mk x) :=
  ⟨x.property, rfl⟩

lemma bounded (hx : Represents x a) : EventuallyNormBounded U x := hx.choose

lemma mk_eq (hx : Represents x a) : Ultraproduct.mk ⟨x, hx.bounded⟩ = a := hx.choose_spec

lemma unique (hx : Represents x a) (hy : Represents x b) : a = b :=
  hx.mk_eq.symm.trans hy.mk_eq

private lemma mk_of_eq_val {z : Ultraproduct.boundedSubring U R} (h : x = z.val) :
    Represents x (Ultraproduct.mk z) := h ▸ mk z

lemma zero :
    Represents (U := U) (R := R) (fun _ => 0) 0 := by
  rw [← RingHom.map_zero (Ultraproduct.mk (U := U) (R := R))]
  apply mk_of_eq_val
  rfl

lemma one :
    Represents (U := U) (R := R) (fun _ => 1) 1 := by
  rw [← RingHom.map_one (Ultraproduct.mk (U := U) (R := R))]
  apply mk_of_eq_val
  rfl

lemma natCast (n : ℕ) :
    Represents (U := U) (R := R) (fun i => (n : R i)) (n : Ultraproduct U R) := by
  rw [← map_natCast (Ultraproduct.mk (U := U) (R := R))]
  apply mk_of_eq_val
  rfl

lemma intCast (n : ℤ) :
    Represents (U := U) (R := R) (fun i => (n : R i)) (n : Ultraproduct U R) := by
  rw [← map_intCast (Ultraproduct.mk (U := U) (R := R))]
  apply mk_of_eq_val
  rfl

lemma neg (hx : Represents x a) :
    Represents (fun i => -x i) (-a) := by
  rw [← hx.mk_eq, ← RingHom.map_neg (Ultraproduct.mk (U := U) (R := R))]
  apply mk_of_eq_val
  rfl

lemma pow (hx : Represents x a) (n : ℕ) :
    Represents (fun i => x i ^ n) (a ^ n) := by
  rw [← hx.mk_eq, ← RingHom.map_pow (Ultraproduct.mk (U := U) (R := R))]
  apply mk_of_eq_val
  rfl

lemma add (hx : Represents x a) (hy : Represents y b) :
    Represents (fun i => x i + y i) (a + b) := by
  rw [← hx.mk_eq, ← hy.mk_eq, ← RingHom.map_add (Ultraproduct.mk (U := U) (R := R))]
  apply mk_of_eq_val
  rfl

lemma sub (hx : Represents x a) (hy : Represents y b) :
    Represents (fun i => x i - y i) (a - b) := by
  rw [← hx.mk_eq, ← hy.mk_eq, ← RingHom.map_sub (Ultraproduct.mk (U := U) (R := R))]
  apply mk_of_eq_val
  rfl

lemma mul (hx : Represents x a) (hy : Represents y b) :
    Represents (fun i => x i * y i) (a * b) := by
  rw [← hx.mk_eq, ← hy.mk_eq, ← RingHom.map_mul (Ultraproduct.mk (U := U) (R := R))]
  apply mk_of_eq_val
  rfl

lemma sum {κ : Type*} {s : Finset κ} {x : ∀ i, κ → R i} {a : κ → Ultraproduct U R}
    (h : ∀ j ∈ s, Represents (fun i => x i j) (a j)) :
    Represents (fun i => ∑ j ∈ s, x i j) (∑ j ∈ s, a j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact zero
  | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (h j (Finset.mem_insert_self ..)).add
        (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

lemma prod {κ : Type*} {s : Finset κ} {x : ∀ i, κ → R i} {a : κ → Ultraproduct U R}
    (h : ∀ j ∈ s, Represents (fun i => x i j) (a j)) :
    Represents (fun i => ∏ j ∈ s, x i j) (∏ j ∈ s, a j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty]
      exact one
  | @insert j s hj ih =>
      simp only [Finset.prod_insert hj]
      exact (h j (Finset.mem_insert_self ..)).mul
        (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

lemma norm (hx : Represents x a) : Tendsto (fun i => ‖x i‖) U (𝓝 ‖a‖) := by
  rw [← hx.mk_eq, Ultraproduct.norm_mk]
  exact hx.bounded.tendsto

lemma dist (hx : Represents x a) (hy : Represents y b) :
    Tendsto (fun i => dist (x i) (y i)) U (𝓝 (dist a b)) := by
  simp only [dist_eq_norm]
  exact (hx.sub hy).norm

lemma of_tendsto_zero (h : Tendsto (fun i => ‖x i‖) U (𝓝 0)) :
    Represents x (0 : Ultraproduct U R) := by
  obtain ⟨a, hx⟩ := (EventuallyNormBounded.of_tendsto h).exists_rep
  have := norm_eq_zero.mp (tendsto_nhds_unique hx.norm h)
  rwa [← this]

lemma iff_tendsto_zero :
    Represents x (0 : Ultraproduct U R) ↔ Tendsto (fun i => ‖x i‖) U (𝓝 0) :=
  ⟨fun h => by simpa only [norm_zero] using h.norm, of_tendsto_zero⟩

lemma iff_dist_tendsto (hx : Represents x a) :
    Represents y a ↔ Tendsto (fun i => Dist.dist (x i) (y i)) U (𝓝 0) := by
  constructor
  · intro h
    simpa only [dist_self] using hx.dist h
  · intro h
    simp only [dist_eq_norm] at h
    simpa only [sub_sub_cancel, sub_zero] using hx.sub (of_tendsto_zero h)

lemma congr (hx : Represents x a) (h : ∀ᶠ i in U, x i = y i) : Represents y a :=
  hx.iff_dist_tendsto.mpr (tendsto_const_nhds.congr' (h.mono fun i hi => by
    dsimp only
    rw [hi, dist_self]))

lemma eq (hx : Represents x a) (hy : Represents y b) (h : ∀ᶠ i in U, x i = y i) : a = b :=
  (hx.congr h).unique hy

lemma norm_le {r : ℝ} (hx : Represents x a) (h : ∀ᶠ i in U, ‖x i‖ ≤ r) : ‖a‖ ≤ r :=
  le_of_tendsto hx.norm h

lemma eventually_norm_lt {r : ℝ} (hx : Represents x a) (h : ‖a‖ < r) :
    ∀ᶠ i in U, ‖x i‖ < r :=
  (tendsto_order.mp hx.norm).2 _ h

lemma eventually_ne_zero (hx : Represents x a) (ha : a ≠ 0) :
    ∀ᶠ i in U, x i ≠ 0 := by
  filter_upwards [(tendsto_order.mp hx.norm).1 _ (norm_pos_iff.mpr ha)] with i hi h
  rw [h, norm_zero] at hi
  exact lt_irrefl _ hi

end Represents

end Rep

variable {ι : Type*} {U : Ultrafilter ι} {R : ι → Type*}
  [∀ i, SeminormedCommRing (R i)] [∀ i, NormOneLeOne (R i)]

instance : NormOneLeOne (Ultraproduct U R) :=
  ⟨Represents.one.norm_le (Eventually.of_forall fun _ => norm_one_le)⟩

instance [∀ i, NormOneClass (R i)] : NormOneClass (Ultraproduct U R) :=
  ⟨tendsto_nhds_unique Represents.one.norm
    (tendsto_const_nhds.congr' (Eventually.of_forall fun _ => norm_one.symm))⟩

instance [∀ i, IsUltrametricDist (R i)] : IsUltrametricDist (Ultraproduct U R) where
  dist_triangle_max a b c :=
    le_of_tendsto_of_tendsto' (a.represents.dist c.represents)
      ((a.represents.dist b.represents).max (b.represents.dist c.represents)) fun _ =>
        IsUltrametricDist.dist_triangle_max _ _ _

instance [∀ i, NormMulClass (R i)] : NormMulClass (Ultraproduct U R) :=
  ⟨fun a b => tendsto_nhds_unique (a.represents.mul b.represents).norm
    ((a.represents.norm.mul b.represents.norm).congr'
      (Eventually.of_forall fun _ => (norm_mul _ _).symm))⟩

lemma exists_norm_eq {r : ℝ} (x : ∀ i, R i)
    (h : Tendsto (fun i => ‖x i‖) U (𝓝 r)) : ∃ a : Ultraproduct U R, ‖a‖ = r := by
  obtain ⟨a, hx⟩ := (EventuallyNormBounded.of_tendsto h).exists_rep
  exact ⟨a, tendsto_nhds_unique hx.norm h⟩

instance [∀ i, AllRadii (R i)] : AllRadii (Ultraproduct U R) where
  exists_norm_eq r hr := by
    choose x hx using fun i => AllRadii.exists_norm_eq (R := R i) r hr
    exact Ultraproduct.exists_norm_eq x (by simpa only [hx] using tendsto_const_nhds)

section Field

variable {ι : Type*} {U : Ultrafilter ι} {K : ι → Type*}
  [∀ i, NormedField (K i)]
  {x y : ∀ i, K i} {a b : Ultraproduct U K}

private lemma inv_aux (hx : Represents x a) (ha : a ≠ 0) :
    ∃ b, a * b = 1 ∧ Represents (fun i => (x i)⁻¹) b := by
  have hi : Tendsto (fun i => ‖(x i)⁻¹‖) U (𝓝 (‖a‖⁻¹)) := by
    simpa only [norm_inv] using hx.norm.inv₀ (norm_ne_zero_iff.mpr ha)
  obtain ⟨b, hb⟩ := (EventuallyNormBounded.of_tendsto hi).exists_rep
  exact ⟨b, (hx.mul hb).eq Represents.one
    ((hx.eventually_ne_zero ha).mono fun _ => mul_inv_cancel₀), hb⟩

lemma isField : IsField (Ultraproduct U K) where
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (α := ℝ) (by
    simpa using (congrArg norm h))⟩
  mul_comm := mul_comm
  mul_inv_cancel {a} ha := by
    obtain ⟨b, h, -⟩ := inv_aux a.represents ha
    exact ⟨b, h⟩

instance : NormedField (Ultraproduct U K) where
  toField := { (inferInstance : CommRing (Ultraproduct U K)),
    (Ultraproduct.isField (U := U) (K := K)).toField with }
  dist_eq := SeminormedAddGroup.dist_eq
  norm_mul := norm_mul

lemma Represents.inv (hx : Represents x a) (ha : a ≠ 0) :
    Represents (fun i => (x i)⁻¹) a⁻¹ := by
  obtain ⟨b, h, hb⟩ := inv_aux hx ha
  rwa [inv_eq_of_mul_eq_one_right h]

lemma Represents.div (hx : Represents x a) (hy : Represents y b) (hb : b ≠ 0) :
    Represents (fun i => x i / y i) (a / b) := by
  simpa only [div_eq_mul_inv] using hx.mul (hy.inv hb)

end Field

end

end Ultraproduct

end OAI.Analysis.Nonarchimedean
end
-- <<< OAI.Analysis.Nonarchimedean.Ultraproduct.Basic


-- >>> OAI.Analysis.Nonarchimedean.Ultraproduct.AlgebraicClosure
section
/-!
# Algebraic closedness and the value group of a metric ultraproduct

A monic polynomial over the ultraproduct lifts to a monic polynomial over the
ring of bounded families. The Cauchy bound keeps coordinatewise roots bounded,
so they determine a root in the metric ultraproduct.

If an algebraically closed field is nontrivially normed, its value group is
dense. In an ultrapower along a nonprincipal ultrafilter on `ℕ`, limits of
these values give all positive real norms.
-/

section

open Filter
open scoped NNReal Topology

namespace OAI.Analysis.Nonarchimedean.Ultraproduct

section Roots

open Polynomial

variable {ι : Type*} {U : Ultrafilter ι} {K : ι → Type*}
  [∀ i, NormedField (K i)] [∀ i, IsAlgClosed (K i)]

/-- The Cauchy bound gives an eventually bounded family of roots of any
monic polynomial of positive degree with eventually bounded coefficients. -/
theorem exists_root_boundedSubring {q : Polynomial (boundedSubring U K)}
    (hq : q.Monic) (hd : 0 < q.natDegree) : ∃ x, q.IsRoot x := by
  let g (i : ι) : boundedSubring U K →+* K i :=
    (Pi.evalRingHom K i).comp (boundedSubring U K).subtype
  have hex (i : ι) : ∃ x, (q.map (g i)).IsRoot x :=
    IsAlgClosed.exists_root _ (ne_of_gt (natDegree_pos_iff_degree_pos.mp
      (by rw [hq.natDegree_map]; exact hd)))
  choose x hx using hex
  choose C hC using fun n ↦ (q.coeff n).property
  let B : ℕ → ℝ≥0 := fun n => (C n).toNNReal
  have hb : x ∈ boundedSubring U K := by
    refine ⟨((Finset.range q.natDegree).sup B + 1 : ℝ≥0),
      ((eventually_all_finset (Finset.range q.natDegree)).mpr (fun n _ ↦ hC n)).mono ?_⟩
    intro i hi
    rw [← coe_nnnorm]
    apply NNReal.coe_le_coe.mpr
    refine ((hx i).norm_lt_cauchyBound (hq.map _).ne_zero).le.trans ?_
    rw [cauchyBound, hq.natDegree_map, (hq.map _).leadingCoeff, nnnorm_one, div_one]
    refine add_le_add_left (Finset.sup_mono_fun ?_) _
    intro j hj
    rw [coeff_map]
    exact NNReal.coe_le_coe.mp ((hi j hj).trans (Real.le_coe_toNNReal _))
  refine ⟨⟨x, hb⟩, ?_⟩
  rw [IsRoot.def]
  ext i
  change g i (q.eval _) = 0
  rw [← eval_map_apply]
  exact hx i

/-- A metric ultraproduct of algebraically closed normed fields is algebraically closed. -/
theorem isAlgClosed : IsAlgClosed (Ultraproduct U K) := by
  apply IsAlgClosed.of_exists_root
  intro p hp hirr
  have hl : p ∈ lifts (mk (U := U) (R := K)) :=
    p.lifts_iff_coeff_lifts.mpr fun _ ↦ mk_surjective _
  obtain ⟨q, rfl, hd, hq⟩ := lifts_and_natDegree_eq_and_monic hl hp
  obtain ⟨x, hx⟩ := exists_root_boundedSubring hq (by rw [hd]; exact hirr.natDegree_pos)
  exact ⟨_, hx.map (mk (U := U) (R := K))⟩

end Roots

/-! ## Realizing every positive radius -/

private lemma exists_norm_between (K : Type*) [NontriviallyNormedField K] [IsAlgClosed K]
    {r s : ℝ} (hr₀ : 0 ≤ r) (hrs : r < s) : ∃ x : K, r < ‖x‖ ∧ ‖x‖ < s := by
  obtain ⟨t, hrt, hts⟩ := exists_between hrs
  have ht := hr₀.trans_lt hrt
  obtain ⟨c, hc⟩ : ∃ c : K, 1 < ‖c‖ := NontriviallyNormedField.non_trivial
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖c‖ ((one_lt_div ht).mpr hts)
  have hn₀ : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn; exact hc.not_ge hn.le)
  rw [div_pow, lt_div_iff₀ (pow_pos ht n)] at hn
  obtain ⟨m, hm₁, hm₂⟩ := exists_mem_Ico_zpow (pow_pos ht n) hc
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ (m + 1)) hn₀
  refine ⟨x, hrt.trans (lt_of_pow_lt_pow_left₀ n (norm_nonneg _) ?_),
    lt_of_pow_lt_pow_left₀ n (ht.trans hts).le ?_⟩
  · rw [← norm_pow, hx, norm_zpow]
    exact hm₂
  · rw [← norm_pow, hx, norm_zpow, zpow_add₀ (zero_lt_one.trans hc).ne', zpow_one, mul_comm]
    exact (mul_le_mul_of_nonneg_left hm₁ (norm_nonneg _)).trans_lt hn

theorem allRadii_of_isAlgClosed
    {U : Ultrafilter ℕ} {K : Type*} [NontriviallyNormedField K] [IsAlgClosed K]
    (hU : (U : Filter ℕ) ≤ atTop) : AllRadii (Ultraproduct U (fun _ => K)) := by
  constructor
  intro r hr
  obtain ⟨s, -, hrs, hs⟩ := exists_seq_strictAnti_tendsto r
  choose x h₁ h₂ using fun n ↦ exists_norm_between K hr.le (hrs n)
  have ht : Tendsto (fun i ↦ ‖x i‖) (U : Filter ℕ) (𝓝 r) :=
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun i ↦ (h₁ i).le) (fun i ↦ (h₂ i).le)).mono_left hU
  exact Ultraproduct.exists_norm_eq x ht

end OAI.Analysis.Nonarchimedean.Ultraproduct
end
-- <<< OAI.Analysis.Nonarchimedean.Ultraproduct.AlgebraicClosure


-- >>> OAI.Analysis.Nonarchimedean.Ultraproduct.Completeness
section
/-!
# Completeness and spherical completeness of the metric ultraproduct

If the ultrafilter is countably incomplete (here witnessed by a natural-valued function
tending to infinity), then diagonalization gives spherical completeness directly,
regardless of completeness of the individual spaces.

If instead all spaces are complete or all spherically complete, then the ultraproduct
too, for any ultrafilter.
-/

section

open Filter
open scoped Topology

namespace OAI.Analysis.Nonarchimedean.Ultraproduct

section Diagonal

variable {ι : Type*} {X : ι → Type*} [∀ i, Nonempty (X i)] {l : Filter ι}

private lemma diagonal_aux (P : ℕ → ∀ i, X i → Prop)
    (hp : ∀ m n, m ≤ n → ∀ i x, P n i x → P m i x)
    (h : ∀ n, ∀ᶠ i in l, ∃ x, P n i x)
    (ha : ∀ i, (∀ n, ∃ x, P n i x) → ∃ x, ∀ n, P n i x) :
    ∃ x : ∀ i, X i, ∀ n, ∀ᶠ i in l, P n i (x i) := by
  classical
  have h' (i) : ∃ x, ∀ n, (∃ z, P n i z) → P n i x := by
    by_cases hall : ∀ n, ∃ x, P n i x
    · obtain ⟨x, hx⟩ := ha i hall
      exact ⟨x, fun n _ => hx n⟩
    push Not at hall
    let k := Nat.find hall
    have hk (n) (hn : ∃ z, P n i z) : n < k := by
      by_contra! hle
      obtain ⟨z, hz⟩ := hn
      exact Nat.find_spec hall z (hp k n hle i z hz)
    by_cases h0 : k = 0
    · exact ⟨Classical.ofNonempty, fun n hn => False.elim (by have := hk n hn; omega)⟩
    have hk' : k - 1 < k := by omega
    have := Nat.find_min hall hk'
    push Not at this
    obtain ⟨x, hx⟩ := this
    exact ⟨x, fun n hn => hp n (k-1) (by have := hk n hn; omega) i x hx⟩
  choose x hx using h'
  exact ⟨x, fun n => (h n).mono fun i => hx i n⟩

/-- A diagonal selection principle for sequences of decreasing predicates. -/
lemma exists_diagonal {k : ι → ℕ} (hk : Tendsto k l atTop)
    (P : ℕ → ∀ i, X i → Prop)
    (hp : ∀ m n, m ≤ n → ∀ i x, P n i x → P m i x)
    (h : ∀ n, ∀ᶠ i in l, ∃ x, P n i x) :
    ∃ x : ∀ i, X i, ∀ n, ∀ᶠ i in l, P n i (x i) := by
  obtain ⟨x, hx⟩ := diagonal_aux (l := l) (fun n i x => n ≤ k i ∧ P n i x)
    (fun m n hmn i x h => ⟨hmn.trans h.1, hp _ _ hmn _ _ h.2⟩)
    (fun n => by
      filter_upwards [hk.eventually (eventually_ge_atTop n), h n] with i hi ⟨x,hx⟩
      exact ⟨x,hi,hx⟩)
    (fun i ha => by
      obtain ⟨_, hki, -⟩ := ha (k i + 1)
      omega)
  exact ⟨x, fun n => (hx n).mono fun _ => And.right⟩

end Diagonal

variable {ι : Type*} {U : Ultrafilter ι} {R : ι → Type*}
  [∀ i, SeminormedCommRing (R i)] [∀ i, NormOneLeOne (R i)]

private lemma nest (c : ℕ → Ultraproduct U R) (r : ℕ → ℝ)
    (h : ∀ j k, j ≤ k → dist (c j) (c k) ≤ r j)
    (ha : (∃ d : ι → ℕ, Tendsto d U atTop) ∨
      ∀ i (e : ℕ → R i), (∀ j k, j ≤ k → dist (e j) (e k) ≤ r j) →
        ∃ x, ∀ j, dist x (e j) ≤ r j) :
    ∃ x, ∀ j, dist x (c j) ≤ r j := by
  obtain ⟨ε, hm, hε, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have lim (j) : Tendsto (fun n => r j + ε n) atTop (𝓝 (r j)) := by
    simpa only [add_zero] using ht.const_add (r j)
  let e j := (c j).rep
  let Q (n : ℕ) i := ∀ k ≤ n, ∀ j ≤ k, dist (e j i) (e k i) ≤ r j + ε n
  let P (n : ℕ) i (x : R i) := Q n i ∧ ∀ j ≤ n, dist x (e j i) ≤ r j + ε n
  have hp m n (hmn : m ≤ n) i x (hx : P n i x) : P m i x :=
    ⟨fun k hk j hj => (hx.1 k (hk.trans hmn) j hj).trans
      (by gcongr; exact hm.antitone hmn),
      fun j hj => (hx.2 j (hj.trans hmn)).trans (by gcongr; exact hm.antitone hmn)⟩
  have hfinite n : ∀ᶠ i in U, ∃ x, P n i x := by
    have hq : ∀ᶠ i in U, Q n i := by
      unfold Q
      change ∀ᶠ i in (U : Filter ι), ∀ k ∈ Set.Iic n, ∀ j ∈ Set.Iic k, dist (e j i) (e k i) ≤ r j + ε n
      refine (eventually_all_finite (Set.finite_Iic _)).mpr fun k _ =>
        (eventually_all_finite (Set.finite_Iic _)).mpr fun j hj => ?_
      exact ((tendsto_order.mp ((c j).represents.dist (c k).represents)).2 _
        ((h j k hj).trans_lt (lt_add_of_pos_right _ (hε n)))).mono fun i => le_of_lt
    exact hq.mono fun i hi => ⟨e n i, hi, fun j hj => by rw [dist_comm]; exact hi n le_rfl j hj⟩
  obtain ⟨x, hx⟩ : ∃ x : ∀ i, R i, ∀ n, ∀ᶠ i in U, P n i (x i) := by
    rcases ha with ⟨d, hd⟩|ha
    · exact exists_diagonal hd P hp hfinite
    · refine diagonal_aux P hp hfinite fun i hi => ?_
      have hq n : Q n i := (hi n).choose_spec.1
      obtain ⟨y, hy⟩ := ha i (fun j => e j i) (fun j k hj =>
        ge_of_tendsto (lim j) ((eventually_ge_atTop k).mono fun n hn => hq n k hn j hj))
      exact ⟨y, fun n => ⟨hq n, fun j _ => (hy j).trans (le_add_of_nonneg_right (hε n).le)⟩⟩
  have hb : EventuallyNormBounded U x := by
    obtain ⟨C, hC⟩ := (c 0).represents.bounded
    refine ⟨(r 0 + ε 0) + C, ?_⟩
    filter_upwards [hx 0, hC] with i hi hi'
    exact (norm_le_norm_add_norm_sub (e 0 i) (x i)).trans (by
      rw [← dist_eq_norm, dist_comm, add_comm]
      exact add_le_add (hi.2 0 le_rfl) hi')
  obtain ⟨y, hy⟩ := hb.exists_rep
  exact ⟨y, fun j => ge_of_tendsto (lim j)
    ((eventually_ge_atTop j).mono fun n hn =>
      le_of_tendsto (hy.dist (c j).represents) ((hx n).mono fun _ hi => hi.2 j hn))⟩

/-- Spherical completeness for a countably incomplete ultrafilter. No completeness
assumption on the component rings is required here. -/
theorem sphericallyComplete_of_tendsto (R : ι → Type*)
    [∀ i, SeminormedCommRing (R i)] [∀ i, NormOneLeOne (R i)]
    {d : ι → ℕ} (hd : Tendsto d U atTop) : SphericallyComplete (Ultraproduct U R) where
  exists_seq c r _ h := nest c r h (.inl ⟨d, hd⟩)

instance [∀ i, SphericallyComplete (R i)] : SphericallyComplete (Ultraproduct U R) where
  exists_seq c r hr h := nest c r h (.inr fun _ e => SphericallyComplete.exists_seq e r hr)

instance [∀ i, CompleteSpace (R i)] : CompleteSpace (Ultraproduct U R) := by
  obtain ⟨r, -, hr, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  apply Metric.complete_of_convergent_controlled_sequences r hr
  intro c hc
  obtain ⟨x, hx⟩ := nest c r (fun j k hj => (hc _ _ _ le_rfl hj).le)
    (.inr fun i e he => by
      have he' : CauchySeq e := by
        refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
        obtain ⟨j, hj⟩ := ((tendsto_order.mp ht).2 _ hε).exists
        exact ⟨j, fun k hk => by rw [dist_comm]; exact (he _ _ hk).trans_lt hj⟩
      exact ⟨limUnder atTop e, fun j =>
        le_of_tendsto (he'.tendsto_limUnder.dist tendsto_const_nhds)
          ((eventually_ge_atTop j).mono fun k hk => by
            rw [dist_comm]
            exact he _ _ hk)⟩)
  exact ⟨x, Metric.tendsto_nhds.mpr fun ε hε =>
    ((tendsto_order.mp ht).2 _ hε).mono fun j hj => by
      rw [dist_comm]; exact (hx j).trans_lt hj⟩

end OAI.Analysis.Nonarchimedean.Ultraproduct
end
-- <<< OAI.Analysis.Nonarchimedean.Ultraproduct.Completeness


-- >>> OAI.Analysis.Nonarchimedean.Saturation.Diagonal
section
/-!
# Countable diagonalization in a metric ultrapower

For a free ultrafilter on the natural numbers, `Saturation.IsDiagonal` relates an
eventually bounded sequence to a family of possible diagonals. This relation
preserves ring operations and constants. On a set in the diagonal filter, the norm
of the diagonal equals the ultralimit of the norms. The filter is closed under
countable intersections, so countably many norm conditions hold simultaneously.

Subfields stable under diagonalization, and their countable intersections, are
spherically complete. For metric ultrapowers the diagonalization is constructed
on representatives.
-/

section

open Filter
open scoped Topology

namespace OAI.Analysis.Nonarchimedean

open OAI.Analysis.Nonarchimedean Ultraproduct


/-- Data for diagonalizing bounded sequences. -/
structure Saturation (Z : Type*) [NormedField Z] where
  filter : Filter (ℕ → ℕ)
  [neBot : filter.NeBot]
  [countableInter : CountableInterFilter filter]
  IsDiagonal : (ℕ → Z) → ((ℕ → ℕ) → Z) → Prop
  exists_diagonal {x : ℕ → Z} : EventuallyNormBounded (Filter.hyperfilter ℕ) x → ∃ y, IsDiagonal x y
  diagonal_const (z : Z) : IsDiagonal (fun _ => z) (fun _ => z)
  diagonal_sub {x x' y y'} : IsDiagonal x y → IsDiagonal x' y' →
    IsDiagonal (fun n => x n - x' n) (fun i => y i - y' i)
  diagonal_mul {x x' y y'} : IsDiagonal x y → IsDiagonal x' y' →
    IsDiagonal (fun n => x n * x' n) (fun i => y i * y' i)
  norm_tendsto {x y} : IsDiagonal x y →
    ∀ᶠ i in filter, Tendsto (fun n => ‖x n‖) (Filter.hyperfilter ℕ) (𝓝 ‖y i‖)

instance _oaiInst4 : _OaiProj (@Saturation.neBot) := @Saturation.neBot
instance _oaiInst5 : _OaiProj (@Saturation.countableInter) := @Saturation.countableInter

namespace Saturation

variable {Z : Type*} [NormedField Z]

namespace IsDiagonal

variable {s : Saturation Z} {x x' : ℕ → Z} {y y' : (ℕ → ℕ) → Z}

theorem norm (h : s.IsDiagonal x y) :
    ∀ᶠ i in s.filter, Tendsto (fun n => ‖x n‖) (Filter.hyperfilter ℕ) (𝓝 ‖y i‖) := s.norm_tendsto h

theorem bounded (h : s.IsDiagonal x y) : EventuallyNormBounded (Filter.hyperfilter ℕ) x :=
  h.norm.exists.elim fun _ => EventuallyNormBounded.of_tendsto

theorem norm_le {r : ℝ} (h : s.IsDiagonal x y) (hx : ∀ᶠ n in (Filter.hyperfilter ℕ), ‖x n‖ ≤ r) :
    ∀ᶠ i in s.filter, ‖y i‖ ≤ r := h.norm.mono fun _ hi => le_of_tendsto hi hx

theorem const (z : Z) : s.IsDiagonal (fun _ => z) (fun _ => z) :=
  s.diagonal_const z

theorem sub (h : s.IsDiagonal x y) (h' : s.IsDiagonal x' y') :
    s.IsDiagonal (fun n => x n - x' n) (fun i => y i - y' i) := s.diagonal_sub h h'

theorem mul (h : s.IsDiagonal x y) (h' : s.IsDiagonal x' y') :
    s.IsDiagonal (fun n => x n * x' n) (fun i => y i * y' i) := s.diagonal_mul h h'

theorem eq (h : s.IsDiagonal x y) (h' : s.IsDiagonal x' y') (hx : ∀ᶠ n in (Filter.hyperfilter ℕ), x n = x' n) :
    ∀ᶠ i in s.filter, y i = y' i := by
  simpa only [norm_le_zero_iff, sub_eq_zero] using
    (h.sub h').norm_le (r := 0) (by simpa only [norm_le_zero_iff, sub_eq_zero] using hx)

theorem add (h : s.IsDiagonal x y) (h' : s.IsDiagonal x' y') :
    s.IsDiagonal (fun n => x n + x' n) (fun i => y i + y' i) := by
  simpa only [zero_sub, sub_neg_eq_add] using h.sub ((const 0).sub h')

theorem pow (h : s.IsDiagonal x y) (k : ℕ) :
    s.IsDiagonal (fun n => x n ^ k) (fun i => y i ^ k) := by
  induction k with
  | zero => simpa using const (s := s) 1
  | succ k ih => simpa only [pow_succ] using ih.mul h

theorem sum {ι : Type*} {t : Finset ι} {x : ℕ → ι → Z} {y : (ℕ → ℕ) → ι → Z}
    (h : ∀ j, s.IsDiagonal (fun n => x n j) (fun i => y i j)) :
    s.IsDiagonal (fun n => ∑ j ∈ t, x n j) (fun i => ∑ j ∈ t, y i j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using const (s := s) 0
  | @insert j t hj ih => simpa only [Finset.sum_insert hj] using (h j).add ih

end IsDiagonal

/-- A subfield stable under diagonalization. -/
def DiagonalStable (s : Saturation Z) (D : Subfield Z) : Prop :=
  ∀ ⦃x y⦄, s.IsDiagonal x y → (∀ᶠ n in (Filter.hyperfilter ℕ), x n ∈ D) → ∀ᶠ i in s.filter, y i ∈ D

namespace DiagonalStable

variable {s : Saturation Z} {D : Subfield Z}

theorem top : s.DiagonalStable (⊤ : Subfield Z) :=
  fun _ _ _ _ => Eventually.of_forall fun _ => trivial

theorem iInf {ι : Sort*} [Countable ι] {D : ι → Subfield Z}
    (h : ∀ i, s.DiagonalStable (D i)) :
    s.DiagonalStable (⨅ i, D i) := by
  intro x y hy hx
  simp only [Subfield.mem_iInf] at hx ⊢
  exact eventually_countable_forall.mpr fun i => h i hy (hx.mono fun _ hn => hn i)

/-- For a descending sequence, a closed ball meeting each field meets the intersection. -/
theorem exists_mem_iInf {D : ℕ → Subfield Z} {a : Z} {r : ℝ}
    (h : ∀ n, s.DiagonalStable (D n)) (hmono : Antitone D)
    (ha : ∀ n, ∃ x ∈ D n, ‖a - x‖ ≤ r) :
    ∃ x ∈ ⨅ n, D n, ‖a - x‖ ≤ r := by
  choose x hx hx' using ha
  obtain ⟨y, hy⟩ := s.exists_diagonal (x := x) ⟨‖a‖ + r, Eventually.of_forall fun n => by
    simpa using (norm_sub_le a (a - x n)).trans (add_le_add le_rfl (hx' n))⟩
  have hyi : ∀ᶠ i in s.filter, y i ∈ ⨅ n, D n := by
    simp only [Subfield.mem_iInf]
    refine eventually_countable_forall.mpr fun n => h n hy ?_
    exact Nat.hyperfilter_le_atTop ((eventually_ge_atTop n).mono fun k hk => hmono hk (hx k))
  obtain ⟨i, hi, hi'⟩ := (hyi.and (((IsDiagonal.const a).sub hy).norm_le
    (Eventually.of_forall hx'))).exists
  exact ⟨_, hi, hi'⟩

theorem sphericallyComplete (h : s.DiagonalStable D) : SphericallyComplete D := by
  constructor
  intro c r _ hn
  have hb : EventuallyNormBounded (Filter.hyperfilter ℕ) (fun n => (c n : Z)) := by
    refine ⟨‖c 0‖ + r 0, Eventually.of_forall fun n => ?_⟩
    change ‖c n‖ ≤ _
    simpa using (norm_sub_le (c 0) (c 0 - c n)).trans
      (add_le_add le_rfl (show ‖c 0 - c n‖ ≤ r 0 from
        (dist_eq_norm ..).symm.trans_le (hn _ _ (Nat.zero_le n))))
  obtain ⟨y, hy⟩ := s.exists_diagonal hb
  have hy' : ∀ᶠ i in s.filter, ∀ n, ‖y i - (c n : Z)‖ ≤ r n := by
    refine eventually_countable_forall.mpr fun n => (hy.sub (IsDiagonal.const _)).norm_le
      (Nat.hyperfilter_le_atTop ?_)
    filter_upwards [eventually_ge_atTop n] with k hk
    change ‖c k - c n‖ ≤ _
    rw [← dist_eq_norm, dist_comm]
    exact hn _ _ hk
  obtain ⟨i, hi, hi'⟩ := ((h hy (Eventually.of_forall fun n => (c n).property)).and hy').exists
  exact ⟨⟨_, hi⟩, fun n => (dist_eq_norm ..).trans_le (hi' n)⟩

end DiagonalStable

end Saturation

-- Construction

namespace Saturation.Ultrapower

/-- A diagonal index is a choice `i m` of a row for each column `m`. We impose countably
many conditions on the diagonal at a time. -/
private noncomputable def diagonalFilter : Filter (ℕ → ℕ) :=
  countableGenerate {
    s | ∃ p : ℕ → ℕ → Prop,
      (∀ᶠ n in (Filter.hyperfilter ℕ), ∀ᶠ m in (Filter.hyperfilter ℕ), p n m) ∧
      s = {i | ∀ᶠ m in (Filter.hyperfilter ℕ), p (i m) m} }

private theorem diagonal {p : ℕ → ℕ → Prop}
    (h : ∀ᶠ n in (Filter.hyperfilter ℕ), ∀ᶠ m in (Filter.hyperfilter ℕ), p n m) :
    ∀ᶠ i in diagonalFilter, ∀ᶠ m in (Filter.hyperfilter ℕ), p (i m) m :=
  CountableGenerateSets.basic ⟨p, h, rfl⟩

private local instance : CountableInterFilter diagonalFilter := by
  unfold diagonalFilter
  infer_instance

private theorem diagonal_neBot : diagonalFilter.NeBot := by
  refine Filter.neBot_iff.mpr fun hempty => ?_
  have h : ∅ ∈ diagonalFilter := by rw [hempty]; simp
  obtain ⟨t, ht, htc, h⟩ := mem_countableGenerate_iff.mp h
  rcases Set.eq_empty_or_nonempty t with rfl|htne
  · simp at h
  obtain ⟨f, hf⟩ := htc.exists_eq_range htne
  subst t
  choose p hp hp' using fun j => ht (Set.mem_range_self j)
  have hf (k : ℕ) : ∀ᶠ m in (Filter.hyperfilter ℕ), ∃ n, ∀ j ≤ k, p j n m := by
    have : ∀ᶠ n in (Filter.hyperfilter ℕ), ∀ j ≤ k, ∀ᶠ m in (Filter.hyperfilter ℕ), p j n m :=
      (eventually_all_finite (Set.finite_Iic k)).mpr fun j _ => hp j
    obtain ⟨n, hn⟩ := this.exists
    have : ∀ᶠ m in (Filter.hyperfilter ℕ), ∀ j ≤ k, p j n m :=
      (eventually_all_finite (Set.finite_Iic k)).mpr hn
    exact this.mono fun _ hm => ⟨n, hm⟩
  obtain ⟨i, hi⟩ := Ultraproduct.exists_diagonal
    (tendsto_id'.mpr Nat.hyperfilter_le_atTop)
    (fun k m n => ∀ j ≤ k, p j n m)
    (fun k l hkl m n h j hj => h j (hj.trans hkl))
    hf
  apply h (a := i)
  rw [Set.sInter_range, Set.mem_iInter]
  intro j
  rw [hp' j]
  exact (hi j).mono fun _ hm => hm j le_rfl

private theorem diagonal_lim {g : ℕ → ℕ → ℝ} {x : ℕ → ℝ} {r : ℝ}
    (hg : ∀ᶠ n in (Filter.hyperfilter ℕ), Tendsto (g n) (Filter.hyperfilter ℕ) (𝓝 (x n))) (hx : Tendsto x (Filter.hyperfilter ℕ) (𝓝 r)) :
    ∀ᶠ i in diagonalFilter, Tendsto (fun m => g (i m) m) (Filter.hyperfilter ℕ) (𝓝 r) := by
  obtain ⟨t, ht⟩ := (𝓝 r).exists_antitone_basis
  have h (k) : ∀ᶠ i in diagonalFilter, ∀ᶠ m in (Filter.hyperfilter ℕ), g (i m) m ∈ t k := by
    refine diagonal (p := fun n m => g n m ∈ t k) ?_
    filter_upwards [hg, hx.eventually (eventually_eventually_nhds.mpr (ht.mem k))]
      with n h h' using h.eventually h'
  refine (eventually_countable_forall.mpr h).mono fun i hi => ?_
  exact ht.tendsto_right_iff.mpr fun j _ => hi j

variable {K : Type*} [NormedField K]


private theorem diagonal_rep {v : ℕ → ℕ → K} {x : ℕ → (Ultraproduct (Filter.hyperfilter ℕ) (fun _ => K))}
    (hx : EventuallyNormBounded (Filter.hyperfilter ℕ) x) (hv : ∀ᶠ n in (Filter.hyperfilter ℕ), Represents (v n) (x n)) :
    ∃ y : (ℕ → ℕ) → (Ultraproduct (Filter.hyperfilter ℕ) (fun _ => K)), ∀ᶠ i in diagonalFilter, Represents (fun m => v (i m) m) (y i) := by
  apply skolem.mp
  exact (diagonal_lim (g := fun n m => ‖v n m‖)
    (hv.mono fun _ h => h.norm) hx.tendsto).mono fun _ h =>
      (EventuallyNormBounded.of_tendsto h).exists_rep

private noncomputable def ultrapowerDiagonal : Saturation (Ultraproduct (Filter.hyperfilter ℕ) (fun _ => K)) where
  filter := diagonalFilter
  neBot := diagonal_neBot
  IsDiagonal x y := EventuallyNormBounded (Filter.hyperfilter ℕ) x ∧ ∃ v : ℕ → ℕ → K,
    (∀ᶠ n in (Filter.hyperfilter ℕ), Represents (v n) (x n)) ∧
    (∀ᶠ i in diagonalFilter, Represents (fun m => v (i m) m) (y i))
  exists_diagonal {x} hx := by
    have hv := Eventually.of_forall (f := (Filter.hyperfilter ℕ : Filter ℕ)) fun n => (x n).represents
    obtain ⟨y, hy⟩ := diagonal_rep hx hv
    exact ⟨y, hx, _, hv, hy⟩
  diagonal_const z :=
    ⟨⟨_, Eventually.of_forall fun _ => le_rfl⟩, fun _ => z.rep,
      Eventually.of_forall fun _ => z.represents, Eventually.of_forall fun _ => z.represents⟩
  diagonal_sub := by
    rintro x x' y y' ⟨hx, v, hv, hv'⟩ ⟨hx', w, hw, hw'⟩
    exact ⟨hx.sub hx', fun n m => v n m - w n m,
      (hv.and hw).mono fun _ h => h.1.sub h.2, (hv'.and hw').mono fun _ h => h.1.sub h.2⟩
  diagonal_mul := by
    rintro x x' y y' ⟨hx, v, hv, hv'⟩ ⟨hx', w, hw, hw'⟩
    exact ⟨hx.mul hx', fun n m => v n m * w n m,
      (hv.and hw).mono fun _ h => h.1.mul h.2, (hv'.and hw').mono fun _ h => h.1.mul h.2⟩
  norm_tendsto := by
    rintro x y ⟨hx, v, hv, hv'⟩
    filter_upwards [diagonal_lim (g := fun n m => ‖v n m‖)
      (hv.mono fun _ h => h.norm) hx.tendsto, hv'] with i hi hi'
    rw [tendsto_nhds_unique hi'.norm hi]
    exact hx.tendsto

/-- One diagonalization preserves every internal subfield of the metric ultrapower.
The predicate on representatives may depend on the index of the sequence. -/
theorem exists_diagonalStable_internal :
    ∃ s : Saturation (Ultraproduct (Filter.hyperfilter ℕ) (fun _ => K)), ∀ (D : Subfield (Ultraproduct (Filter.hyperfilter ℕ) (fun _ => K))) (P : ℕ → K → Prop),
      (∀ z, z ∈ D ↔ ∃ v, Represents v z ∧ ∀ᶠ m in (Filter.hyperfilter ℕ), P m (v m)) →
      s.DiagonalStable D := by
  refine ⟨ultrapowerDiagonal, ?_⟩
  intro D P h x y hy hx
  obtain ⟨v, hv⟩ := (hx.mono fun n hn => (h _).mp hn).choice
  have hv' := hv.mono fun _ hn => hn.1
  obtain ⟨w, hw⟩ := diagonal_rep hy.bounded hv'
  have hw' : ultrapowerDiagonal.IsDiagonal x w := ⟨hy.bounded, v, hv', hw⟩
  have eq : ∀ᶠ i in diagonalFilter, y i = w i := hy.eq hw' (Eventually.of_forall fun _ => rfl)
  change ∀ᶠ i in diagonalFilter, y i ∈ D
  filter_upwards [eq, hw,
    diagonal (p := fun n m => P m (v n m)) (hv.mono fun _ hn => hn.2)] with i he hi hi'
  exact he.symm ▸ (h _).mpr ⟨_, hi, hi'⟩

/-- A subfield given by eventual membership on some representatives is stable under
the ultrapower diagonalization. -/
theorem exists_diagonalStable {D : Subfield (Ultraproduct (Filter.hyperfilter ℕ) (fun _ => K))} (P : K → Prop)
    (h : ∀ z, z ∈ D ↔ ∃ v, Represents v z ∧ ∀ᶠ m in (Filter.hyperfilter ℕ), P (v m)) :
    ∃ s : Saturation (Ultraproduct (Filter.hyperfilter ℕ) (fun _ => K)), s.DiagonalStable D := by
  obtain ⟨s, hs⟩ := exists_diagonalStable_internal (K := K)
  exact ⟨s, hs D (fun _ => P) h⟩

end Saturation.Ultrapower

end OAI.Analysis.Nonarchimedean
end
-- <<< OAI.Analysis.Nonarchimedean.Saturation.Diagonal


-- >>> OAI.Analysis.Nonarchimedean.Ultraproduct.Map
section
/-!
# Morphisms into metric ultraproducts

A family of contractions with fixed source induces a contraction into the
ultraproduct. In particular the diagonal into an ultrapower is an isometry.
Componentwise contractions also induce maps between ultraproducts.

In complete ultrametric rings a representative of a unit consists eventually
of units whose inverses are bounded in norm. Conversely, these two conditions
give a representative of the inverse.
-/

section
noncomputable section

open Filter
open scoped Topology Ring

namespace OAI.Analysis.Nonarchimedean.Ultraproduct

variable {ι : Type*} {A : Type*} {R S T : ι → Type*}

section Map

variable [SeminormedRing A] [∀ i, SeminormedCommRing (R i)]
  [∀ i, SeminormedCommRing (S i)] [∀ i, SeminormedCommRing (T i)]

variable {U : Ultrafilter ι}

lemma EventuallyNormBounded.ofFamily (f : ∀ i,ContractiveHom A (R i)) (x : A) :
    EventuallyNormBounded U (fun i => f i x) :=
  ⟨_, Eventually.of_forall fun i => (f i).norm_le x⟩

lemma EventuallyNormBounded.map {x : ∀ i, R i} (hx : EventuallyNormBounded U x) (f : ∀ i,ContractiveHom (R i) (S i)) :
    EventuallyNormBounded U (fun i => f i (x i)) := by
  obtain ⟨C, hC⟩ := hx
  exact ⟨C, hC.mono fun i hi => ((f i).norm_le _).trans hi⟩

variable [∀ i, NormOneLeOne (R i)] [∀ i, NormOneLeOne (S i)] [∀ i, NormOneLeOne (T i)]

variable (U)

/-- Family of contractions assembling to one with target the ultraproduct. -/
def ofFamily (f : ∀ i,ContractiveHom A (R i)) :ContractiveHom A (Ultraproduct U R) where
  toRingHom := mk.comp ((RingHom.pi fun i => (f i).toRingHom).codRestrict
    (boundedSubring U R) (fun x => EventuallyNormBounded.ofFamily f x))
  norm_le' x := (Represents.mk _).norm_le (Eventually.of_forall fun i => (f i).norm_le x)

lemma ofFamily_represents (f : ∀ i,ContractiveHom A (R i)) (x : A) :
    Represents (fun i => f i x) (ofFamily U f x) :=
  Represents.mk ⟨_, EventuallyNormBounded.ofFamily f x⟩

lemma ofFamily_isometry (f : ∀ i,ContractiveHom A (R i)) (h : ∀ᶠ i in U, Isometry (f i)) :
    Isometry (ofFamily U f) :=
  isometry_iff_dist_eq.mpr fun x y =>
    tendsto_nhds_unique ((ofFamily_represents U f x).dist (ofFamily_represents U f y))
      (tendsto_const_nhds.congr' (h.mono fun _ hi => (hi.dist_eq x y).symm))

section Diagonal

variable (B : Type*) [SeminormedCommRing B] [NormOneLeOne B]

/-- Constant-sequence map into the metric ultrapower. -/
def diagonal :ContractiveHom B (Ultraproduct U (fun _ => B)) := ofFamily U (fun _ => .id B)

lemma diagonal_isometry : Isometry (diagonal U B) :=
  ofFamily_isometry U (fun _ => .id B) (Eventually.of_forall fun _ => isometry_id)

variable {B}

lemma diagonal_represents (x : B) : Represents (fun _ => x) (diagonal U B x) :=
  ofFamily_represents U (fun _ => .id B) x

@[simp] lemma norm_diagonal (x : B) : ‖diagonal U B x‖ = ‖x‖ :=
  tendsto_nhds_unique (diagonal_represents U x).norm tendsto_const_nhds

lemma diagonal_represents_iff (x : B) (y : ι → B) :
    Represents y (diagonal U B x) ↔ Tendsto y U (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero, (diagonal_represents U x).iff_dist_tendsto]
  simp_rw [dist_comm x]

end Diagonal

lemma exists_map (f : ∀ i,ContractiveHom (R i) (S i)) (a : Ultraproduct U R) :
    ∃ b : Ultraproduct U S, ∀ x, Represents x a → Represents (fun i => f i (x i)) b := by
  obtain ⟨b, hb⟩ := (a.represents.bounded.map f).exists_rep
  exact ⟨b, fun x hx => hb.iff_dist_tendsto.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun i => (f i).dist_le _ _)
      (a.represents.iff_dist_tendsto.mp hx))⟩

/-- Componentwise map on the metric ultraproduct. -/
def map (f : ∀ i,ContractiveHom (R i) (S i)) :ContractiveHom (Ultraproduct U R) (Ultraproduct U S) := by
  choose g hg using exists_map U f
  have hg' (a : Ultraproduct U R) := hg a _ a.represents
  exact
    { toFun := g
      map_zero' := (hg _ _ .zero).eq .zero (Eventually.of_forall fun i => (f i).map_zero)
      map_one' := (hg _ _ .one).eq .one (Eventually.of_forall fun i => (f i).map_one)
      map_add' := fun a b =>
        (hg _ _ (a.represents.add b.represents)).eq ((hg' a).add (hg' b))
          (Eventually.of_forall fun i => (f i).map_add _ _)
      map_mul' := fun a b =>
        (hg _ _ (a.represents.mul b.represents)).eq ((hg' a).mul (hg' b))
          (Eventually.of_forall fun i => (f i).map_mul _ _)
      norm_le' := fun a => le_of_tendsto_of_tendsto' (hg' a).norm a.represents.norm
        (fun i => (f i).norm_le _) }

lemma Represents.map {U} {x : ∀ i, R i} {a : Ultraproduct U R}
    (hx : Represents x a) (f : ∀ i,ContractiveHom (R i) (S i)) :
    Represents (fun i => f i (x i)) (Ultraproduct.map U f a) :=
  (Ultraproduct.exists_map U f a).choose_spec x hx

lemma map_isometry (f : ∀ i,ContractiveHom (R i) (S i)) (h : ∀ᶠ i in U, Isometry (f i)) :
    Isometry (map U f) :=
  isometry_iff_dist_eq.mpr fun x y =>
    tendsto_nhds_unique ((x.represents.map f).dist (y.represents.map f))
      ((x.represents.dist y.represents).congr' (h.mono fun _ hi => (hi.dist_eq _ _).symm))

lemma map_id : map U (fun i => .id (R i)) = ContractiveHom.id (Ultraproduct U R) :=
  ContractiveHom.ext fun x => (x.represents.map fun i => .id (R i)).unique x.represents

lemma map_comp (f : ∀ i,ContractiveHom (R i) (S i)) (g : ∀ i,ContractiveHom (S i) (T i)) :
    map U (fun i => (g i).comp (f i)) = (map U g).comp (map U f) :=
  ContractiveHom.ext fun x =>
    (x.represents.map fun i => (g i).comp (f i)).unique ((x.represents.map f).map g)

lemma ofFamily_comp (f : ∀ i,ContractiveHom A (R i)) (g : ∀ i,ContractiveHom (R i) (S i)) :
    ofFamily U (fun i => (g i).comp (f i)) = (map U g).comp (ofFamily U f) :=
  ContractiveHom.ext fun x =>
    (ofFamily_represents U (fun i => (g i).comp (f i)) x).unique ((ofFamily_represents U f x).map g)

lemma map_congr (f g : ∀ i,ContractiveHom (R i) (S i)) (h : ∀ᶠ i in U, f i = g i) :
    map U f = map U g :=
  ContractiveHom.ext fun x =>
    (x.represents.map f).eq (x.represents.map g) (h.mono fun _ hi => DFunLike.congr_fun hi _)

end Map

namespace Represents

lemma isUnit [∀ i, SeminormedCommRing (R i)] [∀ i, NormOneLeOne (R i)]
    {U : Ultrafilter ι} {x : ∀ i, R i} {a : Ultraproduct U R}
    (hx : Represents x a) (hu : ∀ᶠ i in U, IsUnit (x i)) (hi : EventuallyNormBounded U fun i => (x i)⁻¹ʳ) :
    IsUnit a := by
  obtain ⟨b, hb⟩ := hi.exists_rep
  exact .of_mul_eq_one b ((hx.mul hb).eq .one (hu.mono fun _ => Ring.mul_inverse_cancel _))

variable [∀ i, NormedCommRing (R i)] [∀ i, NormOneLeOne (R i)]
  [∀ i, IsUltrametricDist (R i)] [∀ i, HasSummableGeomSeries (R i)]
  {U : Ultrafilter ι} {x : ∀ i, R i} {a : Ultraproduct U R}

lemma isUnit_iff (hx : Represents x a) :
    IsUnit a ↔ (∀ᶠ i in U, IsUnit (x i)) ∧ EventuallyNormBounded U (fun i => (x i)⁻¹ʳ) := by
  refine ⟨fun ha => ?_, fun h => hx.isUnit h.1 h.2⟩
  have h := ((hx.mul a⁻¹ʳ.represents).sub .one).eventually_norm_lt (r := 1) (by
    rw [Ring.mul_inverse_cancel _ ha, sub_self, norm_zero]
    exact zero_lt_one)
  refine ⟨h.mono fun _ hi => (Ultrametric.isUnit_of_approx_right_inverse hi).1, ?_⟩
  obtain ⟨C, hC⟩ := a⁻¹ʳ.represents.bounded
  exact ⟨C, (h.and hC).mono fun _ hi =>
    (Ultrametric.isUnit_of_approx_right_inverse hi.1).2.le.trans hi.2⟩

lemma eventually_isUnit (hx : Represents x a) (ha : IsUnit a) : ∀ᶠ i in U, IsUnit (x i) :=
  (hx.isUnit_iff.mp ha).1

lemma inverse (hx : Represents x a) (ha : IsUnit a) : Represents (fun i => (x i)⁻¹ʳ) a⁻¹ʳ := by
  obtain ⟨hu, hi⟩ := hx.isUnit_iff.mp ha
  obtain ⟨b, hb⟩ := hi.exists_rep
  have h := (hx.mul hb).eq .one (hu.mono fun _ => Ring.mul_inverse_cancel _)
  rwa [← mul_one a⁻¹ʳ, ← h, Ring.inverse_mul_cancel_left _ _ ha]

end Represents

end OAI.Analysis.Nonarchimedean.Ultraproduct
end
-- <<< OAI.Analysis.Nonarchimedean.Ultraproduct.Map


-- >>> OAI.Analysis.Nonarchimedean.FieldExtensions
section
/-!
# Realization and extension of valued fields

A real-valued valuation of a commutative ring descends to its quotient by the
support. The fraction field of this quotient carries a norm realizing the valuation.

A nontrivially normed ultrametric field embeds in a spherically complete
algebraically closed field whose value group contains every positive real number.
Take a metric ultrapower of the algebraic closure of the completion.
Cauchy's bound gives bounded sequences of polynomial roots, and convergence
along the ultrafilter turns density of the value group into surjectivity.
-/

section

open Filter
open scoped NNReal

namespace OAI.Analysis.Nonarchimedean

universe u

/-! ## Realization of a real-valued valuation -/

theorem exists_normedField_of_valuation {R : Type u} [CommRing R] (v : Valuation R ℝ≥0) :
    ∃ (F : Type u) (_ : NormedField F) (_ : IsUltrametricDist F) (f : R →+* F),
      (∀ x, ‖f x‖ = v x) ∧ ∀ z : F, ∃ a b : R, z = f a / f b := by
  let Q := R ⧸ v.supp
  let w := v.onQuot le_rfl
  have h : nonZeroDivisors Q ≤ w.supp.primeCompl := by
    intro x hx
    change x ∉ w.supp
    rw [v.supp_quot_supp]
    exact nonZeroDivisors.ne_zero hx
  let F := FractionRing Q
  let t := w.extendToLocalization h F
  let A : AbsoluteValue F ℝ := {
    toFun x := t x
    map_mul' _ _ := by rw [map_mul]; rfl
    nonneg' _ := NNReal.coe_nonneg _
    eq_zero' _ := NNReal.coe_eq_zero.trans t.zero_iff
  , add_le' x y := by
      exact_mod_cast (t.map_add x y).trans (max_le (by simp) (by simp)) }
  let := A.toNormedField
  refine ⟨F, inferInstance, ?_, (algebraMap Q F).comp (Ideal.Quotient.mk _), ?_, ?_⟩
  · exact IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_nnnorm t.map_add
  · intro x
    change (t (algebraMap Q F (Ideal.Quotient.mk _ x)) : ℝ) = _
    rw [w.extendToLocalization_apply_map_apply]
    rfl
  · intro z
    obtain ⟨⟨a⟩, ⟨b⟩, -, hz⟩ := IsFractionRing.div_surjective Q z
    exact ⟨a, b, hz.symm⟩

open UniformSpace

/-- Embedding into an algebraically closed spherically complete field with all radii. -/
theorem exists_sphericallyComplete_isAlgClosed (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] :
    ∃ (F : Type u) (_ : NontriviallyNormedField F) (_ : IsUltrametricDist F)
      (_ : NormedAlgebra K F), SphericallyComplete F ∧ IsAlgClosed F ∧ AllRadii F := by
  obtain ⟨c, hc⟩ : ∃ c : K, 1 < ‖c‖ := NontriviallyNormedField.non_trivial
  let L := Completion K
  have hc' : 1 < ‖algebraMap K L c‖ := by rw [norm_algebraMap']; exact hc
  let : NontriviallyNormedField L :=
    { (inferInstance : NormedField L) with non_trivial := ⟨_, hc'⟩ }
  have : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra K
  let M := AlgebraicClosure L
  let := spectralNorm.nontriviallyNormedField L M
  let := spectralNorm.normedAlgebra L M
  have : IsUltrametricDist M := IsUltrametricDist.of_normedAlgebra L
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  let F := Ultraproduct U (fun _ => M)
  let g :ContractiveHom K F := (Ultraproduct.diagonal U M).comp
    ((ContractiveHom.algebraMap L M).comp (ContractiveHom.algebraMap K L))
  let : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with non_trivial := ⟨g c, by rwa [g.norm_map]⟩ }
  exact ⟨F, inferInstance, inferInstance, g.toNormedAlgebra,
    Ultraproduct.sphericallyComplete_of_tendsto _ (tendsto_id'.mpr hU),
    Ultraproduct.isAlgClosed, Ultraproduct.allRadii_of_isAlgClosed hU⟩

end OAI.Analysis.Nonarchimedean
end
-- <<< OAI.Analysis.Nonarchimedean.FieldExtensions


-- >>> OAI.Analysis.Nonarchimedean.BerkovichSpectrum.Basic
section
/-!
# The Berkovich spectrum

A point of the spectrum is a multiplicative seminorm bounded by the ambient norm.
Pointwise evaluation embeds the spectrum as a compact Hausdorff subspace of
`R → ℝ≥0`. Each point has a normed residue field through which all its
realizations by contractive homomorphisms factor.
-/

noncomputable section

open Filter
open scoped Topology NNReal

namespace OAI.Analysis.Nonarchimedean

universe u

section BerkovichSpectrum

variable (R : Type u) [SeminormedCommRing R]

/-- The Berkovich spectrum of a nonarchimedean seminormed ring. -/
structure BerkovichSpectrum where
  val : Valuation R ℝ≥0
  apply_le_nnnorm : ∀ x, val x ≤ ‖x‖₊

namespace BerkovichSpectrum

variable {R}

instance : TopologicalSpace (BerkovichSpectrum R) :=
  .induced (fun v ↦ (v.val : R → ℝ≥0)) inferInstance

theorem isEmbedding_eval : Topology.IsEmbedding (fun v : BerkovichSpectrum R ↦ (v.val : R → ℝ≥0)) where
  eq_induced := rfl
  injective := by
    rintro ⟨v, _⟩ ⟨w, _⟩ h
    cases DFunLike.coe_injective h
    rfl

theorem continuous_iff {X : Type*} [TopologicalSpace X] (f : X → BerkovichSpectrum R) :
    Continuous f ↔ ∀ x, Continuous fun a ↦ (f a).val x :=
  isEmbedding_eval.continuous_iff.trans continuous_pi_iff

theorem continuous_eval (x : R) : Continuous (fun v : BerkovichSpectrum R ↦ v.val x) :=
  (continuous_iff id).mp continuous_id x

instance : T2Space (BerkovichSpectrum R) := isEmbedding_eval.t2Space

instance : CompactSpace (BerkovichSpectrum R) where
  isCompact_univ := isCompact_iff_ultrafilter_le_nhds.mpr fun U _ ↦ by
    have h (x : R) :
        ∃ r ∈ Set.Icc 0 ‖x‖₊, Tendsto (fun v ↦ v.val x) (U : Filter (BerkovichSpectrum R)) (𝓝 r) :=
      isCompact_Icc.ultrafilter_le_nhds' (U.map fun (v : BerkovichSpectrum R) ↦ v.val x)
        (show ∀ᶠ v in (U : Filter (BerkovichSpectrum R)), v.val x ∈ Set.Icc 0 ‖x‖₊ from
          Eventually.of_forall fun v ↦ ⟨zero_le, v.apply_le_nnnorm x⟩)
    choose w hw ht using h
    refine ⟨⟨{
      toFun := w
      map_zero' := tendsto_nhds_unique (ht 0) (by simp)
      map_one' := tendsto_nhds_unique (ht 1) (by simp)
      map_mul' x y := tendsto_nhds_unique (ht _) (by simp_rw [map_mul]; exact (ht x).mul (ht y))
      map_add_le_max' x y :=
        le_of_tendsto_of_tendsto' (ht _) ((ht x).max (ht y)) (fun v ↦ v.val.map_add _ _) },
      fun x ↦ (hw x).2⟩, Set.mem_univ _, tendsto_id'.mp ?_⟩
    exact isEmbedding_eval.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr ht)

end BerkovichSpectrum

end BerkovichSpectrum

namespace BerkovichSpectrum

section Fraction

variable {R K L : Type*} [CommRing R] [NormedField K] [NormedField L]

private theorem exists_fractionRing_lift (f : R →+* K) (g : R →+* L)
    (h : ∀ x, ‖g x‖ = ‖f x‖) (frac : ∀ z, ∃ a b, z = f a / f b) :
    ∃ k :ContractiveHom K L, ∀ x, k (f x) = g x := by
  let s := f.rangeRestrict
  have hs := f.rangeRestrict_surjective
  have : IsFractionRing f.range K := .of_field _ _ (fun z => by
    obtain ⟨a, b, e⟩ := frac z; exact ⟨s a, s b, e⟩)
  let t := s.liftOfSurjective hs ⟨g, fun x hx => by
    replace hx : f x = 0 := congrArg Subtype.val (RingHom.mem_ker.mp hx)
    rw [RingHom.mem_ker, ← norm_eq_zero, h, hx, norm_zero]⟩
  have ht (x) : t (s x) = g x := RingHom.liftOfSurjective_comp_apply ..
  have inj : Function.Injective t := (injective_iff_map_eq_zero t).mpr (fun x hx => by
    obtain ⟨x, rfl⟩ := hs x
    rw [ht, ← norm_eq_zero, h, norm_eq_zero] at hx
    exact Subtype.ext hx)
  let k : K →+* L := IsFractionRing.lift inj
  have hk (x) : k (f x) = g x :=
    (IsFractionRing.lift_algebraMap inj (s x)).trans (ht x)
  refine ⟨⟨k, ?_⟩, hk⟩
  intro z
  obtain ⟨a, b, rfl⟩ := frac z
  rw [map_div₀, hk, hk, norm_div, norm_div, h, h]

end Fraction

variable {R : Type u} [SeminormedCommRing R]

/-- A point is realized in the fraction field of the quotient by its kernel.
Every realization in a normed field factors through this one. -/
theorem exists_residueField (v : BerkovichSpectrum R) :
    ∃ (K : Type u) (_ : NormedField K) (_ : IsUltrametricDist K)
      (f :ContractiveHom R K), (∀ x, ‖f x‖₊ = v.val x) ∧
      ∀ (L : Type u) [NormedField L] (g :ContractiveHom R L),
        (∀ x, ‖g x‖₊ = v.val x) → ∃ k :ContractiveHom K L, k.comp f = g := by
  obtain ⟨K, _, _, f, hf, frac⟩ := exists_normedField_of_valuation v.val
  refine ⟨_, _, inferInstance,
    ⟨f, fun x => (hf x).le.trans (NNReal.coe_le_coe.mpr (v.apply_le_nnnorm x))⟩,
    fun x => NNReal.eq (hf x), ?_⟩
  intro L _ g hg
  obtain ⟨k, hk⟩ := exists_fractionRing_lift f g.toRingHom (fun x => (hf x).symm ▸
    congrArg NNReal.toReal (hg x)) frac
  exact ⟨k, ContractiveHom.ext hk⟩

end BerkovichSpectrum

end OAI.Analysis.Nonarchimedean
end
-- <<< OAI.Analysis.Nonarchimedean.BerkovichSpectrum.Basic


-- >>> OAI.Analysis.Nonarchimedean.BerkovichSpectrum.SpectralRadius
section
/-!
# Points of the Berkovich spectrum

A nonzero nonarchimedean seminormed ring with unit norm one admits a bounded
map to a nonarchimedean field. Moreover the map may be chosen to witness the
spectral radius of any one element.

We use smoothing (taking spectral radius) followed by
`seminormFromConst` to make finitely many elements multiplicative, then take a limit.
-/

open Filter
open scoped NNReal Topology

namespace OAI.Analysis.Nonarchimedean.BerkovichSpectrum
universe u

section Smoothing

variable {R : Type*} [CommRing R]

/-- A normalized nonarchimedean seminorm multiplicative on powers. -/
structure IsPowerMultiplicativeSeminorm (f : RingSeminorm R) : Prop where
  one : f 1 = 1
  nonarchimedean : IsNonarchimedean f
  powMul : IsPowMul f

def MultiplicativeAt (f : RingSeminorm R) (x : R) : Prop :=
  ∀ y, f (x * y) = f x * f y

variable {f : RingSeminorm R}

lemma exists_multiplicativeAt (hf : IsPowerMultiplicativeSeminorm f) (c : R) :
    ∃ g : RingSeminorm R, IsPowerMultiplicativeSeminorm g ∧ (∀ x, g x ≤ f x) ∧
      g c = f c ∧ MultiplicativeAt g c ∧
      ∀ x, MultiplicativeAt f x → g x = f x ∧ MultiplicativeAt g x := by
  by_cases hc : f c = 0
  · refine ⟨f, hf, fun _ ↦ le_rfl, rfl, fun y ↦ (map_mul_le_mul f c y).antisymm ?_,
      fun _ h ↦ ⟨rfl, h⟩⟩
    rw [hc, zero_mul]
    exact apply_nonneg f _
  have p := hf.powMul
  exact ⟨seminormFromConst hc p, ⟨seminormFromConst_one hc p,
      seminormFromConst_isNonarchimedean hc p hf.nonarchimedean,
      seminormFromConst_isPowMul hc p⟩, seminormFromConst_le_seminorm hc p,
    seminormFromConst_apply_c hc p, seminormFromConst_const_mul hc p,
    fun _ hx ↦ ⟨seminormFromConst_apply_of_isMul hc p hx,
      seminormFromConst_isMul_of_isMul hc p hx⟩⟩

lemma exists_multiplicativeAt_finset (hf : IsPowerMultiplicativeSeminorm f) (a : R) (s : Finset R) :
    ∃ g : RingSeminorm R, IsPowerMultiplicativeSeminorm g ∧ (∀ x, g x ≤ f x) ∧
      g a = f a ∧ MultiplicativeAt g a ∧
      ∀ x ∈ s, MultiplicativeAt g x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨g, hg, h, ha, hm, -⟩ := exists_multiplicativeAt hf a
    exact ⟨g, hg, h, ha, hm, by simp⟩
  | @insert c s _ ih =>
    obtain ⟨g, hg, h, ha, hm, hms⟩ := ih
    obtain ⟨g', hg', h', -, hc, hp⟩ := exists_multiplicativeAt hg c
    refine ⟨g', hg', fun x ↦ (h' x).trans (h x), (hp a hm).1.trans ha, (hp a hm).2, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact hc
    · exact (hp x (hms x hxs)).2

lemma exists_valuation (hf : IsPowerMultiplicativeSeminorm f) (a : R) :
    ∃ v : Valuation R ℝ≥0, (∀ x, (v x : ℝ) ≤ f x) ∧ (v a : ℝ) = f a := by
  choose g hg hle ha _ hm using exists_multiplicativeAt_finset hf a
  classical
  let U := Ultrafilter.of (atTop : Filter (Finset R))
  have hU : (U : Filter (Finset R)) ≤ atTop := Ultrafilter.of_le atTop
  have hex (x : R) :
      ∃ r ∈ Set.Icc 0 (f x), Tendsto (fun s ↦ g s x) (U : Filter (Finset R)) (𝓝 r) :=
    isCompact_Icc.ultrafilter_le_nhds' (U.map (fun s ↦ g s x))
      (show ∀ᶠ s in (U : Filter (Finset R)), g s x ∈ Set.Icc 0 (f x) from
        Eventually.of_forall fun s ↦ ⟨apply_nonneg (g s) x, hle s x⟩)
  choose v hv ht using hex
  refine ⟨{
    toFun x := ⟨v x, (hv x).1⟩
    map_zero' := NNReal.eq (tendsto_nhds_unique (ht 0) (by simp))
    map_one' := NNReal.eq (tendsto_nhds_unique (ht 1) (by simp [fun s ↦ (hg s).one]))
    map_mul' := ?_
    map_add_le_max' := ?_ }, fun x ↦ (hv x).2, tendsto_nhds_unique (ht a) (by simp [ha])⟩
  · intro x y
    apply NNReal.eq
    exact tendsto_nhds_unique_of_eventuallyEq (ht _) ((ht x).mul (ht y))
      (((eventually_finset_mem_atTop x).filter_mono hU).mono fun s hs ↦ hm s x hs y)
  · intro x y
    apply NNReal.coe_le_coe.mp
    change v (x + y) ≤ max (v x) (v y)
    exact le_of_tendsto_of_tendsto' (ht _) ((ht x).max (ht y)) (fun s ↦ (hg s).nonarchimedean _ _)

end Smoothing

/-- A contractive homomorphism to an ultrametric field realizes the spectral
radius of a prescribed element as its image norm. -/
theorem exists_hom_attaining_spectralRadius {R : Type u} [SeminormedCommRing R]
    [IsUltrametricDist R] [NormOneClass R] (a : R) :
    ∃ (F : Type u) (_ : NormedField F) (_ : IsUltrametricDist F) (f : R →+* F),
      (∀ x, ‖f x‖ ≤ ‖x‖) ∧ ‖f a‖ = ⨅ n : ℕ+, ‖a ^ (n : ℕ)‖ ^ (1 / (n : ℝ)) := by
  let μ := normRingSeminorm R
  have hu : μ 1 = 1 := norm_one
  have ha : IsNonarchimedean μ := IsUltrametricDist.isNonarchimedean_norm
  have hone : smoothingFun μ 1 = 1 :=
    (smoothingFun_of_powMul μ hu.le (x := 1) (by simp [hu])).trans hu
  have hg : IsPowerMultiplicativeSeminorm (smoothingSeminorm μ hu.le ha) :=
    ⟨hone, isNonarchimedean_smoothingFun μ hu.le ha, isPowMul_smoothingFun μ hu.le⟩
  obtain ⟨v, hv, hva⟩ := exists_valuation hg a
  obtain ⟨F, _, _, f, hf, -⟩ := exists_normedField_of_valuation v
  exact ⟨F, inferInstance, inferInstance, f,
    fun x ↦ (hf x).trans_le ((hv x).trans (smoothingFun_le_self _ _)), (hf a).trans hva⟩

theorem exists_contractive_hom (R : Type u) [SeminormedCommRing R]
    [IsUltrametricDist R] [NormOneClass R] :
    ∃ (F : Type u) (_ : NormedField F) (_ : IsUltrametricDist F) (f : R →+* F),
      ∀ x, ‖f x‖ ≤ ‖x‖ := by
  obtain ⟨F, _, _, f, hf, -⟩ := exists_hom_attaining_spectralRadius (1 : R)
  exact ⟨F, inferInstance, inferInstance, f, hf⟩

variable {R : Type u} [SeminormedCommRing R]

variable [IsUltrametricDist R]

/-- Every spectral radius is attained at a point of the Berkovich spectrum. -/
theorem exists_point_attaining_spectralRadius [NormOneClass R] (a : R) :
    ∃ v : BerkovichSpectrum R, (v.val a : ℝ) =
      ⨅ n : ℕ+, ‖a ^ (n : ℕ)‖ ^ (1 / (n : ℝ)) := by
  obtain ⟨F, _, _, f, hf, ha⟩ := exists_hom_attaining_spectralRadius a
  refine ⟨⟨{
    toFun := fun x ↦ ‖f x‖₊
    map_zero' := by simp
    map_one' := by simp
    map_mul' _ _ := by simp
    map_add_le_max' x y := by
      change ‖f (x + y)‖₊ ≤ max _ _
      rw [map_add]
      exact IsUltrametricDist.nnnorm_add_le_max _ _ },
    fun x ↦ NNReal.coe_le_coe.mp (hf x)⟩, ha⟩

/-- An element strictly smaller than one at every point is topologically nilpotent. -/
theorem tendsto_pow_of_eval_lt_one (hn : ‖(1 : R)‖ ≤ 1) {a : R}
    (ha : ∀ v : BerkovichSpectrum R, v.val a < 1) :
    Tendsto (fun n : ℕ ↦ a ^ n) atTop (𝓝 0) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ+, ‖a ^ (m : ℕ)‖ < 1 := by
    rcases lt_or_eq_of_le hn with h | h
    · refine ⟨1, ?_⟩
      rw [PNat.one_coe, pow_one]
      by_contra! h'
      exact lt_irrefl ‖a‖ (calc
        ‖a‖ = ‖(1 : R) * a‖ := by simp
        _ ≤ _ := norm_mul_le _ _
        _ < ‖a‖ := mul_lt_of_lt_one_left (by linarith) h)

    let : NormOneClass R := ⟨h⟩
    obtain ⟨v, hv⟩ := exists_point_attaining_spectralRadius a
    by_contra! bad
    refine (NNReal.coe_lt_coe.mpr (ha v)).not_ge ?_
    rw [hv, NNReal.coe_one]
    exact le_ciInf fun m ↦ Real.one_le_rpow (bad m) (by positivity)
  have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hm).comp
    (Nat.tendsto_div_const_atTop m.ne_zero)
  let C := ∑ i ∈ Finset.range (m : ℕ), ‖a ^ i‖
  have hh := (tendsto_zero_iff_norm_tendsto_zero.mp h).mul_const C
  rw [zero_mul] at hh
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ ↦ norm_nonneg _)
      fun n ↦ ?_)
  change ‖a ^ n‖ ≤ ‖(a ^ (m : ℕ)) ^ (n / m)‖ * C
  nth_rw 1 [← Nat.div_add_mod n m]
  rw [pow_add, pow_mul]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact Finset.single_le_sum (f := fun i ↦ ‖a ^ i‖) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_range.mpr (Nat.mod_lt n m.pos))

end OAI.Analysis.Nonarchimedean.BerkovichSpectrum
end
-- <<< OAI.Analysis.Nonarchimedean.BerkovichSpectrum.SpectralRadius


-- >>> OAI.Analysis.Nonarchimedean.Amalgamation
section
/-!
# Amalgamation of ultrametric field extensions

On the tensor product of two extensions the projective norm agrees with
the field norms on each factor. A point of the Berkovich spectrum yields
a contraction into a normed field. Its restrictions to both factors are
isometries and agree on the base.
-/

namespace OAI.Analysis.Nonarchimedean

open scoped Tensor TensorProduct
open UniformSpace

universe u v w

/-- Two ultrametric field extensions embed isometrically in a common extension. -/
theorem exists_common_extension (K : Type u) (L : Type v) (M : Type w)
    [NormedField K] [NormedField L] [NormedField M]
    [NormedAlgebra K L] [NormedAlgebra K M]
    [IsUltrametricDist L] [IsUltrametricDist M] :
    ∃ (F : Type (max v w)) (_ : NormedField F) (_ : IsUltrametricDist F)
      (_ : CompleteSpace F)
      (_ : NormedAlgebra K F) (_ : NormedAlgebra L F) (_ : NormedAlgebra M F),
      IsScalarTower K L F ∧ IsScalarTower K M F := by
  obtain ⟨E, _, _, g, hg⟩ := BerkovichSpectrum.exists_contractive_hom (L ⊗[K] M)
  let F := Completion E
  let f := (algebraMap E F).comp g
  have hf (x) : ‖f x‖ ≤ ‖x‖ := (norm_algebraMap' _ _).trans_le (hg x)
  let i : L →ₐ[K] L ⊗[K] M := Algebra.TensorProduct.includeLeft
  let j : M →ₐ[K] L ⊗[K] M := Algebra.TensorProduct.includeRight
  let := ContractiveHom.toNormedAlgebra ⟨f.comp i.toRingHom,
    fun x ↦ (hf (x ⊗ₜ[K] (1 : M))).trans (by simp [Tensor.norm_tmul])⟩
  let := ContractiveHom.toNormedAlgebra ⟨f.comp j.toRingHom,
    fun x ↦ (hf ((1 : L) ⊗ₜ[K] x)).trans (by simp [Tensor.norm_tmul])⟩
  let := ContractiveHom.toNormedAlgebra ⟨f.comp (algebraMap K _),
    fun x ↦ (hf (algebraMap K _ x)).trans (by simp [Tensor.norm_tmul])⟩
  refine ⟨F, inferInstance, IsUltrametricDist.of_normedAlgebra E, inferInstance,
    inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · exact IsScalarTower.of_algebraMap_eq fun x ↦ congrArg f (i.commutes x).symm
  · exact IsScalarTower.of_algebraMap_eq fun x ↦ congrArg f (j.commutes x).symm

end OAI.Analysis.Nonarchimedean
end
-- <<< OAI.Analysis.Nonarchimedean.Amalgamation

