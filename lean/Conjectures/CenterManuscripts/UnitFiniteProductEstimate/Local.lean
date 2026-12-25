import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
Finite absolute values with the product formula normalization. The argument
for the height bound adapts the method of Matveev/Liouville.lean, by
Javier Cobos del Álamo and the lean-matveev-theorem contributors,
https://github.com/jcobosmeta/lean-matveev-theorem v0.2.0, Apache-2.0.
-/

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real
noncomputable section
variable {K : Type} [Field K] [NumberField K] (v : FinitePlace K)

def normQ := Ideal.absNorm v.maximalIdeal.asIdeal

theorem normQ_gt : 1 < normQ v :=
  NumberField.HeightOneSpectrum.one_lt_absNorm _

theorem logQ_pos : 0 < log (normQ v) :=
  Real.log_pos (by exact_mod_cast normQ_gt v)

def ord (x : K) : ℤ := -WithZero.log (v.maximalIdeal.valuation K x)

theorem place_zpow {x : K} (hx : x ≠ 0) :
    v x = (normQ v : ℝ) ^ (-ord v x) := by
  rw [← FinitePlace.norm_embedding_eq v, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ ((v.maximalIdeal.valuation K).ne_zero_iff.mpr hx),
    ord, neg_neg, normQ]
  push_cast
  rfl

theorem neg_log_eq {x : K} (hx : x ≠ 0) :
    -log (v x) = ord v x * log (normQ v) := by
  rw [place_zpow v hx, Real.log_zpow, Int.cast_neg, neg_mul, neg_neg]

theorem log_le_height {x : K} (hx : x ≠ 0) : log (v x) ≤ logHeight₁ x := by
  have hf : Function.HasFiniteSupport (fun w : FinitePlace K ↦ log⁺ (w x)) := by
    refine (FinitePlace.hasFiniteMulSupport hx).subset ?_
    intro w hw
    change log⁺ (w x) ≠ 0 at hw
    change w x ≠ 1
    exact fun h ↦ hw (by simp [h])
  rw [NumberField.logHeight₁_eq]
  exact (le_max_right _ _).trans ((single_le_finsum v hf fun _ ↦ posLog_nonneg).trans
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg)))

theorem liouville {x : K} (hx : x ≠ 0) : -log (v x) ≤ logHeight₁ x := by
  have h := log_le_height v (inv_ne_zero hx)
  rwa [map_inv₀, log_inv, logHeight₁_inv] at h

theorem torsion_height {z : K} (hz : ∃ k : ℕ, 0 < k ∧ z ^ k = 1) :
    logHeight₁ z = 0 := by
  obtain ⟨k, hk, hkz⟩ := hz
  have h := logHeight₁_pow z k
  rw [hkz, logHeight₁_one] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by positivity)

variable {ι : Type} [Fintype ι] (u : ι → K) (b : ι → ℤ) {z : K}

theorem local_bound (hz : ∃ k : ℕ, 0 < k ∧ z ^ k = 1)
    (hy : 1 - z * ∏ i, u i ^ b i ≠ 0) :
    -log (v (1 - z * ∏ i, u i ^ b i)) ≤
    Module.finrank ℚ K * log 2 + ∑ i, |(b i : ℝ)| * logHeight₁ (u i) := by
  refine (liouville v hy).trans ((logHeight₁_sub_le _ _).trans ?_)
  rw [NumberField.totalWeight_eq_finrank, logHeight₁_one, add_zero]
  refine add_le_add le_rfl ((logHeight₁_mul_le _ _).trans ?_)
  rw [torsion_height hz, zero_add]
  refine (logHeight₁_prod_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp [logHeight₁_zpow]

theorem local_bound_uniform (hz : ∃ k : ℕ, 0 < k ∧ z ^ k = 1)
    (hy : 1 - z * ∏ i, u i ^ b i ≠ 0) {B : ℝ} (hb : ∀ i, |(b i : ℝ)| ≤ B) :
    -log (v (1 - z * ∏ i, u i ^ b i)) ≤
    Module.finrank ℚ K * log 2 + B * ∑ i, logHeight₁ (u i) := by
  rw [Finset.mul_sum]
  exact (local_bound v u b hz hy).trans (add_le_add le_rfl
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hb i) (zero_le_logHeight₁ _)))

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate
