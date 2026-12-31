
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring


/-!
# Local zeta functions from shell coefficients

The coordinate here is `t = χ(π) u`. A test function has shell coefficients zero
at the negative end and constant at the positive end. Removing that constant
on the half-line gives a finite Laurent sum. We prove it gives the original
bilateral series in its convergence region and continue it meromorphically.
The two shell transformations act by reflection on finite Laurent coefficients.
-/

noncomputable section

namespace LFInfra.TateFourier.Series

open Filter

/-- The positive tail is zero for ramified characters. -/
def Tail (a : ℤ → ℂ) (v : ℂ) : Prop :=
  (∃ L : ℤ, ∀ k < L, a k = 0) ∧ ∃ U : ℤ, ∀ k ≥ U, a k = v

/-- Remove the half-line contributing the Euler factor. -/
def cut (a : ℤ → ℂ) (v : ℂ) (k : ℤ) : ℂ :=
  a k - if 0 ≤ k then v else 0

/-- Rational continuation. Identities evaluated pointwise exclude genuine poles. -/
def Z (a : ℤ → ℂ) (t : ℂ) : ℂ :=
  (∑' k : ℤ, t ^ k * cut a (limUnder atTop a) k) + limUnder atTop a / (1 - t)

variable {a b : ℤ → ℂ} {v w t Q G : ℂ} {c : ℤ}

theorem Tail.limit (ha : Tail a v) : limUnder atTop a = v := by
  obtain ⟨U, hU⟩ := ha.2
  exact (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨U, fun k hk => (hU k hk).symm⟩)).limUnder_eq

theorem Tail.cut_tail (ha : Tail a v) : Tail (cut a v) 0 := by
  obtain ⟨⟨L, hL⟩, ⟨U, hU⟩⟩ := ha
  constructor
  · refine ⟨min L 0, fun k hk => ?_⟩
    rw [lt_min_iff] at hk
    simp [cut, hL k hk.1, not_le.mpr hk.2]
  · refine ⟨max U 0, fun k hk => ?_⟩
    have hk := max_le_iff.mp hk
    simp [cut, hU k hk.1, hk.2]

theorem Tail.bounded (ha : Tail a 0) : ∃ s : Finset ℤ, ∀ k ∉ s, a k = 0 := by
  obtain ⟨⟨L, hL⟩, ⟨U, hU⟩⟩ := ha
  refine ⟨Finset.Icc L U, fun k hk => ?_⟩
  rw [Finset.mem_Icc] at hk
  by_cases h : k < L
  · exact hL k h
  · exact hU k (by omega)

theorem Tail.expansion (ha : Tail a v) (t : ℂ) :
    Z a t = (∑' k : ℤ, t ^ k * cut a v k) + v / (1 - t) := by
  rw [Z, ha.limit]

/-- A finite Laurent sum plus one possible geometric tail, uniformly in t. -/
theorem Tail.rational (ha : Tail a v) :
    ∃ s : Finset ℤ, ∀ t : ℂ, Z a t = (∑ k ∈ s, t ^ k * cut a v k) + v / (1 - t) := by
  obtain ⟨s, hs⟩ := ha.cut_tail.bounded
  refine ⟨s, fun t => ?_⟩
  rw [ha.expansion]
  congr 1
  exact (hasSum_sum_of_ne_finset_zero (fun k hk => by rw [hs k hk, mul_zero])).tsum_eq

/-- Ramified zeta functions are Laurent polynomials, including at t = 1. -/
theorem laurent (ha : Tail a 0) :
    ∃ s : Finset ℤ, ∀ t : ℂ, Z a t = ∑ k ∈ s, t ^ k * a k := by
  obtain ⟨s, hs⟩ := ha.rational
  exact ⟨s, fun t => by simpa [cut] using hs t⟩

/-- The same finite Laurent expression works in the original variable u. -/
theorem Tail.meromorphic_mul (ha : Tail a v) (α : ℂ) : Meromorphic (fun u => Z a (α * u)) := by
  obtain ⟨s, hs⟩ := ha.rational
  intro x
  simp_rw [hs]
  have hm := (MeromorphicAt.const α x).fun_mul (MeromorphicAt.id x)
  exact MeromorphicAt.fun_add
    (MeromorphicAt.fun_sum (G := fun k u => (α * u) ^ k * cut a v k)
      (fun k _ => (hm.fun_zpow k).fun_mul (.const _ x)))
    ((MeromorphicAt.const v x).fun_div ((MeromorphicAt.const 1 x).fun_sub hm))

theorem Tail.meromorphic (ha : Tail a v) : Meromorphic (Z a) := by
  simpa using ha.meromorphic_mul 1

theorem hasSum_finite (ha : Tail a 0) (t : ℂ) :
    HasSum (fun k => t ^ k * a k) (Z a t) := by
  obtain ⟨s, hs⟩ := ha.bounded
  have h : HasSum (fun k => t ^ k * a k) (∑ k ∈ s, t ^ k * a k) :=
    hasSum_sum_of_ne_finset_zero (fun k hk => by rw [hs k hk, mul_zero])
  simpa [ha.expansion, cut, h.tsum_eq] using h

theorem hasSum_step (v : ℂ) (h : ‖t‖ < 1) :
    HasSum (fun k : ℤ => t ^ k * (if 0 ≤ k then v else 0)) (v / (1 - t)) := by
  have h₁ := (hasSum_geometric_of_norm_lt_one h).mul_left v
  have h₂ : HasSum (fun _ : ℕ => (0 : ℂ)) 0 := hasSum_zero
  rw [div_eq_mul_inv, ← add_zero (v * _)]
  refine (h₁.int_rec h₂).congr_fun ?_
  rintro (k | k)
  · simp [Int.ofNat_eq_natCast, mul_comm]
  · simp [not_le.mpr (Int.negSucc_lt_zero k)]

/-- Equality to the shell integral on its disk of convergence. -/
theorem Tail.hasSum_disk (ha : Tail a v) (h : ‖t‖ < 1) :
    HasSum (fun k => t ^ k * a k) (Z a t) := by
  have hf := hasSum_finite ha.cut_tail t
  rw [ha.expansion, hf.tsum_eq]
  refine (hf.add (hasSum_step v h)).congr_fun (fun k => ?_)
  simp [cut, mul_sub]

theorem Z_geometric (t : ℂ) : Z (fun k => if 0 ≤ k then 1 else 0) t = 1 / (1 - t) := by
  have ha : Tail (fun k => if 0 ≤ k then 1 else 0) 1 :=
    ⟨⟨0, fun _ hk => ite_eq_right (not_le.mpr hk)⟩, ⟨0, fun _ hk => ite_eq_left hk⟩⟩
  simp [ha.expansion, cut]

theorem Z_delta (v t : ℂ) : Z (fun k => if k = 0 then v else 0) t = v := by
  have ha : Tail (fun k => if k = 0 then v else 0) 0 :=
    ⟨⟨0, fun _ hk => ite_eq_right (ne_of_lt hk)⟩, ⟨1, fun _ hk => ite_eq_right (by omega)⟩⟩
  refine (hasSum_finite ha t).unique ((hasSum_ite_eq (0 : ℤ) v).congr_fun ?_)
  intro k
  by_cases h : k = 0 <;> simp [h]

open Polynomial

/-- With ramification the only possible denominator is a monomial. The
degree shift is controlled by the lower support cutoff. -/
theorem ramified_polynomial (ha : Tail a 0) (α : ℂ) :
    ∃ d : ℕ, ∃ p : Polynomial ℂ, ∀ u : ℂ, u ≠ 0 → Z a (α * u) = p.eval u / u ^ d := by
  obtain ⟨s, hs⟩ := laurent ha
  obtain ⟨L, hL⟩ := s.finite_toSet.bddBelow
  let d := (-L).toNat
  refine ⟨d, ∑ k ∈ s, C (α ^ k * a k) * X ^ (k + d).toNat, fun u hu => ?_⟩
  rw [eq_div_iff (pow_ne_zero d hu), hs, Finset.sum_mul, eval_finsetSum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : 0 ≤ k + (d : ℤ) := by
    have : L ≤ k := hL hk
    dsimp [d]
    omega
  rw [eval_mul, eval_C, eval_pow, eval_X, ← zpow_natCast u (k + d).toNat, Int.toNat_of_nonneg hk',
    zpow_add₀ hu, zpow_natCast, mul_zpow]
  ring

/-- Polynomial numerator in the original parameter. The reduced denominator
divides the product of a monomial and the inverse Euler factor. -/
theorem Tail.polynomial_mul (ha : Tail a v) (α : ℂ) :
    ∃ d : ℕ, ∃ p : Polynomial ℂ, ∀ u : ℂ, u ≠ 0 → 1 - α * u ≠ 0 →
      Z a (α * u) = p.eval u / (u ^ d * (1 - α * u)) := by
  obtain ⟨d, p, hp⟩ := ramified_polynomial ha.cut_tail α
  refine ⟨d, p * (1 - C α * X) + X ^ d * C v, fun u hu h => ?_⟩
  rw [ha.expansion, (hasSum_finite ha.cut_tail _).tsum_eq, hp u hu]
  simp only [eval_add, eval_mul, eval_sub, eval_one, eval_C, eval_X, eval_pow]
  exact div_add_div _ _ (pow_ne_zero d hu) h

/-- Multiplying by the inverse Euler factor takes the backward difference
on coefficients. Its support is finite, so no annulus is required here. -/
theorem Tail.difference_sum (ha : Tail a v) (ht : t ≠ 0) (hp : 1 - t ≠ 0) :
    HasSum (fun k => t ^ k * (a k - a (k - 1))) ((1 - t) * Z a t) := by
  have h₁ := hasSum_finite ha.cut_tail t
  have h₂ := ((Equiv.subRight (1 : ℤ)).hasSum_iff.mpr h₁).mul_left t
  have h₃ := (h₁.sub h₂).add (hasSum_ite_eq (0 : ℤ) v)
  rw [ha.expansion, h₁.tsum_eq, mul_add, mul_div_cancel₀ _ hp, sub_mul, one_mul]
  refine h₃.congr_fun (fun k => ?_)
  change t ^ k * (a k - a (k - 1)) =
    t ^ k * cut a v k - t * (t ^ (k - 1) * cut a v (k - 1)) + if k = 0 then v else 0
  have hpow : t * t ^ (k - 1) = t ^ k := by
    rw [zpow_sub₀ ht, zpow_one, mul_div_cancel₀ _ ht]
  rw [← mul_assoc t, hpow]
  rcases lt_trichotomy k 0 with h | rfl | h
  · simp [cut, not_le.mpr h, ne_of_lt h, show ¬1 ≤ k by omega, mul_sub]
  · simp [cut]
    ring
  · simp [cut, h.le, show 1 ≤ k by omega, ne_of_gt h, mul_sub]

/-- The dual coordinate exactly cancels the modulus twist on a shell. -/
theorem dual_power (hQ : Q ≠ 0) (t : ℂ) (k : ℤ) :
    (Q⁻¹ * t⁻¹) ^ k * Q ^ k = t ^ (-k) := by
  rw [← mul_zpow, mul_right_comm, inv_mul_cancel₀ hQ, one_mul, inv_zpow, zpow_neg]

/-- Functional equation with both Euler factors removed. -/
theorem normalized (ha : Tail a v) (hb : Tail b w)
    (h : ∀ k : ℤ, b k - b (k - 1) = Q ^ k * (a (-k) - a (-k - 1)))
    (hQ : Q ≠ 0) (ht : t ≠ 0) (hp : 1 - t ≠ 0) (hp' : 1 - Q⁻¹ * t⁻¹ ≠ 0) :
    (1 - Q⁻¹ * t⁻¹) * Z b (Q⁻¹ * t⁻¹) = (1 - t) * Z a t := by
  have ha' := (Equiv.neg ℤ).hasSum_iff.mpr (ha.difference_sum ht hp)
  have hb' := hb.difference_sum (mul_ne_zero (inv_ne_zero hQ) (inv_ne_zero ht)) hp'
  refine hb'.unique (ha'.congr_fun (fun k => ?_))
  rw [h k, ← mul_assoc, dual_power hQ]
  rfl

/-- Functional equation with the unramified gamma factor. -/
theorem unramified (ha : Tail a v) (hb : Tail b w)
    (h : ∀ k : ℤ, b k - b (k - 1) = Q ^ k * (a (-k) - a (-k - 1)))
    (hQ : Q ≠ 0) (ht : t ≠ 0) (hp : 1 - t ≠ 0) (hp' : 1 - Q⁻¹ * t⁻¹ ≠ 0) :
    Z b (Q⁻¹ * t⁻¹) = (1 - t) / (1 - Q⁻¹ * t⁻¹) * Z a t := by
  rw [div_mul_eq_mul_div, eq_div_iff hp', mul_comm]
  exact normalized ha hb h hQ ht hp hp'

/-- Reflection and the conductor shift turn the finite Gauss transform into
the ramified functional equation. `G` is the unnormalized sum for the dual
unit character when the forward zeta integral uses the character itself. -/
theorem ramified (ha : Tail a 0) (hb : Tail b 0)
    (h : ∀ k : ℤ, b k = Q ^ k * G * a (-k - c)) (hQ : Q ≠ 0) (ht : t ≠ 0) :
    Z b (Q⁻¹ * t⁻¹) = G * t ^ c * Z a t := by
  let e := (Equiv.neg ℤ).trans (Equiv.subRight c)
  have ha' := (e.hasSum_iff.mpr (hasSum_finite ha t)).mul_left (G * t ^ c)
  refine (hasSum_finite hb _).unique (ha'.congr_fun (fun k => ?_))
  change (Q⁻¹ * t⁻¹) ^ k * b k = G * t ^ c * (t ^ (-k - c) * a (-k - c))
  rw [h k, ← mul_assoc, ← mul_assoc, dual_power hQ, ← mul_assoc (G * _),
    mul_assoc G, ← zpow_add₀ ht, show c + (-k - c) = -k by omega]
  ring

end LFInfra.TateFourier.Series
