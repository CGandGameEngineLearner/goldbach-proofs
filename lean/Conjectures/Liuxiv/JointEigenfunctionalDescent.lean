import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Detecting a joint generalized eigenspace after a change of level

The linear argument in the verification of (2), §2, p. 6 of Jihao Liu,
*Global Langlands functoriality over function fields*, liuxiv:2612.0205v1.
A functional on the target detects a summand that survives the intertwiner.
The decomposition and nonvanishing of the pairing are inputs.
-/

namespace Liuxiv.JointEigenfunctionalDescent

variable {k V W I : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- A joint generalized eigencondition, allowing a separate exponent for each operator. -/
def JointGeneralized (T : I → Module.End k V) (χ : I → k) (x : V) : Prop :=
  ∀ i, ∃ n : ℕ, 0 < n ∧ ((T i - χ i • 1) ^ n) x = 0

/-- Pairing against a left eigenvector converts a shifted power to a scalar power. -/
theorem pair_shift_pow (T : Module.End k V) (ℓ : V →ₗ[k] k) {a : k}
    (hℓ : ∀ x, ℓ (T x) = a * ℓ x) (c : k) (n : ℕ) (x : V) :
    ℓ (((T - c • 1) ^ n) x) = (a - c) ^ n * ℓ x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, map_sub, hℓ,
      LinearMap.smul_apply, one_apply_eq_self, map_smul, smul_eq_mul, ih,
      ← sub_mul, ← mul_assoc, ← pow_succ']

/-- A single distinguishing operator suffices to annihilate an off-label pairing. -/
theorem pair_eq_zero_of_ne {T : I → Module.End k V} {χ μ : I → k} {x : V}
    (hx : JointGeneralized T χ x) (ℓ : V →ₗ[k] k)
    (hℓ : ∀ i y, ℓ (T i y) = μ i * ℓ y) (hne : χ ≠ μ) : ℓ x = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  obtain ⟨n, _, hn⟩ := hx i
  have h := pair_shift_pow (T i) ℓ (hℓ i) (χ i) n x
  rw [hn, map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hi.symm))

/-- An intertwiner transports the joint generalized eigencondition with the same powers. -/
theorem JointGeneralized.map {T : I → Module.End k V} {S : I → Module.End k W}
    {χ : I → k} {x : V} (hx : JointGeneralized T χ x) (A : V →ₗ[k] W)
    (hA : ∀ i y, A (T i y) = S i (A y)) : JointGeneralized S χ (A x) := by
  intro i
  obtain ⟨n, hn, hz⟩ := hx i
  refine ⟨n, hn, ?_⟩
  have hp (m : ℕ) : ((S i - χ i • 1) ^ m) (A x) = A (((T i - χ i • 1) ^ m) x) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ' (T i - _), mul_apply_eq_comp, mul_apply_eq_comp, ih,
        LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        one_apply_eq_self, one_apply_eq_self, map_sub, hA, map_smul]
  rw [hp, hz, map_zero]

/-- A nonzero pairing on the sum detects a summand of the prescribed label after
changing level. Several summands may have the same label. -/
theorem exists_surviving_summand {J : Type*} {T : I → Module.End k V}
    {S : I → Module.End k W} (A : V →ₗ[k] W) (hA : ∀ i y, A (T i y) = S i (A y))
    {μ : I → k} (ℓ : W →ₗ[k] k) (hℓ : ∀ i y, ℓ (S i y) = μ i * ℓ y)
    (s : Finset J) (χ : J → I → k) (x : J → V)
    (hx : ∀ j ∈ s, JointGeneralized T (χ j) (x j))
    (h : ℓ (A (∑ j ∈ s, x j)) ≠ 0) :
    ∃ j ∈ s, χ j = μ ∧ ℓ (A (x j)) ≠ 0 ∧ A (x j) ≠ 0 ∧ JointGeneralized S μ (A (x j)) := by
  rw [map_sum, map_sum] at h
  obtain ⟨j, hj, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hm := (hx j hj).map A hA
  have heq : χ j = μ := by
    by_contra he
    exact hn (pair_eq_zero_of_ne hm ℓ hℓ he)
  exact ⟨j, hj, heq, hn, fun hz => hn (by rw [hz, map_zero]), heq ▸ hm⟩

end Liuxiv.JointEigenfunctionalDescent
