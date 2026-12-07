/-
Copyright (c) 2026 Goldbach proof teams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Restoring the Fourier bookkeeping lemmas

Companion to `FoundationLemmasRestored.lean`. The catalogue registers three more
`foundation`/`fourier` lemmas whose sources were lost with the legacy namespace:
`L-goldbach-character-orthogonal`, `L-goldbach-harmonic-integral` and
`L-goldbach-phase-variation`. This file restores the two that only need the additive character
`E x = exp (2 π i x)`.

The remaining one, `L-goldbach-harmonic-integral`, asks for `∫₀¹ E (m t) dt`, which needs the
interval-integral API together with the derivative of `t ↦ E (m t)`; it is left for a follow-up.
-/
import Mathlib

namespace GoldbachResearch.Foundation

/-- The additive character `x ↦ exp (2 π i x)` used by the Fourier routes. -/
private noncomputable def E (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

private lemma E_add (s t : ℝ) : E (s + t) = E s * E t := by
  unfold E
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma E_nat_mul (x : ℝ) (n : ℕ) : E ((n : ℝ) * x) = E x ^ n := by
  induction n with
  | zero => simp [E, Complex.exp_zero]
  | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, E_add, ih, pow_succ]

private lemma E_one : E 1 = 1 := by
  unfold E
  have h : (((2 * Real.pi * 1 : ℝ) : ℂ) * Complex.I) = 2 * (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_two_pi_mul_I

private lemma norm_E (x : ℝ) : ‖E x‖ = 1 := by
  unfold E
  rw [Complex.norm_exp]
  simp

/-- **`L-goldbach-phase-variation`**: the total variation of the character along an arithmetic
progression is at most `2π N |b|`. -/
theorem phase_variation :
    (let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
     ∀ (N : ℕ) (b : ℝ),
       Finset.sum (Finset.range N) (fun k => ‖E (((k : ℝ) + 1) * b) - E ((k : ℝ) * b)‖) ≤
         2 * Real.pi * (N : ℝ) * |b|) := by
  dsimp only
  change ∀ (N : ℕ) (b : ℝ),
    Finset.sum (Finset.range N) (fun k => ‖E (((k : ℝ) + 1) * b) - E ((k : ℝ) * b)‖) ≤
      2 * Real.pi * (N : ℝ) * |b|
  intro N b
  have hstep : ∀ k : ℕ, ‖E (((k : ℝ) + 1) * b) - E ((k : ℝ) * b)‖ ≤ 2 * Real.pi * |b| := by
    intro k
    have harg : ((k : ℝ) + 1) * b = (k : ℝ) * b + b := by ring
    have hdiff : E (((k : ℝ) + 1) * b) - E ((k : ℝ) * b) = E ((k : ℝ) * b) * (E b - 1) := by
      rw [harg, E_add]
      ring
    rw [hdiff, norm_mul, norm_E, one_mul]
    have hb : E b = Complex.exp ((Complex.I : ℂ) * ((2 * Real.pi * b : ℝ) : ℂ)) := by
      unfold E
      rw [show (((2 * Real.pi * b : ℝ) : ℂ) * Complex.I)
            = (Complex.I : ℂ) * ((2 * Real.pi * b : ℝ) : ℂ) by ring]
    rw [hb]
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * b)
    have habs : ‖(2 * Real.pi * b : ℝ)‖ = 2 * Real.pi * |b| := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rwa [habs] at h
  calc Finset.sum (Finset.range N) (fun k => ‖E (((k : ℝ) + 1) * b) - E ((k : ℝ) * b)‖)
      ≤ Finset.sum (Finset.range N) (fun _ => 2 * Real.pi * |b|) :=
        Finset.sum_le_sum (fun k _ => hstep k)
    _ = 2 * Real.pi * (N : ℝ) * |b| := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- **`L-goldbach-character-orthogonal`**: discrete Fourier orthogonality of the additive
character over the cyclic group of order `M`. -/
theorem character_orthogonal :
    (let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
     let c := fun (M j k : ℕ) => E ((j : ℝ) * (k : ℝ) / (M : ℝ))
     ∀ M k, 0 < M → Finset.sum (Finset.range M) (fun j => c M j k) = if M ∣ k then (M : ℂ) else 0) := by
  dsimp only
  change ∀ M k : ℕ, 0 < M →
    Finset.sum (Finset.range M) (fun j => E ((j : ℝ) * (k : ℝ) / (M : ℝ))) =
      if M ∣ k then (M : ℂ) else 0
  intro M k hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hMne : ((M : ℝ)) ≠ 0 := ne_of_gt hMpos
  set w : ℂ := E ((k : ℝ) / (M : ℝ)) with hw
  have hterm : ∀ j : ℕ, E ((j : ℝ) * (k : ℝ) / (M : ℝ)) = w ^ j := by
    intro j
    rw [show (j : ℝ) * (k : ℝ) / (M : ℝ) = (j : ℝ) * ((k : ℝ) / (M : ℝ)) by ring,
      E_nat_mul, hw]
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  by_cases hdvd : M ∣ k
  · have hd : M ∣ k := hdvd
    obtain ⟨t, ht⟩ := hdvd
    have hkm : (k : ℝ) / (M : ℝ) = (t : ℝ) := by
      rw [ht]
      push_cast
      field_simp
    have hw1 : w = 1 := by
      rw [hw, hkm]
      have := E_nat_mul (1 : ℝ) t
      rw [mul_one] at this
      rw [this, E_one, one_pow]
    have hsum : Finset.sum (Finset.range M) (fun j => w ^ j) = (M : ℂ) := by
      rw [show Finset.sum (Finset.range M) (fun j => w ^ j) =
            Finset.sum (Finset.range M) (fun _ => (1 : ℂ)) by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hw1, one_pow]]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hsum]
    simp [hd]
  · have hwM : w ^ M = 1 := by
      rw [hw, ← E_nat_mul]
      have harg : ((M : ℝ) * ((k : ℝ) / (M : ℝ))) = (k : ℝ) := by
        field_simp
      rw [harg]
      have hk : E ((k : ℝ)) = 1 := by
        have := E_nat_mul (1 : ℝ) k
        rw [mul_one] at this
        rw [this, E_one, one_pow]
      exact hk
    have hwne : w ≠ 1 := by
      intro hone
      have hz : E ((k : ℝ) / (M : ℝ)) = 1 := by
        rw [← hw]
        exact hone
      -- extract the exponential form
      have hexp : Complex.exp (((2 * Real.pi * ((k : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I) = 1 := hz
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
      have him := congrArg Complex.im hn
      simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at him
      have hkM : (k : ℝ) / (M : ℝ) = (n : ℝ) := by
        have h2 : (0:ℝ) < 2 * Real.pi := by positivity
        nlinarith [him]
      have hdiv : (M : ℝ) * (n : ℝ) = (k : ℝ) := by
        rw [eq_comm, ← hkM]
        field_simp
      have hnnonneg : (0 : ℤ) ≤ n := by
        by_contra hneg
        push Not at hneg
        have hlt : (n : ℝ) < 0 := by exact_mod_cast hneg
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hM0 : (0 : ℝ) ≤ (M : ℝ) := le_of_lt hMpos
        nlinarith
      have hn_cast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
        have h : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hnnonneg
        exact_mod_cast h
      have hcast : ((M * n.toNat : ℕ) : ℝ) = (k : ℝ) := by
        push_cast
        rw [hn_cast, hdiv]
      have hk_eq : k = M * n.toNat := by
        exact_mod_cast hcast.symm
      exact hdvd ⟨n.toNat, hk_eq⟩
    have hgeom := geom_sum_eq (x := w) hwne M
    rw [hgeom, hwM, sub_self, zero_div]
    simp [hdvd]

end GoldbachResearch.Foundation
