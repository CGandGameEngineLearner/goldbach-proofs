import Mathlib
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D41

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenTwoDivisionNorms.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

namespace MazurTorsion.XOneEighteenTwoDivisionArithmetic

noncomputable section

private theorem tau_pow_four : Q.tau ^ 4 = 3 * Q.tau ^ 2 + Q.tau := by
  calc
    Q.tau ^ 4 = Q.tau * Q.tau ^ 3 := by ring
    _ = Q.tau * (3 * Q.tau + 1) := by rw [Q.tau_cubic]
    _ = 3 * Q.tau ^ 2 + Q.tau := by ring

private theorem tau_pow_five :
    Q.tau ^ 5 = Q.tau ^ 2 + 9 * Q.tau + 3 := by
  calc
    Q.tau ^ 5 = Q.tau * Q.tau ^ 4 := by ring
    _ = Q.tau * (3 * Q.tau ^ 2 + Q.tau) := by rw [tau_pow_four]
    _ = 3 * Q.tau ^ 3 + Q.tau ^ 2 := by ring
    _ = Q.tau ^ 2 + 9 * Q.tau + 3 := by rw [Q.tau_cubic]; ring

private theorem tau_pow_six :
    Q.tau ^ 6 = 9 * Q.tau ^ 2 + 6 * Q.tau + 1 := by
  calc
    Q.tau ^ 6 = (Q.tau ^ 3) ^ 2 := by ring
    _ = (3 * Q.tau + 1) ^ 2 := by rw [Q.tau_cubic]
    _ = 9 * Q.tau ^ 2 + 6 * Q.tau + 1 := by ring

theorem norm_alpha : Algebra.norm Q.K alpha = 2 := by
  rw [alpha, norm_quadraticElement]
  field_simp
  ring_nf
  simp only [tau_pow_six, tau_pow_five, tau_pow_four, Q.tau_cubic]
  ring

theorem norm_beta : Algebra.norm Q.K beta = 2 * Q.tau + 2 := by
  rw [beta, norm_quadraticElement]
  field_simp
  ring_nf
  simp only [tau_pow_six, tau_pow_five, tau_pow_four, Q.tau_cubic]
  ring

theorem norm_rho : Algebra.norm Q.K rho = -3 := by
  rw [rho, norm_quadraticElement]
  field_simp
  ring_nf
  simp only [tau_pow_six, tau_pow_four, Q.tau_cubic]
  ring

theorem norm_h1 : Algebra.norm Q.K h1 = 1 := by
  rw [h1, norm_quadraticElement]
  field_simp
  ring_nf
  simp only [tau_pow_six, tau_pow_five, tau_pow_four, Q.tau_cubic]
  ring

theorem norm_h2 : Algebra.norm Q.K h2 = 1 := by
  rw [h2, norm_quadraticElement]
  field_simp
  ring_nf
  simp only [tau_pow_six, tau_pow_five, tau_pow_four, Q.tau_cubic]
  ring

theorem norm_h3 : Algebra.norm Q.K h3 = 4 := by
  rw [h3, norm_quadraticElement]
  field_simp
  ring_nf
  simp only [tau_pow_six, tau_pow_four, Q.tau_cubic]
  ring

theorem norm_h4 :
    Algebra.norm Q.K h4 = 4 * (-Q.tau ^ 2 + Q.tau + 4) := by
  rw [h4, norm_quadraticElement]
  field_simp
  ring_nf
  simp only [tau_pow_six, tau_pow_four]
  ring

theorem four_mul_neg_tau_sq_add_tau_add_four_eq_square :
    4 * (-Q.tau ^ 2 + Q.tau + 4) = (2 * (Q.tau ^ 2 - 2)) ^ 2 := by
  rw [show (2 * (Q.tau ^ 2 - 2)) ^ 2 =
    4 * Q.tau ^ 4 - 16 * Q.tau ^ 2 + 16 by ring, tau_pow_four]
  ring

theorem norm_h4_eq_square :
    Algebra.norm Q.K h4 = (2 * (Q.tau ^ 2 - 2)) ^ 2 := by
  rw [norm_h4, four_mul_neg_tau_sq_add_tau_add_four_eq_square]

theorem kernel_generators_have_square_norm :
    (∃ z : Q.K, Algebra.norm Q.K h1 = z ^ 2) ∧
      (∃ z : Q.K, Algebra.norm Q.K h2 = z ^ 2) ∧
      (∃ z : Q.K, Algebra.norm Q.K h3 = z ^ 2) ∧
      (∃ z : Q.K, Algebra.norm Q.K h4 = z ^ 2) := by
  refine ⟨⟨1, by simpa using norm_h1⟩, ?_⟩
  refine ⟨⟨1, by simpa using norm_h2⟩, ?_⟩
  refine ⟨⟨2, ?_⟩, ⟨2 * (Q.tau ^ 2 - 2), norm_h4_eq_square⟩⟩
  rw [norm_h3]
  norm_num

end

end MazurTorsion.XOneEighteenTwoDivisionArithmetic
