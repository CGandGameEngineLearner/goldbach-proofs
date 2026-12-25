import Mathlib
import Conjectures.Bsd.ClosureUpperAirSqvfV1

open Conjectures.Bsd.PatchUpperBalletAirV4.BalletV4

theorem Conjectures.Bsd.UpperSvBalletRunSpecs : (Conjectures.Bsd.UpperAirSqVfV1.Ballet.SvBalletRunSpecs) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d q
    have hN : (0 : ℝ) < (d.N : ℝ) := lt_of_lt_of_le zero_lt_one d.casts
    have hδ : 0 < deltaV4 q d := by
      unfold deltaV4
      exact div_pos zero_lt_one (mul_pos hN (Real.sqrt_pos.mpr q.s_pos))
    have hC : 0 < 1 + q.C := by linarith [q.clip]
    have hbase : 0 < 8 * (1 + q.C) * deltaV4 q d := by positivity
    refine ⟨?_, rfl, fun _ => rfl, ?_⟩
    · intro r
      cases r with
      | none => exact mul_pos hN hbase
      | some _ => exact hbase
    · rw [Fintype.sum_option]
      simp only [budgetV4, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
  · intro d k
    unfold phiV4
    refine ⟨?_, ?_, ?_⟩
    · split_ifs
      · exact Nat.cast_nonneg k
      · exact le_rfl
    · intro hf; simp [hf]
    · intro ht; simp [ht]
  · intro d q K _
    exact ⟨fun _ => rfl, rfl⟩
