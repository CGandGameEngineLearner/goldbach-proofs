import Conjectures.CenterManuscripts.GoelMatrixDecision.M05RaySearch

/-
SPDX-License-Identifier: Apache-2.0
Orbit intersection using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace OrbitMeet

open Recurrence Polynomial

variable {d H : ℕ} {A : Mat d} {v : Vec d}

theorem drop_zero (E : LinearRecurrence ℤ) (coeff : ∀ i, (E.coeffs i).natAbs ≤ H) :
    ∃ F : LinearRecurrence ℤ, F.order ≤ E.order ∧ F.charPoly.coeff 0 ≠ 0 ∧
      (∀ i, (F.coeffs i).natAbs ≤ H) ∧
      ∀ u : ℕ → ℤ, E.IsSolution u → F.IsSolution (fun n ↦ u (n+E.order)) := by
  obtain ⟨k, a⟩ := E
  induction k with
  | zero =>
    refine ⟨⟨0,a⟩, le_rfl, ?_, coeff, fun _ hu ↦ hu⟩
    simp [Recurrence.charPoly_eq]
  | succ k ih =>
    by_cases h : a 0 = 0
    · let G := LinearRecurrence.mk k (fun i ↦ a i.succ)
      have bound (i) : (G.coeffs i).natAbs ≤ H := coeff i.succ
      obtain ⟨F, le, ne, hc, shift⟩ := ih G.coeffs bound
      refine ⟨F, le.trans (Nat.le_succ _), ne, hc, ?_⟩
      intro u hu
      have hs : G.IsSolution fun n ↦ u (n+1) := by
        intro n
        simpa [G, Fin.sum_univ_succ, h, add_assoc] using hu n
      exact fun n ↦ by simpa [G, add_assoc] using shift _ hs n
    · refine ⟨⟨k+1,a⟩, le_rfl, ?_, coeff, ?_⟩
      · simpa [charPoly_eq, Fin.sum_univ_succ, coeff_zero_eq_eval_zero, eval_finsetSum]
      intro u hu n
      simpa [add_assoc, add_comm, add_left_comm] using hu (n+k.succ)

def prep (d H : ℕ) :=
  charCost d H + raySize d H (d + repeatStep d) + d * growth d H (d+d) * H +
    d + repeatStep d

theorem shifted_solution (ha : MatBound H A) (hv : VecBound H v) :
    ∃ E : LinearRecurrence ℤ, E.order ≤ d ∧
      ∀ i, IsBoundedSolution E (prep d H) (fun n ↦ orbit A v (n+d) i) := by
  have width := (Fintype.card_fin d).le
  obtain ⟨F, le, ne, hc, shift⟩ := drop_zero (equation A) (equation_coeff ha width)
  have order : (equation A).order = d := Fintype.card_fin _
  have bound : F.order ≤ d := le.trans order.le
  refine ⟨F, bound, ?_⟩
  intro i
  have sol := shift _ (coord_solution A v i)
  simp only [order] at sol
  refine ⟨sol, ne, fun j ↦ abs_bound ((hc j).trans (by unfold prep; omega)), ?_⟩
  intro n hn
  apply abs_bound
  refine (ha.orbit hv width (n+d) i).trans ?_
  have sm : growth d H (n+d) ≤ growth d H (d+d) := growth_mono le_rfl le_rfl (by omega)
  have le' := Nat.mul_le_mul_right H (Nat.mul_le_mul_left d sm)
  unfold prep
  omega

theorem repeatStep_pos (d : ℕ) : 0 < repeatStep d := Nat.factorial_pos _

theorem repeatStep_dvd {e : ℕ} (h : e ≤ d) : repeatStep e ∣ repeatStep d :=
  Nat.factorial_dvd_factorial (by gcongr)
end OrbitMeet
