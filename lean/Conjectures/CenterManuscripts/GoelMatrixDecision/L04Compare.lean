import Conjectures.CenterManuscripts.GoelMatrixDecision.L03Spectrum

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

open Size Recurrence Polynomial

namespace Spectrum

variable {τ : GrowthScale} {t d n m : ℕ} {X Y : Path d}

theorem transfer (S : Spectrum τ t d X) (T : Spectrum τ t d Y)
    (hit : X n = Y m) (a : S.Ix) :
    ∃ F : Expansion τ (matchedAt τ t), S.base a ^ n = F.seq m ∧ ∀ j, T.Active (F.β j) := by
  obtain ⟨v, size, eq⟩ := S.read a
  obtain ⟨F, values, contains⟩ := T.expand size
  exact ⟨F, by rw [eq, values, hit], contains⟩

theorem hit_ray (S : Spectrum τ t d X) (T : Spectrum τ t d Y) (grow : S.HasGrowth)
    (hit : X n = Y m) (le : m ≤ n) :
    Nonempty (OnRay (rayCap τ (matchedAt τ t)) n m) := by
  obtain ⟨_, ⟨a, rfl⟩, inf⟩ := grow
  obtain ⟨F, eq, all⟩ := transfer S T hit a
  have h : t ≤ matchedAt τ t := by unfold matchedAt combineAt; omega
  apply exponential_ray F le (mem_smallPolyRoots_of_le (S.base_size a) h) (S.base_ne a) inf eq
  intro j _
  obtain ⟨b, hb⟩ := all j
  obtain ⟨G, eq', all'⟩ := transfer T S hit.symm b
  refine ⟨G, hb ▸ eq', ?_⟩
  intro i
  obtain ⟨c, hc⟩ := all' i
  rw [← hc]
  exact S.base_unique c a

theorem ray_of_growth (S : Spectrum τ t d X) (T : Spectrum τ t d Y)
    (grow : S.HasGrowth) (grow' : T.HasGrowth) (hit : X n = Y m) :
    Nonempty (OnRay (rayCap τ (matchedAt τ t)) n m) := by
  rcases le_total m n with h | h
  · exact S.hit_ray T grow hit h
  obtain ⟨a⟩ := T.hit_ray S grow' hit.symm h
  exact a.swap

theorem polynomial (S : Spectrum τ t d X) (poly : ¬ S.HasGrowth) (i : Fin d) :
    ∃ P : ℂ[X], P.natDegree ≤ τ.dim t ∧ ∀ n, (X n i : ℂ) = P.eval (n : ℂ) := by
  have one (j) : (S.row i).β j = 1 := by
    apply S.finite
    exact of_not_not fun h ↦ poly ⟨_, ⟨⟨i,j⟩, rfl⟩, h⟩
  refine ⟨∑ j, (S.row i).Q j, natDegree_sum_le_of_forall_le _ _
    (fun j _ ↦ ((S.row i).small.natDegree_lt j).le), ?_⟩
  intro n
  simp [S.values, expPolySum, one, eval_finsetSum]

end Spectrum
end OrbitMeet
