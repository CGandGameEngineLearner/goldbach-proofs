import Mathlib
import Main
import Conjectures.TriangleLogSaving.Am81.Unbounded

/-!
The system of IS2 has negative regularized zeta value at a real point
above one half. Its value at one is positive, so IS1 excludes any uniform
bound on the triangular sums. Reindexing the exponents identifies the
two definitions of the multiplicative counting function.
-/

theorem Conjectures.TriangleLogSaving.Am81 : (open MeasureTheory in
open scoped Classical in
∃ P : Set ℕ, (∀ p ∈ P, 2 ≤ p) ∧
 let I := fun n => (Finset.Icc 2 n).filter (fun p => p ∈ P)
 let d := fun n : ℕ => ((Finset.univ : Finset (Fin (n+1) → Fin (n+1))).filter
   (fun v => (∀ i, i.val ∉ I n → v i = 0) ∧ (∏ i, i.val ^ (v i).val) = n)).card
 let f := fun n : ℕ => (∑ p ∈ I n, ∑ j ∈ Finset.Icc 1 n,
    if p^j = n then Real.log p else 0) - 1
 let S := fun n : ℕ => ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 (n-a), f a*f b
 (∃ θ C : ℝ, 0 ≤ θ ∧ θ < 1/4 ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
   |(∑ j ∈ Finset.Icc 1 n, (d j:ℝ))-n| ≤ C*(n:ℝ)^θ) ∧
 ∀ B : ℝ, 0 < B → ∀ N : ℕ, ∃ n : ℕ, N < n ∧ B*n*(Real.log n)^2 < |S n|) := by
  obtain ⟨K,hK⟩ := (Extend.ready_event riemannHypothesis).exists
  obtain ⟨R,hR⟩ := Extend.stack_exists hK
  obtain ⟨S,D,hS,hn⟩ := hR.normalize
  refine ⟨ScaleGap.baseSet (Shape.generators S),fun _ hp => hp.1,
    ⟨Shape.thetaB,D,Shape.thetaB_pos.le,Shape.thetaB_lt,hS.1,ScaleGap.count hS⟩,?_⟩
  intro B hB N
  obtain ⟨n,hN,hg⟩ := ScaleGap.large hS hn B hB N
  refine ⟨n,hN,?_⟩
  rw [←ScaleGap.triangle_eq] at hg
  exact hg
