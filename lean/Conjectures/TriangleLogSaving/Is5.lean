import Mathlib
import Main
import Conjectures.TriangleLogSaving.Is5.Z04Excess

/-!
A negative Mellin value forces many changed generators along a sequence
of dyadic scales. Choose scales with moderate growth to the next power
of two. The pairs already present on the smaller scale dominate the
ordinary prime discrepancy and the contribution of the added bases.
-/

theorem Conjectures.TriangleLogSaving.Is5 : (let d : (ℕ → Bool) → ℕ → ℕ := fun P n =>
  if n = 0 then 0 else
   ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
     (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
     ∀ i, (f i).val ≠ 0 → P (i.val+2))).card
let A : (ℕ → Bool) → ℝ → ℝ := fun P x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (d P n : ℝ)
let L : (ℕ → Bool) → ℕ → ℝ := fun P n =>
  ∑ p ∈ Finset.Icc 2 n, if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p^k = n)).card > 0 then Real.log p else 0
let S : (ℕ → ℝ) → ℕ → ℝ := fun f N =>
  ∑ a ∈ Finset.Icc 1 N, (f a-1) * ∑ b ∈ Finset.Icc 1 (N-a), (f b-1)
let R : (ℕ → Bool) → ℕ → ℝ := fun P N =>
  |S (L P) N - S (fun n => ArithmeticFunction.vonMangoldt n) N| / ((N:ℝ)*Real.log N^2)
∃ (P : ℕ → Bool) (θ C : ℝ), 0 < θ ∧ θ < 1/4 ∧ 1 ≤ C ∧
 (∀ x : ℝ, 1 ≤ x → |A P x-x| ≤ C*x^θ) ∧
 ∀ j : ℕ, ∃ m : ℕ, j+2 ≤ m ∧ (j:ℝ) < R P (2^m)) := by
  obtain ⟨S,D,hS,_,h⟩ := Swing.witness riemannHypothesis
  refine ⟨Shape.generators S,Shape.thetaB,max 1 D,Shape.thetaB_pos,Shape.thetaB_lt,
    le_max_left _ _,?_,h⟩
  intro x hx
  exact (hS.count _ hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.rpow_nonneg (zero_le_one.trans hx) _))
