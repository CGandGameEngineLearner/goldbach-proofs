import Mathlib
import Main
import Conjectures.TriangleLogSaving.Is2.Z19Link

open Extend Shape

/-!
The same system works for every extension.  First arrange an excess of
deletions at the initial scale, keeping the positive changes small there.
An upper bound for the integral of signed sums gives strict negativity.
Changing the density to one preserves the sign.  Analytic continuation,
calibrated on the ordinary primes, transfers it to the counting integral.
-/

theorem Conjectures.TriangleLogSaving.Is2 : (let d : (ℕ → Bool) → ℕ → ℕ := fun P n =>
  if n = 0 then 0 else
   ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
     (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
     ∀ i, (f i).val ≠ 0 → P (i.val+2))).card
let A : (ℕ → Bool) → ℝ → ℝ := fun P x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (d P n : ℝ)
∃ (θ C β : ℝ) (m : ℕ) (P : ℕ → Bool),
 0 < θ ∧ θ < 1/4 ∧ 1 ≤ C ∧ 1/2 < β ∧ β < 1 ∧ 2 ≤ m ∧
 (∀ N : ℕ, m ≤ N → ∃ Q : ℕ → Bool,
   (∀ i ∈ Finset.Icc 2 m, Q i = P i) ∧
   ∀ x : ℝ, 1 ≤ x → x ≤ (N:ℝ) → |A Q x-x| ≤ C*x^θ) ∧
 let I := ∫ x in Set.Icc (1:ℝ) (m:ℝ), (A P x-x)*x^(-β-1)
 β+β*(β-1)*I + β*(1-β)*C*(m:ℝ)^(θ-β)/(β-θ) < 0) := by
  obtain ⟨K,hK⟩ := (ready_event riemannHypothesis).exists
  obtain ⟨R,hR⟩ := stack_exists hK
  obtain ⟨S,D,hS,hn⟩ := hR.normalize
  obtain ⟨m,hm,hl⟩ := cutoff hS (negative_F hS hn) (max 1 D)
  refine ⟨thetaB,max 1 D,beta,m,generators S,thetaB_pos,thetaB_lt,le_max_left _ _,
    beta_above,beta_one,hm,?_,hl⟩
  intro N _
  refine ⟨generators S,fun _ _ => rfl,?_⟩
  intro x hx _
  exact (hS.count _ hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.rpow_nonneg (zero_le_one.trans hx) _))
