import Mathlib
import Main
import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z46Adjust

theorem Conjectures.Cuts.Refute6ba79041d61b00b969e1703c : ¬ (open scoped Classical in
let d : (ℕ → Bool) → ℕ → ℕ := fun P n =>
  if n = 0 then 0 else
   ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
     (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
     ∀ i, (f i).val ≠ 0 → P (i.val+2))).card
let A : (ℕ → Bool) → ℝ → ℝ := fun P x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (d P n : ℝ)
let J : (ℕ → Bool) → ℂ → ℝ → ℂ := fun P s x => ((A P x - x : ℝ):ℂ)*(x:ℂ)^(-s-1)
let F : (ℕ → Bool) → ℂ → ℂ := fun P s =>
  s+s*(s-1)*(∫ x in Set.Ici (1:ℝ), J P s x)
let Z : ℂ → ℂ := fun s => if s = 1 then 1 else (s-1)*riemannZeta s
let L := fun (P : ℕ → Bool) (n : ℕ) =>
  ∑ p ∈ Finset.Icc 2 n, if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p^k = n)).card > 0 then Real.log p else 0
let delta := fun P n => L P n - (ArithmeticFunction.vonMangoldt n : ℝ)
let TV := fun P (N : ℕ) => ∑ n ∈ Finset.Icc 1 N, |delta P n|
let regular := fun (P : ℕ → Bool) (θ C : ℝ) =>
  0 < θ ∧ 0 < C ∧ (∀ x : ℝ, 1 ≤ x → |A P x-x| ≤ C*x^θ) ∧
    ∀ s : ℂ, θ < s.re → MeasureTheory.IntegrableOn (J P s) (Set.Ici (1:ℝ)) ∧
      AnalyticAt ℂ (F P) s ∧ AnalyticAt ℂ Z s
∀ (P : ℕ → Bool) (θ C : ℝ), θ < 1/4 → regular P θ C →
  (∀ s : ℂ, θ < s.re → analyticOrderAt Z s ≤ analyticOrderAt (F P) s) →
  ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 2 ≤ N → TV P N ≤ B * Real.sqrt N) := by
  intro h
  obtain ⟨P,D,hreg,hcovers,htall⟩ := Shape.counterexample riemannHypothesis
  obtain ⟨B,_,hb⟩ := h P Shape.thetaB D Shape.thetaB_lt hreg hcovers
  obtain ⟨N,hN,ht⟩ := htall B
  exact ht.not_ge (hb N hN)
