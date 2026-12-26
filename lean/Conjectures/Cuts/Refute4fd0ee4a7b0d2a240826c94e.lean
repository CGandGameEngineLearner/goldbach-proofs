import Mathlib
import Main
import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Assembly4
import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Assembly

theorem Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e : ¬ (open scoped Classical in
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
let eqOrd := fun P (s : ℂ) => analyticOrderAt (F P) s = analyticOrderAt Z s
let same := fun P (θ : ℝ) => ∀ s : ℂ, θ < s.re → eqOrd P s
∀ (P : ℕ → Bool) (C : ℝ), regular P (1/4) C → same P (1/4) →
  ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 2 ≤ N → TV P N ≤ B * Real.sqrt N) := by
  intro h
  obtain ⟨P, C, hreg, hsame, htv⟩ :=
    Quarter.quarter_refute (Quarter.single_block_exists riemannHypothesis)
  obtain ⟨B, hB, hle⟩ := h P C hreg hsame
  obtain ⟨N, hN, hgt⟩ := htv B hB
  have hbd := hle N hN
  change BH04.TV P N ≤ B * Real.sqrt N at hbd
  rw [Real.sqrt_eq_rpow] at hbd
  exact (not_lt_of_ge hbd) hgt
