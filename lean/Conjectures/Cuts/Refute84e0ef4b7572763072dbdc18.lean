import Mathlib
import Main
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Assembly

theorem Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18 : ¬ (open scoped Classical in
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
∀ (P : ℕ → Bool) (θ C : ℝ), θ < 1/4 → regular P θ C →
  {s : ℂ | θ < s.re ∧ ¬ eqOrd P s}.Finite →
  ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 2 ≤ N → TV P N ≤ B*(N:ℝ)^(2*θ)) := by
  intro h
  obtain ⟨P, C, hreg, hsame, htv⟩ := BH04.bh04_refute_of_rh riemannHypothesis
  have hfin : {s : ℂ | (1 / 100 : ℝ) < s.re ∧ ¬ BH04.eqOrd P s}.Finite := by
    have hempty : {s : ℂ | (1 / 100 : ℝ) < s.re ∧ ¬ BH04.eqOrd P s} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun s hs => hs.2 (hsame s hs.1)
    rw [hempty]
    exact Set.finite_empty
  obtain ⟨B, hB, hle⟩ := h P (1 / 100) C (by norm_num) hreg hfin
  obtain ⟨N, hN, hgt⟩ := htv B hB
  have hbd := hle N hN
  rw [show (2 : ℝ) * (1 / 100 : ℝ) = (1 : ℝ) / 50 by norm_num] at hbd
  change BH04.TV P N ≤ B * (N : ℝ) ^ ((1 : ℝ) / 50) at hbd
  linarith
