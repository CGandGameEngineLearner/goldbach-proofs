import Conjectures.TriangleLogSaving.Bh03.Result
import Conjectures.TriangleLogSaving.Bh03.High

theorem Conjectures.TriangleLogSaving.Bh03 : (open scoped Classical in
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
let regular := fun (P : ℕ → Bool) (θ C : ℝ) =>
  0 < θ ∧ 0 < C ∧ (∀ x : ℝ, 1 ≤ x → |A P x-x| ≤ C*x^θ) ∧
    ∀ s : ℂ, θ < s.re → MeasureTheory.IntegrableOn (J P s) (Set.Ici (1:ℝ)) ∧
      AnalyticAt ℂ (F P) s ∧ AnalyticAt ℂ Z s
let eqOrd := fun P (s : ℂ) => analyticOrderAt (F P) s = analyticOrderAt Z s
∀ (P : ℕ → Bool) (θ C : ℝ), θ < 1/4 → regular P θ C →
  (∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, 1 ≤ T → ∃ S : Finset ℂ, (S.card : ℝ) ≤ B*T ∧
    ∀ s : ℂ, θ < s.re → |s.im| ≤ T → ¬ eqOrd P s → s ∈ S) →
  ∀ s : ℂ, 2*θ < s.re → eqOrd P s) := by
  exact fun P θ C ht hr hp => BH26.theorem_of_high P θ C ht hr
    (fun _ edge ha => BH26.high_input ht hr edge ha hp)
