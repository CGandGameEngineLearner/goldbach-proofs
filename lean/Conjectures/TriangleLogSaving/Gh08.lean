import Conjectures.TriangleLogSaving.Gh08.Conclude
import Conjectures.TriangleLogSaving.Gh08.Models

theorem Conjectures.TriangleLogSaving.Gh08 : (open scoped Classical in
let counts := fun n : ℕ =>
 let A := ((Finset.Icc 2 n) ×ˢ (Finset.Icc 2 n)).filter fun a =>
  let p := a.1
  let u := a.2
  p.Prime ∧ n < p^3 ∧ p ≤ u ∧ n ≤ 4*(p*u) ∧ 2*(p*u) < n ∧
  (n-p*u).Prime ∧ n < u.minFac^4
 let E := A.filter fun a => a.1^5 ≤ n^2
 let U := A.filter fun a => n^2 < a.1^5
 let D := E.filter fun a => ¬ a.2.Prime
 ((E.card:ℝ),(U.card:ℝ),(D.card:ℝ))
let f := fun a : ℝ => Real.log (3-4*a)/(a*(1-a))
let b := ∫ a in (1/3:ℝ)..(2/5:ℝ), f a
let g := ∫ a in (2/5:ℝ)..(1/2:ℝ), f a
∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → 1024 ≤ x →
let S := (Finset.Ico x (2*x)).filter Even
let k := 8*(Real.log x)^2/(3*(x:ℝ)^2)
|k*(∑ n ∈ S, (counts n).1) - (Real.log (4/3)+b)| ≤ ε ∧
|k*(∑ n ∈ S, (counts n).2.1) - (Real.log (3/2)+g)| ≤ ε ∧
|k*(∑ n ∈ S, (counts n).2.2) - b| ≤ ε) := by
  exact AreaH.conclude AreaH.models
