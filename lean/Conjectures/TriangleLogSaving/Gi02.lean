import Conjectures.TriangleLogSaving.Gi02.Transfer
import Conjectures.TriangleLogSaving.Gi02.Conclude
import Conjectures.TriangleLogSaving.Gi02.PriorConclude
import Conjectures.TriangleLogSaving.Gi02.PriorCases
import Conjectures.TriangleLogSaving.Gi02.PriorCore
import Conjectures.TriangleLogSaving.Gi02.PriorApplyMain

theorem Conjectures.TriangleLogSaving.Gi02 : (open scoped Classical in
let F := fun a : ℝ => Real.log (3-4*a)/(a*(1-a))
let cD := ∫ a in (1/3:ℝ)..(2/5:ℝ), F a
let cE := Real.log (4/3) + cD
let cU := Real.log (3/2) + ∫ a in (2/5:ℝ)..(1/2:ℝ), F a
∃ K : ℝ, 0 < K ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → 1024 ≤ x →
let L := Real.log x
∀ θ : ℝ,
let bad := ((Finset.Ico x (2*x)).filter Even).filter fun n : ℕ =>
 let G := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n ∧ x.Prime ∧ (n-x).Prime
 let A := ((Finset.Icc 2 n) ×ˢ (Finset.Icc 2 n)).filter fun a =>
  let p := a.1
  let u := a.2
  p.Prime ∧ n < p^3 ∧ p ≤ u ∧ n ≤ 4*(p*u) ∧ 2*(p*u) < n ∧
  (n-p*u).Prime ∧ n < u.minFac^4
 let E := A.filter fun a => a.1^5 ≤ n^2
 let U := A.filter fun a => n^2 < a.1^5
 let D := E.filter fun a => ¬ a.2.Prime
 let phase := fun (a : ℝ) (x : ℕ) => Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (a:ℂ) * (x:ℂ))
 let z := fun (C : Finset (ℕ × ℕ)) (a : ℝ) => ∑ h ∈ C, phase a (h.1*h.2)
 let err := fun a : ℝ => ‖z U a - ((cU/cE:ℝ):ℂ)*z E a‖ + ‖z D a - ((cD/cE:ℝ):ℂ)*z E a‖ + ‖z E a - (cE:ℂ)*(∑ x ∈ G, phase a x)‖
 ∃ a : ℝ, |a-θ| * (x:ℝ) ≤ 1 ∧ (x:ℝ) < err a * L^((17:ℝ)/8)
(bad.card:ℝ)*L^((1:ℝ)/4) ≤ K*x) := by
  exact PhaseWin.conclude PhaseWin.move (FArc.conclude (FArc.joinCases (FArc.applyMain FArc.shift FArc.signalBound)))
