import Mathlib
import Conjectures.TriangleLogSaving.Br01.Z48GridBounds

/-!
The variable Osc.Base.x is chosen so that x^2400000 equals log K.
After fixing the coordinate at 2, split the sum into independent rows
indexed by the odd part of n. On the middle block of rows a quantitative
Gaussian comparison controls the conditional covariance. We use the
cancellation from simultaneous sign reversal for widely separated cells.
The conditional means are controlled by translating the partition of
unity by a half period. Cells with very small leading coefficient are
counted separately. Finally restore the discarded cells and integrate
over the fixed coordinate. The total difference is bounded in absolute
value by K times x^2399601 for every pair of twists.
-/

theorem Conjectures.TriangleLogSaving.Br01 : (open MeasureTheory in
open scoped Classical in
let IsLogGamma (G : ℂ → ℂ) : Prop :=
  G (1/4) = (Real.log ‖Complex.Gamma (1/4)‖:ℂ) ∧
  ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w

let th (G : ℂ → ℂ) : ℂ → ℂ :=
  fun z => (G (1/4+Complex.I*z/2)-G (1/4-Complex.I*z/2))/(2*Complex.I)
  - z*(Real.log Real.pi:ℂ)/2

let Rr (K : ℕ) : ℂ → ℂ := fun z =>
  let y := z/(2*(Real.pi:ℂ))
  let p := y^(1/2:ℂ)-(K:ℂ)
  let C₀ := if p = 1/4 ∨ p = 3/4 then (1/2:ℂ) else
    Complex.cos (2*(Real.pi:ℂ)*(p^2-p-1/16))/Complex.cos (2*(Real.pi:ℂ)*p)
  (-1:ℂ)^(K-1)*y^(-1/4:ℂ)*C₀

∃ G : ℂ → ℂ, IsLogGamma G ∧
∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
let S : Finset ℕ := {2}
∀ (K : ℕ) (t L : ℝ), N ≤ K → 4 ≤ K →
let ell := 2 * Real.sqrt t
2 * Real.pi * (K:ℝ)^2 ≤ t →
t + ell < 2 * Real.pi * ((K:ℝ)+1)^2 →
let h := Real.log (t / (2 * Real.pi)) / 2
let u := L - 2*h
Real.log (2 * Real.pi) - 3/10 ≤ u →
(∀ m : ℕ, 2 ≤ m →
  u ∉ Set.Icc (2*((m:ℝ)-1)*h - 2*(m:ℝ)*Real.log 16)
    (2*((m:ℝ)-1)*h + (m:ℝ)/2)) →
let X := Fin (K+1) → ℝ
let μ : Measure X := volume.restrict (Set.Icc (0:X) (fun _ => 1))
let v := fun n p : ℕ => n.factorization p
let angle := fun (q : ℕ) (x : X) (n : ℕ) =>
  let P := (Finset.range (q+1)).filter Nat.Prime
  let r := n / (∏ p ∈ P, p ^ v n p)
  let b := fun j : ℕ => x (Fin.ofNat (K+1) j)
  2 * Real.pi * ((∑ p ∈ P, (v n p : ℝ) * b p) +
    if r = 1 then 0 else b r)
let twist := fun (d : ℕ → ℕ → ℝ) (n : ℕ) =>
  ∑ p ∈ S, if v n p ≥ 2 then d p (v n p) else 0
let F := fun (a : ℕ → ℝ) (z : ℂ) => Rr K z +
  ∑ n ∈ Finset.Icc 1 K,
    2 * Complex.cos (th G z + (a n : ℂ) - z * (Real.log n : ℂ)) /
      (Real.sqrt n : ℂ)
let roots := fun a => {z : ℂ | t < z.re ∧ z.re < t + ell ∧
  |L * z.im| ≤ 2 ∧ F a z = 0}
let cut := fun y : ℝ => if |y| ≤ 1 then (1:ℝ) else
  if |y| < 2 then Real.cos (Real.pi * (|y|-1)/2)^2 else 0
let w := fun (j : ℕ) (z : ℂ) =>
  let lam := ell / K
  let s := (z.re - (t + ((j:ℝ)+1/2)*lam)) / lam
  let b := if |s| < 1 then Real.cos (Real.pi*s/2)^2 else 0
  ((b * cut (L*z.im) : ℝ) : ℂ) * Complex.exp (Complex.I * L * z)
let off := fun a =>
  ∑ j ∈ Finset.range K,
    let m := fun z => analyticOrderNatAt (F a) z
    let W := ∑ᶠ z ∈ roots a, (m z : ℂ) * w j z
    let D := ∑ᶠ z ∈ roots a, (m z : ℝ) * ‖w j z‖^2
    ‖W‖^2 - D
let n₀ := ell * h / Real.pi
let obs := fun q d (x : X) => off (angle q x + twist d)
let avg := fun q d => ∫ x, obs q d x ∂μ
(∀ a : ℕ → ℝ, (roots a).Finite ∧
  ∀ z ∈ roots a, AnalyticAt ℂ (F a) z ∧ 0 < analyticOrderNatAt (F a) z) ∧
∀ u : ℝ,
 let d := fun p j : ℕ => if p = 2 ∧ j = 2 then u else (0:ℝ)
 Integrable (obs 2 0) μ ∧ Integrable (obs 2 d) μ ∧ avg 2 d - avg 2 0 ≤ ε*n₀) := by
  obtain ⟨G,hg⟩ := Rsv.existG
  exact ⟨G,hg,fun _ he => Osc.uniform hg he⟩
