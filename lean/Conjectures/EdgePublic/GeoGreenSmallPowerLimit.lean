import Mathlib
import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.Upper
import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.Lower

theorem Conjectures.EdgePublic.GeoGreenSmallPowerLimit : (by
  classical
  exact (let X := Fin 3 → ℝ
let dot := fun x y : X => ∑ i, x i*y i
let sphere := fun x => dot x x = 1
let chord := fun x y : X => Real.sqrt (∑ i, (x i-y i)^2)
let good := fun (n : ℕ) (x : Fin n → X) => (∀ i, sphere (x i)) ∧ Function.Injective x
let kernel := fun s r : ℝ => if 0 < s then r^(-s) else if s = 0 then -Real.log r else -(r^(-s))
let cost := fun (s : ℝ) (n : ℕ) (x : Fin n → X) =>
 ∑ i, ∑ j, if i = j then (0:ℝ) else kernel s (chord (x i) (x j))
let opt := fun s n x => good n x ∧ ∀ y, good n y → cost s n x ≤ cost s n y

let xyz := fun (z t : ℝ) (i : Fin 3) => if i.val = 0 then Real.sqrt (1-z^2)*Real.cos t
 else if i.val = 1 then Real.sqrt (1-z^2)*Real.sin t else z
let avg := fun f : X → ℝ => (∫ z in (-1:ℝ)..1, ∫ t in (0:ℝ)..(2*Real.pi), f (xyz z t))/(4*Real.pi)

let conf := fun (n : ℕ) (x : Fin n → X) => ∀ i, sphere (x i)
let F := fun {n : ℕ} (x : Fin n → X) z =>
 Real.exp ((n:ℝ)*(1/2-Real.log 2))*∏ i, chord z (x i)
let T := fun (p : ℝ) {n : ℕ} (x : Fin n → X) => if p = 0 then
 sSup {y : ℝ | ∃ z, sphere z ∧ F x z = y} else avg (fun z => F x z^p)
let theta := fun p n => sInf {y : ℝ | ∃ x, conf n x ∧ T p x = y}

let b := Real.sqrt 3/2
let L := fun p : ℤ × ℤ => ((p.1:ℂ)+(p.2:ℂ)*((1:ℂ)/2+Complex.I*(b:ℂ)))
let dual := fun p : ℤ × ℤ => (p.1:ℂ)+Complex.I*((((p.2:ℝ)-(p.1:ℝ)/2)/b:ℝ):ℂ)
let aux := ∀ v : ℝ, 0 < v → ∃ f : ℂ → ℝ,
 ContDiff ℝ ⊤ f ∧ (∀ j k : ℕ, ∃ C : ℝ, ∀ z : ℂ, (1+‖z‖)^k*‖iteratedFDeriv ℝ j f z‖ ≤ C) ∧
 (∀ x y, ‖x‖ = ‖y‖ → f x = f y) ∧
 (∀ z, f z ≤ Real.exp (-v*‖z‖^2)) ∧
 (∀ p, p ≠ (0,0) → f (L p) = Real.exp (-v*‖L p‖^2)) ∧
 let FT := fun w : ℂ => ∫ z : ℂ, f z * Real.cos (2*Real.pi*(z.re*w.re+z.im*w.im))
 (∀ w, 0 ≤ FT w) ∧ (∀ p, p ≠ (0,0) → FT (dual p) = 0)

aux →
let D := (∑' p : ℤ × ℤ, if p = (0,0) then 0 else 1/(b^2*‖dual p‖^4))/(4*Real.pi^2)
∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ n ≥ N, ∀ p : ℝ, 0 < p → p < δ →
 |(theta p n-1)/p^2-D/2| ≤ ε)) := by
  exact fun h => GLim.Power.joint GLim.Tri.upper (GLim.Heat.lower h)
