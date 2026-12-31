import Mathlib
import Conjectures.EdgePublic.GeoGreenExtremalLimit.Limit

theorem Conjectures.EdgePublic.GeoGreenExtremalLimit : (by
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

∀ p : ℝ, 0 ≤ p → ∃ a : ℝ, Filter.Tendsto (theta p) Filter.atTop (nhds a))) := by
  exact GLim.RawLimit.answer
