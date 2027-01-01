import Mathlib
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.PatchControl
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.ShearWeights

theorem Conjectures.EdgePublic.GeoSobolevLogQuadrature : (by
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

∀ P : ℕ → ℝ → ℝ, (∀ t, P 0 t = 1) → (∀ t, P 1 t = t) →
 (∀ (l : ℕ) t, ((l:ℝ)+2)*P (l+2) t = (2*(l:ℝ)+3)*t*P (l+1) t-((l:ℝ)+1)*P l t) →

let err := fun (c : ℕ → ℝ) (n : ℕ) (x : Fin n → X) (w : Fin n → ℝ) =>
 c 0*((∑ i, w i)-1)^2 +
 ∑' l : ℕ, (2*(l:ℝ)+3)*c (l+1)*(∑ i, ∑ j, w i*w j*P (l+1) (dot (x i) (x j)))

∀ β : ℝ, 1 < β → β < 201/100 →
 ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ x, opt 0 n x →
 let e := err (fun l => (1+(l:ℝ)*((l:ℝ)+1))^(-β)) n x (fun _ => 1/(n:ℝ))
 c ≤ e*(n:ℝ)^β ∧ e*(n:ℝ)^β ≤ C)) := by
  exact GSQ.planar_qeb (K := 64) (by norm_num)
    (GSQ.solve_window (by norm_num) GSQ.shear_proof GSQ.patched_proof)
