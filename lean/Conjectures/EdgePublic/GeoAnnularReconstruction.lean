import Mathlib
import Conjectures.EdgePublic.GeoAnnularReconstruction.AssemblyR3

theorem Conjectures.EdgePublic.GeoAnnularReconstruction : (by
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

∀ s a b l : ℝ, -2 < s → 0 < a → a < b → 0 < l →
 ∃ C T₀ η₀ : ℝ, 0 < C ∧ b ≤ T₀ ∧ 0 < η₀ ∧
 ∀ (n : ℕ) (x y : Fin n → X), opt s n x → opt s n y →
 let R := Real.sqrt (n:ℝ)
 let p := fun z : X => (R:ℂ)*((z 0:ℂ)+Complex.I*(z 1:ℂ))
 let pair := fun (D : Set ℝ) (u : ℝ) =>
  ∃ e : {i // 0 < x i 2 ∧ ‖p (x i)‖ ∈ D} ≃ {i // 0 < y i 2 ∧ ‖p (y i)‖ ∈ D},
  ∀ i, ‖p (x i.val)-p (y (e i).val)‖ ≤ u
 ∀ r T η : ℝ, a ≤ r → r ≤ b → T₀ ≤ T → T ≤ R/10 → 0 ≤ η → η ≤ η₀ →
  pair (Set.Ioc r T) η → pair (Set.Iic r) (C*(η+T^(-l))))) := by
  exact GeoAnnular.geo_annular_reconstruction_main
