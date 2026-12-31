import Mathlib
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.Bridge
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothUpper
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothLower

/-!
Two-cost uniform asymptotic for log probabilities of specified spin sectors
of the 3D quantum Heisenberg ferromagnet across any slow-cooling window.
Formalization following Chapters 30-31 of
LUOLINGc325/EDGE-Public papers/quantum-ferromagnets-cycles-diffusion/V08/paper.md.
-/

theorem Conjectures.EdgePublic.FerroThermalHelixAdditivity : (by
  classical
  exact (let X := fun l : ℕ => Fin 3 → ZMod (l+3)
let E := fun l : ℕ => X l × Fin 3
let V := fun l : ℕ => (l+3)^3
let tip := fun {l : ℕ} (e : E l) => fun i : Fin 3 => e.1 i + if i=e.2 then 1 else 0
let net := fun {l n : ℕ} (e : Fin n → E l) =>
 (List.finRange n).foldl (fun (a : Equiv.Perm (X l)) i => a.trans (Equiv.swap (e i).1 (tip (e i)))) 1
let len := fun {l : ℕ} (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l+1)).filter (fun j => decide (0<j ∧ (σ^j) x = x))).headD 0
let wt := fun {l : ℕ} (h : ℝ) (σ : Equiv.Perm (X l)) =>
 ∏ x, (2*Real.cosh (h*(len σ x:ℝ)/2))^((1:ℝ)/len σ x)
let tot := fun (l : ℕ) (β : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 ∑' n : ℕ, (β/2)^n/(n.factorial:ℝ)*(∑ e : Fin n → E l, f (net e))
let av := fun (l : ℕ) (β h : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 tot l β (fun σ => wt h σ*f σ)/tot l β (wt h)

let R := fun l : ℕ => (l:ℝ)+3
let gap := fun l => 1-Real.cos (2*Real.pi/R l)
let bg := fun (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 Real.exp (-3*(V l:ℝ)*t/2)*tot l t f
let Z := fun l t => bg l t (wt 0)

let fix := fun {l : ℕ} (p : ℕ) (σ : Equiv.Perm (X l)) =>
 (((Finset.univ.powersetCard p).filter (fun A : Finset (X l) => A.image σ = A)).card:ℝ)
let W := fun l t p => bg l t (fix p)-(if p = 0 then 0 else bg l t (fix (p-1)))
let pr := fun l t p => ((V l:ℝ)-2*p+1)*W l t p/Z l t

∀ β : ℕ → ℝ, (∀ l, 0 < β l) → Filter.Tendsto β Filter.atTop Filter.atTop →
 Filter.Tendsto (fun l => β l/R l^2) Filter.atTop (nhds 0) →

let Q := fun l => (V l:ℝ)*(β l)^(-(3:ℝ)/2)
let P := fun b : ℝ => (2*Real.pi)^(-(3:ℝ)/2)*
 (∑' j : ℕ, Real.exp (-b*((j:ℝ)+1))/((j:ℝ)+1)^((5:ℝ)/2))
let S := fun x : ℝ => sInf {z : ℝ | ∃ b : ℝ, 0 ≤ b ∧ z = P b+b*x}

∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ l ≥ N, ∀ p : ℕ, 2*p ≤ V l →
 let B := β l*gap l*p*(1-(p:ℝ)/V l)
 |Real.log (pr l (β l) p)+Q l*(P 0-S ((p:ℝ)/Q l))+B| ≤ ε*(Q l+B))) := by
  classical
  intro _X _E _V _tip _net _len _wt _tot _av _R _gap _bg _Z _fix _W _pr β hp hβ hh
  exact FerroHelix.helix_of_window hp hβ hh
    (FerroHelix.window_lower hp hβ hh)
    (FerroHelix.window_upper hp hβ hh)
