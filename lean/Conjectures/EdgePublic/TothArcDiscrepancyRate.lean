import Mathlib
import Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancy

theorem Conjectures.EdgePublic.TothArcDiscrepancyRate : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → 
∃ b : ℝ, 1 < b ∧ ∀ M : ℝ, b < M → ∃ C : ℝ, 0 < C ∧
 ∀ β : ℝ, b ≤ β → β ≤ M →

let X := fun l : ℕ => Fin d → ZMod (l+3)
let E := fun l : ℕ => X l × Fin d
let V := fun l : ℕ => (l+3)^d
let step := fun (l : ℕ) (e : E l) =>
 Equiv.swap e.1 (fun i => e.1 i + if i = e.2 then 1 else 0)
let net := fun (l n : ℕ) (e : Fin n → E l) =>
 ((List.finRange n).map (fun i => step l (e i))).prod
let avg := fun (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 Real.exp (-(d:ℝ)*V l*t) * ∑' n : ℕ,
  t^n / (n.factorial:ℝ) * ∑ e : Fin n → E l, f (net l n e)
let len := fun (l : ℕ) (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l + 1)).filter (fun j => decide
  (0 < j ∧ Nat.iterate (σ : X l → X l) j x = x))).headD 0
let above := fun (l : ℕ) (σ : Equiv.Perm (X l)) (j : ℕ) =>
 ∑ x : X l, if j ≤ len l σ x then (1:ℝ) / len l σ x else 0
let ranks := fun (l : ℕ) (σ : Equiv.Perm (X l)) (i : ℕ) =>
 ((((Finset.range (V l+1)).filter (fun j => (i:ℝ) < above l σ j)).sup id : ℕ) : ℝ) / V l

let box := fun (l : ℕ) (z : X l) (r : ℕ) =>
 Finset.univ.filter (fun x : X l => ∀ i, (x i-z i).val < r)
let arc := fun (l : ℕ) (σ : Equiv.Perm (X l)) x (n : ℕ) =>
 (Finset.range n).image (fun k => Nat.iterate (σ : X l → X l) k x)

∀ (l r : ℕ) (z : X l), 1 ≤ r → r ≤ l+3 →
 avg l β (fun σ => sSup {t : ℝ | ∃ x : X l, ∃ n : ℕ, n ≤ len l σ x ∧
   t = |(((arc l σ x n ∩ box l z r).card:ℝ)/(r:ℝ)^d)-(n:ℝ)/V l|}) ≤
 C*(r:ℝ)^((2-(d:ℝ))/4))) := by
  intro d hd
  exact Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancy.avg_arcDiscrep_uniform_bound hd
