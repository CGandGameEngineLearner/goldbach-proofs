import Mathlib
import Conjectures.TriangleLogSaving.Lc10.Lower
import Conjectures.TriangleLogSaving.Lc10.Upper
import Conjectures.TriangleLogSaving.Lc10.Empty
import Conjectures.TriangleLogSaving.Lc10.WitnessData
import Conjectures.TriangleLogSaving.Lc10.Ledger

theorem Conjectures.TriangleLogSaving.Lc10 : (open scoped Classical in
let N : ℕ := 82990547640
let k : ℕ := 3^20
let col := fun j : ℕ => (Finset.range 3).image (fun i => N/4 + 1 + 2*(j+k*i))
let A := (Finset.range k).filter fun j => ∀ x ∈ col j,
  N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧ x.sqrt^2 ≠ x
let rows := fun S : Finset ℕ => S.biUnion col
let V := fun (D x : ℕ) => (Finset.Icc 2 D).filter fun p => p.Prime ∧ p ∣ x
let obs := fun (D : ℕ) (R : Finset ℕ) => R.biUnion fun x => R.image fun y => V D x ∩ V D y
let R := rows A
let D : ℕ := 9218586
let B := obs D R
let raw := fun (D : ℕ) (B : Finset (Finset ℕ)) (s : ℕ) =>
  let cube := (Finset.Icc 2 D).powerset
  ∃ a : Finset ℕ → ℝ,
    let f := fun T : Finset ℕ => ∑ U ∈ T.powerset, a U
    (∀ T ∈ cube, f T = 0 ∨ f T = 1) ∧
    (∀ T ∈ B, f T = if T = ∅ then 0 else 1) ∧
    (cube.filter fun U => U ≠ ∅ ∧ a U ≠ 0).card ≤ s
let fits := fun (full : Bool) (s : ℕ) =>
  ∃ (l : ℕ) (a : Finset (Fin l) → ℝ) (X : ℕ → Finset (Fin l)) (Y : ℕ → Finset (Fin l)),
    let f := fun T : Finset (Fin l) => ∑ U ∈ T.powerset, a U
    (full = true → ∀ T, f T = 0 ∨ f T = 1) ∧
    (∀ x ∈ R, ∀ y ∈ R, f (X x ∩ Y y) = if V D x ∩ V D y = ∅ then 0 else 1) ∧
    (Finset.univ.filter fun U => U ≠ ∅ ∧ a U ≠ 0).card ≤ s
(∀ s, raw D B s → 9*10^38 < s) ∧ fits true 419747) := by
  obtain ⟨P,hp,hn,hb⟩ := LCTen.visible
  have lo := LCTen.raw_lower hp hn LCTen.vacant hb
  have hi := LCTen.upper_of_sets (LCTen.pool_bound (LCTen.global_bill LCTen.ledger))
  have hresult := And.intro lo hi
  have hv : LCTen.V = fun (d x : ℕ) => (Finset.Icc 2 d).filter (fun p => p.Prime ∧ p ∣ x) := by
    funext d x
    exact LCTen.unwrap _
  simp only [LCTen.B, LCTen.R, LCTen.A, LCTen.obs, hv, LCTen.unwrap] at hresult
  exact hresult
