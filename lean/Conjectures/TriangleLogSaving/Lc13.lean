import Conjectures.TriangleLogSaving.Lc13.Asymp

theorem Conjectures.TriangleLogSaving.Lc13 : (open scoped Classical in
let V := fun (D x : ℕ) => (Finset.Icc 2 D).filter fun p => p.Prime ∧ p ∣ x
let obs := fun (D : ℕ) (R : Finset ℕ) => R.biUnion fun x => R.image fun y => V D x ∩ V D y
let R := fun N : ℕ => (Finset.Icc 1 N).filter fun x =>
  N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧ x.sqrt^2 ≠ x
let D := fun N : ℕ => (N/2).sqrt
let B := fun N : ℕ => obs (D N) (R N)
let raw := fun (D : ℕ) (B : Finset (Finset ℕ)) (s : ℕ) =>
  let cube := (Finset.Icc 2 D).powerset
  ∃ a : Finset ℕ → ℝ,
    let f := fun T : Finset ℕ => ∑ U ∈ T.powerset, a U
    (∀ T ∈ cube, f T = 0 ∨ f T = 1) ∧
    (∀ T ∈ B, f T = if T = ∅ then 0 else 1) ∧
    (cube.filter fun U => U ≠ ∅ ∧ a U ≠ 0).card ≤ s
let delta := fun m : ℕ => sInf {d : ℕ | ∃ a : Finset (Fin m) → ℝ,
  let f := fun T : Finset (Fin m) => ∑ U ∈ T.powerset, a U
  (∀ T, a T ≠ 0 → T.card ≤ d) ∧ (∀ T, f T = 0 ∨ f T = 1) ∧
    f ∅ = 0 ∧ ∀ i : Fin m, f {i} = 1}
let α := sInf {u : ℝ | ∃ m : ℕ, 2 ≤ m ∧ u = Real.log (delta m) / Real.log m}
let S := fun N : ℕ => sInf {s : ℕ | raw (D N) (B N) s}
let g := fun N : ℕ => Real.log (Real.log (2+(S N : ℝ))) / Real.log N
∀ ε : ℝ, 0 < ε →
  (∃ L : ℕ, ∀ N : ℕ, L ≤ N → 16 ≤ N → Even N → g N ≤ α/2+ε) ∧
  (∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧ 16 ≤ N ∧ Even N ∧ N % 3 = 1 ∧ α/2-ε ≤ g N)) := by
  intro V obs R D B raw delta α S g ε he
  exact ⟨LeafD.upper ε he,LeafD.lower ε he⟩
