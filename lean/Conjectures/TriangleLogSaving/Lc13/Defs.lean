import Mathlib

namespace LeafD
open scoped Classical
noncomputable def V := fun (D x : ℕ) => (Finset.Icc 2 D).filter fun p => p.Prime ∧ p ∣ x
noncomputable def obs := fun (D : ℕ) (R : Finset ℕ) => R.biUnion fun x => R.image fun y => V D x ∩ V D y
noncomputable def R := fun N : ℕ => (Finset.Icc 1 N).filter fun x =>
  N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧ x.sqrt^2 ≠ x
noncomputable def D := fun N : ℕ => (N/2).sqrt
noncomputable def B := fun N : ℕ => obs (D N) (R N)
noncomputable def raw := fun (D : ℕ) (B : Finset (Finset ℕ)) (s : ℕ) =>
  let cube := (Finset.Icc 2 D).powerset
  ∃ a : Finset ℕ → ℝ,
    let f := fun T : Finset ℕ => ∑ U ∈ T.powerset, a U
    (∀ T ∈ cube, f T = 0 ∨ f T = 1) ∧
    (∀ T ∈ B, f T = if T = ∅ then 0 else 1) ∧
    (cube.filter fun U => U ≠ ∅ ∧ a U ≠ 0).card ≤ s
noncomputable def delta := fun m : ℕ => sInf {d : ℕ | ∃ a : Finset (Fin m) → ℝ,
  let f := fun T : Finset (Fin m) => ∑ U ∈ T.powerset, a U
  (∀ T, a T ≠ 0 → T.card ≤ d) ∧ (∀ T, f T = 0 ∨ f T = 1) ∧
    f ∅ = 0 ∧ ∀ i : Fin m, f {i} = 1}
noncomputable def expo := sInf {u : ℝ | ∃ m : ℕ, 2 ≤ m ∧ u = Real.log (delta m) / Real.log m}
noncomputable def S := fun N : ℕ => sInf {s : ℕ | raw (D N) (B N) s}
noncomputable def g := fun N : ℕ => Real.log (Real.log (2+(S N : ℝ))) / Real.log N

def Test (m d : ℕ) : Prop := ∃ a : Finset (Fin m) → ℝ,
  let f := fun T : Finset (Fin m) => ∑ U ∈ T.powerset, a U
  (∀ T, a T ≠ 0 → T.card ≤ d) ∧ (∀ T, f T = 0 ∨ f T = 1) ∧
    f ∅ = 0 ∧ ∀ i : Fin m, f {i} = 1

def Rep {ι : Type} (d : ℕ) (f : Finset ι → ℝ) : Prop :=
  ∃ a : Finset ι → ℝ, (∀ T, a T ≠ 0 → T.card ≤ d) ∧ ∀ T, f T = ∑ U ∈ T.powerset, a U

end LeafD
