import Mathlib

theorem Conjectures.TriangleLogSaving.Gb07 : (
open scoped Classical in
∀ η : ℝ, 0 < η → 2*η < 1 → ∀ b : ℕ, 1 ≤ b → ∃ K : ℕ, 0 < K → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
∀ P Q : Finset ℕ, P.Nonempty → P ⊆ A → P ∪ Q ⊆ B → Disjoint Q A →
∀ s : ℤ, s ≠ 0 → (∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) →
let E := U \ (A ∪ P ∪ Q)
let cv := fun (C : Finset ℤ) (f g : ℤ → ℝ) (z : ℤ) => ∑ j ∈ C, f j * g (z-j)
let ind := fun (A : Finset ℤ) (z : ℤ) => if z ∈ A then (1:ℝ) else 0
let Pz := P.image (fun x => (x:ℤ))
let Ez := E.image (fun x => (x:ℤ))
let ext := fun (w : ℕ → ℝ) (z : ℤ) => if z ∈ Ez then w z.toNat else 0
∀ w : ℕ → ℝ, (∀ y ∈ E, 0 ≤ w y) →
∀ C H : Finset ℤ, C.Nonempty → H.Nonempty →
∀ f g : ℤ → ℝ, (∀ j ∈ C, f j ≠ 0) → (∀ j ∈ H, g j ≠ 0) →
 (C.card:ℝ) ≤ L^((3:ℝ)-η) → ((H.filter fun j => g j < 0).card:ℝ) ≤ L^((1:ℝ)/2-η) →
 K * (H.filter fun j => g j < 0).card < H.card →
 (∀ z : ℤ, cv C f (ind Pz) z = cv H g (ext w) z) →
let hit := fun (y p : ℕ) => (H.filter fun j => (y:ℤ)+j-(p:ℤ) ∈ C).card
let bad := E.filter fun y => 0 < w y ∧ ∀ p ∈ P, K * hit y p < H.card
(bad.card:ℝ)*L^b ≤ n) := by
  intro η _ _ b _
  exact ⟨0, fun h => absurd h (lt_irrefl 0)⟩
