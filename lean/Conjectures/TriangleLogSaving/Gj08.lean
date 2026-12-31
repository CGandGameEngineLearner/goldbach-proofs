import Conjectures.TriangleLogSaving.Gj08.Recovery

open JG8

theorem Conjectures.TriangleLogSaving.Gj08 : (open scoped Classical in
let n : ℕ := 32000000
let m : ℕ := 524288
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let U := I.filter fun x => 61 < (n-x).minFac
let E := A.filter fun x => x ∈ U ∧ x ∉ B ∧
  (∀ a ∈ A, a % m = x % m → a = x) ∧
  (∃ y ∈ B, x % (2*m)=y % (2*m) ∧ n < 8*((x:ℤ)-(y:ℤ)).natAbs)
let groupAt := fun (x : ℕ) => insert x (B.filter fun y =>
    x % (2*m)=y % (2*m) ∧ n < 8*((x:ℤ)-(y:ℤ)).natAbs)
let V := E.biUnion groupAt
let R := fun (V : Finset ℕ) (d : ℕ) => (V.filter fun x => x+d ∈ V).card
let legal := fun (S : Finset ℕ) => S ⊆ I ∧ S \ V = B \ V ∧
  ∀ x ∈ E, (S ∩ groupAt x).card + 1 = (groupAt x).card
E.card = 1989 ∧ V.card = 4094 ∧
∃ F : Finset ℕ, F ⊆ Finset.Icc 6098602 n ∧ F.card ≤ 2105 ∧
  ∀ S T : Finset ℕ, legal S → legal T → (∀ d ∈ F, R S d = R T d) → S = T) := by
  exact ⟨eTotal,vTotal,F,checked.allowed,fcard eTotal vTotal,recover⟩
