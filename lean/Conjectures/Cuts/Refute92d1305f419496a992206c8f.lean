import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Conclude

theorem Conjectures.Cuts.Refute92d1305f419496a992206c8f : ¬ (open scoped Classical in
∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let Z := (n : ℝ) / L^2
let Y := Z * n / (Nat.totient n : ℝ)
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let m := (Finset.range (n+1)).sup fun j : ℕ =>
   if (2:ℝ)^j ≤ (n:ℝ)/(8*Real.sqrt L) then (2:ℕ)^j else 0
let hist := fun (S T : Finset ℕ) => ∀ i ∈ Finset.range (2*m),
   (S.filter fun x => x % (2*m)=i).card = (T.filter fun x => x % (2*m)=i).card
let good := fun (l : ℝ) (C : Finset ℕ) =>
   C ⊆ I ∧ ∀ x ∈ C, l < Real.log (n-x).minFac
let count := fun (X S : Finset ℕ) (d : ℤ) =>
    ((X ×ˢ S).filter fun p => (p.2:ℤ)-(p.1:ℤ)=d).card
let agree := fun (X S T : Finset ℕ) =>
   ∀ j : ℤ, Odd j ∨ (j ≠ 0 ∧ 8*j.natAbs*m ≤ n) →
     count X S (j*m) = count X T (j*m)
let admissible := fun (C : Finset ℕ) =>
  good (Real.sqrt L) C ∧ hist B C ∧ agree A B C ∧
  (∀ x ∈ A, (x+m ∈ B ↔ x+m ∈ C) ∧ (x-m ∈ B ↔ x-m ∈ C))
∀ C : Finset ℕ, admissible C →
 ε*Y ≤ |((A ∩ B).card : ℝ)-((A ∩ C).card : ℝ)| →
let W := Finset.Icc (-(n:ℤ)) (n:ℤ)
let f := fun d : ℤ => (count C C d:ℝ) - (count B B d:ℝ) +
  (count C B d:ℝ) - (count B C d:ℝ)
let P := ∑ d ∈ W, (f d)^2
let Q := ∑ d ∈ W, f d * f (-d)
(c-1)*P ≤ Q) := by
  exact AsymG.conclude
