import Mathlib
import Conjectures.TriangleLogSaving.Gw05.Primes
import Conjectures.TriangleLogSaving.Gw05.Counts
import Conjectures.TriangleLogSaving.Gw05.Recover
import Conjectures.TriangleLogSaving.Gw05.WFinish

theorem Conjectures.TriangleLogSaving.Gw05 : (open scoped Classical in
let n : ℕ := 32000000
let m : ℕ := 524288
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let B := I.filter fun x => (n-x).Prime
let A := I.filter Nat.Prime
let U := I.filter fun x => 61 < (n-x).minFac
let R := fun (S : Finset ℕ) (d : ℕ) => (S.filter fun x => x+d ∈ S).card
let count := fun (X S : Finset ℕ) (d : ℤ) =>
    ((X ×ˢ S).filter fun p => (p.2:ℤ)-(p.1:ℤ)=d).card
let cong := fun S T : Finset ℕ => ∃ a : ℤ, ∃ s : ℤ,
   (s=1 ∨ s= -1) ∧ (∀ x : ℤ, (∃ y ∈ S, x = a+s*(y:ℤ)) ↔ ∃ z ∈ T, x = (z:ℤ))
let shift := fun (P : Finset ℕ) (t : ℕ) => P.image (fun x => x+t)
∃ X : Finset ℕ, X.card = 215 ∧
 let K := X ∪ shift X 5276200
 let S := K ∪ shift X 5259540
 let T := K ∪ shift X 16660
 S ⊆ B ∧ T ⊆ B ∧ S.card = 645 ∧ T.card = 645 ∧
 (S ∪ T).card = 860 ∧ ¬ cong S T ∧ Disjoint A S ∧ (A ∩ T).card = 44 ∧
 (∀ i ∈ Finset.range (2*m),
    (S.filter fun x => x % (2*m)=i).card = (T.filter fun x => x % (2*m)=i).card) ∧
 (∀ j : ℤ, Odd j ∨ (j ≠ 0 ∧ 8*j.natAbs*m ≤ n) →
    count A S (j*m) = count A T (j*m)) ∧
 (∀ x ∈ A, (x+m ∈ S ↔ x+m ∈ T) ∧ (x-m ∈ S ↔ x-m ∈ T)) ∧
 (∀ d ∈ Finset.Icc 1 n, R S d = R T d) ∧
 (∀ C : Finset ℕ, C.card = S.card → (∀ d : ℕ, 0 < d → R S d = R C d) →
    cong S C ∨ cong T C) ∧
 (∀ x ∈ X,
    let V := insert (x+16660) (S.erase (x+5259540))
    (∀ a ∈ A, a % m=(x+16660) % m → a=x+16660) ∧
    (∀ C : Finset ℕ, C.card = V.card → (∀ d : ℕ, 0 < d → R V d = R C d) →
       cong V C)) ∧
 (∀ W : Finset ℕ, W ⊆ U → W.Nonempty → Disjoint W (S ∪ T) →
    ∃ d ∈ Finset.Icc 1 n, R (S ∪ W) d ≠ R (T ∪ W) d)) := by
  intro n m I B A U R count cong shift
  refine ⟨GW5.X, GW5.Xcard, ?_⟩
  intro K S T
  refine ⟨GW5.subS, GW5.subT, GW5.Scard, GW5.Tcard, GW5.unionCard, GW5.notCong,
    GW5.disAS, GW5.cardAT, GW5.mods, GW5.counts GW5.iso, GW5.adjacent GW5.iso,
    fun d hd => GW5.same d (Finset.mem_Icc.mp hd).1, GW5.recover, ?_, GW5.noW⟩
  intro x hx V
  exact ⟨GW5.iso x hx, GW5.recover_one x hx⟩
