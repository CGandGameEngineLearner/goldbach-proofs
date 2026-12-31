import Conjectures.TriangleLogSaving.Gq10.Harvest
import Conjectures.TriangleLogSaving.Gq10.Prepare
import Conjectures.TriangleLogSaving.Gq10.Conclude

theorem Conjectures.TriangleLogSaving.Gq10 : (open scoped Classical in
∃ c : ℝ, 0 < c ∧
let good := fun n : ℕ =>
  let L := Real.log n
  let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
  let A := I.filter Nat.Prime
  let B := I.filter fun x => (n-x).Prime
  let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
  ∃ P Q : Finset ℕ, P ⊆ A ∧ P ∪ Q ⊆ B ∧ Disjoint Q A ∧
   (∃ s : ℤ, s ≠ 0 ∧ ∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) ∧
  let E := U \ (A ∪ P ∪ Q)
  let M := fun (d x : ℕ) =>
     ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
     ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
  let J := Finset.Icc 1 n
  let opt := fun (E : Finset ℕ) (f t i : ℝ) =>
    let valid := fun w : ℕ → ℝ =>
      (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
    let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
    let family := E.powerset.filter fun W => W.Nonempty ∧ legal W
    let pack := fun t : Finset ℕ → ℝ =>
      (∀ W ∈ family, 0 ≤ t W) ∧
      (∀ x ∈ E, (∑ W ∈ family, if x ∈ W then t W else 0) ≤ 1)
    let value := fun t : Finset ℕ → ℝ => ∑ W ∈ family, t W * ((W ∩ B).card:ℝ)
    let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
    (∃ w, valid w ∧ val w = f) ∧ (∀ w, valid w → val w ≤ f) ∧
    (∃ z, pack z ∧ value z = t) ∧ (∀ z, pack z → value z ≤ t) ∧
    (∃ W, legal W ∧ ((W ∩ B).card:ℝ) = i) ∧ (∀ W, legal W → ((W ∩ B).card:ℝ) ≤ i)
  let r : ℝ := P.card
  c*n ≤ r*L^7 ∧ ∃ f t i : ℝ, opt E f t i ∧ c*r ≤ f-t ∧ c*r ≤ t-i
∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → 1024 ≤ X →
let S := (Finset.Ico X (2*X)).filter Even
((@Finset.filter ℕ (fun n => ¬ good n) (fun _ => Classical.propDecidable _) S).card:ℝ) ≤ ε*S.card) := by
  exact DenseQ.conclude (DenseQ.supply DenseQ.harvest)
