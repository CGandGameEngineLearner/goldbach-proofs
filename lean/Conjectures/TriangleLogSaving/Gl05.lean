import Conjectures.TriangleLogSaving.Gl05.Conclude
import Conjectures.TriangleLogSaving.Gl05.Upper

theorem Conjectures.TriangleLogSaving.Gl05 : (open scoped Classical in
let pattern := fun (n : ℕ) (r : ℝ) =>
  let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
  let A := I.filter Nat.Prime
  let B := I.filter fun x => (n-x).Prime
  ∃ P : Finset ℕ, ∃ d u v : ℕ, P.Nonempty ∧ P ⊆ A ∧ 0 < d ∧ 0 < v ∧ v+2*d < u ∧
  let s := 2*u+d
  let Q := P.image fun x => x+s
  let D : Finset ℕ := {u,u+d,v,v+d,v+2*d,s-v,s-v-d,s-v-2*d}
  let E := D.biUnion fun t => P.image (fun x => x+t)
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
  (P.card:ℝ) = r ∧ P ∪ Q ∪ E ⊆ B ∧ Disjoint A (Q ∪ E) ∧ Disjoint Q E ∧
    opt E (4*r) (3*r) (2*r)
(∃ c : ℝ, 0 < c ∧ ∀ n₀ : ℕ, ∃ n : ℕ, n₀ ≤ n ∧ 1024 ≤ n ∧ Even n ∧
  ∃ r : ℝ, pattern n r ∧ c*n ≤ r*(Real.log n)^11) ∧
(∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
  ∀ r : ℝ, pattern n r → r*(Real.log n)^((11:ℝ)-ε) ≤ n)) := by
  exact ⟨PeakGL.lower, PeakGL.upper⟩
