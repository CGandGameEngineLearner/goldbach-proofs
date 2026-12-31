import Conjectures.TriangleLogSaving.Gv01.VGather
import Conjectures.TriangleLogSaving.Gv01.VNeg

theorem Conjectures.TriangleLogSaving.Gv01 : (open scoped Classical in
∀ n : ℕ, n = 32000000 →
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let B := I.filter fun x => (n-x).Prime
let R := fun (S : Finset ℕ) (d : ℕ) => (S.filter fun x => x+d ∈ S).card
let cong := fun S T : Finset ℕ => ∃ a : ℤ, ∃ s : ℤ,
   (s=1 ∨ s= -1) ∧ (∀ x : ℤ, (∃ y ∈ S, x = a+s*(y:ℤ)) ↔ ∃ z ∈ T, x = (z:ℤ))
let rigid := fun d : ℕ => ∀ C : Finset ℕ, C ⊆ I → C.card = B.card →
  (∀ j ∈ Finset.Icc d n, R C j = R B j) → cong B C
rigid 3999972 ∧ ¬ rigid 3999973) := by
  intro n hn
  subst n
  exact ⟨GV01.positive GV01.all_checks,GV01.negative⟩
