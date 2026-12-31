import Conjectures.TriangleLogSaving.Gr01.Step
import Conjectures.TriangleLogSaving.Gr01.Test
import Conjectures.TriangleLogSaving.Gr01.Count
import Conjectures.TriangleLogSaving.Gr01.Cover

open Finset GR
set_option maxHeartbeats 400000 in

theorem Conjectures.TriangleLogSaving.Gr01 : (open scoped Classical in
∀ P E C H : Finset ℤ, P.Nonempty → Disjoint P E → C.Nonempty → H.Nonempty →
∀ f g w : ℤ → ℝ, (∀ j ∈ C, f j ≠ 0) → (∀ j ∈ H, g j ≠ 0) →
 (∀ z ∈ E, 0 ≤ w z) → (∀ z ∉ E, w z = 0) →
let cv := fun (C : Finset ℤ) (f g : ℤ → ℝ) (z : ℤ) => ∑ j ∈ C, f j * g (z-j)
let ind := fun (A : Finset ℤ) (z : ℤ) => if z ∈ A then (1:ℝ) else 0
(∀ z : ℤ, cv C f (ind P) z = cv H g w z) →
∀ d : ℕ, 0 < d →
let closed := fun (X Y : Finset ℤ) => ∃ v : ℤ → ℝ, (∀ z ∈ Y, 0 ≤ v z) ∧
 (∀ z ∉ Y, v z = 0) ∧ ∀ z : ℤ, cv C f (ind X) z = cv H g v z
∃ S : Finset (Finset ℤ × Finset ℤ),
 (∀ a ∈ S, 0 ∈ a.1 ∧ Disjoint a.1 a.2 ∧ a.1.card + a.2.card ≤ d ∧
    (a.1.card + a.2.card < d → closed a.1 a.2)) ∧
 (∀ p ∈ P, ∃ a ∈ S, (∀ j ∈ a.1, p+j ∈ P) ∧ (∀ j ∈ a.2, p+j ∈ E)) ∧
 ∀ m k : ℕ, (S.filter fun a => a.1.card = m ∧ a.2.card = k).card ≤
    (2*d)^(m+k) * C.card^(m-1) * H.card^k) := by
  classical
  intro P E C H _ hdis _ _ f g w _ _ hw hw0 cv ind he d hd closed
  choose Z hZ using (fun a : Node => GR.test H a.2 g (cv C f (ind a.1)))
  let F := fun a : Node => if a.1.card + a.2.card < d then Z a else ∅
  have hF (a : Node) : (F a).card ≤ d := by
    unfold F
    split
    · exact (hZ a).1.trans (by omega)
    · simp
  have expnd : ∀ p ∈ P, ∀ a : Node, fits P E p a → a.1.card + a.2.card < d →
      closed a.1 a.2 ∨ ∃ b ∈ nextX C F a ∪ nextY H F a, fits P E p b := by
    intro p _ a hf hlt
    rcases GR.step P E C H f g w hw hw0 he F p a hf with h | h
    · left
      obtain ⟨v,hv,hv0,ht⟩ := h
      rw [show F a = Z a by simp [F,hlt]] at ht
      exact ⟨v,hv,hv0,(hZ a).2 v hv0 ht⟩
    · exact .inr h
  obtain ⟨S,hs,hex,hsu⟩ := GR.cover P E C H F d hd hdis
    (fun a => closed a.1 a.2) expnd
  refine ⟨S,hs,hex,?_⟩
  intro m k
  exact (card_le_card (hsu m k)).trans (GR.bound C H F d hd hF _ m k)
