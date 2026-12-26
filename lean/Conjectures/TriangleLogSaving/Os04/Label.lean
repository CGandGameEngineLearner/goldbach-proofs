import Mathlib
import Conjectures.TriangleLogSaving.Os04.Inventory

namespace F
open Finset
def Axis (U : Finset ℕ) (i : ℕ) : Prop :=
  i < 4777 ∧ (U = paint (extra i) ∨ U = D \ paint (extra i))

def Encodes (H : Finset (Finset ℕ)) (a : Finset ℕ → ℕ) : Prop :=
  Set.InjOn a (↑H : Set (Finset ℕ)) ∧ ∀ U ∈ H, Axis U (a U)

theorem inside {H : Finset (Finset ℕ)} {a : Finset ℕ → ℕ}
    (ha : Encodes H a) {i : ℕ} (hi : i ∈ H.image a) :
    i < 4777 ∧ (paint (extra i) ∈ H ∨ D \ paint (extra i) ∈ H) := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  rcases ha.2 u hu with ⟨b,h|h⟩
  · exact ⟨b,Or.inl (h ▸ hu)⟩
  exact ⟨b,Or.inr (h ▸ hu)⟩

theorem flip_at {V : Finset ℕ} {i : ℕ} (hx : Axis V i) (d : ℕ → ℝ) :
    lin V d = 0 ↔ lin (paint (extra i)) d = 0 := by
  rcases hx.2 with rfl | rfl
  · rfl
  have he : lin (D \ paint (extra i)) d = - lin (paint (extra i)) d := by
    unfold lin
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro x ht
    by_cases h : x ∈ paint (extra i) <;> simp [h,ht]
  rw [he,neg_eq_zero]
end F
