import Mathlib
import Conjectures.SampleCompression.LabelSensitivity.Rule

/-! Two label-independent predictions on a triple force both of their bits.
The remaining support receives only one fixed input when those two bits are wrong. -/

namespace PairRule

variable {X : Type} {H : Set (X → Bool)} {g : Rule X}

theorem triple (h : Works H g) {f : X → Bool} (hf : f ∈ H)
    {i j k : X} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    g i j (f i) (f j) k = f k ∨ g i k (f i) (f k) j = f j ∨ g j k (f j) (f k) i = f i := by
  classical
  have hc : ({i,j,k} : Finset X).card = 3 :=
    Finset.card_triple_eq_three_iff.mpr ⟨ij, ik, jk⟩
  obtain ⟨u, hu, v, hv, huv, good⟩ := h.2 f hf {i,j,k} (by omega)
  have hi := good i (by simp)
  have hj := good j (by simp)
  have hk := good k (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  have hi' := hi
  have hj' := hj
  have hk' := hk
  rw [h.1 u v] at hi' hj' hk'
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first | exact (huv rfl).elim | exact Or.inl hk | exact Or.inl hk' |
      exact Or.inr (Or.inl hj) | exact Or.inr (Or.inl hj') |
      exact Or.inr (Or.inr hi) | exact Or.inr (Or.inr hi')

theorem forced (h : Works H g) {i j k : X} (ij : Rich H i j) (ik : Rich H i k)
    (jk : Rich H j k) (hij : ¬ Active H g i j) (hik : ¬ Active H g i k)
    (t : Bool) (ht : ∀ a b : Bool, ∃ f ∈ H, f i = a ∧ f j = b ∧ f k = t)
    (x y : Bool) : g i j x y k = t := by
  let b := !(g i k false false j)
  let a := !(g j k b t i)
  obtain ⟨f, hf, hi, hj, hk⟩ := ht a b
  have h₃ := triple h hf ij.ne ik.ne jk.ne
  rw [hi, hj, hk] at h₃
  rcases h₃ with eq | eq | eq
  · by_contra hne
    exact hij ⟨ij, k, ik, jk, x, y, a, b, fun e => hne (e.trans eq)⟩
  · apply False.elim
    apply hik
    refine ⟨ik, j, ij, jk.symm, a, t, false, false, ?_⟩
    rw [eq]
    simp [b]
  · simp [a] at eq

end PairRule
