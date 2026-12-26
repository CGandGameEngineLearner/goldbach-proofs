import Conjectures.TriangleLogSaving.Ra01.BoardScore
import Conjectures.TriangleLogSaving.Ra01.Evaluate

namespace RAOne.LB
noncomputable section
open Finset Table Ra05Graph Ra05Data
variable {k m s n : ℕ} (G : Fin n → Fin n → Bool)
  (u : Ports k s ≃ Fin m) {C : Finset (Fin n)}
  (c : Fin k ≃ ↥C) (f : Fin m ≃ Outside C)

lemma sum_centers {α : Type} [AddCommMonoid α] (g : Fin n → α) :
    (∑ i, g (c i)) = ∑ i ∈ C, g i := by
  rw [sum_subtype C (p := fun i => i ∈ C) (fun _ => Iff.rfl)]
  exact Fintype.sum_equiv c _ _ (fun _ => rfl)
lemma sum_outside {α : Type} [AddCommMonoid α] (g : Fin n → α) :
    (∑ i, g (f i)) = ∑ i ∈ univ \ C, g i := by
  rw [sum_subtype (univ \ C) (p := fun i => i ∉ C) (by simp)]
  exact Fintype.sum_equiv f _ _ (fun _ => rfl)

def grid (i : Fin k) (j : Fin m) := G (c i) (f j)

lemma grid_board : board u (grid G c f) = entries G u c f := by
  funext i j
  obtain ⟨a,rfl⟩ := u.surjective i
  rcases a with b | (b | b) <;> simp [board,onRows,grid,entries]
lemma grid_deg (i : Fin k) :
    activeDeg (grid G c f) i = dW G (univ \ C) (c i) := (outDeg_eq G _ f).symm
lemma grid_col (sym : ∀ i j, G i j = G j i) (j : Fin m) :
    colDeg (grid G c f) j = dW G C (f j) := by
  rw [dW,card_filter,← sum_centers c]
  refine sum_congr rfl fun i _ => ?_
  rw [grid,bit,sym]
lemma grid_both (sym : ∀ i j, G i j = G j i) (j l : Fin m) :
    shared (grid G c f) j l = common G C (f j) (f l) := by
  have he : C ∩ nbr G (f j) ∩ nbr G (f l) =
      C.filter (fun i => G i (f j) = true ∧ G i (f l) = true) := by
    ext i
    simp [nbr, sym (f j) i,sym (f l) i]
  rw [common,he,card_filter,← sum_centers c]
  refine sum_congr rfl fun i _ => ?_
  simp only [grid,bit]
  by_cases hj : G (c i) (f j) = true <;> by_cases hl : G (c i) (f l) = true <;> simp [hj,hl]

namespace Rule
variable (R : Rule ℝ k m s)
def graphScore (C : Finset (Fin n)) :=
  (∑ i ∈ univ \ C, ∑ j ∈ univ \ C,
    (R.outer (dW G C i) (dW G C j)).eval (common G C i j) ((common G C i j)^2)) +
  ∑ i ∈ C, ∑ j ∈ univ \ C,
    (R.inner (dW G (univ \ C) i) (dW G C j)).eval (bit (G i j)) 0

lemma grid_eq (sym : ∀ i j, G i j = G j i) :
    R.boardScore (grid G c f) = R.graphScore G C := by
  simp only [graphScore,boardScore,grid_col G c f sym,grid_both G c f sym,grid_deg, grid,
    ← sum_outside f, ← sum_centers c]

theorem graph_total (M : List ℕ) (z : Fin n) (hk : 1 ≤ k) (hm : n-k = m)
    (hb : (n-1).choose k * (n*n) * (1+k+k^2) < base)
    (irr : ∀ i, gFn M n i i = false)
    (sym : ∀ i j, gFn M n i j = gFn M n j i)
    (U : Rule ℚ k m s) {O I : ℕ}
    (ho : sweep M n k z.val true n = O) (hi : sweep M n k z.val false n = I) :
    (U.totalQ O I : ℝ) = ∑ C ∈ eligible z k, U.toReal.graphScore (gFn M n) C := by
  rw [U.totalQ_eq, decode_outer M z k hb ho, decode_inner M z hk hm hb irr sym hi,
    ← sum_add_distrib]
  rfl

end Rule
end
end RAOne.LB
