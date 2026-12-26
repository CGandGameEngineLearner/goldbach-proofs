import Conjectures.TriangleLogSaving.Ra01.Scalars

/-! Average within the two copies of a row, and over all the free rows. -/
namespace RAOne.LB
noncomputable section
open Finset
variable {k s m : ℕ} (u : Ports k s ≃ Fin m)

def free (a : Fin s) := u (.inr (.inr a))
def onRows {α : Type} (v : Fin k → α) (b : α) (i : Fin m) : α :=
  match u.symm i with
  | .inl a => v a
  | .inr (.inl a) => v a
  | .inr (.inr _) => b

theorem by_row (P : Fin m → Prop)
    (h1 : ∀ a, P (left u a)) (h2 : ∀ a, P (right u a))
    (h3 : ∀ a, P (free u a)) (i : Fin m) : P i := by
  obtain ⟨x,rfl⟩ := u.surjective i
  rcases x with a | (a | a)
  · exact h1 a
  · exact h2 a
  · exact h3 a

lemma sum_rows {α : Type} [AddCommMonoid α] (g : Fin m → α) :
    ∑ i, g i = (∑ a, g (left u a)) + ((∑ a, g (right u a)) + ∑ a, g (free u a)) := by
  rw [← Fintype.sum_equiv u (fun i => g (u i)) g (fun _ => rfl),
    Fintype.sum_sum_type,Fintype.sum_sum_type]
  rfl

lemma sum_copy (f : Fin m → ℝ) (g : Fin k → ℝ) (b : ℝ)
    (h1 : ∀ a, f (left u a) = g a) (h2 : ∀ a, f (right u a) = g a)
    (h3 : ∀ a, f (free u a) = b) :
    (∑ i, f i) = 2 * (∑ a, g a) + s*b := by
  rw [sum_rows u]
  simp only [h1,h2,h3,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

def H := onRows u (fun a => onRows u (fun b => if a = b then (1:ℝ)/2 else 0) 0)
  (onRows u (fun _ => (0:ℝ)) (1/(s:ℝ)))

lemma Hnn (i j : Fin m) : 0 ≤ H u i j := by
  obtain ⟨x,rfl⟩ := u.surjective i
  obtain ⟨y,rfl⟩ := u.surjective j
  rcases x with a | (a | a) <;> rcases y with c | (c | c) <;>
    simp [H,onRows] <;> positivity

lemma Hsym (i j : Fin m) : H u i j = H u j i := by
  obtain ⟨x,rfl⟩ := u.surjective i
  obtain ⟨y,rfl⟩ := u.surjective j
  rcases x with a | (a | a) <;> rcases y with c | (c | c) <;>
    simp [H,onRows,eq_comm]

lemma Hrow : ∀ i, rowsum (H u) i = 1 := by
  apply by_row u
  · intro a
    rw [rowsum, sum_rows u]
    simp [H,onRows,left,right,free]
    norm_num
  · intro a
    rw [rowsum, sum_rows u]
    simp [H,onRows,left,right,free]
    norm_num
  · intro a
    have hs : (s:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt a.isLt)
    rw [rowsum, sum_rows u]
    simp [H,onRows,left,right,free,hs]

lemma blocks_rows (g : Fin k → Fin m → ℝ) (b : Fin m → ℝ) :
    Blocks (onRows u g b) (H u) := by
  refine ⟨Hnn u,Hsym u,Hrow u,?_⟩
  intro i j
  obtain ⟨x,rfl⟩ := u.surjective i
  obtain ⟨y,rfl⟩ := u.surjective j
  rcases x with a | (a | a) <;> rcases y with c | (c | c) <;>
    simp [H,onRows] <;> intro h <;> rw [h]

lemma size_H : size (H u) = (k:ℝ) + s/(s:ℝ) := by
  have hd (i : Fin m) : ∑ j, H u i j ^ 2 = H u i i := by
    have h (j : Fin m) : H u i j ^ 2 = H u i i * H u i j := by
      obtain ⟨x,rfl⟩ := u.surjective i
      obtain ⟨y,rfl⟩ := u.surjective j
      rcases x with a | (a | a) <;> rcases y with c | (c | c) <;>
        simp [H,onRows,sq]
    simp only [h, ← mul_sum, show (∑ j, H u i j) = 1 from Hrow u i,mul_one]
  simp only [size,hd]
  rw [sum_rows u]
  simp [H,onRows,left,right,free]
  ring

end
end RAOne.LB
