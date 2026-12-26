import Conjectures.TriangleLogSaving.Ou01.General

/- OV02. We use rrnadesuwa's OU01 convention for the linear readings. -/
namespace OV2
open PairErasure Finset
open scoped Classical

def meet (A B : Finset ℕ) : Prop :=
  (A ∩ B).Nonempty ∧ (A \ B).Nonempty ∧ (B \ A).Nonempty

def eqD (w v : ℕ → ℝ) := ∀ x ∈ D, w x = v x

def same (T : Finset (Finset ℕ)) (w v : ℕ → ℝ) :=
  ∀ C ∈ T, (obs C w)^2 = (obs C v)^2

noncomputable def diff (T : Finset (Finset ℕ)) (w v : ℕ → ℝ) :=
  T.filter fun C => obs C w ≠ obs C v

def exactAt (T F : Finset (Finset ℕ)) : Prop :=
  ∃ w v, Pos w ∧ Pos v ∧ ¬eqD w v ∧ same T w v ∧ diff M w v = F

end OV2
