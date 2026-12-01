import Lib.Base

/-! # Finite equations for sections embedded by generators of a dual twist

An ambient tuple has one block per generator and one column per basis vector.
The two terms of each commutativity equation involve only the corresponding two blocks.
These formulas continue to hold over every test algebra, including when the block indices coincide.
-/

noncomputable section
namespace New.WeakNeron.TorsionPolarization.SectionEquations

variable {R S : Type} [CommRing R] [CommRing S] {r a t b : ℕ}

/-- Column number for a generator and a basis coordinate. -/
def col (r a : ℕ) : (Fin r × Fin a) ≃ Fin (r*a) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Row number for a pair of generators, a dual test, and a coefficient. -/
def row (r t b : ℕ) : (Fin r × Fin r × Fin t × Fin b) ≃ Fin (r*(r*(t*b))) :=
  Fintype.equivFinOfCardEq (by simp)

/-- The linear equations expressing pairwise equality in the chosen target basis. -/
def matrix (C : Fin t → Fin r → Fin a → Fin b → R) :
    Matrix (Fin (r*(r*(t*b)))) (Fin (r*a)) R :=
  fun v w ↦
    let z := (row r t b).symm v
    let h := (col r a).symm w
    (if h.1 = z.1 then C z.2.2.1 z.2.1 h.2 z.2.2.2 else 0) -
      (if h.1 = z.2.1 then C z.2.2.1 z.1 h.2 z.2.2.2 else 0)

/-- On a chart where a fixed generator is a unit, the reconstruction vector uses precisely
the basis coordinates of that generator's block. -/
theorem sum_supported (i : Fin r) (x : Fin (r*a) → S) (u : Fin a → S) :
    ∑ w, x w * (if ((col r a).symm w).1 = i then u ((col r a).symm w).2 else 0) =
      ∑ w, x (col r a (i,w)) * u w := by
  classical
  rw [← (col r a).sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  simp [mul_ite]

theorem mulVec_row (C : Fin t → Fin r → Fin a → Fin b → R) (g : R →+* S)
    (x : Fin (r*a) → S) (i l : Fin r) (j : Fin t) (v : Fin b) :
    (((matrix C).map g).mulVec x) (row r t b (i,l,j,v)) =
      (∑ w, x (col r a (i,w)) * g (C j l w v)) -
      ∑ w, x (col r a (l,w)) * g (C j i w v) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, matrix, Equiv.symm_apply_apply,
    map_sub, apply_ite g, map_zero, sub_mul, Finset.sum_sub_distrib]
  congr 1 <;>
    simpa only [mul_comm] using
      sum_supported (a := a) (S := S) _ x (fun w ↦ g (C j _ w v))

/-- The matrix over an arbitrary test ring has exactly the required kernel. -/
theorem mulVec_eq_zero_iff (C : Fin t → Fin r → Fin a → Fin b → R) (g : R →+* S)
    (x : Fin (r*a) → S) :
    ((matrix C).map g).mulVec x = 0 ↔ ∀ (i l : Fin r) (j : Fin t) (v : Fin b),
      (∑ w, x (col r a (i,w)) * g (C j l w v)) =
      ∑ w, x (col r a (l,w)) * g (C j i w v) := by
  constructor
  · intro h i l j v
    apply sub_eq_zero.mp
    rw [← mulVec_row C g x i l j v, h, Pi.zero_apply]
  · intro h
    funext z
    obtain ⟨⟨i,l,j,v⟩, rfl⟩ := (row r t b).surjective z
    exact (mulVec_row C g x i l j v).trans (sub_eq_zero.mpr (h i l j v))

end New.WeakNeron.TorsionPolarization.SectionEquations
