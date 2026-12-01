import Lib.Shimura.Uniformisation.Square
import New.Derivatives.Vacuum.IdempotentKernel

/-!
# Powers of an abelian scheme and endomorphisms given by matrices

For an object `X` over a scheme `S` this file defines the powers `X^(m+1)` as iterated products
(`New.powObj X m`), with their projections `New.powProj` and tuples `New.powTuple`. The powers of
an abelian scheme are abelian schemes. If a ring `O` acts on the abelian scheme `X`, a square
matrix `a` over `O` gives the endomorphism `New.matEnd a` of the power, which on points sends
`(x_j)` to `(∑ j, a i j • x_j)`; it is a homomorphism, additive in `a`, and
`matEnd (a * b) = matEnd b ≫ matEnd a`.

With `New.exists_idempotentKernel_action` this gives the tensor product `M ⊗ X` of an abelian
scheme with a finite projective module `M` over `O`, as the kernel of the idempotent matrix of a
presentation of `M`, over an arbitrary locally noetherian base.
-/

noncomputable section

namespace New

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

variable {S : Scheme} (X : Over S)

/-- The power `X^(m+1)` of an object over `S`, as an iterated product. -/
def powObj : ℕ → Over S
  | 0 => X
  | m + 1 => X ⊗ powObj m

variable {X}

/-- The projections of the power `X^(m+1)`. -/
def powProj : ∀ m : ℕ, Fin (m + 1) → (powObj X m ⟶ X)
  | 0, _ => 𝟙 X
  | m + 1, j => Fin.cases (fst X (powObj X m)) (fun j' ↦ snd X (powObj X m) ≫ powProj m j') j

/-- The morphism to the power `X^(m+1)` with given components. -/
def powTuple {T : Over S} : ∀ m : ℕ, (Fin (m + 1) → (T ⟶ X)) → (T ⟶ powObj X m)
  | 0, f => f 0
  | m + 1, f => lift (f 0) (powTuple m fun j ↦ f j.succ)

lemma powProj_zero (j : Fin 1) : powProj (X := X) 0 j = 𝟙 X := rfl

@[simp]
lemma powProj_succ_zero (m : ℕ) : powProj (X := X) (m + 1) 0 = fst X (powObj X m) := rfl

@[simp]
lemma powProj_succ_succ (m : ℕ) (j : Fin (m + 1)) :
    powProj (X := X) (m + 1) j.succ = snd X (powObj X m) ≫ powProj m j := rfl

lemma powTuple_zero {T : Over S} (f : Fin 1 → (T ⟶ X)) : powTuple 0 f = f 0 := rfl

@[simp]
lemma powTuple_succ {T : Over S} (m : ℕ) (f : Fin (m + 2) → (T ⟶ X)) :
    powTuple (m + 1) f = lift (f 0) (powTuple m fun j ↦ f j.succ) := rfl

@[simp]
lemma powTuple_proj {T : Over S} (m : ℕ) (f : Fin (m + 1) → (T ⟶ X)) (j : Fin (m + 1)) :
    powTuple m f ≫ powProj m j = f j := by
  induction m with
  | zero =>
    obtain rfl : j = 0 := Fin.eq_zero j
    exact Category.comp_id (f 0)
  | succ m ih =>
    cases j using Fin.cases with
    | zero => exact lift_fst (f 0) (powTuple m fun j ↦ f j.succ)
    | succ j =>
      exact (lift_snd_assoc (f 0) (powTuple m fun j ↦ f j.succ) (powProj m j)).trans (ih _ j)

/-- Morphisms to a power are determined by their components. -/
lemma pow_hom_ext {T : Over S} (m : ℕ) {a b : T ⟶ powObj X m}
    (h : ∀ j, a ≫ powProj m j = b ≫ powProj m j) : a = b := by
  induction m with
  | zero =>
    exact ((Category.comp_id (Y := X) a).symm.trans (h 0)).trans (Category.comp_id (Y := X) b)
  | succ m ih =>
    apply CartesianMonoidalCategory.hom_ext
    · exact h 0
    · exact ih fun j ↦ (Category.assoc a (snd X (powObj X m)) (powProj m j)).trans
        ((h j.succ).trans (Category.assoc b (snd X (powObj X m)) (powProj m j)).symm)

/-- The powers of an abelian scheme are abelian schemes. -/
instance isAbelianScheme_powObj [IsAbelianScheme X] : ∀ m : ℕ, IsAbelianScheme (powObj X m)
  | 0 => inferInstanceAs (IsAbelianScheme X)
  | m + 1 =>
    letI := isAbelianScheme_powObj m
    IsAbelianScheme.prod (A := X) (B := powObj X m)

section Additive

variable [IsAbelianScheme X]

/-- The projections of a power are homomorphisms. -/
instance isAdditive_powProj : ∀ (m : ℕ) (j : Fin (m + 1)), IsAdditive (powProj (X := X) m j)
  | 0, _ => inferInstanceAs (IsAdditive (𝟙 X))
  | m + 1, j => by
    cases j using Fin.cases with
    | zero => exact inferInstanceAs (IsAdditive (fst X (powObj X m)))
    | succ j =>
      have := isAdditive_powProj m j
      exact inferInstanceAs (IsAdditive (snd X (powObj X m) ≫ powProj m j))

/-- Composition distributes over finite sums of points. -/
lemma comp_finsetSum {T T' : Over S} {ι : Type*} (x : T' ⟶ T) (f : ι → (T ⟶ X)) (s : Finset ι) :
    x ≫ ∑ j ∈ s, f j = ∑ j ∈ s, x ≫ f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonObj.comp_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, comp_add, ih]

end Additive

section Matrix

variable [IsAbelianScheme X] {O : Type} [Ring O] [ModuleObj O X] {m : ℕ}

/-- The endomorphism of the power `X^(m+1)` given by a matrix over a ring acting on `X`. -/
def matEnd (a : Matrix (Fin (m + 1)) (Fin (m + 1)) O) : powObj X m ⟶ powObj X m :=
  powTuple m fun i ↦ ∑ j, a i j • powProj m j

@[simp]
lemma matEnd_proj (a : Matrix (Fin (m + 1)) (Fin (m + 1)) O) (i : Fin (m + 1)) :
    matEnd (X := X) a ≫ powProj m i = ∑ j, a i j • powProj m j :=
  powTuple_proj m _ i

/-- On points, the endomorphism of a matrix acts on the components by the matrix. -/
lemma comp_matEnd_proj {T : Over S} (x : T ⟶ powObj X m)
    (a : Matrix (Fin (m + 1)) (Fin (m + 1)) O) (i : Fin (m + 1)) :
    (x ≫ matEnd a) ≫ powProj m i = ∑ j, a i j • (x ≫ powProj m j) := by
  rw [Category.assoc, matEnd_proj, comp_finsetSum]
  simp

/-- The endomorphism of a product of matrices is the composite, in the order of the action on
points. -/
lemma matEnd_mul (a b : Matrix (Fin (m + 1)) (Fin (m + 1)) O) :
    matEnd (X := X) (a * b) = matEnd b ≫ matEnd a := by
  refine pow_hom_ext m fun i ↦ ?_
  rw [matEnd_proj, comp_matEnd_proj]
  simp only [matEnd_proj, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

/-- The endomorphism of the identity matrix is the identity. -/
@[simp]
lemma matEnd_one : matEnd (X := X) (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) O) = 𝟙 _ := by
  refine pow_hom_ext m fun i ↦ ?_
  rw [matEnd_proj, Category.id_comp]
  simp [Matrix.one_apply, ite_smul]

/-- The endomorphism of a matrix is a homomorphism. -/
instance isAdditive_matEnd (a : Matrix (Fin (m + 1)) (Fin (m + 1)) O) :
    IsAdditive (matEnd (X := X) a) := by
  refine isAdditive_of_universal (pow_hom_ext m fun i ↦ ?_)
  rw [comp_matEnd_proj, add_comp, comp_matEnd_proj, comp_matEnd_proj]
  simp [add_comp, smul_add, Finset.sum_add_distrib]

/-- The endomorphism of a sum of matrices is the sum of the endomorphisms. -/
lemma matEnd_add (a b : Matrix (Fin (m + 1)) (Fin (m + 1)) O) :
    matEnd (X := X) (a + b) = matEnd a + matEnd b := by
  refine pow_hom_ext m fun i ↦ ?_
  rw [add_comp, matEnd_proj, matEnd_proj, matEnd_proj]
  simp [add_smul, Finset.sum_add_distrib]

/-- A tuple of points followed by the endomorphism of a matrix is the tuple of the linear
combinations given by the rows of the matrix. -/
lemma powTuple_comp_matEnd {T : Over S} (f : Fin (m + 1) → (T ⟶ X))
    (a : Matrix (Fin (m + 1)) (Fin (m + 1)) O) :
    powTuple m f ≫ matEnd a = powTuple m fun i ↦ ∑ j, a i j • f j := by
  refine pow_hom_ext m fun i ↦ ?_
  rw [comp_matEnd_proj, powTuple_proj]
  simp

end Matrix

section Points

variable [IsAbelianScheme X] {m : ℕ} {T : Over S}

omit [IsAbelianScheme X] in
/-- A point of a power is the tuple of its components. -/
lemma powTuple_comp_proj (x : T ⟶ powObj X m) : powTuple m (fun j ↦ x ≫ powProj m j) = x :=
  pow_hom_ext m fun j ↦ powTuple_proj m _ j

/-- The tuple of a sum of families of points is the sum of the tuples. -/
lemma powTuple_add (f g : Fin (m + 1) → (T ⟶ X)) :
    powTuple m (f + g) = powTuple m f + powTuple m g := by
  refine pow_hom_ext m fun j ↦ ?_
  rw [add_comp, powTuple_proj, powTuple_proj, powTuple_proj]
  rfl

/-- The tuple of the zero points is the zero point. -/
lemma powTuple_zero' : powTuple m (0 : Fin (m + 1) → (T ⟶ X)) = 0 := by
  refine pow_hom_ext m fun j ↦ ?_
  rw [powTuple_proj, AddMonObj.zero_comp]
  rfl

end Points

end New
