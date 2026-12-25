module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Length
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.AppIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open Matrix
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.PreorderBlockTheory

variable {C R : Type} [Preorder C] [Preorder R] [Fintype C] [Fintype R] (r : PreorderMatrixColTagData C R)
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

open Classical in
def mvPolynomialInProof_507 (R : Type) (a : C) : MatrixAttributeFromColsData C R := ⟨fun c => if c = a then 1 else 0, 0⟩
open Classical in
def mvPolynomialInProof_107 (C : Type) (b : R) : MatrixAttributeFromColsData C R := ⟨fun _ => 1, of fun k _ => if k = b then 1 else 0⟩

theorem monotoneInProof_42 : Monotone (mvPolynomialInProof_507 R : C → MatrixAttributeFromColsData C R) := by
  classical
  intro a a' h
  refine ⟨single a' a 1, 0, fun c' c e => ?_, by simp, ?_, by simp [mvPolynomialInProof_507]⟩
  · obtain ⟨rfl, rfl⟩ : a' = c' ∧ a = c := by simpa [single_apply] using e
    exact h
  · ext c
    by_cases e : a = c <;> simp [mvPolynomialInProof_507, vecMul, dotProduct, single_apply, e, eq_comm (a := c)]

theorem monotoneMvPolynomial_9 : Monotone (mvPolynomialInProof_107 C : R → MatrixAttributeFromColsData C R) := by
  classical
  intro b b' h
  refine ⟨1, single b' b 1, cBound_11, fun k' k e => ?_, vecMul_one _, ?_⟩
  · obtain ⟨rfl, rfl⟩ : b' = k' ∧ b = k := by simpa [single_apply] using e
    exact h
  · ext k c
    by_cases e : k = b'
    · subst k
      simp [mvPolynomialInProof_107, Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply]
    · simp [mvPolynomialInProof_107, Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply,
        e, Ne.symm e]

theorem mvPolynomialEqZero_49 (a : ι → C) : algebraMapIdentity r (mvPolynomialInProof_507 R ∘ a) = 0 := by
  have : isIntegralToSubring (mvPolynomialInProof_507 R ∘ a) = 0 := by
    ext x y
    simp [isIntegralToSubring, mvPolynomialInProof_507]
  rw [algebraMapIdentity, this, r.zero]

section split
variable [DecidableEq ι] [DecidableEq κ] (a : ι → C) (b : κ → R) (t : Matrix κ ι ℚ)

def valuationLtOne_7 : Matrix ((ι ⊕ κ) × R ⊕ κ × R) ((ι ⊕ κ) × C) ℚ :=
  fromRows (isIntegralToSubring (Sum.elim (mvPolynomialInProof_507 R ∘ a) (mvPolynomialInProof_107 C ∘ b))) (matrixAckMembership (Sum.elim (mvPolynomialInProof_507 R ∘ a) (mvPolynomialInProof_107 C ∘ b)) (fromCols t 1))
def matrixInProof_15 : Matrix (κ ⊕ κ × R ⊕ κ × R) (ι ⊕ κ × C) ℚ :=
  fromBlocks t 0 0 (fromRows (isIntegralToSubring (mvPolynomialInProof_107 C ∘ b)) (matrixAckMembership (mvPolynomialInProof_107 C ∘ b) 1))

theorem elimBound_14 : r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (valuationLtOne_7 a b t) ≤
    r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd) (matrixInProof_15 (C := C) b t) := by
  classical
  refine mulLeMax r
    (of fun x y => match x, y with
      | .inl (.inr k, s), .inl k' => if k = k' ∧ s = b k then -1 else 0
      | .inl (.inr k, s), .inr (.inr z) => if z = (k, s) ∧ s = b k then 1 else 0
      | .inr z, .inr (.inr z') => if z = z' then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | .inl i, (.inl i', c) => if i = i' ∧ c = a i then 1 else 0
      | .inr (k, c'), (.inl i, c) => if c' = c ∧ c = a i then t k i else 0
      | .inr z, (.inr k, c) => if z = (k, c) then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (⟨i | k, s⟩ | z) (k' | z' | z') h <;> simp at h ⊢
    · simp [h.1 ▸ h.2]
    · simp [h.1]
    · simp [h]
  · rintro (i | ⟨k, c'⟩) ⟨i' | k', c⟩ h <;> simp at h ⊢
    · exact h.2.le
    · exact h.1.ge
    · exact h.2.ge
  · ext (⟨i | k, s⟩ | ⟨k, s⟩) ⟨i' | k', c⟩ <;>
      simp [valuationLtOne_7, matrixInProof_15, Matrix.mul_apply, isIntegralToSubring,
        matrixAckMembership, mvPolynomialInProof_507, mvPolynomialInProof_107,
        Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.one_apply, ite_and] <;>
      grind

theorem elimMatrix_5 : r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd) (matrixInProof_15 (C := C) b t) ≤
    r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (valuationLtOne_7 a b t) := by
  classical
  refine mulLeMax r
    (of fun x y => match x, y with
      | .inl k, .inl z => if z = (.inr k, b k) then -1 else 0
      | .inl k, .inr z => if z = (k, b k) then 1 else 0
      | .inr (.inl (k, s)), .inr z => if z = (k, s) ∧ s = b k then 1 else 0
      | .inr (.inr z), .inr z' => if z = z' then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | (.inl i, c), .inl i' => if i = i' ∧ c = a i then 1 else 0
      | (.inr k, c), .inl i => if c = a i then -t k i else 0
      | (.inr k, c), .inr z => if z = (k, c) then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (k | ⟨k, s⟩ | z) (z' | z') h <;> simp at h ⊢
    · simp [h]
    · simp [h]
    · simp [h.1]
    · simp [h]
  · rintro ⟨i | k, c⟩ (i' | z) h <;> simp at h ⊢
    · simp [h.2, h.1]
    · exact h.1.ge
    · simp [h]
  · ext (k | ⟨k, s⟩ | ⟨k, s⟩) (i' | ⟨k', c⟩) <;>
      simp [valuationLtOne_7, matrixInProof_15, Matrix.mul_apply, isIntegralToSubring,
        matrixAckMembership, mvPolynomialInProof_507, mvPolynomialInProof_107,
        Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.one_apply, ite_and]
    grind

theorem elimEqMvPolynomial_2 : lengthInProof r (Sum.elim (mvPolynomialInProof_507 R ∘ a) (mvPolynomialInProof_107 C ∘ b)) (fromCols t 1) =
    r.N b a t + lengthInProof r (mvPolynomialInProof_107 C ∘ b) (1 : Matrix κ κ ℚ) := by
  have h : submoduleMembership_2 r (Sum.elim (mvPolynomialInProof_507 R ∘ a) (mvPolynomialInProof_107 C ∘ b)) (fromCols t 1) =
      r.N b a t + submoduleMembership_2 r (mvPolynomialInProof_107 C ∘ b) (1 : Matrix κ κ ℚ) :=
    (le_antisymm (elimBound_14 r a b t) (elimMatrix_5 r a b t)).trans (r.block _ _ _ _ _ _ 0).1
  rw [← NNReal.coe_inj]
  simp only [NNReal.coe_add, submoduleMembershipIdentity, h, elimEqAdd_5, mvPolynomialEqZero_49, zero_add]
  ring
end split

theorem hcolsMatrix_2 : Nonempty (PreorderSubMonotoneTagData r) := by
  classical
  obtain ⟨M, U, hU, -, hlg⟩ := (rankBoundElimIdentity r).surjectiveEqRel
  have hcols : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (τ : ι → MatrixAttributeFromColsData C R) (t : Matrix κ ι ℚ),
      FiniteMassSubmoduleSystem.rank (M := M) (detNeZero_2 t (U ∘ τ)) = lengthInProof r τ t := fun τ t => by
    rw [detNeZero_2, Finset.sup_univ_eq_iSup]
    exact hlg τ t
  refine ⟨⟨M.toCompleteMeasuredSubmoduleSystem, U ∘ mvPolynomialInProof_507 R, U ∘ mvPolynomialInProof_107 C, hU.comp monotoneInProof_42, hU.comp monotoneMvPolynomial_9, fun a b p q => ?_⟩⟩
  rw [← Matrix.one_mul p, ← comapSubmoduleEqMul, ← matrixIdentity_65, ← M.rel_map, mulIdentity_217, Matrix.one_mul,
    ← ENNReal.toReal_eq_toReal_iff' (FiniteMassSubmoduleSystem.relDistinct _ _) ENNReal.coe_ne_top, FiniteMassSubmoduleSystem.relEqSub le_sup_right,
    ← matrixIdentity_68, Function.comp_assoc, Function.comp_assoc, ← Sum.comp_elim, hcols, hcols, elimEqMvPolynomial_2]
  simp

end ArithmeticProofFramework.FlatRealization.PreorderBlockTheory
