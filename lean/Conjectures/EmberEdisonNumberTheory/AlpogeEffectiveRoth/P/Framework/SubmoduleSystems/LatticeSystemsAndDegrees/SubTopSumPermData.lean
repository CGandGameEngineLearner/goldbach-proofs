module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.ArakelovDegree
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SIdentity

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace ArithmeticGaussianGeometry
open SubmoduleSystem.Sub
variable {A : ArithmeticGaussianGeometry} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem iffSub {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} :
    x ∈ (reindexSubspace e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  have key : ∀ z : ι → A.M.W, ArithmeticProofFramework.arithmeticAction A.M.W (reindexMatrix ℚ e) z = fun k => z (e.symm k) :=
    arithmeticActionIdentity_10 e.symm _ (by simp [reindexMatrix]) fun k i hi => by simpa [reindexMatrix, ← Equiv.eq_symm_apply] using hi
  refine ⟨fun ⟨z, hz, e'⟩ => ?_, fun h => ⟨_, h, ?_⟩⟩
  · rw [← e', key]; simpa using hz
  · rw [key]; simp

private theorem flatIffElim {S : A.M.Sub (ι ⊕ κ)} {x : κ → A.M.W} :
    x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  have key : ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ (inclRightMatrix ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
    classical
    ext (j | j) <;> simp [arithmeticActionEqSum, inclRightMatrix, Sum.inr.injEq]
  rw [submoduleSystemIffArithmeticAction, key]

private theorem castRingHomIffElim {S : A.M.Sub (ι ⊕ κ)} {x : ι → A.M.W} :
    x ∈ (firstProjection S).1 ↔ ∃ z ∈ S.1, (fun i => z (.inl i)) = x := by
  have key : ∀ z : ι ⊕ κ → A.M.W, ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ (projLeftMatrix ι κ)) z = fun i => z (.inl i) :=
    arithmeticActionIdentity_10 Sum.inl _ (by simp [projLeftMatrix]) (by simp +contextual [projLeftMatrix])
  simp only [specIffTop, key]

private def matrixInProof_662 [DecidableEq ι] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) ι ℤ := Matrix.fromRows t 1
private def matrixInProof_521 [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) (ι ⊕ κ) ℤ :=
  Matrix.fromBlocks t (-1) 1 0

omit [Fintype κ] in
private theorem injectiveMatrix_22 [DecidableEq ι] (t : Matrix κ ι ℤ) : Function.Injective (matrixInProof_662 t).mulVec := by
  intro x y h
  funext i
  simpa [matrixInProof_662, Matrix.fromRows_mulVec] using congrFun h (.inr i)

private theorem injectiveMatrix_25 [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) :
    Function.Injective (matrixInProof_521 t).mulVec := by
  intro x y h
  have h₁ : x ∘ Sum.inl = y ∘ Sum.inl := funext fun i => by
    simpa [matrixInProof_521, Matrix.fromBlocks_mulVec] using congrFun h (.inr i)
  have h₂ : x ∘ Sum.inr = y ∘ Sum.inr := funext fun k => by
    simpa [matrixInProof_521, Matrix.fromBlocks_mulVec, h₁, Matrix.neg_mulVec] using congrFun h (.inl k)
  rw [← Sum.elim_comp_inl_inr x, h₁, h₂, Sum.elim_comp_inl_inr]

omit [Fintype ι] in
private theorem matrixEqOne_10 [DecidableEq ι] : intMatrixCast ℚ (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

omit [Fintype κ] in
private theorem arithmeticActionEqElim_3 [DecidableEq ι] (t : Matrix κ ι ℤ) (x : ι → A.M.W) :
    ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ (matrixInProof_662 t)) x = Sum.elim (ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ t) x) x := by
  rw [matrixInProof_662, intMatrixCast, Matrix.fromRows_map, arithmeticActionEqElim, ← intMatrixCast, ← intMatrixCast, matrixEqOne_10, arithmeticActionEqEval]

private theorem arithmeticActionEqElim_5 [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (x : ι ⊕ κ → A.M.W) :
    ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ (matrixInProof_521 t)) x =
      Sum.elim (ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ t) (fun i => x (.inl i)) - fun k => x (.inr k)) fun i => x (.inl i) := by
  have e : intMatrixCast ℚ (matrixInProof_521 t) = Matrix.fromBlocks (intMatrixCast ℚ t) (-1) 1 0 := by
    ext (k | i) (i' | k') <;> simp [matrixInProof_521, Matrix.one_apply]
  rw [e, arithmeticActionEqElim_2, arithmeticActionIdentity_11, arithmeticActionEqEval, arithmeticActionEqEval, arithmeticActionEqZero, add_zero, sub_eq_add_neg]

private theorem elimEqEvalDistinct [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    firstProjection (rationalImage (matrixInProof_662 t) S) = rationalImage t S := by
  refine aEqB fun y => ?_
  rw [castRingHomIffElim]
  exact ⟨fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, by rw [← e', ← e, arithmeticActionEqElim_3]; rfl⟩,
    fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, by rw [arithmeticActionEqElim_3, e]; rfl⟩⟩

private theorem flatEqSubmoduleSystem [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    flat (rationalImage (matrixInProof_521 t) (directSumSubspace S S')) = S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast ℚ t) S' := by
  refine aEqB fun x => ?_
  rw [flatIffElim, iffIff, submoduleSystemIffArithmeticAction, specIffTop]
  constructor
  · rintro ⟨z, ⟨hz, hz'⟩, e⟩
    rw [arithmeticActionEqElim_5] at e
    have e₁ : (fun i => z (.inl i)) = x := funext fun i => congrFun e (.inr i)
    have e₂ : ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ t) (fun i => z (.inl i)) = fun k => z (.inr k) :=
      sub_eq_zero.1 (funext fun k => congrFun e (.inl k))
    rw [← e₁, e₂]
    exact ⟨hz, hz'⟩
  · rintro ⟨hx, hx'⟩
    refine ⟨Sum.elim x (ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ t) x), ⟨hx, hx'⟩, ?_⟩
    rw [arithmeticActionEqElim_5]
    simp

private theorem evalDistinctIdentity_11 [DecidableEq ι] (S S' : A.M.Sub ι) :
    rationalImage (Matrix.fromCols 1 1) (directSumSubspace S S') = S ⊔ S' := by
  have key : ∀ z : ι ⊕ ι → A.M.W, ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1)) z =
      (fun i => z (.inl i)) + fun i => z (.inr i) := fun z => by
    rw [intMatrixCast, Matrix.fromCols_map, arithmeticActionIdentity_6, ← intMatrixCast, matrixEqOne_10, arithmeticActionEqEval, arithmeticActionEqEval]
  refine aEqB fun x => ?_
  rw [addIff_3, specIffTop]
  exact ⟨fun ⟨z, hz, e⟩ => ⟨_, hz.1, _, hz.2, by rw [← e, key]; rfl⟩,
    fun ⟨y, hy, y', hy', e⟩ => ⟨Sum.elim y y', ⟨hy, hy'⟩, by rw [key, ← e]; rfl⟩⟩

private theorem isUnitIdentity_4 (t : Matrix κ ι ℚ) : ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • intMatrixCast ℚ t' :=
  ⟨(t.den : ℚ)⁻¹, t.num, (inv_ne_zero (Nat.cast_ne_zero.2 t.den_ne_zero)).isUnit, t.inv_denom_smul_num.symm⟩

structure SubTopSumPermData (Q : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop) : Prop where
  top : Q Unit ⊤
  sum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {S' : A.M.Sub κ}, Q ι S → Q κ S' →
    Q (ι ⊕ κ) (directSumSubspace S S')
  perm : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) {S : A.M.Sub ι}, Q ι S → Q κ (reindexSubspace e S)
  evalDistinct : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) {S : A.M.Sub ι},
    Function.Injective g.mulVec → Q ι S → Q κ (rationalImage g S)
  flat : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)}, Q (ι ⊕ κ) S → Q κ (flat S)
  elimInProof_3 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)}, Q (ι ⊕ κ) S → Q ι (firstProjection S)

namespace SubTopSumPermData
variable {Q : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop} (hQ : SubTopSumPermData Q)
include hQ

theorem flatPerm [IsEmpty κ] (S : A.M.Sub κ) : Q κ S := by
  have := hQ.flat (hQ.perm (Equiv.sumEmpty Unit κ).symm hQ.top)
  rwa [sIdentity_2 (ArithmeticGaussianGeometry.flat _) S] at this

theorem evalDistinctMatrix (ι : Type) [Fintype ι] : Q ι ⊥ := by
  have := hQ.evalDistinct (0 : Matrix ι Empty ℤ) (Function.injective_of_subsingleton _) (hQ.flatPerm ⊥)
  rwa [ArithmeticGaussianGeometry.rationalImage, SubmoduleSystem.Sub.subEqBot_2] at this

theorem subIffOfTrue (e : ι ≃ κ) (h : Q ι ⊤) : Q κ ⊤ := by
  have e' : ArithmeticGaussianGeometry.reindexSubspace e (⊤ : A.M.Sub ι) = ⊤ := aEqB fun x => iff_of_true (iffSub.2 (xMemSub _)) (xMemSub x)
  exact e' ▸ hQ.perm e h

theorem coneInProof_10 (ι : Type) [Fintype ι] : Q ι ⊤ := by
  refine Fintype.induction_empty_option (P := fun ι _ => Q ι ⊤)
    (fun α β _ e h => @subIffOfTrue _ _ _ (Fintype.ofEquiv β e.symm) _ _ hQ e h) (hQ.flatPerm ⊤)
    (fun α _ h => ?_) ι
  have := hQ.sum h hQ.top
  rw [directSumSubspace, subEqTop_11] at this
  exact hQ.subIffOfTrue (Equiv.optionEquivSumPUnit α).symm this

theorem evalDistinct_15 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : Q ι S) : Q κ (ArithmeticGaussianGeometry.rationalImage t S) := by
  classical
  exact elimEqEvalDistinct t S ▸ hQ.elimInProof_3 (hQ.evalDistinct _ (injectiveMatrix_22 t) h)

theorem submoduleSystemSub_4 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : Q ι S) (h' : Q κ S') :
    Q ι (S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast ℚ t) S') := by
  classical
  exact flatEqSubmoduleSystem t S S' ▸ hQ.flat (hQ.evalDistinct _ (injectiveMatrix_25 t) (hQ.sum h h'))

theorem genBot {𝒰 : Set (A.M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, Q Unit U) {S : A.M.Sub ι} (h : SubmoduleSystem.GeneratedBy 𝒰 ι S) :
    Q ι S := by
  classical
  induction h with
  | gen h => exact h𝒰 _ h
  | bot ι => exact hQ.evalDistinctMatrix ι
  | inf _ _ h h' =>
    have := hQ.submoduleSystemSub_4 1 h h'
    rwa [matrixEqOne_10, comapIffValuation_4] at this
  | sup _ _ h h' =>
    rw [← evalDistinctIdentity_11]
    exact hQ.evalDistinct_15 _ (hQ.sum h h')
  | map t _ h =>
    obtain ⟨c, t', hc, rfl⟩ := isUnitIdentity_4 t
    rw [smulMemMapSmulEq hc]
    exact hQ.evalDistinct_15 t' h
  | comap t _ h =>
    obtain ⟨c, t', hc, rfl⟩ := isUnitIdentity_4 t
    have := hQ.submoduleSystemSub_4 t' (hQ.coneInProof_10 _) h
    rwa [top_inf_eq, ← comapSubmoduleIdentity_6 hc] at this
end SubTopSumPermData

end ArithmeticGaussianGeometry
end ArithmeticProofFramework
