module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.TagPreorder
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open Finset Matrix
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.InfMonoPreorderTheory
open SubmoduleSystem SubmoduleSystem.Sub
variable {M : SubmoduleSystem.{0} ℚ} {ι ι' κ κ' μ μ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ] [Fintype μ']

theorem subIff_7 {p : Matrix κ μ ℚ} {K : κ → M.Sub Unit} {x} :
    x ∈ (mvPolynomialIffEval p K).1 ↔ ∀ k, (fun _ => arithmeticAction M.W p x k) ∈ (K k).1 := by
  simp only [mvPolynomialIffEval, infIff, mem_univ, forall_true_left]
  rfl

theorem matrixIdentity_195 (p : Matrix κ μ ℚ) (p' : Matrix κ' μ ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    mvPolynomialIffEval (fromRows p p') (Sum.elim K K') = mvPolynomialIffEval p K ⊓ mvPolynomialIffEval p' K' :=
  aEqB fun x => by simp only [subIff_7, Sub.iffIff, arithmeticActionEqElim, Sum.forall, Sum.elim_inl, Sum.elim_inr]

theorem fromBlocksEqDirectSumSubmodules_3 (p : Matrix κ μ ℚ) (p' : Matrix κ' μ' ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    mvPolynomialIffEval (fromBlocks p 0 0 p') (Sum.elim K K') = (mvPolynomialIffEval p K).directSum (mvPolynomialIffEval p' K') :=
  aEqB fun x => by
    simp only [subIff_7, directSumSubmodulesIffInl, arithmeticActionEqElim_2, arithmeticActionEqZero, add_zero, zero_add, Sum.forall, Sum.elim_inl,
      Sum.elim_inr]

theorem topIdentity_7 [IsEmpty κ] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : mvPolynomialIffEval p K = ⊤ := by simp [mvPolynomialIffEval]

theorem univInf (m : Matrix μ' μ ℚ) (K : κ → M.Sub Unit) :
    ((univ.inf K).pow μ').comap m = mvPolynomialIffEval (m.submatrix Prod.fst id) (K ∘ (Prod.snd : μ' × κ → κ)) :=
  aEqB fun x => by
    simp only [subIff_7, submoduleSystemIffArithmeticAction, Sub.aevalMemSubmodule_3, infIff, mem_univ, forall_true_left, Prod.forall]
    rfl

theorem matrixEqUniv_2 (K : κ → M.Sub Unit) : mvPolynomialIffEval (of fun _ (_ : Unit) => 1) K = univ.inf K :=
  inf_congr rfl fun k _ => by
    have : (fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
    exact (congrArg (comap · (K k)) this).trans (comapIffValuation_4 _)

theorem matrixEqUniv (U : ι → M.Sub Unit) : detNeZero_2 (of fun (_ : Unit) _ => 1) U = univ.sup U :=
  sup_congr rfl fun k _ => by
    have : (of fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
    exact (congrArg (Sub.map · (U k)) this).trans (Sub.matrixEqS _)

theorem mulIdentity_217 (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) : (detNeZero_2 q U).map p = detNeZero_2 (p * q) U := by
  unfold detNeZero_2
  rw [apply_sup_eq_sup_comp (Sub.map p) (Sub.subDirectSumSubmodules p) (Sub.subEqBot_2 p)]
  exact sup_congr rfl fun i _ => Sub.hIdentity p _ (U i)

theorem matrixIdentity_68 (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    detNeZero_2 (fromCols q q') (Sum.elim U U') = detNeZero_2 q U ⊔ detNeZero_2 q' U' := by
  unfold detNeZero_2
  rw [← univ_disjSum_univ, sup_disjSum]
  rfl

theorem fromBlocksEqDirectSumSubmodules (q : Matrix μ ι ℚ) (q' : Matrix μ' ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    detNeZero_2 (fromBlocks q 0 0 q') (Sum.elim U U') = (detNeZero_2 q U).directSum (detNeZero_2 q' U') := by
  classical
  have h := directSumSubmodulesIdentity (fromRows 1 0 : Matrix (μ ⊕ μ') μ ℚ) (fromRows 0 1 : Matrix (μ ⊕ μ') μ' ℚ)
    (detNeZero_2 q U) (detNeZero_2 q' U')
  rw [fromCols_fromRows_eq_fromBlocks, fromBlocks_one, Sub.matrixEqS, mulIdentity_217, mulIdentity_217] at h
  rw [h, ← matrixIdentity_68, fromRows_mul, fromRows_mul, fromCols_fromRows_eq_fromBlocks]
  simp

theorem comapSubmoduleEqDirectSum {ν ν' : Type} [Fintype ν] [Fintype ν'] (t : Matrix κ ι ℚ) (X : M.Sub ν) (X' : M.Sub ν')
    (m : Matrix ι ν ℚ) (m' : Matrix κ ν' ℚ) (L : M.Sub Unit) :
    (X.map m ⊔ L.pow ι) ⊓ (X'.map m' ⊔ L.pow κ).comap t =
      (X.directSum X' ⊓ (L.pow κ).comap (fromCols (t * m) (-m'))).map (fromCols m 0) ⊔ L.pow ι := by
  have hEvalEqBy : ∀ {l}, l ∈ (L.pow ι).1 → arithmeticAction M.W t l ∈ (L.pow κ).1 := fun hl => arithmeticActionSumMemLe t L ⟨_, hl, rfl⟩
  refine aEqB fun x => ⟨fun ⟨h, h'⟩ => ?_, fun h => ?_⟩
  · obtain ⟨_, ⟨y, hy, rfl⟩, l, hl, rfl⟩ := addIff_3.1 h
    obtain ⟨_, ⟨y', hy', rfl⟩, l', hl', e⟩ := addIff_3.1 (submoduleSystemIffArithmeticAction.1 h')
    refine addIff_3.2 ⟨_, ⟨Sum.elim y y', ⟨⟨hy, hy'⟩, submoduleSystemIffArithmeticAction.2 ?_⟩, rfl⟩, l, hl, by simp [arithmeticActionIdentity_6]⟩
    have : arithmeticAction M.W (fromCols (t * m) (-m')) (Sum.elim y y') = l' - arithmeticAction M.W t l := by
      rw [map_add] at e
      simp only [arithmeticActionIdentity_6, arithmeticActionIdentity, arithmeticActionIdentity_11, Sum.elim_inl, Sum.elim_inr]
      linear_combination (norm := abel) -e
    exact this ▸ (L.pow κ).1.sub_mem hl' (hEvalEqBy hl)
  · obtain ⟨_, ⟨z, ⟨hz₀, hz⟩, rfl⟩, l, hl, rfl⟩ := addIff_3.1 h
    obtain ⟨hy, hy'⟩ := directSumSubmodulesIffInl.1 hz₀
    refine ⟨addIff_3.2 ⟨_, ⟨_, hy, rfl⟩, l, hl, by simp [arithmeticActionIdentity_6]⟩, submoduleSystemIffArithmeticAction.2 <|
      addIff_3.2 ⟨_, ⟨_, hy', rfl⟩, _, (L.pow κ).1.add_mem (submoduleSystemIffArithmeticAction.1 hz) (hEvalEqBy hl), ?_⟩⟩
    simp only [arithmeticActionIdentity_6, arithmeticActionIdentity, arithmeticActionIdentity_11, arithmeticActionEqZero, map_add, add_zero]
    abel

end ArithmeticProofFramework.FlatRealization.InfMonoPreorderTheory
