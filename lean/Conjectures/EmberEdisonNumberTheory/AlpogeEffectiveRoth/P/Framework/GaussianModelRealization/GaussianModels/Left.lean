module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.TagPreorder
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.SubSumMatrixCases
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TagReadTheory
open SubmoduleSystem.Sub

section subFinrank
variable {M : SubmoduleSystem.{0} ℚ} {ι ι' κ κ' μ μ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ] [Fintype μ']

theorem scalarColumnImageBound_4 (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) (i : ι) : columnImage (fun m => q m i) (U i) ≤ detNeZero_2 q U :=
  Finset.le_sup (f := fun i => columnImage (fun m => q m i) (U i)) (mem_univ i)

theorem bBound_7 {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {B : M.Sub μ}
    (h : ∀ i, columnImage (fun m => q m i) (U i) ≤ B) : detNeZero_2 q U ≤ B := Finset.sup_le fun i _ => h i

theorem scalarColumnImageIff {v : μ → ℚ} {U : M.Sub Unit} {x} :
    x ∈ (columnImage v U).1 ↔ ∃ y, (fun _ => y) ∈ U.1 ∧ x = fun m => v m • y := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y (), hy, funext fun m => Fintype.sum_unique fun i => v m • y i⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, hy, funext fun m => Fintype.sum_unique fun _ : Unit => v m • y⟩

theorem arithmeticActionIdentity_82 {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {x} :
    x ∈ (detNeZero_2 q U).1 ↔ ∃ y : ι → M.W, (∀ i, (fun _ => y i) ∈ (U i).1) ∧ x = arithmeticAction M.W q y := by
  classical
  constructor
  · have h : detNeZero_2 q U ≤ (univ.inf fun i => (U i).comap (matrixInProof_76 ℚ fun _ : Unit => i)).map q := by
      refine bBound_7 fun i x hx => ?_
      obtain ⟨y, hy, rfl⟩ := scalarColumnImageIff.1 hx
      refine ⟨Pi.single i y, infIff.2 fun j _ => ?_, ?_⟩
      · rw [submoduleSystemIffArithmeticAction, arithmeticActionIdentity_19]
        by_cases hj : j = i
        · subst hj; simpa using hy
        · rw [Pi.single_eq_of_ne hj]; exact (U j).1.zero_mem
      · funext m
        simp [arithmeticActionEqSum, Pi.single_apply]
    intro hx
    obtain ⟨y, hy, rfl⟩ := h hx
    refine ⟨y, fun i => ?_, rfl⟩
    have := infIff.1 hy i (mem_univ i)
    rwa [submoduleSystemIffArithmeticAction, arithmeticActionIdentity_19] at this
  · rintro ⟨y, hy, rfl⟩
    have : arithmeticAction M.W q y = ∑ i, fun m => q m i • y i := by funext m; simp [arithmeticActionEqSum]
    rw [this]
    exact (detNeZero_2 q U).1.sum_mem fun i _ => scalarColumnImageBound_4 q U i (scalarColumnImageIff.2 ⟨_, hy i, rfl⟩)

theorem subIff_7 {p : Matrix κ μ ℚ} {K : κ → M.Sub Unit} {x} :
    x ∈ (mvPolynomialIffEval p K).1 ↔ ∀ k, (fun _ => arithmeticAction M.W p x k) ∈ (K k).1 := by
  simp only [mvPolynomialIffEval, infIff, mem_univ, forall_true_left]
  rfl

theorem matrixIdentity_109 [DecidableEq μ] (K : M.Sub Unit) : mvPolynomialIffEval (1 : Matrix μ μ ℚ) (fun _ => K) = pow μ K :=
  aEqB fun x => by simp only [subIff_7, arithmeticActionEqEval, aevalMemSubmodule_3]

theorem matrixIdentity_65 [DecidableEq μ] (U : μ → M.Sub Unit) : detNeZero_2 (1 : Matrix μ μ ℚ) U = mvPolynomialIffEval 1 U :=
  aEqB fun x => by
    simp only [subIff_7, arithmeticActionIdentity_82, arithmeticActionEqEval]
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem subEqTop_3 : pow μ (⊤ : M.Sub Unit) = ⊤ := aEqB fun x => by simp only [aevalMemSubmodule_3, xMemSub, implies_true]

theorem spanBound_2 {U V : M.Sub Unit} (h : U ≤ V) : pow μ U ≤ pow μ V :=
  fun _ hx => aevalMemSubmodule_3.2 fun i => h (aevalMemSubmodule_3.1 hx i)

theorem scalarColumnImageBound (v : μ → ℚ) (U : M.Sub Unit) : columnImage v U ≤ pow μ U := by
  have h := arithmeticActionSumMemLe (fun i (_ : Unit) => v i) U
  rwa [nIdentity] at h

theorem scalarColumnImageIdentity (v : μ → ℚ) (U V : M.Sub Unit) : columnImage v (U ⊔ V) = columnImage v U ⊔ columnImage v V := SubmoduleSystem.Sub.subDirectSumSubmodules _ U V

theorem bBoundSpanBoundLe (q : Matrix μ ι ℚ) {U : ι → M.Sub Unit} {A : M.Sub Unit} (h : ∀ i, U i ≤ A) :
    detNeZero_2 q U ≤ pow μ A := bBound_7 fun i => (scalarColumnImageBound _ _).trans (spanBound_2 (h i))

theorem matrixIdentity_68 (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    detNeZero_2 (Matrix.fromCols q q') (Sum.elim U U') = detNeZero_2 q U ⊔ detNeZero_2 q' U' := by
  refine le_antisymm (bBound_7 ?_) (sup_le (bBound_7 fun i => ?_) (bBound_7 fun i => ?_))
  · rintro (i | i)
    exacts [(scalarColumnImageBound_4 q U i).trans le_sup_left, (scalarColumnImageBound_4 q' U' i).trans le_sup_right]
  · exact scalarColumnImageBound_4 (Matrix.fromCols q q') (Sum.elim U U') (.inl i)
  · exact scalarColumnImageBound_4 (Matrix.fromCols q q') (Sum.elim U U') (.inr i)

theorem matrixIdentity_195 (p : Matrix κ μ ℚ) (p' : Matrix κ' μ ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    mvPolynomialIffEval (Matrix.fromRows p p') (Sum.elim K K') = mvPolynomialIffEval p K ⊓ mvPolynomialIffEval p' K' :=
  aEqB fun x => by simp only [subIff_7, iffIff, arithmeticActionEqElim, Sum.forall, Sum.elim_inl, Sum.elim_inr]

theorem topIdentity_7 [IsEmpty κ] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : mvPolynomialIffEval p K = ⊤ :=
  aEqB fun x => by simp only [subIff_7, xMemSub, IsEmpty.forall_iff]

theorem bBoundSumSmulLe (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) {U : ι → M.Sub Unit} {U' : ι' → M.Sub Unit}
    {K : M.Sub Unit} (h : ∀ i, ∃ (c : ι' → ℚ), (∀ m, q m i = ∑ j, q' m j * c j) ∧ ∀ j, c j ≠ 0 → U i ≤ U' j ⊔ K) :
    detNeZero_2 q U ≤ detNeZero_2 q' U' ⊔ pow μ K := by
  classical
  refine bBound_7 fun i x hx => ?_
  obtain ⟨c, hc, hU⟩ := h i
  obtain ⟨y, hy, rfl⟩ := scalarColumnImageIff.1 hx
  have : (fun m => q m i • y) = ∑ j, c j • fun m => q' m j • y := by
    funext m; simp [hc, Finset.sum_smul, smul_smul, mul_comm]
  rw [this]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : c j = 0
  · rw [hj, zero_smul]; exact Submodule.zero_mem _
  refine Submodule.smul_mem _ _ ?_
  have h₁ : columnImage (fun m => q' m j) (U i) ≤ detNeZero_2 q' U' ⊔ pow μ K :=
    (monoIdentity _ (hU j hj)).trans ((SubmoduleSystem.Sub.subDirectSumSubmodules _ _ _).le.trans (sup_le_sup (scalarColumnImageBound_4 q' U' j) (scalarColumnImageBound _ K)))
  exact h₁ (scalarColumnImageIff.2 ⟨y, hy, rfl⟩)

def left (κ : Type) [Fintype κ] (S : M.Sub ι) : M.Sub (ι × κ) :=
  univ.inf fun k : κ => S.comap (matrixInProof_76 ℚ fun i => (i, k))
def right (ι : Type) [Fintype ι] (T : M.Sub κ) : M.Sub (ι × κ) :=
  univ.inf fun i : ι => T.comap (matrixInProof_76 ℚ fun k => (i, k))

theorem iffMemUnivForallTrueLeft {S : M.Sub ι} {x} : x ∈ (left κ S).1 ↔ ∀ k, (fun i => x (i, k)) ∈ S.1 := by
  simp only [left, infIff, mem_univ, forall_true_left, submoduleSystemIffArithmeticAction, arithmeticActionIdentity_19]
theorem iffMemUnivForallTrueLeft_2 {T : M.Sub κ} {x} : x ∈ (right ι T).1 ↔ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  simp only [right, infIff, mem_univ, forall_true_left, submoduleSystemIffArithmeticAction, arithmeticActionIdentity_19]

theorem singleIdentityIdentity_2 (S : M.Sub ι) (T : M.Sub κ) : S.rectProd T = left κ S ⊓ right ι T := by
  refine aEqB fun x => ?_
  rw [iffIff, iffMemUnivForallTrueLeft, iffMemUnivForallTrueLeft_2]
  refine and_congr submoduleSystemIff (submoduleSystemIffArithmeticAction.trans (submoduleSystemIff.trans (forall_congr' fun i => Iff.of_eq ?_)))
  congr 1
  funext k
  exact congrFun (arithmeticActionIdentity_10 Prod.swap _ (by simp) (fun p q h => ite_eq_right fun e => h (by rw [e]; rfl)) x) (k, i)

omit [Fintype μ] in
theorem arithmeticActionIdentity_116 [DecidableEq κ] (t : Matrix μ ι ℚ) (x : ι × κ → M.W) (p : μ × κ) :
    arithmeticAction M.W (t ⊗ₖ (1 : Matrix κ κ ℚ)) x p = arithmeticAction M.W t (fun i => x (i, p.2)) p.1 := by
  simp [arithmeticActionEqSum, Fintype.sum_prod_type, Matrix.one_apply]

omit [Fintype μ] in
theorem arithmeticActionIdentity_115 [DecidableEq ι] (t : Matrix μ κ ℚ) (x : ι × κ → M.W) (p : ι × μ) :
    arithmeticAction M.W ((1 : Matrix ι ι ℚ) ⊗ₖ t) x p = arithmeticAction M.W t (fun k => x (p.1, k)) p.2 := by
  simp [arithmeticActionEqSum, Fintype.sum_prod_type, Matrix.one_apply]

theorem matrixIdentity_382 [DecidableEq μ'] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) :
    left μ' (mvPolynomialIffEval p K) = mvPolynomialIffEval (p ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun k => K k.1 :=
  aEqB fun x => by simp only [iffMemUnivForallTrueLeft, subIff_7, arithmeticActionIdentity_116, Prod.forall]; exact forall_comm

theorem matrixIdentity_369 [DecidableEq μ] (p : Matrix κ μ' ℚ) (K : κ → M.Sub Unit) :
    right μ (mvPolynomialIffEval p K) = mvPolynomialIffEval ((1 : Matrix μ μ ℚ) ⊗ₖ p) fun k => K k.2 :=
  aEqB fun x => by simp only [iffMemUnivForallTrueLeft_2, subIff_7, arithmeticActionIdentity_115, Prod.forall]

theorem matrixIdentity_328 [DecidableEq μ'] (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    left μ' (detNeZero_2 q U) = detNeZero_2 (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i => U i.1 := by
  refine aEqB fun x => ?_
  simp only [iffMemUnivForallTrueLeft, arithmeticActionIdentity_82]
  constructor
  · intro h
    choose y hy e using h
    exact ⟨fun i => y i.2 i.1, fun i => hy i.2 i.1, funext fun p => by rw [arithmeticActionIdentity_116, ← e]⟩
  · rintro ⟨y, hy, rfl⟩ k
    exact ⟨fun i => y (i, k), fun i => hy (i, k), funext fun i => arithmeticActionIdentity_116 q y (i, k)⟩

theorem matrixIdentity_282 [DecidableEq μ] (q : Matrix μ' ι ℚ) (U : ι → M.Sub Unit) :
    right μ (detNeZero_2 q U) = detNeZero_2 ((1 : Matrix μ μ ℚ) ⊗ₖ q) fun i => U i.2 := by
  refine aEqB fun x => ?_
  simp only [iffMemUnivForallTrueLeft_2, arithmeticActionIdentity_82]
  constructor
  · intro h
    choose y hy e using h
    exact ⟨fun i => y i.1 i.2, fun i => hy i.1 i.2, funext fun p => by rw [arithmeticActionIdentity_115, ← e]⟩
  · rintro ⟨y, hy, rfl⟩ k
    exact ⟨fun i => y (k, i), fun i => hy (k, i), funext fun i => arithmeticActionIdentity_115 q y (k, i)⟩
end subFinrank

theorem subEqBot_16 {M : FiniteMassSubmoduleSystem.{0} ℚ} {B : Set (M.Sub Unit)} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (h : SubSumMatrixCases B ι S) : ∃ (κ : Type) (_ : Fintype κ) (U : κ → M.Sub Unit), (∀ k, U k ∈ B ∨ U k = ⊤ ∨ U k = ⊥) ∧
      ((∃ q, S = detNeZero_2 q U) ∨ ∃ p, S = mvPolynomialIffEval p U) := by
  induction h with
  | @sum κ _ _ v U hU =>
    exact ⟨κ, inferInstance, U, fun k => (hU k).imp_right .inl, .inl ⟨v, (Finset.sup_univ_eq_iSup _).symm⟩⟩
  | @ker κ _ _ _ v U hU =>
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim U fun _ => ⊥, ?_, .inr ⟨Matrix.fromRows 1 v, ?_⟩⟩
    · rintro (i | k)
      exacts [(hU i).imp_right .inl, .inr (.inr rfl)]
    · rw [matrixIdentity_195, ← matrixIdentity_65]
      congr 1
      · rw [← Finset.sup_univ_eq_iSup, detNeZero_2]
        congr 1
        funext i
        congr 1
        funext m
        simp [Matrix.one_apply, Pi.single_apply]
      · exact aEqB fun x => by simp only [subIff_7, submoduleSystemIffArithmeticAction, subIff_3, funext_iff, Pi.zero_apply, forall_const]

end ArithmeticProofFramework.FlatRealization.TagReadTheory
