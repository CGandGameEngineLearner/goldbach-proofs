module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.WordMatrices.Below

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace SubMatrixWordWordData
open ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} {σ : UltrafilterFilterAtTopExpNonnegData}

theorem filterLeMul_4 (l l' : SubMatrixWordWordData A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    (Fintype.card (Fin (l.m J) ⊕ Fin (l'.m J)) : ℝ) ^ 3 ≤ c * σ.u J := by
  obtain ⟨c, hc⟩ := l.rank
  obtain ⟨c', hc'⟩ := l'.rank
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h h'
  have := add_pow_le (Nat.cast_nonneg (α := ℝ) (l.m J)) (Nat.cast_nonneg (l'.m J)) 3
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  norm_num at this
  linarith

theorem existsFilterMatrix_2 (l l' : SubMatrixWordWordData A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    StepLogCondition_2 (Matrix.fromCols (l.t J) (l'.t J)) (Real.exp (c * σ.u J)) := by
  obtain ⟨c, hc⟩ := l.norm
  obtain ⟨c', hc'⟩ := l'.norm
  refine ⟨max c c', ?_⟩
  filter_upwards [hc, hc', σ.atTopInProof] with J h h' pos k i
  cases i with
  | inl i => exact (h k i).trans (by gcongr; exact le_max_left _ _)
  | inr i => exact (h' k i).trans (by gcongr; exact le_max_right _ _)

theorem existsFilterMatrix_3 (l l' : SubMatrixWordWordData A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    StepLogCondition_2 (Matrix.fromCols (0 : Matrix Unit (Fin (l.m J)) ℚ) (l'.t J)) (Real.exp (c * σ.u J)) := by
  refine l'.norm.imp fun c hc => hc.mono fun J h k i => ?_
  cases i with
  | inl i => simpa using (Real.exp_pos _).le
  | inr i => exact h k i

def xGtFromCols (l l' : SubMatrixWordWordData A σ) : SubMatrixWordWordData A σ :=
  subringLinearMap (fun J => directSumSubspace (l.S J) (l'.S J)) (fun J => Matrix.fromCols (l.t J) (l'.t J))
    (fun J => submoduleSystemDirectSumSubmodules (l.word J) (l'.word J)) (filterLeMul_4 l l') (existsFilterMatrix_2 l l')

def subInProof_158 (l l' : SubMatrixWordWordData A σ) (J : ℕ) : A.M.Sub (Fin (l.m J) ⊕ Fin (l'.m J)) :=
  directSumSubspace (l.S J) (l'.S J) ⊓ SubmoduleSystem.Sub.comap (Matrix.fromCols (l.t J) (l'.t J)) ⊥

theorem inlIff_5 {l l' : SubMatrixWordWordData A σ} {J : ℕ} {x} : x ∈ (subInProof_158 l l' J).1 ↔
    (x ∘ .inl ∈ (l.S J).1 ∧ x ∘ .inr ∈ (l'.S J).1) ∧
      ArithmeticProofFramework.arithmeticAction A.M.W (l.t J) (x ∘ .inl) + ArithmeticProofFramework.arithmeticAction A.M.W (l'.t J) (x ∘ .inr) = 0 := by
  rw [subInProof_158, SubmoduleSystem.Sub.iffIff, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.subIff_3, arithmeticActionIdentity_6]
  rfl

theorem wordInProof_5 (l l' : SubMatrixWordWordData A σ) (J : ℕ) : A.IsStepGenerated (subInProof_158 l l' J) :=
  submoduleSystemInf (submoduleSystemDirectSumSubmodules (l.word J) (l'.word J)) (comapSubmoduleSub _ subInProof_21)

def cellLeExp (l l' : SubMatrixWordWordData A σ) : SubMatrixWordWordData A σ :=
  subringLinearMap (subInProof_158 l l') (fun J => Matrix.fromCols 0 (l'.t J)) (wordInProof_5 l l') (filterLeMul_4 l l') (existsFilterMatrix_3 l l')

theorem lBound_4 (l l' : SubMatrixWordWordData A σ) : l ≤ xGtFromCols l l' :=
  belowIff_7.2 ⟨_, (selGt fun _ => id).matrixGt_20 matrixGt_11, .of_forall fun J x hx => by
    rw [arithmeticActionEqElim, arithmeticActionIdentity_7, arithmeticActionEqZero, arithmeticActionIdentity_6]
    exact ⟨⟨hx, (l'.S J).1.zero_mem⟩, by simp [← Pi.zero_def]⟩⟩

theorem belowIffMatrixGtLe (l l' : SubMatrixWordWordData A σ) : l' ≤ xGtFromCols l l' :=
  belowIff_7.2 ⟨_, matrixGt_11.matrixGt_20 (selGt fun _ => id), .of_forall fun J x hx => by
    rw [arithmeticActionEqElim, arithmeticActionIdentity_7, arithmeticActionEqZero, arithmeticActionIdentity_6]
    exact ⟨⟨(l.S J).1.zero_mem, hx⟩, by simp [← Pi.zero_def]⟩⟩

theorem lBound_13 (l l' : SubMatrixWordWordData A σ) : cellLeExp l l' ≤ l :=
  belowIff_3.2 ⟨_, (selGt fun _ => .inl).existsCharZeroIsAlgClosed, .of_forall fun J x hx => by
    rw [arithmeticActionIdentity_11, arithmeticActionIdentity_7, arithmeticActionIdentity_6, arithmeticActionEqZero, zero_add, map_neg]
    exact ⟨(l.S J).1.neg_mem (inlIff_5.1 hx).1.1, eq_neg_of_add_eq_zero_right (inlIff_5.1 hx).2⟩⟩

theorem belowIffSelGtLe (l l' : SubMatrixWordWordData A σ) : cellLeExp l l' ≤ l' :=
  belowIff_3.2 ⟨_, selGt fun _ => .inr, .of_forall fun J x hx => by
    rw [arithmeticActionIdentity_7, arithmeticActionIdentity_6, arithmeticActionEqZero, zero_add]
    exact ⟨(inlIff_5.1 hx).1.2, rfl⟩⟩

theorem WordCondition.mono {l l' : SubMatrixWordWordData A σ} (h : l.WordCondition) (le : l ≤ l') : l'.WordCondition :=
  h.imp fun _ hφ => hφ.trans le

theorem negZeroLBound : (o : SubMatrixWordWordData A σ).WordCondition := ⟨0, by rw [neg_zero]; exact lBound o⟩

theorem lBoundSubNonnegLe (l : SubMatrixWordWordData A σ) {ϑ sumSubtypeAddSumSubtype : ℝ} (h : ϑ ≤ sumSubtypeAddSumSubtype) : mvPolynomialPolynomial_2 ϑ l ≤ mvPolynomialPolynomial_2 sumSubtypeAddSumSubtype l :=
  (lBound_2 (sumSubtypeAddSumSubtype - ϑ) (sub_nonneg.2 h) _).trans (by simpa using (addBound_27 ϑ (sumSubtypeAddSumSubtype - ϑ) l).1)

theorem WordCondition.cellLeExp {l l' : SubMatrixWordWordData A σ} (h : l.WordCondition) (h' : l'.WordCondition) : (cellLeExp l l').WordCondition := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨φ', hφ'⟩ := h'
  obtain ⟨g, hg, e⟩ := belowIff.1 ((lBoundSubNonnegLe o (neg_le_neg (le_max_left φ φ'))).trans hφ)
  obtain ⟨g', hg', e'⟩ := belowIff.1 ((lBoundSubNonnegLe o (neg_le_neg (le_max_right φ φ'))).trans hφ')
  refine ⟨max φ φ', belowIff_2.2 ⟨_, hg.existsCharZeroIsAlgClosed.matrixGt_20 hg', ?_⟩⟩
  filter_upwards [e, e'] with J e e' x hx
  rw [arithmeticActionEqElim, arithmeticActionIdentity_11, inlIff_5, arithmeticActionIdentity_6, arithmeticActionEqZero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr,
    map_neg, ← (e x hx).2, ← (e' x hx).2]
  exact ⟨⟨⟨(l.S J).1.neg_mem (e x hx).1, (e' x hx).1⟩, neg_add_cancel _⟩, (e' x hx).2⟩

theorem submoduleSystemEqMatrix_3 (d : ArakelovDegree A) {ι ι' : Type} [Fintype ι] [Fintype ι'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') {t : Matrix Unit ι ℚ} (t' : Matrix Unit ι' ℚ)
    (ht : (S.map t : A.M.Sub Unit) = ⊤) :
    d.rationalMapDegreeDefect (directSumSubspace S S' ⊓ SubmoduleSystem.Sub.comap (Matrix.fromCols t t') ⊥) (Matrix.fromCols 0 t') =
      d.rationalMapDegreeDefect S t + d.rationalMapDegreeDefect S' t' - d.rationalMapDegreeDefect (directSumSubspace S S') (Matrix.fromCols t t') := by
  classical
  set K : A.M.Sub (ι ⊕ ι') := directSumSubspace S S' ⊓ SubmoduleSystem.Sub.comap (Matrix.fromCols t t') ⊥ with hK
  set pr : Matrix ι' (ι ⊕ ι') ℚ := Matrix.fromCols 0 1 with hpr
  have arithmeticActionIdentity_36 : ∀ x, ArithmeticProofFramework.arithmeticAction A.M.W pr x = fun k => x (.inr k) := fun x => by
    rw [arithmeticActionIdentity_6, arithmeticActionEqZero, arithmeticActionEqEval, zero_add]
  have wK : A.IsStepGenerated K := submoduleSystemInf (submoduleSystemDirectSumSubmodules hS hS') (comapSubmoduleSub _ subInProof_21)
  have mul : t' * pr = Matrix.fromCols 0 t' := by simp [hpr, Matrix.mul_fromCols]
  have gEqInl : (K.map pr : A.M.Sub ι') = S' := by
    refine SubmoduleSystem.Sub.ext fun y => ⟨fun ⟨x, hx, e⟩ => ?_, fun hy => ?_⟩
    · rw [← e, arithmeticActionIdentity_36]
      exact hx.1.2
    · obtain ⟨x, hx, e⟩ : -ArithmeticProofFramework.arithmeticAction A.M.W t' y ∈ (S.map t).1 := ht ▸ SubmoduleSystem.Sub.xMemSub _
      refine ⟨Sum.elim x y, ⟨⟨hx, hy⟩, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.2 (SubmoduleSystem.Sub.subIff_3.2 ?_)⟩, arithmeticActionIdentity_36 _⟩
      rw [arithmeticActionIdentity_6]
      exact add_eq_zero_iff_eq_neg.2 e
  have ker : K ⊓ SubmoduleSystem.Sub.comap (t' * pr) ⊥ = directSumSubspace (S ⊓ SubmoduleSystem.Sub.comap t ⊥) (S' ⊓ SubmoduleSystem.Sub.comap t' ⊥) := by
    refine SubmoduleSystem.Sub.ext fun x => ?_
    simp only [hK, SubmoduleSystem.Sub.iffIff, SubmoduleSystem.Sub.directSumSubmodulesIffInl, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.subIff_3, arithmeticActionIdentity_6, arithmeticActionIdentity, arithmeticActionIdentity_36]
    exact ⟨fun ⟨⟨h, e⟩, e'⟩ => ⟨⟨h.1, by simpa [e'] using e⟩, h.2, e'⟩,
      fun ⟨h, h'⟩ => ⟨⟨⟨h.1, h'.1⟩, by rw [h.2, h'.2, add_zero]⟩, h'.2⟩⟩
  have zero : ∀ {X : A.M.Sub ι} {X' : A.M.Sub ι'}, A.IsStepGenerated X → A.IsStepGenerated X' → d.rationalMapDegreeDefect (directSumSubspace X X') pr = 0 := by
    intro X X' hX hX'
    have := d.matrixEqSubmoduleSystem hX hX' (0 : Matrix Unit ι ℚ) 0 (by simp)
    rw [Matrix.fromCols_zero, d.valueEqZero_62 hX (by simp), d.valueEqZero_62 (submoduleSystemDirectSumSubmodules hX hX') (by simp),
      SubmoduleSystem.Sub.comapSubmoduleEqTop, inf_top_eq] at this
    linarith
  have h₁ := d.matrixEqSubmoduleSystem hS hS' t t' (ht ▸ le_top)
  have h₂ := d.submoduleSystemEqSub_2 wK t' pr
  rw [ker, zero (submoduleSystemInf hS (comapSubmoduleSub _ subInProof_21)) (submoduleSystemInf hS' (comapSubmoduleSub _ subInProof_21)), gEqInl, mul] at h₂
  linarith

variable {d : ArakelovDegree A} (R : (linearIndependentEqInl d σ).Real)

theorem supLeMonoEq (l l' : SubMatrixWordWordData A σ) : R.U (xGtFromCols l l') = R.U l ⊔ R.U l' := by
  have le : R.U l ⊔ R.U l' ≤ R.U (xGtFromCols l l') := sup_le (R.mono (lBound_4 l l')) (R.mono (belowIffMatrixGtLe l l'))
  have mem := (R.C.C Unit).supClosed (R.mem l) (R.mem l')
  refine le_antisymm (ClosedSubmoduleSystem.sBound (R.mem _) mem fun φ => ?_) le
  refine le_sup_left.trans (ge_of_eq (b := R.C.subInProof φ (R.U (xGtFromCols l l'))) ?_)
  have integralIdentity : _ = R.C.toLatticeSystem.logIndex (R.C.subInProof φ (R.U (xGtFromCols l l'))) :=
    tendsto_nhds_unique (tendstoGtMatrix_11 R φ l l') (tendstoGtMatrix_6 R φ)
  exact congrArg Subtype.val (RealValuedLattice.aEqB_3 (L := R.C.L Unit)
    (a := ⟨_, R.C.sup_scale_mem_L φ _ mem⟩) (b := ⟨_, R.C.sup_scale_mem_L φ _ (R.mem _)⟩) (sup_le_sup_right le _) integralIdentity.ge)

theorem leInfMonoEq {l l' : SubMatrixWordWordData A σ} (h : l.WordCondition) (h' : l'.WordCondition) : R.U (cellLeExp l l') = R.U l ⊓ R.U l' := by
  have le : R.U (cellLeExp l l') ≤ R.U l ⊓ R.U l' := le_inf (R.mono (lBound_13 l l')) (R.mono (belowIffSelGtLe l l'))
  obtain ⟨mem, -, lim⟩ := h.U R
  obtain ⟨mem', -, lim'⟩ := h'.U R
  obtain ⟨-, -, hMonoLBound⟩ := (h.mono (lBound_4 l l')).U R
  obtain ⟨hWord_4, -, colIdentityInl⟩ := (h.cellLeExp h').U R
  have integralIdentity := tendsto_nhds_unique colIdentityInl (((lim.add lim').sub hMonoLBound).congr' ?_)
  · have cNePow := LatticeSystem.addIdentity_78 (⟨_, mem⟩ : R.C.L Unit) ⟨_, mem'⟩
    rw [supLeMonoEq] at integralIdentity
    refine congrArg Subtype.val (RealValuedLattice.aEqB_3 (L := R.C.L Unit)
      (a := ⟨_, hWord_4⟩) (b := ⟨_, mem⟩ ⊓ ⟨_, mem'⟩) le ?_)
    exact (eq_sub_of_add_eq' cNePow).le.trans integralIdentity.ge
  · filter_upwards [h.subEqTop_9] with J hJImpl
    rw [cellLeExp, xGtFromCols, equivFinEquivEq, equivFinEquivEq, subInProof_158, submoduleSystemEqMatrix_3 d (l.word J) (l'.word J) _ hJImpl, sub_div, add_div]

theorem monoActLe (g : ℕ → renamingGroup MixedAlphabetIndex) {l l' : SubMatrixWordWordData A σ} (h : l ≤ l') : valuationStrictBound g l ≤ valuationStrictBound g l' := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨k, hk, e.mono fun J hJImpl => ⟨?_, ?_⟩⟩
  · exact ((A.act.hom (g J)).app_map _ _).ge.trans ((A.act.hom (g J)).mono hJImpl.1)
  · refine ((A.act.hom (g J)).mono hJImpl.2).trans_eq ?_
    rw [SubmoduleSystem.Hom.app_comap, SubmoduleSystem.Hom.appEqBot]
    rfl

theorem actIdentity_7 (g : ℕ → renamingGroup MixedAlphabetIndex) {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.IsStepGenerated (S J)) :
    (valuationStrictBound g (intermediateFieldGt S h) : SubMatrixWordWordData A σ) = intermediateFieldGt (fun J => (A.act.hom (g J)).app Unit (S J)) fun J => actApp _ (h J) := by
  simp only [valuationStrictBound, intermediateFieldGt, subringLinearMap]
  congr
  exact funext fun J => (A.act.hom (g J)).app_map _ _

theorem oIdentity (g : ℕ → renamingGroup MixedAlphabetIndex) : (valuationStrictBound g o : SubMatrixWordWordData A σ) = o := by
  rw [o, actIdentity_7]
  simp only [SubmoduleSystem.Hom.appEqTop]

end SubMatrixWordWordData
end ArithmeticProofFramework
