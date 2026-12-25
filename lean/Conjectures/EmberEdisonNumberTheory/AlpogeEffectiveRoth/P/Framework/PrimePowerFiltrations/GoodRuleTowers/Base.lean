module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.NamedOther
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimeIcoLinearIndependentIndicator
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.LabDist

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.LevelLift
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {η l : ℝ}

theorem zModEqC (c : ZMod p) : digitAt p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c := by
  have : c.val < p ^ (j + 1) := (ZMod.val_lt c).trans_le (Nat.le_self_pow (Nat.succ_ne_zero j) p)
  rw [digitAt, ZMod.val_cast_of_lt this, pow_zero, Nat.div_one, ZMod.natCast_zmod_val]
theorem zModEqOne_2 : digitAt p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
  simpa [ZMod.val_one] using zModEqC (p := p) (j := j) 1
theorem zModIdentity_4 (a b : VectorModPow p j) : reduceModP (a + b) = reduceModP a + reduceModP b := Finsupp.ext fun l => zModIdentity_5 (a l) (b l)
theorem zModIdentity_11 (c : ZMod (p ^ (j + 1))) (a : VectorModPow p j) : reduceModP (c • a) = digitAt p 0 c • reduceModP a :=
  Finsupp.ext fun l => zModIdentity_6 c (a l)
theorem linearIndependentZMod (g : stableGLModPow p j) {a b : ℕ} (h : a ≠ b) : LinearIndependent (ZMod p) ![reduceModP (column g a), reduceModP (column g b)] := by
  obtain ⟨c, -, hc, -⟩ := subgroupIdentity (p := p) (n := j)
  have := (linearIndependentZMod_2 (p := p) h).map' (c g).1.toLinearMap (LinearEquiv.ker _)
  convert this using 1
  funext i
  fin_cases i <;> simp [← hc, zModEqFinsupp]
theorem zModNeZero (g : stableGLModPow p j) (a : ℕ) : reduceModP (column g a) ≠ 0 := (linearIndependentZMod g a.succ_ne_self.symm).ne_zero 0
omit [Fact p.Prime] in
theorem submoduleZModFinrankIdentity_9 {g : stableGLModPow p j} {a b : ℕ} {x : VectorModPow p j} (h : x ∈ submoduleAddSubmonoid g {a, b}) :
    IsDeterminedBy (evenForm x) (pairVariables (evenForm (column g a)) (evenForm (column g b))) := by
  rw [submoduleAddSubmonoid, Finset.coe_pair, Set.image_pair, Submodule.mem_span_pair] at h
  obtain ⟨c, c', rfl⟩ := h
  rw [evenForm, formEqSym, mulEqMvPolynomial, mulEqMvPolynomial]
  exact dependsOnGt (pairVariables (evenForm (column g a)) (evenForm (column g b))) fun y => c * y.1 + c' * y.2

abbrev comapIffValuation (j : ℕ) (s : ZMod p) : ZMod (p ^ (j + 1)) := (s.val : ℕ)
def matrixZMod_13 (p j : ℕ) [Fact p.Prime] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1))) :=
  !![1, comapIffValuation j (6 : ZMod p); 1, comapIffValuation j (2 : ZMod p)]
theorem isUnitZMod_5 (h : IsAdmissibleWindow p η l) : IsUnit (comapIffValuation j (6 : ZMod p) - comapIffValuation j (2 : ZMod p)) := by
  rw [isUnitIffZMod]
  intro e
  have := zModIdentity_5 (comapIffValuation j (6 : ZMod p) - comapIffValuation j (2 : ZMod p)) (comapIffValuation j (2 : ZMod p))
  rw [e, sub_add_cancel, zModEqC, zModEqC] at this
  exact zModNeZero_6 h (by linear_combination this)
theorem isUnitMatrixZMod (h : IsAdmissibleWindow p η l) : IsUnit (matrixZMod_13 p j) := by
  rw [Matrix.isUnit_iff_isUnit_det, matrixZMod_13, Matrix.det_fin_two_of]
  simpa using (isUnitZMod_5 h).neg

structure Base (g : stableGLModPow p j) : Prop where
  powEqDet : column g 0 + comapIffValuation j (6 : ZMod p) • column g 1 = basisVec 0
  two : column g 0 + comapIffValuation j (2 : ZMod p) • column g 1 = basisVec 1
  sp : submoduleAddSubmonoid g {0, 1} = submoduleAddSubmonoid 1 {0, 1}

theorem existsRangeAlgebraicIndependent (h : IsAdmissibleWindow p η l) : ∃ g : stableGLModPow p j, Base g := by
  obtain ⟨k, hk⟩ := derivationIdentity (p := p) (n := j)
    ![basisVec 0 + comapIffValuation j (6 : ZMod p) • basisVec 1, basisVec 0 + comapIffValuation j (2 : ZMod p) • basisVec 1] (by
      have : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : FpSpace p) + (6 : ZMod p) • Finsupp.single 1 1,
          Finsupp.single 0 1 + (2 : ZMod p) • Finsupp.single 1 1] := by
        rw [LinearIndependent.pair_iff]
        intro s t e
        have e₀ : s + t = 0 := by simpa using DFunLike.congr_fun e 0
        have e₁ : s * 6 + t * 2 = 0 := by simpa using DFunLike.congr_fun e 1
        have : s = 0 := (mul_eq_zero.1 (by linear_combination e₁ - 2 * e₀ : 4 * s = 0)).resolve_left (zModNeZero_6 h)
        exact ⟨this, by simpa [this] using e₀⟩
      convert this using 1
      funext i
      fin_cases i <;> simp only [zModIdentity_4, zModIdentity_11, zModEqFinsupp, zModEqC, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]) Fin.valEmbedding
  have powEqDet : column k⁻¹ 0 + comapIffValuation j (6 : ZMod p) • column k⁻¹ 1 = basisVec 0 := by
    rw [← _root_.map_smul, ← map_add]
    exact k.1.symm_apply_eq.2 (hk 0).symm
  have two : column k⁻¹ 0 + comapIffValuation j (2 : ZMod p) • column k⁻¹ 1 = basisVec 1 := by
    rw [← _root_.map_smul, ← map_add]
    exact k.1.symm_apply_eq.2 (hk 1).symm
  refine ⟨k⁻¹, powEqDet, two, rangeEqAeval ?_ ?_⟩
  · obtain ⟨u, hu⟩ := isUnitZMod_5 (j := j) h
    have m₁ : column k⁻¹ 1 ∈ submoduleAddSubmonoid (1 : stableGLModPow p j) {0, 1} := by
      have : column k⁻¹ 1 = (u⁻¹ : (ZMod (p ^ (j + 1)))ˣ).1 • (basisVec 0 - basisVec 1) := by
        rw [← powEqDet, ← two, add_sub_add_left_eq_sub, ← sub_smul, ← hu, smul_smul, Units.inv_mul, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (sub_mem (aevalIdentityIffValuationBound 1 (l := 0) (by simp)) (aevalIdentityIffValuationBound 1 (l := 1) (by simp)))
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨eq_sub_of_add_eq powEqDet ▸ sub_mem (aevalIdentityIffValuationBound 1 (l := 0) (by simp)) (Submodule.smul_mem _ _ m₁), m₁⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨show basisVec 0 ∈ _ from powEqDet ▸ add_mem (aevalIdentityIffValuationBound _ (by simp)) (Submodule.smul_mem _ _ (aevalIdentityIffValuationBound _ (by simp))),
      show basisVec 1 ∈ _ from two ▸ add_mem (aevalIdentityIffValuationBound _ (by simp)) (Submodule.smul_mem _ _ (aevalIdentityIffValuationBound _ (by simp)))⟩

namespace Base
variable {g : stableGLModPow p j} (hg : Base g)
include hg
theorem submoduleZModIdentity_4 : submoduleZMod_6 p j 0 = fun ω => evenForm (column g 0) ω + comapIffValuation j (6 : ZMod p) * evenForm (column g 1) ω := by
  rw [submoduleZMod_6, ← hg.powEqDet, evenForm, formEqSym, mulEqMvPolynomial]
theorem submoduleZModIdentity_5 : submoduleZMod_6 p j 1 = fun ω => evenForm (column g 0) ω + comapIffValuation j (2 : ZMod p) * evenForm (column g 1) ω := by
  rw [submoduleZMod_6, ← hg.two, evenForm, formEqSym, mulEqMvPolynomial]
theorem lEqZero : natDegreeNeEval (matrixZMod_13 p j 0) ![evenForm (column g 0), evenForm (column g 1)] = submoduleZMod_6 p j 0 := by
  rw [hg.submoduleZModIdentity_4]; funext ω; simp [natDegreeNeEval, matrixZMod_13]
theorem singleIdentity_11 : natDegreeNeEval (matrixZMod_13 p j 1) ![evenForm (column g 0), evenForm (column g 1)] = submoduleZMod_6 p j 1 := by
  rw [hg.submoduleZModIdentity_5]; funext ω; simp [natDegreeNeEval, matrixZMod_13]
theorem rootSharpMordellConjecture : IsDeterminedBy (pairVariables (evenForm (column g 0)) (evenForm (column g 1))) (submoduleZMod_9 p j 0 1) := fun a b e =>
  Prod.ext (submoduleZModFinrankIdentity_9 (g := 1) (hg.sp ▸ aevalIdentityIffValuationBound g (by simp)) a b e) (submoduleZModFinrankIdentity_9 (g := 1) (hg.sp ▸ aevalIdentityIffValuationBound g (by simp)) a b e)
theorem zModEqFinsupp_4 : onePointZMod_9 p (reduceModP (column g 0)) (reduceModP (column g 1)) (6 : ZMod p) = Finsupp.single 0 1 := by
  rw [← zModEqFinsupp (j := j), ← hg.powEqDet, zModIdentity_4, zModIdentity_11, zModEqC]; rfl
theorem zModEqFinsupp_2 : onePointZMod_9 p (reduceModP (column g 0)) (reduceModP (column g 1)) (2 : ZMod p) = Finsupp.single 1 1 := by
  rw [← zModEqFinsupp (j := j), ← hg.two, zModIdentity_4, zModIdentity_11, zModEqC]; rfl
end Base

section Shift
variable {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ]
theorem bijectiveIffHasInverse {a : MixedSampleSpace → Γ} {b : MixedSampleSpace → Δ} {c : MixedSampleSpace → Θ} (h : IsUniformLocal (pairVariables (pairVariables a b) c)) : IsUniformLocal (pairVariables b (pairVariables a c)) :=
  equivOfBijective h (f := fun x => (x.1.2, x.1.1, x.2))
    (Function.bijective_iff_has_inverse.2 ⟨fun x => ((x.2.1, x.1), x.2.2), fun _ => rfl, fun _ => rfl⟩)

theorem addIdentity_36 [W.IsDense] [AddCommGroup Γ] {x : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E => ϱ • entropyFiltration W E) {L A : MixedSampleSpace → Γ} {Y : MixedSampleSpace → Δ} (h : IsUniformLocal (pairVariables (pairVariables L Y) A)) {y : W.M.F}
    (hN : IsPolarToInvariants y) (hy : IsFixedByStabilizer Y y) :
    (y ⊞₂ x fun ω => L ω + A ω) ⊞₂ ϱ • entropyFiltration W A = (y ⊞₂ x L) ⊞₂ ϱ • entropyFiltration W A := by
  obtain ⟨-, u, i⟩ := indepIff.1 (bijectiveIffHasInverse h)
  obtain ⟨affineInProof, powMemMem, -⟩ := indepIff.1 u
  have specInProof : IsFixedByStabilizer (pairVariables L A) (ϱ • entropyFiltration W A) := ((submoduleMatrixIsClosed A).1.smul ϱ _ (submoduleMatrix_3 powMemMem.1)).mono (submoduleInjective_2 L A)
  rw [← (distIdentity_3 i hN hy ((hx.aevalEqU (indepIff.1 (addGt_2 u)).1).mono
      (dependsOnGt (pairVariables L A) fun x => x.1 + x.2)) specInProof).2,
    ← (distIdentity_3 i hN hy ((hx.aevalEqU affineInProof).mono (submoduleInjective L A)) specInProof).2, hle L A u]
end Shift

variable {D : PrimeDigitModel W} {G : PrimePowerFiltrationRule W j}
structure MvPolynomialPolynomialConstBallData (O : LiftingModel D η l G) (c : ℝ≥0) (a a' : ℝ → ℝ≥0) (u : W.M.F) : Prop where
  fix : IsFixedByStabilizer (submoduleZMod_9 p j 0 1) u
  finsuppSingle_2 : AtTopMatrixCondition G 1 (finsuppSingle_6 {0, 1} c) u
  grImpl : O.embed u = c • (O.G' (basisVec 0) ⊞₂ O.G' (basisVec 1)) ⊞₂ (O.Z.F a (Finsupp.single 0 1) ⊞₂ O.Z.F a' (Finsupp.single 1 1))
  isOpenMemTarget : IsAsymptotic (matrixSubmoduleZMod_2 W j) u (liftDigitFiltration D η l j c a (submoduleZMod_6 p j 0) ⊞₂ liftDigitFiltration D η l j c a' (submoduleZMod_6 p j 1))
  shift : ∃ τ : mixedRenamingGroup, moveVar τ (submoduleZMod_6 p j 0) = (fun ω => submoduleZMod_6 p j 0 ω + submoduleZMod_6 p j 2 ω) ∧
    moveVar τ (submoduleZMod_6 p j 1) = (fun ω => submoduleZMod_6 p j 1 ω + submoduleZMod_6 p j 2 ω) ∧ moveVar τ (submoduleZMod_6 p j 2) = submoduleZMod_6 p j 2 ∧
    τ • (c • entropyFiltration W (submoduleZMod_6 p j 2) ⊞₂ u) = c • entropyFiltration W (submoduleZMod_6 p j 2) ⊞₂ u

theorem submoduleZMod_19 : IsUniformLocal (pairVariables (submoduleZMod_9 p j 0 1) (submoduleZMod_6 p j 2)) :=
  ((generalPositionSubmoduleZMod zero_ne_one).evalEqZero (generalPositionSubmoduleZMod_2 2) (by simp [flatInProof, iffInjectivePrime])).valuationIdentity_2

variable [W.IsDense] (O : LiftingModel D η l G) (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
include h hG
theorem finrankIdentityIdentity_2 (g : stableGLModPow p j) {a b : ℕ} (hab : a ≠ b) : O.G' (column g a) ⊞₂ O.G' (column g b) = O.embed (columnBoxSum G g {a, b}) := by
  rw [columnBoxSum, spanIdentity_14 hab]
  exact (distIdentity_9 h hG O.T (xMembership_3 ((O.liftInProof_2 h hG).finsuppSingle_2 h hG g a))
    (xMembership_3 ((O.liftInProof_2 h hG).finsuppSingle_2 h hG g b))).2.1.symm

variable {O}
theorem aevalEqAlgebraMap {primeInProof_36 primeInProof_37 : ℝ → ℝ≥0} (hb : PrimeIcoLinearIndependentIndicator p η l primeInProof_36 primeInProof_37) {S : Set ℝ} (hS : MeasurableSet S) {x : PrimePowerFiltrationRule W (j + 1)}
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {g : stableGLModPow p j} (hg : Base g) :
    MvPolynomialPolynomialConstBallData O (aevalIdentity_8 p l) (S.indicator primeInProof_36) (S.indicator primeInProof_37) (fibZMod p (onePointZMod_5 p)
      (lab x (fun E => l.toNNReal • G.up (j + 1) E) (evenForm (column g 0)) (evenForm (column g 1))) (6 : ZMod p)) := by
  have hE := submoduleZModFinrankIdentity g zero_ne_one
  have ny := eqvSmulGt (O.liftInProof_2 h hG).isCenteredEquivariant l.toNNReal
  have fix : ∀ v : OnePoint (ZMod p), IsFixedByStabilizer (pairVariables (evenForm (column g 0)) (evenForm (column g 1)))
      (lab x (fun E => l.toNNReal • G.up (j + 1) E) (evenForm (column g 0)) (evenForm (column g 1)) v) := fun v =>
    (submoduleMatrix_18 hx.isCenteredEquivariant.eqv ny.eqv (zModInfty hE v).1).mono (zModInfty hE v).2.1
  refine ⟨((submoduleMatrix_36 _).fib _ _ _ fun v _ => fix v).mono hg.rootSharpMordellConjecture, finsuppSingle_5 h hG hg.sp ?_, ?_, ?_, ?_⟩
  · have := AtTopMatrixCondition.ringHomBound h hG (onePointZMod_5 p) (fun v _ => (hx.finsuppEqZMod h hG g v).1) (6 : ZMod p)
    convert this using 1
    rw [finsuppSingleEqFinsupp zero_ne_one, aevalIdentity_8, Finset.sum_const, smul_add, Finsupp.smul_single, Finsupp.smul_single]
    simp
  · rw [hx.labEqCard h hG, hb.aevalEqAlgebraMap _ _ _ _ (linearIndependentZMod g zero_ne_one) S hS, hg.zModEqFinsupp_4, hg.zModEqFinsupp_2,
      finrankIdentityIdentity_2 O h hG g zero_ne_one, leSuccSubgroupZModEq h hG g 1 _ _ hg.sp, ← finrankIdentityIdentity_2 O h hG 1 zero_ne_one]
    rfl
  · have n₁ := (hx.spanUnivGeMatrixCondition h hG hE (onePointZMod_5 p) (cardIdentity_4 h).ge (zModNotMem h)).1
    have n₂ := isUnitEqDomain D (by linarith [h.seven_le]) hE (isUnitMatrixZMod h)
      (exactsConst (η := η) (l := l) (j := j) (ϱ := aevalIdentity_8 p l) (hb.hp.indicatorInProof hS))
      (exactsConst (η := η) (l := l) (j := j) (ϱ := aevalIdentity_8 p l) (hb.hm.indicatorInProof hS))
    have e := (spanUnivIdentity (W := W) (finTwoArrowEquivFinCasesGt_2 hE) _ (isUnitMatrixZMod h)).1
    rw [spanUniv_4, spanUniv_4, spanIdentity_6, spanIdentity_6, hg.lEqZero, hg.singleIdentity_11] at e
    rw [hb.indicatorIdentity_2 D h hS _ hE, spanUniv_4, spanIdentity_6] at n₁
    rw [hg.lEqZero, hg.singleIdentity_11] at n₂
    simp only [matrixZMod_13, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zModEqOne_2, zModEqC] at n₂
    rw [matrixSubmoduleZMod_2, e]
    exact valuationStrictBound_3 n₁ (leAntisymmTransEq_3 n₂)
  · obtain ⟨-, powMemMem, iA⟩ := indepIff.1 (submoduleZMod_19 (p := p) (j := j))
    have i := iA.mono hg.rootSharpMordellConjecture fun _ _ e => e
    have u₃ := indepIff.2 ⟨hE, powMemMem, i⟩
    obtain ⟨eqvInProof_51, -, iX⟩ := indepIff.1 (u₃.comp (uniqueApplySymmApply (Equiv.prodAssoc _ _ _)) :
      IsUniformLocal (pairVariables (evenForm (column g 0)) (pairVariables (evenForm (column g 1)) (submoduleZMod_6 p j 2))))
    obtain ⟨τ, t₁, t₂⟩ := locIdentity_5 eqvInProof_51 iX fun z => Equiv.addRight z.2
    have tX : ∀ ω, evenForm (column g 0) (τ.1.symm ω) = evenForm (column g 0) ω + submoduleZMod_6 p j 2 ω := congrFun t₁
    have algebraMapTrace : ∀ ω, evenForm (column g 1) (τ.1.symm ω) = evenForm (column g 1) ω := fun ω => congrArg Prod.fst (congrFun t₂ ω)
    have tA : moveVar τ (submoduleZMod_6 p j 2) = submoduleZMod_6 p j 2 := funext fun ω => congrArg Prod.snd (congrFun t₂ ω)
    refine ⟨τ, ?_, ?_, tA, ?_⟩
    · rw [hg.submoduleZModIdentity_4]; funext ω; simp only [Function.comp_apply, tX, algebraMapTrace]; ring
    · rw [hg.submoduleZModIdentity_5]; funext ω; simp only [Function.comp_apply, tX, algebraMapTrace]; ring
    rw [boxMidIdentityEq, aevalIdentity_8, ← cardIdentity_24 powMemMem i.symm _ _ fun v _ => fix v]
    refine (submoduleSubmoduleMatrixMem {τ}).fib _ _ _ (fun v hvImpl _ e => ?_) τ rfl
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hvImpl
    obtain ⟨affineInProof, fL, -⟩ := zModInfty hE (s : OnePoint (ZMod p))
    obtain ⟨hIndepIff_7, hIndepIff_10, -⟩ := indepIff.1 affineInProof
    have hEvalEqBy : moveVar τ (onePointZMod (evenForm (column g 0)) (evenForm (column g 1)) (s : OnePoint (ZMod p))) =
        fun ω => onePointZMod (evenForm (column g 0)) (evenForm (column g 1)) (s : OnePoint (ZMod p)) ω + submoduleZMod_6 p j 2 ω := by
      funext ω; simp only [onePointZMod, Function.comp_apply, tX, algebraMapTrace]; ring
    rw [e, Function.Embedding.coeFn_mk, lab, isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq, hx.isCenteredEquivariant.eqv τ _ hIndepIff_7, ny.eqv τ _ hIndepIff_10, smul_comm, locIdentity τ powMemMem.1,
      tA, hEvalEqBy, show moveVar τ (onePointZMod_2 (evenForm (column g 0)) (evenForm (column g 1)) (s : OnePoint (ZMod p))) = _ from funext algebraMapTrace,
      boxMidIdentityEq (x _), boxMidIdentityEq (x _)]
    exact addIdentity_36 hx.isCenteredEquivariant.eqv hx.le (indepIff.2 ⟨affineInProof, powMemMem, i.mono fL fun _ _ e => e⟩) (ny.isCentered _ hIndepIff_10)
      (ny.eqv.aevalEqU hIndepIff_10)

end ArithmeticProofFramework.ResidueGeometry.LevelLift
