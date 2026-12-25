import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.ArithmeticCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubIsCompl
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.AEqTop

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AbcPolynomialMethod
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (intermediateFieldAlgebraicClosure subringInProof existsCastSubmatrix SubalgebraEndIdemSupportIdentityData MatrixMvPolynomialMatrixZeroLocus IdealIndRenameBindData fIff morGt)
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials (elimInr)

private theorem addBound_422 {L : Type*} [CompleteRankLattice L] {V V' Y T E Z : L} (hV : IsCompl V V')
    (hY : Y = Y ⊓ V ⊔ Y ⊓ V') (hE : E ≤ V) (hZImpl : Z ≤ Y ⊔ V' ⊔ T) :
    val (E ⊓ Z) ≤ val (E ⊓ Y) + val T := by
  have cut : V ⊓ (Y ⊔ V') ≤ Y := by
    have h : Y ⊔ V' ≤ Y ⊓ V ⊔ V' :=
      sup_le (hY.le.trans (sup_le_sup_left inf_le_right _)) le_sup_right
    refine (inf_le_inf_left V h).trans ?_
    rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right, hV.symm.inf_eq_bot, sup_bot_eq]
    exact inf_le_left
  have h₁ : val (E ⊓ Z) ≤ val (E ⊓ (Y ⊔ V' ⊔ T)) := RealValuedLattice.strictMonotoneLe (inf_le_inf_left E hZImpl)
  have h₂ := RealValuedLattice.subLeAdd E (le_sup_left : Y ⊔ V' ≤ Y ⊔ V' ⊔ T)
  have h₃ := RealValuedLattice.val_sup_add_val_inf (Y ⊔ V') T
  have h₄ := CompleteRankLattice.padicValRatNonneg ((Y ⊔ V') ⊓ T)
  have h₅ : val (E ⊓ (Y ⊔ V')) ≤ val (E ⊓ Y) :=
    RealValuedLattice.strictMonotoneLe (le_inf inf_le_left ((inf_le_inf_right _ hE).trans cut))
  linarith

private theorem measurableSetInProof_22 {B Ω : Type} [Finite B] [MeasurableSpace Ω] {q : B → Ω → Prop}
    (h : ∀ β, MeasurableSet {ω | q β ω}) : MeasurableSet {ω | ∀ β, q β ω} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h

section measurabilityInProof
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

private theorem polynomialLeB {g : M.toSubmoduleSystem.subalgebraEnd} (f : Polynomial K) {n : ℕ} {A B : M.Sub Unit}
    (hA : A ≤ Sub.subInProof_18 (g ^ n) ⊥) (h : ∀ i ≤ n, A.subInProof_3 (g ^ i) ≤ B) :
    A.subInProof_3 (Polynomial.aeval g f) ≤ B := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Sub.sumLeB fun i _ => (Sub.smulMemLe _ _ _).trans ?_
  rcases le_total i n with hi | hi
  · exact h i hi
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_add, Sub.mulIdentity_15]
    exact ((Sub.monotoneLLe _ ((Sub.galoisConnectionSub _).l_le hA)).trans (Sub.subEqBot_5 _).le).trans bot_le

private theorem polynomialLeA_3 {g : M.toSubmoduleSystem.subalgebraEnd} (f : Polynomial K) {A : M.Sub Unit}
    (hA : A.subInProof_3 g ≤ A) : A.subInProof_3 (Polynomial.aeval g f) ≤ A := by
  have pow : ∀ i : ℕ, A.subInProof_3 (g ^ i) ≤ A := by
    intro i
    induction i with
    | zero => rw [pow_zero, Sub.aIdentity_4]
    | succ i ih =>
      rw [pow_succ, Sub.mulIdentity_15]
      exact (Sub.monotoneLLe _ hA).trans ih
  rw [Polynomial.aeval_eq_sum_range]
  exact Sub.sumLeB fun i _ => (Sub.smulMemLe _ _ _).trans (pow i)

private theorem sBound_13 {ι : Type} {G : SubalgebraEndIdemSupportIdentityData M ι} {S : M.Sub Unit} (hS : G.IsLocalRingIdealCondition S)
    (s : Set ι) : S.subInProof_3 (G.degreeOfEqMinpoly s) ≤ S := by
  classical
  unfold SubalgebraEndIdemSupportIdentityData.degreeOfEqMinpoly Finsupp.sum
  refine Sub.sumLeB fun i _ => ?_
  dsimp only
  split_ifs
  · exact hS i
  · exact (Sub.botIdentity S).trans_le bot_le
private theorem polynomialIdentity_96 {ι : Type} {G : SubalgebraEndIdemSupportIdentityData M ι} {H U : Set ι} (hdisj : Disjoint H U)
    {g : M.toSubmoduleSystem.subalgebraEnd} (hU : (G.intermediateFieldGt U).subInProof_3 g ≤ G.intermediateFieldGt U)
    (hHUImpl : (G.intermediateFieldGt (H ∪ U)).subInProof_3 g ≤ G.intermediateFieldGt (H ∪ U))
    {f : Polynomial K} (hf : f.coeff 0 = 1) {h : ℕ} {A : M.Sub Unit} (hComputableGt_2 : A ≤ G.intermediateFieldGt H)
    (hA : A ≤ Sub.subInProof_18 (g ^ h) ⊥) :
    rank A = rank ((A.subInProof_3 (Polynomial.aeval g f)).subInProof_3 (G.degreeOfEqMinpoly H)) := by
  set F := Polynomial.aeval g f with hF
  have mulIdentity_67 : ∀ s, G.degreeOfEqMinpoly s * G.degreeOfEqMinpoly s = G.degreeOfEqMinpoly s := fun s => by rw [G.mulEqInter, Set.inter_self]
  set B := A ⊓ Sub.subInProof_18 (G.degreeOfEqMinpoly H * F) ⊥ with hB
  have hBUImpl : B.subInProof_3 F ≤ G.intermediateFieldGt U := by
    rw [Sub.iffSub_2]
    intro x hx
    have h₁ := polynomialLeA_3 f hHUImpl
      ⟨x, (inf_le_left.trans (hComputableGt_2.trans (G.sBoundSubLe fun t ht _ => Or.inl ht))) hx, rfl⟩
    have h₂ : (G.degreeOfEqMinpoly H).1 (F.1 (x ())) = 0 := congrFun (Sub.subIff_3.1 (Sub.iffIffSub_2.1 hx.2)) ()
    change _ ∈ (Sub.subInProof_3 (G.degreeOfEqMinpoly (H ∪ U)) ⊤).1 at h₁
    change _ ∈ (Sub.subInProof_3 (G.degreeOfEqMinpoly U) ⊤).1
    rw [Sub.subIff_15 (mulIdentity_67 _)] at h₁ ⊢
    rintro ⟨⟩
    have h₃ := h₁ ()
    rw [G.unionEqAdd hdisj] at h₃
    change (G.degreeOfEqMinpoly H).1 (F.1 (x ())) + (G.degreeOfEqMinpoly U).1 (F.1 (x ())) = F.1 (x ()) at h₃
    rw [h₂, zero_add] at h₃
    exact h₃
  have isRelPrimeBind : IsCoprime f Polynomial.X := ⟨1, -f.divX, by
    have e₀ := Polynomial.X_mul_divX_add f
    rw [hf, Polynomial.C_1] at e₀
    linear_combination -e₀⟩
  obtain ⟨u, w, huw⟩ := isRelPrimeBind.pow_right (n := h)
  have one : Polynomial.aeval g u * F + Polynomial.aeval g w * g ^ h = 1 := by
    simpa [hF] using congrArg (Polynomial.aeval g) huw
  have hBle : B ≤ G.intermediateFieldGt U := by
    refine (Sub.aIdentity_4 B).ge.trans ?_
    rw [← one]
    refine (Sub.addBound_11 _ _ _).trans (sup_le ?_ ?_) <;> rw [Sub.mulIdentity_15]
    · exact (Sub.monotoneLLe _ hBUImpl).trans (polynomialLeA_3 u hU)
    · exact (Sub.monotoneLLe _ ((Sub.galoisConnectionSub _).l_le (inf_le_left.trans hA))).trans
        ((Sub.subEqBot_5 _).trans_le bot_le)
  have hB0 : B = ⊥ := by
    have h₁ := le_inf (inf_le_left.trans hComputableGt_2) hBle
    rwa [← G.interIdentity_3, hdisj.inter_eq, G.emptyEqBot, le_bot_iff] at h₁
  have h₁ := subIdentity_6 (G.degreeOfEqMinpoly H * F) A
  rwa [← hB, hB0, FiniteMassSubmoduleSystem.rank_bot, add_zero, Sub.mulIdentity_15] at h₁
end measurabilityInProof

section LocSubmoduleCondition_2
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}

private theorem singleEqAdd_2 (t : elimInr dep → ℕ) (β β' : elimInr dep) (i : ℕ) :
    elimInrDep_5 p (t + Pi.single β (p ^ β.1.2 * i)) β' =
      elimInrDep_5 p t β' + if β' = β then (i : ℝ) else 0 := by
  unfold elimInrDep_5
  rcases eq_or_ne β' β with rfl | h
  · have hp : (p : ℝ) ^ β'.1.2 ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    simp only [Pi.add_apply, Pi.single_eq_same, ite_true]
    push_cast
    field_simp
  · simp [h]

private theorem powEqSingle (Z : PrimeDepElimInrDepData p dep) (β : elimInr dep) (k : ℕ) (t : elimInr dep → ℕ) :
    Z.ν β ^ k * Z.G.π t = Z.G.π (t + Pi.single β k) * Z.ν β ^ k := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, Z.atTopAlgebraMap, ← mul_assoc, ih, mul_assoc, ← pow_succ, add_assoc,
      ← Pi.single_add, add_comm 1 k]

private theorem powBoundInProof_594 (Z : PrimeDepElimInrDepData p dep) (β : elimInr dep) (i : ℕ)
    {H H' : Set (elimInr dep → ℕ)} (h : ∀ t ∈ H, ∀ t' : elimInr dep → ℕ,
      (∀ β', elimInrDep_5 p t' β' = elimInrDep_5 p t β' + if β' = β then (i : ℝ) else 0) → t' ∈ H') :
    (Z.G.intermediateFieldGt H).subInProof_3 ((Z.ν β ^ p ^ β.1.2) ^ i) ≤ Z.G.intermediateFieldGt H' := by
  rw [← pow_mul]
  refine (Z.G.sBoundSubIdentityLe (φ := (· + Pi.single β (p ^ β.1.2 * i))) (fun t => ?_) H).trans
    (Z.G.sBoundSubLe ?_)
  · conv_lhs => rw [← Z.G.idem t, ← mul_assoc, powEqSingle]
  · rintro _ ⟨t, ht, rfl⟩ -
    exact h t ht _ (singleEqAdd_2 t β · i)
end LocSubmoduleCondition_2

theorem scaleLen : LiftConditionCondition_6 := by
  intro scale len p _ ι _ _ dep n a e σ S I β hβ
  set b := Fintype.card (elimInr dep)
  set P := distBound_6 b n a e σ
  obtain ⟨boundedDegree_143, hArithmeticIdentity_2, -, hSpectralNormIdentity, -, -, -, -⟩ := scale b n a e σ P S.sizes rfl
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast S.sizes.blocks
  have ha : 3 ≤ a := S.sizes.tail.1
  have hA : P.A = n * a * σ := rfl
  set h := ⌈P.N⌉₊
  have hhN : (h : ℝ) < P.N + 1 := Nat.ceil_lt_add_one (by linarith)
  have listHeightLog : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hσ : 0 < σ := by linarith
  have hn : (β.1.2 : ℝ) + 1 ≤ n := by
    have h₁ := β.2
    have h₂ := (S.depth β.1.1).2
    exact_mod_cast (by omega : β.1.2 + 1 ≤ n)
  have hn1 : (1 : ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) β.1.2]
  set q := p ^ β.1.2
  obtain ⟨f, rEqZero, hf⟩ := S.Z.last β
  set g := S.Z.ν β ^ q with hg
  set F := Polynomial.aeval g f
  set H : Set (elimInr dep → ℕ) := {t | ∀ β', elimInrDep_5 p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Ico (P.Δ + 3) (2 * P.Δ + 3)}
  set U : Set (elimInr dep → ℕ) := {t | (∀ β' ≠ β, elimInrDep_5 p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Ico (P.Δ + 3) (2 * P.Δ + 3)) ∧ 2 * P.Δ + 3 ≤ elimInrDep_5 p t β}
  have hIcoIdentity_5 : ∀ t ∈ H, elimInrDep_5 p t β ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3) := fun t ht => by
    simpa [hβ] using ht β
  have hdisj : Disjoint H U :=
    Set.disjoint_left.2 fun t ht hu => by linarith [(hIcoIdentity_5 t ht).2, hu.2]
  set V := S.Z.G.intermediateFieldGt H ⊓ Sub.subInProof_18 (S.Z.ν β ^ (q * h)) ⊥
  have hkerImpl : V ≤ Sub.subInProof_18 (g ^ h) ⊥ := by rw [hg, ← pow_mul]; exact inf_le_right
  have hInfLeLeftIdentity : V ≤ S.Z.G.intermediateFieldGt H := inf_le_left
  have hAddGt : (S.Z.G.intermediateFieldGt U).subInProof_3 g ≤ S.Z.G.intermediateFieldGt U := by
    have := powBoundInProof_594 S.Z.toPrimeDepElimInrDepData β 1 (H := U) (H' := U) fun t ht t' ht' => by
      refine ⟨fun β' hNeInProof => ?_, ?_⟩
      · simp only [ht' β', hNeInProof, ↓reduceIte, add_zero]
        exact ht.1 β' hNeInProof
      · simp only [ht' β, ↓reduceIte, Nat.cast_one]
        linarith [ht.2]
    rwa [pow_one] at this
  have hHUImpl : (S.Z.G.intermediateFieldGt (H ∪ U)).subInProof_3 g ≤ S.Z.G.intermediateFieldGt (H ∪ U) := by
    have := powBoundInProof_594 S.Z.toPrimeDepElimInrDepData β 1 (H := H ∪ U) (H' := H ∪ U) fun t ht t' ht' => by
      have other : ∀ β' ≠ β, elimInrDep_5 p t' β' = elimInrDep_5 p t β' := fun β' hNeInProof => by
        simp only [ht' β', hNeInProof, ↓reduceIte, add_zero]
      have top : elimInrDep_5 p t' β = elimInrDep_5 p t β + 1 := by
        simp only [ht' β, ↓reduceIte, Nat.cast_one]
      rcases ht with ht | ht
      · by_cases hlt : elimInrDep_5 p t' β < 2 * P.Δ + 3
        · refine Or.inl fun β' => ?_
          rcases eq_or_ne β' β with rfl | hNeInProof
          · simp only [hβ, ↓reduceIte, sub_zero]
            exact ⟨by linarith [(hIcoIdentity_5 t ht).1], hlt⟩
          · rw [other β' hNeInProof]
            exact ht β'
        · exact Or.inr ⟨fun β' hNeInProof => (other β' hNeInProof).symm ▸ ht β', not_lt.1 hlt⟩
      · exact Or.inr ⟨fun β' hNeInProof => (other β' hNeInProof).symm ▸ ht.1 β' hNeInProof, by linarith [ht.2]⟩
    rwa [pow_one] at this
  have step₁ : rank V = rank ((V.subInProof_3 F).subInProof_3 (S.Z.G.degreeOfEqMinpoly H)) :=
    polynomialIdentity_96 hdisj hAddGt hHUImpl rEqZero hInfLeLeftIdentity hkerImpl
  set a' := P.A - P.Δ - 9 with ha'
  set a₀ := P.A - P.Δ - h - 6 with ha₀
  set Yb := S.X.Y (Pi.single β (p ^ β.1.2)) (Pi.single β 1) 0 a'
  set Ξ := S.X.Ξ β (a₀ + a')
  set E := P.subringPadicAlgCl ∩ {ω : subringInProof (elimInr dep) | a₀ ≤ (ω β).1}
  set subringElimInr_2 := P.subringPadicAlgCl ∩ {ω : subringInProof (elimInr dep) | ∀ β', P.y ω β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Icc P.Δ (2 * P.Δ + 6)}
  set T := {ω : subringInProof (elimInr dep) | ∃ β', P.R ≤ (ω β').2} with hT
  have measurableSetSubring_9 : MeasurableSet (P.subringPadicAlgCl : Set (subringInProof (elimInr dep))) := P.measurableSetSubring_2
  have measurableSetSubring_8 : MeasurableSet (P.subringInProof_28 : Set (subringInProof (elimInr dep))) := P.measurableSetSubring
  have rangeIff_2 : MeasurableSet (P.subringInProof_49 : Set (subringInProof (elimInr dep))) := P.measurableSetSubring_4
  have idealMvPolynomial : MeasurableSet {ω : subringInProof (elimInr dep) | a₀ ≤ (ω β).1} :=
    measurableSet_le measurable_const (by fun_prop)
  have matrixSumApply : MeasurableSet E := measurableSetSubring_9.inter idealMvPolynomial
  have my := P.measurableSubring (B := elimInr dep)
  have hMeasurableIdentity : ∀ β', Measurable fun ω : subringInProof (elimInr dep) => P.y ω β' :=
    fun β' => (measurable_pi_apply β').comp my
  have hMeasurableSetIdentity_4 : MeasurableSet subringElimInr_2 :=
    measurableSetSubring_9.inter (measurableSetInProof_22 fun β' => (hMeasurableIdentity β').sub_const _ measurableSet_Icc)
  have hElimInrDep : ∀ τ : elimInr dep → ℝ,
      MeasurableSet (P.subringPadicAlgCl ∩ {ω : subringInProof (elimInr dep) | ∀ β', |P.y ω β' - τ β'| ≤ 3}) :=
    fun τ => measurableSetSubring_9.inter (measurableSetInProof_22 fun β' =>
      measurableSet_le (continuous_abs.measurable.comp ((hMeasurableIdentity β').sub_const _)) measurable_const)
  have addMembership : MeasurableSet T := by
    rw [hT, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun β' => measurableSet_le measurable_const (by fun_prop)
  have hSubringIdentity_18 : P.subringPadicAlgCl ⊆ (P.subringInProof_28 : Set (subringInProof (elimInr dep))) := fun ω hω β' => ⟨(hω.1 β').1, (hω.2 β').1⟩
  have coreInProof_94 : S.X.C.cell E ≤ S.X.M P :=
    S.X.C.cellBound matrixSumApply measurableSetSubring_8 (LE.le.eventuallySubset (Set.inter_subset_left.trans hSubringIdentity_18))
  set W := V.subInProof_3 F
  set hExpIdentityIdentity := S.Z.L.lift Ξ
  have hWY : W ≤ S.Z.L.lift Yb := by
    refine (Sub.monotoneLLe _ hInfLeLeftIdentity).trans (S.Z.G.sBound_3 fun t ht => hf t a' ?_)
    linarith [(hIcoIdentity_5 t ht).2]
  have withTopInProof_5 : W ≤ S.Z.L.lift (S.X.C.cell E) := by
    refine polynomialLeB f hkerImpl fun i hi => ?_
    refine (Sub.monotoneLLe _ hInfLeLeftIdentity).trans ((powBoundInProof_594 S.Z.toPrimeDepElimInrDepData β i
      (H' := {t' | ∃ t ∈ H, ∀ β',
        elimInrDep_5 p t' β' = elimInrDep_5 p t β' + if β' = β then (i : ℝ) else 0})
      fun t ht t' ht' => ⟨t, ht, ht'⟩).trans (S.Z.G.coordLeWithZero fun t' ht' => ?_))
    obtain ⟨t, ht, ht'⟩ := ht'
    refine (S.Z.L.le_lift t').trans (S.Z.L.mono (S.X.C.cellBound (hElimInrDep _) matrixSumApply
      (LE.le.eventuallySubset fun ω hω => ⟨hω.1, ?_⟩)))
    have h₁ := (abs_le.1 (hω.2 β)).2
    simp only [ht' β, ↓reduceIte, IdealIndRenameBindData.y] at h₁
    have h₂ := (hIcoIdentity_5 t ht).2
    have h₃ : (i : ℝ) ≤ h := by exact_mod_cast hi
    change a₀ ≤ (ω β).1
    linarith
  have hCellEqBy_2 : S.X.submoduleMatrix_5 P ≤ S.X.C.cell P.subringInProof_49ᶜ ⊔ S.X.C.cell T := by
    rw [← S.X.C.hCellIdentity_2 _ _ rangeIff_2.compl addMembership]
    refine S.X.C.cellBound (measurableSetSubring_8.diff measurableSetSubring_9) (rangeIff_2.compl.union addMembership)
      (LE.le.eventuallySubset fun ω hω => ?_)
    by_contra hScIdentity_4
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, hT, Set.mem_ofPred_eq, not_exists,
      not_le] at hScIdentity_4
    exact hω.2 ⟨hScIdentity_4.1, fun β' => ⟨(hω.1 β').2, hScIdentity_4.2 β'⟩⟩
  have keep : Yb = Yb ⊓ S.X.C.cell P.subringInProof_49 ⊔ Yb ⊓ S.X.C.cell P.subringInProof_49ᶜ :=
    S.X.singleIdentity_26 β a' {v | ∀ β', P.A ≤ v β' ∧ v β' < P.A + P.Δ} (measurableSetInProof_22 fun β' =>
      (measurableSet_le measurable_const (measurable_pi_apply β')).inter
        (measurableSet_lt (measurable_pi_apply β') measurable_const))
  set Q := S.X.C.cell E ⊓ (Yb ⊓ S.X.M P ⊔ S.X.submoduleMatrix_5 P)
  have hQdisj : Q ≤ S.X.M P := inf_le_left.trans coreInProof_94
  have hCellIdentity_8 : rank Q ≤ rank (S.X.C.cell E ⊓ Yb) + rank (S.X.C.cell T) :=
    addBound_422 (S.X.C.isComplCell rangeIff_2) keep
      (S.X.C.cellBound matrixSumApply rangeIff_2 (LE.le.eventuallySubset fun ω hω => hω.1.1))
      (by rw [sup_assoc]; exact sup_le_sup inf_le_left hCellEqBy_2)
  have coneInProof_9 : rank (S.X.C.cell T) = (existsCastSubmatrix (fIff dep) (σ ^ 2)).real T := by
    rw [← FiniteMassSubmoduleSystem.subCardEq, S.X.C.hCellEqReal T addMembership, S.X.law]
  have hCellIdentity_5 : S.X.C.cell E ⊓ Yb ≤ Q ⊓ Ξ :=
    le_inf (le_inf inf_le_left (le_sup_of_le_left (le_inf inf_le_right (inf_le_left.trans coreInProof_94))))
      ((inf_le_inf_right _
        (S.X.C.cellBound matrixSumApply idealMvPolynomial (LE.le.eventuallySubset Set.inter_subset_right))).trans
          (S.X.inf_le β a₀ a'))
  have symNeZero_2 : rank W - rank (W ⊓ hExpIdentityIdentity) ≤ (existsCastSubmatrix (fIff dep) (σ ^ 2)).real T + 1 / (4 * σ) := by
    have hWLePow : W ≤ S.Z.L.lift Q := by
      have h₁ := le_inf withTopInProof_5 hWY
      rwa [← S.Z.L.hLiftIdentity Yb, ← S.Z.L.lift_inf _ _ le_sup_right] at h₁
    have m₁ := rank_sup_add_rank_inf W hExpIdentityIdentity
    have m₂ := rank_sup_add_rank_inf (S.Z.L.lift Q) hExpIdentityIdentity
    have m₃ := powLePowLeftSuccLeSuccLe (sup_le_sup_right hWLePow hExpIdentityIdentity)
    have m₄ := powLePowLeftSuccLeSuccLe (le_inf (S.Z.L.mono inf_le_left) (S.Z.L.mono inf_le_right) :
      S.Z.L.lift (Q ⊓ Ξ) ≤ S.Z.L.lift Q ⊓ hExpIdentityIdentity)
    have hMaxEqLeTrans := (len p (elimInr dep) (fIff dep) S.Ω S.Z.N (σ ^ 2) (1 / (4 * σ)) 3 S.X.toMatrixMvPolynomialMatrixZeroLocus P S.Z.G
      (elimInrDep_5 p) S.Z.L Q (Q ⊓ Ξ) hQdisj).2 inf_le_left
    have hAevalIdentityIdentity := powLePowLeftSuccLeSuccLe hCellIdentity_5
    linarith
  have hIccIdentity : rank (hExpIdentityIdentity ⊓ S.Z.G.intermediateFieldGt H) ≤
      Real.exp (-(a - 1) ^ 2 / 4) * (existsCastSubmatrix (fIff dep) (σ ^ 2)).real subringElimInr_2 + 1 / (4 * σ) := by
    have familyInProof_3 : S.Z.G.intermediateFieldGt H ≤ S.Z.L.lift (S.X.C.cell subringElimInr_2) := by
      refine S.Z.G.coordLeWithZero fun t ht => (S.Z.L.le_lift t).trans (S.Z.L.mono (S.X.C.cellBound
        (hElimInrDep _) hMeasurableSetIdentity_4 (LE.le.eventuallySubset fun ω hω => ⟨hω.1, fun β' => ?_⟩)))
      have h₁ := abs_le.1 (hω.2 β')
      have h₂ := ht β'
      exact ⟨by linarith [h₂.1], by linarith [h₂.2]⟩
    have hCellIdentity_7 : S.X.submoduleMatrix_5 P ≤ S.X.C.cell subringElimInr_2ᶜ :=
      S.X.C.cellBound (measurableSetSubring_8.diff measurableSetSubring_9) hMeasurableSetIdentity_4.compl (LE.le.eventuallySubset fun ω hω hScIdentity_4 => hω.2 hScIdentity_4.1)
    set S₂ := S.X.C.cell subringElimInr_2 ⊓ (Ξ ⊓ S.X.M P ⊔ S.X.submoduleMatrix_5 P) with hS₂
    have h₁ : hExpIdentityIdentity ⊓ S.Z.G.intermediateFieldGt H ≤ S.Z.L.lift S₂ := by
      rw [hS₂, S.Z.L.lift_inf _ _ le_sup_right, S.Z.L.hLiftIdentity]
      exact le_inf (inf_le_right.trans familyInProof_3) inf_le_left
    have h₂ := (Set.mem_Icc.1 (S.Z.L.length S₂)).2
    have h₃ : rank S₂ ≤ rank (S.X.C.cell subringElimInr_2 ⊓ Ξ) + rank (⊥ : S.Ω.Sub Unit) :=
      addBound_422 (S.X.C.isComplCell hMeasurableSetIdentity_4) (S.X.comapBound β _ subringElimInr_2 hMeasurableSetIdentity_4) le_rfl
        (sup_le (inf_le_left.trans (le_sup_left.trans le_sup_left))
          (hCellIdentity_7.trans (le_sup_right.trans le_sup_left)))
    rw [FiniteMassSubmoduleSystem.rank_bot, add_zero] at h₃
    have h₄ := S.X.tail β subringElimInr_2 (a₀ + a') ((a - 1) * σ) hMeasurableSetIdentity_4 (mul_nonneg (by linarith) hσ.le)
      fun ω hω => by
      obtain ⟨hRLeG, hy⟩ := hω
      have hInrIdentity_7 := hy β
      simp only [hβ, ↓reduceIte, sub_zero, IdealIndRenameBindData.y, Set.mem_Icc] at hInrIdentity_7
      have hvImpl := (hRLeG.1 β).2
      simp only [morGt] at hvImpl
      have hJImpl : (fIff dep β : ℝ) = β.1.2 := rfl
      rw [hJImpl]
      have hJ0Impl : (0 : ℝ) ≤ β.1.2 := Nat.cast_nonneg _
      have hJ1 : (0 : ℝ) < β.1.2 + 1 := by linarith
      suffices (β.1.2 * (ω β).1 + (ω β).2) / (β.1.2 + 1) ≤ a₀ + a' - (a - 1) * σ - (ω β).1 by
        linarith
      rw [div_le_iff₀ hJ1]
      have hQ : 0 ≤ 2 * P.Δ + h + 15 + (a - 1) * σ := by
        linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a - 1) hσ.le]
      have p₁ : 0 ≤ (n - (β.1.2 + 1)) * (2 * P.Δ + h + 15 + (a - 1) * σ) :=
        mul_nonneg (by linarith) hQ
      have p₂ : 0 ≤ (n - 1) * (σ - 2 * P.Δ - h - 15) := mul_nonneg (by linarith) (by linarith)
      have p₃ : 0 ≤ (2 * β.1.2 + 1) * (n * a * σ - (ω β).1) :=
        mul_nonneg (by linarith) (by linarith)
      have lin : (ω β).2 ≤ σ - 2 * P.Δ - h - 15 := by linarith
      rw [ha₀, ha', hA]
      linear_combination p₁ + p₂ + p₃ + lin
    rw [S.X.law] at h₄
    have hexpImpl : -((a - 1) * σ) ^ 2 / (4 * σ ^ 2) = -(a - 1) ^ 2 / 4 := by
      have := hσ.ne'
      field_simp
    rw [hexpImpl] at h₄
    have h₅ := powLePowLeftSuccLeSuccLe h₁
    have h₆ := valueNonneg_5 (S₂ ⊓ S.X.submoduleMatrix_5 P)
    have h₇ := powLePowLeftSuccLeSuccLe (inf_le_left : S₂ ⊓ S.X.M P ≤ S₂)
    have h₈ := powLePowLeftSuccLeSuccLe (inf_comm (S.X.C.cell subringElimInr_2) Ξ ▸ le_rfl : S.X.C.cell subringElimInr_2 ⊓ Ξ ≤ S.X.C.cell subringElimInr_2 ⊓ Ξ)
    linarith
  have hη : 1 / (4 * σ) + 1 / (4 * σ) = 1 / (2 * σ) := by
    have := hσ.ne'
    field_simp
    ring
  have e₁ := subIdentity_6 (S.Z.G.degreeOfEqMinpoly H) W
  have e₂ := subIdentity_6 (S.Z.G.degreeOfEqMinpoly H) (W ⊓ hExpIdentityIdentity)
  have e₃ := powLePowLeftSuccLeSuccLe (inf_le_inf_right (Sub.subInProof_18 (S.Z.G.degreeOfEqMinpoly H) ⊥) (inf_le_left : W ⊓ hExpIdentityIdentity ≤ W))
  have e₄ : (W ⊓ hExpIdentityIdentity).subInProof_3 (S.Z.G.degreeOfEqMinpoly H) ≤ hExpIdentityIdentity ⊓ S.Z.G.intermediateFieldGt H :=
    le_inf ((Sub.monotoneLLe _ inf_le_right).trans
      (sBound_13 (S.Z.L.submoduleIdentity _ (S.X.comapBound β _)) H)) (Sub.monotoneLLe _ le_top)
  have e₅ := powLePowLeftSuccLeSuccLe e₄
  have e₆ := valueNonneg_5 (W ⊓ hExpIdentityIdentity ⊓ Sub.subInProof_18 (S.Z.G.degreeOfEqMinpoly H) ⊥)
  rw [step₁]
  linarith

end Arithmetic.AbcPolynomialMethod
