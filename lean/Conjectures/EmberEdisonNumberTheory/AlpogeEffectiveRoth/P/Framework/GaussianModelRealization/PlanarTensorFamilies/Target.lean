module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.CardElim
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.DualNumberFilterCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.SubBound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SizedPrimeCondition

variable {F F' : Flat} {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} {r : CardMonoCondition (SubmoduleFinrankBoundCondition_2 I) (SubmoduleFinrankBoundCondition_2 I)}

theorem DualNumberFilterCondition.tagIdentity_2 {r₀ : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h : DualNumberFilterCondition F F' I r) (h₀ : TagMatrixCondition_4 F r₀)
    {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, TagCondition I (b k).c) (ha : ∀ i, TagCondition I (a i).c) :
    r.N (Tag.map (extendCond I) ∘ b) (Tag.map (extendCond I) ∘ a) m = r₀.N b a m := by
  refine NNReal.coe_injective (tendsto_nhds_unique (h _ _ m) (((h₀ I b a m hb ha).comp tendstoGtDualNumber).congr
    fun z => leAntisymmEq one_pos (fun k => ?_) (fun i => ?_) m))
  · simp only [Function.comp, Tag.map, extendCondIdentity (hb k), one_mul]
    exact eqvInProof_2 _
  · simp only [Function.comp, Tag.map, one_mul]
    exact eqvInProof_11 (eqvInProof (extendCondEqv (ha i) z)) _

theorem DualNumberFilterCondition.inrExtendCond (hF : F.IsPositivelyHomogeneous) (h : DualNumberFilterCondition F F' I r) (p : MatrixMatrixCarrierCarrier I) :
    r.TagMatrixCondition_2 (.inr p) (extendCond I PartitionPath.zero) :=
  TagMatrixCondition_3.inrExtendCond F one_pos @h dualNumberFilter (Eventually.of_forall fun z => (extendCondAevalIff z).2) (inrNonpos hF p)

theorem DualNumberFilterCondition.inrExtendCond_3 (hm : ExpMulCondition F F') (hF' : F'.IsPositivelyHomogeneous) (h : DualNumberFilterCondition F F' I r) (p : MatrixMatrixCarrierCarrier I) :
    r.TagMatrixCondition (.inr p) (extendCond I PartitionPath.zero) :=
  PreorderMatrixColTagData.TagMatrixCondition_2.tagTranspose (DualNumberFilterCondition.inrExtendCond hF' (DualNumberFilterCondition.matrixGeneralLinearGroup hm @h) p)

theorem DualNumberFilterCondition.tendstoGtLog_2 (h : DualNumberFilterCondition F F' I r) (p : MatrixMatrixCarrierCarrier I) (hx : TagCondition I x) :
    Tendsto (fun z : ℕ × ValuationBoundUltrafilterCarrier => (evalEqZero 1 (evalEqZero_3 F I (.inr p) z) (cMFieldProperties_2 I z.2.2.2 x)).ex F 1) dualNumber_2
      (𝓝 (r.ackMembership ⟨.inr p, 0⟩ ⟨extendCond I x, 0⟩)) :=
  (TagMatrixCondition_3.ackMembership F @h _ _).congr fun z => leAntisymmMatrixEq one_pos (eqvInProof_2 _) (extendCondEqv hx z)

theorem pLtPow {ϑ p : ℝ} (hp : p < ϑ) : ∀ᶠ n : ℕ in atTop, p < ϑ ^ (1 + (1 / (n + 1) : ℝ)) := by
  have hexpImpl : Tendsto (fun n : ℕ => 1 + (1 / (n + 1) : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
  have hlim := (tendsto_const_nhds (x := ϑ)).rpow hexpImpl (Or.inr one_pos)
  rw [Real.rpow_one] at hlim
  exact hlim.eventually_const_lt hp

theorem DualNumberFilterCondition.target (hF : F.IsPositivelyHomogeneous) (h : DualNumberFilterCondition F F' I r) (hx : TagCondition I x) (hσ : 0 < valuationBound_22 I x)
    (hvImpl : FlatTendstoElimDistinctUltrafilter F I x) (b : ℝ) :
    BelowKillAckMembershipKillData_2 r (extendCond I PartitionPath.zero) (fun y => extendCond I (aevalIffEvalIff x y)) (valuationBound_22 I x) b (inrExtendCond_2 I x b) := by
  rw [inrIdentity_7 hx hσ]
  refine ⟨DualNumberFilterCondition.inrExtendCond hF @h _, fun y hy => le_of_forall_gt_imp_ge_of_dense fun p hp => ?_,
    le_of_forall_lt_imp_le_of_dense fun p hp => ?_⟩
  · exact le_of_tendsto (DualNumberFilterCondition.tendstoGtLog_2 @h _ (hx.aevalIffEvalIff y)) (dualNumberFilter_3 fun m =>
      Eventually.of_forall fun n => elimDistinctLeP hF hx hσ hvImpl (addMemIoc n).1 (addMemIoc m) hy hp)
  · rw [aevalIffIdentity_3]
    refine ge_of_tendsto (DualNumberFilterCondition.tendstoGtLog_2 @h _ (aevalIff_10 I)) (dualNumberFilter_3 fun m =>
      (pLtPow hp).mono fun n hn => ?_)
    filter_upwards [elimDistinctLeEvalIff hF hx hσ hvImpl (addMemIoc n).1 (addMemIoc m) hn] with Ξ powerSeriesCoeff_13
    filter_upwards [powerSeriesCoeff_13] with j hj
    exact hj.trans_eq (leAntisymmMatrixEq one_pos (eqvInProof_2 _) (eqvInProof aevalIff_13))

theorem belowKill {C R : Type} {r : CardMonoCondition C R} {c₀ u : C} {pr : ℝ → R} {σ b : ℝ} (hσ : 0 < σ)
    (h : BelowKillAckMembershipKillData_2 r.matrixGeneralLinearGroup c₀ pr σ (-b) u) : BelowKillAckMembershipKillData r c₀ pr σ b u where
  below := PreorderMatrixColTagData.TagMatrixCondition_2.tagTranspose h.below
  kill y hy := by simpa only [ackMembershipIdentity, mul_neg] using h.kill y hy
  mass := (subBound_20 hσ b).trans (h.mass.trans_eq (ackMembershipIdentity r _ _))

def cMFieldProperties_11 (F : Flat) (I : Finset BinaryIndex) : Option (MatrixMatrixCarrierCarrier I) → ∀ σ : ValuationBoundUltrafilterCarrier, mvPolynomialMatrix (UniformDyadicSample I σ.2.2)
  | none, _ => mvPolynomialMatrix.subInProof_9 _
  | some p, σ => (cMFieldProperties_6 F I p σ).matrixGeneralLinearGroup

def elimExtendCond (I : Finset BinaryIndex) (o : Option (MatrixMatrixCarrierCarrier I)) : SubmoduleFinrankBoundCondition_2 I := o.elim (extendCond I PartitionPath.zero) .inr

theorem valuationBoundFilter (I : Finset BinaryIndex) : ∀ᶠ σ in (valuationBound_6 : Filter ValuationBoundUltrafilterCarrier), Nonempty (UniformDyadicSample I σ.2.2) :=
  (tendstoGtValuationBound_2.eventually (eventually_ge_atTop #I)).mono fun _ => UniformDyadicSample.nonempty_of_isPushforward

theorem valuationBoundFilter_4 : IdealMembershipCondition (valuationBound_6 : Filter ValuationBoundUltrafilterCarrier) (cMFieldProperties_11 F I)
  | none => ⟨0, Eventually.of_forall fun _ => by simp [cMFieldProperties_11, mvPolynomialMatrix.idealMembership, mvPolynomialMatrix.subInProof_9]⟩
  | some p => by simpa only [cMFieldProperties_11, mvPolynomialMatrix.iSupCongrEuclideanSpaceEq] using valuationBoundFilter_2 p

theorem valuationBoundGtCMFieldProperties (hm : ExpMulCondition F F') (hF' : F'.IsPositivelyHomogeneous) :
    IocEvalIffCondition F (valuationBound_6 : Filter ValuationBoundUltrafilterCarrier) (cMFieldProperties_11 F' I) fun (_ : Unit) σ => mvPolynomialMatrix.subInProof_9 (UniformDyadicSample I σ.2.2) := by
  refine fun c _ => ⟨1, fun η hη => ?_⟩
  filter_upwards [tendstoGtValuationBound_2.eventually (eventually_ge_atTop #I)] with σ hσ
  have := UniformDyadicSample.nonempty_of_isPushforward hσ
  rcases c with _ | p
  · exact (leAntisymmMatrixEq one_pos (mvPolynomialMatrix.evalIff_14 η) (mvPolynomialMatrix.evalIff_14 η)).trans_le (oneIdentity_13 F zero_le_one 1).le
  · rw [cMFieldProperties_11, ← evalIffIdentity_10, transposeIdentityMatrixEq hm]
    refine (shiftUnfoldLe one_pos (evalIffEqZero hF' hη.1.le _ hσ).le _).trans ?_
    exact (leAntisymmMatrixEq one_pos (eqvInProof_2 _) (eqvEEqv (mvPolynomialMatrix.evalIff_14 η))).trans_le
      (oneIdentity_13 F' zero_le_one 1).le

theorem eqvInProof_31 (c : Option (MatrixMatrixCarrierCarrier I)) (z : ℕ × ValuationBoundUltrafilterCarrier) :
    (cMFieldProperties_4 F I (elimExtendCond I c) z).Eqv (injectiveEqAlgebraMap (cMFieldProperties_11 F I) c z) := by
  rcases c with _ | p
  · exact eqvE (extendCondAevalIff_4 z) (eqvInProof (mvPolynomialMatrix.evalIff_14 _))
  · rw [injectiveEqAlgebraMap, cMFieldProperties_11, ← evalIffIdentity_10]
    exact eqvInProof_2 _

theorem DualNumberFilterCondition.extendCondEqExp (hm : ExpMulCondition F F') (hF : F.IsPositivelyHomogeneous) (hF' : F'.IsPositivelyHomogeneous) (h : DualNumberFilterCondition F F' I r)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → SubmoduleFinrankBoundCondition_2 I) (v : Matrix ρ ι ℚ) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ i, ∃ o, elimExtendCond I o = a i) :
    (r.N (fun _ : ρ => ⟨extendCond I PartitionPath.zero, 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨extendCond I PartitionPath.zero, 0⟩)
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨extendCond I PartitionPath.zero, 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card ρ := by
  choose o ho using ha
  obtain rfl : a = fun i => elimExtendCond I (o i) := funext fun i => (ho i).symm
  set r' : CardMonoCondition (Option (MatrixMatrixCarrierCarrier I)) Unit :=
    r.pull (Tag.tagInProof (elimExtendCond I)) (Tag.tagInProof fun _ => extendCond I PartitionPath.zero) with hr'
  have hrk : TagMatrixCondition_3 F (A := fun z : ℕ × ValuationBoundUltrafilterCarrier => UniformDyadicSample I z.2.2.2) dualNumber_2 1 (injectiveEqAlgebraMap (cMFieldProperties_11 F' I))
      (fun _ _ => mvPolynomialMatrix.subInProof_9 _) r' :=
    TagMatrixCondition_3.congr F one_pos (TagMatrixCondition_3.pull F @h (elimExtendCond I) fun _ : Unit => extendCond I PartitionPath.zero)
      (fun c => Eventually.of_forall (eqvInProof_31 c)) fun _ => Eventually.of_forall extendCondAevalIff
  have hbelow : ∀ c, r'.TagMatrixCondition c none := by
    rintro (_ | p) ι κ _ _ b a m t
    · exact le_rfl
    · have e : ∀ c, Tag.tagInProof (elimExtendCond I) ∘ (fun o : Option ι => o.elim ⟨c, t⟩ a) =
          fun o => o.elim ⟨elimExtendCond I c, t⟩ (Tag.map (elimExtendCond I) ∘ a) := fun c => funext fun o => by cases o <;> rfl
      simp only [hr', PreorderMatrixColTagData.pull, e]
      exact DualNumberFilterCondition.inrExtendCond_3 hm hF' @h p _ _ m t
  have hpure := elimDistinctFilter hF (valuationBoundFilter I) valuationBoundFilter_4 (valuationBoundGtCMFieldProperties hm hF') (c₀ := none)
    (Eventually.of_forall fun _ => eqvInProof_2 _) @hrk hbelow o v hc
  simp only [hr', PreorderMatrixColTagData.pull, Sum.comp_elim] at hpure
  exact hpure

theorem elimEqExp_2 {C R κ ρ : Type} [Fintype κ] [Fintype ρ] [DecidableEq ρ] {r : CardMonoCondition C R} {c₀ : C} {r₀ : R}
    {b : κ → R} {v : Matrix κ ρ ℚ} {c : ℝ}
    (h : (r.matrixGeneralLinearGroup.N (fun _ : ρ => ⟨c₀, 0⟩) (Sum.elim (fun k => ⟨b k, c⟩) fun _ : ρ => ⟨r₀, 0⟩)
        (Matrix.fromCols v.transpose 1) : ℝ) =
      (Real.exp c - 1) * r.matrixGeneralLinearGroup.N (fun _ : ρ => ⟨c₀, 0⟩) (fun k => ⟨b k, 0⟩) v.transpose + Fintype.card ρ) :
    (r.N (Sum.elim (fun k => ⟨b k, -c⟩) fun _ : ρ => ⟨r₀, 0⟩) (fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromRows v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun k => ⟨b k, 0⟩) (fun _ : ρ => ⟨c₀, 0⟩) v + Fintype.card ρ := by
  rw [r.tagIdentity, r.tagIdentity, Sum.comp_elim, Matrix.transpose_fromCols, Matrix.transpose_transpose,
    Matrix.transpose_one] at h
  simpa only [Function.comp_def, Tag.existsCharZeroIsAlgClosed, neg_zero] using h

theorem cIdentity_30 {c : SubmoduleFinrankBoundCondition_2 I} {g : ℝ → ℝ}
    (h : c = extendCond I PartitionPath.zero ∨ ∃ x b, TagCondition I x ∧ 0 < valuationBound_22 I x ∧ c = inrExtendCond_2 I x (g b)) : ∃ o, elimExtendCond I o = c := by
  rcases h with rfl | ⟨x, b, hx, hσ, rfl⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some ⟨(x, g b), hx, hσ⟩, (inrIdentity_7 hx hσ _).symm⟩

structure IndepCondition (F F' : Flat) (r₀ : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)) : Prop where
  mirror : ExpMulCondition F F'
  evalDistinct_2 : F.IsPositivelyHomogeneous
  mirrorInProof_2 : F'.IsPositivelyHomogeneous
  mirrorInProof : TagMatrixCondition_4 F r₀
  elimInr_14 : MatrixMoveTagData r₀

variable {r₀ : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (S : IndepCondition F F' r₀) (h : DualNumberFilterCondition F F' I r)
include S h

theorem IndepCondition.srcStrictBound (x : PartitionPath BinaryIndex) (b : ℝ) (hx : TagCondition I x) (hσ : 0 < valuationBound_22 I x) :
    BelowKillAckMembershipKillData r (extendCond I PartitionPath.zero) (fun y => extendCond I (aevalIffEvalIff x y)) (valuationBound_22 I x) b (inrExtendCond_2 I x (-b)) :=
  belowKill hσ (DualNumberFilterCondition.target S.mirrorInProof_2 (DualNumberFilterCondition.matrixGeneralLinearGroup S.mirror @h) hx hσ
    (chainGtPowIdentity S.mirror S.mirrorInProof S.elimInr_14 hx) (-b))

theorem IndepCondition.target (x : PartitionPath BinaryIndex) (b : ℝ) (hx : TagCondition I x) (hσ : 0 < valuationBound_22 I x) :
    BelowKillAckMembershipKillData_2 r (extendCond I PartitionPath.zero) (fun y => extendCond I (aevalIffEvalIff x y)) (valuationBound_22 I x) b (inrExtendCond_2 I x b) :=
  DualNumberFilterCondition.target S.evalDistinct_2 @h hx hσ (chainGtPowIdentity_2 S.mirrorInProof S.elimInr_14 hx) b

omit S h in
def IndepCondition.valuationEqAlgebraMap (S : IndepCondition F F' r₀) (h : DualNumberFilterCondition F F' I r) (hs : r.LocSubmoduleCondition_2) : InjectiveIdentityMatrixAgreeTagData r₀ I where
  C := SubmoduleFinrankBoundCondition_2 I
  R := SubmoduleFinrankBoundCondition_2 I
  r := r
  pc := extendCond I
  pr := extendCond I
  injectiveIdentity x b := inrExtendCond_2 I x (-b)
  sτ := inrExtendCond_2 I
  matrixInProof_95 := hs
  agree := DualNumberFilterCondition.tagIdentity_2 @h S.mirrorInProof
  source := S.srcStrictBound @h
  target := S.target @h
  extendCondEqExp a v _ hc ha := DualNumberFilterCondition.extendCondEqExp S.mirror S.evalDistinct_2 S.mirrorInProof_2 @h a v hc fun i => cIdentity_30 (ha i)
  aevalIff_20 b v _ hc hb := elimEqExp_2 (DualNumberFilterCondition.extendCondEqExp S.mirror.symm S.mirrorInProof_2 S.evalDistinct_2 (DualNumberFilterCondition.matrixGeneralLinearGroup S.mirror @h)
    b v.transpose hc fun k => cIdentity_30 (g := id) (hb k))

end ArithmeticProofFramework.FlatRealization.SizedPrimeCondition
