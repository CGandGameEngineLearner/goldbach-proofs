module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.FinBound
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.Isomorphic
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.MeasureLeScalarColumnImage
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.TendstoGtAtTop
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.LamIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.IsClosed

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.Ultralimits
open RadialMetricAction RealValuedLattice

namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.subalgebraInProof_3}
variable {V V' : S.arithmeticActionSubring} {w : S.TorCondition}

private theorem redIdentity_9 (P : Nat.Primes) (U : S.A.M.Sub Unit) : val (S.A.red P U) = val U := S.A.rank_red P U

private theorem redBound_4 (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.IsStepGenerated U) (h' : S.A.IsStepGenerated U') :
    val (S.A.red P (U ⊔ U')) - val (S.A.red P U ⊔ S.A.red P U') ≤ S.A.localJoinDefect P U U' := by
  have fin := ArithmeticGaussianGeometry.matrixDistinct P
    (S.d.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) _ (ArithmeticGaussianGeometry.submoduleSystemDirectSumSubmodules h h'))
  have cast : ∀ (K : Type) [CommRing K],
      intMatrixCast K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 :=
    fun K _ => by ext i (j | j) <;> simp
  obtain ⟨le, index⟩ := S.A.map_red_le_and_rel_le P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (ArithmeticGaussianGeometry.directSumSubspace U U')
  have bound := ENNReal.toReal_mono fin index
  rw [FiniteMassSubmoduleSystem.relEqSub le, ← ArithmeticGaussianGeometry.toRealIdentity, ← ArithmeticGaussianGeometry.matrixIdentity_86] at bound
  simpa only [ArithmeticGaussianGeometry.directSumSubspace, cast, S.A.red_directSum, SubmoduleSystem.Sub.directSumSubmodulesIdentity, SubmoduleSystem.Sub.matrixEqS, FiniteMassSubmoduleSystem.subCardEq] using bound

theorem redBound_8 (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.IsStepGenerated U) (h' : S.A.IsStepGenerated U') :
    rankDistance (S.A.red P (U ⊔ U')) (S.A.red P U ⊔ S.A.red P U') ≤ S.A.localJoinDefect P U U' ∧
    rankDistance (S.A.red P (U ⊓ U')) (S.A.red P U ⊓ S.A.red P U') ≤ S.A.localJoinDefect P U U' := by
  have bound := redBound_4 P h h'
  rw [supCommInfCommEq, subIdentity_3 ((S.A.red P).mono.le_map_sup U U'), subIdentity_3 ((S.A.red P).mono.map_inf_le U U')]
  refine ⟨bound, ?_⟩
  have above := val_sup_add_val_inf U U'
  have below := val_sup_add_val_inf (S.A.red P U) (S.A.red P U')
  simp only [redIdentity_9] at bound below ⊢
  linarith

private theorem matrixInProof_24.primesLePow (h : S.matrixInProof_24 T) (h' : S.matrixInProof_24 T') : ∀ᶠ i in (R.U : Filter ℕ),
    ∀ s : Finset Nat.Primes, ∑ P ∈ s, S.A.localJoinDefect P (T i) (T' i) * Real.log P ≤ R.J i ^ 4 := by
  filter_upwards [(h.tendstoGtPrimes h').eventually_le_const (lt_add_one _), TransIsBigOCeilLtAddOneTheory.lamBound_3 S, TransIsBigOCeilLtAddOneTheory.oneBound_6 R,
    R.hU S.lamLeExp, (R.hJImpl.mono_left R.hU).eventually_ge_atTop (S.withZeroMultiplicative T T' + 1)] with i hi one hJImpl range factorialBound s
  have lam : (S.lam i : ℝ) ≤ R.J i :=
    le_trans range ((Real.rpow_le_rpow_of_exponent_le hJImpl (by norm_num)).trans_eq (Real.rpow_one _))
  rw [div_le_iff₀ (by positivity)] at hi
  calc ∑ P ∈ s, S.A.localJoinDefect P (T i) (T' i) * Real.log P
      = ∑ P ∈ s, Real.log P * S.A.localJoinDefect P (T i) (T' i) := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ (S.withZeroMultiplicative T T' + 1) * (S.lam i * R.J i) := (logLePrimes_2 (h.word i) (h'.word i) s).trans hi
    _ ≤ R.J i * (R.J i * R.J i) := by gcongr
    _ = R.J i ^ 3 := by ring
    _ ≤ R.J i ^ 4 := pow_le_pow_right₀ hJImpl (by norm_num)

private theorem matrixInProof_24.tendstoGtFilterPrimes_2 (h : S.matrixInProof_24 T) (h' : S.matrixInProof_24 T') :
    Tendsto (fun p : ℕ × Nat.Primes => S.A.localJoinDefect p.2 (T p.1) (T' p.1)) R.filterPrimes (𝓝 0) := by
  have nonneg : ∀ i P, 0 ≤ S.A.localJoinDefect P (T i) (T' i) := fun _ _ => ENNReal.toReal_nonneg
  have top := (tendsto_pow_atTop two_ne_zero).comp ((R.hJImpl.mono_left R.hU).comp R.tendstoFilterPrimes)
  exact squeeze_zero' (.of_forall fun _ => nonneg _ _)
    (R.powBoundInProof_58 _ (.of_forall nonneg) (h.primesLePow h')) (tendsto_const_nhds.div_atTop top)

private theorem addBound_39 {L : Type*} [Lattice L] [RealValuedLattice L] (a a' b b' : L) :
    rankDistance (a ⊔ a') (b ⊔ b') ≤ rankDistance a b + rankDistance a' b' := by
  have right := relIdentityAddLeAddLe_2 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [relBound_4 (a ⊔ a') (b ⊔ a') (b ⊔ b'), relIdentityAddLeAddLe_2 a b a']

private theorem addBound_31 {L : Type*} [Lattice L] [RealValuedLattice L] (a a' b b' : L) :
    rankDistance (a ⊓ a') (b ⊓ b') ≤ rankDistance a b + rankDistance a' b' := by
  have right := relIdentityAddLeAddLe a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [relBound_4 (a ⊓ a') (b ⊓ a') (b ⊓ b'), relIdentityAddLeAddLe a b a']

theorem SubalgebraMatrixTendstoLamData.submoduleEqTop (h : S.SubalgebraMatrixTendstoLamData T V) (h' : S.SubalgebraMatrixTendstoLamData T' V') : S.SubalgebraMatrixTendstoLamData (T ⊔ T') (V ⊔ V') := by
  refine ⟨h.tm.submoduleEqTop h'.tm, squeeze_zero (fun _ => valueNonneg_8 _ _) (fun p => ?_)
    (by simpa using (h.tm.tendstoGtFilterPrimes_2 h'.tm).add (h.isOpenMemTarget.add h'.isOpenMemTarget))⟩
  exact (relBound_4 _ _ _).trans
    (add_le_add (redBound_8 p.2 (h.tm.word p.1) (h'.tm.word p.1)).1 (addBound_39 _ _ _ _))

theorem SubalgebraMatrixTendstoLamData.degreeOfLeN (h : S.SubalgebraMatrixTendstoLamData T V) (h' : S.SubalgebraMatrixTendstoLamData T' V') : S.SubalgebraMatrixTendstoLamData (T ⊓ T') (V ⊓ V') := by
  refine ⟨h.tm.degreeOfLeN h'.tm, squeeze_zero (fun _ => valueNonneg_8 _ _) (fun p => ?_)
    (by simpa using (h.tm.tendstoGtFilterPrimes_2 h'.tm).add (h.isOpenMemTarget.add h'.isOpenMemTarget))⟩
  exact (relBound_4 _ _ _).trans
    (add_le_add (redBound_8 p.2 (h.tm.word p.1) (h'.tm.word p.1)).2 (addBound_31 _ _ _ _))

private theorem tendstoGtRed (T : S.subalgebraInProof_3) :
    Tendsto (fun p : ℕ × Nat.Primes => val (S.A.red p.2 (T p.1))) R.filterPrimes (𝓝 (val (S.idealInclusion T))) :=
  ((S.hyperfilterNeMul.tendstoGtAtTop_8 T).comp R.tendstoFilterPrimes).congr fun p => (redIdentity_9 p.2 _).symm

private theorem SubalgebraMatrixTendstoLamData.tendstoGtAtTop_8 (h : S.SubalgebraMatrixTendstoLamData T V) : Tendsto (fun p => val (V p)) R.filterPrimes (𝓝 (val (S.idealInclusion T))) :=
  (tendstoGtRed T).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun _ => subBound _ _) h.isOpenMemTarget)

theorem SubalgebraMatrixTendstoLamData.tendstoGtRel (h : S.SubalgebraMatrixTendstoLamData T V) (h' : S.SubalgebraMatrixTendstoLamData T' V') :
    Tendsto (fun p => rel (V p) (V' p)) R.filterPrimes (𝓝 (rel (S.idealInclusion T) (S.idealInclusion T'))) := by
  simp only [relEqSub_2, ← idealInclusionIdentity]
  exact (h.submoduleEqTop h').tendstoGtAtTop_8.sub h'.tendstoGtAtTop_8

private theorem lamStrictBound : ∀ᶠ p in R.filterPrimes, (0 : ℝ) < S.lam p.1 :=
  R.tendstoFilterPrimes.eventually ((TransIsBigOCeilLtAddOneTheory.tendstoGtLam_2 S).eventually_gt_atTop 0)

private theorem tendstoGtLam_6 (c : ℝ) : Tendsto (fun i => c * S.lam i / S.lam i) (R.U : Filter ℕ) (𝓝 c) :=
  tendsto_const_nhds.congr' (((TransIsBigOCeilLtAddOneTheory.tendstoGtLam_2 S).eventually_gt_atTop 0).mono fun _ pos =>
    (mul_div_cancel_right₀ c pos.ne').symm)

private theorem CondSuccCondition.tendstoGtRel_4 {w' : S.TorCondition} (e : S.CondSuccCondition w w') {a b : ℕ × Nat.Primes → ℝ} {α β : ℝ}
    (ha : Tendsto (fun p : ℕ × Nat.Primes => a p / S.lam p.1) R.filterPrimes (𝓝 α))
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.filterPrimes (𝓝 β)) (lt : β < α) :
    Tendsto (fun p => rel ((w p).step (a p)) ((w' p).step (b p))) R.filterPrimes (𝓝 0) := by
  have completionIdentity := ha.sub hb
  have lim := (e.tendsto_div_nhds_zero.div completionIdentity (sub_pos.2 lt).ne').pow 2
  rw [zero_div, zero_pow two_ne_zero] at lim
  refine squeeze_zero' (.of_forall fun _ => relNonneg _ _) ?_ lim
  filter_upwards [completionIdentity.eventually_const_lt (sub_pos.2 lt), lamStrictBound (S := S)] with p hp pos
  rw [← sub_div, div_pos_iff_of_pos_right pos] at hp
  have traceBound_2 := L2Filtration.relLeDist (w p) (w' p) (a p) hp
  rw [sub_sub_cancel, ← le_div_iff₀' (by positivity), ← div_pow] at traceBound_2
  rwa [Pi.div_apply, ← sub_div, div_div_div_cancel_right₀ pos.ne']

section PerfectRingOnePointTheory
variable (h : S.KillingFormToSubmoduleCondition x w) {β γ : ℝ} {b : ℕ × Nat.Primes → ℝ}
  (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.filterPrimes (𝓝 β))
include h hb

private theorem KillingFormToSubmoduleCondition.tendstoGtRel_13 (lt : β < γ) (hT : S.idealInclusion T ≤ (S.supIdentity x).step γ) :
    Tendsto (fun p => rel (S.A.red p.2 (T p.1)) ((w p).step (b p))) R.filterPrimes (𝓝 0) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨c, low, high⟩ := exists_between lt
  have first := (S.hyperfilterNeMul.clsIffTendsto.1 (hT.trans (InlCondition.supIdentityLeIdealInclusion hy (tendstoGtLam_6 c) high))).comp R.tendstoFilterPrimes
  have second := CondSuccCondition.tendstoGtRel_4 e ((tendstoGtLam_6 c).comp R.tendstoFilterPrimes) hb low
  refine squeeze_zero (fun _ => relNonneg _ _) (fun p => ?_) (by simpa using first.add second)
  exact (relBound_2 _ _ _).trans (add_le_add (relBound_5 (S.A.red p.2).mono (redIdentity_9 p.2) _ _) le_rfl)

private theorem KillingFormToSubmoduleCondition.tendstoGtRel_16 (lt : γ < β) (hT : (S.supIdentity x).step γ ≤ S.idealInclusion T) :
    Tendsto (fun p => rel ((w p).step (b p)) (S.A.red p.2 (T p.1))) R.filterPrimes (𝓝 0) := by
  obtain ⟨y, hy, e⟩ := h
  have first := CondSuccCondition.tendstoGtRel_4 (CondSuccCondition.symm e) hb ((tendstoGtLam_6 γ).comp R.tendstoFilterPrimes) lt
  have second := (S.hyperfilterNeMul.clsIffTendsto.1 ((InlCondition.idealInclusionLeCls hy (tendstoGtLam_6 γ) le_rfl).trans hT)).comp R.tendstoFilterPrimes
  refine squeeze_zero (fun _ => relNonneg _ _) (fun p => ?_) (by simpa using first.add second)
  exact (relBound_2 _ _ _).trans (add_le_add le_rfl (relBound_5 (S.A.red p.2).mono (redIdentity_9 p.2) _ _))

private theorem KillingFormToSubmoduleCondition.supIdentityLeG (lt : β < γ) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.filterPrimes (𝓝 G)) : val ((S.supIdentity x).step γ) ≤ G := by
  have lim := hG.add (h.tendstoGtRel_13 hb lt (S.idealInclusionEqT _).le)
  rw [add_zero] at lim
  rw [← S.idealInclusionEqT ((S.supIdentity x).step γ)]
  refine le_of_tendsto_of_tendsto' (tendstoGtRed _) lim fun p => ?_
  exact sub_le_iff_le_add'.1 ((subEqRel _ _).trans_le (sub_le_self _ (relNonneg _ _)))

private theorem KillingFormToSubmoduleCondition.gLeSupIdentity (lt : γ < β) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.filterPrimes (𝓝 G)) : G ≤ val ((S.supIdentity x).step γ) := by
  have lim := (tendstoGtRed (S.matrixAckMembership ((S.supIdentity x).step γ))).add (h.tendstoGtRel_16 hb lt (S.idealInclusionEqT _).ge)
  rw [add_zero, S.idealInclusionEqT] at lim
  refine le_of_tendsto_of_tendsto' hG lim fun p => ?_
  exact sub_le_iff_le_add'.1 ((subEqRel _ _).trans_le (sub_le_self _ (relNonneg _ _)))

end PerfectRingOnePointTheory

private theorem relStrictBound {ε : ℝ} (h : rel (S.idealInclusion T) (S.idealInclusion T') < ε) {e : ℕ × Nat.Primes → ℝ}
    (he : Tendsto e R.filterPrimes (𝓝 0)) :
    ∀ᶠ p in R.filterPrimes, rel (S.A.red p.2 (T p.1)) (S.A.red p.2 (T' p.1)) + e p < ε := by
  have lim := ((S.hyperfilterNeMul.tendstoGtRel T T').comp R.tendstoFilterPrimes).add he
  rw [add_zero] at lim
  exact (lim.eventually_lt_const h).mono fun p hp =>
    (add_le_add (relBound_5 (S.A.red p.2).mono (redIdentity_9 p.2) _ _) le_rfl).trans_lt hp

theorem KillingFormToSubmoduleCondition.stepGt_5 (h : S.KillingFormToSubmoduleCondition x w) {β : ℝ} (hc : ContinuousAt (fun c => val ((S.supIdentity x).step c)) β) (hT : S.matrixInProof_24 T)
    (e : S.idealInclusion T = (S.supIdentity x).step β) {b : ℕ × Nat.Primes → ℝ}
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.filterPrimes (𝓝 β)) :
    S.SubalgebraMatrixTendstoLamData T fun p => (w p).step (b p) := by
  have drop : ∀ {a c : ℝ}, c ≤ a → rel ((S.supIdentity x).step c) ((S.supIdentity x).step a) =
      val ((S.supIdentity x).step c) - val ((S.supIdentity x).step a) := fun le => by
    rw [rel, inf_eq_right.2 ((S.supIdentity x).anti le)]
  refine ⟨hT, ?_⟩
  simp only [relIdentity_2]
  rw [← add_zero 0]
  refine Tendsto.add (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (relNonneg _ _), fun ε hε => ?_⟩)
    (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (relNonneg _ _), fun ε hε => ?_⟩)
  ·
    obtain ⟨γ, isOpenMemTarget, lt⟩ := (((hc.eventually (lt_mem_nhds (sub_lt_self _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi β))).exists
    have small : rel (S.idealInclusion T) (S.idealInclusion (S.matrixAckMembership ((S.supIdentity x).step γ))) < ε := by
      rw [e, S.idealInclusionEqT, drop (le_of_lt lt)]
      linarith
    filter_upwards [relStrictBound small (h.tendstoGtRel_13 hb lt (S.idealInclusionEqT _).le)] with p hp
    exact (relBound_2 _ _ _).trans_lt hp
  ·
    obtain ⟨γ, isOpenMemTarget, lt⟩ := (((hc.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio β))).exists
    have small : rel (S.idealInclusion (S.matrixAckMembership ((S.supIdentity x).step γ))) (S.idealInclusion T) < ε := by
      rw [e, S.idealInclusionEqT, drop (le_of_lt lt)]
      linarith
    filter_upwards [relStrictBound small (h.tendstoGtRel_16 hb lt (S.idealInclusionEqT _).ge)] with p hp
    exact (relBound_2 _ _ _).trans_lt ((add_comm _ _).trans_lt hp)

private theorem stepIdentity_35 {L : Type*} [CompleteRankLattice L] {y : L2Filtration L} {d t : ℝ} (pos : 0 < t)
    (law : y.rankMeasure = ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal) (c : ℝ) :
    val (y.step (c * t)) = gaussianRealReal (d / t) c := by
  have scale := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) d
  rw [mul_zero, mul_one, ← Real.toNNReal_of_nonneg (sq_nonneg d)] at scale
  rw [← L2Filtration.rankMeasure_Ici_eq_val_step, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici, gaussianRealReal]
  congr 1
  ext a
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_mul_eq_mul_div, le_div_iff₀ pos]

theorem KillingFormToSubmoduleCondition.continuousGtSupIdentity (h : S.KillingFormToSubmoduleCondition x w) (hx : x ≠ 0)
    (hw : ∀ᶠ p in R.filterPrimes, (w p).rankMeasure = ProbabilityTheory.gaussianReal 0 (RadialMetricAction.radius (w p) ^ 2).toNNReal) :
    Continuous fun c => val ((S.supIdentity x).step c) := by
  have ne : idealEqLog x ≠ 0 := fun e => hx (dist_eq_zero.1 e)
  have cont : Continuous (gaussianRealReal (idealEqLog x)) := continuous_iff_continuousAt.2 fun c =>
    (CongrDistLimUnderTheory.continuousAtGt_2 ne c).comp (f := fun c => (idealEqLog x, c)) (by fun_prop)
  have level : ∀ c : ℝ, Tendsto (fun p : ℕ × Nat.Primes => c * S.lam p.1 / S.lam p.1) R.filterPrimes (𝓝 c) :=
    fun c => (tendstoGtLam_6 c).comp R.tendstoFilterPrimes
  have lim : ∀ c, Tendsto (fun p => val ((w p).step (c * S.lam p.1))) R.filterPrimes (𝓝 (gaussianRealReal (idealEqLog x) c)) := fun c => by
    refine ((CongrDistLimUnderTheory.continuousAtGt_2 ne c).tendsto.comp (h.tendstoGtLam.prodMk_nhds tendsto_const_nhds)).congr' ?_
    filter_upwards [hw, lamStrictBound (S := S)] with p law pos
    exact (stepIdentity_35 pos law c).symm
  refine cont.congr fun γ => le_antisymm
    (le_of_tendsto ((cont.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Ioi γ))) ?_)
    (ge_of_tendsto ((cont.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Iio γ))) ?_)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact h.gLeSupIdentity (level c) hc (lim c)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact h.supIdentityLeG (level c) hc (lim c)

end IndepCondition
end ArithmeticProofFramework.Ultralimits
