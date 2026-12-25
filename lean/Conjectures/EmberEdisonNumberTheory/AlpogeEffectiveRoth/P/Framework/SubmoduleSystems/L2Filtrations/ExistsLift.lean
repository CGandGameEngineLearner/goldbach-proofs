module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.IsGLBPairIsLUBPair
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace BiSupAddNonemptyIoiTheory
open RealValuedLattice submonoidEnd_2
variable {K : Type} [Field K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

theorem addEqMul_6 (Λ : Frobenius K) (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  simp [Frobenius.Q, pow_succ']

theorem starPosLt (Λ : Frobenius K) (f : ℕ) : (0 : ℝ) < Λ.Q f := Λ.starPos f

theorem matrixNeZero_4 (s : OnePoint K) : (toZeroMatrix s).det ≠ 0 := by rw [matrixEqOne_2]; exact one_ne_zero

theorem pullIdentity_6 (𝔟 : SaturatedFamily M) (f : ℕ) : (𝔟.pull Λ).degree / Λ.Q (f + 1) = 𝔟.degree / Λ.Q f := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  rw [(𝔟.pullIdentity_2 Λ).2.2, addEqMul_6, NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq]

theorem pullIdentity_7 (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).submonoidEndSupportMonomial Λ (f + 1) s z = 𝔟.submonoidEndSupportMonomial Λ f s z := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  rw [SaturatedFamily.submonoidEndSupportMonomial, SaturatedFamily.submonoidEndSupportMonomial, addEqMul_6, mul_smul, SaturatedFamily.pullEqMul, Frobenius.addIdentity_84, NNReal.coe_mul, NNReal.coe_natCast,
    mul_div_mul_left _ _ hq]

variable [Infinite K]

theorem exists_liftImpl {f g : ℕ} {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (hfg : f ≤ g) : ∃ 𝔠 hc, gen Λ g 𝔠 hc = gen Λ f 𝔟 h ∧
    𝔠.degree / Λ.Q g = 𝔟.degree / Λ.Q f ∧ ∀ s z, 𝔠.submonoidEndSupportMonomial Λ g s z = 𝔟.submonoidEndSupportMonomial Λ f s z := by
  induction hfg with
  | refl => exact ⟨𝔟, h, rfl, rfl, fun _ _ => rfl⟩
  | step _ ih =>
    obtain ⟨𝔠, hc, e, deg, con⟩ := ih
    exact ⟨𝔠.pull Λ, _, (subfieldEqAlgebraMap _ hc).trans e, (pullIdentity_6 𝔠 _).trans deg,
      fun s z => (pullIdentity_7 𝔠 _ s z).trans (con s z)⟩

theorem genIff {x : submonoidEnd_2 Λ M} {f : ℕ} {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) {ε : ℝ} :
    CondSuccCondition Λ x.1 f 𝔟 ε ↔ rankDistance x (gen Λ f 𝔟 h) ≤ ε :=
  (and_iff_right h).trans (iffSubBoundMonotone x (gen Λ f 𝔟 h) ε).symm

theorem genIdentity_6 (S : M.Sub Unit) : coeffEqSupport Λ S = gen Λ 0 (SaturatedFamily.const S) (SaturatedFamily.constEqZero S).1 :=
  submonoidEnd_2.ext fun _ => (SaturatedFamily.constEqS S _).symm

def eNNRealOfReal_3 (x : submonoidEnd_2 Λ M) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (f : ℕ) (𝔟 : SaturatedFamily M) (_ : CondSuccCondition Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.degree / Λ.Q f)

omit [Infinite K] in
theorem adjoinEqPow (x : submonoidEnd_2 Λ M) : ringHomEqSupport x = ⨆ ε ∈ Set.Ioi (0 : ℝ), eNNRealOfReal_3 x ε := rfl

theorem eNNRealBound_31 {x : submonoidEnd_2 Λ M} {f : ℕ} {𝔟 : SaturatedFamily M} {h : 𝔟.HasFiniteDegree} {ε : ℝ} (isOpenMemTarget : rankDistance x (gen Λ f 𝔟 h) ≤ ε) :
    eNNRealOfReal_3 x ε ≤ ENNReal.ofReal (𝔟.degree / Λ.Q f) :=
  iInf_le_of_le f (iInf_le_of_le 𝔟 (iInf_le_of_le ((genIff h).2 isOpenMemTarget) le_rfl))

theorem genLeENNReal (f : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) : ringHomEqSupport (gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.degree / Λ.Q f) :=
  iSup₂_le fun _ hε => eNNRealBound_31 (h := h) ((valueEqZero_30 _).trans_le hε.le)

theorem genEqAeval (x : submonoidEnd_2 Λ M) (hx : ringHomEqSupport x ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in atTop,
    ∃ 𝔠 hc, rankDistance x (gen Λ g 𝔠 hc) ≤ ε ∧ 𝔠.degree / Λ.Q g ≤ (ringHomEqSupport x).toReal + ε := by
  have lt : eNNRealOfReal_3 x ε < ENNReal.ofReal ((ringHomEqSupport x).toReal + ε) :=
    calc eNNRealOfReal_3 x ε ≤ ringHomEqSupport x := le_iSup₂_of_le ε hε le_rfl
      _ = ENNReal.ofReal (ringHomEqSupport x).toReal := (ENNReal.ofReal_toReal hx).symm
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_of_pos_right _ hε)
  simp only [eNNRealOfReal_3, iInf_lt_iff] at lt
  obtain ⟨f, 𝔟, isOpenMemTarget, deg⟩ := lt
  filter_upwards [eventually_ge_atTop f] with g hg
  obtain ⟨𝔠, hc, e, totalDegreeLeMul, -⟩ := exists_liftImpl (Λ := Λ) isOpenMemTarget.1 hg
  exact ⟨𝔠, hc, e ▸ (genIff isOpenMemTarget.1).1 isOpenMemTarget,
    totalDegreeLeMul ▸ ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 deg).le⟩

theorem eNNRealBound_23 {x : submonoidEnd_2 Λ M} {c : ℝ}
    (h : ∀ ε > 0, ∃ f 𝔟 hb, rankDistance x (gen Λ f 𝔟 hb) ≤ ε ∧ 𝔟.degree / Λ.Q f ≤ c + ε) : ringHomEqSupport x ≤ ENNReal.ofReal c := by
  refine iSup₂_le fun ε hε => ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨f, 𝔟, hb, isOpenMemTarget, deg⟩ := h (min ε δ) (lt_min hε hδ)
  calc eNNRealOfReal_3 x ε ≤ ENNReal.ofReal (𝔟.degree / Λ.Q f) := eNNRealBound_31 (isOpenMemTarget.trans (min_le_left ..))
    _ ≤ ENNReal.ofReal (c + δ) := ENNReal.ofReal_le_ofReal (by linarith [min_le_right ε δ])
    _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])

theorem cBound_2 (x : ℕ → submonoidEnd_2 Λ M) (y : submonoidEnd_2 Λ M) (c : ℝ≥0∞) (h : Tendsto (fun i => rankDistance (x i) y) atTop (𝓝 0))
    (hc : ∀ i, ringHomEqSupport (x i) ≤ c) : ringHomEqSupport y ≤ c := by
  rcases eq_or_ne c ∞ with rfl | fin
  · exact le_top
  refine (eNNRealBound_23 fun ε hε => ?_).trans_eq (ENNReal.ofReal_toReal fin)
  obtain ⟨i, hi⟩ := (h.eventually_lt_const (half_pos hε)).exists
  obtain ⟨f, 𝔟, hb, isOpenMemTarget, deg⟩ := (genEqAeval (x i) (ne_top_of_le_ne_top fin (hc i)) (half_pos hε)).exists
  refine ⟨f, 𝔟, hb, ?_, ?_⟩
  · linarith [relBound_4 y (x i) (gen Λ f 𝔟 hb), supCommInfCommEq y (x i)]
  · linarith [ENNReal.toReal_mono fin (hc i)]

theorem eNNRealBound_25 {u v : submonoidEnd_2 Λ M} {r c : ℝ} (hr : 0 ≤ r)
    (h : ∀ ε > 0, ∃ f 𝔞 𝔟 ha hb, rankDistance u (gen Λ f 𝔞 ha) ≤ ε ∧ rankDistance v (gen Λ f 𝔟 hb) ≤ ε ∧
      𝔞.degree / Λ.Q f + 𝔟.degree / Λ.Q f + r ≤ c + ε) : ringHomEqSupport u + ringHomEqSupport v + ENNReal.ofReal r ≤ ENNReal.ofReal c := by
  rw [adjoinEqPow, adjoinEqPow, add_assoc, ENNReal.biSup_add Set.nonempty_Ioi]
  refine iSup₂_le fun ε hε => ?_
  rw [add_left_comm, ENNReal.biSup_add Set.nonempty_Ioi]
  refine iSup₂_le fun ε' hε' => ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨f, 𝔞, 𝔟, ha, hb, nu, normedFieldEqNorm, deg⟩ := h (min (min ε ε') δ) (lt_min (lt_min hε hε') hδ)
  have hValuationSubringBound := div_nonneg 𝔞.valueNonneg_33 (starPosLt Λ f).le
  have hConstBound := div_nonneg 𝔟.valueNonneg_33 (starPosLt Λ f).le
  calc eNNRealOfReal_3 v ε' + (eNNRealOfReal_3 u ε + ENNReal.ofReal r)
      ≤ ENNReal.ofReal (𝔟.degree / Λ.Q f) + (ENNReal.ofReal (𝔞.degree / Λ.Q f) + ENNReal.ofReal r) :=
        add_le_add (eNNRealBound_31 (normedFieldEqNorm.trans ((min_le_left ..).trans (min_le_right ..))))
          (add_le_add_left (eNNRealBound_31 (nu.trans ((min_le_left ..).trans (min_le_left ..)))) _)
    _ = ENNReal.ofReal (𝔟.degree / Λ.Q f + (𝔞.degree / Λ.Q f + r)) := by
        rw [ENNReal.ofReal_add hConstBound (add_nonneg hValuationSubringBound hr), ENNReal.ofReal_add hValuationSubringBound hr]
    _ ≤ ENNReal.ofReal (c + δ) := ENNReal.ofReal_le_ofReal (by linarith [min_le_right (min ε ε') δ])
    _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])

theorem genBound_7 {x y : submonoidEnd_2 Λ M} {f : ℕ} {𝔞 𝔟 : SaturatedFamily M} {ha : 𝔞.HasFiniteDegree} {hb : 𝔟.HasFiniteDegree} {η : ℝ}
    (casesZero : rankDistance x (gen Λ f 𝔞 ha) ≤ η) (ny : rankDistance y (gen Λ f 𝔟 hb) ≤ η) :
    rankDistance (x ⊔ y) (gen Λ f _ (ha.algebraicIndependentAlgebraic hb)) ≤ 2 * η ∧ rankDistance (x ⊓ y) (gen Λ f _ (ha.degreeOfLeN hb)) ≤ 2 * η := by
  have := addBound_35 x (gen Λ f 𝔞 ha) y (gen Λ f 𝔟 hb)
  rw [← genIdentity_8, ← genIdentity_2] at this
  constructor <;> linarith [valueNonneg_8 (x ⊔ y) (gen Λ f _ (ha.algebraicIndependentAlgebraic hb)), valueNonneg_8 (x ⊓ y) (gen Λ f _ (ha.degreeOfLeN hb))]

omit [Infinite K] in
private theorem eNNRealEqAdd {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ENNReal.ofReal (a.toReal + b.toReal) = a + b := by
  rw [← ENNReal.toReal_add ha hb, ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨ha, hb⟩)]

theorem addBound_63 (x y : submonoidEnd_2 Λ M) : ringHomEqSupport (x ⊔ y) + ringHomEqSupport (x ⊓ y) ≤ ringHomEqSupport x + ringHomEqSupport y := by
  rcases eq_or_ne (ringHomEqSupport x + ringHomEqSupport y) ∞ with top | fin
  · exact le_top.trans_eq top.symm
  obtain ⟨hx, hy⟩ := ENNReal.add_ne_top.1 fin
  rw [← eNNRealEqAdd hx hy, ← add_zero (ringHomEqSupport (x ⊔ y) + _), ← ENNReal.ofReal_zero]
  refine eNNRealBound_25 le_rfl fun ε hε => ?_
  obtain ⟨f, ⟨𝔞, ha, casesZero, derivationRatFunc_2⟩, 𝔟, hb, ny, valueEqZero_14⟩ :=
    ((genEqAeval x hx (half_pos hε)).and (genEqAeval y hy (half_pos hε))).exists
  obtain ⟨matrixCons, subringInProof_24⟩ := genBound_7 casesZero ny
  have drop := div_le_div_of_nonneg_right (SaturatedFamily.drop ha hb ∅) (starPosLt Λ f).le
  rw [Finset.sum_empty, add_zero, add_div, add_div] at drop
  exact ⟨f, _, _, _, _, by linarith, by linarith, by linarith⟩

theorem monoMapInfLeLe (x y : submonoidEnd_2 Λ M) (s : OnePoint K) : val (x ⊓ y) ≤ val (x.1 s ⊓ y.1 s) :=
  (aevalEqEval_2 s _).ge.trans (strictMonotoneLe ((ev s).monotone.map_inf_le x y))

theorem drop (x y : submonoidEnd_2 (Frobenius.ackMembership K) M) (T : Finset (OnePoint K)) :
    ringHomEqSupport (x ⊔ y) + ringHomEqSupport (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤ ringHomEqSupport x + ringHomEqSupport y := by
  rcases eq_or_ne (ringHomEqSupport x + ringHomEqSupport y) ∞ with top | fin
  · exact le_top.trans_eq top.symm
  obtain ⟨hx, hy⟩ := ENNReal.add_ne_top.1 fin
  have pos : ∀ s ∈ T, 0 ≤ val (x.1 s ⊓ y.1 s) - val (x ⊓ y) := fun s _ => sub_nonneg.2 (monoMapInfLeLe x y s)
  rw [← eNNRealEqAdd hx hy, ← ENNReal.ofReal_sum_of_nonneg pos]
  refine eNNRealBound_25 (Finset.sum_nonneg pos) fun ε hε => ?_
  obtain ⟨η, hη, small⟩ : ∃ η > 0, 2 * η + T.card * (4 * η) = ε :=
    ⟨ε / (2 + T.card * 4), by positivity, by field_simp⟩
  have hT : 0 ≤ T.card * (4 * η) := by positivity
  obtain ⟨f, ⟨𝔞, ha, casesZero, derivationRatFunc_2⟩, 𝔟, hb, ny, valueEqZero_14⟩ := ((genEqAeval x hx hη).and (genEqAeval y hy hη)).exists
  obtain ⟨matrixCons, subringInProof_24⟩ := genBound_7 casesZero ny
  have term : ∀ s ∈ T, val (x.1 s ⊓ y.1 s) - val (x ⊓ y) ≤
      (FiniteMassSubmoduleSystem.rank (M := M) (𝔞.fiber (homogeneousCoords s) ⊓ 𝔟.fiber (homogeneousCoords s)) - (𝔞.degreeOfLeN 𝔟).rank) + 4 * η := fun s _ => by
    have h₁ := (iffSubBoundMonotone ..).1 casesZero s
    have h₂ := (iffSubBoundMonotone ..).1 ny s
    simp only [gen, SaturatedFamily.at, Frobenius.ackMembershipEqS] at h₁ h₂
    have h₃ := addBound_35 (x.1 s) (𝔞.fiber (homogeneousCoords s)) (y.1 s) (𝔟.fiber (homogeneousCoords s))
    have h₄ := (abs_le.1 (subBound (x.1 s ⊓ y.1 s) (𝔞.fiber (homogeneousCoords s) ⊓ 𝔟.fiber (homogeneousCoords s)))).2
    have h₅ := (abs_le.1 ((subBound _ _).trans subringInProof_24)).1
    rw [genIdentity_7] at h₅
    rw [← FiniteMassSubmoduleSystem.subCardEq]
    linarith [valueNonneg_8 (x.1 s ⊔ y.1 s) (𝔞.fiber (homogeneousCoords s) ⊔ 𝔟.fiber (homogeneousCoords s))]
  have sum := Finset.sum_le_sum term
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at sum
  refine ⟨f, _, _, _, _, matrixCons.trans (by linarith), subringInProof_24.trans (by linarith), ?_⟩
  simp only [Frobenius.ackMembershipEqOne, NNReal.coe_one, div_one] at derivationRatFunc_2 valueEqZero_14 ⊢
  linarith [SaturatedFamily.drop ha hb T]

end BiSupAddNonemptyIoiTheory
end BinaryForms
end ArithmeticProofFramework
