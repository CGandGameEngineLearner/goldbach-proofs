module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.TendstoFinsetSumOnePoint
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingInfiniteTheory_2
open RadialMetricAction IsCompleteCAT0 BinaryForms
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {k k' : ℕ}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
local notation "Λ" => Frobenius.ofPerfectRing K p
variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → OneCoordFiltration M) (s : OnePoint K)

theorem powIdentityPowZeroEq {R : ℕ} (h : ∀ v, IsIntegerStepWithin (y v) R) : haveILimUnder_2 p nd y s = dualNumber_5 nd y R s := by
  have LatticeSubmoduleCondition : (Λ).Q 0 = 1 := by rw [powIdentity_74, pow_zero]
  rw [distLeZeroDistBoundEq (p := p) (f := 0) (R := R) nd s (by simpa [TendstoFinsetSumCondition, LatticeSubmoduleCondition] using h), existsNumberFieldFinrank, LatticeSubmoduleCondition, inv_one, one_smul,
    Frobenius.sIdentity_9]
  exact zIdentityOneNeZeroEq _ _ _ _ (.refl _) (fun v => Frobenius.sIdentity_9 _ _) (fun v => one_smul _ _)
    fun w hw => (hw ⟨w, rfl⟩).elim

theorem levelEq {aEqZero_2 : Fin k' ↪ OnePoint K} {y' : Fin k' → OneCoordFiltration M} (e : Fin k ↪ Fin k') (hn : ∀ v, aEqZero_2 (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : haveILimUnder_2 p aEqZero_2 y' s = haveILimUnder_2 p nd y s := by
  have level : tendstoFinsetSum Λ aEqZero_2 y' s = tendstoFinsetSum Λ nd y s := funext fun f => congrArg _ <|
    zIdentityOneNeZeroEq _ _ _ _ e (fun v => congrArg ((Λ).down f) (hn v)) (fun v => by rw [hy])
      fun w hw => by rw [h0 w hw, RadialMetricAction.valueEqZero_10]
  rw [haveILimUnder_2, level, haveILimUnder_2]

theorem matrixBound_92 (u : OneCoordFiltration M) : ∑ v, conePairing (y v) u ≤ conePairing (haveILimUnder_2 p nd y s) u := by
  have cont : Continuous fun x : OneCoordFiltration M => conePairing x u := continuousGtMatrix.comp (continuous_id.prodMk continuous_const)
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun v _ => (cont.tendsto _).comp (tendstoGtLab p (y v)))
    ((cont.tendsto _).comp (tendstoAtTop_7 p nd y s)) fun f => ?_
  simp only [Function.comp_apply, lab, tendstoFinsetSum, existsNumberFieldFinrank, matrixIdentity_4, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (matrixBound_90 ..) (by positivity)

theorem sumIdentity_157 : (haveILimUnder_2 p nd y s).firstMoment = ∑ v, (y v).firstMoment := by
  refine tendsto_nhds_unique ((L2Filtration.continuousInProof_7.tendsto _).comp (tendstoAtTop_7 p nd y s))
    ((tendsto_finsetSum _ fun v _ => (L2Filtration.continuousInProof_7.tendsto _).comp (tendstoGtLab p (y v))).congr fun f => ?_)
  simp only [Function.comp_apply, lab, tendstoFinsetSum, existsNumberFieldFinrank, L2Filtration.mulIdentity_2, zIdentityIdentity_2, Finset.mul_sum]

theorem stepBoundInvNeZeroEq (s' : OnePoint K) : (haveILimUnder_2 p nd y s).rankMeasure = (haveILimUnder_2 p nd y s').rankMeasure :=
  L2Filtration.leAntisymmStepBoundEq (tendstoAtTop_7 p nd y s) (tendstoAtTop_7 p nd y s') fun f a => by
    simp only [tendstoFinsetSum, existsNumberFieldFinrank, L2Filtration.stepBoundInProof (inv_ne_zero (valueNeZero_77 Λ f))]
    exact stepIdentity_38 ..

theorem memOfTendstoProdMkNhdsLe (h : ∀ v, y v ≤ y' v) : haveILimUnder_2 p nd y s ≤ haveILimUnder_2 p nd y' s :=
  L2Filtration.isClosedBound.mem_of_tendsto ((tendstoAtTop_7 p nd y s).prodMk_nhds (tendstoAtTop_7 p nd y' s))
    (.of_forall fun _ => L2Filtration.exactsLeRflLe _ (stepBoundLe _ _ _ _ _ fun v => L2Filtration.exactsLeRflLe _ (h v)))

theorem natAbsIdentity_28 {f R : ℕ} {w : Fin k → OneCoordFiltration M} (h : TendstoFinsetSumCondition Λ f w R) (q : Fin k → ℤ) :
    haveILimUnder_2 p nd (fun v => (w v).shift (q v / (Λ).Q f)) s = (haveILimUnder_2 p nd w s).shift (∑ v, q v / (Λ).Q f) := by
  have ne : ((Λ).Q f : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (valueNeZero_77 Λ f)
  have scale : ∀ v, (Λ).Q f • (w v).shift (q v / (Λ).Q f) = ((Λ).Q f • w v).shift (q v) := fun v => by
    rw [L2Filtration.natAbsIdentity_15 (valueNeZero_77 Λ f), mul_div_cancel₀ _ ne]
  have normLePow : TendstoFinsetSumCondition Λ f (fun v => (w v).shift (q v / (Λ).Q f)) (R + ∑ v, (q v).natAbs) := fun v => by
    rw [scale]
    exact ((h v).natAbsInProof (q v)).mono (Nat.add_le_add_left
      (Finset.single_le_sum (f := fun v => (q v).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)) R)
  rw [distLeZeroDistBoundEq nd s normLePow, distLeZeroDistBoundEq nd s h, existsNumberFieldFinrank, existsNumberFieldFinrank, natAbsIdentity_14 _ (fun v => (Λ).Q f • w v) _ R _ _ q
    fun v => by rw [(normLePow v).zIdentity, (h v).zIdentity, scale], L2Filtration.natAbsIdentity_15 (inv_ne_zero (valueNeZero_77 Λ f)),
    ← Finset.sum_div, NNReal.coe_inv, inv_mul_eq_div, Int.cast_sum]

private theorem tendstoGtAtTop_54 (c : ℝ) : Tendsto (fun x : ℝ => (⌊c * x⌋ : ℝ) / x) atTop (𝓝 c) := by
  have low : Tendsto (fun x : ℝ => c - x⁻¹) atTop (𝓝 c) := by simpa using tendsto_inv_atTop_zero.const_sub c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  all_goals filter_upwards [eventually_gt_atTop 0] with x hx
  · rw [le_div_iff₀ hx, sub_mul, inv_mul_cancel₀ hx.ne']
    exact (Int.sub_one_lt_floor _).le
  · exact (div_le_iff₀ hx).2 (Int.floor_le _)

theorem natAbsIdentity_17 (c : Fin k → ℝ) :
    haveILimUnder_2 p nd (fun v => (y v).shift (c v)) s = (haveILimUnder_2 p nd y s).shift (∑ v, c v) := by
  have lim : ∀ v, Tendsto (fun f => (⌊c v * (Λ).Q f⌋ : ℝ) / (Λ).Q f) atTop (𝓝 (c v)) := fun v =>
    (tendstoGtAtTop_54 (c v)).comp (tendstoGtAtTop_46 p)
  refine tendsto_nhds_unique
    (tendstoGt_24 p nd s fun v => L2Filtration.tendstoGtNatAbs (tendstoGtLab p (y v)) (lim v))
    ((L2Filtration.tendstoGtNatAbs (tendstoGt_24 p nd s fun v => tendstoGtLab p (y v))
      (tendsto_finsetSum _ fun v _ => lim v)).congr fun f => ?_)
  exact (natAbsIdentity_28 p nd s (labGt_4 Λ f y) _).symm

theorem tendstoNhdsUniqueContinuousGtEq (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → OneCoordFiltration M) : haveILimUnder_2 p nd y s = y 0 ⊞₂ y 1 := by
  refine tendsto_nhds_unique (tendstoAtTop_7 p nd y s) (((continuousGt.tendsto (y 0, y 1)).comp
    ((tendstoGtLab p (y 0)).prodMk_nhds (tendstoGtLab p (y 1)))).congr fun f => ?_)
  simp only [Function.comp_apply, lab, tendstoFinsetSum, existsNumberFieldFinrank, zIdentityIdentity_3, boxIdentity]

theorem tendstoNhdsUniqueLabEq (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → OneCoordFiltration M) : haveILimUnder_2 p nd y s = y 0 :=
  tendsto_nhds_unique (tendstoAtTop_7 p nd y s) ((tendstoGtLab p (y 0)).congr fun f => by
    simp only [lab, tendstoFinsetSum, existsNumberFieldFinrank, zIdentityIdentity_4])

theorem valueEqZero_315 (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → OneCoordFiltration M) : haveILimUnder_2 p nd y s = 0 := by
  rw [powIdentityPowZeroEq p nd y s (R := 0) (fun v => v.elim0), dualNumberEqZero]

theorem onePointIdentity_38 {f R : ℕ} {w : Fin k → OneCoordFiltration M} (h : TendstoFinsetSumCondition Λ f w R) (e : ℕ) :
    haveILimUnder_2 p (nd.trans (onePoint_14 Λ e)) (fun v => (Λ).Q e • w v) ((Λ).down e s) = (Λ).Q e • haveILimUnder_2 p nd w s := by
  have scale : ∀ v, (Λ).Q f • (Λ).Q e • w v = (Λ).Q (f + e) • w v := fun v => by rw [← mul_smul, mul_comm, addEqMul_16]
  have normLePow : TendstoFinsetSumCondition Λ f (fun v => (Λ).Q e • w v) (p ^ e * R) := fun v => scale v ▸ h.lift e v
  rw [distLeZeroDistBoundEq _ _ normLePow, distLeZeroDistBoundEq nd s h, ← powIdentity_120 nd s h e, existsNumberFieldFinrank, existsNumberFieldFinrank, addEqMul_16, mul_inv, mul_smul, xIdentity_91,
    ← addIdentity_219]
  exact congrArg _ (zIdentityOneNeZeroEq _ _ _ _ (.refl _) (fun v => (addIdentity_219 Λ f e _).symm)
    (fun v => (scale v).trans (by rw [addEqMul_16])) fun w hw => (hw ⟨w, rfl⟩).elim)

theorem onePointIdentity_27 (e : ℕ) :
    haveILimUnder_2 p (nd.trans (onePoint_14 Λ e)) (fun v => (Λ).Q e • y v) ((Λ).down e s) = (Λ).Q e • haveILimUnder_2 p nd y s := by
  have cont : Continuous fun x : OneCoordFiltration M => (Λ).Q e • x :=
    RadialMetricAction.continuousGe.comp (continuous_const.prodMk continuous_id)
  exact tendsto_nhds_unique (tendstoGt_24 p _ _ fun v => (cont.tendsto _).comp (tendstoGtLab p (y v)))
    (((cont.tendsto _).comp (tendstoGt_24 p nd s fun v => tendstoGtLab p (y v))).congr fun f =>
      (onePointIdentity_38 p nd s (labGt_4 Λ f y) e).symm)

omit [Infinite K] in
theorem onePointIdentity_29 (f : ℕ) : (Λ).down f = OnePoint.map (((Λ).φ.symm : K →+* K) ^ f) := by
  rw [Frobenius.down, RingHom.coe_pow]
  rfl

theorem levelRootEq [DecidableEq K] (γ : GL (Fin 2) K) {aEqZero_2 : Fin k ↪ OnePoint K} (h : ∀ v, aEqZero_2 v = γ • nd v) :
    haveILimUnder_2 p aEqZero_2 y (γ • s) = haveILimUnder_2 p nd y s := by
  have level : tendstoFinsetSum Λ aEqZero_2 y (γ • s) = tendstoFinsetSum Λ nd y s := funext fun f => by
    have root : ∀ t, (Λ).down f (γ • t) = γ.map (((Λ).φ.symm : K →+* K) ^ f) • (Λ).down f t := fun t => by
      rw [onePointIdentity_29, OnePoint.map_smul]
    rw [tendstoFinsetSum, tendstoFinsetSum, existsNumberFieldFinrank, existsNumberFieldFinrank, root, moveAddIdentityEq (nd.trans (onePoint_14 Λ f)) _ _ _ _
      fun v => (congrArg ((Λ).down f) (h v)).trans (root _)]
  rw [haveILimUnder_2, level, haveILimUnder_2]

theorem appCone_3 {M' : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := M') (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) :
    haveILimUnder_2 p nd (fun v => FiniteMassSubmoduleSystem.mapFiltration φ hφ (y v)) s = FiniteMassSubmoduleSystem.mapFiltration φ hφ (haveILimUnder_2 p nd y s) := by
  refine tendsto_nhds_unique (tendstoAtTop_7 p nd _ s)
    ((((FiniteMassSubmoduleSystem.isometryCone φ hφ).continuous.tendsto _).comp (tendstoAtTop_7 p nd y s)).congr fun f => ?_)
  simp only [Function.comp_apply, tendstoFinsetSum, existsNumberFieldFinrank, FiniteMassSubmoduleSystem.coneIdentity_2, ← appCone_4]

end ArithmeticProofFramework.ResidueGeometry.PerfectRingInfiniteTheory_2
