module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.FinitePlaceLeInfinitePlace

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.IsDenseEqvTheory_2
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {η l : ℝ}

theorem mulIdentity_128 {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ window η l, γ μ = 0) (ϱ : ℝ≥0) (i : ℕ) (μ : ℝ) :
    liftDigitWeight η l j ϱ γ i μ = if i < j then ϱ * windowIndicator η l μ else if i = j then γ μ else 0 := by
  have off : γ * (1 - windowIndicator η l) = 0 := funext fun μ => by
    by_cases h : μ ∈ window η l <;> simp [windowIndicator, h, hγ]
  have on : γ * windowIndicator η l = γ := funext fun μ => by
    by_cases h : μ ∈ window η l <;> simp [windowIndicator, h, hγ]
  rw [liftDigitWeight, off, on, ite_self, add_zero]
  rcases lt_trichotomy i j with h | h | h <;> simp [h, ne_of_lt, ne_of_gt, not_lt_of_gt]
theorem infApplyMulIdentityGt {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ window η l, γ μ = 0) {c ϱ : ℝ≥0} (le : c ≤ ϱ) :
    (fun _ _ => c) ⊓ liftDigitWeight η l j ϱ γ = liftDigitWeight η l j c ((fun _ => c) ⊓ γ) := by
  funext i μ
  rw [Pi.inf_apply, Pi.inf_apply, mulIdentity_128 hγ, mulIdentity_128 fun μ hμ => by simp [hγ μ hμ]]
  by_cases h : μ ∈ window η l <;> split_ifs <;> simp [windowIndicator, h, le]
omit [Fact p.Prime] in
theorem integrableGt_3 {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {γ : ℝ → ℝ≥0}
    (hγ : IsBoundedWeight p γ) : Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [show ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) from hm] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
theorem toNNRealLePow_2 (h : IsAdmissibleWindow p η l) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    ∫ μ, ((((fun _ => l.toNNReal) ⊓ ρ • windowTent η l) μ : ℝ) - (l.toNNReal • windowIndicator η l) μ) ^ 2 ∂logMeasure p ≤ l ^ 2 / ρ := by
  refine le_trans (le_of_eq ?_) (h.maxLePow (ρ := ρ) hρ)
  rw [← integral_indicator (s := window η l) measurableSet_Ioo]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  have hl : (l.toNNReal : ℝ) = l := Real.coe_toNNReal l (by linarith [h.two_le_l])
  by_cases hμ : μ ∈ window η l
  · simp only [windowIndicator, Set.indicator_of_mem hμ, Pi.inf_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_min,
      NNReal.coe_mul, hl, Pi.one_apply, mul_one]
    rcases le_total l (ρ * windowTent η l μ) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.2 h), sub_self]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.2 h)]
      ring
  · have : windowTent η l μ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.memLowLe μ).2.1 e))
    simp [windowIndicator, hμ, this]

variable [W.IsDense] {D : PrimeDigitModel W} {G : PrimePowerFiltrationRule W j} {O : LiftingModel D η l G} (h : IsAdmissibleWindow p η l)
  (hG : IsGoodRule D η l j G) {c ϱ : ℝ≥0} {β β' : ℝ → ℝ≥0} {x x' : PrimePowerFiltrationRule W (j + 1)} (hx : O.Lift ϱ β x)
include h hG hx
theorem distEqIntegral_2 (hx' : O.Lift ϱ β' x') {L} (hL : IsUniformLocal L) :
    dist (x L) (x' L) ^ 2 = ∫ μ, ((β μ : ℝ) - β' μ) ^ 2 ∂logMeasure p := by
  have int : ∀ {γ γ' : ℝ → ℝ≥0}, IsBoundedWeight p γ → IsBoundedWeight p γ' → Integrable (fun μ => (γ μ * γ' μ : ℝ)) (logMeasure p) :=
    fun hγ hγ' => O.castGtNeSec h hG ▸ integrableGt_3 O.Z.icoEqZero (hγ.mul hγ')
  have sq : ∀ μ, ((β μ : ℝ) - β' μ) ^ 2 = (β μ * β μ + β' μ * β' μ) - 2 * (β μ * β' μ) := fun μ => by ring
  simp only [sq]
  rw [integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, hx.lowIdentity h hG hx hL, hx'.lowIdentity h hG hx' hL, hx.lowIdentity h hG hx' hL,
    integral_sub ((int hx.isBoundedWeight hx.isBoundedWeight).fun_add (int hx'.isBoundedWeight hx'.isBoundedWeight)) ((int hx.isBoundedWeight hx'.isBoundedWeight).const_mul 2),
    integral_add (int hx.isBoundedWeight hx.isBoundedWeight) (int hx'.isBoundedWeight hx'.isBoundedWeight), integral_const_mul]
  ring

theorem liftGt_2 (hc : c ≠ 0) (le : c ≤ ϱ) (hβ : ∀ μ, β μ ≤ ϱ) (supp : ∀ μ ∉ window η l, β μ = 0) :
    O.Lift c ((fun _ => c) ⊓ β) (shiftProj W c x) := by
  have hp : 3 ≤ p := le_trans (by norm_num) h.seven_le
  have hδ : IsBoundedWeight p ((fun _ => c) ⊓ β) := (IsBoundedWeight.const c).min hx.isBoundedWeight.1
  have hL : IsUniformLocal (evenForm (basisVec 0 : VectorModPow p j)) := submoduleZMod_15 (zModNeZero_2 0)
  have eqv := eqvInProof_6 hx.isCenteredEquivariant.eqv c
  set Q := shiftProj W c x (evenForm (basisVec 0)) with hQ
  set finiteIndexInProof := c • O.G' (basisVec 0) ⊞₂ O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1) with hAevalIffEval
  have supportIdentity : conePairing (O.G' (basisVec 0)) (O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1)) = 0 :=
    ((O.succCondition_2 h hG (zModNeZero_2 0)).coneAckMembershipNe hδ).1 _ (by simp)
  have hFiniteIndexIdentity_3 : radius finiteIndexInProof ^ 2 =
      c * c * (j * windowMass η) + ∫ μ, (((fun _ => c) ⊓ β) μ * ((fun _ => c) ⊓ β) μ : ℝ) ∂O.Z.m := by
    rw [powEqMatrix, matrixIdentity_4, supportIdentity, valuationIdentity_3, mul_pow, powEqMul_14 h hG, ← matrixEqPow, O.Z.matrixEqIntegral hδ hδ (by simp)]
    ring
  have up := logHeightLeFinrank_3 D c (exactsConst hx.isBoundedWeight) hp (ϱ := ϱ) (pos_iff_ne_zero.2 hc |>.trans_le le).ne'
    (fun i μ => by
      rw [mulIdentity_128 supp]
      by_cases hμ : μ ∈ window η l <;> split_ifs <;> simp [windowIndicator, hμ, hβ]) hx.isCenteredEquivariant.eqv hx.isAsymptotic_digitFiltration submoduleZModGt_5
  rw [infApplyMulIdentityGt supp le, ← hQ, ← liftDigitFiltration, ← matrixEqPow (liftDigitFiltration ..), matrixEqMeasure h hδ hδ hL, ← O.castGtNeSec h hG, ← hFiniteIndexIdentity_3] at up
  have lim := (submoduleZModGt_5 (p := p) (j := j)).tendstoGtSubmoduleEqv hx.isCenteredEquivariant.eqv c
  have mem : ∀ i, submoduleEqv c x (evenForm (basisVec 0)) (evenForm (basisVec (i + 1))) ∈ subInProof_15 G 1 := fun i =>
    subset_closure ⟨_, finsuppSingle_13 h hG hx i.succ_ne_zero hc le⟩
  have cone := isClosedInProof_3 h hG (1 : stableGLModPow p j)
  have hConeIdentity_4 := fun N => (grpOverMembership _ N).2.2.2 _ (cone.1.projIdentitySmul cone.2) fun i _ => mem i
  have realInProof_82 : Q ∈ subInProof_15 G 1 := cone.2.mem_of_tendsto lim (.of_forall hConeIdentity_4)
  have low : radius finiteIndexInProof ^ 2 ≤ conePairing (O.embed Q) finiteIndexInProof := by
    have lim' : Tendsto (fun N => O.embed (grpOver (fun i => submoduleEqv c x (evenForm (basisVec 0)) (evenForm (basisVec (i + 1)))) N)) atTop
        (𝓝 (O.embed Q)) := tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 lim).congr fun N =>
          (distIdentity_9 h hG O.T (hConeIdentity_4 N) realInProof_82).1.symm)
    refine ge_of_tendsto' ((continuousGtMatrix.tendsto (O.embed Q, finiteIndexInProof)).comp (lim'.prodMk_nhds tendsto_const_nhds))
      fun N => ?_
    rw [Function.comp_apply, LiftingModel.embed, grpOverIdentity_4 h hG O.T mem]
    refine le_trans ?_ ((grpOverMembership _ N).1 finiteIndexInProof)
    rw [le_div_iff₀' (by positivity)]
    simpa using Finset.card_nsmul_le_sum (Finset.range (N + 1)) _ _ fun i _ =>
      hFiniteIndexIdentity_3.trans_le (finitePlaceLeInfinitePlace h hG hx i.succ_ne_zero le)
  have hMatrixIdentityIdentity_15 : radius (O.embed Q) = radius Q := (L2Filtration.matrixIdentity_18 _ _ _ Q 0).2
  have grImpl : O.embed Q = finiteIndexInProof := xEqY
    ((sq_le_sq₀ (valueNonneg _) (valueNonneg _)).1 (by rw [hMatrixIdentityIdentity_15]; exact (le_add_of_nonneg_right (sq_nonneg _)).trans up))
    low
  have distLeMul_2 : IsAsymptotic (truncEntropySum W (j + 1) (evenForm (basisVec 0))) Q (liftDigitFiltration D η l j c ((fun _ => c) ⊓ β) (evenForm (basisVec 0))) := by
    rw [← hMatrixIdentityIdentity_15, grImpl, add_le_iff_nonpos_right] at up
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm up (sq_nonneg _))
  have isOpenMemTarget : ∀ L, IsUniformLocal L → IsAsymptotic (truncEntropySum W (j + 1) L) (shiftProj W c x L) (liftDigitFiltration D η l j c ((fun _ => c) ⊓ β) L) := by
    intro L hL'
    obtain ⟨g, rfl⟩ := algebraicNumbersEqConj hL hL'
    rw [← eqvMatrix _ g _ hL, ← eqv g _ hL, liftDigitFiltration, ← (spanRange_5 (exactsConst hδ)).eqv g _ hL, IsAsymptotic, smulCommRootEq]
    exact distLeMul_2
  have hPowLeG := O.liftInProof_2 h hG
  refine ⟨hδ, ⟨eqv, fun L hL' => ?_⟩, liftLeCard hx.isCenteredEquivariant.eqv c, fun L hL' => ?_, grImpl, isOpenMemTarget⟩
  · simpa using ((isOpenMemTarget L hL').zMod_3 hL' hp (exactsConst hδ)).1 0
  · obtain ⟨g, rfl⟩ := algebraicNumbersEqConj hL hL'
    rw [← eqv g _ hL, ← hPowLeG.isCenteredEquivariant.eqv g _ hL, matrixIdentity_11]
    refine (distIdentity_9 h hG O.T realInProof_82 (subset_closure ⟨_, hPowLeG.finsuppSingle_2 h hG 1 0⟩)).2.2.symm.trans ?_
    rw [← LiftingModel.embed, grImpl, matrixIdentity]
    exact (matrixIdentity_121 (O.G' (basisVec 0)) _ c).trans (by rw [supportIdentity, powEqMul_14 h hG, add_zero])

end ArithmeticProofFramework.ResidueGeometry.IsDenseEqvTheory_2
