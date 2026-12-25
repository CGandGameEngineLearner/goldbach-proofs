module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SubmoduleZMod

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

private theorem distIdentity_100 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {n n' a b : X} (h : n ⊞₂ n' = 0)
    (ha : RadialMetricAction.IdealIndRenameBindData n n' a) (hb : RadialMetricAction.IdealIndRenameBindData n n' b) :
    dist (a ⊞₂ n) b ^ 2 = dist a b ^ 2 + radius n ^ 2 + 2 * (conePairing n a - conePairing n b) := by
  rw [integrableOnEqIoi, integrableOnEqIoi, powEqMatrix, matrixIdentity _ b, RadialMetricAction.IdealIndRenameBindData.matrixBound h ha hb, matrixIdentity b a, matrixIdentity n, matrixIdentity n]
  ring

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ}

private theorem constInProof_10 (η l : ℝ) (_ : ℕ) : IsBoundedWeight p (windowIndicator η l) := indicatorBase_2 η l
private theorem constInProof_9 (η l : ℝ) (_ : ℕ) : IsBoundedWeight p (1 - windowIndicator η l) := (IsBoundedWeight.const 1).intermediateFieldGt (indicatorBase_2 (p := p) η l).1

private theorem subalgebraEqMatrix_2 {j : ℕ} {L : MixedSampleSpace → ZMod (p ^ j)} (hL : IsUniformLocal L) :
    offWindowDigitFiltration D η l j L ⊞₂ windowDigitFiltration D η l j L = entropyFiltration W L ∧ conePairing (offWindowDigitFiltration D η l j L) (windowDigitFiltration D η l j L) = 0 := by
  have cases : ∀ μ, windowIndicator η l μ = 0 ∨ windowIndicator η l μ = 1 := fun μ => by by_cases h : μ ∈ window η l <;> simp [windowIndicator, h]
  obtain ⟨add, -, prod⟩ := spanRangeIdentity (D := D) (constInProof_9 η l) (constInProof_10 η l) 0 hL
  refine ⟨add.symm.trans ?_, prod.trans (Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae (.of_forall fun μ => ?_))⟩
  · rw [← spanRangeIdentity_2 (D := D) hL]
    refine congrArg (digitFiltration D j · L) (funext fun _ => funext fun μ => ?_)
    rcases cases μ with e | e <;> simp [e]
  · rcases cases μ with e | e <;> simp [e]

variable {n : ℕ} {E E' : MixedSampleSpace → ZMod (p ^ (n + 1))} (hE : IsUniformLocal (pairVariables E E'))
private def submoduleZMod_55 (E E' : MixedSampleSpace → ZMod (p ^ (n + 1))) : MixedSampleSpace → ZMod (p ^ (n + 1)) := submoduleZMod_52 E E' (1 : ZMod p)

omit [W.IsDense] in
private theorem submoduleZModIdentity_15 (E E' : MixedSampleSpace → ZMod (p ^ (n + 1))) : submoduleZMod_55 E E' = submoduleZMod_55 E' E := by
  refine funext fun ω => (bijectiveGtZMod _).1 (funext fun i => ?_)
  refine (congrFun (zModIdentity_35 E E' _ i.2) ω).trans (.trans ?_ (congrFun (zModIdentity_35 E' E _ i.2) ω).symm)
  simp [onePointZMod, add_comm]

include hE
omit [W.IsDense] in
private theorem submoduleZMod_92 : IsUniformLocal (pairVariables (submoduleZMod_55 E E') E') ∧ IsUniformLocal (pairVariables (submoduleZMod_55 E E') E) := by
  obtain ⟨h₁, h₂, ind⟩ := indepIff.1 hE
  exact ⟨submoduleZMod_50 _ hE, submoduleZModIdentity_15 E E' ▸ submoduleZMod_50 _ (indepIff.2 ⟨h₂, h₁, ind.symm⟩)⟩

private theorem spanUnivIdentity_6 : spanUniv_4 W _ ![E, E'] = spanUniv_4 W _ ![submoduleZMod_55 E E', E] := by
  obtain ⟨h₁, h₂, ind⟩ := indepIff.1 hE
  rw [submoduleZModIdentity_15]
  refine .trans ?_ ((submoduleZMod_51 E' E (1 : ZMod p)).subgroupInProof_22 (coordGt_2.2 (indepIff.2 ⟨h₂, h₁, ind.symm⟩))).symm
  rw [spanUniv_4, spanUniv_4, spanIdentity_23, spanIdentity_23, boxMidIdentityEq]
  rfl

private theorem subalgebraMembership_10 {𝒦 : Set W.M.F} (spanInProof_19 : SubmoduleZModFlatFlatData D ![E, E'] 𝒦) : ∃ Y', windowDigitFiltration D η l _ E' ⊞₂ Y' = 0 ∧
    (∀ x, IsFixedByStabilizer E x → RadialMetricAction.IdealIndRenameBindData (windowDigitFiltration D η l _ E') Y' x) ∧ (∀ x ∈ 𝒦, RadialMetricAction.IdealIndRenameBindData (windowDigitFiltration D η l _ E') Y' x) ∧
    RadialMetricAction.IdealIndRenameBindData (windowDigitFiltration D η l _ E') Y' (offWindowDigitFiltration D η l _ (submoduleZMod_55 E E')) := by
  obtain ⟨T, -, ind⟩ := isRatLeSqrt Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.rangeIdentity ind.symm
  obtain ⟨h₁, h₂, h₁₂⟩ := indepIff.1 hE
  obtain ⟨h₃, -, h₃₂⟩ := indepIff.1 (submoduleZMod_92 hE).1
  have h₃₁ := (indepIff.1 (submoduleZMod_92 hE).2).2.2
  have oneLeMulOfOneLeOfOneLe : IsCenteredEquivariant (windowDigitFiltration D η l (n + 1)) := spanRange_5 (constInProof_10 η l)
  have mulIdentityNatAbs_2 : IsCenteredEquivariant (offWindowDigitFiltration D η l (n + 1)) := spanRange_5 (constInProof_9 η l)
  have ker : ∀ ω ω', pairVariables E E' ω = pairVariables E E' ω' ↔ pairVariables (submoduleZMod_55 E E') E' ω = pairVariables (submoduleZMod_55 E E') E' ω' := fun ω ω' => by
    have := (submoduleZMod_51 E E' (1 : ZMod p)).cardEqLinearMap ω ω'
    simp only [funext_iff, Fin.forall_fin_two] at this
    rw [Prod.ext_iff, Prod.ext_iff]
    exact this
  have on : ∀ z ∈ 𝒦, IsPolarToInvariants z ∧ B.subringInProof_3 z := fun z hz => ⟨spanInProof_19.topInProof_2 z hz, ((spanInProof_19.fix z hz).mono (Z' := pairVariables E E')
    fun ω ω' e => funext (Fin.forall_fin_two.2 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)).on hB.ge⟩
  have divisorsImageInr : windowDigitFiltration D η l _ E ∈ 𝒦 ∧ windowDigitFiltration D η l _ E' ∈ 𝒦 := ⟨spanInProof_19.spanRange_2 (constInProof_10 η l) 0, spanInProof_19.spanRange_2 (constInProof_10 η l) 1⟩
  have maxInProof_6 : offWindowDigitFiltration D η l _ E ∈ 𝒦 ∧ offWindowDigitFiltration D η l _ E' ∈ 𝒦 := ⟨spanInProof_19.spanRange_2 (constInProof_9 η l) 0, spanInProof_19.spanRange_2 (constInProof_9 η l) 1⟩
  have mF : entropyFiltration W E ∈ 𝒦 := (subalgebraEqMatrix_2 (D := D) (η := η) (l := l) h₁).1 ▸ spanInProof_19.flat.box _ maxInProof_6.1 _ divisorsImageInr.1
  have matrixInProof_8 := spanInProof_19.flat.box _ mF _ maxInProof_6.2
  have sum : windowDigitFiltration D η l _ E' ⊞₂ (entropyFiltration W E ⊞₂ offWindowDigitFiltration D η l _ E') = B.top W := by
    rw [boxMidIdentityEq, spanInProof_19.flat.elimInProof mF maxInProof_6.2 divisorsImageInr.2, (subalgebraEqMatrix_2 h₂).1, hB.top, (entropyFiltration_pair_and_orthogonal_of_indep h₁₂).1]
  obtain ⟨topInProof, -, -, comapBound⟩ := aevalIdentity_5 (on _ divisorsImageInr.2) (on _ matrixInProof_8) sum
  simp only [topInProof.sEqStep] at comapBound
  refine ⟨_, topInProof, fun x hx => (comapBound x ((hx.mono fun _ _ => congrArg Prod.fst).on hB.ge)).2 ?_,
    fun x hx => (comapBound x (on x hx).2).2 ?_, (comapBound _ (((mulIdentityNatAbs_2.eqv.aevalEqU h₃).mono fun ω ω' e =>
      congrArg Prod.fst ((ker ω ω').1 e)).on hB.ge)).2 ?_⟩
  · have := matrixBound x (entropyFiltration W E) (offWindowDigitFiltration D η l _ E')
    rw [matrixIdentity x (offWindowDigitFiltration ..), matrixEqZero_3 h₁₂.symm (mulIdentityNatAbs_2.isCentered _ h₂) (mulIdentityNatAbs_2.eqv.aevalEqU h₂) hx] at this
    rw [hB.top, (matrixIdentity_19 h₁₂ hx).1, matrixIdentity x (windowDigitFiltration ..), matrixEqZero_3 h₁₂.symm (oneLeMulOfOneLeOfOneLe.isCentered _ h₂) (oneLeMulOfOneLeOfOneLe.eqv.aevalEqU h₂) hx]
    linarith
  · rw [← sum, spanInProof_19.flat.add _ divisorsImageInr.2 _ matrixInProof_8 _ hx]
  ·
    obtain ⟨setInProof_5, h'⟩ := existsFlatIndicatorIdentity D (coordGt_2.2 (submoduleZMod_92 hE).1)
    have supportIdentity : ∀ {Z : MixedSampleSpace → ZMod (p ^ (n + 1))} {y : W.M.F}, Indep (submoduleZMod_55 E E') Z → IsFixedByStabilizer Z y →
        conePairing (offWindowDigitFiltration D η l _ (submoduleZMod_55 E E')) y = 0 := fun h => matrixEqZero_3 h (mulIdentityNatAbs_2.isCentered _ h₃) (mulIdentityNatAbs_2.eqv.aevalEqU h₃)
    have finsuppEqAdd : offWindowDigitFiltration D η l _ (submoduleZMod_55 E E') ⊞₂ offWindowDigitFiltration D η l _ E' = offWindowDigitFiltration D η l _ E ⊞₂ offWindowDigitFiltration D η l _ E' := by
      rw [offWindowDigitFiltration, submoduleZMod_55]
      exact submoduleZModIdentity_3 _ hE (constInProof_9 η l)
    have e₁ : conePairing (offWindowDigitFiltration D η l _ (submoduleZMod_55 E E')) (B.top W) = radius (offWindowDigitFiltration D η l _ (submoduleZMod_55 E E')) ^ 2 := by
      have hHCIdentity_3 : offWindowDigitFiltration D η l _ (submoduleZMod_55 E E') ∈ setInProof_5 := h'.spanRange_2 (constInProof_9 η l) 0
      have mY' : windowDigitFiltration D η l _ (submoduleZMod_55 E E') ∈ setInProof_5 := h'.spanRange_2 (constInProof_10 η l) 0
      have top : B.top W = entropyFiltration W (pairVariables (submoduleZMod_55 E E') E') :=
        hB.top.trans (leAntisymmSetoidBoundEq (fun ω ω' => (ker ω ω').2) fun ω ω' => (ker ω ω').1)
      rw [top, (matrixIdentity_19 h₃₂ (mulIdentityNatAbs_2.eqv.aevalEqU h₃)).1,
        ← (subalgebraEqMatrix_2 (D := D) (η := η) (l := l) h₃).1, h'.flat.add _ hHCIdentity_3 _ mY' _ hHCIdentity_3, matrixEqPow,
        (subalgebraEqMatrix_2 h₃).2, add_zero]
    have e₂ := matrixBound (offWindowDigitFiltration D η l _ (submoduleZMod_55 E E')) (windowDigitFiltration D η l _ E) (offWindowDigitFiltration D η l _ (submoduleZMod_55 E E') ⊞₂ offWindowDigitFiltration D η l _ E')
    have e₃ := matrixBound (offWindowDigitFiltration D η l _ (submoduleZMod_55 E E')) (offWindowDigitFiltration D η l _ (submoduleZMod_55 E E')) (offWindowDigitFiltration D η l _ E')
    rw [matrixEqPow, supportIdentity h₃₂ (mulIdentityNatAbs_2.eqv.aevalEqU h₂)] at e₃
    rw [supportIdentity h₃₁ (oneLeMulOfOneLeOfOneLe.eqv.aevalEqU h₁)] at e₂
    rw [e₁, supportIdentity h₃₂ (oneLeMulOfOneLeOfOneLe.eqv.aevalEqU h₂), ← (subalgebraEqMatrix_2 (D := D) (η := η) (l := l) h₁).1, boxMidIdentityEq (offWindowDigitFiltration D η l _ E),
      spanInProof_19.flat.elimInProof divisorsImageInr.1 maxInProof_6.1 maxInProof_6.2, ← finsuppEqAdd]
    linarith

private theorem subalgebraLeDist (c ϱ t : ℝ≥0) {x : W.M.F} (hx : IsFixedByStabilizer E x) :
    (radius (c • windowDigitFiltration D η l _ E) - radius x) ^ 2 + radius (c • offWindowDigitFiltration D η l _ (submoduleZMod_55 E E')) ^ 2 + radius (ϱ • windowDigitFiltration D η l _ E') ^ 2 ≤
      dist ((c • offWindowDigitFiltration D η l _ (submoduleZMod_55 E E') ⊞₂ (c • windowDigitFiltration D η l _ E ⊞₂ ϱ • windowDigitFiltration D η l _ E')) ⊞₂ t • spanUniv_4 W _ ![E, E'])
        (x ⊞₂ t • spanUniv_4 W _ ![E, E']) ^ 2 := by
  obtain ⟨h₁, h₂, h₁₂⟩ := indepIff.1 hE
  obtain ⟨h₃, -, h₃₂⟩ := indepIff.1 (submoduleZMod_92 hE).1
  have h₃₁ := (indepIff.1 (submoduleZMod_92 hE).2).2.2
  have oneLeMulOfOneLeOfOneLe : IsCenteredEquivariant (windowDigitFiltration D η l (n + 1)) := spanRange_5 (constInProof_10 η l)
  have mulIdentityNatAbs_2 : IsCenteredEquivariant (offWindowDigitFiltration D η l (n + 1)) := spanRange_5 (constInProof_9 η l)
  obtain ⟨𝒦, spanInProof_19⟩ := existsFlatIndicatorIdentity D (coordGt_2.2 hE)
  obtain ⟨Y', topInProof, cardMulNonneg, hTopInProof_44, hTopInProof_46⟩ := subalgebraMembership_10 (η := η) (l := l) hE spanInProof_19
  have topInProof := valueEqZero_12 topInProof ϱ
  have toKInProof := (hTopInProof_46.smul c).stepCondition ϱ
  have pYImpl := ((cardMulNonneg _ (oneLeMulOfOneLeOfOneLe.eqv.aevalEqU h₁)).smul c).stepCondition ϱ
  have hSubgroupIdentity_6 := ((hTopInProof_44 _ spanInProof_19.subgroupInProof_22).smul t).stepCondition ϱ
  have pxImpl := (cardMulNonneg x hx).stepCondition ϱ
  have primrecGtEncode := toKInProof.box topInProof pYImpl
  have supportIdentity : ∀ {Z : MixedSampleSpace → ZMod (p ^ (n + 1))} {y : W.M.F}, Indep Z E' → IsFixedByStabilizer Z y → conePairing (ϱ • windowDigitFiltration D η l _ E') y = 0 :=
    fun h hy => by rw [matrixIdentity_4, matrixEqZero_3 h.symm (oneLeMulOfOneLeOfOneLe.isCentered _ h₂) (oneLeMulOfOneLeOfOneLe.eqv.aevalEqU h₂) hy, mul_zero]
  have subalgebraMatrixGt := (submoduleMatrixIsClosed _).1.smul c _ (mulIdentityNatAbs_2.eqv.aevalEqU h₃)
  have submoduleZMod_11 := (submoduleMatrixIsClosed _).1.smul c _ (oneLeMulOfOneLeOfOneLe.eqv.aevalEqU h₁)
  rw [← RadialMetricAction.IdealIndRenameBindData.elimInProof topInProof toKInProof pYImpl, boxMidIdentityEq _ (t • _), ← RadialMetricAction.IdealIndRenameBindData.elimInProof topInProof hSubgroupIdentity_6 primrecGtEncode, boxMidIdentityEq (t • _),
    distIdentity_100 topInProof (primrecGtEncode.box topInProof hSubgroupIdentity_6) (pxImpl.box topInProof hSubgroupIdentity_6), primrecGtEncode.matrixIdentity_15 topInProof hSubgroupIdentity_6, pxImpl.matrixIdentity_15 topInProof hSubgroupIdentity_6,
    toKInProof.matrixIdentity_15 topInProof pYImpl, supportIdentity h₃₂ subalgebraMatrixGt, supportIdentity h₁₂ submoduleZMod_11, supportIdentity h₁₂ hx, add_zero, sub_self, mul_zero, add_zero,
    add_le_add_iff_right]
  obtain ⟨setInProof_5, h'⟩ := existsFlatIndicatorIdentity D (coordGt_2.2 (submoduleZMod_92 hE).2)
  have maxInProof_6 : c • offWindowDigitFiltration D η l _ (submoduleZMod_55 E E') ∈ setInProof_5 := h'.flat.smul c _ (h'.spanRange_2 (constInProof_9 η l) 0)
  have divisorsImageInr : c • windowDigitFiltration D η l _ E ∈ setInProof_5 := h'.flat.smul c _ (h'.spanRange_2 (constInProof_10 η l) 1)
  have mQ : t • truncEntropySum W _ (submoduleZMod_55 E E') ∈ setInProof_5 := h'.flat.smul t _ (h'.xiImpl 0)
  have endInProof_4 : t • truncEntropySum W _ E ∈ setInProof_5 := h'.flat.smul t _ (h'.xiImpl 1)
  have mvPolynomialEval_2 := (submoduleMatrixIsClosed _).1.smul t _ (matrixConditionMatrix_2 (W := W) h₃).2
  have mvPolynomialPowerSeries := (submoduleMatrixIsClosed _).1.smul t _ (matrixConditionMatrix_2 (W := W) h₁).2
  have split : t • spanUniv_4 W _ ![E, E'] = t • truncEntropySum W _ (submoduleZMod_55 E E') ⊞₂ t • truncEntropySum W _ E := by
    rw [spanUnivIdentity_6 hE, spanUniv_4, spanIdentity_23, boxIdentity]
    rfl
  have hFlatIdentity := h'.flat.box _ maxInProof_6 _ mQ
  rw [split, h'.flat.elimBoxEq_2 maxInProof_6 divisorsImageInr mQ endInProof_4, boxMidIdentityEq x, ← (distIdentity_3 h₃₁ (h'.topInProof_2 _ mQ) mvPolynomialEval_2 mvPolynomialPowerSeries hx).2,
    (distIdentity_2 h₃₁ (h'.topInProof_2 _ hFlatIdentity) (h'.topInProof_2 _ mQ) (h'.topInProof_2 _ (h'.flat.box _ hFlatIdentity _ mQ)) ((submoduleMatrixIsClosed _).1.box _ subalgebraMatrixGt _ mvPolynomialEval_2) mvPolynomialEval_2
      ((submoduleMatrixIsClosed _).1.box _ submoduleZMod_11 _ mvPolynomialPowerSeries) ((submoduleMatrixIsClosed _).1.box _ mvPolynomialPowerSeries _ hx)).1, boxMidIdentityEq (c • offWindowDigitFiltration ..), dist_comm,
    distIdentity_4, add_comm, add_le_add_iff_left, boxMidIdentityEq, ← distIdentity_4 (t • truncEntropySum W _ E) x,
    ← distIdentity_4 (t • truncEntropySum W _ E) (c • windowDigitFiltration ..), dist_comm (t • _), dist_comm (t • _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_dist_sub_le _ _ _) 2

variable (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W (n + 1)} (hG : IsGoodRule D η l (n + 1) G) {c ϱ : ℝ≥0} (hLamBound_3 : c ≤ ϱ)
include h hG hLamBound_3
private theorem spanUnivGtSubalgebra : IsAsymptotic (spanUniv_4 W _ ![E, E']) (c • entropyFiltration W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E')
    (c • offWindowDigitFiltration D η l _ (submoduleZMod_55 E E') ⊞₂ (c • windowDigitFiltration D η l _ E ⊞₂ ϱ • windowDigitFiltration D η l _ E')) := by
  obtain ⟨h₁, h₂, -⟩ := indepIff.1 hE
  have h₃ := (indepIff.1 (submoduleZMod_92 hE).1).1
  have line : onePointZMod (p := p) E E' (1 : ZMod p) = fun ω => E ω + E' ω := by
    have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
    simp [onePointZMod, ZMod.val_one]
  have hL : IsUniformLocal fun ω => E ω + E' ω := line ▸ (indepIff.1 (zModInfty (p := p) hE (1 : ZMod p)).1).1
  have one : ∀ _ : ℕ, IsBoundedWeight p 1 := fun _ => IsBoundedWeight.const 1
  have iooCarrier : ∀ L, IsUniformLocal L → digitFiltration D (n + 1) (c • fun _ => 1) L = c • entropyFiltration W L := fun L hL => by
    rw [(spanRangeIdentity one one c hL).2.1, spanRangeIdentity_2 hL]
  have mvPolynomialInProof_12 : digitFiltration D (n + 1) (ϱ • fun _ => windowIndicator η l) E' = ϱ • windowDigitFiltration D η l _ E' :=
    (spanRangeIdentity (constInProof_10 η l) (constInProof_10 η l) ϱ h₂).2.1
  have smul : ∀ (a : ℝ≥0) {γ}, IsBoundedWeight p γ → ∀ i, IsBoundedWeight p ((a • fun _ : ℕ => γ) i) := fun a _ hγ _ => hγ.smul a
  have hp : 3 ≤ p := le_trans (by norm_num) h.seven_le
  have chartImpl := fun x y => transcendentalEqAdjoin (D := D) (1 : ZMod p) hE hp (smul c (one 0)) (smul ϱ (constInProof_10 η l 0))
    (x := x) (y := y)
  specialize chartImpl (c • entropyFiltration W fun ω => E ω + E' ω) (ϱ • G E')
  rw [line, show onePointZMod_2 (p := p) E E' (1 : ZMod p) = E' from rfl, iooCarrier _ hL, mvPolynomialInProof_12, ← submoduleZMod_55, iooCarrier _ h₃] at chartImpl
  have isOpenMemTarget := chartImpl ((submoduleMatrixIsClosed _).1.smul c _ (submoduleMatrix_3 hL.1)) ((submoduleMatrixIsClosed _).1.smul ϱ _ (hG.isCenteredEquivariant.eqv.aevalEqU h₂))
    (IsAsymptotic.reflImpl _ _) ((hG.isAsymptotic_digitFiltration E' h₂).smul ϱ)
  obtain ⟨𝒦, spanInProof_19⟩ := existsFlatIndicatorIdentity D (coordGt_2.2 (submoduleZMod_92 hE).1)
  have divisorsImageInr : windowDigitFiltration D η l _ (submoduleZMod_55 E E') ∈ 𝒦 ∧ windowDigitFiltration D η l _ E' ∈ 𝒦 := spanInProof_19.onePointZModMem (constInProof_10 η l)
  have maxInProof_6 : offWindowDigitFiltration D η l _ (submoduleZMod_55 E E') ∈ 𝒦 := (spanInProof_19.onePointZModMem (constInProof_9 η l)).1
  have finsuppEqAdd : windowDigitFiltration D η l _ (submoduleZMod_55 E E') ⊞₂ windowDigitFiltration D η l _ E' = windowDigitFiltration D η l _ E ⊞₂ windowDigitFiltration D η l _ E' := by
    rw [windowDigitFiltration, submoduleZMod_55]
    exact submoduleZModIdentity_3 _ hE (constInProof_10 η l)
  have flat : c • windowDigitFiltration D η l _ E ⊞₂ ϱ • windowDigitFiltration D η l _ E' = c • windowDigitFiltration D η l _ (submoduleZMod_55 E E') ⊞₂ ϱ • windowDigitFiltration D η l _ E' := by
    rw [← add_tsub_cancel_of_le hLamBound_3, ← addIdentity_28, ← addIdentity_28, ← boxIdentity, ← boxIdentity, finsuppEqAdd]
  rw [flat, ← spanInProof_19.flat.elimInProof (spanInProof_19.flat.smul c _ maxInProof_6) (spanInProof_19.flat.smul c _ divisorsImageInr.1) (spanInProof_19.flat.smul ϱ _ divisorsImageInr.2), ← boxIdentity,
    (subalgebraEqMatrix_2 h₃).1]
  exact isOpenMemTarget

theorem IsGoodRule.matrixLeMul_3 {x : W.M.F} (hx : IsFixedByStabilizer E x) :
    conePairing (c • entropyFiltration W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E') x ≤ radius (c • G E) * radius x := by
  obtain ⟨h₁, h₂, h₁₂⟩ := indepIff.1 hE
  have h₃ := (indepIff.1 (submoduleZMod_92 hE).1).1
  obtain ⟨hL, ind⟩ := h₁₂.mvPolynomialDvdAeval h₁ fun a => Equiv.addRight a
  have signIdentity := ge_of_tendsto' ((tendstoGeDist_2 _ _ _).pow 2) fun t => subalgebraLeDist (D := D) (η := η) (l := l) hE c ϱ t hx
  rw [← (spanUnivGtSubalgebra hE h hG hLamBound_3).distIdentity_28] at signIdentity
  replace signIdentity := signIdentity.trans (pow_le_pow_left₀ (distMeasureNonneg _ _ _) (distMeasureLeDist _ _ _) 2)
  have oneLeMulOfOneLeOfOneLe : ∀ L, IsUniformLocal L → radius (windowDigitFiltration D η l _ L) = radius (G E) := fun L hL => by
    rw [← (hG.isAsymptotic_digitFiltration L hL).castGtNeSec.2.1, ← sq_eq_sq₀ (valueNonneg _) (valueNonneg _), hG.powEqFinrank h hL, hG.powEqFinrank h h₁]
  have hLamEqLamSubmodule : radius (entropyFiltration W fun ω => E ω + E' ω) ^ 2 = radius (offWindowDigitFiltration D η l _ (submoduleZMod_55 E E')) ^ 2 + radius (G E) ^ 2 := by
    have := powEqMatrix (offWindowDigitFiltration D η l _ (submoduleZMod_55 E E')) (windowDigitFiltration D η l _ (submoduleZMod_55 E E'))
    rw [(subalgebraEqMatrix_2 h₃).1, (subalgebraEqMatrix_2 h₃).2, oneLeMulOfOneLeOfOneLe _ h₃, radius_sq_entropyFiltration_eq_entropy h₃.1, h₃.H, mul_zero, add_zero] at this
    exact (radius_sq_entropyFiltration_eq_entropy hL.1).trans (hL.H.trans this)
  have supportIdentity : conePairing (entropyFiltration W fun ω => E ω + E' ω) (G E') = 0 :=
    matrixEqZero_3 ind (matrixCondition hL.1) (submoduleMatrix_3 hL.1) (hG.isCenteredEquivariant.eqv.aevalEqU h₂)
  rw [integrableOnEqIoi, powEqMatrix, matrixIdentity_9, supportIdentity] at signIdentity
  simp only [valuationIdentity_3, mul_pow, hLamEqLamSubmodule, oneLeMulOfOneLeOfOneLe _ h₁, oneLeMulOfOneLeOfOneLe _ h₂, (hG.isAsymptotic_digitFiltration E' h₂).castGtNeSec.2.1] at signIdentity ⊢
  nlinarith

end ArithmeticProofFramework.ResidueGeometry
