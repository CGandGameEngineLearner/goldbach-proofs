import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.LamSubmoduleCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.DistLeMul
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.ExistsAlgebraicClosureZMod
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.DropMaps

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules RadialMetricAction ResidueGeometry

private def towerImpl {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {n : ℕ} {η l : ℝ}
    (T : SubReadSurjReadData D n η l) (h : ResidueGeometry.IsAdmissibleWindow p η l) : TowerConstantsImpl W n l η where
  G := T.G
  q := T.q
  f := T.f
  valueEqZero_21 E _ := T.valueEqZero_21 E
  eqvReflSubmoduleMatrix := T.eqvReflSubmoduleMatrix
  hLe_15 j hj := T.diffHj j j le_rfl hj
  hLe_22 j hj E hE := by simpa using T.mulIdentity_30 j hj (-1) E hE
  zMod_24 j hj E E' _ _ := T.zMod_24 j hj E E'
  diffHj := T.lamGt_2
  hPowEqMul j hj E hE := ⟨(T.matrixEqMul_2 j hj E hE).2, SrcSubMembershipConstSrcData.hELeRfl T (by linarith [h.seven_le]) hj hE⟩
  zModGt_2 j hj α hα := by
    simpa only [SrcSubMembershipConstSrcData.toNNRealIdentity_4 _ _ hα.1] using (T.zModGt_2 j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  zModGt_5 j hj α hα := by
    simpa only [SrcSubMembershipConstSrcData.toNNRealIdentity_4 _ _ hα.1] using (T.zModGt_2 j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  toNNRealEqPow _ hj _ hα _ hE := SrcSubMembershipConstSrcData.toNNRealEqPow T hj h hα hE
  hLtInProof_2 := T.hLtInProof_2
  diagonalLePow := T.diagonalLePow
  hLamBound := T.hLamBound
  eqvReflInd := T.eqvReflInd
  valuationLeOne_2 := T.eqvReflEqv
  hPowEqLog := T.hPowEqLog
  lamInProof_12 j hj E₁ E₂ hE := (T.spanGtIndicatorIdentity j hj 1 le_rfl E₁ E₂ hE).2.2.2
  hSubDivisibility j hj _ _ _ _ hE hs := SrcSubMembershipConstSrcData.OnePointCondition.stepShiftZModEq (y := PrimePowerFiltrationRule.mul (hiEndNNReal η l) (T.G j)) (T.hLtInProof_3 j hj) hE hs
  toNNRealSubmodule_4 _ hj _ hr _ _ hE := SrcSubMembershipConstSrcData.toNNRealSubmodule_4 T hj hE h.seven_le hr
  hLamGt j hj ρ hρ E hE := ⟨(T.toNNRealLePow j hj ρ hρ).1.isCentered E hE, (T.toNNRealLePow j hj ρ hρ).2 E hE⟩
  lamInProof_13 j hj ϱ hLamBound_3 E E' hE := by
    have line : ResidueGeometry.isHomogeneousMemAlgebraMap E E' p = fun ω => E ω + p * E' ω := funext fun ω => by rw [ResidueGeometry.isHomogeneousMemAlgebraMap, Int.cast_natCast]
    exact line ▸ T.submoduleZMod_38 j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 hLamBound_3) E E' hE
  toNNRealDist _ hj _ _ s _ _ _ hk hc hα hα₁ hE := SrcSubMembershipConstSrcData.toNNRealDist T hj hE hk hc h hα hα₁ s
  distLeMul_6 _ hj _ _ s _ _ hk hc hE := SrcSubMembershipConstSrcData.distLeMul_6 T hj hE hk hc s


variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
def CoeffConditionCondition_2 {l : ℝ} (S : LamDenseIsDenseLamData W n l η) : Prop :=
  ∃ (D : PrimeDigitModel S.W) (L : GoodRuleTower D η l), ∀ j, S.T.G j = (L.G j).up n

private def submoduleInProof_132 (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, window η l

private theorem isOpenSubmodule : IsOpen (submoduleInProof_132 η Λ) := isOpen_biUnion fun _ _ => isOpen_Ioo

omit [Fact p.Prime] [NeZero p] in
private theorem submoduleInclusion (hI : ∀ l ∈ Λ, window η l ⊆ windowRange p) : submoduleInProof_132 η Λ ⊆ windowRange p := Set.iUnion₂_subset hI

omit [Fact p.Prime] [NeZero p] in
private theorem valuePos_55 (h : IsDenseHjTheory.ParDisjointSpanSpanData p η Λ) (hNeInProof : Λ.Nonempty) : 0 < zetaInProof η Λ := by
  refine Finset.sum_pos (fun l hl => ?_) hNeInProof
  obtain ⟨-, hValuePos_3, hLtInProof, l2Impl, -⟩ := h.par l hl
  have valuePos_9 : 0 < lo η l := mul_pos (by linarith) (by linarith)
  have hLoLtHi : lo η l < hiEnd η l := by rw [lo, hiEnd]; nlinarith
  nlinarith

omit [NeZero p] in
private theorem gamSubmodule (h : IsDenseHjTheory.ParDisjointSpanSpanData p η Λ) (hNeInProof : Λ.Nonempty) (hI : ∀ l ∈ Λ, window η l ⊆ windowRange p) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, hiEnd η l ≤ lam) : SubringLamCondition p (gam (submoduleInProof_132 η Λ)) lam where
  pf := filterGam isOpenSubmodule.measurableSet (submoduleInclusion hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, hSubmoduleIdentity_14, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l hSubmoduleIdentity_14))
  pos := (measurePrimeIdentity_4 h hl).1 ▸ valuePos_55 h hNeInProof

open Classical in
private theorem lamGamSubmodule [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) (h : IsDenseHjTheory.ParDisjointSpanSpanData p η Λ)
    (L : ∀ l : Λ, GoodRuleTower D η l) (𝒥 : ExpSymSubmoduleValuationSubringData W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, IsUniformLocal E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = ((L l).G (j + 1)).up n E) :
    LamSubmoduleCondition 𝒥 := by
  intro hNeInProof hI lam hl
  have ok := gamSubmodule h hNeInProof hI hl
  obtain ⟨zilberPinkHeightsIdentity, subringMembership_3, isOpenMemTarget⟩ := measurePrimeIdentity_4 h hl
  have zeta := S.lamInProof_3 (n := n) ok.pf ok.le
  have exact := S.exact isOpenSubmodule (submoduleInclusion hI) ok n
  rw [submoduleInProof_132, zilberPinkHeightsIdentity] at zeta exact
  rw [subringMembership_3] at zeta
  refine ⟨_, zeta, exact, fun E a hE => ?_⟩
  have link : ∀ (l : Λ) (j : Fin n) E, IsUniformLocal E → 𝒥.comb (fun _ : Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (windowIndicator η l) n (j + 1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (PrimeCharPCondition_3.polynomialIdentity_4 j.2 hE)).symm
  have steps : IsWindowRangeWeight p (∑ l ∈ Λ, (lo η l).toNNReal • windowIndicator η l) := IsWindowRangeWeight.mprInProof fun l hl => (filterIndicatorBase (hI l hl)).smul _
  rw [S.toNNRealIdentity_5 hI 𝒥 link hE a]
  exact (S.distLeSum ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left isOpenMemTarget (by positivity))

private theorem lamZeta (c : Core W) {𝒥 : ExpSymSubmoduleValuationSubringData c.W' n η Λ} (h : LamSubmoduleCondition 𝒥) {zetaInProof_4 : ExpSymSubmoduleValuationSubringData W n η Λ}
    (e : ∀ {σ : Type} [Fintype σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a, zetaInProof_4.comb E a = c.evalEqZero_2 (𝒥.comb E a)) :
    LamSubmoduleCondition zetaInProof_4 := by
  intro hNeInProof hI lam hl
  obtain ⟨ζ, zeta, exact, isOpenMemTarget⟩ := h hNeInProof hI lam hl
  refine ⟨backInProof c ζ, smulGram c zeta, exact.evalEqZero_2 c, fun E a hE => ?_⟩
  have tendstoGtElimDistinct : Ultralimits.tendstoGtElimDistinct zetaInProof_4 E a = c.evalEqZero_2 (Ultralimits.tendstoGtElimDistinct 𝒥 E a) := e _ _
  rw [tendstoGtElimDistinct]
  exact (congrArg (· ^ 2) (c.isometryInProof.dist_eq _ _)).trans_le (isOpenMemTarget E a hE)

open Classical in
theorem combEqAdd_2 (W : ResidueGaussianGeometry p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) (h0 : 0 < η) (h4 : η < 1 / 4)
    (hl : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd η l ≤ lo η l') (hp : 7 ≤ p) :
    ∃ 𝒥 : ExpSymSubmoduleValuationSubringData W n η Λ, (𝒥.SubmoduleZModCondition_2 ∧ LamSubmoduleCondition 𝒥) ∧ ∀ l : Λ, ∃ S : LamDenseIsDenseLamData W n l η, CoeffConditionCondition_2 S ∧ ∀ (j : Fin n) E, IsUniformLocal E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.evalEqZero_2 (S.T.G (j + 1) E) := by
  obtain ⟨c⟩ := coreInProof_6 (existsAlgebraicClosureZMod p) W
  obtain ⟨D⟩ := nonempty_primeDigitModel (W := c.W')
  obtain ⟨S⟩ := nonempty_primePowerFiltrationSystem_of_seven_le D hp
  have h : ∀ l ∈ Λ, ResidueGeometry.IsAdmissibleWindow p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, GoodRuleTower D η l := fun l => (strictMonoEqUniv (h l l.2)).some
  choose T hT using fun l : Λ => existsZeta (h l l.2) (L l) n
  obtain ⟨𝒥, hK, e⟩ := combEqAdd h hd T hp ⟨h0, h4⟩
  obtain ⟨zetaInProof_4, hK', e'⟩ := c.zModEqComb 𝒥 hK
  have ex : LamSubmoduleCondition 𝒥 := lamGamSubmodule S ⟨h, hd⟩ L 𝒥 fun l j E hE => by rw [e l j E hE, hT]
  exact ⟨zetaInProof_4, ⟨hK', lamZeta c ex e'⟩, fun l => ⟨⟨c.W', c.φ, c.logLeNatAbs Unit, c.g, c.F, towerImpl (T l) (h l l.2)⟩,
    ⟨D, L l, hT l⟩, fun j E hE => (e' _ _).trans (congrArg c.evalEqZero_2 (e l j E hE))⟩⟩

end Arithmetic.E.DenseGeometryEstimates
