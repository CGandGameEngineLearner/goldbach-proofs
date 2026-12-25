module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.Exact
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.ResAtTop
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.TowerConstants
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.LiftingModels.PrimeLeIcc
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.ExistsAlgebraicClosureZMod
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.DropMaps
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.DistLeMul
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.UnusedSectionVars
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.HbaseHr
import all Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.ToNNRealLeOneLine
import all Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.LeOfLtFilterUpwards

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry

def zetaInProof (η : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, (hiEnd η l ^ 2 - lo η l ^ 2) / 2
def zetaInProof_2 (η : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, (hiEnd η l - lo η l)

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def LamSubmoduleCondition (𝒥 : ExpSymSubmoduleValuationSubringData W n η Λ) : Prop :=
  Λ.Nonempty → (∀ l ∈ Λ, window η l ⊆ windowRange p) → ∀ lam : ℝ≥0, (∀ l ∈ Λ, hiEnd η l ≤ lam) → ∃ ζ : Ultralimits.BotStepLinesCases W n,
    Ultralimits.SubmoduleZModSmulOnePointData ζ (zetaInProof η Λ) (zetaInProof_2 η Λ) lam ∧ ValuationSubringMvPolynomial ζ (zetaInProof η Λ) ∧
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
      IsUniformLocal (fun ω α => E α ω) →
      dist (ζ E a) (Ultralimits.tendstoGtElimDistinct 𝒥 E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * windowMass η))

set_option linter.unusedSectionVars false in
theorem existsZeta [W.IsDense] {D : PrimeDigitModel W} {l : ℝ} (h : ResidueGeometry.IsAdmissibleWindow p η l) (L : GoodRuleTower D η l) (n : ℕ) :
    ∃ T : SubReadSurjReadData D n η l, ∀ j, T.G j = (L.G j).up n :=
  SrcSubMembershipConstSrcData.primeLeIcc h L n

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

private theorem LamSubmoduleCondition.evalEqZero_2 (c : Core W) {𝒥 : ExpSymSubmoduleValuationSubringData c.W' n η Λ} (h : LamSubmoduleCondition 𝒥) {zetaInProof_4 : ExpSymSubmoduleValuationSubringData W n η Λ}
    (e : ∀ {σ : Type} [Fintype σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a, zetaInProof_4.comb E a = c.evalEqZero_2 (𝒥.comb E a)) :
    LamSubmoduleCondition zetaInProof_4 := by
  intro hNeInProof hI lam hl
  obtain ⟨ζ, zeta, exact, isOpenMemTarget⟩ := h hNeInProof hI lam hl
  refine ⟨backInProof c ζ, smulGram c zeta, exact.evalEqZero_2 c, fun E a hE => ?_⟩
  have tendstoGtElimDistinct : Ultralimits.tendstoGtElimDistinct zetaInProof_4 E a = c.evalEqZero_2 (Ultralimits.tendstoGtElimDistinct 𝒥 E a) := e _ _
  rw [tendstoGtElimDistinct]
  exact (congrArg (· ^ 2) (c.isometryInProof.dist_eq _ _)).trans_le (isOpenMemTarget E a hE)

open Classical in
theorem combEqAdd_3 (W : ResidueGaussianGeometry p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) (h0 : 0 < η) (h4 : η < 1 / 4)
    (hl : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd η l ≤ lo η l') (hp : 7 ≤ p) :
    ∃ 𝒥 : ExpSymSubmoduleValuationSubringData W n η Λ, (𝒥.SubmoduleZModCondition_2 ∧ LamSubmoduleCondition 𝒥) ∧ ∀ l : Λ, ∃ S : LamDenseIsDenseLamData W n l η, ∀ (j : Fin n) E, IsUniformLocal E →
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
  exact ⟨zetaInProof_4, ⟨hK', ex.evalEqZero_2 c e'⟩, fun l => ⟨⟨c.W', c.φ, c.logLeNatAbs Unit, c.g, c.F, towerImpl (T l) (h l l.2)⟩,
    fun j E hE => (e' _ _).trans (congrArg c.evalEqZero_2 (e l j E hE))⟩⟩
end Prime

theorem andLamBoundGt {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {C} (h : d.NumberFieldAlgebraMapCondition C) :
    resAtTop d fun p _ _ _ 𝒥 => LamSubmoduleCondition (p := p) 𝒥 := by
  intro n C₀ C₁ h₀
  obtain ⟨c, hc⟩ := zLeValuationIdentity (n := n) h h₀ C₁
  obtain ⟨b₀, hb⟩ := existsAtTopLog (hc.and ((mulLePow_2 n (C₀ := C₀) (by omega)).and (lamBound_2.and (lamBound 2 1))))
  refine ⟨b₀, fun b hb₀ => ⟨max (b * c) (10 * ((n + 4) * C₀ + 21)), ?_⟩⟩
  filter_upwards [hb b hb₀, eventually_ge_atTop (7 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 3]
    with J H hJImpl ht Λ hΛ hd
  have hη : (0 : ℝ) < (Real.log J)⁻¹ ^ 2 := by positivity
  have existsCongr : (Real.log J)⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ C₀ ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀) =>
    combEqAdd_3 (p := p) (A.res p) n _ Λ hη existsCongr (fun l hl => by
      obtain ⟨-, -, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (hJImpl.trans hJC).trans h₁)
  choose 𝒥 hKN S hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' hL => ?_⟩
  obtain ⟨hT, ⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.logSubIff ⟨J, l⟩ n C₀ ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * C₀ + 21) : ℕ) : ℝ) ≤ (max (b * c) (10 * ((n + 4) * C₀ + 21)) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ Real.log J by linarith)
    simp only [Sc.t] at hD
    push_cast at h2 ⊢
    linarith
  obtain ⟨y, hy, supportLeLog, hUnivGtGood, hgood⟩ := hT j (fun p => S p.1 p.2.1 p.2.2 l) z hz₀ hz' L hL
  refine ⟨y, supportLeLog, hy.fin, hy.mean, hy.range.2 _ (by simp [Sc.t]), ?_, hy.ht.trans ?_, hUnivGtGood, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [Sc.t]))
  · have h1 : (l : ℝ) ^ c ≤ Real.log J ^ max (b * c) (10 * ((n + 4) * C₀ + 21)) :=
      (pow_le_pow_left₀ (by linarith [k₁.trans k₂]) (hΛ l l.2).2 c).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    simp only [Sc.valuationIdentity_5, Sc.t, Sc.subringMembership]
    push_cast
    nlinarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have hDepPos_3 : DependsOn (fun ω => E ω ≠ submoduleInProof_2 _ L ω) (I : Set MixedAlphabetIndex) := fun ω ω' hω => by
      simp only [submoduleInProof_2, dependsOnIffElimInr.2 hI hω, dependsOnIffElimInr.2 hI' hω]
    have := hgood ⟨p, h₁, h₂⟩ hp E ⟨hE, (submoduleSizeUnivEq hDepPos_3).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ (Real.log J)⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [Sc.erImpl, Sc.t]; linarith)

end ArithmeticProofFramework.PrimePowerModules
