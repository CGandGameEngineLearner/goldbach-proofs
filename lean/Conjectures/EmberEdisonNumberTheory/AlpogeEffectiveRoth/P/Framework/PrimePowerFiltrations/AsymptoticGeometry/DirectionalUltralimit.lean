module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ExistsSubfieldOnePoint
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.FilterEqIdealInclusion
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.UltrafilterOnePoint

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {Γ : Type} [Group Γ]

def UnifSqIntegrableDiff (V x : ℕ → M.F) : Prop :=
  ∀ ε > 0, ∃ A : ℝ, ∀ᶠ d in atTop, ∫ t, (max (|t| - A) 0) ^ 2 ∂differenceMeasure (x d) (V d) ≤ ε

structure DirectionalUltralimit (a : Action Γ M) (V : ℕ → M.F) where
  N : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)
  mass : N.mass = 1
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ atTop
  embed : FiniteMassSubmoduleSystem.LaxHom M N
  low : (ℕ → M.F) → N.F
  dist_low : ∀ x y, UnifSqIntegrableDiff V x → UnifSqIntegrableDiff V y → dist (low x) (low y) = ultralimit U fun d => asymptoticDist (V d) (x d) (y d)
  embed_eq_low : ∀ u, embed.mapFiltration u = low fun d => u ⊞₂ V d
  b : Action Γ N
  act_low : ∀ g x, UnifSqIntegrableDiff V x → b.smul g (low x) = low fun d => a.smul g (x d)
  act_embed : ∀ g (ι : Type) [Fintype ι] (S : M.Sub ι), (b.hom g).app ι (embed.app ι S) = embed.app ι ((a.hom g).app ι S)
  bot : ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
    (∀ᶠ d in atTop, conePairing (V d) (fibZMod p C z s) ≤ ∑ v ∈ C, conePairing (V d) (z v)) →
    embed.mapFiltration (fibZMod p C z s) = fibZMod p C (fun v => embed.mapFiltration (z v)) s

private theorem UnifSqIntegrableDiff.lamGt {V x : ℕ → M.F} (hx : UnifSqIntegrableDiff V x) {N : ℕ → FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {grImpl : ∀ d, FiniteMassSubmoduleSystem.LaxHom M (N d)}
    {V' : ∀ d, (N d).F} (h : ∀ d, FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe (grImpl d) (V d) (V' d)) {𝒰 : Ultrafilter ℕ}
    (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) : L2Filtration.FilterDistCondition 𝒰 fun d => (grImpl d).mapFiltration (x d) ⊞₂ V' d := fun ε hε => by
  obtain ⟨A, hA⟩ := hx (ε ^ 2) (by positivity)
  exact ⟨A.toNNReal, h𝒰 <| hA.mono fun d hd =>
    (pow_le_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ((IntegralMonoUltrafilterTheory.distLeMax_2 (h d) (x d) A).trans hd)⟩

theorem subgroupMulAction (hM : M.mass = 1) (a : Action Γ M) (V : ℕ → M.F) (h : ∀ g, ∀ᶠ d in atTop, a.smul g (V d) = V d) :
    Nonempty (DirectionalUltralimit a V) := by
  let H : ℕ → Subgroup Γ := fun d => @MulAction.stabilizer Γ M.F _ (IntegralMonoUltrafilterTheory.toF a).mulActionInProof (V d)
  choose N grImpl V' b filterInProof_3 fix zMod_5 bot using fun d => existsSubfieldSub (a.comp (H d).subtype) (V d) fun g => g.2
  have h𝒰 : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨Ω, ⟨U⟩⟩ := FiniteMassSubmoduleSystem.subGt (hyperfilter ℕ) N M.mass fun d => (grImpl d).eNNRealLeMetric.le
  obtain ⟨B, π, hπ, hB⟩ := IntegralMonoUltrafilterTheory.filterEqIdealInclusion U H (fun g => h𝒰 (h g)) fun d => IntegralMonoUltrafilterTheory.toF (b d)
  have hHyperfilterFilter : ∀ g, ∀ᶠ d in (hyperfilter ℕ : Filter ℕ), ∀ (ι : Type) [Fintype ι] (S : M.Sub ι),
      ((b d).hom (π g d)).app ι ((grImpl d).app ι S) = (grImpl d).app ι ((a.hom g).app ι S) :=
    fun g => (hπ g).mono fun d hd ι _ S =>
      (zMod_5 d (π g d) ι S).trans (congrArg (fun γ => (grImpl d).app ι ((a.hom γ).app ι S)) hd)
  refine ⟨{
    N := Ω
    mass := (U.valueNonnegPolynomialLe grImpl).eNNRealLeMetric.trans hM
    U := hyperfilter ℕ
    hU := h𝒰
    embed := U.valueNonnegPolynomialLe grImpl
    low := fun x => U.mvPolynomialIffHyperfilter fun d => (grImpl d).mapFiltration (x d) ⊞₂ V' d
    dist_low := fun x y hx hy => ?_
    embed_eq_low := fun u => ?_
    b := IntegralMonoUltrafilterTheory.heightConjectureArithmetic B
    act_low := fun g x hx => ?_
    act_embed := fun g ι _ S => (hB g ι _).trans (U.clsIdentity ((hHyperfilterFilter g).mono fun d hd => hd ι S))
    bot := fun C z s hz => IntegralMonoUltrafilterTheory.appGtInvFunGt C z s U grImpl (h𝒰 (hz.mono fun d hd => bot d C z s hd)) }⟩
  · refine (subEqZeroAbsNonposIffGt ?_).symm
    simpa only [IntegralMonoUltrafilterTheory.distEqMul_2 (filterInProof_3 _)] using (U.subInProof_35 Unit).tendstoGtDist (hx.lamGt filterInProof_3 h𝒰) (hy.lamGt filterInProof_3 h𝒰)
  · simp only [IntegralMonoUltrafilterTheory.lowIdentity_6 (filterInProof_3 _), U.appGt]
  · refine (U.srcEqLim (b := B) (fun d => (b d).rank_hom_app (π g d)) (hB g Unit) (hx.lamGt filterInProof_3 h𝒰)).trans ?_
    refine (U.subInProof_35 Unit).limsupCongrMonoEq ((hHyperfilterFilter g).mono fun d hd => ?_)
    rw [FiniteMassSubmoduleSystem.coneIdentity]
    exact congrArg₂ _ (L2Filtration.ext (funext fun c => hd Unit _)) (fix d (π g d))

theorem eventuallyLeConstMono {V x : ℕ → M.F} {y y' : M.F} (h : ∀ᶠ d in atTop, differenceMeasure (x d) (V d) = differenceMeasure y y') :
    UnifSqIntegrableDiff V x := fun ε hε => by
  obtain ⟨A, hA⟩ := ((IntegralMonoUltrafilterTheory.tendstoGtDist_3 (IntegralMonoUltrafilterTheory.memLpGt y y')).eventually_le_const hε).exists
  exact ⟨A, h.mono fun d hd => by rwa [hd]⟩
theorem ofForallAtTopGt (V : ℕ → M.F) (u : M.F) : UnifSqIntegrableDiff V fun d => u ⊞₂ V d :=
  eventuallyLeConstMono (.of_forall fun d => IntegralMonoUltrafilterTheory.xIdentityEq (V d) u)
theorem UnifSqIntegrableDiff.congr {V x y : ℕ → M.F} (h : UnifSqIntegrableDiff V x) (e : ∀ᶠ d in atTop, x d = y d) : UnifSqIntegrableDiff V y := fun ε hε => by
  obtain ⟨A, hA⟩ := h ε hε
  exact ⟨A, (hA.and e).mono fun d hd => hd.2 ▸ hd.1⟩

private theorem xIdentity_176 (V : ℕ → M.F) : UnifSqIntegrableDiff V V := by simpa only [xIdentity] using ofForallAtTopGt V 0

private theorem UnifSqIntegrableDiff.isBoundedAtImInftyGtModularForm {V x : ℕ → M.F} (h : UnifSqIntegrableDiff V x) : ∃ C, ∀ᶠ d in atTop, dist (x d) (V d) ≤ C := by
  obtain ⟨A, hA⟩ := h 1 one_pos
  refine ⟨√(2 * 1 + 2 * A ^ 2 * M.mass), hA.mono fun d hd => Real.le_sqrt_of_sq_le ?_⟩
  linarith [IntegralMonoUltrafilterTheory.distLeMax (x d) (V d) A]

namespace DirectionalUltralimit
variable {a : Action Γ M} {V : ℕ → M.F} (T : DirectionalUltralimit a V)

private theorem tendstoGtDist {x y : ℕ → M.F} (hx : UnifSqIntegrableDiff V x) (hy : UnifSqIntegrableDiff V y) :
    Tendsto (fun d => asymptoticDist (V d) (x d) (y d)) T.U (𝓝 (dist (T.low x) (T.low y))) := by
  obtain ⟨C, hC⟩ := hx.isBoundedAtImInftyGtModularForm
  obtain ⟨D, hD⟩ := hy.isBoundedAtImInftyGtModularForm
  rw [T.dist_low x y hx hy]
  refine tendstoTendstoGt (C := C + D) _ (T.hU ((hC.and hD).mono fun d hd => ?_))
  rw [abs_of_nonneg (distMeasureNonneg _ _ _)]
  linarith [distMeasureLeDist (V d) (x d) (y d), dist_triangle_right (x d) (y d) (V d), hd.1, hd.2]

private theorem limsupENNRealIdentity {f : ℕ → ℝ} {r s : ℝ} (h : Tendsto f T.U (𝓝 s)) (e : ∀ᶠ d in atTop, f d = r) : s = r :=
  tendsto_nhds_unique h (tendsto_const_nhds.congr' (T.hU (e.mono fun _ hd => hd.symm)))

private theorem eNNRealBound_3 {f g : ℕ → ℝ} {r s : ℝ} (h : Tendsto f T.U (𝓝 r)) (h' : Tendsto g T.U (𝓝 s))
    (e : ∀ᶠ d in atTop, f d ≤ g d) : r ≤ s := le_of_tendsto_of_tendsto h h' (T.hU e)

theorem lowIdentity_2 {x y : ℕ → M.F} (h : UnifSqIntegrableDiff V x) (e : ∀ᶠ d in atTop, x d = y d) : T.low x = T.low y :=
  dist_eq_zero.1 <| T.limsupENNRealIdentity (T.tendstoGtDist h (h.congr e)) <| e.mono fun d hd =>
    le_antisymm (by simpa only [hd, dist_self] using distMeasureLeDist (V d) (y d) (y d)) (distMeasureNonneg _ _ _)
theorem lowEqZero : T.low V = 0 := by simpa only [xIdentity, FiniteMassSubmoduleSystem.LaxHom.valueEqZero_66] using (T.embed_eq_low 0).symm
theorem stepEq (g : Γ) (u : M.F) : T.b.smul g (T.embed.mapFiltration u) = T.embed.mapFiltration (a.smul g u) :=
  L2Filtration.ext (funext fun c => T.act_embed g Unit (u.step c))

private theorem tendstoGtLam {x : ℕ → M.F} (h : UnifSqIntegrableDiff V x) :
    Tendsto (fun d => dist (x d) (V d)) T.U (𝓝 (radius (T.low x))) := by
  simpa only [IntegralMonoUltrafilterTheory.distIdentity_102, T.lowEqZero, radius] using T.tendstoGtDist h (xIdentity_176 V)

theorem powEqFinrank_2 {x : ℕ → M.F} (h : UnifSqIntegrableDiff V x) {r : ℝ} (e : ∀ᶠ d in atTop, dist (x d) (V d) = r) :
    radius (T.low x) = r := T.limsupENNRealIdentity (T.tendstoGtLam h) e

private theorem tendstoGtLim {x : ℕ → M.F} (hx : UnifSqIntegrableDiff V x) (u : M.F) :
    Tendsto (fun d => (dist (x d) (V d) ^ 2 + radius u ^ 2 - asymptoticDist (V d) (x d) (u ⊞₂ V d) ^ 2) / 2) T.U
      (𝓝 (conePairing (T.low x) (T.embed.mapFiltration u))) := by
  rw [conePairing, FiniteMassSubmoduleSystem.LaxHom.matrixIdentityEq_3, T.embed_eq_low]
  exact ((((T.tendstoGtLam hx).pow 2).add_const _).sub ((T.tendstoGtDist hx (ofForallAtTopGt V u)).pow 2)).div_const 2

theorem rLeMatrix {x : ℕ → M.F} (hx : UnifSqIntegrableDiff V x) (u : M.F) {r : ℝ}
    (h : ∀ᶠ d in atTop, r ≤ conePairing (x d) u - conePairing (V d) u) : r ≤ conePairing (T.low x) (T.embed.mapFiltration u) :=
  T.eNNRealBound_3 tendsto_const_nhds (T.tendstoGtLim hx u) (h.mono fun _ hd => hd.trans (IntegralMonoUltrafilterTheory.matrixLeDist_4 _ _ _))
theorem lowEqR {x : ℕ → M.F} (h : UnifSqIntegrableDiff V x) {r : ℝ} (e : ∀ᶠ d in atTop, (x d).firstMoment - (V d).firstMoment = r) :
    (T.low x).firstMoment = r := by
  have key : ∀ c : ℝ, c * r ≤ c * (T.low x).firstMoment := fun c => by
    have := T.rLeMatrix h (L2Filtration.const c) (r := c * r) <| e.mono fun d hd => by
      rw [matrixIdentity, matrixIdentity (V d), L2Filtration.matrixEqMul, L2Filtration.matrixEqMul, ← hd, mul_sub]
    rwa [FiniteMassSubmoduleSystem.LaxHom.mapFiltration, L2Filtration.constIdentity_6, matrixIdentity, L2Filtration.matrixEqMul] at this
  linarith [key 1, key (-1)]
theorem distIdentity_27 {u u' : M.F} (h : ∀ᶠ d in atTop, conePairing (V d) (u ⊞₂ u') = conePairing (V d) u + conePairing (V d) u') :
    dist (T.embed.mapFiltration u) (T.embed.mapFiltration u') = dist u u' ∧ T.embed.mapFiltration (u ⊞₂ u') = T.embed.mapFiltration u ⊞₂ T.embed.mapFiltration u' := by
  have iso : dist (T.embed.mapFiltration u) (T.embed.mapFiltration u') = dist u u' := by
    rw [T.embed_eq_low, T.embed_eq_low]
    exact T.limsupENNRealIdentity (T.tendstoGtDist (ofForallAtTopGt V u) (ofForallAtTopGt V u')) (h.mono fun _ => IntegralMonoUltrafilterTheory.distIdentity_83)
  exact ⟨iso, L2Filtration.lipschitzWithMatrixEq _ _ _ iso⟩
theorem huMatrixEq (c : ℝ≥0) (u : M.F) : T.embed.mapFiltration (c • u) = c • T.embed.mapFiltration u := T.embed.continuousContinuousEq_2 c u
theorem distEqMul_2 {x y : ℕ → M.F} (hx : UnifSqIntegrableDiff V x) (hy : UnifSqIntegrableDiff V y) {r : ℝ}
    (h : ∀ᶠ d in atTop, conePairing (V d) (x d ⊞₂ y d) = conePairing (V d) (x d) + conePairing (V d) (y d) ∧ dist (x d) (y d) = r) :
    dist (T.low x) (T.low y) = r :=
  T.limsupENNRealIdentity (T.tendstoGtDist hx hy) (h.mono fun _ hd => (IntegralMonoUltrafilterTheory.distIdentity_66 hd.1).trans hd.2)
theorem distLeR_4 {x y : ℕ → M.F} (hx : UnifSqIntegrableDiff V x) (hy : UnifSqIntegrableDiff V y) {r : ℝ}
    (h : ∀ᶠ d in atTop, dist (x d) (y d) ≤ r) : dist (T.low x) (T.low y) ≤ r :=
  T.eNNRealBound_3 (T.tendstoGtDist hx hy) tendsto_const_nhds (h.mono fun _ hd => (distMeasureLeDist _ _ _).trans hd)
theorem lowIdentity_6 {x y z : ℕ → M.F} (hx : UnifSqIntegrableDiff V x) (hy : UnifSqIntegrableDiff V y) (hz : UnifSqIntegrableDiff V z)
    (h : ∀ᶠ d in atTop, conePairing (V d) (x d ⊞₂ y d) = conePairing (V d) (x d) + conePairing (V d) (y d) ∧ x d ⊞₂ y d = z d ⊞₂ V d) :
    T.low x ⊞₂ T.low y = T.low z := by
  have norm : radius (T.low z) ^ 2 = radius (T.low x ⊞₂ T.low y) ^ 2 := by
    have lim := ((((T.tendstoGtLam hx).pow 2).const_mul 2).add (((T.tendstoGtLam hy).pow 2).const_mul 2)).sub
      ((T.tendstoGtDist hx hy).pow 2)
    have := tendsto_nhds_unique_of_eventuallyEq ((T.tendstoGtLam hz).pow 2) lim <| T.hU <| h.mono fun d hd => by
      simp only [IntegralMonoUltrafilterTheory.distIdentity_66 hd.1]
      exact IntegralMonoUltrafilterTheory.distIdentity_68 hd.1 hd.2
    rw [this, powEqMatrix, integrableOnEqIoi]
    ring
  have h₁ : dist (T.low z) (T.low x) ≤ radius (T.low y) :=
    T.eNNRealBound_3 (T.tendstoGtDist hz hx) (T.tendstoGtLam hy) (h.mono fun _ hd => IntegralMonoUltrafilterTheory.distBound_128 hd.2)
  have h₂ : dist (T.low z) (T.low y) ≤ radius (T.low x) :=
    T.eNNRealBound_3 (T.tendstoGtDist hz hy) (T.tendstoGtLam hx)
      (h.mono fun _ hd => IntegralMonoUltrafilterTheory.distBound_128 ((boxMidIdentityEq _ _).trans hd.2))
  refine (wIdentity ?_ ?_).symm
  · exact (pow_left_inj₀ (valueNonneg _) (valueNonneg _) two_ne_zero).1 norm |>.le
  · have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
    have h₄ := pow_le_pow_left₀ dist_nonneg h₂ 2
    rw [integrableOnEqIoi] at h₃ h₄
    linarith
theorem lowIdentity_5 {x : ℕ → M.F} {u : M.F} (hx : UnifSqIntegrableDiff V x) (hz : UnifSqIntegrableDiff V fun d => x d ⊞₂ u)
    (h : ∀ᶠ d in atTop, conePairing (V d) (x d ⊞₂ u) = conePairing (V d) (x d) + conePairing (V d) u) :
    T.low x ⊞₂ T.embed.mapFiltration u = T.low fun d => x d ⊞₂ u := by
  rw [T.embed_eq_low]
  refine T.lowIdentity_6 hx (ofForallAtTopGt V u) hz (h.mono fun d hd => ?_)
  have e : x d ⊞₂ (u ⊞₂ V d) = x d ⊞₂ u ⊞₂ V d := by
    simpa only [RadialMetricAction.valueEqZero_3, boxEqTop, zero_add, one_smul] using addIdentity_130 (V d) (x d) u hd 0 1
  exact ⟨by rw [e, IntegralMonoUltrafilterTheory.matrixIdentity_31, IntegralMonoUltrafilterTheory.matrixIdentity_31, hd, add_assoc], e⟩
theorem atTopLow {n n' : M.F} (h : L2Filtration.IsOpposite n n') (hk : ∀ᶠ d in atTop, L2Filtration.PairingsCancelOnSteps n n' (V d)) :
    L2Filtration.IsOpposite (T.embed.mapFiltration n) (T.embed.mapFiltration n') ∧ (∀ u, L2Filtration.PairingsCancelOnSteps n n' u → L2Filtration.PairingsCancelOnSteps (T.embed.mapFiltration n) (T.embed.mapFiltration n') (T.embed.mapFiltration u)) ∧
    ∀ x, UnifSqIntegrableDiff V x → (∀ᶠ d in atTop, L2Filtration.PairingsCancelOnSteps n n' (x d)) → L2Filtration.PairingsCancelOnSteps (T.embed.mapFiltration n) (T.embed.mapFiltration n') (T.low x) := by
  have zero : n ⊞₂ n' = 0 := h
  have topInProof : L2Filtration.IsOpposite (T.embed.mapFiltration n) (T.embed.mapFiltration n') := by
    have := (T.distIdentity_27 (u := n) (u' := n') <| hk.mono fun d hd => by
      rw [zero, matrixEqZero, (h.sEqStep _).1 hd]).2
    rw [zero, FiniteMassSubmoduleSystem.LaxHom.valueEqZero_66] at this
    exact this.symm
  refine ⟨topInProof, fun u hu => (topInProof.sEqStep _).2 (le_antisymm (topInProof.matrixNonpos _) ?_),
    fun x hx hx' => (topInProof.sEqStep _).2 (le_antisymm (topInProof.matrixNonpos _) ?_)⟩
  · linarith [(h.sEqStep _).1 hu, T.embed.matrixNonpos u n, T.embed.matrixNonpos u n']
  · refine T.eNNRealBound_3 tendsto_const_nhds ((T.tendstoGtLim hx n).add (T.tendstoGtLim hx n')) ?_
    filter_upwards [hk, hx'] with d h₁ h₂
    linarith [(h.sEqStep _).1 h₁, (h.sEqStep _).1 h₂, IntegralMonoUltrafilterTheory.matrixLeDist_4 (V d) (x d) n, IntegralMonoUltrafilterTheory.matrixLeDist_4 (V d) (x d) n']
end DirectionalUltralimit

end ArithmeticProofFramework.ResidueGeometry
