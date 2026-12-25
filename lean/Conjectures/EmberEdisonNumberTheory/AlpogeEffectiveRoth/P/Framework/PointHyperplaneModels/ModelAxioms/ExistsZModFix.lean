module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.DistLe
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.Const

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.DistLeCoePosTheory
open RadialMetricAction IsCompleteCAT0
variable {K : Type} [Field K] {G : Type} [Group G]

section StepLogCondition
variable {M : FiniteMassSubmoduleSystem.{0} K} {b b' : M.F} {c : ℕ → BinaryForms.TopIntSmulSubData M} (hc : ∀ n, ZIdentityComapBoundClipData b b' (n + 1) (c n))
include hc

theorem tendstoGtDist_13 : Tendsto (fun n : ℕ => dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b) atTop (𝓝 0) := by
  have lim := ((tendsto_const_div_atTop_nhds_zero_nat (√M.mass)).add (L2Filtration.tendstoGtDist_2 b)).comp
    (tendsto_add_atTop_nat 1)
  rw [add_zero] at lim
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hc n).filterLeDist n.succ_ne_zero) lim

theorem tendstoGtAtTop_72 (h : L2Filtration.IsOpposite b b') (x : M.F) :
    Tendsto (fun n => conePairing ((c n).valueNonnegPolynomialLe.mapFiltration x) b) atTop (𝓝 (conePairing x b)) ∧
      Tendsto (fun n => conePairing ((c n).valueNonnegPolynomialLe.mapFiltration x) b') atTop (𝓝 (-conePairing x b)) := by
  have lim := (tendstoGtDist_13 hc).const_mul (2 * radius x)
  rw [mul_zero] at lim
  have evalMemMul : ∀ n, |conePairing ((c n).valueNonnegPolynomialLe.mapFiltration x) b - conePairing x b| ≤ 2 * radius x * dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b ∧
      |conePairing ((c n).valueNonnegPolynomialLe.mapFiltration x) b' - -conePairing x b| ≤ 2 * radius x * dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b := fun n => by
    set δ : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0)⁻¹
    have h₁ := abs_le.1 (matrixLeDist_2 ((c n).valueNonnegPolynomialLe.mapFiltration x) (δ • (c n).z) b)
    have h₂ := abs_le.1 (matrixLeDist_2 ((c n).valueNonnegPolynomialLe.mapFiltration x) (δ • (c n).z') b')
    have h₃ := abs_le.1 (matrixLeDist_2 x (δ • (c n).z) b)
    have h₄ := (((c n).topInProof.smul δ).sEqStep _).1 ((c n).topInProof.smulStepCondition (sIdentity_31 (c n) x) δ)
    have h₅ : conePairing ((c n).valueNonnegPolynomialLe.mapFiltration x) (δ • (c n).z) = conePairing x (δ • (c n).z) := by
      rw [matrixIdentity_2, matrixIdentity_2, (c n).lawEq]
    rw [(hc n).dist_le' h] at h₂
    rw [(c n).valueNonnegPolynomialLe.matrixIdentityEq_3] at h₁ h₂
    exact ⟨abs_le.2 ⟨by linarith [h₁.2, h₃.1], by linarith [h₁.1, h₃.2]⟩,
      abs_le.2 ⟨by linarith [h₂.2, h₃.2], by linarith [h₂.1, h₃.1]⟩⟩
  exact ⟨tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (evalMemMul n).1) lim),
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (evalMemMul n).2) lim)⟩

theorem distBound_216 (h : L2Filtration.IsOpposite b b') {N : FiniteMassSubmoduleSystem.{0} K} {g : FiniteMassSubmoduleSystem.LaxHom M N} {V' : N.F} (hg : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe g b V')
    (n : ℕ) (x y : M.F) : dist (g.mapFiltration x) (g.mapFiltration y) ≤ dist ((c n).valueNonnegPolynomialLe.mapFiltration x) ((c n).valueNonnegPolynomialLe.mapFiltration y) := by
  obtain rfl := topComapBoundEq hg h
  have factor := fun w => (hc n).clipStepConditionEq n.succ_ne_zero g hg.topInProof (hg.lowIdentity w).le (hg.comapBound w)
  rw [← factor x, ← factor y]
  simpa using g.lipschitzWithInProof_2.dist_le_mul _ _
end StepLogCondition

theorem topComapBound_2 {M N P : FiniteMassSubmoduleSystem.{0} K} {g : FiniteMassSubmoduleSystem.LaxHom M N} {D : FiniteMassSubmoduleSystem.LaxHom M P} {V : M.F} {V' : N.F} {W : P.F}
    (hg : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe g V V') (topInProof : L2Filtration.IsOpposite (D.mapFiltration V) W) (comapBound : ∀ x, L2Filtration.PairingsCancelOnSteps (D.mapFiltration V) W (D.mapFiltration x))
    (lowIdentity : ∀ x, conePairing (D.mapFiltration x) (D.mapFiltration V) = conePairing x V)
    (le : ∀ x y, dist (g.mapFiltration x) (g.mapFiltration y) ≤ dist (D.mapFiltration x) (D.mapFiltration y)) : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe D V W := by
  refine ⟨topInProof, comapBound, lowIdentity, fun x y => ?_⟩
  have box : ∀ (r : ℝ≥0) w, D.mapFiltration (r • V ⊞₂ w) = D.mapFiltration w ⊞₂ r • D.mapFiltration V := fun r w => by
    rw [boxMidIdentityEq, D.continuousContinuousEq, D.continuousContinuousEq_2]
    rw [D.continuousContinuousEq_2, matrixIdentity_2, matrixIdentity_2, lowIdentity]
  have ge : dist (D.mapFiltration x) (D.mapFiltration y) ≤ dist (g.mapFiltration x) (g.mapFiltration y) := ge_of_tendsto' (hg.dist_eq x y) fun r => by
    rw [← (topInProof.smul r).distBound (topInProof.smulStepCondition (comapBound x) r) (topInProof.smulStepCondition (comapBound y) r), ← box, ← box]
    simpa using D.lipschitzWithInProof_2.dist_le_mul _ _
  rw [le_antisymm ge (le x y)]
  exact hg.dist_eq x y

theorem existsExtSrc (S : MetricSpaceCountablePolynomialDep K G) (b b' : S.src.M.F) (h : L2Filtration.IsOpposite (S.d.linearMapIff b) (S.d.linearMapIff b'))
    (hb : ∀ g, S.src.a.smul g b = b) (hb' : ∀ g, S.src.a.smul g b' = b') :
    ∃ (T : MetricSpaceCountablePolynomialDep K G) (E : Ext S T) (c : ZModSubAppLeComapData S.src.a T.src.a), FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe c.toLaxHom b (E.i.linearMapIff b') ∧
      (∀ x, L2Filtration.PairingsCancelOnSteps b b' x → c.linearMapIff x = E.i.linearMapIff x) ∧
      ∀ x, conePairing (S.d.linearMapIff x) (S.d.linearMapIff b) ≤ conePairing x b → L2Filtration.PairingsCancelOnSteps (S.d.linearMapIff b) (S.d.linearMapIff b') (S.d.linearMapIff x) →
        T.d.linearMapIff (c.linearMapIff x) = E.i'.linearMapIff (S.d.linearMapIff x) := by
  have ho : L2Filtration.IsOpposite b b' := matrixIdentityMatrixBound S.d.toLaxHom h
  choose c hc using fun n : ℕ => existsComapBoundInvInv ho n.succ_ne_zero
  obtain ⟨T, ⟨E⟩⟩ := existsDiagAct (hyperfilter ℕ) S
  have one : ∀ _ : ℕ, S.src.M.mass = 1 := fun _ => S.src.one
  obtain ⟨D, grImpl, linearMapIff⟩ := E.U.clsIdentity_2 one Set.univ univ_mem fun n _ => (c n).valueNonnegPolynomialLe
  have valuationPrimesMulVecLin := fun x => (linearMapIff x (fun n => (c n).valueNonnegPolynomialLe.mapFiltration x) fun _ _ => rfl).1
  have lim := fun x => (linearMapIff x (fun n => (c n).valueNonnegPolynomialLe.mapFiltration x) fun _ _ => rfl).2
  have zMod_5 : ∀ g ι [Fintype ι] (A : S.src.M.Sub ι),
      D.app ι ((S.src.a.hom g).app ι A) = (T.src.a.hom g).app ι (D.app ι A) := fun g ι _ A => by
    rw [grImpl ι A _ fun _ _ => rfl, E.act]
    symm
    refine (grImpl ι _ _ fun n _ => ?_).symm
    obtain ⟨hz, hz'⟩ := (hc n).isLocalRingIdentity ho S.src.a g (hb g) (hb' g)
    exact (appIdentity_33 (c n) S.src.a g hz hz' ι A).symm
  have fix : ∀ x, L2Filtration.PairingsCancelOnSteps b b' x → D.mapFiltration x = E.i.linearMapIff x := fun x hx => by
    rw [lim, E.limIdentity_6]
    exact congrArg _ (funext fun n => xIdentity_69 (c n) ((hc n).comapBound x hx))
  have prod : ∀ x, conePairing (D.mapFiltration x) (E.i.linearMapIff b) = conePairing x b ∧ conePairing (D.mapFiltration x) (E.i.linearMapIff b') = -conePairing x b := fun x => by
    rw [lim, E.limIdentity_6, E.limIdentity_6]
    exact ⟨tendsto_nhds_unique (E.U.tendstoGtLim one (valuationPrimesMulVecLin x) (valuationPrimes.const b))
        ((tendstoGtAtTop_72 hc ho x).1.mono_left Nat.hyperfilter_le_atTop),
      tendsto_nhds_unique (E.U.tendstoGtLim one (valuationPrimesMulVecLin x) (valuationPrimes.const b'))
        ((tendstoGtAtTop_72 hc ho x).2.mono_left Nat.hyperfilter_le_atTop)⟩
  have topInProof : L2Filtration.IsOpposite (E.i.linearMapIff b) (E.i.linearMapIff b') := (coneInProof_5 _ _).2 ho
  rw [← fix b ho.constSmul] at prod topInProof
  obtain ⟨N, g, V', hg⟩ := S.src.M.existsExistsSubTriv b
  refine ⟨T, E.toExt, ⟨D, zMod_5⟩, ?_, fix, fun x hip hx => ?_⟩
  · refine topComapBound_2 hg topInProof (fun x => (topInProof.sEqStep _).2 ?_) (fun x => (prod x).1) fun x y => ?_
    · rw [(prod x).1, (prod x).2, add_neg_cancel]
    · rw [lim, lim]
      exact ge_of_tendsto' (E.U.tendstoGtDist one (valuationPrimesMulVecLin x) (valuationPrimesMulVecLin y)) fun n => distBound_216 hc ho hg n x y
  · refine (congrArg T.d.linearMapIff (lim x)).trans ?_
    rw [E.limIdentity_5 (valuationPrimesMulVecLin x), E.limIdentity_4]
    exact congrArg _ (funext fun n => (hc n).clipStepConditionEq n.succ_ne_zero S.d.toLaxHom h hip hx)

theorem existsZModFix (O : FamIsClosedIInterData K G) (V : O.M.F) (hV : ∀ g, O.a.smul g V = V) :
    ∃ (O' : FamIsClosedIInterData K G) (c : ZModSubAppLeComapData O.a O'.a) (V' : O'.M.F),
      FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe c.toLaxHom V V' ∧ ∀ g, O'.a.smul g V' = V' := by
  obtain ⟨N, d, V', a', grImpl, zMod_5, fix, -⟩ := O.M.existsSub V ⟨O.a.toAction, O.a.rank_hom_app⟩ hV
  exact ⟨⟨N, ⟨a'.toAction, a'.logLeNatAbs⟩, d.eNNRealLeMetric.trans O.one⟩, ⟨d, zMod_5⟩, V', grImpl, fix⟩

end ArithmeticProofFramework.ResidueGeometry.DistLeCoePosTheory
