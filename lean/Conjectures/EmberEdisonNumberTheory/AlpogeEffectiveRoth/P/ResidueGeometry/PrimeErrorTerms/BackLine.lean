module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.AdaptedBases.FgSpanSingletonIsCompl
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.TagMove
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Core
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.AdaptedBases.FiniteSingletonMass
import all Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Core

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry
variable {p m : ℕ} [Fact p.Prime]

theorem gamIdentity_4 {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} {ζ : subringInProof_5 p m → M.F} (h : SubfieldSubringFlatModulesData m κ ζ)
    (inv : SupportedEqSpanSingleSupportSingleTheory.MatrixCondition_17 (fun N : {N : subringInProof_5 p m // ModulesCondition N} => ζ N.1) fun (g : stableGLModPow p m) N => ⟨valuationStrictBound g N.1, N.2.valuationStrictBound g⟩)
    (zMod_10 : ∀ l j, j ≤ m + 1 → ∃ o, L2Filtration.IsOpposite (ζ (isHomogeneousMemAlgebraMap (ResidueGeometry.column (1 : stableGLModPow p m) l) j)) o ∧
      ∀ N, (∃ j' ≤ j, N = isHomogeneousMemAlgebraMap (ResidueGeometry.column (1 : stableGLModPow p m) l) j') ∨ FinrankIdentityCondition 1 l N →
        L2Filtration.PairingsCancelOnSteps (ζ (isHomogeneousMemAlgebraMap (ResidueGeometry.column (1 : stableGLModPow p m) l) j)) o (ζ N)) :
    ∃ (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (X : SubfieldActSubgroupZModModulesData m Ω κ) (φ : Ω.toSubmoduleSystem.Hom M.toSubmoduleSystem) (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ),
      ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = ζ N := by
  classical
  obtain ⟨Ω, φ, hφ, a, x₀, mass, hx, move⟩ := SupportedEqSpanSingleSupportSingleTheory.existsSub_5
    (σ := fun (g : stableGLModPow p m) (N : {N : subringInProof_5 p m // ModulesCondition N}) => ⟨valuationStrictBound g N.1, N.2.valuationStrictBound g⟩)
    (fun N => Subtype.ext (nIdentity_2 N.1)) (fun g g' N => Subtype.ext (mulIdentity_18 g g' N.1)) inv
    (o := ⟨⊥, .inl Submodule.fg_bot⟩) fun g => by simpa only [moveEqBot] using h.bot
  let isOfFinOrderInProof_8 : subringInProof_5 p m → Ω.F := fun N => if hN : ModulesCondition N then x₀ ⟨N, hN⟩ else 0
  have hDiteEqLeftIdentity_2 : ∀ {N} (hN : ModulesCondition N), isOfFinOrderInProof_8 N = x₀ ⟨N, hN⟩ := fun hN => dite_eq_left hN
  have e : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (isOfFinOrderInProof_8 N) = ζ N := fun N hN => by rw [hDiteEqLeftIdentity_2 hN, hx]
  have zMod_5 : ∀ g N, ModulesCondition N → a.smul g (isOfFinOrderInProof_8 N) = isOfFinOrderInProof_8 (valuationStrictBound g N) := fun g N hN => by
    rw [hDiteEqLeftIdentity_2 hN, hDiteEqLeftIdentity_2 (hN.valuationStrictBound g), move]
  refine ⟨Ω, ⟨⟨a.toAction, a.rank_hom_app⟩, isOfFinOrderInProof_8, h.pull φ (hφ Unit) e mass, zMod_5, fun g l j hj => ?_⟩, φ, hφ, e⟩
  have logLeNatAbs : FiniteMassSubmoduleSystem.SubAppCondition (φ.comp (a.hom g⁻¹)) := FiniteMassSubmoduleSystem.SubAppCondition.comp (a.rank_hom_app g⁻¹) hφ
  have back : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration (φ.comp (a.hom g⁻¹)) (logLeNatAbs Unit) (isOfFinOrderInProof_8 N) = ζ (valuationStrictBound g⁻¹ N) := fun N hN => by
    rw [← e _ (hN.valuationStrictBound g⁻¹), ← zMod_5 g⁻¹ N hN]
    rfl
  have line : ∀ i, valuationStrictBound g⁻¹ (isHomogeneousMemAlgebraMap (ResidueGeometry.column g l) i) = isHomogeneousMemAlgebraMap (ResidueGeometry.column (1 : stableGLModPow p m) l) i := fun i => by
    rw [spanIdentityImageSingletonEq, ← inv_mul_cancel g]
    rfl
  obtain ⟨o, topInProof, comapBound⟩ := zMod_10 l j hj
  refine ⟨M, φ.comp (a.hom g⁻¹), logLeNatAbs, o, by rwa [back _ (.inl (submoduleFgSpanSingleton _ _)), line], fun N hN => ?_⟩
  rw [back _ (.inl (submoduleFgSpanSingleton _ _)), line]
  rcases hN with ⟨i, hi, rfl⟩ | hN
  · rw [back _ (.inl (submoduleFgSpanSingleton _ _)), line]
    exact comapBound _ (.inl ⟨i, hi, rfl⟩)
  · rw [back _ hN.inlInr_11]
    exact comapBound _ (.inr (by simpa only [inv_mul_cancel] using hN.valuationStrictBound g⁻¹))

variable [NeZero p] {W : ResidueGaussianGeometry p} (c : Core W) {n : ℕ}

def backInProof (ζ : Ultralimits.BotStepLinesCases c.W' n) : Ultralimits.BotStepLinesCases W n := fun E a => c.evalEqZero_2 (ζ E a)

omit [NeZero p] in
private theorem backIdentity (ζ : Ultralimits.BotStepLinesCases c.W' n) {σ : Type} [Fintype σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) (a) :
    backInProof c ζ E a = c.evalEqZero_2 (ζ E a) := rfl

omit [NeZero p] in
private theorem coneIdentity_21 {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {φ : Ω.toSubmoduleSystem.Hom c.W'.M.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition φ) (x : Ω.F) :
    FiniteMassSubmoduleSystem.mapFiltration (c.φ.comp φ) (h.comp c.logLeNatAbs Unit) x = c.evalEqZero_2 (FiniteMassSubmoduleSystem.mapFiltration φ (h Unit) x) := L2Filtration.ext rfl

omit [NeZero p] in
private theorem labIdentity_26 (l : ℝ≥0) {Γ : Type} {Z : MixedSampleSpace → Γ} (h : Loc Z) : c.evalEqZero_2 (Ultralimits.lab c.W' l Z) = Ultralimits.lab W l Z :=
  (c.isometryDistEqEq l (entropyFiltration c.W' Z)).trans (congrArg (l • ·) (c.rangeStepEq h))

theorem smulGram {ζ : Ultralimits.BotStepLinesCases c.W' n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : Ultralimits.SubmoduleZModSmulOnePointData ζ κ κ₁ l) :
    Ultralimits.SubmoduleZModSmulOnePointData (backInProof c ζ) κ κ₁ l where
  add E a b hE := by rw [backIdentity, backIdentity, backIdentity, h.add E a b hE, c.coneIdentityMatrixEq]
  smul E t a hE := by rw [backIdentity, backIdentity, h.smul E t a hE, c.isometryDistEqEq]
  gram E a b hE := by rw [backIdentity, backIdentity, (c.isometryDistEqEq_2 _ _).1, h.gram E a b hE]
  sub E i a hE h0 := by rw [backIdentity, backIdentity, h.sub E i a hE h0]
  zMod_5 E a g hE := by rw [backIdentity, backIdentity, ← c.submoduleLocEq, h.zMod_5 E a g hE]
  mvPolynomialDvdAeval E a α γ β χ ne hβ hE hl := by rw [backIdentity, backIdentity, h.mvPolynomialDvdAeval E a α γ β χ ne hβ hE hl]
  submoduleZMod_22 E Z f a hE hZImpl ha := by
    rw [backIdentity, backIdentity, ← labIdentity_26 c l hZImpl.2.1, ← c.coneIdentityMatrixEq, ← c.coneIdentityMatrixEq, h.submoduleZMod_22 E Z f a hE hZImpl ha]
  mod E E' a hE hEImpl := by
    rw [backIdentity, backIdentity, c.isometryInProof.dist_eq]
    exact h.mod E E' a hE hEImpl
  submoduleZMod_45 E Z a hE hZImpl := by
    rw [backIdentity, ← labIdentity_26 c 1 (hE.1.evalEqZero hZImpl.2.1), (c.isometryDistEqEq_2 _ _).1, h.submoduleZMod_45 E Z a hE hZImpl]
  yMembership E a _ := (c.rangeIff_10 _).1 ⟨_, rfl⟩
  prod E Z a b y y' hE hZImpl hy hy' := by
    obtain ⟨x, hx, rfl⟩ := c.iffRangeIffDense.1 hy
    obtain ⟨x', hx', rfl⟩ := c.iffRangeIffDense.1 hy'
    rw [backIdentity, backIdentity, ← c.coneIdentityMatrixEq, ← c.coneIdentityMatrixEq, c.isometryInProof.dist_eq, c.isometryInProof.dist_eq,
      c.isometryInProof.dist_eq, h.prod E Z a b x x' hE hZImpl hx hx']
  mean E a hE := by rw [backIdentity, (c.submoduleLocEq_2 _).2, h.mean E a hE]
  tail E a A hE := by
    rw [backIdentity, ← c.submoduleLocEq_3, c.isometryInProof.dist_eq, (c.isometryDistEqEq_2 _ 0).2]
    exact h.tail E a A hE

private def supportIdentityHN {ζ : Ultralimits.BotStepLinesCases c.W' n} {κ : ℝ} {σ : Type} {j : σ → ℕ} {E : σ × Bool → MixedSampleSpace → ZMod (p ^ n)}
    (b : SubmoduleZModSubfieldModulesData ζ κ j E) : SubmoduleZModSubfieldModulesData (backInProof c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  logLeNatAbs β := (b.logLeNatAbs β).comp c.logLeNatAbs
  supportIdentity β β' N N' ne hN hN' := by
    rw [coneIdentity_21 c (b.logLeNatAbs β), coneIdentity_21 c (b.logLeNatAbs β'), (c.isometryDistEqEq_2 _ _).1, b.supportIdentity β β' N N' ne hN hN']
  zMod_27 β y i hi := by rw [coneIdentity_21 c (b.logLeNatAbs β), b.zMod_27 β y i hi, backIdentity]
  pairInProof β i hi := by rw [coneIdentity_21 c (b.logLeNatAbs β), b.pairInProof β i hi, backIdentity]

theorem ValuationSubringMvPolynomial.evalEqZero_2 {ζ : Ultralimits.BotStepLinesCases c.W' n} {κ : ℝ} (h : ValuationSubringMvPolynomial ζ κ) : ValuationSubringMvPolynomial (backInProof c ζ) κ where
  pos := h.pos
  zeta := let ⟨κ₁, l, z⟩ := h.zeta; ⟨κ₁, l, smulGram c z⟩
  normal E a hE := (coneIff_2 c.φ (c.logLeNatAbs Unit)).2 (h.normal E a hE)
  blocks j E hj hE := (h.blocks j E hj hE).map (supportIdentityHN c)

end ArithmeticProofFramework.PrimePowerModules
