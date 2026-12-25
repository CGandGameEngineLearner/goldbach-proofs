import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueApproximation.NameIsRat
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.DropMaps

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory

namespace SubringArithmeticCondition_8

section Word
variable [Arithmetic.ScaleRegime.subringInProof] {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ}

theorem matrixNeNatAbs (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀) (c : ℕ) [Arithmetic.ScaleRegime.Bd (C : ℝ)]
    (hAddLeArithmetic : 36 * c + 183 ≤ Arithmetic.ScaleRegime.subringInProof.be) : ∃ C' : ℕ, C' = 36 * c + 183 ∧ (∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2,
    ∀ (𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s) {q q' : ℕ} (B : Box q q') (z : A.M.F) (R D : ℝ) (valueNonpos : ∀ p, (𝒮 p).W.M.F)
    (θ : ℝ≥0), 2 ≤ q → 2 ≤ q' → Real.log q + Real.log q' ≤ (Arithmetic.ScaleRegime.sumIffAeval s) ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, IsFixedByStabilizer (pairVariables B.X B.Y) (valueNonpos p)) → (θ : ℝ) ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * (Arithmetic.ScaleRegime.sumIffAeval s) ^ 2) (3 * D + s.lam ^ C') ∧ EvalGtNcardCondition (s.tiImpl c) fun p =>
      dist (B.g 6 • A.reduceFiltration p.1 w) ((𝒮 p).evalEqZero_2 (projFixedByStabilizer B.submoduleZMod_5 (countableAlgebraicNumbers θ B (valueNonpos p)))) ≤
          3 * dist (A.reduceFiltration p.1 z) ((𝒮 p).evalEqZero_2 (valueNonpos p)) + 20 ∧
        radius (polynomialIff (countableAlgebraicNumbers θ B (valueNonpos p))) ≤ 3 * dist (A.reduceFiltration p.1 z) ((𝒮 p).evalEqZero_2 (valueNonpos p)) + 20) := by
  obtain ⟨C₁, hArithmetic_2, pre⟩ := Arithmetic.ScaleRegime.existsSubIffIsRat hA h₀ (c + 3) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  obtain ⟨C₂, hArithmeticLogBound, proj⟩ := Arithmetic.ScaleRegime.bLeIsRat (n := n) hA h₀ (c + 3) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  set m := C₁ + C₂
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [pre,
    proj,
    Arithmetic.ScaleRegime.isRelPrimeBind (n := n) hA h₀ (c + 3) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.submoduleBound_4 h₀,
    Arithmetic.ScaleRegime.cLeLam 18 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.aevalIdentity_9 1 2 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.evalEqDep 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.lamBound 3 m (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.cBound 2 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.lamBound_4 5 0 c (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.antitoneStrictBound]
    with s pre proj isRelPrimeBind idealLeOne hl tendstoGtCoeff ht hm hJImpl small ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D valueNonpos θ hq hq' partitionEntropy hz hR hD fix hθ
  clear hAddLeArithmetic hArithmetic_2 hArithmeticLogBound
  have h1 : 1 ≤ s.lam := by linarith
  have finrankEqSubmodule : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have hOneBound_28 : s.tiImpl (c + 3) ≤ 1 := by simpa [Sc.tiImpl] using anti (Nat.zero_le (c + 3))
  have realInProof_90 : 5 * s.tiImpl (c + 3) ≤ s.tiImpl c := by
    rw [pow_zero, mul_one] at small
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₂ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨finrankEqSubmodule (by omega), finrankEqSubmodule (by omega), by positivity⟩
  have low : 18 ≤ s.lam * (Arithmetic.ScaleRegime.sumIffAeval s) ^ 2 := hl.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht))
  have range : 3 * R + 3 * s.lam * (Arithmetic.ScaleRegime.sumIffAeval s) ^ 2 ≤ s.lam ^ (c + 3) := by
    nlinarith [step c, step (c + 2), finrankEqSubmodule (show c + 1 ≤ c + 2 by omega), finrankEqSubmodule (show 2 ≤ c + 2 by omega),
      mul_le_mul_of_nonneg_left tendstoGtCoeff (show 0 ≤ s.lam by linarith), pow_nonneg (show 0 ≤ s.lam by linarith) c]
  have height : 3 * D + 3 * s.lam ^ m ≤ 2 * s.J ^ 2 := by nlinarith
  rw [← Lift.logIdentity_7 B hq hq'] at partitionEntropy
  obtain ⟨v, hPreArithmetic_2, -, hPreArithmetic⟩ := pre (fun i => B.g (toNNRealSubmodule i) • z) R D B.I θ (fun _ => hz.g hA _)
    (hR.trans (finrankEqSubmodule (by omega))) hD partitionEntropy hθ
  obtain ⟨u, hProjSubmoduleSize, -, hProjSubmoduleSize_2⟩ := proj 𝒮 (submoduleSize B.I) v _ _ (fun p => hZImpl p.1 (fun i => (toNNRealSubmodule i : ℤ))
    (fun i => B.g (toNNRealSubmodule i) • valueNonpos p) 6 ⊞₂ θ • negCoordinateFiltration (𝒮 p).W B.I) (submoduleSize_4 _).1 hPreArithmetic_2 (by linarith) (by linarith)
  have hLocIdentity_3 : Loc B.submoduleZMod_5 := Loc.locInProof ⟨_, dependsOnCoord q B.naturalInProof_3⟩ _
  obtain ⟨w, submoduleCondition_67, -, hBoxRat⟩ := proj 𝒮 B.submoduleZMod_5 u _ _ (fun p => countableAlgebraicNumbers θ B (valueNonpos p)) hLocIdentity_3 hProjSubmoduleSize (by linarith) (by linarith)
  have hArithmeticIdentity_3 := isRelPrimeBind 𝒮 u _ _ (fun p => countableAlgebraicNumbers θ B (valueNonpos p)) hProjSubmoduleSize (by linarith) (by linarith)
  refine ⟨(B.g 6)⁻¹ • w, (submoduleCondition_67.g hA _).mono (by linarith) (by linarith [step m]),
    (((hPreArithmetic.depGt hProjSubmoduleSize_2).depGt hBoxRat).depGt hArithmeticIdentity_3).mono (by linarith [pos (c + 3)]) ?_⟩
  rintro p ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
  have h₁ := h₁ fun i => (𝒮 p).evalEqZero_2 (B.g (toNNRealSubmodule i) • valueNonpos p)
  rw [← Lift.labelMonoGt B hq hq' (idealLeOne p) _ (fix p), LamDenseIsDenseLamData.coneIdentityMatrixEq, LamDenseIsDenseLamData.isometryDistEqEq, LamDenseIsDenseLamData.submoduleIdentity_10,
    LamDenseIsDenseLamData.appIncGt _ (injectiveGtAlgebraicClosure (idealLeOne p))] at h₂
  have lab : ∀ g : mixedRenamingGroup, dist (A.reduceFiltration p.1 (g • z)) ((𝒮 p).evalEqZero_2 (g • valueNonpos p)) = dist (A.reduceFiltration p.1 z) ((𝒮 p).evalEqZero_2 (valueNonpos p)) :=
    fun g => by rw [resIdentity_7, LamDenseIsDenseLamData.appMapTopEq, _root_.dist_smul]
  simp only [lab, Fin.sum_univ_three] at h₁
  have h₂ := h₂.trans (add_le_add_left h₁ _)
  rw [resIdentity_7, smul_inv_smul]
  exact ⟨by linarith, by linarith [pos (c + 3)]⟩
end Word

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {s : Sc} {n : ℕ}

omit [Fact p.Prime] in
theorem polynomialIdentityIdentity_20 {m : ℕ} (h : m ≤ n) (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) (c : ℤ) :
    lowDigits p m ∘ isHomogeneousMemAlgebraMap E₁ E₂ c = isHomogeneousMemAlgebraMap (lowDigits p m ∘ E₁) (lowDigits p m ∘ E₂) c := by
  have hr : ∀ x : ZMod (p ^ n), lowDigits p m x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) x := fun x => by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, lowDigits]
  funext ω
  simp only [Function.comp, isHomogeneousMemAlgebraMap, hr, map_add, map_mul, map_intCast]

theorem locEqSubmodule_2 {m : ℕ} [NeZero m] {E : MixedSampleSpace → ZMod m} {V : MixedSampleSpace → ℤ} (hE : Loc E) (hV : Loc V) (g : mixedRenamingGroup) :
    eventProbability (fun ω => moveVar g E ω ≠ submoduleInProof_2 m (moveVar g V) ω) = eventProbability (fun ω => E ω ≠ submoduleInProof_2 m V ω) :=
  locIdentity_2 g (AbsSubLeExpectEqSumDivCardTheory.locGt hE hV fun e v => e ≠ (v : ZMod m))

theorem distLeLam_5 (padicNormInProof : PrimeNeZeroCondition_25) {submoduleInProof_29 : ResidueGaussianGeometry p} {lam η : ℝ} (S : LamDenseIsDenseLamData submoduleInProof_29 n lam η) {m : ℕ}
    [NeZero m] {X : MixedSampleSpace → ZMod m} (hX : IsUniformLocal X) {i : ℕ} (hi : i ≤ n) {x : PrimePowerFiltrationRule S.W i} (hx : Eqv x)
    {E₀ : MixedSampleSpace → ZMod (p ^ n)} (h₀ : FilterPrimesPrimesCondition s E₀ (lieLeNorm X)) (r : submoduleInProof_29.M.F) (e : ℝ) : ∃ a : S.W.M.F, IsFixedByStabilizer X a ∧
      ((∀ E, FilterPrimesPrimesCondition s E (lieLeNorm X) → dist r (S.evalEqZero_2 (x.up n E)) ≤ e) → dist r (S.evalEqZero_2 a) ≤ e) := by
  have ex : Eqv fun F : MixedSampleSpace → ZMod (p ^ n) => x (lowDigits p i ∘ F) := hx.comp (polynomialIdentityZMod hi)
  refine ⟨projFixedByStabilizer X (x.up n E₀), submoduleMatrix_11 _ _, fun H => padicNormInProof S hX.1 h₀.1.1 (ex.aevalEqU h₀.1) fun g hg => ?_⟩
  rw [ex g E₀ h₀.1]
  exact H _ (locInProof_7 h₀ hX.1 (shareInProof X) hg)

variable {W : ResidueGaussianGeometry p} [W.IsDense] {q q' : ℕ} [NeZero q] [NeZero q']

omit [W.IsDense] in
theorem submoduleMatrix_98 {j : ℕ} {y : PrimePowerFiltrationRule W (j + 1)} {y' : PrimePowerFiltrationRule W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))} (hE : IsUniformLocal (pairVariables E E₂)) (v : Fin 3) :
    IsFixedByStabilizer (pairVariables E E₂) (y (isHomogeneousMemAlgebraMap E E₂ ((toNNRealSubmodule v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂) :=
  submoduleMatrixGt ((hy.aevalEqU (shiftZMod hE _).computableGt).mono fun ω ω' h => by
      simp only [isHomogeneousMemAlgebraMap, Prod.mk.injEq] at h ⊢
      rw [h.1, h.2])
    (((hy'.comp (polynomialIdentityZMod (Nat.le_succ j))).aevalEqU hE.snd).mono (ENNRealIsDenseTheory.submoduleInjective_2 _ _))

theorem eqvIdentity (hp : 7 ≤ p) {j : ℕ} (θ : ℝ≥0) {y : PrimePowerFiltrationRule W (j + 1)} {y' : PrimePowerFiltrationRule W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))} (hE : IsUniformLocal (pairVariables E E₂)) (g : mixedRenamingGroup) :
    g • eqvInProof_7 θ y y' E E₂ = eqvInProof_7 θ y y' (moveVar g E) (moveVar g E₂) := by
  rw [eqvInProof_7, eqvInProof_7, submoduleLocGt hp hE.1 (submoduleMatrix_98 hy hy' hE) θ g]
  congr 1
  funext v
  rw [isometrySmulLipschitzWithEq, hy g _ (shiftZMod hE _).computableGt, (hy'.comp (polynomialIdentityZMod (Nat.le_succ j))) g _ hE.snd]
  rfl

theorem genEqAeval (uXYInProof : SubmoduleIndepCondition_2) (B : Box q q') (hs : PairFilterLogUpdateCommData s (p ^ n) q q') (hp : 7 ≤ p) {j : ℕ}
    (hj : j < n) {θ : ℝ≥0} {y : PrimePowerFiltrationRule W (j + 1)} {y' : PrimePowerFiltrationRule W j} (hy : Eqv y) (hy' : Eqv y') {a a' : W.M.F} {e : ℝ}
    (ha : ∀ E, FilterPrimesPrimesCondition s E (lieLeNorm B.X) → dist a (y.up n E) ≤ 2 * e) (ha' : ∀ E, FilterPrimesPrimesCondition s E (lieLeNorm B.Y) → dist a' (y'.up n E) ≤ 2 * e)
    (hfaImpl : IsFixedByStabilizer B.X a) (hfa' : IsFixedByStabilizer B.Y a') {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E)
    (hEX : eventProbability (fun ω => E ω ≠ submoduleInProof_2 _ (lieLeNorm B.submoduleZMod_5) ω) ≤ s.J⁻¹ ^ 4 / 2) :
    ∃ (g : mixedRenamingGroup) (E₂ : MixedSampleSpace → ZMod (p ^ n)), moveVar g B.submoduleZMod_5 = B.submoduleZMod_5 ∧ IsUniformLocal (pairVariables (moveVar g E) E₂) ∧
      Indep B.Y (pairVariables (moveVar g E) B.submoduleZMod_5) ∧ Indep E₂ (pairVariables (moveVar g E) B.submoduleZMod_5) ∧
      dist (countableAlgebraicNumbers θ B (a ⊞₂ a')) (eqvInProof_7 θ y y' (lowDigits p (j + 1) ∘ moveVar g E) (lowDigits p (j + 1) ∘ E₂)) ≤ 12 * e := by
  have hSupportEqSumLeCardNsmul := hs.submoduleZMod_18 B 6
  obtain ⟨g, hg, hi₁⟩ := uXYInProof (T := submoduleZMod_4 B 6) (Z := B.Y) (E := E) hSupportEqSumLeCardNsmul.pEqZero hE.1
  obtain ⟨H, hH, hAevalEqZero_4⟩ := hs.subMemQ B.Y hSupportEqSumLeCardNsmul.snd
  obtain ⟨g₂, hg₂, hi₂⟩ := uXYInProof (T := B.Y) (Z := pairVariables (moveVar g E) (submoduleZMod_4 B 6)) (E := H) hi₁.symm hH.1
  set E₁ := moveVar g E
  set E₂ := moveVar g₂ H
  have hIndepIdentity_5 : Indep E₂ (pairVariables E₁ (submoduleZMod_4 B 6)) := ENNRealIsDenseTheory.indepInProof_3 hi₂ (ENNRealIsDenseTheory.submoduleInjective _ _)
  have hUXY_2 : IsUniformLocal (pairVariables E₁ E₂) :=
    indepIff.2 ⟨hE.locInProof g, hH.locInProof g₂, (ENNRealIsDenseTheory.indepInProof_2 hIndepIdentity_5 (ENNRealIsDenseTheory.submoduleInjective _ _)).symm⟩
  have locInProof_4 := hs.locInProof_22 B
  have hLocIdentity_3 : Loc (lieLeNorm (submoduleZMod_4 B 6)) := hSupportEqSumLeCardNsmul.computableGt.1.rootSharpMordellConjecture (shareInProof _)
  have h₁ : eventProbability (fun ω => E₁ ω ≠ submoduleInProof_2 _ (lieLeNorm (submoduleZMod_4 B 6)) ω) ≤ s.J⁻¹ ^ 4 / 2 := by
    have := locEqSubmodule_2 hE.1 hLocIdentity_3 g
    rw [show moveVar g (lieLeNorm (submoduleZMod_4 B 6)) = lieLeNorm (moveVar g (submoduleZMod_4 B 6)) from rfl, show moveVar g (submoduleZMod_4 B 6) = submoduleZMod_4 B 6 from hg] at this
    exact this.trans_le hEX
  have h₂ : eventProbability (fun ω => E₂ ω ≠ submoduleInProof_2 _ (lieLeNorm B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5 := by
    have := locEqSubmodule_2 hH.1 locInProof_4 g₂
    rw [show moveVar g₂ (lieLeNorm B.Y) = lieLeNorm (moveVar g₂ B.Y) from rfl, hg₂] at this
    exact this.trans_le hAevalEqZero_4
  have share := hs.share
  have j0Impl : 0 ≤ s.J⁻¹ ^ 5 := hs.powNonneg
  have hLamSubmoduleIdentity : FilterPrimesPrimesCondition s E₂ (lieLeNorm B.Y) := ⟨hH.locInProof g₂, h₂.trans (by linarith)⟩
  have hjn : j + 1 ≤ n := hj
  have eyImpl : Eqv fun F : MixedSampleSpace → ZMod (p ^ n) => y (lowDigits p (j + 1) ∘ F) := hy.comp (polynomialIdentityZMod hjn)
  have label : ∀ v : Fin 3, dist (B.g (toNNRealSubmodule v) • (a ⊞₂ a'))
      (y (isHomogeneousMemAlgebraMap (lowDigits p (j + 1) ∘ E₁) (lowDigits p (j + 1) ∘ E₂) ((toNNRealSubmodule v : ℤ) - 6)) ⊞₂ y'.up (j + 1) (lowDigits p (j + 1) ∘ E₂)) ≤
        4 * e := fun v => by
    set F := isHomogeneousMemAlgebraMap E₁ E₂ ((toNNRealSubmodule v : ℤ) - 6)
    have hF : FilterPrimesPrimesCondition s F (lieLeNorm (submoduleZMod_4 B (toNNRealSubmodule v))) := by
      refine ⟨(shiftZMod hUXY_2 _).computableGt, ?_⟩
      refine (ENNRealIsDenseTheory.addBound_5 (ENNRealIsDenseTheory.addBound_10 (ENNRealIsDenseTheory.addBound_10 h₁ h₂) (hs.submoduleZModLePow B le_rfl))
        (hs.submoduleZModLePow B (revertNeZeroLe v)) fun ω e₁ e₂ => ?_).trans (by linarith)
      simp only [not_or, not_not, submoduleInProof_2] at e₁ e₂ ⊢
      simp only [F, isHomogeneousMemAlgebraMap, e₁.1.1, e₁.1.2, e₁.2, e₂]
      push_cast
      ring
    have back := ha _ (hs.submoduleZModLoc B hF)
    have hu : IsUniformLocal (moveVar (B.g (toNNRealSubmodule v))⁻¹ F) := hF.1.locInProof _
    rw [← _root_.dist_smul (B.g (toNNRealSubmodule v)), eyImpl _ _ hu, zIdentity_7] at back
    rw [isometrySmulLipschitzWithEq, hfa' _ (B.mvPolynomialInl_2 _), ← polynomialIdentityIdentity_20 hjn]
    have up' : y'.up (j + 1) (lowDigits p (j + 1) ∘ E₂) = y'.up n E₂ := by
      simp only [PrimePowerFiltrationRule.up]
      congr 1
      funext ω
      exact polynomialIdentityIdentity_5 (Nat.le_succ j) hjn _
    rw [up']
    exact (distBound _ _ _ _).trans (by linarith [ha' E₂ hLamSubmoduleIdentity])
  have hSubmoduleZModEqIndep : IsUniformLocal (pairVariables (lowDigits p (j + 1) ∘ E₁) (lowDigits p (j + 1) ∘ E₂)) := PrimeCharPCondition_3.polynomialIdentity_8 hjn hjn hUXY_2
  have algebraMapIdentity_40 : ∀ v : Fin 3, IsFixedByStabilizer (pairVariables B.X B.Y) (B.g (toNNRealSubmodule v) • (a ⊞₂ a')) := fun v =>
    smulMono B (submoduleMatrixGt (hfaImpl.mono (ENNRealIsDenseTheory.submoduleInjective _ _)) (hfa'.mono (ENNRealIsDenseTheory.submoduleInjective_2 _ _))) _
  refine ⟨g, E₂, hg, hUXY_2, hi₁.symm, hIndepIdentity_5, ?_⟩
  have evalBoundInProof := distBound_42 hp (B.valuationIdentity_2 hs.two hs.vIdentity_2).1 hSubmoduleZModEqIndep.1 algebraMapIdentity_40 (submoduleMatrix_98 hy hy' hSubmoduleZModEqIndep) θ
  simp only [Fin.sum_univ_three] at evalBoundInProof
  exact evalBoundInProof.trans (by linarith [label 0, label 1, label 2])

end Prime
end SubringArithmeticCondition_8
open SubringArithmeticCondition_8

set_option maxRecDepth 2048 in
theorem accAdm (resInProof_18 : SubringSubmoduleCondition) (resInProof_19 : SubringBMembershipCondition) (resInProof_21 : SubmoduleIndepCondition_2)
    (uXYInProof_2 : PrimeNeZeroCondition_25) : SubringArithmeticCondition_8 := by
  intro K A d C n acc s hn h10Impl hC 𝒮 k j B θ v v' R D ς e y y₄ y' hA adm hk hk' hj hθ hvImpl hv' hR hD he heqv hCutEqMin
    hX hY
  obtain ⟨C₁, rfl, box⟩ := Arithmetic.ScaleRegime.isRatBound (C₀ := 10) hA le_rfl 2 (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  obtain ⟨C₂, rfl, aMemSubmodule⟩ := matrixNeNatAbs (n := n) (C₀ := 10) hA le_rfl 2 (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  obtain ⟨box, aMemSubmodule, sizes, idealLeOne, hl, ht, hJImpl, small, -, -, pos, anti⟩ := Arithmetic.ScaleRegime.iffSubIffSubring.1
    (box.and <| aMemSubmodule.and <| (Arithmetic.ScaleRegime.kLtPow n le_rfl).and <| (Arithmetic.ScaleRegime.submoduleBound_4 le_rfl).and <|
      (Arithmetic.ScaleRegime.cLeLam 3 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))).and <|
      (Arithmetic.ScaleRegime.evalEqDep 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))).and <|
      (Arithmetic.ScaleRegime.lamBound 3 8 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))).and <|
      (Arithmetic.ScaleRegime.lamBound_4 2 0 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))).and Arithmetic.ScaleRegime.antitoneStrictBound) s adm.ok
  obtain ⟨-, -, -, -, -, -, mvPolynomialLePow_2, differentiableOnEqExp⟩ := resInProof_19 adm
  have hjn : j + 1 ≤ n := hj
  have h1 : 1 ≤ s.lam := by linarith
  have hJ1 : 1 ≤ s.J := by nlinarith [one_le_pow₀ (n := 8) h1]
  have sz : ∀ p : submoduleInProof_12 10 s.J, PairFilterLogUpdateCommData s (((p.1 : ℕ)) ^ n) (s.logHeightLeFinrank_2 n 10 k) (s.logHeightLeFinrank_2 n 10 1) := fun p => sizes p 1 k le_rfl (by omega)
  have two := Sc.leAddLeftLamIdentityLe s n 10 k
  have vIdentity_2 := Sc.leAddLeftLamIdentityLe s n 10 1
  have uXY := B.valuationIdentity_2 two vIdentity_2
  have hat : ∀ p : submoduleInProof_12 10 s.J, 2 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 / 2 := fun p => by
    linarith [(sz p).share, (sz p).powNonneg]
  have mono : Monotone fun i => (s.logHeightLeFinrank_2 n 10 i : ℝ) := monotone_nat_of_le_succ fun i => by
    have := mvPolynomialLePow_2 i
    have : (1 : ℝ) ≤ s.J ^ 45 := one_le_pow₀ hJ1
    nlinarith [(s.logHeightLeFinrank_2 n 10 i).cast_nonneg (α := ℝ)]
  have hLogNonneg : 0 ≤ Real.log (size n s 0) := Real.log_nonneg (by exact_mod_cast (Sc.leAddLeftLamIdentityLe s n 10 _).trans' one_le_two)
  have existsNeZeroInjective : Real.log (s.logHeightLeFinrank_2 n 10 k) + Real.log (s.logHeightLeFinrank_2 n 10 1) ≤ Arithmetic.ScaleRegime.sumIffAeval s ^ 2 := by
    have l₁ := Real.log_le_log (by show (0 : ℝ) < s.logHeightLeFinrank_2 n 10 k; exact_mod_cast (show 0 < s.logHeightLeFinrank_2 n 10 k by omega)) (mono (show k ≤ 3 * n + 51 - 0 by omega))
    have l₂ := Real.log_le_log (by show (0 : ℝ) < s.logHeightLeFinrank_2 n 10 1; exact_mod_cast (show 0 < s.logHeightLeFinrank_2 n 10 1 by omega)) (mono (show 1 ≤ 3 * n + 51 - 0 by omega))
    have : (1 : ℝ) ≤ n := by exact_mod_cast adm.order
    nlinarith
  have cenImpl : ∀ p : submoduleInProof_12 10 s.J, ∃ a : (𝒮 p).W.M.F, IsFixedByStabilizer B.X a ∧ ((∀ E, FilterPrimesPrimesCondition s E (lieLeNorm B.X) →
      dist (A.reduceFiltration p.1 v) ((𝒮 p).evalEqZero_2 ((y p).up n E)) ≤ e) → dist (A.reduceFiltration p.1 v) ((𝒮 p).evalEqZero_2 a) ≤ e) := fun p => by
    obtain ⟨E₀, distInProof_12, hpr⟩ := (sz p).mulEqCard B.X uXY.computableGt
    exact distLeLam_5 uXYInProof_2 (𝒮 p) uXY.computableGt hjn (heqv p).1 ⟨distInProof_12, hpr.trans (by linarith [(sz p).share, (sz p).powNonneg])⟩ _ e
  have hCIdentity_2 : ∀ p : submoduleInProof_12 10 s.J, ∃ a : (𝒮 p).W.M.F, IsFixedByStabilizer B.Y a ∧ ((∀ E, FilterPrimesPrimesCondition s E (lieLeNorm B.Y) →
      dist (A.reduceFiltration p.1 v') ((𝒮 p).evalEqZero_2 ((y' p).up n E)) ≤ e) → dist (A.reduceFiltration p.1 v') ((𝒮 p).evalEqZero_2 a) ≤ e) := fun p => by
    obtain ⟨E₀, distInProof_12, hpr⟩ := (sz p).subMemQ B.Y uXY.snd
    exact distLeLam_5 uXYInProof_2 (𝒮 p) uXY.snd hj.le (heqv p).2 ⟨distInProof_12, hpr.trans (by linarith [(sz p).share, (sz p).powNonneg])⟩ _ e
  choose a fa sumLeMul using cenImpl
  choose a' fa' na' using hCIdentity_2
  have subringInProof_8 : ∀ p, IsFixedByStabilizer (pairVariables B.X B.Y) (a p ⊞₂ a' p) := fun p =>
    submoduleMatrixGt ((fa p).mono (ENNRealIsDenseTheory.submoduleInjective _ _)) ((fa' p).mono (ENNRealIsDenseTheory.submoduleInjective_2 _ _))
  have l2Impl : 9 ≤ s.lam ^ 2 := by nlinarith
  have IdealCondition : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ1 (by norm_num)
  obtain ⟨z, hBoxHv_2, -, hBoxHv⟩ := box v v' R R D D hvImpl hv' (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨w, submoduleCondition_67, hTwoVIdentity⟩ := aMemSubmodule 𝒮 B z _ _ (fun p => a p ⊞₂ a' p) θ two vIdentity_2 existsNeZeroInjective hBoxHv_2 (by nlinarith)
    (by rw [show 3 * 2 + 2 = 8 from rfl]; linarith) subringInProof_8 hθ
  have lt := one_le_pow₀ (n := 2) ht
  have dimInProof_3 : s.lam ^ 9 ≤ s.lam ^ 255 := pow_le_pow_right₀ h1 (by norm_num)
  have hlam : 0 ≤ s.lam := zero_le_one.trans h1
  refine ⟨B.g 6 • w,
    fun p => projFixedByStabilizer B.submoduleZMod_5 (countableAlgebraicNumbers θ B (a p ⊞₂ a' p)),
    (submoduleCondition_67.g hA _).mono ?_ ?_, fun p => submoduleMatrix_11 _ _,
    (((hBoxHv.depGt hTwoVIdentity).depGt hX).depGt hY).mono
      (by rw [pow_zero, mul_one] at small; linarith) fun p ⟨⟨⟨hz, hw⟩, hx⟩, hy⟩ => ?_⟩
  · nlinarith only [mul_le_mul hl lt (by norm_num) hlam]
  · rw [show 3 * 2 + 2 = 8 from rfl, show 36 * 2 + 183 = 255 from rfl]
    nlinarith only [pow_succ s.lam 8, dimInProof_3,
      mul_le_mul_of_nonneg_left hl (pow_nonneg hlam 8)]
  have bsInProof : s.tiImpl 2 ≤ 1 := by simpa [Sc.tiImpl] using anti (Nat.zero_le 2)
  have totalDegreeEqElim : dist (A.reduceFiltration p.1 z) ((𝒮 p).evalEqZero_2 (a p ⊞₂ a' p)) ≤ 2 * e + 1 := by
    rw [LamDenseIsDenseLamData.coneIdentityMatrixEq]
    linarith [dist_triangle (A.reduceFiltration p.1 z) (A.reduceFiltration p.1 v ⊞₂ A.reduceFiltration p.1 v') ((𝒮 p).evalEqZero_2 (a p) ⊞₂ (𝒮 p).evalEqZero_2 (a' p)),
      distBound (A.reduceFiltration p.1 v) (A.reduceFiltration p.1 v') ((𝒮 p).evalEqZero_2 (a p)) ((𝒮 p).evalEqZero_2 (a' p)), sumLeMul p hx, na' p hy]
  have hy4Impl := (hCutEqMin p)
  have boundedDegreePolynomial : ∀ E, FilterPrimesPrimesCondition s E (lieLeNorm B.X) → dist (a p) ((y p).up n E) ≤ 2 * e := fun E hE => by
    rw [← LamDenseIsDenseLamData.distIdentity_8 (𝒮 p)]
    linarith [dist_triangle_left ((𝒮 p).evalEqZero_2 (a p)) ((𝒮 p).evalEqZero_2 ((y p).up n E)) (A.reduceFiltration p.1 v), hx E hE, sumLeMul p hx,
      dist_comm (A.reduceFiltration p.1 v) ((𝒮 p).evalEqZero_2 (a p))]
  have hAddEqZero_2 : ∀ E, FilterPrimesPrimesCondition s E (lieLeNorm B.Y) → dist (a' p) ((y' p).up n E) ≤ 2 * e := fun E hE => by
    rw [← LamDenseIsDenseLamData.distIdentity_8 (𝒮 p)]
    linarith [dist_triangle_left ((𝒮 p).evalEqZero_2 (a' p)) ((𝒮 p).evalEqZero_2 ((y' p).up n E)) (A.reduceFiltration p.1 v'), hy E hE, na' p hy,
      dist_comm (A.reduceFiltration p.1 v') ((𝒮 p).evalEqZero_2 (a' p))]
  have isOpenMemTarget := fun E : MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n) => genEqAeval (E := E) resInProof_21 B (sz p) (idealLeOne p) hj (θ := θ) (heqv p).1 (heqv p).2 boundedDegreePolynomial hAddEqZero_2 (fa p) (fa' p)
  refine ⟨?_, fun E' E₂' hEImpl => ?_, fun E hE hpr => ?_⟩
  · rw [resIdentity_7]
    exact hw.1.trans (by linarith)
  · obtain ⟨E₀, distInProof_12, hpr⟩ := (sz p).mulEqCard (submoduleZMod_4 B 6) ((sz p).submoduleZMod_18 B 6).computableGt
    obtain ⟨g, E₂, -, hSubmoduleZModEqIndep, -, -, hn⟩ := isOpenMemTarget E₀ distInProof_12 (hpr.trans (hat p))
    obtain ⟨h, rfl, rfl⟩ := IsUniformLocal.residualByPowEqDecayLog (PrimeCharPCondition_3.polynomialIdentity_8 hjn hjn hSubmoduleZModEqIndep) hEImpl
    rw [← eqvIdentity (idealLeOne p) θ (heqv p).1 (heqv p).2 (PrimeCharPCondition_3.polynomialIdentity_8 hjn hjn hSubmoduleZModEqIndep), (polynomialIffIdentity _ _).1]
    linarith [distBound_16 (eqvInProof_7 θ (y p) (y' p) (lowDigits (p.1 : ℕ) (j + 1) ∘ moveVar g E₀) (lowDigits (p.1 : ℕ) (j + 1) ∘ E₂))
      (countableAlgebraicNumbers θ B (a p ⊞₂ a' p)), dist_comm (eqvInProof_7 θ (y p) (y' p) (lowDigits (p.1 : ℕ) (j + 1) ∘ moveVar g E₀) (lowDigits (p.1 : ℕ) (j + 1) ∘ E₂))
      (countableAlgebraicNumbers θ B (a p ⊞₂ a' p)), hw.2]
  · obtain ⟨g, E₂, hg, hSubmoduleZModEqIndep, iY, hIndepIdentity_5, hn⟩ := isOpenMemTarget E hE hpr
    have mvPolynomialInProof_95 := PrimeCharPCondition_3.polynomialIdentity_8 hjn hjn hSubmoduleZModEqIndep
    have hu : IsFixedByStabilizer (pairVariables B.Y (submoduleZMod_4 B 6)) (countableAlgebraicNumbers θ B (a p ⊞₂ a' p)) := by
      have : IsFixedByStabilizer (submoduleSize B.I) (countableAlgebraicNumbers θ B (a p ⊞₂ a' p)) := by
        rw [Lift.labelMonoGt B two vIdentity_2 (idealLeOne p) θ (subringInProof_8 p)]
        exact submoduleMatrix_11 _ _
      exact this.mono (ENNRealIsDenseTheory.zInProof_2 (B.submoduleSize_2 two vIdentity_2).2 (submoduleZMod_47 B 6))
    have hc := (submoduleLoc (idealLeOne p) mvPolynomialInProof_95.1 (submoduleMatrix_98 (heqv p).1 (heqv p).2 mvPolynomialInProof_95) θ).mono
      (ENNRealIsDenseTheory.zInProof (ENNRealIsDenseTheory.submoduleInjective_2 _ _) (ENNRealIsDenseTheory.submoduleInjective _ _))
    have hSubmoduleInjectiveIdentity_2 := eqvEq iY (ENNRealIsDenseTheory.submoduleInjective_2 _ _) hu
    have hPolynomialIdentityIdentity := eqvEq (E := lowDigits (p.1 : ℕ) (j + 1) ∘ moveVar g E) (V := lowDigits (p.1 : ℕ) (j + 1) ∘ E₂) (ENNRealIsDenseTheory.indepInProof_3 hIndepIdentity_5 fun ω ω' h => congrArg (lowDigits (p.1 : ℕ) (j + 1)) h)
      (fun ω ω' h => congrArg (lowDigits (p.1 : ℕ) (j + 1)) (congrArg Prod.fst h)) hc
    have e4 : Eqv fun F : MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n) => y₄ p (lowDigits (p.1 : ℕ) (j + 1) ∘ F) := (hCutEqMin p).1.comp (polynomialIdentityZMod hjn)
    have key : dist (projFixedByStabilizer B.submoduleZMod_5 (countableAlgebraicNumbers θ B (a p ⊞₂ a' p))) (y₄ p (lowDigits (p.1 : ℕ) (j + 1) ∘ moveVar g E)) ≤ 12 * e := by
      rw [(hCutEqMin p).2 _ _ mvPolynomialInProof_95, ← hSubmoduleInjectiveIdentity_2, eqvInProof_7, ← hPolynomialIdentityIdentity]
      exact (distBound_12 _ _ _).trans hn
    rw [← _root_.dist_smul g, submoduleMatrix_11 _ _ g hg]
    exact (e4 g E hE).symm ▸ key
end Arithmetic.E.DenseGeometryEstimates
