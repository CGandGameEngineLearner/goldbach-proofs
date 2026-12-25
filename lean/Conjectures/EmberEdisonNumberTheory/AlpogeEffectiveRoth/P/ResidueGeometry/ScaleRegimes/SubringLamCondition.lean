module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.UnipotentAveraging.LamBox
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.MulIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction ENNRealIsDenseTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {Γ Δ : Type}

namespace ShareDistSmulTheory
section PrimeNeZeroCondition
variable {m : ℕ} [NeZero m] {E₁ E₂ : MixedSampleSpace → ZMod m}
omit [NeZero m] in
theorem shiftZMod_2 {Z : MixedSampleSpace → Δ} (h₁ : IsDeterminedBy E₁ Z) (h₂ : IsDeterminedBy E₂ Z) (s : ℤ) : IsDeterminedBy (isHomogeneousMemAlgebraMap E₁ E₂ s) Z :=
  fun ω ω' e => by rw [isHomogeneousMemAlgebraMap, isHomogeneousMemAlgebraMap, h₁ ω ω' e, h₂ ω ω' e]
theorem shiftZMod (h : IsUniformLocal (pairVariables E₁ E₂)) (s : ℤ) : IsUniformLocal (pairVariables (isHomogeneousMemAlgebraMap E₁ E₂ s) E₂) := by
  obtain ⟨u₁, lamSubmodule, i⟩ := indepIff.1 h
  obtain ⟨u, i'⟩ := shift (f := fun ω => (s : ZMod m) * E₂ ω) u₁ i fun _ _ e => congrArg _ e
  exact finTwoArrowEquivLinearIndependent u lamSubmodule i'
omit [NeZero m] in
theorem indepInProof_11 {Z : MixedSampleSpace → Δ} (h : Indep (pairVariables E₁ E₂) Z) (s : ℤ) : Indep (pairVariables (isHomogeneousMemAlgebraMap E₁ E₂ s) E₂) Z :=
  indepInProof_3 h (zInProof (shiftZMod_2 (submoduleInjective _ _) (submoduleInjective_2 _ _) s) (submoduleInjective_2 _ _))
omit [NeZero m] in
theorem addIdentity_87 (V₁ V₂ : MixedSampleSpace → ZMod m) (s : ℤ) : isHomogeneousMemAlgebraMap (fun ω => E₁ ω + V₁ ω) (fun ω => E₂ ω + V₂ ω) s =
    fun ω => isHomogeneousMemAlgebraMap E₁ E₂ s ω + isHomogeneousMemAlgebraMap V₁ V₂ s ω := funext fun ω => by simp only [isHomogeneousMemAlgebraMap]; ring
omit [NeZero m] in
theorem locIdentity_7 (g : mixedRenamingGroup) (s : ℤ) : moveVar g (isHomogeneousMemAlgebraMap E₁ E₂ s) = isHomogeneousMemAlgebraMap (moveVar g E₁) (moveVar g E₂) s := rfl
end PrimeNeZeroCondition

abbrev isDenseSubmodule (θ : ℝ≥0) (y : Fin 3 → W.M.F) : W.M.F := aevalEqRange W θ (hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) y 6)
variable [W.IsDense] (hp : 7 ≤ p)
include hp
theorem submoduleLoc {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, IsFixedByStabilizer Z (y v)) (θ : ℝ≥0) :
    IsFixedByStabilizer Z (isDenseSubmodule θ y) := submoduleMatrix_35 hZImpl (injectiveAlgebraicClosure (injectiveGtAlgebraicClosure hp) hy 6) θ
theorem submoduleLocGt {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, IsFixedByStabilizer Z (y v)) (θ : ℝ≥0) (g : mixedRenamingGroup) :
    g • isDenseSubmodule θ y = isDenseSubmodule θ fun v => g • y v := by
  rw [monoSubsetUnionRightEq g ((injectiveAlgebraicClosure (injectiveGtAlgebraicClosure hp) hy 6).impMono hZImpl), appActGt (injectiveGtAlgebraicClosure hp)]
theorem distBound_42 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (hZImpl : Loc Z) (hZ' : Loc Z') {y y' : Fin 3 → W.M.F}
    (hy : ∀ v, IsFixedByStabilizer Z (y v)) (hy' : ∀ v, IsFixedByStabilizer Z' (y' v)) (θ : ℝ≥0) :
    dist (isDenseSubmodule θ y) (isDenseSubmodule θ y') ≤ ∑ v, dist (y v) (y' v) :=
  (distBound_25 ((injectiveAlgebraicClosure (injectiveGtAlgebraicClosure hp) hy 6).impMono hZImpl) ((injectiveAlgebraicClosure (injectiveGtAlgebraicClosure hp) hy' 6).impMono hZ') θ).trans
    (distBound_19 p (injectiveGtAlgebraicClosure hp) y y' 6)
theorem distBound_92 {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, IsFixedByStabilizer Z (y v)) (θ : ℝ≥0) (g : mixedRenamingGroup) :
    dist (g • isDenseSubmodule θ y) (isDenseSubmodule θ y) ≤ ∑ v, dist (g • y v) (y v) := by
  rw [submoduleLocGt hp hZImpl hy]
  exact distBound_42 hp (hZImpl.locInProof g) hZImpl (fun v => (hy v).smul g) hy θ

omit hp [W.IsDense] in
theorem exactsDiffHj [NeZero p] {n : ℕ} {lam η : ℝ} {T : TowerConstantsImpl W n lam η} {j : ℕ} (hj : j < n)
    {r : (MixedSampleSpace → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1)) : IsCenteredEquivariant r ∧ Le r (entropyFiltration W) := by
  rcases hr with rfl | rfl
  exacts [⟨T.eqvReflInd j hj, T.valuationLeOne_2 j hj⟩, ⟨T.eqvReflSubmoduleMatrix _ hj, T.diffHj _ hj⟩]
end ShareDistSmulTheory
open ShareDistSmulTheory

variable [NeZero p] [W.IsDense] {n : ℕ} {lam η : ℝ} {T : TowerConstantsImpl W n lam η}
theorem lamToNNReal (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {r : (MixedSampleSpace → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂)) {Z : MixedSampleSpace → Δ} (hi : Indep (pairVariables E₁ E₂) Z)
    {y : Fin 3 → W.M.F} (hy : ∀ v, IsFixedByStabilizer Z (y v)) (σ : mixedRenamingGroup) {δ : ℝ} :
    let x := fun v : Fin 3 => lam.toNNReal • r (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v)) ⊞₂ lam.toNNReal • T.G j E₂
    let spanUniv_3 := aevalEqRange W (toNNRealSubmodule_3 η lam) (hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) y 6)
    let Φ := T.q j (isHomogeneousMemAlgebraMap E₁ E₂ 6) ⊞₂ hiN η lam • T.G j E₂
    ∑ v, dist (σ • (x v ⊞₂ y v)) (x v ⊞₂ y v) ≤ δ → dist (σ • (Φ ⊞₂ spanUniv_3)) (Φ ⊞₂ spanUniv_3) ≤
      δ + 2 * √(2 * (∑ v, radius (x v) + toNNRealSubmodule_3 η lam * √(H (pairVariables E₁ E₂))) * radius (polynomialIff spanUniv_3)) := by
  intro x spanUniv_3 Φ hδ
  obtain ⟨nu, aevalEqZero_78, add⟩ := T.toNNRealSubmodule_4 j hj r hr E₁ E₂ hE
  have hIndepIffIdentity_4 := (indepIff.1 hE).2.1
  have subgroupInProof_16 : IsFixedByStabilizer E₂ (T.G j E₂) := (T.eqvReflSubmoduleMatrix j hj.le).eqv.aevalEqU hIndepIffIdentity_4
  have fx : ∀ v, IsFixedByStabilizer (pairVariables E₁ E₂) (x v) := fun v => submoduleMatrixGt
    (submoduleMatrix_7 (((exactsDiffHj hj hr).1.eqv.aevalEqU (indepIff.1 (shiftZMod hE _)).1).mono
      (shiftZMod_2 (submoduleInjective _ _) (submoduleInjective_2 _ _) _)) _) (submoduleMatrix_7 (subgroupInProof_16.mono (submoduleInjective_2 _ _)) _)
  obtain ⟨affineInProof, -, iL⟩ := indepIff.1 (shiftZMod hE 6)
  have resInProof_6 : IsPolarToInvariants Φ := (polynomialIffMatrixCondition iL ((T.hLtInProof_2 j hj).isCentered _ affineInProof) ((T.hLtInProof_2 j hj).eqv.aevalEqU affineInProof) (submoduleMatrix_7 subgroupInProof_16 _)).2
    (((T.eqvReflSubmoduleMatrix j hj.le).isCentered _ hIndepIffIdentity_4).smul _)
  have move := (distBound_92 hp (hE.1.evalEqZero hi.2.1) (y := fun v => x v ⊞₂ y v)
    (fun v => submoduleMatrixGt ((fx v).mono (submoduleInjective _ _)) ((hy v).mono (submoduleInjective_2 _ _))) (toNNRealSubmodule_3 η lam) σ).trans hδ
  have isOpenMemTarget := distLeLamSubmodule hE hi (injectiveAlgebraicClosure (injectiveGtAlgebraicClosure hp) fx 6) (injectiveAlgebraicClosure (injectiveGtAlgebraicClosure hp) hy 6) (toNNRealSubmodule_3 η lam) nu (aevalEqZero_78 ▸ resInProof_6)
  rw [← add Z y hi hy, aevalEqZero_78] at isOpenMemTarget
  set w := isDenseSubmodule (toNNRealSubmodule_3 η lam) fun v => x v ⊞₂ y v
  have valuationIff_2 : dist w (Φ ⊞₂ spanUniv_3) ≤ √(2 * (∑ v, radius (x v) + toNNRealSubmodule_3 η lam * √(H (pairVariables E₁ E₂))) * radius (polynomialIff spanUniv_3)) := by
    refine Real.le_sqrt_of_sq_le (isOpenMemTarget.trans ?_)
    gcongr
    exacts [valueNonneg _, sumBound_9 p (injectiveGtAlgebraicClosure hp) x 6]
  have triImpl := dist_triangle4 (σ • (Φ ⊞₂ spanUniv_3)) (σ • w) w (Φ ⊞₂ spanUniv_3)
  rw [_root_.dist_smul, dist_comm (Φ ⊞₂ spanUniv_3) w] at triImpl
  linarith

namespace ShareDistSmulTheory
structure SubringLamCondition (m : ℕ) [NeZero m] (lam η τ κ ℓ : ℝ) : Prop where
  valueNonneg_39 : 0 ≤ lam
  mvPolynomialAeval_16 : 0 ≤ η
  arithmeticPos : η ≤ 1
  binEntropyBound : BinEntropyLogCondition (ZMod m) τ κ
  normLeN : √(Real.log (Fintype.card (ZMod m))) ≤ ℓ

namespace SubringLamCondition
variable {m : ℕ} [NeZero m] {τ κ ℓ : ℝ} (h : SubringLamCondition m lam η τ κ ℓ)
include h
theorem lamIdentity_12 : (lam.toNNReal : ℝ) = lam := Real.coe_toNNReal _ h.valueNonneg_39
theorem lamIdentity_5 : (toNNRealSubmodule_3 η lam : ℝ) = lam * (2 - η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg h.valueNonneg_39 (by linarith [h.arithmeticPos]))
theorem lamIdentity_26 : (hiN η lam : ℝ) = lam * (1 + η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg h.valueNonneg_39 (by linarith [h.mvPolynomialAeval_16]))
theorem valueNonneg_49 : 0 ≤ κ := le_trans (by positivity) h.binEntropyBound.2
theorem lamBound_5 : (hiN η lam : ℝ) ≤ 2 * lam := by rw [h.lamIdentity_26]; nlinarith [h.valueNonneg_39, h.arithmeticPos]
theorem lamBound_18 : (toNNRealSubmodule_3 η lam : ℝ) ≤ 2 * lam := by rw [h.lamIdentity_5]; nlinarith [h.valueNonneg_39, h.mvPolynomialAeval_16]
theorem lamIdentity_15 : toNNRealSubmodule_3 η lam + hiN η lam = 3 * lam.toNNReal :=
  NNReal.eq (by push_cast; rw [h.lamIdentity_5, h.lamIdentity_26, h.lamIdentity_12]; ring)
end SubringLamCondition

variable {τ κ ℓ : ℝ} (ok : SubringLamCondition (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n)
include ok hp hj
theorem distLeLam_6 {r : (MixedSampleSpace → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {A₁ A₂ D : MixedSampleSpace → ZMod (p ^ n)} (hA : IsUniformLocal (pairVariables A₁ A₂)) {Z : MixedSampleSpace → Δ} (hi : Indep (pairVariables A₁ A₂) Z) (hD : IsUniformLocal D)
    (extInProof_22 : IsDeterminedBy D Z) {c : Fin 3 → W.M.F} (hc : ∀ v, IsFixedByStabilizer Z (c v)) (σ : mixedRenamingGroup) {δ π : ℝ}
    (flat : σ • (T.G j A₂ ⊞₂ T.G j D) = T.G j A₂ ⊞₂ T.G j D)
    (move : ∀ v, dist (σ • (lam.toNNReal • r (isHomogeneousMemAlgebraMap A₁ A₂ (toNNRealSubmodule v)) ⊞₂ c v))
      (lam.toNNReal • r (isHomogeneousMemAlgebraMap A₁ A₂ (toNNRealSubmodule v)) ⊞₂ c v) ≤ δ)
    {spanUniv_3 : W.M.F} (hysImpl : spanUniv_3 = isDenseSubmodule (toNNRealSubmodule_3 η lam) fun v => c v ⊞₂ lam.toNNReal • T.G j D) (hπ : radius (polynomialIff spanUniv_3) ≤ π) :
    dist (σ • ((T.q j (isHomogeneousMemAlgebraMap A₁ A₂ 6) ⊞₂ hiN η lam • T.G j A₂) ⊞₂ spanUniv_3))
      ((T.q j (isHomogeneousMemAlgebraMap A₁ A₂ 6) ⊞₂ hiN η lam • T.G j A₂) ⊞₂ spanUniv_3) ≤ 3 * δ + 2 * √(20 * lam * ℓ * π) := by
  subst hysImpl
  have hG := T.eqvReflSubmoduleMatrix j hj.le
  obtain ⟨hr₁, hr₂⟩ := exactsDiffHj hj hr
  have hIndepIffIdentity_3 := (indepIff.1 hA).2.1
  have mvPolynomialLam : IsFixedByStabilizer Z (lam.toNNReal • T.G j D) := submoduleMatrix_7 ((hG.eqv.aevalEqU hD).mono extInProof_22) _
  refine (lamToNNReal hp hj hr hA hi (fun v => submoduleMatrixGt (hc v) mvPolynomialLam) σ (δ := 3 * δ) ?_).trans ?_
  · refine (Finset.sum_le_card_nsmul _ _ δ fun v _ => ?_).trans_eq (by simp)
    obtain ⟨affineInProof, -, iL⟩ := indepIff.1 (shiftZMod hA (toNNRealSubmodule v))
    rw [indepIndepGtEq iL (indepInProof_11 hi _) ((hr₁.isCentered _ affineInProof).smul _) (submoduleMatrix_7 (hr₁.eqv.aevalEqU affineInProof) _) ((hG.isCentered _ hIndepIffIdentity_3).smul _)
      (submoduleMatrix_7 (hG.eqv.aevalEqU hIndepIffIdentity_3) _) (hc v) mvPolynomialLam, isometrySmulLipschitzWithEq, ← boxIdentity, smul_comm σ, flat]
    exact (distBound_18 _ _ _).trans (move v)
  · have h0 := ok.valueNonneg_39
    have hℓ : 0 ≤ ℓ := (Real.sqrt_nonneg _).trans ok.normLeN
    have lab : ∀ v : Fin 3, radius (lam.toNNReal • r (isHomogeneousMemAlgebraMap A₁ A₂ (toNNRealSubmodule v)) ⊞₂ lam.toNNReal • T.G j A₂) ≤ 2 * lam * ℓ :=
      fun v => by
        have h₁ := (logBound_37 hr₁ hr₂ (indepIff.1 (shiftZMod hA (toNNRealSubmodule v))).1).trans ok.normLeN
        have h₂ := (logBound_37 hG (T.diffHj j hj.le) hIndepIffIdentity_3).trans ok.normLeN
        refine (spanLeCard _ _).trans ?_
        rw [valuationIdentity_3, valuationIdentity_3, ok.lamIdentity_12]
        nlinarith
    have existsNeZeroInjective : √(H (pairVariables A₁ A₂)) ≤ 2 * ℓ := by
      have sq := Real.sqrt_le_iff.1 ok.normLeN
      rw [(indepIff.1 hA).2.2.H, (indepIff.1 hA).1.H, hIndepIffIdentity_3.H]
      exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq.2]⟩
    have sum := Finset.sum_le_card_nsmul Finset.univ _ _ fun v _ => lab v
    have polynomialMvPolynomial := mul_le_mul ok.lamBound_18 existsNeZeroInjective (Real.sqrt_nonneg _) (by positivity)
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at sum
    gcongr 3 * δ + 2 * √(?_)
    exact mul_le_mul (by linarith) hπ (valueNonneg _) (by positivity)

theorem lamSpanUniv {r : (MixedSampleSpace → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {V D : MixedSampleSpace → ZMod (p ^ n)} {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z) (hD : IsUniformLocal D) (extInProof_22 : IsDeterminedBy D Z) (eqvInProof_56 : IsDeterminedBy V Z)
    {c : Fin 3 → W.M.F} (hc : ∀ v, IsFixedByStabilizer Z (c v)) {δ π : ℝ}
    (move : ∀ (v : Fin 3) L, IsUniformLocal L → Indep L Z →
      dist (lam.toNNReal • r (fun ω => L ω + isHomogeneousMemAlgebraMap V D (toNNRealSubmodule v) ω) ⊞₂ c v) (lam.toNNReal • r L ⊞₂ c v) ≤ δ)
    {spanUniv_3 : W.M.F} (hysImpl : spanUniv_3 = isDenseSubmodule (toNNRealSubmodule_3 η lam) fun v => c v ⊞₂ lam.toNNReal • T.G j D) (hπ : radius (polynomialIff spanUniv_3) ≤ π)
    {C : MixedSampleSpace → Γ} (hC : IsDeterminedBy C Z) {f : Γ → ZMod (p ^ n)} (hf : eventProbability (fun ω => isHomogeneousMemAlgebraMap V D 6 ω ≠ f (C ω)) ≤ τ) :
    IndepDistCondition (3 * δ + 2 * √(20 * lam * ℓ * π) + 2 * lam * κ) (T.q j) C f (projFixedByStabilizer C spanUniv_3) := by
  have hG := T.eqvReflSubmoduleMatrix j hj.le
  have hq := T.hLtInProof_2 j hj
  obtain ⟨A, hA, hi⟩ := isRatLeSqrt (ZMod (p ^ n) × ZMod (p ^ n)) hZImpl
  set A₁ : MixedSampleSpace → ZMod (p ^ n) := fun ω => (A ω).1
  set A₂ : MixedSampleSpace → ZMod (p ^ n) := fun ω => (A ω).2
  replace hA : IsUniformLocal (pairVariables A₁ A₂) := hA
  replace hi : Indep (pairVariables A₁ A₂) Z := hi
  obtain ⟨σ, σ₁, σ₂, hAddIdentity_461⟩ := addIdentity_70 hA hi eqvInProof_56 extInProof_22
  have hIndepIffIdentity_3 := (indepIff.1 hA).2.1
  have affineInProof : ∀ s, IsUniformLocal (isHomogeneousMemAlgebraMap A₁ A₂ s) := fun s => (indepIff.1 (shiftZMod hA s)).1
  have iL : ∀ s, Indep (isHomogeneousMemAlgebraMap A₁ A₂ s) Z := fun s => indepInProof_3 (indepInProof_11 hi s) (submoduleInjective _ _)
  have trivSqZeroExtToRingHom : ∀ s, moveVar σ (isHomogeneousMemAlgebraMap A₁ A₂ s) = fun ω => isHomogeneousMemAlgebraMap A₁ A₂ s ω + isHomogeneousMemAlgebraMap V D s ω := fun s => by rw [locIdentity_7, σ₁, σ₂, addIdentity_87]
  have hSpanUnivEqSubmoduleLoc : IsFixedByStabilizer Z spanUniv_3 := hysImpl ▸ submoduleLoc hp hZImpl (fun v => submoduleMatrixGt (hc v) (submoduleMatrix_7 ((hG.eqv.aevalEqU hD).mono extInProof_22) _)) _
  have main := distLeLam_6 ok hp hj hr hA hi hD extInProof_22 hc σ (δ := δ) ?_ (fun v => ?_) hysImpl hπ
  rotate_left
  · rw [isometrySmulLipschitzWithEq, hG.eqv σ _ hIndepIffIdentity_3, hG.eqv σ _ hD, σ₂, vIdentity hAddIdentity_461 extInProof_22]
    exact T.hLe_15 j hj.le _ _ (finTwoArrowEquivLinearIndependent hIndepIffIdentity_3 hD (indepInProof_2 (indepInProof_3 hi (submoduleInjective_2 _ _)) extInProof_22))
  · rw [isometrySmulLipschitzWithEq, smul_comm σ, (exactsDiffHj hj hr).1.eqv σ _ (affineInProof _), trivSqZeroExtToRingHom, hc v σ hAddIdentity_461]
    exact move v _ (affineInProof _) (iL _)
  rw [isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq, hq.eqv σ _ (affineInProof _), trivSqZeroExtToRingHom, smul_comm σ, hG.eqv σ _ hIndepIffIdentity_3, σ₂, hSpanUnivEqSubmoduleLoc σ hAddIdentity_461] at main
  have subalgebraMatrixGt : IsDeterminedBy (f ∘ C) Z := fun ω ω' e => congrArg f (hC ω ω' e)
  obtain ⟨u', i'⟩ := shift (f := pairVariables (f ∘ C) D) (shiftZMod hA 6) (indepInProof_11 hi 6) (zInProof subalgebraMatrixGt extInProof_22)
  replace u' : IsUniformLocal (pairVariables (fun ω => isHomogeneousMemAlgebraMap A₁ A₂ 6 ω + f (C ω)) fun ω => A₂ ω + D ω) := u'
  replace i' : Indep (pairVariables (fun ω => isHomogeneousMemAlgebraMap A₁ A₂ 6 ω + f (C ω)) fun ω => A₂ ω + D ω) Z := i'
  obtain ⟨u₁, lamSubmodule, i₁₂⟩ := indepIff.1 u'
  have dimInProof : dist (T.q j fun ω => isHomogeneousMemAlgebraMap A₁ A₂ 6 ω + f (C ω)) (T.q j fun ω => isHomogeneousMemAlgebraMap A₁ A₂ 6 ω + isHomogeneousMemAlgebraMap V D 6 ω) ≤
      2 * lam * κ := (ok.binEntropyBound.distLeMul_2 hq.eqv (T.diagonalLePow j hj) u₁ (trivSqZeroExtToRingHom 6 ▸ (affineInProof 6).locInProof σ)
    ((measureRealMonoSubmoduleLe fun ω h (e : isHomogeneousMemAlgebraMap V D 6 ω = f (C ω)) => h (by rw [e])).trans hf)).trans
    (mul_le_mul_of_nonneg_right ok.lamBound_5 ok.valueNonneg_49)
  refine hEHi hq.eqv (submoduleMatrix_11 C spanUniv_3) (affineInProof 6) (indepInProof_2 (iL 6) hC) ?_
  rw [← indepGtMonoEq i₁₂ i' hC (hq.isCentered _ u₁) (hq.eqv.aevalEqU u₁) ((hG.isCentered _ lamSubmodule).smul (hiN η lam))
      (submoduleMatrix_7 (hG.eqv.aevalEqU lamSubmodule) _) hSpanUnivEqSubmoduleLoc,
    ← indepGtMonoEq (indepIff.1 (shiftZMod hA 6)).2.2 (indepInProof_11 hi 6) hC (hq.isCentered _ (affineInProof 6)) (hq.eqv.aevalEqU (affineInProof 6))
      ((hG.isCentered _ hIndepIffIdentity_3).smul (hiN η lam)) (submoduleMatrix_7 (hG.eqv.aevalEqU hIndepIffIdentity_3) _) hSpanUnivEqSubmoduleLoc,
    projMonoEq (Z' := pairVariables (isHomogeneousMemAlgebraMap A₁ A₂ 6) C) (by traceDivisibilityY) ?_]
  · rw [add_comm _ (2 * lam * κ)]
    exact (distBound_12 _ _ _).trans ((dist_triangle _ _ _).trans
      (add_le_add (((distBound_17 _ _ _).trans (distBound_17 _ _ _)).trans dimInProof) main))
  · intro ω ω' e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (add_right_cancel (e₁.trans (by rw [e₂]))) e₂

end ShareDistSmulTheory
end ArithmeticProofFramework.ResidueGeometry
