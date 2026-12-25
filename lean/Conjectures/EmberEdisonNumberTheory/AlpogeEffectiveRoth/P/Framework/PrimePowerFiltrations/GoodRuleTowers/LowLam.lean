module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Cone
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.GramEqDet
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VarInsertSubsetIff
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.DropMaps
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W}

def sumMemSubmodule_2 (D : PrimeDigitModel W) (n : ℕ) : PrimePowerFiltrationRule W n := digitFiltration D n fun _ => 1 - indicatorPrime p

open ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory in
private theorem matrixIdentity_88 [W.IsDense] {n j : ℕ} (hj : j ≤ n) {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) {x : W.M.F}
    (hx : IsFixedByStabilizer (lowDigits p j ∘ E) x) : conePairing (entropyFiltration W E) x = conePairing (entropyFiltration W (lowDigits p j ∘ E)) x := by
  obtain ⟨B, hB⟩ := hE.existsIndRangeIdentity
  obtain ⟨B₁, B₂, split, h₁, h₂⟩ := existsZModRange hE hB (Finset.range_subset_range.2 hj)
  obtain ⟨u, u', ind⟩ := indepIff.1 (zModRange hE (Finset.range_subset_range.2 hj))
  have fix : IsFixedByStabilizer (zMod_30 p (Finset.range j) E) x :=
    hx.mono (zMod_46 fun _ _ e => (polynomialIdentityIffZMod hj).2 (by simpa using e))
  rw [← hB.top, split.topIdentity.1, h₁.top, h₂.top, boxMidIdentityEq,
    matrixIdentity_51 ind.symm (matrixCondition u'.1) (submoduleMatrix_3 u'.1) (submoduleMatrix_3 u.1) fix, ← polynomialIdentityEqZMod_2 hj]

namespace PrimePowerFiltrationSystem
variable (S : PrimePowerFiltrationSystem D)

def rangeEqTop (n : ℕ) (E : MixedSampleSpace → ZMod (p ^ n)) : Set W.M.F :=
  {x | (∃ γ j, IsWindowRangeWeight p γ ∧ j ≤ n ∧ x = S.G γ n j E) ∨ x = sumMemSubmodule_2 D n E ∨ x = entropyFiltration W E}

def co (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (n : ℕ) : PrimePowerFiltrationRule W n := fun E =>
  S.Z (lam • indicatorPrime p - γ) n E ⊞₂ lam • sumMemSubmodule_2 D n E

variable [W.IsDense] {γ γ' : ℝ → ℝ≥0} {n j j' : ℕ} {E : MixedSampleSpace → ZMod (p ^ n)} {lam : ℝ≥0}

theorem addIdentityFilterEq_2 (γ : ℝ → ℝ≥0) (n : ℕ) : S.G γ n n = S.Z γ n :=
  funext fun _ => congrArg (S.Z γ n) (funext fun _ => polynomialIdentityEqX _)
theorem addIdentityFilterEq (h : j ≤ j') (h' : j' ≤ n) : (S.G γ j' j).up n = S.G γ n j := PrimeCharPCondition_3.addIdentity_22 h h' _
theorem valueEqZero_21 (hγ : IsWindowRangeWeight p γ) (hE : IsUniformLocal E) : S.G γ n 0 E = 0 := S.zero γ _ hγ (PrimeCharPCondition_3.polynomialIdentity_4 n.zero_le hE)
theorem eqvReflSubmoduleMatrix (hγ : IsWindowRangeWeight p γ) (hj : j ≤ n) : IsCenteredEquivariant (S.G γ n j) := PrimeCharPCondition_3.eqvTop hj (S.isCenteredEquivariant γ j hγ)
theorem submoduleMatrixPolynomialIdentity (hγ : IsWindowRangeWeight p γ) (hj : j ≤ n) (hE : IsUniformLocal E) : IsFixedByStabilizer (lowDigits p j ∘ E) (S.G γ n j E) :=
  (S.isCenteredEquivariant γ j hγ).eqv.aevalEqU (PrimeCharPCondition_3.polynomialIdentity_4 hj hE)
theorem mulIdentity_30 (hγ : IsWindowRangeWeight p γ) (hj : j ≤ n) (β : (ZMod (p ^ n))ˣ) (hE : IsUniformLocal E) :
    S.G γ n j (fun ω => β * E ω) = S.G γ n j E := PrimeCharPCondition_3.mulIdentity_112 hj (fun β' E' => S.unit γ j β' E' hγ) β hE
theorem matrixGt_6 (hγ : IsWindowRangeWeight p γ) (hj : j ≤ n) (hE : IsUniformLocal E) :
    IsAsymptotic (truncEntropySum W n E) (S.G γ n j E) (digitFiltration D n (fun i => if i < j then γ else 0) E) := by
  have low := PrimeCharPCondition_3.polynomialIdentity_4 hj hE
  rw [← spanRangeIdentity_5 hj (fun _ => hγ.1) hE]
  exact matrixLow hj hE (S.submoduleMatrixPolynomialIdentity hγ hj hE) ((spanRange_5 fun _ => hγ.1).eqv.aevalEqU low) (S.isAsymptotic_digitFiltration γ j _ hγ low)
theorem matrixEqMul_2 (hγ : IsWindowRangeWeight p γ) (hj : j ≤ n) (hE : IsUniformLocal E) : conePairing (entropyFiltration W E) (S.G γ n j E) = j * weightMass p γ :=
  (matrixIdentity_88 hj hE (S.submoduleMatrixPolynomialIdentity hγ hj hE)).trans (S.mass γ j _ hγ (PrimeCharPCondition_3.polynomialIdentity_4 hj hE))

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

omit [W.IsDense] in
private theorem lowInProof_2 (hγ : IsWindowRangeWeight p γ) (j i : ℕ) : IsBoundedWeight p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, IsDenseHjTheory.constMeasure]
omit [W.IsDense] in
private theorem isDenseFilter : IsBoundedWeight p (1 - indicatorPrime p) := IsDenseHjTheory.constIndicatorBase.intermediateFieldGt (filterIndicatorPrime (p := p)).1.1
omit [W.IsDense] in
private theorem valueEqZero_388 (hγ : IsWindowRangeWeight p γ) (μ : ℝ) : (γ μ * (1 - indicatorPrime p : ℝ → ℝ≥0) μ : ℝ) = 0 := by
  by_cases hμ : μ ∈ windowRange p
  · simp [indicatorPrime, hμ]
  · simp [hγ.2 μ hμ]
omit [W.IsDense] [Fact p.Prime] in
private theorem addEqOne_2 : indicatorPrime p + (1 - indicatorPrime p) = 1 := funext fun μ => by
  by_cases hμ : μ ∈ windowRange p <;> simp [indicatorPrime, hμ]
omit [W.IsDense] in
private theorem coeffLeTop (hγ : IsWindowRangeWeight p γ) (le : ∀ μ, γ μ ≤ lam) : γ ≤ lam • indicatorPrime p := fun μ => by
  by_cases hμ : μ ∈ windowRange p
  · simpa [indicatorPrime, hμ] using le μ
  · simp [hγ.2 μ hμ]
omit [W.IsDense] in
private theorem filterLam (hγ : IsWindowRangeWeight p γ) (lam : ℝ≥0) : IsWindowRangeWeight p (lam • indicatorPrime p - γ) := (filterIndicatorPrime.smul lam).intermediateFieldGt hγ.1.1

theorem spanRange_18 (n : ℕ) : IsCenteredEquivariant (sumMemSubmodule_2 D n) := spanRange_5 fun _ => isDenseFilter

include S in
private theorem matrixEqMin_2 (hγ : IsWindowRangeWeight p γ) (hj : j ≤ n) (hE : IsUniformLocal E) {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, IsBoundedWeight p (δ i)) :
    conePairing (digitFiltration D n (low γ j) E) (digitFiltration D n δ E) = ∑ i ∈ Finset.range j, weightInner p γ (δ i) := by
  rw [(spanRangeIdentity (lowInProof_2 hγ j) hδ 1 hE).2.2, D.measureIdentity_2 (by have := S.seven_le; omega),
    ← Finset.sum_subset (Finset.range_mono hj) fun i _ hi => by simp [low, Finset.mem_range.not.1 hi]]
  exact Finset.sum_congr rfl fun i hi => by rw [low, ite_eq_left (Finset.mem_range.1 hi), weightInner]
include S in
private theorem matrixEqMin_3 (hγ : IsWindowRangeWeight p γ) (hγ' : IsWindowRangeWeight p γ') (hj : j ≤ n) (hE : IsUniformLocal E) :
    conePairing (digitFiltration D n (low γ j) E) (digitFiltration D n (low γ' j') E) = (min j j' : ℕ) * weightInner p γ γ' := by
  rw [S.matrixEqMin_2 hγ hj hE (lowInProof_2 hγ' j'), ← Finset.sum_subset (Finset.range_mono (min_le_left j j'))
    fun i hi hi' => by
      have : ¬i < j' := fun h => hi' (Finset.mem_range.2 (lt_min (Finset.mem_range.1 hi) h))
      simp [low, this, weightInner],
    Finset.sum_congr rfl fun i hi => by rw [low, ite_eq_left ((Finset.mem_range.1 hi).trans_le (min_le_right _ _))]]
  simp
include S in
private theorem matrixEqZero_25 (hγ : IsWindowRangeWeight p γ) (hj : j ≤ n) (hE : IsUniformLocal E) :
    conePairing (digitFiltration D n (low γ j) E) (sumMemSubmodule_2 D n E) = 0 := by
  rw [sumMemSubmodule_2, S.matrixEqMin_2 hγ hj hE fun _ => isDenseFilter]
  simp only [weightInner, valueEqZero_388 hγ, MeasureTheory.integral_zero, Finset.sum_const_zero]
include S in
private theorem matrixEqMul_9 (hγ : IsWindowRangeWeight p γ) (hj : j ≤ n) (hE : IsUniformLocal E) :
    conePairing (digitFiltration D n (low γ j) E) (entropyFiltration W E) = j * weightMass p γ := by
  rw [← spanRangeIdentity_2 (D := D) hE, S.matrixEqMin_2 hγ hj hE fun _ => IsDenseHjTheory.constIndicatorBase]
  simp [weightInner, weightMass]

private inductive GeneralPositionImpl (S : PrimePowerFiltrationSystem D) (n : ℕ) (E : MixedSampleSpace → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | supportMemIdeal {γ : ℝ → ℝ≥0} {j : ℕ} (hγ : IsWindowRangeWeight p γ) (hj : j ≤ n) : GeneralPositionImpl S n E (S.G γ n j E) (digitFiltration D n (low γ j) E)
  | sumMemSubmodule_2 : GeneralPositionImpl S n E (sumMemSubmodule_2 D n E) (sumMemSubmodule_2 D n E)
  | top : GeneralPositionImpl S n E (entropyFiltration W E) (entropyFiltration W E)

omit [W.IsDense] in
private theorem coneIffSpan {x : W.M.F} : Cone (S.rangeEqTop n E) x ↔ ∃ y, Span (GeneralPositionImpl S n E) x y := by
  constructor
  · intro h
    induction h with
    | gen h =>
      obtain ⟨γ, j, hγ, hj, rfl⟩ | rfl | rfl := h
      exacts [⟨_, .gen (.supportMemIdeal hγ hj)⟩, ⟨_, .gen .sumMemSubmodule_2⟩, ⟨_, .gen .top⟩]
    | zero => exact ⟨_, .zero⟩
    | box _ _ ih ih' => exact ⟨_, ih.choose_spec.box ih'.choose_spec⟩
    | smul c _ ih => exact ⟨_, ih.choose_spec.smul c⟩
  · rintro ⟨y, h⟩
    induction h with
    | gen h =>
      cases h with
      | supportMemIdeal hγ hj => exact .gen (.inl ⟨_, _, hγ, hj, rfl⟩)
      | sumMemSubmodule_2 => exact .gen (.inr (.inl rfl))
      | top => exact .gen (.inr (.inr rfl))
    | zero => exact .zero
    | smul c _ ih => exact ih.smul c
    | box _ _ ih ih' => exact ih.box ih'

omit [W.IsDense] in
private theorem hjInProof (hγ : IsWindowRangeWeight p γ) (hj : j ≤ j') (hj' : j' ≤ n) : Le (S.G γ n j) (S.G γ n j') :=
  IsDenseHjTheory.submoduleIff_11.1 (by simpa using S.sh γ n j j' 0 hγ (hj.trans hj') hj' hj)

private theorem GeneralPositionImpl.aevalEqU {S : PrimePowerFiltrationSystem D} (hE : IsUniformLocal E) {x y : W.M.F} (h : GeneralPositionImpl S n E x y) : IsFixedByStabilizer E x := by
  cases h with
  | supportMemIdeal hγ hj => exact (S.eqvReflSubmoduleMatrix hγ hj).eqv.aevalEqU hE
  | sumMemSubmodule_2 => exact (spanRange_18 n).eqv.aevalEqU hE
  | top => exact submoduleMatrix_3 hE.1

private theorem matrixBound_37 (hγ : IsWindowRangeWeight p γ) (hj : j ≤ n) (hE : IsUniformLocal E) {x y : W.M.F} (hx : GeneralPositionImpl S n E x y) :
    conePairing (digitFiltration D n (low γ j) E) y ≤ conePairing (S.G γ n j E) x := by
  have fix := hx.aevalEqU hE
  cases hx with
  | supportMemIdeal hγ' hj' => exact ((S.matrixEqMin_3 hγ hγ' hj hE).trans (S.gram _ _ n _ _ E hγ hγ' hj hj' hE).symm).le
  | sumMemSubmodule_2 =>
    exact (S.matrixEqZero_25 hγ hj hE).trans_le (matrixNonneg (S.eqvReflSubmoduleMatrix hγ hj) (S.hjInProof hγ le_rfl hj) hE (fix.impMono hE.1))
  | top => rw [S.matrixEqMul_9 hγ hj hE, matrixIdentity, S.matrixEqMul_2 hγ hj hE]

private theorem matrixBound_42 (hE : IsUniformLocal E) {x y x' y' : W.M.F} (hx : GeneralPositionImpl S n E x y) (hx' : GeneralPositionImpl S n E x' y') :
    conePairing y y' ≤ conePairing x x' := by
  cases hx with
  | supportMemIdeal hγ hj => exact S.matrixBound_37 hγ hj hE hx'
  | sumMemSubmodule_2 =>
    cases hx' with
    | supportMemIdeal hγ hj => rw [matrixIdentity, matrixIdentity (sumMemSubmodule_2 D n E)]; exact S.matrixBound_37 hγ hj hE .sumMemSubmodule_2
    | sumMemSubmodule_2 => exact le_rfl
    | top => exact le_rfl
  | top =>
    cases hx' with
    | supportMemIdeal hγ hj => rw [matrixIdentity, matrixIdentity (entropyFiltration W E)]; exact S.matrixBound_37 hγ hj hE .top
    | sumMemSubmodule_2 => exact le_rfl
    | top => exact le_rfl

private theorem exists_span_eq_maximalIdeal_card_eq_ringKrullDim (hE : IsUniformLocal E) : ∃ hyInProof_2, FlatComapBoundMemSpanData (truncEntropySum W n E) hyInProof_2 (IsDenseHjTheory.spanRange_7 D E) (GeneralPositionImpl S n E) := by
  obtain ⟨B, hB⟩ := hE.existsIndRangeIdentity
  obtain ⟨topInProof, -, -, comapBound, -⟩ := matrixSpanRange (D := D) hE hB
  refine ⟨spanRange_15 W n B E, topInProof, IsDenseHjTheory.spanRange_9 hE, ?_, fun x y hx => ?_, fun x y hx => ?_,
    fun _ _ _ _ => S.matrixBound_42 hE⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact comapBound γ hγ
  · cases hx with
    | supportMemIdeal hγ hj => exact ⟨_, lowInProof_2 hγ _, rfl⟩
    | sumMemSubmodule_2 => exact ⟨_, fun _ => isDenseFilter, rfl⟩
    | top => exact ⟨_, fun _ => IsDenseHjTheory.constIndicatorBase, (spanRangeIdentity_2 hE).symm⟩
  · cases hx with
    | supportMemIdeal hγ hj => exact S.matrixGt_6 hγ hj hE
    | sumMemSubmodule_2 => exact IsAsymptotic.reflImpl _ _
    | top => exact IsAsymptotic.reflImpl _ _

theorem coneMatrixCondition (hE : IsUniformLocal E) : SmulBoxMatrixInfixlData {x | Cone (S.rangeEqTop n E) x} ∧
    ∀ x, Cone (S.rangeEqTop n E) x → IsPolarToInvariants x ∧ IsFixedByStabilizer E x := by
  obtain ⟨_, G⟩ := S.exists_span_eq_maximalIdeal_card_eq_ringKrullDim hE
  simp only [S.coneIffSpan]
  refine ⟨G.spanInProof_5, fun x ⟨y, hx⟩ => ⟨?_, hx.isIntegralGtPow_2 (submoduleMatrixIsClosed E).1 fun _ _ h => h.aevalEqU hE⟩⟩
  obtain ⟨γ, hγ, rfl⟩ := G.submoduleSystemMembership hx
  simpa using ((G.genRefl hx).zMod_3 hE (by have := S.seven_le; omega) hγ).1 0

theorem addIdentity_39 (hγ : IsWindowRangeWeight p γ) (hγ' : IsWindowRangeWeight p γ') (hj : j ≤ n) (hE : IsUniformLocal E) :
    S.G (γ + γ') n j E = S.G γ n j E ⊞₂ S.G γ' n j E := by
  obtain ⟨_, G⟩ := S.exists_span_eq_maximalIdeal_card_eq_ringKrullDim hE
  refine G.xIdentity_23 (.gen (.supportMemIdeal (hγ.add hγ') hj)) ?_
  rw [show low (γ + γ') j = low γ j + low γ' j from funext fun i => by by_cases h : i < j <;> simp [low, h],
    (spanRangeIdentity (lowInProof_2 hγ j) (lowInProof_2 hγ' j) 1 hE).1]
  exact .box (.gen (.supportMemIdeal hγ hj)) (.gen (.supportMemIdeal hγ' hj))
theorem powIdentity_10 (hγ : IsWindowRangeWeight p γ) (c : ℝ≥0) (hj : j ≤ n) (hE : IsUniformLocal E) : S.G (c • γ) n j E = c • S.G γ n j E := by
  obtain ⟨_, G⟩ := S.exists_span_eq_maximalIdeal_card_eq_ringKrullDim hE
  refine G.xIdentity_23 (.gen (.supportMemIdeal (hγ.smul c) hj)) ?_
  rw [show low (c • γ) j = c • low γ j from funext fun i => by by_cases h : i < j <;> simp [low, h],
    IsDenseHjTheory.spanRangeIdentity_10 hE (lowInProof_2 hγ j)]
  exact .smul c (.gen (.supportMemIdeal hγ hj))
omit [W.IsDense] in
private theorem coneInProof_11 (hγ : IsWindowRangeWeight p γ) (hj : j ≤ n) : Cone (S.rangeEqTop n E) (S.G γ n j E) :=
  .gen (.inl ⟨γ, j, hγ, hj, rfl⟩)
theorem sumEqSpan {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ s, IsWindowRangeWeight p (f i)) (hj : j ≤ n) (hE : IsUniformLocal E) :
    S.G (∑ i ∈ s, f i) n j E = boxSum s fun i => S.G (f i) n j E := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using S.powIdentity_10 IsWindowRangeWeight.aevalIff 0 hj hE
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, IsWindowRangeWeight p (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [spanIdentity_4 (S.coneMatrixCondition hE).1 ha fun i hi => S.coneInProof_11 (hf i hi) hj, Finset.sum_insert ha,
      S.addIdentity_39 (hf a (Finset.mem_insert_self a s)) (IsWindowRangeWeight.mprInProof hs) hj hE, ih hs]
theorem existsSpanEqMaximalIdealCardEqRingEq (hE : IsUniformLocal E) : S.G (indicatorPrime p) n n E ⊞₂ sumMemSubmodule_2 D n E = entropyFiltration W E := by
  obtain ⟨_, G⟩ := S.exists_span_eq_maximalIdeal_card_eq_ringKrullDim hE
  refine G.xIdentity_23 ?_ (.gen .top)
  have atTopInProof_3 : digitFiltration D n (low (indicatorPrime p) n) E ⊞₂ sumMemSubmodule_2 D n E = entropyFiltration W E := by
    rw [sumMemSubmodule_2, ← (spanRangeIdentity (lowInProof_2 filterIndicatorPrime n) (fun _ => isDenseFilter) 1 hE).1, ← spanRangeIdentity_2 (D := D) hE]
    exact IsDenseHjTheory.spanIdentityMemRangeEq (fun i hi => by rw [Pi.add_apply, low, ite_eq_left hi, addEqOne_2]) E
  rw [← atTopInProof_3]
  exact .box (.gen (.supportMemIdeal filterIndicatorPrime le_rfl)) (.gen .sumMemSubmodule_2)

private theorem aLeExp {x y y' z : PrimePowerFiltrationRule W n} (hx : IsCenteredEquivariant x) (hy : Eqv y) (hy' : Eqv y') (h : Le x y)
    (hz : ∀ E, IsUniformLocal E → y E ⊞₂ y' E = z E) : Le x z :=
  valuationIffComap.2 (iffHEIndepIff.2 fun E hE => hz E hE ▸ IndepDistCondition.box hx (hy.aevalEqU hE) (hy'.aevalEqU hE) (iffHEIndepIff.1 (valuationIffComap.1 h) E hE))

theorem diffHj (hγ : IsWindowRangeWeight p γ) (hγ' : IsWindowRangeWeight p γ') (le : γ ≤ γ') (hj : j ≤ j') (hj' : j' ≤ n) :
    Le (S.G γ n j) (S.G γ' n j') := by
  have diff := hγ'.intermediateFieldGt hγ.1.1
  refine aLeExp (S.eqvReflSubmoduleMatrix hγ (hj.trans hj')) (S.eqvReflSubmoduleMatrix hγ hj').eqv (S.eqvReflSubmoduleMatrix diff hj').eqv (S.hjInProof hγ hj hj')
    fun E hE => ?_
  rw [← S.addIdentity_39 hγ diff hj' hE, add_tsub_cancel_of_le le]

private theorem lamIdentity_34 (lam : ℝ≥0) (hE : IsUniformLocal E) :
    S.G (lam • indicatorPrime p) n n E ⊞₂ lam • sumMemSubmodule_2 D n E = lam • entropyFiltration W E := by
  rw [S.powIdentity_10 filterIndicatorPrime lam le_rfl hE, ← boxIdentity, S.existsSpanEqMaximalIdealCardEqRingEq hE]

theorem lamGt_2 (hγ : IsWindowRangeWeight p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) : Le (S.G γ n j) fun E => lam • entropyFiltration W E :=
  aLeExp (S.eqvReflSubmoduleMatrix hγ hj) (S.eqvReflSubmoduleMatrix (filterIndicatorPrime.smul lam) le_rfl).eqv ((spanRange_18 n).eqv.smul lam)
    (S.diffHj hγ (filterIndicatorPrime.smul lam) (coeffLeTop hγ le) hj le_rfl) fun _ => S.lamIdentity_34 lam

private theorem coneLam (hγ : IsWindowRangeWeight p γ) (lam : ℝ≥0) : Cone (S.rangeEqTop n E) (S.co γ lam n E) := by
  rw [co, ← S.addIdentityFilterEq_2]
  exact (S.coneInProof_11 (filterLam hγ lam) le_rfl).box (.smul lam (.gen (.inr (.inl rfl))))
theorem lamInProof_15 (hγ : IsWindowRangeWeight p γ) (lam : ℝ≥0) (n : ℕ) : IsCenteredEquivariant (S.co γ lam n) :=
  ⟨(S.isCenteredEquivariant _ n (filterLam hγ lam)).eqv.box ((spanRange_18 n).eqv.smul lam),
    fun _ hE => ((S.coneMatrixCondition hE).2 _ (S.coneLam hγ lam)).1⟩
theorem lamIdentity_10 (hγ : IsWindowRangeWeight p γ) (le : ∀ μ, γ μ ≤ lam) (hE : IsUniformLocal E) :
    S.G γ n n E ⊞₂ S.co γ lam n E = lam • entropyFiltration W E := by
  rw [co, ← S.addIdentityFilterEq_2, ← (S.coneMatrixCondition hE).1.elimInProof (S.coneInProof_11 hγ le_rfl) (S.coneInProof_11 (filterLam hγ lam) le_rfl)
    (Cone.smul lam (.gen (.inr (.inl rfl)))), ← S.addIdentity_39 hγ (filterLam hγ lam) le_rfl hE,
    add_tsub_cancel_of_le (coeffLeTop hγ le), S.lamIdentity_34 lam hE]
theorem matrixEqLam (hγ : IsWindowRangeWeight p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) (hE : IsUniformLocal E) :
    conePairing (S.G γ n j E) (S.co γ lam n E) = j * (lam * weightMass p γ - weightInner p γ γ) := by
  have add := (S.coneMatrixCondition hE).1.add _ (S.coneInProof_11 hγ le_rfl) _ (S.coneLam hγ lam) _ (S.coneInProof_11 hγ hj)
  rw [S.lamIdentity_10 hγ le hE, matrixIdentity_2, matrixIdentity, S.matrixEqMul_2 hγ hj hE, S.gram γ γ n j n E hγ hγ hj le_rfl hE,
    min_eq_left hj] at add
  linarith

theorem matrixEqZero_5 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MixedSampleSpace → ZMod (p ^ n)}
    (hE : IsUniformLocal fun ω α => E α ω) : ∃ ℒ : Set W.M.F, SmulBoxMatrixInfixlData ℒ ∧ (∀ α x, Cone (S.rangeEqTop n (E α)) x → x ∈ ℒ) ∧
      (∀ x ∈ ℒ, IsPolarToInvariants x ∧ IsFixedByStabilizer (fun ω α => E α ω) x) ∧
      ∀ α α' x x', α ≠ α' → Cone (S.rangeEqTop n (E α)) x → Cone (S.rangeEqTop n (E α')) x' → conePairing x x' = 0 := by
  obtain ⟨valuationIdentity_2, ind⟩ := iffCardSubmoduleIndep.1 hE
  have one := fun α => S.coneMatrixCondition (valuationIdentity_2 α)
  obtain ⟨ℒ, flat, sub, hN, -⟩ := matrixIdentity_183 ind (fun α => (one α).1) fun α => (one α).2
  exact ⟨ℒ, flat, fun α x hx => sub α hx, hN, fun α α' x x' e hx hx' =>
    matrixEqZero_3 (indepIff.1 (IsDenseHjTheory.coordGt_2 hE e)).2.2 ((one α).2 x hx).1 ((one α).2 x hx).2 ((one α').2 x' hx').2⟩

end PrimePowerFiltrationSystem
end ArithmeticProofFramework.PrimePowerModules
