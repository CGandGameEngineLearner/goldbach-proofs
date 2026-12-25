module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanGtIndicatorIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.ShiftProj
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VarInsertSubsetIff

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p}

abbrev PrimePowerFiltrationRule (W : ResidueGaussianGeometry p) (j : ℕ) : Type := (MixedSampleSpace → ZMod (p ^ j)) → W.M.F
def truncEntropySum (W : ResidueGaussianGeometry p) (j : ℕ) : PrimePowerFiltrationRule W j := fun E => boxSum (Finset.range j) fun i => entropyFiltration W (lowDigits p i ∘ E)
def spanRange_15 (W : ResidueGaussianGeometry p) (j : ℕ) (B : FamElimInrDepNilData) : PrimePowerFiltrationRule W j := fun E =>
  boxSum (Finset.range j) fun i => entropyFiltration W (fun ω => (E ω).val / p ^ i) ⊞₂ B.existsCharZeroIsAlgClosed W
def digitFiltration (D : PrimeDigitModel W) (j : ℕ) (γ : ℕ → ℝ → ℝ≥0) : PrimePowerFiltrationRule W j := fun E =>
  boxSum (Finset.range j) fun i => D.weightedFiltration (γ i) (digitAt p i ∘ E)
abbrev PrimePowerFiltrationRule.up {j : ℕ} (n : ℕ) (x : PrimePowerFiltrationRule W j) : PrimePowerFiltrationRule W n := fun E => x (lowDigits p j ∘ E)
def lowDigitExtension {j : ℕ} (G : PrimePowerFiltrationRule W j) : PrimePowerFiltrationRule W (j + 1) := fun L => entropyFiltration W (digitAt p 0 ∘ L) ⊞₂ G (down p j ∘ L)
variable (D : PrimeDigitModel W) (η l : ℝ)
def windowDigitFiltration (j : ℕ) : PrimePowerFiltrationRule W j := digitFiltration D j fun _ => windowIndicator η l
def offWindowDigitFiltration (j : ℕ) : PrimePowerFiltrationRule W j := digitFiltration D j fun _ => 1 - windowIndicator η l
def offWindowHighDigits (j : ℕ) : PrimePowerFiltrationRule W (j + 1) := fun L => offWindowDigitFiltration D η l j (down p j ∘ L)
def liftDigitWeight (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) (i : ℕ) : ℝ → ℝ≥0 :=
  (if i < j then ϱ • windowIndicator η l else 0) + (if i = 0 then γ * (1 - windowIndicator η l) else 0) + if i = j then γ * windowIndicator η l else 0
def liftDigitFiltration (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) : PrimePowerFiltrationRule W (j + 1) := digitFiltration D (j + 1) (liftDigitWeight η l j ϱ γ)

structure IsGoodRule (j : ℕ) (G : PrimePowerFiltrationRule W j) : Prop where
  isCenteredEquivariant : IsCenteredEquivariant G
  unit : ∀ (β : (ZMod (p ^ j))ˣ) E, IsUniformLocal E → G (fun ω => β * E ω) = G E
  flat : Le G G
  isAsymptotic_digitFiltration : ∀ E, IsUniformLocal E → IsAsymptotic (truncEntropySum W j E) (G E) (windowDigitFiltration D η l j E)
  mass : ∀ E, IsUniformLocal E → conePairing (entropyFiltration W E) (G E) = j * windowMass η
  le_lowDigitExtension : Le (G.up (j + 1)) (lowDigitExtension G)

variable {D η l} [W.IsDense]
set_option linter.unusedSectionVars false
open IndepIsDenseTheory
private theorem rangeIdentity_30 {i j : ℕ} (h : i ∈ Finset.range j) : Finset.range i ⊆ Finset.range j :=
  Finset.range_subset_range.2 (Finset.mem_range.1 h).le
omit [W.IsDense] in
private theorem submoduleMatrixGtIndicatorIdentity {j i : ℕ} {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) (hi : i < j) {γ : ℝ → ℝ≥0}
    (hγ : IsBoundedWeight p γ) : IsFixedByStabilizer (digitAt p i ∘ E) (D.weightedFiltration γ (digitAt p i ∘ E)) := (D.eqv γ hγ).aevalEqU (zMod_17 hE hi)
omit [W.IsDense] in
private theorem submoduleMatrixMatrix {j : ℕ} {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) : IsFixedByStabilizer E (truncEntropySum W j E) :=
  (submoduleMatrixIsClosed E).1.spanInProof fun _ _ => (submoduleMatrix_3 (hE.1.comp _)).mono (dependsOnGt _ E)

theorem matrixSpanRange {j : ℕ} {B : FamElimInrDepNilData} {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) (hB : B.Is E) :
    L2Filtration.IsOpposite (truncEntropySum W j E) (spanRange_15 W j B E) ∧ (IsPolarToInvariants (truncEntropySum W j E) ∧ IsFixedByStabilizer E (truncEntropySum W j E)) ∧
      (IsPolarToInvariants (spanRange_15 W j B E) ∧ B.subringInProof_3 (spanRange_15 W j B E)) ∧
      (∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, IsBoundedWeight p (γ i)) → L2Filtration.PairingsCancelOnSteps (truncEntropySum W j E) (spanRange_15 W j B E) (digitFiltration D j γ E)) ∧
      ∀ y, B.subalgebraMvPolynomial W y → L2Filtration.PairingsCancelOnSteps (truncEntropySum W j E) (spanRange_15 W j B E) y := by
  have grImpl := fun i (hi : i ∈ Finset.range j) => matrixConditionSubmoduleMatrix_4 (W := W) hE hB (rangeIdentity_30 hi)
    (polynomialIdentityEqZMod_2 (Finset.mem_range.1 hi).le) (congrArg (· ⊞₂ B.existsCharZeroIsAlgClosed W) (powEqZMod (Finset.mem_range.1 hi).le))
  obtain ⟨topInProof, topInProof_2, matrixCondition_13, comapBound⟩ := spanMatrixCondition (Finset.range j) (fun i hi => (grImpl i hi).1)
    (fun i hi k hk => by
      obtain ⟨topInProof, -, -, digit, neg, -⟩ := grImpl i hi
      have mem := fun s => zModMembership_3 hE (s := s) (evalIffSmul_6 topInProof) fun a ha => digit a ha _ (submoduleMatrix_3 (hE.1.comp _))
      rw [polynomialIdentityEqZMod_2 (Finset.mem_range.1 hk).le, powEqZMod (Finset.mem_range.1 hk).le]
      exact ⟨mem _ (rangeIdentity_30 hk), IdealIndRenameBindData.box topInProof (mem _ Finset.sdiff_subset) neg⟩)
    (fun i hi => (grImpl i hi).2.1) fun i hi => (grImpl i hi).2.2.1
  have valueEqZero_32 : L2Filtration.IsOpposite (truncEntropySum W j E) (spanRange_15 W j B E) := topInProof
  refine ⟨topInProof, ⟨topInProof_2, submoduleMatrixMatrix hE⟩, ⟨matrixCondition_13, (subringIsClosed B).1.spanInProof fun i _ => (subringIsClosed B).1.box _ ?_ _ B.subringTop.2⟩,
    fun γ hγ => (valueEqZero_32.sEqStep _).2 (comapBound _ fun i hi => ?_),
    fun y hy => (valueEqZero_32.sEqStep _).2 (comapBound _ fun i hi => (grImpl i hi).2.2.2.2.2 y hy)⟩
  · have fn := dependsOnGt (fun x : ZMod (p ^ j) => x.val / p ^ i) E
    exact ((submoduleMatrix_3 (hE.1.rootSharpMordellConjecture fn)).mono fn).on hB.ge
  · exact (evalIffSmul_6 (grImpl i hi).1).spanInProof fun a ha => (grImpl i hi).2.2.2.1 a (Finset.mem_range.1 ha) _
      (submoduleMatrixGtIndicatorIdentity hE (Finset.mem_range.1 ha) (hγ a))
theorem eqvMatrix (j : ℕ) : Eqv (truncEntropySum W j) := fun g E hE => by
  rw [truncEntropySum, spanIdentity_2]
  exact spanIdentity fun i _ => locIdentity g (hE.1.comp _)

private theorem indepInProof_10 {j : ℕ} {L : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal L) :
    IsUniformLocal (digitAt p 0 ∘ L) ∧ IsUniformLocal (down p j ∘ L) ∧ Indep (digitAt p 0 ∘ L) (down p j ∘ L) :=
  indepIff.1 (equivOfBijective hL (bijectiveGtZMod_2 j))
private theorem zModIdentity_347 {j : ℕ} (i : ℕ) (L : MixedSampleSpace → ZMod (p ^ (j + 1))) :
    digitAt p i ∘ down p j ∘ L = digitAt p (i + 1) ∘ L := funext fun _ => zModIdentity_27 i j _
omit [W.IsDense] in
private theorem polynomialIdentityEqZMod_4 {i j : ℕ} (hi : i ≤ j) {L : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal L) :
    entropyFiltration W (lowDigits p (i + 1) ∘ L) = entropyFiltration W (digitAt p 0 ∘ L) ⊞₂ entropyFiltration W (lowDigits p i ∘ down p j ∘ L) := by
  rw [← (entropyFiltration_pair_and_orthogonal_of_indep ((indepInProof_10 hL).2.2.mono (fun _ _ e => e) (dependsOnGt _ _))).1]
  refine leAntisymmSetoidBoundEq (fun _ _ e => (polynomialIdentityIffZMod (by omega)).2 fun a ha => ?_) fun _ _ e => ?_
  · rcases a with _ | a
    · exact congrArg Prod.fst e
    · simpa only [Function.comp, zModIdentity_27] using (polynomialIdentityIffZMod hi).1 (congrArg Prod.snd e) a (by omega)
  · have e := (polynomialIdentityIffZMod (by omega)).1 e
    exact Prod.ext (e 0 (by omega)) ((polynomialIdentityIffZMod hi).2 fun a ha => by
      simpa only [Function.comp, zModIdentity_27] using e (a + 1) (by omega))
omit [W.IsDense] in
private theorem zModIdentity_30 {j : ℕ} {L : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal L) :
    entropyFiltration W L = entropyFiltration W (digitAt p 0 ∘ L) ⊞₂ entropyFiltration W (down p j ∘ L) := by
  simpa only [Function.comp_def, polynomialIdentityEqX] using polynomialIdentityEqZMod_4 (W := W) le_rfl hL

theorem matrixEqZMod_2 {j : ℕ} {L : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal L) :
    truncEntropySum W (j + 1) L = (j : ℝ≥0) • entropyFiltration W (digitAt p 0 ∘ L) ⊞₂ truncEntropySum W j (down p j ∘ L) ∧
    truncEntropySum W (j + 1) L = truncEntropySum W j (lowDigits p j ∘ L) ⊞₂ entropyFiltration W (lowDigits p j ∘ L) := by
  obtain ⟨𝒦, flat, digit⟩ := zModStrictBound (W := W) hL
  have low : ∀ i < j + 1, entropyFiltration W (lowDigits p i ∘ L) ∈ 𝒦 := fun i hi =>
    polynomialIdentityEqZMod_2 (W := W) (E := L) hi.le ▸ zModMembership_3 hL (coneGen flat) digit (Finset.range_subset_range.2 hi.le)
  have high : ∀ i ∈ Finset.range j, entropyFiltration W (lowDigits p i ∘ down p j ∘ L) ∈ 𝒦 := fun i hi => by
    rw [polynomialIdentityEqZMod_2 (Finset.mem_range.1 hi).le]
    exact zModMembership_3 (indepInProof_10 hL).2.1 (coneGen flat)
      (fun a ha => zModIdentity_347 a L ▸ digit (a + 1) (by omega)) (rangeIdentity_30 hi)
  constructor
  · rw [truncEntropySum, spanIdentity_25 flat low, polynomialIdentityEqZMod_2 (Nat.zero_le _), Finset.range_zero, zModEqZero_4, xIdentity,
      spanIdentity fun i hi => polynomialIdentityEqZMod_4 (Finset.mem_range.1 hi).le hL,
      spanIdentity_5 flat (fun _ _ => digit 0 (by omega)) high, spanEqCard flat (digit 0 (by omega)), Finset.card_range]
    rfl
  · rw [truncEntropySum, spanIdentity_22 flat low]
    refine congrArg (· ⊞₂ _) (spanIdentity fun i hi => congrArg _ (funext fun ω => ?_))
    exact (polynomialIdentityIdentity_5 (Finset.mem_range.1 hi).le j.le_succ _).symm

private theorem indicatorIdentityMemMatrix (D : PrimeDigitModel W) {j : ℕ} {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) :
    ∃ 𝒦 : Set W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧ (∀ γ, IsBoundedWeight p γ → ∀ i < j, D.weightedFiltration γ (digitAt p i ∘ E) ∈ 𝒦) ∧ ∀ x ∈ 𝒦, IsPolarToInvariants x :=
  let ⟨𝒦, flat, mem, topInProof_2, _⟩ := D.flat (zModGt hE)
  ⟨𝒦, flat, fun γ hγ i hi => mem γ ⟨i, hi⟩ hγ, fun x hx => (topInProof_2 x hx).1⟩

theorem spanRange_5 {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, IsBoundedWeight p (γ i)) : IsCenteredEquivariant (digitFiltration D j γ) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · rw [digitFiltration, spanIdentity_2]
    exact spanIdentity fun i hi => D.eqv _ (h i) g _ (zMod_17 hE (Finset.mem_range.1 hi))
  · obtain ⟨𝒦, flat, mem, topInProof_2⟩ := indicatorIdentityMemMatrix D hE
    exact topInProof_2 _ ((coneGen flat).spanInProof fun i hi => mem _ (h i) i (Finset.mem_range.1 hi))
theorem spanRangeIdentity {j : ℕ} {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i, IsBoundedWeight p (γ i)) (h' : ∀ i, IsBoundedWeight p (γ' i)) (c : ℝ≥0)
    {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) : digitFiltration D j (γ + γ') E = digitFiltration D j γ E ⊞₂ digitFiltration D j γ' E ∧
      digitFiltration D j (c • γ) E = c • digitFiltration D j γ E ∧
      conePairing (digitFiltration D j γ E) (digitFiltration D j γ' E) = ∑ i ∈ Finset.range j, ∫ μ, (γ i μ * γ' i μ : ℝ) ∂D.m := by
  obtain ⟨𝒦, flat, mem, -⟩ := indicatorIdentityMemMatrix D hE
  have m := fun i (hi : i ∈ Finset.range j) => mem _ (h i) i (Finset.mem_range.1 hi)
  have m' := fun i (hi : i ∈ Finset.range j) => mem _ (h' i) i (Finset.mem_range.1 hi)
  have u := fun i (hi : i ∈ Finset.range j) => zMod_17 hE (Finset.mem_range.1 hi)
  unfold digitFiltration
  refine ⟨?_, ?_, ?_⟩
  · rw [← spanIdentity_5 flat m m']
    exact spanIdentity fun i hi => D.add (h i) (h' i) (u i hi)
  · rw [spanIdentity_3]
    exact spanIdentity fun i hi => D.smul (h i) (u i hi) c
  · rw [matrixIdentity_40 flat ((coneGen flat).spanInProof m) m']
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [matrixIdentity, matrixIdentity_40 flat (m' i hi) m, Finset.sum_eq_single_of_mem i hi, matrixIdentity, D.lowIdentity (h i) (h' i) (u i hi)]
    intro k hk hki
    exact matrixEqZero_3 (indepZMod_2 hE (Finset.mem_range.1 hi) (Finset.mem_range.1 hk) hki.symm)
      ((D.eqvRefl (h' i)).isCentered _ (u i hi)) ((D.eqv _ (h' i)).aevalEqU (u i hi)) ((D.eqv _ (h k)).aevalEqU (u k hk))
theorem spanRangeIdentity_2 {j : ℕ} {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) : digitFiltration D j (fun _ => 1) E = entropyFiltration W E := by
  obtain ⟨𝒦, flat, digit⟩ := zModStrictBound (W := W) hE
  rw [zModIdentity_38, zModEqSpan_2 hE flat digit subset_rfl]
  exact spanIdentity fun i hi => D.one _ (zMod_17 hE (Finset.mem_range.1 hi))
theorem spanRangeIdentity_5 {j n : ℕ} (h : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsBoundedWeight p (γ i)) {E : MixedSampleSpace → ZMod (p ^ n)}
    (hE : IsUniformLocal E) : (digitFiltration D j γ).up n E = digitFiltration D n (fun i => if i < j then γ i else 0) E := by
  obtain ⟨𝒦, flat, mem, -⟩ := indicatorIdentityMemMatrix D hE
  unfold PrimePowerFiltrationRule.up digitFiltration
  beta_reduce
  rw [spanIdentity_44 flat h (fun i hi => by rw [ite_eq_left hi]; exact mem _ (hγ i) i (hi.trans_le h))
    fun i hi hi' => by rw [ite_eq_right hi.not_gt, D.aevalIff (zMod_17 hE hi')]]
  refine spanIdentity fun i hi => ?_
  rw [ite_eq_left (Finset.mem_range.1 hi)]
  exact congrArg _ (funext fun ω => zModIdentity_7 (Finset.mem_range.1 hi) h _)
private theorem spanRangeEqIndicatorIdentity_2 {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsBoundedWeight p (γ i)) {L : MixedSampleSpace → ZMod (p ^ (j + 1))}
    (hL : IsUniformLocal L) : digitFiltration D (j + 1) γ L =
      D.weightedFiltration (γ 0) (digitAt p 0 ∘ L) ⊞₂ digitFiltration D j (fun i => γ (i + 1)) (down p j ∘ L) := by
  obtain ⟨𝒦, flat, mem, -⟩ := indicatorIdentityMemMatrix D hL
  unfold digitFiltration
  simp only [zModIdentity_347]
  exact spanIdentity_25 flat fun i hi => mem _ (hγ i) i hi
theorem matrixLow {j n : ℕ} (h : j ≤ n) {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) {x x' : W.M.F}
    (hx : IsFixedByStabilizer (lowDigits p j ∘ E) x) (hx' : IsFixedByStabilizer (lowDigits p j ∘ E) x') (hn : IsAsymptotic (truncEntropySum W j (lowDigits p j ∘ E)) x x') :
    IsAsymptotic (truncEntropySum W n E) x x' := by
  induction n, h using Nat.le_induction with
  | base => simpa only [Function.comp_def, polynomialIdentityEqX] using hn
  | succ n h ih =>
    have hEImpl : IsUniformLocal (lowDigits p n ∘ E) := hE.comp (polynomialIdentityZMod n.le_succ)
    have e : lowDigits p j ∘ E = lowDigits p j ∘ lowDigits p n ∘ E := funext fun ω => (polynomialIdentityIdentity_5 h n.le_succ _).symm
    rw [e] at hx hx' hn
    obtain ⟨B, hB⟩ := existsIndRangeIdentity hEImpl
    have comapBound : ∀ {y : W.M.F}, IsFixedByStabilizer (lowDigits p n ∘ E) y → L2Filtration.PairingsCancelOnSteps (B.top W) (B.existsCharZeroIsAlgClosed W) y := fun hy =>
      FamElimInrDepNilData.topInProof_3 (hy.on hB.ge)
    rw [(matrixEqZMod_2 hE).2, ← hB.top]
    exact leAntisymmLeOfLeOfEq (ih hEImpl hx hx' hn) B.topInProof B.topInProof (comapBound (hx.mono (dependsOnGt _ _))) (comapBound (submoduleMatrixMatrix hEImpl))
      (comapBound (hx'.mono (dependsOnGt _ _))) (comapBound (submoduleMatrixMatrix hEImpl))
theorem IsAsymptotic.zMod_3 {j : ℕ} {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) (hp : 3 ≤ p) {γ : ℕ → ℝ → ℝ≥0}
    (hγ : ∀ i, IsBoundedWeight p (γ i)) {x : W.M.F} (h : IsAsymptotic (truncEntropySum W j E) x (digitFiltration D j γ E)) :
    (∀ t : ℝ≥0, IsPolarToInvariants (x ⊞₂ t • truncEntropySum W j E)) ∧ IntegrableDoubleFactorialCondition x := by
  obtain ⟨B, hB⟩ := existsIndRangeIdentity hE
  obtain ⟨topInProof, n, n', comapBound, -⟩ := matrixSpanRange (D := D) hE hB
  refine ⟨IsAsymptotic.topInProof_2 topInProof (comapBound γ hγ) h ((spanRange_5 hγ).isCentered E hE) fun q hq => ?_, ?_⟩
  · exact (matrixIdentity_97 topInProof ⟨n.1, n.2.monoSubsetUnionLeft hE.1⟩ ⟨n'.1, n'.2.monoSubsetUnionLeft⟩ hq).imp_right And.left
  · obtain ⟨𝒦, flat, mem, -⟩ := indicatorIdentityMemMatrix D hE
    have sub := D.spanGtIndicatorIdentity hp (zModGt hE) (fun i => γ i) fun i => hγ i
    rw [← spanIdentity_31 flat fun i hi => mem _ (hγ i) i hi] at sub
    rw [IntegrableDoubleFactorialCondition, h.castGtNeSec.1, h.castGtNeSec.2.1]
    exact sub

omit [Fact p.Prime] in
private theorem indicatorBaseIdentity_2 (η l μ : ℝ) : windowIndicator η l μ = 0 ∨ windowIndicator η l μ = 1 := by
  by_cases h : μ ∈ window η l <;> simp [windowIndicator, h]
private theorem constIndicatorBase : IsBoundedWeight p 1 := IsBoundedWeight.const 1
private theorem indicatorBase_5 (η l : ℝ) : IsBoundedWeight p (1 - windowIndicator η l) := constIndicatorBase.intermediateFieldGt (indicatorBase_2 (p := p) η l).1
private theorem indicatorBaseEqOne_3 (η l : ℝ) : windowIndicator η l + (1 - windowIndicator η l) = 1 :=
  funext fun μ => by rcases indicatorBaseIdentity_2 η l μ with h | h <;> simp [h]
theorem exactsConst {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : IsBoundedWeight p γ) (i : ℕ) : IsBoundedWeight p (liftDigitWeight η l j ϱ γ i) := by
  have ite : ∀ (c : Prop) [Decidable c] {γ : ℝ → ℝ≥0}, IsBoundedWeight p γ → IsBoundedWeight p (if c then γ else 0) := fun c _ γ h => by
    split_ifs
    exacts [h, IsBoundedWeight.const 0]
  exact ((ite _ ((indicatorBase_2 η l).smul ϱ)).add (ite _ (hγ.mul (indicatorBase_5 η l)))).add
    (ite _ (hγ.mul (indicatorBase_2 η l)))
private theorem integrableGt_3 (D : PrimeDigitModel W) {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) :
    Integrable (fun μ => (γ μ : ℝ)) D.m := by
  obtain ⟨fin, supp, -⟩ := D.isFiniteMeasureEqReal
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [show Set.Ico 1 (p : ℝ) ∈ ae D.m from supp] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
private theorem integrableGtGaussianReal (D : PrimeDigitModel W) {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) D.m := integrableGt_3 D (hγ.mul hγ')
private theorem rangeEqIndicatorBase (j : ℕ) (ϱ realInProof_38 : ℝ≥0) (γ γ' : ℝ → ℝ≥0) (μ : ℝ) :
    ∑ i ∈ Finset.range (j + 1), (liftDigitWeight η l j ϱ γ i μ * liftDigitWeight η l j realInProof_38 γ' i μ : ℝ) =
      ϱ * realInProof_38 * (j * windowIndicator η l μ) + γ μ * γ' μ := by
  rcases indicatorBaseIdentity_2 η l μ with h | h
  · rw [Finset.sum_eq_single_of_mem 0 (by simp) fun i _ hi => by simp [liftDigitWeight, ite_apply, h, hi]]
    simp [liftDigitWeight, ite_apply, h]
  · rw [Finset.sum_range_succ, Finset.sum_congr rfl (g := fun _ => (ϱ * realInProof_38 : ℝ)) fun i hi => by
      simp [liftDigitWeight, ite_apply, h, Finset.mem_range.1 hi, (Finset.mem_range.1 hi).ne]]
    simp [liftDigitWeight, ite_apply, h, mul_comm]
omit [Fact p.Prime] in
private theorem IsAdmissibleWindow.aevalIdentity_8 (h : IsAdmissibleWindow p η l) : 3 ≤ p := le_trans (by norm_num) h.seven_le
theorem matrixEqMeasure (h : IsAdmissibleWindow p η l) {j : ℕ} {ϱ realInProof_38 : ℝ≥0} {γ γ'} (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ')
    {L : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal L) : conePairing (liftDigitFiltration D η l j ϱ γ L) (liftDigitFiltration D η l j realInProof_38 γ' L) =
      ϱ * realInProof_38 * (j * windowMass η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂logMeasure p := by
  rw [liftDigitFiltration, liftDigitFiltration, (spanRangeIdentity (exactsConst hγ) (exactsConst hγ') 0 hL).2.2, ← integral_finsetSum _ fun i _ =>
    integrableGtGaussianReal D (exactsConst hγ i) (exactsConst hγ' i)]
  simp only [rangeEqIndicatorBase]
  rw [integral_add (((integrableGt_3 D (indicatorBase_2 η l)).const_mul _).const_mul _) (integrableGtGaussianReal D hγ hγ'),
    integral_const_mul, integral_const_mul, D.measureIdentity_2 h.aevalIdentity_8, h.indicatorBaseIdentity.1]

section digitInProof_2
variable {j : ℕ} {E : MixedSampleSpace → ZMod (p ^ j)}
private theorem spanRangeIndicatorBase_3 : IsCenteredEquivariant (windowDigitFiltration D η l j) := spanRange_5 fun _ => indicatorBase_2 η l
private theorem subalgebraInProof_112 : IsCenteredEquivariant (offWindowDigitFiltration D η l j) := spanRange_5 fun _ => indicatorBase_5 η l
private theorem subalgebraIdentity_12 (hE : IsUniformLocal E) : windowDigitFiltration D η l j E ⊞₂ offWindowDigitFiltration D η l j E = entropyFiltration W E := by
  rw [← spanRangeIdentity_2 (D := D) hE, ← indicatorBaseEqOne_3 η l]
  exact (spanRangeIdentity (fun _ => indicatorBase_2 η l) (fun _ => indicatorBase_5 η l) 0 hE).1.symm
private theorem matrixEqZero_68 (hE : IsUniformLocal E) : conePairing (windowDigitFiltration D η l j E) (offWindowDigitFiltration D η l j E) = 0 := by
  rw [windowDigitFiltration, offWindowDigitFiltration, (spanRangeIdentity (fun _ => indicatorBase_2 η l) (fun _ => indicatorBase_5 η l) 0 hE).2.2]
  refine Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae (.of_forall fun μ => ?_)
  rcases indicatorBaseIdentity_2 η l μ with h | h <;> simp [h]
private theorem powEqMul_24 (h : IsAdmissibleWindow p η l) (hE : IsUniformLocal E) : radius (windowDigitFiltration D η l j E) ^ 2 = j * windowMass η := by
  have sq : ∀ μ, (windowIndicator η l μ * windowIndicator η l μ : ℝ) = windowIndicator η l μ := fun μ => by
    rcases indicatorBaseIdentity_2 η l μ with h | h <;> simp [h]
  rw [← matrixEqPow, windowDigitFiltration, (spanRangeIdentity (fun _ => indicatorBase_2 η l) (fun _ => indicatorBase_2 η l) 0 hE).2.2]
  simp [sq, D.measureIdentity_2 h.aevalIdentity_8, h.indicatorBaseIdentity.1]
private theorem matrixEqSubalgebra (hE : IsUniformLocal E) : conePairing (entropyFiltration W E) (offWindowDigitFiltration D η l j E) = radius (offWindowDigitFiltration D η l j E) ^ 2 := by
  have compl := fun _ : ℕ => indicatorBase_5 (p := p) η l
  rw [← matrixEqPow, ← spanRangeIdentity_2 (D := D) hE, offWindowDigitFiltration, (spanRangeIdentity (fun _ => constIndicatorBase) compl 0 hE).2.2,
    (spanRangeIdentity compl compl 0 hE).2.2]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (.of_forall fun μ => ?_)
  rcases indicatorBaseIdentity_2 η l μ with h | h <;> simp [h]
end digitInProof_2

section F
variable {j : ℕ} {A A' : PrimePowerFiltrationRule W j}
private theorem indIndep (hA : IsCenteredEquivariant A) : IsCenteredEquivariant (lowDigitExtension A) := by
  refine ⟨fun g L hL => ?_, fun L hL => ?_⟩ <;> obtain ⟨e, L₁, ind⟩ := indepInProof_10 hL
  · rw [lowDigitExtension, isometrySmulLipschitzWithEq, locIdentity g e.1, hA.eqv g _ L₁]
    rfl
  · exact (polynomialIffMatrixCondition ind (matrixCondition e.1) (submoduleMatrix_3 e.1) (hA.eqv.aevalEqU L₁)).2 (hA.isCentered _ L₁)
omit [W.IsDense] in
private theorem addIdentity_281 {n : ℕ} (h : j ≤ n) (A : PrimePowerFiltrationRule W j) : (lowDigitExtension A).up (n + 1) = lowDigitExtension (A.up n) := funext fun L => by
  have e₁ : digitAt p 0 ∘ lowDigits p (j + 1) ∘ L = digitAt p 0 ∘ L := funext fun ω => zModIdentity_7 (by omega) (by omega) _
  have e₂ : down p j ∘ lowDigits p (j + 1) ∘ L = lowDigits p j ∘ down p n ∘ L := funext fun ω => (polynomialIdentityIdentity_8 h _).symm
  simp only [PrimePowerFiltrationRule.up, lowDigitExtension, e₁, e₂]
private theorem zModIdentity_115 {L L' : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal (pairVariables L L')) {x y : W.M.F}
    (hx : IsFixedByStabilizer (down p j ∘ L) x) (hy : IsFixedByStabilizer (down p j ∘ L') y) :
    (entropyFiltration W (digitAt p 0 ∘ L) ⊞₂ x) ⊞₂ (entropyFiltration W (digitAt p 0 ∘ L') ⊞₂ y) = entropyFiltration W (pairVariables (digitAt p 0 ∘ L) (digitAt p 0 ∘ L')) ⊞₂ (x ⊞₂ y) ∧
    entropyFiltration W (pairVariables (digitAt p 0 ∘ L) (digitAt p 0 ∘ L')) ⊞₂ (x ⊞₂ y) = (entropyFiltration W (pairVariables (digitAt p 0 ∘ L) (digitAt p 0 ∘ L')) ⊞₂ x) ⊞₂ y ∧
    IsUniformLocal (pairVariables (down p j ∘ L) (down p j ∘ L')) ∧
    Indep (pairVariables (digitAt p 0 ∘ L) (digitAt p 0 ∘ L')) (pairVariables (down p j ∘ L) (down p j ∘ L')) := by
  have all : IsUniformLocal (pairVariables (pairVariables (digitAt p 0 ∘ L) (digitAt p 0 ∘ L')) (pairVariables (down p j ∘ L) (down p j ∘ L'))) :=
    (equivOfBijective hL ((bijectiveGtZMod_2 j).prodMap (bijectiveGtZMod_2 j))).comp
      (uniqueApplySymmApply (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨low, high, ind⟩ := indepIff.1 all
  obtain ⟨e, e', algebraicIndependentNeZero⟩ := indepIff.1 low
  have hx := hx.mono (submoduleInjective _ (down p j ∘ L'))
  have hy := hy.mono (submoduleInjective_2 (down p j ∘ L) _)
  refine ⟨?_, (distIdentity_3 ind (matrixCondition low.1) (submoduleMatrix_3 low.1) hx hy).2, high, ind⟩
  rw [(entropyFiltration_pair_and_orthogonal_of_indep algebraicIndependentNeZero).1]
  exact (distIdentity_2 ind (matrixCondition e.1) (matrixCondition e'.1) ((entropyFiltration_pair_and_orthogonal_of_indep (W := W) algebraicIndependentNeZero).1 ▸ matrixCondition low.1)
    ((submoduleMatrix_3 e.1).mono (submoduleInjective _ _)) ((submoduleMatrix_3 e'.1).mono (submoduleInjective_2 _ _)) hx hy).2.2
private theorem addGtSubmodule (hA : Eqv A) (hF : Le A (entropyFiltration W)) (hA' : Eqv A') (h : Le A A') : Le (lowDigitExtension A) (lowDigitExtension A') := by
  intro L L' hL
  obtain ⟨κ, hκ⟩ := zModIdentity_20 (p := p) j
  have hS := addGt_2 hL
  have high := fun {M : MixedSampleSpace → ZMod (p ^ (j + 1))} (hM : IsUniformLocal (pairVariables M L')) =>
    indepIff.1 (indHf hM (addMonoidHomZMod j) (addMonoidHomZMod j))
  have fix' := hA'.aevalEqU (high hL).2.1
  obtain ⟨s₁, s₂, -, -⟩ := zModIdentity_115 hS (hA.aevalEqU (high hS).1) fix'
  obtain ⟨t₁, -, u, ind⟩ := zModIdentity_115 hL (hA.aevalEqU (high hL).1) fix'
  have sum := (indepIff.1 (addGt_2 u)).1
  have fn : IsDeterminedBy (fun ω => (down p j ∘ L) ω + (down p j ∘ L') ω) (pairVariables (down p j ∘ L) (down p j ∘ L')) :=
    dependsOnGt (fun c : _ × _ => c.1 + c.2) _
  have low : entropyFiltration W (pairVariables (digitAt p 0 ∘ fun ω => L ω + L' ω) (digitAt p 0 ∘ L')) = entropyFiltration W (pairVariables (digitAt p 0 ∘ L) (digitAt p 0 ∘ L')) := by
    refine leAntisymmSetoidBoundEq (fun _ _ e => ?_) fun _ _ e => ?_ <;> simp only [Prod.mk.injEq, Function.comp, zModIdentity_5] at e ⊢
    exacts [⟨by rw [e.1, e.2], e.2⟩, ⟨add_right_cancel (e.2 ▸ e.1), e.2⟩]
  have carry := addIdentity_163 hA hF sum (ind.symm.mono fn fun _ _ e => e) fun c => κ c.1 c.2
  have loc := ind.1
  rw [lowDigitExtension, lowDigitExtension, lowDigitExtension, s₁, s₂, t₁, low, ← h _ _ u, (distIdentity_3 ind (matrixCondition loc) (submoduleMatrix_3 loc)
    ((hA.aevalEqU sum).mono fn) (fix'.mono (submoduleInjective_2 _ _))).2, ← carry]
  simp only [Function.comp_def, hκ]
end F

set_option linter.unusedVariables false in
theorem algebIdentity_2 (h : IsAdmissibleWindow p η l) : IsGoodRule D η l 0 fun _ => 0 where
  isCenteredEquivariant := ⟨fun g _ _ => valueEqZero_4 g, fun _ _ => matrixCondition_3⟩
  unit _ _ _ := rfl
  flat _ _ _ := rfl
  isAsymptotic_digitFiltration _ _ := leAntisymmTransEq_2 (t := 0) (congrArg (· ⊞₂ _) (spanEqZero _).symm)
  mass _ _ := by simp
  le_lowDigitExtension _ _ _ := rfl
namespace IsGoodRule
variable (h : IsAdmissibleWindow p η l) {j : ℕ} {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G)
include h hG
theorem powEqFinrank {E} (hE : IsUniformLocal E) : radius (G E) ^ 2 = j * windowMass η := by rw [(hG.isAsymptotic_digitFiltration E hE).castGtNeSec.2.1, powEqMul_24 h hE]
theorem injectiveNotMemRange {E} (hE : IsUniformLocal E) : G E ⊞₂ offWindowDigitFiltration D η l j E = entropyFiltration W E ∧ conePairing (G E) (offWindowDigitFiltration D η l j E) = 0 := by
  obtain ⟨B, hB⟩ := existsIndRangeIdentity hE
  obtain ⟨topInProof, -, -, comapBound, -⟩ := matrixSpanRange (D := D) hE hB
  have le := matrixBound_28 (x := G E) topInProof (comapBound _ fun _ => indicatorBase_2 η l) (comapBound _ fun _ => indicatorBase_5 η l)
  change conePairing (G E) (offWindowDigitFiltration D η l j E) ≤ conePairing (windowDigitFiltration D η l j E) (offWindowDigitFiltration D η l j E) + asymptoticDist _ _ (windowDigitFiltration D η l j E) * _ at le
  rw [hG.isAsymptotic_digitFiltration E hE, zero_mul, add_zero, matrixEqZero_68 hE] at le
  have top := powEqMatrix (windowDigitFiltration D η l j E) (offWindowDigitFiltration D η l j E)
  rw [subalgebraIdentity_12 hE, matrixEqZero_68 hE, powEqMul_24 h hE] at top
  have sq := integrableOnEqIoi (entropyFiltration W E) (G E ⊞₂ offWindowDigitFiltration D η l j E)
  rw [matrixIdentity_74 hE (hG.isCenteredEquivariant.eqv.aevalEqU hE) (subalgebraInProof_112.eqv.aevalEqU hE), powEqMatrix, hG.powEqFinrank h hE, hG.mass E hE, matrixEqSubalgebra hE,
    top] at sq
  have nonneg := sq_nonneg (dist (entropyFiltration W E) (G E ⊞₂ offWindowDigitFiltration D η l j E))
  exact ⟨(dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))).symm, by linarith⟩
theorem succHG : Le G (entropyFiltration W) :=
  actInProof_8 (aLeExp hG.isCenteredEquivariant hG.isCenteredEquivariant.eqv subalgebraInProof_112.eqv hG.flat) (fun _ _ => rfl) fun _ hE => (hG.injectiveNotMemRange h hE).1
theorem matrixGtIndicatorBase {n : ℕ} (hn : j ≤ n) : IsCenteredEquivariant (G.up n) ∧ Le (G.up n) (G.up n) ∧ Le (G.up n) (entropyFiltration W) ∧
    (∀ (β : (ZMod (p ^ n))ˣ) E, IsUniformLocal E → G.up n (fun ω => β * E ω) = G.up n E) ∧
    (∀ E, IsUniformLocal E → conePairing (entropyFiltration W E) (G.up n E) = j * windowMass η) ∧
    ∀ E, IsUniformLocal E → IsAsymptotic (truncEntropySum W n E) (G.up n E) (digitFiltration D n (fun i => if i < j then windowIndicator η l else 0) E) := by
  have low := fun {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) => hE.comp (polynomialIdentityZMod hn)
  refine ⟨eqvTopGt hG.isCenteredEquivariant (polynomialIdentityZMod hn), actGt_4 hG.flat (polynomialIdentityZMod hn) (polynomialIdentityIdentity_2 hn), fun E E' hE => ?_,
    fun β E hE => ?_, fun E hE => ?_, fun E hE => ?_⟩
  · obtain ⟨u, -, ind⟩ := indepIff.1 hE
    have := addIdentity_163 hG.isCenteredEquivariant.eqv (hG.succHG h) (low u) (ind.mono (dependsOnGt _ _) fun _ _ e => e) (lowDigits p j)
    rw [boxMidIdentityEq, boxMidIdentityEq (G.up n E)]
    simpa only [PrimePowerFiltrationRule.up, Function.comp_def, polynomialIdentityIdentity_2 hn] using this
  · obtain ⟨β', hβ⟩ := isUnitPolynomialIdentity hn β.isUnit
    simpa only [PrimePowerFiltrationRule.up, Function.comp_def, polynomialIdentityIdentity hn, hβ] using hG.unit β' _ (low hE)
  · obtain ⟨B, hB⟩ := existsIndRangeIdentity hE
    obtain ⟨B₁, B₂, split, h₁, h₂⟩ := existsZModRange hE hB (Finset.range_subset_range.2 hn)
    obtain ⟨u, u', ind⟩ := indepIff.1 (zModRange hE (Finset.range_subset_range.2 hn))
    have fix : IsFixedByStabilizer (zMod_30 p (Finset.range j) E) (G.up n E) := (hG.isCenteredEquivariant.eqv.aevalEqU (low hE)).mono
      (zMod_46 fun _ _ e => (polynomialIdentityIffZMod hn).2 (by simpa using e))
    rw [← hB.top, split.topIdentity.1, h₁.top, h₂.top, boxMidIdentityEq, matrixIdentity_51 ind.symm (matrixCondition u'.1) (submoduleMatrix_3 u'.1)
      (submoduleMatrix_3 u.1) fix, ← polynomialIdentityEqZMod_2 hn, hG.mass _ (low hE)]
  · rw [← spanRangeIdentity_5 hn (fun _ => indicatorBase_2 η l) hE]
    exact matrixLow hn hE (hG.isCenteredEquivariant.eqv.aevalEqU (low hE)) (spanRangeIndicatorBase_3.eqv.aevalEqU (low hE)) (hG.isAsymptotic_digitFiltration _ (low hE))
theorem eqvReflInd : IsCenteredEquivariant (lowDigitExtension G) := indIndep hG.isCenteredEquivariant
theorem indIndepEq {L} (hL : IsUniformLocal L) : lowDigitExtension G L ⊞₂ offWindowHighDigits D η l j L = entropyFiltration W L := by
  obtain ⟨e, L₁, ind⟩ := indepInProof_10 hL
  rw [lowDigitExtension, offWindowHighDigits, ← (distIdentity_3 ind (matrixCondition e.1) (submoduleMatrix_3 e.1) (hG.isCenteredEquivariant.eqv.aevalEqU L₁) (subalgebraInProof_112.eqv.aevalEqU L₁)).2,
    (hG.injectiveNotMemRange h L₁).1, zModIdentity_30 hL]
theorem matrixEqLog {L} (hL : IsUniformLocal L) : conePairing (entropyFiltration W L) (lowDigitExtension G L) = Real.log p + j * windowMass η ∧
    radius (lowDigitExtension G L) ^ 2 = Real.log p + j * windowMass η := by
  obtain ⟨e, L₁, ind⟩ := indepInProof_10 hL
  have prod := fun {y : W.M.F} (hy : IsFixedByStabilizer (down p j ∘ L) y) =>
    (distIdentity_51 ind (matrixCondition e.1) (submoduleMatrix_3 e.1) hy (hG.isCenteredEquivariant.eqv.aevalEqU L₁) 1 1).1
  simp only [one_smul, NNReal.coe_one, one_mul, radius_sq_entropyFiltration_eq_entropy e.1, e.H, ZMod.card] at prod
  rw [zModIdentity_30 hL, ← matrixEqPow, lowDigitExtension, prod (submoduleMatrix_3 L₁.1), prod (hG.isCenteredEquivariant.eqv.aevalEqU L₁), hG.mass _ L₁, matrixEqPow,
    hG.powEqFinrank h L₁]
  exact ⟨rfl, rfl⟩
theorem valuationEqOne_28 (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : IsUniformLocal L) : lowDigitExtension G (fun ω => β * L ω) = lowDigitExtension G L := by
  obtain ⟨e, L₁, ind⟩ := indepInProof_10 hL
  obtain ⟨κ, hκ⟩ := zModEqPolynomialIdentity j (β : ZMod (p ^ (j + 1)))
  obtain ⟨β', hβ⟩ := isUnitPolynomialIdentity j.le_succ β.isUnit
  obtain ⟨u, algebraicIndependentNeZero⟩ := ind.symm.mvPolynomialDvdAeval L₁ fun _ => β'.mulLeft
  have low : entropyFiltration W (digitAt p 0 ∘ fun ω => (β : ZMod (p ^ (j + 1))) * L ω) = entropyFiltration W (digitAt p 0 ∘ L) := by
    refine leAntisymmSetoidBoundEq (fun _ _ e => ?_) fun _ _ e => ?_ <;> simp only [Function.comp, zModIdentity_6] at e ⊢
    exacts [by rw [e], mul_left_cancel₀ ((isUnitIffZMod _).1 β.isUnit) e]
  have carry := addIdentity_163 hG.isCenteredEquivariant.eqv (hG.succHG h) u algebraicIndependentNeZero κ
  rw [lowDigitExtension, lowDigitExtension, low, ← hG.unit β' _ L₁]
  simpa only [Function.comp_def, hκ, ← hβ, Units.mulLeft_apply] using carry
theorem eqvReflEqv_2 : Le (lowDigitExtension G) (lowDigitExtension G) := addGtSubmodule hG.isCenteredEquivariant.eqv (hG.succHG h) hG.isCenteredEquivariant.eqv hG.flat
theorem eqvReflEqv : Le (lowDigitExtension G) (entropyFiltration W) :=
  actInProof_8 (addGtSubmodule hG.isCenteredEquivariant.eqv (hG.succHG h) eqvSubmodule (hG.succHG h)) (fun _ _ => rfl) fun _ hL => (zModIdentity_30 hL).symm
theorem addIdentity_44 {L L' : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal (pairVariables L L')) :
    lowDigitExtension G (fun ω => L ω + p * L' ω) ⊞₂ G.up (j + 1) L' = lowDigitExtension G L ⊞₂ G.up (j + 1) L' := by
  obtain ⟨u, -, hIndepEqInd⟩ := indepIff.1 hL
  obtain ⟨e, L₁, ind⟩ := indepInProof_10 u
  have high := indHf hL (addMonoidHomZMod j) (polynomialIdentityZMod j.le_succ)
  obtain ⟨-, low, algebraicIndependentNeZero⟩ := indepIff.1 high
  have hIndepIdentity_121 : Indep (digitAt p 0 ∘ L) (pairVariables (down p j ∘ L) (lowDigits p j ∘ L')) :=
    ((hIndepEqInd.symm.mono (dependsOnGt (lowDigits p j) L') (dependsOnGt (fun x => (digitAt p 0 x, down p j x)) L)).elimInProof ind).2.mono
      (fun _ _ e => e) fun _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  have cancel := fun {y : W.M.F} hy => (distIdentity_3 (y := y) hIndepIdentity_121 (matrixCondition e.1) (submoduleMatrix_3 e.1) hy
    ((hG.isCenteredEquivariant.eqv.aevalEqU low).mono (submoduleInjective_2 _ _))).2
  have shift : lowDigitExtension G (fun ω => L ω + p * L' ω) =
      entropyFiltration W (digitAt p 0 ∘ L) ⊞₂ G fun ω => (down p j ∘ L) ω + (lowDigits p j ∘ L') ω := by
    simp only [lowDigitExtension, Function.comp_def, ← polynomialIdentityEqMul, addEqZMod]
  rw [shift, lowDigitExtension, PrimePowerFiltrationRule.up, ← cancel ((hG.isCenteredEquivariant.eqv.aevalEqU L₁).mono (submoduleInjective _ _)), ← hG.flat _ _ high,
    cancel ((hG.isCenteredEquivariant.eqv.aevalEqU (indepIff.1 (addGt_2 high)).1).mono (dependsOnGt (fun c : _ × _ => c.1 + c.2) _))]
omit h hG in
private theorem subalgebraMatrix_6 : IsCenteredEquivariant (offWindowHighDigits D η l j) := eqvTopGt subalgebraInProof_112 (addMonoidHomZMod j)
theorem matrixIdentity_57 {L} (hL : IsUniformLocal L) : conePairing (lowDigitExtension G L) (G.up (j + 1) L) = j * windowMass η ∧
    conePairing (offWindowHighDigits D η l j L) (G.up (j + 1) L) = 0 ∧
    ∀ a b : ℝ≥0, IsPolarToInvariants (a • lowDigitExtension G L ⊞₂ b • G.up (j + 1) L) := by
  obtain ⟨eqvRefl, flat, le, -, mass, -⟩ := hG.matrixGtIndicatorBase h j.le_succ
  have fix := (hG.eqvReflInd h).eqv.aevalEqU hL
  have isCartanSubalgebraEqC := (subalgebraMatrix_6 (D := D) (η := η) (l := l)).eqv.aevalEqU hL
  have h₂ := powLeMatrix eqvRefl (ϱ := 1) (by simpa only [one_smul] using le) hL.1 (f := id) hL fix (eqvHy hG.le_lowDigitExtension hL)
  rw [Function.id_comp, zero_mul, sub_zero, PrimePowerFiltrationRule.up, hG.powEqFinrank h (hL.comp (polynomialIdentityZMod j.le_succ))] at h₂
  have h₀ := matrixNonneg eqvRefl flat hL (isCartanSubalgebraEqC.impMono hL.1)
  have h₁ := matrixBound (G.up (j + 1) L) (lowDigitExtension G L) (offWindowHighDigits D η l j L)
  rw [hG.indIndepEq h hL, matrixIdentity _ (entropyFiltration W L), mass L hL] at h₁
  have e₁ : conePairing (G.up (j + 1) L) (lowDigitExtension G L) = j * windowMass η := by linarith
  have e₂ : conePairing (G.up (j + 1) L) (offWindowHighDigits D η l j L) = 0 := by linarith
  refine ⟨(matrixIdentity _ _).trans e₁, (matrixIdentity _ _).trans e₂, fun a b => ?_⟩
  obtain ⟨B, hB⟩ := existsIndRangeIdentity hL
  obtain ⟨topInProof, topInProof_2, on, comapBound⟩ := aevalIdentity_5 ⟨(hG.eqvReflInd h).isCentered L hL, fix.on hB.ge⟩ ⟨subalgebraMatrix_6.isCentered L hL, isCartanSubalgebraEqC.on hB.ge⟩
    ((hG.indIndepEq h hL).trans hB.top.symm)
  have comapBoundZeroLeOneLe := (comapBound _ ((eqvRefl.eqv.aevalEqU hL).on hB.ge)).2 (by rw [hB.top, matrixIdentity, mass L hL, e₁, e₂, add_zero])
  rw [boxMidIdentityEq]
  exact (matrixCondition_5 topInProof ⟨(hG.eqvReflInd h).isCentered L hL, fix.monoSubsetUnionLeft hL.1⟩ ⟨topInProof_2, on.monoSubsetUnionLeft⟩ ((eqvRefl.isCentered L hL).smul b)
    ((topInProof.sEqStep _).2 (IdealIndRenameBindData.smul ((topInProof.sEqStep _).1 comapBoundZeroLeOneLe) b)) a).1
theorem subalgebraMatrixMatrix : IsCenteredEquivariant (offWindowHighDigits D η l j) := subalgebraMatrix_6
theorem matrixInProof_207 {L} (hL : IsUniformLocal L) : IsAsymptotic (truncEntropySum W (j + 1) L) (lowDigitExtension G L) (liftDigitFiltration D η l j 1 1 L) ∧
    IsAsymptotic (truncEntropySum W (j + 1) L) (G.up (j + 1) L) (liftDigitFiltration D η l j 1 0 L) := by
  obtain ⟨e, L₁, ind⟩ := indepInProof_10 hL
  constructor
  · have first : liftDigitWeight η l j 1 1 0 = 1 := by
      refine Eq.trans ?_ (indicatorBaseEqOne_3 η l)
      rcases j with _ | j <;> simp [liftDigitWeight, add_comm]
    have sumMemSubmodule_2 : digitFiltration D j (fun i => liftDigitWeight η l j 1 1 (i + 1)) (down p j ∘ L) = windowDigitFiltration D η l j (down p j ∘ L) := by
      refine spanIdentity fun i hi => congrArg (D.weightedFiltration · _) ?_
      rcases (Nat.succ_le_of_lt (Finset.mem_range.1 hi)).lt_or_eq with hj | hj
      · simp [liftDigitWeight, hj, hj.ne]
      · simp [liftDigitWeight, ← hj]
    rw [liftDigitFiltration, spanRangeEqIndicatorIdentity_2 (exactsConst constIndicatorBase) hL, first, sumMemSubmodule_2, D.one _ e, (matrixEqZMod_2 hL).1]
    exact matrixInProof_149 ind (matrixCondition e.1) (submoduleMatrix_3 e.1) (submoduleMatrixMatrix L₁) (hG.isCenteredEquivariant.eqv.aevalEqU L₁) (spanRangeIndicatorBase_3.eqv.aevalEqU L₁) j
      (hG.isAsymptotic_digitFiltration _ L₁)
  · have coneAckMembershipNe : liftDigitWeight η l j 1 0 = fun i => if i < j then windowIndicator η l else 0 := funext fun i => by simp [liftDigitWeight]
    rw [liftDigitFiltration, coneAckMembershipNe]
    exact (hG.matrixGtIndicatorBase h j.le_succ).2.2.2.2.2 L hL
set_option linter.unusedVariables false in
theorem eqvReflLeSucc {G' : PrimePowerFiltrationRule W (j + 1)} (hG' : IsCenteredEquivariant G') (hF : Le G' (entropyFiltration W)) (h₁ : Le (G.up (j + 1)) G')
    (h₂ : Le G' (lowDigitExtension G)) : Le (G'.up (j + 2)) (lowDigitExtension G') := by
  obtain ⟨eqvRefl, -, le, -⟩ := hG.matrixGtIndicatorBase h j.le_succ
  have up : Le (G'.up (j + 2)) ((lowDigitExtension G).up (j + 2)) :=
    actGt_4 h₂ (polynomialIdentityZMod (j + 1).le_succ) (polynomialIdentityIdentity_2 (j + 1).le_succ)
  rw [addIdentity_281 j.le_succ] at up
  exact Le.trans (hG'.eqv.comp (polynomialIdentityZMod (j + 1).le_succ)) (indIndep eqvRefl) (indIndep hG').eqv up
    (addGtSubmodule eqvRefl.eqv le hG'.eqv h₁)
end IsGoodRule

end ArithmeticProofFramework.ResidueGeometry
