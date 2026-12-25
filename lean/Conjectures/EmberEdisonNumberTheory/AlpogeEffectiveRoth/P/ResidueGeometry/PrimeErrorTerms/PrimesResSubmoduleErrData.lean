module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.OnePointZMod
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.SubmoduleZModCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Box
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.Polynomial
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.PrimeResidueTransfer.BoxCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.Box

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition
open RadialMetricAction

theorem locInProof_9 (z : ℝ) : Loc (ResidueGeometry.submoduleInProof_60 z 0) := ⟨_, ResidueGeometry.dependsOnSubmodule z 0⟩

theorem measureNonpos {z : ℝ} (hz : 0 ≤ z) : fderivEqAdd (productUniformMeasure.map (ResidueGeometry.submoduleInProof_60 z 0)) (measureInProof_4 z) ≤ 0 := by
  classical
  obtain ⟨I, hI, h⟩ := ResidueGeometry.submoduleInProof_83 (J := 0) le_rfl hz 0
  refine ciSup_le fun S => ?_
  have dep : DependsOn (fun ω => ResidueGeometry.submoduleInProof_60 z 0 ω ∈ S) (I : Set MixedAlphabetIndex) := fun ω ω' e => by
    simp only [ResidueGeometry.dependsOnIffElimInr.2 hI e]
  have card : ((ArithmeticAbelianHeightsCondition_6.box z).card : ℝ) = 2 * ⌊Real.exp z⌋ + 1 := by
    have := Int.card_Icc_of_le (a := -⌊Real.exp z⌋) (b := ⌊Real.exp z⌋)
      (by linarith [Int.floor_nonneg.2 (Real.exp_pos z).le])
    rw [ArithmeticAbelianHeightsCondition_6.box, ← Int.cast_natCast, this]
    push_cast
    ring
  have inter : (ArithmeticAbelianHeightsCondition_6.box z : Set ℤ) ∩ S = ((ArithmeticAbelianHeightsCondition_6.box z).filter (· ∈ S) : Finset ℤ) := by
    ext x
    simp
  rw [map_measureReal_apply (measurableInProof (locInProof_9 z)) MeasurableSet.of_discrete, ArithmeticAbelianHeightsCondition_6.measureEqUniformOn,
    uniformOnEqNcard (Finset.finite_toSet _), inter, Set.ncard_coe_finset, Set.ncard_coe_finset, card]
  have := h S
  rw [← ResidueGeometry.submoduleSizeUnivEq dep] at this
  simpa [eventProbability, ArithmeticAbelianHeightsCondition_6.box, Set.preimage] using this

theorem zModLeExp (z : ℝ) (q : ℕ) [NeZero q] : ∃ E : Unit → MixedSampleSpace → ZMod q, (IsUniformLocal fun ω α => E α ω) ∧
    (0 ≤ z → (eventProbability fun ω => ∃ α, E α ω ≠ (ResidueGeometry.submoduleInProof_60 z 0 ω : ZMod q)) ≤ 2 * q / Real.exp z) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have := isProbabilityMeasureMeasure (u := q) (by exact_mod_cast hq)
  obtain ⟨E, hE, h⟩ := IndexOfDiscreteTheory.zModLeMeasure (q := q) (Z := fun _ : Unit => ResidueGeometry.submoduleInProof_60 z 0) fun _ => locInProof_9 z
  refine ⟨E, hE, fun hz => h.trans ?_⟩
  rw [IndexOfDiscreteTheory.measureIdentity_26 (Z := fun ω => ResidueGeometry.submoduleInProof_60 z 0 ω % (q : ℤ)) ((locInProof_9 z).comp (· % (q : ℤ)))]
  refine (addBound_17 _ ((measureInProof_4 z).map (· % (q : ℤ))) _).trans ?_
  linarith [IndexOfDiscreteTheory.discreteMeasurableSpaceLe (locInProof_9 z) (· % (q : ℤ)) (measureInProof_4 z), measureNonpos hz, measureLeExp z hq]

abbrev subringMembership (J : ℝ) : ℝ := (Real.log J)⁻¹ ^ 2
theorem valueNonneg_19 {J : ℝ} (h : 3 ≤ Real.log J) : 0 < subringMembership J ∧ subringMembership J < 1 / 4 := by
  refine ⟨by positivity, ?_⟩
  rw [subringMembership, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
  nlinarith
abbrev idealNeZero (J : ℝ) : ℕ := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).card
abbrev PrimesResCarrier (A : ArithmeticGaussianGeometry) (n : ℕ) (J : ℝ) (Λ : Finset ℝ) : Type 1 :=
  ∀ p : Nat.Primes, J ^ 10 ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ 10 → ResidueGeometry.ExpSymSubmoduleValuationSubringData (p := p) (A.res p) n (subringMembership J) Λ

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {n : ℕ} {J : ℝ} {Λ : Finset ℝ} (𝒥 : PrimesResCarrier A n J Λ)

open Classical in
def RedAlgebraMapMapAlgebraMapOnFunData (C : ℕ) (l : Λ) (j : Fin n) (z : ℝ) (L : MixedSampleSpace → ℤ) (y : A.M.F) (supportLeLog : Finset ℕ) : Prop :=
  A.IsFiniteStepGenerated y ∧ y.firstMoment = 0 ∧ y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
    d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * ResidueGeometry.lo (subringMembership J) l * ResidueGeometry.windowMass (subringMembership J) * z + Real.log J ^ C ∧
    (supportLeLog.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 * idealNeZero J ∧
    ∀ (p : Nat.Primes) h h', p.1 ∉ supportLeLog → ∀ (E : MixedSampleSpace → ZMod ((p : ℕ) ^ n)) (I : Finset MixedAlphabetIndex), IsUniformLocal E →
      SamplePartition.IsSupportedOn (Setoid.ker E) I → SamplePartition.IsSupportedOn (Setoid.ker L) I → ResidueGeometry.sizeInProof_3 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
      dist (A.reduceFiltration p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
        2 * (Real.log J)⁻¹ ^ 5

abbrev zilberPinkHeightsIdentity (J : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, ResidueGeometry.lo (subringMembership J) l ^ 2 * ResidueGeometry.windowMass (subringMembership J)
abbrev subringMembership_3 (J : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, ResidueGeometry.lo (subringMembership J) l * ResidueGeometry.windowMass (subringMembership J)

structure PrimesResLargeErrData (b C : ℕ) (J : ℝ) (Λ : Finset ℝ) (ζ : ∀ P : Nat.Primes, BotStepLinesCases (p := P) (A.res P) n) : Prop where
  largeImpl : 3 ≤ Real.log J
  mem : ∀ l ∈ Λ, 0 < l ∧ ResidueGeometry.hiEnd (subringMembership J) l ≤ Real.log J ^ b
  card : (Λ.card : ℝ) ≤ 2 * Real.log J ^ 2
  matrixNeZero : ∃ 𝒥 : PrimesResCarrier A n J Λ, (∀ P h h', (𝒥 P h h').SubmoduleZModCondition_2 ∧ @ζ P = @tendstoGtElimDistinct _ _ _ _ _ _ _ (𝒥 P h h')) ∧
    ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : MixedSampleSpace → ℤ), C * Real.log J ≤ z → z ≤ 2 * J → ResidueGeometry.MeasureUniformOnCondition J z L →
      ∃ y supportLeLog, RedAlgebraMapMapAlgebraMapOnFunData d 𝒥 C l j z L y supportLeLog

structure PrimesResSubmoduleErrData (c : ℝ) (b C : ℕ) (J κ : ℝ) (ζ : ∀ P : Nat.Primes, BotStepLinesCases (p := P) (A.res P) n) (j : Fin n) (z : ℝ)
    (L : MixedSampleSpace → ℤ) (y : A.M.F) (supportLeLog : Finset ℕ) (err : Nat.Primes → ℝ) : Prop where
  mean : |y.firstMoment| ≤ 4 * Real.log J ^ 2
  valueNonneg_13 : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes, d.D y + ∑ P ∈ T, err P * Real.log P ≤
    (1 + 3 / √(Real.log J)) * (j + 1) * κ * z +
      2 * Real.log J ^ 2 * (Real.log J ^ b * Real.log J ^ C + 2 * c * (Real.log J ^ (b + 5)) ^ 2)
  hCardLeLog : (supportLeLog.card : ℝ) ≤ 2 * (Real.log J)⁻¹ ^ 3 * idealNeZero J
  red : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 → P.1 ∉ supportLeLog →
    ∀ E : Unit → MixedSampleSpace → ZMod ((P : ℕ) ^ n), (IsUniformLocal fun ω α => E α ω) →
    (eventProbability fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4 → dist (A.reduceFiltration P y) (ζ P E (Pi.single ((), j) 1)) ≤
      2 * Real.log J ^ 2 * (2 + Real.log J ^ b * (2 * (Real.log J)⁻¹ ^ 5) + √(8 * Real.log J ^ (b + 5) * err P))

variable {d 𝒥} {C : ℕ} {l : Λ} {j : Fin n} {z : ℝ} {L : MixedSampleSpace → ℤ} {y : A.M.F} {supportLeLog : Finset ℕ}

theorem RedAlgebraMapMapAlgebraMapOnFunData.existsComputableEffectiveCase (h : RedAlgebraMapMapAlgebraMapOnFunData d 𝒥 C l j z L y supportLeLog) : y.LowStepFtopData (Real.log J + 2) :=
  ⟨fun _ ha => top_le_iff.1 (h.2.2.2.1.ge.trans (y.anti ha)),
    fun _ ha => le_bot_iff.1 ((y.anti ha.le).trans h.2.2.1.le)⟩

open Classical in
theorem RedAlgebraMapMapAlgebraMapOnFunData.polynomialIdentity (h : RedAlgebraMapMapAlgebraMapOnFunData d 𝒥 C l j z L y supportLeLog) (hL : Loc L) {P : Nat.Primes} (h₁ h₂) (hP : P.1 ∉ supportLeLog)
    {E : Unit → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal fun ω α => E α ω)
    (hat : (eventProbability fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4) :
    dist (A.reduceFiltration P y) ((𝒥 P h₁ h₂).comb E fun q => if q.2 = (l, j) then 1 else 0) ≤ 2 * (Real.log J)⁻¹ ^ 5 := by
  have hEImpl : IsUniformLocal (E ()) := (ResidueGeometry.iffCardSubmoduleIndep.1 hE).1 ()
  obtain ⟨I, hI⟩ := hEImpl.1.evalEqZero hL
  have contDiffAtInProof : DependsOn (E ()) (I : Set MixedAlphabetIndex) := fun _ _ e => congrArg Prod.fst (hI e)
  have matrixIdentityToLieHom : DependsOn L (I : Set MixedAlphabetIndex) := fun _ _ e => congrArg Prod.snd (hI e)
  have dep : DependsOn (fun ω => E () ω ≠ L ω) (I : Set MixedAlphabetIndex) := fun _ _ e => by simp only [contDiffAtInProof e, matrixIdentityToLieHom e]
  refine h.2.2.2.2.2.2 P h₁ h₂ hP (E ()) I hEImpl (ResidueGeometry.dependsOnIffElimInr.1 contDiffAtInProof) (ResidueGeometry.dependsOnIffElimInr.1 matrixIdentityToLieHom) ?_
  rw [← ResidueGeometry.submoduleSizeUnivEq dep]
  exact (IndexOfDiscreteTheory.measureRealMonoSubmoduleLe fun ω hω => ⟨(), hω⟩).trans hat

open Classical in
theorem toNNRealIdentity_10 (η : ℝ) (j : Fin n) :
    (fun q : Unit × Λ × Fin n => (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) (q.1, q.2.2) * (ResidueGeometry.lo η q.2.1).toNNReal) =
      ∑ l : Λ, (ResidueGeometry.lo η l).toNNReal • fun q : Unit × Λ × Fin n => if q.2 = (l, j) then (1 : ℝ≥0) else 0 := by
  funext ⟨u, l, j'⟩
  rw [Finset.sum_apply, Finset.sum_eq_single l (fun l' _ ne => by simp [ne.symm]) (by simp)]
  by_cases e : j' = j <;> simp [e]

theorem sqrtBound_4 {t : ℝ} (ht : 3 ≤ t) (b : ℕ) {N : ℕ} (hN : (N : ℝ) ≤ 2 * t ^ 2) :
    N * (⌈t ^ b * (t + 2)⌉₊ + 1) ≤ ⌊t ^ (b + 5)⌋₊ := by
  have u : 1 ≤ t ^ b := one_le_pow₀ (by linarith)
  have ceil := (Nat.ceil_lt_add_one (show 0 ≤ t ^ b * (t + 2) by positivity)).le
  have expIdentity : 2 * (t + 4) ≤ t ^ 3 := by nlinarith [mul_le_mul ht ht (by norm_num) (by linarith)]
  refine Nat.le_floor ?_
  push_cast
  calc (N : ℝ) * (⌈t ^ b * (t + 2)⌉₊ + 1) ≤ 2 * t ^ 2 * (t ^ b * (t + 4)) := by
        gcongr
        linarith
    _ = t ^ b * t ^ 2 * (2 * (t + 4)) := by ring
    _ ≤ t ^ b * t ^ 2 * t ^ 3 := by gcongr
    _ = t ^ (b + 5) := by ring

theorem PrimesResLargeErrData.existsErrLog {c : ℝ} (hA : d.NumberFieldAlgebraMapCondition c) {b : ℕ} {ζ} (h : PrimesResLargeErrData d b C J Λ ζ) (j : Fin n)
    (hz : C * Real.log J ≤ z) (hz' : z ≤ 2 * J) (size : ResidueGeometry.MeasureUniformOnCondition J z L) : ∃ y supportLeLog err,
      (A.IsFiniteStepGenerated y ∧ BinaryForms.IsIntegerStepWithin y ⌊Real.log J ^ (b + 5)⌋₊) ∧ PrimesResSubmoduleErrData d c b C J (zilberPinkHeightsIdentity J Λ) ζ j z L y supportLeLog err := by
  classical
  obtain ⟨ht, mem, card, 𝒥, hζ, h⟩ := h
  obtain ⟨hη, existsCongr⟩ := valueNonneg_19 ht
  have hΛ : ∀ l ∈ Λ, 0 ≤ ResidueGeometry.lo (subringMembership J) l ∧ ResidueGeometry.lo (subringMembership J) l ≤ Real.log J ^ b := fun l hl =>
    ⟨mul_nonneg (mem l hl).1.le (by linarith),
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (mem l hl).1.le) (mem l hl).2⟩
  have hL := size.detLog
  choose y₀ hAddIdentity_33 lift using fun l => h l j z L hz hz' size
  choose y₁ fin lab ht₁ isOpenMemTarget using fun l : Λ =>
    supportMonomialLeDist d (lift l).1 (lift l).existsComputableEffectiveCase (ResidueGeometry.lo (subringMembership J) l).toNNReal
  have coe : ∀ l : Λ, ((ResidueGeometry.lo (subringMembership J) l).toNNReal : ℝ) = ResidueGeometry.lo (subringMembership J) l := fun l => Real.coe_toNNReal _ (hΛ l l.2).1
  simp only [coe] at lab ht₁
  set t := Real.log J
  have t₀ : 0 < t := by linarith
  have hUnivEqCard : ((Finset.univ : Finset Λ).card : ℝ) ≤ 2 * t ^ 2 := by simpa using card
  have algebraMapIff : ∀ {f : Λ → ℝ} {m : ℝ}, 0 ≤ m → (∀ l, f l ≤ m) → ∑ l, f l ≤ 2 * t ^ 2 * m := fun hm hf =>
    (Finset.sum_le_card_nsmul _ _ _ fun l _ => hf l).trans
      ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right hUnivEqCard hm))
  have range := sqrtBound_4 ht b hUnivEqCard
  have floor : (⌊t ^ (b + 5)⌋₊ : ℝ) ≤ t ^ (b + 5) := Nat.floor_le (by positivity)
  obtain ⟨y, err, coreInProof_14, sum⟩ := existsErrSupportMonomial d y₁ hA (r := ⌈t ^ b * (t + 2)⌉₊ + 1)
    (Nat.le_floor (by exact_mod_cast one_le_pow₀ (by linarith : 1 ≤ t))) fin
    (fun l => (lab l).lamInProof_2 (by gcongr; exact (hΛ l l.2).2)) Finset.univ range
  refine ⟨y, Finset.univ.biUnion hAddIdentity_33, err, ⟨sum.fin, coreInProof_14.lamInProof_2 range⟩, ?_, sum.valueNonneg_13, fun T => ?_, ?_,
    fun P h₁ h₂ hP E hE hat => ?_⟩
  ·
    have one : ∀ l, |(y₁ l).firstMoment| ≤ 2 := fun l => by
      have := (L2Filtration.subLeDist_2 (TransIsBigOCeilLtAddOneTheory.matrixIdentity_7 A) _ _).trans (isOpenMemTarget l)
      rwa [L2Filtration.mulIdentity_2, (lift l).2.1, mul_zero, sub_zero] at this
    rw [sum.mean]
    linarith [Finset.abs_sum_le_sum_abs (fun l => (y₁ l).firstMoment) Finset.univ, algebraMapIff zero_le_two one]
  ·
    have one : ∀ l : Λ, d.D (y₁ l) - (1 + 3 / √t) * (j + 1) * (ResidueGeometry.lo (subringMembership J) l ^ 2 * ResidueGeometry.windowMass (subringMembership J)) * z ≤
        t ^ b * t ^ C := fun l => by
      linarith [ht₁ l, mul_le_mul_of_nonneg_left (lift l).2.2.2.2.1 (hΛ l l.2).1,
        mul_le_mul_of_nonneg_right (hΛ l l.2).2 (pow_pos t₀ C).le]
    have all := algebraMapIff (by positivity) one
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_coe_sort Λ fun l => ResidueGeometry.lo (subringMembership J) l ^ 2 * ResidueGeometry.windowMass (subringMembership J)] at all
    have powLeAdd : (Finset.univ : Finset Λ).card * (2 * c * (⌊t ^ (b + 5)⌋₊ : ℝ) ^ 2) ≤
        2 * t ^ 2 * (2 * c * (t ^ (b + 5)) ^ 2) := by
      have := hA.nonneg
      gcongr
    linarith [sum.height T]
  ·
    have union : ((Finset.univ.biUnion hAddIdentity_33).card : ℝ) ≤ ∑ l, ((hAddIdentity_33 l).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine union.trans ((algebraMapIff (by positivity) fun l => (lift l).2.2.2.2.2.1).trans_eq ?_)
    change 2 * t ^ 2 * (t⁻¹ ^ 5 * _) = 2 * t⁻¹ ^ 3 * _
    field_simp
  ·
    have zero : (𝒥 P h₁ h₂).comb E 0 = 0 := by simpa using (𝒥 P h₁ h₂).spanIdentityEq E 0 0 hE
    have main := sum.red P ((𝒥 P h₁ h₂).comb E)
      (fun l => (ResidueGeometry.lo (subringMembership J) l).toNNReal • fun q => if q.2 = (l, j) then (1 : ℝ≥0) else 0) zero
      fun u v => (𝒥 P h₁ h₂).addIdentity_7 E u v hE
    have one : ∀ l : Λ, dist (A.reduceFiltration P (y₁ l)) ((𝒥 P h₁ h₂).comb E
        ((ResidueGeometry.lo (subringMembership J) l).toNNReal • fun q => if q.2 = (l, j) then (1 : ℝ≥0) else 0)) ≤
        2 + t ^ b * (2 * t⁻¹ ^ 5) := fun l => by
      have round := ((ArithmeticGaussianGeometry.distBound_3 P).dist_le_mul _ _).trans ((one_mul _).trans_le (isOpenMemTarget l))
      have red := (lift l).polynomialIdentity hL h₁ h₂ (fun hb => hP (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, hb⟩)) hE hat
      rw [(𝒥 P h₁ h₂).spanIdentityEq E _ _ hE]
      rw [ArithmeticGaussianGeometry.resIdentity] at round
      refine (dist_triangle _ _ _).trans (add_le_add round ?_)
      rw [RadialMetricAction.distIdentity, coe]
      exact mul_le_mul (hΛ l l.2).2 red dist_nonneg (by positivity)
    have polynomialMvPolynomial_2 : (Finset.univ : Finset Λ).card * √(8 * (⌊t ^ (b + 5)⌋₊ : ℝ) * err P) ≤
        2 * t ^ 2 * √(8 * t ^ (b + 5) * err P) := by
      have := sum.valueNonneg_13 P
      gcongr
    rw [(hζ P h₁ h₂).2, tendstoGtElimDistinct, toNNRealIdentity_10]
    linarith [algebraMapIff (by positivity) one]

end ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition
