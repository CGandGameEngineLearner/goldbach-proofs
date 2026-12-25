import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.PrimesResSubmoduleErrData
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.Congr
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.UnipotentAveraging.ETHl

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Arithmetic.E.LeFloorIffPrimesTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition RadialMetricAction

abbrev subringMembership (t : ℝ) : ℝ := t⁻¹ ^ 2
theorem valueNonneg_19 {t : ℝ} (h : 3 ≤ t) : 0 < subringMembership t ∧ subringMembership t < 1 / 4 := by
  refine ⟨by positivity, ?_⟩
  rw [subringMembership, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
  nlinarith
abbrev leCeilPrimes (b : ℕ) (t : ℝ) : ℕ := ⌈t ^ b⌉₊
theorem logBound_17 {b : ℕ} {t : ℝ} : t ^ b ≤ leCeilPrimes b t := Nat.le_ceil _
abbrev PrimesResCarrier (A : ArithmeticGaussianGeometry) (n : ℕ) (J t : ℝ) (Λ : Finset ℝ) : Type 1 :=
  ∀ p : Nat.Primes, J ^ 10 ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ 10 → ResidueGeometry.ExpSymSubmoduleValuationSubringData (p := p) (A.res p) n (subringMembership t) Λ

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {n : ℕ} {J t : ℝ} {Λ : Finset ℝ} (𝒥 : PrimesResCarrier A n J t Λ)

open Classical in
def RedAlgebraMapMapAlgebraMapOnFunData (C : ℕ) (l : Λ) (j : Fin n) (z : ℝ) (L : MixedSampleSpace → ℤ) (y : A.M.F) (supportLeLog : Finset ℕ) : Prop :=
  A.IsFiniteStepGenerated y ∧ y.firstMoment = 0 ∧ y.step (t + 2) = ⊥ ∧ y.step (-(t + 2)) = ⊤ ∧
    d.D y ≤ (1 + 3 / √t) * (j + 1) * ResidueGeometry.lo (subringMembership t) l * ResidueGeometry.windowMass (subringMembership t) * z + t ^ C ∧
    (supportLeLog.card : ℝ) ≤ t⁻¹ ^ 5 * idealNeZero J ∧
    ∀ (p : Nat.Primes) h h', p.1 ∉ supportLeLog → ∀ (E : MixedSampleSpace → ZMod ((p : ℕ) ^ n)) (I : Finset MixedAlphabetIndex), IsUniformLocal E →
      SamplePartition.IsSupportedOn (Setoid.ker E) I → SamplePartition.IsSupportedOn (Setoid.ker L) I → ResidueGeometry.sizeInProof_3 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
      dist (A.reduceFiltration p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
        2 * t⁻¹ ^ 5

abbrev zilberPinkHeightsIdentity (t : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, ResidueGeometry.lo (subringMembership t) l ^ 2 * ResidueGeometry.windowMass (subringMembership t)
abbrev subringMembership_3 (t : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, ResidueGeometry.lo (subringMembership t) l * ResidueGeometry.windowMass (subringMembership t)

structure PrimesResLargeErrData (b C : ℕ) (J t : ℝ) (Λ : Finset ℝ) (ζ : ∀ P : Nat.Primes, BotStepLinesCases (p := P) (A.res P) n) : Prop where
  largeImpl : 3 ≤ t
  mem : ∀ l ∈ Λ, 0 < l ∧ ResidueGeometry.hiEnd (subringMembership t) l ≤ t ^ b
  card : (Λ.card : ℝ) ≤ 2 * t ^ 2
  matrixNeZero : ∃ 𝒥 : PrimesResCarrier A n J t Λ, (∀ P h h', (𝒥 P h h').SubmoduleZModCondition_2 ∧ @ζ P = @tendstoGtElimDistinct _ _ _ _ _ _ _ (𝒥 P h h')) ∧
    ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : MixedSampleSpace → ℤ), C * t ≤ z → z ≤ 2 * J → ResidueGeometry.MeasureUniformOnCondition J z L →
      ∃ y supportLeLog, RedAlgebraMapMapAlgebraMapOnFunData d 𝒥 C l j z L y supportLeLog

structure PrimesResSubmoduleErrData (c : ℝ) (b C : ℕ) (J t κ : ℝ) (ζ : ∀ P : Nat.Primes, BotStepLinesCases (p := P) (A.res P) n) (j : Fin n) (z : ℝ)
    (L : MixedSampleSpace → ℤ) (y : A.M.F) (supportLeLog : Finset ℕ) (err : Nat.Primes → ℝ) : Prop where
  mean : |y.firstMoment| ≤ 4 * t ^ 2
  valueNonneg_13 : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes, d.D y + ∑ P ∈ T, err P * Real.log P ≤
    (1 + 3 / √t) * (j + 1) * κ * z +
      2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2)
  hCardLeLog : (supportLeLog.card : ℝ) ≤ 2 * t⁻¹ ^ 3 * idealNeZero J
  red : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 → P.1 ∉ supportLeLog →
    ∀ E : Unit → MixedSampleSpace → ZMod ((P : ℕ) ^ n), (IsUniformLocal fun ω α => E α ω) →
    (eventProbability fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4 → dist (A.reduceFiltration P y) (ζ P E (Pi.single ((), j) 1)) ≤
      2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √(8 * t ^ (b + 5) * err P))

variable {d 𝒥} {C : ℕ} {l : Λ} {j : Fin n} {z : ℝ} {L : MixedSampleSpace → ℤ} {y : A.M.F} {supportLeLog : Finset ℕ}

theorem RedAlgebraMapMapAlgebraMapOnFunData.existsComputableEffectiveCase (h : RedAlgebraMapMapAlgebraMapOnFunData d 𝒥 C l j z L y supportLeLog) : y.LowStepFtopData (t + 2) :=
  ⟨fun _ ha => top_le_iff.1 (h.2.2.2.1.ge.trans (y.anti ha)),
    fun _ ha => le_bot_iff.1 ((y.anti ha.le).trans h.2.2.1.le)⟩

open Classical in
theorem RedAlgebraMapMapAlgebraMapOnFunData.polynomialIdentity (h : RedAlgebraMapMapAlgebraMapOnFunData d 𝒥 C l j z L y supportLeLog) (hL : Loc L) {P : Nat.Primes} (h₁ h₂) (hP : P.1 ∉ supportLeLog)
    {E : Unit → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal fun ω α => E α ω)
    (hat : (eventProbability fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4) :
    dist (A.reduceFiltration P y) ((𝒥 P h₁ h₂).comb E fun q => if q.2 = (l, j) then 1 else 0) ≤ 2 * t⁻¹ ^ 5 := by
  have hEImpl : IsUniformLocal (E ()) := (ResidueGeometry.iffCardSubmoduleIndep.1 hE).1 ()
  obtain ⟨I, hI⟩ := hEImpl.1.evalEqZero hL
  have contDiffAtInProof : DependsOn (E ()) (I : Set MixedAlphabetIndex) := fun _ _ e => congrArg Prod.fst (hI e)
  have matrixIdentityToLieHom : DependsOn L (I : Set MixedAlphabetIndex) := fun _ _ e => congrArg Prod.snd (hI e)
  have dep : DependsOn (fun ω => E () ω ≠ L ω) (I : Set MixedAlphabetIndex) := fun _ _ e => by simp only [contDiffAtInProof e, matrixIdentityToLieHom e]
  refine h.2.2.2.2.2.2 P h₁ h₂ hP (E ()) I hEImpl (ResidueGeometry.dependsOnIffElimInr.1 contDiffAtInProof) (ResidueGeometry.dependsOnIffElimInr.1 matrixIdentityToLieHom) ?_
  rw [← ResidueGeometry.submoduleSizeUnivEq dep]
  exact (IndexOfDiscreteTheory.measureRealMonoSubmoduleLe fun ω hω => ⟨(), hω⟩).trans hat

theorem PrimesResLargeErrData.existsErrLog {c : ℝ} (hA : d.NumberFieldAlgebraMapCondition c) {b : ℕ} {ζ} (h : PrimesResLargeErrData d b C J t Λ ζ) (j : Fin n)
    (hz : C * t ≤ z) (hz' : z ≤ 2 * J) (size : ResidueGeometry.MeasureUniformOnCondition J z L) : ∃ y supportLeLog err,
      (A.IsFiniteStepGenerated y ∧ BinaryForms.IsIntegerStepWithin y ⌊t ^ (b + 5)⌋₊) ∧ PrimesResSubmoduleErrData d c b C J t (zilberPinkHeightsIdentity t Λ) ζ j z L y supportLeLog err := by
  classical
  obtain ⟨ht, mem, card, 𝒥, hζ, h⟩ := h
  obtain ⟨hη, existsCongr⟩ := valueNonneg_19 ht
  have hΛ : ∀ l ∈ Λ, 0 ≤ ResidueGeometry.lo (subringMembership t) l ∧ ResidueGeometry.lo (subringMembership t) l ≤ t ^ b := fun l hl =>
    ⟨mul_nonneg (mem l hl).1.le (by linarith),
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (mem l hl).1.le) (mem l hl).2⟩
  have hL := size.detLog
  choose y₀ hAddIdentity_33 lift using fun l => h l j z L hz hz' size
  choose y₁ fin lab ht₁ isOpenMemTarget using fun l : Λ =>
    supportMonomialLeDist d (lift l).1 (lift l).existsComputableEffectiveCase (ResidueGeometry.lo (subringMembership t) l).toNNReal
  have coe : ∀ l : Λ, ((ResidueGeometry.lo (subringMembership t) l).toNNReal : ℝ) = ResidueGeometry.lo (subringMembership t) l := fun l => Real.coe_toNNReal _ (hΛ l l.2).1
  simp only [coe] at lab ht₁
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
    have one : ∀ l : Λ, d.D (y₁ l) - (1 + 3 / √t) * (j + 1) * (ResidueGeometry.lo (subringMembership t) l ^ 2 * ResidueGeometry.windowMass (subringMembership t)) * z ≤
        t ^ b * t ^ C := fun l => by
      linarith [ht₁ l, mul_le_mul_of_nonneg_left (lift l).2.2.2.2.1 (hΛ l l.2).1,
        mul_le_mul_of_nonneg_right (hΛ l l.2).2 (pow_pos t₀ C).le]
    have all := algebraMapIff (by positivity) one
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_coe_sort Λ fun l => ResidueGeometry.lo (subringMembership t) l ^ 2 * ResidueGeometry.windowMass (subringMembership t)] at all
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
      (fun l => (ResidueGeometry.lo (subringMembership t) l).toNNReal • fun q => if q.2 = (l, j) then (1 : ℝ≥0) else 0) zero
      fun u v => (𝒥 P h₁ h₂).addIdentity_7 E u v hE
    have one : ∀ l : Λ, dist (A.reduceFiltration P (y₁ l)) ((𝒥 P h₁ h₂).comb E
        ((ResidueGeometry.lo (subringMembership t) l).toNNReal • fun q => if q.2 = (l, j) then (1 : ℝ≥0) else 0)) ≤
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

open ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.SideWindowsTheory in
theorem primesRes {b : ℕ} {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hb : 3 ≤ b) (ht : 3 ≤ t)
    (small : 3 * subringMembership t < 1 - θ) (range : t ^ b ≤ J) (hJImpl : 2 ≤ J)
    (matrixNeZero : Arithmetic.ScaleRegime.resLog d (fun p _ _ _ 𝒥 => LamSubmoduleCondition (p := p) 𝒥) n 10 2 b C J t) :
    ∃ ζ ζ' : ∀ P : Nat.Primes, BotStepLinesCases (p := P) (A.res P) n, PrimesResLargeErrData d b C J t (cardFactorialLinearIndependent θ (subringMembership t) (t ^ b)) ζ ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        PrimeNeZeroLamSideData (subringMembership t) (cardFactorialLinearIndependent θ (subringMembership t) (t ^ b)) (leCeilPrimes b t) (ζ' P) (ζ P) := by
  classical
  obtain ⟨hη, existsCongr⟩ := valueNonneg_19 ht
  have hL : 0 < t ^ b := by positivity
  have mem := memImagePosMem h0 h1 hη existsCongr hL
  have pos : ∀ l ∈ cardFactorialLinearIndependent θ (subringMembership t) (t ^ b), 0 < l := fun l hl => (half_pos hL).trans_le (mem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := matrixNeZero (cardFactorialLinearIndependent θ (subringMembership t) (t ^ b)) (fun l hl => ⟨(mem l hl).1,
    le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩) (hlMemImageMem h0 hη existsCongr hL)
  have low : 27 ≤ t ^ b :=
    le_trans (by norm_num) ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ (by linarith) hb))
  have high : 2 * t ^ b ≤ J ^ 10 := by
    nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
  choose ζ' comapSubmodule_3 using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
    existsLam (hKN P h.1 h.2).2 hη.le (nonemptyIffNeEmptyEmpty h0 h1 hη existsCongr hL small)
      (lowIooSubsetIooSubset h0 h1 hη existsCongr low (high.trans h.1)) (cardBound_21 h0 h1 hη existsCongr) (lam := (leCeilPrimes b t))
      fun l hl => (mem l hl).2.trans logBound_17
  refine ⟨fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then tendstoGtElimDistinct (𝒥 P h.1 h.2) else fun _ _ => 0,
    fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0,
    ⟨ht, fun l hl => ⟨pos l hl, (mem l hl).2⟩, (cardBound_16 h0 h1 hη existsCongr).trans_eq ?_, 𝒥,
      fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ?_⟩
  · rw [subringMembership, inv_pow, div_inv_eq_mul]
  · funext σ _
    exact dite_eq_left ⟨h, h'⟩
  · refine (comapSubmodule_3 P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩

end Arithmetic.E.LeFloorIffPrimesTheory
