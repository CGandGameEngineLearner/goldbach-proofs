import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.LiftingModels.LiftEqLab
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Trans
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimeIcoLinearIndependentIndicator

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

namespace PrimeNeZeroCondition_31

theorem lLeMul {η η' l ρ μ : ℝ} (hl : 0 ≤ l) (hρ : 1 ≤ ρ) (hη : η = η' + 2 / ρ) (hμ : μ ∈ window η' l) :
    l ≤ ρ * (windowTent η l μ : ℝ) := by
  obtain ⟨h₁, h₂⟩ := hμ
  have ρ₀ : 0 < ρ := by linarith
  have key : l / ρ ≤ min (hiEnd η l - μ) (2 * μ - 2 * lo η l) := by
    simp only [lo, hiEnd] at h₁ h₂ ⊢
    subst hη
    have e₁ : l * (1 + (η' + 2 / ρ) / 2) = l * (1 + η' / 2) + l / ρ := by ring
    have e₂ : l * (1 - (η' + 2 / ρ) / 4) = l * (1 - η' / 4) - l / ρ / 2 := by ring
    rw [e₁, e₂]
    exact le_min (by linarith) (by linarith)
  rw [windowTent, Real.coe_toNNReal _ ((div_nonneg hl ρ₀.le).trans key)]
  calc l = ρ * (l / ρ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left key ρ₀.le

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense]

theorem filterLeB {m n : ℕ} {x : PrimePowerFiltrationRule W m} (hx : IsCenteredEquivariant x) (hle : Le x (entropyFiltration W)) {E : MixedSampleSpace → ZMod (p ^ m)} (hE : IsUniformLocal E)
    (hm : m ≤ n) {t : ℝ} (ht : 0 ≤ t) (hn : n * Real.log p ≤ t ^ 2) : radius (x E) ≤ t := by
  refine (logBound_37 hx hle hE).trans ?_
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have lp := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le : (1 : ℝ) ≤ p)
  have : (m : ℝ) * Real.log p ≤ t ^ 2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) lp).trans hn
  exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq ht)

end PrimeNeZeroCondition_31
open PrimeNeZeroCondition_31

theorem hGStep_2 : PrimeNeZeroCondition_31 := by
  intro p _ _ W _ n j l ρ t J η η' D L hN hη existsCongr hρ he hj
  have hp := hN.idealLeOne
  obtain ⟨O, hG', -, -⟩ := L.step j
  have hG := L.good j
  have hx₀ : O.Lift (l : ℝ).toNNReal ((window η' l).indicator fun _ => (l : ℝ).toNNReal)
      fun E => (l : ℝ).toNNReal • L.G (j + 1) E := by
    have := hG'.smul existsCongr hG (l : ℝ).toNNReal
    convert this using 1
    · simp
    · funext μ
      by_cases hμ : μ ∈ window η' l <;> simp [windowIndicator, hμ]
  obtain ⟨q, hq, hCutEqMin⟩ := liftEqLab_3 (S := window η' l) O existsCongr hG hη (by exact measurableSet_Ioo) hx₀
  have hx : O.Lift l ((window η' l).indicator fun _ => l) fun E => l • L.G (j + 1) E := by
    simpa only [Real.toNNReal_coe] using hx₀
  simp only [Real.toNNReal_coe] at hCutEqMin
  have hLamBound_4 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have ht : 0 ≤ t := by linarith [hN.existsNeZeroInjective.2.1]
  have mono : Le (fun E => l • L.G (j + 1) E) fun E => ρ • q E := by
    refine hx.mono existsCongr hG (hq.smul existsCongr hG ρ) ?_ fun μ _ => ?_
    · have e0 := hη.eta_pos
      have hi₀ : 0 ≤ hiEnd η l := by rw [hiEnd]; nlinarith [l.2]
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, hiEndNNReal, Real.coe_toNNReal _ hi₀]
      have a : (l : ℝ) ≤ hiEnd η l := by rw [hiEnd]; nlinarith [l.2]
      nlinarith
    · by_cases hμ : μ ∈ window η' l
      · simp only [Set.indicator_of_mem hμ, Pi.smul_apply, smul_eq_mul]
        rw [← NNReal.coe_le_coe, NNReal.coe_mul]
        exact lLeMul l.2 hLamBound_4 he hμ
      · simp [Set.indicator_of_notMem hμ]
  have up := hG.matrixGtIndicatorBase existsCongr j.le_succ
  have hl := O.liftGtAdd existsCongr hG l
  have hy := O.liftGtAdd existsCongr hG (hiN η l)
  refine ⟨q, ⟨⟨hG'.isCenteredEquivariant, hG.isCenteredEquivariant, hq.isCenteredEquivariant⟩, ⟨by simpa using hG'.le, hG.succHG existsCongr, hq.le⟩, ?_⟩, mono⟩
  intro Δ A₁ A₂ Z c hA hi hc
  obtain ⟨-, hIndepIffIdentity_3, -⟩ := indepIff.1 hA
  have shift : SrcSubMembershipConstSrcData.OnePointCondition (fun E => l • L.G (j + 1) E) (fun E => l • (L.G j).up (j + 1) E) :=
    fun _ _ hL => hx.shift existsCongr hG le_rfl hL
  have hAddIdentity_115 : SrcSubMembershipConstSrcData.OnePointCondition q (fun E => hiN η l • (L.G j).up (j + 1) E) :=
    fun _ _ hL => hq.shift existsCongr hG le_rfl hL
  have label : ∀ v, lab (fun E => l • L.G (j + 1) E) (fun E => l • (L.G j).up (j + 1) E) A₁ A₂
      (SrcSubMembershipConstSrcData.existsIdealMvPolynomial p (toNNRealSubmodule v)) = l • L.G (j + 1) (isHomogeneousMemAlgebraMap A₁ A₂ (toNNRealSubmodule v)) ⊞₂ l • (L.G j).up (j + 1) A₂ :=
    fun v => shift.labIdentity_2 hA _
  have powEqDet : SrcSubMembershipConstSrcData.existsIdealMvPolynomial p 6 = ((6 : ZMod p) : OnePoint (ZMod p)) := by simp [SrcSubMembershipConstSrcData.existsIdealMvPolynomial]
  have hu := SrcSubMembershipConstSrcData.univIdentity_3 label 6
  have ext := (SrcSubMembershipConstSrcData.injectiveGtOnePoint (SrcSubMembershipConstSrcData.injectiveGtZMod_3 hp)).extend_apply c fun _ => 0
  have add : hZImpl p (fun v => (toNNRealSubmodule v : ℤ))
      (fun v => (l • L.G (j + 1) (isHomogeneousMemAlgebraMap A₁ A₂ (toNNRealSubmodule v)) ⊞₂ l • (L.G j).up (j + 1) A₂) ⊞₂ c v) 6 =
      hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) (fun v => l • L.G (j + 1) (isHomogeneousMemAlgebraMap A₁ A₂ (toNNRealSubmodule v)) ⊞₂ l • (L.G j).up (j + 1) A₂) 6 ⊞₂
        hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) c 6 := by
    rw [SrcSubMembershipConstSrcData.univIdentity_3 (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label v) (ext v), SrcSubMembershipConstSrcData.univIdentity_3 ext]
    refine (hx.labIdentity existsCongr hG hA _ hi _ (fun v hvImpl => ?_) _).trans (congrArg (· ⊞₂ _) hu.symm)
    obtain ⟨i, rfl⟩ : ∃ i, SrcSubMembershipConstSrcData.existsIdealMvPolynomial p (toNNRealSubmodule i) = v := by simpa [SrcSubMembershipConstSrcData.rangeBound] using hvImpl
    exact (ext i).symm ▸ hc i
  set U := hZImpl p (fun v => (toNNRealSubmodule v : ℤ))
    (fun v => l • L.G (j + 1) (isHomogeneousMemAlgebraMap A₁ A₂ (toNNRealSubmodule v)) ⊞₂ l • (L.G j).up (j + 1) A₂) 6
  have hAddIdentity_145 : aevalEqRange W (toNNRealSubmodule_3 η l) U = q (isHomogeneousMemAlgebraMap A₁ A₂ 6) ⊞₂ hiN η l • (L.G j).up (j + 1) A₂ := by
    have h6Impl : aevalEqRange W (toNNRealSubmodule_3 η l) (fibZMod p (onePointZMod_5 p) (lab (fun E => l • L.G (j + 1) E)
        (fun E => l • (L.G j).up (j + 1) E) A₁ A₂) ((6 : ZMod p) : OnePoint (ZMod p))) =
        lab q (fun E => hiN η l • (L.G j).up (j + 1) E) A₁ A₂ ((6 : ZMod p) : OnePoint (ZMod p)) := hCutEqMin A₁ A₂ hA
    rw [← powEqDet, ← SrcSubMembershipConstSrcData.rangeBoundIdentity, ← hu, hAddIdentity_115.labIdentity_2 hA] at h6Impl
    exact h6Impl
  obtain ⟨affineInProof, -, iL⟩ := indepIff.1 (shiftZMod hA 6)
  have instValuationSubringMax : IsPolarToInvariants (aevalEqRange W (toNNRealSubmodule_3 η l) U) := hAddIdentity_145 ▸
    (polynomialIffMatrixCondition iL (hq.isCenteredEquivariant.isCentered _ affineInProof) (hq.isCenteredEquivariant.eqv.aevalEqU affineInProof) (hy.isCenteredEquivariant.eqv.aevalEqU hIndepIffIdentity_3)).2 (hy.isCenteredEquivariant.isCentered _ hIndepIffIdentity_3)
  have instIsUltrametricDistMatrix : IsPolarToInvariants U := by
    have := (hx.spanUnivGeMatrixCondition existsCongr hG hA (onePointZMod_5 p) (LevelLift.cardIdentity_4 existsCongr).ge (LevelLift.zModNotMem existsCongr)).2 0
    rw [hu, SrcSubMembershipConstSrcData.rangeBoundIdentity, powEqDet]
    simpa using this
  have xMembership_2 : ∀ v : Fin 3, IsFixedByStabilizer (pairVariables A₁ A₂) (l • L.G (j + 1) (isHomogeneousMemAlgebraMap A₁ A₂ (toNNRealSubmodule v)) ⊞₂ l • (L.G j).up (j + 1) A₂) :=
    fun v => submoduleMatrixGt ((hx.isCenteredEquivariant.eqv.aevalEqU (indepIff.1 (shiftZMod hA _)).1).mono
      (shiftZMod_2 (ENNRealIsDenseTheory.submoduleInjective _ _) (ENNRealIsDenseTheory.submoduleInjective_2 _ _) _))
      ((hl.isCenteredEquivariant.eqv.aevalEqU hIndepIffIdentity_3).mono (ENNRealIsDenseTheory.submoduleInjective_2 _ _))
  have box := distLeLamSubmodule hA hi (injectiveAlgebraicClosure (injectiveGtAlgebraicClosure hp) xMembership_2 6) (injectiveAlgebraicClosure (injectiveGtAlgebraicClosure hp) hc 6) (toNNRealSubmodule_3 η l) instIsUltrametricDistMatrix instValuationSubringMax
  dsimp only [isDenseSubmodule]
  rw [add, ← hAddIdentity_145]
  refine box.trans (mul_le_mul_of_nonneg_right ?_ (valueNonneg _))
  have lt : ∀ v : Fin 3, radius (l • L.G (j + 1) (isHomogeneousMemAlgebraMap A₁ A₂ (toNNRealSubmodule v)) ⊞₂ l • (L.G j).up (j + 1) A₂) ≤ 2 * l * t := by
    intro v
    have a := filterLeB hG'.isCenteredEquivariant (by simpa using hG'.le) (indepIff.1 (shiftZMod hA (toNNRealSubmodule v))).1 hj ht hN.existsNeZeroInjective.1
    have b := filterLeB up.1 up.2.2.1 hIndepIffIdentity_3 hj ht hN.existsNeZeroInjective.1
    refine (spanLeCard _ _).trans ?_
    rw [valuationIdentity_3, valuationIdentity_3]
    nlinarith [l.2]
  have hMulEqBy_9 : radius U ≤ 6 * l * t := by
    refine (sumBound_9 p (injectiveGtAlgebraicClosure hp) _ 6).trans ?_
    refine (Finset.sum_le_sum fun v _ => lt v).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have lp := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le : (1 : ℝ) ≤ p)
  have hH : √(H (pairVariables A₁ A₂)) ≤ 3 / 2 * t := by
    rw [hA.H, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hj' : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
    have : ((j + 1 : ℕ) : ℝ) * Real.log p ≤ t ^ 2 := (mul_le_mul_of_nonneg_right hj' lp).trans hN.existsNeZeroInjective.1
    refine (Real.sqrt_le_sqrt (by nlinarith : _ ≤ (3 / 2 * t) ^ 2)).trans_eq (Real.sqrt_sq (by positivity))
  have hθ : (toNNRealSubmodule_3 η l : ℝ) ≤ 2 * l := by exact_mod_cast hN.le.1
  have hMulLeMulIdentity_6 := mul_le_mul hθ hH (Real.sqrt_nonneg _) (by positivity)
  nlinarith
