import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.CastOfNatExpLog

noncomputable section
namespace ExplicitBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition RadialMetricAction ArithmeticProofFramework.PrimePowerModules.SideWindowsTheory

open Classical in
def resLog_3 {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ),
      ResidueGeometry.ExpSymSubmoduleValuationSubringData (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J : ℝ) : Prop :=
  ∀ Λ : Finset ℝ, (∀ l ∈ Λ, Real.log J ^ b / 2 ≤ l ∧ l ≤ Real.log J ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' →
      ResidueGeometry.hiEnd ((Real.log J)⁻¹ ^ 2) l ≤ ResidueGeometry.lo ((Real.log J)⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        ResidueGeometry.ExpSymSubmoduleValuationSubringData (p := p) (A.res p) n ((Real.log J)⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').SubmoduleZModCondition_2 ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : MixedSampleSpace → ℤ), C * Real.log J ≤ z → z ≤ C₁ * J →
        ResidueGeometry.MeasureUniformOnCondition J z L →
        ∃ (y : A.M.F) (supportLeLog : Finset ℕ), A.IsFiniteStepGenerated y ∧ y.firstMoment = 0 ∧
          y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * ResidueGeometry.lo ((Real.log J)⁻¹ ^ 2) l *
            ResidueGeometry.windowMass ((Real.log J)⁻¹ ^ 2) * z + Real.log J ^ C ∧
          (supportLeLog.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ supportLeLog → ∀ (E : MixedSampleSpace → ZMod ((p : ℕ) ^ n)) (I : Finset MixedAlphabetIndex),
            IsUniformLocal E → SamplePartition.IsSupportedOn (Setoid.ker E) I → SamplePartition.IsSupportedOn (Setoid.ker L) I →
            ResidueGeometry.sizeInProof_3 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.reduceFiltration p y)
                ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * (Real.log J)⁻¹ ^ 5

set_option maxRecDepth 4096 in
theorem RootAckScaleLargeScaleData.scaleRootAck {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (c₀ : ℝ) (n b C : ℕ) (J : ℝ)
    (hd : d.NumberFieldAlgebraMapCondition c₀) (hJImpl : LogBoundLogScaleData n b C c₀ J (Real.log J))
    (hL : resLog_3 d (fun p _ _ _ 𝒥 => PrimePowerModules.LamSubmoduleCondition (p := p) 𝒥) n 10 2 b C J) :
    ∃ W : RootAckScaleLargeScaleData d n, W.scale = J ∧ W.naturalInProof_14 = b ∧ W.naturalInProof_19 = C ∧
      W.rootAck = c₀ := by
  classical
  have ht : (20 : ℝ) ≤ Real.log J :=
    (le_add_of_nonneg_left (by positivity)).trans hJImpl.hPowBound_14.2.1
  have hb : 2 ≤ b := le_trans (by norm_num) hJImpl.hBBound_2
  obtain ⟨hη, existsCongr⟩ := valueNonneg_19 (by linarith : (3 : ℝ) ≤ Real.log J)
  have hθ : (1 : ℝ) / 2 < 1 := by norm_num
  have hSubringMembershipEqBy : 3 * subringMembership J < 1 - 1 / 2 := by
    have : subringMembership J ≤ 1 / 400 := by
      rw [subringMembership, inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hpos : 0 < Real.log J ^ b := by positivity
  set Λ : Finset ℝ := cardFactorialLinearIndependent (1 / 2) (subringMembership J) (Real.log J ^ b)
  have mem := memImagePosMem le_rfl hθ hη existsCongr hpos
  have pos : ∀ l ∈ Λ, 0 < l := fun l hl => (half_pos hpos).trans_le (mem l hl).1
  obtain ⟨𝒥, measurableSetInProof_35, lifts⟩ := hL Λ (fun l hl => ⟨(mem l hl).1,
    (le_mul_of_one_le_right (pos l hl).le (by linarith)).trans (mem l hl).2⟩)
    (hlMemImageMem le_rfl hη existsCongr hpos)
  have low : 27 ≤ Real.log J ^ b := by
    have : Real.log J ^ 2 ≤ Real.log J ^ b := pow_le_pow_right₀ (by linarith) hb
    nlinarith
  have high : 2 * Real.log J ^ b ≤ J ^ 10 := by
    have : Real.log J ^ b ≤ Real.log J ^ (10 * (b + 30)) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have : J ^ 2 ≤ J ^ 10 := pow_le_pow_right₀ (by linarith [hJImpl.hJBound]) (by norm_num)
    nlinarith [hJImpl.hPowLeJ_3, hJImpl.hJBound]
  choose ζ' comapSubmodule_3 using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
    existsLam (measurableSetInProof_35 P h.1 h.2).2 hη.le (nonemptyIffNeEmptyEmpty le_rfl hθ hη existsCongr hpos hSubringMembershipEqBy)
      (lowIooSubsetIooSubset le_rfl hθ hη existsCongr low (high.trans h.1)) (cardBound_21 le_rfl hθ hη existsCongr)
      (lam := leCeilPrimes b J) fun l hl => (mem l hl).2.trans logBound_17
  let ζ : ∀ P : Nat.Primes, BotStepLinesCases (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then tendstoGtElimDistinct (𝒥 P h.1 h.2) else fun _ _ => 0
  let ξ : ∀ P : Nat.Primes, BotStepLinesCases (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0
  have logInProof_11 : PrimesResLargeErrData d b C J Λ ζ := by
    refine ⟨by linarith, fun l hl => ⟨pos l hl, (mem l hl).2⟩,
      (cardBound_16 le_rfl hθ hη existsCongr).trans_eq ?_, 𝒥, fun P h h' => ⟨(measurableSetInProof_35 P h h').1, ?_⟩, lifts⟩
    · rw [subringMembership, inv_pow, div_inv_eq_mul]
    · funext σ _
      exact dite_eq_left (c := _ ∧ _) ⟨h, h'⟩
  refine ⟨⟨b, C, c₀, J, hd, hJImpl, ζ, ξ, logInProof_11, fun P h h' => ?_⟩, rfl, rfl, rfl, rfl⟩
  exact (comapSubmodule_3 P ⟨h, h'⟩).congr (by funext σ _; exact dite_eq_left (c := _ ∧ _) ⟨h, h'⟩)
    (by funext σ _; exact dite_eq_left (c := _ ∧ _) ⟨h, h'⟩)

end ExplicitBounds
