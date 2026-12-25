import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.PrimeNeZeroCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.SubmoduleLogCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.MCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.ExplicitBoundsCondition2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.SubmoduleMCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InjectiveGtMatrix
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.TranslationMassTheory

open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ExplicitBounds.SubalgebraDifferentiableOnCondition

def LocCondition_4 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleInProof_63} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SubmoduleTranslationSubgroupEquiv Z α γ y ρ k N H π') {d : ArakelovDegree A} {n : ℕ}
        (S : RootAckPrimesLogSizesData d n) (s : ℤ × ℤ) (a : σ × Fin n → ℝ≥0) (e p m T : ℝ),
    0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.IsFiniteStepGenerated y → ExplicitBoundsCondition_2 S Z a y e p m →
    SubMembershipCondition (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < k → 2 * k + 8 ≤ S.naturalInProof_17 ∧
        2 * H < S.naturalInProof_17 → F.NatAbsMinCondition s →
    ht s + Real.log (H + 1) ≤ T →
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j)) + S.subringMembershipScale_2 k
        (∑ x, (a x : ℝ))
    let m' := m + 4 * (k * ρ) * F.rootAckLog S / S.η + 2 * (k + 1) * T
    ExplicitBoundsCondition_2 S (submoduleInProof_131 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.subringInProof_68 s) (δ / k + √(2 * μ /
        k))
        (p - π') m' ∧
      ∀ m'', AddSubmonoidIsOpenIsOpenAnalyticOn S Z (p - π') m'' → m' + m'' < S.idealNeZero.card →
        k * extIffInProof S a 0 ^ 2 - μ - δ * extIffInProof S a 0 ≤ radius (F.subringInProof_68 s).shiftByNegFirstMoment * extIffInProof S a 0 ∧
            radius (F.subringInProof_68 s).shiftByNegFirstMoment ≤ k * extIffInProof S a 0 + δ

private theorem isUnitWittVector_2 (P : Nat.Primes) (n : ℕ) {b : ℤ}
    (h : ¬ ((P : ℕ) : ℤ) ∣ b) : IsUnit (b : ZMod ((P : ℕ) ^ n)) := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
  exact ((Nat.prime_iff_prime_int.mp P.2).coprime_iff_not_dvd.2 h).pow_left

private theorem algebraicClosureZMod_4 {A : ArithmeticGaussianGeometry} {σ : Type} [Fintype σ] [DecidableEq σ]
    {Z : σ → submoduleInProof_63} {α γ : σ} {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}
    (F : SubmoduleTranslationSubgroupEquiv Z α γ y ρ k N H π') {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) (s : ℤ × ℤ)
    (a : σ × Fin n → ℝ≥0) (e p : ℝ) {P : Nat.Primes} (hP : P ∈ S.idealNeZero) (hn : 0 < n) (hαγ : α ≠ γ)
    (hk : 0 < k) (hAddLePmin : 2 * k + 8 ≤ S.naturalInProof_17)
    (hint : SubMembershipCondition (fun j => a (α, j)) (fun j => a (γ, j)))
    (subgroupEquiv_26 : ∀ (g : subgroupEquiv) E, ZModCondition_2 ((P : ℕ) ^ n) (submoduleInProof_91 g Z) E p →
      dist (A.reduceFiltration P (g • y)) (S.matrixNeZero P E a) ≤ e)
    (hnd : ¬ ((P : ℕ) : ℤ) ∣ s.2) (hinj : Function.Injective fun v => (N v : ZMod P))
    (hred : dist (A.reduceFiltration P (F.subringInProof_68 s)) (evalIdentity_7 (K := AlgebraicClosure (ZMod P)) P
      (fun v => onePointAlgebraicClosure (N v : ZMod P)) (fun v => A.reduceFiltration P (F.dataExtIff.z v))
        (onePointAlgebraicClosure ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η))
    (E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : ZModCondition_2 ((P : ℕ) ^ n) Z E (p - π')) :
    let EsImpl := Function.update E α fun ω =>
      (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω
    let r := radius (S.matrixNeZero P E a)
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j)) +
      S.subringMembershipScale_2 k (∑ x, (a x : ℝ))
    k * r ^ 2 - μ - δ * r ≤ conePairing (A.reduceFiltration P (F.subringInProof_68 s)) (S.matrixNeZero P EsImpl a) ∧
      dist ((k : ℝ≥0)⁻¹ • A.reduceFiltration P (F.subringInProof_68 s)) (S.matrixNeZero P EsImpl a) ≤ δ / k + √(2 * μ / k) ∧
      radius (A.reduceFiltration P (F.subringInProof_68 s)) ≤ k * r + δ := by
  refine dsimpZMod_2 (P : ℕ) (A.res P) n (S.matrixNeZero P) S.κ S.κ₁ S.lam α γ a k _ e _ E N s.1 s.2
    _ _ (S.lamInProof_16 P hP) (S.rangeInProof_3 P hP α γ a k hαγ hint hAddLePmin) hn hαγ hk hE.1 hinj hnd
    (fun v => ?_) hred
  have computableInProof_145 := polynomialZMod _ Z E (p - π') α γ 1 (N v) hE hαγ
      (by rw [Int.cast_one]; exact isUnit_one)
  have algebraMapInProof_147 := addBoundAddLeAdd _ _ _ _ _ π' computableInProof_145 (submoduleCondition_13 _ _ _ (F.curToF v))
  rw [sub_add_cancel] at algebraMapInProof_147
  simpa only [Int.cast_one, one_mul, F.hTranslationIdentity] using subgroupEquiv_26 (F.translation v) _ algebraMapInProof_147

theorem locCondition : LocCondition_4 := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s a e p m T hn hαγ hLoc _ hrep hint hk hpmImpl hadm hT
    δ μ m'
  obtain ⟨hAddLePmin, hLogEqLogLeLog_2⟩ := hpmImpl
  obtain ⟨B, hB, hgood⟩ := primesCondition S _ _ _ _
    (eIdentityHE S Z _ y e p m hrep (lamZMod S a).1 hLoc)
    (elimNodeEval F S s T hadm hLogEqLogLeLog_2 hT)
  have hB' : (B.card : ℝ) ≤ m' := hB.trans (add_assoc _ _ _).symm.le
  refine ⟨⟨B, hB', fun P hP logHeightInProof_8 E' hEImpl => ?_⟩, fun m'' hfam hcard => ?_⟩
  · obtain ⟨subgroupEquiv_26, hnd, hinj, -, hred⟩ := hgood P hP logHeightInProof_8
    obtain ⟨E, hE, rfl⟩ :=
      hbExistsRightInv _ Z E' (p - π') α γ s.2 s.1 hαγ (isUnitWittVector_2 P n
          hnd) hEImpl
    rw [ArithmeticGaussianGeometry.resIdentity]
    exact (algebraicClosureZMod_4 F S s a e p hP hn hαγ hk hAddLePmin hint subgroupEquiv_26 hnd hinj hred E hE).2.1
  · obtain ⟨P, hP, ⟨subgroupEquiv_26, hnd, hinj, -, hred⟩, E, hE⟩ :=
      cardModCast S _ _ (primesCondition S _ _ _ _ ⟨B, hB', hgood⟩ hfam) hcard
    obtain ⟨hlowImpl, -, hupImpl⟩ :=
      algebraicClosureZMod_4 F S s a e p hP hn hαγ hk hAddLePmin hint subgroupEquiv_26 hnd hinj hred E hE
    have submoduleSpanInProof_53 := (polynomialZMod _ Z E (p - π') α γ s.2 s.1 hE hαγ
      (isUnitWittVector_2 P n hnd)).1
    generalize Function.update E α (fun ω => (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω +
      (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω) = EsImpl at hlowImpl submoduleSpanInProof_53
    rw [(matrixLam S P E a a hP hE.1).2.1] at hlowImpl hupImpl
    refine ⟨hlowImpl.trans ?_, (L2Filtration.rBound_2 (L := A.M.Sub Unit) A.mass _).trans
      ((ArithmeticGaussianGeometry.resIdentity_3 P _).symm.trans_le hupImpl)⟩
    rw [← (matrixLam S P EsImpl a a hP submoduleSpanInProof_53).2.1, ← ArithmeticGaussianGeometry.resIdentity_3 P, ResidueGeometry.Lift.resIdentity_6]
    have hip := L2Filtration.matrixIdentity_23 (L := (A.res P).M.Sub Unit) (A.res P).mass
      (A.reduceFiltration P (F.subringInProof_68 s)) (S.matrixNeZero P EsImpl a)
    rw [(S.lamInProof_16 P hP).mean _ a submoduleSpanInProof_53, mul_zero, sub_zero] at hip
    rw [← hip]
    exact (le_abs_self _).trans ((matrixLeMul _ _).trans
      (mul_le_mul_of_nonneg_left
        (L2Filtration.rBound_2 (L := (A.res P).M.Sub Unit) (A.res P).mass _) (valueNonneg _)))

end ExplicitBounds.TranslationMassTheory
