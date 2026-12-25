module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.SplittingSteps.FinrankBound
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.SplittingSteps.LamBound
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueFamilies.IncLift
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.SplittingSteps.Push

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
open RadialMetricAction

section ResidueFamilyEstimates
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]

omit [NeZero q] [NeZero q'] in
theorem zModEqE {s : Sc} (B : Box q q') {E₀ : MixedSampleSpace → ZMod m} (h₀ : FilterPrimesPrimesCondition s E₀ (lieLeNorm B.Y)) :
    ∃ E : MixedSampleSpace → ZMod m, FilterPrimesPrimesCondition s E (lieLeNorm B.Y) ∧ Indep B.X (pairVariables B.Y E) ∧ ∀ v, moveVar (B.g v) E = E := by
  classical
  have locInProof_4 : Loc B.Y := ⟨_, dependsOnCoord _ _⟩
  have unit : Indep E₀ fun _ => () := ⟨h₀.1.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => by simp [eventProbability]⟩
  obtain ⟨E, U, hd, hE, -, isOpenMemTarget, submoduleZMod⟩ := disjointBound (V := submoduleInProof_2 m (lieLeNorm B.Y))
    (locInProof_4.rootSharpMordellConjecture fun _ _ e => by simp only [submoduleInProof_2, lieLeNorm, e]) h₀.1 unit B.I
  have hAdjoinIdentity : IsDeterminedBy E (pairVariables B.Y (submoduleSize U)) := fun _ _ e => submoduleZMod _ _ <| by
    simp only [pairVariables, submoduleInProof_2, lieLeNorm, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
  refine ⟨E, ⟨hE, isOpenMemTarget.trans h₀.2⟩, ?_, fun v => locEqZ hAdjoinIdentity (funext fun ω => Prod.ext
    (congrFun (B.mvPolynomialInl_2 v) ω) (congrFun (Renaming.zIdentity_2 (B.supportEqAlgebraMap v) hd (dependsOnSubmoduleSize U)) ω))⟩
  refine (indepInProof (Z' := pairVariables B.Y (submoduleSize U)) (I' := insert (coordIndex q' B.naturalInProof_2) U) (dependsOnCoord _ _)
    (fun ω ω' h => Prod.ext (dependsOnCoord _ _ fun n hn => h n ?_) (dependsOnSubmoduleSize U fun n hn => h n ?_)) ?_).mono
    submoduleInjectiveSubmodule (zInProof submoduleInjective hAdjoinIdentity)
  · simp [show n = _ by simpa using hn]
  · simp [Finset.mem_coe.1 hn]
  · rw [Finset.disjoint_singleton_left, Finset.mem_insert, not_or]
    exact ⟨B.ne, Finset.disjoint_left.1 hd (by simp)⟩

theorem addBound_5 {A B C : MixedSampleSpace → Prop} (h : ∀ ω, A ω → B ω ∨ C ω) : eventProbability A ≤ eventProbability B + eventProbability C :=
  (measureReal_mono (s₂ := {ω | B ω} ∪ {ω | C ω}) h).trans (measureReal_union_le _ _)

omit [NeZero m] in
theorem zModLeSubmodule_5 {X : MixedSampleSpace → ZMod q} {Y : MixedSampleSpace → ZMod q'} {E : MixedSampleSpace → ZMod m} (hX : IsUniformLocal X) (hi : Indep X Y) (v : ℕ) :
    eventProbability (fun ω => ((X ω).val : ZMod m) + ((v : ℤ) : ZMod m) * E ω ≠ ((mvPolynomialPolynomial_2 X (fun ω => v * lieLeNorm Y ω) ω).val : ZMod m)) ≤
      eventProbability (fun ω => E ω ≠ submoduleInProof_2 m (lieLeNorm Y) ω) + v * q' / q := by
  have wrap := submoduleZModLePow (V := fun ω => v * lieLeNorm Y ω) (m := v * q') hX
    (hi.mono submoduleInjectiveSubmodule fun _ _ e => by simp only [lieLeNorm, e]) fun ω => by
      have : ((Y ω).val : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt _).le
      simp only [lieLeNorm, Int.cast_mul, Int.cast_natCast]
      rw [abs_of_nonneg (by positivity)]
      gcongr
  refine (addBound_5 fun ω h => ?_).trans (add_le_add le_rfl wrap)
  by_contra! e
  have cast := congrArg (Int.cast : ℤ → ZMod m) e.2
  simp only [lieLeNorm, Int.cast_add, Int.cast_mul, Int.cast_natCast] at cast
  exact h (by simp only [e.1, submoduleInProof_2, lieLeNorm, Int.cast_natCast, cast])
end ResidueFamilyEstimates

theorem zModLeFinrankBound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, ∀ (p : submoduleInProof_12 C₀ s.J) (k : ℕ), k ≠ 0 →
    ∀ B : Box (s.logHeightLeFinrank_2 n C₀ (k + 1)) (s.logHeightLeFinrank_2 n C₀ k), ∃ E : MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n), FilterPrimesPrimesCondition s E (lieLeNorm B.Y) ∧
      Indep B.X (pairVariables B.Y E) ∧ (∀ v, moveVar (B.g v) E = E) ∧ ∀ v ≤ s.boxSubmoduleZMod C₀ + 1,
      eventProbability (fun ω => finrankBound p.1 n (B.X ω) + ((v : ℤ) : ZMod _) * E ω ≠ finrankBound p.1 n (mvPolynomialPolynomial_2 B.X (fun ω => v * lieLeNorm B.Y ω) ω)) ≤
        s.J⁻¹ ^ 3 := by
  filter_upwards [arithmeticSubIff n (C₀ := C₀) (by omega), MatrixPosCardBitsData.hat, addLePow_8 n h₀, cBound 2] with s mulEqCard hat wrap hJImpl p k hk B
  obtain ⟨hX, hY, hi⟩ := indepIff.1 (B.valuationIdentity_2 (s.leAddLeftLamIdentityLe _ _ _) (s.leAddLeftLamIdentityLe _ _ _))
  obtain ⟨E₀, distInProof_12⟩ := hat (mulEqCard _ B.Y ((Nat.le_self_pow hk _).trans (Nat.le_add_right _ _)) hY) p
  obtain ⟨E, hE, hBoundedDegreeIdentity_2, inlInProof_2⟩ := zModEqE B distInProof_12
  refine ⟨E, hE, hBoundedDegreeIdentity_2, inlInProof_2, fun v hvImpl => (zModLeSubmodule_5 hX hi v).trans ?_⟩
  calc _ ≤ s.J⁻¹ ^ 4 + ((s.boxSubmoduleZMod C₀ + 1 : ℕ) * (s.logHeightLeFinrank_2 n C₀ k : ℝ)) / s.logHeightLeFinrank_2 n C₀ (k + 1) := by gcongr; exact hE.2
    _ ≤ s.J⁻¹ ^ 3 * (2 * s.J⁻¹) := by linarith [wrap k]
    _ ≤ s.J⁻¹ ^ 3 := mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one]        <;> linarith)

theorem distBound_63 (n C₀ : ℕ) : ∀ᶠ s : Sc in subIff_2, ∀ (p : submoduleInProof_12 C₀ s.J) (W : ResidueGaussianGeometry p.1) [W.IsDense]
    (T : TowerConstantsImpl W n s.lam s.subringMembership), ∀ j < n, ∀ L L', IsUniformLocal L → IsUniformLocal L' → eventProbability (fun ω => L ω ≠ L' ω) ≤ s.J⁻¹ ^ 3 →
    dist (T.q j L) (T.q j L') ≤ 1 := by
  filter_upwards [nLeLam 2, logBound_50 n C₀, lamBound_16, cLeLam 8, cBound 2] with s binEntropyBound log ⟨_, hi⟩ hl hJImpl p W _
    T j hj L L' hL hL' h
  have mulMemOfReal : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
    calc s.J⁻¹ ^ 3 ≤ 2⁻¹ ^ 3 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have isOpenMemTarget := distLeBinEntropy (T.hLtInProof_2 j hj).eqv (valuationIffComap.1 (T.diagonalLePow j hj)) hL hL' h mulMemOfReal
  have dimInProof := binEntropyBound _ _ (by positivity) le_rfl (log p)
  have small : s.tiImpl 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  rw [ZMod.card, mul_zero, zero_add] at isOpenMemTarget
  refine isOpenMemTarget.trans (le_trans ?_ (dimInProof.trans small))
  gcongr
  nlinarith

theorem distBound_64 (n C₀ : ℕ) : ∀ᶠ s : Sc in subIff_2, ∀ (p : submoduleInProof_12 C₀ s.J) (W : ResidueGaussianGeometry p.1) [W.IsDense]
    (T : TowerConstantsImpl W n s.lam s.subringMembership), ∀ j < n, ∀ a : ℝ≥0, s.lam * s.t ≤ a → a ≤ s.lam ^ 17 → ∀ E₁ E₂ c, IsUniformLocal (pairVariables E₁ E₂) →
    dist (polynomialInProof_2 T j E₁ E₂ c) ((polynomialInProof_2 T j E₁ E₂ c).truncate a) ≤ s.tiImpl 17 := by
  filter_upwards [distBound_23 17, lamBound_16, lamBound_2, evalEqDep (1600 * (n + 1))] with s clip ⟨hw, hi⟩ ⟨h2, hl, _⟩ ht p W _
    T j hj a ha ha' E₁ E₂ c hE
  have hL := shiftZMod hE c
  obtain ⟨h₁, h₂, -⟩ := indepIff.1 hL
  have hG : radius (T.G j E₂) ≤ √(n + 1) := Real.le_sqrt_of_sq_le <| by
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(T.hPowEqMul j hj.le E₂ h₂).1]
    nlinarith [j.cast_nonneg (α := ℝ)]
  have hΦ : radius (polynomialInProof_2 T j E₁ E₂ c) ≤ 4 * s.lam * √(n + 1) := by
    have := mul_le_mul hi hG (valueNonneg _) (by linarith)
    linarith [spanLeCard (T.q j (isHomogeneousMemAlgebraMap E₁ E₂ c)) (hiN s.subringMembership s.lam • T.G j E₂), valuationIdentity_3 (hiN s.subringMembership s.lam) (T.G j E₂),
      T.hLamBound j hj _ h₁]
  have root : 40 * √(n + 1) ≤ √s.t := Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
  refine clip _ a (T.lamInProof_12 j hj _ _ hL) ha' (le_trans ?_ ha)
  calc _ ≤ 10 * √s.t * (4 * s.lam * √(n + 1)) := by gcongr
    _ = s.lam * (√s.t * (40 * √(n + 1))) := by ring
    _ ≤ s.lam * (√s.t * √s.t) := by gcongr; linarith
    _ = s.lam * s.t := by rw [Real.mul_self_sqrt (by linarith)]

theorem lamBound_24 : ∀ᶠ s : Sc in subIff_2, ∀ {L : Type} [CompleteRankLattice L] (x : L2Filtration L) (a : ℝ≥0), IntegrableDoubleFactorialCondition x → (a : ℝ) ≤ s.lam ^ 2 →
    100 * s.t * radius x ^ 2 ≤ a ^ 2 → hiN s.subringMembership s.lam * dist x (x.truncate a) ≤ s.tiImpl 17 := by
  filter_upwards [distBound_23 19, lamBound_4 2 1 17, lamBound_16, lamBound_2] with s clip tiImpl ⟨_, hi⟩ ⟨h2, hl, _⟩ L _ x a hx ha h
  have isOpenMemTarget := clip x a hx (ha.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) <|
    (abs_le_of_sq_le_sq' (by rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; linarith) a.coe_nonneg).2
  exact (mul_le_mul hi isOpenMemTarget dist_nonneg (by linarith)).trans (by simpa using tiImpl)

theorem differentialEqAevalAeval {p : ℕ} [Fact p.Prime] [NeZero p] {submoduleInProof_29 : ResidueGaussianGeometry p} {n : ℕ} {lam η : ℝ} (S : LamDenseIsDenseLamData submoduleInProof_29 n lam η)
    (L : SubBoundedLatticeHomData S.W.M S.W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → AlgebraicClosure (ZMod p)} {ϑ : ℝ≥0}
    {r : ℕ} {π R : ℝ} (hValuePos_4 : 0 < ϑ) (hν : UnivFilterCondition ν π) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) (hR : 0 ≤ R)
    (hr : R + ϑ ≤ r * ϑ) (g : ι → mixedRenamingGroup) {w : S.W.M.F} (hw : StepCondition w R) {subringInProof_19 : submoduleInProof_29.M.F} (hz : StepStepConditionCondition subringInProof_19 ϑ (r * ϑ))
    {ξ : L2Filtration L.S} (hξ : L.StepSubSubalgebraEndCondition ν ϑ (fun i => g i • w) ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (ϑ : ℝ) ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → dist (injectiveData submoduleInProof_29.mass ν ϑ r (fun i => g i • subringInProof_19) σ 0) (S.evalEqZero_2 (L.evalIdentity_14 0 ξ)) ≤
        √(err σ) + dist subringInProof_19 (S.evalEqZero_2 w) + 9 * √r * ϑ := by
  obtain ⟨L'⟩ := submonoidEndAckMembership submoduleInProof_29.M submoduleInProof_29.mass
  have pos : (0 : ℝ) < ϑ := hValuePos_4
  have hr₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith) pos
  have width : 2 * (r * ϑ) * π ≤ ϑ := by
    have : r * π ≤ r ^ 3 * π := by gcongr; exact le_self_pow₀ hr₁ (by norm_num)
    nlinarith
  have cellInProof : ∀ i, StepStepConditionCondition (g i • subringInProof_19) ϑ (r * ϑ) := fun i => (stepCondition_3 (g i)).2 hz
  have range : ∀ i, StepCondition (g i • w) R := fun i => (stepCondition_3 (δ := 0) (g i)).1 hw
  have range' : ∀ i, StepCondition (S.evalEqZero_2 (g i • w)) (r * ϑ) := fun i => StepCondition.mono (R := R)
    ⟨(congrArg (S.φ.app Unit) (range i).1).trans (map_top _), fun a ha =>
      (congrArg (S.φ.app Unit) ((range i).2 a ha)).trans (map_bot _)⟩ (by linarith)
  obtain ⟨ξ₁, h₁, -⟩ := L'.existsMatrixIsUnit hν pos (by positivity) width _ fun i => (cellInProof i).2
  obtain ⟨ξ₂, h₂, -⟩ := L'.existsMatrixIsUnit hν pos (by positivity) width _ range'
  obtain ⟨err, e₀, e₁, e₂⟩ := distLeErr submoduleInProof_29.mass L' hValuePos_4 hν hπ cellInProof h₁
  refine ⟨err, e₀, e₁, fun σ hσ => ?_⟩
  have evalBoundInProof : dist ξ₁ ξ₂ ≤ dist subringInProof_19 (S.evalEqZero_2 w) := (h₁.evalBoundInProof h₂).trans <|
    Finset.expect_le Finset.univ_nonempty fun i _ => by rw [S.appMapTopEq, _root_.dist_smul]
  have compare : dist (S.evalEqZero_2 (L.evalIdentity_14 0 ξ)) (L'.evalIdentity_14 0 ξ₂) ≤ 9 * √r * ϑ :=
    appStepCondition S.W.mass submoduleInProof_29.mass S.φ S.logLeNatAbs L L' hValuePos_4 hν hπ hR hr range hξ h₂ 0
  linarith [dist_triangle4_right (injectiveData submoduleInProof_29.mass ν ϑ r (fun i => g i • subringInProof_19) σ 0) (S.evalEqZero_2 (L.evalIdentity_14 0 ξ)) (L'.evalIdentity_14 0 ξ₁)
    (L'.evalIdentity_14 0 ξ₂), Real.le_sqrt_of_sq_le (e₂ σ hσ 0), L'.distBound_40 0 ξ₁ ξ₂]

end ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
