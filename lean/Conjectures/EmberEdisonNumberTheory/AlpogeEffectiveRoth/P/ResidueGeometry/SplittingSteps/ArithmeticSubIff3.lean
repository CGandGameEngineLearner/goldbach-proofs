module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.SplittingSteps.Split
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.SplittingSteps.DifferentialEqAevalAeval
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.SplittingSteps.FibClip
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.SplittingSteps.Push
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.SplittingSteps.Push

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction InjInjectivePadicValNatData

private theorem injectiveGt_9 (A : Type) [Ring A] (p : ℕ) [CharP A p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => (((v : ℕ) : ℤ) : A) := fun v w e => by
  simp only [Int.cast_natCast] at e
  exact Fin.ext (((CharP.natCast_eq_natCast A p).1 e).eq_of_lt_of_lt (v.2.trans_le hk) (w.2.trans_le hk))

theorem stepConditionNeToReal (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, ∀ (p : submoduleInProof_12 C₀ s.J) (W : ResidueGaussianGeometry p.1) [W.IsDense]
    (T : TowerConstantsImpl W n s.lam s.subringMembership) (L : SubBoundedLatticeHomData W.M W.mass) (j : ℕ), j < n → ∀ E₁ E₂, IsUniformLocal (pairVariables E₁ E₂) →
    ∃ χ : L2Filtration L.S, StepCondition χ (s.lam ^ 2) ∧ L.stepSub_2 χ ≠ ∞ ∧ (L.stepSub_2 χ).toReal ≤ s.lam ^ 4 ∧ ∀ i : ℤ,
      dist (L.evalIdentity_14 (i : AlgebraicClosure (ZMod (p.1 : ℕ))) χ)
        (T.q j (isHomogeneousMemAlgebraMap E₁ E₂ i) ⊞₂ hiN s.subringMembership s.lam • T.G j E₂) ≤ 3 := by
  filter_upwards [distBound_64 n C₀, lamBound_16, powLeMul_2, lamBound_2, aevalIdentity_9 2 2, cLeLam 3] with s clip ⟨hw, _⟩
    ⟨_, _, _, hτ, _⟩ ⟨ht, hl, hJImpl⟩ hl₂ wrapInProof p W _ T L j hj E₁ E₂ hE
  have k₁ : s.lam ≤ ⌈s.lam⌉₊ := Nat.le_ceil _
  have k₂ : (⌈s.lam⌉₊ : ℝ) ≤ 2 * s.lam := by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam by linarith)]
  have k₃ : 3 ≤ ⌈s.lam⌉₊ := by exact_mod_cast wrapInProof.trans k₁
  have mvPolynomialIff : ⌈s.lam⌉₊ ≤ (p.1 : ℕ) := Nat.ceil_le.2 (le_trans (by nlinarith) (powBoundInProof_123 h₀ (by linarith) p))
  have R₂ : (⌈s.lam * s.t⌉₊ : ℝ) ≤ 2 * (s.lam * s.t) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam * s.t by positivity), show 1 ≤ s.lam * s.t by nlinarith]
  have R₃ : (⌈s.lam * s.t⌉₊ : ℝ) ≤ s.lam ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl₂ (show 0 ≤ s.lam by linarith)]
  have root : √(windowMass s.subringMembership) ≤ 1 / 10 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  obtain ⟨χ, range, fin, dg, isOpenMemTarget⟩ := existsRootLam L p.1 (by omega) (injectiveGt_9 _ p.1 mvPolynomialIff) (polynomialInProof_2 T j E₁ E₂) ⌈s.lam * s.t⌉₊
    (β := 7 / 10) (fun c => clip p W T j hj _ (Nat.le_ceil _)
      (R₃.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) E₁ E₂ c hE) fun c =>
    (T.distLeMul_6 j hj _ _ c E₁ E₂ k₃ (injectiveGt_9 _ p.1 mvPolynomialIff) hE).trans <|
      calc 7 * s.lam * √(windowMass s.subringMembership) ≤ 7 * ⌈s.lam⌉₊ * (1 / 10) := by gcongr
        _ = _ := by ring
  refine ⟨χ, range.mono R₃, fin, dg.trans ?_, fun i => (isOpenMemTarget i).trans (by linarith)⟩
  calc _ ≤ 2 * s.lam * (2 * (s.lam * s.t)) ^ 2 / 4 := by gcongr
    _ = s.lam ^ 3 * (2 * s.t ^ 2) := by ring
    _ ≤ s.lam ^ 3 * s.lam := by gcongr
    _ = s.lam ^ 4 := by ring

private theorem submoduleMatrixLeFinrankBound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ) : ∀ᶠ s : Sc in subIff_2, ∀ (p : submoduleInProof_12 C₀ s.J) (W : ResidueGaussianGeometry p.1)
    [W.IsDense] (T : TowerConstantsImpl W n s.lam s.subringMembership) (L : SubBoundedLatticeHomData W.M W.mass) (j : ℕ), j < n →
    ∀ {q' : ℕ} (X : MixedSampleSpace → ZMod (s.logHeightLeFinrank_2 n C₀ (ex n j + 1))) (Y : MixedSampleSpace → ZMod q') (E : MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n)) yo (δ : ℝ)
    (y : W.M.F) (ξ : L2Filtration L.S), submoduleInProof_7 T j δ yo → IsUniformLocal X → IsUniformLocal E → Indep X (pairVariables Y E) → IsFixedByStabilizer E y →
    dist y (hiN s.subringMembership s.lam • T.G j E) ≤ s.tiImpl 17 →
    (∀ v ≤ s.boxSubmoduleZMod C₀ + 1, eventProbability (fun ω => finrankBound p.1 n (X ω) + ((v : ℤ) : ZMod _) * E ω ≠
      finrankBound p.1 n (mvPolynomialPolynomial_2 X (fun ω => v * lieLeNorm Y ω) ω)) ≤ s.J⁻¹ ^ 3) →
    let z := fun i : Fin (s.boxSubmoduleZMod C₀ + 1) => yo (mvPolynomialPolynomial_2 X fun ω => ((i : ℕ) + 1 : ℕ) * lieLeNorm Y ω) ⊞₂ y
    (∀ i, StepCondition (z i) (s.lam ^ 5) ∧ radius (z i) ≤ 2 * s.t ^ 2 * s.lam) → L.StepSubSubalgebraEndCondition (boxSubmoduleZMod_2 _) (s.tiImpl 16) z ξ →
    StepCondition ξ (s.lam ^ 5) → submoduleInProof_7 T j (δ + s.erImpl a * s.lam) (locInProof_3 X (projFixedByStabilizer X (L.evalIdentity_14 0 ξ))) := by
  filter_upwards [arithmeticSubIff_11, subIffAlgebraicClosure h₀, stepConditionNeToReal n h₀, distBound_64 n C₀, distBound_63 n C₀, lamBound_24,
    logBound_57 n h₀ (ex n 0 + 1), lamBound_16, powLeMul_2, lamBound_23 a, lamPos_2, lamBound_2, aevalIdentity_9 2 2] with s splits cardBound aevalEqAlgebraMap
    modLog_2 mod modLog log ⟨_, hi⟩ ⟨_, torsionPoints, _, hτ, _⟩ subCard ⟨hValuePos_4, _, _⟩ ⟨ht, hl, _⟩ hl₂ p W _ T L j hj q' X Y E yo δ y ξ
    h hX hE iX xEqZero hy wrap z hz hξ range
  let f : Fin (s.boxSubmoduleZMod C₀ + 1) → ZMod q' × ZMod ((p.1 : ℕ) ^ n) → ℤ := fun i c => ((i : ℕ) + 1 : ℕ) * (c.1.val : ℤ)
  have closeInProof : IsFixedByStabilizer (pairVariables Y E) y := xEqZero.mono submoduleInjective_2
  have subringInProof_8 : ∀ i, IsFixedByStabilizer (pairVariables X (pairVariables Y E)) (z i) := fun i =>
    submoduleMatrixGt ((h.eqv.aevalEqU (indepGt_7 hX iX (f i)).1).mono (injGt (f i))) (closeInProof.mono submoduleInjective_2)
  have hs : LowOrbitRangeActionData L _ _ _ _ _ _ z _ := splits W L _ _ _ z ξ (cardBound p) (fun i => ⟨subringInProof_8 i, hz i⟩) hξ range
  have hu := submoduleMatrix_47 L hValuePos_4.le subringInProof_8 hξ 0
  have pow : ∀ {b c : ℕ}, b ≤ c → s.lam ^ b ≤ s.lam ^ c := pow_le_pow_right₀ (by linarith)
  have lt : s.lam * s.t ≤ s.lam ^ 2 := by nlinarith
  have hLamIdentity_26 : ((s.lam * s.t).toNNReal : ℝ) = s.lam * s.t := Real.coe_toNNReal _ (by nlinarith)
  have hToNNRealEqCoeToNNReal_8 : ((s.t ^ 2).toNNReal : ℝ) = s.t ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  refine ⟨(eqvEqY hX (submoduleMatrix_11 X _)).1, fun X' hX' F hF fractionRingMvPolynomial_13 => ?_, fun F F' hF => ?_⟩
  · refine (finrankBoundLoc (ε := Prod.snd) hj h hX iX hE (fun i : Fin (s.boxSubmoduleZMod C₀ + 1) => ((i : ℕ) + 1 : ℕ)) f
      (fun i => (Int.cast_natCast _).symm) hu hs hy (a := (s.lam * s.t).toNNReal)
      (hLamIdentity_26.trans_le (lt.trans (pow (by norm_num))))
      (fun E₁ E₂ c => modLog_2 p W T j hj _ hLamIdentity_26.ge (hLamIdentity_26.trans_le (lt.trans (pow (by norm_num)))) E₁ E₂ c)
      (fun E₁ E₂ hE => ?_) (fun i => wrap _ i.2) (mod p W T j hj) X' hX' F hF fractionRingMvPolynomial_13).trans (by linarith)
    obtain ⟨χ, hFin, fin, dg, isOpenMemTarget⟩ := aevalEqAlgebraMap p W T L j hj E₁ E₂ hE
    exact ⟨χ, hFin.mono (pow (by norm_num)), fin, (mul_le_mul_of_nonneg_left dg hValuePos_4.le).trans torsionPoints, isOpenMemTarget⟩
  · refine (locGtLam h hX iX f closeInProof hu hs (a := (s.t ^ 2).toNNReal) ?_ (by linarith) (fun X' hX' => ?_) F F' hF).trans
      (by linarith)
    · rw [hToNNRealEqCoeToNNReal_8]
      nlinarith [mul_le_mul_of_nonneg_right hi (sq_nonneg s.t), pow (show 2 ≤ 5 by norm_num)]
    · refine modLog _ _ (submoduleSizeSubmoduleCondition hX'.1) (by rw [hToNNRealEqCoeToNNReal_8]; nlinarith) ?_
      have := log (ex n j + 1) (by unfold ex; omega)
      rw [radius_sq_entropyFiltration_eq_entropy hX'.1, hX'.H, ZMod.card, hToNNRealEqCoeToNNReal_8]
      nlinarith

theorem arithmeticSubIff_12 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ) : ∀ᶠ s : Sc in subIff_2, ∀ (p : submoduleInProof_12 C₀ s.J) (submoduleInProof_29 : ResidueGaussianGeometry p.1)
    (S : LamDenseIsDenseLamData submoduleInProof_29 n s.lam s.subringMembership) (j : ℕ), j < n → ∀ (B : Box (s.logHeightLeFinrank_2 n C₀ (ex n j + 1)) (s.logHeightLeFinrank_2 n C₀ (ex n j)))
    (yo : (MixedSampleSpace → ZMod (s.logHeightLeFinrank_2 n C₀ (ex n j + 1))) → S.W.M.F) (δ R e : ℝ) (r : ℕ) (subringInProof_19 : submoduleInProof_29.M.F),
    submoduleInProof_7 S.T j δ yo → StepCondition (yo B.X) R → radius (yo B.X) ≤ s.t ^ 2 * s.lam → R + 3 * s.lam * s.t ≤ r * s.polynomialMvPolynomial 16 →
    (r : ℝ) * s.polynomialMvPolynomial 16 ≤ s.lam ^ 4 → StepStepConditionCondition subringInProof_19 (s.polynomialMvPolynomial 16) (r * s.polynomialMvPolynomial 16) →
    (∀ E, FilterPrimesPrimesCondition s E (lieLeNorm B.Y) → dist subringInProof_19 (S.evalEqZero_2 (yo B.X ⊞₂ hiN s.subringMembership s.lam • S.T.G j E)) ≤ e) →
    ∃ (u : S.W.M.F) (err : (Fin (2 * r) → Fin (s.boxSubmoduleZMod C₀ + 1)) → ℝ), (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 5 * r * (s.polynomialMvPolynomial 16 : ℝ) ^ 2 ∧ StepCondition u (R + 2 * s.lam * s.t) ∧
      submoduleInProof_7 S.T j (δ + s.erImpl a * s.lam) (locInProof_3 B.X (projFixedByStabilizer B.X u)) ∧
      ∀ σ, Function.Injective (boxSubmoduleZMod_2 (AlgebraicClosure (ZMod (p.1 : ℕ))) ∘ σ) →
        dist (injectiveData submoduleInProof_29.mass (boxSubmoduleZMod_2 _) (s.polynomialMvPolynomial 16) r (fun i => B.g (i + 1) • subringInProof_19) σ 0) (S.evalEqZero_2 u) ≤ √(err σ) + e + 1 := by
  filter_upwards [submoduleMatrixLeFinrankBound n h₀ a, zModLeFinrankBound n h₀, subIffAlgebraicClosure h₀, lamBound_24, lamBound_16, powLeMul_2, lamPos_2, lamBound_2, evalEqDep n]
    with s shadow hat cardBound clip ⟨hw, hi⟩ ⟨polynomialMvPolynomial, _, hLamEqBy_3, hτ, cellInProof⟩ ⟨hValuePos_4, _, hπ⟩ ⟨ht, hl, hJImpl⟩ hn p submoduleInProof_29 S j hj B yo δ R e r
    subringInProof_19 h hR hm hr hr' hz he
  obtain ⟨E, hE, hBoundedDegreeIdentity_2, inlInProof_2, wrap⟩ := hat p (ex n j) (by unfold ex; omega) B
  obtain ⟨L⟩ := submonoidEndAckMembership S.W.M S.W.mass
  have hX := (indepIff.1 (B.valuationIdentity_2 (s.leAddLeftLamIdentityLe _ _ _) (s.leAddLeftLamIdentityLe _ _ _))).1
  have hR₀ : 0 ≤ R := (valueNonneg _).trans (hR.filterLeB S.W.mass).1
  have lt : 1 ≤ s.lam * s.t := by nlinarith
  rw [polynomialMvPolynomial] at hr hr'
  have coe : (s.t.toNNReal : ℝ) = s.t := Real.coe_toNNReal _ (by linarith)
  set y := hiN s.subringMembership s.lam • (S.T.G j E).truncate s.t.toNNReal
  have xEqZero : IsFixedByStabilizer E y := submoduleMatrix_7 (fun g hg => by rw [actStepConditionEq, (S.T.eqvReflSubmoduleMatrix j hj.le).eqv.aevalEqU hE.1 g hg]) _
  have ry : StepCondition y (2 * s.lam * s.t) := ((stepCondition_2 _ _).smul _).mono (by rw [coe]; gcongr)
  have hy : dist y (hiN s.subringMembership s.lam • S.T.G j E) ≤ s.tiImpl 17 := by
    rw [RadialMetricAction.distIdentity, dist_comm]
    refine clip _ _ (S.T.hPowEqMul j hj.le E hE.1).2 (by rw [coe]; nlinarith) ?_
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(S.T.hPowEqMul j hj.le E hE.1).1, coe]
    nlinarith [mul_le_mul_of_nonneg_left hw (j.cast_nonneg (α := ℝ))]
  have subringInProof_507 : StepCondition (yo B.X ⊞₂ y) (R + 2 * s.lam * s.t) := hR.box ry
  have small : R + 2 * s.lam * s.t ≤ s.lam ^ 5 := by
    linarith [pow_le_pow_right₀ (show 1 ≤ s.lam by linarith) (show 4 ≤ 5 by norm_num)]
  have algebraMapEqSingle : ∀ i : Fin (s.boxSubmoduleZMod C₀ + 1), StepCondition (B.g (i + 1) • (yo B.X ⊞₂ y)) (R + 2 * s.lam * s.t) := fun i =>
    (stepCondition_3 (δ := 0) _).1 subringInProof_507
  have onePointInfinite : (fun i : Fin (s.boxSubmoduleZMod C₀ + 1) => B.g (i + 1) • (yo B.X ⊞₂ y)) =
      fun i : Fin (s.boxSubmoduleZMod C₀ + 1) => yo (mvPolynomialPolynomial_2 B.X fun ω => ((i : ℕ) + 1 : ℕ) * lieLeNorm B.Y ω) ⊞₂ y :=
    funext fun i => by rw [isometrySmulLipschitzWithEq, h.eqv _ _ hX, B.mvPolynomialInl, xEqZero _ (inlInProof_2 _)]
  have hJ₀ : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith)
  obtain ⟨ξ, hξ, range⟩ := L.existsMatrixIsUnit (cardBound p) hValuePos_4 (by positivity)
    (le_trans (by gcongr; linarith [show 0 ≤ s.lam ^ 5 by positivity]) hπ) _ algebraMapEqSingle
  obtain ⟨err, e₀, e₁, e₂⟩ := differentialEqAevalAeval S L (ϑ := s.polynomialMvPolynomial 16) (r := r) (by rw [← NNReal.coe_pos, polynomialMvPolynomial]; exact hValuePos_4) (cardBound p) hJ₀
    (cellInProof r hr').1 (by positivity) (by rw [polynomialMvPolynomial]; linarith) (fun i => B.g (i + 1)) subringInProof_507 hz (polynomialMvPolynomial ▸ hξ)
  refine ⟨L.evalIdentity_14 0 ξ, err, e₀, e₁, (L.stepConditionIff 0).2 range, ?_, fun σ hσ => (e₂ σ hσ).trans ?_⟩
  · refine shadow p S.W S.T L j hj B.X B.Y E yo δ y ξ h hX hE.1 hBoundedDegreeIdentity_2 xEqZero hy wrap (fun i => ?_) (onePointInfinite ▸ hξ)
      (range.mono small)
    rw [← onePointInfinite]
    refine ⟨(algebraMapEqSingle i).mono small, ?_⟩
    rw [radius, ← valueEqZero_4 (B.g (i + 1)), _root_.dist_smul, ← radius]
    nlinarith [spanLeCard (yo B.X) y, (ry.filterLeB S.W.mass).1]
  · have hDistBoundIdentity := distBound (yo B.X) (hiN s.subringMembership s.lam • S.T.G j E) (yo B.X) y
    rw [dist_self, dist_comm _ y, ← S.distIdentity_8] at hDistBoundIdentity
    rw [polynomialMvPolynomial]
    linarith [dist_triangle subringInProof_19 (S.evalEqZero_2 (yo B.X ⊞₂ hiN s.subringMembership s.lam • S.T.G j E)) (S.evalEqZero_2 (yo B.X ⊞₂ y)), he E hE,
      (cellInProof r hr').2]

end ArithmeticProofFramework.ResidueGeometry
