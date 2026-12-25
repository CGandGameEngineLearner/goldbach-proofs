module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.EqvEqv

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.LevelLift
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {η l : ℝ}

theorem castAddNeNatAdd (h : IsAdmissibleWindow p η l) {a b : ℕ} (ha : a < 7) (hb : b < 7) (hab : a ≠ b) : (a : ZMod p) ≠ b := fun e => by
  have := congrArg ZMod.val e
  rw [ZMod.val_cast_of_lt (ha.trans_le h.seven_le), ZMod.val_cast_of_lt (hb.trans_le h.seven_le)] at this
  exact hab this
theorem cardIdentity_4 (h : IsAdmissibleWindow p η l) : (onePointZMod_5 p).card = 3 := by
  have h₁ : (0 : ZMod p) ≠ 2 := by exact_mod_cast castAddNeNatAdd h (a := 0) (b := 2) (by omega) (by omega) (by omega)
  have h₂ : (0 : ZMod p) ≠ 3 := by exact_mod_cast castAddNeNatAdd h (a := 0) (b := 3) (by omega) (by omega) (by omega)
  have h₃ : (2 : ZMod p) ≠ 3 := by exact_mod_cast castAddNeNatAdd h (a := 2) (b := 3) (by omega) (by omega) (by omega)
  rw [onePointZMod_5, Finset.card_map, Finset.card_eq_three]
  exact ⟨0, 2, 3, h₁, h₂, h₃, rfl⟩
theorem zModNotMem (h : IsAdmissibleWindow p η l) : ((6 : ZMod p) : OnePoint (ZMod p)) ∉ onePointZMod_5 p := by
  have h₁ : (6 : ZMod p) ≠ 0 := by exact_mod_cast castAddNeNatAdd h (a := 6) (b := 0) (by omega) (by omega) (by omega)
  have h₂ : (6 : ZMod p) ≠ 2 := by exact_mod_cast castAddNeNatAdd h (a := 6) (b := 2) (by omega) (by omega) (by omega)
  have h₃ : (6 : ZMod p) ≠ 3 := by exact_mod_cast castAddNeNatAdd h (a := 6) (b := 3) (by omega) (by omega) (by omega)
  simp [onePointZMod_5, h₁, h₂, h₃]
theorem zModNeZero_6 (h : IsAdmissibleWindow p η l) : (4 : ZMod p) ≠ 0 := by
  exact_mod_cast castAddNeNatAdd h (a := 4) (b := 0) (by omega) (by omega) (by omega)
theorem linearIndependentZMod_2 {a b : ℕ} (h : a ≠ b) :
    LinearIndependent (ZMod p) ![(Finsupp.single a 1 : FpSpace p), Finsupp.single b 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t e
  exact ⟨by simpa [h, h.symm] using DFunLike.congr_fun e a, by simpa [h, h.symm] using DFunLike.congr_fun e b⟩

def aevalIdentity_8 (p : ℕ) (l : ℝ) : ℝ≥0 := ((onePointZMod_5 p).card : ℝ≥0) * l.toNNReal
omit [Fact p.Prime] in
theorem mulIdentity_359 (h : IsAdmissibleWindow p η l) : (aevalIdentity_4 η l : ℝ) = l * (2 - η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.two_le_l]) (by linarith [h.eta_lt]))
omit [Fact p.Prime] in
theorem addIdentity_86 (h : IsAdmissibleWindow p η l) : (hiEndNNReal η l : ℝ) = l * (1 + η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.two_le_l]) (by linarith [h.eta_pos]))
theorem vojtaConjectureEqArithmetic (h : IsAdmissibleWindow p η l) : aevalIdentity_8 p l = hiEndNNReal η l + aevalIdentity_4 η l := by
  refine NNReal.eq ?_
  rw [aevalIdentity_8, cardIdentity_4 h, NNReal.coe_add, mulIdentity_359 h, addIdentity_86 h, NNReal.coe_mul,
    Real.coe_toNNReal _ (by linarith [h.two_le_l])]
  push_cast
  ring

structure PrimeIcoLinearIndependentIndicator (p : ℕ) [Fact p.Prime] (η l : ℝ) (primeInProof_36 primeInProof_37 : ℝ → ℝ≥0) : Prop where
  hp : IsBoundedWeight p primeInProof_36
  hm : IsBoundedWeight p primeInProof_37
  val : ∀ μ ∈ Set.Ico (1 : ℝ) p, primeInProof_37 μ ≤ aevalIdentity_4 η l ∧ primeInProof_36 μ - aevalIdentity_4 η l = windowTent η l μ
  aevalEqAlgebraMap : ∀ (M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (B : WeightedProjectiveModel p M) (d d' : FpSpace p), LinearIndependent (ZMod p) ![d, d'] →
    ∀ S : Set ℝ, MeasurableSet S →
      fibZMod p (onePointZMod_5 p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (onePointZMod_9 p d d' v)) (6 : ZMod p) =
        B.F (S.indicator primeInProof_36) (onePointZMod_9 p d d' (6 : ZMod p)) ⊞₂ B.F (S.indicator primeInProof_37) (onePointZMod_9 p d d' (2 : ZMod p))
theorem existsIndicator (h : IsAdmissibleWindow p η l) : ∃ primeInProof_36 primeInProof_37, PrimeIcoLinearIndependentIndicator p η l primeInProof_36 primeInProof_37 :=
  let ⟨primeInProof_36, primeInProof_37, hp, hm, val, aevalEqAlgebraMap⟩ := icoEqIndicator h
  ⟨primeInProof_36, primeInProof_37, hp, hm, fun μ hμ => ⟨(val μ hμ).1, (val μ hμ).2.1⟩, aevalEqAlgebraMap⟩

theorem indicatorIdentity_5 (S : Set ℝ) (γ : ℝ → ℝ≥0) :
    S.indicator γ * windowIndicator η l = (S ∩ window η l).indicator γ ∧
      S.indicator γ * (1 - windowIndicator η l) = (S \ window η l).indicator γ := by
  constructor <;> funext μ <;> by_cases h₁ : μ ∈ S <;> by_cases h₂ : μ ∈ window η l <;> simp [windowIndicator, h₁, h₂]

variable {primeInProof_36 primeInProof_37 : ℝ → ℝ≥0} {S : Set ℝ}
theorem PrimeIcoLinearIndependentIndicator.aIdentity (hb : PrimeIcoLinearIndependentIndicator p η l primeInProof_36 primeInProof_37) (h : IsAdmissibleWindow p η l) (hA : window η l ⊆ S) {i : ℕ} (hi : i < j + 1) {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    liftDigitWeight η l j (aevalIdentity_8 p l) (S.indicator primeInProof_36) i μ - aevalIdentity_4 η l = liftDigitWeight η l j (hiEndNNReal η l) (windowTent η l) i μ ∧
      liftDigitWeight η l j (aevalIdentity_8 p l) (S.indicator primeInProof_37) i μ - aevalIdentity_4 η l = liftDigitWeight η l j (hiEndNNReal η l) 0 i μ := by
  obtain ⟨v₁, v₂⟩ := hb.val μ hμ
  have v₃ := tsub_eq_zero_of_le v₁
  rw [vojtaConjectureEqArithmetic h]
  by_cases hw : μ ∈ window η l
  · rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | lt
    · simp [liftDigitWeight, windowIndicator, ite_apply, hw, hA hw, v₂, v₃]
    · simp [liftDigitWeight, windowIndicator, ite_apply, hw, lt, lt.ne]
  · have z : windowTent η l μ = 0 := by simpa [hw] using (h.memLowLe μ).2
    rw [z] at v₂
    by_cases hS : μ ∈ S <;> by_cases  i₀ : i = 0 <;> simp [liftDigitWeight, windowIndicator, ite_apply, hw, hS, i₀, z, v₂, v₃]

theorem PrimeIcoLinearIndependentIndicator.indicatorEqAdd (hb : PrimeIcoLinearIndependentIndicator p η l primeInProof_36 primeInProof_37) (h : IsAdmissibleWindow p η l) (hA : window η l ⊆ S) {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (S.indicator primeInProof_36 μ * windowTent η l μ : ℝ) = windowTent η l μ * windowTent η l μ + aevalIdentity_4 η l * windowTent η l μ := by
  rcases (zero_le (a := windowTent η l μ)).eq_or_lt with z | pos
  · simp [← z]
  · have v := (hb.val μ hμ).2
    have le : aevalIdentity_4 η l ≤ primeInProof_36 μ := (tsub_pos_iff_lt.1 (v ▸ pos)).le
    rw [Set.indicator_of_mem (hA ((h.memLowLe μ).2.1 pos)), ← add_mul, ← NNReal.coe_add, ← tsub_add_cancel_of_le le, v]

variable [W.IsDense] (D : PrimeDigitModel W)
theorem PrimeIcoLinearIndependentIndicator.indicatorIdentity (hb : PrimeIcoLinearIndependentIndicator p η l primeInProof_36 primeInProof_37) (hS : MeasurableSet S) {e e' : MixedSampleSpace → ZMod p} (he : IsUniformLocal (pairVariables e e')) :
    fibZMod p (onePointZMod_5 p) (fun v => D.weightedFiltration (S.indicator fun _ => l.toNNReal) (onePointZMod e e' v)) (6 : ZMod p) =
      D.weightedFiltration (S.indicator primeInProof_36) (fun ω => 1 * e ω + 6 * e' ω) ⊞₂ D.weightedFiltration (S.indicator primeInProof_37) fun ω => 1 * e ω + 2 * e' ω := by
  obtain ⟨Z, -, i⟩ := isRatLeSqrt Unit (finTwoArrowEquivFinCasesGt_2 he).1
  obtain ⟨B, hB, -⟩ := (finTwoArrowEquivFinCasesGt_2 he).rangeIdentity i.symm
  obtain ⟨B', -, link, -⟩ := D.subringDistinct (finTwoArrowEquivFinCasesGt_2 he) hB
  have line : ∀ γ, IsBoundedWeight p γ → ∀ v,
      B'.F γ (onePointZMod_9 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) = D.weightedFiltration γ (onePointZMod e e' v) := fun γ hγ v => by
    cases v with
    | infty =>
      refine (link γ (Finsupp.single 1 1) hγ (by simp) (Finsupp.support_single_subset.trans (by simp))).trans ?_
      simp [onePointZMod]
    | coe s =>
      refine (link γ (Finsupp.single 0 1 + s • Finsupp.single 1 1) hγ (fun e => by simpa using DFunLike.congr_fun e 0)
        (Finsupp.support_add.trans (Finset.union_subset (Finsupp.support_single_subset.trans (by simp))
          (Finsupp.support_smul.trans (Finsupp.support_single_subset.trans (by simp)))))).trans ?_
      simp [onePointZMod]
  have := hb.aevalEqAlgebraMap _ B' _ _ (linearIndependentZMod_2 zero_ne_one) S hS
  simp only [line _ ((IsBoundedWeight.const _).indicatorInProof hS), line _ (hb.hp.indicatorInProof hS), line _ (hb.hm.indicatorInProof hS)] at this
  simpa [onePointZMod] using this

theorem PrimeIcoLinearIndependentIndicator.indicatorIdentity_2 (hb : PrimeIcoLinearIndependentIndicator p η l primeInProof_36 primeInProof_37) (h : IsAdmissibleWindow p η l) (hS : MeasurableSet S) (c : ℝ≥0)
    {X Y : MixedSampleSpace → ZMod (p ^ (j + 1))} (hE : IsUniformLocal (pairVariables X Y)) :
    c • onePointZMod_13 D η l j X Y ⊞₂ indicatorIdentityZMod D η l j (S.indicator fun _ => l.toNNReal) (onePointZMod_5 p) X Y (6 : ZMod p) =
      liftDigitFiltration D η l j c (S.indicator primeInProof_36) (natDegreeNeEval_2 1 6 X Y) ⊞₂ liftDigitFiltration D η l j c (S.indicator primeInProof_37) (natDegreeNeEval_2 1 2 X Y) := by
  have hw : MeasurableSet (window η l) := measurableSet_Ioo
  have powMemMem := zModInjectiveIffBijective one_ne_zero 6 hE
  have e : natDegreeNeEval_2 (-4) 1 Y (natDegreeNeEval_2 1 6 X Y) = natDegreeNeEval_2 1 2 X Y := funext fun ω => by
    simp only [natDegreeNeEval_2, Equiv.apply_symm_apply]
    congr 1
    module
  have hNegNeZeroIdentity := zModInjectiveIffBijective (neg_ne_zero.2 (zModNeZero_6 h)) 1 (submoduleHA powMemMem)
  rw [e] at hNegNeZeroIdentity
  have hComapEqHB := submoduleHA hNegNeZeroIdentity
  obtain ⟨u, u', -⟩ := indepIff.1 hComapEqHB
  let ω : ℕ → ℝ → ℝ≥0 := fun i => if i < j then windowIndicator η l else 0
  have hω : ∀ i, IsBoundedWeight p (ω i) := fun i => by
    dsimp only [ω]
    split_ifs
    exacts [indicatorBase_2 η l, IsBoundedWeight.const 0]
  have one : ∀ {m : ℕ} {a : ℝ → ℝ≥0}, IsBoundedWeight p a → ∀ i, IsBoundedWeight p (if i = m then a else 0) := fun ha i => by
    split_ifs
    exacts [ha, IsBoundedWeight.const 0]
  have coneAckMembershipNe : ∀ a : ℝ → ℝ≥0, liftDigitWeight η l j c a = c • ω +
      ((fun i => if i = 0 then a * (1 - windowIndicator η l) else 0) + fun i => if i = j then a * windowIndicator η l else 0) := fun a => by
    funext i
    rw [liftDigitWeight, add_assoc]
    simp [ω]
  have V : onePointZMod_13 D η l j X Y = digitFiltration D (j + 1) ω (natDegreeNeEval_2 1 6 X Y) ⊞₂ digitFiltration D (j + 1) ω (natDegreeNeEval_2 1 2 X Y) := by
    rw [onePointZMod_13, windowDigitFiltration, spanRangeIdentity_5 j.le_succ (fun _ => indicatorBase_2 η l) (indepIff.1 hE).1,
      spanRangeIdentity_5 j.le_succ (fun _ => indicatorBase_2 η l) (indepIff.1 hE).2.1,
      ← spanIdentityMemRangeEq_2 D hω hω (fun _ _ _ => le_rfl) hE one_ne_zero 6, boxMidIdentityEq, boxMidIdentityEq (digitFiltration D _ ω (natDegreeNeEval_2 1 6 X Y)),
      ← e, spanIdentityMemRangeEq_2 D hω hω (fun _ _ _ => le_rfl) (submoduleHA powMemMem) (neg_ne_zero.2 (zModNeZero_6 h)) 1]
  have p₁ := hb.hp.indicatorInProof (hS.diff hw)
  have p₂ := hb.hm.indicatorInProof (hS.diff hw)
  have p₃ := hb.hp.indicatorInProof (hS.inter hw)
  have p₄ := hb.hm.indicatorInProof (hS.inter hw)
  have hc : ∀ i, IsBoundedWeight p ((c • ω) i) := fun i => (hω i).smul c
  have add : ∀ {γ δ : ℕ → ℝ → ℝ≥0}, (∀ i, IsBoundedWeight p (γ i)) → (∀ i, IsBoundedWeight p (δ i)) → ∀ i, IsBoundedWeight p ((γ + δ) i) :=
    fun hγ hδ i => (hγ i).add (hδ i)
  rw [liftDigitFiltration, liftDigitFiltration, coneAckMembershipNe, coneAckMembershipNe]
  simp only [indicatorIdentity_5]
  rw [(addEqMatrix D hc hc (add (one p₁) (one p₃)) (add (one p₂) (one p₄)) hComapEqHB).1,
    (addEqMatrix D (one p₁) (one p₂) (one p₃) (one p₄) hComapEqHB).1,
    (spanRangeIdentity hω hω c u).2.1, (spanRangeIdentity hω hω c u').2.1, ← boxIdentity, ← V,
    indicatorIdentityIdentity_2 D j.succ_pos _ u, indicatorIdentityIdentity_2 D j.succ_pos _ u', indicatorIdentityIdentity_2 D j.lt_succ_self _ u,
    indicatorIdentityIdentity_2 D j.lt_succ_self _ u', indicatorIdentityZMod, (indicatorIdentity_5 _ _).1, (indicatorIdentity_5 _ _).2,
    hb.indicatorIdentity D (hS.diff hw) (zMod_17 hE j.succ_pos), hb.indicatorIdentity D (hS.inter hw) (zMod_17 hE j.lt_succ_self),
    zModIdentity_14 _ _ _ _ j.succ_pos, zModIdentity_14 _ _ _ _ j.succ_pos, zModIdentity_14 _ _ _ _ j.lt_succ_self, zModIdentity_14 _ _ _ _ j.lt_succ_self]
  rfl

end ArithmeticProofFramework.ResidueGeometry.LevelLift
