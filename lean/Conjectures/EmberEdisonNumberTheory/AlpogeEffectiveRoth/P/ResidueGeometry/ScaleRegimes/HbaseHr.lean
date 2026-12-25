module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SubIffFamCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.TowerStepDistances.SubmoduleBound3
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.AntiLam

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction

def Sc.kkImpl (s : Sc) (κ : ℕ) : ℕ := ⌈s.t ^ κ⌉₊

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ} (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem subringMembershipBound (C₁ : ℝ) {κ : ℕ} (hκ : 3 ≤ κ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (j : ℕ), j < n →
    ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.ValuationMvPolynomialCondition j α) (z / 2 + s.logSubIff n C₀) ε₁ D₁ →
    IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (expSubIff z)) ε₂ D₂ →
    s.kkImpl κ * (ε₁ + ε₂) ≤ √(windowMass s.subringMembership) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.ValuationMvPolynomialCondition j (α - 1 / s.kkImpl κ)) z
      (ε₁ + ε₂ + 2 * s.subringMembership * √(windowMass s.subringMembership) / s.kkImpl κ + s.erImpl (κ + 5))
      (D₁ + D₂ + s.valuationIdentity_5 * Real.log (expSubIff z) + s.lam ^ C') := by
  obtain ⟨C', h⟩ := TranscendentalAevalCondition.adjoinIdentity_2 (n := n) hA h₀ C₁ κ
  refine ⟨C', ?_⟩
  filter_upwards [h, TranscendentalAevalCondition.powBoundInProof_99 (κ := κ) (by omega)] with s h ⟨h₁, _, h₂⟩ 𝒮 j hj using h 𝒮 j (s.kkImpl κ) hj h₁ h₂
omit hA in
theorem zLeLam {j a c : ℕ} (hj : j ≤ n) (h : SubIffFamCondition_3 d n C₀ j (a + 1) c) (hA : NumberFieldAlgebraMapCondition d C) : ∀ᶠ s : Sc in subIff_2,
    ∀ (𝒮 : FamImpl A n C₀ s) (z : ℝ), s.logSubIff n C₀ ≤ z → z ≤ 30 * s.logSubIff n C₀ →
    IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.G j) z (s.erImpl a) (s.lam ^ c) := by
  filter_upwards [h, TranscendentalAevalCondition.injectiveIdentity_2 (n := n) hA h₀, MeasureUniformOnCondition.mulEqCard n (C₀ := C₀) (by omega),
    mulLePow_2 n (C₀ := C₀) (by omega), powBoundInProof_19 2 0 a, mulBoundInProof_7 1 (a + 1), antitoneStrictBound, evalEqDep 1, cBound 1]
    with s h htrImpl mulEqCard ⟨hΔ, _, hbase⟩ torsionPoints_2 hti ⟨pos, _⟩ ht hJImpl 𝒮 z hz hz'
  have hL := submoduleInProof_83 (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.algebraMapIdentity n C₀ := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := C₀) hJImpl])) (one_le_pow₀ hJImpl)) hbase
  have size : Real.exp z ≤ s.logHeightLeFinrank_2 n C₀ (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.logSubIff n C₀) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.algebraMapIdentity n C₀ : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.logSubIff, Real.exp_log (by linarith)]
      _ ≤ (s.algebraMapIdentity n C₀ : ℝ) ^ ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y, hy, hl⟩ := h 𝒮 _ (mulEqCard z _ hz hL) fun ω => (submoduleLeExp (by linarith) 0 ω).trans size
  rw [pow_zero, mul_one] at torsionPoints_2
  exact htrImpl 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.eqvReflSubmoduleMatrix j hj).eqv, (𝒮 p).T.diffHj j hj⟩) hz hL hy hl
    (by linarith [pos (a + 1)]) (by linarith)
theorem fgDefMapSpanGt (C₁ : ℝ) {j : ℕ} (hj : j < n) (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ,
    SubIffFamCondition_3 d n C₀ (j + 1) a c → SubIffFamCondition_4 d n C₀ C₁ j a c → SubIffFamCondition_4 d n C₀ C₁ (j + 1) a' C' := by
  refine ⟨a' + 3 + 6, fun c => ?_⟩
  obtain ⟨c', xRepInProof_3⟩ := subringMembershipBound (n := n) hA h₀ C₁ (κ := a' + 3) (by omega)
  obtain ⟨M, hM⟩ := TranscendentalAevalCondition.rLeLam n h₀ C₁ c c'
  refine ⟨M + 1, fun hT0Impl hT => ?_⟩
  filter_upwards [xRepInProof_3, hM, hT, zLeLam h₀ hj hT0Impl hA, TranscendentalAevalCondition.mulLePow_17 C₁, TranscendentalAevalCondition.powBoundInProof_99 (κ := a' + 3) (by omega),
    TranscendentalAevalCondition.addLeMul (Nat.zero_lt_of_lt hj) (a' + 3), TranscendentalAevalCondition.rLeAdd a', TranscendentalAevalCondition.lamNonneg, TranscendentalAevalCondition.arithmeticSubIff_2, antitoneStrictBound,
    mulLePow_2 n (C₀ := C₀) (by omega), lamBound_2]
    with s xRepInProof_3 ⟨hB, hM⟩ hT hbase primeCondition_24 ⟨_, hk, hk'⟩ hstepImpl hend ⟨σ, _⟩ hw ⟨pos, _⟩ ⟨hΔ, _⟩ ⟨ht, htlImpl, _⟩ 𝒮 z hz hzJ
  change 0 ≤ s.valuationIdentity_5 at σ
  change s.t ^ (a' + 3) ≤ s.kkImpl (a' + 3) at hk
  change (s.kkImpl (a' + 3) : ℝ) ≤ _ at hk'
  set k : ℝ := (s.kkImpl (a' + 3) : ℝ)
  have hk₀ : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hN : ∀ r ≤ ⌊5 * s.t⌋₊, (r : ℝ) ≤ 5 * s.t := fun r hr =>
    (Nat.cast_le.2 hr).trans (Nat.floor_le (by linarith))
  have hpowImpl : ∀ m, 0 ≤ s.lam ^ m := fun m => pow_nonneg (by linarith) m
  have hn : 0 ≤ s.valuationIdentity_5 * (n * (s.logSubIff n C₀ + 1)) := mul_nonneg σ (mul_nonneg n.cast_nonneg (by linarith))
  have unit : 0 ≤ s.erImpl (a' + 3 + 6) + 2 * s.subringMembership * √(windowMass s.subringMembership) / k + s.erImpl (a' + 3 + 5) := by
    have := hw.pos
    have := pos (a' + 3 + 6)
    have := pos (a' + 3 + 5)
    positivity
  let P : ℕ → ℝ → ℝ → Prop := fun r α z => IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.ValuationMvPolynomialCondition j α) z (TranscendentalAevalCondition.oneInProof s (a' + 3) k r)
    (s.valuationIdentity_5 * (j + 1) * z + (r + 1) * s.lam ^ M)
  have base : ∀ r z, 10 * s.logSubIff n C₀ ≤ z → z ≤ 30 * s.logSubIff n C₀ → P r 1 z := fun r z h₁ h₂ => by
    simp only [P, TranscendentalAevalCondition.addIdentity_35]
    refine TranscendentalAevalCondition.arithmeticInProof_23 (hbase 𝒮 z (by linarith) h₂) (le_add_of_nonneg_right (by positivity)) ?_
    have : 0 ≤ s.valuationIdentity_5 * (j + 1) * z := mul_nonneg (by positivity) (by linarith)
    linarith [hpowImpl c', mul_nonneg r.cast_nonneg (hpowImpl M)]
  have step : ∀ r < ⌊5 * s.t⌋₊, ∀ α z, 30 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J → 1 - r * (1 / k) ≤ α → α ≤ 1 →
      P r α (z / 2 + s.logSubIff n C₀) → P (r + 1) (α - 1 / k) z := fun r hr α z h₁ h₂ a₁ a₂ H => by
    have hr' := hN r hr.le
    obtain ⟨-, q₁, q₂⟩ := TranscendentalAevalCondition.oneLeLog (show 0 ≤ z by linarith)
    have q₀ : 0 ≤ Real.log (expSubIff z) := Real.log_natCast_nonneg _
    have mulMemOfReal := (hend k r hk r.cast_nonneg hr').1
    have hPowBound_75 := (hM j (z - Real.log (expSubIff z)) 0 (by linarith) (by linarith) (by linarith) (by linarith)).2
    refine TranscendentalAevalCondition.arithmeticInProof_23 (xRepInProof_3 𝒮 j hj α z _ _ _ _ h₁ h₂ (by linarith) a₂ H
      (hT 𝒮 _ (by linarith) (by linarith)) (hstepImpl k r hk₀ hk' hr')
      (hM _ _ r hj' (by linarith) (by linarith) hr').2 (by linarith [hpowImpl c'])) (le_of_eq ?_) ?_
    · simp only [TranscendentalAevalCondition.oneInProof, Nat.cast_succ]
      ring
    · have := mul_le_mul_of_nonneg_left (TranscendentalAevalCondition.addBound_51 (Δ := s.logSubIff n C₀) j.cast_nonneg hj'
        (by linarith) q₁ q₂) σ
      push_cast
      linarith
  obtain ⟨α, hα, hα', H⟩ := TranscendentalAevalCondition.mulBoundInProof_20 (by linarith) (by positivity) base step _ le_rfl z hz hzJ
    (hzJ.trans (primeCondition_24.trans (le_mul_of_one_le_left (by positivity) (by linarith))))
  intro L hL
  obtain ⟨y, hy, hl⟩ := H L hL
  obtain ⟨mulMemOfReal, fin⟩ := hend k _ hk (Nat.cast_nonneg _) (hN _ le_rfl)
  have hw₀ : 0 ≤ ⌊5 * s.t⌋₊ * (1 / k) * √(windowMass s.subringMembership) := by positivity
  refine ⟨y, hy.mono le_rfl ?_, EvalGtNcardCondition.mono hl (by linarith) fun p hp E hE => ?_⟩
  · push_cast
    linarith [(hM 0 z _ n.cast_nonneg (by linarith) hzJ (hN _ le_rfl)).1]
  · have e := TranscendentalAevalCondition.distEqMul (𝒮 p).T hj ⟨by linarith, hα'⟩ hE.1
    rw [← (𝒮 p).distIdentity_8] at e
    refine (dist_triangle _ _ _).trans ((add_le_add (hp E hE) e.le).trans (le_trans ?_ fin))
    gcongr
    linarith
set_option linter.unusedSectionVars false in
theorem arithmeticInProof_30 (C₁ : ℝ) (a : ℕ) : SubIffFamCondition_4 d n C₀ C₁ 0 a 0 := by
  filter_upwards [antitoneStrictBound, evalEqDep 0] with s ⟨pos, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.aevalIff hA).mono (by linarith) (by simp), EvalGtNcardCondition.filterCondition (pos a).le fun p E hE => ?_⟩
  beta_reduce
  rw [(𝒮 p).T.valueEqZero_21 E hE.1, LamDenseIsDenseLamData.valueEqZero_31]
  exact ((resIdentity_2 p.1 0).2.trans valueEqZero_8).trans_le (pos a).le

end ArithmeticProofFramework.ResidueGeometry
