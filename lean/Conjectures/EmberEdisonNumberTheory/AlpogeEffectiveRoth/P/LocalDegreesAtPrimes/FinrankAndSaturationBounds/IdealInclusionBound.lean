module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.WordMatrices.SignIdentityWittVectorCondition

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace SubMatrixWordWordData
open ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} {σ : UltrafilterFilterAtTopExpNonnegData} {d : ArakelovDegree A} (R : (linearIndependentEqInl d σ).Real)
  {𝔏 : Type} [CompleteRankLattice 𝔏] (𝔘 : CompleteRankLattice.UltrafilterSubmoduleSystemProduct σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
  {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}

theorem tendstoGtLam_13 (hl : SignIdentityWittVectorCondition σ lam) {r' r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (h : ∀ J, A.IsFiniteStepGenerated (y J) ∧ A.IsFiniteStepGenerated (z J) ∧ BinaryForms.IsIntegerStepWithin (y J) (r' J) ∧ BinaryForms.IsIntegerStepWithin (z J) (r J) ∧
      r' J ≤ c * lam J ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => d.logBound_16 (y J) (z J) (r' J) (r J) (x J) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((surjectiveIffValuation R 𝔘).b (idealInclusion 𝔘 lam y) ((surjectiveIffValuation R 𝔘).isUnitIffEval (ξ • idealInclusion 𝔘 lam z)))) := by
  obtain ⟨l, mulNegMulBound, hU, hb⟩ := existsWittVectorTruncate (d := d) R 𝔘 hl (c := c)
    (fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2⟩) hx
  have integralIdentity : R.C.toLatticeSystem.logIndex (R.U l) = (ξ • idealInclusion 𝔘 lam z).firstMoment := hU ▸ (surjectiveIffValuation R 𝔘).integralIdentityIdentity_8 _
  have hz : A.SubmoduleSubmoduleConditionCondition_2 lam c z := lamInProof_36 fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2.1⟩
  refine (tendstoGtIoc_2 R 𝔘 hl mulNegMulBound (c := c) (fun J => ⟨(h J).1, (h J).2.2.1, (h J).2.2.2.2.1⟩) _
    (by rw [integralIdentity, hU]; exact (surjectiveIffValuation R 𝔘).negNegPreStepEq _) (integralIdentity ▸ tendstoGtLog_13 𝔘 hl hz hx)).congr fun J => ?_
  simp only [hb J _ ((h J).1.2 _), ArakelovDegree.logBound_16]

theorem iocBound_10 {ι : Type} [Fintype ι] {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} (h₀ : A.IsStepGenerated S₀)
    (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {y z : A.M.F} {r : ℕ} (hr : 1 ≤ r) (xEqZero : A.IsFiniteStepGenerated y) (subringInProof_8 : A.IsFiniteStepGenerated z)
    (hy : BinaryForms.IsIntegerStepWithin y r) (hz : BinaryForms.IsIntegerStepWithin z r) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.supportGtLog S₀ t (y.step i) + ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.supportGtLog S₀ t (z.step i) -
        d.primesLog y z - 24 * lamBinEntropy r * (4 * Fintype.card ι) ≤
      ∑ i ∈ Finset.Ioc (-((r + r : ℕ) : ℤ)) (r + r : ℕ), d.supportGtLog S₀ t ((y ⊞₂ z).step i) := by
  have merge := d.toRingHomEqFinrank one_pos (Nat.one_le_cast.2 hr) xEqZero subringInProof_8 (supportMonomialIff.2 hy) (supportMonomialIff.2 hz)
    (fun U => d.supportGtLog S₀ t U + d.deg U) (by rw [d.botEqZero_2 h₀, d.degEqZero, add_zero]) (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) (4 * Fintype.card ι) (by positivity)
    fun _ _ => d.degBoundInProof_3 h₀ ht
  have D : ∀ {w : A.M.F} {r : ℕ}, BinaryForms.IsIntegerStepWithin w r → d.D w = -∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.deg (w.step i) :=
    fun hw => by rw [ArakelovDegree.D, hw.stepEqIoc _ d.degEqZero d.degEqZero_2]
  simp only [div_one, Nat.floor_natCast, one_mul, mul_one, Finset.sum_add_distrib] at merge
  rw [ArakelovDegree.primesLog, D hy, D hz, D (hy.castAddBox hz), lamBinEntropy, Nat.cast_add, ← two_mul]
  linarith

theorem idealInclusionBound_7 (hl : SignIdentityWittVectorCondition σ lam) (hc : 1 ≤ c) (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (hz : A.SubmoduleSubmoduleConditionCondition_2 lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.primesLog (y J) (z J) ≤ κ * (lam J * σ.u J))
    {n : R.C.X} (hn : n ∈ pointsImpl R) (h0 : R.C.toLatticeSystem.logIndex n.pt.1 = 0) :
    (surjectiveIffValuation R 𝔘).b (idealInclusion 𝔘 lam y) n + (surjectiveIffValuation R 𝔘).b (idealInclusion 𝔘 lam z) n - κ ≤
      (surjectiveIffValuation R 𝔘).b (idealInclusion 𝔘 lam y ⊞₂ idealInclusion 𝔘 lam z) n := by
  obtain ⟨l, mulNegMulBound, hU⟩ := hn
  rw [hU] at h0
  have lim : ∀ {c : ℕ} {w : ℕ → A.M.F} {r : ℕ → ℕ}, (∀ J, r J = c * lam J) → A.SubmoduleSubmoduleConditionCondition_2 lam c w → Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), d.supportGtLog (l.S J) (l.t J) ((w J).step i)) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((surjectiveIffValuation R 𝔘).b (idealInclusion 𝔘 lam w) n)) := fun hr hw => by
    simpa only [h0, zero_mul, mul_zero, sub_zero] using tendstoGtIoc R 𝔘 hl mulNegMulBound
      (fun J => ⟨(hw J).1, hr J ▸ (hw J).2, (hr J).le⟩) n (by rw [h0, ClosedSubmoduleSystem.sIdentity (R.mem l), hU])
  have err : Tendsto (fun J => 96 * c * (l.m J * Real.log (2 * (c * lam J : ℕ))) / σ.u J) σ.𝒰 (𝓝 0) := by
    refine (UltrafilterFilterAtTopExpNonnegData.FilterCondition_3.add l.rank (UltrafilterFilterAtTopExpNonnegData.FilterCondition_3.algebraMapInProof_6 hl.le c)).tendstoGt_6 (C := 96 * c) ?_
    filter_upwards [hl.lamNeZero] with J hJImpl
    have one : (1 : ℝ) ≤ (c * lam J : ℕ) := Nat.one_le_cast.2 (Nat.mul_pos hc (Nat.pos_of_ne_zero hJImpl))
    have m₀ : (0 : ℝ) ≤ l.m J := Nat.cast_nonneg _
    have log : 0 ≤ Real.log (2 * (c * lam J : ℕ)) := Real.log_nonneg (by linarith)
    rw [abs_of_nonneg (by positivity), lamBinEntropy, Nat.cast_add, ← one_mul (Real.log _)]
    gcongr <;> linarith
  have left := (((lim (fun _ => rfl) hy).add (lim (fun _ => rfl) hz)).sub_const κ).sub err
  rw [sub_zero] at left
  rw [← idealInclusionIdentity_7 𝔘 hl hy hz]
  refine le_of_tendsto_of_tendsto left (lim (r := fun J => c * lam J + c * lam J) (fun _ => (add_mul ..).symm)
    (hy.box hz)) ?_
  filter_upwards [h, hl.lamNeZero, mulNegMulBound.subEqTop_9, σ.atTopInProof] with J hκ hJImpl top hu
  have pos : (0 : ℝ) < lam J := by positivity
  have step := iocBound_10 (d := d) (l.word J) top (Nat.mul_pos hc (Nat.pos_of_ne_zero hJImpl)) (hy J).1 (hz J).1
    (hy J).2 (hz J).2
  have e : 96 * c * (l.m J * Real.log (2 * (c * lam J : ℕ))) / σ.u J =
      24 * lamBinEntropy (c * lam J) * (4 * Fintype.card (Fin (l.m J))) / (lam J * σ.u J) := by
    rw [lamBinEntropy, Fintype.card_fin, Nat.cast_mul]
    field_simp
    ring
  rw [e, ← mul_div_cancel_right₀ κ (mul_pos pos hu).ne', ← add_div, ← sub_div, ← sub_div]
  gcongr
  linarith

theorem idealInclusionBound (hl : SignIdentityWittVectorCondition σ lam) (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (hz : A.SubmoduleSubmoduleConditionCondition_2 lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.primesLog (y J) (z J) ≤ κ * (lam J * σ.u J))
    (n) (hn : n ∈ (surjectiveIffValuation R 𝔘).B) (h0 : (surjectiveIffValuation R 𝔘).integralIdentity n = 0) :
    (surjectiveIffValuation R 𝔘).b (idealInclusion 𝔘 lam y) n + (surjectiveIffValuation R 𝔘).b (idealInclusion 𝔘 lam z) n - κ ≤
      (surjectiveIffValuation R 𝔘).b (idealInclusion 𝔘 lam y ⊞₂ idealInclusion 𝔘 lam z) n := by
  obtain ⟨a, ha, lim⟩ := mem_closure_iff_seq_limit.1 (xMemClosure R hn h0)
  have cont : ∀ w, Tendsto (fun i => (surjectiveIffValuation R 𝔘).b w (a i)) atTop (𝓝 ((surjectiveIffValuation R 𝔘).b w n)) := fun w => by
    have isOpenMemTarget := (tendsto_iff_dist_tendsto_zero.1 lim).const_mul (2 * radius w)
    rw [mul_zero] at isOpenMemTarget
    exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun i => (surjectiveIffValuation R 𝔘).distH0 w (ha i).2 h0) isOpenMemTarget)
  exact le_of_tendsto_of_tendsto' (((cont _).add (cont _)).sub_const κ) (cont _) fun i => idealInclusionBound_7 R 𝔘 hl
    (Nat.le_add_left 1 c) (hy.lamInProof_2 (Nat.le_add_right c 1)) (hz.lamInProof_2 (Nat.le_add_right c 1)) h (ha i).1 (ha i).2

end SubMatrixWordWordData
end ArithmeticProofFramework
