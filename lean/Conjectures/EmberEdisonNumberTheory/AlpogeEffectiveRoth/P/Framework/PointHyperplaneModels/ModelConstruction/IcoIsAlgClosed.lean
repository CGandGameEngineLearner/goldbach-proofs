module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.OnePointInfty

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingOnePointTheory
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel

section hGInProof_12
variable {p : ℕ}
open Classical in
theorem measurablePiecewise {A : Set ℝ} (hA : MeasurableSet A) (γ δ : BoundedWeight (p := p)) :
    Measurable (A.piecewise γ.1 δ.1) ∧ BddAbove (A.piecewise γ.1 δ.1 '' Ico 1 p) := by
  refine ⟨γ.2.1.piecewise hA δ.2.1, (γ.2.2.union δ.2.2).mono ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  by_cases h : μ ∈ A
  · exact .inl ⟨μ, hμ, (piecewise_eq_of_mem _ _ _ h).symm⟩
  · exact .inr ⟨μ, hμ, (piecewise_eq_of_notMem _ _ _ h).symm⟩
def normLeBoundedContinuousFunction {A : Set ℝ} (hA : MeasurableSet A) (γ δ : BoundedWeight (p := p)) : BoundedWeight (p := p) := ⟨_, measurablePiecewise hA γ δ⟩
theorem mulMemIcc {A : Set ℝ} (hA : MeasurableSet A) (γ δ : BoundedWeight (p := p)) {μ} (h : μ ∈ A) :
    (normLeBoundedContinuousFunction hA γ δ).1 μ = γ.1 μ := by classical exact piecewise_eq_of_mem _ _ _ h
theorem piecewiseEqOfNotMemSmul {A : Set ℝ} (hA : MeasurableSet A) (γ δ : BoundedWeight (p := p)) {μ} (h : μ ∉ A) :
    (normLeBoundedContinuousFunction hA γ δ).1 μ = δ.1 μ := by classical exact piecewise_eq_of_notMem _ _ _ h
theorem mulIdentity_129 (t : ℝ≥0) (γ : BoundedWeight (p := p)) (μ) : (γ.smul t).1 μ = t * γ.1 μ := rfl
theorem icoMeasurable (γ δ : BoundedWeight (p := p)) (μ) : (γ.logbPrime δ).1 μ = γ.1 μ - δ.1 μ := rfl
theorem ptsLeEval (γ : BoundedWeight (p := p)) : ∃ R : ℝ≥0, ∀ μ ∈ Ico (1 : ℝ) p, γ.1 μ ≤ R :=
  let ⟨R, hR⟩ := γ.2.2; ⟨R, fun μ hμ => hR ⟨μ, hμ, rfl⟩⟩
theorem measurableGtENNReal (γ : BoundedWeight (p := p)) : Measurable fun μ => (γ.1 μ : ℝ) := γ.2.1.coe_nnreal_real
end hGInProof_12

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {X : PointHyperplaneModel a} (B : SpectralRepresentation X)
theorem icoMembership : ∀ᵐ μ ∂B.m, μ ∈ Ico (1 : ℝ) p := B.supp
theorem integrableGtGaussianReal (γ δ : BoundedWeight (p := p)) : Integrable (fun μ => (γ.1 μ * δ.1 μ : ℝ)) B.m := by
  have := B.fin
  obtain ⟨R, hR⟩ := ptsLeEval γ
  obtain ⟨R', hR'⟩ := ptsLeEval δ
  refine Integrable.of_bound ((measurableGtENNReal γ).mul (measurableGtENNReal δ)).aestronglyMeasurable (R * R') ?_
  filter_upwards [icoMembership B] with μ hμ
  rw [Real.norm_of_nonneg (by positivity)]
  exact_mod_cast mul_le_mul' (hR μ hμ) (hR' μ hμ)
theorem icoBoxCondition {matrixInProof_953 ψ₁ ψ : BoundedWeight (p := p)} (h : ∀ μ ∈ Ico (1 : ℝ) p, ψ.1 μ = matrixInProof_953.1 μ + ψ₁.1 μ) :
    IsBoxSum (B.ofWeight matrixInProof_953) (B.ofWeight ψ₁) (B.ofWeight ψ) := by
  have h₁ := B.add matrixInProof_953 ψ₁ (matrixInProof_953.add ψ₁) fun _ => rfl
  have h₂ : Eqv (B.ofWeight ψ) (B.ofWeight (matrixInProof_953.add ψ₁)) := B.eqvInProof_24 ((icoMembership B).mono h)
  exact ⟨h₁.1, h₂.1.trans h₁.2.1, h₂.2.trans h₁.2.2⟩
theorem distBound_35 {ψ ψ' : BoundedWeight (p := p)} {A : Set ℝ} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - ψ'.1 μ| ≤ ε) (h' : ∀ μ ∈ Ico (1 : ℝ) p, μ ∉ A → ψ.1 μ = ψ'.1 μ) :
    dist ((B.ofWeight ψ).f 0) ((B.ofWeight ψ').f 0) ≤ ε * √(B.m.real A) := by
  have := B.fin
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [(B.distEqSubmodule ψ ψ').1, mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul,
    ← integral_indicator_const _ hA]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((integrable_const _).indicator hA) ?_
  filter_upwards [icoMembership B] with μ hμ
  by_cases hμA : μ ∈ A
  · rw [indicator_of_mem hμA]
    exact sq_le_sq' (abs_le.1 (h μ hμ)).1 (abs_le.1 (h μ hμ)).2
  · simp [indicator_of_notMem hμA, h' μ hμ hμA]

theorem smulLowIdentity {A : Set ℝ} (hA : MeasurableSet A) (c : BoundedWeight (p := p)) :
    radius ((B.ofWeight (normLeBoundedContinuousFunction hA (c.smul p) c)).f 0) ^ 2 + p * radius ((B.ofWeight c).f 0) ^ 2 =
      (p + 1) * pairing (B.ofWeight (normLeBoundedContinuousFunction hA (c.smul p) c)) (B.ofWeight c) := by
  rw [← matrixEqPow, ← matrixEqPow]
  change pairing _ _ + p * pairing _ _ = _
  rw [B.pairing_ofWeight_eq_integral, B.pairing_ofWeight_eq_integral, B.pairing_ofWeight_eq_integral, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (integrableGtGaussianReal B _ _) ((integrableGtGaussianReal B _ _).const_mul _)]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  by_cases h : μ ∈ A
  · simp only [mulMemIcc hA _ _ h, mulIdentity_129]; push_cast; ring
  · simp only [piecewiseEqOfNotMemSmul hA _ _ h]; ring

def linearIndependentInProof (z : OnePoint (ZMod p) → M.F) (c : BoundedWeight (p := p)) : ℝ :=
  ((p + 1) * ∑ s, radius (z s) ^ 2 - matrixInProof_54 z ^ 2) / 2 - p * radius ((B.ofWeight c).f 0) ^ 2
def icoIsAlgClosed (c : BoundedWeight (p := p)) : Prop := ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ = 0 ∨ ∃ n : ℤ, c.1 μ = μ * (p : ℝ) ^ n
variable {B} [IsAlgClosed K] (hM : M.mass = 1) {z : OnePoint (ZMod p) → M.F} (hz : OnePointZModCondition B z) {c : BoundedWeight (p := p)}
  (hc : icoIsAlgClosed c)
include hM hz hc
theorem smulLinearIndependent {A : Set ℝ} (hA : MeasurableSet A) : NumberFieldFinrankCondition_5 B z c (normLeBoundedContinuousFunction hA (c.smul p) c) (linearIndependentInProof B z c) := fun σ => by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (B.ofWeight (normLeBoundedContinuousFunction hA (c.smul p) c)).IsStarExtremal := B.limIcc hM _ fun μ hμ => by
    by_cases h : μ ∈ A
    · rw [mulMemIcc hA _ _ h, mulIdentity_129]
      rcases hc μ hμ with h0 | ⟨n, hn⟩
      · exact .inl (by rw [h0, mul_zero])
      · exact .inr ⟨n + 1, by rw [NNReal.coe_mul, hn, zpow_add_one₀ hp, NNReal.coe_natCast]; ring⟩
    · rw [piecewiseEqOfNotMemSmul hA _ _ h]; exact hc μ hμ
  have h₁ := hz.powLeSum hM σ hu
  have h₂ := smulLowIdentity B hA c
  rw [setoidSmul, linearIndependentInProof]
  linarith

theorem existsIcoLinearIndependent : ∃ D : ℝ, ∀ (n : ℕ) (ψ : BoundedWeight (p := p)),
    (∀ μ ∈ Ico (1 : ℝ) p, (n + 1) * c.1 μ ≤ ψ.1 μ ∧ ψ.1 μ ≤ (n + 1) * (p * c.1 μ)) →
      NumberFieldFinrankCondition_5 B z c ψ ((n + 1) * linearIndependentInProof B z c + D) := by
  obtain ⟨R, hR⟩ := ptsLeEval c
  have hp : (1 : ℝ≥0) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_le
  refine ⟨evalBoundInProof B z c * (p * R * √(B.m.real univ)), fun n => ?_⟩
  induction n with
  | zero =>
    intro ψ hψ
    have h := (smulLinearIndependent hM hz hc MeasurableSet.empty).evalBoundInProof_4 (ψ := ψ)
      (distBound_35 B MeasurableSet.univ (ε := p * R) (by positivity) (fun μ hμ => ?_) fun _ _ h => (h trivial).elim)
    · simpa using h
    · have h₁ : (c.1 μ : ℝ) ≤ ψ.1 μ := by simpa using (hψ μ hμ).1
      have h₂ : ψ.1 μ ≤ p * R := le_trans (by simpa using (hψ μ hμ).2) (mul_le_mul_right (hR μ hμ) _)
      have h₃ : (ψ.1 μ : ℝ) ≤ p * R := by exact_mod_cast h₂
      rw [piecewiseEqOfNotMemSmul _ _ _ (notMem_empty μ),  abs_of_nonneg (by linarith)]
      linarith [(c.1 μ).2]
  | succ n ih =>
    intro ψ hψ
    have hA : MeasurableSet {μ | (n + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ} :=
      measurableSet_le ((c.2.1.const_mul _).add (c.2.1.const_mul _)) ψ.2.1
    have key : ∀ μ ∈ Ico (1 : ℝ) p, (n + 1) * c.1 μ + (normLeBoundedContinuousFunction hA (c.smul p) c).1 μ ≤ ψ.1 μ ∧
        ψ.1 μ ≤ (n + 1) * (p * c.1 μ) + (normLeBoundedContinuousFunction hA (c.smul p) c).1 μ := fun μ hμ => by
      obtain ⟨h₁, h₂⟩ := hψ μ hμ
      push_cast at h₁ h₂
      by_cases h : μ ∈ {μ | (n + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ}
      · rw [mulMemIcc hA _ _ h, mulIdentity_129]
        exact ⟨h, h₂.trans_eq (by ring)⟩
      · rw [piecewiseEqOfNotMemSmul hA _ _ h]
        refine ⟨le_trans (le_of_eq (by ring)) h₁, (not_le.1 h).le.trans ?_⟩
        calc (n + 1) * c.1 μ + p * c.1 μ = n * (1 * c.1 μ) + (p * c.1 μ + c.1 μ) := by ring
          _ ≤ n * (p * c.1 μ) + (p * c.1 μ + c.1 μ) := by gcongr
          _ = _ := by ring
    have h := (ih (ψ.logbPrime (normLeBoundedContinuousFunction hA (c.smul p) c)) fun μ hμ =>
      ⟨le_tsub_of_add_le_right (key μ hμ).1, tsub_le_iff_right.2 (key μ hμ).2⟩).add (smulLinearIndependent hM hz hc hA)
      (icoBoxCondition B (ψ := ψ) fun μ hμ => (tsub_add_cancel_of_le (le_add_self.trans (key μ hμ).1)).symm)
    convert h using 1
    push_cast
    ring

theorem icoLinearIndependent_2 {ψ : BoundedWeight (p := p)} (hψ : ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ ≤ ψ.1 μ ∧ ψ.1 μ ≤ p * c.1 μ) :
    NumberFieldFinrankCondition_5 B z c ψ (linearIndependentInProof B z c) := fun σ => by
  obtain ⟨D, hD⟩ := existsIcoLinearIndependent hM hz hc
  have h : ∀ n : ℕ, setoidSmul z c σ ψ ≤ linearIndependentInProof B z c + D * (1 / (n + 1)) := fun n => by
    have h₁ := hD n (ψ.smul (n + 1)) (fun μ hμ => ⟨by rw [mulIdentity_129]; gcongr; exact (hψ μ hμ).1,
      by rw [mulIdentity_129]; gcongr; exact (hψ μ hμ).2⟩) σ
    rw [setoidSmulIdentity] at h₁
    push_cast at h₁
    have hn : (0 : ℝ) < n + 1 := by positivity
    rw [← sub_le_iff_le_add', mul_one_div, le_div_iff₀ hn]
    linarith
  have lim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ).const_mul D).const_add (linearIndependentInProof B z c)
  rw [mul_zero, add_zero] at lim
  exact ge_of_tendsto' lim h

omit [IsAlgClosed K] hM hz hc in
theorem tendstoReal {matrixInProof_953 : BoundedWeight (p := p)} (h : ∀ᵐ μ ∂B.m, c.1 μ < matrixInProof_953.1 μ ∧ matrixInProof_953.1 μ < p * c.1 μ) :
    Tendsto (fun ε : ℝ => √(B.m.real {μ | (matrixInProof_953.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ matrixInProof_953.1 μ + ε}))
      (𝓝[>] 0) (𝓝 0) := by
  have := B.fin
  have lim := tendsto_measure_biInter_gt (μ := B.m) (a := (0 : ℝ))
    (s := fun ε => {μ | (matrixInProof_953.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ matrixInProof_953.1 μ + ε})
    (fun ε _ => ((measurableSet_le (measurableGtENNReal matrixInProof_953) ((measurableGtENNReal c).add_const _)).union
      (measurableSet_le ((measurableGtENNReal c).const_mul _) ((measurableGtENNReal matrixInProof_953).add_const _))).nullMeasurableSet)
    (fun i j _ hij μ hμ => hμ.imp (fun h => by linarith) fun h => by linarith) ⟨1, one_pos, measure_ne_top _ _⟩
  have null : B.m (⋂ ε > (0 : ℝ), {μ | (matrixInProof_953.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ matrixInProof_953.1 μ + ε}) = 0 := by
    refine measure_mono_null (fun μ hμ => ?_) (ae_iff.1 h)
    intro hμ'
    have h₁ : (c.1 μ : ℝ) < matrixInProof_953.1 μ := hμ'.1
    have h₂ : (matrixInProof_953.1 μ : ℝ) < p * c.1 μ := by exact_mod_cast hμ'.2
    have h₃ := mem_iInter₂.1 hμ (min ((matrixInProof_953.1 μ : ℝ) - c.1 μ) (p * c.1 μ - matrixInProof_953.1 μ) / 2)
      (half_pos (lt_min (by linarith) (by linarith)))
    rcases h₃ with h₃ | h₃
    · linarith [min_le_left ((matrixInProof_953.1 μ : ℝ) - c.1 μ) (p * c.1 μ - matrixInProof_953.1 μ)]
    · linarith [min_le_right ((matrixInProof_953.1 μ : ℝ) - c.1 μ) (p * c.1 μ - matrixInProof_953.1 μ)]
  rw [null] at lim
  simpa [Measure.real] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).sqrt

theorem icoLinearIndependent {matrixInProof_953 : BoundedWeight (p := p)} (h₀ : ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ ≤ matrixInProof_953.1 μ ∧ matrixInProof_953.1 μ ≤ p * c.1 μ)
    (h : ∀ᵐ μ ∂B.m, c.1 μ < matrixInProof_953.1 μ ∧ matrixInProof_953.1 μ < p * c.1 μ) {η : ℝ} (hη : 0 < η) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ ψ : BoundedWeight (p := p), (∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - matrixInProof_953.1 μ| ≤ ε) → NumberFieldFinrankCondition_5 B z c ψ (linearIndependentInProof B z c + η * ε) := by
  have lim := (tendstoReal h).const_mul (evalBoundInProof B z c)
  rw [mul_zero] at lim
  filter_upwards [lim.eventually_le_const hη, self_mem_nhdsWithin] with ε hε hε₀ ψ hψ σ
  have hlo : MeasurableSet {μ | ψ.1 μ ≤ c.1 μ} := measurableSet_le ψ.2.1 c.2.1
  have hhi : MeasurableSet {μ | p * c.1 μ ≤ ψ.1 μ} := measurableSet_le (c.2.1.const_mul _) ψ.2.1
  have hA : MeasurableSet {μ | (matrixInProof_953.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ matrixInProof_953.1 μ + ε} :=
    (measurableSet_le (measurableGtENNReal matrixInProof_953) ((measurableGtENNReal c).add_const _)).union
      (measurableSet_le ((measurableGtENNReal c).const_mul _) ((measurableGtENNReal matrixInProof_953).add_const _))
  set χ := normLeBoundedContinuousFunction hhi (c.smul p) (normLeBoundedContinuousFunction hlo c ψ) with hχ
  have key : ∀ μ ∈ Ico (1 : ℝ) p, (c.1 μ ≤ χ.1 μ ∧ χ.1 μ ≤ p * c.1 μ) ∧ |(ψ.1 μ : ℝ) - χ.1 μ| ≤ ε ∧
      (μ ∉ {μ | (matrixInProof_953.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ matrixInProof_953.1 μ + ε} → ψ.1 μ = χ.1 μ) := fun μ hμ => by
    obtain ⟨h₁, h₂⟩ := h₀ μ hμ
    obtain ⟨h₃, h₄⟩ := abs_le.1 (hψ μ hμ)
    have h₁' : (c.1 μ : ℝ) ≤ matrixInProof_953.1 μ := h₁
    have h₂' : (matrixInProof_953.1 μ : ℝ) ≤ p * c.1 μ := by exact_mod_cast h₂
    by_cases hh : μ ∈ {μ | p * c.1 μ ≤ ψ.1 μ}
    · have hh' : (p * c.1 μ : ℝ) ≤ ψ.1 μ := by exact_mod_cast hh
      rw [hχ, mulMemIcc hhi _ _ hh, mulIdentity_129]
      refine ⟨⟨h₁.trans h₂, le_rfl⟩, ?_, fun hn => (hn (.inr (by linarith))).elim⟩
      push_cast
      exact abs_le.2 ⟨by linarith [mem_Ioi.1 hε₀], by linarith⟩
    · rw [hχ, piecewiseEqOfNotMemSmul hhi _ _ hh]
      by_cases hl : μ ∈ {μ | ψ.1 μ ≤ c.1 μ}
      · have hl' : (ψ.1 μ : ℝ) ≤ c.1 μ := hl
        rw [mulMemIcc hlo _ _ hl]
        exact ⟨⟨le_rfl, h₁.trans h₂⟩, abs_le.2 ⟨by linarith, by linarith [mem_Ioi.1 hε₀]⟩,
          fun hn => (hn (.inl (by linarith))).elim⟩
      · rw [piecewiseEqOfNotMemSmul hlo _ _ hl]
        exact ⟨⟨(not_le.1 hl).le, (not_le.1 hh).le⟩, by simpa using (mem_Ioi.1 hε₀).le, fun _ => rfl⟩
  have h₁ := (icoLinearIndependent_2 hM hz hc fun μ hμ => (key μ hμ).1).evalBoundInProof_4
    (distBound_35 B hA (mem_Ioi.1 hε₀).le (fun μ hμ => (key μ hμ).2.1) fun μ hμ => (key μ hμ).2.2) σ
  linarith [mul_le_mul_of_nonneg_right hε (mem_Ioi.1 hε₀).le]

end ArithmeticProofFramework.ResidueGeometry.PerfectRingOnePointTheory
