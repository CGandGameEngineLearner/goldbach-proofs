module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.SpectralRepresentation
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.Isomorphic

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.IsFiniteMeasureLogbTheory
open BoundedWeight
variable {p : ℕ} [Fact p.Prime] {s t μ : ℝ}

theorem pStrictBound : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
omit [Fact p.Prime] in
theorem logbPrimeEqZero (μ : ℝ) : logbPrime_2 p 0 μ = 0 := ite_eq_left rfl
omit [Fact p.Prime] in
theorem logbPrimeEqLogb (ht : 0 < t) (μ : ℝ) : logbPrime_2 p t μ = μ * (p : ℝ) ^ ⌈Real.logb p (t / μ)⌉ := ite_eq_right ht.ne'
theorem tLeLogbPrime (ht : 0 < t) (hμ : 0 < μ) : t ≤ logbPrime_2 p t μ ∧ logbPrime_2 p t μ < p * t :=
  logbPrimeEqLogb (p := p) ht μ ▸ RpowLtRpowOfExponentLtRpowLogbTheory.zModIff pStrictBound ht hμ
theorem logbPrimeEqPow (ht : 0 < t) (hμ : 0 < μ) {n : ℤ} (h₁ : t ≤ μ * (p : ℝ) ^ n) (h₂ : μ * (p : ℝ) ^ n < p * t) :
    logbPrime_2 p t μ = μ * (p : ℝ) ^ n := by
  rw [logbPrimeEqLogb ht, RpowLtRpowOfExponentLtRpowLogbTheory.isomorphicImpl pStrictBound hμ (RpowLtRpowOfExponentLtRpowLogbTheory.zModIff pStrictBound ht hμ) ⟨h₁, h₂⟩]
theorem logbPrimeIdentity (ht : 0 < t) (h₁ : t ≤ μ) (h₂ : μ < p * t) : logbPrime_2 p t μ = μ := by
  simpa using logbPrimeEqPow (p := p) ht (ht.trans_le h₁) (n := 0) (by simpa) (by simpa)
theorem logbPrimeIdentity_2 (hμ : 0 < μ) (ht : 0 ≤ t) : logbPrime_2 p t (p * μ) = logbPrime_2 p t μ := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [logbPrimeEqZero, logbPrimeEqZero]
  have hp : (0 : ℝ) < p := one_pos.trans pStrictBound
  have e : ∀ n : ℤ, p * μ * (p : ℝ) ^ (n - 1) = μ * (p : ℝ) ^ n := fun n => by
    rw [zpow_sub_one₀ hp.ne']; field_simp
  have h := RpowLtRpowOfExponentLtRpowLogbTheory.zModIff (pStrictBound (p := p)) ht hμ
  rw [logbPrimeEqLogb ht μ, ← e]
  exact logbPrimeEqPow ht (mul_pos hp hμ) (e _ ▸ h.1) (e _ ▸ h.2)
theorem logbPrimeIdentity_7 (ht : 0 < t) (hμ : 0 < μ) (h : logbPrime_2 p t μ ≠ t) :
    ∀ᶠ s in 𝓝 t, logbPrime_2 p s μ = logbPrime_2 p t μ := by
  have hw := tLeLogbPrime (p := p) ht hμ
  have h₂ : ∀ᶠ s in 𝓝 t, logbPrime_2 p t μ < p * s :=
    (continuous_const.mul continuous_id).continuousAt.eventually (lt_mem_nhds hw.2)
  filter_upwards [lt_mem_nhds ht, gt_mem_nhds (lt_of_le_of_ne hw.1 h.symm), h₂] with s hs h₁ h₂
  rw [logbPrimeEqLogb ht] at h₁ h₂ ⊢
  exact logbPrimeEqPow hs hμ h₁.le h₂
omit [Fact p.Prime] in
theorem measurableGtLogbPrime {f : ℝ → ℝ} (hf : Measurable f) : Measurable fun μ => logbPrime_2 p (f μ) μ := by
  refine Measurable.ite (hf (measurableSet_singleton 0)) measurable_const (measurable_id.mul ?_)
  exact (measurable_of_countable fun n : ℤ => (p : ℝ) ^ n).comp (((hf.div measurable_id).log.div_const _).ceil)

def stepBoundOnePoint (p : ℕ) (t μ : ℝ) : ℝ := |(p + 1) * t / 2 - logbPrime_2 p t μ|
omit [Fact p.Prime] in
theorem valueNonneg_252 : 0 ≤ stepBoundOnePoint p t μ := abs_nonneg _
omit [Fact p.Prime] in
theorem powEqLogbPrime : stepBoundOnePoint p t μ ^ 2 = ((p + 1) * t / 2 - logbPrime_2 p t μ) ^ 2 := sq_abs _
theorem mulBoundInProof_175 (ht : 0 ≤ t) (hμ : 0 < μ) : stepBoundOnePoint p t μ ≤ (p - 1) * t / 2 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [stepBoundOnePoint, logbPrimeEqZero]
  have hw := tLeLogbPrime (p := p) ht hμ
  exact abs_le.2 ⟨by linarith [hw.2], by linarith [hw.1]⟩
theorem addBound_411 (ht : 0 ≤ t) (hμ : 0 < μ) : stepBoundOnePoint p t μ ≤ (p + 1) / 2 * t :=
  (mulBoundInProof_175 ht hμ).trans (by linarith)
theorem powBoundInProof_731 (ht : 0 ≤ t) (hμ : 0 < μ) (n : ℤ) : stepBoundOnePoint p t μ ≤ |(p + 1) * t / 2 - μ * (p : ℝ) ^ n| := by
  rcases ht.eq_or_lt with rfl | ht'
  · exact ((addBound_411 le_rfl hμ).trans_eq (mul_zero _)).trans (abs_nonneg _)
  have h := mulBoundInProof_175 (p := p) ht hμ
  rcases lt_or_ge (μ * (p : ℝ) ^ n) t with h₁ | h₁
  · exact h.trans (le_abs.2 (.inl (by linarith)))
  rcases lt_or_ge (μ * (p : ℝ) ^ n) (p * t) with h₂ | h₂
  · rw [stepBoundOnePoint, logbPrimeEqPow ht' hμ h₁ h₂]
  · exact h.trans (le_abs.2 (.inr (by linarith)))
theorem addBound_355 (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    stepBoundOnePoint p t μ ≤ stepBoundOnePoint p s μ + (p + 1) / 2 * |t - s| := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [sub_zero, abs_of_nonneg ht]
    linarith [addBound_411 (p := p) ht hμ, valueNonneg_252 (p := p) (t := 0) (μ := μ)]
  refine (powBoundInProof_731 ht hμ ⌈Real.logb p (s / μ)⌉).trans ?_
  rw [← logbPrimeEqLogb hs, stepBoundOnePoint, ← abs_of_pos (show (0 : ℝ) < (p + 1) / 2 by positivity), ← abs_mul]
  refine le_of_eq_of_le ?_ (abs_add_le _ _)
  congr 1
  ring
theorem addBoundAbsSubComm (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |stepBoundOnePoint p t μ - stepBoundOnePoint p s μ| ≤ (p + 1) / 2 * |t - s| := by
  have h₁ := addBound_355 (p := p) hs ht hμ
  have h₂ := addBound_355 (p := p) ht hs hμ
  rw [abs_sub_comm s t] at h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem addBoundSqSubSq (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |stepBoundOnePoint p t μ ^ 2 - stepBoundOnePoint p s μ ^ 2| ≤ ((p + 1) / 2) ^ 2 * ((t + s) * |t - s|) := by
  have h : stepBoundOnePoint p t μ + stepBoundOnePoint p s μ ≤ (p + 1) / 2 * (t + s) := by
    linarith [addBound_411 (p := p) ht hμ, addBound_411 (p := p) hs hμ]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg valueNonneg_252 valueNonneg_252)]
  refine (mul_le_mul h (addBoundAbsSubComm hs ht hμ) (abs_nonneg _) (by positivity)).trans_eq ?_
  ring
omit [Fact p.Prime] in
theorem mulIdentity_557 (hμ : 0 < μ) : stepBoundOnePoint p t μ = μ * stepBoundOnePoint p (t / μ) 1 := by
  have h : logbPrime_2 p t μ = μ * logbPrime_2 p (t / μ) 1 := by
    simp only [logbPrime_2, div_eq_zero_iff, hμ.ne', or_false, div_one, one_mul]
    split_ifs <;> simp
  rw [stepBoundOnePoint, stepBoundOnePoint, h, ← abs_of_pos hμ, ← abs_mul, abs_of_pos hμ]
  congr 1
  field_simp
theorem continuousOnIoi (ht : 0 ≤ t) : ContinuousOn (stepBoundOnePoint p t) (Ioi 0) := by
  have h : ContinuousOn (fun s => stepBoundOnePoint p s 1) (Ici 0) :=
    (LipschitzOnWith.of_dist_le_mul (K := (p + 1) / 2) fun x hx y hy => by
      simpa [Real.dist_eq] using addBoundAbsSubComm (p := p) hy hx one_pos).continuousOn
  refine ContinuousOn.congr (continuousOn_id.mul (h.comp (f := fun μ => t / μ) ?_ ?_)) fun μ hμ => mulIdentity_557 hμ
  · exact continuousOn_const.div continuousOn_id fun μ hμ => ne_of_gt hμ
  · exact fun μ hμ => div_nonneg ht (le_of_lt hμ)

section Integral
variable {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Ico 1 (p : ℝ))ᶜ = 0)
omit [Fact p.Prime] [IsFiniteMeasure m] in
theorem primeMeasurable (γ : BoundedWeight (p := p)) : γ.measureLogbPrime m = ∫ μ, 2 * stepBoundOnePoint p (γ.1 μ) μ ^ 2 ∂m := by
  simp only [measureLogbPrime, powEqLogbPrime]
include h
omit [Fact p.Prime] in
theorem integrableInProof_3 {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ μ ∈ Ico (1 : ℝ) p, |f μ| ≤ C) :
    Integrable f m :=
  .of_bound hf.aestronglyMeasurable C ((show ∀ᵐ μ ∂m, μ ∈ Ico (1 : ℝ) p from h).mono hC)
theorem integrableMeasurable (γ : BoundedWeight (p := p)) : Integrable (fun μ => 2 * stepBoundOnePoint p (γ.1 μ) μ ^ 2) m := by
  obtain ⟨C, hC⟩ := γ.2.2
  have hγ : Measurable fun μ => (γ.1 μ : ℝ) := γ.2.1.coe_nnreal_real
  refine (integrableInProof_3 h ?_ (((p + 1) / 2 * C) ^ 2) fun μ hμ => ?_).const_mul 2
  · exact (((hγ.const_mul _).div_const 2).sub (measurableGtLogbPrime hγ)).abs.pow_const 2
  · have hle : (γ.1 μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ valueNonneg_252 ((addBound_411 (γ.1 μ).2 (one_pos.trans_le hμ.1)).trans ?_) 2
    exact mul_le_mul_of_nonneg_left hle (by positivity)
end Integral

end ArithmeticProofFramework.ResidueGeometry.IsFiniteMeasureLogbTheory
