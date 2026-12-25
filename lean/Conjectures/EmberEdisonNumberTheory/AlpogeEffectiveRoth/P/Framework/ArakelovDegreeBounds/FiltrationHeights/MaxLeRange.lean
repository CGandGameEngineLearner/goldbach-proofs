module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace CastRingHomSeparableCondition

section Lattice
variable {L : Type} [CompleteRankLattice L] {δ : ℝ}

def inlBoundNatAbs_2 (hδ : 0 < δ) (w : L2Filtration L) : L2Filtration L := ((1 / 2 : ℝ≥0) • w).discretize δ 0 hδ
def natAbsInlBound_2 (hδ : 0 < δ) (w : L2Filtration L) : L2Filtration L := (((1 / 2 : ℝ≥0) • w).shift (δ / 2)).discretize δ 0 hδ

theorem stepIdentity_65 (hδ : 0 < δ) (w : L2Filtration L) (a : ℝ) :
    (inlBoundNatAbs_2 hδ w).step a = w.step ((2 * ⌈a / δ⌉ : ℤ) * δ) := by
  rw [inlBoundNatAbs_2, L2Filtration.inlBoundEqStep, L2Filtration.stepBoundInProof (by norm_num), sub_zero]
  congr 1; push_cast; ring

theorem stepIdentity_77 (hδ : 0 < δ) (w : L2Filtration L) (a : ℝ) :
    (natAbsInlBound_2 hδ w).step a = w.step ((2 * ⌈a / δ⌉ - 1 : ℤ) * δ) := by
  rw [natAbsInlBound_2, L2Filtration.inlBoundEqStep, L2Filtration.natAbsEqStep, L2Filtration.stepBoundInProof (by norm_num), sub_zero]
  congr 1; push_cast; ring

theorem mulEqI (hδ : 0 < δ) (i : ℤ) : ⌈(i * δ) / δ⌉ = i := by
  rw [mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast]

theorem mulCommEqTopIff (hδ : 0 < δ) {r : ℕ} {w y : L2Filtration L} (hw : StepLogCondition w δ (r * δ + r * δ)) {j : ℤ} (h₀ : 0 ≤ j)
    (h₁ : j ≤ 1) (hy : ∀ a, y.step a = w.step ((2 * ⌈a / δ⌉ - j : ℤ) * δ)) : StepLogCondition y δ (r * δ) := by
  have j₀ : (0 : ℝ) ≤ j := by exact_mod_cast h₀
  have j₁ : (j : ℝ) ≤ 1 := by exact_mod_cast h₁
  refine ⟨fun a => by rw [hy, hy, mul_comm δ, mulEqI hδ], ?_, fun a ha => ?_⟩
  · rw [hy, show -(r * δ) = ((-r : ℤ) : ℝ) * δ by push_cast; ring, mulEqI hδ, eq_top_iff, ← hw.2.1]
    refine w.anti ?_
    push_cast
    nlinarith
  · have lt : (r : ℤ) < ⌈a / δ⌉ := Int.lt_ceil.2 (by rw [lt_div_iff₀ hδ]; exact_mod_cast ha)
    have le : (r : ℝ) + 1 ≤ ⌈a / δ⌉ := by exact_mod_cast lt
    rw [hy]
    refine hw.2.2 _ ?_
    push_cast
    nlinarith

theorem leRflZeroLeOne (hδ : 0 < δ) {r : ℕ} {w : L2Filtration L} (hw : StepLogCondition w δ (r * δ + r * δ)) :
    StepLogCondition (inlBoundNatAbs_2 hδ w) δ (r * δ) :=
  mulCommEqTopIff hδ hw le_rfl zero_le_one fun a => by rw [stepIdentity_65, sub_zero]

theorem zeroLeOneLeRfl_2 (hδ : 0 < δ) {r : ℕ} {w : L2Filtration L} (hw : StepLogCondition w δ (r * δ + r * δ)) :
    StepLogCondition (natAbsInlBound_2 hδ w) δ (r * δ) :=
  mulCommEqTopIff hδ hw zero_le_one le_rfl (stepIdentity_77 hδ w)

theorem iocIdentity_12 (f : ℤ → ℝ) (r : ℕ) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (2 * i) + ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (2 * i - 1) =
      ∑ i ∈ Finset.Ioc (-((2 * r : ℕ) : ℤ)) (2 * r : ℕ), f i := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc (-((2 * r : ℕ) : ℤ)) (2 * r : ℕ)) (fun i => i % 2 = 0)]
  congr 1
  · refine Finset.sum_bij' (fun i _ => 2 * i) (fun i _ => i / 2) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
      simp only [Finset.mem_filter, Finset.mem_Ioc] <;> omega
  · refine Finset.sum_bij' (fun i _ => 2 * i - 1) (fun i _ => (i + 1) / 2) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
      simp only [Finset.mem_filter, Finset.mem_Ioc] <;> omega

theorem stepIdentity_83 (hδ : 0 < δ) {r : ℕ} {w : L2Filtration L} (hw : StepLogCondition w δ (r * δ + r * δ)) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    (∫ a, χ ((inlBoundNatAbs_2 hδ w).step a)) + ∫ a, χ ((natAbsInlBound_2 hδ w).step a) = ∫ a, χ (w.step a) := by
  rw [(leRflZeroLeOne hδ hw).stepEqIoc hδ χ h₀ h₁ le_rfl, (zeroLeOneLeRfl_2 hδ hw).stepEqIoc hδ χ h₀ h₁ le_rfl,
    hw.stepEqIoc hδ χ h₀ h₁ (r := 2 * r) (by push_cast; linarith), ← mul_add,
    ← iocIdentity_12 (fun i => χ (w.step (i * δ))) r]
  simp only [stepIdentity_65, stepIdentity_77, mulEqI hδ]

theorem midIdentity_16 (y z : L2Filtration L) : (1 / 2 : ℝ≥0) • (y ⊞₂ z) = mid y z := by
  rw [box, smul_smul, one_div, inv_mul_cancel₀ two_ne_zero, one_smul]

variable (hm : totalRank L = 1)
include hm

theorem inlBoundLeAdd (hδ : 0 < δ) (x : L2Filtration L) : radius (x.discretize δ 0 hδ).shiftByNegFirstMoment ≤ radius x.shiftByNegFirstMoment + δ := by
  have isOpenMemTarget := (L2Filtration.distBound_2 hm _ _).trans (L2Filtration.distLeMul (θ := 0) hδ x)
  rw [hm, Real.sqrt_one, mul_one, dist_comm] at isOpenMemTarget
  linarith [dist_triangle (x.discretize δ 0 hδ).shiftByNegFirstMoment x.shiftByNegFirstMoment 0, show radius x.shiftByNegFirstMoment = dist x.shiftByNegFirstMoment 0 from rfl,
    show radius (x.discretize δ 0 hδ).shiftByNegFirstMoment = dist (x.discretize δ 0 hδ).shiftByNegFirstMoment 0 from rfl]

theorem rBound_7 {y : L2Filtration L} {R : ℝ} (hR : 0 ≤ R) (hy : StepLogCondition y δ R) : radius y.shiftByNegFirstMoment ≤ R := by
  have := L2Filtration.powBoundInProof_60 hy.2.1 hy.2.2
  rw [hm, mul_one] at this
  exact (L2Filtration.rBound_2 hm y).trans (abs_le_of_sq_le_sq' this hR).2

theorem powLeDist_8 {y z u : L2Filtration L} {R : ℝ} (hδ : 0 < δ) (hR : δ ≤ R) (hy : StepLogCondition y δ R) (hz : StepLogCondition z δ R)
    (hu : radius u.shiftByNegFirstMoment ≤ radius (mid y z).shiftByNegFirstMoment + δ) :
    radius u.shiftByNegFirstMoment ^ 2 ≤ (radius y.shiftByNegFirstMoment ^ 2 + radius z.shiftByNegFirstMoment ^ 2) / 2 - dist y.shiftByNegFirstMoment z.shiftByNegFirstMoment ^ 2 / 4 + 3 * R * δ := by
  have intermediateFieldFrame : 0 ≤ R := hδ.le.trans hR
  have cn := L2Filtration.midLeDist hm y z
  have ry := pow_le_pow_left₀ (valueNonneg _) (rBound_7 hm intermediateFieldFrame hy) 2
  have algebraMapEqSingle := pow_le_pow_left₀ (valueNonneg _) (rBound_7 hm intermediateFieldFrame hz) 2
  have zMod_10 : radius (mid y z).shiftByNegFirstMoment ≤ R :=
    (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (dist y.shiftByNegFirstMoment z.shiftByNegFirstMoment)]) intermediateFieldFrame).2
  have := pow_le_pow_left₀ (valueNonneg _) hu 2
  nlinarith

theorem midBound_3 (hδ : 0 < δ) (y z : L2Filtration L) : radius (inlBoundNatAbs_2 hδ (y ⊞₂ z)).shiftByNegFirstMoment ≤ radius (mid y z).shiftByNegFirstMoment + δ := by
  rw [inlBoundNatAbs_2, midIdentity_16]; exact inlBoundLeAdd hm hδ _

theorem midBound_4 (hδ : 0 < δ) (y z : L2Filtration L) : radius (natAbsInlBound_2 hδ (y ⊞₂ z)).shiftByNegFirstMoment ≤ radius (mid y z).shiftByNegFirstMoment + δ := by
  rw [natAbsInlBound_2, midIdentity_16, ← L2Filtration.natAbsIdentity_6 hm (mid y z) (δ / 2)]; exact inlBoundLeAdd hm hδ _
end Lattice

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (ν : A.CharZeroInjectiveCondition)

def TendstoFinsetSumCondition (A : ArithmeticGaussianGeometry) (δ R : ℝ) : Set A.M.F := {y | A.IsFiniteStepGenerated y ∧ StepLogCondition y δ R}

def maxLeRange (Λ : ℝ) (y : A.M.F) : ℝ := -d.suppLog ν y - Λ / 2 * radius y.shiftByNegFirstMoment ^ 2

theorem matrixIdentity_7 (A : ArithmeticGaussianGeometry) : totalRank (A.M.Sub Unit) = 1 := A.mass

theorem submoduleSmul {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (submoduleInProof_37 : A.IsFiniteStepGenerated w) : A.IsFiniteStepGenerated (inlBoundNatAbs_2 hδ w) :=
  (submoduleInProof_37.smul _).inlBound 0 hδ

theorem submoduleSmul_2 {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (submoduleInProof_37 : A.IsFiniteStepGenerated w) : A.IsFiniteStepGenerated (natAbsInlBound_2 hδ w) :=
  ((submoduleInProof_37.smul _).natAbsInProof _).inlBound 0 hδ

theorem addIdentity_603 {δ : ℝ} (hδ : 0 < δ) {r : ℕ} {w : A.M.F} (submoduleInProof_37 : A.IsFiniteStepGenerated w) (hw : StepLogCondition w δ (r * δ + r * δ)) :
    d.suppLog ν (inlBoundNatAbs_2 hδ w) + d.suppLog ν (natAbsInlBound_2 hδ w) = d.suppLog ν w := by
  rw [d.stepIdentity_41 ν submoduleInProof_37, d.stepIdentity_41 ν (submoduleSmul hδ submoduleInProof_37), d.stepIdentity_41 ν (submoduleSmul_2 hδ submoduleInProof_37),
    ← stepIdentity_83 hδ hw (d.degSupp ν) (d.subEqZero_9 ν) (d.subEqZero_11 ν), neg_add]

theorem distBound_152 {C δ Λ : ℝ} (hC : d.LogPrimesLogCondition C) (hδ : 0 < δ) (hΛ : 0 ≤ Λ) {r : ℕ} (hr : δ ≤ r * δ)
    {y z : A.M.F} (hy : y ∈ TendstoFinsetSumCondition A δ (r * δ)) (hz : z ∈ TendstoFinsetSumCondition A δ (r * δ)) :
    ∃ u ∈ TendstoFinsetSumCondition A δ (r * δ), (maxLeRange d ν Λ y + maxLeRange d ν Λ z) / 2 + Λ * dist y.shiftByNegFirstMoment z.shiftByNegFirstMoment ^ 2 / 8 -
      (C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ) ≤ maxLeRange d ν Λ u := by
  have submoduleInProof_37 := hy.1.box hz.1
  have hw := StepLogCondition.box hδ hy.2 hz.2
  have box := d.logBound_30 ν hC hδ hr hy.1 hz.1 hy.2 hz.2
  have sumIdentity_11 := addIdentity_603 d ν hδ submoduleInProof_37 hw
  have even := mul_le_mul_of_nonneg_left
    (powLeDist_8 (matrixIdentity_7 A) hδ hr hy.2 hz.2 (midBound_3 (matrixIdentity_7 A) hδ y z)) hΛ
  have odd := mul_le_mul_of_nonneg_left
    (powLeDist_8 (matrixIdentity_7 A) hδ hr hy.2 hz.2 (midBound_4 (matrixIdentity_7 A) hδ y z)) hΛ
  rcases le_total (d.suppLog ν (inlBoundNatAbs_2 hδ (y ⊞₂ z))) (d.suppLog ν (natAbsInlBound_2 hδ (y ⊞₂ z))) with le | le
  · refine ⟨_, ⟨submoduleSmul hδ submoduleInProof_37, leRflZeroLeOne hδ hw⟩, ?_⟩
    simp only [maxLeRange]
    linarith
  · refine ⟨_, ⟨submoduleSmul_2 hδ submoduleInProof_37, zeroLeOneLeRfl_2 hδ hw⟩, ?_⟩
    simp only [maxLeRange]
    linarith

end CastRingHomSeparableCondition
end ArithmeticProofFramework
