module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.PowEqMeasure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.IntegrableSqMeasureTheory
open RealValuedLattice L2Filtration
variable {L : Type*} [CompleteRankLattice L]

theorem ioiNonneg (x y : L2Filtration L) : 0 ≤ l2Dist x y := Real.sqrt_nonneg _

theorem supIdentityIff_3 {x y : L2Filtration L} {r : ℝ} (h : ∀ a, x.step a ≤ y.step (a - r)) : integratedRelativeRank x y r = 0 := by
  simp only [integratedRelativeRank, fun a => relEqZero (h a), integral_zero]

theorem valueEqZero_312 (x : L2Filtration L) : l2Dist x x = 0 := by
  have zero : ∫ r in Ioi (0:ℝ), integratedRelativeRank x x r = 0 := setIntegral_eq_zero_of_forall_eq_zero fun r hr =>
    supIdentityIff_3 fun a => x.anti (sub_le_self a (le_of_lt hr))
  simpa [zero] using powEqIoi x x

theorem addBound_146 (x y z : L2Filtration L) (r r' : ℝ) : integratedRelativeRank x z (r + r') ≤ integratedRelativeRank x y r + integratedRelativeRank y z r' := by
  have shift : integratedRelativeRank y z r' = ∫ a, rel (y.step (a - r)) (z.step (a - r - r')) :=
    (integral_sub_right_eq_self (fun a => rel (y.step a) (z.step (a - r'))) r).symm
  have int : Integrable fun a => rel (y.step (a - r)) (z.step (a - r - r')) :=
    (integrableGtRel y z r').comp_sub_right r
  rw [shift, integratedRelativeRank, integratedRelativeRank, ← integral_add (integrableGtRel x y r) int]
  refine integral_mono (integrableGtRel x z _) ((integrableGtRel x y r).add int) fun a => ?_
  simp only [sub_add_eq_sub_sub]
  exact relBound_2 _ _ _

theorem ioiBound_3 (x y z : L2Filtration L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    ∫ r in Ioi (0:ℝ), integratedRelativeRank x z r ≤ s⁻¹ * (∫ r in Ioi (0:ℝ), integratedRelativeRank x y r) + t⁻¹ * ∫ r in Ioi (0:ℝ), integratedRelativeRank y z r := by
  have int : ∀ (x y : L2Filtration L) {s : ℝ}, 0 < s → IntegrableOn (fun r => integratedRelativeRank x y (s * r)) (Ioi 0) := fun x y s hs =>
    (integrableOn_Ioi_comp_mul_left_iff (integratedRelativeRank x y) 0 hs).2 (by simpa using integrableOnIoi x y)
  have scale : ∀ (x y : L2Filtration L) {s : ℝ}, 0 < s →
      s⁻¹ * ∫ r in Ioi (0:ℝ), integratedRelativeRank x y r = ∫ r in Ioi (0:ℝ), integratedRelativeRank x y (s * r) := fun x y s hs => by
    rw [integral_comp_mul_left_Ioi (integratedRelativeRank x y) 0 hs, mul_zero, smul_eq_mul]
  rw [scale x y hs, scale y z ht, ← integral_add (int x y hs) (int y z ht)]
  refine integral_mono (integrableOnIoi x z) ((int x y hs).add (int y z ht)) fun r => ?_
  have := addBound_146 x y z (s * r) (t * r)
  rwa [← add_mul, h, one_mul] at this

theorem ioiBound_8 (x y z : L2Filtration L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    l2Dist x z ^ 2 ≤ s⁻¹ * l2Dist x y ^ 2 + t⁻¹ * l2Dist y z ^ 2 := by
  have h₁ := ioiBound_3 x y z hs ht h
  have h₂ := ioiBound_3 z y x ht hs (by linarith)
  simp only [powEqIoi]
  linarith

theorem addBound_142 (x y z : L2Filtration L) : l2Dist x z ≤ l2Dist x y + l2Dist y z := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨a, ha⟩ : ∃ a, a = l2Dist x y + ε / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = l2Dist y z + ε / 2 := ⟨_, rfl⟩
  have a₀ : 0 < a := by linarith [ioiNonneg x y]
  have b₀ : 0 < b := by linarith [ioiNonneg y z]
  have le : l2Dist x z ^ 2 ≤ (a + b) ^ 2 :=
    calc l2Dist x z ^ 2 ≤ (a / (a + b))⁻¹ * l2Dist x y ^ 2 + (b / (a + b))⁻¹ * l2Dist y z ^ 2 :=
          ioiBound_8 x y z (by positivity) (by positivity) (by field_simp)
      _ ≤ (a / (a + b))⁻¹ * a ^ 2 + (b / (a + b))⁻¹ * b ^ 2 := by
          gcongr <;> first | exact ioiNonneg _ _ | linarith
      _ = (a + b) ^ 2 := by field_simp
  linarith [abs_le_of_sq_le_sq' le (by positivity)]

theorem measurableGtStep_2 (x y : L2Filtration L) : Measurable fun a => rankDistance (x.step a) (y.step a) := by
  simpa only [relIdentity_2, sub_zero] using (measurableGtRel x y 0).fun_add (measurableGtRel y x 0)

theorem eNNRealIdentity_11 (x y : L2Filtration L) :
    ∫⁻ a, ENNReal.ofReal (rankDistance (x.step a) (y.step a)) = ∫⁻ p, ENNReal.ofReal |p.1 - p.2| ∂jointRankMeasure x y := by
  have h₁ := eNNRealIdentity_7 x y 0
  have h₂ := eNNRealIdentity_7 y x 0
  have m₁ := measurableGtRel x y 0
  rw [measureIdentity_8 x y, lintegral_map (by fun_prop) measurable_swap] at h₂
  simp only [sub_zero, Prod.fst_swap, Prod.snd_swap] at h₁ h₂ m₁
  simp only [relIdentity_2, fun a b => ENNReal.ofReal_add (relNonneg (L := L) a b) (relNonneg b a)]
  rw [lintegral_add_left m₁.ennreal_ofReal, h₁, h₂, ← lintegral_add_left (by fun_prop)]
  refine lintegral_congr fun p => ?_
  rcases le_total p.1 p.2 with h | h
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), zero_add, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), add_zero, abs_of_nonneg (sub_nonneg.2 h)]

theorem integrableGtStep_9 (x y : L2Filtration L) : Integrable fun a => rankDistance (x.step a) (y.step a) := by
  have int : Integrable fun a => rel (x.step a) (y.step (a - 0)) + rel (y.step a) (x.step (a - 0)) :=
    (integrableGtRel x y 0).add (integrableGtRel y x 0)
  simpa only [relIdentity_2, sub_zero] using int

theorem stepEqMeasure (x y : L2Filtration L) : ∫ a, rankDistance (x.step a) (y.step a) = ∫ p, |p.1 - p.2| ∂jointRankMeasure x y := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun a => valueNonneg_8 _ _) (integrableGtStep_9 x y).1,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun a => abs_nonneg _) (by fun_prop), eNNRealIdentity_11]

theorem integralLeReal_3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : MemLp f 2 μ) : (∫ ω, f ω ∂μ) ^ 2 ≤ μ.real univ * ∫ ω, f ω ^ 2 ∂μ := by
  have int := hf.integrable one_le_two
  have distBound_4 : ∀ t : ℝ, 0 ≤ μ.real univ * (t * t) + (-2 * ∫ ω, f ω ∂μ) * t + ∫ ω, f ω ^ 2 ∂μ := fun t => by
    have expand : ∫ ω, (t * t + (-2 * t) * f ω + f ω ^ 2) ∂μ =
        μ.real univ * (t * t) + (-2 * t) * (∫ ω, f ω ∂μ) + ∫ ω, f ω ^ 2 ∂μ := by
      have lin : Integrable (fun ω => t * t + (-2 * t) * f ω) μ := (integrable_const _).add (int.const_mul _)
      rw [integral_add lin hf.integrable_sq,
        integral_add (integrable_const _) (int.const_mul _), integral_const, integral_const_mul, smul_eq_mul]
    have nonneg : 0 ≤ ∫ ω, (t * t + (-2 * t) * f ω + f ω ^ 2) ∂μ :=
      integral_nonneg fun ω => by dsimp only [Pi.zero_apply]; nlinarith [sq_nonneg (t - f ω)]
    linarith
  have := discrim_le_zero distBound_4
  rw [discrim] at this
  linarith

theorem integrableLeDist (x y : L2Filtration L) : ∫ a, rankDistance (x.step a) (y.step a) ≤ √(totalRank L) * l2Dist x y := by
  have cs := integralLeReal_3 (show MemLp (fun p : ℝ × ℝ => |p.1 - p.2|) 2 (jointRankMeasure x y) from (memLpGtMeasure_3 x y).abs)
  simp only [sq_abs, ← powEqMeasure, measureIdentity_5] at cs
  rw [stepEqMeasure]
  refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (Real.sqrt_nonneg _) (ioiNonneg x y))).2
  rwa [mul_pow, Real.sq_sqrt CompleteRankLattice.ordNonneg]

theorem xEqY_36 {x y : L2Filtration L} (h : l2Dist x y = 0) : x = y := by
  have zero : ∫ a, rankDistance (x.step a) (y.step a) = 0 :=
    le_antisymm (by simpa [h] using integrableLeDist x y) (integral_nonneg fun a => valueNonneg_8 _ _)
  rw [integral_eq_zero_iff_of_nonneg (fun a => valueNonneg_8 _ _) (integrableGtStep_9 x y)] at zero
  exact xEqY_3 (Measure.dense_of_ae zero) fun a ha => aEqB_5 ha

end ArithmeticProofFramework.IntegrableSqMeasureTheory
