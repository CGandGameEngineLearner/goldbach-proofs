
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.FourierBase
import Mathlib.Topology.LocallyConstant.Basic


/-!
# From residue representatives to normalized Haar measure

The scalar volume normalization needed for the product measure follows from a
single residue partition. The proof runs in both directions through all integer radii.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace LanglandsAutomorphic.GodementJacquetCS.MatrixFourier

structure Uniformizer (F : Type*) [NontriviallyNormedField F] where
  q : ℕ
  q_gt : 1 < q
  π : F
  norm_π : ‖π‖ = (q : ℝ)⁻¹
  discrete : ∀ a : F, a ≠ 0 → ∃ k : ℤ, ‖a‖ = ‖π‖ ^ k
  rep : Fin q → F
  integral : ∀ i, ‖rep i‖ ≤ 1
  residues : ∀ a : F, ‖a‖ ≤ 1 → ∃! i, ‖a - rep i‖ ≤ ‖π‖

namespace Uniformizer
variable {F : Type*} [NontriviallyNormedField F] (U : Uniformizer F)

theorem norm_pos : 0 < ‖U.π‖ := by
  rw [U.norm_π]
  exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.zero_lt_one.trans U.q_gt))

theorem norm_lt : ‖U.π‖ < 1 := by
  rw [U.norm_π]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast U.q_gt)

theorem min_radius {a : F} (ha : 1 < ‖a‖) : ‖U.π⁻¹‖ ≤ ‖a‖ := by
  obtain ⟨k, hk⟩ := U.discrete a (norm_pos_iff.mp (zero_lt_one.trans ha))
  have h : k < 0 := by
    by_contra! hk'
    have he := (zpow_right_strictAnti₀ U.norm_pos U.norm_lt).antitone hk'
    exact ha.not_ge (by simpa [hk] using he)
  rw [hk, norm_inv, ← zpow_neg_one]
  exact (zpow_right_strictAnti₀ U.norm_pos U.norm_lt).antitone (by omega)

def disc (k : ℤ) : Set F := Metric.closedBall 0 (‖U.π‖ ^ k)

def part (k : ℤ) (i : Fin U.q) : Set F :=
  (fun x => x + -(U.π ^ k * U.rep i)) ⁻¹' U.disc (k + 1)

theorem mem_disc (k : ℤ) (x : F) : x ∈ U.disc k ↔ ‖x / U.π ^ k‖ ≤ 1 := by
  simp only [disc, Metric.mem_closedBall, dist_zero_right, norm_div, norm_zpow,
    div_le_iff₀ (zpow_pos U.norm_pos k), one_mul]

theorem mem_part (k : ℤ) (i : Fin U.q) (x : F) :
    x ∈ U.part k i ↔ ‖x / U.π ^ k - U.rep i‖ ≤ ‖U.π‖ := by
  have h : U.π ^ k ≠ 0 := zpow_ne_zero _ (norm_pos_iff.mp U.norm_pos)
  rw [show x / U.π ^ k - U.rep i = (x - U.π ^ k * U.rep i) / U.π ^ k by
    rw [sub_div, mul_div_cancel_left₀ _ h]]
  simp only [part, disc, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, norm_div,
    norm_zpow, div_le_iff₀ (zpow_pos U.norm_pos k), sub_eq_add_neg,
    zpow_add₀ U.norm_pos.ne', zpow_one, mul_comm ‖U.π‖]

variable [IsUltrametricDist F]

theorem part_subset (k : ℤ) (i : Fin U.q) : U.part k i ⊆ U.disc k := by
  intro x hx
  rw [U.mem_part] at hx
  rw [U.mem_disc]
  simpa using (IsUltrametricDist.norm_add_le_max (x / U.π ^ k - U.rep i) (U.rep i)).trans
    (max_le (hx.trans U.norm_lt.le) (U.integral _))

theorem partition (k : ℤ) : (⋃ i, U.part k i) = U.disc k := by
  apply Set.Subset.antisymm (Set.iUnion_subset (U.part_subset k))
  intro x hx
  obtain ⟨i, hi, _⟩ := U.residues _ ((U.mem_disc k x).mp hx)
  exact Set.mem_iUnion.mpr ⟨i, (U.mem_part k i x).mpr hi⟩

theorem disjoint (k : ℤ) : Pairwise (Function.onFun Disjoint (U.part k)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  have h := U.residues _ ((U.mem_disc k x).mp (U.part_subset k i hi))
  exact hij (h.unique ((U.mem_part k i x).mp hi) ((U.mem_part k j x).mp hj))

variable [ProperSpace F] [MeasurableSpace F] [BorelSpace F]

def ringDisc (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F] :
    TopologicalSpace.PositiveCompacts F :=
  ⟨⟨Metric.closedBall 0 1, isCompact_closedBall _ _⟩, by
    change (interior (Metric.closedBall (0 : F) 1)).Nonempty
    rw [(IsUltrametricDist.isOpen_closedBall _ one_ne_zero).interior_eq]
    exact ⟨0, by simp⟩⟩

theorem haar_step (μ : Measure F) [μ.IsAddHaarMeasure] (k : ℤ) :
    μ.real (U.disc k) = U.q * μ.real (U.disc (k + 1)) := by
  have h i : μ (U.part k i) = μ (U.disc (k + 1)) := measure_preimage_add_right _ _ _
  rw [← U.partition, measureReal_iUnion_fintype (U.disjoint k) _ _]
  · simp only [Measure.real, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · intro i
    exact measurableSet_closedBall.preimage (measurable_id.add_const _)
  · intro i
    rw [h]
    exact (isCompact_closedBall _ _).measure_lt_top.ne

theorem haar_disc (k : ℤ) :
    (Measure.addHaarMeasure (ringDisc F)).real (U.disc k) = ‖U.π‖ ^ k := by
  let μ := Measure.addHaarMeasure (ringDisc F)
  change μ.real _ = _
  induction k using Int.induction_on with
  | zero =>
    have h : μ (U.disc 0) = 1 := by
      rw [disc, zpow_zero]
      exact Measure.addHaarMeasure_self
    rw [Measure.real, h, ENNReal.toReal_one, zpow_zero]
  | succ i ih =>
    have hq : (U.q : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_one.trans U.q_gt).ne'
    rw [zpow_add₀ U.norm_pos.ne', zpow_one, ← ih, U.haar_step μ i, U.norm_π]
    rw [mul_right_comm, mul_inv_cancel₀ hq, one_mul]
  | pred i ih =>
    rw [U.haar_step μ (-↑i - 1), sub_add_cancel, ih, zpow_sub₀ U.norm_pos.ne', zpow_one,
      U.norm_π, div_inv_eq_mul, mul_comm]

include U in
theorem haar_ball (a : F) (h : a ≠ 0) :
    (Measure.addHaarMeasure (ringDisc F)) (Metric.closedBall 0 ‖a‖) = ENNReal.ofReal ‖a‖ := by
  obtain ⟨k, hk⟩ := U.discrete a h
  rw [hk]
  change (Measure.addHaarMeasure (ringDisc F)) (U.disc k) = _
  exact (ENNReal.ofReal_toReal (isCompact_closedBall _ _).measure_lt_top.ne).symm.trans
    (congrArg ENNReal.ofReal (U.haar_disc k))

def data (n : ℕ) (χ : F → ℂ) (hadd : ∀ a b, χ (a + b) = χ a * χ b)
    (hnorm : ∀ a, ‖χ a‖ = 1) (ht : ∀ a, ‖a‖ ≤ 1 → χ a = 1)
    (hd : ∃ b, ‖b‖ ≤ 1 ∧ χ (b * U.π⁻¹) ≠ 1) :
    Data F n where
  q := U.q
  q_gt := U.q_gt
  π := U.π
  norm_π := U.norm_π
  ψ := χ
  add := hadd
  norm_ψ := hnorm
  cont := by
    apply IsLocallyConstant.continuous
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun a => ?_
    filter_upwards [Metric.ball_mem_nhds a zero_lt_one] with b hb
    have ht' := ht (b - a) (by simpa [dist_eq_norm] using (Metric.mem_ball.mp hb).le)
    simpa [ht'] using hadd (b - a) a
  trivial := ht
  detects := by
    intro a ha
    have h := zero_lt_one.trans ha
    obtain ⟨b, hb, hd⟩ := hd
    refine ⟨(b * U.π⁻¹) / a, ?_, by rwa [div_mul_cancel₀ _ (norm_pos_iff.mp h)]⟩
    rw [norm_div, div_le_iff₀ h, one_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans (U.min_radius ha)
  ν := Measure.addHaarMeasure (ringDisc F)
  haar := inferInstance
  ball := U.haar_ball

end Uniformizer
end LanglandsAutomorphic.GodementJacquetCS.MatrixFourier
