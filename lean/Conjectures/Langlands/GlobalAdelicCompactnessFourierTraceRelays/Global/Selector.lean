import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

namespace LanglandsBCKit.GlobalInterfaces

/-! A Borel section for an open continuous surjection with Polish
source and Hausdorff target. Successive dense points track the fiber
at geometric distances. This also works for nondiscrete subgroups. -/

noncomputable section
namespace LanglandsBCGlobal.Automorphic

open Topology TopologicalSpace Filter Metric MeasureTheory

variable {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y]
  [MeasurableSpace Y] [OpensMeasurableSpace Y]

theorem selector {p : X → Y} (hc : Continuous p) (ho : IsOpenMap p)
    (hs : Function.Surjective p) :
    ∃ s : Y → X, Measurable s ∧ Function.RightInverse s p := by
  classical
  let _ := upgradeIsCompletelyMetrizable X
  let r : ℕ → ℝ := fun n => (1/2:ℝ)^n
  have hr (n : ℕ) : 0 < r n := pow_pos (by norm_num) _
  let Stage (n : ℕ) := {v : Y → X // Measurable v ∧ ∀ y, y ∈ p '' ball (v y) (r n)}
  let d := denseSeq X
  have near (x : X) (n : ℕ) := denseRange_iff.mp (denseRange_denseSeq X) x _ (hr n)
  have start : Nonempty (Stage 0) := by
    have h (y : Y) : ∃ i, y ∈ p '' ball (d i) (r 0) := by
      obtain ⟨x,rfl⟩ := hs y
      obtain ⟨i, hi⟩ := near x 0
      exact ⟨i, x, hi, rfl⟩
    exact ⟨⟨fun y => d (Nat.find (h y)),
      (measurable_of_countable d).comp (measurable_find h
        (fun i => (ho _ isOpen_ball).measurableSet)), fun y => Nat.find_spec (h y)⟩⟩
  have step (n : ℕ) (v : Stage n) :
      ∃ w : Stage (n+1), ∀ y, dist (v.val y) (w.val y) ≤ 2 * r n := by
    have h (y : Y) : ∃ i, y ∈ p '' ball (d i) (r (n+1)) ∧
        dist (v.val y) (d i) < 2 * r n := by
      obtain ⟨x,hx,e⟩ := v.property.2 y
      obtain ⟨i, hi⟩ := near x (n+1)
      refine ⟨i, ⟨x,hi,e⟩, ?_⟩
      rw [mem_ball, dist_comm] at hx
      have he : r (n+1) = r n * (1/2) := pow_succ _ _
      exact lt_of_le_of_lt (dist_triangle _ x _) (by dsimp only [d]; linarith [hr n])
    exact ⟨⟨fun y => d (Nat.find (h y)),
      (measurable_of_countable d).comp (measurable_find h fun i =>
        (ho _ isOpen_ball).measurableSet.inter
          (measurableSet_lt (v.property.1.dist measurable_const) measurable_const)),
      fun y => (Nat.find_spec (h y)).1⟩, fun y => (Nat.find_spec (h y)).2.le⟩
  let a : (n : ℕ) → Stage n :=
    Nat.rec (motive := Stage) (Classical.choice start) fun n v => (step n v).choose
  have converges (y : Y) : ∃ x, Tendsto (fun n => (a n).val y) atTop (𝓝 x) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1/2) 2 (by norm_num)
      (fun n => (step n (a n)).choose_spec y))
  choose s h using converges
  refine ⟨s, measurable_of_tendsto_metrizable (fun n => (a n).property.1)
    (tendsto_pi_nhds.mpr h), ?_⟩
  intro y
  choose u hu he using fun n => (a n).property.2 y
  have ht : Tendsto u atTop (𝓝 (s y)) := (h y).congr_dist
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
      (fun _ => dist_nonneg) (fun n => by rw [dist_comm]; exact (mem_ball.mp (hu n)).le))
  exact tendsto_nhds_unique (hc.continuousAt.tendsto.comp ht)
    (tendsto_const_nhds.congr (fun n => (he n).symm))

end LanglandsBCGlobal.Automorphic
end

end LanglandsBCKit.GlobalInterfaces
