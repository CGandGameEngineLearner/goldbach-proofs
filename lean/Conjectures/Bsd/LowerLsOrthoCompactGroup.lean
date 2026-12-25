import Mathlib
import Conjectures.Bsd.ClosureLowerSeedBridgeV1

noncomputable section
open Set Topology

namespace Farm10Ortho

open Conjectures.Bsd.LowerSeedBridgeV1.Core

private lemma ortho_inj {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Function.Injective (orthoOp (V := V)) := by
  intro g h e
  apply LinearIsometryEquiv.ext
  intro x
  exact DFunLike.congr_fun e x

private lemma ortho_closed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] :
    IsClosed (Set.range (orthoOp (V := V))) := by
  have hrange : Set.range (orthoOp (V := V)) = {f : V →L[ℝ] V | ∀ x, ‖f x‖ = ‖x‖} := by
    ext f
    constructor
    · rintro ⟨g, rfl⟩ x
      exact g.norm_map x
    · intro hf
      exact ⟨(show V →ₗᵢ[ℝ] V from ⟨f.toLinearMap, hf⟩).toLinearIsometryEquiv rfl, rfl⟩
  rw [hrange]
  have hset : {f : V →L[ℝ] V | ∀ x, ‖f x‖ = ‖x‖} =
      ⋂ x : V, {f : V →L[ℝ] V | ‖f x‖ = ‖x‖} := by
    ext f; simp
  rw [hset]
  exact isClosed_iInter fun x =>
    isClosed_eq (continuous_id.clm_apply continuous_const).norm continuous_const

private lemma ortho_compact {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] :
    IsCompact (Set.range (orthoOp (V := V))) := by
  have hclosed := ortho_closed (V := V)
  haveI : ProperSpace (V →L[ℝ] V) := FiniteDimensional.proper ℝ (V →L[ℝ] V)
  have hbound : Set.range (orthoOp (V := V)) ⊆ Metric.closedBall (0 : V →L[ℝ] V) 1 := by
    rintro _ ⟨g, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖(g.toLinearIsometry.toContinuousLinearMap : V →L[ℝ] V)‖ ≤ 1
    exact g.toLinearIsometry.norm_toContinuousLinearMap_le
  exact (isCompact_closedBall (0 : V →L[ℝ] V) 1).of_isClosed_subset hclosed hbound

private lemma closed_graph_continuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] (f : X → Y) (h : IsClosed {p : X × Y | p.2 = f p.1}) :
    Continuous f := by
  rw [continuous_iff_isClosed]
  intro s hs
  have k := isClosedMap_fst_of_compactSpace _ (h.inter (hs.preimage continuous_snd))
  convert k using 1
  ext x
  simp

end Farm10Ortho

open Conjectures.Bsd.LowerSeedBridgeV1.Core in
theorem Conjectures.Bsd.LowerLsOrthoCompactGroup :
    (Conjectures.Bsd.LowerSeedBridgeV1.Core.LsOrthoCompactGroup) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V _ _
    exact Farm10Ortho.ortho_inj (V := V)
  · intro V _ _ _
    exact Farm10Ortho.ortho_closed (V := V)
  · intro V _ _ _
    exact Farm10Ortho.ortho_compact (V := V)
  · intro X Y _ _ _ f h
    exact Farm10Ortho.closed_graph_continuous f h
