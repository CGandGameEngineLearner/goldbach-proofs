import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Tiling
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Model
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Rescale
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# The sample space and the four patterns used by the field argument

This file specializes the geometric reduction to the exact probability
space. It also identifies the separation test used in the continuum
construction with a sufficient condition for the graph argument, whose
test sets can be noncompact.
-/

open Set Metric MeasureTheory

namespace Peres

noncomputable section

def LongCrossingData.sampleEvent (d : LongCrossingData) : Set Sample :=
  {z | d.Occurs (trace z.1) (trace z.2)}

set_option maxHeartbeats 1200000 in
theorem LongCrossingData.isClosed_sampleEvent (d : LongCrossingData) :
    IsClosed d.sampleEvent := by
  let f := fun (z : Sample) (t : Icc (0 : ℝ) 1) => position z.1 t
  let g := fun (z : Sample) (t : Icc (0 : ℝ) 1) => position z.2 t
  have hf : Continuous (Function.uncurry f) := by
    unfold Function.uncurry f position
    fun_prop
  have hg : Continuous (Function.uncurry g) := by
    unfold Function.uncurry g position
    fun_prop
  unfold sampleEvent
  simp_rw [trace_range]
  exact d.isClosed_occurs_inter_range hf hg

theorem pos_event_iff_long_crossing (P : Measure PathR) :
    0 < pairLaw P event ↔
      ∃ d : LongCrossingData, d.Valid ∧ 0 < pairLaw P d.sampleEvent :=
  measure_hasContinuum_pos_iff_exists_long_crossing (pairLaw P)
    (fun z => trace z.1) (fun z => trace z.2)
    (fun z => compact_trace z.1) (fun z => compact_trace z.2)

theorem zero_of_long_crossings
    (h : ∀ (P : Measure PathR), BrownianLaw P →
      ∀ d : LongCrossingData, d.Valid → pairLaw P d.sampleEvent = 0) : ZeroProbability := by
  intro P hp
  by_contra hne
  obtain ⟨d, hd, hpos⟩ := (pos_event_iff_long_crossing P).mp (pos_iff_ne_zero.mpr hne)
  exact hpos.ne' (h P hp d hd)

end

/-- To test separation by a closed set, compact connected tests suffice.
If a connected test missed the obstacle, its two points could be joined by
a path in one open connected component of the complement. -/
theorem separates_iff_compact_tests {F I O : Set ℂ} (hf : IsClosed F) :
    Frame.Separates F I O ↔
      ∀ C : Set ℂ, IsCompact C → IsPreconnected C → (C ∩ I).Nonempty →
        (C ∩ O).Nonempty → (F ∩ C).Nonempty := by
  constructor
  · intro h C _ hc hi ho
    rw [inter_comm]
    exact h C hc hi ho
  · rintro h U hu ⟨x, hx, hxi⟩ ⟨y, hy, hyo⟩
    by_contra hn
    have hs : U ⊆ Fᶜ := fun z hz hzF => hn ⟨z, hz, hzF⟩
    have hpath : IsPathConnected (connectedComponentIn Fᶜ x) :=
      hf.isOpen_compl.connectedComponentIn.isConnected_iff_isPathConnected.mp
        (isConnected_connectedComponentIn_iff.mpr (hs hx))
    obtain ⟨γ, hγ⟩ := hpath.joinedIn x (mem_connectedComponentIn (hs hx)) y
      (hu.subset_connectedComponentIn hx hs hy)
    obtain ⟨_, hz, t, rfl⟩ := h (range γ) (isCompact_range γ.continuous)
      (isPreconnected_range γ.continuous) ⟨x, ⟨0, γ.source⟩, hxi⟩ ⟨y, ⟨1, γ.target⟩, hyo⟩
    exact connectedComponentIn_subset Fᶜ x (hγ t) hz

theorem IsFrame.mem_roundBand {F : Set ℂ} {o : ℂ} {a b : ℝ}
    (h : IsFrame (fun z => dist z o) a b F) : F ∈ roundBand o a b := by
  refine ⟨h.1, h.2.1, ?_, (separates_iff_compact_tests h.1.isClosed).mpr ?_⟩
  · intro z hz
    have he := h.2.2.1 hz
    exact ⟨mem_closedBall.mpr he.2, fun h' => (mem_ball.mp h').not_ge he.1⟩
  · rintro C hk hc ⟨x, hx, hxa⟩ ⟨y, hy, hyb⟩
    have hy' : b < dist y o := lt_of_not_ge (fun h => hyb (mem_closedBall.mpr h))
    exact h.2.2.2 C ⟨hk, hc, ⟨x, hx, (mem_ball.mp hxa).le⟩, y, hy, hy'.le⟩

theorem HasFrame.witnessed_roundBand {S : Set ℂ} {o : ℂ} {a b : ℝ}
    (h : HasFrame (fun z => dist z o) a b S) : witnessed (roundBand o a b) S := by
  obtain ⟨F, hF, hf⟩ := h
  exact ⟨F, hf.mem_roundBand, hF⟩

theorem mem_central_iff_strip {C : Set ℂ} :
    C ∈ central ↔ StripCrossing false (-1) 1 (-(1/8)) (1/8) C := by
  constructor
  · rintro ⟨hk, hc, h, he, hf⟩
    exact ⟨hk, hc, fun z hz => abs_le.mp (h z hz).1, fun z hz => abs_le.mp (h z hz).2, he, hf⟩
  · intro h
    exact ⟨h.compact, h.connected, fun z hz => ⟨abs_le.mpr (h.along z hz),
      abs_le.mpr (h.across z hz)⟩, h.start, h.finish⟩

theorem witnessed_central_iff_strip {S : Set ℂ} :
    witnessed central S ↔ HasStrip false (-1) 1 (-(1/8)) (1/8) S :=
  ⟨fun ⟨C, hc, hs⟩ => ⟨C, hs, mem_central_iff_strip.mp hc⟩,
   fun ⟨C, hs, hc⟩ => ⟨C, mem_central_iff_strip.mpr hc, hs⟩⟩

namespace LongCrossingData.Valid

variable {d : LongCrossingData} (hd : d.Valid) {ε : ℝ}
include hd

theorem canTile_central (hε : 0 < ε) :
    CanTile d.rect d.source (ball 0 4) ε (witnessed central) := by
  apply CanTile.mono (P := HasStrip false (-1) 1 (-(1/8)) (1/8))
    _ (fun _ => witnessed_central_iff_strip.mpr)
  apply hd.canTile_strip isOpen_ball hε (by norm_num) (by norm_num)
  intro z hx hy
  have hx' : |z.re| ≤ 1 := abs_le.mpr hx
  have hy' : |z.im| ≤ 1/8 := abs_le.mpr hy
  rw [mem_ball, dist_zero_right]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans_lt (by linarith)

theorem canTile_innerBand (hε : 0 < ε) :
    CanTile d.rect d.source (ball 0 4) ε (witnessed innerBand) := by
  apply CanTile.mono (P := HasFrame (fun z => dist z (-1)) (1/2) (3/4))
    _ (fun _ => HasFrame.witnessed_roundBand)
  apply hd.canTile_round_frame isOpen_ball hε (-1) (by norm_num) (by norm_num)
  intro z _ hz
  have h : dist (-1 : ℂ) 0 = 1 := by simp
  exact mem_ball.mpr ((dist_triangle z (-1) 0).trans_lt (by linarith))

theorem canTile_outerBand (hε : 0 < ε) :
    CanTile d.rect d.source (ball 0 4) ε (witnessed outerBand) := by
  apply CanTile.mono (P := HasFrame (fun z => dist z 0) (5/2) 3)
    _ (fun _ => HasFrame.witnessed_roundBand)
  apply hd.canTile_round_frame isOpen_ball hε 0 (by norm_num) (by norm_num)
  exact fun _ _ hz => mem_ball.mpr (hz.trans (by norm_num))

theorem canTile_localBand (hε : 0 < ε) :
    CanTile d.rect d.source (ball 0 4 \ closedBall 0 1) ε (witnessed localBand) := by
  apply CanTile.mono (P := HasFrame (fun z => dist z 0) 2 3)
    _ (fun _ => HasFrame.witnessed_roundBand)
  apply hd.canTile_round_frame (isOpen_ball.sdiff isClosed_closedBall) hε 0
    (by norm_num) (by norm_num)
  intro z h₁ h₂
  exact ⟨mem_ball.mpr (h₂.trans (by norm_num)),
    fun h => (mem_closedBall.mp h).not_gt ((by norm_num : (1 : ℝ) < 2).trans h₁)⟩

end LongCrossingData.Valid

end Peres
