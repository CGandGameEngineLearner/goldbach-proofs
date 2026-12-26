import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09SkyEnergyRawV :
    (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [S.Basic] (p : Conjectures.Bsd.LowerWaveFV1.Packet) (t : ℝ), Conjectures.Bsd.LowerWaveFV1.Sky.energy S p t = S.price (t + Conjectures.Bsd.LowerWaveFV1.Packet.mass p) (Conjectures.Bsd.LowerWaveFV1.Packet.profile G p) - t * Conjectures.Bsd.LowerWaveFV1.Packet.comass p ∧ (0 < t → (a : ℝ) * ‖Conjectures.Bsd.LowerWaveFV1.Packet.q p‖ ^ 2 ≤ Conjectures.Bsd.LowerWaveFV1.Sky.energy S p t ∧ Conjectures.Bsd.LowerWaveFV1.Sky.energy S p t ≤ (a : ℝ) * ‖Conjectures.Bsd.LowerWaveFV1.Packet.q p‖ ^ 2 + S.C * Conjectures.Bsd.LowerWaveFV1.Packet.δ p ^ 2) ∧ ∀ {ι : Type} [Fintype ι] (E : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G) (w : ι → ℝ) (B : Conjectures.Bsd.LowerWaveFV1.Edges ι Conjectures.Bsd.LowerWaveFV1.Packet) (k : ι → ℝ), Conjectures.Bsd.LowerWaveFV1.Sky.raw S E w = S.vol E (w - Conjectures.Bsd.LowerWaveFV1.ProfileEdges.cost E) ∧ Conjectures.Bsd.LowerWaveFV1.Sky.v S B k = S.vol (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.ofPackets B G) k ∧ 0 ≤ Conjectures.Bsd.LowerWaveFV1.Sky.v S B k ∧ Conjectures.Bsd.LowerWaveFV1.Sky.raw S (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G) w = ∏ i, max (w i) 0 ∧ Conjectures.Bsd.LowerWaveFV1.Sky.v S (Conjectures.Bsd.LowerWaveFV1.Edges.zeroEdge : Conjectures.Bsd.LowerWaveFV1.Edges ι Conjectures.Bsd.LowerWaveFV1.Packet) k = ∏ i, max (k i) 0) := by
  intro G a S _ p t
  refine ⟨rfl, ?_, ?_⟩
  · intro ht
    have h := Sky.Basic.energy_est (S := S) p ht
    simp only [Set.mem_Icc] at h
    constructor <;> linarith [h.1, h.2]
  · intro ι _ E w B k
    have hcost : ProfileEdges.cost
        (ProfileEdges.zeroEdge : ProfileEdges ι G) = 0 := by
      funext i
      show (∑ᶠ j : ι, ((ProfileEdges.zeroEdge : ProfileEdges ι G).toFun j i).mass) = 0
      have hm0 : ∀ j : ι,
          ((ProfileEdges.zeroEdge : ProfileEdges ι G).toFun j i).mass = 0 := by
        intro j
        show (0 : Conjectures.Bsd.SeedC08.Profile G).mass = 0
        unfold Conjectures.Bsd.SeedC08.Profile.mass
        simp
      simp only [hm0, finsum_zero]
    have hof : ProfileEdges.ofPackets
        (Edges.zeroEdge : Edges ι Packet) G
        = ProfileEdges.zeroEdge := by
      have hext : ∀ {α : Type} {X Y : ProfileEdges α G},
          (∀ a b, X a b = Y a b) → X = Y := by
        intro α X Y h
        obtain ⟨x, hx⟩ := X
        obtain ⟨y, hy⟩ := Y
        simp only [ProfileEdges.mk.injEq]
        funext a b
        exact h a b
      apply hext
      intro i j
      show Packet.profile G ((Edges.zeroEdge : Edges ι Packet) i j) = 0
      rw [show (Edges.zeroEdge : Edges ι Packet) i j = 0 from rfl]
      have hprof_zero : Packet.profile G (0 : Packet) = 0 := by
        simp [Packet.profile, Packet.fold]
      exact hprof_zero
    refine ⟨rfl, rfl, Sky.Basic.nonneg (S := S) _ _, ?_, ?_⟩
    · rw [Sky.raw, hcost, sub_zero]
      exact Sky.Basic.zero (S := S) w
    · rw [Sky.v, hof]
      exact Sky.Basic.zero (S := S) k
