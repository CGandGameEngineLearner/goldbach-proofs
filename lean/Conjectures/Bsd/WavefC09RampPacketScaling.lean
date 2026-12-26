import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09RampPacketScaling :
    (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {tr : Nat.Primes → ℤ} {a : ℕ} (hR : Conjectures.Bsd.LowerWaveFV1.RampLaw tr a) (p : Nat.Primes) (h : Conjectures.Bsd.LowerWaveFV1.Price G) (c : Conjectures.Bsd.LowerWaveFV1.Charge G) {Bv : Conjectures.Bsd.SeedC07.EvalBase} (R : Conjectures.Bsd.SeedC07.Rotation Bv G), 0 < a ∧ |(tr p : ℝ)| ≤ 2 * Real.sqrt p.val ∧ (tr p : ℝ) ≤ 2 * Real.sqrt p.val ∧ -(2 * Real.sqrt p.val) ≤ (tr p : ℝ) ∧ (Conjectures.Bsd.LowerWaveFV1.PacketBound a h → ∃ C : ℝ, 0 ≤ C ∧ ∀ (pk : Conjectures.Bsd.LowerWaveFV1.Packet) (t : ℝ), 0 < t → h (t + Conjectures.Bsd.LowerWaveFV1.Packet.mass pk) (Conjectures.Bsd.LowerWaveFV1.Packet.profile G pk) ≠ ⊥ ∧ h (t + Conjectures.Bsd.LowerWaveFV1.Packet.mass pk) (Conjectures.Bsd.LowerWaveFV1.Packet.profile G pk) ≠ ⊤ ∧ (a : ℝ) * ‖Conjectures.Bsd.LowerWaveFV1.Packet.q pk‖ ^ 2 ≤ (h (t + Conjectures.Bsd.LowerWaveFV1.Packet.mass pk) (Conjectures.Bsd.LowerWaveFV1.Packet.profile G pk)).toReal - t * Conjectures.Bsd.LowerWaveFV1.Packet.comass pk ∧ (h (t + Conjectures.Bsd.LowerWaveFV1.Packet.mass pk) (Conjectures.Bsd.LowerWaveFV1.Packet.profile G pk)).toReal - t * Conjectures.Bsd.LowerWaveFV1.Packet.comass pk ≤ (a : ℝ) * ‖Conjectures.Bsd.LowerWaveFV1.Packet.q pk‖ ^ 2 + C * Conjectures.Bsd.LowerWaveFV1.Packet.δ pk ^ 2) ∧ (Conjectures.Bsd.LowerWaveFV1.ScalingLaw h → (∀ (P : Conjectures.Bsd.SeedC08.Profile G), Conjectures.Bsd.SeedC08.Profile.Lsc P → ∀ w : ℝ, Conjectures.Bsd.SeedC08.Profile.mass P < w → (((w - Conjectures.Bsd.SeedC08.Profile.mass P) * Conjectures.Bsd.SeedC08.Profile.comass P : ℝ) : EReal) ≤ h w P) ∧ ∀ (P : Conjectures.Bsd.SeedC08.Profile G), Conjectures.Bsd.SeedC08.Profile.Lsc P → ∀ w : ℝ, Conjectures.Bsd.SeedC08.Profile.mass P < w → ∀ r : ℝ, 0 < r → h (r * w) (Conjectures.Bsd.SeedC08.Profile.scale P r) = ((r ^ 2 : ℝ) : EReal) * h w P) ∧ (Conjectures.Bsd.LowerWaveFV1.CollisionLaw R h c → (∀ w : ℝ, 0 < w → h w 0 = 0) ∧ (∀ (A : Conjectures.Bsd.SeedC04.Box) (P Q : Conjectures.Bsd.SeedC08.Profile G), c A (P ⊔ Q) + c A (P ⊓ Q) ≤ c A P + c A Q) ∧ ∀ A : Conjectures.Bsd.SeedC04.Box, c A A.profile ≠ ⊤)) := by
  intro G tr a hR p h c Bv R
  have hsqrt : 0 ≤ 2 * Real.sqrt p.val := by positivity
  refine ⟨hR.order_pos, hR.hasse p, le_trans (le_abs_self _) (hR.hasse p),
    ?_, ?_, ?_, ?_⟩
  · have := neg_abs_le (tr p : ℝ)
    linarith [hR.hasse p]
  · intro hB
    obtain ⟨C, hC, hbound⟩ := hB
    refine ⟨C, hC, ?_⟩
    intro pk t ht
    obtain ⟨hne1, hne2, hmem⟩ := hbound pk ht
    simp only [Set.mem_Icc] at hmem
    refine ⟨hne1, hne2, by linarith [hmem.1], by linarith [hmem.2]⟩
  · intro hS
    exact ⟨fun P hP w hw => hS.lower hP hw,
      fun P hP w hw r hr => hS.scale hP hw hr⟩
  · intro hC
    exact ⟨fun w hw => hC.zero hw, fun A P Q => hC.lattice A P Q,
      fun A => hC.box A⟩
