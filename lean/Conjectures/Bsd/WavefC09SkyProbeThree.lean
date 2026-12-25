import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09SkyProbeThree :
    (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [S.Laws], (∀ {ι : Type} [Fintype ι] (B' : Conjectures.Bsd.LowerWaveFV1.Edges ι Conjectures.Bsd.LowerWaveFV1.Packet) (k : ι → ℝ) (p q : ι → Conjectures.Bsd.LowerWaveFV1.Packet) {s t : ℝ}, 0 ≤ s → 0 ≤ t → (t + ∑ i, (q i).mass) * S.v (B'.aug p) (Conjectures.Bsd.LowerWaveFV1.vaug k s) + (s + ∑ i, (p i).mass) * S.v (B'.aug q) (Conjectures.Bsd.LowerWaveFV1.vaug k t) ≤ S.v ((B'.aug p).aug (Conjectures.Bsd.LowerWaveFV1.vaug q 0)) (Conjectures.Bsd.LowerWaveFV1.vaug (Conjectures.Bsd.LowerWaveFV1.vaug k s) t) + (s + ∑ i, (p i).mass) * (t + ∑ i, (q i).mass) * S.v B' k ∧ (s + ∑ i, (p i).mass) * S.v (B'.aug q) (Conjectures.Bsd.LowerWaveFV1.vaug k t) + (t + ∑ i, (q i).mass) * S.v (B'.aug p) (Conjectures.Bsd.LowerWaveFV1.vaug k s) ≤ S.v ((B'.aug q).aug (Conjectures.Bsd.LowerWaveFV1.vaug p 0)) (Conjectures.Bsd.LowerWaveFV1.vaug (Conjectures.Bsd.LowerWaveFV1.vaug k t) s) + (t + ∑ i, (q i).mass) * (s + ∑ i, (p i).mass) * S.v B' k ∧ 0 ≤ S.v ((B'.aug p).aug (Conjectures.Bsd.LowerWaveFV1.vaug q 0)) (Conjectures.Bsd.LowerWaveFV1.vaug (Conjectures.Bsd.LowerWaveFV1.vaug k s) t)) ∧ (∀ {ι : Type} [Finite ι] (B' : Conjectures.Bsd.LowerWaveFV1.Edges ι Conjectures.Bsd.LowerWaveFV1.Packet) (k : ι → ℝ) (hk : ∀ i, 0 < k i) (x y : ι) (hne : x ≠ y) (hcover : ∀ i, i = x ∨ i = y) (p : ι → Conjectures.Bsd.LowerWaveFV1.Packet) {s T : ℝ}, 0 ≤ s → 0 < T → S.v (B'.aug p) (Conjectures.Bsd.LowerWaveFV1.vaug (k + Conjectures.Bsd.LowerWaveFV1.atOne x s) T) - S.v (B'.aug p) (Conjectures.Bsd.LowerWaveFV1.vaug k T) ≤ (S.v B' ((k + fun i => (p i).comass) + Conjectures.Bsd.LowerWaveFV1.atOne x s) - S.v B' (k + fun i => (p i).comass)) * S.v ((B'.erase x).aug (Conjectures.Bsd.LowerWaveFV1.verase p x)) (Conjectures.Bsd.LowerWaveFV1.vaug (Conjectures.Bsd.LowerWaveFV1.verase (k + fun i => (B' x i).mass) x) T) / k y)) := by
  intro G a S _
  refine ⟨?_, ?_⟩
  · intro ι _ B' k p q s t hs ht
    have h1 := Sky.Laws.probeDouble (S := S) B' k p q hs ht
    have h2 := Sky.Laws.probeDouble (S := S) B' k q p ht hs
    dsimp only at h1 h2
    exact ⟨by linarith [h1], by linarith [h2], Sky.Basic.nonneg _ _⟩
  · intro ι _ B' k hk x y hne hcover p s T hs hT
    have h := Sky.Laws.three (S := S) B' k hk x y hne hcover p hs hT
    dsimp only at h
    rw [le_div_iff₀ (hk y), mul_comm]
    exact h
