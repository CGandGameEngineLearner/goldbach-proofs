import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09SkyLawsConsequences : (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [S.Laws], (∀ {ι : Type} [Fintype ι] (B' : Conjectures.Bsd.LowerWaveFV1.Edges ι Conjectures.Bsd.LowerWaveFV1.Packet) (k : ι → ℝ), 0 ≤ S.v B' k) ∧ (∀ (p : Conjectures.Bsd.LowerWaveFV1.Packet) {t : ℝ}, 0 < t → (a : ℝ) * ‖p.q‖ ^ 2 ≤ S.energy p t ∧ S.energy p t ≤ (a : ℝ) * ‖p.q‖ ^ 2 + S.C * p.δ ^ 2) ∧ (∀ {ι : Type} [Finite ι] (B' : Conjectures.Bsd.LowerWaveFV1.Edges ι Conjectures.Bsd.LowerWaveFV1.Packet) (k : ι → ℝ) {x y : ι} (hne : x ≠ y) (hy : 0 < k y) (p : Conjectures.Bsd.LowerWaveFV1.Packet) {t : ℝ} (ht : 0 < t), S.v B' (k - Conjectures.Bsd.LowerWaveFV1.atOne x (S.energy p t / t)) * (k y + t) ≤ S.v (B'.addEdge (Conjectures.Bsd.LowerWaveFV1.Edges.single x y p)) (k + Conjectures.Bsd.LowerWaveFV1.atOne y t) * k y) ∧ (∀ {ι : Type} [Fintype ι] (B' : Conjectures.Bsd.LowerWaveFV1.Edges ι Conjectures.Bsd.LowerWaveFV1.Packet) (k : ι → ℝ) (p : ι → Conjectures.Bsd.LowerWaveFV1.Packet) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t), (t + ∑ i, (p i).mass) * S.v (B'.aug p) (Conjectures.Bsd.LowerWaveFV1.vaug k s) + (s + ∑ i, (p i).mass) * S.v (B'.aug p) (Conjectures.Bsd.LowerWaveFV1.vaug k t) - (s + ∑ i, (p i).mass) * (t + ∑ i, (p i).mass) * S.v B' k ≤ S.v ((B'.aug p).aug (Conjectures.Bsd.LowerWaveFV1.vaug p 0)) (Conjectures.Bsd.LowerWaveFV1.vaug (Conjectures.Bsd.LowerWaveFV1.vaug k s) t))) := by
  intro G a S _
  refine ⟨?_,?_,?_,?_⟩
  · intro ι _ B k
    exact Sky.Basic.nonneg (S := S) (ProfileEdges.ofPackets B G) k
  · intro p t ht
    obtain ⟨h,k⟩ := Sky.Basic.energy_est (S := S) p ht
    exact ⟨sub_nonneg.mp h,by linarith⟩
  · intro ι _ B k x y h hy p t ht
    exact (div_le_div_iff₀ hy (add_pos hy ht)).mp (Sky.Layered.width (S := S) B k h hy p ht)
  · intro ι _ B k p s t hs ht
    exact Sky.Laws.probeDouble (S := S) B k p p hs ht
