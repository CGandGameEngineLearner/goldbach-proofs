import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09SkyBasicApi :
    (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [S.Laws], (∀ {ι : Type} [Fintype ι] (k : ι → ℝ), S.vol Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge k = ∏ i, max (k i) 0) ∧ (∀ {ι κ : Type} [Finite ι] [Finite κ] {E' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G} {F' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges κ G}, E'.Lsc → F'.Lsc → ∀ (k : ι → ℝ) (l : κ → ℝ), S.vol (E'.block F') (Sum.elim k l) = S.vol E' k * S.vol F' l) ∧ (∀ {ι κ : Type} [Finite ι] [Finite κ] {E' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G}, E'.Lsc → ∀ (f : κ ≃ ι) (k : ι → ℝ), S.vol (E'.submatrix f) (k ∘ f) = S.vol E' k) ∧ (∀ {ι : Type} [Fintype ι] (B' : Conjectures.Bsd.LowerWaveFV1.Edges ι Conjectures.Bsd.LowerWaveFV1.Packet) (k r : ι → ℝ), S.v (B'.rescale r) (fun i => Real.exp (r i) * k i) = Real.exp (∑ i, r i) * S.v B' k) ∧ (∀ (p q : Conjectures.Bsd.LowerWaveFV1.Packet) {w : ℝ}, p.profile G ≤ q.profile G → (q.profile G).mass < w → MeasureTheory.IsFiniteMeasure (S.layer w (p.profile G) (q.profile G)) ∧ (S.layer w (p.profile G) (q.profile G)).real Set.univ = (q.profile G).mass - (p.profile G).mass ∧ MeasureTheory.Integrable id (S.layer w (p.profile G) (q.profile G)) ∧ MeasureTheory.integral (S.layer w (p.profile G) (q.profile G)) id = S.price w (q.profile G) - S.price w (p.profile G))) := by
  intro G a S _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ι _ k
    exact Sky.Basic.zero (S := S) k
  · intro ι κ _ _ E' F' hE hF k l
    exact Sky.Basic.block (S := S) hE hF k l
  · intro ι κ _ _ E' hE f k
    exact Sky.Basic.reindex (S := S) hE f k
  · intro ι _ B' k r
    exact Sky.Basic.scale (S := S) B' k r
  · intro p q w hle hw
    exact Sky.Basic.layer_law (S := S)
      (Sky.Basic.regular_profile (S := S) p)
      (Sky.Basic.regular_profile (S := S) q) hle hw
