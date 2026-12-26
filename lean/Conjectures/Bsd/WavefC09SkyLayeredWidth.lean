import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09SkyLayeredWidth :
    (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [Conjectures.Bsd.LowerWaveFV1.Sky.Layered S], (∀ {ι : Type} [Finite ι] (i : ι) (E Fv : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G), E.All S.regular → Conjectures.Bsd.LowerWaveFV1.ProfileEdges.Lsc Fv → (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.addEdge E Fv).All S.regular → Conjectures.Bsd.LowerWaveFV1.ProfileEdges.erase Fv i = Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge → ∀ (p p' : ι → Conjectures.Bsd.SeedC08.Profile G), (∀ j, S.regular (p j)) → S.regular (p' i) → (∀ j, j ≠ i → p' j = p j) → p i ≤ p' i → (∀ j, j ≠ i → (p j).Rect (Fv i j) (p' i - p i)) → ∀ (w : ι → ℝ) {W : ℝ}, (p' i).mass < W → Conjectures.Bsd.LowerWaveFV1.Sky.raw S (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.aug E p) (Conjectures.Bsd.LowerWaveFV1.vaug w W) - Conjectures.Bsd.LowerWaveFV1.Sky.raw S (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.aug E p') (Conjectures.Bsd.LowerWaveFV1.vaug w W) ≤ MeasureTheory.integral (S.layer W (p i) (p' i)) (fun x => Conjectures.Bsd.LowerWaveFV1.Sky.raw S (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.addEdge E Fv) (w + Conjectures.Bsd.LowerWaveFV1.atOne i x))) ∧ (∀ {ι : Type} [Finite ι] (Bk : Conjectures.Bsd.LowerWaveFV1.Edges ι Conjectures.Bsd.LowerWaveFV1.Packet) (k : ι → ℝ) {x y : ι}, x ≠ y → 0 < k y → ∀ (p : Conjectures.Bsd.LowerWaveFV1.Packet) {t : ℝ}, 0 < t → Conjectures.Bsd.LowerWaveFV1.Sky.v S Bk (k - Conjectures.Bsd.LowerWaveFV1.atOne x (Conjectures.Bsd.LowerWaveFV1.Sky.energy S p t / t)) / k y ≤ Conjectures.Bsd.LowerWaveFV1.Sky.v S (Conjectures.Bsd.LowerWaveFV1.Edges.addEdge Bk (Conjectures.Bsd.LowerWaveFV1.Edges.single x y p)) (k + Conjectures.Bsd.LowerWaveFV1.atOne y t) / (k y + t)) ∧ ∀ {G' : Conjectures.Bsd.SeedC07.QGroup} {a' : ℕ} (S' : Conjectures.Bsd.LowerWaveFV1.Sky G' a') [Conjectures.Bsd.LowerWaveFV1.Sky.Laws S'], Conjectures.Bsd.LowerWaveFV1.Sky.Basic S' ∧ Conjectures.Bsd.LowerWaveFV1.Sky.Layered S') := by
  intro G a S _
  have hL : Sky.Layered S := inferInstance
  refine ⟨?_, ?_, ?_⟩
  · intro ι _ i E Fv hE hF hEF hoff p p' hp hp' hsame hle hrect w W hW
    exact hL.project i E Fv hE hF hEF hoff p p' hp hp' hsame hle hrect w hW
  · intro ι _ Bk k x y hne hy p t ht
    exact hL.width Bk k hne hy p ht
  · intro G' a' S' _
    exact ⟨inferInstance, inferInstance⟩
