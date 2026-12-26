import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09SkyMatrixWeaver :
    (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) (M : Conjectures.Bsd.LowerWaveFV1.Sky.MatrixData S) [Conjectures.Bsd.LowerWaveFV1.Sky.MatrixLaw S M], (∀ {J : Type} [Finite J] (Bk : Conjectures.Bsd.LowerWaveFV1.Edges J Conjectures.Bsd.LowerWaveFV1.Packet) (D : J → J → Quaternion ℝ), 0 ≤ M.center Bk D) ∧ (∀ {J K : Type} [Finite J] [Finite K] (Bk : Conjectures.Bsd.LowerWaveFV1.Edges K Conjectures.Bsd.LowerWaveFV1.Packet) (D : J ⊕ K → J ⊕ K → Quaternion ℝ), 0 ≤ M.spreadVol Bk D) ∧ (∀ {J K L : Type} [Finite J] [Finite K] [Finite L] (Bk : Conjectures.Bsd.LowerWaveFV1.Edges K Conjectures.Bsd.LowerWaveFV1.Packet) (D : J ⊕ K → J ⊕ K → Quaternion ℝ) (f : L → J), (∀ j, Conjectures.Bsd.LowerWaveFV1.Sky.fiberSize f j = a) → M.center (Conjectures.Bsd.LowerWaveFV1.Edges.block (Conjectures.Bsd.LowerWaveFV1.Edges.zeroEdge : Conjectures.Bsd.LowerWaveFV1.Edges L Conjectures.Bsd.LowerWaveFV1.Packet) Bk) (fun i j => D (Sum.map f id i) (Sum.map f id j)) = (a.factorial : ℝ) ^ Nat.card J * M.spreadVol Bk D) ∧ (∀ {J K J' K' : Type} [Finite J] [Finite K] [Finite J'] [Finite K'] (Bk : Conjectures.Bsd.LowerWaveFV1.Edges K Conjectures.Bsd.LowerWaveFV1.Packet) (D : J ⊕ K → J ⊕ K → Quaternion ℝ) (f : J' ≃ J) (g : K' ≃ K), M.spreadVol (Conjectures.Bsd.LowerWaveFV1.Edges.submatrix Bk g) (fun i j => D (Sum.map f g i) (Sum.map f g j)) = M.spreadVol Bk D) ∧ (∀ {J K : Type} [IsEmpty J] [Finite K] (Bk : Conjectures.Bsd.LowerWaveFV1.Edges K Conjectures.Bsd.LowerWaveFV1.Packet) (D : J ⊕ K → J ⊕ K → Quaternion ℝ), M.spreadVol Bk D = M.center Bk (fun i j => D (Sum.inr i) (Sum.inr j))) ∧ ∀ {W : Conjectures.Bsd.SeedC03.Coh} (L : Conjectures.Bsd.LowerWaveFV1.WeaverSpec W G), Conjectures.Bsd.LowerWaveFV1.WeaverLink L S → L.normal ∧ L.ready ∧ L.shaded ∧ ∀ {ι : Type} [Finite ι] (cl : L.cloth ι) {E : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G}, Conjectures.Bsd.LowerWaveFV1.ProfileEdges.Lsc E → L.secLen cl E = Conjectures.Bsd.LowerWaveFV1.Sky.raw S E (L.width cl)) := by
  intro G a S M _
  have hM : Sky.MatrixLaw S M := inferInstance
  refine ⟨fun Bk D => hM.center_nonneg Bk D,
    fun Bk D => hM.spreadVol_nonneg Bk D,
    fun Bk D f hf => hM.center_repeat Bk D f hf,
    fun Bk D f g => hM.spreadVol_reindex Bk D f g,
    fun Bk D => hM.spreadVol_no_spread Bk D, ?_⟩
  intro W L hL
  refine ⟨hL.normal, hL.ready, hL.shaded, ?_⟩
  intro ι _ cl E hE
  exact hL.len_sec cl hE
