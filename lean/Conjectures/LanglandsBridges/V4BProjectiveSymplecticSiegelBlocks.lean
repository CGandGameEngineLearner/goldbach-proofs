import Conjectures.LanglandsBridges.V4BProjectiveSymplecticSiegelBlocks.Block
import Conjectures.LanglandsBridges.V4BProjectiveSymplecticSiegelBlocks.SplitMatrix
import Conjectures.LanglandsBridges.V4BProjectiveSymplecticSiegelBlocks.Coord
import Conjectures.LanglandsBridges.V4BProjectiveSymplecticSiegelBlocks.Cayley
import Conjectures.LanglandsBridges.V4BProjectiveSymplecticSiegelBlocks.Dim
import Conjectures.LanglandsBridges.V4BProjectiveSymplecticSiegelBlocks.Orth
import Conjectures.LanglandsBridges.V4BProjectiveSymplecticSiegelBlocks.Schur

set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.V4BProjectiveSymplecticSiegelBlocks : (by
  classical
  exact
    ∀ (k Γ : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group Γ]
      (n : ℕ) (χ : Γ →* kˣ) (d : ℕ),
    let I := Fin (2 * n)
    let M := Matrix I I k
    ∀ (B : M) (σ : Γ →* Mˣ),
    let stable := fun U : Submodule k (I → k) =>
      ∀ g x, x ∈ U → (σ g).val.mulVec x ∈ U
    let iso := fun X : M => X.transpose * B * X = B
    let proj := fun X : M => iso X ∧ ∀ g : Γ, ∃ c : kˣ,
      X * (σ g).val = (c : k) • ((σ g).val * X)
    2 ≤ n → 0 < d → (∀ g, χ g ^ d = 1) →
    B.transpose = -B → IsUnit B →
    (∀ g, (σ g).val.transpose * B * (σ g).val = (χ g : k) • B) →
    (∀ U, stable U → ∃ V, stable V ∧ IsCompl U V) →
    (∃ S : Finset M, ∀ X, proj X → ∃ Y ∈ S, ∃ c : kˣ, X = (c : k) • Y) →
    ∃ (s : ℕ) (r : Fin s → ℕ),
      let J := fun i => Fin (2 * r i)
      ∃ (u : ∀ i, Matrix I (J i) k) (v : ∀ i, Matrix (J i) I k)
        (ρ : ∀ i, Γ →* (Matrix (J i) (J i) k)ˣ),
      let C := fun i => (u i).transpose * B * u i
      0 < s ∧ (∀ i, 0 < r i) ∧ (∑ i, r i) = n ∧
      (∑ i, u i * v i) = 1 ∧ (∀ i, v i * u i = 1) ∧
      (∀ i j, i ≠ j → v i * u j = 0 ∧ (u i).transpose * B * u j = 0) ∧
      (∀ i g, (σ g).val * u i = u i * (ρ i g).val ∧
        v i * (σ g).val = (ρ i g).val * v i) ∧
      (∀ i, ∀ U : Submodule k (J i → k),
        (∀ g x, x ∈ U → (ρ i g).val.mulVec x ∈ U) → U = ⊥ ∨ U = ⊤) ∧
      (∀ i j, i ≠ j → ∀ X : Matrix (J i) (J j) k,
        (∀ g, (ρ i g).val * X = X * (ρ j g).val) → X = 0) ∧
      (∀ i, IsUnit (C i) ∧ (C i).transpose = -C i ∧
        ∀ g, (ρ i g).val.transpose * C i * (ρ i g).val = (χ g : k) • C i ∧
          (ρ i g).val.det = (χ g : k) ^ r i ∧ (ρ i g).val.det ^ d = 1) ∧
      (∀ X : M, (∀ g, Commute X (σ g).val) →
        ∃! a : Fin s → k, X = ∑ i, a i • (u i * v i)) ∧
      ∀ X : M, Iff (iso X ∧ ∀ g, Commute X (σ g).val)
        (∃ a : Fin s → k, (∀ i, a i ^ 2 = 1) ∧ X = ∑ i, a i • (u i * v i))) := by
  classical
  intro k Γ _ _ _ _ n χ d I M B σ stable iso proj hn hd hχ ht hB hσ hs hf
  letI : Nonempty (Fin (2*n)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨adj,cm⟩ := SB.cayley B σ χ ht hB hσ hf
  obtain ⟨s,P,h1,hp,hz⟩ := SB.splitM σ hs
  have pc := fun i => (hp i).2.2.1
  have hblocks := fun i => SB.block B σ χ d hχ ht hB hσ (P i) (hp i).1 (hp i).2.1
    (pc i) (adj _ (pc i)) (hp i).2.2.2
  choose r u v ρ H using hblocks
  have hu := fun i => (H i).2.1
  have hv := fun i => (H i).2.2.1
  have hr := fun i => (H i).2.2.2.1
  have ho := fun i j (h : i ≠ j) => SB.orth B σ adj cm (u i) (v i) (u j) (v j)
    (ρ i) (ρ j) (hv i) (hv j) (by rw [hu,hu,hz i j h]) (hr i) (hr j)
  have h1' : (∑ i, u i * v i) = 1 := by simp only [hu,h1]
  obtain ⟨hpos,hdim⟩ := SB.dim hn r u v h1' hv
  refine ⟨s,r,u,v,ρ,hpos, (fun i => (H i).1),hdim,h1',hv,(fun i j h => (ho i j h).1),
    hr,(fun i => (H i).2.2.2.2.1),(fun i j h => (ho i j h).2),(fun i => (H i).2.2.2.2.2), ?_⟩
  simp only [hu]
  exact SB.coords B σ hB adj P h1 (fun i => (hp i).1) (fun i => (hp i).2.1) pc hz
    (fun X hX i => SB.scalar σ (P i) (hp i).1 (hp i).2.1 (pc i) (hp i).2.2.2 X hX (cm _ _ hX (pc i)))
