import Conjectures.LanglandsBridges.V4BProjectiveSymplecticSiegelBlocks.BlockBasis
import Conjectures.LanglandsBridges.V4BProjectiveSymplecticSiegelBlocks.BlockAction
import Conjectures.LanglandsBridges.V25Part10SymplecticBlockDeterminant

theorem SB.block {k Γ I : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Γ]
    [Fintype I] [DecidableEq I] (B : Matrix I I k) (σ : Γ →* (Matrix I I k)ˣ)
    (χ : Γ →* kˣ) (d : ℕ) (hχ : ∀ g, χ g ^ d = 1) (ht : B.transpose = -B)
    (hB : IsUnit B) (hσ : ∀ g, (σ g).val.transpose * B * (σ g).val = (χ g : k) • B)
    (P : Matrix I I k) (hne : P ≠ 0) (hp : P*P=P) (hc : ∀ g, Commute P (σ g).val)
    (ha : P.transpose * B = B * P)
    (hir : ∀ U : Submodule k (I → k), U ≤ LinearMap.range P.mulVecLin →
      (∀ g x, x ∈ U → (σ g).val.mulVec x ∈ U) → U = ⊥ ∨ U = LinearMap.range P.mulVecLin) :
    ∃ (r : ℕ) (u : Matrix I (Fin (2*r)) k) (v : Matrix (Fin (2*r)) I k)
      (ρ : Γ →* (Matrix (Fin (2*r)) (Fin (2*r)) k)ˣ),
      0 < r ∧ u*v=P ∧ v*u=1 ∧
      (∀ g, (σ g).val * u = u * (ρ g).val ∧ v * (σ g).val = (ρ g).val * v) ∧
      (∀ U : Submodule k (Fin (2*r) → k),
        (∀ g x, x ∈ U → (ρ g).val.mulVec x ∈ U) → U = ⊥ ∨ U = ⊤) ∧
      (IsUnit (u.transpose * B * u) ∧ (u.transpose * B * u).transpose = -(u.transpose * B * u) ∧
        ∀ g, (ρ g).val.transpose * (u.transpose * B * u) * (ρ g).val = (χ g : k) • (u.transpose * B * u) ∧
          (ρ g).val.det = (χ g : k) ^ r ∧ (ρ g).val.det ^ d = 1) := by
  obtain ⟨r,u,v,hpos,hu,hv⟩ := SB.dims B P ht hB ha hne hp
  obtain ⟨ρ,hr⟩ := SB.makeRep σ P hc u v hu hv
  have h₁ := fun g => (hr g).1
  have hs := SB.simil B σ χ hσ u ρ h₁
  obtain ⟨hC,hCt⟩ := SB.restrictForm B P ht hB ha u v hu hv
  obtain ⟨_,hd,hd'⟩ := Conjectures.LanglandsBridges.V25Part10SymplecticBlockDeterminant
    k Γ (Fin (2*r)) ρ (u.transpose * B * u) χ hCt hC hs
  refine ⟨r,u,v,ρ,hpos,hu,hv,hr,SB.irred σ P hir u v hu hv ρ h₁,hC,hCt,?_⟩
  intro g
  exact ⟨hs g, by simpa only [Fintype.card_fin, Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using hd g, hd' d hχ g⟩
