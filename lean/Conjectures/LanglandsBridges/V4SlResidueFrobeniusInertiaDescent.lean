import Conjectures.LanglandsBridges.V4SlResidueFrobeniusInertiaDescent.Section
import Conjectures.LanglandsBridges.V4SlResidueFrobeniusInertiaDescent.Finish

theorem Conjectures.LanglandsBridges.V4SlResidueFrobeniusInertiaDescent : (by
  classical
  exact
    ∀ (κ D L k : Type) [Field κ] [Fintype κ]
      [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
      [CompactSpace D] [T2Space D] [TotallyDisconnectedSpace D]
      [CommGroup L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]
      [Field k] [TopologicalSpace k] [T2Space k]
      (n d : ℕ) (π : D →* (AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ))
      (φ : D) (u : π.ker →* L) (r : D →* Matrix (Fin n) (Fin n) k),
    let scalar := fun z : kˣ => (z : k) • (1 : Matrix (Fin n) (Fin n) k)
    2 ≤ n → 0 < d → Continuous π →
    (∀ x : AlgebraicClosure κ, π (φ⁻¹) x = x ^ Fintype.card κ) →
    Continuous u → Function.Surjective u →
    (∀ i : π.ker, u i = 1 → i.val ∈ (commutator D).topologicalClosure) →
    (∀ a b, Continuous (fun g => r g a b)) →
    (∀ g, (r g).det ^ d = 1) → (∀ i : π.ker, ∃ z, r i.val = scalar z) →
    (∃! s : (AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) →* D,
      Continuous s ∧ Function.RightInverse s π ∧ s (π φ) = φ) ∧
    (∃! η : L →* kˣ, ∀ i : π.ker, r i.val = scalar (η (u i))) ∧
    ∃ (η : L →* kˣ) (χ : D →* kˣ),
      IsLocallyConstant η ∧ IsLocallyConstant χ ∧ χ φ = 1 ∧
      (∀ a, η a ^ (n*d) = 1) ∧ (∀ g, χ g ^ (n*d) = 1) ∧
      (∀ i : π.ker, χ i.val = η (u i) ∧ r i.val = scalar (η (u i))) ∧
      (η = 1 ↔ π.ker ≤ r.ker) ∧
      (∀ g h, π g = π h → ((χ g)⁻¹ : kˣ).val • r g = ((χ h)⁻¹ : kˣ).val • r h)) := by
  classical
  intro κ D L k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n d π φ u r scalar hn hd hp hf hu hs hc hr hdet hi
  exact RF.finish κ D L k n d π φ u r hn hd hp hf hu hs hc hr hdet hi (RF.sectionRep π φ hp hf)
