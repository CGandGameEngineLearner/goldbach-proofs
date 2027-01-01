import Conjectures.LanglandsBridges.V4SlResidueFrobeniusInertiaDescent.Descent
import Conjectures.LanglandsBridges.V4SlResidueFrobeniusInertiaDescent.Lift

theorem RF.finish : (by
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
      Continuous s ∧ Function.RightInverse s π ∧ s (π φ) = φ) →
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
  intro κ D L k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n d π φ u r scalar hn hd hp hf hu hs hc hr hdet hi hsec
  refine ⟨hsec,?_⟩
  obtain ⟨s,⟨hsc,hsπ,hsφ⟩,_⟩ := hsec
  obtain ⟨χ,hφ,hpow,heq,hiχ,hgh⟩ := RF.lift d π φ r hn s hsπ hsφ hdet hi
  have hl : IsLocallyConstant χ := by
    apply RF.loc (n*d) (Nat.mul_pos (by omega) hd) χ hpow
    let i : Fin n := ⟨0,by omega⟩
    have eq : (fun g => (χ g : k)) = fun g => r (g * (s (π g))⁻¹) i i := by
      funext g
      rw [heq,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
    rw [eq]
    exact (hr i i).comp (continuous_id.mul (hsc.comp hp).inv)
  have hcl : IsClosed (π.ker : Set D) := isClosed_eq hp (continuous_const (y := 1))
  haveI : CompactSpace π.ker := isCompact_iff_compactSpace.mp hcl.isCompact
  obtain ⟨η,hη,hηχ⟩ := RF.descent π.ker u hu hs hc χ hl
  have eq (i : π.ker) : r i.val = scalar (η (u i)) := by rw [hηχ];exact hiχ i
  refine ⟨⟨η,eq,?_⟩,η,χ,hη,hl,hφ,?_,hpow,fun i => ⟨(hηχ i).symm,eq i⟩,?_,hgh⟩
  · intro ν hν
    apply MonoidHom.ext
    intro x
    obtain ⟨i,rfl⟩ := hs x
    exact RF.unique hn _ _ ((hν i).symm.trans (eq i))
  · intro x
    obtain ⟨i,rfl⟩ := hs x
    rw [hηχ,hpow]
  · constructor
    · intro h g hg
      change r g = 1
      have h0 := eq ⟨g,hg⟩
      simpa [h,scalar] using h0
    · intro h
      apply MonoidHom.ext
      intro x
      obtain ⟨i,rfl⟩ := hs x
      apply RF.unique hn
      change scalar (η (u i)) = scalar 1
      rw [← eq,show r i.val = 1 from h i.property]
      simp [scalar]
