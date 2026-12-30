import Mathlib

theorem Conjectures.Liuxiv.QuadraticHilbert90DiagonalDescent : (∀ (F E : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [Algebra.IsSeparable F E] (σ : E ≃ₐ[F] E),
  Module.finrank F E = 2 → σ ≠ 1 →
  let N : Eˣ →* Fˣ := Units.map (Algebra.norm F : E →* F)
  let ι : Fˣ →* Eˣ := Units.map (algebraMap F E).toMonoidHom
  let τ : Eˣ →* Eˣ := Units.map σ.toAlgHom.toMonoidHom
  let D := (MonoidHom.id Eˣ) / τ
  D.range = N.ker ∧ D.ker = ι.range ∧
  ∃ δ : Eˣ →* N.ker, (∀ z, (δ z).val = D z) ∧ Function.Surjective δ ∧
    (∀ (G : Type) [Group G] (Δ : Eˣ →* G) (ξ : G →* ℂˣ),
      (∀ z, ξ (Δ z) = 1) → ∀ u : N.ker, ξ (Δ u.val) = 1) ∧
    (∀ (G : Type) [Group G] (Δ : N.ker →* G) (ξ : G →* ℂˣ),
      (∀ z, ξ (Δ (δ z)) = 1) ↔ ∀ u, ξ (Δ u) = 1) ∧
    ∀ (I : Type) [Fintype I] (χ : I → Eˣ →* ℂˣ),
      (∀ a : Fˣ, ∏ i, χ i (ι a) = 1) →
      ∃! θ : N.ker →* ℂˣ,
        (∀ z, θ (δ z) = ∏ i, χ i z) ∧
        (θ = 1 ↔ ∀ z : Eˣ, ∏ i, χ i z = 1)) := by
  classical
  intro F E _ _ _ _ _ σ h2 hs N ι τ D
  have : Algebra.IsQuadraticExtension F E := { finrank_eq_two' := h2 }
  have : IsGalois F E := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  have hc : Nat.card (E ≃ₐ[F] E) = 2 := (IsGalois.card_aut_eq_finrank F E).trans h2
  have hall (g : E ≃ₐ[F] E) : g = 1 ∨ g = σ := by
    by_cases hg : g = 1
    · exact Or.inl hg
    exact Or.inr (((Nat.card_eq_two_iff' 1).mp hc).unique hg hs)
  have hgen (g : E ≃ₐ[F] E) : g ∈ Subgroup.zpowers σ := by
    rcases hall g with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _
  have : IsCyclic (E ≃ₐ[F] E) := ⟨σ,hgen⟩
  have hr : D.range = N.ker := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      rw [MonoidHom.mem_ker]
      change N (z / τ z) = 1
      rw [map_div, div_eq_one]
      exact Units.ext (Algebra.norm_eq_of_algEquiv σ z.val).symm
    · intro hx
      have hn : Algebra.norm F x.val = 1 := congrArg Units.val (MonoidHom.mem_ker.mp hx)
      obtain ⟨y,hy⟩ := groupCohomology.exists_div_of_norm_eq_one hgen hn
      refine ⟨y, Units.ext ?_⟩
      change (↑(y / τ y) : E) = x.val
      rw [Units.val_div_eq_div_val]
      exact hy
  have hk : D.ker = ι.range := by
    ext z
    rw [MonoidHom.mem_ker]
    change z / τ z = 1 ↔ _
    rw [div_eq_one]
    constructor
    · intro hz
      have hf : z.val ∈ Set.range (algebraMap F E) := by
        apply (IsGalois.mem_range_algebraMap_iff_fixed z.val).mpr
        intro g
        rcases hall g with rfl | rfl
        · rfl
        · exact congrArg Units.val hz.symm
      obtain ⟨a,ha⟩ := hf
      have hne : a ≠ 0 := fun e => z.ne_zero (by rw [← ha, e, map_zero])
      exact ⟨Units.mk0 a hne,Units.ext ha⟩
    · rintro ⟨a,rfl⟩
      exact Units.ext (σ.commutes a.val).symm
  let δ := D.codRestrict N.ker (fun z => by rw [← hr]; exact ⟨z,rfl⟩)
  have hδ : Function.Surjective δ := by
    intro u
    obtain ⟨z,hz⟩ := (show u.val ∈ D.range by rw [hr]; exact u.property)
    exact ⟨z,Subtype.ext hz⟩
  refine ⟨hr,hk,δ,fun _ => rfl,hδ,fun G _ Δ ξ h u => h u.val,?_,?_⟩
  · intro G _ Δ ξ
    exact ⟨fun h u => by obtain ⟨z,rfl⟩ := hδ u; exact h z, fun h z => h _⟩
  intro I _ χ hχ
  let ψ := ∏ i, χ i
  have hψ (z) : ψ z = ∏ i, χ i z := by simp [ψ]
  have hker : δ.ker ≤ ψ.ker := by
    intro z hz
    have hd : z ∈ D.ker := congrArg Subtype.val (MonoidHom.mem_ker.mp hz)
    rw [hk] at hd
    obtain ⟨a,rfl⟩ := hd
    rw [MonoidHom.mem_ker,hψ,hχ]
  obtain ⟨s,hs'⟩ := hδ.hasRightInverse
  let θ := δ.liftOfRightInverseAux s hs' ψ hker
  have ht (z) : θ (δ z) = ∏ i, χ i z :=
    (δ.liftOfRightInverseAux_comp_apply s hs' ψ hker z).trans (hψ z)
  refine ⟨θ,⟨ht,?_⟩,?_⟩
  · constructor
    · intro h z
      rw [← ht,h]
      rfl
    · intro h
      ext u
      obtain ⟨z,rfl⟩ := hδ u
      exact congrArg Units.val ((ht z).trans (h z))
  · intro φ hp
    apply MonoidHom.ext
    intro u
    obtain ⟨z,rfl⟩ := hδ u
    exact (hp.1 z).trans (ht z).symm

