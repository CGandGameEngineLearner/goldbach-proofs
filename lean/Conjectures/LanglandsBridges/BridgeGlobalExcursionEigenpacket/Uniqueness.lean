import Mathlib
import Conjectures.LanglandsBridges.BridgeGlobalExcursionEigenpacket.Table

namespace GTable
open ExcLabel
variable {k Γ J P : Type} [Field k] [Group Γ] [Group J] [Group P] {n : ℕ}

theorem uniqueGlobal (r : J →* Matrix (Fin n) (Fin n) k) (p : J →* P)
    (inv : ∀ l : ℕ, Set ((Fin l → J) → k)) (hr : Function.Injective r)
    (hsep : ∀ l (x y : Fin l → J),
      red n (alg J n r (Set.range x)) → red n (alg J n r (Set.range y)) →
      (∀ u ∈ inv l, u x = u y) → ∃ g ∈ p.ker, ∀ j, g * x j * g⁻¹ = y j)
    (σ σ' : Γ →* J)
    (gs : ∀ a ∈ Algebra.adjoin k (Set.range (fun γ => r (σ γ))),
      (∀ b ∈ Algebra.adjoin k (Set.range (fun γ => r (σ γ))), Matrix.trace (a*b) = 0) → a = 0)
    (gt : ∀ a ∈ Algebra.adjoin k (Set.range (fun γ => r (σ' γ))),
      (∀ b ∈ Algebra.adjoin k (Set.range (fun γ => r (σ' γ))), Matrix.trace (a*b) = 0) → a = 0)
    (same : ∀ l (y : Fin l → Γ), ∀ u ∈ inv l,
      u (fun j => σ (y j)) = u (fun j => σ' (y j))) :
    ∃ g ∈ p.ker, ∀ γ, g * σ γ * g⁻¹ = σ' γ := by
  classical
  let f (γ : Γ) := (r (σ γ),r (σ' γ))
  obtain ⟨S,hS⟩ := finite_span (k := k) f
  let d := Fintype.card S
  let e : Fin d ≃ S := (Fintype.equivFin S).symm
  let y (i : Fin d) := (e i).val
  let L (ρ : Γ →* J) := alg J n r (Set.range (fun i => ρ (y i)))
  have rep (γ : Γ) (hγ : γ ∈ S) : ∃ i, y i = γ :=
    ⟨e.symm ⟨γ,hγ⟩,congrArg Subtype.val (e.apply_symm_apply ⟨γ,hγ⟩)⟩
  have mem (γ : Γ) : f γ ∈ Submodule.span k (f '' (S : Set Γ)) :=
    hS.symm ▸ Submodule.subset_span (Set.mem_range_self γ)
  have paired (z) (hz : z ∈ Submodule.span k (f '' (S : Set Γ))) : z.1 ∈ L σ ∧ z.2 ∈ L σ' := by
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨δ,hδ,rfl⟩ := hx
      obtain ⟨i,rfl⟩ := rep δ hδ
      exact ⟨Submodule.subset_span ⟨_,Set.mem_range_self i,rfl⟩,
        Submodule.subset_span ⟨_,Set.mem_range_self i,rfl⟩⟩
    | zero => exact ⟨(L σ).zero_mem,(L σ').zero_mem⟩
    | add _ _ _ _ hx hz =>
      exact ⟨(L σ).add_mem hx.1 hz.1,(L σ').add_mem hx.2 hz.2⟩
    | smul a _ _ hx =>
      exact ⟨(L σ).smul_mem a hx.1,(L σ').smul_mem a hx.2⟩
  have reduced (ρ : Γ →* J) (gen : ∀ γ, r (ρ γ) ∈ L ρ)
      (good : ∀ a ∈ Algebra.adjoin k (Set.range (fun γ => r (ρ γ))),
        (∀ b ∈ Algebra.adjoin k (Set.range (fun γ => r (ρ γ))), Matrix.trace (a*b) = 0) → a = 0) :
      red n (L ρ) := by
    let B := Algebra.adjoin k (Set.range (fun γ => r (ρ γ)))
    have eq : L ρ = B.toSubmodule := by
      refine le_antisymm (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
        exact Algebra.subset_adjoin (Set.mem_range_self (y i))
      · unfold B
        rw [Algebra.adjoin_eq_span]
        apply Submodule.span_le.mpr
        intro a ha
        have hx : a ∈ MonoidHom.mrange (r.comp ρ) :=
          Submonoid.closure_le.mpr (show Set.range (fun γ => r (ρ γ)) ⊆ MonoidHom.mrange (r.comp ρ) from
            fun _ h => h) ha
        obtain ⟨γ,rfl⟩ := hx
        exact gen γ
    rw [eq]
    exact ⟨B.one_mem,fun _ hx _ hy => B.mul_mem hx hy,good⟩
  obtain ⟨g,hg,h⟩ := hsep d (fun i => σ (y i)) (fun i => σ' (y i))
    (reduced σ (fun γ => (paired _ (mem γ)).1) gs) (reduced σ' (fun γ => (paired _ (mem γ)).2) gt) (same d y)
  refine ⟨g,hg,?_⟩
  intro γ
  apply hr
  rw [map_mul,map_mul]
  change r g * (f γ).1 * r g⁻¹ = (f γ).2
  have hx := mem γ
  generalize f γ = x at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨δ,hδ,rfl⟩ := hx
    obtain ⟨i,rfl⟩ := rep δ hδ
    simpa only [map_mul] using congrArg r (h i)
  | zero => simp
  | add _ _ _ _ hx hz => simp only [Prod.fst_add,Prod.snd_add,mul_add,add_mul,hx,hz]
  | smul c a _ ha =>
    change r g * (c • a.1) * r g⁻¹ = c • a.2
    rw [mul_smul_comm,smul_mul_assoc,ha]

end GTable
