import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.Lang

namespace GD

theorem semi_surj {B V : Type} [Field B] [IsAlgClosed B] [AddCommGroup V] [Module B V]
    [FiniteDimensional B V] (q : ℕ) (hq : 1 < q) (F : V →+ V)
    (hf : ∀ (a : B) (x : V), F (a • x) = (a ^ q) • F x)
    (hi : Function.Injective F) : Function.Surjective F := by
  let b := Module.finBasis B V
  have hpow : Function.Surjective (fun a : B => a ^ q) :=
    fun a => IsAlgClosed.exists_pow_nat_eq a (by omega)
  have hli := b.linearIndependent.map_of_surjective_injectiveₛ _ F hpow hi hf
  have hsp := hli.span_eq_top_of_card_eq_finrank' (by simp)
  intro x
  have hx : x ∈ Submodule.span B (Set.range (F ∘ b)) := by rw [hsp]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    exact ⟨b i,rfl⟩
  | zero => exact ⟨0,map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact ⟨x+y,map_add _ _ _⟩
  | smul a x _ hx =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨a,rfl⟩ := hpow a
    exact ⟨a • x,hf a x⟩

set_option maxHeartbeats 400000 in
theorem orbit_fixed {k Ω : Type} [Field k] [Fintype k] [Field Ω] [Algebra k Ω]
    (B : IntermediateField k Ω) [IsAlgClosed B]
    (σ : Ω ≃ₐ[k] Ω) (hb : ∀ b ∈ B, σ b = b ^ Fintype.card k) (z : Ω)
    (h : FiniteDimensional B (Submodule.span B (Set.range (fun n : ℕ => (σ ^ n) z)))) :
    z ∈ Submodule.span B {y : Ω | σ y = y} := by
  let W := Submodule.span B (Set.range (fun n : ℕ => (σ ^ n) z))
  haveI : FiniteDimensional B W := h
  have hs (a : B) (x : Ω) : σ (a • x) = a ^ Fintype.card k • σ x := by
    change σ (a.val * x) = (a ^ Fintype.card k : B).val * σ x
    rw [map_mul,hb _ a.property]
    rfl
  have hw (x : Ω) (hx : x ∈ W) : σ x ∈ W := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨n,rfl⟩ := hy
      exact Submodule.subset_span ⟨n+1,by change (σ ^ (n+1)) z = σ ((σ ^ n) z); rw [pow_succ']; rfl⟩
    | zero => rw [map_zero]; exact W.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
    | smul a x _ hx => rw [hs]; exact W.smul_mem _ hx
  let F : W →+ W := {
    toFun := fun x => ⟨σ x.val,hw _ x.property⟩
    map_zero' := Subtype.ext (map_zero σ)
    map_add' := fun x y => Subtype.ext (map_add σ x.val y.val) }
  have hi : Function.Injective F := fun _ _ e =>
    Subtype.ext (σ.injective (congrArg (fun x : W => x.val) e))
  have hf (a : B) (x : W) : F (a • x) = a ^ Fintype.card k • F x := Subtype.ext (hs a x.val)
  have hq : 1 < Fintype.card k := Fintype.one_lt_card
  let E := AddEquiv.ofBijective F ⟨hi,semi_surj _ hq F hf hi⟩
  have he : Submodule.span B {x : W | E x = x} = ⊤ := DGL.lang _ hq E hf
  let P := Submodule.span B {y : Ω | σ y = y}
  have hle : (⊤ : Submodule B W) ≤ P.comap W.subtype := by
    rw [← he]
    apply Submodule.span_le.mpr
    intro x hx
    exact Submodule.subset_span (show σ x.val = x.val from congrArg (fun y : W => y.val) hx)
  have hz : z ∈ W := Submodule.subset_span ⟨0, by change (σ ^ 0) z = z; rw [pow_zero]; rfl⟩
  exact hle (Submodule.mem_top (x := (⟨z,hz⟩ : W)))

end GD
