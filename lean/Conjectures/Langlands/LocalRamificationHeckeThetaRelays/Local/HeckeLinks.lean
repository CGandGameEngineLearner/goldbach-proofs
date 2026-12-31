import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.HeckeQuotient

namespace LanglandsBCKit.LocalInterfaces

/-! Linking two levels uses only maps between their permutation
modules. The witness must survive one return map and send every
relation into the target ideal after every return map. -/

noncomputable section
namespace LanglandsBCLocal.Coset.Hecke

open Representation MulOpposite
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] {K L : Level G}

abbrev Labels (G : Type u) [Group G] [TopologicalSpace G] :=
  Σ K : Level G, {S : Ideal (End K)ᵐᵒᵖ // IsCoatom S}

def Link (S : Ideal (End K)ᵐᵒᵖ) (T : Ideal (End L)ᵐᵒᵖ) : Prop :=
  ∃ a : Test K (action L.val),
    (∃ b : Test L (action K.val), op (a.comp b) ∉ T) ∧
    ∀ s : End K, op s ∈ S → ∀ b : Test L (action K.val), op (a.comp (s.comp b)) ∈ T

def Linked (x y : Labels G) : Prop := Link x.2.val y.2.val

variable {V W : Type u} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G V} {τ : Representation ℂ G W}
  (f : Test K ρ) (g : Test L τ)

def LiftTests (K L : Level G) (τ : Representation ℂ G W) : Prop :=
  ∀ t : Test K τ, t ≠ 0 → ∀ r : Test L τ, ∃ a : Test L (action K.val), t.comp a = r

theorem relations (hg : g ≠ 0) (l : LiftTests K L τ) (a : Test K (action L.val)) :
    (∀ b : Test L (action K.val), op (a.comp b) ∈ annihilator g) ↔ g.comp a = 0 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨b,hb⟩ := l _ hn g
    exact hg (hb.symm.trans ((mem g _).mp (h b)))
  · intro e b
    apply (mem g _).mpr
    change (g.comp a).comp b = 0
    rw [e, IntertwiningMap.zero_comp]

theorem nonzero (hf : f ≠ 0) (e : ρ.Equiv τ) : e.toIntertwiningMap.comp f ≠ 0 := by
  intro he
  apply hf
  apply detect K.val
  apply EquivLike.injective e
  change e.toIntertwiningMap.comp f (delta K.val) = e 0
  rw [he, map_zero]
  rfl

theorem linkedOfEquiv (hf : f ≠ 0) (hg : g ≠ 0)
    (l : LiftTests K L τ) (r : LiftTests L K τ) (e : ρ.Equiv τ) :
    Link (annihilator f) (annihilator g) := by
  obtain ⟨a,ha⟩ := r _ hg (e.toIntertwiningMap.comp f)
  refine ⟨a, ?_, fun s hs b => ?_⟩
  · by_contra! h
    exact nonzero f hf e (ha.symm.trans ((relations g hg l a).mp h))
  · apply (mem _ _).mpr
    change (g.comp a).comp (s.comp b) = 0
    rw [ha]
    change e.toIntertwiningMap.comp ((f.comp s).comp b) = 0
    rw [(mem f s).mp hs, IntertwiningMap.zero_comp, IntertwiningMap.comp_zero]

theorem equivOfLinked [ρ.IsIrreducible] [τ.IsIrreducible] {A : Space K →+ End K}
    (c : Compression A) (hf : f ≠ 0) (hg : g ≠ 0) (l : LiftTests K L τ)
    (h : Link (annihilator f) (annihilator g)) : Nonempty (ρ.Equiv τ) := by
  obtain ⟨a,⟨b,hb⟩,ha⟩ := h
  have hn : g.comp a ≠ 0 := fun he => hb (((relations g hg l a).mpr he) b)
  have le : annihilator f ≤ annihilator (g.comp a) := by
    intro s hs
    rw [← op_unop s] at hs ⊢
    exact (mem _ _).mpr ((relations g hg l (a.comp s.unop)).mp (ha s.unop hs))
  obtain ⟨e,_⟩ := compare f _ c hf hn le
  exact ⟨e⟩

end LanglandsBCLocal.Coset.Hecke
end

end LanglandsBCKit.LocalInterfaces
