import FiniteTwist125
namespace ResearchSupport.Defs.Ramanujan.C3
open Field Module
noncomputable section
variable {A V : Type} [Group A] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ A V)
    (χ : A →* ℂ)

theorem simple_restrict {L : Submodule ℂ V} (h : SimpleBlock ρ L) :
    SimpleBlock (blockAction h.1) ⊤ := by
  let _ : Nontrivial L := Submodule.nontrivial_iff_ne_bot.mpr h.2.1
  refine ⟨fun _ _ _ => Submodule.mem_top,top_ne_bot,?_⟩
  intro M hm _ hn
  have hs : StableAt ρ (M.map L.subtype) := by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨blockAction h.1 g x,hm g x hx,rfl⟩
  have hM := h.2.2 _ hs (by rintro _ ⟨x,_,rfl⟩; exact x.property)
    (by
      obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
      intro he
      have e : L.subtype x ∈ M.map L.subtype := ⟨x,hx,rfl⟩
      rw [he,Submodule.mem_bot] at e
      exact hne ((map_eq_zero_iff _ L.subtype_injective).mp e))
  apply top_unique
  intro x _
  have hx : x.val ∈ M.map L.subtype := hM.symm ▸ x.property
  obtain ⟨y,hy,he⟩ := hx
  exact L.subtype_injective he ▸ hy

theorem simple_shift {L : Submodule ℂ V} (h : SimpleBlock ρ L) :
    SimpleBlock (removeChar (blockAction h.1) χ) ⊤ :=
  (remove_simple _ χ _).mpr (simple_restrict ρ h)

#print axioms simple_shift
