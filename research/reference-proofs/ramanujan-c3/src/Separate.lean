import Untwist
namespace ResearchSupport.Defs.Ramanujan.C3
open Module
variable {A V : Type} [Group A] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ A V)

theorem stable_complement (ss : ρ.IsSemisimpleRepresentation) (M : Submodule ℂ V)
    (hm : StableAt ρ M) : ∃ N : Submodule ℂ V, StableAt ρ N ∧ IsCompl M N := by
  let S : Subrepresentation ρ := ⟨M,fun g _ hx => hm g _ hx⟩
  obtain ⟨T,ht⟩ := exists_isCompl S
  refine ⟨T.toSubmodule,fun g _ hx => T.apply_mem_toSubmodule g hx,?_⟩
  exact ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule ht.inf_eq_bot),
    codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule ht.sup_eq_top)⟩

theorem maximal_avoiding (ss : ρ.IsSemisimpleRepresentation) (x : V) (hx : x ≠ 0) :
    ∃ M : Submodule ℂ V, StableAt ρ M ∧ x ∉ M ∧
      ∀ N : Submodule ℂ V, StableAt ρ N → M < N → N = ⊤ := by
  obtain ⟨M,hm,hn,h⟩ := avoid_vector ρ x hx
  refine ⟨M,hm,hn,?_⟩
  intro N hs lt
  obtain ⟨T,ht,ct⟩ := stable_complement ρ ss N hs
  have hmt : StableAt ρ (M ⊔ T) := by
    intro g y hy
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,hm g u hu,_,ht g v hv,rfl⟩
  by_cases he : M ⊔ T ≤ M
  · exact top_unique (ct.sup_eq_top ▸ sup_le le_rfl ((le_sup_right.trans he).trans lt.le))
  have e := h N hs lt.le lt.not_ge
  obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.mp (h _ hmt le_sup_left he)
  have hvn : v ∈ N := by
    rw [← eq] at e
    exact (N.add_mem_iff_right (lt.le hu)).mp e
  have hz := Submodule.disjoint_def.mp ct.disjoint v hvn hv
  rw [hz,add_zero] at eq
  exact (hn (eq ▸ hu)).elim

def SimpleBlock (N : Submodule ℂ V) : Prop :=
  StableAt ρ N ∧ N ≠ ⊥ ∧ ∀ L : Submodule ℂ V, StableAt ρ L → L ≤ N → L ≠ ⊥ → L = N

theorem separating_block (ss : ρ.IsSemisimpleRepresentation) (x : V) (hx : x ≠ 0) :
    ∃ N M : Submodule ℂ V, SimpleBlock ρ N ∧ StableAt ρ M ∧
      ∃ h : IsCompl N M, N.projectionOnto M h x ≠ 0 := by
  obtain ⟨M,hm,hn,h⟩ := maximal_avoiding ρ ss x hx
  obtain ⟨N,hs,c⟩ := stable_complement ρ ss M hm
  refine ⟨N,M,⟨hs,?_,?_⟩,hm,c.symm,fun e =>
    hn ((Submodule.projectionOnto_apply_eq_zero_iff c.symm).mp e)⟩
  · intro e
    have ht := c.sup_eq_top
    rw [e,sup_bot_eq] at ht
    exact hn (ht.symm ▸ Submodule.mem_top)
  intro L hl le ne
  have lt : M < M ⊔ L := by
    refine lt_of_le_of_ne le_sup_left (fun e => ne ?_)
    exact bot_unique (le_trans (le_inf (show L ≤ M by rw [e];exact le_sup_right) le) c.disjoint.le_bot)
  have ht := h _ (by
    intro g y hy
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,hm g u hu,_,hl g v hv,rfl⟩) lt
  refine le_antisymm le ?_
  intro y hy
  obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.mp (show y ∈ M ⊔ L by rw [ht];trivial)
  rw [← eq] at hy
  have hz := Submodule.disjoint_def.mp c.disjoint u hu ((N.add_mem_iff_left (le hv)).mp hy)
  rw [hz,zero_add] at eq
  exact eq ▸ hv
