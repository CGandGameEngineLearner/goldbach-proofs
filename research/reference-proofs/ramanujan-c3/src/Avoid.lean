import Transfer
namespace ResearchSupport.Defs.Ramanujan.C3
open Module
variable {A U V W : Type} [Group A] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : A →* End ℂ U) (σ : A →* End ℂ V) (τ : A →* End ℂ W)

def StableAt (M : Submodule ℂ U) : Prop := ∀ a x, x ∈ M → ρ a x ∈ M

theorem avoid_vector (x : U) (hx : x ≠ 0) :
    ∃ M : Submodule ℂ U, StableAt ρ M ∧ x ∉ M ∧
      ∀ N : Submodule ℂ U, StableAt ρ N → M ≤ N → ¬ N ≤ M → x ∈ N := by
  let s : Set (Submodule ℂ U) := {M | StableAt ρ M ∧ x ∉ M}
  have h : ⊥ ∈ s := by
    refine ⟨?_,hx⟩
    intro a z hz
    rw [Submodule.mem_bot] at hz
    rw [hz,map_zero]
    exact Submodule.zero_mem _
  have c : ∀ t ⊆ s, IsChain (· ≤ ·) t → ∀ y ∈ t, ∃ m ∈ s, ∀ z ∈ t, z ≤ m := by
    intro t ht ch y hy
    have e := fun z : U => @Submodule.mem_sSup_of_directed ℂ U _ _ _ t z ⟨y,hy⟩ ch.directedOn
    refine ⟨sSup t,⟨?_,?_⟩,fun _ hz => le_sSup hz⟩
    · intro a z hz
      obtain ⟨m,hm,hz⟩ := (e z).mp hz
      exact (e _).mpr ⟨m,hm,(ht hm).1 a z hz⟩
    · intro ha
      obtain ⟨m,hm,hx⟩ := (e x).mp ha
      exact (ht hm).2 hx
  obtain ⟨M,_,hm⟩ := zorn_le_nonempty₀ s c ⊥ h
  exact ⟨M,hm.1.1,hm.1.2,fun N hn le hne => by
    by_contra hx
    exact hne (hm.2 ⟨hn,hx⟩ le)⟩
