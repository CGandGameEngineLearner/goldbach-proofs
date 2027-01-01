import Separate
namespace ResearchSupport.Defs.Ramanujan.C3
open Module
variable {A V : Type} [Group A] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ A V)

def BlockSpectrum (g : A) (d₀ d : ℕ) (E : End ℂ V) : Prop :=
  ∀ (N M : Submodule ℂ V) (h : SimpleBlock ρ N), StableAt ρ M → ∀ e : IsCompl N M,
    ∃ (c : ℂˣ) (Y : End ℂ N),
      UnitRoots (((c : ℂ)^d₀) • (ρ g).restrict (fun x hx => h.1 g x hx)) ∧
      UnitRoots Y ∧ ∀ x, Y (N.projectionOnto M e x) = (c : ℂ)^d • N.projectionOnto M e (E x)

theorem block_unit_roots [FiniteDimensional ℂ V] (ss : ρ.IsSemisimpleRepresentation)
    (g : A) (hg : UnitRoots (ρ g)) (d₀ d : ℕ) (hd : 0 < d₀)
    (E : End ℂ V) (hb : BlockSpectrum ρ g d₀ d E) : UnitRoots E := by
  intro x hx z he
  obtain ⟨N,M,hn,hm,e,hx'⟩ := separating_block ρ ss x hx
  have : Nontrivial N := ⟨_,_,hx'⟩
  obtain ⟨c,Y,hg',hy,eq⟩ := hb N M hn hm e
  have hc : ‖(c : ℂ)‖ = 1 := twist_abs_one (X := (ρ g).restrict (fun x hx => hn.1 g x hx))
    hg hg' N.subtype N.subtype_injective (fun _ => rfl) hd (fun _ => rfl)
  exact untwist_at_place hc d _ eq hy x hx' z he
