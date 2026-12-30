import WDLabel
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Field Integration
variable {A V : Type} [Group A] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ A V}

theorem projection_commutes {N M : Submodule ℂ V}
    (hn : StableAt ρ N) (hm : StableAt ρ M) (e : IsCompl N M) (a : A) :
    Commute (N.projection M e) (ρ a) := by
  apply LinearMap.ext
  intro x
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (show x ∈ N ⊔ M by rw [e.sup_eq_top];trivial)
  change N.projection M e (ρ a (u+v)) = ρ a (N.projection M e (u+v))
  rw [map_add,map_add,map_add (N.projection M e) u,
    Submodule.projection_apply_of_mem_left e hu,Submodule.projection_apply_of_mem_right e hv,
    Submodule.projection_apply_of_mem_left e (hn a _ hu),
    Submodule.projection_apply_of_mem_right e (hm a _ hv),add_zero,add_zero]

theorem stable_of_projector {N M : Submodule ℂ V} (e : IsCompl N M) (T : End ℂ V)
    (h : Commute (N.projection M e) T) (x : V) (hx : x ∈ N) : T x ∈ N := by
  have he := congrArg (fun f : End ℂ V => f x) h.eq
  change N.projection M e (T x) = T (N.projection M e x) at he
  rw [Submodule.projection_apply_of_mem_left e hx] at he
  exact he ▸ Submodule.projection_apply_mem e (T x)
variable {F : Type} [Field F] {m : ℕ} {B : MatrixFrame F m}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
    (s : GlobalLabel F ℓ ι B) {v : Ramanujan.Place F} (p : PlaceLift v)
    (t : TameSystem p ℓ) (P : LocalWD p.frame (localDual B p))


theorem stable_restriction (h : WDRestriction s p t P)
    (L : Submodule ℂ (Fin m → ℂ)) (hl : StableAt (labelAction s) L) :
    (∀ x ∈ L, P.N x ∈ L) ∧ ∀ w, ∀ x ∈ L, (P.r w).val.val x ∈ L := by
  obtain ⟨M,hm,e⟩ := stable_complement (labelAction s) s.semisimple L hl
  have c := restriction_commutes s p t P h _ (projection_commutes hl hm e)
  exact ⟨stable_of_projector e _ c.1,fun w => stable_of_projector e _ (c.2 w)⟩
