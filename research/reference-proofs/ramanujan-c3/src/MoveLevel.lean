import FamilyGenerated
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel
noncomputable section
variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]

def moveLevel (K : BundleLevel A) (a : A) : BundleLevel A where
  group := K.group.comap (MulAut.conj a⁻¹).toMonoidHom
  op := by
    change IsOpen ((fun g => a⁻¹*g*(a⁻¹)⁻¹) ⁻¹' (K.group : Set A))
    exact K.op.preimage (by fun_prop)
  compact := by
    have e : ((fun g => a⁻¹*g*(a⁻¹)⁻¹) ⁻¹' (K.group : Set A)) =
        (fun g => a*g*a⁻¹) '' (K.group : Set A) := by
      ext g
      constructor
      · intro h
        exact ⟨_,h,by simp [mul_assoc]⟩
      · rintro ⟨x,hx,rfl⟩
        simpa [Set.mem_preimage,mul_assoc] using hx
    change IsCompact ((fun g => a⁻¹*g*(a⁻¹)⁻¹) ⁻¹' (K.group : Set A))
    rw [e]
    exact K.compact.image (show Continuous (fun g => a*g*a⁻¹) by fun_prop)

theorem move_periodic (Γ Ξ : Subgroup A) (K : BundleLevel A) (a : A)
    (f : A → ℂ) (hf : PeriodicLevel Γ Ξ K.group f) :
    PeriodicLevel Γ Ξ (moveLevel K a).group (fun g => f (g*a)) := by
  constructor
  · intro c hc b hb g u hu
    have h : a⁻¹*u*(a⁻¹)⁻¹ ∈ K.group := hu
    simpa [mul_assoc] using hf.1 c hc b hb (g*a) _ h
  · obtain ⟨s,hs,h⟩ := hf.2
    refine ⟨_,hs.image (fun t => t*a⁻¹),?_⟩
    intro g hg
    obtain ⟨c,hc,b,hb,t,ht,u,hu,e⟩ := h (g*a) hg
    refine ⟨c,hc,b,hb,_,⟨t,ht,rfl⟩,a*u*a⁻¹,?_,?_⟩
    · change a⁻¹*(a*u*a⁻¹)*(a⁻¹)⁻¹ ∈ K.group
      simpa [mul_assoc]
    · simpa [mul_assoc] using congrArg (fun z => z*a⁻¹) e
