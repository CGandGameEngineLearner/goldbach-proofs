import DeltaCell
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel
noncomputable section
open scoped Classical
variable {A : Type} [Group A] (Γ Ξ K : Subgroup A)


theorem periodic_generated (hz : Ξ ≤ Subgroup.center A)
    (S : Submodule ℂ (A → ℂ)) (hS : ∀ t, deltaCell Γ Ξ K t ∈ S)
    (f : A → ℂ) (hf : PeriodicLevel Γ Ξ K f) : f ∈ S := by
  obtain ⟨s,hs,h⟩ := hf.2
  induction s,hs using Set.Finite.induction_on generalizing f with
  | empty =>
    have e : f = 0 := by
      funext g
      by_contra hn
      obtain ⟨_,_,_,_,_,ht,_⟩ := h g hn
      exact ht
    exact e ▸ S.zero_mem
  | @insert t s _ hs ih =>
    let q := f - f t • deltaCell Γ Ξ K t
    have hq : PeriodicLevel Γ Ξ K q :=
      (periodicSpace Γ Ξ K).sub_mem hf ((periodicSpace Γ Ξ K).smul_mem (f t)
        (delta_periodic Γ Ξ K hz t))
    have h0 : q t = 0 := by simp [q,delta_self]
    have hc (g : A) (hg : q g ≠ 0) : ¬ cell Γ Ξ K t g := by
      rintro ⟨a,ha,b,hb,u,hu,rfl⟩
      exact hg ((hq.1 a ha b hb t u hu).trans h0)
    have he : q ∈ S := by
      apply ih q hq
      intro g hg
      have hn := hc g hg
      have hn' : f g ≠ 0 := by simpa [q,deltaCell,hn] using hg
      obtain ⟨a,ha,b,hb,x,hx,u,hu,e⟩ := h g hn'
      rcases hx with rfl | hx
      · exact (hn ⟨a,ha,b,hb,u,hu,e⟩).elim
      exact ⟨a,ha,b,hb,x,hx,u,hu,e⟩
    simpa [q] using S.add_mem he (S.smul_mem (f t) (hS t))
