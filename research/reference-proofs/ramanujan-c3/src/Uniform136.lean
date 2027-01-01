import ModelCover136
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}

namespace ModelSpace
open Reynolds
variable {X : Type} [TopologicalSpace X] [TopologicalSpace B.G]
  (K : Set B.G) (j : X → SL →* B.G)
variable (a : valid K j)

end ModelSpace
open ModelSpace
def SimultaneousModels (D : WeilFrame W) (B : DualFrame W (Fin m → ℂ)) : Prop :=
  ∃ (_ : TopologicalSpace B.G) (_ : IsTopologicalGroup B.G) (_ : T2Space B.G)
    (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
    (K : Set B.G) (j : X → SL →* B.G) (_ : Family K j),
    ∀ (Q : LocalWD D B) (φ : W × SL →* B.G), Completes Q φ → BoundedWeil (B := B) φ →
      ∃ (g : B.G) (x : X), g.val ∈ B.J ∧ (∀ w, g * φ (w,1) * g⁻¹ ∈ K) ∧
        ∀ s, g * φ (1,s) * g⁻¹ = j x s

theorem uniform_models (hm : SimultaneousModels D B) : UniformFamily D B := by
  obtain ⟨t,ht,h₂,X,tx,hx,K,j,H,h⟩ := hm
  refine ⟨t,ht,h₂,X,tx,hx,K,j,H,?_⟩
  rintro Q ⟨φ,hc,hb⟩
  obtain ⟨g,x,hg,hk,hj⟩ := h Q φ hc hb
  let _ := B.groupDelta
  let c := (MulAut.conj g).toMonoidHom
  have hr (w : W) : B.proj ((c.comp Q.r) w) = B.action w := by
    change B.proj (g * Q.r w * g⁻¹) = _
    rw [map_mul,map_mul,map_inv,(B.kernel _).mpr hg,Q.overAction,one_mul,inv_one,mul_one]
  have he (w : W) : (c.comp φ) (w,diagonal (D.half w)) = (c.comp Q.r) w := by
    rw [MonoidHom.comp_apply,hc.1.1];rfl
  obtain ⟨u,hu⟩ := admits K j D (c.comp Q.r) hr (c.comp φ) he hk x hj (H.inside x)
  refine ⟨u,(jointValue_conj Q.r (slice K j u H D).r g hg ?_).symm⟩
  intro w
  change (c.comp Q.r) w = product K j u (w,diagonal (D.half w))
  rw [hu,he]

#print axioms uniform_models
