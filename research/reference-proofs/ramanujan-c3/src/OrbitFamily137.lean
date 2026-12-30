import ClosedOrbit137
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels
variable {n : ℕ} (B : DualFrame W (Fin m → ℂ)) (U : Set (End ℂ (Fin m → ℂ))ˣ) (k : Fin n → Kind m)

variable [TopologicalSpace (End ℂ (Fin m → ℂ))ˣ] [IsTopologicalGroup (End ℂ (Fin m → ℂ))ˣ]
def build (hc : ∀ l : Dual ℂ (End ℂ (Fin m → ℂ)), Continuous fun u : (End ℂ (Fin m → ℂ))ˣ => l u.val)
    (K : Set B.G) (hk : IsCompact K) : ModelSpace.Family K (point B U k) where
  compact := hk
  cont := point_cont B U k
  fibers := closed_fiber hc B
  coeff l := (hc l).comp continuous_subtype_val
  N x := conjMap x.val.2.val (k x.val.1).N
  tangent x := orbit_tangent _ _ B.J x.property
  exp _ := orbit_exp _ _
  inside x := x.property
  alg _ := orbit_regular _ _

def FiniteModels (D : WeilFrame W) (B : DualFrame W (Fin m → ℂ)) : Prop :=
  ∃ (_ : TopologicalSpace (End ℂ (Fin m → ℂ))ˣ) (_ : IsTopologicalGroup (End ℂ (Fin m → ℂ))ˣ) (_ : T2Space (End ℂ (Fin m → ℂ))ˣ),
    (∀ l : Dual ℂ (End ℂ (Fin m → ℂ)), Continuous fun u : (End ℂ (Fin m → ℂ))ˣ => l u.val) ∧
    ∃ (K : Set B.G) (U : Set (End ℂ (Fin m → ℂ))ˣ) (n : ℕ) (k : Fin n → Kind m),
      IsCompact K ∧ IsCompact U ∧
      ∀ (Q : LocalWD D B) (φ : W × SL →* B.G), Completes Q φ → BoundedWeil (B := B) φ →
        ∃ (g : B.G) (i : Fin n) (u : U), g.val ∈ B.J ∧ (∀ w, g * φ (w,1) * g⁻¹ ∈ K) ∧
          ∀ s, (g * φ (1,s) * g⁻¹).val = orbitMap (k i) u.val s

omit [TopologicalSpace (End ℂ (Fin m → ℂ))ˣ] [IsTopologicalGroup (End ℂ (Fin m → ℂ))ˣ] in
theorem simultaneous {B : DualFrame W (Fin m → ℂ)} (h : FiniteModels D B) : SimultaneousModels D B := by
  obtain ⟨t,ht,h₂,hc,K,U,n,k,hk,hu,ha⟩ := h
  refine ⟨inferInstance,inferInstance,inferInstance,locus B U k,inferInstance,
    isCompact_iff_compactSpace.mp (compact_locus B U k hc hu),K,point B U k,build B U k hc K hk,?_⟩
  intro Q φ he hb
  obtain ⟨g,i,u,hg,hw,hs⟩ := ha Q φ he hb
  have hx : (i,u) ∈ locus B U k := by
    intro s
    change orbitMap (k i) u.val s ∈ B.J
    rw [← hs]
    exact B.J.mul_mem (B.J.mul_mem hg (he.2.1 s)) (B.J.inv_mem hg)
  exact ⟨g,⟨(i,u),hx⟩,hg,hw,fun s => Subtype.ext (hs s)⟩

#print axioms simultaneous
