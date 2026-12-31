import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Interpolation

namespace LanglandsBCKit.LocalInterfaces

/-! Linear maps of the systems of fixed vectors, compatible with all
maps of the compact generators, arise from unique intertwiners. -/

noncomputable section
namespace LanglandsBCLocal.Coset

open Representation
universe u
variable {G : Type u} [Group G] [TopologicalSpace G]
  {V Y : Type u} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]

abbrev Test (K : Level G) (ρ : Representation ℂ G V) :=
  (action K.val).IntertwiningMap ρ

abbrev Fixed (K : Level G) (ρ : Representation ℂ G V) :=
  Representation.invariants (ρ.comp K.val.toSubgroup.subtype)

theorem addDelta (K : Level G) {ρ : Representation ℂ G V} (a b : Test K ρ) :
    (a+b) (delta K.val) = a (delta K.val) + b (delta K.val) := rfl

def lift (K : Level G) (ρ : Representation ℂ G V) : Fixed K ρ →ₗ[ℂ] Test K ρ where
  toFun v := extend K.val (v := v.val) (ρ := ρ) (fun g hg => v.property ⟨g,hg⟩)
  map_add' v w := detect K.val (by
    erw [extendDelta, addDelta K, extendDelta, extendDelta]; rfl)
  map_smul' a v := detect K.val (by
    erw [extendDelta, IntertwiningMap.smul_apply, extendDelta]; rfl)

theorem liftDelta (K : Level G) (ρ : Representation ℂ G V) (v : Fixed K ρ) :
    lift K ρ v (delta K.val) = v.val := extendDelta _ _

def evaluate {ρ : Representation ℂ G V} {τ : Representation ℂ G Y}
    (x : V) : ρ.IntertwiningMap τ →ₗ[ℂ] Y where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [IsTopologicalGroup G] (X Z : SmoothRep.{u,u} G)

abbrev Probes := Σ K : Level G, Test K X.obj.ρ

theorem density (c : Nonempty (Level G))
    (T : ∀ K : Level G, Test K X.obj.ρ →ₗ[ℂ] Test K Z.obj.ρ)
    (nat : ∀ (K L : Level G) (f : Test L X.obj.ρ) (g : Test K (action L.val)),
      T K (f.comp g) = (T L f).comp g) :
    ∃! f : X.obj.ρ.IntertwiningMap Z.obj.ρ, ∀ K h, f.comp h = T K h := by
  let σ (i : Probes X) := action i.1.val
  let a : ∀ i : Probes X, (σ i).IntertwiningMap X.obj.ρ := fun i => i.2
  let b : ∀ i : Probes X, (σ i).IntertwiningMap Z.obj.ρ := fun i => T i.1 i.2
  have gen (v : X.obj.V) : v ∈ Submodule.span ℂ {w | ∃ i x, a i x = w} := by
    obtain ⟨K,f,e⟩ := represents c X v
    exact Submodule.subset_span ⟨⟨K,f⟩,delta K.val,e⟩
  have stage (K : Level G) : ∃ t : X.obj.V →ₗ[ℂ] Z.obj.V, ∀ i x,
      (∀ g ∈ K.val, σ i g x = x) → t (a i x) = b i x := by
    let t : Fixed K X.obj.ρ →ₗ[ℂ] Z.obj.V :=
      (evaluate (delta K.val)).comp ((T K).comp (lift K X.obj.ρ))
    obtain ⟨m,hm⟩ := t.exists_extend
    refine ⟨m,?_⟩
    rintro ⟨L,f⟩ x hx
    let v : Fixed K (action L.val) := ⟨x,fun g => hx g.val g.property⟩
    let y : Fixed K X.obj.ρ := ⟨f x, fun g => by
      change X.obj.ρ g.val (f x) = f x
      rw [← f.isIntertwining,show action L.val g.val x = x from hx _ g.property]⟩
    have e : lift K X.obj.ρ y = f.comp (lift K (action L.val) v) :=
      detect K.val (by rw [liftDelta, IntertwiningMap.comp_apply, liftDelta])
    change (m.comp (Fixed K X.obj.ρ).subtype) y = T L f x
    rw [hm]
    change T K (lift K X.obj.ρ y) (delta K.val) = _
    rw [e,nat,IntertwiningMap.comp_apply,liftDelta]
  obtain ⟨f,hf,huniq⟩ := interpolate a b gen c (fun i => smooth i.1.val) stage
  exact ⟨f, fun K h => hf ⟨K,h⟩, fun g hg => huniq g (fun i => hg i.1 i.2)⟩

end LanglandsBCLocal.Coset
end

end LanglandsBCKit.LocalInterfaces
