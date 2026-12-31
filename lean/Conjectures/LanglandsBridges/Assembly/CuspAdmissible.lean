import Conjectures.LanglandsBridges.Assembly.CuspDomain
namespace V1Assembly.TraceRoute
open MeasureTheory Conjectures.LanglandsBridges
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
def Invariants (A : Submodule ℂ (G → ℂ)) (L : Subgroup G) : Submodule ℂ (G → ℂ) where
  carrier := {y | y ∈ A ∧ ∀ a ∈ L, ∀ x, y (x*a) = y x}
  zero_mem' := ⟨A.zero_mem,by simp⟩
  add_mem' := by
    rintro f g ⟨hf,h⟩ ⟨hg,k⟩
    exact ⟨A.add_mem hf hg,fun a ha x => by simp [h a ha,k a ha]⟩
  smul_mem' := by
    rintro c f ⟨hf,h⟩
    exact ⟨A.smul_mem c hf,fun a ha x => by simp [h a ha]⟩

def QuotientVolume (Δ : Subgroup G) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y)
    (_ : MeasurableSpace Y) (_ : BorelSpace Y) (p : G → Y) (μ : Measure Y)
    (_ : IsFiniteMeasureOnCompacts μ) (_ : Measure.IsOpenPosMeasure μ)
    (R : G → Y → Y), Topology.IsQuotientMap p ∧
    (∀ x y, p x = p y ↔ x*y⁻¹ ∈ Δ) ∧ (∀ g, MeasurePreserving (R g) μ μ) ∧
    ∀ g x, R g (p x) = p (x*g)

theorem CuspDomain.pairing {Δ J : Subgroup G} {f : G → ℂ}
    (dom : CuspDomain Δ f) (vol : QuotientVolume Δ) (ho : IsOpen (J : Set G))
    (hc : IsCompact (J : Set G)) (left : ∀ a ∈ Δ, ∀ x, f (a*x) = f x)
    (fix : ∀ a ∈ J, ∀ x, f (x*a) = f x) (cf : Continuous f) :
    (∀ h ∈ orbit f, Continuous h ∧ (∀ a ∈ Δ, ∀ x, h (a*x) = h x) ∧ SupportMod Δ h) ∧
    ∃ P : orbit f →ₛₗ[starRingEnd ℂ] Module.Dual ℂ (orbit f),
    (∀ x : orbit f, x ≠ 0 → 0 < (P x x).re) ∧
    (∀ x y, P x y = star (P y x)) ∧
    (∀ g (x y u z : orbit f), u.val = (fun a => x.val (a*g)) →
      z.val = (fun a => y.val (a*g)) → P u z = P x y) := by
  obtain ⟨B,b⟩ := dom.uniform ho left
  have hf : f ∈ orbit f := Submodule.subset_span ⟨1,by simp⟩
  have sup := finiteSupportMod Δ J hc f B (by
    intro x hx
    obtain ⟨a,ha,y,hy,j,hj,e⟩ := b f hf fix x hx
    exact ⟨⟨a,ha⟩,y,hy,j,hj,e⟩)
  have all := cyclicSupport Δ 1 f cf (fun t x => by simp [left _ t.property]) sup
  obtain ⟨Y,_,_,_,_,p,μ,_,_,R,q,rel,mp,act⟩ := vol
  obtain ⟨P,pos,sym,scale,_⟩ := BridgeV2CentralPeterssonPairing G Y Δ p μ R 1 1
    (orbit f) q rel mp act (by exact continuous_const) (by simp) all
  refine ⟨?_,P,pos,sym,?_⟩
  · intro h hh
    exact ⟨(all h hh).1,fun a ha x => by simpa using (all h hh).2.1 ⟨a,ha⟩ x,(all h hh).2.2⟩
  intro g x y u z hu hz
  simpa using scale g x y u z hu hz

theorem CuspDomain.admissible {Δ : Subgroup G} {f : G → ℂ}
    (dom : CuspDomain Δ f) (left : ∀ a ∈ Δ, ∀ x, f (a*x) = f x)
    (law : ∀ h ∈ orbit f, ∀ a ∈ Δ, ∀ x, h (a*x) = h x)
    (A : Submodule ℂ (G → ℂ)) (inc : A ≤ orbit f) (L : Subgroup G)
    (ho : IsOpen (L : Set G)) : FiniteDimensional ℂ (Invariants A L) := by
  obtain ⟨B,b⟩ := dom.uniform ho left
  let ev : Invariants A L →ₗ[ℂ] (↥B → ℂ) := {
    toFun := fun h t => h.val t.val
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  apply FiniteDimensional.of_injective ev
  apply (injective_iff_map_eq_zero ev).mpr
  intro h hz
  apply Subtype.ext
  funext x
  change h.val x = 0
  by_contra hn
  have hh := inc h.property.1
  obtain ⟨a,ha,y,hy,j,hj,rfl⟩ := b h.val hh h.property.2 x hn
  apply hn
  rw [h.property.2 j hj,law _ hh a ha]
  exact congrFun hz ⟨y,hy⟩
#print axioms CuspDomain.pairing
#print axioms CuspDomain.admissible
end V1Assembly.TraceRoute
