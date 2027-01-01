import Conjectures.LanglandsBridges.Assembly.CentralCharacter
import Conjectures.LanglandsBridges.BridgeV2CentralPeterssonPairing
import Conjectures.LanglandsBridges.BridgeV2CuspidalQuotientSection
namespace V1Assembly
open LiuAssembly LiuSynthesis MeasureTheory Conjectures.LanglandsBridges
set_option maxHeartbeats 5200000
variable {G W I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup W] [Module ℂ W]

def CentralVolume (Δ : Subgroup G) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y)
    (_ : MeasurableSpace Y) (_ : BorelSpace Y) (p : G → Y) (μ : Measure Y)
    (_ : IsFiniteMeasureOnCompacts μ) (_ : Measure.IsOpenPosMeasure μ)
    (R : G → Y → Y), Topology.IsQuotientMap p ∧
    (∀ x y, p x = p y ↔ x*y⁻¹ ∈ Δ) ∧ (∀ g, MeasurePreserving (R g) μ μ) ∧
    ∀ g x, R g (p x) = p (x*g)

def CuspLift (Γ J : Subgroup G) (n : I → ℕ) (p : ∀ i, Fin (n i) → G) (c : I → ℂ)
    (f : G → ℂ) (V : Submodule ℂ (G → ℂ))
    (π : Representation ℂ G W) (q : V →ₗ[ℂ] W) (v : W) : Prop :=
  ∀ (D : Type) (d : D → RadicalData Γ) (ho : IsOpen (J : Set G)),
    (∀ i, (d i).average J ho f = 0) →
    ∀ (Ξ : Subgroup G) (b : G →* ℂˣ), CentralVolume (Γ ⊔ Ξ) → Continuous b →
    (∀ γ ∈ Γ, ‖(b γ : ℂ)‖ = 1) →
    (∀ z ∈ Ξ, ∃ c : ℂˣ, ‖(c : ℂ)‖ = ‖(b z : ℂ)‖ ∧ ∀ x, f (z*x) = (c : ℂ) * f x) →
    (∃ B : Finset G, ∀ x, f x ≠ 0 → ∃ t : ↥(Γ ⊔ Ξ), ∃ y ∈ B, ∃ j ∈ J, x = t.val*y*j) →
    ∃ s : W →ₗ[ℂ] V,
      (∀ w, q (s w) = w) ∧
      (∀ g w, (s (π g w)).val = rightTranslate G g (s w).val) ∧
      let A := LinearMap.range (V.subtype.comp s)
      A ≤ periodKernel (fun i => (d i).period) ∧
      (∀ h ∈ A, ∀ g, rightTranslate G g h ∈ A) ∧
      (∀ h ∈ A, h ≠ 0 → Submodule.span ℂ (Set.range fun g => rightTranslate G g h) = A) ∧
      (s v).val ≠ 0 ∧ (∀ j ∈ J, rightTranslate G j (s v).val = (s v).val) ∧
      (∀ i, ∑ j, rightTranslate G (p i j) (s v).val = c i • (s v).val)

theorem cuspLift (Γ J : Subgroup G) (n : I → ℕ) (p : ∀ i, Fin (n i) → G) (c : I → ℂ)
    (f : G → ℂ) (nz : f ≠ 0) (hf : f ∈ smoothQuotient Γ)
    (hc : IsCompact (J : Set G)) (boundary : BoundaryTest Γ J n p f c) :
    let V := Submodule.span ℂ (Set.range fun a => rightTranslate G a f)
    (∀ y ∈ V, ∃ L : Subgroup G, IsOpen (L : Set G) ∧ IsCompact (L : Set G) ∧
      ∀ a ∈ L, rightTranslate G a y = y) →
    (∀ L : Subgroup G, IsOpen (L : Set G) → IsCompact (L : Set G) →
      ∃ B : Submodule ℂ (G → ℂ), FiniteDimensional ℂ B ∧
        ∀ y, Iff (y ∈ B) (y ∈ V ∧ ∀ a ∈ L, rightTranslate G a y = y)) →
    ∀ (π : Representation ℂ G W) (q : V →ₗ[ℂ] W) (v : W),
    Function.Surjective q →
    (∀ g (x y : V), y.val = rightTranslate G g x.val → q y = π g (q x)) →
    (∀ x : W, x ≠ 0 → Submodule.span ℂ (Set.range fun g => π g x) = ⊤) →
    v ≠ 0 → (∀ g ∈ J, π g v = v) → (∀ i, ∑ j, π (p i j) v = c i • v) →
    CuspLift Γ J n p c f V π q v := by
  intro V sm adm π q v sur eq irr hv fix eig
  unfold CuspLift
  intro D d ho vanish Ξ b vol cb unit cent sup
  obtain ⟨Y,ty,t2,my,by',proj,μ,fin,pos,R,quot,rel,mp,act⟩ := vol
  obtain ⟨χ,hχ,law⟩ := centralCharacter Γ Ξ b f nz hf.1 unit cent
  obtain ⟨B,hB⟩ := sup
  have cont : Continuous f := by
    have hh := (hf.2.comp (fun z => z 1)).continuous
    exact (show (fun a => rightTranslate G a f 1) = f from
      funext fun a => congrArg f (one_mul a)) ▸ hh
  obtain ⟨P,hpos,sym,scale,_⟩ := BridgeV2CentralPeterssonPairing G Y (Γ ⊔ Ξ)
    proj μ R b χ V quot rel mp act cb hχ (cyclicSupport _ χ f cont law (finiteSupportMod _ J hc f B hB))
  have stable (g : G) : ∀ y ∈ V, rightTranslate G g y ∈ V := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a,rfl⟩ := hx
      exact Submodule.subset_span ⟨g*a,funext fun x => congrArg f (mul_assoc x g a).symm⟩
    | zero => simp
    | add x y _ _ h k => rw [map_add]; exact V.add_mem h k
    | smul a x _ h => rw [map_smul]; exact V.smul_mem _ h
  have le := (boundary D d ho).2.1.mpr vanish
  obtain ⟨s,hs,_,he,tail⟩ := BridgeV2CuspidalQuotientSection G W I π V _ q P
    (fun g => ‖(b g : ℂ)‖ ^ 2) v J n p c le stable sm adm hpos sym
    (fun g => pow_pos (norm_pos_iff.mpr (b g).ne_zero) _) scale sur eq irr hv fix eig
  exact ⟨s,hs,he,tail⟩
#print axioms BridgeV2CentralPeterssonPairing
#print axioms BridgeV2CuspidalQuotientSection
#print axioms cuspLift
end V1Assembly
