import Conjectures.LanglandsBridges.Assembly.Core.InputPlaces
import Conjectures.LanglandsBridges.V2EffectiveFrobeniusFiber
open Conjectures.LanglandsBridges
noncomputable section
namespace LiuInput
variable {H D : Type} [Group H] [Group D] (β : D →* MulAut H)

theorem fibre [Finite D] :
    Function.Surjective (projection β) ∧
    (∀ d, Set.BijOn (projection β) {x | x.right = d} {y | y.right = β.rangeRestrict d}) ∧
    ∀ x y : SemidirectProduct H D β, x.right = y.right →
      ∀ h : H, (projection β y = projection β ⟨h,1⟩ * projection β x *
        (projection β ⟨h,1⟩)⁻¹ ↔ y = (⟨h,1⟩ : SemidirectProduct H D β) * x *
          (⟨h,1⟩ : SemidirectProduct H D β)⁻¹) := by
  have he : β.rangeRestrict.ker = β.ker := by
    ext d
    exact ⟨fun h => congrArg Subtype.val (show β.rangeRestrict d = 1 from h),
      fun h => show β.rangeRestrict d = 1 from Subtype.ext h⟩
  obtain ⟨p,hp,_,h,hd,hx⟩ := V2EffectiveFrobeniusFiber H D β.range β β.range.subtype
    β.rangeRestrict β.rangeRestrict_surjective he rfl
  have eq : p = projection β := MonoidHom.ext fun x =>
    SemidirectProduct.ext (h x).1 (h x).2
  subst p
  exact ⟨hp,hd,hx⟩

variable [TopologicalSpace H] [TopologicalSpace β.range] [DiscreteTopology β.range]

@[instance_reducible] def productTopology : TopologicalSpace (ImageGroup β) :=
  TopologicalSpace.induced (fun x => (x.left,x.right)) inferInstance

attribute [local instance] productTopology

theorem hausdorff [T2Space H] : T2Space (ImageGroup β) := by
  have he : Topology.IsEmbedding (fun x : ImageGroup β => (x.left,x.right)) :=
    ⟨⟨rfl⟩,fun _ _ h => SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h)⟩
  exact he.t2Space

def fromWeil {W : Type} [Group W] (d : W →* D) :
    SemidirectProduct H W (β.comp d) →* SemidirectProduct H D β :=
  SemidirectProduct.map (MonoidHom.id H) d (fun _ => rfl)

end LiuInput
#print axioms LiuInput.fibre
#print axioms LiuInput.hausdorff
