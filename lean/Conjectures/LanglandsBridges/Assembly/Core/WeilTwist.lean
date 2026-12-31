import Conjectures.LanglandsBridges.Assembly.Core.LocalRoutes
import Conjectures.LanglandsBridges.V2SatakeLiftIndependence
import Conjectures.LanglandsBridges.DanusComplexSmallSubgroups
open Conjectures.LanglandsBridges
namespace LiuInput
noncomputable section
variable {W G H : Type} [Group W] [Group G] [Group H]
    (α : W →* MulAut G) (β : W →* MulAut H)
    (r : SemidirectProduct G W α →* SemidirectProduct H W β)

abbrev ImageGroup := SemidirectProduct H β.range β.range.subtype

def projection : SemidirectProduct H W β →* ImageGroup β :=
  SemidirectProduct.map (MonoidHom.id H) β.rangeRestrict (fun _ => rfl)

def twist : W →* ImageGroup β :=
  ((projection β).comp r).comp SemidirectProduct.inr

def kernel : Subgroup W := α.ker ⊓ (twist α β r).ker

theorem in_kernel (hr : ∀ x, (r x).right = x.right) (w : W) :
    w ∈ kernel α β r ↔ α w = 1 ∧ β w = 1 ∧ (r ⟨1,w⟩).left = 1 := by
  have h : (twist α β r w).right = β.rangeRestrict w := congrArg β.rangeRestrict (hr ⟨1,w⟩)
  constructor
  · rintro ⟨ha,ht⟩
    change twist α β r w = 1 at ht
    rw [ht] at h
    exact ⟨ha,congrArg Subtype.val h.symm,congrArg SemidirectProduct.left ht⟩
  · rintro ⟨ha,hb,hc⟩
    exact ⟨ha,SemidirectProduct.ext hc (h.trans (Subtype.ext hb))⟩

variable [TopologicalSpace W] [TopologicalSpace H]
theorem small_open {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
    (π : H →* A) (hp : Continuous π) (hi : Function.Injective π)
    (hr : ∀ x, (r x).right = x.right)
    (hc : Continuous fun w => (r ⟨1,w⟩).left)
    (ha : IsOpen (α.ker : Set W)) (hb : IsOpen (β.ker : Set W)) :
    ∃ O : Set W, IsOpen O ∧ 1 ∈ O ∧
      ∀ I : Subgroup W, (I : Set W) ⊆ O → I ≤ kernel α β r := by
  obtain ⟨ho,h1,hsmall⟩ := DanusComplexSmallSubgroups H A π hp hi
  let t (w : W) := (r ⟨1,w⟩).left
  have h : t 1 = 1 := congrArg SemidirectProduct.left (map_one r)
  refine ⟨_,ha.inter (hb.inter (ho.preimage hc)),⟨α.ker.one_mem,β.ker.one_mem,?_⟩,?_⟩
  · change ‖π (t 1) - 1‖ < (1/2 : ℝ)
    rw [h]
    exact h1
  intro I hI
  let f : I →* H := {
    toFun := fun i => t i.val
    map_one' := h
    map_mul' := by
      intro i j
      have e : (⟨1,(i*j).val⟩ : SemidirectProduct G W α) =
        ⟨1,i.val⟩ * ⟨1,j.val⟩ := map_mul SemidirectProduct.inr i.val j.val
      have he : β i.val = 1 := (hI i.property).2.1
      unfold t
      rw [e,map_mul,SemidirectProduct.mul_left,hr]
      simp [he] }
  have hf : f.range = ⊥ := hsmall _ (by
    rintro _ ⟨i,rfl⟩
    exact (hI i.property).2.2)
  intro w hw
  refine (in_kernel α β r hr w).mpr ⟨(hI hw).1,(hI hw).2.1,?_⟩
  have hm : t w ∈ f.range := ⟨⟨w,hw⟩,rfl⟩
  rw [hf] at hm
  exact hm
end
end LiuInput
#print axioms LiuInput.small_open
