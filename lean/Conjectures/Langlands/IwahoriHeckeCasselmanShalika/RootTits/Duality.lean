
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.FiniteRootDatum


/-! The faithful actions on the two lattices and contragredient Weyl duality. -/
noncomputable section
namespace LFInfra.RootTits

variable {A B C : Type*} [Group A] [Group B] [Group C]

/-- Identify two faithful realizations in the same group, keeping track of their actions. -/
def sameImage (f : A →* C) (g : B →* C) (hf : Function.Injective f)
    (hg : Function.Injective g) (h : f.range = g.range) : A ≃* B :=
  (MonoidHom.ofInjective hf).trans
    ((MulEquiv.subgroupCongr h).trans (MonoidHom.ofInjective hg).symm)

theorem sameImage_apply (f : A →* C) (g : B →* C) (hf : Function.Injective f)
    (hg : Function.Injective g) (h : f.range = g.range) (a : A) :
    g (sameImage f g hf hg h a) = f a :=
  MonoidHom.apply_ofInjective_symm hg _

namespace FiniteRootDatum
open RootPairing
variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (R : FiniteRootDatum ι X Y)

/-- The action on the character lattice. -/
def onX := (Equiv.weightHom R.datum).domRestrict R.datum.weylGroup

theorem onX_injective : Function.Injective R.onX :=
  fun _ _ h => Subtype.ext (Equiv.weightHom_injective R.datum h)

/-- Inverting the contravariant action makes the cocharacter action covariant. -/
def onY : R.datum.weylGroup →* (Y ≃ₗ[ℤ] Y) where
  toFun w := (MulOpposite.unop (Equiv.coweightHom R.datum w.val))⁻¹
  map_one' := by rw [Subgroup.coe_one, map_one, MulOpposite.unop_one, inv_one]
  map_mul' a b := by
    rw [Subgroup.coe_mul, map_mul, MulOpposite.unop_mul, mul_inv_rev]

theorem onY_injective : Function.Injective R.onY :=
  fun _ _ h => Subtype.ext (Equiv.coweightHom_injective R.datum
    (MulOpposite.unop_injective (inv_injective h)))

@[simp] theorem onX_reflection (i : ι) :
    R.onX (weylGroup.ofIdx R.datum i) = R.datum.reflection i :=
  Equiv.reflection_weightEquiv _ _

@[simp] theorem onY_reflection (i : ι) :
    R.onY (weylGroup.ofIdx R.datum i) = R.datum.coreflection i := by
  change (Equiv.coweightEquiv (Equiv.reflection R.datum i))⁻¹ = _
  rw [Equiv.reflection_coweightEquiv, coreflection_inv]

theorem range_dual : R.dual.onX.range = R.onY.range := by
  let f : (Y ≃ₗ[ℤ] Y)ᵐᵒᵖ →* (Y ≃ₗ[ℤ] Y) :=
    { toFun := fun w => (MulOpposite.unop w)⁻¹
      map_one' := by simp
      map_mul' := by intros; rw [MulOpposite.unop_mul, mul_inv_rev] }
  change _ = ((f.comp (Equiv.coweightHom R.datum)).domRestrict R.datum.weylGroup).range
  rw [onX, range_weylGroup_weightHom]
  exact (range_domRestrict_weylGroup (fun i => R.onY_reflection i)).symm

/-- The canonical equivalence, constructed without faithfulness on the set of roots. -/
def dualWeyl : R.dual.datum.weylGroup ≃* R.datum.weylGroup :=
  sameImage _ _ R.dual.onX_injective R.onY_injective R.range_dual

theorem dualWeyl_action (w : R.dual.datum.weylGroup) :
    R.onY (R.dualWeyl w) = R.dual.onX w :=
  sameImage_apply _ _ _ _ _ w

@[simp] theorem dualWeyl_reflection (i : ι) :
    R.dualWeyl (weylGroup.ofIdx R.dual.datum i) = weylGroup.ofIdx R.datum i := by
  apply R.onY_injective
  rw [dualWeyl_action, onX_reflection, onY_reflection]
  rfl

end FiniteRootDatum
end LFInfra.RootTits
