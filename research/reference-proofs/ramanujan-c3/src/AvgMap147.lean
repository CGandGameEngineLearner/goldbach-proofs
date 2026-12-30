import Intertwine147
namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

open Averaging
variable {A : Type} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]
  {J : Subgroup Aˣ} (P : A →ₗ[ℂ] A) (b : Dual ℂ (regularTuples J 1))

def adFunctional (x : A) : Dual ℂ (Dual ℂ A) where
  toFun l := b (averagedRead J P l x)
  map_add' := by
    intro l k
    rw [← map_add]
    rfl
  map_smul' := by
    intro c l
    rw [RingHom.id_apply,← map_smul]
    rfl

def avgRetraction : A →ₗ[ℂ] A where
  toFun x := (Module.evalEquiv ℂ _).symm (adFunctional P b x)
  map_add' := by
    intro x y
    rw [← map_add]
    congr 1
    apply LinearMap.ext
    intro l
    change b (averagedRead J P l (x+y)) = b (averagedRead J P l x) + b (averagedRead J P l y)
    rw [map_add,map_add]
  map_smul' := by
    intro c x
    rw [RingHom.id_apply,← map_smul]
    congr 1
    apply LinearMap.ext
    intro l
    change b (averagedRead J P l (c • x)) = c • b (averagedRead J P l x)
    rw [map_smul,map_smul]

theorem eval_ret (x : A) (l : Dual ℂ A) :
    l (avgRetraction P b x) = b (averagedRead J P l x) :=
  Module.apply_evalEquiv_symm_apply ℂ _ l (adFunctional P b x)

theorem equiv_ret (hi : ∀ g : J, ∀ f, b (doubleShift g 1 f) = b f)
    (g : J) (x : A) :
    avgRetraction P b (Integration.conjMap g.val x) =
      Integration.conjMap g.val (avgRetraction P b x) := by
  apply (Module.evalEquiv ℂ A).injective
  apply LinearMap.ext
  intro l
  change l (avgRetraction P b _) = (l.comp (Integration.conjMap g.val)) (avgRetraction P b x)
  rw [eval_ret,eval_ret,← hi g (averagedRead J P l _)]
  apply congrArg b
  apply Subtype.ext
  funext y
  change l (Integration.conjMap (g*y 0*1).val (P (Integration.conjMap ((g*y 0*1).val⁻¹)
    (Integration.conjMap g.val x)))) =
      l (Integration.conjMap g.val (Integration.conjMap (y 0).val (P (Integration.conjMap (y 0).val⁻¹ x))))
  rw [mul_one,Subgroup.coe_mul,_root_.mul_inv_rev,Integration.conj_mul,_root_.mul_assoc,inv_mul_cancel,
    mul_one,Integration.conj_mul]

#print axioms equiv_ret
