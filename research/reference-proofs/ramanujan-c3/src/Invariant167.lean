import Extend167
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology Set
open scoped Classical
noncomputable section
variable {r : ℕ} {I J W : Type} [Fintype W]


def coordRing (r : ℕ) : Subalgebra ℂ (SatTorus r → ℂ) where
  carrier := (laurent r : Set (SatTorus r → ℂ))
  mul_mem' := fun hf hg => laurent_mul hf hg
  add_mem' := fun hf hg => (laurent r).add_mem hf hg
  algebraMap_mem' := fun c => laurent_const c

variable [Group W]
namespace WeylAction
variable (P : WeylAction r W)

def fixedRing : Subalgebra ℂ (coordRing r) where
  carrier := {f | ∀ w x, f.val (P.act w x) = f.val x}
  mul_mem' := by
    intro f g hf hg w x
    exact congrArg₂ (· * ·) (hf w x) (hg w x)
  add_mem' := by
    intro f g hf hg w x
    exact congrArg₂ (· + ·) (hf w x) (hg w x)
  algebraMap_mem' := fun _ _ _ => rfl

@[instance_reducible] def onRing (hm : P.MonomialAction) : MulSemiringAction W (coordRing r) where
  smul w f := ⟨fun x => f.val (P.act w⁻¹ x),P.pull_laurent hm w⁻¹ f.property⟩
  one_smul f := Subtype.ext (funext fun x => by change f.val (P.act (1:W)⁻¹ x) = f.val x; rw [inv_one,P.one])
  mul_smul w v f := Subtype.ext (funext fun x => by change f.val (P.act (w*v)⁻¹ x) = f.val (P.act v⁻¹ (P.act w⁻¹ x)); rw [mul_inv_rev,P.mul])
  smul_add _ _ _ := rfl
  smul_zero _ := rfl
  smul_mul _ _ _ := rfl
  smul_one _ := rfl

theorem fixed_integral (hm : P.MonomialAction) : Algebra.IsIntegral P.fixedRing (coordRing r) := by
  let : MulSemiringAction W (coordRing r) := P.onRing hm
  have : Algebra.IsInvariant P.fixedRing (coordRing r) W := by
    constructor
    intro f hf
    refine ⟨⟨f,fun w x => ?_⟩,rfl⟩
    have h : f.val (P.act (w⁻¹)⁻¹ x) = f.val x := congrFun (congrArg Subtype.val (hf w⁻¹)) x
    rwa [inv_inv] at h
  exact Algebra.IsInvariant.isIntegral _ _ W
#print axioms fixed_integral
