
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.Excursion.Coordinate
import Mathlib.RepresentationTheory.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.RingTheory.TensorProduct.Finite

noncomputable section
namespace LFInfra.Excursion
open TensorProduct
universe u
variable {K : Type u} {D Γ H : Type*} [Field K] [Group D] [Group Γ]
variable [AddCommGroup H] [Module K H] {I J : Type}

/-- The auxiliary leg none is evaluated at the identity. It converts bi-invariant
coefficients on I plus one leg into conjugation invariants on I. -/
structure Coefficient (K : Type u) (D : Type*) [Field K] [Group D] (I : Type) where
  W : ModuleCat.{u} K
  finite : Module.Finite K W
  dual : Representation K (Option I → D) W
  x : W
  ξ : W →ₗ[K] K
  fixed : ∀ g, dual (fun _ => g) x = x
  cofixed : ∀ g v, ξ (dual (fun _ => g) v) = ξ v

def anchor {A : Type*} [Monoid A] : (I → A) →* (Option I → A) where
  toFun z i := i.elim 1 z
  map_one' := by funext i; cases i <;> rfl
  map_mul' a b := by funext i; cases i <;> simp

namespace Coefficient
variable (c : Coefficient K D I) (d : Coefficient K D J)

def create := LinearMap.toSpanSingleton K c.W c.x
def annihilate := c.ξ

def value (z : I → D) := c.ξ (c.dual (anchor z) c.x)

theorem invariant (z : I → D) (g : D) :
    c.value (fun i => g * z i * g⁻¹) = c.value z := by
  have h : anchor (fun i => g * z i * g⁻¹) =
      (fun _ => g) * anchor z * (fun _ => g⁻¹) := by
    funext i
    cases i <;> simp [anchor]
  unfold value
  rw [h, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, c.fixed, c.cofixed]

abbrev move (ζ : I → J) : Coefficient K D J where
  W := c.W
  finite := c.finite
  dual := c.dual.comp (MonoidHom.pi fun i => Pi.evalMonoidHom (fun _ => D) (i.map ζ))
  x := c.x
  ξ := c.ξ
  fixed := c.fixed
  cofixed := c.cofixed

lemma value_move (ζ : I → J) (z : J → D) : (c.move ζ).value z = c.value (z ∘ ζ) := by
  change c.ξ (c.dual (fun i => anchor z (i.map ζ)) c.x) = _
  rw [show (fun i => anchor z (i.map ζ)) = anchor (z ∘ ζ) by funext i; cases i <;> rfl]
  rfl

abbrev tensor (e : Coefficient K D I) : Coefficient K D I where
  W := ModuleCat.of K (c.W ⊗[K] e.W)
  finite := by
    have := c.finite
    have := e.finite
    exact inferInstanceAs (Module.Finite K (c.W ⊗[K] e.W))
  dual := c.dual.tprod e.dual
  x := c.x ⊗ₜ e.x
  ξ := (TensorProduct.lid K K).toLinearMap.comp (TensorProduct.map c.ξ e.ξ)
  fixed g := by
    change TensorProduct.map (c.dual _) (e.dual _) (c.x ⊗ₜ e.x) = c.x ⊗ₜ e.x
    rw [map_tmul, c.fixed, e.fixed]
  cofixed g v := by
    change (TensorProduct.lid K K) (TensorProduct.map c.ξ e.ξ
      (TensorProduct.map (c.dual _) (e.dual _) v)) = (TensorProduct.lid K K) (TensorProduct.map c.ξ e.ξ v)
    induction v using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp only [map_tmul, c.cofixed, e.cofixed]

lemma value_tensor (e : Coefficient K D I) (z : I → D) :
    (c.tensor e).value z = c.value z * e.value z := by
  change (TensorProduct.lid K K) (TensorProduct.map c.ξ e.ξ
      (TensorProduct.map (c.dual _) (e.dual _) (c.x ⊗ₜ e.x))) = _
  rw [map_tmul, map_tmul, lid_tmul]
  rfl

abbrev union : Coefficient K D (I ⊕ J) := (c.move Sum.inl).tensor (d.move Sum.inr)

lemma value_union (z : I ⊕ J → D) :
    (c.union d).value z = c.value (z ∘ Sum.inl) * d.value (z ∘ Sum.inr) := by
  rw [union, value_tensor, value_move, value_move]

variable (H) in
def C : H →ₗ[K] H ⊗[K] c.W := (TensorProduct.mk K H c.W).flip c.x
variable (H) in
def A : H ⊗[K] c.W →ₗ[K] H :=
  (TensorProduct.rid K H).toLinearMap.comp (c.ξ.lTensor H)

lemma A_tmul (v : H) (x : c.W) : c.A H (v ⊗ₜ x) = c.ξ x • v := by
  simp [A]

variable (H) in
def insert : H ⊗[K] d.W →ₗ[K] H ⊗[K] (c.W ⊗[K] d.W) :=
  (TensorProduct.mk K c.W d.W c.x).lTensor H

variable (H) in
def contract : H ⊗[K] (c.W ⊗[K] d.W) →ₗ[K] H ⊗[K] c.W :=
  ((TensorProduct.rid K c.W).toLinearMap.comp (d.ξ.lTensor c.W)).lTensor H

lemma insert_C (v : H) : c.insert H d (d.C H v) = (c.union d).C H v := by
  change TensorProduct.map LinearMap.id _ (v ⊗ₜ d.x) = v ⊗ₜ (c.x ⊗ₜ d.x)
  rw [map_tmul]
  rfl

lemma contract_tmul (v : H) (x : c.W) (y : d.W) :
    c.contract H d (v ⊗ₜ (x ⊗ₜ y)) = v ⊗ₜ (d.ξ y • x) := by
  simp [contract]

lemma contract_insert (v : H ⊗[K] d.W) :
    c.contract H d (c.insert H d v) = c.C H (d.A H v) := by
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    rw [A_tmul]
    change c.contract H d (TensorProduct.map LinearMap.id _ (x ⊗ₜ y)) = _
    rw [map_tmul]
    change c.contract H d (x ⊗ₜ (c.x ⊗ₜ y)) = (d.ξ y • x) ⊗ₜ c.x
    rw [contract_tmul, smul_tmul]

lemma A_contract (v : H ⊗[K] (c.W ⊗[K] d.W)) :
    c.A H (c.contract H d v) = (c.union d).A H v := by
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
    | tmul a b =>
      rw [contract_tmul, A_tmul, map_smul]
      refine Eq.trans ?_ ((c.union d).A_tmul x (a ⊗ₜ b)).symm
      change (d.ξ b * c.ξ a) • x =
        (TensorProduct.lid K K) (TensorProduct.map c.ξ d.ξ (a ⊗ₜ b)) • x
      rw [map_tmul, lid_tmul, smul_eq_mul, mul_comm]

end Coefficient
end LFInfra.Excursion
