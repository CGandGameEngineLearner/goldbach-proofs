
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.Excursion.ExcursionAlgebra


noncomputable section
namespace LFInfra.Excursion
open TensorProduct
universe u
variable {K : Type u} {D Γ H : Type*} [Field K] [Group D] [Group Γ]
variable [AddCommGroup H] [Module K H] {I J : Type}

namespace ExcursionSystem
variable {O : Coordinate K D} (ρ : Γ →* D)

def push : (I → Γ) →* (Option I → D) :=
  anchor.comp (MonoidHom.pi fun i => ρ.comp (Pi.evalMonoidHom (fun _ => Γ) i))

variable (H) in
def transport (c : Coefficient K D I) : Representation K (I → Γ) (H ⊗[K] c.W) :=
  Representation.tprod 1 (c.dual.comp (push ρ))

lemma transport_tmul (c : Coefficient K D I) (z : I → Γ) (v : H) (t : c.W) :
    transport H ρ c z (v ⊗ₜ t) = v ⊗ₜ (c.dual (anchor (ρ ∘ z)) t) :=
  TensorProduct.map_tmul LinearMap.id (c.dual (anchor (ρ ∘ z))) _ _

lemma scalar_action (c : Coefficient K D I) (z : I → Γ) (v : H) :
    c.excursion (transport H ρ c) z v = c.value (ρ ∘ z) • v := by
  change c.A H (transport H ρ c z (v ⊗ₜ c.x)) = _
  rw [transport_tmul, c.A_tmul]
  rfl

private lemma restrict_anchor (ζ : I → J) (z : J → D) :
    (fun i : Option I => anchor z (i.map ζ)) = anchor (z ∘ ζ) := by
  funext i
  cases i <;> rfl

private lemma on_union (c : Coefficient K D I) (d : Coefficient K D J) (z : I ⊕ J → Γ)
    (v : H) (a : c.W) (b : d.W) :
    transport H ρ (c.union d) z (v ⊗ₜ (a ⊗ₜ b)) =
    v ⊗ₜ (c.dual (anchor (ρ ∘ z ∘ Sum.inl)) a ⊗ₜ d.dual (anchor (ρ ∘ z ∘ Sum.inr)) b) := by
  rw [transport_tmul]
  change v ⊗ₜ TensorProduct.map
    (c.dual (fun i => anchor (ρ ∘ z) (i.map Sum.inl)))
    (d.dual (fun i => anchor (ρ ∘ z) (i.map Sum.inr))) (a ⊗ₜ b) = _
  rw [map_tmul, restrict_anchor, restrict_anchor]
  rfl

private lemma insert_pure (c : Coefficient K D I) (d : Coefficient K D J) (v : H) (b : d.W) :
    c.insert H d (v ⊗ₜ b) = v ⊗ₜ (c.x ⊗ₜ b) := by
  simp [Coefficient.insert]

variable (H) in
/-- Base change of a parameter to an arbitrary spectator space. -/
def ofParameter (h : Covered O) : ExcursionSystem O Γ H where
  cover := h
  act := transport H ρ
  unit _ _ := LinearMap.ext fun v => scalar_action ρ _ _ v
  add c d z := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.add_apply, scalar_action, scalar_action, scalar_action,
      Coefficient.value_plus, Pi.add_apply, add_smul]
  descend w c d e z := by
    apply LinearMap.ext
    intro v
    rw [scalar_action, scalar_action, e, Function.comp_apply, words_map]
  right := by
    intro I J _ _ c d y v
    induction v using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x b =>
      rw [insert_pure, on_union, transport_tmul, insert_pure]
      rw [show anchor (ρ ∘ Sum.elim (1 : I → Γ) y ∘ Sum.inl) = 1 by
        funext i; cases i <;> simp [anchor], map_one]
      rfl
  left := by
    intro I J _ _ c d x v
    induction v using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul v t =>
      induction t using TensorProduct.inductionOn with
      | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
      | tmul a b =>
        rw [on_union, Coefficient.contract_tmul, Coefficient.contract_tmul, transport_tmul,
          map_smul]
        rw [show anchor (ρ ∘ Sum.elim x (1 : J → Γ) ∘ Sum.inr) = 1 by
          funext i; cases i <;> simp [anchor], map_one]
        rfl

def atOne : Module.End K K →ₐ[K] K where
  toFun f := f 1
  map_one' := rfl
  map_mul' f g := by
    change f (g 1) = f 1 * g 1
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := mul_one r

theorem extract_parameter (h : Covered O) :
    (ofParameter K ρ h).extract (atOne.comp (ofParameter K ρ h).algebra.val) =
      Pseudo.parameter O ρ := by
  apply Pseudo.ext
  funext I _ x
  apply AlgHom.ext
  intro f
  change (h f).choose.excursion (transport K ρ (h f).choose) x 1 = f.val (ρ ∘ x)
  rw [scalar_action, (h f).choose_spec, smul_eq_mul, mul_one]

end ExcursionSystem
end LFInfra.Excursion
