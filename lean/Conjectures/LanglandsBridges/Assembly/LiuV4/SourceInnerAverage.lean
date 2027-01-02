import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspAdeleRadical
namespace LiuGlobalTransfer.Parabolic
open ICv
open TMA (B E coeV)
open ResearchSupport.Defs.Ramanujan (Place)
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

variable {I F : Type} [Fintype I] [DecidableEq I] [Field F]
    (V : Place F → ValuationSubring (B F))
    (H : ∀ v, Subgroup (G I (E (V v)))) (K : ∀ v, Subgroup ↥(H v))

theorem innerAverage (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    (C : ∀ v, G I (E (V v))) (e : I → ℤ) :
    CommonAverage (fun x : Form.Restricted (fun v => ↥(H v)) K => ∀ v,
      Radical e ((C v).inv * (x v).val.val * (C v).val)) := by
  let : ∀ v, Field (E (V v)) := fun v => inferInstance
  let : ∀ v, Algebra (ZMod p) (E (V v)) := fun v =>
    ((coeV (V v)).comp ((algebraMap F (B F)).comp
      ((algebraMap (RatFunc (ZMod p)) F).comp (algebraMap (ZMod p) (RatFunc (ZMod p)))))).toAlgebra
  let w : ∀ v, Form.Restricted (fun v => ↥(H v)) K →* M I (E (V v)) := fun v =>
    (Units.coeHom _).comp ((MulAut.conj (C v)⁻¹).toMonoidHom.comp
      ((H v).subtype.comp ({ toFun := fun x => x v, map_one' := rfl, map_mul' := fun _ _ => rfl } : Form.Restricted (fun v => ↥(H v)) K →* H v)))
  have inj : ∀ x y, (∀ v, w v x = w v y) → x = y := by
    intro x y h
    exact RestrictedProduct.ext _ _ fun v => Subtype.ext
      ((MulAut.conj (C v)⁻¹).injective (Units.ext (h v)))
  have ha := allPlacesAverage (fun v => E (V v)) p w inj e
  have val (v) (x : Form.Restricted (fun v => ↥(H v)) K) : w v x = (C v).inv * (x v).val.val * (C v).val := by
    change ((C v)⁻¹ * (x v).val * ((C v)⁻¹)⁻¹).val = _
    rw [inv_inv]
    rfl
  simp_rw [val] at ha
  exact ha
#print axioms innerAverage
end LiuGlobalTransfer.Parabolic
