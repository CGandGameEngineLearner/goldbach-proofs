import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspTorsion

namespace LiuGlobalTransfer.Parabolic
open ICv
open TMA (B E coeV)
open ResearchSupport.Defs.Ramanujan (Place)
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

variable {I F : Type} [Fintype I] [DecidableEq I] [Field F]
    (V : Place F → ValuationSubring (B F))
    (H : ∀ v, Subgroup (G I (E (V v)))) (K : ∀ v, Subgroup ↥(H v))

theorem radicalGroup (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    (c : G I (B F)) (e : I → ℤ) :
    ∃ U : Subgroup (Form.Restricted (fun v => ↥(H v)) K),
      (∀ x, x ∈ U ↔ ∀ v, let C := mp (coeV (V v)) c;
                          Radical e (C.inv * (x v).val.val * C.val)) ∧
      Group.IsNilpotent U ∧ ∀ a : U, ∃ n : ℕ, 0 < n ∧ a^n=1 := by
  let : ∀ v, Field (E (V v)) := fun v => inferInstance
  let : ∀ v, Algebra (ZMod p) (E (V v)) := fun v =>
    ((coeV (V v)).comp ((algebraMap F (B F)).comp
      ((algebraMap (RatFunc (ZMod p)) F).comp (algebraMap (ZMod p) (RatFunc (ZMod p)))))).toAlgebra
  let C := fun v => mp (coeV (V v)) c
  let w : ∀ v, Form.Restricted (fun v => ↥(H v)) K →* M I (E (V v)) := fun v =>
    (Units.coeHom _).comp ((MulAut.conj (C v)⁻¹).toMonoidHom.comp
      ((H v).subtype.comp ({ toFun := fun x => x v, map_one' := rfl, map_mul' := fun _ _ => rfl } : Form.Restricted (fun v => ↥(H v)) K →* H v)))
  have inj : ∀ x y, (∀ v, w v x = w v y) → x = y := by
    intro x y h
    exact RestrictedProduct.ext _ _ fun v => Subtype.ext
      ((MulAut.conj (C v)⁻¹).injective (Units.ext (h v)))
  have val (v) (x : Form.Restricted (fun v => ↥(H v)) K) : w v x = (C v).inv * (x v).val.val * (C v).val := by
    change ((C v)⁻¹ * (x v).val * ((C v)⁻¹)⁻¹).val = _
    rw [inv_inv]
    rfl
  have ha := allPlacesAverage (fun v => E (V v)) p w inj e
  let U := averageGroup ha (by intro v; rw [map_one]; exact fun _ _ _ => rfl)
  refine ⟨U,?_,?_,?_⟩
  · intro x
    change (∀ v, Radical e (w v x)) ↔ _
    simp_rw [val]
    rfl
  · exact nilpotentPlaces (fun v => (w v).comp U.subtype)
      (fun x y h => Subtype.ext (inj _ _ h)) e (fun a => a.property)
  · intro a
    obtain ⟨n,hn,q⟩ := torsionOfAverage ha a.val a.property
    exact ⟨n,hn,Subtype.ext (by simpa using q)⟩
#print axioms radicalGroup
end LiuGlobalTransfer.Parabolic
