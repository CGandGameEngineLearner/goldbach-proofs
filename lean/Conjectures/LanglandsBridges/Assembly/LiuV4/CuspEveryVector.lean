import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspAdeleRadical
namespace LiuGlobalTransfer.Parabolic
open ICv
open TMA (B E coeV)
open ResearchSupport.Defs.Ramanujan (Place)
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F]
    (V : Place F → ValuationSubring (B F))
    (H : ∀ v, Subgroup (G I (E (V v)))) (K : ∀ v, Subgroup ↥(H v))
    (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    {f g : Form.Restricted (fun v => ↥(H v)) K → ℂ}
include p in
theorem everyVector (c : G I (B F)) (e : I → ℤ)
    (hf : Vanishes f (fun x => ∀ v,
      let C := mp (coeV (V v)) c
      Radical e (C.inv * (x v).val.val * C.val)))
    (hg : g ∈ Form.cyclic f) :
    Vanishes g (fun x => ∀ v,
      let C := mp (coeV (V v)) c
      Radical e (C.inv * (x v).val.val * C.val)) :=
  vanishesCyclic (radicalAverage V H K p c e) hf hg

include p in
theorem everyStandard (e : I → ℤ)
    (hf : Vanishes f (fun x => ∀ v, Radical e (x v).val.val))
    (hg : g ∈ Form.cyclic f) :
    Vanishes g (fun x => ∀ v, Radical e (x v).val.val) := by
  have hu := radicalAverage V H K p 1 e
  simp only [map_one,show ∀ v, (1 : G I (E (V v))).inv = 1 from fun _ => rfl,Units.val_one,one_mul,mul_one] at hu
  exact vanishesCyclic hu hf hg
#print axioms everyVector
#print axioms everyStandard
end LiuGlobalTransfer.Parabolic
