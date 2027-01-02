import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspCyclicSpan

namespace LiuGlobalTransfer.Parabolic
open ICv
open TMA (B E coeV)
open ResearchSupport.Defs.Ramanujan (Place)
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

theorem allPlacesAverage {I P A : Type} [Fintype I] [DecidableEq I] [Group A]
    (L : P → Type) [∀ v, Field (L v)]
    (p : ℕ) [Fact p.Prime] [∀ v, Algebra (ZMod p) (L v)]
    (w : ∀ v, A →* M I (L v))
    (hi : ∀ x y, (∀ v, w v x = w v y) → x = y) (e : I → ℤ) :
    CommonAverage (fun x => ∀ v, Radical e (w v x)) := by
  let R := ∀ v, L v
  let φ := fun v => (Pi.evalRingHom L v).mapMatrix (m:=I)
  let t := fun x : A => Matrix.of fun i j v => w v x i j
  have ext : ∀ a b : M I R, (∀ v, φ v a = φ v b) → a=b := by
    intro a b h
    exact Matrix.ext fun i j => funext fun v => congrArg (fun m : M I (L v) => m i j) (h v)
  have ev (v : P) (x : A) : φ v (t x) = w v x := Matrix.ext fun _ _ => rfl
  let ρ : A →* M I R := {
    toFun := t
    map_one' := ext _ _ fun v => by rw [ev,map_one,map_one]
    map_mul' := fun x y => ext _ _ fun v => by rw [ev,map_mul,map_mul,ev,ev] }
  have inj : Function.Injective ρ := by
    intro x y h
    apply hi
    intro v
    rw [← ev,← ev v y]
    exact congrArg (φ v) h
  have one (i j : I) (v : P) : (1 : M I R) i j v = (1 : M I (L v)) i j :=
    congrArg (fun m : M I (L v) => m i j) (map_one (φ v))
  have eq : (fun x => ∀ v, Radical e (w v x)) = (fun x => Radical e (ρ x)) := by
    funext x
    apply propext
    constructor
    · intro h i j hij
      exact funext fun v => (h v i j hij).trans (one i j v).symm
    · intro h v i j hij
      exact (congrFun (h i j hij) v).trans (one i j v)
  rw [eq]
  exact commonAverage ρ e inj p

variable {I F : Type} [Fintype I] [DecidableEq I] [Field F]
    (V : Place F → ValuationSubring (B F))
    (H : ∀ v, Subgroup (G I (E (V v)))) (K : ∀ v, Subgroup ↥(H v))

theorem radicalAverage (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    (c : G I (B F)) (e : I → ℤ) :
    CommonAverage (fun x : Form.Restricted (fun v => ↥(H v)) K => ∀ v,
      let C := mp (coeV (V v)) c
      Radical e (C.inv * (x v).val.val * C.val)) := by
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
  have ha := allPlacesAverage (fun v => E (V v)) p w inj e
  have val (v) (x : Form.Restricted (fun v => ↥(H v)) K) : w v x = (C v).inv * (x v).val.val * (C v).val := by
    change ((C v)⁻¹ * (x v).val * ((C v)⁻¹)⁻¹).val = _
    rw [inv_inv]
    rfl
  simp_rw [val] at ha
  exact ha
#print axioms radicalAverage
end LiuGlobalTransfer.Parabolic
