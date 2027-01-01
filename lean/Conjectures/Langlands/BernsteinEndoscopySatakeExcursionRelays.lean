import Conjectures.Langlands.BernsteinEndoscopySatakeExcursionRelays.LineageA
import Conjectures.Langlands.BernsteinEndoscopySatakeExcursionRelays.LineageD
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Module.Prod
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.Notation

/- Regression.Panel -/

/-! An integral two-orbit panel with multiplicities one and two.
The four-point example records what changes in residue characteristic two. -/

noncomputable section
namespace RelayProof.ForAll.LanglandsGroups.Relay.Regression
open MulOpposite

abbrev V := Bool → ℤ

def swap : V →ₐ[ℤ] V := AlgHom.pi fun i => Pi.evalAlgHom ℤ _ (!i)

def weight : V := fun i => if i then 1 else 2

def T : Module.End ℤ V :=
  Algebra.lmul ℤ V (algebraMap ℤ V 2 - weight) + Algebra.lmul ℤ V weight * swap.toLinearMap

theorem left (a : V) : T a false = 2 * a true := by
  change ((algebraMap ℤ V 2) false - 2) * a false + 2 * a true = _
  simp

theorem right (a : V) : T a true = a false + a true := by
  change ((algebraMap ℤ V 2) true - 1) * a true + 1 * a false = _
  simp [add_comm]

theorem quadratic (a : V) : T (T a) = T a + (2 : ℤ) • a := by
  funext i
  cases i <;> simp only [left, right, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

def H := Algebra.adjoin ℤ (Set.range (Algebra.lmul ℤ V) ∪ {T})

def walls : Bernstein ℤ V H Unit :=
  Bernstein.mk H.val
    ((Algebra.lmul ℤ V).codRestrict H (fun a => Algebra.subset_adjoin (.inl ⟨a, rfl⟩)))
    (fun _ => ⟨T, Algebra.subset_adjoin (.inr rfl)⟩) (fun _ => swap) (fun _ => 2) (fun _ => 1)
    (fun _ => weight) {
    faithful := Subtype.val_injective
    multiply _ _ := rfl
    generate := by
      rintro _ ⟨a, rfl⟩
      refine Algebra.adjoin_mono ?_ a.property
      rintro u (h | rfl)
      · exact Or.inl h
      · exact Or.inr ⟨(), rfl⟩
    cancelDen _ := isRegular_one.left
    cancelNum _ := by
      intro a b e
      funext i
      exact mul_left_cancel₀ (show weight i ≠ 0 by cases i <;> decide) (congrFun e i)
    cleared _ a := by rw [one_mul, one_mul]; rfl }

def mixed : Mixed walls ℤ :=
  Mixed.mk ((Algebra.ofId ℤ (Module.End ℤ V)).comp (AlgEquiv.toOpposite ℤ ℤ).symm.toAlgHom) {
    commute h s := (Algebra.commutes s.unop (walls.act h)).symm
    separates := by
      intro a b h
      change algebraMap ℤ (Module.End ℤ V) a 1 = algebraMap ℤ (Module.End ℤ V) b 1 at h
      simp only [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self] at h
      simpa using congrFun h false }

def adjacency : Panels walls Bool :=
  Panels.mk LinearMap.id (fun _ _ _ => True) {
    sum_eq _ i j _ a := by
      change T a i + a i = T a j + a j
      cases i <;> cases j <;> simp only [left, right] <;> ring }

theorem descent : mixed.Descent := by
  refine adjacency.descent mixed (fun _ _ _ => mul_left_cancel₀ (show (2 : ℤ) + 1 ≠ 0 by decide))
    (⊤ : Subgroup (Equiv.Perm Bool)) (fun g _ x => .rel _ _ ⟨(), trivial⟩) ?_
  intro a h
  refine ⟨a false, ?_⟩
  change algebraMap ℤ (Module.End ℤ V) (a false) 1 = a
  funext i
  have e : a ((Equiv.swap false i) false) = a false := h (Equiv.swap false i) trivial false
  rw [Equiv.swap_apply_left] at e
  simpa [Algebra.algebraMap_eq_smul_one] using e.symm

theorem recover (a : ℤ) (i : Bool) : (mixed.satake descent a).val i = a := by
  change algebraMap ℤ (Module.End ℤ V) a 1 i = a
  simp

theorem center_image (z : Subalgebra.center ℤ H) (a : V) :
    walls.act z.val a = mixed.fromCenter descent z • a := by
  rw [← mixed.center_action descent z]
  change algebraMap ℤ (Module.End ℤ V) (mixed.fromCenter descent z) a = _
  rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self]

/-- A noncentral translation, so the center calculation is not a commutative tautology. -/
theorem proper : ¬ Commute (walls.theta weight) (walls.simple ()) := by
  intro h
  have e := congrArg (fun x => walls.act x (1 : V) false) h.eq
  change weight false * T 1 false = T (weight * 1) false at e
  rw [mul_one, left, left] at e
  exact (by decide : (2 : ℤ) * (2 * 1) ≠ 2 * 1) e

def vector (i : Fin 4) : ZMod 2 := if i.val < 2 then (⟨1, by decide⟩ : Fin 2) else (⟨0, by decide⟩ : Fin 2)

theorem bad_characteristic :
    (3 : ZMod 2) + 1 = 0 ∧
    (∀ i, (∑ j, vector j) - vector i = (3 : ZMod 2) * vector i) ∧
    vector 0 ≠ vector 2 := by
  decide

/-- Nested nonempty sets alone do not give the generation property.
The wall and the chamber both fix point one. The vertex group can move it. -/
theorem nesting_insufficient :
    let κ : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 4) := 1
    ¬ parahoric κ ({0} : Set (Fin 4)) ≤
      parahoric κ ({0, 1, 2} : Set (Fin 4)) ⊔ parahoric κ ({0, 1} : Set (Fin 4)) := by
  intro κ h
  have bound : parahoric κ ({0, 1, 2} : Set (Fin 4)) ⊔ parahoric κ ({0, 1} : Set (Fin 4)) ≤
      parahoric κ ({1} : Set (Fin 4)) :=
    sup_le (face_le κ (by simp)) (face_le κ (by simp))
  have hg : Equiv.swap (1 : Fin 4) 3 ∈ parahoric κ ({0} : Set (Fin 4)) := by
    refine mem_parahoric.mpr ⟨?_, rfl⟩
    rintro x hx
    have eq : x = 0 := hx
    subst x
    change Equiv.swap (1 : Fin 4) 3 0 = 0
    decide
  have e := (mem_parahoric.mp (bound (h hg))).1 1 (Set.mem_singleton _)
  change Equiv.swap (1 : Fin 4) 3 1 = 1 at e
  exact (by decide : Equiv.swap (1 : Fin 4) 3 1 ≠ 1) e

end RelayProof.ForAll.LanglandsGroups.Relay.Regression
end

/- Regression.Rational -/

/-! In the symmetry group of the square, conjugation by rotations leaves
the two quarter turns fixed. They are conjugate by a reflection but no
rational conjugator exists. A second frame for the first class has no effect. -/

noncomputable section
namespace RelayProof.ForAll.LanglandsGroups.Relay.Regression.Rational
open DihedralGroup Endoscopy

abbrev Γ := Multiplicative ℤ
abbrev T := Multiplicative (ZMod 4)
abbrev G := DihedralGroup 4

def rotations : T →* G where
  toFun x := r x.toAdd
  map_one' := rfl
  map_mul' _ _ := rfl

def turn : Γ →* G where
  toFun n := r (n.toAdd : ZMod 4)
  map_one' := by change r ((0 : ℤ) : ZMod 4) = 1; rw [Int.cast_zero, r_zero]
  map_mul' x y := congrArg r (Int.cast_add _ _)

abbrev onGroup := MulDistribMulAction.compHom G (MulAut.conj.comp turn)
abbrev onTorus := MulDistribMulAction.compHom T (1 : Γ →* MulAut T)

theorem centralizer : rotations.range = Subgroup.centralizer {r 1} := by
  ext x
  rw [MonoidHom.mem_range, Subgroup.mem_centralizer_singleton_iff]
  cases x with
  | r a =>
    exact iff_of_true ⟨Multiplicative.ofAdd a, rfl⟩ (show r a * r 1 = r 1 * r a by
      rw [r_mul_r, r_mul_r, add_comm])
  | sr a =>
    refine iff_of_false ?_ ?_
    · rintro ⟨x, hx⟩
      cases hx
    · intro h
      have he : a + 1 = a - 1 := sr.inj h.eq
      rw [sub_eq_add_neg] at he
      exact (by decide : (1 : ZMod 4) ≠ -1) (add_left_cancel he)

theorem two_classes :
    let := onGroup
    let := onTorus
    ∃ (A : Cartan Γ G T) (z w v : A.Frame),
      z.val = 1 ∧ w.val = sr 0 ∧ v.val = r 1 ∧
      A.obstruction z ≠ A.obstruction w ∧ A.obstruction z = A.obstruction v := by
  let := onGroup
  let := onTorus
  have rotate (σ : Γ) (a : ZMod 4) : σ • r a = r a := by
    change r (σ.toAdd : ZMod 4) * r a * (r (σ.toAdd : ZMod 4))⁻¹ = r a
    rw [mul_inv_eq_iff_eq_mul, r_mul_r, r_mul_r, add_comm]
  let A : Cartan Γ G T := Cartan.mk (r 1) rotations {
    fixed := fun σ => rotate σ 1
    faithful := fun {_ _} h => Multiplicative.toAdd.injective (r.inj h)
    equivariant := fun σ t => (rotate σ t.toAdd).symm
    full := centralizer }
  have twist : A.conjugate (sr 0) = r (-1) := by
    change (sr 0 : G) * r 1 * (sr 0)⁻¹ = r (-1)
    decide
  have fix : A.conjugate (r 1) = r 1 := by
    change (r 1 : G) * r 1 * (r 1)⁻¹ = r 1
    decide
  let z : A.Frame := ⟨1, fun σ => by simpa [Cartan.conjugate] using A.fixed σ⟩
  let w : A.Frame := ⟨sr 0, fun σ => by rw [twist, rotate]⟩
  let v : A.Frame := ⟨r 1, fun σ => by rw [fix, rotate]⟩
  refine ⟨A, z, w, v, rfl, rfl, rfl, ?_, ?_⟩
  · intro e
    obtain ⟨g, hg, eq⟩ := (A.classify z w).mp e
    have central : r 1 * g * (r 1)⁻¹ = g := by
      have h := hg (Multiplicative.ofAdd 1)
      change r ((1 : ℤ) : ZMod 4) * g * (r ((1 : ℤ) : ZMod 4))⁻¹ = g at h
      rwa [Int.cast_one] at h
    have hm : g ∈ rotations.range := by
      rw [centralizer, Subgroup.mem_centralizer_singleton_iff]
      exact (mul_inv_eq_iff_eq_mul.mp central).symm
    obtain ⟨a, rfl⟩ := hm
    change r a.toAdd * A.conjugate (sr 0) * (r a.toAdd)⁻¹ = A.conjugate 1 at eq
    rw [twist, mul_inv_eq_iff_eq_mul, Cartan.conjugate, one_mul, inv_one, mul_one] at eq
    change r a.toAdd * r (-1) = r 1 * r a.toAdd at eq
    rw [r_mul_r, r_mul_r, add_comm 1] at eq
    exact (by decide : (-1 : ZMod 4) ≠ 1) (add_left_cancel (r.inj eq))
  · apply (A.classify z v).mpr
    refine ⟨1, fun _ => smul_one _, ?_⟩
    change 1 * A.conjugate (r 1) * 1⁻¹ = A.conjugate 1
    exact congrArg (fun x : G => 1 * x * 1⁻¹) fix

end RelayProof.ForAll.LanglandsGroups.Relay.Regression.Rational
end

/- Regression.Transfer -/

/-! One stable class has two matches with opposite signs. Another has none.
Testing the unit alone fails to detect a missing orbital term. -/

noncomputable section
namespace RelayProof.ForAll.LanglandsGroups.Relay.Regression.Transfer
open Endoscopy

abbrev Tests := ℤ × ℤ
abbrev related (y _x : Bool) : Prop := y = true

def sign (x : Bool) : ℤˣ := if x then -1 else 1

def factors : Factors ℤ related (fun _ => ℤˣ) :=
  Factors.mk (fun _ x y => (sign x.val)⁻¹ * sign y.val)
    (fun _ _ _ _ => by rw [mul_assoc, mul_inv_cancel_left]) (fun _ => MonoidHom.id _)
    (fun _ h => (⟨false, h.elim fun x => x.property⟩, 1))

def orbital (x : Bool) : Tests →ₗ[ℤ] ℤ :=
  if x then LinearMap.snd ℤ ℤ ℤ else LinearMap.fst ℤ ℤ ℤ

def stable (y : Bool) : Tests →ₗ[ℤ] ℤ :=
  if y then orbital false - orbital true else 0

theorem signed (a : Tests) : factors.weighted orbital true a = a.1 - a.2 := by
  rw [Factors.weighted_apply]
  let e := Equiv.subtypeUnivEquiv (p := related true) (fun _ => rfl)
  rw [Fintype.sum_equiv e _ (fun x => (sign x).val * orbital x a) (by
    rintro ⟨x, hx⟩
    cases x <;> rfl)]
  rw [Fintype.sum_bool]
  change (-1 : ℤ) * a.2 + 1 * a.1 = _
  ring

theorem missing (a : Tests) : factors.weighted orbital false a = 0 := by
  have : IsEmpty {x // related false x} := ⟨fun x => Bool.false_ne_true x.property⟩
  rw [Factors.weighted_apply, Fintype.sum_empty]

theorem comparison : factors.Fundamental orbital stable (AlgHom.id ℤ Tests) := by
  intro y
  apply LinearMap.ext
  intro a
  cases y
  · exact (missing a).symm
  · exact (signed a).symm

theorem unit_insufficient :
    (∀ y, factors.weighted orbital y 1 = 0) ∧
    ¬ factors.Fundamental orbital (fun _ => 0) (AlgHom.id ℤ Tests) := by
  constructor
  · rintro (_|_)
    · exact missing _
    · rw [signed]; rfl
  · intro h
    have e : (0 : ℤ) = factors.weighted orbital true (1, 0) :=
      LinearMap.congr_fun (h true) (1, 0)
    rw [signed] at e
    exact (by decide : (0 : ℤ) ≠ 1 - 0) e

end RelayProof.ForAll.LanglandsGroups.Relay.Regression.Transfer
end

/- Regression.Geometry -/

/-! A nontrivial Frobenius orbit and a mixed square on the two-element chain. -/

noncomputable section
namespace RelayProof.ForAll.LanglandsGaloisGeo.Relay.Regression.Geometry
open CategoryTheory

abbrev B := Discrete Bool

def phi : B ⥤ B := Discrete.functor (fun i => Discrete.mk (!i))

def first : Modification B B := ⟨𝟭 B, phi⟩
def second : Modification B B := ⟨𝟭 B, 𝟭 B⟩

def loop : first.Shtuka phi := { obj := Discrete.mk false, hom := 𝟙 (Discrete.mk true) }

theorem no_constant : IsEmpty (first.Shtuka (𝟭 B)) := by
  constructor
  intro z
  have e : (!z.obj.as) = z.obj.as := Discrete.eq_of_hom z.hom
  cases h : z.obj.as <;> simp [h] at e

def one : Frobenius first phi :=
  ⟨phi, phi.rightUnitor ≪≫ phi.leftUnitor.symm, Iso.refl _⟩

def two : Frobenius second phi :=
  ⟨phi, phi.rightUnitor ≪≫ phi.leftUnitor.symm, phi.rightUnitor ≪≫ phi.leftUnitor.symm⟩

def linked : first.Chain second phi :=
  { obj := (Discrete.mk false, Discrete.mk true), hom := (𝟙 (Discrete.mk true), 𝟙 (Discrete.mk true)) }

theorem orbit :
    ((one.rotate second).obj linked).obj = (Discrete.mk true, Discrete.mk true) ∧
    ((one.rotate second ⋙ two.rotate first).obj linked).obj =
      (Discrete.mk true, Discrete.mk false) := ⟨rfl, rfl⟩

def bottom : Bool ⥤ Bool := (OrderHom.const Bool false).toFunctor
def top : Bool ⥤ Bool := (OrderHom.const Bool true).toFunctor

def adj : bottom ⊣ top where
  unit := { app x := homOfLE (Bool.le_true x), naturality := fun _ _ _ => Subsingleton.elim _ _ }
  counit := { app x := homOfLE (Bool.false_le x), naturality := fun _ _ _ => Subsingleton.elim _ _ }
  left_triangle_components _ := Subsingleton.elim _ _
  right_triangle_components _ := Subsingleton.elim _ _

def square : TwoSquare (𝟭 Bool) (𝟭 Bool) top top := 𝟙 _

def mate : top ⋙ bottom ⟶ 𝟭 Bool ⋙ 𝟭 Bool := Six.exchange Adjunction.id adj square

/-- The square is invertible. Its mate is invertible on the smaller coefficient
subcategory and fails at the other object. -/
theorem restricted_only :
    IsIso square ∧ IsIso (Functor.whiskerLeft bottom mate) ∧ ¬ IsIso mate := by
  refine ⟨show IsIso (𝟙 (𝟭 Bool ⋙ top)) by infer_instance, ?_, ?_⟩
  · have : ∀ x, IsIso ((Functor.whiskerLeft bottom mate).app x) := by
      intro x
      have e : (Functor.whiskerLeft bottom mate).app x = 𝟙 false := Subsingleton.elim _ _
      rw [e]
      exact IsIso.id false
    exact NatIso.isIso_of_isIso_app _
  · intro h
    have e : false = true := Iso.to_eq ((asIso mate).app true)
    exact Bool.false_ne_true e

end RelayProof.ForAll.LanglandsGaloisGeo.Relay.Regression.Geometry
end

/- Regression.Excursion -/

/-! Two colliding sign legs, an invisible coordinate and a noncommuting pair
of contractions of trivial actions. -/

noncomputable section
namespace RelayProof.ForAll.LanglandsGaloisGeo.Relay.Regression
open Excursion

abbrev Signs := ℤˣ
abbrev Pair := ℤ × ℤ

def act {I : Type} (χ : (I → Signs) →* Signs) : Representation ℤ (I → Signs) ℤ where
  toFun γ := Algebra.lmul ℤ ℤ (χ γ).val
  map_one' := by rw [map_one, Units.val_one, map_one]
  map_mul' γ δ := by rw [map_mul, Units.val_mul, map_mul]

def oneLeg : Excursion ℤ Signs Unit ℤ ℤ :=
  ⟨LinearMap.id, act (Pi.evalMonoidHom _ ()), LinearMap.id⟩

def pair : Excursion ℤ Signs (Unit ⊕ Unit) ℤ ℤ :=
  ⟨LinearMap.id, act (Pi.evalMonoidHom _ (.inl ()) * Pi.evalMonoidHom _ (.inr ())), LinearMap.id⟩

def fusion : Fusion oneLeg oneLeg pair :=
  Fusion.mk LinearMap.id LinearMap.id {
    cup _ := rfl
    cap _ := rfl
    middle _ := rfl
    right i g v := by
      cases i
      change (1 * g : Signs).val * v = _
      rw [one_mul]
      rfl
    left i g v := by
      cases i
      change (g * 1 : Signs).val * v = _
      rw [mul_one]
      rfl }

theorem product (a b : Signs) (v : ℤ) :
    pair.run (Sum.elim (fun _ => a) (fun _ => b)) v = a.val * (b.val * v) := by
  rw [fusion.product]
  rfl

def collapse : Unit ⊕ Unit → Unit := fun _ => ()

def constantLeg : Excursion ℤ Signs Unit ℤ ℤ :=
  ⟨LinearMap.id, Representation.trivial _ _ _, LinearMap.id⟩

def comparison : Comparison collapse pair constantLeg :=
  Comparison.mk LinearMap.id {
    cup _ := rfl
    cap _ := rfl
    leg i g v := by
      cases i
      change (g * g : Signs).val * v = v
      rcases Int.units_eq_one_or g with rfl | rfl <;> simp }

theorem colliding (a : Signs) (v : ℤ) : pair.run ((fun _ => a) ∘ collapse) v = v := by
  rw [comparison.coalescence]
  rfl

def visible : Excursion ℤ Signs Unit ℤ Pair :=
  ⟨LinearMap.inl _ _ _, oneLeg.move.prod oneLeg.move, LinearMap.fst _ _ _⟩

def hidden : Excursion ℤ Signs Unit ℤ Pair :=
  ⟨LinearMap.inl _ _ _, oneLeg.move.prod constantLeg.move, LinearMap.fst _ _ _⟩

def weak : Transport id visible hidden :=
  Substitution.mk LinearMap.id ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem invisible :
    (∀ δ, visible.run δ = hidden.run δ) ∧
    weak.pull (visible.move (fun _ => -1) (0, 1)) ≠
      hidden.move (fun _ => -1) (weak.pull (0, 1)) ∧
    (∀ δ w, weak.descend (visible.reduced.move δ w) = hidden.reduced.move δ (weak.descend w)) := by
  refine ⟨fun δ => weak.coalescence δ, ?_, fun δ w => weak.natural δ w⟩
  intro h
  exact (by decide : (-1 : ℤ) * 1 ≠ 1) (congrArg Prod.snd h)

def upper : Excursion ℤ Signs Empty Pair ℤ :=
  ⟨LinearMap.snd _ _ _, Representation.trivial _ _ _, LinearMap.inl _ _ _⟩

def lower : Excursion ℤ Signs Empty Pair ℤ :=
  ⟨LinearMap.fst _ _ _, Representation.trivial _ _ _, LinearMap.inr _ _ _⟩

/-- Even at the empty tuple, arbitrary creation and contraction need not commute. -/
theorem no_automatic_commutation : ¬ Commute (upper.run 1) (lower.run 1) := by
  intro h
  have e := LinearMap.congr_fun h.eq (1, 0)
  exact (by decide : (1 : ℤ) ≠ 0) (congrArg Prod.fst e)

end RelayProof.ForAll.LanglandsGaloisGeo.Relay.Regression
end

/- Regression.Inversion -/

/-! Inversion is a valid word substitution on closed states. It can
intertwine all right translations here only in the commutative case. -/

noncomputable section
namespace RelayProof.ForAll.LanglandsGaloisGeo.Relay.Regression
open Excursion

variable (Γ : Type*) [Group Γ]

def regular : Excursion ℤ Γ Unit ℤ (Γ → ℤ) :=
  Excursion.mk (LinearMap.pi fun _ => LinearMap.id)
    ({
      toFun := fun γ => LinearMap.funLeft ℤ ℤ (fun x => x * γ ())
      map_one' := by
        apply LinearMap.ext
        intro f
        exact funext fun x => congrArg f (mul_one x)
      map_mul' := by
        intro γ δ
        apply LinearMap.ext
        intro f
        exact funext fun x => congrArg f (mul_assoc x (γ ()) (δ ())).symm }) (LinearMap.proj 1)

theorem read (w : Γ → ℤ) (γ : Unit → Γ) : (regular Γ).observe w γ = w (γ ()) :=
  congrArg w (one_mul _)

def inversion : Substitution (fun γ => γ⁻¹) (regular Γ) (regular Γ) :=
  Substitution.mk (LinearMap.funLeft ℤ ℤ Inv.inv) {
    cup _ := rfl
    close δ w := by rw [read, read]; rfl }

def NaturalInverse : Prop :=
  ∀ δ f, (inversion Γ).descend ((regular Γ).translation δ⁻¹ f) =
    (regular Γ).translation δ ((inversion Γ).descend f)

theorem inverse_iff : NaturalInverse Γ ↔ ∀ x y : Γ, x * y = y * x := by
  classical
  have sep (x y : Unit → Γ) (e : ∀ w, (regular Γ).observe w x = (regular Γ).observe w y) :
      x = y := by
    have h := e (fun a => if a = y () then 1 else 0)
    rw [read, read, ite_eq_left rfl] at h
    funext i
    cases i
    exact by_contra fun hn => zero_ne_one ((ite_eq_right hn).symm.trans h)
  rw [NaturalInverse, (inversion Γ).multiplicative_iff sep]
  constructor
  · intro h x y
    have e : (x * y)⁻¹ = x⁻¹ * y⁻¹ := congrFun (h (fun _ => x) (fun _ => y)) ()
    exact inv_injective (e.trans (mul_inv_rev y x).symm)
  · intro h a b
    funext i
    exact (mul_inv_rev (a i) (b i)).trans (h _ _)

theorem square : ¬ NaturalInverse (DihedralGroup 4) := by
  intro h
  exact (by decide : (DihedralGroup.r 1 : DihedralGroup 4) * DihedralGroup.sr 0 ≠
    DihedralGroup.sr 0 * DihedralGroup.r 1) ((inverse_iff _).mp h _ _)

end RelayProof.ForAll.LanglandsGaloisGeo.Relay.Regression
end

/- Regression.Weights -/

/-! A repeated weight with a nonsplit unipotent endomorphism.
All power traces agree with those of the identity. The operators are not conjugate. -/

noncomputable section
namespace RelayProof.ForAll.LanglandsGaloisGeo.Relay.Regression.Weights
open Matrix Weil

def jordan : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]

theorem jordan_pow (n : ℕ) : jordan ^ n = !![1, (n : ℂ); 0, 1] := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n h =>
    rw [pow_succ, h, jordan, Matrix.mul_fin_two]
    simp [add_comm]

theorem repeated (n : ℕ) :
    (Character.series (fun _ => (3 : ℤ)) (jordan ^ n)).coeff 3 = 2 := by
  rw [jordan_pow]
  simp [Character.series, Fin.sum_univ_two, AddMonoidAlgebra.coeff_add, one_add_one_eq_two]

theorem total (n : ℕ) : moment (toLin' jordan) n = 2 := by
  rw [moment, ← Matrix.toLin'_pow, Matrix.trace_toLin'_eq, jordan_pow, Matrix.trace_fin_two]
  simp [one_add_one_eq_two]

theorem traces_forget_extensions :
    (∀ n, moment (toLin' jordan) n = moment (1 : Module.End ℂ (Fin 2 → ℂ)) n) ∧
    ¬ ∃ e : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ), e.conj 1 = toLin' jordan := by
  constructor
  · intro n
    rw [total]
    simp [moment, LinearMap.trace_one, Module.finrank_fintype_fun_eq_card]
  · rintro ⟨e, h⟩
    have he : (1 : Module.End ℂ (Fin 2 → ℂ)) = toLin' jordan :=
      (map_one (e.conjAlgEquiv ℂ)).symm.trans h
    have hj : (1 : Matrix (Fin 2) (Fin 2) ℂ) = jordan :=
      Matrix.toLin'.injective (Matrix.toLin'_one.trans he)
    have h01 := congrArg (fun a : Matrix (Fin 2) (Fin 2) ℂ => a 0 1) hj
    simp [jordan] at h01

/-- Equal ordinary cyclic traces need not give equal graded traces.
Two one-dimensional spaces already detect a missing grade condition. -/
theorem trace_loses_grades :
    ∃ A B : Matrix Unit Unit ℤ, (A * B).trace = (B * A).trace ∧
      Character.series (fun _ => (0 : ℤ)) (A * B) ≠
      Character.series (fun _ => (1 : ℤ)) (B * A) := by
  refine ⟨1, 1, rfl, ?_⟩
  intro h
  have e := congrArg (fun z : AddMonoidAlgebra ℤ ℤ => z.coeff 0) h
  simp [Character.series] at e

end RelayProof.ForAll.LanglandsGaloisGeo.Relay.Regression.Weights
end

/- Regression.Release -/

/-! Transfer when the target transform is a proper embedding. The two
delta functions exchange places. This reverses the signed orbital form. -/

noncomputable section
namespace RelayProof.ForAll.LanglandsGroups.Relay.Regression.Transfer
open Endoscopy

def basis : Module.Basis (Unit ⊕ Unit) ℤ Tests :=
  (Module.Basis.singleton Unit ℤ).prod (Module.Basis.singleton Unit ℤ)

def diagonal : Tests →ₐ[ℤ] Tests × Tests :=
  (AlgHom.id ℤ Tests).prod (AlgHom.id ℤ Tests)

def swap : Tests →ₐ[ℤ] Tests where
  toFun := Prod.swap
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem proper_image : ¬ Function.Surjective diagonal := by
  intro onto
  obtain ⟨x, e⟩ := onto (0, 1)
  have left : x = 0 := congrArg Prod.fst e
  have right : x = 1 := congrArg Prod.snd e
  exact zero_ne_one (left.symm.trans right)

def lifts : Lifts (AlgHom.id ℤ Tests) diagonal (diagonal.comp swap) basis :=
  Lifts.mk (fun i => basis i.swap) {
    injective := fun _ _ h => congrArg Prod.fst h
    spectral i := by
      cases i <;> simp [basis, Module.Basis.prod_apply, diagonal, swap] <;> rfl }

theorem swapped_orbits : factors.Fundamental orbital (-stable) lifts.hom := by
  apply (lifts.orbital factors orbital (-stable)).mpr
  intro y i
  rw [← Factors.weighted_apply, Pi.neg_apply, LinearMap.neg_apply]
  cases y
  · rw [missing, stable]
    rfl
  · rw [signed]
    cases i <;> simp [stable, orbital, lifts, Lifts.image, Lifts.mk, basis, Module.Basis.prod_apply]

end RelayProof.ForAll.LanglandsGroups.Relay.Regression.Transfer

/-- A graded cyclic trace test for transfer. Only the second transform is
required to be injective. Each basis element may use its own two graded spaces. -/
theorem RelayProof.ForAll.LanglandsGroups.Relay.Endoscopy.graded_transfer :
    ∀ (R L S T Λ : Type) [CommRing R] [AddCommGroup L]
      [Ring S] [Algebra R S] [Ring T] [Algebra R T]
      (s : S →ₐ[R] AddMonoidAlgebra R L) (t : T →ₐ[R] AddMonoidAlgebra R L)
      (B : Module.Basis Λ R S) (g : Λ → T) (I J : Λ → Type)
      [∀ k, Fintype (I k)] [∀ k, Fintype (J k)]
      (u : ∀ k, I k → L) (v : ∀ k, J k → L)
      (P : ∀ k, Matrix (I k) (J k) R) (Q : ∀ k, Matrix (J k) (I k) R),
    Function.Injective t →
    (∀ k i j, u k i ≠ v k j → P k i j = 0) →
    (∀ k, s (B k) = ∑ i, AddMonoidAlgebra.single (u k i) ((P k * Q k) i i)) →
    (∀ k, t (g k) = ∑ j, AddMonoidAlgebra.single (v k j) ((Q k * P k) j j)) →
    ∃! b : S →ₐ[R] T, (∀ a, t (b a) = s a) ∧ ∀ k, b (B k) = g k := by
  intro R L S T Λ _ _ _ _ _ _ s t B g I J _ _ u v P Q injective grade source target
  let h : RelayProof.ForAll.LanglandsGroups.Relay.Endoscopy.Lifts s t (AlgHom.id R _) B :=
    .mk g ⟨injective, fun k => (target k).trans
      ((RelayProof.ForAll.LanglandsGaloisGeo.Relay.Character.cyclic (u k) (v k) (P k) (Q k) (grade k)).symm.trans
        (source k).symm)⟩
  exact ⟨h.hom, ⟨h.extend, h.apply_basis⟩, fun b hb => h.unique b hb.1⟩
end

theorem Conjectures.Langlands.BernsteinEndoscopySatakeExcursionRelays :
(
  ∀ (R A H S J : Type) [CommRing R] [CommRing A] [Algebra R A]
        [Ring H] [Algebra R H] [Ring S] [Algebra R S]
        (act : H →ₐ[R] Module.End R A) (theta : A →ₐ[R] H) (simple : J → H)
        (reflect : J → A →ₐ[R] A) (q : J → R) (den num : J → A)
        (right : MulOpposite S →ₐ[R] Module.End R A),
      Function.Injective act →
      (∀ a b, act (theta a) b = a * b) →
      act.range ≤ Algebra.adjoin R
        (Set.range (Algebra.lmul R A) ∪ Set.range (fun i => act (simple i))) →
      (∀ i, IsLeftRegular (den i)) → (∀ i, IsLeftRegular (num i)) →
      (∀ i a, den i * act (simple i) a =
        (den i * algebraMap R A (q i) - num i) * a + num i * reflect i a) →
      (∀ h s, Commute (act h) (right s)) →
      Function.Injective (fun s : S => right (MulOpposite.op s) 1) →
      (∀ a, (∀ i, act (simple i) a = q i • a) → ∃ s : S, right (MulOpposite.op s) 1 = a) →
      ∃! e : Subalgebra.center R H ≃ₐ[R] S, ∀ z, right (MulOpposite.op (e z)) = act z.val
) ∧
(
  ∀ (G Ω X J : Type) [Group G] [Group Ω] [MulAction G X]
        (κ : G →* Ω) (C F : Set X) (E : J → Set X),
      F ⊆ C → (∀ i, F ⊆ E i ∧ E i ⊆ C) →
      let K := fun S : Set X => fixingSubgroup G S ⊓ κ.ker
      K C ⊔ (⨆ i, K (E i)) = K F ↔
        ∀ f : G → Prop, (∀ h ∈ K C, ∀ g, f (h * g) = f g) →
          (∀ i, ∀ h ∈ K (E i), ∀ g, f (h * g) = f g) →
          ∀ h ∈ K F, ∀ g, f (h * g) = f g
) ∧
(
  ∀ (R A B P X Y Λ : Type) [CommRing R] [Ring A] [Algebra R A]
        [Ring B] [Algebra R B] [Ring P] [Algebra R P]
        (s : A →ₐ[R] P) (t : B →ₐ[R] P) (T : Module.Basis Λ R A) (g : Λ → B)
        (rel : Y → X → Prop) [∀ y, Fintype {x // rel y x}]
        (C : Y → Type) [∀ y, Group (C y)]
        (c : ∀ y, {x // rel y x} → {x // rel y x} → C y)
        (χ : ∀ y, C y →* Rˣ) (a : ∀ y, Nonempty {x // rel y x} → {x // rel y x} × Rˣ)
        (O : X → A →ₗ[R] R) (SO : Y → B →ₗ[R] R),
      Function.Injective t → (∀ i, t (g i) = s (T i)) →
      (∀ y x z w, c y x z * c y z w = c y x w) →
      ((∃! p : (A →ₐ[R] B) × (∀ y, {x // rel y x} → Rˣ),
        (∀ f, t (p.1 f) = s f) ∧ (∀ y x z, p.2 y x * χ y (c y x z) = p.2 y z) ∧
        (∀ y h, p.2 y (a y h).1 = (a y h).2) ∧
        ∀ y f, SO y (p.1 f) = ∑ x : {x // rel y x}, (p.2 y x).val * O x.val f) ↔
      ∀ y i, SO y (g i) = ∑ x : {x // rel y x},
        ((a y ⟨x⟩).2 * χ y (c y (a y ⟨x⟩).1 x)).val * O x.val (T i))
) ∧
(
  ∀ (R Γ I J V W U Z : Type) [CommSemiring R] [Monoid Γ]
        [Finite I] [Finite J] [DecidableEq I] [DecidableEq J]
        [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
        [AddCommMonoid U] [Module R U] [AddCommMonoid Z] [Module R Z]
        (a : V →ₗ[R] W) (b : V →ₗ[R] U) (c : V →ₗ[R] Z)
        (x : W →ₗ[R] V) (y : U →ₗ[R] V) (z : Z →ₗ[R] V)
        (ρ : Representation R (I → Γ) W) (σ : Representation R (J → Γ) U)
        (τ : Representation R ((I ⊕ J) → Γ) Z) (l : U →ₗ[R] Z) (p : Z →ₗ[R] W),
      (∀ v, l (b v) = c v) → (∀ t, x (p t) = z t) → (∀ u, p (l u) = a (y u)) →
      (∀ j g u, τ (Sum.elim 1 (Pi.mulSingle j g)) (l u) = l (σ (Pi.mulSingle j g) u)) →
      (∀ i g t, p (τ (Sum.elim (Pi.mulSingle i g) 1) t) = ρ (Pi.mulSingle i g) (p t)) →
      ∀ γ δ v, z (τ (Sum.elim γ δ) (c v)) = x (ρ γ (a (y (σ δ (b v)))))
) ∧
(
  ∀ (T I : Type) [CategoryTheory.SmallCategory T] (J : CategoryTheory.GrothendieckTopology T) (U : T)
        (V : I → T) (f : ∀ i, Quiver.Hom (V i) U)
        (B H : CategoryTheory.Pseudofunctor (CategoryTheory.LocallyDiscrete (Opposite T)) CategoryTheory.Cat.{0, 0})
        [B.IsStack J] [H.IsStack J]
        (s t : CategoryTheory.Functor (H.obj (.mk (Opposite.op U)) : Type) (B.obj (.mk (Opposite.op U)) : Type))
        (Φ : CategoryTheory.Functor (B.obj (.mk (Opposite.op U)) : Type) (B.obj (.mk (Opposite.op U)) : Type))
        (L R : CategoryTheory.Functor (H.DescentData f) (B.DescentData f))
        (_a : CategoryTheory.Iso (CategoryTheory.Functor.comp (H.toDescentData f) L) (CategoryTheory.Functor.comp t (B.toDescentData f)))
        (_b : CategoryTheory.Iso (CategoryTheory.Functor.comp (H.toDescentData f) R) (CategoryTheory.Functor.comp (CategoryTheory.Functor.comp s Φ) (B.toDescentData f))),
      CategoryTheory.Sieve.ofArrows V f ∈ J U →
      ∃ e : CategoryTheory.Equivalence (CategoryTheory.Inserter t (CategoryTheory.Functor.comp s Φ)) (CategoryTheory.Inserter L R),
        CategoryTheory.Functor.comp e.functor (CategoryTheory.Inserter.proj L R) =
          CategoryTheory.Functor.comp (CategoryTheory.Inserter.proj t (CategoryTheory.Functor.comp s Φ)) (H.toDescentData f)
) ∧
(
  ∀ (C X X' Y Y' I Λ : Type) [CategoryTheory.SmallCategory C] [CategoryTheory.SmallCategory X] [CategoryTheory.SmallCategory X']
        [CategoryTheory.SmallCategory Y] [CategoryTheory.SmallCategory Y'] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasFiniteBiproducts C]
        [CategoryTheory.Preadditive Y'] (D : I → Type) [∀ i, CategoryTheory.SmallCategory (D i)]
        (r : ∀ i, CategoryTheory.Functor Y' (D i)) (T : Λ → C) (w : CategoryTheory.Functor C X)
        (u : CategoryTheory.Functor X X') (uStar : CategoryTheory.Functor X' X) (v : CategoryTheory.Functor Y Y') (vStar : CategoryTheory.Functor Y' Y)
        (f : CategoryTheory.Functor X Y) (g : CategoryTheory.Functor X' Y') (a : CategoryTheory.Adjunction u uStar) (b : CategoryTheory.Adjunction v vStar)
        (cell : CategoryTheory.TwoSquare uStar g f vStar)
        [(CategoryTheory.Functor.comp w (CategoryTheory.Functor.comp f v)).Additive] [(CategoryTheory.Functor.comp w (CategoryTheory.Functor.comp u g)).Additive],
      CategoryTheory.JointlyReflectIsomorphisms r →
      (∀ A, ∃ n, ∃ p : Fin n → Λ, Nonempty (CategoryTheory.Retract A (CategoryTheory.Limits.biproduct (T ∘ p)))) →
      let m : Quiver.Hom (CategoryTheory.Functor.comp f v) (CategoryTheory.Functor.comp u g) := (CategoryTheory.mateEquiv a b).symm cell
      CategoryTheory.IsIso (CategoryTheory.Functor.whiskerLeft w m) ↔
        ∀ i j, CategoryTheory.IsIso ((r i).map (m.app (w.obj (T j))))
) ∧
(
  ∀ (C D I : Type) [CategoryTheory.SmallCategory C] [CategoryTheory.SmallCategory D]
        [CategoryTheory.Preadditive C] [CategoryTheory.Preadditive D] [CategoryTheory.Limits.HasFiniteBiproducts C] [CategoryTheory.Limits.HasFiniteBiproducts D]
        [CategoryTheory.IsIdempotentComplete C] (F : CategoryTheory.Functor C D) [F.Additive] [F.Faithful]
        (T : I → C) (V : I → D) (_e : ∀ i, CategoryTheory.Iso (F.obj (T i)) (V i)),
      (∀ X, ∃ n, ∃ u : Fin n → I, Nonempty (CategoryTheory.Retract X (CategoryTheory.Limits.biproduct (T ∘ u)))) →
      (∀ Y, ∃ n, ∃ v : Fin n → I, Nonempty (CategoryTheory.Retract Y (CategoryTheory.Limits.biproduct (V ∘ v)))) →
      (F.IsEquivalence ↔ ∀ i j, Function.Surjective (F.map (X := T i) (Y := T j)))
) ∧
(
  ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
        [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (A : Module.End ℂ V)
        (B : Module.End ℂ W) (q : ℝ) (w z : ℤ),
      0 < q → (∀ α, A.HasEigenvalue α → ‖α‖ ≤ q ^ ((w : ℝ) / 2)) →
      (∀ β, B.HasEigenvalue β → ‖β‖ ≤ q ^ ((z : ℝ) / 2)) →
      ∀ n : ℕ, let t := LinearMap.trace ℂ (TensorProduct ℂ V W) ((TensorProduct.map A B) ^ n)
      t = LinearMap.trace ℂ V (A ^ n) * LinearMap.trace ℂ W (B ^ n) ∧
        ‖t‖ ≤ (Module.finrank ℂ V : ℝ) * (Module.finrank ℂ W : ℝ) *
          (q ^ (((w + z : ℤ) : ℝ) / 2)) ^ n
) ∧
(
  ∀ (R L S T Λ : Type) [CommRing R] [AddCommGroup L]
        [Ring S] [Algebra R S] [Ring T] [Algebra R T]
        (s : S →ₐ[R] AddMonoidAlgebra R L) (t : T →ₐ[R] AddMonoidAlgebra R L)
        (B : Module.Basis Λ R S) (g : Λ → T) (I J : Λ → Type)
        [∀ k, Fintype (I k)] [∀ k, Fintype (J k)]
        (u : ∀ k, I k → L) (v : ∀ k, J k → L)
        (P : ∀ k, Matrix (I k) (J k) R) (Q : ∀ k, Matrix (J k) (I k) R),
      Function.Injective t →
      (∀ k i j, u k i ≠ v k j → P k i j = 0) →
      (∀ k, s (B k) = ∑ i, AddMonoidAlgebra.single (u k i) ((P k * Q k) i i)) →
      (∀ k, t (g k) = ∑ j, AddMonoidAlgebra.single (v k j) ((Q k * P k) j j)) →
      ∃! b : S →ₐ[R] T, (∀ a, t (b a) = s a) ∧ ∀ k, b (B k) = g k
) :=
  ⟨RelayProof.ForAll.LanglandsGroups.Relay.mixed_center_criterion,
   RelayProof.ForAll.LanglandsGroups.Relay.parahoric_generation,
   RelayProof.ForAll.LanglandsGroups.Relay.Endoscopy.normalized_transfer,
   RelayProof.ForAll.LanglandsGaloisGeo.Relay.Excursion.coordinate_product,
   RelayProof.ForAll.LanglandsGaloisGeo.Relay.twisted_descent,
   RelayProof.ForAll.LanglandsGaloisGeo.Relay.Six.stratified_mate,
   RelayProof.ForAll.LanglandsGaloisGeo.Relay.Satake.split_iff,
   RelayProof.ForAll.LanglandsGaloisGeo.Relay.Weil.tensor_traces,
   RelayProof.ForAll.LanglandsGroups.Relay.Endoscopy.graded_transfer⟩
