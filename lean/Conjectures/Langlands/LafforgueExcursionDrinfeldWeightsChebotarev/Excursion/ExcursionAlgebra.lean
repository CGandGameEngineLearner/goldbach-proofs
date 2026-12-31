
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.Excursion.Coefficient


noncomputable section
namespace LFInfra.Excursion
open TensorProduct
universe u
variable {K : Type u} {D Γ H : Type*} [Field K] [Group D] [Group Γ]
variable [AddCommGroup H] [Module K H] {I J : Type}

namespace Coefficient
variable (c d : Coefficient K D I)

def plus : Coefficient K D I where
  W := ModuleCat.of K (c.W × d.W)
  finite := by
    have := c.finite
    have := d.finite
    exact inferInstanceAs (Module.Finite K (c.W × d.W))
  dual := c.dual.prod d.dual
  x := (c.x, d.x)
  ξ := c.ξ.coprod d.ξ
  fixed g := Prod.ext (c.fixed g) (d.fixed g)
  cofixed g v := congrArg₂ (· + ·) (c.cofixed g v.1) (d.cofixed g v.2)

lemma value_plus : (c.plus d).value = c.value + d.value := rfl

def scalar (r : K) : Coefficient K D I where
  W := ModuleCat.of K K
  finite := inferInstanceAs (Module.Finite K K)
  dual := 1
  x := r
  ξ := LinearMap.id
  fixed _ := rfl
  cofixed _ _ := rfl

/-- Creation, tuple action, annihilation on the common space H. -/
def excursion (T : Representation K (I → Γ) (H ⊗[K] c.W)) (x : I → Γ) :
    Module.End K H := c.A H ∘ₗ T x ∘ₗ c.C H

end Coefficient

variable (O : Coordinate K D)

/-- Realizability is needed only for functions in the chosen invariant coordinate algebra. -/
def Covered := ∀ {I : Type} [Finite I] (f : O.ring I),
  ∃ c : Coefficient K D I, c.value = f.val

/-- Coefficient descent, additivity, and two tensor naturality squares.
Right creation intertwines the right action. Right annihilation intertwines the left action. -/
structure ExcursionSystem (O : Coordinate K D) (Γ H : Type*) [Group Γ] [AddCommGroup H] [Module K H] where
  cover : Covered O
  act : ∀ {I : Type} [Finite I] (c : Coefficient K D I),
    Representation K (I → Γ) (H ⊗[K] c.W)
  unit : ∀ {I : Type} [Finite I] (r : K) (x : I → Γ),
    (Coefficient.scalar r).excursion (act (I := I) (Coefficient.scalar r)) x =
      algebraMap K (Module.End K H) r
  add : ∀ {I : Type} [Finite I] (c d : Coefficient K D I) (x : I → Γ),
    (c.plus d).excursion (act (c.plus d)) x =
      c.excursion (act c) x + d.excursion (act d) x
  descend : ∀ {I J : Type} [Finite I] [Finite J] (w : I → List J)
    (c : Coefficient K D I) (d : Coefficient K D J), d.value = c.value ∘ words w →
    ∀ x : J → Γ, d.excursion (act d) x = c.excursion (act c) (words w x)
  right : ∀ {I J : Type} [Finite I] [Finite J] (c : Coefficient K D I)
    (d : Coefficient K D J) (y : J → Γ) (v : H ⊗[K] d.W),
    act (c.union d) (Sum.elim 1 y) (c.insert H d v) = c.insert H d (act d y v)
  left : ∀ {I J : Type} [Finite I] [Finite J] (c : Coefficient K D I)
    (d : Coefficient K D J) (x : I → Γ) (v : H ⊗[K] (c.union d).W),
    c.contract H d (act (c.union d) (Sum.elim x 1) v) = act c x (c.contract H d v)

namespace ExcursionSystem
variable {O} [Finite I] [Finite J] (E : ExcursionSystem O Γ H)

def S (f : O.ring I) (x : I → Γ) : Module.End K H :=
  (E.cover f).choose.excursion (E.act (E.cover f).choose) x

theorem coefficient (f : O.ring I) (x : I → Γ) (c : Coefficient K D I) (h : c.value = f.val) :
    E.S f x = c.excursion (E.act c) x := by
  have e := E.descend (fun i : I => [id i]) c (E.cover f).choose (by
    rw [(E.cover f).choose_spec, h]
    funext z
    rw [Function.comp_apply, words_single id]; rfl) x
  rw [words_single id] at e
  exact e

theorem substitution (w : I → List J) (f : O.ring I) (x : J → Γ) :
    E.S (O.pull w f) x = E.S f (words w x) :=
  E.descend w _ _ (by rw [(E.cover f).choose_spec, (E.cover (O.pull w f)).choose_spec]; rfl) x

theorem merging (ζ : I → J) (f : O.ring I) (x : J → Γ) :
    E.S (O.reindex ζ f) x = E.S f (x ∘ ζ) := by
  rw [Coordinate.reindex, E.substitution, words_single]

theorem tensor (c : Coefficient K D I) (d : Coefficient K D J) (x : I → Γ) (y : J → Γ) :
    (c.union d).excursion (E.act (c.union d)) (Sum.elim x y) =
      c.excursion (E.act c) x * d.excursion (E.act d) y := by
  have h : Sum.elim x y = Sum.elim x (1 : J → Γ) * Sum.elim (1 : I → Γ) y := by
    funext i
    cases i <;> simp
  apply LinearMap.ext
  intro v
  simp only [Coefficient.excursion, LinearMap.comp_apply, mul_apply_eq_comp]
  rw [h, map_mul, mul_apply_eq_comp, ← c.insert_C, E.right, ← c.A_contract,
    E.left, c.contract_insert]

theorem disjoint (f : O.ring I) (h : O.ring J) (x : I → Γ) (y : J → Γ) :
    E.S (O.box f h) (Sum.elim x y) = E.S f x * E.S h y := by
  obtain ⟨c,hc⟩ := E.cover f
  obtain ⟨d,hd⟩ := E.cover h
  rw [E.coefficient f x c hc, E.coefficient h y d hd, ← E.tensor]
  apply E.coefficient
  funext z
  rw [Coefficient.value_union, hc, hd, Coordinate.box_apply]

theorem commute (f : O.ring I) (h : O.ring J) (x : I → Γ) (y : J → Γ) :
    Commute (E.S f x) (E.S h y) := by
  change E.S f x * E.S h y = E.S h y * E.S f x
  rw [← E.disjoint, ← E.disjoint]
  have e : O.box f h = O.reindex Sum.swap (O.box h f) := by
    apply Subtype.ext
    funext z
    rw [Coordinate.box_apply, Coordinate.reindex_apply, Coordinate.box_apply, mul_comm]
    rfl
  rw [e, E.merging, show Sum.elim x y ∘ Sum.swap = Sum.elim y x by funext i; cases i <;> rfl]

def generators : Set (Module.End K H) :=
  {a | ∃ (I : Type) (_ : Finite I) (f : O.ring I) (x : I → Γ), E.S f x = a}

def algebra := Algebra.adjoin K E.generators

theorem commutative : IsMulCommutative E.algebra := by
  apply Algebra.isMulCommutative_adjoin
  rintro _ ⟨I,_,f,x,rfl⟩ _ ⟨J,_,h,y,rfl⟩ _
  exact E.commute f h x y

lemma S_mul (x : I → Γ) (f g : O.ring I) : E.S (f*g) x = E.S f x * E.S g x := by
  have he : f*g = O.reindex (Sum.elim id id) (O.box f g) := by
    apply Subtype.ext
    funext z
    rw [Coordinate.reindex_apply, Coordinate.box_apply]
    rfl
  rw [he, E.merging, show x ∘ Sum.elim id id = Sum.elim x x by funext i; cases i <;> rfl,
    E.disjoint]

lemma S_add (x : I → Γ) (f g : O.ring I) : E.S (f+g) x = E.S f x + E.S g x := by
  obtain ⟨c,hc⟩ := E.cover f
  obtain ⟨d,hd⟩ := E.cover g
  rw [E.coefficient f x c hc, E.coefficient g x d hd, ← E.add]
  apply E.coefficient
  rw [Coefficient.value_plus, hc, hd]
  rfl

lemma S_scalar (x : I → Γ) (r : K) :
    E.S (algebraMap K (O.ring I) r) x = algebraMap K (Module.End K H) r := by
  rw [← E.unit r x]
  exact E.coefficient _ _ _ rfl

def evaluate (x : I → Γ) : O.ring I →ₐ[K] E.algebra where
  toFun f := ⟨E.S f x, Algebra.subset_adjoin ⟨I, inferInstance, f, x, rfl⟩⟩
  map_one' := Subtype.ext (by simpa only [map_one] using! E.S_scalar x 1)
  map_mul' f g := Subtype.ext (E.S_mul x f g)
  map_zero' := Subtype.ext (by simpa only [map_zero] using! E.S_scalar x 0)
  map_add' f g := Subtype.ext (E.S_add x f g)
  commutes' r := Subtype.ext (E.S_scalar x r)

def extract (ν : E.algebra →ₐ[K] K) : Pseudo O Γ where
  atTuple x := ν.comp (E.evaluate x)
  natural w x f := congrArg ν (Subtype.ext (E.substitution w f x))

end ExcursionSystem
end LFInfra.Excursion
