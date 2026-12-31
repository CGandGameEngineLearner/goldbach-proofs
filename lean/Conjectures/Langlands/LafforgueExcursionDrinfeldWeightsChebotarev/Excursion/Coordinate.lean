
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Basic.Finite.Sum


noncomputable section
namespace LFInfra.Excursion
variable {K D Γ : Type*} [Field K] [Group D] [Group Γ]
variable {I J : Type}

/-- Substitution by ordered products of legs. A singleton is ordinary reindexing. -/
def words {L M A : Type*} [Monoid A] (w : L → List M) (x : M → A) (i : L) :=
  ((w i).map x).prod

lemma words_map (ρ : Γ →* D) (w : I → List J) (x : J → Γ) :
    ρ ∘ words w x = words w (ρ ∘ x) := by
  funext i
  simp [words, map_list_prod]

/-- Regular functions on the simultaneous conjugation quotient, in a function model.
The choice of coordinate ring is data, so no global density of rational points is assumed. -/
structure Coordinate (K D : Type*) [Field K] [Group D] where
  ring (I : Type) [Finite I] : Subalgebra K ((I → D) → K)
  invariant : ∀ {I : Type} [Finite I] (f : ring I) (x : I → D) (g : D),
    f.val (fun i => g * x i * g⁻¹) = f.val x
  regular : ∀ {I J : Type} [Finite I] [Finite J] (w : I → List J) (f : ring I),
    f.val ∘ words w ∈ ring J

lemma words_single (ζ : I → J) (x : J → Γ) : words (fun i => [ζ i]) x = x ∘ ζ := by
  funext i
  simp [words]

variable [Finite I] [Finite J]
namespace Coordinate
variable (O : Coordinate K D)

def pull (w : I → List J) : O.ring I →ₐ[K] O.ring J where
  toFun f := ⟨_, O.regular w f⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def reindex (ζ : I → J) := O.pull (fun i => [ζ i])

def box (f : O.ring I) (h : O.ring J) : O.ring (I ⊕ J) :=
  O.reindex Sum.inl f * O.reindex Sum.inr h

lemma reindex_apply (ζ : I → J) (f : O.ring I) (x : J → D) :
    (O.reindex ζ f).val x = f.val (x ∘ ζ) := by
  change f.val (words _ x) = _
  rw [words_single]

lemma box_apply (f : O.ring I) (h : O.ring J) (x : I ⊕ J → D) :
    (O.box f h).val x = f.val (x ∘ Sum.inl) * h.val (x ∘ Sum.inr) := by
  change (O.reindex _ f).val x * (O.reindex _ h).val x = _
  rw [reindex_apply, reindex_apply]

end Coordinate

/-- Lafforgue's finite-set formulation. Word substitution includes merging
arbitrary legs and evaluating the last variable at a product. -/
structure Pseudo (O : Coordinate K D) (Γ : Type*) [Group Γ] where
  atTuple : ∀ {I : Type} [Finite I], (I → Γ) → O.ring I →ₐ[K] K
  natural : ∀ {I J : Type} [Finite I] [Finite J] (w : I → List J) (x : J → Γ) (f : O.ring I),
    atTuple x (O.pull w f) = atTuple (words w x) f

theorem Pseudo.ext {O : Coordinate K D} {Γ : Type*} [Group Γ] {P Q : Pseudo O Γ}
    (h : (fun (I : Type) [Finite I] (x : I → Γ) => P.atTuple x) = (fun (I : Type) [Finite I] (x : I → Γ) => Q.atTuple x)) : P = Q := by
  rcases P with ⟨a, ha⟩; rcases Q with ⟨b, hb⟩; dsimp only at h
  have hab : @a = @b := by funext I hI x; exact congrFun (congrFun (congrFun h I) hI) x
  subst hab; rfl

namespace Pseudo
variable {O : Coordinate K D} (P : Pseudo O Γ)

def theta (I : Type) [Finite I] : O.ring I →ₐ[K] ((I → Γ) → K) where
  toFun f x := P.atTuple x f
  map_one' := funext fun _ => map_one _
  map_mul' f g := funext fun _ => map_mul _ f g
  map_zero' := funext fun _ => map_zero _
  map_add' f g := funext fun _ => map_add _ f g
  commutes' r := funext fun x => (P.atTuple x).commutes r

theorem merge (ζ : I → J) (f : O.ring I) (x : J → Γ) :
    P.atTuple x (O.reindex ζ f) = P.atTuple (x ∘ ζ) f := by
  rw [Coordinate.reindex, P.natural]
  rw [words_single]

def parameter (O : Coordinate K D) (ρ : Γ →* D) : Pseudo O Γ where
  atTuple x := (Pi.evalAlgHom K (fun _ => K) (ρ ∘ x)).comp (O.ring _).val
  natural w x f := congrArg f.val (words_map ρ w x).symm

end Pseudo
end LFInfra.Excursion
