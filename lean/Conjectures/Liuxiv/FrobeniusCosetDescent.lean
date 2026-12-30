import Conjectures.Liuxiv.LGroupHomomorphism
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Descent of Frobenius cosets modulo inertia

Jihao Liu, liuxiv:2612.0205v1, proof of Theorem 3.1, pp. 9–10.
In v2 this is the choice of a Frobenius lift in Set-up 2.1(5), pp. 8–9,
used by Proposition 2.5, pp. 15–16. Here `W` models the local group.
Inertia need only be normal in this local group.

## Declarations

The entry point is `Conjectures.Liuxiv.FrobeniusCosetDescent`. In the namespace
`Liuxiv.FrobeniusCosetDescent`, `descend` gives the data over the quotient
and `transfer` acts on the twisted conjugacy classes of a quotient fibre.

## Alignment

* `existsUnique_descend_iff` characterizes the obstruction to descent.
  The two actions are trivial on inertia in both directions. Triviality
  of the cocycle there is a conclusion in the forward direction.
* `lift_independence` identifies the actions, cocycle and full map on a fibre.
* `transfer_lift` computes the image using any lift. `transfer_well_defined`
  allows the lift and the representative to vary simultaneously.

## Checks

The quotient construction uses no section, commutativity or finiteness.
One can test different lifts in a direct product with the kernel of the
first projection. The second projection into a nontrivial abelian factor
instead gives a cocycle for trivial actions that cannot descend.

From the Lean project root, use `lake build Conjectures.Liuxiv.FrobeniusCosetDescent`
to build the module and `lake env leanchecker -v Conjectures.Liuxiv.FrobeniusCosetDescent`
to replay it independently.
-/

namespace Liuxiv.FrobeniusCosetDescent

open Liuxiv.LGroupHomomorphism
open QuotientGroup (mk' lift mk'_surjective)

variable {G H W : Type*} [Group G] [Group H] [Group W]
  {σ : W →* MulAut G} {τ : W →* MulAut H}
  (d : WeilCocycleData σ τ) (I : Subgroup W) [I.Normal]
  (hσ : I ≤ σ.ker) (hτ : I ≤ τ.ker) (ha : ∀ i ∈ I, d.a i = 1)

include ha in
private theorem same_cocycle {w v : W} (h : mk' I w = mk' I v) : d.a w = d.a v := by
  obtain ⟨i, hi, rfl⟩ := (QuotientGroup.mk'_eq_mk' I).mp h
  rw [d.cocycle, ha i hi, map_one, mul_one]

/-- Our descent uses no choice of section of the quotient group. -/
def descend : WeilCocycleData (lift I σ hσ) (lift I τ hτ) where
  f := d.f
  a := Quotient.lift d.a (fun _ _ h => same_cocycle d I ha (Quotient.sound h))
  cocycle := by
    intro q p
    obtain ⟨w, rfl⟩ := mk'_surjective I q
    obtain ⟨v, rfl⟩ := mk'_surjective I p
    rw [← map_mul]
    exact d.cocycle w v
  intertwine := by
    intro q g
    obtain ⟨w, rfl⟩ := mk'_surjective I q
    exact d.intertwine w g

theorem descend_f : (descend d I hσ hτ ha).f = d.f := rfl

theorem descend_a (w : W) : (descend d I hσ hτ ha).a (mk' I w) = d.a w := rfl

/-- The only obstruction to unique descent is the restriction of the cocycle. -/
theorem existsUnique_descend_iff :
    (∃! e : WeilCocycleData (lift I σ hσ) (lift I τ hτ),
      e.f = d.f ∧ ∀ w, e.a (mk' I w) = d.a w) ↔ ∀ i ∈ I, d.a i = 1 := by
  constructor
  · rintro ⟨e, ⟨_, he⟩, _⟩ i hi
    have h : mk' I i = 1 := (QuotientGroup.eq_one_iff i).mpr hi
    rw [← he, h, cocycle_one]
  · intro h
    refine ⟨descend d I hσ hτ h, ⟨rfl, fun _ => rfl⟩, ?_⟩
    rintro e ⟨hf, he⟩
    apply WeilCocycleData.ext
    · exact hf
    · funext q
      obtain ⟨w, rfl⟩ := mk'_surjective I q
      exact he w

include hσ hτ ha in
theorem lift_independence {w v : W} (h : mk' I w = mk' I v) :
    σ w = σ v ∧ τ w = τ v ∧ d.a w = d.a v ∧ cosetMap d w = cosetMap d v := by
  have he := same_cocycle d I ha h
  exact ⟨congrArg (lift I σ hσ) h, congrArg (lift I τ hτ) h, he,
    funext fun t => congrArg (d.f t * ·) he⟩

/-- Twisted conjugacy classes in the fibre over a given element. -/
def fibreSetoid (φ : W →* MulAut G) (w : W) : Setoid G where
  r := TwistedConj φ w
  iseqv := twistedConj_equivalence φ w

abbrev Classes (φ : W →* MulAut G) (w : W) := Quotient (fibreSetoid φ w)

def classOf (φ : W →* MulAut G) (w : W) (t : G) : Classes φ w :=
  Quotient.mk (fibreSetoid φ w) t

/-- Transfer on quotient fibres is defined before choosing any lift. -/
def transfer (q : W ⧸ I) : Classes (lift I σ hσ) q → Classes (lift I τ hτ) q :=
  Quotient.map (cosetMap (descend d I hσ hτ ha) q)
    (fun _ _ h => cosetMap_twistedConj (descend d I hσ hτ ha) q h)

theorem transfer_lift {q : W ⧸ I} (w : W) (hw : mk' I w = q) (t : G) :
    transfer d I hσ hτ ha q (classOf (lift I σ hσ) q t) =
      classOf (lift I τ hτ) q (d.f t * d.a w) := by
  subst q
  rfl

include hσ hτ ha in
theorem transfer_well_defined {w v : W} {x y : G} (hw : mk' I w = mk' I v)
    (ht : TwistedConj σ w x y) :
    TwistedConj τ v (d.f x * d.a w) (d.f y * d.a v) := by
  obtain ⟨g, hg⟩ := cosetMap_twistedConj d w ht
  obtain ⟨_, htau, ha', _⟩ := lift_independence d I hσ hτ ha hw
  refine ⟨g, ?_⟩
  rw [← htau, ← ha']
  exact hg

end Liuxiv.FrobeniusCosetDescent
