import Conjectures.Liuxiv.LGroupHomomorphism
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Descent of a Frobenius coset transfer

Jihao Liu, liuxiv:2612.0205v2, Proposition 2.5 (pp. 15–16) and (25.11)
(p. 391). We fix a local group W and its normal inertia subgroup I.
Only the two actions descend a priori. The third inertia condition is
necessary and sufficient for descent of the full cocycle data.
-/

namespace Liuxiv.FrobeniusCosetDescent
open LGroupHomomorphism

variable {W G H : Type*} [Group W] [Group G] [Group H]
  {σ : W →* MulAut G} {τ : W →* MulAut H}
  (d : WeilCocycleData σ τ) (I : Subgroup W) [I.Normal]

/-- The quotient action, for either dual group. -/
def action (φ : W →* MulAut G) (h : I ≤ φ.ker) : W ⧸ I →* MulAut G :=
  QuotientGroup.lift I φ h

theorem action_mk (φ : W →* MulAut G) (h : I ≤ φ.ker) (w : W) :
    action I φ h (QuotientGroup.mk' I w) = φ w := rfl

variable (hσ : I ≤ σ.ker) (hτ : I ≤ τ.ker) (ha : ∀ i ∈ I, d.a i = 1)

theorem cocycle_eq_of_mk_eq (ha : ∀ i ∈ I, d.a i = 1) {w v : W}
    (hw : QuotientGroup.mk' I w = QuotientGroup.mk' I v) : d.a w = d.a v := by
  have h : w⁻¹ * v ∈ I := QuotientGroup.eq.mp hw
  calc
    d.a w = d.a w * τ w (d.a (w⁻¹ * v)) := by rw [ha _ h, map_one, mul_one]
    _ = d.a v := by rw [← d.cocycle, mul_inv_cancel_left]

/-- No section of the quotient map is needed. -/
def descend (hσ : I ≤ σ.ker) (hτ : I ≤ τ.ker) (ha : ∀ i ∈ I, d.a i = 1) :
    WeilCocycleData (action I σ hσ) (action I τ hτ) where
  f := d.f
  a := Quotient.lift d.a (fun _ _ h => cocycle_eq_of_mk_eq d I ha (Quotient.sound h))
  cocycle := by
    intro x y
    induction x using QuotientGroup.induction_on with
    | H w =>
      induction y using QuotientGroup.induction_on with
      | H v => exact d.cocycle w v
  intertwine := by
    intro x g
    induction x using QuotientGroup.induction_on with
    | H w => exact d.intertwine w g

theorem descend_f : (descend d I hσ hτ ha).f = d.f := rfl

theorem descend_mk (w : W) :
    (descend d I hσ hτ ha).a (QuotientGroup.mk' I w) = d.a w := rfl

theorem existsUnique_descend_iff :
    (∃! e : WeilCocycleData (action I σ hσ) (action I τ hτ),
      e.f = d.f ∧ ∀ w, e.a (QuotientGroup.mk' I w) = d.a w) ↔
      ∀ i ∈ I, d.a i = 1 := by
  constructor
  · rintro ⟨e, ⟨_, he⟩, _⟩ i hi
    have hi₁ : QuotientGroup.mk' I i = 1 := (QuotientGroup.eq_one_iff i).mpr hi
    rw [← he, hi₁, cocycle_one]
  · intro h
    refine ⟨descend d I hσ hτ h, ⟨rfl, fun _ => rfl⟩, ?_⟩
    rintro e ⟨hef, hea⟩
    apply WeilCocycleData.ext hef
    funext q
    induction q using QuotientGroup.induction_on with
    | H w => exact hea w

include hσ hτ ha in
theorem lift_independence {w v : W}
    (hw : QuotientGroup.mk' I w = QuotientGroup.mk' I v) :
    σ w = σ v ∧ τ w = τ v ∧ d.a w = d.a v ∧ cosetMap d w = cosetMap d v := by
  have he := cocycle_eq_of_mk_eq d I ha hw
  refine ⟨congrArg (action I σ hσ) hw, congrArg (action I τ hτ) hw, he, ?_⟩
  funext t
  simp only [cosetMap, he]

def orbit (φ : W →* MulAut G) (h : I ≤ φ.ker) (q : W ⧸ I) : Setoid G :=
  ⟨TwistedConj (action I φ h) q, twistedConj_equivalence _ _⟩

abbrev Classes (φ : W →* MulAut G) (h : I ≤ φ.ker) (q : W ⧸ I) :=
  Quotient (orbit I φ h q)

def transfer (hσ : I ≤ σ.ker) (hτ : I ≤ τ.ker) (ha : ∀ i ∈ I, d.a i = 1)
    (q : W ⧸ I) : Classes I σ hσ q → Classes I τ hτ q :=
  Quotient.map (cosetMap (descend d I hσ hτ ha) q)
    (fun _ _ h => cosetMap_twistedConj (descend d I hσ hτ ha) q h)

theorem transfer_lift {q : W ⧸ I} (w : W) (hw : QuotientGroup.mk' I w = q) (t : G) :
    transfer d I hσ hτ ha q (Quotient.mk (orbit I σ hσ q) t) =
      Quotient.mk (orbit I τ hτ q) (d.f t * d.a w) := by
  subst q
  rfl

include hσ hτ ha in
theorem transfer_well_defined {w v : W} {x y : G}
    (hw : QuotientGroup.mk' I w = QuotientGroup.mk' I v) (hxy : TwistedConj σ w x y) :
    TwistedConj τ v (d.f x * d.a w) (d.f y * d.a v) := by
  obtain ⟨_, ht, he, _⟩ := lift_independence d I hσ hτ ha hw
  unfold TwistedConj
  rw [← ht, ← he]
  exact cosetMap_twistedConj d w hxy

end Liuxiv.FrobeniusCosetDescent
