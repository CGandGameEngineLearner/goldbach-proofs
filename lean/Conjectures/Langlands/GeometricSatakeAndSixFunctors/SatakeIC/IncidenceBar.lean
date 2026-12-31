
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.BigOperators


/-! Polynomial incidence tables. Only strict growth of the grading is required. -/
noncomputable section
namespace LFInfra.SatakeIC

open Polynomial Finset IncidenceAlgebra

variable {P : Type*} [PartialOrder P]

abbrev Table (P : Type*) [PartialOrder P] := IncidenceAlgebra ℤ[X] P

structure Grading (P : Type*) [PartialOrder P] where
  ρ : P → ℕ
  strict : StrictMono ρ

variable (w : Grading P)

def Grading.rank (x y : P) : ℕ := w.ρ y - w.ρ x

@[simp] theorem Grading.rank_self (x : P) : w.rank x x = 0 := Nat.sub_self _

theorem Grading.rank_pos {x y : P} (h : x < y) : 0 < w.rank x y :=
  Nat.sub_pos_of_lt (w.strict h)

theorem Grading.split {x z y : P} (h : x ≤ z) (k : z ≤ y) :
    w.rank x z + w.rank z y = w.rank x y := by
  have := w.strict.monotone h
  have := w.strict.monotone k
  unfold rank
  omega

def Unitriangular (f : Table P) : Prop := ∀ x, f x x = 1

def Bounded (f : Table P) : Prop := ∀ x y, x ≤ y → (f x y).natDegree ≤ w.rank x y

/-- Equivalent to strict half-degree on positive ranks, including the zero polynomial. -/
structure Half (f : Table P) : Prop where
  diag : Unitriangular f
  lt : ∀ x y, x < y → 2 * (f x y).natDegree < w.rank x y

variable {w} {f g : Table P}

theorem Half.bounded (hf : Half w f) : Bounded w f := by
  intro x y h
  rcases h.eq_or_lt with rfl | h
  · simp [hf.diag x]
  · have := hf.lt x y h
    omega

theorem Bounded.sub (hf : Bounded w f) (hg : Bounded w g) : Bounded w (f - g) :=
  fun x y h => (natDegree_sub_le _ _).trans (max_le (hf x y h) (hg x y h))

theorem Bounded.add (hf : Bounded w f) (hg : Bounded w g) : Bounded w (f + g) :=
  fun x y h => (natDegree_add_le _ _).trans (max_le (hf x y h) (hg x y h))

variable (w)

/-- On the bounded part this reverses coefficients in the closed interval [0, rank].
Mathlib's reflection fixes indices above the rank, where all coefficients are zero. -/
def bar (f : Table P) : Table P where
  toFun x y := reflect (w.rank x y) (f x y)
  eq_zero_of_not_le' _ _ h := by rw [apply_eq_zero_of_not_le h, reflect_zero]

theorem bar_apply (f : Table P) (x y : P) :
    bar w f x y = reflect (w.rank x y) (f x y) := rfl

theorem coeff_bar (f : Table P) (x y : P) {i : ℕ} (hi : i ≤ w.rank x y) :
    (bar w f x y).coeff i = (f x y).coeff (w.rank x y - i) := by
  rw [bar_apply, coeff_reflect, revAt_le hi]

@[simp] theorem bar_bar (f : Table P) : bar w (bar w f) = f :=
  IncidenceAlgebra.ext fun _ _ _ => reflect_reflect

@[simp] theorem bar_zero : bar w 0 = 0 :=
  IncidenceAlgebra.ext fun _ _ _ => reflect_zero

theorem bar_add (f g : Table P) : bar w (f + g) = bar w f + bar w g :=
  IncidenceAlgebra.ext fun _ _ _ => reflect_add _ _ _

theorem bar_sub (f g : Table P) : bar w (f - g) = bar w f - bar w g :=
  IncidenceAlgebra.ext fun _ _ _ => reflect_sub _ _ _

theorem Unitriangular.bar (hf : Unitriangular f) : Unitriangular (bar w f) := by
  intro x
  simp [bar_apply, hf x, reflect_one]

variable {w}

theorem Bounded.bar (hf : Bounded w f) : Bounded w (bar w f) :=
  fun x y h => natDegree_reflect_le.trans (max_le le_rfl (hf x y h))

variable [LocallyFiniteOrder P]

theorem convolution (f g : Table P) (x y : P) :
    (f * g) x y = ∑ z ∈ Icc x y, f x z * g z y := rfl

theorem Bounded.mul (hf : Bounded w f) (hg : Bounded w g) : Bounded w (f * g) := by
  intro x y _
  rw [convolution]
  apply natDegree_sum_le_of_forall_le
  intro z hz
  obtain ⟨l, r⟩ := mem_Icc.mp hz
  exact (natDegree_mul_le).trans ((Nat.add_le_add (hf x z l) (hg z y r)).trans_eq (w.split l r))

theorem bar_mul (hf : Bounded w f) (hg : Bounded w g) :
    bar w (f * g) = bar w f * bar w g := by
  refine IncidenceAlgebra.ext fun x y _ => ?_
  let rev : ℤ[X] →+ ℤ[X] :=
    ⟨⟨reflect (w.rank x y), reflect_zero⟩, fun _ _ => reflect_add _ _ _⟩
  change rev (∑ z ∈ Icc x y, f x z * g z y) = _
  rw [map_sum, convolution]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨l, r⟩ := mem_Icc.mp hz
  change reflect (w.rank x y) (f x z * g z y) = _
  simp only [bar_apply]
  simpa only [w.split l r] using reflect_mul _ _ (hf x z l) (hg z y r)

variable [DecidableEq P] (w)

omit [LocallyFiniteOrder P] in
theorem bounded_one : Bounded w 1 := by
  intro x y _
  rw [IncidenceAlgebra.one_apply]
  split <;> simp

omit [LocallyFiniteOrder P] in
@[simp] theorem bar_one : bar w 1 = 1 := by
  refine IncidenceAlgebra.ext fun x y _ => ?_
  rw [bar_apply, IncidenceAlgebra.one_apply]
  split
  · subst y
    simp [reflect_one]
  · exact reflect_zero

/-- The bounded part is a subring of the full incidence algebra. -/
def boundedRing : Subring (Table P) :=
  { carrier := {f | Bounded w f}, add_mem' := Bounded.add, mul_mem' := Bounded.mul,
    one_mem' := bounded_one w,
    zero_mem' := by change Bounded w 0; intro x y _; simp [IncidenceAlgebra.zero_apply],
    neg_mem' := by
      intro f hf x y h
      simpa only [IncidenceAlgebra.neg_apply, natDegree_neg] using (show Bounded w f from hf) x y h }

def barEquiv : boundedRing w ≃+* boundedRing w where
  toFun f := ⟨bar w f, Bounded.bar f.property⟩
  invFun f := ⟨bar w f, Bounded.bar f.property⟩
  left_inv _ := Subtype.ext (bar_bar _ _)
  right_inv _ := Subtype.ext (bar_bar _ _)
  map_mul' f g := Subtype.ext (bar_mul f.property g.property)
  map_add' _ _ := Subtype.ext (bar_add _ _ _)

theorem barEquiv_involutive : Function.Involutive (barEquiv w) :=
  fun _ => Subtype.ext (bar_bar _ _)

end LFInfra.SatakeIC
