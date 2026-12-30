import Lift182
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
noncomputable section
open Polynomial IsLocalRing
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [Finite (ResidueField R)]
  [IsAdicComplete (maximalIdeal R) R] (p : ℕ) [Fact p.Prime] [CharP R p]
local notation "q" => Nat.card (ResidueField R)

def digit (x : ResidueField R) : R := (unique_digit p x).choose

theorem digit_spec (x : ResidueField R) : digit p x ^ q = digit p x ∧ residue R (digit p x) = x :=
  (unique_digit p x).choose_spec.1

theorem digit_eq (x : ResidueField R) (a : R) (ha : a ^ q = a) (hr : residue R a = x) :
    digit p x = a := ((unique_digit p x).choose_spec.2 a ⟨ha,hr⟩).symm

def coefficientField (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [Finite (ResidueField R)]
    [IsAdicComplete (maximalIdeal R) R] [CharP R p] : ResidueField R →+* R where
  toFun := digit p
  map_zero' := digit_eq p 0 0 (zero_pow (ne_of_gt (Nat.card_pos))) (map_zero _)
  map_one' := digit_eq p 1 1 (one_pow _) (map_one _)
  map_add' x y := by
    apply digit_eq
    · obtain ⟨n,hn⟩ := residue_power p R
      rw [hn,add_pow_expChar_pow,← hn,(digit_spec p x).1,(digit_spec p y).1]
    rw [map_add,(digit_spec p x).2,(digit_spec p y).2]
  map_mul' x y := by
    apply digit_eq
    · rw [mul_pow,(digit_spec p x).1,(digit_spec p y).1]
    rw [map_mul,(digit_spec p x).2,(digit_spec p y).2]

theorem coefficient_surjective :
    Function.Surjective ((Ideal.Quotient.mk (maximalIdeal R)).comp (coefficientField p R)) :=
  fun x => ⟨x,(digit_spec p x).2⟩
#print axioms coefficient_surjective
