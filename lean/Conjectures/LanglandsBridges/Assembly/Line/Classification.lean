import Conjectures.LanglandsBridges.AssemblyDegreeCharacter

namespace LiuLine
noncomputable section
open Conjectures.LanglandsBridges
open scoped Classical

variable (k : Type) [Field k]
def polynomialUnit (p : PrimePoly k) : (RatFunc k)ˣ :=
  Units.mk0 (algebraMap (Polynomial k) (RatFunc k) p.val)
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr p.2.2.ne_zero)

lemma ord_prime (p q : PrimePoly k) :
    ord k q (polynomialUnit k p).val = if q = p then 1 else 0 := by
  have h1 : multiplicity q.val (1 : Polynomial k) = 0 :=
    (multiplicity_eq_zero (FiniteMultiplicity.of_not_isUnit q.2.2.not_isUnit one_ne_zero)).2
      fun hd => q.2.2.not_isUnit (isUnit_of_dvd_unit hd isUnit_one)
  simp only [ord, polynomialUnit, Units.val_mk0, RatFunc.num_algebraMap, RatFunc.denom_algebraMap,
    h1, Nat.cast_zero, sub_zero]
  split_ifs with he
  · rw [he, multiplicity_self (FiniteMultiplicity.of_not_isUnit p.2.2.not_isUnit p.2.2.ne_zero)]
    rfl
  · have h : multiplicity q.val p.val = 0 :=
      (multiplicity_eq_zero (FiniteMultiplicity.of_not_isUnit q.2.2.not_isUnit p.2.2.ne_zero)).2
        fun hd => he (Subtype.ext (Polynomial.eq_of_monic_of_associated q.2.1 p.2.1
          (q.2.2.associated_of_dvd p.2.2 hd)))
    rw [h, Nat.cast_zero]

variable [Fintype k]

def PrincipalCondition (α : Place k → ℂˣ) : Prop :=
  ∀ x : (RatFunc k)ˣ, (∏ᶠ i, α i ^ (order k i (diagonal k x i)).toAdd) = 1

set_option maxHeartbeats 800000 in
theorem principal_iff_degree (α : Place k → ℂˣ) :
    PrincipalCondition k α ↔ ∀ i, α i = α none ^ deg k i := by
  constructor
  · intro h i
    cases i with
    | none => simp [deg, Option.elim]
    | some p =>
      have hp := h (polynomialUnit k p)
      rw [finprod_option] at hp
      · simp only [diagonal_apply, order_infty, order_finite, ord_prime] at hp
        rw [finprod_eq_single _ p (by
          intro q hq
          rw [ite_eq_right hq,zpow_zero]), ite_eq_left rfl,zpow_one] at hp
        have hh : (polynomialUnit k p).val.intDegree = p.val.natDegree :=
          RatFunc.intDegree_polynomial
        rw [hh,zpow_neg,zpow_natCast] at hp
        exact (inv_mul_eq_one.mp hp).symm
      · apply (Set.finite_singleton p).subset
        intro q hq
        by_contra hn
        apply hq
        change α (some q) ^
          (order k (some q) (diagonal k (polynomialUnit k p) (some q))).toAdd = 1
        rw [diagonal_apply,order_finite,ord_prime,ite_eq_right (show q ≠ p from hn),zpow_zero]
  · intro h x
    rw [finprod_congr fun i => congrArg (fun a : ℂˣ => a ^ (order k i (diagonal k x i)).toAdd)
      (h i)]
    exact product_formula k (α none) x

set_option maxHeartbeats 800000 in
theorem unramified_line (α : Place k → ℂˣ) (hp : PrincipalCondition k α) :
    HasLine (L k) (K k) (order k) (diagonal k).range α := by
  rw [show α = (fun i => α none ^ deg k i) from funext ((principal_iff_degree k α).mp hp)]
  exact degree_reciprocity k (α none)

#print axioms principal_iff_degree
#print axioms unramified_line

end
end LiuLine
