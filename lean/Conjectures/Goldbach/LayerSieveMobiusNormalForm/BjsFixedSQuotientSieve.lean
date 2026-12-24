import Mathlib

/-!
A self-contained finite-list bridge for a fixed least-factor fiber.
A caller may pass a duplicate-free enumeration `ps` of the actual layer
`{p | p in centralI N and (N-p).minFac = s}`.  The eligibility premise is
exactly what actual layer membership supplies: p < N and s divides N-p.
This file proves only the finite quotient/sieve reindexing.  It contains no
prime-distribution or AP error estimate.
-/
namespace MobiusBJSFiberBridge20261218

/-- The fixed-s part of an input enumeration for which the quotient is defined. -/
noncomputable def layerFiber (N s : Nat) (ps : List Nat) : List Nat := by
  classical
  exact ps.filter (fun p => decide (Nat.lt p N /\ Dvd.dvd s (N - p)))

/-- The quotient map b = (N-p)/s on a fixed-s fiber. -/
def quotientMap (N s p : Nat) : Nat := (N - p) / s

/-- The finite quotient enumeration, retaining multiplicity until injectivity is proved. -/
noncomputable def quotientFiber (N s : Nat) (ps : List Nat) : List Nat :=
  (layerFiber N s ps).map (quotientMap N s)

/-- Avoiding q in the quotient is equivalent to avoiding s*q in N-p. -/
def quotientSieveCondition (Q : List Nat) (b : Nat) : Prop :=
  forall q, List.Mem q Q -> ¬ Dvd.dvd q b

def productSieveCondition (N s : Nat) (Q : List Nat) (p : Nat) : Prop :=
  forall q, List.Mem q Q -> ¬ Dvd.dvd (s * q) (N - p)

/-- The p-side form of the sieve on the quotient b. -/
noncomputable def roughFiber (N s : Nat) (ps Q : List Nat) : List Nat := by
  classical
  exact (layerFiber N s ps).filter
    (fun p => decide (productSieveCondition N s Q p))

/-- The quotient fiber after sieving by every q in Q. -/
noncomputable def roughQuotientFiber (N s : Nat) (ps Q : List Nat) : List Nat := by
  classical
  exact (quotientFiber N s ps).filter
    (fun b => decide (quotientSieveCondition Q b))

/-- Membership in a layer fiber exposes the divisibility needed for exact division. -/
theorem layerFiber_member_data {N s : Nat} {ps : List Nat} {p : Nat}
    (hp : List.Mem p (layerFiber N s ps)) :
    Nat.lt p N /\ Dvd.dvd s (N - p) := by
  classical
  exact of_decide_eq_true (List.mem_filter.mp hp).2

/-- The exact arithmetic correspondence between quotient divisibility and
product-modulus divisibility on a fixed-s fiber. -/
theorem quotient_dvd_iff_product_dvd {N s p q : Nat}
    (hs : Dvd.dvd s (N - p)) :
    Iff (Dvd.dvd q ((N - p) / s)) (Dvd.dvd (s * q) (N - p)) := by
  exact Nat.dvd_div_iff_mul_dvd (a := q) hs

/-- For any finite list Q, the quotient sieve condition is exactly the
product-modulus sieve condition on its p preimage. -/
theorem sieve_condition_iff {N s p : Nat} (Q : List Nat)
    (hs : Dvd.dvd s (N - p)) :
    quotientSieveCondition Q ((N - p) / s) <->
      productSieveCondition N s Q p := by
  classical
  constructor
  intro h q hq hd
  exact h q hq ((quotient_dvd_iff_product_dvd hs).2 hd)
  intro h q hq hd
  exact h q hq ((quotient_dvd_iff_product_dvd hs).1 hd)

/-- Equal quotients in one fixed-s fiber have equal original indices. -/
theorem quotientMap_injective_on_fiber {N s : Nat} {ps : List Nat}
    {p1 p2 : Nat}
    (hp1 : List.Mem p1 (layerFiber N s ps))
    (hp2 : List.Mem p2 (layerFiber N s ps))
    (heq : quotientMap N s p1 = quotientMap N s p2) : p1 = p2 := by
  classical
  have h1 := layerFiber_member_data hp1
  have h2 := layerFiber_member_data hp2
  have hm1 := Nat.mul_div_cancel' h1.2
  have hm2 := Nat.mul_div_cancel' h2.2
  have hsub : N - p1 = N - p2 := by
    calc
      N - p1 = s * ((N - p1) / s) := hm1.symm
      _ = s * ((N - p2) / s) := by
        change (N - p1) / s = (N - p2) / s at heq
        rw [heq]
      _ = N - p2 := hm2
  have hsum1 : p1 + (N - p1) = N :=
    Nat.add_sub_of_le (Nat.le_of_lt h1.1)
  have hsum2 : p2 + (N - p2) = N :=
    Nat.add_sub_of_le (Nat.le_of_lt h2.1)
  have hsum2' : p2 + (N - p1) = N := by
    rw [← hsub] at hsum2
    exact hsum2
  exact Nat.add_right_cancel (hsum1.trans hsum2'.symm)

/-- Filtering a duplicate-free list preserves duplicate-freedom. -/
theorem nodup_filter_preserved {alpha : Type} (pred : alpha -> Bool)
    {xs : List alpha} (hxs : List.Nodup xs) :
    List.Nodup (xs.filter pred) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hcons := List.nodup_cons.mp hxs
    simp only [List.filter_cons]
    split
    case isTrue hpred =>
      apply List.nodup_cons.mpr
      constructor
      intro ha
      exact hcons.1 (List.mem_filter.mp ha).1
      exact ih hcons.2
    case isFalse hpred =>
      exact ih hcons.2

/-- An injective map on the entries of a duplicate-free list remains nodup. -/
theorem nodup_map_of_injective_on_list {alpha beta : Type}
    (f : alpha -> beta) {xs : List alpha} (hxs : List.Nodup xs)
    (hinj : forall a, List.Mem a xs -> forall b, List.Mem b xs ->
      f a = f b -> a = b) :
    List.Nodup (xs.map f) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hcons := List.nodup_cons.mp hxs
    have hinjTail : forall x, List.Mem x xs -> forall y, List.Mem y xs ->
        f x = f y -> x = y := by
      intro x hx y hy hxy
      exact hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy
    have hmapTail := ih hcons.2 hinjTail
    apply List.nodup_cons.mpr
    constructor
    intro ha
    obtain ⟨b, hb, hEq⟩ := List.mem_map.mp ha
    have hab : a = b := hinj a List.mem_cons_self b
      (List.mem_cons_of_mem _ hb) hEq.symm
    subst b
    exact hcons.1 hb
    exact hmapTail

/-- The quotient sieve is exactly the image of the p-side fiber sieve. -/
theorem rough_quotient_eq_map_rough_fiber (N s : Nat) (ps Q : List Nat) :
    roughQuotientFiber N s ps Q =
      (roughFiber N s ps Q).map (quotientMap N s) := by
  classical
  unfold roughQuotientFiber quotientFiber roughFiber
  rw [List.filter_map]
  apply congrArg (List.map (quotientMap N s))
  apply List.filter_congr
  intro p hp
  have hdata := layerFiber_member_data hp
  change decide (quotientSieveCondition Q ((N - p) / s)) =
    decide (productSieveCondition N s Q p)
  exact congrArg (fun P : Prop => decide P)
    (propext (sieve_condition_iff Q hdata.2))

/-- Exact count equality for finite-list enumerations; multiplicities agree
pointwise under the quotient map. -/
theorem rough_quotient_length_eq_rough_fiber (N s : Nat) (ps Q : List Nat) :
    (roughQuotientFiber N s ps Q).length =
      (roughFiber N s ps Q).length := by
  rw [rough_quotient_eq_map_rough_fiber]
  simp

/-- Eligibility premise that identifies the filtered input with an actual
least-factor layer enumeration. -/
theorem layerFiber_eq_of_eligible (N s : Nat) (ps : List Nat)
    (hEligible : forall p, List.Mem p ps ->
      Nat.lt p N /\ Dvd.dvd s (N - p)) :
    layerFiber N s ps = ps := by
  classical
  unfold layerFiber
  apply List.filter_eq_self.mpr
  intro p hp
  exact decide_eq_true_eq.mpr (hEligible p hp)

/-- On a duplicate-free enumeration of eligible p-values, the quotient
enumeration is also duplicate-free, so its list length is a genuine finite
set cardinality rather than a multiplicity count. -/
theorem quotientFiber_nodup_of_eligible {N s : Nat} {ps : List Nat}
    (hps : List.Nodup ps)
    (hEligible : forall p, List.Mem p ps ->
      Nat.lt p N /\ Dvd.dvd s (N - p)) :
    List.Nodup (quotientFiber N s ps) := by
  classical
  rw [quotientFiber, layerFiber_eq_of_eligible N s ps hEligible]
  apply nodup_map_of_injective_on_list (quotientMap N s) hps
  intro p hp q hq heq
  have hp' : List.Mem p (layerFiber N s ps) := by
    rw [layerFiber_eq_of_eligible N s ps hEligible]
    exact hp
  have hq' : List.Mem q (layerFiber N s ps) := by
    rw [layerFiber_eq_of_eligible N s ps hEligible]
    exact hq
  exact quotientMap_injective_on_fiber hp' hq' heq

/-- The sieved quotient enumeration has the same no-duplicate property. -/
theorem roughQuotient_nodup_of_nodup {N s : Nat} {ps Q : List Nat}
    (hps : List.Nodup ps) :
    List.Nodup (roughQuotientFiber N s ps Q) := by
  classical
  rw [rough_quotient_eq_map_rough_fiber]
  apply nodup_map_of_injective_on_list (quotientMap N s)
  case hxs =>
    apply nodup_filter_preserved
    exact nodup_filter_preserved _ hps
  case hinj =>
    intro p hp q hq heq
    have hp' : List.Mem p (layerFiber N s ps) :=
      (List.mem_filter.mp hp).1
    have hq' : List.Mem q (layerFiber N s ps) :=
      (List.mem_filter.mp hq).1
    exact quotientMap_injective_on_fiber hp' hq' heq


end MobiusBJSFiberBridge20261218

