import Lib.Shimura.WeakNeron.FibreConnected.Constancy

/-! # Connectedness of the closed fibre of a proper integral scheme -/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
namespace New.WeakNeron.FibreConnected
open Variety

private theorem exists_unit_prime (R : Type) [CommRing R] [IsLocalRing R] :
    ∃ n : ℕ, n.Prime ∧ IsUnit (n : R) := by
  rcases isUnit_or_isUnit_one_sub_self (3 : R) with h | h
  · exact ⟨3, Nat.prime_three, by simpa using h⟩
  · refine ⟨2, Nat.prime_two, ?_⟩
    have e : (1 - 3 : R) = -((2 : ℕ) : R) := by push_cast; ring
    rw [e] at h
    exact (IsUnit.neg_iff _).1 h

/-- The closed fibre of any proper integral scheme over an absolutely
integrally closed valuation ring is connected. -/
theorem isConnected_special {V : Type} [CommRing V] [IsAbsIntegrallyClosedLocal V]
    [PreValuationRing V] {X : Scheme.{0}} [IsIntegral X] (f : X ⟶ Spec (.of V)) [IsProper f] :
    _root_.IsConnected (f ⁻¹' {closedPoint V}) := by
  change _root_.IsConnected (closedSet f)
  rw [isConnected_iff_connectedSpace]
  have hn : (closedSet f).Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    exact ((specializes_closedPoint (f x)).mem_closed f.isClosedMap.isClosed_range
      (Set.mem_range_self x) : closedPoint V ∈ Set.range f)
  obtain ⟨ℓ, hprime, hℓ⟩ := exists_unit_prime V
  have : NeZero ℓ := ⟨hprime.ne_zero⟩
  have : Fact (1 < ℓ) := ⟨hprime.one_lt⟩
  refine { toPreconnectedSpace := preconnectedSpace_iff_clopen.mpr (fun U hU => ?_), toNonempty := hn.to_subtype }
  by_cases h : U.Nonempty
  · right
    obtain ⟨u, hu⟩ := h
    let l := (LocallyConstant.const (closedSet f) (1 : ZMod ℓ)).indicator hU
    obtain ⟨a, ha⟩ := constancy f hℓ l
    apply Set.eq_univ_of_forall
    intro x
    by_contra hx
    have he := (ha u).trans (ha x).symm
    rw [show l u = 1 from LocallyConstant.indicator_of_mem _ hU hu,
      show l x = 0 from LocallyConstant.indicator_of_notMem _ hU hx] at he
    exact one_ne_zero he
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp h)

end New.WeakNeron.FibreConnected
