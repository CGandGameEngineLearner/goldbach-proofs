import Erdos963Fourteen

namespace Erdos963.OrderedAffine

/-- Within one unit residue class, a short set's equal subset sums determine
equal cardinalities by reduction modulo N. -/
theorem ordinary_of_affine_unit_class {N : ℕ} {r : ZMod N} {D : Finset ℤ}
    (hu : IsUnit r) (hclass : ∀ x ∈ D, (x : ZMod N)=r)
    (hshort : D.card<N) (ha : IntegerAffineSet D) : AddDissociated (D : Set ℤ) := by
  intro A hA B hB hsum
  change (∑ x ∈ A, x)=(∑ x ∈ B, x) at hsum
  have hA' : A⊆D := hA
  have hB' : B⊆D := hB
  have modsum (T : Finset ℤ) (hT : T⊆D) :
      ((∑ x ∈ T, x : ℤ) : ZMod N)=(T.card : ZMod N)*r := by
    push_cast
    calc
      (∑ x ∈ T, (x : ZMod N)) = ∑ _x ∈ T, r :=
        Finset.sum_congr rfl (fun x hx => hclass x (hT hx))
      _ = _ := by simp
  have eql : (A.card : ZMod N)*r=(B.card : ZMod N)*r := by
    rw [← modsum A hA',← modsum B hB',hsum]
  have eqc := (ZMod.natCast_eq_natCast_iff A.card B.card N).mp (hu.mul_right_cancel eql)
  have hltA := lt_of_le_of_lt (Finset.card_le_card hA') hshort
  have hltB := lt_of_le_of_lt (Finset.card_le_card hB') hshort
  apply ha A hA' B hB' _ hsum
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt hltA,Nat.mod_eq_of_lt hltB] using eqc

/-- A unit class with at least fourteen points contains an ordinary
dissociated six-set whenever the modulus exceeds six. -/
theorem unit_class_fourteen_extract_six {N : ℕ} {r : ZMod N} {S : Finset ℤ}
    (hu : IsUnit r) (hr : ∀ x ∈ S, (x : ZMod N)=r) (hN : 6 < N) (hS : 14≤S.card) :
    ∃ D ⊆ S, D.card=6 ∧ AddDissociated (D : Set ℤ) := by
  obtain ⟨T,hT,hcard⟩ := Finset.exists_subset_card_eq hS
  obtain ⟨D,hD,hh,ha⟩ := fourteen_integers_affine_six_set T hcard
  exact ⟨D,hD.trans hT,hh,ordinary_of_affine_unit_class hu (fun x hx => hr x (hT (hD hx)))
    (hh.trans_lt hN) ha⟩

/-- A unit class with at least eight points contains an ordinary
dissociated five-set whenever the modulus exceeds five. -/
theorem unit_class_eight_extract_five {N : ℕ} {r : ZMod N} {S : Finset ℤ}
    (hu : IsUnit r) (hr : ∀ x ∈ S, (x : ZMod N)=r) (hN : 5 < N) (hS : 8≤S.card) :
    ∃ D ⊆ S, D.card=5 ∧ AddDissociated (D : Set ℤ) := by
  obtain ⟨T,hT,hcard⟩ := Finset.exists_subset_card_eq hS
  obtain ⟨D,hD,hh,ha⟩ := eight_integers_affine_five_set T hcard
  exact ⟨D,hD.trans hT,hh,ordinary_of_affine_unit_class hu (fun x hx => hr x (hT (hD hx)))
    (hh.trans_lt hN) ha⟩

/-- Seven points of a unit class without an ordinary dissociated five-set
must form a centered hexagon and its center. -/
theorem seven_unit_class_hexagon {N : ℕ} {r : ZMod N} {S : Finset ℤ}
    (hu : IsUnit r) (hr : ∀ x ∈ S, (x : ZMod N)=r) (hN : 5 < N) (hS : S.card=7)
    (hno : ∀ D ⊆ S, D.card=5 → ¬AddDissociated (D : Set ℤ)) :
    ∃ t u v : ℤ, 0<u ∧ u<v ∧ S={t-u-v,t-v,t-u,t,t+u,t+v,t+u+v} := by
  apply seven_integers_hexagon S hS
  intro v _ hm hv
  obtain ⟨D,hD,hh,ha⟩ := actual_set_of_tuple (show HasAffineTuple 5 S from ⟨v,hm,hv⟩)
  exact hno D hD hh (ordinary_of_affine_unit_class hu (fun x hx => hr x (hD hx))
    (hh.trans_lt hN) ha)

#print axioms seven_unit_class_hexagon
#print axioms unit_class_fourteen_extract_six
#print axioms unit_class_eight_extract_five

end Erdos963.OrderedAffine
