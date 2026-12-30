import UnramifiedWeight124
namespace ResearchSupport.Defs.Ramanujan.C3
open Field IsLocalRing
noncomputable section
variable {F : Type} [Field F] (v : Place F)

theorem residue_power (p : PlaceLift v) (d : ℕ)
    (hd : (Nat.card (ResidueField v.val) - 1) ∣ d) (x : ResidueField v.val) :
    x^(d+1) = x := by
  have : Finite (ResidueField v.val) :=
    Nat.finite_of_card_ne_zero (by have := p.q_gt;omega)
  by_cases h : x = 0
  · simp [h]
  let a : (ResidueField v.val)ˣ := Units.mk0 x h
  have e : a^d = 1 := by
    rw [← Nat.card_units] at hd
    obtain ⟨n,rfl⟩ := hd
    rw [pow_mul,pow_card_eq_one',one_pow]
  rw [pow_succ,show x^d = 1 from (Units.val_pow_eq_pow_val a d).symm.trans (congrArg Units.val e),one_mul]

theorem unit_polynomial (p : PlaceLift v) (d : ℕ)
    (hd : (Nat.card (ResidueField v.val) - 1) ∣ d) (x : F) (hx : x ∈ v.val) :
    v.val.valuation (x^(d+1) - x + 1) = 1 := by
  let a : v.val := ⟨x,hx⟩
  have he : residue v.val (a^(d+1)-a) = 0 := by
    rw [map_sub,map_pow,residue_power v p d hd,sub_self]
  have hl : v.val.valuation (x^(d+1)-x) < v.val.valuation 1 := by
    rw [map_one]
    exact (v.val.valuation_lt_one_iff _).mp ((residue_eq_zero_iff _).mp he)
  rw [Valuation.map_add_eq_of_lt_right _ hl,map_one]

#print axioms unit_polynomial
