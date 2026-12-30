import ResidueExp124
namespace ResearchSupport.Defs.Ramanujan.C3
open Field IsLocalRing
noncomputable section
variable {F : Type} [Field F] (v : Ramanujan.Place F)

theorem pole_polynomial (d : ℕ) (hd : 0 < d) (x : F) (hx : x ∉ v.val) :
    1 < v.val.valuation (x^(d+1) - x + 1) := by
  have ha : 1 < v.val.valuation x := lt_of_not_ge (mt (v.val.valuation_le_one_iff _).mp hx)
  have hb : v.val.valuation x < v.val.valuation (x^(d+1)) := by
    rw [map_pow]
    simpa using pow_lt_pow_right₀ ha (show 1 < d+1 by omega)
  have he := Valuation.map_sub_eq_of_lt_left _ hb
  have ht : v.val.valuation 1 < v.val.valuation (x^(d+1)-x) := by
    rw [he,map_one]
    exact ha.trans hb
  rw [Valuation.map_add_eq_of_lt_left _ ht,he]
  exact ha.trans hb

variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
include k v in
theorem infinite_places (Y : ∀ w : Ramanujan.Place F, PlaceLift w) : Infinite (Ramanujan.Place F) := by
  classical
  constructor
  intro hf
  let _ := Fintype.ofFinite (Ramanujan.Place F)
  let d := ∏ w : Ramanujan.Place F, (Nat.card (ResidueField w.val) - 1)
  have hd : 0 < d := Finset.prod_pos (fun w _ => Nat.sub_pos_of_lt (Y w).q_gt)
  let : IsDiscreteValuationRing v.val := v.property
  obtain ⟨x,hx,hg⟩ := existsOnlyPole k F v.val
  let a := x^(d+1)-x+1
  have ht : 1 < v.val.valuation a := pole_polynomial v d hd x hx
  have ha : a ≠ 0 := by intro e; rw [e,map_zero] at ht; exact (not_lt_of_ge zero_le_one) ht
  apply inv_ne_zero ha
  apply diagonalSmall v k
  constructor
  · intro w
    change Valued.v (embedLocal w a⁻¹) ≤ 1
    rw [localValue,map_inv₀]
    apply inv_le_one_of_one_le₀
    by_cases hw : w = v
    · subst w;exact ht.le
    exact (unit_polynomial w (Y w) d (Finset.dvd_prod_of_mem _ (Finset.mem_univ w)) x
      (hg w.val w.property (fun h => hw (Subtype.ext h)))).symm.le
  · change Valued.v.restrict (embedLocal v a⁻¹) < 1
    rw [Valuation.restrict_lt_one_iff,localValue,map_inv₀]
    exact inv_lt_one_of_one_lt₀ ht

#print axioms infinite_places
