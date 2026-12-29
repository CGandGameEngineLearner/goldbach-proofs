import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Data.ZMod.QuotientGroup

/-!
# Cyclic quotient images of an integer degree map

Group-theoretic step in Jihao Liu, liuxiv:2612.0205v1, Theorem 3.4, p. 19.
A lift of degree one generates the image modulo the geometric subgroup.
The final comparison uses only commutation with that lift and finiteness of
the intersection. In particular neither ambient group needs to be abelian.
-/

namespace Liuxiv.CyclicDegreeQuotient

variable {W J : Type*} [Group W] [Group J]

/-- Compose a representation with the quotient map. -/
def modRep (N : Subgroup J) [N.Normal] (ρ : W →* J) : W →* J ⧸ N :=
  (QuotientGroup.mk' N).comp ρ

/-- A positive power landing in a finite intersection is already torsion.
This part does not use normality. -/
theorem torsion_iff_power_mem {S N : Subgroup J} (hfin : Finite ↥(S ⊓ N))
    {s : J} (hs : s ∈ S) :
    IsOfFinOrder s ↔ ∃ m : ℕ, 0 < m ∧ s ^ m ∈ N := by
  constructor
  · intro h
    obtain ⟨m, hm, he⟩ := h.exists_pow_eq_one
    exact ⟨m, hm, by rw [he]; exact N.one_mem⟩
  · rintro ⟨m, hm, hn⟩
    let t : ↥(S ⊓ N) := ⟨s ^ m, S.pow_mem hs m, hn⟩
    have ht : IsOfFinOrder (s ^ m) :=
      (S ⊓ N).subtype.isOfFinOrder (isOfFinOrder_of_finite t)
    exact ht.of_pow hm.ne'

section Quotient

variable {N : Subgroup J} [N.Normal] {ρ ρ' : W →* J}
  {δ : W →* Multiplicative ℤ} {φ : W}

/-- The kernel hypothesis gives the formula for all degrees, including negative ones. -/
theorem modRep_eq_zpow (hφ : (δ φ).toAdd = 1)
    (hker : δ.ker ≤ (modRep N ρ).ker) (w : W) :
    modRep N ρ w = modRep N ρ φ ^ (δ w).toAdd := by
  have hdeg : δ (φ ^ (δ w).toAdd) = δ w := by
    apply Multiplicative.toAdd.injective
    rw [map_zpow, Int.toAdd_zpow, hφ, one_mul]
  have h : w / φ ^ (δ w).toAdd ∈ δ.ker := by
    rw [MonoidHom.mem_ker, map_div, div_eq_one, hdeg]
  have he := MonoidHom.mem_ker.mp (hker h)
  rwa [map_div, map_zpow, div_eq_one] at he

/-- The image is exactly the cyclic subgroup, with no assumption on the lift's order. -/
theorem range_eq_zpowers (hφ : (δ φ).toAdd = 1)
    (hker : δ.ker ≤ (modRep N ρ).ker) :
    (modRep N ρ).range = Subgroup.zpowers (modRep N ρ φ) := by
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    exact Subgroup.mem_zpowers_iff.mpr ⟨_, (modRep_eq_zpow hφ hker w).symm⟩
  · exact Subgroup.zpowers_le.mpr ⟨φ, rfl⟩

/-- Here the value zero of either side denotes infinite order. -/
theorem range_card_eq_orderOf (hφ : (δ φ).toAdd = 1)
    (hker : δ.ker ≤ (modRep N ρ).ker) :
    Nat.card (modRep N ρ).range = orderOf (modRep N ρ φ) := by
  rw [range_eq_zpowers hφ hker, Nat.card_zpowers]

theorem finite_range_iff_order (hφ : (δ φ).toAdd = 1)
    (hker : δ.ker ≤ (modRep N ρ).ker) :
    Finite (modRep N ρ).range ↔ IsOfFinOrder (modRep N ρ φ) := by
  rw [← orderOf_pos_iff, ← range_card_eq_orderOf hφ hker, Nat.card_pos_iff]
  exact ⟨fun h => ⟨⟨1⟩, h⟩, And.right⟩

theorem finite_order_mk_iff (N : Subgroup J) [N.Normal] (x : J) :
    IsOfFinOrder (QuotientGroup.mk' N x) ↔ ∃ m : ℕ, 0 < m ∧ x ^ m ∈ N := by
  rw [isOfFinOrder_iff_pow_eq_one]
  exact exists_congr fun m => and_congr_right fun _ => by
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]

/-- A positive exponent killing the generator modulo N detects finite image. -/
theorem finite_range_iff (hφ : (δ φ).toAdd = 1)
    (hker : δ.ker ≤ (modRep N ρ).ker) :
    Finite (modRep N ρ).range ↔ ∃ m : ℕ, 0 < m ∧ ρ φ ^ m ∈ N := by
  exact (finite_range_iff_order hφ hker).trans (finite_order_mk_iff N (ρ φ))

/-- Every such exponent is a multiple of the cardinality of the image. -/
theorem range_card_dvd (hφ : (δ φ).toAdd = 1)
    (hker : δ.ker ≤ (modRep N ρ).ker) {m : ℕ} (hm : ρ φ ^ m ∈ N) :
    Nat.card (modRep N ρ).range ∣ m := by
  rw [range_card_eq_orderOf hφ hker, orderOf_dvd_iff_pow_eq_one]
  change (QuotientGroup.mk' N (ρ φ)) ^ m = 1
  rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact hm

private theorem finite_order_mul_iff {G : Type*} [Group G] {x y : G}
    (hc : Commute x y) (hy : IsOfFinOrder y) :
    IsOfFinOrder (x * y) ↔ IsOfFinOrder x := by
  constructor
  · intro h
    have he := (hc.mul_left (Commute.refl y)).inv_right.isOfFinOrder_mul h hy.inv
    simpa only [mul_inv_cancel_right] using he
  · exact fun h => hc.isOfFinOrder_mul h hy

/-- Comparing two normalizations lifts the quotient condition to torsion in S. -/
theorem finite_range_change_iff (hφ : (δ φ).toAdd = 1)
    (hker : δ.ker ≤ (modRep N ρ).ker) (hker' : δ.ker ≤ (modRep N ρ').ker)
    (hρ : Finite (modRep N ρ).range) {S : Subgroup J}
    (hfin : Finite ↥(S ⊓ N)) {s : J} (hs : s ∈ S)
    (hc : Commute s (ρ φ)) (he : ρ' φ = s * ρ φ) :
    Finite (modRep N ρ').range ↔ IsOfFinOrder s := by
  have ho := (finite_range_iff_order hφ hker).mp hρ
  rw [finite_range_iff_order hφ hker']
  change IsOfFinOrder (QuotientGroup.mk' N (ρ' φ)) ↔ _
  rw [he, map_mul, finite_order_mul_iff (hc.map (QuotientGroup.mk' N)) ho,
    torsion_iff_power_mem hfin hs, finite_order_mk_iff]

end Quotient

end Liuxiv.CyclicDegreeQuotient
