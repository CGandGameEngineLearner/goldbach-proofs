import Mathlib

/-! Bounded integer relations suffice to transport dissociation of small subsets.
The code letters take values in {-1, 0, 1} in each coordinate. -/

open scoped BigOperators

namespace Erdos963FiniteModel

variable {ι G H : Type*} [AddCommGroup G] [AddCommGroup H] {d : ℕ}

/-- A label set is dissociated when equal sums imply equality of labelled subsets. -/
def LabelDissociated (U : Finset ι) (v : ι → G) : Prop :=
  ∀ S ⊆ U, ∀ T ⊆ U, ∑ i ∈ S, v i = ∑ i ∈ T, v i → S = T

/-- Cancelling common labels bounds the entire difference by `U.card * C`. -/
theorem abs_subset_sum_sub_le {a : ι → ℤ} (C : ℕ) (ha : ∀ i, |a i| ≤ (C : ℤ))
    {U S T : Finset ι} (hS : S ⊆ U) (hT : T ⊆ U) :
    |(∑ i ∈ S, a i) - (∑ i ∈ T, a i)| ≤ (U.card : ℤ) * C := by
  classical
  have extendSum (V : Finset ι) (hV : V ⊆ U) :
      (∑ i ∈ U, if i ∈ V then a i else 0) = ∑ i ∈ V, a i := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    exact Finset.mem_filter.trans ⟨And.right, fun hi => ⟨hV hi, hi⟩⟩
  rw [← extendSum S hS, ← extendSum T hT, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ U, (C : ℤ) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases his : i ∈ S <;> by_cases hit : i ∈ T <;> simp [his, hit, ha]
    _ = _ := by simp

/-- A common label contributes zero to the difference of subset sums. -/
theorem coordinate_bound (c : ι → Fin d → ℤ)
    (hc : ∀ i j, |c i j| ≤ 1) {U S T : Finset ι} (hS : S ⊆ U) (hT : T ⊆ U)
    (j : Fin d) : |((∑ i ∈ S, c i) - (∑ i ∈ T, c i)) j| ≤ U.card := by
  simpa only [Pi.sub_apply, Finset.sum_apply, Nat.cast_one, mul_one] using
    abs_subset_sum_sub_le (a := fun i => c i j) 1 (by simpa using fun i => hc i j) hS hT

/-- Bounded integer subset sums give exactly the same equalities after reduction modulo `p`. -/
theorem short_sum_mod_iff {a : ι → ℤ} {p C : ℕ} (ha : ∀ i, |a i| ≤ (C : ℤ))
    {U S T : Finset ι} (hS : S ⊆ U) (hT : T ⊆ U) (hp : U.card * C < p) :
    (∑ i ∈ S, a i = ∑ i ∈ T, a i) ↔
      (∑ i ∈ S, (a i : ZMod p) = ∑ i ∈ T, (a i : ZMod p)) := by
  have reduce_zero (x : ℤ) (hx : |x| < (p : ℤ)) : x = 0 ↔ (x : ZMod p) = 0 := by
    constructor
    · rintro rfl; simp
    · intro h
      exact Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h) hx
  have hlt := lt_of_le_of_lt (abs_subset_sum_sub_le C ha hS hT)
    (show (U.card : ℤ) * C < (p : ℤ) by exact_mod_cast hp)
  simpa only [Int.cast_sub, Int.cast_sum, sub_eq_zero] using reduce_zero _ hlt

/-- Two evaluations agree on the equality of all pairs of sums supported on at most m letters. -/
theorem short_sum_eq_iff (c : ι → Fin d → ℤ) (hc : ∀ i j, |c i j| ≤ 1)
    (f : (Fin d → ℤ) →+ G) (g : (Fin d → ℤ) →+ H) (m : ℕ)
    (hker : ∀ r : Fin d → ℤ, (∀ j, |r j| ≤ (m : ℤ)) → (f r = 0 ↔ g r = 0))
    {U S T : Finset ι} (hS : S ⊆ U) (hT : T ⊆ U) (hU : U.card ≤ m) :
    (∑ i ∈ S, f (c i) = ∑ i ∈ T, f (c i)) ↔ (∑ i ∈ S, g (c i) = ∑ i ∈ T, g (c i)) := by
  have bound (j : Fin d) : |((∑ i ∈ S, c i) - (∑ i ∈ T, c i)) j| ≤ (m : ℤ) :=
    (coordinate_bound c hc hS hT j).trans (by exact_mod_cast hU)
  simpa only [map_sub, map_sum, sub_eq_zero] using hker _ bound

theorem short_dissociated_iff (c : ι → Fin d → ℤ) (hc : ∀ i j, |c i j| ≤ 1)
    (f : (Fin d → ℤ) →+ G) (g : (Fin d → ℤ) →+ H) (m : ℕ)
    (hker : ∀ r : Fin d → ℤ, (∀ j, |r j| ≤ (m : ℤ)) → (f r = 0 ↔ g r = 0))
    (U : Finset ι) (hU : U.card ≤ m) :
    LabelDissociated U (f ∘ c) ↔ LabelDissociated U (g ∘ c) := by
  constructor <;> intro h S hS T hT heq
  · exact h S hS T hT ((short_sum_eq_iff c hc f g m hker hS hT hU).mpr heq)
  · exact h S hS T hT ((short_sum_eq_iff c hc f g m hker hS hT hU).mp heq)

theorem LabelDissociated.mono {v : ι → G} {U V : Finset ι}
    (h : LabelDissociated U v) (hVU : V ⊆ U) : LabelDissociated V v := by
  intro S hS T hT hst
  exact h S (hS.trans hVU) T (hT.trans hVU) hst

/-- Agreement up to dimension plus one preserves the entire family of dissociated subsets. -/
theorem all_dissociated_iff (c : ι → Fin d → ℤ) (hc : ∀ i j, |c i j| ≤ 1)
    (f : (Fin d → ℤ) →+ G) (g : (Fin d → ℤ) →+ H) {A U : Finset ι} (hUA : U ⊆ A)
    (hmax : ∀ V ⊆ A, LabelDissociated V (f ∘ c) → V.card ≤ d)
    (hker : ∀ r : Fin d → ℤ, (∀ j, |r j| ≤ ((d + 1 : ℕ) : ℤ)) → (f r = 0 ↔ g r = 0)) :
    LabelDissociated U (f ∘ c) ↔ LabelDissociated U (g ∘ c) := by
  by_cases hU : U.card ≤ d + 1
  · exact short_dissociated_iff c hc f g (d + 1) hker U hU
  obtain ⟨V, hVU, hV⟩ := Finset.exists_subset_card_eq (show d + 1 ≤ U.card by omega)
  have hn : ¬ LabelDissociated V (f ∘ c) := by
    intro h
    have := hmax V (hVU.trans hUA) h
    omega
  have hViff := short_dissociated_iff c hc f g (d + 1) hker V hV.le
  exact ⟨fun h => (hn (h.mono hVU)).elim, fun h => (hn (hViff.mpr (h.mono hVU))).elim⟩

/-- The labelled formulation is mathlib's `AddDissociated` for an injective labelling. -/
theorem labelDissociated_iff_map (e : ι ↪ G) (U : Finset ι) :
    LabelDissociated U e ↔ AddDissociated (↑(U.map e) : Set G) := by
  classical
  constructor
  · intro h S hS T hT hst
    have hs' : S ⊆ U.map e := hS
    have ht' : T ⊆ U.map e := hT
    obtain ⟨S', hs, rfl⟩ := Finset.subset_map_iff.mp hs'
    obtain ⟨T', ht, rfl⟩ := Finset.subset_map_iff.mp ht'
    exact congrArg (Finset.map e) (h S' hs T' ht (by simpa using hst))
  · intro h S hs T ht hst
    apply Finset.map_injective e
    apply h (show ↑(S.map e) ⊆ (↑(U.map e) : Set G) from Finset.map_subset_map.mpr hs)
      (show ↑(T.map e) ⊆ (↑(U.map e) : Set G) from Finset.map_subset_map.mpr ht)
    simpa using hst

#print axioms coordinate_bound
#print axioms short_sum_mod_iff
#print axioms short_sum_eq_iff
#print axioms short_dissociated_iff
#print axioms all_dissociated_iff
#print axioms labelDissociated_iff_map

end Erdos963FiniteModel
