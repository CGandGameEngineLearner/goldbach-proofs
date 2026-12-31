import Conjectures.Liuxiv.FunctionFieldUnramifiedCharacter
import Conjectures.Liuxiv.PrincipalAdeleDiscreteness
import Conjectures.Liuxiv.FunctionFieldWeakApproximation

/-!
# Finiteness of places and effective divisors of bounded degree

Jihao Liu, liuxiv:2612.0205v2, Set-up 2.1(1),(7),(8), pp. 7 and 9.
This is a finiteness step towards compactness of degree-zero idele classes.
-/
noncomputable section
namespace Liuxiv.FunctionFieldDivisorFiniteness
open Polynomial FunctionFieldIdeleDegree

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

theorem frobenius_difference_ne_zero {x : F} (hx : Transcendental k x)
    {m : ℕ} (hm : 1 < m) : x ^ m - x ≠ 0 := by
  intro he
  have he' : (X : k[X]) ^ m = X := by
    apply transcendental_iff_injective.mp hx
    rw [aeval_X_pow, aeval_X]
    exact sub_eq_zero.mp he
  have := congrArg natDegree he'
  rw [natDegree_X_pow, natDegree_X] at this
  exact hm.ne' this

variable [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)
variable (v : GlobalFunctionFieldPlace k F)
include h

theorem residue_pow (a : v.residueField) :
    a ^ (Nat.card k ^ v.degree) = a := by
  have : Finite k := h.1
  have := finiteDimensional_residueField v h
  have : Finite v.residueField := Module.finite_of_finite k
  let := Fintype.ofFinite v.residueField
  have hc : Nat.card v.residueField = Nat.card k ^ v.degree :=
    Module.natCard_eq_pow_finrank (K := k)
  rw [← hc, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card _

theorem frobenius_difference_small {x : F} (hx : x ∈ v.valSubring) :
    v.valSubring.valuation (x ^ (Nat.card k ^ v.degree) - x) < 1 := by
  let a : v.valSubring := ⟨x, hx⟩
  apply (v.valSubring.valuation_lt_one_iff (a ^ (Nat.card k ^ v.degree) - a)).mp
  apply (IsLocalRing.residue_eq_zero_iff _).mp
  rw [map_sub, map_pow, residue_pow h v, sub_self]

theorem finite_places_degree_of_transcendental {x : F} (hx : Transcendental k x)
    (n : ℕ) (hn : 0 < n) :
    {w : GlobalFunctionFieldPlace k F | w.degree = n}.Finite := by
  have : Finite k := h.1
  have hm : 1 < Nat.card k ^ n := one_lt_pow₀ Finite.one_lt_card hn.ne'
  refine ((finite_not_mem_valSubring h x hx.ne_zero).union
    (finite_valuation_ne_one h _ (frobenius_difference_ne_zero hx hm))).subset ?_
  intro w hw
  by_cases hg : x ∈ w.valSubring
  · refine Or.inr ?_
    change w.valSubring.valuation (x ^ (Nat.card k ^ n) - x) ≠ 1
    rw [← show w.degree = n from hw]
    exact (frobenius_difference_small h w hg).ne
  · exact Or.inl hg

theorem finite_places_degree (n : ℕ) :
    {w : GlobalFunctionFieldPlace k F | w.degree = n}.Finite := by
  by_cases hn : 0 < n
  · exact finite_places_degree_of_transcendental h (parameter_transcendental k F h) n hn
  refine Set.finite_empty.subset ?_
  intro w hw
  exact False.elim (hn ((show w.degree = n from hw) ▸ degree_pos w h))

theorem finite_places_le (n : ℕ) :
    {w : GlobalFunctionFieldPlace k F | w.degree ≤ n}.Finite := by
  refine ((Set.finite_Iic n).biUnion (fun i _ => finite_places_degree h i)).subset ?_
  intro w hw
  exact Set.mem_biUnion hw rfl


open FunctionFieldWeakApproximation FunctionFieldIdeleTopology FunctionFieldIdeleDivisor
open PrincipalAdeleDiscreteness

/-- Prescribe arbitrary signed orders simultaneously, including negative ones. -/
theorem prescribe_order {ι : Type*} [Finite ι] (P : ι → GlobalFunctionFieldPlace k F)
    (hp : Function.Injective P) (m : ι → ℤ) :
    ∃ x : Fˣ, ∀ i, divisor h (diagonalUnitsEmbedding h x) (P i) = m i := by
  let U := fun i => {z : (P i).localFieldˣ |
    z * uniformizerAt h (P i) ^ (-m i) ∈ localUnits (P i)}
  have ho : ∀ i, IsOpen (U i) := fun i =>
    (localUnits_open (P i)).preimage (continuous_id.mul continuous_const)
  have hn : (Set.univ.pi U).Nonempty := by
    refine ⟨fun i => uniformizerAt h (P i) ^ m i, fun i _ => ?_⟩
    change uniformizerAt h (P i) ^ m i * uniformizerAt h (P i) ^ (-m i) ∈ localUnits (P i)
    rw [zpow_neg, mul_inv_cancel]
    exact (localUnits (P i)).one_mem
  obtain ⟨x, hx⟩ := (dense_diagonalUnits P h hp).exists_mem_open
    (isOpen_set_pi Set.finite_univ (fun i _ => ho i)) hn
  refine ⟨x, fun i => ?_⟩
  have hu := (ordAt_eq_zero_iff h (P i) _).mpr
    (show diagonalUnits P x i * uniformizerAt h (P i) ^ (-m i) ∈ localUnits (P i)
      from hx i (Set.mem_univ i))
  rw [ordAt_mul, ordAt_zpow, ordAt_uniformizerAt, mul_one] at hu
  change ordAt h (P i) (diagonalUnits P x i) = m i
  omega

theorem infinite_places : Infinite (GlobalFunctionFieldPlace k F) := by
  refine ⟨fun hf => ?_⟩
  obtain ⟨x, hx⟩ := prescribe_order h id Function.injective_id (fun _ => 1)
  have hi : ∀ w : GlobalFunctionFieldPlace k F, x.val ∈ w.valSubring := by
    intro w
    apply (w.mem_localIntegers_iff x.val).mp
    apply (ordAt_nonneg_iff h w (diagonalUnits id x w)).mp
    change 0 ≤ divisor h (diagonalUnitsEmbedding h x) (id w)
    rw [hx w]
    exact zero_le_one
  obtain ⟨a, ha⟩ := (all_integral_iff h _).mp hi
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact x.ne_zero (ha.symm.trans (map_zero _))
  have hz := (divisor_eq_zero_iff h _).mpr
    ((principal_unit_integral_iff h x).mpr ⟨Units.mk0 a ha0, Units.ext ha⟩)
  obtain ⟨w, _⟩ := exists_pole h _ (fun he => parameter_transcendental k F h
    (by rw [← constants_eq_range k F h] at he; exact he))
  have he := hx w
  rw [hz, Finsupp.zero_apply] at he
  exact zero_ne_one he


theorem tendsto_degree :
    Filter.Tendsto (fun w : GlobalFunctionFieldPlace k F => w.degree)
      Filter.cofinite Filter.atTop := by
  refine Filter.tendsto_atTop.2 (fun n => ?_)
  rw [Filter.eventually_cofinite]
  exact (finite_places_le h n).subset fun _ hw => le_of_not_ge hw

theorem unbounded_degree (n : ℕ) :
    ∃ w : GlobalFunctionFieldPlace k F, n < w.degree := by
  have := infinite_places h
  exact ((tendsto_degree h).eventually (Filter.eventually_gt_atTop n)).exists

variable (D : GlobalFunctionFieldPlace k F →₀ ℤ)

omit h [Algebra (RatFunc k) F] in
theorem single_bound (hD : 0 ≤ D) :
    (v.degree : ℤ) * D v ≤ weighted D := by
  by_cases hv : v ∈ D.support
  · rw [weighted_apply]
    exact Finset.single_le_sum (f := fun w => (w.degree : ℤ) * D w)
      (fun w _ => mul_nonneg (Int.natCast_nonneg _) (hD w)) hv
  · rw [Finsupp.notMem_support_iff.mp hv, mul_zero, weighted_apply]
    exact Finset.sum_nonneg fun w _ => mul_nonneg (Int.natCast_nonneg _) (hD w)

theorem coeff_bound (hD : 0 ≤ D) : D v ≤ weighted D := by
  have hb := mul_le_mul_of_nonneg_right
    (show 1 ≤ (v.degree : ℤ) from Int.natCast_pos.mpr (degree_pos v h))
    (show 0 ≤ D v from hD v)
  rw [one_mul] at hb
  exact hb.trans (single_bound v D hD)

omit h [Algebra (RatFunc k) F] in
theorem degree_bound (hD : 0 ≤ D) (hv : v ∈ D.support) :
    (v.degree : ℤ) ≤ weighted D := by
  have hp : 0 < D v := lt_of_le_of_ne (hD v) (Finsupp.mem_support_iff.mp hv).symm
  have hb := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hp)
    (Int.natCast_nonneg v.degree)
  rw [zero_add, mul_one] at hb
  exact hb.trans (single_bound v D hD)

theorem finite_effective_le (N : ℤ) :
    {E : GlobalFunctionFieldPlace k F →₀ ℤ | 0 ≤ E ∧ weighted E ≤ N}.Finite := by
  let S := {w : GlobalFunctionFieldPlace k F | w.degree ≤ N.toNat}
  have : Finite S := (finite_places_le h N.toNat).to_subtype
  let f := fun E : GlobalFunctionFieldPlace k F →₀ ℤ => fun i : S => E i.val
  have hz (E : GlobalFunctionFieldPlace k F →₀ ℤ) (he : 0 ≤ E ∧ weighted E ≤ N)
      (w : GlobalFunctionFieldPlace k F) (hw : w ∉ S) : E w = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hm
    have hb := (degree_bound w E he.1 hm).trans he.2
    apply hw
    change w.degree ≤ N.toNat
    omega
  refine Set.Finite.of_injOn (f := f) ?_ ?_
    (Set.Finite.pi (fun _ : S => Set.finite_Icc 0 N))
  · intro E he w _
    exact ⟨he.1 w.val, (coeff_bound h w.val E he.1).trans he.2⟩
  · intro E he B hb heq
    ext w
    by_cases hw : w ∈ S
    · exact congrFun heq ⟨w, hw⟩
    · rw [hz E he w hw, hz B hb w hw]

theorem finite_effective_degree (N : ℤ) :
    {E : GlobalFunctionFieldPlace k F →₀ ℤ | 0 ≤ E ∧ weighted E = N}.Finite :=
  (finite_effective_le h N).subset fun _ he => ⟨he.1, he.2.le⟩

theorem finite_bounded_below (N : ℤ) :
    {E : GlobalFunctionFieldPlace k F →₀ ℤ | D ≤ E ∧ weighted E ≤ N}.Finite := by
  refine ((finite_effective_le h (N - weighted D)).image (fun B => B + D)).subset ?_
  intro E he
  refine ⟨E - D, ⟨sub_nonneg.mpr he.1, ?_⟩, sub_add_cancel _ _⟩
  rw [map_sub]
  exact sub_le_sub he.2 le_rfl

end Liuxiv.FunctionFieldDivisorFiniteness
end
