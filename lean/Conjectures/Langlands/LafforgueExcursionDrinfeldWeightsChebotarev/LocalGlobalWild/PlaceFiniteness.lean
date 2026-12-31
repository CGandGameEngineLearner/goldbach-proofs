
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.LocalGlobalWild.ValuationOrbit

/-!
# Places of a fixed degree and infinitude of all places
-/



open scoped LFInfra.LocalGlobalWild.GlobalFunctionFieldPlace

noncomputable section
namespace LFInfra.LocalGlobalWild.PlaceFiniteness
open Polynomial Filter
section
variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]

/-- A nonconstant has a pole. Separate it from the integral closure of k
    by a valuation subring, then use finiteness of k to get a place. -/
theorem exists_pole (h : IsGlobalFunctionField k F) (x : F)
    (hx : x ∉ Set.range (algebraMap k F)) :
    ∃ v : GlobalFunctionFieldPlace k F, x ∉ v.valSubring := by
  have hn : x ∉ (integralClosure k F).toSubring :=
    fun hi => hx (h.2.2.2 x (show IsIntegral k x from hi).isAlgebraic)
  obtain ⟨B, incl, hb⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hn
  have hB : B ≠ ⊤ := by
    intro he
    apply hb
    rw [he]
    trivial
  have mem (a : k) : algebraMap k F a ∈ B :=
    incl (show algebraMap k F a ∈ (integralClosure k F).toSubring from
      isIntegral_algebraMap)
  refine ⟨⟨B, hB, ⟨fun a ha => ?_⟩⟩, hb⟩
  apply (B.valuation_eq_one_iff ⟨_, mem a⟩).mp
  exact isUnit_iff_exists_inv.mpr ⟨⟨_, mem a⁻¹⟩, Subtype.ext
    ((map_mul (algebraMap k F) a a⁻¹).symm.trans (by rw [mul_inv_cancel₀ ha, map_one]; rfl))⟩

theorem all_integral_iff (h : IsGlobalFunctionField k F) (x : F) :
    (∀ v : GlobalFunctionFieldPlace k F, x ∈ v.valSubring) ↔ x ∈ Set.range (algebraMap k F) := by
  constructor
  · intro hx
    by_contra hn
    obtain ⟨v, hv⟩ := exists_pole h x hn
    exact hv (hx v)
  · rintro ⟨a, rfl⟩ v
    exact v.valSubring.algebraMap_mem_of_isTrivialOn a

end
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

/-- On a finite set of places a single denominator clears both 1 and x.
If there were only finitely many places, their ratio x would be constant. -/
theorem infinite_places : Infinite (GlobalFunctionFieldPlace k F) := by
  refine ⟨fun hf => ?_⟩
  let x := algebraMap (RatFunc k) F RatFunc.X
  obtain ⟨n, hn, hne⟩ := ((eventually_all.mpr fun v : GlobalFunctionFieldPlace k F =>
    ValuationOrbit.denominator v.valSubring x).and (ValuationOrbit.avoid x)).exists
  let d := x ^ (n.factorial + 1) - x + 1
  obtain ⟨a,ha⟩ := (all_integral_iff h d⁻¹).mp fun v => (hn v).1
  obtain ⟨b,hb⟩ := (all_integral_iff h (x * d⁻¹)).mp fun v => (hn v).2.1
  have hx : x ∈ Set.range (algebraMap k F) := by
    refine ⟨b / a, ?_⟩
    rw [map_div₀, ha, hb, mul_div_cancel_right₀ _ (inv_ne_zero (show d ≠ 0 from hne))]
  rw [← constants_eq_range k F h] at hx
  exact parameter_transcendental k F h hx

end LFInfra.LocalGlobalWild.PlaceFiniteness
