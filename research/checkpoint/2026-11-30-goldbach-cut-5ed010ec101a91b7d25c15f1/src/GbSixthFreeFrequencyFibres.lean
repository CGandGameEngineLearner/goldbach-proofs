import GbActualShiftedSixthMoebius

namespace GoldbachSixthFreeFrequencyFibres

open OAI OAI.ActualEisensteinCubic OAI.ConcreteTraceCRT
open OAI.CompletedUnitRows
open OAI.SixthPowerAverage
open UniqueFactorizationMonoid
open scoped BigOperators Classical SchwartzMap

noncomputable section

local notation "Id" => Ideal O
local notation "J[" z "]" => Ideal.span ({z} : Set O)
local notation "N[" z "]" => (Ideal.absNorm (J[z] : Id) : ℝ)

/-- The sixth-free principal ideals of c and d are recovered from an
equality c·u⁶ = d·v⁶ by reducing every normalized prime exponent modulo 6. -/
theorem span_eq_of_sixth_free_product_eq {c d u v : O}
    (hc : c ≠ 0) (hd : d ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hcFree : ∀ P : Id, (normalizedFactors J[c]).count P < 6)
    (hdFree : ∀ P : Id, (normalizedFactors J[d]).count P < 6)
    (h : c * u ^ 6 = d * v ^ 6) : J[c] = J[d] := by
  have hz (x : O) (hx : x ≠ 0) : J[x] ≠ 0 := Ideal.span_singleton_eq_bot.not.mpr hx
  have hp : J[c] * J[u] ^ 6 = J[d] * J[v] ^ 6 := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow,
      Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton, h]
  have hEq : normalizedFactors J[c] = normalizedFactors J[d] := by
    apply Multiset.ext.mpr
    intro P
    have hn := congrArg (fun I : Id => (normalizedFactors I).count P) hp
    simp only [normalizedFactors_mul (hz c hc) (pow_ne_zero _ (hz u hu)),
      normalizedFactors_mul (hz d hd) (pow_ne_zero _ (hz v hv)), normalizedFactors_pow,
      Multiset.count_add, Multiset.count_nsmul] at hn
    have h1 := hcFree P
    have h2 := hdFree P
    omega
  rw [← Ideal.prod_normalizedFactors_eq_self (hz c hc), ← Ideal.prod_normalizedFactors_eq_self (hz d hd), hEq]

private theorem sixth_free_crowded_fibre_card (C U : Finset O) (w : O)
    (hC : ∀ c ∈ C, c ≠ 0 ∧ ∀ P : Id, (normalizedFactors J[c]).count P < 6)
    (hU : ∀ u ∈ U, u ≠ 0) :
    (((C ×ˢ U.image (fun u => u ^ 6)).filter (fun p => p.1 * p.2 = w)).card : ℝ) ≤ 6 := by
  let F := (C ×ˢ U.image (fun u => u ^ 6)).filter (fun p => p.1 * p.2 = w)
  let : Finite Oˣ := PrimaryIdealUnitReindex.finite_units
  let : Fintype Oˣ := Fintype.ofFinite _
  have hInj : Set.InjOn (fun p : O × O => rowUnit p.1) F := by
    intro p hp q hq he
    have ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    have ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
    obtain ⟨hpC, hp6⟩ := Finset.mem_product.mp hp1
    obtain ⟨hqC, hq6⟩ := Finset.mem_product.mp hq1
    obtain ⟨up, hup, hep⟩ := Finset.mem_image.mp hp6
    obtain ⟨uq, huq, heq⟩ := Finset.mem_image.mp hq6
    have hP := hC p.1 hpC
    have hQ := hC q.1 hqC
    have hSpan : J[p.1] = J[q.1] :=
      span_eq_of_sixth_free_product_eq hP.1 hQ.1 (hU up hup) (hU uq huq) hP.2 hQ.2
        (by rw [hep, heq, hp2, hq2])
    have h1 : p.1 = q.1 := unitIdealPoint_inj _ _ hP.1 hQ.1 (Prod.ext he hSpan)
    have h2 : p.2 = q.2 := mul_left_cancel₀ hP.1 (by rw [hp2, h1, hq2])
    exact Prod.ext h1 h2
  have hCard : F.card ≤ Fintype.card Oˣ := by
    rw [← Finset.card_image_of_injOn hInj]
    exact Finset.card_le_univ _
  rw [unit_card] at hCard
  exact_mod_cast hCard

/-- The actual shifted sixth-power averaging rows have multiplicity six
after passing from u to u⁶, with no dependence on either radius. -/
theorem shifted_sixth_free_average_energy (C : Finset O) (U : ℝ) (hU : 1 ≤ U)
    (hC : ∀ c ∈ C, c ≠ 0 ∧ ∀ P : Id, (normalizedFactors J[c]).count P < 6)
    (V : 𝓢(ℝ, ℂ)) (hV : ∀ x, ‖V x‖ ≤ 1)
    (hVs : Function.support (V : ℝ → ℂ) ⊆ Set.Icc (1 / 2) 1) (hV0 : V 0 = 0) (A : O → ℂ) :
    let T := (C ×ˢ (averagingRows U).image (fun u => u ^ 6)).image (fun p => p.1 * p.2)
    (∑ c ∈ C, ‖∑' u : O, V (‖eisEmbedding u‖ ^ 2 / U) * A (c * u ^ 6)‖ ^ 2) ≤
      4608 * U * ∑ z ∈ T, ‖A z‖ ^ 2 := by
  let S := averagingRows U
  let F := C ×ˢ S.image (fun u => u ^ 6)
  let m (p : O × O) := p.1 * p.2
  let T := F.image m
  have hSq (c : O) : ‖∑' u : O, V (‖eisEmbedding u‖ ^ 2 / U) * A (c * u ^ 6)‖ ^ 2 ≤
      768 * U * ∑ u ∈ S.image (fun u => u ^ 6), ‖A (c * u)‖ ^ 2 :=
    average_tsum_cauchy V hV hVs hV0 U hU (fun u => A (c * u))
  have hMass : (∑ p ∈ F, ‖A (m p)‖ ^ 2) ≤ ∑ z ∈ T, 6 * ‖A z‖ ^ 2 := by
    have hWeight := DescentWeightedCauchy.weighted_energy_pushforward F T m (fun _ => 1) A
      (fun _ => 6) (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩) (by
        intro z _
        simp only [norm_one, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact sixth_free_crowded_fibre_card C S z hC (fun u hu => (mem_averagingRows (by linarith : 0 ≤ U)).mp hu |>.1))
    simpa only [norm_one, one_mul] using hWeight
  change _ ≤ _ * ∑ z ∈ T, ‖A z‖ ^ 2
  calc
    _ ≤ ∑ c ∈ C, 768 * U * ∑ u ∈ S.image (fun u => u ^ 6), ‖A (c * u)‖ ^ 2 :=
      Finset.sum_le_sum (fun c _ => hSq c)
    _ = (768 * U) * ∑ p ∈ F, ‖A (m p)‖ ^ 2 := by
      simp only [F, m, Finset.mul_sum, Finset.sum_product]
    _ ≤ (768 * U) * ∑ z ∈ T, 6 * ‖A z‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hMass (by positivity [show 0 ≤ U from zero_le_one.trans hU])
    _ = _ := by rw [← Finset.mul_sum]; ring

#print axioms span_eq_of_sixth_free_product_eq
#print axioms shifted_sixth_free_average_energy

end
end GoldbachSixthFreeFrequencyFibres
