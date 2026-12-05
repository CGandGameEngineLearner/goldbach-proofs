import GbPoissonTwoColumnSeparation

namespace GoldbachFiniteSixthFrequencyReindex

open OAI OAI.ActualEisensteinCubic
open OAI.ConcretePrimeRowBridge (idealGenerator idealGenerator_ne_zero span_idealGenerator)
open UniqueFactorizationMonoid
open scoped Classical BigOperators

local notation "Id" => Ideal O
local notation "J[" t "]" => Ideal.span ({t} : Set O)
local notation "N[" t "]" => (Ideal.absNorm (J[t] : Id) : ℝ)

private noncomputable def exponentPart (I : Id) (e : ℕ → ℕ) : Multiset Id :=
  ∑ P ∈ (normalizedFactors I).toFinset, Multiset.replicate (e ((normalizedFactors I).count P)) P

private theorem exponentPart_subset (I : Id) (e : ℕ → ℕ) : exponentPart I e ⊆ normalizedFactors I := by
  intro P hP
  obtain ⟨Q, hQ, hPQ⟩ := Multiset.mem_sum.mp hP
  exact (Multiset.mem_replicate.mp hPQ).2 ▸ Multiset.mem_toFinset.mp hQ

private theorem exponentPart_count (I P : Id) (e : ℕ → ℕ) (he : e 0 = 0) :
    (normalizedFactors (exponentPart I e).prod).count P = e ((normalizedFactors I).count P) := by
  rw [normalizedFactors_prod_eq_self_of_subset (exponentPart_subset I e)]
  unfold exponentPart
  simp only [Multiset.count_sum', Multiset.count_replicate, Finset.sum_ite_eq']
  split_ifs with hP
  · rfl
  · rw [Multiset.count_eq_zero.mpr (fun h => hP (Multiset.mem_toFinset.mpr h)), he]

/-- The six-adic part is recovered on ideals, then lifted to an actual element
so the original signed Fourier frequency is preserved. -/
theorem exists_sixth_frequency_parts (h : O) (hh : h ≠ 0) :
    ∃ d u : O, d ≠ 0 ∧ u ≠ 0 ∧ (∀ P : Id, (normalizedFactors J[d]).count P < 6) ∧ d * u ^ 6 = h := by
  let I := J[h]
  let U := (exponentPart I (fun v => v / 6)).prod
  let C := (exponentPart I (fun v => Nat.mod v 6)).prod
  have hI : I ≠ 0 := Ideal.span_singleton_eq_bot.not.mpr hh
  have hU : U ≠ 0 := prod_ne_zero_of_subset_normalizedFactors (exponentPart_subset I _)
  have hC : C ≠ 0 := prod_ne_zero_of_subset_normalizedFactors (exponentPart_subset I _)
  have hEq : C * U ^ 6 = I := by
    have he : normalizedFactors (C * U ^ 6) = normalizedFactors I := by
      apply Multiset.ext.mpr
      intro P
      simp only [normalizedFactors_mul hC (pow_ne_zero _ hU), normalizedFactors_pow, Multiset.count_add, Multiset.count_nsmul]
      change (normalizedFactors (exponentPart I (fun v => Nat.mod v 6)).prod).count P +
        6 * (normalizedFactors (exponentPart I (fun v => v / 6)).prod).count P = _
      rw [exponentPart_count I P _ (by norm_num), exponentPart_count I P _ (by norm_num)]
      exact Nat.mod_add_div _ 6
    rw [← Ideal.prod_normalizedFactors_eq_self (mul_ne_zero hC (pow_ne_zero _ hU)), he,
      Ideal.prod_normalizedFactors_eq_self hI]
  let u := idealGenerator U
  have hu : u ≠ 0 := idealGenerator_ne_zero U hU
  have hSpan : J[u] = U := span_idealGenerator U
  have hDiv : u ^ 6 ∣ h := by
    apply Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp
    rw [← Ideal.span_singleton_pow, hSpan]
    change U ^ 6 ∣ I
    rw [← hEq]
    exact dvd_mul_left _ _
  obtain ⟨d, hd⟩ := hDiv
  have hExact : d * u ^ 6 = h := by rw [mul_comm, ← hd]
  have hd0 : d ≠ 0 := fun hz => hh (by rw [← hExact, hz, zero_mul])
  have hD : J[d] = C := by
    apply mul_right_cancel₀ (pow_ne_zero _ hU)
    rw [hEq, ← hSpan, Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton, hExact]
  refine ⟨d, u, hd0, hu, ?_, hExact⟩
  intro P
  rw [hD]
  change (normalizedFactors (exponentPart I (fun v => Nat.mod v 6)).prod).count P < 6
  rw [exponentPart_count I P _ (by norm_num)]
  exact Nat.mod_lt _ (by decide)

set_option maxHeartbeats 950000 in
/-- Exact finite regrouping by sixth root. The same row sets work for every
summand, with no extra multiplicity from unit associates. -/
theorem finite_sixth_frequency_reindex (H : Finset O) (X : ℝ) (hH : ∀ h ∈ H, h ≠ 0 ∧ N[h] ≤ X) :
    ∃ (U : Finset O) (F : O → Finset O),
      (∀ u ∈ U, u ≠ 0 ∧ (F u).Nonempty) ∧
      (∀ u ∈ U, ∀ d ∈ F u, d ≠ 0 ∧ (∀ P : Id, (normalizedFactors J[d]).count P < 6) ∧
        d * u ^ 6 ∈ H ∧ N[d * u ^ 6] ≤ X) ∧
      ∀ f : O → ℂ, (∑ h ∈ H, f h) = ∑ u ∈ U, ∑ d ∈ F u, f (d * u ^ 6) := by
  choose d u hd hu hfree he using exists_sixth_frequency_parts
  let g (h : O) : O × O := if hz : h ≠ 0 then (d h hz, u h hz) else (0, 0)
  let S := H.image g
  let U := S.image Prod.snd
  let sf (v : O) := S.filter (fun p => p.2 = v)
  let F (v : O) := (sf v).image Prod.fst
  have hg (x : O) (hx : x ∈ H) : (g x).1 * (g x).2 ^ 6 = x := by
    simp only [g, dite_eq_left (hH x hx).1, he]
  have hl (x : O) (hx : x ∈ H) : (g x).1 ≠ 0 ∧ (g x).2 ≠ 0 ∧
      ∀ P : Id, (normalizedFactors J[(g x).1]).count P < 6 := by
    have h0 := (hH x hx).1
    simpa only [g, dite_eq_left h0] using (show d x h0 ≠ 0 ∧ u x h0 ≠ 0 ∧
      ∀ P : Id, (normalizedFactors J[d x h0]).count P < 6 from ⟨hd x h0, hu x h0, hfree x h0⟩)
  refine ⟨U, F, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(hl s hs).2.1, ⟨_, Finset.mem_image.mpr ⟨g s,
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem g hs, rfl⟩, rfl⟩⟩⟩
  · intro v _ t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hPS, hpv⟩ := Finset.mem_filter.mp hp
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hPS
    refine ⟨(hl s hs).1, (hl s hs).2.2, ?_, ?_⟩
    · rwa [← hpv, hg s hs]
    · rw [← hpv, hg s hs]
      exact (hH s hs).2
  · intro f
    calc
      _ = ∑ p ∈ S, f (p.1 * p.2 ^ 6) := by
        rw [Finset.sum_image (show Set.InjOn g H from fun x hx y hy hxy => by
          rw [← hg x hx, ← hg y hy, hxy])]
        exact Finset.sum_congr rfl fun x hx => congrArg f (hg x hx).symm
      _ = ∑ v ∈ U, ∑ p ∈ sf v, f (p.1 * p.2 ^ 6) := by
        exact (Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem Prod.snd hp) _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro v _
        have hSnd (p : O × O) (hp : p ∈ sf v) : p.2 = v :=
          (Finset.mem_filter.mp (show p ∈ S.filter (fun x => x.2 = v) from hp)).2
        have hInj : Set.InjOn (Prod.fst : O × O → O) (sf v) := by
          intro p hp q hq h
          exact Prod.ext h ((hSnd p hp).trans (hSnd q hq).symm)
        change _ = ∑ d ∈ (sf v).image Prod.fst, f (d * v ^ 6)
        rw [Finset.sum_image hInj]
        apply Finset.sum_congr rfl
        intro p hp
        rw [hSnd p hp]

#print axioms exists_sixth_frequency_parts
#print axioms finite_sixth_frequency_reindex

end GoldbachFiniteSixthFrequencyReindex
