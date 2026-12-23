import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace ClosureHwSquareWindowLaplaceStageAux

open Conjectures.Bsd.SeedTests.Window

private lemma continuous_sum_finset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → ℝ → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x : ℝ => ∑ i ∈ s, g i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  | insert a s ha ih =>
    have h1 : Continuous (g a) := hg a (Finset.mem_insert_self a s)
    have h2 : Continuous (fun x : ℝ => ∑ i ∈ s, g i x) :=
      ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hsum : (fun x : ℝ => ∑ i ∈ insert a s, g i x) = fun x : ℝ => g a x + ∑ i ∈ s, g i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact h1.add h2

private lemma continuous_K2 (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) :
    Continuous (fun d : ℝ =>
      ∑ q ∈ (patch S d).filter (fun q => q.2 = true),
        weight q * tent (d - shift q) * (2 * Real.cos (ppAngle θ q))) := by
  classical
  rw [continuous_iff_continuousAt]
  intro d0
  let g : PPIdx → ℝ → ℝ := fun q d => weight q * tent (d - shift q) * (2 * Real.cos (ppAngle θ q))
  have hcont_g : ∀ q : PPIdx, Continuous (g q) := fun q =>
    ((continuous_const.mul
      ((continuous_const.sub (continuous_id.sub continuous_const).abs).max continuous_const)).mul
      continuous_const)
  have hcont_sum : Continuous (fun d : ℝ =>
      ∑ q ∈ (patch S d0).filter (fun q => q.2 = true), g q d) :=
    continuous_sum_finset _ g (fun q _ => hcont_g q)
  have hmem : Set.Ioo (d0 - 1 / 2) (d0 + 1 / 2) ∈ nhds d0 :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have heq : (fun d : ℝ => ∑ q ∈ (patch S d).filter (fun q => q.2 = true), g q d) =ᶠ[nhds d0]
      (fun d : ℝ => ∑ q ∈ (patch S d0).filter (fun q => q.2 = true), g q d) := by
    refine Filter.mem_of_superset hmem ?_
    intro d hd
    have hdist : |d - d0| < 1 / 2 := abs_lt.mpr ⟨by linarith [hd.1], by linarith [hd.2]⟩
    have hzero : ∀ q : PPIdx, 1 < |d - shift q| → g q d = 0 := by
      intro q hq
      have ht : tent (d - shift q) = 0 := by
        unfold tent width
        exact max_eq_right (by linarith)
      simp [g, ht]
    have hs1 : ∑ q ∈ (patch S d).filter (fun q => q.2 = true), g q d =
        ∑ q ∈ ((patch S d).filter (fun q => q.2 = true)) ∪ ((patch S d0).filter (fun q => q.2 = true)),
          g q d := by
      refine Finset.sum_subset_zero_on_sdiff Finset.subset_union_left ?_ (fun _ _ => rfl)
      intro q hq
      rw [Finset.mem_sdiff] at hq
      have hnot : q ∉ (patch S d).filter (fun q => q.2 = true) := hq.2
      have hin0 : q ∈ (patch S d0).filter (fun q => q.2 = true) := by
        rcases Finset.mem_union.mp hq.1 with h | h
        · exact absurd h hnot
        · exact h
      rw [Finset.mem_filter] at hin0 hnot
      have hqS : q.1 ∈ S := ((Set.Finite.mem_toFinset _).mp hin0.1).1
      have hgt : 1 < |d - shift q| := by
        by_contra hle
        have hle' : |d - shift q| ≤ 1 := not_lt.mp hle
        apply hnot
        refine ⟨(Set.Finite.mem_toFinset _).mpr ⟨hqS, hle'⟩, hin0.2⟩
      exact hzero q hgt
    have hs2 : ∑ q ∈ (patch S d0).filter (fun q => q.2 = true), g q d =
        ∑ q ∈ ((patch S d).filter (fun q => q.2 = true)) ∪ ((patch S d0).filter (fun q => q.2 = true)),
          g q d := by
      refine Finset.sum_subset_zero_on_sdiff Finset.subset_union_right ?_ (fun _ _ => rfl)
      intro q hq
      rw [Finset.mem_sdiff] at hq
      have hnot0 : q ∉ (patch S d0).filter (fun q => q.2 = true) := hq.2
      have hin : q ∈ (patch S d).filter (fun q => q.2 = true) := by
        rcases Finset.mem_union.mp hq.1 with h | h
        · exact h
        · exact absurd h hnot0
      rw [Finset.mem_filter] at hin hnot0
      have hqS : q.1 ∈ S := ((Set.Finite.mem_toFinset _).mp hin.1).1
      have hgt0 : 1 < |d0 - shift q| := by
        by_contra hle
        have hle' : |d0 - shift q| ≤ 1 := not_lt.mp hle
        apply hnot0
        refine ⟨(Set.Finite.mem_toFinset _).mpr ⟨hqS, hle'⟩, hin.2⟩
      have hgt : width < |d - shift q| := by
        have htri : |d0 - shift q| ≤ |d0 - d| + |d - shift q| := by
          simpa using abs_sub_le d0 d (shift q)
        rw [abs_sub_comm d0 d] at htri
        unfold width
        linarith
      have ht : tent (d - shift q) = 0 := by
        unfold tent
        exact max_eq_right (by linarith)
      simp [g, ht]
    exact hs1.trans hs2.symm
  exact hcont_sum.continuousAt.congr heq.symm

private lemma integral_inv_sq_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, (1 : ℝ) / t ^ 2 = a⁻¹ - b⁻¹ := by
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ => -x⁻¹) (1 / t ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le ha ht.1).ne'
    have h1 : HasDerivAt (fun x : ℝ => x⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht0
    convert h1.neg using 1
    rw [neg_neg, one_div]
  have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) / t ^ 2) (Set.uIcc a b) := by
    refine continuousOn_const.div (continuousOn_pow 2) (fun t ht => ?_)
    rw [Set.uIcc_of_le hab] at ht
    exact pow_ne_zero 2 (lt_of_lt_of_le ha ht.1).ne'
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)
  linarith

private lemma integral_inv_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, (1 : ℝ) / t = Real.log b - Real.log a := by
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt Real.log (1 / t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le ha ht.1).ne'
    simpa [one_div] using Real.hasDerivAt_log ht0
  have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) / t) (Set.uIcc a b) := by
    refine continuousOn_const.div continuousOn_id (fun t ht => ?_)
    rw [Set.uIcc_of_le hab] at ht
    exact (lt_of_lt_of_le ha ht.1).ne'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)

private lemma single_prime_abel_int {u v : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (p : Nat.Primes) (hpv : (p.val : ℝ) ≤ v) (c : ℝ) :
    IntervalIntegrable (fun t : ℝ => (if (p.val : ℝ) ≤ t then c else 0) / t ^ 2) volume u v ∧
    (if (p.val : ℝ) ≤ v then c else 0) / v - (if (p.val : ℝ) ≤ u then c else 0) / u +
      ∫ t in u..v, (if (p.val : ℝ) ≤ t then c else 0) / t ^ 2 =
      if u < (p.val : ℝ) then c / (p.val : ℝ) else 0 := by
  have hp_pos : (0 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.pos
  by_cases hpu : (p.val : ℝ) ≤ u
  · have hnot : ¬ (u < (p.val : ℝ)) := not_lt.mpr hpu
    have hcont : ContinuousOn (fun t : ℝ => c / t ^ 2) (Set.uIcc u v) := by
      refine continuousOn_const.div (continuousOn_pow 2) (fun t ht => ?_)
      rw [Set.uIcc_of_le huv] at ht
      exact pow_ne_zero 2 (lt_of_lt_of_le hu ht.1).ne'
    have hcongr_on : ∀ t ∈ Set.uIcc u v,
        (if (p.val : ℝ) ≤ t then c else 0) / t ^ 2 = c / t ^ 2 := by
      intro t ht
      rw [Set.uIcc_of_le huv] at ht
      have hpt : (p.val : ℝ) ≤ t := hpu.trans ht.1
      simp only [hpt, ↓reduceIte]
    have hint : IntervalIntegrable (fun t : ℝ => (if (p.val : ℝ) ≤ t then c else 0) / t ^ 2)
        volume u v := by
      refine hcont.intervalIntegrable.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      exact (hcongr_on t (Set.uIoc_subset_uIcc ht)).symm
    refine ⟨hint, ?_⟩
    simp only [hpv, hpu, hnot, ↓reduceIte]
    have heq : ∫ t in u..v, (if (p.val : ℝ) ≤ t then c else 0) / t ^ 2 =
        c * ∫ t in u..v, (1 : ℝ) / t ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [hcongr_on t ht]; ring
    rw [heq, integral_inv_sq_eq hu huv]
    ring
  · have hup : u < (p.val : ℝ) := not_le.mp hpu
    have hne : ∀ᵐ t ∂volume, t ≠ (p.val : ℝ) := by
      simp [ae_iff, measure_singleton]
    have hae1 : ∀ᵐ t ∂(volume.restrict (Set.uIoc u (p.val : ℝ))),
        (0 : ℝ) = (if (p.val : ℝ) ≤ t then c else 0) / t ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne] with t ht htne
      rw [Set.uIoc_of_le hup.le] at ht
      have hlt : t < (p.val : ℝ) := lt_of_le_of_ne ht.2 htne
      have hnle : ¬ ((p.val : ℝ) ≤ t) := not_le.mpr hlt
      simp [hnle]
    have hint1 : IntervalIntegrable (fun t : ℝ => (if (p.val : ℝ) ≤ t then c else 0) / t ^ 2)
        volume u (p.val : ℝ) :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr_ae hae1
    have hval1 : ∫ t in u..(p.val : ℝ), (if (p.val : ℝ) ≤ t then c else 0) / t ^ 2 = 0 := by
      have h0 : ∫ _ in u..(p.val : ℝ), (0 : ℝ) = 0 := by simp
      rw [← h0]
      exact intervalIntegral.integral_congr_ae (by
        filter_upwards [hne] with t htne ht
        rw [Set.uIoc_of_le hup.le] at ht
        have hnle : ¬ ((p.val : ℝ) ≤ t) := not_le.mpr (lt_of_le_of_ne ht.2 htne)
        simp [hnle])
    have hcont2 : ContinuousOn (fun t : ℝ => c / t ^ 2) (Set.uIcc (p.val : ℝ) v) := by
      refine continuousOn_const.div (continuousOn_pow 2) (fun t ht => ?_)
      rw [Set.uIcc_of_le hpv] at ht
      exact pow_ne_zero 2 (lt_of_lt_of_le hp_pos ht.1).ne'
    have hcongr2 : ∀ t ∈ Set.uIcc (p.val : ℝ) v,
        (if (p.val : ℝ) ≤ t then c else 0) / t ^ 2 = c / t ^ 2 := by
      intro t ht
      rw [Set.uIcc_of_le hpv] at ht
      simp only [ht.1, ↓reduceIte]
    have hint2 : IntervalIntegrable (fun t : ℝ => (if (p.val : ℝ) ≤ t then c else 0) / t ^ 2)
        volume (p.val : ℝ) v := by
      refine hcont2.intervalIntegrable.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      exact (hcongr2 t (Set.uIoc_subset_uIcc ht)).symm
    have hval2 : ∫ t in (p.val : ℝ)..v, (if (p.val : ℝ) ≤ t then c else 0) / t ^ 2 =
        c * ((p.val : ℝ)⁻¹ - v⁻¹) := by
      have heq : ∫ t in (p.val : ℝ)..v, (if (p.val : ℝ) ≤ t then c else 0) / t ^ 2 =
          c * ∫ t in (p.val : ℝ)..v, (1 : ℝ) / t ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [hcongr2 t ht]; ring
      rw [heq, integral_inv_sq_eq hp_pos hpv]
    refine ⟨hint1.trans hint2, ?_⟩
    simp only [hpv, hpu, hup, ↓reduceIte, zero_div, sub_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hval1, hval2, zero_add]
    ring

private lemma mem_F_iff {x : ℝ} (hx : 0 < x) (p : Nat.Primes) :
    p ∈ (finite_logp_le (Real.log x)).toFinset ↔ (p.val : ℝ) ≤ x := by
  rw [Set.Finite.mem_toFinset]
  change logp p ≤ Real.log x ↔ (p.val : ℝ) ≤ x
  unfold logp
  have hp_pos : (0 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.pos
  exact Real.log_le_log_iff hp_pos hx

private lemma intervalIntegrable_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → ℝ → ℝ) {a b : ℝ} (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    IntervalIntegrable (fun x : ℝ => ∑ i ∈ s, g i x) volume a b := by
  induction s using Finset.induction_on with
  | empty => simpa using (intervalIntegrable_const (c := (0 : ℝ)))
  | insert i s hi ih =>
    have h1 := hg i (Finset.mem_insert_self i s)
    have h2 := ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))
    have hfun : (fun x : ℝ => ∑ j ∈ insert i s, g j x) = fun x : ℝ => g i x + ∑ j ∈ s, g j x := by
      ext x; exact Finset.sum_insert hi
    rw [hfun]
    exact h1.add h2

private lemma integral_finset_sum_interval {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → ℝ → ℝ) {a b : ℝ} (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, g i x) = ∑ i ∈ s, ∫ x in a..b, g i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 := hg i (Finset.mem_insert_self i s)
    have h2 := intervalIntegrable_finset_sum s g (fun j hj => hg j (Finset.mem_insert_of_mem hj))
    have hfun : (fun x : ℝ => ∑ j ∈ insert i s, g j x) = fun x : ℝ => g i x + ∑ j ∈ s, g j x := by
      ext x; exact Finset.sum_insert hi
    rw [hfun, intervalIntegral.integral_add h1 h2, ih (fun j hj => hg j (Finset.mem_insert_of_mem hj)),
      Finset.sum_insert hi]

private lemma single_tent_integral (d s c : ℝ) :
    IntervalIntegrable (fun u : ℝ => if d - u < s ∧ s ≤ d + u then c else 0) volume 0 width ∧
    ∫ u in (0 : ℝ)..width, (if d - u < s ∧ s ≤ d + u then c else 0) = tent (d - s) * c := by
  let a : ℝ := |d - s|
  have ha0 : 0 ≤ a := abs_nonneg _
  have hw0 : 0 < width := width_pos
  have hne : ∀ᵐ u ∂volume, u ≠ a := by simp [ae_iff, measure_singleton]
  have hae_eq : ∀ᵐ u ∂volume,
      (if d - u < s ∧ s ≤ d + u then c else 0) = (if a < u then c else 0) := by
    filter_upwards [hne] with u hu
    have hiff : (d - u < s ∧ s ≤ d + u) ↔ a < u := by
      constructor
      · rintro ⟨h1, h2⟩
        have hle : a ≤ u := abs_le.mpr ⟨by linarith, by linarith⟩
        exact lt_of_le_of_ne hle hu.symm
      · intro hlt
        have habs := abs_lt.mp hlt
        exact ⟨by linarith, by linarith⟩
    simp [hiff]
  by_cases haw : width ≤ a
  · have hzero : ∀ᵐ u ∂(volume.restrict (Set.uIoc 0 width)),
        (0 : ℝ) = (if d - u < s ∧ s ≤ d + u then c else 0) := by
      filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hae_eq] with u hu heq
      rw [Set.uIoc_of_le hw0.le] at hu
      have hnot : ¬ (a < u) := not_lt.mpr (hu.2.trans haw)
      rw [heq]; simp [hnot]
    have hint : IntervalIntegrable (fun u : ℝ => if d - u < s ∧ s ≤ d + u then c else 0)
        volume 0 width := (intervalIntegrable_const (c := (0 : ℝ))).congr_ae hzero
    refine ⟨hint, ?_⟩
    have hval : ∫ u in (0 : ℝ)..width, (if d - u < s ∧ s ≤ d + u then c else 0) = 0 := by
      trans (∫ _ in (0 : ℝ)..width, (0 : ℝ))
      · exact intervalIntegral.integral_congr_ae (by
          filter_upwards [hae_eq] with u heq hu
          rw [Set.uIoc_of_le hw0.le] at hu
          have hnot : ¬ (a < u) := not_lt.mpr (hu.2.trans haw)
          rw [heq]; simp [hnot])
      · simp
    have ht : tent (d - s) = 0 := by
      unfold tent; exact max_eq_right (by dsimp [a] at haw; linarith)
    rw [hval, ht, zero_mul]
  · have hltw : a < width := not_le.mp haw
    have h1ae : ∀ᵐ u ∂(volume.restrict (Set.uIoc 0 a)),
        (0 : ℝ) = (if d - u < s ∧ s ≤ d + u then c else 0) := by
      filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hae_eq] with u hu heq
      rw [Set.uIoc_of_le ha0] at hu
      have hnot : ¬ (a < u) := not_lt.mpr hu.2
      rw [heq]; simp [hnot]
    have hint1 : IntervalIntegrable (fun u : ℝ => if d - u < s ∧ s ≤ d + u then c else 0)
        volume 0 a := (intervalIntegrable_const (c := (0 : ℝ))).congr_ae h1ae
    have hval1 : ∫ u in (0 : ℝ)..a, (if d - u < s ∧ s ≤ d + u then c else 0) = 0 := by
      trans (∫ _ in (0 : ℝ)..a, (0 : ℝ))
      · exact intervalIntegral.integral_congr_ae (by
          filter_upwards [hae_eq] with u heq hu
          rw [Set.uIoc_of_le ha0] at hu
          have hnot : ¬ (a < u) := not_lt.mpr hu.2
          rw [heq]; simp [hnot])
      · simp
    have h2ae : ∀ᵐ u ∂(volume.restrict (Set.uIoc a width)),
        c = (if d - u < s ∧ s ≤ d + u then c else 0) := by
      filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hae_eq] with u hu heq
      rw [Set.uIoc_of_le hltw.le] at hu
      rw [heq]; simp [hu.1]
    have hint2 : IntervalIntegrable (fun u : ℝ => if d - u < s ∧ s ≤ d + u then c else 0)
        volume a width := (intervalIntegrable_const (c := c)).congr_ae h2ae
    have hval2 : ∫ u in a..width, (if d - u < s ∧ s ≤ d + u then c else 0) = (width - a) * c := by
      have hc : ∫ _ in a..width, c = (width - a) * c := by simp [smul_eq_mul]
      rw [← hc]
      exact intervalIntegral.integral_congr_ae (by
        filter_upwards [hae_eq] with u heq hu
        rw [Set.uIoc_of_le hltw.le] at hu
        rw [heq]; simp [hu.1])
    refine ⟨hint1.trans hint2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hval1, hval2, zero_add]
    have ht : tent (d - s) = width - a := by
      unfold tent; exact max_eq_left (by dsimp [a] at hltw; linarith)
    rw [ht]

private lemma exp_neg_sqrt_le_inv_sq {c d : ℝ} (hc : 0 < c) (hd : 3 ≤ d) :
    Real.exp (-c * Real.sqrt ((d - width) / 2)) ≤ (384 / c ^ 4) * d ^ (-2 : ℝ) := by
  have hw : width = 1 / 10 := rfl
  have hdw : d / 2 ≤ d - width := by rw [hw]; linarith
  have harg : d / 4 ≤ (d - width) / 2 := by linarith
  have harg_pos : 0 < (d - width) / 2 := by linarith
  let y : ℝ := c * Real.sqrt ((d - width) / 2)
  have hy_pos : 0 < y := mul_pos hc (Real.sqrt_pos.mpr harg_pos)
  have hy4_le : y ^ 4 / 24 ≤ Real.exp y := by
    have hsum := Real.sum_le_exp_of_nonneg hy_pos.le 5
    have hterm : y ^ 4 / (Nat.factorial 4 : ℝ) ≤ ∑ i ∈ Finset.range 5, y ^ i / (Nat.factorial i : ℝ) := by
      refine Finset.single_le_sum (f := fun i : ℕ => y ^ i / (Nat.factorial i : ℝ))
        (fun i _ => div_nonneg (pow_nonneg hy_pos.le i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (by norm_num))
    have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num
    rw [hfac] at hterm
    exact hterm.trans hsum
  have hexp_le : Real.exp (-y) ≤ 24 / y ^ 4 := by
    rw [Real.exp_neg, le_div_iff₀ (pow_pos hy_pos 4)]
    have h1 := mul_le_mul_of_nonneg_left hy4_le (Real.exp_pos y).le
    rw [inv_mul_le_iff₀ (Real.exp_pos y)]
    linarith [hy4_le]
  have hy4_ge : c ^ 4 * (d ^ 2 / 16) ≤ y ^ 4 := by
    have hsq : y ^ 2 = c ^ 2 * ((d - width) / 2) := by
      dsimp [y]
      rw [mul_pow, Real.sq_sqrt harg_pos.le]
    have h4 : y ^ 4 = c ^ 4 * ((d - width) / 2) ^ 2 := by
      calc y ^ 4 = (y ^ 2) ^ 2 := by ring
        _ = (c ^ 2 * ((d - width) / 2)) ^ 2 := by rw [hsq]
        _ = c ^ 4 * ((d - width) / 2) ^ 2 := by ring
    rw [h4]
    have hsq_le : (d / 4) ^ 2 ≤ ((d - width) / 2) ^ 2 := by
      nlinarith [harg]
    have h16 : (d / 4) ^ 2 = d ^ 2 / 16 := by ring
    rw [h16] at hsq_le
    exact mul_le_mul_of_nonneg_left hsq_le (by positivity)
  have hd_pos : 0 < d := by linarith
  have hrpow : d ^ (-2 : ℝ) = (d ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two]
    ring
  rw [hrpow]
  have h1 : Real.exp (-c * Real.sqrt ((d - width) / 2)) = Real.exp (-y) := by
    dsimp [y]; ring_nf
  rw [h1]
  calc Real.exp (-y) ≤ 24 / y ^ 4 := hexp_le
    _ ≤ 24 / (c ^ 4 * (d ^ 2 / 16)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hy4_ge
    _ = (384 / c ^ 4) * (d ^ 2)⁻¹ := by field_simp [hc.ne', hd_pos.ne']; ring

private lemma integrableOn_exp_neg_mul_const {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun d : ℝ => Real.exp (-σ * d)) (Set.Ioi (0 : ℝ)) ∧
    ∫ d in Set.Ioi (0 : ℝ), Real.exp (-σ * d) = σ⁻¹ := by
  have hint : IntegrableOn (fun d : ℝ => Real.exp (-σ * d)) (Set.Ioi (0 : ℝ)) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0) (b := σ)
      (by norm_num) (by norm_num) hσ
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp [Real.rpow_zero, Real.rpow_one]
  refine ⟨hint, ?_⟩
  have hstep : ∀ R : ℝ, ∫ d in (0 : ℝ)..R, Real.exp (-σ * d) =
      (-σ)⁻¹ * Real.exp (-σ * R) + σ⁻¹ := by
    intro R
    let F : ℝ → ℝ := fun d => (-σ)⁻¹ * Real.exp (-σ * d)
    have hderiv : ∀ d ∈ Set.uIcc (0 : ℝ) R, HasDerivAt F (Real.exp (-σ * d)) d := by
      intro d _
      have h1 : HasDerivAt (fun x : ℝ => -σ * x) (-σ) d := by
        simpa using (hasDerivAt_id d).const_mul (-σ)
      have h2 := h1.exp.const_mul (-σ)⁻¹
      convert h2 using 1
      field_simp [hσ.ne']
    have hcont : Continuous (fun d : ℝ => Real.exp (-σ * d)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 R)
    simp only [F, mul_zero, Real.exp_zero, mul_one, inv_neg] at hftc
    rw [inv_neg]
    linarith
  have hL : Tendsto (fun R : ℝ => ∫ d in (0 : ℝ)..R, Real.exp (-σ * d))
      atTop (nhds (∫ d in Set.Ioi (0 : ℝ), Real.exp (-σ * d))) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have h0 : Tendsto (fun R : ℝ => Real.exp (-σ * R)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hσ) tendsto_id)
  have hR : Tendsto (fun R : ℝ => (-σ)⁻¹ * Real.exp (-σ * R) + σ⁻¹) atTop (nhds σ⁻¹) := by
    simpa using (h0.const_mul (-σ)⁻¹).add (tendsto_const_nhds (x := σ⁻¹))
  exact tendsto_nhds_unique hL (hR.congr (fun R => (hstep R).symm))

end ClosureHwSquareWindowLaplaceStageAux

open ClosureHwSquareWindowLaplaceStageAux in
theorem Conjectures.Bsd.ClosureHwSquareWindowLaplaceStage : (∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (M c : ℝ),
  0 < M → 0 < c →
  let w : ℝ := Conjectures.Bsd.SeedTests.Window.width;
  let F : ℝ → Finset Nat.Primes := fun x =>
    (Conjectures.Bsd.SeedTests.Window.finite_logp_le (Real.log x)).toFinset;
  let l : Nat.Primes → ℝ := Set.indicator S Conjectures.Bsd.SeedTests.Window.logp;
  let b : Nat.Primes → ℝ := fun p => l p * (2 * Real.cos (2 * θ p));
  let P : ℝ → ℝ := fun x => ∑ p ∈ F x, l p;
  let R : ℝ → ℝ := fun x => ∑ p ∈ F x, l p * (2 * Real.cos (θ p))^2;
  let E : ℝ → ℝ := fun x => x + ∑ p ∈ F x, b p;
  let H : ℝ → ℝ → ℝ := fun a z =>
    ∑ p ∈ (Conjectures.Bsd.SeedTests.Window.finite_logp_le (z/2)).toFinset,
      Set.indicator {q : Nat.Primes | a < 2 * Conjectures.Bsd.SeedTests.Window.logp q}
        (fun q => b q / (q.val : ℝ)) p;
  let K2 : ℝ → ℝ := fun d =>
    ∑ q ∈ (Conjectures.Bsd.SeedTests.Window.patch S d).filter (fun q => q.2 = true),
      Conjectures.Bsd.SeedTests.Window.weight q *
      Conjectures.Bsd.SeedTests.Window.tent (d-Conjectures.Bsd.SeedTests.Window.shift q) *
      (2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q));
  (∀ x : ℝ, 2 ≤ x →
    |P x-x| + |R x-x| ≤ M*x*Real.exp (-c*Real.sqrt (Real.log x))) →
  ((∀ x : ℝ, E x = R x - 2*P x + x) ∧
    (∀ x : ℝ, 2 ≤ x →
      |E x| ≤ 2*M*x*Real.exp (-c*Real.sqrt (Real.log x)))) ∧
  ((∀ a z : ℝ, 2 ≤ a → a ≤ z →
    let u : ℝ := Real.exp (a/2);
    let v : ℝ := Real.exp (z/2);
    H a z + (z-a)/2 =
      E v/v - E u/u + ∫ t in u..v, E t/t^2) ∧
    (∀ a z : ℝ, 2 ≤ a → a ≤ z → z-a ≤ 2 →
      |H a z + (z-a)/2| ≤ 6*M*Real.exp (-c*Real.sqrt (a/2)))) ∧
  ((∀ d : ℝ, K2 d = ∫ u in (0:ℝ)..w, H (d-u) (d+u)) ∧
    (∀ d : ℝ, 3 ≤ d →
      |K2 d + w^2/2| ≤ 6*M*w*Real.exp (-c*Real.sqrt ((d-w)/2)))) ∧
  (Continuous K2 ∧ Conjectures.Bsd.SeedTests.Window.polyBound K2 ∧
    MeasureTheory.IntegrableOn (fun d : ℝ => K2 d + w^2/2) (Set.Ioi (0:ℝ))) ∧
  ((∀ σ : ℝ, 0 < σ →
    MeasureTheory.IntegrableOn (fun d : ℝ => Real.exp (-σ*d) * K2 d)
      (Set.Ioi (0:ℝ)) ∧
    |σ * Conjectures.Bsd.SeedTests.Window.lap K2 σ + w^2/2| ≤
      σ * (∫ d in Set.Ioi (0:ℝ), |K2 d + w^2/2|)) ∧
    Filter.Tendsto (fun σ : ℝ => σ * Conjectures.Bsd.SeedTests.Window.lap K2 σ)
      (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (-(w^2)/2)))) := by
  intro S θ M c hM hc
  dsimp only
  intro hPR
  let w : ℝ := Conjectures.Bsd.SeedTests.Window.width
  let F : ℝ → Finset Nat.Primes := fun x =>
    (Conjectures.Bsd.SeedTests.Window.finite_logp_le (Real.log x)).toFinset
  let l : Nat.Primes → ℝ := Set.indicator S Conjectures.Bsd.SeedTests.Window.logp
  let b : Nat.Primes → ℝ := fun p => l p * (2 * Real.cos (2 * θ p))
  let P : ℝ → ℝ := fun x => ∑ p ∈ F x, l p
  let R : ℝ → ℝ := fun x => ∑ p ∈ F x, l p * (2 * Real.cos (θ p)) ^ 2
  let E : ℝ → ℝ := fun x => x + ∑ p ∈ F x, b p
  let H : ℝ → ℝ → ℝ := fun a z =>
    ∑ p ∈ (Conjectures.Bsd.SeedTests.Window.finite_logp_le (z / 2)).toFinset,
      Set.indicator {q : Nat.Primes | a < 2 * Conjectures.Bsd.SeedTests.Window.logp q}
        (fun q => b q / (q.val : ℝ)) p
  let K2 : ℝ → ℝ := fun d =>
    ∑ q ∈ (Conjectures.Bsd.SeedTests.Window.patch S d).filter (fun q => q.2 = true),
      Conjectures.Bsd.SeedTests.Window.weight q *
      Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) *
      (2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q))
  have hE_eq : ∀ x : ℝ, E x = R x - 2 * P x + x := by
    intro x
    have hsum : R x - 2 * P x = ∑ p ∈ F x, b p := by
      dsimp only [R, P, b]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hcos : 2 * Real.cos (2 * θ p) = (2 * Real.cos (θ p)) ^ 2 - 2 := by
        rw [Real.cos_two_mul]; ring
      rw [hcos]; ring
    dsimp only [E]
    linarith
  have hE_bd : ∀ x : ℝ, 2 ≤ x → |E x| ≤ 2 * M * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    intro x hx
    have heq : E x = (R x - x) - 2 * (P x - x) := by
      rw [hE_eq x]; ring
    rw [heq]
    have htri : |(R x - x) - 2 * (P x - x)| ≤ |R x - x| + 2 * |P x - x| := by
      calc |(R x - x) - 2 * (P x - x)| ≤ |R x - x| + |2 * (P x - x)| := abs_sub _ _
        _ = |R x - x| + 2 * |P x - x| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hpr := hPR x hx
    linarith [abs_nonneg (R x - x), abs_nonneg (P x - x)]
  have hH_eq : ∀ a z : ℝ, 2 ≤ a → a ≤ z →
      let u : ℝ := Real.exp (a / 2)
      let v : ℝ := Real.exp (z / 2)
      H a z + (z - a) / 2 = E v / v - E u / u + ∫ t in u..v, E t / t ^ 2 := by
    intro a z ha haz
    dsimp only
    let u : ℝ := Real.exp (a / 2)
    let v : ℝ := Real.exp (z / 2)
    have hu : 0 < u := Real.exp_pos _
    have hv : 0 < v := Real.exp_pos _
    have huv : u ≤ v := Real.exp_le_exp.mpr (by linarith)
    have hFv_eq : F v = (Conjectures.Bsd.SeedTests.Window.finite_logp_le (z / 2)).toFinset := by
      dsimp only [F, v]; rw [Real.log_exp]
    have hS_repr : ∀ t : ℝ, u ≤ t → t ≤ v →
        ∑ p ∈ F t, b p = ∑ p ∈ F v, if (p.val : ℝ) ≤ t then b p else 0 := by
      intro t hut htv
      have ht : 0 < t := lt_of_lt_of_le hu hut
      have hsub : F t ⊆ F v := by
        intro p hp
        rw [mem_F_iff ht] at hp
        rw [mem_F_iff hv]
        exact hp.trans htv
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p
      dsimp only [F]
      simp only [Finset.mem_filter, mem_F_iff ht, mem_F_iff hv]
      exact ⟨fun h => ⟨h.trans htv, h⟩, fun h => h.2⟩
    have hE_on : ∀ t ∈ Set.uIcc u v,
        E t / t ^ 2 = (1 : ℝ) / t + ∑ p ∈ F v, (if (p.val : ℝ) ≤ t then b p else 0) / t ^ 2 := by
      intro t ht
      rw [Set.uIcc_of_le huv] at ht
      have ht0 : t ≠ 0 := (lt_of_lt_of_le hu ht.1).ne'
      dsimp only [E]
      rw [hS_repr t ht.1 ht.2, add_div, Finset.sum_div]
      congr 1
      field_simp [ht0]
    have hint_inv : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / t) volume u v := by
      refine (continuousOn_const.div continuousOn_id (fun t ht => ?_)).intervalIntegrable
      rw [Set.uIcc_of_le huv] at ht
      exact (lt_of_lt_of_le hu ht.1).ne'
    have hint_prime : ∀ p ∈ F v,
        IntervalIntegrable (fun t : ℝ => (if (p.val : ℝ) ≤ t then b p else 0) / t ^ 2)
          volume u v := fun p hp =>
      (single_prime_abel_int hu huv p ((mem_F_iff hv p).mp hp) (b p)).1
    have hint_sum : IntervalIntegrable
        (fun t : ℝ => ∑ p ∈ F v, (if (p.val : ℝ) ≤ t then b p else 0) / t ^ 2) volume u v :=
      intervalIntegrable_finset_sum (F v) _ hint_prime
    have hInt_E : ∫ t in u..v, E t / t ^ 2 =
        (z - a) / 2 + ∑ p ∈ F v, ∫ t in u..v, (if (p.val : ℝ) ≤ t then b p else 0) / t ^ 2 := by
      rw [intervalIntegral.integral_congr hE_on,
        intervalIntegral.integral_add hint_inv hint_sum,
        integral_inv_eq hu huv,
        integral_finset_sum_interval (F v) _ hint_prime]
      have hlog : Real.log v - Real.log u = (z - a) / 2 := by
        dsimp only [u, v]; rw [Real.log_exp, Real.log_exp]; ring
      rw [hlog]
    have hEv_div : E v / v = 1 + ∑ p ∈ F v, (if (p.val : ℝ) ≤ v then b p else 0) / v := by
      dsimp only [E]
      rw [hS_repr v huv le_rfl, add_div, div_self hv.ne', Finset.sum_div]
    have hEu_div : E u / u = 1 + ∑ p ∈ F v, (if (p.val : ℝ) ≤ u then b p else 0) / u := by
      dsimp only [E]
      rw [hS_repr u le_rfl huv, add_div, div_self hu.ne', Finset.sum_div]
    rw [hInt_E, hEv_div, hEu_div]
    have hcomb : (1 + ∑ p ∈ F v, (if (p.val : ℝ) ≤ v then b p else 0) / v) -
        (1 + ∑ p ∈ F v, (if (p.val : ℝ) ≤ u then b p else 0) / u) +
        ((z - a) / 2 + ∑ p ∈ F v, ∫ t in u..v, (if (p.val : ℝ) ≤ t then b p else 0) / t ^ 2) =
        (∑ p ∈ F v, ((if (p.val : ℝ) ≤ v then b p else 0) / v -
          (if (p.val : ℝ) ≤ u then b p else 0) / u +
          ∫ t in u..v, (if (p.val : ℝ) ≤ t then b p else 0) / t ^ 2)) + (z - a) / 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
    rw [hcomb]
    congr 1
    rw [hFv_eq]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_fv : p ∈ F v := by rwa [hFv_eq]
    have hpv : (p.val : ℝ) ≤ v := (mem_F_iff hv p).mp hp_fv
    rw [(single_prime_abel_int hu huv p hpv (b p)).2]
    have hp_pos : (0 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.pos
    have hiff : a < 2 * Conjectures.Bsd.SeedTests.Window.logp p ↔ u < (p.val : ℝ) := by
      dsimp only [u, Conjectures.Bsd.SeedTests.Window.logp]
      rw [← Real.log_lt_log_iff hu hp_pos, Real.log_exp]
      constructor <;> intro h <;> linarith
    by_cases h : u < (p.val : ℝ)
    · have h' : p ∈ {q : Nat.Primes | a < 2 * Conjectures.Bsd.SeedTests.Window.logp q} :=
        hiff.mpr h
      simp [h, h']
    · have h' : p ∉ {q : Nat.Primes | a < 2 * Conjectures.Bsd.SeedTests.Window.logp q} :=
        fun hm => h (hiff.mp hm)
      simp [h, h']
  have hH_bd : ∀ a z : ℝ, 2 ≤ a → a ≤ z → z - a ≤ 2 →
      |H a z + (z - a) / 2| ≤ 6 * M * Real.exp (-c * Real.sqrt (a / 2)) := by
    intro a z ha haz hza
    let u : ℝ := Real.exp (a / 2)
    let v : ℝ := Real.exp (z / 2)
    have hu_ge : 2 ≤ u := by
      dsimp only [u]
      have h1 := Real.add_one_le_exp (a / 2)
      linarith
    have hu : 0 < u := by linarith
    have huv : u ≤ v := Real.exp_le_exp.mpr (by linarith)
    have hv_ge : 2 ≤ v := hu_ge.trans huv
    have hv : 0 < v := by linarith
    have hEu : |E u / u| ≤ 2 * M * Real.exp (-c * Real.sqrt (a / 2)) := by
      rw [abs_div, abs_of_pos hu, div_le_iff₀ hu]
      have h1 := hE_bd u hu_ge
      have hlu : Real.log u = a / 2 := Real.log_exp _
      rw [hlu] at h1
      linarith
    have hEv : |E v / v| ≤ 2 * M * Real.exp (-c * Real.sqrt (a / 2)) := by
      rw [abs_div, abs_of_pos hv, div_le_iff₀ hv]
      have h1 := hE_bd v hv_ge
      have hlv : Real.log v = z / 2 := Real.log_exp _
      rw [hlv] at h1
      have hexp : Real.exp (-c * Real.sqrt (z / 2)) ≤ Real.exp (-c * Real.sqrt (a / 2)) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : Real.sqrt (a / 2) ≤ Real.sqrt (z / 2) := Real.sqrt_le_sqrt (by linarith)
        nlinarith
      calc |E v| ≤ 2 * M * v * Real.exp (-c * Real.sqrt (z / 2)) := h1
        _ ≤ 2 * M * v * Real.exp (-c * Real.sqrt (a / 2)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = 2 * M * Real.exp (-c * Real.sqrt (a / 2)) * v := by ring
    have hInt_bd : |∫ t in u..v, E t / t ^ 2| ≤ 2 * M * Real.exp (-c * Real.sqrt (a / 2)) := by
      have hFv_eq : F v = (Conjectures.Bsd.SeedTests.Window.finite_logp_le (z / 2)).toFinset := by
        dsimp only [F, v]; rw [Real.log_exp]
      have hint_E : IntervalIntegrable (fun t : ℝ => E t / t ^ 2) volume u v := by
        have hint_inv : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / t) volume u v := by
          refine (continuousOn_const.div continuousOn_id (fun t ht => ?_)).intervalIntegrable
          rw [Set.uIcc_of_le huv] at ht
          exact (lt_of_lt_of_le hu ht.1).ne'
        have hint_prime : ∀ p ∈ F v,
            IntervalIntegrable (fun t : ℝ => (if (p.val : ℝ) ≤ t then b p else 0) / t ^ 2)
              volume u v := fun p hp =>
          (single_prime_abel_int hu huv p ((mem_F_iff hv p).mp hp) (b p)).1
        refine (hint_inv.add (intervalIntegrable_finset_sum (F v) _ hint_prime)).congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
        have htu := Set.uIoc_subset_uIcc ht
        rw [Set.uIcc_of_le huv] at htu
        have ht0 : t ≠ 0 := (lt_of_lt_of_le hu htu.1).ne'
        have hSr : ∑ p ∈ F t, b p = ∑ p ∈ F v, if (p.val : ℝ) ≤ t then b p else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext p
          dsimp only [F]
          simp only [Finset.mem_filter, mem_F_iff (lt_of_lt_of_le hu htu.1), mem_F_iff hv]
          exact ⟨fun h => ⟨h.trans htu.2, h⟩, fun h => h.2⟩
        dsimp only [E]
        rw [hSr, add_div, Finset.sum_div]
        congr 1
        field_simp [ht0]
      let C0 : ℝ := 2 * M * Real.exp (-c * Real.sqrt (a / 2))
      have hint_dom : IntervalIntegrable (fun t : ℝ => C0 * ((1 : ℝ) / t)) volume u v := by
        refine ((continuousOn_const.div continuousOn_id (fun t ht => ?_)).intervalIntegrable).const_mul C0
        rw [Set.uIcc_of_le huv] at ht
        exact (lt_of_lt_of_le hu ht.1).ne'
      have hnorm_le : ‖∫ t in u..v, E t / t ^ 2‖ ≤ ∫ t in u..v, C0 * ((1 : ℝ) / t) := by
        refine intervalIntegral.norm_integral_le_of_norm_le huv ?_ hint_dom
        refine Filter.Eventually.of_forall fun t ht => ?_
        have ht_ge : 2 ≤ t := hu_ge.trans ht.1.le
        have ht_pos : 0 < t := by linarith
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht_pos)]
        have h1 := hE_bd t ht_ge
        have hlt : a / 2 ≤ Real.log t := by
          rw [← Real.log_exp (a / 2)]
          exact Real.log_le_log hu ht.1.le
        have hexp : Real.exp (-c * Real.sqrt (Real.log t)) ≤ Real.exp (-c * Real.sqrt (a / 2)) := by
          refine Real.exp_le_exp.mpr ?_
          have hsq := Real.sqrt_le_sqrt hlt
          nlinarith
        have hnum : |E t| ≤ C0 * t := by
          dsimp only [C0]
          calc |E t| ≤ 2 * M * t * Real.exp (-c * Real.sqrt (Real.log t)) := h1
            _ ≤ 2 * M * t * Real.exp (-c * Real.sqrt (a / 2)) :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
            _ = 2 * M * Real.exp (-c * Real.sqrt (a / 2)) * t := by ring
        calc |E t| / t ^ 2 ≤ (C0 * t) / t ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg t)
          _ = C0 * (1 / t) := by field_simp [ht_pos.ne']
      rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_inv_eq hu huv] at hnorm_le
      have hlog : Real.log v - Real.log u = (z - a) / 2 := by
        dsimp only [u, v]; rw [Real.log_exp, Real.log_exp]; ring
      rw [hlog] at hnorm_le
      have hC0_nn : 0 ≤ C0 := by dsimp only [C0]; positivity
      have hza' : (z - a) / 2 ≤ 1 := by linarith
      calc |∫ t in u..v, E t / t ^ 2| ≤ C0 * ((z - a) / 2) := hnorm_le
        _ ≤ C0 * 1 := mul_le_mul_of_nonneg_left hza' hC0_nn
        _ = C0 := mul_one _
    rw [hH_eq a z ha haz]
    calc |E v / v - E u / u + ∫ t in u..v, E t / t ^ 2|
        ≤ |E v / v - E u / u| + |∫ t in u..v, E t / t ^ 2| := abs_add_le _ _
      _ ≤ (|E v / v| + |E u / u|) + |∫ t in u..v, E t / t ^ 2| := by
          linarith [abs_sub (E v / v) (E u / u)]
      _ ≤ 2 * M * Real.exp (-c * Real.sqrt (a / 2)) + 2 * M * Real.exp (-c * Real.sqrt (a / 2)) +
          2 * M * Real.exp (-c * Real.sqrt (a / 2)) := by linarith
      _ = 6 * M * Real.exp (-c * Real.sqrt (a / 2)) := by ring
  have hK2_eq : ∀ d : ℝ, K2 d = ∫ u in (0 : ℝ)..w, H (d - u) (d + u) := by
    intro d
    classical
    let P0 : Finset Nat.Primes :=
      (Conjectures.Bsd.SeedTests.Window.finite_logp_le ((d + 1) / 2)).toFinset
    have hH_repr : ∀ u ∈ Set.uIcc (0 : ℝ) w,
        H (d - u) (d + u) = ∑ p ∈ P0,
          if d - u < 2 * Conjectures.Bsd.SeedTests.Window.logp p ∧
             2 * Conjectures.Bsd.SeedTests.Window.logp p ≤ d + u
          then b p / (p.val : ℝ) else 0 := by
      intro u hu
      rw [Set.uIcc_of_le Conjectures.Bsd.SeedTests.Window.width_pos.le] at hu
      have hw1 : w ≤ 1 := by dsimp only [w, Conjectures.Bsd.SeedTests.Window.width]; norm_num
      have hsub : (Conjectures.Bsd.SeedTests.Window.finite_logp_le ((d + u) / 2)).toFinset ⊆ P0 := by
        intro p hp
        rw [Set.Finite.mem_toFinset] at hp ⊢
        change Conjectures.Bsd.SeedTests.Window.logp p ≤ (d + 1) / 2
        have hp' : Conjectures.Bsd.SeedTests.Window.logp p ≤ (d + u) / 2 := hp
        linarith [hu.2, hw1]
      dsimp only [H]
      refine Finset.sum_subset_zero_on_sdiff hsub ?_ ?_
      · intro p hp
        rw [Finset.mem_sdiff] at hp
        have hnot : ¬ (2 * Conjectures.Bsd.SeedTests.Window.logp p ≤ d + u) := by
          intro hle
          apply hp.2
          rw [Set.Finite.mem_toFinset]
          change Conjectures.Bsd.SeedTests.Window.logp p ≤ (d + u) / 2
          linarith
        simp [hnot]
      · intro p hp
        have hle : 2 * Conjectures.Bsd.SeedTests.Window.logp p ≤ d + u := by
          have hp' : Conjectures.Bsd.SeedTests.Window.logp p ≤ (d + u) / 2 :=
            (Set.Finite.mem_toFinset _).mp hp
          linarith
        by_cases hlt : d - u < 2 * Conjectures.Bsd.SeedTests.Window.logp p
        · have hmem : p ∈ {q : Nat.Primes | d - u < 2 * Conjectures.Bsd.SeedTests.Window.logp q} := hlt
          simp [hlt, hle, hmem]
        · have hmem : p ∉ {q : Nat.Primes | d - u < 2 * Conjectures.Bsd.SeedTests.Window.logp q} := hlt
          simp [hlt, hmem]
    have hint_p : ∀ p ∈ P0,
        IntervalIntegrable (fun u : ℝ =>
          if d - u < 2 * Conjectures.Bsd.SeedTests.Window.logp p ∧
             2 * Conjectures.Bsd.SeedTests.Window.logp p ≤ d + u
          then b p / (p.val : ℝ) else 0) volume 0 w := fun p _ =>
      (single_tent_integral d (2 * Conjectures.Bsd.SeedTests.Window.logp p) (b p / (p.val : ℝ))).1
    rw [intervalIntegral.integral_congr hH_repr, integral_finset_sum_interval P0 _ hint_p]
    have hrhs : ∑ p ∈ P0, ∫ u in (0 : ℝ)..w,
        (if d - u < 2 * Conjectures.Bsd.SeedTests.Window.logp p ∧
            2 * Conjectures.Bsd.SeedTests.Window.logp p ≤ d + u
         then b p / (p.val : ℝ) else 0) =
        ∑ p ∈ P0, Conjectures.Bsd.SeedTests.Window.tent (d - 2 * Conjectures.Bsd.SeedTests.Window.logp p) *
          (b p / (p.val : ℝ)) :=
      Finset.sum_congr rfl fun p _ =>
        (single_tent_integral d (2 * Conjectures.Bsd.SeedTests.Window.logp p) (b p / (p.val : ℝ))).2
    rw [hrhs]
    dsimp only [K2]
    let Q0 : Finset Conjectures.Bsd.SeedTests.Window.PPIdx :=
      (Conjectures.Bsd.SeedTests.Window.patch S d).filter (fun q => q.2 = true)
    have himg : Q0.image Prod.fst ⊆ P0 := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      rw [Finset.mem_filter] at hq
      have hp' := (Set.Finite.mem_toFinset _).mp hq.1
      have hsh : Conjectures.Bsd.SeedTests.Window.shift q =
          2 * Conjectures.Bsd.SeedTests.Window.logp q.1 := by
        unfold Conjectures.Bsd.SeedTests.Window.shift Conjectures.Bsd.SeedTests.Window.ppow
        simp [hq.2]
      have habs := abs_le.mp hp'.2
      rw [Set.Finite.mem_toFinset]
      change Conjectures.Bsd.SeedTests.Window.logp q.1 ≤ (d + 1) / 2
      linarith
    have hQ0_sum : ∑ q ∈ Q0,
        Conjectures.Bsd.SeedTests.Window.weight q *
        Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) *
        (2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q)) =
        ∑ p ∈ Q0.image Prod.fst,
          Conjectures.Bsd.SeedTests.Window.tent (d - 2 * Conjectures.Bsd.SeedTests.Window.logp p) *
            (b p / (p.val : ℝ)) := by
      rw [Finset.sum_image (fun q1 hq1 q2 hq2 heq => by
        rw [Finset.mem_coe] at hq1 hq2
        dsimp only [Q0] at hq1 hq2
        rw [Finset.mem_filter] at hq1 hq2
        exact Prod.ext heq (hq1.2.trans hq2.2.symm))]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.mem_filter] at hq
      have hqS : q.1 ∈ S := ((Set.Finite.mem_toFinset _).mp hq.1).1
      have hsh : Conjectures.Bsd.SeedTests.Window.shift q =
          2 * Conjectures.Bsd.SeedTests.Window.logp q.1 := by
        unfold Conjectures.Bsd.SeedTests.Window.shift Conjectures.Bsd.SeedTests.Window.ppow
        simp [hq.2]
      have hang : Conjectures.Bsd.SeedTests.Window.ppAngle θ q = 2 * θ q.1 := by
        unfold Conjectures.Bsd.SeedTests.Window.ppAngle Conjectures.Bsd.SeedTests.Window.ppow
        simp [hq.2]
      have hw_eq : Conjectures.Bsd.SeedTests.Window.weight q =
          Conjectures.Bsd.SeedTests.Window.logp q.1 / (q.1.val : ℝ) := by
        unfold Conjectures.Bsd.SeedTests.Window.weight
        rw [hsh]
        have hpos : (0 : ℝ) < (q.1.val : ℝ) := by exact_mod_cast q.1.property.pos
        have hexp : Real.exp (-(2 * Conjectures.Bsd.SeedTests.Window.logp q.1) / 2) =
            ((q.1.val : ℝ))⁻¹ := by
          rw [show -(2 * Conjectures.Bsd.SeedTests.Window.logp q.1) / 2 =
            -Conjectures.Bsd.SeedTests.Window.logp q.1 by ring, Real.exp_neg]
          unfold Conjectures.Bsd.SeedTests.Window.logp
          rw [Real.exp_log hpos]
        rw [hexp, div_eq_mul_inv]
      have hb_eq : b q.1 = Conjectures.Bsd.SeedTests.Window.logp q.1 * (2 * Real.cos (2 * θ q.1)) := by
        dsimp only [b, l]
        rw [Set.indicator_of_mem hqS]
      rw [hsh, hang, hw_eq, hb_eq]
      ring
    rw [hQ0_sum]
    refine Finset.sum_subset_zero_on_sdiff himg ?_ (fun _ _ => rfl)
    intro p hp
    rw [Finset.mem_sdiff] at hp
    by_cases hpS : p ∈ S
    · have hnot : (p, true) ∉ Q0 := fun h => hp.2 (Finset.mem_image.mpr ⟨(p, true), h, rfl⟩)
      have hgt : 1 < |d - 2 * Conjectures.Bsd.SeedTests.Window.logp p| := by
        by_contra hle
        have hle' : |d - 2 * Conjectures.Bsd.SeedTests.Window.logp p| ≤ 1 := not_lt.mp hle
        apply hnot
        rw [Finset.mem_filter]
        refine ⟨(Set.Finite.mem_toFinset _).mpr ⟨hpS, ?_⟩, rfl⟩
        unfold Conjectures.Bsd.SeedTests.Window.shift Conjectures.Bsd.SeedTests.Window.ppow
        simpa using hle'
      have ht : Conjectures.Bsd.SeedTests.Window.tent (d - 2 * Conjectures.Bsd.SeedTests.Window.logp p) = 0 := by
        unfold Conjectures.Bsd.SeedTests.Window.tent Conjectures.Bsd.SeedTests.Window.width
        exact max_eq_right (by linarith)
      rw [ht, zero_mul]
    · have hb0 : b p = 0 := by
        dsimp only [b, l]; rw [Set.indicator_of_notMem hpS, zero_mul]
      rw [hb0, zero_div, mul_zero]
  have hK2_bd : ∀ d : ℝ, 3 ≤ d →
      |K2 d + w ^ 2 / 2| ≤ 6 * M * w * Real.exp (-c * Real.sqrt ((d - w) / 2)) := by
    intro d hd
    have hw0 : 0 < w := Conjectures.Bsd.SeedTests.Window.width_pos
    have hw_val : w = 1 / 10 := rfl
    have hint_u : ∫ u in (0 : ℝ)..w, u = w ^ 2 / 2 := by
      rw [integral_id]; ring
    have hint_H : IntervalIntegrable (fun u : ℝ => H (d - u) (d + u)) volume 0 w := by
      classical
      let P0 : Finset Nat.Primes :=
        (Conjectures.Bsd.SeedTests.Window.finite_logp_le ((d + 1) / 2)).toFinset
      have hint_p : ∀ p ∈ P0,
          IntervalIntegrable (fun u : ℝ =>
            if d - u < 2 * Conjectures.Bsd.SeedTests.Window.logp p ∧
               2 * Conjectures.Bsd.SeedTests.Window.logp p ≤ d + u
            then b p / (p.val : ℝ) else 0) volume 0 w := fun p _ =>
        (single_tent_integral d (2 * Conjectures.Bsd.SeedTests.Window.logp p) (b p / (p.val : ℝ))).1
      refine (intervalIntegrable_finset_sum P0 _ hint_p).congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      have hu' := Set.uIoc_subset_uIcc hu
      rw [Set.uIcc_of_le hw0.le] at hu'
      have hw1 : w ≤ 1 := by rw [hw_val]; norm_num
      have hsub : (Conjectures.Bsd.SeedTests.Window.finite_logp_le ((d + u) / 2)).toFinset ⊆ P0 := by
        intro p hp
        rw [Set.Finite.mem_toFinset] at hp ⊢
        change Conjectures.Bsd.SeedTests.Window.logp p ≤ (d + 1) / 2
        have hp' : Conjectures.Bsd.SeedTests.Window.logp p ≤ (d + u) / 2 := hp
        linarith [hu'.2, hw1]
      dsimp only [H]
      symm
      refine Finset.sum_subset_zero_on_sdiff hsub ?_ ?_
      · intro p hp
        rw [Finset.mem_sdiff] at hp
        have hnot : ¬ (2 * Conjectures.Bsd.SeedTests.Window.logp p ≤ d + u) := by
          intro hle
          apply hp.2
          rw [Set.Finite.mem_toFinset]
          change Conjectures.Bsd.SeedTests.Window.logp p ≤ (d + u) / 2
          linarith
        simp [hnot]
      · intro p hp
        have hle : 2 * Conjectures.Bsd.SeedTests.Window.logp p ≤ d + u := by
          have hp' : Conjectures.Bsd.SeedTests.Window.logp p ≤ (d + u) / 2 :=
            (Set.Finite.mem_toFinset _).mp hp
          linarith
        by_cases hlt : d - u < 2 * Conjectures.Bsd.SeedTests.Window.logp p
        · have hmem : p ∈ {q : Nat.Primes | d - u < 2 * Conjectures.Bsd.SeedTests.Window.logp q} := hlt
          simp [hlt, hle, hmem]
        · have hmem : p ∉ {q : Nat.Primes | d - u < 2 * Conjectures.Bsd.SeedTests.Window.logp q} := hlt
          simp [hlt, hmem]
    have hsum_eq : K2 d + w ^ 2 / 2 = ∫ u in (0 : ℝ)..w, (H (d - u) (d + u) + u) := by
      have hint_id : IntervalIntegrable (fun u : ℝ => u) volume 0 w :=
        (continuous_id : Continuous (fun u : ℝ => u)).intervalIntegrable 0 w
      rw [hK2_eq d, ← hint_u, ← intervalIntegral.integral_add hint_H hint_id]
    rw [hsum_eq]
    have hbd_on : ∀ u ∈ Set.uIoc (0 : ℝ) w,
        ‖H (d - u) (d + u) + u‖ ≤ 6 * M * Real.exp (-c * Real.sqrt ((d - w) / 2)) := by
      intro u hu
      rw [Set.uIoc_of_le hw0.le] at hu
      rw [Real.norm_eq_abs]
      have h1 := hH_bd (d - u) (d + u) (by linarith [hw_val, hu.2]) (by linarith [hu.1])
        (by linarith [hw_val, hu.2])
      have hu_eq : ((d + u) - (d - u)) / 2 = u := by ring
      rw [hu_eq] at h1
      have hexp : Real.exp (-c * Real.sqrt ((d - u) / 2)) ≤ Real.exp (-c * Real.sqrt ((d - w) / 2)) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : Real.sqrt ((d - w) / 2) ≤ Real.sqrt ((d - u) / 2) :=
          Real.sqrt_le_sqrt (by linarith [hu.2])
        nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd_on
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hw0] at hnorm
    linarith
  have hcont_K2 : Continuous K2 := continuous_K2 S θ
  have hbound_K2 : ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 ≤ d → |K2 d| ≤ C := by
    have hcomp : IsCompact (Set.Icc (0 : ℝ) 3) := isCompact_Icc
    obtain ⟨C1, hC1⟩ := hcomp.exists_bound_of_continuousOn hcont_K2.continuousOn
    let C : ℝ := max C1 (w ^ 2 / 2 + 6 * M * w) + 1
    have hCpos : 0 < C := by
      have h0 : 0 ≤ w ^ 2 / 2 + 6 * M * w := by
        have hw0 := Conjectures.Bsd.SeedTests.Window.width_pos
        positivity
      dsimp only [C]
      linarith [le_max_right C1 (w ^ 2 / 2 + 6 * M * w)]
    refine ⟨C, hCpos, fun d hd => ?_⟩
    by_cases h3 : d ≤ 3
    · have h1 := hC1 d ⟨hd, h3⟩
      rw [Real.norm_eq_abs] at h1
      dsimp only [C]
      linarith [le_max_left C1 (w ^ 2 / 2 + 6 * M * w)]
    · have hd3 : 3 ≤ d := (not_le.mp h3).le
      have h1 := hK2_bd d hd3
      have hexp1 : Real.exp (-c * Real.sqrt ((d - w) / 2)) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        have hsq : 0 ≤ Real.sqrt ((d - w) / 2) := Real.sqrt_nonneg _
        nlinarith
      have h2 : |K2 d + w ^ 2 / 2| ≤ 6 * M * w := by
        have hw0 := Conjectures.Bsd.SeedTests.Window.width_pos
        calc |K2 d + w ^ 2 / 2| ≤ 6 * M * w * Real.exp (-c * Real.sqrt ((d - w) / 2)) := h1
          _ ≤ 6 * M * w * 1 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
          _ = 6 * M * w := mul_one _
      have h3' : |K2 d| ≤ w ^ 2 / 2 + 6 * M * w := by
        have hsub : K2 d = (K2 d + w ^ 2 / 2) - w ^ 2 / 2 := by ring
        rw [hsub]
        calc |(K2 d + w ^ 2 / 2) - w ^ 2 / 2| ≤ |K2 d + w ^ 2 / 2| + |w ^ 2 / 2| := abs_sub _ _
          _ = |K2 d + w ^ 2 / 2| + w ^ 2 / 2 := by
            rw [abs_of_nonneg (div_nonneg (sq_nonneg w) (by norm_num))]
          _ ≤ 6 * M * w + w ^ 2 / 2 := by linarith
          _ = w ^ 2 / 2 + 6 * M * w := by ring
      dsimp only [C]
      linarith [le_max_right C1 (w ^ 2 / 2 + 6 * M * w)]
  have hpoly_K2 : Conjectures.Bsd.SeedTests.Window.polyBound K2 := by
    rcases hbound_K2 with ⟨C, hC, hCbd⟩
    exact ⟨C, 0, hC, fun d hd => by simpa [pow_zero] using hCbd d hd⟩
  have hint_centered : MeasureTheory.IntegrableOn (fun d : ℝ => K2 d + w ^ 2 / 2) (Set.Ioi (0 : ℝ)) := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 3 ∪ Set.Ioi (3 : ℝ) :=
      (Set.Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
    rw [hunion]
    refine IntegrableOn.union ?_ ?_
    · exact ((hcont_K2.add continuous_const).continuousOn.integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
    · have hrpow : IntegrableOn (fun d : ℝ => d ^ (-2 : ℝ)) (Set.Ioi (3 : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
      have hdom : IntegrableOn (fun d : ℝ => (6 * M * w * (384 / c ^ 4)) * d ^ (-2 : ℝ))
          (Set.Ioi (3 : ℝ)) := hrpow.const_mul _
      refine hdom.mono' (hcont_K2.add continuous_const).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with d hd
      rw [Real.norm_eq_abs]
      have h1 := hK2_bd d (le_of_lt hd)
      have h2 := exp_neg_sqrt_le_inv_sq hc (le_of_lt hd)
      have hw0 := Conjectures.Bsd.SeedTests.Window.width_pos
      calc |K2 d + w ^ 2 / 2|
          ≤ 6 * M * w * Real.exp (-c * Real.sqrt ((d - w) / 2)) := h1
        _ ≤ 6 * M * w * ((384 / c ^ 4) * d ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (6 * M * w * (384 / c ^ 4)) * d ^ (-2 : ℝ) := by ring
  have hLap_part : ∀ σ : ℝ, 0 < σ →
      MeasureTheory.IntegrableOn (fun d : ℝ => Real.exp (-σ * d) * K2 d) (Set.Ioi (0 : ℝ)) ∧
      |σ * Conjectures.Bsd.SeedTests.Window.lap K2 σ + w ^ 2 / 2| ≤
        σ * (∫ d in Set.Ioi (0 : ℝ), |K2 d + w ^ 2 / 2|) := by
    intro σ hσ
    rcases hbound_K2 with ⟨C, hC, hCbd⟩
    obtain ⟨hexp_int, hexp_val⟩ := integrableOn_exp_neg_mul_const hσ
    have hK2_int : IntegrableOn (fun d : ℝ => Real.exp (-σ * d) * K2 d) (Set.Ioi (0 : ℝ)) := by
      refine (hexp_int.const_mul C).mono'
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hcont_K2).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with d hd
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-σ * d) * |K2 d| ≤ Real.exp (-σ * d) * C :=
            mul_le_mul_of_nonneg_left (hCbd d (le_of_lt hd)) (Real.exp_pos _).le
        _ = C * Real.exp (-σ * d) := mul_comm _ _
    refine ⟨hK2_int, ?_⟩
    have hconst_int : IntegrableOn (fun d : ℝ => Real.exp (-σ * d) * (w ^ 2 / 2)) (Set.Ioi (0 : ℝ)) := by
      have h1 : IntegrableOn (fun d : ℝ => (w ^ 2 / 2) * Real.exp (-σ * d)) (Set.Ioi (0 : ℝ)) :=
        hexp_int.const_mul (w ^ 2 / 2)
      exact h1.congr_fun (fun d _ => mul_comm _ _) measurableSet_Ioi
    have hsum_eq : σ * Conjectures.Bsd.SeedTests.Window.lap K2 σ + w ^ 2 / 2 =
        σ * ∫ d in Set.Ioi (0 : ℝ), Real.exp (-σ * d) * (K2 d + w ^ 2 / 2) := by
      have hadd := integral_add hK2_int hconst_int
      have hconst_val : ∫ d in Set.Ioi (0 : ℝ), Real.exp (-σ * d) * (w ^ 2 / 2) =
          (w ^ 2 / 2) * σ⁻¹ := by
        rw [show (fun d : ℝ => Real.exp (-σ * d) * (w ^ 2 / 2)) =
            fun d : ℝ => (w ^ 2 / 2) * Real.exp (-σ * d) by ext d; ring,
          integral_const_mul, hexp_val]
      have hfun : (fun d : ℝ => Real.exp (-σ * d) * (K2 d + w ^ 2 / 2)) =
          fun d : ℝ => Real.exp (-σ * d) * K2 d + Real.exp (-σ * d) * (w ^ 2 / 2) := by
        ext d; ring
      rw [hfun, hadd, hconst_val]
      unfold Conjectures.Bsd.SeedTests.Window.lap
      field_simp [hσ.ne']
    rw [hsum_eq, abs_mul, abs_of_pos hσ]
    refine mul_le_mul_of_nonneg_left ?_ hσ.le
    have hnorm := norm_integral_le_integral_norm
      (f := fun d : ℝ => Real.exp (-σ * d) * (K2 d + w ^ 2 / 2))
      (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    rw [Real.norm_eq_abs] at hnorm
    have hint_prod : IntegrableOn (fun d : ℝ => ‖Real.exp (-σ * d) * (K2 d + w ^ 2 / 2)‖)
        (Set.Ioi (0 : ℝ)) := by
      have h := hK2_int.add hconst_int
      have h' : IntegrableOn (fun d : ℝ => Real.exp (-σ * d) * (K2 d + w ^ 2 / 2)) (Set.Ioi (0 : ℝ)) :=
        h.congr_fun (fun d _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
      exact h'.norm
    have hmono := setIntegral_mono_on hint_prod hint_centered.abs measurableSet_Ioi (fun d hd => by
      have hd0 : 0 < d := hd
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp1 : Real.exp (-σ * d) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hd0])
      calc Real.exp (-σ * d) * |K2 d + w ^ 2 / 2|
          ≤ 1 * |K2 d + w ^ 2 / 2| := mul_le_mul_of_nonneg_right hexp1 (abs_nonneg _)
        _ = |K2 d + w ^ 2 / 2| := one_mul _)
    exact hnorm.trans hmono
  refine ⟨⟨hE_eq, hE_bd⟩, ⟨hH_eq, hH_bd⟩, ⟨hK2_eq, hK2_bd⟩, ⟨hcont_K2, hpoly_K2, hint_centered⟩,
    ⟨hLap_part, ?_⟩⟩
  let I0 : ℝ := ∫ d in Set.Ioi (0 : ℝ), |K2 d + w ^ 2 / 2|
  have hlim0 : Tendsto (fun σ : ℝ => σ * I0) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    have h1 : Tendsto (fun σ : ℝ => σ) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using h1.mul_const I0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim0
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  rw [Real.norm_eq_abs,
    show σ * Conjectures.Bsd.SeedTests.Window.lap K2 σ - -(w ^ 2) / 2 =
      σ * Conjectures.Bsd.SeedTests.Window.lap K2 σ + w ^ 2 / 2 by ring]
  exact (hLap_part σ hσ).2
