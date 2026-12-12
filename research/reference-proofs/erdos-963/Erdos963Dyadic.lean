import Erdos963NearLog

/-! The exact two-part Erdős 963 statement reduces to sets of dyadic cardinality.
The elementary upper estimate uses consecutive nonnegative integers.
The lower estimate is the near-logarithmic theorem of Plasma AI.
Project contribution by Hachiwii with Codex. -/

open Filter
open scoped BigOperators Topology Classical
noncomputable section

namespace Erdos963Dyadic

def Dissociated (S : Finset ℝ) : Prop :=
  ∀ A ⊆ S, ∀ B ⊆ S, A.sum id = B.sum id → A = B

def dimension (S : Finset ℝ) : ℕ :=
  (S.powerset.filter Dissociated).sup Finset.card

def minimum (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset ℝ, S.card = n ∧ dimension S = k}

def DyadicBound : Prop :=
  ∀ k (S : Finset ℝ), S.card = 2 ^ k → k ≤ dimension S

theorem dimension_mono {S T : Finset ℝ} (h : S ⊆ T) : dimension S ≤ dimension T := by
  unfold dimension
  apply Finset.sup_le
  intro A hA
  obtain ⟨hAS, hD⟩ := Finset.mem_filter.1 hA
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ((Finset.mem_powerset.1 hAS).trans h), hD⟩)

def initialSegment (n : ℕ) : Finset ℝ :=
  (Finset.range n).image (fun i : ℕ => (i : ℝ))

private theorem card_interval (n : ℕ) : (initialSegment n).card = n := by
  rw [initialSegment, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]

private theorem minimum_le (S : Finset ℝ) : minimum S.card ≤ dimension S :=
  Nat.sInf_le ⟨S, rfl, rfl⟩

theorem minimizes (n : ℕ) : ∃ S : Finset ℝ, S.card = n ∧ dimension S = minimum n :=
  Nat.sInf_mem (s := {k : ℕ | ∃ S : Finset ℝ, S.card = n ∧ dimension S = k})
    ⟨_, initialSegment n, card_interval n, rfl⟩

theorem sharp_iff_dyadic :
    (∀ n : ℕ, 1 ≤ n → Nat.log 2 n ≤ minimum n) ↔ DyadicBound := by
  constructor
  · intro h k S hS
    have bound := (h (2 ^ k) (Nat.one_le_two_pow)).trans (hS ▸ minimum_le S)
    simpa only [Nat.log_pow (by decide : 1 < 2)] using bound
  · intro h n hn
    obtain ⟨S, hS, hmin⟩ := minimizes n
    have hsize : 2 ^ Nat.log 2 n ≤ S.card := hS ▸ Nat.pow_log_le_self 2 (by omega)
    obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hsize
    exact hmin ▸ (h _ T hT).trans (dimension_mono hTS)

private theorem attained (S : Finset ℝ) :
    ∃ B ⊆ S, Dissociated B ∧ dimension S = B.card := by
  have he : Dissociated ∅ := by
    intro A hA B hB _
    simpa using (Finset.subset_empty.mp hA).trans (Finset.subset_empty.mp hB).symm
  have hne : (S.powerset.filter Dissociated).Nonempty :=
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.empty_subset _), he⟩⟩
  obtain ⟨B, hB, heq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  obtain ⟨hBS, hD⟩ := Finset.mem_filter.1 hB
  exact ⟨B, Finset.mem_powerset.1 hBS, hD, heq⟩

private theorem interval_count {n : ℕ} {B : Finset ℝ} (hB : B ⊆ initialSegment n)
    (hD : Dissociated B) : 2 ^ B.card ≤ B.card * n + 1 := by
  let total (A : Finset ℝ) : ℕ := ∑ x ∈ A, ⌊x⌋₊
  have hpoint {x : ℝ} (hx : x ∈ initialSegment n) : (⌊x⌋₊ : ℝ) = x ∧ ⌊x⌋₊ ≤ n := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    simpa using (Finset.mem_range.mp hj).le
  have htotal {A : Finset ℝ} (hA : A ⊆ B) : (total A : ℝ) = A.sum id := by
    simpa [total, Nat.cast_sum] using
      (Finset.sum_congr (s₁ := A) rfl (fun x hx => (hpoint (hB (hA hx))).1))
  have hc : B.powerset.card ≤ (Finset.range (B.card * n + 1)).card := by
    apply Finset.card_le_card_of_injOn total
    · intro A hA
      have hAB := Finset.mem_powerset.1 hA
      apply Finset.mem_range.2
      apply Nat.lt_succ_of_le
      calc total A ≤ ∑ _x ∈ A, n := Finset.sum_le_sum fun x hx => (hpoint (hB (hAB hx))).2
           _ = A.card * n := by simp
           _ ≤ B.card * n := Nat.mul_le_mul_right _ (Finset.card_le_card hAB)
    · intro A hA A' hA' heq
      have hAB := Finset.mem_powerset.1 hA
      have hA'B := Finset.mem_powerset.1 hA'
      apply hD A hAB A' hA'B
      rw [← htotal hAB, ← htotal hA'B, heq]
  simpa using hc

private theorem two_pow_logb (k : ℕ) : Real.logb 2 ((2 : ℝ) ^ k) = k := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- An explicit upper estimate for both the minimum and its consecutive-integer witness. -/
theorem interval_upper (n : ℕ) (hn : 2 ≤ n) :
    (dimension (initialSegment n) : ℝ) ≤ Real.logb 2 n + 2 + Real.logb 2 (Real.logb 2 n) := by
  obtain ⟨B, hB, hD, hk⟩ := attained (initialSegment n)
  rw [hk]
  have hkn : B.card ≤ n := card_interval n ▸ Finset.card_le_card hB
  have hc : (2 : ℝ) ^ B.card ≤ (B.card : ℝ) * n + 1 := by
    exact_mod_cast interval_count hB hD
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hkn' : (B.card : ℝ) ≤ n := by exact_mod_cast hkn
  have htwo : (1 : ℝ) < 2 := by norm_num
  have hnpos : 0 < (n : ℝ) := by linarith
  have ht : 1 ≤ Real.logb 2 (n : ℝ) := by
    simpa [Real.logb_self_eq_one htwo] using Real.logb_le_logb_of_le htwo (by norm_num) hn'
  have coarse : (2 : ℝ) ^ B.card ≤ 2 * (n : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hkn' hnpos.le, sq_nonneg ((n : ℝ) - 1)]
  have hc' := Real.logb_le_logb_of_le htwo (by positivity) coarse
  rw [two_pow_logb, Real.logb_mul (by norm_num) (by positivity),
    Real.logb_pow, Real.logb_self_eq_one htwo] at hc'
  have fine : (2 : ℝ) ^ B.card ≤ (2 ^ 2 * Real.logb 2 (n : ℝ)) * n := by
    push_cast at hc'
    nlinarith [mul_le_mul_of_nonneg_right hc' hnpos.le,
      mul_le_mul_of_nonneg_right ht hnpos.le]
  have hf := Real.logb_le_logb_of_le htwo (by positivity) fine
  have htp : 0 < Real.logb 2 (n : ℝ) := by linarith
  rw [two_pow_logb, Real.logb_mul (by positivity) hnpos.ne',
    Real.logb_mul (by norm_num) htp.ne', two_pow_logb] at hf
  push_cast at hf
  linarith


private theorem logarithmic_error :
    Tendsto (fun t : ℝ => Real.logb 2 t / t) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  simpa only [Real.logb, div_right_comm, zero_div] using h.div_const (Real.log 2)

private theorem nat_floor_error (n : ℕ) (hn : 1 ≤ n) :
    Real.logb 2 n ≤ (Nat.log 2 n : ℝ) + 1 := by
  have hx : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hnpos hx
  rw [two_pow_logb] at h
  exact_mod_cast h.le

theorem limit_of_lower (h : ∀ n : ℕ, 2 ≤ n →
    Real.logb 2 n - 1 - Real.logb 2 (Real.logb 2 n) ≤ minimum n) :
    Tendsto (fun n : ℕ => (minimum n : ℝ) / Real.logb 2 n) atTop (𝓝 1) := by
  let t : ℕ → ℝ := fun n => Real.logb 2 n
  have ht : Tendsto t atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n => (t n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ht
  have hl : Tendsto (fun n => 1 - (t n)⁻¹ - Real.logb 2 (t n) / t n) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hi).sub (logarithmic_error.comp ht)
  have hu : Tendsto (fun n => 1 + 2 * (t n)⁻¹ + Real.logb 2 (t n) / t n) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add (hi.const_mul 2)).add
      (logarithmic_error.comp ht)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have htpos : 0 < t n := Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))
    apply (le_div_iff₀ htpos).2
    rw [sub_mul, sub_mul, one_mul, inv_mul_cancel₀ htpos.ne', div_mul_cancel₀ _ htpos.ne']
    exact h n hn
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have htpos : 0 < t n := Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))
    have hmin : minimum n ≤ dimension (initialSegment n) := by
      simpa only [card_interval] using minimum_le (initialSegment n)
    have bound : (minimum n : ℝ) ≤ t n + 2 + Real.logb 2 (t n) :=
      (Nat.cast_le.2 hmin).trans (interval_upper n hn)
    apply (div_le_iff₀ htpos).2
    rwa [add_mul, add_mul, one_mul, mul_assoc, inv_mul_cancel₀ htpos.ne', mul_one,
      div_mul_cancel₀ _ htpos.ne']

theorem limit_of_sharp (h : ∀ n : ℕ, 1 ≤ n → Nat.log 2 n ≤ minimum n) :
    Tendsto (fun n : ℕ => (minimum n : ℝ) / Real.logb 2 n) atTop (𝓝 1) := by
  apply limit_of_lower
  intro n hn
  have hsharp : (Nat.log 2 n : ℝ) ≤ minimum n := by exact_mod_cast h n (by omega)
  have ht : 1 ≤ Real.logb 2 (n : ℝ) := by
    have htwo : (1 : ℝ) < 2 := by norm_num
    simpa [Real.logb_self_eq_one htwo] using Real.logb_le_logb_of_le htwo
      (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ n by exact_mod_cast hn)
  linarith [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) ht, nat_floor_error n (by omega)]

/-- The left side is the statement returned by the project for L-erdos-p963. -/
theorem frozen_iff_dyadic :
(
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
open scoped Topology in
let diss (S : Finset ℝ) := ∀ A ⊆ S, ∀ B ⊆ S, A.sum id = B.sum id → A = B;
let f (n : ℕ) := sInf {k : ℕ | ∃ S : Finset ℝ, S.card = n ∧ (S.powerset.filter diss).sup Finset.card = k};
(Tendsto (fun n : ℕ => (f n : ℝ)/Real.logb 2 n) atTop (𝓝 1)) ∧
  ∀ n : ℕ, 1 ≤ n → Nat.log 2 n ≤ f n
) ↔ DyadicBound := by
  change (_ ∧ ∀ n : ℕ, 1 ≤ n → Nat.log 2 n ≤ minimum n) ↔ _
  constructor
  · exact fun hf => sharp_iff_dyadic.mp hf.2
  · intro hd
    have h := sharp_iff_dyadic.mpr hd
    exact ⟨limit_of_sharp h, h⟩


theorem near_log_lower (n : ℕ) (hn : 1 ≤ n) :
    Real.logb 2 n - Real.logb 2 (Real.logb 2 n + 1) ≤ minimum n := by
  obtain ⟨S, hcard, hmin⟩ := minimizes n
  obtain ⟨B, hBS, hd, hlarge⟩ := Erdos.Problem963.exists_real_dissociated_large S
    (Finset.card_pos.mp (hcard ▸ hn))
  have hD : Dissociated B := fun A hA C hC heq => hd hA hC heq
  have hdim : B.card ≤ dimension S := Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBS, hD⟩)
  rw [hcard] at hlarge
  exact hlarge.trans (Nat.cast_le.mpr (hmin ▸ hdim))

/-- The exact first conjunct of the Erdős 963 task, with no local assumptions. -/
theorem first_conjunct :
    Tendsto (fun n : ℕ => (minimum n : ℝ) / Real.logb 2 n) atTop (𝓝 1) := by
  apply limit_of_lower
  intro n hn
  let t := Real.logb 2 (n : ℝ)
  have htwo : (1 : ℝ) < 2 := by norm_num
  have ht : 1 ≤ t := by
    simpa [t, Real.logb_self_eq_one htwo] using Real.logb_le_logb_of_le htwo
      (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ n by exact_mod_cast hn)
  have htp : 0 < t := by linarith
  have hlog := Real.logb_le_logb_of_le htwo (by linarith : 0 < t + 1)
    (by linarith : t + 1 ≤ 2 * t)
  rw [Real.logb_mul (by norm_num) htp.ne', Real.logb_self_eq_one htwo] at hlog
  have hlow : t - Real.logb 2 (t + 1) ≤ minimum n := near_log_lower n (by omega)
  change t - 1 - Real.logb 2 t ≤ _
  linarith

end Erdos963Dyadic
