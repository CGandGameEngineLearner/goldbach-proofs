import Conjectures.TriangleLogSaving.Dy18.Defs

/-!
Remove the average divisor mark against a uniform majorant. The relative
errors on smooth divisors survive summation and normalization without a
cardinality loss. The multiplier sets and AGood are those of
KcTargetThm12Existence.InteriorTypeDefs, based on zicanc, Apache-2.0.
-/

namespace TriangleDensity.Thin

open Finset Filter KcSieveInterior
open scoped Classical
noncomputable section
namespace RemovalProof

open Unmark

private def Uniform (N : ℕ) (w : ℕ → ℝ) (κ δ : ℝ) : Prop :=
  ∀ a : ℕ, Smooth N a → |avg N w (hit a) - κ * Unmark.density a| ≤ δ * Unmark.density a

private def Separated (N : ℕ) (e r : ℝ) : Prop :=
  ∀ a ∈ Aset e N bands, ∀ b ∈ Aset r N bands, a.Coprime b

private def PairTotal (N : ℕ) (e r : ℝ) : ℝ :=
  ∑ a ∈ Aset e N bands, ∑ b ∈ Aset r N bands, Unmark.density (Nat.lcm a b)

private def Family (k N : ℕ) : Prop :=
  (∀ i ∈ range k, AGood zeta (exponent i) N bands) ∧
    ∀ i ∈ range k, ∀ j ∈ range k, i ≠ j → Separated N (exponent i) (exponent j)

private theorem exponent_range (i : ℕ) : 0 < exponent i ∧ exponent i < 1 / 10 := by
  unfold exponent
  constructor
  · positivity
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) i]

private theorem exponent_injective : Function.Injective exponent := by
  intro i j h
  unfold exponent at h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have heq : (i : ℝ) = j := by linarith
  exact_mod_cast heq

private theorem eventually_range {k : ℕ} {P : ℕ → ℕ → Prop}
    (h : ∀ i, ∀ᶠ N : ℕ in atTop, P N i) :
    ∀ᶠ N : ℕ in atTop, ∀ i ∈ range k, P N i := by
  have hfin : ∀ᶠ N : ℕ in atTop, ∀ i : Fin k, P N i.val :=
    Filter.eventually_all.mpr fun i => h i.val
  exact hfin.mono fun _ hN i hi => hN ⟨i, mem_range.mp hi⟩

private theorem family_eventually (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, Dyadic N → Family k N := by
  have hg : ∀ᶠ N : ℕ in atTop, ∀ i ∈ range k, Dyadic N → AGood zeta (exponent i) N bands :=
    eventually_range fun i => mark_good _ (exponent_range i).1 (exponent_range i).2
  have hs : ∀ᶠ N : ℕ in atTop, ∀ i ∈ range k, ∀ j ∈ range k,
      i ≠ j → Separated N (exponent i) (exponent j) := by
    refine eventually_range fun i => eventually_range fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    · filter_upwards [different_marks (exponent_range i).1 (exponent_range i).2
        (exponent_range j).1 (exponent_range j).2 (fun h => hij (exponent_injective h))]
        with N h
      exact fun _ => h
  filter_upwards [hg, hs] with N hA hcop
  exact fun hN => ⟨fun i hi => hA i hi hN, hcop⟩

private theorem smooth_one {N : ℕ} (hN : Dyadic N) : Smooth N 1 := by
  refine ⟨le_rfl, Nat.coprime_one_left _, ?_, ?_⟩
  · rw [Nat.cast_one]
    exact Real.one_le_rpow hN.one_le (by norm_num)
  · simp

private theorem smooth_single {N a : ℕ} {e : ℝ} (hN : Dyadic N)
    (A : AGood zeta e N bands) (ha : a ∈ Aset e N bands) : Smooth N a := by
  refine ⟨Aset_pos ha, A.cop a ha, (A.small a ha).trans ?_, A.pf_hi a ha⟩
  exact Real.rpow_le_rpow_of_exponent_le hN.one_le (by norm_num)

private theorem smooth_lcm {N a b : ℕ} {e r : ℝ} (hN : Dyadic N)
    (A : AGood zeta e N bands) (R : AGood zeta r N bands)
    (ha : a ∈ Aset e N bands) (hb : b ∈ Aset r N bands) :
    Smooth N (Nat.lcm a b) := by
  have hdvd : Nat.lcm a b ∣ a * b :=
    Nat.lcm_dvd (Nat.dvd_mul_right a b) (Nat.dvd_mul_left b a)
  have hcop : (a * b).Coprime N :=
    Nat.coprime_mul_iff_left.mpr ⟨A.cop a ha, R.cop b hb⟩
  have ha0 : 0 < a := Aset_pos ha
  have hb0 : 0 < b := Aset_pos hb
  refine ⟨Nat.lcm_pos ha0 hb0, Nat.Coprime.of_dvd_left hdvd hcop, ?_, ?_⟩
  · calc
      _ ≤ ((a * b : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_of_dvd (Nat.mul_pos ha0 hb0) hdvd)
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 100) * (N : ℝ) ^ ((1 : ℝ) / 100) := by
        rw [Nat.cast_mul]
        exact mul_le_mul (A.small a ha) (R.small b hb) (Nat.cast_nonneg _) (by positivity)
      _ = _ := by
        rw [← Real.rpow_add hN.pos]
        norm_num
  · intro p hp
    obtain ⟨hpr, hpl, _⟩ := Nat.mem_primeFactors.mp hp
    rcases hpr.dvd_mul.mp (hpl.trans hdvd) with hpa | hpb
    · exact A.pf_hi a ha p (Nat.mem_primeFactors.mpr ⟨hpr, hpa, ha0.ne'⟩)
    · exact R.pf_hi b hb p (Nat.mem_primeFactors.mpr ⟨hpr, hpb, hb0.ne'⟩)

private theorem avg_sum {ι : Type*} (N : ℕ) (w : ℕ → ℝ) (s : Finset ι) (F : ι → ℕ → ℝ) :
    avg N w (fun n => ∑ i ∈ s, F i n) = ∑ i ∈ s, avg N w (F i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

private theorem avg_div (N : ℕ) (w f : ℕ → ℝ) (c : ℝ) :
    avg N w (fun n => f n / c) = avg N w f / c := by
  simp only [avg, mul_div_assoc, sum_div]

private theorem hit_product (a b n : ℕ) : hit a n * hit b n = hit (Nat.lcm a b) n := by
  have h : Nat.lcm a b ∣ n ↔ a ∣ n ∧ b ∣ n :=
    ⟨fun h => ⟨(Nat.dvd_lcm_left a b).trans h, (Nat.dvd_lcm_right a b).trans h⟩,
      fun h => Nat.lcm_dvd h.1 h.2⟩
  unfold hit
  by_cases ha : a ∣ n <;> by_cases hb : b ∣ n <;> simp [h, ha, hb]

private theorem avg_pair (N : ℕ) (w : ℕ → ℝ) (e r : ℝ) :
    avg N w (fun n => weight e N n * weight r N n) =
      (∑ a ∈ Aset e N bands, ∑ b ∈ Aset r N bands, avg N w (hit (Nat.lcm a b))) /
        (total e N * total r N) := by
  simp only [weight, div_mul_div_comm, avg_div, raw, sum_mul, mul_sum, hit_product, avg_sum]
  rw [sum_comm]

private theorem mass_upper {N : ℕ} {w : ℕ → ℝ} {κ δ : ℝ} (hN : Dyadic N)
    (H : Uniform N w κ δ) : avg N w (fun _ => 1) ≤ κ + δ := by
  have h := (abs_le.mp (H 1 (smooth_one hN))).2
  have hone : hit 1 = fun _ => 1 := by funext n; simp [hit]
  rw [hone, show Unmark.density 1 = 1 by simp [Unmark.density], mul_one, mul_one] at h
  linarith

private theorem single_lower {N : ℕ} {w : ℕ → ℝ} {κ δ e : ℝ} (hN : Dyadic N)
    (H : Uniform N w κ δ) (A : AGood zeta e N bands) : κ - δ ≤ avg N w (weight e N) := by
  change κ - δ ≤ avg N w (fun n => raw e N n / total e N)
  rw [avg_div, le_div_iff₀ (total_pos A)]
  unfold raw total
  rw [avg_sum, mul_sum]
  refine sum_le_sum fun a ha => ?_
  linarith only [(abs_le.mp (H a (smooth_single hN A ha))).1]

private theorem pair_upper {N : ℕ} {w : ℕ → ℝ} {κ δ e r : ℝ} (hN : Dyadic N)
    (H : Uniform N w κ δ) (A : AGood zeta e N bands) (R : AGood zeta r N bands) :
    avg N w (fun n => weight e N n * weight r N n) ≤
      (κ + δ) * PairTotal N e r / (total e N * total r N) := by
  rw [avg_pair]
  apply div_le_div_of_nonneg_right _ (mul_pos (total_pos A) (total_pos R)).le
  rw [PairTotal, mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [mul_sum]
  refine sum_le_sum fun b hb => ?_
  linarith only [(abs_le.mp (H _ (smooth_lcm hN A R ha hb))).2]

private theorem diagonal {N : ℕ} {w : ℕ → ℝ} {C B κ δ e : ℝ} (hN : Dyadic N)
    (H : Uniform N w κ δ) (A : AGood zeta e N bands)
    (hs : PairTotal N e e ≤ B) (hB : 0 < B) (hκ : 0 ≤ κ) (hC : κ ≤ C)
    (hd : 0 < δ) (hd' : δ ≤ 1) :
    avg N w (fun n => weight e N n * weight e N n) ≤ (C + 1) * B / (lower * lower) := by
  have hn := (mul_le_mul_of_nonneg_left hs (add_nonneg hκ hd.le)).trans
    (mul_le_mul_of_nonneg_right (add_le_add hC hd') hB.le)
  have hden := mul_le_mul (total_lower A) (total_lower A) lower_pos.le (total_pos A).le
  have hC0 := hκ.trans hC
  exact (pair_upper hN H A A).trans
    ((div_le_div_of_nonneg_right hn (mul_self_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (mul_pos lower_pos lower_pos) hden))

private theorem cross {N : ℕ} {w : ℕ → ℝ} {κ δ e r : ℝ} (hN : Dyadic N)
    (H : Uniform N w κ δ) (A : AGood zeta e N bands) (R : AGood zeta r N bands)
    (hs : Separated N e r) :
    avg N w (fun n => weight e N n * weight r N n) ≤ κ + δ := by
  have h := pair_upper hN H A R
  rw [PairTotal, factor_pair hs, mul_div_cancel_right₀ _ (mul_pos (total_pos A)
    (total_pos R)).ne'] at h
  exact h

/- Sum the off-diagonal bound over the entire square and pay for k diagonal terms. -/
private theorem average_lower {k N : ℕ} {w : ℕ → ℝ} {κ δ : ℝ} (hk : 0 < (k : ℝ))
    (h : ∀ i ∈ range k, κ - δ ≤ avg N w (weight (exponent i) N)) :
    κ - δ ≤ avg N w (averageMark k N) := by
  unfold averageMark
  rw [avg_div, le_div_iff₀ hk, avg_sum]
  have hs := sum_le_sum h
  rw [sum_const, card_range, nsmul_eq_mul, mul_comm] at hs
  exact hs

set_option maxHeartbeats 600000 in
private theorem average_square {k N : ℕ} {w : ℕ → ℝ} {D κ δ : ℝ} (hk : 0 < (k : ℝ))
    (hκ : 0 ≤ κ) (hd : 0 < δ)
    (hdiag : ∀ i ∈ range k,
      avg N w (fun n => weight (exponent i) N n * weight (exponent i) N n) ≤ D)
    (hcross : ∀ i ∈ range k, ∀ j ∈ range k, i ≠ j →
      avg N w (fun n => weight (exponent i) N n * weight (exponent j) N n) ≤ κ + δ) :
    avg N w (fun n => averageMark k N n * averageMark k N n) ≤ D / (k : ℝ) + (κ + δ) := by
  let W (i : ℕ) := weight (exponent i) N
  have hrow (i : ℕ) (hi : i ∈ range k) :
      (∑ j ∈ range k, avg N w (fun n => W i n * W j n)) ≤ D + (k : ℝ) * (κ + δ) := by
    calc
      _ ≤ ∑ j ∈ range k, ((if i = j then D else 0) + (κ + δ)) := by
        refine sum_le_sum fun j hj => ?_
        by_cases hij : i = j
        · subst j
          rw [ite_eq_left rfl]
          exact le_add_of_le_of_nonneg (hdiag i hi) (add_nonneg hκ hd.le)
        · rw [ite_eq_right hij, zero_add]
          exact hcross i hi j hj hij
      _ = _ := by
        rw [sum_add_distrib, sum_ite_eq (range k) i (fun _ => D), ite_eq_left hi,
          sum_const, card_range, nsmul_eq_mul]
  have hs : (∑ i ∈ range k, ∑ j ∈ range k, avg N w (fun n => W i n * W j n)) ≤
      (k : ℝ) * (D + (k : ℝ) * (κ + δ)) := by
    simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum hrow
  have hid : avg N w (fun n => averageMark k N n * averageMark k N n) =
      (∑ i ∈ range k, ∑ j ∈ range k, avg N w (fun n => W i n * W j n)) /
        ((k : ℝ) * (k : ℝ)) := by
    simp only [averageMark, W, div_mul_div_comm, avg_div, sum_mul, mul_sum, avg_sum]
    rw [sum_comm]
  rw [hid, div_le_iff₀ (mul_pos hk hk)]
  refine hs.trans_eq ?_
  field_simp

private theorem variance {k N : ℕ} {w : ℕ → ℝ} {D κ : ℝ}
    (hmass : avg N w (fun _ => 1) ≤ κ + 1 / (k : ℝ))
    (hfirst : κ - 1 / (k : ℝ) ≤ avg N w (averageMark k N))
    (hsecond : avg N w (fun n => averageMark k N n * averageMark k N n) ≤
      D / (k : ℝ) + (κ + 1 / (k : ℝ))) :
    avg N w (fun n => (averageMark k N n - 1) ^ 2) ≤ (D + 4) / (k : ℝ) := by
  have hid : avg N w (fun n => (averageMark k N n - 1) ^ 2) =
      avg N w (fun n => averageMark k N n * averageMark k N n) -
        avg N w (averageMark k N) - avg N w (averageMark k N) + avg N w (fun _ => 1) := by
    unfold avg
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun n _ => by ring
  rw [hid, add_div, show (4 : ℝ) / (k : ℝ) = 4 * (1 / (k : ℝ)) by ring]
  linarith only [hmass, hfirst, hsecond]

private theorem cauchy {N : ℕ} {w : ℕ → ℝ} (hw : ∀ n ∈ Icc 1 (N - 1), 0 ≤ w n)
    (f : ℕ → ℝ) :
    avg N w (fun n => |f n|) ^ 2 ≤
      avg N w (fun _ => 1) * avg N w (fun n => f n ^ 2) := by
  let a (n : ℕ) := Real.sqrt (w n)
  let b (n : ℕ) := a n * |f n|
  have ha (n : ℕ) (hn : n ∈ Icc 1 (N - 1)) : a n ^ 2 = w n := Real.sq_sqrt (hw n hn)
  have h0 : (∑ n ∈ Icc 1 (N - 1), a n * b n) = avg N w (fun n => |f n|) := by
    refine sum_congr rfl fun n hn => ?_
    rw [show b n = a n * |f n| from rfl, ← mul_assoc, ← sq, ha n hn]
  have h1 : (∑ n ∈ Icc 1 (N - 1), a n ^ 2) = avg N w (fun _ => 1) := by
    exact sum_congr rfl fun n hn => by rw [ha n hn, mul_one]
  have h2 : (∑ n ∈ Icc 1 (N - 1), b n ^ 2) = avg N w (fun n => f n ^ 2) := by
    refine sum_congr rfl fun n hn => ?_
    rw [show b n = a n * |f n| from rfl, mul_pow, ha n hn, sq_abs]
  rw [← h0, ← h1, ← h2]
  exact sum_mul_sq_le_sq_mul_sq _ a b

private theorem transfer {N d : ℕ} {w : ℕ → ℝ} {t : ℝ} (hN : Dyadic N) (hd : Far N d)
    (hdom : ∀ f : ℕ → ℝ, (∀ n, 0 ≤ f n) →
      (d : ℝ) * mean N (fun n => hit d n * f n) ≤ avg N w f)
    (f : ℕ → ℝ) (h : avg N w (fun n => |f n|) ≤ t) :
    |mean N (fun n => f n * hit d n)| ≤ t / (d : ℝ) := by
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd.1)
  rw [le_div_iff₀ hd0, mul_comm]
  refine le_trans ?_ ((hdom (fun n => |f n|) (fun _ => abs_nonneg _)).trans h)
  apply mul_le_mul_of_nonneg_left _ hd0.le
  apply abs_mean_le hN
  intro n _
  have hhit : 0 ≤ hit d n := by
    unfold hit
    split <;> norm_num
  rw [abs_mul, abs_of_nonneg hhit, mul_comm]

private def budget (C B : ℝ) : ℝ := (C + 1) * B / (lower * lower)

set_option maxHeartbeats 800000 in
private theorem fixed_scale {N d k : ℕ} {C B t : ℝ} (hN : Dyadic N) (hd : Far N d)
    (ht : 0 < t) (hC : 0 < C) (hB : 0 < B) (hk : 1 ≤ (k : ℝ))
    (hsize : (C + 1) * (budget C B + 4) ≤ t ^ 2 * (k : ℝ))
    (hsame : ∀ e : ℝ, AGood zeta e N bands → PairTotal N e e ≤ B)
    (F : Family k N) (hM : Majorant C (1 / (k : ℝ)) N d) :
    |mean N (fun n => (averageMark k N n - 1) * hit d n)| ≤ t / (d : ℝ) := by
  obtain ⟨κ, w, hκ, hκC, hw, hdom, H⟩ := hM
  change Uniform N w κ (1 / (k : ℝ)) at H
  have hk0 := zero_lt_one.trans_le hk
  have hδ : 0 < 1 / (k : ℝ) := by positivity
  have hδ' : 1 / (k : ℝ) ≤ 1 := (div_le_one hk0).mpr hk
  have hm := mass_upper hN H
  have hfirst := average_lower (κ := κ) (δ := 1 / (k : ℝ)) hk0
    (fun i hi => single_lower hN H (F.1 i hi))
  have hsecond := average_square (D := budget C B) hk0 hκ hδ
    (fun i hi => diagonal hN H (F.1 i hi) (hsame _ (F.1 i hi)) hB hκ hκC hδ hδ')
    (fun i hi j hj hij => cross hN H (F.1 i hi) (F.1 j hj) (F.2 i hi j hj hij))
  have hv := variance hm hfirst hsecond
  let f (n : ℕ) := averageMark k N n - 1
  apply transfer hN hd hdom f
  apply le_of_sq_le_sq _ ht.le
  refine (cauchy hw f).trans ?_
  have hpos : 0 ≤ avg N w (fun n => f n ^ 2) :=
    sum_nonneg fun n hn => mul_nonneg (hw n hn) (sq_nonneg _)
  calc
    _ ≤ (C + 1) * ((budget C B + 4) / (k : ℝ)) :=
      mul_le_mul (hm.trans (add_le_add hκC hδ')) hv hpos (by positivity)
    _ ≤ _ := by rw [← mul_div_assoc, div_le_iff₀ hk0]; exact hsize

end RemovalProof

open RemovalProof in
theorem removal (h : MajorantInput) : Removal := by
  obtain ⟨C, hC, hM⟩ := h
  obtain ⟨B, hB, hs⟩ := same_pair_bound
  intro t ht
  have hbudget : 0 < budget C B := by
    have hl := Unmark.lower_pos
    unfold budget
    positivity
  obtain ⟨k, hk⟩ := exists_nat_gt ((C + 1) * (budget C B + 4) / t ^ 2)
  have hk0 : 0 < (k : ℝ) := lt_trans (by positivity) hk
  have hk1 : 1 ≤ k := show 0 < k by exact_mod_cast hk0
  have hsize : (C + 1) * (budget C B + 4) ≤ t ^ 2 * (k : ℝ) :=
    ((div_lt_iff₀ (sq_pos_of_pos ht)).mp hk).le.trans_eq (mul_comm _ _)
  refine ⟨k, hk1, ?_⟩
  filter_upwards [family_eventually k, hM (1 / (k : ℝ)) (by positivity)] with N hF hmaj
  intro hN d hd
  exact fixed_scale hN hd ht hC hB (by exact_mod_cast hk1) hsize
    (fun e => hs e N hN.log_pos) (hF hN) (hmaj hN d hd)

end
end TriangleDensity.Thin
