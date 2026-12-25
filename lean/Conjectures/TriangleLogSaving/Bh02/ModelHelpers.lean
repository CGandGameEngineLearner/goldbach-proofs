import Conjectures.TriangleLogSaving.Bh02.ModelCount

noncomputable section
namespace Bh02Proof
open Complex Filter Topology MeasureTheory Set Finset

lemma smooth_e0_def_sum {β : ℝ} {n : ℕ} (hn : n ≠ 0) :
    let e0 : ℕ → ℝ := fun m => if m ≠ 0 ∧ ∀ p ∈ m.primeFactors, p < P0 then (m : ℝ) ^ (β - 1) else 0
    fModel β n = ∑ d ∈ n.divisors, f0 β d * e0 (n / d) := by
  intro e0
  have he_mult : ∀ a b : ℕ, Nat.Coprime a b → a ≠ 0 → b ≠ 0 → e0 (a * b) = e0 a * e0 b := by
    intro a b _ ha hb; dsimp only [e0]
    rw [Nat.primeFactors_mul ha hb]
    by_cases h1 : ∀ p ∈ a.primeFactors, p < P0 <;>
    by_cases h2 : ∀ p ∈ b.primeFactors, p < P0
    · have h12 : ∀ p ∈ a.primeFactors ∪ b.primeFactors, p < P0 := fun p hp =>
        (Finset.mem_union.mp hp).elim (h1 p) (h2 p)
      rw [ite_eq_left ⟨Nat.mul_ne_zero ha hb, h12⟩, ite_eq_left ⟨ha, h1⟩, ite_eq_left ⟨hb, h2⟩,
        Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    · have h12 : ¬ (a * b ≠ 0 ∧ ∀ p ∈ a.primeFactors ∪ b.primeFactors, p < P0) := fun h =>
        h2 fun p hp => h.2 p (Finset.mem_union_right _ hp)
      rw [ite_eq_right h12, ite_eq_left ⟨ha, h1⟩, ite_eq_right (fun h => h2 h.2), mul_zero]
    · have h12 : ¬ (a * b ≠ 0 ∧ ∀ p ∈ a.primeFactors ∪ b.primeFactors, p < P0) := fun h =>
        h1 fun p hp => h.2 p (Finset.mem_union_left _ hp)
      rw [ite_eq_right h12, ite_eq_right (fun h => h1 h.2), zero_mul]
    · have h12 : ¬ (a * b ≠ 0 ∧ ∀ p ∈ a.primeFactors ∪ b.primeFactors, p < P0) := fun h =>
        h1 fun p hp => h.2 p (Finset.mem_union_left _ hp)
      rw [ite_eq_right h12, ite_eq_right (fun h => h1 h.2), zero_mul]
  have hf0_mult : ∀ a b : ℕ, Nat.Coprime a b → a ≠ 0 → b ≠ 0 → f0 β (a * b) = f0 β a * f0 β b := by
    intro a b hco ha hb; unfold f0
    rw [ite_eq_right (Nat.mul_ne_zero ha hb), ite_eq_right ha, ite_eq_right hb,
      Nat.primeFactors_mul ha hb, Finset.prod_union hco.disjoint_primeFactors]
  have hfm_mult : ∀ a b : ℕ, Nat.Coprime a b → a ≠ 0 → b ≠ 0 →
      fModel β (a * b) = fModel β a * fModel β b := by
    intro a b hco ha hb; unfold fModel
    rw [ite_eq_right (Nat.mul_ne_zero ha hb), ite_eq_right ha, ite_eq_right hb,
      Nat.primeFactors_mul ha hb, Finset.prod_union hco.disjoint_primeFactors]
  have hconv_mult : ∀ a b : ℕ, Nat.Coprime a b → a ≠ 0 → b ≠ 0 →
      (∑ d ∈ (a * b).divisors, f0 β d * e0 (a * b / d)) =
      (∑ d ∈ a.divisors, f0 β d * e0 (a / d)) *
      (∑ d ∈ b.divisors, f0 β d * e0 (b / d)) := by
    intro a b hco ha hb
    have hdiv_eq : (a * b).divisors =
        (a.divisors ×ˢ b.divisors).image (fun x : ℕ × ℕ => x.1 * x.2) := by
      ext d; simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨hd, _⟩
        exact ⟨Nat.gcd d a, Nat.gcd d b,
          ⟨⟨Nat.gcd_dvd_right d a, ha⟩, ⟨Nat.gcd_dvd_right d b, hb⟩⟩,
          (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hco).mpr hd⟩
      · rintro ⟨d1, d2, ⟨⟨hd1, _⟩, ⟨hd2, _⟩⟩, rfl⟩
        exact ⟨mul_dvd_mul hd1 hd2, Nat.mul_ne_zero ha hb⟩
    have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) ((a.divisors ×ˢ b.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨d1, d2⟩ h1 ⟨e1, e2⟩ h2 heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at h1 h2
      have hd1 : d1 ∣ a := h1.1.1
      have hd2 : d2 ∣ b := h1.2.1
      have he1 : e1 ∣ a := h2.1.1
      have he2 : e2 ∣ b := h2.2.1
      have h1e : d1 = e1 := Nat.dvd_antisymm
        ((hco.coprime_dvd_left hd1 |>.coprime_dvd_right he2).dvd_of_dvd_mul_right ⟨d2, heq.symm⟩)
        ((hco.coprime_dvd_left he1 |>.coprime_dvd_right hd2).dvd_of_dvd_mul_right ⟨e2, heq⟩)
      exact Prod.ext h1e (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos hd1 (Nat.pos_of_ne_zero ha)) (h1e ▸ heq))
    rw [hdiv_eq, Finset.sum_image hinj, Finset.sum_product, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun d1 hd1 => Finset.sum_congr rfl fun d2 hd2 => ?_
    have hd1a : d1 ∣ a := (Nat.mem_divisors.mp hd1).1
    have hd2b : d2 ∣ b := (Nat.mem_divisors.mp hd2).1
    have hd10 : d1 ≠ 0 := by rintro rfl; exact ha (zero_dvd_iff.mp hd1a)
    have hd20 : d2 ≠ 0 := by rintro rfl; exact hb (zero_dvd_iff.mp hd2b)
    have hq1 : a / d1 ≠ 0 := fun h => ha (by have := Nat.mul_div_cancel' hd1a; rw [h, mul_zero] at this; exact this.symm)
    have hq2 : b / d2 ≠ 0 := fun h => hb (by have := Nat.mul_div_cancel' hd2b; rw [h, mul_zero] at this; exact this.symm)
    have hdm : a * b / (d1 * d2) = (a / d1) * (b / d2) := by
      obtain ⟨c1, hc1⟩ := hd1a; obtain ⟨c2, hc2⟩ := hd2b
      rw [hc1, hc2, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd10),
        Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd20),
        show d1 * c1 * (d2 * c2) = (d1 * d2) * (c1 * c2) by ring,
        Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.pos_of_ne_zero hd10) (Nat.pos_of_ne_zero hd20))]
    rw [hdm, hf0_mult d1 d2 ((hco.coprime_dvd_left hd1a).coprime_dvd_right hd2b) hd10 hd20,
      he_mult (a / d1) (b / d2)
        ((hco.coprime_dvd_left (Nat.div_dvd_of_dvd hd1a)).coprime_dvd_right (Nat.div_dvd_of_dvd hd2b)) hq1 hq2]
    ring
  have hpp : ∀ p k : ℕ, p.Prime →
      fModel β (p ^ k) = ∑ d ∈ (p ^ k).divisors, f0 β d * e0 (p ^ k / d) := by
    intro p k hp
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    cases k with
    | zero => simp [fModel, f0, e0]
    | succ k =>
      have hpf : ∀ m : ℕ, m ≠ 0 → (p ^ m).primeFactors = {p} := fun m hm =>
        Nat.primeFactors_prime_pow hm hp
      rw [Finset.sum_range_succ', pow_zero, Nat.div_one, show f0 β 1 = 1 by simp [f0], one_mul]
      by_cases hP : p < P0
      · have hlhs : fModel β (p ^ (k + 1)) = 1 := by
          unfold fModel; rw [ite_eq_right (pow_ne_zero _ hp.ne_zero), hpf _ (Nat.succ_ne_zero k)]
          simp [not_le.mpr hP]
        rw [hlhs]
        set q : ℝ := (p : ℝ) ^ (β - 1)
        have hgeom : ∀ m : ℕ, (∑ j ∈ Finset.range m, (1 - q) * q ^ (m - j - 1)) = 1 - q ^ m := by
          intro m; induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ']
            have hlast : (1 - q) * q ^ (m + 1 - 0 - 1) = q ^ m - q ^ (m + 1) := by
              simp only [Nat.sub_zero, Nat.add_sub_cancel]; ring
            have hshift : (∑ j ∈ Finset.range m, (1 - q) * q ^ (m + 1 - (j + 1) - 1)) =
                ∑ j ∈ Finset.range m, (1 - q) * q ^ (m - j - 1) :=
              Finset.sum_congr rfl fun j _ => by congr 2; omega
            rw [hlast, hshift, ih]; ring
        have hterm : ∀ j ∈ Finset.range (k + 1),
            f0 β (p ^ (j + 1)) * e0 (p ^ (k + 1) / p ^ (j + 1)) =
            if j = k then 1 - q else (1 - q) * q ^ (k - j) := by
          intro j hj
          have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
          have hf_v : f0 β (p ^ (j + 1)) = 1 - q := by
            unfold f0; rw [ite_eq_right (pow_ne_zero _ hp.ne_zero), hpf _ (Nat.succ_ne_zero j)]
            simp [q]
          rw [hf_v, Nat.pow_div (by omega : j + 1 ≤ k + 1) hp.pos]
          by_cases hje : j = k
          · subst hje; simp [e0]
          · simp only [ite_eq_right hje]
            dsimp only [e0]
            have hpos : k + 1 - (j + 1) ≠ 0 := by omega
            rw [ite_eq_left ⟨pow_ne_zero _ hp.ne_zero, by rw [hpf _ hpos]; simp [hP]⟩,
              Nat.cast_pow, ← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul (Nat.cast_nonneg p),
              show ((k + 1 - (j + 1) : ℕ) : ℝ) * (β - 1) = (β - 1) * ((k - j : ℕ) : ℝ) by
                rw [show k + 1 - (j + 1) = k - j by omega]; ring,
              Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
        rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ, ite_eq_left rfl]
        have he_top : e0 (p ^ (k + 1)) = q ^ (k + 1) := by
          dsimp only [e0]
          rw [ite_eq_left ⟨pow_ne_zero _ hp.ne_zero, by rw [hpf _ (Nat.succ_ne_zero k)]; simp [hP]⟩,
            Nat.cast_pow, ← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul (Nat.cast_nonneg p),
            mul_comm, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
        have hshift : (∑ j ∈ Finset.range k, (if j = k then 1 - q else (1 - q) * q ^ (k - j))) =
            ∑ j ∈ Finset.range k, (1 - q) * q ^ (k - j) :=
          Finset.sum_congr rfl fun j hj => ite_eq_right (ne_of_lt (Finset.mem_range.mp hj))
        have hsum_q : (∑ j ∈ Finset.range k, (1 - q) * q ^ (k - j)) = q * (1 - q ^ k) := by
          rw [← hgeom k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hlt : j < k := Finset.mem_range.mp hj
          rw [show k - j = (k - j - 1) + 1 by omega, pow_succ]
          rw [show (k - j - 1) + 1 - 1 = k - j - 1 by omega]; ring
        rw [he_top, hshift, hsum_q]; ring
      · push Not at hP
        have hlhs : fModel β (p ^ (k + 1)) = 1 - (p : ℝ) ^ (β - 1) := by
          unfold fModel; rw [ite_eq_right (pow_ne_zero _ hp.ne_zero), hpf _ (Nat.succ_ne_zero k)]
          simp [hP, qProb, hp]
        rw [hlhs]
        have he0 : ∀ m : ℕ, m ≠ 0 → e0 (p ^ m) = 0 := fun m hm => by
          dsimp only [e0]
          exact ite_eq_right fun h => not_lt.mpr hP (h.2 p (by rw [hpf _ hm]; simp))
        rw [he0 (k + 1) (Nat.succ_ne_zero k), add_zero, Finset.sum_range_succ]
        have hzeros : ∑ j ∈ Finset.range k, f0 β (p ^ (j + 1)) * e0 (p ^ (k + 1) / p ^ (j + 1)) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hlt : j < k := Finset.mem_range.mp hj
          rw [Nat.pow_div (by omega : j + 1 ≤ k + 1) hp.pos, he0 _ (by omega), mul_zero]
        rw [hzeros, zero_add, Nat.div_self (pow_pos hp.pos _), show e0 1 = 1 by simp [e0], mul_one]
        unfold f0; rw [ite_eq_right (pow_ne_zero _ hp.ne_zero), hpf _ (Nat.succ_ne_zero k),
          Finset.prod_singleton]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hn) with h1 | hgt
    · rw [← h1]; simp [fModel, f0, e0]
    · set p := n.minFac
      set e := n.factorization p
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have he : 1 ≤ e := Nat.pos_of_ne_zero
        (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸
          Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd n, hn⟩))
      set a := p ^ e; set b := n / a
      have hadvd : a ∣ n := Nat.ordProj_dvd n p
      have hmul : a * b = n := Nat.mul_div_cancel' hadvd
      have ha0 : a ≠ 0 := pow_ne_zero _ hp.ne_zero
      have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hmul; exact hn hmul.symm
      have hco : Nat.Coprime a b := (hp.coprime_iff_not_dvd.mpr fun hpb => by
        have := (hp.pow_dvd_iff_le_factorization hn).mp
          (by rw [pow_succ, ← hmul]; exact mul_dvd_mul_left a hpb)
        omega).pow_left e
      have ha_ge : 2 ≤ a := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
      have hb_lt : b < n := by
        calc b = 1 * b := (one_mul b).symm
          _ < a * b := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pos_of_ne_zero hb0)
          _ = n := hmul
      rw [← hmul, hfm_mult a b hco ha0 hb0, hconv_mult a b hco ha0 hb0,
        hpp p e hp, ih b hb_lt hb0]

lemma tsum_succ_rpow_neg_three_halves_le :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 3 := by
  have hstep : ∀ n : ℕ, 1 ≤ n →
      ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        2 * ((n : ℝ) ^ (-(1 / 2 : ℝ)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hF : ∀ t ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
        HasDerivAt (fun x : ℝ => -2 * x ^ (-(1 / 2 : ℝ))) (t ^ (-(3 / 2 : ℝ))) t := by
      intro t ht
      rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ n)] at ht
      have ht0 : 0 < t := lt_of_lt_of_le hn0 ht.1
      refine ((Real.hasDerivAt_rpow_const (Or.inl ht0.ne')).const_mul (-2)).congr_deriv ?_
      rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring
    have hc : ContinuousOn (fun t : ℝ => t ^ (-(3 / 2 : ℝ))) (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
      intro t ht
      rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ n)] at ht
      exact (Real.continuousAt_rpow_const t _ (Or.inl (lt_of_lt_of_le hn0 ht.1).ne')).continuousWithinAt
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hc.intervalIntegrable
    have hmono : (∫ _t in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ≤
        ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (-(3 / 2 : ℝ)) := by
      refine intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ n)
        intervalIntegrable_const hc.intervalIntegrable fun t ht => ?_
      exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hn0 ht.1) ht.2 (by norm_num)
    rw [intervalIntegral.integral_const, smul_eq_mul, Nat.cast_succ, add_sub_cancel_left, one_mul] at hmono
    simp only [Nat.cast_add, Nat.cast_one] at hint hmono ⊢
    linarith
  have hpart : ∀ K : ℕ, (∑ n ∈ Finset.range (K + 1), ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 3 := by
    intro K
    rw [Finset.sum_range_succ']
    have h0 : ((0 + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) = 1 := by simp
    rw [h0]
    have htele : ∀ m : ℕ,
        (∑ n ∈ Finset.range m, ((n + 1 + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ≤
          2 * (1 - ((m + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have hs := hstep (m + 1) (Nat.succ_pos m)
        linarith
    have hpos : 0 ≤ ((K + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    linarith [htele K]
  have hsr : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))
  exact le_of_tendsto (hsr.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    (Eventually.of_forall hpart)

lemma sum_Icc_rpow_sub_one_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {D : ℕ} (hD : 1 ≤ D) :
    (∑ d ∈ Finset.Icc 1 D, (d : ℝ) ^ (β - 1)) ≤ (1 + 1 / β) * (D : ℝ) ^ β := by
  have hstep : ∀ d : ℕ, 1 ≤ d →
      ((d + 1 : ℕ) : ℝ) ^ (β - 1) ≤
        (((d + 1 : ℕ) : ℝ) ^ β - (d : ℝ) ^ β) / β := by
    intro d hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have hF : ∀ t ∈ Set.uIcc (d : ℝ) ((d + 1 : ℕ) : ℝ),
        HasDerivAt (fun x : ℝ => x ^ β / β) (t ^ (β - 1)) t := by
      intro t ht
      rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ d)] at ht
      have ht0 : 0 < t := lt_of_lt_of_le hd0 ht.1
      refine ((Real.hasDerivAt_rpow_const (Or.inl ht0.ne')).div_const β).congr_deriv ?_
      field_simp [hβ0.ne']
    have hc : ContinuousOn (fun t : ℝ => t ^ (β - 1)) (Set.uIcc (d : ℝ) ((d + 1 : ℕ) : ℝ)) := by
      intro t ht
      rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ d)] at ht
      exact (Real.continuousAt_rpow_const t _ (Or.inl (lt_of_lt_of_le hd0 ht.1).ne')).continuousWithinAt
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hc.intervalIntegrable
    have hmono : (∫ _t in (d : ℝ)..((d + 1 : ℕ) : ℝ), ((d + 1 : ℕ) : ℝ) ^ (β - 1)) ≤
        ∫ t in (d : ℝ)..((d + 1 : ℕ) : ℝ), t ^ (β - 1) := by
      refine intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ d)
        intervalIntegrable_const hc.intervalIntegrable fun t ht => ?_
      exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hd0 ht.1) ht.2 (by linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul, Nat.cast_succ, add_sub_cancel_left, one_mul] at hmono
    simp only [Nat.cast_add, Nat.cast_one] at hint hmono ⊢
    rw [← sub_div] at hint
    linarith
  have htele : ∀ m : ℕ, (∑ d ∈ Finset.Icc 1 (m + 1), (d : ℝ) ^ (β - 1)) ≤
      1 + (((m + 1 : ℕ) : ℝ) ^ β - 1) / β := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [show Finset.Icc 1 (m + 1 + 1) = insert (m + 1 + 1) (Finset.Icc 1 (m + 1)) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hs := hstep (m + 1) (Nat.succ_pos m)
      have heq : 1 + (((m + 1 : ℕ) : ℝ) ^ β - 1) / β +
          (((m + 1 + 1 : ℕ) : ℝ) ^ β - ((m + 1 : ℕ) : ℝ) ^ β) / β =
          1 + (((m + 1 + 1 : ℕ) : ℝ) ^ β - 1) / β := by field_simp [hβ0.ne']; ring
      linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
  have h1le : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ β :=
    Real.one_le_rpow (by exact_mod_cast Nat.succ_pos m) hβ0.le
  calc (∑ d ∈ Finset.Icc 1 (m + 1), (d : ℝ) ^ (β - 1))
      ≤ 1 + (((m + 1 : ℕ) : ℝ) ^ β - 1) / β := htele m
    _ ≤ ((m + 1 : ℕ) : ℝ) ^ β + ((m + 1 : ℕ) : ℝ) ^ β / β := by
        have : (((m + 1 : ℕ) : ℝ) ^ β - 1) / β ≤ ((m + 1 : ℕ) : ℝ) ^ β / β :=
          div_le_div_of_nonneg_right (by linarith) hβ0.le
        linarith
    _ = (1 + 1 / β) * ((m + 1 : ℕ) : ℝ) ^ β := by ring

lemma hyperbola_f0_decomp {β : ℝ} {N : ℕ} (hN : 1 ≤ N) :
    let X : ℝ := (N : ℝ) + 1 / 2
    let y : ℝ := (Nat.floor (Real.sqrt X) : ℝ) + 1 / 2
    let D : ℕ := Nat.floor (Real.sqrt X)
    let M₀ : ℕ := Nat.floor (X / y)
    (∑ n ∈ Finset.Icc 1 N, f0 β n) =
      (∑ m ∈ Finset.Icc 1 M₀, ∑ d ∈ Finset.Icc 1 (N / m), g0 β d) -
      (M₀ : ℝ) * (∑ d ∈ Finset.Icc 1 D, g0 β d) +
      (∑ d ∈ Finset.Icc 1 D, g0 β d * ((N / d : ℕ) : ℝ)) := by
  intro X y D M₀
  have hX_pos : 0 < X := by positivity
  have hy_pos : 0 < y := by positivity
  have hfl_eq : ∀ m : ℕ, 1 ≤ m → Nat.floor (X / (m : ℝ)) = N / m := fun m hm => by
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    refine le_antisymm ?_ ?_
    · rw [Nat.le_div_iff_mul_le hm]
      by_contra hlt; push Not at hlt
      have hge : ((N + 1 : ℕ) : ℝ) ≤ ((Nat.floor (X / (m : ℝ)) * m : ℕ) : ℝ) := by
        exact_mod_cast hlt
      have hle : (Nat.floor (X / (m : ℝ)) : ℝ) * (m : ℝ) ≤ X :=
        (le_div_iff₀ hm0).mp (Nat.floor_le (by positivity))
      push_cast at hge; dsimp only [X] at hle; linarith
    · rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hm0]
      have hle : ((N / m * m : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_mul_le_self N m
      push_cast at hle; dsimp only [X]; linarith
  have hmd_cover : ∀ m d : ℕ, 1 ≤ m → 1 ≤ d → m * d ≤ N → m ≤ M₀ ∨ d ≤ D := by
    intro m d _ _ hmul
    by_contra hnot; push Not at hnot
    have hm_gt : X / y < (m : ℝ) := by
      have := Nat.lt_floor_add_one (X / y)
      have hm1 : (M₀ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hnot.1
      linarith
    have hd_gt : y < (d : ℝ) := by
      have hd1 : (D : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hnot.2
      dsimp only [y]; linarith
    have hprod : X < (m : ℝ) * (d : ℝ) := by
      have h1 : X = (X / y) * y := by field_simp [hy_pos.ne']
      rw [h1]; exact mul_lt_mul hm_gt hd_gt.le hy_pos (by positivity)
    have hle : (m : ℝ) * (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmul
    dsimp only [X] at hprod; linarith
  let S_all := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p : ℕ × ℕ => p.1 * p.2 ≤ N
  let S_m := S_all.filter fun p : ℕ × ℕ => p.1 ≤ M₀
  let S_d := S_all.filter fun p : ℕ × ℕ => p.2 ≤ D
  have hsum_f0 : (∑ n ∈ Finset.Icc 1 N, f0 β n) = ∑ p ∈ S_all, g0 β p.2 := by
    have h1 : (∑ n ∈ Finset.Icc 1 N, f0 β n) =
        ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, g0 β d :=
      Finset.sum_congr rfl fun n hn => f0_eq_sum_divisors β (by have := (Finset.mem_Icc.mp hn).1; omega)
    rw [h1, Finset.sum_sigma']
    refine Finset.sum_bij (fun a _ => (a.1 / a.2, a.2)) ?_ ?_ ?_ ?_
    · rintro ⟨n, d⟩ hnd
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hnd
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hnd.2.1 (by omega)
      have hq1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hnd.2.1) hd1
      have hmul : n / d * d = n := Nat.div_mul_cancel hnd.2.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, ?_⟩,
        Finset.mem_Icc.mpr ⟨hd1, ?_⟩⟩, by dsimp only; omega⟩
      · calc n / d ≤ n / d * d := Nat.le_mul_of_pos_right _ hd1
          _ = n := hmul
          _ ≤ N := hnd.1.2
      · calc d ≤ n / d * d := Nat.le_mul_of_pos_left _ hq1
          _ = n := hmul
          _ ≤ N := hnd.1.2
    · rintro ⟨n1, d1⟩ h1 ⟨n2, d2⟩ h2 heq
      simp only [Prod.mk.injEq] at heq
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h1 h2
      have hn : n1 = n2 := by
        calc n1 = n1 / d1 * d1 := (Nat.div_mul_cancel h1.2.1).symm
          _ = n2 / d2 * d2 := by rw [heq.1, heq.2]
          _ = n2 := Nat.div_mul_cancel h2.2.1
      exact Sigma.ext hn (heq_of_eq heq.2)
    · rintro ⟨m, d⟩ hmd
      simp only [S_all, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmd
      have hpos : 1 ≤ m * d := Nat.mul_pos hmd.1.1.1 hmd.1.2.1
      refine ⟨⟨m * d, d⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hmd.2⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_left d m, Nat.ne_of_gt hpos⟩⟩, ?_⟩
      ext
      · exact Nat.mul_div_cancel m hmd.1.2.1
      · rfl
    · rintro ⟨_, _⟩ _; rfl
  have hunion : S_m ∪ S_d = S_all := by
    ext ⟨m, d⟩
    simp only [S_m, S_d, S_all, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases hmd_cover m d h.1.1.1 h.1.2.1 h.2 with hm | hd
      · exact Or.inl ⟨h, hm⟩
      · exact Or.inr ⟨h, hd⟩
  have hM0_D : M₀ * D ≤ N := by
    have h1 : (M₀ : ℝ) ≤ X / y := Nat.floor_le (by positivity)
    have h2 : (D : ℝ) ≤ y := by dsimp only [y, D]; linarith
    have h3 : ((M₀ * D : ℕ) : ℝ) ≤ X := by
      push_cast; calc (M₀ : ℝ) * (D : ℝ) ≤ (X / y) * y := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
        _ = X := by field_simp [hy_pos.ne']
    by_contra hlt; push Not at hlt
    have h4 : ((N + 1 : ℕ) : ℝ) ≤ ((M₀ * D : ℕ) : ℝ) := by exact_mod_cast hlt
    rw [Nat.cast_add, Nat.cast_one] at h4; dsimp only [X] at h3; linarith
  have hinter : S_m ∩ S_d = Finset.Icc 1 M₀ ×ˢ Finset.Icc 1 D := by
    ext ⟨m, d⟩
    simp only [S_m, S_d, S_all, Finset.mem_inter, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨⟨hm1, _⟩, ⟨hd1, _⟩⟩, _⟩, hmM⟩, ⟨_, hdD⟩⟩
      exact ⟨⟨hm1, hmM⟩, ⟨hd1, hdD⟩⟩
    · intro h
      have hprod : m * d ≤ N := (Nat.mul_le_mul h.1.2 h.2.2).trans hM0_D
      have hmN : m ≤ N := (Nat.le_mul_of_pos_right m h.2.1).trans hprod
      have hdN : d ≤ N := (Nat.le_mul_of_pos_left d h.1.1).trans hprod
      exact ⟨⟨⟨⟨⟨h.1.1, hmN⟩, ⟨h.2.1, hdN⟩⟩, hprod⟩, h.1.2⟩,
        ⟨⟨⟨⟨h.1.1, hmN⟩, ⟨h.2.1, hdN⟩⟩, hprod⟩, h.2.2⟩⟩
  have hsum_ie : (∑ p ∈ S_all, g0 β p.2) =
      (∑ p ∈ S_m, g0 β p.2) + (∑ p ∈ S_d, g0 β p.2) - (∑ p ∈ S_m ∩ S_d, g0 β p.2) := by
    rw [← hunion]
    have := Finset.sum_union_inter (s₁ := S_m) (s₂ := S_d) (f := fun p : ℕ × ℕ => g0 β p.2)
    linarith
  have hSm_eq : (∑ p ∈ S_m, g0 β p.2) = ∑ m ∈ Finset.Icc 1 M₀, ∑ d ∈ Finset.Icc 1 (N / m), g0 β d := by
    have hM0_le : M₀ ≤ N := by
      have hD1 : 1 ≤ D := Nat.le_floor (by
        have : (1 : ℝ) ≤ Real.sqrt X := by
          rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
          exact Real.sqrt_le_sqrt (by dsimp only [X]; linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN])
        exact this)
      exact (Nat.le_mul_of_pos_right M₀ hD1).trans hM0_D
    have hbij : (∑ p ∈ S_m, g0 β p.2) =
        ∑ a ∈ (Finset.Icc 1 M₀).sigma (fun m => Finset.Icc 1 (N / m)), g0 β a.2 := by
      symm
      refine Finset.sum_bij (fun a _ => (a.1, a.2)) ?_ ?_ ?_ ?_
      · rintro ⟨m, d⟩ hmd
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hmd
        have hmul : m * d ≤ N := by
          have := (Nat.le_div_iff_mul_le hmd.1.1).mp hmd.2.2; rwa [mul_comm] at this
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hmd.1.1, hmd.1.2.trans hM0_le⟩,
           Finset.mem_Icc.mpr ⟨hmd.2.1, (Nat.le_mul_of_pos_left d hmd.1.1).trans hmul⟩⟩, by dsimp only; exact hmul⟩, hmd.1.2⟩
      · rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
        simp only [Prod.mk.injEq] at h; exact Sigma.ext h.1 (heq_of_eq h.2)
      · rintro ⟨m, d⟩ hmd
        simp only [S_m, S_all, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmd
        exact ⟨⟨m, d⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hmd.1.1.1.1, hmd.2⟩,
          Finset.mem_Icc.mpr ⟨hmd.1.1.2.1, (Nat.le_div_iff_mul_le hmd.1.1.1.1).mpr (by rw [mul_comm]; exact hmd.1.2)⟩⟩, rfl⟩
      · rintro ⟨_, _⟩ _; rfl
    rw [hbij, Finset.sum_sigma]
  have hSd_eq : (∑ p ∈ S_d, g0 β p.2) = ∑ d ∈ Finset.Icc 1 D, g0 β d * ((N / d : ℕ) : ℝ) := by
    have hD_le : D ≤ N := by
      have hM1 : 1 ≤ M₀ := Nat.le_floor (by
        rw [Nat.cast_one, one_le_div hy_pos]
        dsimp only [y, D]
        have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX_pos.le
        have hfl : (Nat.floor (Real.sqrt X) : ℝ) ≤ Real.sqrt X := Nat.floor_le (Real.sqrt_nonneg X)
        have h1 : (1 : ℝ) ≤ Real.sqrt X := by
          rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
          exact Real.sqrt_le_sqrt (by dsimp only [X]; linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN])
        by_cases h32 : Real.sqrt X < 3 / 2
        · have hD1 : Nat.floor (Real.sqrt X) = 1 :=
            Nat.floor_eq_iff (Real.sqrt_nonneg X) |>.mpr ⟨by exact_mod_cast h1, by norm_num; linarith⟩
          rw [hD1]; dsimp only [X]; push_cast
          linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN]
        · nlinarith)
      exact (Nat.le_mul_of_pos_left D hM1).trans hM0_D
    have hbij : (∑ p ∈ S_d, g0 β p.2) =
        ∑ a ∈ (Finset.Icc 1 D).sigma (fun d => Finset.Icc 1 (N / d)), g0 β a.1 := by
      symm
      refine Finset.sum_bij (fun a _ => (a.2, a.1)) ?_ ?_ ?_ ?_
      · rintro ⟨d, m⟩ hdm
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hdm
        have hmul : m * d ≤ N := (Nat.le_div_iff_mul_le hdm.1.1).mp hdm.2.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hdm.2.1, (Nat.le_mul_of_pos_right m hdm.1.1).trans hmul⟩,
           Finset.mem_Icc.mpr ⟨hdm.1.1, hdm.1.2.trans hD_le⟩⟩, by dsimp only; exact hmul⟩, hdm.1.2⟩
      · rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
        simp only [Prod.mk.injEq] at h; exact Sigma.ext h.2 (heq_of_eq h.1)
      · rintro ⟨m, d⟩ hmd
        simp only [S_d, S_all, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmd
        exact ⟨⟨d, m⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hmd.1.1.2.1, hmd.2⟩,
          Finset.mem_Icc.mpr ⟨hmd.1.1.1.1, (Nat.le_div_iff_mul_le hmd.1.1.2.1).mpr hmd.1.2⟩⟩, rfl⟩
      · rintro ⟨_, _⟩ _; rfl
    rw [hbij, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [mul_comm]
  have hinter_eq : (∑ p ∈ S_m ∩ S_d, g0 β p.2) = (M₀ : ℝ) * ∑ d ∈ Finset.Icc 1 D, g0 β d := by
    rw [hinter, Finset.sum_product]; simp
  rw [hsum_f0, hsum_ie, hSm_eq, hSd_eq, hinter_eq]; ring

lemma dyadic_dirichlet_integral_le {σ₁ η U₀ T : ℝ} {M₀ : ℕ}
    (hσhi : σ₁ < 0) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hM₀ : 1 ≤ M₀) (hU₀ : Real.pi * (M₀ : ℝ) ≤ U₀) (hU₀T : U₀ ≤ T) :
    let P : ℝ → ℂ := fun t => ∑ m ∈ Finset.Icc 1 M₀, (m : ℂ) ^ (-((σ₁ : ℂ) + (t : ℂ) * I))
    (∫ t in U₀..T, (1 + t) ^ η * ‖P t‖ / ‖(σ₁ : ℂ) + (t : ℂ) * I‖) ≤
      48 * (1 - (2 : ℝ) ^ (-η))⁻¹ * T ^ η * (M₀ : ℝ) ^ (1 / 2 - σ₁) := by
  intro P
  have hM0_pos : (0 : ℝ) < M₀ := by exact_mod_cast hM₀
  have hU₀_ge1 : 1 ≤ U₀ := by nlinarith [Real.pi_gt_three, show (1 : ℝ) ≤ M₀ by exact_mod_cast hM₀]
  have hU₀_pos : 0 < U₀ := by linarith
  have hT_pos : 0 < T := lt_of_lt_of_le hU₀_pos hU₀T
  let S : ℝ := ∑ m ∈ Finset.Icc 1 M₀, (m : ℝ) ^ (-2 * σ₁)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  have hS_le : S ≤ (M₀ : ℝ) ^ (1 - 2 * σ₁) := by
    calc S ≤ ∑ _m ∈ Finset.Icc 1 M₀, (M₀ : ℝ) ^ (-2 * σ₁) :=
          Finset.sum_le_sum fun m hm => Real.rpow_le_rpow (Nat.cast_nonneg m)
            (by exact_mod_cast (Finset.mem_Icc.mp hm).2) (by linarith)
      _ = (M₀ : ℝ) * (M₀ : ℝ) ^ (-2 * σ₁) := by simp
      _ = (M₀ : ℝ) ^ (1 - 2 * σ₁) := by
          rw [← Real.rpow_one_add' hM0_pos.le (by linarith : 1 + -2 * σ₁ ≠ 0)]; ring_nf
  have hsqrtS : Real.sqrt S ≤ (M₀ : ℝ) ^ (1 / 2 - σ₁) := by
    calc Real.sqrt S ≤ Real.sqrt ((M₀ : ℝ) ^ (1 - 2 * σ₁)) := Real.sqrt_le_sqrt hS_le
      _ = (M₀ : ℝ) ^ (1 / 2 - σ₁) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hM0_pos.le]; congr 1; ring
  have hP_cont : Continuous P := by
    change Continuous (fun t : ℝ => ∑ m ∈ Finset.Icc 1 M₀, (m : ℂ) ^ (-((σ₁ : ℂ) + (t : ℂ) * I)))
    have hcont_t : ∀ m ∈ Finset.Icc 1 M₀, Continuous fun r : ℝ => (m : ℂ) ^ (-((σ₁ : ℂ) + (r : ℂ) * I)) := by
      intro m hm
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
      have : (fun r : ℝ => (m : ℂ) ^ (-((σ₁ : ℂ) + (r : ℂ) * I))) =
          fun r : ℝ => Complex.exp (Complex.log (m : ℂ) * (-((σ₁ : ℂ) + (r : ℂ) * I))) :=
        funext fun r => Complex.cpow_def_of_ne_zero hm0 _
      rw [this]
      exact Complex.continuous_exp.comp
        (continuous_const.mul ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg))
    have hall : ∀ s : Finset ℕ, (∀ m ∈ s, Continuous fun r : ℝ => (m : ℂ) ^ (-((σ₁ : ℂ) + (r : ℂ) * I))) →
        Continuous fun r : ℝ => ∑ m ∈ s, (m : ℂ) ^ (-((σ₁ : ℂ) + (r : ℂ) * I)) := fun s hs => by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        have : (fun r : ℝ => ∑ m ∈ insert a s, (m : ℂ) ^ (-((σ₁ : ℂ) + (r : ℂ) * I))) =
            fun r : ℝ => (a : ℂ) ^ (-((σ₁ : ℂ) + (r : ℂ) * I)) + ∑ m ∈ s, (m : ℂ) ^ (-((σ₁ : ℂ) + (r : ℂ) * I)) :=
          funext fun r => Finset.sum_insert ha
        rw [this]
        exact (hs a (Finset.mem_insert_self a s)).add (ih fun m hm => hs m (Finset.mem_insert_of_mem hm))
    exact hall _ hcont_t
  have hf_cont : ContinuousOn (fun t : ℝ => (1 + t) ^ η * ‖P t‖ / ‖(σ₁ : ℂ) + (t : ℂ) * I‖) (Set.Ici U₀) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hU₀_pos ht
    have h1 : ContinuousAt (fun x : ℝ => (1 + x) ^ η) t :=
      (Real.continuousAt_rpow_const (1 + t) η (Or.inl (by linarith))).comp
        (continuous_const.add continuous_id).continuousAt
    have h2 : ContinuousAt (fun x : ℝ => ‖(σ₁ : ℂ) + (x : ℂ) * I‖) t :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).norm.continuousAt
    have hne : ‖(σ₁ : ℂ) + (t : ℂ) * I‖ ≠ 0 := norm_ne_zero_iff.mpr fun h => by
      have := congrArg Complex.im h; simp at this; linarith
    exact ((h1.mul hP_cont.norm.continuousAt).div h2 hne).continuousWithinAt
  have hblock : ∀ U : ℝ, U₀ ≤ U →
      (∫ t in U..(2 * U), (1 + t) ^ η * ‖P t‖ / ‖(σ₁ : ℂ) + (t : ℂ) * I‖) ≤
        24 * (2 * U) ^ η * Real.sqrt S := by
    intro U hU
    have hU_pos : 0 < U := lt_of_lt_of_le hU₀_pos hU
    have hU_ge1 : 1 ≤ U := hU₀_ge1.trans hU
    have hMU : (M₀ : ℝ) ≤ U := by nlinarith [Real.pi_gt_three]
    have hP_eq : ∀ t : ℝ, P t = ∑ m ∈ Finset.Icc 1 M₀,
        (((m : ℝ) ^ (-σ₁) : ℝ) : ℂ) * (m : ℂ) ^ (-(t : ℂ) * I) := fun t => by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      rw [show -((σ₁ : ℂ) + (t : ℂ) * I) = (-(σ₁ : ℂ)) + (-(t : ℂ) * I) by ring,
        Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)),
        Complex.ofReal_cpow hm0.le]
      push_cast; rfl
    have hms := dirichlet_mean_square (fun m => (((m : ℝ) ^ (-σ₁) : ℝ) : ℂ)) M₀ hM₀ U hMU
    have hsq_eq : (∑ m ∈ Finset.Icc 1 M₀, ‖(((m : ℝ) ^ (-σ₁) : ℝ) : ℂ)‖ ^ 2) = S := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hm0 _),
        ← Real.rpow_natCast ((m : ℝ) ^ (-σ₁)) 2, ← Real.rpow_mul hm0.le]
      congr 1; push_cast; ring
    rw [hsq_eq] at hms
    have hms' : (∫ t in U..(2 * U), ‖P t‖ ^ 2) ≤ 34 * U * S := by
      refine (intervalIntegral.integral_congr fun t _ => ?_).symm.trans_le hms
      rw [hP_eq t]
    have hcs : (∫ t in U..(2 * U), ‖P t‖) ≤ 6 * U * Real.sqrt S := by
      have hint1 : IntervalIntegrable (fun t : ℝ => ‖P t‖) volume U (2 * U) :=
        hP_cont.norm.intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun t : ℝ => ‖P t‖ ^ 2) volume U (2 * U) :=
        (hP_cont.norm.pow 2).intervalIntegrable _ _
      have hsq : (∫ t in U..(2 * U), ‖P t‖) ^ 2 ≤ (6 * U * Real.sqrt S) ^ 2 := by
        have hlen : ∫ _t in U..(2 * U), (1 : ℝ) = U := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        have hnn_int : 0 ≤ ∫ t in U..(2 * U), ‖P t‖ :=
          intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _
        -- Use elementary AM-GM: 2 * a * b ≤ a^2 / λ + λ * b^2
        have hquad : ∀ lam : ℝ, 0 < lam →
            2 * (∫ t in U..(2 * U), ‖P t‖) ≤ lam * U + (34 * U * S) / lam := by
          intro lam hlam
          have hpt : ∀ t ∈ Set.Icc U (2 * U),
              2 * ‖P t‖ ≤ lam + ‖P t‖ ^ 2 / lam := fun t _ => by
            rw [show lam + ‖P t‖ ^ 2 / lam = (lam ^ 2 + ‖P t‖ ^ 2) / lam by field_simp [hlam.ne'],
              le_div_iff₀ hlam]
            nlinarith [sq_nonneg (lam - ‖P t‖)]
          have hi := intervalIntegral.integral_mono_on (by linarith)
            (hint1.const_mul 2) (intervalIntegrable_const.add (hint2.div_const lam)) hpt
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add intervalIntegrable_const (hint2.div_const lam),
            intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_div] at hi
          have h1 : (2 * U - U) * lam = lam * U := by ring
          rw [h1] at hi
          linarith [div_le_div_of_nonneg_right hms' hlam.le]
        by_cases hS0 : S = 0
        · rw [hS0] at hquad ⊢
          have h0 : ∫ t in U..(2 * U), ‖P t‖ ≤ 0 := by
            by_contra hpos; push Not at hpos
            have := hquad ((∫ t in U..(2 * U), ‖P t‖) / U) (by positivity)
            simp only [mul_zero, zero_div, add_zero] at this
            rw [div_mul_cancel₀ _ hU_pos.ne'] at this; linarith
          have heq0 : ∫ t in U..(2 * U), ‖P t‖ = 0 := le_antisymm h0 hnn_int
          simp [heq0]
        · have hSpos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
          have hopt := hquad (Real.sqrt (34 * S)) (by positivity)
          have hrhs : Real.sqrt (34 * S) * U + 34 * U * S / Real.sqrt (34 * S) =
              2 * U * Real.sqrt (34 * S) := by
            have hsr : Real.sqrt (34 * S) ≠ 0 := by positivity
            field_simp [hsr]; nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 34 * S)]
          rw [hrhs] at hopt
          have hle : ∫ t in U..(2 * U), ‖P t‖ ≤ U * Real.sqrt (34 * S) := by linarith
          have h1 : (∫ t in U..(2 * U), ‖P t‖) ^ 2 ≤ (U * Real.sqrt (34 * S)) ^ 2 :=
            pow_le_pow_left₀ hnn_int hle 2
          calc (∫ t in U..(2 * U), ‖P t‖) ^ 2 ≤ U ^ 2 * (34 * S) := by
                rw [mul_pow, Real.sq_sqrt (by positivity)] at h1; exact h1
            _ ≤ U ^ 2 * (36 * S) := by gcongr; norm_num
            _ = (6 * U * Real.sqrt S) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hS_nn]; ring
      have hnn_int2 : 0 ≤ ∫ t in U..(2 * U), ‖P t‖ :=
        intervalIntegral.integral_nonneg (μ := volume) (by linarith) fun t _ => norm_nonneg (P t)
      exact le_of_sq_le_sq hsq (by positivity)
    have hpt : ∀ t ∈ Set.Icc U (2 * U),
        (1 + t) ^ η * ‖P t‖ / ‖(σ₁ : ℂ) + (t : ℂ) * I‖ ≤
          (4 * (2 * U) ^ η / U) * ‖P t‖ := by
      intro t ht
      have h1t : (1 + t) ^ η ≤ 4 * (2 * U) ^ η := by
        have h1 : 1 + t ≤ 2 * (2 * U) := by linarith [ht.2, hU_ge1]
        have h2 := Real.rpow_le_rpow (by linarith [ht.1]) h1 hη0.le
        rw [Real.mul_rpow (by norm_num) (by linarith)] at h2
        have h2η : (2 : ℝ) ^ η ≤ 4 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : η ≤ 1)).trans (by norm_num)
        exact h2.trans (mul_le_mul_of_nonneg_right h2η (by positivity))
      have hden : U ≤ ‖(σ₁ : ℂ) + (t : ℂ) * I‖ := by
        have := Complex.abs_im_le_norm ((σ₁ : ℂ) + (t : ℂ) * I)
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
          Complex.I_im, mul_one, zero_add, add_zero, Complex.ofReal_re] at this
        linarith [abs_of_pos (lt_of_lt_of_le hU_pos ht.1), ht.1]
      calc (1 + t) ^ η * ‖P t‖ / ‖(σ₁ : ℂ) + (t : ℂ) * I‖
          ≤ (4 * (2 * U) ^ η) * ‖P t‖ / U := by gcongr
        _ = (4 * (2 * U) ^ η / U) * ‖P t‖ := by ring
    have hci : IntervalIntegrable (fun t : ℝ => (1 + t) ^ η * ‖P t‖ / ‖(σ₁ : ℂ) + (t : ℂ) * I‖)
        volume U (2 * U) :=
      (hf_cont.mono fun t ht => by
        rw [Set.uIcc_of_le (by linarith)] at ht; exact hU.trans ht.1).intervalIntegrable
    calc (∫ t in U..(2 * U), (1 + t) ^ η * ‖P t‖ / ‖(σ₁ : ℂ) + (t : ℂ) * I‖)
        ≤ ∫ t in U..(2 * U), (4 * (2 * U) ^ η / U) * ‖P t‖ :=
          intervalIntegral.integral_mono_on (by linarith) hci
            ((hP_cont.norm.intervalIntegrable _ _).const_mul _) hpt
      _ = (4 * (2 * U) ^ η / U) * ∫ t in U..(2 * U), ‖P t‖ := intervalIntegral.integral_const_mul _ _
      _ ≤ (4 * (2 * U) ^ η / U) * (6 * U * Real.sqrt S) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = 24 * (2 * U) ^ η * Real.sqrt S := by field_simp [hU_pos.ne']; ring
  let K : ℕ := Nat.clog 2 (Nat.ceil (T / U₀))
  have hcover : T ≤ (2 : ℝ) ^ K * U₀ := by
    have h1 : T / U₀ ≤ (Nat.ceil (T / U₀) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (T / U₀) ≤ 2 ^ K := Nat.le_pow_clog (by norm_num : 1 < 2) _
    have h3 : T / U₀ ≤ (2 : ℝ) ^ K := h1.trans (by exact_mod_cast h2)
    rwa [div_le_iff₀ hU₀_pos] at h3
  have hpowK_le : (2 : ℝ) ^ K * U₀ ≤ 2 * T := by
    cases hK : K with
    | zero => simp; linarith
    | succ k =>
      have hlt : 2 ^ k < Nat.ceil (T / U₀) := by
        by_contra hle; push Not at hle
        have h1 : K ≤ k := by
          dsimp only [K]; exact (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle
        omega
      have hltR : (2 : ℝ) ^ k < T / U₀ := by
        have := Nat.lt_ceil.mp hlt; exact_mod_cast this
      rw [lt_div_iff₀ hU₀_pos] at hltR
      calc (2 : ℝ) ^ (k + 1) * U₀ = 2 * ((2 : ℝ) ^ k * U₀) := by ring
        _ ≤ 2 * T := by linarith
  have htele : ∀ m : ℕ,
      (∫ t in U₀..((2 : ℝ) ^ m * U₀), (1 + t) ^ η * ‖P t‖ / ‖(σ₁ : ℂ) + (t : ℂ) * I‖) ≤
        24 * Real.sqrt S * ∑ j ∈ Finset.range m, ((2 : ℝ) ^ (j + 1) * U₀) ^ η := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have ha : U₀ ≤ (2 : ℝ) ^ m * U₀ := le_mul_of_one_le_left hU₀_pos.le (one_le_pow₀ (by norm_num))
      have hb : (2 : ℝ) ^ m * U₀ ≤ (2 : ℝ) ^ (m + 1) * U₀ := by
        rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m]
      have hci1 : IntervalIntegrable (fun t : ℝ => (1 + t) ^ η * ‖P t‖ / ‖(σ₁ : ℂ) + (t : ℂ) * I‖)
          volume U₀ ((2 : ℝ) ^ m * U₀) :=
        (hf_cont.mono fun t ht => by rw [Set.uIcc_of_le ha] at ht; exact ht.1).intervalIntegrable
      have hci2 : IntervalIntegrable (fun t : ℝ => (1 + t) ^ η * ‖P t‖ / ‖(σ₁ : ℂ) + (t : ℂ) * I‖)
          volume ((2 : ℝ) ^ m * U₀) ((2 : ℝ) ^ (m + 1) * U₀) :=
        (hf_cont.mono fun t ht => by rw [Set.uIcc_of_le hb] at ht; exact ha.trans ht.1).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals hci1 hci2,
        Finset.sum_range_succ, mul_add]
      have hbl := hblock ((2 : ℝ) ^ m * U₀) ha
      rw [show 2 * ((2 : ℝ) ^ m * U₀) = (2 : ℝ) ^ (m + 1) * U₀ by ring] at hbl
      linarith
  have hmono : (∫ t in U₀..T, (1 + t) ^ η * ‖P t‖ / ‖(σ₁ : ℂ) + (t : ℂ) * I‖) ≤
      ∫ t in U₀..((2 : ℝ) ^ K * U₀), (1 + t) ^ η * ‖P t‖ / ‖(σ₁ : ℂ) + (t : ℂ) * I‖ := by
    have hci1 : IntervalIntegrable (fun t : ℝ => (1 + t) ^ η * ‖P t‖ / ‖(σ₁ : ℂ) + (t : ℂ) * I‖)
        volume U₀ T :=
      (hf_cont.mono fun t ht => by rw [Set.uIcc_of_le hU₀T] at ht; exact ht.1).intervalIntegrable
    have hci2 : IntervalIntegrable (fun t : ℝ => (1 + t) ^ η * ‖P t‖ / ‖(σ₁ : ℂ) + (t : ℂ) * I‖)
        volume T ((2 : ℝ) ^ K * U₀) :=
      (hf_cont.mono fun t ht => by rw [Set.uIcc_of_le hcover] at ht; exact hU₀T.trans ht.1).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hci1 hci2]
    have hnn : 0 ≤ ∫ t in T..((2 : ℝ) ^ K * U₀), (1 + t) ^ η * ‖P t‖ / ‖(σ₁ : ℂ) + (t : ℂ) * I‖ :=
      intervalIntegral.integral_nonneg hcover fun t ht => by
        have : 0 ≤ 1 + t := by linarith [hU₀_pos, hU₀T, ht.1]
        positivity
    linarith
  have hsum_geom : (∑ j ∈ Finset.range K, ((2 : ℝ) ^ (j + 1) * U₀) ^ η) ≤
      2 * (1 - (2 : ℝ) ^ (-η))⁻¹ * T ^ η := by
    have hr0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-η) := by positivity
    have hr1 : (2 : ℝ) ^ (-η) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hgs := summable_geometric_of_lt_one hr0 hr1
    have hrew : ∀ j ∈ Finset.range K, ((2 : ℝ) ^ (j + 1) * U₀) ^ η =
        ((2 : ℝ) ^ K * U₀) ^ η * ((2 : ℝ) ^ (-η)) ^ (K - 1 - j) := by
      intro j hj
      have hjK : j < K := Finset.mem_range.mp hj
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-η)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.mul_rpow (by positivity) hU₀_pos.le, Real.mul_rpow (by positivity) hU₀_pos.le]
      have h1 : ((2 : ℝ) ^ (j + 1)) ^ η = (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * η) := by
        rw [← Real.rpow_natCast (2 : ℝ) (j + 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h2 : ((2 : ℝ) ^ K) ^ η = (2 : ℝ) ^ ((K : ℝ) * η) := by
        rw [← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [h1, h2, mul_right_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; congr 1
      have hsub : ((K - 1 - j : ℕ) : ℝ) = (K : ℝ) - 1 - (j : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
      rw [hsub]; push_cast; ring
    have hsum_rev : (∑ j ∈ Finset.range K, ((2 : ℝ) ^ (-η)) ^ (K - 1 - j)) =
        ∑ j ∈ Finset.range K, ((2 : ℝ) ^ (-η)) ^ j := by
      rw [← Finset.sum_range_reflect (fun j => ((2 : ℝ) ^ (-η)) ^ j) K]
    calc (∑ j ∈ Finset.range K, ((2 : ℝ) ^ (j + 1) * U₀) ^ η)
        = ((2 : ℝ) ^ K * U₀) ^ η * ∑ j ∈ Finset.range K, ((2 : ℝ) ^ (-η)) ^ (K - 1 - j) := by
          rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
      _ = ((2 : ℝ) ^ K * U₀) ^ η * ∑ j ∈ Finset.range K, ((2 : ℝ) ^ (-η)) ^ j := by rw [hsum_rev]
      _ ≤ (2 * T) ^ η * (1 - (2 : ℝ) ^ (-η))⁻¹ := by
          refine mul_le_mul (Real.rpow_le_rpow (by positivity) hpowK_le hη0.le) ?_
            (Finset.sum_nonneg fun _ _ => pow_nonneg hr0 _) (by positivity)
          rw [← tsum_geometric_of_lt_one hr0 hr1]
          exact hgs.sum_le_tsum _ fun _ _ => pow_nonneg hr0 _
      _ ≤ 2 * (1 - (2 : ℝ) ^ (-η))⁻¹ * T ^ η := by
          rw [Real.mul_rpow (by norm_num) hT_pos.le]
          have h2η : (2 : ℝ) ^ η ≤ 2 :=
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : η ≤ 1)).trans (by norm_num)
          calc (2 : ℝ) ^ η * T ^ η * (1 - (2 : ℝ) ^ (-η))⁻¹
              ≤ 2 * T ^ η * (1 - (2 : ℝ) ^ (-η))⁻¹ := by gcongr
            _ = 2 * (1 - (2 : ℝ) ^ (-η))⁻¹ * T ^ η := by ring
  calc (∫ t in U₀..T, (1 + t) ^ η * ‖P t‖ / ‖(σ₁ : ℂ) + (t : ℂ) * I‖)
      ≤ 24 * Real.sqrt S * ∑ j ∈ Finset.range K, ((2 : ℝ) ^ (j + 1) * U₀) ^ η :=
        hmono.trans (htele K)
    _ ≤ 24 * (M₀ : ℝ) ^ (1 / 2 - σ₁) * (2 * (1 - (2 : ℝ) ^ (-η))⁻¹ * T ^ η) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsqrtS (by norm_num)) hsum_geom
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = 48 * (1 - (2 : ℝ) ^ (-η))⁻¹ * T ^ η * (M₀ : ℝ) ^ (1 / 2 - σ₁) := by ring


end Bh02Proof
