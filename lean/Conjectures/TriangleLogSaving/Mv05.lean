import Mathlib
import Conjectures.Goldbach.OaiDec12B04GeneralizedRiemannHypothesis
import Conjectures.NegMoments.ApAllModuliGrhClosure

open Finset Real
open scoped Classical

noncomputable section

namespace Mv05

/-- The Mobius function as a real number. -/
def muR (k : ℕ) : ℝ := (ArithmeticFunction.moebius k : ℝ)

/-- The von Mangoldt function as a real number. -/
def vmR (e : ℕ) : ℝ := ArithmeticFunction.vonMangoldt e

/-- The short divisor sum appearing in the frozen statement. -/
def Sfun (c q : ℕ) : ℝ :=
  ∑ k ∈ q.divisors.filter (· ≤ c),
    muR k * (Real.log ((q / k : ℕ) : ℝ) -
      ∑ e ∈ (q / k).divisors.filter (· ≤ c), vmR e)

/-- The Liouville function as a real number. -/
def liR (t : ℕ) : ℝ := (-1 : ℝ) ^ t.primeFactorsList.length

/-- The moving-window set `J`. -/
def Jset (n d a b : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun t =>
    a ≤ t ∧ t ≤ b ∧ n ≤ 4 * (d * t) ∧ 4 * (d * t) ≤ 3 * n

lemma liR_eq {t : ℕ} (ht : 1 ≤ t) : liR t = (ArithmeticFunction.liouville t : ℝ) := by
  rw [liR, ArithmeticFunction.liouville_apply (by omega),
    ArithmeticFunction.cardFactors_apply, Int.cast_pow, Int.cast_neg, Int.cast_one]

lemma abs_liR_le_one (t : ℕ) : |liR t| ≤ 1 := by
  rcases neg_one_pow_eq_or ℝ t.primeFactorsList.length with h | h <;> rw [liR, h] <;> norm_num

lemma abs_liR_eq_one (t : ℕ) : |liR t| = 1 := by
  rcases neg_one_pow_eq_or ℝ t.primeFactorsList.length with h | h <;> rw [liR, h] <;> norm_num

lemma liR_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    liR (a * b) = liR a * liR b := by
  rw [liR_eq (by nlinarith), liR_eq ha, liR_eq hb, ArithmeticFunction.liouville_apply_mul]
  push_cast
  ring

lemma divisors_filter_eq (q c : ℕ) (hq : 1 ≤ q) :
    q.divisors.filter (· ≤ c) = (Finset.Icc 1 c).filter (· ∣ q) := by
  ext k
  rw [Finset.mem_filter, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hd, _⟩, hle⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), hle⟩, hd⟩
  · rintro ⟨⟨h1, hle⟩, hd⟩
    exact ⟨⟨hd, by omega⟩, hle⟩

lemma sum_divisors_filter (q c : ℕ) (hq : 1 ≤ q) (f : ℕ → ℝ) :
    (∑ k ∈ q.divisors.filter (· ≤ c), f k)
      = ∑ k ∈ Finset.Icc 1 c, if k ∣ q then f k else 0 := by
  rw [divisors_filter_eq q c hq, Finset.sum_filter]

lemma abs_muR_le_one (k : ℕ) : |muR k| ≤ 1 := by
  have h : |((ArithmeticFunction.moebius k : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := k))
  simpa [muR] using h

lemma Sfun_expand (c q : ℕ) (hq : 1 ≤ q) :
    Sfun c q
      = (∑ k ∈ Finset.Icc 1 c,
            if k ∣ q then muR k * Real.log ((q / k : ℕ) : ℝ) else 0)
        - (∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
            if k * e ∣ q then muR k * vmR e else 0) := by
  unfold Sfun
  have h1 : ∀ k ∈ q.divisors.filter (· ≤ c),
      muR k * (Real.log ((q / k : ℕ) : ℝ)
          - ∑ e ∈ (q / k).divisors.filter (· ≤ c), vmR e)
        = muR k * Real.log ((q / k : ℕ) : ℝ)
          - muR k * (∑ e ∈ (q / k).divisors.filter (· ≤ c), vmR e) := by
    intro k _; rw [mul_sub]
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
  congr 1
  · rw [sum_divisors_filter q c hq]
  · rw [sum_divisors_filter q c hq]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkc : k ≤ c := (Finset.mem_Icc.mp hk).2
    by_cases hkq : k ∣ q
    · rw [if_pos hkq]
      have hqk : 1 ≤ q / k := Nat.div_pos (Nat.le_of_dvd (by omega) hkq) (by omega)
      rw [sum_divisors_filter (q / k) c hqk]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : e ∣ q / k
      · have hke : k * e ∣ q := (Nat.dvd_div_iff_mul_dvd hkq).mp he
        rw [if_pos he, if_pos hke]
      · have hke : ¬ (k * e ∣ q) := fun h => he ((Nat.dvd_div_iff_mul_dvd hkq).mpr h)
        rw [if_neg he, if_neg hke, mul_zero]
    · rw [if_neg hkq]
      have hzero : ∀ e ∈ Finset.Icc 1 c, ¬ k * e ∣ q := by
        intro e _ h
        exact hkq (dvd_trans (dvd_mul_right k e) h)
      symm
      refine Finset.sum_eq_zero fun e he => ?_
      rw [if_neg (hzero e he)]


section APBound

/-- The analytic input obtained from `ApAllModuliGrhClosure` under GRH. -/
def APHyp (C K x0 : ℝ) : Prop :=
  ∀ x : ℝ, x0 ≤ x → ∀ q a : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.sqrt x → Nat.Coprime a q →
    |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q),
        (ArithmeticFunction.liouville n : ℝ)|
      ≤ K * (Real.sqrt x * Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x)))

lemma sum_liR_eq_liouville (X q a : ℕ) :
    (∑ s ∈ (Finset.Icc 1 X).filter (fun s => s % q = a % q), liR s)
      = ∑ s ∈ (Finset.Icc 1 X).filter (fun s => s % q = a % q),
          (ArithmeticFunction.liouville s : ℝ) := by
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
  exact liR_eq hs1

lemma sqrt_exp_le {C X Xmax : ℝ} (hC : 0 < C) (hX0 : 0 < X) (hX : X ≤ Xmax)
    (hXge : Real.exp 2 ≤ X) :
    Real.sqrt X * Real.exp (C * Real.sqrt (Real.log X) / Real.log (Real.log X))
      ≤ Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2) := by
  have hXmax0 : 0 < Xmax := lt_of_lt_of_le hX0 hX
  have hlog2 : (2 : ℝ) ≤ Real.log X := by
    have h1 := Real.log_le_log (Real.exp_pos 2) hXge
    rwa [Real.log_exp] at h1
  have hlogXpos : 0 < Real.log X := by linarith
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogle2 : Real.log 2 ≤ Real.log (Real.log X) := Real.log_le_log (by norm_num) hlog2
  have hloglepos : 0 < Real.log (Real.log X) := lt_of_lt_of_le hlog2pos hlogle2
  have hlogXle : Real.log X ≤ Real.log Xmax := Real.log_le_log hX0 hX
  have hsqrtlog : Real.sqrt (Real.log X) ≤ Real.sqrt (Real.log Xmax) :=
    Real.sqrt_le_sqrt hlogXle
  have harg : C * Real.sqrt (Real.log X) / Real.log (Real.log X)
      ≤ C * Real.sqrt (Real.log Xmax) / Real.log 2 := by
    have h1 : C * Real.sqrt (Real.log X) ≤ C * Real.sqrt (Real.log Xmax) :=
      mul_le_mul_of_nonneg_left hsqrtlog hC.le
    calc C * Real.sqrt (Real.log X) / Real.log (Real.log X)
        ≤ (C * Real.sqrt (Real.log Xmax)) / Real.log (Real.log X) :=
          div_le_div_of_nonneg_right h1 hloglepos.le
      _ ≤ (C * Real.sqrt (Real.log Xmax)) / Real.log 2 :=
          div_le_div_of_nonneg_left (by positivity) hlog2pos hlogle2
  have hsqrt : Real.sqrt X ≤ Real.sqrt Xmax := Real.sqrt_le_sqrt hX
  have hexp : Real.exp (C * Real.sqrt (Real.log X) / Real.log (Real.log X))
      ≤ Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2) := Real.exp_le_exp.mpr harg
  exact mul_le_mul hsqrt hexp (Real.exp_pos _).le (Real.sqrt_nonneg _)

lemma E0_nonneg {C x0 Xmax Qmax : ℝ} (hx0 : 0 ≤ x0) :
    0 ≤ Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2)
      + max x0 (Qmax + 1) := by
  have h1 : 0 ≤ Real.sqrt Xmax := Real.sqrt_nonneg _
  have h2 : 0 < Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2) := Real.exp_pos _
  have h3 : 0 ≤ max x0 (Qmax + 1) := le_trans hx0 (le_max_left _ _)
  exact add_nonneg (mul_nonneg h1 h2.le) h3

lemma ap_prefix_coprime {C K x0 Xmax Qmax : ℝ} (hAP : APHyp C K x0) (hC : 0 < C) (hK : 0 < K)
    (hx0 : Real.exp 2 ≤ x0) (hXmax : 0 ≤ Xmax) (hQmax : (1 : ℝ) ≤ Qmax)
    {q r : ℕ} (hq1 : 1 ≤ q) (hqQ : (q : ℝ) ≤ Qmax) (hr : Nat.Coprime r q)
    {X : ℕ} (hX : (X : ℝ) ≤ Xmax) :
    |∑ s ∈ (Finset.Icc 1 X).filter (fun s => s % q = r % q), liR s|
      ≤ K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
        + max x0 (Qmax + 1) := by
  by_cases hsmall : (X : ℝ) < x0
  · have hle1 : |∑ s ∈ (Finset.Icc 1 X).filter (fun s => s % q = r % q), liR s| ≤ (X : ℝ) := by
      calc |∑ s ∈ (Finset.Icc 1 X).filter (fun s => s % q = r % q), liR s|
          ≤ ∑ s ∈ (Finset.Icc 1 X).filter (fun s => s % q = r % q), |liR s| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _s ∈ (Finset.Icc 1 X).filter (fun s => s % q = r % q), (1 : ℝ) :=
            Finset.sum_le_sum fun s _ => abs_liR_le_one s
        _ = (((Finset.Icc 1 X).filter (fun s => s % q = r % q)).card : ℝ) := by simp
        _ ≤ ((Finset.Icc 1 X).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
        _ ≤ (X : ℝ) := by
            have hc : (Finset.Icc 1 X).card ≤ X := by
              rw [Nat.card_Icc]; omega
            exact_mod_cast hc
    have hKb_nn : 0 ≤ K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2)) := by
      have h1 : 0 ≤ Real.sqrt Xmax := Real.sqrt_nonneg _
      have h2 : 0 < Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2) := Real.exp_pos _
      positivity
    linarith [hle1, hsmall, le_max_left x0 (Qmax + 1), hKb_nn]
  · push_neg at hsmall
    by_cases hqle : (q : ℝ) ≤ Real.sqrt (X : ℝ)
    · have hAPx := hAP (X : ℝ) hsmall q r hq1 hqle hr
      rw [← sum_liR_eq_liouville] at hAPx
      rw [Nat.floor_natCast] at hAPx
      have hpos : 0 < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2) (le_trans hx0 hsmall)
      have hb := sqrt_exp_le (C := C) (X := (X:ℝ)) (Xmax := Xmax) hC hpos hX (le_trans hx0 hsmall)
      have hKb : K * (Real.sqrt (X:ℝ) * Real.exp (C * Real.sqrt (Real.log (X:ℝ)) / Real.log (Real.log (X:ℝ))))
          ≤ K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2)) :=
        mul_le_mul_of_nonneg_left hb hK.le
      have hmaxnn : (0:ℝ) ≤ max x0 (Qmax + 1) := le_trans (by linarith) (le_max_right _ _)
      have hsum_le : |∑ s ∈ (Finset.Icc 1 X).filter (fun s => s % q = r % q), liR s|
          ≤ K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2)) :=
        hAPx.trans hKb
      linarith [hsum_le, hmaxnn]
    · push_neg at hqle
      have hXlt_real : (X : ℝ) < (q : ℝ) * (q : ℝ) := by
        have hqnn : (0:ℝ) ≤ (q:ℝ) := by positivity
        have hspos : (0:ℝ) ≤ Real.sqrt (X:ℝ) := Real.sqrt_nonneg _
        have hdiff : 0 < ((q:ℝ) - Real.sqrt (X:ℝ)) * ((q:ℝ) + Real.sqrt (X:ℝ)) :=
          mul_pos (by linarith) (by linarith)
        have hsq : (Real.sqrt (X:ℝ)) ^ 2 = (X:ℝ) := Real.sq_sqrt (by positivity)
        nlinarith [hdiff, hsq]
      have hXlt : X < q * q := by exact_mod_cast hXlt_real
      have hcard : ((Finset.Icc 1 X).filter (fun s => s % q = r % q)).card ≤ q := by
        have hqpos : 0 < q := hq1
        have hinj : Set.InjOn (fun s => s / q)
            ↑((Finset.Icc 1 X).filter (fun s => s % q = r % q)) := by
          intro s1 h1 s2 h2 hdiv
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at h1 h2
          have e1 : s1 % q = r % q := h1.2
          have e2 : s2 % q = r % q := h2.2
          have h1' : s1 = q * (s1 / q) + r % q := by
            rw [← e1]; exact (Nat.div_add_mod s1 q).symm
          have h2' : s2 = q * (s2 / q) + r % q := by
            rw [← e2]; exact (Nat.div_add_mod s2 q).symm
          simp only at hdiv
          rw [hdiv] at h1'
          exact h1'.trans h2'.symm
        have himg : ∀ s ∈ (Finset.Icc 1 X).filter (fun s => s % q = r % q), s / q ∈ Finset.range q := by
          intro s hs
          simp only [Finset.mem_filter, Finset.mem_Icc] at hs
          rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hqpos]
          exact lt_of_le_of_lt hs.1.2 hXlt
        calc ((Finset.Icc 1 X).filter (fun s => s % q = r % q)).card
            = (((Finset.Icc 1 X).filter (fun s => s % q = r % q)).image (fun s => s / q)).card := by
              rw [Finset.card_image_of_injOn hinj]
          _ ≤ (Finset.range q).card := by
              apply Finset.card_le_card
              intro x hx
              obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
              exact himg s hs
          _ = q := Finset.card_range q
      have hsum : |∑ s ∈ (Finset.Icc 1 X).filter (fun s => s % q = r % q), liR s| ≤ (q : ℝ) := by
        have h1 : |∑ s ∈ (Finset.Icc 1 X).filter (fun s => s % q = r % q), liR s|
            ≤ (((Finset.Icc 1 X).filter (fun s => s % q = r % q)).card : ℝ) := by
          calc |∑ s ∈ (Finset.Icc 1 X).filter (fun s => s % q = r % q), liR s|
              ≤ ∑ s ∈ (Finset.Icc 1 X).filter (fun s => s % q = r % q), |liR s| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _s ∈ (Finset.Icc 1 X).filter (fun s => s % q = r % q), (1 : ℝ) :=
                Finset.sum_le_sum fun s _ => abs_liR_le_one s
            _ = _ := by simp
        exact h1.trans (by exact_mod_cast hcard)
      have hKterm : 0 ≤ K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2)) := by
        have h1 : 0 ≤ Real.sqrt Xmax := Real.sqrt_nonneg _
        have h2 : 0 < Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2) := Real.exp_pos _
        positivity
      calc |∑ s ∈ (Finset.Icc 1 X).filter (fun s => s % q = r % q), liR s|
          ≤ (q : ℝ) := hsum
        _ ≤ Qmax := hqQ
        _ ≤ Qmax + 1 := by linarith
        _ ≤ max x0 (Qmax + 1) := le_max_right _ _
        _ ≤ _ := by linarith


lemma ap_interval_coprime {C K x0 Xmax Qmax : ℝ} (hAP : APHyp C K x0) (hC : 0 < C)
    (hK : 0 < K) (hx0 : Real.exp 2 ≤ x0) (hXmax : 0 ≤ Xmax) (hQmax : (1 : ℝ) ≤ Qmax)
    {q r : ℕ} (hq1 : 1 ≤ q) (hqQ : (q : ℝ) ≤ Qmax) (hr : Nat.Coprime r q)
    {l h : ℕ} (hl : 1 ≤ l) (hhX : (h : ℝ) ≤ Xmax) :
    |∑ s ∈ (Finset.Icc l h).filter (fun s => s % q = r % q), liR s|
      ≤ 2 * (K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
        + max x0 (Qmax + 1)) := by
  by_cases hlh : l ≤ h
  · have hFG : (Finset.Icc 1 h).filter (fun s => s % q = r % q)
        = ((Finset.Icc 1 (l - 1)).filter (fun s => s % q = r % q))
          ∪ ((Finset.Icc l h).filter (fun s => s % q = r % q)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hs : s ≤ l - 1
        · exact Or.inl ⟨⟨h1, hs⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, by omega⟩, hp⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
    have hdisj : Disjoint ((Finset.Icc 1 (l - 1)).filter (fun s => s % q = r % q))
        ((Finset.Icc l h).filter (fun s => s % q = r % q)) := by
      rw [Finset.disjoint_left]
      intro s h1 h2
      simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2
      omega
    have hsum : ∑ s ∈ ((Finset.Icc 1 (l - 1)).filter (fun s => s % q = r % q))
          ∪ ((Finset.Icc l h).filter (fun s => s % q = r % q)), liR s
        = (∑ s ∈ (Finset.Icc 1 (l - 1)).filter (fun s => s % q = r % q), liR s)
          + (∑ s ∈ (Finset.Icc l h).filter (fun s => s % q = r % q), liR s) :=
      Finset.sum_union hdisj
    rw [← hFG] at hsum
    have hbF : |∑ s ∈ (Finset.Icc 1 h).filter (fun s => s % q = r % q), liR s|
        ≤ K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
          + max x0 (Qmax + 1) :=
      ap_prefix_coprime hAP hC hK hx0 hXmax hQmax hq1 hqQ hr (X := h) hhX
    have hbG : |∑ s ∈ (Finset.Icc 1 (l - 1)).filter (fun s => s % q = r % q), liR s|
        ≤ K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
          + max x0 (Qmax + 1) := by
      refine ap_prefix_coprime hAP hC hK hx0 hXmax hQmax hq1 hqQ hr (X := l - 1) ?_
      have h1 : ((l - 1 : ℕ) : ℝ) ≤ (h : ℝ) := by
        exact_mod_cast (le_trans (Nat.sub_le l 1) hlh)
      exact le_trans h1 hhX
    have hTeq : ∑ s ∈ (Finset.Icc l h).filter (fun s => s % q = r % q), liR s
        = (∑ s ∈ (Finset.Icc 1 h).filter (fun s => s % q = r % q), liR s)
          - (∑ s ∈ (Finset.Icc 1 (l - 1)).filter (fun s => s % q = r % q), liR s) := by
      rw [hsum]; ring
    rw [hTeq]
    have := abs_sub
      (∑ s ∈ (Finset.Icc 1 h).filter (fun s => s % q = r % q), liR s)
      (∑ s ∈ (Finset.Icc 1 (l - 1)).filter (fun s => s % q = r % q), liR s)
    linarith [abs_sub (∑ s ∈ (Finset.Icc 1 h).filter (fun s => s % q = r % q), liR s)
      (∑ s ∈ (Finset.Icc 1 (l - 1)).filter (fun s => s % q = r % q), liR s), hbF, hbG]
  · have hempty : Finset.Icc l h = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    have hTempty : (Finset.Icc l h).filter (fun s => s % q = r % q) = ∅ := by
      rw [hempty]; simp
    rw [hTempty]
    simp only [Finset.sum_empty, abs_zero]
    have hx0nn : (0:ℝ) ≤ x0 := le_trans (by positivity) hx0
    have h1 : 0 ≤ K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2)) := by
      have h2 : 0 ≤ Real.sqrt Xmax := Real.sqrt_nonneg _
      have h3 : 0 < Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2) := Real.exp_pos _
      positivity
    have h2 : 0 ≤ max x0 (Qmax + 1) := le_trans hx0nn (le_max_left _ _)
    exact mul_nonneg (by norm_num) (add_nonneg h1 h2)

lemma ap_interval_general {C K x0 Xmax Qmax : ℝ} (hAP : APHyp C K x0) (hC : 0 < C)
    (hK : 0 < K) (hx0 : Real.exp 2 ≤ x0) (hXmax : 0 ≤ Xmax) (hQmax : (1 : ℝ) ≤ Qmax)
    {q r : ℕ} (hq1 : 1 ≤ q) (hqQ : (q : ℝ) ≤ Qmax)
    {l h : ℕ} (hl : 1 ≤ l) (hhX : (h : ℝ) ≤ Xmax) :
    |∑ s ∈ (Finset.Icc l h).filter (fun s => s % q = r % q), liR s|
      ≤ 2 * (K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
        + max x0 (Qmax + 1)) := by
  set a : ℕ := r % q with hadef
  set g : ℕ := Nat.gcd a q with hgdef
  set q' : ℕ := q / g with hq'def
  set a' : ℕ := a / g with ha'def
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right a (by omega)
  have hgdq : g ∣ q := Nat.gcd_dvd_right a q
  have hgda : g ∣ a := Nat.gcd_dvd_left a q
  have hqm : g * q' = q := by rw [hq'def]; exact Nat.mul_div_cancel' hgdq
  have ham : g * a' = a := by rw [ha'def]; exact Nat.mul_div_cancel' hgda
  have hg1 : 1 ≤ g := hgpos
  have hq'1 : 1 ≤ q' := by
    rw [hq'def]; exact Nat.div_pos (Nat.le_of_dvd (by omega) hgdq) hgpos
  have hq'Q : (q' : ℝ) ≤ Qmax := by
    have hle : q' ≤ q := by rw [hq'def]; exact Nat.div_le_self q g
    exact le_trans (by exact_mod_cast hle) hqQ
  have hcop' : Nat.Coprime a' q' := by
    have h := Nat.coprime_div_gcd_div_gcd (m := a) (n := q) (by omega : (0:ℕ) < Nat.gcd a q)
    have haeq : a / Nat.gcd a q = a' := by rw [ha'def, hgdef]
    have hqeq : q / Nat.gcd a q = q' := by rw [hq'def, hgdef]
    rwa [haeq, hqeq] at h
  have ha'lt : a' < q' := by
    have ha_lt : a < q := Nat.mod_lt _ (by omega)
    have hlt : g * a' < g * q' := by rw [ham, hqm]; exact ha_lt
    exact (Nat.mul_lt_mul_left hgpos).mp hlt
  set L : ℕ := (l + g - 1) / g with hLdef
  set U : ℕ := h / g with hUdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Nat.le_div_iff_mul_le hgpos]
    omega
  have hUX : (U : ℝ) ≤ Xmax := by
    have hUle : U ≤ h := by rw [hUdef]; exact Nat.div_le_self h g
    exact le_trans (by exact_mod_cast hUle) hhX
  have hmemp : ∀ s, (s ∈ (Finset.Icc l h).filter (fun s => s % q = r % q))
      ↔ (s ∈ Finset.Icc l h ∧ s % q = a) := by
    intro s
    rw [Finset.mem_filter, hadef]
  have hcard1 : ∀ s ∈ (Finset.Icc l h).filter (fun s => s % q = r % q),
      g ∣ s ∧ s / g ∈ (Finset.Icc L U).filter (fun u => u % q' = a' % q') := by
    intro s hs
    obtain ⟨hsl, hmod⟩ := (hmemp s).mp hs
    obtain ⟨hls, hsh⟩ := Finset.mem_Icc.mp hsl
    -- g divides s
    have hdecomp : s = q * (s / q) + a := by
      have := Nat.div_add_mod s q
      rw [hmod] at this
      exact this.symm
    have hge : s = g * (q' * (s / q) + a') := by
      calc s = q * (s / q) + a := hdecomp
        _ = (g * q') * (s / q) + g * a' := by rw [hqm, ham]
        _ = g * (q' * (s / q) + a') := by ring
    have hgs : g ∣ s := ⟨q' * (s / q) + a', hge⟩
    refine ⟨hgs, ?_⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · constructor
      · -- L ≤ s / g
        rw [hLdef, Nat.div_le_iff_le_mul hgpos]
        have hsg : (s / g) * g = s := by
          rw [mul_comm]; exact Nat.mul_div_cancel' hgs
        rw [hsg]
        omega
      · -- s / g ≤ U
        rw [hUdef]
        exact Nat.div_le_div_right hsh
    · -- residue
      have hsg_eq : s / g = q' * (s / q) + a' := by
        have h1 : g * (s / g) = g * (q' * (s / q) + a') := by
          calc g * (s / g) = s := Nat.mul_div_cancel' hgs
            _ = g * (q' * (s / q) + a') := hge
        exact Nat.eq_of_mul_eq_mul_left hgpos h1
      rw [hsg_eq]
      simp only [Nat.mul_add_mod_self_left]
  have hcard2 : ∀ u ∈ (Finset.Icc L U).filter (fun u => u % q' = a' % q'),
      g * u ∈ (Finset.Icc l h).filter (fun s => s % q = r % q) := by
    intro u hu
    rw [Finset.mem_filter, Finset.mem_Icc] at hu
    obtain ⟨⟨hLu, hUu⟩, hmod⟩ := hu
    have hmod' : u % q' = a' := by
      rw [hmod, Nat.mod_eq_of_lt ha'lt]
    -- bounds
    have hgl : l ≤ g * u := by
      have h1 : l + g - 1 ≤ u * g + g - 1 := (Nat.div_le_iff_le_mul hgpos).mp hLu
      have h2 : u * g = g * u := Nat.mul_comm u g
      omega
    have hgu : g * u ≤ h := by
      have h1 : u * g ≤ h := (Nat.le_div_iff_mul_le hgpos).mp hUu
      calc g * u = u * g := Nat.mul_comm g u
        _ ≤ h := h1
    rw [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · exact ⟨hgl, hgu⟩
    · -- residue: (g*u) % q = r % q
      have hu_decomp : u = q' * (u / q') + a' := by
        have := Nat.div_add_mod u q'
        rw [hmod'] at this
        exact this.symm
      have hu' : g * u = g * (q' * (u / q') + a') := congrArg (fun x => g * x) hu_decomp
      have hgu_eq : g * u = q * (u / q') + a := by
        calc g * u = g * (q' * (u / q') + a') := hu'
          _ = (g * q') * (u / q') + g * a' := by ring
          _ = q * (u / q') + a := by rw [hqm, ham]
      rw [hgu_eq]
      simp only [Nat.mul_add_mod_self_left]
      have halt : a < q := by rw [hadef]; exact Nat.mod_lt r (by omega)
      rw [Nat.mod_eq_of_lt halt, hadef]
  -- equality of sums
  have hT_eq : (Finset.Icc l h).filter (fun s => s % q = r % q)
      = ((Finset.Icc L U).filter (fun u => u % q' = a' % q')).image (fun u => g * u) := by
    ext s
    constructor
    · intro hs
      obtain ⟨hgs, hmem⟩ := hcard1 s hs
      exact Finset.mem_image.mpr ⟨s / g, hmem, Nat.mul_div_cancel' hgs⟩
    · intro hs
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
      exact hcard2 u hu
  have hinj : Set.InjOn (fun u => g * u)
      ↑((Finset.Icc L U).filter (fun u => u % q' = a' % q')) := by
    intro u1 _ u2 _ hh
    exact Nat.eq_of_mul_eq_mul_left hgpos hh
  have hsum1 : ∑ s ∈ (Finset.Icc l h).filter (fun s => s % q = r % q), liR s
      = ∑ u ∈ (Finset.Icc L U).filter (fun u => u % q' = a' % q'), liR (g * u) := by
    rw [hT_eq, Finset.sum_image hinj]
  have hsum2 : ∑ u ∈ (Finset.Icc L U).filter (fun u => u % q' = a' % q'), liR (g * u)
      = liR g * ∑ u ∈ (Finset.Icc L U).filter (fun u => u % q' = a' % q'), liR u := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hu
    exact liR_mul hg1 (le_trans hL1 hu.1.1)
  have hbound := ap_interval_coprime hAP hC hK hx0 hXmax hQmax hq'1 hq'Q hcop' (l := L) (h := U) hL1 hUX
  calc |∑ s ∈ (Finset.Icc l h).filter (fun s => s % q = r % q), liR s|
      = |liR g * ∑ u ∈ (Finset.Icc L U).filter (fun u => u % q' = a' % q'), liR u| := by
        rw [hsum1, hsum2]
    _ = |liR g| * |∑ u ∈ (Finset.Icc L U).filter (fun u => u % q' = a' % q'), liR u| := abs_mul _ _
    _ = |∑ u ∈ (Finset.Icc L U).filter (fun u => u % q' = a' % q'), liR u| := by
        rw [abs_liR_eq_one, one_mul]
    _ ≤ 2 * (K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
        + max x0 (Qmax + 1)) := hbound


lemma Jset_ap_bound {C K x0 Xmax Qmax : ℝ} (hAP : APHyp C K x0) (hC : 0 < C)
    (hK : 0 < K) (hx0 : Real.exp 2 ≤ x0) (hQmax : (1 : ℝ) ≤ Qmax)
    {n d a b m : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hcop : Nat.Coprime d n)
    (hm1 : 1 ≤ m) (hmQ : (m : ℝ) ≤ Qmax)
    (hXmax : 3 * (n:ℝ) / (4 * (d:ℝ)) ≤ Xmax) :
    |∑ t ∈ (Jset n d a b).filter (fun t => m ∣ n - d * t), liR t|
      ≤ 2 * (K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
        + max x0 (Qmax + 1)) := by
  have hXmaxnn : 0 ≤ Xmax := le_trans (by positivity) hXmax
  have hRHSnn : 0 ≤ 2 * (K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
        + max x0 (Qmax + 1)) := by
    have h1 : 0 ≤ K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2)) := by
      have h2 : 0 ≤ Real.sqrt Xmax := Real.sqrt_nonneg _
      have h3 : 0 < Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2) := Real.exp_pos _
      positivity
    have hx0nn : 0 ≤ x0 := le_trans (by positivity) hx0
    have h2 : 0 ≤ max x0 (Qmax + 1) := le_trans hx0nn (le_max_left _ _)
    linarith
  by_cases hS : (Jset n d a b).filter (fun t => m ∣ n - d * t) = ∅
  · rw [hS]; simp only [Finset.sum_empty, abs_zero]
    exact hRHSnn
  · obtain ⟨t0, ht0⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hmd : Nat.Coprime m d := by
      have ht0' := ht0
      simp only [Finset.mem_filter] at ht0'
      obtain ⟨ht0J, ht0m⟩ := ht0'
      have hle : d * t0 ≤ n := by
        simp only [Jset, Finset.mem_filter, Finset.mem_Icc] at ht0J
        obtain ⟨_, _, _, h4⟩ := ht0J
        omega
      have hgdv : Nat.gcd m d ∣ n := by
        have h1 : Nat.gcd m d ∣ n - d * t0 := dvd_trans (Nat.gcd_dvd_left m d) ht0m
        have h2 : Nat.gcd m d ∣ d * t0 := dvd_trans (Nat.gcd_dvd_right m d) (dvd_mul_right d t0)
        have h3 := Nat.dvd_add h1 h2
        rwa [Nat.sub_add_cancel hle] at h3
      have h4 : Nat.gcd m d ∣ Nat.gcd d n := Nat.dvd_gcd (Nat.gcd_dvd_right m d) hgdv
      rw [hcop.gcd_eq_one] at h4
      have hpos : 0 < Nat.gcd m d := Nat.gcd_pos_of_pos_left d (by omega)
      rw [Nat.coprime_iff_gcd_eq_one]
      exact Nat.dvd_one.mp h4
    set h : ℕ := Nat.gcd n m with hhdef
    have hhpos : 0 < h := by rw [hhdef]; exact Nat.gcd_pos_of_pos_left m (by omega)
    have hhdn : h ∣ n := by rw [hhdef]; exact Nat.gcd_dvd_left n m
    have hhdm : h ∣ m := by rw [hhdef]; exact Nat.gcd_dvd_right n m
    set n' : ℕ := n / h with hn'def
    set m' : ℕ := m / h with hm'def
    have hhmul : h * m' = m := by rw [hm'def]; exact Nat.mul_div_cancel' hhdm
    have hhnmul : h * n' = n := by rw [hn'def]; exact Nat.mul_div_cancel' hhdn
    have hh1 : 1 ≤ h := hhpos
    have h4dh1 : 1 ≤ 4 * d * h := by
      have h1 : 0 < 4 * d := by omega
      have h2 := Nat.mul_pos h1 hhpos
      omega
    have hcop_nm : Nat.Coprime n' m' := by
      have h1 := Nat.coprime_div_gcd_div_gcd (m := n) (n := m) (by rw [← hhdef]; exact hhpos)
      have h2 : n / Nat.gcd n m = n' := by rw [hn'def, hhdef]
      have h3 : m / Nat.gcd n m = m' := by rw [hm'def, hhdef]
      rwa [h2, h3] at h1
    have hcop_dm' : Nat.Coprime d m' := by
      have h1 : m' ∣ m := by rw [hm'def]; exact Nat.div_dvd_of_dvd hhdm
      exact (hmd.coprime_dvd_left h1).symm
    have hm'1 : 1 ≤ m' := by
      have h1 : 0 < m' := by
        rw [hm'def]; exact Nat.div_pos (Nat.le_of_dvd (by omega) hhdm) hhpos
      omega
    have hhm' : Nat.Coprime h d := hmd.coprime_dvd_left hhdm
    haveI : NeZero m' := ⟨by omega⟩
    let ud : (ZMod m')ˣ := ZMod.unitOfCoprime d hcop_dm'
    let un : (ZMod m')ˣ := ZMod.unitOfCoprime n' hcop_nm
    let ruz : (ZMod m')ˣ := un * ud⁻¹
    let r : ℕ := (ruz : ZMod m').val
    have hud : (ud : ZMod m') = (d : ZMod m') := ZMod.coe_unitOfCoprime d hcop_dm'
    have hun : (un : ZMod m') = (n' : ZMod m') := ZMod.coe_unitOfCoprime n' hcop_nm
    have hrval : ((r : ℕ) : ZMod m') = (ruz : ZMod m') := ZMod.natCast_zmod_val _
    have hr_cop : Nat.Coprime r m' := by
      have h1 : IsUnit ((r : ℕ) : ZMod m') := by
        rw [hrval]; exact ⟨ruz, rfl⟩
      exact (ZMod.isUnit_iff_coprime r m').mp h1
    have hmul_iff : ∀ x : ZMod m',
        (d : ZMod m') * x = (n' : ZMod m') ↔ x = (ruz : ZMod m') := by
      intro x
      rw [← hud, ← hun]
      constructor
      · intro hx
        calc x = (((ud⁻¹ : (ZMod m')ˣ) : ZMod m') * (ud : ZMod m')) * x := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
          _ = ((ud⁻¹ : (ZMod m')ˣ) : ZMod m') * ((ud : ZMod m') * x) := by ring
          _ = ((ud⁻¹ : (ZMod m')ˣ) : ZMod m') * (un : ZMod m') := by rw [hx]
          _ = (ruz : ZMod m') := by
              rw [← Units.val_mul]
              congr 1
              exact mul_comm _ _
      · intro hx
        rw [hx]
        simp only [ruz]
        rw [← Units.val_mul]
        congr 1
        rw [← mul_assoc, mul_comm (ud : (ZMod m')ˣ) un, mul_assoc, mul_inv_cancel, mul_one]
    have hstep : ∀ s : ℕ, d * s ≤ n' → (m' ∣ (n' - d * s) ↔ s % m' = r % m') := by
      intro s hle
      have hsub : n' - d * s + d * s = n' := Nat.sub_add_cancel hle
      have h1 : m' ∣ (n' - d * s) ↔ ((n' - d * s : ℕ) : ZMod m') = 0 :=
        (ZMod.natCast_eq_zero_iff (n' - d * s) m').symm
      have h2 : ((n' - d * s : ℕ) : ZMod m') = 0 ↔
          (n' : ZMod m') = (d : ZMod m') * (s : ZMod m') := by
        have ha : ((n' : ℕ) : ZMod m') = (((n' - d * s) + d * s : ℕ) : ZMod m') := by rw [hsub]
        rw [ha, Nat.cast_add, Nat.cast_mul]
        constructor
        · intro hz; rw [hz, zero_add]
        · intro heq
          have := congrArg (fun z => z - (d : ZMod m') * (s : ZMod m')) heq
          simpa [add_sub_cancel_right] using this
      have h3 : (n' : ZMod m') = (d : ZMod m') * (s : ZMod m') ↔
          (s : ZMod m') = (ruz : ZMod m') := by
        rw [eq_comm]
        exact hmul_iff (s : ZMod m')
      have h4 : (s : ZMod m') = (ruz : ZMod m') ↔ s % m' = r % m' := by
        rw [← hrval]
        exact (ZMod.natCast_eq_natCast_iff' s r m')
      rw [h1, h2, h3, h4]
    -- define L,U,W
    set L : ℕ := max 1 (max ((a + h - 1) / h) ((n + 4 * d * h - 1) / (4 * d * h))) with hLdef
    set U : ℕ := min (b / h) (3 * n / (4 * d * h)) with hUdef
    set W : Finset ℕ := (Finset.Icc L U).filter (fun s => s % m' = r % m') with hWdef
    have hL1 : 1 ≤ L := le_max_left _ _
    have hUh : U ≤ 3 * n / (4 * d * h) := min_le_right _ _
    have hUX : (U : ℝ) ≤ Xmax := by
      have hle1 : U ≤ 3 * n / (4 * d) := by
        refine le_trans hUh (Nat.div_le_div_left ?_ (by omega : 0 < 4 * d))
        have h1 : 4 * d * 1 ≤ 4 * d * h := Nat.mul_le_mul_left (4 * d) hh1
        simpa using h1
      calc (U : ℝ) ≤ ((3 * n / (4 * d) : ℕ) : ℝ) := by exact_mod_cast hle1
        _ ≤ (3 : ℝ) * (n:ℝ) / (4 * (d:ℝ)) := by
            have h := Nat.cast_div_le (α := ℝ) (m := 3 * n) (n := 4 * d)
            push_cast at h ⊢
            exact h
        _ ≤ Xmax := hXmax
    have hdivt : ∀ t ∈ (Jset n d a b).filter (fun t => m ∣ n - d * t), h ∣ t := by
      intro t ht
      obtain ⟨htJ, hm⟩ := Finset.mem_filter.mp ht
      simp only [Jset, Finset.mem_filter, Finset.mem_Icc] at htJ
      obtain ⟨⟨ht1, htn⟩, hta, htb, htlo, hthi⟩ := htJ
      have htle : d * t ≤ n := by omega
      have h1 : h ∣ n - d * t := dvd_trans hhdm hm
      have h2 : h ∣ n := hhdn
      have h3 : h ∣ n - (n - d * t) := Nat.dvd_sub h2 h1
      have h4 : n - (n - d * t) = d * t := by omega
      rw [h4] at h3
      exact hhm'.dvd_of_dvd_mul_left h3
    have hmemW : ∀ s, s ∈ W ↔ ((L ≤ s ∧ s ≤ U) ∧ s % m' = r % m') := by
      intro s; simp only [W, Finset.mem_filter, Finset.mem_Icc]
    -- forward map
    have htoW : ∀ t ∈ (Jset n d a b).filter (fun t => m ∣ n - d * t),
        t / h ∈ W := by
      intro t ht
      obtain ⟨htJ, htm⟩ := (Finset.mem_filter.mp ht)
      simp only [Jset, Finset.mem_filter, Finset.mem_Icc] at htJ
      obtain ⟨⟨ht1, htn⟩, hta, htb, htlo, hthi⟩ := htJ
      have hdvd : h ∣ t := hdivt t ht
      have hh : h * (t / h) = t := Nat.mul_div_cancel' hdvd
      have hdtle : d * t ≤ n := by omega
      have hs1 : 1 ≤ t / h := by
        have hle : h ≤ t := Nat.le_of_dvd (by omega) hdvd
        exact Nat.div_pos hle hhpos
      rw [hmemW]
      have hh' : (t / h) * h = t := by rw [mul_comm]; exact hh
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · -- L ≤ t / h
        rw [hLdef]
        refine max_le hs1 (max_le ?_ ?_)
        · rw [Nat.div_le_iff_le_mul hhpos]
          rw [hh']
          omega
        · rw [Nat.div_le_iff_le_mul (by positivity : 0 < 4 * d * h)]
          have e : (t / h) * (4 * d * h) = 4 * (d * t) := by
            rw [show (t / h) * (4 * d * h) = 4 * d * ((t / h) * h) by ring, hh']
            ring
          rw [e]
          omega
      · -- t / h ≤ U
        rw [hUdef]
        refine le_min ?_ ?_
        · rw [Nat.le_div_iff_mul_le hhpos, hh']
          exact htb
        · rw [Nat.le_div_iff_mul_le (by positivity : 0 < 4 * d * h)]
          have e : (t / h) * (4 * d * h) = 4 * (d * t) := by
            rw [show (t / h) * (4 * d * h) = 4 * d * ((t / h) * h) by ring, hh']
            ring
          rw [e]
          exact hthi
      · -- residue
        have hds : d * (t / h) ≤ n' := by
          have h1 : (d * (t / h)) * h ≤ n' * h := by
            have e1 : (d * (t / h)) * h = d * t := by
              rw [mul_assoc, hh']
            have e2 : n' * h = n := by rw [mul_comm]; exact hhnmul
            rw [e1, e2]; exact hdtle
          exact Nat.le_of_mul_le_mul_right h1 hhpos
        have hmdvd' : m' ∣ n' - d * (t / h) := by
          have heq : n - d * t = h * (n' - d * (t / h)) := by
            have e1 : h * (n' - d * (t / h)) = h * n' - h * (d * (t / h)) :=
              Nat.mul_sub_left_distrib h n' (d * (t / h))
            rw [e1, hhnmul]
            have e2 : h * (d * (t / h)) = d * (h * (t / h)) := by ring
            rw [e2, hh]
          have htm' : m ∣ h * (n' - d * (t / h)) := by rw [← heq]; exact htm
          rw [← hhmul] at htm'
          exact (Nat.mul_dvd_mul_iff_left hhpos).mp htm'
        exact (hstep (t / h) hds).mp hmdvd'
    -- reverse map
    have htoS : ∀ s ∈ W, h * s ∈ (Jset n d a b).filter (fun t => m ∣ n - d * t) := by
      intro s hs
      rw [hmemW] at hs
      obtain ⟨⟨hLs, hUs⟩, hmod⟩ := hs
      have hLexp : max 1 (max ((a + h - 1) / h) ((n + 4 * d * h - 1) / (4 * d * h))) ≤ s := by
        rw [← hLdef]; exact hLs
      have hs1 : 1 ≤ s := le_trans (le_max_left _ _) hLexp
      have hc1 : (a + h - 1) / h ≤ s :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLexp
      have hc2 : (n + 4 * d * h - 1) / (4 * d * h) ≤ s :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLexp
      have ha_le : a ≤ h * s := by
        have h1 := (Nat.div_le_iff_le_mul hhpos).mp hc1
        have e : s * h = h * s := Nat.mul_comm s h
        rw [e] at h1
        omega
      have hb_ge : h * s ≤ b := by
        have h1 : s ≤ b / h := le_trans hUs (min_le_left _ _)
        have h2 := (Nat.le_div_iff_mul_le hhpos).mp h1
        rwa [mul_comm s h] at h2
      have hn_le : n ≤ 4 * (d * (h * s)) := by
        have h1 := (Nat.div_le_iff_le_mul (by positivity : 0 < 4 * d * h)).mp hc2
        have e : s * (4 * d * h) = 4 * (d * (h * s)) := by ring
        rw [e] at h1
        have e1 : n + (4 * d * h - 1) = n + 4 * d * h - 1 := by
          rw [Nat.add_sub_assoc h4dh1]
        have e2 : 4 * (d * (h * s)) + (4 * d * h - 1) = 4 * (d * (h * s)) + 4 * d * h - 1 := by
          rw [Nat.add_sub_assoc h4dh1]
        have h1' : n + (4 * d * h - 1) ≤ 4 * (d * (h * s)) + (4 * d * h - 1) := by
          rw [e1, e2]; exact h1
        exact Nat.le_of_add_le_add_right h1'
      have h3n : 4 * (d * (h * s)) ≤ 3 * n := by
        have h1 : s ≤ 3 * n / (4 * d * h) := le_trans hUs (min_le_right _ _)
        have h2 := (Nat.le_div_iff_mul_le (by positivity : 0 < 4 * d * h)).mp h1
        have e : s * (4 * d * h) = 4 * (d * (h * s)) := by ring
        rwa [e] at h2
      have htsn : h * s ≤ n := by
        have hmul : 1 * (h * s) ≤ d * (h * s) := Nat.mul_le_mul_right (h * s) hd
        rw [one_mul] at hmul
        have h4 : 4 * (h * s) ≤ 4 * (d * (h * s)) := Nat.mul_le_mul_left 4 hmul
        have h5 : 4 * (h * s) ≤ 3 * n := le_trans h4 h3n
        omega
      have hmemJ : h * s ∈ Jset n d a b := by
        rw [Jset, Finset.mem_filter, Finset.mem_Icc]
        have h1s : 1 ≤ h * s := by
          have := Nat.mul_pos hhpos (by omega : 0 < s)
          omega
        exact ⟨⟨h1s, htsn⟩, ha_le, hb_ge, hn_le, h3n⟩
      refine Finset.mem_filter.mpr ⟨hmemJ, ?_⟩
      have hds : d * s ≤ n' := by
        have h1 : d * s * h ≤ n' * h := by
          have e1 : d * s * h = d * (h * s) := by ring
          have e2 : n' * h = n := by rw [mul_comm]; exact hhnmul
          rw [e1, e2]
          omega
        exact Nat.le_of_mul_le_mul_right h1 hhpos
      have hmdvd : m' ∣ n' - d * s := (hstep s hds).mpr hmod
      have heq : n - d * (h * s) = h * (n' - d * s) := by
        have e1 : h * (n' - d * s) = h * n' - h * (d * s) :=
          Nat.mul_sub_left_distrib h n' (d * s)
        rw [e1, hhnmul]
        have e2 : h * (d * s) = d * (h * s) := by ring
        rw [e2]
      rw [heq, ← hhmul]
      exact (Nat.mul_dvd_mul_iff_left hhpos).mpr hmdvd
    have hSeq : (Jset n d a b).filter (fun t => m ∣ n - d * t) = W.image (fun s => h * s) := by
      ext t
      constructor
      · intro ht
        have hdvd := hdivt t ht
        exact Finset.mem_image.mpr ⟨t / h, htoW t ht, Nat.mul_div_cancel' hdvd⟩
      · intro ht
        obtain ⟨s, hsW, hst⟩ := Finset.mem_image.mp ht
        rw [← hst]
        exact htoS s hsW
    have hinj : Set.InjOn (fun s => h * s) (W : Set ℕ) := by
      intro a1 _ a2 _ he
      exact Nat.eq_of_mul_eq_mul_left hhpos he
    have hsum1 : ∑ t ∈ (Jset n d a b).filter (fun t => m ∣ n - d * t), liR t
        = ∑ s ∈ W, liR (h * s) := by
      rw [hSeq, Finset.sum_image hinj]
    have hsum2 : ∑ s ∈ W, liR (h * s) = liR h * ∑ s ∈ W, liR s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs1 : 1 ≤ s := by
        rw [hmemW] at hs; exact le_trans hL1 hs.1.1
      exact liR_mul hh1 hs1
    have hm'Q : (m' : ℝ) ≤ Qmax := by
      have h1 : m' ≤ m := by rw [hm'def]; exact Nat.div_le_self m h
      exact le_trans (by exact_mod_cast h1) hmQ
    have hWb := ap_interval_general hAP hC hK hx0 hXmaxnn hQmax (q := m') (r := r)
      hm'1 hm'Q hL1 hUX
    calc |∑ t ∈ (Jset n d a b).filter (fun t => m ∣ n - d * t), liR t|
        = |liR h * ∑ s ∈ W, liR s| := by rw [hsum1, hsum2]
      _ = |liR h| * |∑ s ∈ W, liR s| := abs_mul _ _
      _ = |∑ s ∈ W, liR s| := by rw [abs_liR_eq_one, one_mul]
      _ ≤ 2 * (K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
          + max x0 (Qmax + 1)) := hWb

lemma log_sub_telescope (m : ℕ) (hm : 1 ≤ m) :
    Real.log (m : ℝ) = ∑ j ∈ Finset.Icc 1 (m - 1),
      (Real.log ((j + 1 : ℕ) : ℝ) - Real.log ((j : ℕ) : ℝ)) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
      have h3 : ((m + 1 - 1 : ℕ)) = m := Nat.add_sub_cancel m 1
      rw [h3]
      have h1 : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have h2 : m ∉ Finset.Icc 1 (m - 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [h1, Finset.sum_insert h2]
      rw [← ih]
      push_cast
      ring

lemma dlog_nonneg (j : ℕ) (hj : 1 ≤ j) :
    0 ≤ Real.log ((j + 1 : ℕ) : ℝ) - Real.log ((j : ℕ) : ℝ) := by
  have h1 : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
  have hjpos : (0:ℝ) < (j:ℝ) := by linarith
  have hle : (j:ℝ) ≤ ((j+1:ℕ):ℝ) := by push_cast; linarith
  have := Real.log_le_log hjpos hle
  linarith

lemma Bk_bound {C K x0 Xmax Qmax : ℝ} (hAP : APHyp C K x0) (hC : 0 < C)
    (hK : 0 < K) (hx0 : Real.exp 2 ≤ x0) (hQmax : (1 : ℝ) ≤ Qmax)
    {n d a b : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hcop : Nat.Coprime d n)
    (hXmax : 3 * (n:ℝ) / (4 * (d:ℝ)) ≤ Xmax)
    {k : ℕ} (hk1 : 1 ≤ k) (hkQ : (k : ℝ) ≤ Qmax) :
    |∑ t ∈ (Jset n d a b).filter (fun t => k ∣ n - d * t),
        liR t * Real.log (((n - d * t)/k : ℕ) : ℝ)|
      ≤ 2 * (K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
        + max x0 (Qmax + 1)) * Real.log (n : ℝ) := by
  set E0v : ℝ := K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
    + max x0 (Qmax + 1) with hE0v
  have hXmaxnn : 0 ≤ Xmax := le_trans (by positivity) hXmax
  set Tk : Finset ℕ := (Jset n d a b).filter (fun t => k ∣ n - d * t) with hTk
  have hmt : ∀ t ∈ Tk, 1 ≤ (n - d * t) / k := by
    intro t ht
    obtain ⟨htJ, hkt⟩ := Finset.mem_filter.mp ht
    simp only [Jset, Finset.mem_filter, Finset.mem_Icc] at htJ
    obtain ⟨⟨ht1, htn⟩, hta, htb, htlo, hthi⟩ := htJ
    have hdtle : d * t ≤ n := by omega
    have hpos : 0 < n - d * t := by omega
    have hle := Nat.le_of_dvd hpos hkt
    exact Nat.div_pos hle (by omega)
  have hUj : ∀ j : ℕ,
      (Tk.filter (fun t => j ≤ (n - d * t)/k - 1))
        = (Jset n d a (min b ((n - k*(j+1))/d))).filter (fun t => k ∣ n - d * t) := by
    intro j
    ext t
    simp only [Tk, Finset.mem_filter, Jset, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨ht1, htn⟩, hta, htb, htlo, hthi⟩, hkt⟩, hj⟩
      have hdtle : d * t ≤ n := by omega
      have hpos : 0 < n - d * t := by omega
      have hm1 : 1 ≤ (n - d * t) / k := by
        exact Nat.div_pos (Nat.le_of_dvd hpos hkt) (by omega)
      have hj' : j + 1 ≤ (n - d * t) / k := by omega
      have hmul : (j + 1) * k ≤ n - d * t := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp hj'
      have hmul' : k * (j + 1) ≤ n - d * t := by rw [mul_comm]; exact hmul
      have hle1 : t ≤ (n - k * (j + 1)) / d := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < d)]
        have : t * d = d * t := Nat.mul_comm t d
        omega
      refine ⟨⟨⟨ht1, htn⟩, hta, ?_, htlo, hthi⟩, hkt⟩
      exact le_min htb hle1
    · rintro ⟨⟨⟨ht1, htn⟩, hta, htb, htlo, hthi⟩, hkt⟩
      have htb' : t ≤ min b ((n - k * (j + 1)) / d) := htb
      have h1 : t ≤ b := le_trans htb' (min_le_left _ _)
      have h2 : t ≤ (n - k * (j + 1)) / d := le_trans htb' (min_le_right _ _)
      have hdtle : d * t ≤ n := by omega
      have hpos : 0 < n - d * t := by omega
      have hm1 : 1 ≤ (n - d * t) / k :=
        Nat.div_pos (Nat.le_of_dvd hpos hkt) (by omega)
      have hmul : t * d ≤ n - k * (j + 1) := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp h2
      have hmul' : k * (j + 1) ≤ n - d * t := by
        have : t * d = d * t := Nat.mul_comm t d
        omega
      have hj' : j + 1 ≤ (n - d * t) / k := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr (by
        rw [mul_comm]; exact hmul')
      refine ⟨⟨⟨⟨ht1, htn⟩, hta, h1, htlo, hthi⟩, hkt⟩, ?_⟩
      omega
  -- layer expansion
  have hlayer : ∀ t ∈ Tk,
      liR t * Real.log (((n - d * t)/k : ℕ) : ℝ)
        = ∑ j ∈ Finset.Icc 1 (n - 1),
            if j ≤ (n - d * t)/k - 1 then liR t * (Real.log ((j+1:ℕ):ℝ) - Real.log ((j:ℕ):ℝ)) else 0 := by
    intro t ht
    have hm1 := hmt t ht
    obtain ⟨htJ, hkt⟩ := Finset.mem_filter.mp ht
    simp only [Jset, Finset.mem_filter, Finset.mem_Icc] at htJ
    obtain ⟨⟨ht1, htn⟩, hta, htb, htlo, hthi⟩ := htJ
    have hdtle : d * t ≤ n := by omega
    have hdivle : (n - d * t)/k ≤ n := by
      have h1 : (n - d * t)/k ≤ n - d * t := Nat.div_le_self _ _
      omega
    rw [log_sub_telescope ((n - d * t)/k) hm1, Finset.mul_sum]
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  -- swap sums
  have hswap :
      ∑ t ∈ Tk, liR t * Real.log (((n - d * t)/k : ℕ) : ℝ)
        = ∑ j ∈ Finset.Icc 1 (n - 1),
            (Real.log ((j+1:ℕ):ℝ) - Real.log ((j:ℕ):ℝ)) *
              (∑ t ∈ Tk.filter (fun t => j ≤ (n - d * t)/k - 1), liR t) := by
    calc ∑ t ∈ Tk, liR t * Real.log (((n - d * t)/k : ℕ) : ℝ)
        = ∑ t ∈ Tk, ∑ j ∈ Finset.Icc 1 (n - 1),
            (if j ≤ (n - d * t)/k - 1 then liR t * (Real.log ((j+1:ℕ):ℝ) - Real.log ((j:ℕ):ℝ)) else 0) :=
          Finset.sum_congr rfl hlayer
      _ = ∑ j ∈ Finset.Icc 1 (n - 1), ∑ t ∈ Tk,
            (if j ≤ (n - d * t)/k - 1 then liR t * (Real.log ((j+1:ℕ):ℝ) - Real.log ((j:ℕ):ℝ)) else 0) :=
          Finset.sum_comm
      _ = ∑ j ∈ Finset.Icc 1 (n - 1),
            (Real.log ((j+1:ℕ):ℝ) - Real.log ((j:ℕ):ℝ)) *
              (∑ t ∈ Tk.filter (fun t => j ≤ (n - d * t)/k - 1), liR t) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hR : (Real.log ((j+1:ℕ):ℝ) - Real.log ((j:ℕ):ℝ)) *
              (∑ t ∈ Tk.filter (fun t => j ≤ (n - d * t)/k - 1), liR t)
              = ∑ t ∈ Tk, if j ≤ (n - d * t)/k - 1 then
                  (Real.log ((j+1:ℕ):ℝ) - Real.log ((j:ℕ):ℝ)) * liR t else 0 := by
            rw [Finset.mul_sum, Finset.sum_filter]
          rw [hR]
          refine Finset.sum_congr rfl fun t ht => ?_
          by_cases hc : j ≤ (n - d * t)/k - 1
          · simp [hc]; ring
          · simp [hc]
  rw [hswap]
  have hbound : ∀ j ∈ Finset.Icc 1 (n - 1),
      |(Real.log ((j+1:ℕ):ℝ) - Real.log ((j:ℕ):ℝ)) *
        (∑ t ∈ Tk.filter (fun t => j ≤ (n - d * t)/k - 1), liR t)|
        ≤ (Real.log ((j+1:ℕ):ℝ) - Real.log ((j:ℕ):ℝ)) * (2 * E0v) := by
    intro j hj
    rw [abs_mul, abs_of_nonneg (dlog_nonneg j (Finset.mem_Icc.mp hj).1)]
    have h1 : |∑ t ∈ Tk.filter (fun t => j ≤ (n - d * t)/k - 1), liR t| ≤ 2 * E0v := by
      rw [hUj j]
      exact Jset_ap_bound hAP hC hK hx0 hQmax hn hd hcop hk1 hkQ hXmax
    exact mul_le_mul_of_nonneg_left h1 (dlog_nonneg j (Finset.mem_Icc.mp hj).1)
  calc |∑ j ∈ Finset.Icc 1 (n - 1),
          (Real.log ((j+1:ℕ):ℝ) - Real.log ((j:ℕ):ℝ)) *
            (∑ t ∈ Tk.filter (fun t => j ≤ (n - d * t)/k - 1), liR t)|
      ≤ ∑ j ∈ Finset.Icc 1 (n - 1),
          (Real.log ((j+1:ℕ):ℝ) - Real.log ((j:ℕ):ℝ)) * (2 * E0v) :=
        Finset.abs_sum_le_sum_abs _ _ |>.trans (Finset.sum_le_sum hbound)
    _ = 2 * E0v * Real.log (n : ℝ) := by
        rw [← Finset.sum_mul, ← log_sub_telescope n hn]
        ring


lemma SumA_eq (n d a b c : ℕ) (hc : 1 ≤ c) :
    (∑ t ∈ Jset n d a b, liR t *
        (∑ k ∈ Finset.Icc 1 c,
          if k ∣ n - d * t then muR k * Real.log (((n - d * t)/k : ℕ) : ℝ) else 0))
      = ∑ k ∈ Finset.Icc 1 c, muR k *
          (∑ t ∈ (Jset n d a b).filter (fun t => k ∣ n - d * t),
            liR t * Real.log (((n - d * t)/k : ℕ) : ℝ)) := by
  calc (∑ t ∈ Jset n d a b, liR t *
        (∑ k ∈ Finset.Icc 1 c,
          if k ∣ n - d * t then muR k * Real.log (((n - d * t)/k : ℕ) : ℝ) else 0))
      = ∑ t ∈ Jset n d a b, ∑ k ∈ Finset.Icc 1 c,
          (if k ∣ n - d * t then muR k * (liR t * Real.log (((n - d * t)/k : ℕ) : ℝ)) else 0) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        by_cases h1 : k ∣ n - d * t <;> simp [h1]
        ring
    _ = ∑ k ∈ Finset.Icc 1 c, ∑ t ∈ Jset n d a b,
          (if k ∣ n - d * t then muR k * (liR t * Real.log (((n - d * t)/k : ℕ) : ℝ)) else 0) :=
        Finset.sum_comm
    _ = ∑ k ∈ Finset.Icc 1 c, muR k *
          (∑ t ∈ (Jset n d a b).filter (fun t => k ∣ n - d * t),
            liR t * Real.log (((n - d * t)/k : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mul_sum, Finset.sum_filter]

lemma SumB_eq (n d a b c : ℕ) :
    (∑ t ∈ Jset n d a b, liR t *
        (∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
          if k * e ∣ n - d * t then muR k * vmR e else 0))
      = ∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
          (muR k * vmR e) *
            (∑ t ∈ (Jset n d a b).filter (fun t => k * e ∣ n - d * t), liR t) := by
  calc (∑ t ∈ Jset n d a b, liR t *
        (∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
          if k * e ∣ n - d * t then muR k * vmR e else 0))
      = ∑ t ∈ Jset n d a b, ∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
          (if k * e ∣ n - d * t then (muR k * vmR e) * liR t else 0) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        by_cases h1 : k * e ∣ n - d * t <;> simp [h1]
        ring
    _ = ∑ k ∈ Finset.Icc 1 c, ∑ t ∈ Jset n d a b, ∑ e ∈ Finset.Icc 1 c,
          (if k * e ∣ n - d * t then (muR k * vmR e) * liR t else 0) :=
        Finset.sum_comm
    _ = ∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c, ∑ t ∈ Jset n d a b,
          (if k * e ∣ n - d * t then (muR k * vmR e) * liR t else 0) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        exact Finset.sum_comm
    _ = ∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
          (muR k * vmR e) *
            (∑ t ∈ (Jset n d a b).filter (fun t => k * e ∣ n - d * t), liR t) := by
        refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun e he => ?_
        rw [Finset.mul_sum, Finset.sum_filter]


lemma main_bound_step {C K x0 Xmax Qmax : ℝ} (hAP : APHyp C K x0) (hC : 0 < C)
    (hK : 0 < K) (hx0 : Real.exp 2 ≤ x0) (hQmax : (1 : ℝ) ≤ Qmax)
    {n d c a b : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hcop : Nat.Coprime d n)
    (hc : 1 ≤ c) (hcQ : (c:ℝ)^2 ≤ Qmax)
    (hXmax : 3 * (n:ℝ) / (4 * (d:ℝ)) ≤ Xmax) :
    |∑ t ∈ Jset n d a b, liR t * Sfun c (n - d * t)|
      ≤ 2 * (K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
          + max x0 (Qmax + 1))
        * ((c:ℝ) * Real.log (n:ℝ) + (c:ℝ)^2 * Real.log (c:ℝ)) := by
  set E0v : ℝ := K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
    + max x0 (Qmax + 1) with hE0v
  -- split
  have hsplit : ∀ t ∈ Jset n d a b, 1 ≤ n - d * t := by
    intro t ht
    simp only [Jset, Finset.mem_filter, Finset.mem_Icc] at ht
    obtain ⟨⟨ht1, htn⟩, hta, htb, htlo, hthi⟩ := ht
    omega
  have hS : ∑ t ∈ Jset n d a b, liR t * Sfun c (n - d * t)
      = (∑ t ∈ Jset n d a b, liR t *
            (∑ k ∈ Finset.Icc 1 c,
              if k ∣ n - d * t then muR k * Real.log (((n - d * t)/k : ℕ) : ℝ) else 0))
        - (∑ t ∈ Jset n d a b, liR t *
            (∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
              if k * e ∣ n - d * t then muR k * vmR e else 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Sfun_expand c (n - d * t) (hsplit t ht)]
    ring
  have hA : |∑ t ∈ Jset n d a b, liR t *
        (∑ k ∈ Finset.Icc 1 c,
          if k ∣ n - d * t then muR k * Real.log (((n - d * t)/k : ℕ) : ℝ) else 0)|
      ≤ 2 * E0v * (c:ℝ) * Real.log (n:ℝ) := by
    rw [SumA_eq n d a b c hc]
    have hcard : (Finset.Icc 1 c).card = c := by rw [Nat.card_Icc]; omega
    calc |∑ k ∈ Finset.Icc 1 c, muR k *
          (∑ t ∈ (Jset n d a b).filter (fun t => k ∣ n - d * t),
            liR t * Real.log (((n - d * t)/k : ℕ) : ℝ))|
        ≤ ∑ k ∈ Finset.Icc 1 c, |muR k *
          (∑ t ∈ (Jset n d a b).filter (fun t => k ∣ n - d * t),
            liR t * Real.log (((n - d * t)/k : ℕ) : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 c, (2 * E0v * Real.log (n:ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [abs_mul]
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkc : k ≤ c := (Finset.mem_Icc.mp hk).2
          have hkr : (k:ℝ) ≤ Qmax := by
            have h1 : (k:ℝ) ≤ (c:ℝ) := by exact_mod_cast hkc
            have h2 : (1:ℝ) ≤ (c:ℝ) := by exact_mod_cast hc
            have h3 : (c:ℝ) ≤ (c:ℝ)^2 := by nlinarith
            exact le_trans h1 (le_trans h3 hcQ)
          have hB := Bk_bound hAP hC hK hx0 hQmax (a := a) (b := b) hn hd hcop hXmax hk1 hkr
          have hmu := abs_muR_le_one k
          calc |muR k| * |∑ t ∈ (Jset n d a b).filter (fun t => k ∣ n - d * t),
                  liR t * Real.log (((n - d * t)/k : ℕ) : ℝ)|
              ≤ 1 * (2 * E0v * Real.log (n:ℝ)) :=
                mul_le_mul hmu hB (abs_nonneg _) (by norm_num)
            _ = 2 * E0v * Real.log (n:ℝ) := by ring
      _ = (c:ℝ) * (2 * E0v * Real.log (n:ℝ)) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ = 2 * E0v * (c:ℝ) * Real.log (n:ℝ) := by ring
  have hB : |∑ t ∈ Jset n d a b, liR t *
        (∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
          if k * e ∣ n - d * t then muR k * vmR e else 0)|
      ≤ 2 * E0v * (c:ℝ)^2 * Real.log (c:ℝ) := by
    rw [SumB_eq n d a b c]
    have hcard : (Finset.Icc 1 c).card = c := by rw [Nat.card_Icc]; omega
    have hlam : (∑ e ∈ Finset.Icc 1 c, vmR e) ≤ (c:ℝ) * Real.log (c:ℝ) := by
      have h1 : ∀ e ∈ Finset.Icc 1 c, vmR e ≤ Real.log (c:ℝ) := by
        intro e he
        obtain ⟨he1, he2⟩ := Finset.mem_Icc.mp he
        have hlog := ArithmeticFunction.vonMangoldt_le_log (n := e)
        have hle : Real.log (e:ℝ) ≤ Real.log (c:ℝ) :=
          Real.log_le_log (by exact_mod_cast (show 0 < e by omega)) (by exact_mod_cast he2)
        exact le_trans hlog hle
      calc ∑ e ∈ Finset.Icc 1 c, vmR e ≤ ∑ _e ∈ Finset.Icc 1 c, Real.log (c:ℝ) :=
            Finset.sum_le_sum h1
        _ = (c:ℝ) * Real.log (c:ℝ) := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have hInner : ∀ k ∈ Finset.Icc 1 c, ∀ e ∈ Finset.Icc 1 c,
        |(muR k * vmR e) *
            (∑ t ∈ (Jset n d a b).filter (fun t => k * e ∣ n - d * t), liR t)|
          ≤ vmR e * (2 * E0v) := by
      intro k hk e he
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkc : k ≤ c := (Finset.mem_Icc.mp hk).2
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
      have hec : e ≤ c := (Finset.mem_Icc.mp he).2
      have hvmn : 0 ≤ vmR e := ArithmeticFunction.vonMangoldt_nonneg
      have hke1 : 1 ≤ k * e := Nat.mul_pos (by omega) (by omega) |> Nat.succ_le_of_lt
      have hkeQ : ((k * e : ℕ) : ℝ) ≤ Qmax := by
        have h1 : k * e ≤ c * c := Nat.mul_le_mul hkc hec
        have h2 : ((k * e : ℕ) : ℝ) ≤ ((c:ℝ))^2 := by
          have h3 := (Nat.cast_le (α := ℝ)).mpr h1
          push_cast at h3 ⊢
          simpa [sq] using h3
        exact le_trans h2 hcQ
      have hB := Jset_ap_bound hAP hC hK hx0 hQmax hn hd hcop hke1 hkeQ hXmax (a := a) (b := b)
      have hmu := abs_muR_le_one k
      have h1 : |muR k| * |vmR e| ≤ 1 * vmR e := by
        rw [abs_of_nonneg hvmn]
        exact mul_le_mul_of_nonneg_right hmu hvmn
      rw [abs_mul, abs_mul]
      calc |muR k| * |vmR e| *
            |∑ t ∈ (Jset n d a b).filter (fun t => k * e ∣ n - d * t), liR t|
          ≤ (1 * vmR e) * (2 * E0v) :=
            mul_le_mul h1 hB (abs_nonneg _) (by nlinarith [hvmn])
        _ = vmR e * (2 * E0v) := by ring
    calc |∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
          (muR k * vmR e) *
            (∑ t ∈ (Jset n d a b).filter (fun t => k * e ∣ n - d * t), liR t)|
        ≤ ∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
            |(muR k * vmR e) *
              (∑ t ∈ (Jset n d a b).filter (fun t => k * e ∣ n - d * t), liR t)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          exact Finset.sum_le_sum fun k hk => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c, vmR e * (2 * E0v) :=
          Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun e he => hInner k hk e he
      _ = (c:ℝ) * (2 * E0v) * (∑ e ∈ Finset.Icc 1 c, vmR e) := by
          rw [Finset.sum_comm]
          have h2 : ∀ e ∈ Finset.Icc 1 c,
              (∑ k ∈ Finset.Icc 1 c, vmR e * (2 * E0v)) = (c:ℝ) * (vmR e * (2 * E0v)) := by
            intro e he
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
          rw [Finset.sum_congr rfl h2]
          rw [← Finset.mul_sum, ← Finset.sum_mul]
          ring
      _ ≤ (c:ℝ) * (2 * E0v) * ((c:ℝ) * Real.log (c:ℝ)) := by
          refine mul_le_mul_of_nonneg_left hlam ?_
          have h1 : (0:ℝ) ≤ (c:ℝ) := by positivity
          have h2 : 0 ≤ (2 * E0v) := by
            have h3 : 0 ≤ K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2)) := by
              have h4 : 0 ≤ Real.sqrt Xmax := Real.sqrt_nonneg _
              have h5 : 0 < Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2) := Real.exp_pos _
              positivity
            have hx0nn : 0 ≤ x0 := le_trans (by positivity) hx0
            have h6 : 0 ≤ max x0 (Qmax + 1) := le_trans hx0nn (le_max_left _ _)
            linarith
          positivity
      _ = 2 * E0v * (c:ℝ)^2 * Real.log (c:ℝ) := by ring
  rw [hS]
  calc |(∑ t ∈ Jset n d a b, liR t *
          (∑ k ∈ Finset.Icc 1 c,
            if k ∣ n - d * t then muR k * Real.log (((n - d * t)/k : ℕ) : ℝ) else 0))
        - (∑ t ∈ Jset n d a b, liR t *
          (∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
            if k * e ∣ n - d * t then muR k * vmR e else 0))|
      ≤ |∑ t ∈ Jset n d a b, liR t *
          (∑ k ∈ Finset.Icc 1 c,
            if k ∣ n - d * t then muR k * Real.log (((n - d * t)/k : ℕ) : ℝ) else 0)|
        + |∑ t ∈ Jset n d a b, liR t *
          (∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
            if k * e ∣ n - d * t then muR k * vmR e else 0)| := abs_sub _ _
    _ ≤ 2 * E0v * (c:ℝ) * Real.log (n:ℝ) + 2 * E0v * (c:ℝ)^2 * Real.log (c:ℝ) := add_le_add hA hB
    _ = 2 * E0v * ((c:ℝ) * Real.log (n:ℝ) + (c:ℝ)^2 * Real.log (c:ℝ)) := by ring


lemma eventually_log_pow_le_rpow (A : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ A ≤ x ^ c := by
  rcases Nat.eq_zero_or_pos A with hA | hApos
  · subst hA
    filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with x hx
    simp only [pow_zero]
    exact Real.one_le_rpow hx (le_of_lt hc)
  · set r : ℝ := c / (A:ℝ) with hr
    have hAposR : (0:ℝ) < (A:ℝ) := by exact_mod_cast hApos
    have hrpos : 0 < r := div_pos hc hAposR
    have hlittle := isLittleO_log_rpow_atTop hrpos
    have hev : ∀ᶠ x : ℝ in Filter.atTop, ‖Real.log x‖ ≤ ‖x ^ r‖ := hlittle.eventuallyLE
    filter_upwards [hev, Filter.eventually_ge_atTop (1:ℝ)] with x hx hx1
    have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1
    rw [Real.norm_eq_abs, abs_of_nonneg hlogx] at hx
    have hxr : 0 ≤ x ^ r := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_eq_abs, abs_of_nonneg hxr] at hx
    calc (Real.log x) ^ A ≤ (x ^ r) ^ A := pow_le_pow_left₀ hlogx hx A
      _ = x ^ (r * (A:ℝ)) := by
          rw [← Real.rpow_natCast (x ^ r) A, ← Real.rpow_mul (by linarith)]
      _ = x ^ c := by
          congr 1
          simp only [hr]
          field_simp

lemma eventually_exp_sqrt_log_le_rpow {C : ℝ} (hC : 0 < C) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.exp (C * Real.sqrt (Real.log x)) ≤ x ^ c := by
  have hCp : 0 < C / c := div_pos hC hc
  set t0 : ℝ := (C / c) ^ 2 with ht0
  have ht0pos : (0:ℝ) < t0 := by rw [ht0]; positivity
  filter_upwards [Filter.eventually_ge_atTop (Real.exp t0)] with x hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlog : t0 ≤ Real.log x := by
    have h1 := Real.log_le_log (Real.exp_pos t0) hx
    rwa [Real.log_exp] at h1
  have hlogpos : 0 < Real.log x := lt_of_lt_of_le ht0pos hlog
  have hsq : C / c ≤ Real.sqrt (Real.log x) := by
    have h2 : Real.sqrt t0 ≤ Real.sqrt (Real.log x) := Real.sqrt_le_sqrt hlog
    have h3 : Real.sqrt t0 = C / c := by
      rw [ht0, Real.sqrt_sq (by positivity)]
    rwa [h3] at h2
  have hmul : C ≤ c * Real.sqrt (Real.log x) := by
    have := mul_le_mul_of_nonneg_left hsq (le_of_lt hc)
    rwa [mul_div_cancel₀ _ (ne_of_gt hc)] at this
  have hsq2 : Real.sqrt (Real.log x) * Real.sqrt (Real.log x) = Real.log x :=
    Real.mul_self_sqrt (le_of_lt hlogpos)
  have hstep : C * Real.sqrt (Real.log x) ≤ c * Real.log x := by
    calc C * Real.sqrt (Real.log x) ≤ (c * Real.sqrt (Real.log x)) * Real.sqrt (Real.log x) := by
          exact mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg _)
      _ = c * Real.log x := by rw [mul_assoc, hsq2]
  calc Real.exp (C * Real.sqrt (Real.log x)) ≤ Real.exp (c * Real.log x) := Real.exp_le_exp.mpr hstep
    _ = x ^ c := by
        rw [Real.rpow_def_of_pos hxpos, mul_comm]


theorem mv05_of_AP {C K x0 : ℝ} (hAP : APHyp C K x0) (hC : 0 < C) (hK : 0 < K)
    (hx0 : Real.exp 2 ≤ x0) :
    (∀ A : ℕ, ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, 1025 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∀ d : ℕ, 1 ≤ d → d^5 ≤ 8^5*n^3 → Nat.Coprime d n →
      ∀ c : ℕ, 1 ≤ c → d*c^5 ≤ n → ∀ a b : ℕ,
      |∑ t ∈ Jset n d a b, liR t * Sfun c (n-d*t)| <
        ε * ((n:ℝ)/d) / (Real.log n)^A) := by
  intro A ε hε
  -- eventually conditions
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, K ≤ (n:ℝ)^(1/100:ℝ) / 8^(1/40:ℝ) := by
    have ht : Filter.Tendsto (fun n : ℕ => (n:ℝ)^(1/100:ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (Filter.eventually_ge_atTop (K * 8^(1/40:ℝ)))] with n hn
    rw [le_div_iff₀ (by positivity)]
    exact hn
  have h2 : ∀ᶠ n : ℕ in Filter.atTop,
      (2/5:ℝ) * Real.log (n:ℝ) - Real.log 8 ≥ (40*C/Real.log 2)^2 := by
    have hlog : Filter.Tendsto (fun n : ℕ => Real.log (n:ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hthr : ∀ᶠ n : ℕ in Filter.atTop,
        (5/2:ℝ) * ((40*C/Real.log 2)^2 + Real.log 8) ≤ Real.log (n:ℝ) :=
      hlog.eventually (Filter.eventually_ge_atTop _)
    filter_upwards [hthr] with n hn
    nlinarith [hn]
  have h3 : ∀ᶠ n : ℕ in Filter.atTop, x0 ≤ (n:ℝ)^(11/50:ℝ) / 8^(11/20:ℝ) := by
    have ht : Filter.Tendsto (fun n : ℕ => (n:ℝ)^(11/50:ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 11/50)).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (Filter.eventually_ge_atTop (x0 * 8^(11/20:ℝ)))] with n hn
    rw [le_div_iff₀ (by positivity)]
    exact hn
  have h4 : ∀ᶠ n : ℕ in Filter.atTop,
      16 * 8^(1/20:ℝ) * (Real.log (n:ℝ))^(A+1) < ε * (n:ℝ)^(1/50:ℝ) := by
    have hlogp : ∀ᶠ n : ℕ in Filter.atTop, (Real.log (n:ℝ))^(A+1) ≤ (n:ℝ)^(1/100:ℝ) :=
      tendsto_natCast_atTop_atTop.eventually
        (eventually_log_pow_le_rpow (A+1) (by norm_num : (0:ℝ) < 1/100))
    have ht : Filter.Tendsto (fun n : ℕ => (n:ℝ)^(1/100:ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).comp tendsto_natCast_atTop_atTop
    have hbig : ∀ᶠ n : ℕ in Filter.atTop,
        16 * 8^(1/20:ℝ) / ε < (n:ℝ)^(1/100:ℝ) :=
      ht.eventually (Filter.eventually_gt_atTop _)
    filter_upwards [hlogp, hbig, Filter.eventually_ge_atTop (1:ℕ)] with n hn hb hn1
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hnn : (0:ℝ) ≤ (n:ℝ)^(1/100:ℝ) := Real.rpow_nonneg (le_of_lt hn0) _
    have hcpos : (0:ℝ) < 16 * 8^(1/20:ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hn hcpos.le
    have hmul2 : 16 * 8^(1/20:ℝ) * (n:ℝ)^(1/100:ℝ) < ε * (n:ℝ)^(1/100:ℝ) * (n:ℝ)^(1/100:ℝ) := by
      have h1' : 16 * 8^(1/20:ℝ) < ε * (n:ℝ)^(1/100:ℝ) := by
        have hm := mul_lt_mul_of_pos_left hb hε
        have heq : ε * (16 * 8^(1/20:ℝ) / ε) = 16 * 8^(1/20:ℝ) := by
          field_simp
        rwa [heq] at hm
      exact mul_lt_mul_of_pos_right h1' (Real.rpow_pos_of_pos hn0 _)
    have hcomb : (n:ℝ)^(1/100:ℝ) * (n:ℝ)^(1/100:ℝ) = (n:ℝ)^(1/50:ℝ) := by
      rw [← Real.rpow_add hn0]; norm_num
    have hR : ε * (n:ℝ)^(1/100:ℝ) * (n:ℝ)^(1/100:ℝ) = ε * (n:ℝ)^(1/50:ℝ) := by
      rw [mul_assoc, hcomb]
    rw [hR] at hmul2
    exact lt_of_le_of_lt hmul hmul2
  have hEv : ∀ᶠ n : ℕ in Filter.atTop,
      (K ≤ (n:ℝ)^(1/100:ℝ) / 8^(1/40:ℝ)) ∧
      ((2/5:ℝ) * Real.log (n:ℝ) - Real.log 8 ≥ (40*C/Real.log 2)^2) ∧
      (x0 ≤ (n:ℝ)^(11/50:ℝ) / 8^(11/20:ℝ)) ∧
      (16 * 8^(1/20:ℝ) * (Real.log (n:ℝ))^(A+1) < ε * (n:ℝ)^(1/50:ℝ)) := by
    filter_upwards [h1, h2, h3, h4] with n h1n h2n h3n h4n
    exact ⟨h1n, h2n, h3n, h4n⟩
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨N0, hN0⟩ := hEv
  refine ⟨max 1025 N0, le_max_left _ _, fun n hn => ?_⟩
  have hn1025 : 1025 ≤ n := le_trans (le_max_left _ _) hn
  have hnN0 : N0 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hKb, hlogb, hx0b, hfin⟩ := hN0 n hnN0
  intro d hd hd5 hcop c hc hdc5 a b
  set T : ℝ := (n:ℝ) with hT
  set N : ℝ := T / (d:ℝ) with hN
  have hTge : (1025:ℝ) ≤ T := by rw [hT]; exact_mod_cast hn1025
  have hTpos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hdpos : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  -- d ≤ 8 T^{3/5}
  have hd_le : (d:ℝ) ≤ 8 * T^(3/5:ℝ) := by
    have hd5R : (d:ℝ)^(5:ℝ) ≤ (8:ℝ)^(5:ℝ) * T^(3:ℝ) := by
      have h : (d:ℝ)^5 ≤ (8:ℝ)^5 * (n:ℝ)^3 := by exact_mod_cast hd5
      rw [← Real.rpow_natCast (d:ℝ) 5, ← Real.rpow_natCast (8:ℝ) 5,
          ← Real.rpow_natCast (n:ℝ) 3] at h
      rwa [← hT] at h
    have h1 := Real.rpow_le_rpow (by positivity) hd5R (by norm_num : (0:ℝ) ≤ 1/5)
    have hl : ((d:ℝ)^(5:ℝ)) ^ (1/5:ℝ) = (d:ℝ) := by
      rw [← Real.rpow_mul (le_of_lt hdpos)]
      norm_num
    have hr : ((8:ℝ)^(5:ℝ) * T^(3:ℝ)) ^ (1/5:ℝ) = 8 * T^(3/5:ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      have ha : ((8:ℝ)^(5:ℝ)) ^ (1/5:ℝ) = 8 := by
        rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 8)]
        norm_num
      have hb : (T^(3:ℝ)) ^ (1/5:ℝ) = T^(3/5:ℝ) := by
        rw [← Real.rpow_mul (le_of_lt hTpos)]
        norm_num
      rw [ha, hb]
    rwa [hl, hr] at h1
  -- N bounds
  have hNge : T^(2/5:ℝ) / 8 ≤ N := by
    have h1 : T / (8 * T^(3/5:ℝ)) ≤ T / (d:ℝ) := by
      refine div_le_div_of_nonneg_left (le_of_lt hTpos) (by positivity) hd_le
    have h2 : T / (8 * T^(3/5:ℝ)) = T^(2/5:ℝ) / 8 := by
      have h3 : T / T^(3/5:ℝ) = T^(2/5:ℝ) := by
        have hs := Real.rpow_sub (x := T) hTpos (1:ℝ) (3/5:ℝ)
        rw [show (1:ℝ) - 3/5 = 2/5 by norm_num, Real.rpow_one] at hs
        exact hs.symm
      rw [← h3]
      have hXne : T^(3/5:ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hTpos _)
      field_simp
    rw [h2] at h1
    exact h1
  have hNle : N ≤ T := by
    rw [hN]
    have h1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    exact div_le_self (le_of_lt hTpos) h1
  have hN2 : (2:ℝ) ≤ N := by
    -- T^{2/5} ≥ 16
    have hT15 : (4:ℝ) ≤ T^(1/5:ℝ) := by
      have h1 : ((4:ℝ)^(5:ℝ)) ≤ T := by
        have h1024 : (1024:ℝ) ≤ T := by
          rw [hT]
          have hh : (1024:ℕ) ≤ n := by omega
          exact_mod_cast hh
        norm_num
        exact h1024
      have h2 := Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0:ℝ) ≤ 1/5)
      have h3 : ((4:ℝ)^(5:ℝ)) ^ (1/5:ℝ) = 4 := by
        rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 4)]
        norm_num
      rwa [h3] at h2
    have hT25 : (16:ℝ) ≤ T^(2/5:ℝ) := by
      have h1 : (4:ℝ)^2 ≤ (T^(1/5:ℝ))^2 := pow_le_pow_left₀ (by norm_num) hT15 2
      have h2 : (T^(1/5:ℝ))^2 = T^(2/5:ℝ) := by
        rw [← Real.rpow_natCast (T^(1/5:ℝ)) 2, ← Real.rpow_mul (le_of_lt hTpos)]
        norm_num
      norm_num at h1
      linarith [h1, h2]
    linarith [hNge]
  have hN1 : (1:ℝ) ≤ N := le_trans (by norm_num) hN2
  have hNpos : 0 < N := by linarith
  -- K ≤ N^{1/40}
  have hK40 : K ≤ N^(1/40:ℝ) := by
    have h1 : (T^(2/5:ℝ) / 8) ^ (1/40:ℝ) ≤ N^(1/40:ℝ) :=
      Real.rpow_le_rpow (by positivity) hNge (by norm_num)
    have h2 : (T^(2/5:ℝ) / 8) ^ (1/40:ℝ) = T^(1/100:ℝ) / 8^(1/40:ℝ) := by
      rw [Real.div_rpow (by positivity) (by norm_num)]
      congr 1
      rw [← Real.rpow_mul (le_of_lt hTpos)]
      norm_num
    linarith [hKb, h1, h2]
  -- exp bound
  have hexp : Real.exp (C * Real.sqrt (Real.log N) / Real.log 2) ≤ N^(1/40:ℝ) := by
    have hlogN_ge : (40*C/Real.log 2)^2 ≤ Real.log N := by
      have h1 : T^(2/5:ℝ) / 8 ≤ N := hNge
      have h2 : Real.log (T^(2/5:ℝ) / 8) ≤ Real.log N :=
        Real.log_le_log (by positivity) h1
      have h3 : Real.log (T^(2/5:ℝ) / 8) = (2/5:ℝ) * Real.log T - Real.log 8 := by
        rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hTpos]
      linarith [hlogb, h2, h3]
    have hlogN_pos : 0 < Real.log N := lt_of_lt_of_le (by positivity) hlogN_ge
    have hlog2pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hsqrt : 40 * C / Real.log 2 ≤ Real.sqrt (Real.log N) := by
      have h := Real.sqrt_le_sqrt hlogN_ge
      rwa [Real.sqrt_sq (by positivity)] at h
    have hstep : C * Real.sqrt (Real.log N) / Real.log 2 ≤ (1/40:ℝ) * Real.log N := by
      have hmul : (40*C/Real.log 2) * Real.sqrt (Real.log N) ≤ Real.sqrt (Real.log N) * Real.sqrt (Real.log N) :=
        mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt (le_of_lt hlogN_pos)] at hmul
      have h2 : 40 * (C * Real.sqrt (Real.log N) / Real.log 2) ≤ Real.log N := by
        have e : 40 * (C * Real.sqrt (Real.log N) / Real.log 2)
            = (40*C/Real.log 2) * Real.sqrt (Real.log N) := by field_simp
        rw [e]; exact hmul
      linarith
    calc Real.exp (C * Real.sqrt (Real.log N) / Real.log 2)
        ≤ Real.exp ((1/40:ℝ) * Real.log N) := Real.exp_le_exp.mpr hstep
      _ = N^(1/40:ℝ) := by
          rw [Real.rpow_def_of_pos hNpos]
          ring_nf
  -- E0 bound
  set Xmax : ℝ := 3 * N / 4 with hXmaxdef
  set Qmax : ℝ := N^(2/5:ℝ) with hQmaxdef
  have hQmax1 : (1:ℝ) ≤ Qmax := by
    rw [hQmaxdef]
    exact Real.one_le_rpow hN1 (by norm_num : (0:ℝ) ≤ 2/5)
  have hXeq : 3 * (n:ℝ) / (4 * (d:ℝ)) = Xmax := by
    rw [hXmaxdef, hN]; push_cast; field_simp; ring
  have hE0 : K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
      + max x0 (Qmax + 1) ≤ 4 * N^(11/20:ℝ) := by
    have hXle : Xmax ≤ N := by
      rw [hXmaxdef]; linarith [hNpos]
    have hXpos : 0 < Xmax := by rw [hXmaxdef]; linarith
    have hsqrtX : Real.sqrt Xmax ≤ Real.sqrt N := Real.sqrt_le_sqrt hXle
    have hlogXle : Real.log Xmax ≤ Real.log N := Real.log_le_log hXpos hXle
    have hlogXpos : 0 < Real.log Xmax := by
      have : (1:ℝ) < Xmax := by rw [hXmaxdef]; linarith
      exact Real.log_pos this
    have hexpX : Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2) ≤ N^(1/40:ℝ) := by
      have h1 : C * Real.sqrt (Real.log Xmax) / Real.log 2 ≤ C * Real.sqrt (Real.log N) / Real.log 2 := by
        have hlog2pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
        have h2 : C * Real.sqrt (Real.log Xmax) ≤ C * Real.sqrt (Real.log N) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlogXle) (le_of_lt hC)
        exact div_le_div_of_nonneg_right h2 (le_of_lt hlog2pos)
      exact le_trans (Real.exp_le_exp.mpr h1) hexp
    have hKterm : K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
        ≤ N^(11/20:ℝ) := by
      have h1 : Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2)
          ≤ Real.sqrt N * N^(1/40:ℝ) :=
        mul_le_mul hsqrtX hexpX (Real.exp_pos _).le (Real.sqrt_nonneg _)
      have h2 : K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
          ≤ N^(1/40:ℝ) * (Real.sqrt N * N^(1/40:ℝ)) :=
        mul_le_mul hK40 h1 (by positivity) (by positivity)
      have h3 : N^(1/40:ℝ) * (Real.sqrt N * N^(1/40:ℝ)) = N^(11/20:ℝ) := by
        have hsq : Real.sqrt N = N^(1/2:ℝ) := Real.sqrt_eq_rpow N
        rw [hsq]
        have e : N^(1/40:ℝ) * (N^(1/2:ℝ) * N^(1/40:ℝ))
            = N^(1/40:ℝ) * N^(1/40:ℝ) * N^(1/2:ℝ) := by ring
        rw [e, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
        norm_num
      linarith [h2, h3]
    have hx0bN : x0 ≤ N^(11/20:ℝ) := by
      have h1 : (T^(2/5:ℝ) / 8) ^ (11/20:ℝ) ≤ N^(11/20:ℝ) :=
        Real.rpow_le_rpow (by positivity) hNge (by norm_num)
      have h2 : (T^(2/5:ℝ) / 8) ^ (11/20:ℝ) = T^(11/50:ℝ) / 8^(11/20:ℝ) := by
        rw [Real.div_rpow (by positivity) (by norm_num)]
        congr 1
        rw [← Real.rpow_mul (le_of_lt hTpos)]
        norm_num
      linarith [hx0b, h1, h2]
    have hQle : Qmax ≤ N^(11/20:ℝ) := by
      rw [hQmaxdef]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have h1le : (1:ℝ) ≤ N^(11/20:ℝ) := Real.one_le_rpow hN1 (by norm_num)
    have hmaxle : max x0 (Qmax + 1) ≤ 3 * N^(11/20:ℝ) := by
      apply max_le
      · linarith [hx0bN, h1le]
      · linarith [hQle, h1le]
    linarith [hKterm, hmaxle]
  -- c bound
  have hc_le : (c:ℝ) ≤ N^(1/5:ℝ) := by
    have h1 : (c:ℝ)^5 ≤ N := by
      have h2 : (d:ℝ) * (c:ℝ)^5 ≤ T := by
        have h : ((d * c^5 : ℕ) : ℝ) ≤ (n:ℝ) := by exact_mod_cast hdc5
        push_cast at h
        rwa [← hT] at h
      rw [hN]
      exact (le_div_iff₀ hdpos).mpr (by linarith [h2])
    have h3 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0:ℝ) ≤ 1/5)
    have h4 : ((c:ℝ)^5) ^ (1/5:ℝ) = (c:ℝ) := by
      rw [← Real.rpow_natCast (c:ℝ) 5, ← Real.rpow_mul (by positivity : (0:ℝ) ≤ (c:ℝ))]
      norm_num
    rwa [h4] at h3
  have hc2_le : (c:ℝ)^2 ≤ Qmax := by
    rw [hQmaxdef]
    have h1 : (c:ℝ)^2 ≤ (N^(1/5:ℝ))^2 := pow_le_pow_left₀ (by positivity) hc_le 2
    have h2 : (N^(1/5:ℝ))^2 = N^(2/5:ℝ) := by
      rw [← Real.rpow_natCast (N^(1/5:ℝ)) 2, ← Real.rpow_mul (le_of_lt hNpos)]
      norm_num
    linarith [h1, h2]
  have hc_le2 : (c:ℝ) ≤ N^(2/5:ℝ) := by
    have h1 : N^(1/5:ℝ) ≤ N^(2/5:ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le hN1; norm_num
    exact le_trans hc_le h1
  -- main bound
  have hmain := main_bound_step hAP hC hK hx0 hQmax1 (n := n) (d := d) (c := c) (a := a) (b := b)
    (by omega) hd hcop hc hc2_le (by rw [hXeq])
  have hE0' : 2 * (K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
      + max x0 (Qmax + 1))
      ≤ 2 * (4 * N^(11/20:ℝ)) := mul_le_mul_of_nonneg_left hE0 (by norm_num)
  -- Log bound
  have hlogc_le : Real.log (c:ℝ) ≤ Real.log T := by
    have hcn : (c:ℝ) ≤ T := by
      have h1 : (c:ℝ) ≤ N := le_trans hc_le (by
        have h2 := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1/5:ℝ) ≤ 1)
        rwa [Real.rpow_one] at h2)
      exact le_trans h1 hNle
    exact Real.log_le_log (by exact_mod_cast (show 0 < c by omega)) hcn
  -- assemble
  have hsum_le : |∑ t ∈ Jset n d a b, liR t * Sfun c (n - d * t)|
      ≤ 2 * (4 * N^(11/20:ℝ)) * ((c:ℝ) * Real.log T + (c:ℝ)^2 * Real.log (c:ℝ)) :=
    le_trans hmain (mul_le_mul_of_nonneg_right hE0' (by
      have : 0 ≤ (c:ℝ) * Real.log T := mul_nonneg (by positivity) (Real.log_nonneg hT1)
      have hc0 : 0 ≤ (c:ℝ)^2 := sq_nonneg _
      have : 0 ≤ Real.log (c:ℝ) := Real.log_nonneg (by exact_mod_cast hc)
      positivity))
  have hlogTpos : 0 < Real.log T := Real.log_pos (by linarith)
  have hstep2 : 2 * (4 * N^(11/20:ℝ)) * ((c:ℝ) * Real.log T + (c:ℝ)^2 * Real.log (c:ℝ))
      ≤ 16 * N^(19/20:ℝ) * Real.log T := by
    have h1 : (c:ℝ) * Real.log T ≤ N^(2/5:ℝ) * Real.log T :=
      mul_le_mul_of_nonneg_right hc_le2 (Real.log_nonneg hT1)
    have h2 : (c:ℝ)^2 * Real.log (c:ℝ) ≤ N^(2/5:ℝ) * Real.log T := by
      have h3 : (c:ℝ)^2 * Real.log (c:ℝ) ≤ N^(2/5:ℝ) * Real.log (c:ℝ) :=
        mul_le_mul_of_nonneg_right hc2_le (Real.log_nonneg (by exact_mod_cast hc))
      have hlogc_nn : 0 ≤ Real.log (c:ℝ) := Real.log_nonneg (by exact_mod_cast hc)
      have h4 : N^(2/5:ℝ) * Real.log (c:ℝ) ≤ N^(2/5:ℝ) * Real.log T :=
        mul_le_mul_of_nonneg_left hlogc_le (by positivity)
      exact le_trans h3 h4
    have h5 : 2 * (4 * N^(11/20:ℝ)) * ((c:ℝ) * Real.log T + (c:ℝ)^2 * Real.log (c:ℝ))
        ≤ 2 * (4 * N^(11/20:ℝ)) * (N^(2/5:ℝ) * Real.log T + N^(2/5:ℝ) * Real.log T) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [h1, h2]
    have h6 : 2 * (4 * N^(11/20:ℝ)) * (N^(2/5:ℝ) * Real.log T + N^(2/5:ℝ) * Real.log T)
        = 16 * (N^(11/20:ℝ) * N^(2/5:ℝ)) * Real.log T := by ring
    have h7 : N^(11/20:ℝ) * N^(2/5:ℝ) = N^(19/20:ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    rw [h6, h7] at h5
    exact h5
  have hfinal : 16 * N^(19/20:ℝ) * Real.log T < ε * N / (Real.log T)^A := by
    have hlogpos : 0 < Real.log T := hlogTpos
    have hN20 : T^(1/50:ℝ) / 8^(1/20:ℝ) ≤ N^(1/20:ℝ) := by
      have h1 : (T^(2/5:ℝ) / 8) ^ (1/20:ℝ) ≤ N^(1/20:ℝ) :=
        Real.rpow_le_rpow (by positivity) hNge (by norm_num)
      have h2 : (T^(2/5:ℝ) / 8) ^ (1/20:ℝ) = T^(1/50:ℝ) / 8^(1/20:ℝ) := by
        rw [Real.div_rpow (by positivity) (by norm_num)]
        congr 1
        rw [← Real.rpow_mul (le_of_lt hTpos)]
        norm_num
      linarith [h1, h2]
    have hmul := mul_le_mul_of_nonneg_left hN20 (le_of_lt hε)
    have hA' : 16 * (Real.log T)^(A+1) < ε * N^(1/20:ℝ) := by
      have h1 := hfin
      have h2 : ε * (T^(1/50:ℝ) / 8^(1/20:ℝ)) = ε * T^(1/50:ℝ) / 8^(1/20:ℝ) := by ring
      have h3 : ε * (T^(1/50:ℝ) / 8^(1/20:ℝ)) ≤ ε * N^(1/20:ℝ) := by
        simpa [mul_div_assoc] using hmul
      have h4 : 16 * 8^(1/20:ℝ) * (Real.log T)^(A+1) / 8^(1/20:ℝ)
          = 16 * (Real.log T)^(A+1) := by
        field_simp
      have h5 : 16 * 8^(1/20:ℝ) * (Real.log T)^(A+1) / 8^(1/20:ℝ)
          < ε * T^(1/50:ℝ) / 8^(1/20:ℝ) := by
        rw [div_lt_div_iff_of_pos_right (by positivity)]
        exact h1
      linarith [h4, h5, h3]
    have hpowa : (Real.log T)^A * (Real.log T) = (Real.log T)^(A+1) := by
      rw [pow_succ]
    have : 16 * N^(19/20:ℝ) * Real.log T * (Real.log T)^A < ε * N := by
      calc 16 * N^(19/20:ℝ) * Real.log T * (Real.log T)^A
          = N^(19/20:ℝ) * (16 * ((Real.log T)^A * Real.log T)) := by ring
        _ = N^(19/20:ℝ) * (16 * (Real.log T)^(A+1)) := by rw [hpowa]
        _ < N^(19/20:ℝ) * (ε * N^(1/20:ℝ)) :=
            mul_lt_mul_of_pos_left hA' (Real.rpow_pos_of_pos hNpos _)
        _ = ε * (N^(19/20:ℝ) * N^(1/20:ℝ)) := by ring
        _ = ε * N := by
            rw [← Real.rpow_add hNpos]; norm_num
    have hposden : 0 < (Real.log T)^A := pow_pos hlogpos A
    rw [lt_div_iff₀ hposden]
    linarith [this]
  exact lt_of_le_of_lt hsum_le (lt_of_le_of_lt hstep2 hfinal)

end APBound

end Mv05

section Glue

open Mv05

def OaiStmt : Prop := (by
  classical
  exact
    let trivialZeros : ∀ {q : ℕ}, DirichletCharacter ℂ q → Set ℤ := fun {q : ℕ} (χ : DirichletCharacter ℂ q) => if q = 1 then {-2 * (n + 1) | (n : ℕ) } else if χ.Odd then { -2 * n - 1 | (n : ℕ) } else { - 2 * n | (n : ℕ) }
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (hχ : χ.IsPrimitive) (s : ℂ) (hs : χ.LFunction s = 0)
        (hs_nontrivial : s ∉ Int.cast '' trivialZeros χ), s.re = 1 / 2)

noncomputable def ApStmt : Prop := ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∃ C K x0 : ℝ, 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x → ∀ q a : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.sqrt x → Nat.Coprime a q → let bound : ℝ := min (1 + x / (q : ℝ)) (min (Real.sqrt x * Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x))) (Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) * Real.exp (C * Real.log x / Real.log (2 * (q : ℝ))))); |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q), (ArithmeticFunction.moebius n : ℝ)| ≤ K * bound ∧ |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q), (ArithmeticFunction.liouville n : ℝ)| ≤ K * bound)

def tz (q : ℕ) (χ : DirichletCharacter ℂ q) : Set ℤ :=
  if q = 1 then {-2 * ((n : ℤ) + 1) | (n : ℕ)}
  else if χ.Odd then { -2 * (n : ℤ) - 1 | (n : ℕ) }
  else { - 2 * (n : ℤ) | (n : ℕ) }

lemma trivialZeros_nonpos :
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (z : ℤ), z ∈ tz q χ → z ≤ 0 := by
  intro q χ z hz
  unfold tz at hz
  by_cases hq : q = 1
  · rw [if_pos hq] at hz
    obtain ⟨n, rfl⟩ := hz
    omega
  · rw [if_neg hq] at hz
    by_cases ho : χ.Odd
    · rw [if_pos ho] at hz
      obtain ⟨n, rfl⟩ := hz
      omega
    · rw [if_neg ho] at hz
      obtain ⟨n, rfl⟩ := hz
      omega

lemma not_mem_tz_of_pos {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    s ∉ Int.cast '' tz q χ := by
  intro hmem
  obtain ⟨z, hz, hzeq⟩ := hmem
  have hzle : z ≤ 0 := trivialZeros_nonpos q χ z hz
  have hre : s.re = (z : ℝ) := by
    rw [← hzeq]; simp
  have hzr : (z : ℝ) ≤ 0 := by exact_mod_cast hzle
  linarith

lemma oai_apply (hOai : OaiStmt) :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (hχ : χ.IsPrimitive) (s : ℂ) (hs : χ.LFunction s = 0)
      (hs_nontrivial : s ∉ Int.cast '' tz q χ), s.re = 1 / 2 := by
  intro q _ χ hχ s hs hsnt
  exact hOai q χ hχ s hs hsnt

lemma fullGRH_of_oai (hOai : OaiStmt) :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2 := by
  intro N _ χ s h0 h1 hz
  have hs1 : s ≠ 1 := by intro h; rw [h] at h1; norm_num at h1
  by_cases hχ1 : χ = 1
  · subst hχ1
    have hzeta : riemannZeta s = 0 := by
      by_cases hN1 : N = 1
      · subst hN1
        have hmod : (1 : DirichletCharacter ℂ 1).LFunction s = riemannZeta s := by
          rw [DirichletCharacter.LFunction_modOne_eq]
        rw [hmod] at hz
        exact hz
      · have hmul := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := N) hs1
        have hz' : DirichletCharacter.LFunctionTrivChar N s = 0 := hz
        rw [hmul] at hz'
        have hprod : (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))) ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]
          intro p hp
          have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hpos : 0 < p := hpp.pos
          have hlt : ‖(p : ℂ) ^ (-s)‖ < 1 := by
            rw [Complex.norm_natCast_cpow_of_pos hpos]
            have hneg : (-s).re < 0 := by simp [h0]
            have h1' : (1:ℝ) < (p:ℝ) := by exact_mod_cast hpp.one_lt
            simpa using Real.rpow_lt_one_of_one_lt_of_neg h1' hneg
          intro hzero
          have h1' : (1:ℂ) = (p : ℂ) ^ (-s) := sub_eq_zero.mp hzero
          have hnorm : ‖(p : ℂ) ^ (-s)‖ = 1 := by rw [← h1']; simp
          linarith
        rcases mul_eq_zero.mp hz' with h2 | h2
        · exact absurd h2 hprod
        · exact h2
    have hLz : (1 : DirichletCharacter ℂ 1).LFunction s = 0 := by
      rw [DirichletCharacter.LFunction_modOne_eq]; exact hzeta
    exact oai_apply hOai 1 (1 : DirichletCharacter ℂ 1)
      DirichletCharacter.isPrimitive_one_level_one s hLz (not_mem_tz_of_pos _ h0)
  · set d := χ.conductor with hd
    haveI : NeZero d := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne N) (by rw [hd]; exact χ.conductor_dvd_level)⟩
    set ψ := χ.primitiveCharacter with hψ
    have hψprim : ψ.IsPrimitive := χ.primitiveCharacter_isPrimitive
    have hdvd : d ∣ N := by rw [hd]; exact χ.conductor_dvd_level
    have hχeq : DirichletCharacter.changeLevel hdvd ψ = χ := by
      have h1 : ψ = χ.primitiveCharacter := hψ
      have h2 : hdvd = χ.conductor_dvd_level := Subsingleton.elim _ _
      rw [h1, h2]
      exact χ.changeLevel_primitiveCharacter
    have hz' : DirichletCharacter.LFunction (DirichletCharacter.changeLevel hdvd ψ) s = 0 := by
      rw [hχeq]; exact hz
    have hfac := DirichletCharacter.LFunction_changeLevel hdvd ψ (Or.inr hs1)
    rw [hfac] at hz'
    have hprod : (∏ p ∈ N.primeFactors, (1 - ψ (p : ZMod d) * (p : ℂ) ^ (-s))) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpos : 0 < p := hpp.pos
      have hlt : ‖ψ (p : ZMod d) * (p : ℂ) ^ (-s)‖ < 1 := by
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos hpos]
        have hneg : (-s).re < 0 := by simp [h0]
        have hpow : (p : ℝ) ^ ((-s).re) < 1 := by
          have h1' : (1:ℝ) < (p:ℝ) := by exact_mod_cast hpp.one_lt
          simpa using Real.rpow_lt_one_of_one_lt_of_neg h1' hneg
        have hnorm : ‖ψ (p : ZMod d)‖ ≤ 1 := ψ.norm_le_one (p : ZMod d)
        calc ‖ψ (p : ZMod d)‖ * (p : ℝ) ^ ((-s).re)
            ≤ 1 * (p : ℝ) ^ ((-s).re) :=
              mul_le_mul_of_nonneg_right hnorm (Real.rpow_nonneg (Nat.cast_nonneg p) _)
          _ = (p : ℝ) ^ ((-s).re) := one_mul _
          _ < 1 := hpow
      intro hzero
      have h1' : (1:ℂ) = ψ (p : ZMod d) * (p : ℂ) ^ (-s) := sub_eq_zero.mp hzero
      have hnorm : ‖ψ (p : ZMod d) * (p : ℂ) ^ (-s)‖ = 1 := by rw [← h1']; simp
      linarith
    have hψzero : ψ.LFunction s = 0 := by
      rcases mul_eq_zero.mp hz' with h2 | h2
      · exact h2
      · exact absurd h2 hprod
    exact oai_apply hOai d ψ hψprim s hψzero (not_mem_tz_of_pos ψ h0)

lemma hAP_of_apclosure (hAPstat : ApStmt)
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ C K x0 : ℝ, 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x0 ∧ APHyp C K x0 := by
  obtain ⟨C, K, x0, hC, hK, hx0, hbd⟩ := hAPstat hGRH
  refine ⟨C, K, x0, hC, hK, hx0, ?_⟩
  intro x hx q a hq hqle hcop
  have h := (hbd x hx q a hq hqle hcop).2
  refine h.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hK)
  exact le_trans (min_le_right _ _) (min_le_left _ _)

end Glue

section Final
open Mv05

theorem fullGRH_verified :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2 :=
  fullGRH_of_oai Conjectures.Goldbach.OaiDec12B04GeneralizedRiemannHypothesis

theorem Conjectures.TriangleLogSaving.Mv05 : (open scoped Classical in
let mu := fun k : ℕ => (ArithmeticFunction.moebius k : ℝ)
let vm := fun e : ℕ => ArithmeticFunction.vonMangoldt e
let S := fun (c q : ℕ) => ∑ k ∈ q.divisors.filter (· ≤ c),
  mu k * (Real.log ((q/k : ℕ) : ℝ) - ∑ e ∈ (q/k).divisors.filter (· ≤ c), vm e)
let li := fun t : ℕ => (-1:ℝ)^t.primeFactorsList.length
let J := fun (n d a b : ℕ) => (Finset.Icc 1 n).filter fun t =>
  a ≤ t ∧ t ≤ b ∧ n ≤ 4*(d*t) ∧ 4*(d*t) ≤ 3*n
∀ A : ℕ, ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, 1025 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
  ∀ d : ℕ, 1 ≤ d → d^5 ≤ 8^5*n^3 → Nat.Coprime d n →
  ∀ c : ℕ, 1 ≤ c → d*c^5 ≤ n → ∀ a b : ℕ,
  |∑ t ∈ J n d a b, li t * S c (n-d*t)| <
    ε * ((n:ℝ)/d) / (Real.log n)^A) := by
  obtain ⟨C, K, x0, hC, hK, hx0, hAP⟩ :=
    hAP_of_apclosure Conjectures.NegMoments.ApAllModuliGrhClosure fullGRH_verified
  have h := mv05_of_AP hAP hC hK hx0
  simpa only [muR, vmR, Sfun, liR, Jset] using h

end Final
