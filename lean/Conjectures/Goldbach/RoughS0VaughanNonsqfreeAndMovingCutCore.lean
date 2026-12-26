import Mathlib

private lemma sum_moebius_divisors_int (n : ℕ) :
    ∑ d ∈ n.divisors, ArithmeticFunction.moebius d = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y =>
    ArithmeticFunction.moebius x * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)] at h
  by_cases hn : n = 0
  · subst hn; simp
  · have hsum : ∑ d ∈ n.divisors,
        ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (n / d) =
        ∑ d ∈ n.divisors, ArithmeticFunction.moebius d := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hnd : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr
        ⟨Nat.pos_iff_ne_zero.mp (Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn)), Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn⟩
      simp [ArithmeticFunction.zeta_apply, hnd]
    rw [hsum] at h
    simpa [ArithmeticFunction.one_apply] using h

private lemma sum_moebius_divisors_real (n : ℕ) :
    ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (sum_moebius_divisors_int n)
  push_cast at h
  simpa only [apply_ite (Int.cast : ℤ → ℝ), Int.cast_one, Int.cast_zero] using h

private lemma vonMangoldt_eq_sum_moebius_log (n : ℕ) :
    ArithmeticFunction.vonMangoldt n =
      ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (((n / d : ℕ) : ℝ)) := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hswap :
      ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (((n / d : ℕ) : ℝ)) =
      ∑ l ∈ n.divisors, ArithmeticFunction.vonMangoldt l *
        ∑ d ∈ (n / l).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) := by
    have hlhs :
        ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (((n / d : ℕ) : ℝ)) =
        ∑ d ∈ n.divisors, ∑ l ∈ n.divisors,
          if d * l ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt l else 0 := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn hn1
      have hnd0 : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨Nat.pos_iff_ne_zero.mp hdpos, Nat.le_of_dvd hn1 hdn⟩
      rw [← ArithmeticFunction.vonMangoldt_sum, Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext l
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨hlnd, _⟩
        have hdl : d * l ∣ n := by
          have := mul_dvd_mul_left d hlnd
          rwa [Nat.mul_div_cancel' hdn] at this
        exact ⟨⟨(dvd_mul_left l d).trans hdl, hn0⟩, hdl⟩
      · rintro ⟨_, hdl⟩
        obtain ⟨k, hk⟩ := hdl
        exact ⟨⟨k, Nat.eq_of_mul_eq_mul_left hdpos (by rw [Nat.mul_div_cancel' hdn, ← mul_assoc, hk])⟩, hnd0⟩
    have hrhs :
        ∑ l ∈ n.divisors, ArithmeticFunction.vonMangoldt l *
          ∑ d ∈ (n / l).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) =
        ∑ l ∈ n.divisors, ∑ d ∈ n.divisors,
          if d * l ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt l else 0 := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hln : l ∣ n := (Nat.mem_divisors.mp hl).1
      have hlpos : 0 < l := Nat.pos_of_dvd_of_pos hln hn1
      have hnl0 : n / l ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨Nat.pos_iff_ne_zero.mp hlpos, Nat.le_of_dvd hn1 hln⟩
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun d _ => mul_comm _ _)
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨hdnl, _⟩
        have hdl : d * l ∣ n := by
          have := mul_dvd_mul_right hdnl l
          rwa [Nat.div_mul_cancel hln] at this
        exact ⟨⟨(dvd_mul_right d l).trans hdl, hn0⟩, hdl⟩
      · rintro ⟨_, hdl⟩
        obtain ⟨k, hk⟩ := hdl
        exact ⟨⟨k, Nat.eq_of_mul_eq_mul_right hlpos (by rw [Nat.div_mul_cancel hln, mul_right_comm, hk])⟩, hnl0⟩
    rw [hlhs, hrhs, Finset.sum_comm]
  rw [hswap]
  have hterm : ∀ l ∈ n.divisors,
      ArithmeticFunction.vonMangoldt l * ∑ d ∈ (n / l).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) =
      if l = n then ArithmeticFunction.vonMangoldt n else 0 := by
    intro l hl
    have hln : l ∣ n := (Nat.mem_divisors.mp hl).1
    rw [sum_moebius_divisors_real]
    have hiff : n / l = 1 ↔ l = n := by
      constructor
      · intro h1; have := Nat.div_mul_cancel hln; rw [h1, one_mul] at this; exact this
      · intro heq; subst heq; exact Nat.div_self hn1
    simp only [hiff]
    split_ifs with heq
    · subst heq; ring
    · ring
  rw [Finset.sum_congr rfl hterm]
  simp [Nat.mem_divisors, hn0]

private lemma mul_lt_iff_lt_ceilDiv {a k M : ℕ} (ha : 1 ≤ a) (hM : 2 ≤ M) :
    a * k < M ↔ k < (M + a - 1) / a := by
  constructor
  · intro h
    have h1 : a * (k + 1) ≤ M + a - 1 := by rw [mul_add, mul_one]; omega
    have h2 : k + 1 ≤ (M + a - 1) / a := Nat.le_div_iff_mul_le ha |>.mpr (by rwa [mul_comm])
    omega
  · intro h
    have h1 : k + 1 ≤ (M + a - 1) / a := by omega
    have h2 : (k + 1) * a ≤ M + a - 1 := (Nat.le_div_iff_mul_le ha).mp h1
    rw [add_mul, one_mul, mul_comm k a] at h2
    omega

private lemma sum_Ico_mul_eq_sum_filter_dvd {a M : ℕ} (ha : 1 ≤ a) (hM : 2 ≤ M) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.Ico 1 ((M + a - 1) / a), g (a * k) =
      ∑ n ∈ (Finset.Ico 1 M).filter (fun n => a ∣ n), g n := by
  refine Finset.sum_bij (fun k _ => a * k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨Nat.mul_pos ha hk.1, (mul_lt_iff_lt_ceilDiv ha hM).mpr hk.2⟩, dvd_mul_right a k⟩
  · intro k₁ _ k₂ _ h
    exact Nat.eq_of_mul_eq_mul_left ha h
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn
    refine ⟨n / a, ?_, Nat.mul_div_cancel' hn.2⟩
    simp only [Finset.mem_Ico]
    refine ⟨?_, ?_⟩
    · exact Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) ha
    · rw [← mul_lt_iff_lt_ceilDiv ha hM, Nat.mul_div_cancel' hn.2]
      exact hn.1.2
  · intro k _
    rfl

private lemma moebius_mul_of_not_coprime {a b : ℕ} (h : ¬ Nat.Coprime a b) :
    ArithmeticFunction.moebius (a * b) = 0 := by
  have hnsq : ¬ Squarefree (a * b) := by
    intro hsq
    have hgcd : Nat.gcd a b ≠ 1 := h
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hgcd
    have hpa : p ∣ a := hpd.trans (Nat.gcd_dvd_left a b)
    have hpb : p ∣ b := hpd.trans (Nat.gcd_dvd_right a b)
    have hp2 : p * p ∣ a * b := mul_dvd_mul hpa hpb
    exact hp.not_isUnit (hsq p hp2)
  simp [ArithmeticFunction.moebius, hnsq]

theorem Conjectures.Goldbach.RoughS0VaughanNonsqfreeAndMovingCutCore : (by
  classical
  exact
    (∀ (U V M : ℕ) (f : ℕ → ℝ), 1 ≤ U → 1 ≤ V → 2 ≤ M →
      ∑ n ∈ Finset.Ico 1 M, ArithmeticFunction.vonMangoldt n * f n =
        (∑ n ∈ (Finset.Ico 1 M).filter (fun n => n ≤ V),
          ArithmeticFunction.vonMangoldt n * f n) +
        (∑ d ∈ Finset.Icc 1 U,
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ k ∈ Finset.Ico 1 ((M + d - 1) / d),
              Real.log (k : ℝ) * f (d * k)) -
        (∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 V,
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt l *
            ∑ k ∈ Finset.Ico 1 ((M + d * l - 1) / (d * l)), f (d * l * k)) +
        (∑ d ∈ Finset.Ico (U + 1) M, ∑ l ∈ Finset.Ico (V + 1) M,
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt l *
            ∑ k ∈ Finset.Ico 1 ((M + d * l - 1) / (d * l)), f (d * l * k))) ∧
    (∀ (M d : ℕ), 2 ≤ M → 1 ≤ d →
      let g := Nat.gcd d M
      let d' := d / g
      let M' := M / g
      (∑ n ∈ (Finset.Ico 1 M).filter (fun n => d ∣ n),
          ((ArithmeticFunction.moebius (M - n) : ℤ) : ℝ)) =
        ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
          ∑ k ∈ (Finset.Ico 1 M').filter (fun k => d' ∣ k ∧ Nat.Coprime (M' - k) g),
            ((ArithmeticFunction.moebius (M' - k) : ℤ) : ℝ)) ∧
    (∀ (f : ℕ → ℝ) (M D : ℕ), 2 ≤ M → 1 ≤ D →
      let R_gold := ∑ n ∈ Finset.Ico 1 M, f (M - n) * ArithmeticFunction.vonMangoldt n
      let S1 := ∑ d ∈ Finset.Icc 1 D,
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
          ∑ n ∈ (Finset.Ico 1 M).filter (fun n => d ∣ n),
            f (M - n) * Real.log (((n / d : ℕ) : ℝ))
      let S2 := ∑ k ∈ Finset.Ico 1 ((M + D - 1) / D),
        Real.log (k : ℝ) *
          ∑ m ∈ (Finset.Ico 1 (M - D * k)).filter (fun m => k ∣ (M - m)),
            f m * ((ArithmeticFunction.moebius ((M - m) / k) : ℤ) : ℝ)
      R_gold = S1 + S2 ∧ (R_gold = 0 → S2 = -S1))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · -- Part (a): Vaughan's identity
    intro U V M f hU hV hM
    -- Rewrite each term as a sum over n ∈ Ico 1 M of (coeff n) * f n
    have hT1 :
        ∑ n ∈ (Finset.Ico 1 M).filter (fun n => n ≤ V),
          ArithmeticFunction.vonMangoldt n * f n =
        ∑ n ∈ Finset.Ico 1 M,
          (if n ≤ V then ArithmeticFunction.vonMangoldt n else 0) * f n := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> simp
    have hT2 :
        ∑ d ∈ Finset.Icc 1 U,
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ k ∈ Finset.Ico 1 ((M + d - 1) / d),
              Real.log (k : ℝ) * f (d * k) =
        ∑ n ∈ Finset.Ico 1 M,
          (∑ d ∈ n.divisors.filter (fun d => d ≤ U),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (((n / d : ℕ) : ℝ))) * f n := by
      calc ∑ d ∈ Finset.Icc 1 U,
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
              ∑ k ∈ Finset.Ico 1 ((M + d - 1) / d),
                Real.log (k : ℝ) * f (d * k)
        _ = ∑ d ∈ Finset.Icc 1 U,
            ∑ n ∈ (Finset.Ico 1 M).filter (fun n => d ∣ n),
              ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (((n / d : ℕ) : ℝ)) * f n := by
            refine Finset.sum_congr rfl fun d hd => ?_
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
            rw [Finset.mul_sum]
            have hsub := sum_Ico_mul_eq_sum_filter_dvd hd1 hM
              (fun n => ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (((n / d : ℕ) : ℝ)) * f n)
            rw [← hsub]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Nat.mul_div_cancel_left k hd1]
            ring
        _ = ∑ d ∈ Finset.Icc 1 U, ∑ n ∈ Finset.Ico 1 M,
              if d ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (((n / d : ℕ) : ℝ)) * f n else 0 := by
            refine Finset.sum_congr rfl fun d _ => Finset.sum_filter _ _
        _ = ∑ n ∈ Finset.Ico 1 M, ∑ d ∈ Finset.Icc 1 U,
              if d ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (((n / d : ℕ) : ℝ)) * f n else 0 :=
            Finset.sum_comm
        _ = ∑ n ∈ Finset.Ico 1 M,
              (∑ d ∈ n.divisors.filter (fun d => d ≤ U),
                ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (((n / d : ℕ) : ℝ))) * f n := by
            refine Finset.sum_congr rfl fun n hn => ?_
            have hn0 : n ≠ 0 := by
              have := (Finset.mem_Ico.mp hn).1; omega
            rw [Finset.sum_mul, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext d
            simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
            constructor
            · rintro ⟨⟨hd1, hdU⟩, hdn⟩; exact ⟨⟨hdn, hn0⟩, hdU⟩
            · rintro ⟨⟨hdn, _⟩, hdU⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hdn (by omega), hdU⟩, hdn⟩
    have hT_dl : ∀ (A B : Finset ℕ), (∀ d ∈ A, 1 ≤ d) → (∀ l ∈ B, 1 ≤ l) →
        ∑ d ∈ A, ∑ l ∈ B,
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt l *
            ∑ k ∈ Finset.Ico 1 ((M + d * l - 1) / (d * l)), f (d * l * k) =
        ∑ n ∈ Finset.Ico 1 M,
          (∑ d ∈ A, ∑ l ∈ B,
            if d * l ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt l else 0) * f n := by
      intro A B hA hB
      calc ∑ d ∈ A, ∑ l ∈ B,
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt l *
              ∑ k ∈ Finset.Ico 1 ((M + d * l - 1) / (d * l)), f (d * l * k)
        _ = ∑ d ∈ A, ∑ l ∈ B,
            ∑ n ∈ (Finset.Ico 1 M).filter (fun n => d * l ∣ n),
              ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt l * f n := by
            refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun l hl => ?_
            have hdl : 1 ≤ d * l := Nat.mul_pos (hA d hd) (hB l hl)
            rw [Finset.mul_sum]
            have hsub := sum_Ico_mul_eq_sum_filter_dvd hdl hM
              (fun n => ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt l * f n)
            exact hsub
        _ = ∑ d ∈ A, ∑ l ∈ B, ∑ n ∈ Finset.Ico 1 M,
              if d * l ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt l * f n else 0 := by
            refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun l _ => Finset.sum_filter _ _
        _ = ∑ n ∈ Finset.Ico 1 M, ∑ d ∈ A, ∑ l ∈ B,
              if d * l ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt l * f n else 0 := by
            calc ∑ d ∈ A, ∑ l ∈ B, ∑ n ∈ Finset.Ico 1 M,
                  (if d * l ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt l * f n else 0)
              _ = ∑ d ∈ A, ∑ n ∈ Finset.Ico 1 M, ∑ l ∈ B,
                  (if d * l ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt l * f n else 0) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ n ∈ Finset.Ico 1 M, ∑ d ∈ A, ∑ l ∈ B,
                  (if d * l ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt l * f n else 0) :=
                  Finset.sum_comm
        _ = ∑ n ∈ Finset.Ico 1 M,
            (∑ d ∈ A, ∑ l ∈ B,
              if d * l ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt l else 0) * f n := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => ?_
            split_ifs <;> simp
    rw [hT1, hT2,
        hT_dl (Finset.Icc 1 U) (Finset.Icc 1 V) (fun d hd => (Finset.mem_Icc.mp hd).1) (fun l hl => (Finset.mem_Icc.mp hl).1),
        hT_dl (Finset.Ico (U + 1) M) (Finset.Ico (V + 1) M)
          (fun d hd => by have := (Finset.mem_Ico.mp hd).1; omega)
          (fun l hl => by have := (Finset.mem_Ico.mp hl).1; omega)]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    have hnM : n < M := (Finset.mem_Ico.mp hn).2
    have hn0 : n ≠ 0 := by omega
    suffices hpt :
        ArithmeticFunction.vonMangoldt n =
          (if n ≤ V then ArithmeticFunction.vonMangoldt n else 0) +
          (∑ d ∈ n.divisors.filter (fun d => d ≤ U),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (((n / d : ℕ) : ℝ))) -
          (∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 V,
            if d * l ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt l else 0) +
          (∑ d ∈ Finset.Ico (U + 1) M, ∑ l ∈ Finset.Ico (V + 1) M,
            if d * l ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt l else 0) by
      exact by
        have hmul := congrArg (· * f n) hpt
        linarith
    -- Simplify T3 inner sum
    have hT3_eq :
        ∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 V,
          (if d * l ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt l else 0) =
        ∑ d ∈ n.divisors.filter (fun d => d ≤ U),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ l ∈ (n / d).divisors.filter (fun l => l ≤ V), ArithmeticFunction.vonMangoldt l := by
      have h1 : ∀ d ∈ Finset.Icc 1 U,
          (∑ l ∈ Finset.Icc 1 V,
            if d * l ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt l else 0) =
          if d ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ l ∈ (n / d).divisors.filter (fun l => l ≤ V), ArithmeticFunction.vonMangoldt l else 0 := by
        intro d hd
        by_cases hdn : d ∣ n
        · rw [if_pos hdn, Finset.mul_sum, ← Finset.sum_filter]
          have hset : (Finset.Icc 1 V).filter (fun l => d * l ∣ n) = (n / d).divisors.filter (fun l => l ≤ V) := by
            ext l
            simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
            have hnd0 : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨Nat.pos_iff_ne_zero.mp (Nat.pos_of_dvd_of_pos hdn hn1), Nat.le_of_dvd hn1 hdn⟩
            constructor
            · rintro ⟨⟨_, hlV⟩, hdl⟩
              refine ⟨⟨?_, hnd0⟩, hlV⟩
              obtain ⟨k, hk⟩ := hdl
              refine ⟨k, ?_⟩
              have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn hn1
              exact Nat.eq_of_mul_eq_mul_left hdpos (by rw [Nat.mul_div_cancel' hdn, ← mul_assoc, hk])
            · rintro ⟨⟨hlnd, _⟩, hlV⟩
              refine ⟨⟨Nat.pos_of_dvd_of_pos hlnd (Nat.pos_of_ne_zero hnd0), hlV⟩, ?_⟩
              have := mul_dvd_mul_left d hlnd
              rwa [Nat.mul_div_cancel' hdn] at this
          rw [hset]
        · rw [if_neg hdn]
          refine Finset.sum_eq_zero fun l _ => ?_
          rw [if_neg]
          intro hdl
          exact hdn ((dvd_mul_right d l).trans hdl)
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, hdU⟩, hdn⟩; exact ⟨⟨hdn, hn0⟩, hdU⟩
      · rintro ⟨⟨hdn, _⟩, hdU⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hdn hn1, hdU⟩, hdn⟩
    -- Simplify T4 inner sum
    have hT4_eq :
        ∑ d ∈ Finset.Ico (U + 1) M, ∑ l ∈ Finset.Ico (V + 1) M,
          (if d * l ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt l else 0) =
        ∑ d ∈ n.divisors.filter (fun d => U < d),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ l ∈ (n / d).divisors.filter (fun l => V < l), ArithmeticFunction.vonMangoldt l := by
      have h1 : ∀ d ∈ Finset.Ico (U + 1) M,
          (∑ l ∈ Finset.Ico (V + 1) M,
            if d * l ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt l else 0) =
          if d ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ l ∈ (n / d).divisors.filter (fun l => V < l), ArithmeticFunction.vonMangoldt l else 0 := by
        intro d hd
        by_cases hdn : d ∣ n
        · rw [if_pos hdn, Finset.mul_sum, ← Finset.sum_filter]
          have hset : (Finset.Ico (V + 1) M).filter (fun l => d * l ∣ n) = (n / d).divisors.filter (fun l => V < l) := by
            ext l
            simp only [Finset.mem_filter, Finset.mem_Ico, Nat.mem_divisors]
            have hdpos : 0 < d := by have := (Finset.mem_Ico.mp hd).1; omega
            have hnd0 : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨Nat.pos_iff_ne_zero.mp hdpos, Nat.le_of_dvd hn1 hdn⟩
            constructor
            · rintro ⟨⟨hlV, _⟩, hdl⟩
              refine ⟨⟨?_, hnd0⟩, by omega⟩
              obtain ⟨k, hk⟩ := hdl
              exact ⟨k, Nat.eq_of_mul_eq_mul_left hdpos (by rw [Nat.mul_div_cancel' hdn, ← mul_assoc, hk])⟩
            · rintro ⟨⟨hlnd, _⟩, hlV⟩
              have hl_le : l ≤ n := (Nat.le_of_dvd (Nat.pos_of_ne_zero hnd0) hlnd).trans (Nat.div_le_self n d)
              refine ⟨⟨by omega, by omega⟩, ?_⟩
              have := mul_dvd_mul_left d hlnd
              rwa [Nat.mul_div_cancel' hdn] at this
          rw [hset]
        · rw [if_neg hdn]
          refine Finset.sum_eq_zero fun l _ => ?_
          rw [if_neg]
          intro hdl
          exact hdn ((dvd_mul_right d l).trans hdl)
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext d
      simp only [Finset.mem_filter, Finset.mem_Ico, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hdU, _⟩, hdn⟩; exact ⟨⟨hdn, hn0⟩, by omega⟩
      · rintro ⟨⟨hdn, _⟩, hdU⟩
        have hd_le : d ≤ n := Nat.le_of_dvd hn1 hdn
        exact ⟨⟨by omega, by omega⟩, hdn⟩
    rw [hT3_eq, hT4_eq]
    by_cases hnV : n ≤ V
    · rw [if_pos hnV]
      have h23 :
          ∑ d ∈ n.divisors.filter (fun d => d ≤ U),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (((n / d : ℕ) : ℝ)) -
          ∑ d ∈ n.divisors.filter (fun d => d ≤ U),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
              ∑ l ∈ (n / d).divisors.filter (fun l => l ≤ V), ArithmeticFunction.vonMangoldt l = 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun d hd => ?_
        have hdn : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
        have hfilt : (n / d).divisors.filter (fun l => l ≤ V) = (n / d).divisors := by
          refine Finset.filter_true_of_mem fun l hl => ?_
          have hndpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn1 hdn) (Nat.pos_of_dvd_of_pos hdn hn1)
          exact (Nat.le_of_dvd hndpos (Nat.mem_divisors.mp hl).1).trans ((Nat.div_le_self n d).trans hnV)
        rw [hfilt, ArithmeticFunction.vonMangoldt_sum, sub_self]
      have h4 :
          ∑ d ∈ n.divisors.filter (fun d => U < d),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
              ∑ l ∈ (n / d).divisors.filter (fun l => V < l), ArithmeticFunction.vonMangoldt l = 0 := by
        refine Finset.sum_eq_zero fun d hd => ?_
        have hdn : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
        have hempty : (n / d).divisors.filter (fun l => V < l) = ∅ := by
          refine Finset.filter_eq_empty_iff.mpr fun l hl => ?_
          have hndpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn1 hdn) (Nat.pos_of_dvd_of_pos hdn hn1)
          have := (Nat.le_of_dvd hndpos (Nat.mem_divisors.mp hl).1).trans ((Nat.div_le_self n d).trans hnV)
          omega
        rw [hempty, Finset.sum_empty, mul_zero]
      linarith
    · rw [if_neg hnV, zero_add]
      replace hnV : V < n := Nat.lt_of_not_ge hnV
      have h23 :
          ∑ d ∈ n.divisors.filter (fun d => d ≤ U),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (((n / d : ℕ) : ℝ)) -
          ∑ d ∈ n.divisors.filter (fun d => d ≤ U),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
              ∑ l ∈ (n / d).divisors.filter (fun l => l ≤ V), ArithmeticFunction.vonMangoldt l =
          ∑ d ∈ n.divisors.filter (fun d => d ≤ U),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
              ∑ l ∈ (n / d).divisors.filter (fun l => V < l), ArithmeticFunction.vonMangoldt l := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← mul_sub, ← ArithmeticFunction.vonMangoldt_sum]
        congr 1
        have hsplit := Finset.sum_filter_add_sum_filter_not (n / d).divisors (fun l => l ≤ V)
          (fun l => ArithmeticFunction.vonMangoldt l)
        have hnot : (n / d).divisors.filter (fun l => ¬ l ≤ V) = (n / d).divisors.filter (fun l => V < l) := by
          ext l; simp [not_le]
        rw [hnot] at hsplit
        linarith
      rw [h23]
      have hcomb :
          ∑ d ∈ n.divisors.filter (fun d => d ≤ U),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
              ∑ l ∈ (n / d).divisors.filter (fun l => V < l), ArithmeticFunction.vonMangoldt l +
          ∑ d ∈ n.divisors.filter (fun d => U < d),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
              ∑ l ∈ (n / d).divisors.filter (fun l => V < l), ArithmeticFunction.vonMangoldt l =
          ∑ d ∈ n.divisors,
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
              ∑ l ∈ (n / d).divisors.filter (fun l => V < l), ArithmeticFunction.vonMangoldt l := by
        have hsplit := Finset.sum_filter_add_sum_filter_not n.divisors (fun d => d ≤ U)
          (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ l ∈ (n / d).divisors.filter (fun l => V < l), ArithmeticFunction.vonMangoldt l)
        have hnot : n.divisors.filter (fun d => ¬ d ≤ U) = n.divisors.filter (fun d => U < d) := by
          ext d; simp [not_le]
        rw [hnot] at hsplit
        exact hsplit
      rw [hcomb]
      -- Swap d and l over divisors of n
      have hswap :
          ∑ d ∈ n.divisors,
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
              ∑ l ∈ (n / d).divisors.filter (fun l => V < l), ArithmeticFunction.vonMangoldt l =
          ∑ l ∈ n.divisors.filter (fun l => V < l),
            ArithmeticFunction.vonMangoldt l *
              ∑ d ∈ (n / l).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) := by
        have hlhs :
            ∑ d ∈ n.divisors,
              ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
                ∑ l ∈ (n / d).divisors.filter (fun l => V < l), ArithmeticFunction.vonMangoldt l =
            ∑ d ∈ n.divisors, ∑ l ∈ n.divisors.filter (fun l => V < l),
              if d * l ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt l else 0 := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
          have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn hn1
          have hnd0 : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨Nat.pos_iff_ne_zero.mp hdpos, Nat.le_of_dvd hn1 hdn⟩
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext l
          simp only [Finset.mem_filter, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨hlnd, _⟩, hlV⟩
            have hdl : d * l ∣ n := by
              have := mul_dvd_mul_left d hlnd
              rwa [Nat.mul_div_cancel' hdn] at this
            exact ⟨⟨⟨(dvd_mul_left l d).trans hdl, hn0⟩, hlV⟩, hdl⟩
          · rintro ⟨⟨_, hlV⟩, hdl⟩
            obtain ⟨k, hk⟩ := hdl
            refine ⟨⟨⟨k, Nat.eq_of_mul_eq_mul_left hdpos (by rw [Nat.mul_div_cancel' hdn, ← mul_assoc, hk])⟩, hnd0⟩, hlV⟩
        have hrhs :
            ∑ l ∈ n.divisors.filter (fun l => V < l),
              ArithmeticFunction.vonMangoldt l *
                ∑ d ∈ (n / l).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) =
            ∑ l ∈ n.divisors.filter (fun l => V < l), ∑ d ∈ n.divisors,
              if d * l ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt l else 0 := by
          refine Finset.sum_congr rfl fun l hl => ?_
          have hln : l ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hl).1).1
          have hlpos : 0 < l := Nat.pos_of_dvd_of_pos hln hn1
          have hnl0 : n / l ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨Nat.pos_iff_ne_zero.mp hlpos, Nat.le_of_dvd hn1 hln⟩
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun d _ => mul_comm _ _)
          ext d
          simp only [Finset.mem_filter, Nat.mem_divisors]
          constructor
          · rintro ⟨hdnl, _⟩
            have hdl : d * l ∣ n := by
              have := mul_dvd_mul_right hdnl l
              rwa [Nat.div_mul_cancel hln] at this
            exact ⟨⟨(dvd_mul_right d l).trans hdl, hn0⟩, hdl⟩
          · rintro ⟨_, hdl⟩
            obtain ⟨k, hk⟩ := hdl
            refine ⟨⟨k, Nat.eq_of_mul_eq_mul_right hlpos (by rw [Nat.div_mul_cancel hln, mul_right_comm, hk])⟩, hnl0⟩
        rw [hlhs, hrhs, Finset.sum_comm]
      rw [hswap]
      have hmoeb : ∀ l ∈ n.divisors.filter (fun l => V < l),
          ∑ d ∈ (n / l).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) =
            if l = n then (1 : ℝ) else 0 := by
        intro l hl
        have hln : l ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hl).1).1
        rw [sum_moebius_divisors_real]
        have hiff : n / l = 1 ↔ l = n := by
          constructor
          · intro h1
            have := Nat.div_mul_cancel hln
            rw [h1, one_mul] at this
            exact this
          · intro heq; subst heq; exact Nat.div_self hn1
        simp [hiff]
      rw [Finset.sum_congr rfl (fun l hl => by rw [hmoeb l hl])]
      simp [Nat.mem_divisors, hn0, hnV]
  · -- Part (b): GCD reduction for Möbius sum
    intro M d hM hd g d' M'
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left M hd
    have hgd : g ∣ d := Nat.gcd_dvd_left d M
    have hgM : g ∣ M := Nat.gcd_dvd_right d M
    have hd_eq : d = g * d' := (Nat.mul_div_cancel' hgd).symm
    have hM_eq : M = g * M' := (Nat.mul_div_cancel' hgM).symm
    have hbij :
        ∑ n ∈ (Finset.Ico 1 M).filter (fun n => d ∣ n),
          ((ArithmeticFunction.moebius (M - n) : ℤ) : ℝ) =
        ∑ k ∈ (Finset.Ico 1 M').filter (fun k => d' ∣ k),
          ((ArithmeticFunction.moebius (g * (M' - k)) : ℤ) : ℝ) := by
      symm
      refine Finset.sum_bij (fun k _ => g * k) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
        refine ⟨⟨Nat.mul_pos hg_pos hk.1.1, ?_⟩, ?_⟩
        · rw [hM_eq]; exact Nat.mul_lt_mul_of_pos_left hk.1.2 hg_pos
        · rw [hd_eq]; exact mul_dvd_mul_left g hk.2
      · intro k₁ _ k₂ _ h; exact Nat.eq_of_mul_eq_mul_left hg_pos h
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Ico] at hn
        have hgn : g ∣ n := hgd.trans hn.2
        refine ⟨n / g, ?_, Nat.mul_div_cancel' hgn⟩
        simp only [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hgn) hg_pos, ?_⟩, ?_⟩
        · have : g * (n / g) < g * M' := by rw [Nat.mul_div_cancel' hgn, ← hM_eq]; exact hn.1.2
          exact (Nat.mul_lt_mul_left hg_pos).mp this
        · obtain ⟨q, hq⟩ := hn.2
          refine ⟨q, Nat.eq_of_mul_eq_mul_left hg_pos ?_⟩
          rw [Nat.mul_div_cancel' hgn, ← mul_assoc, ← hd_eq, hq]
      · intro k _
        rw [hM_eq, ← Nat.mul_sub]
    rw [hbij, Finset.mul_sum]
    have hterm : ∀ k ∈ (Finset.Ico 1 M').filter (fun k => d' ∣ k),
        ((ArithmeticFunction.moebius (g * (M' - k)) : ℤ) : ℝ) =
        if Nat.Coprime (M' - k) g then
          ((ArithmeticFunction.moebius g : ℤ) : ℝ) * ((ArithmeticFunction.moebius (M' - k) : ℤ) : ℝ)
        else 0 := by
      intro k _
      by_cases hcop : Nat.Coprime (M' - k) g
      · rw [if_pos hcop]
        have hm := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop.symm
        exact_mod_cast hm
      · rw [if_neg hcop]
        have hz := moebius_mul_of_not_coprime (fun hc => hcop hc.symm)
        simp [hz]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.filter_filter]
  · -- Part (c): Moving cut decomposition
    intro f M D hM hD R_gold S1 S2
    have hdecomp : R_gold = S1 + S2 := by
      have h1 : R_gold =
          ∑ n ∈ Finset.Ico 1 M,
            ∑ d ∈ n.divisors, f (M - n) * ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (((n / d : ℕ) : ℝ)) := by
        dsimp only [R_gold]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [vonMangoldt_eq_sum_moebius_log n, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by ring
      have hsplit : R_gold =
          (∑ n ∈ Finset.Ico 1 M, ∑ d ∈ n.divisors.filter (fun d => d ≤ D),
            f (M - n) * ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (((n / d : ℕ) : ℝ))) +
          (∑ n ∈ Finset.Ico 1 M, ∑ d ∈ n.divisors.filter (fun d => D < d),
            f (M - n) * ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (((n / d : ℕ) : ℝ))) := by
        rw [h1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        have hs := Finset.sum_filter_add_sum_filter_not n.divisors (fun d => d ≤ D)
          (fun d => f (M - n) * ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (((n / d : ℕ) : ℝ)))
        have hnot : n.divisors.filter (fun d => ¬ d ≤ D) = n.divisors.filter (fun d => D < d) := by
          ext d; simp [not_le]
        rw [hnot] at hs
        exact hs.symm
      rw [hsplit]
      congr 1
      · -- First part equals S1
        have hs1 :
            ∑ n ∈ Finset.Ico 1 M, ∑ d ∈ n.divisors.filter (fun d => d ≤ D),
              f (M - n) * ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (((n / d : ℕ) : ℝ)) =
            ∑ n ∈ Finset.Ico 1 M, ∑ d ∈ Finset.Icc 1 D,
              if d ∣ n then f (M - n) * ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (((n / d : ℕ) : ℝ)) else 0 := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
          have hn0 : n ≠ 0 := by omega
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext d
          simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨hdn, _⟩, hdD⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hdn hn1, hdD⟩, hdn⟩
          · rintro ⟨⟨_, hdD⟩, hdn⟩; exact ⟨⟨hdn, hn0⟩, hdD⟩
        rw [hs1, Finset.sum_comm]
        dsimp only [S1]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
      · -- Second part equals S2
        have hbij_div : ∀ n ∈ Finset.Ico 1 M,
            ∑ d ∈ n.divisors.filter (fun d => D < d),
              f (M - n) * ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (((n / d : ℕ) : ℝ)) =
            ∑ k ∈ n.divisors.filter (fun k => D * k < n),
              f (M - n) * ((ArithmeticFunction.moebius (n / k) : ℤ) : ℝ) * Real.log (k : ℝ) := by
          intro n hn
          have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
          have hn0 : n ≠ 0 := by omega
          refine Finset.sum_bij (fun d _ => n / d) ?_ ?_ ?_ ?_
          · intro d hd
            simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
            have hdn := hd.1.1
            have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn hn1
            refine ⟨⟨Nat.div_dvd_of_dvd hdn, hn0⟩, ?_⟩
            have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
            have hkpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn1 hdn) hdpos
            calc D * (n / d) < d * (n / d) := Nat.mul_lt_mul_of_pos_right hd.2 hkpos
              _ = n := hmul
          · intro d₁ hd₁ d₂ hd₂ heq
            have h1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₁).1).1
            have h2 := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₂).1).1
            have e1 := Nat.mul_div_cancel' h1
            have e2 := Nat.mul_div_cancel' h2
            rw [heq] at e1
            have hkpos : 0 < n / d₂ := Nat.div_pos (Nat.le_of_dvd hn1 h2) (Nat.pos_of_dvd_of_pos h2 hn1)
            exact Nat.eq_of_mul_eq_mul_right hkpos (e1.trans e2.symm)
          · intro k hk
            simp only [Finset.mem_filter, Nat.mem_divisors] at hk
            have hkn := hk.1.1
            have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hkn hn1
            refine ⟨n / k, ?_, ?_⟩
            · simp only [Finset.mem_filter, Nat.mem_divisors]
              refine ⟨⟨Nat.div_dvd_of_dvd hkn, hn0⟩, ?_⟩
              have hmul : (n / k) * k = n := Nat.div_mul_cancel hkn
              exact (Nat.mul_lt_mul_right hkpos).mp (hmul.symm ▸ hk.2)
            · exact Nat.div_div_self hkn hn0
          · intro d hd
            have hdn := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
            rw [Nat.div_div_self hdn hn0]
        rw [Finset.sum_congr rfl hbij_div]
        have hs2 :
            ∑ n ∈ Finset.Ico 1 M, ∑ k ∈ n.divisors.filter (fun k => D * k < n),
              f (M - n) * ((ArithmeticFunction.moebius (n / k) : ℤ) : ℝ) * Real.log (k : ℝ) =
            ∑ n ∈ Finset.Ico 1 M, ∑ k ∈ Finset.Ico 1 ((M + D - 1) / D),
              if k ∣ n ∧ D * k < n then
                f (M - n) * ((ArithmeticFunction.moebius (n / k) : ℤ) : ℝ) * Real.log (k : ℝ)
              else 0 := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
          have hnM : n < M := (Finset.mem_Ico.mp hn).2
          have hn0 : n ≠ 0 := by omega
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext k
          simp only [Finset.mem_filter, Finset.mem_Ico, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨hkn, _⟩, hDk⟩
            refine ⟨⟨Nat.pos_of_dvd_of_pos hkn hn1, (mul_lt_iff_lt_ceilDiv hD hM).mp (hDk.trans hnM)⟩, hkn, hDk⟩
          · rintro ⟨_, hkn, hDk⟩
            exact ⟨⟨hkn, hn0⟩, hDk⟩
        rw [hs2, Finset.sum_comm]
        dsimp only [S2]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_bij (fun n _ => M - n) ?_ ?_ ?_ ?_
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          have : M - (M - n) = n := by omega
          rw [this]; exact hn.2.1
        · intro n₁ hn₁ n₂ hn₂ h
          have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn₁).1).2
          have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn₂).1).2
          omega
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_Ico] at hm
          refine ⟨M - m, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_Ico]
          refine ⟨⟨by omega, by omega⟩, hm.2, by omega⟩
        · intro n hn
          have hnM := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2
          have hmn : M - (M - n) = n := by omega
          rw [hmn]; ring
    exact ⟨hdecomp, fun h0 => by linarith⟩
