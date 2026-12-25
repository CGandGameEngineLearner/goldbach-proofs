import Mathlib

private lemma part1_core (Q : ℕ) (hQ : 1 ≤ Q) :
    let ramanujan : ℕ → ℕ → ℝ := fun q n =>
      ∑ d ∈ (Nat.gcd q n).divisors, (d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ)
    let wQ : ℕ → ℝ := fun d =>
      (d : ℝ) * ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => d ∣ q),
        (ArithmeticFunction.moebius q : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ) /
          (Nat.totient q : ℝ)
    (∀ n : ℕ, 1 ≤ n →
      (∑ q ∈ Finset.Icc 1 Q,
        (ArithmeticFunction.moebius q : ℝ) / (Nat.totient q : ℝ) * ramanujan q n) =
      ∑ d ∈ n.divisors.filter (fun d => d ≤ Q), wQ d) ∧
    (∀ d : ℕ, 1 ≤ d → ¬ Squarefree d → wQ d = 0) ∧
    (∀ d : ℕ, 1 ≤ d → Squarefree d →
      wQ d =
        ((d : ℝ) * (ArithmeticFunction.moebius d : ℝ) / (Nat.totient d : ℝ)) *
          ∑ r ∈ (Finset.Icc 1 (Q / d)).filter (fun r => Nat.Coprime r d),
            (ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ)) := by
  classical
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hstep1 : ∀ q ∈ Finset.Icc 1 Q,
        (ArithmeticFunction.moebius q : ℝ) / (Nat.totient q : ℝ) *
          ∑ d ∈ (Nat.gcd q n).divisors, (d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ) =
        ∑ d ∈ n.divisors.filter (fun d => d ≤ Q),
          if d ∣ q then
            (d : ℝ) * ((ArithmeticFunction.moebius q : ℝ) *
              (ArithmeticFunction.moebius (q / d) : ℝ) / (Nat.totient q : ℝ))
          else 0 := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hset : (Nat.gcd q n).divisors = (n.divisors.filter (fun d => d ≤ Q)).filter (fun d => d ∣ q) := by
        ext d
        simp only [Nat.mem_divisors, Finset.mem_filter]
        constructor
        · rintro ⟨hd, hne⟩
          have hdq : d ∣ q := hd.trans (Nat.gcd_dvd_left q n)
          have hdn : d ∣ n := hd.trans (Nat.gcd_dvd_right q n)
          have hdle : d ≤ Q := (Nat.le_of_dvd (by omega) hdq).trans hqQ
          exact ⟨⟨⟨hdn, by omega⟩, hdle⟩, hdq⟩
        · rintro ⟨⟨⟨hdn, _⟩, _⟩, hdq⟩
          refine ⟨Nat.dvd_gcd hdq hdn, ?_⟩
          exact Nat.gcd_ne_zero_left (by omega)
      rw [hset]
      refine Finset.sum_congr rfl fun d _ => ?_
      ring
    calc
      ∑ q ∈ Finset.Icc 1 Q,
          (ArithmeticFunction.moebius q : ℝ) / (Nat.totient q : ℝ) *
            ∑ d ∈ (Nat.gcd q n).divisors, (d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ)
          = ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ n.divisors.filter (fun d => d ≤ Q),
              if d ∣ q then
                (d : ℝ) * ((ArithmeticFunction.moebius q : ℝ) *
                  (ArithmeticFunction.moebius (q / d) : ℝ) / (Nat.totient q : ℝ))
              else 0 := Finset.sum_congr rfl hstep1
      _ = ∑ d ∈ n.divisors.filter (fun d => d ≤ Q), ∑ q ∈ Finset.Icc 1 Q,
            if d ∣ q then
              (d : ℝ) * ((ArithmeticFunction.moebius q : ℝ) *
                (ArithmeticFunction.moebius (q / d) : ℝ) / (Nat.totient q : ℝ))
            else 0 := Finset.sum_comm
      _ = ∑ d ∈ n.divisors.filter (fun d => d ≤ Q),
            (d : ℝ) * ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => d ∣ q),
              (ArithmeticFunction.moebius q : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ) /
                (Nat.totient q : ℝ) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← Finset.sum_filter, ← Finset.mul_sum]
  · intro d hd hnsq
    have hsum0 : ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => d ∣ q),
        (ArithmeticFunction.moebius q : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ) /
          (Nat.totient q : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      have hdq : d ∣ q := (Finset.mem_filter.mp hq).2
      have hqnsq : ¬ Squarefree q := fun hsq => hnsq (hsq.squarefree_of_dvd hdq)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hqnsq]
      simp
    rw [hsum0, mul_zero]
  · intro d hd hdsq
    have hreindex : ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => d ∣ q),
        (ArithmeticFunction.moebius q : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ) /
          (Nat.totient q : ℝ) =
        ∑ r ∈ Finset.Icc 1 (Q / d),
          (ArithmeticFunction.moebius (d * r) : ℝ) * (ArithmeticFunction.moebius r : ℝ) /
            (Nat.totient (d * r) : ℝ) := by
      symm
      refine Finset.sum_bij (fun r _ => d * r) ?_ ?_ ?_ ?_
      · intro r hr
        rcases Finset.mem_Icc.mp hr with ⟨hr1, hrQ⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨?_, ?_⟩, dvd_mul_right d r⟩
        · exact Nat.mul_pos hd hr1
        · exact (Nat.mul_le_mul_left d hrQ).trans (Nat.mul_div_le Q d)
      · intro r₁ _ r₂ _ heq
        exact Nat.eq_of_mul_eq_mul_left (by omega) heq
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_Icc] at hq
        rcases hq.2 with ⟨r, rfl⟩
        refine ⟨r, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · by_contra h0
          have hr0 : r = 0 := by omega
          rw [hr0, mul_zero] at hq
          omega
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hq.1.2)
      · intro r _
        rw [Nat.mul_div_cancel_left r (by omega)]
    rw [hreindex]
    have hterm : ∑ r ∈ Finset.Icc 1 (Q / d),
        (ArithmeticFunction.moebius (d * r) : ℝ) * (ArithmeticFunction.moebius r : ℝ) /
          (Nat.totient (d * r) : ℝ) =
        ∑ r ∈ (Finset.Icc 1 (Q / d)).filter (fun r => Nat.Coprime r d),
          ((ArithmeticFunction.moebius d : ℝ) / (Nat.totient d : ℝ)) *
            ((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hcop : Nat.Coprime r d
      · rw [if_pos hcop]
        have hmu : ArithmeticFunction.moebius (d * r) =
            ArithmeticFunction.moebius d * ArithmeticFunction.moebius r :=
          ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop.symm
        have hphi : Nat.totient (d * r) = Nat.totient d * Nat.totient r :=
          Nat.totient_mul hcop.symm
        rw [hmu, hphi]
        push_cast
        ring
      · rw [if_neg hcop]
        have hng : Nat.gcd r d ≠ 1 := by
          intro h1
          exact hcop h1
        obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hng
        have hpr : p ∣ r := hpdvd.trans (Nat.gcd_dvd_left r d)
        have hpd : p ∣ d := hpdvd.trans (Nat.gcd_dvd_right r d)
        have hpp : p * p ∣ d * r := Nat.mul_dvd_mul hpd hpr
        have hnsq : ¬ Squarefree (d * r) := fun hsq =>
          hp.ne_one (Nat.isUnit_iff.mp (hsq p hpp))
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
        simp
    rw [hterm, ← Finset.mul_sum]
    ring

private lemma squarefree_finset_lcm {α : Type*} (s : Finset α) (q : α → ℕ)
    (hq : ∀ i ∈ s, Squarefree (q i)) : Squarefree (s.lcm q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.lcm_insert]
    have hsqa : Squarefree (q a) := hq a (Finset.mem_insert_self a s)
    have hsqs : Squarefree (s.lcm q) := ih (fun i hi => hq i (Finset.mem_insert_of_mem hi))
    have hpa_pos : 0 < q a := Nat.pos_of_ne_zero hsqa.ne_zero
    have hps_pos : 0 < s.lcm q := Nat.pos_of_ne_zero hsqs.ne_zero
    change Squarefree (Nat.lcm (q a) (s.lcm q))
    rw [Nat.squarefree_iff_factorization_le_one (Nat.lcm_ne_zero hsqa.ne_zero hsqs.ne_zero)]
    intro p
    rw [Nat.factorization_lcm hsqa.ne_zero hsqs.ne_zero, Finsupp.sup_apply]
    have h1 := (Nat.squarefree_iff_factorization_le_one hsqa.ne_zero).mp hsqa p
    have h2 := (Nat.squarefree_iff_factorization_le_one hsqs.ne_zero).mp hsqs p
    exact sup_le h1 h2

private lemma prime_dvd_finset_prod {R : Type*} [CommMonoidWithZero R] {α : Type*}
    {p : R} (hp : Prime p) {s : Finset α} {f : α → R} (h : p ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp at h
    exact (hp.not_unit (isUnit_of_dvd_one h)).elim
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_or_dvd h with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · rcases ih hps with ⟨i, hi, hpi⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

private lemma part2_core (k : ℕ) (q : Fin (2 * k) → ℕ) (a : Fin (2 * k) → ℤ)
    (hk : 1 ≤ k) (hq : ∀ i, 1 ≤ q i ∧ Squarefree (q i))
    (hcop : ∀ i, IsCoprime (a i) (q i : ℤ))
    (hm : ∃ m : ℤ, (∑ i : Fin (2 * k), (a i : ℚ) / (q i : ℚ)) = (m : ℚ)) :
    (∀ p : ℕ, p.Prime → p ∣ (∏ i : Fin (2 * k), q i) →
      2 ≤ (Finset.univ.filter (fun i : Fin (2 * k) => p ∣ q i)).card) ∧
    Squarefree (Finset.univ.lcm q) ∧
    ((Finset.univ.lcm q) ^ 2 ∣ ∏ i : Fin (2 * k), q i) ∧
    (∀ R : ℕ, (∀ i : Fin (2 * k), q i ≤ R) → Finset.univ.lcm q ≤ R ^ k) := by
  classical
  rcases hm with ⟨m, hm⟩
  have hq_pos : ∀ i, 0 < q i := fun i => (hq i).1
  have hq_ne : ∀ i, q i ≠ 0 := fun i => Nat.ne_of_gt (hq_pos i)
  have hpair : ∀ p : ℕ, p.Prime → p ∣ (∏ i : Fin (2 * k), q i) →
      2 ≤ (Finset.univ.filter (fun i : Fin (2 * k) => p ∣ q i)).card := by
    intro p hp hpdvd
    obtain ⟨i₀, _, hi₀⟩ := prime_dvd_finset_prod (Nat.Prime.prime hp) hpdvd
    by_contra hlt
    push Not at hlt
    have huniq : ∀ j : Fin (2 * k), j ≠ i₀ → ¬ p ∣ q j := by
      intro j hj hpj
      have hsub : ({i₀, j} : Finset (Fin (2 * k))) ⊆ Finset.univ.filter (fun i => p ∣ q i) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl <;> assumption
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hj.symm] at hc
      omega
    set P : ℤ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℤ)
    have hrat_eq : ((a i₀ : ℚ) * (P : ℚ)) / (q i₀ : ℚ) =
        ((m : ℤ) * P - ∑ i ∈ Finset.univ.erase i₀,
          (a i : ℤ) * ∏ j ∈ (Finset.univ.erase i₀).erase i, (q j : ℤ) : ℤ) := by
      have hmulP := congr_arg (fun x : ℚ => x * (P : ℚ)) hm
      rw [Finset.sum_mul] at hmulP
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun i : Fin (2 * k) => ((a i : ℚ) / (q i : ℚ)) * (P : ℚ)) (Finset.mem_univ i₀)
      rw [← hsplit] at hmulP
      have herase_eq : ∑ i ∈ Finset.univ.erase i₀, ((a i : ℚ) / (q i : ℚ)) * (P : ℚ) =
          ∑ i ∈ Finset.univ.erase i₀,
            ((a i : ℤ) * ∏ j ∈ (Finset.univ.erase i₀).erase i, (q j : ℤ) : ℚ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hPsplit : (P : ℚ) = (q i : ℚ) *
            ∏ j ∈ (Finset.univ.erase i₀).erase i, (q j : ℚ) := by
          dsimp only [P]
          push_cast
          exact (Finset.mul_prod_erase (Finset.univ.erase i₀) (fun j => (q j : ℚ)) hi).symm
        have hqi_ne : (q i : ℚ) ≠ 0 := by exact_mod_cast hq_ne i
        rw [hPsplit]
        field_simp
        push_cast
        ring
      rw [herase_eq] at hmulP
      push_cast
      have hqi0_eq : ((a i₀ : ℚ) / (q i₀ : ℚ)) * (P : ℚ) = (a i₀ : ℚ) * (P : ℚ) / (q i₀ : ℚ) := by
        ring
      rw [hqi0_eq] at hmulP
      push_cast at hmulP ⊢
      linarith
    have hqi0_ne : (q i₀ : ℚ) ≠ 0 := by exact_mod_cast hq_ne i₀
    set Z : ℤ := m * P - ∑ i ∈ Finset.univ.erase i₀,
      a i * ∏ j ∈ (Finset.univ.erase i₀).erase i, (q j : ℤ)
    have hint_eq : a i₀ * P = (q i₀ : ℤ) * Z := by
      have hq' : (a i₀ : ℚ) * (P : ℚ) = (q i₀ : ℚ) * (Z : ℚ) := by
        have := (div_eq_iff hqi0_ne).mp hrat_eq
        linarith
      exact_mod_cast hq'
    have hpdvd_prod : (p : ℤ) ∣ a i₀ * P := by
      have h1 : (p : ℤ) ∣ (q i₀ : ℤ) := by exact_mod_cast hi₀
      rw [hint_eq]
      exact h1.trans (dvd_mul_right _ _)
    have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_prime_int.dvd_or_dvd hpdvd_prod with hpa | hpP
    · have h1 : (p : ℤ) ∣ (q i₀ : ℤ) := by exact_mod_cast hi₀
      have hp_unit : IsUnit (p : ℤ) := (hcop i₀).isUnit_of_dvd' hpa h1
      exact hp_prime_int.not_unit hp_unit
    · obtain ⟨j, hjmem, hpj⟩ := prime_dvd_finset_prod hp_prime_int hpP
      have hjne : j ≠ i₀ := (Finset.mem_erase.mp hjmem).1
      have hpj_nat : p ∣ q j := by exact_mod_cast hpj
      exact huniq j hjne hpj_nat
  have hsq_lcm : Squarefree (Finset.univ.lcm q) :=
    squarefree_finset_lcm Finset.univ q (fun i _ => (hq i).2)
  have hlcm_dvd_prod : Finset.univ.lcm q ∣ ∏ i : Fin (2 * k), q i := by
    refine Finset.lcm_dvd fun i _ => ?_
    exact Finset.dvd_prod_of_mem q (Finset.mem_univ i)
  have hprod_ne : (∏ i : Fin (2 * k), q i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hq_ne i)
  have hlcm_ne : Finset.univ.lcm q ≠ 0 := hsq_lcm.ne_zero
  have hsq_dvd : (Finset.univ.lcm q) ^ 2 ∣ ∏ i : Fin (2 * k), q i := by
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hlcm_ne) hprod_ne]
    intro p
    by_cases hp : p.Prime
    · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      by_cases hpdvd : p ∣ ∏ i : Fin (2 * k), q i
      · have h2le := hpair p hp hpdvd
        have hfact_lcm : (Finset.univ.lcm q).factorization p ≤ 1 :=
          (Nat.squarefree_iff_factorization_le_one hlcm_ne).mp hsq_lcm p
        have hfact_prod : 2 ≤ (∏ i : Fin (2 * k), q i).factorization p := by
          rw [Nat.factorization_prod (fun i _ => hq_ne i)]
          rw [Finset.sum_apply']
          calc
            2 ≤ (Finset.univ.filter (fun i : Fin (2 * k) => p ∣ q i)).card := h2le
            _ = ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 * k) => p ∣ q i), 1 := by simp
            _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * k) => p ∣ q i), (q i).factorization p := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hpi : p ∣ q i := (Finset.mem_filter.mp hi).2
              exact hp.dvd_iff_one_le_factorization (hq_ne i) |>.mp hpi
            _ ≤ ∑ i : Fin (2 * k), (q i).factorization p :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        omega
      · have hnot : ¬ p ∣ Finset.univ.lcm q := fun h => hpdvd (h.trans hlcm_dvd_prod)
        rw [Nat.factorization_eq_zero_of_not_dvd hnot, Nat.factorization_eq_zero_of_not_dvd hpdvd]
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
  refine ⟨hpair, hsq_lcm, hsq_dvd, ?_⟩
  intro R hR
  have hsq_le : (Finset.univ.lcm q) ^ 2 ≤ (R ^ k) ^ 2 := by
    calc
      (Finset.univ.lcm q) ^ 2 ≤ ∏ i : Fin (2 * k), q i :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero hprod_ne) hsq_dvd
      _ ≤ ∏ _i : Fin (2 * k), R := Finset.prod_le_prod' fun i _ => hR i
      _ = R ^ (2 * k) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (R ^ k) ^ 2 := by rw [mul_comm, pow_mul]
  exact le_of_pow_le_pow_left₀ (by norm_num) (Nat.zero_le _) hsq_le

private lemma part3_core (D d₁ d₂ : ℕ) (b₁ b₂ : ℤ)
    (hD : 1 ≤ D) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hdvd₁ : (d₁ : ℤ) ∣ b₁ ^ 2 + (D : ℤ)) (hdvd₂ : (d₂ : ℤ) ∣ b₂ ^ 2 + (D : ℤ)) :
    (∃ K : ℤ, 0 ≤ K ∧
      ((d₁ * d₂ : ℕ) : ℝ) *
        (((b₁ : ℝ) / (d₁ : ℝ) - (b₂ : ℝ) / (d₂ : ℝ)) ^ 2 +
          (D : ℝ) * ((1 : ℝ) / (d₁ : ℝ) - (1 : ℝ) / (d₂ : ℝ)) ^ 2) = (K : ℝ)) ∧
    ((b₁, d₁) ≠ (b₂, d₂) →
      1 / ((d₁ * d₂ : ℕ) : ℝ) ≤
        ((b₁ : ℝ) / (d₁ : ℝ) - (b₂ : ℝ) / (d₂ : ℝ)) ^ 2 +
          (D : ℝ) * ((1 : ℝ) / (d₁ : ℝ) - (1 : ℝ) / (d₂ : ℝ)) ^ 2) := by
  rcases hdvd₁ with ⟨k₁, hk₁⟩
  rcases hdvd₂ with ⟨k₂, hk₂⟩
  set K : ℤ := (d₂ : ℤ) * k₁ + (d₁ : ℤ) * k₂ - 2 * (b₁ * b₂ + (D : ℤ))
  have hd1_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast (by omega : 0 < d₁)
  have hd2_pos : (0 : ℝ) < (d₂ : ℝ) := by exact_mod_cast (by omega : 0 < d₂)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hprod_pos : (0 : ℝ) < ((d₁ * d₂ : ℕ) : ℝ) := by
    push_cast; positivity
  have hident : ((d₁ * d₂ : ℕ) : ℝ) *
      (((b₁ : ℝ) / (d₁ : ℝ) - (b₂ : ℝ) / (d₂ : ℝ)) ^ 2 +
        (D : ℝ) * ((1 : ℝ) / (d₁ : ℝ) - (1 : ℝ) / (d₂ : ℝ)) ^ 2) = (K : ℝ) := by
    have hk1R : (b₁ : ℝ) ^ 2 + (D : ℝ) = (d₁ : ℝ) * (k₁ : ℝ) := by exact_mod_cast hk₁
    have hk2R : (b₂ : ℝ) ^ 2 + (D : ℝ) = (d₂ : ℝ) * (k₂ : ℝ) := by exact_mod_cast hk₂
    have hKR : (K : ℝ) = (d₂ : ℝ) * (k₁ : ℝ) + (d₁ : ℝ) * (k₂ : ℝ) - 2 * ((b₁ : ℝ) * (b₂ : ℝ) + (D : ℝ)) := by
      dsimp only [K]; push_cast; ring
    rw [hKR]
    push_cast
    field_simp
    linear_combination (d₂ : ℝ) ^ 2 * hk1R + (d₁ : ℝ) ^ 2 * hk2R
  have hK_nn : 0 ≤ K := by
    have hnn : (0 : ℝ) ≤ (K : ℝ) := by
      rw [← hident]
      have hsq1 : (0 : ℝ) ≤ ((b₁ : ℝ) / (d₁ : ℝ) - (b₂ : ℝ) / (d₂ : ℝ)) ^ 2 := sq_nonneg _
      have hsq2 : (0 : ℝ) ≤ (D : ℝ) * ((1 : ℝ) / (d₁ : ℝ) - (1 : ℝ) / (d₂ : ℝ)) ^ 2 :=
        mul_nonneg (le_of_lt hD_pos) (sq_nonneg _)
      exact mul_nonneg (le_of_lt hprod_pos) (by linarith)
    exact_mod_cast hnn
  refine ⟨⟨K, hK_nn, hident⟩, ?_⟩
  intro hne
  have hK_ne0 : K ≠ 0 := by
    intro hK0
    rw [hK0] at hident
    push_cast at hident
    have hsum0 : ((b₁ : ℝ) / (d₁ : ℝ) - (b₂ : ℝ) / (d₂ : ℝ)) ^ 2 +
        (D : ℝ) * ((1 : ℝ) / (d₁ : ℝ) - (1 : ℝ) / (d₂ : ℝ)) ^ 2 = 0 :=
      (mul_eq_zero.mp hident).resolve_left (by push_cast; exact ne_of_gt (mul_pos hd1_pos hd2_pos))
    have hsq1 : (0 : ℝ) ≤ ((b₁ : ℝ) / (d₁ : ℝ) - (b₂ : ℝ) / (d₂ : ℝ)) ^ 2 := sq_nonneg _
    have hsq2 : (0 : ℝ) ≤ (D : ℝ) * ((1 : ℝ) / (d₁ : ℝ) - (1 : ℝ) / (d₂ : ℝ)) ^ 2 :=
      mul_nonneg (le_of_lt hD_pos) (sq_nonneg _)
    have hb_sq0 : ((b₁ : ℝ) / (d₁ : ℝ) - (b₂ : ℝ) / (d₂ : ℝ)) ^ 2 = 0 := by linarith
    have hd_sq0 : (D : ℝ) * ((1 : ℝ) / (d₁ : ℝ) - (1 : ℝ) / (d₂ : ℝ)) ^ 2 = 0 := by linarith
    have hd_eqR : (1 : ℝ) / (d₁ : ℝ) = (1 : ℝ) / (d₂ : ℝ) := by
      have h0 := (mul_eq_zero.mp hd_sq0).resolve_left (ne_of_gt hD_pos)
      linarith [sq_eq_zero_iff.mp h0]
    have hd_eq : d₁ = d₂ := by
      have hR : (d₁ : ℝ) = (d₂ : ℝ) := by
        field_simp at hd_eqR
        linarith
      exact_mod_cast hR
    have hb_eqR : (b₁ : ℝ) / (d₁ : ℝ) = (b₂ : ℝ) / (d₂ : ℝ) := by
      linarith [sq_eq_zero_iff.mp hb_sq0]
    rw [hd_eq] at hb_eqR
    have hb_eq : b₁ = b₂ := by
      have hR : (b₁ : ℝ) = (b₂ : ℝ) := by
        field_simp at hb_eqR
        linarith
      exact_mod_cast hR
    exact hne (Prod.ext hb_eq hd_eq)
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by
    have : 1 ≤ K := by omega
    exact_mod_cast this
  rw [div_le_iff₀ hprod_pos]
  linarith [hident, hK_ge1]

private lemma mul_zero_of_lt {f g : ArithmeticFunction ℝ} {M N : ℕ}
    (hf : ∀ d, d < M → f d = 0) (hg : ∀ d, d < N → g d = 0) :
    ∀ d, d < M * N → (f * g) d = 0 := by
  intro d hd
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hmul : x.1 * x.2 = d := (Nat.mem_divisorsAntidiagonal.mp hx).1
  by_cases h1 : x.1 < M
  · rw [hf x.1 h1, zero_mul]
  · have h2 : x.2 < N := by
      by_contra hge
      have := Nat.mul_le_mul (Nat.le_of_not_lt h1) (Nat.le_of_not_lt hge)
      omega
    rw [hg x.2 h2, mul_zero]

private lemma part4_core (U n : ℕ) (hU : 1 ≤ U) (hn : 1 ≤ n) (hlt : n < U ^ 3) :
    let μU : ArithmeticFunction ℝ :=
      ⟨fun d => if d ≤ U then (ArithmeticFunction.moebius d : ℝ) else 0, by simp⟩
    let oneF : ArithmeticFunction ℝ := ⟨fun d => if d = 0 then 0 else (1 : ℝ), rfl⟩
    let logF : ArithmeticFunction ℝ := ArithmeticFunction.log
    ArithmeticFunction.vonMangoldt n =
      3 * (μU * logF) n -
      3 * (μU * μU * oneF * logF) n +
      (μU * μU * μU * oneF * oneF * logF) n := by
  dsimp only
  set μU : ArithmeticFunction ℝ :=
    ⟨fun d => if d ≤ U then (ArithmeticFunction.moebius d : ℝ) else 0, by simp⟩
  set oneF : ArithmeticFunction ℝ := ⟨fun d => if d = 0 then 0 else (1 : ℝ), rfl⟩
  set logF : ArithmeticFunction ℝ := ArithmeticFunction.log
  set E : ArithmeticFunction ℝ := 1 - μU * oneF
  have hE_zero : ∀ d, d < U + 1 → E d = 0 := by
    intro d hd
    by_cases hd0 : d = 0
    · subst hd0; simp [E]
    · by_cases hd1 : d = 1
      · subst hd1
        change (1 : ArithmeticFunction ℝ) 1 - (μU * oneF) 1 = 0
        rw [ArithmeticFunction.one_one, ArithmeticFunction.mul_apply]
        simp [μU, oneF, hU]
      · have h1d : (1 : ArithmeticFunction ℝ) d = 0 := by
          simp [ArithmeticFunction.one_apply, hd1]
        have hconv : (μU * oneF) d = 0 := by
          rw [ArithmeticFunction.mul_apply]
          have hsum_eq : ∑ x ∈ d.divisorsAntidiagonal, μU x.1 * oneF x.2 =
              ∑ x ∈ d.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℝ) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
            have hx2_ne : x.2 ≠ 0 := by
              intro h0; rw [h0, mul_zero] at hmul; exact hd0 hmul.symm
            have hx1_le : x.1 ≤ U := by
              have hle : x.1 ≤ d := Nat.le_of_dvd (by omega) ⟨x.2, hmul.symm⟩
              omega
            simp [μU, oneF, hx1_le, hx2_ne]
          rw [hsum_eq]
          have hmz : ((ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) d : ℤ) = 0 := by
            rw [ArithmeticFunction.moebius_mul_coe_zeta]
            simp [ArithmeticFunction.one_apply, hd1]
          have hcast : (∑ x ∈ d.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℝ)) =
              (((ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) d : ℤ) : ℝ) := by
            rw [ArithmeticFunction.mul_apply, Int.cast_sum]
            refine Finset.sum_congr rfl fun x hx => ?_
            have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
            have hx2_ne : x.2 ≠ 0 := by
              intro h0; rw [h0, mul_zero] at hmul; exact hd0 hmul.symm
            simp [ArithmeticFunction.zeta_apply, hx2_ne]
          rw [hcast, hmz]
          simp
        change (1 : ArithmeticFunction ℝ) d - (μU * oneF) d = 0
        rw [h1d, hconv, sub_zero]
  have hE2_zero : ∀ d, d < (U + 1) * (U + 1) → (E * E) d = 0 :=
    mul_zero_of_lt hE_zero hE_zero
  have hE3_zero : ∀ d, d < (U + 1) * (U + 1) * (U + 1) → (E * E * E) d = 0 :=
    mul_zero_of_lt hE2_zero hE_zero
  have hE3L_zero : ∀ d, d < (U + 1) * (U + 1) * (U + 1) * 1 →
      ((E * E * E) * ArithmeticFunction.vonMangoldt) d = 0 :=
    mul_zero_of_lt hE3_zero (fun d hd => by
      have : d = 0 := by omega
      subst this; simp)
  have hlt' : n < (U + 1) * (U + 1) * (U + 1) * 1 := by
    have hpow : U ^ 3 = U * U * U := by ring
    nlinarith
  have hzero := hE3L_zero n hlt'
  have honeF_zeta : oneF = (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by
    ext d
    by_cases hd0 : d = 0 <;> simp [oneF, ArithmeticFunction.zeta_apply, hd0]
  have hlog : oneF * ArithmeticFunction.vonMangoldt = logF := by
    rw [honeF_zeta, mul_comm]
    exact ArithmeticFunction.vonMangoldt_mul_zeta
  have hexpand : (E * E * E) * ArithmeticFunction.vonMangoldt =
      ArithmeticFunction.vonMangoldt -
      (3 : ℕ) • (μU * logF) +
      (3 : ℕ) • (μU * μU * oneF * logF) -
      (μU * μU * μU * oneF * oneF * logF) := by
    dsimp only [E]
    have hring : (1 - μU * oneF) * (1 - μU * oneF) * (1 - μU * oneF) * ArithmeticFunction.vonMangoldt =
        ArithmeticFunction.vonMangoldt -
        (3 : ℕ) • (μU * (oneF * ArithmeticFunction.vonMangoldt)) +
        (3 : ℕ) • (μU * μU * oneF * (oneF * ArithmeticFunction.vonMangoldt)) -
        (μU * μU * μU * oneF * oneF * (oneF * ArithmeticFunction.vonMangoldt)) := by
      simp only [nsmul_eq_mul]
      ring
    rw [hring, hlog]
  rw [hexpand] at hzero
  have h3 : ∀ f : ArithmeticFunction ℝ, ((3 : ℕ) • f) n = 3 * f n := by
    intro f
    have : (3 : ℕ) • f = f + f + f := by abel
    rw [this, ArithmeticFunction.add_apply, ArithmeticFunction.add_apply]
    ring
  have h1 : (ArithmeticFunction.vonMangoldt - (3 : ℕ) • (μU * logF) +
      (3 : ℕ) • (μU * μU * oneF * logF) - (μU * μU * μU * oneF * oneF * logF)) n =
      ArithmeticFunction.vonMangoldt n - 3 * (μU * logF) n +
      3 * (μU * μU * oneF * logF) n - (μU * μU * μU * oneF * oneF * logF) n := by
    simp only [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply, h3]
  rw [h1] at hzero
  linarith

theorem Conjectures.Goldbach.RoughRationalModelLcmAndHeathBrownIdentity : (by
  classical
  exact
    (∀ Q : ℕ, 1 ≤ Q →
      let ramanujan : ℕ → ℕ → ℝ := fun q n =>
        ∑ d ∈ (Nat.gcd q n).divisors, (d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ)
      let wQ : ℕ → ℝ := fun d =>
        (d : ℝ) * ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => d ∣ q),
          (ArithmeticFunction.moebius q : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ) /
            (Nat.totient q : ℝ)
      (∀ n : ℕ, 1 ≤ n →
        (∑ q ∈ Finset.Icc 1 Q,
          (ArithmeticFunction.moebius q : ℝ) / (Nat.totient q : ℝ) * ramanujan q n) =
        ∑ d ∈ n.divisors.filter (fun d => d ≤ Q), wQ d) ∧
      (∀ d : ℕ, 1 ≤ d → ¬ Squarefree d → wQ d = 0) ∧
      (∀ d : ℕ, 1 ≤ d → Squarefree d →
        wQ d =
          ((d : ℝ) * (ArithmeticFunction.moebius d : ℝ) / (Nat.totient d : ℝ)) *
            ∑ r ∈ (Finset.Icc 1 (Q / d)).filter (fun r => Nat.Coprime r d),
              (ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ))) ∧
    (∀ (k : ℕ) (q : Fin (2 * k) → ℕ) (a : Fin (2 * k) → ℤ),
      1 ≤ k → (∀ i, 1 ≤ q i ∧ Squarefree (q i)) → (∀ i, IsCoprime (a i) (q i : ℤ)) →
      (∃ m : ℤ, (∑ i : Fin (2 * k), (a i : ℚ) / (q i : ℚ)) = (m : ℚ)) →
      (∀ p : ℕ, p.Prime → p ∣ (∏ i : Fin (2 * k), q i) →
        2 ≤ (Finset.univ.filter (fun i : Fin (2 * k) => p ∣ q i)).card) ∧
      Squarefree (Finset.univ.lcm q) ∧
      ((Finset.univ.lcm q) ^ 2 ∣ ∏ i : Fin (2 * k), q i) ∧
      (∀ R : ℕ, (∀ i : Fin (2 * k), q i ≤ R) → Finset.univ.lcm q ≤ R ^ k)) ∧
    (∀ (D d₁ d₂ : ℕ) (b₁ b₂ : ℤ),
      1 ≤ D → 1 ≤ d₁ → 1 ≤ d₂ →
      (d₁ : ℤ) ∣ b₁ ^ 2 + (D : ℤ) → (d₂ : ℤ) ∣ b₂ ^ 2 + (D : ℤ) →
      (∃ K : ℤ, 0 ≤ K ∧
        ((d₁ * d₂ : ℕ) : ℝ) *
          (((b₁ : ℝ) / (d₁ : ℝ) - (b₂ : ℝ) / (d₂ : ℝ)) ^ 2 +
            (D : ℝ) * ((1 : ℝ) / (d₁ : ℝ) - (1 : ℝ) / (d₂ : ℝ)) ^ 2) = (K : ℝ)) ∧
      ((b₁, d₁) ≠ (b₂, d₂) →
        1 / ((d₁ * d₂ : ℕ) : ℝ) ≤
          ((b₁ : ℝ) / (d₁ : ℝ) - (b₂ : ℝ) / (d₂ : ℝ)) ^ 2 +
            (D : ℝ) * ((1 : ℝ) / (d₁ : ℝ) - (1 : ℝ) / (d₂ : ℝ)) ^ 2)) ∧
    (∀ (U n : ℕ), 1 ≤ U → 1 ≤ n → n < U ^ 3 →
      let μU : ArithmeticFunction ℝ :=
        ⟨fun d => if d ≤ U then (ArithmeticFunction.moebius d : ℝ) else 0, by simp⟩
      let oneF : ArithmeticFunction ℝ := ⟨fun d => if d = 0 then 0 else (1 : ℝ), rfl⟩
      let logF : ArithmeticFunction ℝ := ArithmeticFunction.log
      ArithmeticFunction.vonMangoldt n =
        3 * (μU * logF) n -
        3 * (μU * μU * oneF * logF) n +
        (μU * μU * μU * oneF * oneF * logF) n)) := by
  classical
  exact ⟨part1_core, part2_core, part3_core, part4_core⟩
