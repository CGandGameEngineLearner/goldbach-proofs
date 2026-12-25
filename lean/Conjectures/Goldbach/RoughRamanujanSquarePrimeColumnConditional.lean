import Mathlib

theorem Conjectures.Goldbach.RoughRamanujanSquarePrimeColumnConditional : (by
  classical
  exact
    let sqfIcc : ℕ → Finset ℕ := fun T => (Finset.Icc 1 T).filter Squarefree
    let ram : ℕ → ℕ → ℝ := fun c m =>
      ∑ e ∈ c.divisors.filter (fun e => e ∣ m), (e : ℝ) * (ArithmeticFunction.moebius (c / e) : ℝ)
    let HT : ℕ → ℝ := fun T => ∑ d ∈ sqfIcc T, 1 / (d.totient : ℝ)
    let KT : ℕ → ℕ → ℝ := fun T m =>
      ∑ d ∈ sqfIcc T, (ArithmeticFunction.moebius d : ℝ) * ram d m / (d.totient : ℝ)
    let UT : ℕ → ℕ → ℝ := fun T m => (KT T m) ^ 2 / HT T
    let beta : ℕ → ℕ → ℝ := fun T d =>
      ((ArithmeticFunction.moebius d : ℝ) * (d : ℝ) / (d.totient : ℝ)) *
        ∑ e ∈ (Finset.Icc 1 (T / d)).filter (fun e => Squarefree e ∧ Nat.Coprime e d), 1 / (e.totient : ℝ)
    (∀ (T m : ℕ), 2 ≤ T →
      KT T m = ∑ d ∈ (sqfIcc T).filter (fun d => d ∣ m), beta T d ∧
      ∀ d ∈ sqfIcc T, |beta T d| ≤ HT T) ∧
    (∀ (N T q M' : ℕ) (E : ℝ),
      2 ≤ N → 2 ≤ T → q.Prime → ¬ q ∣ N → 2 ≤ M' → q * M' < N →
      T ^ 2 < N - q * M' → 0 ≤ E →
      (∀ (d a : ℕ), 1 ≤ d → d ≤ q * T ^ 2 → a.Coprime d →
        |(∑ p ∈ (Finset.Ioc (N - q * M' - 1) (N - 1)).filter (fun p => p.Prime ∧ p ≡ a [MOD d]),
            Real.log (p : ℝ)) - ((q * M' : ℝ) / (d.totient : ℝ))| ≤
          E * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2) →
      |(∑ m ∈ Finset.Ioc 1 M', UT T m * (if (N - q * m).Prime then Real.log ((N - q * m : ℕ) : ℝ) else 0)) -
        ((M' : ℝ) * (q : ℝ) / HT T) *
          ∑ d1 ∈ (sqfIcc T).filter (fun d => Nat.Coprime d N),
            ∑ d2 ∈ (sqfIcc T).filter (fun d => Nat.Coprime d N),
              beta T d1 * beta T d2 / ((q * Nat.lcm d1 d2).totient : ℝ)| ≤
        (T : ℝ) ^ 2 * HT T * (E * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 + Real.log (N : ℝ)))) := by
  classical
  dsimp only
  have hmoebius_sq : ∀ {n : ℕ}, Squarefree n → ((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius n : ℝ)) = 1 := by
    intro n hn
    have hμ := ArithmeticFunction.moebius_apply_of_squarefree hn
    have h1 : ArithmeticFunction.moebius n * ArithmeticFunction.moebius n = 1 := by
      rw [hμ, ← pow_add, ← two_mul, pow_mul]
      norm_num
    exact_mod_cast h1
  have hmoebius_abs : ∀ {n : ℕ}, Squarefree n → |(ArithmeticFunction.moebius n : ℝ)| = 1 := by
    intro n hn
    have hμ := ArithmeticFunction.moebius_apply_of_squarefree hn
    rw [hμ]
    exact_mod_cast (by simp : |((-1 : ℤ) ^ (ArithmeticFunction.cardFactors n))| = 1)
  have hdiv_totient_eq_sum : ∀ {d : ℕ}, Squarefree d → (d : ℝ) / (d.totient : ℝ) = ∑ f ∈ d.divisors, (1 : ℝ) / (f.totient : ℝ) := by
    intro d hd
    have hpos : 0 < d := hd.ne_zero.bot_lt
    have h1 : (∑ f ∈ d.divisors, (1 : ℝ) / (f.totient : ℝ)) = ∏ p ∈ d.primeFactors, (1 + (1 : ℝ) / (p.totient : ℝ)) := by
      have hmul : ∀ a b : ℕ, Nat.Coprime a b →
          (∑ f ∈ (a * b).divisors, (1 : ℝ) / (f.totient : ℝ)) =
            (∑ f ∈ a.divisors, (1 : ℝ) / (f.totient : ℝ)) * (∑ f ∈ b.divisors, (1 : ℝ) / (f.totient : ℝ)) := by
        intro a b hab
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        symm
        apply Finset.sum_bij (fun p _ => p.1 * p.2)
        · intro p hp
          rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
          rw [Nat.mem_divisors] at h1 h2 ⊢
          exact ⟨mul_dvd_mul h1.1 h2.1, mul_ne_zero h1.2 h2.2⟩
        · intro p1 hp1 p2 hp2 heq
          rcases Finset.mem_product.mp hp1 with ⟨ha1, hb1⟩
          rcases Finset.mem_product.mp hp2 with ⟨ha2, hb2⟩
          rw [Nat.mem_divisors] at ha1 hb1 ha2 hb2
          have hcop1 : Nat.Coprime p1.1 p2.2 := hab.coprime_dvd_left ha1.1 |>.coprime_dvd_right hb2.1
          have hcop2 : Nat.Coprime p2.1 p1.2 := hab.coprime_dvd_left ha2.1 |>.coprime_dvd_right hb1.1
          have hfst : p1.1 = p2.1 := Nat.dvd_antisymm (hcop1.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right _ _)) (hcop2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right _ _))
          have hsnd : p1.2 = p2.2 := by
            have h1pos : 0 < p1.1 := Nat.pos_of_dvd_of_pos ha1.1 (Nat.pos_of_ne_zero ha1.2)
            rw [hfst] at heq
            exact Nat.eq_of_mul_eq_mul_left (hfst ▸ h1pos) heq
          exact Prod.ext hfst hsnd
        · intro c hc
          rw [Nat.mem_divisors] at hc
          refine ⟨(Nat.gcd c a, Nat.gcd c b), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
          · rw [Nat.mem_divisors]; exact ⟨Nat.gcd_dvd_right _ _, by intro h; exact hc.2 (by simp [h])⟩
          · rw [Nat.mem_divisors]; exact ⟨Nat.gcd_dvd_right _ _, by intro h; exact hc.2 (by simp [h])⟩
          · exact (hab.gcd_mul c).symm.trans (Nat.gcd_eq_left hc.1)
        · intro p hp
          rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
          rw [Nat.mem_divisors] at h1 h2
          have hcop : Nat.Coprime p.1 p.2 := hab.coprime_dvd_left h1.1 |>.coprime_dvd_right h2.1
          rw [Nat.totient_mul hcop, Nat.cast_mul]
          ring
      induction d using Nat.strong_induction_on with
      | ind n ih =>
        by_cases h1 : n = 1
        · subst h1; simp
        · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
          have hsq : Squarefree n := hd
          have hnd : ¬ p ∣ n / p := by
            intro h
            have : p * p ∣ n := by
              calc p * p ∣ p * (n / p) := mul_dvd_mul_left p h
                _ = n := Nat.mul_div_cancel' hpd
            exact hp.not_isUnit (hsq p this)
          have hcop : Nat.Coprime p (n / p) := (hp.coprime_iff_not_dvd).mpr hnd
          have heq : n = p * (n / p) := (Nat.mul_div_cancel' hpd).symm
          have hlt : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero hsq.ne_zero) hp.one_lt
          have hsq' : Squarefree (n / p) := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hpd)
          rw [heq, hmul p (n / p) hcop]
          have hpf : (p * (n / p)).primeFactors = insert p (n / p).primeFactors := by
            rw [Nat.primeFactors_mul hp.ne_zero (by intro h; rw [h, mul_zero] at heq; exact hsq.ne_zero heq)]
            rw [hp.primeFactors, Finset.singleton_union]
          rw [hpf, Finset.prod_insert (by intro hmem; exact hnd (Nat.dvd_of_mem_primeFactors hmem))]
          have hpdiv : p.divisors = {1, p} := hp.divisors
          rw [hpdiv, Finset.sum_pair hp.ne_one.symm]
          simp only [Nat.totient_one, Nat.cast_one, div_one]
          congr 1
          exact ih (n / p) hlt hsq' (Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at heq; exact hsq.ne_zero heq))
    rw [h1]
    have h2 : (d : ℝ) / (d.totient : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) / (p.totient : ℝ)) := by
      have hd_eq : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
        rw [← Nat.cast_prod]
        exact_mod_cast (Nat.prod_primeFactors_of_squarefree hd).symm
      have hphi_eq : (d.totient : ℝ) = ∏ p ∈ d.primeFactors, (p.totient : ℝ) := by
        have : d.totient = ∏ p ∈ d.primeFactors, p.totient := by
          rw [Nat.totient_eq_prod_factorization hpos.ne']
          have hfact : d.factorization.prod (fun p k => p ^ (k - 1) * (p - 1)) = ∏ p ∈ d.primeFactors, p.totient := by
            rw [Finsupp.prod, Nat.support_factorization]
            apply Finset.prod_congr rfl
            intro p hp
            have hk : d.factorization p = 1 :=
              Nat.factorization_eq_one_of_squarefree hd (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
            rw [hk, Nat.totient_prime (Nat.prime_of_mem_primeFactors hp)]
            simp
          exact hfact
        rw [← Nat.cast_prod]
        exact_mod_cast this
      rw [hd_eq, hphi_eq, Finset.prod_div_distrib]
    rw [h2]
    apply Finset.prod_congr rfl
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    rw [Nat.totient_prime hpr]
    have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by exact_mod_cast (Nat.cast_sub hpr.one_le : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1)
    rw [hsub]
    have hne : (p : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.one_lt
      linarith
    field_simp
    ring
  have hpart1 : ∀ (T m : ℕ), 2 ≤ T →
      (∑ d ∈ (Finset.Icc 1 T).filter Squarefree,
          (ArithmeticFunction.moebius d : ℝ) *
            (∑ e ∈ d.divisors.filter (fun e => e ∣ m), (e : ℝ) * (ArithmeticFunction.moebius (d / e) : ℝ)) /
            (d.totient : ℝ)) =
        ∑ d ∈ ((Finset.Icc 1 T).filter Squarefree).filter (fun d => d ∣ m),
          ((ArithmeticFunction.moebius d : ℝ) * (d : ℝ) / (d.totient : ℝ)) *
            ∑ e ∈ (Finset.Icc 1 (T / d)).filter (fun e => Squarefree e ∧ Nat.Coprime e d), 1 / (e.totient : ℝ) ∧
      ∀ d ∈ (Finset.Icc 1 T).filter Squarefree,
        |((ArithmeticFunction.moebius d : ℝ) * (d : ℝ) / (d.totient : ℝ)) *
          ∑ e ∈ (Finset.Icc 1 (T / d)).filter (fun e => Squarefree e ∧ Nat.Coprime e d), 1 / (e.totient : ℝ)| ≤
          ∑ c ∈ (Finset.Icc 1 T).filter Squarefree, 1 / (c.totient : ℝ) := by
    intro T m _hT
    constructor
    · -- Part 1a: swap sums
      have hterm : ∀ c ∈ (Finset.Icc 1 T).filter Squarefree,
          (ArithmeticFunction.moebius c : ℝ) *
            (∑ e ∈ c.divisors.filter (fun e => e ∣ m), (e : ℝ) * (ArithmeticFunction.moebius (c / e) : ℝ)) /
            (c.totient : ℝ) =
          ∑ e ∈ c.divisors.filter (fun e => e ∣ m),
            (ArithmeticFunction.moebius c : ℝ) * ((e : ℝ) * (ArithmeticFunction.moebius (c / e) : ℝ)) / (c.totient : ℝ) := by
        intro c _
        rw [Finset.mul_sum, Finset.sum_div]
      rw [Finset.sum_congr rfl hterm]
      -- Convert double sum over (c, e) into double sum over (e, f) with c = e * f
      symm
      calc
        ∑ e ∈ ((Finset.Icc 1 T).filter Squarefree).filter (fun d => d ∣ m),
            ((ArithmeticFunction.moebius e : ℝ) * (e : ℝ) / (e.totient : ℝ)) *
              ∑ f ∈ (Finset.Icc 1 (T / e)).filter (fun f => Squarefree f ∧ Nat.Coprime f e), 1 / (f.totient : ℝ)
            = ∑ e ∈ ((Finset.Icc 1 T).filter Squarefree).filter (fun d => d ∣ m),
                ∑ f ∈ (Finset.Icc 1 (T / e)).filter (fun f => Squarefree f ∧ Nat.Coprime f e),
                  ((ArithmeticFunction.moebius e : ℝ) * (e : ℝ) / (e.totient : ℝ)) * (1 / (f.totient : ℝ)) := by
              apply Finset.sum_congr rfl; intro e _; rw [Finset.mul_sum]
        _ = ∑ p ∈ (((Finset.Icc 1 T).filter Squarefree).filter (fun d => d ∣ m)).sigma
              (fun e => (Finset.Icc 1 (T / e)).filter (fun f => Squarefree f ∧ Nat.Coprime f e)),
              ((ArithmeticFunction.moebius p.1 : ℝ) * (p.1 : ℝ) / (p.1.totient : ℝ)) * (1 / (p.2.totient : ℝ)) := by
              rw [Finset.sum_sigma']
        _ = ∑ p ∈ ((Finset.Icc 1 T).filter Squarefree).sigma (fun c => c.divisors.filter (fun e => e ∣ m)),
              (ArithmeticFunction.moebius p.1 : ℝ) * ((p.2 : ℝ) * (ArithmeticFunction.moebius (p.1 / p.2) : ℝ)) / (p.1.totient : ℝ) := by
              apply Finset.sum_bij (fun p _ => ⟨p.1 * p.2, p.1⟩)
              · intro ⟨e, f⟩ hp
                simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
                rcases hp with ⟨⟨⟨⟨he1, _heT⟩, hesq⟩, hem⟩, ⟨⟨hf1, hfTd⟩, hfsq, hcop⟩⟩
                refine ⟨⟨⟨Nat.mul_pos he1 hf1, ?_⟩, ?_⟩, ?_, hem⟩
                · exact (Nat.mul_le_mul_left e hfTd).trans (Nat.mul_div_le T e)
                · exact (Nat.squarefree_mul hcop.symm).mpr ⟨hesq, hfsq⟩
                · exact Nat.mem_divisors.mpr ⟨dvd_mul_right e f, (Nat.mul_pos he1 hf1).ne'⟩
              · intro ⟨e1, f1⟩ hp1 ⟨e2, f2⟩ hp2 heq
                simp only [Sigma.mk.inj_iff] at heq
                rcases heq with ⟨hmul, he⟩
                have he' : e1 = e2 := eq_of_heq he
                subst he'
                simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hp1
                have hpos : 0 < e1 := hp1.1.1.1.1
                have hf' : f1 = f2 := Nat.eq_of_mul_eq_mul_left hpos hmul
                subst hf'; rfl
              · intro ⟨c, e⟩ hc
                simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hc
                rcases hc with ⟨⟨⟨hc1, hcT⟩, hcsq⟩, ⟨hec, hcnz⟩, hem⟩
                refine ⟨⟨e, c / e⟩, ?_, ?_⟩
                · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc]
                  have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos hec hc1
                  have hf1 : 1 ≤ c / e := Nat.div_pos (Nat.le_of_dvd hc1 hec) he1
                  have hce : e * (c / e) = c := Nat.mul_div_cancel' hec
                  have hcop : Nat.Coprime (c / e) e := by
                    by_contra hnc
                    obtain ⟨p, hp, hpf, hpe⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
                    have hpp : p * p ∣ c := by
                      rw [← hce]
                      exact mul_dvd_mul hpe hpf
                    exact hp.not_isUnit (hcsq p hpp)
                  exact ⟨⟨⟨⟨he1, (Nat.le_of_dvd hc1 hec).trans hcT⟩, hcsq.squarefree_of_dvd hec⟩, hem⟩,
                    ⟨⟨hf1, Nat.div_le_div_right hcT⟩, hcsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hec), hcop⟩⟩
                · simp only [Sigma.mk.inj_iff]
                  exact ⟨Nat.mul_div_cancel' hec, HEq.rfl⟩
              · intro ⟨e, f⟩ hp
                simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hp
                rcases hp with ⟨⟨⟨⟨he1, _⟩, _hesq⟩, _⟩, ⟨⟨hf1, _⟩, hfsq, hcop⟩⟩
                have hdiv : e * f / e = f := Nat.mul_div_cancel_left f he1
                rw [hdiv]
                have hmu_mul : ArithmeticFunction.moebius (e * f) = ArithmeticFunction.moebius e * ArithmeticFunction.moebius f :=
                  ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop.symm
                have hmu_mul_r : (ArithmeticFunction.moebius (e * f) : ℝ) =
                    (ArithmeticFunction.moebius e : ℝ) * (ArithmeticFunction.moebius f : ℝ) := by
                  exact_mod_cast hmu_mul
                rw [hmu_mul_r, Nat.totient_mul hcop.symm, Nat.cast_mul]
                have hfsq_mu := hmoebius_sq hfsq
                have hephi : (e.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr he1).ne'
                have hfphi : (f.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hf1).ne'
                field_simp
                rw [show (ArithmeticFunction.moebius f : ℝ) ^ 2 = 1 by rw [sq]; exact hfsq_mu]
        _ = ∑ c ∈ (Finset.Icc 1 T).filter Squarefree,
              ∑ e ∈ c.divisors.filter (fun e => e ∣ m),
                (ArithmeticFunction.moebius c : ℝ) * ((e : ℝ) * (ArithmeticFunction.moebius (c / e) : ℝ)) / (c.totient : ℝ) := by
              rw [Finset.sum_sigma']
    · -- Part 1b: |beta T d| ≤ HT T
      intro d hd
      simp only [Finset.mem_filter, Finset.mem_Icc] at hd
      rcases hd with ⟨⟨hd1, _hdT⟩, hdsq⟩
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hdphi : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
      have hsum_nonneg : 0 ≤ ∑ e ∈ (Finset.Icc 1 (T / d)).filter (fun e => Squarefree e ∧ Nat.Coprime e d), (1 : ℝ) / (e.totient : ℝ) :=
        Finset.sum_nonneg (fun e _ => by positivity)
      rw [abs_mul, abs_of_nonneg hsum_nonneg, abs_div, abs_mul, hmoebius_abs hdsq, one_mul, abs_of_pos hdpos, abs_of_pos hdphi]
      rw [hdiv_totient_eq_sum hdsq, Finset.sum_mul_sum, ← Finset.sum_product']
      calc
        ∑ p ∈ d.divisors ×ˢ (Finset.Icc 1 (T / d)).filter (fun e => Squarefree e ∧ Nat.Coprime e d),
            (1 : ℝ) / (p.1.totient : ℝ) * (1 / (p.2.totient : ℝ))
            = ∑ c ∈ (d.divisors ×ˢ (Finset.Icc 1 (T / d)).filter (fun e => Squarefree e ∧ Nat.Coprime e d)).image (fun p => p.1 * p.2),
                (1 : ℝ) / (c.totient : ℝ) := by
              symm
              rw [Finset.sum_image]
              · apply Finset.sum_congr rfl
                intro p hp
                rcases Finset.mem_product.mp hp with ⟨hf, he⟩
                rw [Nat.mem_divisors] at hf
                simp only [Finset.mem_filter, Finset.mem_Icc] at he
                have hcop : Nat.Coprime p.1 p.2 := (he.2.2.coprime_dvd_right hf.1).symm
                rw [Nat.totient_mul hcop, Nat.cast_mul]
                ring
              · intro p1 hp1 p2 hp2 heq
                rcases Finset.mem_product.mp hp1 with ⟨hf1, he1⟩
                rcases Finset.mem_product.mp hp2 with ⟨hf2, he2⟩
                rw [Nat.mem_divisors] at hf1 hf2
                simp only [Finset.mem_filter, Finset.mem_Icc] at he1 he2
                dsimp only at heq
                have hgcd1 : Nat.gcd (p1.1 * p1.2) d = p1.1 := by
                  rw [Nat.Coprime.gcd_mul_right_cancel p1.1 he1.2.2]
                  exact Nat.gcd_eq_left hf1.1
                have hgcd2 : Nat.gcd (p2.1 * p2.2) d = p2.1 := by
                  rw [Nat.Coprime.gcd_mul_right_cancel p2.1 he2.2.2]
                  exact Nat.gcd_eq_left hf2.1
                have hfst : p1.1 = p2.1 := by rw [← hgcd1, heq, hgcd2]
                have hfpos : 0 < p1.1 := Nat.pos_of_dvd_of_pos hf1.1 hd1
                have hsnd : p1.2 = p2.2 := Nat.eq_of_mul_eq_mul_left hfpos (hfst ▸ heq)
                exact Prod.ext hfst hsnd
        _ ≤ ∑ c ∈ (Finset.Icc 1 T).filter Squarefree, (1 : ℝ) / (c.totient : ℝ) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro c hc
                rcases Finset.mem_image.mp hc with ⟨⟨f, e⟩, hp, rfl⟩
                rcases Finset.mem_product.mp hp with ⟨hf, he⟩
                rw [Nat.mem_divisors] at hf
                simp only [Finset.mem_filter, Finset.mem_Icc] at he ⊢
                have hf1 : 1 ≤ f := Nat.pos_of_dvd_of_pos hf.1 hd1
                have hfd : f ≤ d := Nat.le_of_dvd hd1 hf.1
                have hcop : Nat.Coprime f e := (he.2.2.coprime_dvd_right hf.1).symm
                exact ⟨⟨Nat.mul_pos hf1 he.1.1, (Nat.mul_le_mul hfd he.1.2).trans (Nat.mul_div_le T d)⟩,
                  (Nat.squarefree_mul hcop).mpr ⟨hdsq.squarefree_of_dvd hf.1, he.2.1⟩⟩
              · intro c _ _; positivity
  refine ⟨hpart1, ?_⟩
  -- Part 2
  intro N T q M' E hN hT hq hqN hM' hqM' hTsq hE hBV
  set sqf := (Finset.Icc 1 T).filter Squarefree with hsqf_def
  set HT := ∑ d ∈ sqf, (1 : ℝ) / (d.totient : ℝ) with hHT_def
  set beta : ℕ → ℝ := fun d =>
    ((ArithmeticFunction.moebius d : ℝ) * (d : ℝ) / (d.totient : ℝ)) *
      ∑ e ∈ (Finset.Icc 1 (T / d)).filter (fun e => Squarefree e ∧ Nat.Coprime e d), 1 / (e.totient : ℝ) with hbeta_def
  set lam : ℕ → ℝ := fun m => if (N - q * m).Prime then Real.log ((N - q * m : ℕ) : ℝ) else 0 with hlam_def
  have hHT_pos : 0 < HT := by
    have h1mem : (1 : ℕ) ∈ sqf := by
      simp [hsqf_def, Nat.one_le_of_lt (by omega : 0 < T)]
    have hle : (1 : ℝ) / ((1 : ℕ).totient : ℝ) ≤ HT :=
      Finset.single_le_sum (f := fun d : ℕ => (1 : ℝ) / (d.totient : ℝ)) (fun d _ => by positivity) h1mem
    norm_num at hle
    linarith
  have hKT_eq : ∀ m,
      (∑ d ∈ sqf, (ArithmeticFunction.moebius d : ℝ) *
        (∑ e ∈ d.divisors.filter (fun e => e ∣ m), (e : ℝ) * (ArithmeticFunction.moebius (d / e) : ℝ)) /
        (d.totient : ℝ)) =
      ∑ d ∈ sqf, if d ∣ m then beta d else 0 := by
    intro m
    rw [(hpart1 T m hT).1, Finset.sum_filter]
  have hbeta_le : ∀ d ∈ sqf, |beta d| ≤ HT := (hpart1 T 0 hT).2
  have hLHS :
      (∑ m ∈ Finset.Ioc 1 M',
        ((∑ d ∈ sqf, (ArithmeticFunction.moebius d : ℝ) *
            (∑ e ∈ d.divisors.filter (fun e => e ∣ m), (e : ℝ) * (ArithmeticFunction.moebius (d / e) : ℝ)) /
            (d.totient : ℝ)) ^ 2 / HT) * lam m) =
      (1 / HT) * ∑ d1 ∈ sqf, ∑ d2 ∈ sqf, beta d1 * beta d2 *
        (∑ m ∈ (Finset.Ioc 1 M').filter (fun m => Nat.lcm d1 d2 ∣ m), lam m) := by
    calc
      ∑ m ∈ Finset.Ioc 1 M',
          ((∑ d ∈ sqf, (ArithmeticFunction.moebius d : ℝ) *
              (∑ e ∈ d.divisors.filter (fun e => e ∣ m), (e : ℝ) * (ArithmeticFunction.moebius (d / e) : ℝ)) /
              (d.totient : ℝ)) ^ 2 / HT) * lam m
          = ∑ m ∈ Finset.Ioc 1 M', (1 / HT) * (∑ d1 ∈ sqf, ∑ d2 ∈ sqf,
              if Nat.lcm d1 d2 ∣ m then beta d1 * beta d2 * lam m else 0) := by
            apply Finset.sum_congr rfl
            intro m _
            rw [hKT_eq m, sq, Finset.sum_mul_sum]
            rw [show ∀ a b : ℝ, a / HT * b = (1 / HT) * (a * b) by intros; ring]
            congr 1
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro d1 _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro d2 _
            by_cases h1 : d1 ∣ m <;> by_cases h2 : d2 ∣ m
            · have hl : Nat.lcm d1 d2 ∣ m := Nat.lcm_dvd h1 h2
              simp [h1, h2, hl]
            · have hl : ¬ Nat.lcm d1 d2 ∣ m := fun h => h2 ((Nat.dvd_lcm_right d1 d2).trans h)
              simp [h1, h2, hl]
            · have hl : ¬ Nat.lcm d1 d2 ∣ m := fun h => h1 ((Nat.dvd_lcm_left d1 d2).trans h)
              simp [h1, h2, hl]
            · have hl : ¬ Nat.lcm d1 d2 ∣ m := fun h => h1 ((Nat.dvd_lcm_left d1 d2).trans h)
              simp [h1, h2, hl]
      _ = (1 / HT) * ∑ m ∈ Finset.Ioc 1 M', ∑ d1 ∈ sqf, ∑ d2 ∈ sqf,
            if Nat.lcm d1 d2 ∣ m then beta d1 * beta d2 * lam m else 0 := by
            rw [Finset.mul_sum]
      _ = (1 / HT) * ∑ d1 ∈ sqf, ∑ d2 ∈ sqf,
            ∑ m ∈ Finset.Ioc 1 M', if Nat.lcm d1 d2 ∣ m then beta d1 * beta d2 * lam m else 0 := by
            congr 1
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro d1 _
            rw [Finset.sum_comm]
      _ = (1 / HT) * ∑ d1 ∈ sqf, ∑ d2 ∈ sqf, beta d1 * beta d2 *
            (∑ m ∈ (Finset.Ioc 1 M').filter (fun m => Nat.lcm d1 d2 ∣ m), lam m) := by
            congr 1
            apply Finset.sum_congr rfl; intro d1 _
            apply Finset.sum_congr rfl; intro d2 _
            rw [Finset.sum_filter, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro m _
            by_cases hl : Nat.lcm d1 d2 ∣ m <;> simp [hl]
  have hRHS :
      ((M' : ℝ) * (q : ℝ) / HT) *
        (∑ d1 ∈ sqf.filter (fun d => Nat.Coprime d N),
          ∑ d2 ∈ sqf.filter (fun d => Nat.Coprime d N),
            beta d1 * beta d2 / ((q * Nat.lcm d1 d2).totient : ℝ)) =
      (1 / HT) * ∑ d1 ∈ sqf, ∑ d2 ∈ sqf, beta d1 * beta d2 *
        (if Nat.Coprime (Nat.lcm d1 d2) N then (q * M' : ℝ) / ((q * Nat.lcm d1 d2).totient : ℝ) else 0) := by
    have hlcm_cop : ∀ d1 d2 : ℕ, Nat.Coprime (Nat.lcm d1 d2) N ↔ Nat.Coprime d1 N ∧ Nat.Coprime d2 N := by
      intro d1 d2
      constructor
      · intro h
        exact ⟨h.coprime_dvd_left (Nat.dvd_lcm_left d1 d2), h.coprime_dvd_left (Nat.dvd_lcm_right d1 d2)⟩
      · rintro ⟨h1, h2⟩
        exact (h1.mul_left h2).coprime_dvd_left (Nat.lcm_dvd_mul d1 d2)
    rw [show (M' : ℝ) * (q : ℝ) / HT = (1 / HT) * ((q * M' : ℝ)) by ring, mul_assoc]
    congr 1
    rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d1 _
    by_cases h1 : Nat.Coprime d1 N
    · rw [if_pos h1, Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro d2 _
      by_cases h2 : Nat.Coprime d2 N
      · have hl : Nat.Coprime (Nat.lcm d1 d2) N := (hlcm_cop d1 d2).mpr ⟨h1, h2⟩
        rw [if_pos h2, if_pos hl]; ring
      · have hl : ¬ Nat.Coprime (Nat.lcm d1 d2) N := fun h => h2 ((hlcm_cop d1 d2).mp h).2
        rw [if_neg h2, if_neg hl]; ring
    · rw [if_neg h1, mul_zero]
      symm
      apply Finset.sum_eq_zero; intro d2 _
      have hl : ¬ Nat.Coprime (Nat.lcm d1 d2) N := fun h => h1 ((hlcm_cop d1 d2).mp h).1
      rw [if_neg hl, mul_zero]
  -- Bound difference for each (d1, d2)
  set B : ℝ := E * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 + Real.log (N : ℝ) with hB_def
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hB_nonneg : 0 ≤ B := by positivity
  have hdiff_bound : ∀ d1 ∈ sqf, ∀ d2 ∈ sqf,
      |(∑ m ∈ (Finset.Ioc 1 M').filter (fun m => Nat.lcm d1 d2 ∣ m), lam m) -
        (if Nat.Coprime (Nat.lcm d1 d2) N then (q * M' : ℝ) / ((q * Nat.lcm d1 d2).totient : ℝ) else 0)| ≤ B := by
    intro d1 hd1 d2 hd2
    set L := Nat.lcm d1 d2 with hL_def
    simp only [hsqf_def, Finset.mem_filter, Finset.mem_Icc] at hd1 hd2
    have hL1 : 1 ≤ L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    have hL_le : L ≤ T ^ 2 := by
      have h1 : L ≤ d1 * d2 := Nat.lcm_le_mul hd1.1.1 hd2.1.1
      have h2 : d1 * d2 ≤ T * T := Nat.mul_le_mul hd1.1.2 hd2.1.2
      nlinarith
    by_cases hcop : Nat.Coprime L N
    · rw [if_pos hcop]
      have hq_cop_N : Nat.Coprime q N := hq.coprime_iff_not_dvd.mpr hqN
      have hN_cop : N.Coprime (q * L) := (hq_cop_N.mul_left hcop).symm
      have hbv := hBV (q * L) N (Nat.mul_pos hq.pos hL1) (Nat.mul_le_mul_left q hL_le) hN_cop
      -- Bijection between m ∈ Icc 1 M' with L ∣ m and p ∈ Ioc (N - q*M' - 1) (N - 1) with p.Prime ∧ p ≡ N [MOD q*L]
      have hsum_eq :
          (∑ p ∈ (Finset.Ioc (N - q * M' - 1) (N - 1)).filter (fun p => p.Prime ∧ p ≡ N [MOD q * L]), Real.log (p : ℝ)) =
          ∑ m ∈ (Finset.Icc 1 M').filter (fun m => L ∣ m), lam m := by
        symm
        calc
          ∑ m ∈ (Finset.Icc 1 M').filter (fun m => L ∣ m), lam m
              = ∑ m ∈ ((Finset.Icc 1 M').filter (fun m => L ∣ m)).filter (fun m => (N - q * m).Prime),
                  Real.log ((N - q * m : ℕ) : ℝ) := by
                rw [Finset.sum_filter (s := (Finset.Icc 1 M').filter (fun m => L ∣ m))]
          _ = ∑ p ∈ (Finset.Ioc (N - q * M' - 1) (N - 1)).filter (fun p => p.Prime ∧ p ≡ N [MOD q * L]),
                Real.log (p : ℝ) := by
                apply Finset.sum_bij (fun m _ => N - q * m)
                · intro m hm
                  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hm ⊢
                  rcases hm with ⟨⟨⟨hm1, hmM⟩, hLm⟩, hpr⟩
                  have hqm_le : q * m ≤ q * M' := Nat.mul_le_mul_left q hmM
                  have hqm_pos : 1 ≤ q * m := Nat.mul_pos hq.pos hm1
                  refine ⟨⟨by omega, by omega⟩, hpr, ?_⟩
                  have hle : N - q * m ≤ N := Nat.sub_le N (q * m)
                  exact (Nat.modEq_iff_dvd' hle).mpr (by
                    rw [Nat.sub_sub_self (by omega : q * m ≤ N)]
                    exact mul_dvd_mul_left q hLm)
                · intro m1 hm1 m2 hm2 heq
                  simp only [Finset.mem_filter, Finset.mem_Icc] at hm1 hm2
                  have h1 : q * m1 ≤ N := (Nat.mul_le_mul_left q hm1.1.1.2).trans (by omega)
                  have h2 : q * m2 ≤ N := (Nat.mul_le_mul_left q hm2.1.1.2).trans (by omega)
                  have hmul : q * m1 = q * m2 := by omega
                  exact Nat.eq_of_mul_eq_mul_left hq.pos hmul
                · intro p hp
                  simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
                  rcases hp with ⟨⟨hp1, hp2⟩, hpr, hmod⟩
                  have hdvd : q * L ∣ N - p := (Nat.modEq_iff_dvd' (by omega : p ≤ N)).mp hmod
                  obtain ⟨k, hk⟩ := hdvd
                  refine ⟨L * k, ?_, ?_⟩
                  · simp only [Finset.mem_filter, Finset.mem_Icc]
                    have hqk : q * (L * k) = N - p := by linarith
                    have h1 : 1 ≤ q * (L * k) := by omega
                    have h2 : q * (L * k) ≤ q * M' := by omega
                    have hLk1 : 1 ≤ L * k := Nat.pos_of_mul_pos_left h1
                    have hLkM : L * k ≤ M' := Nat.le_of_mul_le_mul_left h2 hq.pos
                    refine ⟨⟨⟨hLk1, hLkM⟩, dvd_mul_right L k⟩, ?_⟩
                    have hsub : N - q * (L * k) = p := by omega
                    rwa [hsub]
                  · have hqk : q * (L * k) = N - p := by linarith
                    rw [hqk]; omega
                · intro m _; rfl
      have hsplit :
          (∑ m ∈ (Finset.Icc 1 M').filter (fun m => L ∣ m), lam m) -
          (∑ m ∈ (Finset.Ioc 1 M').filter (fun m => L ∣ m), lam m) =
          if L ∣ 1 then lam 1 else 0 := by
        have hIcc : Finset.Icc 1 M' = insert 1 (Finset.Ioc 1 M') := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
        have hnotmem : (1 : ℕ) ∉ Finset.Ioc 1 M' := by simp
        rw [hIcc, Finset.filter_insert]
        by_cases hL1dvd : L ∣ 1
        · simp only [hL1dvd, ite_true]
          rw [Finset.sum_insert (by simp [hnotmem])]
          ring
        · simp [hL1dvd]
      have hlam1_nonneg : 0 ≤ (if L ∣ 1 then lam 1 else 0) := by
        split_ifs
        · simp only [hlam_def]
          split_ifs with hpr
          · exact Real.log_nonneg (by exact_mod_cast hpr.one_le)
          · exact le_rfl
        · exact le_rfl
      have hlam1_le : (if L ∣ 1 then lam 1 else 0) ≤ Real.log (N : ℝ) := by
        split_ifs
        · simp only [hlam_def]
          split_ifs with hpr
          · exact Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast Nat.sub_le N (q * 1))
          · exact hlogN_nonneg
        · exact hlogN_nonneg
      rw [hsum_eq] at hbv
      have htri :
          |(∑ m ∈ (Finset.Ioc 1 M').filter (fun m => L ∣ m), lam m) - (q * M' : ℝ) / ((q * L).totient : ℝ)| ≤
          |(∑ m ∈ (Finset.Icc 1 M').filter (fun m => L ∣ m), lam m) - (q * M' : ℝ) / ((q * L).totient : ℝ)| +
          |(∑ m ∈ (Finset.Icc 1 M').filter (fun m => L ∣ m), lam m) - (∑ m ∈ (Finset.Ioc 1 M').filter (fun m => L ∣ m), lam m)| := by
        have := abs_sub_le (∑ m ∈ (Finset.Ioc 1 M').filter (fun m => L ∣ m), lam m)
          (∑ m ∈ (Finset.Icc 1 M').filter (fun m => L ∣ m), lam m)
          ((q * M' : ℝ) / ((q * L).totient : ℝ))
        rw [abs_sub_comm (∑ m ∈ (Finset.Ioc 1 M').filter (fun m => L ∣ m), lam m)
          (∑ m ∈ (Finset.Icc 1 M').filter (fun m => L ∣ m), lam m)] at this
        linarith
      rw [hsplit, abs_of_nonneg hlam1_nonneg] at htri
      linarith
    · -- Case ¬ Coprime L N: sum is 0
      simp only [hcop, ite_false, sub_zero]
      have hzero : (∑ m ∈ (Finset.Ioc 1 M').filter (fun m => L ∣ m), lam m) = 0 := by
        apply Finset.sum_eq_zero
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
        simp only [hlam_def]
        split_ifs with hpr
        · exfalso
          set g := Nat.gcd L N with hg_def
          have hg2 : 2 ≤ g := by
            have hne1 : g ≠ 1 := hcop
            have hpos : 0 < g := Nat.gcd_pos_of_pos_left N hL1
            omega
          have hgdvd : g ∣ N - q * m :=
            Nat.dvd_sub (Nat.gcd_dvd_right L N) (dvd_mul_of_dvd_right ((Nat.gcd_dvd_left L N).trans hm.2) q)
          have heq : g = N - q * m := (hpr.eq_one_or_self_of_dvd g hgdvd).resolve_left (by omega)
          have hgle : g ≤ L := Nat.le_of_dvd hL1 (Nat.gcd_dvd_left L N)
          have hqm : q * m ≤ q * M' := Nat.mul_le_mul_left q hm.1.2
          omega
        · rfl
      rw [hzero, abs_zero]
      exact hB_nonneg
  rw [hLHS, hRHS, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / HT)]
  have hsub_sum :
      (∑ d1 ∈ sqf, ∑ d2 ∈ sqf, beta d1 * beta d2 * (∑ m ∈ (Finset.Ioc 1 M').filter (fun m => Nat.lcm d1 d2 ∣ m), lam m)) -
      (∑ d1 ∈ sqf, ∑ d2 ∈ sqf, beta d1 * beta d2 *
        (if Nat.Coprime (Nat.lcm d1 d2) N then (q * M' : ℝ) / ((q * Nat.lcm d1 d2).totient : ℝ) else 0)) =
      ∑ d1 ∈ sqf, ∑ d2 ∈ sqf, beta d1 * beta d2 *
        ((∑ m ∈ (Finset.Ioc 1 M').filter (fun m => Nat.lcm d1 d2 ∣ m), lam m) -
          (if Nat.Coprime (Nat.lcm d1 d2) N then (q * M' : ℝ) / ((q * Nat.lcm d1 d2).totient : ℝ) else 0)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro d1 _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro d2 _
    ring
  rw [hsub_sum]
  calc
    (1 / HT) * |∑ d1 ∈ sqf, ∑ d2 ∈ sqf, beta d1 * beta d2 *
        ((∑ m ∈ (Finset.Ioc 1 M').filter (fun m => Nat.lcm d1 d2 ∣ m), lam m) -
          (if Nat.Coprime (Nat.lcm d1 d2) N then (q * M' : ℝ) / ((q * Nat.lcm d1 d2).totient : ℝ) else 0))|
        ≤ (1 / HT) * ∑ d1 ∈ sqf, ∑ d2 ∈ sqf,
            |beta d1 * beta d2 *
              ((∑ m ∈ (Finset.Ioc 1 M').filter (fun m => Nat.lcm d1 d2 ∣ m), lam m) -
                (if Nat.Coprime (Nat.lcm d1 d2) N then (q * M' : ℝ) / ((q * Nat.lcm d1 d2).totient : ℝ) else 0))| := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          apply Finset.sum_le_sum; intro d1 _
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (1 / HT) * ∑ d1 ∈ sqf, ∑ d2 ∈ sqf, HT * HT * B := by
          gcongr with d1 hd1 d2 hd2
          rw [abs_mul, abs_mul]
          gcongr
          · exact hbeta_le d1 hd1
          · exact hbeta_le d2 hd2
          · exact hdiff_bound d1 hd1 d2 hd2
    _ = (sqf.card : ℝ) ^ 2 * HT * B := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          field_simp
    _ ≤ (T : ℝ) ^ 2 * HT * B := by
          have hcard : sqf.card ≤ T := by
            calc sqf.card ≤ (Finset.Icc 1 T).card := Finset.card_filter_le _ _
              _ = T := by simp
          have hcard_r : (sqf.card : ℝ) ≤ (T : ℝ) := by exact_mod_cast hcard
          gcongr
