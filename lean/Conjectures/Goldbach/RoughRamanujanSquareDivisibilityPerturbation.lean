import Mathlib

private lemma ram_one (m : ℕ) :
    ∑ e ∈ (1 : ℕ).divisors.filter (fun e => e ∣ m),
      (e : ℝ) * (ArithmeticFunction.moebius ((1 : ℕ) / e) : ℝ) = 1 := by
  have h : (1 : ℕ).divisors.filter (fun e => e ∣ m) = {1} := by
    ext e; simp only [Finset.mem_filter, Nat.divisors_one, Finset.mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, h ▸ one_dvd m⟩⟩
  rw [h]; simp

private lemma ram_prime {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ∑ e ∈ p.divisors.filter (fun e => e ∣ m),
      (e : ℝ) * (ArithmeticFunction.moebius (p / e) : ℝ) =
      if p ∣ m then (p : ℝ) - 1 else -1 := by
  rw [hp.divisors]
  by_cases hpm : p ∣ m
  · have hfilt : ({1, p} : Finset ℕ).filter (fun e => e ∣ m) = {1, p} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, h.elim (fun he => he ▸ one_dvd m) (fun he => he ▸ hpm)⟩⟩
    rw [hfilt, Finset.sum_pair hp.ne_one.symm]
    simp [hpm, Nat.div_self hp.pos, ArithmeticFunction.moebius_apply_prime hp]
    ring
  · have hfilt : ({1, p} : Finset ℕ).filter (fun e => e ∣ m) = {1} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hm⟩
        · rfl
        · exact (hpm hm).elim
      · rintro rfl
        exact ⟨Or.inl rfl, one_dvd m⟩
    rw [hfilt]
    simp [hpm, ArithmeticFunction.moebius_apply_prime hp]

private lemma ram_mul_coprime {a b : ℕ} (hab : Nat.Coprime a b) (m : ℕ) :
    (∑ e ∈ (a * b).divisors.filter (fun e => e ∣ m),
      (e : ℝ) * (ArithmeticFunction.moebius ((a * b) / e) : ℝ)) =
    (∑ e ∈ a.divisors.filter (fun e => e ∣ m),
      (e : ℝ) * (ArithmeticFunction.moebius (a / e) : ℝ)) *
    (∑ e ∈ b.divisors.filter (fun e => e ∣ m),
      (e : ℝ) * (ArithmeticFunction.moebius (b / e) : ℝ)) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun e _ => (Nat.gcd e a, Nat.gcd e b)) ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Nat.mem_divisors] at he
    have ha_ne : a ≠ 0 := left_ne_zero_of_mul he.1.2
    have hb_ne : b ≠ 0 := right_ne_zero_of_mul he.1.2
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨⟨Nat.gcd_dvd_right e a, ha_ne⟩, dvd_trans (Nat.gcd_dvd_left e a) he.2⟩,
           ⟨⟨Nat.gcd_dvd_right e b, hb_ne⟩, dvd_trans (Nat.gcd_dvd_left e b) he.2⟩⟩
  · intro e1 he1 e2 he2 hpair
    simp only [Finset.mem_filter, Nat.mem_divisors] at he1 he2
    have hsplit : ∀ e, e ∣ a * b → e = Nat.gcd e a * Nat.gcd e b := fun e hed => by
      have hcop := (hab.coprime_dvd_left (Nat.gcd_dvd_right e a)).coprime_dvd_right (Nat.gcd_dvd_right e b)
      apply Nat.dvd_antisymm
      · rw [← hab.gcd_mul e, Nat.gcd_eq_left hed]
      · exact hcop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left e a) (Nat.gcd_dvd_left e b)
    rw [hsplit e1 he1.1.1, hsplit e2 he2.1.1,
      show e1.gcd a = e2.gcd a from congrArg Prod.fst hpair,
      show e1.gcd b = e2.gcd b from congrArg Prod.snd hpair]
  · rintro ⟨e1, e2⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hp
    refine ⟨e1 * e2, ?_, ?_⟩
    · simp only [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨mul_dvd_mul hp.1.1.1 hp.2.1.1, mul_ne_zero hp.1.1.2 hp.2.1.2⟩, ?_⟩
      exact ((hab.coprime_dvd_left hp.1.1.1).coprime_dvd_right hp.2.1.1).mul_dvd_of_dvd_of_dvd hp.1.2 hp.2.2
    · refine Prod.ext ?_ ?_
      · have hcop : Nat.Coprime a e2 := hab.coprime_dvd_right hp.2.1.1
        dsimp only
        rw [Nat.gcd_comm, Nat.Coprime.gcd_mul_right_cancel_right e1 hcop.symm, Nat.gcd_comm, Nat.gcd_eq_left hp.1.1.1]
      · have hcop : Nat.Coprime b e1 := hab.symm.coprime_dvd_right hp.1.1.1
        dsimp only
        rw [Nat.gcd_comm, mul_comm e1 e2, Nat.Coprime.gcd_mul_right_cancel_right e2 hcop.symm, Nat.gcd_comm, Nat.gcd_eq_left hp.2.1.1]
  · intro e he
    simp only [Finset.mem_filter, Nat.mem_divisors] at he
    set e1 := Nat.gcd e a
    set e2 := Nat.gcd e b
    have he1a : e1 ∣ a := Nat.gcd_dvd_right e a
    have he2b : e2 ∣ b := Nat.gcd_dvd_right e b
    have he_eq : e = e1 * e2 := by
      have hcop : Nat.Coprime e1 e2 := (hab.coprime_dvd_left he1a).coprime_dvd_right he2b
      apply Nat.dvd_antisymm
      · rw [← hab.gcd_mul e, Nat.gcd_eq_left he.1.1]
      · exact hcop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left e a) (Nat.gcd_dvd_left e b)
    have hdiv : (a * b) / (e1 * e2) = (a / e1) * (b / e2) := Nat.mul_div_mul_comm he1a he2b
    have hcop_div : Nat.Coprime (a / e1) (b / e2) :=
      (hab.coprime_dvd_left (Nat.div_dvd_of_dvd he1a)).coprime_dvd_right (Nat.div_dvd_of_dvd he2b)
    dsimp only
    rw [he_eq, hdiv, Nat.cast_mul,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_div, Int.cast_mul]
    ring

private lemma sqf_prod_of_prime_finset {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) ∧ (∏ p ∈ s, p).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    obtain ⟨hsq, hpf⟩ := ih hs'
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hp (hs' q hq)).mpr (fun heq => hps (heq ▸ hq))
    rw [Finset.prod_insert hps]
    refine ⟨(Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hsq⟩, ?_⟩
    rw [Nat.primeFactors_mul hp.ne_zero (Finset.prod_ne_zero_iff.mpr fun q hq => (hs' q hq).ne_zero),
      hp.primeFactors, hpf]
    ext q; simp

private lemma ram_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (m : ℕ) :
    (∑ e ∈ (∏ p ∈ s, p).divisors.filter (fun e => e ∣ m),
      (e : ℝ) * (ArithmeticFunction.moebius ((∏ p ∈ s, p) / e) : ℝ)) =
    ∏ p ∈ s, if p ∣ m then (p : ℝ) - 1 else -1 := by
  induction s using Finset.induction_on with
  | empty => simpa using ram_one m
  | insert p s hps ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp (hs' q hq)).mpr (fun heq => hps (heq ▸ hq))
    rw [Finset.prod_insert hps, ram_mul_coprime hcop, ram_prime hp, ih hs', Finset.prod_insert hps]

private lemma ram_sqf_eq_prod {d : ℕ} (hd : Squarefree d) (m : ℕ) :
    (∑ e ∈ d.divisors.filter (fun e => e ∣ m),
      (e : ℝ) * (ArithmeticFunction.moebius (d / e) : ℝ)) =
    ∏ p ∈ d.primeFactors, if p ∣ m then (p : ℝ) - 1 else -1 := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd]
  exact ram_prod_primes (fun _ hp => Nat.prime_of_mem_primeFactors hp) m

private lemma totient_sqf_eq_prod {d : ℕ} (hd : Squarefree d) :
    (d.totient : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
  have hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      ((∏ p ∈ s, p).totient : ℝ) = ∏ p ∈ s, ((p : ℝ) - 1) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert p s hps ih =>
      have hp : p.Prime := hs p (Finset.mem_insert_self p s)
      have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
        Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp (hs' q hq)).mpr (fun heq => hps (heq ▸ hq))
      rw [Finset.prod_insert hps, Nat.totient_mul hcop, Nat.cast_mul, Nat.totient_prime hp,
        Nat.cast_sub hp.one_lt.le, Nat.cast_one, ih hs', Finset.prod_insert hps]
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd]
  exact hprod d.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)

private lemma mu_sqf_eq_prod {d : ℕ} (hd : Squarefree d) :
    (ArithmeticFunction.moebius d : ℝ) = ∏ p ∈ d.primeFactors, (-1 : ℝ) := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hd, Finset.prod_const]
  push_cast
  have hcf : ArithmeticFunction.cardFactors d = d.primeFactors.card := by
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization]
    have : ∀ p ∈ d.primeFactors, d.factorization p = 1 :=
      fun p hp => Nat.factorization_eq_one_of_squarefree hd (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    rw [Finsupp.sum, Nat.support_factorization, Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hcf]

private lemma mu_ram_div_totient_sqf {d : ℕ} (hd : Squarefree d) (m : ℕ) :
    (ArithmeticFunction.moebius d : ℝ) *
      (∑ e ∈ d.divisors.filter (fun e => e ∣ m),
        (e : ℝ) * (ArithmeticFunction.moebius (d / e) : ℝ)) / (d.totient : ℝ) =
    ∏ p ∈ d.primeFactors, if p ∣ m then (-1 : ℝ) else 1 / ((p : ℝ) - 1) := by
  rw [mu_sqf_eq_prod hd, ram_sqf_eq_prod hd, totient_sqf_eq_prod hd,
    ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_gt : (1 : ℝ) < p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hsub_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  by_cases hpm : p ∣ m
  · simp [hpm]; field_simp [hsub_ne]; ring
  · simp [hpm]

private lemma ram_orthog {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {A B : Finset ℕ} (hA : A ⊆ S) (hB : B ⊆ S) :
    (1 / ((∏ p ∈ S, p : ℕ) : ℝ)) *
      ∑ m ∈ Finset.range (∏ p ∈ S, p),
        (∏ p ∈ A, if p ∣ m then (p : ℝ) - 1 else -1) *
        (∏ p ∈ B, if p ∣ m then (p : ℝ) - 1 else -1) =
    if A = B then ∏ p ∈ A, ((p : ℝ) - 1) else 0 := by
  induction S using Finset.induction_on generalizing A B with
  | empty =>
    have hAe : A = ∅ := Finset.subset_empty.mp hA
    have hBe : B = ∅ := Finset.subset_empty.mp hB
    subst hAe hBe; simp
  | insert p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    set M0 := ∏ q ∈ s, q
    have hcop : Nat.Coprime p M0 := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hp (hs q hq)).mpr (fun heq => hps (heq ▸ hq))
    have hM0_pos : 0 < M0 := Finset.prod_pos fun q hq => (hs q hq).pos
    set A0 := A.erase p
    set B0 := B.erase p
    have hA0 : A0 ⊆ s := fun q hq => by
      have := hA (Finset.mem_of_mem_erase hq)
      simp only [Finset.mem_insert] at this
      exact this.resolve_left (Finset.ne_of_mem_erase hq)
    have hB0 : B0 ⊆ s := fun q hq => by
      have := hB (Finset.mem_of_mem_erase hq)
      simp only [Finset.mem_insert] at this
      exact this.resolve_left (Finset.ne_of_mem_erase hq)
    let fp : ℕ → ℝ := fun m =>
      (if p ∈ A then (if p ∣ m then (p : ℝ) - 1 else -1) else 1) *
      (if p ∈ B then (if p ∣ m then (p : ℝ) - 1 else -1) else 1)
    let f0 : ℕ → ℝ := fun m =>
      (∏ q ∈ A0, if q ∣ m then (q : ℝ) - 1 else -1) *
      (∏ q ∈ B0, if q ∣ m then (q : ℝ) - 1 else -1)
    have hsplit : ∀ m,
        (∏ q ∈ A, if q ∣ m then (q : ℝ) - 1 else -1) *
        (∏ q ∈ B, if q ∣ m then (q : ℝ) - 1 else -1) = fp m * f0 m := by
      intro m
      dsimp only [fp, f0, A0, B0]
      have ha : ∏ q ∈ A, (if q ∣ m then (q : ℝ) - 1 else -1) =
          (if p ∈ A then (if p ∣ m then (p : ℝ) - 1 else -1) else 1) *
          ∏ q ∈ A.erase p, (if q ∣ m then (q : ℝ) - 1 else -1) := by
        by_cases h : p ∈ A
        · rw [if_pos h, Finset.mul_prod_erase A (fun q => if q ∣ m then (q : ℝ) - 1 else -1) h]
        · simp [h]
      have hb : ∏ q ∈ B, (if q ∣ m then (q : ℝ) - 1 else -1) =
          (if p ∈ B then (if p ∣ m then (p : ℝ) - 1 else -1) else 1) *
          ∏ q ∈ B.erase p, (if q ∣ m then (q : ℝ) - 1 else -1) := by
        by_cases h : p ∈ B
        · rw [if_pos h, Finset.mul_prod_erase B (fun q => if q ∣ m then (q : ℝ) - 1 else -1) h]
        · simp [h]
      rw [ha, hb]; ring
    have hsum_crt : ∑ m ∈ Finset.range (p * M0), fp m * f0 m =
        (∑ a ∈ Finset.range p, fp a) * (∑ b ∈ Finset.range M0, f0 b) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun x _ => (Nat.chineseRemainder hcop x.1 x.2).val) ?_ ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_range.mpr (Nat.chineseRemainder_lt_mul hcop x.1 x.2 hp.ne_zero hM0_pos.ne')
      · intro x1 hx1 x2 hx2 heq
        simp only [Finset.mem_product, Finset.mem_range] at hx1 hx2
        have h1 := (Nat.chineseRemainder hcop x1.1 x1.2).property
        have h2 := (Nat.chineseRemainder hcop x2.1 x2.2).property
        ext
        · have : x1.1 ≡ x2.1 [MOD p] := h1.1.symm.trans (heq ▸ h2.1)
          exact this.eq_of_lt_of_lt hx1.1 hx2.1
        · have : x1.2 ≡ x2.2 [MOD M0] := h1.2.symm.trans (heq ▸ h2.2)
          exact this.eq_of_lt_of_lt hx1.2 hx2.2
      · intro m hm
        have hm' : m < p * M0 := Finset.mem_range.mp hm
        refine ⟨(m % p, m % M0), ?_, ?_⟩
        · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt m hp.pos),
            Finset.mem_range.mpr (Nat.mod_lt m hM0_pos)⟩
        · have hc := (Nat.chineseRemainder hcop (m % p) (m % M0)).property
          have hlt := Nat.chineseRemainder_lt_mul hcop (m % p) (m % M0) hp.ne_zero hM0_pos.ne'
          have hmod_p : (Nat.chineseRemainder hcop (m % p) (m % M0)).val ≡ m [MOD p] :=
            hc.1.trans (Nat.mod_modEq m p)
          have hmod_M0 : (Nat.chineseRemainder hcop (m % p) (m % M0)).val ≡ m [MOD M0] :=
            hc.2.trans (Nat.mod_modEq m M0)
          have hmod := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod_p, hmod_M0⟩
          exact hmod.eq_of_lt_of_lt hlt hm'
      · intro x _
        have hc := (Nat.chineseRemainder hcop x.1 x.2).property
        have hdp : p ∣ (Nat.chineseRemainder hcop x.1 x.2).val ↔ p ∣ x.1 :=
          Nat.ModEq.dvd_iff hc.1 (dvd_refl p)
        have hdq : ∀ q ∈ s, q ∣ (Nat.chineseRemainder hcop x.1 x.2).val ↔ q ∣ x.2 := by
          intro q hq
          have hqm : q ∣ M0 := Finset.dvd_prod_of_mem _ hq
          exact Nat.ModEq.dvd_iff (hc.2.of_dvd hqm) (dvd_refl q)
        have hfp_eq : fp (Nat.chineseRemainder hcop x.1 x.2).val = fp x.1 := by
          simp only [fp, hdp]
        have hf0_eq : f0 (Nat.chineseRemainder hcop x.1 x.2).val = f0 x.2 := by
          dsimp only [f0]
          congr 1
          · exact Finset.prod_congr rfl fun q hq => by simp [hdq q (hA0 hq)]
          · exact Finset.prod_congr rfl fun q hq => by simp [hdq q (hB0 hq)]
        rw [hfp_eq, hf0_eq]
    have hfp_sum : (1 / (p : ℝ)) * ∑ a ∈ Finset.range p, fp a =
        if (p ∈ A ↔ p ∈ B) then (if p ∈ A then (p : ℝ) - 1 else 1) else 0 := by
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
      have hcard0 : (Finset.range p |>.filter (fun a => p ∣ a)).card = 1 := by
        have : (Finset.range p).filter (fun a => p ∣ a) = {0} := by
          ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨hlt, hd⟩; exact Nat.eq_zero_of_dvd_of_lt hd hlt
          · rintro rfl; exact ⟨hp.pos, dvd_zero p⟩
        rw [this, Finset.card_singleton]
      have hcard1 : (Finset.range p |>.filter (fun a => ¬ p ∣ a)).card = p - 1 := by
        have htot := Finset.card_filter_add_card_filter_not (s := Finset.range p) (p := fun a => p ∣ a)
        rw [hcard0, Finset.card_range] at htot; omega
      by_cases hpa : p ∈ A <;> by_cases hpb : p ∈ B
      · simp only [fp, hpa, hpb, ↓reduceIte, iff_self]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range p) (fun a => p ∣ a)]
        have h1 : ∑ a ∈ (Finset.range p).filter (fun a => p ∣ a),
            (if p ∣ a then (p : ℝ) - 1 else -1) * (if p ∣ a then (p : ℝ) - 1 else -1) =
            ((p : ℝ) - 1) ^ 2 := by
          trans ∑ _a ∈ (Finset.range p).filter (fun a => p ∣ a), ((p : ℝ) - 1) ^ 2
          · refine Finset.sum_congr rfl fun a ha => ?_
            simp [(Finset.mem_filter.mp ha).2, sq]
          · simp [hcard0]
        have h2 : ∑ a ∈ (Finset.range p).filter (fun a => ¬ p ∣ a),
            (if p ∣ a then (p : ℝ) - 1 else -1) * (if p ∣ a then (p : ℝ) - 1 else -1) =
            (p : ℝ) - 1 := by
          trans ∑ _a ∈ (Finset.range p).filter (fun a => ¬ p ∣ a), (1 : ℝ)
          · refine Finset.sum_congr rfl fun a ha => ?_
            simp [(Finset.mem_filter.mp ha).2]
          · simp [hcard1, Nat.cast_sub hp.one_lt.le]
        rw [h1, h2]; field_simp; ring
      · simp only [fp, hpa, hpb, ↓reduceIte, mul_one, true_iff, false_iff, iff_false, not_true_eq_false]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range p) (fun a => p ∣ a)]
        have h1 : ∑ a ∈ (Finset.range p).filter (fun a => p ∣ a),
            (if p ∣ a then (p : ℝ) - 1 else -1) = (p : ℝ) - 1 := by
          trans ∑ _a ∈ (Finset.range p).filter (fun a => p ∣ a), ((p : ℝ) - 1)
          · refine Finset.sum_congr rfl fun a ha => by simp [(Finset.mem_filter.mp ha).2]
          · simp [hcard0]
        have h2 : ∑ a ∈ (Finset.range p).filter (fun a => ¬ p ∣ a),
            (if p ∣ a then (p : ℝ) - 1 else -1) = -((p : ℝ) - 1) := by
          trans ∑ _a ∈ (Finset.range p).filter (fun a => ¬ p ∣ a), (-1 : ℝ)
          · refine Finset.sum_congr rfl fun a ha => by simp [(Finset.mem_filter.mp ha).2]
          · simp [hcard1, Nat.cast_sub hp.one_lt.le]
        rw [h1, h2]; ring
      · simp only [fp, hpa, hpb, ↓reduceIte, one_mul, false_iff, not_true_eq_false]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range p) (fun a => p ∣ a)]
        have h1 : ∑ a ∈ (Finset.range p).filter (fun a => p ∣ a),
            (if p ∣ a then (p : ℝ) - 1 else -1) = (p : ℝ) - 1 := by
          trans ∑ _a ∈ (Finset.range p).filter (fun a => p ∣ a), ((p : ℝ) - 1)
          · refine Finset.sum_congr rfl fun a ha => by simp [(Finset.mem_filter.mp ha).2]
          · simp [hcard0]
        have h2 : ∑ a ∈ (Finset.range p).filter (fun a => ¬ p ∣ a),
            (if p ∣ a then (p : ℝ) - 1 else -1) = -((p : ℝ) - 1) := by
          trans ∑ _a ∈ (Finset.range p).filter (fun a => ¬ p ∣ a), (-1 : ℝ)
          · refine Finset.sum_congr rfl fun a ha => by simp [(Finset.mem_filter.mp ha).2]
          · simp [hcard1, Nat.cast_sub hp.one_lt.le]
        rw [h1, h2]; ring
      · simp [fp, hpa, hpb, hp_ne]
    rw [Finset.prod_insert hps]
    calc
      (1 / ((p * M0 : ℕ) : ℝ)) *
          ∑ m ∈ Finset.range (p * M0),
            (∏ q ∈ A, if q ∣ m then (q : ℝ) - 1 else -1) *
            (∏ q ∈ B, if q ∣ m then (q : ℝ) - 1 else -1)
        = ((1 / (p : ℝ)) * ∑ a ∈ Finset.range p, fp a) *
          ((1 / (M0 : ℝ)) * ∑ b ∈ Finset.range M0, f0 b) := by
            simp_rw [hsplit]
            rw [hsum_crt, Nat.cast_mul]; ring
      _ = (if (p ∈ A ↔ p ∈ B) then (if p ∈ A then (p : ℝ) - 1 else 1) else 0) *
          (if A0 = B0 then ∏ q ∈ A0, ((q : ℝ) - 1) else 0) := by
            rw [hfp_sum, ih hs hA0 hB0]
      _ = if A = B then ∏ q ∈ A, ((q : ℝ) - 1) else 0 := by
            have heq_iff : A = B ↔ (p ∈ A ↔ p ∈ B) ∧ A0 = B0 := by
              constructor
              · rintro rfl; exact ⟨Iff.rfl, rfl⟩
              · rintro ⟨hpab, her⟩
                ext q
                by_cases hqp : q = p
                · subst hqp; exact hpab
                · have := Finset.ext_iff.mp her q
                  simpa [A0, B0, hqp] using this
            by_cases h1 : p ∈ A ↔ p ∈ B <;> by_cases h2 : A0 = B0
            · have hab : A = B := heq_iff.mpr ⟨h1, h2⟩
              rw [if_pos h1, if_pos h2, if_pos hab]
              by_cases hpa : p ∈ A
              · rw [if_pos hpa, Finset.mul_prod_erase A (fun q => (q : ℝ) - 1) hpa]
              · rw [if_neg hpa, one_mul, show A0 = A from Finset.erase_eq_of_notMem hpa]
            · have hab : A ≠ B := fun h => h2 (heq_iff.mp h).2
              simp [h1, h2, hab]
            · have hab : A ≠ B := fun h => h1 (heq_iff.mp h).1
              simp [h1, h2, hab]
            · have hab : A ≠ B := fun h => h1 (heq_iff.mp h).1
              simp [h1, h2, hab]

private lemma sum_inv_tail_le {B k : ℕ} (hk : 1 ≤ k) :
    ∑ b ∈ (Finset.Icc 1 B).filter (fun b => B / k < b), (1 / (b : ℝ)) ≤
      1 + Real.log (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog_step : ∀ n : ℕ, 2 ≤ n → 1 / (n : ℝ) ≤ Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < n - 1)
    rw [← Real.log_div hn_pos.ne' hn1_pos.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
    have hlog_neg : Real.log (((n - 1 : ℕ) : ℝ) / (n : ℝ)) = -Real.log ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
      rw [← Real.log_inv, inv_div]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith [h, hlog_neg, (show 1 - ((n - 1 : ℕ) : ℝ) / (n : ℝ) = 1 / (n : ℝ) by rw [hcast]; field_simp; ring)]
  have htele : ∀ L R : ℕ, 1 ≤ L → L ≤ R →
      ∑ b ∈ Finset.Icc (L + 1) R, (1 / (b : ℝ)) ≤ Real.log (R : ℝ) - Real.log (L : ℝ) := by
    intro L R hL hLR
    induction R, hLR using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [show Finset.Icc (L + 1) (m + 1) = insert (m + 1) (Finset.Icc (L + 1) m) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]
      have hstep := hlog_step (m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hstep
      linarith
  by_cases hBk : B < k
  · have hdiv0 : B / k = 0 := Nat.div_eq_of_lt hBk
    rw [hdiv0]
    by_cases hB0 : B = 0
    · subst hB0; simp; exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hk))
    · have hB1 : 1 ≤ B := Nat.pos_of_ne_zero hB0
      have hfilt : (Finset.Icc 1 B).filter (fun b => 0 < b) = Finset.Icc 1 B := by
        ext b; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfilt]
      have hsplit : Finset.Icc 1 B = insert 1 (Finset.Icc 2 B) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have ht := htele 1 B le_rfl hB1
      simp only [Nat.cast_one, Real.log_one, sub_zero, div_one] at ht ⊢
      have hlog_le : Real.log (B : ℝ) ≤ Real.log (k : ℝ) :=
        Real.log_le_log (by exact_mod_cast hB1) (by exact_mod_cast hBk.le)
      linarith
  · have hL1 : 1 ≤ B / k := Nat.div_pos (not_lt.mp hBk) hk
    have hLB : B / k ≤ B := Nat.div_le_self B k
    have hfilt : (Finset.Icc 1 B).filter (fun b => B / k < b) = Finset.Icc (B / k + 1) B := by
      ext b; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt]
    have ht := htele (B / k) B hL1 hLB
    have hB_le : (B : ℝ) ≤ 2 * (B / k : ℕ) * (k : ℝ) := by
      have hnat : B ≤ 2 * (B / k) * k := by
        have h1 : B < (B / k + 1) * k := by
          have := Nat.div_add_mod B k
          have := Nat.mod_lt B (by omega : 0 < k)
          nlinarith
        nlinarith
      exact_mod_cast hnat
    have hL_pos : (0 : ℝ) < (B / k : ℕ) := by exact_mod_cast hL1
    have hB_pos : (0 : ℝ) < B := by exact_mod_cast (lt_of_lt_of_le (Nat.zero_lt_of_lt hL1) hLB)
    have hlog_diff : Real.log (B : ℝ) - Real.log ((B / k : ℕ) : ℝ) ≤ Real.log (2 * (k : ℝ)) := by
      rw [← Real.log_div hB_pos.ne' hL_pos.ne']
      refine Real.log_le_log (div_pos hB_pos hL_pos) ?_
      rw [div_le_iff₀ hL_pos]; linarith
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    rw [Real.log_mul (by norm_num) hk_pos.ne'] at hlog_diff
    linarith

private lemma sum_sqf_inv_mul_totient_le (T : ℕ) :
    ∑ a ∈ (Finset.Icc 1 T).filter Squarefree, 1 / ((a : ℝ) * (a.totient : ℝ)) ≤ 4 := by
  let S := (Finset.Icc 2 T).filter Nat.Prime
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hprod_le : ∑ a ∈ (Finset.Icc 1 T).filter Squarefree, 1 / ((a : ℝ) * (a.totient : ℝ)) ≤
      ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [Finset.prod_one_add]
    have hsum_eq : ∑ A ∈ S.powerset, ∏ p ∈ A, 1 / ((p : ℝ) * ((p : ℝ) - 1)) =
        ∑ a ∈ S.powerset.image (fun A => ∏ p ∈ A, p), 1 / ((a : ℝ) * (a.totient : ℝ)) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun A hA => ?_
        have hAp : ∀ p ∈ A, p.Prime := fun p hp => hS_prime p (Finset.mem_powerset.mp hA hp)
        obtain ⟨hsq, hpf⟩ := sqf_prod_of_prime_finset hAp
        rw [totient_sqf_eq_prod hsq, hpf, Nat.cast_prod, ← Finset.prod_mul_distrib,
          one_div, ← Finset.prod_inv_distrib]
        simp only [one_div]
      · intro A1 hA1 A2 hA2 heq
        dsimp only at heq
        have h1 := (sqf_prod_of_prime_finset (fun p hp => hS_prime p (Finset.mem_powerset.mp hA1 hp))).2
        have h2 := (sqf_prod_of_prime_finset (fun p hp => hS_prime p (Finset.mem_powerset.mp hA2 hp))).2
        rw [← h1, ← h2, heq]
    rw [hsum_eq]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha
    rw [Finset.mem_image]
    refine ⟨a.primeFactors, Finset.mem_powerset.mpr ?_, Nat.prod_primeFactors_of_squarefree ha.2⟩
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.two_le,
      le_trans (Nat.le_of_dvd ha.1.1 (Nat.dvd_of_mem_primeFactors hp)) ha.1.2⟩, hpp⟩
  have hstep1 : ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤
      ∏ n ∈ Finset.Icc 2 T, (1 + 1 / ((n : ℝ) * ((n : ℝ) - 1))) := by
    have hsplit := (Finset.prod_filter_mul_prod_filter_not (Finset.Icc 2 T) Nat.Prime
      (fun n => 1 + 1 / ((n : ℝ) * ((n : ℝ) - 1)))).symm
    rw [hsplit]
    have h1 : 0 ≤ ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
      Finset.prod_nonneg fun p hp => by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        have : 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := div_nonneg zero_le_one (by nlinarith)
        linarith
    have h2 : 1 ≤ ∏ n ∈ (Finset.Icc 2 T).filter (fun n => ¬ n.Prime), (1 + 1 / ((n : ℝ) * ((n : ℝ) - 1))) := by
      have hgen : ∀ s : Finset ℕ, (∀ n ∈ s, 1 ≤ 1 + 1 / ((n : ℝ) * ((n : ℝ) - 1))) →
          1 ≤ ∏ n ∈ s, (1 + 1 / ((n : ℝ) * ((n : ℝ) - 1))) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a s has ih =>
          intro h
          rw [Finset.prod_insert has]
          have ha := h a (Finset.mem_insert_self a s)
          have hs := ih fun n hn => h n (Finset.mem_insert_of_mem hn)
          nlinarith
      exact hgen _ fun n hn => by
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
        have : 0 ≤ 1 / ((n : ℝ) * ((n : ℝ) - 1)) := div_nonneg zero_le_one (by nlinarith)
        linarith
    nlinarith
  have hstep2 : ∏ n ∈ Finset.Icc 2 T, (1 + 1 / ((n : ℝ) * ((n : ℝ) - 1))) ≤
      Real.exp (∑ n ∈ Finset.Icc 2 T, 1 / ((n : ℝ) * ((n : ℝ) - 1))) := by
    rw [Real.exp_sum]
    have hgen : ∀ s : Finset ℕ, (∀ n ∈ s, 0 ≤ 1 + 1 / ((n : ℝ) * ((n : ℝ) - 1))) →
        ∏ n ∈ s, (1 + 1 / ((n : ℝ) * ((n : ℝ) - 1))) ≤ ∏ n ∈ s, Real.exp (1 / ((n : ℝ) * ((n : ℝ) - 1))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s has ih =>
        intro hnn
        rw [Finset.prod_insert has, Finset.prod_insert has]
        have ha : 1 + 1 / ((a : ℝ) * ((a : ℝ) - 1)) ≤ Real.exp (1 / ((a : ℝ) * ((a : ℝ) - 1))) :=
          (Real.add_one_le_exp _).trans_eq' (by ring)
        exact mul_le_mul ha (ih fun n hn => hnn n (Finset.mem_insert_of_mem hn))
          (Finset.prod_nonneg fun n hn => hnn n (Finset.mem_insert_of_mem hn))
          (Real.exp_pos _).le
    exact hgen _ fun n hn => by
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have : 0 ≤ 1 / ((n : ℝ) * ((n : ℝ) - 1)) := div_nonneg zero_le_one (by nlinarith)
      linarith
  have htele : ∑ n ∈ Finset.Icc 2 T, 1 / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 1 := by
    by_cases hT : T < 2
    · have : Finset.Icc 2 T = ∅ := Finset.Icc_eq_empty_of_lt hT
      simp [this]
    · have hT2 : 2 ≤ T := not_lt.mp hT
      have hgen : ∀ m : ℕ, 2 ≤ m →
          ∑ n ∈ Finset.Icc 2 m, 1 / ((n : ℝ) * ((n : ℝ) - 1)) = 1 - 1 / (m : ℝ) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
          rw [show Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
          rw [Finset.sum_insert (by simp), ih]
          push_cast
          have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hk0, hk1]; ring
      rw [hgen T hT2]
      have : 0 ≤ 1 / (T : ℝ) := by positivity
      linarith
  have hexp1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  exact hprod_le.trans (hstep1.trans (hstep2.trans ((Real.exp_le_exp.mpr htele).trans hexp1)))

private lemma sum_primes_log_div_sq_le_one (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
  let g : ℝ → ℝ := fun t => Real.log t / t ^ 2
  let h : ℝ → ℝ := fun t => (1 + Real.log t) / t
  have hlog2_lt : Real.log 2 < 7 / 10 := by
    have := Real.log_two_lt_d9; linarith
  have hlog3_lt : Real.log 3 < 6 / 5 := by
    have hexp : (3 : ℝ) < Real.exp (6 / 5) := by
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 5) 4
      simp [Finset.sum_range_succ, Nat.factorial] at hs
      linarith
    calc Real.log 3 < Real.log (Real.exp (6 / 5)) := Real.log_lt_log (by norm_num) hexp
      _ = 6 / 5 := Real.log_exp _
  have hstep : ∀ n : ℕ, 3 ≤ n → g (n : ℝ) ≤ h ((n - 1 : ℕ) : ℝ) - h (n : ℝ) := by
    intro n hn
    have hn1_ge : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - 1)
    have hn_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hg_anti : ∀ t ∈ Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ), g (n : ℝ) ≤ g t := by
      have hanti : AntitoneOn g (Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
        · exact (Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [ht.1])).div
            (continuous_pow 2).continuousOn (fun t ht => pow_ne_zero 2 (ne_of_gt (by linarith [ht.1])))
        · intro t ht
          rw [interior_Icc] at ht
          have ht_pos : 0 < t := by linarith [ht.1]
          exact ((Real.differentiableAt_log ht_pos.ne').div (differentiableAt_pow 2)
            (pow_ne_zero 2 ht_pos.ne')).differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have ht_pos : 0 < t := by linarith [ht.1]
          have ht_ge2 : (2 : ℝ) ≤ t := by linarith [ht.1]
          have hd : HasDerivAt g ((1 - 2 * Real.log t) / t ^ 3) t := by
            have h1 := (Real.hasDerivAt_log ht_pos.ne').div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht_pos.ne')
            convert h1 using 1
            field_simp; ring
          rw [hd.deriv]
          apply div_nonpos_of_nonpos_of_nonneg _ (pow_nonneg ht_pos.le 3)
          have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
            rw [Real.le_log_iff_exp_le (by norm_num)]
            linarith [Real.exp_one_lt_d9]
          have h2log : 2 * Real.log t = Real.log (t ^ 2) := by rw [Real.log_pow]; norm_num
          rw [h2log]
          have : (4 : ℝ) ≤ t ^ 2 := by nlinarith
          linarith [Real.log_le_log (by norm_num) this]
      intro t ht
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      exact hanti ht ⟨by linarith [hn1_ge, hn_ge, hcast], le_rfl⟩ ht.2
    let f : ℝ → ℝ := fun t => h t + g (n : ℝ) * t
    have hf_anti : AntitoneOn f (Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
      · refine ContinuousOn.add ?_ (continuousOn_const.mul continuousOn_id)
        exact (continuousOn_const.add (Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [ht.1]))).div
          continuousOn_id (fun t ht => ne_of_gt (by linarith [ht.1]))
      · intro t ht
        rw [interior_Icc] at ht
        have ht_pos : 0 < t := by linarith [ht.1]
        have hh : DifferentiableAt ℝ h t :=
          ((differentiableAt_const 1).add (Real.differentiableAt_log ht_pos.ne')).div
            differentiableAt_id ht_pos.ne'
        exact (hh.add ((differentiableAt_const _).mul differentiableAt_id)).differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht_pos : 0 < t := by linarith [ht.1]
        have hh : HasDerivAt h (-g t) t := by
          have h1 := ((hasDerivAt_const t (1 : ℝ)).add (Real.hasDerivAt_log ht_pos.ne')).div
            (hasDerivAt_id t) ht_pos.ne'
          refine h1.congr_deriv ?_
          dsimp only [g, Pi.add_apply, Pi.div_apply, id_eq]
          field_simp [ht_pos.ne']
          ring
        have hf : HasDerivAt f (-g t + g (n : ℝ)) t := by
          have h2 : HasDerivAt (fun y : ℝ => g (n : ℝ) * y) (g (n : ℝ)) t := by
            simpa [mul_one] using (hasDerivAt_id t).const_mul (g (n : ℝ))
          exact hh.add h2
        rw [hf.deriv]
        have := hg_anti t (Set.Ioo_subset_Icc_self ht)
        linarith
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hle_sub : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by linarith
    have hle := hf_anti ⟨le_rfl, hle_sub⟩ ⟨hle_sub, le_rfl⟩ hle_sub
    change h (n : ℝ) + g (n : ℝ) * (n : ℝ) ≤ h ((n - 1 : ℕ) : ℝ) + g (n : ℝ) * ((n - 1 : ℕ) : ℝ) at hle
    rw [hcast] at hle ⊢
    linarith
  have htele : ∀ R : ℕ, 4 ≤ R → ∑ n ∈ Finset.Icc 5 R, g (n : ℝ) ≤ h 4 := by
    intro R hR
    have haux : ∑ n ∈ Finset.Icc 5 R, g (n : ℝ) ≤ h 4 - h (R : ℝ) := by
      induction R, hR using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [show Finset.Icc 5 (m + 1) = insert (m + 1) (Finset.Icc 5 m) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp)]
        have hs := hstep (m + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hs
        linarith
    have hR_pos : (0 : ℝ) < R := by positivity
    have hh_nonneg : 0 ≤ h (R : ℝ) := by
      dsimp only [h]
      apply div_nonneg _ hR_pos.le
      linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ R) : (1 : ℝ) ≤ R)]
    linarith
  let R := max 4 (S.sup id)
  have hsub : S ⊆ {2, 3} ∪ Finset.Icc 5 R := by
    intro p hp
    have hpp := hS p hp
    have hp2 : 2 ≤ p := hpp.two_le
    have hpR : p ≤ R := le_trans (Finset.le_sup (f := id) hp) (le_max_right _ _)
    by_cases h2 : p = 2
    · simp [h2]
    · by_cases h3 : p = 3
      · simp [h3]
      · have h4 : p ≠ 4 := fun h => by subst h; norm_num at hpp
        simp only [Finset.mem_union, Finset.mem_Icc]
        exact Or.inr ⟨by omega, hpR⟩
  have hnonneg : ∀ n ∈ ({2, 3} ∪ Finset.Icc 5 R : Finset ℕ), 0 ≤ g (n : ℝ) := by
    intro n hn
    have hn2 : (1 : ℝ) ≤ n := by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hn
      rcases hn with (rfl | rfl) | ⟨h5, _⟩ <;> norm_cast <;> omega
    exact div_nonneg (Real.log_nonneg hn2) (sq_nonneg _)
  calc ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) ^ 2
      ≤ ∑ n ∈ ({2, 3} ∪ Finset.Icc 5 R), g (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => hnonneg n hn)
    _ = g 2 + g 3 + ∑ n ∈ Finset.Icc 5 R, g (n : ℝ) := by
        rw [Finset.sum_union (by simp), Finset.sum_pair (by norm_num)]
        norm_num
    _ ≤ g 2 + g 3 + h 4 := by linarith [htele R (le_max_left _ _)]
    _ ≤ 1 := by
        dsimp only [g, h]
        have hlog4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        rw [hlog4]
        linarith

private lemma subset_sum_weight {S : Finset ℕ} (a b w : ℕ → ℝ)
    (ha : ∀ p ∈ S, 1 ≤ a p) (hb : ∀ p ∈ S, 0 ≤ b p) (hw : ∀ p ∈ S, 0 ≤ w p) :
    ∑ A ∈ S.powerset,
      (∏ p ∈ S \ A, a p) * (∏ p ∈ A, b p) * (1 + ∑ p ∈ A, w p) ≤
    (∏ p ∈ S, (a p + b p)) * (1 + ∑ p ∈ S, w p * b p) := by
  have hbase : ∑ A ∈ S.powerset, (∏ p ∈ S \ A, a p) * (∏ p ∈ A, b p) = ∏ p ∈ S, (a p + b p) := by
    rw [show ∏ p ∈ S, (a p + b p) = ∏ p ∈ S, (b p + a p) from Finset.prod_congr rfl fun _ _ => add_comm _ _,
      Finset.prod_add]
    refine Finset.sum_congr rfl fun A _ => mul_comm _ _
  have hwt : ∑ A ∈ S.powerset, (∏ p ∈ S \ A, a p) * (∏ p ∈ A, b p) * (∑ p ∈ A, w p) =
      ∑ q ∈ S, w q * b q * ∏ p ∈ S.erase q, (a p + b p) := by
    simp_rw [Finset.mul_sum]
    have hcomm : ∑ A ∈ S.powerset, ∑ q ∈ A, (∏ p ∈ S \ A, a p) * (∏ p ∈ A, b p) * w q =
        ∑ q ∈ S, ∑ A ∈ S.powerset.filter (fun A => q ∈ A), (∏ p ∈ S \ A, a p) * (∏ p ∈ A, b p) * w q := by
      have h1 : ∀ A ∈ S.powerset, ∑ q ∈ A, (∏ p ∈ S \ A, a p) * (∏ p ∈ A, b p) * w q =
          ∑ q ∈ S, if q ∈ A then (∏ p ∈ S \ A, a p) * (∏ p ∈ A, b p) * w q else 0 := by
        intro A hA
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hA)]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => (Finset.sum_filter _ _).symm
    rw [hcomm]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [show (w q * b q * ∏ p ∈ S.erase q, (a p + b p)) =
        ∑ B ∈ (S.erase q).powerset, (∏ p ∈ (S.erase q) \ B, a p) * (∏ p ∈ B, b p) * (w q * b q) by
      rw [← Finset.sum_mul,
        show ∏ p ∈ S.erase q, (a p + b p) = ∏ p ∈ S.erase q, (b p + a p) from Finset.prod_congr rfl fun _ _ => add_comm _ _,
        Finset.prod_add, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun B _ => by ring]
    refine Finset.sum_bij (fun A _ => A.erase q) ?_ ?_ ?_ ?_
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_powerset] at hA
      rw [Finset.mem_powerset]
      exact Finset.erase_subset_erase q hA.1
    · intro A1 hA1 A2 hA2 heq
      simp only [Finset.mem_filter] at hA1 hA2
      rw [← Finset.insert_erase hA1.2, ← Finset.insert_erase hA2.2, heq]
    · intro B hB
      rw [Finset.mem_powerset] at hB
      refine ⟨insert q B, ?_, Finset.erase_insert (fun h => (Finset.notMem_erase q S) (hB h))⟩
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.insert_subset hq (hB.trans (Finset.erase_subset q S)), Finset.mem_insert_self q B⟩
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_powerset] at hA
      have hdiff : S \ A = S.erase q \ A.erase q := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
        constructor
        · rintro ⟨hxS, hxA⟩; exact ⟨⟨fun h => hxA (h ▸ hA.2), hxS⟩, fun h => hxA h.2⟩
        · rintro ⟨⟨hxne, hxS⟩, hxA⟩; exact ⟨hxS, fun hx => hxA ⟨hxne, hx⟩⟩
      rw [← Finset.mul_prod_erase A b hA.2, hdiff]
      ring
  have hwt_le : ∑ q ∈ S, w q * b q * ∏ p ∈ S.erase q, (a p + b p) ≤
      (∏ p ∈ S, (a p + b p)) * ∑ q ∈ S, w q * b q := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have hprod_le : ∏ p ∈ S.erase q, (a p + b p) ≤ ∏ p ∈ S, (a p + b p) := by
      rw [← Finset.mul_prod_erase S (fun p => a p + b p) hq]
      have h1 : 1 ≤ a q + b q := by linarith [ha q hq, hb q hq]
      have h2 : 0 ≤ ∏ p ∈ S.erase q, (a p + b p) :=
        Finset.prod_nonneg fun p hp => by
          have hpS := Finset.mem_of_mem_erase hp
          linarith [ha p hpS, hb p hpS]
      nlinarith
    have hwb : 0 ≤ w q * b q := mul_nonneg (hw q hq) (hb q hq)
    nlinarith
  have hsum_split : ∑ A ∈ S.powerset,
      (∏ p ∈ S \ A, a p) * (∏ p ∈ A, b p) * (1 + ∑ p ∈ A, w p) =
      (∑ A ∈ S.powerset, (∏ p ∈ S \ A, a p) * (∏ p ∈ A, b p)) +
      (∑ A ∈ S.powerset, (∏ p ∈ S \ A, a p) * (∏ p ∈ A, b p) * (∑ p ∈ A, w p)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => by ring
  linarith

theorem Conjectures.Goldbach.RoughRamanujanSquareDivisibilityPerturbation : (by
  classical
  exact
    let sqfIcc : ℕ → Finset ℕ := fun T => (Finset.Icc 1 T).filter Squarefree
    let ram : ℕ → ℕ → ℝ := fun c m =>
      ∑ e ∈ c.divisors.filter (fun e => e ∣ m), (e : ℝ) * (ArithmeticFunction.moebius (c / e) : ℝ)
    let HT : ℕ → ℝ := fun T => ∑ d ∈ sqfIcc T, 1 / (d.totient : ℝ)
    let KT : ℕ → ℕ → ℝ := fun T m =>
      ∑ d ∈ sqfIcc T, (ArithmeticFunction.moebius d : ℝ) * ram d m / (d.totient : ℝ)
    let UT : ℕ → ℕ → ℝ := fun T m => (KT T m) ^ 2 / HT T
    (∀ (T m : ℕ), 2 ≤ T → 1 ≤ m →
      (∀ p : ℕ, p.Prime → p ≤ T → ¬ p ∣ m) →
      KT T m = HT T ∧ UT T m = HT T) ∧
    (∀ (T : ℕ) (S : Finset ℕ) (k : ℕ), 2 ≤ T →
      (∀ p ∈ S, p.Prime) →
      (∀ p : ℕ, p.Prime → p ≤ T → p ∈ S) →
      let M := ∏ p ∈ S, p
      1 < k → Squarefree k → k ∣ M →
      let Pstar := (1 / (M : ℝ)) * ∑ m ∈ (Finset.range M).filter (fun m => k ∣ m), UT T m
      Pstar = (1 / ((k : ℝ) * HT T)) *
        ∑ d ∈ (sqfIcc T).filter (fun d => Nat.Coprime d k),
          (1 / (d.totient : ℝ)) *
            (∑ e ∈ k.divisors.filter (fun e => e ≤ T / d), (ArithmeticFunction.moebius e : ℝ)) ^ 2 ∧
      Pstar ≤ ((4 : ℝ) ^ k.primeFactors.card / (k : ℝ)) *
        min 1 (4 * (1 + Real.log (k : ℝ)) / HT T)) ∧
    (∀ (T : ℕ) (S : Finset ℕ) (N D : ℕ) (C : ℝ) (f0 f1 : ℕ → ℝ),
      2 ≤ T → 1 ≤ N → 1 ≤ D → 0 ≤ C →
      (∀ p ∈ S, p.Prime) →
      (∀ p : ℕ, p.Prime → p ≤ T → p ∈ S) →
      (∀ p ∈ S, |f0 p| ≤ if p ∣ D then 1 + C / (p : ℝ) else 1 + C / (p : ℝ) ^ 2) →
      (∀ p ∈ S, |f1 p - f0 p| ≤ if p ∣ N then C else C / (p : ℝ)) →
      let M := ∏ p ∈ S, p
      let F : ℕ → ℝ := fun m => ∏ p ∈ S, if p ∣ m then f1 p else f0 p
      |(1 / (M : ℝ)) * (∑ m ∈ Finset.range M, UT T m * F m) - (∏ p ∈ S, f0 p)| ≤
        (4 / HT T) *
          (∏ p ∈ S.filter (fun p => p ∣ D), (1 + C / (p : ℝ))) *
          (∏ p ∈ S.filter (fun p => p ∣ N), (1 + 4 * C / (p : ℝ))) *
          (∏ p ∈ S, (1 + 5 * C / (p : ℝ) ^ 2)) *
          (1 + 4 * C + 4 * C * ∑ p ∈ S.filter (fun p => p ∣ N), Real.log (p : ℝ) / (p : ℝ)))) := by
  classical
  dsimp only
  have hHT_pos : ∀ T : ℕ, 1 ≤ T → 0 < ∑ d ∈ (Finset.Icc 1 T).filter Squarefree, 1 / (d.totient : ℝ) := by
    intro T hT
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / ((1 : ℕ).totient : ℝ)) ?_
    exact Finset.single_le_sum (f := fun d : ℕ => 1 / (d.totient : ℝ))
      (fun d _ => by positivity) (by simp [hT, squarefree_one])
  have hPart2_eq : ∀ (T : ℕ) (S : Finset ℕ) (k : ℕ), 2 ≤ T →
      (∀ p ∈ S, p.Prime) →
      (∀ p : ℕ, p.Prime → p ≤ T → p ∈ S) →
      Squarefree k → k ∣ (∏ p ∈ S, p) →
      (1 / ((∏ p ∈ S, p : ℕ) : ℝ)) *
        ∑ m ∈ (Finset.range (∏ p ∈ S, p)).filter (fun m => k ∣ m),
          (∑ d ∈ (Finset.Icc 1 T).filter Squarefree,
            (ArithmeticFunction.moebius d : ℝ) *
              (∑ e ∈ d.divisors.filter (fun e => e ∣ m),
                (e : ℝ) * (ArithmeticFunction.moebius (d / e) : ℝ)) / (d.totient : ℝ)) ^ 2 /
          (∑ d ∈ (Finset.Icc 1 T).filter Squarefree, 1 / (d.totient : ℝ)) =
      (1 / ((k : ℝ) * (∑ d ∈ (Finset.Icc 1 T).filter Squarefree, 1 / (d.totient : ℝ)))) *
        ∑ d ∈ ((Finset.Icc 1 T).filter Squarefree).filter (fun d => Nat.Coprime d k),
          (1 / (d.totient : ℝ)) *
            (∑ e ∈ k.divisors.filter (fun e => e ≤ T / d), (ArithmeticFunction.moebius e : ℝ)) ^ 2 := by
    intro T S k hT hS hST hk_sq hk_dvd
    set sqfIccT := (Finset.Icc 1 T).filter Squarefree
    set HT := ∑ d ∈ sqfIccT, 1 / (d.totient : ℝ)
    set M := ∏ p ∈ S, p
    have hHT_p : 0 < HT := hHT_pos T (by omega)
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hk_sq.ne_zero
    set S' := S.filter (fun p => ¬ p ∈ k.primeFactors)
    have hS'_prime : ∀ p ∈ S', p.Prime := fun p hp => hS p (Finset.mem_filter.mp hp).1
    have hk_pf_sub : k.primeFactors ⊆ S := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ M := dvd_trans (Nat.dvd_of_mem_primeFactors hp) hk_dvd
      have ⟨q, hqS, hpq⟩ := hpp.prime.exists_mem_finset_dvd hpd
      have := (Nat.prime_dvd_prime_iff_eq hpp (hS q hqS)).mp hpq
      exact this ▸ hqS
    have hk_eq : k = ∏ p ∈ k.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hk_sq).symm
    have hM_eq : M = k * ∏ p ∈ S', p := by
      rw [hk_eq]
      dsimp only [M, S']
      have hfilt_eq : S.filter (fun p => p ∈ k.primeFactors) = k.primeFactors := by
        ext p; simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hk_pf_sub h, h⟩⟩
      have hsp := (Finset.prod_filter_mul_prod_filter_not S (fun p => p ∈ k.primeFactors) (fun p => p)).symm
      rw [hfilt_eq] at hsp
      exact hsp
    set M' := ∏ p ∈ S', p
    have hM'_pos : 0 < M' := Finset.prod_pos fun p hp => (hS'_prime p hp).pos
    have hcop_kM' : Nat.Coprime k M' := by
      rw [hk_eq]
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
      have hq' := Finset.mem_filter.mp hq
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (hS q hq'.1)).mpr
        (fun heq => hq'.2 (heq ▸ hp))
    let A : ℕ → ℝ := fun d =>
      ∑ e ∈ k.divisors.filter (fun e => e ≤ T / d), (ArithmeticFunction.moebius e : ℝ)
    let Ck := sqfIccT.filter (fun d => Nat.Coprime d k)
    have hKT_factor : ∀ r : ℕ,
        ∑ d ∈ sqfIccT, (ArithmeticFunction.moebius d : ℝ) *
          (∑ e ∈ d.divisors.filter (fun e => e ∣ k * r),
            (e : ℝ) * (ArithmeticFunction.moebius (d / e) : ℝ)) / (d.totient : ℝ) =
        ∑ h ∈ Ck, A h *
          ((∏ p ∈ h.primeFactors, if p ∣ r then (p : ℝ) - 1 else -1) *
           ((ArithmeticFunction.moebius h : ℝ) / (h.totient : ℝ))) := by
      intro r
      have hlhs : ∀ d ∈ sqfIccT,
          (ArithmeticFunction.moebius d : ℝ) *
            (∑ e ∈ d.divisors.filter (fun e => e ∣ k * r),
              (e : ℝ) * (ArithmeticFunction.moebius (d / e) : ℝ)) / (d.totient : ℝ) =
          (ArithmeticFunction.moebius (Nat.gcd d k) : ℝ) *
            ((∏ p ∈ (d / Nat.gcd d k).primeFactors, if p ∣ r then (p : ℝ) - 1 else -1) *
             ((ArithmeticFunction.moebius (d / Nat.gcd d k) : ℝ) / ((d / Nat.gcd d k).totient : ℝ))) := by
        intro d hd
        have hd_sq : Squarefree d := (Finset.mem_filter.mp hd).2
        set g := Nat.gcd d k
        set h := d / g
        have hgd : g ∣ d := Nat.gcd_dvd_left d k
        have hdh : d = h * g := (Nat.div_mul_cancel hgd).symm
        have hhg_cop : Nat.Coprime h g := by
          have : Squarefree (h * g) := hdh ▸ hd_sq
          exact (Nat.squarefree_mul_iff.mp this).1
        have hhk_cop : Nat.Coprime h k := by
          refine Nat.Coprime.coprime_dvd_right (dvd_refl k) ?_
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
          have hph : p ∣ h := dvd_trans hpd (Nat.gcd_dvd_left h k)
          have hpk : p ∣ k := dvd_trans hpd (Nat.gcd_dvd_right h k)
          have hpd' : p ∣ d := dvd_trans hph (Nat.div_dvd_of_dvd hgd)
          have hpg : p ∣ g := Nat.dvd_gcd hpd' hpk
          exact hp.not_dvd_one (hhg_cop.gcd_eq_one ▸ Nat.dvd_gcd hph hpg)
        have hhr_cop : ∀ p ∈ h.primeFactors, p ∣ k * r ↔ p ∣ r := fun p hp => by
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hph := Nat.dvd_of_mem_primeFactors hp
          have hnpk : ¬ p ∣ k := fun hpk => hpp.not_dvd_one (hhk_cop.gcd_eq_one ▸ Nat.dvd_gcd hph hpk)
          exact ⟨fun h => (hpp.dvd_mul.mp h).resolve_left hnpk, fun h => dvd_mul_of_dvd_right h k⟩
        have hh_sq : Squarefree h := hd_sq.squarefree_of_dvd (Nat.div_dvd_of_dvd hgd)
        have hg_sq : Squarefree g := hd_sq.squarefree_of_dvd hgd
        rw [mu_ram_div_totient_sqf hd_sq (k * r)]
        have hpf_eq : d.primeFactors = h.primeFactors ∪ g.primeFactors := by
          rw [hdh, Nat.primeFactors_mul (by exact hh_sq.ne_zero) (by exact hg_sq.ne_zero)]
        have hpf_disj : Disjoint h.primeFactors g.primeFactors := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          exact (Nat.prime_of_mem_primeFactors hp1).not_dvd_one
            (hhg_cop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp1) (Nat.dvd_of_mem_primeFactors hp2))
        rw [hpf_eq, Finset.prod_union hpf_disj]
        have hg_prod : ∏ p ∈ g.primeFactors, (if p ∣ k * r then (-1 : ℝ) else 1 / ((p : ℝ) - 1)) =
            (ArithmeticFunction.moebius g : ℝ) := by
          rw [mu_sqf_eq_prod hg_sq]
          refine Finset.prod_congr rfl fun p hp => ?_
          have hpk : p ∣ k := dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Nat.gcd_dvd_right d k)
          simp [dvd_mul_of_dvd_left hpk r]
        have hh_prod : ∏ p ∈ h.primeFactors, (if p ∣ k * r then (-1 : ℝ) else 1 / ((p : ℝ) - 1)) =
            (∏ p ∈ h.primeFactors, if p ∣ r then (p : ℝ) - 1 else -1) *
            ((ArithmeticFunction.moebius h : ℝ) / (h.totient : ℝ)) := by
          rw [mu_sqf_eq_prod hh_sq, totient_sqf_eq_prod hh_sq, mul_div_assoc',
            ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun p hp => ?_
          have hsub : (p : ℝ) - 1 ≠ 0 := by
            have : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
            linarith
          by_cases hpr : p ∣ r
          · have hpkr : p ∣ k * r := (hhr_cop p hp).mpr hpr
            simp only [hpr, hpkr, ↓reduceIte]
            field_simp [hsub]
          · have hnpkr : ¬ p ∣ k * r := mt (hhr_cop p hp).mp hpr
            simp [hpr, hnpkr, hsub]
        rw [hg_prod, hh_prod]; ring
      rw [Finset.sum_congr rfl hlhs]
      simp_rw [A, Finset.sum_mul]
      symm
      rw [show (∑ h ∈ Ck, ∑ e ∈ k.divisors.filter (fun e => e ≤ T / h),
            (ArithmeticFunction.moebius e : ℝ) *
              ((∏ p ∈ h.primeFactors, if p ∣ r then (p : ℝ) - 1 else -1) *
               ((ArithmeticFunction.moebius h : ℝ) / (h.totient : ℝ)))) =
          ∑ x ∈ Ck.sigma (fun h => k.divisors.filter (fun e => e ≤ T / h)),
            (ArithmeticFunction.moebius x.2 : ℝ) *
              ((∏ p ∈ x.1.primeFactors, if p ∣ r then (p : ℝ) - 1 else -1) *
               ((ArithmeticFunction.moebius x.1 : ℝ) / (x.1.totient : ℝ))) from
        Finset.sum_sigma' Ck (fun h => k.divisors.filter (fun e => e ≤ T / h)) _]
      refine Finset.sum_bij (fun x _ => x.1 * x.2) ?_ ?_ ?_ ?_
      · rintro ⟨h, e⟩ hx
        rw [Finset.mem_sigma] at hx
        rcases hx with ⟨hh_mem, he_mem⟩
        dsimp only [Ck, sqfIccT] at hh_mem
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hh_mem he_mem
        have hh_pos : 0 < h := hh_mem.1.1.1
        have he_pos : 0 < e := Nat.pos_of_ne_zero (fun h0 => by
          have : 0 ∣ k := h0 ▸ he_mem.1.1; exact hk_sq.ne_zero (zero_dvd_iff.mp this))
        have hhe_le : h * e ≤ T := (Nat.mul_le_mul_left h he_mem.2).trans (Nat.mul_div_le T h)
        have hcop_he : Nat.Coprime h e := hh_mem.2.coprime_dvd_right he_mem.1.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hh_pos he_pos, hhe_le⟩,
          (Nat.squarefree_mul hcop_he).mpr ⟨hh_mem.1.2, hk_sq.squarefree_of_dvd he_mem.1.1⟩⟩
      · rintro ⟨h1, e1⟩ hx1 ⟨h2, e2⟩ hx2 heq
        dsimp only at heq
        rw [Finset.mem_sigma] at hx1 hx2
        rcases hx1 with ⟨hh1_mem, he1_mem⟩
        rcases hx2 with ⟨hh2_mem, he2_mem⟩
        dsimp only [Ck, sqfIccT] at hh1_mem hh2_mem
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hh1_mem hh2_mem he1_mem he2_mem
        have he1_eq : Nat.gcd (h1 * e1) k = e1 := by
          rw [Nat.gcd_comm, Nat.Coprime.gcd_mul_left_cancel_right e1 hh1_mem.2, Nat.gcd_comm, Nat.gcd_eq_left he1_mem.1.1]
        have he2_eq : Nat.gcd (h2 * e2) k = e2 := by
          rw [Nat.gcd_comm, Nat.Coprime.gcd_mul_left_cancel_right e2 hh2_mem.2, Nat.gcd_comm, Nat.gcd_eq_left he2_mem.1.1]
        have he : e1 = e2 := by rw [← he1_eq, ← he2_eq, heq]
        have he2_pos : 0 < e2 := Nat.pos_of_ne_zero (fun h0 => by
          have : 0 ∣ k := h0 ▸ he2_mem.1.1; exact hk_sq.ne_zero (zero_dvd_iff.mp this))
        have hh : h1 = h2 := Nat.eq_of_mul_eq_mul_right he2_pos (he ▸ heq)
        exact Sigma.ext hh (heq_of_eq he)
      · intro d hd
        dsimp only [sqfIccT] at hd
        simp only [Finset.mem_filter, Finset.mem_Icc] at hd
        set e := Nat.gcd d k
        set h := d / e
        have hde : e ∣ d := Nat.gcd_dvd_left d k
        have hdh : h * e = d := Nat.div_mul_cancel hde
        have hcop_hk : Nat.Coprime h k := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
          have hph : p ∣ h := dvd_trans hpd (Nat.gcd_dvd_left h k)
          have hpk : p ∣ k := dvd_trans hpd (Nat.gcd_dvd_right h k)
          have hpg : p ∣ e := Nat.dvd_gcd (dvd_trans hph (Nat.div_dvd_of_dvd hde)) hpk
          have hcop_he : Nat.Coprime h e := (Nat.squarefree_mul_iff.mp (hdh ▸ hd.2)).1
          exact hp.not_dvd_one (hcop_he.gcd_eq_one ▸ Nat.dvd_gcd hph hpg)
        refine ⟨⟨h, e⟩, ?_, hdh⟩
        dsimp only [Ck, sqfIccT]
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        refine ⟨⟨⟨⟨Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hdh; omega),
          le_trans (Nat.div_le_self d e) hd.1.2⟩, hd.2.squarefree_of_dvd (Nat.div_dvd_of_dvd hde)⟩, hcop_hk⟩,
          ⟨⟨Nat.gcd_dvd_right d k, hk_sq.ne_zero⟩, ?_⟩⟩
        rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hdh; omega))]
        rw [mul_comm, hdh]; exact hd.1.2
      · rintro ⟨h, e⟩ hx
        rw [Finset.mem_sigma] at hx
        rcases hx with ⟨hh_mem, he_mem⟩
        dsimp only [Ck, sqfIccT] at hh_mem
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hh_mem he_mem
        have he_eq : Nat.gcd (h * e) k = e := by
          rw [Nat.gcd_comm, Nat.Coprime.gcd_mul_left_cancel_right e hh_mem.2, Nat.gcd_comm, Nat.gcd_eq_left he_mem.1.1]
        have he_pos : 0 < e := Nat.pos_of_ne_zero (fun h0 => by
          have : 0 ∣ k := h0 ▸ he_mem.1.1; exact hk_sq.ne_zero (zero_dvd_iff.mp this))
        dsimp only
        rw [he_eq, Nat.mul_div_cancel h he_pos]
    have hfilt_eq : (Finset.range M).filter (fun m => k ∣ m) = (Finset.range M').image (fun r => k * r) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hlt, r, rfl⟩
        exact ⟨r, by rw [hM_eq] at hlt; exact lt_of_mul_lt_mul_left hlt (Nat.zero_le k), rfl⟩
      · rintro ⟨r, hlt, rfl⟩
        exact ⟨by rw [hM_eq]; exact Nat.mul_lt_mul_of_pos_left hlt hk_pos, ⟨r, rfl⟩⟩
    rw [hfilt_eq, Finset.sum_image (fun r1 _ r2 _ heq => Nat.eq_of_mul_eq_mul_left hk_pos heq)]
    simp_rw [hKT_factor]
    rw [show (1 / (M : ℝ)) * (∑ r ∈ Finset.range M', (∑ h ∈ Ck, A h *
          ((∏ p ∈ h.primeFactors, if p ∣ r then (p : ℝ) - 1 else -1) *
           ((ArithmeticFunction.moebius h : ℝ) / (h.totient : ℝ)))) ^ 2 / HT) =
        (1 / ((k : ℝ) * HT)) *
          ((1 / (M' : ℝ)) * ∑ r ∈ Finset.range M', (∑ h ∈ Ck, A h *
            ((∏ p ∈ h.primeFactors, if p ∣ r then (p : ℝ) - 1 else -1) *
             ((ArithmeticFunction.moebius h : ℝ) / (h.totient : ℝ)))) ^ 2) by
      rw [hM_eq, Nat.cast_mul, ← Finset.sum_div]; ring]
    congr 1
    simp_rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.range M')]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h1 hh1 => ?_
    rw [Finset.mul_sum]
    have h1_sub : h1.primeFactors ⊆ S' := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hh1_f := Finset.mem_filter.mp hh1
      have hpT : p ≤ T := le_trans (Nat.le_of_dvd (Finset.mem_Icc.mp (Finset.mem_filter.mp hh1_f.1).1).1
        (Nat.dvd_of_mem_primeFactors hp)) (Finset.mem_Icc.mp (Finset.mem_filter.mp hh1_f.1).1).2
      refine Finset.mem_filter.mpr ⟨hST p hpp hpT, fun hpk => ?_⟩
      exact hpp.not_dvd_one (hh1_f.2.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hpk))
    calc ∑ h2 ∈ Ck, (1 / (M' : ℝ)) * ∑ r ∈ Finset.range M',
            A h1 * ((∏ p ∈ h1.primeFactors, if p ∣ r then (p : ℝ) - 1 else -1) *
              ((ArithmeticFunction.moebius h1 : ℝ) / (h1.totient : ℝ))) *
            (A h2 * ((∏ p ∈ h2.primeFactors, if p ∣ r then (p : ℝ) - 1 else -1) *
              ((ArithmeticFunction.moebius h2 : ℝ) / (h2.totient : ℝ))))
        = ∑ h2 ∈ Ck, (A h1 * ((ArithmeticFunction.moebius h1 : ℝ) / (h1.totient : ℝ)) *
            (A h2 * ((ArithmeticFunction.moebius h2 : ℝ) / (h2.totient : ℝ)))) *
            ((1 / (M' : ℝ)) * ∑ r ∈ Finset.range M',
              (∏ p ∈ h1.primeFactors, if p ∣ r then (p : ℝ) - 1 else -1) *
              (∏ p ∈ h2.primeFactors, if p ∣ r then (p : ℝ) - 1 else -1)) := by
            refine Finset.sum_congr rfl fun h2 _ => by
              rw [Finset.mul_sum, Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ h2 ∈ Ck, if h1 = h2 then (1 / (h1.totient : ℝ)) * (A h1) ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun h2 hh2 => ?_
            have h2_sub : h2.primeFactors ⊆ S' := by
              intro p hp
              have hpp := Nat.prime_of_mem_primeFactors hp
              have hh2_f := Finset.mem_filter.mp hh2
              have hpT : p ≤ T := le_trans (Nat.le_of_dvd (Finset.mem_Icc.mp (Finset.mem_filter.mp hh2_f.1).1).1
                (Nat.dvd_of_mem_primeFactors hp)) (Finset.mem_Icc.mp (Finset.mem_filter.mp hh2_f.1).1).2
              refine Finset.mem_filter.mpr ⟨hST p hpp hpT, fun hpk => ?_⟩
              exact hpp.not_dvd_one (hh2_f.2.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp)
                (Nat.dvd_of_mem_primeFactors hpk))
            rw [ram_orthog hS'_prime h1_sub h2_sub]
            have h1_sq : Squarefree h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hh1).1).2
            have h2_sq : Squarefree h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hh2).1).2
            have heq_iff : h1.primeFactors = h2.primeFactors ↔ h1 = h2 := by
              constructor
              · intro heq
                rw [← Nat.prod_primeFactors_of_squarefree h1_sq,
                    ← Nat.prod_primeFactors_of_squarefree h2_sq, heq]
              · rintro rfl; rfl
            by_cases h12 : h1 = h2
            · subst h12
              simp only [heq_iff.mpr rfl, ↓reduceIte, ← totient_sqf_eq_prod h1_sq]
              have hmu_sq : (ArithmeticFunction.moebius h1 : ℝ) ^ 2 = 1 := by
                rw [ArithmeticFunction.moebius_apply_of_squarefree h1_sq]; push_cast; simp [← pow_mul]
              have hphi_ne : (h1.totient : ℝ) ≠ 0 := by
                exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero h1_sq.ne_zero)).ne'
              field_simp [hphi_ne]
              linear_combination (A h1) ^ 2 * hmu_sq
            · simp [h12, mt heq_iff.mp h12]
      _ = (1 / (h1.totient : ℝ)) * (A h1) ^ 2 := by
            rw [Finset.sum_ite_eq Ck h1 (fun _ => (1 / (h1.totient : ℝ)) * (A h1) ^ 2), if_pos hh1]
      _ = (1 / (h1.totient : ℝ)) * ∑ i ∈ k.divisors.filter (fun e => e ≤ T / h1),
            ∑ j ∈ k.divisors.filter (fun e => e ≤ T / h1),
              (ArithmeticFunction.moebius i : ℝ) * (ArithmeticFunction.moebius j : ℝ) := by
            congr 1; dsimp only [A]; rw [sq, Finset.sum_mul_sum]
  have hPart2_bound : ∀ (T : ℕ) (S : Finset ℕ) (k : ℕ), 2 ≤ T →
      (∀ p ∈ S, p.Prime) →
      (∀ p : ℕ, p.Prime → p ≤ T → p ∈ S) →
      1 < k → Squarefree k → k ∣ (∏ p ∈ S, p) →
      (1 / ((k : ℝ) * (∑ d ∈ (Finset.Icc 1 T).filter Squarefree, 1 / (d.totient : ℝ)))) *
        ∑ d ∈ ((Finset.Icc 1 T).filter Squarefree).filter (fun d => Nat.Coprime d k),
          (1 / (d.totient : ℝ)) *
            (∑ e ∈ k.divisors.filter (fun e => e ≤ T / d), (ArithmeticFunction.moebius e : ℝ)) ^ 2 ≤
      ((4 : ℝ) ^ k.primeFactors.card / (k : ℝ)) *
        min 1 (4 * (1 + Real.log (k : ℝ)) / (∑ d ∈ (Finset.Icc 1 T).filter Squarefree, 1 / (d.totient : ℝ))) := by
    intro T S k hT hS hST hk1 hk_sq hk_dvd
    set sqfIccT := (Finset.Icc 1 T).filter Squarefree
    set HT := ∑ d ∈ sqfIccT, 1 / (d.totient : ℝ)
    have hHT_p : 0 < HT := hHT_pos T (by omega)
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hA_sq_le : ∀ d : ℕ,
        (∑ e ∈ k.divisors.filter (fun e => e ≤ T / d), (ArithmeticFunction.moebius e : ℝ)) ^ 2 ≤
        (4 : ℝ) ^ k.primeFactors.card := by
      intro d
      have habs : |∑ e ∈ k.divisors.filter (fun e => e ≤ T / d), (ArithmeticFunction.moebius e : ℝ)| ≤
          (2 : ℝ) ^ k.primeFactors.card := by
        calc |∑ e ∈ k.divisors.filter (fun e => e ≤ T / d), (ArithmeticFunction.moebius e : ℝ)|
            ≤ ∑ e ∈ k.divisors.filter (fun e => e ≤ T / d), |(ArithmeticFunction.moebius e : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ e ∈ k.divisors, (1 : ℝ) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => abs_nonneg _) |>.trans (Finset.sum_le_sum fun e _ => ?_)
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := e)
          _ = (k.divisors.card : ℝ) := by simp
          _ = (2 : ℝ) ^ k.primeFactors.card := by
              have hcard : k.divisors.card = 2 ^ k.primeFactors.card := by
                have hk_eq : k = ∏ p ∈ k.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hk_sq).symm
                rw [Nat.card_divisors hk_sq.ne_zero]
                trans ∏ p ∈ k.primeFactors, 2
                · refine Finset.prod_congr rfl fun p hp => ?_
                  have : k.factorization p = 1 :=
                    Nat.factorization_eq_one_of_squarefree hk_sq (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
                  rw [this]
                · simp
              exact_mod_cast hcard
      have hsq : (∑ e ∈ k.divisors.filter (fun e => e ≤ T / d), (ArithmeticFunction.moebius e : ℝ)) ^ 2 ≤
          ((2 : ℝ) ^ k.primeFactors.card) ^ 2 := by
        nlinarith [abs_le.mp habs, (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k.primeFactors.card)]
      calc _ ≤ ((2 : ℝ) ^ k.primeFactors.card) ^ 2 := hsq
        _ = (4 : ℝ) ^ k.primeFactors.card := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hbound1 :
        (1 / ((k : ℝ) * HT)) *
          ∑ d ∈ sqfIccT.filter (fun d => Nat.Coprime d k),
            (1 / (d.totient : ℝ)) *
              (∑ e ∈ k.divisors.filter (fun e => e ≤ T / d), (ArithmeticFunction.moebius e : ℝ)) ^ 2 ≤
        (4 : ℝ) ^ k.primeFactors.card / (k : ℝ) := by
      have hsum : ∑ d ∈ sqfIccT.filter (fun d => Nat.Coprime d k),
            (1 / (d.totient : ℝ)) *
              (∑ e ∈ k.divisors.filter (fun e => e ≤ T / d), (ArithmeticFunction.moebius e : ℝ)) ^ 2 ≤
          (4 : ℝ) ^ k.primeFactors.card * HT := by
        rw [Finset.mul_sum]
        calc ∑ d ∈ sqfIccT.filter (fun d => Nat.Coprime d k),
              (1 / (d.totient : ℝ)) *
                (∑ e ∈ k.divisors.filter (fun e => e ≤ T / d), (ArithmeticFunction.moebius e : ℝ)) ^ 2
            ≤ ∑ d ∈ sqfIccT.filter (fun d => Nat.Coprime d k), (4 : ℝ) ^ k.primeFactors.card * (1 / (d.totient : ℝ)) := by
              refine Finset.sum_le_sum fun d _ => ?_
              have hphi : 0 ≤ 1 / (d.totient : ℝ) := by positivity
              nlinarith [hA_sq_le d]
          _ ≤ ∑ d ∈ sqfIccT, (4 : ℝ) ^ k.primeFactors.card * (1 / (d.totient : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      calc (1 / ((k : ℝ) * HT)) * _ ≤ (1 / ((k : ℝ) * HT)) * ((4 : ℝ) ^ k.primeFactors.card * HT) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (4 : ℝ) ^ k.primeFactors.card / (k : ℝ) := by field_simp [hHT_p.ne', hk_pos.ne']
    have hbound2 :
        (1 / ((k : ℝ) * HT)) *
          ∑ d ∈ sqfIccT.filter (fun d => Nat.Coprime d k),
            (1 / (d.totient : ℝ)) *
              (∑ e ∈ k.divisors.filter (fun e => e ≤ T / d), (ArithmeticFunction.moebius e : ℝ)) ^ 2 ≤
        ((4 : ℝ) ^ k.primeFactors.card / (k : ℝ)) * (4 * (1 + Real.log (k : ℝ)) / HT) := by
      have hA_zero : ∀ d : ℕ, k ≤ T / d →
          ∑ e ∈ k.divisors.filter (fun e => e ≤ T / d), (ArithmeticFunction.moebius e : ℝ) = 0 := by
        intro d hd
        have hf : k.divisors.filter (fun e => e ≤ T / d) = k.divisors :=
          Finset.filter_true_of_mem fun e he => le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors he)) hd
        rw [hf]
        have hmu_sum : ∑ e ∈ k.divisors, ArithmeticFunction.moebius e = 0 := by
          have := congrArg (fun f : ArithmeticFunction ℤ => f k) ArithmeticFunction.moebius_mul_coe_zeta
          rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply, if_neg (by omega : k ≠ 1)] at this
          rw [show (∑ x ∈ k.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2) =
              ∑ e ∈ k.divisors, ArithmeticFunction.moebius e by
            rw [Nat.sum_divisorsAntidiagonal (fun i j => ArithmeticFunction.moebius i * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) j)]
            refine Finset.sum_congr rfl fun e he => by
              have hd : e ∣ k := Nat.dvd_of_mem_divisors he
              have hne : k / e ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) hd)
                (Nat.pos_of_dvd_of_pos hd (by omega))).ne'
              simp [ArithmeticFunction.zeta_apply, hne]] at this
          exact this
        exact_mod_cast hmu_sum
      have htail_sum : ∑ d ∈ sqfIccT.filter (fun d => T / d < k), 1 / (d.totient : ℝ) ≤
          4 * (1 + Real.log (k : ℝ)) := by
        have hinv_phi : ∀ d : ℕ, Squarefree d →
            1 / (d.totient : ℝ) = (1 / (d : ℝ)) * ∑ a ∈ d.divisors, 1 / (a.totient : ℝ) := by
          intro d hd
          have hd_pos : (0 : ℝ) < d := by exact_mod_cast (Nat.pos_of_ne_zero hd.ne_zero)
          have hphi_pos : (0 : ℝ) < d.totient := by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd.ne_zero))
          have hprod : ∑ a ∈ d.divisors, 1 / (a.totient : ℝ) = ∏ p ∈ d.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
            rw [Finset.prod_one_add]
            symm
            refine Finset.sum_bij (fun A _ => ∏ p ∈ A, p) ?_ ?_ ?_ ?_
            · intro A hA
              rw [Nat.mem_divisors]
              refine ⟨?_, hd.ne_zero⟩
              rw [← Nat.prod_primeFactors_of_squarefree hd]
              exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hA)
            · intro A1 hA1 A2 hA2 heq
              have h1 := (sqf_prod_of_prime_finset (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hA1 hp))).2
              have h2 := (sqf_prod_of_prime_finset (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hA2 hp))).2
              rw [← h1, ← h2, heq]
            · intro a ha
              have ha_d := Nat.dvd_of_mem_divisors ha
              have ha_sq := hd.squarefree_of_dvd ha_d
              refine ⟨a.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono ha_d hd.ne_zero),
                Nat.prod_primeFactors_of_squarefree ha_sq⟩
            · intro A hA
              have hAp : ∀ p ∈ A, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hA hp)
              obtain ⟨hsq, hpf⟩ := sqf_prod_of_prime_finset hAp
              rw [totient_sqf_eq_prod hsq, hpf]
              simp [one_div, Finset.prod_inv_distrib]
          rw [hprod]
          have hprod_eq : ∏ p ∈ d.primeFactors, (1 + 1 / ((p : ℝ) - 1)) = (d : ℝ) / (d.totient : ℝ) := by
            rw [totient_sqf_eq_prod hd]
            conv_rhs => arg 1; rw [← Nat.prod_primeFactors_of_squarefree hd]
            push_cast
            rw [← Finset.prod_div_distrib]
            refine Finset.prod_congr rfl fun p hp => ?_
            have hp_gt : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
            field_simp [(by linarith : (p : ℝ) - 1 ≠ 0)]; ring
          rw [hprod_eq]; field_simp [hd_pos.ne', hphi_pos.ne']
        calc ∑ d ∈ sqfIccT.filter (fun d => T / d < k), 1 / (d.totient : ℝ)
            = ∑ d ∈ sqfIccT.filter (fun d => T / d < k),
                ∑ a ∈ d.divisors, (1 / ((a : ℝ) * (a.totient : ℝ))) * (1 / ((d / a : ℕ) : ℝ)) := by
              refine Finset.sum_congr rfl fun d hd => ?_
              have hd_sq := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2
              rw [hinv_phi d hd_sq, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a ha => ?_
              have had := Nat.dvd_of_mem_divisors ha
              have hd_eq : (d : ℝ) = (a : ℝ) * ((d / a : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' had).symm
              rw [hd_eq]; ring
          _ ≤ ∑ a ∈ sqfIccT, (1 / ((a : ℝ) * (a.totient : ℝ))) *
                ∑ b ∈ (Finset.Icc 1 (T / a)).filter (fun b => (T / a) / k < b), (1 / (b : ℝ)) := by
              simp_rw [Finset.mul_sum]
              rw [show (∑ d ∈ sqfIccT.filter (fun d => T / d < k),
                    ∑ a ∈ d.divisors, (1 / ((a : ℝ) * (a.totient : ℝ))) * (1 / ((d / a : ℕ) : ℝ))) =
                  ∑ x ∈ (sqfIccT.filter (fun d => T / d < k)).sigma (fun d => d.divisors),
                    (1 / ((x.2 : ℝ) * (x.2.totient : ℝ))) * (1 / ((x.1 / x.2 : ℕ) : ℝ)) from
                Finset.sum_sigma' (sqfIccT.filter (fun d => T / d < k)) (fun d => d.divisors)
                  (fun d a => (1 / ((a : ℝ) * (a.totient : ℝ))) * (1 / ((d / a : ℕ) : ℝ)))]
              rw [show (∑ a ∈ sqfIccT,
                    ∑ b ∈ (Finset.Icc 1 (T / a)).filter (fun b => (T / a) / k < b),
                      (1 / ((a : ℝ) * (a.totient : ℝ))) * (1 / (b : ℝ))) =
                  ∑ y ∈ sqfIccT.sigma (fun a => (Finset.Icc 1 (T / a)).filter (fun b => (T / a) / k < b)),
                    (1 / ((y.1 : ℝ) * (y.1.totient : ℝ))) * (1 / (y.2 : ℝ)) from
                Finset.sum_sigma' sqfIccT (fun a => (Finset.Icc 1 (T / a)).filter (fun b => (T / a) / k < b))
                  (fun a b => (1 / ((a : ℝ) * (a.totient : ℝ))) * (1 / (b : ℝ)))]
              let f : (Σ _d : ℕ, ℕ) → (Σ _a : ℕ, ℕ) := fun x => ⟨x.2, x.1 / x.2⟩
              have himg_sub : ((sqfIccT.filter (fun d => T / d < k)).sigma (fun d => d.divisors)).image f ⊆
                  sqfIccT.sigma (fun a => (Finset.Icc 1 (T / a)).filter (fun b => (T / a) / k < b)) := by
                intro y hy
                rcases Finset.mem_image.mp hy with ⟨⟨d, a⟩, hx, rfl⟩
                rw [Finset.mem_sigma] at hx
                rcases hx with ⟨hd_mem, ha_mem⟩
                dsimp only [sqfIccT] at hd_mem
                simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hd_mem ha_mem
                have ha_d := ha_mem.1
                have hd_pos : 0 < d := hd_mem.1.1.1
                have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha_d hd_pos
                have hba_eq : a * (d / a) = d := Nat.mul_div_cancel' ha_d
                refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, le_trans (Nat.le_of_dvd hd_pos ha_d) hd_mem.1.1.2⟩,
                  hd_mem.1.2.squarefree_of_dvd ha_d⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd_pos ha_d) ha_pos, ?_⟩, ?_⟩⟩
                · rw [Nat.le_div_iff_mul_le ha_pos, mul_comm, hba_eq]; exact hd_mem.1.1.2
                · rw [Nat.div_div_eq_div_mul]
                  by_contra hle
                  have hle' : d / a ≤ T / (a * k) := not_lt.mp hle
                  have hmul := Nat.mul_le_mul_left a hle'
                  have hmul2 : a * (T / (a * k)) ≤ T / k := by
                    rw [Nat.le_div_iff_mul_le (by omega : 0 < k)]
                    calc a * (T / (a * k)) * k = (T / (a * k)) * (a * k) := by ring
                      _ ≤ T := Nat.div_mul_le_self T (a * k)
                  have hdk : d ≤ T / k := by linarith
                  have hTd : k ≤ T / d := by
                    rw [Nat.le_div_iff_mul_le hd_pos, mul_comm]
                    exact (Nat.mul_le_mul_right k hdk).trans (Nat.div_mul_le_self T k)
                  omega
              have hsum_img :
                  ∑ x ∈ (sqfIccT.filter (fun d => T / d < k)).sigma (fun d => d.divisors),
                    (1 / ((x.2 : ℝ) * (x.2.totient : ℝ))) * (1 / ((x.1 / x.2 : ℕ) : ℝ)) =
                  ∑ y ∈ ((sqfIccT.filter (fun d => T / d < k)).sigma (fun d => d.divisors)).image f,
                    (1 / ((y.1 : ℝ) * (y.1.totient : ℝ))) * (1 / (y.2 : ℝ)) := by
                rw [Finset.sum_image]
                rintro ⟨d1, a1⟩ hx1 ⟨d2, a2⟩ hx2 heq
                have ha : a1 = a2 := congrArg Sigma.fst heq
                have hb : d1 / a1 = d2 / a2 := eq_of_heq (Sigma.mk.inj heq).2
                have hx1' := Finset.mem_coe.mp hx1
                have hx2' := Finset.mem_coe.mp hx2
                rw [Finset.mem_sigma] at hx1' hx2'
                have h1a : a1 ∣ d1 := Nat.dvd_of_mem_divisors hx1'.2
                have h2a : a2 ∣ d2 := Nat.dvd_of_mem_divisors hx2'.2
                have hd : d1 = d2 := by
                  calc d1 = a1 * (d1 / a1) := (Nat.mul_div_cancel' h1a).symm
                    _ = a2 * (d2 / a2) := by rw [hb, ha]
                    _ = d2 := Nat.mul_div_cancel' h2a
                exact Sigma.ext hd (heq_of_eq ha)
              rw [hsum_img]
              exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => by positivity)
          _ ≤ ∑ a ∈ sqfIccT, (1 / ((a : ℝ) * (a.totient : ℝ))) * (1 + Real.log (k : ℝ)) := by
              refine Finset.sum_le_sum fun a _ =>
                mul_le_mul_of_nonneg_left (sum_inv_tail_le (by omega : 1 ≤ k)) (by positivity)
          _ = (∑ a ∈ sqfIccT, 1 / ((a : ℝ) * (a.totient : ℝ))) * (1 + Real.log (k : ℝ)) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ 4 * (1 + Real.log (k : ℝ)) := by
              have hlog_nn : 0 ≤ 1 + Real.log (k : ℝ) :=
                by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k) : (1 : ℝ) ≤ (k : ℝ))]
              exact mul_le_mul_of_nonneg_right (sum_sqf_inv_mul_totient_le T) hlog_nn
      have hsum : ∑ d ∈ sqfIccT.filter (fun d => Nat.Coprime d k),
            (1 / (d.totient : ℝ)) *
              (∑ e ∈ k.divisors.filter (fun e => e ≤ T / d), (ArithmeticFunction.moebius e : ℝ)) ^ 2 ≤
          (4 : ℝ) ^ k.primeFactors.card * (4 * (1 + Real.log (k : ℝ))) := by
        calc ∑ d ∈ sqfIccT.filter (fun d => Nat.Coprime d k),
              (1 / (d.totient : ℝ)) *
                (∑ e ∈ k.divisors.filter (fun e => e ≤ T / d), (ArithmeticFunction.moebius e : ℝ)) ^ 2
            ≤ ∑ d ∈ sqfIccT.filter (fun d => T / d < k),
              (1 / (d.totient : ℝ)) *
                (∑ e ∈ k.divisors.filter (fun e => e ≤ T / d), (ArithmeticFunction.moebius e : ℝ)) ^ 2 := by
              rw [show (∑ d ∈ sqfIccT.filter (fun d => Nat.Coprime d k),
                    (1 / (d.totient : ℝ)) *
                      (∑ e ∈ k.divisors.filter (fun e => e ≤ T / d), (ArithmeticFunction.moebius e : ℝ)) ^ 2) =
                  ∑ d ∈ (sqfIccT.filter (fun d => Nat.Coprime d k)).filter (fun d => T / d < k),
                    (1 / (d.totient : ℝ)) *
                      (∑ e ∈ k.divisors.filter (fun e => e ≤ T / d), (ArithmeticFunction.moebius e : ℝ)) ^ 2 by
                symm
                refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnd => ?_
                have hge : k ≤ T / d := not_lt.mp fun hlt => hnd (Finset.mem_filter.mpr ⟨hd, hlt⟩)
                simp [hA_zero d hge]]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
              intro d hd
              simp only [Finset.mem_filter] at hd ⊢
              exact ⟨hd.1.1, hd.2⟩
          _ ≤ ∑ d ∈ sqfIccT.filter (fun d => T / d < k), (4 : ℝ) ^ k.primeFactors.card * (1 / (d.totient : ℝ)) := by
              refine Finset.sum_le_sum fun d _ => by nlinarith [hA_sq_le d, (show 0 ≤ 1 / (d.totient : ℝ) by positivity)]
          _ = (4 : ℝ) ^ k.primeFactors.card * ∑ d ∈ sqfIccT.filter (fun d => T / d < k), 1 / (d.totient : ℝ) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (4 : ℝ) ^ k.primeFactors.card * (4 * (1 + Real.log (k : ℝ))) :=
              mul_le_mul_of_nonneg_left htail_sum (by positivity)
      calc (1 / ((k : ℝ) * HT)) * _
          ≤ (1 / ((k : ℝ) * HT)) * ((4 : ℝ) ^ k.primeFactors.card * (4 * (1 + Real.log (k : ℝ)))) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = ((4 : ℝ) ^ k.primeFactors.card / (k : ℝ)) * (4 * (1 + Real.log (k : ℝ)) / HT) := by ring
    rw [mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ k.primeFactors.card / (k : ℝ)), mul_one]
    exact le_min hbound1 hbound2
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1
    intro T m hT hm hno
    set sqfIccT := (Finset.Icc 1 T).filter Squarefree
    set HT := ∑ d ∈ sqfIccT, 1 / (d.totient : ℝ)
    have hHT_p : 0 < HT := hHT_pos T (by omega)
    have hKT : ∑ d ∈ sqfIccT, (ArithmeticFunction.moebius d : ℝ) *
        (∑ e ∈ d.divisors.filter (fun e => e ∣ m),
          (e : ℝ) * (ArithmeticFunction.moebius (d / e) : ℝ)) / (d.totient : ℝ) = HT := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_f := Finset.mem_filter.mp hd
      have hd_le : d ≤ T := (Finset.mem_Icc.mp hd_f.1).2
      have hd_pos : 0 < d := (Finset.mem_Icc.mp hd_f.1).1
      rw [mu_ram_div_totient_sqf hd_f.2 m, totient_sqf_eq_prod hd_f.2]
      rw [one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hp_le : p ≤ T := le_trans (Nat.le_of_dvd hd_pos (Nat.dvd_of_mem_primeFactors hp)) hd_le
      simp [hno p hpp hp_le]
    refine ⟨hKT, ?_⟩
    rw [hKT]; field_simp [hHT_p.ne']
  · -- Part 2
    intro T S k hT hS hST hk1 hk_sq hk_dvd
    have heq := hPart2_eq T S k hT hS hST hk_sq hk_dvd
    exact ⟨heq, heq.trans_le (hPart2_bound T S k hT hS hST hk1 hk_sq hk_dvd)⟩
  · -- Part 3
    intro T S N D C f0 f1 hT hN hD hC hS hST hf0 hf1
    set sqfIccT := (Finset.Icc 1 T).filter Squarefree
    set HT := ∑ d ∈ sqfIccT, 1 / (d.totient : ℝ)
    set M := ∏ p ∈ S, p
    have hHT_p : 0 < HT := hHT_pos T (by omega)
    let g : ℕ → ℝ := fun p => f1 p - f0 p
    let UT : ℕ → ℝ := fun m =>
      (∑ d ∈ sqfIccT, (ArithmeticFunction.moebius d : ℝ) *
        (∑ e ∈ d.divisors.filter (fun e => e ∣ m),
          (e : ℝ) * (ArithmeticFunction.moebius (d / e) : ℝ)) / (d.totient : ℝ)) ^ 2 / HT
    have hUT_nn : ∀ m, 0 ≤ UT m := fun m => div_nonneg (sq_nonneg _) hHT_p.le
    let Pstar : ℕ → ℝ := fun k => (1 / (M : ℝ)) * ∑ m ∈ (Finset.range M).filter (fun m => k ∣ m), UT m
    have hPstar_one : Pstar 1 = 1 := by
      have h1 := hPart2_eq T S 1 hT hS hST squarefree_one (one_dvd M)
      simp only [one_dvd, Finset.filter_true_of_mem (fun _ _ => trivial), Nat.coprime_one_right_eq_true,
        Nat.divisors_one, Nat.cast_one, one_mul, Finset.sum_singleton] at h1
      have hsum : ∀ d ∈ sqfIccT, (∑ e ∈ ({1} : Finset ℕ).filter (fun e => e ≤ T / d),
          (ArithmeticFunction.moebius e : ℝ)) ^ 2 = 1 := by
        intro d hd
        have hd_pos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        have hd_le : d ≤ T := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
        have h1_le : 1 ≤ T / d := Nat.div_pos hd_le hd_pos
        have hf : ({1} : Finset ℕ).filter (fun e => e ≤ T / d) = {1} :=
          Finset.filter_true_of_mem fun e he => by simp at he; subst he; exact h1_le
        rw [hf, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one]
        norm_num
      have h1' : Pstar 1 = (1 / HT) * ∑ d ∈ sqfIccT, (1 / (d.totient : ℝ)) * 1 := by
        have hP1 : Pstar 1 = (1 / HT) * ∑ d ∈ sqfIccT,
            (1 / (d.totient : ℝ)) * (∑ e ∈ ({1} : Finset ℕ).filter (fun e => e ≤ T / d),
              (ArithmeticFunction.moebius e : ℝ)) ^ 2 := by
          dsimp only [Pstar, UT, HT, M, sqfIccT]
          simpa [one_dvd, Finset.filter_true_of_mem (fun _ _ => trivial)] using h1
        rw [hP1]
        congr 1
        exact Finset.sum_congr rfl fun d hd => by rw [hsum d hd]
      rw [h1']
      simp only [mul_one]
      have hHT_eq : ∑ x ∈ sqfIccT, 1 / (x.totient : ℝ) = HT := rfl
      rw [hHT_eq]
      field_simp [hHT_p.ne']
    have hF_exp : ∀ m, (∏ p ∈ S, if p ∣ m then f1 p else f0 p) =
        ∑ A ∈ S.powerset, (∏ p ∈ S \ A, f0 p) * (∏ p ∈ A, g p) *
          (if (∏ p ∈ A, p) ∣ m then 1 else 0) := by
      intro m
      have hstep : ∀ p, (if p ∣ m then f1 p else f0 p) = (if p ∣ m then g p else 0) + f0 p := by
        intro p; by_cases h : p ∣ m <;> simp [h, g]
      simp_rw [hstep]
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun A hA => ?_
      have hAp : ∀ p ∈ A, p.Prime := fun p hp => hS p (Finset.mem_powerset.mp hA hp)
      have hdvd_iff : ∀ B : Finset ℕ, (∀ p ∈ B, p.Prime) → ((∏ p ∈ B, p) ∣ m ↔ ∀ p ∈ B, p ∣ m) := by
        intro B hBp
        constructor
        · intro h p hp; exact dvd_trans (Finset.dvd_prod_of_mem _ hp) h
        · intro h
          induction B using Finset.induction_on with
          | empty => simp
          | insert p s hps ih =>
            have hp : p.Prime := hBp p (Finset.mem_insert_self p s)
            have hs : ∀ q ∈ s, q.Prime := fun q hq => hBp q (Finset.mem_insert_of_mem hq)
            have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
              Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp (hs q hq)).mpr (fun heq => hps (heq ▸ hq))
            rw [Finset.prod_insert hps]
            exact hcop.mul_dvd_of_dvd_of_dvd (h p (Finset.mem_insert_self p s))
              (ih hs fun q hq => h q (Finset.mem_insert_of_mem hq))
      by_cases hall : ∀ p ∈ A, p ∣ m
      · rw [if_pos ((hdvd_iff A hAp).mpr hall), mul_one, mul_comm (∏ p ∈ S \ A, f0 p)]
        congr 1
        exact Finset.prod_congr rfl fun p hp => by simp [hall p hp]
      · push Not at hall
        obtain ⟨q, hqA, hnq⟩ := hall
        rw [if_neg (mt (hdvd_iff A hAp).mp (by push Not; exact ⟨q, hqA, hnq⟩)), mul_zero]
        have : ∏ p ∈ A, (if p ∣ m then g p else 0) = 0 :=
          Finset.prod_eq_zero hqA (by simp [hnq])
        rw [this, zero_mul]
    have hswap : (1 / (M : ℝ)) * (∑ m ∈ Finset.range M, UT m * (∏ p ∈ S, if p ∣ m then f1 p else f0 p)) =
        ∑ A ∈ S.powerset, (∏ p ∈ S \ A, f0 p) * (∏ p ∈ A, g p) * Pstar (∏ p ∈ A, p) := by
      simp_rw [hF_exp, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      dsimp only [Pstar]
      rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by
        by_cases h : (∏ p ∈ A, p) ∣ m <;> simp [h] <;> ring
    rw [hswap]
    have hsub_empty : (∑ A ∈ S.powerset, (∏ p ∈ S \ A, f0 p) * (∏ p ∈ A, g p) * Pstar (∏ p ∈ A, p)) -
        ∏ p ∈ S, f0 p =
        ∑ A ∈ S.powerset.erase ∅, (∏ p ∈ S \ A, f0 p) * (∏ p ∈ A, g p) * Pstar (∏ p ∈ A, p) := by
      rw [← Finset.add_sum_erase S.powerset _ (Finset.empty_mem_powerset S)]
      simp [hPstar_one]
    rw [hsub_empty]
    let a : ℕ → ℝ := fun p => if p ∣ D then 1 + C / (p : ℝ) else 1 + C / (p : ℝ) ^ 2
    let b : ℕ → ℝ := fun p => 4 * (if p ∣ N then C else C / (p : ℝ)) / (p : ℝ)
    let w : ℕ → ℝ := fun p => Real.log (p : ℝ)
    have hstep1 : |∑ A ∈ S.powerset.erase ∅, (∏ p ∈ S \ A, f0 p) * (∏ p ∈ A, g p) * Pstar (∏ p ∈ A, p)| ≤
        (4 / HT) * ∑ A ∈ S.powerset,
          (∏ p ∈ S \ A, a p) * (∏ p ∈ A, b p) * (1 + ∑ p ∈ A, w p) := by
      calc |∑ A ∈ S.powerset.erase ∅, (∏ p ∈ S \ A, f0 p) * (∏ p ∈ A, g p) * Pstar (∏ p ∈ A, p)|
          ≤ ∑ A ∈ S.powerset.erase ∅,
              |(∏ p ∈ S \ A, f0 p) * (∏ p ∈ A, g p) * Pstar (∏ p ∈ A, p)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ A ∈ S.powerset.erase ∅,
              (4 / HT) * ((∏ p ∈ S \ A, a p) * (∏ p ∈ A, b p) * (1 + ∑ p ∈ A, w p)) := by
            refine Finset.sum_le_sum fun A hA => ?_
            have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hA)
            have hAsub : A ⊆ S := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hA)
            have hAp : ∀ p ∈ A, p.Prime := fun p hp => hS p (hAsub hp)
            obtain ⟨hsq_k, hpf_k⟩ := sqf_prod_of_prime_finset hAp
            set k := ∏ p ∈ A, p
            have hk1 : 1 < k := by
              obtain ⟨p, hp⟩ := hAne
              exact lt_of_lt_of_le (hAp p hp).one_lt (Nat.le_of_dvd (Finset.prod_pos fun q hq => (hAp q hq).pos)
                (Finset.dvd_prod_of_mem _ hp))
            have hk_dvd : k ∣ M := Finset.prod_dvd_prod_of_subset _ _ _ hAsub
            have hPk_nn : 0 ≤ Pstar k := mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => hUT_nn m)
            have hPk_le : Pstar k ≤ ((4 : ℝ) ^ A.card / (k : ℝ)) * (4 * (1 + ∑ p ∈ A, w p) / HT) := by
              have h2 := hPart2_bound T S k hT hS hST hk1 hsq_k hk_dvd
              have heq := hPart2_eq T S k hT hS hST hsq_k hk_dvd
              have hmin := (heq.trans_le h2).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
              rw [hpf_k] at hmin
              have hlog_k : Real.log (k : ℝ) = ∑ p ∈ A, w p := by
                dsimp only [k, w]
                rw [Nat.cast_prod, Real.log_prod]
                intro p hp; exact_mod_cast (hAp p hp).ne_zero
              rwa [hlog_k] at hmin
            rw [abs_mul, abs_mul, abs_of_nonneg hPk_nn, Finset.abs_prod, Finset.abs_prod]
            have hprod_le_gen : ∀ (B : Finset ℕ) (u v : ℕ → ℝ),
                (∀ p ∈ B, 0 ≤ u p) → (∀ p ∈ B, u p ≤ v p) → ∏ p ∈ B, u p ≤ ∏ p ∈ B, v p := by
              intro B u v hu huv
              induction B using Finset.induction_on with
              | empty => simp
              | insert q s hqs ih =>
                rw [Finset.prod_insert hqs, Finset.prod_insert hqs]
                have h1 := hu q (Finset.mem_insert_self q s)
                have h2 := huv q (Finset.mem_insert_self q s)
                exact mul_le_mul h2 (ih (fun p hp => hu p (Finset.mem_insert_of_mem hp))
                  (fun p hp => huv p (Finset.mem_insert_of_mem hp)))
                  (Finset.prod_nonneg fun p hp => hu p (Finset.mem_insert_of_mem hp)) (h1.trans h2)
            have hf0_le : ∏ p ∈ S \ A, |f0 p| ≤ ∏ p ∈ S \ A, a p :=
              hprod_le_gen (S \ A) (fun p => |f0 p|) a (fun _ _ => abs_nonneg _)
                fun p hp => hf0 p (Finset.mem_sdiff.mp hp).1
            have hg_le : (∏ p ∈ A, |g p|) * ((4 : ℝ) ^ A.card / (k : ℝ)) ≤ ∏ p ∈ A, b p := by
              have hk_cast : (k : ℝ) = ∏ p ∈ A, (p : ℝ) := by dsimp only [k]; push_cast; rfl
              rw [hk_cast, ← Finset.prod_const, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
              exact hprod_le_gen A (fun p => |g p| * (4 / (p : ℝ))) b (fun _ _ => by positivity)
                fun p hp => by
                  have h := hf1 p (hAsub hp)
                  dsimp only [g, b]
                  calc |f1 p - f0 p| * (4 / (p : ℝ))
                      ≤ (if p ∣ N then C else C / (p : ℝ)) * (4 / (p : ℝ)) :=
                        mul_le_mul_of_nonneg_right h (by positivity)
                    _ = 4 * (if p ∣ N then C else C / (p : ℝ)) / (p : ℝ) := by ring
            have h1_nn : 0 ≤ 4 * (1 + ∑ p ∈ A, w p) / HT := by
              apply div_nonneg _ hHT_p.le
              have : 0 ≤ ∑ p ∈ A, w p := Finset.sum_nonneg fun p hp =>
                Real.log_nonneg (by exact_mod_cast (hAp p hp).one_lt.le)
              linarith
            calc (∏ p ∈ S \ A, |f0 p|) * (∏ p ∈ A, |g p|) * Pstar k
                ≤ (∏ p ∈ S \ A, |f0 p|) * (∏ p ∈ A, |g p|) *
                    (((4 : ℝ) ^ A.card / (k : ℝ)) * (4 * (1 + ∑ p ∈ A, w p) / HT)) :=
                  mul_le_mul_of_nonneg_left hPk_le (by positivity)
              _ = (∏ p ∈ S \ A, |f0 p|) * ((∏ p ∈ A, |g p|) * ((4 : ℝ) ^ A.card / (k : ℝ))) *
                    (4 * (1 + ∑ p ∈ A, w p) / HT) := by ring
              _ ≤ (∏ p ∈ S \ A, a p) * (∏ p ∈ A, b p) * (4 * (1 + ∑ p ∈ A, w p) / HT) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul hf0_le hg_le (by positivity) (Finset.prod_nonneg fun p hp => by
                      dsimp only [a]; split_ifs <;> positivity)) h1_nn
              _ = (4 / HT) * ((∏ p ∈ S \ A, a p) * (∏ p ∈ A, b p) * (1 + ∑ p ∈ A, w p)) := by ring
        _ ≤ ∑ A ∈ S.powerset,
              (4 / HT) * ((∏ p ∈ S \ A, a p) * (∏ p ∈ A, b p) * (1 + ∑ p ∈ A, w p)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun A hA _ => by
              refine mul_nonneg (by positivity) (mul_nonneg (mul_nonneg
                (Finset.prod_nonneg fun p _ => by dsimp only [a]; split_ifs <;> positivity)
                (Finset.prod_nonneg fun p _ => by dsimp only [b]; split_ifs <;> positivity))
                (add_nonneg zero_le_one (Finset.sum_nonneg fun p hp =>
                  Real.log_nonneg (by exact_mod_cast (hS p (Finset.mem_powerset.mp hA hp)).one_lt.le))))
        _ = (4 / HT) * ∑ A ∈ S.powerset,
              (∏ p ∈ S \ A, a p) * (∏ p ∈ A, b p) * (1 + ∑ p ∈ A, w p) :=
            (Finset.mul_sum _ _ _).symm
    have hstep2 : ∑ A ∈ S.powerset, (∏ p ∈ S \ A, a p) * (∏ p ∈ A, b p) * (1 + ∑ p ∈ A, w p) ≤
        (∏ p ∈ S, (a p + b p)) * (1 + ∑ p ∈ S, w p * b p) :=
      subset_sum_weight a b w
        (fun p _ => by
          dsimp only [a]
          have h1 : 0 ≤ C / (p : ℝ) := by positivity
          have h2 : 0 ≤ C / (p : ℝ) ^ 2 := by positivity
          by_cases hD_p : p ∣ D <;> simp [hD_p] <;> linarith)
        (fun p _ => by dsimp only [b]; split_ifs <;> positivity)
        (fun p hp => Real.log_nonneg (by exact_mod_cast (hS p hp).one_lt.le))
    have hprod_bound : ∏ p ∈ S, (a p + b p) ≤
        (∏ p ∈ S.filter (fun p => p ∣ D), (1 + C / (p : ℝ))) *
        (∏ p ∈ S.filter (fun p => p ∣ N), (1 + 4 * C / (p : ℝ))) *
        (∏ p ∈ S, (1 + 5 * C / (p : ℝ) ^ 2)) := by
      have h1 : ∏ p ∈ S.filter (fun p => p ∣ D), (1 + C / (p : ℝ)) =
          ∏ p ∈ S, if p ∣ D then 1 + C / (p : ℝ) else 1 := Finset.prod_filter _ _
      have h2 : ∏ p ∈ S.filter (fun p => p ∣ N), (1 + 4 * C / (p : ℝ)) =
          ∏ p ∈ S, if p ∣ N then 1 + 4 * C / (p : ℝ) else 1 := Finset.prod_filter _ _
      rw [h1, h2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      have hprod_le_gen : ∀ (B : Finset ℕ) (u v : ℕ → ℝ),
          (∀ p ∈ B, 0 ≤ u p) → (∀ p ∈ B, u p ≤ v p) → ∏ p ∈ B, u p ≤ ∏ p ∈ B, v p := by
        intro B u v hu huv
        induction B using Finset.induction_on with
        | empty => simp
        | insert q s hqs ih =>
          rw [Finset.prod_insert hqs, Finset.prod_insert hqs]
          have h1 := hu q (Finset.mem_insert_self q s)
          have h2 := huv q (Finset.mem_insert_self q s)
          exact mul_le_mul h2 (ih (fun p hp => hu p (Finset.mem_insert_of_mem hp))
            (fun p hp => huv p (Finset.mem_insert_of_mem hp)))
            (Finset.prod_nonneg fun p hp => hu p (Finset.mem_insert_of_mem hp)) (h1.trans h2)
      refine hprod_le_gen S (fun p => a p + b p) _ (fun p _ => by
        dsimp only [a, b]; split_ifs <;> positivity) fun p hp => ?_
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (hS p hp).pos
      have hpi : 0 ≤ (p : ℝ)⁻¹ := by positivity
      dsimp only [a, b]
      by_cases hD_p : p ∣ D <;> by_cases hN_p : p ∣ N <;> simp [hD_p, hN_p] <;> ring_nf
      · linarith [mul_nonneg hC (pow_nonneg hpi 2), mul_nonneg (sq_nonneg C) (pow_nonneg hpi 2),
          mul_nonneg (sq_nonneg C) (pow_nonneg hpi 3), mul_nonneg (pow_nonneg hC 3) (pow_nonneg hpi 4)]
      · linarith [mul_nonneg hC (pow_nonneg hpi 2), mul_nonneg (sq_nonneg C) (pow_nonneg hpi 3)]
      · linarith [mul_nonneg hC (pow_nonneg hpi 2), mul_nonneg (sq_nonneg C) (pow_nonneg hpi 3)]
      · exact le_rfl
    have hlog_bound : 1 + ∑ p ∈ S, w p * b p ≤
        1 + 4 * C + 4 * C * ∑ p ∈ S.filter (fun p => p ∣ N), Real.log (p : ℝ) / (p : ℝ) := by
      have hsplit : ∑ p ∈ S, w p * b p =
          (∑ p ∈ S.filter (fun p => p ∣ N), w p * b p) +
          (∑ p ∈ S.filter (fun p => ¬ p ∣ N), w p * b p) :=
        (Finset.sum_filter_add_sum_filter_not S (fun p => p ∣ N) _).symm
      have hN_sum : ∑ p ∈ S.filter (fun p => p ∣ N), w p * b p =
          4 * C * ∑ p ∈ S.filter (fun p => p ∣ N), Real.log (p : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        have h := (Finset.mem_filter.mp hp).2
        dsimp only [w, b]; simp [h]; ring
      have hnotN_sum : ∑ p ∈ S.filter (fun p => ¬ p ∣ N), w p * b p ≤ 4 * C := by
        have hrew : ∑ p ∈ S.filter (fun p => ¬ p ∣ N), w p * b p =
            4 * C * ∑ p ∈ S.filter (fun p => ¬ p ∣ N), Real.log (p : ℝ) / (p : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hp => ?_
          have h := (Finset.mem_filter.mp hp).2
          dsimp only [w, b]; simp [h]; ring
        rw [hrew]
        have hle := sum_primes_log_div_sq_le_one (S.filter (fun p => ¬ p ∣ N))
          (fun p hp => hS p (Finset.mem_filter.mp hp).1)
        nlinarith
      linarith
    have hlog_nn : 0 ≤ 1 + ∑ p ∈ S, w p * b p :=
      by linarith [Finset.sum_nonneg (s := S) (f := fun p => w p * b p) fun p hp =>
        mul_nonneg (Real.log_nonneg (by exact_mod_cast (hS p hp).one_lt.le))
          (by dsimp only [b]; split_ifs <;> positivity)]
    have hprod_nn : 0 ≤ (∏ p ∈ S.filter (fun p => p ∣ D), (1 + C / (p : ℝ))) *
        (∏ p ∈ S.filter (fun p => p ∣ N), (1 + 4 * C / (p : ℝ))) *
        (∏ p ∈ S, (1 + 5 * C / (p : ℝ) ^ 2)) :=
      mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
        (Finset.prod_nonneg fun _ _ => by positivity))
        (Finset.prod_nonneg fun _ _ => by positivity)
    calc |∑ A ∈ S.powerset.erase ∅, (∏ p ∈ S \ A, f0 p) * (∏ p ∈ A, g p) * Pstar (∏ p ∈ A, p)|
        ≤ (4 / HT) * ((∏ p ∈ S, (a p + b p)) * (1 + ∑ p ∈ S, w p * b p)) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
      _ ≤ (4 / HT) * (((∏ p ∈ S.filter (fun p => p ∣ D), (1 + C / (p : ℝ))) *
            (∏ p ∈ S.filter (fun p => p ∣ N), (1 + 4 * C / (p : ℝ))) *
            (∏ p ∈ S, (1 + 5 * C / (p : ℝ) ^ 2))) *
            (1 + 4 * C + 4 * C * ∑ p ∈ S.filter (fun p => p ∣ N), Real.log (p : ℝ) / (p : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hprod_bound hlog_bound hlog_nn hprod_nn) (by positivity)
      _ = _ := by ring
