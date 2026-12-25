import Mathlib

open scoped BigOperators

private lemma exists_sq_mul_squarefree_aux (s : ℕ) (hs : 1 ≤ s) :
    ∃ m r : ℕ, 1 ≤ m ∧ Squarefree r ∧ s = m ^ 2 * r := by
  induction s using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hsq : Squarefree n
    · exact ⟨1, n, le_rfl, hsq, by ring⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hsq
      push Not at hsq
      rcases hsq with ⟨p, hp, hpdvd⟩
      have hp2 : p ^ 2 ∣ n := by simpa [sq] using hpdvd
      rcases hp2 with ⟨k, rfl⟩
      have hk_pos : 1 ≤ k := by
        by_contra h
        push Not at h
        interval_cases k
        omega
      have hk_lt : k < p ^ 2 * k := by
        have hp_ge : 2 ≤ p := hp.two_le
        have hp2_ge : 4 ≤ p ^ 2 := by nlinarith
        nlinarith
      rcases ih k hk_lt hk_pos with ⟨m, r, hm, hr, hkr⟩
      exact ⟨p * m, r, by nlinarith [hp.two_le], hr, by rw [hkr]; ring⟩

private lemma sq_dvd_sq_mul_squarefree_iff {d m r : ℕ} (hm : 1 ≤ m) (hr : Squarefree r) :
    d ^ 2 ∣ m ^ 2 * r ↔ d ∣ m := by
  constructor
  · intro hd
    have hcop : Nat.Coprime (d ^ 2) r → d ^ 2 ∣ m ^ 2 := fun hc => hc.dvd_of_dvd_mul_right hd
    by_cases hd0 : d = 0
    · subst hd0
      have : m ^ 2 * r = 0 := zero_dvd_iff.mp hd
      have hr0 : r = 0 := by nlinarith
      subst hr0
      exact absurd hr (by simp)
    · rw [Nat.dvd_iff_prime_pow_dvd_dvd]
      intro p k hp hpk
      have hpk2 : p ^ (2 * k) ∣ m ^ 2 * r := by
        have : p ^ (2 * k) = (p ^ k) ^ 2 := by rw [← pow_mul]; ring_nf
        rw [this]
        exact (pow_dvd_pow_of_dvd hpk 2).trans hd
      have hr_val : ¬ p ^ 2 ∣ r := by
        have := Nat.squarefree_iff_prime_squarefree.mp hr p hp
        simpa [sq] using this
      have hm0 : m ≠ 0 := by omega
      have hr0 : r ≠ 0 := hr.ne_zero
      have hfac := (Nat.Prime.pow_dvd_iff_le_factorization hp (by positivity : m ^ 2 * r ≠ 0)).mp hpk2
      rw [Nat.factorization_mul (by positivity) hr0, Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
      have hrf : r.factorization p ≤ 1 := by
        by_contra h
        push Not at h
        exact hr_val ((Nat.Prime.pow_dvd_iff_le_factorization hp hr0).mpr h)
      have hkm : k ≤ m.factorization p := by omega
      exact (Nat.Prime.pow_dvd_iff_le_factorization hp hm0).mpr hkm
  · intro hdm
    exact (pow_dvd_pow_of_dvd hdm 2).trans (dvd_mul_right _ _)

private lemma sum_moebius_sq_dvd (s : ℕ) (hs : 1 ≤ s) :
    ∑ d ∈ (Finset.Icc 1 s).filter (fun d => d ^ 2 ∣ s),
      (ArithmeticFunction.moebius d : ℝ) = if Squarefree s then 1 else 0 := by
  rcases exists_sq_mul_squarefree_aux s hs with ⟨m, r, hm, hr, hsmr⟩
  have hfilt : (Finset.Icc 1 s).filter (fun d => d ^ 2 ∣ s) = m.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, _⟩, hd⟩
      refine ⟨?_, by omega⟩
      rw [hsmr] at hd
      exact (sq_dvd_sq_mul_squarefree_iff hm hr).mp hd
    · rintro ⟨hdm, _⟩
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdm (by omega)
      have hds : d ≤ s := by
        have hdm_le : d ≤ m := Nat.le_of_dvd (by omega) hdm
        have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr.ne_zero
        have hm_le : m ≤ m ^ 2 := by nlinarith
        nlinarith [hsmr]
      exact ⟨⟨hd_pos, hds⟩, by rw [hsmr]; exact (sq_dvd_sq_mul_squarefree_iff hm hr).mpr hdm⟩
  rw [hfilt]
  have hsum : ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) = if m = 1 then 1 else 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℤ => f m) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
    convert h using 1
    rw [Nat.sum_divisorsAntidiagonal
      (fun x y => (ArithmeticFunction.moebius x : ℤ) * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) y))]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hdiv_ne : m / d ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd))
        (Nat.pos_of_mem_divisors hd)).ne'
    simp [ArithmeticFunction.zeta_apply, hdiv_ne]
  have hsumR : ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) = if m = 1 then 1 else 0 := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hsum
    push_cast at this
    simpa using this
  rw [hsumR]
  have hiff : m = 1 ↔ Squarefree s := by
    constructor
    · intro hm1
      rw [hsmr, hm1]; simpa using hr
    · intro hsq
      by_contra hm1
      have hm_ge : 2 ≤ m := by omega
      have hmdvd : m ^ 2 ∣ s := by rw [hsmr]; exact dvd_mul_right _ _
      exact hm1 (Nat.isUnit_iff.mp (hsq m (by simpa [sq] using hmdvd)))
  simp [hiff]

private lemma inv_sq_sum_strong (D₀ D : ℕ) (hD₀ : 1 ≤ D₀) (hD : D₀ ≤ D) :
    ∑ d ∈ Finset.Icc (D₀ + 1) D, (1 : ℝ) / ((d : ℝ) ^ 2) ≤
      (1 : ℝ) / (D₀ : ℝ) - (1 : ℝ) / (D : ℝ) := by
  induction D, hD using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hmem : k + 1 ∉ Finset.Icc (D₀ + 1) k := by simp
    have hIcc : Finset.Icc (D₀ + 1) (k + 1) = insert (k + 1) (Finset.Icc (D₀ + 1) k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert hmem]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega) hk)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hstep : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2) ≤
        (1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp
      nlinarith
    linarith

private lemma weierstrass_prod_ge {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ 1) :
    1 - ∑ x ∈ s, f x ≤ ∏ x ∈ s, (1 - f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a t)
    have hft : ∀ x ∈ t, 0 ≤ f x ∧ f x ≤ 1 := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have iht := ih hft
    have hsum_nn : 0 ≤ ∑ x ∈ t, f x := Finset.sum_nonneg (fun x hx => (hft x hx).1)
    nlinarith

private lemma odd_tail_sum_le (m : ℕ) (hm : 2 ≤ m) :
    ∑ k ∈ Finset.Icc 3 m, (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) * ((2 * k : ℕ) : ℝ)) ≤
      (1 : ℝ) / 10 - (1 : ℝ) / (2 * ((2 * m + 1 : ℕ) : ℝ)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp
    norm_num
  | succ k hk ih =>
    by_cases hk2 : k = 2
    · subst hk2
      have : Finset.Icc 3 3 = {3} := by decide
      rw [this]
      simp
      norm_num
    · have hk3 : 3 ≤ k := by omega
      have hmem : k + 1 ∉ Finset.Icc 3 k := by simp
      have hIcc : Finset.Icc 3 (k + 1) = insert (k + 1) (Finset.Icc 3 k) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert hmem]
      have hpos1 : (0 : ℝ) < (2 * (k : ℝ) + 1) := by positivity
      have hpos2 : (0 : ℝ) < (2 * (k : ℝ) + 2) := by positivity
      have hpos3 : (0 : ℝ) < (2 * (k : ℝ) + 3) := by positivity
      have hstep : (1 : ℝ) / (((2 * (k + 1) + 1 : ℕ) : ℝ) * ((2 * (k + 1) : ℕ) : ℝ)) ≤
          (1 : ℝ) / (2 * ((2 * k + 1 : ℕ) : ℝ)) -
          (1 : ℝ) / (2 * ((2 * (k + 1) + 1 : ℕ) : ℝ)) := by
        push_cast
        have h1 : (2 * ((k : ℝ) + 1) + 1) = 2 * (k : ℝ) + 3 := by ring
        have h2 : (2 * ((k : ℝ) + 1)) = 2 * (k : ℝ) + 2 := by ring
        rw [h1, h2]
        field_simp
        nlinarith
      linarith

private lemma zmod_p2_isUnit_iff_not_dvd (p : ℕ) [Fact p.Prime] (x : ZMod (p ^ 2)) :
    IsUnit x ↔ ¬ (p ∣ x.val) := by
  have hp : p.Prime := Fact.out
  have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
  have : NeZero (p ^ 2) := ⟨hp2_pos.ne'⟩
  have hunit_iff : IsUnit x ↔ Nat.Coprime x.val (p ^ 2) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact ZMod.isUnit_iff_coprime x.val (p ^ 2)
  rw [hunit_iff]
  constructor
  · intro hc hd
    have hdp : p ∣ Nat.gcd x.val (p ^ 2) := Nat.dvd_gcd hd (dvd_pow_self p (by omega))
    rw [hc.gcd_eq_one] at hdp
    exact hp.not_dvd_one hdp
  · intro hnd
    have hcop_p : Nat.Coprime x.val p := (hp.coprime_iff_not_dvd.mpr hnd).symm
    exact hcop_p.pow_right 2

private lemma card_units_zmod_p2 (p : ℕ) [Fact p.Prime] :
    ((Finset.univ : Finset (ZMod (p ^ 2))).filter IsUnit).card = p * (p - 1) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨(pow_pos hp.pos 2).ne'⟩
  calc ((Finset.univ : Finset (ZMod (p ^ 2))).filter IsUnit).card
      = Fintype.card (ZMod (p ^ 2))ˣ := by
          rw [← Finset.card_univ]
          refine (Finset.card_bij (fun (u : (ZMod (p ^ 2))ˣ) _ => (u : ZMod (p ^ 2)))
            (fun u _ => by simp [u.isUnit])
            (fun _ _ _ _ h => Units.ext h)
            (fun x hx => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              exact ⟨hx.unit, Finset.mem_univ _, by simp⟩)).symm
    _ = Nat.totient (p ^ 2) := ZMod.card_units_eq_totient (p ^ 2)
    _ = p * (p - 1) := by
          rw [Nat.totient_prime_pow hp (by omega)]
          ring

private lemma card_avoid_mod_p (p : ℕ) [Fact p.Prime] (a : ℕ) (ha : a < p) (ha0 : a ≠ 0) :
    ((Finset.univ : Finset (ZMod (p ^ 2))).filter
      (fun u => IsUnit u ∧ ¬ p ∣ ((a : ZMod (p ^ 2)) - u).val)).card = p * (p - 2) := by
  have hp : p.Prime := Fact.out
  have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
  haveI : NeZero (p ^ 2) := ⟨hp2_pos.ne'⟩
  have hbij : ((Finset.univ : Finset (ZMod (p ^ 2))).filter
      (fun u => IsUnit u ∧ ¬ p ∣ ((a : ZMod (p ^ 2)) - u).val)).card =
      ((Finset.range p).filter (fun r => r ≠ 0 ∧ r ≠ a) ×ˢ Finset.range p).card := by
    refine Finset.card_bij
      (fun u _ => (u.val % p, u.val / p))
      (fun u hu => ?_)
      (fun u₁ _ u₂ _ h => ?_)
      (fun pq hpq => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨Nat.mod_lt _ hp.pos, ?_, ?_⟩, ?_⟩
      · intro h0
        exact (zmod_p2_isUnit_iff_not_dvd p u).mp hu.1 (Nat.dvd_of_mod_eq_zero h0)
      · intro hmod
        apply hu.2
        have hz : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) ((a : ZMod (p ^ 2)) - u) = 0 := by
          rw [map_sub]
          have ha_cast : (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)) (a : ZMod (p ^ 2)) = (a : ZMod p) := by
            simp
          have hu_cast : (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)) u = (u.val : ZMod p) := by
            rw [← ZMod.natCast_zmod_val u]; simp
          rw [ha_cast, hu_cast]
          rw [show (u.val : ZMod p) = ((u.val % p : ℕ) : ZMod p) by simp [ZMod.natCast_mod]]
          rw [hmod, sub_self]
        have hval_cast : (((a : ZMod (p ^ 2)) - u).val : ZMod p) = 0 := by
          simpa [ZMod.natCast_zmod_val] using hz
        exact (ZMod.natCast_eq_zero_iff _ _).mp hval_cast
      · have hlt : u.val < p * p := by simpa [sq] using ZMod.val_lt u
        exact Nat.div_lt_of_lt_mul hlt
    · simp only [Prod.mk.injEq] at h
      have hv : u₁.val = u₂.val := by
        have h1 := Nat.div_add_mod u₁.val p
        have h2 := Nat.div_add_mod u₂.val p
        rw [h.1, h.2] at h1
        omega
      exact ZMod.val_injective (p ^ 2) hv
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hpq
      rcases hpq with ⟨⟨hr_lt, hr0, hra⟩, hq_lt⟩
      let v : ℕ := p * pq.2 + pq.1
      have hv_lt : v < p ^ 2 := by
        have : p * pq.2 + pq.1 < p * p := by nlinarith
        simpa [sq] using this
      refine ⟨(v : ZMod (p ^ 2)), ?_, ?_⟩
      · have hval : ((v : ZMod (p ^ 2)).val) = v := ZMod.val_natCast_of_lt hv_lt
        have hmod : v % p = pq.1 := by
          dsimp [v]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨(zmod_p2_isUnit_iff_not_dvd p _).mpr ?_, ?_⟩
        · rw [hval]; intro hd; exact hr0 (by rw [← hmod]; exact Nat.mod_eq_zero_of_dvd hd)
        · intro hd
          have hz : (((a : ZMod (p ^ 2)) - (v : ZMod (p ^ 2))).val : ZMod p) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).mpr hd
          have hcz : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
              ((a : ZMod (p ^ 2)) - (v : ZMod (p ^ 2))) = 0 := by
            have := congrArg (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p))
              (ZMod.natCast_zmod_val ((a : ZMod (p ^ 2)) - (v : ZMod (p ^ 2))))
            simpa using this.symm.trans (by simpa using hz)
          rw [map_sub, map_natCast, map_natCast] at hcz
          have heq : (a : ZMod p) = (pq.1 : ZMod p) := by
            have hv_p : (v : ZMod p) = (pq.1 : ZMod p) := by
              rw [show (v : ZMod p) = ((v % p : ℕ) : ZMod p) by simp [ZMod.natCast_mod], hmod]
            rw [hv_p] at hcz
            exact sub_eq_zero.mp hcz
          have : a % p = pq.1 % p := by
            have := congrArg ZMod.val heq
            simpa [ZMod.val_natCast] using this
          rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hr_lt] at this
          exact hra this.symm
      · have hval : ((v : ZMod (p ^ 2)).val) = v := ZMod.val_natCast_of_lt hv_lt
        rw [hval]
        refine Prod.ext ?_ ?_
        · dsimp [v]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
        · dsimp [v]; rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hr_lt, add_zero]
  rw [hbij, Finset.card_product, Finset.card_range]
  have hcard : ((Finset.range p).filter (fun r => r ≠ 0 ∧ r ≠ a)).card = p - 2 := by
    have hsub : (Finset.range p).filter (fun r => r ≠ 0 ∧ r ≠ a) =
        ((Finset.range p).erase 0).erase a := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
      tauto
    rw [hsub, Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_range]
    · omega
    · simp [hp.pos]
    · simp [ha, ha0]
  rw [hcard, mul_comm]

theorem Conjectures.Goldbach.RoughSquarefreeShiftSieveTailAndEulerPositivity : (by
  classical
  exact
    (∀ (D₀ s : ℕ), 1 ≤ D₀ → 1 ≤ s →
      let sqf : ℝ := if Squarefree s then 1 else 0
      let muTrunc : ℝ :=
        ∑ d ∈ (Finset.Icc 1 D₀).filter (fun d => d ^ 2 ∣ s),
          (ArithmeticFunction.moebius d : ℝ)
      |sqf - muTrunc| ≤
        (((Finset.Icc (D₀ + 1) s).filter (fun d => d ^ 2 ∣ s)).card : ℝ)) ∧
    (∀ (D₀ D : ℕ), 1 ≤ D₀ → D₀ ≤ D →
      ∑ d ∈ Finset.Icc (D₀ + 1) D, (1 : ℝ) / ((d : ℝ) ^ 2) ≤
        (1 : ℝ) / (D₀ : ℝ)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (N : ℤ), 3 ≤ p →
      let Sp : ℕ :=
        ((Finset.univ : Finset (ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2))).filter
          (fun t => IsUnit t.1 ∧ IsUnit t.2.1 ∧ t.2.2 ≠ 0 ∧
            t.1 + t.2.1 + 2 * t.2.2 = (2 * N : ZMod (p ^ 2)))).card
      ((p : ℤ) ∣ N →
        (Sp : ℤ) = (p : ℤ) ^ 2 * ((p : ℤ) - 1) ^ 2 - (p : ℤ) * ((p : ℤ) - 1)) ∧
      (¬ ((p : ℤ) ∣ N) →
        (Sp : ℤ) = (p : ℤ) ^ 2 * ((p : ℤ) - 1) ^ 2 - (p : ℤ) * ((p : ℤ) - 2)) ∧
      (1 : ℝ) - 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        (Sp : ℝ) / (((p : ℝ) ^ 2) * (((p : ℝ) - 1) ^ 2))) ∧
    (∀ (P : ℕ), 3 ≤ P →
      (1 : ℝ) ≤
        ((3 : ℝ) / 2) *
          ∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime,
            ((1 : ℝ) - 1 / ((p : ℝ) * ((p : ℝ) - 1))))) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Möbius squarefree truncation tail
    intro D₀ s hD₀ hs
    dsimp only
    rw [← sum_moebius_sq_dvd s hs]
    have hsplit : ∑ d ∈ (Finset.Icc 1 s).filter (fun d => d ^ 2 ∣ s),
          (ArithmeticFunction.moebius d : ℝ) -
        ∑ d ∈ (Finset.Icc 1 D₀).filter (fun d => d ^ 2 ∣ s),
          (ArithmeticFunction.moebius d : ℝ) =
        ∑ d ∈ (Finset.Icc (D₀ + 1) s).filter (fun d => d ^ 2 ∣ s),
          (ArithmeticFunction.moebius d : ℝ) := by
      have htrunc : (Finset.Icc 1 D₀).filter (fun d => d ^ 2 ∣ s) =
          (Finset.Icc 1 (min D₀ s)).filter (fun d => d ^ 2 ∣ s) := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, hd⟩
          have hds : d ≤ s := by
            have hd_le : d ^ 2 ≤ s := Nat.le_of_dvd (by omega) hd
            nlinarith
          exact ⟨⟨h1, h2, hds⟩, hd⟩
        · rintro ⟨⟨h1, h2, _⟩, hd⟩
          exact ⟨⟨h1, h2⟩, hd⟩
      rw [htrunc]
      have hunion : (Finset.Icc 1 s).filter (fun d => d ^ 2 ∣ s) =
          (Finset.Icc 1 (min D₀ s)).filter (fun d => d ^ 2 ∣ s) ∪
          (Finset.Icc (D₀ + 1) s).filter (fun d => d ^ 2 ∣ s) := by
        ext d
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, le_min_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, hd⟩
          by_cases h : d ≤ D₀
          · left; exact ⟨⟨h1, h, h2⟩, hd⟩
          · right; exact ⟨⟨by omega, h2⟩, hd⟩
        · rintro (⟨⟨h1, _, h2⟩, hd⟩ | ⟨⟨h1, h2⟩, hd⟩)
          · exact ⟨⟨h1, h2⟩, hd⟩
          · exact ⟨⟨by omega, h2⟩, hd⟩
      have hdisj : Disjoint
          ((Finset.Icc 1 (min D₀ s)).filter (fun d => d ^ 2 ∣ s))
          ((Finset.Icc (D₀ + 1) s).filter (fun d => d ^ 2 ∣ s)) := by
        rw [Finset.disjoint_left]
        intro d h1 h2
        simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff] at h1 h2
        omega
      rw [hunion, Finset.sum_union hdisj]
      ring
    rw [hsplit]
    calc |∑ d ∈ (Finset.Icc (D₀ + 1) s).filter (fun d => d ^ 2 ∣ s),
            (ArithmeticFunction.moebius d : ℝ)|
        ≤ ∑ d ∈ (Finset.Icc (D₀ + 1) s).filter (fun d => d ^ 2 ∣ s),
            |(ArithmeticFunction.moebius d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ (Finset.Icc (D₀ + 1) s).filter (fun d => d ^ 2 ∣ s), (1 : ℝ) := by
          refine Finset.sum_le_sum (fun d _ => ?_)
          have hmu := ArithmeticFunction.abs_moebius_le_one (n := d)
          exact_mod_cast hmu
      _ = (((Finset.Icc (D₀ + 1) s).filter (fun d => d ^ 2 ∣ s)).card : ℝ) := by simp
  · -- Part 2: Telescoping tail bound
    intro D₀ D hD₀ hD
    have h := inv_sq_sum_strong D₀ D hD₀ hD
    have hnn : (0 : ℝ) ≤ (1 : ℝ) / (D : ℝ) := by positivity
    linarith
  · -- Part 3: Local singular-series count mod p^2
    intro p _ N hp3
    dsimp only
    have hp : p.Prime := Fact.out
    haveI : NeZero (p ^ 2) := ⟨(pow_pos hp.pos 2).ne'⟩
    have h2unit : IsUnit (2 : ZMod (p ^ 2)) := by
      rw [show (2 : ZMod (p ^ 2)) = ((2 : ℕ) : ZMod (p ^ 2)) by norm_num, ZMod.isUnit_iff_coprime]
      have hcop : Nat.Coprime 2 p := by
        rw [Nat.coprime_comm]
        exact hp.coprime_iff_not_dvd.mpr (by
          intro h
          have : p ≤ 2 := Nat.le_of_dvd (by decide) h
          omega)
      exact hcop.pow_right 2
    let totalSet : Finset (ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2)) :=
      Finset.univ.filter (fun t => IsUnit t.1 ∧ IsUnit t.2.1 ∧
        t.1 + t.2.1 + 2 * t.2.2 = (2 * N : ZMod (p ^ 2)))
    let zeroSet : Finset (ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2)) :=
      Finset.univ.filter (fun t => IsUnit t.1 ∧ IsUnit t.2.1 ∧ t.2.2 = 0 ∧
        t.1 + t.2.1 + 2 * t.2.2 = (2 * N : ZMod (p ^ 2)))
    let SpSet : Finset (ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2)) :=
      Finset.univ.filter (fun t => IsUnit t.1 ∧ IsUnit t.2.1 ∧ t.2.2 ≠ 0 ∧
        t.1 + t.2.1 + 2 * t.2.2 = (2 * N : ZMod (p ^ 2)))
    have hsub : zeroSet ⊆ totalSet := by
      intro t ht
      simp only [zeroSet, totalSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨ht.1, ht.2.1, ht.2.2.2⟩
    have hsdiff : SpSet = totalSet \ zeroSet := by
      ext t
      simp only [SpSet, totalSet, zeroSet, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_univ, true_and]
      tauto
    have hSp_eq : SpSet.card = totalSet.card - zeroSet.card := by
      rw [hsdiff, Finset.card_sdiff_of_subset hsub]
    have htotal_card : totalSet.card = (p * (p - 1)) ^ 2 := by
      have hbij : totalSet.card =
          (((Finset.univ : Finset (ZMod (p ^ 2))).filter IsUnit) ×ˢ
           ((Finset.univ : Finset (ZMod (p ^ 2))).filter IsUnit)).card := by
        refine Finset.card_bij
          (fun t _ => (t.1, t.2.1))
          (fun t ht => by
            simp only [totalSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht
            simp [ht.1, ht.2.1])
          (fun t₁ ht₁ t₂ ht₂ h => by
            simp only [Prod.mk.injEq] at h
            simp only [totalSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
            have h2s : (2 : ZMod (p ^ 2)) * t₁.2.2 = (2 : ZMod (p ^ 2)) * t₂.2.2 := by
              rw [h.1, h.2] at ht₁
              linear_combination ht₁.2.2 - ht₂.2.2
            have hs : t₁.2.2 = t₂.2.2 := h2unit.mul_left_cancel h2s
            exact Prod.ext h.1 (Prod.ext h.2 hs))
          (fun uv huv => by
            simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at huv
            rcases h2unit with ⟨u2, hu2⟩
            refine ⟨(uv.1, uv.2, u2⁻¹ * ((2 * N : ZMod (p ^ 2)) - uv.1 - uv.2)), ?_, rfl⟩
            simp only [totalSet, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨huv.1, huv.2, ?_⟩
            rw [← hu2]
            simp)
      rw [hbij, Finset.card_product, card_units_zmod_p2 p, sq]
    have hzero_bij : zeroSet.card =
        ((Finset.univ : Finset (ZMod (p ^ 2))).filter
          (fun u => IsUnit u ∧ IsUnit ((2 * N : ZMod (p ^ 2)) - u))).card := by
      refine Finset.card_bij
        (fun t _ => t.1)
        (fun t ht => by
          simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨ht.1, ?_⟩
          have hv : (2 * N : ZMod (p ^ 2)) - t.1 = t.2.1 := by
            have h1 := ht.2.2.2
            rw [ht.2.2.1] at h1
            linear_combination -h1
          rw [hv]; exact ht.2.1)
        (fun t₁ ht₁ t₂ ht₂ h => by
          simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
          have hs : t₁.2.2 = t₂.2.2 := by rw [ht₁.2.2.1, ht₂.2.2.1]
          have hv : t₁.2.1 = t₂.2.1 := by
            have h1 := ht₁.2.2.2
            have h2 := ht₂.2.2.2
            rw [ht₁.2.2.1, h] at h1
            rw [ht₂.2.2.1] at h2
            linear_combination h1 - h2
          exact Prod.ext h (Prod.ext hv hs))
        (fun u hu => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          refine ⟨(u, (2 * N : ZMod (p ^ 2)) - u, 0), ?_, rfl⟩
          simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hu.1, hu.2, by ring⟩)
    have hzero_dvd : (p : ℤ) ∣ N → zeroSet.card = p * (p - 1) := by
      intro hdvd
      rw [hzero_bij]
      have hcast0 : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (2 * N : ZMod (p ^ 2)) = 0 := by
        rcases hdvd with ⟨k, rfl⟩
        simp only [map_mul, map_ofNat, map_intCast]
        have : ((p : ℤ) : ZMod p) = 0 := by simp
        simp
      have hfilt : (Finset.univ : Finset (ZMod (p ^ 2))).filter
          (fun u => IsUnit u ∧ IsUnit ((2 * N : ZMod (p ^ 2)) - u)) =
          (Finset.univ : Finset (ZMod (p ^ 2))).filter IsUnit := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact And.left
        · intro hu
          refine ⟨hu, ?_⟩
          rw [zmod_p2_isUnit_iff_not_dvd p]
          intro hd
          have h1 : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
              ((2 * N : ZMod (p ^ 2)) - u) = 0 := by
            have hz : (((2 * N : ZMod (p ^ 2)) - u).val : ZMod p) = 0 :=
              (ZMod.natCast_eq_zero_iff _ _).mpr hd
            have := congrArg (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p))
              (ZMod.natCast_zmod_val ((2 * N : ZMod (p ^ 2)) - u))
            simpa using this.symm.trans (by simpa using hz)
          rw [map_sub, hcast0, zero_sub, neg_eq_zero] at h1
          have hval0 : (u.val : ZMod p) = 0 := by
            have := congrArg (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p))
              (ZMod.natCast_zmod_val u)
            simpa using this.trans h1
          exact (zmod_p2_isUnit_iff_not_dvd p u).mp hu ((ZMod.natCast_eq_zero_iff _ _).mp hval0)
      rw [hfilt, card_units_zmod_p2 p]
    have hzero_ndvd : ¬ (p : ℤ) ∣ N → zeroSet.card = p * (p - 2) := by
      intro hndvd
      rw [hzero_bij]
      let a : ℕ := ((2 * N : ZMod (p ^ 2)).val) % p
      have ha_lt : a < p := Nat.mod_lt _ hp.pos
      have ha_ne0 : a ≠ 0 := by
        intro ha0
        apply hndvd
        have h2N_p : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (2 * N : ZMod (p ^ 2)) = 0 := by
          have hz : ((2 * N : ZMod (p ^ 2)).val : ZMod p) = 0 := by
            rw [← ZMod.natCast_mod]; simp [a, ha0]
          have h1 := congrArg (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p))
            (ZMod.natCast_zmod_val (2 * N : ZMod (p ^ 2)))
          rw [map_natCast] at h1
          exact h1.symm.trans hz
        have h2N_eq : ((2 * N : ℤ) : ZMod p) = 0 := by
          simpa [map_mul, map_ofNat, map_intCast] using h2N_p
        have hdvd2N : (p : ℤ) ∣ 2 * N := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2N_eq
        have hcop2 : IsCoprime (p : ℤ) 2 := by
          exact Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr (by
            intro h
            have hle : p ≤ 2 := Nat.le_of_dvd (by omega) h
            have : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
            have : (p : ℤ) ≤ 2 := by exact_mod_cast hle
            linarith))
        exact hcop2.dvd_of_dvd_mul_left hdvd2N
      have hfilt : (Finset.univ : Finset (ZMod (p ^ 2))).filter
          (fun u => IsUnit u ∧ IsUnit ((2 * N : ZMod (p ^ 2)) - u)) =
          (Finset.univ : Finset (ZMod (p ^ 2))).filter
            (fun u => IsUnit u ∧ ¬ p ∣ ((a : ZMod (p ^ 2)) - u).val) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, zmod_p2_isUnit_iff_not_dvd p]
        have hsame : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (2 * N : ZMod (p ^ 2)) =
            ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (a : ZMod (p ^ 2)) := by
          have h1 := congrArg (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p))
            (ZMod.natCast_zmod_val (2 * N : ZMod (p ^ 2)))
          simp only [map_natCast] at h1
          rw [← h1, map_natCast]
          dsimp [a]
          rw [ZMod.natCast_mod]
        constructor <;> rintro ⟨hu, hnd⟩ <;> refine ⟨hu, ?_⟩
        · intro hd
          apply hnd
          have hz : (((a : ZMod (p ^ 2)) - u).val : ZMod p) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).mpr hd
          have hcz : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) ((a : ZMod (p ^ 2)) - u) = 0 := by
            have := congrArg (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p))
              (ZMod.natCast_zmod_val ((a : ZMod (p ^ 2)) - u))
            simpa using this.symm.trans (by simpa using hz)
          have hcz' : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) ((2 * N : ZMod (p ^ 2)) - u) = 0 := by
            rw [map_sub, hsame, ← map_sub]; exact hcz
          have hval0 : (((2 * N : ZMod (p ^ 2)) - u).val : ZMod p) = 0 := by
            have := congrArg (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p))
              (ZMod.natCast_zmod_val ((2 * N : ZMod (p ^ 2)) - u))
            simpa using this.trans hcz'
          exact (ZMod.natCast_eq_zero_iff _ _).mp hval0
        · intro hd
          apply hnd
          have hz : (((2 * N : ZMod (p ^ 2)) - u).val : ZMod p) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).mpr hd
          have hcz : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) ((2 * N : ZMod (p ^ 2)) - u) = 0 := by
            have := congrArg (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p))
              (ZMod.natCast_zmod_val ((2 * N : ZMod (p ^ 2)) - u))
            simpa using this.symm.trans (by simpa using hz)
          have hcz' : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) ((a : ZMod (p ^ 2)) - u) = 0 := by
            rw [map_sub, ← hsame, ← map_sub]; exact hcz
          have hval0 : (((a : ZMod (p ^ 2)) - u).val : ZMod p) = 0 := by
            have := congrArg (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p))
              (ZMod.natCast_zmod_val ((a : ZMod (p ^ 2)) - u))
            simpa using this.trans hcz'
          exact (ZMod.natCast_eq_zero_iff _ _).mp hval0
      rw [hfilt, card_avoid_mod_p p a ha_lt ha_ne0]
    have hle_total : zeroSet.card ≤ totalSet.card := Finset.card_le_card hsub
    have hpart1 : (p : ℤ) ∣ N →
        (SpSet.card : ℤ) = (p : ℤ) ^ 2 * ((p : ℤ) - 1) ^ 2 - (p : ℤ) * ((p : ℤ) - 1) := by
      intro hdvd
      rw [hSp_eq, Nat.cast_sub hle_total, htotal_card, hzero_dvd hdvd]
      push_cast [show 1 ≤ p by omega]
      ring
    have hpart2 : ¬ (p : ℤ) ∣ N →
        (SpSet.card : ℤ) = (p : ℤ) ^ 2 * ((p : ℤ) - 1) ^ 2 - (p : ℤ) * ((p : ℤ) - 2) := by
      intro hndvd
      rw [hSp_eq, Nat.cast_sub hle_total, htotal_card, hzero_ndvd hndvd]
      push_cast [show 1 ≤ p by omega, show 2 ≤ p by omega]
      ring
    refine ⟨hpart1, hpart2, ?_⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      linarith
    have hge : (p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2 - (p : ℝ) * ((p : ℝ) - 1) ≤ (SpSet.card : ℝ) := by
      by_cases hdvd : (p : ℤ) ∣ N
      · have := congrArg (fun z : ℤ => (z : ℝ)) (hpart1 hdvd)
        push_cast at this; linarith
      · have := congrArg (fun z : ℤ => (z : ℝ)) (hpart2 hdvd)
        push_cast at this; linarith
    have hdenom_pos : (0 : ℝ) < ((p : ℝ) ^ 2) * (((p : ℝ) - 1) ^ 2) := by positivity
    rw [le_div_iff₀ hdenom_pos]
    calc (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1))) * ((p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2)
        = (p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2 - (p : ℝ) * ((p : ℝ) - 1) := by field_simp
      _ ≤ (SpSet.card : ℝ) := hge
  · -- Part 4: Uniform Euler product positivity lower bound
    intro P hP
    let f : ℕ → ℝ := fun p => 1 / ((p : ℝ) * ((p : ℝ) - 1))
    change (1 : ℝ) ≤ ((3 : ℝ) / 2) * ∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - f p)
    by_cases hP5 : P < 5
    · have hset : (Finset.Icc 3 P).filter Nat.Prime = {3} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h1, h2⟩, hp⟩
          have : p = 3 ∨ p = 4 := by omega
          rcases this with rfl | rfl
          · rfl
          · exact absurd hp (by decide)
        · rintro rfl; exact ⟨⟨le_rfl, hP⟩, by decide⟩
      rw [hset]
      norm_num [f]
    · push Not at hP5
      have h3 : 3 ∈ (Finset.Icc 3 P).filter Nat.Prime := by
        simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨le_rfl, by omega⟩, by decide⟩
      have h5 : 5 ∈ ((Finset.Icc 3 P).filter Nat.Prime).erase 3 := by
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨by decide, ⟨by omega, hP5⟩, by decide⟩
      rw [← Finset.mul_prod_erase _ _ h3, ← Finset.mul_prod_erase _ _ h5]
      let rest : Finset ℕ := (((Finset.Icc 3 P).filter Nat.Prime).erase 3).erase 5
      have hrest_ge7 : ∀ p ∈ rest, 7 ≤ p ∧ p ≤ P ∧ Nat.Prime p := by
        intro p hp
        simp only [rest, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hp
        rcases hp with ⟨hp5, hp3', ⟨hp_ge3, hp_leP⟩, hprime⟩
        refine ⟨?_, hp_leP, hprime⟩
        by_contra h
        push Not at h
        interval_cases p
        · exact hp3' rfl
        · exact absurd hprime (by decide)
        · exact hp5 rfl
        · exact absurd hprime (by decide)
      have hf_bounds : ∀ p ∈ rest, 0 ≤ f p ∧ f p ≤ 1 := by
        intro p hp
        have hp7 := (hrest_ge7 p hp).1
        have hpR : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp7
        constructor
        · dsimp [f]; exact div_nonneg (by norm_num) (by nlinarith)
        · dsimp [f]; rw [div_le_one (by nlinarith)]; nlinarith
      have hweier : 1 - ∑ p ∈ rest, f p ≤ ∏ p ∈ rest, (1 - f p) :=
        weierstrass_prod_ge rest f hf_bounds
      have hsum_le : ∑ p ∈ rest, f p ≤ (1 : ℝ) / 10 := by
        have hmap : ∑ p ∈ rest, f p ≤
            ∑ k ∈ Finset.Icc 3 P, (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) * ((2 * k : ℕ) : ℝ)) := by
          have hinj : ∀ p ∈ rest, ∃ k ∈ Finset.Icc 3 P, 2 * k + 1 = p := by
            intro p hp
            rcases hrest_ge7 p hp with ⟨hp7, hpP, hprime⟩
            have hodd : p % 2 = 1 := hprime.eq_two_or_odd.resolve_left (by omega)
            refine ⟨p / 2, ?_, by omega⟩
            simp only [Finset.mem_Icc]
            omega
          let S_img : Finset ℕ := rest.image (fun p => p / 2)
          have hsub_img : S_img ⊆ Finset.Icc 3 P := by
            intro k hk
            rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
            rcases hrest_ge7 p hp with ⟨hp7, hpP, _⟩
            simp only [Finset.mem_Icc]; omega
          calc ∑ p ∈ rest, f p
              = ∑ k ∈ S_img, (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) * ((2 * k : ℕ) : ℝ)) := by
                  refine Finset.sum_bij
                    (fun p _ => p / 2)
                    (fun p hp => Finset.mem_image_of_mem _ hp)
                    (fun p₁ hp₁ p₂ hp₂ heq => by
                      have ho1 : p₁ % 2 = 1 := (hrest_ge7 p₁ hp₁).2.2.eq_two_or_odd.resolve_left
                        (by have := (hrest_ge7 p₁ hp₁).1; omega)
                      have ho2 : p₂ % 2 = 1 := (hrest_ge7 p₂ hp₂).2.2.eq_two_or_odd.resolve_left
                        (by have := (hrest_ge7 p₂ hp₂).1; omega)
                      omega)
                    (fun k hk => by
                      rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
                      exact ⟨p, hp, rfl⟩)
                    (fun p hp => by
                      have ho : p % 2 = 1 := (hrest_ge7 p hp).2.2.eq_two_or_odd.resolve_left
                        (by have := (hrest_ge7 p hp).1; omega)
                      have hp_eq : 2 * (p / 2) + 1 = p := by omega
                      have hm1 : 2 * (p / 2) = p - 1 := by omega
                      dsimp [f]
                      rw [hp_eq, hm1]
                      have hp1 : 1 ≤ p := by have := (hrest_ge7 p hp).1; omega
                      push_cast [hp1]
                      rfl)
            _ ≤ ∑ k ∈ Finset.Icc 3 P,
                  (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) * ((2 * k : ℕ) : ℝ)) := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun k _ _ => by positivity)
        have htail := odd_tail_sum_le P (by omega)
        have hnn : (0 : ℝ) ≤ (1 : ℝ) / (2 * ((2 * P + 1 : ℕ) : ℝ)) := by positivity
        linarith
      have hprod_ge : (9 : ℝ) / 10 ≤ ∏ p ∈ rest, (1 - f p) := by linarith
      have hf3 : 1 - f 3 = 5 / 6 := by norm_num [f]
      have hf5 : 1 - f 5 = 19 / 20 := by norm_num [f]
      rw [hf3, hf5]
      change (1 : ℝ) ≤ ((3 : ℝ) / 2) * (5 / 6 * (19 / 20 * ∏ p ∈ rest, (1 - f p)))
      linarith
