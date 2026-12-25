import Mathlib

theorem Conjectures.Goldbach.RoughYoungCharacterCongruenceEnergyBridge : (by
  classical
  exact
    (∀ (q : ℕ) (S : Finset ℕ), 1 ≤ q → (∀ n ∈ S, Nat.Coprime n q) →
      ((((S ×ˢ S) ×ˢ S).filter (fun t => (t.1.1 + t.1.2) % q = t.2 % q)).card : ℝ) ≤
        (S.card : ℝ) *
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            (((S.filter (fun n => n % q = a)).card : ℝ) ^ 2)) ∧
    (∀ (q : ℕ) [NeZero q] (S : Finset ℕ) (g : ℕ → ℂ),
      (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖∑ n ∈ S.filter (fun n => n % q = a), g n‖ ^ 2) =
        (1 / (Nat.totient q : ℝ)) *
          ∑ χ : DirichletCharacter ℂ q,
            ‖∑ n ∈ S, χ (n : ZMod q) * g n‖ ^ 2) ∧
    (∀ (d r : ℕ) [NeZero d] (S : Finset ℕ) (χ : DirichletCharacter ℂ d)
      (g : ℕ → ℂ) (w : ℕ → ℝ),
      1 ≤ r →
      (∀ e ∈ r.divisors, 0 < w e) →
      ‖∑ n ∈ S.filter (fun n => Nat.Coprime n r), χ (n : ZMod d) * g n‖ ^ 2 ≤
        (∑ e ∈ r.divisors, w e) *
          ∑ e ∈ r.divisors,
            (w e)⁻¹ * ‖∑ n ∈ S.filter (fun n => e ∣ n), χ (n : ZMod d) * g n‖ ^ 2)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · -- Part (a): Cauchy-Schwarz congruence energy bound
    intro q S hq hcop
    let f : ℕ → ℝ := fun a => ((S.filter (fun n => n % q = a)).card : ℝ)
    have hsum_eq :
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), f a ^ 2 =
          ∑ a ∈ Finset.range q, f a ^ 2 := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro a ha hna
      have hnc : ¬ Nat.Coprime a q := fun h => hna (Finset.mem_filter.mpr ⟨ha, h⟩)
      have hemp : S.filter (fun n => n % q = a) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr ?_
        intro n hn hmod
        apply hnc
        rw [← hmod]
        rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
        exact hcop n hn
      simp [f, hemp]
    have hcard :
        ((((S ×ˢ S) ×ˢ S).filter (fun t => (t.1.1 + t.1.2) % q = t.2 % q)).card : ℝ) =
          ∑ n₁ ∈ S, ∑ a ∈ Finset.range q, f a * f ((n₁ + a) % q) := by
      have hnat :
          (((S ×ˢ S) ×ˢ S).filter (fun t => (t.1.1 + t.1.2) % q = t.2 % q)).card =
            ∑ n₁ ∈ S, ∑ a ∈ Finset.range q,
              (S.filter (fun n => n % q = a)).card *
                (S.filter (fun n => n % q = (n₁ + a) % q)).card := by
        have hstep1 :
            (((S ×ˢ S) ×ˢ S).filter (fun t => (t.1.1 + t.1.2) % q = t.2 % q)).card =
              ∑ n₁ ∈ S, ∑ n₂ ∈ S,
                (S.filter (fun n₃ => n₃ % q = (n₁ + n₂) % q)).card := by
          rw [Finset.card_filter, Finset.sum_product, Finset.sum_product]
          refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun n₃ _ => ?_
          simp [eq_comm]
        rw [hstep1]
        refine Finset.sum_congr rfl fun n₁ _ => ?_
        calc
          ∑ n₂ ∈ S, (S.filter (fun n₃ => n₃ % q = (n₁ + n₂) % q)).card
              = ∑ a ∈ Finset.range q, ∑ n₂ ∈ S.filter (fun n => n % q = a),
                  (S.filter (fun n₃ => n₃ % q = (n₁ + n₂) % q)).card := by
                rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => n % q) (t := Finset.range q)]
                intro n₂ _
                exact Finset.mem_range.mpr (Nat.mod_lt n₂ (by omega))
          _ = ∑ a ∈ Finset.range q,
                (S.filter (fun n => n % q = a)).card *
                  (S.filter (fun n => n % q = (n₁ + a) % q)).card := by
                refine Finset.sum_congr rfl fun a _ => ?_
                have : ∀ n₂ ∈ S.filter (fun n => n % q = a),
                    (n₁ + n₂) % q = (n₁ + a) % q := by
                  intro n₂ hn₂
                  rw [Nat.add_mod, (Finset.mem_filter.mp hn₂).2, Nat.mod_add_mod]
                calc
                  ∑ n₂ ∈ S.filter (fun n => n % q = a),
                      (S.filter (fun n₃ => n₃ % q = (n₁ + n₂) % q)).card
                      = ∑ _n₂ ∈ S.filter (fun n => n % q = a),
                          (S.filter (fun n₃ => n₃ % q = (n₁ + a) % q)).card := by
                        refine Finset.sum_congr rfl fun n₂ hn₂ => ?_
                        rw [this n₂ hn₂]
                  _ = (S.filter (fun n => n % q = a)).card *
                        (S.filter (fun n => n % q = (n₁ + a) % q)).card := by
                        simp
      rw [hnat]
      push_cast
      rfl
    rw [hcard, hsum_eq]
    have hbound : ∀ n₁ ∈ S,
        ∑ a ∈ Finset.range q, f a * f ((n₁ + a) % q) ≤ ∑ a ∈ Finset.range q, f a ^ 2 := by
      intro n₁ _
      have hshift :
          ∑ a ∈ Finset.range q, f ((n₁ + a) % q) ^ 2 = ∑ a ∈ Finset.range q, f a ^ 2 := by
        refine Finset.sum_bij (fun a _ => (n₁ + a) % q) ?_ ?_ ?_ ?_
        · intro a _
          exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
        · intro a₁ ha₁ a₂ ha₂ heq
          have ha₁' := Finset.mem_range.mp ha₁
          have ha₂' := Finset.mem_range.mp ha₂
          have : (n₁ + a₁) ≡ (n₁ + a₂) [MOD q] := heq
          have : a₁ ≡ a₂ [MOD q] := Nat.ModEq.add_left_cancel' n₁ this
          change a₁ % q = a₂ % q at this
          rw [Nat.mod_eq_of_lt ha₁', Nat.mod_eq_of_lt ha₂'] at this
          exact this
        · intro b hb
          have hb' := Finset.mem_range.mp hb
          refine ⟨(b + (q - n₁ % q)) % q, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
          have hlt : n₁ % q < q := Nat.mod_lt _ (by omega)
          have h1 : (n₁ + (b + (q - n₁ % q)) % q) % q = (n₁ % q + b + (q - n₁ % q)) % q := by
            rw [Nat.add_mod_mod, ← Nat.mod_add_mod, ← Nat.add_assoc]
          have h2 : n₁ % q + b + (q - n₁ % q) = b + q := by omega
          rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hb']
        · intro _ _
          rfl
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range q) f (fun a => f ((n₁ + a) % q))
      rw [hshift] at hcs
      have hnn1 : 0 ≤ ∑ a ∈ Finset.range q, f a * f ((n₁ + a) % q) :=
        Finset.sum_nonneg fun a _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hnn2 : 0 ≤ ∑ a ∈ Finset.range q, f a ^ 2 :=
        Finset.sum_nonneg fun a _ => sq_nonneg _
      nlinarith
    calc
      ∑ n₁ ∈ S, ∑ a ∈ Finset.range q, f a * f ((n₁ + a) % q)
          ≤ ∑ _n₁ ∈ S, ∑ a ∈ Finset.range q, f a ^ 2 := Finset.sum_le_sum hbound
      _ = (S.card : ℝ) * ∑ a ∈ Finset.range q, f a ^ 2 := by simp
  · -- Part (b): Parseval / Plancherel for Dirichlet characters
    intro q _ S g
    have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
    rw [eq_comm, one_div, inv_mul_eq_div, div_eq_iff hphi_pos.ne']
    -- Work in ℂ
    apply Complex.ofReal_injective
    push_cast
    have hnorm_sq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := by
      intro z
      rw [← Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hgcd_mod : ∀ n : ℕ, Nat.Coprime (n % q) q ↔ Nat.Coprime n q := fun n => by
      rw [Nat.Coprime, Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
    simp_rw [hnorm_sq, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    have horth : ∀ n₁ n₂ : ℕ,
        (∑ χ : DirichletCharacter ℂ q, χ (n₁ : ZMod q) * star (χ (n₂ : ZMod q))) =
          if Nat.Coprime n₁ q ∧ n₁ % q = n₂ % q then (Nat.totient q : ℂ) else 0 := by
      intro n₁ n₂
      by_cases h1 : Nat.Coprime n₁ q
      · by_cases h2 : Nat.Coprime n₂ q
        · have hu1 : IsUnit (n₁ : ZMod q) := (ZMod.isUnit_iff_coprime n₁ q).mpr h1
          have hu2 : IsUnit (n₂ : ZMod q) := (ZMod.isUnit_iff_coprime n₂ q).mpr h2
          set u₁ : (ZMod q)ˣ := hu1.unit
          set u₂ : (ZMod q)ˣ := hu2.unit
          have hstar_unit : ∀ χ : DirichletCharacter ℂ q,
              star (χ (n₂ : ZMod q)) = χ ((u₂⁻¹ : (ZMod q)ˣ) : ZMod q) := by
            intro χ
            have hpow : χ (u₂ : ZMod q) ^ (Nat.totient q) = 1 := by
              rw [← map_pow, ← Units.val_pow_eq_pow_val]
              have : u₂ ^ Nat.totient q = 1 := by
                rw [← ZMod.card_units_eq_totient q]
                exact pow_card_eq_one
              rw [this, Units.val_one, map_one]
            have hnorm1 : ‖χ (u₂ : ZMod q)‖ = 1 := by
              have hpow_norm : ‖χ (u₂ : ZMod q)‖ ^ Nat.totient q = 1 := by
                rw [← norm_pow, hpow, norm_one]
              rcases (pow_eq_one_iff_of_ne_zero (Nat.totient_pos.mpr (NeZero.pos q)).ne').mp hpow_norm
                with h | ⟨h, _⟩
              · exact h
              · linarith [norm_nonneg (χ (u₂ : ZMod q))]
            have hmul1 : χ (u₂ : ZMod q) * star (χ (u₂ : ZMod q)) = 1 := by
              rw [← hnorm_sq, hnorm1]; norm_num
            have hmul2 : χ (u₂ : ZMod q) * χ ((u₂⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
              rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
            have hne : χ (u₂ : ZMod q) ≠ 0 := by
              intro hz; rw [hz, zero_mul] at hmul1; exact zero_ne_one hmul1
            change star (χ (u₂ : ZMod q)) = χ ((u₂⁻¹ : (ZMod q)ˣ) : ZMod q)
            exact mul_left_cancel₀ hne (hmul1.trans hmul2.symm)
          have hrew :
              (∑ χ : DirichletCharacter ℂ q, χ (n₁ : ZMod q) * star (χ (n₂ : ZMod q))) =
                ∑ χ : DirichletCharacter ℂ q, χ ((n₂ : ZMod q)⁻¹) * χ (n₁ : ZMod q) := by
            refine Finset.sum_congr rfl fun χ _ => ?_
            rw [hstar_unit χ, mul_comm]
            congr 2
            change ((u₂⁻¹ : (ZMod q)ˣ) : ZMod q) = (n₂ : ZMod q)⁻¹
            have hval : (u₂ : ZMod q) = (n₂ : ZMod q) := rfl
            rw [← hval]
            exact (ZMod.inv_coe_unit u₂).symm
          rw [hrew, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu2 (n₁ : ZMod q)]
          by_cases hmod : n₁ % q = n₂ % q
          · have heq : (n₂ : ZMod q) = (n₁ : ZMod q) := by
              rw [ZMod.natCast_eq_natCast_iff]
              exact hmod.symm
            simp [heq, h1, hmod]
          · have hne : (n₂ : ZMod q) ≠ (n₁ : ZMod q) := by
              intro heq
              rw [ZMod.natCast_eq_natCast_iff] at heq
              exact hmod heq.symm
            simp [hne, hmod]
        · have hnc : ¬ (Nat.Coprime n₁ q ∧ n₁ % q = n₂ % q) :=
            fun ⟨hc1, hmod⟩ => h2 ((hgcd_mod n₂).mp (hmod ▸ (hgcd_mod n₁).mpr hc1))
          simp only [hnc, ite_false]
          refine Finset.sum_eq_zero fun χ _ => ?_
          have hnu : ¬ IsUnit (n₂ : ZMod q) := mt (ZMod.isUnit_iff_coprime n₂ q).mp h2
          rw [MulChar.map_nonunit χ hnu, star_zero, mul_zero]
      · simp only [h1, false_and, ite_false]
        refine Finset.sum_eq_zero fun χ _ => ?_
        have hnu : ¬ IsUnit (n₁ : ZMod q) := mt (ZMod.isUnit_iff_coprime n₁ q).mp h1
        rw [MulChar.map_nonunit χ hnu, zero_mul]
    -- Reorder LHS
    calc
      ∑ χ : DirichletCharacter ℂ q, ∑ n₁ ∈ S, ∑ n₂ ∈ S,
          χ (n₁ : ZMod q) * g n₁ * (star (χ (n₂ : ZMod q)) * star (g n₂))
          = ∑ n₁ ∈ S, ∑ n₂ ∈ S,
              (g n₁ * star (g n₂)) *
                (∑ χ : DirichletCharacter ℂ q, χ (n₁ : ZMod q) * star (χ (n₂ : ZMod q))) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun n₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun n₂ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun χ _ => by ring
      _ = ∑ n₁ ∈ S, ∑ n₂ ∈ S,
            (if Nat.Coprime n₁ q ∧ n₁ % q = n₂ % q then
              g n₁ * star (g n₂) * (Nat.totient q : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
            rw [horth n₁ n₂]
            split_ifs <;> ring
      _ = (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            ∑ n₁ ∈ S.filter (fun n => n % q = a),
              ∑ n₂ ∈ S.filter (fun n => n % q = a),
                g n₁ * star (g n₂)) * (Nat.totient q : ℂ) := by
            have hdist :
                (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
                  ∑ n₁ ∈ S.filter (fun n => n % q = a),
                    ∑ n₂ ∈ S.filter (fun n => n % q = a),
                      g n₁ * star (g n₂)) * (Nat.totient q : ℂ) =
                ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
                  ∑ n₁ ∈ S.filter (fun n => n % q = a),
                    ∑ n₂ ∈ S.filter (fun n => n % q = a),
                      g n₁ * star (g n₂) * (Nat.totient q : ℂ) := by
              simp_rw [Finset.sum_mul]
            rw [hdist]
            have hfib :
                ∑ n₁ ∈ S, ∑ n₂ ∈ S,
                    (if Nat.Coprime n₁ q ∧ n₁ % q = n₂ % q then
                      g n₁ * star (g n₂) * (Nat.totient q : ℂ) else 0) =
                  ∑ a ∈ Finset.range q, ∑ n₁ ∈ S.filter (fun n => n % q = a),
                    ∑ n₂ ∈ S,
                      (if Nat.Coprime n₁ q ∧ n₁ % q = n₂ % q then
                        g n₁ * star (g n₂) * (Nat.totient q : ℂ) else 0) := by
              rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => n % q) (t := Finset.range q)]
              intro n₁ _
              exact Finset.mem_range.mpr (Nat.mod_lt n₁ (NeZero.pos q))
            rw [hfib, Finset.sum_filter]
            refine Finset.sum_congr rfl fun a _ => ?_
            split_ifs with ha
            · refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
              have hm1 : n₁ % q = a := (Finset.mem_filter.mp hn₁).2
              have hc1 : Nat.Coprime n₁ q := (hgcd_mod n₁).mp (hm1 ▸ ha)
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun n₂ _ => ?_
              rw [hm1]
              by_cases hm2 : n₂ % q = a
              · simp [hc1, hm2]
              · have hne : a ≠ n₂ % q := fun h => hm2 h.symm
                simp [hm2, hne]
            · refine Finset.sum_eq_zero fun n₁ hn₁ => ?_
              have hm1 : n₁ % q = a := (Finset.mem_filter.mp hn₁).2
              have hnc1 : ¬ Nat.Coprime n₁ q := fun hc => ha (hm1 ▸ (hgcd_mod n₁).mpr hc)
              refine Finset.sum_eq_zero fun n₂ _ => ?_
              simp [hnc1]
      _ = ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            ∑ n₁ ∈ S.filter (fun n => n % q = a),
              (∑ n₂ ∈ S.filter (fun n => n % q = a), g n₁ * star (g n₂)) * (Nat.totient q : ℂ) := by
            simp_rw [Finset.sum_mul]
  · -- Part (c): Möbius inversion + Cauchy-Schwarz
    intro d r _ S χ g w hr hw
    have hr0 : r ≠ 0 := by omega
    have hmob :
        ∑ n ∈ S.filter (fun n => Nat.Coprime n r), χ (n : ZMod d) * g n =
          ∑ e ∈ r.divisors, (ArithmeticFunction.moebius e : ℂ) *
            ∑ n ∈ S.filter (fun n => e ∣ n), χ (n : ZMod d) * g n := by
      have hterm : ∀ n ∈ S,
          (if Nat.Coprime n r then χ (n : ZMod d) * g n else 0) =
            ∑ e ∈ r.divisors,
              (if e ∣ n then (ArithmeticFunction.moebius e : ℂ) * (χ (n : ZMod d) * g n) else 0) := by
        intro n _
        have hgcd_pos : 0 < Nat.gcd n r := Nat.gcd_pos_of_pos_right n (by omega)
        have hsum_mu :
            (∑ e ∈ (Nat.gcd n r).divisors, (ArithmeticFunction.moebius e : ℂ)) =
              if Nat.gcd n r = 1 then (1 : ℂ) else 0 := by
          have hz : ∑ e ∈ (Nat.gcd n r).divisors, ArithmeticFunction.moebius e =
              if Nat.gcd n r = 1 then (1 : ℤ) else 0 := by
            have h := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) (Nat.gcd n r)
            rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
            exact h
          have hcast := congrArg (fun z : ℤ => (z : ℂ)) hz
          simpa using hcast
        have hsub : (Nat.gcd n r).divisors ⊆ r.divisors :=
          Nat.divisors_subset_of_dvd hr0 (Nat.gcd_dvd_right n r)
        have heq_sum :
            ∑ e ∈ r.divisors, (if e ∣ n then (ArithmeticFunction.moebius e : ℂ) else 0) =
              ∑ e ∈ (Nat.gcd n r).divisors, (ArithmeticFunction.moebius e : ℂ) := by
          rw [← Finset.sum_filter]
          congr 1
          ext e
          simp only [Finset.mem_filter, Nat.mem_divisors, hr0, hgcd_pos.ne', ne_eq,
            not_false_eq_true, Nat.dvd_gcd_iff, and_true]
          exact and_comm
        calc
          (if Nat.Coprime n r then χ (n : ZMod d) * g n else 0)
              = (if Nat.gcd n r = 1 then (1 : ℂ) else 0) * (χ (n : ZMod d) * g n) := by
                simp [Nat.Coprime]
          _ = (∑ e ∈ (Nat.gcd n r).divisors, (ArithmeticFunction.moebius e : ℂ)) *
                (χ (n : ZMod d) * g n) := by rw [hsum_mu]
          _ = (∑ e ∈ r.divisors, (if e ∣ n then (ArithmeticFunction.moebius e : ℂ) else 0)) *
                (χ (n : ZMod d) * g n) := by rw [heq_sum]
          _ = ∑ e ∈ r.divisors,
                (if e ∣ n then (ArithmeticFunction.moebius e : ℂ) * (χ (n : ZMod d) * g n) else 0) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      rw [Finset.sum_filter]
      calc
        ∑ n ∈ S, (if Nat.Coprime n r then χ (n : ZMod d) * g n else 0)
            = ∑ n ∈ S, ∑ e ∈ r.divisors,
                (if e ∣ n then (ArithmeticFunction.moebius e : ℂ) * (χ (n : ZMod d) * g n) else 0) :=
              Finset.sum_congr rfl hterm
        _ = ∑ e ∈ r.divisors, ∑ n ∈ S,
              (if e ∣ n then (ArithmeticFunction.moebius e : ℂ) * (χ (n : ZMod d) * g n) else 0) :=
              Finset.sum_comm
        _ = ∑ e ∈ r.divisors, (ArithmeticFunction.moebius e : ℂ) *
              ∑ n ∈ S.filter (fun n => e ∣ n), χ (n : ZMod d) * g n := by
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [Finset.sum_filter, Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
    have hmu_le : ∀ e : ℕ, ‖(ArithmeticFunction.moebius e : ℂ)‖ ≤ 1 := by
      intro e
      rw [Complex.norm_intCast]
      have : |ArithmeticFunction.moebius e| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
      exact_mod_cast this
    have htri :
        ‖∑ n ∈ S.filter (fun n => Nat.Coprime n r), χ (n : ZMod d) * g n‖ ≤
          ∑ e ∈ r.divisors, ‖∑ n ∈ S.filter (fun n => e ∣ n), χ (n : ZMod d) * g n‖ := by
      rw [hmob]
      calc
        ‖∑ e ∈ r.divisors, (ArithmeticFunction.moebius e : ℂ) *
            ∑ n ∈ S.filter (fun n => e ∣ n), χ (n : ZMod d) * g n‖
            ≤ ∑ e ∈ r.divisors, ‖(ArithmeticFunction.moebius e : ℂ) *
                ∑ n ∈ S.filter (fun n => e ∣ n), χ (n : ZMod d) * g n‖ := norm_sum_le _ _
        _ = ∑ e ∈ r.divisors, ‖(ArithmeticFunction.moebius e : ℂ)‖ *
              ‖∑ n ∈ S.filter (fun n => e ∣ n), χ (n : ZMod d) * g n‖ := by
              refine Finset.sum_congr rfl fun e _ => norm_mul _ _
        _ ≤ ∑ e ∈ r.divisors, 1 * ‖∑ n ∈ S.filter (fun n => e ∣ n), χ (n : ZMod d) * g n‖ :=
              Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hmu_le e) (norm_nonneg _)
        _ = ∑ e ∈ r.divisors, ‖∑ n ∈ S.filter (fun n => e ∣ n), χ (n : ZMod d) * g n‖ := by simp
    have hcs_prep :
        ∑ e ∈ r.divisors, ‖∑ n ∈ S.filter (fun n => e ∣ n), χ (n : ZMod d) * g n‖ =
          ∑ e ∈ r.divisors, Real.sqrt (w e) *
            ((Real.sqrt (w e))⁻¹ * ‖∑ n ∈ S.filter (fun n => e ∣ n), χ (n : ZMod d) * g n‖) := by
      refine Finset.sum_congr rfl fun e he => ?_
      have hpos : 0 < Real.sqrt (w e) := Real.sqrt_pos.mpr (hw e he)
      field_simp [hpos.ne']
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq r.divisors
      (fun e => Real.sqrt (w e))
      (fun e => (Real.sqrt (w e))⁻¹ * ‖∑ n ∈ S.filter (fun n => e ∣ n), χ (n : ZMod d) * g n‖)
    have hsq1 : ∑ e ∈ r.divisors, Real.sqrt (w e) ^ 2 = ∑ e ∈ r.divisors, w e := by
      refine Finset.sum_congr rfl fun e he => Real.sq_sqrt (hw e he).le
    have hsq2 :
        ∑ e ∈ r.divisors,
          ((Real.sqrt (w e))⁻¹ * ‖∑ n ∈ S.filter (fun n => e ∣ n), χ (n : ZMod d) * g n‖) ^ 2 =
          ∑ e ∈ r.divisors, (w e)⁻¹ * ‖∑ n ∈ S.filter (fun n => e ∣ n), χ (n : ZMod d) * g n‖ ^ 2 := by
      refine Finset.sum_congr rfl fun e he => ?_
      rw [mul_pow, inv_pow, Real.sq_sqrt (hw e he).le]
    rw [hsq1, hsq2] at hcs
    calc
      ‖∑ n ∈ S.filter (fun n => Nat.Coprime n r), χ (n : ZMod d) * g n‖ ^ 2
          ≤ (∑ e ∈ r.divisors, ‖∑ n ∈ S.filter (fun n => e ∣ n), χ (n : ZMod d) * g n‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ = (∑ e ∈ r.divisors, Real.sqrt (w e) *
            ((Real.sqrt (w e))⁻¹ * ‖∑ n ∈ S.filter (fun n => e ∣ n), χ (n : ZMod d) * g n‖)) ^ 2 := by
            rw [hcs_prep]
      _ ≤ (∑ e ∈ r.divisors, w e) *
            ∑ e ∈ r.divisors,
              (w e)⁻¹ * ‖∑ n ∈ S.filter (fun n => e ∣ n), χ (n : ZMod d) * g n‖ ^ 2 := hcs
