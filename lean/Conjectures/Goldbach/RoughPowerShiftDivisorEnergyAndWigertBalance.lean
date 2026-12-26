import Mathlib

theorem Conjectures.Goldbach.RoughPowerShiftDivisorEnergyAndWigertBalance : (by
  classical
  exact
    (∀ (r d a b : ℕ), 2 ≤ r → 1 ≤ d → 1 ≤ a → 1 ≤ b →
      (a + d) ^ r - a ^ r = (b + d) ^ r - b ^ r → a = b) ∧
    (∀ (r M Dmax : ℕ) (S : Finset ℕ),
      2 ≤ r → 1 ≤ M → S ⊆ Finset.Icc 1 M →
      (∀ k ∈ Finset.Icc 1 (M ^ r), (Nat.divisors k).card ≤ Dmax) →
      ((S ×ˢ S ×ˢ S ×ˢ S).filter
        (fun t => t.1 ^ r + t.2.1 ^ r = t.2.2.1 ^ r + t.2.2.2 ^ r)).card ≤
        S.card ^ 2 * (1 + Dmax)) ∧
    (∀ c : ℝ, 0 < c →
      c * Real.log (2 * Real.exp 1 / c) - 2 * Real.log 2 * c =
        c * Real.log (Real.exp 1 / (2 * c)) ∧
      c * Real.log (Real.exp 1 / (2 * c)) ≤ (1 : ℝ) / 2) ∧
    ((1 : ℝ) / 2 * Real.log (Real.exp 1 / (2 * ((1 : ℝ) / 2))) = (1 : ℝ) / 2)) := by
  classical
  have hshift_lt : ∀ r d a b : ℕ, 2 ≤ r → 1 ≤ d → a < b →
      (a + d) ^ r - a ^ r < (b + d) ^ r - b ^ r := by
    intro r d a b hr hd hab
    induction r, hr using Nat.le_induction with
    | base =>
      have h1 : (a + d) ^ 2 - a ^ 2 = 2 * a * d + d ^ 2 := by
        have : (a + d) ^ 2 = a ^ 2 + (2 * a * d + d ^ 2) := by ring
        omega
      have h2 : (b + d) ^ 2 - b ^ 2 = 2 * b * d + d ^ 2 := by
        have : (b + d) ^ 2 = b ^ 2 + (2 * b * d + d ^ 2) := by ring
        omega
      rw [h1, h2]
      nlinarith
    | succ r hr ih =>
      have hrec : ∀ x : ℕ, (x + d) ^ (r + 1) - x ^ (r + 1) =
          (x + d) * ((x + d) ^ r - x ^ r) + d * x ^ r := by
        intro x
        have hx : x ^ r ≤ (x + d) ^ r := Nat.pow_le_pow_left (by omega) r
        have hstep : (x + d) ^ (r + 1) = x ^ (r + 1) +
            ((x + d) * ((x + d) ^ r - x ^ r) + d * x ^ r) := by
          have : (x + d) ^ r = x ^ r + ((x + d) ^ r - x ^ r) := by omega
          calc
            (x + d) ^ (r + 1) = (x + d) * (x + d) ^ r := by ring
            _ = (x + d) * (x ^ r + ((x + d) ^ r - x ^ r)) := by nth_rw 1 [this]
            _ = x ^ (r + 1) + ((x + d) * ((x + d) ^ r - x ^ r) + d * x ^ r) := by ring
        omega
      rw [hrec a, hrec b]
      have hpow : a ^ r ≤ b ^ r := Nat.pow_le_pow_left hab.le r
      nlinarith
  have h1 : ∀ (r d a b : ℕ), 2 ≤ r → 1 ≤ d → 1 ≤ a → 1 ≤ b →
      (a + d) ^ r - a ^ r = (b + d) ^ r - b ^ r → a = b := by
    intro r d a b hr hd _ _ heq
    rcases lt_trichotomy a b with h | h | h
    · exact absurd heq (ne_of_lt (hshift_lt r d a b hr hd h))
    · exact h
    · exact absurd heq.symm (ne_of_lt (hshift_lt r d b a hr hd h))
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro r M Dmax S hr hM hS hdiv
    set T := (S ×ˢ S ×ˢ S ×ˢ S).filter
      (fun t => t.1 ^ r + t.2.1 ^ r = t.2.2.1 ^ r + t.2.2.2 ^ r)
    set Teq := T.filter (fun t => t.1 = t.2.2.1)
    set Tne := T.filter (fun t => t.1 ≠ t.2.2.1)
    have hsplit : T.card = Teq.card + Tne.card := by
      have := Finset.card_filter_add_card_filter_not (s := T) (p := fun t => t.1 = t.2.2.1)
      simpa [Teq, Tne] using this.symm
    have hTeq : Teq.card ≤ S.card ^ 2 := by
      calc Teq.card
          ≤ (S ×ˢ S).card := by
            refine Finset.card_le_card_of_injOn (fun t => (t.1, t.2.1)) ?_ ?_
            · intro t ht
              have ht' := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
              simp only [Finset.mem_coe, Finset.mem_product] at ht' ⊢
              exact ⟨ht'.1, ht'.2.1⟩
            · intro t₁ ht₁ t₂ ht₂ heq
              have h1eq : t₁.1 = t₁.2.2.1 := (Finset.mem_filter.mp ht₁).2
              have h2eq : t₂.1 = t₂.2.2.1 := (Finset.mem_filter.mp ht₂).2
              have hsum1 : t₁.1 ^ r + t₁.2.1 ^ r = t₁.2.2.1 ^ r + t₁.2.2.2 ^ r :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).2
              have hsum2 : t₂.1 ^ r + t₂.2.1 ^ r = t₂.2.2.1 ^ r + t₂.2.2.2 ^ r :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).2
              dsimp only at heq
              have ⟨hfst, hsnd⟩ := Prod.mk.inj heq
              have hpow1 : t₁.2.1 ^ r = t₁.2.2.2 ^ r := by rw [h1eq] at hsum1; omega
              have hpow2 : t₂.2.1 ^ r = t₂.2.2.2 ^ r := by rw [h2eq] at hsum2; omega
              have hb1 : t₁.2.1 = t₁.2.2.2 := Nat.pow_left_injective (by omega) hpow1
              have hb2 : t₂.2.1 = t₂.2.2.2 := Nat.pow_left_injective (by omega) hpow2
              rcases t₁ with ⟨a1, b1, c1, d1⟩
              rcases t₂ with ⟨a2, b2, c2, d2⟩
              simp_all
        _ = S.card ^ 2 := by rw [Finset.card_product, sq]
    have hTne : Tne.card ≤ S.card ^ 2 * Dmax := by
      have hmaps : ∀ t ∈ Tne, (t.1, t.2.2.1) ∈ S ×ˢ S := by
        intro t ht
        have ht' := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
        simp only [Finset.mem_product] at ht' ⊢
        exact ⟨ht'.1, ht'.2.2.1⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      calc ∑ p ∈ S ×ˢ S, (Tne.filter (fun t => (t.1, t.2.2.1) = p)).card
          ≤ ∑ _p ∈ S ×ˢ S, Dmax := by
            refine Finset.sum_le_sum ?_
            intro p hp
            by_cases hpeq : p.1 = p.2
            · have hempty : Tne.filter (fun t => (t.1, t.2.2.1) = p) = ∅ := by
                ext t
                simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                intro ht hp'
                have hne : t.1 ≠ t.2.2.1 := (Finset.mem_filter.mp ht).2
                have : t.1 = p.1 := congrArg Prod.fst hp'
                have : t.2.2.1 = p.2 := congrArg Prod.snd hp'
                omega
              simp [hempty]
            · have hp1 : p.1 ∈ Finset.Icc 1 M := hS (Finset.mem_product.mp hp).1
              have hp2 : p.2 ∈ Finset.Icc 1 M := hS (Finset.mem_product.mp hp).2
              simp only [Finset.mem_Icc] at hp1 hp2
              set k := max (p.1 ^ r) (p.2 ^ r) - min (p.1 ^ r) (p.2 ^ r)
              have hk_mem : k ∈ Finset.Icc 1 (M ^ r) := by
                simp only [Finset.mem_Icc]
                have hm1 : p.1 ^ r ≤ M ^ r := Nat.pow_le_pow_left hp1.2 r
                have hm2 : p.2 ^ r ≤ M ^ r := Nat.pow_le_pow_left hp2.2 r
                constructor
                · rcases lt_or_gt_of_ne hpeq with hlt | hgt
                  · have hplt : p.1 ^ r < p.2 ^ r := Nat.pow_lt_pow_left hlt (by omega)
                    change 1 ≤ max (p.1 ^ r) (p.2 ^ r) - min (p.1 ^ r) (p.2 ^ r)
                    rw [max_eq_right hplt.le, min_eq_left hplt.le]; omega
                  · have hpgt : p.2 ^ r < p.1 ^ r := Nat.pow_lt_pow_left hgt (by omega)
                    change 1 ≤ max (p.1 ^ r) (p.2 ^ r) - min (p.1 ^ r) (p.2 ^ r)
                    rw [max_eq_left hpgt.le, min_eq_right hpgt.le]; omega
                · exact (Nat.sub_le _ _).trans (max_le hm1 hm2)
              have hk_pos : 0 < k := (Finset.mem_Icc.mp hk_mem).1
              have hcard_le : (Tne.filter (fun t => (t.1, t.2.2.1) = p)).card ≤
                  (Nat.divisors k).card := by
                refine Finset.card_le_card_of_injOn
                  (fun t => max t.2.1 t.2.2.2 - min t.2.1 t.2.2.2) ?_ ?_
                · intro t ht
                  have ht_tne := (Finset.mem_filter.mp ht).1
                  have hp' := (Finset.mem_filter.mp ht).2
                  have hsum : t.1 ^ r + t.2.1 ^ r = t.2.2.1 ^ r + t.2.2.2 ^ r :=
                    (Finset.mem_filter.mp (Finset.mem_filter.mp ht_tne).1).2
                  have ha : t.1 = p.1 := congrArg Prod.fst hp'
                  have hc : t.2.2.1 = p.2 := congrArg Prod.snd hp'
                  rw [ha, hc] at hsum
                  dsimp only
                  rw [Finset.mem_coe, Nat.mem_divisors]
                  refine ⟨?_, hk_pos.ne'⟩
                  rcases lt_or_gt_of_ne hpeq with hlt | hgt
                  · have hplt : p.1 ^ r < p.2 ^ r := Nat.pow_lt_pow_left hlt (by omega)
                    have hbgt : t.2.2.2 ^ r < t.2.1 ^ r := by omega
                    have hbd : t.2.2.2 < t.2.1 := by
                      by_contra hnot
                      have := Nat.pow_le_pow_left (Nat.le_of_not_lt hnot) r
                      omega
                    have hkeq : k = t.2.1 ^ r - t.2.2.2 ^ r := by
                      change max (p.1 ^ r) (p.2 ^ r) - min (p.1 ^ r) (p.2 ^ r) = _
                      rw [max_eq_right hplt.le, min_eq_left hplt.le]; omega
                    rw [max_eq_left hbd.le, min_eq_right hbd.le, hkeq]
                    exact Nat.sub_dvd_pow_sub_pow t.2.1 t.2.2.2 r
                  · have hpgt : p.2 ^ r < p.1 ^ r := Nat.pow_lt_pow_left hgt (by omega)
                    have hblt : t.2.1 ^ r < t.2.2.2 ^ r := by omega
                    have hbd : t.2.1 < t.2.2.2 := by
                      by_contra hnot
                      have := Nat.pow_le_pow_left (Nat.le_of_not_lt hnot) r
                      omega
                    have hkeq : k = t.2.2.2 ^ r - t.2.1 ^ r := by
                      change max (p.1 ^ r) (p.2 ^ r) - min (p.1 ^ r) (p.2 ^ r) = _
                      rw [max_eq_left hpgt.le, min_eq_right hpgt.le]; omega
                    rw [max_eq_right hbd.le, min_eq_left hbd.le, hkeq]
                    exact Nat.sub_dvd_pow_sub_pow t.2.2.2 t.2.1 r
                · intro t₁ ht₁ t₂ ht₂ hdeq
                  have h1_prod := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).1).1
                  have h2_prod := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).1).1
                  simp only [Finset.mem_product] at h1_prod h2_prod
                  have hb1_pos : 1 ≤ t₁.2.1 := (Finset.mem_Icc.mp (hS h1_prod.2.1)).1
                  have hd1_pos : 1 ≤ t₁.2.2.2 := (Finset.mem_Icc.mp (hS h1_prod.2.2.2)).1
                  have hb2_pos : 1 ≤ t₂.2.1 := (Finset.mem_Icc.mp (hS h2_prod.2.1)).1
                  have hd2_pos : 1 ≤ t₂.2.2.2 := (Finset.mem_Icc.mp (hS h2_prod.2.2.2)).1
                  have hp1' := (Finset.mem_filter.mp ht₁).2
                  have hp2' := (Finset.mem_filter.mp ht₂).2
                  have ha1 : t₁.1 = p.1 := congrArg Prod.fst hp1'
                  have hc1 : t₁.2.2.1 = p.2 := congrArg Prod.snd hp1'
                  have ha2 : t₂.1 = p.1 := congrArg Prod.fst hp2'
                  have hc2 : t₂.2.2.1 = p.2 := congrArg Prod.snd hp2'
                  have hsum1 : t₁.1 ^ r + t₁.2.1 ^ r = t₁.2.2.1 ^ r + t₁.2.2.2 ^ r :=
                    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).1).2
                  have hsum2 : t₂.1 ^ r + t₂.2.1 ^ r = t₂.2.2.1 ^ r + t₂.2.2.2 ^ r :=
                    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).1).2
                  rw [ha1, hc1] at hsum1
                  rw [ha2, hc2] at hsum2
                  rcases lt_or_gt_of_ne hpeq with hlt | hgt
                  · have hplt : p.1 ^ r < p.2 ^ r := Nat.pow_lt_pow_left hlt (by omega)
                    have hbd1 : t₁.2.2.2 < t₁.2.1 := by
                      by_contra hnot
                      have := Nat.pow_le_pow_left (Nat.le_of_not_lt hnot) r; omega
                    have hbd2 : t₂.2.2.2 < t₂.2.1 := by
                      by_contra hnot
                      have := Nat.pow_le_pow_left (Nat.le_of_not_lt hnot) r; omega
                    dsimp only at hdeq
                    rw [max_eq_left hbd1.le, min_eq_right hbd1.le,
                        max_eq_left hbd2.le, min_eq_right hbd2.le] at hdeq
                    set δ := t₁.2.1 - t₁.2.2.2
                    have hδ : 1 ≤ δ := by omega
                    have h1eq : t₁.2.1 = t₁.2.2.2 + δ := by omega
                    have h2eq : t₂.2.1 = t₂.2.2.2 + δ := by omega
                    have hdiff : (t₁.2.2.2 + δ) ^ r - t₁.2.2.2 ^ r =
                        (t₂.2.2.2 + δ) ^ r - t₂.2.2.2 ^ r := by
                      rw [← h1eq, ← h2eq]; omega
                    have hd_eq : t₁.2.2.2 = t₂.2.2.2 := h1 r δ t₁.2.2.2 t₂.2.2.2 hr hδ hd1_pos hd2_pos hdiff
                    have hb_eq : t₁.2.1 = t₂.2.1 := by omega
                    exact Prod.ext (ha1.trans ha2.symm) (Prod.ext hb_eq (Prod.ext (hc1.trans hc2.symm) hd_eq))
                  · have hpgt : p.2 ^ r < p.1 ^ r := Nat.pow_lt_pow_left hgt (by omega)
                    have hbd1 : t₁.2.1 < t₁.2.2.2 := by
                      by_contra hnot
                      have := Nat.pow_le_pow_left (Nat.le_of_not_lt hnot) r; omega
                    have hbd2 : t₂.2.1 < t₂.2.2.2 := by
                      by_contra hnot
                      have := Nat.pow_le_pow_left (Nat.le_of_not_lt hnot) r; omega
                    dsimp only at hdeq
                    rw [max_eq_right hbd1.le, min_eq_left hbd1.le,
                        max_eq_right hbd2.le, min_eq_left hbd2.le] at hdeq
                    set δ := t₁.2.2.2 - t₁.2.1
                    have hδ : 1 ≤ δ := by omega
                    have h1eq : t₁.2.2.2 = t₁.2.1 + δ := by omega
                    have h2eq : t₂.2.2.2 = t₂.2.1 + δ := by omega
                    have hdiff : (t₁.2.1 + δ) ^ r - t₁.2.1 ^ r =
                        (t₂.2.1 + δ) ^ r - t₂.2.1 ^ r := by
                      rw [← h1eq, ← h2eq]; omega
                    have hb_eq : t₁.2.1 = t₂.2.1 := h1 r δ t₁.2.1 t₂.2.1 hr hδ hb1_pos hb2_pos hdiff
                    have hd_eq : t₁.2.2.2 = t₂.2.2.2 := by omega
                    exact Prod.ext (ha1.trans ha2.symm) (Prod.ext hb_eq (Prod.ext (hc1.trans hc2.symm) hd_eq))
              exact hcard_le.trans (hdiv k hk_mem)
        _ = S.card ^ 2 * Dmax := by rw [Finset.sum_const, Finset.card_product, smul_eq_mul, sq]
    rw [hsplit]
    calc Teq.card + Tne.card
        ≤ S.card ^ 2 + S.card ^ 2 * Dmax := Nat.add_le_add hTeq hTne
      _ = S.card ^ 2 * (1 + Dmax) := by ring
  · intro c hc
    constructor
    · rw [Real.log_div (by positivity) hc.ne', Real.log_mul (by norm_num) (by positivity),
          Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hc.ne',
          Real.log_exp]
      ring
    · have hlog : Real.log (Real.exp 1 / (2 * c)) = 1 + Real.log (1 / (2 * c)) := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_exp,
            Real.log_div (by norm_num) (by positivity), Real.log_one]
        ring
      have hle : Real.log (1 / (2 * c)) ≤ 1 / (2 * c) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [hlog]
      have : c * (1 + Real.log (1 / (2 * c))) ≤ c * (1 / (2 * c)) := by nlinarith
      calc c * (1 + Real.log (1 / (2 * c)))
          ≤ c * (1 / (2 * c)) := this
        _ = 1 / 2 := by field_simp
  · norm_num [Real.log_exp]
