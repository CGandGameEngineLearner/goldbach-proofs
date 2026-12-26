import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Uniform

/- Adapted for the quarter exponent from BH04.ElemSym by @kyndexx
   (commit be9ab8b43, Apache 2.0). -/
noncomputable section
namespace Quarter
open BH04 Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

lemma saw_quarter {u : ℝ} (hu : 0 ≤ u) :
    |(⌊u⌋₊ : ℝ) - u| ≤ u ^ ((1:ℝ)/4) := by
  by_cases h1 : u ≤ 1
  · by_cases heq : u = 1
    · subst heq; simp
    · have hfl : ⌊u⌋₊ = 0 := Nat.floor_eq_zero.mpr (lt_of_le_of_ne h1 heq)
      rw [hfl, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hu]
      by_cases hu0 : u = 0
      · subst hu0; norm_num
      · have hpos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
        simpa using Real.rpow_le_rpow_of_exponent_ge hpos h1 (by norm_num : (1:ℝ)/4 ≤ 1)
  · push Not at h1
    have hfl_le : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu
    have hlt_fl : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
    have hab : |(⌊u⌋₊ : ℝ) - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact hab.trans (Real.one_le_rpow h1.le (by norm_num))

lemma B_lr_tail_quarter {E : Type*} [Fintype E] [DecidableEq E]
    {m : E → ℕ} {sgn q : E → ℝ} {ω : E → Bool} {N0 M y : ℝ} {D0 : ℕ}
    (hN0 : 1 ≤ N0) (hm : ∀ e, N0 ≤ (m e : ℝ)) (hsgn : ∀ e, |sgn e| = 1)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    (hM_nn : 0 ≤ M)
    (hcard_ω : ((Finset.univ.filter (fun e => ω e = true)).card : ℝ) ≤ 3 * M)
    (hsum_q : ∑ e : E, q e ≤ 3 * M)
    (hD0 : 72 * M / N0 ^ ((1:ℝ)/4) ≤ (D0 : ℝ) / 4)
    (hy : 0 ≤ y) :
    |∑ l ∈ Finset.range (Fintype.card E + 1),
      ∑ r ∈ Finset.range (Fintype.card E + 1 - l),
        if D0 ≤ l + r then B_lr m sgn q ω l r y else 0| ≤
      2 * y ^ ((1:ℝ)/4) * (1 / 4 : ℝ) ^ D0 := by
  have hN0_pos : 0 < N0 := by linarith
  have hwt_sum : ∑ e : E, (|etaE q e ω| + q e) / (m e : ℝ) ^ ((1:ℝ)/4) ≤
      9 * M / N0 ^ ((1:ℝ)/4) := by
    have hpt : ∀ e : E, (|etaE q e ω| + q e) / (m e : ℝ) ^ ((1:ℝ)/4) ≤
        ((if ω e then (1:ℝ) else 0) + 2 * q e) / N0 ^ ((1:ℝ)/4) := fun e => by
      have hnum : |etaE q e ω| + q e ≤ (if ω e then (1:ℝ) else 0) + 2 * q e := by
        unfold etaE; cases ω e
        · simp [abs_of_nonneg (hq e).1]; linarith
        · simp [abs_of_nonneg (by linarith [(hq e).2] : 0 ≤ 1 - q e)]; linarith [(hq e).1]
      have hden : N0 ^ ((1:ℝ)/4) ≤ (m e : ℝ) ^ ((1:ℝ)/4) :=
        Real.rpow_le_rpow hN0_pos.le (hm e) (by norm_num)
      have hnn_n : 0 ≤ (if ω e then (1:ℝ) else 0) + 2 * q e := by
        cases ω e <;> simp <;> linarith [(hq e).1]
      exact div_le_div₀ hnn_n hnum (by positivity) hden
    calc ∑ e : E, (|etaE q e ω| + q e) / (m e : ℝ) ^ ((1:ℝ)/4)
        ≤ ∑ e : E, ((if ω e then (1:ℝ) else 0) + 2 * q e) / N0 ^ ((1:ℝ)/4) := Finset.sum_le_sum fun e _ => hpt e
      _ = ((∑ e : E, if ω e then (1:ℝ) else 0) + 2 * ∑ e : E, q e) / N0 ^ ((1:ℝ)/4) := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (3 * M + 2 * (3 * M)) / N0 ^ ((1:ℝ)/4) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          have hc : ∑ e : E, (if ω e then (1:ℝ) else 0) = ((Finset.univ.filter (fun e => ω e = true)).card : ℝ) := by
            simp [Finset.sum_boole]
          linarith
      _ = 9 * M / N0 ^ ((1:ℝ)/4) := by ring
  have hB_abs : ∀ l r : ℕ, |B_lr m sgn q ω l r y| ≤
      y ^ ((1:ℝ)/4) * ∑ T ∈ (Finset.univ : Finset E).powersetCard (l + r),
        ∏ e ∈ T, ((|etaE q e ω| + q e) / (m e : ℝ) ^ ((1:ℝ)/4)) := fun l r => by
    unfold B_lr R_EJ elemSymR
    have h1 : ∀ J ∈ (Finset.univ : Finset E).powersetCard l,
        |(∏ e ∈ J, (etaE q e ω * sgn e)) *
          ((∑ I ∈ (Finset.univ \ J).powersetCard r,
            (∏ e ∈ I, (q e * sgn e)) * (⌊y / ((J.prod m : ℕ) : ℝ) / ((I.prod m : ℕ) : ℝ)⌋₊ : ℝ)) -
          (y / ((J.prod m : ℕ) : ℝ)) * ∑ I ∈ (Finset.univ \ J).powersetCard r,
            ∏ e ∈ I, (q e * sgn e / (m e : ℝ)))| ≤
        y ^ ((1:ℝ)/4) * ∑ I ∈ (Finset.univ \ J).powersetCard r,
          (∏ e ∈ J, (|etaE q e ω| / (m e : ℝ) ^ ((1:ℝ)/4))) *
          (∏ e ∈ I, (q e / (m e : ℝ) ^ ((1:ℝ)/4))) := fun J _ => by
      have heq : (∏ e ∈ J, (etaE q e ω * sgn e)) *
            ((∑ I ∈ (Finset.univ \ J).powersetCard r,
              (∏ e ∈ I, (q e * sgn e)) * (⌊y / ((J.prod m : ℕ) : ℝ) / ((I.prod m : ℕ) : ℝ)⌋₊ : ℝ)) -
            (y / ((J.prod m : ℕ) : ℝ)) * ∑ I ∈ (Finset.univ \ J).powersetCard r,
              ∏ e ∈ I, (q e * sgn e / (m e : ℝ))) =
          ∑ I ∈ (Finset.univ \ J).powersetCard r,
            (∏ e ∈ J, (etaE q e ω * sgn e)) * (∏ e ∈ I, (q e * sgn e)) *
            ((⌊y / ((J.prod m : ℕ) : ℝ) / ((I.prod m : ℕ) : ℝ)⌋₊ : ℝ) -
              y / ((J.prod m : ℕ) : ℝ) / ((I.prod m : ℕ) : ℝ)) := by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.prod_div_distrib, Nat.cast_prod, Nat.cast_prod]
        field_simp
      rw [heq, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ => ?_)
      rw [abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
      have hJ_s : ∏ e ∈ J, |etaE q e ω * sgn e| = ∏ e ∈ J, |etaE q e ω| :=
        Finset.prod_congr rfl fun e _ => by rw [abs_mul, hsgn e, mul_one]
      have hI_s : ∏ e ∈ I, |q e * sgn e| = ∏ e ∈ I, q e :=
        Finset.prod_congr rfl fun e _ => by rw [abs_mul, hsgn e, mul_one, abs_of_nonneg (hq e).1]
      rw [hJ_s, hI_s]
      have hfl := saw_quarter (u := y / ((J.prod m : ℕ) : ℝ) / ((I.prod m : ℕ) : ℝ)) (by positivity)
      have hprod_rpow : ∀ (U : Finset E), (((U.prod m : ℕ) : ℝ)) ^ ((1:ℝ)/4) = ∏ e ∈ U, (m e : ℝ) ^ ((1:ℝ)/4) := fun U => by
        induction U using Finset.induction_on with
        | empty => simp
        | @insert a U ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul,
            Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]
      have hdiv_rpow : (y / ((J.prod m : ℕ) : ℝ) / ((I.prod m : ℕ) : ℝ)) ^ ((1:ℝ)/4) =
          y ^ ((1:ℝ)/4) * (∏ e ∈ J, ((m e : ℝ) ^ ((1:ℝ)/4))⁻¹) * (∏ e ∈ I, ((m e : ℝ) ^ ((1:ℝ)/4))⁻¹) := by
        rw [Real.div_rpow (by positivity) (by positivity), Real.div_rpow hy (by positivity),
          hprod_rpow J, hprod_rpow I, Finset.prod_inv_distrib, Finset.prod_inv_distrib]
        ring
      refine (mul_le_mul_of_nonneg_left hfl (mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _)
        (Finset.prod_nonneg fun e _ => (hq e).1))).trans_eq ?_
      rw [hdiv_rpow, Finset.prod_div_distrib, Finset.prod_div_distrib,
        Finset.prod_inv_distrib, Finset.prod_inv_distrib]
      ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h1).trans ?_)
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let w1 : E → ℝ := fun e => |etaE q e ω| / (m e : ℝ) ^ ((1:ℝ)/4)
    let w2 : E → ℝ := fun e => q e / (m e : ℝ) ^ ((1:ℝ)/4)
    have hprod_eq : ∀ T ∈ (Finset.univ : Finset E).powersetCard (l + r),
        ∑ J ∈ T.powerset, (∏ e ∈ J, w1 e) * (∏ e ∈ T \ J, w2 e) =
        ∏ e ∈ T, ((|etaE q e ω| + q e) / (m e : ℝ) ^ ((1:ℝ)/4)) := fun T _ => by
      have : (fun e => (|etaE q e ω| + q e) / (m e : ℝ) ^ ((1:ℝ)/4)) = (fun e => w1 e + w2 e) := by
        ext e; simp [w1, w2]; ring
      rw [this, Finset.prod_add]
    rw [← Finset.sum_congr rfl hprod_eq, Finset.sum_sigma', Finset.sum_sigma']
    have hinj : ∑ p ∈ (Finset.univ : Finset E).powersetCard l |>.sigma (fun J => (Finset.univ \ J).powersetCard r),
          (∏ e ∈ p.1, w1 e) * (∏ e ∈ p.2, w2 e) =
        ∑ p ∈ ((Finset.univ : Finset E).powersetCard (l + r) |>.sigma (fun T => T.powerset)).filter
            (fun p => p.2.card = l),
          (∏ e ∈ p.2, w1 e) * (∏ e ∈ p.1 \ p.2, w2 e) := by
      refine Finset.sum_bij (fun p _ => ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro ⟨J, I⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter,
          Finset.mem_powerset, Finset.subset_univ, true_and] at hp ⊢
        have hdisj : Disjoint J I := Finset.disjoint_of_subset_right hp.2.1 disjoint_sdiff_self_right
        refine ⟨⟨by rw [Finset.card_union_of_disjoint hdisj, hp.1, hp.2.2], Finset.subset_union_left⟩, hp.1⟩
      · intro ⟨J1, I1⟩ hp1 ⟨J2, I2⟩ hp2 heq
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hp1 hp2
        have hJ : J1 = J2 := eq_of_heq (Sigma.mk.inj heq).2
        have hU : J1 ∪ I1 = J2 ∪ I2 := congrArg Sigma.fst heq
        have hd1 : Disjoint J1 I1 := Finset.disjoint_of_subset_right hp1.2.1 disjoint_sdiff_self_right
        have hd2 : Disjoint J2 I2 := Finset.disjoint_of_subset_right hp2.2.1 disjoint_sdiff_self_right
        have hI : I1 = I2 := by
          rw [← Finset.union_sdiff_cancel_left hd1, hU, hJ, Finset.union_sdiff_cancel_left hd2]
        exact Sigma.ext hJ (heq_of_eq hI)
      · intro ⟨T, J⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter,
          Finset.mem_powerset, Finset.subset_univ, true_and] at hp ⊢
        refine ⟨⟨J, T \ J⟩, ⟨hp.2, Finset.sdiff_subset_sdiff (Finset.subset_univ T) (subset_refl J), ?_⟩, ?_⟩
        · rw [Finset.card_sdiff_of_subset hp.1.2, hp.1.1, hp.2]; omega
        · exact Sigma.ext (Finset.union_sdiff_of_subset hp.1.2) (heq_of_eq rfl)
      · intro ⟨J, I⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hp
        have hdisj : Disjoint J I := Finset.disjoint_of_subset_right hp.2.1 disjoint_sdiff_self_right
        dsimp only; rw [Finset.union_sdiff_cancel_left hdisj]
    calc _ = ∑ p ∈ ((Finset.univ : Finset E).powersetCard (l + r) |>.sigma (fun T => T.powerset)).filter
            (fun p => p.2.card = l), (∏ e ∈ p.2, w1 e) * (∏ e ∈ p.1 \ p.2, w2 e) := hinj
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          mul_nonneg (Finset.prod_nonneg fun _ _ => div_nonneg (abs_nonneg _) (by positivity))
            (Finset.prod_nonneg fun e _ => div_nonneg (hq e).1 (by positivity))
  have hsum_k : ∀ k : ℕ, D0 ≤ k →
      ∑ T ∈ (Finset.univ : Finset E).powersetCard k,
        ∏ e ∈ T, ((|etaE q e ω| + q e) / (m e : ℝ) ^ ((1:ℝ)/4)) ≤
      (1 / 8 : ℝ) ^ k := fun k hk => by
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hs := sum_prod_le_pow_div_fact (Finset.univ : Finset E)
        (fun e => (|etaE q e ω| + q e) / (m e : ℝ) ^ ((1:ℝ)/4))
        (fun e => div_nonneg (add_nonneg (abs_nonneg _) (hq e).1) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) k
      have hfac : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
        have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
            ∑ j ∈ Finset.range (k + 1), (k : ℝ) ^ j / (j.factorial : ℝ) :=
          Finset.single_le_sum (f := fun j : ℕ => (k : ℝ) ^ j / (j.factorial : ℝ))
            (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
        exact hterm.trans (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1))
      have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
      have hinv_fac : 1 / (k.factorial : ℝ) ≤ (Real.exp 1 / (k : ℝ)) ^ k := by
        rw [div_pow, ← Real.exp_nat_mul, mul_one,
          div_le_div_iff₀ (by exact_mod_cast Nat.factorial_pos k) (pow_pos hkpos k)]
        rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos k)] at hfac; linarith
      refine hs.trans ?_
      calc (∑ e : E, (|etaE q e ω| + q e) / (m e : ℝ) ^ ((1:ℝ)/4)) ^ k / (k.factorial : ℝ)
          ≤ (9 * M / N0 ^ ((1:ℝ)/4)) ^ k * (1 / (k.factorial : ℝ)) := by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => div_nonneg (add_nonneg (abs_nonneg _) (hq _).1) (by positivity)) hwt_sum k)
              (by positivity)
        _ ≤ (9 * M / N0 ^ ((1:ℝ)/4)) ^ k * (Real.exp 1 / (k : ℝ)) ^ k :=
            mul_le_mul_of_nonneg_left hinv_fac (by positivity)
        _ = (Real.exp 1 * (9 * M / N0 ^ ((1:ℝ)/4)) / (k : ℝ)) ^ k := by rw [← mul_pow]; congr 1; ring
        _ ≤ (1 / 8 : ℝ) ^ k := by
            refine pow_le_pow_left₀ (by positivity) ?_ k
            have hDk : (D0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            rw [div_le_iff₀ hkpos]
            have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
            have hM9 : 0 ≤ 9 * M / N0 ^ ((1:ℝ)/4) := by positivity
            have hA : Real.exp 1 * (9 * M / N0 ^ ((1:ℝ)/4)) ≤ 36 * M / N0 ^ ((1:ℝ)/4) := by
              calc _ ≤ 4 * (9 * M / N0 ^ ((1:ℝ)/4)) := mul_le_mul_of_nonneg_right he4 hM9
                _ = _ := by ring
            have hB : 36 * M / N0 ^ ((1:ℝ)/4) ≤ (D0 : ℝ) / 8 := by
              rw [show 36 * M / N0 ^ ((1:ℝ)/4) = (72 * M / N0 ^ ((1:ℝ)/4)) / 2 by ring]; linarith
            linarith
  have hreidx : ∑ l ∈ Finset.range (Fintype.card E + 1),
        ∑ r ∈ Finset.range (Fintype.card E + 1 - l),
          |if D0 ≤ l + r then B_lr m sgn q ω l r y else 0| ≤
      y ^ ((1:ℝ)/4) * ∑ k ∈ Finset.Icc D0 (Fintype.card E),
        (k + 1 : ℝ) * (1 / 8 : ℝ) ^ k := by
    have h1 : ∀ l r, |if D0 ≤ l + r then B_lr m sgn q ω l r y else 0| ≤
        if D0 ≤ l + r then y ^ ((1:ℝ)/4) * (1 / 8 : ℝ) ^ (l + r) else 0 := fun l r => by
      split_ifs with h
      · exact (hB_abs l r).trans (mul_le_mul_of_nonneg_left (hsum_k (l + r) h) (by positivity))
      · simp
    calc _ ≤ ∑ l ∈ Finset.range (Fintype.card E + 1),
            ∑ r ∈ Finset.range (Fintype.card E + 1 - l),
              (if D0 ≤ l + r then y ^ ((1:ℝ)/4) * (1 / 8 : ℝ) ^ (l + r) else 0) :=
          Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun r _ => h1 l r
      _ = ∑ p ∈ ((Finset.range (Fintype.card E + 1)).sigma fun l => Finset.range (Fintype.card E + 1 - l)).filter
              (fun p => D0 ≤ p.1 + p.2),
            y ^ ((1:ℝ)/4) * (1 / 8 : ℝ) ^ (p.1 + p.2) := by
          rw [Finset.sum_filter]
          exact Finset.sum_sigma' (Finset.range (Fintype.card E + 1))
            (fun l => Finset.range (Fintype.card E + 1 - l))
            (fun l r => if D0 ≤ l + r then y ^ ((1:ℝ)/4) * (1 / 8 : ℝ) ^ (l + r) else 0)
      _ = ∑ k ∈ Finset.Icc D0 (Fintype.card E),
            ∑ _l ∈ Finset.range (k + 1), y ^ ((1:ℝ)/4) * (1 / 8 : ℝ) ^ k := by
          rw [Finset.sum_sigma']
          refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
          · intro ⟨l, r⟩ hp
            simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
            exact ⟨⟨hp.2, by omega⟩, by omega⟩
          · intro ⟨l1, r1⟩ _ ⟨l2, r2⟩ _ heq
            dsimp only at heq
            have hs : l1 + r1 = l2 + r2 := congrArg Sigma.fst heq
            have hl : l1 = l2 := eq_of_heq (Sigma.mk.inj heq).2
            have hr : r1 = r2 := by omega
            subst hl; subst hr; rfl
          · intro ⟨k, l⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range, Finset.mem_filter] at hp ⊢
            refine ⟨⟨l, k - l⟩, ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩, ?_⟩
            exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
          · intro ⟨l, r⟩ _; rfl
      _ = y ^ ((1:ℝ)/4) * ∑ k ∈ Finset.Icc D0 (Fintype.card E), (k + 1 : ℝ) * (1 / 8 : ℝ) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by simp; ring
  have hgeom : ∑ k ∈ Finset.Icc D0 (Fintype.card E), (k + 1 : ℝ) * (1 / 8 : ℝ) ^ k ≤
      2 * (1 / 4 : ℝ) ^ D0 := by
    have hk_pow : ∀ k : ℕ, (k + 1 : ℝ) ≤ (2 : ℝ) ^ k := fun k => by
      induction k with
      | zero => norm_num
      | succ k ih => rw [pow_succ]; push_cast; linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := k)]
    have hstep1 : ∑ k ∈ Finset.Icc D0 (Fintype.card E), (k + 1 : ℝ) * (1 / 8 : ℝ) ^ k ≤
        ∑ k ∈ Finset.Icc D0 (Fintype.card E), (1 / 4 : ℝ) ^ k :=
      Finset.sum_le_sum fun k _ => by
        calc (k + 1 : ℝ) * (1 / 8 : ℝ) ^ k ≤ (2 : ℝ) ^ k * (1 / 8 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_right (hk_pow k) (by positivity)
          _ = (1 / 4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    have hsub : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 / 4 : ℝ) ^ (D0 + j) ≤ 2 * (1 / 4 : ℝ) ^ D0 := fun n => by
      have ht : ∑ j ∈ Finset.range n, (1 / 4 : ℝ) ^ (D0 + j) =
          (1 / 4 : ℝ) ^ D0 * ∑ j ∈ Finset.range n, (1 / 4 : ℝ) ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => pow_add _ _ _
      have hg : ∑ j ∈ Finset.range n, (1 / 4 : ℝ) ^ j ≤ 4 / 3 := by
        rw [geom_sum_eq (show (1/4 : ℝ) ≠ 1 by norm_num) n,
          show ((1 / 4 : ℝ) ^ n - 1) / (1 / 4 - 1) = (4 / 3) * (1 - (1 / 4 : ℝ) ^ n) by ring]
        have hnn : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
        linarith
      rw [ht]; nlinarith [show (0:ℝ) ≤ (1/4:ℝ)^D0 by positivity]
    refine hstep1.trans ?_
    by_cases hle : D0 ≤ Fintype.card E
    · have heq : ∑ k ∈ Finset.Icc D0 (Fintype.card E), (1 / 4 : ℝ) ^ k =
          ∑ j ∈ Finset.range (Fintype.card E + 1 - D0), (1 / 4 : ℝ) ^ (D0 + j) :=
        Finset.sum_bij (fun k _ => k - D0)
          (fun k hk => by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega)
          (fun k1 h1 k2 h2 heq => by simp only [Finset.mem_Icc] at h1 h2; omega)
          (fun j hj => by
            simp only [Finset.mem_range] at hj
            exact ⟨D0 + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun k hk => by simp only [Finset.mem_Icc] at hk; congr 1; omega)
      rw [heq]; exact hsub _
    · have hemp : Finset.Icc D0 (Fintype.card E) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]; positivity
  calc |∑ l ∈ Finset.range (Fintype.card E + 1),
        ∑ r ∈ Finset.range (Fintype.card E + 1 - l),
          if D0 ≤ l + r then B_lr m sgn q ω l r y else 0|
      ≤ ∑ l ∈ Finset.range (Fintype.card E + 1),
        ∑ r ∈ Finset.range (Fintype.card E + 1 - l),
          |if D0 ≤ l + r then B_lr m sgn q ω l r y else 0| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ y ^ ((1:ℝ)/4) * ∑ k ∈ Finset.Icc D0 (Fintype.card E), (k + 1 : ℝ) * (1 / 8 : ℝ) ^ k := hreidx
    _ ≤ y ^ ((1:ℝ)/4) * (2 * (1 / 4 : ℝ) ^ D0) := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 2 * y ^ ((1:ℝ)/4) * (1 / 4 : ℝ) ^ D0 := by ring

end Quarter
end
