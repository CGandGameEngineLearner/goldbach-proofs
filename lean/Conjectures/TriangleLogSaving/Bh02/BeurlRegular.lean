import Conjectures.TriangleLogSaving.Bh02.Factorization

noncomputable section
namespace Bh02Proof
open Complex Filter Topology MeasureTheory Set Finset

lemma ABeurl_count_bound {Q R : ℕ → Bool} {u δ C_Q : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hCQ : 0 < C_Q)
    (hdisj : ∀ k, R k = true → ¬ k.Prime)
    (hR2 : ∀ r, R r = true → 2 ≤ r)
    (hRsumm : ∀ σ : ℝ, 0 < σ → Summable (fun r : ℕ => if R r then (r : ℝ) ^ (-σ) else 0))
    (hu_eq : (∑' r : ℕ, if R r then -Real.log (1 - (r : ℝ)⁻¹) else 0) = u)
    (hα_bal : (∏' p : ℕ, if Q p then 1 - (p : ℝ)⁻¹ else 1) * Real.exp u = 1)
    (hQ_count : ∀ x : ℝ, 1 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, dOne Q n) -
        (∏' p : ℕ, if Q p then 1 - (p : ℝ)⁻¹ else 1) * x| ≤ C_Q * x ^ (1 / 5 - δ / 4)) :
    ∃ C_P : ℝ, 0 < C_P ∧ ∀ x : ℝ, 1 ≤ x →
      |ABeurl (PBeurl Q R) x - x| ≤ C_P * x ^ (1 / 5 - δ / 4) := by
  let αQ : ℝ := ∏' p : ℕ, if Q p then 1 - (p : ℝ)⁻¹ else 1
  let γ : ℝ := 1 / 5 - δ / 4
  have hγ0 : 0 < γ := by dsimp only [γ]; linarith
  have hγ1 : γ < 1 := by dsimp only [γ]; linarith
  have hα_pos : 0 < αQ := by
    by_contra hle; push Not at hle
    have : αQ * Real.exp u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos u).le
    linarith
  have hα_le1 : αQ ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hu_nn : 0 ≤ u := by
      rw [← hu_eq]; refine tsum_nonneg fun r => ?_
      by_cases hRr : R r = true
      · rw [ite_eq_left hRr]; have hr2 := hR2 r hRr
        have h1 : (r : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < r))
        exact neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) r)]))
      · simp [hRr]
    have h1 : 1 ≤ Real.exp u := Real.one_le_exp hu_nn
    nlinarith
  obtain ⟨hsR1, hLR1⟩ := LSeries_dSet_R hR2 hRsumm (s := (1 : ℂ)) (by norm_num)
  obtain ⟨hsRγ, _⟩ := LSeries_dSet_R hR2 hRsumm (s := (γ : ℂ)) (by simpa using hγ0)
  have hsum_R1 : Summable (fun m : ℕ => (dSet R m : ℝ) / (m : ℝ)) := by
    refine hsR1.norm.congr fun m => ?_
    rcases eq_or_ne m 0 with rfl | hm
    · simp [LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hm, norm_div, Complex.norm_natCast,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hm), Complex.one_re, Real.rpow_one]
  have htsum_R1 : (∑' m : ℕ, (dSet R m : ℝ) / (m : ℝ)) = Real.exp u := by
    have hLHS : LSeries (fun n => (dSet R n : ℂ)) (1 : ℂ) =
        ((∑' m : ℕ, (dSet R m : ℝ) / (m : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]; unfold LSeries; refine tsum_congr fun m => ?_
      rcases eq_or_ne m 0 with rfl | hm
      · simp [LSeries.term_zero]
      · rw [LSeries.term_of_ne_zero hm, Complex.cpow_one, Complex.ofReal_div, Complex.ofReal_natCast,
          Complex.ofReal_natCast]
    have hRHS : Complex.exp (∑' r : ℕ, if R r then -Complex.log (1 - (r : ℂ) ^ (-(1 : ℂ))) else 0) =
        ((Real.exp u : ℝ) : ℂ) := by
      rw [← hu_eq, Complex.ofReal_exp, Complex.ofReal_tsum]
      congr 1; refine tsum_congr fun r => ?_
      by_cases hRr : R r = true
      · rw [ite_eq_left hRr, ite_eq_left hRr]; have hr2 := hR2 r hRr
        have hpos : 0 < 1 - (r : ℝ)⁻¹ :=
          sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < r)))
        rw [Complex.cpow_neg_one, show (1 - (r : ℂ)⁻¹) = ((1 - (r : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_log hpos.le, Complex.ofReal_neg]
      · simp [hRr]
    rw [hLHS, hRHS] at hLR1
    exact Complex.ofReal_injective hLR1
  have hsum_Rγ : Summable (fun m : ℕ => (dSet R m : ℝ) * (m : ℝ) ^ (-γ)) := by
    refine hsRγ.norm.congr fun m => ?_
    rcases eq_or_ne m 0 with rfl | hm
    · simp [LSeries.term_zero, dSet, dBeurl]
    · rw [LSeries.term_of_ne_zero hm, norm_div, Complex.norm_natCast,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hm), Complex.ofReal_re,
        div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg m)]
  let E_R : ℝ := ∑' m : ℕ, (dSet R m : ℝ) * (m : ℝ) ^ (-γ)
  have hER_pos : 0 < E_R := by
    have hd1 : dSet R 1 = 1 := by simp [dSet, dBeurl]
    have h1 : (1 : ℝ) ≤ E_R := by
      calc (1 : ℝ) = (dSet R 1 : ℝ) * (1 : ℝ) ^ (-γ) := by simp [hd1]
        _ ≤ E_R := hsum_Rγ.le_tsum 1 fun _ _ => by positivity
    linarith
  refine ⟨(C_Q + 1) * E_R, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  set N := ⌊x⌋₊
  have hswap : ABeurl (PBeurl Q R) x =
      ∑ m ∈ Finset.Icc 1 N, (dSet R m : ℝ) * ∑ k ∈ Finset.Icc 1 ⌊x / (m : ℝ)⌋₊, dOne Q k := by
    unfold ABeurl
    have h1 : (∑ n ∈ Finset.Icc 1 N, (dBeurl (PBeurl Q R) n : ℝ)) =
        ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ n.divisors, dOne Q k * (dSet R (n / k) : ℝ) :=
      Finset.sum_congr rfl fun n hn =>
        dBeurl_union_eq_conv hdisj (by have := (Finset.mem_Icc.mp hn).1; omega)
    rw [h1, Finset.sum_sigma']
    have hbij : (∑ a ∈ (Finset.Icc 1 N).sigma (fun n => n.divisors),
          dOne Q a.2 * (dSet R (a.1 / a.2) : ℝ)) =
        ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N),
          (dSet R p.1 : ℝ) * dOne Q p.2 := by
      refine Finset.sum_bij (fun a _ => (a.1 / a.2, a.2)) ?_ ?_ ?_ ?_
      · rintro ⟨n, k⟩ hnk
        simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hnk
        have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos hnk.2.1 (by omega)
        have hq1 : 1 ≤ n / k := Nat.div_pos (Nat.le_of_dvd (by omega) hnk.2.1) hk1
        have hmul : n / k * k = n := Nat.div_mul_cancel hnk.2.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, ?_⟩,
          Finset.mem_Icc.mpr ⟨hk1, ?_⟩⟩, by dsimp only; omega⟩
        · calc n / k ≤ n / k * k := Nat.le_mul_of_pos_right _ hk1
            _ = n := hmul
            _ ≤ N := hnk.1.2
        · calc k ≤ n / k * k := Nat.le_mul_of_pos_left _ hq1
            _ = n := hmul
            _ ≤ N := hnk.1.2
      · rintro ⟨n1, k1⟩ h1 ⟨n2, k2⟩ h2 heq
        simp only [Prod.mk.injEq] at heq
        simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h1 h2
        have hn : n1 = n2 := by
          calc n1 = n1 / k1 * k1 := (Nat.div_mul_cancel h1.2.1).symm
            _ = n2 / k2 * k2 := by rw [heq.1, heq.2]
            _ = n2 := Nat.div_mul_cancel h2.2.1
        exact Sigma.ext hn (heq_of_eq heq.2)
      · rintro ⟨m, k⟩ hmk
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmk
        have hpos : 1 ≤ m * k := Nat.mul_pos hmk.1.1.1 hmk.1.2.1
        refine ⟨⟨m * k, k⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hmk.2⟩,
          Nat.mem_divisors.mpr ⟨dvd_mul_left k m, Nat.ne_of_gt hpos⟩⟩, ?_⟩
        ext
        · exact Nat.mul_div_cancel m hmk.1.2.1
        · rfl
      · rintro ⟨_, _⟩ _; exact mul_comm _ _
    rw [hbij, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hfl : ⌊x / (m : ℝ)⌋₊ = N / m := by
      have h1 : ∀ k : ℕ, k ≤ ⌊x / (m : ℝ)⌋₊ ↔ m * k ≤ N := fun k => by
        rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hm0, mul_comm (k : ℝ) (m : ℝ)]
        have : ((m * k : ℕ) : ℝ) = (m : ℝ) * (k : ℝ) := by push_cast; rfl
        rw [← this, ← Nat.le_floor_iff hx0.le]
      have h2 : ∀ k : ℕ, k ≤ N / m ↔ m * k ≤ N := fun k => by
        rw [Nat.le_div_iff_mul_le hm1, mul_comm]
      exact le_antisymm ((h2 _).mpr ((h1 _).mp le_rfl)) ((h1 _).mpr ((h2 _).mp le_rfl))
    rw [← Finset.sum_filter, Finset.mul_sum]
    have hfilt : (Finset.Icc 1 N).filter (fun k => m * k ≤ N) = Finset.Icc 1 ⌊x / (m : ℝ)⌋₊ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc, hfl, Nat.le_div_iff_mul_le hm1]
      constructor
      · rintro ⟨⟨hk1, _⟩, hmul⟩; exact ⟨hk1, by rwa [mul_comm]⟩
      · rintro ⟨hk1, hmul⟩; refine ⟨⟨hk1, ?_⟩, by rwa [mul_comm]⟩
        calc k = k * 1 := (mul_one k).symm
          _ ≤ k * m := Nat.mul_le_mul_left k hm1
          _ ≤ N := hmul
    rw [hfilt]
  have hmain : |ABeurl (PBeurl Q R) x - αQ * x * ∑ m ∈ Finset.Icc 1 N, (dSet R m : ℝ) / (m : ℝ)| ≤
      C_Q * E_R * x ^ γ := by
    rw [hswap, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ m ∈ Finset.Icc 1 N, C_Q * x ^ γ * ((dSet R m : ℝ) * (m : ℝ) ^ (-γ)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
          have hxm1 : 1 ≤ x / (m : ℝ) := (one_le_div hm0).mpr
            ((by exact_mod_cast (Finset.mem_Icc.mp hm).2 : (m : ℝ) ≤ (N : ℝ)).trans (Nat.floor_le hx0.le))
          rw [show (dSet R m : ℝ) * (∑ k ∈ Finset.Icc 1 ⌊x / (m : ℝ)⌋₊, dOne Q k) -
              αQ * x * ((dSet R m : ℝ) / (m : ℝ)) =
              (dSet R m : ℝ) * ((∑ k ∈ Finset.Icc 1 ⌊x / (m : ℝ)⌋₊, dOne Q k) - αQ * (x / (m : ℝ))) by ring,
            abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          calc _ ≤ (dSet R m : ℝ) * (C_Q * (x / (m : ℝ)) ^ γ) :=
                mul_le_mul_of_nonneg_left (hQ_count _ hxm1) (Nat.cast_nonneg _)
            _ = C_Q * x ^ γ * ((dSet R m : ℝ) * (m : ℝ) ^ (-γ)) := by
                rw [Real.div_rpow hx0.le hm0.le, div_eq_mul_inv, ← Real.rpow_neg hm0.le]; ring
      _ = C_Q * x ^ γ * ∑ m ∈ Finset.Icc 1 N, (dSet R m : ℝ) * (m : ℝ) ^ (-γ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C_Q * x ^ γ * E_R :=
          mul_le_mul_of_nonneg_left (hsum_Rγ.sum_le_tsum _ fun _ _ => by positivity) (by positivity)
      _ = C_Q * E_R * x ^ γ := by ring
  have htail : |αQ * x * ((∑' m : ℕ, (dSet R m : ℝ) / (m : ℝ)) -
      ∑ m ∈ Finset.Icc 1 N, (dSet R m : ℝ) / (m : ℝ))| ≤ E_R * x ^ γ := by
    have hsplit : (∑' m : ℕ, (dSet R m : ℝ) / (m : ℝ)) -
        ∑ m ∈ Finset.Icc 1 N, (dSet R m : ℝ) / (m : ℝ) =
        ∑' m : ℕ, (dSet R (m + (N + 1)) : ℝ) / ((m + (N + 1) : ℕ) : ℝ) := by
      have h1 := hsum_R1.sum_add_tsum_nat_add (N + 1)
      have h2 : (∑ m ∈ Finset.range (N + 1), (dSet R m : ℝ) / (m : ℝ)) =
          ∑ m ∈ Finset.Icc 1 N, (dSet R m : ℝ) / (m : ℝ) := by
        rw [show Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) by
          ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        simp [dSet, dBeurl]
      rw [h2] at h1; linarith
    rw [hsplit, abs_mul, abs_mul, abs_of_pos hα_pos, abs_of_pos hx0,
      abs_of_nonneg (tsum_nonneg fun _ => by positivity)]
    have hle_t : (∑' m : ℕ, (dSet R (m + (N + 1)) : ℝ) / ((m + (N + 1) : ℕ) : ℝ)) ≤ x ^ (γ - 1) * E_R := by
      have hpt : ∀ m : ℕ, (dSet R (m + (N + 1)) : ℝ) / ((m + (N + 1) : ℕ) : ℝ) ≤
          x ^ (γ - 1) * ((dSet R (m + (N + 1)) : ℝ) * ((m + (N + 1) : ℕ) : ℝ) ^ (-γ)) := fun m => by
        have hm0 : (0 : ℝ) < ((m + (N + 1) : ℕ) : ℝ) := by positivity
        have hxlt : x < ((m + (N + 1) : ℕ) : ℝ) := by
          have := Nat.lt_floor_add_one x; dsimp only [N]; push_cast; linarith
        have hinv : ((m + (N + 1) : ℕ) : ℝ)⁻¹ ≤ x ^ (γ - 1) * ((m + (N + 1) : ℕ) : ℝ) ^ (-γ) := by
          have h1 := Real.rpow_le_rpow_of_nonpos hx0 hxlt.le (by linarith : γ - 1 ≤ 0)
          calc ((m + (N + 1) : ℕ) : ℝ)⁻¹ = ((m + (N + 1) : ℕ) : ℝ) ^ ((γ - 1) + (-γ)) := by
                rw [show (γ - 1) + (-γ) = (-1 : ℝ) by ring, Real.rpow_neg_one]
            _ = ((m + (N + 1) : ℕ) : ℝ) ^ (γ - 1) * ((m + (N + 1) : ℕ) : ℝ) ^ (-γ) :=
                Real.rpow_add hm0 _ _
            _ ≤ x ^ (γ - 1) * ((m + (N + 1) : ℕ) : ℝ) ^ (-γ) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
        rw [div_eq_mul_inv]
        calc _ ≤ (dSet R (m + (N + 1)) : ℝ) * (x ^ (γ - 1) * ((m + (N + 1) : ℕ) : ℝ) ^ (-γ)) :=
              mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)
          _ = _ := by ring
      have hsh1 := (summable_nat_add_iff (N + 1)).mpr hsum_R1
      have hsh2 := ((summable_nat_add_iff (N + 1)).mpr hsum_Rγ).mul_left (x ^ (γ - 1))
      calc _ ≤ ∑' m : ℕ, x ^ (γ - 1) *
              ((dSet R (m + (N + 1)) : ℝ) * ((m + (N + 1) : ℕ) : ℝ) ^ (-γ)) := hsh1.tsum_le_tsum hpt hsh2
        _ = x ^ (γ - 1) * ∑' m : ℕ, (dSet R (m + (N + 1)) : ℝ) * ((m + (N + 1) : ℕ) : ℝ) ^ (-γ) :=
            tsum_mul_left
        _ ≤ x ^ (γ - 1) * E_R := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hadd := hsum_Rγ.sum_add_tsum_nat_add (N + 1)
            have hnn : 0 ≤ ∑ m ∈ Finset.range (N + 1), (dSet R m : ℝ) * (m : ℝ) ^ (-γ) :=
              Finset.sum_nonneg fun _ _ => by positivity
            linarith
    calc αQ * x * _ ≤ 1 * x * (x ^ (γ - 1) * E_R) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hα_le1 hx0.le) hle_t
            (tsum_nonneg fun _ => by positivity) (by positivity)
      _ = E_R * (x * x ^ (γ - 1)) := by ring
      _ = E_R * x ^ γ := by
          rw [← Real.rpow_one_add' hx0.le (by linarith : 1 + (γ - 1) ≠ 0),
            show 1 + (γ - 1) = γ by ring]
  calc |ABeurl (PBeurl Q R) x - x|
      = |(ABeurl (PBeurl Q R) x - αQ * x * ∑ m ∈ Finset.Icc 1 N, (dSet R m : ℝ) / (m : ℝ)) -
          αQ * x * ((∑' m : ℕ, (dSet R m : ℝ) / (m : ℝ)) -
            ∑ m ∈ Finset.Icc 1 N, (dSet R m : ℝ) / (m : ℝ))| := by
        rw [htsum_R1]; congr 1; linear_combination x * hα_bal
    _ ≤ _ := (abs_sub _ _).trans (by linarith)

private lemma dBeurl_primes_eq_one {n : ℕ} (hn : n ≠ 0) :
    dBeurl (fun k => decide k.Prime) n = 1 := by
  classical
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  unfold dBeurl; rw [ite_eq_right hn]
  refine Finset.card_eq_one.mpr ⟨fun i => ⟨min (n.factorization (i.val + 2)) n, by omega⟩, ?_⟩
  ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨hprod, hsupp⟩
    funext i; apply Fin.ext
    have hle_n : ∀ (g : Fin (n - 1) → Fin (n + 1)),
        (∀ j, (g j).val ≠ 0 → (j.val + 2).Prime) →
        (∏ j : Fin (n - 1), (j.val + 2) ^ (g j).val) = n →
        n.factorization (i.val + 2) = (g i).val := fun g hg hp => by
      by_cases hpr : (i.val + 2).Prime
      · have hfs : ∀ (s : Finset (Fin (n - 1))) (fn : Fin (n - 1) → ℕ →₀ ℕ),
            (∑ j ∈ s, fn j) (i.val + 2) = ∑ j ∈ s, fn j (i.val + 2) := fun s fn => by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
        have hfeq : n.factorization = (∏ j : Fin (n - 1), (j.val + 2) ^ (g j).val).factorization :=
          congrArg Nat.factorization hp.symm
        rw [hfeq, Nat.factorization_prod fun j _ => pow_ne_zero _ (by omega), hfs]
        have : (∑ j : Fin (n - 1), ((j.val + 2) ^ (g j).val).factorization (i.val + 2)) =
            ∑ j : Fin (n - 1), if j = i then (g i).val else 0 :=
          Finset.sum_congr rfl fun j _ => by
            by_cases hji : j = i
            · subst hji; rw [ite_eq_left rfl, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                hpr.factorization, Finsupp.single_eq_same, mul_one]
            · rw [ite_eq_right hji]
              by_cases h0 : (g j).val = 0
              · simp [h0]
              · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                  (hg j h0).factorization, Finsupp.single_eq_of_ne (fun h => hji (Fin.ext (by omega))), mul_zero]
        rw [this]; simp
      · have h0 : (g i).val = 0 := by by_contra hne; exact hpr (hg i hne)
        rw [h0, Nat.factorization_eq_zero_of_not_prime n hpr]
    have hfe := hle_n f (fun j hj => of_decide_eq_true (hsupp j hj)) hprod
    have hfl : (f i).val ≤ n := by have := (f i).isLt; omega
    dsimp only; rw [hfe, Nat.min_eq_left hfl]
  · rintro rfl
    refine ⟨?_, fun i hne => by
      by_contra hnp
      have hp : ¬ (i.val + 2).Prime := fun h => hnp (decide_eq_true h)
      simp [Nat.factorization_eq_zero_of_not_prime n hp] at hne⟩
    have hsub : n.factorization.support ⊆ Finset.univ.image (fun i : Fin (n - 1) => i.val + 2) := by
      intro p hp; rw [Nat.support_factorization] at hp
      have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
      have hpn := Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hp)
      exact Finset.mem_image.mpr ⟨⟨p - 2, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    calc (∏ i : Fin (n - 1), (i.val + 2) ^ min (n.factorization (i.val + 2)) n)
        = ∏ i : Fin (n - 1), (i.val + 2) ^ n.factorization (i.val + 2) :=
          Finset.prod_congr rfl fun i _ => by
            congr 1; refine Nat.min_eq_left ?_
            by_cases hpd : (i.val + 2) ∣ n
            · exact (Nat.lt_pow_self (by omega : 1 < i.val + 2)).le.trans
                (Nat.le_of_dvd hn1 (Nat.ordProj_dvd n _))
            · rw [Nat.factorization_eq_zero_of_not_dvd hpd]; omega
      _ = ∏ p ∈ Finset.univ.image (fun i : Fin (n - 1) => i.val + 2), p ^ n.factorization p :=
          (Finset.prod_image (f := fun p => p ^ n.factorization p)
            (g := fun i : Fin (n - 1) => i.val + 2)
            (by intro a _ b _ h; dsimp only at h; exact Fin.ext (by omega))).symm
      _ = ∏ p ∈ n.factorization.support, p ^ n.factorization p :=
          (Finset.prod_subset hsub fun p _ hnp => by
            rw [Finsupp.notMem_support_iff.mp hnp, pow_zero]).symm
      _ = n := by have := Nat.prod_factorization_pow_eq_self hn; rwa [Finsupp.prod] at this

private lemma analyticAt_FBeurl_of_bound (P : ℕ → Bool) {θ C : ℝ}
    (hθ : 0 < θ) (hC : 0 < C) (hA : ∀ x : ℝ, 1 ≤ x → |ABeurl P x - x| ≤ C * x ^ θ) :
    ∀ s : ℂ, θ < s.re →
      MeasureTheory.IntegrableOn (JBeurl P s) (Set.Ici (1 : ℝ)) ∧
      AnalyticAt ℂ (FBeurl P) s := by
  let g : ℝ → ℂ := (Ioi (1 : ℝ)).indicator (fun x => ((ABeurl P x - x : ℝ) : ℂ))
  have hm : Measurable (ABeurl P) :=
    (measurable_of_countable (f := fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (dBeurl P k : ℝ))).comp
      (measurable_id'.nat_floor : Measurable fun x : ℝ => ⌊x⌋₊)
  have gm : Measurable g :=
    (Complex.measurable_ofReal.comp (hm.sub measurable_id')).indicator measurableSet_Ioi
  have hgb : ∀ x : ℝ, ‖g x‖ ≤ C * max 1 x ^ θ := fun x => by
    by_cases hx : x ∈ Ioi (1 : ℝ)
    · rw [show g x = ((ABeurl P x - x : ℝ) : ℂ) from indicator_of_mem hx _,
        Complex.norm_real, Real.norm_eq_abs, max_eq_right (le_of_lt hx)]
      exact hA x (le_of_lt hx)
    · simp only [g, indicator_of_notMem hx, norm_zero]
      exact mul_nonneg hC.le (Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
  have hloc : LocallyIntegrable g volume := fun x =>
    ⟨Metric.ball x 1, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one),
      (((continuous_const.mul ((continuous_const.max continuous_id).rpow_const
        fun _ => Or.inr hθ.le)).continuousOn.integrableOn_compact
        (isCompact_closedBall x 1)).mono_set Metric.ball_subset_closedBall).mono'
        gm.aestronglyMeasurable.restrict (Eventually.of_forall hgb)⟩
  have heq : FBeurl P = fun s => s + s * (s - 1) * mellin g (-s) := by
    ext1 s; rw [FBeurl, integral_Ici_eq_integral_Ioi, mellin]
    have he : (fun x : ℝ => (x : ℂ) ^ (-s - 1) • g x) = (Ioi (1 : ℝ)).indicator (JBeurl P s) := by
      ext1 x; by_cases h : x ∈ Ioi (1 : ℝ) <;> simp [g, JBeurl, h, mul_comm]
    rw [he, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi,
      max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
  intro s hs
  have hint : IntegrableOn (JBeurl P s) (Set.Ici (1 : ℝ)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hB : IntegrableOn (fun x : ℝ => C * x ^ (θ + (-s.re - 1))) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)).const_mul _
    refine hB.mono' ?_ ?_
    · have hc_pow : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s - 1)) (Ioi 1) := fun x hx =>
        (ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
          (Or.inl (by simp; linarith [show 1 < x from hx]))).continuousWithinAt
      exact ((Complex.measurable_ofReal.comp (hm.sub measurable_id')).aestronglyMeasurable.restrict).mul
        (hc_pow.aestronglyMeasurable measurableSet_Ioi)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := lt_trans zero_lt_one hx
      rw [JBeurl, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos hx0, Real.rpow_add hx0, ← mul_assoc]
      exact mul_le_mul (hA x (le_of_lt hx))
        (by simp [Complex.sub_re]) (by positivity) (by positivity)
  have hdiff_on : DifferentiableOn ℂ (FBeurl P) {z : ℂ | θ < z.re} := by
    rw [heq]; intro z hz
    have d : DifferentiableAt ℂ (mellin g) (-z) := by
      refine mellin_differentiableAt_of_isBigO_rpow (a := -θ) (b := (-z).re - 1)
        (hloc.locallyIntegrableOn _) ?_ (by simp; linarith [show θ < z.re from hz]) ?_ (by linarith)
      · refine Asymptotics.IsBigO.of_bound C ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have := hgb x; rw [max_eq_right hx] at this
        simpa [neg_neg, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) θ)] using this
      · refine Asymptotics.IsBigO.of_bound 1 ?_
        filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with x hx
        have h : x ∉ Ioi (1 : ℝ) := not_lt.mpr (le_of_lt hx)
        simp [g, h]
    exact (differentiableAt_id.add
      ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
        (d.comp z differentiableAt_id.neg))).differentiableWithinAt
  have hopen : IsOpen {z : ℂ | θ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  exact ⟨hint, (hdiff_on.analyticOnNhd hopen) s hs⟩

private lemma FBeurl_eq_LSeries_of_bound (P : ℕ → Bool) {θ C : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hC : 0 < C)
    (hA : ∀ x : ℝ, 1 ≤ x → |ABeurl P x - x| ≤ C * x ^ θ) {s : ℂ} (hs : 1 < s.re) :
    FBeurl P s = (s - 1) * LSeries (fun n => (dBeurl P n : ℂ)) s := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (dBeurl P k : ℝ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (1 + C) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hfl : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
    have hbd := hA (n : ℝ) hn1
    rw [ABeurl, hfl] at hbd
    have hpow : (n : ℝ) ^ θ ≤ (n : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hn1 hθ1).trans_eq (Real.rpow_one _)
    rw [Real.rpow_one, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _),
      Real.norm_of_nonneg (by linarith)]
    have hCpow : C * (n : ℝ) ^ θ ≤ C * (n : ℝ) := mul_le_mul_of_nonneg_left hpow hC.le
    linarith [(abs_le.mp hbd).2]
  have hI : IntegrableOn (JBeurl P s) (Ioi 1) :=
    (analyticAt_FBeurl_of_bound P hθ hC hA s (by linarith)).1.mono_set Ioi_subset_Ici_self
  have hz : (-s).re < -1 := by simp; linarith
  have hi : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt hz (by norm_num)
  have he : ∀ᵐ x : ℝ ∂volume.restrict (Ioi (1 : ℝ)),
      (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (dBeurl P k : ℂ)) * (x : ℂ) ^ (-(s + 1)) =
      JBeurl P s x + (x : ℂ) ^ (-s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [show 1 < x from hx])
    have ht : (x : ℂ) ^ (-s) = (x : ℂ) ^ (-s - 1) * (x : ℂ) := by
      simpa [Complex.cpow_one] using Complex.cpow_add (-s - 1) 1 h0
    rw [ht, JBeurl, ABeurl, Complex.ofReal_sub, Complex.ofReal_sum,
      show -(s + 1) = -s - 1 by ring]
    push_cast; ring
  have hL := LSeries_eq_mul_integral_of_nonneg (fun n => (dBeurl P n : ℝ))
    zero_le_one hs hO (fun _ => Nat.cast_nonneg _)
  have hL' : LSeries (fun n => (dBeurl P n : ℂ)) s =
      s * ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (dBeurl P k : ℂ)) * (t : ℂ) ^ (-(s + 1)) := by
    simpa only [Complex.ofReal_natCast] using hL
  rw [FBeurl, integral_Ici_eq_integral_Ioi, hL', integral_congr_ae he,
    integral_add hI hi, integral_Ioi_cpow_of_lt hz (by norm_num)]
  have hz' : -s + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  rw [Complex.ofReal_one, Complex.one_cpow]
  field_simp [hz']; ring

lemma regularBeurl_of_count_bound (P : ℕ → Bool) {θ C : ℝ}
    (hθ : 0 < θ) (hθ1 : θ < 1) (hC : 0 < C)
    (hA : ∀ x : ℝ, 1 ≤ x → |ABeurl P x - x| ≤ C * x ^ θ) :
    regularBeurl P θ C ∧
    ∀ s : ℂ, 1 < s.re → FBeurl P s = (s - 1) * LSeries (fun n => (dBeurl P n : ℂ)) s := by
  let Pp : ℕ → Bool := fun k => decide k.Prime
  have hAp : ∀ x : ℝ, 1 ≤ x → |ABeurl Pp x - x| ≤ 1 * x ^ θ := fun x hx => by
    have hfl : ABeurl Pp x = (⌊x⌋₊ : ℝ) := by
      unfold ABeurl
      have : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (dBeurl Pp n : ℝ)) = ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) :=
        Finset.sum_congr rfl fun n hn => by
          rw [dBeurl_primes_eq_one (by have := (Finset.mem_Icc.mp hn).1; omega)]; simp
      rw [this]; simp
    rw [hfl, one_mul]
    have h1 : |((⌊x⌋₊ : ℝ) - x)| ≤ 1 := abs_le.mpr
      ⟨by linarith [Nat.lt_floor_add_one x], by linarith [Nat.floor_le (by linarith : 0 ≤ x)]⟩
    exact h1.trans (Real.one_le_rpow hx hθ.le)
  have hFp_eq_Z : ∀ s : ℂ, θ < s.re → FBeurl Pp s = ZBeurl s := by
    have hopen : IsOpen {s : ℂ | θ < s.re ∧ s ≠ 1} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
    have hconn : IsPreconnected {s : ℂ | θ < s.re ∧ s ≠ 1} := by
      have h1 : ({s : ℂ | θ < s.re} \ {1}) = {s : ℂ | θ < s.re ∧ s ≠ 1} := by ext; simp
      rw [← h1]
      have hcv : Convex ℝ {s : ℂ | θ < s.re} := convex_halfSpace_gt Complex.reCLM.isLinear θ
      -- Use two overlapping half-spaces + top/bottom half-planes covering {θ < re} \ {1}
      let U1 : Set ℂ := {s : ℂ | θ < s.re ∧ 0 < s.im}
      let U2 : Set ℂ := {s : ℂ | θ < s.re ∧ s.im < 0}
      let U3 : Set ℂ := {s : ℂ | 1 < s.re}
      let U4 : Set ℂ := {s : ℂ | θ < s.re ∧ s.re < 1}
      have hc1 : IsPreconnected U1 := ((convex_halfSpace_gt Complex.reCLM.isLinear θ).inter
        (convex_halfSpace_gt Complex.imCLM.isLinear 0)).isPreconnected
      have hc2 : IsPreconnected U2 := ((convex_halfSpace_gt Complex.reCLM.isLinear θ).inter
        (convex_halfSpace_lt Complex.imCLM.isLinear 0)).isPreconnected
      have hc3 : IsPreconnected U3 := (convex_halfSpace_gt Complex.reCLM.isLinear 1).isPreconnected
      have hc4 : IsPreconnected U4 := ((convex_halfSpace_gt Complex.reCLM.isLinear θ).inter
        (convex_halfSpace_lt Complex.reCLM.isLinear 1)).isPreconnected
      have h13 : IsPreconnected (U1 ∪ U3) :=
        hc1.union (2 + I) ⟨by norm_num; linarith, by norm_num⟩ (by show (1 : ℝ) < (2 + I).re; norm_num) hc3
      have h132 : IsPreconnected ((U1 ∪ U3) ∪ U2) :=
        h13.union (2 - I) (Or.inr (by show (1 : ℝ) < (2 - I).re; norm_num)) ⟨by norm_num; linarith, by norm_num⟩ hc2
      have h1324 : IsPreconnected (((U1 ∪ U3) ∪ U2) ∪ U4) :=
        h132.union (((θ + 1) / 2 : ℝ) + I)
          (Or.inl (Or.inl ⟨by simp; linarith, by norm_num⟩))
          ⟨by simp; linarith, by simp; linarith⟩ hc4
      have heq_u : (((U1 ∪ U3) ∪ U2) ∪ U4) = {s : ℂ | θ < s.re} \ {1} := by
        ext s; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, U1, U2, U3, U4, Set.mem_ofPred_eq]
        constructor
        · rintro (((⟨hr, hi⟩ | hr) | ⟨hr, hi⟩) | ⟨hr1, hr2⟩)
          · exact ⟨hr, fun h => by subst h; norm_num at hi⟩
          · exact ⟨by linarith, fun h => by subst h; norm_num at hr⟩
          · exact ⟨hr, fun h => by subst h; norm_num at hi⟩
          · exact ⟨hr1, fun h => by subst h; norm_num at hr2⟩
        · rintro ⟨hr, hne⟩
          rcases lt_trichotomy s.re 1 with hlt | heq1 | hgt
          · exact Or.inr ⟨hr, hlt⟩
          · have him : s.im ≠ 0 := fun h => hne (Complex.ext heq1 h)
            rcases lt_or_gt_of_ne him with hneg | hpos
            · exact Or.inl (Or.inr ⟨hr, hneg⟩)
            · exact Or.inl (Or.inl (Or.inl ⟨hr, hpos⟩))
          · exact Or.inl (Or.inl (Or.inr hgt))
      rwa [heq_u] at h1324
    have hFp_an : AnalyticOnNhd ℂ (FBeurl Pp) {s : ℂ | θ < s.re ∧ s ≠ 1} :=
      fun s hs => (analyticAt_FBeurl_of_bound Pp hθ one_pos hAp s hs.1).2
    have hZ_an : AnalyticOnNhd ℂ ZBeurl {s : ℂ | θ < s.re ∧ s ≠ 1} := fun s hs => by
      have hdo : DifferentiableOn ℂ (fun z => (z - 1) * riemannZeta z) ({1}ᶜ : Set ℂ) :=
        fun z hz => ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hz)).differentiableWithinAt
      have hev : ZBeurl =ᶠ[𝓝 s] fun z => (z - 1) * riemannZeta z := by
        filter_upwards [isOpen_ne.mem_nhds hs.2] with z hz
        simp [ZBeurl, hz]
      exact ((hdo.analyticOnNhd isOpen_compl_singleton) s hs.2).congr hev.symm
    have h2 : (2 : ℂ) ∈ {s : ℂ | θ < s.re ∧ s ≠ 1} := ⟨by norm_num; linarith, by norm_num⟩
    have hev2 : FBeurl Pp =ᶠ[𝓝 (2 : ℂ)] ZBeurl := by
      have hmem2 : ∀ᶠ z : ℂ in 𝓝 (2 : ℂ), 1 < z.re :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by show (1 : ℝ) < (2 : ℂ).re; norm_num)
      filter_upwards [hmem2] with s hs
      have hne : s ≠ 1 := fun h => by subst h; norm_num at hs
      rw [FBeurl_eq_LSeries_of_bound Pp hθ hθ1.le one_pos hAp hs]
      have hL1 : LSeries (fun n => (dBeurl Pp n : ℂ)) s = LSeries 1 s := by
        unfold LSeries; refine tsum_congr fun n => ?_
        rcases eq_or_ne n 0 with rfl | hn
        · simp [LSeries.term_zero]
        · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, dBeurl_primes_eq_one hn]; simp
      rw [hL1, LSeries_one_eq_riemannZeta hs, ZBeurl, ite_eq_right hne]
    have hne1_eq := hFp_an.eqOn_of_preconnected_of_eventuallyEq hZ_an hconn h2 hev2
    intro s hs
    by_cases h1 : s = 1
    · subst h1
      have hcont := (analyticAt_FBeurl_of_bound Pp hθ one_pos hAp 1 (by norm_num; linarith)).2.continuousAt
      have ht1 : Tendsto (FBeurl Pp) (𝓝[≠] (1 : ℂ)) (𝓝 (FBeurl Pp 1)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto (FBeurl Pp) (𝓝[≠] (1 : ℂ)) (𝓝 (1 : ℂ)) := by
        refine riemannZeta_residue_one.congr' ?_
        have hmem1 : ∀ᶠ z : ℂ in 𝓝 (1 : ℂ), θ < z.re :=
          (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by show θ < (1 : ℂ).re; simp; linarith)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hmem1] with z hz hzr
        have hz' : z ≠ 1 := hz
        rw [hne1_eq ⟨hzr, hz'⟩, ZBeurl, ite_eq_right hz']
      rw [tendsto_nhds_unique ht1 ht2, ZBeurl]; simp
    · exact hne1_eq ⟨hs, h1⟩
  refine ⟨⟨hθ, hC, hA, fun s hs => ?_⟩,
    fun s hs => FBeurl_eq_LSeries_of_bound P hθ hθ1.le hC hA hs⟩
  obtain ⟨hint, han⟩ := analyticAt_FBeurl_of_bound P hθ hC hA s hs
  have hZ_an : AnalyticAt ℂ ZBeurl s := by
    have hopen : IsOpen {z : ℂ | θ < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hev : FBeurl Pp =ᶠ[𝓝 s] ZBeurl := by
      filter_upwards [hopen.mem_nhds hs] with z hz; exact hFp_eq_Z z hz
    exact (analyticAt_FBeurl_of_bound Pp hθ one_pos hAp s hs).2.congr hev
  exact ⟨hint, han, hZ_an⟩

private def dOneFin (T : Finset ℕ) (n : ℕ) : ℕ :=
  if n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p ∉ T then 1 else 0

private lemma LSeries_dOneFin (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (dOneFin T n : ℂ)) s ∧
    LSeries (fun n => (dOneFin T n : ℂ)) s = riemannZeta s * ∏ p ∈ T, (1 - (p : ℂ) ^ (-s)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, mul_one]
    have h1 : LSeriesSummable (1 : ℕ → ℂ) s := LSeriesSummable_one_iff.mpr hs
    have hconv : LSeries (fun n => (dOneFin ∅ n : ℂ)) s = LSeries 1 s := by
      unfold LSeries; refine tsum_congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term_zero]
      · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]; simp [dOneFin, hn]
    have hs' : LSeriesSummable (fun n => (dOneFin ∅ n : ℂ)) s :=
      h1.congr fun n => by
        rcases eq_or_ne n 0 with rfl | hn
        · simp [LSeries.term_zero]
        · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]; simp [dOneFin, hn]
    rw [hconv, LSeries_one_eq_riemannZeta hs]
    exact ⟨hs', rfl⟩
  | @insert p T hp ih =>
    have hpr : p.Prime := hT p (Finset.mem_insert_self p T)
    obtain ⟨hsT, heqT⟩ := ih fun q hq => hT q (Finset.mem_insert_of_mem hq)
    let g : ℕ → ℂ := fun n => if n = 1 then 1 else if n = p then -1 else 0
    have hsg : LSeriesSummable g s :=
      summable_of_ne_finset_zero (s := {1, p}) fun n hn => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        simp [LSeries.term, g, hn.1, hn.2]
    have hLg : LSeries g s = 1 - (p : ℂ) ^ (-s) := by
      rw [LSeries, tsum_eq_sum (s := {1, p}) fun n hn => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        simp [LSeries.term, g, hn.1, hn.2]]
      rw [Finset.sum_pair (by exact hpr.ne_one.symm),
        LSeries.term_of_ne_zero one_ne_zero, LSeries.term_of_ne_zero hpr.ne_zero]
      simp [g, hpr.ne_one, div_eq_mul_inv, ← Complex.cpow_neg]; ring
    have hconv : (fun n => (dOneFin (insert p T) n : ℂ)) =
        LSeries.convolution g (fun n => (dOneFin T n : ℂ)) := by
      funext n
      rw [LSeries.convolution_def]; dsimp only
      rw [Nat.sum_divisorsAntidiagonal fun a b => g a * (dOneFin T b : ℂ)]
      rcases eq_or_ne n 0 with rfl | hn
      · simp [dOneFin]
      · have h1d : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, hn⟩
        by_cases hpd : p ∣ n
        · have hpd' : p ∈ n.divisors := Nat.mem_divisors.mpr ⟨hpd, hn⟩
          have hsub : ({1, p} : Finset ℕ) ⊆ n.divisors := fun x hx => by
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact h1d
            · exact (Finset.mem_singleton.mp hx') ▸ hpd'
          have hsum_eq : (∑ d ∈ n.divisors, g d * (dOneFin T (n / d) : ℂ)) =
              (dOneFin T n : ℂ) - (dOneFin T (n / p) : ℂ) := by
            rw [← Finset.sum_subset hsub fun d _ hd => by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
                simp [g, hd.1, hd.2],
              Finset.sum_pair hpr.ne_one.symm]
            simp [g, hpr.ne_one]; ring
          rw [hsum_eq]
          have hp_pf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, hpd, hn⟩
          have hlhs : dOneFin (insert p T) n = 0 := by
            unfold dOneFin; exact ite_eq_right fun h => h.2 p hp_pf (Finset.mem_insert_self p T)
          have hq0 : n / p ≠ 0 := fun h => hn (by
            have := Nat.mul_div_cancel' hpd; rw [h, mul_zero] at this; exact this.symm)
          have hiff : (∀ q ∈ n.primeFactors, q ∉ T) ↔ (∀ q ∈ (n / p).primeFactors, q ∉ T) := by
            constructor
            · intro h q hq; exact h q (Nat.mem_primeFactors.mpr
                ⟨Nat.prime_of_mem_primeFactors hq,
                 dvd_trans (Nat.dvd_of_mem_primeFactors hq) (Nat.div_dvd_of_dvd hpd), hn⟩)
            · intro h q hq hqT
              have hne : q ≠ p := fun he => hp (he ▸ hqT)
              have hqd : q ∣ n / p := ((Nat.prime_of_mem_primeFactors hq).dvd_or_dvd (by
                have := Nat.mul_div_cancel' hpd; rw [this]; exact Nat.dvd_of_mem_primeFactors hq)).resolve_left
                fun hqp => hne ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) hpr).mp hqp)
              exact h q (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hqd, hq0⟩) hqT
          rw [hlhs]; unfold dOneFin
          by_cases hT' : ∀ q ∈ n.primeFactors, q ∉ T
          · rw [ite_eq_left ⟨hn, hT'⟩, ite_eq_left ⟨hq0, hiff.mp hT'⟩]; simp
          · rw [ite_eq_right (fun h => hT' h.2), ite_eq_right (fun h => hT' (hiff.mpr h.2))]; simp
        · have hsum_eq : (∑ d ∈ n.divisors, g d * (dOneFin T (n / d) : ℂ)) = (dOneFin T n : ℂ) := by
            rw [← Finset.sum_subset (Finset.singleton_subset_iff.mpr h1d) fun d hd hne => by
              have hd1 : d ≠ 1 := by simpa using hne
              have hdp : d ≠ p := fun he => hpd (he ▸ (Nat.mem_divisors.mp hd).1)
              simp [g, hd1, hdp]]
            simp [g]
          rw [hsum_eq]; unfold dOneFin
          have hiff : (∀ q ∈ n.primeFactors, q ∉ insert p T) ↔ (∀ q ∈ n.primeFactors, q ∉ T) := by
            constructor
            · intro h q hq hqT; exact h q hq (Finset.mem_insert_of_mem hqT)
            · intro h q hq hqI
              rcases Finset.mem_insert.mp hqI with rfl | hqT
              · exact hpd (Nat.dvd_of_mem_primeFactors hq)
              · exact h q hq hqT
          by_cases hT' : ∀ q ∈ n.primeFactors, q ∉ T
          · rw [ite_eq_left ⟨hn, hiff.mpr hT'⟩, ite_eq_left ⟨hn, hT'⟩]
          · rw [ite_eq_right (fun h => hT' (hiff.mp h.2)), ite_eq_right (fun h => hT' h.2)]
    rw [hconv, Finset.prod_insert hp]
    refine ⟨LSeriesSummable.convolution hsg hsT, ?_⟩
    rw [LSeries_convolution' hsg hsT, hLg, heqT]; ring

lemma LSeries_dOne_eq_mul_zeta {Q : ℕ → Bool} (hQP : ∀ p, Q p = true → p.Prime)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (dOne Q n : ℂ)) s ∧
    LSeries (fun n => (dOne Q n : ℂ)) s =
      riemannZeta s * Complex.exp (∑' p : ℕ, if Q p then Complex.log (1 - (p : ℂ) ^ (-s)) else 0) := by
  classical
  let TN : ℕ → Finset ℕ := fun N => (Finset.Icc 2 N).filter fun p => Q p = true
  have hTN_pr : ∀ N : ℕ, ∀ p ∈ TN N, p.Prime := fun _ p hp => hQP p (Finset.mem_filter.mp hp).2
  have hs1 : LSeriesSummable (1 : ℕ → ℂ) s := LSeriesSummable_one_iff.mpr hs
  have hle_1 : ∀ n : ℕ, ‖(dOne Q n : ℂ)‖ ≤ 1 := fun n => by
    unfold dOne; split_ifs <;> simp
  have hsQ : LSeriesSummable (fun n => (dOne Q n : ℂ)) s :=
    Summable.of_norm_bounded hs1.norm fun n => by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term_zero]
      · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div]
        exact div_le_div_of_nonneg_right (by simpa using hle_1 n) (norm_nonneg _)
  have hlog_summ : Summable (fun p : ℕ => if Q p then Complex.log (1 - (p : ℂ) ^ (-s)) else 0) := by
    let p0 : ℕ := max 2 (Nat.ceil ((2 : ℝ) ^ (1 / s.re)))
    have hpow_s : Summable (fun p : ℕ => (p : ℝ) ^ (-s.re)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    refine Summable.of_norm_bounded_eventually (g := fun p : ℕ => 2 * (p : ℝ) ^ (-s.re))
      (hpow_s.mul_left 2) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop p0] with p hp
    by_cases hQp : Q p = true
    · rw [ite_eq_left hQp]
      have hp2 : 2 ≤ p := (le_max_left _ _).trans hp
      have hpow_le : (p : ℝ) ^ (-s.re) ≤ 1 / 2 := by
        have h1 : (2 : ℝ) ^ (1 / s.re) ≤ (p : ℝ) := (Nat.le_ceil _).trans
          (by exact_mod_cast (le_max_right _ _).trans hp)
        have h2 : (2 : ℝ) ≤ (p : ℝ) ^ s.re := by
          have := Real.rpow_le_rpow (by positivity) h1 (by linarith : 0 ≤ s.re)
          rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel (by linarith : s.re ≠ 0),
            Real.rpow_one] at this
        rw [Real.rpow_neg (by positivity), one_div]; exact inv_anti₀ (by norm_num) h2
      have hnz : ‖-((p : ℂ) ^ (-s))‖ ≤ 1 / 2 := by
        rw [norm_neg, Complex.norm_natCast_cpow_of_pos (by omega), show (-s).re = -s.re by simp]
        exact hpow_le
      have h := Complex.norm_log_one_add_half_le_self hnz
      rw [show 1 + -((p : ℂ) ^ (-s)) = 1 - (p : ℂ) ^ (-s) by ring, norm_neg,
        Complex.norm_natCast_cpow_of_pos (by omega), show (-s).re = -s.re by simp] at h
      linarith [Real.rpow_nonneg (Nat.cast_nonneg p) (-s.re)]
    · simp [hQp]; positivity
  have htend_L : Tendsto (fun N : ℕ => LSeries (fun n => (dOneFin (TN N) n : ℂ)) s)
      atTop (𝓝 (LSeries (fun n => (dOne Q n : ℂ)) s)) := by
    refine tendsto_tsum_of_dominated_convergence hs1.norm (fun n => ?_) (Eventually.of_forall fun N n => ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n] with N hN
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term_zero]
      · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
        congr 1; unfold dOne dOneFin
        have hiff : (∀ p ∈ n.primeFactors, p ∉ TN N) ↔ (∀ p ∈ n.primeFactors, Q p = false) := by
          constructor
          · intro h p hp; cases hQ : Q p with
            | false => rfl
            | true =>
              have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
              have hpn := Nat.le_of_dvd (Nat.one_le_iff_ne_zero.mpr hn) (Nat.dvd_of_mem_primeFactors hp)
              exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp2, hpn.trans hN⟩, hQ⟩) (h p hp)
          · intro h p hp hmem
            have := (Finset.mem_filter.mp hmem).2; rw [h p hp] at this; cases this
        by_cases hQ : ∀ p ∈ n.primeFactors, Q p = false
        · rw [ite_eq_right hn, ite_eq_left hQ, ite_eq_left ⟨hn, hiff.mpr hQ⟩]; simp
        · rw [ite_eq_right hn, ite_eq_right hQ, ite_eq_right (fun h => hQ (hiff.mp h.2))]; simp
    · rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term_zero]
      · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div]
        refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
        unfold dOneFin; split_ifs <;> simp
  have htend_rhs : Tendsto (fun N : ℕ => riemannZeta s * ∏ p ∈ TN N, (1 - (p : ℂ) ^ (-s)))
      atTop (𝓝 (riemannZeta s * Complex.exp (∑' p : ℕ, if Q p then Complex.log (1 - (p : ℂ) ^ (-s)) else 0))) := by
    have hsum_t : Tendsto (fun N : ℕ => ∑ p ∈ Finset.range (N + 1),
          if Q p then Complex.log (1 - (p : ℂ) ^ (-s)) else 0)
        atTop (𝓝 (∑' p : ℕ, if Q p then Complex.log (1 - (p : ℂ) ^ (-s)) else 0)) :=
      hlog_summ.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hsum_eq : ∀ N : ℕ, 1 ≤ N → (∑ p ∈ TN N, Complex.log (1 - (p : ℂ) ^ (-s))) =
        ∑ p ∈ Finset.range (N + 1), if Q p then Complex.log (1 - (p : ℂ) ^ (-s)) else 0 := fun N hN => by
      have : Finset.range (N + 1) = insert 0 (insert 1 (Finset.Icc 2 N)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [this, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have h0 : Q 0 = false := by
        cases hv : Q 0 with
        | false => rfl
        | true => exact absurd (hQP 0 hv) Nat.not_prime_zero
      have h1 : Q 1 = false := by
        cases hv : Q 1 with
        | false => rfl
        | true => exact absurd (hQP 1 hv) Nat.not_prime_one
      simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, zero_add, TN, Finset.sum_filter]
    have hprod_eq : ∀ N : ℕ, (∏ p ∈ TN N, (1 - (p : ℂ) ^ (-s))) =
        Complex.exp (∑ p ∈ TN N, Complex.log (1 - (p : ℂ) ^ (-s))) := fun N => by
      rw [Complex.exp_sum]; refine Finset.prod_congr rfl fun p hp => ?_
      have hpr := hTN_pr N p hp
      have hlt : ‖(p : ℂ) ^ (-s)‖ < 1 := by
        rw [Complex.norm_natCast_cpow_of_pos hpr.pos, show (-s).re = -s.re by simp]
        exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpr.one_lt) (by linarith)
      have hne : 1 - (p : ℂ) ^ (-s) ≠ 0 := fun h => by
        have : (p : ℂ) ^ (-s) = 1 := by linear_combination -h
        rw [this, norm_one] at hlt; linarith
      rw [Complex.exp_log hne]
    exact (tendsto_const_nhds.mul (Complex.continuous_exp.continuousAt.tendsto.comp hsum_t)).congr' (by
      filter_upwards [eventually_ge_atTop 1] with N hN
      dsimp only [Function.comp_apply]
      rw [hprod_eq N, hsum_eq N hN])
  have heq_t := htend_L.congr fun N => (LSeries_dOneFin (TN N) (hTN_pr N) hs).2
  exact ⟨hsQ, tendsto_nhds_unique heq_t htend_rhs⟩

lemma LSeries_dBeurl_eq_mul {Q R : ℕ → Bool}
    (hdisj : ∀ k, R k = true → ¬ k.Prime)
    (hQP : ∀ p, Q p = true → p.Prime)
    (hR2 : ∀ r, R r = true → 2 ≤ r)
    (hRsumm : ∀ σ : ℝ, 0 < σ → Summable (fun r : ℕ => if R r then (r : ℝ) ^ (-σ) else 0))
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (dBeurl (PBeurl Q R) n : ℂ)) s =
      LSeries (fun n => (dOne Q n : ℂ)) s * LSeries (fun n => (dSet R n : ℂ)) s := by
  obtain ⟨hsQ, _⟩ := LSeries_dOne_eq_mul_zeta hQP hs
  obtain ⟨hsR, _⟩ := LSeries_dSet_R hR2 hRsumm (by linarith)
  have hconv : (fun n => (dBeurl (PBeurl Q R) n : ℂ)) =
      LSeries.convolution (fun n => (dOne Q n : ℂ)) (fun n => (dSet R n : ℂ)) := by
    funext n
    rw [LSeries.convolution_def]; dsimp only
    rw [Nat.sum_divisorsAntidiagonal fun a b => (dOne Q a : ℂ) * (dSet R b : ℂ)]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [dBeurl]
    · have h := dBeurl_union_eq_conv (Q := Q) hdisj hn
      exact_mod_cast h
  rw [hconv, LSeries_convolution' hsQ hsR]

end Bh02Proof
