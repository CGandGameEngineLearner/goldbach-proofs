import Mathlib
import Conjectures.Goldbach.AlpogeLiuChenGrowingRatioSectorJointBudget

namespace Conjectures.Goldbach.SurplusAffineTailAux

open Finset Filter Topology

private def bigOmega (n : ℕ) : ℕ := ∑ r ∈ n.primeFactors, n.factorization r

private lemma bigOmega_eq_finsupp_sum (n : ℕ) :
    bigOmega n = n.factorization.sum (fun _ e => e) := by
  unfold bigOmega
  rw [Finsupp.sum, Nat.support_factorization]

private lemma bigOmega_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bigOmega (a * b) = bigOmega a + bigOmega b := by
  rw [bigOmega_eq_finsupp_sum, bigOmega_eq_finsupp_sum, bigOmega_eq_finsupp_sum,
    Nat.factorization_mul ha hb]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma bigOmega_prime {p : ℕ} (hp : p.Prime) : bigOmega p = 1 := by
  unfold bigOmega
  rw [hp.primeFactors, Finset.sum_singleton, hp.factorization_self]

private lemma bigOmega_one : bigOmega 1 = 0 := by
  unfold bigOmega
  simp

private lemma eq_one_of_bigOmega_zero {n : ℕ} (hn : n ≠ 0) (h0 : bigOmega n = 0) : n = 1 := by
  by_contra hne1
  have hmin_p : n.minFac.Prime := Nat.minFac_prime hne1
  have hmin_d : n.minFac ∣ n := Nat.minFac_dvd n
  have hq_ne : n / n.minFac ≠ 0 := by
    have hle : n.minFac ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hmin_d
    exact Nat.ne_of_gt (Nat.div_pos hle hmin_p.pos)
  have hmul : n = n.minFac * (n / n.minFac) := (Nat.mul_div_cancel' hmin_d).symm
  rw [hmul, bigOmega_mul hmin_p.ne_zero hq_ne, bigOmega_prime hmin_p] at h0
  omega

private lemma prime_of_bigOmega_one {n : ℕ} (hn : n ≠ 0) (h1 : bigOmega n = 1) : n.Prime := by
  have hne1 : n ≠ 1 := by
    rintro rfl
    rw [bigOmega_one] at h1
    omega
  have hmin_p : n.minFac.Prime := Nat.minFac_prime hne1
  have hmin_d : n.minFac ∣ n := Nat.minFac_dvd n
  have hq_ne : n / n.minFac ≠ 0 := by
    have hle : n.minFac ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hmin_d
    exact Nat.ne_of_gt (Nat.div_pos hle hmin_p.pos)
  have hmul : n = n.minFac * (n / n.minFac) := (Nat.mul_div_cancel' hmin_d).symm
  rw [hmul, bigOmega_mul hmin_p.ne_zero hq_ne, bigOmega_prime hmin_p] at h1
  have hq1 : n / n.minFac = 1 := eq_one_of_bigOmega_zero hq_ne (by omega)
  rw [hq1, mul_one] at hmul
  rw [hmul]
  exact hmin_p

private lemma semiprime_of_bigOmega_two {n : ℕ} (hn : 2 ≤ n) (h2 : bigOmega n = 2) :
    ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ n = r * q := by
  have hne0 : n ≠ 0 := by omega
  have hne1 : n ≠ 1 := by omega
  let r := n.minFac
  have hr : r.Prime := Nat.minFac_prime hne1
  have hrd : r ∣ n := Nat.minFac_dvd n
  let q := n / r
  have hq_ne : q ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by omega) hrd) hr.pos)
  have hmul : n = r * q := (Nat.mul_div_cancel' hrd).symm
  have hq1 : bigOmega q = 1 := by
    have h := h2
    rw [hmul, bigOmega_mul hr.ne_zero hq_ne, bigOmega_prime hr] at h
    omega
  have hq : q.Prime := prime_of_bigOmega_one hq_ne hq1
  have hrq : r ≤ q := Nat.minFac_le_of_dvd hq.two_le (hmul ▸ dvd_mul_left q r)
  exact ⟨r, q, hr, hq, hrq, hmul⟩

private lemma telescope_inv_mul_le (m : ℕ) :
    (∑ k ∈ Finset.Icc 2 (m + 1), ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ))) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 2 ∉ Finset.Icc 2 (m + 1) := by simp
    have hsum : ∀ n : ℕ,
        (∑ k ∈ Finset.Icc 2 (n + 1), ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ))) =
          1 - 1 / ((n + 1 : ℕ) : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        have hs : Finset.Icc 2 (n + 2) = insert (n + 2) (Finset.Icc 2 (n + 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnm : n + 2 ∉ Finset.Icc 2 (n + 1) := by simp
        rw [hs, Finset.sum_insert hnm, ihn]
        push_cast
        ring
    rw [hsum (m + 1)]
    have hpos : (0 : ℝ) ≤ 1 / ((m + 2 : ℕ) : ℝ) := by positivity
    linarith

private lemma twin_const_ge_tenth :
    (1 / 10 : ℝ) ≤ ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 := by
  let f : ℕ → ℝ := fun p => if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  let g : ℕ → ℝ := fun p => Real.log (f p)
  have hf_pos : ∀ p : ℕ, 0 < f p := by
    intro p
    dsimp only [f]
    split_ifs with h
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
      have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hle : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
      linarith
    · norm_num
  have hneg_g_le : ∀ p : ℕ, 0 ≤ -g p ∧
      -g p ≤ if 3 ≤ p then 2 * ((1 : ℝ) / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1)) else 0 := by
    intro p
    dsimp only [g, f]
    split_ifs with h1 h2 h2
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2
      have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hinv_le : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
      have hfp_ge : (3 / 4 : ℝ) ≤ 1 - 1 / ((p : ℝ) - 1) ^ 2 := by linarith
      have hfp_le : 1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
        have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
        linarith
      constructor
      · have := Real.log_nonpos (by linarith) hfp_le
        linarith
      · have hlog := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1) (by linarith : 0 < 1 - 1 / ((p : ℝ) - 1) ^ 2))
        rw [Real.log_div (by norm_num) (by linarith), Real.log_one, zero_sub] at hlog
        have hstep1 : 1 / (1 - 1 / ((p : ℝ) - 1) ^ 2) - 1 ≤ 2 / ((p : ℝ) - 1) ^ 2 := by
          have hfp_pos : 0 < 1 - 1 / ((p : ℝ) - 1) ^ 2 := by linarith
          have hsub : 1 / (1 - 1 / ((p : ℝ) - 1) ^ 2) - 1 =
              (1 / ((p : ℝ) - 1) ^ 2) / (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
            field_simp [hfp_pos.ne']
            ring
          rw [hsub, div_le_iff₀ hfp_pos]
          have hpos : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
          have htwo : 2 / ((p : ℝ) - 1) ^ 2 = 2 * (1 / ((p : ℝ) - 1) ^ 2) := by ring
          rw [htwo]
          nlinarith
        have hstep2 : 2 / ((p : ℝ) - 1) ^ 2 ≤ 2 * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1)) := by
          have hdiff : 1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1) = 1 / (((p : ℝ) - 2) * ((p : ℝ) - 1)) := by
            field_simp [show (p : ℝ) - 2 ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
            ring
          rw [hdiff]
          have hmul : 2 * (1 / (((p : ℝ) - 2) * ((p : ℝ) - 1))) = 2 / (((p : ℝ) - 2) * ((p : ℝ) - 1)) := by ring
          rw [hmul]
          exact div_le_div_of_nonneg_left (by norm_num) (by nlinarith) (by nlinarith)
        linarith
    · omega
    · simp only [Real.log_one, neg_zero, le_refl, true_and]
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2
      have hle : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 / ((p : ℝ) - 2) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      linarith
    · simp
  have hfin_le : ∀ s : Finset ℕ, (∑ p ∈ s, -g p) ≤ 2 := by
    intro s
    let M := s.sup id + 2
    have hsub : s.filter (fun p => 3 ≤ p) ⊆ Finset.Icc 3 (M + 1) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hps, hp3⟩
      have hle : p ≤ s.sup id := Finset.le_sup (f := id) hps
      exact Finset.mem_Icc.mpr ⟨hp3, by omega⟩
    calc (∑ p ∈ s, -g p)
        ≤ ∑ p ∈ s, (if 3 ≤ p then 2 * ((1 : ℝ) / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1)) else 0) :=
          Finset.sum_le_sum fun p _ => (hneg_g_le p).2
      _ = ∑ p ∈ s.filter (fun p => 3 ≤ p),
            2 * ((1 : ℝ) / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1)) := by
          rw [Finset.sum_filter]
      _ ≤ ∑ p ∈ Finset.Icc 3 (M + 1),
            2 * ((1 : ℝ) / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro p hp _
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hp).1
          have hle : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 / ((p : ℝ) - 2) :=
            one_div_le_one_div_of_le (by linarith) (by linarith)
          linarith
      _ = 2 * ∑ p ∈ Finset.Icc 3 (M + 1), ((1 : ℝ) / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1)) := by
          rw [← Finset.mul_sum]
      _ = 2 * ∑ k ∈ Finset.Icc 2 M, ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
          congr 1
          refine Finset.sum_bij (fun p _ => p - 1) ?_ ?_ ?_ ?_
          · intro p hp; rcases Finset.mem_Icc.mp hp with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro p₁ hp₁ p₂ hp₂ h; have := (Finset.mem_Icc.mp hp₁).1; have := (Finset.mem_Icc.mp hp₂).1; omega
          · intro k hk; rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
            exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro p hp
            have hp3 : 3 ≤ p := (Finset.mem_Icc.mp hp).1
            have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
            rw [hcast]
            ring_nf
      _ ≤ 2 * 1 := by
          have hM : M = (M - 1) + 1 := by omega
          rw [hM]
          exact mul_le_mul_of_nonneg_left (telescope_inv_mul_le (M - 1)) (by norm_num)
      _ = 2 := by norm_num
  have hsum_neg : Summable (fun p => -g p) :=
    summable_of_sum_le (fun p => (hneg_g_le p).1) hfin_le
  have hsum_g : Summable g := by
    have := hsum_neg.neg
    simpa using this
  have htsum_ge : -2 ≤ ∑' p, g p := by
    have h1 : (∑' p, -g p) ≤ 2 := Real.tsum_le_of_sum_le (fun p => (hneg_g_le p).1) hfin_le
    rw [tsum_neg] at h1
    linarith
  have hhasprod : HasProd f (Real.exp (∑' p, g p)) := by
    rw [HasProd]
    have htend : Tendsto (fun s : Finset ℕ => Real.exp (∑ p ∈ s, g p)) atTop (𝓝 (Real.exp (∑' p, g p))) :=
      (Real.continuous_exp.tendsto _).comp hsum_g.hasSum
    refine htend.congr fun s => ?_
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun p _ => Real.exp_log (hf_pos p)
  rw [hhasprod.tprod_eq]
  have hexp2 : Real.exp (-2 : ℝ) ≥ 1 / 10 := by
    have hlt : Real.exp (1 : ℝ) < 3 := by
      have := Real.exp_one_lt_d9
      linarith
    have hsq : Real.exp (2 : ℝ) < 10 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (1 : ℝ)]
    rw [Real.exp_neg, one_div]
    exact (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mpr hsq.le
  exact hexp2.trans (Real.exp_le_exp.mpr htsum_ge)

private lemma real_one_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : (1 : ℝ) ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma singular_ge_one (N : ℕ) :
    (1 : ℝ) ≤ ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  apply real_one_le_prod
  intro p hp
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (Finset.mem_filter.mp hp).2; omega)
  rw [one_le_div (by linarith)]
  linarith

private lemma log_sq_div_rpow_tendsto_zero :
    Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ (1 / 10 : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 20 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ => (Real.log x / x ^ (1 / 20 : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa using h1.pow 2
  have h3 : Tendsto (fun N : ℕ => (Real.log (N : ℝ) / (N : ℝ) ^ (1 / 20 : ℝ)) ^ 2) atTop (𝓝 0) :=
    h2.comp tendsto_natCast_atTop_atTop
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [div_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
  norm_num

lemma tail_bound (η : ℝ) (hη : 0 < η) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 20 → δ < d₀ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
        let L := Real.log (N : ℝ)
        let c : ℝ := 1 / 2 - δ
        let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
          ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
        let M := σ * (N : ℝ) / L ^ 2
        let lo := (N : ℝ) / L ^ 300
        let X := (Finset.Icc (2 : ℕ) (N - 2)).filter fun (x : ℕ) =>
          x.Coprime N ∧ lo ≤ (x : ℝ) ∧ lo ≤ ((N - x : ℕ) : ℝ)
        let br : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun f g => (∑ x ∈ X, f x * g (N - x)) / M
        let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r ^ 3 ∧ (r : ℝ) ≤ (N : ℝ) ^ c
        let P : ℕ → ℝ := fun n => if n.Prime then 1 else 0
        let Ω : ℕ → ℕ := fun n => ∑ r ∈ n.primeFactors, n.factorization r
        let J : ℕ → ℝ := fun n => if Ω n = 2 ∧ (∀ r ∈ n.primeFactors, N < r ^ 3) ∧ A n = ∅ then 1 else 0
        br P J ≤ η := by
  classical
  refine ⟨min (1 / 100) (η / 100000), by positivity, fun δ hδ0 _ hδd => ?_⟩
  have hδ100 : δ < 1 / 100 := lt_of_lt_of_le hδd (min_le_left _ _)
  have hδη : δ < η / 100000 := lt_of_lt_of_le hδd (min_le_right _ _)
  have hlog_atTop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev1 : ∀ᶠ N : ℕ in atTop, (10 : ℝ) ^ 6 ≤ Real.log (N : ℝ) :=
    hlog_atTop.eventually_ge_atTop ((10 : ℝ) ^ 6)
  have hev2 : ∀ᶠ N : ℕ in atTop, 80000 / η ≤ Real.log (N : ℝ) :=
    hlog_atTop.eventually_ge_atTop (80000 / η)
  have hev3 : ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ (1 / 10 : ℝ) < η / 20 :=
    log_sq_div_rpow_tendsto_zero.eventually (gt_mem_nhds (by positivity))
  have hev4 : ∀ᶠ N : ℕ in atTop, 10 ≤ N := eventually_ge_atTop 10
  rcases Filter.eventually_atTop.mp (hev1.and (hev2.and (hev3.and hev4))) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN hEven => ?_⟩
  rcases hN₀ N hN with ⟨hL6, hLη, hTail, hN10⟩
  intro L c σ M lo X br A P Ω J
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  let S : ℝ := ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
  have hS_ge1 : 1 ≤ S := singular_ge_one N
  have hS_pos : 0 < S := by linarith
  have hσ_ge : (1 / 5 : ℝ) * S ≤ σ := by
    have hC2 := twin_const_ge_tenth
    dsimp only [σ, S]
    nlinarith
  have hσ_pos : 0 < σ := by linarith
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  let w : ℝ := (N : ℝ) ^ (2 * δ)
  have hw1 : 1 ≤ w := Real.one_le_rpow hN_ge1 (by linarith)
  have hwU : w ≤ (N : ℝ) ^ (1 / 50 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  let bad := (Finset.Ico 2 N).filter fun p =>
    p.Prime ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ p + r * q = N ∧ (q : ℝ) ≤ w * (r : ℝ)
  have hsum_le_bad : (∑ x ∈ X, P x * J (N - x)) ≤ (bad.card : ℝ) := by
    have h1 : (∑ x ∈ X, P x * J (N - x)) ≤ ∑ x ∈ X, if x ∈ bad then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro x hx
      by_cases hP : x.Prime
      · by_cases hJ : Ω (N - x) = 2 ∧ (∀ r ∈ (N - x).primeFactors, N < r ^ 3) ∧ A (N - x) = ∅
        · have hx_bad : x ∈ bad := by
            have hx_icc := (Finset.mem_filter.mp hx).1
            rcases Finset.mem_Icc.mp hx_icc with ⟨hx2, hxN2⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hx2, by omega⟩, hP, ?_⟩
            rcases semiprime_of_bigOmega_two (by omega : 2 ≤ N - x) hJ.1 with ⟨r, q, hr, hq, hrq, hmul⟩
            refine ⟨r, q, hr, hq, hrq, by omega, ?_⟩
            have hr_mem : r ∈ (N - x).primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hr, hmul ▸ dvd_mul_right r q, by omega⟩
            have hr_cube : N < r ^ 3 := hJ.2.1 r hr_mem
            have hr_gt : (N : ℝ) ^ c < (r : ℝ) := by
              by_contra hle
              push Not at hle
              have hmemA : r ∈ A (N - x) := Finset.mem_filter.mpr ⟨hr_mem, hr_cube, hle⟩
              rw [hJ.2.2] at hmemA
              exact Finset.notMem_empty r hmemA
            have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr.pos
            have hprod_le : (r : ℝ) * (q : ℝ) ≤ (N : ℝ) := by
              have : r * q ≤ N := by omega
              exact_mod_cast this
            have hNc_sq : (N : ℝ) ^ (1 - 2 * δ) ≤ (r : ℝ) ^ 2 := by
              have hpow : ((N : ℝ) ^ c) ^ (2 : ℕ) = (N : ℝ) ^ (1 - 2 * δ) := by
                rw [← Real.rpow_mul_natCast hN_pos.le]
                congr 1; dsimp only [c]; ring
              rw [← hpow]
              exact pow_le_pow_left₀ (Real.rpow_nonneg hN_pos.le _) hr_gt.le 2
            have hN_split : (N : ℝ) = w * (N : ℝ) ^ (1 - 2 * δ) := by
              dsimp only [w]
              rw [← Real.rpow_add hN_pos, show 2 * δ + (1 - 2 * δ) = 1 by ring, Real.rpow_one]
            have hwr2 : (r : ℝ) * (q : ℝ) ≤ (r : ℝ) * (w * (r : ℝ)) := by
              calc (r : ℝ) * (q : ℝ) ≤ (N : ℝ) := hprod_le
                _ = w * (N : ℝ) ^ (1 - 2 * δ) := hN_split
                _ ≤ w * (r : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hNc_sq (by linarith)
                _ = (r : ℝ) * (w * (r : ℝ)) := by ring
            exact le_of_mul_le_mul_left hwr2 hr_pos
          dsimp only [P, J]
          rw [ite_eq_left_iff.mpr (fun h => absurd hP h), ite_eq_left_iff.mpr (fun h => absurd hJ h),
            ite_eq_left_iff.mpr (fun h => absurd hx_bad h), mul_one]
        · simp only [P, J, hP, hJ, ↓reduceIte, mul_zero]
          split_ifs <;> norm_num
      · simp only [P, hP, ↓reduceIte, zero_mul]
        split_ifs <;> norm_num
    calc (∑ x ∈ X, P x * J (N - x))
        ≤ ∑ x ∈ X, if x ∈ bad then (1 : ℝ) else 0 := h1
      _ = ((X.filter (· ∈ bad)).card : ℝ) := by rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]; simp
      _ ≤ (bad.card : ℝ) := by
          exact_mod_cast Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)
  have hbud := Conjectures.Goldbach.AlpogeLiuChenGrowingRatioSectorJointBudget N w hL6 hEven hw1 hwU
  dsimp only at hbud
  have hlogw : Real.log w = 2 * δ * L := by
    dsimp only [w, L]
    exact Real.log_rpow hN_pos (2 * δ)
  rw [hlogw] at hbud
  have hM_ge : (1 / 5 : ℝ) * S * (N : ℝ) / L ^ 2 ≤ M := by
    dsimp only [M]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hσ_ge hN_pos.le) (sq_nonneg L)
  have hbr_le : br P J ≤ (bad.card : ℝ) / ((1 / 5 : ℝ) * S * (N : ℝ) / L ^ 2) := by
    dsimp only [br]
    calc (∑ x ∈ X, P x * J (N - x)) / M
        ≤ (bad.card : ℝ) / M := div_le_div_of_nonneg_right hsum_le_bad hM_pos.le
      _ ≤ (bad.card : ℝ) / ((1 / 5 : ℝ) * S * (N : ℝ) / L ^ 2) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hM_ge
  have hdiv_bud :
      (4000 * S * (N : ℝ) * (1 + 2 * δ * L) / L ^ 3 + (N : ℝ) ^ (9 / 10 : ℝ)) /
        ((1 / 5 : ℝ) * S * (N : ℝ) / L ^ 2) =
      20000 / L + 40000 * δ + 5 * (L ^ 2 / (N : ℝ) ^ (1 / 10 : ℝ)) / S := by
    have hNpow : (N : ℝ) ^ (9 / 10 : ℝ) / (N : ℝ) = 1 / (N : ℝ) ^ (1 / 10 : ℝ) := by
      have hsplit : (N : ℝ) = (N : ℝ) ^ (9 / 10 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_add hN_pos, show (9 / 10 : ℝ) + 1 / 10 = 1 by norm_num, Real.rpow_one]
      have h10 : (N : ℝ) ^ (1 / 10 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
      rw [div_eq_div_iff hN_pos.ne' h10, one_mul]
      exact hsplit.symm
    have hLne : L ≠ 0 := hL_pos.ne'
    have hSne : S ≠ 0 := hS_pos.ne'
    have hNne : (N : ℝ) ≠ 0 := hN_pos.ne'
    have h10ne : (N : ℝ) ^ (1 / 10 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
    calc (4000 * S * (N : ℝ) * (1 + 2 * δ * L) / L ^ 3 + (N : ℝ) ^ (9 / 10 : ℝ)) /
            ((1 / 5 : ℝ) * S * (N : ℝ) / L ^ 2)
        = (4000 * S * (N : ℝ) * (1 + 2 * δ * L) / L ^ 3) / ((1 / 5 : ℝ) * S * (N : ℝ) / L ^ 2) +
          (N : ℝ) ^ (9 / 10 : ℝ) / ((1 / 5 : ℝ) * S * (N : ℝ) / L ^ 2) := add_div ..
      _ = (20000 / L + 40000 * δ) +
          5 * L ^ 2 * ((N : ℝ) ^ (9 / 10 : ℝ) / (N : ℝ)) / S := by
          congr 1
          · field_simp [hLne, hSne, hNne]; ring
          · field_simp [hLne, hSne, hNne]
      _ = 20000 / L + 40000 * δ + 5 * (L ^ 2 / (N : ℝ) ^ (1 / 10 : ℝ)) / S := by
          rw [hNpow]; field_simp [hSne, h10ne]
  have h1 : 20000 / L ≤ η / 4 := by
    rw [div_le_iff₀ hL_pos]
    have hmul := (div_le_iff₀ hη).mp hLη
    linarith
  have h2 : 40000 * δ ≤ 2 * η / 5 := by linarith
  have h3 : 5 * (L ^ 2 / (N : ℝ) ^ (1 / 10 : ℝ)) / S ≤ η / 4 := by
    have hdivS : 5 * (L ^ 2 / (N : ℝ) ^ (1 / 10 : ℝ)) / S ≤ 5 * (L ^ 2 / (N : ℝ) ^ (1 / 10 : ℝ)) :=
      div_le_self (by positivity) hS_ge1
    dsimp only [L] at hdivS ⊢
    linarith
  have hstep : (bad.card : ℝ) / ((1 / 5 : ℝ) * S * (N : ℝ) / L ^ 2) ≤
      (4000 * S * (N : ℝ) * (1 + 2 * δ * L) / L ^ 3 + (N : ℝ) ^ (9 / 10 : ℝ)) /
        ((1 / 5 : ℝ) * S * (N : ℝ) / L ^ 2) :=
    div_le_div_of_nonneg_right hbud (by positivity)
  have htot := hbr_le.trans (hstep.trans (le_of_eq hdiv_bud))
  linarith

end Conjectures.Goldbach.SurplusAffineTailAux

theorem Conjectures.Goldbach.SurplusAffineTail : (by
  classical
  exact
    ∀ η : ℝ, 0 < η → ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ δ : ℝ, 0 < δ → δ < 1/20 → δ < d₀ →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let M := σ * (N : ℝ) / L^2
    let lo := (N : ℝ)/L^300
    let X := (Finset.Icc (2:ℕ) (N-2)).filter fun (x : ℕ) => x.Coprime N ∧ lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ)
    let br : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun f g => (∑ x ∈ X, f x * g (N-x)) / M
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let P : ℕ → ℝ := fun n => if n.Prime then 1 else 0
    let Ω : ℕ → ℕ := fun n => ∑ r ∈ n.primeFactors, n.factorization r
    let J : ℕ → ℝ := fun n => if Ω n = 2 ∧ (∀ r ∈ n.primeFactors, N < r^3) ∧ A n = ∅ then 1 else 0
    br P J ≤ η) := by
  exact Conjectures.Goldbach.SurplusAffineTailAux.tail_bound
