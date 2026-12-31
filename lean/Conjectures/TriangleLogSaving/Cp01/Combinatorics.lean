import Mathlib
import Conjectures.TriangleLogSaving.Cp01.TriRegion

namespace Conjectures.TriangleLogSaving.Cp01

open Filter Topology
open scoped Classical

noncomputable def cpI (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun x => n ≤ 4 * x ∧ 2 * x < n

noncomputable def cpP (x : ℕ) : Finset ℕ :=
  x.primeFactors.filter fun p => p ^ 2 ≤ x

noncomputable def cpCost (n x : ℕ) : ℕ :=
  if ¬ x.Prime ∧ n < x.minFac ^ 5 then
    let k := ∑ p ∈ cpP x, ∑ q ∈ cpP x,
      if p < q ∧ (p * q) ^ 2 ≤ x then (1 : ℕ)
      else if p ≤ q ∧ p * q ∣ x ∧ x < (p * q) ^ 2 ∧ (p * q) ^ 3 < x ^ 2 then 2 else 0
    3 * (cpP x).card - (3 + k)
  else (0 : ℕ)

noncomputable def cpT (n : ℕ) : ℕ :=
  ((cpI n).filter fun x => ¬ x.Prime ∧ n < x.minFac ^ 3 ∧ x.minFac ^ 5 ≤ n ^ 2).card

noncomputable def cpU (n : ℕ) : ℕ :=
  ((cpI n).filter fun x => ¬ x.Prime ∧ n < x.minFac ^ 3 ∧ n ^ 2 < x.minFac ^ 5).card

noncomputable def cpK (n : ℕ) : ℕ :=
  ∑ x ∈ cpI n, cpCost n x

/-- If `x ∈ cpI n` is composite and `n < x.minFac ^ 3`, then `x = p * q` with `p = x.minFac ≤ q` both prime. -/
private lemma semiprime_of_minFac_cube_gt {n x : ℕ} (hn : 4 ≤ n) (hx : x ∈ cpI n)
    (hcomp : ¬ x.Prime) (hcub : n < x.minFac ^ 3) :
    let p := x.minFac
    let q := x / p
    p.Prime ∧ q.Prime ∧ p ≤ q ∧ x = p * q := by
  simp only [cpI, Finset.mem_filter, Finset.mem_range] at hx
  have hx1 : 1 ≤ x := by omega
  have hx_ne1 : x ≠ 1 := by intro h; rw [h, Nat.minFac_one] at hcub; omega
  have hp : x.minFac.Prime := Nat.minFac_prime hx_ne1
  have hpdvd : x.minFac ∣ x := Nat.minFac_dvd x
  set p := x.minFac
  set q := x / p
  have hmul : x = p * q := (Nat.mul_div_cancel' hpdvd).symm
  have hp2 : p ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hcomp
  have hpq : p ≤ q := by nlinarith [hp2, hmul, hp.pos]
  have hq2 : 2 ≤ q := le_trans hp.two_le hpq
  have hq_prime : q.Prime := by
    by_contra hq_not
    have hqm_p : q.minFac.Prime := Nat.minFac_prime (by omega)
    have hqm_dvd : q.minFac ∣ x := dvd_trans (Nat.minFac_dvd q) ⟨p, by linarith [hmul]⟩
    have hp_le_qm : p ≤ q.minFac := Nat.minFac_le_of_dvd hqm_p.two_le hqm_dvd
    have hqm_sq : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hq_not
    have hp2_le_q : p ^ 2 ≤ q := le_trans (Nat.pow_le_pow_left hp_le_qm 2) hqm_sq
    have hcube : p ^ 3 ≤ x := by nlinarith [hp2_le_q, hmul, hp.pos]
    omega
  exact ⟨hp, hq_prime, hpq, hmul⟩

/-- Exact formula for `cpT n` when `n ≥ 1024`. -/
private lemma cpT_eq_semiprime_sum {n : ℕ} (hn : 1024 ≤ n) :
    cpT n = ∑ p ∈ primesIn ((n : ℝ) ^ (1 / 3 : ℝ)) ((n : ℝ) ^ (2 / 5 : ℝ)), primeCountI n p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_lt : ∀ p : ℕ, (n : ℝ) ^ (1 / 3 : ℝ) < (p : ℝ) ↔ n < p ^ 3 := by
    intro p
    constructor
    · intro h
      have h3 := Real.rpow_lt_rpow (Real.rpow_nonneg hn_pos.le _) h (by norm_num : (0 : ℝ) < 3)
      rw [← Real.rpow_mul hn_pos.le, show (1 / 3 : ℝ) * 3 = 1 by norm_num, Real.rpow_one,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h3
      exact_mod_cast h3
    · intro h
      have h' : (n : ℝ) < (p : ℝ) ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact_mod_cast h
      have h3 := Real.rpow_lt_rpow hn_pos.le h' (by norm_num : (0 : ℝ) < 1 / 3)
      rw [← Real.rpow_mul (Nat.cast_nonneg p), show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h3
      exact h3
  have hpow_le : ∀ p : ℕ, (p : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) ↔ p ^ 5 ≤ n ^ 2 := by
    intro p
    constructor
    · intro h
      have h5 := Real.rpow_le_rpow (Nat.cast_nonneg p) h (by norm_num : (0 : ℝ) ≤ 5)
      rw [← Real.rpow_mul hn_pos.le, show (2 / 5 : ℝ) * 5 = 2 by norm_num,
        show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h5
      exact_mod_cast h5
    · intro h
      have h' : (p : ℝ) ^ (5 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact_mod_cast h
      have h5 := Real.rpow_le_rpow (by positivity) h' (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rw [← Real.rpow_mul (Nat.cast_nonneg p), ← Real.rpow_mul hn_pos.le,
        show (5 : ℝ) * (1 / 5) = 1 by norm_num, Real.rpow_one, show (2 : ℝ) * (1 / 5) = 2 / 5 by norm_num] at h5
      exact h5
  -- Bijection between `cpT` set and `Sigma` over `p ∈ primesIn`, `q ∈ primeCountI`:
  set S_T := (cpI n).filter fun x => ¬ x.Prime ∧ n < x.minFac ^ 3 ∧ x.minFac ^ 5 ≤ n ^ 2
  set P_set := primesIn ((n : ℝ) ^ (1 / 3 : ℝ)) ((n : ℝ) ^ (2 / 5 : ℝ))
  set Q_set : ℕ → Finset ℕ := fun p => (Finset.range n).filter (fun q => q.Prime ∧ n ≤ 4 * (p * q) ∧ 2 * (p * q) < n)
  have hbij : S_T.card = (P_set.sigma Q_set).card := by
    refine Finset.card_bij (fun x _ => ⟨x.minFac, x / x.minFac⟩) ?_ ?_ ?_
    · intro x hx
      simp only [S_T, Finset.mem_filter] at hx
      obtain ⟨hp, hq, _, hmul⟩ := semiprime_of_minFac_cube_gt (by omega) hx.1 hx.2.1 hx.2.2.1
      simp only [cpI, Finset.mem_filter, Finset.mem_range] at hx
      rw [Finset.mem_sigma, mem_primesIn (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _)]
      refine ⟨⟨hp, (hpow_lt _).mpr hx.2.2.1, (hpow_le _).mpr hx.2.2.2⟩, ?_⟩
      simp only [Q_set, Finset.mem_filter, Finset.mem_range]
      have hq_lt : x / x.minFac < n := lt_of_le_of_lt (Nat.div_le_self x _) hx.1.1
      rw [← hmul]
      exact ⟨hq_lt, hq, hx.1.2.1, hx.1.2.2⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [S_T, Finset.mem_filter] at hx₁ hx₂
      obtain ⟨_, _, _, hmul₁⟩ := semiprime_of_minFac_cube_gt (by omega) hx₁.1 hx₁.2.1 hx₁.2.2.1
      obtain ⟨_, _, _, hmul₂⟩ := semiprime_of_minFac_cube_gt (by omega) hx₂.1 hx₂.2.1 hx₂.2.2.1
      have hf := congr_arg Sigma.fst heq
      have hs := congr_arg Sigma.snd heq
      dsimp at hf hs
      rw [hmul₁, hmul₂, hs, hf]
    · rintro ⟨p, q⟩ hpq
      rw [Finset.mem_sigma, mem_primesIn (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _)] at hpq
      rcases hpq with ⟨⟨hp, hp_lo, hp_hi⟩, hq_mem⟩
      simp only [Q_set, Finset.mem_filter, Finset.mem_range] at hq_mem
      rcases hq_mem with ⟨_, hq, h4pq, h2pq⟩
      have hp3 : n < p ^ 3 := (hpow_lt p).mp hp_lo
      have hp5 : p ^ 5 ≤ n ^ 2 := (hpow_le p).mp hp_hi
      have hp_lt_q : p < q := by
        by_contra hle
        push Not at hle
        have h1 : 4 * p ^ 2 ≥ n := by nlinarith
        have h2 : n ^ 5 ≤ (4 * p ^ 2) ^ 5 := Nat.pow_le_pow_left h1 5
        have h3 : (4 * p ^ 2) ^ 5 = 1024 * (p ^ 5) ^ 2 := by ring
        have h4 : (p ^ 5) ^ 2 ≤ (n ^ 2) ^ 2 := Nat.pow_le_pow_left hp5 2
        have h5 : n ^ 5 ≤ 1024 * n ^ 4 := by nlinarith [h2, h3, h4]
        -- Wait: when `n = 1024`, `4 * p^2 = n` gives `p^2 = 256 ⇒ p = 16` not prime! Since `p.Prime`, `p^5 < n^2` or `p < q`!
        have hneq : p ^ 2 * 4 ≠ n := by
          intro heq
          have h5' : 1024 * (p ^ 5) ^ 2 = n ^ 5 := by
            have : (4 * p ^ 2) ^ 5 = n ^ 5 := by rw [← heq]; ring
            linarith
          have h4_eq : n = 1024 := by
            have hle1 : n ^ 5 ≤ 1024 * n ^ 4 := by nlinarith [h4, h5']
            have hge1 : 1024 * n ^ 4 ≤ n ^ 5 := by nlinarith [hn, pow_pos (by omega : 0 < n) 4]
            have hmul_eq : n * n ^ 4 = 1024 * n ^ 4 := by nlinarith [hle1, hge1]
            exact Nat.eq_of_mul_eq_mul_right (pow_pos (by omega : 0 < n) 4) hmul_eq
          rw [h4_eq] at heq
          have hp16 : p = 16 := by nlinarith
          rw [hp16] at hp; norm_num at hp
        have hlt : n < 4 * p ^ 2 := lt_of_le_of_ne h1 (by omega)
        have h2' : n ^ 5 < (4 * p ^ 2) ^ 5 := Nat.pow_lt_pow_left hlt (by norm_num)
        have : n ^ 5 < 1024 * n ^ 4 := by nlinarith [h2', h3, h4]
        have : n ^ 4 * 1024 ≤ n ^ 5 := by nlinarith [hn, pow_pos (by omega : 0 < n) 4]
        omega
      have hmin : (p * q).minFac = p := by
        have h1 : (p * q).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
        have h2 : (p * q).minFac ∣ p * q := Nat.minFac_dvd (p * q)
        have h3 := (Nat.Prime.dvd_mul (Nat.minFac_prime (by nlinarith [hp.two_le, hq.two_le]))).mp h2
        rcases h3 with hdp | hdq
        · have heq := (Nat.prime_dvd_prime_iff_eq (Nat.minFac_prime (by nlinarith [hp.two_le, hq.two_le])) hp).mp hdp
          exact heq
        · have heq := (Nat.prime_dvd_prime_iff_eq (Nat.minFac_prime (by nlinarith [hp.two_le, hq.two_le])) hq).mp hdq
          omega
      have hcomp : ¬ (p * q).Prime := Nat.not_prime_mul hp.ne_one hq.ne_one
      refine ⟨p * q, ?_, ?_⟩
      · simp only [S_T, cpI, Finset.mem_filter, Finset.mem_range]
        exact ⟨⟨by omega, h4pq, h2pq⟩, hcomp, by rw [hmin]; exact hp3, by rw [hmin]; exact hp5⟩
      · exact Sigma.ext hmin (by simp [hmin, Nat.mul_div_cancel_left q hp.pos])
  rw [cpT, hbij, Finset.card_sigma]
  rfl

/-- Asymptotic limit of `cpT n`: `cpT n / (n / (4 log n)) → log (4 / 3)`. -/
theorem cpT_tendsto :
    Tendsto (fun n : ℕ => (cpT n : ℝ) / ((n : ℝ) / (4 * Real.log (n : ℝ))))
      atTop (nhds (Real.log (4 / 3))) := by
  have h := semiprime_box_tendsto (α := (1 / 3 : ℝ)) (β := (2 / 5 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hlim : Real.log ((2 / 5 : ℝ) / (1 - 2 / 5)) - Real.log ((1 / 3 : ℝ) / (1 - 1 / 3)) = Real.log (4 / 3) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; congr 1; norm_num
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1024] with n hn
  rw [cpT_eq_semiprime_sum hn, Nat.cast_sum]

/-- Sandwich `cpU n` between two semiprime boxes when `1024 ≤ n` and `4 < n ^ (2 * δ)`. -/
private lemma cpU_sandwich {n : ℕ} (hn : 1024 ≤ n) {δ : ℝ} (_hδ_pos : 0 < δ) (_hδ_small : δ ≤ 1 / 20)
    (h4lt : (4 : ℝ) < (n : ℝ) ^ (2 * δ)) :
    (∑ p ∈ primesIn ((n : ℝ) ^ (2 / 5 : ℝ)) ((n : ℝ) ^ (1 / 2 - δ)), primeCountI n p) ≤ cpU n ∧
    cpU n ≤ (∑ p ∈ primesIn ((n : ℝ) ^ (2 / 5 : ℝ)) ((n : ℝ) ^ (1 / 2 : ℝ)), primeCountI n p) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow25 : ∀ p : ℕ, (n : ℝ) ^ (2 / 5 : ℝ) < (p : ℝ) ↔ n ^ 2 < p ^ 5 := by
    intro p; constructor
    · intro h
      have h5 := Real.rpow_lt_rpow (Real.rpow_nonneg hn_pos.le _) h (by norm_num : (0 : ℝ) < 5)
      rw [← Real.rpow_mul hn_pos.le, show (2 / 5 : ℝ) * 5 = 2 by norm_num,
        show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h5
      exact_mod_cast h5
    · intro h
      have h' : (n : ℝ) ^ (2 : ℝ) < (p : ℝ) ^ (5 : ℝ) := by
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact_mod_cast h
      have h5 := Real.rpow_lt_rpow (by positivity) h' (by norm_num : (0 : ℝ) < 1 / 5)
      rw [← Real.rpow_mul (Nat.cast_nonneg p), ← Real.rpow_mul hn_pos.le,
        show (5 : ℝ) * (1 / 5) = 1 by norm_num, Real.rpow_one, show (2 : ℝ) * (1 / 5) = 2 / 5 by norm_num] at h5
      exact h5
  have hlt_pq_of_hi : ∀ {p q : ℕ}, (p : ℝ) ≤ (n : ℝ) ^ (1 / 2 - δ) → n ≤ 4 * (p * q) → p < q := by
    intro p q hp_hi h4pq
    have hp2 : (p : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 - 2 * δ) := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_hi 2
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 - δ)) 2, ← Real.rpow_mul hn_pos.le,
        show (1 / 2 - δ) * ((2 : ℕ) : ℝ) = 1 - 2 * δ by push_cast; ring] at hsq
      exact hsq
    have hm := mul_lt_mul_of_pos_right h4lt (Real.rpow_pos_of_pos hn_pos (1 - 2 * δ))
    rw [← Real.rpow_add hn_pos, show 2 * δ + (1 - 2 * δ) = 1 by ring, Real.rpow_one] at hm
    have h4p2_nat : 4 * p ^ 2 < n := by exact_mod_cast (by nlinarith only [hp2, hm] : (4 : ℝ) * (p : ℝ) ^ 2 < (n : ℝ))
    nlinarith only [h4p2_nat, h4pq]
  set Q_set : ℕ → Finset ℕ := fun p => (Finset.range n).filter (fun q => q.Prime ∧ n ≤ 4 * (p * q) ∧ 2 * (p * q) < n)
  have hU_le : cpU n ≤ ∑ p ∈ primesIn ((n : ℝ) ^ (2 / 5 : ℝ)) ((n : ℝ) ^ (1 / 2 : ℝ)), primeCountI n p := by
    rw [cpU, show ∑ p ∈ primesIn ((n : ℝ) ^ (2 / 5 : ℝ)) ((n : ℝ) ^ (1 / 2 : ℝ)), primeCountI n p =
      ((primesIn ((n : ℝ) ^ (2 / 5 : ℝ)) ((n : ℝ) ^ (1 / 2 : ℝ))).sigma Q_set).card by rw [Finset.card_sigma]; rfl]
    refine Finset.card_le_card_of_injOn (fun x => ⟨x.minFac, x / x.minFac⟩) ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter] at hx
      obtain ⟨hp, hq, hpq, hmul⟩ := semiprime_of_minFac_cube_gt (by omega) hx.1 hx.2.1 hx.2.2.1
      simp only [cpI, Finset.mem_filter, Finset.mem_range] at hx
      rw [Finset.mem_coe, Finset.mem_sigma, mem_primesIn (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _)]
      have hp_le_half : (x.minFac : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
        have hsq : x.minFac ^ 2 ≤ n := by nlinarith [hpq, hmul, hx.1.2.2]
        have hsq' : (x.minFac : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact_mod_cast hsq
        have h2 := Real.rpow_le_rpow (by positivity) hsq' (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rwa [← Real.rpow_mul (Nat.cast_nonneg _), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h2
      refine ⟨⟨hp, (hpow25 _).mpr hx.2.2.2, hp_le_half⟩, ?_⟩
      simp only [Q_set, Finset.mem_filter, Finset.mem_range]
      rw [← hmul]
      exact ⟨lt_of_le_of_lt (Nat.div_le_self x _) hx.1.1, hq, hx.1.2.1, hx.1.2.2⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
      obtain ⟨_, _, _, hmul₁⟩ := semiprime_of_minFac_cube_gt (by omega) hx₁.1 hx₁.2.1 hx₁.2.2.1
      obtain ⟨_, _, _, hmul₂⟩ := semiprime_of_minFac_cube_gt (by omega) hx₂.1 hx₂.2.1 hx₂.2.2.1
      have hf := congr_arg Sigma.fst heq; have hs := congr_arg Sigma.snd heq; dsimp at hf hs
      rw [hmul₁, hmul₂, hs, hf]
  have hU_ge : ∑ p ∈ primesIn ((n : ℝ) ^ (2 / 5 : ℝ)) ((n : ℝ) ^ (1 / 2 - δ)), primeCountI n p ≤ cpU n := by
    rw [cpU, show ∑ p ∈ primesIn ((n : ℝ) ^ (2 / 5 : ℝ)) ((n : ℝ) ^ (1 / 2 - δ)), primeCountI n p =
      ((primesIn ((n : ℝ) ^ (2 / 5 : ℝ)) ((n : ℝ) ^ (1 / 2 - δ))).sigma Q_set).card by rw [Finset.card_sigma]; rfl]
    refine Finset.card_le_card_of_injOn (fun pq => pq.1 * pq.2) ?_ ?_
    · rintro ⟨p, q⟩ hpq
      rw [Finset.mem_coe, Finset.mem_sigma, mem_primesIn (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _)] at hpq
      rcases hpq with ⟨⟨hp, hp_lo, hp_hi⟩, hq_mem⟩
      simp only [Q_set, Finset.mem_filter, Finset.mem_range] at hq_mem
      rcases hq_mem with ⟨_, hq, h4pq, h2pq⟩
      have hp5 : n ^ 2 < p ^ 5 := (hpow25 p).mp hp_lo
      have hp3 : n < p ^ 3 := by
        have h2 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
        have h3 := Real.rpow_lt_rpow (Real.rpow_nonneg hn_pos.le _) (lt_of_le_of_lt h2 hp_lo) (by norm_num : (0 : ℝ) < 3)
        rw [← Real.rpow_mul hn_pos.le, show (1 / 3 : ℝ) * 3 = 1 by norm_num, Real.rpow_one,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h3
        exact_mod_cast h3
      have hp_lt_q : p < q := hlt_pq_of_hi hp_hi h4pq
      have hmin : (p * q).minFac = p := by
        have h1 : (p * q).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
        have hmp : (p * q).minFac.Prime := Nat.minFac_prime (by nlinarith only [hp.two_le, hq.two_le])
        rcases (Nat.Prime.dvd_mul hmp).mp (Nat.minFac_dvd (p * q)) with hdp | hdq
        · exact (Nat.prime_dvd_prime_iff_eq hmp hp).mp hdp
        · have := (Nat.prime_dvd_prime_iff_eq hmp hq).mp hdq; omega
      simp only [Finset.mem_coe, cpI, Finset.mem_filter, Finset.mem_range]
      exact ⟨⟨by omega, h4pq, h2pq⟩, Nat.not_prime_mul hp.ne_one hq.ne_one, by rw [hmin]; exact hp3, by rw [hmin]; exact hp5⟩
    · rintro ⟨p₁, q₁⟩ h₁ ⟨p₂, q₂⟩ h₂ heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_sigma, mem_primesIn (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _)] at h₁ h₂
      simp only [Q_set, Finset.mem_filter, Finset.mem_range] at h₁ h₂
      have h1lt := hlt_pq_of_hi h₁.1.2.2 h₁.2.2.2.1
      have h2lt := hlt_pq_of_hi h₂.1.2.2 h₂.2.2.2.1
      have hp1_eq : p₁ = p₂ := by
        have hd : p₁ ∣ p₂ * q₂ := by rw [← heq]; exact dvd_mul_right p₁ q₁
        rcases (Nat.Prime.dvd_mul h₁.1.1).mp hd with hdp | hdq
        · exact (Nat.prime_dvd_prime_iff_eq h₁.1.1 h₂.1.1).mp hdp
        · have h12 := (Nat.prime_dvd_prime_iff_eq h₁.1.1 h₂.2.2.1).mp hdq
          have hd2 : p₂ ∣ p₁ * q₁ := by rw [heq]; exact dvd_mul_right p₂ q₂
          rcases (Nat.Prime.dvd_mul h₂.1.1).mp hd2 with hdp2 | hdq2
          · exact ((Nat.prime_dvd_prime_iff_eq h₂.1.1 h₁.1.1).mp hdp2).symm
          · have h21 := (Nat.prime_dvd_prime_iff_eq h₂.1.1 h₁.2.2.1).mp hdq2; omega
      have hq1_eq : q₁ = q₂ := Nat.eq_of_mul_eq_mul_left h₁.1.1.pos (by rw [← hp1_eq] at heq; exact heq)
      exact Sigma.ext hp1_eq (by subst hp1_eq; simp [hq1_eq])
  exact ⟨hU_ge, hU_le⟩

/-- Asymptotic limit of `cpU n`: `cpU n / (n / (4 log n)) → log (3 / 2)`. -/
theorem cpU_tendsto :
    Tendsto (fun n : ℕ => (cpU n : ℝ) / ((n : ℝ) / (4 * Real.log (n : ℝ))))
      atTop (nhds (Real.log (3 / 2))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont_lim : Tendsto (fun δ : ℝ =>
      Real.log ((1 / 2 - δ) / (1 - (1 / 2 - δ))) - Real.log ((2 / 5 : ℝ) / (1 - 2 / 5)))
      (nhds 0) (nhds (Real.log (3 / 2))) := by
    have hval : Real.log ((1 / 2 - (0 : ℝ)) / (1 - (1 / 2 - 0))) - Real.log ((2 / 5 : ℝ) / (1 - 2 / 5)) = Real.log (3 / 2) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; congr 1; norm_num
    rw [← hval]
    have hc1 : ContinuousAt (fun δ : ℝ => (1 / 2 - δ) / (1 - (1 / 2 - δ))) 0 :=
      (continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub (continuousAt_const.sub continuousAt_id))
        (by show (1 : ℝ) - (1 / 2 - 0) ≠ 0; norm_num)
    exact ((Real.continuousAt_log (by norm_num)).comp hc1).sub continuousAt_const
  rw [Metric.tendsto_nhds_nhds] at hcont_lim
  obtain ⟨r0, hr0_pos, hr0⟩ := hcont_lim (ε / 2) (by positivity)
  let δ : ℝ := min (1 / 20) (r0 / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_small : δ ≤ 1 / 20 := min_le_left _ _
  have hδ_lim : |Real.log ((1 / 2 - δ) / (1 - (1 / 2 - δ))) - Real.log ((2 / 5 : ℝ) / (1 - 2 / 5)) - Real.log (3 / 2)| < ε / 2 := by
    have := hr0 (x := δ) (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; linarith [min_le_right (1 / 20 : ℝ) (r0 / 2)])
    rwa [Real.dist_eq] at this
  have hhi_t := semiprime_box_tendsto (α := (2 / 5 : ℝ)) (β := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hhi_lim : Real.log ((1 / 2 : ℝ) / (1 - 1 / 2)) - Real.log ((2 / 5 : ℝ) / (1 - 2 / 5)) = Real.log (3 / 2) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; congr 1; norm_num
  rw [hhi_lim] at hhi_t
  have hlo_t := semiprime_box_tendsto (α := (2 / 5 : ℝ)) (β := 1 / 2 - δ) (by norm_num) (by linarith) (by linarith)
  have hpow_big : ∀ᶠ n : ℕ in atTop, (4 : ℝ) < (n : ℝ) ^ (2 * δ) :=
    ((tendsto_rpow_atTop (by positivity : 0 < 2 * δ)).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 4
  have hall := (eventually_ge_atTop 1024).and (hpow_big.and
    ((hhi_t.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 2))).and
     (hlo_t.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 2)))))
  rw [Filter.eventually_atTop] at hall
  obtain ⟨N0, hN0⟩ := hall
  refine ⟨N0, fun n hn => ?_⟩
  obtain ⟨hn1024, h4lt, hhi_n, hlo_n⟩ := hN0 n hn
  rw [Real.dist_eq, abs_lt] at hhi_n hlo_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hscale_pos : 0 < (n : ℝ) / (4 * Real.log (n : ℝ)) := by positivity
  obtain ⟨hU_ge, hU_le⟩ := cpU_sandwich hn1024 hδ_pos hδ_small h4lt
  have hU_le' : (cpU n : ℝ) / ((n : ℝ) / (4 * Real.log (n : ℝ))) ≤
      (∑ p ∈ primesIn ((n : ℝ) ^ (2 / 5 : ℝ)) ((n : ℝ) ^ (1 / 2 : ℝ)), (primeCountI n p : ℝ)) /
        ((n : ℝ) / (4 * Real.log (n : ℝ))) := by
    refine div_le_div_of_nonneg_right ?_ hscale_pos.le
    exact_mod_cast hU_le
  have hU_ge' :
      (∑ p ∈ primesIn ((n : ℝ) ^ (2 / 5 : ℝ)) ((n : ℝ) ^ (1 / 2 - δ)), (primeCountI n p : ℝ)) /
        ((n : ℝ) / (4 * Real.log (n : ℝ))) ≤
      (cpU n : ℝ) / ((n : ℝ) / (4 * Real.log (n : ℝ))) := by
    refine div_le_div_of_nonneg_right ?_ hscale_pos.le
    exact_mod_cast hU_ge
  rw [Real.dist_eq, abs_lt]
  rw [abs_lt] at hδ_lim
  exact ⟨by linarith only [hU_ge', hlo_n.1, hδ_lim.1], by linarith only [hU_le', hhi_n.2, hε]⟩

/-- Any `x ∈ cpI n` with `¬ x.Prime ∧ n < x.minFac ^ 5` has `cpCost n x ≤ 9`. -/
private lemma cpCost_le_nine {n x : ℕ} (hx : x ∈ cpI n) : cpCost n x ≤ 9 := by
  unfold cpCost
  split_ifs with h
  · simp only [cpI, Finset.mem_filter, Finset.mem_range] at hx
    have hcard_le4 : (cpP x).card ≤ 4 := by
      by_contra h5
      push Not at h5
      have hprod_dvd : (∏ p ∈ cpP x, p) ∣ x :=
        Finset.prod_primes_dvd x
          (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).prime)
          (fun p hp => Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
      have hprod_le : ∏ p ∈ cpP x, p ≤ x := Nat.le_of_dvd (by omega) hprod_dvd
      have hpow_le : x.minFac ^ (cpP x).card ≤ ∏ p ∈ cpP x, p := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod fun p hp =>
          Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
            (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
      have h5le : x.minFac ^ 5 ≤ x.minFac ^ (cpP x).card :=
        Nat.pow_le_pow_right (Nat.minFac_pos x) (by omega)
      omega
    dsimp only; omega
  · omega

/-- Non-squarefree numbers `x ∈ cpI n` with `n < x.minFac ^ 5` have count `≤ 2 * n^(4/5)`. -/
lemma nonSquarefree_rough_tendsto_zero :
    Tendsto (fun n : ℕ =>
      (∑ x ∈ (cpI n).filter (fun x => ¬ x.Prime ∧ n < x.minFac ^ 5 ∧ ¬ Squarefree x), (cpCost n x : ℝ)) /
        ((n : ℝ) / (4 * Real.log (n : ℝ)))) atTop (nhds 0) := by
  -- Bound each `cpCost n x ≤ 9`, and count of non-squarefree `x < n` with `minFac^5 > n` by `n / ⌊n^{1/5}⌋₊`:
  refine squeeze_zero_norm' (a := fun n : ℕ => 72 * (Real.log (n : ℝ) / (n : ℝ) ^ (1 / 5 : ℝ))) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1024] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hscale_pos : 0 < (n : ℝ) / (4 * Real.log (n : ℝ)) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hscale_pos.le)]
    set m := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
    have hm3 : 3 ≤ m := by
      rw [Nat.le_floor_iff (Real.rpow_nonneg hn_pos.le _)]
      have h35 : (3 : ℝ) ^ (5 : ℝ) ≤ (n : ℝ) := by rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num; exact_mod_cast (by omega : 243 ≤ n)
      have h := Real.rpow_le_rpow (by positivity) h35 (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rwa [← Real.rpow_mul (by norm_num), show (5 : ℝ) * (1 / 5) = 1 by norm_num, Real.rpow_one] at h
    set B := (cpI n).filter (fun x => ¬ x.Prime ∧ n < x.minFac ^ 5 ∧ ¬ Squarefree x)
    have hB_sub : B ⊆ (Finset.Icc (m + 1) n).biUnion (fun p => (cpI n).filter (fun x => p ^ 2 ∣ x)) := by
      intro x hx
      simp only [B, Finset.mem_filter] at hx
      rw [Finset.mem_biUnion]
      -- Since `¬ Squarefree x` and `x ≠ 0`, there is a prime `p` with `p^2 ∣ x`:
      have hx0 : x ≠ 0 := by simp only [cpI, Finset.mem_filter] at hx; omega
      have hex_p : ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ x := by
        rw [Nat.squarefree_iff_prime_squarefree] at hx
        push Not at hx
        rcases hx.2.2.2 with ⟨p, hp, hpp⟩
        exact ⟨p, hp, by rwa [sq]⟩
      rcases hex_p with ⟨p, hp, hp2⟩
      have hmin_le : x.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_trans (dvd_pow_self p (by norm_num)) hp2)
      have hp5 : n < p ^ 5 := lt_of_lt_of_le hx.2.2.1 (Nat.pow_le_pow_left hmin_le 5)
      have hp_gt : m < p := by
        rw [Nat.floor_lt (Real.rpow_nonneg hn_pos.le _)]
        have h' : (n : ℝ) < (p : ℝ) ^ (5 : ℝ) := by rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact_mod_cast hp5
        have h5 := Real.rpow_lt_rpow hn_pos.le h' (by norm_num : (0 : ℝ) < 1 / 5)
        rwa [← Real.rpow_mul (Nat.cast_nonneg p), show (5 : ℝ) * (1 / 5) = 1 by norm_num, Real.rpow_one] at h5
      have hp_le : p ≤ n := by
        have hxlt : x < n := (Finset.mem_range.mp (Finset.mem_filter.mp hx.1).1)
        exact le_trans (Nat.le_of_dvd (by omega) (dvd_trans (dvd_pow_self p (by norm_num)) hp2)) hxlt.le
      exact ⟨p, Finset.mem_Icc.mpr ⟨by omega, hp_le⟩, Finset.mem_filter.mpr ⟨hx.1, hp2⟩⟩
    have hcard_p : ∀ p ∈ Finset.Icc (m + 1) n, (((cpI n).filter (fun x => p ^ 2 ∣ x)).card : ℝ) ≤ (n : ℝ) / ((p : ℝ) ^ 2) := by
      intro p hp
      rw [Finset.mem_Icc] at hp
      have hp_pos : 0 < p := by omega
      have hcard_nat : ((cpI n).filter (fun x => p ^ 2 ∣ x)).card ≤ n / p ^ 2 := by
        have hinj : ((cpI n).filter (fun x => p ^ 2 ∣ x)).card ≤ (Finset.Icc 1 (n / p ^ 2)).card := by
          refine Finset.card_le_card_of_injOn (fun x => x / p ^ 2) ?_ ?_
          · intro x hx
            simp only [Finset.mem_coe, cpI, Finset.mem_filter, Finset.mem_range] at hx
            rw [Finset.mem_coe, Finset.mem_Icc]
            have h1 : 1 ≤ x / p ^ 2 := Nat.div_pos (Nat.le_of_dvd (by omega) hx.2) (pow_pos hp_pos 2)
            have h2 : x / p ^ 2 ≤ n / p ^ 2 := Nat.div_le_div_right hx.1.1.le
            exact ⟨h1, h2⟩
          · intro x₁ hx₁ x₂ hx₂ heq
            dsimp only at heq
            simp only [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
            have h1 := Nat.mul_div_cancel' hx₁.2
            have h2 := Nat.mul_div_cancel' hx₂.2
            rw [← h1, ← h2, heq]
        simpa using hinj
      calc (((cpI n).filter (fun x => p ^ 2 ∣ x)).card : ℝ) ≤ ((n / p ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hcard_nat
        _ ≤ (n : ℝ) / ((p : ℝ) ^ 2) := by
            rw [le_div_iff₀ (by positivity)]
            exact_mod_cast Nat.div_mul_le_self n (p ^ 2)
    have htele : ∑ p ∈ Finset.Icc (m + 1) n, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ (1 : ℝ) / (m : ℝ) := by
      have hterm : ∀ p ∈ Finset.Icc (m + 1) n, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ (1 : ℝ) / ((p - 1 : ℕ) : ℝ) - (1 : ℝ) / (p : ℝ) := by
        intro p hp
        rw [Finset.mem_Icc] at hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
        have hpm_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hpm_eq : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub (by omega)
        rw [div_sub_div _ _ hpm_pos.ne' hp_pos.ne', hpm_eq]
        rw [hpm_eq] at hpm_pos
        rw [div_le_div_iff₀ (sq_pos_of_pos hp_pos) (mul_pos hpm_pos hp_pos)]
        nlinarith [hp_pos]
      have h1 := Finset.sum_le_sum hterm
      have h2 : ∑ p ∈ Finset.Icc (m + 1) n, ((1 : ℝ) / ((p - 1 : ℕ) : ℝ) - (1 : ℝ) / (p : ℝ)) =
          (1 : ℝ) / (m : ℝ) - (1 : ℝ) / (n : ℝ) := by
        have hm_le_n : m ≤ n := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          have hpow_le : (n : ℝ) ^ (1 / 5 : ℝ) ≤ (n : ℝ) :=
            (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 / 5 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
          have : (m : ℝ) ≤ (n : ℝ) := (Nat.floor_le (Real.rpow_nonneg hn_pos.le _)).trans hpow_le
          exact_mod_cast this
        have htele_gen : ∀ k, m ≤ k → ∑ p ∈ Finset.Icc (m + 1) k, ((1 : ℝ) / ((p - 1 : ℕ) : ℝ) - (1 : ℝ) / (p : ℝ)) =
            (1 : ℝ) / (m : ℝ) - (1 : ℝ) / (k : ℝ) := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => simp
          | succ k hk ih =>
            rw [Finset.sum_Icc_succ_top (by omega : m + 1 ≤ k + 1), ih]
            have hsub : k + 1 - 1 = k := by omega
            rw [hsub]; ring
        exact htele_gen n hm_le_n
      rw [h2] at h1
      linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
    have hB_card : (B.card : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
      have h1 : (B.card : ℝ) ≤ ∑ p ∈ Finset.Icc (m + 1) n, (((cpI n).filter (fun x => p ^ 2 ∣ x)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hB_sub).trans Finset.card_biUnion_le
      have h2 := h1.trans (Finset.sum_le_sum hcard_p)
      have h3 : ∑ p ∈ Finset.Icc (m + 1) n, (n : ℝ) / ((p : ℝ) ^ 2) = (n : ℝ) * ∑ p ∈ Finset.Icc (m + 1) n, (1 : ℝ) / ((p : ℝ) ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [h3] at h2
      exact h2.trans ((mul_le_mul_of_nonneg_left htele hn_pos.le).trans_eq (by ring))
    have hsum_le : (∑ x ∈ B, (cpCost n x : ℝ)) ≤ 9 * ((n : ℝ) / (m : ℝ)) := by
      have h1 : ∑ x ∈ B, (cpCost n x : ℝ) ≤ ∑ _ ∈ B, (9 : ℝ) :=
        Finset.sum_le_sum fun x hx => by exact_mod_cast cpCost_le_nine (Finset.mem_filter.mp hx).1
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      linarith [mul_le_mul_of_nonneg_left hB_card (by norm_num : (0 : ℝ) ≤ 9)]
    have hm_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ) ≤ (m : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((n : ℝ) ^ (1 / 5 : ℝ))
      have hm3' : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      linarith
    have hnm_le : (n : ℝ) / (m : ℝ) ≤ 2 * (n : ℝ) / (n : ℝ) ^ (1 / 5 : ℝ) := by
      have h1 := div_le_div_of_nonneg_left hn_pos.le (by positivity : 0 < (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ)) hm_ge
      linarith [show (n : ℝ) / ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ)) = 2 * (n : ℝ) / (n : ℝ) ^ (1 / 5 : ℝ) by ring]
    rw [div_le_iff₀ hscale_pos]
    calc ∑ x ∈ B, (cpCost n x : ℝ) ≤ 9 * ((n : ℝ) / (m : ℝ)) := hsum_le
      _ ≤ 9 * (2 * (n : ℝ) / (n : ℝ) ^ (1 / 5 : ℝ)) := mul_le_mul_of_nonneg_left hnm_le (by norm_num)
      _ = 72 * (Real.log (n : ℝ) / (n : ℝ) ^ (1 / 5 : ℝ)) * ((n : ℝ) / (4 * Real.log (n : ℝ))) := by
          field_simp [hlogn_pos.ne', (Real.rpow_pos_of_pos hn_pos (1 / 5 : ℝ)).ne']; ring
  · have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    simpa [mul_zero] using h.const_mul 72

/-- For a squarefree composite `x ∈ cpI n` with `n < x.minFac ^ 5`, `x.primeFactors.card ∈ {2, 3, 4}`. -/
private lemma sqf_rough_primeFactors_card {n x : ℕ} (hx : x ∈ cpI n) (hcomp : ¬ x.Prime)
    (h5 : n < x.minFac ^ 5) (hsqf : Squarefree x) :
    x.primeFactors.card = 2 ∨ x.primeFactors.card = 3 ∨ x.primeFactors.card = 4 := by
  simp only [cpI, Finset.mem_filter, Finset.mem_range] at hx
  have hx_ne1 : x ≠ 1 := by intro h; rw [h, Nat.minFac_one] at h5; omega
  have hprod : ∏ p ∈ x.primeFactors, p = x := Nat.prod_primeFactors_of_squarefree hsqf
  have hge2 : 2 ≤ x.primeFactors.card := by
    by_contra hlt
    push Not at hlt
    interval_cases hc : x.primeFactors.card
    · rw [Finset.card_eq_zero] at hc; rw [hc, Finset.prod_empty] at hprod; omega
    · rw [Finset.card_eq_one] at hc
      rcases hc with ⟨p, hp⟩
      rw [hp, Finset.prod_singleton] at hprod
      have : p ∈ x.primeFactors := by rw [hp]; exact Finset.mem_singleton_self p
      exact hcomp (hprod ▸ Nat.prime_of_mem_primeFactors this)
  have hle4 : x.primeFactors.card ≤ 4 := by
    by_contra h5'
    push Not at h5'
    have hpow : x.minFac ^ x.primeFactors.card ≤ x := by
      calc x.minFac ^ x.primeFactors.card = ∏ _ ∈ x.primeFactors, x.minFac := (Finset.prod_const _).symm
        _ ≤ ∏ p ∈ x.primeFactors, p := Finset.prod_le_prod fun p hp =>
            Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le (Nat.dvd_of_mem_primeFactors hp)
        _ = x := hprod
    have h5le : x.minFac ^ 5 ≤ x.minFac ^ x.primeFactors.card := Nat.pow_le_pow_right (Nat.minFac_pos x) (by omega)
    omega
  omega

/-- If `x = p * q` with `p < q` primes, `cpCost n x = 0`. -/
private lemma cpCost_sqf_two {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    cpCost n (p * q) = 0 := by
  unfold cpCost
  split_ifs with h
  · have hP_sub : cpP (p * q) ⊆ {p} := by
      intro s hs
      simp only [cpP, Finset.mem_filter, Nat.mem_primeFactors] at hs
      rw [Finset.mem_singleton]
      rcases (Nat.Prime.dvd_mul hs.1.1).mp hs.1.2.1 with hdp | hdq
      · exact (Nat.prime_dvd_prime_iff_eq hs.1.1 hp).mp hdp
      · have heq := (Nat.prime_dvd_prime_iff_eq hs.1.1 hq).mp hdq
        rw [heq] at hs; nlinarith [hs.2, hpq]
    have hcard : (cpP (p * q)).card ≤ 1 := (Finset.card_le_card hP_sub).trans (by simp)
    dsimp only; omega
  · rfl

/-- If `x = p * q * r * s` (`p < q < r < s` primes) and `x ∈ cpI n` with `n < x.minFac ^ 5`, then `cpCost n x = 0`. -/
private lemma cpCost_sqf_four {n p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hx : p * q * r * s ∈ cpI n) (h5 : n < (p * q * r * s).minFac ^ 5) :
    cpCost n (p * q * r * s) = 0 := by
  set x := p * q * r * s
  simp only [cpI, Finset.mem_filter, Finset.mem_range] at hx
  have hx_ne0 : x ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero) hs.ne_zero
  have hmin : x.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le ⟨q * r * s, by dsimp only [x]; ring⟩
  have hp5 : n < p ^ 5 := lt_of_lt_of_le h5 (Nat.pow_le_pow_left hmin 5)
  have hs_lt : s < p * q * r := by
    have h2 : 2 * (p * q * r * s) < p ^ 5 := by omega
    have hqr_gt : p ^ 2 < q * r := by nlinarith [hpq, hqr, hp.pos]
    have h3 : p ^ 3 < p * q * r := by nlinarith [hqr_gt, hp.pos]
    have h1 : 2 * p ^ 3 * s < 2 * (p * q * r * s) := by nlinarith [h3, hs.pos]
    have h2' : 2 * p ^ 3 * s < p ^ 5 := by omega
    have hs_lt_p2 : s < p ^ 2 := by
      have : p ^ 3 * (2 * s) < p ^ 3 * p ^ 2 := by linarith [h2', show p ^ 5 = p ^ 3 * p ^ 2 by ring]
      have h2s := lt_of_mul_lt_mul_left this (Nat.zero_le _)
      omega
    have hp2_lt_p3 : p ^ 2 < p ^ 3 := by nlinarith [hp.two_le, pow_pos hp.pos 2]
    omega
  have hP_eq : cpP x = {p, q, r, s} := by
    ext u
    simp only [cpP, Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hu, hdvd, _⟩, _⟩
      have hd1 : u ∣ p * q * r ∨ u ∣ s := (Nat.Prime.dvd_mul hu).mp hdvd
      rcases hd1 with hd1 | hds
      · rcases (Nat.Prime.dvd_mul hu).mp hd1 with hd2 | hdr
        · rcases (Nat.Prime.dvd_mul hu).mp hd2 with hdp | hdq
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hu hp).mp hdp)
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hu hq).mp hdq))
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hu hr).mp hdr)))
      · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hu hs).mp hds)))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨⟨hp, ⟨q * r * s, by dsimp only [x]; ring⟩, hx_ne0⟩, by
          dsimp only [x]; have h1 : u ^ 2 ≤ u * q := by nlinarith only [hpq, hp.pos]
          have h2 : u ^ 2 ≤ u * q * r := by nlinarith only [h1, hr.pos]
          nlinarith only [h2, hs.pos]⟩
      · exact ⟨⟨hq, ⟨p * r * s, by dsimp only [x]; ring⟩, hx_ne0⟩, by
          dsimp only [x]; have h1 : u ^ 2 ≤ u * r := by nlinarith only [hqr, hq.pos]
          have h2 : u ^ 2 ≤ p * u * r := by nlinarith only [h1, hp.pos]
          nlinarith only [h2, hs.pos]⟩
      · exact ⟨⟨hr, ⟨p * q * s, by dsimp only [x]; ring⟩, hx_ne0⟩, by
          dsimp only [x]; have h1 : u ^ 2 ≤ u * s := by nlinarith only [hrs, hr.pos]
          have h2 : 1 ≤ p * q := Nat.mul_pos hp.pos hq.pos
          have heq : p * q * u * s = (p * q) * (u * s) := by ring
          nlinarith only [h1, h2, heq]⟩
      · exact ⟨⟨hs, ⟨p * q * r, by dsimp only [x]; ring⟩, hx_ne0⟩, by dsimp only [x]; nlinarith only [hs_lt, hs.pos]⟩
  have hcard : (cpP x).card = 4 := by
    rw [hP_eq]
    have h1 : p ∉ ({q, r, s} : Finset ℕ) := by simp; omega
    have h2 : q ∉ ({r, s} : Finset ℕ) := by simp; omega
    have h3 : r ∉ ({s} : Finset ℕ) := by simp; omega
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h3, Finset.card_singleton]
  let f : ℕ → ℕ → ℕ := fun u v =>
    if u < v ∧ (u * v) ^ 2 ≤ x then (1 : ℕ)
    else if u ≤ v ∧ u * v ∣ x ∧ x < (u * v) ^ 2 ∧ (u * v) ^ 3 < x ^ 2 then 2 else 0
  have hpair3 : ∀ {u v w z : ℕ}, u < v → w < z → (u * v) * (w * z) = x → u * v ≠ w * z →
      p ^ 2 < u * v → p ^ 2 < w * z → 3 ≤ f u v + f w z := by
    intro u v w z huv hwz hprod hne hu2 hw2
    have hsmall : ∀ {a b c d : ℕ}, a < b → c < d → (a * b) * (c * d) = x → a * b < c * d → p ^ 2 < a * b →
        f a b = 1 ∧ f c d = 2 := by
      intro a b c d hab hcd hpr hlt ha2
      have hab_pos : 0 < a * b := lt_trans (pow_pos hp.pos 2) ha2
      have hcd_pos : 0 < c * d := lt_trans hab_pos hlt
      have hab_sq : (a * b) ^ 2 ≤ x := by rw [← hpr, sq]; exact Nat.mul_le_mul_left (a * b) hlt.le
      have hcd_sq : x < (c * d) ^ 2 := by rw [← hpr, sq]; exact Nat.mul_lt_mul_of_pos_right hlt hcd_pos
      have hcd_dvd : c * d ∣ x := ⟨a * b, by linarith only [hpr]⟩
      have hcd_lt_ab2 : c * d < (a * b) ^ 2 := by
        have h1 : 2 * (a * b) * (c * d) < p ^ 5 := by linarith only [hx.2.2, hp5, hpr]
        have hp4 : p ^ 4 < (a * b) ^ 2 := by
          have := Nat.pow_lt_pow_left ha2 (by norm_num : 2 ≠ 0)
          rwa [← pow_mul] at this
        have hp5' : p ^ 5 < p * (a * b) ^ 2 := by
          have := Nat.mul_lt_mul_of_pos_left hp4 hp.pos
          rwa [show p * p ^ 4 = p ^ 5 by ring] at this
        have hp_le_ab : p ≤ a * b := by nlinarith only [ha2, hp.pos]
        have hpab : p * (a * b) ^ 2 ≤ (a * b) ^ 3 := by
          have := Nat.mul_le_mul_right ((a * b) ^ 2) hp_le_ab
          rwa [show (a * b) * (a * b) ^ 2 = (a * b) ^ 3 by ring] at this
        have h2 : 2 * (a * b) * (c * d) < 2 * (a * b) * (a * b) ^ 2 := by
          have hlt3 : p ^ 5 < (a * b) ^ 3 := lt_of_lt_of_le hp5' hpab
          have hle23 : (a * b) ^ 3 ≤ 2 * (a * b) ^ 3 := Nat.le_mul_of_pos_left _ (by norm_num)
          have heq23 : 2 * (a * b) * (a * b) ^ 2 = 2 * (a * b) ^ 3 := by ring
          omega
        exact lt_of_mul_lt_mul_left h2 (Nat.zero_le _)
      have hcd_cube : (c * d) ^ 3 < x ^ 2 := by
        have hx2 : x ^ 2 = (a * b) ^ 2 * (c * d) ^ 2 := by rw [← hpr]; ring
        rw [hx2]
        have := Nat.mul_lt_mul_of_pos_right hcd_lt_ab2 (sq_pos_of_pos hcd_pos)
        rwa [show c * d * (c * d) ^ 2 = (c * d) ^ 3 by ring] at this
      constructor
      · dsimp only [f]; split_ifs <;> tauto
      · dsimp only [f]; split_ifs with h1 h2
        · omega
        · rfl
        · exfalso; exact h2 ⟨hcd.le, hcd_dvd, hcd_sq, hcd_cube⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨h1, h2⟩ := hsmall huv hwz hprod hlt hu2; omega
    · obtain ⟨h1, h2⟩ := hsmall hwz huv (by linarith only [hprod]) hgt hw2; omega
  have h1 := hpair3 hpq hrs (by dsimp only [x]; ring) (by nlinarith only [hpq, hqr, hrs, hp.pos, hr.pos])
    (by nlinarith only [hpq, hp.pos]) (by nlinarith only [hpq, hqr, hrs, hp.pos])
  have h2 := hpair3 (lt_trans hpq hqr) (lt_trans hqr hrs) (by dsimp only [x]; ring)
    (by nlinarith only [hpq, hqr, hrs, hp.pos, hq.pos]) (by nlinarith only [hpq, hqr, hp.pos]) (by nlinarith only [hpq, hqr, hrs, hp.pos])
  have hne3 : p * s ≠ q * r := by
    intro heq
    have hd : p ∣ q * r := ⟨s, by linarith only [heq]⟩
    rcases (Nat.Prime.dvd_mul hp).mp hd with hdp | hdr
    · have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hdp; omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hr).mp hdr; omega
  have h3 := hpair3 (lt_trans (lt_trans hpq hqr) hrs) hqr (by dsimp only [x]; ring) hne3
    (by nlinarith only [hpq, hqr, hrs, hp.pos]) (by nlinarith only [hpq, hqr, hp.pos])
  have hk_ge9 : 9 ≤ ∑ u ∈ cpP x, ∑ v ∈ cpP x, f u v := by
    rw [hP_eq]
    have h1n : p ∉ ({q, r, s} : Finset ℕ) := by simp; omega
    have h2n : q ∉ ({r, s} : Finset ℕ) := by simp; omega
    have h3n : r ∉ ({s} : Finset ℕ) := by simp; omega
    simp only [Finset.sum_insert h1n, Finset.sum_insert h2n, Finset.sum_insert h3n, Finset.sum_singleton]
    omega
  unfold cpCost
  split_ifs
  · dsimp only
    have hk_eq : (∑ u ∈ cpP x, ∑ v ∈ cpP x,
        if u < v ∧ (u * v) ^ 2 ≤ x then (1 : ℕ)
        else if u ≤ v ∧ u * v ∣ x ∧ x < (u * v) ^ 2 ∧ (u * v) ^ 3 < x ^ 2 then 2 else 0) =
        ∑ u ∈ cpP x, ∑ v ∈ cpP x, f u v := rfl
    rw [hcard, hk_eq]; omega
  · rfl

/-- Exact value of `cpCost n (p * q * r)` for primes `p < q < r` with `p * q * r ∈ cpI n` and `n < p ^ 5`. -/
private lemma cpCost_sqf_three {n p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (_hx : p * q * r ∈ cpI n) (h5 : n < p ^ 5) :
    cpCost n (p * q * r) = 2 + if p * q * r < (p * q) ^ 2 ∧ q ^ 3 ≤ p * q * r then 2 else 0 := by
  set x := p * q * r
  have hx_ne0 : x ≠ 0 := mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero
  have hx_ne1 : x ≠ 1 := by
    have h1 : 2 ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
    have h2 : 4 ≤ p * q * r := by nlinarith [h1, hr.two_le]
    dsimp only [x]; omega
  have hmin : x.minFac = p := by
    have h1 : x.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le ⟨q * r, by dsimp only [x]; ring⟩
    have hmp : x.minFac.Prime := Nat.minFac_prime hx_ne1
    rcases (Nat.Prime.dvd_mul hmp).mp (Nat.minFac_dvd x) with hd1 | hdr
    · rcases (Nat.Prime.dvd_mul hmp).mp hd1 with hdp | hdq
      · exact (Nat.prime_dvd_prime_iff_eq hmp hp).mp hdp
      · have := (Nat.prime_dvd_prime_iff_eq hmp hq).mp hdq; omega
    · have := (Nat.prime_dvd_prime_iff_eq hmp hr).mp hdr; omega
  have hcomp : ¬ x.Prime := by
    have hne : p * q ≠ 1 := by nlinarith [hp.two_le, hq.two_le]
    exact Nat.not_prime_mul hne hr.ne_one
  have hndvd_sq : ∀ u : ℕ, u.Prime → ¬ u ^ 2 ∣ x := by
    intro u hu hd
    have hsqf : Squarefree x := by
      have hpq_cop : p.Coprime q := (Nat.coprime_primes hp hq).mpr (by omega)
      have hpqr_cop : (p * q).Coprime r :=
        Nat.Coprime.mul_left ((Nat.coprime_primes hp hr).mpr (by omega)) ((Nat.coprime_primes hq hr).mpr (by omega))
      exact (Nat.squarefree_mul hpqr_cop).mpr ⟨(Nat.squarefree_mul hpq_cop).mpr ⟨hp.squarefree, hq.squarefree⟩, hr.squarefree⟩
    exact hu.ne_one (isUnit_iff_eq_one.mp (hsqf u (by rwa [← sq])))
  have hcond : ¬ x.Prime ∧ n < x.minFac ^ 5 := ⟨hcomp, by rw [hmin]; exact h5⟩
  let f : ℕ → ℕ → ℕ := fun u v =>
    if u < v ∧ (u * v) ^ 2 ≤ x then (1 : ℕ)
    else if u ≤ v ∧ u * v ∣ x ∧ x < (u * v) ^ 2 ∧ (u * v) ^ 3 < x ^ 2 then 2 else 0
  have hcp : cpCost n x = 3 * (cpP x).card - (3 + ∑ u ∈ cpP x, ∑ v ∈ cpP x, f u v) := by
    unfold cpCost; split_ifs; rfl
  rw [hcp]
  have hdiag : ∀ u : ℕ, u.Prime → f u u = 0 := fun u hu => by
    dsimp only [f]; split_ifs with h1 h2
    · omega
    · exfalso; exact hndvd_sq u hu (by rw [sq]; exact h2.2.1)
    · rfl
  have hgt0 : ∀ u v : ℕ, v < u → f u v = 0 := fun u v hvu => by
    dsimp only [f]; split_ifs <;> first | omega | rfl
  have hr_ne_pq : r ≠ p * q := fun heq => Nat.not_prime_mul hp.ne_one hq.ne_one (heq ▸ hr)
  by_cases hlt_pq : x < (p * q) ^ 2
  · have hr_lt : r < p * q := lt_of_mul_lt_mul_left (by simpa [x, sq] using hlt_pq) (Nat.zero_le (p * q))
    have hP_eq : cpP x = {p, q, r} := by
      ext u
      simp only [cpP, Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hu, hdvd, _⟩, _⟩
        rcases (Nat.Prime.dvd_mul hu).mp hdvd with hd1 | hdr
        · rcases (Nat.Prime.dvd_mul hu).mp hd1 with hdp | hdq
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hu hp).mp hdp)
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hu hq).mp hdq))
        · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hu hr).mp hdr))
      · rintro (rfl | rfl | rfl)
        · exact ⟨⟨hp, ⟨q * r, by dsimp only [x]; ring⟩, hx_ne0⟩, by
            dsimp only [x]; have h1 : u ^ 2 ≤ u * q := by nlinarith only [hpq, hp.pos]
            nlinarith only [h1, hr.pos]⟩
        · exact ⟨⟨hq, ⟨p * r, by dsimp only [x]; ring⟩, hx_ne0⟩, by
            dsimp only [x]; have h1 : u ^ 2 ≤ u * r := by nlinarith only [hqr, hq.pos]
            nlinarith only [h1, hp.pos]⟩
        · exact ⟨⟨hr, ⟨p * q, by dsimp only [x]; ring⟩, hx_ne0⟩, by dsimp only [x]; nlinarith only [hr_lt, hr.pos]⟩
    have h1n : p ∉ ({q, r} : Finset ℕ) := by simp; omega
    have h2n : q ∉ ({r} : Finset ℕ) := by simp; omega
    have hcard : (cpP x).card = 3 := by rw [hP_eq, Finset.card_insert_of_notMem h1n, Finset.card_insert_of_notMem h2n, Finset.card_singleton]
    have hfpq : f p q = 2 := by
      dsimp only [f]; split_ifs with h1 h2
      · omega
      · rfl
      · exfalso; refine h2 ⟨hpq.le, ⟨r, rfl⟩, hlt_pq, ?_⟩
        have h1' : p * q < r ^ 2 := by nlinarith only [hpq, hqr]
        have h2' : (p * q) ^ 3 < (p * q) ^ 2 * r ^ 2 := by
          have := Nat.mul_lt_mul_of_pos_left h1' (sq_pos_of_pos (Nat.mul_pos hp.pos hq.pos))
          rwa [show (p * q) ^ 2 * (p * q) = (p * q) ^ 3 by ring] at this
        have hx2 : x ^ 2 = (p * q) ^ 2 * r ^ 2 := by dsimp only [x]; ring
        linarith only [h2', hx2]
    have hfqr : f q r = 0 := by
      dsimp only [f]
      have hsq : x < (q * r) ^ 2 := by
        have h1 : p * (q * r) < (q * r) * (q * r) :=
          Nat.mul_lt_mul_of_pos_right (by nlinarith only [hpq, hqr, hr.pos] : p < q * r) (Nat.mul_pos hq.pos hr.pos)
        dsimp only [x]; linarith only [h1, show p * q * r = p * (q * r) by ring, show (q * r) ^ 2 = (q * r) * (q * r) by ring]
      have hcub : x ^ 2 ≤ (q * r) ^ 3 := by
        have h1 : p ^ 2 ≤ q * r := by nlinarith only [hpq, hqr]
        have h2 : p ^ 2 * (q * r) ^ 2 ≤ (q * r) ^ 3 := by
          have := Nat.mul_le_mul_right ((q * r) ^ 2) h1
          rwa [show q * r * (q * r) ^ 2 = (q * r) ^ 3 by ring] at this
        have hx2 : x ^ 2 = p ^ 2 * (q * r) ^ 2 := by dsimp only [x]; ring
        linarith only [h2, hx2]
      split_ifs <;> first | omega | rfl
    have hfpr : f p r = if q ^ 3 ≤ x then 0 else 2 := by
      dsimp only [f]
      have hsq : x < (p * r) ^ 2 := by
        have h1 : q * (p * r) < (p * r) * (p * r) :=
          Nat.mul_lt_mul_of_pos_right (by nlinarith only [hqr, hp.two_le] : q < p * r) (Nat.mul_pos hp.pos hr.pos)
        dsimp only [x]; linarith only [h1, show p * q * r = q * (p * r) by ring, show (p * r) ^ 2 = (p * r) * (p * r) by ring]
      have hiff : (p * r) ^ 3 < x ^ 2 ↔ ¬ q ^ 3 ≤ x := by
        have heq1 : x ^ 2 = (p * r) ^ 2 * q ^ 2 := by dsimp only [x]; ring
        rw [heq1, not_le]
        constructor
        · intro h
          have h1 : p * r < q ^ 2 := by
            have : (p * r) ^ 2 * (p * r) < (p * r) ^ 2 * q ^ 2 := by linarith only [h, show (p * r) ^ 3 = (p * r) ^ 2 * (p * r) by ring]
            exact lt_of_mul_lt_mul_left this (Nat.zero_le _)
          have h2 := Nat.mul_lt_mul_of_pos_right h1 hq.pos
          dsimp only [x]; linarith only [h2, show p * r * q = p * q * r by ring, show q ^ 2 * q = q ^ 3 by ring]
        · intro h
          have h1 : p * r < q ^ 2 := by
            have : (p * r) * q < q ^ 2 * q := by dsimp only [x] at h; linarith only [h, show p * r * q = p * q * r by ring, show q ^ 2 * q = q ^ 3 by ring]
            exact lt_of_mul_lt_mul_right this (Nat.zero_le _)
          have := Nat.mul_lt_mul_of_pos_left h1 (sq_pos_of_pos (Nat.mul_pos hp.pos hr.pos))
          linarith only [this, show (p * r) ^ 2 * (p * r) = (p * r) ^ 3 by ring]
      by_cases hq3 : q ^ 3 ≤ x
      · simp only [hq3, ↓reduceIte]
        split_ifs with h1 h2
        · omega
        · exfalso; exact (hiff.mp h2.2.2.2) hq3
        · rfl
      · simp only [hq3, ↓reduceIte]
        split_ifs with h1 h2
        · omega
        · rfl
        · exfalso; exact h2 ⟨(lt_trans hpq hqr).le, ⟨q, by dsimp only [x]; ring⟩, hsq, hiff.mpr hq3⟩
    have hk_eq : ∑ u ∈ cpP x, ∑ v ∈ cpP x, f u v = 2 + if q ^ 3 ≤ x then 0 else 2 := by
      rw [hP_eq]
      simp only [Finset.sum_insert h1n, Finset.sum_insert h2n, Finset.sum_singleton,
        hdiag p hp, hdiag q hq, hdiag r hr, hgt0 q p hpq, hgt0 r p (lt_trans hpq hqr), hgt0 r q hqr,
        hfpq, hfqr, hfpr]
      omega
    rw [hcard, hk_eq]
    by_cases hq3 : q ^ 3 ≤ x <;> simp [hlt_pq, hq3]
  · have hge_pq : (p * q) ^ 2 ≤ x := le_of_not_gt hlt_pq
    have hr_gt : p * q < r := by
      have : p * q ≤ r := le_of_mul_le_mul_left (by simpa [x, sq] using hge_pq) (Nat.mul_pos hp.pos hq.pos)
      exact lt_of_le_of_ne this (Ne.symm hr_ne_pq)
    have hP_eq : cpP x = {p, q} := by
      ext u
      simp only [cpP, Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hu, hdvd, _⟩, hu2⟩
        rcases (Nat.Prime.dvd_mul hu).mp hdvd with hd1 | hdr
        · rcases (Nat.Prime.dvd_mul hu).mp hd1 with hdp | hdq
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hu hp).mp hdp)
          · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hu hq).mp hdq)
        · have heq := (Nat.prime_dvd_prime_iff_eq hu hr).mp hdr
          rw [heq] at hu2; dsimp only [x] at hu2; nlinarith only [hr_gt, hr.pos, hu2]
      · rintro (rfl | rfl)
        · exact ⟨⟨hp, ⟨q * r, by dsimp only [x]; ring⟩, hx_ne0⟩, by
            dsimp only [x]; have h1 : u ^ 2 ≤ u * q := by nlinarith only [hpq, hp.pos]
            nlinarith only [h1, hr.pos]⟩
        · exact ⟨⟨hq, ⟨p * r, by dsimp only [x]; ring⟩, hx_ne0⟩, by
            dsimp only [x]; have h1 : u ^ 2 ≤ u * r := by nlinarith only [hqr, hq.pos]
            nlinarith only [h1, hp.pos]⟩
    have h1n : p ∉ ({q} : Finset ℕ) := by simp; omega
    have hcard : (cpP x).card = 2 := by rw [hP_eq, Finset.card_insert_of_notMem h1n, Finset.card_singleton]
    have hfpq : f p q = 1 := by dsimp only [f]; split_ifs <;> tauto
    have hk_eq : ∑ u ∈ cpP x, ∑ v ∈ cpP x, f u v = 1 := by
      rw [hP_eq]
      simp only [Finset.sum_insert h1n, Finset.sum_singleton, hdiag p hp, hdiag q hq, hgt0 q p hpq, hfpq]
      omega
    rw [hcard, hk_eq]
    split_ifs with h1
    · exfalso; exact hlt_pq h1.1
    · rfl

/-- Squarefree triprime decomposition of `cpK n` (up to the non-squarefree error). -/
def S3_all (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range n ×ˢ Finset.range n) ×ˢ Finset.range n).map
    ⟨fun t => (t.1.1, t.1.2, t.2), fun ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩ h => by simp at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl⟩ |>.filter
    fun t => t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
      n < t.1 ^ 5 ∧ n ≤ 4 * (t.1 * t.2.1 * t.2.2) ∧ 2 * (t.1 * t.2.1 * t.2.2) < n

def S3_extra (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (S3_all n).filter fun t => t.1 * t.2.1 * t.2.2 < (t.1 * t.2.1) ^ 2 ∧ t.2.1 ^ 3 ≤ t.1 * t.2.1 * t.2.2

lemma cpK_sqf_eq {n : ℕ} (hn : 1024 ≤ n) :
    ∑ x ∈ (cpI n).filter (fun x => ¬ x.Prime ∧ n < x.minFac ^ 5 ∧ Squarefree x), cpCost n x =
      2 * (S3_all n).card + 2 * (S3_extra n).card := by
  set S_sqf := (cpI n).filter (fun x => ¬ x.Prime ∧ n < x.minFac ^ 5 ∧ Squarefree x)
  set S_3 := S_sqf.filter (fun x => x.primeFactors.card = 3)
  have hdrop : ∑ x ∈ S_sqf, cpCost n x = ∑ x ∈ S_3, cpCost n x := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
    simp only [S_sqf, Finset.mem_filter] at hx
    simp only [S_3, Finset.mem_filter] at hnot
    have hne3 : x.primeFactors.card ≠ 3 := fun h => hnot ⟨Finset.mem_filter.mpr hx, h⟩
    rcases sqf_rough_primeFactors_card hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 with h2 | h3 | h4
    · -- `x.primeFactors.card = 2`:
      have hsort := (x.primeFactors.sort (· ≤ ·))
      have hlen : (x.primeFactors.sort (· ≤ ·)).length = 2 := by rw [Finset.length_sort]; exact h2
      rcases List.length_eq_two.mp hlen with ⟨p, q, hlist⟩
      have hnodup : (x.primeFactors.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
      have hord : (x.primeFactors.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
      rw [hlist] at hnodup hord
      have hpq : p < q := by
        simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.nodup_cons, List.not_mem_nil, not_false_eq_true] at hord hnodup
        omega
      have hmem : ∀ u, u ∈ x.primeFactors ↔ u = p ∨ u = q := by
        intro u; rw [← Finset.mem_sort (· ≤ ·), hlist]; simp
      have hp : p.Prime := Nat.prime_of_mem_primeFactors ((hmem p).mpr (Or.inl rfl))
      have hq : q.Prime := Nat.prime_of_mem_primeFactors ((hmem q).mpr (Or.inr rfl))
      have hx_eq : x = p * q := by
        rw [← Nat.prod_primeFactors_of_squarefree hx.2.2.2, ← Finset.prod_toList]
        have hperm := (Finset.sort_perm_toList x.primeFactors (· ≤ ·)).symm
        rw [hperm.prod_eq, hlist]; simp
      rw [hx_eq]; exact cpCost_sqf_two hp hq hpq
    · exact absurd h3 hne3
    · -- `x.primeFactors.card = 4`:
      have hlen : (x.primeFactors.sort (· ≤ ·)).length = 4 := by rw [Finset.length_sort]; exact h4
      rcases List.length_eq_four.mp hlen with ⟨p, q, r, s, hlist⟩
      have hnodup : (x.primeFactors.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
      have hord : (x.primeFactors.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
      rw [hlist] at hnodup hord
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp,
        List.nodup_cons, List.not_mem_nil, not_false_eq_true] at hord hnodup
      have hpq : p < q := by omega
      have hqr : q < r := by omega
      have hrs : r < s := by omega
      have hmem : ∀ u, u ∈ x.primeFactors ↔ u = p ∨ u = q ∨ u = r ∨ u = s := by
        intro u; rw [← Finset.mem_sort (· ≤ ·), hlist]; simp
      have hp : p.Prime := Nat.prime_of_mem_primeFactors ((hmem p).mpr (Or.inl rfl))
      have hq : q.Prime := Nat.prime_of_mem_primeFactors ((hmem q).mpr (Or.inr (Or.inl rfl)))
      have hr : r.Prime := Nat.prime_of_mem_primeFactors ((hmem r).mpr (Or.inr (Or.inr (Or.inl rfl))))
      have hs : s.Prime := Nat.prime_of_mem_primeFactors ((hmem s).mpr (Or.inr (Or.inr (Or.inr rfl))))
      have hx_eq : x = p * q * r * s := by
        rw [← Nat.prod_primeFactors_of_squarefree hx.2.2.2, ← Finset.prod_toList]
        have hperm := (Finset.sort_perm_toList x.primeFactors (· ≤ ·)).symm
        rw [hperm.prod_eq, hlist]; simp [mul_assoc]
      rw [hx_eq] at hx ⊢
      exact cpCost_sqf_four hp hq hr hs hpq hqr hrs hx.1 hx.2.2.1
  rw [hdrop]
  -- Biject `S_3` with `S3_all n` via `t ↦ t.1 * t.2.1 * t.2.2`:
  have hsum_bij : ∑ x ∈ S_3, cpCost n x =
      ∑ t ∈ S3_all n, (2 + if t.1 * t.2.1 * t.2.2 < (t.1 * t.2.1) ^ 2 ∧ t.2.1 ^ 3 ≤ t.1 * t.2.1 * t.2.2 then 2 else 0) := by
    symm
    refine Finset.sum_bij (fun t _ => t.1 * t.2.1 * t.2.2) ?_ ?_ ?_ ?_
    · rintro ⟨p, q, r⟩ ht
      simp only [S3_all, Finset.mem_filter] at ht
      rcases ht.2 with ⟨hp, hq, hr, hpq, hqr, hp5, h4, h2⟩
      have hpqr_ne0 : p * q * r ≠ 0 := mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero
      have hpqr_ne1 : p * q * r ≠ 1 := by
        have h1 : 2 ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
        have h2' : 4 ≤ p * q * r := by nlinarith [h1, hr.two_le]
        omega
      have hmin : (p * q * r).minFac = p := by
        have h1 : (p * q * r).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le ⟨q * r, by ring⟩
        have hmp := Nat.minFac_prime hpqr_ne1
        rcases (Nat.Prime.dvd_mul hmp).mp (Nat.minFac_dvd (p * q * r)) with hd1 | hdr
        · rcases (Nat.Prime.dvd_mul hmp).mp hd1 with hdp | hdq
          · exact (Nat.prime_dvd_prime_iff_eq hmp hp).mp hdp
          · have := (Nat.prime_dvd_prime_iff_eq hmp hq).mp hdq; omega
        · have := (Nat.prime_dvd_prime_iff_eq hmp hr).mp hdr; omega
      have hsqf : Squarefree (p * q * r) := by
        have hpq_c := (Nat.coprime_primes hp hq).mpr (by omega)
        have hpr_c := (Nat.coprime_primes hp hr).mpr (by omega)
        have hqr_c := (Nat.coprime_primes hq hr).mpr (by omega)
        exact (Nat.squarefree_mul (Nat.Coprime.mul_left hpr_c hqr_c)).mpr ⟨(Nat.squarefree_mul hpq_c).mpr ⟨hp.squarefree, hq.squarefree⟩, hr.squarefree⟩
      have hpf : (p * q * r).primeFactors = {p, q, r} := by
        ext u; simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hu, hd, _⟩
          rcases (Nat.Prime.dvd_mul hu).mp hd with hd1 | hdr
          · rcases (Nat.Prime.dvd_mul hu).mp hd1 with hdp | hdq
            · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hu hp).mp hdp)
            · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hu hq).mp hdq))
          · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hu hr).mp hdr))
        · rintro (rfl | rfl | rfl)
          · exact ⟨hp, ⟨q * r, by ring⟩, hpqr_ne0⟩
          · exact ⟨hq, ⟨p * r, by ring⟩, hpqr_ne0⟩
          · exact ⟨hr, ⟨p * q, by ring⟩, hpqr_ne0⟩
      have hcard3 : (p * q * r).primeFactors.card = 3 := by
        rw [hpf, Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
      simp only [S_3, S_sqf, cpI, Finset.mem_filter, Finset.mem_range]
      exact ⟨⟨⟨by omega, h4, h2⟩, Nat.not_prime_mul (by nlinarith [hp.two_le, hq.two_le]) hr.ne_one, by rw [hmin]; exact hp5, hsqf⟩, hcard3⟩
    · rintro ⟨p₁, q₁, r₁⟩ h₁ ⟨p₂, q₂, r₂⟩ h₂ heq
      simp only [S3_all, Finset.mem_filter] at h₁ h₂
      rcases h₁.2 with ⟨hp1, hq1, hr1, hpq1, hqr1, _, _, _⟩
      rcases h₂.2 with ⟨hp2, hq2, hr2, hpq2, hqr2, _, _, _⟩
      have hset : ({p₁, q₁, r₁} : Finset ℕ) = {p₂, q₂, r₂} := by
        have hpf : ∀ {p q r : ℕ}, p.Prime → q.Prime → r.Prime → (p * q * r).primeFactors = {p, q, r} := by
          intro p q r hp hq hr
          have hne0 : p * q * r ≠ 0 := mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero
          ext u; simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hu, hd, _⟩
            rcases (Nat.Prime.dvd_mul hu).mp hd with hd1 | hdr
            · rcases (Nat.Prime.dvd_mul hu).mp hd1 with hdp | hdq
              · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hu hp).mp hdp)
              · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hu hq).mp hdq))
            · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hu hr).mp hdr))
          · rintro (rfl | rfl | rfl)
            · exact ⟨hp, ⟨q * r, by ring⟩, hne0⟩
            · exact ⟨hq, ⟨p * r, by ring⟩, hne0⟩
            · exact ⟨hr, ⟨p * q, by ring⟩, hne0⟩
        rw [← hpf hp1 hq1 hr1, ← hpf hp2 hq2 hr2, heq]
      have hm : ∀ u, (u = p₁ ∨ u = q₁ ∨ u = r₁) ↔ (u = p₂ ∨ u = q₂ ∨ u = r₂) := fun u => by
        simpa [Finset.mem_insert, Finset.mem_singleton] using Finset.ext_iff.mp hset u
      have h1a := (hm p₁).mp (Or.inl rfl)
      have h1b := (hm q₁).mp (Or.inr (Or.inl rfl))
      have h1c := (hm r₁).mp (Or.inr (Or.inr rfl))
      have h2a := (hm p₂).mpr (Or.inl rfl)
      have h2b := (hm q₂).mpr (Or.inr (Or.inl rfl))
      have h2c := (hm r₂).mpr (Or.inr (Or.inr rfl))
      have hp_eq : p₁ = p₂ := by omega
      have hq_eq : q₁ = q₂ := by omega
      have hr_eq : r₁ = r₂ := by omega
      subst hp_eq; subst hq_eq; subst hr_eq; rfl
    · intro x hx
      simp only [S_3, S_sqf, Finset.mem_filter] at hx
      rcases hx with ⟨⟨hxI, hcomp, h5, hsqf⟩, hcard3⟩
      have hlen : (x.primeFactors.sort (· ≤ ·)).length = 3 := by rw [Finset.length_sort]; exact hcard3
      rcases List.length_eq_three.mp hlen with ⟨p, q, r, hlist⟩
      have hnodup := Finset.sort_nodup x.primeFactors (· ≤ ·)
      have hord := Finset.pairwise_sort x.primeFactors (· ≤ ·)
      rw [hlist] at hnodup hord
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp,
        List.nodup_cons, List.not_mem_nil, not_false_eq_true] at hord hnodup
      have hpq : p < q := by omega
      have hqr : q < r := by omega
      have hmem : ∀ u, u ∈ x.primeFactors ↔ u = p ∨ u = q ∨ u = r := by
        intro u; rw [← Finset.mem_sort (· ≤ ·), hlist]; simp
      have hp : p.Prime := Nat.prime_of_mem_primeFactors ((hmem p).mpr (Or.inl rfl))
      have hq : q.Prime := Nat.prime_of_mem_primeFactors ((hmem q).mpr (Or.inr (Or.inl rfl)))
      have hr : r.Prime := Nat.prime_of_mem_primeFactors ((hmem r).mpr (Or.inr (Or.inr rfl)))
      have hx_eq : x = p * q * r := by
        rw [← Nat.prod_primeFactors_of_squarefree hsqf, ← Finset.prod_toList]
        have hperm := (Finset.sort_perm_toList x.primeFactors (· ≤ ·)).symm
        rw [hperm.prod_eq, hlist]; simp [mul_assoc]
      have hmin : x.minFac = p := by
        have h1 : x.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (Nat.dvd_of_mem_primeFactors ((hmem p).mpr (Or.inl rfl)))
        have hmem_m : x.minFac ∈ x.primeFactors := by
          rw [Nat.mem_primeFactors]
          simp only [cpI, Finset.mem_filter] at hxI
          exact ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd x, by omega⟩
        rcases (hmem x.minFac).mp hmem_m with h | h | h <;> omega
      simp only [cpI, Finset.mem_filter, Finset.mem_range] at hxI
      refine ⟨(p, q, r), ?_, hx_eq.symm⟩
      simp only [S3_all, Finset.mem_filter, Finset.mem_map, Finset.mem_product, Finset.mem_range]
      have hp_lt : p < n := lt_of_le_of_lt (Nat.le_of_dvd (by omega) ⟨q * r, by rw [hx_eq]; ring⟩) hxI.1
      have hq_lt : q < n := lt_of_le_of_lt (Nat.le_of_dvd (by omega) ⟨p * r, by rw [hx_eq]; ring⟩) hxI.1
      have hr_lt : r < n := lt_of_le_of_lt (Nat.le_of_dvd (by omega) ⟨p * q, by rw [hx_eq]; ring⟩) hxI.1
      refine ⟨⟨((p, q), r), ⟨⟨hp_lt, hq_lt⟩, hr_lt⟩, rfl⟩,
        hp, hq, hr, hpq, hqr, by rw [← hmin]; exact h5, by rw [← hx_eq]; exact hxI.2.1, by rw [← hx_eq]; exact hxI.2.2⟩
    · rintro ⟨p, q, r⟩ ht
      simp only [S3_all, Finset.mem_filter] at ht
      rcases ht.2 with ⟨hp, hq, hr, hpq, hqr, hp5, h4, h2⟩
      have hxI : p * q * r ∈ cpI n := by simp only [cpI, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, h4, h2⟩
      exact (cpCost_sqf_three hp hq hr hpq hqr hxI hp5).symm
  rw [hsum_bij, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm _ 2,
    Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_comm _ 2]
  rfl

end Conjectures.TriangleLogSaving.Cp01
