import Mathlib
import Conjectures.LonelyRunner.BohmanPengCoprimeMappingSmallSpeeds.Core

namespace BohmanPengCoprimeAux

-- Helper 5A: Case 2 contradiction via Brun's pure sieve when |S'| < delta * m
private lemma case2_brun_contradiction {N m b' y z k : ℕ} {S' T' : Finset ℕ}
    (hm : 1 ≤ m) (hz : 3 ≤ z) (hk : 1 ≤ k)
    (hT'_sub : T' ⊆ ap2 b' m) (hS'ne : S'.Nonempty) (hST' : m + 1 ≤ S'.card + T'.card)
    (hS'_bd : ∀ s ∈ S', 1 ≤ s ∧ s ≤ 2 * N)
    (hbad : ∀ s ∈ S', ∀ t ∈ T', ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ s ∧ p ∣ t)
    (hcond2a : 2 * Real.exp 1 * (Real.log (Real.log (z : ℝ)) + 6) ≤ (2 * k : ℝ))
    (hcond2b : Real.exp (-7) / Real.log (z : ℝ) - 2 * (1 / 2 : ℝ) ^ (2 * k) -
        ((z + 1 : ℝ) ^ (2 * k)) / (m : ℝ) -
        (2 * Real.log ((2 * N : ℕ) : ℝ) + 1) * (1 / (z : ℝ) + 1 / (m : ℝ)) >
        5 / Real.sqrt (y : ℝ))
    (hS'small : (S'.card : ℝ) < (5 / Real.sqrt (y : ℝ)) * (m : ℝ)) : False := by
  classical
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  obtain ⟨s₀, hs₀⟩ := hS'ne
  have hs₀1 := (hS'_bd s₀ hs₀).1
  have hs₀2 := (hS'_bd s₀ hs₀).2
  let P₁ := (Finset.Icc 3 z).filter (fun p => Nat.Prime p ∧ p ∣ s₀)
  have hP₁_sub : P₁ ⊆ (Finset.Icc 3 z).filter Nat.Prime := fun p hp => by
    simp only [P₁, Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
  have hP₁_card : P₁.card ≤ z := by
    have hsub : P₁ ⊆ Finset.Icc 1 z := fun p hp => by
      simp only [P₁, Finset.mem_filter, Finset.mem_Icc] at hp ⊢; omega
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  have hS1_le : ∑ p ∈ P₁, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log (z : ℝ)) + 6 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hP₁_sub (fun _ _ _ => by positivity)).trans
      (sum_inv_odd_primes_le z hz)
  have h2k_P₁ : 2 * Real.exp 1 * (∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) ≤ (2 * k : ℝ) := by
    have := mul_le_mul_of_nonneg_left hS1_le (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1)
    linarith
  have hbrun := brun_pure_sieve_ap2 b' m k hk P₁
    (fun p hp => ⟨(Finset.mem_filter.mp hp).2.1, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1⟩)
    h2k_P₁
  have hprod_ge := prod_one_sub_inv_odd_primes_ge hz hP₁_sub
  let P₂ := (Finset.Icc 1 s₀).filter (fun p => Nat.Prime p ∧ z < p ∧ p ∣ s₀)
  have hP₂_card : (P₂.card : ℝ) ≤ 2 * Real.log ((2 * N : ℕ) : ℝ) + 1 := by
    have hsub : P₂ ⊆ (Finset.Icc 1 s₀).filter (fun p => Nat.Prime p ∧ p ∣ s₀) := fun p hp => by
      simp only [P₂, Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1, hp.2.2.2⟩
    have h1 : (P₂.card : ℝ) ≤ (((Finset.Icc 1 s₀).filter (fun p => Nat.Prime p ∧ p ∣ s₀)).card : ℝ) :=
      by exact_mod_cast Finset.card_le_card hsub
    have h2 := card_prime_divisors_le_log s₀ hs₀1
    have h3 : Real.log (s₀ : ℝ) ≤ Real.log ((2 * N : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hs₀1) (by exact_mod_cast hs₀2)
    linarith
  let GoodSmall := (ap2 b' m).filter (fun x => ∀ p ∈ P₁, ¬ p ∣ x)
  let BadLarge := P₂.biUnion (fun p => (ap2 b' m).filter (fun x => p ∣ x))
  have hcov : GoodSmall ⊆ (ap2 b' m \ T') ∪ BadLarge := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_union]
    by_cases hxT : x ∈ T'
    · right
      obtain ⟨p, hp_pr, hp3, hps, hpx⟩ := hbad s₀ hs₀ x hxT
      have hpz : z < p := by
        by_contra hle; push_neg at hle
        exact hx.2 p (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, hle⟩, hp_pr, hps⟩) hpx
      have hps_le : p ≤ s₀ := Nat.le_of_dvd hs₀1 hps
      exact Finset.mem_biUnion.mpr ⟨p,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hps_le⟩, hp_pr, hpz, hps⟩,
        Finset.mem_filter.mpr ⟨hx.1, hpx⟩⟩
    · left; exact Finset.mem_sdiff.mpr ⟨hx.1, hxT⟩
  have hBadLarge_card : (BadLarge.card : ℝ) ≤
      (2 * Real.log ((2 * N : ℕ) : ℝ) + 1) * ((m : ℝ) / (z : ℝ) + 1) := by
    have h1 : BadLarge.card ≤ ∑ p ∈ P₂, ((ap2 b' m).filter (fun x => p ∣ x)).card :=
      Finset.card_biUnion_le
    have h2 : ∑ p ∈ P₂, (((ap2 b' m).filter (fun x => p ∣ x)).card : ℝ) ≤
        ∑ _p ∈ P₂, ((m : ℝ) / (z : ℝ) + 1) := by
      refine Finset.sum_le_sum (fun p hp => ?_)
      have hpf := Finset.mem_filter.mp hp
      have hp_pr := hpf.2.1
      have hp_gtz := hpf.2.2.1
      have hcop2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp_pr).mpr (by omega)
      have hcnt := (card_ap2_dvd b' m p hp_pr.pos hcop2p).2
      have hle1 : (((ap2 b' m).filter (fun x => p ∣ x)).card : ℝ) ≤ ((m / p : ℕ) : ℝ) + 1 := by
        exact_mod_cast hcnt
      have hle2 : ((m / p : ℕ) : ℝ) ≤ (m : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hp_pr.pos)]; exact_mod_cast Nat.div_mul_le_self m p
      have hle3 : (m : ℝ) / (p : ℝ) ≤ (m : ℝ) / (z : ℝ) :=
        div_le_div_of_nonneg_left hm_pos_r.le (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hp_gtz.le)
      linarith
    have h3 : (BadLarge.card : ℝ) ≤ (P₂.card : ℝ) * ((m : ℝ) / (z : ℝ) + 1) := by
      calc (BadLarge.card : ℝ) ≤ ∑ p ∈ P₂, (((ap2 b' m).filter (fun x => p ∣ x)).card : ℝ) := by
            exact_mod_cast h1
        _ ≤ ∑ _p ∈ P₂, ((m : ℝ) / (z : ℝ) + 1) := h2
        _ = (P₂.card : ℝ) * ((m : ℝ) / (z : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    exact h3.trans (mul_le_mul_of_nonneg_right hP₂_card (by positivity))
  have hmiss : ((ap2 b' m \ T').card : ℝ) < (5 / Real.sqrt (y : ℝ)) * (m : ℝ) := by
    have hcard_sdiff : (ap2 b' m \ T').card = m - T'.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT'_sub, card_ap2]
    have hle : m - T'.card ≤ S'.card := by omega
    rw [hcard_sdiff]
    exact (by exact_mod_cast hle : ((m - T'.card : ℕ) : ℝ) ≤ (S'.card : ℝ)).trans_lt hS'small
  have hcov_r : (GoodSmall.card : ℝ) ≤ ((ap2 b' m \ T').card : ℝ) + (BadLarge.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  have hpow_le : ((P₁.card + 1 : ℝ) ^ (2 * k)) ≤ ((z + 1 : ℝ) ^ (2 * k)) :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hP₁_card 1) (2 * k)
  have hmul_c2b := mul_lt_mul_of_pos_left hcond2b hm_pos_r
  have hrew_c2b : (m : ℝ) * (Real.exp (-7) / Real.log (z : ℝ) - 2 * (1 / 2 : ℝ) ^ (2 * k) -
      (z + 1 : ℝ) ^ (2 * k) / (m : ℝ) -
      (2 * Real.log ((2 * N : ℕ) : ℝ) + 1) * (1 / (z : ℝ) + 1 / (m : ℝ))) =
      (m : ℝ) * (Real.exp (-7) / Real.log (z : ℝ) - 2 * (1 / 2 : ℝ) ^ (2 * k)) -
      (z + 1 : ℝ) ^ (2 * k) -
      (2 * Real.log ((2 * N : ℕ) : ℝ) + 1) * ((m : ℝ) / (z : ℝ) + 1) := by
    have hne : (m : ℝ) ≠ 0 := hm_pos_r.ne'
    have hmul_z : (m : ℝ) * (1 / (z : ℝ) + 1 / (m : ℝ)) = (m : ℝ) / (z : ℝ) + 1 := by
      rw [mul_add, mul_one_div, mul_one_div, div_self hne]
    have hmul_p : (m : ℝ) * ((z + 1 : ℝ) ^ (2 * k) / (m : ℝ)) = (z + 1 : ℝ) ^ (2 * k) :=
      mul_div_cancel₀ _ hne
    linear_combination -hmul_p - (2 * Real.log ((2 * N : ℕ) : ℝ) + 1) * hmul_z
  have hprod_mul : (m : ℝ) * (Real.exp (-7) / Real.log (z : ℝ) - 2 * (1 / 2 : ℝ) ^ (2 * k)) ≤
      (m : ℝ) * (∏ p ∈ P₁, (1 - 1 / (p : ℝ)) - 2 * (1 / 2 : ℝ) ^ (2 * k)) :=
    mul_le_mul_of_nonneg_left (by linarith) hm_pos_r.le
  linarith

-- Helper 5B: Telescoping bound ∑_{p ∈ Ioc y M} (1/(p-1) - 1/p) <= 1/y
private lemma sum_Ioc_inv_sub_le (y M : ℕ) (hy : 1 ≤ y) :
    ∑ p ∈ Finset.Ioc y M, (1 / ((p - 1 : ℕ) : ℝ) - 1 / (p : ℝ)) ≤ 1 / (y : ℝ) := by
  by_cases hle : M ≤ y
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity
  · have hrec : ∀ M' : ℕ, y ≤ M' →
        ∑ p ∈ Finset.Ioc y M', (1 / ((p - 1 : ℕ) : ℝ) - 1 / (p : ℝ)) =
        1 / (y : ℝ) - 1 / (M' : ℝ) := by
      intro M' hM'
      induction M' with
      | zero => omega
      | succ M' ih =>
        by_cases hlt : M' < y
        · have heq : M' + 1 = y := by omega
          rw [heq, Finset.Ioc_self]; simp
        · push_neg at hlt
          have hIoc : Finset.Ioc y (M' + 1) = insert (M' + 1) (Finset.Ioc y M') := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          rw [hIoc, Finset.sum_insert (by simp), ih hlt]
          simp only [Nat.add_sub_cancel]; ring
    rw [hrec M (by omega)]
    have : 0 ≤ 1 / (M : ℝ) := by positivity
    linarith

-- Helper 5C: Two heavy residue classes mod Q MUST share a prime in Py
private lemma heavy_pair_shares_small_prime {N m a b y : ℕ} {S T : Finset ℕ}
    (hm : 1 ≤ m) (hy : 3 ≤ y) (hS_sub : S ⊆ ap2 a m) (hT_sub : T ⊆ ap2 b m)
    (hS_bd : ∀ s ∈ S, 1 ≤ s ∧ s ≤ 2 * N)
    (hno : ∀ s ∈ S, ∀ t ∈ T, ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ s ∧ p ∣ t)
    (hcond1a : (5 / Real.sqrt (y : ℝ)) * ((m : ℝ) / ((4 ^ y : ℕ) : ℝ)) > 8 * Real.log ((2 * N : ℕ) : ℝ) + 4)
    {r₁ r₂ : ℕ}
    (hr₁_lt : r₁ < ∏ p ∈ (Finset.Icc 3 y).filter Nat.Prime, p)
    (hr₂_lt : r₂ < ∏ p ∈ (Finset.Icc 3 y).filter Nat.Prime, p)
    (hSr_ge : (5 / Real.sqrt (y : ℝ)) * ((m : ℝ) / ((∏ p ∈ (Finset.Icc 3 y).filter Nat.Prime, p : ℕ) : ℝ)) ≤
        ((S.filter (fun s => s % (∏ p ∈ (Finset.Icc 3 y).filter Nat.Prime, p) = r₁)).card : ℝ))
    (hTr_ge : (5 / Real.sqrt (y : ℝ)) * ((m : ℝ) / ((∏ p ∈ (Finset.Icc 3 y).filter Nat.Prime, p : ℕ) : ℝ)) ≤
        ((T.filter (fun t => t % (∏ p ∈ (Finset.Icc 3 y).filter Nat.Prime, p) = r₂)).card : ℝ)) :
    ∃ p ∈ (Finset.Icc 3 y).filter Nat.Prime, p ∣ r₁ ∧ p ∣ r₂ := by
  classical
  set Py := (Finset.Icc 3 y).filter Nat.Prime
  set Q := ∏ p ∈ Py, p
  have hQ_pos : 0 < Q := Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.pos)
  have hQ_pos_r : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hy_pos_r : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_le : Q ≤ 4 ^ y := by
    have hsub : Py ⊆ (Finset.Icc 1 y).filter Nat.Prime := fun p hp => by
      simp only [Py, Finset.mem_filter, Finset.mem_Icc] at hp ⊢; exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    calc Q ≤ ∏ p ∈ (Finset.Icc 1 y).filter Nat.Prime, p :=
          Finset.prod_le_prod_of_subset_of_one_le' hsub (fun p hp _ => (Finset.mem_filter.mp hp).2.one_le)
      _ ≤ 4 ^ y := primorial_le_four_pow y
  have hQ_le_r : (Q : ℝ) ≤ ((4 ^ y : ℕ) : ℝ) := by exact_mod_cast hQ_le
  have hcop2Q : Nat.Coprime 2 Q := by
    apply Nat.Coprime.prod_right; intro p hp
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    exact (Nat.coprime_primes Nat.prime_two (Finset.mem_filter.mp hp).2).mpr (by omega)
  set delta : ℝ := 5 / Real.sqrt (y : ℝ)
  have hdelta_pos : 0 < delta := by positivity
  set S1 := S.filter (fun s => s % Q = r₁)
  set T2 := T.filter (fun t => t % Q = r₂)
  by_contra hcopQ
  push_neg at hcopQ
  have hbig : ∀ s ∈ S1, ∀ t ∈ T2, ∃ p : ℕ, Nat.Prime p ∧ y < p ∧ p ∣ s ∧ p ∣ t := by
    intro s hs t ht
    obtain ⟨p, hpr, hp3, hps, hpt⟩ := hno s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1
    have hpy : y < p := by
      by_contra hle; push_neg at hle
      have hpPy : p ∈ Py := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, hle⟩, hpr⟩
      have hpQ : p ∣ Q := Finset.dvd_prod_of_mem _ hpPy
      have hpr1 : p ∣ r₁ := by rw [← (Finset.mem_filter.mp hs).2]; exact (Nat.dvd_mod_iff hpQ).mpr hps
      have hpr2 : p ∣ r₂ := by rw [← (Finset.mem_filter.mp ht).2]; exact (Nat.dvd_mod_iff hpQ).mpr hpt
      exact hcopQ p hpPy hpr1 hpr2
    exact ⟨p, hpr, hpy, hps, hpt⟩
  set Mcut := m / Q
  let BadMid := ((Finset.Ioc y Mcut).filter Nat.Prime).biUnion (fun p =>
    (S1.filter (fun s => p ∣ s)) ×ˢ (T2.filter (fun t => p ∣ t)))
  let BadHigh := S1.biUnion (fun s =>
    ((Finset.Icc 1 s).filter (fun p => Nat.Prime p ∧ Mcut < p ∧ y < p ∧ p ∣ s)).biUnion (fun p =>
      (T2.filter (fun t => p ∣ t)).image (fun t => (s, t))))
  have hcov_pair : S1 ×ˢ T2 ⊆ BadMid ∪ BadHigh := by
    intro st hst
    rw [Finset.mem_product] at hst
    obtain ⟨p, hpr, hpy, hps, hpt⟩ := hbig st.1 hst.1 st.2 hst.2
    rw [Finset.mem_union]
    by_cases hle : p ≤ Mcut
    · left
      exact Finset.mem_biUnion.mpr ⟨p,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpy, hle⟩, hpr⟩,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hst.1, hps⟩,
          Finset.mem_filter.mpr ⟨hst.2, hpt⟩⟩⟩
    · right
      have hs1 := (hS_bd st.1 (Finset.mem_filter.mp hst.1).1).1
      have hple : p ≤ st.1 := Nat.le_of_dvd hs1 hps
      exact Finset.mem_biUnion.mpr ⟨st.1, hst.1,
        Finset.mem_biUnion.mpr ⟨p,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hple⟩, hpr, by omega, hpy, hps⟩,
          Finset.mem_image.mpr ⟨st.2, Finset.mem_filter.mpr ⟨hst.2, hpt⟩, rfl⟩⟩⟩
  have hMid : (BadMid.card : ℝ) ≤ 9 * ((m : ℝ) / (Q : ℝ)) ^ 2 / (y : ℝ) := by
    have hn : BadMid.card ≤ ∑ p ∈ (Finset.Ioc y Mcut).filter Nat.Prime,
        ((S1.filter (fun s => p ∣ s)) ×ˢ (T2.filter (fun t => p ∣ t))).card := Finset.card_biUnion_le
    have h1 : (BadMid.card : ℝ) ≤ ∑ p ∈ (Finset.Ioc y Mcut).filter Nat.Prime,
        ((S1.filter (fun s => p ∣ s)).card : ℝ) * ((T2.filter (fun t => p ∣ t)).card : ℝ) := by
      have hn_r : (BadMid.card : ℝ) ≤ ((∑ p ∈ (Finset.Ioc y Mcut).filter Nat.Prime,
          ((S1.filter (fun s => p ∣ s)) ×ˢ (T2.filter (fun t => p ∣ t))).card : ℕ) : ℝ) := by
        exact_mod_cast hn
      rw [Nat.cast_sum] at hn_r
      exact hn_r.trans_eq (Finset.sum_congr rfl (fun p _ => by rw [Finset.card_product, Nat.cast_mul]))
    have h2 : ∑ p ∈ (Finset.Ioc y Mcut).filter Nat.Prime,
          ((S1.filter (fun s => p ∣ s)).card : ℝ) * ((T2.filter (fun t => p ∣ t)).card : ℝ) ≤
        ∑ p ∈ Finset.Ioc y Mcut, 9 * ((m : ℝ) / (Q : ℝ)) ^ 2 * (1 / ((p - 1 : ℕ) : ℝ) - 1 / (p : ℝ)) := by
      refine (Finset.sum_le_sum (fun p hp => ?_)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p hp _ => ?_))
      · have hpf := Finset.mem_filter.mp hp
        have hpr := hpf.2
        have hpy := (Finset.mem_Ioc.mp hpf.1).1
        have hpm := (Finset.mem_Ioc.mp hpf.1).2
        have hcop2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hpr).mpr (by omega)
        have hcopQp : Nat.Coprime Q p := by
          apply Nat.Coprime.prod_left; intro q hq
          have hqpr := (Finset.mem_filter.mp hq).2
          have hqle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
          exact (Nat.coprime_primes hqpr hpr).mpr (by omega)
        have hS_sub' : S1.filter (fun s => p ∣ s) ⊆ (ap2 a m).filter (fun x => x % Q = r₁ ∧ p ∣ x) := fun s hs => by
          simp only [S1, Finset.mem_filter] at hs ⊢; exact ⟨hS_sub hs.1.1, hs.1.2, hs.2⟩
        have hT_sub' : T2.filter (fun t => p ∣ t) ⊆ (ap2 b m).filter (fun x => x % Q = r₂ ∧ p ∣ x) := fun t ht => by
          simp only [T2, Finset.mem_filter] at ht ⊢; exact ⟨hT_sub ht.1.1, ht.1.2, ht.2⟩
        have hcS := (Finset.card_le_card hS_sub').trans
          (card_ap2_mod_and_dvd a m Q r₁ p hQ_pos hpr.pos hcop2Q hcop2p hcopQp hr₁_lt)
        have hcT := (Finset.card_le_card hT_sub').trans
          (card_ap2_mod_and_dvd b m Q r₂ p hQ_pos hpr.pos hcop2Q hcop2p hcopQp hr₂_lt)
        have hQp_pos : (0 : ℝ) < (Q : ℝ) * (p : ℝ) := mul_pos hQ_pos_r (Nat.cast_pos.mpr hpr.pos)
        have hmp_ge1 : (1 : ℝ) ≤ (m : ℝ) / ((Q : ℝ) * (p : ℝ)) := by
          rw [one_le_div hQp_pos]
          have h1' : Q * p ≤ Q * Mcut := Nat.mul_le_mul_left Q hpm
          have h2' : Q * Mcut ≤ m := by rw [mul_comm]; exact Nat.div_mul_le_self m Q
          exact_mod_cast h1'.trans h2'
        have hdiv_le : ((m / (Q * p) : ℕ) : ℝ) ≤ (m : ℝ) / ((Q : ℝ) * (p : ℝ)) := by
          rw [le_div_iff₀ hQp_pos, ← Nat.cast_mul, ← Nat.cast_mul]
          exact_mod_cast Nat.div_mul_le_self m (Q * p)
        have hrew : (m : ℝ) / ((Q : ℝ) * (p : ℝ)) = ((m : ℝ) / (Q : ℝ)) / (p : ℝ) := by rw [div_div]
        have hrew3 : 3 * ((m : ℝ) / (Q : ℝ)) / (p : ℝ) = 3 * (((m : ℝ) / (Q : ℝ)) / (p : ℝ)) := by ring
        have hS_r : ((S1.filter (fun s => p ∣ s)).card : ℝ) ≤ 3 * ((m : ℝ) / (Q : ℝ)) / (p : ℝ) := by
          have hle : ((S1.filter (fun s => p ∣ s)).card : ℝ) ≤ ((m / (Q * p) : ℕ) : ℝ) + 1 := by exact_mod_cast hcS
          linarith
        have hT_r : ((T2.filter (fun t => p ∣ t)).card : ℝ) ≤ 3 * ((m : ℝ) / (Q : ℝ)) / (p : ℝ) := by
          have hle : ((T2.filter (fun t => p ∣ t)).card : ℝ) ≤ ((m / (Q * p) : ℕ) : ℝ) + 1 := by exact_mod_cast hcT
          linarith
        have hmul : ((S1.filter (fun s => p ∣ s)).card : ℝ) * ((T2.filter (fun t => p ∣ t)).card : ℝ) ≤
            9 * ((m : ℝ) / (Q : ℝ)) ^ 2 / ((p : ℝ) ^ 2) := by
          have h := mul_le_mul hS_r hT_r (Nat.cast_nonneg _) (by positivity)
          linarith [show (3 * ((m : ℝ) / (Q : ℝ)) / (p : ℝ)) * (3 * ((m : ℝ) / (Q : ℝ)) / (p : ℝ)) =
            9 * ((m : ℝ) / (Q : ℝ)) ^ 2 / ((p : ℝ) ^ 2) by ring]
        have hp2 : 1 / ((p : ℝ) ^ 2) ≤ 1 / ((p - 1 : ℕ) : ℝ) - 1 / (p : ℝ) := by
          have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
          have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
          have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by
            have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
            linarith
          rw [hcast, show 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) by
            field_simp [hp0.ne', hpm1.ne']; ring]
          exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
        calc _ ≤ 9 * ((m : ℝ) / (Q : ℝ)) ^ 2 / ((p : ℝ) ^ 2) := hmul
          _ = 9 * ((m : ℝ) / (Q : ℝ)) ^ 2 * (1 / ((p : ℝ) ^ 2)) := by ring
          _ ≤ 9 * ((m : ℝ) / (Q : ℝ)) ^ 2 * (1 / ((p - 1 : ℕ) : ℝ) - 1 / (p : ℝ)) :=
              mul_le_mul_of_nonneg_left hp2 (by positivity)
      · have hp1 := (Finset.mem_Ioc.mp hp).1
        have hpm1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hle : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
        exact mul_nonneg (by positivity) (by linarith [one_div_le_one_div_of_le hpm1 hle])
    calc (BadMid.card : ℝ) ≤ _ := h1.trans h2
      _ = 9 * ((m : ℝ) / (Q : ℝ)) ^ 2 * ∑ p ∈ Finset.Ioc y Mcut, (1 / ((p - 1 : ℕ) : ℝ) - 1 / (p : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ 9 * ((m : ℝ) / (Q : ℝ)) ^ 2 * (1 / (y : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Ioc_inv_sub_le y Mcut (by omega)) (by positivity)
      _ = 9 * ((m : ℝ) / (Q : ℝ)) ^ 2 / (y : ℝ) := by ring
  have hHigh : (BadHigh.card : ℝ) ≤ (S1.card : ℝ) * (2 * Real.log ((2 * N : ℕ) : ℝ) + 1) := by
    have h1 : BadHigh.card ≤ ∑ s ∈ S1,
        (((Finset.Icc 1 s).filter (fun p => Nat.Prime p ∧ Mcut < p ∧ y < p ∧ p ∣ s)).biUnion (fun p =>
          (T2.filter (fun t => p ∣ t)).image (fun t => (s, t)))).card := Finset.card_biUnion_le
    have h2 : ∀ s ∈ S1,
        ((((Finset.Icc 1 s).filter (fun p => Nat.Prime p ∧ Mcut < p ∧ y < p ∧ p ∣ s)).biUnion (fun p =>
          (T2.filter (fun t => p ∣ t)).image (fun t => (s, t)))).card : ℝ) ≤
        2 * Real.log ((2 * N : ℕ) : ℝ) + 1 := by
      intro s hs
      have hsS := (Finset.mem_filter.mp hs).1
      have hs1 := (hS_bd s hsS).1
      have hs2 := (hS_bd s hsS).2
      set Ps := (Finset.Icc 1 s).filter (fun p => Nat.Prime p ∧ Mcut < p ∧ y < p ∧ p ∣ s)
      have hcard1 : ∀ p ∈ Ps, ((T2.filter (fun t => p ∣ t)).image (fun t => (s, t))).card ≤ 1 := by
        intro p hp
        have hpf := Finset.mem_filter.mp hp
        have hpr := hpf.2.1; have hpm := hpf.2.2.1; have hpy := hpf.2.2.2.1
        have hcop2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hpr).mpr (by omega)
        have hcopQp : Nat.Coprime Q p := by
          apply Nat.Coprime.prod_left; intro q hq
          have hqpr := (Finset.mem_filter.mp hq).2
          have hqle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
          exact (Nat.coprime_primes hqpr hpr).mpr (by omega)
        have hT_sub' : T2.filter (fun t => p ∣ t) ⊆ (ap2 b m).filter (fun x => x % Q = r₂ ∧ p ∣ x) := fun t ht => by
          simp only [T2, Finset.mem_filter] at ht ⊢; exact ⟨hT_sub ht.1.1, ht.1.2, ht.2⟩
        have hcT := (Finset.card_le_card hT_sub').trans
          (card_ap2_mod_and_dvd b m Q r₂ p hQ_pos hpr.pos hcop2Q hcop2p hcopQp hr₂_lt)
        have hzero : m / (Q * p) = 0 := by
          apply Nat.div_eq_of_lt
          have h1' : m < Q * (Mcut + 1) := by
            have hd : Q * Mcut + m % Q = m := Nat.div_add_mod m Q
            have hm' : m % Q < Q := Nat.mod_lt m hQ_pos
            have hmul : Q * (Mcut + 1) = Q * Mcut + Q := by ring
            omega
          have h2' : Q * (Mcut + 1) ≤ Q * p := Nat.mul_le_mul_left Q (by omega)
          omega
        rw [hzero] at hcT
        exact Finset.card_image_le.trans hcT
      have hle_Ps : (Ps.biUnion (fun p => (T2.filter (fun t => p ∣ t)).image (fun t => (s, t)))).card ≤ Ps.card := by
        calc _ ≤ ∑ p ∈ Ps, ((T2.filter (fun t => p ∣ t)).image (fun t => (s, t))).card := Finset.card_biUnion_le
          _ ≤ ∑ _p ∈ Ps, 1 := Finset.sum_le_sum hcard1
          _ = Ps.card := by simp
      have hsub : Ps ⊆ (Finset.Icc 1 s).filter (fun p => Nat.Prime p ∧ p ∣ s) := fun p hp => by
        simp only [Ps, Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1, hp.2.2.2.2⟩
      have h3 := (by exact_mod_cast hle_Ps.trans (Finset.card_le_card hsub) :
        ((Ps.biUnion _).card : ℝ) ≤ (((Finset.Icc 1 s).filter (fun p => Nat.Prime p ∧ p ∣ s)).card : ℝ)).trans
        (card_prime_divisors_le_log s hs1)
      have hlog : Real.log (s : ℝ) ≤ Real.log ((2 * N : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hs1) (by exact_mod_cast hs2)
      linarith
    calc (BadHigh.card : ℝ) ≤ ∑ s ∈ S1, _ := by exact_mod_cast h1
      _ ≤ ∑ _s ∈ S1, (2 * Real.log ((2 * N : ℕ) : ℝ) + 1) := Finset.sum_le_sum h2
      _ = (S1.card : ℝ) * (2 * Real.log ((2 * N : ℕ) : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
  have htot : (S1.card : ℝ) * (T2.card : ℝ) ≤ (BadMid.card : ℝ) + (BadHigh.card : ℝ) := by
    have hn : (S1 ×ˢ T2).card ≤ BadMid.card + BadHigh.card :=
      (Finset.card_le_card hcov_pair).trans (Finset.card_union_le _ _)
    rw [Finset.card_product] at hn; exact_mod_cast hn
  have hmid_lt : 9 * ((m : ℝ) / (Q : ℝ)) ^ 2 / (y : ℝ) ≤ (9 / 25 : ℝ) * ((S1.card : ℝ) * (T2.card : ℝ)) := by
    have hsq : delta ^ 2 = 25 / (y : ℝ) := by
      dsimp only [delta]; rw [div_pow, Real.sq_sqrt hy_pos_r.le]; norm_num
    have hprod := mul_le_mul hSr_ge hTr_ge (by positivity) (Nat.cast_nonneg _)
    have hrew : (delta * ((m : ℝ) / (Q : ℝ))) * (delta * ((m : ℝ) / (Q : ℝ))) =
        25 * ((m : ℝ) / (Q : ℝ)) ^ 2 / (y : ℝ) := by
      calc _ = delta ^ 2 * ((m : ℝ) / (Q : ℝ)) ^ 2 := by ring
        _ = 25 / (y : ℝ) * ((m : ℝ) / (Q : ℝ)) ^ 2 := by rw [hsq]
        _ = 25 * ((m : ℝ) / (Q : ℝ)) ^ 2 / (y : ℝ) := by ring
    have hle25 : 25 * ((m : ℝ) / (Q : ℝ)) ^ 2 / (y : ℝ) ≤ (S1.card : ℝ) * (T2.card : ℝ) := hrew ▸ hprod
    have hmul9 := mul_le_mul_of_nonneg_left hle25 (by norm_num : (0 : ℝ) ≤ 9 / 25)
    linarith [show (9 / 25 : ℝ) * (25 * ((m : ℝ) / (Q : ℝ)) ^ 2 / (y : ℝ)) =
      9 * ((m : ℝ) / (Q : ℝ)) ^ 2 / (y : ℝ) by ring]
  have hTr_big : 2 * Real.log ((2 * N : ℕ) : ℝ) + 1 < (1 / 4 : ℝ) * (T2.card : ℝ) := by
    have h1 : delta * ((m : ℝ) / ((4 ^ y : ℕ) : ℝ)) ≤ delta * ((m : ℝ) / (Q : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hm_pos_r.le hQ_pos_r hQ_le_r) hdelta_pos.le
    linarith
  have hSr_pos : (0 : ℝ) < (S1.card : ℝ) := by
    have : 0 < delta * ((m : ℝ) / (Q : ℝ)) := by positivity
    linarith
  have hTr_pos : (0 : ℝ) < (T2.card : ℝ) := by
    have : 0 < delta * ((m : ℝ) / (Q : ℝ)) := by positivity
    linarith
  have hhigh_lt : (S1.card : ℝ) * (2 * Real.log ((2 * N : ℕ) : ℝ) + 1) <
      (1 / 4 : ℝ) * ((S1.card : ℝ) * (T2.card : ℝ)) := by nlinarith
  have hprod_pos : (0 : ℝ) < (S1.card : ℝ) * (T2.card : ℝ) := mul_pos hSr_pos hTr_pos
  linarith

-- Helper 5D: Reusable upper bound |S|/m <= |A_mod|/Q + Q/m + delta (and empty-heavy bound)
private lemma card_div_m_le_heavy {a m Q : ℕ} {delta : ℝ} {S : Finset ℕ}
    (hm : 1 ≤ m) (hQ : 0 < Q) (hcop2Q : Nat.Coprime 2 Q) (hdelta : 0 < delta)
    (hS_sub : S ⊆ ap2 a m) :
    let A_mod := (Finset.range Q).filter (fun r => delta * ((m : ℝ) / (Q : ℝ)) ≤ ((S.filter (fun s => s % Q = r)).card : ℝ))
    (S.card : ℝ) / (m : ℝ) ≤ (A_mod.card : ℝ) / (Q : ℝ) + (Q : ℝ) / (m : ℝ) + delta ∧
    (¬ A_mod.Nonempty → (S.card : ℝ) < delta * (m : ℝ)) := by
  classical
  intro A_mod
  have hQ_pos_r : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let Sr : ℕ → Finset ℕ := fun r => S.filter (fun s => s % Q = r)
  have hpart : S.card = ∑ r ∈ Finset.range Q, (Sr r).card := by
    have hbiu : S = (Finset.range Q).biUnion Sr := by
      ext s; simp only [Sr, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun hs => ⟨s % Q, Nat.mod_lt s hQ, hs, rfl⟩, fun ⟨_, _, hs, _⟩ => hs⟩
    rw [hbiu, Finset.card_biUnion]
    intro r₁ _ r₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro s h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  constructor
  · have hsum_r : (S.card : ℝ) =
        (∑ r ∈ A_mod, ((Sr r).card : ℝ)) +
        (∑ r ∈ (Finset.range Q).filter (fun r => ¬ delta * ((m : ℝ) / (Q : ℝ)) ≤ ((Sr r).card : ℝ)),
          ((Sr r).card : ℝ)) := by
      have := (Finset.sum_filter_add_sum_filter_not (Finset.range Q)
        (fun r => delta * ((m : ℝ) / (Q : ℝ)) ≤ ((Sr r).card : ℝ)) (fun r => ((Sr r).card : ℝ))).symm
      rw [hpart, Nat.cast_sum]; exact this
    have h1 : ∑ r ∈ A_mod, ((Sr r).card : ℝ) ≤ (A_mod.card : ℝ) * ((m : ℝ) / (Q : ℝ) + 1) := by
      calc ∑ r ∈ A_mod, ((Sr r).card : ℝ)
          ≤ ∑ _r ∈ A_mod, ((m : ℝ) / (Q : ℝ) + 1) := by
            refine Finset.sum_le_sum (fun r hr => ?_)
            have hr_lt := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
            have hsub : Sr r ⊆ (ap2 a m).filter (fun x => x % Q = r) := fun s hs =>
              Finset.mem_filter.mpr ⟨hS_sub (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2⟩
            have hc := (Finset.card_le_card hsub).trans (card_ap2_mod_eq a m Q r hQ hcop2Q hr_lt).2
            have hd : ((m / Q : ℕ) : ℝ) ≤ (m : ℝ) / (Q : ℝ) := by
              rw [le_div_iff₀ hQ_pos_r]; exact_mod_cast Nat.div_mul_le_self m Q
            have hcr : ((Sr r).card : ℝ) ≤ ((m / Q : ℕ) : ℝ) + 1 := by exact_mod_cast hc
            linarith
        _ = (A_mod.card : ℝ) * ((m : ℝ) / (Q : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ r ∈ (Finset.range Q).filter (fun r => ¬ delta * ((m : ℝ) / (Q : ℝ)) ≤ ((Sr r).card : ℝ)),
          ((Sr r).card : ℝ) ≤ (Q : ℝ) * (delta * ((m : ℝ) / (Q : ℝ))) := by
      calc _ ≤ ∑ _r ∈ (Finset.range Q).filter (fun r => ¬ delta * ((m : ℝ) / (Q : ℝ)) ≤ ((Sr r).card : ℝ)),
            (delta * ((m : ℝ) / (Q : ℝ))) :=
            Finset.sum_le_sum (fun r hr => le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hr).2))
        _ = (((Finset.range Q).filter _).card : ℝ) * (delta * ((m : ℝ) / (Q : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Q : ℝ) * (delta * ((m : ℝ) / (Q : ℝ))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Finset.card_range])
    have hA_le_Q : (A_mod.card : ℝ) ≤ (Q : ℝ) := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Finset.card_range])
    rw [div_le_iff₀ hm_pos_r]
    have hrew1 : (A_mod.card : ℝ) / (Q : ℝ) * (m : ℝ) = (A_mod.card : ℝ) * ((m : ℝ) / (Q : ℝ)) := by ring
    have hrew2 : (Q : ℝ) / (m : ℝ) * (m : ℝ) = (Q : ℝ) := div_mul_cancel₀ _ hm_pos_r.ne'
    have hrew3 : (Q : ℝ) * (delta * ((m : ℝ) / (Q : ℝ))) = delta * (m : ℝ) := by field_simp [hQ_pos_r.ne']
    linarith [show ((A_mod.card : ℝ) / (Q : ℝ) + (Q : ℝ) / (m : ℝ) + delta) * (m : ℝ) =
      (A_mod.card : ℝ) * ((m : ℝ) / (Q : ℝ)) + (Q : ℝ) + delta * (m : ℝ) by
        rw [add_mul, add_mul, hrew1, hrew2]]
  · intro hAemp
    have hlt_each : ∀ r ∈ Finset.range Q, ((Sr r).card : ℝ) < delta * ((m : ℝ) / (Q : ℝ)) := by
      intro r hr; by_contra hge; push_neg at hge
      exact hAemp ⟨r, Finset.mem_filter.mpr ⟨hr, hge⟩⟩
    have hsum_lt : ∑ r ∈ Finset.range Q, ((Sr r).card : ℝ) <
        ∑ _r ∈ Finset.range Q, (delta * ((m : ℝ) / (Q : ℝ))) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hQ.ne') hlt_each
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      show (Q : ℝ) * (delta * ((m : ℝ) / (Q : ℝ))) = delta * (m : ℝ) by field_simp [hQ_pos_r.ne']] at hsum_lt
    rw [hpart, Nat.cast_sum]; exact hsum_lt

-- Main 2-Coprime Pair Theorem combining Case 1 + Case 2
private lemma two_coprime_pair_exists {N m a b y z k : ℕ} {S T : Finset ℕ}
    (hm : 1 ≤ m) (hy : 3 ≤ y) (hz : 3 ≤ z) (hk : 1 ≤ k)
    (hS_sub : S ⊆ ap2 a m) (hT_sub : T ⊆ ap2 b m)
    (hSne : S.Nonempty) (hTne : T.Nonempty) (hST : m + 1 ≤ S.card + T.card)
    (hS_bd : ∀ s ∈ S, 1 ≤ s ∧ s ≤ 2 * N)
    (hT_bd : ∀ t ∈ T, 1 ≤ t ∧ t ≤ 2 * N)
    (hcond1a : (5 / Real.sqrt (y : ℝ)) * ((m : ℝ) / ((4 ^ y : ℕ) : ℝ)) > 8 * Real.log ((2 * N : ℕ) : ℝ) + 4)
    (hcond1b : (1 / 2 : ℝ) * (Real.exp (-7) / Real.log (y : ℝ)) >
        2 * (5 / Real.sqrt (y : ℝ)) + 2 * (((4 ^ y : ℕ) : ℝ) / (m : ℝ)))
    (hcond2a : 2 * Real.exp 1 * (Real.log (Real.log (z : ℝ)) + 6) ≤ (2 * k : ℝ))
    (hcond2b : Real.exp (-7) / Real.log (z : ℝ) - 2 * (1 / 2 : ℝ) ^ (2 * k) -
        ((z + 1 : ℝ) ^ (2 * k)) / (m : ℝ) -
        (2 * Real.log ((2 * N : ℕ) : ℝ) + 1) * (1 / (z : ℝ) + 1 / (m : ℝ)) >
        5 / Real.sqrt (y : ℝ)) :
    ∃ s ∈ S, ∃ t ∈ T, ∀ p : ℕ, Nat.Prime p → 3 ≤ p → ¬ (p ∣ s ∧ p ∣ t) := by
  classical
  by_contra hno
  push_neg at hno
  set Py := (Finset.Icc 3 y).filter Nat.Prime
  set Q := ∏ p ∈ Py, p
  have hQ_pos : 0 < Q := Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.pos)
  have hQ_pos_r : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hy_pos_r : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_le : Q ≤ 4 ^ y := by
    have hsub : Py ⊆ (Finset.Icc 1 y).filter Nat.Prime := fun p hp => by
      simp only [Py, Finset.mem_filter, Finset.mem_Icc] at hp ⊢; exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    calc Q ≤ ∏ p ∈ (Finset.Icc 1 y).filter Nat.Prime, p :=
          Finset.prod_le_prod_of_subset_of_one_le' hsub (fun p hp _ => (Finset.mem_filter.mp hp).2.one_le)
      _ ≤ 4 ^ y := primorial_le_four_pow y
  have hQ_le_r : (Q : ℝ) ≤ ((4 ^ y : ℕ) : ℝ) := by exact_mod_cast hQ_le
  have hcop2Q : Nat.Coprime 2 Q := by
    apply Nat.Coprime.prod_right; intro p hp
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    exact (Nat.coprime_primes Nat.prime_two (Finset.mem_filter.mp hp).2).mpr (by omega)
  set delta : ℝ := 5 / Real.sqrt (y : ℝ)
  have hdelta_pos : 0 < delta := by positivity
  let A_mod : Finset ℕ := (Finset.range Q).filter (fun r => delta * ((m : ℝ) / (Q : ℝ)) ≤ ((S.filter (fun s => s % Q = r)).card : ℝ))
  let B_mod : Finset ℕ := (Finset.range Q).filter (fun r => delta * ((m : ℝ) / (Q : ℝ)) ≤ ((T.filter (fun t => t % Q = r)).card : ℝ))
  have hS_heavy := card_div_m_le_heavy hm hQ_pos hcop2Q hdelta_pos hS_sub
  have hT_heavy := card_div_m_le_heavy hm hQ_pos hcop2Q hdelta_pos hT_sub
  dsimp only at hS_heavy hT_heavy
  by_cases hAne : A_mod.Nonempty
  · by_cases hBne : B_mod.Nonempty
    · -- Both A_mod and B_mod are nonempty: apply cross_intersecting_measure_le!
      let ePy : Fin Py.card ≃ Py := (Fintype.equivFinOfCardEq (Fintype.card_coe Py)).symm
      let ps : Fin Py.card → ℕ := fun i => (ePy i).val
      have hps_pr : ∀ i, Nat.Prime (ps i) := fun i => (Finset.mem_filter.mp (ePy i).property).2
      have hps_inj : Function.Injective ps := fun i j h => ePy.injective (Subtype.ext h)
      have hPy_card_pos : 1 ≤ Py.card :=
        Finset.one_le_card.mpr ⟨3, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl 3, hy⟩, by decide⟩⟩
      have hQ_eq_prod : Q = ∏ i : Fin Py.card, ps i := by
        unfold Q
        rw [← Finset.prod_coe_sort Py (fun p => p)]
        exact (Equiv.prod_comp ePy (fun x : Py => x.val)).symm
      let sig : ℕ → (Fin Py.card → Bool) := fun r i => decide (ps i ∣ r)
      have hcross_bool : ∀ u ∈ A_mod.image sig, ∀ v ∈ B_mod.image sig,
          ∃ i : Fin Py.card, u i = true ∧ v i = true := by
        intro u hu v hv
        rw [Finset.mem_image] at hu hv
        obtain ⟨r₁, hr₁, rfl⟩ := hu
        obtain ⟨r₂, hr₂, rfl⟩ := hv
        obtain ⟨p, hpPy, hpr1, hpr2⟩ := heavy_pair_shares_small_prime hm hy hS_sub hT_sub hS_bd hno hcond1a
          (Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1)
          (Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1)
          (Finset.mem_filter.mp hr₁).2 (Finset.mem_filter.mp hr₂).2
        let i := ePy.symm ⟨p, hpPy⟩
        exact ⟨i, by simp [sig, ps, i, hpr1], by simp [sig, ps, i, hpr2]⟩
      let qv : Fin Py.card → ℝ := fun i => 1 / (ps i : ℝ)
      have hqv : ∀ i, 0 ≤ qv i ∧ qv i ≤ 1 / 3 := by
        intro i
        have hp3 : 3 ≤ ps i := (Finset.mem_Icc.mp (Finset.mem_filter.mp (ePy i).property).1).1
        exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp3)⟩
      have hmeas_sum := cross_intersecting_measure_le Py.card hPy_card_pos qv hqv
        (A_mod.image sig) (B_mod.image sig) (hAne.image sig) (hBne.image sig) hcross_bool
      have hcard_le_meas : ∀ M_mod : Finset ℕ, M_mod ⊆ Finset.range Q →
          (M_mod.card : ℝ) / (Q : ℝ) ≤ boolMeas qv (M_mod.image sig) := by
        intro M_mod hMsub
        have hsub_fib : M_mod ⊆ (M_mod.image sig).biUnion (fun v =>
            (Finset.range (∏ i : Fin Py.card, ps i)).filter (fun x => ∀ i : Fin Py.card, decide (ps i ∣ x) = v i)) := by
          intro r hr
          exact Finset.mem_biUnion.mpr ⟨sig r, Finset.mem_image_of_mem sig hr,
            Finset.mem_filter.mpr ⟨by rw [← hQ_eq_prod]; exact hMsub hr, fun i => rfl⟩⟩
        have hcard_le : (M_mod.card : ℝ) ≤
            ∑ v ∈ M_mod.image sig,
              (((Finset.range (∏ i : Fin Py.card, ps i)).filter
                (fun x => ∀ i : Fin Py.card, decide (ps i ∣ x) = v i)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub_fib).trans Finset.card_biUnion_le
        have hsum_eq : ∑ v ∈ M_mod.image sig,
              (((Finset.range (∏ i : Fin Py.card, ps i)).filter
                (fun x => ∀ i : Fin Py.card, decide (ps i ∣ x) = v i)).card : ℝ) =
            (Q : ℝ) * boolMeas qv (M_mod.image sig) := by
          unfold boolMeas; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [card_fiber_prod_primes Py.card ps hps_pr hps_inj v, ← hQ_eq_prod]
        rw [div_le_iff₀ hQ_pos_r, mul_comm]; linarith
      have hA_meas := hcard_le_meas A_mod (Finset.filter_subset _ _)
      have hB_meas := hcard_le_meas B_mod (Finset.filter_subset _ _)
      have hprod_eq : ∏ i : Fin Py.card, (1 - qv i) = ∏ p ∈ Py, (1 - 1 / (p : ℝ)) := by
        rw [← Finset.prod_coe_sort Py (fun p => 1 - 1 / (p : ℝ))]
        exact Equiv.prod_comp ePy (fun x : Py => 1 - 1 / (x.val : ℝ))
      have hprod_lo : Real.exp (-7) / Real.log (y : ℝ) ≤ ∏ i : Fin Py.card, (1 - qv i) := by
        rw [hprod_eq]; exact prod_one_sub_inv_odd_primes_ge hy (Finset.Subset.refl Py)
      have hQm_le : (Q : ℝ) / (m : ℝ) ≤ ((4 ^ y : ℕ) : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right hQ_le_r hm_pos_r.le
      have hST_r : (1 : ℝ) < (S.card : ℝ) / (m : ℝ) + (T.card : ℝ) / (m : ℝ) := by
        rw [← add_div, one_lt_div hm_pos_r]
        exact_mod_cast (by omega : m < S.card + T.card)
      linarith [hS_heavy.1, hT_heavy.1]
    · exact case2_brun_contradiction hm hz hk hS_sub hTne (by omega) hT_bd
        (fun t ht s hs => let ⟨p, h1, h2, h3, h4⟩ := hno s hs t ht; ⟨p, h1, h2, h4, h3⟩)
        hcond2a hcond2b (hT_heavy.2 hBne)
  · exact case2_brun_contradiction hm hz hk hT_sub hSne hST hS_bd hno hcond2a hcond2b (hS_heavy.2 hAne)

-- ============================================================
-- SECTION 6: Asymptotic Parameter Calibration (C = 10^10)
-- ============================================================

private lemma tendsto_log_log_nat :
    Filter.Tendsto (fun n : ℕ => Real.log (Real.log ((n + 1 : ℕ) : ℝ))) Filter.atTop Filter.atTop := by
  have h1 : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n => by exact_mod_cast Nat.le_succ n) tendsto_natCast_atTop_atTop
  exact Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp h1)

private lemma eventually_L_bounds :
    let C : ℝ := (10 ^ 12 : ℝ)
    ∀ᶠ L : ℝ in Filter.atTop,
      100 ≤ L ∧
      C * L ^ 2 ≤ Real.exp L / 2 ∧
      Real.log (C * L ^ 2) ≤ (Real.exp (-7) / 100) * (10 ^ 4 : ℝ) * L ∧
      2 * Real.exp (-6 * L) ≤ Real.exp (-7) / (10 * L) ∧
      Real.log (2 * L) + 6 ≤ L / 2 ∧
      (3 * Real.exp L + 1) / (Real.exp (2 * L) / 2) ≤ Real.exp (-7) / (20 * L) := by
  intro C
  have h1 : ∀ᶠ L : ℝ in Filter.atTop, C * L ^ 2 ≤ Real.exp L / 2 := by
    have ht : Filter.Tendsto (fun L : ℝ => L ^ 2 * Real.exp (-L)) Filter.atTop (nhds 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * C) by positivity))
    filter_upwards [hev] with L hL
    have hmul := mul_le_mul_of_nonneg_left hL.le (Real.exp_pos L).le
    have hrew : Real.exp L * (L ^ 2 * Real.exp (-L)) = L ^ 2 := by
      rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [hrew] at hmul
    have hCpos : (0 : ℝ) < C := by positivity
    have := mul_le_mul_of_nonneg_left hmul hCpos.le
    have hrew2 : C * (Real.exp L * (1 / (2 * C))) = Real.exp L / 2 := by field_simp [hCpos.ne']
    linarith
  have h2 : ∀ᶠ L : ℝ in Filter.atTop,
      Real.log (C * L ^ 2) ≤ (Real.exp (-7) / 100) * (10 ^ 4 : ℝ) * L := by
    have ht : Filter.Tendsto (fun L : ℝ => Real.log L / L) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < Real.exp (-7) * 10 by positivity))
    filter_upwards [hev, Filter.eventually_ge_atTop (max 10 C)] with L hL hLge
    have hL10 : 10 ≤ L := (le_max_left _ _).trans hLge
    have hLC : C ≤ L := (le_max_right _ _).trans hLge
    have hlog_le : Real.log (C * L ^ 2) ≤ 3 * Real.log L := by
      have hle : C * L ^ 2 ≤ L ^ 3 := by nlinarith
      calc Real.log (C * L ^ 2) ≤ Real.log (L ^ 3) := Real.log_le_log (by positivity) hle
        _ = 3 * Real.log L := by rw [Real.log_pow]; ring
    have hdiv : Real.log L < 10 * (Real.exp (-7) * L) := by
      have h := (div_lt_iff₀ (by linarith : (0 : ℝ) < L)).mp hL
      linarith [show Real.exp (-7) * 10 * L = 10 * (Real.exp (-7) * L) by ring]
    have he7pos : 0 < Real.exp (-7) := Real.exp_pos _
    have h30 : 30 * (Real.exp (-7) * L) ≤ 100 * (Real.exp (-7) * L) := by nlinarith
    have h3log : 3 * Real.log L < 30 * (Real.exp (-7) * L) := by linarith
    have hrhs : (Real.exp (-7) / 100) * (10 ^ 4 : ℝ) * L = 100 * (Real.exp (-7) * L) := by ring
    exact (hlog_le.trans (h3log.le.trans h30)).trans_eq hrhs.symm
  have h3 : ∀ᶠ L : ℝ in Filter.atTop, 2 * Real.exp (-6 * L) ≤ Real.exp (-7) / (10 * L) := by
    have ht : Filter.Tendsto (fun L : ℝ => L * Real.exp (-L)) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < Real.exp (-7) / 20 by positivity))
    filter_upwards [hev, Filter.eventually_ge_atTop (1 : ℝ)] with L hL hL1
    have hle : Real.exp (-6 * L) ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
    have h1' : 20 * (L * Real.exp (-6 * L)) ≤ 20 * (L * Real.exp (-L)) := by nlinarith
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 10 * L)]
    linarith
  have h4 : ∀ᶠ L : ℝ in Filter.atTop, Real.log (2 * L) + 6 ≤ L / 2 := by
    have ht : Filter.Tendsto (fun L : ℝ => Real.log L / L) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num))
    filter_upwards [hev, Filter.eventually_ge_atTop (100 : ℝ)] with L hL hL100
    have hdiv := (div_lt_iff₀ (by linarith : (0 : ℝ) < L)).mp hL
    have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith
  have h5 : ∀ᶠ L : ℝ in Filter.atTop,
      (3 * Real.exp L + 1) / (Real.exp (2 * L) / 2) ≤ Real.exp (-7) / (20 * L) := by
    have ht : Filter.Tendsto (fun L : ℝ => L * Real.exp (-L)) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < Real.exp (-7) / 200 by positivity))
    filter_upwards [hev, Filter.eventually_ge_atTop (10 : ℝ)] with L hL hL10
    have heL_ge : (1 : ℝ) ≤ Real.exp L := Real.one_le_exp (by linarith)
    have hnum : 3 * Real.exp L + 1 ≤ 4 * Real.exp L := by linarith
    have hden : Real.exp (2 * L) = Real.exp L * Real.exp L := by rw [← Real.exp_add]; ring_nf
    have hfrac : (3 * Real.exp L + 1) / (Real.exp (2 * L) / 2) ≤ 8 * Real.exp (-L) := by
      rw [hden, Real.exp_neg]
      have heLpos : 0 < Real.exp L := Real.exp_pos L
      rw [div_le_iff₀ (by positivity)]
      have : 8 * (Real.exp L)⁻¹ * (Real.exp L * Real.exp L / 2) = 4 * Real.exp L := by
        field_simp [heLpos.ne']; ring
      linarith
    have hbound : 8 * Real.exp (-L) ≤ Real.exp (-7) / (20 * L) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 20 * L)]
      have hnn : 0 ≤ L * Real.exp (-L) := by positivity
      linarith
    exact hfrac.trans hbound
  filter_upwards [Filter.eventually_ge_atTop (100 : ℝ), h1, h2, h3, h4, h5] with L ha hb hc hd he hf
  exact ⟨ha, hb, hc, hd, he, hf⟩

private lemma verify_cond1 {N m y : ℕ} {L : ℝ}
    (hN : 17 ≤ N) (hL100 : 100 ≤ L) (hexpL : Real.exp L = Real.log (N : ℝ))
    (hlogC : Real.log ((10 ^ 12 : ℝ) * L ^ 2) ≤ (Real.exp (-7) / 100) * (10 ^ 4 : ℝ) * L)
    (hy_ge : ((10 ^ 12 : ℝ) / 9) * L ^ 2 ≤ (y : ℝ))
    (hy_le : (y : ℝ) ≤ ((10 ^ 12 : ℝ) / 8) * L ^ 2)
    (hy3 : 3 ≤ y)
    (hm_ge : Real.exp ((10 ^ 12 : ℝ) * L ^ 2) / 32 ≤ (m : ℝ)) :
    (5 / Real.sqrt (y : ℝ)) * ((m : ℝ) / ((4 ^ y : ℕ) : ℝ)) > 8 * Real.log ((2 * N : ℕ) : ℝ) + 4 ∧
    (1 / 2 : ℝ) * (Real.exp (-7) / Real.log (y : ℝ)) >
      2 * (5 / Real.sqrt (y : ℝ)) + 2 * (((4 ^ y : ℕ) : ℝ) / (m : ℝ)) := by
  set C : ℝ := (10 ^ 12 : ℝ)
  set E : ℝ := Real.exp (C * L ^ 2)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h4y_le : ((4 ^ y : ℕ) : ℝ) ≤ Real.exp ((C / 4) * L ^ 2) := by
    have hlog4 : Real.log 4 ≤ 2 := by
      have h1 : (4 : ℝ) ≤ Real.exp 2 := by
        have h2 := Real.add_one_le_exp (1 : ℝ)
        have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h1
        _ = 2 := Real.log_exp 2
    have h1 : ((4 ^ y : ℕ) : ℝ) = Real.exp ((y : ℝ) * Real.log 4) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
    rw [h1]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)])
  have h4y_div_m : ((4 ^ y : ℕ) : ℝ) / (m : ℝ) ≤ 32 * Real.exp (-(3 / 4 : ℝ) * C * L ^ 2) := by
    have h1 : ((4 ^ y : ℕ) : ℝ) / (m : ℝ) ≤ Real.exp ((C / 4) * L ^ 2) / (E / 32) :=
      div_le_div₀ (Real.exp_pos _).le h4y_le (by positivity) hm_ge
    have h2 : Real.exp ((C / 4) * L ^ 2) / (E / 32) = 32 * Real.exp (-(3 / 4 : ℝ) * C * L ^ 2) := by
      dsimp only [E]
      rw [div_div_eq_mul_div, mul_comm _ 32, mul_div_assoc, ← Real.exp_sub]; congr 2; ring
    linarith
  have hsqrty_ge : (10 ^ 6 / 3 : ℝ) * L ≤ Real.sqrt (y : ℝ) := by
    have h1 : ((10 ^ 6 / 3 : ℝ) * L) ^ 2 ≤ (y : ℝ) := by
      have hC : C / 9 = (10 ^ 6 / 3 : ℝ) ^ 2 := by norm_num [C]
      nlinarith
    calc (10 ^ 6 / 3 : ℝ) * L = Real.sqrt (((10 ^ 6 / 3 : ℝ) * L) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (y : ℝ) := Real.sqrt_le_sqrt h1
  have hsqrty_le : Real.sqrt (y : ℝ) ≤ (10 ^ 6 : ℝ) * L := by
    have h1 : (y : ℝ) ≤ ((10 ^ 6 : ℝ) * L) ^ 2 := by
      have hC : C / 8 ≤ (10 ^ 6 : ℝ) ^ 2 := by norm_num [C]
      nlinarith
    calc Real.sqrt (y : ℝ) ≤ Real.sqrt (((10 ^ 6 : ℝ) * L) ^ 2) := Real.sqrt_le_sqrt h1
      _ = (10 ^ 6 : ℝ) * L := Real.sqrt_sq (by positivity)
  have hdelta_le : 5 / Real.sqrt (y : ℝ) ≤ (15 / 10 ^ 6 : ℝ) / L := by
    calc 5 / Real.sqrt (y : ℝ) ≤ 5 / ((10 ^ 6 / 3 : ℝ) * L) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrty_ge
      _ = (15 / 10 ^ 6 : ℝ) / L := by ring
  have hdelta_ge : 5 / ((10 ^ 6 : ℝ) * L) ≤ 5 / Real.sqrt (y : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))) hsqrty_le
  have hlog2N : Real.log ((2 * N : ℕ) : ℝ) ≤ 2 * Real.exp L := by
    rw [Nat.cast_mul, Real.log_mul (by norm_num) hN_pos.ne', Nat.cast_ofNat, ← hexpL]
    have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have heL : (100 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    linarith
  constructor
  · have hm_div_4y : Real.exp ((3 / 4 : ℝ) * C * L ^ 2) / 32 ≤ (m : ℝ) / ((4 ^ y : ℕ) : ℝ) := by
      have hpos4y : (0 : ℝ) < ((4 ^ y : ℕ) : ℝ) := by positivity
      have h1 : (E / 32) / Real.exp ((C / 4) * L ^ 2) ≤ (m : ℝ) / ((4 ^ y : ℕ) : ℝ) :=
        div_le_div₀ (by positivity) hm_ge hpos4y h4y_le
      have h2 : (E / 32) / Real.exp ((C / 4) * L ^ 2) = Real.exp ((3 / 4 : ℝ) * C * L ^ 2) / 32 := by
        dsimp only [E]; rw [div_right_comm, ← Real.exp_sub]; congr 2; ring
      linarith
    have hprod_ge : (5 / ((10 ^ 6 : ℝ) * L)) * (Real.exp ((3 / 4 : ℝ) * C * L ^ 2) / 32) ≤
        (5 / Real.sqrt (y : ℝ)) * ((m : ℝ) / ((4 ^ y : ℕ) : ℝ)) :=
      mul_le_mul hdelta_ge hm_div_4y (by positivity) (by positivity)
    have hexp_huge : (10 ^ 8 : ℝ) * L * (8 * (2 * Real.exp L) + 4) < Real.exp ((3 / 4 : ℝ) * C * L ^ 2) := by
      have h1 : (10 ^ 8 : ℝ) * L * (16 * Real.exp L + 4) ≤ Real.exp (3 * L) := by
        have heL : (100 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
        have hL_le : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
        have h108 : (20 * 10 ^ 8 : ℝ) ≤ Real.exp L := by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h3 : (2 : ℝ) ^ 35 ≤ (Real.exp 1) ^ 35 := pow_le_pow_left₀ (by norm_num) h2e 35
          have h4 : (Real.exp 1) ^ 35 = Real.exp 35 := by rw [← Real.exp_nat_mul]; norm_num
          have h5 : Real.exp 35 ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
          norm_num at h3; linarith
        have h3L : Real.exp (3 * L) = Real.exp L * Real.exp L * Real.exp L := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        rw [h3L]; nlinarith [Real.exp_pos L]
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_exp] at h2
      have harg : Real.log ((10 ^ 8 : ℝ) * L * (16 * Real.exp L + 4)) < (3 / 4 : ℝ) * C * L ^ 2 := by
        have h3L : 3 * L < (3 / 4 : ℝ) * C * L ^ 2 := by
          have hC1 : (1 : ℝ) ≤ (3 / 4 : ℝ) * C := by norm_num [C]
          have h1' : 3 * L < L ^ 2 := by nlinarith
          have h2' : L ^ 2 ≤ (3 / 4 : ℝ) * C * L ^ 2 := le_mul_of_one_le_left (sq_nonneg L) hC1
          linarith
        exact h2.trans_lt h3L
      calc (10 ^ 8 : ℝ) * L * (8 * (2 * Real.exp L) + 4)
          = Real.exp (Real.log ((10 ^ 8 : ℝ) * L * (16 * Real.exp L + 4))) := by
            rw [Real.exp_log (by positivity)]; ring_nf
        _ < Real.exp ((3 / 4 : ℝ) * C * L ^ 2) := Real.exp_lt_exp.mpr harg
    have hfac_lt : 8 * Real.log ((2 * N : ℕ) : ℝ) + 4 <
        (5 / ((10 ^ 6 : ℝ) * L)) * (Real.exp ((3 / 4 : ℝ) * C * L ^ 2) / 32) := by
      have hpos : (0 : ℝ) < (10 ^ 6 : ℝ) * L * 32 := by positivity
      rw [show (5 / ((10 ^ 6 : ℝ) * L)) * (Real.exp ((3 / 4 : ℝ) * C * L ^ 2) / 32) =
        5 * Real.exp ((3 / 4 : ℝ) * C * L ^ 2) / ((10 ^ 6 : ℝ) * L * 32) by ring, lt_div_iff₀ hpos]
      have h8le : 8 * Real.log ((2 * N : ℕ) : ℝ) + 4 ≤ 8 * (2 * Real.exp L) + 4 := by linarith
      have hmul1 : (8 * Real.log ((2 * N : ℕ) : ℝ) + 4) * ((10 ^ 6 : ℝ) * L * 32) ≤
          (8 * (2 * Real.exp L) + 4) * ((10 ^ 6 : ℝ) * L * 32) :=
        mul_le_mul_of_nonneg_right h8le hpos.le
      have hmul2 : (8 * (2 * Real.exp L) + 4) * ((10 ^ 6 : ℝ) * L * 32) <
          5 * ((10 ^ 8 : ℝ) * L * (8 * (2 * Real.exp L) + 4)) := by
        have hpos2 : (0 : ℝ) < L * (8 * (2 * Real.exp L) + 4) := by positivity
        nlinarith
      linarith
    linarith
  · have hlogy_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
    have hlogy_le : Real.log (y : ℝ) ≤ Real.log (C * L ^ 2) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by dsimp only [C] at hy_le ⊢; nlinarith)
    have hlhs : (1 / 2 : ℝ) * (Real.exp (-7) / Real.log (C * L ^ 2)) ≤
        (1 / 2 : ℝ) * (Real.exp (-7) / Real.log (y : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.exp_pos _).le hlogy_pos hlogy_le) (by norm_num)
    have hlhs_ge : (50 / 10 ^ 4 : ℝ) / L ≤ (1 / 2 : ℝ) * (Real.exp (-7) / Real.log (C * L ^ 2)) := by
      have hlogC_pos : 0 < Real.log (C * L ^ 2) := lt_of_lt_of_le hlogy_pos hlogy_le
      rw [show (1 / 2 : ℝ) * (Real.exp (-7) / Real.log (C * L ^ 2)) =
        Real.exp (-7) / (2 * Real.log (C * L ^ 2)) by ring,
        div_le_div_iff₀ (by linarith) (by positivity)]
      dsimp only [C] at hlogC ⊢; linarith
    have h4y_tiny : 2 * (((4 ^ y : ℕ) : ℝ) / (m : ℝ)) ≤ (1 / 10 ^ 4 : ℝ) / L := by
      have h1 : 64 * Real.exp (-(3 / 4 : ℝ) * C * L ^ 2) ≤ (1 / 10 ^ 4 : ℝ) / L := by
        rw [le_div_iff₀ (by linarith : (0 : ℝ) < L)]
        have h2 : (64 * 10 ^ 4 : ℝ) * L ≤ Real.exp ((3 / 4 : ℝ) * C * L ^ 2) := by
          have := Real.add_one_le_exp ((3 / 4 : ℝ) * C * L ^ 2); dsimp only [C] at this ⊢; nlinarith
        have h3 : Real.exp (-(3 / 4 : ℝ) * C * L ^ 2) * Real.exp ((3 / 4 : ℝ) * C * L ^ 2) = 1 := by
          rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos (-(3 / 4 : ℝ) * C * L ^ 2)]
      linarith
    have hgap : (30 / 10 ^ 6 : ℝ) / L + (1 / 10 ^ 4 : ℝ) / L < (50 / 10 ^ 4 : ℝ) / L := by
      rw [← add_div]; exact div_lt_div_of_pos_right (by norm_num) (by linarith)
    have h2d : 2 * (5 / Real.sqrt (y : ℝ)) ≤ (30 / 10 ^ 6 : ℝ) / L := by
      linarith [show 2 * ((15 / 10 ^ 6 : ℝ) / L) = (30 / 10 ^ 6 : ℝ) / L by ring]
    linarith

private lemma verify_cond2 {N m y z k : ℕ} {L : ℝ}
    (hN : 17 ≤ N) (hL100 : 100 ≤ L) (hexpL : Real.exp L = Real.log (N : ℝ))
    (htailL : 2 * Real.exp (-6 * L) ≤ Real.exp (-7) / (10 * L))
    (hbrunL : Real.log (2 * L) + 6 ≤ L / 2)
    (hlargeL : (3 * Real.exp L + 1) / (Real.exp (2 * L) / 2) ≤ Real.exp (-7) / (20 * L))
    (hy_ge : ((10 ^ 12 : ℝ) / 9) * L ^ 2 ≤ (y : ℝ))
    (hz_ge : (Real.log (N : ℝ)) ^ 2 / 2 ≤ (z : ℝ))
    (hz_le : (z : ℝ) ≤ (Real.log (N : ℝ)) ^ 2)
    (hz3 : 3 ≤ z)
    (hk_ge : 5 * L ≤ (k : ℝ)) (hk_le : (k : ℝ) ≤ 5 * L + 1)
    (hm_ge : Real.exp ((10 ^ 12 : ℝ) * L ^ 2) / 32 ≤ (m : ℝ)) :
    2 * Real.exp 1 * (Real.log (Real.log (z : ℝ)) + 6) ≤ (2 * k : ℝ) ∧
    Real.exp (-7) / Real.log (z : ℝ) - 2 * (1 / 2 : ℝ) ^ (2 * k) -
      ((z + 1 : ℝ) ^ (2 * k)) / (m : ℝ) -
      (2 * Real.log ((2 * N : ℕ) : ℝ) + 1) * (1 / (z : ℝ) + 1 / (m : ℝ)) >
      5 / Real.sqrt (y : ℝ) := by
  set C : ℝ := (10 ^ 12 : ℝ)
  set E : ℝ := Real.exp (C * L ^ 2)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hlogz_le : Real.log (z : ℝ) ≤ 2 * L := by
    have h1 : Real.log (z : ℝ) ≤ Real.log ((Real.log (N : ℝ)) ^ 2) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) hz_le
    rw [Real.log_pow] at h1
    have h2 : Real.log (Real.log (N : ℝ)) = L := by rw [← hexpL, Real.log_exp]
    rw [h2] at h1; simpa using h1
  constructor
  · have hllz_le : Real.log (Real.log (z : ℝ)) ≤ Real.log (2 * L) := Real.log_le_log hlogz_pos hlogz_le
    have he3 : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
    have hsum : Real.log (Real.log (z : ℝ)) + 6 ≤ L / 2 := by linarith
    have h1 : 2 * Real.exp 1 * (Real.log (Real.log (z : ℝ)) + 6) ≤ 2 * Real.exp 1 * (L / 2) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have h2 : 2 * Real.exp 1 * (L / 2) ≤ 3 * L := by nlinarith
    linarith
  · have hexp7_ge : (1 / 2200 : ℝ) ≤ Real.exp (-7) := by
      have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have he7 : Real.exp 7 < 2200 := by
        rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        calc (Real.exp 1) ^ 7 < (3 : ℝ) ^ 7 := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num)
          _ < 2200 := by norm_num
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos 7) he7.le
    have hsqrty_ge : (10 ^ 6 / 3 : ℝ) * L ≤ Real.sqrt (y : ℝ) := by
      have h1 : ((10 ^ 6 / 3 : ℝ) * L) ^ 2 ≤ (y : ℝ) := by
        have hC : C / 9 = (10 ^ 6 / 3 : ℝ) ^ 2 := by norm_num [C]
        nlinarith
      calc (10 ^ 6 / 3 : ℝ) * L = Real.sqrt (((10 ^ 6 / 3 : ℝ) * L) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (y : ℝ) := Real.sqrt_le_sqrt h1
    have hdelta_le : 5 / Real.sqrt (y : ℝ) ≤ (15 / 10 ^ 6 : ℝ) / L := by
      calc 5 / Real.sqrt (y : ℝ) ≤ 5 / ((10 ^ 6 / 3 : ℝ) * L) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrty_ge
        _ = (15 / 10 ^ 6 : ℝ) / L := by ring
    have hmain_ge : Real.exp (-7) / (2 * L) ≤ Real.exp (-7) / Real.log (z : ℝ) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le hlogz_pos hlogz_le
    have htail_le : 2 * (1 / 2 : ℝ) ^ (2 * k) ≤ Real.exp (-7) / (10 * L) := by
      have hlog2 : (3 / 5 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have hpow_le : (1 / 2 : ℝ) ^ (2 * k) ≤ Real.exp (-6 * L) := by
        rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          ← Real.exp_neg]
        apply Real.exp_le_exp.mpr
        have h2k_r : 10 * L ≤ ((2 * k : ℕ) : ℝ) := by push_cast; linarith
        nlinarith
      linarith
    have hdiv_err : ((z + 1 : ℝ) ^ (2 * k)) / (m : ℝ) ≤ Real.exp (-7) / (20 * L) := by
      have hz1_le : (z + 1 : ℝ) ≤ 2 * Real.exp (2 * L) := by
        have h1 : (Real.log (N : ℝ)) ^ 2 = Real.exp (2 * L) := by
          rw [← hexpL, sq, ← Real.exp_add]; ring_nf
        have he2L : (1 : ℝ) ≤ Real.exp (2 * L) := Real.one_le_exp (by linarith)
        linarith
      have hpow_le : (z + 1 : ℝ) ^ (2 * k) ≤ Real.exp (((2 * k : ℕ) : ℝ) * (2 * L + 1)) := by
        have h2e : 2 * Real.exp (2 * L) ≤ Real.exp (2 * L + 1) := by
          rw [Real.exp_add]
          have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          nlinarith [Real.exp_pos (2 * L)]
        calc (z + 1 : ℝ) ^ (2 * k) ≤ (Real.exp (2 * L + 1)) ^ (2 * k) :=
              pow_le_pow_left₀ (by positivity) (hz1_le.trans h2e) (2 * k)
          _ = Real.exp (((2 * k : ℕ) : ℝ) * (2 * L + 1)) := (Real.exp_nat_mul _ _).symm
      have harg_le : ((2 * k : ℕ) : ℝ) * (2 * L + 1) ≤ (C / 2) * L ^ 2 := by
        have h2k_ub : ((2 * k : ℕ) : ℝ) ≤ 10 * L + 2 := by push_cast; linarith
        have h1' : ((2 * k : ℕ) : ℝ) * (2 * L + 1) ≤ 30 * L ^ 2 := by nlinarith
        have h2' : (30 : ℝ) ≤ C / 2 := by norm_num [C]
        exact h1'.trans (mul_le_mul_of_nonneg_right h2' (sq_nonneg L))
      have hnum_le : (z + 1 : ℝ) ^ (2 * k) ≤ Real.exp ((C / 2) * L ^ 2) :=
        hpow_le.trans (Real.exp_le_exp.mpr harg_le)
      have hfrac_le : ((z + 1 : ℝ) ^ (2 * k)) / (m : ℝ) ≤ 32 * Real.exp (-(C / 2) * L ^ 2) := by
        have h1 := div_le_div₀ (Real.exp_pos _).le hnum_le (by positivity) hm_ge
        have h2 : Real.exp ((C / 2) * L ^ 2) / (E / 32) = 32 * Real.exp (-(C / 2) * L ^ 2) := by
          dsimp only [E]
          rw [div_div_eq_mul_div, mul_comm _ 32, mul_div_assoc, ← Real.exp_sub]; congr 2; ring
        linarith
      have hsmall : 32 * Real.exp (-(C / 2) * L ^ 2) ≤ Real.exp (-7) / (20 * L) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 20 * L)]
        have h1 : (640 * 2200 : ℝ) * L ≤ Real.exp ((C / 2) * L ^ 2) := by
          have hex : (C / 2) * L ^ 2 + 1 ≤ Real.exp ((C / 2) * L ^ 2) := Real.add_one_le_exp _
          have hCbig : (640 * 2200 : ℝ) ≤ (C / 2) * L := by
            have hC1 : (640 * 2200 : ℝ) ≤ C / 2 := by norm_num [C]
            have hL1 : (1 : ℝ) ≤ L := by linarith
            calc (640 * 2200 : ℝ) ≤ C / 2 := hC1
              _ = (C / 2) * 1 := (mul_one _).symm
              _ ≤ (C / 2) * L := mul_le_mul_of_nonneg_left hL1 (by positivity)
          have hmul : (640 * 2200 : ℝ) * L ≤ (C / 2) * L ^ 2 := by
            calc (640 * 2200 : ℝ) * L ≤ ((C / 2) * L) * L := mul_le_mul_of_nonneg_right hCbig (by linarith)
              _ = (C / 2) * L ^ 2 := by ring
          linarith
        have h2 : Real.exp (-(C / 2) * L ^ 2) * Real.exp ((C / 2) * L ^ 2) = 1 := by
          rw [← Real.exp_add]; simp
        have h3 : 640 * L * Real.exp (-(C / 2) * L ^ 2) ≤ 1 / 2200 := by
          have hpos_e : 0 < Real.exp (-(C / 2) * L ^ 2) := Real.exp_pos _
          have hm1 := mul_le_mul_of_nonneg_left h1 hpos_e.le
          rw [h2] at hm1
          linarith
        linarith
      exact hfrac_le.trans hsmall
    have hlarge_err : (2 * Real.log ((2 * N : ℕ) : ℝ) + 1) * (1 / (z : ℝ) + 1 / (m : ℝ)) ≤
        Real.exp (-7) / (10 * L) := by
      have h1 : 2 * Real.log ((2 * N : ℕ) : ℝ) + 1 ≤ 3 * Real.exp L + 1 := by
        have heL : (100 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
        have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
        have : Real.log ((2 * N : ℕ) : ℝ) = Real.log 2 + Real.exp L := by
          rw [Nat.cast_mul, Real.log_mul (by norm_num) hN_pos.ne', Nat.cast_ofNat, hexpL]
        linarith
      have hz_ge' : Real.exp (2 * L) / 2 ≤ (z : ℝ) := by
        have hsq : (Real.log (N : ℝ)) ^ 2 = Real.exp (2 * L) := by
          rw [← hexpL, sq, ← Real.exp_add]; ring_nf
        linarith
      have hm_ge' : Real.exp (2 * L) / 2 ≤ (m : ℝ) := by
        have h1' : 32 * Real.exp (2 * L) ≤ E := by
          dsimp only [E]
          have h2' : Real.log 32 + 2 * L ≤ C * L ^ 2 := by
            have hlog32 : Real.log 32 ≤ 32 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 32)]
            have h3L : 32 + 2 * L ≤ 3 * L ^ 2 := by nlinarith
            have hC3 : (3 : ℝ) ≤ C := by norm_num [C]
            exact (by linarith : Real.log 32 + 2 * L ≤ 32 + 2 * L).trans
              (h3L.trans (mul_le_mul_of_nonneg_right hC3 (sq_nonneg L)))
          calc 32 * Real.exp (2 * L) = Real.exp (Real.log 32 + 2 * L) := by
                rw [Real.exp_add, Real.exp_log (by norm_num)]
            _ ≤ Real.exp (C * L ^ 2) := Real.exp_le_exp.mpr h2'
        linarith
      have hinv_z : 1 / (z : ℝ) ≤ 1 / (Real.exp (2 * L) / 2) :=
        one_div_le_one_div_of_le (by positivity) hz_ge'
      have hinv_m : 1 / (m : ℝ) ≤ 1 / (Real.exp (2 * L) / 2) :=
        one_div_le_one_div_of_le (by positivity) hm_ge'
      have hinv_sum : 1 / (z : ℝ) + 1 / (m : ℝ) ≤ 2 / (Real.exp (2 * L) / 2) := by
        linarith [show 1 / (Real.exp (2 * L) / 2) + 1 / (Real.exp (2 * L) / 2) = 2 / (Real.exp (2 * L) / 2) by ring]
      have hprod : (2 * Real.log ((2 * N : ℕ) : ℝ) + 1) * (1 / (z : ℝ) + 1 / (m : ℝ)) ≤
          (3 * Real.exp L + 1) * (2 / (Real.exp (2 * L) / 2)) :=
        mul_le_mul h1 hinv_sum (by positivity) (by positivity)
      have hrew : (3 * Real.exp L + 1) * (2 / (Real.exp (2 * L) / 2)) =
          2 * ((3 * Real.exp L + 1) / (Real.exp (2 * L) / 2)) := by ring
      linarith [show 2 * (Real.exp (-7) / (20 * L)) = Real.exp (-7) / (10 * L) by ring]
    have hnet : Real.exp (-7) / (4 * L) > (15 / 10 ^ 6 : ℝ) / L := by
      have h1 : (1 / 8800 : ℝ) / L ≤ Real.exp (-7) / (4 * L) := by
        rw [show Real.exp (-7) / (4 * L) = (Real.exp (-7) / 4) / L by ring]
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      have h2 : (15 / 10 ^ 6 : ℝ) / L < (1 / 8800 : ℝ) / L :=
        div_lt_div_of_pos_right (by norm_num) (by linarith)
      linarith
    linarith [show Real.exp (-7) / (2 * L) - Real.exp (-7) / (10 * L) - Real.exp (-7) / (20 * L) -
      Real.exp (-7) / (10 * L) = Real.exp (-7) / (4 * L) by ring]

private lemma exists_asymptotic_threshold :
    let C : ℝ := (10 ^ 12 : ℝ)
    ∃ n₀ : ℕ, 16 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      let N : ℕ := n + 1
      let L : ℝ := Real.log (Real.log (N : ℝ))
      let E : ℝ := Real.exp (C * L ^ 2)
      ∃ M₀ m₀ y z k : ℕ,
        (M₀ : ℝ) ≤ E ∧
        N % 2 = M₀ % 2 ∧
        0 < m₀ ∧ 4 * m₀ ≤ M₀ / 2 ∧ M₀ + 2 * m₀ ≤ N ∧
        3 ≤ y ∧ 3 ≤ z ∧ 1 ≤ k ∧
        ∀ m : ℕ, m₀ ≤ m →
          (5 / Real.sqrt (y : ℝ)) * ((m : ℝ) / ((4 ^ y : ℕ) : ℝ)) > 8 * Real.log ((2 * N : ℕ) : ℝ) + 4 ∧
          (1 / 2 : ℝ) * (Real.exp (-7) / Real.log (y : ℝ)) >
            2 * (5 / Real.sqrt (y : ℝ)) + 2 * (((4 ^ y : ℕ) : ℝ) / (m : ℝ)) ∧
          2 * Real.exp 1 * (Real.log (Real.log (z : ℝ)) + 6) ≤ (2 * k : ℝ) ∧
          Real.exp (-7) / Real.log (z : ℝ) - 2 * (1 / 2 : ℝ) ^ (2 * k) -
            ((z + 1 : ℝ) ^ (2 * k)) / (m : ℝ) -
            (2 * Real.log ((2 * N : ℕ) : ℝ) + 1) * (1 / (z : ℝ) + 1 / (m : ℝ)) >
            5 / Real.sqrt (y : ℝ) := by
  intro C
  have hn_all := tendsto_log_log_nat.eventually eventually_L_bounds
  rw [Filter.eventually_atTop] at hn_all
  obtain ⟨n₁, hn₁⟩ := hn_all
  refine ⟨max 16 n₁, le_max_left _ _, fun n hn => ?_⟩
  obtain ⟨hL100, hCL2, hlogC, htailL, hbrunL, hlargeL⟩ := hn₁ n ((le_max_right 16 n₁).trans hn)
  intro N L E
  have hN_ge : 17 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hexpL : Real.exp L = Real.log (N : ℝ) := Real.exp_log hlogN_pos
  let M_raw : ℕ := ⌊E⌋₊
  let M₀ : ℕ := if M_raw % 2 = N % 2 then M_raw else M_raw - 1
  let m₀ : ℕ := M₀ / 16
  let y : ℕ := ⌊(C / 8) * L ^ 2⌋₊
  let z : ℕ := ⌊(Real.log (N : ℝ)) ^ 2⌋₊
  let k : ℕ := ⌈5 * L⌉₊
  have hE_ge : (10 ^ 6 : ℝ) ≤ E := by
    have h1 : (10 ^ 6 : ℝ) ≤ C * L ^ 2 := by dsimp only [C]; nlinarith
    have h2 := Real.add_one_le_exp (C * L ^ 2); linarith
  have hE_le_N4 : E ≤ (N : ℝ) / 4 := by
    have h1 : Real.exp (Real.exp L / 2) ≤ (N : ℝ) / 4 := by
      have hlogN_ge : (100 : ℝ) ≤ Real.log (N : ℝ) := by rw [← hexpL]; linarith [Real.add_one_le_exp L]
      have h4le : (4 : ℝ) ≤ Real.exp (Real.log (N : ℝ) / 2) := by
        have := Real.add_one_le_exp (Real.log (N : ℝ) / 2); linarith
      have hmul : Real.exp (Real.log (N : ℝ) / 2) * Real.exp (Real.log (N : ℝ) / 2) = (N : ℝ) := by
        rw [← Real.exp_add, show Real.log (N : ℝ) / 2 + Real.log (N : ℝ) / 2 = Real.log (N : ℝ) by ring,
          Real.exp_log hN_pos]
      rw [hexpL]; nlinarith [Real.exp_pos (Real.log (N : ℝ) / 2)]
    exact (Real.exp_le_exp.mpr hCL2).trans h1
  have hMraw_le : (M_raw : ℝ) ≤ E := Nat.floor_le (Real.exp_pos _).le
  have hMraw_gt : E - 1 < (M_raw : ℝ) := by linarith [Nat.lt_floor_add_one E]
  have hMraw1 : 1 ≤ M_raw := by
    have : (1 : ℝ) < (M_raw : ℝ) := by linarith
    exact_mod_cast this.le
  have hM0_le : (M₀ : ℝ) ≤ E := by
    dsimp only [M₀]; split_ifs
    · exact hMraw_le
    · exact (by exact_mod_cast Nat.sub_le M_raw 1 : ((M_raw - 1 : ℕ) : ℝ) ≤ (M_raw : ℝ)).trans hMraw_le
  have hM0_ge_r : E - 2 ≤ (M₀ : ℝ) := by
    dsimp only [M₀]; split_ifs
    · linarith
    · rw [Nat.cast_sub hMraw1, Nat.cast_one]; linarith
  have hM0_ge : 10 ^ 5 ≤ M₀ := by
    have : ((10 ^ 5 : ℕ) : ℝ) ≤ (M₀ : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hM0_par : N % 2 = M₀ % 2 := by dsimp only [M₀]; split_ifs with h <;> omega
  have hm0_pos : 0 < m₀ := by dsimp only [m₀]; omega
  have hm0_4 : 4 * m₀ ≤ M₀ / 2 := by dsimp only [m₀]; omega
  have hM0_N : M₀ + 2 * m₀ ≤ N := by
    have h1 : (M₀ : ℝ) + 2 * (m₀ : ℝ) ≤ (N : ℝ) := by
      have hmle : (m₀ : ℝ) ≤ (M₀ : ℝ) / 16 := by
        dsimp only [m₀]; rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self M₀ 16
      linarith
    exact_mod_cast h1
  have hy_ge_r : (C / 9) * L ^ 2 ≤ (y : ℝ) := by
    have h1 : (C / 8) * L ^ 2 < (y : ℝ) + 1 := Nat.lt_floor_add_one ((C / 8) * L ^ 2)
    have h2 : (1 : ℝ) ≤ (C / 72) * L ^ 2 := by dsimp only [C]; nlinarith
    linarith
  have hy_le_r : (y : ℝ) ≤ (C / 8) * L ^ 2 := Nat.floor_le (by positivity)
  have hy3 : 3 ≤ y := by
    have : (3 : ℝ) ≤ (y : ℝ) := by dsimp only [C] at hy_ge_r; nlinarith
    exact_mod_cast this
  have hlogN_ge : (100 : ℝ) ≤ Real.log (N : ℝ) := by rw [← hexpL]; linarith [Real.add_one_le_exp L]
  have hz_ge_r : (Real.log (N : ℝ)) ^ 2 / 2 ≤ (z : ℝ) := by
    have h1 : (Real.log (N : ℝ)) ^ 2 < (z : ℝ) + 1 := Nat.lt_floor_add_one ((Real.log (N : ℝ)) ^ 2)
    nlinarith
  have hz_le_r : (z : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := Nat.floor_le (by positivity)
  have hz3 : 3 ≤ z := by
    have : (3 : ℝ) ≤ (z : ℝ) := by nlinarith
    exact_mod_cast this
  have hk_ge_r : 5 * L ≤ (k : ℝ) := Nat.le_ceil (5 * L)
  have hk_le_r : (k : ℝ) ≤ 5 * L + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨M₀, m₀, y, z, k, hM0_le, hM0_par, hm0_pos, hm0_4, hM0_N, hy3, hz3, hk1, fun m hm => ?_⟩
  have hm_ge_E : E / 32 ≤ (m : ℝ) := by
    have h1 : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h2 : (M₀ : ℝ) / 16 - 1 ≤ (m₀ : ℝ) := by
      dsimp only [m₀]
      have hdiv := Nat.div_add_mod M₀ 16
      have hmod := Nat.mod_lt M₀ (by omega : 0 < 16)
      have h3 : (M₀ : ℝ) ≤ 16 * ((M₀ / 16 : ℕ) : ℝ) + 16 := by
        exact_mod_cast (by omega : M₀ ≤ 16 * (M₀ / 16) + 16)
      linarith
    linarith
  have hc1 := verify_cond1 hN_ge hL100 hexpL hlogC hy_ge_r hy_le_r hy3 hm_ge_E
  have hc2 := verify_cond2 hN_ge hL100 hexpL htailL hbrunL hlargeL hy_ge_r hz_ge_r hz_le_r hz3 hk_ge_r hk_le_r hm_ge_E
  exact ⟨hc1.1, hc1.2, hc2.1, hc2.2⟩

end BohmanPengCoprimeAux

theorem Conjectures.LonelyRunner.BohmanPengCoprimeMappingSmallSpeeds : (by
  classical
  let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
  exact
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 16 ≤ n₀ ∧
      ∀ (n : ℕ), n₀ ≤ n →
        let N : ℕ := n + 1
        ∀ w : Fin n → ℕ, StrictMono w → (∀ j : Fin n, 0 < w j) →
          (∀ j : Fin n,
            (w j : ℝ) ≤ 2 * (N : ℝ) - Real.exp (C * (Real.log (Real.log (N : ℝ))) ^ 2)) →
          ∃ t : ℝ, 0 < t ∧ ∀ j : Fin n, 1 / (N : ℝ) ≤ ρ ((w j : ℝ) * t)) := by
  classical
  obtain ⟨n₀, hn₀16, hthresh⟩ := BohmanPengCoprimeAux.exists_asymptotic_threshold
  refine ⟨(10 ^ 12 : ℝ), by positivity, n₀, hn₀16, fun n hn => ?_⟩
  dsimp only
  intro w hw_mono hw_pos hw_ub
  set N : ℕ := n + 1
  obtain ⟨M₀, m₀, y, z, k, hM₀_le, hM₀_par, hm₀_pos, hm₀_4, hM₀_N, hy3, hz3, hk1, hm_cond⟩ :=
    hthresh n hn
  let W : Finset ℕ := Finset.univ.image w
  have hW_card : W.card = N - 1 := by
    rw [Finset.card_image_of_injective _ hw_mono.injective, Finset.card_fin]
    omega
  have hW_bd : ∀ u ∈ W, 1 ≤ u ∧ u ≤ 2 * N - M₀ := by
    intro u hu
    rw [Finset.mem_image] at hu
    obtain ⟨j, _, rfl⟩ := hu
    refine ⟨hw_pos j, ?_⟩
    have h1 : (w j : ℝ) ≤ 2 * (N : ℝ) - (M₀ : ℝ) := by linarith [hw_ub j]
    have h2 : (w j : ℝ) + (M₀ : ℝ) ≤ 2 * (N : ℝ) := by linarith
    have h3 : w j + M₀ ≤ 2 * N := by exact_mod_cast h2
    omega
  rcases BohmanPengCoprimeAux.pigeonhole_ap_pair hW_bd hW_card hM₀_par hm₀_pos hm₀_4 hM₀_N with
    ⟨t, ht_pos, ht_good⟩ |
    ⟨m, a, b, S, T, hm_lo, _, hS_sub, hT_sub, hSne, hTne, hST, hS_odd, hS_mem, hT_mem, hsum_bd⟩
  · exact ⟨t, ht_pos, fun j => ht_good (w j) (Finset.mem_image_of_mem w (Finset.mem_univ j))⟩
  · obtain ⟨hc1a, hc1b, hc2a, hc2b⟩ := hm_cond m hm_lo
    obtain ⟨s, hsS, t0, htT, h2cop⟩ := BohmanPengCoprimeAux.two_coprime_pair_exists
      (by omega : 1 ≤ m) hy3 hz3 hk1
      hS_sub hT_sub hSne hTne hST
      (fun u hu => ⟨(hS_mem u hu).1, (hS_mem u hu).2.1⟩)
      (fun u hu => ⟨(hT_mem u hu).1, (hT_mem u hu).2.1⟩)
      hc1a hc1b hc2a hc2b
    have hcop : Nat.Coprime s t0 := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hpr, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
      have hps : p ∣ s := hp_dvd.trans (Nat.gcd_dvd_left s t0)
      have hpt : p ∣ t0 := hp_dvd.trans (Nat.gcd_dvd_right s t0)
      have hp_ne2 : p ≠ 2 := by
        intro hp2
        have h2s : 2 ∣ s := hp2 ▸ hps
        have hodd := hS_odd s hsS
        omega
      have hp3 : 3 ≤ p := by have := hpr.two_le; omega
      exact h2cop p hpr hp3 ⟨hps, hpt⟩
    obtain ⟨t, ht_pos, ht_good⟩ := BohmanPengCoprimeAux.t_of_coprime_sum hW_bd
      (hS_mem s hsS).1 (hT_mem t0 htT).1 (hS_mem s hsS).2.2 (hT_mem t0 htT).2.2
      hcop (hsum_bd s hsS t0 htT).1 (hsum_bd s hsS t0 htT).2
    exact ⟨t, ht_pos, fun j => ht_good (w j) (Finset.mem_image_of_mem w (Finset.mem_univ j))⟩
