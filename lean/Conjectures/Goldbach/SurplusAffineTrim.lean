import Mathlib

private lemma prod_one_sub_inv_sq_eq (K : ℕ) (hK : 1 ≤ K) :
    ∏ m ∈ Finset.Icc 2 K, (1 - 1 / ((m : ℝ) ^ 2)) = ((K : ℝ) + 1) / (2 * (K : ℝ)) := by
  induction K with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; norm_num
    · have hk1 : 1 ≤ k := by omega
      have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 2 k := by simp
      rw [hIcc, Finset.prod_insert hnot, ih hk1]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      push_cast
      field_simp
      ring

private lemma twin_prime_tprod_ge_half :
    (1 / 2 : ℝ) ≤ ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 := by
  let f : ℕ → ℝ := fun p => if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  have hf_nn : ∀ p : ℕ, 0 ≤ f p := by
    intro p
    dsimp only [f]
    split_ifs with hp
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
      have hden : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by rw [div_le_one (by linarith)]; exact hden
      linarith
    · norm_num
  have hf_le1 : ∀ p : ℕ, f p ≤ 1 := by
    intro p
    dsimp only [f]
    split_ifs with hp
    · have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      linarith
    · norm_num
  have hfin_ge_half : ∀ s : Finset ℕ, (1 / 2 : ℝ) ≤ ∏ p ∈ s, f p := by
    intro s
    let s1 := s.filter (fun p => p.Prime ∧ 2 < p)
    have heq_s1 : ∏ p ∈ s, f p = ∏ p ∈ s1, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
      dsimp only [s1, f]
      rw [Finset.prod_filter]
    rw [heq_s1]
    let t := s1.image (fun p => p - 1)
    have hinj : Set.InjOn (fun p => p - 1) (s1 : Set ℕ) := by
      intro p hp q hq heq
      have hp3 : 3 ≤ p := (Finset.mem_filter.mp hp).2.2
      have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2.2
      dsimp only at heq
      omega
    have ht_eq : ∏ p ∈ s1, (1 - 1 / ((p : ℝ) - 1) ^ 2) = ∏ m ∈ t, (1 - 1 / ((m : ℝ) ^ 2)) := by
      rw [Finset.prod_image hinj]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hp3 : 3 ≤ p := (Finset.mem_filter.mp hp).2.2
      rw [show ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 from Nat.cast_sub (by omega)]
    rw [ht_eq]
    let K := max 2 (t.sup id)
    have ht_sub : t ⊆ Finset.Icc 2 K := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
      have hp3 : 3 ≤ p := (Finset.mem_filter.mp hp).2.2
      have hle_sup : p - 1 ≤ t.sup id := Finset.le_sup (f := id) hm
      exact Finset.mem_Icc.mpr ⟨by omega, le_trans hle_sup (le_max_right _ _)⟩
    have hge_Icc : ∏ m ∈ Finset.Icc 2 K, (1 - 1 / ((m : ℝ) ^ 2)) ≤ ∏ m ∈ t, (1 - 1 / ((m : ℝ) ^ 2)) := by
      have hsplit :
          ∏ m ∈ Finset.Icc 2 K, (1 - 1 / ((m : ℝ) ^ 2)) =
            (∏ m ∈ t, (1 - 1 / ((m : ℝ) ^ 2))) *
              (∏ m ∈ Finset.Icc 2 K \ t, (1 - 1 / ((m : ℝ) ^ 2))) := by
        rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset ht_sub]
      rw [hsplit]
      have hrest_le1 : ∏ m ∈ Finset.Icc (2 : ℕ) K \ t, (1 - 1 / ((m : ℝ) ^ 2)) ≤ 1 := by
        have h := Finset.prod_le_prod₀ (s := Finset.Icc (2 : ℕ) K \ t)
          (f := fun m : ℕ => 1 - 1 / ((m : ℝ) ^ 2)) (g := fun _ : ℕ => (1 : ℝ))
          (fun m hm => by
            have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hm).1).1
            have : 1 / ((m : ℝ) ^ 2) ≤ 1 := by rw [div_le_one (by nlinarith)]; nlinarith
            linarith)
          (fun m _ => by
            have hnn : 0 ≤ 1 / ((m : ℝ) ^ 2) := by positivity
            linarith)
        simpa only [Finset.prod_const_one] using h
      have ht_nn : 0 ≤ ∏ m ∈ t, (1 - 1 / ((m : ℝ) ^ 2)) := by
        refine Finset.prod_nonneg (fun m hm => ?_)
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (ht_sub hm)).1
        have : 1 / ((m : ℝ) ^ 2) ≤ 1 := by rw [div_le_one (by nlinarith)]; nlinarith
        linarith
      nlinarith
    have hval := prod_one_sub_inv_sq_eq K (by omega)
    have hK_ge : (1 / 2 : ℝ) ≤ ((K : ℝ) + 1) / (2 * (K : ℝ)) := by
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    exact hK_ge.trans (by linarith)
  have hsum_term : Summable (fun p : ℕ => f p - 1) := by
    have hmaj : Summable (fun p : ℕ => (1 : ℝ) / ((p : ℝ) ^ 2)) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hmaj_sub : Summable (fun p : ℕ => (1 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2)) := by
      have h0 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) := hmaj
      have hcomp : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (1 : ℝ) / (((n - 1 : ℕ) : ℝ) ^ 2)) := by
        rw [← summable_nat_add_iff 1]
        simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel] using h0
      exact hcomp.congr_cofinite (Filter.eventually_cofinite.mpr (by
        refine (Set.finite_singleton 0).subset ?_
        intro n hn
        simp only [Set.mem_setOf_eq] at hn
        by_contra hne
        exact hn (if_neg hne)))
    refine Summable.of_norm_bounded (g := fun p : ℕ => (1 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2)) hmaj_sub ?_
    intro p
    dsimp only [f]
    split_ifs with hp
    · have hp3 : 3 ≤ p := hp.2
      rw [show ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 from Nat.cast_sub (by omega)]
      have hnn : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      simp only [sub_sub_cancel_left, norm_neg, Real.norm_eq_abs, abs_of_nonneg hnn]
      exact le_refl _
    · simp only [sub_self, norm_zero]
      positivity
  have hmult : Multipliable f := by
    have h := Real.multipliable_one_add_of_summable hsum_term
    simpa only [add_sub_cancel] using h
  have htend : Filter.Tendsto (fun n : ℕ => ∏ p ∈ Finset.range n, f p) Filter.atTop (nhds (∏' p : ℕ, f p)) :=
    hmult.hasProd.tendsto_prod_nat
  exact ge_of_tendsto htend (Filter.Eventually.of_forall (fun n => hfin_ge_half (Finset.range n)))

private lemma omega_bounds_of_rough (m N : ℕ) (hm : 2 ≤ m) (hmN : m ≤ N)
    (hrough : ∀ r ∈ m.primeFactors, N < r ^ 3) :
    1 ≤ (∑ r ∈ m.primeFactors, m.factorization r) ∧
    (∑ r ∈ m.primeFactors, m.factorization r) ≤ 2 := by
  have hm_ne : m ≠ 0 := by omega
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hlo : 1 ≤ ∑ r ∈ m.primeFactors, m.factorization r := by
    rcases hne with ⟨p, hp⟩
    have hpos : 1 ≤ m.factorization p := by
      have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
      exact Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hm_ne hp_dvd
    exact hpos.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp)
  have hhi : ∑ r ∈ m.primeFactors, m.factorization r ≤ 2 := by
    by_contra hgt
    push_neg at hgt
    have hprod_eq : ∏ r ∈ m.primeFactors, r ^ m.factorization r = m :=
      Nat.prod_factorization_pow_eq_self hm_ne
    have hpow_lt : N ^ (∑ r ∈ m.primeFactors, m.factorization r) < m ^ 3 := by
      conv_rhs => rw [← hprod_eq]
      rw [← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
      rcases hne with ⟨p, hp⟩
      have hfp : 0 < m.factorization p :=
        Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hm_ne
          (Nat.dvd_of_mem_primeFactors hp)
      rw [← Finset.mul_prod_erase m.primeFactors (fun r => N ^ m.factorization r) hp,
          ← Finset.mul_prod_erase m.primeFactors (fun r => (r ^ m.factorization r) ^ 3) hp]
      have h1 : N ^ m.factorization p < (p ^ m.factorization p) ^ 3 := by
        rw [← pow_mul, mul_comm (m.factorization p) 3, pow_mul]
        exact Nat.pow_lt_pow_left (hrough p hp) (by omega)
      have h2 : ∏ r ∈ m.primeFactors.erase p, N ^ m.factorization r ≤
          ∏ r ∈ m.primeFactors.erase p, (r ^ m.factorization r) ^ 3 := by
        refine Finset.prod_le_prod' (fun r hr => ?_)
        rw [← pow_mul, mul_comm (m.factorization r) 3, pow_mul]
        exact Nat.pow_le_pow_left (le_of_lt (hrough r (Finset.mem_of_mem_erase hr))) _
      have hrest_pos : 0 < ∏ r ∈ m.primeFactors.erase p, (r ^ m.factorization r) ^ 3 :=
        Finset.prod_pos (fun r hr => Nat.pow_pos (Nat.pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)).pos))
      exact Nat.mul_lt_mul_of_lt_of_le h1 h2 hrest_pos
    have hN3_le : N ^ 3 ≤ N ^ (∑ r ∈ m.primeFactors, m.factorization r) :=
      Nat.pow_le_pow_right (by omega) hgt
    have hm3_le : m ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left hmN 3
    omega
  exact ⟨hlo, hhi⟩

private lemma omega_eq_one_iff_prime (m : ℕ) (hm : 2 ≤ m) :
    (∑ r ∈ m.primeFactors, m.factorization r) = 1 ↔ m.Prime := by
  have hm_ne : m ≠ 0 := by omega
  constructor
  · intro h1
    have hcard_le : m.primeFactors.card ≤ ∑ r ∈ m.primeFactors, m.factorization r := by
      calc
        m.primeFactors.card = ∑ _r ∈ m.primeFactors, 1 := by simp
        _ ≤ ∑ r ∈ m.primeFactors, m.factorization r :=
            Finset.sum_le_sum (fun r hr =>
              Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hr) hm_ne
                (Nat.dvd_of_mem_primeFactors hr))
    have hcard_ge : 1 ≤ m.primeFactors.card :=
      Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
    have hcard1 : m.primeFactors.card = 1 := by omega
    rcases Finset.card_eq_one.mp hcard1 with ⟨p, hp⟩
    have hfp : m.factorization p = 1 := by rw [hp] at h1; simpa using h1
    have hm_eq : m = p := by
      have hpf := Nat.prod_factorization_pow_eq_self hm_ne
      rw [Finsupp.prod, Nat.support_factorization, hp, Finset.prod_singleton, hfp, pow_one] at hpf
      exact hpf.symm
    rw [hm_eq]
    have hp_mem : p ∈ m.primeFactors := by rw [hp]; simp
    exact Nat.prime_of_mem_primeFactors hp_mem
  · intro hprime
    rw [hprime.primeFactors, Finset.sum_singleton, hprime.factorization_self]

private lemma card_primeFactors_le_two_log (N : ℕ) (hN : 2 ≤ N) :
    (N.primeFactors.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have hpow : 2 ^ N.primeFactors.card ≤ N := by
    have h1 : ∏ _p ∈ N.primeFactors, 2 ≤ ∏ p ∈ N.primeFactors, p :=
      Finset.prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    have h2 : ∏ p ∈ N.primeFactors, p ≤ N :=
      Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
    simpa only [Finset.prod_const] using h1.trans h2
  have hlog : Real.log ((2 : ℝ) ^ N.primeFactors.card) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hpow)
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith

set_option maxRecDepth 8000 in
theorem Conjectures.Goldbach.SurplusAffineTrim : (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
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
    let B : ℕ → ℝ := fun n => if Ω n = 2 ∧ (∀ r ∈ n.primeFactors, N < r^3) ∧ (A n).Nonempty then 1 else 0
    let J : ℕ → ℝ := fun n => if Ω n = 2 ∧ (∀ r ∈ n.primeFactors, N < r^3) ∧ A n = ∅ then 1 else 0
    let D := -∑ p ∈ (Finset.Icc (2:ℕ) (N-2)).filter (fun p => p.Prime ∧ ∀ r ∈ (N-p).primeFactors, N < r^3), (-1:ℝ)^(Ω (N-p))
    |D/M - (br P (P - B) - br P J)| ≤ η) := by
  classical
  intro δ _hδ0 _hδ1 η hη
  have ht_lim : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ ((1 : ℝ) / 450)) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 450)).tendsto_div_nhds_zero
  have hev1 : ∀ᶠ x : ℝ in Filter.atTop, Real.log x / x ^ ((1 : ℝ) / 450) < 1 / 2 :=
    ht_lim.eventually (gt_mem_nhds (by norm_num))
  have hev2 : ∀ᶠ x : ℝ in Filter.atTop, max 2 (3 / η) < Real.log x :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_gt_atTop (max 2 (3 / η)))
  rcases Filter.eventually_atTop.mp (hev1.and hev2) with ⟨R₀, hR₀⟩
  refine ⟨max 16 ⌈R₀⌉₊, ?_⟩
  intro N hN _heven
  dsimp only
  let L : ℝ := Real.log (N : ℝ)
  let c : ℝ := 1 / 2 - δ
  let σ : ℝ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
    ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
  let M : ℝ := σ * (N : ℝ) / L ^ 2
  let lo : ℝ := (N : ℝ) / L ^ 300
  let X := (Finset.Icc (2 : ℕ) (N - 2)).filter fun (x : ℕ) => x.Coprime N ∧ lo ≤ (x : ℝ) ∧ lo ≤ ((N - x : ℕ) : ℝ)
  let br : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun f g => (∑ x ∈ X, f x * g (N - x)) / M
  let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r ^ 3 ∧ (r : ℝ) ≤ (N : ℝ) ^ c
  let P : ℕ → ℝ := fun n => if n.Prime then 1 else 0
  let Ω : ℕ → ℕ := fun n => ∑ r ∈ n.primeFactors, n.factorization r
  let B : ℕ → ℝ := fun n => if Ω n = 2 ∧ (∀ r ∈ n.primeFactors, N < r ^ 3) ∧ (A n).Nonempty then 1 else 0
  let J : ℕ → ℝ := fun n => if Ω n = 2 ∧ (∀ r ∈ n.primeFactors, N < r ^ 3) ∧ A n = ∅ then 1 else 0
  let SD := (Finset.Icc (2 : ℕ) (N - 2)).filter (fun p => p.Prime ∧ ∀ r ∈ (N - p).primeFactors, N < r ^ 3)
  let SX := X.filter (fun p => p.Prime ∧ ∀ r ∈ (N - p).primeFactors, N < r ^ 3)
  have hN_ge16 : 16 ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge_R0 : R₀ ≤ (N : ℝ) := (Nat.le_ceil R₀).trans (by exact_mod_cast (le_trans (le_max_right _ _) hN))
  have hpair := hR₀ (N : ℝ) hN_ge_R0
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL_ge2 : (2 : ℝ) ≤ L := le_of_lt ((le_max_left _ _).trans_lt hpair.2)
  have hL_ge_eta : 3 / η ≤ L := le_of_lt ((le_max_right _ _).trans_lt hpair.2)
  have hL_pos : 0 < L := by linarith
  have h2L_lt : 2 * L < (N : ℝ) ^ ((1 : ℝ) / 450) := by
    have h1 : L / (N : ℝ) ^ ((1 : ℝ) / 450) < 1 / 2 := hpair.1
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith
  have hlog_cmp : 450 * (Real.log 2 + Real.log L) < L := by
    have hlog := Real.log_lt_log (by linarith) h2L_lt
    rw [Real.log_mul (by norm_num) (ne_of_gt hL_pos), Real.log_rpow hN_pos] at hlog
    linarith
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN_lt_lo3 : (N : ℝ) < lo ^ 3 := by
    dsimp only [lo]
    have hlog_ineq : Real.log (N : ℝ) < Real.log (((N : ℝ) / L ^ 300) ^ 3) := by
      rw [Real.log_pow, Real.log_div (ne_of_gt hN_pos) (by positivity), Real.log_pow]
      push_cast
      linarith
    have h := Real.exp_lt_exp.mpr hlog_ineq
    rwa [Real.exp_log hN_pos, Real.exp_log (by positivity)] at h
  have hσ_ge1 : (1 : ℝ) ≤ σ := by
    have hprod_ge1 : (1 : ℝ) ≤ ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      have hsub : ∀ p ∈ N.primeFactors.filter (2 < ·), (1 : ℝ) ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
        intro p hp
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
        rw [one_le_div (by linarith)]
        linarith
      have h := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) hsub
      simpa only [Finset.prod_const_one] using h
    have hc2 : (1 / 2 : ℝ) ≤ ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 :=
      twin_prime_tprod_ge_half
    change (1 : ℝ) ≤ 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
      ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    have h2c2 : (1 : ℝ) ≤ 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) := by
      linarith
    have hmul := mul_le_mul h2c2 hprod_ge1 zero_le_one (by linarith)
    linarith
  have hM_pos : 0 < M := by
    have hσ_pos : 0 < σ := by linarith
    exact div_pos (mul_pos hσ_pos hN_pos) (pow_pos hL_pos 2)
  have hM_lb : (N : ℝ) / L ^ 2 ≤ M := by
    have hnum : (N : ℝ) ≤ σ * (N : ℝ) := le_mul_of_one_le_left (le_of_lt hN_pos) hσ_ge1
    exact div_le_div_of_nonneg_right hnum (le_of_lt (pow_pos hL_pos 2))
  have hpt_rough : ∀ m : ℕ, 2 ≤ m → m ≤ N → (∀ r ∈ m.primeFactors, N < r ^ 3) →
      P m - B m - J m = -(-1 : ℝ) ^ (Ω m) := by
    intro m hm hmN hrough
    have hbounds := omega_bounds_of_rough m N hm hmN hrough
    have hlo_om : 1 ≤ Ω m := hbounds.1
    have hhi_om : Ω m ≤ 2 := hbounds.2
    have hprime_iff : m.Prime ↔ Ω m = 1 := (omega_eq_one_iff_prime m hm).symm
    by_cases h1 : Ω m = 1
    · have hp : m.Prime := hprime_iff.mpr h1
      dsimp only [P, B, J]
      rw [if_pos hp, if_neg (by omega), if_neg (by omega), h1]
      norm_num
    · have h2 : Ω m = 2 := by omega
      have hnp : ¬ m.Prime := fun hp => h1 (hprime_iff.mp hp)
      dsimp only [P, B, J]
      rw [if_neg hnp, h2]
      by_cases hA : (A m).Nonempty
      · rw [if_pos ⟨rfl, hrough, hA⟩, if_neg (fun h => hA.ne_empty h.2.2)]
        norm_num
      · have hAe : A m = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
        rw [if_neg (fun h => hA h.2.2), if_pos ⟨rfl, hrough, hAe⟩]
        norm_num
  have hbr_eq : br P (P - B) - br P J = (∑ x ∈ SX, -(-1 : ℝ) ^ (Ω (N - x))) / M := by
    dsimp only [br]
    rw [← sub_div]
    congr 1
    rw [← Finset.sum_sub_distrib]
    have hlhs :
        ∑ x ∈ X, (P x * (P - B) (N - x) - P x * J (N - x)) =
          ∑ x ∈ X, P x * (P (N - x) - B (N - x) - J (N - x)) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      change P x * (P (N - x) - B (N - x)) - P x * J (N - x) = _
      ring
    rw [hlhs]
    have hrhs :
        ∑ x ∈ SX, -(-1 : ℝ) ^ (Ω (N - x)) =
          ∑ x ∈ X, if x.Prime ∧ ∀ r ∈ (N - x).primeFactors, N < r ^ 3 then -(-1 : ℝ) ^ (Ω (N - x)) else 0 := by
      dsimp only [SX]
      exact Finset.sum_filter _ _
    rw [hrhs]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hxf := Finset.mem_filter.mp hx
    have hxIcc := Finset.mem_Icc.mp hxf.1
    have hNx_ge2 : 2 ≤ N - x := by omega
    have hNx_leN : N - x ≤ N := by omega
    by_cases hp : x.Prime
    · by_cases hrough : ∀ r ∈ (N - x).primeFactors, N < r ^ 3
      · rw [if_pos ⟨hp, hrough⟩]
        dsimp only [P]
        rw [if_pos hp, one_mul, hpt_rough (N - x) hNx_ge2 hNx_leN hrough]
      · rw [if_neg (fun h => hrough h.2)]
        have hnp_Nx : ¬ (N - x).Prime := by
          intro hpr
          apply hrough
          intro r hr
          rw [hpr.primeFactors, Finset.mem_singleton] at hr
          subst hr
          have hlo_le : lo ≤ ((N - x : ℕ) : ℝ) := hxf.2.2.2
          have h3 : lo ^ 3 ≤ ((N - x : ℕ) : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hlo_le 3
          exact_mod_cast lt_of_lt_of_le hN_lt_lo3 h3
        dsimp only [P, B, J]
        rw [if_pos hp, if_neg hnp_Nx, if_neg (fun h => hrough h.2.1), if_neg (fun h => hrough h.2.1)]
        norm_num
    · rw [if_neg (fun h => hp h.1)]
      dsimp only [P]
      rw [if_neg hp, zero_mul]
  have hSX_sub : SX ⊆ SD := by
    intro x hx
    have hxf := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxf.1).1, hxf.2⟩
  have hdiff_eq :
      (-∑ p ∈ SD, (-1 : ℝ) ^ (Ω (N - p))) / M - (br P (P - B) - br P J) =
        (∑ p ∈ SD \ SX, -(-1 : ℝ) ^ (Ω (N - p))) / M := by
    rw [hbr_eq, ← sub_div]
    congr 1
    rw [← Finset.sum_neg_distrib]
    have h := Finset.sum_sdiff hSX_sub (f := fun p => -(-1 : ℝ) ^ (Ω (N - p)))
    linarith
  have habs_diff :
      |(-∑ p ∈ SD, (-1 : ℝ) ^ (Ω (N - p))) / M - (br P (P - B) - br P J)| ≤
        ((SD \ SX).card : ℝ) / M := by
    rw [hdiff_eq, abs_div, abs_of_pos hM_pos]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hM_pos)
    calc
      |∑ p ∈ SD \ SX, -(-1 : ℝ) ^ (Ω (N - p))|
          ≤ ∑ p ∈ SD \ SX, |-(-1 : ℝ) ^ (Ω (N - p))| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _p ∈ SD \ SX, (1 : ℝ) := by
          refine Finset.sum_congr rfl (fun _ _ => by simp)
      _ = ((SD \ SX).card : ℝ) := by simp
  have hbad_card : ((SD \ SX).card : ℝ) ≤ 2 * L + 2 * lo + 2 := by
    let B1 := N.primeFactors
    let B2 := Finset.range (⌊lo⌋₊ + 1)
    let B3 := B2.image (fun t => N - t)
    have hsub : SD \ SX ⊆ B1 ∪ (B2 ∪ B3) := by
      intro x hx
      have hxSD := Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1
      have hnotSX := (Finset.mem_sdiff.mp hx).2
      have hnotX : x ∉ X := fun hX => hnotSX (Finset.mem_filter.mpr ⟨hX, hxSD.2⟩)
      simp only [Finset.mem_union]
      by_cases hcop : x.Coprime N
      · by_cases hlo1 : lo ≤ (x : ℝ)
        · have hlo2 : ((N - x : ℕ) : ℝ) < lo := by
            by_contra h
            push_neg at h
            exact hnotX (Finset.mem_filter.mpr ⟨hxSD.1, hcop, hlo1, h⟩)
          right; right
          refine Finset.mem_image.mpr ⟨N - x, ?_, by have := (Finset.mem_Icc.mp hxSD.1).2; omega⟩
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (le_of_lt hlo2)))
        · right; left
          push_neg at hlo1
          have : x ≤ ⌊lo⌋₊ := by
            have := Nat.lt_floor_add_one lo
            by_contra h
            push_neg at h
            have : (⌊lo⌋₊ : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast h
            linarith
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le this)
      · left
        have hdvd : x ∣ N := (hxSD.2.1.coprime_iff_not_dvd.not.mp hcop) |> not_not.mp
        exact Nat.mem_primeFactors.mpr ⟨hxSD.2.1, hdvd, by omega⟩
    have hcard_le : (SD \ SX).card ≤ B1.card + (B2.card + B3.card) :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have hB1 : (B1.card : ℝ) ≤ 2 * L := card_primeFactors_le_two_log N (by omega)
    have hB2 : (B2.card : ℝ) ≤ lo + 1 := by
      dsimp only [B2]
      rw [Finset.card_range]
      push_cast
      linarith [Nat.floor_le (show 0 ≤ lo by positivity)]
    have hB3 : (B3.card : ℝ) ≤ lo + 1 := by
      have : B3.card ≤ B2.card := Finset.card_image_le
      exact (by exact_mod_cast this : (B3.card : ℝ) ≤ (B2.card : ℝ)).trans hB2
    have hcast : ((SD \ SX).card : ℝ) ≤ (B1.card : ℝ) + ((B2.card : ℝ) + (B3.card : ℝ)) := by
      exact_mod_cast hcard_le
    linarith
  have h2L2_le_lo : 2 * L + 2 ≤ lo := by
    dsimp only [lo]
    rw [le_div_iff₀ (by positivity)]
    have h1 : 2 * L + 2 ≤ 4 * L := by linarith
    have hlog_ineq : Real.log (4 * L * L ^ (300 : ℕ)) < Real.log (N : ℝ) := by
      rw [Real.log_mul (by linarith) (by positivity), Real.log_mul (by norm_num) (ne_of_gt hL_pos),
          Real.log_pow, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast
      linarith
    have h4L : 4 * L * L ^ (300 : ℕ) < (N : ℝ) := by
      have h := Real.exp_lt_exp.mpr hlog_ineq
      rwa [Real.exp_log (by positivity), Real.exp_log hN_pos] at h
    have hmul : (2 * L + 2) * L ^ (300 : ℕ) ≤ 4 * L * L ^ (300 : ℕ) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  have hfinal : ((SD \ SX).card : ℝ) / M ≤ η := by
    have hnum : ((SD \ SX).card : ℝ) ≤ 3 * lo := by linarith
    have h1 : ((SD \ SX).card : ℝ) / M ≤ (3 * lo) / ((N : ℝ) / L ^ 2) :=
      (div_le_div_of_nonneg_right hnum (le_of_lt hM_pos)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hM_lb)
    have h2 : (3 * lo) / ((N : ℝ) / L ^ 2) = 3 / L ^ (298 : ℕ) := by
      dsimp only [lo]
      field_simp
    have h3 : 3 / L ^ (298 : ℕ) ≤ η := by
      have hL298 : L ≤ L ^ (298 : ℕ) := by
        calc
          L = L ^ (1 : ℕ) := by ring
          _ ≤ L ^ (298 : ℕ) := pow_le_pow_right₀ (by linarith) (by norm_num)
      calc
        3 / L ^ (298 : ℕ) ≤ 3 / L := div_le_div_of_nonneg_left (by norm_num) hL_pos hL298
        _ ≤ η := (div_le_iff₀ hL_pos).mpr (by have := (div_le_iff₀ hη).mp hL_ge_eta; linarith)
    linarith
  exact habs_diff.trans hfinal
