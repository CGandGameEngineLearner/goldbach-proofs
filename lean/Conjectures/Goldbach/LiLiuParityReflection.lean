import Mathlib

private lemma star_dirichlet_apply_of_isUnit {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {a : ZMod N} (ha : IsUnit a) :
    starRingEnd ℂ (χ a) = χ a⁻¹ := by
  obtain ⟨u, rfl⟩ := ha
  have hpow : (χ (u : ZMod N)) ^ Fintype.card (ZMod N)ˣ = 1 := by
    rw [← map_pow]
    have hu : (u : ZMod N) ^ Fintype.card (ZMod N)ˣ = 1 := by
      rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
    rw [hu, map_one]
  have hnorm : ‖χ (u : ZMod N)‖ = 1 := by
    have h1 : ‖χ (u : ZMod N)‖ ^ Fintype.card (ZMod N)ˣ = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hpos : 0 < Fintype.card (ZMod N)ˣ := Fintype.card_pos
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hpos.ne').mp h1
  have hmul_star : χ (u : ZMod N) * starRingEnd ℂ (χ (u : ZMod N)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hmul_inv : χ (u : ZMod N) * χ (u : ZMod N)⁻¹ = 1 := by
    rw [← map_mul, ZMod.mul_inv_of_unit _ u.isUnit, map_one]
  have hne : χ (u : ZMod N) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hmul_inv
    exact zero_ne_one hmul_inv
  exact mul_left_cancel₀ hne (hmul_star.trans hmul_inv.symm)

private lemma dirichlet_neg_one_cases {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) :
    χ (-1 : ZMod N) = 1 ∨ χ (-1 : ZMod N) = -1 := by
  have hsq : χ (-1 : ZMod N) * χ (-1 : ZMod N) = 1 := by
    rw [← map_mul]
    simp only [neg_mul_neg, one_mul, map_one]
  exact mul_self_eq_one_iff.mp hsq

private lemma dirichlet_parity_ortho {N : ℕ} [NeZero N] (m n : ZMod N) :
    ∑ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) * (χ m * starRingEnd ℂ (χ n)) =
      if IsUnit n ∧ m = -n then (N.totient : ℂ) else 0 := by
  by_cases hn : IsUnit n
  · have h1 : ∀ χ : DirichletCharacter ℂ N,
        χ (-1 : ZMod N) * (χ m * starRingEnd ℂ (χ n)) = χ n⁻¹ * χ (-m) := by
      intro χ
      rw [star_dirichlet_apply_of_isUnit χ hn, ← map_mul, ← map_mul, ← map_mul]
      congr 1
      ring
    simp_rw [h1]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hn (-m)]
    have heq : (n = -m) ↔ (IsUnit n ∧ m = -n) := by
      constructor
      · intro h
        exact ⟨hn, by rw [h, neg_neg]⟩
      · rintro ⟨_, h⟩
        rw [h, neg_neg]
    simp only [heq]
  · simp only [hn, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun χ _ => ?_
    rw [MulChar.map_nonunit χ hn, map_zero, mul_zero, mul_zero]

private lemma zmod_eq_neg_iff_eq_sub {N m n : ℕ} [NeZero N] (hN : 4 ≤ N)
    (hm : m ∈ Finset.Icc 1 N) (hn : n ∈ Finset.Icc 1 N) (hcop : Nat.Coprime n N) :
    ((m : ZMod N) = -(n : ZMod N)) ↔ m = N - n := by
  simp only [Finset.mem_Icc] at hm hn
  have hlt : n < N := by
    by_contra hge
    have heq : n = N := le_antisymm hn.2 (not_lt.mp hge)
    rw [heq] at hcop
    have h1 : N = 1 := by simpa only [Nat.coprime_self] using hcop
    omega
  constructor
  · intro hz
    have hzero : ((m + n : ℕ) : ZMod N) = 0 := by
      push_cast
      rw [hz, neg_add_cancel]
    have hdvd : N ∣ m + n := (ZMod.natCast_eq_zero_iff (m + n) N).mp hzero
    obtain ⟨k, hk⟩ := hdvd
    have hk1 : k = 1 := by
      rcases k with _ | _ | k
      · simp at hk
        omega
      · rfl
      · have hge : 2 * N ≤ N * (k + 1 + 1) := by
          calc
            2 * N = N * 2 := by ring
            _ ≤ N * (k + 1 + 1) := Nat.mul_le_mul_left N (by omega)
        omega
    rw [hk1, mul_one] at hk
    omega
  · intro hmeq
    have hadd : m + n = N := by omega
    have hzero : ((m : ZMod N) + (n : ZMod N)) = 0 := by
      rw [← Nat.cast_add, hadd, ZMod.natCast_self]
    exact eq_neg_of_add_eq_zero_left hzero

theorem Conjectures.Goldbach.LiLiuParityReflection : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N → ∀ w : ℕ → ℝ,
    let P := fun s : ℂ => (2 / (N.totient : ℝ)) *
      ∑ χ : DirichletCharacter ℂ N, if χ (-1 : ZMod N) = s then
        ‖∑ n ∈ Finset.Icc 1 N, (w n : ℂ) * χ (n : ZMod N)‖ ^ 2 else 0
    (P 1 - P (-1)) / 2 = ∑ n ∈ Finset.Icc 1 N,
      if Nat.Coprime n N then w n * w (N - n) else 0) := by
  classical
  intro N _ hN _ w
  dsimp only
  have htot_pos : (0 : ℝ) < (N.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos N)
  have htot_ne : (N.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos N)).ne'
  set S : DirichletCharacter ℂ N → ℂ :=
    fun χ => ∑ n ∈ Finset.Icc 1 N, (w n : ℂ) * χ (n : ZMod N)
  have hlhs_complex :
      (((2 / (N.totient : ℝ)) *
          (∑ χ : DirichletCharacter ℂ N,
            if χ (-1 : ZMod N) = (1 : ℂ) then ‖S χ‖ ^ 2 else 0) -
        (2 / (N.totient : ℝ)) *
          (∑ χ : DirichletCharacter ℂ N,
            if χ (-1 : ZMod N) = (-1 : ℂ) then ‖S χ‖ ^ 2 else 0)) / 2 : ℝ) =
      ((1 / (N.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) * (S χ * starRingEnd ℂ (S χ))).re := by
    have hdiff :
        ((2 / (N.totient : ℝ)) *
            (∑ χ : DirichletCharacter ℂ N,
              if χ (-1 : ZMod N) = (1 : ℂ) then ‖S χ‖ ^ 2 else 0) -
          (2 / (N.totient : ℝ)) *
            (∑ χ : DirichletCharacter ℂ N,
              if χ (-1 : ZMod N) = (-1 : ℂ) then ‖S χ‖ ^ 2 else 0)) / 2 =
        (1 / (N.totient : ℝ)) *
          ∑ χ : DirichletCharacter ℂ N,
            ((if χ (-1 : ZMod N) = (1 : ℂ) then ‖S χ‖ ^ 2 else 0) -
             (if χ (-1 : ZMod N) = (-1 : ℂ) then ‖S χ‖ ^ 2 else 0)) := by
      rw [Finset.sum_sub_distrib]
      ring
    rw [hdiff]
    have hsum_eq :
        ((∑ χ : DirichletCharacter ℂ N,
            ((if χ (-1 : ZMod N) = (1 : ℂ) then ‖S χ‖ ^ 2 else 0) -
             (if χ (-1 : ZMod N) = (-1 : ℂ) then ‖S χ‖ ^ 2 else 0)) : ℝ) : ℂ) =
        ∑ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) * (S χ * starRingEnd ℂ (S χ)) := by
      push_cast
      refine Finset.sum_congr rfl fun χ _ => ?_
      have hnorm_eq : ((‖S χ‖ ^ 2 : ℝ) : ℂ) = S χ * starRingEnd ℂ (S χ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [← hnorm_eq]
      rcases dirichlet_neg_one_cases χ with h1 | hm1
      · rw [h1]
        norm_num
      · rw [hm1]
        norm_num
    have hcoe :
        (((1 / (N.totient : ℝ)) *
            ∑ χ : DirichletCharacter ℂ N,
              ((if χ (-1 : ZMod N) = (1 : ℂ) then ‖S χ‖ ^ 2 else 0) -
               (if χ (-1 : ZMod N) = (-1 : ℂ) then ‖S χ‖ ^ 2 else 0)) : ℝ) : ℂ) =
        (1 / (N.totient : ℂ)) *
          ∑ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) * (S χ * starRingEnd ℂ (S χ)) := by
      rw [Complex.ofReal_mul, hsum_eq]
      push_cast
      rfl
    rw [← hcoe, Complex.ofReal_re]
  rw [hlhs_complex]
  have hmain :
      (1 / (N.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) * (S χ * starRingEnd ℂ (S χ)) =
      ((∑ n ∈ Finset.Icc 1 N, if Nat.Coprime n N then w n * w (N - n) else 0 : ℝ) : ℂ) := by
    have hexpand :
        ∑ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) * (S χ * starRingEnd ℂ (S χ)) =
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ((w m : ℂ) * (w n : ℂ)) *
            ∑ χ : DirichletCharacter ℂ N,
              χ (-1 : ZMod N) * (χ (m : ZMod N) * starRingEnd ℂ (χ (n : ZMod N))) := by
      calc
        ∑ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) * (S χ * starRingEnd ℂ (S χ))
            = ∑ χ : DirichletCharacter ℂ N,
                ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
                  ((w m : ℂ) * (w n : ℂ)) *
                    (χ (-1 : ZMod N) * (χ (m : ZMod N) * starRingEnd ℂ (χ (n : ZMod N)))) := by
              refine Finset.sum_congr rfl fun χ _ => ?_
              simp only [S, map_sum, map_mul, Complex.conj_ofReal]
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ => ?_
              ring
        _ = ∑ m ∈ Finset.Icc 1 N, ∑ χ : DirichletCharacter ℂ N,
              ∑ n ∈ Finset.Icc 1 N,
                ((w m : ℂ) * (w n : ℂ)) *
                  (χ (-1 : ZMod N) * (χ (m : ZMod N) * starRingEnd ℂ (χ (n : ZMod N)))) := by
              rw [Finset.sum_comm]
        _ = ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
              ∑ χ : DirichletCharacter ℂ N,
                ((w m : ℂ) * (w n : ℂ)) *
                  (χ (-1 : ZMod N) * (χ (m : ZMod N) * starRingEnd ℂ (χ (n : ZMod N)))) := by
              refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
              rw [← Finset.mul_sum]
    rw [hexpand]
    simp_rw [dirichlet_parity_ortho]
    rw [Finset.sum_comm]
    have hinner : ∀ n ∈ Finset.Icc 1 N,
        ∑ m ∈ Finset.Icc 1 N,
          ((w m : ℂ) * (w n : ℂ)) *
            (if IsUnit (n : ZMod N) ∧ (m : ZMod N) = -(n : ZMod N)
              then (N.totient : ℂ) else 0) =
        (N.totient : ℂ) *
          (if Nat.Coprime n N then (w n : ℂ) * (w (N - n) : ℂ) else 0) := by
      intro n hn
      by_cases hcop : Nat.Coprime n N
      · have hunit : IsUnit (n : ZMod N) := (ZMod.isUnit_iff_coprime n N).mpr hcop
        have hlt : n < N := by
          by_contra hge
          have hn' := (Finset.mem_Icc.mp hn).2
          have heq : n = N := le_antisymm hn' (not_lt.mp hge)
          rw [heq] at hcop
          have h1 : N = 1 := by simpa only [Nat.coprime_self] using hcop
          omega
        have hsub_mem : N - n ∈ Finset.Icc 1 N := by
          have hn' := Finset.mem_Icc.mp hn
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hrew : ∀ m ∈ Finset.Icc 1 N,
            ((w m : ℂ) * (w n : ℂ)) *
              (if IsUnit (n : ZMod N) ∧ (m : ZMod N) = -(n : ZMod N)
                then (N.totient : ℂ) else 0) =
            if m = N - n then (N.totient : ℂ) * ((w n : ℂ) * (w (N - n) : ℂ)) else 0 := by
          intro m hm
          have hiff : (IsUnit (n : ZMod N) ∧ (m : ZMod N) = -(n : ZMod N)) ↔ m = N - n := by
            simp only [hunit, true_and]
            exact zmod_eq_neg_iff_eq_sub hN hm hn hcop
          by_cases hmeq : m = N - n
          · rw [if_pos (hiff.mpr hmeq), if_pos hmeq, hmeq]
            ring
          · rw [if_neg (fun h => hmeq (hiff.mp h)), if_neg hmeq, mul_zero]
        rw [Finset.sum_congr rfl hrew, if_pos hcop]
        simp only [Finset.sum_ite_eq', hsub_mem, ↓reduceIte]
      · have hunit : ¬ IsUnit (n : ZMod N) := fun hu =>
          hcop ((ZMod.isUnit_iff_coprime n N).mp hu)
        simp only [hunit, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero, hcop]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    have hcancel : (1 / (N.totient : ℂ)) * (N.totient : ℂ) = 1 := by
      field_simp [htot_ne]
    rw [← mul_assoc, hcancel, one_mul]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> push_cast <;> rfl
  rw [hmain, Complex.ofReal_re]
