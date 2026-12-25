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

private lemma dirichlet_weighted_ortho {N : ℕ} [NeZero N] (c a b : ZMod N) :
    ∑ χ : DirichletCharacter ℂ N, χ c * (χ a * starRingEnd ℂ (χ b)) =
      if IsUnit b ∧ b = c * a then (N.totient : ℂ) else 0 := by
  by_cases hb : IsUnit b
  · have h1 : ∀ χ : DirichletCharacter ℂ N,
        χ c * (χ a * starRingEnd ℂ (χ b)) = χ b⁻¹ * χ (c * a) := by
      intro χ
      rw [star_dirichlet_apply_of_isUnit χ hb, ← map_mul, ← map_mul, ← map_mul]
      congr 1
      ring
    simp_rw [h1]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb (c * a)]
    simp only [hb, true_and]
  · simp only [hb, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun χ _ => ?_
    rw [MulChar.map_nonunit χ hb, map_zero, mul_zero, mul_zero]

private lemma one_ne_neg_one_zmod {N : ℕ} [NeZero N] (hN : 2 < N) :
    (1 : ZMod N) ≠ (-1 : ZMod N) := by
  intro h
  have h2 : ((2 : ℕ) : ZMod N) = 0 := by
    have hadd : (1 : ZMod N) + (1 : ZMod N) = 0 := by
      nth_rw 2 [h]
      exact add_neg_cancel (1 : ZMod N)
    simpa only [Nat.cast_ofNat, one_add_one_eq_two] using hadd
  have hdvd : N ∣ 2 := (ZMod.natCast_eq_zero_iff 2 N).mp h2
  have hle : N ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

theorem Conjectures.Goldbach.ParityDualDirichletOrthogonalityAndSplit : (by
  classical
  exact ∀ (N : ℕ) [NeZero N],
    let EvenChars : Finset (DirichletCharacter ℂ N) :=
      Finset.univ.filter (fun χ => χ (-1) = 1);
    let OddChars : Finset (DirichletCharacter ℂ N) :=
      Finset.univ.filter (fun χ => χ (-1) = -1);
    ((2 * EvenChars.card = Nat.totient N ∧ 2 * OddChars.card = Nat.totient N) ↔ 2 < N) ∧
    (2 < N → ∀ a b : ZMod N, IsUnit a → IsUnit b →
      (((2 : ℂ) / (Nat.totient N : ℂ)) * (∑ χ ∈ EvenChars, χ a * starRingEnd ℂ (χ b)) =
        (if a = b then (1 : ℂ) else 0) + (if a = -b then (1 : ℂ) else 0)) ∧
      (((2 : ℂ) / (Nat.totient N : ℂ)) * (∑ χ ∈ OddChars, χ a * starRingEnd ℂ (χ b)) =
        (if a = b then (1 : ℂ) else 0) - (if a = -b then (1 : ℂ) else 0)))) := by
  classical
  intro N _
  dsimp only
  set EvenChars : Finset (DirichletCharacter ℂ N) :=
    Finset.univ.filter (fun χ => χ (-1) = 1) with hEvenDef
  set OddChars : Finset (DirichletCharacter ℂ N) :=
    Finset.univ.filter (fun χ => χ (-1) = -1) with hOddDef
  have hdisj : Disjoint EvenChars OddChars := by
    rw [Finset.disjoint_left]
    intro χ hE hO
    simp only [hEvenDef, hOddDef, Finset.mem_filter, Finset.mem_univ, true_and] at hE hO
    rw [hE] at hO
    norm_num at hO
  have hunion : EvenChars ∪ OddChars = Finset.univ := by
    ext χ
    simp only [hEvenDef, hOddDef, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact dirichlet_neg_one_cases χ
  have hsum_card : EvenChars.card + OddChars.card = Nat.totient N := by
    have htot_eq : ∑ χ : DirichletCharacter ℂ N, (1 : ℂ) = (Nat.totient N : ℂ) := by
      have h := dirichlet_weighted_ortho (N := N) 1 1 1
      simpa only [map_one, one_mul, mul_one, isUnit_one, and_self, ↓reduceIte] using h
    have hcard_c : ((EvenChars.card + OddChars.card : ℕ) : ℂ) = (Nat.totient N : ℂ) := by
      have hc : EvenChars.card + OddChars.card = (Finset.univ : Finset (DirichletCharacter ℂ N)).card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      rw [hc]
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using htot_eq
    exact_mod_cast hcard_c
  have htot_ne : (Nat.totient N : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos N)).ne'
  constructor
  · constructor
    · rintro ⟨_, hO2⟩
      by_contra hle
      have hN12 : N = 1 ∨ N = 2 := by
        have hpos := NeZero.pos N
        omega
      have hneg1 : (-1 : ZMod N) = 1 := by
        rcases hN12 with rfl | rfl <;> decide
      have hOempty : OddChars = ∅ := by
        ext χ
        simp only [hOddDef, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, hneg1, map_one]
        norm_num
      rw [hOempty, Finset.card_empty, mul_zero] at hO2
      exact (Nat.totient_pos.mpr (NeZero.pos N)).ne' hO2.symm
    · intro hN
      have hsum_neg1 : ∑ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) = 0 := by
        have h := dirichlet_weighted_ortho (N := N) (-1) 1 1
        have hne : (1 : ZMod N) ≠ (-1 : ZMod N) := one_ne_neg_one_zmod hN
        simpa only [map_one, one_mul, mul_one, isUnit_one, true_and, hne, ↓reduceIte] using h
      have hdiff_c : (EvenChars.card : ℂ) - (OddChars.card : ℂ) = 0 := by
        have hsplit : ∑ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) =
            (∑ χ ∈ EvenChars, χ (-1 : ZMod N)) + (∑ χ ∈ OddChars, χ (-1 : ZMod N)) := by
          rw [← Finset.sum_union hdisj, hunion]
        rw [hsplit] at hsum_neg1
        have hEsum : ∑ χ ∈ EvenChars, χ (-1 : ZMod N) = (EvenChars.card : ℂ) := by
          calc
            ∑ χ ∈ EvenChars, χ (-1 : ZMod N) = ∑ _χ ∈ EvenChars, (1 : ℂ) :=
              Finset.sum_congr rfl fun χ hχ => (Finset.mem_filter.mp hχ).2
            _ = (EvenChars.card : ℂ) := by simp
        have hOsum : ∑ χ ∈ OddChars, χ (-1 : ZMod N) = -(OddChars.card : ℂ) := by
          calc
            ∑ χ ∈ OddChars, χ (-1 : ZMod N) = ∑ _χ ∈ OddChars, (-1 : ℂ) :=
              Finset.sum_congr rfl fun χ hχ => (Finset.mem_filter.mp hχ).2
            _ = -(OddChars.card : ℂ) := by simp
        rw [hEsum, hOsum] at hsum_neg1
        simpa only [sub_eq_add_neg] using hsum_neg1
      have heq_card : EvenChars.card = OddChars.card := by
        have h1 : (EvenChars.card : ℂ) = (OddChars.card : ℂ) := sub_eq_zero.mp hdiff_c
        exact_mod_cast h1
      omega
  · intro _ a b _ hb
    have hortho1 :
        ∑ χ : DirichletCharacter ℂ N, χ a * starRingEnd ℂ (χ b) =
        if a = b then (Nat.totient N : ℂ) else 0 := by
      have h := dirichlet_weighted_ortho (N := N) 1 a b
      simpa only [map_one, one_mul, hb, true_and, eq_comm] using h
    have hortho_neg :
        ∑ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) * (χ a * starRingEnd ℂ (χ b)) =
        if a = -b then (Nat.totient N : ℂ) else 0 := by
      have h := dirichlet_weighted_ortho (N := N) (-1) a b
      have heq : (b = (-1 : ZMod N) * a) ↔ a = -b := by
        rw [neg_one_mul]
        constructor
        · intro he
          rw [he, neg_neg]
        · intro he
          rw [he, neg_neg]
      simpa only [hb, true_and, heq] using h
    have hE_eq :
        (2 : ℂ) * (∑ χ ∈ EvenChars, χ a * starRingEnd ℂ (χ b)) =
        (∑ χ : DirichletCharacter ℂ N, χ a * starRingEnd ℂ (χ b)) +
        (∑ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) * (χ a * starRingEnd ℂ (χ b))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      have hrew : ∀ χ : DirichletCharacter ℂ N,
          χ a * starRingEnd ℂ (χ b) + χ (-1 : ZMod N) * (χ a * starRingEnd ℂ (χ b)) =
          if χ (-1 : ZMod N) = 1 then (2 : ℂ) * (χ a * starRingEnd ℂ (χ b)) else 0 := by
        intro χ
        rcases dirichlet_neg_one_cases χ with h1 | hm1
        · rw [h1]; norm_num; ring
        · rw [hm1]; norm_num
      rw [Finset.sum_congr rfl fun χ _ => hrew χ, ← Finset.sum_filter]
    have hO_eq :
        (2 : ℂ) * (∑ χ ∈ OddChars, χ a * starRingEnd ℂ (χ b)) =
        (∑ χ : DirichletCharacter ℂ N, χ a * starRingEnd ℂ (χ b)) -
        (∑ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) * (χ a * starRingEnd ℂ (χ b))) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      have hrew : ∀ χ : DirichletCharacter ℂ N,
          χ a * starRingEnd ℂ (χ b) - χ (-1 : ZMod N) * (χ a * starRingEnd ℂ (χ b)) =
          if χ (-1 : ZMod N) = -1 then (2 : ℂ) * (χ a * starRingEnd ℂ (χ b)) else 0 := by
        intro χ
        rcases dirichlet_neg_one_cases χ with h1 | hm1
        · rw [h1]; norm_num
        · rw [hm1]; norm_num; ring
      rw [Finset.sum_congr rfl fun χ _ => hrew χ, ← Finset.sum_filter]
    constructor
    · rw [div_mul_eq_mul_div, hE_eq, hortho1, hortho_neg]
      split_ifs <;> field_simp [htot_ne] <;> ring
    · rw [div_mul_eq_mul_div, hO_eq, hortho1, hortho_neg]
      split_ifs <;> field_simp [htot_ne] <;> ring
