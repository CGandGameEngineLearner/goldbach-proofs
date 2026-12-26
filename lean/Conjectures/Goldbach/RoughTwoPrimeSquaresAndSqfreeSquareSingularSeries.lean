import Mathlib

private lemma two_ne_zero_zmod (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have := Nat.le_of_dvd (by norm_num) hd
  omega

private lemma not_isSquare_neg_one_mod3 : ¬ IsSquare ((-1 : ℤ) : ZMod 3) := by decide

private lemma legendreSym_bounds (p : ℕ) [Fact p.Prime] (a : ℤ) :
    -1 ≤ legendreSym p a ∧ legendreSym p a ≤ 1 := by
  have h : legendreSym p a = 0 ∨ legendreSym p a = 1 ∨ legendreSym p a = -1 := by
    by_cases ha : (a : ZMod p) = 0
    · exact Or.inl ((legendreSym.eq_zero_iff p a).mpr ha)
    · by_cases hsq : IsSquare (a : ZMod p)
      · exact Or.inr (Or.inl ((legendreSym.eq_one_iff p ha).mpr hsq))
      · exact Or.inr (Or.inr ((legendreSym.eq_neg_one_iff p).mpr hsq))
  rcases h with h | h | h <;> omega

private lemma card_sq_eq_int (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (a : ℤ) :
    ((Finset.univ.filter (fun t : ZMod p => t ^ 2 = (a : ZMod p))).card : ℤ) =
      1 + legendreSym p a := by
  have hp2 : p ≠ 2 := by omega
  by_cases ha : (a : ZMod p) = 0
  · have hleg : legendreSym p a = 0 := (legendreSym.eq_zero_iff p a).mpr ha
    have hset : Finset.univ.filter (fun t : ZMod p => t ^ 2 = (a : ZMod p)) = {0} := by
      ext t; simp [ha, pow_eq_zero_iff]
    simp [hleg, hset]
  · by_cases hsq : IsSquare (a : ZMod p)
    · have hleg : legendreSym p a = 1 := (legendreSym.eq_one_iff p ha).mpr hsq
      rcases hsq with ⟨r, hr⟩
      have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact ha hr
      have hne : r ≠ -r := by
        intro h
        have h2r : (2 : ZMod p) * r = 0 := by linear_combination h
        exact (mul_eq_zero.mp h2r).elim (two_ne_zero_zmod p hp) hr0
      have hset : Finset.univ.filter (fun t : ZMod p => t ^ 2 = (a : ZMod p)) = {r, -r} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [hr, ← sq]
        exact sq_eq_sq_iff_eq_or_eq_neg
      simp [hleg, hset, Finset.card_pair hne]
    · have hleg : legendreSym p a = -1 := (legendreSym.eq_neg_one_iff p).mpr hsq
      have hset : Finset.univ.filter (fun t : ZMod p => t ^ 2 = (a : ZMod p)) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro ht
        exact hsq ⟨t, by simpa [sq] using ht.symm⟩
      simp [hleg, hset]

private lemma card_sq_eq (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (a : ZMod p) :
    ((Finset.univ.filter (fun t : ZMod p => t ^ 2 = a)).card : ℤ) =
      1 + legendreSym p (a.val : ℤ) := by
  have h := card_sq_eq_int p hp (a.val : ℤ)
  simpa [ZMod.natCast_zmod_val] using h

private lemma card_uv_sum (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (a : ZMod p) :
    ((Finset.univ.filter (fun uv : ZMod p × ZMod p =>
      uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧ uv.1 + uv.2 = a)).card : ℤ) =
      if a = 0 then (p : ℤ) - 1 else (p : ℤ) - 2 := by
  have hcard :
      (Finset.univ.filter (fun uv : ZMod p × ZMod p =>
        uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧ uv.1 + uv.2 = a)).card =
      (Finset.univ.filter (fun u : ZMod p => u ≠ 0 ∧ u ≠ a)).card := by
    apply Finset.card_bij (fun uv _ => uv.1)
    · intro uv huv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
      refine ⟨huv.1, ?_⟩
      intro h; apply huv.2.1; linear_combination huv.2.2 - h
    · intro uv1 huv1 uv2 huv2 h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv1 huv2
      ext
      · exact h
      · linear_combination huv1.2.2 - huv2.2.2 - h
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨(u, a - u), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hu.1, sub_ne_zero.mpr hu.2.symm, by ring⟩
  rw [hcard]
  split_ifs with ha
  · subst ha
    have hset : Finset.univ.filter (fun u : ZMod p => u ≠ 0 ∧ u ≠ 0) =
        Finset.univ.erase (0 : ZMod p) := by
      ext u; simp
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    omega
  · have hset : Finset.univ.filter (fun u : ZMod p => u ≠ 0 ∧ u ≠ a) =
        (Finset.univ.erase (0 : ZMod p)).erase a := by
      ext u; simp [and_comm]
    rw [hset, Finset.card_erase_of_mem (by simp [ha]),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    omega

private lemma card_sq_add_sq_eq (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (a : ZMod p) (ha : a ≠ 0) :
    ((Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.1 ^ 2 + xy.2 ^ 2 = a)).card : ℤ) =
      (p : ℤ) - legendreSym p (-1) := by
  have hsum :
      ((Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.1 ^ 2 + xy.2 ^ 2 = a)).card : ℤ) =
      ∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = a - x ^ 2)).card : ℤ) := by
    have : (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.1 ^ 2 + xy.2 ^ 2 = a)).card =
        ∑ x : ZMod p, (Finset.univ.filter (fun y : ZMod p => y ^ 2 = a - x ^ 2)).card := by
      rw [← Finset.card_sigma]
      apply Finset.card_bij (fun xy _ => ⟨xy.1, xy.2⟩)
      · intro xy hxy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hxy ⊢
        linear_combination hxy
      · intro xy1 _ xy2 _ h
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · intro ⟨x, y⟩ hxy
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hxy
        refine ⟨(x, y), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        linear_combination hxy
    exact_mod_cast this
  rw [hsum]
  have hstep : ∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = a - x ^ 2)).card : ℤ) =
      (p : ℤ) + ∑ x : ZMod p, legendreSym p ((a - x ^ 2).val : ℤ) := by
    simp_rw [card_sq_eq p hp]
    rw [Finset.sum_add_distrib]
    simp [ZMod.card]
  rw [hstep]
  have hleg_mul : ∀ x : ZMod p,
      legendreSym p ((a - x ^ 2).val : ℤ) =
        legendreSym p (-1) * legendreSym p ((x ^ 2 - a).val : ℤ) := by
    intro x
    have heq : (((a - x ^ 2).val : ℤ) : ZMod p) = ((-1 * ((x ^ 2 - a).val : ℤ) : ℤ) : ZMod p) := by
      push_cast; simp
    have h1 : legendreSym p ((a - x ^ 2).val : ℤ) =
        legendreSym p (-1 * ((x ^ 2 - a).val : ℤ)) := by
      simp only [legendreSym]; exact congrArg (quadraticChar (ZMod p)) heq
    rw [h1, legendreSym.mul]
  have hsum_hyp : ∑ x : ZMod p, legendreSym p ((x ^ 2 - a).val : ℤ) = -1 := by
    have h1 :
        (p : ℤ) + ∑ x : ZMod p, legendreSym p ((x ^ 2 - a).val : ℤ) =
        ∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = x ^ 2 - a)).card : ℤ) := by
      simp_rw [card_sq_eq p hp]
      rw [Finset.sum_add_distrib]
      simp [ZMod.card]
    have h2 :
        ∑ x : ZMod p, (Finset.univ.filter (fun y : ZMod p => y ^ 2 = x ^ 2 - a)).card =
        (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 - xy.1 ^ 2 = -a)).card := by
      rw [← Finset.card_sigma]
      apply Finset.card_bij (fun ⟨x, y⟩ _ => (x, y))
      · intro ⟨x, y⟩ hxy
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hxy ⊢
        linear_combination hxy
      · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h
        simp only [Prod.mk.injEq] at h
        cases h.1; cases h.2; rfl
      · intro xy hxy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
        refine ⟨⟨xy.1, xy.2⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
        linear_combination hxy
    have h3 :
        (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 - xy.1 ^ 2 = -a)).card =
        (Finset.univ.filter (fun uv : ZMod p × ZMod p => uv.1 * uv.2 = -a)).card := by
      have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp
      apply Finset.card_bij (fun xy _ => (xy.2 - xy.1, xy.2 + xy.1))
      · intro xy hxy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
        linear_combination hxy
      · intro xy1 _ xy2 _ h
        simp only [Prod.mk.injEq] at h
        have hx : (2 : ZMod p) * (xy1.1 - xy2.1) = 0 := by linear_combination h.2 - h.1
        have hy : (2 : ZMod p) * (xy1.2 - xy2.2) = 0 := by linear_combination h.2 + h.1
        ext
        · exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left h2ne)
        · exact sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left h2ne)
      · intro uv huv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv
        refine ⟨((uv.2 - uv.1) * (2 : ZMod p)⁻¹, (uv.2 + uv.1) * (2 : ZMod p)⁻¹), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have : (2 : ZMod p)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2ne
          have hcalc : ((uv.2 + uv.1) * (2 : ZMod p)⁻¹) ^ 2 - ((uv.2 - uv.1) * (2 : ZMod p)⁻¹) ^ 2 =
              uv.1 * uv.2 * ((2 : ZMod p)⁻¹ * 2) ^ 2 := by ring
          rw [hcalc, this, one_pow, mul_one, huv]
        · ext <;> field_simp [h2ne] <;> ring
    have h4 :
        (Finset.univ.filter (fun uv : ZMod p × ZMod p => uv.1 * uv.2 = -a)).card = p - 1 := by
      have hna : -a ≠ 0 := neg_ne_zero.mpr ha
      have : (Finset.univ.filter (fun uv : ZMod p × ZMod p => uv.1 * uv.2 = -a)).card =
          (Finset.univ.erase (0 : ZMod p)).card := by
        apply Finset.card_bij (fun uv _ => uv.1)
        · intro uv huv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            and_true] at huv ⊢
          intro h0; rw [h0, zero_mul] at huv; exact hna huv.symm
        · intro uv1 huv1 uv2 huv2 h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv1 huv2
          have hu1 : uv1.1 ≠ 0 := by intro h0; rw [h0, zero_mul] at huv1; exact hna huv1.symm
          ext
          · exact h
          · rw [h] at huv1
            exact mul_left_cancel₀ (h ▸ hu1) (huv1.trans huv2.symm)
        · intro u hu
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hu
          refine ⟨(u, u⁻¹ * (-a)), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    have htot : (p : ℤ) + ∑ x : ZMod p, legendreSym p ((x ^ 2 - a).val : ℤ) = (p : ℤ) - 1 := by
      rw [h1]
      have : ∑ x : ZMod p, (Finset.univ.filter (fun y : ZMod p => y ^ 2 = x ^ 2 - a)).card = p - 1 := by
        rw [h2, h3, h4]
      have hcast : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      have htot' : ((∑ x : ZMod p, (Finset.univ.filter (fun y : ZMod p => y ^ 2 = x ^ 2 - a)).card : ℕ) : ℤ) =
          (p : ℤ) - 1 := by
        rw [this, hcast]
      simpa using htot'
    linarith
  have : ∑ x : ZMod p, legendreSym p ((a - x ^ 2).val : ℤ) = -legendreSym p (-1) := by
    simp_rw [hleg_mul]
    rw [← Finset.mul_sum, hsum_hyp]
    ring
  rw [this]
  ring

private lemma zmod_p2_lift_card (p : ℕ) [Fact p.Prime] (y : ZMod p) :
    (Finset.univ.filter (fun x : ZMod (p ^ 2) =>
      ZMod.castHom (dvd_pow_self p (by norm_num)) (ZMod p) x = y)).card = p := by
  let f : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by norm_num)) (ZMod p)
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp2_pos : 0 < p ^ 2 := pow_pos hp_pos 2
  have hval_lt : y.val < p := ZMod.val_lt y
  have hp_card : p = (Finset.univ : Finset (Fin p)).card := by simp
  conv_rhs => rw [hp_card]
  apply Finset.card_bij (fun x _ => ⟨x.val / p, by
    have hx : x.val < p ^ 2 := ZMod.val_lt x
    rw [Nat.div_lt_iff_lt_mul hp_pos]
    simpa [sq] using hx⟩)
  · intro _ _; exact Finset.mem_univ _
  · intro x1 hx1 x2 hx2 h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    have hdiv : x1.val / p = x2.val / p := congrArg Fin.val h
    have hmod1 : x1.val % p = y.val := by
      have hval := congrArg ZMod.val hx1
      have hcast : (ZMod.castHom (dvd_pow_self p (by norm_num)) (ZMod p) x1).val = x1.val % p := by
        calc (ZMod.castHom (dvd_pow_self p (by norm_num)) (ZMod p) x1).val
            = (ZMod.castHom (dvd_pow_self p (by norm_num)) (ZMod p) (x1.val : ZMod (p ^ 2))).val := by
                rw [ZMod.natCast_zmod_val]
          _ = (x1.val : ZMod p).val := by rw [map_natCast]
          _ = x1.val % p := ZMod.val_natCast p x1.val
      rw [← hcast]; exact hval
    have hmod2 : x2.val % p = y.val := by
      have hval := congrArg ZMod.val hx2
      have hcast : (ZMod.castHom (dvd_pow_self p (by norm_num)) (ZMod p) x2).val = x2.val % p := by
        calc (ZMod.castHom (dvd_pow_self p (by norm_num)) (ZMod p) x2).val
            = (ZMod.castHom (dvd_pow_self p (by norm_num)) (ZMod p) (x2.val : ZMod (p ^ 2))).val := by
                rw [ZMod.natCast_zmod_val]
          _ = (x2.val : ZMod p).val := by rw [map_natCast]
          _ = x2.val % p := ZMod.val_natCast p x2.val
      rw [← hcast]; exact hval
    apply ZMod.val_injective
    have e1 := Nat.div_add_mod x1.val p
    have e2 := Nat.div_add_mod x2.val p
    rw [hdiv, hmod1] at e1
    rw [hmod2] at e2
    exact e1.symm.trans e2
  · intro k _
    let n : ℕ := y.val + k.val * p
    have hn : n < p ^ 2 := by
      have hk : k.val + 1 ≤ p := k.isLt
      have hsq : p ^ 2 = p * p := sq p
      dsimp only [n]
      rw [hsq]
      nlinarith only [hk, hval_lt, hp_pos]
    refine ⟨(n : ZMod (p ^ 2)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [map_natCast]
      simp [n]
    · apply Fin.ext
      change ((n : ZMod (p ^ 2)).val) / p = k.val
      rw [ZMod.val_natCast_of_lt hn]
      simp [n, Nat.add_mul_div_right _ _ hp_pos, Nat.div_eq_of_lt hval_lt]

private lemma isUnit_zmod_p2_iff (p : ℕ) [Fact p.Prime] (x : ZMod (p ^ 2)) :
    IsUnit x ↔ ZMod.castHom (dvd_pow_self p (by norm_num)) (ZMod p) x ≠ 0 := by
  have hp : p.Prime := Fact.out
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
  have h1 : Nat.Coprime x.val (p ^ 2) ↔ Nat.Coprime x.val p :=
    Nat.coprime_pow_right_iff (by norm_num) x.val p
  rw [h1, Nat.coprime_comm, hp.coprime_iff_not_dvd]
  rw [map_natCast, ne_eq, ZMod.natCast_eq_zero_iff]

private lemma card_uv_p2 (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (a : ZMod (p ^ 2)) :
    ((Finset.univ.filter (fun uv : ZMod (p ^ 2) × ZMod (p ^ 2) =>
      IsUnit uv.1 ∧ IsUnit uv.2 ∧ uv.1 + uv.2 = a)).card : ℤ) =
      (p : ℤ) * (if ZMod.castHom (dvd_pow_self p (by norm_num)) (ZMod p) a = 0
                 then (p : ℤ) - 1 else (p : ℤ) - 2) := by
  let f : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by norm_num)) (ZMod p)
  have hcard :
      (Finset.univ.filter (fun uv : ZMod (p ^ 2) × ZMod (p ^ 2) =>
        IsUnit uv.1 ∧ IsUnit uv.2 ∧ uv.1 + uv.2 = a)).card =
      (Finset.univ.filter (fun u : ZMod (p ^ 2) => f u ≠ 0 ∧ f u ≠ f a)).card := by
    apply Finset.card_bij (fun uv _ => uv.1)
    · intro uv huv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
      refine ⟨(isUnit_zmod_p2_iff p uv.1).mp huv.1, ?_⟩
      intro h
      have h2 := (isUnit_zmod_p2_iff p uv.2).mp huv.2.1
      apply h2
      have hadd : f uv.1 + f uv.2 = f a := by rw [← map_add, huv.2.2]
      linear_combination hadd - h
    · intro uv1 huv1 uv2 huv2 h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv1 huv2
      ext
      · exact h
      · linear_combination huv1.2.2 - huv2.2.2 - h
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨(u, a - u), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(isUnit_zmod_p2_iff p u).mpr hu.1,
              (isUnit_zmod_p2_iff p (a - u)).mpr (by rw [map_sub]; exact sub_ne_zero.mpr hu.2.symm),
              by ring⟩
  rw [hcard]
  have hfib :
      (Finset.univ.filter (fun u : ZMod (p ^ 2) => f u ≠ 0 ∧ f u ≠ f a)).card =
      ∑ y ∈ Finset.univ.filter (fun y : ZMod p => y ≠ 0 ∧ y ≠ f a),
        (Finset.univ.filter (fun u : ZMod (p ^ 2) => f u = y)).card := by
    rw [← Finset.card_sigma]
    apply Finset.card_bij (fun u _ => ⟨f u, u⟩)
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hu ⊢
      exact ⟨hu, trivial⟩
    · intro u1 _ u2 _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact h.2
    · intro ⟨y, u⟩ h
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h
      refine ⟨u, ?_, by cases h.2; rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [h.2]; exact h.1
  rw [hfib]
  have hconst : ∀ y ∈ Finset.univ.filter (fun y : ZMod p => y ≠ 0 ∧ y ≠ f a),
      (Finset.univ.filter (fun u : ZMod (p ^ 2) => f u = y)).card = p :=
    fun y _ => zmod_p2_lift_card p y
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  push_cast
  congr 1
  split_ifs with ha
  · have hfa : f a = 0 := ha
    have hset : Finset.univ.filter (fun y : ZMod p => y ≠ 0 ∧ y ≠ f a) =
        Finset.univ.erase (0 : ZMod p) := by
      ext y; simp [hfa]
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    omega
  · have hfa : f a ≠ 0 := ha
    have hset : Finset.univ.filter (fun y : ZMod p => y ≠ 0 ∧ y ≠ f a) =
        (Finset.univ.erase (0 : ZMod p)).erase (f a) := by
      ext y; simp [and_comm]
    rw [hset, Finset.card_erase_of_mem (by simp [hfa]),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    omega

private lemma weierstrass_prod_ge (ι : Type*) (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x t)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x t)
    have ht : 1 - ∑ i ∈ t, a i ≤ ∏ i ∈ t, (1 - a i) :=
      ih (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => ha1 i (Finset.mem_insert_of_mem hi))
    have hsum : 0 ≤ ∑ i ∈ t, a i :=
      Finset.sum_nonneg (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
    calc 1 - (a x + ∑ i ∈ t, a i)
        ≤ (1 - a x) * (1 - ∑ i ∈ t, a i) := by nlinarith
      _ ≤ (1 - a x) * ∏ i ∈ t, (1 - a i) :=
          mul_le_mul_of_nonneg_left ht (by linarith)

theorem Conjectures.Goldbach.RoughTwoPrimeSquaresAndSqfreeSquareSingularSeries : (by
  classical
  exact
    (∀ (p : ℕ) [Fact p.Prime] (N : ℤ), 3 ≤ p →
      let P2p : ℕ :=
        ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
          (fun t => t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2.1 ≠ 0 ∧ t.2.2.2 ≠ 0 ∧
            t.1 + t.2.1 + 2 * (t.2.2.1 ^ 2 + t.2.2.2 ^ 2) = (2 * N : ZMod p))).card
      ((p : ℤ) ∣ N →
        (P2p : ℤ) = ((p : ℤ) - 1) ^ 2 * ((p : ℤ) - 2) +
          ((p : ℤ) - 1) * (1 + legendreSym p (-1))) ∧
      (¬ ((p : ℤ) ∣ N) →
        (P2p : ℤ) = ((p : ℤ) - 1) ^ 2 * ((p : ℤ) - 2) +
          ((p : ℤ) - 2 - legendreSym p (-1) - 2 * legendreSym p N)) ∧
      4 ≤ P2p) ∧
    (∀ (p : ℕ) [Fact p.Prime] (N : ℤ), 3 ≤ p →
      let Q2p : ℕ :=
        ((Finset.univ : Finset (ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2))).filter
          (fun t => IsUnit t.1 ∧ IsUnit t.2.1 ∧ t.2.2 ≠ 0 ∧
            t.1 + t.2.1 + 2 * t.2.2 ^ 2 = (2 * N : ZMod (p ^ 2)))).card
      ((p : ℤ) ∣ N →
        (Q2p : ℤ) = (p : ℤ) ^ 2 * (((p : ℤ) - 1) ^ 2 + legendreSym p N) -
          (p : ℤ) * ((p : ℤ) - 1)) ∧
      (¬ ((p : ℤ) ∣ N) →
        (Q2p : ℤ) = (p : ℤ) ^ 2 * (((p : ℤ) - 1) ^ 2 + legendreSym p N) -
          (p : ℤ) * ((p : ℤ) - 2)) ∧
      (1 : ℝ) - 1 / (((p : ℝ) - 1) ^ 2) - 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        (Q2p : ℝ) / (((p : ℝ) ^ 2) * (((p : ℝ) - 1) ^ 2))) ∧
    (∀ (P : ℕ), 3 ≤ P →
      (1 : ℝ) / 2 ≤
        ((3 : ℝ) / 2) *
          ∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime,
            ((1 : ℝ) - 1 / (((p : ℝ) - 1) ^ 2) - 1 / ((p : ℝ) * ((p : ℝ) - 1))))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · -- Part (a)
    intro p _ N hp
    intro P2p
    have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp
    let Sxy : Finset (ZMod p × ZMod p) := Finset.univ.filter (fun xy => xy.1 ≠ 0 ∧ xy.2 ≠ 0)
    have hSxy_card : (Sxy.card : ℤ) = ((p : ℤ) - 1) ^ 2 := by
      have : Sxy = (Finset.univ.erase (0 : ZMod p)) ×ˢ (Finset.univ.erase (0 : ZMod p)) := by
        ext ⟨x, y⟩; simp [Sxy]
      rw [this, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, ZMod.card]
      push_cast
      have : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      rw [this]; ring
    have hP2p_eq :
        (P2p : ℤ) =
        ((p : ℤ) - 1) ^ 2 * ((p : ℤ) - 2) +
          ((Sxy.filter (fun xy => xy.1 ^ 2 + xy.2 ^ 2 = (N : ZMod p))).card : ℤ) := by
      have hdecomp :
          P2p = ∑ xy ∈ Sxy,
            (Finset.univ.filter (fun uv : ZMod p × ZMod p =>
              uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧ uv.1 + uv.2 = 2 * ((N : ZMod p) - (xy.1 ^ 2 + xy.2 ^ 2)))).card := by
        dsimp only [P2p]
        rw [← Finset.card_sigma]
        apply Finset.card_bij (fun t _ => ⟨(t.2.2.1, t.2.2.2), (t.1, t.2.1)⟩)
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma, Sxy] at ht ⊢
          refine ⟨⟨ht.2.2.1, ht.2.2.2.1⟩, ht.1, ht.2.1, ?_⟩
          linear_combination ht.2.2.2.2
        · intro t1 _ t2 _ h
          simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at h
          exact Prod.ext h.2.1 (Prod.ext h.2.2 (Prod.ext h.1.1 h.1.2))
        · intro ⟨xy, uv⟩ h
          simp only [Finset.mem_sigma, Sxy, Finset.mem_filter, Finset.mem_univ, true_and] at h
          refine ⟨(uv.1, uv.2, xy.1, xy.2), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨h.2.1, h.2.2.1, h.1.1, h.1.2, ?_⟩
          linear_combination h.2.2.2
      rw [hdecomp]
      push_cast
      simp_rw [card_uv_sum p hp]
      have hiff : ∀ xy : ZMod p × ZMod p,
          (2 : ZMod p) * ((N : ZMod p) - (xy.1 ^ 2 + xy.2 ^ 2)) = 0 ↔
            xy.1 ^ 2 + xy.2 ^ 2 = (N : ZMod p) := by
        intro xy
        rw [mul_eq_zero]
        simp only [h2ne, false_or, sub_eq_zero, eq_comm]
      have hrew : ∀ xy ∈ Sxy,
          (if (2 : ZMod p) * ((N : ZMod p) - (xy.1 ^ 2 + xy.2 ^ 2)) = 0
           then (p : ℤ) - 1 else (p : ℤ) - 2) =
          ((p : ℤ) - 2) + if xy.1 ^ 2 + xy.2 ^ 2 = (N : ZMod p) then 1 else 0 := by
        intro xy _
        by_cases h : xy.1 ^ 2 + xy.2 ^ 2 = (N : ZMod p)
        · rw [ite_eq_left ((hiff xy).mpr h), ite_eq_left h]; ring
        · rw [ite_eq_right (mt (hiff xy).mp h), ite_eq_right h]; ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          hSxy_card, Finset.sum_boole]
    have hcase1 : (p : ℤ) ∣ N →
        (P2p : ℤ) = ((p : ℤ) - 1) ^ 2 * ((p : ℤ) - 2) +
          ((p : ℤ) - 1) * (1 + legendreSym p (-1)) := by
      intro hd
      rw [hP2p_eq]
      congr 1
      have hN0 : (N : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd N p).mpr hd
      have hbij :
          (Sxy.filter (fun xy => xy.1 ^ 2 + xy.2 ^ 2 = (N : ZMod p))).card =
          (Finset.univ.erase (0 : ZMod p)).card *
            (Finset.univ.filter (fun t : ZMod p => t ^ 2 = (-1 : ℤ))).card := by
        rw [← Finset.card_product]
        apply Finset.card_bij (fun xy _ => (xy.1, xy.2 * xy.1⁻¹))
        · intro xy hxy
          simp only [Finset.mem_filter, Sxy, Finset.mem_univ, true_and, hN0,
            Finset.mem_product, Finset.mem_erase, and_true] at hxy ⊢
          refine ⟨hxy.1.1, ?_⟩
          have : (xy.2 * xy.1⁻¹) ^ 2 = (xy.2 ^ 2) * (xy.1 ^ 2)⁻¹ := by ring
          rw [this]
          have hsq : xy.2 ^ 2 = -(xy.1 ^ 2) := by linear_combination hxy.2
          rw [hsq, neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 hxy.1.1)]
          norm_num
        · intro xy1 hxy1 xy2 hxy2 h
          simp only [Finset.mem_filter, Sxy, Finset.mem_univ, true_and] at hxy1 hxy2
          simp only [Prod.mk.injEq] at h
          ext
          · exact h.1
          · rw [h.1] at h
            have hinv : xy2.1⁻¹ ≠ 0 := inv_ne_zero hxy2.1.1
            exact mul_right_cancel₀ hinv h.2
        · intro ⟨x, t⟩ hxt
          simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_filter, true_and] at hxt
          have ht0 : t ≠ 0 := by rintro rfl; simp at hxt
          refine ⟨(x, t * x), ?_, ?_⟩
          · simp only [Finset.mem_filter, Sxy, Finset.mem_univ, true_and, hN0]
            refine ⟨⟨hxt.1, mul_ne_zero ht0 hxt.1⟩, ?_⟩
            have ht2 : t ^ 2 = -1 := by simpa using hxt.2
            linear_combination x ^ 2 * ht2
          · ext
            · rfl
            · rw [mul_assoc, mul_inv_cancel₀ hxt.1, mul_one]
      rw [hbij]
      push_cast
      have hsq1 : ((Finset.univ.filter (fun t : ZMod p => t ^ 2 = -1)).card : ℤ) =
          1 + legendreSym p (-1) := by
        simpa using card_sq_eq_int p hp (-1)
      rw [hsq1, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, ZMod.card]
      have : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      rw [this]
    have hcase2 : ¬ ((p : ℤ) ∣ N) →
        (P2p : ℤ) = ((p : ℤ) - 1) ^ 2 * ((p : ℤ) - 2) +
          ((p : ℤ) - 2 - legendreSym p (-1) - 2 * legendreSym p N) := by
      intro hnd
      rw [hP2p_eq]
      congr 1
      have hNne : (N : ZMod p) ≠ 0 := fun h => hnd ((ZMod.intCast_zmod_eq_zero_iff_dvd N p).mp h)
      let Sall := Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.1 ^ 2 + xy.2 ^ 2 = (N : ZMod p))
      let Sx0 := Sall.filter (fun xy => xy.1 = 0)
      let Sy0 := Sall.filter (fun xy => xy.2 = 0)
      have hdisj : Disjoint Sx0 Sy0 := by
        rw [Finset.disjoint_left]
        intro xy hx hy
        simp only [Sx0, Sy0, Sall, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        rw [hx.2, hy.2] at hx
        exact hNne (by simpa using hx.1.symm)
      have hcompl : Sxy.filter (fun xy => xy.1 ^ 2 + xy.2 ^ 2 = (N : ZMod p)) =
          Sall \ (Sx0 ∪ Sy0) := by
        ext xy
        simp only [Sxy, Sall, Sx0, Sy0, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff, Finset.mem_union]
        tauto
      have hsub : Sx0 ∪ Sy0 ⊆ Sall := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hcard_diff :
          ((Sxy.filter (fun xy => xy.1 ^ 2 + xy.2 ^ 2 = (N : ZMod p))).card : ℤ) =
          (Sall.card : ℤ) - (Sx0.card : ℤ) - (Sy0.card : ℤ) := by
        rw [hcompl, Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint hdisj]
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj] at hle
        omega
      have hSx0 : (Sx0.card : ℤ) = 1 + legendreSym p N := by
        have : Sx0.card = (Finset.univ.filter (fun t : ZMod p => t ^ 2 = (N : ZMod p))).card := by
          apply Finset.card_bij (fun xy _ => xy.2)
          · intro xy hxy
            simp only [Sx0, Sall, Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
            rw [hxy.2] at hxy; simpa using hxy.1
          · intro xy1 h1 xy2 h2 h
            simp only [Sx0, Finset.mem_filter] at h1 h2
            exact Prod.ext (h1.2.trans h2.2.symm) h
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            refine ⟨(0, y), ?_, rfl⟩
            simp [Sx0, Sall, hy]
        rw [this, card_sq_eq_int p hp N]
      have hSy0 : (Sy0.card : ℤ) = 1 + legendreSym p N := by
        have : Sy0.card = (Finset.univ.filter (fun t : ZMod p => t ^ 2 = (N : ZMod p))).card := by
          apply Finset.card_bij (fun xy _ => xy.1)
          · intro xy hxy
            simp only [Sy0, Sall, Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
            rw [hxy.2] at hxy; simpa using hxy.1
          · intro xy1 h1 xy2 h2 h
            simp only [Sy0, Finset.mem_filter] at h1 h2
            exact Prod.ext h (h1.2.trans h2.2.symm)
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            refine ⟨(x, 0), ?_, rfl⟩
            simp [Sy0, Sall, hx]
        rw [this, card_sq_eq_int p hp N]
      rw [hcard_diff, card_sq_add_sq_eq p hp (N : ZMod p) hNne, hSx0, hSy0]
      ring
    refine ⟨hcase1, hcase2, ?_⟩
    have h4 : (4 : ℤ) ≤ (P2p : ℤ) := by
      by_cases hd : (p : ℤ) ∣ N
      · rw [hcase1 hd]
        have hge : -1 ≤ legendreSym p (-1) := (legendreSym_bounds p (-1)).1
        nlinarith only [hp, hge]
      · rw [hcase2 hd]
        have hl1_le : legendreSym p (-1) ≤ 1 := (legendreSym_bounds p (-1)).2
        have hlN_le : legendreSym p N ≤ 1 := (legendreSym_bounds p N).2
        by_cases hp3 : p = 3
        · subst hp3
          have hleg3 : legendreSym 3 (-1) = -1 :=
            (legendreSym.eq_neg_one_iff 3).mpr not_isSquare_neg_one_mod3
          rw [hleg3]
          omega
        · have hp5 : 5 ≤ p := by
            have hprime := (Fact.out : p.Prime)
            by_contra h
            have hp4 : p = 4 := by omega
            subst hp4; norm_num at hprime
          nlinarith only [hp5, hl1_le, hlN_le]
    exact_mod_cast h4
  · -- Part (b)
    intro p _ N hp
    intro Q2p
    let f : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by norm_num)) (ZMod p)
    have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp
    let Sall := (Finset.univ : Finset (ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2))).filter
      (fun t => IsUnit t.1 ∧ IsUnit t.2.1 ∧
        t.1 + t.2.1 + 2 * t.2.2 ^ 2 = (2 * N : ZMod (p ^ 2)))
    let S0 := Sall.filter (fun t => t.2.2 = 0)
    have hQ_sub : (Q2p : ℤ) = (Sall.card : ℤ) - (S0.card : ℤ) := by
      have heq :
          (Finset.univ : Finset (ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2))).filter
            (fun t => IsUnit t.1 ∧ IsUnit t.2.1 ∧ t.2.2 ≠ 0 ∧
              t.1 + t.2.1 + 2 * t.2.2 ^ 2 = (2 * N : ZMod (p ^ 2))) =
          Sall \ S0 := by
        ext t; simp [Sall, S0]; tauto
      have hsub : S0 ⊆ Sall := Finset.filter_subset _ _
      dsimp only [Q2p]
      rw [heq, Finset.card_sdiff_of_subset hsub]
      have hle := Finset.card_le_card hsub
      omega
    have hS0_card : (S0.card : ℤ) = (p : ℤ) * (if (p : ℤ) ∣ N then (p : ℤ) - 1 else (p : ℤ) - 2) := by
      have hbij : S0.card = (Finset.univ.filter (fun uv : ZMod (p ^ 2) × ZMod (p ^ 2) =>
          IsUnit uv.1 ∧ IsUnit uv.2 ∧ uv.1 + uv.2 = (2 * N : ZMod (p ^ 2)))).card := by
        apply Finset.card_bij (fun t _ => (t.1, t.2.1))
        · intro t ht
          simp only [S0, Sall, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          rw [ht.2] at ht; simpa using ht.1
        · intro t1 h1 t2 h2 h
          simp only [S0, Finset.mem_filter] at h1 h2
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.1 (Prod.ext h.2 (h1.2.trans h2.2.symm))
        · intro uv huv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv
          refine ⟨(uv.1, uv.2, 0), ?_, rfl⟩
          simp [S0, Sall, huv]
      rw [hbij, card_uv_p2 p hp]
      have hf2N : ZMod.castHom (dvd_pow_self p (by norm_num)) (ZMod p) (2 * N : ZMod (p ^ 2)) = 0 ↔
          (p : ℤ) ∣ N := by
        have hmap : ZMod.castHom (dvd_pow_self p (by norm_num)) (ZMod p) (2 * N : ZMod (p ^ 2)) =
            (2 : ZMod p) * (N : ZMod p) := by
          rw [map_mul, map_ofNat, map_intCast]
        rw [hmap, mul_eq_zero]
        simp [h2ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      by_cases hd : (p : ℤ) ∣ N
      · rw [ite_eq_left (hf2N.mpr hd), ite_eq_left hd]
      · rw [ite_eq_right (mt hf2N.mp hd), ite_eq_right hd]
    have hSall_card : (Sall.card : ℤ) = (p : ℤ) ^ 2 * (((p : ℤ) - 1) ^ 2 + legendreSym p N) := by
      have hdecomp :
          Sall.card = ∑ m : ZMod (p ^ 2),
            (Finset.univ.filter (fun uv : ZMod (p ^ 2) × ZMod (p ^ 2) =>
              IsUnit uv.1 ∧ IsUnit uv.2 ∧
                uv.1 + uv.2 = (2 * N : ZMod (p ^ 2)) - 2 * m ^ 2)).card := by
        rw [← Finset.card_sigma]
        apply Finset.card_bij (fun t _ => ⟨t.2.2, (t.1, t.2.1)⟩)
        · intro t ht
          simp only [Sall, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at ht ⊢
          refine ⟨ht.1, ht.2.1, ?_⟩
          linear_combination ht.2.2
        · intro t1 _ t2 _ h
          simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at h
          exact Prod.ext h.2.1 (Prod.ext h.2.2 h.1)
        · intro ⟨m, uv⟩ h
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h
          refine ⟨(uv.1, uv.2, m), ?_, rfl⟩
          simp only [Sall, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨h.1, h.2.1, ?_⟩
          linear_combination h.2.2
      rw [hdecomp]
      push_cast
      simp_rw [card_uv_p2 p hp]
      have hf_eq : ∀ m : ZMod (p ^ 2),
          (f ((2 * N : ZMod (p ^ 2)) - 2 * m ^ 2) = 0) ↔ (f m) ^ 2 = (N : ZMod p) := by
        intro m
        have : f ((2 * N : ZMod (p ^ 2)) - 2 * m ^ 2) =
            (2 : ZMod p) * ((N : ZMod p) - (f m) ^ 2) := by
          rw [map_sub, map_mul, map_mul, map_pow, map_ofNat, map_intCast]; ring
        rw [this, mul_eq_zero]
        simp only [h2ne, false_or]
        rw [sub_eq_zero, eq_comm]
      have hite : ∀ m : ZMod (p ^ 2),
          (if ZMod.castHom (dvd_pow_self p (by norm_num)) (ZMod p)
                ((2 * N : ZMod (p ^ 2)) - 2 * m ^ 2) = 0
           then (p : ℤ) - 1 else (p : ℤ) - 2) =
          (if (f m) ^ 2 = (N : ZMod p) then (p : ℤ) - 1 else (p : ℤ) - 2) := by
        intro m
        by_cases h : (f m) ^ 2 = (N : ZMod p)
        · rw [ite_eq_left ((hf_eq m).mpr h), ite_eq_left h]
        · rw [ite_eq_right (mt (hf_eq m).mp h), ite_eq_right h]
      rw [← Finset.mul_sum]
      conv_lhs => arg 2; arg 2; ext m; rw [hite m]
      have hgroup :
          ∑ m : ZMod (p ^ 2), (if (f m) ^ 2 = (N : ZMod p) then (p : ℤ) - 1 else (p : ℤ) - 2) =
          ∑ y : ZMod p, ∑ m ∈ Finset.univ.filter (fun m : ZMod (p ^ 2) => f m = y),
            (if y ^ 2 = (N : ZMod p) then (p : ℤ) - 1 else (p : ℤ) - 2) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun m hm => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        rw [hm]
      rw [hgroup]
      have hinner : ∀ y : ZMod p,
          ∑ m ∈ Finset.univ.filter (fun m : ZMod (p ^ 2) => f m = y),
            (if y ^ 2 = (N : ZMod p) then (p : ℤ) - 1 else (p : ℤ) - 2) =
          (p : ℤ) * (if y ^ 2 = (N : ZMod p) then (p : ℤ) - 1 else (p : ℤ) - 2) := by
        intro y
        rw [Finset.sum_const, nsmul_eq_mul]
        have := zmod_p2_lift_card p y
        change ((Finset.univ.filter (fun m : ZMod (p ^ 2) => f m = y)).card : ℤ) * _ = _
        rw [this]
      simp_rw [hinner]
      rw [← Finset.mul_sum]
      have hrew : ∀ y : ZMod p,
          (if y ^ 2 = (N : ZMod p) then (p : ℤ) - 1 else (p : ℤ) - 2) =
          ((p : ℤ) - 2) + (if y ^ 2 = (N : ZMod p) then 1 else 0) := by
        intro y; split_ifs <;> ring
      simp_rw [hrew]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
          Finset.sum_boole]
      have hsq : ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = (N : ZMod p))).card : ℤ) =
          1 + legendreSym p N := card_sq_eq_int p hp N
      rw [hsq]
      ring
    have hcase1 : (p : ℤ) ∣ N →
        (Q2p : ℤ) = (p : ℤ) ^ 2 * (((p : ℤ) - 1) ^ 2 + legendreSym p N) -
          (p : ℤ) * ((p : ℤ) - 1) := by
      intro hd; rw [hQ_sub, hSall_card, hS0_card, ite_eq_left hd]
    have hcase2 : ¬ ((p : ℤ) ∣ N) →
        (Q2p : ℤ) = (p : ℤ) ^ 2 * (((p : ℤ) - 1) ^ 2 + legendreSym p N) -
          (p : ℤ) * ((p : ℤ) - 2) := by
      intro hnd; rw [hQ_sub, hSall_card, hS0_card, ite_eq_right hnd]
    refine ⟨hcase1, hcase2, ?_⟩
    have hQ_ge : (p : ℤ) ^ 2 * (((p : ℤ) - 1) ^ 2 - 1) - (p : ℤ) * ((p : ℤ) - 1) ≤ (Q2p : ℤ) := by
      have hge : -1 ≤ legendreSym p N := (legendreSym_bounds p N).1
      by_cases hd : (p : ℤ) ∣ N
      · rw [hcase1 hd]; nlinarith only [hp, hge]
      · rw [hcase2 hd]; nlinarith only [hp, hge]
    have hQ_ge_R : (p : ℝ) ^ 2 * (((p : ℝ) - 1) ^ 2 - 1) - (p : ℝ) * ((p : ℝ) - 1) ≤ (Q2p : ℝ) := by
      exact_mod_cast hQ_ge
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hden : 0 < (p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2 :=
      mul_pos (pow_pos (by linarith) 2) (pow_pos (by linarith) 2)
    rw [le_div_iff₀ hden]
    calc ((1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 - 1 / ((p : ℝ) * ((p : ℝ) - 1))) *
          ((p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2)
        = (p : ℝ) ^ 2 * (((p : ℝ) - 1) ^ 2 - 1) - (p : ℝ) * ((p : ℝ) - 1) := by
            field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
      _ ≤ (Q2p : ℝ) := hQ_ge_R
  · -- Part (c)
    intro P hP
    let f : ℕ → ℝ := fun p => 1 / (((p : ℝ) - 1) ^ 2) + 1 / ((p : ℝ) * ((p : ℝ) - 1))
    have hsplit :
        (Finset.Icc 3 P).filter Nat.Prime =
          insert 3 ((Finset.Icc 5 P).filter Nat.Prime) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · intro ⟨⟨h3, hle⟩, hp⟩
        by_cases h : p = 3
        · exact Or.inl h
        · right
          have hp5 : 5 ≤ p := by
            by_contra hc
            have hp4 : p = 4 := by omega
            subst hp4; norm_num at hp
          exact ⟨⟨hp5, hle⟩, hp⟩
      · rintro (rfl | ⟨⟨h5, hle⟩, hp⟩)
        · exact ⟨⟨le_rfl, hP⟩, by norm_num⟩
        · exact ⟨⟨by omega, hle⟩, hp⟩
    have h3not : (3 : ℕ) ∉ (Finset.Icc 5 P).filter Nat.Prime := by simp
    have hprod_split :
        ∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime,
          ((1 : ℝ) - 1 / (((p : ℝ) - 1) ^ 2) - 1 / ((p : ℝ) * ((p : ℝ) - 1))) =
        (7 / 12 : ℝ) * ∏ p ∈ (Finset.Icc 5 P).filter Nat.Prime, (1 - f p) := by
      rw [hsplit, Finset.prod_insert h3not]
      congr 1
      · norm_num
      · refine Finset.prod_congr rfl fun p _ => by simp only [f]; ring
    rw [hprod_split]
    let S5 := (Finset.Icc 5 P).filter Nat.Prime
    have hW : 1 - ∑ p ∈ S5, f p ≤ ∏ p ∈ S5, (1 - f p) := by
      apply weierstrass_prod_ge
      · intro p hp
        simp only [S5, Finset.mem_filter, Finset.mem_Icc] at hp
        have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.1
        dsimp only [f]
        have hp1 : 0 < (p : ℝ) - 1 := by linarith
        positivity
      · intro p hp
        simp only [S5, Finset.mem_filter, Finset.mem_Icc] at hp
        have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.1
        dsimp only [f]
        have h1 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 16 := by
          apply one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hpR])
        have h2 : 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / 20 := by
          apply one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hpR])
        linarith
    have htel_pt : ∀ p ∈ S5, f p ≤ 1 / ((p : ℝ) - 2) - 1 / (p : ℝ) := by
      intro p hp
      simp only [S5, Finset.mem_filter, Finset.mem_Icc] at hp
      have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.1
      dsimp only [f]
      have h1 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / (((p : ℝ) - 2) * ((p : ℝ) - 1)) := by
        apply one_div_le_one_div_of_le (by nlinarith only [hpR]) (by nlinarith only [hpR])
      have h2 : 1 / (((p : ℝ) - 2) * ((p : ℝ) - 1)) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) =
          1 / ((p : ℝ) - 2) - 1 / (p : ℝ) := by
        field_simp [show (p : ℝ) - 2 ≠ 0 by linarith,
                    show (p : ℝ) - 1 ≠ 0 by linarith,
                    show (p : ℝ) ≠ 0 by linarith]
        ring
      linarith
    have hsum_le : ∑ p ∈ S5, f p ≤ 1 / 3 := by
      have hS5_sub : S5 ⊆ (Finset.Icc 1 P).image (fun m => 2 * m + 3) := by
        intro p hp
        simp only [S5, Finset.mem_filter, Finset.mem_Icc] at hp
        have hodd : p % 2 = 1 := hp.2.eq_two_or_odd.resolve_left (by omega)
        refine Finset.mem_image.mpr ⟨(p - 3) / 2, ?_, by omega⟩
        simp only [Finset.mem_Icc]
        omega
      calc ∑ p ∈ S5, f p
          ≤ ∑ p ∈ S5, (1 / ((p : ℝ) - 2) - 1 / (p : ℝ)) := Finset.sum_le_sum htel_pt
        _ ≤ ∑ p ∈ (Finset.Icc 1 P).image (fun m : ℕ => 2 * m + 3),
              (1 / ((p : ℝ) - 2) - 1 / (p : ℝ)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hS5_sub
            intro p hp _
            simp only [Finset.mem_image, Finset.mem_Icc] at hp
            rcases hp with ⟨m, ⟨hm1, _⟩, rfl⟩
            have hpR : (5 : ℝ) ≤ ((2 * m + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ 2 * m + 3)
            have : 1 / (((2 * m + 3 : ℕ) : ℝ)) ≤ 1 / (((2 * m + 3 : ℕ) : ℝ) - 2) := by
              apply one_div_le_one_div_of_le (by linarith) (by linarith)
            linarith
        _ = ∑ m ∈ Finset.Icc 1 P,
              (1 / ((2 * (m : ℝ) + 1)) - 1 / ((2 * (m : ℝ) + 3))) := by
            rw [Finset.sum_image (by intro a _ b _ h; dsimp only at h; omega)]
            refine Finset.sum_congr rfl fun m _ => ?_
            push_cast; ring
        _ = 1 / 3 - 1 / (2 * (P : ℝ) + 3) := by
            clear hS5_sub S5 hW htel_pt hprod_split h3not hsplit f
            induction P, hP using Nat.le_induction with
            | base =>
              have : Finset.Icc 1 3 = {1, 2, 3} := by decide
              rw [this]; norm_num
            | succ k hk ih =>
              rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
              push_cast; ring
        _ ≤ 1 / 3 := by
            have : (0 : ℝ) < 1 / (2 * (P : ℝ) + 3) := by positivity
            linarith
    have hprod_ge : (2 / 3 : ℝ) ≤ ∏ p ∈ S5, (1 - f p) := by linarith
    nlinarith only [hprod_ge]
