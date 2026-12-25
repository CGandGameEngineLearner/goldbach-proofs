import Mathlib

namespace CollatzImageActualMinimaAux

private abbrev cT : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
private abbrev cV : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => cT y) k
private abbrev cJ : ℕ → ℕ → ℕ := fun t x => ((Finset.range t).filter (fun i => cV i x % 2 = 1)).card
private abbrev cI : ℕ → ℕ → Finset ℕ := fun n b => Finset.Ico b (b + 2 ^ n)
private noncomputable abbrev cd : ℕ → ℕ → ℝ := fun j x => (3 : ℝ) ^ cJ j x / 2 ^ j
private noncomputable abbrev cA : ℕ → ℕ := fun n => ⌈(151 / 100 : ℝ) * n⌉₊
private noncomputable abbrev cc : ℝ := Real.log (607 / 393) / Real.log 3
private noncomputable abbrev cν : ℕ → ℕ → ℝ := fun n x =>
  (Finset.range (cA n - n + 1)).inf' (by simp) (fun i => cd (n + i) x)
private noncomputable abbrev cv : ℕ → ℕ → ℕ := fun n x =>
  (Finset.range (cA n + 1)).inf' (by simp) (fun j => cV j x)
private noncomputable abbrev cμ (n x : ℕ) : ℝ :=
  (Finset.range (cA n + 1)).inf' (by simp) (fun j => cd j x)

private lemma cT_def (x : ℕ) : cT x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2 := rfl
private lemma cV_zero (x : ℕ) : cV 0 x = x := rfl
private lemma cV_succ (k x : ℕ) : cV (k + 1) x = cT (cV k x) := rfl

private lemma cT_even {x : ℕ} (h : x % 2 = 0) : cT x = x / 2 := by
  rw [cT_def, ite_eq_left h]

private lemma cT_odd {x : ℕ} (h : x % 2 = 1) : cT x = (3 * x + 1) / 2 := by
  rw [cT_def, ite_eq_right (by omega)]

private lemma cJ_eq_sum (t x : ℕ) :
    cJ t x = ∑ i ∈ Finset.range t, (if cV i x % 2 = 1 then 1 else 0) := by
  dsimp only [cJ]
  rw [Finset.card_filter]

private lemma cJ_succ (t x : ℕ) :
    cJ (t + 1) x = cJ t x + (if cV t x % 2 = 1 then 1 else 0) := by
  rw [cJ_eq_sum, cJ_eq_sum, Finset.sum_range_succ]

private lemma cJ_succ_odd {t x : ℕ} (h : cV t x % 2 = 1) : cJ (t + 1) x = cJ t x + 1 := by
  rw [cJ_succ, ite_eq_left h]

private lemma cJ_succ_even {t x : ℕ} (h : cV t x % 2 = 0) : cJ (t + 1) x = cJ t x := by
  have h' : ¬ (cV t x % 2 = 1) := by omega
  rw [cJ_succ, ite_eq_right h']
  exact add_zero _

private lemma cJ_zero (x : ℕ) : cJ 0 x = 0 := by
  rw [cJ_eq_sum]
  simp

private lemma cd_zero (x : ℕ) : cd 0 x = 1 := by
  dsimp only [cd]
  rw [cJ_zero]
  simp

private lemma cd_pos (j x : ℕ) : 0 < cd j x := by
  dsimp only [cd]
  positivity

private lemma cd_ne_zero (j x : ℕ) : cd j x ≠ 0 := ne_of_gt (cd_pos j x)

private lemma cd_succ_even {j x : ℕ} (h : cV j x % 2 = 0) : cd (j + 1) x = cd j x / 2 := by
  dsimp only [cd]
  rw [cJ_succ_even h, pow_succ]
  ring

private lemma cd_succ_odd {j x : ℕ} (h : cV j x % 2 = 1) : cd (j + 1) x = 3 * cd j x / 2 := by
  dsimp only [cd]
  rw [cJ_succ_odd h, pow_succ]
  field_simp
  rw [pow_succ]

private noncomputable def cS (j x : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, (if cV i x % 2 = 1 then 1 / (3 * cd i x) else 0)

private lemma cS_succ_odd {j x : ℕ} (h : cV j x % 2 = 1) :
    cS (j + 1) x = cS j x + 1 / (3 * cd j x) := by
  dsimp only [cS]
  rw [Finset.sum_range_succ, ite_eq_left h]

private lemma cS_succ_even {j x : ℕ} (h : cV j x % 2 = 0) :
    cS (j + 1) x = cS j x := by
  have h' : ¬ (cV j x % 2 = 1) := by omega
  dsimp only [cS]
  rw [Finset.sum_range_succ, ite_eq_right h', add_zero]

private lemma expansion (j x : ℕ) :
    (cV j x : ℝ) / cd j x = (x : ℝ) + cS j x := by
  induction j with
  | zero =>
      rw [cV_zero, cd_zero, cS]
      simp
  | succ j ih =>
      by_cases h : cV j x % 2 = 1
      · have hV : cV (j + 1) x = (3 * cV j x + 1) / 2 := by
          rw [cV_succ, cT_odd h]
        have hd : cd (j + 1) x = 3 * cd j x / 2 := cd_succ_odd h
        have hS : cS (j + 1) x = cS j x + 1 / (3 * cd j x) := cS_succ_odd h
        have hcast : (((3 * cV j x + 1) / 2 : ℕ) : ℝ) = (3 * (cV j x : ℝ) + 1) / 2 := by
          have hdvd : 2 ∣ 3 * cV j x + 1 := Nat.dvd_of_mod_eq_zero (by omega)
          rw [Nat.cast_div hdvd (by norm_num : ((2 : ℕ) : ℝ) ≠ 0)]
          push_cast
          ring
        have hne : cd j x ≠ 0 := cd_ne_zero j x
        rw [hV, hd, hS, hcast, ← add_assoc, ← ih]
        field_simp
      · have h0 : cV j x % 2 = 0 := by omega
        have hV : cV (j + 1) x = cV j x / 2 := by
          rw [cV_succ, cT_even h0]
        have hd : cd (j + 1) x = cd j x / 2 := cd_succ_even h0
        have hS : cS (j + 1) x = cS j x := cS_succ_even h0
        have hcast : ((cV j x / 2 : ℕ) : ℝ) = (cV j x : ℝ) / 2 := by
          rw [Nat.cast_div (Nat.dvd_of_mod_eq_zero h0) (by norm_num : ((2 : ℕ) : ℝ) ≠ 0)]
          norm_num
        have hne : cd j x ≠ 0 := cd_ne_zero j x
        rw [hV, hd, hS, hcast, ← ih]
        field_simp

private lemma mu_mem (n x : ℕ) :
    ∃ j0 ∈ Finset.range (cA n + 1), cμ n x = cd j0 x := by
  obtain ⟨j0, hj0, h⟩ := Finset.exists_mem_eq_inf' (s := Finset.range (cA n + 1))
    (f := fun j => cd j x) (by simp)
  exact ⟨j0, hj0, h⟩

private lemma mu_pos (n x : ℕ) : 0 < cμ n x := by
  obtain ⟨j0, -, h⟩ := mu_mem n x
  rw [h]
  exact cd_pos j0 x

private lemma mu_nonneg (n x : ℕ) : 0 ≤ cμ n x := le_of_lt (mu_pos n x)

private lemma mu_le_one (n x : ℕ) : cμ n x ≤ 1 := by
  have h0 : 0 ∈ Finset.range (cA n + 1) := by simp
  calc cμ n x ≤ cd 0 x := Finset.inf'_le (fun j => cd j x) h0
    _ = 1 := cd_zero x

private lemma cnu_pos (n x : ℕ) : 0 < cν n x := by
  obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_inf' (s := Finset.range (cA n - n + 1))
    (f := fun i => cd (n + i) x) (by simp)
  rw [show cν n x = cd (n + i) x from h]
  exact cd_pos (n + i) x

private lemma cnu_nonneg (n x : ℕ) : 0 ≤ cν n x := le_of_lt (cnu_pos n x)

private lemma le_cA (n : ℕ) : n ≤ cA n := by
  have h1 : (n : ℝ) ≤ (151 / 100 : ℝ) * n := by
    have hn : (0:ℝ) ≤ (n:ℝ) := by positivity
    nlinarith
  have h2 : (151 / 100 : ℝ) * n ≤ (cA n : ℝ) := Nat.le_ceil _
  have h3 : (n:ℝ) ≤ (cA n : ℝ) := le_trans h1 h2
  exact_mod_cast h3

private lemma mu_le_nu (n x : ℕ) : cμ n x ≤ cν n x := by
  refine Finset.le_inf' (by simp) (fun i => cd (n + i) x) ?_
  intro i hi
  apply Finset.inf'_le
  simp only [Finset.mem_range] at hi ⊢
  have hn : n ≤ cA n := le_cA n
  omega

private lemma cv_le_mu (n x : ℕ) (hx : 0 < x) :
    (cv n x : ℝ) ≤ cμ n x * x + cA n / 3 := by
  obtain ⟨j0, hj0, hjeq⟩ := mu_mem n x
  have hle : cv n x ≤ cV j0 x := Finset.inf'_le (fun j => cV j x) hj0
  have hcast : (cv n x : ℝ) ≤ (cV j0 x : ℝ) := by exact_mod_cast hle
  have hμpos : 0 < cμ n x := mu_pos n x
  have hμne : cμ n x ≠ 0 := ne_of_gt hμpos
  have hexp := expansion j0 x
  rw [← hjeq] at hexp
  have hmul : (cV j0 x : ℝ) = cμ n x * ((x:ℝ) + cS j0 x) := by
    rw [← hexp]
    field_simp
  have hj0le : j0 ≤ cA n := by
    simp only [Finset.mem_range] at hj0; omega
  have hSbound : cS j0 x ≤ (j0:ℝ) * (1 / (3 * cμ n x)) := by
    dsimp only [cS]
    calc ∑ i ∈ Finset.range j0, (if cV i x % 2 = 1 then 1 / (3 * cd i x) else 0)
        ≤ ∑ _i ∈ Finset.range j0, (1 / (3 * cμ n x)) := by
          apply Finset.sum_le_sum
          intro i hi
          have himem : i ∈ Finset.range (cA n + 1) := by
            simp only [Finset.mem_range] at hi ⊢; omega
          have hμle : cμ n x ≤ cd i x := Finset.inf'_le (fun j => cd j x) himem
          by_cases hpar : cV i x % 2 = 1
          · rw [ite_eq_left hpar]
            apply one_div_le_one_div_of_le
            · positivity
            · nlinarith [hμle]
          · rw [ite_eq_right hpar]
            positivity
      _ = (j0:ℝ) * (1 / (3 * cμ n x)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hbound : (cV j0 x : ℝ) ≤ cμ n x * x + (j0:ℝ)/3 := by
    rw [hmul, mul_add]
    have h1 : cμ n x * cS j0 x ≤ cμ n x * ((j0:ℝ) * (1 / (3 * cμ n x))) :=
      mul_le_mul_of_nonneg_left hSbound (le_of_lt hμpos)
    have h2 : cμ n x * ((j0:ℝ) * (1 / (3 * cμ n x))) = (j0:ℝ)/3 := by
      field_simp
    linarith [h1, h2]
  have h3 : (j0:ℝ) ≤ cA n := by exact_mod_cast hj0le
  have hxr : (0:ℝ) ≤ x := by positivity
  calc (cv n x : ℝ) ≤ (cV j0 x : ℝ) := hcast
    _ ≤ cμ n x * x + (j0:ℝ)/3 := hbound
    _ ≤ cμ n x * x + cA n / 3 := by nlinarith [h3, hμpos, hxr]

private lemma cc_pos : 0 < cc := by
  rw [cc]
  apply div_pos
  · exact Real.log_pos (by norm_num)
  · exact Real.log_pos (by norm_num)

private lemma cc_lt : cc < 396 / 1000 := by
  rw [cc, div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 3))]
  rw [← Real.log_rpow (show (0:ℝ) < 3 by norm_num) ((396/1000 : ℝ))]
  apply (Real.log_lt_log_iff (by norm_num : (0:ℝ) < 607/393) (Real.rpow_pos_of_pos (by norm_num) _)).mpr
  have h2 : ((3:ℝ) ^ (396/1000 : ℝ)) ^ (250:ℕ) = (3:ℝ)^(99:ℕ) := by
    have h1 : ((3:ℝ) ^ (396/1000 : ℝ)) ^ (250:ℕ)
        = (3:ℝ) ^ ((396/1000 : ℝ) * ((250:ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast]
      exact (Real.rpow_mul (by norm_num : (0:ℝ) ≤ 3) (396/1000 : ℝ) ((250:ℕ) : ℝ)).symm
    rw [h1]
    norm_num
  apply lt_of_pow_lt_pow_left₀ 250 (by positivity)
  rw [h2]
  rw [div_pow, div_lt_iff₀ (by positivity : (0:ℝ) < (393:ℝ)^250)]
  have hnat : (607:ℕ)^250 < 393^250 * 3^99 := by decide
  change ((↑(607:ℕ) : ℝ) ^ 250) < (↑(3:ℕ) : ℝ) ^ 99 * (↑(393:ℕ) : ℝ) ^ 250
  rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_lt]
  rw [mul_comm (3 ^ 99 : ℕ)]
  exact hnat

private lemma mu_rpow_le_nu (n x : ℕ) :
    (cμ n x) ^ (396 / 1000 : ℝ) ≤ (cν n x) ^ cc := by
  have hμpos : 0 < cμ n x := mu_pos n x
  have hνpos : 0 < cν n x := cnu_pos n x
  have hμleν : cμ n x ≤ cν n x := mu_le_nu n x
  have hμle1 : cμ n x ≤ 1 := mu_le_one n x
  by_cases hν : cν n x ≤ 1
  · calc (cμ n x) ^ (396/1000 : ℝ) ≤ (cν n x) ^ (396/1000 : ℝ) :=
          Real.rpow_le_rpow (le_of_lt hμpos) hμleν (by norm_num)
      _ ≤ (cν n x) ^ cc :=
          Real.rpow_le_rpow_of_exponent_ge hνpos hν (le_of_lt cc_lt)
  · have hν1 : 1 < cν n x := lt_of_not_ge hν
    calc (cμ n x) ^ (396/1000 : ℝ) ≤ 1 ^ (396/1000 : ℝ) :=
          Real.rpow_le_rpow (le_of_lt hμpos) hμle1 (by norm_num)
      _ = 1 := Real.one_rpow _
      _ ≤ (cν n x) ^ cc := by
          have h := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) (le_of_lt hν1) (le_of_lt cc_pos)
          simpa using h

private lemma term_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    b ^ (-(396 / 1000 : ℝ)) ≤ a ^ (-(396 / 1000 : ℝ)) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [Real.rpow_neg (le_of_lt ha), Real.rpow_neg (le_of_lt hb)]
  apply inv_anti₀
  · exact Real.rpow_pos_of_pos ha _
  · exact Real.rpow_le_rpow (le_of_lt ha) hab (by norm_num)

private lemma two_pow_q_ge : (4/3 : ℝ) ≤ (2:ℝ) ^ (604 / 1000 : ℝ) := by
  have h1 : ((4:ℝ)/3)^2 ≤ 2 := by norm_num
  have h2 : (4/3:ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le h1
  have h3 : Real.sqrt 2 = (2:ℝ) ^ (1/2 : ℝ) := Real.sqrt_eq_rpow 2
  have h4 : (2:ℝ) ^ (1/2 : ℝ) ≤ (2:ℝ) ^ (604/1000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (1/2 : ℝ) ≤ 604/1000)
  linarith

private lemma tail_bound (n : ℕ) :
    ∑ i ∈ Finset.range (2 ^ n), ((2 ^ n + i + 1 : ℕ) : ℝ) ^ (-(396 / 1000 : ℝ))
      ≤ (2:ℝ) ^ ((604 / 1000 : ℝ) * n) := by
  have hterm : ∀ i ∈ Finset.range (2 ^ n),
      ((2 ^ n + i + 1 : ℕ) : ℝ) ^ (-(396 / 1000 : ℝ))
        ≤ ((2 ^ n : ℕ) : ℝ) ^ (-(396 / 1000 : ℝ)) := by
    intro i hi
    simp only [Finset.mem_range] at hi
    apply term_le (by positivity)
    push_cast
    have : (0:ℝ) ≤ (i:ℝ) := by positivity
    linarith
  calc ∑ i ∈ Finset.range (2 ^ n), ((2 ^ n + i + 1 : ℕ) : ℝ) ^ (-(396 / 1000 : ℝ))
      ≤ ∑ _i ∈ Finset.range (2 ^ n), ((2 ^ n : ℕ) : ℝ) ^ (-(396 / 1000 : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = ((2 ^ n : ℕ) : ℝ) * ((2 ^ n : ℕ) : ℝ) ^ (-(396 / 1000 : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (2:ℝ) ^ ((604 / 1000 : ℝ) * n) := by
        have hcast : ((2 ^ n : ℕ) : ℝ) = (2:ℝ) ^ n := by push_cast; ring
        rw [hcast, ← Real.rpow_natCast (2:ℝ) n]
        rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) ((n:ℝ)) (-(396/1000 : ℝ))]
        rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
        congr 1
        ring

private lemma dyadic_sum_le (n : ℕ) :
    ∑ i ∈ Finset.range (2 ^ n), (((i + 1 : ℕ)) : ℝ) ^ (-(396 / 1000 : ℝ))
      ≤ 3 * (2:ℝ) ^ ((604 / 1000 : ℝ) * n) := by
  induction n with
  | zero =>
      norm_num
  | succ n ih =>
      have hpow : (2:ℕ) ^ (n+1) = 2^n + 2^n := by rw [pow_succ]; ring
      rw [hpow, Finset.sum_range_add]
      have htail := tail_bound n
      have hqadd :
          (2:ℝ) ^ ((604 / 1000 : ℝ) * ((n+1 : ℕ) : ℝ))
            = (2:ℝ) ^ ((604 / 1000 : ℝ) * n) * (2:ℝ) ^ (604 / 1000 : ℝ) := by
        rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
        congr 1
        push_cast
        ring
      have h2q := two_pow_q_ge
      have hpos : (0:ℝ) < (2:ℝ) ^ ((604 / 1000 : ℝ) * n) := Real.rpow_pos_of_pos (by norm_num) _
      have hstep : 3 * (2:ℝ) ^ ((604/1000:ℝ) * n) + (2:ℝ) ^ ((604/1000:ℝ) * n)
          ≤ 3 * (2:ℝ) ^ ((604/1000:ℝ) * ((n+1 : ℕ) : ℝ)) := by
        rw [hqadd]
        have : (4:ℝ) ≤ 3 * (2:ℝ) ^ (604/1000:ℝ) := by linarith
        nlinarith [hpos, this]
      calc ∑ i ∈ Finset.range (2 ^ n), ((i + 1 : ℕ) : ℝ) ^ (-(396 / 1000 : ℝ))
            + ∑ i ∈ Finset.range (2 ^ n), ((2 ^ n + i + 1 : ℕ) : ℝ) ^ (-(396 / 1000 : ℝ))
          ≤ 3 * (2:ℝ) ^ ((604 / 1000 : ℝ) * n) + (2:ℝ) ^ ((604 / 1000 : ℝ) * n) :=
              (add_le_add ih htail)
        _ ≤ 3 * (2:ℝ) ^ ((604 / 1000 : ℝ) * ((n+1 : ℕ) : ℝ)) := hstep

private lemma interval_sum_le (n b : ℕ) :
    ∑ x ∈ (cI n b).filter (fun x => 0 < x), (x : ℝ) ^ (-(396/1000 : ℝ))
      ≤ ∑ i ∈ Finset.range (2 ^ n), (((i + 1 : ℕ)) : ℝ) ^ (-(396/1000 : ℝ)) := by
  by_cases hb : b = 0
  · subst hb
    have hset : (cI n 0).filter (fun x => 0 < x) = Finset.Ico 1 (2 ^ n) := by
      have hcI : cI n 0 = Finset.Ico 0 (0 + 2 ^ n) := rfl
      rw [hcI]
      ext x
      simp only [Finset.mem_filter, Finset.mem_Ico, zero_add]
      omega
    rw [hset]
    have hsub : Finset.Ico 1 (2 ^ n) ⊆ Finset.Ico 1 (2 ^ n + 1) := by
      intro x hx; simp only [Finset.mem_Ico] at hx ⊢; omega
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_).trans_eq ?_
    · intro x _ _; positivity
    · rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      apply Finset.sum_congr rfl
      intro i _
      rw [show 1 + i = i + 1 by omega]
  · have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb
    have hset : (cI n b).filter (fun x => 0 < x) = Finset.Ico b (b + 2 ^ n) := by
      have hcI : cI n b = Finset.Ico b (b + 2 ^ n) := rfl
      rw [hcI]
      ext x
      simp only [Finset.mem_filter, Finset.mem_Ico]
      constructor
      · intro h; exact h.1
      · intro h; exact ⟨h, by omega⟩
    rw [hset, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    apply Finset.sum_le_sum
    intro i hi
    simp only [Finset.mem_range] at hi
    apply term_le (by positivity)
    push_cast
    have hbR : (1:ℝ) ≤ (b:ℝ) := by exact_mod_cast hb1
    linarith

private theorem main_claim :
    ∃ C : ℝ, 0 < C ∧ ∀ n b : ℕ,
      (∑ x ∈ (cI n b).filter (fun x => 0 < x), ((cv n x : ℝ) / x) ^ (396 / 1000 : ℝ))
        ≤ (∑ x ∈ cI n b, (cν n x) ^ cc)
          + C * ((n : ℝ) + 1) ^ (396 / 1000 : ℝ) * (2 : ℝ) ^ ((604 / 1000 : ℝ) * n) := by
  classical
  refine ⟨3, by norm_num, ?_⟩
  intro n b
  have hp0 : (0:ℝ) ≤ (396 / 1000 : ℝ) := by norm_num
  have hp1 : (396 / 1000 : ℝ) ≤ 1 := by norm_num
  have hpt : ∀ x ∈ (cI n b).filter (fun x => 0 < x),
      ((cv n x : ℝ) / x) ^ (396 / 1000 : ℝ)
        ≤ (cν n x) ^ cc + (cA n / 3 : ℝ) ^ (396 / 1000 : ℝ) * (x : ℝ) ^ (-(396 / 1000 : ℝ)) := by
    intro x hx
    have hxpos : 0 < x := (Finset.mem_filter.mp hx).2
    have hxr : (0:ℝ) < (x:ℝ) := by exact_mod_cast hxpos
    have h1 : (cv n x : ℝ) ≤ cμ n x * x + cA n / 3 := cv_le_mu n x hxpos
    have h2 : (cv n x : ℝ) / x ≤ cμ n x + (cA n / 3) / x := by
      rw [div_le_iff₀ hxr]
      have heq : (cμ n x + (cA n / 3) / x) * x = cμ n x * x + cA n / 3 := by
        field_simp
      linarith [h1, heq]
    have h3 : (0:ℝ) ≤ cμ n x := mu_nonneg n x
    have h4 : (0:ℝ) ≤ (cA n / 3) / x := by positivity
    have hsub := Real.rpow_add_le_add_rpow h3 h4 hp0 hp1
    have h5 : (cμ n x) ^ (396 / 1000 : ℝ) ≤ (cν n x) ^ cc := mu_rpow_le_nu n x
    have h6 : ((cA n / 3 : ℝ) / x) ^ (396 / 1000 : ℝ)
        = (cA n / 3 : ℝ) ^ (396 / 1000 : ℝ) * (x : ℝ) ^ (-(396 / 1000 : ℝ)) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity)]
      rw [Real.inv_rpow (le_of_lt hxr), ← Real.rpow_neg (le_of_lt hxr)]
    calc ((cv n x : ℝ) / x) ^ (396 / 1000 : ℝ)
        ≤ (cμ n x + (cA n / 3) / x) ^ (396 / 1000 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h2 hp0
      _ ≤ (cμ n x) ^ (396 / 1000 : ℝ) + ((cA n / 3 : ℝ) / x) ^ (396 / 1000 : ℝ) := hsub
      _ ≤ (cν n x) ^ cc + (cA n / 3 : ℝ) ^ (396 / 1000 : ℝ) * (x : ℝ) ^ (-(396 / 1000 : ℝ)) := by
          rw [← h6]; linarith [h5]
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib] at hsum
  have hfac : ∑ x ∈ (cI n b).filter (fun x => 0 < x),
        (cA n / 3 : ℝ) ^ (396 / 1000 : ℝ) * (x : ℝ) ^ (-(396 / 1000 : ℝ))
      = (cA n / 3 : ℝ) ^ (396 / 1000 : ℝ) *
        ∑ x ∈ (cI n b).filter (fun x => 0 < x), (x : ℝ) ^ (-(396 / 1000 : ℝ)) := by
    rw [Finset.mul_sum]
  rw [hfac] at hsum
  have hν : ∑ x ∈ (cI n b).filter (fun x => 0 < x), (cν n x) ^ cc
      ≤ ∑ x ∈ cI n b, (cν n x) ^ cc := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.filter_subset _ _
    · intro x _ _
      exact Real.rpow_nonneg (cnu_nonneg n x) _
  have hsum2 : (cA n / 3 : ℝ) ^ (396 / 1000 : ℝ) *
        ∑ x ∈ (cI n b).filter (fun x => 0 < x), (x : ℝ) ^ (-(396 / 1000 : ℝ))
      ≤ (cA n / 3 : ℝ) ^ (396 / 1000 : ℝ) * (3 * (2:ℝ) ^ ((604 / 1000 : ℝ) * n)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (interval_sum_le n b).trans (dyadic_sum_le n)
  have hA : (cA n / 3 : ℝ) ^ (396 / 1000 : ℝ) ≤ ((n : ℝ) + 1) ^ (396 / 1000 : ℝ) := by
    apply Real.rpow_le_rpow
    · positivity
    · have hc := Nat.ceil_lt_add_one (a := (151 / 100 : ℝ) * n) (by positivity)
      have hn : (0:ℝ) ≤ n := by positivity
      nlinarith
    · exact hp0
  have hnonneg : (0:ℝ) ≤ 3 * (2:ℝ) ^ ((604 / 1000 : ℝ) * n) := by positivity
  have h3 : (cA n / 3 : ℝ) ^ (396 / 1000 : ℝ) * (3 * (2:ℝ) ^ ((604 / 1000 : ℝ) * n))
      ≤ ((n : ℝ) + 1) ^ (396 / 1000 : ℝ) * (3 * (2:ℝ) ^ ((604 / 1000 : ℝ) * n)) :=
    mul_le_mul_of_nonneg_right hA hnonneg
  calc (∑ x ∈ (cI n b).filter (fun x => 0 < x), ((cv n x : ℝ) / x) ^ (396 / 1000 : ℝ))
      ≤ (∑ x ∈ (cI n b).filter (fun x => 0 < x), (cν n x) ^ cc)
          + (cA n / 3 : ℝ) ^ (396 / 1000 : ℝ)
            * ∑ x ∈ (cI n b).filter (fun x => 0 < x), (x : ℝ) ^ (-(396 / 1000 : ℝ)) := hsum
    _ ≤ (∑ x ∈ cI n b, (cν n x) ^ cc)
          + (cA n / 3 : ℝ) ^ (396 / 1000 : ℝ) * (3 * (2:ℝ) ^ ((604 / 1000 : ℝ) * n)) := by
        linarith [hν, hsum2]
    _ ≤ (∑ x ∈ cI n b, (cν n x) ^ cc)
          + ((n : ℝ) + 1) ^ (396 / 1000 : ℝ) * (3 * (2:ℝ) ^ ((604 / 1000 : ℝ) * n)) := by
        linarith [h3]
    _ = (∑ x ∈ cI n b, (cν n x) ^ cc)
          + 3 * ((n : ℝ) + 1) ^ (396 / 1000 : ℝ) * (2:ℝ) ^ ((604 / 1000 : ℝ) * n) := by
        ring

end CollatzImageActualMinimaAux


theorem Conjectures.Collatz.ImageActualMinima : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let J : ℕ → ℕ → ℕ := fun t x => ((Finset.range t).filter (fun i => V i x % 2 = 1)).card; let I : ℕ → ℕ → Finset ℕ := fun n b => Finset.Ico b (b + 2 ^ n); let d : ℕ → ℕ → ℝ := fun j x => (3 : ℝ) ^ J j x / 2 ^ j; let A : ℕ → ℕ := fun n => ⌈(151 / 100 : ℝ) * n⌉₊; let c : ℝ := Real.log (607 / 393) / Real.log 3; let ν : ℕ → ℕ → ℝ := fun n x => (Finset.range (A n - n + 1)).inf' (by simp) (fun i => d (n + i) x); let v : ℕ → ℕ → ℕ := fun n x => (Finset.range (A n + 1)).inf' (by simp) (fun j => V j x); ∃ C : ℝ, 0 < C ∧ ∀ n b : ℕ, (∑ x ∈ (I n b).filter (fun x => 0 < x), ((v n x : ℝ) / x) ^ (396 / 1000 : ℝ)) ≤ (∑ x ∈ I n b, (ν n x) ^ c) + C * ((n : ℝ) + 1) ^ (396 / 1000 : ℝ) * (2 : ℝ) ^ ((604 / 1000 : ℝ) * n))) := by
  exact CollatzImageActualMinimaAux.main_claim
