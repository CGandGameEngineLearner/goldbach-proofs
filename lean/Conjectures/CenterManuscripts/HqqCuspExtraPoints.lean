import Mathlib

private lemma exists_prime_mod_three_eq_two_gt (N : ℕ) :
    ∃ p : ℕ, Nat.Prime p ∧ p % 3 = 2 ∧ p > max 3 N := by
  set n := max 3 N
  set M := 3 * n.factorial - 1
  have hn : 3 ≤ n := le_max_left _ _
  have hfac : 6 ≤ n.factorial := by
    calc 6 = Nat.factorial 3 := by decide
      _ ≤ n.factorial := Nat.factorial_le hn
  have hM_ge : 17 ≤ M := by omega
  have hM_mod : M % 3 = 2 := by omega
  have hprod : ∀ l : List ℕ, (∀ p ∈ l, Nat.Prime p ∧ p % 3 ≠ 2) → (3 ∉ l) →
      l.prod % 3 = 1 := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      intro hall h3
      have ha := hall a (by simp)
      have ha3 : a ≠ 3 := fun h => h3 (by simp [h])
      have ha_mod : a % 3 = 1 := by
        have hlt : a % 3 < 3 := Nat.mod_lt a (by norm_num)
        have hne0 : a % 3 ≠ 0 := by
          intro h0
          have hd : 3 ∣ a := Nat.dvd_of_mod_eq_zero h0
          exact ha3 ((ha.1.eq_one_or_self_of_dvd 3 hd).resolve_left (by norm_num)).symm
        omega
      have ht := ih (fun p hp => hall p (by simp [hp])) (fun h => h3 (by simp [h]))
      simp [List.prod_cons, Nat.mul_mod, ha_mod, ht]
  by_contra h
  push Not at h
  have hmem : ∀ p ∈ M.primeFactorsList, Nat.Prime p ∧ p % 3 ≠ 2 := by
    intro p hp
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactorsList hp
    refine ⟨hprime, fun h2 => ?_⟩
    have hle : p ≤ n := h p hprime h2
    have hdM : p ∣ M := Nat.dvd_of_mem_primeFactorsList hp
    have hdfac : p ∣ n.factorial := Nat.dvd_factorial hprime.pos hle
    have hd3fac : p ∣ 3 * n.factorial := dvd_mul_of_dvd_right hdfac 3
    have hd1 : p ∣ 1 := by
      have hsub : 3 * n.factorial - M = 1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hd3fac hdM
    exact hprime.not_dvd_one hd1
  have h3not : 3 ∉ M.primeFactorsList := by
    intro h3
    have : 3 ∣ M := Nat.dvd_of_mem_primeFactorsList h3
    omega
  have h1 := hprod M.primeFactorsList hmem h3not
  rw [Nat.prod_primeFactorsList (by omega)] at h1
  omega

private lemma exists_cube_add_two_dvd (p : ℕ) (hp : Nat.Prime p) (hmod : p % 3 = 2) (h3 : 3 < p) :
    ∃ c : ℕ, p ∣ c ^ 3 + 2 := by
  have : Fact p.Prime := ⟨hp⟩
  set q := p / 3
  have hp_eq : p = 3 * q + 2 := by omega
  let u : ZMod p := -2
  have hu : u ≠ 0 := by
    intro h0
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      have : (2 : ZMod p) = -u := by ring
      simpa [h0] using this
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  let v : ZMod p := u ^ (2 * q + 1)
  have hv : v ^ 3 + 2 = 0 := by
    have hpow : v ^ 3 = u ^ (2 * (p - 1) + 1) := by
      dsimp [v]
      rw [← pow_mul]
      congr 1
      omega
    rw [hpow, pow_add, mul_comm 2 (p - 1), pow_mul, pow_one, ZMod.pow_card_sub_one_eq_one hu, one_pow, one_mul]
    simp [u]
  refine ⟨v.val, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  simpa [ZMod.natCast_zmod_val] using hv

theorem Conjectures.CenterManuscripts.HqqCuspExtraPoints : (by
  classical
  exact let cusp := fun (m Y Z : ℚ) => let y := 1-2*m^3*Y; let j := m^6*(3*Z-1)-y; j^3=Y*y^2; ∀ m : ℚ, m ≠ 0 → Set.Infinite {p : ℚ × ℚ | cusp m p.1 p.2 ∧ 1-2*m^3*p.1 ≠ 0 ∧ ¬ Nat.Prime p.1.den}) := by
  classical
  intro cusp m hm
  obtain ⟨p, hp, hpmod, hpgt⟩ := exists_prime_mod_three_eq_two_gt m.den
  have hp3 : 3 < p := lt_of_le_of_lt (le_max_left _ _) hpgt
  have hpden : m.den < p := lt_of_le_of_lt (le_max_right _ _) hpgt
  obtain ⟨c, hc⟩ := exists_cube_add_two_dvd p hp hpmod hp3
  let k : ℕ → ℕ := fun r => p * (m.den ^ 3 + r + 1) + c
  let f : ℕ → ℚ × ℚ := fun r =>
    let t : ℚ := 1 / (m * (k r : ℚ))
    let y : ℚ := 1 / (1 + 2 * m ^ 3 * t ^ 3)
    let Y : ℚ := t ^ 3 / (1 + 2 * m ^ 3 * t ^ 3)
    let Z : ℚ := ((t + 1) * y / m ^ 6 + 1) / 3
    (Y, Z)
  have hf_Y : ∀ r : ℕ, (f r).1 = 1 / (m ^ 3 * ((k r ^ 3 + 2 : ℕ) : ℚ)) := by
    intro r
    have hk_pos : (0 : ℚ) < (k r : ℚ) := by
      exact_mod_cast (show 0 < k r by
        have : 0 < p := hp.pos
        dsimp [k]; positivity)
    have hden_ne : (k r : ℚ) ^ 3 + 2 ≠ 0 := by positivity
    dsimp [f]
    push_cast
    field_simp [hm, hk_pos.ne', hden_ne]
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ h
    have hY : (f r₁).1 = (f r₂).1 := congr_arg Prod.fst h
    rw [hf_Y, hf_Y] at hY
    have hm3 : m ^ 3 ≠ 0 := pow_ne_zero 3 hm
    have h1 : m ^ 3 * ((k r₁ ^ 3 + 2 : ℕ) : ℚ) = m ^ 3 * ((k r₂ ^ 3 + 2 : ℕ) : ℚ) := by
      have := congr_arg Inv.inv hY
      simpa [one_div] using this
    have h2 : ((k r₁ ^ 3 + 2 : ℕ) : ℚ) = ((k r₂ ^ 3 + 2 : ℕ) : ℚ) :=
      mul_left_cancel₀ hm3 h1
    have h3 : k r₁ ^ 3 = k r₂ ^ 3 := by
      have : k r₁ ^ 3 + 2 = k r₂ ^ 3 + 2 := by exact_mod_cast h2
      omega
    have h4 : k r₁ = k r₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (Nat.pow_lt_pow_left hlt (by norm_num)).ne h3
      · exact (Nat.pow_lt_pow_left hgt (by norm_num)).ne' h3
    dsimp [k] at h4
    have hp0 : 0 < p := hp.pos
    nlinarith
  refine Set.infinite_of_injective_forall_mem hf_inj ?_
  intro r
  have hk_pos : (0 : ℚ) < (k r : ℚ) := by
    exact_mod_cast (show 0 < k r by
      have : 0 < p := hp.pos
      dsimp [k]; positivity)
  have hden_pos : 0 < (1 : ℚ) + 2 * m ^ 3 * (1 / (m * (k r : ℚ))) ^ 3 := by
    have : 1 + 2 * m ^ 3 * (1 / (m * (k r : ℚ))) ^ 3 = ((k r : ℚ) ^ 3 + 2) / (k r : ℚ) ^ 3 := by
      field_simp [hm, hk_pos.ne']
    rw [this]
    positivity
  have hy_eq : 1 - 2 * m ^ 3 * (f r).1 = 1 / (1 + 2 * m ^ 3 * (1 / (m * (k r : ℚ))) ^ 3) := by
    dsimp [f]
    field_simp [hden_pos.ne']
    ring
  refine ⟨?_, ?_, ?_⟩
  · -- cusp m (f r).1 (f r).2
    dsimp only [cusp, f]
    have hm6 : m ^ 6 ≠ 0 := pow_ne_zero 6 hm
    field_simp [hden_pos.ne', hm6]
    ring
  · -- 1 - 2 * m ^ 3 * (f r).1 ≠ 0
    rw [hy_eq]
    exact one_div_ne_zero hden_pos.ne'
  · -- ¬ Nat.Prime (f r).1.den
    set Y := (f r).1
    have hY_eq : Y = 1 / (m ^ 3 * ((k r ^ 3 + 2 : ℕ) : ℚ)) := hf_Y r
    have hY_ne : Y ≠ 0 := by
      rw [hY_eq]
      exact one_div_ne_zero (mul_ne_zero (pow_ne_zero 3 hm) (by positivity))
    have hmul_q : (Y.num : ℚ) * (m.num : ℚ) ^ 3 * ((k r ^ 3 + 2 : ℕ) : ℚ) =
        (Y.den : ℚ) * (m.den : ℚ) ^ 3 := by
      have h1 : Y * m ^ 3 * ((k r ^ 3 + 2 : ℕ) : ℚ) = 1 := by
        rw [hY_eq]
        field_simp [pow_ne_zero 3 hm]
      have hY_num : Y = (Y.num : ℚ) / (Y.den : ℚ) := (Rat.num_div_den Y).symm
      have hm_num : m = (m.num : ℚ) / (m.den : ℚ) := (Rat.num_div_den m).symm
      rw [hY_num, hm_num] at h1
      have hYd : (Y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Y.den_ne_zero
      have hmd : (m.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.den_ne_zero
      field_simp [hYd, hmd] at h1
      linarith
    have hmul_z : Y.num * m.num ^ 3 * ((k r ^ 3 + 2 : ℕ) : ℤ) =
        (Y.den : ℤ) * (m.den : ℤ) ^ 3 := by
      exact_mod_cast hmul_q
    have hmul_nat : Y.num.natAbs * m.num.natAbs ^ 3 * (k r ^ 3 + 2) =
        Y.den * m.den ^ 3 := by
      have := congr_arg Int.natAbs hmul_z
      have hnat : ((k r ^ 3 + 2 : ℕ) : ℤ).natAbs = k r ^ 3 + 2 := Int.natAbs_natCast _
      simpa only [Int.natAbs_mul, Int.natAbs_pow, hnat, Int.natAbs_natCast] using this
    have hp_dvd_k : p ∣ k r ^ 3 + 2 := by
      have hmod_k : k r ≡ c [MOD p] := by
        simp [k, Nat.ModEq, Nat.add_mod]
      have hmod_c : k r ^ 3 + 2 ≡ c ^ 3 + 2 [MOD p] :=
        (hmod_k.pow 3).add_right 2
      exact (Nat.dvd_iff_mod_eq_zero).mpr (by rw [hmod_c]; exact Nat.mod_eq_zero_of_dvd hc)
    have hp_dvd_rhs : p ∣ Y.den * m.den ^ 3 := by
      rw [← hmul_nat]
      exact dvd_mul_of_dvd_right hp_dvd_k _
    have hnot_dvd_m : ¬ p ∣ m.den := by
      intro hd
      have := Nat.le_of_dvd m.den_pos hd
      omega
    have hnot_dvd_m3 : ¬ p ∣ m.den ^ 3 := fun hd =>
      hnot_dvd_m (hp.dvd_of_dvd_pow hd)
    have hp_dvd_den : p ∣ Y.den :=
      (hp.dvd_mul.mp hp_dvd_rhs).resolve_right hnot_dvd_m3
    have hYnum_pos : 1 ≤ Y.num.natAbs :=
      Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hY_ne))
    have hmnum_pos : 1 ≤ m.num.natAbs :=
      Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hm))
    have hle : k r ^ 3 + 2 ≤ Y.den * m.den ^ 3 := by
      rw [← hmul_nat]
      have hprod_ge : 1 ≤ Y.num.natAbs * m.num.natAbs ^ 3 :=
        Nat.mul_pos hYnum_pos (pow_pos hmnum_pos 3)
      calc k r ^ 3 + 2 = 1 * (k r ^ 3 + 2) := (one_mul _).symm
        _ ≤ Y.num.natAbs * m.num.natAbs ^ 3 * (k r ^ 3 + 2) := Nat.mul_le_mul_right _ hprod_ge
    have hbig : p * m.den ^ 3 < k r ^ 3 + 2 := by
      have hk_ge : p * m.den ^ 3 ≤ k r := by
        dsimp [k]; nlinarith
      have hpm_ge : 2 ≤ p * m.den ^ 3 := by
        have hmd1 : 1 ≤ m.den ^ 3 := pow_pos m.den_pos 3
        nlinarith
      set x := p * m.den ^ 3
      have hcube : x < x ^ 3 := by
        have hx2 : x < x * x := by nlinarith
        have hx3 : x * x ≤ x * x * x := Nat.le_mul_of_pos_right _ (by omega)
        calc x < x * x := hx2
          _ ≤ x * x * x := hx3
          _ = x ^ 3 := by ring
      calc x < x ^ 3 := hcube
        _ ≤ k r ^ 3 := Nat.pow_le_pow_left hk_ge 3
        _ < k r ^ 3 + 2 := by omega
    have hden_gt : p < Y.den := by
      have hlt : p * m.den ^ 3 < Y.den * m.den ^ 3 := lt_of_lt_of_le hbig hle
      exact lt_of_mul_lt_mul_right hlt (Nat.zero_le _)
    intro hprime
    rcases hprime.eq_one_or_self_of_dvd p hp_dvd_den with h1 | hself
    · exact hp.ne_one h1
    · omega
