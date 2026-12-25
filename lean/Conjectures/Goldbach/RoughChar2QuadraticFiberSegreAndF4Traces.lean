import Mathlib

private lemma part1_rat {K : Type} [Field K] (H B : K)
    (hz : 1 + 3 * H + B ≠ 0) (h1 : 1 + 2 * H + B ≠ 0) (h2 : 1 + 3 * H ≠ 0) :
    1 / (1 + 3 * H + B) -
        H * B / ((1 + 3 * H + B) * (1 + 3 * H + B - H) * (1 + 3 * H + B - B)) =
      (1 + 2 * H) / ((1 + 2 * H + B) * (1 + 3 * H)) := by
  have h1' : 1 + 3 * H + B - H = 1 + 2 * H + B := by ring
  have h2' : 1 + 3 * H + B - B = 1 + 3 * H := by ring
  rw [h1', h2']
  have h12 : (1 + 3 * H + B) * (1 + 2 * H + B) * (1 + 3 * H) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hz h1) h2
  have h23 : (1 + 2 * H + B) * (1 + 3 * H) ≠ 0 := mul_ne_zero h1 h2
  rw [eq_div_iff h23]
  have hL :
      (1 / (1 + 3 * H + B) - H * B / ((1 + 3 * H + B) * (1 + 2 * H + B) * (1 + 3 * H))) *
          ((1 + 2 * H + B) * (1 + 3 * H)) =
        ((1 + 2 * H + B) * (1 + 3 * H) - H * B) / (1 + 3 * H + B) := by
    field_simp
    have h1s : 1 + H * 2 + B ≠ 0 := by
      rwa [show 1 + H * 2 + B = 1 + 2 * H + B by ring]
    field_simp [h1s]
  rw [hL, div_eq_iff hz]
  ring

private lemma geom_conv_eq (a b : ℝ) (hab : a ≠ b) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), a ^ j * b ^ (k - j) =
      (a ^ (k + 1) - b ^ (k + 1)) / (a - b) := by
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
  rw [eq_div_iff hne]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have hpull :
        ∑ j ∈ Finset.range (k + 1), a ^ j * b ^ (k + 1 - j) =
          b * ∑ j ∈ Finset.range (k + 1), a ^ j * b ^ (k - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]
      ring
    rw [hpull, add_mul]
    calc
      b * (∑ j ∈ Finset.range (k + 1), a ^ j * b ^ (k - j)) * (a - b) + a ^ (k + 1) * (a - b)
        = b * ((∑ j ∈ Finset.range (k + 1), a ^ j * b ^ (k - j)) * (a - b)) + a ^ (k + 1) * (a - b) := by ring
      _ = b * (a ^ (k + 1) - b ^ (k + 1)) + a ^ (k + 1) * (a - b) := by rw [ih]
      _ = a ^ (k + 2) - b ^ (k + 2) := by ring

private lemma part1_series (H B z : ℝ) (hz : z ≠ 0) (hH : |H| < |z|) (hB : |B| < |z|) :
    HasSum (fun k : ℕ => (∑ j ∈ Finset.range (k + 1), H ^ j * B ^ (k - j)) / z ^ (k + 3))
      (1 / (z * (z - H) * (z - B))) := by
  set a : ℝ := H / z
  set b : ℝ := B / z
  have hzpos : 0 < |z| := abs_pos.mpr hz
  have ha_lt : ‖a‖ < 1 := by
    rw [Real.norm_eq_abs, abs_div]
    exact (div_lt_one hzpos).mpr hH
  have hb_lt : ‖b‖ < 1 := by
    rw [Real.norm_eq_abs, abs_div]
    exact (div_lt_one hzpos).mpr hB
  have h1a : 1 - a ≠ 0 := by
    intro h
    have : a = 1 := by linarith
    rw [this, Real.norm_eq_abs, abs_one] at ha_lt
    linarith
  have h1b : 1 - b ≠ 0 := by
    intro h
    have : b = 1 := by linarith
    rw [this, Real.norm_eq_abs, abs_one] at hb_lt
    linarith
  have hterm : ∀ k : ℕ,
      (∑ j ∈ Finset.range (k + 1), H ^ j * B ^ (k - j)) / z ^ (k + 3) =
        (1 / z ^ 3) * ∑ j ∈ Finset.range (k + 1), a ^ j * b ^ (k - j) := by
    intro k
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hpow : z ^ j * z ^ (k - j) = z ^ k := by
      rw [← pow_add, Nat.add_sub_cancel' hjk]
    dsimp only [a, b]
    rw [div_pow, div_pow]
    have hzk : z ^ k ≠ 0 := pow_ne_zero k hz
    have hzj : z ^ j ≠ 0 := pow_ne_zero j hz
    have hzkj : z ^ (k - j) ≠ 0 := pow_ne_zero (k - j) hz
    rw [show z ^ (k + 3) = z ^ k * z ^ 3 by rw [pow_add]]
    rw [← hpow]
    field_simp
  have hcore : HasSum (fun k : ℕ => ∑ j ∈ Finset.range (k + 1), a ^ j * b ^ (k - j))
      (1 / ((1 - a) * (1 - b))) := by
    by_cases hab : a = b
    · have hba : b = a := hab.symm
      have heq_t : ∀ k : ℕ,
          ∑ j ∈ Finset.range (k + 1), a ^ j * b ^ (k - j) = ((k : ℝ) + 1) * a ^ k := by
        intro k
        rw [hba]
        have hconst : ∀ j ∈ Finset.range (k + 1), a ^ j * a ^ (k - j) = a ^ k := by
          intro j hj
          have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
          rw [← pow_add, Nat.add_sub_cancel' hjk]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring
      have hgeom := hasSum_geometric_of_norm_lt_one ha_lt
      have hmul := hasSum_coe_mul_geometric_of_norm_lt_one ha_lt
      have hsum_k : HasSum (fun k : ℕ => ((k : ℝ) + 1) * a ^ k)
          (a / (1 - a) ^ 2 + (1 - a)⁻¹) := by
        have hcomb := hmul.add hgeom
        refine hcomb.congr_fun fun k => by ring
      have hval : a / (1 - a) ^ 2 + (1 - a)⁻¹ = 1 / ((1 - a) * (1 - b)) := by
        rw [hba]; field_simp; ring
      rw [hval] at hsum_k
      exact hsum_k.congr_fun fun k => heq_t k
    · have ha_sum := (hasSum_geometric_of_norm_lt_one ha_lt).mul_left a
      have hb_sum := (hasSum_geometric_of_norm_lt_one hb_lt).mul_left b
      have hdiff := (ha_sum.sub hb_sum).div_const (a - b)
      have hval : (a * (1 - a)⁻¹ - b * (1 - b)⁻¹) / (a - b) = 1 / ((1 - a) * (1 - b)) := by
        have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
        field_simp; ring
      rw [hval] at hdiff
      refine hdiff.congr_fun fun k => ?_
      rw [geom_conv_eq a b hab k, pow_succ', pow_succ']
  have hscaled := hcore.mul_left (1 / z ^ 3)
  have htarget : (1 / z ^ 3) * (1 / ((1 - a) * (1 - b))) = 1 / (z * (z - H) * (z - B)) := by
    dsimp only [a, b]
    have hzH : z - H ≠ 0 := by
      intro h; have : H = z := by linarith
      rw [this] at hH; exact lt_irrefl _ hH
    have hzB : z - B ≠ 0 := by
      intro h; have : B = z := by linarith
      rw [this] at hB; exact lt_irrefl _ hB
    field_simp
  rw [htarget] at hscaled
  exact hscaled.congr_fun fun k => hterm k

private lemma part2_mobius {K : Type} [Field K] (u : K)
    (h1 : 1 + u ≠ 0) (h2 : 1 - u ≠ 0) (h3 : 1 - 2 * u ≠ 0) :
    (1 + 2 * (-u / (1 + u))) / ((1 + (-u / (1 + u))) * (1 + 3 * (-u / (1 + u)))) =
        (1 - u ^ 2) / (1 - 2 * u) ∧
      (1 + (-u / (1 + u))) / (1 + 2 * (-u / (1 + u))) = 1 / (1 - u) := by
  have h1H : 1 + (-u / (1 + u)) = 1 / (1 + u) := by field_simp [h1]; ring
  have h2H : 1 + 2 * (-u / (1 + u)) = (1 - u) / (1 + u) := by field_simp [h1]; ring
  have h3H : 1 + 3 * (-u / (1 + u)) = (1 - 2 * u) / (1 + u) := by field_simp [h1]; ring
  rw [h1H, h2H, h3H]
  constructor
  · field_simp [h1, h2, h3]; ring
  · field_simp [h1, h2]

private lemma poly_nat_coeff_mul_mono (A1 A2 B1 B2 : Polynomial ℕ)
    (hA : ∀ i, A1.coeff i ≤ A2.coeff i) (hB : ∀ i, B1.coeff i ≤ B2.coeff i) :
    ∀ i, (A1 * B1).coeff i ≤ (A2 * B2).coeff i := by
  intro i
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  exact Nat.mul_le_mul (hA p.1) (hB p.2)

private lemma poly_nat_coeff_pow_mono (A B : Polynomial ℕ)
    (hAB : ∀ i, A.coeff i ≤ B.coeff i) (K : ℕ) :
    ∀ i, (A ^ K).coeff i ≤ (B ^ K).coeff i := by
  induction K with
  | zero => intro i; simp
  | succ k ih =>
    intro i
    rw [pow_succ, pow_succ]
    exact poly_nat_coeff_mul_mono (A ^ k) (B ^ k) A B ih hAB i

private lemma geom_poly_mul_coeff (d : ℕ) (Q : Polynomial ℕ) (i : ℕ) (hi : i ≤ d) :
    ((∑ k ∈ Finset.range (d + 1), Polynomial.X ^ k) * Q).coeff i =
      ∑ j ∈ Finset.range (i + 1), Q.coeff j := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h1 : ∀ k ∈ Finset.range (i + 1),
      (∑ r ∈ Finset.range (d + 1), (Polynomial.X : Polynomial ℕ) ^ r).coeff k = 1 := by
    intro k hk
    have hkd : k ≤ d := le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hi
    change (Polynomial.lcoeff ℕ k) (∑ r ∈ Finset.range (d + 1), (Polynomial.X : Polynomial ℕ) ^ r) = 1
    rw [map_sum]
    have heq : ∀ r ∈ Finset.range (d + 1),
        (Polynomial.lcoeff ℕ k) ((Polynomial.X : Polynomial ℕ) ^ r) =
          if r = k then 1 else 0 := by
      intro r _
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, eq_comm]
    rw [Finset.sum_congr rfl heq, Finset.sum_ite_eq']
    simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hkd)]
  have h2 :
      ∑ k ∈ Finset.range (i + 1),
          (∑ r ∈ Finset.range (d + 1), (Polynomial.X : Polynomial ℕ) ^ r).coeff k *
            Q.coeff (i - k) =
        ∑ k ∈ Finset.range (i + 1), Q.coeff (i - k) := by
    refine Finset.sum_congr rfl fun k hk => by rw [h1 k hk, one_mul]
  rw [h2, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji : j ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  congr 1
  omega

private lemma part2_geom_bound (d : ℕ) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    ∑ i ∈ Finset.range (d + 1), u ^ i ≤ 1 / (1 - u) := by
  have h1u : 0 < 1 - u := by linarith
  have hmul : (∑ i ∈ Finset.range (d + 1), u ^ i) * (1 - u) = 1 - u ^ (d + 1) := by
    exact geom_sum_mul_neg u (d + 1)
  have hpow : 0 ≤ u ^ (d + 1) := pow_nonneg (le_of_lt hu0) (d + 1)
  rw [le_div_iff₀ h1u]
  linarith

private lemma part2_fsum_bound (d : ℕ) (u : ℝ) (hu0 : 0 < u) (hu2 : u < 1 / 2) :
    ∑ m ∈ Finset.range (d + 1),
        ((if m = 0 then (1 : ℕ) else if m = 1 then 2 else 3 * 2 ^ (m - 2) : ℕ) : ℝ) * u ^ m ≤
      (1 - u ^ 2) / (1 - 2 * u) := by
  have h12u : 0 < 1 - 2 * u := by linarith
  match d with
  | 0 =>
    rw [Finset.sum_range_one]
    norm_num
    rw [le_div_iff₀ h12u]
    have : 0 ≤ u * (2 - u) := mul_nonneg (le_of_lt hu0) (by linarith)
    linarith
  | 1 =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
    rw [le_div_iff₀ h12u]
    have : 0 ≤ 3 * u ^ 2 := by positivity
    linarith
  | r + 2 =>
    have hsplit :
        ∑ m ∈ Finset.range (r + 3),
            ((if m = 0 then (1 : ℕ) else if m = 1 then 2 else 3 * 2 ^ (m - 2) : ℕ) : ℝ) * u ^ m =
          1 + 2 * u + 3 * u ^ 2 * ∑ j ∈ Finset.range (r + 1), (2 * u) ^ j := by
      have hsub : ∀ n : ℕ,
          ∑ m ∈ Finset.range (n + 2),
              ((if m = 0 then (1 : ℕ) else if m = 1 then 2 else 3 * 2 ^ (m - 2) : ℕ) : ℝ) * u ^ m =
            1 + 2 * u + 3 * u ^ 2 * ∑ j ∈ Finset.range n, (2 * u) ^ j := by
        intro n
        induction n with
        | zero =>
          rw [Finset.sum_range_succ, Finset.sum_range_one]
          norm_num
        | succ n ih =>
          rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
          have hne0 : n + 2 ≠ 0 := by omega
          have hne1 : n + 2 ≠ 1 := by omega
          rw [show (if n + 2 = 0 then (1 : ℕ) else if n + 2 = 1 then 2 else 3 * 2 ^ (n + 2 - 2)) =
            3 * 2 ^ n by simp [hne0, hne1]]
          push_cast
          rw [mul_pow, pow_add]
          ring
      exact hsub (r + 1)
    rw [hsplit]
    have hgeom : ∑ j ∈ Finset.range (r + 1), (2 * u) ^ j ≤ 1 / (1 - 2 * u) :=
      part2_geom_bound r (2 * u) (by linarith) (by linarith)
    have h1 : 3 * u ^ 2 * ∑ j ∈ Finset.range (r + 1), (2 * u) ^ j ≤ 3 * u ^ 2 / (1 - 2 * u) := by
      have h := mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ 3 * u ^ 2)
      linarith [show 3 * u ^ 2 * (1 / (1 - 2 * u)) = 3 * u ^ 2 / (1 - 2 * u) by ring]
    have h2 : 1 + 2 * u + 3 * u ^ 2 / (1 - 2 * u) = (1 - u ^ 2) / (1 - 2 * u) := by
      field_simp; ring
    linarith

private lemma poly_nat_sum_le_eval (P : Polynomial ℕ) (d : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    ∑ i ∈ Finset.range (d + 1), (P.coeff i : ℝ) * u ^ i ≤
      (P.map (Nat.castRingHom ℝ)).eval u := by
  have heval : (P.map (Nat.castRingHom ℝ)).eval u =
      ∑ i ∈ Finset.range (max (d + 1) (P.natDegree + 1)), (P.coeff i : ℝ) * u ^ i := by
    have hdeg : (P.map (Nat.castRingHom ℝ)).natDegree ≤ P.natDegree := Polynomial.natDegree_map_le
    have hlt : (P.map (Nat.castRingHom ℝ)).natDegree < max (d + 1) (P.natDegree + 1) :=
      lt_of_le_of_lt hdeg (lt_of_lt_of_le (Nat.lt_succ_self P.natDegree) (le_max_right _ _))
    rw [Polynomial.eval_eq_sum_range' hlt]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Polynomial.coeff_map]
  rw [heval]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _)) fun i _ _ => ?_
  positivity

private lemma norm_eq_one_of_add_inv_real (w : ℂ) (t : ℝ) (hw : w ≠ 0)
    (ht : w + w⁻¹ = (t : ℂ)) (hbd : t ^ 2 ≤ 4) : ‖w‖ = 1 := by
  have hquad : w ^ 2 - (t : ℂ) * w + 1 = 0 := by
    have := congr_arg (fun z => z * w) ht
    rw [add_mul, inv_mul_cancel₀ hw] at this
    linear_combination this
  set s : ℝ := Real.sqrt (4 - t ^ 2)
  have hs_sq : s ^ 2 = 4 - t ^ 2 := Real.sq_sqrt (by linarith)
  have hfac : (2 * w - (t : ℂ) - (s : ℂ) * Complex.I) * (2 * w - (t : ℂ) + (s : ℂ) * Complex.I) = 0 := by
    have hs_c : (s : ℂ) ^ 2 = 4 - (t : ℂ) ^ 2 := by exact_mod_cast hs_sq
    have hsi : (s : ℂ) ^ 2 * Complex.I ^ 2 = (t : ℂ) ^ 2 - 4 := by
      rw [Complex.I_sq, hs_c]; ring
    linear_combination 4 * hquad - hsi
  have hnorm_sq : ∀ ε : ℝ, ε ^ 2 = 1 →
      2 * w = (t : ℂ) + ((ε * s : ℝ) : ℂ) * Complex.I → ‖w‖ = 1 := by
    intro ε hε heq
    have hw_eq : w = ⟨t / 2, ε * s / 2⟩ := by
      apply Complex.ext
      · have hre := congr_arg Complex.re heq
        simp at hre
        linarith
      · have him := congr_arg Complex.im heq
        simp at him
        linarith
    have hns : Complex.normSq w = 1 := by
      rw [hw_eq, Complex.normSq_mk]
      have h1 : ε ^ 2 * s ^ 2 = 4 - t ^ 2 := by rw [hε, one_mul, hs_sq]
      nlinarith
    have hn2 : ‖w‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, hns]
    have hnn : 0 ≤ ‖w‖ := norm_nonneg w
    nlinarith
  rcases mul_eq_zero.mp hfac with h | h
  · exact hnorm_sq 1 (by norm_num) (by push_cast; linear_combination h)
  · exact hnorm_sq (-1) (by norm_num) (by push_cast; linear_combination h)

private lemma part3_factor (z : ℂ) :
    1 + z - 8 * z ^ 2 - 32 * z ^ 3 + 64 * z ^ 4 + 1024 * z ^ 5 =
      (4 * z + 1) * (4 * (4 * z) ^ 4 - 3 * (4 * z) ^ 3 + (4 * z) ^ 2 - 3 * (4 * z) + 4) / 4 := by
  ring

private lemma part3_purity (z : ℂ)
    (hz : 1 + z - 8 * z ^ 2 - 32 * z ^ 3 + 64 * z ^ 4 + 1024 * z ^ 5 = 0) :
    ‖z‖ = 1 / 4 := by
  rw [part3_factor] at hz
  have hprod : (4 * z + 1) *
      (4 * (4 * z) ^ 4 - 3 * (4 * z) ^ 3 + (4 * z) ^ 2 - 3 * (4 * z) + 4) = 0 := by
    linear_combination 4 * hz
  set w : ℂ := 4 * z
  have hw_norm : ‖w‖ = 1 := by
    rcases mul_eq_zero.mp hprod with h1 | h2
    · have : w = -1 := by linear_combination h1
      rw [this, norm_neg, norm_one]
    · have hw_ne : w ≠ 0 := by
        intro h0
        rw [h0] at h2
        norm_num at h2
      set t : ℂ := w + w⁻¹
      have ht_eq : (4 * t - 7) * (t + 1) = 0 := by
        have hdiv : (4 * w ^ 4 - 3 * w ^ 3 + w ^ 2 - 3 * w + 4) * (w⁻¹) ^ 2 = 0 := by
          rw [h2, zero_mul]
        have hsym : 4 * (w ^ 2 + (w⁻¹) ^ 2) - 3 * (w + w⁻¹) + 1 = 0 := by
          field_simp at hdiv
          field_simp
          linear_combination hdiv
        have hsq : w ^ 2 + (w⁻¹) ^ 2 = t ^ 2 - 2 := by
          dsimp only [t]
          field_simp
          ring
        rw [hsq] at hsym
        linear_combination hsym
      rcases mul_eq_zero.mp ht_eq with h47 | h11
      · have : w + w⁻¹ = ((7 / 4 : ℝ) : ℂ) := by
          push_cast; linear_combination (1 / 4 : ℂ) * h47
        exact norm_eq_one_of_add_inv_real w (7 / 4) hw_ne this (by norm_num)
      · have : w + w⁻¹ = ((-1 : ℝ) : ℂ) := by
          push_cast; linear_combination h11
        exact norm_eq_one_of_add_inv_real w (-1) hw_ne this (by norm_num)
  have hmul : ‖(4 : ℂ)‖ * ‖z‖ = 1 := by
    rw [← norm_mul]
    exact hw_norm
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [h4] at hmul
  linarith

private lemma part4_traces (α : Fin 5 → ℂ)
    (hprod : (∏ j : Fin 5, (1 - Polynomial.C (α j) * Polynomial.X)) =
      1 + Polynomial.X - Polynomial.C 8 * Polynomial.X ^ 2 - Polynomial.C 32 * Polynomial.X ^ 3 +
        Polynomial.C 64 * Polynomial.X ^ 4 + Polynomial.C 1024 * Polynomial.X ^ 5) :
    (∀ j : Fin 5, ‖α j‖ = 4) ∧
    (∑ j : Fin 5, α j ^ 1) = -1 ∧
    (∑ j : Fin 5, α j ^ 2) = 17 ∧
    (∑ j : Fin 5, α j ^ 3) = 71 ∧
    (∑ j : Fin 5, α j ^ 4) = -223 ∧
    (∑ j : Fin 5, α j ^ 5) = -3721 ∧
    (∑ j : Fin 5, α j ^ 6) = 4145 := by
  set a := α 0
  set b := α 1
  set c := α 2
  set d := α 3
  set e := α 4
  set e1 : ℂ := a + b + c + d + e
  set e2 : ℂ := a * b + a * c + a * d + a * e + b * c + b * d + b * e + c * d + c * e + d * e
  set e3 : ℂ :=
    a * b * c + a * b * d + a * b * e + a * c * d + a * c * e + a * d * e +
      b * c * d + b * c * e + b * d * e + c * d * e
  set e4 : ℂ := a * b * c * d + a * b * c * e + a * b * d * e + a * c * d * e + b * c * d * e
  set e5 : ℂ := a * b * c * d * e
  have hexp :
      (∏ j : Fin 5, (1 - Polynomial.C (α j) * Polynomial.X)) =
        1 - Polynomial.C e1 * Polynomial.X + Polynomial.C e2 * Polynomial.X ^ 2 -
          Polynomial.C e3 * Polynomial.X ^ 3 + Polynomial.C e4 * Polynomial.X ^ 4 -
          Polynomial.C e5 * Polynomial.X ^ 5 := by
    rw [Fin.prod_univ_five]
    dsimp only [e1, e2, e3, e4, e5, a, b, c, d, e]
    simp only [map_add, map_mul]
    ring
  rw [hexp] at hprod
  have hcoef : ∀ k : ℕ,
      (1 - Polynomial.C e1 * Polynomial.X + Polynomial.C e2 * Polynomial.X ^ 2 -
        Polynomial.C e3 * Polynomial.X ^ 3 + Polynomial.C e4 * Polynomial.X ^ 4 -
        Polynomial.C e5 * Polynomial.X ^ 5).coeff k =
      (1 + Polynomial.X - Polynomial.C (8 : ℂ) * Polynomial.X ^ 2 -
        Polynomial.C (32 : ℂ) * Polynomial.X ^ 3 +
        Polynomial.C (64 : ℂ) * Polynomial.X ^ 4 + Polynomial.C (1024 : ℂ) * Polynomial.X ^ 5).coeff k :=
    fun k => congr_arg (fun P : Polynomial ℂ => P.coeff k) hprod
  have he1 : e1 = -1 := by
    have h := hcoef 1
    simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow] at h
    linear_combination -h
  have he2 : e2 = -8 := by
    have h := hcoef 2
    simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow] at h
    exact h
  have he3 : e3 = 32 := by
    have h := hcoef 3
    simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow] at h
    exact h
  have he4 : e4 = 64 := by
    have h := hcoef 4
    simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow] at h
    exact h
  have he5 : e5 = -1024 := by
    have h := hcoef 5
    simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow] at h
    linear_combination -h
  have hnorm : ∀ j : Fin 5, ‖α j‖ = 4 := by
    intro j
    have hne : α j ≠ 0 := by
      intro h0
      have h5 : e5 = 0 := by
        dsimp only [e5, a, b, c, d, e]
        fin_cases j
        · exact by simp [show α 0 = 0 from h0]
        · exact by simp [show α 1 = 0 from h0]
        · exact by simp [show α 2 = 0 from h0]
        · exact by simp [show α 3 = 0 from h0]
        · exact by simp [show α 4 = 0 from h0]
      rw [he5] at h5
      norm_num at h5
    have heval_l : (∏ i : Fin 5, (1 - Polynomial.C (α i) * Polynomial.X)).eval (α j)⁻¹ = 0 := by
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [mul_inv_cancel₀ hne]
    rw [hexp] at heval_l
    have heval_r :
        (1 + Polynomial.X - Polynomial.C (8 : ℂ) * Polynomial.X ^ 2 -
          Polynomial.C (32 : ℂ) * Polynomial.X ^ 3 +
          Polynomial.C (64 : ℂ) * Polynomial.X ^ 4 +
          Polynomial.C (1024 : ℂ) * Polynomial.X ^ 5).eval (α j)⁻¹ = 0 := by
      rw [← hprod]; exact heval_l
    have hz :
        1 + (α j)⁻¹ - 8 * (α j)⁻¹ ^ 2 - 32 * (α j)⁻¹ ^ 3 +
          64 * (α j)⁻¹ ^ 4 + 1024 * (α j)⁻¹ ^ 5 = 0 := by
      simpa [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one] using heval_r
    have hn_inv : ‖(α j)⁻¹‖ = 1 / 4 := part3_purity (α j)⁻¹ hz
    rw [norm_inv] at hn_inv
    have hmul : ‖α j‖ * ‖α j‖⁻¹ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne)
    rw [hn_inv] at hmul
    linarith
  have hp1 : a + b + c + d + e = -1 := by
    have : a + b + c + d + e = e1 := rfl
    rw [this, he1]
  have hp2 : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 = 17 := by
    have h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 = e1 ^ 2 - 2 * e2 := by
      dsimp only [e1, e2]; ring
    rw [h, he1, he2]; norm_num
  have hp3 : a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 + e ^ 3 = 71 := by
    have h : a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 + e ^ 3 =
        e1 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) -
          e2 * (a + b + c + d + e) + 3 * e3 := by
      dsimp only [e1, e2, e3]; ring
    rw [h, hp2, hp1, he1, he2, he3]; norm_num
  have hp4 : a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 + e ^ 4 = -223 := by
    have h : a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 + e ^ 4 =
        e1 * (a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 + e ^ 3) -
          e2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) +
          e3 * (a + b + c + d + e) - 4 * e4 := by
      dsimp only [e1, e2, e3, e4]; ring
    rw [h, hp3, hp2, hp1, he1, he2, he3, he4]; norm_num
  have hp5 : a ^ 5 + b ^ 5 + c ^ 5 + d ^ 5 + e ^ 5 = -3721 := by
    have h : a ^ 5 + b ^ 5 + c ^ 5 + d ^ 5 + e ^ 5 =
        e1 * (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 + e ^ 4) -
          e2 * (a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 + e ^ 3) +
          e3 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) -
          e4 * (a + b + c + d + e) + 5 * e5 := by
      dsimp only [e1, e2, e3, e4, e5]; ring
    rw [h, hp4, hp3, hp2, hp1, he1, he2, he3, he4, he5]; norm_num
  have hp6 : a ^ 6 + b ^ 6 + c ^ 6 + d ^ 6 + e ^ 6 = 4145 := by
    have h : a ^ 6 + b ^ 6 + c ^ 6 + d ^ 6 + e ^ 6 =
        e1 * (a ^ 5 + b ^ 5 + c ^ 5 + d ^ 5 + e ^ 5) -
          e2 * (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 + e ^ 4) +
          e3 * (a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 + e ^ 3) -
          e4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) +
          e5 * (a + b + c + d + e) := by
      dsimp only [e1, e2, e3, e4, e5]; ring
    rw [h, hp5, hp4, hp3, hp2, hp1, he1, he2, he3, he4, he5]; norm_num
  refine ⟨hnorm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Fin.sum_univ_five, a, b, c, d, e] using hp1
  · simpa [Fin.sum_univ_five, a, b, c, d, e] using hp2
  · simpa [Fin.sum_univ_five, a, b, c, d, e] using hp3
  · simpa [Fin.sum_univ_five, a, b, c, d, e] using hp4
  · simpa [Fin.sum_univ_five, a, b, c, d, e] using hp5
  · simpa [Fin.sum_univ_five, a, b, c, d, e] using hp6

theorem Conjectures.Goldbach.RoughChar2QuadraticFiberSegreAndF4Traces : (by
  classical
  let fCoeff : ℕ → ℕ := fun m => if m = 0 then 1 else if m = 1 then 2 else 3 * 2 ^ (m - 2)
  let Pquad (d K : ℕ) : Polynomial ℕ :=
    (∑ i ∈ Finset.range (d + 1), Polynomial.X ^ i) *
      (∑ m ∈ Finset.range (d + 1), Polynomial.C (fCoeff m) * Polynomial.X ^ m) ^ K
  let detPoly : Polynomial ℂ :=
    1 + Polynomial.X - Polynomial.C 8 * Polynomial.X ^ 2 - Polynomial.C 32 * Polynomial.X ^ 3 +
      Polynomial.C 64 * Polynomial.X ^ 4 + Polynomial.C 1024 * Polynomial.X ^ 5
  exact
    ((∀ {K : Type} [Field K] (H B : K),
      let z : K := 1 + 3 * H + B
      z ≠ 0 → 1 + 2 * H + B ≠ 0 → 1 + 3 * H ≠ 0 →
      1 / z - H * B / (z * (z - H) * (z - B)) =
        (1 + 2 * H) / ((1 + 2 * H + B) * (1 + 3 * H))) ∧
      (∀ H B z : ℝ, z ≠ 0 → |H| < |z| → |B| < |z| →
        HasSum (fun k : ℕ => (∑ j ∈ Finset.range (k + 1), H ^ j * B ^ (k - j)) / z ^ (k + 3))
          (1 / (z * (z - H) * (z - B))))) ∧
    ((∀ {K : Type} [Field K] (u : K),
      1 + u ≠ 0 → 1 - u ≠ 0 → 1 - 2 * u ≠ 0 →
      let H : K := -u / (1 + u)
      (1 + 2 * H) / ((1 + H) * (1 + 3 * H)) = (1 - u ^ 2) / (1 - 2 * u) ∧
      (1 + H) / (1 + 2 * H) = 1 / (1 - u)) ∧
      (∀ (d K : ℕ) (u : ℝ), 0 < u → u < 1 / 2 →
        (∀ i ≤ d, ∑ j ∈ Finset.range (i + 1), Nat.choose K j ≤ (Pquad d K).coeff i) ∧
        (∑ i ∈ Finset.range (d + 1), ((Pquad d K).coeff i : ℝ) * u ^ i ≤
          ((1 - u ^ 2) / (1 - 2 * u)) ^ K / (1 - u)) ∧
        (∑ i ∈ Finset.range (d + 1), ((Pquad d K).coeff i : ℝ) ≤
          ((d : ℝ) + 1) / (1 - u) * u ^ (-(d : ℤ)) * ((1 - u ^ 2) / (1 - 2 * u)) ^ K))) ∧
    ((∀ z : ℂ,
      1 + z - 8 * z ^ 2 - 32 * z ^ 3 + 64 * z ^ 4 + 1024 * z ^ 5 =
        (4 * z + 1) * (4 * (4 * z) ^ 4 - 3 * (4 * z) ^ 3 + (4 * z) ^ 2 - 3 * (4 * z) + 4) / 4) ∧
      (∀ z : ℂ,
        1 + z - 8 * z ^ 2 - 32 * z ^ 3 + 64 * z ^ 4 + 1024 * z ^ 5 = 0 → ‖z‖ = 1 / 4)) ∧
    (∀ α : Fin 5 → ℂ,
      (∏ j : Fin 5, (1 - Polynomial.C (α j) * Polynomial.X)) = detPoly →
      (∀ j : Fin 5, ‖α j‖ = 4) ∧
      (∑ j : Fin 5, α j ^ 1) = -1 ∧
      (∑ j : Fin 5, α j ^ 2) = 17 ∧
      (∑ j : Fin 5, α j ^ 3) = 71 ∧
      (∑ j : Fin 5, α j ^ 4) = -223 ∧
      (∑ j : Fin 5, α j ^ 5) = -3721 ∧
      (∑ j : Fin 5, α j ^ 6) = 4145)) := by
  classical
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro K _ H B z hz h1 h2
    exact part1_rat H B hz h1 h2
  · intro H B z hz hH hB
    exact part1_series H B z hz hH hB
  · intro K _ u h1 h2 h3
    exact part2_mobius u h1 h2 h3
  · intro d K u hu0 hu2
    set fCoeff : ℕ → ℕ := fun m => if m = 0 then 1 else if m = 1 then 2 else 3 * 2 ^ (m - 2)
    set G : Polynomial ℕ := ∑ i ∈ Finset.range (d + 1), Polynomial.X ^ i
    set F : Polynomial ℕ := ∑ m ∈ Finset.range (d + 1), Polynomial.C (fCoeff m) * Polynomial.X ^ m
    set Pquad : Polynomial ℕ := G * F ^ K
    have hlow : ∀ i ≤ d, ∑ j ∈ Finset.range (i + 1), Nat.choose K j ≤ Pquad.coeff i := by
      intro i hi
      by_cases hd0 : d = 0
      · subst hd0
        have hi0 : i = 0 := by omega
        subst hi0
        simp [Pquad, G, F, fCoeff]
      · have hle_F : ∀ r, ((1 : Polynomial ℕ) + Polynomial.X).coeff r ≤ F.coeff r := by
          intro r
          have hFr : F.coeff r =
              ∑ m ∈ Finset.range (d + 1),
                (Polynomial.lcoeff ℕ r) (Polynomial.C (fCoeff m) * Polynomial.X ^ m) := by
            change (Polynomial.lcoeff ℕ r) F = _
            dsimp only [F]
            exact map_sum _ _ _
          rw [hFr]
          have heq : ∀ m ∈ Finset.range (d + 1),
              (Polynomial.lcoeff ℕ r) (Polynomial.C (fCoeff m) * Polynomial.X ^ m) =
                if m = r then fCoeff m else 0 := by
            intro m _
            simp [Polynomial.lcoeff_apply, eq_comm]
          rw [Finset.sum_congr rfl heq, Finset.sum_ite_eq']
          by_cases hr0 : r = 0
          · subst hr0
            simp [fCoeff]
          · by_cases hr1 : r = 1
            · subst hr1
              have hmem : 1 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
              simp [hmem, fCoeff, Polynomial.coeff_one]
            · have h1r : 1 ≠ r := Ne.symm hr1
              simp [Polynomial.coeff_one, Polynomial.coeff_X, hr0, h1r]
        have hpow_le := poly_nat_coeff_pow_mono (1 + Polynomial.X) F hle_F K
        have hmul_le := poly_nat_coeff_mul_mono G G ((1 + Polynomial.X) ^ K) (F ^ K)
          (fun _ => le_refl _) hpow_le i
        have hgeom_eq : (G * (1 + Polynomial.X) ^ K).coeff i =
            ∑ j ∈ Finset.range (i + 1), Nat.choose K j := by
          rw [geom_poly_mul_coeff d ((1 + Polynomial.X) ^ K) i hi]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [add_comm, Polynomial.coeff_X_add_one_pow]
          simp
        linarith
    have hmid : ∑ i ∈ Finset.range (d + 1), (Pquad.coeff i : ℝ) * u ^ i ≤
        ((1 - u ^ 2) / (1 - 2 * u)) ^ K / (1 - u) := by
      have h1 := poly_nat_sum_le_eval Pquad d u (le_of_lt hu0)
      have heval : (Pquad.map (Nat.castRingHom ℝ)).eval u =
          (∑ i ∈ Finset.range (d + 1), u ^ i) *
            (∑ m ∈ Finset.range (d + 1), (fCoeff m : ℝ) * u ^ m) ^ K := by
        dsimp only [Pquad, G, F]
        rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.map_sum, Polynomial.map_sum]
        have hGs : (∑ i ∈ Finset.range (d + 1), ((Polynomial.X : Polynomial ℕ) ^ i).map (Nat.castRingHom ℝ)).eval u =
            ∑ i ∈ Finset.range (d + 1), u ^ i := by
          change (Polynomial.evalRingHom u) _ = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => by simp
        have hFs : (∑ m ∈ Finset.range (d + 1), (Polynomial.C (fCoeff m) * (Polynomial.X : Polynomial ℕ) ^ m).map (Nat.castRingHom ℝ)).eval u =
            ∑ m ∈ Finset.range (d + 1), (fCoeff m : ℝ) * u ^ m := by
          change (Polynomial.evalRingHom u) _ = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun m _ => by simp
        rw [hGs, hFs]
      rw [heval] at h1
      have hG_le : ∑ i ∈ Finset.range (d + 1), u ^ i ≤ 1 / (1 - u) :=
        part2_geom_bound d u hu0 (by linarith)
      have hF_le : ∑ m ∈ Finset.range (d + 1), (fCoeff m : ℝ) * u ^ m ≤
          (1 - u ^ 2) / (1 - 2 * u) :=
        part2_fsum_bound d u hu0 hu2
      have hF_nn : 0 ≤ ∑ m ∈ Finset.range (d + 1), (fCoeff m : ℝ) * u ^ m :=
        Finset.sum_nonneg fun m _ => by positivity
      have hF_pow : (∑ m ∈ Finset.range (d + 1), (fCoeff m : ℝ) * u ^ m) ^ K ≤
          ((1 - u ^ 2) / (1 - 2 * u)) ^ K :=
        pow_le_pow_left₀ hF_nn hF_le K
      have h1u : 0 < 1 - u := by linarith
      have hmul : (∑ i ∈ Finset.range (d + 1), u ^ i) *
          (∑ m ∈ Finset.range (d + 1), (fCoeff m : ℝ) * u ^ m) ^ K ≤
          (1 / (1 - u)) * ((1 - u ^ 2) / (1 - 2 * u)) ^ K :=
        mul_le_mul hG_le hF_pow (pow_nonneg hF_nn K) (div_nonneg zero_le_one (le_of_lt h1u))
      linarith [show (1 / (1 - u)) * ((1 - u ^ 2) / (1 - 2 * u)) ^ K =
        ((1 - u ^ 2) / (1 - 2 * u)) ^ K / (1 - u) by ring]
    have hup : ∑ i ∈ Finset.range (d + 1), (Pquad.coeff i : ℝ) ≤
        ((d : ℝ) + 1) / (1 - u) * u ^ (-(d : ℤ)) * ((1 - u ^ 2) / (1 - 2 * u)) ^ K := by
      have hud_pos : 0 < u ^ d := pow_pos hu0 d
      have hmul_le : u ^ d * ∑ i ∈ Finset.range (d + 1), (Pquad.coeff i : ℝ) ≤
          ∑ i ∈ Finset.range (d + 1), (Pquad.coeff i : ℝ) * u ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        have hid : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        have hpow_le : u ^ d ≤ u ^ i := pow_le_pow_of_le_one (le_of_lt hu0) (by linarith) hid
        have := mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg (Pquad.coeff i) : (0 : ℝ) ≤ _)
        linarith
      have hbound : u ^ d * ∑ i ∈ Finset.range (d + 1), (Pquad.coeff i : ℝ) ≤
          ((1 - u ^ 2) / (1 - 2 * u)) ^ K / (1 - u) := le_trans hmul_le hmid
      have hdiv : ∑ i ∈ Finset.range (d + 1), (Pquad.coeff i : ℝ) ≤
          ((1 - u ^ 2) / (1 - 2 * u)) ^ K / (1 - u) / u ^ d := by
        exact (le_div_iff₀ hud_pos).mpr (by linarith)
      have hzpow : u ^ (-(d : ℤ)) = (u ^ d)⁻¹ := by rw [zpow_neg, zpow_natCast]
      have heq_r : ((1 - u ^ 2) / (1 - 2 * u)) ^ K / (1 - u) / u ^ d =
          1 / (1 - u) * u ^ (-(d : ℤ)) * ((1 - u ^ 2) / (1 - 2 * u)) ^ K := by
        rw [hzpow]; ring
      rw [heq_r] at hdiv
      have h1_le : (1 : ℝ) ≤ (d : ℝ) + 1 := by
        have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        linarith
      have hpos_rest : 0 ≤ u ^ (-(d : ℤ)) * ((1 - u ^ 2) / (1 - 2 * u)) ^ K := by
        have h1mb : 0 ≤ 1 - u ^ 2 := by nlinarith
        have h12b : 0 < 1 - 2 * u := by linarith
        positivity
      have hscale : 1 / (1 - u) ≤ ((d : ℝ) + 1) / (1 - u) :=
        div_le_div_of_nonneg_right h1_le (by linarith)
      have hfin := mul_le_mul_of_nonneg_right hscale hpos_rest
      linarith
    exact ⟨hlow, hmid, hup⟩
  · intro z; exact part3_factor z
  · intro z hz; exact part3_purity z hz
  · intro α hprod; exact part4_traces α hprod
