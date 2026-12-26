import Mathlib

theorem Conjectures.Goldbach.RoughSmoothAbelVarianceAndDpcCompressionCore : (by
  classical
  exact
    (∀ (h : ℕ) (phi : ℕ → ℝ) (a : ℕ → ℂ) (B0 B1 N : ℝ),
      1 ≤ h → 0 ≤ B0 → 0 ≤ B1 → 0 < N →
      (∀ k < h, |phi k| ≤ B0) →
      (∀ k < h - 1, |phi k - phi (k + 1)| ≤ B1 / N) →
      let Delta : ℕ → ℂ := fun u => ∑ k ∈ Finset.range (u + 1), a k
      ‖∑ k ∈ Finset.range h, (phi k : ℂ) * a k‖ ^ 2 ≤
        2 * B0 ^ 2 * ‖Delta (h - 1)‖ ^ 2 +
          2 * (B1 ^ 2 * (h : ℝ) / N ^ 2) *
            ∑ u ∈ Finset.range (h - 1), ‖Delta u‖ ^ 2) ∧
    (∀ (h : ℕ) (V : ℕ → ℝ) (C B0 B1 N : ℝ),
      1 ≤ h → 0 ≤ C → 0 ≤ B0 → 0 ≤ B1 → 0 < N →
      (h : ℝ) ≤ N / 4 →
      (∀ u < h, V u ≤ C * ((u : ℝ) + 1)) →
      2 * B0 ^ 2 * V (h - 1) +
          2 * (B1 ^ 2 * (h : ℝ) / N ^ 2) * ∑ u ∈ Finset.range (h - 1), V u ≤
        (2 * B0 ^ 2 + B1 ^ 2 / 16) * C * (h : ℝ)) ∧
    (∀ (delta c C0 L M Q : ℝ),
      0 < delta → 0 < c → 0 < C0 → 1 < L → 1 ≤ C0 * Real.log L →
      0 < M → 0 < Q →
      (Real.log (C0 * Real.log L) / c) ^ (1 + delta) ≤ M / Q →
      Real.exp (-c * (M / Q) ^ (1 / (1 + delta))) * Real.log L ≤ 1 / C0) ∧
    (∀ (c y U V : ℝ), 0 < c → 0 < y → 0 < U → 0 < V →
      (2 / c) ^ 2 * U ^ 2 * V ^ 2 ≤ y →
      U ≤ c * Real.sqrt y / (2 * V)) ∧
    (∀ (Q : ℕ) (M N L C1 C : ℝ),
      1 ≤ Q → 0 < N → 0 < L → 0 < C1 → 0 < C →
      (Q : ℝ) ≤ C1 * L ^ 2 →
      M = C * L ^ 2 →
      (∑ q ∈ Finset.Icc 1 Q,
        (M / Real.sqrt (q : ℝ)) * ((Q : ℝ) / M) ^ 2 * (N * (Q : ℝ) * L / M ^ 2)) ≤
        2 * N * M * (C1 ^ ((7 : ℝ) / 2) / C ^ 4))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part (a): discrete Abel summation + Cauchy-Schwarz
    intro h phi a B0 B1 N hh hB0 hB1 hN hphi hdiff Delta
    have habel : ∀ m : ℕ,
        ∑ k ∈ Finset.range (m + 1), (phi k : ℂ) * a k =
          (phi m : ℂ) * Delta m +
            ∑ u ∈ Finset.range m, ((phi u - phi (u + 1) : ℝ) : ℂ) * Delta u := by
      intro m
      induction m with
      | zero =>
        simp [Delta]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
        have hD : Delta (m + 1) = Delta m + a (m + 1) := by
          simp [Delta, Finset.sum_range_succ]
        rw [hD]
        push_cast
        ring
    set m := h - 1 with hm_def
    have hm : h = m + 1 := (Nat.sub_add_cancel hh).symm
    rw [hm, habel m]
    set X : ℂ := (phi m : ℂ) * Delta m
    set Y : ℂ := ∑ u ∈ Finset.range m, ((phi u - phi (u + 1) : ℝ) : ℂ) * Delta u
    have hXY : ‖X + Y‖ ^ 2 ≤ 2 * ‖X‖ ^ 2 + 2 * ‖Y‖ ^ 2 := by
      have htri : ‖X + Y‖ ≤ ‖X‖ + ‖Y‖ := norm_add_le X Y
      have hnn : 0 ≤ ‖X + Y‖ := norm_nonneg _
      nlinarith [sq_nonneg (‖X‖ - ‖Y‖), norm_nonneg X, norm_nonneg Y]
    have hX : ‖X‖ ^ 2 ≤ B0 ^ 2 * ‖Delta m‖ ^ 2 := by
      have h1 : ‖X‖ = |phi m| * ‖Delta m‖ := by
        simp [X]
      have h2 : |phi m| ≤ B0 := hphi m (by omega)
      rw [h1, mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg (phi m)]) (sq_nonneg _)
    have hY : ‖Y‖ ^ 2 ≤ (B1 ^ 2 * ((m + 1 : ℕ) : ℝ) / N ^ 2) *
        ∑ u ∈ Finset.range m, ‖Delta u‖ ^ 2 := by
      have hsum_le : ‖Y‖ ≤ (B1 / N) * ∑ u ∈ Finset.range m, ‖Delta u‖ := by
        calc ‖Y‖
            ≤ ∑ u ∈ Finset.range m, ‖((phi u - phi (u + 1) : ℝ) : ℂ) * Delta u‖ :=
              norm_sum_le _ _
          _ = ∑ u ∈ Finset.range m, |phi u - phi (u + 1)| * ‖Delta u‖ := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ ∑ u ∈ Finset.range m, (B1 / N) * ‖Delta u‖ := by
              refine Finset.sum_le_sum fun u hu => ?_
              have hu' : u < h - 1 := by simpa [hm_def] using Finset.mem_range.mp hu
              exact mul_le_mul_of_nonneg_right (hdiff u hu') (norm_nonneg _)
          _ = (B1 / N) * ∑ u ∈ Finset.range m, ‖Delta u‖ := by
              rw [Finset.mul_sum]
      have hcs : (∑ u ∈ Finset.range m, ‖Delta u‖) ^ 2 ≤
          (m : ℝ) * ∑ u ∈ Finset.range m, ‖Delta u‖ ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range m) (f := fun u => ‖Delta u‖)
      have hsnn : 0 ≤ ∑ u ∈ Finset.range m, ‖Delta u‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1 : ‖Y‖ ^ 2 ≤ (B1 / N) ^ 2 * (∑ u ∈ Finset.range m, ‖Delta u‖) ^ 2 := by
        have hnn : 0 ≤ ‖Y‖ := norm_nonneg _
        have hrnn : 0 ≤ (B1 / N) * ∑ u ∈ Finset.range m, ‖Delta u‖ :=
          mul_nonneg (div_nonneg hB1 hN.le) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        nlinarith
      have h2 : (B1 / N) ^ 2 * (∑ u ∈ Finset.range m, ‖Delta u‖) ^ 2 ≤
          (B1 / N) ^ 2 * ((m : ℝ) * ∑ u ∈ Finset.range m, ‖Delta u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      have hmle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h3 : (B1 / N) ^ 2 * ((m : ℝ) * ∑ u ∈ Finset.range m, ‖Delta u‖ ^ 2) ≤
          (B1 ^ 2 * ((m + 1 : ℕ) : ℝ) / N ^ 2) * ∑ u ∈ Finset.range m, ‖Delta u‖ ^ 2 := by
        have : (B1 / N) ^ 2 * (m : ℝ) ≤ B1 ^ 2 * ((m + 1 : ℕ) : ℝ) / N ^ 2 := by
          rw [div_pow, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmle (sq_nonneg B1)) (sq_nonneg N)
        nlinarith
      linarith
    linarith
  · -- Part (b): substitute V u ≤ C * (u + 1) and h ≤ N / 4
    intro h V C B0 B1 N hh hC hB0 hB1 hN hhN hV
    have hVlast : V (h - 1) ≤ C * (h : ℝ) := by
      have := hV (h - 1) (by omega)
      have heq : ((h - 1 : ℕ) : ℝ) + 1 = (h : ℝ) := by
        have := Nat.sub_add_cancel hh
        exact_mod_cast this
      rwa [heq] at this
    have htri : ∀ m : ℕ, ∑ u ∈ Finset.range m, ((u : ℝ) + 1) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    have hsumV : ∑ u ∈ Finset.range (h - 1), V u ≤ C * ((h : ℝ) ^ 2 / 2) := by
      calc ∑ u ∈ Finset.range (h - 1), V u
          ≤ ∑ u ∈ Finset.range (h - 1), C * ((u : ℝ) + 1) := by
            refine Finset.sum_le_sum fun u hu => ?_
            exact hV u (lt_of_lt_of_le (Finset.mem_range.mp hu) (Nat.sub_le h 1))
        _ = C * ∑ u ∈ Finset.range (h - 1), ((u : ℝ) + 1) := by
            rw [← Finset.mul_sum]
        _ = C * (((h - 1 : ℕ) : ℝ) * (((h - 1 : ℕ) : ℝ) + 1) / 2) := by
            rw [htri]
        _ ≤ C * ((h : ℝ) ^ 2 / 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hC
            have h1 : ((h - 1 : ℕ) : ℝ) + 1 = (h : ℝ) := by
              have := Nat.sub_add_cancel hh
              exact_mod_cast this
            have h2 : ((h - 1 : ℕ) : ℝ) ≤ (h : ℝ) := by linarith
            rw [h1]
            nlinarith [Nat.cast_nonneg (α := ℝ) h]
    have hcoeff : 0 ≤ 2 * (B1 ^ 2 * (h : ℝ) / N ^ 2) := by positivity
    have hterm2 : 2 * (B1 ^ 2 * (h : ℝ) / N ^ 2) * ∑ u ∈ Finset.range (h - 1), V u ≤
        (B1 ^ 2 / 16) * C * (h : ℝ) := by
      have hstep : 2 * (B1 ^ 2 * (h : ℝ) / N ^ 2) * ∑ u ∈ Finset.range (h - 1), V u ≤
          2 * (B1 ^ 2 * (h : ℝ) / N ^ 2) * (C * ((h : ℝ) ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hsumV hcoeff
      have hsq : (h : ℝ) ^ 2 ≤ N ^ 2 / 16 := by
        have hnn : (0 : ℝ) ≤ h := Nat.cast_nonneg h
        nlinarith
      have hratio : (h : ℝ) ^ 2 / N ^ 2 ≤ 1 / 16 := by
        rw [div_le_iff₀ (sq_pos_of_pos hN)]
        linarith
      have hsimp : 2 * (B1 ^ 2 * (h : ℝ) / N ^ 2) * (C * ((h : ℝ) ^ 2 / 2)) =
          B1 ^ 2 * C * (h : ℝ) * ((h : ℝ) ^ 2 / N ^ 2) := by ring
      have hnn2 : 0 ≤ B1 ^ 2 * C * (h : ℝ) := by positivity
      calc 2 * (B1 ^ 2 * (h : ℝ) / N ^ 2) * ∑ u ∈ Finset.range (h - 1), V u
          ≤ B1 ^ 2 * C * (h : ℝ) * ((h : ℝ) ^ 2 / N ^ 2) := by linarith
        _ ≤ B1 ^ 2 * C * (h : ℝ) * (1 / 16) := mul_le_mul_of_nonneg_left hratio hnn2
        _ = (B1 ^ 2 / 16) * C * (h : ℝ) := by ring
    have hterm1 : 2 * B0 ^ 2 * V (h - 1) ≤ 2 * B0 ^ 2 * C * (h : ℝ) := by
      have := mul_le_mul_of_nonneg_left hVlast (show 0 ≤ 2 * B0 ^ 2 by positivity)
      linarith
    linarith
  · -- Part (c): exponentiation bound
    intro delta c C0 L M Q hd hc hC0 hL h1 hM hQ hineq
    have hlogL : 0 < Real.log L := Real.log_pos hL
    have hpos1d : 0 < 1 + delta := by linarith
    have hlognn : 0 ≤ Real.log (C0 * Real.log L) := Real.log_nonneg h1
    have hbase_nn : 0 ≤ Real.log (C0 * Real.log L) / c := div_nonneg hlognn hc.le
    have hrpow : Real.log (C0 * Real.log L) / c ≤ (M / Q) ^ (1 / (1 + delta)) := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn (1 + delta)) hineq
        (div_nonneg zero_le_one hpos1d.le)
      rw [← Real.rpow_mul hbase_nn, mul_one_div_cancel hpos1d.ne', Real.rpow_one] at h
      exact h
    have hmul : Real.log (C0 * Real.log L) ≤ c * (M / Q) ^ (1 / (1 + delta)) := by
      have := mul_le_mul_of_nonneg_left hrpow hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    have hexp : Real.exp (-c * (M / Q) ^ (1 / (1 + delta))) ≤ (C0 * Real.log L)⁻¹ := by
      have h1' : -c * (M / Q) ^ (1 / (1 + delta)) ≤ -Real.log (C0 * Real.log L) := by linarith
      calc Real.exp (-c * (M / Q) ^ (1 / (1 + delta)))
          ≤ Real.exp (-Real.log (C0 * Real.log L)) := Real.exp_le_exp.mpr h1'
        _ = (Real.exp (Real.log (C0 * Real.log L)))⁻¹ := Real.exp_neg _
        _ = (C0 * Real.log L)⁻¹ := by rw [Real.exp_log (mul_pos hC0 hlogL)]
    calc Real.exp (-c * (M / Q) ^ (1 / (1 + delta))) * Real.log L
        ≤ (C0 * Real.log L)⁻¹ * Real.log L := mul_le_mul_of_nonneg_right hexp hlogL.le
      _ = 1 / C0 := by field_simp [hC0.ne', hlogL.ne']
  · -- Part (d): simple square root rearrangement
    intro c y U V hc hy hU hV hineq
    rw [le_div_iff₀ (by positivity)]
    have hsq : (U * (2 * V)) ^ 2 ≤ (c * Real.sqrt y) ^ 2 := by
      rw [mul_pow c (Real.sqrt y), Real.sq_sqrt hy.le]
      have hrew : (U * (2 * V)) ^ 2 = c ^ 2 * ((2 / c) ^ 2 * U ^ 2 * V ^ 2) := by
        field_simp [hc.ne']
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hineq (sq_nonneg c)
    nlinarith [Real.sqrt_nonneg y, mul_pos hU hV, mul_nonneg hc.le (Real.sqrt_nonneg y)]
  · -- Part (e): sum of 1/sqrt(q) ≤ 2 * sqrt(Q) and power matching
    intro Q M N L C1 C hQ hN hL hC1 hC hQle hM
    have hsum_inv_sqrt : ∀ n : ℕ,
        ∑ q ∈ Finset.Icc 1 n, (1 : ℝ) / Real.sqrt (q : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnotmem : n + 1 ∉ Finset.Icc 1 n := by
          simp [Finset.mem_Icc]
        rw [hsplit, Finset.sum_insert hnotmem]
        have hs1 : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
        have hs0 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
        have hstep : (1 : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
            2 * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) := by
          rw [div_le_iff₀ hs1]
          have hsq1 : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = (n : ℝ) + 1 := by
            rw [Real.sq_sqrt (by positivity)]; push_cast; rfl
          have hsq0 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
          have hle : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt (by push_cast; linarith)
          nlinarith
        linarith
    have hMpos : 0 < M := by rw [hM]; positivity
    have hQpos : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
    have hfac : ∑ q ∈ Finset.Icc 1 Q,
        (M / Real.sqrt (q : ℝ)) * ((Q : ℝ) / M) ^ 2 * (N * (Q : ℝ) * L / M ^ 2) =
        (N * (Q : ℝ) ^ 3 * L / M ^ 3) * ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / Real.sqrt (q : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      field_simp [hMpos.ne']
    rw [hfac]
    have hbound1 : (N * (Q : ℝ) ^ 3 * L / M ^ 3) *
        ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / Real.sqrt (q : ℝ) ≤
        2 * N * M * (((Q : ℝ) ^ 3 * Real.sqrt (Q : ℝ) * L) / M ^ 4) := by
      have hnn : 0 ≤ N * (Q : ℝ) ^ 3 * L / M ^ 3 := by positivity
      calc (N * (Q : ℝ) ^ 3 * L / M ^ 3) * ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / Real.sqrt (q : ℝ)
          ≤ (N * (Q : ℝ) ^ 3 * L / M ^ 3) * (2 * Real.sqrt (Q : ℝ)) :=
            mul_le_mul_of_nonneg_left (hsum_inv_sqrt Q) hnn
        _ = 2 * N * M * (((Q : ℝ) ^ 3 * Real.sqrt (Q : ℝ) * L) / M ^ 4) := by
            field_simp [hMpos.ne']
    have hQrpow : (Q : ℝ) ^ 3 * Real.sqrt (Q : ℝ) = (Q : ℝ) ^ ((7 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Q : ℝ) 3, ← Real.rpow_add hQpos]
      norm_num
    have hQpow_le : (Q : ℝ) ^ ((7 : ℝ) / 2) ≤ C1 ^ ((7 : ℝ) / 2) * L ^ 7 := by
      calc (Q : ℝ) ^ ((7 : ℝ) / 2)
          ≤ (C1 * L ^ 2) ^ ((7 : ℝ) / 2) := Real.rpow_le_rpow hQpos.le hQle (by norm_num)
        _ = C1 ^ ((7 : ℝ) / 2) * (L ^ 2) ^ ((7 : ℝ) / 2) :=
            Real.mul_rpow hC1.le (sq_nonneg L)
        _ = C1 ^ ((7 : ℝ) / 2) * L ^ 7 := by
            congr 1
            rw [← Real.rpow_natCast L 2, ← Real.rpow_mul hL.le]
            norm_num
    have hfrac_le : ((Q : ℝ) ^ 3 * Real.sqrt (Q : ℝ) * L) / M ^ 4 ≤
        C1 ^ ((7 : ℝ) / 2) / C ^ 4 := by
      rw [hQrpow, hM]
      have hnum : (Q : ℝ) ^ ((7 : ℝ) / 2) * L ≤ C1 ^ ((7 : ℝ) / 2) * L ^ 8 := by
        calc (Q : ℝ) ^ ((7 : ℝ) / 2) * L
            ≤ (C1 ^ ((7 : ℝ) / 2) * L ^ 7) * L := mul_le_mul_of_nonneg_right hQpow_le hL.le
          _ = C1 ^ ((7 : ℝ) / 2) * L ^ 8 := by ring
      have hden : (C * L ^ 2) ^ 4 = C ^ 4 * L ^ 8 := by ring
      rw [hden]
      calc (Q : ℝ) ^ ((7 : ℝ) / 2) * L / (C ^ 4 * L ^ 8)
          ≤ (C1 ^ ((7 : ℝ) / 2) * L ^ 8) / (C ^ 4 * L ^ 8) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = C1 ^ ((7 : ℝ) / 2) / C ^ 4 := by
            field_simp [hC.ne', hL.ne']
    exact hbound1.trans (mul_le_mul_of_nonneg_left hfrac_le (by positivity))
