import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueBoundAssembly.DisjointUnion
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.AntiLam

noncomputable section
namespace Arithmetic.E.WidthExponentTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open Arithmetic.ScaleRegime (subringInProof sumIffAeval erImpl valuationIdentity_5)

private theorem logLeMax {R x u e r : ℝ} (hx : 1 ≤ x) (hu : 0 ≤ u) (he : e ≤ u) (hr : r ≤ R - 1) : e + r * ((5 * x - 4) * u + 4 * u) ≤ (5 * (R * x) - 4) * u := by
  have h₁ : r * (5 * x * u) ≤ (R - 1) * (5 * x * u) :=
    mul_le_mul_of_nonneg_right hr (mul_nonneg (by linarith) hu)
  nlinarith [mul_nonneg (sub_nonneg.2 hx) hu]

private theorem exceptionalLeLogHeight {R x L r : ℝ} (hx : 1 ≤ x) (hL : 0 ≤ L) (hr : r ≤ R - 1) :
    L + r * ((2 * x - 1) * L + L) ≤ (2 * (R * x) - 1) * L := by
  have h₁ : r * (2 * x * L) ≤ (R - 1) * (2 * x * L) :=
    mul_le_mul_of_nonneg_right hr (mul_nonneg (by linarith) hL)
  nlinarith [mul_nonneg (sub_nonneg.2 hx) hL]

private theorem mulLeLog_7 {J Δ : ℝ} (hJImpl : 1 ≤ J) (hΔ : 1 ≤ 30 * Δ) :
    2 * J ≤ 30 * Δ * (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := by
  have differentiableOnEqExp : 0 ≤ Real.log J := Real.log_nonneg hJImpl
  have hN : 2 * Real.log J + 2 ≤ ⌊2 * Real.log J + 3⌋₊ := by
    linarith [Nat.lt_floor_add_one (2 * Real.log J + 3)]
  have mulMemOfReal : Real.exp (1 / 2) ≤ 5 / 3 := by
    refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  have hpowImpl : (1 : ℝ) ≤ (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := one_le_pow₀ (by norm_num)
  calc 2 * J ≤ Real.exp 1 * J := by gcongr; linarith [Real.exp_one_gt_d9]
    _ = Real.exp (Real.log J + 1) := by rw [Real.exp_add, Real.exp_log (by linarith)]; ring
    _ ≤ Real.exp (⌊2 * Real.log J + 3⌋₊ * (1 / 2)) := by gcongr; linarith
    _ ≤ (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := by rw [Real.exp_nat_mul]; gcongr
    _ ≤ 30 * Δ * (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := le_mul_of_one_le_left (by positivity) hΔ

private theorem lamBound_14 [K : subringInProof] {n : ℕ} [Arithmetic.ScaleRegime.Bd (n : ℝ)] [Arithmetic.ScaleRegime.Bd ((10 : ℕ) : ℝ)]
    {s : Sc} (hs : subringInProof.SubringLamCondition s) : 16 ≤ sumIffAeval s ∧ sumIffAeval s ≤ s.lam ∧ 20 ≤ s.logSubIff n 10 ∧ 0 ≤ valuationIdentity_5 s ∧
      valuationIdentity_5 s ≤ s.lam ∧ s.lam ^ 219 + valuationIdentity_5 s * (n * (s.logSubIff n 10 + 1)) ≤ s.lam ^ 256 ∧ (n : ℝ) ≤ s.lam ∧
      s.lam ^ 530 ≤ s.J := by
  have ht := Arithmetic.ScaleRegime.iffSubIffSubring.1 (Arithmetic.ScaleRegime.evalEqDep 16 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))) s hs
  obtain ⟨ht2Impl, htlImpl, -⟩ := Arithmetic.ScaleRegime.iffSubIffSubring.1 Arithmetic.ScaleRegime.lamBound_2 s hs
  obtain ⟨hΔ, hAevalNeDiscr, -⟩ := Arithmetic.ScaleRegime.iffSubIffSubring.1 (Arithmetic.ScaleRegime.mulLePow_2 n (C₀ := 10) (by norm_num)) s hs
  obtain ⟨σ₀, σ⟩ := Arithmetic.ScaleRegime.iffSubIffSubring.1 Arithmetic.ScaleRegime.lamNonneg s hs
  change 0 ≤ valuationIdentity_5 s at σ₀
  change valuationIdentity_5 s ≤ s.lam at σ
  have hn := Arithmetic.ScaleRegime.iffSubIffSubring.1 (Arithmetic.ScaleRegime.aevalIdentity_9 _ 1 (Arithmetic.ScaleRegime.addLeSubring_3 n 10)
    (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))) s hs
  have hT := Arithmetic.ScaleRegime.addLeSubring n
  have hl : 2 ≤ s.lam := by linarith
  have hLamEqBy_20 : (n : ℝ) * (s.logSubIff n 10 + 1) ≤ s.lam := by
    refine le_trans ?_ hn
    push_cast at hAevalNeDiscr ⊢
    rw [pow_one]
    have h₀ : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith [mul_le_mul_of_nonneg_left hAevalNeDiscr h₀]
  have h₂ : s.lam ^ 2 ≤ s.lam ^ 219 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₃ : 2 * s.lam ^ 219 ≤ s.lam ^ 256 := by
    calc 2 * s.lam ^ 219 ≤ s.lam * s.lam ^ 219 := by gcongr
      _ = s.lam ^ 220 := by ring
      _ ≤ s.lam ^ 256 := pow_le_pow_right₀ (by linarith) (by norm_num)
  refine ⟨ht, htlImpl, hΔ, σ₀, σ, ?_, by linarith [hs.1], hs.lamBound_13 K.hBeBound⟩
  have := mul_le_mul σ hLamEqBy_20 (by positivity) (by linarith)
  nlinarith [sq s.lam]

private theorem addLePow_30 {J lam σ n i w h : ℝ} (hl : 2 ≤ lam) (hJImpl : lam ^ 530 ≤ J)
    (hσ : σ ≤ lam) (hn : n ≤ lam) (hi₀ : 0 ≤ i) (hi : i ≤ n) (hw₀ : 0 ≤ w) (hw : w ≤ 2 * J)
    (hh : h ≤ lam ^ 257) : σ * i * w + h ≤ J ^ 2 / 2 := by
  have hlam : 4 * lam ^ 258 ≤ J := by
    calc 4 * lam ^ 258 ≤ lam ^ 272 * lam ^ 258 := by
          gcongr
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ lam ^ 2 := by gcongr
            _ ≤ lam ^ 272 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = lam ^ 530 := by ring
      _ ≤ J := hJImpl
  have h₁ : σ * i * w ≤ lam * lam * (2 * J) := by
    gcongr
    linarith
  have h₂ : 2 * lam ^ 2 ≤ lam ^ 258 := by
    calc 2 * lam ^ 2 ≤ lam ^ 256 * lam ^ 2 := by
          gcongr
          exact (show (2 : ℝ) ≤ lam ^ 1 by simpa using hl).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
      _ = lam ^ 258 := by ring
  have h₃ : lam ^ 257 ≤ lam ^ 258 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₄ : 0 ≤ lam ^ 258 := by positivity
  have hJ1 : 1 ≤ J := le_trans (by nlinarith) hlam
  nlinarith [mul_le_mul_of_nonneg_left hlam (show 0 ≤ J by linarith)]

set_option maxRecDepth 2048 in
theorem leastSymDistinct : ArithmeticCondition_76 := by
  intro least symDistinct K A d C n s _ _ _ 𝒮 hA adm hF hR
  have hs := adm.ok
  obtain ⟨ht, htlImpl, hΔ, σ₀, σ, hσ, hnl, hJlImpl⟩ := lamBound_14 (n := n) hs
  have wide : SubringOrderExponentTestData n s := ⟨adm.order, by have := adm.exponent; omega, hs⟩
  have hl : 2 ≤ s.lam := by linarith
  have hJImpl : 1 ≤ s.J := le_trans (one_le_pow₀ (by linarith)) hJlImpl
  set L := s.lam ^ 256 with hL
  have hnGe : 0 ≤ L := by positivity
  set R := 2 * Real.log s.J + 4
  have hR1 : 1 ≤ R := by linarith [Real.log_nonneg hJImpl]
  set N := ⌊2 * Real.log s.J + 3⌋₊
  have realInProof_33 : (N : ℝ) ≤ R - 1 := by
    have := Nat.floor_le (show 0 ≤ 2 * Real.log s.J + 3 by linarith [Real.log_nonneg hJImpl])
    linarith
  set u := arithmeticInProof_22 (sumIffAeval s) with hu
  set v := √(sumIffAeval s) with hvImpl
  have hPowEqAlgebraMap : 4 ≤ v := Real.le_sqrt_of_sq_le (by linarith)
  have hvv : v * v = sumIffAeval s := Real.mul_self_sqrt (by linarith)
  have hv0Impl : 0 < v := by linarith
  have minimalPeriodInProof : 0 ≤ u := by
    rw [hu, arithmeticInProof_22, ← hvImpl]
    exact div_nonneg (pow_nonneg (inv_nonneg.2 (by linarith)) _) hv0Impl.le
  have hMulIdentity_103 : erImpl s 5 = v * u := by
    rw [hu, arithmeticInProof_22, erImpl, ← hvImpl]
    field_simp
  have hMulEqBy_49 : 2 * erImpl s 6 ≤ u := by
    have h6Impl : erImpl s 6 = erImpl s 5 * (v⁻¹ * v⁻¹) := by
      rw [erImpl, erImpl, ← hvv]
      ring
    have h5 : u = erImpl s 5 * v⁻¹ := by rw [hMulIdentity_103]; field_simp
    have hb : v⁻¹ ≤ 1 / 4 := by rw [← one_div]; gcongr
    have hb₀ : 0 ≤ v⁻¹ := by positivity
    have he₀ : 0 ≤ erImpl s 5 := by rw [erImpl]; positivity
    rw [h6Impl, h5]
    nlinarith [mul_nonneg (mul_nonneg he₀ hb₀) (show 0 ≤ 1 - 2 * v⁻¹ by linarith)]
  have hLam_9 : 0 ≤ erImpl s 6 := by rw [erImpl]; positivity
  have hpowImpl : ∀ i ≤ n, 5 * R ^ i * u ≤ erImpl s 5 := fun i hi => by
    rw [hMulIdentity_103]
    have h₁ : R ^ i ≤ R ^ n := pow_le_pow_right₀ hR1 hi
    have h₂ : 5 * R ^ n ≤ v := hR
    have hbound : 5 * R ^ i ≤ v :=
      (mul_le_mul_of_nonneg_left h₁ (by norm_num)).trans h₂
    exact mul_le_mul_of_nonneg_right hbound minimalPeriodInProof
  have carrierInProof_15 : ∀ i ≤ n, 2 * R ^ i * L ≤ s.lam ^ 257 := fun i hi => by
    have h₁ : R ^ i ≤ R ^ n := pow_le_pow_right₀ hR1 hi
    have h₂ : 5 * R ^ n ≤ v := hR
    have h₃ : v ≤ sumIffAeval s := by
      rw [← hvv]
      exact le_mul_of_one_le_right hv0Impl.le (by linarith only [hPowEqAlgebraMap])
    have : 2 * R ^ i ≤ s.lam := by linarith
    calc 2 * R ^ i * L ≤ s.lam * L := by gcongr
      _ = s.lam ^ 257 := by rw [hL]; ring
  have mulMemOfReal : ∀ (i w h : ℝ), 0 ≤ i → i ≤ n → 0 ≤ w → w ≤ 2 * s.J → h ≤ s.lam ^ 257 →
      valuationIdentity_5 s * i * w + h ≤ s.J ^ 2 / 2 := fun i w h hi₀ hi hw₀ hw hh =>
    addLePow_30 hl hJlImpl σ hnl hi₀ hi hw₀ hw hh
  have main : ∀ j ≤ n, ∀ z : ℝ, 10 * s.logSubIff n 10 ≤ z → z ≤ 2 * s.J →
      Arithmetic.ScaleRegime.IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.G j) z ((5 * R ^ j - 4) * u) (valuationIdentity_5 s * j * z + (2 * R ^ j - 1) * L) := by
    intro j
    induction j with
    | zero =>
      intro _ z hz₁ hz₂
      have h0 := Arithmetic.ScaleRegime.iffSubIffSubring.1 (Arithmetic.ScaleRegime.arithmeticInProof_30 (n := n) hA le_rfl 2 6) s hs 𝒮 z hz₁ hz₂
      refine Arithmetic.ScaleRegime.arithmeticInProof_23 h0 (by simp; linarith) ?_
      simp only [pow_zero, Nat.cast_zero, mul_zero, zero_mul, zero_add]
      linarith [one_le_pow₀ (M₀ := ℝ) (n := 256) (by linarith : (1 : ℝ) ≤ s.lam)]
    | succ j ih =>
      intro hj z hz₁ hz₂
      have hx : 1 ≤ R ^ j := one_le_pow₀ hR1
      have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      let P : ℕ → ℝ → ℝ → Prop := fun r _ w => Arithmetic.ScaleRegime.IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) w
        (2 * erImpl s 6 + r * ((5 * R ^ j - 4) * u + 4 * u))
        (valuationIdentity_5 s * ((j : ℝ) + 1) * w + L + r * ((2 * R ^ j - 1) * L + L))
      have hE : ∀ r : ℕ, r ≤ N → 2 * erImpl s 6 + r * ((5 * R ^ j - 4) * u + 4 * u) ≤ (5 * R ^ (j + 1) - 4) * u :=
        fun r hr => by
          rw [pow_succ, mul_comm _ R]
          exact logLeMax hx minimalPeriodInProof (by linarith) ((Nat.cast_le.2 hr).trans realInProof_33)
      have hH : ∀ r : ℕ, r ≤ N → L + r * ((2 * R ^ j - 1) * L + L) ≤ (2 * R ^ (j + 1) - 1) * L :=
        fun r hr => by
          rw [pow_succ, mul_comm _ R]
          exact exceptionalLeLogHeight hx hnGe ((Nat.cast_le.2 hr).trans realInProof_33)
      have base : ∀ (r : ℕ) (w : ℝ), 10 * s.logSubIff n 10 ≤ w → w ≤ 30 * s.logSubIff n 10 → P r 1 w := fun r w h₁ h₂ => by
        refine Arithmetic.ScaleRegime.arithmeticInProof_23 (least 𝒮 hA adm hF (j + 1) hj w (by linarith) h₂) ?_ ?_
        · have hcoefficient : 0 ≤ 5 * R ^ j - 4 := by linarith only [hx]
          have hterm : 0 ≤ (r : ℝ) * ((5 * R ^ j - 4) * u + 4 * u) :=
            mul_nonneg r.cast_nonneg
              (add_nonneg (mul_nonneg hcoefficient minimalPeriodInProof)
                (mul_nonneg (by norm_num) minimalPeriodInProof))
          linarith only [hterm, hLam_9]
        · have hcoefficient : 0 ≤ 2 * R ^ j - 1 := by linarith only [hx]
          have : 0 ≤ (r : ℝ) * ((2 * R ^ j - 1) * L + L) :=
            mul_nonneg r.cast_nonneg (add_nonneg (mul_nonneg hcoefficient hnGe) hnGe)
          have : 0 ≤ valuationIdentity_5 s * ((j : ℝ) + 1) * w := mul_nonneg (by positivity) (by linarith)
          linarith
      have step : ∀ r < N, ∀ (α w : ℝ), 30 * s.logSubIff n 10 ≤ w → w ≤ 2 * s.J → 1 - r * 0 ≤ α → α ≤ 1 →
          P r α (w / 2 + s.logSubIff n 10) → P (r + 1) (α - 0) w := fun r hr α w h₁ h₂ _ _ H => by
        obtain ⟨-, q₁, q₂⟩ := TranscendentalAevalCondition.oneLeLog (show 0 ≤ w by linarith)
        have hr' : (r : ℝ) ≤ R - 1 := (Nat.cast_le.2 hr.le).trans realInProof_33
        have H₂ := ih (by omega) (w - Real.log (expSubIff w)) (by linarith) (by linarith)
        have e₁ := hE r hr.le
        have d₁ := hH r hr.le
        have p₁ := hpowImpl (j + 1) hj
        have p₀ := hpowImpl j (by omega)
        have g₁ := carrierInProof_15 (j + 1) hj
        have g₀ := carrierInProof_15 j (by omega)
        have i₀ : (5 * R ^ j - 4) * u = 5 * R ^ j * u - 4 * u := by ring
        have i₁ : (5 * R ^ (j + 1) - 4) * u = 5 * R ^ (j + 1) * u - 4 * u := by ring
        have i₂ : (2 * R ^ j - 1) * L = 2 * R ^ j * L - L := by ring
        have i₃ : (2 * R ^ (j + 1) - 1) * L = 2 * R ^ (j + 1) * L - L := by ring
        have hε₂ : (5 * R ^ j - 4) * u ≤ erImpl s 5 := by linarith
        have hPowBound_73 : valuationIdentity_5 s * ((j : ℝ) + 1) * (w / 2 + s.logSubIff n 10) + L + r * ((2 * R ^ j - 1) * L + L) ≤
            s.J ^ 2 / 2 := by
          have := mulMemOfReal ((j : ℝ) + 1) (w / 2 + s.logSubIff n 10) (L + r * ((2 * R ^ j - 1) * L + L)) (by positivity) hj'
            (by linarith) (by linarith) (by linarith)
          linarith
        have hPowBound_75 := mulMemOfReal j (w - Real.log (expSubIff w)) ((2 * R ^ j - 1) * L) j.cast_nonneg (by linarith) (by linarith)
          (by linarith) (by linarith)
        have D := symDistinct (j := j) 𝒮 w (2 * erImpl s 6 + r * ((5 * R ^ j - 4) * u + 4 * u)) ((5 * R ^ j - 4) * u)
          (valuationIdentity_5 s * ((j : ℝ) + 1) * (w / 2 + s.logSubIff n 10) + L + r * ((2 * R ^ j - 1) * L + L))
          (valuationIdentity_5 s * j * (w - Real.log (expSubIff w)) + (2 * R ^ j - 1) * L) hA wide hF (by omega) h₁ h₂
          (by linarith) hε₂ hPowBound_73 hPowBound_75 H H₂
        refine Arithmetic.ScaleRegime.arithmeticInProof_23 D (le_of_eq (by push_cast; ring)) ?_
        have hscImpl := mul_le_mul_of_nonneg_left (TranscendentalAevalCondition.addBound_51 (Δ := s.logSubIff n 10) j.cast_nonneg hj'
          (by linarith) q₁ q₂) σ₀
        push_cast
        linear_combination hscImpl + hσ
      obtain ⟨α, -, -, HP⟩ := TranscendentalAevalCondition.mulBoundInProof_20 (P := P) (Z := 2 * s.J) (h := 0) (N := N) (by linarith) le_rfl
        base step N le_rfl z hz₁ hz₂ (hz₂.trans (mulLeLog_7 hJImpl (by linarith)))
      refine Arithmetic.ScaleRegime.arithmeticInProof_23 HP (hE N le_rfl) ?_
      push_cast
      linarith [hH N le_rfl]
  exact main

end Arithmetic.E.WidthExponentTheory
