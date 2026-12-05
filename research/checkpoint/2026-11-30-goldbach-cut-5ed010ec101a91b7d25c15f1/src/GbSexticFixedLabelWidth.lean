import GbSexticTerminalWidthSlice

namespace GoldbachSexticFixedLabelWidth

open OAI OAI.CompletedGauss OAI.SevenEighths.InverseTerminalWidths
open scoped Classical BigOperators

local notation "Eis" => OAI.ActualEisensteinCubic.O

theorem empty_slot_reflected_exponent_le
    {H S B n b a T τ η : ℝ}
    (hS : 0 ≤ S) (hB : 0 ≤ B) (hn : 0 ≤ n) (hb : 0 ≤ b)
    (ha : -η ≤ a) (hη : 0 ≤ η) (hwindow : n + 3 * b + a ≤ T + τ) :
    reflectedExponent 0 H S B 0 n b a T ≤
      max H (T - S - B + τ) + 5 * η / 3 := by
  have hhalf : 0 ≤ (n + 0) / 3 := by linarith only [hn]
  have htail : 0 ≤ max 0 (T - n - 3 * b - a) := le_max_left 0 _
  unfold reflectedExponent hybridSaving
  rw [min_eq_left hhalf, min_eq_right hn]
  by_cases hcase : n + b ≤ H
  · rw [max_eq_left hcase]
    linarith only [hS, hB, hb, ha, hη, htail, le_max_left H (T - S - B + τ)]
  · rw [max_eq_right (le_of_not_ge hcase)]
    linarith only [hb, ha, hwindow, htail, le_max_right H (T - S - B + τ)]

theorem fixed_label_reflected_width
    {ι : Type*} [Fintype ι]
    (I F B R D : Ideal Eis) (hI : I ≠ 0) (hF : F ≠ 0) (hB : B ≠ 0)
    (hR : R ≠ 0) (hD : D ≠ 0)
    (P : ι → Ideal Eis) [∀ i, (P i).IsMaximal]
    (hcop : Pairwise (fun i j => IsCoprime (P i) (P j)))
    (hpool : ∀ i, P i ∣ I * (B * F * (R * D)))
    (hres : ∀ i, ¬ P i ∣ rowResidualPart I (B * F * (R * D)))
    (e : ι → Fin 3) {Z k y r ν u v H Ck CO CH Cf τ η ε : ℝ}
    (hZ : 1 < Z) (hCk : 0 < Ck) (hCO : 0 < CO) (hCH : 0 < CH) (hCf : 0 < Cf)
    (hIcap : (Ideal.absNorm I : ℝ) ≤ Ck * Z ^ (k - 6 * u))
    (hpowerful : Z ^ v / CO ≤ (Ideal.absNorm (rowPowerfulPart I) : ℝ))
    (hresidual : Z ^ H / CH ≤ (Ideal.absNorm (rowResidualPart I (B * F * (R * D))) : ℝ))
    (hFcap : (Ideal.absNorm F : ℝ) ≤ Cf * Z ^ ν)
    (hRcap : normWidth Z R ≤ r) (hDcap : normWidth Z D ≤ u)
    (hphysError : Real.log (CH * Ck * CO) / Real.log Z ≤ ε)
    (hdualError : Real.log (widthConstant B Ck CO CH Cf) / Real.log Z ≤ ε)
    {n b a : ℝ} (hn : 0 ≤ n) (hb : 0 ≤ b) (ha : -η ≤ a)
    (hη : 0 ≤ η) (hτ : 0 ≤ τ) :
    let j := fun i => completedLocalExponent I F (P i)
    let T := terminalDualWidth Z H 0 y P j e
    let S := normWidth Z (reflectionExtractedDivisor P j e 0)
    let B' := normWidth Z (reflectionExtractedDivisor P j e 2)
    n + 3 * b + a ≤ T + τ →
    reflectedExponent 0 H S B' 0 n b a T ≤
      max (k - 6 * u - v) (2 * k - 11 * u - v + r + ν - y) + ε + τ + 5 * η / 3 := by
  dsimp only
  intro hwindow
  have hRpos := OAI.SevenEighths.InverseMoment.actual_ideal_norm_pos R hR
  have hDpos := OAI.SevenEighths.InverseMoment.actual_ideal_norm_pos D hD
  have hRD : normWidth Z (R * D) ≤ r + u := by
    simp only [normWidth, map_mul, Nat.cast_mul, Real.logb_mul hRpos.ne' hDpos.ne']
    exact add_le_add hRcap hDcap
  have hp := physical_residual_width I (B * F * (R * D)) hI
    Z (k - 6 * u) v H Ck CO CH hZ hCk hCO hCH hIcap hpowerful hresidual
  have ht := terminal_common_width I F B (R * D) hI hF hB (mul_ne_zero hR hD) P
    hcop hpool hres e Z (k - 6 * u) v H ν 0 y Ck CO CH Cf hZ hCk hCO hCH hCf
    hIcap hpowerful hresidual hFcap
  have hpart (i : Fin 3) :
      0 ≤ normWidth Z (reflectionExtractedDivisor P (fun j => completedLocalExponent I F (P j)) e i) :=
    normWidth_nonneg Z hZ _ (reflectionExtractedDivisor_ne_zero P (fun x => NeZero.ne (P x)) _ e i)
  apply (empty_slot_reflected_exponent_le (hpart 0) (hpart 2) hn hb ha hη hwindow).trans
  have hl := le_max_left (k - 6 * u - v) (2 * k - 11 * u - v + r + ν - y)
  have hr := le_max_right (k - 6 * u - v) (2 * k - 11 * u - v + r + ν - y)
  apply add_le_add_left (max_le ?_ ?_)
  · linarith only [hp, hphysError, hl, hτ]
  · linarith only [ht, hRD, hdualError, hr]

theorem critical_reflected_budget
    {k y r ν u v η E : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u)
    (hK : k + 3 * r / 2 ≤ 14 / 15 + 1 / 1000) (hY : y + ν + r ≤ 1)
    (hη : η ≤ 1 / 1000)
    (hcritical : 1 - r + 149 / 1200 < k / 3 + 5 * y / 6 + η)
    (hE : E ≤ max (k - 6 * u - v) (2 * k - 11 * u - v + r + ν - y) + 1 / 100) :
    1 / 10 + η + r + 2 * ν + v / 2 + E ≤
      1 - r + 149 / 1200 - 1 / 50 - 6 * u - v / 2 := by
  have hscale : 14611 / 15000 + 2 * r / 5 < y + r :=
    by linarith only [hK, hη, hcritical]
  by_cases hcase : 2 * k - 11 * u - v + r + ν - y ≤ k - 6 * u - v
  · rw [max_eq_left hcase] at hE
    linarith only [hr, hK, hY, hη, hscale, hE]
  · rw [max_eq_right (le_of_not_ge hcase)] at hE
    linarith only [hr, hu, hK, hY, hη, hscale, hE]

theorem critical_reflected_power_budget
    {Z k y r ν u v η E : ℝ} (hZ : 1 ≤ Z) (hr : 0 ≤ r) (hu : 0 ≤ u)
    (hK : k + 3 * r / 2 ≤ 14 / 15 + 1 / 1000) (hY : y + ν + r ≤ 1)
    (hη : η ≤ 1 / 1000)
    (hcritical : 1 - r + 149 / 1200 < k / 3 + 5 * y / 6 + η)
    (hE : E ≤ max (k - 6 * u - v) (2 * k - 11 * u - v + r + ν - y) + 1 / 100) :
    Z ^ (1 / 10 + η + r + 2 * ν + v / 2) * Z ^ E ≤
      Z ^ (1 - r + 149 / 1200 - 1 / 50) * Z ^ (-(6 * u)) * Z ^ (-(v / 2)) := by
  have hZpos := zero_lt_one.trans_le hZ
  rw [← Real.rpow_add hZpos, ← Real.rpow_add hZpos, ← Real.rpow_add hZpos]
  apply Real.rpow_le_rpow_of_exponent_le hZ
  calc
    _ ≤ 1 - r + 149 / 1200 - 1 / 50 - 6 * u - v / 2 :=
      critical_reflected_budget hr hu hK hY hη hcritical hE
    _ = _ := by ring

theorem stock_margin_excludes_a_critical_point :
    let k : ℝ := 467 / 500
    let y : ℝ := 39 / 40
    let ν : ℝ := 1 / 40
    let η : ℝ := 1 / 1000
    k ≤ 14 / 15 + 1 / 1000 ∧ y + ν ≤ 1 ∧
      1 + 149 / 1200 < k / 3 + 5 * y / 6 + η ∧
      ¬ ∃ N hhat d cstar margin η' : ℝ,
          y = N - 3 * hhat ∧
          OAI.SevenEighths.InverseMoment.CanonicalMargins (N + ν) k 0 0 margin ∧
          cstar / 2 ≤ margin ∧ ν ≤ d ∧ hhat ≤ d + η' ∧
          d ≤ cstar / 200 ∧ η' ≤ cstar / 100000 := by
  norm_num only
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rintro ⟨N, hhat, d, cstar, margin, η', hN, hmargin, hc, hv, hh, hd, hη⟩
  exact (by linarith only [hN, hmargin.1, hc, hv, hh, hd, hη] : False)

theorem long_column_exact_reflection_budget
    {k y r ν u v E : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u)
    (hK : k + 3 * r / 2 ≤ 14 / 15 + 1 / 1000) (hY : y + ν + r ≤ 1)
    (hlong : 943 / 1000 ≤ y + r)
    (hE : E ≤ max (k - 6 * u - v) (2 * k - 11 * u - v + r + ν - y) + 1 / 100) :
    E ≤ 1 - r - 1 / 150 - 6 * u - v := by
  by_cases hcase : 2 * k - 11 * u - v + r + ν - y ≤ k - 6 * u - v
  · rw [max_eq_left hcase] at hE
    linarith only [hr, hK, hE]
  · rw [max_eq_right (le_of_not_ge hcase)] at hE
    linarith only [hu, hK, hY, hlong, hE]

theorem long_column_profile_reflection_budget
    {k y r ν u v E : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u)
    (hK : k + 3 * r / 2 ≤ 14 / 15 + 1 / 1000) (hY : y + ν + r ≤ 1)
    (hlong : 47 / 50 ≤ y + r)
    (hE : E ≤ max (k - 6 * u - v) (2 * k - 11 * u - v + r + ν - y) + 1 / 100) :
    E ≤ 1 - r - 1 / 750 - 6 * u - v := by
  by_cases hcase : 2 * k - 11 * u - v + r + ν - y ≤ k - 6 * u - v
  · rw [max_eq_left hcase] at hE
    linarith only [hr, hK, hE]
  · rw [max_eq_right (le_of_not_ge hcase)] at hE
    linarith only [hu, hK, hY, hlong, hE]

theorem short_column_direct_budget
    {k y r η : ℝ} (hr : 0 ≤ r)
    (hK : k + 3 * r / 2 ≤ 14 / 15 + 1 / 1000) (hshort : y + r ≤ 943 / 1000)
    (hη : η ≤ 1 / 1000) :
    k + η ≤ 1 - r + 1 / 10 ∧
    k / 6 + y + η ≤ 1 - r + 1 / 10 ∧
    5 * k / 6 + y / 3 + η ≤ 1 - r + 1 / 10 := by
  exact ⟨by linarith only [hr, hK, hη],
    by linarith only [hr, hK, hshort, hη],
    by linarith only [hr, hK, hshort, hη]⟩

theorem new_budget_fixed_direct_exceptions :
    let k : ℝ := 14 / 15 + 1 / 1000
    let y : ℝ := 1
    let η : ℝ := 1 / 1000
    1 + 21 / 200 < 3 / 25 + y + η ∧
    1 + 21 / 200 < 5 * k / 6 + y / 3 + η ∧
    1 + 21 / 200 < k / 3 + 5 * y / 6 + η := by
  norm_num

#print axioms fixed_label_reflected_width
#print axioms critical_reflected_power_budget
#print axioms stock_margin_excludes_a_critical_point
#print axioms long_column_exact_reflection_budget
#print axioms long_column_profile_reflection_budget
#print axioms short_column_direct_budget
#print axioms new_budget_fixed_direct_exceptions

end GoldbachSexticFixedLabelWidth
