import Mathlib
import Mathlib.Analysis.Meromorphic.Divisor

namespace PEqualNP.Outside

noncomputable def frontierPhase (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

theorem continuous_frontierPhase : Continuous frontierPhase := by
  unfold frontierPhase
  fun_prop

theorem frontierPhase_add (x y : ℝ) :
    frontierPhase (x + y) = frontierPhase x * frontierPhase y := by
  unfold frontierPhase
  rw [show ((2 * Real.pi * (x + y) : ℝ) : ℂ) * Complex.I =
      (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) +
        (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I) by
    push_cast
    ring,
    Complex.exp_add]

noncomputable def frontierAnnulusKernel (m h H : ℝ) : ℂ :=
  if m = 0 then (2 * (H - h) : ℂ) else
    (((Real.sin (2 * Real.pi * m * H) - Real.sin (2 * Real.pi * m * h)) /
      (Real.pi * m) : ℝ) : ℂ)

theorem symmetric_frontier_phase_integral (m h : ℝ) :
    (∫ u in -h..h, frontierPhase (m * u)) =
      if m = 0 then (2 * h : ℂ) else
        ((Real.sin (2 * Real.pi * m * h) / (Real.pi * m) : ℝ) : ℂ) := by
  by_cases hm : m = 0
  · subst m
    simp [frontierPhase]
    ring_nf
  · let c : ℝ := 2 * Real.pi * m
    have hc : c ≠ 0 := by
      dsimp [c]
      exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hm
    have hrewrite :
        (fun u : ℝ => frontierPhase (m * u)) =
          (fun u : ℝ => Complex.exp ((((c * u : ℝ) : ℂ) * Complex.I))) := by
      funext u
      simp [frontierPhase, c]
      ring
    rw [hrewrite, intervalIntegral.integral_comp_mul_left
      (f := fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)) hc]
    rw [show c * -h = -(c * h) by ring]
    rw [integral_exp_mul_I_eq_sin (c * h)]
    simp [hm, c, Complex.real_smul]
    field_simp [Complex.ofReal_ne_zero.mpr hm,
      Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

theorem centered_frontier_phase_integral (m c h : ℝ) :
    (∫ u in -h..h, frontierPhase (m * (c + u))) =
      frontierPhase (m * c) *
        (if m = 0 then (2 * h : ℂ) else
          ((Real.sin (2 * Real.pi * m * h) / (Real.pi * m) : ℝ) : ℂ)) := by
  have hpoint (u : ℝ) :
      frontierPhase (m * (c + u)) = frontierPhase (m * c) * frontierPhase (m * u) := by
    rw [show m * (c + u) = m * c + m * u by ring]
    unfold frontierPhase
    rw [show ((2 * Real.pi * (m * c + m * u) : ℝ) : ℂ) * Complex.I =
        (((2 * Real.pi * (m * c) : ℝ) : ℂ) * Complex.I) +
          (((2 * Real.pi * (m * u) : ℝ) : ℂ) * Complex.I) by
      push_cast
      ring,
      Complex.exp_add]
  simp_rw [hpoint, intervalIntegral.integral_const_mul,
    symmetric_frontier_phase_integral]

theorem centered_frontier_phase_annulus_integral (m c h H : ℝ) :
    (∫ u in -H..H, frontierPhase (m * (c + u))) -
      (∫ u in -h..h, frontierPhase (m * (c + u))) =
        frontierPhase (m * c) * frontierAnnulusKernel m h H := by
  rw [centered_frontier_phase_integral, centered_frontier_phase_integral]
  by_cases hm : m = 0
  · simp [hm, frontierAnnulusKernel]
    ring
  · simp [hm, frontierAnnulusKernel]
    field_simp [Complex.ofReal_ne_zero.mpr hm,
      Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

theorem sum_centered_frontier_phase_annulus_integral
    (A : Finset ℕ) (c : ℕ → ℝ) (m h H : ℝ) :
    (∑ a ∈ A,
      ((∫ u in -H..H, frontierPhase (m * (c a + u))) -
        (∫ u in -h..h, frontierPhase (m * (c a + u)))) ) =
      (∑ a ∈ A, frontierPhase (m * c a)) * frontierAnnulusKernel m h H := by
  calc
    (∑ a ∈ A,
        ((∫ u in -H..H, frontierPhase (m * (c a + u))) -
          (∫ u in -h..h, frontierPhase (m * (c a + u))))) =
      ∑ a ∈ A, frontierPhase (m * c a) * frontierAnnulusKernel m h H := by
        apply Finset.sum_congr rfl
        intro a ha
        exact centered_frontier_phase_annulus_integral m (c a) h H
    _ = _ := by rw [Finset.sum_mul]

/-
For distinct Farey centers with denominators `q` and `r`, the center gap is at least
`1 / (q*r)`.  The wide radii add to `H*(q+r)/(q*r*n)`, so the arcs are disjoint
whenever `H*(q+r) < n`.
-/
theorem farey_outer_radii_separated
    {q r n H δ : ℝ}
    (hq : 0 < q) (hr : 0 < r) (hn : 0 < n) (hH : 0 ≤ H)
    (hscale : H * (q + r) < n)
    (hcenter : 1 / (q * r) ≤ δ) :
    H / (q * n) + H / (r * n) < δ := by
  have hden : 0 < q * r * n := by positivity
  have hmul : H * (q + r) / (q * r * n) < n / (q * r * n) := by
    exact div_lt_div_of_pos_right hscale hden
  have hleft : H / (q * n) + H / (r * n) = H * (q + r) / (q * r * n) := by
    field_simp
    ring
  have hright : n / (q * r * n) = 1 / (q * r) := by
    field_simp
  calc
    H / (q * n) + H / (r * n) = H * (q + r) / (q * r * n) := hleft
    _ < n / (q * r * n) := hmul
    _ = 1 / (q * r) := hright
    _ ≤ δ := hcenter

theorem farey_centers_separated
    {a b q r : ℕ}
    (hq : 0 < q) (hr : 0 < r)
    (ha : Nat.Coprime a q) (hb : Nat.Coprime b r)
    (hne : (a, q) ≠ (b, r)) :
    1 / ((q : ℝ) * r) ≤ |(a : ℝ) / q - (b : ℝ) / r| := by
  have hcross : a * r ≠ b * q := by
    intro heq
    have hqdiv : q ∣ a * r := by
      rw [heq]
      exact ⟨b, by rw [Nat.mul_comm b q]⟩
    have hq_dvd_r : q ∣ r := (ha.symm.dvd_mul_left).1 hqdiv
    have hrdiv : r ∣ b * q := by
      rw [← heq]
      exact ⟨a, by rw [Nat.mul_comm a r]⟩
    have hr_dvd_q : r ∣ q := (hb.symm.dvd_mul_left).1 hrdiv
    have hqr : q = r := Nat.dvd_antisymm hq_dvd_r hr_dvd_q
    have hab_mul : a * q = b * q := by simpa [hqr] using heq
    have hab : a = b := Nat.mul_right_cancel (by exact_mod_cast hq) hab_mul
    exact hne (by simp [hab, hqr])
  have hmulReal : (1 : ℝ) ≤ |(a * r : ℝ) - (b * q : ℝ)| := by
    have hneReal : (a * r : ℝ) ≠ (b * q : ℝ) := by exact_mod_cast hcross
    rcases lt_or_gt_of_ne hneReal with hlt | hgt
    · rw [abs_of_nonpos (by linarith)]
      have hlt' : (a * r : ℝ) + 1 ≤ (b * q : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt (by exact_mod_cast hlt))
      linarith
    · rw [abs_of_nonneg (by linarith)]
      have hgt' : (b * q : ℝ) + 1 ≤ (a * r : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt (by exact_mod_cast hgt))
      linarith
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hfrac : (a : ℝ) / q - (b : ℝ) / r =
      ((a : ℝ) * r - (b : ℝ) * q) / ((q : ℝ) * r) := by
    field_simp [ne_of_gt hqR, ne_of_gt hrR]
  have habs : |(a : ℝ) / q - (b : ℝ) / r| =
      |(a * r : ℝ) - (b * q : ℝ)| / ((q : ℝ) * r) := by
    rw [hfrac, abs_div, abs_of_pos (mul_pos hqR hrR)]
  rw [habs]
  exact (div_le_div_iff_of_pos_right (mul_pos hqR hrR)).2 hmulReal

def outerFareyArcs (n Q H : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / q| ≤ (H : ℝ) / ((q : ℝ) * n)}

def innerFareyArcs (n Q R : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / q| ≤ (R : ℝ) / ((q : ℝ) * n)}

def mediumFareyRings (n Q Q₁ H : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, Q < q ∧ q ≤ Q₁ ∧ a ≤ q ∧ Nat.Coprime a q ∧
    (Q : ℝ) / ((q : ℝ) * n) < |t - (a : ℝ) / q| ∧
    |t - (a : ℝ) / q| ≤ (H : ℝ) / ((q : ℝ) * n)}

theorem outer_farey_center_unique
    {a b q r n Q H : ℕ} {t : ℝ}
    (hq : 0 < q) (hr : 0 < r) (hqQ : q ≤ Q) (hrQ : r ≤ Q)
    (hn : 0 < n) (hH : 0 ≤ (H : ℝ))
    (hscale : (H : ℝ) * ((q : ℝ) + r) < n)
    (ha : Nat.Coprime a q) (hb : Nat.Coprime b r)
    (hta : |t - (a : ℝ) / q| ≤ (H : ℝ) / ((q : ℝ) * n))
    (htb : |t - (b : ℝ) / r| ≤ (H : ℝ) / ((r : ℝ) * n)) :
    (a, q) = (b, r) := by
  by_contra hne
  have hgap := farey_centers_separated hq hr ha hb hne
  have hsep := farey_outer_radii_separated
    (by exact_mod_cast hq) (by exact_mod_cast hr) (by exact_mod_cast hn) hH hscale hgap
  have htri : |(a : ℝ) / q - (b : ℝ) / r| ≤
      H / (q * n) + H / (r * n) := by
    calc
      |(a : ℝ) / q - (b : ℝ) / r| =
          |((a : ℝ) / q - t) + (t - (b : ℝ) / r)| := by congr 1 <;> ring
      _ ≤ |(a : ℝ) / q - t| + |t - (b : ℝ) / r| := abs_add_le _ _
      _ = |t - (a : ℝ) / q| + |t - (b : ℝ) / r| := by rw [abs_sub_comm]
      _ ≤ H / (q * n) + H / (r * n) := add_le_add hta htb
  linarith

theorem remaining_medium_skirt_eq_rings
    {n Q Q₁ H : ℕ}
    (hn : 0 < n) (hQQ₁ : Q ≤ Q₁) (hQH : Q ≤ H)
    (hscale : ∀ q r : ℕ, 1 ≤ q → q ≤ Q₁ → 1 ≤ r → r ≤ Q₁ →
      (H : ℝ) * ((q : ℝ) + r) < n) :
    (outerFareyArcs n Q₁ H \ innerFareyArcs n Q₁ Q) \
      (outerFareyArcs n Q H \ innerFareyArcs n Q Q) =
        mediumFareyRings n Q Q₁ H := by
  ext t
  constructor
  · rintro ⟨⟨⟨q, a, hq, hqQ₁, ha, hcop, hwide⟩, hnotMid⟩,
        hnotLowSkirt⟩
    have hqHigh : Q < q := by
      by_contra hnot
      have hqQ : q ≤ Q := Nat.le_of_not_gt hnot
      have hlowWide : t ∈ outerFareyArcs n Q H :=
        ⟨q, a, hq, hqQ, ha, hcop, hwide⟩
      have hnotArc : t ∉ innerFareyArcs n Q Q := by
        intro harc
        rcases harc with ⟨r, b, hr, hrQ, hb, hbcop, harc⟩
        exact hnotMid ⟨r, b, hr, Nat.le_trans hrQ hQQ₁, hb, hbcop, harc⟩
      exact hnotLowSkirt ⟨hlowWide, hnotArc⟩
    have hnotNarrow : ¬ |t - (a : ℝ) / q| ≤
        (Q : ℝ) / ((q : ℝ) * n) := by
      intro h
      exact hnotMid ⟨q, a, hq, hqQ₁, ha, hcop, h⟩
    exact ⟨q, a, hqHigh, hqQ₁, ha, hcop, lt_of_not_ge hnotNarrow, hwide⟩
  · rintro ⟨q, a, hqHigh, hqQ₁, ha, hcop, hnotNarrow, hwide⟩
    have hwideMem : t ∈ outerFareyArcs n Q₁ H :=
      ⟨q, a, by omega, hqQ₁, ha, hcop, hwide⟩
    have hnotMid : t ∉ innerFareyArcs n Q₁ Q := by
      intro hmid
      rcases hmid with ⟨r, b, hr, hrQ₁, hb, hbcop, hmid⟩
      have hnum : (Q : ℝ) ≤ H := by exact_mod_cast hQH
      have hrad : (Q : ℝ) / ((r : ℝ) * n) ≤ (H : ℝ) / ((r : ℝ) * n) := by
        gcongr
      have hmidWide : |t - (b : ℝ) / r| ≤ (H : ℝ) / ((r : ℝ) * n) :=
        hmid.trans hrad
      have hqpos : 0 < q := by omega
      have hrpos : 0 < r := by omega
      have hqone : 1 ≤ q := by omega
      have hsc : (H : ℝ) * ((q : ℝ) + r) < n :=
        hscale q r hqone hqQ₁ hr hrQ₁
      have hsame := outer_farey_center_unique
        hqpos hrpos hqQ₁ hrQ₁ hn (by positivity) hsc hcop hbcop hwide hmidWide
      have hab : a = b := congrArg Prod.fst hsame
      have hqr : q = r := congrArg Prod.snd hsame
      have hown : |t - (a : ℝ) / q| ≤ (Q : ℝ) / ((q : ℝ) * n) := by
        simpa [hab, hqr] using hmid
      exact (not_le_of_gt hnotNarrow) hown
    have hnotLowWide : t ∉ outerFareyArcs n Q H := by
      intro hlow
      rcases hlow with ⟨r, b, hr, hrQ, hb, hbcop, hlow⟩
      have hrQ₁ : r ≤ Q₁ := Nat.le_trans hrQ hQQ₁
      have hqpos : 0 < q := by omega
      have hqone : 1 ≤ q := by omega
      have hsc : (H : ℝ) * ((q : ℝ) + r) < n :=
        hscale q r hqone hqQ₁ hr hrQ₁
      have hsame := outer_farey_center_unique
        hqpos (by omega) hqQ₁ hrQ₁ hn (by positivity) hsc hcop hbcop hwide hlow
      have hqr : q = r := congrArg Prod.snd hsame
      omega
    have hnotRemoved : t ∉ outerFareyArcs n Q H \ innerFareyArcs n Q Q := by
      rintro ⟨hlow, _⟩
      exact hnotLowWide hlow
    exact ⟨⟨hwideMem, hnotMid⟩, hnotRemoved⟩

open Filter Asymptotics

noncomputable def frontierQ (n : ℕ) : ℕ := (Nat.log 2 (n + 2)) ^ 2

noncomputable def frontierQ₁ (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊

noncomputable def frontierH (n : ℕ) : ℕ := 256 * frontierQ₁ n * frontierQ n

/-!
The cutoff and outer width fit inside Pintz's exponent level `n^(3/8)`.
This is the arc-containment input for comparing the target skirt with a
Pintz major-arc estimate.  The logarithmic estimate follows from
`log n = o(n^δ)` for every fixed positive `δ`.
-/
private theorem eventually_frontier_log_budget :
    ∀ᶠ n : ℕ in atTop, (256 : ℝ) * frontierQ n ≤ (n : ℝ) ^ (1 / 24 : ℝ) := by
  have htranslate : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop := by
    exact tendsto_atTop_mono' atTop (Eventually.of_forall fun _ => by norm_num)
      tendsto_natCast_atTop_atTop
  have hlog :=
    (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 24)).comp_tendsto htranslate
  have hlogb : (fun n : ℕ => (Real.logb 2 ((n : ℝ) + 2)) ^ 2) =o[atTop]
      (fun n : ℕ => ((n : ℝ) + 2) ^ (1 / 24 : ℝ)) := by
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    convert hlog.const_mul_left ((Real.log 2)⁻¹ ^ 2) using 1
    · ext n
      simp only [Function.comp_apply]
      rw [← Real.log_div_log]
      field_simp [hlog2]
      rw [Real.rpow_two]
    · rfl
  have hratio := hlogb.tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop (2 : ℕ),
      hratio.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 512))]
      with n hn hs
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogpos : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hdiv : (Real.logb 2 ((n : ℝ) + 2)) ^ 2 /
      ((n : ℝ) + 2) ^ (1 / 24 : ℝ) < 1 / 512 := by
    simpa [Pi.div_apply] using hs
  have hpow : ((n : ℝ) + 2) ^ (1 / 24 : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 24 : ℝ) := by
    calc
      _ ≤ (2 * (n : ℝ)) ^ (1 / 24 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = (2 : ℝ) ^ (1 / 24 : ℝ) * (n : ℝ) ^ (1 / 24 : ℝ) :=
        Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
            (show (1 / 24 : ℝ) ≤ 1 by norm_num))
  have hsmall :=
    (div_lt_iff₀ (by positivity : 0 < ((n : ℝ) + 2) ^ (1 / 24 : ℝ))).mp hdiv
  have hnatlog : (Nat.log 2 (n + 2) : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
    exact_mod_cast Real.natLog_le_logb (n + 2) 2
  have hlog2 := sq_le_sq₀ (by positivity : 0 ≤ (Nat.log 2 (n + 2) : ℝ)) hlogpos
  have hsquare := hlog2.mpr hnatlog
  unfold frontierQ
  push_cast
  linarith only [hsmall, hpow, hsquare]

theorem eventually_frontier_pintz_scale :
    ∀ᶠ n : ℕ in atTop,
      (frontierQ₁ n : ℝ) ≤ (n : ℝ) ^ (3 / 8 : ℝ) ∧
        (frontierH n : ℝ) ≤ (n : ℝ) ^ (3 / 8 : ℝ) := by
  filter_upwards [eventually_frontier_log_budget, eventually_ge_atTop (1 : ℕ)]
      with n hQ hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hU : (frontierQ₁ n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    dsimp [frontierQ₁]
    exact Nat.floor_le (by positivity)
  refine ⟨hU.trans (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)), ?_⟩
  calc
    (frontierH n : ℝ) = (frontierQ₁ n : ℝ) * (256 * (frontierQ n : ℝ)) := by
      simp only [frontierH, Nat.cast_mul, Nat.cast_ofNat]
      ring
    _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 24 : ℝ) :=
      mul_le_mul hU hQ (by positivity) (by positivity)
    _ = (n : ℝ) ^ (3 / 8 : ℝ) := by
      rw [← Real.rpow_add (by linarith : (0 : ℝ) < n)]
      congr 1
      norm_num

theorem eventually_frontier_pintz_arc_containment :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 1 ≤ q → q ≤ frontierQ₁ n →
      (q : ℝ) ≤ (n : ℝ) ^ (3 / 8 : ℝ) ∧
        (frontierH n : ℝ) / ((q : ℝ) * n) ≤
          (n : ℝ) ^ (3 / 8 : ℝ) / ((q : ℝ) * n) := by
  filter_upwards [eventually_frontier_pintz_scale, eventually_ge_atTop (1 : ℕ)]
      with n hs hn q hq hU
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨(by exact_mod_cast hU : (q : ℝ) ≤ (frontierQ₁ n : ℝ)).trans hs.1,
    div_le_div_of_nonneg_right hs.2 (mul_nonneg (by linarith) (by linarith))⟩

noncomputable def frontierPrimeLogWeight (k : ℕ) : ℝ :=
  if Nat.Prime k then Real.log (k : ℝ) else 0

noncomputable def frontierS (n : ℕ) (u : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), (u k : ℂ) * frontierPhase ((k : ℝ) * t)

noncomputable def frontierF (n : ℕ) (t : ℝ) : ℂ :=
  (frontierS n frontierPrimeLogWeight t) ^ 2 * frontierPhase (-(n : ℝ) * t)

theorem frontierF_eq_double_sum (n : ℕ) (t : ℝ) :
    frontierF n t =
      ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
        (frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
          frontierPhase ((((p + q : ℕ) : ℝ) - (n : ℝ)) * t) := by
  simp only [frontierF, frontierS]
  rw [pow_two, Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  have hphase :
      frontierPhase ((p : ℝ) * t) * frontierPhase ((q : ℝ) * t) *
          frontierPhase (-(n : ℝ) * t) =
        frontierPhase ((((p + q : ℕ) : ℝ) - (n : ℝ)) * t) := by
    calc
      frontierPhase ((p : ℝ) * t) * frontierPhase ((q : ℝ) * t) *
          frontierPhase (-(n : ℝ) * t) =
        frontierPhase ((p : ℝ) * t + (q : ℝ) * t) *
          frontierPhase (-(n : ℝ) * t) := by rw [← frontierPhase_add]
      _ = frontierPhase ((p : ℝ) * t + (q : ℝ) * t + (-(n : ℝ) * t)) := by
        rw [← frontierPhase_add]
      _ = frontierPhase ((((p + q : ℕ) : ℝ) - (n : ℝ)) * t) := by
        congr 1
        push_cast
        ring
  calc
    ((frontierPrimeLogWeight p : ℂ) * frontierPhase ((p : ℝ) * t)) *
        ((frontierPrimeLogWeight q : ℂ) * frontierPhase ((q : ℝ) * t)) *
        frontierPhase (-(n : ℝ) * t) =
      (frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
        (frontierPhase ((p : ℝ) * t) * frontierPhase ((q : ℝ) * t) *
          frontierPhase (-(n : ℝ) * t)) := by ring
    _ = _ := by rw [hphase]

theorem centered_frontierF_annulus_integral (n : ℕ) (c h H : ℝ) :
    (∫ u in -H..H, frontierF n (c + u)) -
      (∫ u in -h..h, frontierF n (c + u)) =
        ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
          (frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
            frontierPhase ((((p + q : ℕ) : ℝ) - (n : ℝ)) * c) *
              frontierAnnulusKernel (((p + q : ℕ) : ℝ) - (n : ℝ)) h H := by
  let m (p q : ℕ) : ℝ := ((p + q : ℕ) : ℝ) - (n : ℝ)
  have hterm (p q : ℕ) (r : ℝ) :
      IntervalIntegrable
        (fun u : ℝ => (frontierPrimeLogWeight p : ℂ) *
          (frontierPrimeLogWeight q : ℂ) * frontierPhase (m p q * (c + u)))
        MeasureTheory.volume (-r) r := by
    have harg : Continuous (fun u : ℝ => m p q * (c + u)) :=
      continuous_const.mul (continuous_const.add continuous_id)
    apply Continuous.intervalIntegrable
    exact (continuous_const.mul continuous_const).mul
      (continuous_frontierPhase.comp harg)
  have hexpand (r : ℝ) :
      (∫ u in -r..r, frontierF n (c + u)) =
        ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
          (frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
            ∫ u in -r..r, frontierPhase (m p q * (c + u)) := by
    simp_rw [frontierF_eq_double_sum]
    rw [intervalIntegral.integral_finsetSum]
    · congr 1
      ext p
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro q hq
        rw [intervalIntegral.integral_const_mul]
      · intro q hq
        exact hterm p q r
    · intro p hp
      convert (IntervalIntegrable.sum (Finset.range (n + 1))
        (fun q hq => hterm p q r)) using 1
      ext u
      simp [m]
  rw [hexpand H, hexpand h]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  calc
    (frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
        (∫ u in -H..H, frontierPhase (m p q * (c + u))) -
        (frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
          (∫ u in -h..h, frontierPhase (m p q * (c + u))) =
        (frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
          ((∫ u in -H..H, frontierPhase (m p q * (c + u))) -
            (∫ u in -h..h, frontierPhase (m p q * (c + u)))) := by ring
    _ = (frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
          (frontierPhase (m p q * c) * frontierAnnulusKernel (m p q) h H) := by
        rw [centered_frontier_phase_annulus_integral]
    _ = (frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
          frontierPhase (m p q * c) * frontierAnnulusKernel (m p q) h H := by ring

theorem sum_centered_frontierF_annulus_integral (A : Finset ℕ) (c : ℕ → ℝ)
    (n : ℕ) (h H : ℝ) :
    (∑ a ∈ A,
      ((∫ u in -H..H, frontierF n (c a + u)) -
        (∫ u in -h..h, frontierF n (c a + u)))) =
      ∑ a ∈ A, ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
        (frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
          frontierPhase ((((p + q : ℕ) : ℝ) - (n : ℝ)) * c a) *
            frontierAnnulusKernel (((p + q : ℕ) : ℝ) - (n : ℝ)) h H := by
  apply Finset.sum_congr rfl
  intro a ha
  exact centered_frontierF_annulus_integral n (c a) h H

theorem sum_centered_frontierF_annulus_integral_eq_centerSum
    (A : Finset ℕ) (c : ℕ → ℝ) (n : ℕ) (h H : ℝ) :
    (∑ a ∈ A,
      ((∫ u in -H..H, frontierF n (c a + u)) -
        (∫ u in -h..h, frontierF n (c a + u)))) =
      ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
        (frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
          (∑ a ∈ A,
            frontierPhase ((((p + q : ℕ) : ℝ) - (n : ℝ)) * c a)) *
            frontierAnnulusKernel (((p + q : ℕ) : ℝ) - (n : ℝ)) h H := by
  rw [sum_centered_frontierF_annulus_integral]
  calc
    (∑ a ∈ A, ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
        (frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
          frontierPhase ((((p + q : ℕ) : ℝ) - (n : ℝ)) * c a) *
            frontierAnnulusKernel (((p + q : ℕ) : ℝ) - (n : ℝ)) h H) =
      ∑ p ∈ Finset.range (n + 1), ∑ a ∈ A, ∑ q ∈ Finset.range (n + 1),
        (frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
          frontierPhase ((((p + q : ℕ) : ℝ) - (n : ℝ)) * c a) *
            frontierAnnulusKernel (((p + q : ℕ) : ℝ) - (n : ℝ)) h H := by
        rw [Finset.sum_comm]
    _ = ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1), ∑ a ∈ A,
        (frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
          frontierPhase ((((p + q : ℕ) : ℝ) - (n : ℝ)) * c a) *
            frontierAnnulusKernel (((p + q : ℕ) : ℝ) - (n : ℝ)) h H := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.sum_comm]
    _ = _ := by
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro q hq
        calc
          (∑ a ∈ A,
              (frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
                frontierPhase ((((p + q : ℕ) : ℝ) - (n : ℝ)) * c a) *
                  frontierAnnulusKernel (((p + q : ℕ) : ℝ) - (n : ℝ)) h H) =
            ∑ a ∈ A,
              ((frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
                frontierAnnulusKernel (((p + q : ℕ) : ℝ) - (n : ℝ)) h H) *
                  frontierPhase ((((p + q : ℕ) : ℝ) - (n : ℝ)) * c a) := by
                    apply Finset.sum_congr rfl
                    intro a ha
                    ring
          _ =
            ((frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
              frontierAnnulusKernel (((p + q : ℕ) : ℝ) - (n : ℝ)) h H) *
                ∑ a ∈ A,
                  frontierPhase ((((p + q : ℕ) : ℝ) - (n : ℝ)) * c a) := by
                    rw [← Finset.mul_sum]
          _ = _ := by ring

noncomputable def frontierFareyCenterPhaseSum (m : ℝ) (q : ℕ) : ℂ :=
  ∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
    frontierPhase (m * ((a : ℝ) / q))

theorem farey_centered_frontierF_annulus_integral (q : ℕ) (n : ℕ) (h H : ℝ) :
    (∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
      ((∫ u in -H..H, frontierF n ((a : ℝ) / q + u)) -
        (∫ u in -h..h, frontierF n ((a : ℝ) / q + u)))) =
      ∑ p ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
        (frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight r : ℂ) *
          frontierFareyCenterPhaseSum (((p + r : ℕ) : ℝ) - (n : ℝ)) q *
            frontierAnnulusKernel (((p + r : ℕ) : ℝ) - (n : ℝ)) h H := by
  simpa only [frontierFareyCenterPhaseSum] using
    (sum_centered_frontierF_annulus_integral_eq_centerSum
      ((Finset.range (q + 1)).filter (fun a => Nat.Coprime a q))
      (fun a => (a : ℝ) / q) n h H)

noncomputable def frontierRemSkirtSet (n : ℕ) : Set ℝ :=
  (outerFareyArcs n (frontierQ₁ n) (frontierH n) \
      innerFareyArcs n (frontierQ₁ n) (frontierQ n)) \
    (outerFareyArcs n (frontierQ n) (frontierH n) \
      innerFareyArcs n (frontierQ n) (frontierQ n))

noncomputable def frontierRemSkirt (n : ℕ) : ℂ :=
  intervalIntegral (fun t => (frontierRemSkirtSet n).indicator (frontierF n) t)
    (0 : ℝ) 1 MeasureTheory.volume

theorem eventually_frontierQ_small :
    ∀ᶠ n : ℕ in atTop, frontierQ n ≤ frontierQ₁ n ∧
      (frontierQ n : ℝ) < ((n : ℝ) ^ (1 / 3 : ℝ)) / 2048 := by
  have htend : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop := by
    exact tendsto_atTop_mono' atTop (Eventually.of_forall fun _ => by norm_num)
      tendsto_natCast_atTop_atTop
  have hlog :=
    (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 3)).comp_tendsto htend
  have hlogb : (fun n : ℕ => (Real.logb 2 ((n : ℝ) + 2)) ^ 2) =o[atTop]
      (fun n : ℕ => ((n : ℝ) + 2) ^ (1 / 3 : ℝ)) := by
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    convert hlog.const_mul_left ((Real.log 2)⁻¹ ^ 2) using 1
    · ext n
      simp only [Function.comp_apply]
      rw [← Real.log_div_log]
      field_simp [hlog2]
      rw [Real.rpow_two]
    · rfl
  have hratio := hlogb.tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop (2 : ℕ),
      hratio.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4096))]
      with n hn hsmall
  have hlogb_nonneg : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
      linarith)
  have hratio' : (Real.logb 2 ((n : ℝ) + 2)) ^ 2 /
      (((n : ℝ) + 2) ^ (1 / 3 : ℝ)) < 1 / 4096 := by
    simpa [Pi.div_apply] using hsmall
  have hpow : ((n : ℝ) + 2) ^ (1 / 3 : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hbase : (n : ℝ) + 2 ≤ 2 * (n : ℝ) := by nlinarith
    calc
      ((n : ℝ) + 2) ^ (1 / 3 : ℝ) ≤ (2 * (n : ℝ)) ^ (1 / 3 : ℝ) := by
        exact Real.rpow_le_rpow (by positivity) hbase (by norm_num)
      _ = 2 ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
      _ ≤ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := by
        gcongr
        nlinarith [Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2)
          (by norm_num : (2 : ℝ) ≤ 8) (by norm_num : (0 : ℝ) ≤ (1 / 3 : ℝ))]
  have hmain : (Real.logb 2 ((n : ℝ) + 2)) ^ 2 <
      ((n : ℝ) ^ (1 / 3 : ℝ)) / 2048 := by
    have hpbase : 0 < ((n : ℝ) + 2) ^ (1 / 3 : ℝ) := by positivity
    have hlt := (div_lt_iff₀ hpbase).1 hratio'
    nlinarith [hpow]
  have hnat : (frontierQ n : ℝ) < ((n : ℝ) ^ (1 / 3 : ℝ)) / 2048 := by
    unfold frontierQ
    have hnatlog : (Nat.log 2 (n + 2) : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
      exact_mod_cast Real.natLog_le_logb (n + 2) 2
    have hnonneg : 0 ≤ (Nat.log 2 (n + 2) : ℝ) := by positivity
    have hlogb_nonneg' : 0 ≤ Real.logb 2 ((n : ℝ) + 2) := hlogb_nonneg
    push_cast
    nlinarith [sq_le_sq₀ hnonneg hlogb_nonneg', hmain]
  have hnat_le : (frontierQ n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    have hnonneg : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
    nlinarith
  have hfloor : frontierQ n ≤ ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ :=
    (Nat.le_floor_iff (by positivity)).2 hnat_le
  exact ⟨by simpa [frontierQ₁] using hfloor, hnat⟩

theorem eventually_frontierH_scale :
    ∀ᶠ n : ℕ in atTop,
      (frontierH n : ℝ) * (2 * (frontierQ₁ n : ℝ)) < (n : ℝ) := by
  filter_upwards [eventually_frontierQ_small, eventually_ge_atTop (8 : ℕ)]
      with n ⟨hqle, hqsmall⟩ hn
  let x : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  have hxpos : 0 < x := by dsimp [x]; positivity
  have hroot : (frontierQ₁ n : ℝ) ≤ x := by
    dsimp [frontierQ₁, x]
    exact Nat.floor_le (by positivity)
  have hcube : x ^ (3 : ℕ) = (n : ℝ) := by
    calc
      x ^ (3 : ℕ) = x ^ (3 : ℝ) := by
        simpa using (Real.rpow_natCast x 3).symm
      _ = (n : ℝ) ^ ((1 / 3 : ℝ) * 3) := by
        dsimp [x]
        rw [Real.rpow_mul (by positivity)]
      _ = (n : ℝ) := by norm_num [one_div, Real.rpow_one]
  have hprod : x ^ 2 * (frontierQ n : ℝ) < x ^ 3 / 2048 := by
    calc
      x ^ 2 * (frontierQ n : ℝ) < x ^ 2 * (x / 2048) :=
        mul_lt_mul_of_pos_left hqsmall (sq_pos_of_pos hxpos)
      _ = x ^ 3 / 2048 := by ring
  have hrootSq : (frontierQ₁ n : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith
  calc
    (frontierH n : ℝ) * (2 * (frontierQ₁ n : ℝ)) =
        512 * (frontierQ₁ n : ℝ) ^ 2 * frontierQ n := by
          simp [frontierH]
          push_cast
          ring
    _ ≤ 512 * x ^ 2 * frontierQ n := by gcongr
    _ = 512 * (x ^ 2 * frontierQ n) := by ring
    _ < 512 * (x ^ 3 / 2048) :=
      mul_lt_mul_of_pos_left hprod (show (0 : ℝ) < 512 by norm_num)
    _ = x ^ 3 / 4 := by ring
    _ = (n : ℝ) / 4 := by rw [hcube]
    _ < (n : ℝ) := by
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      linarith

theorem eventually_frontier_arcs_separated :
    ∀ᶠ n : ℕ in atTop,
      frontierQ n ≤ frontierQ₁ n ∧ frontierQ n ≤ frontierH n ∧
      ∀ q r : ℕ, 1 ≤ q → q ≤ frontierQ₁ n → 1 ≤ r → r ≤ frontierQ₁ n →
        (frontierH n : ℝ) * ((q : ℝ) + r) < (n : ℝ) := by
  filter_upwards [eventually_frontierQ_small, eventually_frontierH_scale,
      eventually_ge_atTop (8 : ℕ)] with n ⟨hqle, hqsmall⟩ hmax hn
  have hq1 : 1 ≤ frontierQ₁ n := by
    have hx : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
      calc
        (1 : ℝ) ≤ 2 := by norm_num
        _ = (8 : ℝ) ^ (1 / 3 : ℝ) := by norm_num
        _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
          exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn) (by norm_num)
    exact (Nat.le_floor_iff (by positivity)).2 hx
  have hQH : frontierQ n ≤ frontierH n := by
    dsimp [frontierH]
    calc
      frontierQ n = 1 * frontierQ n := by simp
      _ ≤ frontierQ₁ n * frontierQ n := Nat.mul_le_mul_right _ hq1
      _ ≤ 256 * (frontierQ₁ n * frontierQ n) := by omega
      _ = 256 * frontierQ₁ n * frontierQ n := by ring
  refine ⟨hqle, hQH, ?_⟩
  intro q r hq hqQ₁ hr hrQ₁
  have hqr : (q : ℝ) + r ≤ 2 * (frontierQ₁ n : ℝ) := by
    exact_mod_cast (show q + r ≤ 2 * frontierQ₁ n by omega)
  have hHnonneg : (0 : ℝ) ≤ (frontierH n : ℝ) := by positivity
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hqr hHnonneg) hmax

theorem eventually_remaining_skirt_is_medium_rings :
    ∀ᶠ n in atTop,
      (outerFareyArcs n (frontierQ₁ n) (frontierH n) \ innerFareyArcs n (frontierQ₁ n) (frontierQ n)) \
        (outerFareyArcs n (frontierQ n) (frontierH n) \ innerFareyArcs n (frontierQ n) (frontierQ n)) =
          mediumFareyRings n (frontierQ n) (frontierQ₁ n) (frontierH n) := by
  filter_upwards [eventually_frontier_arcs_separated, eventually_ge_atTop (8 : ℕ)]
      with n hsep hn
  exact remaining_medium_skirt_eq_rings (by omega) hsep.1 hsep.2.1 hsep.2.2

theorem eventually_frontier_rem_skirt_eq_ring_integral :
    ∀ᶠ n in atTop,
      frontierRemSkirt n =
        intervalIntegral (fun t =>
          (mediumFareyRings n (frontierQ n) (frontierQ₁ n) (frontierH n)).indicator
            (frontierF n) t) (0 : ℝ) 1 MeasureTheory.volume := by
  filter_upwards [eventually_remaining_skirt_is_medium_rings] with n hn
  rw [frontierRemSkirt, frontierRemSkirtSet, hn]

end PEqualNP.Outside

section GoldbachGRHBandBase

/- The arithmetic foundation is adapted from muxkin's goldbach-proofs PR #2458,
   commit 25c1ef60495052eb22212b5560f90bbc6a4a0917 (Apache-2.0).
   Its source notes attributing earlier components are retained below. -/

/- The finite Ramanujan identities, kernel identities, CRT and prime-power computations
used below adapt DFQDZZ's goldbach-proofs PR #316, commit
e4ab24712555ae8c2c926adf19d368a9fb392c35 (Apache-2.0). Original credits are
retained with the corresponding sections. The multiplicative averaging, sieve estimates,
convolution bounds and the moving-modulus-window argument are derived below. -/

section

/-!
# An explicit lower bound for the Ramanujan-weighted major-arc model

The arithmetic and kernel estimates below are extracted from DFQDZZ's
goldbach-proofs PR #316 (commit e4ab24712555ae8c2c926adf19d368a9fb392c35,
Apache-2.0). The CRT and prime-power computations are credited below.
The estimate applies to every positive even target.
-/

open Finset Filter MeasureTheory

namespace GoldbachExplicitModeledMajor
noncomputable section

def phase (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

def cutoff (n : ℕ) : ℕ := (Nat.log 2 (n + 2)) ^ 2

def kernel (n : ℕ) (β : ℝ) : ℂ := ∑ k ∈ range (n + 1), phase ((k : ℝ) * β)

def width (n q : ℕ) : ℝ := (cutoff n : ℝ) / ((q : ℝ) * n)

def kernelMass (n : ℕ) (b : ℝ) : ℝ := ∫ β in -b..b, ‖kernel n β‖ ^ 2

private theorem continuous_kernel (n : ℕ) : Continuous (kernel n) := by
  unfold kernel phase
  fun_prop

theorem kernelMass_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (n : ℕ) :
    kernelMass n u ≤ kernelMass n v :=
  intervalIntegral.integral_mono_interval (neg_le_neg huv) (by linarith) huv
    (Eventually.of_forall fun _ => sq_nonneg _) (((continuous_kernel n).norm.pow 2).intervalIntegrable _ _)

private theorem kernel_on_zero_arc {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (1 / (6 * (n : ℝ)))) : (n : ℝ) / 2 ≤ ‖kernel n t‖ := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnt := (le_div_iff₀ (show 0 < 6 * (n : ℝ) by positivity)).mp ht.2
  have hc (k : ℕ) (hk : k ∈ range (n + 1)) :
      1 / 2 ≤ (phase ((k : ℝ) * t)).re := by
    rw [phase, Complex.exp_ofReal_mul_I_re, ← Real.cos_pi_div_three]
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · exact mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) ht.1)
    · linarith [Real.pi_pos]
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hkt := mul_le_mul_of_nonneg_right hk' ht.1
    nlinarith only [mul_le_mul_of_nonneg_left hnt Real.pi_pos.le,
      mul_le_mul_of_nonneg_left hkt Real.pi_pos.le]
  calc
    _ ≤ ∑ _k ∈ range (n + 1), (1 / 2 : ℝ) := by simp; linarith
    _ ≤ ∑ k ∈ range (n + 1), (phase ((k : ℝ) * t)).re := sum_le_sum hc
    _ = (kernel n t).re := by rw [kernel, Complex.re_sum]
    _ ≤ _ := Complex.re_le_norm _

/-- Each width at least 1/(6n) captures a positive linear amount of the model's mass. -/
theorem kernelMass_floor {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 1 / (6 * (n : ℝ)) ≤ b) :
    (n : ℝ) / 24 ≤ kernelMass n b := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let u : ℝ := 1 / (6 * (n : ℝ))
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hb0 : 0 ≤ b := hu.trans hb
  have hc := (continuous_kernel n).norm.pow 2
  calc
    _ = ∫ _t in (0 : ℝ)..u, ((n : ℝ) / 2) ^ 2 := by
      rw [intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul, u]
      field_simp
      ring
    _ ≤ ∫ t in (0 : ℝ)..u, ‖kernel n t‖ ^ 2 :=
      intervalIntegral.integral_mono_on hu (by simp) (hc.intervalIntegrable _ _) fun _ ht =>
        pow_le_pow_left₀ (by positivity) (kernel_on_zero_arc hn ht) 2
    _ ≤ _ := intervalIntegral.integral_mono_interval (neg_nonpos.mpr hb0) hu hb
      (Eventually.of_forall fun _ => sq_nonneg _) (hc.intervalIntegrable _ _)

theorem cutoff_positive (n : ℕ) : 1 ≤ cutoff n :=
  Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 (Nat.log_pos (by decide : 1 < 2) (by omega : 2 ≤ n+2)).ne')

theorem width_nonneg (n q : ℕ) : 0 ≤ width n q := by unfold width; positivity

end
end GoldbachExplicitModeledMajor

/- The finite CRT and prime-power calculations below adapt goldbach-proofs PRs #207 (XianWu18) and #203 (wzhxzkk), Apache-2.0. -/
namespace GoldbachExplicitModeledMajor.RamanujanCRT
private def unitsBelow (m : ℕ) := (Finset.range m).filter (fun a => Nat.Coprime a m)

private theorem unitsBelow_card (m : ℕ) : (unitsBelow m).card = m.totient := by
  unfold unitsBelow
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right (fun _ => Nat.coprime_comm)

private noncomputable def phase (m h a : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * ((h : ℝ) * a / m) : ℝ) : ℂ) * Complex.I)

private theorem phase_character (m h a : ℕ) [NeZero m] :
    phase m h a = ZMod.stdAddChar ((h : ZMod m) * (a : ZMod m)) := by
  have ch := ZMod.stdAddChar_coe (N := m) ((h * a : ℕ) : ℤ)
  push_cast at ch
  rw [ch]
  unfold phase
  push_cast
  congr 1
  ring

private theorem phase_modulus (m h a : ℕ) [NeZero m] :
    phase m h (a % m) = phase m h a := by
  simp only [phase_character, ZMod.natCast_mod]

private theorem phase_pair (q r h a b : ℕ) (hq : 0 < q) (hr : 0 < r) :
    phase (q*r) h ((r*a + q*b) % (q*r)) = phase q h a * phase r h b := by
  have : NeZero (q*r) := ⟨Nat.ne_of_gt (Nat.mul_pos hq hr)⟩
  rw [phase_modulus]
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  have qnz : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have rnz : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

theorem crt :
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let ram := fun (q h : ℕ) => Finset.sum ((Finset.range q).filter (fun a => Nat.Coprime a q)) (fun a => E ((h:ℝ)*(a:ℝ)/(q:ℝ))); ∀ q r h, 0<q → 0<r → Nat.Coprime q r → ram (q*r) h=ram q h*ram r h := by
  dsimp only
  intro q r h hq hr cop
  let combine (x : ℕ × ℕ) := (r*x.1 + q*x.2) % (q*r)
  let pairs := unitsBelow q ×ˢ unitsBelow r
  have member {m a : ℕ} : a ∈ unitsBelow m ↔ a < m ∧ Nat.Coprime a m := by
    simp only [unitsBelow, Finset.mem_filter, Finset.mem_range]
  have maps : pairs.image combine ⊆ unitsBelow (q*r) := by
    intro z hz
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    apply member.mpr
    refine ⟨Nat.mod_lt _ (Nat.mul_pos hq hr), ?_⟩
    change Nat.gcd ((r*a + q*b) % (q*r)) (q*r) = 1
    rw [← Nat.gcd_rec]
    change Nat.Coprime (q*r) (r*a + q*b)
    apply Nat.coprime_mul_iff_left.mpr
    constructor
    · rw [Nat.coprime_add_mul_left_right]
      exact cop.mul_right (member.mp ha).2.symm
    · rw [add_comm, Nat.coprime_add_mul_left_right]
      exact cop.symm.mul_right (member.mp hb).2.symm
  have injective : Set.InjOn combine (↑pairs) := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hc,hd⟩ := Finset.mem_product.mp hcd
    have congruence : r*a + q*b ≡ r*c + q*d [MOD q*r] := he
    apply Prod.ext
    · have hmod := congruence.of_dvd (dvd_mul_right q r)
      have reduced : r*a ≡ r*c [MOD q] := by
        simpa only [Nat.ModEq, Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod] using hmod
      exact (Nat.ModEq.cancel_left_of_coprime cop reduced).eq_of_lt_of_lt
        (member.mp ha).1 (member.mp hc).1
    · have hmod := congruence.of_dvd (dvd_mul_left r q)
      have reduced : q*b ≡ q*d [MOD r] := by
        simpa only [Nat.ModEq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] using hmod
      exact (Nat.ModEq.cancel_left_of_coprime cop.symm reduced).eq_of_lt_of_lt
        (member.mp hb).1 (member.mp hd).1
  have covers : pairs.image combine = unitsBelow (q*r) := by
    apply Finset.eq_of_subset_of_card_le maps
    rw [Finset.card_image_of_injOn injective, unitsBelow_card, Nat.totient_mul cop]
    simp only [pairs, Finset.card_product, unitsBelow_card]
    exact le_rfl
  change (∑ z ∈ unitsBelow (q*r), phase (q*r) h z) =
    (∑ a ∈ unitsBelow q, phase q h a) * ∑ b ∈ unitsBelow r, phase r h b
  rw [← covers, Finset.sum_image injective, Finset.sum_mul_sum]
  rw [← Finset.sum_product']
  exact Finset.sum_congr rfl (fun x _ => phase_pair q r h x.1 x.2 hq hr)

end GoldbachExplicitModeledMajor.RamanujanCRT
namespace GoldbachExplicitModeledMajor.RamanujanPower
open Finset

theorem primePower :
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let ram := fun (q h : ℕ) => Finset.sum ((Finset.range q).filter (fun a => Nat.Coprime a q)) (fun a => E ((h:ℝ)*(a:ℝ)/(q:ℝ))); ∀ p j h, Nat.Prime p → ram (p^(j+1)) h = (if p^(j+1) ∣ h then ((p^(j+1):ℕ):ℂ) else 0) - (if p^j ∣ h then ((p^j:ℕ):ℂ) else 0) := by
  intro E ram p j h hp
  have full (q : ℕ) (hq : 0 < q) :
      ∑ a ∈ range q, E ((h:ℝ) * a / q) = if q ∣ h then (q:ℂ) else 0 := by
    let : NeZero q := ⟨hq.ne'⟩
    calc
      _ = ∑ x : ZMod q, ZMod.stdAddChar ((h : ZMod q) * x) := by
        apply Finset.sum_bij (fun (a : ℕ) _ => (a : ZMod q))
        · intro a ha
          exact mem_univ _
        · intro a ha b hb hab
          simpa only [ZMod.val_natCast_of_lt (mem_range.mp ha),
            ZMod.val_natCast_of_lt (mem_range.mp hb)] using congrArg ZMod.val hab
        · intro x _
          exact ⟨x.val, mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
        · intro a _
          have cast_eq : (h : ZMod q) * a = ((h * a : ℕ) : ℤ) := by push_cast; rfl
          rw [cast_eq, ZMod.stdAddChar_coe]
          dsimp [E]
          congr 1
          push_cast
          ring
      _ = _ := by
        by_cases hd : q ∣ h
        · have hz : (h : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff h q).mpr hd
          simp [hd, hz, ZMod.card]
        · have hz : (h : ZMod q) ≠ 0 := fun hz => hd ((ZMod.natCast_eq_zero_iff h q).mp hz)
          rw [ite_eq_right hd]
          exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hz)
  let m := p ^ j
  have hm : 0 < m := pow_pos hp.pos _
  let mult := (range m).image (fun b => p * b)
  have hsub : mult ⊆ range (p^(j+1)) := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    rw [mem_range, pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (mem_range.mp hb) hp.pos
  have hfilter : (range (p^(j+1))).filter (fun a => Nat.Coprime a (p^(j+1))) =
      range (p^(j+1)) \ mult := by
    rw [sdiff_eq_filter]
    apply filter_congr
    intro a ha
    rw [Nat.coprime_pow_right_iff (Nat.succ_pos j), Nat.coprime_comm, hp.coprime_iff_not_dvd]
    apply not_congr
    constructor
    · rintro ⟨b, rfl⟩
      apply mem_image.mpr
      refine ⟨b, mem_range.mpr ?_, rfl⟩
      rw [mem_range, pow_succ'] at ha
      exact (Nat.mul_lt_mul_left hp.pos).mp ha
    · intro ha'
      obtain ⟨b, _, rfl⟩ := mem_image.mp ha'
      exact dvd_mul_right _ _
  have removed : ∑ a ∈ mult, E ((h:ℝ)*a/(p^(j+1):ℕ)) =
      ∑ b ∈ range m, E ((h:ℝ)*b/m) := by
    rw [show mult = (range m).image (fun b => p * b) from rfl,
      sum_image (mul_right_injective₀ hp.ne_zero).injOn]
    apply sum_congr rfl
    intro b _
    congr 1
    rw [pow_succ']
    push_cast
    dsimp [m]
    push_cast
    field_simp [show (p : ℝ) ≠ 0 by exact_mod_cast hp.ne_zero]
  change ∑ a ∈ (range (p^(j+1))).filter _, E ((h:ℝ)*a/(p^(j+1):ℕ)) = _
  rw [hfilter, ← full _ (pow_pos hp.pos (j+1)), ← full _ hm, ← removed]
  exact eq_sub_of_add_eq (sum_sdiff hsub)

end GoldbachExplicitModeledMajor.RamanujanPower

namespace GoldbachExplicitModeledMajor

open Finset
open scoped ComplexConjugate
noncomputable section

def ram (q h : ℕ) : ℂ :=
  ∑ a ∈ (range q).filter (fun a => a.Coprime q), phase ((h : ℝ) * a / q)

theorem ram_mul {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (hc : q.Coprime r) (h : ℕ) :
    ram (q * r) h = ram q h * ram r h := RamanujanCRT.crt q r h hq hr hc

theorem ram_primePower (p j h : ℕ) (hp : p.Prime) :
    ram (p ^ (j + 1)) h = (if p ^ (j + 1) ∣ h then ((p ^ (j + 1) : ℕ) : ℂ) else 0) -
      (if p ^ j ∣ h then ((p ^ j : ℕ) : ℂ) else 0) := RamanujanPower.primePower p j h hp

theorem ram_one (h : ℕ) : ram 1 h = 1 := by simp [ram, phase]

theorem ram_prime {p : ℕ} (hp : p.Prime) (h : ℕ) :
    ram p h = (if p ∣ h then (p : ℂ) else 0) - 1 := by
  simpa using ram_primePower p 0 h hp

private theorem ram_unit_power {p : ℕ} (hp : p.Prime) (j h : ℕ) (hc : h.Coprime p) :
    ram (p ^ (j + 1)) h = if j = 0 then -1 else 0 := by
  have hd := hp.coprime_iff_not_dvd.mp hc.symm
  have hpow (k : ℕ) : ¬ p ^ (k + 1) ∣ h :=
    fun hh => hd ((dvd_pow_self p (Nat.succ_ne_zero k)).trans hh)
  rw [ram_primePower p j h hp, ite_eq_right (hpow j)]
  cases j with
  | zero => simp
  | succ k => simp [hpow k]

def localCoefficient (p n : ℕ) : ℝ :=
  if p ∣ n then 1 / ((p : ℝ) - 1) else -(1 / ((p : ℝ) - 1) ^ 2)

def coefficient (q n : ℕ) : ℂ := (ram q 1 / (q.totient : ℂ)) ^ 2 * conj (ram q n)

theorem coefficient_one (n : ℕ) : coefficient 1 n = 1 := by simp [coefficient, ram_one]

theorem coefficient_mul {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (hc : q.Coprime r) (n : ℕ) :
    coefficient (q * r) n = coefficient q n * coefficient r n := by
  unfold coefficient
  rw [ram_mul hq hr hc, ram_mul hq hr hc, Nat.totient_mul hc, Nat.cast_mul, map_mul]
  ring

theorem coefficient_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    coefficient p n = (localCoefficient p n : ℂ) := by
  have hone : ¬ p ∣ 1 := fun h => hp.ne_one (Nat.dvd_one.mp h)
  have hne : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  rw [coefficient, ram_prime hp, ram_prime hp, ite_eq_right hone, Nat.totient_prime hp,
    Nat.cast_sub hp.one_le, Nat.cast_one]
  by_cases hd : p ∣ n <;> simp [localCoefficient, hd] <;> field_simp

theorem coefficient_higher_power {p : ℕ} (hp : p.Prime) (k n : ℕ) :
    coefficient (p ^ (k + 2)) n = 0 := by
  have h := ram_unit_power hp (k + 1) 1 (by simp)
  simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false] at h
  simp [coefficient, h]

end
end GoldbachExplicitModeledMajor

namespace GoldbachExplicitModeledMajor

open Finset

noncomputable section
theorem coefficient_not_squarefree {q : ℕ} (n : ℕ) (hq : 0 < q)
    (hs : ¬ Squarefree q) : coefficient q n = 0 := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact (hs squarefree_one).elim
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => exact (hs (by simpa using hp.squarefree)).elim
      | succ j => exact coefficient_higher_power hp j n
  | coprime a b ha hb hab ia ib =>
    rw [coefficient_mul (by omega) (by omega) hab]
    by_cases h : Squarefree a
    · rw [ib (by omega) (fun h' => hs ((Nat.squarefree_mul hab).mpr ⟨h,h'⟩)), mul_zero]
    · rw [ia (by omega) h, zero_mul]

theorem coefficient_prime_product (n : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    coefficient (∏ p ∈ s, p) n = ((∏ p ∈ s, localCoefficient p n : ℝ) : ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp [coefficient_one]
  | @insert p s hp ih =>
    have hprime := hs p (mem_insert_self _ _)
    have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (mem_insert_of_mem hr)
    have hcop : p.Coprime (∏ r ∈ s, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
      (Nat.coprime_primes hprime (hs' r hr)).mpr fun he => hp (he ▸ hr)
    rw [prod_insert hp, prod_insert hp, coefficient_mul hprime.pos (prod_pos fun r hr => (hs' r hr).pos) hcop,
      coefficient_prime hprime, ih hs', Complex.ofReal_mul]


end
end GoldbachExplicitModeledMajor

/- These auxiliary arithmetic facts were supplied as the user-verified
   ExceptionalSquarePrefix and project-coefficient fragments. -/
namespace ExceptionalSquarePrefix

open Finset

private noncomputable def localWeight (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1) ^ 2

private noncomputable def ratio (j : ℕ) : ℝ := 1 + 1 / ((j : ℝ) + 3)

private theorem ratio_ge_one (j : ℕ) : 1 ≤ ratio j := by
  unfold ratio
  exact le_add_of_nonneg_right (by positivity)

private theorem localWeight_step (j : ℕ) :
    (1 + localWeight (2 * (j + 1) + 3)) * ratio (j + 1) ≤ ratio j := by
  let x : ℝ := j
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have h : (1 + 1 / (2 * x + 4) ^ 2) * (1 + 1 / (x + 4)) ≤
      1 + 1 / (x + 3) := by
    have hd : 0 < (2 * x + 4) ^ 2 * (x + 4) * (x + 3) := by positivity
    apply (le_of_mul_le_mul_right ?_ hd)
    field_simp
    ring_nf
    nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) hx]
  simpa only [localWeight, ratio, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    show (2 : ℝ) * ((j : ℝ) + 1) + 3 - 1 = 2 * (j : ℝ) + 4 by ring,
    show (j : ℝ) + 1 + 3 = (j : ℝ) + 4 by ring] using h

private theorem tail_product_le (N : ℕ) :
    (∏ j ∈ range N, (1 + localWeight (2 * (j + 1) + 3))) * ratio N ≤ 4 / 3 := by
  induction N with
  | zero => norm_num [ratio]
  | succ N ih =>
      rw [prod_range_succ, mul_assoc]
      refine (mul_le_mul_of_nonneg_left (localWeight_step N) ?_).trans ih
      exact prod_nonneg fun j _ => by unfold localWeight; positivity

private theorem full_product_le (N : ℕ) :
    ∏ j ∈ range N, (1 + localWeight (2 * j + 3)) ≤ (5 / 3 : ℝ) := by
  cases N with
  | zero => norm_num
  | succ N =>
      rw [prod_range_succ']
      have htail : (∏ j ∈ range N, (1 + localWeight (2 * (j + 1) + 3))) ≤ 4 / 3 := by
        apply le_trans _ (tail_product_le N)
        apply le_mul_of_one_le_right _ (ratio_ge_one N)
        exact prod_nonneg fun j _ => by unfold localWeight; positivity
      norm_num [localWeight] at *
      linarith

/-- The finite Euler product of the absolute bad-prime weights is uniformly below two. -/
theorem odd_euler_product_le (P : Finset ℕ)
    (hP : ∀ p ∈ P, 3 ≤ p ∧ Odd p) :
    ∏ p ∈ P, (1 + localWeight p) ≤ (5 / 3 : ℝ) := by
  let index (p : ℕ) := (p - 3) / 2
  have hindex (p) (hp : p ∈ P) : 2 * index p + 3 = p := by
    obtain ⟨h₁, h₂⟩ := hP p hp
    rcases h₂ with ⟨k, hk⟩
    dsimp [index]
    omega
  have hinj : Set.InjOn index ↑P := by
    intro p hp q hq he
    rw [← hindex p hp, ← hindex q hq, he]
  let N := (P.image index).sup id + 1
  have hsubset : P.image index ⊆ range N := by
    intro j hj
    apply mem_range.mpr
    have h := Finset.le_sup (f := id) hj
    exact Nat.lt_succ_of_le h
  calc
    _ = ∏ j ∈ P.image index, (1 + localWeight (2 * j + 3)) := by
      rw [prod_image hinj]
      exact prod_congr rfl fun p hp => by rw [hindex p hp]
    _ ≤ ∏ j ∈ range N, (1 + localWeight (2 * j + 3)) :=
      prod_le_prod_of_subset_of_one_le₀ hsubset (fun _ _ => by unfold localWeight; positivity)
        fun _ _ _ => le_add_of_nonneg_right (by unfold localWeight; positivity)
    _ ≤ 5 / 3 := full_product_le N

/-- Any selection of bad-prime products that contains the empty product has
positive total signed weight. This holds even if the selection drops arbitrary
nonempty products. -/
theorem signed_bad_sum_lower (P : Finset ℕ) (hP : ∀ p ∈ P, 3 ≤ p ∧ Odd p)
    (T : Finset (Finset ℕ)) (hT : T ⊆ P.powerset) (hEmpty : ∅ ∈ T) :
    (1 / 3 : ℝ) ≤ ∑ s ∈ T, ∏ p ∈ s, -localWeight p := by
  let V := T.erase ∅
  let a (s : Finset ℕ) : ℝ := ∏ p ∈ s, localWeight p
  have hWeight (p : ℕ) : 0 ≤ localWeight p := by unfold localWeight; positivity
  have hnonneg (s) : 0 ≤ a s := prod_nonneg fun p _ => by unfold localWeight; positivity
  have hSubset : V ⊆ P.powerset.erase ∅ := fun s hs =>
    mem_erase.mpr ⟨(mem_erase.mp hs).1, hT (mem_erase.mp hs).2⟩
  have hRest : (∑ s ∈ V, a s) ≤ 2 / 3 := by
    have h := sum_le_sum_of_subset_of_nonneg hSubset (fun s _ _ => hnonneg s)
    have hTotal : (∑ s ∈ P.powerset.erase ∅, a s) + 1 ≤ 5 / 3 := by
      have he : (∑ s ∈ P.powerset.erase ∅, a s) + 1 = ∑ s ∈ P.powerset, a s := by
        simp [a]
      rw [he, ← prod_one_add]
      exact odd_euler_product_le P hP
    linarith
  have hLower : -(∑ s ∈ V, a s) ≤ ∑ s ∈ V, ∏ p ∈ s, -localWeight p := by
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro s _
    have he : |∏ p ∈ s, -localWeight p| = a s := by
      simp only [abs_prod, abs_neg, abs_of_nonneg (hWeight _), a]
    rw [← he]
    exact neg_abs_le _
  have hSplit : (∑ s ∈ V, ∏ p ∈ s, -localWeight p) + 1 =
      ∑ s ∈ T, ∏ p ∈ s, -localWeight p := by
    simpa [V] using (sum_erase_add (s := T) (fun s => ∏ p ∈ s, -localWeight p) hEmpty)
  linarith

/-- The signed product over bad primes remains positive inside each good-prime
fiber of a coprime squarefree prefix. -/
theorem grouped_prefix_nonneg (G B : Finset ℕ) (hB : ∀ p ∈ B, 3 ≤ p ∧ Odd p)
    (X : ℕ) (w : ℕ → ℝ) (hw : ∀ p ∈ G, 0 ≤ w p) :
    0 ≤ ∑ g ∈ G.powerset.filter (fun g => (∏ p ∈ g, p) ≤ X),
      (∏ p ∈ g, w p) *
        ∑ b ∈ B.powerset.filter (fun b => (∏ p ∈ g, p) * (∏ p ∈ b, p) ≤ X),
          ∏ p ∈ b, -localWeight p := by
  classical
  apply sum_nonneg
  intro g hg
  refine mul_nonneg (prod_nonneg fun p hp => hw p ((mem_powerset.mp (mem_filter.mp hg).1) hp)) ?_
  refine le_trans (by norm_num : (0 : ℝ) ≤ 1 / 3) (signed_bad_sum_lower B hB _ (filter_subset ..) ?_)
  exact mem_filter.mpr ⟨empty_mem_powerset B, by simpa using (mem_filter.mp hg).2⟩

/-- Reassemble the good and bad primes before applying the signed prefix bound. -/
theorem disjoint_prefix_nonneg (G B : Finset ℕ) (hGB : Disjoint G B)
    (hG : ∀ p ∈ G, 1 ≤ p) (hB : ∀ p ∈ B, 3 ≤ p ∧ Odd p) (X : ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ G, 0 ≤ w p) (hneg : ∀ p ∈ B, w p = -localWeight p) :
    0 ≤ ∑ s ∈ (G ∪ B).powerset.filter (fun s => (∏ p ∈ s, p) ≤ X),
      ∏ p ∈ s, w p := by
  classical
  let T := (G ∪ B).powerset.filter (fun s => (∏ p ∈ s, p) ≤ X)
  let A := G.powerset.filter (fun s => (∏ p ∈ s, p) ≤ X)
  have hTo (s) (hs : s ∈ T) : s ∩ G ∈ A := by
    refine mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, ?_⟩
    refine le_trans (prod_le_prod_of_subset_of_one_le inter_subset_left ?_) (mem_filter.mp hs).2
    intro p hp _
    rcases mem_union.mp (mem_powerset.mp (mem_filter.mp hs).1 hp) with hh | hh
    · exact hG p hh
    · exact (by decide : 1 ≤ 3).trans (hB p hh).1
  rw [← sum_fiberwise_of_maps_to hTo (fun s => ∏ p ∈ s, w p)]
  have hEq (g) (hg : g ∈ A) :
      (∑ s ∈ T.filter (fun s => s ∩ G = g), ∏ p ∈ s, w p) =
      (∏ p ∈ g, w p) *
        ∑ b ∈ B.powerset.filter (fun b => (∏ p ∈ g, p) * (∏ p ∈ b, p) ≤ X),
          ∏ p ∈ b, -localWeight p := by
    have hgsub := mem_powerset.mp (mem_filter.mp hg).1
    rw [mul_sum]
    symm
    apply sum_bij' (fun b _ => g ∪ b) (fun s _ => s \ G)
    · intro b hb
      have hbsub := mem_powerset.mp (mem_filter.mp hb).1
      have hgb := hGB.mono hgsub hbsub
      have hgb_inter : (g ∪ b) ∩ G = g := by
        ext p
        constructor
        · intro hp
          rcases mem_union.mp (mem_inter.mp hp).1 with h | h
          · exact h
          · exact False.elim (disjoint_left.mp hGB (mem_inter.mp hp).2 (hbsub h))
        · exact fun hp => mem_inter.mpr ⟨mem_union_left _ hp, hgsub hp⟩
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩, hgb_inter⟩
      · exact union_subset_union hgsub hbsub
      · rw [prod_union hgb]
        exact (mem_filter.mp hb).2
    · intro s hs
      rcases mem_filter.mp hs with ⟨hT, hg'⟩
      have hSub := mem_powerset.mp (mem_filter.mp hT).1
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
      · intro p hp
        exact (mem_union.mp (hSub (mem_sdiff.mp hp).1)).resolve_left (mem_sdiff.mp hp).2
      · rw [← hg', ← prod_union (disjoint_sdiff_inter s G).symm, union_comm, sdiff_union_inter]
        exact (mem_filter.mp hT).2
    · intro b hb
      have hbsub := mem_powerset.mp (mem_filter.mp hb).1
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hn⟩
        · exact False.elim (hn (hgsub h))
        · exact h
      · exact fun h => ⟨Or.inr h, fun hp => disjoint_left.mp hGB hp (hbsub h)⟩
    · intro s hs
      rw [← (mem_filter.mp hs).2, union_comm, sdiff_union_inter]
    · intro b hb
      have hbsub := mem_powerset.mp (mem_filter.mp hb).1
      rw [prod_union (hGB.mono hgsub hbsub)]
      exact congrArg (fun y => (∏ p ∈ g, w p) * y)
        (prod_congr rfl fun p hp => (hneg p (hbsub hp)).symm)
  rw [sum_congr rfl hEq]
  exact grouped_prefix_nonneg G B hB X w hw

/-- The prime factors in the squarefree Ramanujan coefficient divided by
the square of the totient. -/
noncomputable def localRamanujanWeight (n p : ℕ) : ℝ :=
  if p ∣ n then 1 / ((p : ℝ) - 1) else -localWeight p

/-- A coprimality restriction on the denominator preserves every prefix's
nonnegativity for positive even targets. This is the arithmetic sum left after
factoring out the primitive conductor from an exceptional square term. -/
theorem coprime_squarefree_prefix_nonneg (n d X : ℕ) (hn : Even n) :
    0 ≤ ∑ m ∈ (Icc 1 X).filter (fun m => Squarefree m ∧ Nat.Coprime m d),
      ∏ p ∈ m.primeFactors, localRamanujanWeight n p := by
  classical
  let P := (Icc 1 X).filter (fun p => p.Prime ∧ p.Coprime d)
  let G := P.filter (· ∣ n)
  let B := P.filter (fun p => ¬p ∣ n)
  have hP (p) (hp : p ∈ P) : 1 ≤ p ∧ p ≤ X ∧ p.Prime ∧ p.Coprime d := by
    rcases mem_filter.mp hp with ⟨hp, hprime, hcop⟩
    exact ⟨(mem_Icc.mp hp).1, (mem_Icc.mp hp).2, hprime, hcop⟩
  have hPG : G ∪ B = P := filter_union_filter_not_eq _ _
  have hPr (s : Finset ℕ) (h : s ⊆ P) (p) (hp : p ∈ s) : p.Prime := (hP p (h hp)).2.2.1
  have hgb : Disjoint G B := disjoint_filter_filter_not P P (· ∣ n)
  have hPsum : 0 ≤ ∑ s ∈ P.powerset.filter (fun s => (∏ p ∈ s, p) ≤ X),
      ∏ p ∈ s, localRamanujanWeight n p := by
    rw [← hPG]
    refine disjoint_prefix_nonneg G B hgb (fun p hp => (hP p (mem_filter.mp hp).1).1)
      (fun p hp => ?_) X _ (fun p hp => ?_) (fun p hp => ?_)
    · have hprime := (hP p (mem_filter.mp hp).1).2.2.1
      have hne : p ≠ 2 := fun hp2 => (mem_filter.mp hp).2 (hp2 ▸ even_iff_two_dvd.mp hn)
      exact ⟨by have := hprime.two_le; omega, hprime.odd_of_ne_two hne⟩
    · have hprime := (hP p (mem_filter.mp hp).1).2.2.1
      have hpR : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
      rw [localRamanujanWeight, ite_eq_left (mem_filter.mp hp).2]
      exact div_nonneg (by norm_num) (sub_nonneg.mpr hpR.le)
    · exact ite_eq_right (mem_filter.mp hp).2
  refine hPsum.trans_eq ?_
  refine sum_nbij' (fun s => ∏ p ∈ s, p) (fun m => m.primeFactors) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    have hsP := mem_powerset.mp (mem_filter.mp hs).1
    have hPos : 0 < ∏ p ∈ s, p := prod_pos fun p hp => (hPr s hsP p hp).pos
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hPos, (mem_filter.mp hs).2⟩, ?_, ?_⟩
    · apply squarefree_prod_of_pairwise_isCoprime
      · intro a ha b hb hab
        exact Nat.coprime_iff_isRelPrime.mp
          ((Nat.coprime_primes (hPr s hsP a ha) (hPr s hsP b hb)).mpr hab)
      · exact fun p hp => (hPr s hsP p hp).squarefree
    · exact Nat.coprime_prod_left_iff.mpr fun p hp => (hP p (hsP hp)).2.2.2
  · intro m hm
    obtain ⟨hI, hsq, hcop⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
    · intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.pos,
        (Nat.le_of_dvd (mem_Icc.mp hI).1 hdvd).trans (mem_Icc.mp hI).2⟩,
        hprime, hcop.of_dvd_left hdvd⟩
    · rw [Nat.prod_primeFactors_of_squarefree hsq]
      exact (mem_Icc.mp hI).2
  · intro s hs
    exact Nat.primeFactors_prod (hPr s (mem_powerset.mp (mem_filter.mp hs).1))
  · intro m hm
    exact Nat.prod_primeFactors_of_squarefree (mem_filter.mp hm).2.1
  · intro s hs
    rw [Nat.primeFactors_prod (hPr s (mem_powerset.mp (mem_filter.mp hs).1))]

end ExceptionalSquarePrefix

namespace ExceptionalSquarePrefix

open Finset

/-- The primitive Gauss square extracts the parity sign of a real character. -/
theorem real_primitive_gauss_square {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hPrimitive : χ.IsPrimitive) (hReal : χ⁻¹ = χ) :
    gaussSum χ ZMod.stdAddChar ^ 2 = χ (-1) * (d : ℂ) := by
  let τ := gaussSum χ ZMod.stdAddChar
  have hConj : τ = χ (-1) * starRingEnd ℂ τ := by
    simpa only [hReal] using gaussSum_inv_eq_conj χ ZMod.stdAddChar
  have hNorm : ‖τ‖ = Real.sqrt (d : ℝ) := DirichletCharacter.norm_gaussSum_stdAddChar hPrimitive
  change τ ^ 2 = χ (-1) * (d : ℂ)
  calc
    τ ^ 2 = τ * τ := pow_two τ
    _ = τ * (χ (-1) * starRingEnd ℂ τ) := congrArg (fun z => τ * z) hConj
    _ = χ (-1) * (τ * starRingEnd ℂ τ) := by ring
    _ = _ := by
      rw [Complex.mul_conj, ← Complex.sq_norm, hNorm,
        Real.sq_sqrt (Nat.cast_nonneg d), Complex.ofReal_natCast]

/-- The coprime prefix is nonnegative for the exact Ramanujan coefficient
already used in the project's skirt model. -/
theorem project_coefficient_prefix_nonneg (n d X : ℕ) (hEven : Even n) :
    0 ≤ ∑ m ∈ (Icc 1 X).filter (fun m => Nat.Coprime m d),
      (GoldbachExplicitModeledMajor.coefficient m n).re := by
  classical
  have hTerm (m : ℕ) (hm : m ∈ (Icc 1 X).filter (fun m => Nat.Coprime m d)) :
      (GoldbachExplicitModeledMajor.coefficient m n).re =
        if Squarefree m then ∏ p ∈ m.primeFactors, localRamanujanWeight n p else 0 := by
    have hPos : 0 < m := (mem_Icc.mp (mem_filter.mp hm).1).1
    by_cases hSquare : Squarefree m
    · rw [ite_eq_left hSquare]
      have h := GoldbachExplicitModeledMajor.coefficient_prime_product n m.primeFactors
        (fun _ hp => Nat.prime_of_mem_primeFactors hp)
      rw [Nat.prod_primeFactors_of_squarefree hSquare] at h
      simpa only [GoldbachExplicitModeledMajor.localCoefficient, localRamanujanWeight,
        localWeight, Complex.ofReal_re] using congrArg Complex.re h
    · simp [hSquare, GoldbachExplicitModeledMajor.coefficient_not_squarefree n hPos hSquare]
  rw [sum_congr rfl hTerm, ← sum_filter, filter_filter]
  simpa only [and_comm] using coprime_squarefree_prefix_nonneg n d X hEven

end ExceptionalSquarePrefix

end

section

namespace BandTail
open Finset GoldbachExplicitModeledMajor
noncomputable section

private theorem coprime_prod_factors {p : ℕ} {s : Finset ℕ} (hp : p.Prime)
    (hs : ∀ r∈s, r.Prime) (hps : p∉s) : p.Coprime (∏ r∈s, r) :=
  Nat.coprime_prod_right_iff.mpr (fun r hr => (Nat.coprime_primes hp (hs r hr)).mpr (fun e => hps (e ▸ hr)))

theorem coeff_norm_le (q n : ℕ) (hq : 0<q) :
    ‖coefficient q n‖ ≤ 1/(q.totient:ℝ) := by
  by_cases hsf : Squarefree q
  · suffices H : ∀ s : Finset ℕ, (∀ p∈s, p.Prime) →
        ‖coefficient (∏ p∈s, p) n‖ ≤ 1/((∏ p∈s, p).totient:ℝ) by
      simpa only [Nat.prod_primeFactors_of_squarefree hsf] using H q.primeFactors
        (fun _ h => Nat.prime_of_mem_primeFactors h)
    intro s
    induction s using Finset.induction_on with
    | empty => simp [coefficient_one]
    | @insert p s hp ih =>
      intro hs
      have hprime := hs p (mem_insert_self ..)
      have hs' (r : ℕ) (hr : r∈s) := hs r (mem_insert_of_mem hr)
      have hc := coprime_prod_factors hprime hs' hp
      have hpos : 0<∏ r∈s, r := prod_pos fun i hi => (hs' i hi).pos
      rw [prod_insert hp,coefficient_mul hprime.pos hpos hc,Nat.totient_mul hc,Nat.cast_mul,norm_mul,
        coefficient_prime hprime, Complex.norm_real,Real.norm_eq_abs]
      have hR : (2:ℝ)≤p := by exact_mod_cast hprime.two_le
      have hp1 : 0≤(p:ℝ)-1 := by linarith
      have hf : |localCoefficient p n| ≤ 1/(p.totient:ℝ) := by
        rw [Nat.totient_prime hprime,Nat.cast_sub hprime.one_le,Nat.cast_one]
        dsimp [localCoefficient]
        split_ifs
        · rw [abs_of_nonneg (by positivity)]
        · rw [abs_neg,abs_of_nonneg (by positivity)]
          apply one_div_le_one_div_of_le (by linarith)
          nlinarith [mul_nonneg (show 0≤(p:ℝ)-1 by linarith) (show 0≤(p:ℝ)-2 by linarith)]
      exact (mul_le_mul hf (ih hs') (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · rw [coefficient_not_squarefree n hq hsf, norm_zero]; positivity

theorem coeff_bad_prime (p r n : ℕ) (hp : p.Prime) (hpn : ¬p∣n) (hr : 0<r) :
    ‖coefficient (p*r) n‖ ≤ 1/((p:ℝ)-1)^2 * (1/(r.totient:ℝ)) := by
  by_cases hc : p.Coprime r
  · rw [coefficient_mul hp.pos hr hc,norm_mul,coefficient_prime hp,Complex.norm_real,Real.norm_eq_abs,
      localCoefficient,if_neg hpn,abs_neg,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (coeff_norm_le r n hr) (by positivity)
  · have hpr : p∣r := by simpa [hp.coprime_iff_not_dvd] using hc
    have hsf : ¬Squarefree (p*r) := fun h =>
      Nat.squarefree_iff_prime_squarefree.mp h p hp (Nat.mul_dvd_mul_left _ hpr)
    rw [coefficient_not_squarefree n (Nat.mul_pos hp.pos hr) hsf,norm_zero]
    positivity

theorem good_product {s : Finset ℕ} {n : ℕ} (hs : ∀ p∈s, p.Prime ∧ p∣n) :
    coefficient (∏ p∈s, p) n = ((1/((∏ p∈s, p).totient:ℝ):ℝ):ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp [coefficient_one]
  | @insert p s hp ih =>
    have hprime := (hs p (mem_insert_self ..)).1
    have hpn := (hs p (mem_insert_self ..)).2
    have hs' (r : ℕ) (hr : r∈s) := hs r (mem_insert_of_mem hr)
    have hc := coprime_prod_factors hprime (fun r hr => (hs' r hr).1) hp
    have hpos : 0<∏ r∈s, r := prod_pos fun i hi => (hs' i hi).1.pos
    rw [prod_insert hp,coefficient_mul hprime.pos hpos hc,Nat.totient_mul hc,ih hs',coefficient_prime hprime,
      localCoefficient,if_pos hpn,Nat.totient_prime hprime,Nat.cast_mul,Nat.cast_sub hprime.one_le,Nat.cast_one,←Complex.ofReal_mul]
    congr 1
    simp only [div_eq_mul_inv, mul_inv, mul_pow, inv_pow]; ring

theorem bad_product {s : Finset ℕ} {n : ℕ} (hs : ∀ p∈s, p.Prime ∧ ¬p∣n) :
    coefficient (∏ p∈s, p) n =
      (((ArithmeticFunction.moebius (∏ p∈s, p):ℝ)/((∏ p∈s, p).totient:ℝ)^2:ℝ):ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp [coefficient_one]
  | @insert p s hp ih =>
    have hprime := (hs p (mem_insert_self ..)).1
    have hpn := (hs p (mem_insert_self ..)).2
    have hs' (r : ℕ) (hr : r∈s) := hs r (mem_insert_of_mem hr)
    have hc := coprime_prod_factors hprime (fun r hr => (hs' r hr).1) hp
    have hpos : 0<∏ r∈s, r := prod_pos fun i hi => (hs' i hi).1.pos
    rw [prod_insert hp,coefficient_mul hprime.pos hpos hc,Nat.totient_mul hc,ih hs',coefficient_prime hprime,
      localCoefficient,if_neg hpn,Nat.totient_prime hprime,Nat.cast_mul,Nat.cast_sub hprime.one_le,Nat.cast_one,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,ArithmeticFunction.moebius_apply_prime hprime,←Complex.ofReal_mul]
    push_cast
    simp only [div_eq_mul_inv, mul_inv, mul_pow, inv_pow]; ring

theorem coefficient_factorization (q n : ℕ) (hsq : Squarefree q) (hn : 0<n) :
    ∃ d m : ℕ, q=d*m ∧ d∣n ∧ m.Coprime n ∧
      coefficient q n = (((ArithmeticFunction.moebius m:ℝ)/((d.totient:ℝ)*(m.totient:ℝ)^2):ℝ):ℂ) := by
  classical
  let G := q.primeFactors.filter (fun p => p∣n)
  let B := q.primeFactors \ G
  let d := ∏ p∈G, p
  let m := ∏ p∈B, p
  have hG (p : ℕ) (hp : p∈G) : p.Prime ∧ p∣n := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors h1,h2⟩
  have hB (p : ℕ) (hp : p∈B) : p.Prime ∧ ¬p∣n := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors h1,fun hd => h2 (mem_filter.mpr ⟨h1,hd⟩)⟩
  have hqm : q=d*m := by
    have h := Finset.prod_sdiff (f:=id) (s₁:=G) (s₂:=q.primeFactors) (Finset.filter_subset ..)
    simpa [d,m,B,Nat.prod_primeFactors_of_squarefree hsq,mul_comm] using h.symm
  have hdn : d∣n := by
    have hsub : G ⊆ n.primeFactors := fun p hp => Nat.mem_primeFactors.mpr ⟨(hG p hp).1,(hG p hp).2,hn.ne'⟩
    exact dvd_trans (Finset.prod_dvd_prod_of_subset G n.primeFactors id hsub) (Nat.prod_primeFactors_dvd n)
  have hmn : m.Coprime n := Nat.coprime_prod_left_iff.mpr fun p hp => (hB p hp).1.coprime_iff_not_dvd.mpr (hB p hp).2
  refine ⟨d,m,hqm,hdn,hmn,?_⟩
  rw [hqm,coefficient_mul (prod_pos (fun p hp => (hG p hp).1.pos)) (prod_pos (fun p hp => (hB p hp).1.pos))
    (hmn.of_dvd_right hdn).symm, show coefficient d n = _ from good_product hG,
    show coefficient m n = _ from bad_product hB,←Complex.ofReal_mul]
  congr 1
  simp only [div_eq_mul_inv, mul_inv, mul_pow, inv_pow]; ring
end
end BandTail

end

section

namespace BandTail
open Finset ArithmeticFunction GoldbachExplicitModeledMajor
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section

def smooth (n k : ℕ) : Prop := ∀ p ∈ k.primeFactors, p∣n
instance smoothDec (n k : ℕ) : Decidable (smooth n k) := by unfold smooth; infer_instance

def g (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun k => if k=0 then 0 else if smooth n k then 1 else 0,by simp⟩

@[simp] theorem g_one (n : ℕ) : g n 1=1 := by simp [g,smooth]
theorem g_mul (n a b : ℕ) : g n (a*b)=g n a*g n b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have hs : smooth n (a*b) ↔ smooth n a ∧ smooth n b := by
    simp only [smooth,Nat.primeFactors_mul ha hb,mem_union]
    constructor
    · intro h; exact ⟨fun p hp => h p (Or.inl hp),fun p hp => h p (Or.inr hp)⟩
    · rintro ⟨x,y⟩ p (h|h)
      · exact x p h
      · exact y p h
  simp only [g,coe_mk, mul_ne_zero ha hb,ha,hb,ite_false]
  by_cases h1 : smooth n a <;> by_cases h2 : smooth n b <;> simp [hs,h1,h2]
theorem g_mult (n : ℕ) : IsMultiplicative (g n) := ⟨g_one n, fun {_ _} _ => g_mul n _ _⟩
theorem g_prime (n p : ℕ) (hp : p.Prime) : g n p=if p∣n then 1 else 0 := by
  simp [g,smooth,hp.ne_zero,hp.primeFactors]

def F (n : ℕ) : ArithmeticFunction ℝ := ⟨fun q => (q:ℝ)*(coefficient q n).re,by simp⟩

theorem coeff_real {q : ℕ} (hq : 0<q) (n : ℕ) : coefficient q n = (((coefficient q n).re:ℝ):ℂ) := by
  by_cases hsf : Squarefree q
  · have he := coefficient_prime_product n q.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    rw [Nat.prod_primeFactors_of_squarefree hsf] at he
    rw [he]; rfl
  · rw [coefficient_not_squarefree n hq hsf]; simp
theorem F_mult (n : ℕ) : IsMultiplicative (F n) := by
  refine ⟨by simp [F,coefficient_one],fun {a b} hab => ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have hzero : (coefficient a n).im=0 := by rw [coeff_real ha.bot_lt n]; rfl
  simp [F,coefficient_mul ha.bot_lt hb.bot_lt hab,Complex.mul_re,hzero]
  ring
theorem F_prime (n p : ℕ) (hp : p.Prime) : F n p=(p:ℝ)*localCoefficient p n := by simp [F,coefficient_prime hp]
theorem F_higher (n p j : ℕ) (hp : p.Prime) : F n (p^(j+2))=0 := by simp [F,coefficient_higher_power hp j n]

def invG (n : ℕ) : ArithmeticFunction ℝ := pmul (μ : ArithmeticFunction ℝ) (g n)
def h (n : ℕ) : ArithmeticFunction ℝ := invG n * F n

theorem h_mult (n : ℕ) : IsMultiplicative (h n) :=
  (isMultiplicative_moebius.intCast.pmul (g_mult n)).mul (F_mult n)

theorem inverse_id (n : ℕ) : g n * invG n = 1 := by
  ext k
  have heq : (g n*invG n) k = g n k * (((ζ : ArithmeticFunction ℝ)*μ) k) := by
    simp only [ArithmeticFunction.mul_apply,Finset.mul_sum,invG,pmul_apply]
    apply Finset.sum_congr rfl
    intro ab hab
    have h0 : 0<ab.1 := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hab)
    have hG : g n k=g n ab.1*g n ab.2 := (Nat.mem_divisorsAntidiagonal.mp hab).1 ▸ g_mul n ab.1 ab.2
    rw [hG]
    simp [zeta_apply,h0.ne']; ring
  rw [heq,coe_zeta_mul_coe_moebius]
  by_cases hk : k=1 <;> simp [ArithmeticFunction.one_apply,hk]
theorem convolution (n : ℕ) : F n = g n*h n := by rw [h,←mul_assoc,inverse_id,one_mul]

theorem h_prime_recurrence (n p j : ℕ) (hp : p.Prime) :
    h n (p^(j+1))=F n (p^(j+1))-g n p*F n (p^j) := by
  let q := p^(j+1)
  have hq : q≠0 := pow_ne_zero _ hp.ne_zero
  let v := fun d : ℕ => invG n d * F n (q/d)
  have hv : h n q = ∑ d ∈ q.divisors, v d := by
    rw [h,ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun a b : ℕ => invG n a * F n b)]
  have h1 : ({1,p}:Finset ℕ) ⊆ q.divisors := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _,hq⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_pow_self _ (by omega),hq⟩
  have hsum : ∑ d ∈ q.divisors,v d = ∑ d ∈ ({1,p}:Finset ℕ),v d := by
    symm; apply sum_subset h1
    intro d hd hn
    obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mem_divisors hd)
    by_cases hi0 : i=0
    · exfalso; apply hn; simp [he,hi0]
    by_cases hi1 : i=1
    · exfalso; apply hn; simp [he,hi1]
    have hm : μ d=0 := by rw [he, moebius_apply_prime_pow hp hi0,if_neg hi1]
    simp [v,invG,pmul_apply,intCoe_apply,hm]
  have hdiv : q/p=p^j := by dsimp [q]; rw [pow_succ,Nat.mul_div_cancel _ hp.pos]
  change h n q = _
  rw [hv,hsum,Finset.sum_insert (by simpa using hp.ne_one.symm : (1:ℕ)∉({p}:Finset ℕ)),Finset.sum_singleton]
  simp [v,invG,pmul_apply,intCoe_apply,moebius_apply_prime hp,hdiv,q]
  ring

theorem h_prime (n p : ℕ) (hp : p.Prime) : h n p =
    if p∣n then 1/((p:ℝ)-1) else -(p:ℝ)/((p:ℝ)-1)^2 := by
  have he := h_prime_recurrence n p 0 hp
  have he1 : F n 1=1 := (F_mult n).map_one
  simp only [Nat.zero_add,pow_one,pow_zero,he1,F_prime n p hp,g_prime n p hp,mul_one] at he
  rw [he]; dsimp [localCoefficient]
  have hr1 : (p:ℝ)-1≠0 := by
    have ht : (2:ℝ)≤p := by exact_mod_cast hp.two_le
    linarith
  split_ifs <;> field_simp <;> ring
theorem h_square (n p : ℕ) (hp : p.Prime) : h n (p^2) =
    if p∣n then -(p:ℝ)/((p:ℝ)-1) else 0 := by
  have he := h_prime_recurrence n p 1 hp
  rw [F_higher n p 0 hp,pow_one,g_prime n p hp,F_prime n p hp] at he
  rw [he]; dsimp [localCoefficient]; split_ifs <;> ring
theorem h_cube (n p j : ℕ) (hp : p.Prime) : h n (p^(j+3))=0 := by
  have he := h_prime_recurrence n p (j+2) hp
  rw [F_higher n p j hp,show j+2+1=(j+1)+2 by omega,F_higher n p (j+1) hp] at he
  simpa [show j+2+1=j+3 by omega] using he

end
end BandTail

end

section

namespace BandTail
open Finset
noncomputable section

private theorem pairPos {q : ℕ} {v : ℕ × ℕ} (hv : v ∈ q.divisorsAntidiagonal) : 0<v.1 ∧ 0<v.2 :=
  ⟨Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hv),
   Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hv)⟩

theorem unpair (U : ℕ) (F : ℕ×ℕ → ℝ) (hF : ∀ x, 0 ≤ F x) :
    (∑ q ∈ Icc 1 U, ∑ v ∈ q.divisorsAntidiagonal, F v) ≤
      ∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U, F (a,b) := by
  classical
  let S := Icc 1 U
  have hf (q : ℕ) (hq : q ∈ S) :
      q.divisorsAntidiagonal = (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2=q) := by
    obtain ⟨hq0,hqQ⟩ := mem_Icc.mp hq
    ext ab
    constructor
    · intro hab
      have hm (a : ℕ) (ha : a ∈ q.divisors) : a ∈ S :=
        mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ha,(Nat.le_of_dvd hq0 (Nat.dvd_of_mem_divisors ha)).trans hqQ⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hm _ (Nat.fst_mem_divisors_of_mem_antidiagonal hab),
        hm _ (Nat.snd_mem_divisors_of_mem_antidiagonal hab)⟩,(Nat.mem_divisorsAntidiagonal.mp hab).1⟩
    · intro h; exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp h).2,by omega⟩
  calc
    _ = ∑ q ∈ S, ∑ v ∈ (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2=q), F v :=
      sum_congr rfl (fun q hq => by rw [hf q hq])
    _ = ∑ v ∈ (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2 ∈ S), F v :=
      sum_fiberwise_eq_sum_filter _ _ _ _
    _ ≤ ∑ v ∈ S ×ˢ S, F v := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun v _ _ => hF v)
    _ = _ := Finset.sum_product _ _ _

theorem invSquares (U : ℕ) : (∑ k ∈ Icc 1 U, ((k:ℝ)^2)⁻¹) ≤ 2 := by
  rcases U with _ | u
  · simp
  · have hUU : 1≤u+1 := by omega
    have H := sum_Ioc_inv_sq_le_sub (α:=ℝ) (by decide : 1 ≠ 0) hUU
    rw [← Finset.sum_Ioc_add_eq_sum_Icc hUU]
    norm_num at H ⊢
    linarith [show 0 ≤ ((u:ℝ)+1)⁻¹ by positivity]

theorem scaledInvSquares (X v U : ℕ) (hv : 0<v) :
    (X:ℝ) * (∑ k ∈ Icc 1 U, if X<v*k then ((k:ℝ)^2)⁻¹ else 0) ≤ 2*v := by
  by_cases h : X<v
  · have hc : (∑ k ∈ Icc 1 U, if X<v*k then ((k:ℝ)^2)⁻¹ else 0) ≤ 2 :=
      (sum_le_sum fun k _ => by split_ifs <;> first | rfl | positivity).trans (invSquares U)
    exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans (by exact_mod_cast (by omega : X*2 ≤ 2*v))
  have hm : 0<X/v := Nat.div_pos (by omega) hv
  have he : ∑ k ∈ Icc 1 U, (if X<v*k then ((k:ℝ)^2)⁻¹ else 0) =
      ∑ k ∈ Ioc (X/v) U, ((k:ℝ)^2)⁻¹ := by
    rw [← sum_filter]
    congr 1
    ext k
    simp only [mem_filter,mem_Icc,mem_Ioc,Nat.div_lt_iff_lt_mul hv]
    constructor <;> rintro h
    · exact ⟨by simpa [mul_comm] using h.2,h.1.2⟩
    · exact ⟨⟨by cases k <;> simp_all, h.2⟩,by simpa [mul_comm] using h.1⟩
  rw [he]
  by_cases hU : X/v≤U
  · have H := sum_Ioc_inv_sq_le_sub (α:=ℝ) hm.ne' hU
    have hc := H.trans (sub_le_self _ (by positivity))
    have hlim := Nat.div_add_mod X v
    have hmod := Nat.mod_lt X hv
    have hle : X ≤ 2*v*(X/v) := by nlinarith only [hlim,hmod,Nat.mul_le_mul_left v hm]
    have hr : 0<((X/v:ℕ):ℝ) := by exact_mod_cast hm
    refine (mul_le_mul_of_nonneg_left hc (by positivity : 0≤(X:ℝ))).trans ?_
    rw [←div_eq_mul_inv,div_le_iff₀ hr]
    exact_mod_cast hle
  · simp [Finset.Ioc_eq_empty_of_le (by omega : U≤X/v)]

theorem totient_series (U : ℕ) : (∑ q ∈ Icc 1 U, 1/((q:ℝ)*q.totient)) ≤ 4 := by
  let F := fun ab : ℕ×ℕ => ((ab.1:ℝ)^2)⁻¹ * ((ab.2:ℝ)^2)⁻¹
  calc
    _ ≤ ∑ q ∈ Icc 1 U, ∑ ab ∈ q.divisorsAntidiagonal, F ab := by
      apply sum_le_sum
      intro q hq
      have hq0 := (mem_Icc.mp hq).1
      have hφ := Nat.totient_pos.mpr hq0
      have hcount : q ≤ q.divisors.card*q.totient := calc
        _ = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
        _ ≤ ∑ _ ∈ q.divisors, q.totient := sum_le_sum fun d hd => Nat.le_of_dvd hφ (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
        _ = _ := by simp
      calc
        _ ≤ (q.divisors.card:ℝ)/(q:ℝ)^2 := by
          have hr : (0:ℝ)<q := by exact_mod_cast hq0
          have hφr : (0:ℝ)<q.totient := by exact_mod_cast hφ
          apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          have hc : (q:ℝ)≤q.divisors.card*q.totient := by exact_mod_cast hcount
          nlinarith only [mul_le_mul_of_nonneg_left hc hr.le]
        _ = ∑ ab ∈ q.divisorsAntidiagonal, ((q:ℝ)^2)⁻¹ := by
          rw [Nat.sum_divisorsAntidiagonal (fun _ _ => ((q:ℝ)^2)⁻¹)]; simp [div_eq_mul_inv]
        _ = _ := by
          apply sum_congr rfl; intro ab hab
          dsimp [F]
          rw [←(Nat.mem_divisorsAntidiagonal.mp hab).1,Nat.cast_mul,mul_pow,mul_inv]
    _ ≤ ∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U, F (a,b) := unpair U F (by intro x; dsimp [F]; positivity)
    _ = (∑ a ∈ Icc 1 U, ((a:ℝ)^2)⁻¹)^2 := by dsimp [F]; rw [sq,Finset.sum_mul_sum]
    _ ≤ 4 := by
      have h := pow_le_pow_left₀ (by exact sum_nonneg (fun _ _ => by positivity)) (invSquares U) 2
      norm_num at h ⊢; exact h

theorem totient_tail (X v U : ℕ) (hv : 0<v) :
    (X:ℝ)*(∑ q ∈ Icc 1 U, if X<v*q then 1/((q:ℝ)*q.totient) else 0) ≤ 8*v := by
  let F := fun ab : ℕ×ℕ => (1 / ((ab.1:ℝ)^2*ab.1.totient)) *
      (if X<v*ab.1*ab.2 then ((ab.2:ℝ)^2)⁻¹ else 0)
  have hF (x : ℕ×ℕ) : 0≤F x := by dsimp [F]; split_ifs <;> positivity
  have hh (q : ℕ) (hq : q ∈ Icc 1 U) :
      (if X<v*q then 1/((q:ℝ)*q.totient) else 0) ≤ ∑ ab ∈ q.divisorsAntidiagonal, F ab := by
    by_cases h : X<v*q
    · rw [if_pos h]
      have hq0 := (mem_Icc.mp hq).1
      have hqR : (0:ℝ)<q := by exact_mod_cast hq0
      have hφR : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
      have he : ∑ ab ∈ q.divisorsAntidiagonal, (ab.2.totient:ℝ) = (q:ℝ) := by
        exact_mod_cast (by rw [Nat.sum_divisorsAntidiagonal (fun (_ : ℕ) (b : ℕ) => b.totient), Nat.sum_div_divisors]; exact Nat.sum_totient q : ∑ ab ∈ q.divisorsAntidiagonal, ab.2.totient=q)
      calc
        _ = (∑ ab ∈ q.divisorsAntidiagonal, (ab.2.totient:ℝ))/((q:ℝ)^2*q.totient) := by rw [he]; field_simp
        _ = ∑ ab ∈ q.divisorsAntidiagonal, (ab.2.totient:ℝ)/((q:ℝ)^2*q.totient) := Finset.sum_div _ _ _
        _ ≤ _ := by
          apply sum_le_sum
          intro ab hab
          obtain ⟨ha,hb⟩ := pairPos hab
          have hprod := (Nat.mem_divisorsAntidiagonal.mp hab).1
          have habR : (ab.1:ℝ)*ab.2=q := by exact_mod_cast hprod
          have hφa : (0:ℝ)<ab.1.totient := by exact_mod_cast Nat.totient_pos.mpr ha
          have hbR : (0:ℝ)<ab.2 := by exact_mod_cast hb
          have haR : (0:ℝ)<ab.1 := by exact_mod_cast ha
          have hs := Nat.totient_super_multiplicative ab.1 ab.2
          rw [hprod] at hs
          have hs' : (ab.1.totient:ℝ)*ab.2.totient≤q.totient := by exact_mod_cast hs
          dsimp [F]
          rw [mul_assoc,hprod,if_pos h]
          rw [←habR,mul_pow]
          field_simp
          nlinarith only [hs']
    · rw [if_neg h]; exact sum_nonneg fun ab _ => hF ab
  calc
    _ ≤ (X:ℝ)*(∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U, F (a,b)) :=
      mul_le_mul_of_nonneg_left ((sum_le_sum hh).trans (unpair U F hF)) (by positivity)
    _ = ∑ a ∈ Icc 1 U, (1 / ((a:ℝ)^2*a.totient)) *
        ((X:ℝ) * ∑ b ∈ Icc 1 U, if X<(v*a)*b then ((b:ℝ)^2)⁻¹ else 0) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl; intro a _
      dsimp [F]
      rw [←Finset.mul_sum]; ring
    _ ≤ ∑ a ∈ Icc 1 U, 2*(v:ℝ)*(1/((a:ℝ)*a.totient)) := by
      apply sum_le_sum; intro a ha
      have ha0 := (Finset.mem_Icc.mp ha).1
      have hs := scaledInvSquares X (v*a) U (Nat.mul_pos hv ha0)
      refine (mul_le_mul_of_nonneg_left hs (by positivity : 0≤1/((a:ℝ)^2*a.totient))).trans_eq ?_
      push_cast
      have haR : (0:ℝ)<a := by exact_mod_cast ha0
      have hφR : (0:ℝ)<a.totient := by exact_mod_cast Nat.totient_pos.mpr ha0
      field_simp
    _ = 2*(v:ℝ)*(∑ a ∈ Icc 1 U, 1/((a:ℝ)*a.totient)) := (Finset.mul_sum ..).symm
    _ ≤ 8*v := by nlinarith only [mul_le_mul_of_nonneg_left (totient_series U) (show 0≤(v:ℝ) by positivity)]

end
end BandTail

end

section

/- The finite phase and Ramanujan identities in this section are adapted from
DFQDZZ's Apache-2.0 proof in goldbach-proofs PR #316,
commit e4ab24712555ae8c2c926adf19d368a9fb392c35. -/
namespace GoldbachExplicitModeledMajor
open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section

private theorem windowPhaseAdd (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem windowConjPhase (x : ℝ) : conj (phase x) = phase (-x) := by
  unfold phase
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

/-- Centering the square of the geometric sum makes its phase cancel exactly. -/
theorem windowKernelSquare (n : ℕ) (β : ℝ) :
    kernel n β ^ 2 * phase (-(n : ℝ) * β) = ((‖kernel n β‖ ^ 2 : ℝ) : ℂ) := by
  have hsym : kernel n β * phase (-(n : ℝ) * β) = conj (kernel n β) := by
    unfold kernel
    rw [sum_mul, map_sum]
    calc
      _ = ∑ k ∈ range (n + 1), conj (phase (((n - k : ℕ) : ℝ) * β)) := by
        refine sum_congr rfl fun k hk => ?_
        rw [windowConjPhase, ← windowPhaseAdd, Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hk))]
        congr 1
        ring
      _ = _ := by
        simpa only [Nat.add_sub_cancel] using
          (Finset.sum_range_reflect (fun k => conj (phase ((k : ℝ) * β))) (n + 1))
  calc
    _ = kernel n β * (kernel n β * phase (-(n : ℝ) * β)) := by ring
    _ = _ := by rw [hsym, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem windowRamPower {p : ℕ} (hp : p.Prime) (j h : ℕ) (hc : h.Coprime p) :
    ram (p ^ (j + 1)) h = if j = 0 then -1 else 0 := by
  have hd := hp.coprime_iff_not_dvd.mp hc.symm
  have hpow (k : ℕ) : ¬ p ^ (k + 1) ∣ h :=
    fun hh => hd ((dvd_pow_self p (Nat.succ_ne_zero k)).trans hh)
  rw [ram_primePower p j h hp, ite_eq_right (hpow j)]
  cases j with
  | zero => simp
  | succ k => simp [hpow k]

theorem windowRamUnit (q h : ℕ) (hc : h.Coprime q) : ram q h = ram q 1 := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => simp [ram]
  | prime_pow p j hp =>
    cases j with
    | zero => simp [ram_one]
    | succ k =>
      have hc' := (Nat.coprime_pow_right_iff (Nat.succ_pos k) h p).mp hc
      rw [windowRamPower hp k h hc', windowRamPower hp k 1 (by simp)]
  | coprime q r hq hr hqr iq ir =>
    obtain ⟨h₁,h₂⟩ := Nat.coprime_mul_iff_right.mp hc
    rw [ram_mul (by omega) (by omega) hqr, ram_mul (by omega) (by omega) hqr, iq h₁, ir h₂]

def windowAvg (q a : ℕ) : ℂ := (∑ r ∈ (range q).filter (fun r => r.Coprime q),
  phase ((r:ℝ)*a/q))/(q.totient:ℂ)

private theorem avg_const (q a : ℕ) (ha : a.Coprime q) :
    windowAvg q a = ram q 1/(q.totient:ℂ) := by
  have hm : (∑ r ∈ (range q).filter (fun r => r.Coprime q), phase ((r:ℝ)*a/q)) = ram q a := by
    unfold ram; apply sum_congr rfl; intro r _; congr 1; ring
  rw [windowAvg,hm,windowRamUnit q a ha]

def windowModel (n A B : ℕ) : ℂ :=
  ∑ q ∈ Ioc A B, ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
    ∫ t in (a:ℝ)/q-width n q..(a:ℝ)/q+width n q,
      (windowAvg q a * kernel n (t-(a:ℝ)/q))^2 * phase (-(n:ℝ)*t)

private theorem windowIntegral (n : ℕ) (c b : ℝ) (z : ℂ) :
    (∫ t in c-b..c+b, (z*kernel n (t-c))^2*phase (-(n:ℝ)*t)) =
      z^2*phase (-(n:ℝ)*c)*(kernelMass n b:ℂ) := by
  have ht := intervalIntegral.integral_comp_add_left
    (fun t => (z*kernel n (t-c))^2*phase (-(n:ℝ)*t)) (a := -b) (b := b) c
  rw [sub_eq_add_neg,← ht]
  calc
    _ = ∫ x in -b..b, (z^2*phase (-(n:ℝ)*c))*((‖kernel n x‖^2:ℝ):ℂ) := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      rw [add_sub_cancel_left,mul_add,windowPhaseAdd,← windowKernelSquare]
      ring
    _ = _ := by rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal]; rfl

theorem windowModel_re (n A B : ℕ) (hA : 1≤A) :
    (windowModel n A B).re = ∑ q ∈ Ioc A B, (coefficient q n).re * kernelMass n (width n q) := by
  unfold windowModel
  simp_rw [windowIntegral]
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro q hq
  have hq' : 1<q := lt_of_le_of_lt hA (mem_Ioc.mp hq).1
  have hrange : (range (q+1)).filter (fun a => a.Coprime q) = (range q).filter (fun a => a.Coprime q) := by
    ext a
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨ha,hc⟩
      have hne : a ≠ q := by
        rintro rfl
        simp [Nat.Coprime] at hc
        omega
      exact ⟨by omega,hc⟩
    · rintro ⟨ha,hc⟩; exact ⟨by omega,hc⟩
  rw [hrange,← sum_mul]
  have hc : (∑ a ∈ (range q).filter (fun a => a.Coprime q),
      windowAvg q a ^ 2 * phase (-(n:ℝ)*((a:ℝ)/q))) = coefficient q n := by
    unfold coefficient ram
    rw [map_sum,mul_sum]
    apply sum_congr rfl
    intro a ha
    rw [avg_const _ _ (mem_filter.mp ha).2,windowConjPhase]
    congr 2
    ring
  rw [hc,Complex.mul_re]; simp

end
end GoldbachExplicitModeledMajor

end

section

namespace BandTail
open Finset GoldbachExplicitModeledMajor MeasureTheory Filter Topology
noncomputable section

private theorem mass_nonneg (n q : ℕ) : 0 ≤ kernelMass n (width n q) := by
  apply intervalIntegral.integral_nonneg
  · linarith only [width_nonneg n q]
  · intro t _; positivity

theorem mass_upper (n q : ℕ) (hn : 1 ≤ n) (hq : 1 ≤ q) :
    kernelMass n (width n q) ≤ 8*(n:ℝ)*(cutoff n:ℝ)/q := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hK (x : ℝ) : ‖kernel n x‖ ≤ (n:ℝ)+1 := by
    unfold kernel
    exact (norm_sum_le ..).trans (by simp [phase,Complex.norm_exp])
  have hnn := mass_nonneg n q
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(width n q)) (b := width n q)
    (f := fun x : ℝ => ‖kernel n x‖^2) (C := ((n:ℝ)+1)^2) (fun t _ => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hK t) 2)
  change |kernelMass n (width n q)| ≤ _ at h
  rw [abs_of_nonneg hnn,abs_of_nonneg (by linarith only [width_nonneg n q])] at h
  refine h.trans ?_
  unfold width
  have hnpos : (0:ℝ) < n := by linarith
  have hQ : 0 ≤ (cutoff n:ℝ) := by positivity
  have hsq : ((n:ℝ)+1)^2 ≤ 4*(n:ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') (show 0 ≤ 3*(n:ℝ)+1 by positivity)]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hsq hQ]

private def bandWeight (n q : ℕ) : ℝ := kernelMass n (width n q)/(q:ℝ)

private theorem weight_mono (n i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) : bandWeight n j ≤ bandWeight n i := by
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  have hj' : (0:ℝ) < j := by exact_mod_cast hi.trans hij
  have hr : (i:ℝ) ≤ j := by exact_mod_cast hij
  have hw : width n j ≤ width n i := by
    by_cases hn : n=0
    · simp [width,hn]
    · unfold width
      gcongr
  unfold bandWeight
  apply div_le_div₀ (mass_nonneg n i) (kernelMass_mono (width_nonneg n j) hw n) hi' hr

theorem weighted_prefix_lower (A B : ℕ) (f w : ℕ → ℝ) (k : ℝ)
    (hab : A ≤ B) (hk : 0 ≤ k) (hw : ∀ i ≥ A,0 ≤ w i) (hm : ∀ i ≥ A,w (i+1) ≤ w i)
    (hp : ∀ i ≥ A,i ≤ B → -k ≤ ∑ j ∈ Ioc A i,f j) :
    -(k*w A) ≤ ∑ j ∈ Ioc A B,f j*w j := by
  have strong (i : ℕ) (hi : A ≤ i) (hiB : i ≤ B) :
      w i*((∑ j ∈ Ioc A i,f j)+k) ≤ (∑ j ∈ Ioc A i,f j*w j)+k*w A := by
    induction i,hi using Nat.le_induction with
    | base => simp [mul_comm]
    | succ i hi ih =>
      have h := ih (by omega)
      have hmono := hm i hi
      have hx := hp i hi (by omega)
      rw [sum_Ioc_succ_top hi,sum_Ioc_succ_top hi]
      nlinarith only [h,mul_nonneg (sub_nonneg.mpr hmono) (show 0 ≤ (∑ j ∈ Ioc A i,f j)+k by linarith)]
  have h := strong B hab le_rfl
  have v := hp B hab le_rfl
  nlinarith only [h,mul_nonneg (hw B hab) (show 0 ≤ (∑ j ∈ Ioc A B, f j)+k by linarith)]

theorem model_from_prefix (n B R : ℕ) (δ : ℝ) (hn : 1 ≤ n) (hR : 1 ≤ R) (hδ : 0 ≤ δ)
    (hprefix : ∀ i ≥ cutoff n,i ≤ R*cutoff n → -(δ*(cutoff n:ℝ)) ≤ ∑ q ∈ Ioc (cutoff n) i, F n q) :
    -((8*δ + 64/(R:ℝ))*(n:ℝ)) ≤ (windowModel n (cutoff n) B).re := by
  let A := cutoff n
  have ha : 1 ≤ A := cutoff_positive n
  have ha' : (0:ℝ) < A := by exact_mod_cast ha
  have hr' : (0:ℝ) < R := by exact_mod_cast hR
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [windowModel_re _ _ _ ha]
  change _ ≤ ∑ q ∈ Ioc A B, _
  by_cases hab : A ≤ B
  · let T := min B (R*A)
    have hT : A ≤ T := le_min hab (by dsimp [A]; nlinarith [Nat.mul_le_mul_right (cutoff n) hR])
    have hind := weighted_prefix_lower A T (F n) (bandWeight n) (δ*(A:ℝ)) hT (by positivity)
      (fun i _ => div_nonneg (mass_nonneg n i) (by positivity)) (fun i hi => weight_mono n _ _ (ha.trans hi) (by omega))
      (fun i hi hmax => hprefix i hi (hmax.trans (min_le_right _ _)))
    have hweight : bandWeight n A ≤ 8*(n:ℝ)/A := by
      have h := mass_upper n A hn ha
      change kernelMass n (width n A) ≤ 8*(n:ℝ)*A/A at h
      rw [mul_div_cancel_right₀ _ ha'.ne'] at h
      exact div_le_div_of_nonneg_right h ha'.le
    have hs : -(8*δ*(n:ℝ)) ≤ ∑ q ∈ Ioc A T, (coefficient q n).re * kernelMass n (width n q) := by
      calc
        _ ≤ -(δ*(A:ℝ)*bandWeight n A) := by
          have h := mul_le_mul_of_nonneg_left hweight (show 0 ≤ δ*(A:ℝ) by positivity)
          field_simp at h
          nlinarith only [h]
        _ ≤ _ := hind
        _ = _ := sum_congr rfl (fun q hq => by
          have hq' : (q:ℝ)≠0 := by exact_mod_cast (show q≠0 by have := (mem_Ioc.mp hq).1; omega)
          change (q:ℝ)*_ * (_/(q:ℝ)) = _
          field_simp)
    have ht : -(64*(n:ℝ)/R) ≤ ∑ q ∈ Ioc T B, (coefficient q n).re * kernelMass n (width n q) := by
      by_cases hB : B ≤ R*A
      · simp [T,min_eq_left hB]; positivity
      · rw [show T = R*A from min_eq_right (by omega)]
        have hsum := totient_tail (R*A) 1 B (by decide)
        let S := Ioc (R*A) B
        have he : ∑ q ∈ S, 1/((q:ℝ)*q.totient) ≤
          ∑ q ∈ Icc 1 B, if R*A < 1*q then 1/((q:ℝ)*q.totient) else 0 := by
          rw [← sum_filter]
          apply le_of_eq
          congr 1
          ext q; simp only [S,mem_Ioc,mem_filter,mem_Icc,one_mul]
          constructor <;> rintro h <;> omega
        have hsz : ((R:ℝ)*A)*(∑ q ∈ S,1/((q:ℝ)*q.totient)) ≤ 8 := by
          push_cast at hsum
          exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (by simpa only [Nat.cast_one,mul_one] using hsum)
        have hterm (q : ℕ) (hq : q∈S) : -((8*(n:ℝ)*A)*(1/((q:ℝ)*q.totient))) ≤
            (coefficient q n).re * kernelMass n (width n q) := by
          have hq0 : 1 ≤ q := by have := (mem_Ioc.mp hq).1; omega
          have hq' : (0:ℝ) < q := by exact_mod_cast hq0
          have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
          have hc := (Complex.abs_re_le_norm (coefficient q n)).trans (coeff_norm_le q n hq0)
          have hmass := mass_upper n q hn hq0
          have hprod := mul_le_mul hc hmass (mass_nonneg n q) (by positivity)
          have habs : |(coefficient q n).re * kernelMass n (width n q)| ≤ (1/(q.totient:ℝ))*(8*(n:ℝ)*(cutoff n:ℝ)/q) := by
            simpa only [abs_mul,abs_of_nonneg (mass_nonneg n q)] using hprod
          have hneg := (neg_le_of_abs_le habs)
          convert hneg using 1 <;> dsimp [A] <;> ring
        have hsum' := sum_le_sum hterm
        rw [sum_neg_distrib,← mul_sum] at hsum'
        refine le_trans ?_ hsum'
        apply neg_le_neg
        apply (le_div_iff₀ hr').mpr
        nlinarith only [mul_le_mul_of_nonneg_left hsz (show 0 ≤ 8*(n:ℝ) by positivity)]
    rw [← sum_Ioc_consecutive _ hT (min_le_left _ _)]
    have hid : 64*(n:ℝ)/R = (64/(R:ℝ))*(n:ℝ) := by ring
    linarith
  · simp [Ioc_eq_empty (by omega : ¬ A < B)]
    positivity

end
end BandTail

end

section

namespace BandTail
open Finset GoldbachExplicitModeledMajor Filter Topology
noncomputable section

theorem floor_from_uniform
    (uniform : ∀ R : ℕ, 1 ≤ R → ∀ δ : ℝ, 0 < δ → ∃ A₀ : ℕ,
      ∀ A ≥ A₀, ∀ n i : ℕ, A ≤ i → i ≤ R*A → -(δ*(A:ℝ)) ≤ ∑ q ∈ Ioc A i, F n q) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ B : ℕ,
      -(e*(n:ℝ)) ≤ (windowModel n (cutoff n) B).re := by
  intro e he
  let R : ℕ := ⌈128/e⌉₊+1
  have hR : 1 ≤ R := by dsimp [R]; omega
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hlarge : 128 / e ≤ (R:ℝ) := by
    dsimp [R]; push_cast; linarith only [Nat.le_ceil (128/e)]
  have hratio : 64/(R:ℝ) ≤ e/2 := (div_le_iff₀ hR').mpr (by
    have h := (div_le_iff₀ he).mp hlarge
    linarith)
  obtain ⟨A₀,hA⟩ := uniform R hR (e/16) (by positivity)
  refine ⟨2^A₀+1,?_⟩
  intro n hn B
  have hn' : 1 ≤ n := (Nat.succ_le_succ (Nat.zero_le (2^A₀))).trans hn
  have hlog : A₀ ≤ Nat.log 2 (n+2) := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
  have hl : 1 ≤ Nat.log 2 (n+2) := Nat.log_pos (by decide) (by omega)
  have hc : A₀ ≤ cutoff n := hlog.trans (by
    dsimp [cutoff]; nlinarith [Nat.mul_le_mul_left (Nat.log 2 (n+2)) hl])
  apply le_trans _ (model_from_prefix n B R (e/16) hn' hR (by positivity) (hA _ hc n))
  have hk : 8*(e/16)+64/(R:ℝ) ≤ e := by linarith
  exact neg_le_neg (mul_le_mul_of_nonneg_right hk (by positivity))

end
end BandTail

end

section

namespace BandTail
open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta
noncomputable section
def w (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => |h n d|/(d:ℝ)^(3/4:ℝ),by simp⟩
def z (n : ℕ) : ArithmeticFunction ℝ := ⟨fun d => h n d/(d:ℝ),by simp⟩
theorem w_mult (n : ℕ) : IsMultiplicative (w n) := by
  refine ⟨by simp [w,(h_mult n).map_one],fun {a b} hab => ?_⟩
  simp only [w,coe_mk,(h_mult n).map_mul_of_coprime hab,Nat.cast_mul,abs_mul,Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
  ring
theorem z_mult (n : ℕ) : IsMultiplicative (z n) := by
  refine ⟨by simp [z,(h_mult n).map_one],fun {a b} hab => ?_⟩
  simp [z,(h_mult n).map_mul_of_coprime hab]; ring
theorem w_nonneg (n d : ℕ) : 0≤w n d := by dsimp [w]; positivity

theorem localReduce (f : ℕ → ℝ) (hf : ∀ j, f (j+3)=0) (k : ℕ) :
    (∑ i ∈ range (k+1), f i)=f 0 + (if k≥1 then f 1 else 0) + (if k≥2 then f 2 else 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih]
    rcases k with _ | _ | j
    · simp
    · simp
    · simp [hf,show 2≤j+1+1 by omega,show 2≤j+1+1+1 by omega]

theorem wLocal (p n k : ℕ) (hp : p.Prime) :
    (∑ d ∈ (p^k).divisors, w n d) ≤ 1+6/((p:ℝ)^(3/2:ℝ)) := by
  have hp2 : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have hp1 : 0<(p:ℝ)-1 := by linarith
  have hpr : 0<(p:ℝ) := by linarith
  have hW1 : w n p ≤ 4/((p:ℝ)^(3/2:ℝ)) := by
    have h₁ : |h n p| ≤ 4/(p:ℝ) := by
      rw [h_prime n p hp]
      split_ifs
      · rw [abs_of_nonneg (by positivity)]; field_simp; linarith
      · rw [abs_div,abs_neg,abs_of_nonneg hpr.le,abs_of_nonneg (sq_nonneg _)]
        field_simp
        nlinarith [mul_nonneg (show 0≤(p:ℝ)-2 by linarith) (show 0≤3*(p:ℝ)-2 by linarith)]
    dsimp [w]
    calc
      _ ≤ (4/(p:ℝ))/((p:ℝ)^(3/4:ℝ)) := div_le_div_of_nonneg_right h₁ (by positivity)
      _ = 4/(p:ℝ)^(1+(3/4):ℝ) := by rw [Real.rpow_add hpr,Real.rpow_one,div_div]
      _ ≤ _ := by apply div_le_div_of_nonneg_left (by norm_num) (by positivity); exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hW2 : w n (p^2) ≤ 2/(p:ℝ)^(3/2:ℝ) := by
    have he : |h n (p^2)| ≤ 2 := by
      rw [h_square n p hp]; split_ifs
      · rw [abs_div,abs_neg,abs_of_nonneg hpr.le,abs_of_nonneg hp1.le]; apply (div_le_iff₀ hp1).mpr; linarith
      · norm_num
    change |h n (p^2)| / ((p^2:ℕ):ℝ)^(3/4:ℝ) ≤ _
    rw [Nat.cast_pow,←Real.rpow_natCast_mul hpr.le,show (↑(2:ℕ):ℝ)*(3/4)=3/2 by norm_num]
    exact div_le_div_of_nonneg_right he (by positivity)
  rw [Nat.sum_divisors_prime_pow hp,localReduce (fun j => w n (p^j)) (fun j => by simp [w,h_cube n p j hp])]
  simp only [pow_zero,pow_one,(w_mult n).map_one]
  simp only [div_eq_mul_inv] at hW1 hW2 ⊢
  split_ifs <;> linarith [w_nonneg n p,w_nonneg n (p^2)]

theorem zLocal (p n k : ℕ) (hp : p.Prime) : 0≤∑ d ∈ (p^k).divisors,z n d := by
  rw [Nat.sum_divisors_prime_pow hp,localReduce (fun j => z n (p^j)) (fun j => by simp [z,h_cube n p j hp])]
  simp only [pow_zero,pow_one,(z_mult n).map_one]
  have h2 : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have hp1 : 0<(p:ℝ)-1 := by linarith
  have hpr : 0<(p:ℝ) := by linarith
  have hsq : 1≤((p:ℝ)-1)^2 := by nlinarith [mul_nonneg (show 0≤(p:ℝ)-2 by linarith) (show 0≤(p:ℝ) by linarith)]
  simp only [z,coe_mk,h_prime n p hp,h_square n p hp,Nat.cast_pow]
  by_cases hpn : p∣n
  · simp only [hpn,ite_true]
    split_ifs with hk hk2
    · field_simp; nlinarith [mul_pos hpr hp1]
    · positivity
    · omega
    · norm_num
  · simp only [hpn,ite_false,zero_div,ite_self,add_zero]
    split_ifs
    · field_simp; nlinarith [mul_le_mul_of_nonneg_right hsq hpr.le]
    · norm_num

def universal : ℝ := Real.exp (6*∑' j : ℕ, ((j:ℝ)^(3/2:ℝ))⁻¹)

theorem uniformDivisors (n M : ℕ) (hM : 0<M) :
    (∑ d ∈ M.divisors, w n d) ≤ universal := by
  let A : ArithmeticFunction ℝ := w n * (ζ : ArithmeticFunction ℝ)
  have hA : IsMultiplicative A := (w_mult n).mul isMultiplicative_zeta.natCast
  have he (m : ℕ) : A m = ∑ d ∈ m.divisors,w n d := coe_mul_zeta_apply
  have hprod := hA.multiplicative_factorization A hM.ne'
  rw [he] at hprod
  rw [hprod,Finsupp.prod]
  calc
    _ ≤ ∏ p ∈ M.factorization.support, Real.exp (6/((p:ℝ)^(3/2:ℝ))) := by
      refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
      · rw [he]; exact sum_nonneg fun d _ => w_nonneg n d
      · rw [he]
        have hh : p ∈ M.primeFactors := M.support_factorization ▸ hp
        exact (wLocal p n _ (Nat.prime_of_mem_primeFactors hh)).trans (by linarith [Real.add_one_le_exp (6/((p:ℝ)^(3/2:ℝ)))])
    _ ≤ universal := by
      rw [←Real.exp_sum,universal]
      apply Real.exp_le_exp.mpr
      simp_rw [div_eq_mul_inv,←mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤6)
      exact (Real.summable_nat_rpow_inv.mpr (by norm_num : (1:ℝ)<3/2)).sum_le_tsum _ (by intro _ _; positivity)

theorem signedDivisors (n M : ℕ) (hM : 0<M) :
    0 ≤ ∑ d ∈ M.divisors, z n d := by
  let A : ArithmeticFunction ℝ := z n * (ζ : ArithmeticFunction ℝ)
  have hA : IsMultiplicative A := (z_mult n).mul isMultiplicative_zeta.natCast
  have he (m : ℕ) : A m = ∑ d ∈ m.divisors,z n d := coe_mul_zeta_apply
  have hh := hA.multiplicative_factorization A hM.ne'
  rw [he] at hh
  rw [hh,Finsupp.prod]
  apply Finset.prod_nonneg
  intro p hp
  rw [he]
  exact zLocal p n _ (Nat.prime_of_mem_primeFactors (M.support_factorization ▸ hp))

theorem prefixDiv (J : ℕ) : Icc 1 J ⊆ J.factorial.divisors := by
  intro d hd
  obtain ⟨hd1, hdJ⟩ := mem_Icc.mp hd
  exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial hd1 hdJ,J.factorial_pos.ne'⟩

theorem uniformPrefix (n J : ℕ) : (∑ d ∈ Icc 1 J, w n d)≤universal :=
  (sum_le_sum_of_subset_of_nonneg (prefixDiv J) (fun d _ _ => w_nonneg n d)).trans
    (uniformDivisors n _ J.factorial_pos)

theorem tailTerm (n J d : ℕ) (hJ : 0<J) (hJd : J≤d) :
    |z n d| ≤ w n d / ((J:ℝ)^(1/4:ℝ)) := by
  have hd : 0<(d:ℝ) := by exact_mod_cast hJ.trans_le hJd
  have hJr : 0<(J:ℝ) := by exact_mod_cast hJ
  have he : (d:ℝ)^(3/4:ℝ)*(d:ℝ)^(1/4:ℝ)=d := by
    rw [←Real.rpow_add hd,show (3/4:ℝ)+1/4=1 by norm_num,Real.rpow_one]
  change |h n d / (d:ℝ)| ≤ |h n d| / _ / _
  rw [abs_div,abs_of_pos hd,div_div]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos (Real.rpow_pos_of_pos hd _) (Real.rpow_pos_of_pos hJr _))
  apply le_trans _ he.le
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hJd) (by norm_num)) (by positivity)

theorem uniformTail (n J : ℕ) (s : Finset ℕ) (hJ : 0<J) (hs : ∀ d ∈ s,J≤d) :
    (∑ d ∈ s, |z n d|) ≤ universal / (J:ℝ)^(1/4:ℝ) := by
  have hb : s⊆Icc 1 (s.sup id) := by
    intro d hd
    exact mem_Icc.mpr ⟨by have := hs d hd; omega, le_sup (f:=id) hd⟩
  calc
    _ ≤ ∑ d ∈ s, w n d / (J:ℝ)^(1/4:ℝ) := sum_le_sum fun d hd => tailTerm n J d hJ (hs d hd)
    _ = _ := (sum_div _ _ _).symm
    _ ≤ _ := div_le_div_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg hb (fun d _ _ => w_nonneg n d)).trans (uniformPrefix n _)) (by positivity)

theorem signedPrefix (n J : ℕ) (hJ : 0<J) :
    -(universal / (J:ℝ)^(1/4:ℝ)) ≤ ∑ d ∈ Icc 1 J, z n d := by
  have hu := uniformTail n J (J.factorial.divisors \ Icc 1 J) hJ (by
    intro d hd
    obtain ⟨hd,hd'⟩ := mem_sdiff.mp hd
    have hpos := Nat.pos_of_mem_divisors hd
    simp only [mem_Icc,not_and] at hd'
    omega)
  have hh := signedDivisors n J.factorial J.factorial_pos
  rw [←sum_sdiff (s₁:=Icc 1 J) (s₂:=J.factorial.divisors) (prefixDiv J)] at hh
  have ht := sum_le_sum (s:=J.factorial.divisors \ Icc 1 J) (fun d _ => le_abs_self (z n d))
  linarith

end
end BandTail

end

section

namespace BandTail
open Finset ArithmeticFunction
noncomputable section

def gSum (n X : ℕ) : ℝ := ∑ k ∈ Icc 1 X, g n k
def gAvg (n X : ℕ) : ℝ := gSum n X / X
def fSum (n X : ℕ) : ℝ := ∑ k ∈ Icc 1 X, F n k

theorem g_sum_bounds (n X : ℕ) : 0≤gSum n X ∧ gSum n X≤X := by
  constructor
  · apply sum_nonneg
    intro k hk
    simp [g]; split_ifs <;> norm_num
  · calc
      _ ≤ ∑ k ∈ Icc 1 X,(1:ℝ) := by
        apply sum_le_sum
        intro k hk
        simp [g]; split_ifs <;> norm_num
      _ = _ := by simp

theorem g_avg_bounds (n X : ℕ) : 0≤gAvg n X ∧ gAvg n X≤1 := by
  have hb := g_sum_bounds n X
  exact ⟨div_nonneg hb.1 (Nat.cast_nonneg _),div_le_one_of_le₀ hb.2 (Nat.cast_nonneg _)⟩

theorem fSum_convolution (n X : ℕ) :
    fSum n X = ∑ d ∈ Icc 1 X,h n d * gSum n (X/d) := by
  classical
  let S := Icc 1 X
  let f := fun v : ℕ × ℕ => h n v.1 * g n v.2
  have hf (q : ℕ) (hq : q ∈ S) :
      q.divisorsAntidiagonal = (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2=q) := by
    obtain ⟨hq0,hqQ⟩ := mem_Icc.mp hq
    ext ab
    constructor
    · intro hab
      have hm (a : ℕ) (ha : a ∈ q.divisors) : a ∈ S :=
        mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ha,(Nat.le_of_dvd hq0 (Nat.dvd_of_mem_divisors ha)).trans hqQ⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hm _ (Nat.fst_mem_divisors_of_mem_antidiagonal hab),
        hm _ (Nat.snd_mem_divisors_of_mem_antidiagonal hab)⟩,(Nat.mem_divisorsAntidiagonal.mp hab).1⟩
    · intro hh; exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hh).2,by omega⟩
  calc
    _ = ∑ q ∈ S,∑ v ∈ q.divisorsAntidiagonal,f v := by
      simp [fSum,S,convolution n,mul_comm (g n) (h n),ArithmeticFunction.mul_apply,f]
    _ = ∑ q ∈ S, ∑ v ∈ (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2=q), f v :=
      sum_congr rfl (fun q hq => by rw [hf q hq])
    _ = ∑ v ∈ (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2 ∈ S), f v :=
      sum_fiberwise_eq_sum_filter _ _ _ _
    _ = _ := by
      rw [sum_filter,sum_product]
      apply sum_congr rfl
      intro d hd
      have hd0 := (mem_Icc.mp hd).1
      have hkd : (S.filter fun k => d*k∈S)=Icc 1 (X/d) := by
        ext k
        simp only [S,mem_filter,mem_Icc]
        constructor
        · rintro ⟨⟨hk,_⟩,_,hdk⟩
          exact ⟨hk,(Nat.le_div_iff_mul_le hd0).mpr (by simpa [mul_comm] using hdk)⟩
        · rintro ⟨hk,hkx⟩
          exact ⟨⟨hk,hkx.trans (Nat.div_le_self _ _)⟩,Nat.mul_pos hd0 hk, by simpa [mul_comm] using (Nat.le_div_iff_mul_le hd0).mp hkx⟩
      simp only [f,gSum,mul_sum]
      rw [←sum_filter,hkd]

theorem prefix_split (f : ℕ→ℝ) {J X : ℕ} (hJX : J≤X) :
    (∑ d ∈ Icc 1 X,f d)=(∑ d ∈ Icc 1 J,f d)+(∑ d ∈ Ioc J X,f d) := by
  have he : Icc 1 X=Icc 1 J ∪ Ioc J X := by ext k; simp only [mem_union,mem_Icc,mem_Ioc]; omega
  rw [he,sum_union (by rw [Finset.disjoint_left]; intro k hk hj; have := (mem_Icc.mp hk).2; have := (mem_Ioc.mp hj).1; omega)]

def scaleFactor (X d : ℕ) : ℝ := (d:ℝ)*(X/d:ℕ)/X

theorem scale_bounds (X d : ℕ) (hX : 0<X) (hd : 0<d) :
    0≤ scaleFactor X d ∧ scaleFactor X d ≤ 1 ∧ 1-scaleFactor X d ≤ (d:ℝ)/X := by
  have hx : 0<(X:ℝ) := by exact_mod_cast hX
  have hx0 : (d:ℝ)*(X/d:ℕ) ≤ X := by exact_mod_cast Nat.mul_div_le X d
  have hx1 : (X:ℝ) < (d:ℝ)*((X/d:ℕ)+1:ℝ) := by exact_mod_cast Nat.lt_mul_div_succ X hd
  unfold scaleFactor
  refine ⟨by positivity,(div_le_iff₀ hx).mpr (by linarith),?_⟩
  rw [sub_div' hx.ne',div_le_div_iff_of_pos_right hx]
  linarith

theorem scaled_piece (n X d : ℕ) (hd : 0<d) :
    h n d * gSum n (X/d) / X = z n d * (scaleFactor X d * gAvg n (X/d)) := by
  have hdr : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  by_cases hy : X/d=0
  · simp [gSum,gAvg,scaleFactor,hy]
  · have hyr : ((X/d:ℕ):ℝ)≠0 := by exact_mod_cast hy
    simp only [z,coe_mk,scaleFactor,gAvg]
    field_simp

theorem piece_approx (n X d : ℕ) (hX : 0<X) (hd : 0<d) (t e : ℝ)
    (he : |gAvg n (X/d)-t|≤e) (hdX : (d:ℝ)/X≤e) :
    |h n d * gSum n (X/d) / X - z n d * t| ≤ |z n d| *(2*e) := by
  obtain ⟨_,hs,hs'⟩ := scale_bounds X d hX hd
  have hg := g_avg_bounds n (X/d)
  have hc : |scaleFactor X d * gAvg n (X/d)-gAvg n (X/d)| ≤ e := by
    rw [←sub_one_mul,abs_mul,abs_of_nonpos (sub_nonpos.mpr hs),abs_of_nonneg hg.1]
    calc
      _ ≤ -(scaleFactor X d-1)*1 := mul_le_mul_of_nonneg_left hg.2 (by linarith)
      _ ≤ e := by linarith
  rw [scaled_piece n X d hd,←mul_sub,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (abs_sub_le _ (gAvg n (X/d)) _).trans (by linarith)

theorem dyadic_approx (n X J : ℕ) (hX : 0<X) (hJ : 0<J) (hJX : J≤X) (t e : ℝ) (he : 0≤e)
    (hne : ∀ d ∈ Icc 1 J,|gAvg n (X/d)-t|≤e) (hJr : (J:ℝ)/X ≤ e) :
    |fSum n X / X - (∑ d ∈ Icc 1 J,z n d)*t| ≤
      universal*(2*e)+universal/(J:ℝ)^(1/4:ℝ) := by
  let a := fun d => h n d * gSum n (X/d) / X
  have hsmall : |∑ d ∈ Icc 1 J,(a d-z n d*t)|≤universal*(2*e) := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ d ∈ Icc 1 J, |z n d| *(2*e) := by
        refine sum_le_sum fun d hd => piece_approx n X d hX (mem_Icc.mp hd).1 t e (hne _ hd) ?_
        exact (div_le_div_of_nonneg_right (by exact_mod_cast (mem_Icc.mp hd).2) (Nat.cast_nonneg _)).trans hJr
      _ = _ := (sum_mul _ _ _).symm
      _ ≤ _ := by
        have hu := uniformTail n 1 (Icc 1 J) (by decide) (fun d hd => (mem_Icc.mp hd).1)
        norm_num at hu
        exact mul_le_mul_of_nonneg_right hu (by positivity)
  have hlarge : |∑ d ∈ Ioc J X,a d| ≤ universal/(J:ℝ)^(1/4:ℝ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (uniformTail n J (Ioc J X) hJ (fun d hd => (mem_Ioc.mp hd).1.le))
    apply sum_le_sum
    intro d hd
    have hd0 : 0<d := hJ.trans (mem_Ioc.mp hd).1
    obtain ⟨hs,hs',_⟩ := scale_bounds X d hX hd0
    have hg := g_avg_bounds n (X/d)
    dsimp only [a]; rw [scaled_piece n X d hd0,abs_mul,abs_of_nonneg (mul_nonneg hs hg.1)]
    exact mul_le_of_le_one_right (abs_nonneg _) (mul_le_one₀ hs' hg.1 hg.2)
  have htotal : fSum n X / X = (∑ d ∈ Icc 1 J,a d)+(∑ d ∈ Ioc J X,a d) := by
    rw [fSum_convolution,sum_div]
    exact prefix_split a hJX
  rw [htotal,sum_mul]
  rw [show (∑ d ∈ Icc 1 J,a d)+(∑ d ∈ Ioc J X,a d)-(∑ d ∈ Icc 1 J,z n d*t)=
      (∑ d ∈ Icc 1 J,(a d-z n d*t))+(∑ d ∈ Ioc J X,a d) by rw [sum_sub_distrib]; ring]
  exact (abs_add_le _ _).trans (add_le_add hsmall hlarge)

end
end BandTail

end

section

namespace GoldbachModelMean

open Finset Filter Topology

private def modProd (s : Finset Nat.Primes) : ℕ := ∏ p ∈ s, (p:ℕ)

private theorem modProd_pos (s : Finset Nat.Primes) : 0 < modProd s :=
  Finset.prod_pos (fun p _ => p.property.pos)

private theorem totientProd (s : Finset Nat.Primes) :
    ((modProd s).totient:ℝ)*(1+∑ p ∈ s, 1/(p:ℝ)) ≤ modProd s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [modProd]
  | @insert p s hps ih =>
    have hcop : (p:ℕ).Coprime (modProd s) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply (Nat.coprime_primes p.property q.property).mpr
      intro h
      exact hps ((Subtype.ext h : p=q) ▸ hq)
    have heq : modProd (insert p s) = (p:ℕ)*modProd s := Finset.prod_insert hps
    have hp : (1:ℕ)≤p.val := p.property.one_lt.le
    have hp' : (0:ℝ)<p := by exact_mod_cast p.property.pos
    have hsum : 0 ≤ ∑ q ∈ s, (1:ℝ)/(q:ℝ) := sum_nonneg fun q _ => by positivity
    rw [heq,Nat.totient_mul hcop,Nat.totient_prime p.property,Finset.sum_insert hps]
    push_cast [Nat.cast_sub hp]
    calc
      _ ≤ (p:ℝ)*(((modProd s).totient:ℝ)*(1+∑ q ∈ s, 1/(q:ℝ))) := by
        have : ((p:ℝ)-1)*(1+(1/(p:ℝ)+∑ q ∈ s, 1/(q:ℝ))) ≤ (p:ℝ)*(1+∑ q ∈ s, 1/(q:ℝ)) := by
          field_simp
          nlinarith [mul_nonneg hp'.le hsum]
        nlinarith only [mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (modProd s).totient (α:=ℝ))]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih hp'.le

theorem exists_thin_modulus (e : ℝ) (he : 0<e) :
    ∃ D : ℕ, 0<D ∧ (D.totient:ℝ)/(D:ℝ)<e := by
  classical
  have hs : ∃ s : Finset Nat.Primes, (1/e:ℝ) < ∑ p ∈ s, 1/(p:ℝ) := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun p => by positivity) h)
  obtain ⟨s,hs⟩ := hs
  refine ⟨modProd s,modProd_pos s,(div_lt_iff₀ (by exact_mod_cast modProd_pos s)).mpr ?_⟩
  have h := totientProd s
  have ht : (0:ℝ) < (modProd s).totient := by exact_mod_cast Nat.totient_pos.mpr (modProd_pos s)
  have h1 := (div_lt_iff₀ he).mp hs
  nlinarith only [mul_le_mul_of_nonneg_right h he.le,
    mul_lt_mul_of_pos_right h1 ht,mul_pos he ht]

def fewFactors (k X : ℕ) : Finset ℕ :=
  (range X).filter fun n => 0 < n ∧ n.primeFactorsList.length ≤ k

private theorem few_step (k X D : ℕ) (hD : 0<D) :
    (fewFactors (k+1) X).card ≤ D.totient*(X/D+1)+(D+1)*(fewFactors k X).card := by
  classical
  let R := (range X).filter fun n => D.Coprime n
  let cover := (range (D+1)).biUnion fun p => (fewFactors k X).image fun y => p*y
  have hsub : fewFactors (k+1) X ⊆ R ∪ cover := by
    intro x hx
    obtain ⟨hxX,hxp,hxk⟩ := mem_filter.mp hx
    by_cases hc : D.Coprime x
    · exact mem_union_left _ (mem_filter.mpr ⟨hxX,hc⟩)
    obtain ⟨p,hp,hpd,hpx⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    obtain ⟨y,rfl⟩ := hpx
    have hy : y ≠ 0 := by intro hz; simp [hz] at hxp
    have hlen := (Nat.perm_primeFactorsList_mul hp.ne_zero hy).length_eq
    simp [Nat.primeFactorsList_prime hp] at hlen
    have hyX : y < X := lt_of_le_of_lt (by simpa [Nat.mul_comm] using Nat.le_mul_of_pos_left y hp.pos) (mem_range.mp hxX)
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_range.mpr (by have := Nat.le_of_dvd hD hpd; omega),
      mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_range.mpr hyX,by omega,by omega⟩,rfl⟩⟩)
  have hR : R.card ≤ D.totient*(X/D+1) := by
    simpa only [R,zero_add,← range_eq_Ico] using Nat.Ico_filter_coprime_le 0 X hD.ne'
  have hc : cover.card ≤ (D+1)*(fewFactors k X).card := calc
    _ ≤ ∑ p ∈ range (D+1), ((fewFactors k X).image fun y => p*y).card := card_biUnion_le
    _ ≤ ∑ _ ∈ range (D+1), (fewFactors k X).card := by exact Finset.sum_le_sum (fun p _ => card_image_le)
    _ = _ := by simp
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hR hc))

theorem fewFactors_eventually (k : ℕ) (e : ℝ) (he : 0<e) :
    ∀ᶠ X : ℕ in atTop, ((fewFactors k X).card:ℝ) ≤ e*X := by
  induction k generalizing e with
  | zero =>
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (1/e)] with X hX
    have hsub : fewFactors 0 X ⊆ {1} := by
      intro x hx
      obtain ⟨_,hp,hl⟩ := mem_filter.mp hx
      have hn := (Nat.primeFactorsList_eq_nil x).mp (List.length_eq_zero_iff.mp (by omega))
      simp only [mem_singleton]
      omega
    have hc : (fewFactors 0 X).card ≤ 1 := by simpa using card_le_card hsub
    change 1/e ≤ (X:ℝ) at hX
    have hh := (div_le_iff₀ he).mp hX
    exact (by exact_mod_cast hc : ((fewFactors 0 X).card:ℝ) ≤ 1) |>.trans (by linarith)
  | succ k ih =>
    obtain ⟨D,hD,hphi⟩ := exists_thin_modulus (e/4) (by positivity)
    have hD' : (0:ℝ)<D := by exact_mod_cast hD
    filter_upwards [ih (e/(4*(D+1))) (by positivity),
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (4*(D.totient:ℝ)/e)] with X hprev hlarge
    change 4*(D.totient:ℝ)/e ≤ X at hlarge
    have hr := (div_le_iff₀ he).mp hlarge
    have hp := (div_lt_iff₀ hD').mp hphi
    have hquot : ((X/D:ℕ):ℝ) ≤ (X:ℝ)/D := by
      apply (le_div_iff₀ hD').mpr
      exact_mod_cast Nat.div_mul_le_self X D
    have h := few_step k X D hD
    have h' : ((fewFactors (k+1) X).card:ℝ) ≤ D.totient*(((X/D:ℕ):ℝ)+1)+((D:ℝ)+1)*(fewFactors k X).card := by exact_mod_cast h
    have hf : ((D:ℝ)+1)*((fewFactors k X).card:ℝ) ≤ (e/4)*X := by
      calc
        _ ≤ ((D:ℝ)+1)*(e/(4*(D+1))*X) := mul_le_mul_of_nonneg_left hprev (by positivity)
        _ = _ := by field_simp
    have hg : (D.totient:ℝ)*((X/D:ℕ):ℝ) ≤ (e/4)*X := calc
      _ ≤ (D.totient:ℝ)*((X:ℝ)/D) := mul_le_mul_of_nonneg_left hquot (by positivity)
      _ = ((D.totient:ℝ)/D)*X := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hphi.le (by positivity)
    nlinarith only [h',hf,hg,hr,mul_nonneg he.le (Nat.cast_nonneg X (α:=ℝ))]

end GoldbachModelMean

end

section

noncomputable section
namespace GoldbachModelMean.Brun
open Finset Filter

def product (s : Finset ℕ) := ∏ p ∈ s, p
def hits (P : Finset ℕ) (m : ℕ) := P.filter (fun p => p ∣ m)
def count (P : Finset ℕ) (X : ℕ) : ℝ := ∑ m ∈ Ioc 0 X, if (hits P m).card=0 then 1 else 0
def harmonic (P : Finset ℕ) : ℝ := ∑ p ∈ P, 1/(p:ℝ)
def divisCount (P : Finset ℕ) (j X : ℕ) : ℝ :=
  ∑ s ∈ P.powersetCard j, ((X / product s : ℕ):ℝ)
def trunc (P : Finset ℕ) (r X : ℕ) : ℝ :=
  ∑ j ∈ range (r+1), (-1:ℝ)^j*divisCount P j X

lemma prodPos (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) : 0<product s :=
  prod_pos (fun p h => (hp p h).pos)

lemma prodDvd (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) (m : ℕ) :
    product s ∣ m ↔ ∀ p ∈ s, p ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [product]
  | @insert p s hps ih =>
    have hp' := hp p (mem_insert_self _ _)
    have hs := fun q (hq : q∈s) => hp q (mem_insert_of_mem hq)
    have hc : p.Coprime (product s) := Nat.coprime_prod_right_iff.mpr (fun q hq =>
      (Nat.coprime_primes hp' (hs q hq)).mpr fun he => hps (he ▸ hq))
    rw [product,prod_insert hps,forall_mem_insert]
    change p*product s ∣ m ↔ _
    exact ⟨fun h => ⟨(dvd_mul_right p _).trans h,(ih hs).mp ((dvd_mul_left (product s) p).trans h)⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 ((ih hs).mpr h.2)⟩

lemma omegaProd (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) : (product s).primeFactorsList.length=s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [product]
  | @insert p s hps ih =>
    have hp' := hp p (mem_insert_self _ _)
    have hs := fun q (hq : q∈s) => hp q (mem_insert_of_mem hq)
    have he := (Nat.perm_primeFactorsList_mul hp'.ne_zero (prodPos s hs).ne').length_eq
    change (∏ q ∈ insert p s,q).primeFactorsList.length=_
    rw [prod_insert hps,card_insert_of_notMem hps]
    change (p*product s).primeFactorsList.length=_
    simpa [Nat.primeFactorsList_prime hp',ih hs,Nat.add_comm] using he

theorem divisAsChoose (P : Finset ℕ) (hp : ∀ p∈P, p.Prime) (j X : ℕ) :
    divisCount P j X = ∑ m ∈ Ioc 0 X, (((hits P m).card.choose j:ℕ):ℝ) := by
  classical
  have hs (m : ℕ) :
      (P.powersetCard j).filter (fun s => product s ∣ m) = (hits P m).powersetCard j := by
    ext s
    simp only [mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub,hj⟩,hd⟩
      exact ⟨fun q hq => mem_filter.mpr ⟨hsub hq,(prodDvd s (fun p h => hp p (hsub h)) m).mp hd q hq⟩,hj⟩
    · rintro ⟨hsub,hj⟩
      have hP (q) (hq:q∈s) := (mem_filter.mp (hsub hq)).1
      exact ⟨⟨fun q hq => hP q hq,hj⟩,(prodDvd s (fun p h => hp p (hP p h)) m).mpr
        (fun q hq => (mem_filter.mp (hsub hq)).2)⟩
  unfold divisCount
  simp_rw [←Nat.Ioc_filter_dvd_card_eq_div, ←Finset.sum_boole]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro m _
  rw [Finset.sum_boole,hs,card_powersetCard]

private theorem localTrunc (k r : ℕ) :
    |(if k=0 then (1:ℝ) else 0) - ∑ j ∈ range (r+1), (-1:ℝ)^j*(k.choose j:ℕ)| ≤ k.choose r := by
  cases k with
  | zero =>
    have hy : (∑ j ∈ range (r+1), (-1:ℝ)^j*(((0:ℕ).choose j):ℕ))=1 := by
      rw [sum_eq_single 0]
      · simp
      · intro j _ hj
        have hh : (0:ℕ).choose j=0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hh];simp
      · simp
    simp [hy]
  | succ k =>
    have hi := @Int.alternating_sum_range_choose_eq_choose k r
    have hr : (∑ j ∈ range (r+1), (-1:ℝ)^j*(((k+1).choose j):ℕ))=(-1:ℝ)^r*(k.choose r:ℕ) := by exact_mod_cast hi
    rw [if_neg (by omega),zero_sub,abs_neg,hr,abs_mul,abs_pow]
    simpa using (show ((k.choose r:ℕ):ℝ) ≤ ((k+1).choose r:ℕ) by exact_mod_cast Nat.choose_le_succ k r)

theorem truncateError (P : Finset ℕ) (hp : ∀ p∈P, p.Prime) (r X : ℕ) :
    |count P X-trunc P r X| ≤ divisCount P r X := by
  unfold count trunc
  simp_rw [divisAsChoose P hp,Finset.mul_sum]
  rw [Finset.sum_comm (s:=range (r+1)),←sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun m _ => localTrunc (hits P m).card r))

theorem reciprocalLayer (P : Finset ℕ) (hp : ∀ p∈P, p.Prime) (r : ℕ) :
    (∑ s ∈ P.powersetCard r, 1/(product s:ℝ)) ≤ Real.exp (2*harmonic P)/(2:ℝ)^r := by
  apply (le_div_iff₀ (by positivity)).mpr
  rw [Finset.sum_mul]
  calc
    _ = ∑ s ∈ P.powersetCard r, ∏ p ∈ s, (2/(p:ℝ)) := by
      apply sum_congr rfl
      intro s hs
      rw [prod_div_distrib,prod_const,(mem_powersetCard.mp hs).2]
      simp [product,div_eq_mul_inv,mul_comm]
    _ ≤ ∑ s ∈ P.powerset, ∏ p ∈ s, (2/(p:ℝ)) :=
      sum_le_sum_of_subset_of_nonneg (fun s hs => mem_powerset.mpr (mem_powersetCard.mp hs).1)
        (fun s _ _ => prod_nonneg (fun _ _ => by positivity))
    _ = ∏ p ∈ P, (1+2/(p:ℝ)) := (prod_one_add ..).symm
    _ ≤ ∏ p ∈ P, Real.exp (2/(p:ℝ)) := by
      apply Finset.prod_le_prod₀ (fun p _ => by positivity)
      intro p hp
      simpa [add_comm] using (Real.add_one_le_exp (2/(p:ℝ)))
    _ = _ := by rw [←Real.exp_sum]; congr 1;unfold harmonic;rw [mul_sum];apply sum_congr rfl;intros;ring

theorem errorEnvelope (P : Finset ℕ) (hp : ∀ p∈P, p.Prime) (r X : ℕ) :
    |count P X-trunc P r X| ≤ (X:ℝ)*Real.exp (2*harmonic P)/(2:ℝ)^r := by
  apply (truncateError P hp r X).trans
  calc
    divisCount P r X ≤ (X:ℝ)*(∑ s ∈ P.powersetCard r, 1/(product s:ℝ)) := by
      unfold divisCount
      rw [mul_sum]
      apply sum_le_sum
      intro s _
      simpa only [mul_one_div] using (Nat.cast_div_le (m:=X) (n:=product s) : ((X/product s:ℕ):ℝ)≤X/(product s:ℝ))
    _ ≤ (X:ℝ)*(Real.exp (2*harmonic P)/(2:ℝ)^r) :=
      mul_le_mul_of_nonneg_left (reciprocalLayer P hp r) (Nat.cast_nonneg _)
    _ = _ := by ring
end GoldbachModelMean.Brun

end

section

noncomputable section
namespace GoldbachModelMean.Brun
open Finset Filter

private lemma floorIneq (m d : ℕ) (hd : 0<d) :
    (m:ℝ)/d-1 ≤ ((m/d:ℕ):ℝ) ∧ ((m/d:ℕ):ℝ) ≤ m/(d:ℝ) := by
  refine ⟨?_,Nat.cast_div_le⟩
  have h : (m:ℝ) < d * (((m/d:ℕ):ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ m hd
  have hh : (m:ℝ)/d < ((m/d:ℕ):ℝ)+1 := (div_lt_iff₀ (by exact_mod_cast hd)).mpr (by linarith)
  linarith

private lemma floorDiff (X Y d : ℕ) (hd : 0<d) (hY : 0<Y) :
    |((X/d:ℕ):ℝ)-(X:ℝ)/Y*((Y/d:ℕ):ℝ)| ≤ 1+(X:ℝ)/Y := by
  have hY' : (0:ℝ)<Y := by exact_mod_cast hY
  have hpos : 0≤(X:ℝ)/Y := by positivity
  obtain ⟨a,b⟩ := floorIneq X d hd
  obtain ⟨c,e⟩ := floorIneq Y d hd
  have h : (X:ℝ)/Y*(Y/(d:ℝ))=X/(d:ℝ) := by field_simp
  have h1 := mul_le_mul_of_nonneg_left c hpos
  have h2 := mul_le_mul_of_nonneg_left e hpos
  rw [h] at h2
  rw [mul_sub,h,mul_one] at h1
  rw [abs_le]
  constructor <;> linarith

private lemma layerCard (P : Finset ℕ) (hp : ∀ p∈P,p.Prime) (r j X : ℕ) (hj : j≤r) :
    ((P.powersetCard j).filter (fun s => product s ≤ X)).card ≤
      (GoldbachModelMean.fewFactors r (X+1)).card := by
  apply Finset.card_le_card_of_injOn product
  · intro s hs
    obtain ⟨hP,hX⟩ := mem_filter.mp hs
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hP
    have hPrime (q) (hq:q∈s) := hp q (hsub hq)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),prodPos s hPrime,(omegaProd s hPrime).trans_le (hcard.trans_le hj)⟩
  · intro s hs t ht e
    have h1 := (mem_powersetCard.mp (mem_filter.mp hs).1).1
    have h2 := (mem_powersetCard.mp (mem_filter.mp ht).1).1
    have hs' : (product s).primeFactors=s := Nat.primeFactors_prod (fun q hq => hp q (h1 hq))
    have ht' : (product t).primeFactors=t := Nat.primeFactors_prod (fun q hq => hp q (h2 hq))
    rw [←hs',e,ht']

private lemma layerDiff (P : Finset ℕ) (hp : ∀ p∈P,p.Prime) (r j X Y : ℕ)
    (hj : j≤r) (hY : 0<Y) (hYX : Y≤X) :
    |divisCount P j X-(X:ℝ)/Y*divisCount P j Y| ≤
      ((GoldbachModelMean.fewFactors r (X+1)).card:ℝ)*(1+(X:ℝ)/Y) := by
  classical
  unfold divisCount
  rw [mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ s ∈ P.powersetCard j, if product s≤X then 1+(X:ℝ)/Y else 0 := by
      apply sum_le_sum
      intro s hs
      split_ifs with h
      · exact floorDiff X Y (product s) (prodPos s (fun q hq => hp q ((mem_powersetCard.mp hs).1 hq))) hY
      · have hx : X<product s := by omega
        simp [Nat.div_eq_of_lt hx,Nat.div_eq_of_lt (hYX.trans_lt hx)]
    _ = (((P.powersetCard j).filter (fun s => product s ≤ X)).card:ℝ)*(1+(X:ℝ)/Y) := by
      rw [←sum_filter];simp;ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast layerCard P hp r j X hj) (by positivity)

theorem truncDiff (P : Finset ℕ) (hp : ∀ p∈P,p.Prime) (r X Y : ℕ)
    (hY : 0<Y) (hYX : Y≤X) :
    |trunc P r X-(X:ℝ)/Y*trunc P r Y| ≤
      ((r:ℝ)+1)*((GoldbachModelMean.fewFactors r (X+1)).card:ℝ)*(1+(X:ℝ)/Y) := by
  unfold trunc
  rw [mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j ∈ range (r+1), ((GoldbachModelMean.fewFactors r (X+1)).card:ℝ)*(1+(X:ℝ)/Y) := by
      apply sum_le_sum
      intro j hj
      have hh := layerDiff P hp r j X Y (by have := mem_range.mp hj;omega) hY hYX
      rw [show (X:ℝ)/Y*((-1:ℝ)^j*divisCount P j Y)=(-1:ℝ)^j*((X:ℝ)/Y*divisCount P j Y) by ring,
        ←mul_sub,abs_mul,abs_pow]
      simpa using hh
    _ = _ := by simp [mul_assoc]

end GoldbachModelMean.Brun

end

section

noncomputable section
namespace GoldbachModelMean.Brun
open Finset Filter

theorem uniform_lowH (H C e : ℝ) (hC : 1≤C) (he : 0<e) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, 0<Y → Y≤X → (X:ℝ)≤C*Y →
    ∀ P : Finset ℕ, (∀ p∈P,p.Prime) → harmonic P≤H →
    |count P X/X - count P Y/Y| ≤ e := by
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (4*Real.exp (2*H)/e) (show (1:ℝ)<2 by norm_num)
  let A : ℝ := ((r:ℝ)+1)*(1+C)
  have hA : 0<A := by dsimp [A];positivity
  have heps : 0<e/(4*A) := by positivity
  obtain ⟨x₀,hx⟩ := eventually_atTop.mp (GoldbachModelMean.fewFactors_eventually r (e/(4*A)) heps)
  filter_upwards [eventually_ge_atTop x₀,eventually_ge_atTop 1] with X hX hX1
  intro Y hY hYX hscale P hp hH
  have hY' : (0:ℝ)<Y := by exact_mod_cast hY
  have hX' : (0:ℝ)<X := by exact_mod_cast hX1
  have hx1 : (1:ℝ)≤X := by exact_mod_cast hX1
  have hRatio : (X:ℝ)/Y≤C := (div_le_iff₀ hY').mpr hscale
  have hR : 0≤(X:ℝ)/Y := by positivity
  have hExp := Real.exp_le_exp.mpr (show 2*harmonic P≤2*H by linarith)
  have hcoeff : Real.exp (2*harmonic P)/(2:ℝ)^r ≤ e/4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have := (div_lt_iff₀ he).mp hr
    nlinarith
  have err (W : ℕ) : |count P W-trunc P r W| ≤ (W:ℝ)*(e/4) := by
    refine (errorEnvelope P hp r W).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg _)
  have hf := hx (X+1) (by omega)
  push_cast at hf
  have hL : ((r:ℝ)+1)*((GoldbachModelMean.fewFactors r (X+1)).card:ℝ)*(1+(X:ℝ)/Y) ≤ (X:ℝ)*(e/2) := by
    calc
      _ ≤ ((r:ℝ)+1)*((GoldbachModelMean.fewFactors r (X+1)).card:ℝ)*(1+C) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = A*((GoldbachModelMean.fewFactors r (X+1)).card:ℝ) := by dsimp [A];ring
      _ ≤ A*(e/(4*A)*((X:ℝ)+1)) := mul_le_mul_of_nonneg_left hf hA.le
      _ = e/4*((X:ℝ)+1) := by field_simp
      _ ≤ _ := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr hx1)]
  have ht := (truncDiff P hp r X Y hY hYX).trans hL
  have hE : |(X:ℝ)/Y*trunc P r Y-(X:ℝ)/Y*count P Y| ≤ (X:ℝ)*(e/4) := by
    rw [←mul_sub,abs_mul,abs_of_nonneg hR,abs_sub_comm]
    calc
      _ ≤ ((X:ℝ)/Y)*(Y*(e/4)) := mul_le_mul_of_nonneg_left (err _) hR
      _ = _ := by field_simp
  have hT := abs_sub_le (count P X) (trunc P r X) ((X:ℝ)/Y*count P Y)
  have hU := abs_sub_le (trunc P r X) ((X:ℝ)/Y*trunc P r Y) ((X:ℝ)/Y*count P Y)
  have hab : |count P X-(X:ℝ)/Y*count P Y|≤e*X := by linarith [err X]
  rw [show count P X/(X:ℝ)-count P Y/Y=(count P X-(X:ℝ)/Y*count P Y)/X by field_simp,
    abs_div,abs_of_pos hX']
  exact (div_le_iff₀ hX').mpr hab

end GoldbachModelMean.Brun

end

section

noncomputable section
namespace BandTail
open Finset Filter GoldbachModelMean.Brun

def exceptionalPrimes (n X : ℕ) : Finset ℕ := (Icc 1 X).filter (fun p => p.Prime ∧ ¬p∣n)
def meanG (n X : ℕ) : ℝ := (∑ k ∈ Icc 1 X,g n k)/X

theorem count_eq_g (n X T : ℕ) (hT : T≤X) :
    count (exceptionalPrimes n X) T = ∑ k ∈ Icc 1 T,g n k := by
  unfold count
  have hset : Ioc 0 T=Icc 1 T := by ext k;simp;omega
  rw [hset]
  apply sum_congr rfl
  intro k hk
  obtain ⟨hk1,hkT⟩ := mem_Icc.mp hk
  have h0 : k≠0 := by omega
  have he : (hits (exceptionalPrimes n X) k).card=0 ↔ smooth n k := by
    rw [Finset.card_eq_zero]
    constructor
    · intro h p hp
      by_contra hn
      obtain ⟨hp',hpk,_⟩ := Nat.mem_primeFactors.mp hp
      have hpX := (Nat.le_of_dvd (by omega : 0<k) hpk).trans (hkT.trans hT)
      have hmem : p ∈ hits (exceptionalPrimes n X) k := mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.one_lt.le,hpX⟩,hp',hn⟩,hpk⟩
      simp [h] at hmem
    · intro hs
      apply eq_empty_iff_forall_notMem.mpr
      intro p hpm
      obtain ⟨hP,hpk⟩ := mem_filter.mp hpm
      obtain ⟨_,hp,hn⟩ := mem_filter.mp hP
      exact hn (hs p (Nat.mem_primeFactors.mpr ⟨hp,hpk,h0⟩))
  simp [g,h0,he]

theorem meanG_nonneg (n X : ℕ) : 0≤ meanG n X := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro k _
  simp only [g,ArithmeticFunction.coe_mk];split_ifs <;> norm_num

theorem meanG_le_one (n X : ℕ) : meanG n X≤1 := by
  rcases eq_or_ne X 0 with rfl|hx
  · simp [meanG]
  · apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hx)).mpr
    calc
      _ ≤ ∑ k ∈ Icc 1 X, (1:ℝ) := by
        apply sum_le_sum
        intro k _
        simp only [g,ArithmeticFunction.coe_mk];split_ifs <;> norm_num
      _ = _ := by simp

end BandTail

end

section

namespace BandTail
open Finset
noncomputable section

def frequency (P : Finset ℕ) : ℝ := ∑ p ∈ P, (p:ℝ)⁻¹
def hit (p k : ℕ) : ℝ := if p ∣ k then 1 else 0
def hitCount (P : Finset ℕ) (k : ℕ) : ℝ := ∑ p ∈ P, hit p k

theorem hit_sum (p X : ℕ) : (∑ k ∈ Icc 1 X, hit p k) = (X/p : ℕ) := by
  have he : Icc 1 X=Ioc 0 X := by ext k; simp only [mem_Icc,mem_Ioc]; omega
  unfold hit
  rw [he,Finset.sum_boole,Nat.Ioc_filter_dvd_card_eq_div]

theorem firstMoment (P : Finset ℕ) (X : ℕ) (hP : ∀ p ∈ P, 0<p) :
    (X:ℝ)*frequency P-P.card ≤ ∑ k ∈ Icc 1 X,hitCount P k := by
  simp only [hitCount,Finset.sum_comm (s:=Icc 1 X) (t:=P),hit_sum]
  calc
    _ = ∑ p ∈ P, ((X:ℝ)*(p:ℝ)⁻¹-1) := by simp [frequency,mul_sum,sum_sub_distrib]
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      have hpr : 0<(p:ℝ) := by exact_mod_cast hP p hp
      have hc : (X:ℝ) < (p:ℝ)*((X/p:ℕ)+1:ℝ) := by exact_mod_cast Nat.lt_mul_div_succ X (hP p hp)
      have hh : (X:ℝ)/(p:ℝ) ≤ ((X/p:ℕ):ℝ)+1 := (div_le_iff₀ hpr).mpr (by linarith)
      linarith [show (X:ℝ)*(p:ℝ)⁻¹ = X/p by rw [div_eq_mul_inv]]

theorem hitPair (X p r : ℕ) (hp : p.Prime) (hr : r.Prime) :
    (∑ k ∈ Icc 1 X,hit p k * hit r k) ≤
      (X:ℝ)*((p:ℝ)⁻¹*(r:ℝ)⁻¹) + (if p=r then (X:ℝ)*(p:ℝ)⁻¹ else 0) := by
  by_cases he : p=r
  · subst r
    have hh (k : ℕ) : hit p k*hit p k=hit p k := by by_cases hk : p∣k <;> simp [hit,hk]
    simp only [hh,hit_sum,ite_true]
    exact (Nat.cast_div_le (α:=ℝ)).trans (by rw [div_eq_mul_inv]; exact le_add_of_nonneg_left (by positivity))
  · have hh (k : ℕ) : hit p k*hit r k=hit (p*r) k := by
      have hc := (Nat.coprime_primes hp hr).mpr he
      have eqv : p*r∣k ↔ p∣k ∧ r∣k := ⟨fun hk => ⟨(dvd_mul_right p r).trans hk,(dvd_mul_left r p).trans hk⟩,fun hk => hc.mul_dvd_of_dvd_of_dvd hk.1 hk.2⟩
      by_cases ha : p∣k <;> by_cases hb : r∣k <;> simp [hit,eqv,ha,hb]
    simp only [hh,hit_sum,if_neg he,add_zero]
    exact (Nat.cast_div_le (α:=ℝ)).trans_eq (by simp [div_eq_mul_inv,mul_comm])

theorem secondMoment (P : Finset ℕ) (X : ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∑ k ∈ Icc 1 X,(hitCount P k)^2) ≤ (X:ℝ)*(frequency P)^2+X*frequency P := by
  have hswap (f : ℕ → ℕ → ℕ → ℝ) :
      (∑ k ∈ Icc 1 X,∑ p ∈ P,∑ r ∈ P,f k p r)=∑ p ∈ P,∑ r ∈ P,∑ k ∈ Icc 1 X,f k p r := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp only [hitCount,sq,sum_mul_sum,hswap]
  calc
    _ ≤ ∑ p ∈ P,∑ r ∈ P, ((X:ℝ)*((p:ℝ)⁻¹*(r:ℝ)⁻¹)+(if p=r then (X:ℝ)*(p:ℝ)⁻¹ else 0)) :=
      sum_le_sum fun p hp => sum_le_sum fun r hr => hitPair X p r (hP p hp) (hP r hr)
    _ = _ := by
      simp only [sum_add_distrib,←mul_sum,sum_ite_eq]
      unfold frequency
      congr 1
      · rw [←Finset.sum_mul]
      · rw [mul_sum]
        exact sum_congr rfl fun p hp => by simp [hp]

theorem highH (n X : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ ¬p∣n) :
    frequency P * (∑ k ∈ Icc 1 X, g n k) ≤ (X:ℝ) + 2*P.card := by
  let H := frequency P
  have hH : 0≤H := sum_nonneg fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p)
  rcases hH.eq_or_lt with hz | hpos
  · change H*_ ≤ _
    rw [←hz,zero_mul]; positivity
  have h1 := firstMoment P X (fun p hp => (hP p hp).1.pos)
  have h2 := secondMoment P X (fun p hp => (hP p hp).1)
  have hdom : (∑ k ∈ Icc 1 X, g n k * H^2) ≤ ∑ k ∈ Icc 1 X, (hitCount P k-H)^2 := by
    apply sum_le_sum
    intro k hk
    have hk0 : k≠0 := by have := (mem_Icc.mp hk).1; omega
    by_cases hsm : smooth n k
    · have h0 : hitCount P k=0 := by
        apply sum_eq_zero
        intro p hp
        have hn := (hP p hp).2
        have hpk : ¬p∣k := fun hpk => hn (hsm p (Nat.mem_primeFactors.mpr ⟨(hP p hp).1,hpk,hk0⟩))
        simp [hit,hpk]
      simp [g,hk0,hsm,h0]
    · simp [g,hk0,hsm,sq_nonneg]
  have he (k : ℕ) : (hitCount P k-H)^2=(hitCount P k)^2 - hitCount P k*(2*H)+ H^2 := by ring
  simp only [he,sum_add_distrib,sum_sub_distrib,←sum_mul,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at hdom
  change (X:ℝ)*H-_≤_ at h1
  change _≤(X:ℝ)*H^2+X*H at h2
  have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (by norm_num : (0:ℝ)≤2) hpos.le)
  apply le_of_mul_le_mul_right (a:=H) _ hpos
  nlinarith only [hdom,h3,h2]
end
end BandTail

end

section

noncomputable section
namespace BandTail
open Finset Filter GoldbachModelMean.Brun

theorem mean_slow (C e : ℝ) (hC : 1≤C) (he : 0<e) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, 0<Y → Y≤X → (X:ℝ)≤C*Y →
    ∀ n, |meanG n X-meanG n Y|≤e := by
  let H : ℝ := (1+2*C)/e
  have hHpos : 0<H := by dsimp [H];positivity
  filter_upwards [uniform_lowH H C e hC he] with X hlow
  intro Y hY hYX hscale n
  let P := exceptionalPrimes n X
  have hprime (p) (hp : p∈P) : p.Prime ∧ ¬p∣n := (mem_filter.mp hp).2
  have hh : harmonic P=frequency P := by simp [GoldbachModelMean.Brun.harmonic,frequency,one_div]
  by_cases hc : harmonic P≤H
  · have hh := hlow Y hY hYX hscale P (fun p h => (hprime p h).1) hc
    rwa [count_eq_g n X X le_rfl,count_eq_g n X Y hYX] at hh
  · have hPH := lt_of_not_ge hc
    rw [hh] at hPH
    have hPcard : P.card≤X := (card_filter_le ..).trans_eq (by simp)
    have hX' : (0:ℝ)<X := by exact_mod_cast hY.trans_le hYX
    have hyp : (0:ℝ)<Y := by exact_mod_cast hY
    have hscaleX : (X:ℝ)≤C*X := by simpa using (mul_le_mul_of_nonneg_right hC hX'.le)
    have hb (T : ℕ) (ht : (0:ℝ)<T) (hscaleT : (X:ℝ)≤C*T) : meanG n T≤e := by
      have hcard' : (P.card:ℝ) ≤ C*T := (show (P.card:ℝ)≤X by exact_mod_cast hPcard).trans hscaleT
      have hbound := highH n T P hprime
      have hp : 0≤∑ k ∈ Icc 1 T,g n k := by
        have hh := meanG_nonneg n T
        unfold meanG at hh
        simpa [ht.ne'] using mul_nonneg hh ht.le
      have hlo := mul_le_mul_of_nonneg_right hPH.le hp
      have hHS : H*(∑ k ∈ Icc 1 T,g n k) ≤ (1+2*C)*T := by linarith
      have hid : (1+2*C)*T=H*(e*T) := by dsimp [H];field_simp
      rw [hid] at hHS
      exact (div_le_iff₀ ht).mpr ((mul_le_mul_iff_right₀ hHpos).mp hHS)
    have hx := hb X hX' hscaleX
    have hy := hb Y hyp hscale
    rw [abs_le]
    constructor <;> linarith [meanG_nonneg n X, meanG_nonneg n Y]

end BandTail

end

section

namespace BandTail
open Finset Filter
noncomputable section

theorem uniform_prefix_floor (R : ℕ) (hR : 1 ≤ R) (δ : ℝ) (hδ : 0<δ) :
    ∃ A₀ : ℕ, ∀ A ≥ A₀, ∀ n i : ℕ, A ≤ i → i ≤ R*A →
      -(δ*(A:ℝ))  ≤  ∑ q ∈ Finset.Ioc A i,F n q := by
  have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hu : 0<universal := Real.exp_pos _
  let τ : ℝ := δ/(8*((R:ℝ)+1))
  have hτ : 0<τ := by dsimp [τ]; positivity
  let e : ℝ := τ/(universal+1)
  have he : 0<e := by dsimp [e]; positivity
  have heu : universal*e  ≤  τ := by
    have heq : e*(universal+1)=τ := by dsimp [e]; field_simp
    nlinarith
  obtain ⟨N,hN⟩ := exists_nat_ge (universal/τ)
  let J := (N+1)^4
  have hJ : 0<J := by dsimp [J]; positivity
  have hj : (J:ℝ)^(1/4:ℝ)=(N:ℝ)+1 := by
    dsimp [J]; push_cast
    rw [←Real.rpow_natCast_mul (by positivity),show (↑(4:ℕ):ℝ)*(1/4)=1 by norm_num,Real.rpow_one]
  have ht : universal/(J:ℝ)^(1/4:ℝ)  ≤  τ := by
    rw [hj]
    apply (div_le_iff₀ (by positivity)).mpr
    have := (div_le_iff₀ hτ).mp hN
    nlinarith
  let C : ℝ := 2*(R:ℝ)*J
  have hjr : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have hC : 1 ≤ C := by dsimp [C]; nlinarith [mul_le_mul hr hjr (by norm_num) (by positivity)]
  obtain ⟨M,hM⟩ := eventually_atTop.mp (mean_slow C e hC he)
  obtain ⟨L,hL⟩ := exists_nat_ge ((J:ℝ)/e)
  refine ⟨max J (max M L),?_⟩
  intro A hA n i hAi hiA
  have hJA : J ≤ A := by omega
  have hA0 : 0<A := hJ.trans_le hJA
  have hAr : (0:ℝ)<A := by exact_mod_cast hA0
  have hi0 : 0 < i := hA0.trans_le hAi
  have hir : (0:ℝ) < i := by exact_mod_cast hi0
  have hscale : (i:ℝ) ≤ R*(A:ℝ) := by exact_mod_cast hiA
  let t := gAvg n i
  let Z := ∑ d ∈ Icc 1 J,z n d
  have ht01 : 0 ≤ t ∧ t ≤ 1 := g_avg_bounds n i
  have hz : -τ ≤ Z := by have hz' := signedPrefix n J hJ; dsimp [Z]; linarith
  have hlin (X : ℕ) (hAX : A ≤ X) (hXi : X ≤ i) :
      |fSum n X-(X:ℝ)*(Z*t)|  ≤  X*(3*τ) := by
    have hX : 0<X := hA0.trans_le hAX
    have hxr : (0:ℝ)<X := by exact_mod_cast hX
    have hjx : (J:ℝ)/X ≤ e := by
      apply (div_le_iff₀ hxr).mpr
      have hLX : (L:ℝ) ≤ X := by exact_mod_cast (show L ≤ X by omega)
      have := (div_le_iff₀ he).mp (hL.trans hLX)
      linarith
    have hnear (d : ℕ) (hd : d∈Icc 1 J) : |gAvg n (X/d)-t| ≤ e := by
      obtain ⟨hd0,hdJ⟩ := mem_Icc.mp hd
      have hdX : d ≤ X := by omega
      have hy : 0<X/d := Nat.div_pos hdX hd0
      have hii : i ≤ R*X := hiA.trans (Nat.mul_le_mul_left R hAX)
      have hratio : X ≤ (2*J)*(X/d) := by
        calc
          X  ≤  d*(X/d+1) := (Nat.lt_mul_div_succ X hd0).le
          _  ≤  J*(2*(X/d)) := Nat.mul_le_mul hdJ (by omega)
          _ = _ := by ring
      have hcxy : (i:ℝ) ≤ C*(X/d:ℕ) := by
        dsimp [C]
        exact_mod_cast (show i ≤ 2*R*J*(X/d) from hii.trans (by calc
          R*X  ≤  R*((2*J)*(X/d)) := Nat.mul_le_mul_left R hratio
          _ = _ := by ring))
      rw [abs_sub_comm]
      exact hM i (by omega) (X/d) hy ((Nat.div_le_self X d).trans hXi) hcxy n
    have h := dyadic_approx n X J hX hJ (by omega) t e he.le hnear hjx
    have ha : |fSum n X / X - Z*t| ≤ 3*τ := h.trans (by linarith)
    have eqv : fSum n X-(X:ℝ)*(Z*t)=(X:ℝ)*(fSum n X/X-Z*t) := by field_simp
    rw [eqv,abs_mul,abs_of_pos hxr]
    exact mul_le_mul_of_nonneg_left ha hxr.le
  have ha := abs_le.mp (hlin A le_rfl hAi)
  have hb := abs_le.mp (hlin i hAi le_rfl)
  have htZ : -τ  ≤  Z*t := by
    calc
      -τ  ≤  -τ*t := by nlinarith [mul_nonneg hτ.le (sub_nonneg.mpr ht01.2)]
      _  ≤  _ := mul_le_mul_of_nonneg_right hz ht01.1
  have hia : (A:ℝ) ≤ i := by exact_mod_cast hAi
  have hdiff := mul_le_mul_of_nonneg_left htZ (sub_nonneg.mpr hia)
  have heqτ : (8*((R:ℝ)+1))*τ=δ := by dsimp [τ]; field_simp
  have htot : (i:ℝ)*τ  ≤  R*A*τ := mul_le_mul_of_nonneg_right hscale hτ.le
  have hgood : -(δ*(A:ℝ)) ≤ fSum n i-fSum n A := by
    have δeq : δ*(A:ℝ)=(8*((R:ℝ)+1))*τ*A := by rw [heqτ]
    nlinarith only [ha.1,ha.2,hb.1,hb.2,hdiff,htot,δeq,
      mul_nonneg (Nat.cast_nonneg R) (mul_nonneg hAr.le hτ.le),mul_nonneg hAr.le hτ.le]
  have hsplit := prefix_split (fun q => F n q) hAi
  change fSum n i=fSum n A+_ at hsplit
  linarith

end
end BandTail

end

end
end
end
end
end

end GoldbachGRHBandBase

section GoldbachGRHRamanujanMobius

open scoped BigOperators

namespace GoldbachExplicitModeledMajor

/-- The reduced-residue exponential sum at numerator one is the Möbius value. -/
theorem ram_one_eq_moebius (q : ℕ) :
    ram q 1 = (ArithmeticFunction.moebius q : ℂ) := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => simp [ram]
  | prime_pow p j hp =>
    cases j with
    | zero => simp [ram_one]
    | succ k =>
      have hd (a : ℕ) : ¬ p ^ (a + 1) ∣ 1 := by
        intro ha
        exact (Nat.one_lt_pow (Nat.succ_ne_zero a) hp.one_lt).ne' (Nat.dvd_one.mp ha)
      rw [ram_primePower p k 1 hp,
        ArithmeticFunction.moebius_apply_prime_pow hp (Nat.succ_ne_zero k), ite_eq_right (hd k)]
      cases k with
      | zero => norm_num
      | succ k => simp [hd k]
  | coprime q r hq hr hqr iq ir =>
    rw [ram_mul (by omega) (by omega) hqr, iq, ir,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hqr, Int.cast_mul]

end GoldbachExplicitModeledMajor



section GoldbachGRHSignedModel

open Filter
open scoped Topology BigOperators ComplexConjugate

namespace GoldbachGRHSignedModel

open Finset

theorem weighted_suffix_lower (f : ℕ → ℝ) (ε : ℝ) (hε : 0 ≤ ε) :
    ∀ (m A : ℕ) (w : ℕ → ℝ), Monotone w → (∀ q ≥ A, 0 ≤ w q) →
      (∀ k, A ≤ k → k ≤ A+m → -ε ≤ ∑ q ∈ Ioc k (A+m), f q) →
      -(ε * w (A+m)) ≤ ∑ q ∈ Ioc A (A+m), f q * w q := by
  intro m
  induction m with
  | zero =>
    intro A w _ hw _
    simpa using neg_nonpos.mpr (mul_nonneg hε (hw A le_rfl))
  | succ m ih =>
    intro A w hw hw₀ hfloor
    let B := A + (m+1)
    let v : ℕ → ℝ := fun q => w q-w (A+1)
    have hB : A+1+m=B := by dsimp [B]; omega
    have hv : Monotone v := by
      intro i j hij
      exact sub_le_sub_right (hw hij) _
    have hv₀ (q : ℕ) (hq : A+1 ≤ q) : 0 ≤ v q := sub_nonneg.mpr (hw hq)
    have hsub : -(ε * v B) ≤ ∑ q ∈ Ioc (A+1) B, f q * v q := by
      rw [← hB]
      apply ih (A+1) v hv hv₀
      intro k hk hkB
      simpa only [hB] using hfloor k (by omega) (show k ≤ B from hB ▸ hkB)
    have hs : Ioc A B = insert (A+1) (Ioc (A+1) B) := by
      ext k
      have hAB : A+1 ≤ B := by dsimp [B]; omega
      simp only [mem_Ioc, mem_insert]
      omega
    have hnin : A+1 ∉ Ioc (A+1) B := by simp
    have hsum :
        (∑ q ∈ Ioc A B, f q * w q) =
          w (A+1) * (∑ q ∈ Ioc A B, f q) +
            ∑ q ∈ Ioc (A+1) B, f q * v q := by
      rw [hs]
      simp only [sum_insert hnin, v, mul_sub, sum_sub_distrib, ← sum_mul]
      ring
    have hf := hfloor A le_rfl (by omega)
    have hfirst : -(ε * w (A+1)) ≤ w (A+1) * (∑ q ∈ Ioc A B, f q) := by
      simpa [B, mul_comm] using mul_le_mul_of_nonneg_left hf (hw₀ (A+1) (by omega))
    change -(ε * w B) ≤ ∑ q ∈ Ioc A B, f q * w q
    rw [hsum]
    dsimp [v] at hsub
    calc
      _ = -(ε*w (A+1)) + -(ε*(w B-w (A+1))) := by ring
      _ ≤ _ := add_le_add hfirst hsub

theorem weighted_suffix_lower_of_le_one (f w : ℕ → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    {A B : ℕ} (hAB : A ≤ B) (hw : Monotone w) (hw₀ : ∀ q ≥ A, 0 ≤ w q) (hwend : w B ≤ 1)
    (hfloor : ∀ k, A ≤ k → k ≤ B → -ε ≤ ∑ q ∈ Ioc k B, f q) :
    -ε ≤ ∑ q ∈ Ioc A B, f q * w q := by
  have hlen : A+(B-A)=B := Nat.add_sub_of_le hAB
  have hh := weighted_suffix_lower f ε hε (B-A) A w hw hw₀
  rw [hlen] at hh
  exact (by nlinarith [mul_le_mul_of_nonneg_left hwend hε] : -ε ≤ -(ε * w B)).trans (hh hfloor)

end GoldbachGRHSignedModel

namespace GoldbachGRHSignedModel

open Finset Filter ArithmeticFunction
open scoped Topology ArithmeticFunction.zeta

private theorem inverse_squares_ge_two_le (X : ℕ) :
    (∑ j ∈ Icc 2 X, ((j : ℝ)^2)⁻¹) ≤ 3/4 := by
  by_cases hX : 2 ≤ X
  · rw [← sum_Ioc_add_eq_sum_Icc hX]
    have hh := sum_Ioc_inv_sq_le_sub (α := ℝ) (by decide : (2 : ℕ) ≠ 0) hX
    norm_num at hh ⊢
    linarith [show 0 ≤ ((X : ℝ))⁻¹ by positivity]
  · norm_num [Icc_eq_empty_of_lt (lt_of_not_ge hX)]

private theorem product_one_sub_ge {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - (∑ i ∈ s, f i) ≤ ∏ i ∈ s, (1-f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have haF := hf a (mem_insert_self _ _)
    have hs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 := fun i hi => hf i (mem_insert_of_mem hi)
    rw [sum_insert ha, prod_insert ha]
    have hsum : 0 ≤ ∑ i ∈ s, f i := sum_nonneg fun i hi => (hs i hi).1
    have hh := mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr haF.2)
    nlinarith only [hh, mul_nonneg haF.1 hsum]

private noncomputable def correctionLoss (n p : ℕ) : ℝ :=
  if p ∣ n then 0 else (((p : ℝ)-1)^2)⁻¹

private theorem odd_prime_ge_three {n p : ℕ} (hn : Even n) (hp : p.Prime)
    (hpn : ¬ p ∣ n) : 3 ≤ p := by
  have hp2 := hp.two_le
  by_contra! hh
  have hp₂ : p = 2 := by omega
  apply hpn
  rw [hp₂]
  obtain ⟨k, hk⟩ := hn
  exact ⟨k, by omega⟩

private theorem correctionLoss_bounds {n p : ℕ} (hn : Even n) (hp : p.Prime) :
    0 ≤ correctionLoss n p ∧ correctionLoss n p ≤ 1 := by
  unfold correctionLoss
  by_cases hpN : p ∣ n
  · simp [hpN]
  · have h3 : (3 : ℝ) ≤ p := by exact_mod_cast odd_prime_ge_three hn hp hpN
    rw [ite_eq_right hpN]
    exact ⟨by positivity, inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ((p:ℝ)-2)])⟩

private theorem local_correction_floor (n p k : ℕ) (hp : p.Prime) :
    1 - correctionLoss n p ≤ ∑ d ∈ (p^k).divisors, BandTail.z n d := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  rw [Nat.sum_divisors_prime_pow hp,
    BandTail.localReduce (fun j => BandTail.z n (p^j))
      (fun j => by simp [BandTail.z,BandTail.h_cube n p j hp])]
  simp only [pow_zero,pow_one,(BandTail.z_mult n).map_one]
  simp only [correctionLoss,BandTail.z,ArithmeticFunction.coe_mk,
    BandTail.h_prime n p hp,BandTail.h_square n p hp,Nat.cast_pow]
  by_cases hpn : p ∣ n
  · simp only [hpn, ite_true, sub_zero]
    have hpos : 0 ≤ (1 / ((p : ℝ)-1)) / (p : ℝ) := by positivity
    have hcancel : (1 / ((p : ℝ)-1)) / (p : ℝ) +
        (-(p : ℝ) / ((p : ℝ)-1)) / (p : ℝ)^2 = 0 := by
      field_simp; ring
    split_ifs <;> first | omega | linarith only [hpos,hcancel]
  · simp only [hpn, ite_false, zero_div, ite_self, add_zero]
    have hneg : (-(p : ℝ) / ((p : ℝ)-1)^2) / (p : ℝ) = -(((p : ℝ)-1)^2)⁻¹ := by
      field_simp
    rw [hneg]
    split_ifs <;> linarith [show 0 ≤ (((p : ℝ)-1)^2)⁻¹ by positivity]

theorem signed_divisors_quarter (n M : ℕ) (hn : Even n) (hM : 0 < M) :
    (1/4 : ℝ) ≤ ∑ d ∈ M.divisors, BandTail.z n d := by
  classical
  let s := M.factorization.support
  let P := s.filter (fun p => ¬ p ∣ n)
  have hprime (p : ℕ) (hp : p ∈ s) : p.Prime :=
    Nat.prime_of_mem_primeFactors (M.support_factorization ▸
      (show p ∈ M.factorization.support from hp))
  have hle (p : ℕ) (hp : p ∈ s) : p ≤ M :=
    Nat.le_of_dvd hM (Nat.dvd_of_mem_primeFactors (M.support_factorization ▸
      (show p ∈ M.factorization.support from hp)))
  have hM' (p : ℕ) (hp : p ∈ P) : 3 ≤ p :=
    odd_prime_ge_three hn (hprime p (mem_filter.mp hp).1) (mem_filter.mp hp).2
  have hinj : Set.InjOn (fun p : ℕ => p-1) (↑P : Set ℕ) := by
    intro p hp q hq he
    have h1 := hM' p hp
    have h2 := hM' q hq
    change p - 1 = q - 1 at he
    omega
  have himage : P.image (fun p => p-1) ⊆ Icc 2 M := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
    have h1 := hM' p hp
    have h2 := hle p (mem_filter.mp hp).1
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hsum : (∑ p ∈ s, correctionLoss n p) ≤ 3/4 := by
    calc
      _ = ∑ p ∈ P, (((p : ℝ)-1)^2)⁻¹ := by
        rw [sum_filter]
        apply sum_congr rfl
        intro p hp
        by_cases hpN : p ∣ n <;> simp [correctionLoss,hpN]
      _ = ∑ p ∈ P, ((((p-1 : ℕ) : ℝ)^2))⁻¹ := by
        apply sum_congr rfl
        intro p hp
        rw [Nat.cast_sub (by have := hM' p hp; omega)]
        norm_cast
      _ = ∑ j ∈ P.image (fun p : ℕ => p-1), ((j : ℝ)^2)⁻¹ := by rw [sum_image hinj]
      _ ≤ ∑ j ∈ Icc 2 M, ((j : ℝ)^2)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg himage (fun _ _ _ => by positivity)
      _ ≤ _ := inverse_squares_ge_two_le M
  let A : ArithmeticFunction ℝ := BandTail.z n * (ζ : ArithmeticFunction ℝ)
  have hA : IsMultiplicative A := (BandTail.z_mult n).mul isMultiplicative_zeta.natCast
  have he (m : ℕ) : A m = ∑ d ∈ m.divisors,BandTail.z n d := coe_mul_zeta_apply
  have hprod := hA.multiplicative_factorization A hM.ne'
  rw [he] at hprod
  rw [hprod,Finsupp.prod]
  change _ ≤ ∏ p ∈ s, A (p^M.factorization p)
  calc
    _ ≤ 1 - ∑ p ∈ s, correctionLoss n p := by linarith
    _ ≤ ∏ p ∈ s, (1 - correctionLoss n p) :=
      product_one_sub_ge s _ (fun p hp => correctionLoss_bounds hn (hprime p hp))
    _ ≤ _ := by
      apply prod_le_prod₀
      · exact fun p hp => sub_nonneg.mpr (correctionLoss_bounds hn (hprime p hp)).2
      · intro p hp
        rw [he]
        exact local_correction_floor n p _ (hprime p hp)

theorem correction_prefix_eighth :
    ∀ᶠ J : ℕ in atTop, 0 < J ∧ ∀ n : ℕ, Even n →
      (1/8 : ℝ) ≤ ∑ d ∈ Icc 1 J, BandTail.z n d := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), ht.eventually_ge_atTop (8 * BandTail.universal)]
    with J hJ hlarge
  refine ⟨hJ, ?_⟩
  intro n hn
  have hJ' : 0 < J := hJ
  have hu := BandTail.uniformTail n J (J.factorial.divisors \ Icc 1 J) hJ' (by
    intro d hd
    obtain ⟨hd, hd'⟩ := mem_sdiff.mp hd
    have hpos := Nat.pos_of_mem_divisors hd
    simp only [mem_Icc, not_and] at hd'
    omega)
  have hh := signed_divisors_quarter n J.factorial hn J.factorial_pos
  rw [← sum_sdiff (s₁ := Icc 1 J) (s₂ := J.factorial.divisors) (BandTail.prefixDiv J)] at hh
  have ht := sum_le_sum (s := J.factorial.divisors \ Icc 1 J) (fun d _ => le_abs_self (BandTail.z n d))
  have hsmall : BandTail.universal / (J : ℝ)^(1/4 : ℝ) ≤ 1/8 := by
    apply (div_le_iff₀ (by positivity)).mpr
    change 8 * BandTail.universal ≤ (J : ℝ)^(1/4 : ℝ) at hlarge
    linarith
  linarith

end GoldbachGRHSignedModel

namespace GoldbachGRHSignedModel

open Finset Filter ArithmeticFunction
open scoped Topology

noncomputable def harmonicG (n X : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 X, BandTail.g n k / (k : ℝ)

noncomputable def harmonicF (n X : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 X, BandTail.F n q / (q : ℝ)

theorem g_unit_interval (n k : ℕ) : 0 ≤ BandTail.g n k ∧ BandTail.g n k ≤ 1 := by
  simp [BandTail.g]
  split_ifs <;> norm_num

private theorem harmonicG_sub (n : ℕ) {A B : ℕ} (hAB : A ≤ B) :
    harmonicG n B - harmonicG n A =
      ∑ k ∈ Ioc A B, BandTail.g n k / (k : ℝ) := by
  have h := BandTail.prefix_split (fun k => BandTail.g n k / (k : ℝ)) hAB
  unfold harmonicG
  linarith

theorem harmonicG_mono (n : ℕ) : Monotone (harmonicG n) := by
  intro A B hAB
  have h := harmonicG_sub n hAB
  have hn : 0 ≤ ∑ k ∈ Ioc A B, BandTail.g n k / (k : ℝ) :=
    sum_nonneg fun k _ => div_nonneg (g_unit_interval n k).1 (Nat.cast_nonneg _)
  linarith

theorem g_boundary_le_mean (n X d : ℕ) (hX : 0 < X) (hd : 0 < d) :
    harmonicG n X - harmonicG n (X/d) ≤ (d : ℝ) * BandTail.gAvg n X := by
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  have hsub : Ioc (X/d) X ⊆ Icc 1 X := by
    intro k hk
    exact mem_Icc.mpr ⟨Nat.succ_le_of_lt ((Nat.zero_le (X/d)).trans_lt (mem_Ioc.mp hk).1), (mem_Ioc.mp hk).2⟩
  rw [harmonicG_sub n (Nat.div_le_self X d)]
  calc
    _ ≤ ∑ k ∈ Ioc (X/d) X, BandTail.g n k * ((d : ℝ)/X) := by
      apply sum_le_sum
      intro k hk
      have hkR : (0 : ℝ) < k := by exact_mod_cast Nat.zero_lt_of_lt (mem_Ioc.mp hk).1
      have hxk := (Nat.div_lt_iff_lt_mul hd).mp (mem_Ioc.mp hk).1
      have hxkR : (X : ℝ) ≤ k * d := by exact_mod_cast hxk.le
      have hcoeff : (1 : ℝ)/(k : ℝ) ≤ (d : ℝ)/X :=
        (div_le_div_iff₀ hkR hXR).mpr (by nlinarith)
      simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left hcoeff (g_unit_interval n k).1
    _ ≤ ∑ k ∈ Icc 1 X, BandTail.g n k * ((d : ℝ)/X) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => mul_nonneg (g_unit_interval n k).1 (by positivity))
    _ = _ := by
      rw [← sum_mul]
      unfold BandTail.gAvg BandTail.gSum
      ring

theorem g_boundary_le_log (n X d : ℕ) (hd : 0 < d) :
    harmonicG n X - harmonicG n (X/d) ≤ 1 + Real.log d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  by_cases hX : X = 0
  · simp [hX, harmonicG]
    positivity
  have hXR : (0 : ℝ) < X := by exact_mod_cast Nat.pos_of_ne_zero hX
  have hfloor := Nat.div_le_self X d
  have hQ : (0 : ℝ) < ((X / d : ℕ) : ℝ) + 1 := by positivity
  have hdiv : (X : ℝ) / (((X / d : ℕ) : ℝ) + 1) ≤ d := by
    apply (div_le_iff₀ hQ).mpr
    exact_mod_cast (Nat.lt_mul_div_succ X hd).le
  have hlogs : Real.log (X : ℝ) - Real.log (((X / d : ℕ) : ℝ) + 1) ≤ Real.log d := by
    rw [← Real.log_div hXR.ne' hQ.ne']
    exact Real.log_le_log (div_pos hXR hQ) hdiv
  have hH := harmonic_le_one_add_log X
  have hL := log_add_one_le_harmonic (X/d)
  have hsum : (∑ k ∈ Ioc (X/d) X, (k : ℝ)⁻¹) =
      (harmonic X:ℝ) - (harmonic (X/d):ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    have hp := BandTail.prefix_split (fun k : ℕ => (k : ℝ)⁻¹) hfloor
    linarith
  rw [harmonicG_sub n hfloor]
  calc
    _ ≤ ∑ k ∈ Ioc (X/d) X, (k : ℝ)⁻¹ := by
      apply sum_le_sum
      intro k _
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (Nat.cast_nonneg k)) (g_unit_interval n k).2
    _ = _ := hsum
    _ ≤ _ := by
      rw [Nat.cast_add, Nat.cast_one] at hL
      linarith

theorem harmonic_doubling_lower (n A : ℕ) (hA : 0 < A) (t η : ℝ)
    (hlo : |BandTail.gAvg n A - t| ≤ η)
    (hhi : |BandTail.gAvg n (2*A) - t| ≤ η) :
    t/2 - (3/2)*η ≤ harmonicG n (2*A) - harmonicG n A := by
  have hAB : A ≤ 2*A := by omega
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  have hBA := BandTail.prefix_split (BandTail.g n) hAB
  change BandTail.gSum n (2*A) = BandTail.gSum n A + _ at hBA
  have hweak : BandTail.gAvg n (2*A) - BandTail.gAvg n A / 2 ≤
      harmonicG n (2*A) - harmonicG n A := by
    rw [harmonicG_sub n hAB]
    calc
      _ = (∑ j ∈ Ioc A (2*A), BandTail.g n j) / ((2*A : ℕ) : ℝ) := by
        unfold BandTail.gAvg
        rw [← sub_eq_of_eq_add hBA]
        push_cast
        field_simp; ring
      _ ≤ _ := by
        rw [sum_div]
        apply sum_le_sum
        intro k hk
        apply div_le_div_of_nonneg_left (g_unit_interval n k).1
        · exact_mod_cast hA.trans (mem_Ioc.mp hk).1
        · exact_mod_cast (mem_Ioc.mp hk).2
  linarith [(abs_le.mp hlo).2, (abs_le.mp hhi).1]

theorem harmonic_dyadic_lower (n : ℕ) (t η : ℝ) :
    ∀ (L A : ℕ), 0 < A →
      (∀ j ≤ L, |BandTail.gAvg n (2^j*A) - t| ≤ η) →
      (L : ℝ) * (t/2 - (3/2)*η) ≤ harmonicG n (2^L*A) - harmonicG n A := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
    intro A hA hnear
    have hm := ih A hA (fun j hj => hnear j (by omega))
    have ht : 0 < 2^L*A := Nat.mul_pos (pow_pos (by decide) _) hA
    have hh := harmonic_doubling_lower n (2^L*A) ht t η (hnear L (by omega)) (by
      simpa only [pow_succ', mul_assoc] using hnear (L+1) le_rfl)
    push_cast
    rw [pow_succ', mul_assoc]
    linarith

end GoldbachGRHSignedModel

namespace GoldbachGRHSignedModel

open Finset Filter ArithmeticFunction
open scoped Topology

private theorem sum_divisors_reindex (X : ℕ) (f : ℕ × ℕ → ℝ) :
    (∑ q ∈ Icc 1 X, ∑ v ∈ q.divisorsAntidiagonal, f v) =
      ∑ d ∈ Icc 1 X, ∑ k ∈ Icc 1 (X/d), f (d,k) := by
  classical
  let S := Icc 1 X
  have hf (q : ℕ) (hq : q ∈ S) :
      q.divisorsAntidiagonal = (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2=q) := by
    obtain ⟨hq0,hqQ⟩ := mem_Icc.mp hq
    ext ab
    constructor
    · intro hab
      have hm (a : ℕ) (ha : a ∈ q.divisors) : a ∈ S :=
        mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ha,(Nat.le_of_dvd hq0 (Nat.dvd_of_mem_divisors ha)).trans hqQ⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hm _ (Nat.fst_mem_divisors_of_mem_antidiagonal hab),
        hm _ (Nat.snd_mem_divisors_of_mem_antidiagonal hab)⟩,(Nat.mem_divisorsAntidiagonal.mp hab).1⟩
    · intro hh; exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hh).2,by omega⟩
  calc
    _ = ∑ q ∈ S, ∑ v ∈ (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2=q), f v :=
      sum_congr rfl (fun q hq => by rw [hf q hq])
    _ = ∑ v ∈ (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2 ∈ S), f v :=
      sum_fiberwise_eq_sum_filter _ _ _ _
    _ = _ := by
      rw [sum_filter,sum_product]
      apply sum_congr rfl
      intro d hd
      have hd0 := (mem_Icc.mp hd).1
      have hkd : (S.filter fun k => d*k∈S)=Icc 1 (X/d) := by
        ext k
        simp only [S,mem_filter,mem_Icc]
        constructor
        · rintro ⟨⟨hk,_⟩,_,hdk⟩
          exact ⟨hk,(Nat.le_div_iff_mul_le hd0).mpr (by simpa [mul_comm] using hdk)⟩
        · rintro ⟨hk,hkx⟩
          exact ⟨⟨hk,hkx.trans (Nat.div_le_self _ _)⟩,Nat.mul_pos hd0 hk,by simpa [mul_comm] using (Nat.le_div_iff_mul_le hd0).mp hkx⟩
      rw [←sum_filter,hkd]

theorem harmonicF_convolution (n X : ℕ) :
    harmonicF n X = ∑ d ∈ Icc 1 X, BandTail.z n d * harmonicG n (X/d) := by
  let f := fun v : ℕ × ℕ => BandTail.z n v.1 * (BandTail.g n v.2 / (v.2 : ℝ))
  calc
    _ = ∑ q ∈ Icc 1 X, ∑ v ∈ q.divisorsAntidiagonal, f v := by
      apply sum_congr rfl
      intro q _
      rw [BandTail.convolution n,mul_comm (BandTail.g n) (BandTail.h n),ArithmeticFunction.mul_apply,sum_div]
      apply sum_congr rfl
      intro v hv
      change BandTail.h n v.1*BandTail.g n v.2/(q:ℝ) =
        (BandTail.h n v.1/(v.1:ℝ))*(BandTail.g n v.2/(v.2:ℝ))
      rw [←(Nat.mem_divisorsAntidiagonal.mp hv).1, Nat.cast_mul,div_eq_mul_inv,mul_inv]
      simp only [div_eq_mul_inv]
      ring
    _ = ∑ d ∈ Icc 1 X, ∑ k ∈ Icc 1 (X/d), f (d,k) := sum_divisors_reindex X f
    _ = _ := by simp [f,harmonicG,mul_sum]

theorem absolute_prefix_le (n X : ℕ) :
    (∑ q ∈ Icc 1 X, |BandTail.F n q|) ≤ BandTail.universal * (X:ℝ) := by
  classical
  let f : ℕ × ℕ → ℝ := fun v => |BandTail.h n v.1|
  calc
    _ ≤ ∑ q ∈ Icc 1 X, ∑ v ∈ q.divisorsAntidiagonal, f v := by
      apply sum_le_sum
      intro q _
      rw [BandTail.convolution n,mul_comm (BandTail.g n) (BandTail.h n),ArithmeticFunction.mul_apply]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply sum_le_sum
      intro v _
      rw [abs_mul,abs_of_nonneg (g_unit_interval n v.2).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (g_unit_interval n v.2).2
    _ = ∑ d ∈ Icc 1 X, ∑ k ∈ Icc 1 (X/d), f (d,k) := sum_divisors_reindex X f
    _ ≤ ∑ d ∈ Icc 1 X, |BandTail.z n d| * (X:ℝ) := by
      apply sum_le_sum
      intro d hd
      have hd0 := (mem_Icc.mp hd).1
      have hdR : (0:ℝ)<d := by exact_mod_cast hd0
      have hdiv : ((X/d:ℕ):ℝ) ≤ (X:ℝ)/(d:ℝ) := by
        apply (le_div_iff₀ hdR).2
        exact_mod_cast Nat.div_mul_le_self X d
      calc
        _ = ((X/d:ℕ):ℝ)*|BandTail.h n d| := by
          simp [f,Nat.card_Icc,nsmul_eq_mul]
        _ ≤ ((X:ℝ)/(d:ℝ))*|BandTail.h n d| := mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)
        _ = _ := by
          rw [BandTail.z,ArithmeticFunction.coe_mk,abs_div,abs_of_pos hdR]
          ring
    _ = (∑ d ∈ Icc 1 X, |BandTail.z n d|) * (X:ℝ) := (sum_mul ..).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa using BandTail.uniformTail n 1 (Icc 1 X) (by decide) (fun d hd => (mem_Icc.mp hd).1)

theorem harmonic_convolution_interval (n K X : ℕ) (hKX : K ≤ X) :
    (∑ q ∈ Ioc K X, BandTail.F n q / (q:ℝ)) =
      ∑ d ∈ Icc 1 X, BandTail.z n d * (harmonicG n (X/d)-harmonicG n (K/d)) := by
  have hsub := BandTail.prefix_split (fun q => BandTail.F n q / (q:ℝ)) hKX
  have hsub' : (∑ q ∈ Ioc K X, BandTail.F n q / (q:ℝ)) = harmonicF n X-harmonicF n K := by
    unfold harmonicF
    linarith
  have hK :
      ∑ d ∈ Icc 1 K, BandTail.z n d * harmonicG n (K/d) =
        ∑ d ∈ Icc 1 X, BandTail.z n d * harmonicG n (K/d) := by
    apply sum_subset (Icc_subset_Icc_right hKX)
    intro d hd hnot
    have hdK : K<d := by
      simp only [mem_Icc,not_and] at hnot
      have hd' := mem_Icc.mp hd
      omega
    simp [Nat.div_eq_of_lt hdK,harmonicG]
  rw [hsub',harmonicF_convolution n X,harmonicF_convolution n K,hK,←sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  ring

theorem uniform_log_tail (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, 0 < J ∧ ∀ n : ℕ, ∀ s : Finset ℕ, (∀ d ∈ s, J ≤ d) →
      (∑ d ∈ s, |BandTail.z n d| *(1+Real.log d)) ≤ ε := by
  have hC : 0 < BandTail.universal := Real.exp_pos _
  let τ := ε/(2*BandTail.universal)
  have hτ : 0<τ := by dsimp [τ]; positivity
  have hc := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hm := ((isLittleO_log_rpow_rpow_atTop (1:ℝ) (by norm_num : (0:ℝ)<1/4)).comp_tendsto hc).bound hτ
  have hlog := (Real.tendsto_log_atTop.comp hc).eventually_ge_atTop (1:ℝ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hm.and hlog)
  filter_upwards [eventually_ge_atTop (max N 1)] with J hJ
  have hJ' : 0<J := lt_of_lt_of_le (by decide : 0<1) ((le_max_right N 1).trans hJ)
  refine ⟨hJ',?_⟩
  intro n s hs
  have hbound (d : ℕ) (hd : d ∈ s) : |BandTail.z n d| *(1+Real.log d) ≤
      (ε/BandTail.universal)*BandTail.w n d := by
    have hdJ := hs d hd
    have hd0 := hJ'.trans_le hdJ
    have hz : (0:ℝ)<(d:ℝ)^(1/4:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hd0) _
    obtain ⟨ha,hb⟩ := hN d ((le_max_left N 1).trans (hJ.trans hdJ))
    change ‖(Real.log (d:ℝ))^(1:ℝ)‖ ≤ τ*‖(d:ℝ)^(1/4:ℝ)‖ at ha
    change 1 ≤ Real.log (d:ℝ) at hb
    rw [Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤Real.log (d:ℝ)),
      Real.norm_eq_abs,abs_of_pos hz] at ha
    have hh : 1+Real.log (d:ℝ) ≤ (ε/BandTail.universal)*(d:ℝ)^(1/4:ℝ) := by
      have hτ' : 2*τ=ε/BandTail.universal := by dsimp [τ]; ring
      rw [←hτ',mul_assoc]
      linarith
    calc
      _ ≤ (BandTail.w n d/(d:ℝ)^(1/4:ℝ))*(1+Real.log d) :=
        mul_le_mul_of_nonneg_right (BandTail.tailTerm n d d hd0 le_rfl) (by linarith)
      _ ≤ (BandTail.w n d/(d:ℝ)^(1/4:ℝ))*((ε/BandTail.universal)*(d:ℝ)^(1/4:ℝ)) :=
        mul_le_mul_of_nonneg_left hh (div_nonneg (BandTail.w_nonneg n d) hz.le)
      _ = _ := by field_simp
  have hu : ∑ d ∈ s, BandTail.w n d ≤ BandTail.universal := by
    apply le_trans _ (BandTail.uniformPrefix n (s.sup id))
    apply sum_le_sum_of_subset_of_nonneg
    · intro d hd
      exact mem_Icc.mpr ⟨hJ'.trans_le (hs d hd),le_sup (f:=id) hd⟩
    · intro d _ _
      exact BandTail.w_nonneg n d
  calc
    _ ≤ ∑ d ∈ s, (ε/BandTail.universal)*BandTail.w n d := sum_le_sum hbound
    _ = (ε/BandTail.universal)*(∑ d ∈ s,BandTail.w n d) := (mul_sum ..).symm
    _ ≤ (ε/BandTail.universal)*BandTail.universal := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by field_simp

end GoldbachGRHSignedModel

namespace GoldbachGRHSignedModel

open Finset Filter
open scoped Topology

private theorem harmonic_diff_boundary (n K X d : ℕ) :
    harmonicG n (X/d) - harmonicG n (K/d) -
      (harmonicG n X - harmonicG n K) =
      (harmonicG n K - harmonicG n (K/d)) -
      (harmonicG n X - harmonicG n (X/d)) := by ring

private theorem harmonic_diff_abs (n K X d : ℕ) :
    |harmonicG n (X/d) - harmonicG n (K/d) -
      (harmonicG n X - harmonicG n K)| ≤
      (harmonicG n K - harmonicG n (K/d)) +
      (harmonicG n X - harmonicG n (X/d)) := by
  rw [harmonic_diff_boundary]
  have hK := sub_nonneg.mpr (harmonicG_mono n (Nat.div_le_self K d))
  have hX := sub_nonneg.mpr (harmonicG_mono n (Nat.div_le_self X d))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem gAvg_nonneg (n X : ℕ) : 0 ≤ BandTail.gAvg n X := by
  unfold BandTail.gAvg BandTail.gSum
  exact div_nonneg (sum_nonneg fun k _ => (g_unit_interval n k).1) (by positivity)

theorem harmonic_convolution_lower (n K X J : ℕ) (hK : 0 < K) (hKX : K ≤ X)
    (hJX : J ≤ X) (e : ℝ)
    (hZ : (1/8 : ℝ) ≤ ∑ d ∈ Icc 1 X, BandTail.z n d)
    (hlog : (∑ d ∈ Ioc J X, |BandTail.z n d| * (1 + Real.log d)) ≤ e) :
    (1/8 : ℝ) * (harmonicG n X - harmonicG n K) -
      (J : ℝ) * BandTail.universal * (BandTail.gAvg n K + BandTail.gAvg n X) - 2*e ≤
      ∑ q ∈ Ioc K X, BandTail.F n q / (q:ℝ) := by
  let A := harmonicG n X - harmonicG n K
  let D (d : ℕ) := harmonicG n (X/d) - harmonicG n (K/d) - A
  let t := BandTail.gAvg n K + BandTail.gAvg n X
  have ht := add_nonneg (gAvg_nonneg n K) (gAvg_nonneg n X)
  have hpos := sub_nonneg.mpr (harmonicG_mono n hKX)
  have hlow (d : ℕ) : -(abs (BandTail.z n d) * abs (D d)) ≤ BandTail.z n d * D d := by
    rw [← abs_mul]
    exact neg_abs_le _
  have hsmall : -((J : ℝ) * BandTail.universal * t) ≤ ∑ d ∈ Icc 1 J, BandTail.z n d * D d := by
    have habs (d : ℕ) (hd : d ∈ Icc 1 J) : |D d| ≤ (J : ℝ) * t := by
      have hd0 := (mem_Icc.mp hd).1
      calc
        _ ≤ _ := harmonic_diff_abs n K X d
        _ ≤ (d : ℝ) * t := by
          dsimp [t]
          rw [mul_add]
          exact add_le_add (g_boundary_le_mean n K d hK hd0)
            (g_boundary_le_mean n X d (hK.trans_le hKX) hd0)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Icc.mp hd).2) ht
    have hU : (∑ d ∈ Icc 1 J, |BandTail.z n d|) ≤ BandTail.universal := by
      simpa using BandTail.uniformTail n 1 (Icc 1 J) (by decide) (fun d hd => (mem_Icc.mp hd).1)
    calc
      _ = -(BandTail.universal * ((J : ℝ) * t)) := by ring
      _ ≤ -((∑ d ∈ Icc 1 J, |BandTail.z n d|) * ((J : ℝ) * t)) :=
        neg_le_neg (mul_le_mul_of_nonneg_right hU (mul_nonneg (Nat.cast_nonneg J) ht))
      _ = ∑ d ∈ Icc 1 J, -(|BandTail.z n d| * ((J : ℝ) * t)) := by rw [sum_neg_distrib, sum_mul]
      _ ≤ _ := sum_le_sum fun d hd =>
        (neg_le_neg (mul_le_mul_of_nonneg_left (habs d hd) (abs_nonneg _))).trans (hlow d)
  have hlarge : -(2*e) ≤ ∑ d ∈ Ioc J X, BandTail.z n d * D d := by
    have habs (d : ℕ) (hd : d ∈ Ioc J X) : |D d| ≤ 2 * (1 + Real.log d) := by
      have hd0 := (Nat.zero_le J).trans_lt (mem_Ioc.mp hd).1
      calc
        _ ≤ _ := harmonic_diff_abs n K X d
        _ ≤ (1 + Real.log d) + (1 + Real.log d) := by
          exact add_le_add (g_boundary_le_log n K d hd0) (g_boundary_le_log n X d hd0)
        _ = _ := by ring
    calc
      _ ≤ -(2*(∑ d ∈ Ioc J X, |BandTail.z n d| * (1 + Real.log d))) :=
        neg_le_neg (mul_le_mul_of_nonneg_left hlog (by norm_num))
      _ = ∑ d ∈ Ioc J X, -(|BandTail.z n d| * (2 * (1 + Real.log d))) := by
        rw [sum_neg_distrib, mul_sum]
        congr 1
        apply sum_congr rfl
        intro d _
        ring
      _ ≤ _ := sum_le_sum fun d hd =>
        (neg_le_neg (mul_le_mul_of_nonneg_left (habs d hd) (abs_nonneg _))).trans (hlow d)
  have hsplit := BandTail.prefix_split (fun d => BandTail.z n d * D d) hJX
  rw [harmonic_convolution_interval n K X hKX]
  have hrewrite : (∑ d ∈ Icc 1 X, BandTail.z n d *
      (harmonicG n (X/d) - harmonicG n (K/d))) =
      (∑ d ∈ Icc 1 X, BandTail.z n d) * A + ∑ d ∈ Icc 1 X, BandTail.z n d * D d := by
    rw [sum_mul, ←sum_add_distrib]
    apply sum_congr rfl
    intro d _
    dsimp [D]
    ring
  rw [hrewrite, hsplit]
  change (1/8 : ℝ) * A - (J : ℝ)*BandTail.universal*t - 2*e ≤ _
  linarith [mul_le_mul_of_nonneg_right hZ hpos]

end GoldbachGRHSignedModel

namespace GoldbachGRHSignedModel

open Finset Filter
open scoped Topology

theorem harmonic_suffix_floor (ε : ℝ) (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ n X : ℕ, Even n → K ≤ X →
      -ε ≤ ∑ q ∈ Ioc K X, BandTail.F n q / (q:ℝ) := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp
    (correction_prefix_eighth.and (uniform_log_tail (ε/4) (by positivity)))
  obtain ⟨hJ₀,_⟩ := (hJ J le_rfl).1
  obtain ⟨m,hm⟩ := exists_nat_ge (16 * ((J:ℝ) * BandTail.universal))
  let L := m+1
  let T : ℕ := 2^L
  have hT : 0 < T := pow_pos (by decide) _
  have hC : (1:ℝ) ≤ 2*(T:ℝ) := by
    have ht' : (1:ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have hL : (0:ℝ) < L := by exact_mod_cast (Nat.zero_lt_succ m)
  have hLJ : (J:ℝ)*BandTail.universal ≤ (L:ℝ)/16 := by
    change (J:ℝ)*BandTail.universal ≤ ((m+1:ℕ):ℝ)/16
    push_cast
    linarith
  let η := ε/(L:ℝ)
  have hη : 0 < η := div_pos hε hL
  have hLη : (L:ℝ)*η=ε := by dsimp [η]; field_simp
  obtain ⟨M,hM⟩ := eventually_atTop.mp (BandTail.mean_slow (2*(T:ℝ)) η hC hη)
  have hR : 1 ≤ T*T := Nat.mul_pos hT hT
  obtain ⟨N,hN⟩ := BandTail.uniform_prefix_floor (T*T) hR ε hε
  refine ⟨max J (max M N),?_⟩
  intro K hK₀ n X hn hKX
  have hJK : J ≤ K := (le_max_left J (max M N)).trans hK₀
  have hMK : M ≤ K := ((le_max_left M N).trans (le_max_right J (max M N))).trans hK₀
  have hNK : N ≤ K := ((le_max_right M N).trans (le_max_right J (max M N))).trans hK₀
  have hK : 0 < K := hJ₀.trans_le hJK
  have hKR : (0:ℝ)<K := by exact_mod_cast hK
  by_cases hnear : X ≤ (T*T)*K
  · have hh := BandTail.weighted_prefix_lower K X (BandTail.F n)
      (fun q => (q:ℝ)⁻¹) (ε*(K:ℝ)) hKX (by positivity)
      (fun i _ => by positivity)
      (fun i hi => by
        apply inv_anti₀
        · exact_mod_cast hK.trans_le hi
        · exact_mod_cast Nat.le_succ i)
      (fun i hi hiX => hN K hNK n i hi (hiX.trans hnear))
    have hEq : -(ε*(K:ℝ)*(K:ℝ)⁻¹) = -ε := by field_simp
    rw [hEq] at hh
    simpa [div_eq_mul_inv] using hh
  · let B := X/T
    have hfar : (T*T)*K ≤ X := le_of_lt (lt_of_not_ge hnear)
    have hKB : T*K ≤ B := by
      apply (Nat.le_div_iff_mul_le hT).2
      calc
        T*K*T = (T*T)*K := by ring
        _ ≤ X := hfar
    have hB : 0<B := (Nat.mul_pos hT hK).trans_le hKB
    have hBX : T*B ≤ X := Nat.mul_div_le X T
    have hXT : X ≤ 2*T*B := by
      have hmod := Nat.mod_lt X hT
      have hdiv : X % T + T * B = X := Nat.mod_add_div X T
      have hTB : T ≤ T*B := by
        simpa using Nat.mul_le_mul_left T (show 1≤B from hB)
      have he : 2*T*B=T*B+T*B := by ring
      rw [he]
      omega
    have hdT (j : ℕ) (hj : j≤L) : (2:ℕ)^j≤T := Nat.pow_le_pow_right (by decide) hj
    have hd1 (j : ℕ) : 1≤(2:ℕ)^j := pow_pos (by decide : 0<(2:ℕ)) j
    have hKm (j : ℕ) : K ≤ 2^j*K := by simpa using Nat.mul_le_mul_right K (hd1 j)
    have hBm (j : ℕ) : B ≤ 2^j*B := by simpa using Nat.mul_le_mul_right B (hd1 j)
    have hslowK (j : ℕ) (hj : j≤L) : |BandTail.gAvg n (2^j*K)-BandTail.gAvg n K| ≤ η := by
      apply hM (2^j*K) (hMK.trans (hKm j)) K hK (hKm j) _ n
      have hx : (2:ℕ)^j*K≤T*K := Nat.mul_le_mul_right K (hdT j hj)
      have hx' : (((2:ℕ)^j*K : ℕ):ℝ) ≤ (T:ℝ)*(K:ℝ) := by exact_mod_cast hx
      nlinarith [show (0:ℝ)≤(T:ℝ)*(K:ℝ) by positivity]
    have hslowX (j : ℕ) (hj : j≤L) : |BandTail.gAvg n (2^j*B)-BandTail.gAvg n X| ≤ η := by
      rw [abs_sub_comm]
      apply hM X (hMK.trans hKX) (2^j*B) (hB.trans_le (hBm j))
        ((Nat.mul_le_mul_right B (hdT j hj)).trans hBX) _ n
      have hXj : X ≤ 2*T*(2^j*B) := hXT.trans (Nat.mul_le_mul_left (2*T) (hBm j))
      exact_mod_cast hXj
    have hnearK := harmonic_dyadic_lower n (BandTail.gAvg n K) η L K hK hslowK
    have hnearX := harmonic_dyadic_lower n (BandTail.gAvg n X) η L B hB hslowX
    have hmid := harmonicG_mono n hKB
    have hlast := harmonicG_mono n hBX
    change (L:ℝ)*(BandTail.gAvg n K/2 - (3/2)*η) ≤ harmonicG n (T*K)-harmonicG n K at hnearK
    change (L:ℝ)*(BandTail.gAvg n X/2 - (3/2)*η) ≤ harmonicG n (T*B)-harmonicG n B at hnearX
    have hlong : ((L:ℝ)/2)*(BandTail.gAvg n K+BandTail.gAvg n X)-3*ε ≤
      harmonicG n X-harmonicG n K := by linarith
    have hJX := hJK.trans hKX
    have hZ := (hJ X hJX).1.2 n hn
    have hlog := (hJ J le_rfl).2.2 n (Ioc J X) (fun d hd => (mem_Ioc.mp hd).1.le)
    have hlower := harmonic_convolution_lower n K X J hK hKX hJX (ε/4) hZ hlog
    have hdom := mul_le_mul_of_nonneg_right hLJ
      (add_nonneg (gAvg_nonneg n K) (gAvg_nonneg n X))
    linarith

end GoldbachGRHSignedModel


namespace GoldbachGRHSignedModel

open Finset

theorem coefficient_re_eq (n q : ℕ) (hq : 0 < q) :
    (GoldbachExplicitModeledMajor.coefficient q n).re = BandTail.F n q / (q:ℝ) := by
  have hqR : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simp [BandTail.F,hqR]

end GoldbachGRHSignedModel

namespace PEqualNP.Outside

open Finset MeasureTheory
open scoped ComplexConjugate Interval

private theorem frontierPhase_conj (x : ℝ) :
    conj (frontierPhase x) = frontierPhase (-x) := by
  unfold frontierPhase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private noncomputable def frontierModelRadius (n T q : ℕ) : ℝ :=
  (T : ℝ) / ((max 1 q : ℕ) * n)

private noncomputable def frontierModelNormMass (n T q : ℕ) : ℝ :=
  GoldbachExplicitModeledMajor.kernelMass n (frontierModelRadius n T q) / (n : ℝ)

noncomputable def frontierMajorArcModel (n q a : ℕ) (t : ℝ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
    GoldbachExplicitModeledMajor.kernel n (t - (a : ℝ) / q)

private noncomputable def frontierModelWindow (n T q : ℕ) : ℂ :=
  ∑ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q),
    ∫ t in (a : ℝ) / q - frontierModelRadius n T q..
        (a : ℝ) / q + frontierModelRadius n T q,
      frontierMajorArcModel n q a t ^ 2 * frontierPhase (-(n : ℝ) * t)

noncomputable def frontierModelAnnulusSum (n Q U H : ℕ) : ℂ :=
  Finset.sum (Ioc Q U) (fun q => frontierModelWindow n H q - frontierModelWindow n Q q)

private theorem frontier_model_center_sum (n q : ℕ) (hq : 2 ≤ q) :
    ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) ^ 2 *
        ∑ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q),
          frontierPhase (-(n : ℝ) * ((a : ℝ) / q)) =
      GoldbachExplicitModeledMajor.coefficient q n := by
  have hA : (range (q + 1)).filter (fun a => Nat.Coprime a q) =
      (range q).filter (fun a => Nat.Coprime a q) := by
    ext a
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨ha, hc⟩
      have hne : a ≠ q := by
        intro he
        subst a
        have hq1 : q = 1 := by simpa [Nat.Coprime] using hc
        omega
      exact ⟨by omega, hc⟩
    · rintro ⟨ha, hc⟩
      exact ⟨by omega, hc⟩
  have hsum :
      (∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        frontierPhase (-(n : ℝ) * ((a : ℝ) / q))) =
        conj (GoldbachExplicitModeledMajor.ram q n) := by
    unfold GoldbachExplicitModeledMajor.ram
    rw [map_sum]
    apply sum_congr rfl
    intro a ha
    have := frontierPhase_conj ((n : ℝ) * (a : ℝ) / q)
    convert this.symm using 1 <;> congr 1 <;> ring
  rw [hA, hsum, ← GoldbachExplicitModeledMajor.ram_one_eq_moebius]
  simp [GoldbachExplicitModeledMajor.coefficient]

private theorem frontier_model_window_re (n T q : ℕ) (hq : 2 ≤ q) :
    (frontierModelWindow n T q).re =
      (GoldbachExplicitModeledMajor.coefficient q n).re *
        GoldbachExplicitModeledMajor.kernelMass n (frontierModelRadius n T q) := by
  classical
  have hIntegral (a : ℕ) :
      (∫ t in (a : ℝ) / q - frontierModelRadius n T q..
          (a : ℝ) / q + frontierModelRadius n T q,
        frontierMajorArcModel n q a t ^ 2 * frontierPhase (-(n : ℝ) * t)) =
        ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) ^ 2 *
          frontierPhase (-(n : ℝ) * ((a : ℝ) / q)) *
            (GoldbachExplicitModeledMajor.kernelMass n
              (frontierModelRadius n T q) : ℂ) := by
    simpa [frontierMajorArcModel, frontierModelRadius, frontierPhase,
      GoldbachExplicitModeledMajor.phase] using
      (GoldbachExplicitModeledMajor.windowIntegral n ((a : ℝ) / q)
        (frontierModelRadius n T q)
        (((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ))))
  unfold frontierModelWindow
  simp_rw [hIntegral]
  rw [← Finset.sum_mul, ← Finset.mul_sum,
    frontier_model_center_sum n q hq]
  simp [Complex.mul_re]

/-- The model annulus uses the same reduced Farey centers and denominator band as
the existing frontier rings. -/
def frontierModelRingSet (n Q H q a : ℕ) : Set ℝ :=
  {t | (Q : ℝ) / ((q : ℝ) * n) < |t - (a : ℝ) / q| ∧
    |t - (a : ℝ) / q| ≤ (H : ℝ) / ((q : ℝ) * n)}

private theorem frontier_abs_le_iff {c r x : ℝ} :
    |x - c| ≤ r ↔ c - r ≤ x ∧ x ≤ c + r := by
  rw [abs_le]
  constructor
  · rintro ⟨hl, hu⟩
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    constructor <;> linarith

private theorem frontier_radius_lt_abs_iff {c r x : ℝ} (hr : 0 ≤ r) :
    r < |x - c| ↔ x < c - r ∨ c + r < x := by
  constructor
  · intro h
    rcases le_total 0 (x - c) with hpos | hneg
    · rw [abs_of_nonneg hpos] at h
      right
      linarith
    · rw [abs_of_nonpos hneg] at h
      left
      linarith
  · rintro (hl | hu)
    · have hx : x - c < 0 := by linarith
      rw [abs_of_neg hx]
      linarith
    · have hx : 0 < x - c := by linarith
      rw [abs_of_pos hx]
      linarith

private theorem frontierModelRingSet_eq_Icc_sdiff (n Q H q a : ℕ)
    (hn : 0 < n) (hQ : 1 ≤ Q) (hQH : Q ≤ H) (hq : 1 ≤ q) :
    frontierModelRingSet n Q H q a =
      Set.Icc ((a : ℝ) / q - (H : ℝ) / ((q : ℝ) * n))
          ((a : ℝ) / q + (H : ℝ) / ((q : ℝ) * n)) \
        Set.Icc ((a : ℝ) / q - (Q : ℝ) / ((q : ℝ) * n))
          ((a : ℝ) / q + (Q : ℝ) / ((q : ℝ) * n)) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hqR : 0 < (q : ℝ) := by
    exact_mod_cast (show 0 < q by omega)
  have hden : 0 < (q : ℝ) * n := mul_pos hqR hnR
  have hrQ : 0 ≤ (Q : ℝ) / ((q : ℝ) * n) :=
    div_nonneg (Nat.cast_nonneg _) (le_of_lt hden)
  have hrH : 0 ≤ (H : ℝ) / ((q : ℝ) * n) :=
    div_nonneg (Nat.cast_nonneg _) (le_of_lt hden)
  have hrad : (Q : ℝ) / ((q : ℝ) * n) ≤ (H : ℝ) / ((q : ℝ) * n) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hQH) (le_of_lt hden)
  ext x
  simp only [frontierModelRingSet, Set.mem_setOf_eq, Set.mem_diff, Set.mem_Icc]
  rw [frontier_radius_lt_abs_iff hrQ, frontier_abs_le_iff]
  constructor
  · rintro ⟨hout, hlow, hhigh⟩
    refine ⟨⟨hlow, hhigh⟩, ?_⟩
    intro hin
    rcases hout with hlow' | hhigh'
    · exact (not_le_of_gt hlow') hin.1
    · exact (not_le_of_gt hhigh') hin.2
  · rintro ⟨⟨hlow, hhigh⟩, hnot⟩
    refine ⟨?_, hlow, hhigh⟩
    by_contra hout
    apply hnot
    constructor
    · exact le_of_not_gt (fun h => hout (Or.inl h))
    · exact le_of_not_gt (fun h => hout (Or.inr h))

private noncomputable def frontierModelRingTerm (n q a : ℕ) (t : ℝ) : ℂ :=
  frontierMajorArcModel n q a t ^ 2 * frontierPhase (-(n : ℝ) * t)

private theorem continuous_frontierModelRingTerm (n q a : ℕ) :
    Continuous (frontierModelRingTerm n q a) := by
  unfold frontierModelRingTerm frontierMajorArcModel
    GoldbachExplicitModeledMajor.kernel GoldbachExplicitModeledMajor.phase
    frontierPhase
  fun_prop

private theorem frontierModelRadius_eq_explicit (n T q : ℕ) (hq : 1 ≤ q) :
    frontierModelRadius n T q = (T : ℝ) / ((q : ℝ) * n) := by
  simp [frontierModelRadius, max_eq_right hq]

private theorem frontierModelRingIntegral_single (n Q H q a : ℕ)
    (hn : 0 < n) (hQ : 1 ≤ Q) (hQH : Q ≤ H) (hq : 1 ≤ q) :
    (∫ t in frontierModelRingSet n Q H q a, frontierModelRingTerm n q a t) =
      (∫ t in (a : ℝ) / q - frontierModelRadius n H q..
          (a : ℝ) / q + frontierModelRadius n H q, frontierModelRingTerm n q a t) -
        (∫ t in (a : ℝ) / q - frontierModelRadius n Q q..
          (a : ℝ) / q + frontierModelRadius n Q q, frontierModelRingTerm n q a t) := by
  let c : ℝ := (a : ℝ) / q
  let rQ : ℝ := (Q : ℝ) / ((q : ℝ) * n)
  let rH : ℝ := (H : ℝ) / ((q : ℝ) * n)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hqR : 0 < (q : ℝ) := by
    exact_mod_cast (show 0 < q by omega)
  have hden : 0 < (q : ℝ) * n := mul_pos hqR hnR
  have hrQ : 0 ≤ rQ := by dsimp [rQ]; positivity
  have hrH : 0 ≤ rH := by dsimp [rH]; positivity
  have hrad : rQ ≤ rH := by
    dsimp [rQ, rH]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hQH) (le_of_lt hden)
  have hRadQ : frontierModelRadius n Q q = rQ := by
    rw [frontierModelRadius_eq_explicit n Q q hq]
  have hRadH : frontierModelRadius n H q = rH := by
    rw [frontierModelRadius_eq_explicit n H q hq]
  have hSet : frontierModelRingSet n Q H q a =
      Set.Icc (c - rH) (c + rH) \ Set.Icc (c - rQ) (c + rQ) := by
    simpa [c, rQ, rH] using
      (frontierModelRingSet_eq_Icc_sdiff n Q H q a hn hQ hQH hq)
  have hInnerSub : Set.Icc (c - rQ) (c + rQ) ⊆ Set.Icc (c - rH) (c + rH) := by
    have hlow : c - rH ≤ c - rQ := by linarith
    have hhigh : c + rQ ≤ c + rH := by linarith
    exact Set.Icc_subset_Icc hlow hhigh
  have hInt : IntegrableOn (frontierModelRingTerm n q a) (Set.Icc (c - rH) (c + rH)) :=
    (continuous_frontierModelRingTerm n q a).continuousOn.integrableOn_compact isCompact_Icc
  rw [hSet, setIntegral_sdiff measurableSet_Icc hInt hInnerSub,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [hrH]),
    ← intervalIntegral.integral_of_le (by linarith [hrQ]), hRadH, hRadQ]

theorem frontierModelRingIntegralSum_eq_annulusSum (n Q U H : ℕ)
    (hn : 0 < n) (hQ : 1 ≤ Q) (hQH : Q ≤ H) :
    (∑ q ∈ Ioc Q U,
      ∑ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q),
        (∫ t in frontierModelRingSet n Q H q a, frontierModelRingTerm n q a t)) =
      frontierModelAnnulusSum n Q U H := by
  classical
  unfold frontierModelAnnulusSum
  apply sum_congr rfl
  intro q hq
  have hq₁ : 1 ≤ q := by
    have := (mem_Ioc.mp hq).1
    omega
  unfold frontierModelWindow
  rw [← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro a ha
  exact frontierModelRingIntegral_single n Q H q a hn hQ hQH hq₁

theorem mediumFareyRings_eq_frontierModelRingUnion (n Q U H : ℕ) :
    mediumFareyRings n Q U H =
      ⋃ q ∈ Ioc Q U, ⋃ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q),
        frontierModelRingSet n Q H q a := by
  ext t
  simp only [mediumFareyRings, frontierModelRingSet, Set.mem_setOf_eq,
    Set.mem_iUnion, mem_Ioc, mem_filter, mem_range]
  constructor
  · rintro ⟨q, a, hqQ, hqU, ha, hcop, hinner, houter⟩
    exact ⟨q, ⟨hqQ, hqU⟩, a, ⟨by omega, hcop⟩, hinner, houter⟩
  · rintro ⟨q, ⟨hqQ, hqU⟩, a, ⟨ha, hcop⟩, hinner, houter⟩
    exact ⟨q, a, hqQ, hqU, by omega, hcop, hinner, houter⟩

theorem eventually_frontierRemSkirtSet_eq_model_ring_union :
    ∀ᶠ n : ℕ in atTop,
      frontierRemSkirtSet n =
        ⋃ q ∈ Ioc (frontierQ n) (frontierQ₁ n),
          ⋃ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q),
            frontierModelRingSet n (frontierQ n) (frontierH n) q a := by
  filter_upwards [eventually_remaining_skirt_is_medium_rings] with n hn
  rw [frontierRemSkirtSet, hn]
  exact mediumFareyRings_eq_frontierModelRingUnion n _ _ _

theorem frontierModelAnnulusSum_re (n Q U H : ℕ) (hQ : 1 ≤ Q) :
    (frontierModelAnnulusSum n Q U H).re =
      ∑ q ∈ Ioc Q U,
        (GoldbachExplicitModeledMajor.coefficient q n).re *
          (GoldbachExplicitModeledMajor.kernelMass n
              ((H : ℝ) / ((q : ℝ) * n)) -
            GoldbachExplicitModeledMajor.kernelMass n
              ((Q : ℝ) / ((q : ℝ) * n))) := by
  unfold frontierModelAnnulusSum
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro q hq
  have hq2 : 2 ≤ q := by have := (mem_Ioc.mp hq).1; omega
  rw [Complex.sub_re, frontier_model_window_re n H q hq2,
    frontier_model_window_re n Q q hq2]
  simp [frontierModelRadius, max_eq_right (show 1 ≤ q from by omega)]
  ring

/- The geometric-series tail estimate below follows the minor-arc L² argument
from goldbach-proofs PR #2486. -/
private theorem frontier_kernel_norm_le (n : ℕ) {t : ℝ} (ht : 0 < t)
    (ht' : t ≤ 1 / 2) :
    ‖GoldbachExplicitModeledMajor.kernel n t‖ ≤ 1 / (2 * t) := by
  let z : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
  have hphase : z = Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
    dsimp [z]
    congr 1
    push_cast
    ring
  have harg : |Real.pi * t| ≤ Real.pi / 2 := by
    rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le ht.le)]
    calc
      Real.pi * t ≤ Real.pi * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left ht' Real.pi_pos.le
      _ = Real.pi / 2 := by ring
  have hsin : 2 * t ≤ |Real.sin (Real.pi * t)| := by
    calc
      2 * t = 2 / Real.pi * |Real.pi * t| := by
        rw [abs_mul, abs_of_pos Real.pi_pos, abs_of_pos ht]
        field_simp [Real.pi_pos.ne']
      _ ≤ |Real.sin (Real.pi * t)| := Real.mul_abs_le_abs_sin harg
  have hdenom : 4 * t ≤ ‖z - 1‖ := by
    rw [hphase, Complex.norm_exp_I_mul_ofReal_sub_one]
    rw [show (2 * Real.pi * t) / 2 = Real.pi * t by ring,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hunit : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hprod :
      ‖∑ j ∈ range (n + 1), z ^ j‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    calc
      _ ≤ ‖z ^ (n + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_pow, hunit]
  have hscaled : ‖∑ j ∈ range (n + 1), z ^ j‖ * (4 * t) ≤ 2 :=
    (mul_le_mul_of_nonneg_left hdenom (norm_nonneg _)).trans hprod
  have hterm (j : ℕ) :
      frontierPhase ((j : ℝ) * t) = z ^ j := by
    have he :
        (((2 * Real.pi * ((j : ℝ) * t) : ℝ) : ℂ) * Complex.I) =
          (j : ℂ) * (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    unfold frontierPhase
    rw [he]
    change Complex.exp ((j : ℂ) * (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)) = _
    simpa only [z] using Complex.exp_nat_mul ((((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)) j
  unfold GoldbachExplicitModeledMajor.kernel
  change ‖∑ j ∈ range (n + 1), frontierPhase ((j : ℝ) * t)‖ ≤ _
  simp_rw [hterm]
  apply (le_div_iff₀ (mul_pos (by norm_num) ht)).2
  nlinarith only [hscaled]

private theorem frontier_kernel_even (n : ℕ) (t : ℝ) :
    ‖GoldbachExplicitModeledMajor.kernel n (-t)‖ ^ 2 =
      ‖GoldbachExplicitModeledMajor.kernel n t‖ ^ 2 := by
  have hK : GoldbachExplicitModeledMajor.kernel n (-t) =
      conj (GoldbachExplicitModeledMajor.kernel n t) := by
    change (∑ k ∈ range (n + 1), frontierPhase ((k : ℝ) * (-t))) =
      conj (∑ k ∈ range (n + 1), frontierPhase ((k : ℝ) * t))
    rw [map_sum]
    apply sum_congr rfl
    intro k hk
    rw [show (k : ℝ) * (-t) = -((k : ℝ) * t) by ring, ← frontierPhase_conj]
  rw [hK]
  simp

private noncomputable def frontierPoly (N : ℕ) (b : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ range N, b k * frontierPhase ((k : ℝ) * t)

private theorem frontier_mode_integral (m : ℤ) :
    (∫ t in (0 : ℝ)..1, frontierPhase ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [frontierPhase]
  let c : ℂ := (m : ℂ) * (2 * Real.pi * Complex.I)
  have he (t : ℝ) : frontierPhase ((m : ℝ) * t) = Complex.exp (c * (t : ℂ)) := by
    unfold frontierPhase c
    congr 1
    push_cast
    ring
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (by exact_mod_cast hm)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero)
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  simp [hm, c, Complex.exp_int_mul_two_pi_mul_I]

private theorem frontierPhase_int (m : ℤ) : frontierPhase (m : ℝ) = 1 := by
  unfold frontierPhase
  rw [show ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
    push_cast
    ring,
    Complex.exp_int_mul_two_pi_mul_I]

private theorem frontier_kernel_periodic (n : ℕ) :
    Function.Periodic (GoldbachExplicitModeledMajor.kernel n) 1 := by
  intro t
  unfold GoldbachExplicitModeledMajor.kernel
  change (∑ k ∈ range (n + 1), frontierPhase ((k : ℝ) * (t + 1))) =
    ∑ k ∈ range (n + 1), frontierPhase ((k : ℝ) * t)
  apply sum_congr rfl
  intro k hk
  rw [show (k : ℝ) * (t + 1) = (k : ℝ) * t + (k : ℝ) by ring,
    frontierPhase_add]
  have hunit : frontierPhase (k : ℝ) = 1 := by
    convert frontierPhase_int (k : ℤ) using 1 <;> norm_cast
  simp [hunit]

private theorem frontier_parseval (N : ℕ) (b : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..1, ‖frontierPoly N b t‖ ^ 2) =
      ∑ k ∈ range N, ‖b k‖ ^ 2 := by
  let term (k j : ℕ) (t : ℝ) :=
    (conj (b k) * b j) * frontierPhase ((((j : ℤ) - (k : ℤ)) : ℝ) * t)
  let cross (t : ℝ) := ∑ k ∈ range N, ∑ j ∈ range N, term k j t
  have hc (k j : ℕ) : Continuous (term k j) := by
    unfold term frontierPhase
    fun_prop
  have hcross : Continuous cross := continuous_finsetSum _ fun k _ =>
    continuous_finsetSum _ fun j _ => hc k j
  have hexpand (t : ℝ) : ((‖frontierPoly N b t‖ ^ 2 : ℝ) : ℂ) = cross t := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    simp only [frontierPoly, cross, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp [term]
    simp only [map_mul, frontierPhase_conj, Int.cast_sub, Int.cast_natCast]
    rw [show ((j : ℝ) - (k : ℝ)) * t = -((k : ℝ) * t) + (j : ℝ) * t by ring,
      frontierPhase_add]
    ring
  have hint : (∫ t in (0 : ℝ)..1, cross t) =
      (↑(∑ k ∈ range N, ‖b k‖ ^ 2) : ℂ) := by
    dsimp only [cross]
    rw [intervalIntegral.integral_finsetSum
      (fun k _ => (continuous_finsetSum _ fun j _ => hc k j).intervalIntegrable _ _),
      Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [intervalIntegral.integral_finsetSum fun j _ => (hc k j).intervalIntegrable _ _]
    have hmode (j : ℕ) : (∫ t in (0 : ℝ)..1, term k j t) =
        (conj (b k) * b j) * (if j = k then (1 : ℂ) else 0) := by
      have hm : (∫ t in (0 : ℝ)..1,
          frontierPhase (((j : ℝ) - (k : ℝ)) * t)) = if j = k then 1 else 0 := by
        simpa only [Int.cast_sub, Int.cast_natCast, sub_eq_zero, Int.ofNat_inj]
          using frontier_mode_integral ((j : ℤ) - (k : ℤ))
      dsimp [term]
      rw [intervalIntegral.integral_const_mul]
      exact congrArg ((conj (b k) * b j) * ·) hm
    simp only [hmode]
    rw [Finset.sum_eq_single_of_mem k hk]
    · simp [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    · intro j _ hne
      simp [hne]
  have hre : (∫ t in (0 : ℝ)..1, (cross t).re) =
      (∫ t in (0 : ℝ)..1, cross t).re := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact integral_re (hcross.intervalIntegrable (0 : ℝ) 1).1
  calc
    _ = ∫ t in (0 : ℝ)..1, (cross t).re := by
      apply intervalIntegral.integral_congr
      intro t _
      simpa only [Complex.ofReal_re] using congrArg Complex.re (hexpand t)
    _ = _ := by rw [hre, hint, Complex.ofReal_re]

private def frontierWindowPairSet (N Y : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range N ×ˢ Finset.range Y

private def frontierWindowCoeff (N Y : ℕ) (a : ℕ → ℂ) (l : ℕ) : ℂ :=
  ∑ p ∈ (frontierWindowPairSet N Y).filter (fun p => p.1 + p.2 = l), a p.1

private theorem frontierPoly_mul_window (N Y : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    frontierPoly N a t * frontierPoly Y (fun _ => (1 : ℂ)) t =
      frontierPoly (N + Y) (frontierWindowCoeff N Y a) t := by
  classical
  let s := frontierWindowPairSet N Y
  let f (p : ℕ × ℕ) : ℂ := a p.1 * frontierPhase ((p.1 + p.2 : ℕ) * t)
  have hmap : ∀ p ∈ s, p.1 + p.2 ∈ Finset.range (N + Y) := by
    intro p hp
    obtain ⟨hk, hj⟩ := Finset.mem_product.mp hp
    simp only [Finset.mem_range] at hk hj ⊢
    omega
  calc
    frontierPoly N a t * frontierPoly Y (fun _ => (1 : ℂ)) t = ∑ p ∈ s, f p := by
      dsimp [frontierPoly, f, s, frontierWindowPairSet]
      rw [Finset.sum_mul_sum]
      simp only [one_mul]
      calc
        _ = ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range Y,
              a k * frontierPhase (((k + j : ℕ) : ℝ) * t) := by
          apply Finset.sum_congr rfl
          intro k hk
          apply Finset.sum_congr rfl
          intro j hj
          have hphase : frontierPhase ((k : ℝ) * t) * frontierPhase ((j : ℝ) * t) =
              frontierPhase (((k + j : ℕ) : ℝ) * t) := by
            calc
              _ = frontierPhase ((k : ℝ) * t + (j : ℝ) * t) :=
                (frontierPhase_add _ _).symm
              _ = _ := by congr 2 <;> push_cast <;> ring
          calc
            _ = a k * (frontierPhase ((k : ℝ) * t) * frontierPhase ((j : ℝ) * t)) := by ring
            _ = _ := by rw [hphase]
        _ = ∑ p ∈ Finset.range N ×ˢ Finset.range Y,
              a p.1 * frontierPhase (((p.1 + p.2 : ℕ) : ℝ) * t) := by
          simpa using (Finset.sum_product (Finset.range N) (Finset.range Y)
            (fun p => a p.1 * frontierPhase (((p.1 + p.2 : ℕ) : ℝ) * t))).symm
        _ = ∑ p ∈ s, f p := by simp [s, frontierWindowPairSet, f]
    _ = ∑ l ∈ Finset.range (N + Y), ∑ p ∈ s with p.1 + p.2 = l, f p := by
      symm
      exact Finset.sum_fiberwise_of_maps_to hmap f
    _ = ∑ l ∈ Finset.range (N + Y),
          frontierWindowCoeff N Y a l * frontierPhase ((l : ℝ) * t) := by
      apply Finset.sum_congr rfl
      intro l hl
      change (∑ p ∈ (s.filter (fun p => p.1 + p.2 = l)),
          a p.1 * frontierPhase ((p.1 + p.2 : ℕ) * t)) =
        (∑ p ∈ (s.filter (fun p => p.1 + p.2 = l)), a p.1) * frontierPhase ((l : ℝ) * t)
      calc
        _ = ∑ p ∈ (s.filter (fun p => p.1 + p.2 = l)),
              a p.1 * frontierPhase ((l : ℝ) * t) := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [(Finset.mem_filter.mp hp).2]
        _ = _ := by rw [Finset.sum_mul]
    _ = frontierPoly (N + Y) (frontierWindowCoeff N Y a) t := by rfl

private theorem frontierWindowKernel_re_lower {Y : ℕ} {β : ℝ}
    (hY : 1 ≤ Y) (hβ : |β| ≤ 1 / (8 * (Y : ℝ))) :
    (frontierPoly Y (fun _ => (1 : ℂ)) β).re ≥ (Y : ℝ) / 2 := by
  classical
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
  have hpiSq : Real.pi ^ 2 ≤ 16 := by nlinarith
  have hEach (j : ℕ) (hj : j ∈ Finset.range Y) :
      (1 / 2 : ℝ) ≤ (frontierPhase ((j : ℝ) * β)).re := by
    have hjlt : j < Y := Finset.mem_range.mp hj
    have hjR : (j : ℝ) ≤ (Y : ℝ) := by exact_mod_cast Nat.le_of_lt hjlt
    have hjNonneg : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
    have htheta : |2 * Real.pi * ((j : ℝ) * β)| ≤ Real.pi / 4 := by
      calc
        |2 * Real.pi * ((j : ℝ) * β)| = (2 * Real.pi) * (j : ℝ) * |β| := by
          calc
            |2 * Real.pi * ((j : ℝ) * β)| = |2 * Real.pi| * |(j : ℝ) * β| := abs_mul _ _
            _ = (2 * Real.pi) * ((j : ℝ) * |β|) := by
              rw [abs_of_pos (mul_pos (by norm_num) hpi), abs_mul, abs_of_nonneg hjNonneg]
            _ = (2 * Real.pi) * (j : ℝ) * |β| := by ring
        _ ≤ (2 * Real.pi) * (Y : ℝ) * (1 / (8 * (Y : ℝ))) := by
          have h1 := mul_le_mul_of_nonneg_right hjR
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hpi.le)
          have h1' := mul_le_mul_of_nonneg_right h1 (abs_nonneg β)
          have h2 := mul_le_mul_of_nonneg_left hβ
            (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (Nat.cast_nonneg Y))
          nlinarith [h1']
        _ = Real.pi / 4 := by
          have hYpos : (0 : ℝ) < (Y : ℝ) := by
            exact_mod_cast (lt_of_lt_of_le (by norm_num) hY)
          field_simp [ne_of_gt hYpos]
          ring
    simp only [frontierPhase, Complex.exp_ofReal_mul_I_re]
    have hcos : 1 - (2 * Real.pi * ((j : ℝ) * β)) ^ 2 / 2 ≤
        Real.cos (2 * Real.pi * ((j : ℝ) * β)) := Real.one_sub_sq_div_two_le_cos
    have hthetaSq : (2 * Real.pi * ((j : ℝ) * β)) ^ 2 ≤ Real.pi ^ 2 / 16 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg (2 * Real.pi * ((j : ℝ) * β))) htheta 2
      have hsq' : |2 * Real.pi * ((j : ℝ) * β)| ^ 2 ≤ (Real.pi / 4) ^ 2 := hsq
      nlinarith [sq_abs (2 * Real.pi * ((j : ℝ) * β)), hsq']
    nlinarith [hcos, hthetaSq, hpiSq]
  calc
    (Y : ℝ) / 2 = ∑ _j ∈ Finset.range Y, (1 / 2 : ℝ) := by simp; ring
    _ ≤ ∑ j ∈ Finset.range Y, (frontierPhase ((j : ℝ) * β)).re :=
      Finset.sum_le_sum hEach
    _ = (frontierPoly Y (fun _ => (1 : ℂ)) β).re := by
      simp [frontierPoly, Complex.re_sum]

private theorem frontierPoly_periodic (N : ℕ) (a : ℕ → ℂ) :
    Function.Periodic (frontierPoly N a) 1 := by
  intro t
  unfold frontierPoly
  apply Finset.sum_congr rfl
  intro k hk
  rw [show (k : ℝ) * (t + 1) = (k : ℝ) * t + (k : ℝ) by ring,
    frontierPhase_add]
  have hu : frontierPhase (k : ℝ) = 1 := by
    convert frontierPhase_int (k : ℤ) using 1 <;> norm_cast
  simp [hu]

private theorem frontierPoly_frequency_window_energy (N Y : ℕ) (a : ℕ → ℂ) {δ : ℝ}
    (hY : 1 ≤ Y) (hδ : 0 < δ) (hband : δ ≤ 1 / (8 * (Y : ℝ))) :
    (∫ β in -δ..δ, ‖frontierPoly N a β‖ ^ 2) ≤
      (4 / (Y : ℝ) ^ 2) *
        ∑ l ∈ Finset.range (N + Y), ‖frontierWindowCoeff N Y a l‖ ^ 2 := by
  have hYpos : 0 < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hδhalf : δ ≤ 1 / 2 := by
    calc
      δ ≤ 1 / (8 * (Y : ℝ)) := hband
      _ ≤ 1 / 8 := (one_div_le_one_div (by positivity) (by norm_num)).2 (by
        have hYreal : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
        nlinarith)
      _ ≤ 1 / 2 := by norm_num
  have hFcont : Continuous (frontierPoly N a) := by
    unfold frontierPoly frontierPhase
    fun_prop
  have hGcont : Continuous (frontierPoly Y (fun _ => (1 : ℂ))) := by
    unfold frontierPoly frontierPhase
    fun_prop
  let F : ℝ → ℂ := frontierPoly N a
  let G : ℝ → ℂ := frontierPoly Y (fun _ => (1 : ℂ))
  let W : ℝ → ℝ := fun β => ‖F β * G β‖ ^ 2
  have hFint : IntervalIntegrable (fun β => ‖F β‖ ^ 2) volume (-δ) δ :=
    (hFcont.norm.pow 2).intervalIntegrable _ _
  have hWcont : Continuous W := by
    dsimp [W, F, G]
    exact (hFcont.mul hGcont).norm.pow 2
  have hWint : IntervalIntegrable W volume (-δ) δ := hWcont.intervalIntegrable _ _
  have hKernel (β : ℝ) (hβ : β ∈ Set.Icc (-δ) δ) :
      (G β).re ≥ (Y : ℝ) / 2 := by
    apply frontierWindowKernel_re_lower hY
    have habs : |β| ≤ δ := abs_le.mpr ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
    exact habs.trans hband
  have hpoint (β : ℝ) (hβ : β ∈ Set.Icc (-δ) δ) :
      ‖F β‖ ^ 2 ≤ (4 / (Y : ℝ) ^ 2) * W β := by
    have hRe : (Y : ℝ) / 2 ≤ (G β).re := hKernel β hβ
    have hNorm : (Y : ℝ) / 2 ≤ ‖G β‖ :=
      le_trans hRe (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
    have hSq : ((Y : ℝ) / 2) ^ 2 ≤ ‖G β‖ ^ 2 := by nlinarith [norm_nonneg (G β)]
    have hmult : ((Y : ℝ) / 2) ^ 2 * ‖F β‖ ^ 2 ≤
        ‖G β‖ ^ 2 * ‖F β‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hSq (sq_nonneg (‖F β‖))
    have hYsq : (Y : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hYpos)
    calc
      _ = (4 / (Y : ℝ) ^ 2) * (((Y : ℝ) / 2) ^ 2 * ‖F β‖ ^ 2) := by
        field_simp [hYsq]
        ring
      _ ≤ (4 / (Y : ℝ) ^ 2) * (‖G β‖ ^ 2 * ‖F β‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hmult (by positivity)
      _ = (4 / (Y : ℝ) ^ 2) * W β := by
        dsimp [W]
        rw [norm_mul, mul_pow]
        ring
  have hsmall :
      (∫ β in -δ..δ, ‖F β‖ ^ 2) ≤
        ∫ β in -δ..δ, (4 / (Y : ℝ) ^ 2) * W β := by
    apply intervalIntegral.integral_mono_on (by linarith [hδ]) hFint
      ((continuous_const.mul hWcont).intervalIntegrable _ _)
    intro β hβ
    exact hpoint β hβ
  have hbig :
      (∫ β in -δ..δ, (4 / (Y : ℝ) ^ 2) * W β) ≤
        ∫ β in (-(1 / 2 : ℝ))..(1 / 2), (4 / (Y : ℝ) ^ 2) * W β := by
    apply intervalIntegral.integral_mono_interval (neg_le_neg hδhalf)
      (by linarith [hδ]) hδhalf
      (Filter.Eventually.of_forall fun β =>
        mul_nonneg (by positivity) (by dsimp [W]; positivity))
      ((continuous_const.mul hWcont).intervalIntegrable _ _)
  have hperiod : Function.Periodic W 1 := by
    intro β
    dsimp [W, F, G]
    rw [frontierPoly_periodic N a β,
      frontierPoly_periodic Y (fun _ => (1 : ℂ)) β]
  have hshift := hperiod.intervalIntegral_add_eq (-(1 / 2 : ℝ)) 0
  rw [show -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by norm_num, zero_add] at hshift
  have hparseval :
      (∫ β in (0 : ℝ)..1, W β) =
        ∑ l ∈ Finset.range (N + Y), ‖frontierWindowCoeff N Y a l‖ ^ 2 := by
    dsimp [W, F, G]
    simp_rw [frontierPoly_mul_window]
    exact frontier_parseval (N + Y) (frontierWindowCoeff N Y a)
  calc
    (∫ β in -δ..δ, ‖F β‖ ^ 2) ≤
        ∫ β in -δ..δ, (4 / (Y : ℝ) ^ 2) * W β := hsmall
    _ ≤ ∫ β in (-(1 / 2 : ℝ))..(1 / 2), (4 / (Y : ℝ) ^ 2) * W β := hbig
    _ = (4 / (Y : ℝ) ^ 2) * ∫ β in (-(1 / 2 : ℝ))..(1 / 2), W β := by
      rw [intervalIntegral.integral_const_mul]
    _ = (4 / (Y : ℝ) ^ 2) * ∫ β in (0 : ℝ)..1, W β := by rw [hshift]
    _ = _ := by rw [hparseval]

theorem frontierPoly_frequency_window_energy_centered
    (N Y : ℕ) (a : ℕ → ℂ) {c δ : ℝ}
    (hY : 1 ≤ Y) (hδ : 0 < δ) (hband : δ ≤ 1 / (8 * (Y : ℝ))) :
    (∫ β in c - δ..c + δ, ‖frontierPoly N a β‖ ^ 2) ≤
      (4 / (Y : ℝ) ^ 2) *
        ∑ l ∈ Finset.range (N + Y),
          ‖frontierWindowCoeff N Y (fun k => a k * frontierPhase ((k : ℝ) * c)) l‖ ^ 2 := by
  let b : ℕ → ℂ := fun k => a k * frontierPhase ((k : ℝ) * c)
  have htranslate (β : ℝ) : frontierPoly N a (c + β) = frontierPoly N b β := by
    unfold frontierPoly b
    apply Finset.sum_congr rfl
    intro k hk
    have harg : (k : ℝ) * (c + β) = (k : ℝ) * c + (k : ℝ) * β := by ring
    calc
      a k * frontierPhase ((k : ℝ) * (c + β)) =
          a k * (frontierPhase ((k : ℝ) * c) * frontierPhase ((k : ℝ) * β)) := by
            rw [harg, frontierPhase_add]
      _ = (a k * frontierPhase ((k : ℝ) * c)) * frontierPhase ((k : ℝ) * β) := by ring
  have hcomp := intervalIntegral.integral_comp_add_left
    (fun β => ‖frontierPoly N a β‖ ^ 2) (a := -δ) (b := δ) c
  calc
    (∫ β in c - δ..c + δ, ‖frontierPoly N a β‖ ^ 2) =
        ∫ β in -δ..δ, ‖frontierPoly N a (c + β)‖ ^ 2 := by
          simpa only [sub_eq_add_neg] using hcomp.symm
    _ = ∫ β in -δ..δ, ‖frontierPoly N b β‖ ^ 2 := by
      apply intervalIntegral.integral_congr
      intro β _
      change ‖frontierPoly N a (c + β)‖ ^ 2 = ‖frontierPoly N b β‖ ^ 2
      rw [htranslate β]
    _ ≤ (4 / (Y : ℝ) ^ 2) *
        ∑ l ∈ Finset.range (N + Y), ‖frontierWindowCoeff N Y b l‖ ^ 2 :=
      frontierPoly_frequency_window_energy N Y b hY hδ hband
    _ = _ := by rfl

private theorem frontier_kernel_full_parseval (n : ℕ) :
    GoldbachExplicitModeledMajor.kernelMass n (1 / 2) = (n : ℝ) + 1 := by
  let F : ℝ → ℝ := fun t => ‖GoldbachExplicitModeledMajor.kernel n t‖ ^ 2
  have hperiod : Function.Periodic F 1 := by
    intro t
    dsimp [F]
    rw [frontier_kernel_periodic n]
  have hshift := hperiod.intervalIntegral_add_eq (-(1 / 2 : ℝ)) 0
  rw [show -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by norm_num, zero_add] at hshift
  unfold GoldbachExplicitModeledMajor.kernelMass
  change (∫ t in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), F t) = _
  calc
    _ = ∫ t in (0 : ℝ)..1, F t := hshift
    _ = _ := by
      simpa [F, GoldbachExplicitModeledMajor.kernel,
        GoldbachExplicitModeledMajor.phase, frontierPoly, frontierPhase] using
        (frontier_parseval (n + 1) (fun _ => (1 : ℂ)))

theorem frontierKernel_mass_loss (n : ℕ) {r : ℝ} (hr : 0 < r) (hh : r ≤ 1 / 2) :
    0 ≤ (n : ℝ) + 1 - GoldbachExplicitModeledMajor.kernelMass n r ∧
      (n : ℝ) + 1 - GoldbachExplicitModeledMajor.kernelMass n r ≤ 1 / (2 * r) := by
  let F : ℝ → ℝ := fun t => ‖GoldbachExplicitModeledMajor.kernel n t‖ ^ 2
  let g : ℝ → ℝ := fun t => (1 / 4 : ℝ) * t ^ (-2 : ℤ)
  have hK : Continuous (GoldbachExplicitModeledMajor.kernel n) := by
    unfold GoldbachExplicitModeledMajor.kernel GoldbachExplicitModeledMajor.phase
    fun_prop
  have hF : Continuous F := by dsimp [F]; exact hK.norm.pow 2
  have hneg : (∫ t in (-(1 / 2 : ℝ))..(-r), F t) = ∫ t in r..(1 / 2 : ℝ), F t := by
    have hcomp : (∫ t in r..(1 / 2 : ℝ), F (-t)) =
        ∫ t in (-(1 / 2 : ℝ))..(-r), F t :=
      intervalIntegral.integral_comp_neg (f := F) (a := r) (b := (1 / 2 : ℝ))
    calc
      _ = ∫ t in r..(1 / 2 : ℝ), F (-t) := hcomp.symm
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact frontier_kernel_even n t
  have hsplit₁ :
      (∫ t in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), F t) =
        (∫ t in (-(1 / 2 : ℝ))..(-r), F t) +
          ∫ t in (-r)..(1 / 2 : ℝ), F t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)).symm
  have hsplit₂ :
      (∫ t in (-r)..(1 / 2 : ℝ), F t) =
        (∫ t in (-r)..r, F t) + ∫ t in r..(1 / 2 : ℝ), F t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)).symm
  have htail :
      (∫ t in r..(1 / 2 : ℝ), F t) ≤ 1 / (4 * r) - 1 / 2 := by
    have hz : (0 : ℝ) ∉ Set.uIcc r (1 / 2) := by
      simp only [Set.uIcc_of_le hh, Set.mem_Icc]
      intro h
      linarith [h.1]
    have hgp : IntervalIntegrable (fun t : ℝ => t ^ (-2 : ℤ)) volume r (1 / 2) :=
      intervalIntegral.intervalIntegrable_zpow (n := -2) (Or.inr hz)
    have hg : IntervalIntegrable g volume r (1 / 2) := by
      convert hgp.const_mul (1 / 4 : ℝ) using 1 <;> ext t <;> rfl
    have hpoint (t : ℝ) (ht : t ∈ Set.Icc r (1 / 2)) : F t ≤ g t := by
      have htpos : 0 < t := hr.trans_le ht.1
      have hbound := frontier_kernel_norm_le n htpos ht.2
      dsimp [F, g]
      calc
        _ ≤ (1 / (2 * t)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbound 2
        _ = (1 / 4 : ℝ) * t ^ (-2 : ℤ) := by
          simp [zpow_neg, one_div]
          field_simp [htpos.ne']
          ring
    have hmono := intervalIntegral.integral_mono_on hh (hF.intervalIntegrable _ _) hg hpoint
    have hgi : (∫ t in r..(1 / 2 : ℝ), g t) = 1 / (4 * r) - 1 / 2 := by
      dsimp [g]
      rw [intervalIntegral.integral_const_mul,
        integral_zpow (Or.inr ⟨by norm_num, hz⟩)]
      norm_num
      field_simp [hr.ne']
      ring
    rw [hgi] at hmono
    exact hmono
  have htail_nonneg : 0 ≤ ∫ t in r..(1 / 2 : ℝ), F t :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
  have hsplit :
      GoldbachExplicitModeledMajor.kernelMass n (1 / 2) =
        GoldbachExplicitModeledMajor.kernelMass n r +
          2 * (∫ t in r..(1 / 2 : ℝ), F t) := by
    unfold GoldbachExplicitModeledMajor.kernelMass
    dsimp only [F]
    rw [hsplit₁, hneg, hsplit₂]
    ring
  have hmiss :
      (n : ℝ) + 1 - GoldbachExplicitModeledMajor.kernelMass n r =
        2 * (∫ t in r..(1 / 2 : ℝ), F t) := by
    rw [← frontier_kernel_full_parseval n, hsplit]
    ring
  constructor
  · rw [hmiss]
    exact mul_nonneg (by norm_num) htail_nonneg
  · rw [hmiss]
    have h := mul_le_mul_of_nonneg_left htail (by norm_num : 0 ≤ (2 : ℝ))
    calc
      _ ≤ 2 * (1 / (4 * r) - 1 / 2) := h
      _ ≤ 1 / (2 * r) := by
        field_simp [hr.ne']
        nlinarith [hr]

private noncomputable def frontierModelNormalizedMass (n T q : ℕ) : ℝ :=
  GoldbachExplicitModeledMajor.kernelMass n (frontierModelRadius n T q) / (n : ℝ)

private theorem frontier_kernel_mass_nonneg (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ GoldbachExplicitModeledMajor.kernelMass n r := by
  apply intervalIntegral.integral_nonneg (by linarith)
  intro t ht
  positivity

private theorem frontier_normalized_loss (n T q : ℕ) (hn : 0 < n)
    (hT : 0 < T) (hTn : 2 * T ≤ n) :
    0 ≤ ((n : ℝ) + 1) / (n : ℝ) - frontierModelNormalizedMass n T q ∧
      ((n : ℝ) + 1) / (n : ℝ) - frontierModelNormalizedMass n T q ≤
        (max 1 q : ℕ) / (2 * (T : ℝ)) := by
  let r := frontierModelRadius n T q
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hTR : 0 < (T : ℝ) := by exact_mod_cast hT
  have hqR : (1 : ℝ) ≤ (max 1 q : ℕ) := by exact_mod_cast le_max_left 1 q
  have hqpos : (0 : ℝ) < (max 1 q : ℕ) := by linarith
  have hTnR : 2 * (T : ℝ) ≤ (n : ℝ) := by exact_mod_cast hTn
  have hqn : (n : ℝ) ≤ (max 1 q : ℕ) * n := by
    have h := mul_le_mul_of_nonneg_right hqR hnR.le
    simpa only [one_mul] using h
  have hr : 0 < r := by dsimp [r, frontierModelRadius]; positivity
  have hr' : r ≤ 1 / 2 := by
    have hnum : 2 * (T : ℝ) ≤ (max 1 q : ℕ) * n := by
      nlinarith only [hTnR, hqn]
    have hdiv : (T : ℝ) / ((max 1 q : ℕ) * n) ≤ 1 / 2 := by
      apply (div_le_iff₀ (mul_pos hqpos hnR)).2
      nlinarith only [hnum]
    simpa [r, frontierModelRadius] using hdiv
  have hmass := frontierKernel_mass_loss n hr hr'
  change 0 ≤ ((n : ℝ) + 1) / (n : ℝ) -
      GoldbachExplicitModeledMajor.kernelMass n r / (n : ℝ) ∧
    ((n : ℝ) + 1) / (n : ℝ) -
      GoldbachExplicitModeledMajor.kernelMass n r / (n : ℝ) ≤ _
  rw [← sub_div]
  constructor
  · exact div_nonneg hmass.1 hnR.le
  · calc
      _ ≤ (1 / (2 * r)) / (n : ℝ) := div_le_div_of_nonneg_right hmass.2 hnR.le
      _ = (max 1 q : ℕ) / (2 * (T : ℝ)) := by
        dsimp [r, frontierModelRadius]
        field_simp [hnR.ne', hqpos.ne', hTR.ne']

private theorem frontierQ_eventually_ge (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, m ≤ frontierQ n := by
  filter_upwards [eventually_ge_atTop (2 ^ m : ℕ)] with n hn
  have h := Nat.le_log_of_pow_le (by decide : 1 < 2) (hn.trans (by omega : n ≤ n + 2))
  have h₁ : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos (by decide) (by omega)
  have h₂ := Nat.mul_le_mul_left (Nat.log 2 (n + 2)) h₁
  exact h.trans (by simpa [frontierQ, pow_two] using h₂)

theorem frontierModelAnnulusSum_floor (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n →
      -ε * (n : ℝ) ≤
        (frontierModelAnnulusSum n (frontierQ n) (frontierQ₁ n) (frontierH n)).re := by
  obtain ⟨Q₀, hTail⟩ :=
    GoldbachGRHSignedModel.harmonic_suffix_floor (ε / 4) (by positivity)
  obtain ⟨P, hP⟩ := exists_nat_ge (2 * (|BandTail.universal| + 1) / ε)
  let R₀ := max 2 (max Q₀ P)
  filter_upwards [frontierQ_eventually_ge R₀, eventually_frontier_arcs_separated,
    eventually_ge_atTop (8 : ℕ)] with n hR hgeo hn8
  intro hEven
  let Q := frontierQ n
  let U := frontierQ₁ n
  let H := frontierH n
  let full := ((n : ℝ) + 1) / (n : ℝ)
  let a (q : ℕ) := (GoldbachExplicitModeledMajor.coefficient q n).re
  let taper (q : ℕ) := full - frontierModelNormalizedMass n Q q
  let wideLoss (q : ℕ) := full - frontierModelNormalizedMass n H q
  have hn₀ : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn₀
  have hQ : 2 ≤ Q := by
    dsimp [Q]
    exact le_trans (le_max_left 2 (max Q₀ P)) hR
  have hQ₀ : Q₀ ≤ Q := by
    dsimp [Q]
    exact le_trans (le_trans (le_max_left Q₀ P) (le_max_right 2 (max Q₀ P))) hR
  have hQP : (2 * (|BandTail.universal| + 1) / ε : ℝ) ≤ (Q : ℝ) := by
    have hPcast : (P : ℝ) ≤ (Q : ℝ) := by
      exact_mod_cast (show P ≤ Q from le_trans (le_max_right Q₀ P)
        (le_max_right 2 (max Q₀ P)) |>.trans hR)
    exact hP.trans hPcast
  have hQU : Q ≤ U := hgeo.1
  have hQH : Q ≤ H := hgeo.2.1
  have hUpos : 1 ≤ U := by
    have hx : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
      calc
        (1 : ℝ) ≤ 2 := by norm_num
        _ = (8 : ℝ) ^ (1 / 3 : ℝ) := by norm_num
        _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn8) (by norm_num)
    exact (Nat.le_floor_iff (by positivity)).2 hx
  have hscale := hgeo.2.2 U U hUpos le_rfl hUpos le_rfl
  have hHbudgetR : 2 * (H : ℝ) < (n : ℝ) := by
    have hUcast : (1 : ℝ) ≤ U := by exact_mod_cast hUpos
    have hle : 2 * (H : ℝ) ≤ (H : ℝ) * ((U : ℝ) + U) := by nlinarith
    exact lt_of_le_of_lt hle (by simpa [Nat.cast_add, two_mul] using hscale)
  have hHbudget : 2 * H ≤ n := by exact_mod_cast le_of_lt hHbudgetR
  have hQbudget : 2 * Q ≤ n := (Nat.mul_le_mul_left 2 hQH).trans hHbudget
  have hHpos : 0 < H := by omega
  have hQpos : 0 < Q := by omega
  have hfull₀ : 0 ≤ full := by dsimp [full]; positivity
  have hfull₂ : full ≤ 2 := by
    apply (div_le_iff₀ hnR).2
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    linarith
  have hnorm_nonneg (T q : ℕ) : 0 ≤ frontierModelNormalizedMass n T q := by
    unfold frontierModelNormalizedMass
    apply div_nonneg
    · apply frontier_kernel_mass_nonneg
      unfold frontierModelRadius
      positivity
    · exact hnR.le
  have hmono : Monotone taper := by
    intro q r hqr
    apply sub_le_sub_left
    unfold frontierModelNormalizedMass
    apply div_le_div_of_nonneg_right _ hnR.le
    apply GoldbachExplicitModeledMajor.kernelMass_mono
    · unfold frontierModelRadius
      positivity
    · unfold frontierModelRadius
      apply div_le_div_of_nonneg_left (by positivity)
        (mul_pos (by exact_mod_cast (show 0 < max 1 q by omega)) hnR)
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast max_le_max (le_refl 1) hqr) hnR.le
  have hT₀ (q : ℕ) (hq : Q ≤ q) : 0 ≤ taper q := by
    have hloss := frontier_normalized_loss n Q q hn₀ hQpos hQbudget
    change 0 ≤ taper q
    simpa [taper, full, frontierModelNormalizedMass] using hloss.1
  have hT₂ : taper U ≤ 2 := by
    have hmass : 0 ≤ frontierModelNormalizedMass n Q U := hnorm_nonneg Q U
    dsimp [taper]
    linarith
  have hSigned := GoldbachGRHSignedModel.weighted_suffix_lower a (ε / 4)
    (by positivity) (U - Q) Q taper hmono
    (fun q hq => hT₀ q hq)
  rw [Nat.add_sub_of_le hQU] at hSigned
  have hT : -(ε / 2) ≤ ∑ q ∈ Ioc Q U, a q * taper q := by
    apply le_trans _ (hSigned ?_)
    · nlinarith [mul_le_mul_of_nonneg_left hT₂ (show 0 ≤ ε / 4 by positivity)]
    · intro k hk hkU
      have hh := hTail k (hQ₀.trans hk) n U hEven hkU
      refine hh.trans (le_of_eq (sum_congr rfl fun q hq => ?_))
      exact (GoldbachGRHSignedModel.coefficient_re_eq n q
        (by have := (mem_Ioc.mp hq).1; omega)).symm
  have hLoss (q : ℕ) (hq : q ∈ Ioc Q U) :
      |a q * wideLoss q| ≤ (1 / (2 * (H : ℝ))) * |BandTail.F n q| := by
    have hq₀ : 1 ≤ q := by have := (mem_Ioc.mp hq).1; omega
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq₀
    obtain ⟨hwl, hwu⟩ := frontier_normalized_loss n H q hn₀ hHpos hHbudget
    rw [max_eq_right hq₀] at hwu
    change 0 ≤ wideLoss q at hwl
    change wideLoss q ≤ _ at hwu
    rw [abs_mul, abs_of_nonneg hwl, show a q =
      (GoldbachExplicitModeledMajor.coefficient q n).re from rfl,
      GoldbachGRHSignedModel.coefficient_re_eq n q hq₀, abs_div, abs_of_pos hqR]
    calc
      _ ≤ (|BandTail.F n q| / (q : ℝ)) * ((q : ℝ) / (2 * (H : ℝ))) :=
        mul_le_mul_of_nonneg_left hwu (by positivity)
      _ = _ := by field_simp [hqR.ne', show (0 : ℝ) < H by exact_mod_cast hHpos]
  have hErr : |∑ q ∈ Ioc Q U, a q * wideLoss q| ≤ ε / 2 := by
    have hQR : (0 : ℝ) < Q := by exact_mod_cast hQpos
    have hUR : (0 : ℝ) < U := by exact_mod_cast hUpos
    calc
      _ ≤ ∑ q ∈ Ioc Q U, |a q * wideLoss q| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ Ioc Q U, (1 / (2 * (H : ℝ))) * |BandTail.F n q| :=
        sum_le_sum hLoss
      _ = (1 / (2 * (H : ℝ))) * ∑ q ∈ Ioc Q U, |BandTail.F n q| := by rw [mul_sum]
      _ ≤ (1 / (2 * (H : ℝ))) * (BandTail.universal * (U : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _))
          (GoldbachGRHSignedModel.absolute_prefix_le n U)
        intro q hq
        obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hq
        exact mem_Icc.mpr ⟨by omega, h₂⟩
      _ = BandTail.universal / (512 * (Q : ℝ)) := by
        have hHcast : (H : ℝ) = 256 * (U : ℝ) * (Q : ℝ) := by
          dsimp [H, frontierH, U, Q]
          push_cast
          ring
        calc
          _ = BandTail.universal * ((U : ℝ) / (2 * (H : ℝ))) := by ring
          _ = BandTail.universal / (512 * (Q : ℝ)) := by
            rw [hHcast]
            field_simp [hUR.ne', hQR.ne']
            ring
      _ ≤ ε / 2 := by
        have hBound := (div_le_iff₀ hε).1 hQP
        apply (div_le_iff₀ (show 0 < 512 * (Q : ℝ) by positivity)).2
        nlinarith [le_abs_self BandTail.universal,
          mul_nonneg hε.le (show (0 : ℝ) ≤ Q by positivity)]
  have hRewrite :
      (∑ q ∈ Ioc Q U, a q *
        (GoldbachExplicitModeledMajor.kernelMass n (frontierModelRadius n H q) -
          GoldbachExplicitModeledMajor.kernelMass n (frontierModelRadius n Q q))) =
        ((∑ q ∈ Ioc Q U, a q * taper q) - ∑ q ∈ Ioc Q U, a q * wideLoss q) * (n : ℝ) := by
    rw [← sum_sub_distrib, sum_mul]
    apply sum_congr rfl
    intro q hq
    have hq₁ : 1 ≤ q := by have := (mem_Ioc.mp hq).1; omega
    simp only [taper, wideLoss, frontierModelNormalizedMass, full,
      frontierModelRadius, max_eq_right hq₁]
    field_simp [hnR.ne']
    ring
  have hRewriteConcrete :
      (∑ q ∈ Ioc Q U, (GoldbachExplicitModeledMajor.coefficient q n).re *
        (GoldbachExplicitModeledMajor.kernelMass n ((H : ℝ) / ((q : ℝ) * n)) -
          GoldbachExplicitModeledMajor.kernelMass n ((Q : ℝ) / ((q : ℝ) * n)))) =
        ((∑ q ∈ Ioc Q U, a q * taper q) -
          ∑ q ∈ Ioc Q U, a q * wideLoss q) * (n : ℝ) := by
    calc
      _ = ∑ q ∈ Ioc Q U, (GoldbachExplicitModeledMajor.coefficient q n).re *
          (GoldbachExplicitModeledMajor.kernelMass n (frontierModelRadius n H q) -
            GoldbachExplicitModeledMajor.kernelMass n (frontierModelRadius n Q q)) := by
        apply sum_congr rfl
        intro q hq
        have hq₁ : 1 ≤ q := by have := (mem_Ioc.mp hq).1; omega
        simp [frontierModelRadius, max_eq_right hq₁]
      _ = _ := by simpa only [a] using hRewrite
  rw [frontierModelAnnulusSum_re n Q U H (by omega), hRewriteConcrete]
  have hscale : -ε ≤
      (∑ q ∈ Ioc Q U, a q * taper q) - ∑ q ∈ Ioc Q U, a q * wideLoss q := by
    have hErrTop : (∑ q ∈ Ioc Q U, a q * wideLoss q) ≤ ε / 2 := (abs_le.mp hErr).2
    linarith
  exact mul_le_mul_of_nonneg_right hscale hnR.le


open Finset MeasureTheory
open scoped Interval

namespace MediumSkirtTransfer

/-- Young's inequality written with the energy of the original sum. -/
private theorem norm_square_sub_square_le (z w : ℂ) {η : ℝ} (hη : 0 < η) :
    ‖z^2 - w^2‖ ≤ (1 + 1/η) * ‖z-w‖^2 + η * ‖z‖^2 := by
  have hfactor : z^2 - w^2 = (2 : ℂ) * z * (z-w) - (z-w)^2 := by ring
  have hmain :
      2 * ‖z‖ * ‖z - w‖ ≤ (1 / η) * ‖z - w‖^2 + η * ‖z‖^2 := by
    apply (le_of_mul_le_mul_right ?_ hη)
    have hsq := sq_nonneg (η * ‖z‖ - ‖z-w‖)
    field_simp
    nlinarith only [hsq]
  calc
    _ ≤ ‖(2 : ℂ) * z * (z-w)‖ + ‖(z-w)^2‖ := hfactor ▸ norm_sub_le _ _
    _ = 2 * ‖z‖ * ‖z-w‖ + ‖z-w‖^2 := by simp [norm_pow]
    _ ≤ _ := by linarith [hmain]

set_option maxHeartbeats 1500000 in
/-- On disjoint sets, compare the squared model with the original squared sum using its
global energy. The factors of modulus at most one can encode any target frequency. -/
theorem sum_setIntegral_square_difference_le {ι : Type*} (s : Finset ι)
    (D : ι → Set ℝ) (hD : ∀ i ∈ s, MeasurableSet (D i))
    (hsub : ∀ i ∈ s, D i ⊆ Set.Ioc 0 1)
    (hdisj : (↑s : Set ι).PairwiseDisjoint D) (S : ℝ → ℂ) (M : ι → ℝ → ℂ)
    (osc : ℝ → ℂ) (hS : Continuous S) (hM : ∀ i ∈ s, Continuous (M i))
    (hosc : Continuous osc) (hnorm : ∀ t, ‖osc t‖ ≤ 1) {η : ℝ} (hη : 0 < η) :
    (∑ i ∈ s, ‖∫ t in D i, (S t ^ 2 - M i t ^ 2) * osc t‖) ≤
      (1 + 1/η) * (∑ i ∈ s, ∫ t in D i, ‖S t - M i t‖^2) +
      η * (∫ t in (0 : ℝ)..1, ‖S t‖^2) := by
  let A (t : ℝ) := ‖S t‖^2
  let C (i : ι) (t : ℝ) := ‖S t - M i t‖^2
  have hA : Continuous A := hS.norm.pow 2
  have hAI : IntegrableOn A (Set.Ioc 0 1) volume := (hA.intervalIntegrable 0 1).1
  have hAi (i : ι) (hi : i ∈ s) : IntegrableOn A (D i) volume := hAI.mono_set (hsub i hi)
  have hUsed : (⋃ i ∈ s, D i) ⊆ Set.Ioc 0 1 := by
    intro t ht
    simp only [Set.mem_iUnion] at ht
    obtain ⟨i, hi, ht⟩ := ht
    exact hsub i hi ht
  have htotal : (∑ i ∈ s, ∫ t in D i, A t) ≤ ∫ t in (0 : ℝ)..1, A t := by
    rw [← integral_biUnion_finset s hD hdisj hAi,
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact setIntegral_mono_set hAI (Filter.Eventually.of_forall (fun _ => by positivity))
      hUsed.eventuallySubset
  have hlocal (i : ι) (hi : i ∈ s) :
      ‖∫ t in D i, (S t ^ 2 - M i t ^ 2) * osc t‖ ≤
        (1+1/η) * (∫ t in D i, C i t) + η * (∫ t in D i, A t) := by
    have hCt : Continuous (C i) := ((hS.sub (hM i hi)).norm.pow 2)
    have hCi : IntegrableOn (C i) (D i) volume :=
      (hCt.intervalIntegrable 0 1).1.mono_set (hsub i hi)
    have hF : Continuous fun t => (S t ^ 2 - M i t ^ 2) * osc t :=
      ((hS.pow 2).sub ((hM i hi).pow 2)).mul hosc
    have hFi : IntegrableOn (fun t => ‖(S t ^ 2 - M i t ^ 2) * osc t‖) (D i) volume :=
      (hF.norm.intervalIntegrable 0 1).1.mono_set (hsub i hi)
    calc
      _ ≤ ∫ t in D i, ‖(S t ^ 2 - M i t ^ 2) * osc t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in D i, (1+1/η) * C i t + η * A t := by
        apply integral_mono hFi ((hCi.const_mul _).add ((hAi i hi).const_mul _))
        intro t
        change ‖(S t ^ 2 - M i t ^ 2) * osc t‖ ≤
          (1+1/η) * ‖S t - M i t‖^2 + η * ‖S t‖^2
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hnorm t)).trans
          (norm_square_sub_square_le (S t) (M i t) hη)
      _ = _ := by rw [integral_add (hCi.const_mul _) ((hAi i hi).const_mul _),
        integral_const_mul, integral_const_mul]
  calc
    _ ≤ ∑ i ∈ s, ((1+1/η) * (∫ t in D i, C i t) + η * (∫ t in D i, A t)) :=
      Finset.sum_le_sum hlocal
    _ = (1+1/η) * (∑ i ∈ s, ∫ t in D i, C i t) + η * (∑ i ∈ s, ∫ t in D i, A t) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left htotal hη.le)

open Filter
open scoped Topology

private noncomputable def indices (n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Ioc (frontierQ n) (frontierQ₁ n)).sigma fun q =>
    (range (q + 1)).filter fun a => Nat.Coprime a q

private noncomputable def cell (n : ℕ) (i : Σ _ : ℕ, ℕ) : Set ℝ :=
  frontierModelRingSet n (frontierQ n) (frontierH n) i.1 i.2

private theorem cell_measurable (n : ℕ) (i : Σ _ : ℕ, ℕ) :
    MeasurableSet (cell n i) := by
  unfold cell frontierModelRingSet
  let d (t : ℝ) := |t - (i.2 : ℝ) / i.1|
  have hdCont : Continuous d := (continuous_id.sub continuous_const).abs
  have hd : Measurable d := hdCont.measurable
  have hLeft : MeasurableSet {t | (frontierQ n : ℝ) / ((i.1 : ℝ) * n) < d t} :=
    measurableSet_lt measurable_const hd
  have hRight : MeasurableSet {t | d t ≤ (frontierH n : ℝ) / ((i.1 : ℝ) * n)} :=
    measurableSet_le hd measurable_const
  exact hLeft.inter hRight

private theorem mem_indices {n : ℕ} {i : Σ _ : ℕ, ℕ} :
    i ∈ indices n ↔
      frontierQ n < i.1 ∧ i.1 ≤ frontierQ₁ n ∧ i.2 ≤ i.1 ∧ Nat.Coprime i.2 i.1 := by
  simp only [indices, Finset.mem_sigma, mem_Ioc, mem_filter, mem_range, Nat.lt_succ_iff]
  tauto

private theorem cell_subset (n : ℕ) (hn : 0 < n) (hQ : 1 ≤ frontierQ n)
    (hscale : ∀ q r : ℕ, 1 ≤ q → q ≤ frontierQ₁ n → 1 ≤ r → r ≤ frontierQ₁ n →
      (frontierH n : ℝ) * ((q : ℝ) + r) < n)
    (i : Σ _ : ℕ, ℕ) (hi : i ∈ indices n) : cell n i ⊆ Set.Ioc 0 1 := by
  obtain ⟨q, a⟩ := i
  rcases mem_indices.mp hi with ⟨hqQ, hqU, haq, hcop⟩
  change frontierQ n < q at hqQ
  change q ≤ frontierQ₁ n at hqU
  change a ≤ q at haq
  change Nat.Coprime a q at hcop
  have hq : 1 ≤ q := by omega
  have ha0 : 1 ≤ a := by
    by_contra! h
    have ha : a = 0 := by omega
    subst a
    simp at hcop
    omega
  have ha1 : a + 1 ≤ q := by
    by_contra! h
    have ha : a = q := by omega
    subst a
    simp at hcop
    omega
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hHnonneg : 0 ≤ (frontierH n : ℝ) := by positivity
  have hH : (frontierH n : ℝ) < n := calc
    (frontierH n : ℝ) = (frontierH n : ℝ) * 1 := (mul_one _).symm
    _ ≤ (frontierH n : ℝ) * ((q : ℝ) + q) :=
      mul_le_mul_of_nonneg_left (by linarith) hHnonneg
    _ < n := hscale q q hq hqU hq hqU
  have hRadius : (frontierH n : ℝ) / ((q : ℝ) * n) < 1 / q := by
    apply (div_lt_iff₀ (mul_pos hqR hnR)).2
    rwa [show (1 : ℝ) / q * ((q : ℝ) * n) = n by field_simp]
  have hleft : (1 : ℝ) / q ≤ (a : ℝ) / q :=
    div_le_div_of_nonneg_right (by exact_mod_cast ha0) hqR.le
  have hright : (a : ℝ) / q + 1 / q ≤ 1 := by
    rw [← add_div, div_le_iff₀ hqR, one_mul]
    exact_mod_cast ha1
  intro t ht
  have ht' : |t - (a : ℝ) / q| ≤ (frontierH n : ℝ) / ((q : ℝ) * n) := ht.2
  have habs := abs_lt.mp (ht'.trans_lt hRadius)
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

private theorem cells_disjoint (n : ℕ) (hn : 0 < n)
    (hscale : ∀ q r : ℕ, 1 ≤ q → q ≤ frontierQ₁ n → 1 ≤ r → r ≤ frontierQ₁ n →
      (frontierH n : ℝ) * ((q : ℝ) + r) < n) :
    (↑(indices n) : Set (Σ _ : ℕ, ℕ)).PairwiseDisjoint (cell n) := by
  rintro ⟨q, a⟩ hi ⟨r, b⟩ hj hne
  change (⟨q, a⟩ : Σ _ : ℕ, ℕ) ∈ indices n at hi
  change (⟨r, b⟩ : Σ _ : ℕ, ℕ) ∈ indices n at hj
  rcases mem_indices.mp hi with ⟨hqQ, hqU, _, ha⟩
  rcases mem_indices.mp hj with ⟨hrQ, hrU, _, hb⟩
  change frontierQ n < q at hqQ
  change frontierQ n < r at hrQ
  refine Set.disjoint_left.2 fun t ht hu => hne ?_
  have heq : (a, q) = (b, r) := outer_farey_center_unique (by omega) (by omega)
    hqU hrU hn (by positivity) (hscale q r (by omega) hqU (by omega) hrU)
    ha hb ht.2 hu.2
  have h₁ := congrArg Prod.fst heq
  have h₂ := congrArg Prod.snd heq
  dsimp at h₁ h₂
  subst r
  subst b
  rfl

private theorem rings_eq_biUnion (n : ℕ) :
    mediumFareyRings n (frontierQ n) (frontierQ₁ n) (frontierH n) =
      ⋃ i ∈ indices n, cell n i := by
  rw [mediumFareyRings_eq_frontierModelRingUnion]
  ext t
  simp only [Set.mem_iUnion, indices, Finset.mem_sigma, cell]
  constructor
  · rintro ⟨q, hq, a, ha, ht⟩
    exact ⟨⟨q, a⟩, ⟨hq, ha⟩, ht⟩
  · rintro ⟨⟨q, a⟩, ⟨hq, ha⟩, ht⟩
    exact ⟨q, hq, a, ha, ht⟩

/-- Squared error between the prime sum and the local major-arc model on the exact skirt. -/
noncomputable def variance (n : ℕ) : ℝ :=
  ∑ i ∈ indices n, ∫ t in cell n i,
    ‖frontierS n frontierPrimeLogWeight t - frontierMajorArcModel n i.1 i.2 t‖ ^ 2

private theorem continuous_primeSum (n : ℕ) : Continuous (frontierS n frontierPrimeLogWeight) := by
  unfold frontierS frontierPhase
  fun_prop

theorem eventually_error_le :
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, 0 < η →
      ‖frontierRemSkirt n -
        frontierModelAnnulusSum n (frontierQ n) (frontierQ₁ n) (frontierH n)‖ ≤
          (1 + 1 / η) * variance n +
            η * (∫ t in (0 : ℝ)..1, ‖frontierS n frontierPrimeLogWeight t‖ ^ 2) := by
  classical
  filter_upwards [eventually_frontier_arcs_separated, frontierQ_eventually_ge 1,
    eventually_remaining_skirt_is_medium_rings, eventually_ge_atTop (1 : ℕ)]
    with n hgeo hQ hRings hn η hη
  obtain ⟨_, hQH, hscale⟩ := hgeo
  have hn' : 0 < n := hn
  have hsub := cell_subset n hn' hQ hscale
  have hdisj := cells_disjoint n hn' hscale
  have hD (i) (_ : i ∈ indices n) := cell_measurable n i
  let S := frontierS n frontierPrimeLogWeight
  let M (i : Σ _ : ℕ, ℕ) := frontierMajorArcModel n i.1 i.2
  let osc (t : ℝ) := frontierPhase (-(n : ℝ) * t)
  have hS : Continuous S := continuous_primeSum n
  have hM (i) : Continuous (M i) := by
    rcases i with ⟨q, a⟩
    unfold M frontierMajorArcModel GoldbachExplicitModeledMajor.kernel
      GoldbachExplicitModeledMajor.phase
    fun_prop
  have hosc : Continuous osc := by unfold osc frontierPhase; fun_prop
  have hF : Continuous (frontierF n) := (hS.pow 2).mul hosc
  have hAI (i) (hi : i ∈ indices n) : IntegrableOn (frontierF n) (cell n i) volume :=
    (hF.intervalIntegrable 0 1).1.mono_set (hsub i hi)
  have hUnionSub : (⋃ i ∈ indices n, cell n i) ⊆ Set.Ioc (0 : ℝ) 1 := by
    intro t ht
    simp only [Set.mem_iUnion] at ht
    obtain ⟨i, hi, ht⟩ := ht
    exact hsub i hi ht
  have hUnionMeas : MeasurableSet (⋃ i ∈ indices n, cell n i) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => cell_measurable n i
  have hActual : frontierRemSkirt n = ∑ i ∈ indices n, ∫ t in cell n i, frontierF n t := by
    rw [frontierRemSkirt, frontierRemSkirtSet, hRings, rings_eq_biUnion,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      setIntegral_indicator hUnionMeas, Set.inter_eq_right.mpr hUnionSub,
      integral_biUnion_finset _ hD hdisj hAI]
  have hModel :
      frontierModelAnnulusSum n (frontierQ n) (frontierQ₁ n) (frontierH n) =
        ∑ i ∈ indices n, ∫ t in cell n i, frontierModelRingTerm n i.1 i.2 t := by
    unfold indices
    rw [Finset.sum_sigma]
    exact (frontierModelRingIntegralSum_eq_annulusSum n _ _ _ hn' hQ hQH).symm
  rw [hActual, hModel, ← Finset.sum_sub_distrib]
  have hDiff (i) (hi : i ∈ indices n) :
      (∫ t in cell n i, frontierF n t) -
          (∫ t in cell n i, frontierModelRingTerm n i.1 i.2 t) =
        ∫ t in cell n i, (S t ^ 2 - M i t ^ 2) * osc t := by
    have hm := continuous_frontierModelRingTerm n i.1 i.2
    rw [← integral_sub (hAI i hi) ((hm.intervalIntegrable 0 1).1.mono_set (hsub i hi))]
    simp only [frontierF, frontierModelRingTerm, S, M, osc, sub_mul]
  refine (norm_sum_le _ _).trans ?_
  unfold variance
  calc
    _ = ∑ i ∈ indices n, ‖∫ t in cell n i, (S t ^ 2 - M i t ^ 2) * osc t‖ :=
      Finset.sum_congr rfl fun i hi => congrArg norm (hDiff i hi)
    _ ≤ _ := sum_setIntegral_square_difference_le (indices n) (cell n) hD hsub hdisj
      S M osc hS (fun i _ => hM i) hosc
      (fun t => le_of_eq (Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (-(n : ℝ) * t)))) hη

private theorem primeSum_energy_le (n : ℕ) (hn : 1 ≤ n) :
    (∫ t in (0 : ℝ)..1, ‖frontierS n frontierPrimeLogWeight t‖ ^ 2) ≤
      Real.log 4 * (n : ℝ) * (1 + Real.log n) := by
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  change (∫ t in (0 : ℝ)..1,
      ‖frontierPoly (n + 1) (fun k => (frontierPrimeLogWeight k : ℂ)) t‖ ^ 2) ≤ _
  rw [frontier_parseval,
    show (range (n + 1)) = Icc 0 n from Nat.range_succ_eq_Icc_zero n]
  calc
    _ ≤ ∑ k ∈ Icc 0 n,
        (1 + Real.log n) * (if k.Prime then Real.log (k : ℝ) else 0) := by
      refine Finset.sum_le_sum fun k hk => ?_
      by_cases hp : k.Prime
      · have hk1 : 1 ≤ k := hp.one_lt.le
        have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
        have hklog : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
        have hkle : Real.log (k : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast hkn)
        simp only [frontierPrimeLogWeight, if_pos hp, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hklog]
        nlinarith only [mul_nonneg hklog (sub_nonneg.mpr hkle), hklog]
      · simp [frontierPrimeLogWeight, hp]
    _ = (1 + Real.log n) * Chebyshev.theta (n : ℝ) := by
      rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, Finset.sum_filter,
        Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_comm (Real.log 4 * (n : ℝ))]
      exact mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x (by positivity))
        (by linarith)

private theorem frontierPrimePowerCoefficientSquareSum_le (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 0 n,
      (ArithmeticFunction.vonMangoldt k -
        (if k.Prime then Real.log (k : ℝ) else 0)) ^ 2) ≤
      2 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
  let L : ℝ := Real.log (n : ℝ)
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hL : 0 ≤ L := by dsimp [L]; exact Real.log_nonneg hnR
  have hMass :
      (∑ k ∈ Finset.Icc 0 n with ¬ k.Prime, ArithmeticFunction.vonMangoldt k) =
        Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) := by
    rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc]
    simp only [Nat.floor_natCast]
    simp_rw [Finset.sum_filter]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hp : k.Prime
    · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [hp]
  have hconvert :
      (∑ k ∈ Finset.Icc 0 n,
        (ArithmeticFunction.vonMangoldt k -
          (if k.Prime then Real.log (k : ℝ) else 0)) ^ 2) =
        ∑ k ∈ Finset.Icc 0 n with ¬ k.Prime,
          (ArithmeticFunction.vonMangoldt k) ^ 2 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hp : k.Prime
    · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [hp]
  rw [hconvert]
  calc
    _ ≤ ∑ k ∈ Finset.Icc 0 n with ¬ k.Prime,
        L * ArithmeticFunction.vonMangoldt k := by
      apply Finset.sum_le_sum
      intro k hk
      have hmem := Finset.mem_filter.mp hk
      have hklog : Real.log (k : ℝ) ≤ L := by
        by_cases hk0 : k = 0
        · simp [hk0, L]
          exact hL
        · apply Real.log_le_log
          · exact_mod_cast Nat.pos_of_ne_zero hk0
          · exact_mod_cast (Finset.mem_Icc.mp hmem.1).2
      have hLamLe : ArithmeticFunction.vonMangoldt k ≤ L := by
        dsimp [L]
        exact (ArithmeticFunction.vonMangoldt_le_log (n := k)).trans hklog
      have hLamNonneg : 0 ≤ ArithmeticFunction.vonMangoldt k :=
        ArithmeticFunction.vonMangoldt_nonneg (n := k)
      nlinarith [mul_nonneg hLamNonneg (sub_nonneg.mpr hLamLe)]
    _ = L * (Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ)) := by
      rw [← Finset.mul_sum, ← hMass]
    _ ≤ L * (2 * Real.sqrt (n : ℝ) * L) := by
      apply mul_le_mul_of_nonneg_left _ hL
      exact Chebyshev.psi_sub_theta_le hnR
    _ = 2 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      dsimp [L]
      ring

/-- The full-circle L² energy of the prime-power correction from ψ to θ.
It is an unconditional explicit-formula remainder. -/
noncomputable def frontierPrimePowerCorrection (n : ℕ) (t : ℝ) : ℂ :=
  frontierS n (fun k => ArithmeticFunction.vonMangoldt k - frontierPrimeLogWeight k) t

theorem frontierPrimePowerCorrection_energy_le (n : ℕ) (hn : 1 ≤ n) :
    (∫ t in (0 : ℝ)..1, ‖frontierPrimePowerCorrection n t‖ ^ 2) ≤
      2 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
  change (∫ t in (0 : ℝ)..1,
      ‖frontierPoly (n + 1)
        (fun k => ((ArithmeticFunction.vonMangoldt k - frontierPrimeLogWeight k : ℝ) : ℂ)) t‖ ^ 2) ≤ _
  rw [frontier_parseval, show range (n + 1) = Finset.Icc 0 n from Nat.range_succ_eq_Icc_zero n]
  calc
    _ = ∑ k ∈ Finset.Icc 0 n,
        (ArithmeticFunction.vonMangoldt k -
          (if k.Prime then Real.log (k : ℝ) else 0)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [frontierPrimeLogWeight, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ ≤ _ := frontierPrimePowerCoefficientSquareSum_le n hn

/-- Splitting von Mangoldt into its prime and prime-power parts is exact at
the level of the finite exponential sum. -/
theorem frontierPrimePowerCorrection_decomposition (n : ℕ) (t : ℝ) :
    frontierS n (fun k => ArithmeticFunction.vonMangoldt k) t =
      frontierS n frontierPrimeLogWeight t + frontierPrimePowerCorrection n t := by
  unfold frontierPrimePowerCorrection frontierS
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  push_cast
  ring

/-- A coefficient multiplier bounded by one preserves the prime-power
correction's Parseval budget. This includes every Dirichlet character twist. -/
noncomputable def frontierPrimePowerCorrectionWeighted
    (a : ℕ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  frontierPoly (n + 1)
    (fun k => a k *
      ((ArithmeticFunction.vonMangoldt k - frontierPrimeLogWeight k : ℝ) : ℂ)) t

noncomputable def frontierPrimeLogSumWeighted
    (a : ℕ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  frontierPoly (n + 1)
    (fun k => a k * (frontierPrimeLogWeight k : ℂ)) t

noncomputable def frontierVonMangoldtSumWeighted
    (a : ℕ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  frontierPoly (n + 1)
    (fun k => a k * (ArithmeticFunction.vonMangoldt k : ℂ)) t

/-- The exact finite Dirichlet-character twist decomposition from von Mangoldt
to prime-log weights. -/
theorem frontierPrimePowerCorrectionWeighted_decomposition
    (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    frontierVonMangoldtSumWeighted a n t =
      frontierPrimeLogSumWeighted a n t +
        frontierPrimePowerCorrectionWeighted a n t := by
  unfold frontierVonMangoldtSumWeighted frontierPrimeLogSumWeighted
    frontierPrimePowerCorrectionWeighted frontierPoly
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  push_cast
  ring

theorem frontierPrimePowerCorrectionWeighted_energy_le
    (a : ℕ → ℂ) (ha : ∀ k, ‖a k‖ ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    (∫ t in (0 : ℝ)..1, ‖frontierPrimePowerCorrectionWeighted a n t‖ ^ 2) ≤
      2 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
  change (∫ t in (0 : ℝ)..1,
      ‖frontierPoly (n + 1)
        (fun k => a k *
          ((ArithmeticFunction.vonMangoldt k - frontierPrimeLogWeight k : ℝ) : ℂ)) t‖ ^ 2) ≤ _
  rw [frontier_parseval,
    show range (n + 1) = Finset.Icc 0 n from Nat.range_succ_eq_Icc_zero n]
  calc
    _ ≤ ∑ k ∈ Finset.Icc 0 n,
        ‖((ArithmeticFunction.vonMangoldt k - frontierPrimeLogWeight k : ℝ) : ℂ)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro k hk
      have hmul :
          ‖a k * ((ArithmeticFunction.vonMangoldt k - frontierPrimeLogWeight k : ℝ) : ℂ)‖ ≤
            ‖((ArithmeticFunction.vonMangoldt k - frontierPrimeLogWeight k : ℝ) : ℂ)‖ := by
        rw [norm_mul]
        calc
          ‖a k‖ *
              ‖((ArithmeticFunction.vonMangoldt k - frontierPrimeLogWeight k : ℝ) : ℂ)‖ ≤
                1 *
                  ‖((ArithmeticFunction.vonMangoldt k - frontierPrimeLogWeight k : ℝ) : ℂ)‖ :=
            mul_le_mul_of_nonneg_right (ha k) (norm_nonneg _)
          _ = _ := by ring
      exact pow_le_pow_left₀ (norm_nonneg _) hmul 2
    _ = ∑ k ∈ Finset.Icc 0 n,
        (ArithmeticFunction.vonMangoldt k -
          (if k.Prime then Real.log (k : ℝ) else 0)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [frontierPrimeLogWeight, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ ≤ _ := frontierPrimePowerCoefficientSquareSum_le n hn

private theorem frontier_interval_holder {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ t in (0 : ℝ)..1, ‖f t‖ * ‖g t‖) ≤
      Real.sqrt (∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2) *
        Real.sqrt (∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2) := by
  let s : Set ℝ := Set.Ioc 0 1
  let μ : Measure ℝ := volume.restrict s
  have hs : s ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    refine ⟨hx.1.le, ?_⟩
    rcases hx.2 with h | h
    · exact h.le
    · exact h.le
  have hfSq : IntegrableOn (fun x => ‖f x‖ ^ 2) (Set.Icc (0 : ℝ) 1) := by
    exact (hf.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hgSq : IntegrableOn (fun x => ‖g x‖ ^ 2) (Set.Icc (0 : ℝ) 1) := by
    exact (hg.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hfLp : MemLp f 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
    exact hfSq.mono_set hs
  have hgLp : MemLp g 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2
    exact hgSq.mono_set hs
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hfLp hgLp
  have hleft : (∫ x in (0 : ℝ)..1, ‖f x‖ * ‖g x‖) = ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
  have hff : (∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 ∂μ := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
  have hgg : (∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2) = ∫ x, ‖g x‖ ^ 2 ∂μ := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
  rw [hleft, hff, hgg]
  have hpowf : ∀ x, ‖f x‖ ^ (2 : ℝ) = ‖f x‖ ^ (2 : ℕ) := by
    intro x
    norm_num [Real.rpow_natCast]
  have hpowg : ∀ x, ‖g x‖ ^ (2 : ℝ) = ‖g x‖ ^ (2 : ℕ) := by
    intro x
    norm_num [Real.rpow_natCast]
  simpa only [hpowf, hpowg, Real.sqrt_eq_rpow] using hh

private theorem continuous_frontierPrimePowerCorrection (n : ℕ) :
    Continuous (frontierPrimePowerCorrection n) := by
  unfold frontierPrimePowerCorrection frontierS frontierPhase
  fun_prop

noncomputable def frontierPrimePowerGoldbachError (n : ℕ) (t : ℝ) : ℂ :=
  (frontierS n (fun k => ArithmeticFunction.vonMangoldt k) t) ^ 2 *
      frontierPhase (-(n : ℝ) * t) - frontierF n t

theorem frontierPrimePowerGoldbachError_eq (n : ℕ) (t : ℝ) :
    frontierPrimePowerGoldbachError n t =
      (2 * frontierS n frontierPrimeLogWeight t * frontierPrimePowerCorrection n t +
        (frontierPrimePowerCorrection n t) ^ 2) * frontierPhase (-(n : ℝ) * t) := by
  unfold frontierPrimePowerGoldbachError frontierF
  rw [frontierPrimePowerCorrection_decomposition]
  ring

/-- The prime-power replacement error in the Goldbach convolution has small
full-circle L¹ norm by Parseval and Cauchy--Schwarz. -/
theorem frontierPrimePowerGoldbachError_integral_norm_le (n : ℕ) :
    (∫ t in (0 : ℝ)..1, ‖frontierPrimePowerGoldbachError n t‖) ≤
      2 * Real.sqrt (∫ t in (0 : ℝ)..1,
        ‖frontierS n frontierPrimeLogWeight t‖ ^ 2) *
        Real.sqrt (∫ t in (0 : ℝ)..1,
          ‖frontierPrimePowerCorrection n t‖ ^ 2) +
        (∫ t in (0 : ℝ)..1,
          ‖frontierPrimePowerCorrection n t‖ ^ 2) := by
  let S := frontierS n frontierPrimeLogWeight
  let C := frontierPrimePowerCorrection n
  have hS : Continuous S := continuous_primeSum n
  have hC : Continuous C := continuous_frontierPrimePowerCorrection n
  have hPhase : Continuous (fun t => frontierPhase (-(n : ℝ) * t)) := by
    apply continuous_frontierPhase.comp
    fun_prop
  have hError : Continuous (fun t => ‖frontierPrimePowerGoldbachError n t‖) := by
    apply Continuous.norm
    rw [show frontierPrimePowerGoldbachError n =
      fun t => (2 * S t * C t + (C t) ^ 2) * frontierPhase (-(n : ℝ) * t) from ?_]
    · exact (((continuous_const.mul hS).mul hC).add (hC.pow 2)).mul hPhase
    · funext t
      exact frontierPrimePowerGoldbachError_eq n t
  have hBound (t : ℝ) :
      ‖frontierPrimePowerGoldbachError n t‖ ≤
        2 * (‖S t‖ * ‖C t‖) + ‖C t‖ ^ 2 := by
    rw [frontierPrimePowerGoldbachError_eq, norm_mul]
    simp only [frontierPhase, Complex.norm_exp_ofReal_mul_I, mul_one]
    calc
      ‖2 * S t * C t + (C t) ^ 2‖ ≤
          ‖2 * S t * C t‖ + ‖(C t) ^ 2‖ := norm_add_le _ _
      _ = 2 * (‖S t‖ * ‖C t‖) + ‖C t‖ ^ 2 := by
        simp only [norm_mul, norm_pow, Complex.norm_ofNat]
        ring
  have hProdInt : IntervalIntegrable (fun t => ‖S t‖ * ‖C t‖) volume 0 1 :=
    (hS.norm.mul hC.norm).intervalIntegrable 0 1
  have hCSqInt : IntervalIntegrable (fun t => ‖C t‖ ^ 2) volume 0 1 :=
    (hC.norm.pow 2).intervalIntegrable 0 1
  have hErrInt : IntervalIntegrable
      (fun t => ‖frontierPrimePowerGoldbachError n t‖) volume 0 1 :=
    hError.intervalIntegrable 0 1
  have hSumInt : IntervalIntegrable
      (fun t => 2 * (‖S t‖ * ‖C t‖) + ‖C t‖ ^ 2) volume 0 1 :=
    (hProdInt.const_mul 2).add hCSqInt
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, 2 * (‖S t‖ * ‖C t‖) + ‖C t‖ ^ 2 :=
      intervalIntegral.integral_mono (by norm_num) hErrInt hSumInt (fun t => hBound t)
    _ = 2 * (∫ t in (0 : ℝ)..1, ‖S t‖ * ‖C t‖) +
          ∫ t in (0 : ℝ)..1, ‖C t‖ ^ 2 := by
      rw [intervalIntegral.integral_add (hProdInt.const_mul 2) hCSqInt,
        intervalIntegral.integral_const_mul]
    _ ≤ 2 * Real.sqrt (∫ t in (0 : ℝ)..1, ‖S t‖ ^ 2) *
          Real.sqrt (∫ t in (0 : ℝ)..1, ‖C t‖ ^ 2) +
          ∫ t in (0 : ℝ)..1, ‖C t‖ ^ 2 := by
      apply add_le_add
      · calc
          2 * (∫ t in (0 : ℝ)..1, ‖S t‖ * ‖C t‖) ≤
              2 * (Real.sqrt (∫ t in (0 : ℝ)..1, ‖S t‖ ^ 2) *
                Real.sqrt (∫ t in (0 : ℝ)..1, ‖C t‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (frontier_interval_holder hS hC) (by norm_num)
          _ = _ := by ring
      · exact le_rfl

/-- The exact remaining-skirt lower bound follows if the prime/model squared error
is little-o of `n / (1 + log n)` along the even integers. -/
theorem eventual_floor_of_variance
    (hVariance : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, Even n →
      variance n ≤ δ * (n : ℝ) / (1 + Real.log n)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Even n →
      -ε * (n : ℝ) ≤ (frontierRemSkirt n).re := by
  intro ε hε
  let K := Real.log 4
  have hK : 0 < K := Real.log_pos (by norm_num)
  let c := ε / (4 * K)
  have hc : 0 < c := by dsimp [c]; positivity
  let δ := ε / (4 * (1 + 1 / c))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [hVariance δ hδ, eventually_error_le,
    frontierModelAnnulusSum_floor (ε / 2) (by positivity), eventually_ge_atTop (1 : ℕ)]
    with n hV hError hModel hn hEven
  let L := 1 + Real.log (n : ℝ)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hnR]
  have hLpos : 0 < L := by linarith
  let η := c / L
  have hη : 0 < η := div_pos hc hLpos
  have hInv : 1 / η = L / c := by dsimp [η]; field_simp
  have hFactor : 1 + 1 / η ≤ (1 + 1 / c) * L := by
    rw [hInv]
    linarith only [hL, show (1 + 1 / c) * L = L + L / c by ring]
  have hFirst : (1 + 1 / η) * variance n ≤ ε / 4 * (n : ℝ) := calc
    _ ≤ (1 + 1 / η) * (δ * (n : ℝ) / L) :=
      mul_le_mul_of_nonneg_left (hV hEven) (by positivity)
    _ ≤ ((1 + 1 / c) * L) * (δ * (n : ℝ) / L) :=
      mul_le_mul_of_nonneg_right hFactor (by positivity)
    _ = _ := by dsimp [δ]; field_simp
  have hSecond : η * (∫ t in (0 : ℝ)..1, ‖frontierS n frontierPrimeLogWeight t‖ ^ 2) ≤
      ε / 4 * (n : ℝ) := calc
    _ ≤ η * (K * (n : ℝ) * L) :=
      mul_le_mul_of_nonneg_left (primeSum_energy_le n hn) hη.le
    _ = _ := by dsimp [η, c]; field_simp
  have hTotal := (hError η hη).trans (add_le_add hFirst hSecond)
  have hReal := (Complex.abs_re_le_norm
    (frontierRemSkirt n -
      frontierModelAnnulusSum n (frontierQ n) (frontierQ₁ n) (frontierH n))).trans hTotal
  rw [Complex.sub_re] at hReal
  linarith only [(abs_le.mp hReal).1, hModel hEven]

set_option maxHeartbeats 1500000 in
/-- Check the programme's frozen statement verbatim against the reduction. -/
example
    (hVariance : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, Even n →
      variance n ≤ δ * (n : ℝ) / (1 + Real.log n)) :
  let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0;
  let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I);
  let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t));
  let Q := fun n : ℕ => (Nat.log 2 (n+2))^2;
  let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))};
  let f := fun (n : ℕ) (t : ℝ) => (S n w t)^2*E (-(n:ℝ)*t);
  let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊;
  let H := fun n : ℕ => 256 * Q₁ n * Q n;
  let midArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))};
  let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))};
  let lowWideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))};
  let remSkirt := fun n : ℕ => intervalIntegral (fun t => ((wideArcs n \ midArcs n) \ (lowWideArcs n \ arcs n)).indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume;
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n : ℝ)) ≤ (remSkirt n).re := by
  dsimp only
  intro e he
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eventual_floor_of_variance hVariance e he)
  refine ⟨N, fun n hn hEven => ?_⟩
  change -(e * (n : ℝ)) ≤ (frontierRemSkirt n).re
  simpa only [neg_mul] using hN n hn hEven


end MediumSkirtTransfer

end PEqualNP.Outside

namespace PEqualNP.Outside
open Complex Set MeasureTheory
open scoped BigOperators Interval

namespace Goldbach

/- For a reference statement, see PrimeNumberTheoremAnd's ResidueCalcOnRectangles.lean at
   2c476fa6441c607096d93c8fc7ac0a227a655dae, licensed under Apache 2.0.
   The argument below uses the complex logarithm on each side of the rectangle. -/

/-- Counterclockwise boundary integral for the rectangle with real sides a and b
and imaginary sides c and d. -/
noncomputable def rectBoundaryIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f (x + c * I)) - (∫ x : ℝ in a..b, f (x + d * I)) +
    I * (∫ y : ℝ in c..d, f (b + y * I)) - I * (∫ y : ℝ in c..d, f (a + y * I))

private lemma integral_div_affine (u v : ℂ) (a b : ℝ)
    (hpath : ∀ t ∈ [[a, b]], (t : ℂ) * v + u ∈ slitPlane) :
    (∫ t : ℝ in a..b, v / ((t : ℂ) * v + u)) =
      log ((b : ℂ) * v + u) - log ((a : ℂ) * v + u) := by
  have hint : IntervalIntegrable (fun t : ℝ => v / ((t : ℂ) * v + u)) volume a b :=
    (continuousOn_const.div (by fun_prop) fun t ht => slitPlane_ne_zero (hpath t ht)).intervalIntegrable
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => log ((s : ℂ) * v + u)) (fun t ht => ?_) hint
  have hreal : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := by
    have hf : (ofRealCLM : ℝ → ℂ) = (fun s : ℝ => (s : ℂ)) := rfl
    simpa only [hf, ofRealCLM_apply, ofReal_one] using (ofRealCLM.hasDerivAt (x := t))
  have haff : HasDerivAt (fun s : ℝ => (s : ℂ) * v + u) v t := by
    simpa only [one_mul] using (hreal.mul_const v).add_const u
  simpa only [Function.comp_def, smul_eq_mul, div_eq_mul_inv] using
    (hasDerivAt_log (hpath t ht)).scomp t haff

private lemma horizontal_inv (p : ℂ) (a b y : ℝ) (hy : y ≠ p.im) :
    (∫ x : ℝ in a..b, ((x : ℂ) + y * I - p)⁻¹) =
      log ((b : ℂ) + y * I - p) - log ((a : ℂ) + y * I - p) := by
  have hs (t : ℝ) : (t : ℂ) * 1 + ((y : ℂ) * I - p) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    right
    simpa [add_im, sub_im, mul_im] using sub_ne_zero.mpr hy
  simpa only [mul_one, one_div, add_sub_assoc] using
    integral_div_affine ((y : ℂ) * I - p) 1 a b (fun t _ => hs t)

private lemma vertical_inv_right (p : ℂ) (x a b : ℝ) (hx : p.re < x) :
    I * (∫ y : ℝ in a..b, ((x : ℂ) + y * I - p)⁻¹) =
      log ((x : ℂ) + b * I - p) - log ((x : ℂ) + a * I - p) := by
  have hs (t : ℝ) : (t : ℂ) * I + ((x : ℂ) - p) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    simpa [add_re, sub_re, mul_re] using sub_pos.mpr hx
  rw [← intervalIntegral.integral_const_mul]
  simpa only [div_eq_mul_inv, ← add_sub_assoc, add_comm ((x : ℂ))] using
    integral_div_affine ((x : ℂ) - p) I a b (fun t _ => hs t)

private lemma vertical_inv_left (p : ℂ) (x a b : ℝ) (hx : x < p.re) :
    I * (∫ y : ℝ in a..b, ((x : ℂ) + y * I - p)⁻¹) =
      log (-((x : ℂ) + b * I - p)) - log (-((x : ℂ) + a * I - p)) := by
  have harg (t : ℝ) : (t : ℂ) * (-I) + (p - (x : ℂ)) = -((x : ℂ) + t * I - p) := by ring
  have hs (t : ℝ) : (t : ℂ) * (-I) + (p - (x : ℂ)) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    simpa [add_re, sub_re, mul_re, neg_re, neg_im] using sub_pos.mpr hx
  rw [← intervalIntegral.integral_const_mul]
  have h := integral_div_affine (p - (x : ℂ)) (-I) a b (fun t _ => hs t)
  simp only [harg] at h
  simpa only [div_eq_mul_inv, inv_neg, neg_mul, mul_neg, neg_neg] using h

private lemma log_sub_log_neg_pos {z : ℂ} (hz : 0 < z.im) :
    log z - log (-z) = (Real.pi : ℂ) * I := by
  apply Complex.ext
  · simp [sub_re, log_re, mul_re]
  · simp [sub_im, log_im, mul_im, arg_neg_eq_arg_sub_pi_of_im_pos hz]

private lemma log_sub_log_neg_neg {z : ℂ} (hz : z.im < 0) :
    log z - log (-z) = -(Real.pi : ℂ) * I := by
  apply Complex.ext
  · simp [sub_re, log_re, mul_re, neg_re]
  · simp [sub_im, log_im, mul_im, arg_neg_eq_arg_add_pi_of_im_neg hz]

/-- The rectangle encloses p strictly, and the reciprocal has residue one there. -/
theorem rectBoundaryIntegral_inv_sub {a b c d : ℝ} {p : ℂ}
    (ha : a < p.re) (hb : p.re < b) (hc : c < p.im) (hd : p.im < d) :
    rectBoundaryIntegral (fun z => (z - p)⁻¹) a b c d = 2 * (Real.pi : ℂ) * I := by
  have htop : 0 < ((a : ℂ) + d * I - p).im := by
    simpa [add_im, sub_im, mul_im] using sub_pos.mpr hd
  have hbot : ((a : ℂ) + c * I - p).im < 0 := by
    simpa [add_im, sub_im, mul_im] using sub_neg.mpr hc
  unfold rectBoundaryIntegral
  rw [horizontal_inv p a b c hc.ne, horizontal_inv p a b d hd.ne',
    vertical_inv_right p b c d hb, vertical_inv_left p a c d ha]
  calc
    _ = (log ((a : ℂ) + d * I - p) - log (-((a : ℂ) + d * I - p))) -
        (log ((a : ℂ) + c * I - p) - log (-((a : ℂ) + c * I - p))) := by ring
    _ = _ := by rw [log_sub_log_neg_pos htop, log_sub_log_neg_neg hbot]; ring

private lemma integral_decompose {a b : ℝ} {f g : ℂ → ℂ}
    (S : Finset ℂ) (r : ℂ → ℂ) (γ : ℝ → ℂ) (hγ : Continuous γ)
    (hg : ContinuousOn (g ∘ γ) [[a, b]]) (haway : ∀ t ∈ [[a, b]], γ t ∉ S)
    (he : ∀ t ∈ [[a, b]], f (γ t) = g (γ t) + ∑ p ∈ S, r p / (γ t - p)) :
    (∫ t : ℝ in a..b, f (γ t)) =
      (∫ t : ℝ in a..b, g (γ t)) + ∑ p ∈ S, r p * (∫ t : ℝ in a..b, (γ t - p)⁻¹) := by
  have hterms (p : ℂ) (hp : p ∈ S) :
      ContinuousOn (fun t : ℝ => r p / (γ t - p)) [[a, b]] := by
    have hnum : ContinuousOn (fun _ : ℝ => r p) [[a, b]] := continuousOn_const
    have hdenom : ContinuousOn (fun t : ℝ => γ t - p) [[a, b]] :=
      (hγ.sub continuous_const).continuousOn
    exact hnum.div hdenom fun t ht => sub_ne_zero.mpr fun htp => haway t ht (htp.symm ▸ hp)
  have hsum : ContinuousOn (fun t : ℝ => ∑ p ∈ S, r p / (γ t - p)) [[a, b]] :=
    continuousOn_finsetSum S hterms
  calc
    _ = ∫ t : ℝ in a..b, g (γ t) + ∑ p ∈ S, r p / (γ t - p) :=
      intervalIntegral.integral_congr he
    _ = (∫ t : ℝ in a..b, g (γ t)) + ∑ p ∈ S, ∫ t : ℝ in a..b, r p / (γ t - p) := by
      have hgi : IntervalIntegrable (fun t : ℝ => g (γ t)) volume a b := hg.intervalIntegrable
      have hsi : IntervalIntegrable (fun t : ℝ => ∑ p ∈ S, r p / (γ t - p)) volume a b :=
        hsum.intervalIntegrable
      rw [intervalIntegral.integral_add hgi hsi]
      congr 1
      exact intervalIntegral.integral_finsetSum (fun p hp => (hterms p hp).intervalIntegrable)
    _ = _ := by simp_rw [div_eq_mul_inv, intervalIntegral.integral_const_mul]

private lemma rect_sum_combine (S : Finset ℂ) (r bot top right left : ℂ → ℂ) :
    (∑ p ∈ S, r p * bot p) - (∑ p ∈ S, r p * top p) +
      I * (∑ p ∈ S, r p * right p) - I * (∑ p ∈ S, r p * left p) =
    ∑ p ∈ S, r p * (bot p - top p + I * right p - I * left p) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- Boundary integration computes the sum of the residues at interior simple
poles if subtracting the principal parts leaves a continuous remainder that
is complex differentiable away from the poles. -/
theorem rectBoundaryIntegral_eq_sum_residues {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (f g : ℂ → ℂ) (S : Finset ℂ) (r : ℂ → ℂ)
    (hpoles : ∀ p ∈ S, a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d)
    (hg : ContinuousOn g (Icc a b ×ℂ Icc c d))
    (hgd : ∀ z ∈ (Ioo a b ×ℂ Ioo c d) \ (S : Set ℂ), DifferentiableAt ℂ g z)
    (hfg : EqOn f (fun z => g z + ∑ p ∈ S, r p / (z - p))
      ((Icc a b ×ℂ Icc c d) \ (S : Set ℂ))) :
    rectBoundaryIntegral f a b c d = (2 * (Real.pi : ℂ) * I) * ∑ p ∈ S, r p := by
  have hgc : ContinuousOn g ([[a, b]] ×ℂ [[c, d]]) := by
    simpa only [uIcc_of_le hab, uIcc_of_le hcd] using hg
  have hgd' : ∀ z ∈ (Ioo (min a b) (max a b) ×ℂ Ioo (min c d) (max c d)) \ (S : Set ℂ),
      DifferentiableAt ℂ g z := by
    simpa only [min_eq_left hab, max_eq_right hab, min_eq_left hcd, max_eq_right hcd] using hgd
  have hzero : rectBoundaryIntegral g a b c d = 0 := by
    simpa only [rectBoundaryIntegral, smul_eq_mul] using
      Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
        g (⟨a, c⟩ : ℂ) (⟨b, d⟩ : ℂ) (S : Set ℂ) S.finite_toSet.countable hgc hgd'
  have edge {u v : ℝ} (γ : ℝ → ℂ) (hγ : Continuous γ)
      (hmem : MapsTo γ [[u, v]] (Icc a b ×ℂ Icc c d))
      (haway : ∀ t ∈ [[u, v]], γ t ∉ S) :=
    integral_decompose S r γ hγ (hg.comp hγ.continuousOn hmem) haway
      (fun t ht => hfg ⟨hmem ht, haway t ht⟩)
  have horizontal (y : ℝ) (hy : y ∈ Icc c d) (hy' : ∀ p ∈ S, y ≠ p.im) :=
    edge (u := a) (v := b) (fun x : ℝ => x + y * I) (by fun_prop)
      (fun t ht => by
        rw [mem_reProdIm]
        constructor
        · simpa [add_re, mul_re, uIcc_of_le hab] using ht
        · simpa [add_im, mul_im] using hy)
      (fun t _ hp => (hy' _ hp) (by simp [add_im, mul_im]))
  have vertical (x : ℝ) (hx : x ∈ Icc a b) (hx' : ∀ p ∈ S, x ≠ p.re) :=
    edge (u := c) (v := d) (fun y : ℝ => x + y * I) (by fun_prop)
      (fun t ht => by
        rw [mem_reProdIm]
        constructor
        · simpa [add_re, mul_re] using hx
        · simpa [add_im, mul_im, uIcc_of_le hcd] using ht)
      (fun t _ hp => (hx' _ hp) (by simp [add_re, mul_re]))
  have hdecomp :
      rectBoundaryIntegral f a b c d =
        rectBoundaryIntegral g a b c d +
          ∑ p ∈ S, r p * rectBoundaryIntegral (fun z => (z - p)⁻¹) a b c d := by
    unfold rectBoundaryIntegral
    rw [horizontal c ⟨le_rfl, hcd⟩ (fun p hp => (hpoles p hp).2.2.1.ne),
        horizontal d ⟨hcd, le_rfl⟩ (fun p hp => (hpoles p hp).2.2.2.ne'),
        vertical b ⟨hab, le_rfl⟩ (fun p hp => (hpoles p hp).2.1.ne'),
        vertical a ⟨le_rfl, hab⟩ (fun p hp => (hpoles p hp).1.ne)]
    rw [← rect_sum_combine]
    ring
  rw [hdecomp, hzero, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨ha, hb, hc, hd⟩ := hpoles p hp
  rw [rectBoundaryIntegral_inv_sub ha hb hc hd]
  ring

end Goldbach

open Filter Set
open scoped BigOperators Topology

namespace Goldbach

private lemma analyticAt_logDeriv_of_ne_zero {F : ℂ → ℂ} {w : ℂ}
    (hF : AnalyticAt ℂ F w) (hFw : F w ≠ 0) : AnalyticAt ℂ (logDeriv F) w :=
  hF.deriv.div hF hFw

/-- The weighted logarithmic derivative at a finite-order zero has principal
part equal to its order times the weight at that zero, divided by the local
coordinate. The same formula applies at order zero. -/
theorem logDeriv_mul_local_polar_part {F K : ℂ → ℂ} {w : ℂ}
    (hF : AnalyticAt ℂ F w) (horder : analyticOrderAt F w ≠ ⊤)
    (hK : AnalyticAt ℂ K w) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G w ∧
      (fun z => logDeriv F z * K z - (analyticOrderNatAt F w : ℂ) * K w / (z - w))
        =ᶠ[𝓝[≠] w] G := by
  obtain ⟨A, hA, hA0, hfactor⟩ := hF.analyticOrderAt_ne_top.mp horder
  let m := analyticOrderNatAt F w
  let D : ℂ → ℂ := fun z => z - w
  have hD : Differentiable ℂ D := by dsimp [D]; fun_prop
  have hlogD (z : ℂ) : logDeriv D z = 1 / (z - w) := by
    simp [D, logDeriv_apply]
  have hfac : F =ᶠ[𝓝 w] fun z => D z ^ m * A z := by
    simpa only [D, m, smul_eq_mul] using hfactor
  have hz_ne : ∀ᶠ z in 𝓝[≠] w, z ≠ w := by
    simpa using (eventually_mem_nhdsWithin (a := w) (s := {w}ᶜ))
  have hlog : logDeriv F =ᶠ[𝓝[≠] w] fun z => (m : ℂ) / (z - w) + logDeriv A z := by
    filter_upwards [(logDeriv_congr_nhds hfac).filter_mono nhdsWithin_le_nhds,
      hA.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      (hA.continuousAt.eventually_ne hA0).filter_mono nhdsWithin_le_nhds, hz_ne]
      with z hdz hAz hAnz hzne
    have hDz : D z ≠ 0 := sub_ne_zero.mpr hzne
    rw [hdz, logDeriv_fun_mul (f := fun t => D t ^ m) (g := A) z (pow_ne_zero m hDz) hAnz
      (hD.differentiableAt.pow m) hAz.differentiableAt,
      logDeriv_fun_pow (f := D) hD.differentiableAt m, hlogD, mul_one_div]
  refine ⟨fun z => (m : ℂ) * dslope K w z + logDeriv A z * K z, ?_, ?_⟩
  · exact (analyticAt_const.mul (hK.dslope w)).add
      ((analyticAt_logDeriv_of_ne_zero hA hA0).mul hK)
  · filter_upwards [hlog, hz_ne] with z hz hzne
    have hds : dslope K w z = (K z - K w) / (z - w) := by
      apply (eq_div_iff (sub_ne_zero.mpr hzne)).mpr
      simpa only [smul_eq_mul, mul_comm] using sub_smul_dslope K w z
    change logDeriv F z * K z - (m : ℂ) * K w / (z - w) =
      (m : ℂ) * dslope K w z + logDeriv A z * K z
    rw [hz, hds]
    ring

private lemma analyticAt_principal_term (r p z : ℂ) (hz : z ≠ p) :
    AnalyticAt ℂ (fun t : ℂ => r / (t - p)) z := by
  have hnum : AnalyticAt ℂ (fun _ : ℂ => r) z := analyticAt_const
  have hdenom : AnalyticAt ℂ (fun t : ℂ => t - p) z := by fun_prop
  exact hnum.div hdenom (sub_ne_zero.mpr hz)

/-- Subtracting all principal parts of a weighted logarithmic derivative
leaves an analytic remainder. The equality is stated away from the finitely
many points where the principal parts have poles. -/
theorem logDeriv_mul_exists_analytic_remainder {F K : ℂ → ℂ} {U : Set ℂ}
    (S : Finset ℂ) (hSU : (S : Set ℂ) ⊆ U) (hF : AnalyticOnNhd ℂ F U)
    (hK : AnalyticOnNhd ℂ K U) (hzeros : ∀ z ∈ U, F z = 0 → z ∈ S)
    (horder : ∀ p ∈ S, analyticOrderAt F p ≠ ⊤) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G U ∧
      EqOn (fun z => logDeriv F z * K z)
        (fun z => G z + ∑ p ∈ S, (analyticOrderNatAt F p : ℂ) * K p / (z - p))
        (U \ (S : Set ℂ)) := by
  classical
  let r : ℂ → ℂ := fun p => (analyticOrderNatAt F p : ℂ) * K p
  have hlocal (p : ℂ) (hp : p ∈ S) :
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
        (fun z => logDeriv F z * K z - r p / (z - p)) =ᶠ[𝓝[≠] p] g :=
    logDeriv_mul_local_polar_part (hF p (hSU hp)) (horder p hp) (hK p (hSU hp))
  choose localPart hlocalA hlocalEq using hlocal
  let regular : ℂ → ℂ := fun z => logDeriv F z * K z - ∑ p ∈ S, r p / (z - p)
  let G : ℂ → ℂ := fun z =>
    if hz : z ∈ S then localPart z hz z - ∑ p ∈ S.erase z, r p / (z - p) else regular z
  refine ⟨G, ?_, ?_⟩
  · intro z hz
    by_cases hzS : z ∈ S
    · have havoid : ∀ᶠ t in 𝓝 z, t ∉ S.erase z :=
        (S.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
      have heq : ∀ᶠ t in 𝓝 z, t ≠ z →
          logDeriv F t * K t - r z / (t - z) = localPart z hzS t := by
        simpa using (eventually_nhdsWithin_iff.mp (hlocalEq z hzS))
      have hG : G =ᶠ[𝓝 z] fun t =>
          localPart z hzS t - ∑ p ∈ S.erase z, r p / (t - p) := by
        filter_upwards [havoid, heq] with t ht hEq
        by_cases htz : t = z
        · subst t
          simp only [G, dite_eq_left hzS]
        · have htS : t ∉ S := fun h => ht (Finset.mem_erase.mpr ⟨htz, h⟩)
          simp only [G, dite_eq_right htS, regular]
          rw [← Finset.sum_erase_add S (fun p => r p / (t - p)) hzS, ← hEq htz]
          ring
      have hA : AnalyticAt ℂ (fun t => ∑ p ∈ S.erase z, r p / (t - p)) z :=
        (S.erase z).analyticAt_fun_sum fun p hp =>
          analyticAt_principal_term (r p) p z (Finset.ne_of_mem_erase hp).symm
      exact ((hlocalA z hzS).sub hA).congr hG.symm
    · have havoid : ∀ᶠ t in 𝓝 z, t ∉ S :=
        S.finite_toSet.isClosed.isOpen_compl.mem_nhds hzS
      have hG : G =ᶠ[𝓝 z] regular := by
        filter_upwards [havoid] with t ht
        simp only [G, dite_eq_right ht]
      have hFz : F z ≠ 0 := fun hzF => hzS (hzeros z hz hzF)
      have hsum : AnalyticAt ℂ (fun t => ∑ p ∈ S, r p / (t - p)) z :=
        S.analyticAt_fun_sum fun p hp =>
          analyticAt_principal_term (r p) p z (fun h => hzS (h.symm ▸ hp))
      exact (((analyticAt_logDeriv_of_ne_zero (hF z hz) hFz).mul (hK z hz)).sub hsum).congr
        hG.symm
  · intro z hz
    have hzS : z ∉ S := hz.2
    change logDeriv F z * K z = G z + ∑ p ∈ S, r p / (z - p)
    simp only [G, dite_eq_right hzS, regular, sub_add_cancel]

end Goldbach

open Complex Filter Set MeasureTheory
open scoped BigOperators Interval Topology

namespace Goldbach

/-- Finite contour identity for the weighted logarithmic derivative with the
principal pole at one restored explicitly. -/
theorem rectBoundaryIntegral_neg_logDeriv_add_pole_mul
    {a b c d : ℝ} (F K : ℂ → ℂ) (S : Finset ℂ) (δ : ℂ)
    (ha : a < 1) (hb : 1 < b) (hc : c < 0) (hd : 0 < d)
    (hF : AnalyticOnNhd ℂ F (Icc a b ×ℂ Icc c d))
    (hK : AnalyticOnNhd ℂ K (Icc a b ×ℂ Icc c d))
    (hzeros : ∀ z ∈ Icc a b ×ℂ Icc c d, F z = 0 ↔ z ∈ S)
    (hinterior : ∀ p ∈ S, a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d)
    (horder : ∀ p ∈ S, analyticOrderAt F p ≠ ⊤) (hF1 : F 1 ≠ 0) :
    rectBoundaryIntegral (fun z => (-logDeriv F z + δ / (z - 1)) * K z) a b c d =
      (2 * (Real.pi : ℂ) * I) * (δ * K 1 - ∑ p ∈ S, (analyticOrderNatAt F p : ℂ) * K p) := by
  classical
  let U := Icc a b ×ℂ Icc c d
  let T := insert (1 : ℂ) S
  let r : ℂ → ℂ := fun p => (analyticOrderNatAt F p : ℂ) * K p
  let coeff : ℂ → ℂ := fun p => if p = 1 then δ * K 1 else -r p
  have h1U : (1 : ℂ) ∈ U := by
    exact mem_reProdIm.mpr ⟨by simpa only [one_re] using Set.mem_Icc.mpr ⟨ha.le, hb.le⟩,
      by simpa only [one_im] using Set.mem_Icc.mpr ⟨hc.le, hd.le⟩⟩
  have h1S : (1 : ℂ) ∉ S := fun h => hF1 ((hzeros 1 h1U).mpr h)
  have hSU : (S : Set ℂ) ⊆ U := by
    intro p hp
    obtain ⟨hpa, hpb, hpc, hpd⟩ := hinterior p hp
    exact mem_reProdIm.mpr ⟨⟨hpa.le, hpb.le⟩, ⟨hpc.le, hpd.le⟩⟩
  have hT : ∀ p ∈ T, a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · simpa only [one_re, one_im] using And.intro ha (And.intro hb (And.intro hc hd))
    · exact hinterior p hp
  have hcoeff1 : coeff 1 = δ * K 1 := ite_eq_left rfl
  have hcoeff (p : ℂ) (hp : p ∈ S) : coeff p = -r p := by
    have hp1 : p ≠ (1 : ℂ) := fun heq => h1S (heq ▸ hp)
    exact ite_eq_right hp1
  have hsum (z : ℂ) :
      (∑ p ∈ T, coeff p / (z - p)) =
        δ * K 1 / (z - 1) - ∑ p ∈ S, r p / (z - p) := by
    have hsumS : (∑ p ∈ S, coeff p / (z - p)) = -(∑ p ∈ S, r p / (z - p)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p hp => by rw [hcoeff p hp, neg_div]
    change (∑ p ∈ insert (1 : ℂ) S, coeff p / (z - p)) = _
    rw [Finset.sum_insert h1S, hcoeff1, hsumS]
    exact (sub_eq_add_neg _ _).symm
  have hsum_coeff : (∑ p ∈ T, coeff p) = δ * K 1 - ∑ p ∈ S, r p := by
    have hsumS : (∑ p ∈ S, coeff p) = -(∑ p ∈ S, r p) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl hcoeff
    change (∑ p ∈ insert (1 : ℂ) S, coeff p) = _
    rw [Finset.sum_insert h1S, hcoeff1, hsumS, sub_eq_add_neg]
  obtain ⟨G, hG, hG_eq⟩ := logDeriv_mul_exists_analytic_remainder S hSU hF hK
    (fun z hz => (hzeros z hz).mp) horder
  let J : ℂ → ℂ := fun z => -G z + δ * dslope K 1 z
  have hJ : AnalyticOnNhd ℂ J U := by
    intro z hz
    exact (hG z hz).neg.add (analyticAt_const.mul ((hK z hz).dslope 1))
  have hJ_diff : ∀ z ∈ (Ioo a b ×ℂ Ioo c d) \ (T : Set ℂ), DifferentiableAt ℂ J z := by
    intro z hz
    obtain ⟨hr, hi⟩ := mem_reProdIm.mp hz.1
    exact (hJ z (mem_reProdIm.mpr ⟨Ioo_subset_Icc_self hr, Ioo_subset_Icc_self hi⟩)).differentiableAt
  have hEq : EqOn (fun z => (-logDeriv F z + δ / (z - 1)) * K z)
      (fun z => J z + ∑ p ∈ T, coeff p / (z - p)) (U \ (T : Set ℂ)) := by
    intro z hz
    have hzT : z ∉ T := hz.2
    have hzS : z ∉ S := fun h => hzT (Finset.mem_insert_of_mem h)
    have hz1 : z ≠ (1 : ℂ) := fun h => hzT (Finset.mem_insert.mpr (Or.inl h))
    have hGK := hG_eq ⟨hz.1, hzS⟩
    change logDeriv F z * K z = G z + ∑ p ∈ S, r p / (z - p) at hGK
    have hds : dslope K 1 z = (K z - K 1) / (z - 1) := by
      apply (eq_div_iff (sub_ne_zero.mpr hz1)).mpr
      simpa only [smul_eq_mul, mul_comm] using sub_smul_dslope K 1 z
    change (-logDeriv F z + δ / (z - 1)) * K z =
      (-G z + δ * dslope K 1 z) + ∑ p ∈ T, coeff p / (z - p)
    rw [hsum, hds]
    calc
      _ = -(logDeriv F z * K z) + δ / (z - 1) * K z := by ring
      _ = _ := by rw [hGK]; ring
  rw [rectBoundaryIntegral_eq_sum_residues (ha.le.trans hb.le) (hc.le.trans hd.le)
    _ J T coeff hT hJ.continuousOn hJ_diff hEq, hsum_coeff]

/-- Solve a rectangular contour identity for its right vertical integral. -/
theorem right_vertical_integral_of_rect {f : ℂ → ℂ} {a b c d : ℝ} {R : ℂ}
    (h : rectBoundaryIntegral f a b c d = 2 * (Real.pi : ℂ) * I * R) :
    (∫ y : ℝ in c..d, f (b + y * I)) =
      (∫ y : ℝ in c..d, f (a + y * I)) + 2 * (Real.pi : ℂ) * R +
        I * ((∫ x : ℝ in a..b, f (x + c * I)) - ∫ x : ℝ in a..b, f (x + d * I)) := by
  unfold rectBoundaryIntegral at h
  set bottom := (∫ x : ℝ in a..b, f (x + c * I))
  set top := (∫ x : ℝ in a..b, f (x + d * I))
  set left := (∫ y : ℝ in c..d, f (a + y * I))
  set right := (∫ y : ℝ in c..d, f (b + y * I))
  calc
    right = left - I * (bottom - top + I * right - I * left) + I * (bottom - top) := by
      ring_nf
      simp only [I_sq]
      ring
    _ = _ := by
      rw [h]
      ring_nf
      simp only [I_sq]
      ring

end Goldbach
end PEqualNP.Outside


namespace PEqualNP.Outside

open Finset MeasureTheory
open scoped Interval

namespace TotientCutoffWeight

private theorem product_ratio_le (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    ∏ p ∈ s, (p : ℝ) / ((p : ℝ) - 1) ≤ (s.card : ℝ) + 1 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert p s hlt ih =>
    have hp := hs p (mem_insert_self _ _)
    have hs' (q : ℕ) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    have hp' : p ∉ s := fun h => (lt_irrefl p) (hlt p h)
    have hsubset : s ⊆ Ico 2 p := fun q hq => mem_Ico.mpr ⟨(hs' q hq).two_le, hlt q hq⟩
    have hcard : s.card ≤ p - 2 := by simpa using card_le_card hsubset
    have hp2 := hp.two_le
    have hpcard : (s.card : ℝ) + 2 ≤ p := by
      exact_mod_cast (show s.card + 2 ≤ p by omega)
    have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hden : 0 < (p : ℝ) - 1 := sub_pos.mpr hpR
    rw [prod_insert hp', card_insert_of_notMem hp', Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ ((p : ℝ) / ((p : ℝ) - 1)) * ((s.card : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (ih hs') (by positivity)
      _ ≤ (s.card : ℝ) + 1 + 1 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]
        nlinarith

/-- Elementary logarithmic upper bound for the reciprocal Euler-product factor. -/
theorem div_totient_le (q : ℕ) (hq : 0 < q) :
    (q : ℝ) / q.totient ≤ (Nat.log 2 q : ℝ) + 1 := by
  have htot : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hproduct :
      (q : ℝ) / q.totient = ∏ p ∈ q.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
    have h := congrArg (fun k : ℕ => (k : ℝ)) (Nat.totient_mul_prod_primeFactors q)
    push_cast at h
    have hcast (p : ℕ) (hp : p ∈ q.primeFactors) :
        (↑(p - 1) : ℝ) = (p : ℝ) - 1 :=
      Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le
    rw [Finset.prod_congr rfl hcast] at h
    rw [Finset.prod_div_distrib]
    have hden : 0 < ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
      apply prod_pos
      intro p hp
      exact sub_pos.mpr (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt)
    apply (div_eq_div_iff htot.ne' hden.ne').2
    rwa [mul_comm _ (q.totient : ℝ), eq_comm]
  have hpow : 2 ^ q.primeFactors.card ≤ q := calc
    _ = ∏ p ∈ q.primeFactors, (2 : ℕ) := by simp
    _ ≤ ∏ p ∈ q.primeFactors, p :=
      Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ q := Nat.le_of_dvd hq (q.prod_primeFactors_dvd)
  have hcard : q.primeFactors.card ≤ Nat.log 2 q := Nat.le_log_of_pow_le (by decide) hpow
  rw [hproduct]
  exact (product_ratio_le _ fun _ => Nat.prime_of_mem_primeFactors).trans
    (by exact_mod_cast Nat.add_le_add_right hcard 1)

/-- The total weight of the local models through denominator `U` is at most logarithmic
times the harmonic sum. -/
theorem sum_inv_totient_le (U : ℕ) :
    ∑ q ∈ Icc 1 U, (1 : ℝ) / q.totient ≤
      ((Nat.log 2 U : ℝ) + 1) * (1 + Real.log (U : ℝ)) := by
  have hharmonic := harmonic_le_one_add_log U
  have hsum : ∑ q ∈ Icc 1 U, (1 : ℝ) / q ≤ 1 + Real.log (U : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hharmonic
    simpa only [Rat.cast_inv, Rat.cast_natCast, one_div] using hharmonic
  calc
    _ ≤ ∑ q ∈ Icc 1 U, ((Nat.log 2 U : ℝ) + 1) * ((1 : ℝ) / q) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hqNat := Finset.mem_Icc.mp hq
      have hqR : (0 : ℝ) < q := by exact_mod_cast hqNat.1
      have hlog : (Nat.log 2 q : ℝ) ≤ Nat.log 2 U := by
        exact_mod_cast Nat.log_mono_right (b := 2) hqNat.2
      calc
        _ = ((q : ℝ) / q.totient) * ((1 : ℝ) / q) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((div_totient_le q hqNat.1).trans (add_le_add hlog le_rfl)) (by positivity)
    _ = ((Nat.log 2 U : ℝ) + 1) * (∑ q ∈ Icc 1 U, (1 : ℝ) / q) :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

end TotientCutoffWeight

namespace PintzSkirtEnclosure

open Filter Set Asymptotics
open scoped Topology

noncomputable def cutoff (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊

def narrow (n : ℕ) : ℕ := (Nat.log 2 (n + 2)) ^ 2

noncomputable def wide (n : ℕ) : ℕ := 256 * cutoff n * narrow n

noncomputable def pintzLevel (n : ℕ) : ℝ := (n : ℝ) ^ (3 / 8 : ℝ)

private theorem eventually_log_budget (a : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1) :
    ∀ᶠ n : ℕ in atTop, (256 : ℝ) * narrow n ≤ (n : ℝ) ^ a := by
  have htranslate : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop := by
    exact tendsto_atTop_mono' atTop (Eventually.of_forall fun _ => by norm_num)
      tendsto_natCast_atTop_atTop
  have hlog :=
    (isLittleO_log_rpow_rpow_atTop 2 ha).comp_tendsto htranslate
  have hlogb : (fun n : ℕ => (Real.logb 2 ((n : ℝ) + 2)) ^ 2) =o[atTop]
      (fun n : ℕ => ((n : ℝ) + 2) ^ a) := by
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    convert hlog.const_mul_left ((Real.log 2)⁻¹ ^ 2) using 1
    · ext n
      simp only [Function.comp_apply]
      rw [← Real.log_div_log]
      field_simp [hlog2]
      rw [Real.rpow_two]
    · rfl
  have hratio := hlogb.tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop (2 : ℕ),
      hratio.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 512))]
      with n hn hs
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogpos : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hdiv : (Real.logb 2 ((n : ℝ) + 2)) ^ 2 /
      ((n : ℝ) + 2) ^ a < 1 / 512 := by
    simpa [Pi.div_apply] using hs
  have hpow : ((n : ℝ) + 2) ^ a ≤ 2 * (n : ℝ) ^ a := by
    calc
      _ ≤ (2 * (n : ℝ)) ^ a :=
        Real.rpow_le_rpow (by positivity) (by linarith) ha.le
      _ = (2 : ℝ) ^ a * (n : ℝ) ^ a :=
        Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
            ha₁)
  have hsmall := (div_lt_iff₀ (by positivity : 0 < ((n : ℝ) + 2) ^ a)).mp hdiv
  have hnatlog : (Nat.log 2 (n + 2) : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
    exact_mod_cast Real.natLog_le_logb (n + 2) 2
  have hlog2 := sq_le_sq₀ (by positivity : 0 ≤ (Nat.log 2 (n + 2) : ℝ)) hlogpos
  have hsquare := hlog2.mpr hnatlog
  unfold narrow
  push_cast
  linarith only [hsmall, hpow, hsquare]

theorem eventually_scale_le_at (p : ℝ) (hp : 1 / 3 < p) (hp₁ : p ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
      (cutoff n : ℝ) ≤ (n : ℝ) ^ p ∧ (wide n : ℝ) ≤ (n : ℝ) ^ p := by
  filter_upwards [eventually_log_budget (p - 1 / 3) (by linarith) (by linarith),
    eventually_ge_atTop (1 : ℕ)] with n hQ hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hU : (cutoff n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  refine ⟨hU.trans (Real.rpow_le_rpow_of_exponent_le hnR hp.le), ?_⟩
  calc
    (wide n : ℝ) = (cutoff n : ℝ) * (256 * (narrow n : ℝ)) := by
      simp only [wide, Nat.cast_mul, Nat.cast_ofNat]
      ring
    _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (p - 1 / 3) :=
      mul_le_mul hU hQ (by positivity) (by positivity)
    _ = (n : ℝ) ^ p := by
      rw [← Real.rpow_add (by linarith : (0 : ℝ) < n)]
      congr 1
      ring

theorem eventually_scale_le : ∀ᶠ n : ℕ in atTop,
    (cutoff n : ℝ) ≤ pintzLevel n ∧ (wide n : ℝ) ≤ pintzLevel n :=
  eventually_scale_le_at (3 / 8) (by norm_num) (by norm_num)

/-- The actual widths fit inside a fixed exponent level strictly below Pintz's upper limit. -/
theorem eventually_arc_containment : ∀ᶠ n : ℕ in atTop,
    ∀ q : ℕ, 1 ≤ q → q ≤ cutoff n →
      (q : ℝ) ≤ pintzLevel n ∧
      (wide n : ℝ) / ((q : ℝ) * n) ≤ pintzLevel n / ((q : ℝ) * n) := by
  filter_upwards [eventually_scale_le, eventually_ge_atTop (1 : ℕ)] with n hs hn q hq hU
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨(by exact_mod_cast hU : (q : ℝ) ≤ cutoff n).trans hs.1,
    div_le_div_of_nonneg_right hs.2 (mul_nonneg (by linarith) (by linarith))⟩

end PintzSkirtEnclosure

namespace PintzDensityExponent

/-- For a modulus cutoff of exponent `17/48`, the classical density exponent
suffices through the complete zero band beyond distance `1/14` from one. -/
theorem margins {h : ℝ} (h₀ : 1 / 14 ≤ h) (h₁ : h ≤ 1 / 2) :
    0 ≤ 3 * h / (1 + h) ∧ 3 * h / (1 + h) ≤ 1 ∧
      (2 * (17 / 48)) * (3 * h / (1 + h)) - 2 * h ≤ -(1 / 840) := by
  have hh : 0 < h := by linarith
  have hden : 0 < 1 + h := by positivity
  refine ⟨by positivity, (div_le_iff₀ hden).2 (by linarith), ?_⟩
  have hquot : (17 / 8 : ℝ) / (1 + h) ≤ 119 / 60 := by
    apply (div_le_iff₀ hden).2
    linarith
  calc
    _ = h * ((17 / 8 : ℝ) / (1 + h) - 2) := by ring
    _ ≤ h * (119 / 60 - 2) := mul_le_mul_of_nonneg_left (sub_le_sub_right hquot _) hh.le
    _ ≤ _ := by linarith

/-- Absorb the classical density bound for a single conductor/height band into a
fixed power saving before counting the logarithmically many bands. `K` can
include logarithmic factors from the density theorem. -/
theorem band_le {X R M h K count : ℝ}
    (hX : 1 ≤ X) (hR : 0 ≤ R) (hP : R ≤ X ^ (17 / 48 : ℝ)) (hM : 1 ≤ M)
    (h₀ : 1 / 14 ≤ h) (h₁ : h ≤ 1 / 2) (hK : 0 ≤ K)
    (hCount : count ≤ K * (R * X ^ (17 / 48 : ℝ) * M) ^ (3 * h / (1 + h))) :
    X * M⁻¹ * count * X ^ (-2 * h) ≤ K * X ^ (839 / 840 : ℝ) := by
  let d := 3 * h / (1 + h)
  obtain ⟨hd, hd₁, hmargin⟩ := margins h₀ h₁
  have hXp : 0 < X := by linarith
  have hMp : 0 < M := by linarith
  have hXpow : 0 ≤ X ^ (17 / 48 : ℝ) := by positivity
  have hPow : (R * X ^ (17 / 48 : ℝ) * M) ^ d ≤
      X ^ ((2 * (17 / 48)) * d) * M ^ d := calc
    _ ≤ (X ^ (17 / 48 : ℝ) * X ^ (17 / 48 : ℝ) * M) ^ d := by
      exact Real.rpow_le_rpow (by positivity) (by gcongr) hd
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_add hXp,
        ← Real.rpow_mul hXp.le]
      norm_num
  have hMpow : M ^ d ≤ M := by
    simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hM hd₁)
  have hCount' : count ≤ K * (X ^ ((2 * (17 / 48)) * d) * M) :=
    hCount.trans (mul_le_mul_of_nonneg_left
      (hPow.trans (mul_le_mul_of_nonneg_left hMpow (by positivity))) hK)
  calc
    _ ≤ X * M⁻¹ * (K * (X ^ ((2 * (17 / 48)) * d) * M)) * X ^ (-2 * h) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hCount' (by positivity)
    _ = K * (X ^ (1 : ℝ) * X ^ ((2 * (17 / 48)) * d) * X ^ (-2 * h)) := by
      rw [Real.rpow_one]
      field_simp
    _ ≤ _ := by
      rw [← Real.rpow_add hXp, ← Real.rpow_add hXp]
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX ?_) hK
      change (2 * (17 / 48)) * d - 2 * h ≤ -(1 / 840) at hmargin
      linarith

/-- Ordinary zero counting handles the deep band `h ≥ 2/5`, where the
Montgomery density theorem's side condition need not hold. -/
theorem deep_band_le {X R M h K count : ℝ}
    (hX : 1 ≤ X) (hR : R ≤ X ^ (17 / 48 : ℝ)) (hM : 1 ≤ M)
    (h₀ : 2 / 5 ≤ h) (hK : 0 ≤ K)
    (hCount : count ≤ K * (R * X ^ (17 / 48 : ℝ) * M)) :
    X * M⁻¹ * count * X ^ (-2 * h) ≤ K * X ^ (109 / 120 : ℝ) := by
  have hXp : 0 < X := by linarith
  have hMp : 0 < M := by linarith
  calc
    _ ≤ X * M⁻¹ * (K * (R * X ^ (17 / 48 : ℝ) * M)) * X ^ (-2 * h) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hCount (by positivity)
    _ = K * R * (X ^ (1 : ℝ) * X ^ (17 / 48 : ℝ) * X ^ (-2 * h)) := by
      rw [Real.rpow_one]
      field_simp
    _ ≤ K * X ^ (17 / 48 : ℝ) *
        (X ^ (1 : ℝ) * X ^ (17 / 48 : ℝ) * X ^ (-2 * h)) := by
      gcongr
    _ = K * X ^ ((17 / 48) + (1 + 17 / 48 - 2 * h) : ℝ) := by
      rw [← Real.rpow_add hXp, ← Real.rpow_add hXp, mul_assoc K, ← Real.rpow_add hXp]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) hK

end PintzDensityExponent

namespace PintzVarianceBudgetBridge

/-- Eventually, one logarithm is dominated by any fixed positive power. -/
theorem eventually_one_add_log_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, 1 + Real.log x ≤ x ^ δ := by
  have hlog : ∀ᶠ x : ℝ in atTop,
      ‖Real.log x‖ ≤ (1 / 2 : ℝ) * ‖x ^ δ‖ :=
    (isLittleO_log_rpow_atTop hδ).bound (by norm_num)
  have hpow : ∀ᶠ x : ℝ in atTop, 2 ≤ x ^ δ := by
    exact ((tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop (2 : ℝ)))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlog, hpow] with x hx hlogx hpowx
  have hx0 : 0 ≤ x := by linarith
  have hlogx' : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [Real.norm_eq_abs, abs_of_nonneg hlogx', Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hx0 δ)] at hlogx
  linarith

/-- Any fixed power of `1 + log x` is absorbed by an arbitrarily small positive
power of `x`. -/
theorem eventually_log_pow_le_rpow (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, (1 + Real.log x) ^ k ≤ x ^ δ := by
  let d : ℝ := δ / (k + 1 : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hbase := eventually_one_add_log_le_rpow hd
  filter_upwards [eventually_ge_atTop (1 : ℝ), hbase] with x hx hbase
  have hx0 : 0 < x := by linarith
  have hlog : 0 ≤ 1 + Real.log x := by
    have := Real.log_nonneg hx
    linarith
  have hpow : (1 + Real.log x) ^ k ≤ (x ^ d) ^ k := by
    exact pow_le_pow_left₀ hlog hbase k
  calc
    (1 + Real.log x) ^ k ≤ (x ^ d) ^ k := hpow
    _ = x ^ (d * k) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    _ ≤ x ^ δ := Real.rpow_le_rpow_of_exponent_le hx (by
      dsimp [d]
      have hk : (k : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.le_succ k
      have hden : 0 < (k + 1 : ℝ) := by positivity
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hden).2 (by nlinarith))

/-- Any fixed logarithmic factor can be absorbed into a strict power gap. -/
theorem eventually_log_power_mul_rpow_le {a b : ℝ} (hab : a < b) (k : ℕ) :
    ∀ᶠ X : ℝ in atTop,
      (1 + Real.log X) ^ k * X ^ a ≤ X ^ b := by
  let δ := b - a
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hLog := eventually_log_pow_le_rpow k hδ
  filter_upwards [eventually_ge_atTop (1 : ℝ), hLog] with X hX hL
  have hXP : 0 < X := by linarith
  calc
    (1 + Real.log X) ^ k * X ^ a ≤ X ^ δ * X ^ a :=
      mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hXP.le _)
    _ = X ^ (δ + a) := by rw [← Real.rpow_add hXP]
    _ = X ^ b := by congr 1; dsimp [δ]; ring

/-- Sum a finite family of dyadic zero-band budgets. -/
theorem finite_band_sum_le {ι : Type*} [DecidableEq ι]
    (X C D : ℝ) (I : Finset ι) (f : ι → ℝ)
    (hX : 1 ≤ X) (_hC : 0 ≤ C) (_hD : 0 ≤ D)
    (hcard : (I.card : ℝ) ≤ C * (1 + Real.log X) ^ 3)
    (hband : ∀ i ∈ I, f i ≤ D * (1 + Real.log X) ^ 9 * X ^ (839 / 840 : ℝ)) :
    ∑ i ∈ I, f i ≤ C * D * (1 + Real.log X) ^ 12 * X ^ (839 / 840 : ℝ) := by
  have hL : 0 ≤ 1 + Real.log X := by
    have := Real.log_nonneg hX
    linarith
  have hXpow : 0 ≤ X ^ (839 / 840 : ℝ) := by positivity
  calc
    _ ≤ ∑ i ∈ I, D * (1 + Real.log X) ^ 9 * X ^ (839 / 840 : ℝ) :=
      Finset.sum_le_sum fun i hi => hband i hi
    _ = (I.card : ℝ) * (D * (1 + Real.log X) ^ 9 * X ^ (839 / 840 : ℝ)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ C * (1 + Real.log X) ^ 3 *
          (D * (1 + Real.log X) ^ 9 * X ^ (839 / 840 : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = C * D * (1 + Real.log X) ^ 12 * X ^ (839 / 840 : ℝ) := by ring

/-- Absorb the twelve logarithmic factors into the small gap to `1679/1680`. -/
theorem eventually_log12_power_budget (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ X : ℝ in atTop,
      C * (1 + Real.log X) ^ 12 * X ^ (839 / 840 : ℝ) ≤
        C * X ^ (1679 / 1680 : ℝ) := by
  have hlog := eventually_log_pow_le_rpow 12 (by norm_num : (0 : ℝ) < 1 / 1680)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlog] with X hX hL
  have hXP : 0 ≤ X ^ (839 / 840 : ℝ) := by positivity
  calc
    _ ≤ C * X ^ (1 / 1680 : ℝ) * X ^ (839 / 840 : ℝ) := by
      have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL hXP) hC
      simpa [mul_assoc] using h
    _ = C * (X ^ (1 / 1680 : ℝ) * X ^ (839 / 840 : ℝ)) := by ring
    _ = C * X ^ (1679 / 1680 : ℝ) := by
      rw [← Real.rpow_add (by linarith : 0 < X)]
      congr 1
      norm_num

/-- Logarithmically many zero bands with Montgomery budgets still give a fixed
power saving. -/
theorem eventually_sum_dyadic_bands_power {ι : Type*} [DecidableEq ι]
    (I : ℝ → Finset ι) (f : ℝ → ι → ℝ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hCount : ∀ᶠ X : ℝ in atTop,
      ((I X).card : ℝ) ≤ A * (1 + Real.log X) ^ 3)
    (hBand : ∀ᶠ X : ℝ in atTop, ∀ i ∈ I X,
      f X i ≤ B * (1 + Real.log X) ^ 9 * X ^ (839 / 840 : ℝ)) :
    ∀ᶠ X : ℝ in atTop,
      (∑ i ∈ I X, f X i) ≤ (A * B) * X ^ (1679 / 1680 : ℝ) := by
  have hBudget := eventually_log12_power_budget (A * B) (mul_nonneg hA hB)
  filter_upwards [hCount, hBand, eventually_ge_atTop (1 : ℝ), hBudget]
    with X hcard hband hX hlog
  calc
    (∑ i ∈ I X, f X i) ≤
        A * B * (1 + Real.log X) ^ 12 * X ^ (839 / 840 : ℝ) := by
      exact finite_band_sum_le X A B (I X) (f X) hX hA hB hcard hband
    _ ≤ A * B * X ^ (1679 / 1680 : ℝ) := hlog

/-- A logarithmic family of dyadic bands still gives the same power saving
for any fixed logarithmic exponent in each band's budget. -/
theorem finite_band_sum_le_log {ι : Type*} [DecidableEq ι]
    (X C D : ℝ) (k : ℕ) (I : Finset ι) (f : ι → ℝ)
    (hX : 1 ≤ X) (_hC : 0 ≤ C) (_hD : 0 ≤ D)
    (hcard : (I.card : ℝ) ≤ C * (1 + Real.log X) ^ 3)
    (hband : ∀ i ∈ I,
      f i ≤ D * (1 + Real.log X) ^ k * X ^ (839 / 840 : ℝ)) :
    ∑ i ∈ I, f i ≤
      C * D * (1 + Real.log X) ^ (k + 3) * X ^ (839 / 840 : ℝ) := by
  have hL : 0 ≤ 1 + Real.log X := by
    have := Real.log_nonneg hX
    linarith
  have hXpow : 0 ≤ X ^ (839 / 840 : ℝ) := by positivity
  calc
    _ ≤ ∑ i ∈ I, D * (1 + Real.log X) ^ k * X ^ (839 / 840 : ℝ) :=
      Finset.sum_le_sum fun i hi => hband i hi
    _ = (I.card : ℝ) * (D * (1 + Real.log X) ^ k *
          X ^ (839 / 840 : ℝ)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ C * (1 + Real.log X) ^ 3 *
          (D * (1 + Real.log X) ^ k * X ^ (839 / 840 : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = C * D * (1 + Real.log X) ^ (k + 3) *
          X ^ (839 / 840 : ℝ) := by rw [pow_add]; ring

/-- The dyadic-band saving is uniform over every fixed logarithmic loss. -/
theorem eventually_sum_dyadic_bands_power_log {ι : Type*} [DecidableEq ι]
    (I : ℝ → Finset ι) (f : ℝ → ι → ℝ) (A B : ℝ) (k : ℕ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hCount : ∀ᶠ X : ℝ in atTop,
      ((I X).card : ℝ) ≤ A * (1 + Real.log X) ^ 3)
    (hBand : ∀ᶠ X : ℝ in atTop, ∀ i ∈ I X,
      f X i ≤ B * (1 + Real.log X) ^ k * X ^ (839 / 840 : ℝ)) :
    ∀ᶠ X : ℝ in atTop,
      (∑ i ∈ I X, f X i) ≤ (A * B) * X ^ (1679 / 1680 : ℝ) := by
  have hAbsorb := eventually_log_power_mul_rpow_le
    (by norm_num : (839 / 840 : ℝ) < 1679 / 1680) (k + 3)
  filter_upwards [hCount, hBand, eventually_ge_atTop (1 : ℝ), hAbsorb]
    with X hcard hband hX hlog
  calc
    (∑ i ∈ I X, f X i) ≤
        A * B * (1 + Real.log X) ^ (k + 3) * X ^ (839 / 840 : ℝ) :=
      finite_band_sum_le_log X A B k (I X) (f X) hX hA hB hcard hband
    _ ≤ (A * B) * X ^ (1679 / 1680 : ℝ) := by
      calc
        _ = (A * B) * ((1 + Real.log X) ^ (k + 3) *
            X ^ (839 / 840 : ℝ)) := by ring
        _ ≤ (A * B) * X ^ (1679 / 1680 : ℝ) :=
          mul_le_mul_of_nonneg_left hlog (mul_nonneg hA hB)

/-- Finite Cauchy reduction for one Pintz conductor/height/real-part box.
The normalization `T * (R * Q) = X * M` is the one in (8.10). -/
theorem finite_bin_window_bound {ι : Type*} [DecidableEq ι]
    (F : Finset ι) (N : ι → ℝ) (X R Q M h T localFactor : ℝ)
    (hX : 0 < X) (hR : 0 < R) (hQ : 0 < Q) (hM : 0 < M)
    (hscale : T * (R * Q) = X * M)
    (hN : ∀ i ∈ F, 0 ≤ N i ∧ N i ≤ localFactor * T) :
    (R * Q) * (X ^ (-h) / M) ^ 2 * (∑ i ∈ F, (N i) ^ 2)
      ≤ localFactor * (X / M) * X ^ (-2 * h) * (∑ i ∈ F, N i) := by
  have hsum : (∑ i ∈ F, (N i) ^ 2) ≤
      (localFactor * T) * (∑ i ∈ F, N i) := by
    calc
      (∑ i ∈ F, (N i) ^ 2) ≤ ∑ i ∈ F, (localFactor * T) * N i := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hNi, hNiUpper⟩ := hN i hi
        calc
          (N i) ^ 2 = N i * N i := by ring
          _ ≤ (localFactor * T) * N i :=
            mul_le_mul_of_nonneg_right hNiUpper hNi
      _ = (localFactor * T) * (∑ i ∈ F, N i) := by rw [Finset.mul_sum]
  have hpow : (X ^ (-h) : ℝ) ^ 2 = X ^ (-2 * h) := by
    calc
      (X ^ (-h) : ℝ) ^ 2 = X ^ (-h) * X ^ (-h) := by ring
      _ = X ^ ((-h) + (-h)) := (Real.rpow_add hX (-h) (-h)).symm
      _ = X ^ (-2 * h) := by congr 1 <;> ring
  have hprod : R * Q * T = X * M := by
    calc
      R * Q * T = T * (R * Q) := by ring
      _ = X * M := hscale
  have hfactor : (R * Q) * (X ^ (-h) / M) ^ 2 * (localFactor * T)
      = localFactor * (X / M) * X ^ (-2 * h) := by
    rw [div_pow, hpow]
    field_simp [ne_of_gt hM]
    calc
      R * Q * localFactor * T = localFactor * (R * Q * T) := by ring
      _ = localFactor * (X * M) := by rw [hprod]
      _ = M * localFactor * X := by ring
  calc
    (R * Q) * (X ^ (-h) / M) ^ 2 * (∑ i ∈ F, (N i) ^ 2)
        ≤ (R * Q) * (X ^ (-h) / M) ^ 2 *
          ((localFactor * T) * (∑ i ∈ F, N i)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((R * Q) * (X ^ (-h) / M) ^ 2 * (localFactor * T)) *
          (∑ i ∈ F, N i) := by ring
    _ = localFactor * (X / M) * X ^ (-2 * h) * (∑ i ∈ F, N i) := by rw [hfactor]

/-- Combine one-character zero counts with Montgomery's density box bound.
The local logarithmic factor is kept explicit so the arbitrary-log band
aggregation above can absorb it together with the density theorem's losses. -/
theorem finite_bin_window_density_bound {ι : Type*} [DecidableEq ι]
    (F : Finset ι) (N : ι → ℝ) (X R Q M h T localFactor L K : ℝ)
    (hX : 1 ≤ X) (hR : 0 < R) (hQ : 0 < Q)
    (hP : R ≤ X ^ (17 / 48 : ℝ)) (hM : 1 ≤ M)
    (h₀ : 1 / 14 ≤ h) (h₁ : h ≤ 1 / 2)
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hlocal : 0 ≤ localFactor)
    (hlocalL : localFactor ≤ L)
    (hscale : T * (R * Q) = X * M)
    (hN : ∀ i ∈ F, 0 ≤ N i ∧ N i ≤ localFactor * T)
    (hDensity : (∑ i ∈ F, N i) ≤
      K * L ^ 10 * (R * X ^ (17 / 48 : ℝ) * M) ^ (3 * h / (1 + h))) :
    (R * Q) * (X ^ (-h) / M) ^ 2 * (∑ i ∈ F, (N i) ^ 2)
      ≤ K * L ^ 11 * X ^ (839 / 840 : ℝ) := by
  have hCount : (∑ i ∈ F, N i) ≤
      (K * L ^ 10) * (R * X ^ (17 / 48 : ℝ) * M) ^ (3 * h / (1 + h)) := by
    simpa [mul_assoc] using hDensity
  have hK' : 0 ≤ K * L ^ 10 := mul_nonneg hK (pow_nonneg hL 10)
  have hBand := PintzDensityExponent.band_le hX hR.le hP hM h₀ h₁ hK' hCount
  have hWindow := finite_bin_window_bound F N X R Q M h T localFactor
    (by linarith) hR hQ (by linarith) hscale hN
  have hXpow : 0 ≤ X ^ (839 / 840 : ℝ) := by positivity
  calc
    _ ≤ localFactor * (X / M) * X ^ (-2 * h) * (∑ i ∈ F, N i) := hWindow
    _ = localFactor * (X * M⁻¹ * (∑ i ∈ F, N i) * X ^ (-2 * h)) := by ring
    _ ≤ localFactor * ((K * L ^ 10) * X ^ (839 / 840 : ℝ)) :=
      mul_le_mul_of_nonneg_left hBand hlocal
    _ ≤ L * ((K * L ^ 10) * X ^ (839 / 840 : ℝ)) := by
      exact mul_le_mul_of_nonneg_right hlocalL
        (mul_nonneg (mul_nonneg hK (pow_nonneg hL 10)) hXpow)
    _ = K * L ^ 11 * X ^ (839 / 840 : ℝ) := by ring

/-- Deep real-part bands use the ordinary zero count instead of Montgomery's
density estimate. Their better exponent is retained here; it is no larger than
the common shallow-band exponent for `X ≥ 1`. -/
theorem finite_bin_window_deep_bound {ι : Type*} [DecidableEq ι]
    (F : Finset ι) (N : ι → ℝ) (X R Q M h T localFactor L K : ℝ)
    (hX : 1 ≤ X) (hR : 0 < R) (hQ : 0 < Q)
    (hP : R ≤ X ^ (17 / 48 : ℝ)) (hM : 1 ≤ M)
    (h₀ : 2 / 5 ≤ h)
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hlocal : 0 ≤ localFactor)
    (hlocalL : localFactor ≤ L)
    (hscale : T * (R * Q) = X * M)
    (hN : ∀ i ∈ F, 0 ≤ N i ∧ N i ≤ localFactor * T)
    (hCount : (∑ i ∈ F, N i) ≤
      K * L ^ 10 * (R * X ^ (17 / 48 : ℝ) * M)) :
    (R * Q) * (X ^ (-h) / M) ^ 2 * (∑ i ∈ F, (N i) ^ 2)
      ≤ K * L ^ 11 * X ^ (109 / 120 : ℝ) := by
  have hCount' : (∑ i ∈ F, N i) ≤
      (K * L ^ 10) * (R * X ^ (17 / 48 : ℝ) * M) := by
    simpa [mul_assoc] using hCount
  have hK' : 0 ≤ K * L ^ 10 := mul_nonneg hK (pow_nonneg hL 10)
  have hBand := PintzDensityExponent.deep_band_le hX hP hM h₀ hK' hCount'
  have hWindow := finite_bin_window_bound F N X R Q M h T localFactor
    (by linarith) hR hQ (by linarith) hscale hN
  have hXpow : 0 ≤ X ^ (109 / 120 : ℝ) := by positivity
  calc
    _ ≤ localFactor * (X / M) * X ^ (-2 * h) * (∑ i ∈ F, N i) := hWindow
    _ = localFactor * (X * M⁻¹ * (∑ i ∈ F, N i) * X ^ (-2 * h)) := by ring
    _ ≤ localFactor * ((K * L ^ 10) * X ^ (109 / 120 : ℝ)) :=
      mul_le_mul_of_nonneg_left hBand hlocal
    _ ≤ L * ((K * L ^ 10) * X ^ (109 / 120 : ℝ)) := by
      exact mul_le_mul_of_nonneg_right hlocalL
        (mul_nonneg (mul_nonneg hK (pow_nonneg hL 10)) hXpow)
    _ = K * L ^ 11 * X ^ (109 / 120 : ℝ) := by ring

end PintzVarianceBudgetBridge

namespace MediumSkirtTransfer


/-- Skirt variance after omitting the frequencies from zero through `m`. -/
noncomputable def truncatedVariance (n m : ℕ) : ℝ :=
  ∑ i ∈ indices n, ∫ t in cell n i,
    ‖(frontierS n frontierPrimeLogWeight t - frontierS m frontierPrimeLogWeight t) -
      (frontierMajorArcModel n i.1 i.2 t - frontierMajorArcModel m i.1 i.2 t)‖ ^ 2

private theorem continuous_model (n q a : ℕ) : Continuous (frontierMajorArcModel n q a) := by
  unfold frontierMajorArcModel GoldbachExplicitModeledMajor.kernel
    GoldbachExplicitModeledMajor.phase
  fun_prop

private theorem model_energy_le (m q a : ℕ) (hq : 0 < q) :
    (∫ t in (0 : ℝ)..1, ‖frontierMajorArcModel m q a t‖ ^ 2) ≤
      (m + 1 : ℝ) / (q.totient : ℝ) ^ 2 := by
  let K (t : ℝ) := ‖GoldbachExplicitModeledMajor.kernel m t‖ ^ 2
  have hPeriod : Function.Periodic K 1 := by
    intro t
    dsimp [K]
    rw [frontier_kernel_periodic m]
  have hK : (∫ t in (0 : ℝ)..1, K (t - (a : ℝ) / q)) = (m : ℝ) + 1 := by
    rw [intervalIntegral.integral_comp_sub_right, zero_sub, sub_eq_add_neg,
      add_comm (1 : ℝ), hPeriod.intervalIntegral_add_eq (-((a : ℝ) / q)) 0, zero_add]
    simpa [K, GoldbachExplicitModeledMajor.kernel,
      GoldbachExplicitModeledMajor.phase, frontierPoly, frontierPhase] using
        (frontier_parseval (m + 1) (fun _ => (1 : ℂ)))
  have hMoz : ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hCoef :
      ‖(ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)‖ ^ 2 ≤
        (1 : ℝ) / (q.totient : ℝ) ^ 2 := by
    rw [norm_div, Complex.norm_natCast, div_pow]
    exact div_le_div_of_nonneg_right (by nlinarith [norm_nonneg (ArithmeticFunction.moebius q : ℂ)])
      (by positivity)
  let z := (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)
  calc
    _ = ‖z‖ ^ 2 * ((m : ℝ) + 1) := by
      simp only [frontierMajorArcModel, norm_mul, mul_pow]
      change (∫ t in (0 : ℝ)..1, ‖z‖ ^ 2 * K (t - (a : ℝ) / q)) = _
      rw [intervalIntegral.integral_const_mul, hK]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hCoef (by positivity)).trans_eq (by ring)

private theorem numerator_count (q : ℕ) (hq : 1 < q) :
    ((range (q + 1)).filter (fun a => Nat.Coprime a q)).card = q.totient := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext a
  simp only [mem_filter, mem_range, Nat.lt_succ_iff, Nat.coprime_comm (n := q)]
  constructor
  · rintro ⟨ha, hcop⟩
    have hne : a ≠ q := by
      rintro rfl
      simp at hcop
      omega
    exact ⟨by omega, hcop⟩
  · rintro ⟨ha, hcop⟩
    exact ⟨ha.le, hcop⟩

private theorem norm_three_sq (a b c : ℂ) :
    ‖a + b - c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have habc : ‖a + b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  calc
    _ ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := by gcongr
    _ ≤ _ := by
      nlinarith only [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖),
        sq_nonneg (‖b‖ - ‖c‖)]

/-- The truncated error can be used in the full theorem, with only the
global energies of the omitted low frequencies as an additional cost. -/
theorem eventually_restore_cutoff_le :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 1 ≤ m →
      variance n ≤ 3 * (truncatedVariance n m +
        Real.log 4 * (m : ℝ) * (1 + Real.log m) +
        ((m : ℝ) + 1) *
          (((Nat.log 2 (frontierQ₁ n) : ℕ) : ℝ) + 1) *
          (1 + Real.log (frontierQ₁ n : ℝ))) := by
  classical
  filter_upwards [eventually_frontier_arcs_separated, frontierQ_eventually_ge 1,
    eventually_ge_atTop (1 : ℕ)] with n hgeo hQ hn m hm
  let S := frontierS n frontierPrimeLogWeight
  let L := frontierS m frontierPrimeLogWeight
  let M (i : Σ _ : ℕ, ℕ) := frontierMajorArcModel n i.1 i.2
  let N (i : Σ _ : ℕ, ℕ) := frontierMajorArcModel m i.1 i.2
  let A (i : Σ _ : ℕ, ℕ) (t : ℝ) := ‖(S t - L t) - (M i t - N i t)‖ ^ 2
  let B (t : ℝ) := ‖L t‖ ^ 2
  let C (i : Σ _ : ℕ, ℕ) (t : ℝ) := ‖N i t‖ ^ 2
  have hS := continuous_primeSum n
  have hL := continuous_primeSum m
  have hM (i : Σ _ : ℕ, ℕ) : Continuous (M i) := continuous_model n i.1 i.2
  have hN (i : Σ _ : ℕ, ℕ) : Continuous (N i) := continuous_model m i.1 i.2
  have hA (i) : Continuous (A i) := (((hS.sub hL).sub ((hM i).sub (hN i))).norm).pow 2
  have hB : Continuous B := hL.norm.pow 2
  have hC (i) : Continuous (C i) := (hN i).norm.pow 2
  have hsub := cell_subset n hn hQ hgeo.2.2
  have hdisj := cells_disjoint n hn hgeo.2.2
  have hBInt (i) (hi : i ∈ indices n) : IntegrableOn B (cell n i) volume :=
    (hB.intervalIntegrable 0 1).1.mono_set (hsub i hi)
  have hBsum : (∑ i ∈ indices n, ∫ t in cell n i, B t) ≤
      Real.log 4 * (m : ℝ) * (1 + Real.log m) := by
    have hSubset : (⋃ i ∈ indices n, cell n i) ⊆ Set.Ioc (0 : ℝ) 1 := by
      intro t ht
      simp only [Set.mem_iUnion] at ht
      obtain ⟨i, hi, ht⟩ := ht
      exact hsub i hi ht
    rw [← integral_biUnion_finset _ (fun i _ => cell_measurable n i) hdisj hBInt]
    apply le_trans _ (primeSum_energy_le m hm)
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact setIntegral_mono_set (hB.intervalIntegrable 0 1).1
      (Filter.Eventually.of_forall (fun _ => by positivity)) hSubset.eventuallySubset
  have hCbound (i) (hi : i ∈ indices n) :
      (∫ t in cell n i, C i t) ≤ ((m : ℝ) + 1) / (i.1.totient : ℝ) ^ 2 := by
    have hq : 0 < i.1 := (Nat.zero_le _).trans_lt (mem_indices.mp hi).1
    refine le_trans ?_ (model_energy_le m i.1 i.2 hq)
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact setIntegral_mono_set ((hC i).intervalIntegrable 0 1).1
      (Filter.Eventually.of_forall (fun _ => by positivity)) (hsub i hi).eventuallySubset
  have hCsum :
      (∑ i ∈ indices n, ∫ t in cell n i, C i t) ≤ ((m : ℝ) + 1) *
        (((Nat.log 2 (frontierQ₁ n) : ℕ) : ℝ) + 1) *
          (1 + Real.log (frontierQ₁ n : ℝ)) := by
    calc
      _ ≤ ∑ i ∈ indices n, ((m : ℝ) + 1) / (i.1.totient : ℝ) ^ 2 :=
        Finset.sum_le_sum hCbound
      _ = ((m : ℝ) + 1) * ∑ q ∈ Ioc (frontierQ n) (frontierQ₁ n), (1 : ℝ) / q.totient := by
        rw [indices, Finset.sum_sigma, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq' : 1 < q := hQ.trans_lt (mem_Ioc.mp hq).1
        have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
        simp only [Finset.sum_const, nsmul_eq_mul, numerator_count q hq']
        field_simp
      _ ≤ ((m : ℝ) + 1) * ∑ q ∈ Icc 1 (frontierQ₁ n), (1 : ℝ) / q.totient := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun _ _ _ => by positivity)) (by positivity)
        intro q hq
        exact mem_Icc.mpr ⟨hQ.trans (mem_Ioc.mp hq).1.le, (mem_Ioc.mp hq).2⟩
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (TotientCutoffWeight.sum_inv_totient_le _) (by positivity)
  have hLocal (i) (hi : i ∈ indices n) :
      (∫ t in cell n i, ‖S t - M i t‖ ^ 2) ≤ 3 *
        ((∫ t in cell n i, A i t) + (∫ t in cell n i, B t) + (∫ t in cell n i, C i t)) := by
    have hAi : IntegrableOn (A i) (cell n i) volume :=
      ((hA i).intervalIntegrable 0 1).1.mono_set (hsub i hi)
    have hCi : IntegrableOn (C i) (cell n i) volume :=
      ((hC i).intervalIntegrable 0 1).1.mono_set (hsub i hi)
    have hSum : (∫ t in cell n i, A i t) + (∫ t in cell n i, B t) +
        (∫ t in cell n i, C i t) = ∫ t in cell n i, ((A i + B) + C i) t := by
      calc
        _ = (∫ t in cell n i, (A i + B) t) + ∫ t in cell n i, C i t := by
          congr 1
          exact (integral_add hAi (hBInt i hi)).symm
        _ = _ := (integral_add (hAi.add (hBInt i hi)) hCi).symm
    rw [hSum, ← integral_const_mul]
    apply integral_mono ((((hS.sub (hM i)).norm.pow 2).intervalIntegrable 0 1).1.mono_set
      (hsub i hi)) (((hAi.add (hBInt i hi)).add hCi).const_mul 3)
    intro t
    change ‖S t - M i t‖ ^ 2 ≤ 3 * (A i t + B t + C i t)
    have heq : S t - M i t = ((S t - L t) - (M i t - N i t)) + L t - N i t := by ring
    rw [heq]
    exact norm_three_sq _ _ _
  change (∑ i ∈ indices n, ∫ t in cell n i, ‖S t - M i t‖ ^ 2) ≤ _
  calc
    _ ≤ ∑ i ∈ indices n, 3 *
        ((∫ t in cell n i, A i t) + (∫ t in cell n i, B t) + (∫ t in cell n i, C i t)) :=
      Finset.sum_le_sum hLocal
    _ = 3 * (truncatedVariance n m + (∑ i ∈ indices n, ∫ t in cell n i, B t) +
      (∑ i ∈ indices n, ∫ t in cell n i, C i t)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hBsum) hCsum) (by positivity)

private noncomputable def pintzRadius (n q : ℕ) : ℝ := (n : ℝ) ^ (17 / 48 : ℝ) / ((q : ℝ) * n)

private noncomputable def pintzCell (n q a : ℕ) : Set ℝ :=
  Set.Icc ((a : ℝ) / q - pintzRadius n q) ((a : ℝ) / q + pintzRadius n q)

/-- The total truncated variance on the centered arcs of Pintz with denominators
from two through `P = n^(17/48)`. -/
noncomputable def pintzVariance (n m : ℕ) : ℝ :=
  ∑ q ∈ Icc 2 ⌊(n : ℝ) ^ (17 / 48 : ℝ)⌋₊,
    ∑ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q),
      ∫ t in pintzCell n q a,
        ‖(frontierS n frontierPrimeLogWeight t - frontierS m frontierPrimeLogWeight t) -
          (frontierMajorArcModel n q a t - frontierMajorArcModel m q a t)‖ ^ 2

/-- A squared-error estimate on the larger arcs also controls the exact truncated skirt. -/
theorem eventually_truncatedVariance_le_pintz :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, truncatedVariance n m ≤ pintzVariance n m := by
  filter_upwards [PintzSkirtEnclosure.eventually_scale_le_at (17 / 48) (by norm_num) (by norm_num),
    frontierQ_eventually_ge 1]
    with n hScale hQ m
  let F (q a : ℕ) (t : ℝ) :=
    ‖(frontierS n frontierPrimeLogWeight t - frontierS m frontierPrimeLogWeight t) -
      (frontierMajorArcModel n q a t - frontierMajorArcModel m q a t)‖ ^ 2
  have hBand : Ioc (frontierQ n) (frontierQ₁ n) ⊆ Icc 2 ⌊(n : ℝ) ^ (17 / 48 : ℝ)⌋₊ := by
    intro q hq
    obtain ⟨hqL, hqU⟩ := mem_Ioc.mp hq
    have hqR : (q : ℝ) ≤ frontierQ₁ n := by exact_mod_cast hqU
    exact mem_Icc.mpr ⟨by omega, (Nat.le_floor_iff (by positivity)).2 (hqR.trans hScale.1)⟩
  rw [truncatedVariance, indices, Finset.sum_sigma]
  calc
    _ ≤ ∑ q ∈ Ioc (frontierQ n) (frontierQ₁ n),
        ∑ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q),
          ∫ t in pintzCell n q a, F q a t := by
      refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun a _ => ?_
      have hSub : cell n ⟨q, a⟩ ⊆ pintzCell n q a := by
        intro t ht
        have ht' : |t - (a : ℝ) / q| ≤ (frontierH n : ℝ) / ((q : ℝ) * n) := ht.2
        have hdist : |t - (a : ℝ) / q| ≤ pintzRadius n q :=
          ht'.trans (div_le_div_of_nonneg_right hScale.2 (by positivity))
        obtain ⟨hleft, hright⟩ := abs_le.mp hdist
        exact ⟨by linarith, by linarith⟩
      have hCont : Continuous (F q a) :=
        (((continuous_primeSum n).sub (continuous_primeSum m)).sub
          ((continuous_model n q a).sub (continuous_model m q a))).norm.pow 2
      exact setIntegral_mono_set (hCont.continuousOn.integrableOn_compact isCompact_Icc)
        (Filter.Eventually.of_forall (fun _ => by positivity)) hSub.eventuallySubset
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hBand (fun _ _ _ =>
      Finset.sum_nonneg fun _ _ =>
        integral_nonneg_of_ae (Filter.Eventually.of_forall (fun _ => by positivity)))

private noncomputable def pintzRadiusAt (n P q : ℕ) : ℝ :=
  (P : ℝ) / ((q : ℝ) * n)

private noncomputable def pintzCellAt (n P q a : ℕ) : Set ℝ :=
  Set.Icc ((a : ℝ) / q - pintzRadiusAt n P q)
    ((a : ℝ) / q + pintzRadiusAt n P q)

/-- The truncated variance on Pintz arcs with an explicit, externally selected
denominator parameter `P`. Keeping `P` explicit allows direct use of estimates
whose major-arc parameter is chosen in an interval, rather than fixed at its
largest admissible value. -/
noncomputable def pintzVarianceAt (n m P : ℕ) : ℝ :=
  ∑ q ∈ Icc 2 P,
    ∑ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q),
      ∫ t in pintzCellAt n P q a,
        ‖(frontierS n frontierPrimeLogWeight t - frontierS m frontierPrimeLogWeight t) -
          (frontierMajorArcModel n q a t - frontierMajorArcModel m q a t)‖ ^ 2

private noncomputable def pintzRadiusRealAt (n q : ℕ) (P : ℝ) : ℝ :=
  P / ((q : ℝ) * n)

private noncomputable def pintzCellRealAt (n q a : ℕ) (P : ℝ) : Set ℝ :=
  Set.Icc ((a : ℝ) / q - pintzRadiusRealAt n q P)
    ((a : ℝ) / q + pintzRadiusRealAt n q P)

/-- The same truncated error energy with Pintz's real-valued arc parameter.
Denominators are still natural numbers and are cut off at `floor P`. -/
noncomputable def pintzVarianceRealAt (n m : ℕ) (P : ℝ) : ℝ :=
  ∑ q ∈ Icc 2 ⌊P⌋₊,
    ∑ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q),
      ∫ t in pintzCellRealAt n q a P,
        ‖(frontierS n frontierPrimeLogWeight t - frontierS m frontierPrimeLogWeight t) -
          (frontierMajorArcModel n q a t - frontierMajorArcModel m q a t)‖ ^ 2

/-- Shrinking Pintz's real parameter to its natural floor only shrinks the
nonnegative arc energy. This lets the proof use the actual existential real
parameter from Pintz's theorem without changing its quantifiers. -/
theorem pintzVarianceAt_le_real (n m P : ℕ) (R : ℝ) (hn : 0 < n)
    (hPR : (P : ℝ) ≤ R) :
    pintzVarianceAt n m P ≤ pintzVarianceRealAt n m R := by
  have hR : 0 ≤ R := le_trans (Nat.cast_nonneg P) hPR
  have hPfloor : P ≤ ⌊R⌋₊ := (Nat.le_floor_iff hR).2 hPR
  have hBand : Icc 2 P ⊆ Icc 2 ⌊R⌋₊ := by
    intro q hq
    rcases mem_Icc.mp hq with ⟨h2, hqP⟩
    exact mem_Icc.mpr ⟨h2, hqP.trans hPfloor⟩
  let F (q a : ℕ) (t : ℝ) :=
    ‖(frontierS n frontierPrimeLogWeight t - frontierS m frontierPrimeLogWeight t) -
      (frontierMajorArcModel n q a t - frontierMajorArcModel m q a t)‖ ^ 2
  have hCont (q a : ℕ) : Continuous (F q a) :=
    (((continuous_primeSum n).sub (continuous_primeSum m)).sub
      ((continuous_model n q a).sub (continuous_model m q a))).norm.pow 2
  unfold pintzVarianceAt pintzVarianceRealAt
  change
    (∑ q ∈ Icc 2 P,
      ∑ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q),
        ∫ t in pintzCellAt n P q a, F q a t) ≤
    ∑ q ∈ Icc 2 ⌊R⌋₊,
      ∑ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q),
        ∫ t in pintzCellRealAt n q a R, F q a t
  calc
    _ ≤ ∑ q ∈ Icc 2 P,
        ∑ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q),
          ∫ t in pintzCellRealAt n q a R, F q a t := by
      refine Finset.sum_le_sum fun q hq => ?_
      refine Finset.sum_le_sum fun a ha => ?_
      have hqNat : 2 ≤ q := (mem_Icc.mp hq).1
      have hqR : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
      have hden : 0 < (q : ℝ) * n := mul_pos hqR hnR
      have hrad : pintzRadiusAt n P q ≤ pintzRadiusRealAt n q R := by
        unfold pintzRadiusAt pintzRadiusRealAt
        exact div_le_div_of_nonneg_right hPR hden.le
      have hCell : pintzCellAt n P q a ⊆ pintzCellRealAt n q a R := by
        intro t ht
        change (a : ℝ) / q - (P : ℝ) / ((q : ℝ) * n) ≤ t ∧
          t ≤ (a : ℝ) / q + (P : ℝ) / ((q : ℝ) * n) at ht
        change (a : ℝ) / q - R / ((q : ℝ) * n) ≤ t ∧
          t ≤ (a : ℝ) / q + R / ((q : ℝ) * n)
        have hrad' : (P : ℝ) / ((q : ℝ) * n) ≤ R / ((q : ℝ) * n) := by
          simpa [pintzRadiusAt, pintzRadiusRealAt] using hrad
        constructor <;> linarith
      have hInt : IntegrableOn (F q a) (pintzCellRealAt n q a R) := by
        exact (hCont q a).continuousOn.integrableOn_compact
          (show IsCompact (pintzCellRealAt n q a R) by exact isCompact_Icc)
      exact setIntegral_mono_set hInt
        (Filter.Eventually.of_forall (fun _ => by positivity)) hCell.eventuallySubset
    _ ≤ ∑ q ∈ Icc 2 ⌊R⌋₊,
        ∑ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q),
          ∫ t in pintzCellRealAt n q a R, F q a t :=
      Finset.sum_le_sum_of_subset_of_nonneg hBand (fun q _ _ =>
        Finset.sum_nonneg fun a _ =>
          integral_nonneg_of_ae (Filter.Eventually.of_forall (fun _ => by positivity)))

/-- The exact truncated skirt error is bounded by Pintz's arc error at any
parameter `P` that contains both its denominators and its outer radius. -/
theorem truncatedVariance_le_pintzAt (n m P : ℕ) (hn : 0 < n)
    (hQ : 1 ≤ frontierQ n) (hU : frontierQ₁ n ≤ P) (hH : frontierH n ≤ P) :
    truncatedVariance n m ≤ pintzVarianceAt n m P := by
  let F (q a : ℕ) (t : ℝ) :=
    ‖(frontierS n frontierPrimeLogWeight t - frontierS m frontierPrimeLogWeight t) -
      (frontierMajorArcModel n q a t - frontierMajorArcModel m q a t)‖ ^ 2
  have hBand : Ioc (frontierQ n) (frontierQ₁ n) ⊆ Icc 2 P := by
    intro q hq
    obtain ⟨hqL, hqU⟩ := mem_Ioc.mp hq
    exact mem_Icc.mpr ⟨by omega, hqU.trans hU⟩
  rw [truncatedVariance, indices, Finset.sum_sigma]
  calc
    _ ≤ ∑ q ∈ Ioc (frontierQ n) (frontierQ₁ n),
        ∑ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q),
          ∫ t in pintzCellAt n P q a, F q a t := by
      refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun a _ => ?_
      have hSub : cell n ⟨q, a⟩ ⊆ pintzCellAt n P q a := by
        intro t ht
        have hdist : |t - (a : ℝ) / q| ≤
            (frontierH n : ℝ) / ((q : ℝ) * n) := ht.2
        have hqPos : 0 < q := by
          have hqL := (mem_Ioc.mp hq).1
          omega
        have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
        have hqR : 0 < (q : ℝ) := by exact_mod_cast hqPos
        have hden : 0 ≤ (q : ℝ) * n := by positivity
        have hHR : (frontierH n : ℝ) ≤ (P : ℝ) := by exact_mod_cast hH
        have hdist' : |t - (a : ℝ) / q| ≤ (P : ℝ) / ((q : ℝ) * n) :=
          hdist.trans (div_le_div_of_nonneg_right hHR hden)
        obtain ⟨hleft, hright⟩ := abs_le.mp hdist'
        change (a : ℝ) / q - (P : ℝ) / ((q : ℝ) * n) ≤ t ∧
          t ≤ (a : ℝ) / q + (P : ℝ) / ((q : ℝ) * n)
        constructor <;> linarith
      have hCont : Continuous (F q a) :=
        (((continuous_primeSum n).sub (continuous_primeSum m)).sub
          ((continuous_model n q a).sub (continuous_model m q a))).norm.pow 2
      exact setIntegral_mono_set (hCont.continuousOn.integrableOn_compact isCompact_Icc)
        (Filter.Eventually.of_forall (fun _ => by positivity)) hSub.eventuallySubset
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hBand (fun _ _ _ =>
      Finset.sum_nonneg fun _ _ =>
        integral_nonneg_of_ae (Filter.Eventually.of_forall (fun _ => by positivity)))

/-- Eventual version of `truncatedVariance_le_pintzAt` for a varying Pintz
parameter `P n`. -/
theorem eventually_truncatedVariance_le_pintzAt (P : ℕ → ℕ)
    (hP : ∀ᶠ n : ℕ in atTop,
      frontierQ₁ n ≤ P n ∧ frontierH n ≤ P n) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      truncatedVariance n m ≤ pintzVarianceAt n m (P n) := by
  filter_upwards [hP, frontierQ_eventually_ge 1, eventually_ge_atTop (1 : ℕ)]
    with n hPn hQ hn m
  exact truncatedVariance_le_pintzAt n m (P n) (by omega) hQ hPn.1 hPn.2

private theorem eventually_log_le_rpow {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, 1 + Real.log (n : ℝ) ≤ (n : ℝ) ^ a := by
  have hLog : ∀ᶠ n : ℕ in atTop, ‖Real.log (n : ℝ)‖ ≤ (1 / 2 : ℝ) * ‖(n : ℝ) ^ a‖ :=
    ((isLittleO_log_rpow_atTop ha).comp_tendsto tendsto_natCast_atTop_atTop).bound (by norm_num)
  have hPow := ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (2 : ℝ))
  filter_upwards [hLog, hPow] with n h₁ h₂
  change (2 : ℝ) ≤ (n : ℝ) ^ a at h₂
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg _),
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ a)] at h₁
  linarith only [h₁, h₂]

/-- Prime powers beyond the primes have negligible full-circle mean-square energy
at the scale required by the finite explicit-formula error cut. -/
theorem frontierPrimePowerCorrection_eventually_small (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (0 : ℝ)..1, ‖frontierPrimePowerCorrection n t‖ ^ 2) ≤
        δ * (n : ℝ) / (1 + Real.log (n : ℝ)) := by
  have hLog := eventually_log_le_rpow (a := (1 / 8 : ℝ)) (by norm_num)
  have hPow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 / δ))
  filter_upwards [hLog, hPow, eventually_ge_atTop (1 : ℕ)] with n hLog hPow hn
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnPos : 0 < (n : ℝ) := by linarith
  have hnNonneg : 0 ≤ (n : ℝ) := by positivity
  have hLpos : 0 < 1 + Real.log (n : ℝ) := by
    linarith [Real.log_natCast_nonneg n]
  have hLogNonneg : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hLogLe : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by linarith
  have hLogSq :
      (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    calc
      _ ≤ ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hLogNonneg hLogLe 2
      _ = (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnNonneg]
        norm_num
  have hNumerator :
      2 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 *
          (1 + Real.log (n : ℝ)) ≤ 2 * (n : ℝ) ^ (7 / 8 : ℝ) := by
    calc
      _ ≤ 2 * Real.sqrt (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) *
          (n : ℝ) ^ (1 / 8 : ℝ) := by gcongr
      _ = 2 * (n : ℝ) ^ (7 / 8 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        calc
          _ = 2 * (((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) *
                (n : ℝ) ^ (1 / 8 : ℝ)) := by ring
          _ = 2 * ((n : ℝ) ^ ((1 / 2 : ℝ) + (1 / 4 : ℝ)) *
                (n : ℝ) ^ (1 / 8 : ℝ)) := by rw [← Real.rpow_add hnPos]
          _ = 2 * (n : ℝ) ^ ((1 / 2 : ℝ) + (1 / 4 : ℝ) + (1 / 8 : ℝ)) := by
                rw [← Real.rpow_add hnPos]
          _ = 2 * (n : ℝ) ^ (7 / 8 : ℝ) := by congr 2 <;> norm_num
  have hThreshold : 2 ≤ δ * (n : ℝ) ^ (1 / 8 : ℝ) := by
    simpa [mul_comm] using (div_le_iff₀ hδ).mp hPow
  have hProduct : (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (7 / 8 : ℝ) =
      (n : ℝ) := by
    rw [← Real.rpow_add hnPos]
    norm_num
  have hTarget : 2 * (n : ℝ) ^ (7 / 8 : ℝ) ≤ δ * (n : ℝ) := by
    calc
      _ ≤ (δ * (n : ℝ) ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (7 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_right hThreshold (Real.rpow_nonneg hnNonneg _)
      _ = δ * (n : ℝ) := by rw [mul_assoc, hProduct]
  have hEnergy := frontierPrimePowerCorrection_energy_le n (by exact_mod_cast hn)
  apply (le_div_iff₀ hLpos).2
  calc
    _ ≤ 2 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 *
        (1 + Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hEnergy (le_of_lt hLpos)
    _ ≤ 2 * (n : ℝ) ^ (7 / 8 : ℝ) := hNumerator
    _ ≤ δ * (n : ℝ) := hTarget

private theorem eventually_one_add_log_le_rpow :
    ∀ᶠ n : ℕ in atTop, 1 + Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by
  have hLog : ∀ᶠ n : ℕ in atTop,
      ‖Real.log (n : ℝ)‖ ≤ (1 / 2 : ℝ) * ‖(n : ℝ) ^ (1 / 16 : ℝ)‖ :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp_tendsto
      tendsto_natCast_atTop_atTop).bound (by norm_num)
  have hPow : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (n : ℝ) ^ (1 / 16 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ))
  filter_upwards [hLog, hPow] with n hL hP
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_natCast_nonneg n),
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ (1 / 16 : ℝ))] at hL
  linarith

theorem eventually_sqrt_cross_energy_small
    (E₁ E₂ : ℕ → ℝ)
    (hE₁ : ∀ᶠ n : ℕ in atTop,
      0 ≤ E₁ n ∧ E₁ n ≤ Real.log 4 * (n : ℝ) * (1 + Real.log (n : ℝ)))
    (hE₂ : ∀ᶠ n : ℕ in atTop,
      0 ≤ E₂ n ∧ E₂ n ≤ 2 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      2 * Real.sqrt (E₁ n * E₂ n) + E₂ n ≤
        δ * (n : ℝ) / (1 + Real.log (n : ℝ)) := by
  intro δ hδ
  have hK : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let C : ℝ := 2 * Real.sqrt (2 * Real.log 4) + 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hGrow : ∀ᶠ n : ℕ in atTop, C ≤ δ * (n : ℝ) ^ (3 / 32 : ℝ) := by
    have hpow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 32)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (C / δ))
    filter_upwards [hpow] with n hpow
    change C / δ ≤ (n : ℝ) ^ (3 / 32 : ℝ) at hpow
    simpa [mul_comm] using (div_le_iff₀ hδ).mp hpow
  have hLog := eventually_one_add_log_le_rpow
  have hN := eventually_ge_atTop (1 : ℕ)
  filter_upwards [hE₁, hE₂, hLog, hGrow, hN] with n h₁ h₂ hL hG hn
  rcases h₁ with ⟨h₁pos, h₁⟩
  rcases h₂ with ⟨h₂pos, h₂⟩
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnPos : 0 < (n : ℝ) := by linarith
  have hnNonneg : 0 ≤ (n : ℝ) := by positivity
  have hLogNonneg : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  let L : ℝ := 1 + Real.log (n : ℝ)
  have hLpos : 0 < L := by dsimp [L]; linarith
  have hLbound : L ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by simpa [L] using hL
  have hLogLe : Real.log (n : ℝ) ≤ L := by dsimp [L]; linarith
  have hE₁' : E₁ n ≤ Real.log 4 * (n : ℝ) * L := by simpa [L] using h₁
  have hE₂' : E₂ n ≤ 2 * Real.sqrt (n : ℝ) * L ^ 2 := by
    calc
      E₂ n ≤ 2 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := h₂
      _ ≤ 2 * Real.sqrt (n : ℝ) * L ^ 2 := by
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hLogNonneg hLogLe 2) (by positivity)
  have hNpower : (n : ℝ) * Real.sqrt (n : ℝ) =
      (n : ℝ) ^ (3 / 2 : ℝ) := by
    calc
      (n : ℝ) * Real.sqrt (n : ℝ) =
          (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = (n : ℝ) ^ ((1 : ℝ) + 1 / 2) := by
        rw [← Real.rpow_add hnPos]
      _ = (n : ℝ) ^ (3 / 2 : ℝ) := by congr 1 <;> norm_num
  have hProd : E₁ n * E₂ n ≤
      (2 * Real.log 4) * ((n : ℝ) ^ (3 / 2 : ℝ) * L ^ 3) := by
    calc
      E₁ n * E₂ n ≤
          (Real.log 4 * (n : ℝ) * L) *
            (2 * Real.sqrt (n : ℝ) * L ^ 2) :=
        mul_le_mul hE₁' hE₂' h₂pos (by positivity)
      _ = (2 * Real.log 4) *
          ((n : ℝ) * Real.sqrt (n : ℝ) * L ^ 3) := by ring
      _ = (2 * Real.log 4) * ((n : ℝ) ^ (3 / 2 : ℝ) * L ^ 3) := by rw [hNpower]
  have hNhalf : Real.sqrt ((n : ℝ) ^ (3 / 2 : ℝ)) =
      (n : ℝ) ^ (3 / 4 : ℝ) := by
    calc
      Real.sqrt ((n : ℝ) ^ (3 / 2 : ℝ)) =
          ((n : ℝ) ^ (3 / 2 : ℝ)) ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]
      _ = (n : ℝ) ^ ((3 / 2 : ℝ) * (1 / 2 : ℝ)) := by
        rw [← Real.rpow_mul hnNonneg]
      _ = (n : ℝ) ^ (3 / 4 : ℝ) := by congr 1 <;> norm_num
  have hLthree : Real.sqrt (L ^ 3) = L ^ (3 / 2 : ℝ) := by
    calc
      Real.sqrt (L ^ 3) = Real.sqrt (L ^ 2 * L) := by congr 1 <;> ring
      _ = Real.sqrt (L ^ 2) * Real.sqrt L := Real.sqrt_mul (sq_nonneg L) L
      _ = L * Real.sqrt L := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hLpos.le]
      _ = L ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        calc
          L * L ^ (1 / 2 : ℝ) = L ^ (1 : ℝ) * L ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
          _ = L ^ ((1 : ℝ) + 1 / 2) := by rw [← Real.rpow_add hLpos]
          _ = L ^ (3 / 2 : ℝ) := by congr 1 <;> norm_num
  have hRoot : Real.sqrt (E₁ n * E₂ n) ≤
      Real.sqrt (2 * Real.log 4) * (n : ℝ) ^ (3 / 4 : ℝ) * L ^ (3 / 2 : ℝ) := by
    have hsqrt := Real.sqrt_le_sqrt hProd
    have hRight :
        Real.sqrt ((2 * Real.log 4) * ((n : ℝ) ^ (3 / 2 : ℝ) * L ^ 3)) =
          Real.sqrt (2 * Real.log 4) * (n : ℝ) ^ (3 / 4 : ℝ) * L ^ (3 / 2 : ℝ) := by
      calc
        _ = Real.sqrt (2 * Real.log 4) *
            Real.sqrt ((n : ℝ) ^ (3 / 2 : ℝ) * L ^ 3) :=
          Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (2 * Real.log 4) *
            (Real.sqrt ((n : ℝ) ^ (3 / 2 : ℝ)) * Real.sqrt (L ^ 3)) := by
          exact congrArg (fun x : ℝ => Real.sqrt (2 * Real.log 4) * x)
            (Real.sqrt_mul (by positivity) _)
        _ = Real.sqrt (2 * Real.log 4) *
              ((n : ℝ) ^ (3 / 4 : ℝ) * L ^ (3 / 2 : ℝ)) := by rw [hNhalf, hLthree]
        _ = _ := by ring
    rw [hRight] at hsqrt
    exact hsqrt
  have hLpowerFive : L ^ (5 / 2 : ℝ) ≤ (n : ℝ) ^ (5 / 32 : ℝ) := by
    calc
      L ^ (5 / 2 : ℝ) ≤ ((n : ℝ) ^ (1 / 16 : ℝ)) ^ (5 / 2 : ℝ) :=
        Real.rpow_le_rpow hLpos.le hLbound (by norm_num)
      _ = (n : ℝ) ^ (5 / 32 : ℝ) := by
        rw [← Real.rpow_mul hnNonneg]
        congr 1 <;> norm_num
  have hLpowers : L ^ (3 / 2 : ℝ) * L = L ^ (5 / 2 : ℝ) := by
    calc
      L ^ (3 / 2 : ℝ) * L = L ^ (3 / 2 : ℝ) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = L ^ ((3 / 2 : ℝ) + 1) := by rw [← Real.rpow_add hLpos]
      _ = L ^ (5 / 2 : ℝ) := by congr 1 <;> norm_num
  have hCrossL :
      2 * Real.sqrt (E₁ n * E₂ n) * L ≤
        2 * Real.sqrt (2 * Real.log 4) * (n : ℝ) ^ (29 / 32 : ℝ) := by
    have hRootL : Real.sqrt (E₁ n * E₂ n) * L ≤
        Real.sqrt (2 * Real.log 4) * (n : ℝ) ^ (3 / 4 : ℝ) * L ^ (5 / 2 : ℝ) := by
      calc
        _ ≤ (Real.sqrt (2 * Real.log 4) * (n : ℝ) ^ (3 / 4 : ℝ) *
              L ^ (3 / 2 : ℝ)) * L :=
          mul_le_mul_of_nonneg_right hRoot hLpos.le
        _ = Real.sqrt (2 * Real.log 4) * (n : ℝ) ^ (3 / 4 : ℝ) *
              (L ^ (3 / 2 : ℝ) * L) := by ring
        _ = _ := by rw [hLpowers]
    calc
      _ = 2 * (Real.sqrt (E₁ n * E₂ n) * L) := by ring
      _ ≤ 2 * (Real.sqrt (2 * Real.log 4) * (n : ℝ) ^ (3 / 4 : ℝ) * L ^ (5 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hRootL (by norm_num)
      _ ≤ 2 * (Real.sqrt (2 * Real.log 4) * (n : ℝ) ^ (3 / 4 : ℝ) *
            (n : ℝ) ^ (5 / 32 : ℝ)) :=
        by
          have hcoef : 0 ≤ Real.sqrt (2 * Real.log 4) * (n : ℝ) ^ (3 / 4 : ℝ) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hLpowerFive hcoef
          calc
            _ = 2 * ((Real.sqrt (2 * Real.log 4) * (n : ℝ) ^ (3 / 4 : ℝ)) *
                L ^ (5 / 2 : ℝ)) := by ring
            _ ≤ 2 * ((Real.sqrt (2 * Real.log 4) * (n : ℝ) ^ (3 / 4 : ℝ)) *
                (n : ℝ) ^ (5 / 32 : ℝ)) := mul_le_mul_of_nonneg_left hmul (by norm_num)
            _ = _ := by ring
      _ = 2 * Real.sqrt (2 * Real.log 4) * (n : ℝ) ^ (29 / 32 : ℝ) := by
        have hp : (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (5 / 32 : ℝ) =
            (n : ℝ) ^ (29 / 32 : ℝ) := by
          rw [← Real.rpow_add hnPos]
          congr 1 <;> norm_num
        rw [show 2 * (Real.sqrt (2 * Real.log 4) * (n : ℝ) ^ (3 / 4 : ℝ) *
          (n : ℝ) ^ (5 / 32 : ℝ)) =
            2 * Real.sqrt (2 * Real.log 4) *
              ((n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (5 / 32 : ℝ)) by ring, hp]
  have hLpowerThree : L ^ 3 = L ^ (3 : ℝ) := by
    exact (Real.rpow_natCast L 3).symm
  have hLcube : L ^ 3 ≤ (n : ℝ) ^ (3 / 16 : ℝ) := by
    calc
      L ^ 3 = L ^ (3 : ℝ) := hLpowerThree
      _ ≤ ((n : ℝ) ^ (1 / 16 : ℝ)) ^ (3 : ℝ) :=
        Real.rpow_le_rpow hLpos.le hLbound (by norm_num)
      _ = (n : ℝ) ^ (3 / 16 : ℝ) := by
        rw [← Real.rpow_mul hnNonneg]
        congr 1 <;> norm_num
  have hLpowerThreeNat : L ^ 2 * L = L ^ 3 := by ring
  have hE₂L : E₂ n * L ≤ 2 * Real.sqrt (n : ℝ) * (n : ℝ) ^ (3 / 16 : ℝ) := by
    calc
      E₂ n * L ≤ (2 * Real.sqrt (n : ℝ) * L ^ 2) * L :=
        mul_le_mul_of_nonneg_right hE₂' hLpos.le
      _ = 2 * Real.sqrt (n : ℝ) * (L ^ 2 * L) := by ring
      _ = 2 * Real.sqrt (n : ℝ) * L ^ 3 := by rw [hLpowerThreeNat]
      _ ≤ 2 * Real.sqrt (n : ℝ) * (n : ℝ) ^ (3 / 16 : ℝ) :=
        mul_le_mul_of_nonneg_left hLcube (by positivity)
  have hE₂L' : E₂ n * L ≤ 2 * (n : ℝ) ^ (11 / 16 : ℝ) := by
    calc
      E₂ n * L ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 16 : ℝ) := by
        calc
          E₂ n * L ≤ 2 * Real.sqrt (n : ℝ) * (n : ℝ) ^ (3 / 16 : ℝ) := hE₂L
          _ = 2 * (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 16 : ℝ) := by
            rw [Real.sqrt_eq_rpow]
      _ = 2 * (n : ℝ) ^ (11 / 16 : ℝ) := by
        have hp : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 16 : ℝ) =
            (n : ℝ) ^ (11 / 16 : ℝ) := by
          rw [← Real.rpow_add hnPos]
          congr 1 <;> norm_num
        calc
          2 * (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 16 : ℝ) =
              2 * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 16 : ℝ)) := by ring
          _ = 2 * (n : ℝ) ^ (11 / 16 : ℝ) := by rw [hp]
  have hE₂L'' : E₂ n * L ≤ 2 * (n : ℝ) ^ (29 / 32 : ℝ) := by
    exact hE₂L'.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)) (by norm_num))
  have hSumL :
      (2 * Real.sqrt (E₁ n * E₂ n) + E₂ n) * L ≤ C * (n : ℝ) ^ (29 / 32 : ℝ) := by
    calc
      _ = 2 * Real.sqrt (E₁ n * E₂ n) * L + E₂ n * L := by ring
      _ ≤ 2 * Real.sqrt (2 * Real.log 4) * (n : ℝ) ^ (29 / 32 : ℝ) +
          2 * (n : ℝ) ^ (29 / 32 : ℝ) := add_le_add hCrossL hE₂L''
      _ = C * (n : ℝ) ^ (29 / 32 : ℝ) := by dsimp [C]; ring
  have hTarget : C * (n : ℝ) ^ (29 / 32 : ℝ) ≤ δ * (n : ℝ) := by
    have hmul : C * (n : ℝ) ^ (29 / 32 : ℝ) ≤
        (δ * (n : ℝ) ^ (3 / 32 : ℝ)) * (n : ℝ) ^ (29 / 32 : ℝ) :=
      mul_le_mul_of_nonneg_right hG (Real.rpow_nonneg hnNonneg (29 / 32 : ℝ))
    have hproduct : (n : ℝ) ^ (3 / 32 : ℝ) * (n : ℝ) ^ (29 / 32 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hnPos]
      congr 1 <;> norm_num
    calc
      _ ≤ (δ * (n : ℝ) ^ (3 / 32 : ℝ)) * (n : ℝ) ^ (29 / 32 : ℝ) := hmul
      _ = δ * (n : ℝ) := by rw [mul_assoc, hproduct]
  have hNumerator :
      (2 * Real.sqrt (E₁ n * E₂ n) + E₂ n) * L ≤ δ * (n : ℝ) := hSumL.trans hTarget
  apply (le_div_iff₀ hLpos).2
  simpa [L] using hNumerator

/-- The prime-power replacement in the Goldbach convolution is negligible at
the finite explicit-formula error scale. -/
theorem frontierPrimePowerGoldbachError_eventually_small
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (0 : ℝ)..1, ‖frontierPrimePowerGoldbachError n t‖) ≤
        δ * (n : ℝ) / (1 + Real.log (n : ℝ)) := by
  classical
  let E₁ : ℕ → ℝ := fun n =>
    ∫ t in (0 : ℝ)..1, ‖frontierS n frontierPrimeLogWeight t‖ ^ 2
  let E₂ : ℕ → ℝ := fun n =>
    ∫ t in (0 : ℝ)..1, ‖frontierPrimePowerCorrection n t‖ ^ 2
  have hE₁ : ∀ᶠ n : ℕ in atTop,
      0 ≤ E₁ n ∧ E₁ n ≤ Real.log 4 * (n : ℝ) * (1 + Real.log (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    constructor
    · dsimp [E₁]
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact integral_nonneg_of_ae
        (Filter.Eventually.of_forall (fun t => sq_nonneg ‖frontierS n frontierPrimeLogWeight t‖))
    · exact primeSum_energy_le n hn
  have hE₂ : ∀ᶠ n : ℕ in atTop,
      0 ≤ E₂ n ∧ E₂ n ≤ 2 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    constructor
    · dsimp [E₂]
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact integral_nonneg_of_ae
        (Filter.Eventually.of_forall
          (fun t => sq_nonneg ‖frontierPrimePowerCorrection n t‖))
    · exact frontierPrimePowerCorrection_energy_le n hn
  have hCross := eventually_sqrt_cross_energy_small E₁ E₂ hE₁ hE₂ δ hδ
  filter_upwards [hCross, hE₁, hE₂] with n hC h₁ h₂
  have hError :
      (∫ t in (0 : ℝ)..1, ‖frontierPrimePowerGoldbachError n t‖) ≤
        2 * Real.sqrt (E₁ n) * Real.sqrt (E₂ n) + E₂ n := by
    simpa [E₁, E₂] using frontierPrimePowerGoldbachError_integral_norm_le n
  have hRoot :
      2 * Real.sqrt (E₁ n) * Real.sqrt (E₂ n) =
        2 * Real.sqrt (E₁ n * E₂ n) := by
    have hsq :
        (Real.sqrt (E₁ n) * Real.sqrt (E₂ n)) ^ 2 =
          (Real.sqrt (E₁ n * E₂ n)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h₁.1, Real.sq_sqrt h₂.1,
        Real.sq_sqrt (mul_nonneg h₁.1 h₂.1)]
    have hleft : 0 ≤ Real.sqrt (E₁ n) * Real.sqrt (E₂ n) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hright : 0 ≤ Real.sqrt (E₁ n * E₂ n) := Real.sqrt_nonneg _
    nlinarith [hsq, hleft, hright]
  rw [hRoot] at hError
  exact hError.trans hC


/-- Pintz's lower range `P ≥ floor(n^(11/32))` eventually contains the
medium-modulus denominators and the skirt's outer radius. -/
theorem eventually_pintz_selectedP_covers_skirt (P : ℕ → ℕ)
    (hLower : ∀ᶠ n : ℕ in atTop,
      ⌊(n : ℝ) ^ (11 / 32 : ℝ)⌋₊ ≤ P n) :
    ∀ᶠ n : ℕ in atTop,
      frontierQ₁ n ≤ P n ∧ frontierH n ≤ P n := by
  filter_upwards [hLower,
    PintzSkirtEnclosure.eventually_scale_le_at (11 / 32) (by norm_num) (by norm_num)]
    with n hLower hScale
  have hU : frontierQ₁ n ≤ ⌊(n : ℝ) ^ (11 / 32 : ℝ)⌋₊ :=
    (Nat.le_floor_iff (by positivity)).2 hScale.1
  have hH : frontierH n ≤ ⌊(n : ℝ) ^ (11 / 32 : ℝ)⌋₊ :=
    (Nat.le_floor_iff (by positivity)).2 hScale.2
  exact ⟨hU.trans hLower, hH.trans hLower⟩

/-- A power saving at Pintz's actually selected arc parameter suffices for the
original skirt, since the omitted low frequencies are also bounded by a power. -/
theorem eventual_floor_of_pintz_power
    (cutoff P : ℕ → ℕ) (r C : ℝ) (hr : r < 1) (hC : 0 < C)
    (hCut : ∀ᶠ n : ℕ in atTop, 1 ≤ cutoff n ∧ cutoff n ≤ n ∧
      ((cutoff n : ℕ) : ℝ) + 1 ≤ C * (n : ℝ) ^ r)
    (hPLower : ∀ᶠ n : ℕ in atTop,
      ⌊(n : ℝ) ^ (11 / 32 : ℝ)⌋₊ ≤ P n)
    (hPintz : ∀ᶠ n : ℕ in atTop,
      Even n → pintzVarianceAt n (cutoff n) (P n) ≤ C * (n : ℝ) ^ r) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Even n →
      -ε * (n : ℝ) ≤ (frontierRemSkirt n).re := by
  apply eventual_floor_of_variance
  intro δ hδ
  let a : ℝ := (1 - r) / 4
  have ha : 0 < a := by dsimp [a]; linarith
  let K := 1 + (Real.log 2)⁻¹
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let D := 3 * (1 + Real.log 4 + K) * C
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hPow := ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (D / δ))
  filter_upwards [hCut, hPintz, eventually_restore_cutoff_le,
    eventually_truncatedVariance_le_pintzAt P
      (eventually_pintz_selectedP_covers_skirt P hPLower),
    eventually_log_le_rpow ha, hPow,
    eventually_ge_atTop (1 : ℕ)] with n hcut hP hRestore hEnclose hLog hLarge hn hEven
  obtain ⟨hm, hmn, hCutPow⟩ := hcut
  let m := cutoff n
  let U := frontierQ₁ n
  let L := 1 + Real.log (n : ℝ)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_natCast_nonneg n]
  have hLp : 0 < L := by linarith
  have hLogM : 1 + Real.log (m : ℝ) ≤ L := by
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact add_le_add le_rfl (Real.log_le_log hmR hmnR)
  have hLogU : Real.log (U : ℝ) ≤ Real.log (n : ℝ) := by
    by_cases hU : U = 0
    · simp only [hU, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · have hUpos : (0 : ℝ) < U := by exact_mod_cast Nat.pos_of_ne_zero hU
      apply Real.log_le_log hUpos
      calc
        (U : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
        _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
        _ = n := Real.rpow_one _
  have hUlog : (Nat.log 2 U : ℝ) + 1 ≤ K * L := by
    have hb := Real.natLog_le_logb U 2
    change (Nat.log 2 U : ℝ) ≤ Real.logb (2 : ℝ) (U : ℝ) at hb
    rw [← Real.log_div_log] at hb
    have hUlog' := div_le_div_of_nonneg_right hLogU h2.le
    dsimp [K, L]
    simp only [div_eq_mul_inv] at hb hUlog'
    nlinarith only [hb, hUlog', inv_nonneg.mpr h2.le, Real.log_natCast_nonneg n]
  have hLogSq : L ≤ L ^ 2 := by nlinarith only [hL, mul_nonneg hLp.le (sub_nonneg.mpr hL)]
  have hBase : 0 ≤ C * (n : ℝ) ^ r := by positivity
  have hV : truncatedVariance n m ≤ (C * (n : ℝ) ^ r) * L ^ 2 :=
    ((hEnclose m).trans (hP hEven)).trans (le_mul_of_one_le_right hBase (by nlinarith))
  have hPrime :
      Real.log 4 * (m : ℝ) * (1 + Real.log m) ≤
        Real.log 4 * (C * (n : ℝ) ^ r) * L ^ 2 := by
    have hm' : (m : ℝ) ≤ C * (n : ℝ) ^ r := by linarith only [hCutPow]
    gcongr
    exact hLogM.trans hLogSq
  have hModel : ((m : ℝ) + 1) * ((Nat.log 2 U : ℝ) + 1) * (1 + Real.log (U : ℝ)) ≤
      K * (C * (n : ℝ) ^ r) * L ^ 2 := by
    calc
      _ ≤ (C * (n : ℝ) ^ r) * (K * L) * L := by
        gcongr
        exact add_le_add le_rfl hLogU
      _ = _ := by ring
  have hBudget : variance n ≤ D * (n : ℝ) ^ r * L ^ 2 := by
    refine (hRestore m hm).trans ?_
    calc
      _ ≤ 3 * ((C * (n : ℝ) ^ r) * L ^ 2 +
          Real.log 4 * (C * (n : ℝ) ^ r) * L ^ 2 + K * (C * (n : ℝ) ^ r) * L ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hV hPrime) hModel) (by norm_num)
      _ = _ := by dsimp [D]; ring
  change variance n ≤ δ * (n : ℝ) / L
  apply (le_div_iff₀ hLp).2
  have hnPos : (0 : ℝ) < n := by linarith
  have hCube : L ^ 3 ≤ (n : ℝ) ^ (a * 3) := by
    calc
      _ ≤ ((n : ℝ) ^ a) ^ (3 : ℕ) := pow_le_pow_left₀ hLp.le hLog _
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hnPos.le]; norm_num
  have hDCoeff : D ≤ δ * (n : ℝ) ^ a := by
    change D / δ ≤ (n : ℝ) ^ a at hLarge
    have h := (div_le_iff₀ hδ).1 hLarge
    simpa only [mul_comm] using h
  calc
    _ ≤ D * (n : ℝ) ^ r * L ^ 3 := by
      convert mul_le_mul_of_nonneg_right hBudget hLp.le using 1 <;> ring
    _ ≤ δ * (n : ℝ) ^ a * (n : ℝ) ^ r * (n : ℝ) ^ (a * 3) := by
      gcongr
    _ = δ * n := by
      rw [mul_assoc δ, ← Real.rpow_add hnPos, mul_assoc δ, ← Real.rpow_add hnPos,
        show a + r + a * 3 = 1 by dsimp [a]; ring, Real.rpow_one]

/-- Convert Pintz's per-`n` existential choice of an admissible arc parameter
into the function-valued input used by the variance reduction. -/
theorem eventual_floor_of_pintz_power_of_exists
    (cutoff : ℕ → ℕ) (r C : ℝ) (hr : r < 1) (hC : 0 < C)
    (hCut : ∀ᶠ n : ℕ in atTop, 1 ≤ cutoff n ∧ cutoff n ≤ n ∧
      ((cutoff n : ℕ) : ℝ) + 1 ≤ C * (n : ℝ) ^ r)
    (hExist : ∀ᶠ n : ℕ in atTop,
      ∃ P : ℕ,
        ⌊(n : ℝ) ^ (11 / 32 : ℝ)⌋₊ ≤ P ∧
        P ≤ ⌊(n : ℝ) ^ (17 / 48 : ℝ)⌋₊ ∧
        pintzVarianceAt n (cutoff n) P ≤ C * (n : ℝ) ^ r) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Even n →
      -ε * (n : ℝ) ≤ (frontierRemSkirt n).re := by
  classical
  let Psel : ℕ → ℕ := fun n =>
    if h : ∃ P : ℕ,
        ⌊(n : ℝ) ^ (11 / 32 : ℝ)⌋₊ ≤ P ∧
        P ≤ ⌊(n : ℝ) ^ (17 / 48 : ℝ)⌋₊ ∧
        pintzVarianceAt n (cutoff n) P ≤ C * (n : ℝ) ^ r then
      Classical.choose h
    else 0
  have hSelect (n : ℕ)
      (h : ∃ P : ℕ,
        ⌊(n : ℝ) ^ (11 / 32 : ℝ)⌋₊ ≤ P ∧
        P ≤ ⌊(n : ℝ) ^ (17 / 48 : ℝ)⌋₊ ∧
        pintzVarianceAt n (cutoff n) P ≤ C * (n : ℝ) ^ r) :
      Psel n = Classical.choose h := by
    simp [Psel, h]
  have hPLower : ∀ᶠ n : ℕ in atTop,
      ⌊(n : ℝ) ^ (11 / 32 : ℝ)⌋₊ ≤ Psel n := by
    filter_upwards [hExist] with n h
    rw [hSelect n h]
    exact (Classical.choose_spec h).1
  have hPintz : ∀ᶠ n : ℕ in atTop,
      Even n → pintzVarianceAt n (cutoff n) (Psel n) ≤ C * (n : ℝ) ^ r := by
    filter_upwards [hExist] with n h hEven
    rw [hSelect n h]
    exact (Classical.choose_spec h).2.2
  exact eventual_floor_of_pintz_power cutoff Psel r C hr hC hCut hPLower hPintz

/-- Feed Pintz's actual real-valued parameter choice into the skirt reduction.
The floor conversion is justified by `pintzVarianceAt_le_real`, so the input
retains Pintz's real existential quantifier rather than assuming an integer
parameter was selected. -/
theorem eventual_floor_of_pintz_real_power_of_exists
    (cutoff : ℕ → ℕ) (r C : ℝ) (hr : r < 1) (hC : 0 < C)
    (hCut : ∀ᶠ n : ℕ in atTop, 1 ≤ cutoff n ∧ cutoff n ≤ n ∧
      ((cutoff n : ℕ) : ℝ) + 1 ≤ C * (n : ℝ) ^ r)
    (hExist : ∀ᶠ n : ℕ in atTop,
      ∃ P : ℝ,
        (n : ℝ) ^ (11 / 32 : ℝ) ≤ P ∧
        P ≤ (n : ℝ) ^ (17 / 48 : ℝ) ∧
        pintzVarianceRealAt n (cutoff n) P ≤ C * (n : ℝ) ^ r) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Even n →
      -ε * (n : ℝ) ≤ (frontierRemSkirt n).re := by
  have hExistNat : ∀ᶠ n : ℕ in atTop,
      ∃ P : ℕ,
        ⌊(n : ℝ) ^ (11 / 32 : ℝ)⌋₊ ≤ P ∧
        P ≤ ⌊(n : ℝ) ^ (17 / 48 : ℝ)⌋₊ ∧
        pintzVarianceAt n (cutoff n) P ≤ C * (n : ℝ) ^ r := by
    filter_upwards [hExist, eventually_ge_atTop (1 : ℕ)] with n hExist hn
    obtain ⟨R, hLower, hUpper, hVariance⟩ := hExist
    have hLowerNonneg : 0 ≤ (n : ℝ) ^ (11 / 32 : ℝ) := by positivity
    have hUpperNonneg : 0 ≤ (n : ℝ) ^ (17 / 48 : ℝ) := by positivity
    have hRnonneg : 0 ≤ R := le_trans hLowerNonneg hLower
    let Pnat : ℕ := ⌊R⌋₊
    have hPlo : ⌊(n : ℝ) ^ (11 / 32 : ℝ)⌋₊ ≤ Pnat := by
      apply (Nat.le_floor_iff hRnonneg).2
      change (⌊(n : ℝ) ^ (11 / 32 : ℝ)⌋₊ : ℝ) ≤ R
      exact (Nat.floor_le hLowerNonneg).trans hLower
    have hPhi : Pnat ≤ ⌊(n : ℝ) ^ (17 / 48 : ℝ)⌋₊ := by
      apply (Nat.le_floor_iff hUpperNonneg).2
      change (Pnat : ℝ) ≤ (n : ℝ) ^ (17 / 48 : ℝ)
      exact (Nat.floor_le hRnonneg).trans hUpper
    have hVariance' : pintzVarianceAt n (cutoff n) Pnat ≤ C * (n : ℝ) ^ r := by
      exact (pintzVarianceAt_le_real n (cutoff n) Pnat R (by omega)
        (Nat.floor_le hRnonneg)).trans hVariance
    exact ⟨Pnat, hPlo, hPhi, hVariance'⟩
  exact eventual_floor_of_pintz_power_of_exists cutoff r C hr hC hCut hExistNat

end MediumSkirtTransfer

end PEqualNP.Outside


namespace PEqualNP.Outside

-- Mellin cutoff and explicit-formula groundwork, adapted from the attributed Goldbach source above.
namespace GoldbachSmoothing

open Complex MeasureTheory Set
open scoped Interval

noncomputable section

/-- The piecewise linear function supported to the left of `x`. -/
def triangle (x t : ℝ) : ℂ := (max (x - t) 0 : ℝ)

/-- The average of the cutoffs at the points of `[x, x+h]`. -/
def cutoff (x h t : ℝ) : ℂ := (triangle (x + h) t - triangle x t) / (h : ℂ)

/-- Exact integral of a one-sided step function on a finite interval. -/
theorem integral_if_le_cutoff {x b c : ℝ} (hxb : x ≤ b) (z : ℂ) :
    (∫ u in x..b, if u ≤ c then z else 0) =
      (((max (c - x) 0 - max (c - b) 0 : ℝ) : ℂ) * z) := by
  by_cases hcx : c ≤ x
  · have hEq : EqOn (fun u : ℝ => if u ≤ c then z else 0)
        (fun _ => 0) (Ioo x b) := by
      intro u hu
      simp [not_le.mpr (lt_of_le_of_lt hcx hu.1)]
    rw [intervalIntegral.integral_congr_Ioo_of_le hxb hEq]
    have hcb : c ≤ b := hcx.trans hxb
    simp [hcx, hcb]
  · by_cases hbc : b ≤ c
    · have hEq : EqOn (fun u : ℝ => if u ≤ c then z else 0)
          (fun _ => z) (Ioo x b) := by
        intro u hu
        simp [le_trans hu.2.le hbc]
      rw [intervalIntegral.integral_congr_Ioo_of_le hxb hEq,
        intervalIntegral.integral_const]
      have hxc : x < c := lt_of_not_ge hcx
      rw [max_eq_left (sub_nonneg.mpr hxc.le),
        max_eq_left (sub_nonneg.mpr hbc)]
      change ((↑(b - x) : ℂ) * z) = _
      push_cast
      ring
    · have hxc : x < c := lt_of_not_ge hcx
      have hcb : c < b := lt_of_not_ge hbc
      have hc : c ∈ Icc x b := ⟨hxc.le, hcb.le⟩
      have hEq : (fun u : ℝ => if u ≤ c then z else 0) =
          Set.indicator {u : ℝ | u ≤ c} (fun _ => z) := by
        funext u
        simp [Set.indicator]
      rw [hEq, intervalIntegral.integral_indicator hc,
        intervalIntegral.integral_const]
      rw [max_eq_left (sub_nonneg.mpr hxc.le),
        max_eq_right (sub_nonpos.mpr hcb.le)]
      change ((↑(c - x) : ℂ) * z) = _
      push_cast
      ring

/-- The reflected one-sided step integral. -/
theorem integral_if_ge_cutoff {x b c : ℝ} (hxb : x ≤ b) (z : ℂ) :
    (∫ u in x..b, if c ≤ u then z else 0) =
      (((max (b - c) 0 - max (x - c) 0 : ℝ) : ℂ) * z) := by
  let g : ℝ → ℂ := fun v => if v ≤ -c then z else 0
  have hfun : (fun u : ℝ => if c ≤ u then z else 0) = fun u => g (-u) := by
    funext u
    simp [g, neg_le_neg_iff]
  rw [hfun, intervalIntegral.integral_comp_neg]
  have hneg : -b ≤ -x := neg_le_neg hxb
  have haux := integral_if_le_cutoff (x := -b) (b := -x) (c := -c) hneg z
  have he₁ : -c - -b = b - c := by ring
  have he₂ : -c - -x = x - c := by ring
  simpa only [g, he₁, he₂] using haux

/-- Averaging one sharp summand on `[x,x+h]` gives its triangular cutoff. -/
theorem averaged_indicator_cutoff {x h t : ℝ} (hh : 0 < h) (z : ℂ) :
    (∫ u in x..x+h, if t ≤ u then z else 0) / (h : ℂ) =
      z * cutoff x h t := by
  have hxb : x ≤ x + h := le_add_of_nonneg_right hh.le
  have hhC : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  rw [integral_if_ge_cutoff hxb z, cutoff]
  simp only [triangle]
  field_simp [hhC]
  push_cast
  ring

/-- A sharp weighted prefix sum, written with a real cutoff parameter. -/
noncomputable def psiRaw (a : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n

theorem psiRaw_eq_fixed_sum (a : ℕ → ℂ) {x h u : ℝ}
    (hx : 0 ≤ x) (hu : u ∈ Ioo x (x + h)) :
    psiRaw a u =
      ∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊, if (n : ℝ) ≤ u then a n else 0 := by
  have hu0 : 0 ≤ u := le_trans hx hu.1.le
  have huM : ⌊u⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_mono hu.2.le
  have hfilter :
      (Finset.Icc 1 ⌊x + h⌋₊).filter (fun n => n ≤ ⌊u⌋₊) =
        Finset.Icc 1 ⌊u⌋₊ := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, le_trans h2 huM⟩, h2⟩
  change (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) = _
  rw [← hfilter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [Nat.le_floor_iff hu0]

private theorem if_ge_intervalIntegrable {x b c : ℝ} (hxb : x ≤ b) (z : ℂ) :
    IntervalIntegrable (fun u : ℝ => if c ≤ u then z else 0) volume x b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxb]
  refine IntegrableOn.of_bound measure_Ioc_lt_top ?_ ‖z‖ ?_
  · exact (Measurable.ite measurableSet_Ici measurable_const measurable_const).aestronglyMeasurable
  · filter_upwards with u
    by_cases h : c ≤ u <;> simp [h]

/-- Averaging a sharp weighted prefix over the window produces the continuous
triangular cutoff term by term. -/
theorem psiRaw_average_cutoff (a : ℕ → ℂ) {x h : ℝ}
    (hx : 0 ≤ x) (hh : 0 < h) :
    (∫ u in x..x+h, psiRaw a u) / (h : ℂ) =
      ∑ n ∈ Finset.Icc 1 ⌊x+h⌋₊, a n * cutoff x h (n : ℝ) := by
  let M : ℕ := ⌊x+h⌋₊
  let F : Finset ℕ := Finset.Icc 1 M
  have hxb : x ≤ x + h := le_add_of_nonneg_right hh.le
  have hhC : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  have hPoint (u : ℝ) (hu : u ∈ Ioo x (x+h)) :
      psiRaw a u = ∑ n ∈ F, if (n : ℝ) ≤ u then a n else 0 := by
    simpa [F, M] using psiRaw_eq_fixed_sum a hx hu
  have hEq : EqOn (fun u : ℝ => psiRaw a u)
      (fun u => ∑ n ∈ F, if (n : ℝ) ≤ u then a n else 0) (Ioo x (x+h)) := by
    intro u hu
    exact hPoint u hu
  have hsum : (∫ u in x..x+h, psiRaw a u) =
      ∫ u in x..x+h, ∑ n ∈ F, if (n : ℝ) ≤ u then a n else 0 :=
    intervalIntegral.integral_congr_Ioo_of_le hxb hEq
  have hInt : ∀ n ∈ F, IntervalIntegrable
      (fun u : ℝ => if (n : ℝ) ≤ u then a n else 0) volume x (x+h) := by
    intro n hn
    exact if_ge_intervalIntegrable hxb (a n)
  have hTerm (n : ℕ) :
      (∫ u in x..x+h, if (n : ℝ) ≤ u then a n else 0) =
        (h : ℂ) * (a n * cutoff x h (n : ℝ)) := by
    have havg := averaged_indicator_cutoff (x := x) (h := h)
      (t := (n : ℝ)) hh (a n)
    have hmul :
        (h : ℂ) *
          ((∫ u in x..x+h, if (n : ℝ) ≤ u then a n else 0) / (h : ℂ)) =
          ∫ u in x..x+h, if (n : ℝ) ≤ u then a n else 0 := by
      field_simp [hhC]
    calc
      (∫ u in x..x+h, if (n : ℝ) ≤ u then a n else 0) =
          (h : ℂ) *
            ((∫ u in x..x+h, if (n : ℝ) ≤ u then a n else 0) / (h : ℂ)) := hmul.symm
      _ = (h : ℂ) * (a n * cutoff x h (n : ℝ)) := by rw [havg]
  rw [hsum, intervalIntegral.integral_finsetSum hInt]
  calc
    (∑ n ∈ F, ∫ u in x..x+h, if (n : ℝ) ≤ u then a n else 0) / (h : ℂ) =
        (∑ n ∈ F, (h : ℂ) * (a n * cutoff x h (n : ℝ))) / (h : ℂ) := by
      congr 1
      apply Finset.sum_congr rfl
      intro n hn
      exact hTerm n
    _ = ∑ n ∈ F, a n * cutoff x h (n : ℝ) := by
      rw [← Finset.mul_sum]
      rw [mul_div_cancel_left₀ _ hhC]

/-- The averaged sharp prefix is the same cutoff sum used by Mellin inversion.
This identifies the contour formula's Dirichlet series with a short-window
average of the original prime-log prefix. -/
theorem psiRaw_average_tsum_cutoff (a : ℕ → ℂ) (ha0 : a 0 = 0) {x h : ℝ}
    (hx : 0 ≤ x) (hh : 0 < h) :
    (∫ u in x..x+h, psiRaw a u) / (h : ℂ) =
      ∑' n, a n * cutoff x h (n : ℝ) := by
  classical
  let F : Finset ℕ := Finset.Icc 1 ⌊x+h⌋₊
  have hzero (n : ℕ) (hn : n ∉ F) : a n * cutoff x h (n : ℝ) = 0 := by
    by_cases hn0 : n = 0
    · simp [hn0, ha0]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have htop : ⌊x+h⌋₊ < n := by
        by_contra hnot
        have hnTop : n ≤ ⌊x+h⌋₊ := le_of_not_gt hnot
        exact hn (by simp [F, hn1, hnTop])
      have hx0 : 0 ≤ x + h := by linarith
      have hnReal : x + h < (n : ℝ) := (Nat.floor_lt hx0).mp htop
      have htop' : (x + h) - (n : ℝ) ≤ 0 := by linarith
      have hx' : x - (n : ℝ) ≤ 0 := by linarith
      rw [cutoff]
      simp only [triangle, max_eq_right htop', max_eq_right hx', sub_self, ofReal_zero,
        zero_sub, zero_div]
      exact mul_zero _
  rw [psiRaw_average_cutoff a hx hh]
  exact (tsum_eq_sum (s := F) hzero).symm

/-- The Mellin transform of the averaged cutoff. -/
def kernel (x h : ℝ) (s : ℂ) : ℂ :=
  (((x + h : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)) / ((h : ℂ) * s * (s + 1))

private theorem shift_nonzero {s : ℂ} (hs : 0 < s.re) : s + 1 ≠ 0 := by
  intro he
  have hz := congrArg Complex.re he
  simp only [add_re, one_re, zero_re] at hz
  linarith

private theorem triangle_one_hasMellin {s : ℂ} (hs : 0 < s.re) :
    HasMellin (triangle 1) s (1 / (s * (s + 1))) := by
  have h1 := hasMellin_one_Ioc hs
  have h2 := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simp only [one_re]; linarith)
  have hdiff := hasMellin_sub h1.1 h2.1
  have heq : EqOn (triangle 1)
      (fun t => (Ioc 0 1).indicator (fun _ : ℝ => 1 : ℝ → ℂ) t -
        (Ioc 0 1).indicator (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) t) (Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := ht
    by_cases ht1 : t ≤ 1
    · have hm : t ∈ Ioc (0 : ℝ) 1 := ⟨ht0, ht1⟩
      simp [triangle, hm, max_eq_left (sub_nonneg.mpr ht1)]
    · have hm : t ∉ Ioc (0 : ℝ) 1 := fun h => ht1 h.2
      simp [triangle, hm, max_eq_right (sub_nonpos.mpr (le_of_not_ge ht1))]
  have heqMul : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • triangle 1 t) _ (Ioi 0) :=
    fun t ht => congrArg (fun w : ℂ => (t : ℂ) ^ (s - 1) • w) (heq ht)
  refine ⟨(integrableOn_congr_fun heqMul measurableSet_Ioi).2 hdiff.1, ?_⟩
  have h0 : s ≠ 0 := fun hz => by simp [hz] at hs
  calc
    mellin (triangle 1) s = _ := setIntegral_congr_fun measurableSet_Ioi heqMul
    _ = _ := hdiff.2
    _ = _ := by
      rw [h1.2, h2.2]
      field_simp [h0, shift_nonzero hs]
      ring

/-- The Mellin transform of the triangle on a positive interval. -/
theorem triangle_hasMellin {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (triangle x) s ((x : ℂ) ^ (s + 1) / (s * (s + 1))) := by
  have h1 := triangle_one_hasMellin hs
  have hxInv : 0 < x⁻¹ := inv_pos.mpr hx
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hscale : triangle x = fun t => (x : ℂ) • triangle 1 (x⁻¹ * t) := by
    funext t
    have hxmul : x * (1 - x⁻¹ * t) = x - t := by field_simp [hx.ne']
    simp only [triangle, smul_eq_mul, ← ofReal_mul, mul_max_of_nonneg _ _ hx.le,
      mul_zero, hxmul]
  have hscaled := (MellinConvergent.comp_mul_left hxInv).mpr h1.1
  have hsmul := hasMellin_const_smul hscaled (x : ℂ)
  refine ⟨hscale ▸ hsmul.1, ?_⟩
  rw [hscale, hsmul.2, mellin_comp_mul_left _ _ hxInv, h1.2, ofReal_inv,
    inv_cpow_ofReal_nonneg hx.le, cpow_neg, inv_inv, cpow_add _ _ hxC, cpow_one]
  simp only [smul_eq_mul]
  ring

/-- Exact Mellin transform of the continuous cutoff, including convergence. -/
theorem cutoff_hasMellin {x h : ℝ} (hx : 0 < x) (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (cutoff x h) s (kernel x h s) := by
  have hLeft := triangle_hasMellin hx hs
  have hRight := triangle_hasMellin (add_pos hx hh) hs
  have hsub := hasMellin_sub hRight.1 hLeft.1
  refine ⟨hsub.1.div_const _, ?_⟩
  change mellin (fun t => (triangle (x + h) t - triangle x t) / (h : ℂ)) s = _
  rw [mellin_div_const, hsub.2, hRight.2, hLeft.2, ← sub_div, div_div, kernel]
  congr 1
  ring

/-- The kernel can also be written as an interval average of `y^s/s`. -/
theorem kernel_eq_interval {x h : ℝ} {s : ℂ} (hs : 0 < s.re) :
    kernel x h s = (∫ y in x..x+h, (y : ℂ) ^ s) / ((h : ℂ) * s) := by
  rw [integral_cpow (Or.inl (show -1 < s.re by linarith)), div_div, kernel]
  congr 1
  ring

/-- Averaging the Perron zero term over the smoothing window gives exactly the
same kernel used in the skirt model. -/
theorem averaged_zero_kernel {x h : ℝ} {rho : ℂ} (hrho : 0 < rho.re) :
    (∫ y in x..x+h, (y : ℂ) ^ rho / rho) / (h : ℂ) = kernel x h rho := by
  have hint : (∫ y in x..x+h, (y : ℂ) ^ rho / rho) =
      (∫ y in x..x+h, (y : ℂ) ^ rho) / rho := by
    rw [show (fun y : ℝ => (y : ℂ) ^ rho / rho) =
      fun y : ℝ => rho⁻¹ * (y : ℂ) ^ rho by
        funext y
        rw [div_eq_mul_inv]
        ring,
      intervalIntegral.integral_const_mul, mul_comm, div_eq_mul_inv]
  calc
    (∫ y in x..x+h, (y : ℂ) ^ rho / rho) / (h : ℂ)
        = ((∫ y in x..x+h, (y : ℂ) ^ rho) / rho) / (h : ℂ) := by rw [hint]
    _ = (∫ y in x..x+h, (y : ℂ) ^ rho) / ((h : ℂ) * rho) := by
        rw [div_div]
        congr 1
        ring
    _ = kernel x h rho := by
      rw [kernel_eq_interval hrho]

/-- Averaging a finite explicit zero sum turns every Perron term into the
corresponding annulus kernel, with multiplicities preserved. -/
theorem averaged_finite_zero_sum {x h : ℝ} (hx : 0 < x) (hh : 0 < h)
    (S : Finset ℂ) (mult : ℂ → ℕ)
    (hρ : ∀ ρ ∈ S, 0 < ρ.re) :
    (∫ u in x..x+h,
      ∑ ρ ∈ S, (mult ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)) / (h : ℂ) =
      ∑ ρ ∈ S, (mult ρ : ℂ) * kernel x h ρ := by
  have hInt : ∀ ρ ∈ S, IntervalIntegrable
      (fun u : ℝ => (mult ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)) volume x (x+h) := by
    intro ρ hρmem
    have hcont : Continuous
        (fun u : ℝ => (mult ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)) :=
      continuous_const.mul
        ((Complex.continuous_ofReal_cpow_const (hρ ρ hρmem)).div_const ρ)
    exact hcont.intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hInt, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro ρ hρmem
  rw [intervalIntegral.integral_const_mul, mul_div_assoc,
    averaged_zero_kernel (hρ ρ hρmem)]

/-- The interval form bounds the kernel by one power of the vertical denominator. -/
theorem norm_kernel_le {x h : ℝ} (hx : 0 < x) (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    ‖kernel x h s‖ ≤ (x + h) ^ s.re / ‖s‖ := by
  have h0 : s ≠ 0 := fun hz => by simp [hz] at hs
  have hb : ∀ y ∈ uIoc x (x + h), ‖(y : ℂ) ^ s‖ ≤ (x + h) ^ s.re := by
    intro y hy
    rw [uIoc_of_le (le_add_of_nonneg_right hh.le)] at hy
    have hy0 := hx.trans hy.1
    rw [norm_cpow_eq_rpow_re_of_pos hy0]
    exact Real.rpow_le_rpow hy0.le hy.2 hs.le
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [show x + h - x = h by ring, abs_of_pos hh] at hi
  rw [kernel_eq_interval hs, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  calc
    _ ≤ (x + h) ^ s.re * h / (h * ‖s‖) :=
      div_le_div_of_nonneg_right hi (mul_nonneg hh.le (norm_nonneg s))
    _ = _ := by field_simp [hh.ne', norm_ne_zero_iff.mpr h0]

/-- The difference form gives quadratic vertical decay. -/
theorem norm_kernel_le_tail {x h : ℝ} (hx : 0 < x) (hh : 0 < h) {s : ℂ} :
    ‖kernel x h s‖ ≤
      ((x + h) ^ (s.re + 1) + x ^ (s.re + 1)) / (h * ‖s‖ * ‖s + 1‖) := by
  rw [kernel, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_cpow_eq_rpow_re_of_pos (add_pos hx hh), norm_cpow_eq_rpow_re_of_pos hx,
    Complex.add_re, Complex.one_re]

theorem cutoff_continuous (x h : ℝ) : Continuous (cutoff x h) := by
  unfold cutoff triangle
  fun_prop

theorem kernel_verticalIntegrable {x h σ : ℝ} (hx : 0 < x) (hh : 0 < h) (hσ : 0 < σ) :
    VerticalIntegrable (kernel x h) σ := by
  let A := (x + h) ^ (σ + 1) + x ^ (σ + 1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have h₀ (t : ℝ) : ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    exact hσ.ne' this
  have h₁ (t : ℝ) : ((σ : ℂ) + (t : ℂ) * I) + 1 ≠ 0 := by
    apply shift_nonzero
    simpa using hσ
  have hcontinuous : Continuous (fun t : ℝ => kernel x h ((σ : ℂ) + (t : ℂ) * I)) := by
    let line (t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hline : Continuous line := continuous_const.add (continuous_ofReal.mul continuous_const)
    have hshift : Continuous (fun t => line t + 1) := hline.add continuous_const
    have hp (b : ℝ) (hb : 0 < b) : Continuous (fun t => (b : ℂ) ^ (line t + 1)) := by
      simp_rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hb.ne')]
      exact continuous_exp.comp (continuous_const.mul hshift)
    change Continuous fun t => kernel x h (line t)
    unfold kernel
    refine ((hp (x + h) (add_pos hx hh)).sub (hp x hx)).div
      ((continuous_const.mul hline).mul hshift) fun t => ?_
    exact mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hh.ne') (h₀ t)) (h₁ t)
  have hb := (integrable_inv_one_add_mul_sq (inv_ne_zero hσ.ne')).const_mul (A / (h * σ ^ 2))
  apply hb.mono' hcontinuous.aestronglyMeasurable
  filter_upwards with t
  let z : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hzRe : z.re = σ := by simp [z]
  have hzIm : z.im = t := by simp [z]
  have hzSquare : ‖z‖ ^ 2 = σ ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, normSq_apply, hzRe, hzIm]
    ring
  have hzNextSquare : ‖z + 1‖ ^ 2 = (σ + 1) ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero, hzRe, hzIm]
    ring
  have hn : ‖z‖ ≤ ‖z + 1‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hzSquare, hzNextSquare]
    nlinarith
  have hden : h * σ ^ 2 * (1 + (σ⁻¹ * t) ^ 2) ≤ h * ‖z‖ * ‖z + 1‖ := by
    calc
      _ = h * (σ ^ 2 + t ^ 2) := by field_simp [hσ.ne']
      _ = h * (‖z‖ * ‖z‖) := by rw [← hzSquare, pow_two]
      _ ≤ h * (‖z‖ * ‖z + 1‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (norm_nonneg _)) hh.le
      _ = _ := by ring
  calc
    _ ≤ A / (h * ‖z‖ * ‖z + 1‖) := by simpa [hzRe, A] using norm_kernel_le_tail hx hh (s := z)
    _ ≤ A / (h * σ ^ 2 * (1 + (σ⁻¹ * t) ^ 2)) :=
      div_le_div_of_nonneg_left hA (by positivity) hden
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- The inverse Mellin integral recovers the continuous cutoff at every positive point. -/
theorem mellinInv_kernel_eq {x h σ y : ℝ} (hx : 0 < x) (hh : 0 < h) (hσ : 0 < σ)
    (hy : 0 < y) : mellinInv σ (kernel x h) y = cutoff x h y := by
  have hline (t : ℝ) : mellin (cutoff x h) ((σ : ℂ) + (t : ℂ) * I) =
      kernel x h ((σ : ℂ) + (t : ℂ) * I) :=
    (cutoff_hasMellin hx hh (by simpa using hσ)).2
  have hvert : VerticalIntegrable (mellin (cutoff x h)) σ := by
    unfold VerticalIntegrable
    simp only [hline]
    exact kernel_verticalIntegrable hx hh hσ
  have hm := (cutoff_hasMellin hx hh (s := (σ : ℂ)) (by simpa using hσ)).1
  have hi := mellinInv_mellin_eq σ (cutoff x h) hy hm hvert (cutoff_continuous x h).continuousAt
  simpa only [mellinInv, hline] using hi

theorem cutoff_eq_one {x h t : ℝ} (hh : 0 < h) (ht : t ≤ x) : cutoff x h t = 1 := by
  unfold cutoff triangle
  rw [max_eq_left (by linarith : 0 ≤ x + h - t), max_eq_left (sub_nonneg.mpr ht),
    ← ofReal_sub, show x + h - t - (x - t) = h by ring,
    div_self (ofReal_ne_zero.mpr hh.ne')]

theorem cutoff_eq_zero {x h t : ℝ} (hh : 0 ≤ h) (ht : x + h ≤ t) : cutoff x h t = 0 := by
  unfold cutoff triangle
  rw [max_eq_right (sub_nonpos.mpr ht), max_eq_right (by linarith : x - t ≤ 0)]
  simp

theorem norm_cutoff_le_one (x : ℝ) {h : ℝ} (hh : 0 < h) (t : ℝ) : ‖cutoff x h t‖ ≤ 1 := by
  by_cases ht : t ≤ x
  · simp [cutoff_eq_one hh ht]
  by_cases hu : x + h ≤ t
  · simp [cutoff_eq_zero hh.le hu]
  unfold cutoff triangle
  have hp : 0 ≤ x + h - t := by linarith [le_of_not_ge hu]
  rw [max_eq_left hp, max_eq_right (sub_nonpos.mpr (le_of_not_ge ht)), ofReal_zero,
    sub_zero, ← ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (div_le_one hh).mpr (by linarith [le_of_not_ge ht])

theorem kernel_at_one {x h : ℝ} (hh : 0 < h) : kernel x h 1 = (x + h / 2 : ℝ) := by
  have hhC : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  rw [kernel, show (1 : ℂ) + 1 = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast, cpow_natCast]
  push_cast
  field_simp [hhC]
  ring

theorem kernel_analytic {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    AnalyticOnNhd ℂ (kernel x h) {s | 0 < s.re} := by
  intro s hs
  have hsR : 0 < s.re := hs
  have hs0 : s ≠ 0 := fun hz => by simp [hz] at hsR
  have hshift : AnalyticAt ℂ (fun z : ℂ => z + 1) s := analyticAt_id.add analyticAt_const
  have hp (a : ℝ) (ha : 0 < a) : AnalyticAt ℂ (fun z : ℂ => (a : ℂ) ^ (z + 1)) s := by
    simp_rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr ha.ne')]
    exact (analyticAt_const.mul hshift).cexp'
  exact ((hp (x + h) (add_pos hx hh)).sub (hp x hx)).div
    ((analyticAt_const.mul analyticAt_id).mul hshift)
    (mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hh.ne') hs0) (shift_nonzero hsR))

end

end GoldbachSmoothing

namespace GoldbachSmoothing

open Complex
open scoped BigOperators

/-- The weight changes a sharp sum only on the next `h` units. -/
theorem norm_cutoff_sub_sharp (a : ℕ → ℂ) (X : ℕ) {h M : ℝ} (hh : 0 < h) (hM : 0 ≤ M)
    (ha : ∀ n : ℕ, (n : ℝ) ≤ (X : ℝ) + h → ‖a n‖ ≤ M) :
    ‖(∑' n, a n * cutoff (X : ℝ) h n) - ∑ n ∈ Finset.range (X + 1), a n‖ ≤ h * M := by
  let B := ⌊(X : ℝ) + h⌋₊
  have hXB : X ≤ B := Nat.le_floor (le_add_of_nonneg_right hh.le)
  have hB : (B : ℝ) ≤ (X : ℝ) + h := Nat.floor_le (by positivity)
  have hfinite : (∑' n, a n * cutoff (X : ℝ) h n) =
      ∑ n ∈ Finset.range (B + 1), a n * cutoff (X : ℝ) h n := by
    apply tsum_eq_sum
    intro n hn
    have hnB : B + 1 ≤ n := by
      rw [Finset.mem_range] at hn
      omega
    have hnBR : (B : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnB
    have htop : (X : ℝ) + h < (B : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [cutoff_eq_zero hh.le (htop.le.trans hnBR), mul_zero]
  have hbelow : (∑ n ∈ Finset.range (X + 1), a n * cutoff (X : ℝ) h n) =
      ∑ n ∈ Finset.range (X + 1), a n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnX : n ≤ X := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [cutoff_eq_one hh (by exact_mod_cast hnX), mul_one]
  have hcount : ((Finset.Ico (X + 1) (B + 1)).card : ℝ) ≤ h := by
    rw [Nat.card_Ico, Nat.add_sub_add_right, Nat.cast_sub hXB]
    linarith
  rw [hfinite, ← Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right hXB 1),
    hbelow, add_sub_cancel_left]
  calc
    _ ≤ ∑ n ∈ Finset.Ico (X + 1) (B + 1), ‖a n * cutoff (X : ℝ) h n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Ico (X + 1) (B + 1), M := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hnB : n ≤ B := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hn).2
      have hnBR : (n : ℝ) ≤ (B : ℝ) := by exact_mod_cast hnB
      rw [norm_mul]
      calc
        _ ≤ ‖a n‖ * 1 := mul_le_mul_of_nonneg_left (norm_cutoff_le_one X hh n) (norm_nonneg _)
        _ ≤ M := by simpa only [mul_one] using ha n (hnBR.trans hB)
    _ = ((Finset.Ico (X + 1) (B + 1)).card : ℝ) * M := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount hM

end GoldbachSmoothing

namespace GoldbachSmoothing

open Complex MeasureTheory Set Filter
open scoped Topology

noncomputable section

private theorem term_norm_vertical (a : ℕ → ℂ) (σ t : ℝ) (n : ℕ) :
    ‖LSeries.term a ((σ : ℂ) + (t : ℂ) * I) n‖ = ‖LSeries.term a (σ : ℂ) n‖ := by
  by_cases hn : n = 0
  · subst n
    simp
  · simp only [LSeries.term_of_ne_zero hn, norm_div,
      norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), add_re, ofReal_re, mul_I_re, ofReal_im,
      neg_zero, add_zero]

private theorem term_continuous_vertical (a : ℕ → ℂ) (σ : ℝ) (n : ℕ) :
    Continuous (fun t : ℝ => LSeries.term a ((σ : ℂ) + (t : ℂ) * I) n) := by
  by_cases hn : n = 0
  · subst n
    simpa only [LSeries.term_zero] using (continuous_const : Continuous fun _ : ℝ => (0 : ℂ))
  · have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hline : Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * I) :=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    simp_rw [LSeries.term_of_ne_zero hn, cpow_def_of_ne_zero hnC]
    exact continuous_const.div (continuous_exp.comp (continuous_const.mul hline))
      (fun _ => exp_ne_zero _)

theorem integrable_LSeries_mul_kernel (a : ℕ → ℂ) {x h σ : ℝ} (hx : 0 < x) (hh : 0 < h)
    (hσ : 0 < σ) (hAbs : Summable fun n => ‖LSeries.term a (σ : ℂ) n‖) :
    Integrable (fun t : ℝ => LSeries a ((σ : ℂ) + (t : ℂ) * I) *
      kernel x h ((σ : ℂ) + (t : ℂ) * I)) := by
  let z (t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hK : Integrable (fun t : ℝ => kernel x h (z t)) := kernel_verticalIntegrable hx hh hσ
  have hc : Continuous (fun t : ℝ => LSeries a (z t)) := by
    exact continuous_tsum (term_continuous_vertical a σ) hAbs
      (fun n t => le_of_eq (term_norm_vertical a σ t n))
  refine (hK.norm.const_mul (∑' n, ‖LSeries.term a (σ : ℂ) n‖)).mono'
    (hc.aestronglyMeasurable.mul hK.aestronglyMeasurable) ?_
  filter_upwards with t
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hS : Summable (fun n => ‖LSeries.term a (z t) n‖) :=
    hAbs.congr (fun n => (term_norm_vertical a σ t n).symm)
  exact (norm_tsum_le_tsum_norm hS).trans_eq (tsum_congr (term_norm_vertical a σ t))

/-- Mellin inversion with an absolutely convergent Dirichlet series. -/
theorem cutoff_tsum_eq_vertical (a : ℕ → ℂ) (ha0 : a 0 = 0)
    {x h σ : ℝ} (hx : 0 < x) (hh : 0 < h) (hσ : 0 < σ)
    (hAbs : Summable fun n => ‖LSeries.term a (σ : ℂ) n‖) :
    (∑' n, a n * cutoff x h n) =
      (1 / (2 * Real.pi)) • (∫ t : ℝ,
        LSeries a ((σ : ℂ) + (t : ℂ) * I) * kernel x h ((σ : ℂ) + (t : ℂ) * I)) := by
  let z (t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * I
  let F (n : ℕ) (t : ℝ) : ℂ := LSeries.term a (z t) n * kernel x h (z t)
  have hK : Integrable (fun t : ℝ => kernel x h (z t)) := kernel_verticalIntegrable hx hh hσ
  have hN (n : ℕ) (t : ℝ) : ‖F n t‖ =
      ‖LSeries.term a (σ : ℂ) n‖ * ‖kernel x h (z t)‖ := by
    dsimp only [F]
    rw [norm_mul, term_norm_vertical]
  have hF (n : ℕ) : Integrable (F n) := by
    refine (hK.norm.const_mul ‖LSeries.term a (σ : ℂ) n‖).mono' ?_ ?_
    · exact (term_continuous_vertical a σ n).aestronglyMeasurable.mul hK.aestronglyMeasurable
    · filter_upwards with t
      exact le_of_eq (hN n t)
  have hFsum : Summable fun n => ∫ t : ℝ, ‖F n t‖ := by
    simp_rw [hN, integral_const_mul]
    exact hAbs.mul_right _
  have hInv (n : ℕ) : a n * cutoff x h n =
      (1 / (2 * Real.pi)) • (∫ t : ℝ, F n t) := by
    by_cases hn : n = 0
    · subst n
      simp [F, ha0]
    have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [← mellinInv_kernel_eq hx hh hσ hnR]
    unfold mellinInv
    simp only [F, z, LSeries.term_def₀ ha0, ofReal_natCast, smul_eq_mul, mul_assoc]
    rw [integral_const_mul]
    simp only [Algebra.smul_def]
    ring
  calc
    _ = ∑' n, (1 / (2 * Real.pi)) • (∫ t : ℝ, F n t) := tsum_congr hInv
    _ = (1 / (2 * Real.pi)) • (∑' n, ∫ t : ℝ, F n t) := tsum_const_smul'' _
    _ = (1 / (2 * Real.pi)) • (∫ t : ℝ, ∑' n, F n t) :=
      congrArg ((1 / (2 * Real.pi)) • ·) (integral_tsum_of_summable_integral_norm hF hFsum)
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      simp only [F, z, LSeries, tsum_mul_right]

end

end GoldbachSmoothing

namespace GoldbachSmoothing

open Complex DirichletCharacter MeasureTheory ArithmeticFunction
open scoped BigOperators

noncomputable section

def twistedCoefficient {q : ℕ} (χ : DirichletCharacter ℂ q) : ℕ → ℂ :=
  (fun n : ℕ => χ (n : ZMod q)) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))

theorem twistedCoefficient_zero {q : ℕ} (χ : DirichletCharacter ℂ q) :
    twistedCoefficient χ 0 = 0 := by
  simp [twistedCoefficient]

/-- Finite sharp cutoff of the von Mangoldt twist, with character values
written on integers so that change of conductor is explicit. -/
noncomputable def lambdaTwistCutoff {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 X,
    (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ℤ)

/-- An induced character agrees with its primitive character on integers
coprime to the larger modulus and vanishes on the remaining classes. -/
theorem changeLevel_apply_nat_formula {r q : ℕ} (χ : DirichletCharacter ℂ r)
    (hrq : r ∣ q) (n : ℕ) :
    (changeLevel hrq χ : DirichletCharacter ℂ q) (n : ℤ) =
      if Nat.Coprime n q then χ (n : ℤ) else 0 := by
  by_cases hcop : Nat.Coprime n q
  · rw [if_pos hcop]
    exact changeLevel_eq_cast_of_dvd' χ hrq
      (Nat.isCoprime_iff_coprime.mpr hcop)
  · rw [if_neg hcop]
    apply (apply_eq_zero_iff (χ := changeLevel hrq χ) (a := (n : ℤ))).2
    intro h
    exact hcop (Nat.isCoprime_iff_coprime.mp h)

theorem changeLevel_apply_natCast_formula {r q : ℕ} (χ : DirichletCharacter ℂ r)
    (hrq : r ∣ q) (n : ℕ) :
    (changeLevel hrq χ : DirichletCharacter ℂ q) (n : ZMod q) =
      if Nat.Coprime n q then χ (n : ZMod r) else 0 := by
  simpa only [Int.cast_natCast] using changeLevel_apply_nat_formula χ hrq n

/-- Exact finite Euler-factor correction when a primitive twist is lifted to
a multiple modulus. The correction is supported only on integers sharing a
factor with the larger modulus. -/
theorem lambdaTwistCutoff_changeLevel_diff {r q : ℕ}
    (χ : DirichletCharacter ℂ r) (hrq : r ∣ q) (X : ℕ) :
    lambdaTwistCutoff χ X - lambdaTwistCutoff (changeLevel hrq χ) X =
      ∑ n ∈ Finset.Icc 1 X,
        if Nat.Coprime n q then 0 else
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ℤ) := by
  unfold lambdaTwistCutoff
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro n hn
  rw [changeLevel_apply_nat_formula χ hrq n]
  by_cases hcop : Nat.Coprime n q
  · simp only [if_pos hcop, sub_self]
  · simp only [if_neg hcop, mul_zero, sub_zero]

/-- The integer cutoff agrees with the `psiRaw` prefix used by the smoothed
explicit formula. -/
theorem lambdaTwistCutoff_eq_psiRaw {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X : ℕ) :
    lambdaTwistCutoff χ X = psiRaw (twistedCoefficient χ) (X : ℝ) := by
  simp [lambdaTwistCutoff, psiRaw, twistedCoefficient, mul_comm]

/-- The same conductor correction for the sharp prime-log prefix used in the
explicit formula. -/
theorem psiRaw_changeLevel_diff {r q : ℕ} (χ : DirichletCharacter ℂ r)
    (hrq : r ∣ q) (X : ℕ) :
    psiRaw (twistedCoefficient χ) (X : ℝ) -
      psiRaw (twistedCoefficient (changeLevel hrq χ)) (X : ℝ) =
        ∑ n ∈ Finset.Icc 1 X,
          if Nat.Coprime n q then 0 else
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ℤ) := by
  rw [← lambdaTwistCutoff_eq_psiRaw χ X,
    ← lambdaTwistCutoff_eq_psiRaw (changeLevel hrq χ) X]
  exact lambdaTwistCutoff_changeLevel_diff χ hrq X

/-- The conductor correction also holds pointwise for real prefix cutoffs,
with its support restricted to non-units modulo the larger modulus. -/
theorem psiRaw_changeLevel_diff_real {r q : ℕ} (χ : DirichletCharacter ℂ r)
    (hrq : r ∣ q) (u : ℝ) :
    psiRaw (twistedCoefficient χ) u -
      psiRaw (twistedCoefficient (changeLevel hrq χ)) u =
        ∑ n ∈ Finset.Icc 1 ⌊u⌋₊,
          if Nat.Coprime n q then 0 else
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ℤ) := by
  classical
  unfold psiRaw
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro n hn
  simp only [twistedCoefficient, Pi.mul_apply]
  rw [changeLevel_apply_natCast_formula χ hrq n]
  by_cases hcop : Nat.Coprime n q
  · simp only [if_pos hcop, sub_self]
  · simp only [if_neg hcop, mul_zero, sub_zero]
    simp only [Int.cast_natCast]
    ring

/-- Pointwise form of the Euler correction for the von Mangoldt coefficient. -/
theorem twistedCoefficient_changeLevel_diff {r q : ℕ}
    (χ : DirichletCharacter ℂ r) (hrq : r ∣ q) (n : ℕ) :
    twistedCoefficient χ n - twistedCoefficient (changeLevel hrq χ) n =
      if Nat.Coprime n q then 0 else
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ℤ) := by
  simp only [twistedCoefficient, Pi.mul_apply]
  rw [changeLevel_apply_natCast_formula χ hrq n]
  by_cases hcop : Nat.Coprime n q
  · simp only [if_pos hcop, sub_self]
  · simp only [if_neg hcop, mul_zero, sub_zero]
    simp only [Int.cast_natCast]
    ring

/-- Exact conductor correction for a smoothly cut off prime-log prefix. It is
supported only on non-units modulo the larger modulus. -/
theorem smoothed_tsum_changeLevel_diff {r q : ℕ}
    (χ : DirichletCharacter ℂ r) (hrq : r ∣ q) {x h : ℝ}
    (hx : 0 ≤ x) (hh : 0 < h) :
    (∑' n, twistedCoefficient χ n * cutoff x h (n : ℝ)) -
      ∑' n, twistedCoefficient (changeLevel hrq χ) n * cutoff x h (n : ℝ) =
        ∑ n ∈ Finset.Icc 1 ⌊x+h⌋₊,
          (if Nat.Coprime n q then 0 else
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ℤ)) *
              cutoff x h (n : ℝ) := by
  let F : Finset ℕ := Finset.Icc 1 ⌊x+h⌋₊
  have hPrimitive := psiRaw_average_tsum_cutoff (twistedCoefficient χ)
    (twistedCoefficient_zero χ) hx hh
  have hInduced := psiRaw_average_tsum_cutoff
    (twistedCoefficient (changeLevel hrq χ))
    (twistedCoefficient_zero (changeLevel hrq χ)) hx hh
  rw [← hPrimitive, ← hInduced]
  rw [psiRaw_average_cutoff (twistedCoefficient χ) hx hh,
    psiRaw_average_cutoff (twistedCoefficient (changeLevel hrq χ)) hx hh]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro n hn
  rw [← sub_mul, twistedCoefficient_changeLevel_diff χ hrq n]

noncomputable def conductorBadLambdaMass (q X : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (X + 1),
    if Nat.Coprime n q then 0 else vonMangoldt n

private theorem conductor_bad_primepower_minfac_dvd {n q : ℕ}
    (hpow : IsPrimePow n) (hbad : ¬ Nat.Coprime n q) : n.minFac ∣ q := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpow
  have hpdvd : p ∣ q := by
    by_contra hpdvd
    have hpc : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr hpdvd
    apply hbad
    exact (Nat.coprime_pow_left_iff hk p q).mpr hpc
  simpa [hp.pow_minFac hk.ne'] using hpdvd

private theorem conductorBadLambdaMass_eq_primeFactors {q X : ℕ} (hq : q ≠ 0) :
    conductorBadLambdaMass q X =
      ∑ p ∈ q.primeFactors, ∑ k ∈ Finset.range (Nat.log p X), Real.log p := by
  classical
  unfold conductorBadLambdaMass
  let s : Finset ℕ := (Finset.range (X + 1)).filter
    (fun n => vonMangoldt n ≠ 0 ∧ ¬ Nat.Coprime n q)
  let t : Finset (Σ p : ℕ, ℕ) := Finset.sigma q.primeFactors
    (fun p => Finset.range (Nat.log p X))
  have hfilter :
      (∑ n ∈ Finset.range (X + 1),
        if Nat.Coprime n q then 0 else vonMangoldt n) =
      ∑ n ∈ s, vonMangoldt n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro n hn
    by_cases hΛ : vonMangoldt n = 0 <;> by_cases hcop : Nat.Coprime n q <;>
      simp [s, hΛ, hcop]
  rw [hfilter]
  have hbij := Finset.sum_bij'
    (s := s) (t := t)
    (f := fun n => vonMangoldt n)
    (g := fun pair => Real.log pair.1)
    (fun n hn => ⟨n.minFac, n.factorization n.minFac - 1⟩)
    (fun pair hp => pair.1 ^ (pair.2 + 1))
    (by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnr, ⟨hΛ, hbad⟩⟩
      have hpow : IsPrimePow n := vonMangoldt_ne_zero_iff.mp hΛ
      have hpdvdq : n.minFac ∣ q := conductor_bad_primepower_minfac_dvd hpow hbad
      have hprime : Nat.Prime n.minFac := Nat.minFac_prime hpow.ne_one
      have hnle : n ≤ X := by
        have := Finset.mem_range.mp hnr
        omega
      have hfacle : n.factorization n.minFac ≤ Nat.log n.minFac X :=
        Nat.le_log_of_pow_le hprime.one_lt (by
          rw [hpow.minFac_pow_factorization_eq]
          exact hnle)
      rw [Finset.mem_sigma]
      constructor
      · exact Nat.mem_primeFactors.mpr ⟨hprime, hpdvdq, hq⟩
      · rw [Finset.mem_range]
        simp
        have hfacpos : 0 < n.factorization n.minFac :=
          Nat.pos_iff_ne_zero.mpr (Nat.factorization_minFac_ne_zero hpow.one_lt)
        omega)
    (by
      intro pair hp
      rw [Finset.mem_sigma] at hp
      rcases hp with ⟨hpF, hkrange⟩
      rcases Nat.mem_primeFactors.mp hpF with ⟨hprime, hpdvdq, hq0⟩
      have hklt : pair.2 < Nat.log pair.1 X := Finset.mem_range.mp hkrange
      have hX : X ≠ 0 := by
        intro hzero
        subst X
        simp at hklt
      have hpowle : pair.1 ^ (pair.2 + 1) ≤ X :=
        Nat.pow_le_of_le_log hX (by omega)
      rw [Finset.mem_filter]
      constructor
      · rw [Finset.mem_range]
        omega
      · constructor
        · apply vonMangoldt_ne_zero_iff.mpr
          exact ⟨pair.1, pair.2 + 1, Nat.prime_iff.mp hprime, by omega, rfl⟩
        · intro hcop
          have hpc : Nat.Coprime pair.1 q :=
            (Nat.coprime_pow_left_iff (by omega) pair.1 q).mp hcop
          exact (hprime.coprime_iff_not_dvd.mp hpc) hpdvdq)
    (by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnr, ⟨hΛ, hbad⟩⟩
      have hpow : IsPrimePow n := vonMangoldt_ne_zero_iff.mp hΛ
      dsimp
      rw [Nat.sub_one_add_one (Nat.factorization_minFac_ne_zero hpow.one_lt)]
      exact hpow.minFac_pow_factorization_eq)
    (by
      intro pair hp
      rw [Finset.mem_sigma] at hp
      rcases hp with ⟨hpF, hkrange⟩
      rcases pair with ⟨p, k⟩
      rcases Nat.mem_primeFactors.mp hpF with ⟨hprime, hpdvdq, hq0⟩
      have hmin : (p ^ (k + 1)).minFac = p := hprime.pow_minFac (by omega)
      have hfac : (p ^ (k + 1)).factorization p = k + 1 := by
        rw [hprime.factorization_pow]
        simp [hprime.factorization]
      dsimp
      rw [hmin, hfac]
      rfl)
    (by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnr, ⟨hΛ, hbad⟩⟩
      have hpow : IsPrimePow n := vonMangoldt_ne_zero_iff.mp hΛ
      simp [ArithmeticFunction.vonMangoldt_apply, hpow])
  simpa [t, Finset.sum_sigma] using hbij

private theorem conductor_natLog_mul_realLog_le {p X : ℕ}
    (hp : Nat.Prime p) (hX : 1 ≤ X) :
    (Nat.log p X : ℝ) * Real.log p ≤ Real.log X := by
  have hpow : p ^ Nat.log p X ≤ X :=
    Nat.pow_le_of_le_log (by omega) (Nat.le_refl _)
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hpowR : (p : ℝ) ^ Nat.log p X ≤ (X : ℝ) := by exact_mod_cast hpow
  have hlog : Real.log ((p : ℝ) ^ Nat.log p X) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (pow_pos hpR _) hpowR
  rw [Real.log_pow] at hlog
  simpa using hlog

theorem conductorBadLambdaMass_le_primeFactors_log {q X : ℕ}
    (hq : q ≠ 0) (hX : 1 ≤ X) :
    conductorBadLambdaMass q X ≤ (q.primeFactors.card : ℝ) * Real.log X := by
  rw [conductorBadLambdaMass_eq_primeFactors hq]
  calc
    (∑ p ∈ q.primeFactors, ∑ k ∈ Finset.range (Nat.log p X), Real.log p)
        = ∑ p ∈ q.primeFactors, (Nat.log p X : ℝ) * Real.log p := by
          apply Finset.sum_congr rfl
          intro p hp
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ q.primeFactors, Real.log X := by
          apply Finset.sum_le_sum
          intro p hp
          have hprime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
          exact conductor_natLog_mul_realLog_le hprime hX
    _ = (q.primeFactors.card : ℝ) * Real.log X := by simp

/-- The smooth cutoff does not enlarge the conductor Euler correction: its
complex character and cutoff weights both have norm at most one. -/
theorem norm_smoothed_tsum_changeLevel_diff_le {r q : ℕ}
    (χ : DirichletCharacter ℂ r) (hrq : r ∣ q) {x h : ℝ}
    (hx : 0 ≤ x) (hh : 0 < h)
    (hq : q ≠ 0) (hX : 1 ≤ ⌊x+h⌋₊) :
    ‖(∑' n, twistedCoefficient χ n * cutoff x h (n : ℝ)) -
      ∑' n, twistedCoefficient (changeLevel hrq χ) n * cutoff x h (n : ℝ)‖ ≤
        (q.primeFactors.card : ℝ) * Real.log (⌊x+h⌋₊ : ℕ) := by
  rw [smoothed_tsum_changeLevel_diff χ hrq hx hh]
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x+h⌋₊,
        ‖(if Nat.Coprime n q then 0 else
          (vonMangoldt n : ℂ) * χ (n : ℤ)) * cutoff x h (n : ℝ)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x+h⌋₊,
        if Nat.Coprime n q then 0 else vonMangoldt n := by
      apply Finset.sum_le_sum
      intro n hn
      by_cases hcop : Nat.Coprime n q
      · simp only [if_pos hcop, zero_mul, norm_zero, le_refl]
      · simp only [if_neg hcop]
        have hΛ : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
        have hχ : ‖χ (n : ℤ)‖ ≤ 1 := by
          simpa using χ.norm_le_one (n : ZMod r)
        have hcut : ‖cutoff x h (n : ℝ)‖ ≤ 1 := norm_cutoff_le_one x hh _
        calc
          ‖(vonMangoldt n : ℂ) * χ (n : ℤ) * cutoff x h (n : ℝ)‖ =
              ((vonMangoldt n : ℝ) * ‖χ (n : ℤ)‖) *
                ‖cutoff x h (n : ℝ)‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg hΛ]
          _ ≤ vonMangoldt n := by
            calc
              _ ≤ ((vonMangoldt n : ℝ) * 1) * 1 := by gcongr
              _ = vonMangoldt n := by simp
    _ ≤ conductorBadLambdaMass q ⌊x+h⌋₊ := by
      unfold conductorBadLambdaMass
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        simp only [Finset.mem_Icc] at hn
        simp only [Finset.mem_range]
        omega
      · intro n hn hnot
        by_cases hcop : Nat.Coprime n q
        · rw [if_pos hcop]
        · rw [if_neg hcop]
          exact vonMangoldt_nonneg
    _ ≤ (q.primeFactors.card : ℝ) * Real.log (⌊x+h⌋₊ : ℕ) :=
      conductorBadLambdaMass_le_primeFactors_log hq hX

theorem LSeries_twistedCoefficient_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (twistedCoefficient χ) s = -logDeriv (LFunction χ) s := by
  rw [twistedCoefficient, χ.LSeries_twist_vonMangoldt_eq hs,
    ← χ.deriv_LFunction_eq_deriv_LSeries hs, ← χ.LFunction_eq_LSeries hs]
  simp only [logDeriv, Pi.div_apply, neg_div]

theorem smoothed_twist_eq_vertical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    (∑' n, twistedCoefficient χ n * cutoff x h n) =
      (1 / (2 * Real.pi)) • (∫ t : ℝ,
        (-logDeriv (LFunction χ) (2 + (t : ℂ) * I)) * kernel x h (2 + (t : ℂ) * I)) := by
  have hAbs : Summable fun n => ‖LSeries.term (twistedCoefficient χ) (2 : ℂ) n‖ :=
    summable_norm_iff.mpr (χ.LSeriesSummable_twist_vonMangoldt (by norm_num))
  have hEq (t : ℝ) : LSeries (twistedCoefficient χ) (2 + (t : ℂ) * I) =
      -logDeriv (LFunction χ) (2 + (t : ℂ) * I) :=
    LSeries_twistedCoefficient_eq χ (by norm_num)
  simpa only [ofReal_ofNat, hEq] using
    cutoff_tsum_eq_vertical (twistedCoefficient χ) (twistedCoefficient_zero χ) hx hh
      (σ := 2) (by norm_num) hAbs

theorem integrable_twist_vertical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    Integrable (fun t : ℝ =>
      (-logDeriv (LFunction χ) (2 + (t : ℂ) * I)) * kernel x h (2 + (t : ℂ) * I)) := by
  have hAbs : Summable fun n => ‖LSeries.term (twistedCoefficient χ) (2 : ℂ) n‖ :=
    summable_norm_iff.mpr (χ.LSeriesSummable_twist_vonMangoldt (by norm_num))
  have hEq (t : ℝ) : LSeries (twistedCoefficient χ) (2 + (t : ℂ) * I) =
      -logDeriv (LFunction χ) (2 + (t : ℂ) * I) :=
    LSeries_twistedCoefficient_eq χ (by norm_num)
  simpa only [ofReal_ofNat, hEq] using
    integrable_LSeries_mul_kernel (twistedCoefficient χ) hx hh (σ := 2) (by norm_num) hAbs

theorem norm_twisted_smoothing_error {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ)
    (hX : 2 ≤ X) :
    ‖(∑' n, twistedCoefficient χ n * cutoff (X : ℝ) (Real.sqrt X) n) -
        ∑ n ∈ Finset.range (X + 1), twistedCoefficient χ n‖ ≤
      Real.sqrt (X : ℝ) * Real.log (2 * (X : ℝ)) := by
  have hXR : 2 ≤ (X : ℝ) := by exact_mod_cast hX
  have hsqrt : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
    calc
      _ ≤ Real.sqrt ((X : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = _ := Real.sqrt_sq (by positivity)
  apply norm_cutoff_sub_sharp _ _ (by positivity) (Real.log_nonneg (by linarith))
  intro n hn
  by_cases hn0 : n = 0
  · subst n
    rw [twistedCoefficient_zero, norm_zero]
    exact Real.log_nonneg (by linarith)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  change ‖χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  calc
    _ ≤ 1 * ArithmeticFunction.vonMangoldt n :=
      mul_le_mul_of_nonneg_right (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ Real.log (n : ℝ) := by simpa only [one_mul] using ArithmeticFunction.vonMangoldt_le_log
    _ ≤ _ := Real.log_le_log hnR (by linarith)

end

end GoldbachSmoothing


end PEqualNP.Outside


namespace PEqualNP.Outside

open Complex DirichletCharacter MeromorphicOn Set MeasureTheory
open scoped BigOperators Interval Topology

namespace Goldbach

noncomputable section

/-- Remove the pole of the principal Dirichlet L-function. -/
noncomputable def regularizedL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ := by
  classical
  exact if χ = 1 then LFunctionTrivChar₁ q else LFunction χ

noncomputable def principalFlag {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := by
  classical
  exact if χ = 1 then 1 else 0

theorem analytic_regularizedL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    AnalyticOnNhd ℂ (regularizedL χ) univ := by
  intro s _
  by_cases hχ : χ = 1
  · simpa only [regularizedL, hχ, ite_true] using (differentiable_LFunctionTrivChar₁ q).analyticAt s
  · simpa only [regularizedL, hχ, ite_false] using (differentiable_LFunction hχ).analyticAt s

theorem regularizedL_ne_zero_at_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    regularizedL χ 1 ≠ 0 := by
  by_cases hχ : χ = 1
  · simpa only [regularizedL, hχ, ite_true] using LFunctionTrivChar₁_apply_one_ne_zero q
  · simpa only [regularizedL, hχ, ite_false] using LFunction_apply_one_ne_zero hχ

private theorem LFunction_ne_zero_of_re_eq_two {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {z : ℂ} (hz : z.re = 2) : LFunction χ z ≠ 0 := by
  intro hzero
  by_cases hχ : χ = 1
  · have hz1 : z ≠ 1 := by
      intro h
      have h' := congrArg Complex.re h
      rw [hz] at h'
      norm_num at h'
    exact LFunction_ne_zero_of_one_le_re χ (Or.inr hz1) (by rw [hz]; norm_num) hzero
  · exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by rw [hz]; norm_num) hzero

private theorem regularizedL_ne_zero_of_re_eq_two {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {z : ℂ} (hz : z.re = 2) : regularizedL χ z ≠ 0 := by
  by_cases hχ : χ = 1
  · have hz1 : z ≠ 1 := by
      intro h
      have h' := congrArg Complex.re h
      rw [hz] at h'
      norm_num at h'
    have hL := LFunction_ne_zero_of_re_eq_two χ hz
    have hreg : regularizedL χ z = (z - 1) * LFunction χ z := by
      simp only [regularizedL, hχ, ite_true]
      rw [LFunctionTrivChar₁, Function.update_of_ne hz1]
    rw [hreg]
    exact mul_ne_zero (sub_ne_zero.mpr hz1) hL
  · simpa only [regularizedL, hχ, ite_false] using LFunction_ne_zero_of_re_eq_two χ hz

theorem regularizedL_analyticOrder_ne_top {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (z : ℂ) : analyticOrderAt (regularizedL χ) z ≠ ⊤ := by
  have h1 := regularizedL_ne_zero_at_one χ
  have hOrder1 : analyticOrderAt (regularizedL χ) 1 ≠ ⊤ := by
    rw [((analytic_regularizedL χ) 1 (mem_univ 1)).analyticOrderAt_eq_zero.mpr h1]
    exact ENat.zero_ne_top
  exact (analytic_regularizedL χ).analyticOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ 1) (mem_univ z) hOrder1

theorem regularizedL_analyticOrderNatAt_pos_iff {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (z : ℂ) :
    0 < analyticOrderNatAt (regularizedL χ) z ↔ regularizedL χ z = 0 := by
  constructor
  · intro h
    exact apply_eq_zero_of_analyticOrderNatAt_ne_zero h.ne'
  · intro h
    apply Nat.pos_of_ne_zero
    intro hzero
    apply ((analytic_regularizedL χ) z (mem_univ z)).analyticOrderAt_ne_zero.mpr h
    rw [← Nat.cast_analyticOrderNatAt (regularizedL_analyticOrder_ne_top χ z), hzero, Nat.cast_zero]

theorem regularizedL_divisor_apply {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {U : Set ℂ} {z : ℂ} (hz : z ∈ U) :
    divisor (regularizedL χ) U z = (analyticOrderNatAt (regularizedL χ) z : ℤ) := by
  rw [((analytic_regularizedL χ).mono (subset_univ U)).divisor_apply hz,
    ← Nat.cast_analyticOrderNatAt (regularizedL_analyticOrder_ne_top χ z),
    ENat.map_natCast, WithTop.untop₀_coe]

theorem logDeriv_regularizedL_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s ≠ 1) (hL : LFunction χ s ≠ 0) :
    logDeriv (regularizedL χ) s = logDeriv (LFunction χ) s + principalFlag χ / (s - 1) := by
  by_cases hχ : χ = 1
  · subst χ
    simp only [regularizedL, principalFlag, eq_self, ite_true, logDeriv, Pi.div_apply]
    rw [deriv_LFunctionTrivChar₁_apply_of_ne_one q hs,
      LFunctionTrivChar₁, Function.update_of_ne hs]
    field_simp [sub_ne_zero.mpr hs, hL]
  · simp [regularizedL, principalFlag, hχ]

/-- Zeros of the regularized L-function in a compact rectangle are finite.
Boundary avoidance makes every listed zero strictly interior; no zero-location
hypothesis is used. -/
theorem exists_regularizedL_rectangle_zeros {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {a c d : ℝ}
    (hLeft : ∀ z : ℂ, z.re = a → c ≤ z.im → z.im ≤ d → regularizedL χ z ≠ 0)
    (hBottom : ∀ z : ℂ, a ≤ z.re → z.re ≤ 2 → z.im = c → regularizedL χ z ≠ 0)
    (hTop : ∀ z : ℂ, a ≤ z.re → z.re ≤ 2 → z.im = d → regularizedL χ z ≠ 0) :
    ∃ S : Finset ℂ,
      (∀ z : ℂ, z ∈ S ↔ z ∈ (Icc a 2 ×ℂ Icc c d) ∧ regularizedL χ z = 0) ∧
      (∀ z ∈ S, a < z.re ∧ z.re < 2 ∧ c < z.im ∧ z.im < d) := by
  classical
  let rectangle : Set ℂ := Icc a 2 ×ℂ Icc c d
  let zeros : Set ℂ := {z | z ∈ rectangle ∧ regularizedL χ z = 0}
  have hCompact : IsCompact rectangle := isCompact_Icc.reProdIm isCompact_Icc
  have hSupportFinite := (divisor (regularizedL χ) rectangle).finiteSupport hCompact
  have hFinite : zeros.Finite := by
    apply hSupportFinite.subset
    intro z hz
    change divisor (regularizedL χ) rectangle z ≠ 0
    rw [regularizedL_divisor_apply χ hz.1]
    exact_mod_cast ((regularizedL_analyticOrderNatAt_pos_iff χ z).mpr hz.2).ne'
  let S := hFinite.toFinset
  refine ⟨S, fun z => hFinite.mem_toFinset, ?_⟩
  intro z hz
  have hmem := hFinite.mem_toFinset.mp hz
  obtain ⟨⟨hr, hi⟩, hzero⟩ := hmem
  have hLeft' : z.re ≠ a := by
    intro he
    exact (hLeft z he hi.1 hi.2) hzero
  have hRight' : z.re ≠ 2 := by
    intro he
    exact (regularizedL_ne_zero_of_re_eq_two χ he) hzero
  have hBottom' : z.im ≠ c := by
    intro he
    exact (hBottom z hr.1 hr.2 he) hzero
  have hTop' : z.im ≠ d := by
    intro he
    exact (hTop z hr.1 hr.2 he) hzero
  exact ⟨lt_of_le_of_ne hr.1 hLeft'.symm, lt_of_le_of_ne hr.2 hRight',
    lt_of_le_of_ne hi.1 hBottom'.symm, lt_of_le_of_ne hi.2 hTop'⟩

/-- Logarithmic derivative on the finite contour, with the principal pole restored. -/
noncomputable def regularizedContourLogDerivative {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  -logDeriv (regularizedL χ) z + principalFlag χ / (z - 1)

private theorem gammaFactor_ne_zero_in_right_half {q : ℕ}
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    gammaFactor χ s ≠ 0 := by
  by_cases hEven : χ.Even
  · simpa only [gammaFactor, ite_eq_left hEven] using Complex.Gammaℝ_ne_zero_of_re_pos hs
  · rw [gammaFactor, ite_eq_right hEven]
    exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp only [add_re, one_re]; linarith)

/-- Reflection across the critical line carries primitive zeros to zeros of
the inverse character. This is unconditional and keeps low-real-part zeros
available for explicit-formula bookkeeping. -/
theorem primitive_zero_reflects_to_inverse {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {ρ : ℂ}
    (hρ₀ : 0 < ρ.re) (hρ₁ : ρ.re < 1) (hzero : LFunction χ ρ = 0) :
    LFunction χ⁻¹ (1 - ρ) = 0 := by
  have hinv : χ⁻¹.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact (DirichletCharacter.isPrimitive_def χ).mp hχ
  have hρ : ρ ≠ 0 := fun hz => by simp [hz] at hρ₀
  have hρ' : 1 - ρ ≠ 0 := by
    intro hz
    have he := congrArg Complex.re hz
    simp only [sub_re, one_re, zero_re] at he
    linarith
  rw [LFunction_eq_completed_div_gammaFactor χ ρ (Or.inl hρ)] at hzero
  have hc : completedLFunction χ ρ = 0 :=
    (div_eq_zero_iff.mp hzero).resolve_right (gammaFactor_ne_zero_in_right_half χ hρ₀)
  rw [LFunction_eq_completed_div_gammaFactor _ _ (Or.inl hρ'),
    hinv.completedLFunction_one_sub, inv_inv, hc]
  simp

/-- Finite zero mass and a positive distance from the zeros bound the sum of
their logarithmic-derivative pole terms. -/
theorem finite_pole_sum_bound {s : ℂ} (S : Finset ℂ) (m : ℂ → ℕ)
    {δ B : ℝ} (hδ : 0 < δ)
    (hB : (∑ ρ ∈ S, (m ρ : ℝ)) ≤ B)
    (hdist : ∀ ρ ∈ S, δ ≤ ‖s - ρ‖) :
    ‖∑ ρ ∈ S, (m ρ : ℂ) / (s - ρ)‖ ≤ B / δ := by
  calc
    _ ≤ ∑ ρ ∈ S, ‖(m ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
    _ ≤ ∑ ρ ∈ S, (m ρ : ℝ) / δ := by
      refine Finset.sum_le_sum fun ρ hρ => ?_
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_left (by positivity) hδ (hdist ρ hρ)
    _ = (∑ ρ ∈ S, (m ρ : ℝ)) / δ := by rw [Finset.sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right hB hδ.le

noncomputable def rightVerticalIntegrand {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x h t : ℝ) : ℂ :=
  -logDeriv (LFunction χ) (((2 : ℝ) : ℂ) + (t : ℂ) * I) *
    GoldbachSmoothing.kernel x h (((2 : ℝ) : ℂ) + (t : ℂ) * I)

noncomputable def rightVerticalTail {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x h c d : ℝ) : ℂ :=
  (∫ t : ℝ, rightVerticalIntegrand χ x h t) -
    (∫ t in c..d, rightVerticalIntegrand χ x h t)

/-- Exact finite-height explicit formula. The right-line tail, left edge, and two
horizontal edges remain as explicit integrals. -/
theorem smoothed_twist_rect_formula {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {x h a c d : ℝ}
    (hx : 0 < x) (hh : 0 < h) (ha : 0 < a) (ha1 : a < 1)
    (hc : c < 0) (hd : 0 < d) (S : Finset ℂ)
    (hZeros : ∀ z : ℂ, z ∈ S ↔ z ∈ (Icc a 2 ×ℂ Icc c d) ∧
      regularizedL χ z = 0)
    (hInterior : ∀ z ∈ S, a < z.re ∧ z.re < 2 ∧ c < z.im ∧ z.im < d) :
    (∑' n, GoldbachSmoothing.twistedCoefficient χ n * GoldbachSmoothing.cutoff x h n) -
        principalFlag χ * GoldbachSmoothing.kernel x h 1 =
      (1 / (2 * Real.pi) : ℝ) •
        ((∫ t in c..d, regularizedContourLogDerivative χ (a + (t : ℂ) * I) *
            GoldbachSmoothing.kernel x h (a + (t : ℂ) * I)) +
          I * ((∫ t in a..2, regularizedContourLogDerivative χ (t + (c : ℂ) * I) *
              GoldbachSmoothing.kernel x h (t + (c : ℂ) * I)) -
            ∫ t in a..2, regularizedContourLogDerivative χ (t + (d : ℂ) * I) *
              GoldbachSmoothing.kernel x h (t + (d : ℂ) * I)) +
          rightVerticalTail χ x h c d) -
        ∑ z ∈ S, (analyticOrderNatAt (regularizedL χ) z : ℂ) *
          GoldbachSmoothing.kernel x h z := by
  classical
  let F : ℂ → ℂ := regularizedL χ
  let K : ℂ → ℂ := GoldbachSmoothing.kernel x h
  let δ : ℂ := principalFlag χ
  let f : ℂ → ℂ := fun z => (-logDeriv F z + δ / (z - 1)) * K z
  let rightFun : ℝ → ℂ := rightVerticalIntegrand χ x h
  have hF : AnalyticOnNhd ℂ F (Icc a 2 ×ℂ Icc c d) :=
    (analytic_regularizedL χ).mono (subset_univ _)
  have hK : AnalyticOnNhd ℂ K (Icc a 2 ×ℂ Icc c d) := by
    intro z hz
    apply GoldbachSmoothing.kernel_analytic hx hh
    have hRe := (mem_reProdIm.mp hz).1.1
    exact lt_of_lt_of_le ha hRe
  have hzeros' : ∀ z : ℂ, z ∈ Icc a 2 ×ℂ Icc c d → (F z = 0 ↔ z ∈ S) := by
    intro z
    intro hz
    constructor
    · intro hzero
      exact (hZeros z).mpr ⟨hz, by simpa [F] using hzero⟩
    · intro hS
      have h := (hZeros z).mp hS
      simpa [F] using h.2
  have hinterior' : ∀ z ∈ S, a < z.re ∧ z.re < 2 ∧ c < z.im ∧ z.im < d := hInterior
  have hRect := rectBoundaryIntegral_neg_logDeriv_add_pole_mul F K S δ
    ha1 (by norm_num) hc hd hF hK hzeros' hinterior'
    (fun z hz => regularizedL_analyticOrder_ne_top χ z)
    (regularizedL_ne_zero_at_one χ)
  have hVert := right_vertical_integral_of_rect hRect
  have hLne (t : ℝ) : LFunction χ (((2 : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 :=
    LFunction_ne_zero_of_re_eq_two χ (by simp)
  have hsne (t : ℝ) : (((2 : ℝ) : ℂ) + (t : ℂ) * I) ≠ 1 := by
    intro he
    have h := congrArg Complex.re he
    norm_num at h
  have hRightPoint (t : ℝ) :
      (-logDeriv F (((2 : ℝ) : ℂ) + (t : ℂ) * I) + δ / (((2 : ℝ) : ℂ) + (t : ℂ) * I - 1)) *
          K (((2 : ℝ) : ℂ) + (t : ℂ) * I) = rightFun t := by
    dsimp [F, δ, K, rightFun, rightVerticalIntegrand]
    have hsne' : (2 : ℂ) + (t : ℂ) * I ≠ 1 := by
      simpa using hsne t
    have hLne' : LFunction χ ((2 : ℂ) + (t : ℂ) * I) ≠ 0 := by
      simpa using hLne t
    rw [logDeriv_regularizedL_eq χ hsne' hLne']
    ring
  have hRightInterval :
      (∫ t in c..d,
        (-logDeriv F (((2 : ℝ) : ℂ) + (t : ℂ) * I) + δ / (((2 : ℝ) : ℂ) + (t : ℂ) * I - 1)) *
          K (((2 : ℝ) : ℂ) + (t : ℂ) * I)) =
        (∫ t in c..d, rightFun t) := by
    apply intervalIntegral.integral_congr
    intro t _
    exact hRightPoint t
  rw [hRightInterval] at hVert
  have hSmoothRaw := GoldbachSmoothing.smoothed_twist_eq_vertical χ hx hh
  have hSmooth :
      (∑' n, GoldbachSmoothing.twistedCoefficient χ n * GoldbachSmoothing.cutoff x h n) =
        (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, rightFun t) := by
    simpa [rightFun, rightVerticalIntegrand] using hSmoothRaw
  have hFull : (∫ t : ℝ, rightFun t) =
      (∫ t in c..d, rightFun t) + rightVerticalTail χ x h c d := by
    dsimp [rightFun, rightVerticalTail]
    ring
  rw [hSmooth, hFull, hVert]
  dsimp [regularizedContourLogDerivative, F, K, δ, f, rightVerticalTail]
  simp only [mul_comm]
  have hcoeff :
      (↑(1 / (Real.pi * 2) : ℝ) : ℂ) * (↑Real.pi * 2) = 1 := by
    norm_cast
    field_simp [Real.pi_ne_zero]
  linear_combination hcoeff *
    (principalFlag χ * GoldbachSmoothing.kernel x h 1 -
      ∑ z ∈ S, (analyticOrderNatAt (regularizedL χ) z : ℂ) *
        GoldbachSmoothing.kernel x h z)

/-- The left side of the finite-height formula is exactly the short-window
average of the twisted prime-log prefix after subtracting its pole model. -/
theorem smoothed_twist_prefix_average_error {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    (∑' n,
      GoldbachSmoothing.twistedCoefficient χ n * GoldbachSmoothing.cutoff x h n) -
        principalFlag χ * GoldbachSmoothing.kernel x h 1 =
      (∫ u in x..x+h, GoldbachSmoothing.psiRaw
        (GoldbachSmoothing.twistedCoefficient χ) u) / (h : ℂ) -
      (∫ u in x..x+h, principalFlag χ * (u : ℂ)) / (h : ℂ) := by
  have hPrefix := GoldbachSmoothing.psiRaw_average_tsum_cutoff
    (GoldbachSmoothing.twistedCoefficient χ)
    (GoldbachSmoothing.twistedCoefficient_zero χ) hx.le hh
  have hKernel : GoldbachSmoothing.kernel x h 1 =
      (∫ u in x..x+h, (u : ℂ)) / (h : ℂ) := by
    simpa using GoldbachSmoothing.kernel_eq_interval
      (s := (1 : ℂ)) (by norm_num)
  have hPole :
      (∫ u in x..x+h, principalFlag χ * (u : ℂ)) / (h : ℂ) =
        principalFlag χ * GoldbachSmoothing.kernel x h 1 := by
    calc
      _ = principalFlag χ *
          ((∫ u in x..x+h, (u : ℂ)) / (h : ℂ)) := by
        rw [intervalIntegral.integral_const_mul]
        ring
      _ = _ := by rw [hKernel]
  rw [hPrefix, ← hPole]

/-- The rectangle identity written entirely as a short-window formula: the
prime-log prefix and each finite zero term are averaged over `[x,x+h]`. -/
theorem smoothed_twist_rect_formula_as_window_average {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {x h a c d : ℝ}
    (hx : 0 < x) (hh : 0 < h) (ha : 0 < a) (ha1 : a < 1)
    (hc : c < 0) (hd : 0 < d) (S : Finset ℂ)
    (hZeros : ∀ z : ℂ, z ∈ S ↔ z ∈ (Set.Icc a 2 ×ℂ Set.Icc c d) ∧
      regularizedL χ z = 0)
    (hInterior : ∀ z ∈ S, a < z.re ∧ z.re < 2 ∧ c < z.im ∧ z.im < d) :
    (∫ u in x..x+h,
      GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) u) / (h : ℂ) -
      (∫ u in x..x+h, principalFlag χ * (u : ℂ)) / (h : ℂ) =
      (1 / (2 * Real.pi) : ℝ) •
        ((∫ t in c..d, regularizedContourLogDerivative χ
            (a + (t : ℂ) * I) * GoldbachSmoothing.kernel x h (a + (t : ℂ) * I)) +
          I * ((∫ t in a..2, regularizedContourLogDerivative χ
                (t + (c : ℂ) * I) * GoldbachSmoothing.kernel x h (t + (c : ℂ) * I)) -
            ∫ t in a..2, regularizedContourLogDerivative χ
              (t + (d : ℂ) * I) * GoldbachSmoothing.kernel x h (t + (d : ℂ) * I)) +
          rightVerticalTail χ x h c d) -
        (∫ u in x..x+h,
          ∑ z ∈ S, (analyticOrderNatAt (regularizedL χ) z : ℂ) *
            ((u : ℂ) ^ z / z)) / (h : ℂ) := by
  have hRect := smoothed_twist_rect_formula χ hx hh ha ha1 hc hd S hZeros hInterior
  have hAvg := smoothed_twist_prefix_average_error χ hx hh
  have hRho : ∀ z ∈ S, 0 < z.re := by
    intro z hz
    exact ha.trans (hInterior z hz).1
  have hZeroAverage := GoldbachSmoothing.averaged_finite_zero_sum
    hx hh S (fun z => analyticOrderNatAt (regularizedL χ) z) hRho
  calc
    _ = (∑' n,
        GoldbachSmoothing.twistedCoefficient χ n * GoldbachSmoothing.cutoff x h n) -
          principalFlag χ * GoldbachSmoothing.kernel x h 1 := hAvg.symm
    _ = _ := by rw [hRect, ← hZeroAverage]

/-- On a horizontal line of height `τ`, the difference form of the smoothing
kernel has quadratic decay in the height. The real part of the line parameter
is restricted to `[0,2]`, so for `x ≥ 1` the numerator is at most its cubic
value at the right edge. -/
private theorem norm_kernel_on_horizontal_line
    {x h σ τ : ℝ} (hx : 1 ≤ x) (hh : 0 < h) (hσ : 0 < σ)
    (hσ₂ : σ ≤ 2) (hτ : 0 < |τ|) :
    ‖GoldbachSmoothing.kernel x h ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
      ((x + h) ^ (3 : ℝ) + x ^ (3 : ℝ)) / (h * |τ| ^ 2) := by
  have hx₀ : 0 < x := by linarith
  have hxh : 1 ≤ x + h := by linarith
  let z : ℂ := (σ : ℂ) + (τ : ℂ) * I
  have hzRe : z.re = σ := by simp [z]
  have hzIm : z.im = τ := by simp [z]
  have hz1Im : (z + 1).im = τ := by simp [hzIm]
  have hIm : |τ| ≤ ‖z‖ := by
    have h := abs_im_le_norm z
    simpa [hzIm] using h
  have hIm1 : |τ| ≤ ‖z + 1‖ := by
    have h := abs_im_le_norm (z + 1)
    simpa [hz1Im] using h
  have hprod : |τ| ^ 2 ≤ ‖z‖ * ‖z + 1‖ := by
    simpa only [pow_two] using
      (mul_le_mul hIm hIm1 (abs_nonneg τ) (norm_nonneg z))
  have hden : h * |τ| ^ 2 ≤ h * ‖z‖ * ‖z + 1‖ := by
    calc
      h * |τ| ^ 2 = h * (|τ| ^ 2) := rfl
      _ ≤ h * (‖z‖ * ‖z + 1‖) := mul_le_mul_of_nonneg_left hprod hh.le
      _ = h * ‖z‖ * ‖z + 1‖ := by ring
  have hexp : z.re + 1 ≤ 3 := by rw [hzRe]; linarith
  have hnum : (x + h) ^ (z.re + 1) + x ^ (z.re + 1) ≤
      (x + h) ^ (3 : ℝ) + x ^ (3 : ℝ) := by
    exact add_le_add
      (Real.rpow_le_rpow_of_exponent_le hxh hexp)
      (Real.rpow_le_rpow_of_exponent_le hx (by rw [hzRe]; linarith))
  calc
    _ ≤ ((x + h) ^ (z.re + 1) + x ^ (z.re + 1)) /
        (h * ‖z‖ * ‖z + 1‖) := by
      simpa [z] using GoldbachSmoothing.norm_kernel_le_tail hx₀ hh (s := z)
    _ ≤ ((x + h) ^ (3 : ℝ) + x ^ (3 : ℝ)) /
        (h * ‖z‖ * ‖z + 1‖) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ ((x + h) ^ (3 : ℝ) + x ^ (3 : ℝ)) / (h * |τ| ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden

/-- Horizontal contour estimate from a uniform logarithmic-derivative bound.
It applies separately at either the selected positive or negative height `τ`;
the hypotheses record the required avoidance and bound on that horizontal edge. -/
theorem norm_horizontal_edge_integral_le
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x h a τ B : ℝ} (hx : 1 ≤ x) (hh : 0 < h) (ha : 0 < a) (ha₁ : a < 1)
    (hτ : 0 < |τ|) (hB : 0 ≤ B)
    (hLog : ∀ σ ∈ Icc a 2,
      ‖regularizedContourLogDerivative χ (σ + (τ : ℂ) * I)‖ ≤ B) :
    ‖∫ σ in a..2,
      regularizedContourLogDerivative χ (σ + (τ : ℂ) * I) *
        GoldbachSmoothing.kernel x h (σ + (τ : ℂ) * I)‖ ≤
      2 * B * ((x + h) ^ (3 : ℝ) + x ^ (3 : ℝ)) / (h * |τ| ^ 2) := by
  let K : ℝ := ((x + h) ^ (3 : ℝ) + x ^ (3 : ℝ)) / (h * |τ| ^ 2)
  let C : ℝ := B * K
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hC : 0 ≤ C := mul_nonneg hB hK
  have ha₂ : a ≤ 2 := by linarith
  have hpoint : ∀ σ ∈ uIoc a 2,
      ‖regularizedContourLogDerivative χ (σ + (τ : ℂ) * I) *
        GoldbachSmoothing.kernel x h (σ + (τ : ℂ) * I)‖ ≤ C := by
    intro σ hσ
    have hσIoc : σ ∈ Ioc a 2 := by
      simpa [uIoc_of_le ha₂] using hσ
    have hσIcc : σ ∈ Icc a 2 := ⟨hσIoc.1.le, hσIoc.2⟩
    have hσpos : 0 < σ := lt_of_lt_of_le ha hσIcc.1
    have hKernel := norm_kernel_on_horizontal_line hx hh hσpos hσIcc.2 hτ
    rw [norm_mul]
    calc
      _ ≤ B * K := mul_le_mul (hLog σ hσIcc) hKernel (norm_nonneg _) hB
      _ = C := rfl
  have hInt := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := 2)
    (f := fun σ : ℝ => regularizedContourLogDerivative χ (σ + (τ : ℂ) * I) *
      GoldbachSmoothing.kernel x h (σ + (τ : ℂ) * I)) (C := C) hpoint
  have hLength : |2 - a| ≤ 2 := by
    rw [abs_of_nonneg (by linarith : 0 ≤ 2 - a)]
    linarith
  have hInt' : ‖∫ σ in a..2,
      regularizedContourLogDerivative χ (σ + (τ : ℂ) * I) *
        GoldbachSmoothing.kernel x h (σ + (τ : ℂ) * I)‖ ≤ C * |2 - a| := by
    simpa [mul_comm] using hInt
  calc
    _ ≤ C * |2 - a| := hInt'
    _ ≤ C * 2 := mul_le_mul_of_nonneg_left hLength hC
    _ = 2 * B * ((x + h) ^ (3 : ℝ) + x ^ (3 : ℝ)) / (h * |τ| ^ 2) := by
      dsimp [C, K]
      ring

/-- The two horizontal sides of the rectangle together, including the factor
`I` from the contour orientation. -/
theorem norm_horizontal_edges_integral_le
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x h a T B : ℝ} (hx : 1 ≤ x) (hh : 0 < h) (ha : 0 < a) (ha₁ : a < 1)
    (hT : 0 < T) (hB : 0 ≤ B)
    (hTop : ∀ σ ∈ Icc a 2,
      ‖regularizedContourLogDerivative χ (σ + (T : ℂ) * I)‖ ≤ B)
    (hBottom : ∀ σ ∈ Icc a 2,
      ‖regularizedContourLogDerivative χ (σ + (-T : ℂ) * I)‖ ≤ B) :
    ‖(I : ℂ) *
        ((∫ σ in a..2,
            regularizedContourLogDerivative χ (σ + (-T : ℂ) * I) *
              GoldbachSmoothing.kernel x h (σ + (-T : ℂ) * I)) -
          ∫ σ in a..2,
            regularizedContourLogDerivative χ (σ + (T : ℂ) * I) *
              GoldbachSmoothing.kernel x h (σ + (T : ℂ) * I))‖ ≤
      4 * B * ((x + h) ^ (3 : ℝ) + x ^ (3 : ℝ)) / (h * T ^ 2) := by
  have hAbs : 0 < |-T| := by simpa [abs_neg, abs_of_pos hT] using hT
  have hPosAbs : 0 < |T| := by simpa [abs_of_pos hT] using hT
  have hNeg := norm_horizontal_edge_integral_le χ hx hh ha ha₁ hAbs hB hBottom
  have hPos := norm_horizontal_edge_integral_le χ hx hh ha ha₁ hPosAbs hB hTop
  have hNeg' : ‖∫ σ in a..2,
      regularizedContourLogDerivative χ (σ + (-T : ℂ) * I) *
        GoldbachSmoothing.kernel x h (σ + (-T : ℂ) * I)‖ ≤
      2 * B * ((x + h) ^ (3 : ℝ) + x ^ (3 : ℝ)) / (h * T ^ 2) := by
    simpa [abs_neg, abs_of_pos hT] using hNeg
  have hPos' : ‖∫ σ in a..2,
      regularizedContourLogDerivative χ (σ + (T : ℂ) * I) *
        GoldbachSmoothing.kernel x h (σ + (T : ℂ) * I)‖ ≤
      2 * B * ((x + h) ^ (3 : ℝ) + x ^ (3 : ℝ)) / (h * T ^ 2) := by
    simpa [abs_of_pos hT] using hPos
  calc
    _ ≤ ‖∫ σ in a..2,
          regularizedContourLogDerivative χ (σ + (-T : ℂ) * I) *
            GoldbachSmoothing.kernel x h (σ + (-T : ℂ) * I)‖ +
        ‖∫ σ in a..2,
          regularizedContourLogDerivative χ (σ + (T : ℂ) * I) *
            GoldbachSmoothing.kernel x h (σ + (T : ℂ) * I)‖ := by
      rw [norm_mul]
      simp only [Complex.norm_I, one_mul]
      exact norm_sub_le _ _
    _ ≤ 2 * B * ((x + h) ^ (3 : ℝ) + x ^ (3 : ℝ)) / (h * T ^ 2) +
        2 * B * ((x + h) ^ (3 : ℝ) + x ^ (3 : ℝ)) / (h * T ^ 2) :=
      add_le_add hNeg' hPos'
    _ = 4 * B * ((x + h) ^ (3 : ℝ) + x ^ (3 : ℝ)) / (h * T ^ 2) := by ring

/- Adapted from the Apache-2.0 Formalization/PeriodIntegrals project at
   leanprover-community/riemann-hypothesis, commit
   40e56bab026552e089d7afcfeff08d2defb9c005. -/
theorem exists_far_point (S : Finset ℝ) (a : ℝ) :
    ∃ x ∈ Set.Icc a (a + 1), ∀ y ∈ S,
      1 / (2 * ((S.card : ℝ) + 1)) ≤ |x - y| := by
  by_contra hcon
  push_neg at hcon
  have hK : (0 : ℝ) < (S.card : ℝ) + 1 := by positivity
  have hpt : ∀ i ∈ Finset.range (S.card + 2),
      a + (i : ℝ) / ((S.card : ℝ) + 1) ∈ Set.Icc a (a + 1) := by
    intro i hi
    have hi' : (i : ℝ) ≤ (S.card : ℝ) + 1 := by
      have := Finset.mem_range.1 hi
      exact_mod_cast Nat.lt_succ_iff.1 this
    constructor
    · have : 0 ≤ (i : ℝ) / ((S.card : ℝ) + 1) := by positivity
      linarith
    · have : (i : ℝ) / ((S.card : ℝ) + 1) ≤ 1 := (div_le_one hK).2 hi'
      linarith
  have hex : ∀ i ∈ Finset.range (S.card + 2), ∃ y ∈ S,
      |a + (i : ℝ) / ((S.card : ℝ) + 1) - y| <
        1 / (2 * ((S.card : ℝ) + 1)) :=
    fun i hi => hcon _ (hpt i hi)
  choose! g hgS hgd using hex
  obtain ⟨i, hi, j, hj, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (S.card + 2)) (t := S) (by simp) (fun i hi => hgS i hi)
  have h1 := hgd i hi
  have h2 := hgd j hj
  rw [heq] at h1
  have hlt : |(a + (i : ℝ) / ((S.card : ℝ) + 1)) -
      (a + (j : ℝ) / ((S.card : ℝ) + 1))| <
      1 / ((S.card : ℝ) + 1) := by
    have htri := abs_sub_le (a + (i : ℝ) / ((S.card : ℝ) + 1)) (g j)
      (a + (j : ℝ) / ((S.card : ℝ) + 1))
    rw [abs_sub_comm (g j)] at htri
    have e : 1 / (2 * ((S.card : ℝ) + 1)) +
        1 / (2 * ((S.card : ℝ) + 1)) = 1 / ((S.card : ℝ) + 1) := by
      field_simp
      ring
    linarith
  have hge : 1 / ((S.card : ℝ) + 1) ≤
      |(a + (i : ℝ) / ((S.card : ℝ) + 1)) -
        (a + (j : ℝ) / ((S.card : ℝ) + 1))| := by
    rw [show (a + (i : ℝ) / ((S.card : ℝ) + 1)) -
        (a + (j : ℝ) / ((S.card : ℝ) + 1)) =
        ((i : ℝ) - j) / ((S.card : ℝ) + 1) by ring, abs_div, abs_of_pos hK]
    apply div_le_div_of_nonneg_right _ hK.le
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      exact le_abs.2 (Or.inr (by linarith))
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      exact le_abs.2 (Or.inl (by linarith))
  linarith

/-- The finite-set height selector applied to absolute ordinates. -/
theorem exists_height_away_from_finite_zeros (S : Finset ℂ) (a : ℝ) :
    ∃ t ∈ Set.Icc a (a + 1), ∀ ρ ∈ S,
      1 / (2 * (((S.image (fun z : ℂ => |z.im|)).card : ℝ) + 1)) ≤
        abs (|ρ.im| - t) := by
  let H : Finset ℝ := S.image (fun z : ℂ => |z.im|)
  obtain ⟨t, ht, hfar⟩ := exists_far_point H a
  refine ⟨t, ht, ?_⟩
  intro ρ hρ
  have hmem : |ρ.im| ∈ H := Finset.mem_image_of_mem _ hρ
  simpa [H, abs_sub_comm] using hfar |ρ.im| hmem

/-- A bound for the number of distinct ordinates gives an explicit uniform
separation for the selected height. -/
theorem exists_height_away_from_finite_zeros_of_count
    (S : Finset ℂ) (a K : ℝ)
    (hCount : ((S.image (fun z : ℂ => |z.im|)).card : ℝ) ≤ K) :
    ∃ t ∈ Set.Icc a (a + 1), ∀ ρ ∈ S,
      1 / (2 * (K + 1)) ≤ abs (|ρ.im| - t) := by
  obtain ⟨t, ht, hfar⟩ := exists_height_away_from_finite_zeros S a
  refine ⟨t, ht, fun ρ hρ => ?_⟩
  have hcard : 0 ≤ ((S.image (fun z : ℂ => |z.im|)).card : ℝ) := by positivity
  have hK : 0 ≤ K := hcard.trans hCount
  have hden : 2 * (((S.image (fun z : ℂ => |z.im|)).card : ℝ) + 1) ≤
      2 * (K + 1) := by nlinarith
  have hrecip : 1 / (2 * (K + 1)) ≤
      1 / (2 * (((S.image (fun z : ℂ => |z.im|)).card : ℝ) + 1)) :=
    one_div_le_one_div_of_le (by positivity) hden
  exact hrecip.trans (hfar ρ hρ)

/-- A quadratic pointwise tail bound controls both omitted halves of an
integrable vertical contour. -/
theorem norm_vertical_tail_integral_le {f : ℝ → ℂ} (hf : Integrable f)
    {T A : ℝ} (hT : 0 < T)
    (hbound : ∀ t : ℝ, T ≤ |t| → ‖f t‖ ≤ A * |t| ^ (-2 : ℝ)) :
    ‖(∫ t : ℝ, f t) - ∫ t in -T..T, f t‖ ≤ 2 * A / T := by
  have hEstimate (g : ℝ → ℂ) (hg : Integrable g)
      (h : ∀ t ∈ Ioi T, ‖g t‖ ≤ A * t ^ (-2 : ℝ)) :
      ‖∫ t in Ioi T, g t‖ ≤ A / T := by
    have hpow := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT
    calc
      _ ≤ ∫ t in Ioi T, ‖g t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi T, A * t ^ (-2 : ℝ) :=
        setIntegral_mono_on hg.norm.integrableOn (hpow.const_mul A) measurableSet_Ioi h
      _ = _ := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT]
        norm_num [Real.rpow_neg, hT.le, div_eq_mul_inv]
  have hRight := hEstimate f hf (fun t ht => by
    have ht₀ := hT.trans ht
    simpa only [abs_of_pos ht₀] using hbound t
      (by rw [abs_of_pos ht₀]; exact (show T < t from ht).le : T ≤ |t|))
  have hfneg : Integrable (fun t : ℝ => f (-t)) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hf
  have hLeft : ‖∫ t in Iic (-T), f t‖ ≤ A / T := by
    rw [← integral_comp_neg_Ioi]
    apply hEstimate _ hfneg
    intro t ht
    have ht₀ := hT.trans ht
    simpa only [abs_neg, abs_of_pos ht₀] using hbound (-t)
      (by rw [abs_neg, abs_of_pos ht₀]; exact (show T < t from ht).le : T ≤ |-t|)
  have hPartition : (∫ t : ℝ, f t) - (∫ t in -T..T, f t) =
      (∫ t in Iic (-T), f t) + (∫ t in Ioi T, f t) := by
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := T) hf.integrableOn hf.integrableOn,
      ← intervalIntegral.integral_Iic_sub_Iic (a := -T) (b := T)
        hf.integrableOn hf.integrableOn]
    abel
  rw [hPartition]
  exact (norm_add_le _ _).trans ((add_le_add hLeft hRight).trans_eq (by ring))

private theorem term_norm_vertical_right (a : ℕ → ℂ) (σ t : ℝ) (n : ℕ) :
    ‖LSeries.term a ((σ : ℂ) + (t : ℂ) * I) n‖ =
      ‖LSeries.term a (σ : ℂ) n‖ := by
  by_cases hn : n = 0
  · subst n
    simp
  · simp only [LSeries.term_of_ne_zero hn, norm_div,
      norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), add_re, ofReal_re, mul_I_re,
      ofReal_im, neg_zero, add_zero]

private theorem norm_kernel_on_right_line {x h t : ℝ} (hx : 0 < x) (hh : 0 < h)
    (ht : 0 < |t|) :
    ‖GoldbachSmoothing.kernel x h ((2 : ℂ) + (t : ℂ) * I)‖ ≤
      (((x + h) ^ (3 : ℝ) + x ^ (3 : ℝ)) / h) * |t| ^ (-2 : ℝ) := by
  let z : ℂ := (2 : ℂ) + (t : ℂ) * I
  have h₀ : |t| ≤ ‖z‖ := by simpa [z] using abs_im_le_norm z
  have h₁ : |t| ≤ ‖z + 1‖ := by simpa [z] using abs_im_le_norm (z + 1)
  have hden : h * |t| ^ (2 : ℕ) ≤ h * ‖z‖ * ‖z + 1‖ := calc
    _ = h * |t| * |t| := by ring
    _ ≤ _ := by gcongr
  let A := (x + h) ^ (3 : ℝ) + x ^ (3 : ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hzRe : z.re = 2 := by simp [z]
  calc
    ‖GoldbachSmoothing.kernel x h z‖ ≤ A / (h * ‖z‖ * ‖z + 1‖) := by
      have hbase := GoldbachSmoothing.norm_kernel_le_tail hx hh (s := z)
      rw [hzRe] at hbase
      norm_num [A] at hbase ⊢
      exact hbase
    _ ≤ A / (h * |t| ^ (2 : ℕ)) :=
      div_le_div_of_nonneg_left hA (by positivity) hden
    _ = (A / h) * |t| ^ (-2 : ℝ) := by
      rw [Real.rpow_neg (abs_nonneg _), Real.rpow_two]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- Quantitative right-tail bound for the finite-height contour identity. -/
theorem norm_rightVerticalTail_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {x h T : ℝ}
    (hx : 0 < x) (hh : 0 < h) (hT : 0 < T) :
    ‖rightVerticalTail χ x h (-T) T‖ ≤
      2 * (∑' n,
        ‖LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (2 : ℂ) n‖) *
        ((x + h) ^ (3 : ℝ) + x ^ (3 : ℝ)) / (h * T) := by
  have hAbs : Summable fun n =>
      ‖LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (2 : ℂ) n‖ :=
    summable_norm_iff.mpr (χ.LSeriesSummable_twist_vonMangoldt (by norm_num))
  have hLine (t : ℝ) :
      LSeries (GoldbachSmoothing.twistedCoefficient χ) ((2 : ℂ) + (t : ℂ) * I) =
        -logDeriv (LFunction χ) ((2 : ℂ) + (t : ℂ) * I) :=
    GoldbachSmoothing.LSeries_twistedCoefficient_eq χ (by norm_num)
  have hIntegrable : Integrable (fun t : ℝ => rightVerticalIntegrand χ x h t) := by
    convert GoldbachSmoothing.integrable_twist_vertical χ hx hh using 1 <;>
      ext t <;> simp [rightVerticalIntegrand]
  have hB : 0 ≤
      ∑' n, ‖LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (2 : ℂ) n‖ :=
    tsum_nonneg (fun _ => norm_nonneg _)
  have hPoint (t : ℝ) (ht : T ≤ |t|) :
      ‖rightVerticalIntegrand χ x h t‖ ≤
        (∑' n,
          ‖LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (2 : ℂ) n‖) *
          (((x + h) ^ (3 : ℝ) + x ^ (3 : ℝ)) / h) * |t| ^ (-2 : ℝ) := by
    let z : ℂ := (2 : ℂ) + (t : ℂ) * I
    have hTerms : Summable fun n =>
        ‖LSeries.term (GoldbachSmoothing.twistedCoefficient χ) z n‖ :=
      hAbs.congr (fun n => (term_norm_vertical_right
        (GoldbachSmoothing.twistedCoefficient χ) 2 t n).symm)
    have hSeries :
        ‖LSeries (GoldbachSmoothing.twistedCoefficient χ) z‖ ≤
          ∑' n,
            ‖LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (2 : ℂ) n‖ := by
      calc
        _ ≤ ∑' n, ‖LSeries.term (GoldbachSmoothing.twistedCoefficient χ) z n‖ :=
          norm_tsum_le_tsum_norm hTerms
        _ = _ := tsum_congr (fun n => term_norm_vertical_right
          (GoldbachSmoothing.twistedCoefficient χ) 2 t n)
    have ht' : 0 < |t| := lt_of_lt_of_le hT ht
    have hArg : (((2 : ℝ) : ℂ) + (t : ℂ) * I) = z := by simp [z]
    have hIntegrand : rightVerticalIntegrand χ x h t =
        LSeries (GoldbachSmoothing.twistedCoefficient χ) z *
          GoldbachSmoothing.kernel x h z := by
      rw [rightVerticalIntegrand, hArg, ← hLine t]
    rw [hIntegrand, norm_mul]
    calc
      _ ≤ (∑' n,
          ‖LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (2 : ℂ) n‖) *
          ‖GoldbachSmoothing.kernel x h z‖ :=
        mul_le_mul_of_nonneg_right hSeries (norm_nonneg _)
      _ ≤ (∑' n,
          ‖LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (2 : ℂ) n‖) *
          ((((x + h) ^ (3 : ℝ) + x ^ (3 : ℝ)) / h) * |t| ^ (-2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (norm_kernel_on_right_line hx hh ht') hB
      _ = _ := by ring
  have htail := norm_vertical_tail_integral_le hIntegrable hT hPoint
  calc
    ‖rightVerticalTail χ x h (-T) T‖ ≤
        2 * (∑' n,
          ‖LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (2 : ℂ) n‖) *
          (((x + h) ^ (3 : ℝ) + x ^ (3 : ℝ)) / h) / T := by
      calc
        _ ≤ 2 * ((∑' n,
              ‖LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (2 : ℂ) n‖) *
              (((x + h) ^ (3 : ℝ) + x ^ (3 : ℝ)) / h)) / T := by
          simpa [rightVerticalTail] using htail
        _ = _ := by ring
    _ = 2 * (∑' n,
          ‖LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (2 : ℂ) n‖) *
          ((x + h) ^ (3 : ℝ) + x ^ (3 : ℝ)) / (h * T) := by
      field_simp [ne_of_gt hh, ne_of_gt hT]

/-- The absolute Dirichlet-series mass on the right line is independent of the
modulus and character. -/
noncomputable def rightLineMangoldtMass : ℝ :=
  ∑' n,
    ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖

private theorem twisted_rightLineMass_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    (∑' n,
      ‖LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (2 : ℂ) n‖) ≤
      rightLineMangoldtMass := by
  have hχ : Summable fun n =>
      ‖LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (2 : ℂ) n‖ :=
    summable_norm_iff.mpr (χ.LSeriesSummable_twist_vonMangoldt (by norm_num))
  have hΛ : Summable fun n =>
      ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖ :=
    summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num))
  apply hχ.tsum_le_tsum _ hΛ
  intro n
  apply LSeries.norm_term_le
  rw [GoldbachSmoothing.twistedCoefficient, Pi.mul_apply, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

/-- For smoothing width `√x`, every height at least `x²` makes the right-tail
contribution `O(√x)`, uniformly in the modulus. -/
theorem norm_rightVerticalTail_sqrt_le_of_sq_le_height
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x T : ℝ}
    (hx : 1 ≤ x) (hT : x ^ 2 ≤ T) :
    ‖rightVerticalTail χ x (Real.sqrt x) (-T) T‖ ≤
      18 * rightLineMangoldtMass * Real.sqrt x := by
  have hx₀ := zero_lt_one.trans_le hx
  have hT₀ : 0 < T := (sq_pos_of_pos hx₀).trans_le hT
  have hB : 0 ≤ rightLineMangoldtMass := tsum_nonneg (fun _ => norm_nonneg _)
  let h := Real.sqrt x
  have hh : 0 < h := Real.sqrt_pos_of_pos hx₀
  have hhx : h ≤ x := by
    calc
      _ ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = _ := Real.sqrt_sq hx₀.le
  have hCube : (x + h) ^ (3 : ℝ) + x ^ (3 : ℝ) ≤
      9 * x ^ (3 : ℕ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast]
    calc
      _ ≤ (2 * x) ^ (3 : ℕ) + x ^ (3 : ℕ) := by gcongr; linarith
      _ = _ := by ring
  calc
    _ ≤ 2 * (∑' n,
        ‖LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (2 : ℂ) n‖) *
        ((x + h) ^ (3 : ℝ) + x ^ (3 : ℝ)) / (h * T) :=
      norm_rightVerticalTail_le χ hx₀ hh hT₀
    _ ≤ 2 * rightLineMangoldtMass * (9 * x ^ (3 : ℕ)) / (h * T) := by
      gcongr
      exact twisted_rightLineMass_le χ
    _ ≤ 2 * rightLineMangoldtMass * (9 * x ^ (3 : ℕ)) / (h * x ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hT hh.le)
    _ = 18 * rightLineMangoldtMass * h := by
      apply (div_eq_iff (by positivity : h * x ^ 2 ≠ 0)).2
      have hs : h ^ 2 = x := Real.sq_sqrt hx₀.le
      calc
        _ = 18 * rightLineMangoldtMass * x * x ^ 2 := by ring
        _ = 18 * rightLineMangoldtMass * h * (h * x ^ 2) := by
          rw [← hs]
          ring

/-- A uniform endpoint error contributes at most its elementary squared bound
to Gallagher's `Y⁻²` window energy. -/
theorem gallagher_normalized_window_error_le {A M : ℝ → ℂ} {a b Y E : ℝ}
    (hab : a ≤ b) (hY : 0 < Y) (hE : 0 ≤ E)
    (hInt : IntervalIntegrable
      (fun t => ‖(A (t + Y) - A t) - (M (t + Y) - M t)‖ ^ 2) volume a b)
    (hEndpoint : ∀ t ∈ Set.Icc a b,
      ‖A t - M t‖ ≤ E ∧ ‖A (t + Y) - M (t + Y)‖ ≤ E) :
    (∫ t in a..b,
      ‖(A (t + Y) - A t) - (M (t + Y) - M t)‖ ^ 2) / Y ^ 2 ≤
      (b - a) * (2 * E) ^ 2 / Y ^ 2 := by
  have hPoint (t : ℝ) (ht : t ∈ Set.Icc a b) :
      ‖(A (t + Y) - A t) - (M (t + Y) - M t)‖ ≤ 2 * E := by
    obtain ⟨h0, h1⟩ := hEndpoint t ht
    rw [show (A (t + Y) - A t) - (M (t + Y) - M t) =
      (A (t + Y) - M (t + Y)) - (A t - M t) by ring]
    exact (norm_sub_le _ _).trans (by linarith)
  have hEnergy :
      (∫ t in a..b,
        ‖(A (t + Y) - A t) - (M (t + Y) - M t)‖ ^ 2) ≤
        (b - a) * (2 * E) ^ 2 := by
    calc
      _ ≤ ∫ _t in a..b, (2 * E) ^ 2 := by
        apply intervalIntegral.integral_mono_on hab hInt intervalIntegrable_const
        intro t ht
        exact pow_le_pow_left₀ (norm_nonneg _) (hPoint t ht) _
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]
  exact div_le_div_of_nonneg_right hEnergy (sq_pos_of_pos hY).le

end

end Goldbach

end PEqualNP.Outside


-- Migrated from leanprover-community/riemann-hypothesis at 40e56bab026552e089d7afcfeff08d2defb9c005 (Apache-2.0).
-- Internal source imports were inlined; the sole import is Mathlib.
set_option maxHeartbeats 5000000

-- BEGIN SOURCE Formalism.PeriodIntegrals.DiscIn
section

namespace PI

def DiscFactor : Prop :=
  ∀ (f : ℂ → ℂ) (z₀ : ℂ) (r R₁ : ℝ), 0 < R₁ → R₁ < r →
    DifferentiableOn ℂ f (Metric.closedBall z₀ r) → f z₀ ≠ 0 →
    ∃ (Z : Finset ℂ) (m : ℂ → ℕ) (h : ℂ → ℂ),
      (∀ ρ : ℂ, ρ ∈ Z ↔ (ρ ∈ Metric.closedBall z₀ R₁ ∧ f ρ = 0)) ∧
      (∀ ρ ∈ Z, 1 ≤ m ρ) ∧
      DifferentiableOn ℂ h (Metric.closedBall z₀ r) ∧
      (∀ z ∈ Metric.closedBall z₀ R₁, h z ≠ 0) ∧
      ∀ z ∈ Metric.closedBall z₀ r, f z = (∏ ρ ∈ Z, (z - ρ) ^ m ρ) * h z

def DiscLog : Prop :=
  ∀ (f : ℂ → ℂ) (z₀ : ℂ) (R : ℝ), DifferentiableOn ℂ f (Metric.ball z₀ R) →
    (∀ z ∈ Metric.ball z₀ R, f z ≠ 0) →
    ∃ g : ℂ → ℂ, g z₀ = 0 ∧ (∀ z ∈ Metric.ball z₀ R, HasDerivAt g (deriv f z / f z) z) ∧
      ∀ z ∈ Metric.ball z₀ R, f z = f z₀ * Complex.exp (g z)

def DiscLogDeriv : Prop :=
  ∀ (f : ℂ → ℂ) (z₀ : ℂ) (R M : ℝ), 0 < R → 1 ≤ M →
    DifferentiableOn ℂ f (Metric.closedBall z₀ R) → (∀ z ∈ Metric.closedBall z₀ R, f z ≠ 0) →
    (∀ z ∈ Metric.closedBall z₀ R, ‖f z‖ ≤ M * ‖f z₀‖) →
    ∀ z ∈ Metric.closedBall z₀ (R / 2), ‖deriv f z / f z‖ ≤ 24 * Real.log M / R

def DiscLocal : Prop :=
  ∀ (f : ℂ → ℂ) (z₀ : ℂ) (r M : ℝ), 0 < r → 1 ≤ M →
    DifferentiableOn ℂ f (Metric.closedBall z₀ r) → f z₀ ≠ 0 →
    (∀ z ∈ Metric.closedBall z₀ r, ‖f z‖ ≤ M * ‖f z₀‖) →
    ∃ (Z : Finset ℂ) (m : ℂ → ℕ),
      (∀ ρ : ℂ, ρ ∈ Z ↔ (ρ ∈ Metric.closedBall z₀ (r / 3) ∧ f ρ = 0)) ∧
      (∀ ρ ∈ Z, 1 ≤ m ρ) ∧
      (∀ ρ ∈ Z, deriv f ρ = 0 → 2 ≤ m ρ) ∧
      (∀ ρ ∈ Z, deriv f ρ ≠ 0 → m ρ = 1) ∧
      ((∑ ρ ∈ Z, m ρ : ℕ) : ℝ) ≤ Real.log M / Real.log 2 ∧
      ∀ z ∈ Metric.closedBall z₀ (r / 6), f z ≠ 0 →
        ‖deriv f z / f z - ∑ ρ ∈ Z, (m ρ : ℂ) / (z - ρ)‖ ≤ 72 * Real.log M / r

end PI

end
-- END SOURCE Formalism.PeriodIntegrals.DiscIn

-- BEGIN SOURCE Formalism.PeriodIntegrals.ZerosWindowIn
section

namespace PI

def LBoundRight : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ s : ℂ, 0 < s.re →
    ‖DirichletCharacter.LFunction χ s‖ ≤ 1 + 2 * ((q : ℝ) + 1) * (1 + ‖s‖ / s.re)

def ZetaBoundRight : Prop :=
  ∀ s : ℂ, 0 < s.re → s ≠ 1 → ‖riemannZeta s‖ ≤ 1 + 1 / ‖s - 1‖ + ‖s‖ * (1 + 1 / s.re)

def LInvRight : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), 1 < s.re →
    ‖DirichletCharacter.LFunction χ s‖⁻¹ ≤ s.re / (s.re - 1)

end PI

end
-- END SOURCE Formalism.PeriodIntegrals.ZerosWindowIn

-- BEGIN SOURCE Formalism.LandauZeroFreeBounds.Statement
section


noncomputable section

namespace Formalism.ZeroFreeDirichlet
open Complex

def InRegion (c : ℝ) (q : ℕ) (s : ℂ) : Prop :=
  1 - c / Real.log ((q : ℝ) * (|s.im| + 2)) ≤ s.re

def IsLZero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : Prop :=
  (χ ≠ 1 ∨ s ≠ 1) ∧ DirichletCharacter.LFunction χ s = 0

def ZFRDirichlet : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    InRegion c q s → IsLZero χ s →
      χ ^ 2 = 1 ∧ χ ≠ 1 ∧ s.im = 0 ∧ deriv (DirichletCharacter.LFunction χ) s ≠ 0 ∧
      ∀ (χ' : DirichletCharacter ℂ q) (s' : ℂ), InRegion c q s' → IsLZero χ' s' → χ' = χ ∧ s' = s

end Formalism.ZeroFreeDirichlet

end
-- END SOURCE Formalism.LandauZeroFreeBounds.Statement

-- BEGIN SOURCE Formalism.Statement
section


noncomputable section

namespace Formalism
open Complex MeasureTheory Set Filter Topology

open ArithmeticFunction in

def LamF {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) : ℝ :=
  Λ n * (1 + (χ n).re)

def S {N : ℕ} (χ : DirichletCharacter ℂ N) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, LamF χ n * (x / n - 1)

def gammaF {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ℝ :=
  Real.eulerMascheroniConstant +
    (deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1).re

def G {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (x : ℝ) : ℝ :=
  S χ x - x * Real.log x + (1 + gammaF χ) * x

instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

def quadraticCharFour : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

def quadraticCharThree : DirichletCharacter ℂ 3 := (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)

def quadraticCharacterMod7 : DirichletCharacter ℂ 7 := (quadraticChar (ZMod 7)).ringHomComp (Int.castRingHom ℂ)

def LandauStep : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → (∀ n : ℕ, (χ n).im = 0) →
  ∀ σ₀ : ℝ, 0 < σ₀ → σ₀ < 1 →
  (∀ σ : ℝ, σ₀ < σ → σ < 1 → DirichletCharacter.LFunction χ σ ≠ 0) →
  (∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → -C * x ^ σ₀ ≤ G χ x) →
  ∀ s : ℂ, σ₀ < s.re → riemannZeta s ≠ 0 ∧ DirichletCharacter.LFunction χ s ≠ 0

def LandauStepEps : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → (∀ n : ℕ, (χ n).im = 0) →
  ∀ σ₀ : ℝ, 0 ≤ σ₀ → σ₀ < 1 →
  (∀ σ : ℝ, σ₀ < σ → σ < 1 → DirichletCharacter.LFunction χ σ ≠ 0) →
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → -C * x ^ (σ₀ + ε) ≤ G χ x) →
  ∀ s : ℂ, σ₀ < s.re → riemannZeta s ≠ 0 ∧ DirichletCharacter.LFunction χ s ≠ 0

def RHofG {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → -C * x ^ ((1 : ℝ) / 2 + ε) ≤ G χ x) →
  RiemannHypothesis ∧ ∀ s : ℂ, 1 / 2 < s.re → DirichletCharacter.LFunction χ s ≠ 0

end Formalism

end
-- END SOURCE Formalism.Statement

-- BEGIN SOURCE Formalism.StatementOC
section


noncomputable section

namespace Formalism
open Complex MeasureTheory Set Filter Topology

open ArithmeticFunction in

def Sz (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * (x / n - 1)

def Gz (x : ℝ) : ℝ := Sz x - x * Real.log x + (1 + Real.eulerMascheroniConstant) * x

open ArithmeticFunction in

def Schi {N : ℕ} (χ : DirichletCharacter ℂ N) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * (χ n).re * (x / n - 1)

def Gchi {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (x : ℝ) : ℝ :=
  Schi χ x + (deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1).re * x

def OCStep : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → (∀ n : ℕ, (χ n).im = 0) →
  ∀ θ : ℝ, 0 < θ → θ < 1 →
  (∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → -C * x ^ θ ≤ Gz x - Gchi χ x) →
  (∀ σ : ℝ, θ < σ → σ < 1 → DirichletCharacter.LFunction χ σ ≠ 0) ∧
  ∀ s : ℂ, θ < s.re → s ≠ 1 →
    analyticOrderAt riemannZeta s = analyticOrderAt (DirichletCharacter.LFunction χ) s

def OCStepUpper : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → (∀ n : ℕ, (χ n).im = 0) →
  ∀ θ : ℝ, 0 < θ → θ < 1 →
  (∀ σ : ℝ, θ < σ → σ < 1 → DirichletCharacter.LFunction χ σ ≠ 0) →
  (∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → Gz x - Gchi χ x ≤ C * x ^ θ) →
  ∀ s : ℂ, θ < s.re → s ≠ 1 →
    analyticOrderAt riemannZeta s = analyticOrderAt (DirichletCharacter.LFunction χ) s

def OCAvg : Prop :=
  ∀ (ι : Type) [Fintype ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : (i : ι) → DirichletCharacter ℂ (N i)) (w : ι → ℝ),
  (∀ i, χ i ≠ 1) → (∀ i (n : ℕ), (χ i n).im = 0) → (∀ i, 0 ≤ w i) → 0 < ∑ i, w i →
  ∀ θ : ℝ, 0 < θ → θ < 1 →
  (∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → -C * x ^ θ ≤ ∑ i, w i * (Gz x - Gchi (χ i) x)) →
  (∀ i, 0 < w i → ∀ σ : ℝ, θ < σ → σ < 1 → DirichletCharacter.LFunction (χ i) σ ≠ 0) ∧
  ∀ s : ℂ, θ < s.re → s ≠ 1 →
    analyticOrderAt riemannZeta s ≠ ⊤ ∧
    (∀ i, analyticOrderAt (DirichletCharacter.LFunction (χ i)) s ≠ ⊤) ∧
    (∑ i, w i) * (analyticOrderNatAt riemannZeta s : ℝ) =
      ∑ i, w i * (analyticOrderNatAt (DirichletCharacter.LFunction (χ i)) s : ℝ)

def OCAvgUpper : Prop :=
  ∀ (ι : Type) [Fintype ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : (i : ι) → DirichletCharacter ℂ (N i)) (w : ι → ℝ),
  (∀ i, χ i ≠ 1) → (∀ i (n : ℕ), (χ i n).im = 0) → (∀ i, 0 ≤ w i) → 0 < ∑ i, w i →
  ∀ θ : ℝ, 0 < θ → θ < 1 →
  (∀ i, 0 < w i → ∀ σ : ℝ, θ < σ → σ < 1 → DirichletCharacter.LFunction (χ i) σ ≠ 0) →
  (∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → ∑ i, w i * (Gz x - Gchi (χ i) x) ≤ C * x ^ θ) →
  ∀ s : ℂ, θ < s.re → s ≠ 1 →
    analyticOrderAt riemannZeta s ≠ ⊤ ∧
    (∀ i, analyticOrderAt (DirichletCharacter.LFunction (χ i)) s ≠ ⊤) ∧
    (∑ i, w i) * (analyticOrderNatAt riemannZeta s : ℝ) =
      ∑ i, w i * (analyticOrderNatAt (DirichletCharacter.LFunction (χ i)) s : ℝ)

def RiemannHypothesisOfLowerBounds : Prop :=
  ∀ (ι : Type) (N : ι → ℕ) [∀ i, NeZero (N i)] (χ : (i : ι) → DirichletCharacter ℂ (N i)),
  (∀ i, χ i ≠ 1) → (∀ i (n : ℕ), (χ i n).im = 0) →
  (∀ i, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      -C * x ^ ((1 : ℝ) / 2 + ε) ≤ Gz x - Gchi (χ i) x) →
  (∀ s : ℂ, 1 / 2 < s.re → ∃ i, DirichletCharacter.LFunction (χ i) s ≠ 0) →
  RiemannHypothesis

end Formalism

end
-- END SOURCE Formalism.StatementOC

-- BEGIN SOURCE Formalism.StatementU
section


noncomputable section

namespace Formalism
open Complex MeasureTheory Set Filter Topology

def Gzbar (x : ℝ) : ℝ := ∫ u in (1 : ℝ)..2, u * Gz (x / u)

def wavg {m : ℕ} (xs ω : Fin m → ℝ) (x : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ j, ω j * (x / xs j) * f (xs j)

def ZetaLandau : Prop :=
  ∀ s₀ : ℝ, (s₀ = 1 ∨ s₀ = -1) → ∀ θ : ℝ, 0 < θ → θ < 1 →
  (∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → s₀ * Gz x ≤ C * x ^ θ) →
  ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0

def ZetaLandauBar : Prop :=
  ∀ s₀ : ℝ, (s₀ = 1 ∨ s₀ = -1) → ∀ θ : ℝ, 0 < θ → θ < 1 →
  (∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → s₀ * Gzbar x ≤ C * x ^ θ) →
  ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0

def ZetaLandauEps : Prop :=
  ∀ s₀ : ℝ, (s₀ = 1 ∨ s₀ = -1) → ∀ θ : ℝ, 0 ≤ θ → θ < 1 →
  (∀ ε : ℝ, 0 < ε → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → s₀ * Gz x ≤ C * x ^ (θ + ε)) →
  ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0

def ZetaLandauBarEps : Prop :=
  ∀ s₀ : ℝ, (s₀ = 1 ∨ s₀ = -1) → ∀ θ : ℝ, 0 ≤ θ → θ < 1 →
  (∀ ε : ℝ, 0 < ε → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → s₀ * Gzbar x ≤ C * x ^ (θ + ε)) →
  ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0

def GzLipschitz : Prop :=
  ∃ K : ℝ, ∀ t t' : ℝ, 1 / 2 ≤ t → 1 / 2 ≤ t' → |Gz t| ≤ K * t ∧ |Gz t - Gz t'| ≤ K * |t - t'|

def SampleAverageApprox : Prop :=
  ∃ K : ℝ, ∀ (m : ℕ) (xs ω : Fin m → ℝ) (x η : ℝ), 1 ≤ x → (∀ j, 0 ≤ ω j) → ∑ j, ω j = 1 →
    (∀ j, x / 2 ≤ xs j ∧ xs j ≤ x) → (∀ j, |xs j / x - 1| ≤ η) →
    |wavg xs ω x Gz - Gz x| ≤ K * η * x

def RiemannSumApprox : Prop :=
  ∃ K : ℝ, ∀ (m : ℕ) (x : ℝ), 0 < m → 1 ≤ x →
    |wavg (fun j : Fin m => x / (1 + ((j : ℕ) + 1 : ℝ) / m)) (fun _ => (1 : ℝ) / m) x Gz - Gzbar x|
      ≤ K * x / m

end Formalism

end
-- END SOURCE Formalism.StatementU

-- BEGIN SOURCE Formalism.ZetaNonvanishingGeneralWeights
section


noncomputable section

namespace Formalism
open Complex Set

def spreadWeightedAverage (m : ℕ) (x : ℝ) (f : ℝ → ℝ) : ℝ :=
  wavg (fun j : Fin m => x / (1 + ((j : ℕ) + 1 : ℝ) / m)) (fun _ => (1 : ℝ) / m) x f

def ZetaNonvanishingGeneralWeights : Prop :=
  ∀ s₀ : ℝ, (s₀ = 1 ∨ s₀ = -1) → ∀ θ : ℝ, 0 ≤ θ → θ < 1 →
  (∀ ε : ℝ, 0 < ε → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∃ (m : ℕ) (xs ω : Fin m → ℝ), (∀ j, 0 ≤ ω j) ∧ ∑ j, ω j = 1 ∧
      (∀ j, x / 2 ≤ xs j ∧ xs j ≤ x) ∧ (∀ j, |xs j / x - 1| ≤ x ^ (θ - 1 + ε)) ∧
      s₀ * wavg xs ω x Gz ≤ C * x ^ (θ + ε)) →
  ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0

def ZetaNonvanishingSpreadWeights : Prop :=
  ∀ s₀ : ℝ, (s₀ = 1 ∨ s₀ = -1) → ∀ θ : ℝ, 0 ≤ θ → θ < 1 →
  (∀ ε : ℝ, 0 < ε → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∃ m : ℕ, 0 < m ∧ x ^ (1 - θ - ε) ≤ m ∧ s₀ * spreadWeightedAverage m x Gz ≤ C * x ^ (θ + ε)) →
  ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0

end Formalism

end
-- END SOURCE Formalism.ZetaNonvanishingGeneralWeights

-- BEGIN SOURCE Formalism.ZetaNonvanishingChebyshevWeights
section


noncomputable section

namespace Formalism
open Complex Set Real

def chebNode (m : ℕ) (j : Fin m) : ℝ := Real.sin ((2 * ((j : ℕ) + 1 : ℝ) - 1) * π / (4 * m)) ^ 2

def chebyshevWeightedAverage (m : ℕ) (x : ℝ) (f : ℝ → ℝ) : ℝ :=
  wavg (fun j : Fin m => x / chebNode m j) (fun _ => (1 : ℝ) / m) x f

def Gcheb (x : ℝ) : ℝ := (1 / π) * ∫ φ in (0 : ℝ)..π, Real.sin (φ / 2) ^ 2 * Gz (x / Real.sin (φ / 2) ^ 2)

def ZetaLandauCheb : Prop :=
  ∀ s₀ : ℝ, (s₀ = 1 ∨ s₀ = -1) → ∀ θ : ℝ, 0 < θ → θ < 1 →
  (∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → s₀ * Gcheb x ≤ C * x ^ θ) →
  ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0

def ZetaLandauChebEps : Prop :=
  ∀ s₀ : ℝ, (s₀ = 1 ∨ s₀ = -1) → ∀ θ : ℝ, 0 ≤ θ → θ < 1 →
  (∀ ε : ℝ, 0 < ε → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → s₀ * Gcheb x ≤ C * x ^ (θ + ε)) →
  ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0

def ChebyshevWeightApproximation : Prop :=
  ∃ K : ℝ, ∀ (m : ℕ) (x : ℝ), 0 < m → 1 ≤ x →
    |chebyshevWeightedAverage m x Gz - Gcheb x| ≤ K * x * (1 + Real.log m) / m

def ZetaNonvanishingChebyshevWeights : Prop :=
  ∀ s₀ : ℝ, (s₀ = 1 ∨ s₀ = -1) → ∀ θ : ℝ, 0 ≤ θ → θ < 1 →
  (∀ ε : ℝ, 0 < ε → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∃ m : ℕ, 0 < m ∧ x ^ (1 - θ - ε) ≤ m ∧ s₀ * chebyshevWeightedAverage m x Gz ≤ C * x ^ (θ + ε)) →
  ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0

end Formalism

end
-- END SOURCE Formalism.ZetaNonvanishingChebyshevWeights

-- BEGIN SOURCE Formalism.StatementCM
section


noncomputable section

namespace Formalism
open Finset

def IsCMType {l : ℕ} (Φ : Finset (ZMod l)ˣ) : Prop := ∀ g : (ZMod l)ˣ, g ∈ Φ ↔ -g ∉ Φ

def dualType {l : ℕ} (Φ : Finset (ZMod l)ˣ) : Finset (ZMod l)ˣ :=
  insert 1 ((Φ.erase 1).image (fun g => -g))

def counts {l : ℕ} (Φ : Finset (ZMod l)ˣ) (σ : (ZMod l)ˣ) : Prop := σ ∉ Φ ∧ σ ≠ -1

def TwoTypes : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], 3 ≤ l → ∀ Φ : Finset (ZMod l)ˣ, IsCMType Φ → 1 ∈ Φ →
    IsCMType (dualType Φ) ∧ 1 ∈ dualType Φ ∧
    ∀ σ : (ZMod l)ˣ, σ ≠ 1 → σ ≠ -1 → (counts Φ σ ↔ ¬ counts (dualType Φ) σ)

open Classical in
def HalfTypes : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], 3 ≤ l → ∀ σ : (ZMod l)ˣ, σ ≠ 1 → σ ≠ -1 →
    2 * ((Finset.univ.filter (fun Φ : Finset (ZMod l)ˣ => IsCMType Φ ∧ 1 ∈ Φ ∧ counts Φ σ)).card)
      = (Finset.univ.filter (fun Φ : Finset (ZMod l)ˣ => IsCMType Φ ∧ 1 ∈ Φ)).card

open ArithmeticFunction Classical in

def WeightedVonMangoldtSumInClasses (l : ℕ) (Φ : Finset (ZMod l)ˣ) (a b : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊a / b⌋₊,
    if h : IsUnit (n : ZMod l) then
      (if counts Φ h.unit then Λ n * (a / n - b) else 0)
    else 0

def ForcedSumCM : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], 3 ≤ l → ∀ Φ : Finset (ZMod l)ˣ, IsCMType Φ → 1 ∈ Φ →
  ∀ a b : ℝ, 0 < a → 0 < b → b ≤ a →
    let R := b * Sz (a / b) - (WeightedVonMangoldtSumInClasses l Φ a b + WeightedVonMangoldtSumInClasses l (dualType Φ) a b)
    0 ≤ R ∧ R ≤ 3 * a / l * Real.log (a / b) * (1 + Real.log (a / b)) + a * Real.log l / (l - 1)

def ForcedSumIdentity : Prop :=
  ∀ a b : ℝ, 0 < b →
    b * Sz (a / b) = a * (Real.log (a / b) - 1 - Real.eulerMascheroniConstant) + b * Gz (a / b)

end Formalism

end
-- END SOURCE Formalism.StatementCM

-- BEGIN SOURCE Formalism.ProductFormula.StatementOCCM
section


noncomputable section

namespace Formalism.B
open Finset ArithmeticFunction

open Formalism

def Lcm (a : ℝ) (l : ℕ) : ℝ := Real.log (a * l)

open Classical in

def AΨ (l : ℕ) (Bad : Finset ℕ) (Ψ : Finset (ZMod l)ˣ) (x : ℝ) : ℝ :=
  2 * ∑ n ∈ Icc 1 ⌊x⌋₊,
    if n.minFac ∉ Bad then
      (if h : IsUnit (n : ZMod l) then (if h.unit ∉ Ψ then Λ n * (x / n - 1) else 0) else 0)
    else 0

def SzBad (Bad : Finset ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, if n.minFac ∉ Bad then Λ n * (x / n - 1) else 0

open Classical in

def gainCM (l : ℕ) (Ψ : Finset (ZMod l)ˣ) (x a a1 w k m L0 : ℝ) (p : ℕ) : ℝ :=
  (∑ i ∈ Icc 1 ⌊x⌋₊,
      if h : IsUnit (((p ^ i : ℕ)) : ZMod l) then
        (if h.unit ∉ Ψ then max (a1 / (p : ℝ) ^ i - w) 0 else 0) else 0)
    - a * Lcm a l / x ^ 2 - (k + 2 * m) * Real.log a / Real.log p - 1 - L0 / ((p : ℝ) - 1)

def GoodAway (l : ℕ) (Bad : Finset ℕ) (x : ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∉ Bad → ∀ i : ℕ, 1 ≤ i → (p : ℝ) ^ i ≤ x →
    (((p ^ i : ℕ)) : ZMod l) ≠ 1 ∧ (((p ^ i : ℕ)) : ZMod l) ≠ -1

structure TypeParams (l : ℕ) (Ψ : Finset (ZMod l)ˣ) (Bad : Finset ℕ)
    (x a a1 b w L0 C r η v : ℝ) (m k f : ℕ) where

  logOm : ℝ

  T0 : ℕ
  d : ℝ
  rho : ℝ
  degN : ℝ
  degKr : ℝ
  muQ : ℝ
  muMaxR : ℝ
  hInf : ℝ
  hFin : ℝ

  sK : ℕ → ℝ

  sP : ℝ

  S : Finset ℕ

  vt : ℕ → ℝ
  vK : ℕ → ℕ → ℝ
  vP : ℕ → ℝ
  vKN : ℝ
  examplePrime_prime : T0.Prime
  topModOneCondition : ((T0 : ℕ) : ZMod l) = 1
  d_pos : 0 < d
  rho_pos : 0 < rho

  rank : r * d ≤ rho
  muQ_eq : muQ = (degN - degKr) / rho

  degN_ge : -(d * (C * m * (a / k + b) * Real.log T0)) ≤ degN

  degKr_le : degKr ≤ d * (C * a * Real.log k)

  slope : muQ ≤ muMaxR + hInf + hFin

  muMaxR_le : muMaxR ≤ C * f * k * b * Lcm a l
  hInf_le : hInf ≤ (∑ j ∈ range m, sK j) + sP

  sK_le : ∀ j < m, sK j ≤ a * Real.log a - a - a * logOm + C * k * f * b * Lcm a l
    + C * f * (k : ℝ) ^ 2 * Lcm a l

  exists_primePowerSum_le_mul_log : sP ≤ Real.log (2 * l) - a * Real.log T0
  S_prime : ∀ p ∈ S, p.Prime
  hFin_eq : hFin = -∑ p ∈ S, 2 * Real.log p * vt p
  vt_off : ∀ p : ℕ, p.Prime → p ∉ S → vt p = 0

  comp : ∀ p : ℕ, p.Prime → (∑ j ∈ range m, vK j p) + vP p ≤ vt p
  valuationTopComparison : vKN + vP T0 ≤ vt T0

  CardSubmodulesOfIndexLePow : ∀ j < m, ∀ p : ℕ, p.Prime → p ≠ l → p ≠ T0 → 0 ≤ vK j p

  CardSubmodulesAndLinearEquivBounds : ∀ j < m, ∀ p : ℕ, p.Prime → p ∉ Bad → (p : ℝ) ≤ x → p ≠ l → p ≠ T0 →
    gainCM l Ψ x a a1 w k m L0 p ≤ vK j p

  C7 : ∀ j < m, -(C * (a + L0) / ((l : ℝ) - 1)) ≤ vK j l

  primeValuation_nonneg : ∀ p : ℕ, p.Prime → 0 ≤ vP p

  C5 : -(C * m * f * b) ≤ vKN

  C6 : m * Real.log (b * v / Real.pi) - η
      - C * (m * Lcm a l / f + Lcm a l + (m : ℝ) ^ 2 * Lcm a l / k) ≤ Real.log T0

  integral_span_le_stable : Real.log T0 ≤ C * m * Lcm a l

def Params (C : ℝ) (l f m k : ℕ) (x a a1 b w L0 r η v : ℝ) : Prop :=
  1 ≤ C ∧ 2 * f + 1 = l ∧ 3 ≤ l ∧ 1 ≤ m ∧ m ≤ k ∧ f ≤ k ∧ 2 ≤ x ∧ (k : ℝ) ≤ x ∧ (k : ℝ) ^ 8 ≤ b ∧
    a = x * b ∧ a - C * b / (m : ℝ) ^ 2 ≤ a1 ∧ w ≤ b + C * (m * l + k) + C * b / (m : ℝ) ^ 2 ∧
    0 ≤ L0 ∧ L0 ≤ 2 * (k + 2 * m) * f * b ∧ 0 < r ∧ r ≤ 1 ∧ 0 ≤ η ∧ 0 < v

def MainCM (x L r η : ℝ) (m k f : ℕ) : ℝ :=
  (x * L / m + x * m * L / k) / r + x * η / m + x * L / f + k * f * L ^ 2

def OCCMEstimate : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ K : ℝ, ∀ (l : ℕ) [Fact l.Prime] (f m k : ℕ) (Φ : Finset (ZMod l)ˣ)
    (Bad : Finset ℕ) (x a a1 b w L0 r η v ℓ : ℝ),
    Params C l f m k x a a1 b w L0 r η v → IsCMType Φ → 1 ∈ Φ → l ∈ Bad → GoodAway l Bad x →
    ∀ (T1 : TypeParams l Φ Bad x a a1 b w L0 C r η v m k f)
      (T2 : TypeParams l (dualType Φ) Bad x a a1 b w L0 C r η v m k f),
    Real.eulerMascheroniConstant + Real.log (Real.pi / v) - ℓ ≤ (T1.logOm + T2.logOm) / 2 →
    Gz x ≤ x * ℓ + 2 * x * (∑ p ∈ Bad.filter Nat.Prime, Real.log p / p)
      + K * MainCM x (Lcm a l) r η m k f

def OCCMToZeta : Prop :=
  ∀ θ : ℝ, 0 ≤ θ → θ < 1 →
  (∀ ε : ℝ, 0 < ε → ∃ C K' x₀ : ℝ, 1 ≤ C ∧ ∀ x : ℝ, x₀ ≤ x →
    ∃ (l f m k : ℕ) (Φ : Finset (ZMod l)ˣ) (Bad : Finset ℕ) (a a1 b w L0 r η v ℓ : ℝ),
      l.Prime ∧ Params C l f m k x a a1 b w L0 r η v ∧ IsCMType Φ ∧ 1 ∈ Φ ∧ l ∈ Bad ∧
      GoodAway l Bad x ∧
      (∃ (T1 : TypeParams l Φ Bad x a a1 b w L0 C r η v m k f)
        (T2 : TypeParams l (dualType Φ) Bad x a a1 b w L0 C r η v m k f),
        Real.eulerMascheroniConstant + Real.log (Real.pi / v) - ℓ ≤ (T1.logOm + T2.logOm) / 2) ∧
      x * ℓ + 2 * x * (∑ p ∈ Bad.filter Nat.Prime, Real.log p / p) ≤ K' * x ^ (θ + ε) ∧
      MainCM x (Lcm a l) r η m k f ≤ K' * x ^ (θ + ε)) →
  ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0

def ZetaQuarterPowerCorollary : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ C x₀ : ℝ, 1 ≤ C ∧ ∀ x : ℝ, x₀ ≤ x →
    ∃ (l f m k : ℕ) (Φ : Finset (ZMod l)ˣ) (Bad : Finset ℕ) (a a1 b w L0 r η v ℓ : ℝ),
      l.Prime ∧ Params C l f m k x a a1 b w L0 r η v ∧ IsCMType Φ ∧ 1 ∈ Φ ∧ l ∈ Bad ∧
      GoodAway l Bad x ∧
      (∃ (T1 : TypeParams l Φ Bad x a a1 b w L0 C r η v m k f)
        (T2 : TypeParams l (dualType Φ) Bad x a a1 b w L0 C r η v m k f),
        Real.eulerMascheroniConstant + Real.log (Real.pi / v) - ℓ ≤ (T1.logOm + T2.logOm) / 2) ∧
      x ^ ((1 : ℝ) / 4) ≤ C * m ∧ (m : ℝ) ≤ C * x ^ ((1 : ℝ) / 4) ∧
      x ^ ((1 : ℝ) / 2) ≤ C * k ∧ (k : ℝ) ≤ C * x ^ ((1 : ℝ) / 2) ∧
      x ^ ((1 : ℝ) / 4) ≤ C * l ∧ (l : ℝ) ≤ C * x ^ ((1 : ℝ) / 4) ∧
      Real.log b ≤ Real.log x ^ 3 ∧
      x ^ (-ε) ≤ r ∧ η ≤ x ^ ε ∧
      (∑ p ∈ Bad.filter Nat.Prime, Real.log p / p) ≤ x ^ (ε - 1 / 4) ∧ ℓ ≤ x ^ (ε - 1 / 4)) →
  ∀ s : ℂ, 3 / 4 < s.re → riemannZeta s ≠ 0

def ProductFormula : Prop :=
  ∀ Δ : ℤ, Δ ≠ 0 →
    Real.log |(Δ : ℝ)| = ∑ p ∈ Δ.natAbs.primeFactors, (Δ.natAbs.factorization p : ℝ) * Real.log p

def DetGain : Prop :=
  ∀ (Δ : ℤ) (S : Finset ℕ) (g : ℕ → ℝ), Δ ≠ 0 → (∀ p ∈ S, p.Prime) →
    (∀ p ∈ S, g p ≤ (Δ.natAbs.factorization p : ℝ)) →
    ∑ p ∈ S, g p * Real.log p ≤ Real.log |(Δ : ℝ)|

end Formalism.B

end
-- END SOURCE Formalism.ProductFormula.StatementOCCM

-- BEGIN SOURCE Formalism.HalfLinks.Statement
section


noncomputable section

namespace Formalism.CMTypeGaloisData
open Finset ArithmeticFunction

open Formalism

abbrev Gal3 := Fin 3 → ℤˣ

def cc : Gal3 := fun _ => -1

def IsCMType3 (Φ : Finset Gal3) : Prop := 1 ∈ Φ ∧ ∀ s : Gal3, s ∈ Φ ↔ cc * s ∉ Φ

def oppType (Φ : Finset Gal3) : Finset Gal3 := insert 1 ((Φ.erase 1).image (fun s => cc * s))

def oddSet : Fin 4 → Finset (Fin 3) := ![{0}, {1}, {2}, Finset.univ]

def oddChar (i : Fin 4) (g : Gal3) : ℤ := ∏ j ∈ oddSet i, ((g j : ℤˣ) : ℤ)

def frob (chi : Fin 4 → ℕ → ℝ) (n : ℕ) : Gal3 := fun i => if chi (Fin.castSucc i) n = -1 then -1 else 1

def Unram (chi : Fin 4 → ℕ → ℝ) (X : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X → Λ n ≠ 0 →
    (∀ i : Fin 3, chi (Fin.castSucc i) n = 1 ∨ chi (Fin.castSucc i) n = -1) ∧
      chi 3 n = chi 0 n * chi 1 n * chi 2 n

def AT (chi : Fin 4 → ℕ → ℝ) (Ψ : Finset Gal3) (y : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊y⌋₊, if frob chi n ∉ Ψ then Λ n * (y / n - 1) else 0

def Schi4 (χ : ℕ → ℝ) (y : ℝ) : ℝ := ∑ n ∈ Icc 1 ⌊y⌋₊, Λ n * χ n * (y / n - 1)

def Gch (χ : ℕ → ℝ) (ell y : ℝ) : ℝ := Schi4 χ y + y * ell

def tp (x ε B : ℝ) (k : ℕ) (r : ℕ → ℕ) (p : ℕ) : ℝ :=
  x * B / (p : ℝ) ^ (2 * r p) + x ^ ε * (k + x * B / (p * k))

def classC (x ε B : ℝ) (m k : ℕ) (Pc : Finset ℕ) (κ : ℕ → ℝ) (r : ℕ → ℕ) (y0 : ℝ) : ℝ :=
  (∑ p ∈ Pc, Real.log p * (tp x ε B k r p / B + x ^ ε * m * κ p * x / p))
    + (∑ p ∈ Pc.filter (fun p : ℕ => (p : ℝ) ≤ y0), (r p : ℝ) * Real.log p)

structure HrData (θ ε x X : ℝ) (m : ℕ) where

  Pc : Finset ℕ
  κ : ℕ → ℝ
  r : ℕ → ℕ
  Pc_prime : ∀ p ∈ Pc, p.Prime
  Pc_le : ∀ p ∈ Pc, (p : ℝ) ≤ X
  κ_nonneg : ∀ p ∈ Pc, 0 ≤ κ p
  κ_sum : (∑ p ∈ Pc, κ p * Real.log p / p) ≤ x ^ (θ - 1 - ε) / m
  r_pos : ∀ p ∈ Pc, 1 ≤ r p
  r_le : ∀ p ∈ Pc, (r p : ℝ) ≤ x ^ ε
  r_small : ∀ p ∈ Pc, (p : ℝ) ≤ x ^ (1 - θ) → x ^ (1 - θ) * x ^ (1 - θ) ≤ (p : ℝ) ^ (2 * r p)
  r_large : ∀ p ∈ Pc, x ^ (1 - θ) < p → r p = 1

def ATg {G : Type} [DecidableEq G] (frob : ℕ → G) (Bad : Finset ℕ) (Ψ : Finset G) (y : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊y⌋₊, if n.minFac ∉ Bad ∧ frob n ∉ Ψ then Λ n * (y / n - 1) else 0

structure HostSizeData (G : Type) [CommGroup G] [Fintype G] [DecidableEq G] (X : ℝ) where
  c : G
  c_ne : c ≠ 1
  c_sq : c * c = 1
  nT : ℕ
  types : Fin nT → Finset G
  cm : ∀ t s, s ∈ types t ↔ c * s ∉ types t
  w : Fin nT → ℝ
  w_nonneg : ∀ t, 0 ≤ w t
  w_sum : (∑ t, w t) = 2
  chars : Finset (G →* ℂˣ)
  odd : ∀ ψ ∈ chars, ψ c = -1
  coef : (G →* ℂˣ) → ℝ
  decomp : ∀ s : G, (∑ t, w t * (if s ∉ types t then (1 : ℝ) else 0))
    = 1 - (∑ ψ ∈ chars, coef ψ * ((ψ s : ℂˣ) : ℂ).re)
  Bad : Finset ℕ
  frob : ℕ → G
  chi : (G →* ℂˣ) → ℕ → ℝ
  unram : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X → Λ n ≠ 0 → ∀ ψ ∈ chars,
    chi ψ n = if n.minFac ∈ Bad then 0 else ((ψ (frob n) : ℂˣ) : ℂ).re

structure HalfLinksCore (G : Type) [CommGroup G] [Fintype G] [DecidableEq G] (C ε θ x B D : ℝ)
    (m k f : ℕ) where
  host : HostSizeData G (4 * x * (m : ℝ) ^ 2)

  ell : (G →* ℂˣ) → ℝ

  ramP : Finset ℕ
  ram_ge : ∀ q ∈ ramP, D ≤ q
  ram_card : (ramP.card : ℝ) ≤ Real.log D

  L0 : ℝ
  initialLengthNonneg : 0 ≤ L0
  initialLengthLe : L0 ≤ 2 * (k + 2 * m) * f * B
  top : Fin m → ℝ
  low : Fin m → ℝ
  cls : Fin m → ℝ
  ram : Fin m → ℝ

  lift : ∀ j : Fin m,
    B * chebNode m j * (∑ t, host.w t * ATg host.frob host.Bad (host.types t) (x / chebNode m j))
      ≤ x * B * (Real.log (x / chebNode m j) - 1 - Real.eulerMascheroniConstant
          + (∑ ψ ∈ host.chars, host.coef ψ * ell ψ))
        + (top j + low j + cls j + ram j)

  top_le : (∑ j, top j) ≤ C * x ^ ε * (m * B) * (x / m + x * m / k)

  div : ∀ j, low j ≤ C * x ^ ε * f * m * B

  hr : HrData θ ε x (4 * x * (m : ℝ) ^ 2) m

  cls_le : (∑ j, cls j) ≤ C * x ^ ε * (m * B) * classC x ε B m k hr.Pc hr.κ hr.r (x ^ (1 - θ))

  ram_le : ∀ j, ram j ≤ ∑ q ∈ ramP, C * (x * B + L0) * Real.log q / ((q : ℝ) - 1)

structure HalfLinks (G : Type) [CommGroup G] [Fintype G] [DecidableEq G] (C ε θ x B D : ℝ)
    (m k f : ℕ) extends HalfLinksCore G C ε θ x B D m k f where

  landau : (∑ ψ ∈ host.chars, host.coef ψ * chebyshevWeightedAverage m x (Gch (host.chi ψ) (ell ψ)))
    ≤ C * Real.sqrt (x * Real.log x) * Real.log D ^ 2

def HalfSize (θ ε K x B D : ℝ) (m k f : ℕ) : Prop :=
  0 < m ∧ 0 < k ∧ 0 < B ∧ x ^ (1 - θ) ≤ m ∧ (m : ℝ) ≤ x ∧ x * m ≤ K * x ^ θ * k ∧ (k : ℝ) ≤ x ^ 2 ∧
    (f : ℝ) * m ≤ K * x ^ (θ + ε) ∧ (f : ℝ) ≤ x ∧ x ^ 4 * k ≤ B ∧ x ^ 4 ≤ D ∧ Real.log D ≤ x ^ ε

def HalfCore : Prop :=
  ∀ θ ε C K : ℝ, 1 / 2 ≤ θ → θ < 1 → 0 < ε → 1 ≤ C → ∃ K' x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (G : Type) [CommGroup G] [Fintype G] [DecidableEq G] (m k f : ℕ) (B D : ℝ),
      HalfSize θ ε K x B D m k f → ∀ H : HalfLinksCore G C ε θ x B D m k f,
      2 * x * (∑ p ∈ H.host.Bad.filter Nat.Prime, Real.log p / p) ≤ K * x ^ (θ + ε) →
      chebyshevWeightedAverage m x Gz - (∑ ψ ∈ H.host.chars, H.host.coef ψ * chebyshevWeightedAverage m x (Gch (H.host.chi ψ) (H.ell ψ)))
        ≤ K' * x ^ (θ + 3 * ε)

def HalfToZeta : Prop :=
  ∀ θ : ℝ, 1 / 2 ≤ θ → θ < 1 →
  (∀ ε : ℝ, 0 < ε → ∃ C K x₀ : ℝ, 1 ≤ C ∧ ∀ x : ℝ, x₀ ≤ x →
    ∃ (G : Type) (_ : CommGroup G) (_ : Fintype G) (_ : DecidableEq G) (m k f : ℕ) (B D : ℝ),
      HalfSize θ ε K x B D m k f ∧ ∃ H : HalfLinks G C ε θ x B D m k f,
        2 * x * (∑ p ∈ H.host.Bad.filter Nat.Prime, Real.log p / p) ≤ K * x ^ (θ + ε)) →
  ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0

def RiemannHypothesisOfHalfLinks : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ C K x₀ : ℝ, 1 ≤ C ∧ ∀ x : ℝ, x₀ ≤ x →
    ∃ (G : Type) (_ : CommGroup G) (_ : Fintype G) (_ : DecidableEq G) (m k f : ℕ) (B D : ℝ),
      HalfSize (1 / 2) ε K x B D m k f ∧ ∃ H : HalfLinks G C ε (1 / 2) x B D m k f,
        2 * x * (∑ p ∈ H.host.Bad.filter Nat.Prime, Real.log p / p) ≤ K * x ^ ((1 : ℝ) / 2 + ε)) →
  RiemannHypothesis

def HalfWindowAt (C ε x : ℝ) (m k f k0 : ℕ) (b t NA η D : ℝ) : Prop :=
  C * (m : ℝ) ^ 2 ≤ k ∧
  Real.log b ≤ x ^ ε ∧
  k * (4 * x * (m : ℝ) ^ 2) / m ≤ b ∧
  x ^ C ≤ b ∧
  k * (k0 * NA) ≤ m * b ∧
  0 < NA ∧ t = b / NA ∧ (k : ℝ) ≤ t ∧
  t ^ 2 * f * Real.log t ≤ m * b * x ^ ε ∧
  C * m * k * t ≤ η ∧
  2 * m * t ≤ η ∧
  t * η ≤ b ∧
  k * k0 * NA / m ≤ b ∧ b ≤ NA ^ 2 / (m * k) ∧
  (k : ℝ) ^ 2 * k0 ≤ NA ∧
  η * t * (k : ℝ) ^ C ≤ b ∧
  (k : ℝ) ^ C * Real.sqrt b ≤ η ∧
  x ^ (40 : ℝ) ≤ D ∧ Real.log D ≤ x ^ ε ∧ 4 * x * (m : ℝ) ^ 2 < D ∧
  (8 * D ^ 3) ^ C ≤ b ∧ D ^ C ≤ b

def HalfWindow : Prop :=
  ∀ C ε : ℝ, 1 ≤ C → 0 < ε → ε < 1 → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ f : ℕ, (f = 4 ∨ f = ⌈x ^ ε⌉₊) →
    ∃ (k0 : ℕ) (b t NA η : ℝ), 1 ≤ k0 ∧ Real.log b = Real.log x ^ 3 ∧
      HalfWindowAt C ε x ⌈x ^ (1 / 2 : ℝ)⌉₊ ⌈x ^ (1 + ε)⌉₊ f k0 b t NA η (x ^ (40 : ℝ)) ∧
      HalfSize (1 / 2) ε 8 x b (x ^ (40 : ℝ)) ⌈x ^ (1 / 2 : ℝ)⌉₊ ⌈x ^ (1 + ε)⌉₊ f

def Conflict1 : Prop :=
  ∀ (m : ℕ) (B t η : ℝ), 2 ≤ m → 0 < B → 2 ≤ t → t * η ≤ B →
    ∃ i j : Fin m, η < B * chebNode m i - B * chebNode m j

def Conflict2 : Prop :=
  ∀ ε c0 : ℝ, 0 < ε → 0 < c0 → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ (m k b : ℕ) (t : ℝ),
    (m : ℝ) ≤ 2 * x ^ (1 / 2 : ℝ) → x ^ (1 + ε) ≤ k → (k : ℝ) ≤ t → 1 ≤ b →
    ∃ l : ℕ, l.Prime ∧ b < l ∧ l ≤ 2 * b ∧ (b : ℝ) * m / t < l ∧
      c0 * m * x ^ ε * (1 + (b : ℝ) / l) < t

end Formalism.CMTypeGaloisData

end
-- END SOURCE Formalism.HalfLinks.Statement

-- BEGIN SOURCE Formalism.JacobiWeightFamilies.Statement
section


noncomputable section

namespace Formalism.WT
open Finset ArithmeticFunction

open Formalism Formalism.CMTypeGaloisData

def chiJ (d n : ℕ) : ℝ := (jacobiSym (n : ℤ) d : ℝ)

def DD (D z : ℝ) (M r : ℕ) : Finset ℕ :=
  (Icc ⌈D⌉₊ ⌊2 * D⌋₊).filter
    (fun d => d ≡ r [MOD 8 * M] ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, z < (p : ℝ))

def IsJacFamily (S : Finset ℕ) (χ : (d : ℕ) → DirichletCharacter ℂ d) : Prop :=
  ∀ d ∈ S, ∀ n : ℕ, χ d (n : ZMod d) = ((jacobiSym (n : ℤ) d : ℤ) : ℂ)

def L1 {N : ℕ} (χ : DirichletCharacter ℂ N) : ℝ :=
  if h : N = 0 then 0 else
    haveI : NeZero N := ⟨h⟩; (DirichletCharacter.LFunction χ 1).re

def ell {N : ℕ} (χ : DirichletCharacter ℂ N) : ℝ :=
  if h : N = 0 then 0 else
    haveI : NeZero N := ⟨h⟩;
    (deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1).re

def GJ (d : ℕ) (χ : DirichletCharacter ℂ d) (y : ℝ) : ℝ := Gch (chiJ d) (ell χ) y

def WParams (D : ℝ) (M r : ℕ) : Prop :=
  Odd M ∧ Squarefree M ∧ (M : ℝ) ≤ D ^ ((1 : ℝ) / 10) ∧ r % 4 = 3 ∧ Nat.Coprime r M ∧
    ∀ p : ℕ, p.Prime → p ∣ M → jacobiSym (p : ℤ) r = 1

def JacFamilyExists : Prop :=
  ∀ S : Finset ℕ, (∀ d ∈ S, Odd d) → ∃ χ : (d : ℕ) → DirichletCharacter ℂ d, IsJacFamily S χ

def WeightThm : Prop :=
  ∃ Cs : ℝ, ∀ C0 : ℝ, Cs ≤ C0 → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ (z : ℝ) (M r : ℕ),
    x ≤ z → z ≤ x ^ 4 → WParams (Real.exp (C0 * Real.log x ^ 2)) M r →
    ∀ χ : (d : ℕ) → DirichletCharacter ℂ d, IsJacFamily (DD (Real.exp (C0 * Real.log x ^ 2)) z M r) χ →
      0 < (∑ d ∈ DD (Real.exp (C0 * Real.log x ^ 2)) z M r, L1 (χ d)) ∧
      ∀ y : ℝ, 1 ≤ y → y ≤ (Real.exp (C0 * Real.log x ^ 2)) ^ ((1 : ℝ) / 10) →
        (∑ d ∈ DD (Real.exp (C0 * Real.log x ^ 2)) z M r, L1 (χ d) * GJ d (χ d) y)
          ≤ C * (Real.log y + y * (C0 * Real.log x ^ 2) ^ 2 *
              (Real.exp (-(C0 * Real.log x ^ 2 / (10 * Real.log z))) + C0 * Real.log x ^ 2 / z))
            * (∑ d ∈ DD (Real.exp (C0 * Real.log x ^ 2)) z M r, L1 (χ d))

def WeightCor : Prop :=
  ∃ Cs : ℝ, ∀ C0 : ℝ, Cs ≤ C0 → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ m : ℕ, 0 < m → (m : ℝ) ≤ x →
    ∀ (z : ℝ) (M r : ℕ),
    x ^ 3 ≤ z → z ≤ x ^ 4 → WParams (Real.exp (C0 * Real.log x ^ 2)) M r →
    ∀ χ : (d : ℕ) → DirichletCharacter ℂ d, IsJacFamily (DD (Real.exp (C0 * Real.log x ^ 2)) z M r) χ →
    ∀ E : ℝ, (∀ d ∈ DD (Real.exp (C0 * Real.log x ^ 2)) z M r, chebyshevWeightedAverage m x Gz - chebyshevWeightedAverage m x (GJ d (χ d)) ≤ E) →
      chebyshevWeightedAverage m x Gz ≤ E + C * Real.log x

def WeightedSieveImpliesRH : Prop :=
  ∃ Cs : ℝ, ∀ C0 : ℝ, Cs ≤ C0 →
  (∀ ε : ℝ, 0 < ε → ∃ C K x₀ : ℝ, 1 ≤ C ∧ ∀ x : ℝ, x₀ ≤ x →
    ∃ (m k f : ℕ) (B D' z : ℝ) (M r : ℕ) (χ : (d : ℕ) → DirichletCharacter ℂ d),
      HalfSize (1 / 2) ε K x B D' m k f ∧
      x ^ 3 ≤ z ∧ z ≤ x ^ 4 ∧
      WParams (Real.exp (C0 * Real.log x ^ 2)) M r ∧
      IsJacFamily (DD (Real.exp (C0 * Real.log x ^ 2)) z M r) χ ∧
      ∀ d ∈ DD (Real.exp (C0 * Real.log x ^ 2)) z M r,
        ∃ (G : Type) (_ : CommGroup G) (_ : Fintype G) (_ : DecidableEq G)
          (H : HalfLinksCore G C ε (1 / 2) x B D' m k f),
          2 * x * (∑ p ∈ H.host.Bad.filter Nat.Prime, Real.log p / p) ≤ K * x ^ ((1 : ℝ) / 2 + ε) ∧
          (∑ ψ ∈ H.host.chars, H.host.coef ψ * chebyshevWeightedAverage m x (Gch (H.host.chi ψ) (H.ell ψ)))
            ≤ chebyshevWeightedAverage m x (GJ d (χ d))) →
  RiemannHypothesis

end Formalism.WT

end
-- END SOURCE Formalism.JacobiWeightFamilies.Statement

-- BEGIN SOURCE Formalism.StatementFL
section


noncomputable section

namespace Formalism
open Complex Set

open ArithmeticFunction in

def SchiC {N : ℕ} (χ : DirichletCharacter ℂ N) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℂ) * χ n * ((x / n - 1 : ℝ) : ℂ)

def GchiC {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (x : ℝ) : ℂ :=
  SchiC χ x + (deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1) * x

def famComb {ι : Type} [Fintype ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : (i : ι) → DirichletCharacter ℂ (N i)) (c : ι → ℂ) (x : ℝ) : ℝ :=
  Gz x - (∑ i, c i * GchiC (χ i) x).re

def FamilyLandauC : Prop :=
  ∀ (ι : Type) [Fintype ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : (i : ι) → DirichletCharacter ℂ (N i)) (c : ι → ℂ),
  (∀ i, χ i ≠ 1) →
  (∀ x : ℝ, 1 ≤ x → (∑ i, c i * GchiC (χ i) x).im = 0) →
  ∀ s₀ : ℝ, (s₀ = 1 ∨ s₀ = -1) → ∀ θ : ℝ, 0 < θ → θ < 1 →
  (∀ i, c i ≠ 0 → ∀ σ : ℝ, θ < σ → σ < 1 → DirichletCharacter.LFunction (χ i) σ ≠ 0) →
  (∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → s₀ * famComb N χ c x ≤ C * x ^ θ) →
  ∀ ρ : ℂ, θ < ρ.re → ρ ≠ 1 →
    (∀ i, c i ≠ 0 → DirichletCharacter.LFunction (χ i) ρ ≠ 0) → riemannZeta ρ ≠ 0

def FamilyLandauCW3 : Prop :=
  ∀ (ι : Type) [Fintype ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : (i : ι) → DirichletCharacter ℂ (N i)) (c : ι → ℂ),
  (∀ i, χ i ≠ 1) →
  (∀ x : ℝ, 1 ≤ x → (∑ i, c i * GchiC (χ i) x).im = 0) →
  ∀ s₀ : ℝ, (s₀ = 1 ∨ s₀ = -1) → ∀ θ : ℝ, 0 ≤ θ → θ < 1 →
  (∀ i, c i ≠ 0 → ∀ σ : ℝ, θ < σ → σ < 1 → DirichletCharacter.LFunction (χ i) σ ≠ 0) →
  (∀ ε : ℝ, 0 < ε → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∃ m : ℕ, 0 < m ∧ x ^ (1 - θ - ε) ≤ m ∧ s₀ * chebyshevWeightedAverage m x (famComb N χ c) ≤ C * x ^ (θ + ε)) →
  ∀ ρ : ℂ, θ < ρ.re → ρ ≠ 1 →
    (∀ i, c i ≠ 0 → DirichletCharacter.LFunction (χ i) ρ ≠ 0) → riemannZeta ρ ≠ 0

end Formalism

end
-- END SOURCE Formalism.StatementFL

-- BEGIN SOURCE Formalism.LFunctionBounds.Statement
section


noncomputable section

namespace Formalism.FX
open Complex

open Classical

def triples (l : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 l ×ˢ Finset.Icc 1 l ×ˢ Finset.Icc 1 l).filter (fun S => S.1 + S.2.1 + S.2.2 = l)

def IsProb (l : ℕ) (ν : ℕ × ℕ × ℕ → ℝ) : Prop :=
  (∀ S ∈ triples l, 0 ≤ ν S) ∧ ∑ S ∈ triples l, ν S = 1

def W (l : ℕ) (ν : ℕ × ℕ × ℕ → ℝ) (x : ℕ) : ℝ :=
  ∑ S ∈ triples l, ν S *
    ((if S.1 = x then 1 else 0) + (if S.2.1 = x then 1 else 0) + (if S.2.2 = x then 1 else 0))

def Snu (l : ℕ) (ν : ℕ × ℕ × ℕ → ℝ) (χ : DirichletCharacter ℂ l) : ℂ :=
  ∑ x ∈ Finset.Ioo 0 l, (W l ν x : ℂ) * (starRingEnd ℂ) (χ (x : ZMod l))

def cW (l : ℕ) [NeZero l] (ν : ℕ × ℕ × ℕ → ℝ) (χ : DirichletCharacter ℂ l) : ℂ :=
  DirichletCharacter.LFunction χ 0 * Snu l ν χ / ((((l : ℝ) - 1) / 2 : ℝ) : ℂ)

def oddChars (l : ℕ) [NeZero l] : Finset (DirichletCharacter ℂ l) :=
  @Finset.filter _ (fun χ => χ.Odd) (Classical.decPred _) (@Finset.univ _ (Fintype.ofFinite _))

def saw (y : ℝ) : ℝ := if Int.fract y = 0 then 0 else Int.fract y - 1 / 2

def sgnS (l : ℕ) (S : ℕ × ℕ × ℕ) (t : ℤ) : ℝ :=
  -2 * (saw ((t : ℝ) * (S.1 : ℝ) / (l : ℝ)) + saw ((t : ℝ) * (S.2.1 : ℝ) / (l : ℝ)) +
    saw ((t : ℝ) * (S.2.2 : ℝ) / (l : ℝ)))

def oNu (l : ℕ) (ν : ℕ × ℕ × ℕ → ℝ) (t : ℤ) : ℝ := ∑ S ∈ triples l, ν S * sgnS l S t

def gam (s : ℝ) : ℝ := Real.Gamma s / Real.Gamma (1 - s)

def logOm1 (l : ℕ) (S : ℕ × ℕ × ℕ) : ℝ :=
  -Real.log l + (Real.log (gam ((S.1 : ℝ) / (l : ℝ))) + Real.log (gam ((S.2.1 : ℝ) / (l : ℝ))) +
    Real.log (gam ((S.2.2 : ℝ) / (l : ℝ))))

def PeriodIdentity : Prop :=
  ∀ (l : ℕ) [NeZero l], l.Prime → l ≠ 2 → ∀ ν : ℕ × ℕ × ℕ → ℝ, IsProb l ν →
    (∀ t : ℤ, ¬ (l : ℤ) ∣ t →
      ((oNu l ν t : ℝ) : ℂ) = ∑ χ ∈ oddChars l, cW l ν χ * (starRingEnd ℂ) (χ (t : ZMod l))) ∧
    (∑ χ ∈ oddChars l, cW l ν χ = 1) ∧
    (∀ χ ∈ oddChars l, cW l ν χ⁻¹ = (starRingEnd ℂ) (cW l ν χ)) ∧
    (((∑ S ∈ triples l, ν S * logOm1 l S : ℝ) : ℂ) =
      (Real.eulerMascheroniConstant : ℂ) + (Real.log (2 * Real.pi / l) : ℂ) -
        ∑ χ ∈ oddChars l, cW l ν χ *
          (deriv (DirichletCharacter.LFunction χ⁻¹) 1 / DirichletCharacter.LFunction χ⁻¹ 1))

def KillingLemma : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ (l : ℕ) [NeZero l], l.Prime → l₀ ≤ l →
    ∀ BB : Finset (DirichletCharacter ℂ l), BB ⊆ oddChars l → (∀ χ ∈ BB, χ⁻¹ ∈ BB) →
      (BB.card : ℝ) ≤ (l : ℝ) ^ (1 - ε) →
      ∃ ν : ℕ × ℕ × ℕ → ℝ, IsProb l ν ∧ ∀ χ ∈ BB, cW l ν χ = 0

def zeroChars (l : ℕ) [NeZero l] (θ : ℝ) (Z : Finset ℂ) : Finset (DirichletCharacter ℂ l) :=
  @Finset.filter _ (fun χ => (∃ σ : ℝ, θ ≤ σ ∧ σ ≤ 1 ∧ DirichletCharacter.LFunction χ σ = 0) ∨
      ∃ z ∈ Z, DirichletCharacter.LFunction χ z = 0) (Classical.decPred _)
    (@Finset.univ _ (Fintype.ofFinite _))

def Density : Prop :=
  ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → ∃ δ : ℝ, 0 < δ ∧ ∀ T : ℝ, 1 ≤ T → ∀ k : ℕ, ∃ C : ℝ,
    ∀ (l : ℕ) [NeZero l], l.Prime → ∀ Z : Finset ℂ, Z.card ≤ k →
      (∀ z ∈ Z, θ ≤ z.re ∧ |z.im| ≤ T) →
      ((zeroChars l θ Z).card : ℝ) ≤ C * (l : ℝ) ^ (1 - δ)

def zeroCharsRect (l : ℕ) [NeZero l] (θ T : ℝ) : Finset (DirichletCharacter ℂ l) :=
  @Finset.filter _ (fun χ => ∃ s : ℂ, θ ≤ s.re ∧ |s.im| ≤ T ∧ DirichletCharacter.LFunction χ s = 0)
    (Classical.decPred _) (@Finset.univ _ (Fintype.ofFinite _))

def DensityRect : Prop :=
  ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → ∃ δ : ℝ, 0 < δ ∧ ∀ T : ℝ, 1 ≤ T → ∃ C : ℝ,
    ∀ (l : ℕ) [NeZero l], l.Prime → ((zeroCharsRect l θ T).card : ℝ) ≤ C * (l : ℝ) ^ (1 - δ)

def inCM (l : ℕ) (S : ℕ × ℕ × ℕ) (n : ℕ) : Prop :=
  Int.fract ((n * S.1 : ℝ) / l) + Int.fract ((n * S.2.1 : ℝ) / l) < 1

open ArithmeticFunction in

def AS (l : ℕ) (S : ℕ × ℕ × ℕ) (y : ℝ) : ℝ :=
  2 * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
    if ¬ l ∣ n ∧ ¬ inCM l S n then Λ n * max 0 (y / (n : ℝ) - 1) else 0

def Al (l : ℕ) (y : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 ⌊y⌋₊, Real.log l * max 0 (y / (l : ℝ) ^ i - 1)

def logPiV (l : ℕ) : ℝ := Real.log (2 * Real.pi / l) + Real.log l / ((l : ℝ) - 1)

def tripleMainTerm (l : ℕ) (S : ℕ × ℕ × ℕ) (y : ℝ) : ℝ :=
  y * (Real.log y - 1 - logOm1 l S + logPiV l)

def FixedLPointwise : Prop :=
  ∀ θ : ℝ, 1 / 2 ≤ θ → θ < 1 →
  (∀ L₀ : ℕ, ∃ l : ℕ, L₀ ≤ l ∧ l.Prime ∧
    ∀ ε : ℝ, 0 < ε → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ S ∈ triples l,
      AS l S x + 2 * Al l x ≤ tripleMainTerm l S x + C * x ^ (θ + ε)) →
  ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0

def FixedLW3 : Prop :=
  ∀ θ : ℝ, 1 / 2 ≤ θ → θ < 1 →
  (∀ L₀ : ℕ, ∃ l : ℕ, L₀ ≤ l ∧ l.Prime ∧
    ∀ ε : ℝ, 0 < ε → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∃ m : ℕ, 0 < m ∧ x ^ (1 - θ - ε) ≤ m ∧
      ∀ S ∈ triples l,
        chebyshevWeightedAverage m x (fun y => AS l S y + 2 * Al l y) ≤ chebyshevWeightedAverage m x (tripleMainTerm l S) + C * x ^ (θ + ε)) →
  ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0

example : triples 3 = {(1, 1, 1)} := by decide
example : saw (1 / 2) = 0 := by norm_num [saw]
example (y : ℝ) : saw (y + 1) = saw y := by simp [saw]

def Theorem7 : Prop :=
  ∀ θ : ℝ, 1 / 2 ≤ θ → θ < 1 →
  (∀ ε : ℝ, 0 < ε → ∀ L₀ : ℕ, ∃ l : ℕ, L₀ ≤ l ∧ l.Prime ∧
    ∀ S ∈ triples l, ∀ x : ℝ, (l : ℝ) ^ (1 / ε) ≤ x → x ≤ (l : ℝ) ^ (1300 / ε) →
      AS l S x + 2 * Al l x ≤ tripleMainTerm l S x + x ^ (θ + ε)) →
  ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0

def PrimesLL : Prop :=
  ∀ K : ℝ, 0 < K → ∀ L₀ : ℕ, ∃ l : ℕ, L₀ ≤ l ∧ l.Prime ∧ l % 4 = 3 ∧
    ∀ p : ℕ, p.Prime → p ∣ (l - 1) / 2 → K * Real.log l ≤ p

end Formalism.FX

end
-- END SOURCE Formalism.LFunctionBounds.Statement

-- BEGIN SOURCE Formalism.LFunctionBounds.PositivityBound
section


noncomputable section

namespace Formalism.FX
open Complex

open Classical

def allChars (l : ℕ) [NeZero l] : Finset (DirichletCharacter ℂ l) := @Finset.univ _ (Fintype.ofFinite _)

def IX {l : ℕ} (χ : DirichletCharacter ℂ l) (X : ℕ) : ℂ := ∑ x ∈ Finset.Icc 1 X, χ (x : ZMod l)

def LFunZero : Prop :=
  ∀ (l : ℕ) [NeZero l], l.Prime → ∀ χ : DirichletCharacter ℂ l, χ ≠ 1 →
    DirichletCharacter.LFunction χ 0 = -(1 / (l : ℂ)) * ∑ x ∈ Finset.Ioo 0 l, χ (x : ZMod l) * (x : ℂ)

def Lerch : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1 →
    HasDerivAt (fun s : ℂ => HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s)
      (((Real.log (Real.Gamma a) - Real.log (2 * Real.pi) / 2 : ℝ)) : ℂ) 0

def LogDerivZeroOdd : Prop :=
  ∀ (l : ℕ) [NeZero l], l.Prime → ∀ χ : DirichletCharacter ℂ l, χ.Odd →
    DirichletCharacter.LFunction χ 0 ≠ 0 ∧
    deriv (DirichletCharacter.LFunction χ) 0 / DirichletCharacter.LFunction χ 0 =
      (Real.eulerMascheroniConstant : ℂ) + (Real.log (2 * Real.pi / l) : ℂ) -
        deriv (DirichletCharacter.LFunction χ⁻¹) 1 / DirichletCharacter.LFunction χ⁻¹ 1

def Gordan : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (n : ℕ) (v : ι → Fin n → ℝ),
    (∃ ν : ι → ℝ, (∀ i, 0 ≤ ν i) ∧ ∑ i, ν i = 1 ∧ ∀ j, ∑ i, ν i * v i j = 0) ∨
    ∃ w : Fin n → ℝ, ∀ i, 0 < ∑ j, w j * v i j

def PositivityBound : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ l : ℕ, 3 ≤ l → Odd l → ∀ φ : ℕ → ℝ,
    (∀ x, 0 < x → x < l → φ (l - x) = -φ x) →
    (∀ S ∈ triples l, 0 < φ S.1 + φ S.2.1 + φ S.2.2) →
    ∃ X : ℕ, 1 ≤ X ∧ X ≤ (l - 1) / 2 ∧
      (X : ℝ) * ∑ x ∈ Finset.Ioo 0 l, φ x ^ 2 ≤
        K * (1 + Real.log l) * (∑ x ∈ Finset.Icc 1 X, φ x) ^ 2

def ParsevalHolder : Prop :=
  ∀ (l : ℕ) [NeZero l], l.Prime → ∀ (BB : Finset (DirichletCharacter ℂ l))
    (a : DirichletCharacter ℂ l → ℂ) (X : ℕ),
    ‖∑ x ∈ Finset.Icc 1 X, ∑ χ ∈ BB, a χ * χ (x : ZMod l)‖ ^ 2 ≤
      (∑ x ∈ Finset.Ioo 0 l, ‖∑ χ ∈ BB, a χ * χ (x : ZMod l)‖ ^ 2) / ((l : ℝ) - 1) *
        Real.sqrt BB.card * Real.sqrt (∑ χ ∈ BB, ‖IX χ X‖ ^ 4)

def DivisorBound : Prop :=
  ∀ e : ℝ, 0 < e → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ C * (n : ℝ) ^ e

def M4 : Prop :=
  ∀ e : ℝ, 0 < e → ∃ C : ℝ, ∀ (l : ℕ) [NeZero l], l.Prime → ∀ X : ℕ, X ≤ l →
    ∑ χ ∈ (allChars l).filter (· ≠ 1), ‖IX χ X‖ ^ 4 ≤ C * (l : ℝ) ^ (1 + e) * (X : ℝ) ^ 2

def PolyaVinogradov : Prop :=
  ∃ K : ℝ, ∀ (l : ℕ) [NeZero l], l.Prime → ∀ χ : DirichletCharacter ℂ l, χ ≠ 1 → ∀ M N : ℕ,
    ‖∑ n ∈ Finset.Ico M (M + N), χ (n : ZMod l)‖ ≤ K * Real.sqrt l * (1 + Real.log l)

def LPartialSum : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ B : ℝ,
    (∀ M : ℕ, ‖∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q)‖ ≤ B) →
    ∀ s : ℂ, 0 < s.re → ∀ N : ℕ, 1 ≤ N →
      ‖DirichletCharacter.LFunction χ s - ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) * (n : ℂ) ^ (-s)‖ ≤
        2 * B * (1 + ‖s‖ / s.re) * (N : ℝ) ^ (-s.re)

def SubMeanDisc : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ (z : ℂ) (r : ℝ), 0 < r →
    ‖f z‖ ^ 2 ≤ (1 / (Real.pi * r ^ 2)) * ∫ w in Metric.ball z r, ‖f w‖ ^ 2

def CharOrtho : Prop :=
  ∀ (l : ℕ) [NeZero l], l.Prime → ∀ (b : ℕ → ℂ) (Y : ℕ),
    ∑ χ ∈ allChars l, ‖∑ n ∈ Finset.Ioc Y l, b n * χ (n : ZMod l)‖ ^ 2 ≤
      ((l : ℝ) - 1) * ∑ n ∈ Finset.Ioc Y l, ‖b n‖ ^ 2

def LConj : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → ∀ s : ℂ,
    DirichletCharacter.LFunction χ⁻¹ ((starRingEnd ℂ) s) =
      (starRingEnd ℂ) (DirichletCharacter.LFunction χ s)

def AlAsymp : Prop :=
  ∀ l : ℕ, 2 ≤ l → ∀ y : ℝ, 1 ≤ y →
    0 ≤ y * Real.log l / ((l : ℝ) - 1) - Al l y ∧
      y * Real.log l / ((l : ℝ) - 1) - Al l y ≤ 2 * Real.log l + Real.log y

end Formalism.FX

end
-- END SOURCE Formalism.LFunctionBounds.PositivityBound

-- BEGIN SOURCE Formalism.JacobiWeightFamilies.LFunctionOnePositive
section


noncomputable section

namespace Formalism.WT
open Finset ArithmeticFunction

open Formalism Formalism.CMTypeGaloisData

def Pz (z : ℝ) (M : ℕ) : Finset ℕ := (range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ 2 * M)

def AP (D : ℝ) (M r : ℕ) : Finset ℕ := (Icc ⌈D⌉₊ ⌊2 * D⌋₊).filter (fun d => d ≡ r [MOD 8 * M])

def Lcount (D : ℝ) : ℝ := ((Icc ⌈D⌉₊ ⌊2 * D⌋₊).card : ℝ)

def wS (P : Finset ℕ) (t d : ℕ) : ℝ :=
  ∑ S ∈ ((P.filter (· ∣ d)).powerset).filter (fun S => S.card ≤ t), (-1 : ℝ) ^ S.card

def esym (P : Finset ℕ) (t : ℕ) : ℝ := ∑ S ∈ P.powersetCard t, ∏ p ∈ S, (1 : ℝ) / p

def Vz (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - 1 / (p : ℝ))

def roughPart (M k : ℕ) : ℕ := k / Nat.gcd k ((2 * M) ^ k)

def gM (M : ℕ) (ep : ℝ) (k : ℕ) : ℝ := ep ^ (k.factorization 2) * (if IsSquare (roughPart M k) then 1 else 0)

def Lmain (M : ℕ) (ep : ℝ) (N : ℕ) : ℝ := ∑ m ∈ Icc 1 N, gM M ep m / m

def Tmain (M : ℕ) (ep : ℝ) (N : ℕ) (y : ℝ) : ℝ :=
  (∑ n ∈ Icc 1 ⌊y⌋₊, Λ n * (y - n) / n * (∑ m ∈ Icc 1 N, gM M ep (n * m) / m))
    - y * (∑ k ∈ Icc 1 N, gM M ep k * Real.log k / k)

def sieveErr (D z : ℝ) (M t N : ℕ) (y : ℝ) : ℝ :=
  Lcount D / (8 * M) * (esym (Pz z M) (t + 1) + Vz (Pz z M) * (2 * Real.log (N * y + 1) / z))
    + ((N : ℝ) * y + 1) ^ ((3 : ℝ) / 5) * (((Pz z M).card : ℝ) + 1) ^ (t + 1)
    + D / (M * z) + Real.sqrt (2 * D) + 1
    + (Lcount D / (8 * M) + 1) * Real.sqrt (2 * D) * (1 + Real.log (2 * D)) * Real.log N / N

def AltSum : Prop :=
  ∀ {α : Type} [DecidableEq α] (A : Finset α) (t : ℕ), A.Nonempty →
    (∑ S ∈ A.powerset.filter (fun S => S.card ≤ t), (-1 : ℝ) ^ S.card)
      = (-1 : ℝ) ^ t * ((A.card - 1).choose t : ℝ)

def Bonferroni : Prop :=
  ∀ {α : Type} [DecidableEq α] (A : Finset α) (g : α → ℝ), (∀ a ∈ A, 0 ≤ g a ∧ g a ≤ 1) → ∀ t : ℕ,
    |(∑ S ∈ A.powerset.filter (fun S => S.card ≤ t), (-1 : ℝ) ^ S.card * ∏ a ∈ S, g a)
        - ∏ a ∈ A, (1 - g a)| ≤ ∑ S ∈ A.powersetCard (t + 1), ∏ a ∈ S, g a ∧
    (∑ S ∈ A.powersetCard (t + 1), ∏ a ∈ S, g a) ≤ (∑ a ∈ A, g a) ^ (t + 1) / ((t + 1).factorial : ℝ)

def MertensP : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ z : ℝ, 3 ≤ z →
    (∑ p ∈ (range (⌊z⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p) ≤ Real.log (Real.log z) + K ∧
    1 / (K * Real.log z) ≤ ∏ p ∈ (range (⌊z⌋₊ + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))

def PVPrim : Prop :=
  ∃ K : ℝ, ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → χ ≠ 1 → ∀ a L : ℕ,
    ‖∑ n ∈ Ico a (a + L), χ (n : ZMod N)‖ ≤ K * Real.sqrt N * (1 + Real.log N)

def JacChar : Prop :=
  ∀ d : ℕ, Odd d → ∃ χ : DirichletCharacter ℂ d, ∀ n : ℕ, χ (n : ZMod d) = ((jacobiSym (n : ℤ) d : ℤ) : ℂ)

def JacPrim : Prop :=
  ∀ d : ℕ, Odd d → Squarefree d → 1 < d → ∀ χ : DirichletCharacter ℂ d,
    (∀ n : ℕ, χ (n : ZMod d) = ((jacobiSym (n : ℤ) d : ℤ) : ℂ)) → χ.IsPrimitive ∧ χ ≠ 1

def LFunctionOnePositive : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → (∀ n : ℕ, (χ (n : ZMod N)).im = 0) →
    0 < (DirichletCharacter.LFunction χ 1).re

def LDerivApprox : Prop :=
  ∃ K : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ B : ℝ,
    (∀ M : ℕ, ‖∑ n ∈ Icc 1 M, χ (n : ZMod q)‖ ≤ B) → ∀ N : ℕ, 3 ≤ N →
      ‖deriv (DirichletCharacter.LFunction χ) 1
          + ∑ n ∈ Icc 1 N, χ (n : ZMod q) * (Real.log n : ℂ) / (n : ℂ)‖ ≤ K * B * Real.log N / N

def LApprox : Prop :=
  ∃ K : ℝ, ∀ (d : ℕ) (χ : DirichletCharacter ℂ d), Odd d → Squarefree d → 3 ≤ d →
    (∀ n : ℕ, χ (n : ZMod d) = ((jacobiSym (n : ℤ) d : ℤ) : ℂ)) → ∀ N : ℕ, 3 ≤ N →
      0 < L1 χ ∧
      |L1 χ - ∑ m ∈ Icc (1 : ℕ) N, chiJ d m / m| ≤ K * Real.sqrt d * (1 + Real.log d) / N ∧
      |L1 χ * ell χ + ∑ k ∈ Icc (1 : ℕ) N, chiJ d k * Real.log k / k|
        ≤ K * Real.sqrt d * (1 + Real.log d) * Real.log N / N

def JacSplit : Prop :=
  ∀ M r d k : ℕ, Odd M → r % 4 = 3 → Nat.Coprime r M → (∀ p : ℕ, p.Prime → p ∣ M → jacobiSym (p : ℤ) r = 1) →
    d ≡ r [MOD 8 * M] → 1 ≤ k →
      jacobiSym (k : ℤ) d = jacobiSym 2 r ^ (k.factorization 2) * jacobiSym (-(d : ℤ)) (roughPart M k)

def APCharSum : Prop :=
  ∀ k Q a A B : ℕ, Odd k → 1 ≤ Q → Nat.Coprime Q k →
    |(∑ n ∈ (Icc A B).filter (· ≡ a [MOD Q]), (jacobiSym (-(n : ℤ)) k : ℝ))
        - (if IsSquare k then ((B + 1 - A : ℕ) : ℝ) / Q * (k.totient : ℝ) / k else 0)| ≤ 2 * k + 2

def APCharSumPV : Prop :=
  ∃ K : ℝ, ∀ k Q a A B : ℕ, Odd k → 1 ≤ Q → Nat.Coprime Q k →
    |(∑ n ∈ (Icc A B).filter (· ≡ a [MOD Q]), (jacobiSym (-(n : ℤ)) k : ℝ))
        - (if IsSquare k then ((B + 1 - A : ℕ) : ℝ) / Q * (k.totient : ℝ) / k else 0)| ≤ K * (k : ℝ) ^ ((3 : ℝ) / 5)

def NonSqfree : Prop :=
  ∀ (D z : ℝ) (M r : ℕ), 1 ≤ D → 2 ≤ z → Odd M → r % 4 = 3 → Nat.Coprime r M →
    (((AP D M r).filter (fun d : ℕ => (∀ p ∈ d.primeFactors, z < (p : ℝ)) ∧ ¬ Squarefree d)).card : ℝ)
      ≤ D / (M * z) + Real.sqrt (2 * D) + 1

def SieveW : Prop :=
  ∀ (D z : ℝ) (M r t : ℕ), 1 ≤ D → 2 ≤ z → Odd M → r % 4 = 3 → Nat.Coprime r M → Even t →
    (∀ d ∈ AP D M r, (if ∀ p ∈ d.primeFactors, z < (p : ℝ) then (1 : ℝ) else 0) ≤ wS (Pz z M) t d) ∧
    (∑ d ∈ AP D M r, (wS (Pz z M) t d - (if ∀ p ∈ d.primeFactors, z < (p : ℝ) then (1 : ℝ) else 0)))
      ≤ Lcount D / (8 * M) * esym (Pz z M) (t + 1) + (((Pz z M).card : ℝ) + 1) ^ (t + 1)

def SieveChar : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (D z : ℝ) (M r t k : ℕ), 1 ≤ D → 2 ≤ z → Odd M → r % 4 = 3 → Nat.Coprime r M →
    (∀ p : ℕ, p.Prime → p ∣ M → jacobiSym (p : ℤ) r = 1) → 1 ≤ k →
      |(∑ d ∈ AP D M r, wS (Pz z M) t d * chiJ d k)
          - gM M (jacobiSym 2 r : ℝ) k * (Lcount D / (8 * M)) * Vz (Pz z M)|
        ≤ Lcount D / (8 * M) * (esym (Pz z M) (t + 1) + Vz (Pz z M) * (2 * Real.log (k + 1) / z))
          + K * (k : ℝ) ^ ((3 : ℝ) / 5) * (((Pz z M).card : ℝ) + 1) ^ t

def MainTerm : Prop :=
  ∃ K : ℝ, ∀ (M : ℕ) (ep : ℝ), Odd M → Squarefree M → (ep = 1 ∨ ep = -1) → ∀ N : ℕ, 1 ≤ N → ∀ y : ℝ, 1 ≤ y →
    2 / 3 - K * (2 * M : ℝ) ^ 2 * (1 + Real.log (2 * M)) / Real.sqrt N ≤ Lmain M ep N ∧
    Tmain M ep N y ≤ 3 * Real.log y * Lmain M ep N
      + K * (2 * M : ℝ) ^ 2 * (1 + Real.log (2 * M)) * y * (2 + Real.log y + Real.log N) ^ 2 / Real.sqrt N

def WeightExplicit : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (D z y : ℝ) (M r t N : ℕ) (χ : (d : ℕ) → DirichletCharacter ℂ d),
    3 ≤ D → 2 ≤ z → 1 ≤ y → 3 ≤ N → Even t → Odd M → r % 4 = 3 → Nat.Coprime r M →
    (∀ p : ℕ, p.Prime → p ∣ M → jacobiSym (p : ℤ) r = 1) → IsJacFamily (DD D z M r) χ →
      |(∑ d ∈ DD D z M r, L1 (χ d) * GJ d (χ d) y)
          - Lcount D / (8 * M) * Vz (Pz z M) * Tmain M (jacobiSym 2 r : ℝ) N y|
        ≤ K * y * (1 + Real.log y + Real.log N) ^ 2 * sieveErr D z M t N y ∧
      |(∑ d ∈ DD D z M r, L1 (χ d)) - Lcount D / (8 * M) * Vz (Pz z M) * Lmain M (jacobiSym 2 r : ℝ) N|
        ≤ K * (1 + Real.log y + Real.log N) ^ 2 * sieveErr D z M t N y

end Formalism.WT

end
-- END SOURCE Formalism.JacobiWeightFamilies.LFunctionOnePositive

-- BEGIN SOURCE Formalism.TwistFamilyExistence.Statement
section


noncomputable section

namespace Formalism.TwistFamilyExistence₂
open Finset ArithmeticFunction

open Formalism Formalism.CMTypeGaloisData Formalism.WT

def Lc {N : ℕ} (χ : DirichletCharacter ℂ N) : ℂ :=
  if h : N = 0 then 0 else
    haveI : NeZero N := ⟨h⟩; DirichletCharacter.LFunction χ 1

def Ldc {N : ℕ} (χ : DirichletCharacter ℂ N) : ℂ :=
  if h : N = 0 then 0 else
    haveI : NeZero N := ⟨h⟩; deriv (DirichletCharacter.LFunction χ) 1

def chiT {q : ℕ} (d : ℕ) (ψ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  ((jacobiSym (n : ℤ) d : ℤ) : ℂ) * ψ (n : ZMod q)

def IsTwistFamily {q : ℕ} (S : Finset ℕ) (ψ : DirichletCharacter ℂ q)
    (χ : (d : ℕ) → DirichletCharacter ℂ (d * q)) : Prop :=
  ∀ d ∈ S, ∀ n : ℕ, χ d (n : ZMod (d * q)) = chiT d ψ n

def TwistFamilyExists : Prop :=
  ∀ (q : ℕ) (ψ : DirichletCharacter ℂ q) (S : Finset ℕ), (∀ d ∈ S, Odd d) →
    ∃ χ : (d : ℕ) → DirichletCharacter ℂ (d * q), IsTwistFamily S ψ χ

def GT (χ : ℕ → ℂ) (Lv Ld : ℂ) (y : ℝ) : ℂ :=
  (∑ n ∈ Icc 1 ⌊y⌋₊, ((Λ n : ℝ) : ℂ) * χ n * ((y / n - 1 : ℝ) : ℂ)) + (y : ℂ) * (Ld / Lv)

def primesUpTo (y0 : ℝ) : Finset ℕ := (range (⌊y0⌋₊ + 1)).filter Nat.Prime

def Mo (χ : ℕ → ℂ) (y0 : ℝ) (K : ℕ) : ℂ :=
  ∑ S ∈ (primesUpTo y0).powerset.filter (fun S => S.card ≤ K),
    (-1 : ℂ) ^ S.card * χ (∏ p ∈ S, p) / (((∏ p ∈ S, p : ℕ) : ℝ) : ℂ)

def Wsc (D z : ℝ) (M : ℕ) : ℝ := Lcount D / (8 * M) * Vz (Pz z M)

def rho (A : ℕ) (D z : ℝ) : ℝ :=
  (Real.exp (-(Real.log D / (10 * Real.log z))) + Real.log D / z) * Real.log D ^ A

def bndG (A : ℕ) (D z : ℝ) (M : ℕ) (y : ℝ) : ℝ :=
  y * Real.log D ^ A + (Real.log (2 * M) * Real.log y) ^ 2 * Real.log D ^ A + y ^ 2 * rho A D z

def bndMo (A : ℕ) (D z : ℝ) (M : ℕ) (y0 : ℝ) : ℝ :=
  Real.log (2 * M * y0) ^ A / y0 + rho A D z

def TParams (D : ℝ) (M r a M1 : ℕ) : Prop :=
  Odd M ∧ Squarefree M ∧ r % 4 = 3 ∧ Nat.Coprime r M ∧
    (∀ p : ℕ, p.Prime → p ∣ M → jacobiSym (p : ℤ) r = 1) ∧
    M1 ∣ M ∧ ((2 ^ a * M : ℕ) : ℝ) ≤ D ^ ((1 : ℝ) / 20)

def WeightMoments : Prop :=
  ∃ (C : ℝ) (A : ℕ) (D0 : ℝ), 1 ≤ C ∧ ∀ D : ℝ, D0 ≤ D → ∀ z : ℝ, 2 ≤ z → ∀ (M r a M1 : ℕ),
    TParams D M r a M1 →
    ∀ (ψ : DirichletCharacter ℂ (2 ^ a * M1)) (χ : (d : ℕ) → DirichletCharacter ℂ (d * (2 ^ a * M1))),
      IsTwistFamily (DD D z M r) ψ χ →
      (∀ y : ℝ, 2 ≤ y → y ≤ D ^ ((1 : ℝ) / 70) →
        (∑ d ∈ DD D z M r, ‖Lc (χ d) * GT (chiT d ψ) (Lc (χ d)) (Ldc (χ d)) y‖ ^ 2)
          ≤ C * Wsc D z M * bndG A D z M y) ∧
      (∀ (y0 : ℝ) (K : ℕ), 2 ≤ y0 → y0 ^ K ≤ D ^ ((1 : ℝ) / 20) → Real.log y0 ^ 2 ≤ K →
        (∑ d ∈ DD D z M r, ‖Lc (χ d) * Mo (chiT d ψ) y0 K - 1‖ ^ 2)
            ≤ C * Wsc D z M * bndMo A D z M y0 ∧
        ∀ d ∈ DD D z M r, ‖Mo (chiT d ψ) y0 K‖ ≤ C * Real.log y0) ∧
      ∀ d ∈ DD D z M r, ‖Ldc (χ d)‖ ≤ C * Real.log D ^ 2

def PrimeShare (κ : ℝ) (PP : Finset ℕ) (D z : ℝ) (M r : ℕ) : Prop :=
  PP ⊆ DD D z M r ∧ (∀ d ∈ PP, d.Prime) ∧ κ * Wsc D z M ≤ (PP.card : ℝ)

def WeightPrimeCor : Prop :=
  ∃ (C : ℝ) (A : ℕ) (D0 : ℝ), 1 ≤ C ∧ ∀ D : ℝ, D0 ≤ D → ∀ z : ℝ, 2 ≤ z → ∀ (M r a M1 : ℕ),
    TParams D M r a M1 →
    ∀ (Ps : Finset (DirichletCharacter ℂ (2 ^ a * M1)))
      (χ : DirichletCharacter ℂ (2 ^ a * M1) → (d : ℕ) → DirichletCharacter ℂ (d * (2 ^ a * M1))),
      (∀ ψ ∈ Ps, IsTwistFamily (DD D z M r) ψ (χ ψ)) →
    ∀ (y0 : ℝ) (K : ℕ), 2 ≤ y0 → y0 ^ K ≤ D ^ ((1 : ℝ) / 20) → Real.log y0 ^ 2 ≤ K →
    ∀ (YY : Finset ℝ) (B : ℝ → ℝ), (∀ y ∈ YY, 2 ≤ y ∧ y ≤ D ^ ((1 : ℝ) / 70) ∧ 0 < B y) →
    ∀ (κ : ℝ) (PP : Finset ℕ), PrimeShare κ PP D z M r →
      (Ps.card : ℝ) * (4 * C * bndMo A D z M y0 + ∑ y ∈ YY, C * bndG A D z M y / B y ^ 2) < κ →
      ∃ d ∈ PP, ∀ ψ ∈ Ps,
        1 / (2 * C * Real.log y0) ≤ ‖Lc (χ ψ d)‖ ∧
        ‖Ldc (χ ψ d) / Lc (χ ψ d)‖ ≤ 2 * C ^ 2 * Real.log D ^ 2 * Real.log y0 ∧
        ∀ y ∈ YY, ‖GT (chiT d ψ) (Lc (χ ψ d)) (Ldc (χ ψ d)) y‖ ≤ 2 * C * Real.log y0 * B y

end Formalism.TwistFamilyExistence₂

end
-- END SOURCE Formalism.TwistFamilyExistence.Statement

-- BEGIN SOURCE Formalism.LandauZeroFreeBounds.SiegelWalfiszAP
section


noncomputable section

namespace Formalism.ZeroFreeDirichlet
open Complex Finset ArithmeticFunction

def psiChi {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, ((Λ n : ℝ) : ℂ) * χ (n : ZMod q)

def psiAP (q a : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n ≡ a [MOD q]), Λ n

def ExcZeros (c₁ : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (B : Finset ℝ) : Prop :=
  B.card ≤ 1 ∧
  (∀ β ∈ B, χ ≠ 1 ∧ InRegion c₁ q (β : ℂ) ∧ DirichletCharacter.LFunction χ (β : ℂ) = 0 ∧
    deriv (DirichletCharacter.LFunction χ) (β : ℂ) ≠ 0) ∧
  ∀ s : ℂ, InRegion c₁ q s → IsLZero χ s → ∃ β ∈ B, s = (β : ℂ)

def PsiChiBound : Prop :=
  ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ 1 / 20 → ∃ c C : ℝ, 0 < c ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (B : Finset ℝ) (x : ℝ), ExcZeros c₁ χ B → 2 ≤ x →
      (q : ℝ) ≤ Real.exp (c * Real.sqrt (Real.log x)) →
      ‖psiChi χ x - (if χ = 1 then (x : ℂ) else 0) + ∑ β ∈ B, (x : ℂ) ^ (β : ℂ) / (β : ℂ)‖ ≤
        C * x * Real.exp (-c * Real.sqrt (Real.log x))

def SiegelLower : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ^ 2 = 1 → χ ≠ 1 →
    c * (q : ℝ) ^ (-ε) ≤ ‖DirichletCharacter.LFunction χ 1‖

def SiegelWalfisz : Prop :=
  ∀ A : ℝ, 0 < A → ∃ c C : ℝ, 0 < c ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ), 2 ≤ x → (q : ℝ) ≤ Real.log x ^ A →
      ‖psiChi χ x - (if χ = 1 then (x : ℂ) else 0)‖ ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x))

def SiegelWalfiszAP : Prop :=
  ∀ A : ℝ, 0 < A → ∃ c C : ℝ, 0 < c ∧
    ∀ (q a : ℕ) (x : ℝ), 1 ≤ q → Nat.Coprime a q → 2 ≤ x → (q : ℝ) ≤ Real.log x ^ A →
      |psiAP q a x - x / (q.totient : ℝ)| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x))

def PrimeShareSW : Prop :=
  ∀ A : ℝ, 0 < A → ∃ κ₀ D₀ : ℝ, 0 < κ₀ ∧
    ∀ D z : ℝ, D₀ ≤ D → 2 ≤ z → z < D → ∀ M r : ℕ, Odd M → Nat.Coprime r (8 * M) →
      ((8 * M : ℕ) : ℝ) ≤ Real.log D ^ A →
      Formalism.TwistFamilyExistence₂.PrimeShare (κ₀ * Real.log z / Real.log D) ((Formalism.WT.DD D z M r).filter Nat.Prime) D z M r

end Formalism.ZeroFreeDirichlet

end
-- END SOURCE Formalism.LandauZeroFreeBounds.SiegelWalfiszAP

-- BEGIN SOURCE Formalism.ZeroFreeRegion.Statement
section


noncomputable section

namespace Formalism.ZF
open Complex

def ZeroFreeRegion : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, s ≠ 1 → 1 - c / Real.log (|s.im| + 2) ≤ s.re → riemannZeta s ≠ 0

def LogDerivRegion : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ s : ℂ, s ≠ 1 → 1 - c / Real.log (|s.im| + 2) ≤ s.re →
    ‖deriv riemannZeta s / riemannZeta s + 1 / (s - 1)‖ ≤ C * Real.log (|s.im| + 2) ^ 2

def GzPNT : Prop :=
  ∃ c K : ℝ, 0 < c ∧ ∀ y : ℝ, 2 ≤ y →
    |Formalism.Gz y| ≤ K * y * Real.exp (-c * Real.sqrt (Real.log y))

end Formalism.ZF

end
-- END SOURCE Formalism.ZeroFreeRegion.Statement

-- BEGIN SOURCE Formalism.LandauZeroFreeBounds.NoZeroComplexOf
section


noncomputable section

namespace Formalism.ZeroFreeDirichlet
open Complex

def negLD {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  -(deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s)

def LandauLocal2 : Prop :=
  ∀ (f : ℂ → ℂ) (z₀ : ℂ) (r M : ℝ), 0 < r → 1 ≤ M →
    DifferentiableOn ℂ f (Metric.closedBall z₀ r) → f z₀ ≠ 0 →
    (∀ z ∈ Metric.closedBall z₀ r, ‖f z‖ ≤ M * ‖f z₀‖) →
    ∃ (Z : Finset ℂ) (m : ℂ → ℕ),
      (∀ ρ : ℂ, ρ ∈ Z ↔ (ρ ∈ Metric.closedBall z₀ (r / 3) ∧ f ρ = 0)) ∧
      (∀ ρ ∈ Z, 1 ≤ m ρ) ∧
      (∀ ρ ∈ Z, deriv f ρ = 0 → 2 ≤ m ρ) ∧
      ((∑ ρ ∈ Z, m ρ : ℕ) : ℝ) ≤ Real.log M / Real.log 2 ∧
      ∀ z ∈ Metric.closedBall z₀ (r / 6), f z ≠ 0 →
        ‖deriv f z / f z - ∑ ρ ∈ Z, (m ρ : ℂ) / (z - ρ)‖ ≤ 72 * Real.log M / r

def LGrowth : Prop :=
  ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ s : ℂ, 1 / 2 ≤ s.re →
    ‖DirichletCharacter.LFunction χ s‖ ≤ C * q * (1 + ‖s‖)

def LInvBound : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), 1 < s.re →
    ‖DirichletCharacter.LFunction χ s‖⁻¹ ≤ s.re / (s.re - 1)

def LLogDerivRight : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), 1 < s.re →
    ‖negLD χ s‖ ≤ 1 / (s.re - 1) + C

def Positivity : Prop :=
  ∀ (q : ℕ) [NeZero q] (σ : ℝ), 1 < σ →
    (∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
      0 ≤ 3 * (negLD (1 : DirichletCharacter ℂ q) (σ : ℂ)).re + 4 * (negLD χ ((σ : ℂ) + t * I)).re
        + (negLD (χ ^ 2) ((σ : ℂ) + 2 * t * I)).re) ∧
    (∀ χ : DirichletCharacter ℂ q, χ ^ 2 = 1 →
      0 ≤ (negLD (1 : DirichletCharacter ℂ q) (σ : ℂ)).re + (negLD χ (σ : ℂ)).re) ∧
    (∀ χ₁ χ₂ : DirichletCharacter ℂ q, χ₁ ^ 2 = 1 → χ₂ ^ 2 = 1 →
      0 ≤ (negLD (1 : DirichletCharacter ℂ q) (σ : ℂ)).re + (negLD χ₁ (σ : ℂ)).re
        + (negLD χ₂ (σ : ℂ)).re + (negLD (χ₁ * χ₂) (σ : ℂ)).re)

def TrivLogDeriv : Prop :=
  ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (σ t : ℝ), 1 < σ → σ ≤ 2 →
    (negLD (1 : DirichletCharacter ℂ q) ((σ : ℂ) + t * I)).re ≤
      (1 / ((σ : ℂ) - 1 + t * I)).re + C * Real.log ((q : ℝ) * (|t| + 2))

def TrivZeros : Prop :=
  ∀ (q : ℕ) [NeZero q] (s : ℂ), 0 < s.re → s ≠ 1 →
    DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s = 0 → riemannZeta s = 0

def RealConj : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ^ 2 = 1 → χ ≠ 1 → ∀ s : ℂ,
    DirichletCharacter.LFunction χ (starRingEnd ℂ s) = starRingEnd ℂ (DirichletCharacter.LFunction χ s)

def LocalZeros : Prop :=
  ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ t : ℝ,
    ∃ (Z : Finset ℂ) (m : ℂ → ℕ),
      (∀ ρ : ℂ, ρ ∈ Z ↔
        (ρ ∈ Metric.closedBall ((11 / 10 : ℂ) + t * I) (1 / 5) ∧ DirichletCharacter.LFunction χ ρ = 0)) ∧
      (∀ ρ ∈ Z, 1 ≤ m ρ) ∧
      (∀ ρ ∈ Z, deriv (DirichletCharacter.LFunction χ) ρ = 0 → 2 ≤ m ρ) ∧
      ∀ σ : ℝ, 1 < σ → σ ≤ 6 / 5 →
        (negLD χ ((σ : ℂ) + t * I)).re ≤
          C * Real.log ((q : ℝ) * (|t| + 2)) - ∑ ρ ∈ Z, (m ρ : ℝ) * (1 / ((σ : ℂ) + t * I - ρ)).re

def NoZeroComplex : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    χ ^ 2 ≠ 1 → InRegion c q s → DirichletCharacter.LFunction χ s ≠ 0

def RealLargeT : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    χ ^ 2 = 1 → χ ≠ 1 → δ / Real.log ((q : ℝ) * (|s.im| + 2)) ≤ |s.im| → InRegion c q s →
      DirichletCharacter.LFunction χ s ≠ 0

def RealSmallT : Prop :=
  ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ^ 2 = 1 → χ ≠ 1 →
    ∀ s s' : ℂ, |s.im| < δ / Real.log ((q : ℝ) * (|s.im| + 2)) →
      |s'.im| < δ / Real.log ((q : ℝ) * (|s'.im| + 2)) →
      InRegion c q s → InRegion c q s' →
      DirichletCharacter.LFunction χ s = 0 → DirichletCharacter.LFunction χ s' = 0 →
      s.im = 0 ∧ deriv (DirichletCharacter.LFunction χ) s ≠ 0 ∧ s' = s

def TwoReal : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ₁ χ₂ : DirichletCharacter ℂ q), χ₁ ^ 2 = 1 → χ₂ ^ 2 = 1 →
    χ₁ ≠ 1 → χ₂ ≠ 1 → χ₁ ≠ χ₂ → ∀ β₁ β₂ : ℝ, InRegion c q (β₁ : ℂ) → InRegion c q (β₂ : ℂ) →
      DirichletCharacter.LFunction χ₁ (β₁ : ℂ) ≠ 0 ∨ DirichletCharacter.LFunction χ₂ (β₂ : ℂ) ≠ 0

def LocalZerosOf : Prop := LandauLocal2 → LGrowth → LInvBound → LocalZeros

def NoZeroComplexOf : Prop := LocalZeros → LLogDerivRight → Positivity → NoZeroComplex

def RealLargeTOf : Prop := LocalZeros → LLogDerivRight → Positivity → TrivLogDeriv → RealLargeT

def RealSmallTOf : Prop := LocalZeros → LLogDerivRight → Positivity → RealConj → RealSmallT

def TwoRealOf : Prop := LocalZeros → LLogDerivRight → Positivity → TwoReal

def ZFRDirichletOf : Prop :=
  Formalism.ZF.ZeroFreeRegion → TrivZeros → NoZeroComplex → RealLargeT → RealSmallT → TwoReal → ZFRDirichlet

end Formalism.ZeroFreeDirichlet

end
-- END SOURCE Formalism.LandauZeroFreeBounds.NoZeroComplexOf

-- BEGIN SOURCE Formalism.ZeroFreeRegion.SmallHeightLogDeriv
section


noncomputable section

namespace Formalism.ZF
open Complex Filter Topology

def rectInt (g : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : ℂ :=
  (∫ x in x0..x1, g (x + y0 * I)) - (∫ x in x0..x1, g (x + y1 * I)) +
    I * (∫ y in y0..y1, g (x1 + y * I)) - I * (∫ y in y0..y1, g (x0 + y * I))

def LogDerivBound : Prop :=
  ∀ (f : ℂ → ℂ) (z₀ : ℂ) (R M : ℝ), 0 < R → 1 ≤ M →
    DifferentiableOn ℂ f (Metric.closedBall z₀ R) → (∀ z ∈ Metric.closedBall z₀ R, f z ≠ 0) →
    (∀ z ∈ Metric.closedBall z₀ R, ‖f z‖ ≤ M * ‖f z₀‖) →
    ∀ z ∈ Metric.closedBall z₀ (R / 2), ‖deriv f z / f z‖ ≤ 24 * Real.log M / R

def ThreeFourOne : Prop :=
  ∀ σ t : ℝ, 1 < σ →
    0 ≤ 3 * (-(deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ))).re
      + 4 * (-(deriv riemannZeta ((σ : ℂ) + t * I) / riemannZeta ((σ : ℂ) + t * I))).re
      + (-(deriv riemannZeta ((σ : ℂ) + 2 * t * I) / riemannZeta ((σ : ℂ) + 2 * t * I))).re

def LogDerivRight : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 < s.re →
    ‖deriv riemannZeta s / riemannZeta s‖ ≤ 1 / (s.re - 1) + C

def ZetaGrowth : Prop :=
  ∀ s : ℂ, 0 < s.re → s ≠ 1 → ‖riemannZeta s‖ ≤ 1 + 1 / ‖s - 1‖ + ‖s‖ * (1 + 1 / s.re)

def ZetaInvBound : Prop :=
  ∀ s : ℂ, 1 < s.re → ‖riemannZeta s‖⁻¹ ≤ s.re / (s.re - 1)

def SmallHeight : Prop :=
  ∀ T : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, |s.im| ≤ T → 1 - c ≤ s.re → s ≠ 1 → riemannZeta s ≠ 0

def SmallHeightLogDeriv : Prop :=
  ∀ T : ℝ, ∃ c C : ℝ, 0 < c ∧ ∀ s : ℂ, s ≠ 1 → |s.im| ≤ T → 1 - c ≤ s.re → s.re ≤ 3 →
    ‖deriv riemannZeta s / riemannZeta s + 1 / (s - 1)‖ ≤ C

def ZeroFactor : Prop :=
  ∀ (f : ℂ → ℂ) (z₀ : ℂ) (r R₁ : ℝ), 0 < R₁ → R₁ < r →
    DifferentiableOn ℂ f (Metric.closedBall z₀ r) → f z₀ ≠ 0 →
    ∃ (Z : Finset ℂ) (m : ℂ → ℕ) (h : ℂ → ℂ),
      (∀ ρ : ℂ, ρ ∈ Z ↔ (ρ ∈ Metric.closedBall z₀ R₁ ∧ f ρ = 0)) ∧
      (∀ ρ ∈ Z, 1 ≤ m ρ) ∧
      DifferentiableOn ℂ h (Metric.closedBall z₀ r) ∧
      (∀ z ∈ Metric.closedBall z₀ R₁, h z ≠ 0) ∧
      ∀ z ∈ Metric.closedBall z₀ r, f z = (∏ ρ ∈ Z, (z - ρ) ^ m ρ) * h z

def LandauLocal : Prop :=
  ∀ (f : ℂ → ℂ) (z₀ : ℂ) (r M : ℝ), 0 < r → 1 ≤ M →
    DifferentiableOn ℂ f (Metric.closedBall z₀ r) → f z₀ ≠ 0 →
    (∀ z ∈ Metric.closedBall z₀ r, ‖f z‖ ≤ M * ‖f z₀‖) →
    ∃ (Z : Finset ℂ) (m : ℂ → ℕ),
      (∀ ρ : ℂ, ρ ∈ Z ↔ (ρ ∈ Metric.closedBall z₀ (r / 3) ∧ f ρ = 0)) ∧
      (∀ ρ ∈ Z, 1 ≤ m ρ) ∧
      ((∑ ρ ∈ Z, m ρ : ℕ) : ℝ) ≤ Real.log M / Real.log 2 ∧
      ∀ z ∈ Metric.closedBall z₀ (r / 6), f z ≠ 0 →
        ‖deriv f z / f z - ∑ ρ ∈ Z, (m ρ : ℂ) / (z - ρ)‖ ≤ 72 * Real.log M / r

def Fy (y : ℝ) (w : ℂ) : ℂ :=
  -(deriv riemannZeta w / riemannZeta w) * (y : ℂ) ^ w / (w * (w - 1))

def Perron : Prop :=
  ∀ y : ℝ, 1 ≤ y → ∀ σ₀ : ℝ, 1 < σ₀ →
    MeasureTheory.Integrable (fun t : ℝ => Fy y ((σ₀ : ℂ) + t * I)) ∧
    ((Formalism.Sz y : ℝ) : ℂ) = (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, Fy y ((σ₀ : ℂ) + t * I)

def RectDoublePole : Prop :=
  ∀ (g G : ℂ → ℂ) (a b p : ℂ) (x0 x1 y0 y1 : ℝ),
    x0 < p.re → p.re < x1 → y0 < p.im → p.im < y1 →
    (∃ U : Set ℂ, IsOpen U ∧ (Set.uIcc x0 x1 ×ℂ Set.uIcc y0 y1) ⊆ U ∧ DifferentiableOn ℂ G U) →
    (∀ w : ℂ, w ≠ p → g w = G w + a / (w - p) ^ 2 + b / (w - p)) →
    rectInt g x0 x1 y0 y1 = 2 * Real.pi * I * b

def LaurentAtOne : Prop :=
  ∀ y : ℝ, 0 < y → ∃ A : ℂ → ℂ, DifferentiableAt ℂ A 1 ∧
    ∀ᶠ w in 𝓝[≠] (1 : ℂ), Fy y w = A w + (y : ℂ) / (w - 1) ^ 2 +
      ((y : ℂ) * Real.log y - (1 + Real.eulerMascheroniConstant) * y) / (w - 1)

def RectShift : Prop :=
  ∀ y : ℝ, 0 < y → ∀ σ₁ σ₀ T : ℝ, 0 < σ₁ → σ₁ < 1 → 1 < σ₀ → 0 < T →
    (∀ w : ℂ, σ₁ ≤ w.re → w.re ≤ σ₀ → |w.im| ≤ T → w ≠ 1 → riemannZeta w ≠ 0) →
    rectInt (Fy y) σ₁ σ₀ (-T) T =
      2 * Real.pi * I * ((y : ℂ) * Real.log y - (1 + Real.eulerMascheroniConstant) * y)

def LandauLocalOf : Prop := ZeroFactor → LogDerivBound → LandauLocal

def ZeroFreeOf : Prop :=
  ThreeFourOne → LogDerivRight → ZetaGrowth → ZetaInvBound → SmallHeight → LandauLocal →
    ZeroFreeRegion

def LogDerivRegionOf : Prop :=
  ZeroFreeRegion → LogDerivRight → ZetaGrowth → ZetaInvBound → SmallHeightLogDeriv →
    LandauLocal → LogDerivRegion

def RectShiftOf : Prop := RectDoublePole → LaurentAtOne → RectShift

def GzPNTOf : Prop :=
  ZeroFreeRegion → LogDerivRegion → LogDerivRight → Perron → RectShift → GzPNT

end Formalism.ZF

end
-- END SOURCE Formalism.ZeroFreeRegion.SmallHeightLogDeriv

-- BEGIN SOURCE Formalism.LandauZeroFreeBounds.LogDerivRegionChiOf
section


noncomputable section

namespace Formalism.ZeroFreeDirichlet
open Complex Finset ArithmeticFunction

def Schi {q : ℕ} (χ : DirichletCharacter ℂ q) (y : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊y⌋₊, ((Λ n : ℝ) : ℂ) * χ (n : ZMod q) * ((y / n - 1 : ℝ) : ℂ)

def Fchi {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (y : ℝ) (w : ℂ) : ℂ :=
  negLD χ w * (y : ℂ) ^ w / (w * (w - 1))

def PerronChi : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (y : ℝ), 1 ≤ y → ∀ σ₀ : ℝ, 1 < σ₀ →
    MeasureTheory.Integrable (fun t : ℝ => Fchi χ y ((σ₀ : ℂ) + t * I)) ∧
    Schi χ y = (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, Fchi χ y ((σ₀ : ℂ) + t * I)

def LogDerivRegionChi : Prop :=
  ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ 1 / 20 → ∃ C : ℝ,
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (B : Finset ℝ), χ ≠ 1 → ExcZeros c₁ χ B →
      ∀ s : ℂ, InRegion (c₁ / 2) q s → (∀ β ∈ B, s ≠ (β : ℂ)) →
        ‖negLD χ s + ∑ β ∈ B, 1 / (s - (β : ℂ))‖ ≤ C * Real.log ((q : ℝ) * (|s.im| + 2)) ^ 2

def RectShiftChi : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ y : ℝ, 0 < y →
    ∀ (σ₁ σ₀ T : ℝ) (B : Finset ℝ), 0 < σ₁ → σ₁ < 1 → 1 < σ₀ → 0 < T →
      (∀ β ∈ B, σ₁ < β ∧ β < σ₀ ∧ deriv (DirichletCharacter.LFunction χ) (β : ℂ) ≠ 0) →
      (∀ w : ℂ, σ₁ ≤ w.re → w.re ≤ σ₀ → |w.im| ≤ T → DirichletCharacter.LFunction χ w = 0 →
        ∃ β ∈ B, w = (β : ℂ)) →
      (∀ β ∈ B, DirichletCharacter.LFunction χ (β : ℂ) = 0) →
      Formalism.ZF.rectInt (Fchi χ y) σ₁ σ₀ (-T) T =
        2 * Real.pi * I * (negLD χ 1 * y - ∑ β ∈ B, (y : ℂ) ^ (β : ℂ) / ((β : ℂ) * ((β : ℂ) - 1)))

def SmoothChi : Prop :=
  ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ 1 / 20 → ∃ c C : ℝ, 0 < c ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (B : Finset ℝ) (y : ℝ), χ ≠ 1 → ExcZeros c₁ χ B →
      2 ≤ y → (q : ℝ) ≤ Real.exp (c * Real.sqrt (Real.log y)) →
      ‖Schi χ y - negLD χ 1 * y + ∑ β ∈ B, (y : ℂ) ^ (β : ℂ) / ((β : ℂ) * ((β : ℂ) - 1))‖ ≤
        C * y * Real.exp (-c * Real.sqrt (Real.log y))

def LDerivNearOne : Prop :=
  ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ σ : ℝ,
    1 - 1 / Real.log (3 * q) ≤ σ → σ ≤ 1 →
      ‖deriv (DirichletCharacter.LFunction χ) (σ : ℂ)‖ ≤ C * Real.log (3 * q) ^ 2

def ExcBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (β : ℝ),
    χ ^ 2 = 1 → χ ≠ 1 → DirichletCharacter.LFunction χ (β : ℂ) = 0 → β ≤ 1 - c * (q : ℝ) ^ (-ε)

def MertensUpper : Prop :=
  ∀ z : ℝ, 2 ≤ z → ∏ p ∈ (range (⌊z⌋₊ + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ)) ≤ 1 / Real.log z

def LandauLocal3 : Prop :=
  ∀ (f : ℂ → ℂ) (z₀ : ℂ) (r M : ℝ), 0 < r → 1 ≤ M →
    DifferentiableOn ℂ f (Metric.closedBall z₀ r) → f z₀ ≠ 0 →
    (∀ z ∈ Metric.closedBall z₀ r, ‖f z‖ ≤ M * ‖f z₀‖) →
    ∃ (Z : Finset ℂ) (m : ℂ → ℕ),
      (∀ ρ : ℂ, ρ ∈ Z ↔ (ρ ∈ Metric.closedBall z₀ (r / 3) ∧ f ρ = 0)) ∧
      (∀ ρ ∈ Z, 1 ≤ m ρ) ∧
      (∀ ρ ∈ Z, deriv f ρ = 0 → 2 ≤ m ρ) ∧
      (∀ ρ ∈ Z, deriv f ρ ≠ 0 → m ρ = 1) ∧
      ((∑ ρ ∈ Z, m ρ : ℕ) : ℝ) ≤ Real.log M / Real.log 2 ∧
      ∀ z ∈ Metric.closedBall z₀ (r / 6), f z ≠ 0 →
        ‖deriv f z / f z - ∑ ρ ∈ Z, (m ρ : ℂ) / (z - ρ)‖ ≤ 72 * Real.log M / r

def LogDerivRegionChiOf : Prop :=
  LandauLocal3 → LGrowth → LInvBound → LLogDerivRight → LogDerivRegionChi

def SmoothChiOf : Prop :=
  PerronChi → RectShiftChi → LogDerivRegionChi → LLogDerivRight → SmoothChi

def PsiChiBoundOf : Prop := SmoothChi → Formalism.ZF.GzPNT → PsiChiBound

def ExcBoundOf : Prop := SiegelLower → LDerivNearOne → ExcBound

def SiegelWalfiszOf : Prop := PsiChiBound → ZFRDirichlet → ExcBound → SiegelWalfisz

def SiegelWalfiszAPOf : Prop := SiegelWalfisz → SiegelWalfiszAP

def PrimeShareSWOf : Prop := SiegelWalfiszAP → MertensUpper → PrimeShareSW

end Formalism.ZeroFreeDirichlet

end
-- END SOURCE Formalism.LandauZeroFreeBounds.LogDerivRegionChiOf

-- BEGIN SOURCE Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.LandauLocalOf
section


noncomputable section

namespace Formalism.ZF
open Complex Filter Topology Metric

private theorem hasDerivAt_sub_pow_of_sub_ne_zero (a z : ℂ) (n : ℕ) (h : z - a ≠ 0) :
    HasDerivAt (fun w => (w - a) ^ n) ((z - a) ^ n * ((n : ℂ) / (z - a))) z := by
  have h1 : HasDerivAt (fun w : ℂ => w - a) 1 z := by
    simpa using (hasDerivAt_id z).sub_const a
  have h2 : HasDerivAt (fun w : ℂ => (w - a) ^ n) ((n : ℂ) * (z - a) ^ (n - 1) * 1) z :=
    (hasDerivAt_pow n (z - a)).comp z h1
  refine h2.congr_deriv ?_
  rcases n with _ | k
  · simp
  · rw [pow_succ, Nat.add_sub_cancel]
    have hinv : (z - a) * (z - a)⁻¹ = 1 := mul_inv_cancel₀ h
    linear_combination (-((z - a) ^ k * ((k + 1 : ℕ) : ℂ))) * hinv

private theorem hasDerivAt_prod_sub_pow (Z : Finset ℂ) (m : ℂ → ℕ) (z : ℂ)
    (hz : ∀ ρ ∈ Z, z - ρ ≠ 0) :
    HasDerivAt (fun w => ∏ ρ ∈ Z, (w - ρ) ^ m ρ)
      ((∏ ρ ∈ Z, (z - ρ) ^ m ρ) * ∑ ρ ∈ Z, (m ρ : ℂ) / (z - ρ)) z := by
  classical
  revert hz
  induction Z using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.prod_empty, Finset.sum_empty, mul_zero]
    exact hasDerivAt_const z (1 : ℂ)
  | insert =>
    rename_i a s ha ih
    intro hz
    have hs : ∀ ρ ∈ s, z - ρ ≠ 0 := fun ρ hρ => hz ρ (Finset.mem_insert_of_mem hρ)
    have hza : z - a ≠ 0 := hz a (Finset.mem_insert_self a s)
    have hd := (hasDerivAt_sub_pow_of_sub_ne_zero a z (m a) hza).mul (ih hs)
    beta_reduce at hd
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    refine hd.congr_deriv ?_
    ring

lemma landauLocal_logDeriv_prod (Z : Finset ℂ) (m : ℂ → ℕ) (z : ℂ)
    (hz : ∀ ρ ∈ Z, z - ρ ≠ 0) :
    logDeriv (fun w => ∏ ρ ∈ Z, (w - ρ) ^ m ρ) z = ∑ ρ ∈ Z, (m ρ : ℂ) / (z - ρ) := by
  rw [logDeriv_apply, (hasDerivAt_prod_sub_pow Z m z hz).deriv]
  have hP : (∏ ρ ∈ Z, (z - ρ) ^ m ρ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hz ρ hρ)
  exact (div_eq_iff hP).mpr (mul_comm _ _)

private theorem pow_le_pow_left_of_nonneg_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact mul_le_mul ih hab ha (le_trans (pow_nonneg ha k) ih)

private theorem norm_prod_sub_pow (Z : Finset ℂ) (m : ℂ → ℕ) (w : ℂ) :
    ‖∏ ρ ∈ Z, (w - ρ) ^ m ρ‖ = ∏ ρ ∈ Z, ‖w - ρ‖ ^ m ρ := by
  simp only [norm_prod, norm_pow]

private theorem div_add_div_sub_eq_div (P S H D : ℂ) (hP : P ≠ 0) (hH : H ≠ 0) :
    (P * S * H + P * D) / (P * H) - S = D / H := by
  rw [sub_eq_iff_eq_add, div_eq_iff (mul_ne_zero hP hH)]
  have hHH : H⁻¹ * H = 1 := inv_mul_cancel₀ hH
  linear_combination (-(P * D)) * hHH

theorem localZeroExpansionOfFactorization : LandauLocalOf := by
  unfold LandauLocalOf LandauLocal
  intro hfac hlog f z₀ r M hr hM hf hf0 hbound
  classical
  have hr3 : 0 < r / 3 := by positivity
  obtain ⟨Z, m, h, hZ, hm, hh, hh0, hfeq⟩ := hfac f z₀ r (r / 3) hr3 (by linarith) hf hf0
  have hZball : ∀ ρ ∈ Z, ‖ρ - z₀‖ ≤ r / 3 := fun ρ hρ => by
    have := ((hZ ρ).1 hρ).1
    rwa [Metric.mem_closedBall, dist_eq_norm] at this
  have hZzero : ∀ ρ ∈ Z, f ρ = 0 := fun ρ hρ => ((hZ ρ).1 hρ).2
  have hz₀mem : z₀ ∈ Metric.closedBall z₀ r := Metric.mem_closedBall_self hr.le
  have hfz₀ := hfeq z₀ hz₀mem
  have hhz₀ : h z₀ ≠ 0 := by
    intro h0; apply hf0; rw [hfz₀, h0, mul_zero]
  have hPz₀le : ‖∏ ρ ∈ Z, (z₀ - ρ) ^ m ρ‖ ≤ (r / 3) ^ (∑ ρ ∈ Z, m ρ) := by
    rw [norm_prod_sub_pow, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun ρ _ => pow_nonneg (norm_nonneg _) _) ?_
    intro ρ hρ
    have h1 : ‖z₀ - ρ‖ ≤ r / 3 := by rw [norm_sub_rev]; exact hZball ρ hρ
    exact pow_le_pow_left_of_nonneg_le (norm_nonneg _) h1 _
  have hPw : ∀ w : ℂ, ‖w - z₀‖ = r →
      (2 * r / 3) ^ (∑ ρ ∈ Z, m ρ) ≤ ‖∏ ρ ∈ Z, (w - ρ) ^ m ρ‖ := by
    intro w hw
    rw [norm_prod_sub_pow, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun ρ _ => pow_nonneg (by linarith) _) ?_
    intro ρ hρ
    have h2 := hZball ρ hρ
    have h3 : ‖w - z₀‖ ≤ ‖w - ρ‖ + ‖ρ - z₀‖ := by
      have := norm_add_le (w - ρ) (ρ - z₀)
      rwa [sub_add_sub_cancel] at this
    have h1 : 2 * r / 3 ≤ ‖w - ρ‖ := by linarith
    exact pow_le_pow_left_of_nonneg_le (by linarith) h1 _
  have key_sphere : ∀ w : ℂ, ‖w - z₀‖ = r →
      (2 : ℝ) ^ (∑ ρ ∈ Z, m ρ) * ‖h w‖ ≤ M * ‖h z₀‖ := by
    intro w hw
    have hwmem : w ∈ Metric.closedBall z₀ r :=
      Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hw.le)
    have e1 := hbound w hwmem
    rw [hfeq w hwmem, hfz₀, norm_mul, norm_mul] at e1
    have e2 := hPw w hw
    have hq : 0 < (r / 3) ^ (∑ ρ ∈ Z, m ρ) := by positivity
    have e3 : (2 * r / 3) ^ (∑ ρ ∈ Z, m ρ) = (2 : ℝ) ^ (∑ ρ ∈ Z, m ρ) * (r / 3) ^ (∑ ρ ∈ Z, m ρ) := by
      rw [mul_div_assoc, mul_pow]
    have e4 : (r / 3) ^ (∑ ρ ∈ Z, m ρ) * ((2 : ℝ) ^ (∑ ρ ∈ Z, m ρ) * ‖h w‖)
        ≤ (r / 3) ^ (∑ ρ ∈ Z, m ρ) * (M * ‖h z₀‖) := by
      calc (r / 3) ^ (∑ ρ ∈ Z, m ρ) * ((2 : ℝ) ^ (∑ ρ ∈ Z, m ρ) * ‖h w‖)
          = (2 * r / 3) ^ (∑ ρ ∈ Z, m ρ) * ‖h w‖ := by rw [e3]; ring
        _ ≤ ‖∏ ρ ∈ Z, (w - ρ) ^ m ρ‖ * ‖h w‖ := mul_le_mul_of_nonneg_right e2 (norm_nonneg _)
        _ ≤ M * (‖∏ ρ ∈ Z, (z₀ - ρ) ^ m ρ‖ * ‖h z₀‖) := e1
        _ ≤ M * ((r / 3) ^ (∑ ρ ∈ Z, m ρ) * ‖h z₀‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            exact mul_le_mul_of_nonneg_right hPz₀le (norm_nonneg _)
        _ = (r / 3) ^ (∑ ρ ∈ Z, m ρ) * (M * ‖h z₀‖) := by ring
    exact le_of_mul_le_mul_left e4 hq
  have hdc : DiffContOnCl ℂ h (Metric.ball z₀ r) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball z₀ hr.ne']
    exact hh
  have hmax : ∀ z ∈ Metric.closedBall z₀ r,
      ‖h z‖ ≤ M * ‖h z₀‖ / (2 : ℝ) ^ (∑ ρ ∈ Z, m ρ) := by
    intro z hz
    have hz' : z ∈ closure (Metric.ball z₀ r) := by rwa [closure_ball z₀ hr.ne']
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc ?_ hz'
    intro w hw
    rw [frontier_ball z₀ hr.ne', mem_sphere_iff_norm] at hw
    rw [le_div_iff₀ (by positivity), mul_comm (‖h w‖)]
    exact key_sphere w hw
  have h2N : (2 : ℝ) ^ (∑ ρ ∈ Z, m ρ) ≤ M := by
    have := hmax z₀ hz₀mem
    have hpos : 0 < ‖h z₀‖ := norm_pos_iff.mpr hhz₀
    rw [le_div_iff₀ (by positivity), mul_comm M] at this
    exact le_of_mul_le_mul_left this hpos
  have hsum : ((∑ ρ ∈ Z, m ρ : ℕ) : ℝ) ≤ Real.log M / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos one_lt_two), ← Real.log_pow]
    exact Real.log_le_log (by positivity) h2N
  have h2N1 : (1 : ℝ) ≤ (2 : ℝ) ^ (∑ ρ ∈ Z, m ρ) := by
    simpa using pow_le_pow_left_of_nonneg_le (a := 1) (b := 2) zero_le_one one_le_two (∑ ρ ∈ Z, m ρ)
  have hhb : ∀ z ∈ Metric.closedBall z₀ (r / 3), ‖h z‖ ≤ M * ‖h z₀‖ := by
    intro z hz
    have hz' : z ∈ Metric.closedBall z₀ r := Metric.closedBall_subset_closedBall (by linarith) hz
    have h1 := hmax z hz'
    have h2 : M * ‖h z₀‖ / (2 : ℝ) ^ (∑ ρ ∈ Z, m ρ) ≤ M * ‖h z₀‖ :=
      div_le_self (mul_nonneg (by linarith) (norm_nonneg _)) h2N1
    linarith
  have hlogb := hlog h z₀ (r / 3) M hr3 hM
    (hh.mono (Metric.closedBall_subset_closedBall (by linarith))) hh0 hhb
  refine ⟨Z, m, hZ, hm, hsum, ?_⟩
  intro z hz hfz
  have hzr : z ∈ Metric.ball z₀ r := by
    rw [Metric.mem_closedBall] at hz; rw [Metric.mem_ball]; linarith
  have hnhds : Metric.closedBall z₀ r ∈ 𝓝 z :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hzr) Metric.ball_subset_closedBall
  have hev : f =ᶠ[𝓝 z] fun w => (∏ ρ ∈ Z, (w - ρ) ^ m ρ) * h w :=
    Filter.mem_of_superset hnhds (fun w hw => hfeq w hw)
  have hfeqz := hfeq z (Metric.ball_subset_closedBall hzr)
  have hPz : (∏ ρ ∈ Z, (z - ρ) ^ m ρ) ≠ 0 := by
    intro h0; apply hfz; rw [hfeqz, h0, zero_mul]
  have hhz : h z ≠ 0 := by
    intro h0; apply hfz; rw [hfeqz, h0, mul_zero]
  have hzρ : ∀ ρ ∈ Z, z - ρ ≠ 0 := by
    intro ρ hρ h0; apply hfz; rw [sub_eq_zero.mp h0]; exact hZzero ρ hρ
  have hPd := hasDerivAt_prod_sub_pow Z m z hzρ
  have hhd : HasDerivAt h (deriv h z) z := (hh.differentiableAt hnhds).hasDerivAt
  have hd := (hPd.mul hhd).congr_of_eventuallyEq hev
  have hsplit : deriv f z / f z - ∑ ρ ∈ Z, (m ρ : ℂ) / (z - ρ) = deriv h z / h z := by
    rw [hd.deriv, hfeqz]
    exact div_add_div_sub_eq_div _ _ _ _ hPz hhz
  rw [hsplit]
  have hz6 : z ∈ Metric.closedBall z₀ (r / 3 / 2) := by
    rw [Metric.mem_closedBall] at hz ⊢; linarith
  calc ‖deriv h z / h z‖ ≤ 24 * Real.log M / (r / 3) := hlogb z hz6
    _ = 72 * Real.log M / r := by rw [div_div_eq_mul_div]; ring

end Formalism.ZF

end
-- END SOURCE Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.LandauLocalOf

-- BEGIN SOURCE Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.ZeroFactor
section


noncomputable section

namespace Formalism.ZF
open Complex Set Filter Topology

private theorem closedBall_mem_nhds_of_mem_closedBall_lt {z₀ z : ℂ} {r R₁ : ℝ} (hR : R₁ < r)
    (hz : z ∈ Metric.closedBall z₀ R₁) : Metric.closedBall z₀ r ∈ 𝓝 z :=
  Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball hR hz))
    Metric.ball_subset_closedBall

private theorem natCast_analyticOrderNatAt_of_ne_top {f : ℂ → ℂ} {z : ℂ}
    (h : analyticOrderAt f z ≠ ⊤) : ((analyticOrderNatAt f z : ℕ) : ℕ∞) = analyticOrderAt f z :=
  ENat.natCast_toNat h

theorem exists_factorization_of_sum_order (z₀ : ℂ) (r R₁ : ℝ) (hR : R₁ < r) :
    ∀ N : ℕ, ∀ (f : ℂ → ℂ) (Z : Finset ℂ), DifferentiableOn ℂ f (Metric.closedBall z₀ r) →
      (∀ ρ ∈ Z, ρ ∈ Metric.closedBall z₀ R₁) →
      (∀ z ∈ Metric.closedBall z₀ R₁, f z = 0 → z ∈ Z) →
      (∀ ρ ∈ Z, analyticOrderAt f ρ ≠ ⊤) →
      ∑ ρ ∈ Z, analyticOrderNatAt f ρ = N →
      ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (Metric.closedBall z₀ r) ∧
        (∀ z ∈ Metric.closedBall z₀ R₁, h z ≠ 0) ∧
        ∀ z ∈ Metric.closedBall z₀ r, f z = (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) * h z := by
  classical
  intro N
  induction N with
  | zero =>
    intro f Z hf hZ hzero htop hsum
    have h0 : ∀ ρ ∈ Z, analyticOrderNatAt f ρ = 0 := Finset.sum_eq_zero_iff.mp hsum
    refine ⟨f, hf, ?_, ?_⟩
    · intro z hz hfz
      have hzZ := hzero z hz hfz
      have han : AnalyticAt ℂ f z := hf.analyticAt (closedBall_mem_nhds_of_mem_closedBall_lt hR hz)
      have hord : analyticOrderAt f z = 0 := by
        rw [← natCast_analyticOrderNatAt_of_ne_top (htop z hzZ)]
        simp [h0 z hzZ]
      exact (han.analyticOrderAt_eq_zero.mp hord) hfz
    · intro z _
      rw [Finset.prod_eq_one (fun ρ hρ => by rw [h0 ρ hρ, pow_zero]), one_mul]
  | succ n ih =>
    intro f Z hf hZ hzero htop hsum
    obtain ⟨ρ₀, hρ₀Z, hρ₀⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; exact Nat.succ_ne_zero n)
    have hρ₀B := hZ ρ₀ hρ₀Z
    have hanρ₀ : AnalyticAt ℂ f ρ₀ := hf.analyticAt (closedBall_mem_nhds_of_mem_closedBall_lt hR hρ₀B)
    have hfρ₀ : f ρ₀ = 0 := by
      by_contra hne
      apply hρ₀
      have h0 : analyticOrderAt f ρ₀ = 0 := hanρ₀.analyticOrderAt_eq_zero.mpr hne
      simp [analyticOrderNatAt, h0]
    obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = dslope f ρ₀ := ⟨_, rfl⟩
    have hfg : ∀ z, f z = (z - ρ₀) * g z := by
      intro z
      have h := sub_smul_dslope f ρ₀ z
      rw [hfρ₀, sub_zero, smul_eq_mul, ← hg] at h
      exact h.symm
    have hgd : DifferentiableOn ℂ g (Metric.closedBall z₀ r) := by
      rw [hg]
      exact (Complex.differentiableOn_dslope (closedBall_mem_nhds_of_mem_closedBall_lt hR hρ₀B)).mpr hf
    have hfeq : f = (fun z : ℂ => z - ρ₀) * g := funext fun z => hfg z
    have key : ∀ ρ ∈ Z,
        analyticOrderAt f ρ = (if ρ = ρ₀ then 1 else 0) + analyticOrderAt g ρ := by
      intro ρ hρ
      have hB := hZ ρ hρ
      have hga : AnalyticAt ℂ g ρ := hgd.analyticAt (closedBall_mem_nhds_of_mem_closedBall_lt hR hB)
      have hla : AnalyticAt ℂ (fun z : ℂ => z - ρ₀) ρ := analyticAt_id.sub analyticAt_const
      rw [hfeq, analyticOrderAt_mul hla hga]
      congr 1
      split_ifs with hρρ₀
      · rw [hρρ₀]
        have hl : AnalyticAt ℂ (fun z : ℂ => z - ρ₀) ρ₀ := analyticAt_id.sub analyticAt_const
        have h1 := (hl.analyticOrderAt_eq_natCast (n := 1)).mpr
          ⟨fun _ => 1, analyticAt_const, one_ne_zero, Filter.Eventually.of_forall fun z => by simp⟩
        simpa using h1
      · exact hla.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hρρ₀)
    have keyN : ∀ ρ ∈ Z,
        analyticOrderNatAt f ρ = (if ρ = ρ₀ then 1 else 0) + analyticOrderNatAt g ρ ∧
          analyticOrderAt g ρ ≠ ⊤ := by
      intro ρ hρ
      have hk := key ρ hρ
      have ht := htop ρ hρ
      have hgt : analyticOrderAt g ρ ≠ ⊤ := by
        intro h
        apply ht
        rw [hk, h]
        simp
      refine ⟨?_, hgt⟩
      have h1 : ((analyticOrderNatAt f ρ : ℕ) : ℕ∞) =
          (((if ρ = ρ₀ then 1 else 0) + analyticOrderNatAt g ρ : ℕ) : ℕ∞) := by
        rw [natCast_analyticOrderNatAt_of_ne_top ht, hk, Nat.cast_add,
          natCast_analyticOrderNatAt_of_ne_top hgt]
        split_ifs <;> simp
      exact_mod_cast h1
    have hsumg : ∑ ρ ∈ Z, analyticOrderNatAt g ρ = n := by
      have hs : ∑ ρ ∈ Z, analyticOrderNatAt f ρ =
          ∑ ρ ∈ Z, ((if ρ = ρ₀ then 1 else 0) + analyticOrderNatAt g ρ) :=
        Finset.sum_congr rfl fun ρ hρ => (keyN ρ hρ).1
      rw [hs, Finset.sum_add_distrib] at hsum
      simp only [Finset.sum_ite_eq', hρ₀Z, if_true] at hsum
      omega
    have hzg : ∀ z ∈ Metric.closedBall z₀ R₁, g z = 0 → z ∈ Z :=
      fun z hz h0 => hzero z hz (by rw [hfg z, h0, mul_zero])
    obtain ⟨h, hhd, hh0, hhf⟩ := ih g Z hgd hZ hzg (fun ρ hρ => (keyN ρ hρ).2) hsumg
    refine ⟨h, hhd, hh0, fun z hz => ?_⟩
    have hone : ∏ ρ ∈ Z, (z - ρ) ^ (if ρ = ρ₀ then 1 else 0) = z - ρ₀ := by
      rw [Finset.prod_eq_single ρ₀ (fun b _ hb => by simp [hb]) (fun h => absurd hρ₀Z h)]
      simp
    have hprod : ∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ =
        (z - ρ₀) * ∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt g ρ := by
      calc ∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ
          = ∏ ρ ∈ Z, ((z - ρ) ^ (if ρ = ρ₀ then 1 else 0) * (z - ρ) ^ analyticOrderNatAt g ρ) :=
            Finset.prod_congr rfl fun ρ hρ => by rw [(keyN ρ hρ).1, pow_add]
        _ = (z - ρ₀) * ∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt g ρ := by
            rw [Finset.prod_mul_distrib, hone]
    rw [hfg z, hhf z hz, hprod, mul_assoc]

theorem zeroFactorization : ZeroFactor := by
  intro f z₀ r R₁ hR₁ hR hf hf0
  have hr : 0 < r := hR₁.trans hR
  have hU : AnalyticOnNhd ℂ f (Metric.ball z₀ r) :=
    (hf.mono Metric.ball_subset_closedBall).analyticOnNhd Metric.isOpen_ball
  have hz₀ : z₀ ∈ Metric.ball z₀ r := Metric.mem_ball_self hr
  have hpre : IsPreconnected (Metric.ball z₀ r) := (convex_ball z₀ r).isPreconnected
  have hnotzero : ∀ x ∈ Metric.ball z₀ r, ¬ (∀ᶠ w in 𝓝 x, f w = 0) := by
    intro x hx hev
    have hEq := hU.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre hx hev
    exact hf0 (hEq hz₀)
  have hisol : ∀ x ∈ Metric.ball z₀ r, ∀ᶠ w in 𝓝[≠] x, f w ≠ 0 := fun x hx =>
    ((hU x hx).eventually_eq_zero_or_eventually_ne_zero).resolve_left (hnotzero x hx)
  have htop : ∀ x ∈ Metric.ball z₀ r, analyticOrderAt f x ≠ ⊤ := fun x hx h =>
    hnotzero x hx (analyticOrderAt_eq_top.mp h)
  have hSsub : Metric.closedBall z₀ R₁ ∩ f ⁻¹' {0} ⊆ Metric.ball z₀ r :=
    fun x hx => Metric.closedBall_subset_ball hR hx.1
  have hScpt : IsCompact (Metric.closedBall z₀ R₁ ∩ f ⁻¹' {0}) :=
    (isCompact_closedBall z₀ R₁).of_isClosed_subset
      ((hf.continuousOn.mono (Metric.closedBall_subset_closedBall hR.le)).preimage_isClosed_of_isClosed
        Metric.isClosed_closedBall isClosed_singleton)
      Set.inter_subset_left
  have hSdisc : DiscreteTopology (Metric.closedBall z₀ R₁ ∩ f ⁻¹' {0} : Set ℂ) := by
    rw [discreteTopology_subtype_iff]
    intro x hx
    refine Filter.inf_principal_eq_bot.mpr ?_
    filter_upwards [hisol x (hSsub hx)] with w hw hwS
    exact hw hwS.2
  have hfin : (Metric.closedBall z₀ R₁ ∩ f ⁻¹' {0}).Finite := by
    exact hScpt.finite ⟨hSdisc⟩
  have hmem : ∀ ρ : ℂ, ρ ∈ hfin.toFinset ↔ (ρ ∈ Metric.closedBall z₀ R₁ ∧ f ρ = 0) := by
    intro ρ
    rw [Set.Finite.mem_toFinset]
    rfl
  obtain ⟨h, hhd, hh0, hhf⟩ := exists_factorization_of_sum_order z₀ r R₁ hR _ f hfin.toFinset hf
    (fun ρ hρ => ((hmem ρ).mp hρ).1) (fun z hz hfz => (hmem z).mpr ⟨hz, hfz⟩)
    (fun ρ hρ => htop ρ (Metric.closedBall_subset_ball hR ((hmem ρ).mp hρ).1)) rfl
  refine ⟨hfin.toFinset, analyticOrderNatAt f, h, hmem, ?_, hhd, hh0, hhf⟩
  intro ρ hρ
  obtain ⟨hB, hfρ⟩ := (hmem ρ).mp hρ
  have hball : ρ ∈ Metric.ball z₀ r := Metric.closedBall_subset_ball hR hB
  have hne : analyticOrderAt f ρ ≠ 0 := fun h0 =>
    ((hU ρ hball).analyticOrderAt_eq_zero.mp h0) hfρ
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  apply hne
  rw [← natCast_analyticOrderNatAt_of_ne_top (htop ρ hball)]
  simp [h0]

end Formalism.ZF

end
-- END SOURCE Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.ZeroFactor

-- BEGIN SOURCE Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.LogDerivBound
section


noncomputable section

namespace Formalism.ZF
open Complex Metric

lemma zflb_exists_log {f : ℂ → ℂ} {z₀ : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (ball z₀ R)) (hne : ∀ z ∈ ball z₀ R, f z ≠ 0) :
    ∃ g : ℂ → ℂ, g z₀ = 0 ∧ (∀ z ∈ ball z₀ R, HasDerivAt g (deriv f z / f z) z) ∧
      ∀ z ∈ ball z₀ R, f z = f z₀ * Complex.exp (g z) := by
  have hopen : IsOpen (ball z₀ R) := isOpen_ball
  have hd : DifferentiableOn ℂ (fun z => deriv f z / f z) (ball z₀ R) :=
    (hf.deriv hopen).div hf hne
  obtain ⟨G, hG⟩ := hd.isExactOn_ball
  refine ⟨fun z => G z - G z₀, by simp, fun z hz => (hG z hz).sub_const _, ?_⟩
  have hk : ∀ z ∈ ball z₀ R, HasDerivAt (fun w => f w * Complex.exp (-(G w - G z₀))) 0 z := by
    intro z hz
    have hfz : HasDerivAt f (deriv f z) z := (hf.differentiableAt (hopen.mem_nhds hz)).hasDerivAt
    have hgz : HasDerivAt (fun w => -(G w - G z₀)) (-(deriv f z / f z)) z := ((hG z hz).sub_const _).neg
    have h : HasDerivAt (fun w => f w * Complex.exp (-(G w - G z₀)))
        (deriv f z * Complex.exp (-(G z - G z₀)) +
          f z * (Complex.exp (-(G z - G z₀)) * -(deriv f z / f z))) z :=
      hfz.mul hgz.cexp
    have h0 : deriv f z * Complex.exp (-(G z - G z₀)) +
        f z * (Complex.exp (-(G z - G z₀)) * -(deriv f z / f z)) = 0 := by
      have h1 := hne z hz
      field_simp
      all_goals ring
    exact h0 ▸ h
  intro z hz
  have hz₀ : z₀ ∈ ball z₀ R := mem_ball_self (pos_of_mem_ball hz)
  have hconst := hopen.is_const_of_deriv_eq_zero (convex_ball z₀ R).isPreconnected
    (fun w hw => (hk w hw).differentiableAt.differentiableWithinAt) (fun w hw => (hk w hw).deriv) hz hz₀
  simp only [sub_self, neg_zero, Complex.exp_zero, mul_one] at hconst
  rw [← hconst, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

theorem logDerivBoundOnBall : LogDerivBound := by
  intro f z₀ R M hR hM hf hne hbd z hz
  have hR0 : R ≠ 0 := hR.ne'
  have hfb : DifferentiableOn ℂ f (ball z₀ R) := hf.mono ball_subset_closedBall
  have hneb : ∀ w ∈ ball z₀ R, f w ≠ 0 := fun w hw => hne w (ball_subset_closedBall hw)
  obtain ⟨g, hg0, hgd, hgf⟩ := zflb_exists_log hfb hneb
  have hf0 : 0 < ‖f z₀‖ := norm_pos_iff.2 (hne z₀ (mem_closedBall_self hR.le))
  have hre : ∀ w ∈ ball z₀ R, (g w).re ≤ Real.log M := by
    intro w hw
    have h1 := hbd w (ball_subset_closedBall hw)
    rw [hgf w hw, norm_mul, Complex.norm_exp] at h1
    have h2 : Real.exp (g w).re ≤ M := by
      by_contra h
      have h3 := mul_lt_mul_of_pos_left (lt_of_not_ge h) hf0
      linarith
    calc (g w).re = Real.log (Real.exp (g w).re) := (Real.log_exp _).symm
      _ ≤ Real.log M := Real.log_le_log (Real.exp_pos _) h2
  have hzb : dist z z₀ ≤ R / 2 := hz
  have hshift : ∀ v ∈ ball (0 : ℂ) R, z₀ + v ∈ ball z₀ R := by
    intro v hv
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact mem_ball_zero_iff.1 hv
  have hmain : ∀ A : ℝ, Real.log M < A → ‖deriv f z / f z‖ ≤ 24 * A / R := by
    intro A hA
    have hA0 : 0 < A := lt_of_le_of_lt (Real.log_nonneg hM) hA
    have hhd : DifferentiableOn ℂ (fun v => g (z₀ + v)) (ball 0 R) := by
      intro v hv
      exact ((hgd _ (hshift v hv)).differentiableAt.comp v
        (differentiableAt_id.const_add z₀)).differentiableWithinAt
    have hhm : Set.MapsTo (fun v => g (z₀ + v)) (ball 0 R) {w | w.re ≤ A} := by
      intro v hv
      exact le_trans (hre _ (hshift v hv)) hA.le
    have hbc : ∀ w ∈ closedBall z₀ (3 * R / 4), ‖g w‖ ≤ 6 * A := by
      intro w hw
      obtain ⟨u, rfl⟩ : ∃ u, w = z₀ + u := ⟨w - z₀, by ring⟩
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left] at hw
      have huR : u ∈ ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff]
        linarith
      have hB : ‖g (z₀ + u)‖ ≤ 2 * A * ‖u‖ / (R - ‖u‖) :=
        Complex.borelCaratheodory_zero hA0 hhd hhm hR huR (by simpa using hg0)
      have hpos : 0 < R - ‖u‖ := by linarith
      calc ‖g (z₀ + u)‖ ≤ 2 * A * ‖u‖ / (R - ‖u‖) := hB
        _ ≤ 6 * A := by
          rw [div_le_iff₀ hpos]
          nlinarith [norm_nonneg u]
    have hR4 : 0 < R / 4 := by linarith
    have hsub : closedBall z (R / 4) ⊆ ball z₀ R := by
      intro w hw
      rw [mem_closedBall] at hw
      rw [mem_ball]
      calc dist w z₀ ≤ dist w z + dist z z₀ := dist_triangle _ _ _
        _ < R := by linarith
    have hdiff : DiffContOnCl ℂ g (ball z (R / 4)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball z hR4.ne']
      intro w hw
      exact (hgd w (hsub hw)).differentiableAt.differentiableWithinAt
    have hC : ∀ w ∈ sphere z (R / 4), ‖g w‖ ≤ 6 * A := by
      intro w hw
      apply hbc
      rw [mem_sphere] at hw
      rw [mem_closedBall]
      calc dist w z₀ ≤ dist w z + dist z z₀ := dist_triangle _ _ _
        _ ≤ 3 * R / 4 := by linarith
    have hzb' : z ∈ ball z₀ R := hsub (mem_closedBall_self hR4.le)
    have hder := norm_deriv_le_of_forall_mem_sphere_norm_le hR4 hdiff hC
    rw [(hgd z hzb').deriv] at hder
    calc ‖deriv f z / f z‖ ≤ 6 * A / (R / 4) := hder
      _ = 24 * A / R := by
        field_simp
        all_goals ring
  apply le_of_forall_pos_le_add
  intro ε hε
  have hεR : 0 < ε * R / 24 := by positivity
  have h := hmain (Real.log M + ε * R / 24) (by linarith)
  calc ‖deriv f z / f z‖ ≤ 24 * (Real.log M + ε * R / 24) / R := h
    _ = 24 * Real.log M / R + ε := by
      field_simp

end Formalism.ZF

end
-- END SOURCE Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.LogDerivBound

-- BEGIN SOURCE Formalism.LandauZeroFreeBounds.ExceptionalZeroBounds.ExistsLocalZeroExpansionOfBound
section


noncomputable section

namespace Formalism.ZeroFreeDirichlet
open Complex Filter Topology Metric

private theorem differentiable_prod_sub_pow (Z : Finset ℂ) (m : ℂ → ℕ) :
    Differentiable ℂ (fun w => ∏ ρ ∈ Z, (w - ρ) ^ m ρ) := by
  refine Finset.induction_on Z ?_ ?_
  · simp
  · intro a s ha ih
    simp only [Finset.prod_insert ha]
    exact ((differentiable_id.sub_const a).pow (m a)).mul ih

private theorem deriv_sub_mul_at_self {g : ℂ → ℂ} {ρ : ℂ} (hg : DifferentiableAt ℂ g ρ) :
    deriv (fun z => (z - ρ) * g z) ρ = g ρ := by
  have h : HasDerivAt (fun z => (z - ρ) * g z) (1 * g ρ + (ρ - ρ) * deriv g ρ) ρ :=
    ((hasDerivAt_id ρ).sub_const ρ).mul hg.hasDerivAt
  rw [h.deriv]
  ring

private theorem deriv_eq_zero_iff_mult_of_local_factor {f k : ℂ → ℂ} {ρ : ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hk : DifferentiableAt ℂ k ρ) (hk0 : k ρ ≠ 0)
    (hf : f =ᶠ[𝓝 ρ] fun w => (w - ρ) ^ n * k w) :
    (deriv f ρ = 0 → 2 ≤ n) ∧ (deriv f ρ ≠ 0 → n = 1) := by
  rw [hf.deriv_eq]
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hfun : (fun w => (w - ρ) ^ (j + 1) * k w) = fun w => (w - ρ) * ((w - ρ) ^ j * k w) := by
    funext w
    ring
  have hg : DifferentiableAt ℂ (fun w => (w - ρ) ^ j * k w) ρ := by
    fun_prop
  rw [hfun, deriv_sub_mul_at_self hg]
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    simp only [pow_zero, one_mul]
    exact ⟨fun h => absurd h hk0, fun _ => by simp⟩
  · have h0 : (ρ - ρ) ^ j = 0 := by
      rw [sub_self]
      exact zero_pow hj.ne'
    rw [h0, zero_mul]
    exact ⟨fun _ => by omega, fun h => absurd rfl h⟩

theorem exists_localZeroExpansion_of_bound (f : ℂ → ℂ) (z₀ : ℂ) (r M : ℝ) (hr : 0 < r) (hM : 1 ≤ M)
    (hf : DifferentiableOn ℂ f (Metric.closedBall z₀ r)) (hfz₀ : f z₀ ≠ 0)
    (hbound : ∀ z ∈ Metric.closedBall z₀ r, ‖f z‖ ≤ M * ‖f z₀‖) :
    ∃ (Z : Finset ℂ) (m : ℂ → ℕ),
      (∀ ρ : ℂ, ρ ∈ Z ↔ (ρ ∈ Metric.closedBall z₀ (r / 3) ∧ f ρ = 0)) ∧
      (∀ ρ ∈ Z, 1 ≤ m ρ) ∧
      (∀ ρ ∈ Z, deriv f ρ = 0 → 2 ≤ m ρ) ∧
      (∀ ρ ∈ Z, deriv f ρ ≠ 0 → m ρ = 1) ∧
      ((∑ ρ ∈ Z, m ρ : ℕ) : ℝ) ≤ Real.log M / Real.log 2 ∧
      ∀ z ∈ Metric.closedBall z₀ (r / 6), f z ≠ 0 →
        ‖deriv f z / f z - ∑ ρ ∈ Z, (m ρ : ℂ) / (z - ρ)‖ ≤ 72 * Real.log M / r := by
  have hr3 : 0 < r / 3 := by linarith
  obtain ⟨Z, m, h, hZ, hm, hhd, hh0, hfac⟩ :=
    Formalism.ZF.zeroFactorization f z₀ r (r / 3) hr3 (by linarith) hf hfz₀
  have hsub : ∀ z ∈ closedBall z₀ (r / 3), z ∈ ball z₀ r := fun z hz => by
    rw [mem_closedBall] at hz
    rw [mem_ball]
    linarith
  have hloc : ∀ z ∈ ball z₀ r, f =ᶠ[𝓝 z] fun w => (∏ ρ ∈ Z, (w - ρ) ^ m ρ) * h w := by
    intro z hz
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hfac w (ball_subset_closedBall hw)
  have hhdiff : ∀ z ∈ ball z₀ r, DifferentiableAt ℂ h z := fun z hz =>
    hhd.differentiableAt (Filter.mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
  have hZ0 : ∀ ρ ∈ Z, f ρ = 0 := fun ρ hρ => ((hZ ρ).1 hρ).2
  have hZb : ∀ ρ ∈ Z, ρ ∈ closedBall z₀ (r / 3) := fun ρ hρ => ((hZ ρ).1 hρ).1
  have horder : ∀ ρ ∈ Z, (deriv f ρ = 0 → 2 ≤ m ρ) ∧ (deriv f ρ ≠ 0 → m ρ = 1) := by
    intro ρ hρ
    have hρb := hsub ρ (hZb ρ hρ)
    refine deriv_eq_zero_iff_mult_of_local_factor (k := fun w => (∏ ρ' ∈ Z.erase ρ, (w - ρ') ^ m ρ') * h w)
      (hm ρ hρ) ((differentiable_prod_sub_pow (Z.erase ρ) m ρ).mul (hhdiff ρ hρb)) ?_ ?_
    · exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun ρ' hρ' =>
        pow_ne_zero _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hρ').symm)) (hh0 ρ (hZb ρ hρ))
    · filter_upwards [hloc ρ hρb] with w hw
      rw [hw, ← mul_assoc, Finset.mul_prod_erase Z (fun ρ' => (w - ρ') ^ m ρ') hρ]
  have hlow : ∀ w ∈ sphere z₀ r,
      2 ^ (∑ ρ ∈ Z, m ρ) * (r / 3) ^ (∑ ρ ∈ Z, m ρ) ≤ ‖∏ ρ ∈ Z, (w - ρ) ^ m ρ‖ := by
    intro w hw
    rw [← mul_pow, norm_prod, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun ρ _ => pow_nonneg (by linarith) _) fun ρ hρ => ?_
    rw [norm_pow]
    have h1 := hZb ρ hρ
    rw [mem_closedBall] at h1
    rw [mem_sphere] at hw
    have h2 : 2 * (r / 3) ≤ ‖w - ρ‖ := by
      rw [← dist_eq_norm]
      linarith [dist_triangle w ρ z₀]
    exact pow_le_pow_left₀ (by linarith) h2 _
  have hup : ‖∏ ρ ∈ Z, (z₀ - ρ) ^ m ρ‖ ≤ (r / 3) ^ (∑ ρ ∈ Z, m ρ) := by
    rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun ρ _ => norm_nonneg _) fun ρ hρ => ?_
    rw [norm_pow]
    have h1 := hZb ρ hρ
    rw [mem_closedBall, dist_eq_norm] at h1
    have h2 : ‖z₀ - ρ‖ ≤ r / 3 := by
      rw [norm_sub_rev]
      exact h1
    exact pow_le_pow_left₀ (norm_nonneg _) h2 _
  have hcl : closure (ball z₀ r) = closedBall z₀ r := by
    exact closure_ball z₀ hr.ne'
  have hfr : frontier (ball z₀ r) = sphere z₀ r := by
    exact frontier_ball z₀ hr.ne'
  have h2pos : (0 : ℝ) < 2 ^ (∑ ρ ∈ Z, m ρ) := by positivity
  have hmax : ∀ z ∈ closedBall z₀ r, ‖h z‖ * 2 ^ (∑ ρ ∈ Z, m ρ) ≤ M * ‖h z₀‖ := by
    have hd : DiffContOnCl ℂ h (ball z₀ r) := DifferentiableOn.diffContOnCl (by rw [hcl]; exact hhd)
    intro z hz
    have hc : ‖h z‖ ≤ M * ‖h z₀‖ / 2 ^ (∑ ρ ∈ Z, m ρ) := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd ?_ (by rw [hcl]; exact hz)
      intro w hw
      rw [hfr] at hw
      have hwc : w ∈ closedBall z₀ r := sphere_subset_closedBall hw
      have b1 := hbound w hwc
      rw [hfac w hwc, hfac z₀ (mem_closedBall_self hr.le), norm_mul, norm_mul] at b1
      have l1 := hlow w hw
      have hA : (0 : ℝ) < (r / 3) ^ (∑ ρ ∈ Z, m ρ) := pow_pos hr3 _
      have key : (r / 3) ^ (∑ ρ ∈ Z, m ρ) * (‖h w‖ * 2 ^ (∑ ρ ∈ Z, m ρ)) ≤
          (r / 3) ^ (∑ ρ ∈ Z, m ρ) * (M * ‖h z₀‖) := by
        calc (r / 3) ^ (∑ ρ ∈ Z, m ρ) * (‖h w‖ * 2 ^ (∑ ρ ∈ Z, m ρ))
            = (2 ^ (∑ ρ ∈ Z, m ρ) * (r / 3) ^ (∑ ρ ∈ Z, m ρ)) * ‖h w‖ := by ring
          _ ≤ ‖∏ ρ ∈ Z, (w - ρ) ^ m ρ‖ * ‖h w‖ := mul_le_mul_of_nonneg_right l1 (norm_nonneg _)
          _ ≤ M * (‖∏ ρ ∈ Z, (z₀ - ρ) ^ m ρ‖ * ‖h z₀‖) := b1
          _ ≤ M * ((r / 3) ^ (∑ ρ ∈ Z, m ρ) * ‖h z₀‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hup (norm_nonneg _)) (by linarith)
          _ = (r / 3) ^ (∑ ρ ∈ Z, m ρ) * (M * ‖h z₀‖) := by ring
      have key2 := le_of_mul_le_mul_left key hA
      exact (le_div_iff₀ h2pos).mpr key2
    exact (le_div_iff₀ h2pos).mp hc
  have hh0z₀ : h z₀ ≠ 0 := hh0 z₀ (mem_closedBall_self hr3.le)
  have h2M : (2 : ℝ) ^ (∑ ρ ∈ Z, m ρ) ≤ M := by
    have h1 := hmax z₀ (mem_closedBall_self hr.le)
    have hpos : 0 < ‖h z₀‖ := norm_pos_iff.mpr hh0z₀
    exact le_of_mul_le_mul_left (by linarith) hpos
  have hsum : ((∑ ρ ∈ Z, m ρ : ℕ) : ℝ) ≤ Real.log M / Real.log 2 := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : ((∑ ρ ∈ Z, m ρ : ℕ) : ℝ) * Real.log 2 ≤ Real.log M := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h2M
    exact (le_div_iff₀ hl2).mpr h1
  have hone : (1 : ℝ) ≤ 2 ^ (∑ ρ ∈ Z, m ρ) := by
    exact one_le_pow₀ (by norm_num)
  have hbB : ∀ z ∈ closedBall z₀ (r / 3), ‖h z‖ ≤ M * ‖h z₀‖ := by
    intro z hz
    have hzr : z ∈ closedBall z₀ r := closedBall_subset_closedBall (by linarith) hz
    exact (le_mul_of_one_le_right (norm_nonneg _) hone).trans (hmax z hzr)
  have hB := Formalism.ZF.logDerivBoundOnBall h z₀ (r / 3) M hr3 hM
    (hhd.mono (closedBall_subset_closedBall (by linarith))) hh0 hbB
  refine ⟨Z, m, hZ, hm, fun ρ hρ => (horder ρ hρ).1, fun ρ hρ => (horder ρ hρ).2, hsum, ?_⟩
  intro z hz hfz
  have hz3 : z ∈ closedBall z₀ (r / 3 / 2) := by
    rw [mem_closedBall] at hz ⊢
    linarith
  have hzr : z ∈ closedBall z₀ r := closedBall_subset_closedBall (by linarith) hz
  have hzb : z ∈ ball z₀ r := by
    rw [mem_closedBall] at hz
    rw [mem_ball]
    linarith
  have hzρ : ∀ ρ ∈ Z, z - ρ ≠ 0 := fun ρ hρ he =>
    hfz (by rw [sub_eq_zero.mp he]; exact hZ0 ρ hρ)
  have e1 := hfac z hzr
  have hPz : (∏ ρ ∈ Z, (z - ρ) ^ m ρ) ≠ 0 := fun h0 => hfz (by rw [e1, h0, zero_mul])
  have hhz : h z ≠ 0 := fun h0 => hfz (by rw [e1, h0, mul_zero])
  have hl : logDeriv (fun w => (∏ ρ ∈ Z, (w - ρ) ^ m ρ) * h w) z =
      logDeriv (fun w => ∏ ρ ∈ Z, (w - ρ) ^ m ρ) z + logDeriv h z := by
    exact logDeriv_mul z hPz hhz (differentiable_prod_sub_pow Z m z) (hhdiff z hzb)
  rw [Formalism.ZF.landauLocal_logDeriv_prod Z m z hzρ, logDeriv_apply, logDeriv_apply] at hl
  have hsplit : deriv f z / f z - ∑ ρ ∈ Z, (m ρ : ℂ) / (z - ρ) = deriv h z / h z := by
    rw [(hloc z hzb).deriv_eq, e1, hl]
    ring
  rw [hsplit]
  calc ‖deriv h z / h z‖ ≤ 24 * Real.log M / (r / 3) := hB z hz3
    _ = 72 * Real.log M / r := by
      rw [div_div_eq_mul_div]
      ring

end Formalism.ZeroFreeDirichlet

end
-- END SOURCE Formalism.LandauZeroFreeBounds.ExceptionalZeroBounds.ExistsLocalZeroExpansionOfBound

-- BEGIN SOURCE Formalism.LandauZeroFreeBounds.ExceptionalZeroBounds.LandauLocal3
section

noncomputable section

namespace Formalism.ZeroFreeDirichlet

theorem landau_local3 : LandauLocal3 :=
  fun f z₀ r M hr hM hf hfz₀ hbound => exists_localZeroExpansion_of_bound f z₀ r M hr hM hf hfz₀ hbound

end Formalism.ZeroFreeDirichlet

end
-- END SOURCE Formalism.LandauZeroFreeBounds.ExceptionalZeroBounds.LandauLocal3

-- BEGIN SOURCE Formalism.LFunctionBounds.LFunctionBoundsProofs.LFunctionEqGOfOneLt
section


noncomputable section

namespace Formalism.FX
open Complex Filter Topology

namespace LFunctionPartialSum

private lemma pos_of_mem_uIcc_self_add_one {x t : ℝ} (hx : 0 < x) (ht : t ∈ Set.uIcc x (x + 1)) : 0 < t := by
  rw [Set.uIcc_of_le (by linarith)] at ht
  exact lt_of_lt_of_le hx ht.1

lemma cpow_sub_eq_integral {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : s ≠ 0) :
    (x : ℂ) ^ (-s) - ((x + 1 : ℝ) : ℂ) ^ (-s) = s * ∫ t in x..(x + 1), (t : ℂ) ^ (-s - 1) := by
  have hderiv : ∀ t ∈ Set.uIcc x (x + 1),
      HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s)) (-s * (t : ℂ) ^ (-s - 1)) t := fun t ht =>
    (Complex.hasStrictDerivAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr (pos_of_mem_uIcc_self_add_one hx ht))).hasDerivAt.comp_ofReal
  have hint : IntervalIntegrable (fun t : ℝ => -s * (t : ℂ) ^ (-s - 1)) MeasureTheory.volume x (x + 1) := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have hc : ContinuousAt (fun z : ℂ => z ^ (-s - 1)) (t : ℂ) :=
      (Complex.hasStrictDerivAt_cpow_const (c := -s - 1)
        (Complex.ofReal_mem_slitPlane.mpr (pos_of_mem_uIcc_self_add_one hx ht))).hasDerivAt.continuousAt
    exact (continuousAt_const.mul (hc.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul] at h
  have e : s * ∫ t in x..(x + 1), (t : ℂ) ^ (-s - 1) =
      -(-s * ∫ t in x..(x + 1), (t : ℂ) ^ (-s - 1)) := by ring
  rw [e, h]
  ring

lemma norm_integral_le {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ‖∫ t in x..(x + 1), (t : ℂ) ^ (-s - 1)‖ ≤ ∫ t in x..(x + 1), t ^ (-s.re - 1) := by
  apply intervalIntegral.norm_integral_le_of_norm_le (by linarith)
  · refine Filter.Eventually.of_forall fun t ht => ?_
    have ht0 : 0 < t := lt_trans hx ht.1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    apply le_of_eq
    simp
  · exact (continuousOn_id.rpow_const fun t ht => Or.inl (pos_of_mem_uIcc_self_add_one hx ht).ne').intervalIntegrable

lemma integral_rpow_eq {x : ℝ} (hx : 0 < x) {σ : ℝ} (hσ : 0 < σ) :
    ∫ t in x..(x + 1), t ^ (-σ - 1) = (x ^ (-σ) - (x + 1) ^ (-σ)) / σ := by
  rw [integral_rpow (Or.inr ⟨by linarith, fun h0 => lt_irrefl 0 (pos_of_mem_uIcc_self_add_one hx h0)⟩)]
  have e : -σ - 1 + 1 = -σ := by ring
  rw [e, div_neg, ← neg_div, neg_sub]

lemma integral_rpow_le {x : ℝ} (hx : 0 < x) {σ : ℝ} (hσ : 0 < σ) :
    ∫ t in x..(x + 1), t ^ (-σ - 1) ≤ x ^ (-σ - 1) := by
  have h1 : ∫ t in x..(x + 1), t ^ (-σ - 1) ≤ ∫ t in x..(x + 1), x ^ (-σ - 1) := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact (continuousOn_id.rpow_const fun t ht => Or.inl (pos_of_mem_uIcc_self_add_one hx ht).ne').intervalIntegrable
    · exact intervalIntegrable_const
    · intro t ht
      exact Real.rpow_le_rpow_of_nonpos hx ht.1 (by linarith)
  simpa using h1

lemma norm_cpow_sub_le {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    ‖(x : ℂ) ^ (-s) - ((x + 1 : ℝ) : ℂ) ^ (-s)‖ ≤
      ‖s‖ / s.re * (x ^ (-s.re) - (x + 1) ^ (-s.re)) := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  rw [cpow_sub_eq_integral hx hs0, norm_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_integral_le hx s) (norm_nonneg _)) (le_of_eq ?_)
  rw [integral_rpow_eq hx hs]
  ring

lemma norm_cpow_sub_le' {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    ‖(x : ℂ) ^ (-s) - ((x + 1 : ℝ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * x ^ (-s.re - 1) := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  rw [cpow_sub_eq_integral hx hs0, norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_integral_le hx s).trans (integral_rpow_le hx hs)) (norm_nonneg _)

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def Ap (n : ℕ) : ℂ := ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q)

def dterm (s : ℂ) (n : ℕ) : ℂ := Ap χ n * ((n : ℂ) ^ (-s) - ((n : ℂ) + 1) ^ (-s))

def G (s : ℂ) : ℂ := ∑' n, dterm χ s n

lemma Ap_zero : Ap χ 0 = 0 := by
  simp [Ap]

lemma Ap_succ (n : ℕ) : Ap χ (n + 1) = Ap χ n + χ ((n + 1 : ℕ) : ZMod q) := by
  simp only [Ap]
  rw [Finset.sum_Icc_succ_top (by omega)]

lemma dterm_zero (s : ℂ) : dterm χ s 0 = 0 := by
  simp [dterm, Ap_zero]

lemma natCast_add_one_eq (n : ℕ) : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by
  push_cast
  ring

lemma norm_dterm_le {B : ℝ} (hB : ∀ M, ‖Ap χ M‖ ≤ B) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ‖dterm χ s n‖ ≤ B * (‖s‖ * (n : ℝ) ^ (-s.re - 1)) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [dterm_zero, norm_zero]
    exact mul_nonneg hB0 (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · have hx : (0 : ℝ) < n := by exact_mod_cast hn
    have key := norm_cpow_sub_le' hx hs
    rw [← natCast_add_one_eq, Complex.ofReal_natCast] at key
    show ‖Ap χ n * ((n : ℂ) ^ (-s) - ((n : ℂ) + 1) ^ (-s))‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hB n) key (norm_nonneg _) hB0

lemma norm_dterm_le' {B : ℝ} (hB : ∀ M, ‖Ap χ M‖ ≤ B) {s : ℂ} (hs : 0 < s.re) {n : ℕ}
    (hn : 1 ≤ n) :
    ‖dterm χ s n‖ ≤ B * (‖s‖ / s.re * ((n : ℝ) ^ (-s.re) - ((n : ℝ) + 1) ^ (-s.re))) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  have key := norm_cpow_sub_le hx hs
  rw [← natCast_add_one_eq, Complex.ofReal_natCast] at key
  show ‖Ap χ n * ((n : ℂ) ^ (-s) - ((n : ℂ) + 1) ^ (-s))‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (hB n) key (norm_nonneg _) hB0

lemma summable_norm_dterm {B : ℝ} (hB : ∀ M, ‖Ap χ M‖ ≤ B) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n => ‖dterm χ s n‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (norm_dterm_le χ hB hs) ?_
  exact ((Real.summable_nat_rpow.mpr (by linarith)).mul_left ‖s‖).mul_left B

lemma summable_dterm {B : ℝ} (hB : ∀ M, ‖Ap χ M‖ ≤ B) {s : ℂ} (hs : 0 < s.re) :
    Summable (dterm χ s) := (summable_norm_dterm χ hB hs).of_norm

lemma partial_identity (s : ℂ) (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), dterm χ s n + Ap χ M * ((M : ℂ) + 1) ^ (-s) =
      ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q) * (n : ℂ) ^ (-s) := by
  induction M with
  | zero => simp [dterm_zero, Ap_zero]
  | succ M ih =>
    rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ← ih]
    simp only [dterm]
    rw [Ap_succ]
    push_cast
    ring

lemma G_differentiableOn {B : ℝ} (hB : ∀ M, ‖Ap χ M‖ ≤ B) :
    DifferentiableOn ℂ (G χ) {s : ℂ | 0 < s.re} := by
  intro s0 hs0
  have hs0' : 0 < s0.re := hs0
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hUo : IsOpen ({s : ℂ | s0.re / 2 < s.re} ∩ Metric.ball 0 (‖s0‖ + 1)) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hs0U : s0 ∈ {s : ℂ | s0.re / 2 < s.re} ∩ Metric.ball 0 (‖s0‖ + 1) := by
    refine ⟨?_, ?_⟩
    · show s0.re / 2 < s0.re
      linarith
    · simp
  have hdiff : DifferentiableOn ℂ (fun w => ∑' n, dterm χ w n)
      ({s : ℂ | s0.re / 2 < s.re} ∩ Metric.ball 0 (‖s0‖ + 1)) := by
    apply Complex.differentiableOn_tsum_of_summable_norm (F := fun n w => dterm χ w n)
      (u := fun n : ℕ => B * ((‖s0‖ + 1) * (n : ℝ) ^ (-(s0.re / 2) - 1)))
    · exact ((Real.summable_nat_rpow.mpr (by linarith)).mul_left _).mul_left _
    · intro n w hw
      have h1 : s0.re / 2 < w.re := hw.1
      have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at h1; linarith
      apply DifferentiableAt.differentiableWithinAt
      show DifferentiableAt ℂ (fun w => Ap χ n * ((n : ℂ) ^ (-w) - ((n : ℂ) + 1) ^ (-w))) w
      apply DifferentiableAt.const_mul
      apply DifferentiableAt.sub
      · exact (differentiableAt_id.neg).const_cpow (Or.inr (neg_ne_zero.mpr hw0))
      · exact (differentiableAt_id.neg).const_cpow (Or.inr (neg_ne_zero.mpr hw0))
    · exact hUo
    · intro n w hw
      have h1 : s0.re / 2 < w.re := hw.1
      have h2 : ‖w‖ < ‖s0‖ + 1 := by simpa using hw.2
      have hwre : 0 < w.re := by linarith
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · show ‖dterm χ w 0‖ ≤ B * ((‖s0‖ + 1) * ((0 : ℕ) : ℝ) ^ (-(s0.re / 2) - 1))
        rw [dterm_zero, norm_zero]
        exact mul_nonneg hB0 (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      · show ‖dterm χ w n‖ ≤ B * ((‖s0‖ + 1) * (n : ℝ) ^ (-(s0.re / 2) - 1))
        refine (norm_dterm_le χ hB hwre n).trans ?_
        apply mul_le_mul_of_nonneg_left _ hB0
        apply mul_le_mul h2.le _ (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by linarith)
  exact (hdiff.differentiableAt (hUo.mem_nhds hs0U)).differentiableWithinAt

lemma sum_Icc_eq_sum_range (f : ℕ → ℂ) (hf : f 0 = 0) (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, f n = ∑ n ∈ Finset.range (M + 1), f n := by
  induction M with
  | zero => simp [hf]
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    exact (Finset.sum_range_succ f (M + 1)).symm

lemma partial_tendsto_G {B : ℝ} (hB : ∀ M, ‖Ap χ M‖ ≤ B) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun M : ℕ => ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q) * (n : ℂ) ^ (-s)) atTop
      (𝓝 (G χ s)) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have h1 : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range (M + 1), dterm χ s n) atTop (𝓝 (G χ s)) :=
    ((summable_dterm χ hB hs).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun M : ℕ => Ap χ M * ((M : ℂ) + 1) ^ (-s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hg : Tendsto (fun M : ℕ => ((M : ℝ) + 1) ^ (-s.re)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hs).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have hg' := hg.const_mul B
    rw [mul_zero] at hg'
    refine squeeze_zero (fun M => norm_nonneg _) (fun M => ?_) hg'
    show ‖Ap χ M * ((M : ℂ) + 1) ^ (-s)‖ ≤ B * ((M : ℝ) + 1) ^ (-s.re)
    have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    rw [norm_mul, natCast_add_one_eq, Complex.norm_cpow_eq_rpow_re_of_pos hM, Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (hB M) (Real.rpow_nonneg hM.le _)
  have h3 := h1.add h2
  rw [add_zero] at h3
  exact h3.congr (partial_identity χ s)

lemma LFunction_eq_G_of_one_lt {B : ℝ} (hB : ∀ M, ‖Ap χ M‖ ≤ B) {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction χ s = G χ s := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hsum := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have h1 := (hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have h2 := partial_tendsto_G χ hB (by linarith : 0 < s.re)
  refine tendsto_nhds_unique (h1.congr fun M => ?_) h2
  show ∑ n ∈ Finset.range (M + 1), LSeries.term _ s n = _
  rw [← sum_Icc_eq_sum_range _ (LSeries.term_zero _ _) M]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : n ≠ 0 := by
    rw [Finset.mem_Icc] at hn
    omega
  rw [LSeries.term_of_ne_zero hn0, Complex.cpow_neg, div_eq_mul_inv]

lemma LFunction_eq_G (hχ : χ ≠ 1) {B : ℝ} (hB : ∀ M, ‖Ap χ M‖ ≤ B) {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s = G χ s := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) {s : ℂ | 0 < s.re} :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hU
  have hG : AnalyticOnNhd ℂ (G χ) {s : ℂ | 0 < s.re} := (G_differentiableOn χ hB).analyticOnNhd hU
  have h2 : (2 : ℂ) ∈ {s : ℂ | 0 < s.re} := by
    show (0 : ℝ) < (2 : ℂ).re
    norm_num
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2 : ℂ)] G χ := by
    have ho : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2' : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by
      show (1 : ℝ) < (2 : ℂ).re
      norm_num
    filter_upwards [ho.mem_nhds h2'] with z hz
    exact LFunction_eq_G_of_one_lt χ hB hz
  exact hL.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected h2 hev hs

end LFunctionPartialSum

end Formalism.FX

end
-- END SOURCE Formalism.LFunctionBounds.LFunctionBoundsProofs.LFunctionEqGOfOneLt

-- BEGIN SOURCE Formalism.LFunctionBounds.LFunctionBoundsProofs.LPartialSum
section


noncomputable section

namespace Formalism.FX
open Complex Filter Topology

open LFunctionPartialSum in

lemma LFunctionPartialSum.norm_tail_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {B : ℝ}
    (hB : ∀ M, ‖Ap χ M‖ ≤ B) {s : ℂ} (hs : 0 < s.re) (N : ℕ) :
    ‖∑' i, dterm χ s (i + (N + 1))‖ ≤ B * (‖s‖ / s.re) * ((N : ℝ) + 1) ^ (-s.re) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hc : 0 ≤ ‖s‖ / s.re := div_nonneg (norm_nonneg _) hs.le
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    exact lt_irrefl _ hs
  have K1 : ∀ x : ℝ, 1 ≤ x → ‖(x : ℂ) ^ (-s) - ((x : ℂ) + 1) ^ (-s)‖ ≤
      ‖s‖ / s.re * (x ^ (-s.re) - (x + 1) ^ (-s.re)) := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hI : Set.uIcc x (x + 1) = Set.Icc x (x + 1) := Set.uIcc_of_le (by linarith)
    have h0 : (0 : ℝ) ∉ Set.uIcc x (x + 1) := by
      rw [hI]
      intro h
      linarith [h.1]
    have hderiv : ∀ t ∈ Set.uIcc x (x + 1),
        HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) t := by
      intro t ht
      rw [hI] at ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hr : -s - 1 ≠ -1 := by
        intro h
        apply hs0
        linear_combination -h
      first
      | exact hasDerivAt_ofReal_cpow_const ht0.ne' (neg_ne_zero.mpr hs0)
      | (have h1 := hasDerivAt_ofReal_cpow_const ht0.ne' hr
         have e : -s - 1 + 1 = -s := by ring
         rw [e] at h1
         exact h1)
    have hint : IntervalIntegrable (fun t : ℝ => (-s) * (t : ℂ) ^ (-s - 1)) MeasureTheory.volume x (x + 1) := by
      apply ContinuousOn.intervalIntegrable
      intro t ht
      rw [hI] at ht
      have ht0 : 0 < t := by linarith [ht.1]
      apply ContinuousAt.continuousWithinAt
      exact continuousAt_const.mul ((Complex.continuous_ofReal.continuousAt).cpow continuousAt_const
        (Complex.ofReal_mem_slitPlane.mpr ht0))
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have e2 : (x : ℂ) ^ (-s) - ((x : ℂ) + 1) ^ (-s) =
        -(∫ t in x..(x + 1), (-s) * (t : ℂ) ^ (-s - 1)) := by
      rw [hFTC]
      push_cast
      ring
    have hr' : -s.re - 1 ≠ -1 := by
      intro h
      linarith
    have hgi : IntervalIntegrable (fun t : ℝ => ‖s‖ * t ^ (-s.re - 1)) MeasureTheory.volume x (x + 1) := by
      apply ContinuousOn.intervalIntegrable
      intro t ht
      rw [hI] at ht
      have ht0 : 0 < t := by linarith [ht.1]
      apply ContinuousAt.continuousWithinAt
      exact continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl ht0.ne'))
    rw [e2, norm_neg]
    calc ‖∫ t in x..(x + 1), (-s) * (t : ℂ) ^ (-s - 1)‖
        ≤ ∫ t in x..(x + 1), ‖s‖ * t ^ (-s.re - 1) := by
          refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
            (MeasureTheory.ae_of_all _ (fun t ht => ?_)) hgi
          have ht0 : 0 < t := by linarith [ht.1]
          rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
          simp
      _ = ‖s‖ / s.re * (x ^ (-s.re) - (x + 1) ^ (-s.re)) := by
          rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨hr', h0⟩)]
          have e3 : -s.re - 1 + 1 = -s.re := by ring
          rw [e3]
          have hsr : s.re ≠ 0 := hs.ne'
          field_simp
          ring
  have hterm : ∀ i : ℕ, ‖dterm χ s (i + (N + 1))‖ ≤
      B * (‖s‖ / s.re * ((((i + (N + 1) : ℕ) : ℝ)) ^ (-s.re) -
        (((i + 1 + (N + 1) : ℕ) : ℝ)) ^ (-s.re))) := by
    intro i
    have hx : (1 : ℝ) ≤ ((i + (N + 1) : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ i + (N + 1) by omega)
    have h1 := K1 _ hx
    rw [Complex.ofReal_natCast] at h1
    have e : (((i + 1 + (N + 1) : ℕ) : ℝ)) = ((i + (N + 1) : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    rw [e]
    unfold dterm
    rw [norm_mul]
    exact mul_le_mul (hB _) h1 (norm_nonneg _) hB0
  have hf0 : ∀ i : ℕ, 0 ≤ B * (‖s‖ / s.re * ((((i + (N + 1) : ℕ) : ℝ)) ^ (-s.re) -
      (((i + 1 + (N + 1) : ℕ) : ℝ)) ^ (-s.re))) := by
    intro i
    refine mul_nonneg hB0 (mul_nonneg hc (sub_nonneg.mpr ?_))
    have hle : (((i + (N + 1) : ℕ) : ℝ)) ≤ (((i + 1 + (N + 1) : ℕ) : ℝ)) := by
      exact_mod_cast (show i + (N + 1) ≤ i + 1 + (N + 1) by omega)
    have hpos : (0 : ℝ) < (((i + (N + 1) : ℕ) : ℝ)) := by
      exact_mod_cast (show 0 < i + (N + 1) by omega)
    first
    | exact Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)
    | exact Real.rpow_le_rpow_of_exponent_nonpos hpos hle (by linarith)
    | (rw [Real.rpow_neg hpos.le, Real.rpow_neg (hpos.le.trans hle)]
       exact inv_anti₀ (Real.rpow_pos_of_pos hpos _) (Real.rpow_le_rpow hpos.le hle hs.le))
  have hpart : ∀ n : ℕ, ∑ i ∈ Finset.range n, B * (‖s‖ / s.re * ((((i + (N + 1) : ℕ) : ℝ)) ^ (-s.re) -
      (((i + 1 + (N + 1) : ℕ) : ℝ)) ^ (-s.re))) ≤ B * (‖s‖ / s.re) * ((N : ℝ) + 1) ^ (-s.re) := by
    intro n
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_range_sub']
    have hv0 : (((0 + (N + 1) : ℕ) : ℝ)) ^ (-s.re) = ((N : ℝ) + 1) ^ (-s.re) := by
      congr 1
      push_cast
      ring
    rw [hv0]
    have hvn : 0 ≤ (((n + (N + 1) : ℕ) : ℝ)) ^ (-s.re) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hm := mul_nonneg (mul_nonneg hB0 hc) hvn
    nlinarith
  have hsf := summable_of_sum_range_le hf0 hpart
  have hsn : Summable (fun i : ℕ => ‖dterm χ s (i + (N + 1))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsf
  calc ‖∑' i, dterm χ s (i + (N + 1))‖ ≤ ∑' i, ‖dterm χ s (i + (N + 1))‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' i : ℕ, B * (‖s‖ / s.re * ((((i + (N + 1) : ℕ) : ℝ)) ^ (-s.re) -
        (((i + 1 + (N + 1) : ℕ) : ℝ)) ^ (-s.re))) := by
      first
      | exact Summable.tsum_le_tsum hterm hsn hsf
      | exact tsum_le_tsum hterm hsn hsf
    _ ≤ B * (‖s‖ / s.re) * ((N : ℝ) + 1) ^ (-s.re) := Real.tsum_le_of_sum_range_le hf0 hpart

open LFunctionPartialSum in
theorem l_function_partial_sum : LPartialSum := by
  intro q _ χ hχ B hB s hs N hN
  have hB' : ∀ M, ‖Ap χ M‖ ≤ B := hB
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB' 0)
  rw [LFunction_eq_G χ hχ hB' hs, ← partial_identity χ s N]
  have hsum := summable_dterm χ hB' hs
  have hG : LFunctionPartialSum.G χ s = ∑ n ∈ Finset.range (N + 1), dterm χ s n + ∑' i, dterm χ s (i + (N + 1)) :=
    (hsum.sum_add_tsum_nat_add (N + 1)).symm
  rw [hG]
  have e : ∑ n ∈ Finset.range (N + 1), dterm χ s n + ∑' i, dterm χ s (i + (N + 1)) -
      (∑ n ∈ Finset.range (N + 1), dterm χ s n + Ap χ N * ((N : ℂ) + 1) ^ (-s)) =
      ∑' i, dterm χ s (i + (N + 1)) - Ap χ N * ((N : ℂ) + 1) ^ (-s) := by ring
  rw [e]
  have h1 := norm_tail_le χ hB' hs N
  have h2 : ‖Ap χ N * ((N : ℂ) + 1) ^ (-s)‖ ≤ B * ((N : ℝ) + 1) ^ (-s.re) := by
    rw [norm_mul, natCast_add_one_eq, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp only [Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (hB' N) (Real.rpow_nonneg (by positivity) _)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h3 : ((N : ℝ) + 1) ^ (-s.re) ≤ (N : ℝ) ^ (-s.re) :=
    Real.rpow_le_rpow_of_nonpos hNpos (by linarith) (by linarith)
  have hq : 0 ≤ ‖s‖ / s.re := div_nonneg (norm_nonneg _) hs.le
  have h4 : 0 ≤ (N : ℝ) ^ (-s.re) := Real.rpow_nonneg hNpos.le _
  have h5 : 0 ≤ ((N : ℝ) + 1) ^ (-s.re) := Real.rpow_nonneg (by positivity) _
  calc ‖∑' i, dterm χ s (i + (N + 1)) - Ap χ N * ((N : ℂ) + 1) ^ (-s)‖
      ≤ ‖∑' i, dterm χ s (i + (N + 1))‖ + ‖Ap χ N * ((N : ℂ) + 1) ^ (-s)‖ := norm_sub_le _ _
    _ ≤ B * (‖s‖ / s.re) * ((N : ℝ) + 1) ^ (-s.re) + B * ((N : ℝ) + 1) ^ (-s.re) := add_le_add h1 h2
    _ = B * (1 + ‖s‖ / s.re) * ((N : ℝ) + 1) ^ (-s.re) := by ring
    _ ≤ B * (1 + ‖s‖ / s.re) * (N : ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg hB0 (by linarith))
    _ ≤ 2 * B * (1 + ‖s‖ / s.re) * (N : ℝ) ^ (-s.re) := by
        have : 0 ≤ B * (1 + ‖s‖ / s.re) * (N : ℝ) ^ (-s.re) :=
          mul_nonneg (mul_nonneg hB0 (by linarith)) h4
        linarith

end Formalism.FX

end
-- END SOURCE Formalism.LFunctionBounds.LFunctionBoundsProofs.LPartialSum

-- BEGIN SOURCE Formalism.LandauZeroFreeBounds.ExceptionalZeroBounds.LGrowth
section


noncomputable section

namespace Formalism.ZeroFreeDirichlet
open Complex Finset

lemma character_sum_range_modulus_eq_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∑ n ∈ range q, χ (n : ZMod q) = 0 := by
  have hbij : Function.Bijective (fun i : Fin q => ((i : ℕ) : ZMod q)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b hab => Fin.ext ?_, by simp [ZMod.card]⟩
    have h1 := congrArg ZMod.val hab
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using h1
  rw [Finset.sum_range, Fintype.sum_bijective _ hbij (fun i => χ ((i : ℕ) : ZMod q)) χ (fun _ => rfl)]
  exact MulChar.sum_eq_zero_of_ne_one hχ

lemma character_sum_range_add_modulus {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (M : ℕ) :
    ∑ n ∈ range (q + M), χ (n : ZMod q) = ∑ n ∈ range M, χ (n : ZMod q) := by
  rw [Finset.sum_range_add, character_sum_range_modulus_eq_zero χ hχ, zero_add]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Nat.cast_add, ZMod.natCast_self, zero_add]

lemma norm_character_sum_range_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (M : ℕ) :
    ‖∑ n ∈ range M, χ (n : ZMod q)‖ ≤ q := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    by_cases hM : M < q
    · calc ‖∑ n ∈ range M, χ (n : ZMod q)‖ ≤ ∑ n ∈ range M, ‖χ (n : ZMod q)‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ range M, (1 : ℝ) := Finset.sum_le_sum fun n _ => DirichletCharacter.norm_le_one χ _
        _ = M := by simp
        _ ≤ q := by exact_mod_cast hM.le
    · obtain ⟨M', rfl⟩ : ∃ M', M = q + M' := ⟨M - q, by omega⟩
      rw [character_sum_range_add_modulus χ hχ M']
      exact ih M' (by have := NeZero.pos q; omega)

lemma norm_character_sum_Icc_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (M : ℕ) :
    ‖∑ n ∈ Icc 1 M, χ (n : ZMod q)‖ ≤ (q : ℝ) + 1 := by
  have h1 : ∑ n ∈ range (M + 1), χ (n : ZMod q) =
      χ ((0 : ℕ) : ZMod q) + ∑ n ∈ Icc 1 M, χ (n : ZMod q) := by
    have hI : Finset.Ico 1 (M + 1) = Finset.Icc 1 M := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos M), zero_add, hI]
  have h2 : ∑ n ∈ Icc 1 M, χ (n : ZMod q) =
      ∑ n ∈ range (M + 1), χ (n : ZMod q) - χ ((0 : ℕ) : ZMod q) := by
    rw [h1]; ring
  rw [h2]
  calc _ ≤ ‖∑ n ∈ range (M + 1), χ (n : ZMod q)‖ + ‖χ ((0 : ℕ) : ZMod q)‖ := norm_sub_le _ _
    _ ≤ q + 1 := add_le_add (norm_character_sum_range_le χ hχ _) (DirichletCharacter.norm_le_one χ _)

theorem lfunction_polynomial_growth : LGrowth := by
  refine ⟨9, ?_⟩
  intro q _ χ hχ s hs
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hσ : 0 < s.re := by linarith
  have hB := norm_character_sum_Icc_le χ hχ
  have hP := Formalism.FX.l_function_partial_sum q χ hχ ((q : ℝ) + 1) hB s hσ 1 le_rfl
  simp only [Nat.cast_one, Real.one_rpow, mul_one, Finset.Icc_self, Finset.sum_singleton] at hP
  have h1 : ‖χ (1 : ZMod q) * (1 : ℂ) ^ (-s)‖ ≤ 1 := by
    rw [one_cpow, mul_one]; exact DirichletCharacter.norm_le_one χ _
  have hs0 : 0 ≤ ‖s‖ := norm_nonneg s
  have hdiv : ‖s‖ / s.re ≤ 2 * ‖s‖ := by
    rw [div_le_iff₀ hσ]; nlinarith
  have hL : ‖DirichletCharacter.LFunction χ s‖ ≤ 1 + 2 * ((q : ℝ) + 1) * (1 + ‖s‖ / s.re) := by
    have := norm_le_insert' (DirichletCharacter.LFunction χ s) (χ (1 : ZMod q) * (1 : ℂ) ^ (-s))
    linarith
  calc ‖DirichletCharacter.LFunction χ s‖ ≤ 1 + 2 * ((q : ℝ) + 1) * (1 + ‖s‖ / s.re) := hL
    _ ≤ 1 + 2 * ((q : ℝ) + 1) * (1 + 2 * ‖s‖) := by gcongr
    _ ≤ 9 * q * (1 + ‖s‖) := by nlinarith

end Formalism.ZeroFreeDirichlet

end
-- END SOURCE Formalism.LandauZeroFreeBounds.ExceptionalZeroBounds.LGrowth

-- BEGIN SOURCE Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.ZetaInvBound
section


noncomputable section

namespace Formalism.ZF
open Complex Filter Topology LSeries ArithmeticFunction

namespace MoebiusInverseZetaBounds

lemma summable_shift {p : ℝ} (hp : p < -1) : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ p) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hp)
  simpa only [Nat.cast_add, Nat.cast_one] using h

lemma rpow_le_integral {x σ : ℝ} (hx : 0 < x) (hσ : 0 < σ) :
    (x + 1) ^ (-σ - 1) ≤ (x ^ (-σ) - (x + 1) ^ (-σ)) / σ := by
  have ha : 0 < x + 1 := by linarith
  have hy : 0 < x / (x + 1) := div_pos hx ha
  have hlog : Real.log (x / (x + 1)) ≤ x / (x + 1) - 1 := Real.log_le_sub_one_of_pos hy
  have hexp : 1 + σ / (x + 1) ≤ (x / (x + 1)) ^ (-σ) := by
    rw [Real.rpow_def_of_pos hy]
    have h1 := Real.add_one_le_exp (Real.log (x / (x + 1)) * (-σ))
    have h2 : σ / (x + 1) ≤ Real.log (x / (x + 1)) * (-σ) := by
      have e : σ / (x + 1) = (x / (x + 1) - 1) * (-σ) := by
        field_simp
        ring
      rw [e]
      exact mul_le_mul_of_nonpos_right hlog (by linarith)
    linarith
  have hA := Real.rpow_pos_of_pos ha (-σ)
  have hsplit : x ^ (-σ) = (x + 1) ^ (-σ) * (x / (x + 1)) ^ (-σ) := by
    rw [Real.div_rpow hx.le ha.le]
    field_simp
  have hm1 : (x + 1) ^ (-σ - 1) = (x + 1) ^ (-σ) / (x + 1) := by
    rw [Real.rpow_sub ha, Real.rpow_one]
  rw [le_div_iff₀ hσ, hm1, hsplit]
  have hmul : (x + 1) ^ (-σ) * (σ / (x + 1)) ≤ (x + 1) ^ (-σ) * ((x / (x + 1)) ^ (-σ) - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hA.le
  calc (x + 1) ^ (-σ) / (x + 1) * σ = (x + 1) ^ (-σ) * (σ / (x + 1)) := by ring
    _ ≤ (x + 1) ^ (-σ) * ((x / (x + 1)) ^ (-σ) - 1) := hmul
    _ = (x + 1) ^ (-σ) * (x / (x + 1)) ^ (-σ) - (x + 1) ^ (-σ) := by ring

lemma tsum_rpow_le {σ : ℝ} (hσ : 0 < σ) :
    ∑' n : ℕ, ((n : ℝ) + 1) ^ (-σ - 1) ≤ 1 + 1 / σ := by
  have key : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), ((i : ℝ) + 1) ^ (-σ - 1) ≤ 1 + (1 - ((n : ℝ) + 1) ^ (-σ)) / σ := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have h := rpow_le_integral (x := (k : ℝ) + 1) (by positivity) hσ
      have e : (1 - ((k : ℝ) + 1) ^ (-σ)) / σ + (((k : ℝ) + 1) ^ (-σ) - ((k : ℝ) + 1 + 1) ^ (-σ)) / σ =
          (1 - ((k : ℝ) + 1 + 1) ^ (-σ)) / σ := by ring
      push_cast
      linarith
  apply Real.tsum_le_of_sum_range_le (fun n => by positivity)
  intro n
  cases n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    have : 0 < 1 / σ := by positivity
    linarith
  | succ k =>
    have h1 := key k
    have h2 : 0 ≤ ((k : ℝ) + 1) ^ (-σ) := by positivity
    have h3 : (1 - ((k : ℝ) + 1) ^ (-σ)) / σ ≤ 1 / σ := div_le_div_of_nonneg_right (by linarith) hσ.le
    linarith

lemma norm_term_one_succ (s : ℂ) (n : ℕ) :
    ‖term (1 : ℕ → ℂ) s (n + 1)‖ = ((n : ℝ) + 1) ^ (-(s.re - 1) - 1) := by
  rw [LSeries.norm_term_eq, if_neg (Nat.succ_ne_zero n)]
  simp only [Pi.one_apply, norm_one]
  push_cast
  rw [show -(s.re - 1) - 1 = -s.re by ring, Real.rpow_neg (by positivity), one_div]

lemma norm_term_moebius_le (s : ℂ) (n : ℕ) :
    ‖term (fun n => ((moebius n : ℤ) : ℂ)) s n‖ ≤ ‖term (1 : ℕ → ℂ) s n‖ := by
  refine LSeries.norm_term_le s ?_
  simp only [Pi.one_apply, norm_one]
  rw [Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

end MoebiusInverseZetaBounds

open MoebiusInverseZetaBounds in
theorem zetaInvBound_statement : ZetaInvBound := by
  intro s hs
  have hL := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at hL
  have hinv := eq_inv_of_mul_eq_one_right hL
  rw [← norm_inv, ← hinv]
  have hσ : 0 < s.re - 1 := by linarith
  have hsum1 : Summable fun n : ℕ => ((n : ℝ) + 1) ^ (-(s.re - 1) - 1) := summable_shift (by linarith)
  have hs1 : Summable fun n => ‖term (1 : ℕ → ℂ) s n‖ := by
    rw [← summable_nat_add_iff 1]
    simpa only [norm_term_one_succ] using hsum1
  have hsμ : Summable fun n => ‖term (fun n => ((moebius n : ℤ) : ℂ)) s n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_term_moebius_le s) hs1
  calc ‖LSeries (fun n => ((moebius n : ℤ) : ℂ)) s‖
      ≤ ∑' n, ‖term (fun n => ((moebius n : ℤ) : ℂ)) s n‖ := norm_tsum_le_tsum_norm hsμ
    _ ≤ ∑' n, ‖term (1 : ℕ → ℂ) s n‖ := Summable.tsum_le_tsum (norm_term_moebius_le s) hsμ hs1
    _ = ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(s.re - 1) - 1) := by
      rw [hs1.tsum_eq_zero_add]
      simp only [LSeries.term_zero, norm_zero, zero_add, norm_term_one_succ]
    _ ≤ 1 + 1 / (s.re - 1) := tsum_rpow_le hσ
    _ = s.re / (s.re - 1) := by
      field_simp
      ring

end Formalism.ZF

end
-- END SOURCE Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.ZetaInvBound

-- BEGIN SOURCE Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.NormLogDerivLeLamF
section


noncomputable section

namespace Formalism.ZF
open Complex Filter Topology ArithmeticFunction LSeries
open scoped LSeries.notation

def lamF (σ : ℝ) : ℝ := ∑' n, ‖term ↗Λ (σ : ℂ) n‖

lemma norm_logDeriv_le_lamF {s : ℂ} (hs : 1 < s.re) :
    ‖deriv riemannZeta s / riemannZeta s‖ ≤ lamF s.re := by
  have hL := LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  have hsum : Summable fun n => ‖term ↗Λ s n‖ := summable_norm_iff.2 (LSeriesSummable_vonMangoldt hs)
  have heq : (fun n => ‖term ↗Λ s n‖) = fun n => ‖term ↗Λ ((s.re : ℝ) : ℂ) n‖ := by
    funext n
    rw [norm_term_eq, norm_term_eq]
    simp
  calc ‖deriv riemannZeta s / riemannZeta s‖ = ‖L ↗Λ s‖ := by rw [hL, neg_div, norm_neg]
    _ ≤ ∑' n, ‖term ↗Λ s n‖ := norm_tsum_le_tsum_norm hsum
    _ = lamF s.re := by rw [heq]; rfl

lemma term_vonMangoldt_real (σ : ℝ) (n : ℕ) :
    term ↗Λ (σ : ℂ) n = ((‖term ↗Λ (σ : ℂ) n‖ : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h : term ↗Λ (σ : ℂ) n = ((Λ n / (n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [term_of_ne_zero hn, Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg n),
        Complex.ofReal_natCast]
    rw [h, Complex.norm_real, Real.norm_of_nonneg (div_nonneg vonMangoldt_nonneg (by positivity))]

lemma lamF_eq_norm {σ : ℝ} (hσ : 1 < σ) : lamF σ = ‖L ↗Λ (σ : ℂ)‖ := by
  have h : L ↗Λ (σ : ℂ) = ((lamF σ : ℝ) : ℂ) := by
    rw [LSeries, lamF, Complex.ofReal_tsum]
    exact tsum_congr fun n => term_vonMangoldt_real σ n
  rw [h, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ lamF σ from tsum_nonneg fun n => norm_nonneg _)]

lemma lamF_anti {σ τ : ℝ} (hσ : 1 < σ) (h : σ ≤ τ) : lamF τ ≤ lamF σ := by
  have hs : ∀ x : ℝ, 1 < x → Summable fun n => ‖term ↗Λ (x : ℂ) n‖ := fun x hx =>
    summable_norm_iff.2 (LSeriesSummable_vonMangoldt (by simpa using hx))
  unfold lamF
  refine Summable.tsum_le_tsum (fun n => ?_) (hs τ (by linarith)) (hs σ hσ)
  rw [norm_term_eq, norm_term_eq]
  split_ifs with hn
  · rfl
  · simp only [ofReal_re]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    exact div_le_div_of_nonneg_left (norm_nonneg _) (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_le_rpow_of_exponent_le hn1 h)

end Formalism.ZF

end
-- END SOURCE Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.NormLogDerivLeLamF

-- BEGIN SOURCE Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.LogDerivRight
section


noncomputable section

namespace Formalism.ZF
open Complex Filter Topology ArithmeticFunction LSeries
open scoped LSeries.notation

theorem logDerivBoundRightHalfPlane : LogDerivRight := by
  obtain ⟨B, hB⟩ := log_deriv_riemannZeta_add_inv_sub_bounded.bound
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hB)
  refine ⟨max (max B 0) (lamF (1 + ε / 2)), le_max_of_le_left (le_max_right _ _),
    fun s hs => (norm_logDeriv_le_lamF hs).trans ?_⟩
  have hσ1 : 0 < s.re - 1 := sub_pos.mpr hs
  have hpos : 0 < 1 / (s.re - 1) := by positivity
  rcases lt_or_ge s.re (1 + ε / 2) with hlt | hge
  · have hreal : ‖((s.re : ℂ) - 1)‖ = s.re - 1 := by
      rw [← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hσ1.le]
    have hd : dist (s.re : ℂ) 1 < ε := by
      rw [Complex.dist_eq, hreal]; linarith
    have hne : (s.re : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, ofReal_eq_one]; exact hs.ne'
    have hb := hball hd hne
    simp only [norm_one, mul_one] at hb
    have hL := LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := (s.re : ℂ)) (by simpa using hs)
    rw [lamF_eq_norm hs, hL, neg_div, norm_neg]
    have htri : ‖deriv riemannZeta (s.re : ℂ) / riemannZeta (s.re : ℂ)‖ ≤
        ‖deriv riemannZeta (s.re : ℂ) / riemannZeta (s.re : ℂ) + ((s.re : ℂ) - 1)⁻¹‖ +
          ‖((s.re : ℂ) - 1)⁻¹‖ := by
      have := norm_sub_le (deriv riemannZeta (s.re : ℂ) / riemannZeta (s.re : ℂ) +
        ((s.re : ℂ) - 1)⁻¹) (((s.re : ℂ) - 1)⁻¹)
      simpa using this
    rw [norm_inv, hreal] at htri
    have : B ≤ max (max B 0) (lamF (1 + ε / 2)) :=
      le_max_of_le_left (le_max_left _ _)
    rw [one_div]
    linarith
  · have h1 : lamF s.re ≤ lamF (1 + ε / 2) := lamF_anti (by linarith) hge
    have : lamF (1 + ε / 2) ≤ max (max B 0) (lamF (1 + ε / 2)) := le_max_right _ _
    linarith

end Formalism.ZF

end
-- END SOURCE Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.LogDerivRight

-- BEGIN SOURCE Formalism.LandauZeroFreeBounds.ExceptionalZeroBounds.LRight
section


noncomputable section

namespace Formalism.ZeroFreeDirichlet
open Complex Filter Topology ArithmeticFunction LSeries
open scoped LSeries.notation ArithmeticFunction.Moebius

lemma norm_term_twist_moebius_le {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℕ) :
    ‖term (↗χ * ↗μ) s n‖ ≤ ‖term (1 : ℕ → ℂ) s n‖ := by
  apply LSeries.norm_term_le
  simp only [Pi.mul_apply, Pi.one_apply, norm_one, norm_mul]
  have h1 := DirichletCharacter.norm_le_one χ (n : ZMod q)
  have h2 : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  exact mul_le_one₀ h1 (norm_nonneg _) h2

open Formalism.ZF.MoebiusInverseZetaBounds in
theorem inverseBound : LInvBound := by
  intro q _ χ s hs
  have hσ1 : 0 < s.re - 1 := by linarith
  have hshift : ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(s.re - 1) - 1) ≤ s.re / (s.re - 1) := by
    apply Real.tsum_le_of_sum_range_le
    · intro n
      positivity
    · intro m
      rcases m with _ | k
      · simp only [Finset.range_zero, Finset.sum_empty]
        positivity
      · rw [Finset.sum_range_succ']
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hanti : AntitoneOn (fun x : ℝ => x ^ (-s.re)) (Set.Icc (1 : ℝ) (1 + k)) := by
          intro x hx y _ hxy
          exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by linarith)
        have hsum := hanti.sum_le_integral
        have hint : ∫ x in (1 : ℝ)..(1 + k), x ^ (-s.re) =
            ((1 + k : ℝ) ^ (-s.re + 1) - 1 ^ (-s.re + 1)) / (-s.re + 1) := by
          apply integral_rpow
          refine Or.inr ⟨by linarith, ?_⟩
          rw [Set.uIcc_of_le (by linarith)]
          intro h
          linarith [h.1]
        have hpos : 0 ≤ (1 + k : ℝ) ^ (-s.re + 1) := by positivity
        have hb : ((1 + k : ℝ) ^ (-s.re + 1) - 1 ^ (-s.re + 1)) / (-s.re + 1) ≤ 1 / (s.re - 1) := by
          rw [Real.one_rpow, show -s.re + 1 = -(s.re - 1) by ring, div_neg, ← neg_div]
          have hpos' : 0 ≤ (1 + k : ℝ) ^ (-(s.re - 1)) := by positivity
          gcongr
          linarith
        have e : ∑ i ∈ Finset.range k, (((i + 1 : ℕ) : ℝ) + 1) ^ (-(s.re - 1) - 1) =
            ∑ i ∈ Finset.range k, (fun x : ℝ => x ^ (-s.re)) (1 + ((i + 1 : ℕ) : ℝ)) :=
          Finset.sum_congr rfl fun i _ => by
            show (((i + 1 : ℕ) : ℝ) + 1) ^ (-(s.re - 1) - 1) = (1 + ((i + 1 : ℕ) : ℝ)) ^ (-s.re)
            congr 1 <;> ring
        rw [e]
        have e2 : s.re / (s.re - 1) = 1 / (s.re - 1) + 1 := by
          field_simp
          ring
        simp only [Nat.cast_zero, zero_add, Real.one_rpow]
        rw [hint] at hsum
        linarith
  have hp : -(s.re - 1) - 1 < -1 := by linarith
  have hfun : (fun n : ℕ => ‖term (1 : ℕ → ℂ) s (n + 1)‖) = fun n : ℕ => ((n : ℝ) + 1) ^ (-(s.re - 1) - 1) :=
    funext (norm_term_one_succ s)
  have hS1 : Summable fun n => ‖term (1 : ℕ → ℂ) s n‖ := by
    rw [← summable_nat_add_iff 1, hfun]
    exact summable_shift hp
  have hT1 : ∑' n, ‖term (1 : ℕ → ℂ) s n‖ ≤ s.re / (s.re - 1) := by
    rw [hS1.tsum_eq_zero_add, LSeries.term_zero, norm_zero, zero_add, hfun]
    exact hshift
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hmul := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  have hinv : ‖LSeries ↗χ s‖⁻¹ = ‖LSeries (↗χ * ↗μ) s‖ := by
    rw [← norm_inv, inv_eq_of_mul_eq_one_right hmul]
  rw [hinv]
  have hS2 : Summable fun n => ‖term (↗χ * ↗μ) s n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => norm_term_twist_moebius_le χ s n) hS1
  calc ‖LSeries (↗χ * ↗μ) s‖ = ‖∑' n, term (↗χ * ↗μ) s n‖ := rfl
    _ ≤ ∑' n, ‖term (↗χ * ↗μ) s n‖ := norm_tsum_le_tsum_norm hS2
    _ ≤ ∑' n, ‖term (1 : ℕ → ℂ) s n‖ :=
      Summable.tsum_le_tsum (fun n => norm_term_twist_moebius_le χ s n) hS2 hS1
    _ ≤ s.re / (s.re - 1) := hT1

lemma negLD_eq_LSeries_mul_vonMangoldt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    negLD χ s = L (↗χ * ↗Λ) s := by
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 s] LSeries ↗χ := by
    filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re).mem_nhds hs] with z hz
    exact DirichletCharacter.LFunction_eq_LSeries χ hz
  rw [negLD, hev.deriv_eq, DirichletCharacter.LFunction_eq_LSeries χ hs,
    DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs, neg_div]

lemma norm_LSeries_twist_vonMangoldt_le {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    ‖L (↗χ * ↗Λ) s‖ ≤ Formalism.ZF.lamF s.re := by
  have hre : 1 < (s.re : ℂ).re := by simpa using hs
  have hSΛ : Summable fun n => ‖term ↗Λ (s.re : ℂ) n‖ :=
    summable_norm_iff.2 (ArithmeticFunction.LSeriesSummable_vonMangoldt hre)
  have hle : ∀ n, ‖term (↗χ * ↗Λ) s n‖ ≤ ‖term ↗Λ (s.re : ℂ) n‖ := by
    intro n
    calc ‖term (↗χ * ↗Λ) s n‖ ≤ ‖term ↗Λ s n‖ := by
          apply LSeries.norm_term_le
          simp only [Pi.mul_apply, norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
      _ = ‖term ↗Λ (s.re : ℂ) n‖ := by
          rw [LSeries.norm_term_eq, LSeries.norm_term_eq, Complex.ofReal_re]
  have hS2 : Summable fun n => ‖term (↗χ * ↗Λ) s n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hSΛ
  calc ‖L (↗χ * ↗Λ) s‖ = ‖∑' n, term (↗χ * ↗Λ) s n‖ := rfl
    _ ≤ ∑' n, ‖term (↗χ * ↗Λ) s n‖ := norm_tsum_le_tsum_norm hS2
    _ ≤ ∑' n, ‖term ↗Λ (s.re : ℂ) n‖ := Summable.tsum_le_tsum hle hS2 hSΛ
    _ = Formalism.ZF.lamF s.re := rfl

theorem l_log_deriv_right : LLogDerivRight := by
  obtain ⟨C, hC0, hC⟩ := Formalism.ZF.logDerivBoundRightHalfPlane
  refine ⟨C, hC0, ?_⟩
  intro q _ χ s hs
  rw [negLD_eq_LSeries_mul_vonMangoldt χ hs]
  refine le_trans (norm_LSeries_twist_vonMangoldt_le χ hs) ?_
  have hre : 1 < (s.re : ℂ).re := by simpa using hs
  rw [Formalism.ZF.lamF_eq_norm hs, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre,
    neg_div, norm_neg]
  have h := hC (s.re : ℂ) hre
  simpa using h

end Formalism.ZeroFreeDirichlet

end
-- END SOURCE Formalism.LandauZeroFreeBounds.ExceptionalZeroBounds.LRight

-- BEGIN SOURCE Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.NormCpowSubLePoint
section


noncomputable section

namespace Formalism.ZF
open Complex Filter Topology

namespace ComplexPowerDifferenceIntegral

lemma cpow_sub_eq_integral' {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) {s : ℂ} (hs : s ≠ 0) :
    (x : ℂ) ^ (-s) - (y : ℂ) ^ (-s) = s * ∫ t in x..y, (t : ℂ) ^ (-s - 1) := by
  have h0 : (0:ℝ) ∉ Set.uIcc x y := by
    rw [Set.uIcc_of_le hxy]; intro h; exact absurd h.1 (not_le.mpr hx)
  have hr : (-s - 1) ≠ -1 := by intro h; apply hs; linear_combination -h
  have hs' : -s ≠ 0 := neg_ne_zero.mpr hs
  rw [integral_cpow (Or.inr ⟨hr, h0⟩)]
  have e : -s - 1 + 1 = -s := by ring
  rw [e, mul_div_assoc', eq_div_iff hs']
  ring

lemma norm_cpow_sub_le_point {a x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxa : x ≤ a + 1) {s : ℂ}
    (hs : 0 < s.re) :
    ‖(x : ℂ) ^ (-s) - ((a + 1 : ℝ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hxpos : 0 < x := lt_of_lt_of_le ha hax
  rw [cpow_sub_eq_integral' hxpos hxa hs0, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hC : ∀ t ∈ Set.uIoc x (a + 1), ‖(t : ℂ) ^ (-s - 1)‖ ≤ a ^ (-s.re - 1) := by
    intro t ht
    rw [Set.uIoc_of_le hxa] at ht
    have hta : a ≤ t := le_trans hax ht.1.le
    have ht0 : 0 < t := lt_of_lt_of_le ha hta
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    exact Real.rpow_le_rpow_of_nonpos ha hta (by linarith)
  calc ‖∫ t in x..(a + 1), (t : ℂ) ^ (-s - 1)‖ ≤ a ^ (-s.re - 1) * |a + 1 - x| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hC
    _ ≤ a ^ (-s.re - 1) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ha.le _)
        rw [abs_of_nonneg (by linarith)]; linarith
    _ = a ^ (-s.re - 1) := mul_one _

def eint (s : ℂ) (a : ℝ) : ℂ := ∫ x in a..(a + 1), ((x : ℂ) ^ (-s) - ((a + 1 : ℝ) : ℂ) ^ (-s))

lemma norm_eint_le {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    ‖eint s a‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
  unfold eint
  have hC : ∀ x ∈ Set.uIoc a (a + 1),
      ‖((x : ℂ) ^ (-s) - ((a + 1 : ℝ) : ℂ) ^ (-s))‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
    intro x hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    exact norm_cpow_sub_le_point ha hx.1.le hx.2 hs
  calc _ ≤ ‖s‖ * a ^ (-s.re - 1) * |a + 1 - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hC
    _ = _ := by rw [show a + 1 - a = 1 by ring, abs_one, mul_one]

lemma d_eq {a : ℝ} (ha : 0 < a) (s : ℂ) :
    (a : ℂ) ^ (1 - s) - ((a + 1 : ℝ) : ℂ) ^ (1 - s) - (s - 1) * ((a + 1 : ℝ) : ℂ) ^ (-s) =
      (s - 1) * eint s a := by
  unfold eint
  by_cases hs1 : s = 1
  · subst hs1; simp
  have h0 : (0:ℝ) ∉ Set.uIcc a (a + 1) := by
    rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]
  have hr : -s ≠ -1 := by intro h; apply hs1; linear_combination -h
  have hint1 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s)) MeasureTheory.volume a (a + 1) :=
    intervalIntegral.intervalIntegrable_cpow (Or.inr h0)
  rw [intervalIntegral.integral_sub hint1 intervalIntegrable_const,
    integral_cpow (Or.inr ⟨hr, h0⟩), intervalIntegral.integral_const]
  have e : -s + 1 = 1 - s := by ring
  rw [e]
  have hs' : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  rw [Complex.real_smul]
  push_cast
  field_simp
  ring

end ComplexPowerDifferenceIntegral

end Formalism.ZF

end
-- END SOURCE Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.NormCpowSubLePoint

-- BEGIN SOURCE Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.DzDifferentiableOn
section


noncomputable section

namespace Formalism.ZF
open Complex Filter Topology

namespace ComplexPowerDifferenceIntegral

def dz (s : ℂ) (n : ℕ) : ℂ :=
  (((n : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s) - ((((n : ℝ) + 1) + 1 : ℝ) : ℂ) ^ (1 - s) -
    (s - 1) * ((((n : ℝ) + 1) + 1 : ℝ) : ℂ) ^ (-s)

def Dz (s : ℂ) : ℂ := ∑' n, dz s n

lemma norm_dz_le {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ‖dz s n‖ ≤ ‖s - 1‖ * ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1) := by
  have ha : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [dz, d_eq ha s, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_eint_le ha hs) (norm_nonneg _)

lemma summable_shift {p : ℝ} (hp : p < -1) : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ p) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hp)
  simpa [Nat.cast_add, Nat.cast_one] using h

lemma summable_norm_dz {s : ℂ} (hs : 0 < s.re) : Summable (fun n => ‖dz s n‖) :=
  Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => norm_dz_le hs n)
    ((summable_shift (by linarith : -s.re - 1 < -1)).mul_left _)

lemma Dz_differentiableOn : DifferentiableOn ℂ Dz {s : ℂ | 0 < s.re} := by
  intro s0 hs0
  have hs0' : 0 < s0.re := hs0
  let U : Set ℂ := {s | s0.re / 2 < s.re} ∩ Metric.ball s0 1
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hmem : s0 ∈ U := ⟨by show s0.re / 2 < s0.re; linarith, Metric.mem_ball_self one_pos⟩
  have hdiff : ∀ n : ℕ, DifferentiableOn ℂ (fun s => dz s n) U := by
    intro n
    apply Differentiable.differentiableOn
    intro s
    have h1 : (((n : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : ((n : ℝ) + 1) ≠ 0)
    have h2 : ((((n : ℝ) + 1) + 1 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : ((n : ℝ) + 1 + 1) ≠ 0)
    unfold dz
    refine ((DifferentiableAt.sub ?_ ?_).sub ((differentiableAt_id.sub_const 1).mul ?_))
    · exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl h1)
    · exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl h2)
    · exact differentiableAt_id.neg.const_cpow (Or.inl h2)
  have hbound : ∀ n : ℕ, ∀ s ∈ U,
      ‖dz s n‖ ≤ (‖s0‖ + 1 + 1) * (‖s0‖ + 1) * ((n : ℝ) + 1) ^ (-(s0.re / 2) - 1) := by
    intro n s hs
    have hre : s0.re / 2 < s.re := hs.1
    have hd : ‖s - s0‖ < 1 := by
      have := hs.2
      rwa [Metric.mem_ball, dist_eq_norm] at this
    have hpos : 0 < s.re := by linarith
    have hsR : ‖s‖ ≤ ‖s0‖ + 1 := by
      have := norm_sub_norm_le s s0
      linarith
    have hs1 : ‖s - 1‖ ≤ ‖s0‖ + 1 + 1 := by
      have := norm_sub_le s 1
      rw [norm_one] at this
      linarith
    have hp : ((n : ℝ) + 1) ^ (-s.re - 1) ≤ ((n : ℝ) + 1) ^ (-(s0.re / 2) - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by linarith)
    calc ‖dz s n‖ ≤ ‖s - 1‖ * ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1) := norm_dz_le hpos n
      _ ≤ (‖s0‖ + 1 + 1) * (‖s0‖ + 1) * ((n : ℝ) + 1) ^ (-(s0.re / 2) - 1) := by gcongr
  have hsum : Summable (fun n : ℕ =>
      (‖s0‖ + 1 + 1) * (‖s0‖ + 1) * ((n : ℝ) + 1) ^ (-(s0.re / 2) - 1)) :=
    (summable_shift (by linarith)).mul_left _
  have hD : DifferentiableOn ℂ (fun s => ∑' n, dz s n) U :=
    differentiableOn_tsum_of_summable_norm hsum hdiff hU hbound
  exact (hD.differentiableAt (hU.mem_nhds hmem)).differentiableWithinAt

end ComplexPowerDifferenceIntegral

end Formalism.ZF

end
-- END SOURCE Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.DzDifferentiableOn

-- BEGIN SOURCE Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.RiemannZetaOneEqOneSubOfRePos
section


noncomputable section

namespace Formalism.ZF
open Complex Filter Topology

namespace ComplexPowerDifferenceIntegral

lemma partial_dz (s : ℂ) (N : ℕ) :
    ∑ i ∈ Finset.range N, dz s i =
      1 - (((N : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s) -
        (s - 1) * ∑ i ∈ Finset.range N, ((((i : ℝ) + 1) + 1 : ℝ) : ℂ) ^ (-s) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [dz]
    push_cast
    ring

lemma one_lt_identity {s : ℂ} (hs : 1 < s.re) : (s - 1) * riemannZeta s = s - Dz s := by
  have hs0 : 0 < s.re := by linarith
  have hsum : Summable (dz s) := (summable_norm_dz hs0).of_norm
  have hf : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) := by
    have := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
    simpa [Nat.cast_add, Nat.cast_one] using this
  have hz : HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    exact hf.hasSum
  have hG : HasSum (fun i : ℕ => ((((i : ℝ) + 1) + 1 : ℝ) : ℂ) ^ (-s)) (riemannZeta s - 1) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hz
    have e : ∀ i : ℕ, ((((i : ℝ) + 1) + 1 : ℝ) : ℂ) ^ (-s) = 1 / (((i + 1 : ℕ) : ℂ) + 1) ^ s := by
      intro i
      have : ((((i : ℝ) + 1) + 1 : ℝ) : ℂ) = (((i + 1 : ℕ) : ℂ) + 1) := by push_cast; ring
      rw [this, cpow_neg, one_div]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, one_cpow, div_one] at h1
    have hfun : (fun i : ℕ => ((((i : ℝ) + 1) + 1 : ℝ) : ℂ) ^ (-s)) =
        (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ s) := funext e
    rw [hfun]
    exact h1
  have hc : Tendsto (fun N : ℕ => (((N : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hN : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have hp : 0 < s.re - 1 := by linarith
    have := (tendsto_rpow_neg_atTop hp).comp hN
    refine this.congr (fun N => ?_)
    simp only [Function.comp]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    congr 1
    rw [Complex.sub_re, Complex.one_re]
    ring
  have hD : Tendsto (fun N => ∑ i ∈ Finset.range N, dz s i) atTop
      (𝓝 (Dz s)) :=
    hsum.hasSum.tendsto_sum_nat
  have hR : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, dz s i) atTop
      (𝓝 (1 - 0 - (s - 1) * (riemannZeta s - 1))) := by
    have := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1)).sub hc).sub
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => s - 1) atTop (𝓝 (s - 1))).mul hG.tendsto_sum_nat)
    refine this.congr (fun N => ?_)
    exact (partial_dz s N).symm
  have hlim := tendsto_nhds_unique hD hR
  rw [hlim]
  ring

lemma riemannZetaOne_eq_one_sub_of_re_pos {s : ℂ} (hs : 0 < s.re) : riemannZeta₁ s = s - Dz s := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hF : AnalyticOnNhd ℂ riemannZeta₁ {z : ℂ | 0 < z.re} :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hU
  have hG : AnalyticOnNhd ℂ (fun z => z - Dz z) {z : ℂ | 0 < z.re} :=
    (differentiableOn_id.sub Dz_differentiableOn).analyticOnNhd hU
  have heq : riemannZeta₁ =ᶠ[𝓝 (2 : ℂ)] (fun z => z - Dz z) := by
    have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hV] with z hz
    have hz1 : z ≠ 1 := by
      intro h
      rw [h] at hz
      norm_num at hz
    rw [← one_lt_identity hz]
    unfold riemannZeta₁ riemannZeta₀
    rw [if_neg hz1, mul_sub, mul_inv_cancel₀ (sub_ne_zero.mpr hz1)]
    ring
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
    (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by norm_num) heq hs

end ComplexPowerDifferenceIntegral

end Formalism.ZF

end
-- END SOURCE Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.RiemannZetaOneEqOneSubOfRePos

-- BEGIN SOURCE Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.ZetaGrowth
section


noncomputable section

namespace Formalism.ZF
open Complex Filter Topology

open ComplexPowerDifferenceIntegral in
lemma norm_Dz_le {s : ℂ} (hs : 0 < s.re) :
    ‖Dz s‖ ≤ ‖s - 1‖ * ‖s‖ * (1 + 1 / s.re) := by
  set σ := s.re with hσ

  have hkey : ∀ x : ℝ, 1 ≤ x → σ * (x + 1) ^ (-σ - 1) ≤ x ^ (-σ) - (x + 1) ^ (-σ) := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < x + 1 := by linarith
    have hA : 0 < (x + 1) ^ σ := Real.rpow_pos_of_pos hy0 σ
    have hB : 0 < x ^ σ := Real.rpow_pos_of_pos hx0 σ
    have hq : 0 < (x + 1) / x := div_pos hy0 hx0
    have hr : ((x + 1) / x) ^ σ = (x + 1) ^ σ / x ^ σ := Real.div_rpow hy0.le hx0.le σ
    have hlog : 1 / (x + 1) ≤ Real.log ((x + 1) / x) := by
      have := Real.one_sub_inv_le_log_of_pos hq
      have e : 1 - ((x + 1) / x)⁻¹ = 1 / (x + 1) := by field_simp; ring
      linarith
    have hexp : 1 + σ / (x + 1) ≤ (x + 1) ^ σ / x ^ σ := by
      rw [← hr, Real.rpow_def_of_pos hq]
      have h1 := Real.add_one_le_exp (Real.log ((x + 1) / x) * σ)
      have h2 : σ / (x + 1) ≤ Real.log ((x + 1) / x) * σ := by
        rw [div_eq_mul_one_div, mul_comm]
        exact mul_le_mul_of_nonneg_right hlog hs.le
      linarith
    rw [Real.rpow_sub_one hy0.ne', Real.rpow_neg hy0.le, Real.rpow_neg hx0.le]
    have e1 : σ * ((x + 1) ^ σ)⁻¹ / (x + 1) = σ / (x + 1) * ((x + 1) ^ σ)⁻¹ := by ring
    have e2 : (x ^ σ)⁻¹ - ((x + 1) ^ σ)⁻¹ = ((x + 1) ^ σ / x ^ σ - 1) * ((x + 1) ^ σ)⁻¹ := by
      field_simp
    rw [mul_div_assoc', e1, e2]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 hA.le)
  have hS : ∀ N : ℕ, ∑ i ∈ Finset.range (N + 1), ((i : ℝ) + 1) ^ (-σ - 1)
      ≤ 1 + (1 - ((N : ℝ) + 1) ^ (-σ)) / σ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hk := hkey ((N : ℝ) + 1) (by linarith [N.cast_nonneg (α := ℝ)])
      have hk' : ((N : ℝ) + 1 + 1) ^ (-σ - 1) ≤ (((N : ℝ) + 1) ^ (-σ) - ((N : ℝ) + 1 + 1) ^ (-σ)) / σ := by
        rw [le_div_iff₀ hs]
        linarith
      push_cast
      have e : (1 - ((N : ℝ) + 1) ^ (-σ)) / σ + (((N : ℝ) + 1) ^ (-σ) - ((N : ℝ) + 1 + 1) ^ (-σ)) / σ
          = (1 - ((N : ℝ) + 1 + 1) ^ (-σ)) / σ := by
        field_simp
        ring
      linarith
  have hT : ∀ n : ℕ, ∑ i ∈ Finset.range n, ((i : ℝ) + 1) ^ (-σ - 1) ≤ 1 + 1 / σ := by
    intro n
    rcases n with _ | N
    · simp only [Finset.range_zero, Finset.sum_empty]
      positivity
    · refine (hS N).trans ?_
      have h0 : 0 ≤ ((N : ℝ) + 1) ^ (-σ) := Real.rpow_nonneg (by positivity) _
      have : (1 - ((N : ℝ) + 1) ^ (-σ)) / σ ≤ 1 / σ := div_le_div_of_nonneg_right (by linarith) hs.le
      linarith
  have hC : 0 ≤ ‖s - 1‖ * ‖s‖ := by positivity
  show ‖∑' n, dz s n‖ ≤ _
  calc ‖∑' n, dz s n‖ ≤ ∑' n, ‖dz s n‖ := norm_tsum_le_tsum_norm (summable_norm_dz hs)
    _ ≤ ‖s - 1‖ * ‖s‖ * (1 + 1 / σ) := by
      refine Real.tsum_le_of_sum_range_le (fun n => norm_nonneg _) fun n => ?_
      calc ∑ i ∈ Finset.range n, ‖dz s i‖
          ≤ ∑ i ∈ Finset.range n, ‖s - 1‖ * ‖s‖ * ((i : ℝ) + 1) ^ (-σ - 1) :=
            Finset.sum_le_sum fun i _ => norm_dz_le hs i
        _ = ‖s - 1‖ * ‖s‖ * ∑ i ∈ Finset.range n, ((i : ℝ) + 1) ^ (-σ - 1) := by
            rw [Finset.mul_sum]
        _ ≤ ‖s - 1‖ * ‖s‖ * (1 + 1 / σ) := mul_le_mul_of_nonneg_left (hT n) hC

theorem growthBound : ZetaGrowth := by
  intro s hs hs1
  have h1 : riemannZeta₁ s = (s - 1) * riemannZeta s := by
    unfold riemannZeta₁ riemannZeta₀
    rw [if_neg hs1, mul_sub, mul_inv_cancel₀ (sub_ne_zero.2 hs1)]
    ring
  have hD := norm_Dz_le hs
  have hne : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  have hpos : 0 < ‖s - 1‖ := norm_pos_iff.2 hne
  have hz : riemannZeta s = (s - ComplexPowerDifferenceIntegral.Dz s) / (s - 1) := by
    rw [← ComplexPowerDifferenceIntegral.riemannZetaOne_eq_one_sub_of_re_pos hs, h1]
    field_simp
  rw [hz, norm_div, div_le_iff₀ hpos]
  have hs' : ‖s‖ ≤ ‖s - 1‖ + 1 := by simpa using norm_add_le (s - 1) 1
  calc ‖s - ComplexPowerDifferenceIntegral.Dz s‖ ≤ ‖s‖ + ‖ComplexPowerDifferenceIntegral.Dz s‖ := norm_sub_le _ _
    _ ≤ (‖s - 1‖ + 1) + ‖s - 1‖ * ‖s‖ * (1 + 1 / s.re) := add_le_add hs' hD
    _ = (1 + 1 / ‖s - 1‖ + ‖s‖ * (1 + 1 / s.re)) * ‖s - 1‖ := by
        field_simp

end Formalism.ZF

end
-- END SOURCE Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.ZetaGrowth

-- BEGIN SOURCE Formalism.PeriodIntegrals.ExplicitFormulaCounts.AnalyticInputs
section

theorem chk_discFactor : PI.DiscFactor := Formalism.ZF.zeroFactorization
theorem chk_discLog : PI.DiscLog := fun _ _ _ hf hne => Formalism.ZF.zflb_exists_log hf hne

theorem chk_zetaBoundRight : PI.ZetaBoundRight := Formalism.ZF.growthBound

theorem chk_lInvRight : PI.LInvRight := Formalism.ZeroFreeDirichlet.inverseBound

theorem chk_lBoundRight : PI.LBoundRight := by
  intro q _ χ hχ s hs
  have h := Formalism.FX.l_function_partial_sum q χ hχ ((q : ℝ) + 1)
    (fun M => Formalism.ZeroFreeDirichlet.norm_character_sum_Icc_le χ hχ M) s hs 1 le_rfl
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, map_one, Complex.one_cpow, mul_one,
    Real.one_rpow] at h
  calc ‖DirichletCharacter.LFunction χ s‖
      = ‖(1 : ℂ) + (DirichletCharacter.LFunction χ s - 1)‖ := by congr 1; ring
    _ ≤ ‖(1 : ℂ)‖ + ‖DirichletCharacter.LFunction χ s - 1‖ := norm_add_le _ _
    _ ≤ 1 + 2 * ((q : ℝ) + 1) * (1 + ‖s‖ / s.re) := by rw [norm_one]; linarith

end
-- END SOURCE Formalism.PeriodIntegrals.ExplicitFormulaCounts.AnalyticInputs

-- BEGIN SOURCE Formalism.PeriodIntegrals.ZerosWindow
section

noncomputable section

namespace PI

def ZerosNear {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (t : ℝ) : Set ℂ :=
  {ρ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ 1 ∧ DirichletCharacter.LFunction χ ρ = 0}

def ZerosWindowWith (C : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → ∀ t : ℝ,
    (ZerosNear χ t).Finite ∧
    ∑ᶠ ρ ∈ ZerosNear χ t, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
      C * Real.log (N * (|t| + 2))

def ZerosWindow : Prop := ∃ C : ℝ, 0 < C ∧ ZerosWindowWith C

end PI

end
-- END SOURCE Formalism.PeriodIntegrals.ZerosWindow

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ZeroWindow.RightHalfWith
section

noncomputable section


namespace PI.ZW
open Metric

def RightNear {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (t : ℝ) : Set ℂ :=
  {ρ | 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ 1 ∧ DirichletCharacter.LFunction χ ρ = 0}

def RightHalfWith (C : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), (χ ≠ 1 ∨ N = 1) → ∀ t : ℝ,
    (RightNear χ t).Finite ∧
    ∑ᶠ ρ ∈ RightNear χ t, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
      C * Real.log (N * (|t| + 2))

def RightChiWith (C : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → ∀ t : ℝ,
    (RightNear χ t).Finite ∧
    ∑ᶠ ρ ∈ RightNear χ t, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
      C * Real.log (N * (|t| + 2))

def RightOneWith (C : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), N = 1 → ∀ t : ℝ,
    (RightNear χ t).Finite ∧
    ∑ᶠ ρ ∈ RightNear χ t, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
      C * Real.log (N * (|t| + 2))

def RightChi : Prop := PI.LBoundRight → PI.LInvRight → ∃ C : ℝ, RightChiWith C

def RightOne : Prop := PI.ZetaBoundRight → PI.LInvRight → ∃ C : ℝ, RightOneWith C

def Transfer : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
    DirichletCharacter.LFunction χ ρ = 0 →
    DirichletCharacter.LFunction χ⁻¹ (1 - ρ) = 0 ∧
    analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ ≤
      analyticOrderNatAt (DirichletCharacter.LFunction χ⁻¹) (1 - ρ)

def JensenCount : Prop :=
  ∀ (f : ℂ → ℂ) (c : ℂ) (M : ℝ), AnalyticOnNhd ℂ f (closedBall c (19 / 10)) → f c ≠ 0 → 1 ≤ M →
    (∀ z ∈ sphere c (19 / 10), ‖f z‖ ≤ M) →
    ∀ S : Set ℂ, S ⊆ {z | z ∈ closedBall c (37 / 20) ∧ f z = 0} →
      S.Finite ∧
      ∑ᶠ z ∈ S, (analyticOrderNatAt f z : ℝ) ≤ Real.log (M / ‖f c‖) / Real.log ((19 / 10) / (37 / 20))

end PI.ZW

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ZeroWindow.RightHalfWith

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ZeroWindow.FinsumMemLeFinsumMem
section

noncomputable section

namespace PI.ZW

open DirichletCharacter

lemma finsum_mem_le_of_subset' {s t : Set ℂ} (g : ℂ → ℝ) (hg : ∀ x, 0 ≤ g x) (ht : t.Finite)
    (hst : s ⊆ t) : ∑ᶠ x ∈ s, g x ≤ ∑ᶠ x ∈ t, g x := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (ht.subset hst), finsum_mem_eq_finite_toFinset_sum _ ht]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Set.Finite.toFinset_subset_toFinset.mpr hst) fun x _ _ => hg x

lemma finsum_mem_le_finsum_mem' {s : Set ℂ} (f g : ℂ → ℝ) (hs : s.Finite) (h : ∀ x ∈ s, f x ≤ g x) :
    ∑ᶠ x ∈ s, f x ≤ ∑ᶠ x ∈ s, g x := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, finsum_mem_eq_finite_toFinset_sum _ hs]
  exact Finset.sum_le_sum fun x hx => h x (hs.mem_toFinset.mp hx)

lemma ne_one_or_of_isPrimitive {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    χ ≠ 1 ∨ N = 1 := by
  by_cases h : χ = 1
  · right
    rw [DirichletCharacter.isPrimitive_def, h, DirichletCharacter.conductor_one] at hχ
    exact hχ.symm
  · exact Or.inl h

lemma log_mul_abs_add_two_nonneg (N : ℕ) [NeZero N] (t : ℝ) : 0 ≤ Real.log (N * (|t| + 2)) := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  apply Real.log_nonneg
  nlinarith [abs_nonneg t]

theorem zerosWindowWith_of (C : ℝ) (hR : RightHalfWith C) (hT : Transfer) :
    PI.ZerosWindowWith (2 * C) := by
  intro N _ χ hχ t
  have hχ' : χ ≠ 1 ∨ N = 1 := ne_one_or_of_isPrimitive hχ
  have hχi : χ⁻¹ ≠ 1 ∨ N = 1 := hχ'.imp (fun h h' => h (inv_eq_one.mp h')) id
  obtain ⟨hA, hAs⟩ := hR N χ hχ' t
  obtain ⟨hB, hBs⟩ := hR N χ⁻¹ hχi (-t)
  rw [abs_neg] at hBs
  have hZrA : ZerosNear χ t ∩ {ρ | 1 / 2 ≤ ρ.re} ⊆ RightNear χ t :=
    fun ρ ⟨⟨_, h1, h2, h3⟩, h4⟩ => ⟨h4, h1, h2, h3⟩
  have hZl : ∀ ρ ∈ ZerosNear χ t ∩ {ρ | ρ.re < 1 / 2}, 1 - ρ ∈ RightNear χ⁻¹ (-t) := by
    rintro ρ ⟨⟨h0, h1, h2, h3⟩, h4⟩
    simp only [Set.mem_setOf_eq] at h4
    refine ⟨by simp; linarith, by simp; linarith, ?_, (hT N χ hχ ρ h0 h1 h3).1⟩
    simp only [Complex.sub_im, Complex.one_im, zero_sub]
    rw [show -ρ.im - -t = -(ρ.im - t) by ring, abs_neg]
    exact h2
  have hsplit : ZerosNear χ t = (ZerosNear χ t ∩ {ρ | 1 / 2 ≤ ρ.re}) ∪ (ZerosNear χ t ∩ {ρ | ρ.re < 1 / 2}) :=
    Set.ext fun ρ => ⟨fun h => (le_or_gt (1 / 2) ρ.re).imp (fun h' => ⟨h, h'⟩) (fun h' => ⟨h, h'⟩),
      fun h => h.elim (·.1) (·.1)⟩
  have hBimg : ((fun σ : ℂ => 1 - σ) '' RightNear χ⁻¹ (-t)).Finite := hB.image _
  have hZfin : (ZerosNear χ t).Finite := by
    rw [hsplit]
    refine (hA.subset hZrA).union (hBimg.subset fun ρ hρ => ⟨1 - ρ, hZl ρ hρ, by ring⟩)
  refine ⟨hZfin, ?_⟩
  have hdisj : Disjoint (ZerosNear χ t ∩ {ρ | 1 / 2 ≤ ρ.re}) (ZerosNear χ t ∩ {ρ | ρ.re < 1 / 2}) :=
    Set.disjoint_left.mpr fun ρ h1 h2 => absurd (show (1 / 2 : ℝ) ≤ ρ.re from h1.2) (not_le.mpr (show ρ.re < 1 / 2 from h2.2))
  have hfl : (ZerosNear χ t ∩ {ρ | ρ.re < 1 / 2}).Finite := hZfin.subset Set.inter_subset_left
  rw [hsplit, finsum_mem_union hdisj (hZfin.subset Set.inter_subset_left) hfl]
  have e1 := finsum_mem_le_of_subset' (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ))
    (fun _ => Nat.cast_nonneg _) hA hZrA
  have e2 : ∑ᶠ ρ ∈ ZerosNear χ t ∩ {ρ | ρ.re < 1 / 2},
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
      ∑ᶠ σ ∈ RightNear χ⁻¹ (-t), (analyticOrderNatAt (DirichletCharacter.LFunction χ⁻¹) σ : ℝ) := by
    calc ∑ᶠ ρ ∈ ZerosNear χ t ∩ {ρ | ρ.re < 1 / 2}, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
        ≤ ∑ᶠ ρ ∈ ZerosNear χ t ∩ {ρ | ρ.re < 1 / 2},
            (analyticOrderNatAt (DirichletCharacter.LFunction χ⁻¹) (1 - ρ) : ℝ) :=
          finsum_mem_le_finsum_mem' _ _ hfl fun ρ hρ => by
            exact_mod_cast (hT N χ hχ ρ hρ.1.1 hρ.1.2.1 hρ.1.2.2.2).2
      _ = ∑ᶠ σ ∈ (fun σ : ℂ => 1 - σ) '' (ZerosNear χ t ∩ {ρ | ρ.re < 1 / 2}), (analyticOrderNatAt (DirichletCharacter.LFunction χ⁻¹) σ : ℝ) :=
          (finsum_mem_image (f := fun σ => (analyticOrderNatAt (DirichletCharacter.LFunction χ⁻¹) σ : ℝ))
            (g := fun σ : ℂ => 1 - σ) (s := ZerosNear χ t ∩ {ρ | ρ.re < 1 / 2})
            (fun a _ b _ h => by simpa using h)).symm
      _ ≤ ∑ᶠ σ ∈ RightNear χ⁻¹ (-t), (analyticOrderNatAt (DirichletCharacter.LFunction χ⁻¹) σ : ℝ) :=
          finsum_mem_le_of_subset' _ (fun _ => Nat.cast_nonneg _) hB (by
            rintro _ ⟨ρ, hρ, rfl⟩
            exact hZl ρ hρ)
  linarith

theorem rightHalf_of (C₁ C₂ : ℝ) (h₁ : RightChiWith C₁) (h₂ : RightOneWith C₂) :
    RightHalfWith (max C₁ C₂) := by
  intro N _ χ hχ t
  have hl := log_mul_abs_add_two_nonneg N t
  rcases hχ with h | h
  · obtain ⟨hf, hs⟩ := h₁ N χ h t
    exact ⟨hf, hs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hl)⟩
  · obtain ⟨hf, hs⟩ := h₂ N χ h t
    exact ⟨hf, hs.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hl)⟩

end PI.ZW

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ZeroWindow.FinsumMemLeFinsumMem

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ZeroWindow.Jensen
section

noncomputable section


namespace PI.ZW
open Metric

lemma order_ne_top_of_ball {f : ℂ → ℂ} {c z : ℂ} {R : ℝ} (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hfc : f c ≠ 0) (hz : z ∈ closedBall c R) : analyticOrderAt f z ≠ ⊤ := by
  have hR : 0 ≤ R := dist_nonneg.trans (Metric.mem_closedBall.1 hz)
  refine hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c R).isPreconnected
    (Metric.mem_closedBall_self hR) hz ?_
  rw [analyticOrderAt_eq_zero.2 (Or.inr hfc)]
  exact ENat.zero_ne_top

lemma divisor_eq_order {f : ℂ → ℂ} {c z : ℂ} {r R : ℝ} (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hfc : f c ≠ 0) (hrR : r ≤ R) (hz : z ∈ closedBall c r) :
    MeromorphicOn.divisor f (closedBall c r) z = (analyticOrderNatAt f z : ℤ) := by
  have hzR : z ∈ closedBall c R := closedBall_subset_closedBall hrR hz
  have hm : MeromorphicOn f (closedBall c r) := (hf.mono (closedBall_subset_closedBall hrR)).meromorphicOn
  have hne := order_ne_top_of_ball hf hfc hzR
  rw [MeromorphicOn.divisor_apply hm hz, (hf z hzR).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hne]
  simp

theorem jensenCount : JensenCount := by
  intro f c M hf hfc hM1 hbd S hS
  have hR : |(19 / 10 : ℝ)| = 19 / 10 := abs_of_pos (by norm_num)
  have hf' : AnalyticOnNhd ℂ f (closedBall c |(19 / 10 : ℝ)|) := by rw [hR]; exact hf
  have hDnn : 0 ≤ MeromorphicOn.divisor f (closedBall c |(19 / 10 : ℝ)|) :=
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf'
  have hfin : (MeromorphicOn.divisor f (closedBall c |(19 / 10 : ℝ)|)).support.Finite :=
    (MeromorphicOn.divisor f (closedBall c |(19 / 10 : ℝ)|)).finiteSupport (isCompact_closedBall _ _)
  have hSD : ∀ u ∈ S, MeromorphicOn.divisor f (closedBall c |(19 / 10 : ℝ)|) u =
      (analyticOrderNatAt f u : ℤ) ∧ 1 ≤ analyticOrderNatAt f u ∧ 0 < ‖c - u‖ ∧ ‖c - u‖ ≤ 37 / 20 := by
    intro u hu
    obtain ⟨hub, hfu⟩ := hS hu
    have hub' : u ∈ closedBall c (19 / 10) := closedBall_subset_closedBall (by norm_num) hub
    have hdiv := divisor_eq_order hf hfc le_rfl hub'
    have hne := order_ne_top_of_ball hf hfc hub'
    refine ⟨by rw [hR]; exact hdiv, ?_, ?_, ?_⟩
    · by_contra h0
      push_neg at h0
      have h00 : analyticOrderNatAt f u = 0 := by omega
      have hord : analyticOrderAt f u = 0 := by rw [← Nat.cast_analyticOrderNatAt hne, h00]; rfl
      rcases analyticOrderAt_eq_zero.1 hord with h | h
      · exact h (hf u hub')
      · exact h hfu
    · have : u ≠ c := by rintro rfl; exact hfc hfu
      exact norm_pos_iff.2 (sub_ne_zero.2 this.symm)
    · rw [norm_sub_rev, ← dist_eq_norm]; exact mem_closedBall.1 hub
  have hSsub : S ⊆ (MeromorphicOn.divisor f (closedBall c |(19 / 10 : ℝ)|)).support := by
    intro u hu
    obtain ⟨h1, h2, -, -⟩ := hSD u hu
    simp only [Function.mem_support, h1]
    exact_mod_cast (by omega : analyticOrderNatAt f u ≠ 0)
  have hSfin : S.Finite := hfin.subset hSsub
  refine ⟨hSfin, ?_⟩
  have hJ := AnalyticOnNhd.circleAverage_log_norm (c := c) (R := 19 / 10) hf' hfc
  have hup : Real.circleAverage (fun x => Real.log ‖f x‖) c (19 / 10) ≤ Real.log M := by
    apply Real.circleAverage_mono_on_of_le_circle
    · exact MeromorphicOn.circleIntegrable_log_norm (hf'.mono sphere_subset_closedBall).meromorphicOn
    · intro x hx
      rw [hR] at hx
      by_cases h0 : f x = 0
      · rw [h0, norm_zero, Real.log_zero]; exact Real.log_nonneg hM1
      · exact Real.log_le_log (norm_pos_iff.2 h0) (hbd x hx)
  set g : ℂ → ℝ := fun u => (MeromorphicOn.divisor f (closedBall c |(19 / 10 : ℝ)|) u : ℝ) *
    Real.log (19 / 10 * ‖c - u‖⁻¹) with hg
  have hgnn : ∀ u, 0 ≤ g u := by
    intro u
    by_cases hu : u ∈ (MeromorphicOn.divisor f (closedBall c |(19 / 10 : ℝ)|)).support
    · have hdu : (0 : ℝ) ≤ (MeromorphicOn.divisor f (closedBall c |(19 / 10 : ℝ)|) u : ℝ) := by
        exact_mod_cast hDnn u
      have hin := (MeromorphicOn.divisor f (closedBall c |(19 / 10 : ℝ)|)).supportWithinDomain hu
      rw [hR] at hin
      have hcu : ‖c - u‖ ≤ 19 / 10 := by rw [norm_sub_rev, ← dist_eq_norm]; exact mem_closedBall.1 hin
      apply mul_nonneg hdu
      rcases (norm_nonneg (c - u)).eq_or_lt with h0 | h0
      · rw [← h0, inv_zero, mul_zero, Real.log_zero]
      · apply Real.log_nonneg
        rw [← div_eq_mul_inv, le_div_iff₀ h0]; linarith
    · simp only [Function.mem_support, not_not] at hu
      simp [hg, hu]
  have hgsupp : Function.support g ⊆ hfin.toFinset := by
    intro u hu
    simp only [Set.Finite.coe_toFinset, Function.mem_support]
    intro h0
    apply hu
    simp [hg, h0]
  have hfs : ∑ᶠ u, g u = ∑ u ∈ hfin.toFinset, g u := finsum_eq_sum_of_support_subset g hgsupp
  have hsub2 : hSfin.toFinset ⊆ hfin.toFinset := by
    intro u hu
    simp only [Set.Finite.mem_toFinset] at hu ⊢
    exact hSsub hu
  have hlow : ∑ u ∈ hSfin.toFinset, g u ≤ ∑ u ∈ hfin.toFinset, g u :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun u _ _ => hgnn u
  have hLpos : 0 < Real.log ((19 / 10) / (37 / 20)) := Real.log_pos (by norm_num)
  have hterm : ∀ u ∈ hSfin.toFinset, (analyticOrderNatAt f u : ℝ) * Real.log ((19 / 10) / (37 / 20)) ≤ g u := by
    intro u hu
    rw [Set.Finite.mem_toFinset] at hu
    obtain ⟨h1, h2, h3, h4⟩ := hSD u hu
    simp only [hg, h1]
    push_cast
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.log_le_log (by norm_num)
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) h3 h4
  have hfc0 : 0 < ‖f c‖ := norm_pos_iff.2 hfc
  have hM0 : 0 < M := by linarith
  rw [finsum_mem_eq_finite_toFinset_sum _ hSfin, le_div_iff₀ hLpos, Finset.sum_mul,
    Real.log_div hM0.ne' hfc0.ne']
  have hsum := Finset.sum_le_sum hterm
  have hJ' : ∑ᶠ u, g u = Real.circleAverage (fun x => Real.log ‖f x‖) c (19 / 10) - Real.log ‖f c‖ := by
    rw [hJ]; simp only [hg]; ring
  linarith

end PI.ZW

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ZeroWindow.Jensen

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ZeroWindow.RightChi
section

noncomputable section


namespace PI.ZW
open Metric Complex

lemma log_le_nine (X M' : ℝ) (hX : 2 ≤ X) (hM : 0 < M') (h : M' ≤ 170 * X) :
    Real.log M' ≤ 9 * Real.log X := by
  have hX0 : 0 < X := by linarith
  have h256 : Real.log 256 = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
    norm_num
  have h170 : Real.log 170 ≤ Real.log 256 := Real.log_le_log (by norm_num) (by norm_num)
  have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  calc Real.log M' ≤ Real.log (170 * X) := Real.log_le_log hM h
    _ = Real.log 170 + Real.log X := Real.log_mul (by norm_num) hX0.ne'
    _ ≤ 9 * Real.log X := by linarith

lemma mem_closedBall_of_right {ρ : ℂ} {t : ℝ} (h1 : 1 / 2 ≤ ρ.re) (h2 : ρ.re < 1) (h3 : |ρ.im - t| ≤ 1) :
    ρ ∈ closedBall (2 + t * I) (37 / 20) := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hsq : ‖ρ - (2 + t * I)‖ ^ 2 ≤ (37 / 20) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    have h4 := abs_le.mp h3
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by linarith : (0 : ℝ) ≤ 7 / 2 - ρ.re),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - (ρ.im - t)) (by linarith : (0 : ℝ) ≤ 1 + (ρ.im - t))]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp hsq

lemma sphere_facts {z : ℂ} {t : ℝ} (hz : z ∈ sphere (2 + t * I) (19 / 10)) :
    1 / 10 ≤ z.re ∧ ‖z‖ ≤ |t| + 4 := by
  rw [mem_sphere, dist_eq_norm] at hz
  have hc : ‖(2 : ℂ) + t * I‖ ≤ 2 + |t| := by
    refine (norm_add_le _ _).trans ?_
    simp [Complex.norm_real]
  constructor
  · have h1 := Complex.abs_re_le_norm (z - (2 + t * I))
    rw [hz] at h1
    simp at h1
    linarith [(abs_le.mp h1).1]
  · calc ‖z‖ = ‖(z - (2 + t * I)) + (2 + t * I)‖ := by ring_nf
      _ ≤ ‖z - (2 + t * I)‖ + ‖(2 : ℂ) + t * I‖ := norm_add_le _ _
      _ ≤ |t| + 4 := by rw [hz]; linarith

theorem rightChi_of (hJ : JensenCount) : RightChi := by
  intro hL hI
  have hl : 0 < Real.log ((19 / 10) / (37 / 20) : ℝ) := Real.log_pos (by norm_num)
  refine ⟨9 / Real.log ((19 / 10) / (37 / 20)), fun N _ χ hχ t => ?_⟩
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hcre : (2 + t * I : ℂ).re = 2 := by simp
  have hc0 : DirichletCharacter.LFunction χ (2 + t * I) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by rw [hcre]; norm_num)
  have hpos : 0 < ‖DirichletCharacter.LFunction χ (2 + t * I)‖ := norm_pos_iff.mpr hc0
  have hinv := hI N χ (2 + t * I) (by rw [hcre]; norm_num)
  rw [hcre] at hinv
  have hfc : 1 / 2 ≤ ‖DirichletCharacter.LFunction χ (2 + t * I)‖ := by
    have h := (inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 2)).mp (hinv.trans (by norm_num))
    linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  have han : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) (closedBall (2 + t * I) (19 / 10)) :=
    fun z _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hM1 : (1 : ℝ) ≤ 1 + 2 * ((N : ℝ) + 1) * (1 + 10 * (|t| + 4)) := by
    have : 0 ≤ 2 * ((N : ℝ) + 1) * (1 + 10 * (|t| + 4)) := by positivity
    linarith
  have hbd : ∀ z ∈ sphere (2 + t * I) (19 / 10), ‖DirichletCharacter.LFunction χ z‖ ≤
      1 + 2 * ((N : ℝ) + 1) * (1 + 10 * (|t| + 4)) := by
    intro z hz
    obtain ⟨hre, hnorm⟩ := sphere_facts hz
    have hz0 : 0 < z.re := by linarith
    refine (hL N χ hχ z hz0).trans ?_
    have h1 : ‖z‖ / z.re ≤ 10 * (|t| + 4) := by
      rw [div_le_iff₀ hz0]
      nlinarith [mul_le_mul_of_nonneg_left hre (by positivity : (0 : ℝ) ≤ 10 * (|t| + 4))]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * ((N : ℝ) + 1))
    nlinarith
  have hS : RightNear χ t ⊆ {z | z ∈ closedBall (2 + t * I) (37 / 20) ∧ DirichletCharacter.LFunction χ z = 0} :=
    fun ρ hρ => ⟨mem_closedBall_of_right hρ.1 hρ.2.1 hρ.2.2.1, hρ.2.2.2⟩
  obtain ⟨hfin, hsum⟩ := hJ (DirichletCharacter.LFunction χ) (2 + t * I) _ han hc0 hM1 hbd (RightNear χ t) hS
  refine ⟨hfin, hsum.trans ?_⟩
  have hX : 2 ≤ (N : ℝ) * (|t| + 2) := by nlinarith [abs_nonneg t]
  have htN : |t| ≤ N * |t| := le_mul_of_one_le_left (abs_nonneg t) hNr
  have hM85 : 1 + 2 * ((N : ℝ) + 1) * (1 + 10 * (|t| + 4)) ≤ 85 * ((N : ℝ) * (|t| + 2)) := by
    nlinarith [abs_nonneg t]
  have hM' : (1 + 2 * ((N : ℝ) + 1) * (1 + 10 * (|t| + 4))) / ‖DirichletCharacter.LFunction χ (2 + t * I)‖ ≤
      170 * ((N : ℝ) * (|t| + 2)) := by
    rw [div_le_iff₀ hpos]
    nlinarith [mul_le_mul_of_nonneg_left hfc (by linarith : (0 : ℝ) ≤ (N : ℝ) * (|t| + 2))]
  have h9 := log_le_nine _ _ hX (by positivity) hM'
  calc Real.log ((1 + 2 * ((N : ℝ) + 1) * (1 + 10 * (|t| + 4))) /
        ‖DirichletCharacter.LFunction χ (2 + t * I)‖) / Real.log ((19 / 10) / (37 / 20))
      ≤ (9 * Real.log ((N : ℝ) * (|t| + 2))) / Real.log ((19 / 10) / (37 / 20)) :=
        div_le_div_of_nonneg_right h9 hl.le
    _ = 9 / Real.log ((19 / 10) / (37 / 20)) * Real.log ((N : ℝ) * (|t| + 2)) := by ring

end PI.ZW

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ZeroWindow.RightChi

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ZeroWindow.RightOne
section

noncomputable section


namespace PI.ZW
open Metric Complex Filter Topology

abbrev zeta1 : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar₁ 1

lemma zeta1_eq_sub_one_mul_riemannZeta_of_ne_one {s : ℂ} (hs : s ≠ 1) : zeta1 s = (s - 1) * riemannZeta s := by
  show DirichletCharacter.LFunctionTrivChar₁ 1 s = _
  unfold DirichletCharacter.LFunctionTrivChar₁
  rw [Function.update_of_ne hs]
  simp [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]

lemma zeta1_apply_one : zeta1 1 = 1 := by
  show DirichletCharacter.LFunctionTrivChar₁ 1 1 = 1
  unfold DirichletCharacter.LFunctionTrivChar₁
  simp

lemma analyticAt_riemannZeta_of_ne {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ riemannZeta s := by
  exact DifferentiableOn.analyticAt (fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt)
    (isOpen_compl_singleton.mem_nhds hs)

lemma order_zeta1 {s : ℂ} (hs : s ≠ 1) :
    analyticOrderNatAt zeta1 s = analyticOrderNatAt riemannZeta s := by
  have hev : zeta1 =ᶠ[𝓝 s] fun z => (z - 1) * riemannZeta z := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hs] with z hz
    exact zeta1_eq_sub_one_mul_riemannZeta_of_ne_one hz
  have h1 : AnalyticAt ℂ (fun z : ℂ => z - 1) s := by fun_prop
  have h2 := analyticAt_riemannZeta_of_ne hs
  simp only [analyticOrderNatAt]
  rw [analyticOrderAt_congr hev,
    show (fun z => (z - 1) * riemannZeta z) = (fun z : ℂ => z - 1) * riemannZeta from rfl,
    analyticOrderAt_mul h1 h2]
  have h0 : analyticOrderAt (fun z : ℂ => z - 1) s = 0 :=
    (analyticOrderAt_eq_zero).2 (Or.inr (by simpa [sub_eq_zero] using hs))
  rw [h0, zero_add]

theorem rightOne_of (hJ : JensenCount) : RightOne := by
  intro hZ hI
  refine ⟨11 / Real.log ((19 / 10) / (37 / 20)), ?_⟩
  intro N _ χ hN t
  subst hN
  have hL : DirichletCharacter.LFunction χ = riemannZeta := DirichletCharacter.LFunction_modOne_eq
  have hlogq : 0 < Real.log ((19 / 10 : ℝ) / (37 / 20)) := Real.log_pos (by norm_num)
  set c : ℂ := 2 + (t : ℂ) * Complex.I with hc
  have hcre : c.re = 2 := by simp [hc]
  have hcim : c.im = t := by simp [hc]
  have hc1 : c ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [hcre] at this
    norm_num at this
  have hAn : AnalyticOnNhd ℂ zeta1 (closedBall c (19 / 10)) := fun z _ =>
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
  have hζc : riemannZeta c ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by rw [hcre]; norm_num)
  have hfc : zeta1 c ≠ 0 := by
    rw [zeta1_eq_sub_one_mul_riemannZeta_of_ne_one hc1]
    exact mul_ne_zero (sub_ne_zero.2 hc1) hζc
  have hζlow : (1 / 2 : ℝ) ≤ ‖riemannZeta c‖ := by
    have k := hI 1 (1 : DirichletCharacter ℂ 1) c (by rw [hcre]; norm_num)
    rw [DirichletCharacter.LFunction_modOne_eq, hcre] at k
    have hpos : 0 < ‖riemannZeta c‖ := norm_pos_iff.2 hζc
    have k2 : ‖riemannZeta c‖⁻¹ ≤ 2 := by norm_num at k ⊢; linarith
    have := inv_le_of_inv_le₀ hpos k2
    norm_num at this ⊢
    linarith
  have hc1n : (1 : ℝ) ≤ ‖c - 1‖ := by
    have := Complex.abs_re_le_norm (c - 1)
    rw [Complex.sub_re, hcre, Complex.one_re] at this
    norm_num at this
    linarith
  have hfcl : (1 / 2 : ℝ) ≤ ‖zeta1 c‖ := by
    rw [zeta1_eq_sub_one_mul_riemannZeta_of_ne_one hc1, norm_mul]
    nlinarith [norm_nonneg (riemannZeta c)]
  have ht0 : (0 : ℝ) ≤ |t| := abs_nonneg t
  have hsph : ∀ z ∈ sphere c (19 / 10), ‖zeta1 z‖ ≤ 13 * (|t| + 5) ^ 2 := by
    intro z hz
    rw [mem_sphere, dist_eq_norm] at hz
    by_cases hz1 : z = 1
    · rw [hz1, zeta1_apply_one, norm_one]
      nlinarith
    · rw [zeta1_eq_sub_one_mul_riemannZeta_of_ne_one hz1, norm_mul]
      have hre : (1 / 10 : ℝ) ≤ z.re := by
        have := Complex.abs_re_le_norm (z - c)
        rw [Complex.sub_re, hcre, hz] at this
        have := (abs_le.1 this).1
        linarith
      have hcn : ‖c‖ ≤ 2 + |t| := by
        rw [hc]
        calc ‖(2 : ℂ) + (t : ℂ) * Complex.I‖ ≤ ‖(2 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = 2 + |t| := by simp
      have hzn : ‖z‖ ≤ |t| + 4 := by
        have := norm_le_insert' z c
        have h2 : ‖z‖ ≤ ‖c‖ + ‖z - c‖ := by
          calc ‖z‖ = ‖c + (z - c)‖ := by ring_nf
            _ ≤ ‖c‖ + ‖z - c‖ := norm_add_le _ _
        linarith
      have hz1n : ‖z - 1‖ ≤ |t| + 5 := by
        have := norm_sub_le z 1
        rw [norm_one] at this
        linarith
      have hζ := hZ z (by linarith) hz1
      have hz1pos : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hz1)
      have hinv : 1 + 1 / z.re ≤ 11 := by
        have : 1 / z.re ≤ 10 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
        linarith
      have hA : ‖z - 1‖ * ‖z‖ * (1 + 1 / z.re) ≤ (|t| + 5) * (|t| + 5) * 11 := by
        have h1 : 0 ≤ ‖z - 1‖ * ‖z‖ := by positivity
        calc ‖z - 1‖ * ‖z‖ * (1 + 1 / z.re) ≤ ‖z - 1‖ * ‖z‖ * 11 := mul_le_mul_of_nonneg_left hinv h1
          _ ≤ (|t| + 5) * (|t| + 5) * 11 := by
            have : ‖z‖ ≤ |t| + 5 := by linarith
            gcongr
      calc ‖z - 1‖ * ‖riemannZeta z‖
          ≤ ‖z - 1‖ * (1 + 1 / ‖z - 1‖ + ‖z‖ * (1 + 1 / z.re)) :=
            mul_le_mul_of_nonneg_left hζ (norm_nonneg _)
        _ = ‖z - 1‖ + ‖z - 1‖ * (1 / ‖z - 1‖) + ‖z - 1‖ * ‖z‖ * (1 + 1 / z.re) := by ring
        _ = ‖z - 1‖ + 1 + ‖z - 1‖ * ‖z‖ * (1 + 1 / z.re) := by rw [mul_one_div_cancel hz1pos.ne']
        _ ≤ 13 * (|t| + 5) ^ 2 := by nlinarith
  have hM1 : (1 : ℝ) ≤ 13 * (|t| + 5) ^ 2 := by nlinarith
  have hsub : RightNear χ t ⊆ {z | z ∈ closedBall c (37 / 20) ∧ zeta1 z = 0} := by
    intro ρ hρ
    obtain ⟨h1, h2, h3, h4⟩ := hρ
    rw [hL] at h4
    have hρ1 : ρ ≠ 1 := by
      intro e
      rw [e] at h2
      simp at h2
    refine ⟨?_, by rw [zeta1_eq_sub_one_mul_riemannZeta_of_ne_one hρ1, h4, mul_zero]⟩
    rw [mem_closedBall, dist_eq_norm]
    have hsq : ‖ρ - c‖ ^ 2 ≤ (37 / 20) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hcre, hcim]
      have := abs_le.1 h3
      nlinarith
    nlinarith [norm_nonneg (ρ - c)]
  obtain ⟨hfin, hsum⟩ := hJ zeta1 c (13 * (|t| + 5) ^ 2) hAn hfc hM1 hsph _ hsub
  refine ⟨hfin, ?_⟩
  rw [hL]
  have hcongr : ∑ᶠ ρ ∈ RightNear χ t, (analyticOrderNatAt riemannZeta ρ : ℝ) =
      ∑ᶠ ρ ∈ RightNear χ t, (analyticOrderNatAt zeta1 ρ : ℝ) := by
    refine finsum_mem_congr rfl fun ρ hρ => ?_
    have hρ1 : ρ ≠ 1 := by
      intro e
      have h2 := hρ.2.1
      rw [e] at h2
      simp at h2
    rw [order_zeta1 hρ1]
  rw [hcongr]
  refine hsum.trans ?_
  simp only [Nat.cast_one, one_mul]
  set y : ℝ := |t| + 2 with hy
  have hy2 : (2 : ℝ) ≤ y := by linarith
  have hfpos : 0 < ‖zeta1 c‖ := by linarith
  have hq : 13 * (|t| + 5) ^ 2 / ‖zeta1 c‖ ≤ y ^ 11 := by
    rw [div_le_iff₀ hfpos]
    have e1 : |t| + 5 ≤ 3 * y := by linarith
    have e2 : (|t| + 5) ^ 2 ≤ 9 * y ^ 2 := by nlinarith
    have e3 : (256 : ℝ) ≤ y ^ 8 := by
      have := pow_le_pow_left₀ (by norm_num) hy2 8
      norm_num at this
      linarith
    have e4 : y ^ 10 ≤ y ^ 11 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have e5 : 256 * y ^ 2 ≤ y ^ 10 := by
      have := mul_le_mul_of_nonneg_right e3 (sq_nonneg y)
      calc 256 * y ^ 2 ≤ y ^ 8 * y ^ 2 := this
        _ = y ^ 10 := by ring
    have e6 : y ^ 11 * (1 / 2) ≤ y ^ 11 * ‖zeta1 c‖ :=
      mul_le_mul_of_nonneg_left hfcl (by positivity)
    nlinarith
  have hlog : Real.log (13 * (|t| + 5) ^ 2 / ‖zeta1 c‖) ≤ 11 * Real.log y := by
    rw [show (11 : ℝ) * Real.log y = Real.log (y ^ 11) by rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by positivity) hq
  calc Real.log (13 * (|t| + 5) ^ 2 / ‖zeta1 c‖) / Real.log ((19 / 10) / (37 / 20))
      ≤ 11 * Real.log y / Real.log ((19 / 10) / (37 / 20)) := div_le_div_of_nonneg_right hlog hlogq.le
    _ = 11 / Real.log ((19 / 10) / (37 / 20)) * Real.log y := by ring

end PI.ZW

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ZeroWindow.RightOne

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ZeroWindow.Assemble
section

namespace PI.ZW

theorem rightChi : RightChi := rightChi_of jensenCount

theorem rightOne : RightOne := rightOne_of jensenCount

theorem zerosWindow_of_transfer (hT : Transfer) :
    PI.LBoundRight → PI.ZetaBoundRight → PI.LInvRight → PI.ZerosWindow := by
  intro hL hZ hI
  obtain ⟨C₁, h₁⟩ := rightChi hL hI
  obtain ⟨C₂, h₂⟩ := rightOne hZ hI
  have hlog : ∀ (N : ℕ) [NeZero N] (t : ℝ), 0 ≤ Real.log (↑N * (|t| + 2)) := by
    intro N _ t
    apply Real.log_nonneg
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
    nlinarith [abs_nonneg t, mul_nonneg (sub_nonneg.mpr hN) (add_nonneg (abs_nonneg t) zero_le_two)]
  have h₁' : RightChiWith (max C₁ 1) := by
    unfold RightChiWith at h₁ ⊢
    intro N _ χ hχ t
    obtain ⟨hf, hs⟩ := h₁ N χ hχ t
    exact ⟨hf, hs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hlog N t))⟩
  have h₂' : RightOneWith (max C₂ 1) := by
    unfold RightOneWith at h₂ ⊢
    intro N _ χ hχ t
    obtain ⟨hf, hs⟩ := h₂ N χ hχ t
    exact ⟨hf, hs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hlog N t))⟩
  have hw := zerosWindowWith_of _ (rightHalf_of _ _ h₁' h₂') hT
  unfold PI.ZerosWindow
  exact ⟨_, mul_pos two_pos (lt_of_lt_of_le one_pos (le_trans (le_max_right C₁ 1) (le_max_left _ _))), hw⟩

end PI.ZW

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ZeroWindow.Assemble

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ZeroWindow.Transfer
section

noncomputable section


namespace PI.ZW
open Complex Filter Topology

open DirichletCharacter

lemma differentiable_gammaFactor_inv {N : ℕ} (χ : DirichletCharacter ℂ N) :
    Differentiable ℂ (fun s => (gammaFactor χ s)⁻¹) := by
  by_cases h : χ.Even
  · simp only [DirichletCharacter.gammaFactor, h, if_true]
    exact Complex.differentiable_Gammaℝ_inv
  · simp only [DirichletCharacter.gammaFactor, h, if_false]
    exact Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)

lemma gammaFactor_ne_zero_of_re_pos {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 0 < s.re) : gammaFactor χ s ≠ 0 := by
  by_cases h : χ.Even
  · simp only [DirichletCharacter.gammaFactor, h, if_true]
    exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · simp only [DirichletCharacter.gammaFactor, h, if_false]
    exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)

lemma isPrimitive_inv {N : ℕ} {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    χ⁻¹.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
  exact (DirichletCharacter.isPrimitive_def χ).mp hχ

lemma rootNumber_ne_zero {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    rootNumber χ ≠ 0 := by
  intro h
  have h2 := hχ.completedLFunction_one_sub (-1)
  rw [h] at h2
  simp only [mul_zero, zero_mul] at h2
  norm_num at h2
  have hne := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr (by norm_num : (2 : ℂ) ≠ 1))
    (by norm_num : (1 : ℝ) ≤ (2 : ℂ).re)
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 2 (Or.inl two_ne_zero), h2, zero_div] at hne
  exact hne rfl

lemma isOpen_strip : IsOpen {s : ℂ | 0 < s.re ∧ s.re < 1} := by
  exact (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_re).inter (isOpen_lt Complex.continuous_re (continuous_const (y := (1 : ℝ))))

theorem transfer : Transfer := by
  intro N _ χ hχ ρ h0 h1 hz
  have hχi := isPrimitive_inv hχ
  have hstrip : ∀ s : ℂ, 0 < s.re → s.re < 1 → 0 < (1 - s).re := fun s _ h => by simp; linarith
  have hfun : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ⁻¹ (1 - s) =
      ((N : ℂ) ^ (s - 1 / 2) * rootNumber χ⁻¹ * gammaFactor χ s * (gammaFactor χ⁻¹ (1 - s))⁻¹) *
        DirichletCharacter.LFunction χ s := by
    intro s hs0 hs1
    have h1s := hstrip s hs0 hs1
    have hg1 := gammaFactor_ne_zero_of_re_pos χ⁻¹ h1s
    have hg0 := gammaFactor_ne_zero_of_re_pos χ hs0
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s)
        (Or.inl fun h => by rw [h] at h1s; simp at h1s),
      hχi.completedLFunction_one_sub s, inv_inv,
      DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl fun h => by rw [h] at hs0; simp at hs0)]
    field_simp
  refine ⟨by rw [hfun ρ h0 h1, hz, mul_zero], ?_⟩
  have hρU : {s : ℂ | 0 < s.re ∧ s.re < 1} ∈ 𝓝 ρ := isOpen_strip.mem_nhds ⟨h0, h1⟩
  have hHd : DifferentiableOn ℂ (fun s : ℂ => (N : ℂ) ^ (s - 1 / 2) * rootNumber χ⁻¹ * gammaFactor χ s *
      (gammaFactor χ⁻¹ (1 - s))⁻¹) {s | 0 < s.re ∧ s.re < 1} := by
    intro s hs
    have hg0 := gammaFactor_ne_zero_of_re_pos χ hs.1
    have hdg : DifferentiableAt ℂ (gammaFactor χ) s := by
      have h := ((differentiable_gammaFactor_inv χ) s).inv (inv_ne_zero hg0)
      have e : (fun x => (gammaFactor χ x)⁻¹)⁻¹ = gammaFactor χ := funext fun x => by
        simp only [Pi.inv_apply, inv_inv]
      rwa [e] at h
    have hdg1 : DifferentiableAt ℂ (fun s => (gammaFactor χ⁻¹ (1 - s))⁻¹) s :=
      ((differentiable_gammaFactor_inv χ⁻¹) (1 - s)).comp s ((differentiableAt_const 1).sub differentiableAt_id)
    have hcp : DifferentiableAt ℂ (fun s : ℂ => (N : ℂ) ^ (s - 1 / 2)) s :=
      (differentiableAt_id.sub_const _).const_cpow (Or.inl (by exact_mod_cast NeZero.ne N))
    exact (((hcp.mul_const _).mul hdg).mul hdg1).differentiableWithinAt
  have hLd : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) {s | 0 < s.re ∧ s.re < 1} :=
    fun s hs => (DirichletCharacter.differentiableAt_LFunction χ s
      (Or.inl fun h => by rw [h] at hs; simp at hs)).differentiableWithinAt
  have hHa := hHd.analyticAt hρU
  have hLa := hLd.analyticAt hρU
  have hH0 : (N : ℂ) ^ (ρ - 1 / 2) * rootNumber χ⁻¹ * gammaFactor χ ρ * (gammaFactor χ⁻¹ (1 - ρ))⁻¹ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ (rootNumber_ne_zero hχi))
      (gammaFactor_ne_zero_of_re_pos χ h0)) (inv_ne_zero (gammaFactor_ne_zero_of_re_pos χ⁻¹ (hstrip ρ h0 h1)))
    rw [Ne, Complex.cpow_eq_zero_iff]
    simp [NeZero.ne N]
  have key : analyticOrderAt (DirichletCharacter.LFunction χ⁻¹) (1 - ρ) =
      analyticOrderAt (DirichletCharacter.LFunction χ) ρ := by
    have e1 := analyticOrderAt_comp_of_deriv_ne_zero (f := DirichletCharacter.LFunction χ⁻¹)
      (g := fun s : ℂ => 1 - s) (z₀ := ρ) (analyticAt_const.sub analyticAt_id) (by simp)
    rw [← e1]
    have e2 : (DirichletCharacter.LFunction χ⁻¹ ∘ fun s : ℂ => 1 - s) =ᶠ[𝓝 ρ]
        ((fun s : ℂ => (N : ℂ) ^ (s - 1 / 2) * rootNumber χ⁻¹ * gammaFactor χ s * (gammaFactor χ⁻¹ (1 - s))⁻¹) *
          DirichletCharacter.LFunction χ) :=
      Filter.eventually_of_mem hρU fun s hs => hfun s hs.1 hs.2
    rw [analyticOrderAt_congr e2, analyticOrderAt_mul hHa hLa, (hHa.analyticOrderAt_eq_zero).mpr hH0, zero_add]
  have e : analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ =
      analyticOrderNatAt (DirichletCharacter.LFunction χ⁻¹) (1 - ρ) := by
    simp only [analyticOrderNatAt, key]
  exact e.le

end PI.ZW

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ZeroWindow.Transfer

-- BEGIN SOURCE Formalism.PeriodIntegrals.OrbitalBoundsConclusion.ZerosWindow
section

theorem zerosWindow_of : PI.LBoundRight → PI.ZetaBoundRight → PI.LInvRight → PI.ZerosWindow :=
  fun hL hZ hI => PI.ZW.zerosWindow_of_transfer PI.ZW.transfer hL hZ hI

end
-- END SOURCE Formalism.PeriodIntegrals.OrbitalBoundsConclusion.ZerosWindow

-- BEGIN SOURCE Formalism.PeriodIntegrals.ExplicitFormula
section

noncomputable section

namespace PI

open Classical in

def psi0 {N : ℕ} (χ : DirichletCharacter ℂ N) (u : ℝ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod N)) -
    (if χ = 1 then (u : ℂ) else 0)

def ZerosBelow {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (T : ℝ) : Set ℂ :=
  {ρ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T ∧ DirichletCharacter.LFunction χ ρ = 0}

def ExplicitFormulaWith (C : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ u T : ℝ, 2 ≤ T → T ≤ u →
      (ZerosBelow χ T).Finite ∧
      ‖psi0 χ u + ∑ᶠ ρ ∈ ZerosBelow χ T,
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)‖ ≤
        C * (u * Real.log (N * u * T) ^ 2 / T + Real.log (N * u) +
          ∑ᶠ ρ ∈ ZerosBelow χ 1,
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / ‖ρ‖)

def ExplicitFormula : Prop := ∃ C : ℝ, 0 < C ∧ ExplicitFormulaWith C

end PI

end
-- END SOURCE Formalism.PeriodIntegrals.ExplicitFormula

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.GoodHeightExists
section

noncomputable section

namespace PI.EF

open Complex

section defs

variable {N : ℕ} [NeZero N]

abbrev mult (χ : DirichletCharacter ℂ N) (ρ : ℂ) : ℕ :=
  analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ

open Classical in

def eps0 (χ : DirichletCharacter ℂ N) : ℂ := if χ.Even ∧ χ ≠ 1 then 1 else 0

open Classical in

def del1 (χ : DirichletCharacter ℂ N) : ℂ := if χ = 1 then 1 else 0

def psiRaw (χ : DirichletCharacter ℂ N) (u : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod N)

def zsum (χ : DirichletCharacter ℂ N) (T u : ℝ) : ℂ :=
  ∑ᶠ ρ ∈ ZerosBelow χ T, (mult χ ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)

def S1 (χ : DirichletCharacter ℂ N) : ℝ :=
  ∑ᶠ ρ ∈ ZerosBelow χ 1, (mult χ ρ : ℝ) / ‖ρ‖

def NoOrdinate (χ : DirichletCharacter ℂ N) (T' : ℝ) : Prop :=
  ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction χ ρ = 0 → |ρ.im| ≠ T'

def GoodHeight (χ : DirichletCharacter ℂ N) (κ T' : ℝ) : Prop :=
  ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction χ ρ = 0 →
    1 / (κ * Real.log (N * T')) ≤ |(|ρ.im|) - T'|

end defs

def cLine (u : ℝ) : ℝ := 1 + 1 / Real.log u

def Err (N : ℕ) (u T : ℝ) : ℝ := u * Real.log (N * u * T) ^ 2 / T + Real.log (N * u)

def rectInt (f : ℂ → ℂ) (x₀ x₁ y₀ y₁ : ℝ) : ℂ :=
  (∫ x : ℝ in x₀..x₁, f (x + y₀ * I)) - (∫ x : ℝ in x₀..x₁, f (x + y₁ * I)) +
    I • (∫ y : ℝ in y₀..y₁, f (x₁ + y * I)) - I • ∫ y : ℝ in y₀..y₁, f (x₀ + y * I)

def rect (x₀ x₁ y₀ y₁ : ℝ) : Set ℂ := Set.Icc x₀ x₁ ×ℂ Set.Icc y₀ y₁

def perronK (y c T : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I)

def kb (T y : ℝ) : ℝ := if T * |Real.log y| ≤ 1 then 2 else 1 / (T * |Real.log y|)

def vertInt {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (u T' : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ in (-T')..T',
    (-logDeriv (DirichletCharacter.LFunction χ) ((cLine u : ℂ) + t * I)) *
      ((u : ℂ) ^ ((cLine u : ℂ) + t * I) / ((cLine u : ℂ) + t * I))

def PerronL (C : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (u T T' : ℝ), 2 ≤ T → T ≤ u → T ≤ T' → T' ≤ T + 1 →
    ‖psiRaw χ u - vertInt χ u T'‖ ≤ C * Err N u T

def ShiftBound (κ C : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ u T T' : ℝ, 2 ≤ T → T ≤ u → T ≤ T' → T' ≤ T + 1 → GoodHeight χ κ T' →
      ‖vertInt χ u T' - del1 χ * u + zsum χ T' u‖ ≤ C * (Err N u T + S1 χ)

def GoodHeightExists (κ : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T →
    ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧ GoodHeight χ κ T'

def TruncChange (C : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ u T T' : ℝ, 2 ≤ T → T ≤ u → T ≤ T' → T' ≤ T + 1 →
      ‖zsum χ T' u - zsum χ T u‖ ≤ C * Err N u T

def ZerosFinite : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → ∀ T : ℝ, (ZerosBelow χ T).Finite

def PerronKernel : Prop :=
  ∀ y c T : ℝ, 0 < y → 0 < c → 0 < T →
    ‖perronK y c T - (if 1 ≤ y then 1 else 0)‖ ≤ 2 * y ^ c ∧
    T * |Real.log y| * ‖perronK y c T - (if 1 ≤ y then 1 else 0)‖ ≤ y ^ c

def PerronSumBound (C : ℝ) : Prop :=
  ∀ u T : ℝ, 2 ≤ u → 2 ≤ T →
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n * (u / n) ^ cLine u * kb T (u / n)) ∧
    ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (u / n) ^ cLine u * kb T (u / n) ≤
      C * (u * Real.log u ^ 2 / T + Real.log u)

def PerronTrunc (C : ℝ) : Prop :=
  ∀ a : ℕ → ℂ, (∀ n, ‖a n‖ ≤ ArithmeticFunction.vonMangoldt n) → ∀ u T : ℝ, 2 ≤ u → 2 ≤ T →
    ‖(∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) - (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ in (-T)..T,
        LSeries a ((cLine u : ℂ) + t * I) *
          ((u : ℂ) ^ ((cLine u : ℂ) + t * I) / ((cLine u : ℂ) + t * I))‖ ≤
      C * (u * Real.log u ^ 2 / T + Real.log u)

def RectCauchy : Prop :=
  ∀ (x₀ x₁ y₀ y₁ : ℝ) (h : ℂ → ℂ) (w : ℂ), x₀ < w.re → w.re < x₁ → y₀ < w.im → w.im < y₁ →
    DifferentiableOn ℂ h (rect x₀ x₁ y₀ y₁) →
    rectInt (fun s => h s / (s - w)) x₀ x₁ y₀ y₁ = 2 * Real.pi * I * h w

def RectResidue : Prop :=
  ∀ (x₀ x₁ y₀ y₁ : ℝ) (H : ℂ → ℂ) (Z : Finset ℂ) (wt : ℂ → ℂ) (e : ℂ) (u : ℝ), 0 < u →
    x₀ < 0 → 0 < x₁ → y₀ < 0 → 0 < y₁ → DifferentiableOn ℂ H (rect x₀ x₁ y₀ y₁) →
    (∀ ρ ∈ Z, ρ ≠ 0 ∧ x₀ < ρ.re ∧ ρ.re < x₁ ∧ y₀ < ρ.im ∧ ρ.im < y₁) →
    rectInt (fun s => (H s + (∑ ρ ∈ Z, wt ρ / (s - ρ)) + e / s) * ((u : ℂ) ^ s / s)) x₀ x₁ y₀ y₁ =
      2 * Real.pi * I * (H 0 + (∑ ρ ∈ Z, wt ρ * (((u : ℂ) ^ ρ - 1) / ρ)) + e * Real.log u)

def ZeroLocus : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → ∀ s : ℂ, -3 / 2 ≤ s.re → s ≠ 1 →
    DirichletCharacter.LFunction χ s = 0 →
      (0 < s.re ∧ s.re < 1) ∨ (s = 0 ∧ χ.Even ∧ χ ≠ 1) ∨ (s = -1 ∧ χ.Odd)

def IsRegPart {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (x₁ T' : ℝ) (H : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ H (rect (-1 / 2) x₁ (-T') T') ∧
  ∀ s ∈ rect (-1 / 2) x₁ (-T') T', DirichletCharacter.LFunction χ s ≠ 0 → s ≠ 1 →
    logDeriv (DirichletCharacter.LFunction χ) s =
      H s + (∑ᶠ ρ ∈ ZerosBelow χ T', (mult χ ρ : ℂ) / (s - ρ)) + eps0 χ / s - del1 χ / (s - 1)

def RegularPart : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → ∀ x₁ T' : ℝ, 1 < x₁ → 0 < T' →
    NoOrdinate χ T' → ∃ H : ℂ → ℂ, IsRegPart χ x₁ T' H

def LocalAbstract : Prop :=
  ∀ r R' R : ℝ, 0 < r → r < R' → R' < R → ∃ C : ℝ, 0 < C ∧
    ∀ (f : ℂ → ℂ) (s₀ : ℂ) (M : ℝ), AnalyticOnNhd ℂ f (Metric.closedBall s₀ R) → f s₀ ≠ 0 → 0 ≤ M →
      (∀ s ∈ Metric.closedBall s₀ R, ‖f s‖ ≤ Real.exp M * ‖f s₀‖) →
      ({ρ | ρ ∈ Metric.closedBall s₀ R' ∧ f ρ = 0}).Finite ∧
      ∀ s ∈ Metric.closedBall s₀ r, f s ≠ 0 →
        ‖logDeriv f s - ∑ᶠ ρ ∈ {ρ | ρ ∈ Metric.closedBall s₀ R' ∧ f ρ = 0},
            (analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖ ≤ C * M

def LGrowth (A C : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → ∀ s : ℂ, -4 ≤ s.re → s.re ≤ 8 →
    ‖(1 + del1 χ * (s - 2)) * DirichletCharacter.LFunction χ s‖ ≤ C * (N * (|s.im| + 2)) ^ A

def LocalLemma (C : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 3 →
    DirichletCharacter.LFunction χ s ≠ 0 → s ≠ 1 →
    ‖logDeriv (DirichletCharacter.LFunction χ) s -
        (∑ᶠ ρ ∈ ZerosNear χ s.im, (mult χ ρ : ℂ) / (s - ρ)) - eps0 χ / s + del1 χ / (s - 1)‖ ≤
      C * Real.log (N * (|s.im| + 2))

def LogDerivHoriz (κ C : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → ∀ T' : ℝ, 2 ≤ T' →
    GoodHeight χ κ T' → ∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ 3 →
      ‖logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + T' * I)‖ ≤ C * Real.log (N * T') ^ 2 ∧
      ‖logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (-T' : ℝ) * I)‖ ≤ C * Real.log (N * T') ^ 2

def LogDerivLeft (C : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → ∀ t : ℝ,
    ‖logDeriv (DirichletCharacter.LFunction χ) (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤
      C * Real.log (N * (|t| + 2))

def RegAtZero (C : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → ∀ (x₁ T' : ℝ) (H : ℂ → ℂ), 1 < x₁ →
    2 ≤ T' → IsRegPart χ x₁ T' H →
      ‖(∑ᶠ ρ ∈ ZerosBelow χ T', (mult χ ρ : ℂ) / ρ) - H 0‖ ≤ C * Real.log (2 * N) + S1 χ

def ContourIdentity : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → ∀ (u T' : ℝ) (H : ℂ → ℂ), 2 ≤ u →
    2 ≤ T' → NoOrdinate χ T' → IsRegPart χ (cLine u) T' H →
      rectInt (fun s => logDeriv (DirichletCharacter.LFunction χ) s * ((u : ℂ) ^ s / s))
          (-1 / 2) (cLine u) (-T') T' =
        2 * Real.pi * I * (H 0 + zsum χ T' u - (∑ᶠ ρ ∈ ZerosBelow χ T', (mult χ ρ : ℂ) / ρ) +
          eps0 χ * Real.log u - del1 χ * (u - 1))

def SidesBound (κ C : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ u T T' : ℝ, 2 ≤ T → T ≤ u → T ≤ T' → T' ≤ T + 1 → GoodHeight χ κ T' →
      ‖rectInt (fun s => logDeriv (DirichletCharacter.LFunction χ) s * ((u : ℂ) ^ s / s))
          (-1 / 2) (cLine u) (-T') T' + 2 * Real.pi * I * vertInt χ u T'‖ ≤ C * Err N u T

end PI.EF

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.GoodHeightExists

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.ExplicitFormulaFromGluing
section

noncomputable section

namespace PI.EF

open Complex

theorem fractionFieldToGenericStalk_algebraMap_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (u : ℝ) :
    psi0 χ u = psiRaw χ u - del1 χ * u := by
  unfold psi0 psiRaw del1
  split_ifs <;> simp

theorem first_character_sum_nonneg {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : 0 ≤ S1 χ := by
  unfold S1
  exact finsum_nonneg (fun ρ => finsum_nonneg (fun _ => div_nonneg (Nat.cast_nonneg _) (norm_nonneg _)))

theorem explicitFormula_of_perron_shift (κ : ℝ) (h1 : ∃ C, 0 < C ∧ PerronL C)
    (h2 : ∃ C, 0 < C ∧ ShiftBound κ C) (h3 : GoodHeightExists κ)
    (h4 : ∃ C, 0 < C ∧ TruncChange C) (h5 : ZerosFinite) : PI.ExplicitFormula := by
  obtain ⟨C1, hC1, H1⟩ := h1
  obtain ⟨C2, hC2, H2⟩ := h2
  obtain ⟨C4, hC4, H4⟩ := h4
  refine ⟨C1 + C2 + C4, by positivity, ?_⟩
  intro N _ χ hχ u T hT hTu
  refine ⟨h5 N χ hχ T, ?_⟩
  obtain ⟨T', hT1, hT2, hg⟩ := h3 N χ hχ T hT
  have e1 := H1 N χ u T T' hT hTu hT1 hT2
  have e2 := H2 N χ hχ u T T' hT hTu hT1 hT2 hg
  have e4 := H4 N χ hχ u T T' hT hTu hT1 hT2
  have hS : 0 ≤ S1 χ := first_character_sum_nonneg χ
  have key : psi0 χ u + zsum χ T u = (psiRaw χ u - vertInt χ u T') +
      (vertInt χ u T' - del1 χ * u + zsum χ T' u) - (zsum χ T' u - zsum χ T u) := by
    rw [fractionFieldToGenericStalk_algebraMap_eq]; ring
  show ‖psi0 χ u + zsum χ T u‖ ≤ (C1 + C2 + C4) * (Err N u T + S1 χ)
  rw [key]
  calc ‖(psiRaw χ u - vertInt χ u T') + (vertInt χ u T' - del1 χ * u + zsum χ T' u) -
        (zsum χ T' u - zsum χ T u)‖
      ≤ ‖psiRaw χ u - vertInt χ u T'‖ + ‖vertInt χ u T' - del1 χ * u + zsum χ T' u‖ +
        ‖zsum χ T' u - zsum χ T u‖ := (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ C1 * Err N u T + C2 * (Err N u T + S1 χ) + C4 * Err N u T := by gcongr
    _ ≤ (C1 + C2 + C4) * (Err N u T + S1 χ) := by
        nlinarith [mul_nonneg hC1.le hS, mul_nonneg hC4.le hS]

def GluePerronTrunc : Prop :=
  PerronKernel → (∃ C, 0 < C ∧ PerronSumBound C) → ∃ C, 0 < C ∧ PerronTrunc C

def GluePerronL : Prop := (∃ C, 0 < C ∧ PerronTrunc C) → ∃ C, 0 < C ∧ PerronL C

def GlueRectResidue : Prop := RectCauchy → RectResidue

def GlueGoodHeight : Prop := PI.ZerosWindow → ∃ κ, 0 < κ ∧ GoodHeightExists κ

def GlueTruncChange : Prop := PI.ZerosWindow → ∃ C, 0 < C ∧ TruncChange C

def GlueZerosFinite : Prop := PI.ZerosWindow → ZerosFinite

def GlueLocalLemma : Prop :=
  LocalAbstract → (∃ A C, 0 < A ∧ 0 < C ∧ LGrowth A C) → ZeroLocus → PI.ZerosWindow →
    ∃ C, 0 < C ∧ LocalLemma C

def GlueHoriz : Prop :=
  PI.ZerosWindow → (∃ C, 0 < C ∧ LocalLemma C) → ZeroLocus → ∀ κ, 0 < κ → ∃ C, 0 < C ∧ LogDerivHoriz κ C

def GlueLeft : Prop :=
  PI.ZerosWindow → (∃ C, 0 < C ∧ LocalLemma C) → ZeroLocus → ∃ C, 0 < C ∧ LogDerivLeft C

def GlueRegAtZero : Prop :=
  PI.ZerosWindow → (∃ C, 0 < C ∧ LocalLemma C) → ∃ C, 0 < C ∧ RegAtZero C

def GlueContour : Prop := RectResidue → ZeroLocus → ZerosFinite → ContourIdentity

def GlueSides : Prop :=
  ∀ κ, 0 < κ → (∃ C, 0 < C ∧ LogDerivHoriz κ C) → (∃ C, 0 < C ∧ LogDerivLeft C) →
    ∃ C, 0 < C ∧ SidesBound κ C

def GlueShift : Prop :=
  ∀ κ, 0 < κ → RegularPart → ContourIdentity → (∃ C, 0 < C ∧ SidesBound κ C) →
    (∃ C, 0 < C ∧ RegAtZero C) → ∃ C, 0 < C ∧ ShiftBound κ C

theorem explicitFormula_of_leaves

    (hK : PerronKernel) (hPS : ∃ C, 0 < C ∧ PerronSumBound C) (hRC : RectCauchy)
    (hZL : ZeroLocus) (hRP : RegularPart) (hZW : PI.ZerosWindow) (hLA : LocalAbstract)
    (hG : ∃ A C, 0 < A ∧ 0 < C ∧ LGrowth A C)

    (g1 : GluePerronTrunc) (g2 : GluePerronL) (g3 : GlueRectResidue) (g4 : GlueGoodHeight)
    (g5 : GlueTruncChange) (g6 : GlueZerosFinite) (g7 : GlueLocalLemma) (g8 : GlueHoriz)
    (g9 : GlueLeft) (g10 : GlueRegAtZero) (g11 : GlueContour) (g12 : GlueSides) (g13 : GlueShift) :
    PI.ExplicitFormula := by
  obtain ⟨κ, hκ, hGood⟩ := g4 hZW
  have hLL := g7 hLA hG hZL hZW
  have hZF := g6 hZW
  exact explicitFormula_of_perron_shift κ (g2 (g1 hK hPS))
    (g13 κ hκ hRP (g11 (g3 hRC) hZL hZF) (g12 κ hκ (g8 hZW hLL hZL κ hκ) (g9 hZW hLL hZL)) (g10 hZW hLL))
    hGood (g5 hZW) hZF

end PI.EF

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.ExplicitFormulaFromGluing

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.GoodHeight
section

noncomputable section

namespace PI.EF

open DirichletCharacter

theorem exists_far_point (S : Finset ℝ) (a : ℝ) :
    ∃ x ∈ Set.Icc a (a + 1), ∀ y ∈ S, 1 / (2 * ((S.card : ℝ) + 1)) ≤ |x - y| := by
  by_contra hcon
  push_neg at hcon
  have hK : (0 : ℝ) < (S.card : ℝ) + 1 := by positivity
  have hpt : ∀ i ∈ Finset.range (S.card + 2), a + (i : ℝ) / ((S.card : ℝ) + 1) ∈ Set.Icc a (a + 1) := by
    intro i hi
    have hi' : (i : ℝ) ≤ (S.card : ℝ) + 1 := by
      have := Finset.mem_range.1 hi
      exact_mod_cast Nat.lt_succ_iff.1 this
    constructor
    · have : 0 ≤ (i : ℝ) / ((S.card : ℝ) + 1) := by positivity
      linarith
    · have : (i : ℝ) / ((S.card : ℝ) + 1) ≤ 1 := (div_le_one hK).2 hi'
      linarith
  have hex : ∀ i ∈ Finset.range (S.card + 2), ∃ y ∈ S,
      |a + (i : ℝ) / ((S.card : ℝ) + 1) - y| < 1 / (2 * ((S.card : ℝ) + 1)) :=
    fun i hi => hcon _ (hpt i hi)
  choose! g hgS hgd using hex
  obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (S.card + 2)) (t := S) (by simp) (fun i hi => hgS i hi)
  have h1 := hgd i hi
  have h2 := hgd j hj
  rw [heq] at h1
  have hlt : |(a + (i : ℝ) / ((S.card : ℝ) + 1)) - (a + (j : ℝ) / ((S.card : ℝ) + 1))| <
      1 / ((S.card : ℝ) + 1) := by
    have htri := abs_sub_le (a + (i : ℝ) / ((S.card : ℝ) + 1)) (g j) (a + (j : ℝ) / ((S.card : ℝ) + 1))
    rw [abs_sub_comm (g j)] at htri
    have e : 1 / (2 * ((S.card : ℝ) + 1)) + 1 / (2 * ((S.card : ℝ) + 1)) = 1 / ((S.card : ℝ) + 1) := by
      field_simp
      ring
    linarith
  have hge : 1 / ((S.card : ℝ) + 1) ≤
      |(a + (i : ℝ) / ((S.card : ℝ) + 1)) - (a + (j : ℝ) / ((S.card : ℝ) + 1))| := by
    rw [show (a + (i : ℝ) / ((S.card : ℝ) + 1)) - (a + (j : ℝ) / ((S.card : ℝ) + 1)) =
      ((i : ℝ) - j) / ((S.card : ℝ) + 1) by ring, abs_div, abs_of_pos hK]
    apply div_le_div_of_nonneg_right _ hK.le
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      exact le_abs.2 (Or.inr (by linarith))
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      exact le_abs.2 (Or.inl (by linarith))
  linarith

theorem analyticOnNhd_LFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    AnalyticOnNhd ℂ (LFunction χ) {(1 : ℂ)}ᶜ := by
  exact DifferentiableOn.analyticOnNhd
    (fun z hz => (differentiableAt_LFunction χ z (Or.inl hz)).differentiableWithinAt)
    isOpen_compl_singleton

theorem analyticAt_LFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ (LFunction χ) s := by
  exact analyticOnNhd_LFunction χ s hs

theorem analyticOrderAt_LFunction_ne_top {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : s ≠ 1) : analyticOrderAt (LFunction χ) s ≠ ⊤ := by
  intro htop
  rw [analyticOrderAt_eq_top] at htop
  have hconn : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 1).isPreconnected
  have hz := (analyticOnNhd_LFunction χ).eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hs htop
  have h2 := hz (show (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) by norm_num)
  exact LFunction_ne_zero_of_one_le_re χ (Or.inr (by norm_num)) (by norm_num) h2

theorem one_le_mult {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : s ≠ 1) (h0 : LFunction χ s = 0) : 1 ≤ analyticOrderNatAt (LFunction χ) s := by
  have hne := analyticOrderAt_LFunction_ne_top χ hs
  have h0' : analyticOrderAt (LFunction χ) s ≠ 0 := by
    rw [Ne, (analyticAt_LFunction χ hs).analyticOrderAt_eq_zero]
    exact not_not.2 h0
  have hn : analyticOrderNatAt (LFunction χ) s ≠ 0 := by
    intro h
    apply h0'
    rw [← Nat.cast_analyticOrderNatAt hne, h]
    rfl
  omega

def wsum {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (t : ℝ) : ℝ :=
  ∑ᶠ ρ ∈ ZerosNear χ t, (mult χ ρ : ℝ)

theorem ne_one_of_re_lt {ρ : ℂ} (h : ρ.re < 1) : ρ ≠ 1 := by
  rintro rfl
  simp at h

theorem wsum_le {C : ℝ} (hC0 : 0 ≤ C) (hC : ZerosWindowWith C) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) {T t : ℝ} (_hT : 0 ≤ T) (ht : |t| ≤ T + 1) :
    wsum χ t ≤ C * Real.log (N * (T + 3)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  unfold wsum
  refine le_trans (hC N χ hχ t).2 ?_
  apply mul_le_mul_of_nonneg_left _ hC0
  apply Real.log_le_log (by positivity)
  apply mul_le_mul_of_nonneg_left _ hNpos.le
  linarith

theorem sum_mult_le_of_subset {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {t1 t2 : ℝ}
    (h1 : (ZerosNear χ t1).Finite) (h2 : (ZerosNear χ t2).Finite) (B : Finset ℂ)
    (hB : (B : Set ℂ) ⊆ ZerosNear χ t1 ∪ ZerosNear χ t2) :
    ∑ ρ ∈ B, (mult χ ρ : ℝ) ≤ wsum χ t1 + wsum χ t2 := by
  classical
  unfold wsum
  rw [finsum_mem_eq_finite_toFinset_sum _ h1, finsum_mem_eq_finite_toFinset_sum _ h2]
  have hsub : B ⊆ h1.toFinset ∪ h2.toFinset := by
    intro x hx
    have := hB (Finset.mem_coe.2 hx)
    simp only [Finset.mem_union, Set.Finite.mem_toFinset]
    exact this
  calc ∑ ρ ∈ B, (mult χ ρ : ℝ) ≤ ∑ ρ ∈ h1.toFinset ∪ h2.toFinset, (mult χ ρ : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)

theorem card_le_sum_mult {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (B : Finset ℂ)
    (hB : ∀ ρ ∈ B, ρ.re < 1 ∧ LFunction χ ρ = 0) :
    (B.card : ℝ) ≤ ∑ ρ ∈ B, (mult χ ρ : ℝ) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro ρ hρ
  obtain ⟨h1, h0⟩ := hB ρ hρ
  exact_mod_cast one_le_mult χ (ne_one_of_re_lt h1) h0

theorem zerosBelow_finite {C : ℝ} (hC : ZerosWindowWith C) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) (T : ℝ) : (ZerosBelow χ T).Finite := by
  refine Set.Finite.subset (Set.Finite.biUnion (Finset.Icc (-⌈T⌉) ⌈T⌉).finite_toSet
    (fun n _ => (hC N χ hχ (n : ℝ)).1)) ?_
  intro ρ hρ
  obtain ⟨h0, h1, him, hL⟩ := hρ
  have hb := abs_lt.1 him
  refine Set.mem_biUnion (x := ⌊ρ.im⌋) (Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨?_, ?_⟩))
    ⟨h0, h1, ?_, hL⟩
  · have h := Int.floor_mono hb.1.le
    rw [Int.floor_neg] at h
    exact h
  · exact (Int.floor_mono hb.2.le).trans (Int.floor_le_ceil T)
  · rw [abs_le]
    constructor <;> linarith [Int.floor_le ρ.im, Int.sub_one_lt_floor ρ.im]

theorem mem_window_of_abs {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {ρ : ℂ} {t : ℝ}
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hL : LFunction χ ρ = 0) (h : |(|ρ.im|) - t| ≤ 1) :
    ρ ∈ ZerosNear χ t ∪ ZerosNear χ (-t) := by
  rcases le_or_gt 0 ρ.im with hi | hi
  · left
    refine ⟨h0, h1, ?_, hL⟩
    rwa [abs_of_nonneg hi] at h
  · right
    refine ⟨h0, h1, ?_, hL⟩
    rw [abs_of_neg hi] at h
    rw [show ρ.im - -t = -(-ρ.im - t) by ring, abs_neg]
    exact h

theorem exists_good_height {C : ℝ} (hC0 : 0 ≤ C) (hC : ZerosWindowWith C) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) {T : ℝ} (hT : 0 ≤ T) :
    ∃ T' ∈ Set.Icc T (T + 1), ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → LFunction χ ρ = 0 →
      1 / (2 * (2 * C * Real.log (N * (T + 3)) + 1)) ≤ |(|ρ.im|) - T'| := by
  have hf1 := (hC N χ hχ (T + 1 / 2)).1
  have hf2 := (hC N χ hχ (-(T + 1 / 2))).1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hlog : 0 ≤ Real.log (N * (T + 3)) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hN1 (by linarith))
  have hK0 : 0 ≤ 2 * C * Real.log (N * (T + 3)) := mul_nonneg (mul_nonneg (by norm_num) hC0) hlog
  have hcardS : (((hf1.union hf2).toFinset.image (fun ρ : ℂ => |ρ.im|)).card : ℝ) ≤
      2 * C * Real.log (N * (T + 3)) := by
    calc (((hf1.union hf2).toFinset.image (fun ρ : ℂ => |ρ.im|)).card : ℝ)
        ≤ ((hf1.union hf2).toFinset.card : ℝ) := by exact_mod_cast Finset.card_image_le
      _ ≤ ∑ ρ ∈ (hf1.union hf2).toFinset, (mult χ ρ : ℝ) :=
          card_le_sum_mult χ _ (fun ρ hρ => by
            rw [Set.Finite.mem_toFinset] at hρ
            rcases hρ with h | h
            · exact ⟨h.2.1, h.2.2.2⟩
            · exact ⟨h.2.1, h.2.2.2⟩)
      _ ≤ wsum χ (T + 1 / 2) + wsum χ (-(T + 1 / 2)) :=
          sum_mult_le_of_subset χ hf1 hf2 _ (by
            intro x hx
            simpa using hx)
      _ ≤ C * Real.log (N * (T + 3)) + C * Real.log (N * (T + 3)) :=
          add_le_add
            (wsum_le hC0 hC χ hχ hT (by rw [abs_of_nonneg (by linarith)]; linarith))
            (wsum_le hC0 hC χ hχ hT (by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith))
      _ = 2 * C * Real.log (N * (T + 3)) := by ring
  obtain ⟨x, hx, hfar⟩ := exists_far_point ((hf1.union hf2).toFinset.image (fun ρ : ℂ => |ρ.im|)) T
  refine ⟨x, hx, fun ρ h0 h1 hL => ?_⟩
  have hmono : 1 / (2 * (2 * C * Real.log (N * (T + 3)) + 1)) ≤
      1 / (2 * ((((hf1.union hf2).toFinset.image (fun ρ : ℂ => |ρ.im|)).card : ℝ) + 1)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  by_cases hw : |(|ρ.im|) - (T + 1 / 2)| ≤ 1
  · have hρB : ρ ∈ (hf1.union hf2).toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact mem_window_of_abs χ h0 h1 hL hw
    have h3 := hfar (|ρ.im|) (Finset.mem_image_of_mem _ hρB)
    rw [abs_sub_comm] at h3
    linarith
  · push_neg at hw
    have hx' : |x - (T + 1 / 2)| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]
    have htri := abs_sub_le (|ρ.im|) x (T + 1 / 2)
    have h3 : 1 / (2 * (2 * C * Real.log (N * (T + 3)) + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith

theorem trunc_change {C : ℝ} (hC0 : 0 ≤ C) (hC : ZerosWindowWith C) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) {T T' u : ℝ} (hT : 0 < T)
    (hT' : T' ∈ Set.Icc T (T + 1)) (hu : 1 ≤ u) :
    ‖(∑ᶠ ρ ∈ ZerosBelow χ T', (mult χ ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)) -
        ∑ᶠ ρ ∈ ZerosBelow χ T, (mult χ ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)‖ ≤
      2 * C * Real.log (N * (T + 3)) * (u / T) := by
  classical
  have hF' := zerosBelow_finite hC χ hχ T'
  have hF := zerosBelow_finite hC χ hχ T
  rw [finsum_mem_eq_finite_toFinset_sum _ hF', finsum_mem_eq_finite_toFinset_sum _ hF]
  have hsub : hF.toFinset ⊆ hF'.toFinset := by
    intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ ⊢
    obtain ⟨a, b, c, d⟩ := hρ
    exact ⟨a, b, lt_of_lt_of_le c hT'.1, d⟩
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  have hD : ∀ ρ ∈ hF'.toFinset \ hF.toFinset, 0 < ρ.re ∧ ρ.re < 1 ∧ T ≤ |ρ.im| ∧
      |ρ.im| ≤ T + 1 ∧ LFunction χ ρ = 0 := by
    intro ρ hρ
    rw [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hρ
    obtain ⟨⟨a, b, c, d⟩, hn⟩ := hρ
    refine ⟨a, b, ?_, by linarith [hT'.2], d⟩
    by_contra hlt
    push_neg at hlt
    exact hn ⟨a, b, hlt, d⟩
  have hsumm : ∑ ρ ∈ hF'.toFinset \ hF.toFinset, (mult χ ρ : ℝ) ≤
      2 * C * Real.log (N * (T + 3)) := by
    have hf1 := (hC N χ hχ (T + 1 / 2)).1
    have hf2 := (hC N χ hχ (-(T + 1 / 2))).1
    calc ∑ ρ ∈ hF'.toFinset \ hF.toFinset, (mult χ ρ : ℝ)
        ≤ wsum χ (T + 1 / 2) + wsum χ (-(T + 1 / 2)) :=
          sum_mult_le_of_subset χ hf1 hf2 _ (fun ρ hρ => by
            obtain ⟨a, b, c, d, e⟩ := hD ρ hρ
            exact mem_window_of_abs χ a b e (by rw [abs_le]; constructor <;> linarith))
      _ ≤ C * Real.log (N * (T + 3)) + C * Real.log (N * (T + 3)) :=
          add_le_add
            (wsum_le hC0 hC χ hχ hT.le (by rw [abs_of_pos (by linarith)]; linarith))
            (wsum_le hC0 hC χ hχ hT.le (by rw [abs_neg, abs_of_pos (by linarith)]; linarith))
      _ = 2 * C * Real.log (N * (T + 3)) := by ring
  have hu0 : (0 : ℝ) < u := by linarith
  have hterm : ∀ ρ ∈ hF'.toFinset \ hF.toFinset,
      ‖(mult χ ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)‖ ≤ (mult χ ρ : ℝ) * (u / T) := by
    intro ρ hρ
    obtain ⟨a, b, c, d, e⟩ := hD ρ hρ
    have hρn : T ≤ ‖ρ‖ := c.trans (Complex.abs_im_le_norm ρ)
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply div_le_div₀ hu0.le _ hT hρn
    calc u ^ ρ.re ≤ u ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu b.le
      _ = u := Real.rpow_one u
  calc ‖∑ ρ ∈ hF'.toFinset \ hF.toFinset, (mult χ ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)‖
      ≤ ∑ ρ ∈ hF'.toFinset \ hF.toFinset, ‖(mult χ ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)‖ := norm_sum_le _ _
    _ ≤ ∑ ρ ∈ hF'.toFinset \ hF.toFinset, (mult χ ρ : ℝ) * (u / T) := Finset.sum_le_sum hterm
    _ = (∑ ρ ∈ hF'.toFinset \ hF.toFinset, (mult χ ρ : ℝ)) * (u / T) := by rw [Finset.sum_mul]
    _ ≤ 2 * C * Real.log (N * (T + 3)) * (u / T) :=
        mul_le_mul_of_nonneg_right hsumm (div_nonneg hu0.le hT.le)

theorem four_mul_le_cube {x : ℝ} (hx : 2 ≤ x) : 4 * x ≤ x ^ 3 := by
  have h4 : 4 ≤ x ^ 2 := by nlinarith
  nlinarith

theorem goodHeightExists_of {C : ℝ} (hC0 : 0 ≤ C) (hC : ZerosWindowWith C) :
    GoodHeightExists (12 * C + 4) := by
  intro N _ χ hχ T hT
  obtain ⟨T', hT', hgood⟩ := exists_good_height hC0 hC χ hχ (by linarith : (0 : ℝ) ≤ T)
  refine ⟨T', hT'.1, hT'.2, fun ρ h0 h1 hL => le_trans ?_ (hgood ρ h0 h1 hL)⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hT2 : 2 ≤ T' := le_trans hT hT'.1
  have hNT : 2 ≤ (N : ℝ) * T' := by nlinarith
  have hL' : 1 / 2 ≤ Real.log (N * T') := by
    have := Real.log_le_log (by norm_num) hNT
    linarith [Real.log_two_gt_d9]
  have hpos3 : (0 : ℝ) < N * (T + 3) := mul_pos (by linarith) (by linarith)
  have hL : Real.log (N * (T + 3)) ≤ 3 * Real.log (N * T') := by
    have hle : (N : ℝ) * (T + 3) ≤ (N * T') ^ 3 := by
      have h4 := four_mul_le_cube hT2
      have hN3 : (N : ℝ) ≤ N ^ 3 := le_self_pow₀ hN1 (by norm_num)
      calc (N : ℝ) * (T + 3) ≤ N * (4 * T') :=
            mul_le_mul_of_nonneg_left (by linarith [hT'.1]) (by linarith)
        _ ≤ N * T' ^ 3 := mul_le_mul_of_nonneg_left h4 (by linarith)
        _ ≤ N ^ 3 * T' ^ 3 := mul_le_mul_of_nonneg_right hN3 (by positivity)
        _ = (N * T') ^ 3 := by ring
    calc Real.log (N * (T + 3)) ≤ Real.log ((N * T') ^ 3) := Real.log_le_log hpos3 hle
      _ = 3 * Real.log (N * T') := by rw [Real.log_pow]; norm_num
  have hlogpos : 0 ≤ Real.log (N * (T + 3)) := Real.log_nonneg (by nlinarith)
  have hCL := mul_nonneg hC0 hlogpos
  have h1 : C * Real.log (N * (T + 3)) ≤ C * (3 * Real.log (N * T')) :=
    mul_le_mul_of_nonneg_left hL hC0
  apply one_div_le_one_div_of_le (by nlinarith)
  nlinarith

theorem truncChange_of {C : ℝ} (hC0 : 0 ≤ C) (hC : ZerosWindowWith C) : TruncChange (4 * C) := by
  intro N _ χ hχ u T T' hT hTu hTT' hT'
  have hmain := trunc_change hC0 hC χ hχ (by linarith : (0 : ℝ) < T) ⟨hTT', hT'⟩
    (by linarith : (1 : ℝ) ≤ u)
  unfold zsum
  refine le_trans hmain ?_
  unfold Err
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hT0 : 0 < T := by linarith
  have huT4 : (4 : ℝ) ≤ u * T := by nlinarith
  have hNuT : 4 ≤ (N : ℝ) * u * T := by
    have h := mul_le_mul_of_nonneg_right hN1 (by linarith : (0 : ℝ) ≤ u * T)
    have e : (N : ℝ) * u * T = N * (u * T) := by ring
    rw [e]
    linarith
  have hL2 : 1 ≤ Real.log (N * u * T) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hLle : Real.log (N * (T + 3)) ≤ 2 * Real.log (N * u * T) := by
    have hT2 : 4 ≤ T ^ 2 := by nlinarith
    have hA : T + 3 ≤ T ^ 2 * T ^ 2 := by nlinarith
    have hB : T ^ 2 ≤ u ^ 2 := by nlinarith
    have hC' : (N : ℝ) ≤ N ^ 2 := by nlinarith
    have hle : (N : ℝ) * (T + 3) ≤ (N * u * T) ^ 2 := by
      calc (N : ℝ) * (T + 3) ≤ N * (T ^ 2 * T ^ 2) := mul_le_mul_of_nonneg_left hA (by linarith)
        _ ≤ N ^ 2 * (u ^ 2 * T ^ 2) :=
            mul_le_mul hC' (mul_le_mul_of_nonneg_right hB (by positivity)) (by positivity)
              (by positivity)
        _ = (N * u * T) ^ 2 := by ring
    calc Real.log (N * (T + 3)) ≤ Real.log ((N * u * T) ^ 2) :=
          Real.log_le_log (mul_pos (by linarith) (by linarith)) hle
      _ = 2 * Real.log (N * u * T) := by rw [Real.log_pow]; norm_num
  have hlogNu : 0 ≤ Real.log (N * u) := Real.log_nonneg (by nlinarith)
  have huT : 0 ≤ u / T := div_nonneg (by linarith) hT0.le
  have h1 : Real.log (N * (T + 3)) ≤ 2 * Real.log (N * u * T) ^ 2 := by nlinarith
  have h2 : 2 * C * Real.log (N * (T + 3)) * (u / T) ≤
      4 * C * (u * Real.log (N * u * T) ^ 2 / T) := by
    have e : u * Real.log (N * u * T) ^ 2 / T = Real.log (N * u * T) ^ 2 * (u / T) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hC0) huT)
    nlinarith
  have h3 : 4 * C * (u * Real.log (N * u * T) ^ 2 / T) ≤
      4 * C * (u * Real.log (N * u * T) ^ 2 / T + Real.log (N * u)) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hlogNu) (by linarith)
  linarith

end PI.EF

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.GoodHeight

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.RectInv
section

namespace PI.EF.PK

open Complex MeasureTheory intervalIntegral Real

lemma vert_inv_right (c d b : ℝ) (w : ℂ) (hb : w.re < b) :
    I • ∫ y : ℝ in c..d, 1 / (((b : ℂ) + y * I) - w) =
      Complex.log (((b : ℂ) + d * I) - w) - Complex.log (((b : ℂ) + c * I) - w) := by
  have hz : ∀ y : ℝ, ((b : ℂ) + y * I - w) ∈ Complex.slitPlane := fun y => by
    rw [Complex.mem_slitPlane_iff]
    left
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    linarith
  have hne : ∀ y : ℝ, ((b : ℂ) + y * I - w) ≠ 0 := fun y => Complex.slitPlane_ne_zero (hz y)
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => Complex.log ((b : ℂ) + y * I - w))
      (I * (1 / ((b : ℂ) + y * I - w))) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => (b : ℂ) + y * I - w) I y := by
      simpa using (((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (b : ℂ)).sub_const w
    have h2 := h1.clog_real (hz y)
    convert h2 using 1
    rw [one_div, div_eq_mul_inv]
  rw [smul_eq_mul, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)]
  exact (continuous_const.mul (continuous_const.div (by fun_prop) hne)).intervalIntegrable _ _

end PI.EF.PK

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.RectInv

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.PerronKernelA
section

namespace PI.EF.PK

open Complex MeasureTheory intervalIntegral Real

noncomputable def ker (l : ℝ) (s : ℂ) : ℂ := cexp (l * s) / s

lemma norm_ker (l : ℝ) (s : ℂ) : ‖ker l s‖ = Real.exp (l * s.re) / ‖s‖ := by
  unfold ker
  rw [norm_div, Complex.norm_exp, Complex.re_ofReal_mul]

lemma integral_exp_mul (l a b : ℝ) (hl : l ≠ 0) :
    ∫ x in a..b, Real.exp (l * x) = (Real.exp (l * b) - Real.exp (l * a)) / l := by
  rw [intervalIntegral.integral_comp_mul_left Real.exp hl, integral_exp, smul_eq_mul]
  ring

lemma horiz_bound (l a b h : ℝ) (hl : l ≠ 0) (hh : h ≠ 0) (hab : a ≤ b) :
    ‖∫ x : ℝ in a..b, ker l ((x : ℂ) + h * I)‖ ≤
      (Real.exp (l * b) - Real.exp (l * a)) / l / |h| := by
  have hh' : 0 < |h| := abs_pos.2 hh
  have hpt : ∀ x : ℝ, ‖ker l ((x : ℂ) + h * I)‖ ≤ Real.exp (l * x) / |h| := by
    intro x
    rw [norm_ker]
    have hre : ((x : ℂ) + h * I).re = x := by simp
    have him : ((x : ℂ) + h * I).im = h := by simp
    rw [hre]
    have hn : |h| ≤ ‖(x : ℂ) + h * I‖ := by
      have := Complex.abs_im_le_norm ((x : ℂ) + h * I)
      rwa [him] at this
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le hh' hn
  calc ‖∫ x : ℝ in a..b, ker l ((x : ℂ) + h * I)‖ ≤ ∫ x in a..b, Real.exp (l * x) / |h| :=
        intervalIntegral.norm_integral_le_of_norm_le hab
          (Filter.Eventually.of_forall (fun x _ => hpt x))
          (by apply Continuous.intervalIntegrable; fun_prop)
    _ = (Real.exp (l * b) - Real.exp (l * a)) / l / |h| := by
        rw [intervalIntegral.integral_div, integral_exp_mul l a b hl]

lemma vert_bound (l x T : ℝ) (hx : x ≠ 0) (hT : 0 ≤ T) :
    ‖∫ t : ℝ in -T..T, ker l ((x : ℂ) + t * I)‖ ≤ Real.exp (l * x) / |x| * (2 * T) := by
  have hpt : ∀ t ∈ Set.uIoc (-T) T, ‖ker l ((x : ℂ) + t * I)‖ ≤ Real.exp (l * x) / |x| := by
    intro t _
    rw [norm_ker]
    have hre : ((x : ℂ) + t * I).re = x := by simp
    rw [hre]
    have hn : |x| ≤ ‖(x : ℂ) + t * I‖ := by
      have := Complex.abs_re_le_norm ((x : ℂ) + t * I)
      rwa [hre] at this
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (abs_pos.2 hx) hn
  have := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have e : |T - -T| = 2 * T := by
    rw [abs_of_nonneg (by linarith)]
    ring
  rw [e] at this
  exact this

lemma rectInt_eq_zero (f : ℂ → ℂ) (a b c d : ℝ)
    (H : DifferentiableOn ℂ f (Set.uIcc a b ×ℂ Set.uIcc c d)) : rectInt f a b c d = 0 := by
  unfold rectInt
  exact Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a, c⟩ ⟨b, d⟩ H

lemma far_side_small (l x U T ε : ℝ) (hlx : l * x ≤ 0) (hxU : |x| = U) (hT : 0 < T) (hε : 0 < ε)
    (hU0 : 0 < U) (hUe : 2 * T / ε ≤ U) : Real.exp (l * x) / |x| * (2 * T) ≤ ε := by
  rw [hxU]
  have h1 : Real.exp (l * x) ≤ 1 := Real.exp_le_one_iff.2 hlx
  have h2 : Real.exp (l * x) / U * (2 * T) ≤ 1 / U * (2 * T) := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    exact div_le_div_of_nonneg_right h1 hU0.le
  have h3 : 1 / U * (2 * T) ≤ ε := by
    rw [div_le_iff₀ hε] at hUe
    rw [show 1 / U * (2 * T) = 2 * T / U by ring, div_le_iff₀ hU0]
    linarith
  linarith

lemma three_sides {L B Tp R : ℂ} (h : I * L = B - Tp + I * R) : ‖L‖ ≤ ‖B‖ + ‖Tp‖ + ‖R‖ := by
  have h1 : ‖L‖ = ‖I * L‖ := by rw [norm_mul, Complex.norm_I, one_mul]
  rw [h1, h]
  calc ‖B - Tp + I * R‖ ≤ ‖B - Tp‖ + ‖I * R‖ := norm_add_le _ _
    _ ≤ ‖B‖ + ‖Tp‖ + ‖R‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
      linarith [norm_sub_le B Tp]

lemma line_bound_neg (l c T : ℝ) (hl : l < 0) (hc : 0 < c) (hT : 0 < T) :
    ‖∫ t : ℝ in -T..T, ker l ((c : ℂ) + t * I)‖ ≤ 2 * (Real.exp (l * c) / (-l) / T) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  set U := max (c + 1) (2 * T / ε) with hU
  have hcU : c < U := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hU0 : 0 < U := by linarith
  have hUe : 2 * T / ε ≤ U := le_max_right _ _
  have hdiff : DifferentiableOn ℂ (ker l) (Set.uIcc c U ×ℂ Set.uIcc (-T) T) := by
    intro z hz
    have hzre : z.re ∈ Set.uIcc c U := hz.1
    rw [Set.uIcc_of_le hcU.le] at hzre
    have hz0 : z ≠ 0 := by
      intro h
      have h1 : c ≤ z.re := hzre.1
      rw [h, Complex.zero_re] at h1
      linarith
    apply DifferentiableAt.differentiableWithinAt
    unfold ker
    exact DifferentiableAt.div (by fun_prop) differentiableAt_id hz0
  have hrect := rectInt_eq_zero (ker l) c U (-T) T hdiff
  unfold rectInt at hrect
  rw [smul_eq_mul, smul_eq_mul] at hrect
  have hB := horiz_bound l c U (-T) hl.ne (by linarith) hcU.le
  have hTp := horiz_bound l c U T hl.ne hT.ne' hcU.le
  rw [abs_neg, abs_of_pos hT] at hB
  rw [abs_of_pos hT] at hTp
  have hR := (vert_bound l U T hU0.ne' hT.le).trans
    (far_side_small l U U T ε (mul_neg_of_neg_of_pos hl hU0).le (abs_of_pos hU0) hT hε hU0 hUe)
  have hL : I * (∫ t : ℝ in -T..T, ker l ((c : ℂ) + t * I)) =
      (∫ x : ℝ in c..U, ker l ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) - (∫ x : ℝ in c..U, ker l ((x : ℂ) + T * I))
        + I * ∫ t : ℝ in -T..T, ker l ((U : ℂ) + t * I) := by
    linear_combination -1 * hrect
  have h3 := three_sides hL
  have hmono : (Real.exp (l * U) - Real.exp (l * c)) / l / T ≤ Real.exp (l * c) / (-l) / T := by
    rw [show (Real.exp (l * U) - Real.exp (l * c)) / l = (Real.exp (l * c) - Real.exp (l * U)) / (-l) by ring]
    apply div_le_div_of_nonneg_right _ hT.le
    apply div_le_div_of_nonneg_right _ (by linarith)
    linarith [Real.exp_pos (l * U)]
  linarith

noncomputable def gl (l : ℝ) : ℂ → ℂ := dslope (fun s : ℂ => cexp (l * s)) 0

lemma gl_differentiable (l : ℝ) : Differentiable ℂ (gl l) := by
  unfold gl
  have h : DifferentiableOn ℂ (fun s : ℂ => cexp (↑l * s)) Set.univ :=
    (by fun_prop : Differentiable ℂ (fun s : ℂ => cexp (↑l * s))).differentiableOn
  have := (Complex.differentiableOn_dslope (s := Set.univ) (c := 0) Filter.univ_mem).2 h
  exact differentiableOn_univ.1 this

lemma ker_eq (l : ℝ) {s : ℂ} (hs : s ≠ 0) : ker l s = gl l s + 1 / (s - 0) := by
  unfold gl ker
  rw [dslope_of_ne _ hs, slope_def_field]
  simp only [mul_zero, Complex.exp_zero, sub_zero]
  ring

lemma side_split (l : ℝ) (γ : ℝ → ℂ) (hγ : Continuous γ) (h0 : ∀ t, γ t ≠ 0) (p q : ℝ) :
    ∫ t in p..q, ker l (γ t) = (∫ t in p..q, gl l (γ t)) + ∫ t in p..q, 1 / (γ t - 0) := by
  have hpt : ∀ t, ker l (γ t) = gl l (γ t) + 1 / (γ t - 0) := fun t => ker_eq l (h0 t)
  simp_rw [hpt]
  apply intervalIntegral.integral_add
  · apply Continuous.intervalIntegrable
    exact (gl_differentiable l).continuous.comp hγ
  · apply Continuous.intervalIntegrable
    exact continuous_const.div (hγ.sub continuous_const) (fun t => by simpa using h0 t)

lemma rectInt_ker (l a b c d : ℝ) (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d) :
    rectInt (ker l) a b c d = 2 * π * I := by
  have hbot : ∀ x : ℝ, (x : ℂ) + c * I ≠ 0 := by
    intro x h
    have := congrArg Complex.im h
    simp at this <;> linarith
  have htop : ∀ x : ℝ, (x : ℂ) + d * I ≠ 0 := by
    intro x h
    have := congrArg Complex.im h
    simp at this <;> linarith
  have hright : ∀ y : ℝ, (b : ℂ) + y * I ≠ 0 := by
    intro y h
    have := congrArg Complex.re h
    simp at this <;> linarith
  have hleft : ∀ y : ℝ, (a : ℂ) + y * I ≠ 0 := by
    intro y h
    have := congrArg Complex.re h
    simp at this <;> linarith
  have ftc : ∀ (G : ℂ → ℂ) (γ : ℝ → ℂ) (v : ℂ) (p q : ℝ), (∀ t, HasDerivAt γ v t) → Continuous γ →
      (∀ t, γ t ≠ 0) → (∀ t ∈ Set.uIcc p q, HasDerivAt G (1 / γ t) (γ t)) →
      ∫ t in p..q, v * (1 / (γ t - 0)) = G (γ q) - G (γ p) := by
    intro G γ v p q hγd hγc hne hG
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => G (γ t))
    · intro t ht
      beta_reduce
      have := (hG t ht).comp t (hγd t)
      rw [sub_zero, mul_comm]
      exact this
    · apply Continuous.intervalIntegrable
      exact continuous_const.mul (continuous_const.div (hγc.sub continuous_const) (fun t => by simpa using hne t))
  have hdx : ∀ (w : ℂ) (t : ℝ), HasDerivAt (fun x : ℝ => (x : ℂ) + w) 1 t := fun w t => by
    simpa using ((hasDerivAt_id (t : ℂ)).add_const w).comp_ofReal
  have hdy : ∀ (w : ℂ) (t : ℝ), HasDerivAt (fun y : ℝ => w + (y : ℂ) * I) I t := fun w t => by
    simpa using (((hasDerivAt_id (t : ℂ)).mul_const I).const_add w).comp_ofReal
  have B1 : (∫ x in a..b, 1 / (((x : ℂ) + c * I) - 0)) = Complex.log (b + c * I) - Complex.log (a + c * I) := by
    have := ftc Complex.log (fun x : ℝ => (x : ℂ) + c * I) 1 a b (hdx _) (by fun_prop) hbot
      (fun t _ => by
        rw [one_div]
        exact Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.2 (Or.inr (by simpa using hc.ne))))
    simp only [one_mul] at this
    exact this
  have B2 : (∫ x in a..b, 1 / (((x : ℂ) + d * I) - 0)) = Complex.log (b + d * I) - Complex.log (a + d * I) := by
    have := ftc Complex.log (fun x : ℝ => (x : ℂ) + d * I) 1 a b (hdx _) (by fun_prop) htop
      (fun t _ => by
        rw [one_div]
        exact Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.2 (Or.inr (by simpa using hd.ne'))))
    simp only [one_mul] at this
    exact this
  have B3 : I * (∫ y in c..d, 1 / (((b : ℂ) + y * I) - 0)) = Complex.log (b + d * I) - Complex.log (b + c * I) := by
    rw [← intervalIntegral.integral_const_mul]
    exact ftc Complex.log (fun y : ℝ => (b : ℂ) + y * I) I c d (hdy _) (by fun_prop) hright
      (fun t _ => by
        rw [one_div]
        exact Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using hb))))
  have B4 : I * (∫ y in c..d, 1 / (((a : ℂ) + y * I) - 0)) =
      Complex.log (-((a : ℂ) + d * I)) - Complex.log (-((a : ℂ) + c * I)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact ftc (fun z => Complex.log (-z)) (fun y : ℝ => (a : ℂ) + y * I) I c d (hdy _) (by fun_prop) hleft
      (fun t _ => by
        have hm : -((a : ℂ) + t * I) ∈ Complex.slitPlane :=
          Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using ha))
        convert (Complex.hasDerivAt_log hm).comp ((a : ℂ) + t * I) (hasDerivAt_neg ((a : ℂ) + t * I)) using 1
        all_goals (try rfl)
        all_goals (rw [one_div, inv_neg]; ring))
  have hz : ∀ z : ℂ, Complex.log z - Complex.log (-z) = ((Complex.arg z : ℂ) - (Complex.arg (-z) : ℂ)) * I := by
    intro z
    simp only [Complex.log, norm_neg]
    ring
  have e1 := hz ((a : ℂ) + d * I)
  have e2 := hz ((a : ℂ) + c * I)
  rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by simpa using hd)] at e1
  rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg (by simpa using hc)] at e2
  push_cast at e1 e2
  have hinv : (∫ x in a..b, 1 / (((x : ℂ) + c * I) - 0)) - (∫ x in a..b, 1 / (((x : ℂ) + d * I) - 0))
      + I * (∫ y in c..d, 1 / (((b : ℂ) + y * I) - 0)) - I * (∫ y in c..d, 1 / (((a : ℂ) + y * I) - 0))
      = 2 * π * I := by
    rw [B1, B2, B3, B4]
    linear_combination e1 - e2
  have s1 := side_split l (fun x : ℝ => (x : ℂ) + c * I) (by fun_prop) hbot a b
  have s2 := side_split l (fun x : ℝ => (x : ℂ) + d * I) (by fun_prop) htop a b
  have s3 := side_split l (fun y : ℝ => (b : ℂ) + y * I) (by fun_prop) hright c d
  have s4 := side_split l (fun y : ℝ => (a : ℂ) + y * I) (by fun_prop) hleft c d
  beta_reduce at s1 s2 s3 s4
  have hg := rectInt_eq_zero (gl l) a b c d (gl_differentiable l).differentiableOn
  unfold rectInt at hg ⊢
  simp only [smul_eq_mul] at hg ⊢
  rw [s1, s2, s3, s4]
  linear_combination hg + hinv

lemma line_bound_pos (l c T : ℝ) (hl : 0 < l) (hc : 0 < c) (hT : 0 < T) :
    ‖(∫ t : ℝ in -T..T, ker l ((c : ℂ) + t * I)) - 2 * π‖ ≤ 2 * (Real.exp (l * c) / l / T) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  set U := max 1 (2 * T / ε) with hU
  have hU0 : 0 < U := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hUe : 2 * T / ε ≤ U := le_max_right _ _
  have hrect := rectInt_ker l (-U) c (-T) T (by linarith) hc (by linarith) hT
  unfold rectInt at hrect
  rw [smul_eq_mul, smul_eq_mul] at hrect
  have hB := horiz_bound l (-U) c (-T) hl.ne' (by linarith) (by linarith)
  have hTp := horiz_bound l (-U) c T hl.ne' hT.ne' (by linarith)
  rw [abs_neg, abs_of_pos hT] at hB
  rw [abs_of_pos hT] at hTp
  have hR := (vert_bound l (-U) T (neg_ne_zero.2 hU0.ne') hT.le).trans
    (far_side_small l (-U) U T ε (by nlinarith) (by rw [abs_neg, abs_of_pos hU0]) hT hε hU0 hUe)
  have hL : I * ((∫ t : ℝ in -T..T, ker l ((c : ℂ) + t * I)) - 2 * (π : ℂ)) =
      (∫ x : ℝ in -U..c, ker l ((x : ℂ) + T * I)) - (∫ x : ℝ in -U..c, ker l ((x : ℂ) + ((-T : ℝ) : ℂ) * I))
        + I * ∫ t : ℝ in -T..T, ker l (((-U : ℝ) : ℂ) + t * I) := by
    linear_combination hrect
  have h3 := three_sides hL
  have hmono : (Real.exp (l * c) - Real.exp (l * -U)) / l / T ≤ Real.exp (l * c) / l / T := by
    apply div_le_div_of_nonneg_right _ hT.le
    apply div_le_div_of_nonneg_right _ hl.le
    linarith [Real.exp_pos (l * -U)]
  linarith

end PI.EF.PK

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.PerronKernelA

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.PerronKernelB
section

namespace PI.EF.PK

open Complex MeasureTheory intervalIntegral Real

lemma norm_log_sub_log_le (c T : ℝ) (hc : 0 < c) :
    ‖Complex.log (((c : ℂ) + (T : ℂ) * I) - 0) - Complex.log (((c : ℂ) + ((-T : ℝ) : ℂ) * I) - 0)‖ ≤ π := by
  simp only [sub_zero]
  set z1 : ℂ := (c : ℂ) + T * I with hz1
  set z2 : ℂ := (c : ℂ) + ((-T : ℝ) : ℂ) * I with hz2
  have hconj : (starRingEnd ℂ) z1 = z2 := by
    rw [hz1, hz2, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hn : ‖z1‖ = ‖z2‖ := by rw [← hconj, Complex.norm_conj]
  have hre1 : 0 ≤ z1.re := by simp [hz1]; linarith
  have hre2 : 0 ≤ z2.re := by simp [hz2]; linarith
  have ha1 := Complex.abs_arg_le_pi_div_two_iff.mpr hre1
  have ha2 := Complex.abs_arg_le_pi_div_two_iff.mpr hre2
  calc ‖Complex.log z1 - Complex.log z2‖
      ≤ |(Complex.log z1 - Complex.log z2).re| + |(Complex.log z1 - Complex.log z2).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ = |Complex.arg z1 - Complex.arg z2| := by
        rw [Complex.sub_re, Complex.sub_im, Complex.log_re, Complex.log_re, hn, sub_self, abs_zero, zero_add,
          Complex.log_im, Complex.log_im]
    _ ≤ |Complex.arg z1| + |Complex.arg z2| := abs_sub _ _
    _ ≤ π := by linarith

lemma line_ne_zero (c : ℝ) (hc : 0 < c) (t : ℝ) : (c : ℂ) + t * I ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  simp at h1
  linarith

lemma line_bound_small (l c T : ℝ) (hc : 0 < c) (hT : 0 < T) :
    ‖∫ t : ℝ in -T..T, ker l ((c : ℂ) + t * I)‖ ≤ Real.exp (l * c) * (π + |l| * (2 * T)) := by
  have hdec : (fun t : ℝ => ker l ((c : ℂ) + t * I)) = fun t : ℝ =>
      cexp (l * c) * (1 / (((c : ℂ) + t * I) - 0)) +
        cexp (l * c) * ((cexp (I * ((l * t : ℝ) : ℂ)) - 1) / ((c : ℂ) + t * I)) := by
    funext t
    have hexp : cexp (l * ((c : ℂ) + t * I)) = cexp (l * c) * cexp (I * ((l * t : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    unfold ker
    rw [hexp, sub_zero]
    ring
  have hc1 : Continuous fun t : ℝ => (1 : ℂ) / (((c : ℂ) + t * I) - 0) :=
    continuous_const.div (by fun_prop) (fun t => by simpa using line_ne_zero c hc t)
  have hc2 : Continuous fun t : ℝ => (cexp (I * ((l * t : ℝ) : ℂ)) - 1) / ((c : ℂ) + t * I) := by
    have ht : Continuous fun t : ℝ => (l * t : ℝ) := continuous_const.mul continuous_id
    have htc : Continuous fun t : ℝ => ((l * t : ℝ) : ℂ) := Complex.continuous_ofReal.comp ht
    have ha : Continuous fun t : ℝ => I * ((l * t : ℝ) : ℂ) := continuous_const.mul htc
    have hnum : Continuous fun t : ℝ => cexp (I * ((l * t : ℝ) : ℂ)) - 1 :=
      (Complex.continuous_exp.comp ha).sub continuous_const
    have htd : Continuous fun t : ℝ => (t : ℂ) := Complex.continuous_ofReal.comp continuous_id
    have hden : Continuous fun t : ℝ => (c : ℂ) + t * I := continuous_const.add (htd.mul continuous_const)
    exact hnum.div hden (line_ne_zero c hc)
  rw [hdec, intervalIntegral.integral_add ((hc1.const_mul _).intervalIntegrable _ _)
    ((hc2.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← mul_add, norm_mul]
  have hE : ‖cexp (l * c)‖ = Real.exp (l * c) := by
    rw [Complex.norm_exp]; simp
  rw [hE]
  have hP : ‖∫ t : ℝ in -T..T, (1 : ℂ) / (((c : ℂ) + t * I) - 0)‖ ≤ π := by
    have h := vert_inv_right (-T) T c 0 (by rw [Complex.zero_re]; exact hc)
    have h2 := norm_log_sub_log_le c T hc
    rw [← h, norm_smul, norm_I, one_mul] at h2
    exact h2
  have hQ : ‖∫ t : ℝ in -T..T, (cexp (I * ((l * t : ℝ) : ℂ)) - 1) / ((c : ℂ) + t * I)‖
      ≤ |l| * (2 * T) := by
    have h1 : ∀ t ∈ Set.uIoc (-T) T,
        ‖(cexp (I * ((l * t : ℝ) : ℂ)) - 1) / ((c : ℂ) + t * I)‖ ≤ |l| := by
      intro t _
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (line_ne_zero c hc t))]
      have a1 : ‖cexp (I * ((l * t : ℝ) : ℂ)) - 1‖ ≤ ‖l * t‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
      have a2 : |t| ≤ ‖(c : ℂ) + t * I‖ := by
        have := Complex.abs_im_le_norm ((c : ℂ) + t * I)
        simpa using this
      calc ‖cexp (I * ((l * t : ℝ) : ℂ)) - 1‖ ≤ ‖l * t‖ := a1
        _ = |l| * |t| := by rw [Real.norm_eq_abs, abs_mul]
        _ ≤ |l| * ‖(c : ℂ) + t * I‖ := by gcongr
    have h2 := norm_integral_le_of_norm_le_const h1
    have e3 : |T - -T| = 2 * T := by
      rw [abs_of_nonneg (by linarith)]; ring
    rwa [e3] at h2
  have hE0 := (Real.exp_pos (l * c)).le
  calc Real.exp (l * c) * ‖(∫ t : ℝ in -T..T, (1 : ℂ) / (((c : ℂ) + t * I) - 0)) +
        ∫ t : ℝ in -T..T, (cexp (I * ((l * t : ℝ) : ℂ)) - 1) / ((c : ℂ) + t * I)‖
      ≤ Real.exp (l * c) * (‖∫ t : ℝ in -T..T, (1 : ℂ) / (((c : ℂ) + t * I) - 0)‖ +
        ‖∫ t : ℝ in -T..T, (cexp (I * ((l * t : ℝ) : ℂ)) - 1) / ((c : ℂ) + t * I)‖) := by
        gcongr
        exact norm_add_le _ _
    _ ≤ Real.exp (l * c) * (π + |l| * (2 * T)) := by gcongr

theorem perron_kernel_single_term : PerronKernel := by
  intro y c T hy hc hT
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log y := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = y ^ c := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ t : ℝ in -T..T, ker l ((c : ℂ) + t * I) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / (2 * π) := ⟨_, rfl⟩
  have hpi : 3 < π := Real.pi_gt_three
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r * (2 * π) = 1 := by rw [hr]; field_simp
  have hEe : E = Real.exp (l * c) := by rw [hE, hl]; exact Real.rpow_def_of_pos hy c
  have hE0 : 0 < E := by rw [hEe]; exact Real.exp_pos _
  have hK : perronK y c T = (r : ℂ) * J := by
    unfold perronK
    rw [hr, hJ, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    simp only [ker]
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'), ← Complex.ofReal_log hy.le, ← hl]
  rw [← hl, ← hE, hK]
  obtain ⟨X, hX⟩ : ∃ X, X = ‖(r : ℂ) * J - (if 1 ≤ y then 1 else 0)‖ := ⟨_, rfl⟩
  rw [← hX]
  have hX0 : 0 ≤ X := by rw [hX]; exact norm_nonneg _
  have hnr : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]

  have hb : T * |l| * X ≤ E := by
    rcases lt_trichotomy l 0 with hneg | hzero | hpos
    · have hy1 : y < 1 := (Real.log_neg_iff hy).mp (hl ▸ hneg)
      have h1 := line_bound_neg l c T hneg hc hT
      rw [← hJ, ← hEe] at h1
      have hXe : X = r * ‖J‖ := by
        rw [hX, if_neg (not_le.mpr hy1), sub_zero, norm_mul, hnr]
      rw [hXe, abs_of_neg hneg]
      have hl' : 0 < -l := by linarith
      calc T * -l * (r * ‖J‖) ≤ T * -l * (r * (2 * (E / (-l) / T))) := by gcongr
        _ = (r * 2) * E := by
            have hl0 : l ≠ 0 := hneg.ne
            field_simp
        _ ≤ 1 * E := by
            gcongr
            nlinarith
        _ = E := one_mul _
    · rw [hzero]; simp [hE0.le]
    · have hy1 : 1 ≤ y := ((Real.log_pos_iff hy.le).mp (hl ▸ hpos)).le
      have h1 := line_bound_pos l c T hpos hc hT
      rw [← hJ, ← hEe] at h1
      have hXe : X = r * ‖J - 2 * π‖ := by
        rw [hX, if_pos hy1, ← hnr, ← norm_mul, hnr]
        congr 1
        have : (r : ℂ) * (2 * π) = 1 := by exact_mod_cast hr1
        linear_combination this
      rw [hXe, abs_of_pos hpos]
      calc T * l * (r * ‖J - 2 * π‖) ≤ T * l * (r * (2 * (E / l / T))) := by gcongr
        _ = (r * 2) * E := by field_simp
        _ ≤ 1 * E := by
            gcongr
            nlinarith
        _ = E := one_mul _
  refine ⟨?_, hb⟩
  by_cases hsm : T * |l| ≤ 1
  · have h1 := line_bound_small l c T hc hT
    rw [← hJ, ← hEe] at h1
    have hind : ‖(if 1 ≤ y then 1 else 0 : ℂ)‖ ≤ E := by
      split_ifs with hy1
      · rw [norm_one, hE]
        exact Real.one_le_rpow hy1 hc.le
      · rw [norm_zero]; exact hE0.le
    have h2 : r * ‖J‖ ≤ E := by
      calc r * ‖J‖ ≤ r * (E * (π + |l| * (2 * T))) := by gcongr
        _ ≤ r * (E * (π + 2)) := by
            gcongr
            nlinarith
        _ ≤ r * (E * (2 * π)) := by
            gcongr
            linarith
        _ = (r * (2 * π)) * E := by ring
        _ = E := by rw [hr1, one_mul]
    calc X ≤ ‖(r : ℂ) * J‖ + ‖(if 1 ≤ y then 1 else 0 : ℂ)‖ := by rw [hX]; exact norm_sub_le _ _
      _ = r * ‖J‖ + ‖(if 1 ≤ y then 1 else 0 : ℂ)‖ := by rw [norm_mul, hnr]
      _ ≤ 2 * E := by linarith
  · rw [not_le] at hsm
    nlinarith

end PI.EF.PK

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.PerronKernelB

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.PerronSum
section

noncomputable section

namespace PI.EF

open Finset

theorem sum_rpow_le {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    ∑ i ∈ range K, ((i : ℝ) + 2) ^ (-(1 + ε)) ≤ 1 / ε := by
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-(1 + ε))) (Set.Icc 1 (1 + (K : ℝ))) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by linarith)
  have h1 := hanti.sum_le_integral
  beta_reduce at h1
  have h0 : (0 : ℝ) ∉ Set.uIcc 1 (1 + (K : ℝ)) := by
    rw [Set.uIcc_of_le (by linarith)]
    intro h
    linarith [h.1]
  rw [integral_rpow (Or.inr ⟨fun h => by linarith, h0⟩)] at h1
  have hexp : -(1 + ε) + 1 = -ε := by ring
  rw [hexp, Real.one_rpow] at h1
  have hpos : 0 ≤ (1 + (K : ℝ)) ^ (-ε) := Real.rpow_nonneg (by linarith) _
  have hrhs : ((1 + (K : ℝ)) ^ (-ε) - 1) / (-ε) ≤ 1 / ε := by
    rw [div_neg, ← neg_div, neg_sub]
    exact div_le_div_of_nonneg_right (by linarith) hε.le
  calc ∑ i ∈ range K, ((i : ℝ) + 2) ^ (-(1 + ε))
      = ∑ i ∈ range K, (1 + ((i + 1 : ℕ) : ℝ)) ^ (-(1 + ε)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        push_cast
        ring
    _ ≤ _ := h1
    _ ≤ 1 / ε := hrhs

def logTerm (c : ℝ) (n : ℕ) : ℝ := Real.log n * (n : ℝ) ^ (-c)

theorem logTerm_nonneg (c : ℝ) (n : ℕ) : 0 ≤ logTerm c n := by
  exact mul_nonneg (Real.log_natCast_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)

theorem sum_logTerm_le {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    ∑ n ∈ range K, logTerm (1 + 2 * ε) n ≤ 1 / ε ^ 2 := by
  have e0 : logTerm (1 + 2 * ε) 0 = 0 := by simp [logTerm]
  have e1 : logTerm (1 + 2 * ε) 1 = 0 := by simp [logTerm]
  have hb : ∀ i : ℕ, logTerm (1 + 2 * ε) (i + 2) ≤ ((i : ℝ) + 2) ^ (-(1 + ε)) / ε := by
    intro i
    unfold logTerm
    push_cast
    have hx : (0 : ℝ) < (i : ℝ) + 2 := by positivity
    have hl := Real.log_le_rpow_div hx.le hε
    have hp : 0 ≤ ((i : ℝ) + 2) ^ (-(1 + 2 * ε)) := Real.rpow_nonneg hx.le _
    calc Real.log ((i : ℝ) + 2) * ((i : ℝ) + 2) ^ (-(1 + 2 * ε))
        ≤ ((i : ℝ) + 2) ^ ε / ε * ((i : ℝ) + 2) ^ (-(1 + 2 * ε)) := mul_le_mul_of_nonneg_right hl hp
      _ = ((i : ℝ) + 2) ^ (-(1 + ε)) / ε := by
        rw [div_mul_eq_mul_div, ← Real.rpow_add hx]
        congr 2
        ring
  calc ∑ n ∈ range K, logTerm (1 + 2 * ε) n
      ≤ ∑ n ∈ range (K + 2), logTerm (1 + 2 * ε) n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun n _ _ => logTerm_nonneg _ n)
    _ = ∑ i ∈ range K, logTerm (1 + 2 * ε) (i + 2) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [zero_add, e0, e1, add_zero]
    _ ≤ ∑ i ∈ range K, ((i : ℝ) + 2) ^ (-(1 + ε)) / ε := Finset.sum_le_sum fun i _ => hb i
    _ = (∑ i ∈ range K, ((i : ℝ) + 2) ^ (-(1 + ε))) / ε := (Finset.sum_div _ _ _).symm
    _ ≤ (1 / ε) / ε := div_le_div_of_nonneg_right (sum_rpow_le hε K) hε.le
    _ = 1 / ε ^ 2 := by ring

theorem kb_nonneg {T : ℝ} (hT : 0 < T) (y : ℝ) : 0 ≤ kb T y := by
  unfold kb
  split_ifs
  · norm_num
  · exact div_nonneg zero_le_one (mul_nonneg hT.le (abs_nonneg _))

theorem kb_le_two {T : ℝ} (_hT : 0 < T) (y : ℝ) : kb T y ≤ 2 := by
  unfold kb
  split_ifs with h
  · exact le_rfl
  · have h' := not_le.mp h
    rw [div_le_iff₀ (by linarith)]
    linarith

theorem kb_le_of_le {T d y : ℝ} (hT : 0 < T) (hd : 0 < d) (h : d ≤ |Real.log y|) :
    kb T y ≤ 2 / (T * d) := by
  have hTd : 0 < T * d := mul_pos hT hd
  have hle : T * d ≤ T * |Real.log y| := mul_le_mul_of_nonneg_left h hT.le
  unfold kb
  split_ifs with h1
  · rw [le_div_iff₀ hTd]
    linarith
  · calc 1 / (T * |Real.log y|) ≤ 1 / (T * d) := one_div_le_one_div_of_le hTd hle
      _ ≤ 2 / (T * d) := div_le_div_of_nonneg_right (by norm_num) hTd.le

theorem abs_log_div_ge_far {u x : ℝ} (hu : 0 < u) (hx : 0 < x) (h : x ≤ u / 2 ∨ 2 * u ≤ x) :
    Real.log 2 ≤ |Real.log (u / x)| := by
  rcases h with h | h
  · have h2 : 2 ≤ u / x := by
      rw [le_div_iff₀ hx]
      linarith
    exact (Real.log_le_log (by norm_num) h2).trans (le_abs_self _)
  · have h2 : 2 ≤ x / u := by
      rw [le_div_iff₀ hu]
      linarith
    have hflip : Real.log (u / x) = -Real.log (x / u) := by
      rw [← Real.log_inv, inv_div]
    rw [hflip, abs_neg]
    exact (Real.log_le_log (by norm_num) h2).trans (le_abs_self _)

theorem log_ge_half {u : ℝ} (hu : 2 ≤ u) : 1 / 2 ≤ Real.log u := by
  have h2 := Real.log_le_log (by norm_num) hu
  have h3 := Real.log_two_gt_d9
  linarith

theorem cLine_le_three {u : ℝ} (hu : 2 ≤ u) : cLine u ≤ 3 := by
  have hl := log_ge_half hu
  have h : 1 / Real.log u ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  unfold cLine
  linarith

theorem cLine_pos {u : ℝ} (hu : 2 ≤ u) : 0 < cLine u := by
  have hl := log_ge_half hu
  have h : 0 < 1 / Real.log u := one_div_pos.mpr (by linarith)
  unfold cLine
  linarith

theorem rpow_cLine {u : ℝ} (hu : 2 ≤ u) : u ^ cLine u = Real.exp 1 * u := by
  have hu0 : 0 < u := by linarith
  have hl : Real.log u ≠ 0 := by linarith [log_ge_half hu]
  unfold cLine
  rw [Real.rpow_add hu0, Real.rpow_one, Real.rpow_def_of_pos hu0, mul_one_div_cancel hl, mul_comm]

end PI.EF

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.PerronSum

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.PerronSumBound
section

noncomputable section

namespace PI.EF

open Finset

def nearB (u T : ℝ) (n : ℕ) : ℝ :=
  if n < ⌊u⌋₊ then (4 * u / T) / ((⌊u⌋₊ : ℝ) - n)
  else if n ≤ ⌊u⌋₊ + 1 then 2 else (4 * u / T) / ((n : ℝ) - ⌊u⌋₊ - 1)

theorem nearB_nonneg {u T : ℝ} (hu : 0 < u) (hT : 0 < T) (n : ℕ) : 0 ≤ nearB u T n := by
  unfold nearB
  have h4 : 0 ≤ 4 * u / T := by positivity
  split_ifs with h1 h2
  · apply div_nonneg h4
    have h5 : (n : ℝ) < ⌊u⌋₊ := by exact_mod_cast h1
    linarith
  · norm_num
  · apply div_nonneg h4
    have h5 : (⌊u⌋₊ : ℝ) + 1 < n := by exact_mod_cast (by omega : ⌊u⌋₊ + 1 < n)
    linarith

theorem sum_inv_le (n : ℕ) : ∑ j ∈ range n, 1 / ((j : ℝ) + 1) ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  have e : ((harmonic n : ℚ) : ℝ) = ∑ j ∈ range n, 1 / ((j : ℝ) + 1) := by
    rw [harmonic]
    push_cast
    simp [one_div]
  rw [← e]
  exact h

theorem sum_nearB (u T : ℝ) :
    ∑ n ∈ range (⌊u⌋₊ + (⌊u⌋₊ + 2)), nearB u T n =
      4 + 2 * ((4 * u / T) * ∑ j ∈ range ⌊u⌋₊, 1 / ((j : ℝ) + 1)) := by
  set n0 := ⌊u⌋₊ with hn0
  rw [Finset.sum_range_add, Finset.sum_range_succ', Finset.sum_range_succ']
  have e1 : ∑ n ∈ range n0, nearB u T n = (4 * u / T) * ∑ j ∈ range n0, 1 / ((j : ℝ) + 1) := by
    rw [← Finset.sum_range_reflect (fun j => 1 / ((j : ℝ) + 1)) n0, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hn' : n < n0 := Finset.mem_range.mp hn
    have hc : ((n0 - 1 - n : ℕ) : ℝ) + 1 = (n0 : ℝ) - n := by
      have : n0 - 1 - n + 1 = n0 - n := by omega
      have h2 : ((n0 - 1 - n + 1 : ℕ) : ℝ) = ((n0 - n : ℕ) : ℝ) := by rw [this]
      rw [Nat.cast_sub hn'.le] at h2
      rw [← h2]
      push_cast
      ring
    unfold nearB
    rw [if_pos (by rw [← hn0]; exact hn'), hc, ← hn0]
    ring
  have e2 : ∑ i ∈ range n0, nearB u T (n0 + (i + 1 + 1)) =
      (4 * u / T) * ∑ j ∈ range n0, 1 / ((j : ℝ) + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold nearB
    rw [← hn0, if_neg (by omega), if_neg (by omega)]
    have : ((n0 + (i + 1 + 1) : ℕ) : ℝ) - n0 - 1 = (i : ℝ) + 1 := by push_cast; ring
    rw [this]
    ring
  have e3 : nearB u T (n0 + (0 + 1)) = 2 := by
    unfold nearB
    rw [← hn0, if_neg (by omega), if_pos (by omega)]
  have e4 : nearB u T (n0 + 0) = 2 := by
    unfold nearB
    rw [← hn0, if_neg (by omega), if_pos (by omega)]
  rw [e1, e2, e3, e4]
  ring

theorem kb_le_div {u T x g : ℝ} (hu : 0 < u) (hT : 0 < T) (hx : 0 < x) (hx2 : x < 2 * u)
    (hg : 0 < g) (h : g ≤ |u - x|) : kb T (u / x) ≤ (4 * u / T) / g := by
  have hlog : g / (2 * u) ≤ |Real.log (u / x)| := by
    rcases le_or_gt x u with hxu | hxu
    · have h1 : 1 - x / u ≤ Real.log (u / x) := by
        have h0 := Real.one_sub_inv_le_log_of_pos (div_pos hu hx)
        rwa [inv_div] at h0
      have h2 : |u - x| = u - x := abs_of_nonneg (by linarith)
      rw [h2] at h
      have h3 : g / (2 * u) ≤ 1 - x / u := by
        rw [div_le_iff₀ (by positivity), sub_mul, div_mul_eq_mul_div, mul_div_assoc]
        have h4 : x * (2 * u) / u = 2 * x := by field_simp
        rw [mul_div_assoc] at h4
        nlinarith
      exact h3.trans (h1.trans (le_abs_self _))
    · have h1 : 1 - u / x ≤ Real.log (x / u) := by
        have h0 := Real.one_sub_inv_le_log_of_pos (div_pos hx hu)
        rwa [inv_div] at h0
      have e : |Real.log (u / x)| = Real.log (x / u) := by
        rw [Real.log_div hu.ne' hx.ne', Real.log_div hx.ne' hu.ne', abs_sub_comm,
          abs_of_nonneg (by linarith [Real.log_le_log hu hxu.le])]
      rw [e]
      have h2 : |u - x| = x - u := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
      rw [h2] at h
      have h3 : g / (2 * u) ≤ 1 - u / x := by
        rw [div_le_iff₀ (by positivity)]
        have h4 : (1 - u / x) * (2 * u) = 2 * u - 2 * u * u / x := by ring
        rw [h4]
        have h5 : u * u / x ≤ u * u / u := div_le_div_of_nonneg_left (by positivity) hu hxu.le
        have h6 : u * u / u = u := by field_simp
        have h7 : 2 * u * u / x = 2 * (u * u / x) := by ring
        rw [h7]
        have h8 : (x - u) ≤ 2 * u - 2 * (u * u / x) := by
          have h9 : u * u / x ≤ u - (x - u) / 2 := by
            rw [div_le_iff₀ hx]
            nlinarith
          linarith
        linarith
      exact h3.trans h1
  unfold kb
  split_ifs with hk
  · rw [div_div, le_div_iff₀ (by positivity)]
    have hTg : T * (g / (2 * u)) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hlog hT.le) hk
    rw [mul_div_assoc'] at hTg
    rw [div_le_one (by positivity)] at hTg
    nlinarith
  · push_neg at hk
    rw [div_div, one_div_le (by positivity) (by positivity), one_div_div]
    have hTg : T * (g / (2 * u)) ≤ T * |Real.log (u / x)| := mul_le_mul_of_nonneg_left hlog hT.le
    have e : T * g / (4 * u) ≤ T * (g / (2 * u)) := by
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ hT.le
      exact div_le_div_of_nonneg_left hg.le (by positivity) (by linarith)
    linarith

theorem kb_le_nearB {u T : ℝ} (hu : 0 < u) (hT : 0 < T) {n : ℕ} (hn : 0 < n)
    (hn2 : (n : ℝ) < 2 * u) : kb T (u / n) ≤ nearB u T n := by
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  have f1 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu.le
  have f2 : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
  unfold nearB
  split_ifs with h1 h2
  · have h3 : (n : ℝ) < ⌊u⌋₊ := by exact_mod_cast h1
    apply kb_le_div hu hT hx hn2 (by linarith)
    refine le_trans ?_ (le_abs_self _)
    linarith
  · exact kb_le_two hT _
  · have h3 : ((⌊u⌋₊ : ℝ) + 1) < n := by exact_mod_cast not_le.mp h2
    apply kb_le_div hu hT hx hn2 (by linarith)
    refine le_trans ?_ (neg_le_abs _)
    linarith

def pTerm (u T : ℝ) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * (u / n) ^ cLine u * kb T (u / n)

theorem pTerm_nonneg {u T : ℝ} (hu : 0 < u) (hT : 0 < T) (n : ℕ) : 0 ≤ pTerm u T n := by
  unfold pTerm
  have hk : 0 ≤ kb T (u / n) := by
    unfold kb
    split_ifs with h
    · norm_num
    · push_neg at h
      exact (one_div_pos.mpr (by linarith)).le
  exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (by positivity) _)) hk

theorem pTerm_le_far {u T : ℝ} (hu : 2 ≤ u) (hT : 0 < T) {n : ℕ} (hn : 0 < n)
    (h : (n : ℝ) ≤ u / 2 ∨ 2 * u ≤ n) :
    pTerm u T n ≤ (4 * Real.exp 1 * u / T) * logTerm (cLine u) n := by
  have hu0 : 0 < u := by linarith
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : kb T (u / n) ≤ 4 / T := by
    have := kb_le_of_le hT (by norm_num : (0 : ℝ) < 1 / 2)
      (le_trans (by linarith [Real.log_two_gt_d9]) (abs_log_div_ge_far hu0 hx h))
    refine this.trans (le_of_eq ?_)
    field_simp
    norm_num
  have h2 : (u / n) ^ cLine u = Real.exp 1 * u * (n : ℝ) ^ (-cLine u) := by
    rw [Real.div_rpow hu0.le hx.le, Real.rpow_neg hx.le, rpow_cLine hu]
    rfl
  have h3 : ArithmeticFunction.vonMangoldt n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
  have h4 : 0 ≤ (u / n) ^ cLine u := Real.rpow_nonneg (by positivity) _
  have h5 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  unfold pTerm logTerm
  calc ArithmeticFunction.vonMangoldt n * (u / n) ^ cLine u * kb T (u / n)
      ≤ Real.log n * (u / n) ^ cLine u * (4 / T) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h3 h4) h1 (kb_nonneg hT _) (mul_nonneg h5 h4)
    _ = (4 * Real.exp 1 * u / T) * (Real.log n * (n : ℝ) ^ (-cLine u)) := by
        rw [h2]; ring

theorem pTerm_le_near {u T : ℝ} (hu : 2 ≤ u) (hT : 0 < T) {n : ℕ}
    (h1 : u / 2 < (n : ℝ)) (h2 : (n : ℝ) < 2 * u) :
    pTerm u T n ≤ 16 * Real.log u * nearB u T n := by
  have hu0 : 0 < u := by linarith
  have hx : (0 : ℝ) < n := by linarith
  have hn : 0 < n := by exact_mod_cast hx
  have hL := log_ge_half hu
  have a1 : ArithmeticFunction.vonMangoldt n ≤ 2 * Real.log u := by
    refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
    have : Real.log n ≤ Real.log (2 * u) := Real.log_le_log hx h2.le
    rw [Real.log_mul (by norm_num) hu0.ne'] at this
    have h3 : Real.log 2 ≤ Real.log u := Real.log_le_log (by norm_num) hu
    linarith
  have a2 : (u / n) ^ cLine u ≤ 8 := by
    have hle : u / n ≤ 2 := by rw [div_le_iff₀ hx]; linarith
    calc (u / n) ^ cLine u ≤ (2 : ℝ) ^ cLine u :=
          Real.rpow_le_rpow (by positivity) hle (cLine_pos hu).le
      _ ≤ (2 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (cLine_le_three hu)
      _ = 8 := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have a3 := kb_le_nearB hu0 hT hn h2
  have b1 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  have b2 : 0 ≤ (u / n) ^ cLine u := Real.rpow_nonneg (by positivity) _
  unfold pTerm
  calc ArithmeticFunction.vonMangoldt n * (u / n) ^ cLine u * kb T (u / n)
      ≤ (2 * Real.log u * 8) * nearB u T n :=
        mul_le_mul (mul_le_mul a1 a2 b2 (by linarith)) a3 (kb_nonneg hT _) (by positivity)
    _ = 16 * Real.log u * nearB u T n := by ring

theorem pTerm_le {u T : ℝ} (hu : 2 ≤ u) (hT : 0 < T) (n : ℕ) :
    pTerm u T n ≤ (4 * Real.exp 1 * u / T) * logTerm (cLine u) n +
      16 * Real.log u * (if n < ⌊u⌋₊ + (⌊u⌋₊ + 2) then nearB u T n else 0) := by
  have hu0 : 0 < u := by linarith
  have hL := log_ge_half hu
  have hA : 0 ≤ (4 * Real.exp 1 * u / T) * logTerm (cLine u) n :=
    mul_nonneg (by positivity) (logTerm_nonneg _ n)
  have hB : 0 ≤ 16 * Real.log u * (if n < ⌊u⌋₊ + (⌊u⌋₊ + 2) then nearB u T n else 0) := by
    apply mul_nonneg (by linarith)
    split_ifs
    · exact nearB_nonneg hu0 hT n
    · exact le_refl _
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · have : pTerm u T n = 0 := by simp [pTerm, h0]
    rw [this]
    linarith
  by_cases hfar : (n : ℝ) ≤ u / 2 ∨ 2 * u ≤ n
  · have := pTerm_le_far hu hT hn hfar
    linarith
  · rw [not_or, not_le, not_le] at hfar
    have h := pTerm_le_near hu hT hfar.1 hfar.2
    have f2 : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
    have hlt : n < ⌊u⌋₊ + (⌊u⌋₊ + 2) := by
      have : (n : ℝ) < ((⌊u⌋₊ + (⌊u⌋₊ + 2) : ℕ) : ℝ) := by push_cast; linarith [hfar.2]
      exact_mod_cast this
    rw [if_pos hlt]
    linarith

theorem sum_pTerm_le {u T : ℝ} (hu : 2 ≤ u) (hT : 2 ≤ T) (K : ℕ) :
    ∑ n ∈ range K, pTerm u T n ≤ 500 * (u * Real.log u ^ 2 / T + Real.log u) := by
  have hu0 : 0 < u := by linarith
  have hT0 : 0 < T := by linarith
  have hL := log_ge_half hu
  set L := Real.log u with hLdef
  have h1 : ∑ n ∈ range K, pTerm u T n ≤ (4 * Real.exp 1 * u / T) * ∑ n ∈ range K, logTerm (cLine u) n +
      16 * L * ∑ n ∈ range K, (if n < ⌊u⌋₊ + (⌊u⌋₊ + 2) then nearB u T n else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun n _ => pTerm_le hu hT0 n)
  have hc : cLine u = 1 + 2 * (1 / (2 * L)) := by
    unfold cLine
    rw [← hLdef]
    field_simp
  have h2 : ∑ n ∈ range K, logTerm (cLine u) n ≤ 4 * L ^ 2 := by
    rw [hc]
    refine (sum_logTerm_le (by positivity) K).trans (le_of_eq ?_)
    field_simp
    norm_num
  have h3 : ∑ n ∈ range K, (if n < ⌊u⌋₊ + (⌊u⌋₊ + 2) then nearB u T n else 0) ≤
      4 + 2 * ((4 * u / T) * (3 * L)) := by
    rw [← Finset.sum_filter]
    have hsub : (range K).filter (fun n => n < ⌊u⌋₊ + (⌊u⌋₊ + 2)) ⊆ range (⌊u⌋₊ + (⌊u⌋₊ + 2)) := by
      intro n hn
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun n _ _ => nearB_nonneg hu0 hT0 n)).trans ?_
    rw [sum_nearB]
    have h4 := sum_inv_le ⌊u⌋₊
    have h5 : Real.log (⌊u⌋₊ : ℝ) ≤ L := by
      apply Real.log_le_log
      · exact_mod_cast Nat.floor_pos.mpr (by linarith : (1 : ℝ) ≤ u)
      · exact Nat.floor_le hu0.le
    have h6 : ∑ j ∈ range ⌊u⌋₊, 1 / ((j : ℝ) + 1) ≤ 3 * L := by linarith
    have h7 : (4 * u / T) * ∑ j ∈ range ⌊u⌋₊, 1 / ((j : ℝ) + 1) ≤ (4 * u / T) * (3 * L) :=
      mul_le_mul_of_nonneg_left h6 (by positivity)
    linarith
  have he : Real.exp 1 < 3 := Real.exp_one_lt_three
  have huT : 0 < u / T := by positivity
  have k1 : (4 * Real.exp 1 * u / T) * ∑ n ∈ range K, logTerm (cLine u) n ≤
      (4 * 3 * (u / T)) * (4 * L ^ 2) := by
    have q1 : 4 * Real.exp 1 * u / T ≤ 4 * 3 * (u / T) := by
      have : 4 * Real.exp 1 * u / T = 4 * Real.exp 1 * (u / T) := by ring
      rw [this]
      nlinarith
    exact mul_le_mul q1 h2 (Finset.sum_nonneg (fun n _ => logTerm_nonneg _ n)) (by positivity)
  have k2 : 16 * L * ∑ n ∈ range K, (if n < ⌊u⌋₊ + (⌊u⌋₊ + 2) then nearB u T n else 0) ≤
      16 * L * (4 + 2 * ((4 * u / T) * (3 * L))) := mul_le_mul_of_nonneg_left h3 (by linarith)
  have k3 : u * L ^ 2 / T = (u / T) * L ^ 2 := by ring
  have k4 : 4 * u / T = 4 * (u / T) := by ring
  rw [k3]
  rw [k4] at k2
  have k5 : 0 ≤ (u / T) * L ^ 2 := by positivity
  nlinarith

theorem perronSumBound : PerronSumBound 500 := by
  intro u T hu hT
  have hu0 : 0 < u := by linarith
  have hT0 : 0 < T := by linarith
  exact ⟨summable_of_sum_range_le (fun n => pTerm_nonneg hu0 hT0 n) (sum_pTerm_le hu hT),
    Real.tsum_le_of_sum_range_le (fun n => pTerm_nonneg hu0 hT0 n) (sum_pTerm_le hu hT)⟩

end PI.EF

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.PerronSumBound

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.PerronTruncOf
section

namespace PI.EF.PK

open Complex MeasureTheory intervalIntegral Real ArithmeticFunction LSeries

lemma one_lt_cLine {u : ℝ} (hu : 2 ≤ u) : 1 < cLine u := by
  have h := Real.log_pos (by linarith : (1:ℝ) < u)
  have h2 := one_div_pos.mpr h
  show 1 < 1 + 1 / Real.log u
  linarith

lemma kernel_le_kb (hK : PerronKernel) (y c T : ℝ) (hy : 0 < y) (hc : 0 < c) (hT : 0 < T) :
    ‖perronK y c T - (if 1 ≤ y then 1 else 0)‖ ≤ y ^ c * kb T y := by
  obtain ⟨h1, h2⟩ := hK y c T hy hc hT
  by_cases h : T * |Real.log y| ≤ 1
  · rw [kb, if_pos h]
    linarith
  · rw [kb, if_neg h]
    push_neg at h
    rw [mul_one_div, le_div_iff₀ (by linarith)]
    linarith

lemma term_mul_kernel (a : ℕ → ℂ) (u : ℝ) (hu : 0 < u) (n : ℕ) (hn : n ≠ 0) (s : ℂ) :
    term a s n * ((u : ℂ) ^ s / s) = a n * (((u / n : ℝ) : ℂ) ^ s / s) := by
  rw [LSeries.term_of_ne_zero hn, Complex.ofReal_div,
    Complex.div_cpow_ofReal_nonneg hu.le (Nat.cast_nonneg n)]
  push_cast
  ring

theorem perronTrunc_of {C : ℝ} (hK : PerronKernel) (hS : PerronSumBound C) : PerronTrunc C := by
  intro a ha u T hu hT
  have hc1 : 1 < cLine u := one_lt_cLine hu
  set c := cLine u with hcdef
  have hc0 : 0 < c := by linarith
  have hu0 : 0 < u := by linarith
  have hT0 : 0 < T := by linarith
  obtain ⟨hSs, hSle⟩ := hS u T hu hT
  have ha0 : a 0 = 0 := by
    have h := ha 0
    rw [ArithmeticFunction.map_zero] at h
    exact norm_le_zero_iff.mp h

  have hΛsum : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c) := by
    have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (c : ℂ)) (by simpa using hc1)
    refine Complex.summable_ofReal.mp (h.congr (fun n => ?_))
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg _)]
      push_cast
      rfl
  have hterm : ∀ (n : ℕ) (s : ℂ), s.re = c →
      ‖LSeries.term a s n‖ ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c := by
    intro n s hs
    rw [LSeries.norm_term_eq, hs]
    split_ifs with hn
    · subst hn
      simp
    · exact div_le_div_of_nonneg_right (ha n) (by positivity)
  have hre : ∀ t : ℝ, ((c : ℂ) + t * I).re = c := by intro t; simp
  have hkern : ∀ t : ℝ, ‖(u : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I)‖ ≤ u ^ c / c := by
    intro t
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu0, hre]
    apply div_le_div_of_nonneg_left (by positivity) hc0
    have h := Complex.abs_re_le_norm ((c : ℂ) + t * I)
    rw [hre, abs_of_pos hc0] at h
    exact h

  have hDC := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := MeasureTheory.volume)
    (a := -T) (b := T)
    (F := fun (n : ℕ) (t : ℝ) => LSeries.term a ((c : ℂ) + t * I) n *
      ((u : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I)))
    (f := fun t : ℝ => LSeries a ((c : ℂ) + t * I) * ((u : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I)))
    (fun n _ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c * (u ^ c / c))
    (fun n => by
      rcases eq_or_ne n 0 with rfl | hn
      · simp only [LSeries.term_zero, zero_mul]
        exact MeasureTheory.aestronglyMeasurable_const
      · simp only [LSeries.term_of_ne_zero hn]
        apply Measurable.aestronglyMeasurable
        fun_prop)
    (fun n => Filter.Eventually.of_forall (fun t _ => by
      rw [norm_mul]
      exact mul_le_mul (hterm n _ (hre t)) (hkern t) (norm_nonneg _)
        (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))))
    (Filter.Eventually.of_forall (fun t _ => hΛsum.mul_right _))
    intervalIntegrable_const
    (Filter.Eventually.of_forall (fun t _ => by
      have hsum : LSeriesSummable a ((c : ℂ) + t * I) :=
        Summable.of_norm_bounded hΛsum (fun n => hterm n _ (hre t))
      exact hsum.hasSum.mul_right _))

  have hG : HasSum (fun n : ℕ => a n * perronK (u / n) c T)
      ((1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ in (-T)..T, LSeries a ((c : ℂ) + t * I) *
        ((u : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I))) := by
    have hfun : (fun n : ℕ => a n * perronK (u / n) c T) = fun n : ℕ => (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ in (-T)..T, LSeries.term a ((c : ℂ) + t * I) n *
          ((u : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I)) := by
      funext n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [ha0, LSeries.term_zero]
      · have h1 : (∫ t : ℝ in (-T)..T, LSeries.term a ((c : ℂ) + t * I) n *
              ((u : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I))) =
            a n * ∫ t : ℝ in (-T)..T, ((u / n : ℝ) : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I) := by
          rw [← intervalIntegral.integral_const_mul]
          congr 1
          funext t
          exact term_mul_kernel a u hu0 n hn _
        rw [h1, perronK]
        ring
    rw [hfun]
    exact hDC.mul_left _

  have hind : HasSum (fun n : ℕ => a n * (if 1 ≤ u / n then (1 : ℂ) else 0))
      (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) := by
    have h : HasSum (fun n : ℕ => a n * (if 1 ≤ u / n then (1 : ℂ) else 0))
        (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n * (if 1 ≤ u / n then (1 : ℂ) else 0)) := by
      apply hasSum_sum_of_ne_finset_zero
      intro n hn
      rw [Finset.mem_Icc, not_and_or] at hn
      rcases hn with hn | hn
      · have hn0 : n = 0 := by omega
        subst hn0
        simp [ha0]
      · push_neg at hn
        have hlt : u < n := by
          have h1 := Nat.lt_floor_add_one u
          have h2 : (⌊u⌋₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn
          linarith
        have h3 : ¬ (1 ≤ u / n) := by
          rw [not_le, div_lt_one (by linarith)]
          exact hlt
        simp [h3]
    convert h using 1
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
    have hnu : (n : ℝ) ≤ u := le_trans (by exact_mod_cast hn.2) (Nat.floor_le hu0.le)
    have h4 : 1 ≤ u / n := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    simp [h4]
  have hdiff := hind.sub hG
  rw [← hdiff.tsum_eq]
  calc _ ≤ ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (u / n) ^ c * kb T (u / n) := by
        apply tsum_of_norm_bounded hSs.hasSum
        intro n
        rw [← mul_sub, norm_mul]
        rcases eq_or_ne n 0 with rfl | hn
        · simp [ha0]
        · have hy : 0 < u / n := div_pos hu0 (by exact_mod_cast Nat.pos_of_ne_zero hn)
          have h1 := kernel_le_kb hK (u / n) c T hy hc0 hT0
          rw [norm_sub_rev] at h1
          rw [mul_assoc]
          exact mul_le_mul (ha n) h1 (norm_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ _ := hSle

end PI.EF.PK

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.PerronTruncOf

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.PerronLOf
section

namespace PI.EF.PK

open Complex MeasureTheory intervalIntegral Real ArithmeticFunction LSeries

lemma LSeries_twist_eq_neg_logDeriv {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (fun n : ℕ => ((Λ n : ℝ) : ℂ) * χ (n : ZMod N)) s =
      -logDeriv (DirichletCharacter.LFunction χ) s := by
  have h := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  have e : (fun n : ℕ => ((Λ n : ℝ) : ℂ) * χ (n : ZMod N)) =
      ((fun n : ℕ => χ (n : ZMod N)) * fun n : ℕ => ((Λ n : ℝ) : ℂ)) := by
    funext n
    simp only [Pi.mul_apply]
    exact mul_comm _ _
  have hev : DirichletCharacter.LFunction χ =ᶠ[nhds s] LSeries (fun n : ℕ => χ (n : ZMod N)) := by
    filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re).mem_nhds hs] with z hz
    exact DirichletCharacter.LFunction_eq_LSeries χ hz
  rw [e, h, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds, neg_div]

theorem perronL_of {C : ℝ} (hC : 0 ≤ C) (h : PerronTrunc C) : PerronL C := by
  unfold PerronL psiRaw vertInt Err
  intro N _ χ u T T' hT hTu hTT' hT'
  have hu : 2 ≤ u := le_trans hT hTu
  have hc : 1 < cLine u := by
    unfold cLine
    have hlog := Real.log_pos (show (1:ℝ) < u by linarith)
    first
      | (have := one_div_pos.mpr hlog; linarith)
      | (norm_num; positivity)
      | done
  have hΛ : ∀ n : ℕ, ‖((Λ n : ℝ) : ℂ) * χ (n : ZMod N)‖ ≤ Λ n := by
    intro n
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (DirichletCharacter.norm_le_one χ _)
  have key := h (fun n : ℕ => ((Λ n : ℝ) : ℂ) * χ (n : ZMod N)) hΛ u T' hu (by linarith)
  have hint : ∀ t : ℝ, LSeries (fun n : ℕ => ((Λ n : ℝ) : ℂ) * χ (n : ZMod N)) (↑(cLine u) + ↑t * I) =
      -logDeriv (DirichletCharacter.LFunction χ) (↑(cLine u) + ↑t * I) := by
    intro t
    apply LSeries_twist_eq_neg_logDeriv
    simpa using hc
  simp only [hint] at key
  refine key.trans ?_
  have hN : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hu0 : 0 < u := by linarith
  have hT0 : 0 < T := by linarith
  have hl0 : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have h1 : u ≤ N * u := le_mul_of_one_le_left hu0.le hN
  have h2 : N * u ≤ N * u * T := le_mul_of_one_le_right (by positivity) (by linarith)
  have hl1 : Real.log u ≤ Real.log (N * u * T) := Real.log_le_log hu0 (h1.trans h2)
  have hl2 : Real.log u ≤ Real.log (N * u) := Real.log_le_log hu0 h1
  have hsq : Real.log u ^ 2 ≤ Real.log (N * u * T) ^ 2 := by nlinarith
  have hA : u * Real.log u ^ 2 / T' ≤ u * Real.log (N * u * T) ^ 2 / T := by
    calc u * Real.log u ^ 2 / T' ≤ u * Real.log u ^ 2 / T :=
          div_le_div_of_nonneg_left (by positivity) hT0 hTT'
      _ ≤ u * Real.log (N * u * T) ^ 2 / T :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hu0.le) hT0.le
  exact mul_le_mul_of_nonneg_left (add_le_add hA hl2) hC

end PI.EF.PK

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.PerronLOf

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.RectIntEqZeroOfDifferentiableOn
section

noncomputable section

namespace PI.EF.Rect

open Complex MeasureTheory intervalIntegral Set Filter Topology Real

def rectInt (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) - I • ∫ y : ℝ in z.im..w.im, f (z.re + y * I)

lemma continuousOn_hseg {f : ℂ → ℂ} {a₁ a₂ b : ℝ}
    (hc : ∀ x ∈ uIcc a₁ a₂, ContinuousAt f (x + b * I)) :
    ContinuousOn (fun x : ℝ => f (x + b * I)) (uIcc a₁ a₂) := by
  intro x hx
  exact (ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) + b * I) (x := x) (hc x hx)
    (by fun_prop)).continuousWithinAt

lemma continuousOn_vseg {f : ℂ → ℂ} {a b₁ b₂ : ℝ}
    (hc : ∀ y ∈ uIcc b₁ b₂, ContinuousAt f (a + y * I)) :
    ContinuousOn (fun y : ℝ => f (a + y * I)) (uIcc b₁ b₂) := by
  intro y hy
  exact (ContinuousAt.comp (f := fun t : ℝ => (a : ℂ) + t * I) (x := y) (hc y hy)
    (by fun_prop)).continuousWithinAt

lemma hint_of_hasDerivAt {F f : ℂ → ℂ} {a₁ a₂ b : ℝ}
    (h : ∀ x ∈ uIcc a₁ a₂, HasDerivAt F (f (x + b * I)) (x + b * I))
    (hc : ∀ x ∈ uIcc a₁ a₂, ContinuousAt f (x + b * I)) :
    ∫ x : ℝ in a₁..a₂, f (x + b * I) = F (a₂ + b * I) - F (a₁ + b * I) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => F (x + b * I))
    (fun x hx => ?_) (continuousOn_hseg hc).intervalIntegrable
  have hg : HasDerivAt (fun t : ℝ => (t : ℂ) + b * I) 1 x := by
    simpa using ((hasDerivAt_id x).ofReal_comp).add_const ((b : ℂ) * I)
  have hd := (h x hx).comp x hg
  rw [mul_one] at hd
  exact hd

lemma vint_of_hasDerivAt {F f : ℂ → ℂ} {a b₁ b₂ : ℝ}
    (h : ∀ y ∈ uIcc b₁ b₂, HasDerivAt F (f (a + y * I)) (a + y * I))
    (hc : ∀ y ∈ uIcc b₁ b₂, ContinuousAt f (a + y * I)) :
    I • ∫ y : ℝ in b₁..b₂, f (a + y * I) = F (a + b₂ * I) - F (a + b₁ * I) := by
  have hd : ∀ y ∈ uIcc b₁ b₂, HasDerivAt (fun t : ℝ => F (a + t * I)) (f (a + y * I) * I) y := by
    intro y hy
    have hg : HasDerivAt (fun t : ℝ => (a : ℂ) + t * I) I y := by
      simpa using (((hasDerivAt_id y).ofReal_comp).mul_const I).const_add (a : ℂ)
    exact (h y hy).comp y hg
  rw [← intervalIntegral.integral_smul]
  have e : (fun y : ℝ => I • f (a + y * I)) = fun y : ℝ => f (a + y * I) * I := by
    funext y
    rw [smul_eq_mul, mul_comm]
  rw [e]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuousOn_vseg hc).mul continuousOn_const).intervalIntegrable

def rectBdry (z w : ℂ) : Set ℂ :=
  {s | (s.re ∈ uIcc z.re w.re ∧ (s.im = z.im ∨ s.im = w.im)) ∨
       (s.im ∈ uIcc z.im w.im ∧ (s.re = z.re ∨ s.re = w.re))}

lemma hseg_mem_bdry_bot {z w : ℂ} {x : ℝ} (hx : x ∈ uIcc z.re w.re) :
    ((x : ℂ) + z.im * I) ∈ rectBdry z w := by
  simp only [rectBdry, Set.mem_ofPred_eq]
  exact Or.inl ⟨by simpa using hx, Or.inl (by simp)⟩

lemma hseg_mem_bdry_top {z w : ℂ} {x : ℝ} (hx : x ∈ uIcc z.re w.re) :
    ((x : ℂ) + w.im * I) ∈ rectBdry z w := by
  simp only [rectBdry, Set.mem_ofPred_eq]
  exact Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩

lemma vseg_mem_bdry_left {z w : ℂ} {y : ℝ} (hy : y ∈ uIcc z.im w.im) :
    ((z.re : ℂ) + y * I) ∈ rectBdry z w := by
  simp only [rectBdry, Set.mem_ofPred_eq]
  exact Or.inr ⟨by simpa using hy, Or.inl (by simp)⟩

lemma vseg_mem_bdry_right {z w : ℂ} {y : ℝ} (hy : y ∈ uIcc z.im w.im) :
    ((w.re : ℂ) + y * I) ∈ rectBdry z w := by
  simp only [rectBdry, Set.mem_ofPred_eq]
  exact Or.inr ⟨by simpa using hy, Or.inr (by simp)⟩

theorem rectInt_eq_zero_of_primitive {F f : ℂ → ℂ} {z w : ℂ}
    (h : ∀ s ∈ rectBdry z w, HasDerivAt F (f s) s) (hc : ∀ s ∈ rectBdry z w, ContinuousAt f s) :
    rectInt f z w = 0 := by
  unfold rectInt
  rw [hint_of_hasDerivAt (fun x hx => h _ (hseg_mem_bdry_bot hx)) (fun x hx => hc _ (hseg_mem_bdry_bot hx)),
    hint_of_hasDerivAt (fun x hx => h _ (hseg_mem_bdry_top hx)) (fun x hx => hc _ (hseg_mem_bdry_top hx)),
    vint_of_hasDerivAt (fun y hy => h _ (vseg_mem_bdry_right hy)) (fun y hy => hc _ (vseg_mem_bdry_right hy)),
    vint_of_hasDerivAt (fun y hy => h _ (vseg_mem_bdry_left hy)) (fun y hy => hc _ (vseg_mem_bdry_left hy))]
  ring

def rectOpen (z w : ℂ) : Set ℂ := {s | z.re < s.re ∧ s.re < w.re ∧ z.im < s.im ∧ s.im < w.im}

def rectClosed (z w : ℂ) : Set ℂ := Icc z.re w.re ×ℂ Icc z.im w.im

lemma ne_of_mem_bdry_of_mem_open {z w s p : ℂ} (hs : s ∈ rectBdry z w) (hp : p ∈ rectOpen z w) :
    s ≠ p := by
  rintro rfl
  obtain ⟨h1, h2, h3, h4⟩ := hp
  rcases hs with ⟨-, h | h⟩ | ⟨-, h | h⟩ <;> linarith

theorem rectInt_inv_sub_sq {z w p : ℂ} (hp : p ∈ rectOpen z w) :
    rectInt (fun s => ((s - p) ^ 2)⁻¹) z w = 0 := by
  apply rectInt_eq_zero_of_primitive (F := fun s => -(s - p)⁻¹)
  · intro s hs
    have hne : s - p ≠ 0 := sub_ne_zero.2 (ne_of_mem_bdry_of_mem_open hs hp)
    have hd := ((hasDerivAt_inv hne).comp_sub_const s p).neg
    rw [neg_neg] at hd
    exact hd
  · intro s hs
    have hne : s - p ≠ 0 := sub_ne_zero.2 (ne_of_mem_bdry_of_mem_open hs hp)
    exact ContinuousAt.inv₀ (by fun_prop) (pow_ne_zero 2 hne)

lemma log_sub_log_neg_of_im_pos {a : ℂ} (ha : 0 < a.im) : Complex.log a - Complex.log (-a) = π * I := by
  have h := Complex.arg_neg_eq_arg_sub_pi_of_im_pos ha
  apply Complex.ext
  · simp [Complex.log_re]
  · simp [Complex.log_im, h]

lemma log_neg_sub_log_of_im_neg {b : ℂ} (hb : b.im < 0) : Complex.log (-b) - Complex.log b = π * I := by
  have h := Complex.arg_neg_eq_arg_add_pi_of_im_neg hb
  apply Complex.ext
  · simp [Complex.log_re]
  · simp [Complex.log_im, h]

theorem rectInt_inv_sub {z w p : ℂ} (hp : p ∈ rectOpen z w) :
    rectInt (fun s => (s - p)⁻¹) z w = 2 * π * I := by
  obtain ⟨h1, h2, h3, h4⟩ := id hp
  have hcont : ∀ s ∈ rectBdry z w, ContinuousAt (fun s => (s - p)⁻¹) s := fun s hs =>
    ContinuousAt.inv₀ (by fun_prop) (sub_ne_zero.2 (ne_of_mem_bdry_of_mem_open hs hp))
  have hL : ∀ s, s - p ∈ slitPlane → HasDerivAt (fun s => Complex.log (s - p)) ((s - p)⁻¹) s := by
    intro s hs
    simpa using ((hasDerivAt_id s).sub_const p).clog hs
  have hM : ∀ s, p - s ∈ slitPlane → HasDerivAt (fun s => Complex.log (p - s)) ((s - p)⁻¹) s := by
    intro s hs
    convert ((hasDerivAt_id s).const_sub p).clog hs using 1
    simp only [id_eq]
    rw [neg_div, ← div_neg, neg_sub, one_div]
    rfl
  unfold rectInt
  rw [hint_of_hasDerivAt (F := fun s => Complex.log (s - p)) (f := fun s => (s - p)⁻¹)
      (a₁ := z.re) (a₂ := w.re) (b := z.im)
      (fun x _ => hL _ (mem_slitPlane_iff.2 (Or.inr (by intro h; simp at h; linarith))))
      (fun x hx => hcont _ (hseg_mem_bdry_bot hx)),
    hint_of_hasDerivAt (F := fun s => Complex.log (s - p)) (f := fun s => (s - p)⁻¹)
      (a₁ := z.re) (a₂ := w.re) (b := w.im)
      (fun x _ => hL _ (mem_slitPlane_iff.2 (Or.inr (by intro h; simp at h; linarith))))
      (fun x hx => hcont _ (hseg_mem_bdry_top hx)),
    vint_of_hasDerivAt (F := fun s => Complex.log (s - p)) (f := fun s => (s - p)⁻¹)
      (a := w.re) (b₁ := z.im) (b₂ := w.im)
      (fun y _ => hL _ (mem_slitPlane_iff.2 (Or.inl (by simp; linarith))))
      (fun y hy => hcont _ (vseg_mem_bdry_right hy)),
    vint_of_hasDerivAt (F := fun s => Complex.log (p - s)) (f := fun s => (s - p)⁻¹)
      (a := z.re) (b₁ := z.im) (b₂ := w.im)
      (fun y _ => hM _ (mem_slitPlane_iff.2 (Or.inl (by simp; linarith))))
      (fun y hy => hcont _ (vseg_mem_bdry_left hy))]
  have e1 := log_sub_log_neg_of_im_pos (a := (z.re : ℂ) + w.im * I - p) (by simp; linarith)
  have e2 := log_neg_sub_log_of_im_neg (b := (z.re : ℂ) + z.im * I - p) (by simp; linarith)
  rw [neg_sub] at e1 e2
  beta_reduce
  linear_combination e1 + e2

lemma sides_integrable {f : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectBdry z w)) :
    IntervalIntegrable (fun x : ℝ => f (x + z.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun x : ℝ => f (x + w.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun y : ℝ => f (w.re + y * I)) volume z.im w.im ∧
    IntervalIntegrable (fun y : ℝ => f (z.re + y * I)) volume z.im w.im := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hf.comp (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + z.im * I).continuousOn
      fun x hx => hseg_mem_bdry_bot hx).intervalIntegrable
  · exact (hf.comp (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + w.im * I).continuousOn
      fun x hx => hseg_mem_bdry_top hx).intervalIntegrable
  · exact (hf.comp (by fun_prop : Continuous fun y : ℝ => (w.re : ℂ) + y * I).continuousOn
      fun y hy => vseg_mem_bdry_right hy).intervalIntegrable
  · exact (hf.comp (by fun_prop : Continuous fun y : ℝ => (z.re : ℂ) + y * I).continuousOn
      fun y hy => vseg_mem_bdry_left hy).intervalIntegrable

lemma rectInt_congr {f g : ℂ → ℂ} {z w : ℂ} (h : EqOn f g (rectBdry z w)) :
    rectInt f z w = rectInt g z w := by
  unfold rectInt
  rw [intervalIntegral.integral_congr (fun x hx => h (hseg_mem_bdry_bot hx)),
    intervalIntegral.integral_congr (fun x hx => h (hseg_mem_bdry_top hx)),
    intervalIntegral.integral_congr (fun y hy => h (vseg_mem_bdry_right hy)),
    intervalIntegral.integral_congr (fun y hy => h (vseg_mem_bdry_left hy))]

lemma rectInt_add {f g : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectBdry z w))
    (hg : ContinuousOn g (rectBdry z w)) :
    rectInt (fun s => f s + g s) z w = rectInt f z w + rectInt g z w := by
  obtain ⟨f1, f2, f3, f4⟩ := sides_integrable hf
  obtain ⟨g1, g2, g3, g4⟩ := sides_integrable hg
  unfold rectInt
  beta_reduce
  rw [intervalIntegral.integral_add f1 g1, intervalIntegral.integral_add f2 g2,
    intervalIntegral.integral_add f3 g3, intervalIntegral.integral_add f4 g4]
  simp only [smul_eq_mul]
  ring

lemma rectInt_const_mul (c : ℂ) (f : ℂ → ℂ) (z w : ℂ) :
    rectInt (fun s => c * f s) z w = c * rectInt f z w := by
  unfold rectInt
  beta_reduce
  simp only [intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

lemma rectInt_zero (z w : ℂ) : rectInt (fun _ => 0) z w = 0 := by
  unfold rectInt
  simp

lemma rectInt_finset_sum {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) {z w : ℂ}
    (hF : ∀ i ∈ S, ContinuousOn (F i) (rectBdry z w)) :
    rectInt (fun s => ∑ i ∈ S, F i s) z w = ∑ i ∈ S, rectInt (F i) z w := by
  classical
  revert hF
  refine Finset.induction_on S ?_ ?_
  · intro _
    simp only [Finset.sum_empty]
    exact rectInt_zero z w
  · intro a S ha ih hF
    simp only [Finset.sum_insert ha]
    rw [rectInt_add (hF a (Finset.mem_insert_self a S))
      (continuousOn_finsetSum _ fun i hi => hF i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))]

lemma mem_rectClosed {z w s : ℂ} :
    s ∈ rectClosed z w ↔ (z.re ≤ s.re ∧ s.re ≤ w.re) ∧ (z.im ≤ s.im ∧ s.im ≤ w.im) := by
  simp [rectClosed, Complex.mem_reProdIm]

lemma rectOpen_eq (z w : ℂ) : rectOpen z w = Ioo z.re w.re ×ℂ Ioo z.im w.im := by
  ext s
  simp [rectOpen, Complex.mem_reProdIm, and_assoc]

lemma rectClosed_mem_nhds {z w p : ℂ} (hp : p ∈ rectOpen z w) : rectClosed z w ∈ 𝓝 p := by
  have ho : IsOpen (rectOpen z w) := by
    rw [rectOpen_eq]
    exact isOpen_Ioo.reProdIm isOpen_Ioo
  refine Filter.mem_of_superset (ho.mem_nhds hp) fun s hs => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hs
  exact mem_rectClosed.2 ⟨⟨h1.le, h2.le⟩, h3.le, h4.le⟩

lemma rectBdry_subset {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im) :
    rectBdry z w ⊆ rectClosed z w := by
  intro s hs
  rw [mem_rectClosed]
  rcases hs with ⟨hr, hi⟩ | ⟨hi, hr⟩
  · rw [uIcc_of_le hre, Set.mem_Icc] at hr
    rcases hi with hi | hi <;> exact ⟨hr, by constructor <;> linarith⟩
  · rw [uIcc_of_le him, Set.mem_Icc] at hi
    rcases hr with hr | hr <;> exact ⟨by constructor <;> linarith, hi⟩

lemma le_of_mem_rectOpen {z w p : ℂ} (hp : p ∈ rectOpen z w) : z.re ≤ w.re ∧ z.im ≤ w.im := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  exact ⟨by linarith, by linarith⟩

theorem rectInt_eq_zero_of_differentiableOn {f : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re)
    (him : z.im ≤ w.im) (hf : DifferentiableOn ℂ f (rectClosed z w)) : rectInt f z w = 0 := by
  have e : rectClosed z w = uIcc z.re w.re ×ℂ uIcc z.im w.im := by
    rw [rectClosed, uIcc_of_le hre, uIcc_of_le him]
  rw [e] at hf
  unfold rectInt
  exact Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w hf

lemma continuousOn_div_sub {h : ℂ → ℂ} {z w p : ℂ} (hp : p ∈ rectOpen z w)
    (hh : ContinuousOn h (rectBdry z w)) : ContinuousOn (fun s => h s / (s - p)) (rectBdry z w) :=
  hh.div (continuousOn_id.sub continuousOn_const) fun s hs =>
    sub_ne_zero.2 (ne_of_mem_bdry_of_mem_open hs hp)

lemma continuousOn_div_sub_sq {h : ℂ → ℂ} {z w p : ℂ} (hp : p ∈ rectOpen z w)
    (hh : ContinuousOn h (rectBdry z w)) :
    ContinuousOn (fun s => h s / (s - p) ^ 2) (rectBdry z w) :=
  hh.div ((continuousOn_id.sub continuousOn_const).pow 2) fun s hs =>
    pow_ne_zero 2 (sub_ne_zero.2 (ne_of_mem_bdry_of_mem_open hs hp))

lemma continuousOn_bdry {h : ℂ → ℂ} {z w p : ℂ} (hp : p ∈ rectOpen z w)
    (hh : DifferentiableOn ℂ h (rectClosed z w)) : ContinuousOn h (rectBdry z w) :=
  hh.continuousOn.mono (rectBdry_subset (le_of_mem_rectOpen hp).1 (le_of_mem_rectOpen hp).2)

theorem rectInt_div_sub {h : ℂ → ℂ} {z w p : ℂ} (hp : p ∈ rectOpen z w)
    (hh : DifferentiableOn ℂ h (rectClosed z w)) :
    rectInt (fun s => h s / (s - p)) z w = 2 * π * I * h p := by
  obtain ⟨hre, him⟩ := le_of_mem_rectOpen hp
  have hN := rectClosed_mem_nhds hp
  have hsub := rectBdry_subset hre him
  have hdc : ContinuousOn (dslope h p) (rectClosed z w) :=
    (continuousOn_dslope hN).2 ⟨hh.continuousOn, hh.differentiableAt hN⟩
  have hz : rectInt (dslope h p) z w = 0 := by
    have e : rectClosed z w = uIcc z.re w.re ×ℂ uIcc z.im w.im := by
      rw [rectClosed, uIcc_of_le hre, uIcc_of_le him]
    unfold rectInt
    refine Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable _ z w {p}
      (Set.countable_singleton p) (e ▸ hdc) ?_
    intro x hx
    rw [min_eq_left hre, max_eq_right hre, min_eq_left him, max_eq_right him] at hx
    obtain ⟨hx1, hx2⟩ := hx
    have hxo : x ∈ rectOpen z w := by
      rw [rectOpen_eq]
      exact hx1
    exact (differentiableAt_dslope_of_ne hx2).2 (hh.differentiableAt (rectClosed_mem_nhds hxo))
  have hinv : ContinuousOn (fun s => h p * (s - p)⁻¹) (rectBdry z w) :=
    continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun s hs =>
      sub_ne_zero.2 (ne_of_mem_bdry_of_mem_open hs hp))
  have hcong : EqOn (fun s => h s / (s - p)) (fun s => dslope h p s + h p * (s - p)⁻¹)
      (rectBdry z w) := by
    intro s hs
    have hne : s - p ≠ 0 := sub_ne_zero.2 (ne_of_mem_bdry_of_mem_open hs hp)
    simp only
    rw [dslope_of_ne _ (sub_ne_zero.1 hne), slope_def_field, div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [rectInt_congr hcong, rectInt_add (hdc.mono hsub) hinv, hz, rectInt_const_mul,
    rectInt_inv_sub hp]
  ring

theorem rectInt_div_sub_sq {h : ℂ → ℂ} {z w p : ℂ} (hp : p ∈ rectOpen z w)
    (hh : DifferentiableOn ℂ h (rectClosed z w)) :
    rectInt (fun s => h s / (s - p) ^ 2) z w = 2 * π * I * deriv h p := by
  obtain ⟨hre, him⟩ := le_of_mem_rectOpen hp
  have hN := rectClosed_mem_nhds hp
  have hsub := rectBdry_subset hre him
  have hd : DifferentiableOn ℂ (dslope h p) (rectClosed z w) :=
    (Complex.differentiableOn_dslope hN).2 hh
  have hinv : ContinuousOn (fun s => h p * ((s - p) ^ 2)⁻¹) (rectBdry z w) :=
    continuousOn_const.mul (ContinuousOn.inv₀ ((continuousOn_id.sub continuousOn_const).pow 2)
      fun s hs => pow_ne_zero 2 (sub_ne_zero.2 (ne_of_mem_bdry_of_mem_open hs hp)))
  have hcong : EqOn (fun s => h s / (s - p) ^ 2)
      (fun s => dslope h p s / (s - p) + h p * ((s - p) ^ 2)⁻¹) (rectBdry z w) := by
    intro s hs
    have hne : s - p ≠ 0 := sub_ne_zero.2 (ne_of_mem_bdry_of_mem_open hs hp)
    simp only
    rw [dslope_of_ne _ (sub_ne_zero.1 hne), slope_def_field, div_div, ← sq, div_eq_mul_inv,
      div_eq_mul_inv]
    ring
  rw [rectInt_congr hcong, rectInt_add (continuousOn_div_sub hp (hd.continuousOn.mono hsub)) hinv,
    rectInt_div_sub hp hd, rectInt_const_mul, rectInt_inv_sub_sq hp, dslope_same]
  ring

theorem rect_residue_gen {z w : ℂ} {H E : ℂ → ℂ} (Z : Finset ℂ) (wt : ℂ → ℂ) (e : ℂ)
    (h0 : (0 : ℂ) ∈ rectOpen z w) (hH : DifferentiableOn ℂ H (rectClosed z w))
    (hE : DifferentiableOn ℂ E (rectClosed z w)) (hZ : ∀ ρ ∈ Z, ρ ≠ 0 ∧ ρ ∈ rectOpen z w) :
    rectInt (fun s => (H s + (∑ ρ ∈ Z, wt ρ / (s - ρ)) + e / s) * (E s / s)) z w =
      2 * π * I * (H 0 * E 0 + (∑ ρ ∈ Z, wt ρ * ((E ρ - E 0) / ρ)) + e * deriv E 0) := by
  obtain ⟨hre, him⟩ := le_of_mem_rectOpen h0
  have hsub := rectBdry_subset hre him
  have hEb : ContinuousOn E (rectBdry z w) := hE.continuousOn.mono hsub
  have hA : ContinuousOn (fun s => H s * E s / (s - 0)) (rectBdry z w) :=
    continuousOn_div_sub h0 ((hH.mul hE).continuousOn.mono hsub)
  have hT : ∀ ρ ∈ Z, ContinuousOn
      (fun s => wt ρ / ρ * (E s / (s - ρ)) + -(wt ρ / ρ) * (E s / (s - 0))) (rectBdry z w) :=
    fun ρ hρ => (continuousOn_const.mul (continuousOn_div_sub (hZ ρ hρ).2 hEb)).add
      (continuousOn_const.mul (continuousOn_div_sub h0 hEb))
  have hB : ContinuousOn
      (fun s => ∑ ρ ∈ Z, (wt ρ / ρ * (E s / (s - ρ)) + -(wt ρ / ρ) * (E s / (s - 0))))
      (rectBdry z w) := continuousOn_finsetSum _ hT
  have hC : ContinuousOn (fun s => e * (E s / (s - 0) ^ 2)) (rectBdry z w) :=
    continuousOn_const.mul (continuousOn_div_sub_sq h0 hEb)
  have hcong : EqOn (fun s => (H s + (∑ ρ ∈ Z, wt ρ / (s - ρ)) + e / s) * (E s / s))
      (fun s => H s * E s / (s - 0) +
        (∑ ρ ∈ Z, (wt ρ / ρ * (E s / (s - ρ)) + -(wt ρ / ρ) * (E s / (s - 0)))) +
        e * (E s / (s - 0) ^ 2)) (rectBdry z w) := by
    intro s hs
    have hs0 : s ≠ 0 := ne_of_mem_bdry_of_mem_open hs h0
    simp only [sub_zero]
    rw [add_mul, add_mul, Finset.sum_mul]
    have hterm : ∀ ρ ∈ Z, wt ρ / (s - ρ) * (E s / s) =
        wt ρ / ρ * (E s / (s - ρ)) + -(wt ρ / ρ) * (E s / s) := by
      intro ρ hρ
      have hρ0 := (hZ ρ hρ).1
      have hsρ : s - ρ ≠ 0 := sub_ne_zero.2 (ne_of_mem_bdry_of_mem_open hs (hZ ρ hρ).2)
      field_simp
      ring
    rw [Finset.sum_congr rfl hterm]
    congr 1
    · rw [mul_div_assoc]
    · rw [div_mul_div_comm, ← sq, mul_div_assoc]
  have hsum : ∀ ρ ∈ Z, rectInt (fun s => wt ρ / ρ * (E s / (s - ρ)) + -(wt ρ / ρ) * (E s / (s - 0))) z w =
      2 * π * I * (wt ρ * ((E ρ - E 0) / ρ)) := by
    intro ρ hρ
    rw [rectInt_add (f := fun s => wt ρ / ρ * (E s / (s - ρ))) (g := fun s => -(wt ρ / ρ) * (E s / (s - 0)))
      (continuousOn_const.mul (continuousOn_div_sub (hZ ρ hρ).2 hEb))
      (continuousOn_const.mul (continuousOn_div_sub h0 hEb)), rectInt_const_mul, rectInt_const_mul,
      rectInt_div_sub (hZ ρ hρ).2 hE, rectInt_div_sub h0 hE]
    ring
  rw [rectInt_congr hcong,
    rectInt_add (f := fun s => H s * E s / (s - 0) +
        ∑ ρ ∈ Z, (wt ρ / ρ * (E s / (s - ρ)) + -(wt ρ / ρ) * (E s / (s - 0))))
      (g := fun s => e * (E s / (s - 0) ^ 2)) (hA.add hB) hC,
    rectInt_add (f := fun s => H s * E s / (s - 0))
      (g := fun s => ∑ ρ ∈ Z, (wt ρ / ρ * (E s / (s - ρ)) + -(wt ρ / ρ) * (E s / (s - 0)))) hA hB, rectInt_finset_sum Z _ hT,
    rectInt_div_sub (h := fun s => H s * E s) h0 (hH.mul hE), rectInt_const_mul, rectInt_div_sub_sq h0 hE,
    Finset.sum_congr rfl hsum, ← Finset.mul_sum]
  ring

theorem rect_residue {z w : ℂ} {H : ℂ → ℂ} (Z : Finset ℂ) (wt : ℂ → ℂ) (e : ℂ) {u : ℝ} (hu : 0 < u)
    (h0 : (0 : ℂ) ∈ rectOpen z w) (hH : DifferentiableOn ℂ H (rectClosed z w))
    (hZ : ∀ ρ ∈ Z, ρ ≠ 0 ∧ ρ ∈ rectOpen z w) :
    rectInt (fun s => (H s + (∑ ρ ∈ Z, wt ρ / (s - ρ)) + e / s) * ((u : ℂ) ^ s / s)) z w =
      2 * π * I * (H 0 + (∑ ρ ∈ Z, wt ρ * (((u : ℂ) ^ ρ - 1) / ρ)) + e * Real.log u) := by
  have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu.ne'
  have hd : ∀ s : ℂ, HasDerivAt (fun s : ℂ => (u : ℂ) ^ s) ((u : ℂ) ^ s * Complex.log u) s :=
    fun s => (hasStrictDerivAt_const_cpow (Or.inl hu0)).hasDerivAt
  have hE : DifferentiableOn ℂ (fun s : ℂ => (u : ℂ) ^ s) (rectClosed z w) :=
    fun s _ => (hd s).differentiableAt.differentiableWithinAt
  rw [rect_residue_gen Z wt e h0 hH hE hZ]
  beta_reduce
  rw [(hd 0).deriv, ofReal_log hu.le]
  simp only [cpow_zero, mul_one, one_mul]

end PI.EF.Rect

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.RectIntEqZeroOfDifferentiableOn

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.RectProofs
section

namespace PI.EF

open Complex

theorem rectCauchy : RectCauchy := by
  intro x₀ x₁ y₀ y₁ h w h1 h2 h3 h4 hh
  exact Rect.rectInt_div_sub (z := ⟨x₀, y₀⟩) (w := ⟨x₁, y₁⟩) (p := w) ⟨h1, h2, h3, h4⟩ hh

theorem rectResidue : RectResidue := by
  intro x₀ x₁ y₀ y₁ H Z wt e u hu h1 h2 h3 h4 hH hZ
  exact Rect.rect_residue (z := ⟨x₀, y₀⟩) (w := ⟨x₁, y₁⟩) Z wt e hu
    ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩ hH
    (fun ρ hρ => ⟨(hZ ρ hρ).1, (hZ ρ hρ).2⟩)

end PI.EF

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.RectProofs

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.LStructA
section

noncomputable section

namespace PI.EF

open Complex Filter Topology Set

lemma logDeriv_local {f : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ)
    (hfin : analyticOrderAt f ρ ≠ ⊤) :
    ∃ k : ℂ → ℂ, AnalyticAt ℂ k ρ ∧ ∀ᶠ s in 𝓝[≠] ρ, f s ≠ 0 ∧
      logDeriv f s = (analyticOrderNatAt f ρ : ℂ) / (s - ρ) + k s := by
  have hn : analyticOrderAt f ρ = (analyticOrderNatAt f ρ : ℕ∞) := (Nat.cast_analyticOrderNatAt hfin).symm
  obtain ⟨g, hg, hg0, hfg⟩ := (hf.analyticOrderAt_eq_natCast).1 hn
  refine ⟨fun s => deriv g s / g s, hg.deriv.div hg hg0, ?_⟩
  have hU : ∀ᶠ z in 𝓝 ρ, (∀ᶠ w in 𝓝 z, f w = (w - ρ) ^ analyticOrderNatAt f ρ • g w) ∧
      g z ≠ 0 ∧ AnalyticAt ℂ g z :=
    hfg.eventually_nhds.and ((hg.continuousAt.eventually_ne hg0).and hg.eventually_analyticAt)
  filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with s hs hsne
  obtain ⟨hfs, hgs, hga⟩ := hs
  have hsr : s - ρ ≠ 0 := sub_ne_zero.2 hsne
  have hpow : (s - ρ) ^ analyticOrderNatAt f ρ ≠ 0 := pow_ne_zero _ hsr
  have hfs' : f s = (s - ρ) ^ analyticOrderNatAt f ρ * g s := by rw [hfs.self_of_nhds, smul_eq_mul]
  refine ⟨by rw [hfs']; exact mul_ne_zero hpow hgs, ?_⟩
  have hd : DifferentiableAt ℂ (fun w : ℂ => w - ρ) s := differentiableAt_id.sub_const ρ
  have hld : logDeriv f s = logDeriv (fun w => (w - ρ) ^ analyticOrderNatAt f ρ * g w) s := by
    rw [logDeriv_apply, logDeriv_apply,
      Filter.EventuallyEq.deriv_eq (hfs.mono fun w hw => by rw [hw, smul_eq_mul]), hfs']
  have hl : logDeriv (fun w : ℂ => w - ρ) s = 1 / (s - ρ) := by
    rw [logDeriv_apply, deriv_sub_const, deriv_id'']
  rw [hld]
  change logDeriv ((fun w : ℂ => (w - ρ) ^ analyticOrderNatAt f ρ) * g) s = _
  rw [logDeriv_mul (f := fun w => (w - ρ) ^ analyticOrderNatAt f ρ) s hpow hgs (hd.pow _)
    hga.differentiableAt, logDeriv_fun_pow hd, hl, logDeriv_apply]
  beta_reduce
  ring

theorem exists_regular_part {f : ℂ → ℂ} {K : Set ℂ} (hf : AnalyticOnNhd ℂ f K) (Z : Finset ℂ)
    (hZ0 : ∀ ρ ∈ Z, f ρ = 0) (hK : ∀ s ∈ K, f s = 0 → s ∈ Z)
    (hfin : ∀ ρ ∈ K, analyticOrderAt f ρ ≠ ⊤) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H K ∧ ∀ s ∈ K, f s ≠ 0 →
      logDeriv f s = H s + ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ) := by
  classical
  have hloc : ∀ ρ, ρ ∈ K → ∃ k : ℂ → ℂ, AnalyticAt ℂ k ρ ∧ ∀ᶠ s in 𝓝[≠] ρ, f s ≠ 0 ∧
      logDeriv f s = (analyticOrderNatAt f ρ : ℂ) / (s - ρ) + k s :=
    fun ρ hρ => logDeriv_local (hf ρ hρ) (hfin ρ hρ)
  choose! k hk hkev using hloc
  have hsumA : ∀ (W : Finset ℂ) (s0 : ℂ), s0 ∉ W →
      AnalyticAt ℂ (fun s => ∑ ρ ∈ W, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)) s0 := by
    intro W s0 hW
    have h := Finset.analyticAt_sum (𝕜 := ℂ) (c := s0) W
      (f := fun ρ (s : ℂ) => (analyticOrderNatAt f ρ : ℂ) / (s - ρ))
      (fun ρ hρ => analyticAt_const.div (analyticAt_id.sub analyticAt_const)
        (sub_ne_zero.2 fun h => hW (h ▸ hρ)))
    convert h using 1
    ext s
    simp [Finset.sum_apply]
  let H : ℂ → ℂ := fun s => if s ∈ Z ∧ s ∈ K then
      k s s - ∑ ρ ∈ Z.erase s, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)
    else logDeriv f s - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)
  refine ⟨H, ?_, ?_⟩
  · intro s0 hs0
    by_cases hz : s0 ∈ Z
    · have hRa : AnalyticAt ℂ
          (fun s => k s0 s - ∑ ρ ∈ Z.erase s0, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)) s0 :=
        (hk s0 hs0).sub (hsumA _ s0 (by simp))
      have h1 := hkev s0 hs0
      rw [eventually_nhdsWithin_iff] at h1
      have h2 : ∀ᶠ s in 𝓝 s0, s ∉ Z.erase s0 :=
        (Z.erase s0).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
      refine hRa.congr ?_
      filter_upwards [h1, h2] with s hs1 hs2
      by_cases hss : s = s0
      · subst hss
        simp only [H, if_pos (And.intro hz hs0)]
      · have hsZ : s ∉ Z := fun h => hs2 (Finset.mem_erase.2 ⟨hss, h⟩)
        obtain ⟨_, hl⟩ := hs1 hss
        simp only [H, hsZ, false_and, if_false]
        rw [hl, ← Finset.add_sum_erase Z _ hz]
        ring
    · have hf0 : f s0 ≠ 0 := fun h => hz (hK s0 hs0 h)
      have h2 : ∀ᶠ s in 𝓝 s0, s ∉ Z :=
        Z.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simpa using hz)
      have hA : AnalyticAt ℂ (fun s => logDeriv f s - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)) s0 := by
        refine AnalyticAt.sub ?_ (hsumA Z s0 hz)
        have e : logDeriv f = fun s => deriv f s / f s := funext fun s => logDeriv_apply f s
        rw [e]
        exact (hf s0 hs0).deriv.div (hf s0 hs0) hf0
      refine hA.congr ?_
      filter_upwards [h2] with s hs
      simp only [H, hs, false_and, if_false]
  · intro s _ hfs
    have hsZ : s ∉ Z := fun h => hfs (hZ0 s h)
    simp only [H, hsZ, false_and, if_false]
    ring

lemma finite_zeros_of_compact {f : ℂ → ℂ} (hf : Differentiable ℂ f) {x : ℂ} (hx : f x ≠ 0)
    {K : Set ℂ} (hK : IsCompact K) : (K ∩ f ⁻¹' {0}).Finite := by
  by_contra hinf
  obtain ⟨z, _, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK Set.inter_subset_left
  have hfr : ∃ᶠ w in 𝓝[≠] z, f w = 0 := by
    rw [accPt_iff_frequently] at hacc
    rw [Filter.Frequently, eventually_nhdsWithin_iff]
    intro h
    apply hacc
    filter_upwards [h] with w hw
    rintro ⟨hne, hw'⟩
    exact hw hne hw'.2
  have h0 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (fun w _ => hf.analyticAt w) isPreconnected_univ (Set.mem_univ z) hfr
  exact hx (h0 (Set.mem_univ x))

lemma order_ne_top_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) {x : ℂ} (hx : f x ≠ 0)
    (y : ℂ) : analyticOrderAt f y ≠ ⊤ := by
  intro htop
  rw [analyticOrderAt_eq_top] at htop
  have h0 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (fun w _ => hf.analyticAt w) isPreconnected_univ (Set.mem_univ y) htop
  exact hx (h0 (Set.mem_univ x))

end PI.EF

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.LStructA

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.LStructB
section

noncomputable section

namespace PI.EF

open Complex Filter Topology Set DirichletCharacter

section prim
variable {N : ℕ}

lemma factorsThrough_inv {χ : DirichletCharacter ℂ N} {d : ℕ} (h : χ.FactorsThrough d) :
    (χ⁻¹).FactorsThrough d := by
  obtain ⟨hd, χ₀, hχ⟩ := h
  exact ⟨hd, χ₀⁻¹, by rw [hχ, map_inv]⟩

lemma conductor_inv (χ : DirichletCharacter ℂ N) : (χ⁻¹).conductor = χ.conductor := by
  unfold DirichletCharacter.conductor
  congr 1
  ext d
  simp only [DirichletCharacter.conductorSet, Set.mem_setOf_eq]
  exact ⟨fun h => by simpa using factorsThrough_inv h, factorsThrough_inv⟩

lemma isPrimitive_inv {χ : DirichletCharacter ℂ N} (h : χ.IsPrimitive) : (χ⁻¹).IsPrimitive := by
  have h' : χ.conductor = N := h
  show (χ⁻¹).conductor = N
  rw [conductor_inv, h']

lemma level_eq_one_of_primitive_one [NeZero N] {χ : DirichletCharacter ℂ N} (h : χ.IsPrimitive)
    (h1 : χ = 1) : N = 1 := by
  have h' : χ.conductor = N := h
  rw [h1, DirichletCharacter.conductor_one] at h'
  exact h'.symm

end prim

variable {N : ℕ} [NeZero N]

lemma completed_ne_zero_right (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 ≤ s.re)
    (h1 : χ ≠ 1 ∨ s ≠ 1) : completedLFunction χ s ≠ 0 := by
  intro h0
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    norm_num at hs
  have h2 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs0)
  rw [h0, zero_div] at h2
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ h1 hs h2

lemma completed_ne_zero_left {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {s : ℂ}
    (hs : s.re ≤ 0) (h1 : χ ≠ 1 ∨ s ≠ 0) : completedLFunction χ s ≠ 0 := by
  intro h0
  have hp := (isPrimitive_inv hχ).completedLFunction_one_sub s
  rw [inv_inv, h0, mul_zero] at hp
  refine completed_ne_zero_right χ⁻¹ (s := 1 - s) (by simp; linarith) ?_ hp
  rcases h1 with h | h
  · left
    exact fun h' => h (inv_eq_one.mp h')
  · right
    intro h'
    apply h
    linear_combination -h'

theorem zeroLocus : ZeroLocus := by
  intro N _ χ hχ s hs hs1 hL
  by_cases hre1 : 1 ≤ s.re
  · exact absurd hL (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hs1) hre1)
  by_cases hre0 : 0 < s.re
  · left
    exact ⟨hre0, by linarith⟩
  push_neg at hre1 hre0
  right
  by_cases hc : s = 0 ∧ χ = 1
  · exfalso
    obtain ⟨rfl, rfl⟩ := hc
    have hN := level_eq_one_of_primitive_one hχ rfl
    subst hN
    rw [DirichletCharacter.LFunction_modOne_eq, riemannZeta_zero] at hL
    norm_num at hL
  have hc' : χ ≠ 1 ∨ s ≠ 0 := by tauto
  have hne := completed_ne_zero_left hχ hre0 hc'
  have hsN : s ≠ 0 ∨ N ≠ 1 := by
    rcases hc' with h | h
    · right
      intro hN
      subst hN
      exact h (DirichletCharacter.level_one χ)
    · left
      exact h
  have hdiv := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s hsN
  rw [hL, eq_comm, div_eq_zero_iff] at hdiv
  rcases hdiv with h | hg
  · exact absurd h hne
  rcases DirichletCharacter.even_or_odd χ with he | ho
  · rw [he.gammaFactor_def, Complex.Gammaℝ_eq_zero_iff] at hg
    obtain ⟨n, hn⟩ := hg
    have hre := congrArg Complex.re hn
    simp at hre
    have hn1 : (n : ℝ) < 1 := by linarith
    have hn0 : n = 0 := by exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast hn1)
    subst hn0
    simp at hn
    refine Or.inl ⟨hn, he, ?_⟩
    intro h1
    exact hc ⟨hn, h1⟩
  · rw [ho.gammaFactor_def, Complex.Gammaℝ_eq_zero_iff] at hg
    obtain ⟨n, hn⟩ := hg
    have hre := congrArg Complex.re hn
    simp at hre
    have hn1 : (n : ℝ) < 1 := by linarith
    have hn0 : n = 0 := by exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast hn1)
    subst hn0
    refine Or.inr ⟨?_, ho⟩
    simp at hn
    linear_combination hn

private lemma exists_differentiable_Gammaℝ_inv_eq_mul : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 0 ≠ 0 ∧
    ∀ z : ℂ, (Gammaℝ z)⁻¹ = z * g z := by
  refine ⟨fun s => (Real.pi : ℂ) ^ (s / 2) * (1 / 2 * (Complex.Gamma (s / 2 + 1))⁻¹), ?_, ?_, ?_⟩
  · refine Differentiable.mul ?_ ?_
    · exact (differentiable_id.div_const (2 : ℂ)).const_cpow
        (Or.inl (by exact_mod_cast Real.pi_ne_zero))
    · exact (differentiable_const _).mul
        (Complex.differentiable_one_div_Gamma.comp ((differentiable_id.div_const (2 : ℂ)).add_const 1))
  · simp [Complex.Gamma_one]
  · intro z
    rw [Complex.Gammaℝ_def, neg_div, Complex.cpow_neg, mul_inv, inv_inv]
    by_cases hz : z = 0
    · subst hz
      simp [Complex.Gamma_zero]
    · have key : (Complex.Gamma (z / 2))⁻¹ = z * (1 / 2 * (Complex.Gamma (z / 2 + 1))⁻¹) := by
        rw [Complex.Gamma_add_one _ (div_ne_zero hz two_ne_zero), mul_inv]
        have h2 : z * (1 / 2) * (z / 2)⁻¹ = 1 := by field_simp
        calc (Complex.Gamma (z / 2))⁻¹
            = (z * (1 / 2) * (z / 2)⁻¹) * (Complex.Gamma (z / 2))⁻¹ := by rw [h2, one_mul]
          _ = _ := by ring
      rw [key]
      ring

lemma order_Gammaℝ_inv_zero : analyticOrderAt (fun s : ℂ => (Gammaℝ s)⁻¹) 0 = 1 := by
  obtain ⟨g, hgd, hg0, hgz⟩ := exists_differentiable_Gammaℝ_inv_eq_mul
  show analyticOrderAt _ _ = ((1 : ℕ) : ℕ∞)
  rw [(Complex.differentiable_Gammaℝ_inv.analyticAt 0).analyticOrderAt_eq_natCast]
  refine ⟨g, hgd.analyticAt 0, hg0, ?_⟩
  filter_upwards with z
  rw [hgz z]
  simp

theorem mult_zero_of_even {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (he : χ.Even)
    (h1 : χ ≠ 1) : LFunction χ 0 = 0 ∧ analyticOrderNatAt (LFunction χ) 0 = 1 := by
  obtain ⟨g, hgd, hg0, hgz⟩ := exists_differentiable_Gammaℝ_inv_eq_mul
  have hN1 : N ≠ 1 := by
    intro hN
    subst hN
    exact h1 (DirichletCharacter.level_one χ)
  have hLeq : ∀ s, LFunction χ s = completedLFunction χ s * (s * g s) := by
    intro s
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr hN1),
      he.gammaFactor_def, div_eq_mul_inv, hgz]
  have hc0 : completedLFunction χ 0 ≠ 0 := completed_ne_zero_left hχ (by simp) (Or.inl h1)
  have hcd : Differentiable ℂ (completedLFunction χ) :=
    DirichletCharacter.differentiable_completedLFunction h1
  refine ⟨by rw [hLeq]; simp, ?_⟩
  have hLa : AnalyticAt ℂ (LFunction χ) 0 := (DirichletCharacter.differentiable_LFunction h1).analyticAt 0
  have hord : analyticOrderAt (LFunction χ) 0 = ((1 : ℕ) : ℕ∞) := by
    rw [hLa.analyticOrderAt_eq_natCast]
    refine ⟨fun s => completedLFunction χ s * g s, (hcd.mul hgd).analyticAt 0, mul_ne_zero hc0 hg0, ?_⟩
    filter_upwards with z
    rw [hLeq]
    simp only [sub_zero, pow_one, smul_eq_mul]
    ring
  simp [analyticOrderNatAt, hord]

end PI.EF

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.LStructB

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.LStructC
section

noncomputable section

namespace PI.EF

open Complex Filter Topology Set DirichletCharacter

lemma isCompact_rect (x₀ x₁ y₀ y₁ : ℝ) : IsCompact (rect x₀ x₁ y₀ y₁) :=
  isCompact_Icc.reProdIm isCompact_Icc

lemma mem_rect {x₀ x₁ y₀ y₁ : ℝ} {s : ℂ} :
    s ∈ rect x₀ x₁ y₀ y₁ ↔ (x₀ ≤ s.re ∧ s.re ≤ x₁) ∧ (y₀ ≤ s.im ∧ s.im ≤ y₁) := by
  simp only [rect, Complex.mem_reProdIm, Set.mem_Icc]

variable {N : ℕ} [NeZero N]

def Lent (χ : DirichletCharacter ℂ N) : ℂ → ℂ :=
  open Classical in if χ = 1 then LFunctionTrivChar₁ N else LFunction χ

lemma differentiable_Lent (χ : DirichletCharacter ℂ N) : Differentiable ℂ (Lent χ) := by
  unfold Lent
  split_ifs with h
  · exact differentiable_LFunctionTrivChar₁ N
  · exact differentiable_LFunction h

lemma Lent_of_ne {χ : DirichletCharacter ℂ N} (h : χ ≠ 1) : Lent χ = LFunction χ := by
  unfold Lent
  rw [if_neg h]

lemma Lent_one_apply {χ : DirichletCharacter ℂ N} (h : χ = 1) {s : ℂ} (hs : s ≠ 1) :
    Lent χ s = (s - 1) * LFunction χ s := by
  subst h
  unfold Lent
  rw [if_pos rfl]
  first
    | (rw [LFunctionTrivChar₁, Function.update_of_ne hs]; rfl)
    | (simp [LFunctionTrivChar₁, Function.update_of_ne hs])
    | (simp [LFunctionTrivChar₁, hs])

lemma Lent_two_ne_zero (χ : DirichletCharacter ℂ N) : Lent χ 2 ≠ 0 := by
  have h2 : (2 : ℂ) ≠ 1 := by norm_num
  have hL : LFunction χ 2 ≠ 0 := LFunction_ne_zero_of_one_le_re χ (Or.inr h2) (by norm_num)
  by_cases h : χ = 1
  · rw [Lent_one_apply h h2]
    exact mul_ne_zero (sub_ne_zero.mpr h2) hL
  · rw [Lent_of_ne h]
    exact hL

lemma Lent_one_ne_zero (χ : DirichletCharacter ℂ N) : Lent χ 1 ≠ 0 := by
  by_cases h : χ = 1
  · unfold Lent
    rw [if_pos h]
    exact LFunctionTrivChar₁_apply_one_ne_zero N
  · rw [Lent_of_ne h]
    exact LFunction_ne_zero_of_one_le_re χ (Or.inl h) (by simp)

lemma Lent_eq_zero_iff (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : s ≠ 1) :
    Lent χ s = 0 ↔ LFunction χ s = 0 := by
  by_cases h : χ = 1
  · rw [Lent_one_apply h hs, mul_eq_zero]
    simp [sub_eq_zero, hs]
  · rw [Lent_of_ne h]

lemma Lent_eventuallyEq {χ : DirichletCharacter ℂ N} (h : χ = 1) {s : ℂ} (hs : s ≠ 1) :
    Lent χ =ᶠ[𝓝 s] (fun z => z - 1) * LFunction χ := by
  filter_upwards [isOpen_ne.mem_nhds hs] with z hz
  rw [Lent_one_apply h hz]
  rfl

lemma order_Lent (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : s ≠ 1) :
    analyticOrderNatAt (Lent χ) s = analyticOrderNatAt (LFunction χ) s := by
  by_cases h : χ = 1
  · have hL : AnalyticAt ℂ (LFunction χ) s := by
      apply DifferentiableOn.analyticAt (s := {z | z ≠ 1})
      · intro z hz
        exact (differentiableAt_LFunction χ z (Or.inl hz)).differentiableWithinAt
      · exact isOpen_ne.mem_nhds hs
    have h1 : AnalyticAt ℂ (fun z : ℂ => z - 1) s := analyticAt_id.sub analyticAt_const
    have h0 : analyticOrderAt (fun z : ℂ => z - 1) s = 0 :=
      h1.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hs)
    unfold analyticOrderNatAt
    rw [analyticOrderAt_congr (Lent_eventuallyEq h hs), analyticOrderAt_mul h1 hL, h0, zero_add]
  · rw [Lent_of_ne h]

lemma logDeriv_Lent (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : s ≠ 1) (h0 : LFunction χ s ≠ 0) :
    logDeriv (LFunction χ) s = logDeriv (Lent χ) s - del1 χ / (s - 1) := by
  by_cases h : χ = 1
  · have hd : DifferentiableAt ℂ (LFunction χ) s := differentiableAt_LFunction χ s (Or.inl hs)
    have he := Lent_eventuallyEq h hs
    have h1 : logDeriv (Lent χ) s = logDeriv (fun z => (z - 1) * LFunction χ z) s := by
      unfold logDeriv
      simp only [Pi.div_apply]
      rw [he.deriv_eq, he.eq_of_nhds]
      rfl
    have h2 : logDeriv (fun z : ℂ => z - 1) s = 1 / (s - 1) := by
      simp [logDeriv_apply]
    have hdz : DifferentiableAt ℂ (fun z : ℂ => z - 1) s := differentiableAt_id.sub_const (1 : ℂ)
    rw [h1]
    change logDeriv (LFunction χ) s = logDeriv ((fun z : ℂ => z - 1) * LFunction χ) s - del1 χ / (s - 1)
    rw [logDeriv_mul (f := fun z : ℂ => z - 1) (g := LFunction χ) s
      (sub_ne_zero.mpr hs) h0 hdz hd, h2]
    simp only [del1, if_pos h]
    ring
  · rw [Lent_of_ne h]
    simp [del1, h]

theorem zerosFinite : ZerosFinite := by
  intro N _ χ hχ T
  have h := finite_zeros_of_compact (differentiable_Lent χ) (Lent_two_ne_zero χ)
    (isCompact_rect 0 1 (-T) T)
  refine h.subset ?_
  intro ρ hρ
  obtain ⟨hre0, hre1, him, hL⟩ := hρ
  have h1 : ρ ≠ 1 := fun e => by rw [e] at hre1; simp at hre1
  refine ⟨mem_rect.mpr ⟨⟨hre0.le, hre1.le⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · linarith [neg_abs_le ρ.im]
  · linarith [le_abs_self ρ.im]
  · exact (Lent_eq_zero_iff χ h1).mpr hL

theorem regularPart : RegularPart := by
  intro N _ χ hχ x₁ T' hx₁ hT' hNO
  classical
  have hSfin : (ZerosBelow χ T').Finite := zerosFinite N χ hχ T'

  obtain ⟨E0, hE0⟩ : ∃ E0 : Finset ℂ, E0 = if χ.Even ∧ χ ≠ 1 then {0} else ∅ := ⟨_, rfl⟩
  have hE0mem : ∀ ρ, ρ ∈ E0 ↔ ρ = 0 ∧ χ.Even ∧ χ ≠ 1 := by
    intro ρ
    rw [hE0]
    by_cases he : χ.Even ∧ χ ≠ 1
    · rw [if_pos he, Finset.mem_singleton]
      exact ⟨fun h => ⟨h, he⟩, fun h => h.1⟩
    · rw [if_neg he]
      simp only [Finset.notMem_empty, false_iff]
      exact fun h => he h.2
  have hre1 : ∀ ρ ∈ ZerosBelow χ T', ρ ≠ 1 := by
    intro ρ hρ e
    have h := hρ.2.1
    rw [e] at h
    simp at h
  have hZ0 : ∀ ρ ∈ hSfin.toFinset ∪ E0, Lent χ ρ = 0 := by
    intro ρ hρ
    rcases Finset.mem_union.mp hρ with h | h
    · have h' := hSfin.mem_toFinset.mp h
      exact (Lent_eq_zero_iff χ (hre1 ρ h')).mpr h'.2.2.2
    · obtain ⟨rfl, he, h1⟩ := (hE0mem ρ).mp h
      exact (Lent_eq_zero_iff χ zero_ne_one).mpr (mult_zero_of_even hχ he h1).1
  have hK : ∀ s ∈ rect (-1 / 2) x₁ (-T') T', Lent χ s = 0 → s ∈ hSfin.toFinset ∪ E0 := by
    intro s hs hz
    have hs1 : s ≠ 1 := fun e => Lent_one_ne_zero χ (e ▸ hz)
    have hL : LFunction χ s = 0 := (Lent_eq_zero_iff χ hs1).mp hz
    obtain ⟨⟨hsre0, hsre1⟩, him0, him1⟩ := mem_rect.mp hs
    rcases zeroLocus N χ hχ s (by linarith) hs1 hL with h | h | h
    · apply Finset.mem_union_left
      rw [hSfin.mem_toFinset]
      refine ⟨h.1, h.2, ?_, hL⟩
      have hle : |s.im| ≤ T' := abs_le.mpr ⟨him0, him1⟩
      exact lt_of_le_of_ne hle (hNO s h.1 h.2 hL)
    · exact Finset.mem_union_right _ ((hE0mem s).mpr h)
    · exfalso
      rw [h.1] at hsre0
      norm_num at hsre0
  have hf : AnalyticOnNhd ℂ (Lent χ) (rect (-1 / 2) x₁ (-T') T') := fun x _ =>
    (differentiable_Lent χ).analyticAt x
  have hfin : ∀ ρ ∈ rect (-1 / 2) x₁ (-T') T', analyticOrderAt (Lent χ) ρ ≠ ⊤ := fun ρ _ =>
    order_ne_top_of_entire (differentiable_Lent χ) (Lent_two_ne_zero χ) ρ
  obtain ⟨H, hH, hHeq⟩ := exists_regular_part hf (hSfin.toFinset ∪ E0) hZ0 hK hfin
  refine ⟨H, hH.differentiableOn, ?_⟩
  intro s hs hL0 hs1
  have hLe : Lent χ s ≠ 0 := fun e => hL0 ((Lent_eq_zero_iff χ hs1).mp e)
  have hdisj : Disjoint hSfin.toFinset E0 := by
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    have h1' := (hSfin.mem_toFinset.mp h1).1
    rw [((hE0mem ρ).mp h2).1] at h1'
    simp at h1'
  have hS : ∑ ρ ∈ hSfin.toFinset, (analyticOrderNatAt (Lent χ) ρ : ℂ) / (s - ρ) =
      ∑ ρ ∈ hSfin.toFinset, (mult χ ρ : ℂ) / (s - ρ) := by
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [order_Lent χ (hre1 ρ (hSfin.mem_toFinset.mp hρ))]
  have hE : ∑ ρ ∈ E0, (analyticOrderNatAt (Lent χ) ρ : ℂ) / (s - ρ) = eps0 χ / s := by
    rw [hE0]
    by_cases he : χ.Even ∧ χ ≠ 1
    · rw [if_pos he, Finset.sum_singleton, order_Lent χ zero_ne_one,
        (mult_zero_of_even hχ he.1 he.2).2]
      simp only [eps0, if_pos he]
      simp
    · rw [if_neg he]
      simp only [eps0, if_neg he]
      simp
  rw [logDeriv_Lent χ hs1 hL0, hHeq s hs hLe, Finset.sum_union hdisj,
    finsum_mem_eq_finite_toFinset_sum _ hSfin, hS, hE]
  ring

end PI.EF

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.LStructC

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.Contour
section

noncomputable section

namespace PI.EF

open Complex Filter Topology Set DirichletCharacter

lemma mem_rect_iff {x₀ x₁ y₀ y₁ : ℝ} {s : ℂ} :
    s ∈ rect x₀ x₁ y₀ y₁ ↔ (x₀ ≤ s.re ∧ s.re ≤ x₁) ∧ (y₀ ≤ s.im ∧ s.im ≤ y₁) := by
  rw [rect, Complex.mem_reProdIm]
  simp only [Set.mem_Icc]

lemma rectInt_congr_sides {f g : ℂ → ℂ} {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (h : ∀ s ∈ rect x₀ x₁ y₀ y₁, (s.re = x₀ ∨ s.re = x₁ ∨ s.im = y₀ ∨ s.im = y₁) → f s = g s) :
    rectInt f x₀ x₁ y₀ y₁ = rectInt g x₀ x₁ y₀ y₁ := by
  have hre : ∀ a b : ℝ, ((a : ℂ) + b * I).re = a := fun a b => by simp
  have him : ∀ a b : ℝ, ((a : ℂ) + b * I).im = b := fun a b => by simp
  have hxI := Set.uIcc_of_le hx
  have hyI := Set.uIcc_of_le hy
  have e1 : ∀ y : ℝ, y₀ ≤ y → y ≤ y₁ → (y = y₀ ∨ y = y₁) →
      (∫ x : ℝ in x₀..x₁, f (x + y * I)) = ∫ x : ℝ in x₀..x₁, g (x + y * I) := by
    intro y hy0 hy1 hyy
    refine intervalIntegral.integral_congr fun x hxm => ?_
    rw [hxI] at hxm
    apply h
    · rw [mem_rect_iff, hre, him]
      exact ⟨hxm, hy0, hy1⟩
    · rw [hre, him]
      rcases hyy with e | e
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
  have e2 : ∀ x : ℝ, x₀ ≤ x → x ≤ x₁ → (x = x₀ ∨ x = x₁) →
      (∫ y : ℝ in y₀..y₁, f (x + y * I)) = ∫ y : ℝ in y₀..y₁, g (x + y * I) := by
    intro x hx0 hx1 hxx
    refine intervalIntegral.integral_congr fun y hym => ?_
    rw [hyI] at hym
    apply h
    · rw [mem_rect_iff, hre, him]
      exact ⟨⟨hx0, hx1⟩, hym⟩
    · rw [hre, him]
      rcases hxx with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
  unfold rectInt
  rw [e1 y₀ le_rfl hy (Or.inl rfl), e1 y₁ hy le_rfl (Or.inr rfl), e2 x₁ hx le_rfl (Or.inr rfl),
    e2 x₀ le_rfl hx (Or.inl rfl)]

theorem glueContour : GlueContour := by
  intro hR hZ hF N _ χ hχ u T' H hu hT hno hreg
  have hlog : 0 < Real.log u := Real.log_pos (by linarith)
  have hc : 1 < cLine u := by
    unfold cLine
    have := one_div_pos.2 hlog
    linarith
  have hfin := hF N χ hχ T'
  set S := hfin.toFinset with hS
  have hmemS : ∀ ρ, ρ ∈ S ↔ ρ ∈ ZerosBelow χ T' := fun ρ => hfin.mem_toFinset
  have h1S : (1 : ℂ) ∉ S := by
    rw [hmemS]
    intro h
    have := h.2.1
    simp at this
  set Z := insert (1 : ℂ) S with hZdef
  set wt : ℂ → ℂ := fun ρ => if ρ = 1 then -del1 χ else (mult χ ρ : ℂ) with hwt
  have hfs : ∀ g : ℂ → ℂ, (∑ᶠ ρ ∈ ZerosBelow χ T', g ρ) = ∑ ρ ∈ S, g ρ := fun g =>
    finsum_mem_eq_finite_toFinset_sum g hfin

  have hsumZ : ∀ F : ℂ → ℂ → ℂ, ∑ ρ ∈ Z, F (wt ρ) ρ = F (-del1 χ) 1 + ∑ ρ ∈ S, F (mult χ ρ) ρ := by
    intro F
    rw [hZdef, Finset.sum_insert h1S]
    congr 1
    · simp [hwt]
    · refine Finset.sum_congr rfl fun ρ hρ => ?_
      have : ρ ≠ 1 := fun e => h1S (e ▸ hρ)
      simp [hwt, this]

  have hbd : rectInt (fun s => logDeriv (DirichletCharacter.LFunction χ) s * ((u : ℂ) ^ s / s))
        (-1 / 2) (cLine u) (-T') T' =
      rectInt (fun s => (H s + (∑ ρ ∈ Z, wt ρ / (s - ρ)) + eps0 χ / s) * ((u : ℂ) ^ s / s))
        (-1 / 2) (cLine u) (-T') T' := by
    apply rectInt_congr_sides (by linarith) (by linarith)
    intro s hs hside
    have hs' := mem_rect_iff.1 hs
    have hs1 : s ≠ 1 := by
      intro e
      have r1 : s.re = 1 := by rw [e]; simp
      have i1 : s.im = 0 := by rw [e]; simp
      rcases hside with e' | e' | e' | e' <;> linarith
    have hL : DirichletCharacter.LFunction χ s ≠ 0 := by
      intro h0
      rcases hZ N χ hχ s (by linarith [hs'.1.1]) hs1 h0 with h | ⟨h, -⟩ | ⟨h, -⟩
      · rcases hside with e | e | e | e
        · linarith [h.1]
        · linarith [h.2]
        · exact hno s h.1 h.2 h0 (by rw [e, abs_neg, abs_of_pos (by linarith)])
        · exact hno s h.1 h.2 h0 (by rw [e, abs_of_pos (by linarith)])
      · have r1 : s.re = 0 := by rw [h]; simp
        have i1 : s.im = 0 := by rw [h]; simp
        rcases hside with e' | e' | e' | e' <;> linarith
      · have r1 : s.re = -1 := by rw [h]; simp
        have i1 : s.im = 0 := by rw [h]; simp
        rcases hside with e' | e' | e' | e' <;> linarith
    rw [hreg.2 s hs hL hs1, hfs]
    have := hsumZ (fun w ρ => w / (s - ρ))
    rw [this]
    ring
  rw [hbd, hR (-1 / 2) (cLine u) (-T') T' H Z wt (eps0 χ) u (by linarith) (by norm_num) (by linarith)
    (by linarith) (by linarith) hreg.1 ?_]
  · have := hsumZ (fun w ρ => w * (((u : ℂ) ^ ρ - 1) / ρ))
    rw [this, zsum, hfs, hfs, Complex.cpow_one]
    have e : ∑ ρ ∈ S, (mult χ ρ : ℂ) * (((u : ℂ) ^ ρ - 1) / ρ) =
        ∑ ρ ∈ S, (mult χ ρ : ℂ) * ((u : ℂ) ^ ρ / ρ) - ∑ ρ ∈ S, (mult χ ρ : ℂ) / ρ := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ρ _ => by ring
    rw [e]
    ring
  · intro ρ hρ
    rw [hZdef, Finset.mem_insert] at hρ
    rcases hρ with e | hρ
    · subst e
      simp only [Complex.one_re, Complex.one_im]
      exact ⟨one_ne_zero, by norm_num, hc, by linarith, by linarith⟩
    · obtain ⟨h0, h1, him, -⟩ := (hmemS ρ).1 hρ
      rw [abs_lt] at him
      refine ⟨fun e => by rw [e] at h0; simp at h0, by linarith, by linarith, him.1, him.2⟩

end PI.EF

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.Contour

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.LogDerivBounds
section

noncomputable section

namespace PI.EF

open Complex DirichletCharacter

theorem norm_root_number_le_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ‖eps0 χ‖ ≤ 1 := by
  unfold PI.EF.eps0
  split_ifs <;> simp

theorem norm_character_correction_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ‖del1 χ‖ ≤ 1 := by
  unfold PI.EF.del1
  split_ifs <;> simp

theorem norm_near_sum_le {C : ℝ} (hC : ZerosWindowWith C) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) (s : ℂ) {d : ℝ} (hd : 0 < d)
    (h : ∀ ρ ∈ ZerosNear χ s.im, d ≤ ‖s - ρ‖) :
    ‖∑ᶠ ρ ∈ ZerosNear χ s.im, (mult χ ρ : ℂ) / (s - ρ)‖ ≤
      C * Real.log (N * (|s.im| + 2)) / d := by
  have hf := (hC N χ hχ s.im).1
  rw [finsum_mem_eq_finite_toFinset_sum _ hf]
  calc ‖∑ ρ ∈ hf.toFinset, (mult χ ρ : ℂ) / (s - ρ)‖
        ≤ ∑ ρ ∈ hf.toFinset, ‖(mult χ ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
    _ ≤ ∑ ρ ∈ hf.toFinset, (mult χ ρ : ℝ) / d := by
        apply Finset.sum_le_sum
        intro ρ hρ
        rw [norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd (h ρ ((Set.Finite.mem_toFinset hf).mp hρ))
    _ = (∑ ρ ∈ hf.toFinset, (mult χ ρ : ℝ)) / d := by rw [Finset.sum_div]
    _ ≤ C * Real.log (N * (|s.im| + 2)) / d := by
        apply div_le_div_of_nonneg_right _ hd.le
        rw [← finsum_mem_eq_finite_toFinset_sum _ hf]
        exact (hC N χ hχ s.im).2

private lemma norm_le_add_add_four_of_norm_sub_le {a b c e : ℂ} {x y : ℝ} (h1 : ‖a - b - c + e‖ ≤ x) (h2 : ‖b‖ ≤ y)
    (h3 : ‖c‖ ≤ 2) (h4 : ‖e‖ ≤ 2) : ‖a‖ ≤ x + y + 4 := by
  have e1 : a = (a - b - c + e) + b + c - e := by ring
  rw [e1]
  have k1 := norm_sub_le ((a - b - c + e) + b + c) e
  have k2 := norm_add_le ((a - b - c + e) + b) c
  have k3 := norm_add_le (a - b - c + e) b
  linarith

theorem norm_logDeriv_le {Cw Cl : ℝ} (hW : ZerosWindowWith Cw) (hL : LocalLemma Cl) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) (s : ℂ) (h1 : -1 / 2 ≤ s.re) (h2 : s.re ≤ 3)
    (h0 : LFunction χ s ≠ 0) (hs0 : 1 / 2 ≤ ‖s‖) (hs1 : 1 / 2 ≤ ‖s - 1‖) {d : ℝ} (hd : 0 < d)
    (h : ∀ ρ ∈ ZerosNear χ s.im, d ≤ ‖s - ρ‖) :
    ‖logDeriv (LFunction χ) s‖ ≤
      Cl * Real.log (N * (|s.im| + 2)) + Cw * Real.log (N * (|s.im| + 2)) / d + 4 := by
  have hs1' : s ≠ 1 := by
    rintro rfl
    norm_num at hs1
  have hmain := hL N χ hχ s h1 h2 h0 hs1'
  have hsum := norm_near_sum_le hW χ hχ s hd h
  have hE : ‖eps0 χ / s‖ ≤ 2 := by
    rw [norm_div, div_le_iff₀ (by linarith)]
    linarith [norm_root_number_le_one χ]
  have hD : ‖del1 χ / (s - 1)‖ ≤ 2 := by
    rw [norm_div, div_le_iff₀ (by linarith)]
    linarith [norm_character_correction_le χ]
  exact norm_le_add_add_four_of_norm_sub_le hmain hsum hE hD

theorem log_two_le_log {N : ℕ} [NeZero N] {x : ℝ} (hx : 2 ≤ x) : Real.log 2 ≤ Real.log (N * x) := by
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  exact Real.log_le_log (by norm_num) (by nlinarith)

theorem logDerivLeft_of {Cw Cl : ℝ} (hCw : 0 ≤ Cw) (hCl : 0 ≤ Cl) (hW : ZerosWindowWith Cw)
    (hL : LocalLemma Cl) (hZ : ZeroLocus) : LogDerivLeft (Cl + 2 * Cw + 6) := by
  unfold PI.EF.LogDerivLeft PI.EF.ZeroLocus at *
  intro N _ χ hχ t
  have hre : (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I).re = -1 / 2 := by norm_num
  have him : (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I).im = t := by norm_num
  have hne1 : ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I ≠ 1 := by
    intro a
    have := congrArg Complex.re a
    rw [hre] at this
    norm_num at this
  have hL0 : LFunction χ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 := by
    intro h0
    rcases hZ N χ hχ _ (by rw [hre]; norm_num) hne1 h0 with ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩
    · rw [hre] at a
      norm_num at a
    · have := congrArg Complex.re a
      rw [hre] at this
      norm_num at this
    · have := congrArg Complex.re a
      rw [hre] at this
      norm_num at this
  have hs0 : 1 / 2 ≤ ‖((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I‖ :=
    le_trans (by rw [hre]; norm_num) (Complex.abs_re_le_norm _)
  have hs1 : 1 / 2 ≤ ‖((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I - 1‖ :=
    le_trans (by rw [Complex.sub_re, hre, Complex.one_re]; norm_num) (Complex.abs_re_le_norm _)
  have hnear : ∀ ρ ∈ ZerosNear χ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I).im,
      1 / 2 ≤ ‖((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I - ρ‖ := by
    intro ρ hρ
    unfold PI.ZerosNear at hρ
    simp only [Set.mem_setOf_eq] at hρ
    obtain ⟨a1, a2, -, -⟩ := hρ
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, hre, abs_of_neg (by linarith)]
    linarith
  have key := norm_logDeriv_le hW hL χ hχ _ hre.symm.le (by rw [hre]; norm_num) hL0 hs0 hs1
    (by norm_num : (0 : ℝ) < 1 / 2) hnear
  rw [him] at key
  have hlog2 : Real.log 2 ≤ Real.log (N * (|t| + 2)) := log_two_le_log (by linarith [abs_nonneg t])
  have hl2 := Real.log_two_gt_d9
  refine le_trans key ?_
  calc Cl * Real.log (N * (|t| + 2)) + Cw * Real.log (N * (|t| + 2)) / (1 / 2) + 4
        = Cl * Real.log (N * (|t| + 2)) + 2 * Cw * Real.log (N * (|t| + 2)) + 4 := by ring
    _ ≤ Cl * Real.log (N * (|t| + 2)) + 2 * Cw * Real.log (N * (|t| + 2)) +
          6 * Real.log (N * (|t| + 2)) := by linarith
    _ = (Cl + 2 * Cw + 6) * Real.log (N * (|t| + 2)) := by ring

theorem norm_logDeriv_horiz {Cw Cl κ : ℝ} (hCw : 0 ≤ Cw) (hCl : 0 ≤ Cl) (hκ : 0 < κ)
    (hW : ZerosWindowWith Cw) (hL : LocalLemma Cl) (hZ : ZeroLocus) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) {T' : ℝ} (hT' : 2 ≤ T')
    (hg : GoodHeight χ κ T') (s : ℂ) (h1 : -1 / 2 ≤ s.re) (h2 : s.re ≤ 3) (him : |s.im| = T') :
    ‖logDeriv (LFunction χ) s‖ ≤ (4 * Cl + 2 * Cw * κ + 16) * Real.log (N * T') ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hℓ2 : Real.log 2 ≤ Real.log (N * T') := log_two_le_log hT'
  have hl2 := Real.log_two_gt_d9
  have hlogT2 : Real.log (N * (T' + 2)) ≤ 2 * Real.log (N * T') := by
    have e : 2 * Real.log (N * T') = Real.log ((N * T') ^ 2) := by
      rw [Real.log_pow]
      norm_num
    rw [e]
    apply Real.log_le_log (by nlinarith)
    have hN2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hT2 : T' + 2 ≤ T' ^ 2 := by nlinarith
    calc (N : ℝ) * (T' + 2) ≤ N * T' ^ 2 := mul_le_mul_of_nonneg_left hT2 (by linarith)
      _ ≤ N ^ 2 * T' ^ 2 := mul_le_mul_of_nonneg_right hN2 (by positivity)
      _ = (N * T') ^ 2 := by ring
  have hlogpos2 : 0 ≤ Real.log (N * (T' + 2)) := Real.log_nonneg (by nlinarith)
  unfold PI.EF.GoodHeight at hg
  set ℓ := Real.log (N * T') with hℓ
  have hℓpos : 0 < ℓ := by linarith
  have hd : 0 < 1 / (κ * ℓ) := one_div_pos.mpr (mul_pos hκ hℓpos)
  have hsim : 2 ≤ |s.im| := by rw [him]; exact hT'
  have hs0 : 1 / 2 ≤ ‖s‖ := by linarith [Complex.abs_im_le_norm s]
  have hs1 : 1 / 2 ≤ ‖s - 1‖ := by
    have := Complex.abs_im_le_norm (s - 1)
    rw [Complex.sub_im, Complex.one_im, sub_zero] at this
    linarith
  have hs1' : s ≠ 1 := by
    rintro rfl
    norm_num at hsim
  have hL0 : LFunction χ s ≠ 0 := by
    intro h0
    rcases hZ N χ hχ s (by linarith) hs1' h0 with ⟨a1, a2⟩ | ⟨a, _⟩ | ⟨a, _⟩
    · have := hg s a1 a2 h0
      rw [him, sub_self, abs_zero] at this
      linarith
    · rw [a] at hsim
      norm_num at hsim
    · rw [a] at hsim
      norm_num at hsim
  have hnear : ∀ ρ ∈ ZerosNear χ s.im, 1 / (κ * ℓ) ≤ ‖s - ρ‖ := by
    intro ρ hρ
    unfold PI.ZerosNear at hρ
    simp only [Set.mem_setOf_eq] at hρ
    obtain ⟨a1, a2, -, a4⟩ := hρ
    have hgρ := hg ρ a1 a2 a4
    have k1 : |(|ρ.im|) - T'| ≤ |s.im - ρ.im| := by
      rw [← him, abs_sub_comm]
      exact abs_abs_sub_abs_le_abs_sub s.im ρ.im
    have k2 : |s.im - ρ.im| ≤ ‖s - ρ‖ := by
      rw [← Complex.sub_im]
      exact Complex.abs_im_le_norm _
    linarith
  have key := norm_logDeriv_le hW hL χ hχ s h1 h2 hL0 hs0 hs1 hd hnear
  rw [him, div_div_eq_mul_div, div_one] at key
  refine le_trans key ?_
  have h_a : Cl * Real.log (N * (T' + 2)) ≤ Cl * (2 * ℓ) := mul_le_mul_of_nonneg_left hlogT2 hCl
  have h_b : 2 * ℓ ≤ 4 * ℓ ^ 2 := by nlinarith
  have h_c : Cl * (2 * ℓ) ≤ Cl * (4 * ℓ ^ 2) := mul_le_mul_of_nonneg_left h_b hCl
  have h_d : Cw * Real.log (N * (T' + 2)) * (κ * ℓ) ≤ Cw * (2 * ℓ) * (κ * ℓ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogT2 hCw) (mul_pos hκ hℓpos).le
  have h_e : 4 ≤ 16 * ℓ ^ 2 := by nlinarith
  nlinarith [h_a, h_c, h_d, h_e]

theorem logDerivHoriz_of {Cw Cl κ : ℝ} (hCw : 0 ≤ Cw) (hCl : 0 ≤ Cl) (hκ : 0 < κ)
    (hW : ZerosWindowWith Cw) (hL : LocalLemma Cl) (hZ : ZeroLocus) :
    LogDerivHoriz κ (4 * Cl + 2 * Cw * κ + 16) := by
  unfold PI.EF.LogDerivHoriz
  intro N _ χ hχ T' hT' hg σ h1 h2
  have hT0 : (0 : ℝ) ≤ T' := by linarith
  constructor
  · exact norm_logDeriv_horiz hCw hCl hκ hW hL hZ χ hχ hT' hg _ (by simpa using h1) (by simpa using h2)
      (by simp [abs_of_nonneg hT0])
  · exact norm_logDeriv_horiz hCw hCl hκ hW hL hZ χ hχ hT' hg _ (by simpa using h1) (by simpa using h2)
      (by simp [abs_of_nonneg hT0])

end PI.EF

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.LogDerivBounds

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.RegZero
section

noncomputable section

namespace PI.EF

open Complex DirichletCharacter Filter Topology

theorem regAtZero_of {Cw Cl : ℝ} (hW : ZerosWindowWith Cw) (hL : LocalLemma Cl) :
    RegAtZero (Cw + Cl) := by
  intro N _ χ hχ x₁ T' H hx₁ hT' hH
  classical
  obtain ⟨hZ0, hZ0sum⟩ := hW N χ hχ 0
  have hlog : Real.log (N * (|(0:ℝ)| + 2)) = Real.log (2 * N) := by
    rw [abs_zero, zero_add, mul_comm]
  have hne0 : ∀ ρ ∈ ZerosNear χ 0, ρ ≠ 0 := by
    rintro ρ hρ rfl
    have := hρ.1
    simp at this
  have hB : (ZerosBelow χ T').Finite := by
    refine ((Finset.Icc ⌊-T'⌋ ⌊T'⌋).finite_toSet.biUnion
      (fun k _ => (hW N χ hχ (k : ℝ)).1)).subset ?_
    intro ρ hρ
    obtain ⟨h1, h2, h3, h4⟩ := hρ
    rw [abs_lt] at h3
    refine Set.mem_iUnion₂.mpr ⟨⌊ρ.im⌋, ?_, h1, h2, ?_, h4⟩
    · rw [Finset.mem_coe, Finset.mem_Icc]
      exact ⟨Int.floor_mono h3.1.le, Int.floor_mono h3.2.le⟩
    · rw [abs_le]
      constructor <;> linarith [Int.floor_le ρ.im, Int.lt_floor_add_one ρ.im]
  have hneB : ∀ ρ ∈ ZerosBelow χ T', ρ ≠ 0 := by
    rintro ρ hρ rfl
    have := hρ.1
    simp at this
  have hofR : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h
  have h0rect : (0 : ℂ) ∈ rect (-1 / 2) x₁ (-T') T' := by
    show (0 : ℂ) ∈ Set.Icc (-1 / 2 : ℝ) x₁ ×ℂ Set.Icc (-T') T'
    rw [Complex.mem_reProdIm]
    simp only [Complex.zero_re, Complex.zero_im, Set.mem_Icc]
    constructor <;> constructor <;> linarith
  have hrect : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → (ε : ℂ) ∈ rect (-1 / 2) x₁ (-T') T' := by
    intro ε h1 h2
    show (ε : ℂ) ∈ Set.Icc (-1 / 2 : ℝ) x₁ ×ℂ Set.Icc (-T') T'
    rw [Complex.mem_reProdIm]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Set.mem_Icc]
    constructor <;> constructor <;> linarith
  have hHt : Tendsto (fun ε : ℝ => ‖H ε - H 0‖) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousWithinAt H (rect (-1 / 2) x₁ (-T') T') 0 :=
      hH.1.continuousOn.continuousWithinAt h0rect
    have hr : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝[rect (-1 / 2) x₁ (-T') T'] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hofR, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 / 2 by norm_num)] with ε hε
      exact hrect ε hε.1 hε.2
    have := ((hc.tendsto.comp hr).sub_const (H 0)).norm
    simpa using this
  have hevZ : ∀ᶠ ε : ℝ in 𝓝[>] 0, (ε : ℂ) ∉ ZerosNear χ 0 := by
    have hc : (ZerosNear χ 0)ᶜ ∈ 𝓝 (0 : ℂ) :=
      hZ0.isClosed.isOpen_compl.mem_nhds (fun h => hne0 0 h rfl)
    exact hofR.eventually_mem hc
  have hpt : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ‖(∑ᶠ ρ ∈ ZerosBelow χ T', (mult χ ρ : ℂ) / ρ) - H 0‖ ≤
        ‖H ε - H 0‖ + ‖(∑ᶠ ρ ∈ ZerosBelow χ T', (mult χ ρ : ℂ) / ρ) +
          ∑ᶠ ρ ∈ ZerosBelow χ T', (mult χ ρ : ℂ) / ((ε : ℂ) - ρ)‖ +
          Cl * Real.log (2 * N) + ‖∑ᶠ ρ ∈ ZerosNear χ 0, (mult χ ρ : ℂ) / ((ε : ℂ) - ρ)‖ := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 / 2 by norm_num), hevZ] with ε hε hεZ
    obtain ⟨hε0, hε1⟩ := hε
    have hLε : DirichletCharacter.LFunction χ ε ≠ 0 := by
      intro h
      apply hεZ
      refine ⟨?_, ?_, ?_, h⟩
      · simpa using hε0
      · simp only [Complex.ofReal_re]; linarith
      · simp
    have hε1' : (ε : ℂ) ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp only [Complex.ofReal_re, Complex.one_re] at this
      linarith
    have hreg := hH.2 ε (hrect ε hε0 hε1) hLε hε1'
    have hloc := hL N χ hχ ε (by simp only [Complex.ofReal_re]; linarith)
      (by simp only [Complex.ofReal_re]; linarith) hLε hε1'
    simp only [Complex.ofReal_im] at hloc
    rw [hlog] at hloc
    have key : (∑ᶠ ρ ∈ ZerosBelow χ T', (mult χ ρ : ℂ) / ρ) - H 0 =
        (H ε - H 0) + ((∑ᶠ ρ ∈ ZerosBelow χ T', (mult χ ρ : ℂ) / ρ) +
          ∑ᶠ ρ ∈ ZerosBelow χ T', (mult χ ρ : ℂ) / ((ε : ℂ) - ρ)) -
        (logDeriv (DirichletCharacter.LFunction χ) ε -
          (∑ᶠ ρ ∈ ZerosNear χ 0, (mult χ ρ : ℂ) / ((ε : ℂ) - ρ)) - eps0 χ / ε +
            del1 χ / (ε - 1)) -
        ∑ᶠ ρ ∈ ZerosNear χ 0, (mult χ ρ : ℂ) / ((ε : ℂ) - ρ) := by
      rw [hreg]; ring
    rw [key]
    have h4 : ∀ a b c d : ℂ, ‖a + b - c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := fun a b c d =>
      calc ‖a + b - c - d‖ ≤ ‖a + b - c‖ + ‖d‖ := norm_sub_le _ _
        _ ≤ ‖a + b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_add_le _ _
    refine (h4 _ _ _ _).trans ?_
    linarith [hloc]
  have hPt : Tendsto (fun ε : ℝ => ‖(∑ᶠ ρ ∈ ZerosBelow χ T', (mult χ ρ : ℂ) / ρ) +
      ∑ᶠ ρ ∈ ZerosBelow χ T', (mult χ ρ : ℂ) / ((ε : ℂ) - ρ)‖) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => ∑ ρ ∈ hB.toFinset,
        ((mult χ ρ : ℂ) / ρ + (mult χ ρ : ℂ) / ((ε : ℂ) - ρ))) (𝓝[>] 0)
        (𝓝 (∑ ρ ∈ hB.toFinset, ((mult χ ρ : ℂ) / ρ + (mult χ ρ : ℂ) / (0 - ρ)))) :=
      tendsto_finsetSum _ fun ρ hρ => tendsto_const_nhds.add
        (tendsto_const_nhds.div (hofR.sub_const ρ) (by
          rw [zero_sub, neg_ne_zero]; exact hneB ρ (by simpa using hρ)))
    have h0 : (∑ ρ ∈ hB.toFinset, ((mult χ ρ : ℂ) / ρ + (mult χ ρ : ℂ) / (0 - ρ))) = 0 :=
      Finset.sum_eq_zero fun ρ _ => by rw [zero_sub, div_neg, add_neg_cancel]
    rw [h0] at h
    have := h.norm
    rw [norm_zero] at this
    refine this.congr fun ε => ?_
    rw [finsum_mem_eq_finite_toFinset_sum _ hB, finsum_mem_eq_finite_toFinset_sum _ hB,
      Finset.sum_add_distrib]
  have hQt : Tendsto (fun ε : ℝ => ‖∑ᶠ ρ ∈ ZerosNear χ 0, (mult χ ρ : ℂ) / ((ε : ℂ) - ρ)‖)
      (𝓝[>] 0) (𝓝 ‖∑ ρ ∈ hZ0.toFinset, (mult χ ρ : ℂ) / (0 - ρ)‖) := by
    have h : Tendsto (fun ε : ℝ => ∑ ρ ∈ hZ0.toFinset, (mult χ ρ : ℂ) / ((ε : ℂ) - ρ))
        (𝓝[>] 0) (𝓝 (∑ ρ ∈ hZ0.toFinset, (mult χ ρ : ℂ) / (0 - ρ))) :=
      tendsto_finsetSum _ fun ρ hρ => tendsto_const_nhds.div (hofR.sub_const ρ) (by
        rw [zero_sub, neg_ne_zero]; exact hne0 ρ (by simpa using hρ))
    refine h.norm.congr fun ε => ?_
    rw [finsum_mem_eq_finite_toFinset_sum _ hZ0]
  have hlim := ((hHt.add hPt).add
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => Cl * Real.log (2 * N)) (𝓝[>] 0) _)).add hQt
  have hmain := ge_of_tendsto hlim hpt
  have hB1 : ZerosBelow χ 1 ⊆ ZerosNear χ 0 := by
    rintro ρ ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, by rw [sub_zero]; exact h3.le, h4⟩
  have hB1f : (ZerosBelow χ 1).Finite := hZ0.subset hB1
  have hQ0 : ‖∑ ρ ∈ hZ0.toFinset, (mult χ ρ : ℂ) / (0 - ρ)‖ ≤
      S1 χ + Cw * Real.log (2 * N) := by
    refine (norm_sum_le _ _).trans ?_
    have hn : ∀ ρ, ‖(mult χ ρ : ℂ) / (0 - ρ)‖ = (mult χ ρ : ℝ) / ‖ρ‖ := fun ρ => by
      rw [norm_div, zero_sub, norm_neg, Complex.norm_natCast]
    simp only [hn]
    rw [← Finset.sum_filter_add_sum_filter_not hZ0.toFinset (fun ρ => ρ ∈ ZerosBelow χ 1)]
    have hS1 : S1 χ = ∑ ρ ∈ hZ0.toFinset.filter (fun ρ => ρ ∈ ZerosBelow χ 1),
        (mult χ ρ : ℝ) / ‖ρ‖ := by
      unfold S1
      rw [finsum_mem_eq_finite_toFinset_sum _ hB1f]
      congr 1
      ext ρ
      simp only [Set.Finite.mem_toFinset, Finset.mem_filter]
      exact ⟨fun h => ⟨hB1 h, h⟩, fun h => h.2⟩
    have hrest : ∑ ρ ∈ hZ0.toFinset.filter (fun ρ => ρ ∉ ZerosBelow χ 1),
        (mult χ ρ : ℝ) / ‖ρ‖ ≤ Cw * Real.log (2 * N) := by
      calc _ ≤ ∑ ρ ∈ hZ0.toFinset.filter (fun ρ => ρ ∉ ZerosBelow χ 1), (mult χ ρ : ℝ) := by
            refine Finset.sum_le_sum fun ρ hρ => ?_
            rw [Finset.mem_filter] at hρ
            obtain ⟨hρ1, hρ2⟩ := hρ
            have hρZ : ρ ∈ ZerosNear χ 0 := by simpa using hρ1
            obtain ⟨h1, h2, h3, h4⟩ := hρZ
            have him : 1 ≤ |ρ.im| := by
              by_contra hlt
              push_neg at hlt
              exact hρ2 ⟨h1, h2, hlt, h4⟩
            exact div_le_self (Nat.cast_nonneg _) (him.trans (Complex.abs_im_le_norm ρ))
        _ ≤ ∑ ρ ∈ hZ0.toFinset, (mult χ ρ : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => Nat.cast_nonneg _)
        _ ≤ Cw * Real.log (2 * N) := by
            rw [← hlog, ← finsum_mem_eq_finite_toFinset_sum _ hZ0]
            exact hZ0sum
    linarith
  linarith

end PI.EF

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.RegZero

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.ShiftBoundOf
section

noncomputable section

namespace PI.EF

open Complex DirichletCharacter

theorem shiftBound_of {κ Cs Cr : ℝ} (hκ : 0 < κ) (hCs : 0 ≤ Cs) (hCr : 0 ≤ Cr) (hRP : RegularPart)
    (hCI : ContourIdentity) (hS : SidesBound κ Cs) (hR : RegAtZero Cr) :
    ShiftBound κ (Cs + Cr + 3) := by
  intro N _ χ hχ u T T' hT hTu hTT' hT'T hg
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hu2 : (2 : ℝ) ≤ u := hT.trans hTu
  have hT'2 : (2 : ℝ) ≤ T' := hT.trans hTT'
  have hT0 : (0 : ℝ) < T := by linarith
  have hlogNT : 0 < Real.log (N * T') := Real.log_pos (by nlinarith)
  have hNO : NoOrdinate χ T' := by
    intro ρ h1 h2 h3 heq
    have h4 := hg ρ h1 h2 h3
    rw [heq, sub_self, abs_zero] at h4
    have h5 : 0 < 1 / (κ * Real.log (N * T')) := by positivity
    linarith
  have hlogu : 0 < Real.log u := Real.log_pos (by linarith)
  have hx1 : 1 < cLine u := by
    unfold cLine
    have := one_div_pos.mpr hlogu
    linarith
  obtain ⟨H, hH⟩ := hRP N χ hχ (cLine u) T' hx1 (by linarith) hNO
  have hCIe := hCI N χ hχ u T' H hu2 hT'2 hNO hH
  have hSe := hS N χ hχ u T T' hT hTu hTT' hT'T hg
  have hRe := hR N χ hχ (cLine u) T' H hx1 hT'2 hH
  set R := rectInt (fun s => logDeriv (DirichletCharacter.LFunction χ) s * ((u : ℂ) ^ s / s))
    (-1 / 2) (cLine u) (-T') T' with hRdef
  set Z := ∑ᶠ ρ ∈ ZerosBelow χ T', (mult χ ρ : ℂ) / ρ with hZ
  set c : ℂ := 2 * Real.pi * I with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hcn : ‖c‖ = 2 * Real.pi := by
    rw [hc, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    norm_num
  have hA : vertInt χ u T' - del1 χ * u + zsum χ T' u =
      (R + c * vertInt χ u T') / c + (Z - H 0) - eps0 χ * (Real.log u : ℂ) - del1 χ := by
    rw [hCIe]
    field_simp
    ring
  rw [hA]
  have hE1 : ‖eps0 χ‖ ≤ 1 := by
    unfold eps0
    split_ifs <;> simp
  have hD1 : ‖del1 χ‖ ≤ 1 := by
    unfold del1
    split_ifs <;> simp
  have hS1 : 0 ≤ S1 χ := by
    unfold S1
    exact finsum_nonneg fun ρ => finsum_nonneg fun _ => by positivity
  have hNu : Real.log u ≤ Real.log (N * u) := Real.log_le_log (by positivity) (by nlinarith)
  have h2N : Real.log (2 * N) ≤ Real.log (N * u) := Real.log_le_log (by positivity) (by nlinarith)
  have hL : 1 ≤ u * Real.log (N * u * T) ^ 2 / T := by
    have h4 : (4 : ℝ) ≤ N * u * T := by
      calc (4 : ℝ) = 1 * 2 * 2 := by norm_num
        _ ≤ N * u * T := mul_le_mul (mul_le_mul hN1 hu2 (by norm_num) (by linarith)) hT (by norm_num)
          (by positivity)
    have hl4 : 1 ≤ Real.log (N * u * T) := by
      have h5 : Real.log 4 ≤ Real.log (N * u * T) := Real.log_le_log (by norm_num) h4
      have h6 : 1 < Real.log 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast
        linarith [Real.log_two_gt_d9]
      linarith
    have hsq : 1 ≤ Real.log (N * u * T) ^ 2 := by nlinarith
    rw [le_div_iff₀ hT0]
    nlinarith [mul_le_mul hTu hsq (by norm_num) (by linarith)]
  have hlogNu : 0 ≤ Real.log (N * u) := by linarith
  have hErr1 : 1 ≤ Err N u T := by unfold Err; linarith
  have hErr2 : Real.log u ≤ Err N u T := by unfold Err; linarith
  have hErr3 : Real.log (2 * N) ≤ Err N u T := by unfold Err; linarith
  have hmain : ‖(R + c * vertInt χ u T') / c‖ ≤ Cs * Err N u T := by
    rw [norm_div, hcn, div_le_iff₀ (by positivity)]
    calc ‖R + c * vertInt χ u T'‖ ≤ Cs * Err N u T := hSe
      _ ≤ Cs * Err N u T * (2 * Real.pi) :=
        le_mul_of_one_le_right (by positivity) (by linarith [Real.pi_gt_three])
  have heps : ‖eps0 χ * (Real.log u : ℂ)‖ ≤ Real.log u := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogu]
    exact mul_le_of_le_one_left hlogu.le hE1
  calc ‖(R + c * vertInt χ u T') / c + (Z - H 0) - eps0 χ * (Real.log u : ℂ) - del1 χ‖
      ≤ ‖(R + c * vertInt χ u T') / c‖ + ‖Z - H 0‖ + ‖eps0 χ * (Real.log u : ℂ)‖ + ‖del1 χ‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ Cs * Err N u T + (Cr * Real.log (2 * N) + S1 χ) + Real.log u + 1 := by
        gcongr
    _ ≤ (Cs + Cr + 3) * (Err N u T + S1 χ) := by
        nlinarith [mul_nonneg hCs hS1, mul_nonneg hCr hS1, mul_le_mul_of_nonneg_left hErr3 hCr]

end PI.EF

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.ShiftBoundOf

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.Assemble
section

noncomputable section

namespace PI.EF

theorem explicitFormula_of_local (hZW : PI.ZerosWindow) (hLL : ∃ C, 0 < C ∧ LocalLemma C)
    (hSides : GlueSides) : PI.ExplicitFormula := by
  obtain ⟨Cw, hCw, hW⟩ := hZW
  obtain ⟨Cl, hCl, hL⟩ := hLL
  have hκ0 : (0 : ℝ) < 12 * Cw + 4 := by linarith
  have hCI : ContourIdentity := glueContour rectResidue zeroLocus zerosFinite
  have hH : ∃ C, 0 < C ∧ LogDerivHoriz (12 * Cw + 4) C :=
    ⟨_, by have := mul_pos hCw hκ0; linarith, logDerivHoriz_of hCw.le hCl.le hκ0 hW hL zeroLocus⟩
  have hLf : ∃ C, 0 < C ∧ LogDerivLeft C := ⟨_, by linarith, logDerivLeft_of hCw.le hCl.le hW hL zeroLocus⟩
  obtain ⟨Cs, hCs, hS⟩ := hSides (12 * Cw + 4) hκ0 hH hLf
  exact explicitFormula_of_perron_shift (12 * Cw + 4)
    ⟨500, by norm_num, PK.perronL_of (by norm_num) (PK.perronTrunc_of PK.perron_kernel_single_term perronSumBound)⟩
    ⟨Cs + (Cw + Cl) + 3, by linarith,
      shiftBound_of hκ0 hCs.le (by linarith) regularPart hCI hS (regAtZero_of hW hL)⟩
    (goodHeightExists_of hCw.le hW)
    ⟨4 * Cw, by linarith, truncChange_of hCw.le hW⟩ zerosFinite

end PI.EF

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.Assemble

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.ContinuousInvSqrt
section

namespace PI.EF.PK

open Complex MeasureTheory intervalIntegral Real

lemma seg_bound (f : ℝ → ℂ) (K a b : ℝ) (hab : a ≤ b) (h : ∀ x, a ≤ x → x ≤ b → ‖f x‖ ≤ K) :
    ‖∫ x in a..b, f x‖ ≤ K * (b - a) := by
  have hK := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (C := K) (a := a) (b := b)
    (fun x hx => by
      rw [Set.uIoc_of_le hab] at hx
      exact h x hx.1.le hx.2)
  rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at hK

lemma continuous_inv_sqrt : Continuous fun t : ℝ => 2 * (√(1 + (2 * t) ^ 2))⁻¹ :=
  continuous_const.mul ((continuous_const.add ((continuous_const.mul continuous_id).pow 2)).sqrt.inv₀
    (fun t => (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + (2 * t) ^ 2)).ne'))

lemma integral_inv_sqrt (T : ℝ) :
    ∫ t in -T..T, 2 * (√(1 + (2 * t) ^ 2))⁻¹ = 2 * Real.arsinh (2 * T) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => Real.arsinh (2 * t)) (2 * (√(1 + (2 * t) ^ 2))⁻¹) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have h2 := (Real.hasDerivAt_arsinh (2 * t)).comp t h1
    rw [mul_comm _ (2 : ℝ)] at h2
    exact h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (continuous_inv_sqrt.intervalIntegrable _ _)]
  simp only [mul_neg, Real.arsinh_neg]
  ring

lemma arsinh_le (x : ℝ) (hx : 0 ≤ x) : Real.arsinh x ≤ Real.log (1 + 2 * x) := by
  have hs0 : 0 < √(1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs : √(1 + x ^ 2) ≤ 1 + x := by
    rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith
  unfold Real.arsinh
  exact Real.log_le_log (by linarith) (by linarith)

lemma norm_upow_div (u : ℝ) (hu : 1 ≤ u) (s : ℂ) (c m : ℝ) (hm : 0 < m) (hsc : s.re ≤ c)
    (hsm : m ≤ ‖s‖) : ‖(u : ℂ) ^ s / s‖ ≤ u ^ c / m := by
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
  exact div_le_div₀ (Real.rpow_pos_of_pos (by linarith) _).le
    (Real.rpow_le_rpow_of_exponent_le hu hsc) hm hsm

lemma norm_upow_div_left (u : ℝ) (hu : 1 ≤ u) (t : ℝ) :
    ‖(u : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + t * I) / (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤
      2 * (√(1 + (2 * t) ^ 2))⁻¹ := by
  have hsq : 0 < √(1 + (2 * t) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hm : 0 < √(1 + (2 * t) ^ 2) / 2 := by positivity
  have hsm : √(1 + (2 * t) ^ 2) / 2 ≤ ‖(((-1 / 2 : ℝ) : ℂ) + t * I)‖ := by
    rw [Complex.norm_add_mul_I, Real.le_sqrt hm.le, div_pow, Real.sq_sqrt (by positivity)]
    · exact le_of_eq (by ring)
    · positivity
  have h1 := norm_upow_div u hu (((-1 / 2 : ℝ) : ℂ) + t * I) (-1 / 2) _ hm (by simp) hsm
  calc _ ≤ u ^ (-1 / 2 : ℝ) / (√(1 + (2 * t) ^ 2) / 2) := h1
    _ ≤ 1 / (√(1 + (2 * t) ^ 2) / 2) := by
        gcongr
        exact Real.rpow_le_one_of_one_le_of_nonpos hu (by norm_num)
    _ = 2 * (√(1 + (2 * t) ^ 2))⁻¹ := by field_simp

lemma combine {B Tp R Lf : ℂ} {b1 b2 b3 : ℝ} (h1 : ‖B‖ ≤ b1) (h2 : ‖Tp‖ ≤ b2) (h3 : ‖Lf‖ ≤ b3) :
    ‖B - Tp + I * R - I * Lf + -(I * R)‖ ≤ b1 + b2 + b3 := by
  have e : B - Tp + I * R - I * Lf + -(I * R) = B - Tp - I * Lf := by ring
  rw [e]
  have hI : ‖I * Lf‖ = ‖Lf‖ := by rw [norm_mul, Complex.norm_I, one_mul]
  have hs := norm_sub_le (B - Tp) (I * Lf)
  have hs2 := norm_sub_le B Tp
  linarith

lemma cLine_le_three {u : ℝ} (hu : 2 ≤ u) : cLine u ≤ 3 := by
  unfold cLine
  have h2 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hl : Real.log 2 ≤ Real.log u := Real.log_le_log (by norm_num) hu
  have hpos : 0 < Real.log u := by linarith
  have h3 : 1 / Real.log u ≤ 2 := by rw [div_le_iff₀ hpos]; linarith
  linarith

lemma rpow_cLine_le {u : ℝ} (hu : 2 ≤ u) : u ^ cLine u ≤ 3 * u := by
  have hu0 : 0 < u := by linarith
  have hl : 0 < Real.log u := Real.log_pos (by linarith)
  unfold cLine
  rw [Real.rpow_add hu0, Real.rpow_one, Real.rpow_def_of_pos hu0, mul_one_div_cancel hl.ne']
  have := Real.exp_one_lt_d9
  nlinarith

lemma log_le_two_mul {X Y : ℝ} (hX : 0 < X) (hXY : X ≤ Y ^ 2) : Real.log X ≤ 2 * Real.log Y := by
  calc Real.log X ≤ Real.log (Y ^ 2) := Real.log_le_log hX hXY
    _ = 2 * Real.log Y := by rw [Real.log_pow]; push_cast; ring

lemma log_facts {N : ℕ} {u T T' : ℝ} (hN : (1 : ℝ) ≤ N) (hT : 2 ≤ T) (hTu : T ≤ u) (hTT' : T ≤ T')
    (hT'1 : T' ≤ T + 1) :
    0 ≤ Real.log (N * u * T) ∧ Real.log (N * T') ≤ Real.log (N * u * T) ∧
      0 ≤ Real.log (N * T') ∧ Real.log (N * (T' + 2)) ≤ 2 * Real.log (N * u * T) ∧
      Real.log (1 + 2 * (2 * T')) ≤ 2 * Real.log (N * u * T) ∧ 0 ≤ Real.log (N * (T' + 2)) ∧
      0 ≤ Real.log (N * u) := by
  have hT0 : 0 < T := by linarith
  have hu2 : 2 ≤ u := le_trans hT hTu
  have hN0 : 0 < (N : ℝ) := by linarith
  have hT'2 : 2 ≤ T' := le_trans hT hTT'
  have hNu : 2 ≤ (N : ℝ) * u := by nlinarith
  have hNuT : 4 ≤ (N : ℝ) * u * T := by nlinarith
  have hY2 : (N : ℝ) * (4 * T ^ 2) ≤ ((N : ℝ) * u * T) ^ 2 := by
    have h1 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have h2 : 4 * T ^ 2 ≤ u ^ 2 * T ^ 2 := by
      have hu4 : 4 ≤ u ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hu4 (sq_nonneg T)
    calc (N : ℝ) * (4 * T ^ 2) ≤ (N : ℝ) ^ 2 * (u ^ 2 * T ^ 2) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = ((N : ℝ) * u * T) ^ 2 := by ring
  have hNT' : 1 ≤ (N : ℝ) * T' := by nlinarith
  have hNT'2 : 1 ≤ (N : ℝ) * (T' + 2) := by nlinarith
  refine ⟨Real.log_nonneg (by linarith), Real.log_le_log (by nlinarith) ?_, Real.log_nonneg hNT', ?_, ?_,
    Real.log_nonneg hNT'2, Real.log_nonneg (by linarith)⟩
  · have h : T' ≤ u * T := by nlinarith
    calc (N : ℝ) * T' ≤ N * (u * T) := mul_le_mul_of_nonneg_left h hN0.le
      _ = N * u * T := by ring
  · apply log_le_two_mul (by nlinarith)
    calc (N : ℝ) * (T' + 2) ≤ N * (4 * T ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) hN0.le
      _ ≤ _ := hY2
  · apply log_le_two_mul (by nlinarith)
    calc 1 + 2 * (2 * T') ≤ (N : ℝ) * (4 * T ^ 2) := by nlinarith
      _ ≤ _ := hY2

lemma hor_side (G : ℂ → ℂ) (u c T' A h : ℝ) (hu : 1 ≤ u) (hc : -1 / 2 ≤ c) (hT'0 : 0 < T')
    (hA : 0 ≤ A) (hh : |h| = T') (hb : ∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ c → ‖G ((σ : ℂ) + h * I)‖ ≤ A) :
    ‖∫ x : ℝ in (-1 / 2)..c, G ((x : ℂ) + h * I) * ((u : ℂ) ^ ((x : ℂ) + h * I) / ((x : ℂ) + h * I))‖ ≤
      A * (u ^ c / T') * (c - -1 / 2) := by
  refine seg_bound _ _ _ _ hc (fun x hx1 hx2 => ?_)
  rw [norm_mul]
  have h1 := hb x hx1 hx2
  have him : |h| ≤ ‖(x : ℂ) + h * I‖ := by
    have := Complex.abs_im_le_norm ((x : ℂ) + h * I)
    simpa using this
  have h2 : ‖(u : ℂ) ^ ((x : ℂ) + h * I) / ((x : ℂ) + h * I)‖ ≤ u ^ c / T' :=
    norm_upow_div u hu _ c T' hT'0 (by simpa using hx2) (by rw [← hh]; exact him)
  exact mul_le_mul h1 h2 (norm_nonneg _) hA

lemma left_side (G : ℂ → ℂ) (u T' K2 : ℝ) (hu : 1 ≤ u) (hT'0 : 0 < T') (hK20 : 0 ≤ K2)
    (hb : ∀ t : ℝ, |t| ≤ T' → ‖G (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤ K2) :
    ‖∫ t : ℝ in -T'..T', G (((-1 / 2 : ℝ) : ℂ) + t * I) *
        ((u : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + t * I) / (((-1 / 2 : ℝ) : ℂ) + t * I))‖ ≤
      K2 * (2 * Real.arsinh (2 * T')) := by
  have hle : -T' ≤ T' := by linarith
  calc _ ≤ ∫ t in -T'..T', K2 * (2 * (√(1 + (2 * t) ^ 2))⁻¹) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hle
          (Filter.Eventually.of_forall (fun t ht => ?_))
          ((continuous_const.mul continuous_inv_sqrt).intervalIntegrable _ _)
        rw [norm_mul]
        have ht' : |t| ≤ T' := abs_le.mpr ⟨ht.1.le, ht.2⟩
        exact mul_le_mul (hb t ht') (norm_upow_div_left u hu t) (norm_nonneg _) hK20
    _ = K2 * (2 * Real.arsinh (2 * T')) := by
        rw [intervalIntegral.integral_const_mul, integral_inv_sqrt]

lemma vert_cancel (G k : ℝ → ℂ) (T' : ℝ) :
    2 * π * I * ((1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ in -T'..T', -G t * k t) =
      -(I * ∫ t : ℝ in -T'..T', G t * k t) := by
  have h : ∫ t : ℝ in -T'..T', -G t * k t = -∫ t : ℝ in -T'..T', G t * k t := by
    simp only [neg_mul]
    exact intervalIntegral.integral_neg
  rw [h]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

lemma sides_arith {C1 C2 u T T' c l1 l2 as large₂ lNu uc : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hT0 : 0 < T)
    (hu0 : 0 < u) (hTu : T ≤ u) (hTT' : T ≤ T') (hc1 : 1 < c) (hc3 : c ≤ 3) (huc0 : 0 ≤ uc)
    (huc : uc ≤ 3 * u)
    (hLg0 : 0 ≤ large₂) (hl1 : l1 ≤ large₂) (hl1' : 0 ≤ l1) (hl2 : l2 ≤ 2 * large₂) (has : as ≤ 2 * large₂)
    (has0 : 0 ≤ as) (hlNu : 0 ≤ lNu) :
    C1 * l1 ^ 2 * (uc / T') * (c - -1 / 2) + C1 * l1 ^ 2 * (uc / T') * (c - -1 / 2) +
      C2 * l2 * (2 * as) ≤ (21 * C1 + 8 * C2) * (u * large₂ ^ 2 / T + lNu) := by
  have hT'0 : 0 < T' := by linarith
  have hq : uc / T' ≤ 3 * u / T := by
    rw [div_le_div_iff₀ hT'0 hT0]
    nlinarith
  have hl1sq : l1 ^ 2 ≤ large₂ ^ 2 := by nlinarith
  have hcc : c - -1 / 2 ≤ 7 / 2 := by linarith
  have hcc0 : 0 ≤ c - -1 / 2 := by linarith
  have hq0 : 0 ≤ uc / T' := div_nonneg huc0 hT'0.le
  have hY0 : 0 ≤ C1 * large₂ ^ 2 * (3 * u / T) :=
    mul_nonneg (mul_nonneg hC1 (sq_nonneg _)) (div_nonneg (by linarith) hT0.le)
  have hX : C1 * l1 ^ 2 * (uc / T') ≤ C1 * large₂ ^ 2 * (3 * u / T) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hl1sq hC1) hq hq0 (mul_nonneg hC1 (sq_nonneg _))
  have hA : C1 * l1 ^ 2 * (uc / T') * (c - -1 / 2) ≤ C1 * large₂ ^ 2 * (3 * u / T) * (7 / 2) :=
    mul_le_mul hX hcc hcc0 hY0
  have hB : C2 * l2 * (2 * as) ≤ C2 * (2 * large₂) * (2 * (2 * large₂)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hl2 hC2) (by linarith) (by linarith)
      (mul_nonneg hC2 (by linarith))
  have e1 : C1 * large₂ ^ 2 * (3 * u / T) * (7 / 2) = 21 / 2 * (C1 * (u * large₂ ^ 2 / T)) := by ring
  have e2 : C2 * (2 * large₂) * (2 * (2 * large₂)) = 8 * (C2 * large₂ ^ 2) := by ring
  have h3 : large₂ ^ 2 ≤ u * large₂ ^ 2 / T := by
    rw [le_div_iff₀ hT0]
    nlinarith [sq_nonneg large₂]
  have h4 : C2 * large₂ ^ 2 ≤ C2 * (u * large₂ ^ 2 / T) := mul_le_mul_of_nonneg_left h3 hC2
  have h5 : 0 ≤ (21 * C1 + 8 * C2) * lNu := mul_nonneg (by linarith) hlNu
  have e3 : (21 * C1 + 8 * C2) * (u * large₂ ^ 2 / T + lNu) =
      21 * (C1 * (u * large₂ ^ 2 / T)) + 8 * (C2 * (u * large₂ ^ 2 / T)) + (21 * C1 + 8 * C2) * lNu := by ring
  rw [e3]
  linarith

theorem sidesBound_of {κ C1 C2 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hH : LogDerivHoriz κ C1)
    (hL : LogDerivLeft C2) : SidesBound κ (21 * C1 + 8 * C2) := by
  intro N _ χ hχ u T T' hT hTu hTT' hT'1 hgood
  have hu2 : 2 ≤ u := le_trans hT hTu
  have hT'2 : 2 ≤ T' := le_trans hT hTT'
  have hT'0 : 0 < T' := by linarith
  have hc1 : 1 < cLine u := one_lt_cLine hu2
  have hc3 : cLine u ≤ 3 := cLine_le_three hu2
  have hN : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  obtain ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7⟩ := log_facts hN hT hTu hTT' hT'1

  have hbot := hor_side (fun s => logDeriv (DirichletCharacter.LFunction χ) s) u (cLine u) T'
    (C1 * Real.log (N * T') ^ 2) (-T') (by linarith) (by linarith) hT'0
    (mul_nonneg hC1 (sq_nonneg _)) (by rw [abs_neg, abs_of_pos hT'0])
    (fun σ h1 h2 => (hH N χ hχ T' hT'2 hgood σ h1 (by linarith)).2)
  have htop := hor_side (fun s => logDeriv (DirichletCharacter.LFunction χ) s) u (cLine u) T'
    (C1 * Real.log (N * T') ^ 2) T' (by linarith) (by linarith) hT'0
    (mul_nonneg hC1 (sq_nonneg _)) (abs_of_pos hT'0)
    (fun σ h1 h2 => (hH N χ hχ T' hT'2 hgood σ h1 (by linarith)).1)
  have hleft := left_side (fun s => logDeriv (DirichletCharacter.LFunction χ) s) u T'
    (C2 * Real.log (N * (T' + 2))) (by linarith) hT'0 (mul_nonneg hC2 hf6)
    (fun t ht => le_trans (hL N χ hχ t) (mul_le_mul_of_nonneg_left
      (Real.log_le_log (mul_pos (by linarith) (by positivity))
        (mul_le_mul_of_nonneg_left (by linarith) (by linarith))) hC2))

  have hv := vert_cancel (fun t => logDeriv (DirichletCharacter.LFunction χ) ((cLine u : ℂ) + t * I))
    (fun t => (u : ℂ) ^ ((cLine u : ℂ) + t * I) / ((cLine u : ℂ) + t * I)) T'
  unfold rectInt vertInt
  rw [hv]
  simp only [smul_eq_mul]
  refine le_trans (combine hbot htop hleft) ?_
  exact sides_arith hC1 hC2 (by linarith) (by linarith) hTu hTT' hc1 hc3
    (Real.rpow_nonneg (by linarith) _) (rpow_cLine_le hu2) hf1 hf2 hf3 hf4
    ((arsinh_le (2 * T') (by linarith)).trans hf5) (Real.arsinh_nonneg_iff.mpr (by linarith)) hf7

end PI.EF.PK

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.ContinuousInvSqrt

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.PerronGlue
section

namespace PI.EF

theorem perron_gluing_sides : GlueSides := by
  rintro κ _ ⟨C1, hC1, hH⟩ ⟨C2, hC2, hL⟩
  exact ⟨21 * C1 + 8 * C2, by positivity, PK.sidesBound_of hC1.le hC2.le hH hL⟩

end PI.EF

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.PerronGlue

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.LogDerivBoundOfZeroFree
section

namespace PI.EF.Loc

open Complex Metric Set Filter Topology

theorem logDeriv_bound_of_zero_free (hDL : PI.DiscLog) {g : ℂ → ℂ} {s₀ : ℂ} {r R M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 0 < M) (hg : DifferentiableOn ℂ g (ball s₀ R))
    (hz : ∀ z ∈ ball s₀ R, g z ≠ 0) (hb : ∀ z ∈ ball s₀ R, ‖g z‖ ≤ Real.exp M * ‖g s₀‖) :
    ∀ z ∈ closedBall s₀ r, ‖deriv g z / g z‖ ≤ 4 * (r + R) / (R - r) ^ 2 * M := by
  intro z hzr
  obtain ⟨L, hL0, hLd, hLe⟩ := hDL g s₀ R hg hz
  have hR : 0 < R := hr.trans hrR
  have hs₀ : s₀ ∈ ball s₀ R := mem_ball_self hR
  have hg0 : 0 < ‖g s₀‖ := norm_pos_iff.mpr (hz s₀ hs₀)
  have hLdiff : DifferentiableOn ℂ L (ball s₀ R) := fun x hx =>
    (hLd x hx).differentiableAt.differentiableWithinAt
  have hre : ∀ x ∈ ball s₀ R, (L x).re ≤ M := by
    intro x hx
    have h1 := hb x hx
    rw [hLe x hx, norm_mul, Complex.norm_exp, mul_comm (Real.exp M)] at h1
    exact Real.exp_le_exp.mp (le_of_mul_le_mul_left h1 hg0)
  have hmem : ∀ u ∈ ball (0 : ℂ) R, s₀ + u ∈ ball s₀ R := by
    intro u hu
    rw [mem_ball_zero_iff] at hu
    simpa [dist_eq_norm] using hu
  have hFd : DifferentiableOn ℂ (fun u => L (s₀ + u)) (ball 0 R) := by
    intro u hu
    have h1 : DifferentiableAt ℂ L (s₀ + u) := (hLd _ (hmem u hu)).differentiableAt
    have h2 : DifferentiableAt ℂ (fun v : ℂ => s₀ + v) u := differentiableAt_id.const_add s₀
    exact (h1.comp u h2).differentiableWithinAt
  have hFre : MapsTo (fun u => L (s₀ + u)) (ball 0 R) {w | w.re ≤ M} :=
    fun u hu => hre _ (hmem u hu)
  have hF0 : (fun u => L (s₀ + u)) 0 = 0 := by simp [hL0]
  have hρR : (r + R) / 2 < R := by linarith
  have hbound : ∀ x ∈ closedBall s₀ ((r + R) / 2),
      ‖L x‖ ≤ 2 * M * ((r + R) / 2) / (R - (r + R) / 2) := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    have hu : x - s₀ ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff]; linarith
    have h1 := Complex.borelCaratheodory_zero hM hFd hFre hR hu hF0
    have e : s₀ + (x - s₀) = x := by ring
    simp only [e] at h1
    refine h1.trans ?_
    have hpos : 0 < R - (r + R) / 2 := by linarith
    rw [div_le_div_iff₀ (by linarith) hpos]
    nlinarith [mul_nonneg (mul_nonneg hM.le hR.le) (sub_nonneg.mpr hx)]
  have hδ : 0 < (R - r) / 2 := by linarith
  have hzr' : ‖z - s₀‖ ≤ r := by rw [mem_closedBall, dist_eq_norm] at hzr; exact hzr
  have hsub : closedBall z ((R - r) / 2) ⊆ closedBall s₀ ((r + R) / 2) := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx ⊢
    have : ‖x - s₀‖ ≤ ‖x - z‖ + ‖z - s₀‖ := by
      have := norm_add_le (x - z) (z - s₀)
      simpa using this
    linarith
  have hsubB : closedBall s₀ ((r + R) / 2) ⊆ ball s₀ R := closedBall_subset_ball hρR
  have hdc : DiffContOnCl ℂ L (ball z ((R - r) / 2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z hδ.ne']
    exact hLdiff.mono (hsub.trans hsubB)
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hdc
    (fun x hx => hbound x (hsub (sphere_subset_closedBall hx)))
  have hzB : z ∈ ball s₀ R := hsubB (hsub (mem_closedBall_self hδ.le))
  rw [(hLd z hzB).deriv] at hc
  refine hc.trans (le_of_eq ?_)
  have e1 : R - (r + R) / 2 = (R - r) / 2 := by ring
  have hne : R - r ≠ 0 := by linarith
  rw [e1]
  field_simp
  ring

end PI.EF.Loc

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.LogDerivBoundOfZeroFree

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.NormLogDerivReflLe
section

noncomputable section

namespace PI.EF.Loc

open Complex Metric Set Filter Topology ComplexConjugate

def refl (s₀ : ℂ) (R : ℝ) (ρ z : ℂ) : ℂ := ((R : ℂ) ^ 2 - conj (ρ - s₀) * (z - s₀)) / R

lemma norm_refl_sphere {s₀ ρ z : ℂ} {R : ℝ} (hR : 0 < R) (hz : z ∈ sphere s₀ R) :
    ‖refl s₀ R ρ z‖ = ‖z - ρ‖ := by
  have hw : ‖z - s₀‖ = R := by rwa [mem_sphere_iff_norm] at hz
  have hR2 : (R : ℂ) ^ 2 = (z - s₀) * conj (z - s₀) := by
    rw [mul_conj, normSq_eq_norm_sq, hw]
    push_cast
    ring
  have hk : (z - s₀) * conj (z - s₀) - conj (ρ - s₀) * (z - s₀) = (z - s₀) * conj (z - ρ) := by
    simp only [map_sub]
    ring
  unfold refl
  rw [hR2, hk, norm_div, norm_mul, Complex.norm_conj, hw, Complex.norm_real, Real.norm_of_nonneg hR.le]
  field_simp

lemma le_norm_refl {s₀ ρ z : ℂ} {R R' : ℝ} (hR : 0 < R) (hρ : ρ ∈ closedBall s₀ R')
    (hz : z ∈ closedBall s₀ R) : R - R' ≤ ‖refl s₀ R ρ z‖ := by
  have ha : ‖ρ - s₀‖ ≤ R' := by rwa [mem_closedBall, dist_eq_norm] at hρ
  have hw : ‖z - s₀‖ ≤ R := by rwa [mem_closedBall, dist_eq_norm] at hz
  unfold refl
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, le_div_iff₀ hR]
  have h1 : ‖(R : ℂ) ^ 2‖ = R ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have h2 : ‖conj (ρ - s₀) * (z - s₀)‖ ≤ R' * R := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul ha hw (norm_nonneg _) ((norm_nonneg _).trans ha)
  have h3 := norm_sub_norm_le ((R : ℂ) ^ 2) (conj (ρ - s₀) * (z - s₀))
  rw [h1] at h3
  nlinarith

lemma refl_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) : refl s₀ R ρ s₀ = R := by
  have h : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  unfold refl
  rw [sub_self, mul_zero, sub_zero, pow_two, mul_div_assoc, div_self h, mul_one]

lemma hasDerivAt_refl (s₀ : ℂ) (R : ℝ) (ρ z : ℂ) :
    HasDerivAt (refl s₀ R ρ) (-(conj (ρ - s₀) * 1) / R) z :=
  ((((hasDerivAt_id' z).sub_const s₀).const_mul (conj (ρ - s₀))).const_sub ((R : ℂ) ^ 2)).div_const (R : ℂ)

lemma differentiable_refl (s₀ : ℂ) (R : ℝ) (ρ : ℂ) : Differentiable ℂ (refl s₀ R ρ) :=
  fun z => (hasDerivAt_refl s₀ R ρ z).differentiableAt

lemma norm_logDeriv_refl_le {s₀ ρ z : ℂ} {R R' : ℝ} (hR'R : R' < R) (hR : 0 < R)
    (hρ : ρ ∈ closedBall s₀ R') (hz : z ∈ closedBall s₀ R) :
    ‖logDeriv (refl s₀ R ρ) z‖ ≤ R' / (R * (R - R')) := by
  have hpos : 0 < R - R' := sub_pos.mpr hR'R
  have hl := le_norm_refl hR hρ hz
  have hn : 0 < ‖refl s₀ R ρ z‖ := lt_of_lt_of_le hpos hl
  have ha : ‖ρ - s₀‖ ≤ R' := by rwa [mem_closedBall, dist_eq_norm] at hρ
  rw [logDeriv_apply, (hasDerivAt_refl s₀ R ρ z).deriv, norm_div, norm_div, norm_neg, mul_one,
    Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hR.le, div_div,
    div_le_div_iff₀ (mul_pos hR hn) (mul_pos hR hpos)]
  have h4 := mul_le_mul ha hl hpos.le ((norm_nonneg _).trans ha)
  nlinarith

lemma logDeriv_prod_pow_mul {Z : Finset ℂ} {m : ℂ → ℕ} {φ : ℂ → ℂ → ℂ} {h : ℂ → ℂ} {s : ℂ}
    (hφ : ∀ ρ ∈ Z, φ ρ s ≠ 0) (hφd : ∀ ρ ∈ Z, DifferentiableAt ℂ (φ ρ) s) (hh : h s ≠ 0)
    (hhd : DifferentiableAt ℂ h s) :
    logDeriv (fun z => (∏ ρ ∈ Z, (φ ρ z) ^ (m ρ)) * h z) s =
      (∑ ρ ∈ Z, (m ρ : ℂ) * logDeriv (φ ρ) s) + logDeriv h s := by
  have hP : (∏ ρ ∈ Z, (φ ρ s) ^ (m ρ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hφ ρ hρ)
  have hPd : DifferentiableAt ℂ (fun z => ∏ ρ ∈ Z, (φ ρ z) ^ (m ρ)) s :=
    by
      have h5 := DifferentiableAt.finsetProd (f := fun ρ z => (φ ρ z) ^ (m ρ)) (fun ρ hρ => (hφd ρ hρ).pow _)
      rwa [Finset.prod_fn] at h5
  change logDeriv ((fun z => ∏ ρ ∈ Z, (φ ρ z) ^ (m ρ)) * h) s = _
  rw [logDeriv_mul (f := fun z => ∏ ρ ∈ Z, (φ ρ z) ^ (m ρ)) (g := h) (x := s) hP hh hPd hhd]
  congr 1
  have h6 := logDeriv_prod (f := fun ρ z => (φ ρ z) ^ (m ρ)) (s := Z) (x := s)
    (fun ρ hρ => pow_ne_zero _ (hφ ρ hρ)) (fun ρ hρ => (hφd ρ hρ).pow _)
  rw [← Finset.prod_fn, h6]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  exact logDeriv_fun_pow (hφd ρ hρ) (m ρ)

lemma order_eq_of_factor {f h : ℂ → ℂ} {Z : Finset ℂ} {m : ℂ → ℕ} {ρ : ℂ} (hρ : ρ ∈ Z) {U : Set ℂ}
    (hU : U ∈ 𝓝 ρ) (hf : AnalyticAt ℂ f ρ) (hh : DifferentiableOn ℂ h U) (hhρ : h ρ ≠ 0)
    (hfac : ∀ z ∈ U, f z = (∏ ρ' ∈ Z, (z - ρ') ^ (m ρ')) * h z) :
    analyticOrderNatAt f ρ = m ρ := by
  have hha : AnalyticAt ℂ h ρ := hh.analyticAt hU
  have hg : AnalyticAt ℂ (fun z => (∏ ρ' ∈ Z.erase ρ, (z - ρ') ^ (m ρ')) * h z) ρ :=
    by
      have h7 := Finset.analyticAt_prod (𝕜 := ℂ) (Z.erase ρ) (f := fun ρ' z => (z - ρ') ^ (m ρ')) (c := ρ)
        (fun ρ' _ => by fun_prop)
      rw [Finset.prod_fn] at h7
      exact h7.mul hha
  have hg0 : (∏ ρ' ∈ Z.erase ρ, (ρ - ρ') ^ (m ρ')) * h ρ ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun ρ' hρ' =>
      pow_ne_zero _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hρ').symm)) hhρ
  have hord : analyticOrderAt f ρ = (m ρ : ℕ∞) := by
    rw [hf.analyticOrderAt_eq_natCast]
    refine ⟨_, hg, hg0, ?_⟩
    filter_upwards [hU] with z hz
    rw [hfac z hz, ← Finset.mul_prod_erase Z (fun ρ' => (z - ρ') ^ (m ρ')) hρ, smul_eq_mul, mul_assoc]
  simp [analyticOrderNatAt, hord]

end PI.EF.Loc

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.NormLogDerivReflLe

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.LocalAbstract
section

noncomputable section

namespace PI.EF.Loc

open Complex Metric Set Filter Topology

def locC (r R' R : ℝ) : ℝ :=
  4 * (r + R') / (R' - r) ^ 2 + R' / (R * (R - R')) / Real.log (R / R')

lemma locC_pos {r R' R : ℝ} (hr : 0 < r) (hrR' : r < R') (hR'R : R' < R) : 0 < locC r R' R := by
  have hR' : 0 < R' := hr.trans hrR'
  have hR : 0 < R := hR'.trans hR'R
  have h1 : 0 < 4 * (r + R') / (R' - r) ^ 2 :=
    div_pos (by linarith) (pow_pos (by linarith) 2)
  have hlog : 0 < Real.log (R / R') := Real.log_pos ((one_lt_div hR').mpr hR'R)
  have h2 : 0 < R' / (R * (R - R')) / Real.log (R / R') :=
    div_pos (div_pos hR' (mul_pos hR (by linarith))) hlog
  unfold locC
  linarith

section core

variable {r R' R M : ℝ} {f h : ℂ → ℂ} {s₀ : ℂ} {Z : Finset ℂ} {m : ℂ → ℕ}

def gfun (s₀ : ℂ) (R : ℝ) (Z : Finset ℂ) (m : ℂ → ℕ) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  (∏ ρ ∈ Z, (refl s₀ R ρ z) ^ (m ρ)) * h z

private theorem differentiableOn_gfun_of_differentiableOn {U : Set ℂ} (hh : DifferentiableOn ℂ h U) :
    DifferentiableOn ℂ (gfun s₀ R Z m h) U := by
  have e : gfun s₀ R Z m h = fun z => (∏ ρ ∈ Z, refl s₀ R ρ z ^ m ρ) * h z := rfl
  rw [e]
  refine DifferentiableOn.mul ?_ hh
  have hd : Differentiable ℂ (fun z => ∏ ρ ∈ Z, refl s₀ R ρ z ^ m ρ) := by
    first
      | exact Differentiable.finset_prod fun ρ _ => (differentiable_refl s₀ R ρ).pow (m ρ)
      | (have hbd := differentiable_refl s₀ R; fun_prop)
  exact hd.differentiableOn

lemma gfun_bounds (hR' : 0 < R') (hR'R : R' < R)
    (hZ : ∀ ρ : ℂ, ρ ∈ Z ↔ (ρ ∈ closedBall s₀ R' ∧ f ρ = 0))
    (hh : DifferentiableOn ℂ h (closedBall s₀ R)) (hh0 : ∀ z ∈ closedBall s₀ R', h z ≠ 0)
    (hfac : ∀ z ∈ closedBall s₀ R, f z = (∏ ρ ∈ Z, (z - ρ) ^ m ρ) * h z)
    (hb : ∀ s ∈ closedBall s₀ R, ‖f s‖ ≤ Real.exp M * ‖f s₀‖) :
    (∀ z ∈ closedBall s₀ R, ‖gfun s₀ R Z m h z‖ ≤ Real.exp M * ‖gfun s₀ R Z m h s₀‖) ∧
      ((∑ ρ ∈ Z, m ρ : ℕ) : ℝ) * Real.log (R / R') ≤ M := by
  have hR : 0 < R := hR'.trans hR'R
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∑ ρ ∈ Z, m ρ = N := ⟨_, rfl⟩
  have hs₀R' : s₀ ∈ closedBall s₀ R' := mem_closedBall_self hR'.le
  have hs₀R : s₀ ∈ closedBall s₀ R := mem_closedBall_self hR.le
  have hhs₀ : h s₀ ≠ 0 := hh0 s₀ hs₀R'
  have hg₀ : gfun s₀ R Z m h s₀ = (R : ℂ) ^ N * h s₀ := by
    have hc : ∀ ρ ∈ Z, refl s₀ R ρ s₀ ^ m ρ = (R : ℂ) ^ m ρ := fun ρ _ => by
      rw [refl_center hR]
    simp only [gfun]
    rw [Finset.prod_congr rfl hc, Finset.prod_pow_eq_pow_sum, hN]
  have hg₀n : ‖gfun s₀ R Z m h s₀‖ = R ^ N * ‖h s₀‖ := by
    rw [hg₀, norm_mul, norm_pow]
    rw [Complex.norm_real, Real.norm_of_nonneg hR.le]
  have hf₀ : ‖f s₀‖ ≤ R' ^ N * ‖h s₀‖ := by
    rw [hfac s₀ hs₀R, norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ∏ ρ ∈ Z, ‖(s₀ - ρ) ^ m ρ‖ = ∏ ρ ∈ Z, ‖s₀ - ρ‖ ^ m ρ := by simp only [norm_pow]
      _ ≤ ∏ ρ ∈ Z, R' ^ m ρ := by
        refine Finset.prod_le_prod₀ (fun ρ _ => by positivity) fun ρ hρ => ?_
        have hρ' : ρ ∈ closedBall s₀ R' := ((hZ ρ).1 hρ).1
        rw [mem_closedBall, dist_eq_norm] at hρ'
        rw [norm_sub_rev]
        exact pow_le_pow_left₀ (norm_nonneg _) hρ' _
      _ = R' ^ N := by rw [Finset.prod_pow_eq_pow_sum, hN]
  have hsphere : ∀ z ∈ sphere s₀ R, ‖gfun s₀ R Z m h z‖ = ‖f z‖ := by
    intro z hz
    rw [hfac z (sphere_subset_closedBall hz)]
    simp only [gfun, norm_mul, norm_prod, norm_pow, norm_refl_sphere hR hz]
  have hdc : DiffContOnCl ℂ (gfun s₀ R Z m h) (ball s₀ R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball s₀ hR.ne']
    exact differentiableOn_gfun_of_differentiableOn hh
  have hmax : ∀ z ∈ closedBall s₀ R,
      ‖gfun s₀ R Z m h z‖ ≤ Real.exp M * (R' ^ N * ‖h s₀‖) := by
    intro z hz
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc ?_
      (by rwa [closure_ball s₀ hR.ne'])
    intro w hw
    rw [frontier_ball s₀ hR.ne'] at hw
    rw [hsphere w hw]
    exact (hb w (sphere_subset_closedBall hw)).trans
      (mul_le_mul_of_nonneg_left hf₀ (Real.exp_pos M).le)
  have hkey : R ^ N ≤ Real.exp M * R' ^ N := by
    have h1 := hmax s₀ hs₀R
    rw [hg₀n, ← mul_assoc] at h1
    exact le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hhs₀)
  refine ⟨fun z hz => ?_, ?_⟩
  · rw [hg₀n]
    refine (hmax z hz).trans ?_
    have hp : R' ^ N ≤ R ^ N := pow_le_pow_left₀ hR'.le hR'R.le N
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
      (Real.exp_pos M).le
  · rw [hN]
    have hl := Real.log_le_log (pow_pos hR N) hkey
    rw [Real.log_mul (Real.exp_pos M).ne' (pow_pos hR' N).ne', Real.log_exp, Real.log_pow,
      Real.log_pow] at hl
    rw [Real.log_div hR.ne' hR'.ne', mul_sub]
    linarith

theorem core (hDL : PI.DiscLog) (hr : 0 < r) (hrR' : r < R') (hR'R : R' < R) (hM : 0 < M)
    (hZ : ∀ ρ : ℂ, ρ ∈ Z ↔ (ρ ∈ closedBall s₀ R' ∧ f ρ = 0))
    (hh : DifferentiableOn ℂ h (closedBall s₀ R)) (hh0 : ∀ z ∈ closedBall s₀ R', h z ≠ 0)
    (hfac : ∀ z ∈ closedBall s₀ R, f z = (∏ ρ ∈ Z, (z - ρ) ^ m ρ) * h z)
    (hb : ∀ s ∈ closedBall s₀ R, ‖f s‖ ≤ Real.exp M * ‖f s₀‖) :
    ∀ s ∈ closedBall s₀ r, f s ≠ 0 →
      ‖logDeriv f s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ ≤ locC r R' R * M := by
  intro s hs hfs
  have hR' : 0 < R' := hr.trans hrR'
  have hR : 0 < R := hR'.trans hR'R
  obtain ⟨hg, hN⟩ := gfun_bounds hR' hR'R hZ hh hh0 hfac hb
  have hsR' : s ∈ closedBall s₀ R' := closedBall_subset_closedBall hrR'.le hs
  have hsball : s ∈ ball s₀ R := closedBall_subset_ball (hrR'.trans hR'R) hs
  have hsR : s ∈ closedBall s₀ R := ball_subset_closedBall hsball
  have hnhds : closedBall s₀ R ∈ 𝓝 s :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hsball) ball_subset_closedBall
  have hhs : h s ≠ 0 := hh0 s hsR'
  have hhd : DifferentiableAt ℂ h s := hh.differentiableAt hnhds
  have hρs : ∀ ρ ∈ Z, s - ρ ≠ 0 := by
    intro ρ hρ h0
    have hsρ : s = ρ := sub_eq_zero.mp h0
    exact hfs (by rw [hsρ]; exact ((hZ ρ).1 hρ).2)
  have hfeq : f =ᶠ[𝓝 s] fun z => (∏ ρ ∈ Z, (z - ρ) ^ m ρ) * h z :=
    Filter.eventually_of_mem hnhds fun z hz => hfac z hz
  have hlf : logDeriv f s = (∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)) + logDeriv h s := by
    have e1 : logDeriv f s = logDeriv (fun z => (∏ ρ ∈ Z, (z - ρ) ^ m ρ) * h z) s := by
      rw [logDeriv_apply, logDeriv_apply, hfeq.deriv_eq, hfeq.eq_of_nhds]
    rw [e1]
    refine (logDeriv_prod_pow_mul (φ := fun ρ z => z - ρ) (h := h) hρs
      (fun ρ _ => by fun_prop) hhs hhd).trans ?_
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    show (m ρ : ℂ) * logDeriv (fun z => z - ρ) s = (m ρ : ℂ) / (s - ρ)
    simp only [logDeriv_apply, deriv_sub_const, deriv_id'']
    ring
  have hBne : ∀ z ∈ closedBall s₀ R, ∀ ρ ∈ Z, refl s₀ R ρ z ≠ 0 := by
    intro z hz ρ hρ h0
    have h1 := le_norm_refl (R' := R') hR ((hZ ρ).1 hρ).1 hz
    rw [h0, norm_zero] at h1
    linarith
  have hlg : logDeriv (gfun s₀ R Z m h) s =
      (∑ ρ ∈ Z, (m ρ : ℂ) * logDeriv (refl s₀ R ρ) s) + logDeriv h s :=
    logDeriv_prod_pow_mul (φ := fun ρ => refl s₀ R ρ) (fun ρ hρ => hBne s hsR ρ hρ)
      (fun ρ _ => (differentiable_refl s₀ R ρ).differentiableAt) hhs hhd
  have hsub : ball s₀ R' ⊆ closedBall s₀ R :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hR'R.le)
  have hgne : ∀ z ∈ ball s₀ R', gfun s₀ R Z m h z ≠ 0 := by
    intro z hz
    simp only [gfun]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hBne z (hsub hz) ρ hρ))
      (hh0 z (ball_subset_closedBall hz))
  have hLg := logDeriv_bound_of_zero_free hDL hr hrR' hM
    (differentiableOn_gfun_of_differentiableOn (hh.mono hsub)) hgne (fun z hz => hg z (hsub hz)) s hs
  have hLg' : ‖logDeriv (gfun s₀ R Z m h) s‖ ≤ 4 * (r + R') / (R' - r) ^ 2 * M := by
    rw [logDeriv_apply]
    exact hLg
  have hK : 0 ≤ R' / (R * (R - R')) := div_nonneg hR'.le (mul_pos hR (by linarith)).le
  have hlog : 0 < Real.log (R / R') := Real.log_pos ((one_lt_div hR').mpr hR'R)
  have hNle : ((∑ ρ ∈ Z, m ρ : ℕ) : ℝ) ≤ M / Real.log (R / R') := by
    exact (le_div_iff₀ hlog).mpr hN
  have hsumB : ‖∑ ρ ∈ Z, (m ρ : ℂ) * logDeriv (refl s₀ R ρ) s‖ ≤
      R' / (R * (R - R')) / Real.log (R / R') * M := by
    calc ‖∑ ρ ∈ Z, (m ρ : ℂ) * logDeriv (refl s₀ R ρ) s‖
        ≤ ∑ ρ ∈ Z, ‖(m ρ : ℂ) * logDeriv (refl s₀ R ρ) s‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z, (m ρ : ℝ) * (R' / (R * (R - R'))) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          rw [norm_mul]
          have hn : ‖(m ρ : ℂ)‖ = (m ρ : ℝ) := by
            exact Complex.norm_natCast _
          rw [hn]
          exact mul_le_mul_of_nonneg_left
            (norm_logDeriv_refl_le hR'R hR ((hZ ρ).1 hρ).1 hsR) (Nat.cast_nonneg _)
      _ = ((∑ ρ ∈ Z, m ρ : ℕ) : ℝ) * (R' / (R * (R - R'))) := by
          rw [Nat.cast_sum, Finset.sum_mul]
      _ ≤ M / Real.log (R / R') * (R' / (R * (R - R'))) :=
          mul_le_mul_of_nonneg_right hNle hK
      _ = R' / (R * (R - R')) / Real.log (R / R') * M := by ring
  have hdiff : logDeriv f s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ) =
      logDeriv (gfun s₀ R Z m h) s -
        ∑ ρ ∈ Z, (m ρ : ℂ) * logDeriv (refl s₀ R ρ) s := by
    rw [hlf, hlg]
    ring
  rw [hdiff]
  calc _ ≤ ‖logDeriv (gfun s₀ R Z m h) s‖ +
        ‖∑ ρ ∈ Z, (m ρ : ℂ) * logDeriv (refl s₀ R ρ) s‖ := norm_sub_le _ _
    _ ≤ 4 * (r + R') / (R' - r) ^ 2 * M + R' / (R * (R - R')) / Real.log (R / R') * M :=
        add_le_add hLg' hsumB
    _ = locC r R' R * M := by
        unfold locC
        ring

end core

theorem local_abstract (hDF : PI.DiscFactor) (hDL : PI.DiscLog) {r R' R : ℝ} (hr : 0 < r)
    (hrR' : r < R') (hR'R : R' < R) (f : ℂ → ℂ) (s₀ : ℂ) (M : ℝ)
    (hf : AnalyticOnNhd ℂ f (closedBall s₀ R)) (hf0 : f s₀ ≠ 0) (hM : 0 ≤ M)
    (hb : ∀ s ∈ closedBall s₀ R, ‖f s‖ ≤ Real.exp M * ‖f s₀‖) :
    ({ρ | ρ ∈ closedBall s₀ R' ∧ f ρ = 0}).Finite ∧
      ∀ s ∈ closedBall s₀ r, f s ≠ 0 →
        ‖logDeriv f s - ∑ᶠ ρ ∈ {ρ | ρ ∈ closedBall s₀ R' ∧ f ρ = 0},
            (analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖ ≤ locC r R' R * M := by
  have hR' : 0 < R' := hr.trans hrR'
  have hfd : DifferentiableOn ℂ f (closedBall s₀ R) := hf.differentiableOn
  obtain ⟨Z, m, h, hZ, -, hh, hh0, hfac⟩ := hDF f s₀ R R' hR' hR'R hfd hf0
  have hset : {ρ | ρ ∈ closedBall s₀ R' ∧ f ρ = 0} = (Z : Set ℂ) := by
    ext ρ
    simp only [Set.mem_ofPred_eq, Finset.mem_coe]
    exact (hZ ρ).symm
  have hord : ∀ ρ ∈ Z, analyticOrderNatAt f ρ = m ρ := by
    intro ρ hρ
    have hρR : ρ ∈ ball s₀ R := closedBall_subset_ball hR'R ((hZ ρ).1 hρ).1
    exact order_eq_of_factor hρ (isOpen_ball.mem_nhds hρR)
      (hf ρ (ball_subset_closedBall hρR)) (hh.mono ball_subset_closedBall)
      (hh0 ρ ((hZ ρ).1 hρ).1) fun z hz => hfac z (ball_subset_closedBall hz)
  refine ⟨by rw [hset]; exact Z.finite_toSet, ?_⟩
  intro s hs hfs
  have hsum : ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ) = ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ) :=
    Finset.sum_congr rfl fun ρ hρ => by rw [hord ρ hρ]
  rw [hset, finsum_mem_coe_finset, hsum]
  have hC : 0 < locC r R' R := locC_pos hr hrR' hR'R
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hεC : 0 < ε / locC r R' R := div_pos hε hC
  have hM' : 0 < M + ε / locC r R' R := add_pos_of_nonneg_of_pos hM hεC
  have hb' : ∀ z ∈ closedBall s₀ R,
      ‖f z‖ ≤ Real.exp (M + ε / locC r R' R) * ‖f s₀‖ := fun z hz =>
    (hb z hz).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _))
  have key := core hDL hr hrR' hR'R hM' hZ hh hh0 hfac hb' s hs hfs
  have hCε : locC r R' R * (ε / locC r R' R) = ε := by
    exact mul_div_cancel₀ ε hC.ne'
  calc _ ≤ locC r R' R * (M + ε / locC r R' R) := key
    _ = locC r R' R * M + ε := by rw [mul_add, hCε]

end PI.EF.Loc

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.LocalAbstract

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.LocalProofs
section

namespace PI.EF

theorem localAbstract_of (hDF : PI.DiscFactor) (hDL : PI.DiscLog) : LocalAbstract := by
  intro r R' R hr hrR' hR'R
  exact ⟨Loc.locC r R' R, Loc.locC_pos hr hrR' hR'R, fun f s₀ M hf hf0 hM hb =>
    Loc.local_abstract hDF hDL hr hrR' hR'R f s₀ M hf hf0 hM hb⟩

end PI.EF

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.LocalProofs

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.HalfLeNormLentCtr
section

noncomputable section

namespace PI.EF

open Complex Metric Filter Topology Set DirichletCharacter

variable {N : ℕ} [NeZero N]

lemma one_le_level (N : ℕ) [NeZero N] : (1 : ℝ) ≤ N := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)

def LL (N : ℕ) (t : ℝ) : ℝ := Real.log (N * (|t| + 2))

lemma two_le_arg (N : ℕ) [NeZero N] (t : ℝ) : (2 : ℝ) ≤ N * (|t| + 2) := by
  have h1 := one_le_level N
  have h2 : (2 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
  calc (2 : ℝ) = 1 * 2 := by ring
    _ ≤ N * (|t| + 2) := mul_le_mul h1 h2 (by norm_num) (by linarith)

lemma log_two_le_LL (N : ℕ) [NeZero N] (t : ℝ) : Real.log 2 ≤ LL N t := Real.log_le_log (by norm_num) (two_le_arg N t)

lemma one_le_two_LL (N : ℕ) [NeZero N] (t : ℝ) : 1 ≤ 2 * LL N t := by
  have h1 := log_two_le_LL N t
  have h2 := Real.log_two_gt_d9
  linarith

lemma Lent_eq (χ : DirichletCharacter ℂ N) {z : ℂ} (hz : z ≠ 1) :
    Lent χ z = (1 + del1 χ * (z - 2)) * LFunction χ z := by
  unfold Lent del1
  split_ifs with h
  · subst h
    have e : DirichletCharacter.LFunctionTrivChar₁ N z =
        (z - 1) * DirichletCharacter.LFunctionTrivChar N z := by
      simp [DirichletCharacter.LFunctionTrivChar₁, hz]
    rw [e]
    show (z - 1) * LFunction 1 z = (1 + 1 * (z - 2)) * LFunction 1 z
    ring
  · simp

lemma Lent_bound_ne {A C : ℝ} (hA : 0 < A) (hC : 0 < C) (hG : LGrowth A C)
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {t : ℝ} {z : ℂ} (h1 : -4 ≤ z.re)
    (h2 : z.re ≤ 8) (h3 : |z.im| ≤ |t| + 6) (hz : z ≠ 1) :
    ‖Lent χ z‖ ≤ C * (4 * (N * (|t| + 2))) ^ A := by
  rw [Lent_eq χ hz]
  refine (hG N χ hχ z h1 h2).trans ?_
  have hN := one_le_level N
  have hb : (N : ℝ) * (|z.im| + 2) ≤ 4 * (N * (|t| + 2)) := by
    have := mul_le_mul_of_nonneg_left (show |z.im| + 2 ≤ 4 * (|t| + 2) by linarith [abs_nonneg t])
      (show (0 : ℝ) ≤ N by linarith)
    linarith
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hb hA.le) hC.le

lemma Lent_bound {A C : ℝ} (hA : 0 < A) (hC : 0 < C) (hG : LGrowth A C)
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {t : ℝ} {z : ℂ} (h1 : -4 ≤ z.re)
    (h2 : z.re ≤ 8) (h3 : |z.im| ≤ |t| + 6) :
    ‖Lent χ z‖ ≤ C * (4 * (N * (|t| + 2))) ^ A := by
  by_cases hz : z = 1
  · subst hz
    have hcont : Continuous (Lent χ) := by
      unfold Lent
      split_ifs with h
      · exact (DirichletCharacter.differentiable_LFunctionTrivChar₁ N).continuous
      · exact (DirichletCharacter.differentiable_LFunction h).continuous
    have hc : Continuous (fun x : ℝ => ‖Lent χ (1 + (x : ℂ))‖) :=
      (hcont.comp (continuous_const.add Complex.continuous_ofReal)).norm
    have h0 : ‖Lent χ 1‖ = ‖Lent χ (1 + ((0 : ℝ) : ℂ))‖ := by simp
    have hT : Filter.Tendsto (fun x : ℝ => ‖Lent χ (1 + (x : ℂ))‖) (nhdsWithin (0 : ℝ) {0}ᶜ)
        (nhds ‖Lent χ 1‖) := by
      rw [h0]
      exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hT ?_
    have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) {0}ᶜ :=
      nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
    filter_upwards [hmem, self_mem_nhdsWithin] with x hx hx0
    have hx1 : (1 + (x : ℂ)) ≠ 1 := by
      intro h
      apply hx0
      have h' := congrArg Complex.re h
      simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re] at h'
      show x = 0
      linarith
    refine Lent_bound_ne hA hC hG hχ ?_ ?_ ?_ hx1
    · simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re]
      linarith [hx.1]
    · simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re]
      linarith [hx.2]
    · simp only [Complex.add_im, Complex.one_im, Complex.ofReal_im, add_zero, abs_zero]
      positivity
  · exact Lent_bound_ne hA hC hG hχ h1 h2 h3 hz

def ctr (t : ℝ) : ℂ := 2 + t * I

@[simp] lemma ctr_re (t : ℝ) : (ctr t).re = 2 := by
  simp [ctr]
@[simp] lemma ctr_im (t : ℝ) : (ctr t).im = t := by
  simp [ctr]

lemma ctr_ne_one (t : ℝ) : ctr t ≠ 1 := by
  intro h
  have h' := congrArg Complex.re h
  rw [ctr_re] at h'
  norm_num at h'

lemma half_le_norm_Lent_ctr (hI : PI.LInvRight) (χ : DirichletCharacter ℂ N) (t : ℝ) :
    1 / 2 ≤ ‖Lent χ (ctr t)‖ := by
  have hL := hI N χ (ctr t) (by rw [ctr_re]; norm_num)
  have h21 : (2 : ℝ) / (2 - 1) = 2 := by norm_num
  rw [ctr_re, h21] at hL
  have hne := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (s := ctr t)
    (Or.inr (ctr_ne_one t)) (by rw [ctr_re]; norm_num)
  have hpos : 0 < ‖LFunction χ (ctr t)‖ := norm_pos_iff.mpr hne
  have hL2 : 1 / 2 ≤ ‖LFunction χ (ctr t)‖ := by
    have h1 := mul_le_mul_of_nonneg_left hL hpos.le
    rw [mul_inv_cancel₀ hpos.ne'] at h1
    linarith
  rw [Lent_eq χ (ctr_ne_one t), norm_mul]
  have hf : 1 ≤ ‖1 + del1 χ * (ctr t - 2)‖ := by
    have hre : (1 + del1 χ * (ctr t - 2)).re = 1 := by
      unfold del1 ctr
      split_ifs <;> norm_num
    have := Complex.abs_re_le_norm (1 + del1 χ * (ctr t - 2))
    rw [hre, abs_one] at this
    exact this
  have := mul_le_mul hf hL2 (by norm_num) (by positivity)
  linarith

def Mfun (A C : ℝ) (N : ℕ) (t : ℝ) : ℝ := |Real.log (2 * C)| + A * Real.log (4 * (N * (|t| + 2)))

lemma Mfun_nonneg {A C : ℝ} (hA : 0 < A) (N : ℕ) [NeZero N] (t : ℝ) : 0 ≤ Mfun A C N t := by
  unfold Mfun
  have h := two_le_arg N t
  have h3 : 0 ≤ Real.log (4 * (N * (|t| + 2))) := Real.log_nonneg (by linarith)
  have h4 := abs_nonneg (Real.log (2 * C))
  have h5 := mul_nonneg hA.le h3
  linarith

lemma Mfun_le {A C : ℝ} (hA : 0 < A) (N : ℕ) [NeZero N] (t : ℝ) :
    Mfun A C N t ≤ (2 * |Real.log (2 * C)| + 3 * A) * LL N t := by
  unfold Mfun
  have hX : (0 : ℝ) < N * (|t| + 2) := by linarith [two_le_arg N t]
  have h4 : Real.log (4 * (N * (|t| + 2))) = Real.log 4 + LL N t := by
    rw [Real.log_mul (by norm_num) hX.ne']
    rfl
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h1 := one_le_two_LL N t
  have h2 := log_two_le_LL N t
  have ha := abs_nonneg (Real.log (2 * C))
  rw [h4, hl4]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hA.le]

lemma le_exp_Mfun {A C : ℝ} (hC : 0 < C) (N : ℕ) [NeZero N] (t : ℝ) :
    2 * C * (4 * (N * (|t| + 2))) ^ A ≤ Real.exp (Mfun A C N t) := by
  unfold Mfun
  have hY : (0 : ℝ) < 4 * (N * (|t| + 2)) := by linarith [two_le_arg N t]
  rw [Real.exp_add, Real.rpow_def_of_pos hY, mul_comm (Real.log (4 * (N * (|t| + 2)))) A]
  have h2C : 2 * C ≤ Real.exp |Real.log (2 * C)| := by
    calc 2 * C = Real.exp (Real.log (2 * C)) := (Real.exp_log (by linarith)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (le_abs_self _)
  exact mul_le_mul_of_nonneg_right h2C (Real.exp_pos _).le

theorem Lent_disc_bound {A C : ℝ} (hA : 0 < A) (hC : 0 < C) (hG : LGrowth A C) (hI : PI.LInvRight)
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (t : ℝ) :
    ∀ z ∈ closedBall (ctr t) 6, ‖Lent χ z‖ ≤ Real.exp (Mfun A C N t) * ‖Lent χ (ctr t)‖ := by
  intro z hz
  have hz' : ‖z - ctr t‖ ≤ 6 := by rwa [Metric.mem_closedBall, dist_eq_norm] at hz
  have hre := (Complex.abs_re_le_norm (z - ctr t)).trans hz'
  have him := (Complex.abs_im_le_norm (z - ctr t)).trans hz'
  rw [Complex.sub_re, ctr_re] at hre
  rw [Complex.sub_im, ctr_im] at him
  have h1 : -4 ≤ z.re := by linarith [neg_abs_le (z.re - 2)]
  have h2 : z.re ≤ 8 := by linarith [le_abs_self (z.re - 2)]
  have h3 : |z.im| ≤ |t| + 6 := by
    have := abs_sub_abs_le_abs_sub z.im t
    linarith
  have hb := Lent_bound hA hC hG hχ h1 h2 h3
  have he := le_exp_Mfun (A := A) hC N t
  have hh := half_le_norm_Lent_ctr hI χ t
  have hE := Real.exp_pos (Mfun A C N t)
  have hP : 0 ≤ C * (4 * (N * (|t| + 2))) ^ A := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hh hE.le]

end PI.EF

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.HalfLeNormLentCtr

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.NormSubCtrSq
section

noncomputable section

namespace PI.EF

open Complex Metric Filter Topology Set DirichletCharacter

variable {N : ℕ} [NeZero N]

def DZ (χ : DirichletCharacter ℂ N) (t : ℝ) : Set ℂ := {ρ | ρ ∈ closedBall (ctr t) (11 / 4) ∧ Lent χ ρ = 0}

lemma norm_sub_ctr_sq (ρ : ℂ) (t : ℝ) : ‖ρ - ctr t‖ ^ 2 = (ρ.re - 2) ^ 2 + (ρ.im - t) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, ctr_re, ctr_im]
  ring

private lemma Lent_eq_zero_iff_LFunction_eq_zero_of_ne_one (χ : DirichletCharacter ℂ N) {ρ : ℂ} (hρ : ρ ≠ 1) :
    Lent χ ρ = 0 ↔ LFunction χ ρ = 0 := by
  unfold Lent
  split_ifs with h
  · subst h
    simp [DirichletCharacter.LFunctionTrivChar₁, Function.update_apply, hρ, sub_eq_zero]
  · exact Iff.rfl

lemma DZ_facts (hZL : ZeroLocus) {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {t : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ DZ χ t) :
    ρ ≠ 1 ∧ LFunction χ ρ = 0 ∧ |ρ.im - t| ≤ 3 ∧
      ((0 < ρ.re ∧ ρ.re < 1) ∨ (ρ = 0 ∧ χ.Even ∧ χ ≠ 1)) := by
  obtain ⟨hb, hz⟩ := hρ
  rw [Metric.mem_closedBall, dist_eq_norm] at hb
  have hsq := norm_sub_ctr_sq ρ t
  have hn := norm_nonneg (ρ - ctr t)
  have hx2 : ‖ρ - ctr t‖ ^ 2 ≤ (11 / 4) ^ 2 := by nlinarith
  have hre : -3 / 4 ≤ ρ.re := by nlinarith [sq_nonneg (ρ.im - t)]
  have him : |ρ.im - t| ≤ 3 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (ρ.re - 2)]
  have hne : ρ ≠ 1 := by
    rintro rfl
    unfold Lent at hz
    split_ifs at hz with h
    · subst h
      first
        | exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero _ hz
        | exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero hz
    · exact DirichletCharacter.LFunction_apply_one_ne_zero h hz
  have hL : LFunction χ ρ = 0 := (Lent_eq_zero_iff_LFunction_eq_zero_of_ne_one χ hne).1 hz
  refine ⟨hne, hL, him, ?_⟩
  rcases hZL N χ hχ ρ (by linarith) hne hL with h | h | ⟨rfl, -⟩
  · exact Or.inl h
  · exact Or.inr h
  · norm_num at hre

lemma far_sum_le {Cw : ℝ} (hW : ZerosWindowWith Cw) (hZL : ZeroLocus) {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) {t : ℝ} (s : ℂ) (hs : s.im = t) (E : Finset ℂ)
    (hE : ∀ ρ ∈ E, ρ ∈ DZ χ t ∧ ρ ∉ ZerosNear χ t ∧ ρ ≠ 0) :
    ‖∑ ρ ∈ E, (mult χ ρ : ℂ) / (s - ρ)‖ ≤
      Cw * Real.log (N * (|t + 2| + 2)) + Cw * Real.log (N * (|t - 2| + 2)) := by
  classical
  have hE' : ∀ ρ ∈ E, 1 ≤ ‖s - ρ‖ ∧ (ρ ∈ ZerosNear χ (t + 2) ∨ ρ ∈ ZerosNear χ (t - 2)) := by
    intro ρ hρ
    obtain ⟨hD, hN, h0⟩ := hE ρ hρ
    obtain ⟨-, hL, him, hcase⟩ := DZ_facts hZL hχ hD
    have hstrip : 0 < ρ.re ∧ ρ.re < 1 := by
      rcases hcase with h | ⟨h, -⟩
      · exact h
      · exact absurd h h0
    have hfar : 1 < |ρ.im - t| := by
      by_contra hc
      push_neg at hc
      exact hN ⟨hstrip.1, hstrip.2, hc, hL⟩
    refine ⟨?_, ?_⟩
    · calc (1 : ℝ) ≤ |ρ.im - t| := hfar.le
        _ = |(s - ρ).im| := by rw [Complex.sub_im, hs, abs_sub_comm]
        _ ≤ ‖s - ρ‖ := Complex.abs_im_le_norm _
    · rcases le_or_gt 0 (ρ.im - t) with h | h
      · left
        refine ⟨hstrip.1, hstrip.2, ?_, hL⟩
        rw [abs_of_nonneg h] at hfar him
        rw [abs_le]
        constructor <;> linarith
      · right
        refine ⟨hstrip.1, hstrip.2, ?_, hL⟩
        rw [abs_of_neg h] at hfar him
        rw [abs_le]
        constructor <;> linarith
  obtain ⟨hfinP, hsumP⟩ := hW N χ hχ (t + 2)
  obtain ⟨hfinM, hsumM⟩ := hW N χ hχ (t - 2)
  have step1 : ‖∑ ρ ∈ E, (mult χ ρ : ℂ) / (s - ρ)‖ ≤ ∑ ρ ∈ E, (mult χ ρ : ℝ) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
    rw [norm_div]
    have h1 := (hE' ρ hρ).1
    have hc : ‖(mult χ ρ : ℂ)‖ = (mult χ ρ : ℝ) := by
      first
        | exact Complex.norm_natCast _
        | simp
    rw [hc]
    exact div_le_self (Nat.cast_nonneg _) h1
  have step2 : ∑ ρ ∈ E, (mult χ ρ : ℝ) ≤
      ∑ ρ ∈ hfinP.toFinset, (mult χ ρ : ℝ) + ∑ ρ ∈ hfinM.toFinset, (mult χ ρ : ℝ) := by
    have hsub : E ⊆ hfinP.toFinset ∪ hfinM.toFinset := by
      intro ρ hρ
      rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
      exact (hE' ρ hρ).2
    calc ∑ ρ ∈ E, (mult χ ρ : ℝ) ≤ ∑ ρ ∈ hfinP.toFinset ∪ hfinM.toFinset, (mult χ ρ : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ ∑ ρ ∈ hfinP.toFinset, (mult χ ρ : ℝ) + ∑ ρ ∈ hfinM.toFinset, (mult χ ρ : ℝ) := by
          rw [← Finset.sum_union_inter]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hP : ∑ ρ ∈ hfinP.toFinset, (mult χ ρ : ℝ) ≤ Cw * Real.log (N * (|t + 2| + 2)) := by
    calc _ = ∑ᶠ ρ ∈ ZerosNear χ (t + 2), (mult χ ρ : ℝ) :=
          (finsum_mem_eq_finite_toFinset_sum _ hfinP).symm
      _ ≤ _ := hsumP
  have hM : ∑ ρ ∈ hfinM.toFinset, (mult χ ρ : ℝ) ≤ Cw * Real.log (N * (|t - 2| + 2)) := by
    calc _ = ∑ᶠ ρ ∈ ZerosNear χ (t - 2), (mult χ ρ : ℝ) :=
          (finsum_mem_eq_finite_toFinset_sum _ hfinM).symm
      _ ≤ _ := hsumM
  linarith

lemma zero_term_le (hZL : ZeroLocus) {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {t : ℝ}
    (s : ℂ) (hs : s.im = t) :
    ‖(open Classical in if (0 : ℂ) ∈ DZ χ t then (mult χ 0 : ℂ) / (s - 0) else 0) - eps0 χ / s‖
      ≤ 1 := by
  classical
  by_cases h0 : (0 : ℂ) ∈ DZ χ t
  · obtain ⟨-, hL, -, h⟩ := DZ_facts hZL hχ h0
    rcases h with h | h
    · simp at h
    · obtain ⟨-, he, h1⟩ := h
      have hm := (mult_zero_of_even hχ he h1).2
      simp only [h0, if_true, mult, hm, eps0, he, h1, ne_eq, not_false_eq_true, and_self, sub_zero]
      simp
  · simp only [h0, if_false, zero_sub, norm_neg]
    unfold eps0
    split_ifs with he
    · have hL := (mult_zero_of_even hχ he.1 he.2).1
      have h0' : ¬ ((0 : ℂ) ∈ closedBall (ctr t) (11 / 4)) := by
        intro hb
        exact h0 ⟨hb, (Lent_eq_zero_iff χ (by norm_num)).2 hL⟩
      rw [mem_closedBall, dist_eq_norm, not_le, zero_sub] at h0'
      have h1 := norm_sub_ctr_sq 0 t
      simp only [zero_re, zero_im, zero_sub] at h1
      have h2 : 1 < t ^ 2 := by nlinarith [norm_nonneg (-ctr t)]
      have h3 : 1 ≤ ‖s‖ := by
        have h4 := Complex.abs_im_le_norm s
        rw [hs] at h4
        have h5 : 1 < |t| := by
          by_contra h6
          have := abs_le.1 (not_lt.1 h6)
          nlinarith
        linarith
      rw [norm_div, norm_one]
      exact div_le_one_of_le₀ h3 (norm_nonneg _)
    · simp

end PI.EF

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.NormSubCtrSq

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.LogWindowLe
section

noncomputable section

namespace PI.EF

open Complex Metric Filter Topology Set DirichletCharacter

variable {N : ℕ} [NeZero N]

lemma log_window_le (N : ℕ) [NeZero N] {t u : ℝ} (hu : |u| ≤ |t| + 2) :
    Real.log (N * (|u| + 2)) ≤ 2 * LL N t := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have ht := abs_nonneg t
  have hu0 := abs_nonneg u
  rw [LL.eq_1]
  have hpos : 0 < (N : ℝ) * (|u| + 2) := by positivity
  have h1 : (N : ℝ) * (|u| + 2) ≤ N * (|t| + 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : |t| + 4 ≤ (|t| + 2) ^ 2 := by nlinarith
  have h3 : (N : ℝ) * (|t| + 4) ≤ (N : ℝ) ^ 2 * (|t| + 2) ^ 2 := by
    calc (N : ℝ) * (|t| + 4) ≤ (N : ℝ) ^ 2 * (|t| + 4) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
      _ ≤ (N : ℝ) ^ 2 * (|t| + 2) ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
  calc Real.log (N * (|u| + 2)) ≤ Real.log ((N * (|t| + 2)) ^ 2) :=
        Real.log_le_log hpos (by rw [mul_pow]; linarith)
    _ = 2 * Real.log (N * (|t| + 2)) := by rw [Real.log_pow]; norm_num

theorem mem_ball_ctr (s : ℂ) (h1 : -1 / 2 ≤ s.re) (h2 : s.re ≤ 3) :
    s ∈ closedBall (ctr s.im) (5 / 2) := by
  rw [Metric.mem_closedBall, ctr.eq_1, Complex.dist_eq]
  have h : s - (2 + (s.im : ℂ) * Complex.I) = ((s.re - 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

lemma sum_DZ_eq {χ : DirichletCharacter ℂ N} (t : ℝ)
    (hfin : (DZ χ t).Finite) (F : ℂ → ℂ) :
    ∃ E : Finset ℂ, (∀ ρ ∈ E, ρ ∈ DZ χ t ∧ ρ ∉ ZerosNear χ t ∧ ρ ≠ 0) ∧
      ∑ᶠ ρ ∈ DZ χ t, F ρ = ∑ᶠ ρ ∈ ZerosNear χ t, F ρ + ∑ ρ ∈ E, F ρ +
        (open Classical in if (0 : ℂ) ∈ DZ χ t then F 0 else 0) := by
  classical
  have hsub : ZerosNear χ t ⊆ DZ χ t := by
    intro ρ hρ
    rw [ZerosNear.eq_1] at hρ
    obtain ⟨h0, h1, him, hL⟩ := hρ
    rw [DZ.eq_1, Set.mem_setOf_eq]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, ctr.eq_1, Complex.dist_eq]
      have hre : (ρ - (2 + (t : ℂ) * Complex.I)).re = ρ.re - 2 := by simp
      have him' : (ρ - (2 + (t : ℂ) * Complex.I)).im = ρ.im - t := by simp
      obtain ⟨ha, hb⟩ := abs_le.mp him
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_apply,
        hre, him']
      nlinarith
    · have hne : ρ ≠ 1 := by
        intro h
        rw [h] at h1
        norm_num at h1
      rw [Lent.eq_1]
      split_ifs with hχ
      · subst hχ
        have key : DirichletCharacter.LFunctionTrivChar₁ N ρ =
            (ρ - 1) * DirichletCharacter.LFunctionTrivChar N ρ := by
          first
          | simp [DirichletCharacter.LFunctionTrivChar₁, Function.update_apply, hne]
          | (unfold DirichletCharacter.LFunctionTrivChar₁; rw [Function.update_of_ne hne])
          | exact DirichletCharacter.LFunctionTrivChar₁_apply_ne_one N hne
        rw [key]
        exact mul_eq_zero_of_right _ hL
      · exact hL
  have h0Z : (0 : ℂ) ∉ ZerosNear χ t := by
    intro h
    rw [ZerosNear.eq_1] at h
    obtain ⟨h0, -⟩ := h
    simp at h0
  have hZ : (ZerosNear χ t).Finite := hfin.subset hsub
  refine ⟨(hfin.toFinset.filter (fun ρ => ρ ∉ ZerosNear χ t)).filter (fun ρ => ρ ≠ 0), ?_, ?_⟩
  · intro ρ hρ
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hρ
    exact ⟨hρ.1.1, hρ.1.2, hρ.2⟩
  · rw [finsum_mem_eq_finite_toFinset_sum F hfin, finsum_mem_eq_finite_toFinset_sum F hZ,
      ← Finset.sum_filter_add_sum_filter_not hfin.toFinset (fun ρ => ρ ∈ ZerosNear χ t)]
    have e1 : hfin.toFinset.filter (fun ρ => ρ ∈ ZerosNear χ t) = hZ.toFinset := by
      ext ρ
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
    rw [e1, add_assoc]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not
      (hfin.toFinset.filter (fun ρ => ρ ∉ ZerosNear χ t)) (fun ρ => ρ ≠ 0)]
    congr 1
    split_ifs with hD
    · have e2 : (hfin.toFinset.filter (fun ρ => ρ ∉ ZerosNear χ t)).filter
          (fun ρ => ¬ ρ ≠ 0) = {0} := by
        ext ρ
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_singleton, ne_eq,
          not_not]
        constructor
        · rintro ⟨-, h⟩
          exact h
        · rintro rfl
          exact ⟨⟨hD, h0Z⟩, rfl⟩
      rw [e2, Finset.sum_singleton]
    · apply Finset.sum_eq_zero
      intro ρ hρ
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, ne_eq, not_not] at hρ
      exact absurd (hρ.2 ▸ hρ.1.1) hD

theorem localLemma_of (hI : PI.LInvRight) : GlueLocalLemma := by
  intro hLA hG hZL hW
  obtain ⟨A, C, hA, hC, hG⟩ := hG
  obtain ⟨Cw, hCw, hW⟩ := hW
  obtain ⟨C₀, hC₀, hloc⟩ := hLA (5 / 2) (11 / 4) 6 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C₀ * (2 * |Real.log (2 * C)| + 3 * A) + 4 * Cw + 2, by positivity, ?_⟩
  intro N _ χ hχ s h1 h2 hLs hs1
  have hc0 : Lent χ (ctr s.im) ≠ 0 := by
    have := half_le_norm_Lent_ctr hI χ s.im
    exact norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) this)
  obtain ⟨hfin, hbound⟩ := hloc (Lent χ) (ctr s.im) (Mfun A C N s.im)
    (fun z _ => (differentiable_Lent χ).analyticAt z) hc0 (Mfun_nonneg hA N s.im)
    (Lent_disc_bound hA hC hG hI hχ s.im)
  have hLs' : Lent χ s ≠ 0 := fun h => hLs ((Lent_eq_zero_iff χ hs1).1 h)
  have hb := hbound s (mem_ball_ctr s h1 h2) hLs'
  have hfin' : (DZ χ s.im).Finite := hfin
  have econgr : ∑ᶠ ρ ∈ {ρ | ρ ∈ closedBall (ctr s.im) (11 / 4) ∧ Lent χ ρ = 0},
      (analyticOrderNatAt (Lent χ) ρ : ℂ) / (s - ρ) =
      ∑ᶠ ρ ∈ DZ χ s.im, (mult χ ρ : ℂ) / (s - ρ) :=
    finsum_mem_congr rfl (fun ρ hρ => by rw [order_Lent χ (DZ_facts hZL hχ hρ).1])
  rw [econgr] at hb
  obtain ⟨E, hE, hdec⟩ := sum_DZ_eq s.im hfin' (fun ρ => (mult χ ρ : ℂ) / (s - ρ))
  have hfar := far_sum_le hW hZL hχ s rfl E hE
  have hzero := zero_term_le hZL hχ s rfl
  have hM := Mfun_le (C := C) hA N s.im
  have hw1 := log_window_le N (t := s.im) (u := s.im + 2)
    ((abs_add_le _ _).trans (by norm_num))
  have hw2 := log_window_le N (t := s.im) (u := s.im - 2)
    ((abs_sub _ _).trans (by norm_num))
  have hL1 := one_le_two_LL N s.im
  have key : logDeriv (LFunction χ) s - ∑ᶠ ρ ∈ ZerosNear χ s.im, (mult χ ρ : ℂ) / (s - ρ) -
      eps0 χ / s + del1 χ / (s - 1) =
      (logDeriv (Lent χ) s - ∑ᶠ ρ ∈ DZ χ s.im, (mult χ ρ : ℂ) / (s - ρ)) +
        ∑ ρ ∈ E, (mult χ ρ : ℂ) / (s - ρ) +
        ((open Classical in if (0 : ℂ) ∈ DZ χ s.im then (mult χ 0 : ℂ) / (s - 0) else 0) -
          eps0 χ / s) := by
    rw [logDeriv_Lent χ hs1 hLs, hdec]
    ring
  rw [key]
  have hMnn := Mfun_nonneg (C := C) hA N s.im
  calc _ ≤ ‖logDeriv (Lent χ) s - ∑ᶠ ρ ∈ DZ χ s.im, (mult χ ρ : ℂ) / (s - ρ)‖ +
        ‖∑ ρ ∈ E, (mult χ ρ : ℂ) / (s - ρ)‖ +
        ‖(open Classical in if (0 : ℂ) ∈ DZ χ s.im then (mult χ 0 : ℂ) / (s - 0) else 0) -
          eps0 χ / s‖ := norm_add₃_le
    _ ≤ C₀ * Mfun A C N s.im + (Cw * Real.log (N * (|s.im + 2| + 2)) +
        Cw * Real.log (N * (|s.im - 2| + 2))) + 1 := add_le_add (add_le_add hb hfar) hzero
    _ ≤ C₀ * ((2 * |Real.log (2 * C)| + 3 * A) * LL N s.im) +
        (Cw * (2 * LL N s.im) + Cw * (2 * LL N s.im)) + 2 * LL N s.im := by
        gcongr
    _ = (C₀ * (2 * |Real.log (2 * C)| + 3 * A) + 4 * Cw + 2) * Real.log (N * (|s.im| + 2)) := by
        unfold LL
        ring

end PI.EF

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.LogWindowLe

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.LGrowthGamma
section

noncomputable section

namespace PI.EF

open Complex Filter Set

theorem norm_Gamma_le {w : ℂ} (hw : 0 < w.re) : ‖Complex.Gamma w‖ ≤ Real.Gamma w.re := by
  rw [Complex.Gamma_eq_integral hw, Real.Gamma_eq_integral hw, Complex.GammaIntegral]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' : 0 < x := hx
  simp only
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx', Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  simp

theorem norm_le_norm_of {a b : ℂ} (h1 : |a.re| ≤ |b.re|) (h2 : |a.im| ≤ |b.im|) : ‖a‖ ≤ ‖b‖ := by
  have h : ‖a‖ ^ 2 ≤ ‖b‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    have := sq_le_sq.mpr h1
    have := sq_le_sq.mpr h2
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg a) (norm_nonneg b) two_ne_zero).mp h

theorem norm_sq_Gamma_half (t : ℝ) :
    ‖Complex.Gamma (1 / 2 + t * I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * t) := by
  set z : ℂ := 1 / 2 + t * I with hz
  have hconj : 1 - z = (starRingEnd ℂ) z := by
    apply Complex.ext
    · simp [hz]; norm_num
    · simp [hz]
  have h := Complex.Gamma_mul_Gamma_one_sub z
  rw [hconj, Complex.Gamma_conj, Complex.mul_conj] at h
  have hs : Complex.sin (Real.pi * z) = ((Real.cosh (Real.pi * t) : ℝ) : ℂ) := by
    have e : (Real.pi : ℂ) * z = ((Real.pi * t : ℝ) : ℂ) * I + Real.pi / 2 := by
      rw [hz]; push_cast; ring
    rw [e, Complex.sin_add_pi_div_two, Complex.cos_mul_I, Complex.ofReal_cosh]
  rw [hs] at h
  have h' : normSq (Complex.Gamma z) = Real.pi / Real.cosh (Real.pi * t) := by exact_mod_cast h
  rw [← h', Complex.normSq_eq_norm_sq]

theorem half_line (t : ℝ) :
    ‖Complex.Gamma (1 / 2 + t * I)‖ * Real.exp (Real.pi / 2 * |t|) ≤ 3 := by
  have h := norm_sq_Gamma_half t
  have hpi := Real.pi_pos
  have hc : Real.exp (Real.pi * |t|) / 2 ≤ Real.cosh (Real.pi * t) := by
    rw [← Real.cosh_abs, abs_mul, abs_of_pos hpi, Real.cosh_eq]
    have := Real.exp_pos (-(Real.pi * |t|))
    linarith
  have he : Real.exp (Real.pi / 2 * |t|) ^ 2 = Real.exp (Real.pi * |t|) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hE := Real.exp_pos (Real.pi * |t|)
  have hsq : (‖Complex.Gamma (1 / 2 + t * I)‖ * Real.exp (Real.pi / 2 * |t|)) ^ 2 ≤ 9 := by
    rw [mul_pow, h, he, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have := Real.pi_lt_four
    nlinarith
  have h0 : 0 ≤ ‖Complex.Gamma (1 / 2 + t * I)‖ * Real.exp (Real.pi / 2 * |t|) := by positivity
  by_contra hcon
  rw [not_le] at hcon
  nlinarith

def frobeniusStickelbergerDetMulSigmaCube (w : ℂ) : ℂ := Complex.Gamma w * Complex.exp (-(Real.pi / 2) * I * w) / (w + 1) ^ 5

theorem norm_twistedGamma (w : ℂ) :
    ‖frobeniusStickelbergerDetMulSigmaCube w‖ = ‖Complex.Gamma w‖ * Real.exp (Real.pi / 2 * w.im) / ‖w + 1‖ ^ 5 := by
  unfold frobeniusStickelbergerDetMulSigmaCube
  rw [norm_div, norm_mul, norm_pow, Complex.norm_exp]
  congr 3
  simp

theorem one_le_norm_add_one {w : ℂ} (hw : 0 ≤ w.re) : 1 ≤ ‖w + 1‖ := by
  have h := Complex.abs_re_le_norm (w + 1)
  have : |(w + 1).re| = w.re + 1 := by
    rw [Complex.add_re, Complex.one_re, abs_of_nonneg (by linarith)]
  linarith

theorem eq_re_add_im (w : ℂ) : w = (w.re : ℂ) + w.im * I := (Complex.re_add_im w).symm

theorem norm_twistedGamma_le_of_re_eq_half (w : ℂ) (hw : w.re = 1 / 2) : ‖frobeniusStickelbergerDetMulSigmaCube w‖ ≤ 3 := by
  rw [norm_twistedGamma]
  have h1 := one_le_norm_add_one (w := w) (by rw [hw]; norm_num)
  have e : w = 1 / 2 + (w.im : ℂ) * I := by
    conv_lhs => rw [eq_re_add_im w, hw]
    push_cast
    ring
  have h2 := half_line w.im
  rw [← e] at h2
  have h3 : Real.exp (Real.pi / 2 * w.im) ≤ Real.exp (Real.pi / 2 * |w.im|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  have h4 : (1 : ℝ) ≤ ‖w + 1‖ ^ 5 := one_le_pow₀ h1
  rw [div_le_iff₀ (by linarith)]
  have h5 : ‖Complex.Gamma w‖ * Real.exp (Real.pi / 2 * w.im) ≤ 3 :=
    (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans h2
  nlinarith

theorem Gamma_add_five (z : ℂ) (hz : 0 < z.re) :
    Complex.Gamma (z + 5) = (z + 4) * ((z + 3) * ((z + 2) * ((z + 1) * (z * Complex.Gamma z)))) := by
  have ne : ∀ k : ℕ, z + k ≠ 0 := by
    intro k h
    have := congrArg Complex.re h
    simp at this
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have h0 := Complex.Gamma_add_one z (by simpa using ne 0)
  have h1 := Complex.Gamma_add_one (z + 1) (by simpa using ne 1)
  have h2 := Complex.Gamma_add_one (z + 2) (by simpa using ne 2)
  have h3 := Complex.Gamma_add_one (z + 3) (by simpa using ne 3)
  have h4 := Complex.Gamma_add_one (z + 4) (by simpa using ne 4)
  rw [show z + 5 = z + 4 + 1 by ring, h4, show z + 4 = z + 3 + 1 by ring, h3,
    show z + 3 = z + 2 + 1 by ring, h2, show z + 2 = z + 1 + 1 by ring, h1, h0]

theorem norm_twistedGamma_le_of_re_eq_eleven_halves (w : ℂ) (hw : w.re = 11 / 2) : ‖frobeniusStickelbergerDetMulSigmaCube w‖ ≤ 3 := by
  rw [norm_twistedGamma]
  have h1 := one_le_norm_add_one (w := w) (by rw [hw]; norm_num)
  set z : ℂ := 1 / 2 + (w.im : ℂ) * I with hz
  have e : w = z + 5 := by
    conv_lhs => rw [eq_re_add_im w, hw]
    rw [hz]
    push_cast
    ring
  have hzre : z.re = 1 / 2 := by simp [hz]
  have hzim : z.im = w.im := by simp [hz]
  have h2 := half_line w.im
  rw [← hz] at h2
  have h3 : Real.exp (Real.pi / 2 * w.im) ≤ Real.exp (Real.pi / 2 * |w.im|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  have hb : ∀ k : ℝ, 0 ≤ k → k ≤ 4 → ‖z + (k : ℂ)‖ ≤ ‖w + 1‖ := by
    intro k hk0 hk4
    apply norm_le_norm_of
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, hzre, hw]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by norm_num)]
      linarith
    · simp [hzim]
  have b0 : ‖z‖ ≤ ‖w + 1‖ := by simpa using hb 0 (le_refl _) (by norm_num)
  have b1 : ‖z + 1‖ ≤ ‖w + 1‖ := by simpa using hb 1 (by norm_num) (by norm_num)
  have b2 : ‖z + 2‖ ≤ ‖w + 1‖ := by simpa using hb 2 (by norm_num) (by norm_num)
  have b3 : ‖z + 3‖ ≤ ‖w + 1‖ := by simpa using hb 3 (by norm_num) (by norm_num)
  have b4 : ‖z + 4‖ ≤ ‖w + 1‖ := by simpa using hb 4 (by norm_num) (by norm_num)
  have hG : ‖Complex.Gamma w‖ ≤ ‖w + 1‖ ^ 5 * ‖Complex.Gamma z‖ := by
    rw [e, Gamma_add_five z (by rw [hzre]; norm_num), ← e]
    simp only [norm_mul]
    set X := ‖w + 1‖
    have hX : 0 ≤ X := norm_nonneg _
    have hg := norm_nonneg (Complex.Gamma z)
    calc ‖z + 4‖ * (‖z + 3‖ * (‖z + 2‖ * (‖z + 1‖ * (‖z‖ * ‖Complex.Gamma z‖))))
        ≤ X * (X * (X * (X * (X * ‖Complex.Gamma z‖)))) := by gcongr
      _ = X ^ 5 * ‖Complex.Gamma z‖ := by ring
  have hpos : 0 < ‖w + 1‖ ^ 5 := by positivity
  rw [div_le_iff₀ hpos]
  calc ‖Complex.Gamma w‖ * Real.exp (Real.pi / 2 * w.im)
      ≤ (‖w + 1‖ ^ 5 * ‖Complex.Gamma z‖) * Real.exp (Real.pi / 2 * |w.im|) :=
        mul_le_mul hG h3 (Real.exp_pos _).le (by positivity)
    _ = (‖Complex.Gamma z‖ * Real.exp (Real.pi / 2 * |w.im|)) * ‖w + 1‖ ^ 5 := by ring
    _ ≤ 3 * ‖w + 1‖ ^ 5 := mul_le_mul_of_nonneg_right h2 hpos.le

set_option maxHeartbeats 0 in
theorem diffContOnCl_twistedGamma : DiffContOnCl ℂ frobeniusStickelbergerDetMulSigmaCube (re ⁻¹' Ioo (1 / 2 : ℝ) (11 / 2)) := by
  apply DifferentiableOn.diffContOnCl
  have hcl : closure (re ⁻¹' Ioo (1 / 2 : ℝ) (11 / 2)) ⊆ re ⁻¹' Icc (1 / 2 : ℝ) (11 / 2) :=
    closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage Complex.continuous_re)
  intro w hw
  have hw' := hcl hw
  have hre : (1 / 2 : ℝ) ≤ w.re := hw'.1
  apply DifferentiableAt.differentiableWithinAt
  unfold frobeniusStickelbergerDetMulSigmaCube
  apply DifferentiableAt.div
  · apply DifferentiableAt.mul
    · apply Complex.differentiableAt_Gamma
      intro m h
      have := congrArg Complex.re h
      simp at this
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    · fun_prop
  · fun_prop
  · apply pow_ne_zero
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith

theorem norm_twistedGamma_le {w : ℂ} (h1 : 1 / 2 ≤ w.re) (h2 : w.re ≤ 11 / 2) : ‖frobeniusStickelbergerDetMulSigmaCube w‖ ≤ 3 := by
  refine PhragmenLindelof.vertical_strip diffContOnCl_twistedGamma ?_ norm_twistedGamma_le_of_re_eq_half norm_twistedGamma_le_of_re_eq_eleven_halves h1 h2
  refine ⟨1 / 2, ?_, Real.pi, ?_⟩
  · have := Real.pi_gt_three
    rw [lt_div_iff₀ (by norm_num)]
    linarith
  · apply Asymptotics.IsBigO.of_bound (max (Real.Gamma (1 / 2)) (Real.Gamma (11 / 2)))
    apply Filter.eventually_inf_principal.mpr
    apply Filter.Eventually.of_forall
    intro z hz
    have hz1 : (1 / 2 : ℝ) < z.re := hz.1
    have hz2 : z.re < 11 / 2 := hz.2
    rw [norm_twistedGamma, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have a1 : ‖Complex.Gamma z‖ ≤ max (Real.Gamma (1 / 2)) (Real.Gamma (11 / 2)) :=
      (norm_Gamma_le (by linarith)).trans
        (Real.convexOn_Gamma.le_max_of_mem_Icc (by norm_num [Set.mem_Ioi]) (by norm_num [Set.mem_Ioi])
          ⟨hz1.le, hz2.le⟩)
    have a2 : Real.exp (Real.pi / 2 * z.im) ≤ Real.exp (Real.pi * Real.exp (1 / 2 * |z.im|)) := by
      apply Real.exp_le_exp.mpr
      have q1 := Real.add_one_le_exp (1 / 2 * |z.im|)
      have q2 := le_abs_self z.im
      have q3 := abs_nonneg z.im
      have hpi := Real.pi_pos
      nlinarith
    have a3 : (1 : ℝ) ≤ ‖z + 1‖ ^ 5 := one_le_pow₀ (one_le_norm_add_one (by linarith))
    rw [div_le_iff₀ (by linarith)]
    have a4 : 0 ≤ max (Real.Gamma (1 / 2)) (Real.Gamma (11 / 2)) := (norm_nonneg _).trans a1
    calc ‖Complex.Gamma z‖ * Real.exp (Real.pi / 2 * z.im)
        ≤ max (Real.Gamma (1 / 2)) (Real.Gamma (11 / 2)) *
            Real.exp (Real.pi * Real.exp (1 / 2 * |z.im|)) :=
          mul_le_mul a1 a2 (Real.exp_pos _).le a4
      _ ≤ max (Real.Gamma (1 / 2)) (Real.Gamma (11 / 2)) *
            Real.exp (Real.pi * Real.exp (1 / 2 * |z.im|)) * ‖z + 1‖ ^ 5 :=
          le_mul_of_one_le_right (mul_nonneg a4 (Real.exp_pos _).le) a3

theorem Gamma_decay {w : ℂ} (h1 : 1 / 2 ≤ w.re) (h2 : w.re ≤ 11 / 2) :
    ‖Complex.Gamma w‖ * Real.exp (Real.pi / 2 * |w.im|) ≤ 3 * ‖w + 1‖ ^ 5 := by
  have key : ∀ v : ℂ, 1 / 2 ≤ v.re → v.re ≤ 11 / 2 →
      ‖Complex.Gamma v‖ * Real.exp (Real.pi / 2 * v.im) ≤ 3 * ‖v + 1‖ ^ 5 := by
    intro v a b
    have h := norm_twistedGamma_le a b
    rw [norm_twistedGamma, div_le_iff₀ (by
      have := one_le_norm_add_one (w := v) (by linarith)
      positivity)] at h
    exact h
  rcases le_total 0 w.im with hi | hi
  · rw [abs_of_nonneg hi]
    exact key w h1 h2
  · rw [abs_of_nonpos hi]
    have h := key ((starRingEnd ℂ) w) (by simpa using h1) (by simpa using h2)
    rw [Complex.Gamma_conj, Complex.norm_conj, Complex.conj_im] at h
    have e : ‖(starRingEnd ℂ) w + 1‖ = ‖w + 1‖ := by
      rw [← Complex.norm_conj (w + 1), map_add, map_one]
    rw [e] at h
    exact h

end PI.EF

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.LGrowthGamma

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.LGrowthFE
section

noncomputable section

namespace PI.EF

open Complex DirichletCharacter
open scoped ZMod

variable {N : ℕ} [NeZero N]

theorem zmodL_const_mul (c : ℂ) (Φ : ZMod N → ℂ) (s : ℂ) :
    ZMod.LFunction (fun k => c * Φ k) s = c * ZMod.LFunction Φ s := by
  simp only [ZMod.LFunction, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem norm_gaussSum_le (χ : DirichletCharacter ℂ N) :
    ‖gaussSum χ (ZMod.stdAddChar (N := N))‖ ≤ N := by
  rw [gaussSum]
  calc ‖∑ a, χ a * ZMod.stdAddChar a‖ ≤ ∑ a : ZMod N, ‖χ a * ZMod.stdAddChar a‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _a : ZMod N, (1 : ℝ) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
        exact DirichletCharacter.norm_le_one χ a
    _ = N := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]

private theorem re_pi_mul_I_mul_div_two (w : ℂ) :
    ((Real.pi : ℂ) * I * w / 2).re = -(Real.pi / 2 * w.im) := by
  rw [show ((Real.pi : ℂ) * I * w / 2) = ((Real.pi / 2 : ℝ) : ℂ) * (I * w) by push_cast; ring,
    Complex.re_ofReal_mul, Complex.I_mul_re]
  ring

private theorem re_neg_pi_mul_I_mul_div_two (w : ℂ) :
    (-(Real.pi : ℂ) * I * w / 2).re = Real.pi / 2 * w.im := by
  rw [show (-(Real.pi : ℂ) * I * w / 2) = ((-(Real.pi / 2) : ℝ) : ℂ) * (I * w) by push_cast; ring,
    Complex.re_ofReal_mul, Complex.I_mul_re]
  ring

private theorem norm_LFunction_const_mul_le_of_norm_le (χ : DirichletCharacter ℂ N) {c : ℂ} (hc : ‖c‖ ≤ N)
    (w : ℂ) :
    ‖ZMod.LFunction (fun k => c * (χ : ZMod N → ℂ) k) w‖
      ≤ N * ‖ZMod.LFunction (χ : ZMod N → ℂ) w‖ := by
  rw [zmodL_const_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

theorem norm_L_one_sub_le {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {w : ℂ}
    (h1 : 1 / 2 ≤ w.re) (h2 : w.re ≤ 5) (h : χ 0 = 0 ∨ w ≠ 1) :
    ‖LFunction χ (1 - w)‖ ≤ 6 * (N : ℝ) ^ 5 * ‖w + 1‖ ^ 5 * ‖LFunction χ⁻¹ w‖ := by
  change ‖ZMod.LFunction (χ : ZMod N → ℂ) (1 - w)‖
    ≤ 6 * (N : ℝ) ^ 5 * ‖w + 1‖ ^ 5 * ‖ZMod.LFunction ((χ⁻¹ : DirichletCharacter ℂ N) : ZMod N → ℂ) w‖
  set L := ‖ZMod.LFunction ((χ⁻¹ : DirichletCharacter ℂ N) : ZMod N → ℂ) w‖ with hL
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  have hs : ∀ n : ℕ, w ≠ -n := by
    intro n hn
    have : w.re = -(n : ℝ) := by rw [hn]; simp
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hs' : (χ : ZMod N → ℂ) 0 = 0 ∨ w ≠ 1 := h
  rw [ZMod.LFunction_one_sub _ hs hs']
  set g := gaussSum χ (ZMod.stdAddChar (N := N)) with hg
  have hgN : ‖g‖ ≤ N := norm_gaussSum_le χ
  have hF : 𝓕 (χ : ZMod N → ℂ) = fun k => (g * χ⁻¹ (-1)) * (χ⁻¹ : DirichletCharacter ℂ N) k := by
    funext k
    rw [hχ.fourierTransform_eq_inv_mul_gaussSum, neg_eq_neg_one_mul k, map_mul]
    ring
  have hneg : (fun x => (χ : ZMod N → ℂ) (-x)) = χ (-1) • (χ : ZMod N → ℂ) := by
    funext x
    rw [Pi.smul_apply, smul_eq_mul, ← map_mul, neg_one_mul]
  have hc1 : ‖g * χ⁻¹ (-1)‖ ≤ N := by
    rw [norm_mul]
    calc ‖g‖ * ‖χ⁻¹ (-1)‖ ≤ N * 1 :=
          mul_le_mul hgN (DirichletCharacter.norm_le_one _ _) (norm_nonneg _) (by positivity)
      _ = N := mul_one _
  have hc2 : ‖χ (-1) * (g * χ⁻¹ (-1))‖ ≤ N := by
    rw [norm_mul]
    calc ‖χ (-1)‖ * ‖g * χ⁻¹ (-1)‖ ≤ 1 * N :=
          mul_le_mul (DirichletCharacter.norm_le_one _ _) hc1 (norm_nonneg _) (by positivity)
      _ = N := one_mul _
  have hA : ‖ZMod.LFunction (𝓕 (χ : ZMod N → ℂ)) w‖ ≤ N * L := by
    rw [hF]
    exact norm_LFunction_const_mul_le_of_norm_le χ⁻¹ hc1 w
  have hB : ‖ZMod.LFunction (𝓕 fun x => (χ : ZMod N → ℂ) (-x)) w‖ ≤ N * L := by
    rw [hneg, map_smul, hF]
    have e : (χ (-1) • fun k => (g * χ⁻¹ (-1)) * (χ⁻¹ : DirichletCharacter ℂ N) k)
        = fun k => (χ (-1) * (g * χ⁻¹ (-1))) * (χ⁻¹ : DirichletCharacter ℂ N) k := by
      funext k
      rw [Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    exact norm_LFunction_const_mul_le_of_norm_le χ⁻¹ hc2 w
  set E := Real.exp (Real.pi / 2 * |w.im|) with hE
  have he1 : ‖cexp ((Real.pi : ℂ) * I * w / 2)‖ ≤ E := by
    rw [Complex.norm_exp, re_pi_mul_I_mul_div_two]
    apply Real.exp_le_exp.mpr
    have := neg_abs_le w.im
    have := Real.pi_pos
    nlinarith
  have he2 : ‖cexp (-(Real.pi : ℂ) * I * w / 2)‖ ≤ E := by
    rw [Complex.norm_exp, re_neg_pi_mul_I_mul_div_two]
    apply Real.exp_le_exp.mpr
    have := le_abs_self w.im
    have := Real.pi_pos
    nlinarith
  have hP : ‖(N : ℂ) ^ (w - 1)‖ ≤ (N : ℝ) ^ 4 := by
    rw [Complex.norm_natCast_cpow_of_pos (NeZero.pos N), Complex.sub_re, Complex.one_re]
    calc (N : ℝ) ^ (w.re - 1) ≤ (N : ℝ) ^ ((4 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)
      _ = (N : ℝ) ^ 4 := Real.rpow_natCast _ _
  have hQ : ‖(2 * (Real.pi : ℂ)) ^ (-w)‖ ≤ 1 := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by linarith)
  have hGE : ‖Complex.Gamma w‖ * E ≤ 3 * ‖w + 1‖ ^ 5 :=
    Gamma_decay h1 (by linarith)
  have hsum : ‖cexp ((Real.pi : ℂ) * I * w / 2) * ZMod.LFunction (𝓕 (χ : ZMod N → ℂ)) w
      + cexp (-(Real.pi : ℂ) * I * w / 2) * ZMod.LFunction (𝓕 fun x => (χ : ZMod N → ℂ) (-x)) w‖
      ≤ 2 * E * N * L := by
    calc _ ≤ ‖cexp ((Real.pi : ℂ) * I * w / 2) * ZMod.LFunction (𝓕 (χ : ZMod N → ℂ)) w‖
          + ‖cexp (-(Real.pi : ℂ) * I * w / 2)
              * ZMod.LFunction (𝓕 fun x => (χ : ZMod N → ℂ) (-x)) w‖ := norm_add_le _ _
      _ = ‖cexp ((Real.pi : ℂ) * I * w / 2)‖ * ‖ZMod.LFunction (𝓕 (χ : ZMod N → ℂ)) w‖
          + ‖cexp (-(Real.pi : ℂ) * I * w / 2)‖
              * ‖ZMod.LFunction (𝓕 fun x => (χ : ZMod N → ℂ) (-x)) w‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ E * (N * L) + E * (N * L) := by gcongr
      _ = 2 * E * N * L := by ring
  have hEn : 0 ≤ E := (Real.exp_pos _).le
  rw [norm_mul, norm_mul, norm_mul]
  calc ‖(N : ℂ) ^ (w - 1)‖ * ‖(2 * (Real.pi : ℂ)) ^ (-w)‖ * ‖Complex.Gamma w‖ * ‖_‖
      ≤ (N : ℝ) ^ 4 * 1 * ‖Complex.Gamma w‖ * (2 * E * N * L) := by gcongr
    _ = 2 * (N : ℝ) ^ 5 * L * (‖Complex.Gamma w‖ * E) := by ring
    _ ≤ 2 * (N : ℝ) ^ 5 * L * (3 * ‖w + 1‖ ^ 5) := by gcongr
    _ = 6 * (N : ℝ) ^ 5 * ‖w + 1‖ ^ 5 * L := by ring

end PI.EF

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.LGrowthFE

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.LGrowthDefs
section

noncomputable section

namespace PI.EF

def ZetaGrowth (C : ℝ) : Prop :=
  ∀ s : ℂ, -4 ≤ s.re → s.re ≤ 8 → ‖(s - 1) * riemannZeta s‖ ≤ C * (|s.im| + 2) ^ 7

end PI.EF

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.LGrowthDefs

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.LGrowthMain
section

noncomputable section

namespace PI.EF

open Complex DirichletCharacter

variable {N : ℕ} [NeZero N]

theorem L_right (hB : PI.LBoundRight) {χ : DirichletCharacter ℂ N} (hχ1 : χ ≠ 1) {w : ℂ}
    (h1 : 1 / 2 ≤ w.re) (h2 : w.re ≤ 8) :
    ‖LFunction χ w‖ ≤ 37 * ((N : ℝ) * (|w.im| + 2)) := by
  have hre : 0 < w.re := by linarith
  have hb := hB N χ hχ1 w hre
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have ht := abs_nonneg w.im
  have hw : ‖w‖ ≤ 8 + |w.im| := by
    refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
    rw [abs_of_pos hre]
    linarith
  have hq : ‖w‖ / w.re ≤ 2 * (8 + |w.im|) := by
    rw [div_le_iff₀ hre]
    nlinarith [norm_nonneg w]
  calc ‖LFunction χ w‖ ≤ 1 + 2 * ((N : ℝ) + 1) * (1 + ‖w‖ / w.re) := hb
    _ ≤ 1 + 2 * ((N : ℝ) + 1) * (1 + 2 * (8 + |w.im|)) := by gcongr
    _ ≤ 37 * ((N : ℝ) * (|w.im| + 2)) := by nlinarith

theorem L_nontriv_growth (hB : PI.LBoundRight) {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) {s : ℂ} (h1 : -4 ≤ s.re) (h2 : s.re ≤ 8) :
    ‖LFunction χ s‖ ≤ 53946 * ((N : ℝ) * (|s.im| + 2)) ^ 7 := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have ht := abs_nonneg s.im
  have hX : (1 : ℝ) ≤ (N : ℝ) * (|s.im| + 2) := one_le_mul_of_one_le_of_one_le hN (by linarith)
  by_cases hr : 1 / 2 ≤ s.re
  · calc ‖LFunction χ s‖ ≤ 37 * ((N : ℝ) * (|s.im| + 2)) := L_right hB hχ1 hr h2
      _ ≤ 53946 * ((N : ℝ) * (|s.im| + 2)) ^ 7 := by
        have : (N : ℝ) * (|s.im| + 2) ≤ ((N : ℝ) * (|s.im| + 2)) ^ 7 := le_self_pow₀ hX (by norm_num)
        nlinarith
  · push_neg at hr
    have h0 : χ 0 = 0 := by
      by_cases hN1 : N = 1
      · subst hN1
        exfalso
        apply hχ1
        exact MulChar.ext fun a => by rw [Subsingleton.elim a 1]; simp
      · haveI : Nontrivial (ZMod N) := ZMod.nontrivial_iff.2 hN1
        exact χ.map_nonunit not_isUnit_zero
    have hw1 : 1 / 2 ≤ (1 - s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
    have hw2 : (1 - s).re ≤ 5 := by simp only [Complex.sub_re, Complex.one_re]; linarith
    have hL1 := norm_L_one_sub_le hχ hw1 hw2 (Or.inl h0)
    rw [sub_sub_cancel] at hL1
    have hinv : χ⁻¹ ≠ 1 := inv_ne_one.2 hχ1
    have hL2 := L_right hB hinv hw1 (by simp only [Complex.sub_re, Complex.one_re]; linarith)
    have hwim : |(1 - s).im| = |s.im| := by simp
    rw [hwim] at hL2
    have hw1_le : ‖1 - s + 1‖ ≤ 6 + |s.im| := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have e : |(1 - s + 1).im| = |s.im| := by simp
      have e2 : (1 - s + 1).re = (1 - s).re + 1 := by simp
      rw [e, e2, abs_of_pos (by linarith)]
      linarith
    calc ‖LFunction χ s‖ ≤ 6 * (N : ℝ) ^ 5 * ‖1 - s + 1‖ ^ 5 * ‖LFunction χ⁻¹ (1 - s)‖ := hL1
      _ ≤ 6 * (N : ℝ) ^ 5 * (6 + |s.im|) ^ 5 * (37 * ((N : ℝ) * (|s.im| + 2))) := by gcongr
      _ ≤ 6 * (N : ℝ) ^ 5 * (3 * (|s.im| + 2)) ^ 5 * (37 * ((N : ℝ) * (|s.im| + 2))) := by
          gcongr
          linarith
      _ = 53946 * ((N : ℝ) * (|s.im| + 2)) ^ 6 := by ring
      _ ≤ 53946 * ((N : ℝ) * (|s.im| + 2)) ^ 7 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by norm_num)) (by norm_num)

theorem lGrowth_of (hB : PI.LBoundRight) {C : ℝ} (hZ : ZetaGrowth C) :
    LGrowth 7 (max C 53946) := by
  intro N _ χ hχ s h1 h2
  have e7 : ∀ x : ℝ, x ^ (7 : ℝ) = x ^ (7 : ℕ) := fun x => by
    rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e7]
  by_cases hc : χ = 1
  · subst hc
    have hN : N = 1 := by
      have h0 := hχ
      rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at h0
      exact h0.symm
    subst hN
    simp only [del1, ↓reduceIte, one_mul]
    rw [show (1 : ℂ) + (s - 2) = s - 1 by ring, DirichletCharacter.LFunction_modOne_eq]
    refine le_trans (hZ s h1 h2) ?_
    simp only [Nat.cast_one, one_mul]
    gcongr
    exact le_max_left _ _
  · simp only [del1, hc, ↓reduceIte, zero_mul, add_zero, one_mul]
    calc ‖LFunction χ s‖ ≤ 53946 * ((N : ℝ) * (|s.im| + 2)) ^ 7 := L_nontriv_growth hB hχ hc h1 h2
      _ ≤ max C 53946 * ((N : ℝ) * (|s.im| + 2)) ^ 7 := by
          gcongr
          exact le_max_right _ _

end PI.EF

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.LGrowthMain

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.LGrowthZeta
section

noncomputable section

namespace PI.EF

open Complex DirichletCharacter

theorem zeta_one_sub_le {w : ℂ} (h1 : 1 / 2 ≤ w.re) (h2 : w.re ≤ 5) (h : w ≠ 1) :
    ‖riemannZeta (1 - w)‖ ≤ 6 * ‖w + 1‖ ^ 5 * ‖riemannZeta w‖ := by
  have hp : (1 : DirichletCharacter ℂ 1).IsPrimitive := DirichletCharacter.isPrimitive_one_level_one
  have h0 := norm_L_one_sub_le (N := 1) hp h1 h2 (Or.inr h)
  simpa [DirichletCharacter.LFunction_modOne_eq] using h0

theorem zeta_right (hZ : PI.ZetaBoundRight) {s : ℂ} (h1 : 1 / 2 ≤ s.re) (h2 : s.re ≤ 8) :
    ‖(s - 1) * riemannZeta s‖ ≤ 51 * (|s.im| + 2) ^ 2 := by
  by_cases hs : s = 1
  · subst hs
    simp only [sub_self, zero_mul, norm_zero]
    positivity
  have hre : 0 < s.re := by linarith
  have hb := hZ s hre hs
  have hn1 : 0 < ‖s - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hs)
  have ht := abs_nonneg s.im
  have hs_le : ‖s‖ ≤ 8 + |s.im| := by
    refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
    rw [abs_of_pos hre]
    linarith
  have hs1_le : ‖s - 1‖ ≤ 7 + |s.im| := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    have : |s.re - 1| ≤ 7 := by rw [abs_le]; constructor <;> linarith
    linarith
  have hinv : 1 / s.re ≤ 2 := by rw [div_le_iff₀ hre]; linarith
  rw [norm_mul]
  calc ‖s - 1‖ * ‖riemannZeta s‖ ≤ ‖s - 1‖ * (1 + 1 / ‖s - 1‖ + ‖s‖ * (1 + 1 / s.re)) :=
        mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = ‖s - 1‖ + 1 + ‖s - 1‖ * ‖s‖ * (1 + 1 / s.re) := by
        rw [mul_add, mul_add, mul_one_div_cancel hn1.ne']
        ring
    _ ≤ (7 + |s.im|) + 1 + (7 + |s.im|) * (8 + |s.im|) * (1 + 2) := by gcongr
    _ ≤ 51 * (|s.im| + 2) ^ 2 := by nlinarith

theorem zeta_left (hZ : PI.ZetaBoundRight) {s : ℂ} (h1 : -4 ≤ s.re) (h2 : s.re < 1 / 2)
    (h3 : 1 / 2 ≤ ‖s‖) : ‖(s - 1) * riemannZeta s‖ ≤ 48114 * (|s.im| + 2) ^ 7 := by
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h3
    norm_num at h3
  have hw1 : 1 / 2 ≤ (1 - s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have hw2 : (1 - s).re ≤ 5 := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have hw : (1 - s) ≠ 1 := by
    intro h0
    apply hs0
    linear_combination -h0
  have hz1 := zeta_one_sub_le hw1 hw2 hw
  rw [sub_sub_cancel] at hz1
  have hwre : 0 < (1 - s).re := by linarith
  have hz2 := hZ (1 - s) hwre hw
  have ht := abs_nonneg s.im
  have hwim : |(1 - s).im| = |s.im| := by simp
  have hn : ‖1 - s - 1‖ = ‖s‖ := by rw [show 1 - s - 1 = -s by ring, norm_neg]
  have hinv1 : 1 / ‖1 - s - 1‖ ≤ 2 := by
    rw [hn, div_le_iff₀ (by linarith)]
    linarith
  have hinv2 : 1 / (1 - s).re ≤ 2 := by rw [div_le_iff₀ hwre]; linarith
  have hw_le : ‖1 - s‖ ≤ 5 + |s.im| := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [hwim, abs_of_pos hwre]
    linarith
  have hw1_le : ‖1 - s + 1‖ ≤ 6 + |s.im| := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have e : |(1 - s + 1).im| = |s.im| := by simp
    have e2 : (1 - s + 1).re = (1 - s).re + 1 := by simp
    rw [e, e2, abs_of_pos (by linarith)]
    linarith
  have hzw : ‖riemannZeta (1 - s)‖ ≤ 18 + 3 * |s.im| := by
    calc ‖riemannZeta (1 - s)‖ ≤ 1 + 1 / ‖1 - s - 1‖ + ‖1 - s‖ * (1 + 1 / (1 - s).re) := hz2
      _ ≤ 1 + 2 + (5 + |s.im|) * (1 + 2) := by gcongr
      _ = 18 + 3 * |s.im| := by ring
  have hsn : ‖s - 1‖ = ‖1 - s‖ := norm_sub_rev _ _
  rw [norm_mul, hsn]
  calc ‖1 - s‖ * ‖riemannZeta s‖ ≤ ‖1 - s‖ * (6 * ‖1 - s + 1‖ ^ 5 * ‖riemannZeta (1 - s)‖) := by gcongr
    _ ≤ (5 + |s.im|) * (6 * (6 + |s.im|) ^ 5 * (18 + 3 * |s.im|)) := by gcongr
    _ ≤ (3 * (|s.im| + 2)) * (6 * (3 * (|s.im| + 2)) ^ 5 * (9 * (|s.im| + 2))) := by
        gcongr <;> linarith
    _ = 39366 * (|s.im| + 2) ^ 7 := by ring
    _ ≤ 48114 * (|s.im| + 2) ^ 7 := by gcongr; norm_num

theorem zetaGrowth_of (hZ : PI.ZetaBoundRight) : ZetaGrowth 300000 := by
  intro s hs1 hs2
  have ht := abs_nonneg s.im
  have h2 : (2 : ℝ) ≤ |s.im| + 2 := by linarith
  by_cases hr : 1 / 2 ≤ s.re
  · have hp7 : (|s.im| + 2) ^ 2 ≤ (|s.im| + 2) ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc ‖(s - 1) * riemannZeta s‖ ≤ 51 * (|s.im| + 2) ^ 2 := zeta_right hZ hr hs2
      _ ≤ 300000 * (|s.im| + 2) ^ 7 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ |s.im| + 2) 2]
  · push_neg at hr
    by_cases hn : 1 / 2 ≤ ‖s‖
    · calc ‖(s - 1) * riemannZeta s‖ ≤ 48114 * (|s.im| + 2) ^ 7 := zeta_left hZ hs1 hr hn
        _ ≤ 300000 * (|s.im| + 2) ^ 7 := by gcongr; norm_num
    · push_neg at hn
      have hK : ∀ z ∈ frontier (Metric.ball (0 : ℂ) (1 / 2)),
          ‖(z - 1) * riemannZeta z‖ ≤ 48114 * (5 / 2 : ℝ) ^ 7 := by
        intro z hz
        rw [frontier_ball (0 : ℂ) (by norm_num : (1 / 2 : ℝ) ≠ 0), mem_sphere_zero_iff_norm] at hz
        have hre : |z.re| ≤ 1 / 2 := (Complex.abs_re_le_norm z).trans hz.le
        have him : |z.im| ≤ 1 / 2 := (Complex.abs_im_le_norm z).trans hz.le
        have hzi := abs_nonneg z.im
        rcases lt_or_ge z.re (1 / 2) with hlt | hge
        · calc ‖(z - 1) * riemannZeta z‖ ≤ 48114 * (|z.im| + 2) ^ 7 :=
                zeta_left hZ (by linarith [(abs_le.1 hre).1]) hlt (by rw [hz])
            _ ≤ 48114 * (5 / 2 : ℝ) ^ 7 := by gcongr; linarith
        · calc ‖(z - 1) * riemannZeta z‖ ≤ 51 * (|z.im| + 2) ^ 2 :=
                zeta_right hZ hge (by linarith [(abs_le.1 hre).2])
            _ ≤ 51 * (5 / 2 : ℝ) ^ 2 := by gcongr; linarith
            _ ≤ 48114 * (5 / 2 : ℝ) ^ 7 := by norm_num
      have hd : DiffContOnCl ℂ (fun z => (z - 1) * riemannZeta z) (Metric.ball (0 : ℂ) (1 / 2)) := by
        apply DifferentiableOn.diffContOnCl
        rw [closure_ball (0 : ℂ) (by norm_num : (1 / 2 : ℝ) ≠ 0)]
        intro z hz
        have hz1 : z ≠ 1 := by
          intro h
          rw [h, Metric.mem_closedBall, dist_zero_right, norm_one] at hz
          norm_num at hz
        exact ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hz1)).differentiableWithinAt
      have hmem : s ∈ closure (Metric.ball (0 : ℂ) (1 / 2)) := subset_closure (mem_ball_zero_iff.2 hn)
      have hb := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd hK hmem
      calc ‖(s - 1) * riemannZeta s‖ ≤ 48114 * (5 / 2 : ℝ) ^ 7 := hb
        _ ≤ 300000 * 2 ^ 7 := by norm_num
        _ ≤ 300000 * (|s.im| + 2) ^ 7 := by gcongr

end PI.EF

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.LGrowthZeta

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.LGrowthFinal
section

namespace PI.EF

theorem lGrowth_of_right (hB : PI.LBoundRight) (hZ : PI.ZetaBoundRight) : LGrowth 7 300000 := by
  have h := lGrowth_of hB (zetaGrowth_of hZ)
  have hm : max (300000 : ℝ) 53946 = 300000 := by norm_num
  rwa [hm] at h

end PI.EF

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.LGrowthFinal

-- BEGIN SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.LocalLemmaOfHelpers
section

noncomputable section

namespace PI.EF

theorem localLemma_of_helpers (hZW : PI.ZerosWindow) (hDF : PI.DiscFactor) (hDL : PI.DiscLog)
    (hLB : PI.LBoundRight) (hZB : PI.ZetaBoundRight) (hLI : PI.LInvRight) :
    ∃ C, 0 < C ∧ LocalLemma C :=
  localLemma_of hLI (localAbstract_of hDF hDL)
    ⟨7, max 300000 53946, by norm_num, lt_max_of_lt_left (by norm_num),
      lGrowth_of hLB (zetaGrowth_of hZB)⟩ zeroLocus hZW

theorem explicitFormula_main (hZW : PI.ZerosWindow) (hDF : PI.DiscFactor) (hDL : PI.DiscLog)
    (hLB : PI.LBoundRight) (hZB : PI.ZetaBoundRight) (hLI : PI.LInvRight) : PI.ExplicitFormula :=
  explicitFormula_of_local hZW (localLemma_of_helpers hZW hDF hDL hLB hZB hLI) perron_gluing_sides

end PI.EF

end
-- END SOURCE Formalism.PeriodIntegrals.UnitaryGroupMassFormula.ExplicitFormula.LocalLemmaOfHelpers

-- BEGIN SOURCE Formalism.PeriodIntegrals.OrbitalBoundsConclusion.ExplicitFormula
section

theorem explicitFormula_of : PI.ZerosWindow → PI.DiscFactor → PI.DiscLog → PI.LBoundRight →
    PI.ZetaBoundRight → PI.LInvRight → PI.ExplicitFormula :=
  PI.EF.explicitFormula_main

end
-- END SOURCE Formalism.PeriodIntegrals.OrbitalBoundsConclusion.ExplicitFormula

-- BEGIN SOURCE Formalism.PeriodIntegrals.ExplicitFormulaCounts.ExplicitFormula
section

theorem zerosWindow_closed : PI.ZerosWindow :=
  zerosWindow_of chk_lBoundRight chk_zetaBoundRight chk_lInvRight

theorem explicitFormula_closed : PI.ExplicitFormula :=
  explicitFormula_of zerosWindow_closed chk_discFactor chk_discLog chk_lBoundRight chk_zetaBoundRight
    chk_lInvRight

end
-- END SOURCE Formalism.PeriodIntegrals.ExplicitFormulaCounts.ExplicitFormula

#print axioms explicitFormula_closed
#print axioms zerosWindow_closed

/-! The pinned primitive explicit formula is now connected to the actual
Goldbach smoothing definitions. The low-zero reciprocal term remains explicit.
-/
namespace PEqualNP.Outside.GoldbachSmoothing

theorem psiRaw_eq_PI_psi0 {q : ℕ} (χ : DirichletCharacter ℂ q) (u : ℝ) :
    PI.psi0 χ u =
      psiRaw (twistedCoefficient χ) u - PEqualNP.Outside.Goldbach.principalFlag χ * (u : ℂ) := by
  classical
  by_cases hχ : χ = 1 <;>
    simp [PI.psi0, psiRaw, twistedCoefficient,
      PEqualNP.Outside.Goldbach.principalFlag, hχ, mul_comm]

end PEqualNP.Outside.GoldbachSmoothing

namespace PI

theorem explicitFormula_closed : ExplicitFormula := _root_.explicitFormula_closed

end PI

namespace PEqualNP.Outside

theorem goldbachExplicitFormula_primitive {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {u T : ℝ} (hT : 2 ≤ T) (hTu : T ≤ u) :
    ∃ C : ℝ, 0 < C ∧
      (PI.ZerosBelow χ T).Finite ∧
      ‖GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) u -
          Goldbach.principalFlag χ * (u : ℂ) + PI.EF.zsum χ T u‖ ≤
        C * (u * Real.log ((q : ℝ) * u * T) ^ 2 / T +
          Real.log ((q : ℝ) * u) + PI.EF.S1 χ) := by
  obtain ⟨C, hC, hEF⟩ := PI.explicitFormula_closed
  have h := hEF q χ hχ u T hT hTu
  have hpsi :
      GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) u -
        Goldbach.principalFlag χ * (u : ℂ) = PI.psi0 χ u :=
    (GoldbachSmoothing.psiRaw_eq_PI_psi0 χ u).symm
  refine ⟨C, hC, h.1, ?_⟩
  rw [hpsi]
  simpa [PI.EF.zsum, PI.EF.mult, PI.EF.S1] using h.2

end PEqualNP.Outside

#print axioms PEqualNP.Outside.GoldbachSmoothing.psiRaw_eq_PI_psi0
#print axioms PEqualNP.Outside.goldbachExplicitFormula_primitive

/-! A uniform version of the migrated primitive formula on short intervals.
This is the endpoint input needed before Gallagher's window inequality can be
applied. -/
namespace PEqualNP.Outside

private theorem ef_main_error_mono {q : ℕ} [NeZero q] {T u v : ℝ}
    (hT : 2 ≤ T) (hTu : T ≤ u) (huv : u ≤ v) :
    u * Real.log ((q : ℝ) * u * T) ^ 2 / T + Real.log ((q : ℝ) * u) ≤
      v * Real.log ((q : ℝ) * v * T) ^ 2 / T + Real.log ((q : ℝ) * v) := by
  have hq : 1 ≤ (q : ℝ) := by
    have hq0 : q ≠ 0 := NeZero.ne q
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hq0)
  have hT0 : 0 < T := by linarith
  have hu0 : 0 < u := lt_of_lt_of_le hT0 hTu
  have hv0 : 0 < v := lt_of_lt_of_le hu0 huv
  have hu1 : 1 ≤ u := by linarith
  have hA1 : 1 ≤ (q : ℝ) * u := by
    calc
      1 ≤ u := hu1
      _ ≤ (q : ℝ) * u := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hq hu0.le
  have hB1 : 1 ≤ (q : ℝ) * u * T := by
    calc
      1 ≤ (q : ℝ) * u := hA1
      _ ≤ (q : ℝ) * u * T := by
        have hT1 : 1 ≤ T := by linarith
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hT1 (by positivity : 0 ≤ (q : ℝ) * u)
  have hAmono : (q : ℝ) * u ≤ (q : ℝ) * v :=
    mul_le_mul_of_nonneg_left huv (by positivity)
  have hBmono : (q : ℝ) * u * T ≤ (q : ℝ) * v * T := by
    exact mul_le_mul_of_nonneg_right hAmono hT0.le
  have hlogA0 : 0 ≤ Real.log ((q : ℝ) * u) :=
    (Real.log_nonneg_iff (by positivity)).2 hA1
  have hlogB0 : 0 ≤ Real.log ((q : ℝ) * u * T) :=
    (Real.log_nonneg_iff (by positivity)).2 hB1
  have hlogA : Real.log ((q : ℝ) * u) ≤ Real.log ((q : ℝ) * v) :=
    Real.log_le_log (by positivity) hAmono
  have hlogB : Real.log ((q : ℝ) * u * T) ≤ Real.log ((q : ℝ) * v * T) :=
    Real.log_le_log (by positivity) hBmono
  have hlogB' : Real.log ((q : ℝ) * v * T) ≥ 0 := by linarith
  have hsq : Real.log ((q : ℝ) * u * T) ^ 2 ≤
      Real.log ((q : ℝ) * v * T) ^ 2 :=
    (sq_le_sq₀ hlogB0 hlogB').2 hlogB
  have hprod : u * Real.log ((q : ℝ) * u * T) ^ 2 ≤
      v * Real.log ((q : ℝ) * v * T) ^ 2 := by
    calc
      u * Real.log ((q : ℝ) * u * T) ^ 2 ≤
          v * Real.log ((q : ℝ) * u * T) ^ 2 :=
        mul_le_mul_of_nonneg_right huv (sq_nonneg _)
      _ ≤ v * Real.log ((q : ℝ) * v * T) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hv0.le
  have hdiv : u * Real.log ((q : ℝ) * u * T) ^ 2 / T ≤
      v * Real.log ((q : ℝ) * v * T) ^ 2 / T :=
    div_le_div_of_nonneg_right hprod hT0.le
  linarith

private noncomputable def efEndpointBudget {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q)
    (T u : ℝ) : ℝ :=
  u * Real.log ((q : ℝ) * u * T) ^ 2 / T + Real.log ((q : ℝ) * u) + PI.EF.S1 χ

private noncomputable def efEndpointModel {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q)
    (T u : ℝ) : ℂ :=
  Goldbach.principalFlag χ * (u : ℂ) - PI.EF.zsum χ T u

theorem goldbachExplicitFormula_uniform_endpoint_error {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {a b Y T : ℝ} (hT : 2 ≤ T) (hTa : T ≤ a) (hY : 0 < Y) (hab : a ≤ b) :
    ∃ E : ℝ, 0 ≤ E ∧
      ∀ t ∈ Set.Icc a b,
        ‖GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) t -
            efEndpointModel χ T t‖ ≤ E ∧
        ‖GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) (t + Y) -
            efEndpointModel χ T (t + Y)‖ ≤ E := by
  obtain ⟨C, hC, hEF⟩ := PI.explicitFormula_closed
  have hFormula (u : ℝ) (hu : T ≤ u) :
      ‖GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) u -
          Goldbach.principalFlag χ * (u : ℂ) + PI.EF.zsum χ T u‖ ≤
        C * efEndpointBudget χ T u := by
    have h := hEF q χ hχ u T hT hu
    have hpsi : PI.psi0 χ u =
        GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) u -
          Goldbach.principalFlag χ * (u : ℂ) :=
      GoldbachSmoothing.psiRaw_eq_PI_psi0 χ u
    rw [← hpsi]
    simpa [efEndpointBudget, PI.EF.zsum, PI.EF.mult, PI.EF.S1] using h.2
  let Z : ℝ := b + Y
  let E : ℝ := C * efEndpointBudget χ T Z
  have hTZ : T ≤ Z := by dsimp [Z]; linarith
  have hbudgetT : 0 ≤ efEndpointBudget χ T T := by
    have hb := hFormula T le_rfl
    have hn : 0 ≤ ‖GoldbachSmoothing.psiRaw
        (GoldbachSmoothing.twistedCoefficient χ) T -
          Goldbach.principalFlag χ * (T : ℂ) + PI.EF.zsum χ T T‖ := norm_nonneg _
    have hb' : 0 ≤ C * efEndpointBudget χ T T := le_trans hn hb
    exact (mul_nonneg_iff_of_pos_left hC).mp hb'
  have hbudgetZ : efEndpointBudget χ T Z ≥ efEndpointBudget χ T T := by
    dsimp [efEndpointBudget]
    linarith [ef_main_error_mono (q := q) hT le_rfl hTZ]
  have hE0 : 0 ≤ E := by
    dsimp [E]
    exact mul_nonneg hC.le (le_trans hbudgetT hbudgetZ)
  refine ⟨E, hE0, ?_⟩
  intro t ht
  have hta : T ≤ t := hTa.trans ht.1
  have htz : t ≤ Z := by dsimp [Z]; linarith [ht.2, hY]
  have htaY : T ≤ t + Y := by linarith
  have htzY : t + Y ≤ Z := by dsimp [Z]; linarith [ht.2]
  have hpoint (u : ℝ) (hu : T ≤ u) (huZ : u ≤ Z) :
      ‖GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) u -
          efEndpointModel χ T u‖ ≤ E := by
    have h := hFormula u hu
    have hEq : GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) u -
        efEndpointModel χ T u =
          GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) u -
            Goldbach.principalFlag χ * (u : ℂ) + PI.EF.zsum χ T u := by
      simp [efEndpointModel]
      ring
    rw [hEq]
    calc
      _ ≤ C * efEndpointBudget χ T u := h
      _ ≤ E := by
        dsimp [E]
        exact mul_le_mul_of_nonneg_left (by
          dsimp [efEndpointBudget]
          linarith [ef_main_error_mono (q := q) hT hu huZ]) hC.le
  constructor
  · exact hpoint t hta htz
  · exact hpoint (t + Y) htaY htzY

theorem goldbachExplicitFormula_gallagher_energy {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {a b Y T : ℝ} (hT : 2 ≤ T) (hTa : T ≤ a) (hY : 0 < Y) (hab : a ≤ b)
    (hInt : IntervalIntegrable
      (fun t => ‖(GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) (t + Y) -
          GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) t) -
        (efEndpointModel χ T (t + Y) - efEndpointModel χ T t)‖ ^ 2)
      MeasureTheory.volume a b) :
    ∃ E : ℝ, 0 ≤ E ∧
      (∫ t in a..b,
        ‖(GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) (t + Y) -
            GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) t) -
          (efEndpointModel χ T (t + Y) - efEndpointModel χ T t)‖ ^ 2) / Y ^ 2 ≤
        (b - a) * (2 * E) ^ 2 / Y ^ 2 := by
  obtain ⟨E, hE, hEndpoint⟩ :=
    goldbachExplicitFormula_uniform_endpoint_error χ hχ hT hTa hY hab
  refine ⟨E, hE, ?_⟩
  exact Goldbach.gallagher_normalized_window_error_le hab hY hE hInt hEndpoint

/-- The same explicit formula gives a single uniform error bound at every
endpoint in a fixed interval. This form is convenient for the partial sums
appearing as coefficients of finite Gallagher window polynomials. -/
theorem goldbachExplicitFormula_uniform_point_error {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {a b T : ℝ} (hT : 2 ≤ T) (hTa : T ≤ a) (hab : a ≤ b) :
    ∃ E : ℝ, 0 ≤ E ∧
      ∀ u ∈ Set.Icc a b,
        ‖GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) u -
            efEndpointModel χ T u‖ ≤ E := by
  obtain ⟨E, hE, hEndpoint⟩ :=
    goldbachExplicitFormula_uniform_endpoint_error χ hχ hT hTa
      (Y := 1) (by norm_num) hab
  refine ⟨E, hE, ?_⟩
  intro u hu
  exact (hEndpoint u hu).1

/-! A shared contour removes the low-zero reciprocal term from a *difference*
of explicit formulas.  This is the useful endpoint form for short windows:
the constant `H 0 - Σ m(ρ)/ρ` is identical at both endpoints and cancels. -/
set_option maxHeartbeats 10000000 in
theorem goldbachExplicitFormula_difference_of_shared_contour
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {κ CP CS T T' u v : ℝ} {H : ℂ → ℂ}
    (hκ : 0 < κ) (hCP : 0 ≤ CP) (hCS : 0 ≤ CS)
    (hPerron : PI.EF.PerronL CP) (hSides : PI.EF.SidesBound κ CS)
    (hContour : PI.EF.ContourIdentity)
    (hNO : PI.EF.NoOrdinate χ T')
    (hT : 2 ≤ T) (hTT' : T ≤ T') (hT'T : T' ≤ T + 1)
    (hu : T ≤ u) (hv : T ≤ v)
    (hGood : PI.EF.GoodHeight χ κ T')
    (hRegU : PI.EF.IsRegPart χ (PI.EF.cLine u) T' H)
    (hRegV : PI.EF.IsRegPart χ (PI.EF.cLine v) T' H) :
    ‖(GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) u -
        Goldbach.principalFlag χ * (u : ℂ) + PI.EF.zsum χ T' u) -
      (GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) v -
        Goldbach.principalFlag χ * (v : ℂ) + PI.EF.zsum χ T' v) +
      PI.EF.eps0 χ * ((Real.log u - Real.log v : ℝ) : ℂ)‖ ≤
      (CP + CS) * (PI.EF.Err q u T + PI.EF.Err q v T) := by
  classical
  let c : ℂ := 2 * Real.pi * Complex.I
  let Z : ℂ := ∑ᶠ ρ ∈ PI.ZerosBelow χ T',
      (PI.EF.mult χ ρ : ℂ) / ρ
  let R (x : ℝ) : ℂ :=
    PI.EF.rectInt
      (fun s => logDeriv (DirichletCharacter.LFunction χ) s *
        ((x : ℂ) ^ s / s)) (-1 / 2) (PI.EF.cLine x) (-T') T'
  let V (x : ℝ) : ℂ := PI.EF.vertInt χ x T'
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hcn : ‖c‖ = 2 * Real.pi := by
    dsimp [c]
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num
  have hpi : 1 ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
  have hq : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hRawEq (x : ℝ) :
      GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) x =
        PI.EF.psiRaw χ x := by
    simp [GoldbachSmoothing.psiRaw, GoldbachSmoothing.twistedCoefficient,
      PI.EF.psiRaw, mul_comm]
  have hErrNonneg (x : ℝ) (hx : T ≤ x) : 0 ≤ PI.EF.Err q x T := by
    unfold PI.EF.Err
    have hTpos : 0 < T := by linarith
    have hxpos : 0 < x := lt_of_lt_of_le hTpos hx
    have hlog1 : 0 ≤ Real.log ((q : ℝ) * x) :=
      Real.log_nonneg (by nlinarith [hq, hxpos])
    positivity
  have hContourAt (x : ℝ) (hx : T ≤ x)
      (hReg : PI.EF.IsRegPart χ (PI.EF.cLine x) T' H) :
      R x = 2 * Real.pi * Complex.I *
        (H 0 + PI.EF.zsum χ T' x - Z +
          PI.EF.eps0 χ * (Real.log x : ℂ) -
          PI.EF.del1 χ * (x - 1)) := by
    dsimp [R, Z]
    exact hContour q χ hχ x T' H (by linarith [hT]) (by linarith [hT, hTT'])
      hNO hReg
  have hIdentity (x : ℝ) (hx : T ≤ x)
      (hReg : PI.EF.IsRegPart χ (PI.EF.cLine x) T' H) :
      (GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) x -
          Goldbach.principalFlag χ * (x : ℂ) + PI.EF.zsum χ T' x) +
          PI.EF.eps0 χ * (Real.log x : ℂ) =
        (GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) x - V x) +
          (R x + c * V x) / c + (Z - H 0) - Goldbach.principalFlag χ := by
    have hcx := hContourAt x hx hReg
    have hdel : PI.EF.del1 χ = Goldbach.principalFlag χ := by
      classical
      simp [PI.EF.del1, Goldbach.principalFlag]
    dsimp [R, V, c, Z] at hcx ⊢
    rw [← hdel]
    rw [hcx]
    field_simp [hc]
    ring
  have hExact :
      ((GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) u -
          Goldbach.principalFlag χ * (u : ℂ) + PI.EF.zsum χ T' u) -
        (GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) v -
          Goldbach.principalFlag χ * (v : ℂ) + PI.EF.zsum χ T' v)) +
        PI.EF.eps0 χ * ((Real.log u - Real.log v : ℝ) : ℂ) =
      ((GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) u - V u) +
          (R u + c * V u) / c) -
        ((GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) v - V v) +
          (R v + c * V v) / c) := by
    have huId := hIdentity u hu hRegU
    have hvId := hIdentity v hv hRegV
    calc
      _ =
          (GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) u -
              Goldbach.principalFlag χ * (u : ℂ) + PI.EF.zsum χ T' u +
              PI.EF.eps0 χ * (Real.log u : ℂ)) -
            (GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) v -
              Goldbach.principalFlag χ * (v : ℂ) + PI.EF.zsum χ T' v +
              PI.EF.eps0 χ * (Real.log v : ℂ)) := by
          push_cast
          ring
      _ = _ := by rw [huId, hvId]; ring
  have hErrU : 0 ≤ PI.EF.Err q u T := hErrNonneg u hu
  have hErrV : 0 ≤ PI.EF.Err q v T := hErrNonneg v hv
  have hPerronU := hPerron q χ u T T' hT hu hTT' hT'T
  have hPerronV := hPerron q χ v T T' hT hv hTT' hT'T
  have hSidesU := hSides q χ hχ u T T' hT hu hTT' hT'T hGood
  have hSidesV := hSides q χ hχ v T T' hT hv hTT' hT'T hGood
  have hSideU : ‖(R u + c * V u) / c‖ ≤ CS * PI.EF.Err q u T := by
    rw [norm_div, hcn]
    have hnum : 0 ≤ CS * PI.EF.Err q u T := mul_nonneg hCS hErrU
    calc
      ‖R u + c * V u‖ / (2 * Real.pi) ≤
          CS * PI.EF.Err q u T / (2 * Real.pi) :=
        div_le_div_of_nonneg_right hSidesU (by positivity)
      _ ≤ CS * PI.EF.Err q u T := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg hnum (show 0 ≤ 2 * Real.pi - 1 by linarith)]
  have hSideV : ‖(R v + c * V v) / c‖ ≤ CS * PI.EF.Err q v T := by
    rw [norm_div, hcn]
    have hnum : 0 ≤ CS * PI.EF.Err q v T := mul_nonneg hCS hErrV
    calc
      ‖R v + c * V v‖ / (2 * Real.pi) ≤
          CS * PI.EF.Err q v T / (2 * Real.pi) :=
        div_le_div_of_nonneg_right hSidesV (by positivity)
      _ ≤ CS * PI.EF.Err q v T := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg hnum (show 0 ≤ 2 * Real.pi - 1 by linarith)]
  have hBoundU :
      ‖(GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) u - V u) +
          (R u + c * V u) / c‖ ≤ (CP + CS) * PI.EF.Err q u T := by
    have hPerronU' :
        ‖GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) u - V u‖ ≤
          CP * PI.EF.Err q u T := by
      calc
        _ = ‖PI.EF.psiRaw χ u - PI.EF.vertInt χ u T'‖ := by
          rw [hRawEq u]
        _ ≤ _ := hPerronU
    calc
      _ ≤ ‖GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) u - V u‖ +
          ‖(R u + c * V u) / c‖ := norm_add_le _ _
      _ ≤ CP * PI.EF.Err q u T + CS * PI.EF.Err q u T := add_le_add hPerronU' hSideU
      _ = (CP + CS) * PI.EF.Err q u T := by ring
  have hBoundV :
      ‖(GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) v - V v) +
          (R v + c * V v) / c‖ ≤ (CP + CS) * PI.EF.Err q v T := by
    have hPerronV' :
        ‖GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) v - V v‖ ≤
          CP * PI.EF.Err q v T := by
      calc
        _ = ‖PI.EF.psiRaw χ v - PI.EF.vertInt χ v T'‖ := by
          rw [hRawEq v]
        _ ≤ _ := hPerronV
    calc
      _ ≤ ‖GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) v - V v‖ +
          ‖(R v + c * V v) / c‖ := norm_add_le _ _
      _ ≤ CP * PI.EF.Err q v T + CS * PI.EF.Err q v T := add_le_add hPerronV' hSideV
      _ = (CP + CS) * PI.EF.Err q v T := by ring
  rw [hExact]
  calc
    _ ≤ ‖(GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) u - V u) +
          (R u + c * V u) / c‖ +
        ‖(GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) v - V v) +
          (R v + c * V v) / c‖ := norm_sub_le _ _
    _ ≤ (CP + CS) * PI.EF.Err q u T + (CP + CS) * PI.EF.Err q v T :=
      add_le_add hBoundU hBoundV
    _ = (CP + CS) * (PI.EF.Err q u T + PI.EF.Err q v T) := by ring

/-- Regularity on the contour for an earlier endpoint propagates to a later
endpoint: the right edge of the rectangle moves left as the endpoint grows. -/
theorem PI.EF.IsRegPart.of_later_endpoint
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {T' u v : ℝ} {H : ℂ → ℂ}
    (huv : u ≤ v) (hu : 2 ≤ u)
    (hRegU : PI.EF.IsRegPart χ (PI.EF.cLine u) T' H) :
    PI.EF.IsRegPart χ (PI.EF.cLine v) T' H := by
  have hlogU : 0 < Real.log u := Real.log_pos (by linarith)
  have hlogV : 0 < Real.log v := Real.log_pos (by linarith)
  have hlogUV : Real.log u ≤ Real.log v :=
    Real.log_le_log (by linarith) huv
  have hline : PI.EF.cLine v ≤ PI.EF.cLine u := by
    unfold PI.EF.cLine
    have hinv : 1 / Real.log v ≤ 1 / Real.log u :=
      (div_le_div_iff₀ hlogV hlogU).2 (by simpa using hlogUV)
    linarith
  have hrectSub :
      PI.EF.rect (-1 / 2) (PI.EF.cLine v) (-T') T' ⊆
        PI.EF.rect (-1 / 2) (PI.EF.cLine u) (-T') T' := by
    intro z hz
    rw [PI.EF.rect, Complex.mem_reProdIm] at hz ⊢
    exact ⟨⟨hz.1.1, le_trans hz.1.2 hline⟩, hz.2⟩
  rcases hRegU with ⟨hdiff, hformula⟩
  exact ⟨hdiff.mono hrectSub,
    fun s hs hzero hs1 => hformula s (hrectSub hs) hzero hs1⟩
/-- A good height stays away from every zero ordinate, so it supplies the
boundary condition required by the logarithmic derivative decomposition. -/
theorem PI.EF.noOrdinate_of_goodHeight
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {κ T' : ℝ}
    (hκ : 0 < κ) (hT' : 2 ≤ T')
    (hGood : PI.EF.GoodHeight χ κ T') : PI.EF.NoOrdinate χ T' := by
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  intro ρ hρ₀ hρ₁ hzero heq
  have hgap := hGood ρ hρ₀ hρ₁ hzero
  rw [heq, sub_self, abs_zero] at hgap
  have hlog : 0 < Real.log ((q : ℝ) * T') :=
    Real.log_pos (by nlinarith)
  have hpos : 0 < 1 / (κ * Real.log ((q : ℝ) * T')) := by positivity
  linarith

/-- Choose one safe height and one regular logarithmic derivative on the
largest contour. The same regular part then gives a short-window explicit
formula at every starting point in [a,b], with its logarithmic endpoint
correction retained. -/
theorem goldbachExplicitFormula_fixed_shared_window_error
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {κ CP CS T a b Y : ℝ}
    (hκ : 0 < κ) (hCP : 0 ≤ CP) (hCS : 0 ≤ CS)
    (hPerron : PI.EF.PerronL CP)
    (hSides : PI.EF.SidesBound κ CS)
    (hContour : PI.EF.ContourIdentity)
    (hGHE : PI.EF.GoodHeightExists κ)
    (hRegular : PI.EF.RegularPart)
    (hT : 2 ≤ T) (hTa : T ≤ a) (hY : 0 < Y) :
    ∃ T' H, T ≤ T' ∧ T' ≤ T + 1 ∧ PI.EF.GoodHeight χ κ T' ∧
      PI.EF.IsRegPart χ (PI.EF.cLine a) T' H ∧
      ∀ t ∈ Set.Icc a b,
        ‖(GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) t -
              efEndpointModel χ T' t) -
            (GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) (t + Y) -
              efEndpointModel χ T' (t + Y)) +
            PI.EF.eps0 χ *
              ((Real.log t - Real.log (t + Y) : ℝ) : ℂ)‖ ≤
          (CP + CS) *
            (PI.EF.Err q t T + PI.EF.Err q (t + Y) T) := by
  obtain ⟨T', hTT', hT'T, hGood⟩ := hGHE q χ hχ T hT
  have hT'₂ : 2 ≤ T' := hT.trans hTT'
  have hNo : PI.EF.NoOrdinate χ T' :=
    PI.EF.noOrdinate_of_goodHeight hκ hT'₂ hGood
  have hT'pos : 0 < T' := by linarith
  have ha₂ : 2 ≤ a := hT.trans hTa
  have hloga : 0 < Real.log a := Real.log_pos (by linarith)
  have hline : 1 < PI.EF.cLine a := by
    unfold PI.EF.cLine
    have hinv : 0 < 1 / Real.log a := one_div_pos.mpr hloga
    linarith
  obtain ⟨H, hRegA⟩ :=
    hRegular q χ hχ (PI.EF.cLine a) T' hline hT'pos hNo
  refine ⟨T', H, hTT', hT'T, hGood, hRegA, ?_⟩
  intro t ht
  have hAt : a ≤ t := ht.1
  have hAtY : a ≤ t + Y := by linarith
  have hTt : T ≤ t := hTa.trans hAt
  have hTtY : T ≤ t + Y := by linarith
  have hRegT : PI.EF.IsRegPart χ (PI.EF.cLine t) T' H :=
    PI.EF.IsRegPart.of_later_endpoint hAt ha₂ hRegA
  have hRegTY : PI.EF.IsRegPart χ (PI.EF.cLine (t + Y)) T' H :=
    PI.EF.IsRegPart.of_later_endpoint hAtY ha₂ hRegA
  have hDiff :=
    goldbachExplicitFormula_difference_of_shared_contour χ hχ
      hκ hCP hCS hPerron hSides hContour hNo hT hTT' hT'T hTt hTtY hGood
      hRegT hRegTY
  have hEq :
      (GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) t -
          efEndpointModel χ T' t) -
        (GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) (t + Y) -
          efEndpointModel χ T' (t + Y)) +
        PI.EF.eps0 χ * ((Real.log t - Real.log (t + Y) : ℝ) : ℂ) =
      (GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) t -
          Goldbach.principalFlag χ * (t : ℂ) + PI.EF.zsum χ T' t) -
        (GoldbachSmoothing.psiRaw (GoldbachSmoothing.twistedCoefficient χ) (t + Y) -
          Goldbach.principalFlag χ * ((t + Y : ℝ) : ℂ) +
            PI.EF.zsum χ T' (t + Y)) +
        PI.EF.eps0 χ * ((Real.log t - Real.log (t + Y) : ℝ) : ℂ) := by
    simp only [efEndpointModel]
    ring
  rw [hEq]
  exact hDiff
end PEqualNP.Outside
