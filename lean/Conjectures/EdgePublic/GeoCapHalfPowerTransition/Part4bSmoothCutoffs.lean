import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4aEqualAreaAndDiv

open scoped InnerProductSpace Topology ContDiff BigOperators NNReal ENNReal
open MeasureTheory Set Filter

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs

abbrev Amb (d : ℕ) := Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea.Amb d
abbrev Ed (d : ℕ) := Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea.Ed d
noncomputable abbrev S (d : ℕ) := Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea.S d

/-! ## Section 1: Smooth Cutoffs and Global Derivative Bounds -/

noncomputable def smoothStep (t : ℝ) : ℝ :=
  Real.smoothTransition ((4 - t) / 3)

noncomputable def stressChi (r : ℝ) : ℝ :=
  smoothStep (r ^ 2)

noncomputable def shellBump (r : ℝ) : ℝ :=
  stressChi r - stressChi (2 * r)

noncomputable def smoothStepNeg (t : ℝ) : ℝ :=
  Real.smoothTransition (-t)

noncomputable def smoothPad (s : ℝ) : ℝ :=
  s + Real.smoothTransition (2 - 2 * s)

lemma smoothStep_contDiff : ContDiff ℝ ∞ smoothStep :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp ((contDiff_const.sub contDiff_id).div_const 3)

lemma smoothStep_one_of_le_one {t : ℝ} (ht : t ≤ 1) : smoothStep t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma smoothStep_zero_of_four_le {t : ℝ} (ht : 4 ≤ t) : smoothStep t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma smoothStep_nonneg (t : ℝ) : 0 ≤ smoothStep t :=
  Real.smoothTransition.nonneg _

lemma smoothStep_le_one (t : ℝ) : smoothStep t ≤ 1 :=
  Real.smoothTransition.le_one _

lemma stressChi_contDiff : ContDiff ℝ ∞ stressChi :=
  smoothStep_contDiff.comp (contDiff_id.pow 2)

lemma stressChi_one_of_abs_le_one {r : ℝ} (hr : |r| ≤ 1) : stressChi r = 1 :=
  smoothStep_one_of_le_one (by nlinarith [sq_abs r, abs_nonneg r])

lemma stressChi_one_of_Icc {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : stressChi r = 1 :=
  stressChi_one_of_abs_le_one (by rw [abs_of_nonneg hr0]; exact hr1)

lemma stressChi_zero_of_two_le_abs {r : ℝ} (hr : 2 ≤ |r|) : stressChi r = 0 :=
  smoothStep_zero_of_four_le (by nlinarith [sq_abs r])

lemma stressChi_zero_of_two_le {r : ℝ} (hr : 2 ≤ r) : stressChi r = 0 :=
  stressChi_zero_of_two_le_abs (le_trans hr (le_abs_self r))

lemma stressChi_nonneg (r : ℝ) : 0 ≤ stressChi r :=
  smoothStep_nonneg _

lemma stressChi_le_one (r : ℝ) : stressChi r ≤ 1 :=
  smoothStep_le_one _

lemma shellBump_contDiff : ContDiff ℝ ∞ shellBump :=
  stressChi_contDiff.sub (stressChi_contDiff.comp (contDiff_const.mul contDiff_id))

lemma shellBump_zero_of_abs_le_half {r : ℝ} (hr : |r| ≤ 1 / 2) : shellBump r = 0 := by
  unfold shellBump
  have h1 : stressChi r = 1 := stressChi_one_of_abs_le_one (by linarith)
  have h2 : stressChi (2 * r) = 1 := stressChi_one_of_abs_le_one (by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
  rw [h1, h2, sub_self]

lemma shellBump_zero_of_two_le_abs {r : ℝ} (hr : 2 ≤ |r|) : shellBump r = 0 := by
  unfold shellBump
  have h1 : stressChi r = 0 := stressChi_zero_of_two_le_abs hr
  have h2 : stressChi (2 * r) = 0 := stressChi_zero_of_two_le_abs (by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
  rw [h1, h2, sub_self]

lemma shellBump_telescoping (r : ℝ) (K : ℕ) :
    stressChi (r / (2 : ℝ) ^ K) =
      stressChi r + ∑ k ∈ Finset.range K, shellBump (r / (2 : ℝ) ^ (k + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    unfold shellBump
    have h2 : 2 * (r / (2 : ℝ) ^ (K + 1)) = r / (2 : ℝ) ^ K := by
      rw [pow_succ]; field_simp
    rw [h2]; ring

lemma smoothStepNeg_contDiff : ContDiff ℝ ∞ smoothStepNeg :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp contDiff_neg

lemma smoothStepNeg_one_of_le_neg_one {t : ℝ} (ht : t ≤ -1) : smoothStepNeg t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma smoothStepNeg_zero_of_nonneg {t : ℝ} (ht : 0 ≤ t) : smoothStepNeg t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma smoothStepNeg_nonneg (t : ℝ) : 0 ≤ smoothStepNeg t :=
  Real.smoothTransition.nonneg _

lemma smoothStepNeg_le_one (t : ℝ) : smoothStepNeg t ≤ 1 :=
  Real.smoothTransition.le_one _

lemma smoothPad_contDiff : ContDiff ℝ ∞ smoothPad :=
  contDiff_id.add ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id)))

lemma smoothPad_eq_of_one_le {s : ℝ} (hs : 1 ≤ s) : smoothPad s = s := by
  unfold smoothPad
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]

lemma smoothPad_ge_half {s : ℝ} (hs : 0 ≤ s) : 1 / 2 ≤ smoothPad s := by
  unfold smoothPad
  by_cases h : s ≤ 1 / 2
  · rw [Real.smoothTransition.one_of_one_le (by linarith)]; linarith
  · linarith [Real.smoothTransition.nonneg (2 - 2 * s)]

lemma iteratedFDeriv_const_zero_of_pos {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {j : ℕ} (hj : 1 ≤ j) (c : F) (x : E) :
    iteratedFDeriv ℝ j (fun _ : E => c) x = 0 :=
  congr_fun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := E) (by omega) c) x

lemma smoothTransition_iteratedFDeriv_bound (k : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ j ≤ k, ∀ t : ℝ, ‖iteratedFDeriv ℝ j Real.smoothTransition t‖ ≤ M := by
  have h1 : ∀ j : ℕ, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ t : ℝ, ‖iteratedFDeriv ℝ j Real.smoothTransition t‖ ≤ Cj := by
    intro j
    have hcd : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    obtain ⟨t0, _, ht0⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_isMaxOn
      ⟨0, by norm_num⟩
      (hcd.continuous_iteratedFDeriv (by simp)).norm.continuousOn
    refine ⟨max ‖iteratedFDeriv ℝ j Real.smoothTransition t0‖ 1, by positivity, fun t => ?_⟩
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 2
    · exact (ht0 ht).trans (le_max_left _ _)
    · simp only [Set.mem_Icc, not_and_or, not_le] at ht
      rcases ht with hlt | hgt
      · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_Iio.mem_nhds (Set.mem_Iio.mpr (show t < 0 by linarith))] with s hs
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt (Set.mem_Iio.mp hs))
        rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
        cases j with
        | zero => simp
        | succ j' => rw [iteratedFDeriv_const_zero_of_pos (by omega), norm_zero]; positivity
      · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
          filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (show (1 : ℝ) < t by linarith))] with s hs
          exact Real.smoothTransition.one_of_one_le (le_of_lt (Set.mem_Ioi.mp hs))
        rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
        cases j with
        | zero =>
          rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_one]
          exact le_max_right _ _
        | succ j' => rw [iteratedFDeriv_const_zero_of_pos (by omega), norm_zero]; positivity
  choose C hC_nn hC using h1
  refine ⟨1 + ∑ j ∈ Finset.range (k + 1), C j, by
    linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.range (k + 1)) => hC_nn j)], fun j hj t => ?_⟩
  have hle : C j ≤ ∑ i ∈ Finset.range (k + 1), C i :=
    Finset.single_le_sum (fun i _ => hC_nn i) (Finset.mem_range.mpr (by omega) : j ∈ Finset.range (k + 1))
  linarith [hC j t]

lemma smoothStep_iteratedFDeriv_bound (k : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ j ≤ k, ∀ t : ℝ, ‖iteratedFDeriv ℝ j smoothStep t‖ ≤ M := by
  obtain ⟨M0, hM0, hbd⟩ := smoothTransition_iteratedFDeriv_bound k
  refine ⟨M0, hM0, fun j hj t => ?_⟩
  have hfun : smoothStep = fun s : ℝ => Real.smoothTransition ((4 / 3 : ℝ) + (-(1 / 3 : ℝ)) • s) := by
    ext s; simp only [smoothStep, smul_eq_mul]; ring_nf
  rw [hfun]
  have hcd0 : ContDiff ℝ ∞ (fun u : ℝ => Real.smoothTransition ((4 / 3 : ℝ) + u)) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.add contDiff_id)
  have h1 : iteratedFDeriv ℝ j (fun s : ℝ => Real.smoothTransition ((4 / 3 : ℝ) + (-(1 / 3 : ℝ)) • s)) t =
      (-(1 / 3 : ℝ)) ^ j • iteratedFDeriv ℝ j Real.smoothTransition ((4 / 3 : ℝ) + (-(1 / 3 : ℝ)) • t) := by
    have hc := congr_fun (iteratedFDeriv_comp_const_smul (i := j) (-(1 / 3 : ℝ))
      (hcd0.of_le (by simp))) t
    have hadd := iteratedFDeriv_comp_add_left (𝕜 := ℝ) j (4 / 3 : ℝ) ((-(1 / 3 : ℝ)) • t)
      (f := Real.smoothTransition)
    exact hc.trans (congr_arg ((-(1 / 3 : ℝ)) ^ j • ·) hadd)
  rw [h1, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
  have hp : (1 / 3 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc (1 / 3 : ℝ) ^ j * ‖iteratedFDeriv ℝ j Real.smoothTransition ((4 / 3 : ℝ) + (-(1 / 3 : ℝ)) • t)‖
      ≤ 1 * M0 := mul_le_mul hp (hbd j hj _) (norm_nonneg _) zero_le_one
    _ = M0 := one_mul M0

lemma smoothStepNeg_iteratedFDeriv_bound (k : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ j ≤ k, ∀ t : ℝ, ‖iteratedFDeriv ℝ j smoothStepNeg t‖ ≤ M := by
  obtain ⟨M0, hM0, hbd⟩ := smoothTransition_iteratedFDeriv_bound k
  refine ⟨M0, hM0, fun j hj t => ?_⟩
  have hfun : smoothStepNeg = fun s : ℝ => Real.smoothTransition ((-1 : ℝ) • s) := by
    ext s; simp [smoothStepNeg]
  rw [hfun]
  have hcd0 : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hc := congr_fun (iteratedFDeriv_comp_const_smul (i := j) (-1 : ℝ)
    (hcd0.of_le (by simp))) t
  rw [hc, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact hbd j hj _

lemma smoothPad_iteratedFDeriv_bound (k : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ j, 1 ≤ j → j ≤ k → ∀ s : ℝ, ‖iteratedFDeriv ℝ j smoothPad s‖ ≤ M := by
  obtain ⟨M0, hM0, hbd⟩ := smoothTransition_iteratedFDeriv_bound k
  refine ⟨1 + (2 ^ k : ℝ) * M0, by
    have : 0 ≤ (2 ^ k : ℝ) * M0 := by positivity
    linarith, fun j hj1 hjk s => ?_⟩
  let g : ℝ → ℝ := fun u => Real.smoothTransition ((2 : ℝ) + (-2 : ℝ) • u)
  have hpad : smoothPad = id + g := by
    ext u; simp only [smoothPad, Pi.add_apply, id_eq, g, smul_eq_mul]; ring_nf
  have hg_cd : ContDiff ℝ ∞ g :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      (contDiff_const.add (contDiff_id.const_smul (-2 : ℝ)))
  rw [hpad, congr_fun (iteratedFDeriv_add ((contDiff_id : ContDiff ℝ ∞ (id : ℝ → ℝ)).of_le (by simp))
    (hg_cd.of_le (by simp))) s, Pi.add_apply]
  have hid : ‖iteratedFDeriv ℝ j (id : ℝ → ℝ) s‖ ≤ 1 := by
    cases j with
    | zero => omega
    | succ j' =>
      cases j' with
      | zero =>
        rw [norm_iteratedFDeriv_one, fderiv_id]
        exact ContinuousLinearMap.norm_id_le
      | succ j'' =>
        have h0 : iteratedFDeriv ℝ (j'' + 2) (id : ℝ → ℝ) s = 0 := by
          rw [iteratedFDeriv_succ_eq_comp_right]
          have h1 : fderiv ℝ (id : ℝ → ℝ) = fun _ => ContinuousLinearMap.id ℝ ℝ := by
            ext u; simp
          rw [h1]
          change (continuousMultilinearCurryRightEquiv' ℝ (j'' + 1) ℝ ℝ).symm
            (iteratedFDeriv ℝ (j'' + 1) (fun _ : ℝ => ContinuousLinearMap.id ℝ ℝ) s) = 0
          rw [iteratedFDeriv_const_zero_of_pos (by omega)]
          exact LinearIsometryEquiv.map_zero _
        rw [h0, norm_zero]; exact zero_le_one
  have hg_bd : ‖iteratedFDeriv ℝ j g s‖ ≤ (2 ^ k : ℝ) * M0 := by
    have hcd0 : ContDiff ℝ ∞ (fun u : ℝ => Real.smoothTransition ((2 : ℝ) + u)) :=
      (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.add contDiff_id)
    have h1 : iteratedFDeriv ℝ j g s =
        (-2 : ℝ) ^ j • iteratedFDeriv ℝ j Real.smoothTransition ((2 : ℝ) + (-2 : ℝ) • s) := by
      have hc := congr_fun (iteratedFDeriv_comp_const_smul (i := j) (-2 : ℝ)
        (hcd0.of_le (by simp))) s
      have hadd := iteratedFDeriv_comp_add_left (𝕜 := ℝ) j (2 : ℝ) ((-2 : ℝ) • s)
        (f := Real.smoothTransition)
      exact hc.trans (congr_arg ((-2 : ℝ) ^ j • ·) hadd)
    rw [h1, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hjk) (hbd j hjk _) (norm_nonneg _) (by positivity)
  exact (norm_add_le _ _).trans (by linarith)

lemma smoothPad_inv_iteratedFDeriv_bound (k : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ j ≤ k, ∀ s : ℝ, 0 ≤ s →
      ‖iteratedFDeriv ℝ j (fun u : ℝ => (smoothPad u)⁻¹) s‖ ≤ M := by
  have hinv_bd : ∀ j : ℕ, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ u : ℝ, 1 / 2 ≤ u →
      ‖iteratedFDeriv ℝ j (fun x : ℝ => x⁻¹) u‖ ≤ Cj := by
    intro j
    refine ⟨(j.factorial : ℝ) * (2 : ℝ) ^ (j + 1), by positivity, fun u hu => ?_⟩
    have hderiv : ∀ n : ℕ, ∀ v : ℝ, 0 < v →
        iteratedDeriv n (fun x : ℝ => x⁻¹) v = (-1 : ℝ) ^ n * (n.factorial : ℝ) * v ^ (-(n + 1 : ℤ)) := by
      intro n
      induction n with
      | zero => intro v hv; simp
      | succ n ih =>
        intro v hv
        rw [iteratedDeriv_succ]
        have hev : iteratedDeriv n (fun x : ℝ => x⁻¹) =ᶠ[𝓝 v]
            fun w => (-1 : ℝ) ^ n * (n.factorial : ℝ) * w ^ (-(n + 1 : ℤ)) := by
          filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hv)] with w hw
          exact ih w (Set.mem_Ioi.mp hw)
        rw [hev.deriv_eq]
        have hda : HasDerivAt (fun w : ℝ => w ^ (-(n + 1 : ℤ)))
            ((-(n + 1 : ℤ) : ℝ) * v ^ (-(n + 1 : ℤ) - 1)) v :=
          hasDerivAt_zpow (-(n + 1 : ℤ)) v (Or.inl hv.ne')
        rw [(hda.const_mul ((-1 : ℝ) ^ n * (n.factorial : ℝ))).deriv]
        have hexp : -(n + 1 : ℤ) - 1 = -(↑(n + 1) + 1 : ℤ) := by push_cast; ring
        rw [hexp, Nat.factorial_succ, pow_succ]
        push_cast; ring
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hderiv j u (by linarith), Real.norm_eq_abs,
      abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast,
      abs_of_pos (zpow_pos (by linarith : (0 : ℝ) < u) _)]
    have hzp : u ^ (-(j + 1 : ℤ)) ≤ (2 : ℝ) ^ (j + 1) := by
      rw [zpow_neg, show (j + 1 : ℤ) = ((j + 1 : ℕ) : ℤ) by push_cast; rfl,
        zpow_natCast, inv_eq_one_div, ← one_div_pow]
      have h1 : (1 / u : ℝ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      exact pow_le_pow_left₀ (by positivity) h1 (j + 1)
    exact mul_le_mul_of_nonneg_left hzp (Nat.cast_nonneg _)
  choose Cinv hCinv_nn hCinv using hinv_bd
  obtain ⟨Mp, hMp, hpad_bd⟩ := smoothPad_iteratedFDeriv_bound k
  set C0 : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), Cinv i
  have hC0_ge : 1 ≤ C0 := by
    dsimp only [C0]
    linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.range (k + 1)) => hCinv_nn i)]
  have hM_ge : 1 ≤ (k.factorial : ℝ) * C0 * Mp ^ k := by
    have h1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
    have h3 : (1 : ℝ) ≤ Mp ^ k := one_le_pow₀ hMp
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hC0_ge) h3
  refine ⟨(k.factorial : ℝ) * C0 * Mp ^ k, hM_ge, fun j hj s hs => ?_⟩
  have hmem : smoothPad s ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith [smoothPad_ge_half hs])
  have hinv_cd : ContDiffOn ℝ ∞ (fun x : ℝ => x⁻¹) (Set.Ioi (0 : ℝ)) :=
    contDiffOn_id.inv fun x hx => ne_of_gt (Set.mem_Ioi.mp hx)
  have hpad_maps : Set.MapsTo smoothPad (Set.Ioi (-1 / 4 : ℝ)) (Set.Ioi (0 : ℝ)) := by
    intro u hu
    simp only [Set.mem_Ioi] at hu ⊢
    by_cases h0 : 0 ≤ u
    · linarith [smoothPad_ge_half h0]
    · unfold smoothPad
      rw [Real.smoothTransition.one_of_one_le (by linarith)]; linarith
  have hs_mem : s ∈ Set.Ioi (-1 / 4 : ℝ) := Set.mem_Ioi.mpr (by linarith)
  have hle := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := fun x : ℝ => x⁻¹) (f := smoothPad)
    (n := j) (s := Set.Ioi (-1 / 4 : ℝ)) (t := Set.Ioi (0 : ℝ)) (x := s) (N := ∞)
    hinv_cd smoothPad_contDiff.contDiffOn (by simp) isOpen_Ioi.uniqueDiffOn isOpen_Ioi.uniqueDiffOn
    hpad_maps hs_mem (C := C0) (D := Mp)
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi hmem]
      have hle_sum : Cinv i ≤ C0 := by
        have := Finset.single_le_sum (fun m _ => hCinv_nn m)
          (Finset.mem_range.mpr (by omega) : i ∈ Finset.range (k + 1))
        dsimp only [C0]; linarith
      exact (hCinv i (smoothPad s) (smoothPad_ge_half hs)).trans hle_sum)
    (fun i hi1 hij => by
      rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi hs_mem]
      have hMp_pow : Mp ≤ Mp ^ i := le_self_pow₀ hMp (by omega)
      exact (hpad_bd i hi1 (by omega) s).trans hMp_pow)
  rw [iteratedFDerivWithin_of_isOpen j isOpen_Ioi hs_mem] at hle
  refine hle.trans ?_
  have hfac : (j.factorial : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hj
  have hpow : Mp ^ j ≤ Mp ^ k := pow_le_pow_right₀ hMp hj
  calc (j.factorial : ℝ) * C0 * Mp ^ j ≤ (k.factorial : ℝ) * C0 * Mp ^ j := by gcongr
    _ ≤ (k.factorial : ℝ) * C0 * Mp ^ k := by gcongr

/-! ## Section 2: Rescaled Higher Derivative Bounds -/

lemma norm_iteratedFDeriv_mul_rescaled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {m : ℕ} {t Bf Bg : ℝ} (ht : 0 < t) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (hf : ContDiff ℝ (m : ℕ) f) (hg : ContDiff ℝ (m : ℕ) g)
    (hfb : ∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ Bf * t ^ (-(j : ℝ)))
    (hgb : ∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ Bg * t ^ (-(j : ℝ)))
    {j : ℕ} (hj : j ≤ m) (x : E) :
    ‖iteratedFDeriv ℝ j (fun y => f y * g y) x‖ ≤
      ((2 ^ m : ℝ) * Bf * Bg) * t ^ (-(j : ℝ)) := by
  refine (norm_iteratedFDeriv_mul_le hf hg x (n := j) (by exact_mod_cast hj)).trans ?_
  calc ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (j - i) g x‖
      ≤ ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * (Bf * t ^ (-(i : ℝ))) * (Bg * t ^ (-((j - i : ℕ) : ℝ))) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (hfb i (by omega) x) (Nat.cast_nonneg _))
            (hgb (j - i) (by omega) x) (norm_nonneg _) (by positivity)
    _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (Bf * Bg * t ^ (-(j : ℝ))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hpow : t ^ (-(i : ℝ)) * t ^ (-((j - i : ℕ) : ℝ)) = t ^ (-(j : ℝ)) := by
            rw [← Real.rpow_add ht]
            congr 1; rw [Nat.cast_sub hi']; ring
          calc (j.choose i : ℝ) * (Bf * t ^ (-(i : ℝ))) * (Bg * t ^ (-((j - i : ℕ) : ℝ)))
              = (j.choose i : ℝ) * (Bf * Bg * (t ^ (-(i : ℝ)) * t ^ (-((j - i : ℕ) : ℝ)))) := by ring
            _ = (j.choose i : ℝ) * (Bf * Bg * t ^ (-(j : ℝ))) := by rw [hpow]
    _ = (2 ^ j : ℝ) * (Bf * Bg * t ^ (-(j : ℝ))) := by
          rw [show (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 ^ j : ℝ) by
            exact_mod_cast Nat.sum_range_choose j]
    _ ≤ (2 ^ m : ℝ) * (Bf * Bg * t ^ (-(j : ℝ))) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
    _ = ((2 ^ m : ℝ) * Bf * Bg) * t ^ (-(j : ℝ)) := by ring

lemma norm_iteratedFDeriv_smul_rescaled {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → ℝ} {g : E → F} {m : ℕ} {t Bf Bg : ℝ} (ht : 0 < t) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (hf : ContDiff ℝ (m : ℕ) f) (hg : ContDiff ℝ (m : ℕ) g)
    (hfb : ∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ Bf * t ^ (-(j : ℝ)))
    (hgb : ∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ Bg * t ^ (-(j : ℝ)))
    {j : ℕ} (hj : j ≤ m) (x : E) :
    ‖iteratedFDeriv ℝ j (fun y => f y • g y) x‖ ≤
      ((2 ^ m : ℝ) * Bf * Bg) * t ^ (-(j : ℝ)) := by
  refine (norm_iteratedFDeriv_smul_le hf hg x (n := j) (by exact_mod_cast hj)).trans ?_
  calc ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (j - i) g x‖
      ≤ ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * (Bf * t ^ (-(i : ℝ))) * (Bg * t ^ (-((j - i : ℕ) : ℝ))) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (hfb i (by omega) x) (Nat.cast_nonneg _))
            (hgb (j - i) (by omega) x) (norm_nonneg _) (by positivity)
    _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (Bf * Bg * t ^ (-(j : ℝ))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hpow : t ^ (-(i : ℝ)) * t ^ (-((j - i : ℕ) : ℝ)) = t ^ (-(j : ℝ)) := by
            rw [← Real.rpow_add ht]
            congr 1; rw [Nat.cast_sub hi']; ring
          calc (j.choose i : ℝ) * (Bf * t ^ (-(i : ℝ))) * (Bg * t ^ (-((j - i : ℕ) : ℝ)))
              = (j.choose i : ℝ) * (Bf * Bg * (t ^ (-(i : ℝ)) * t ^ (-((j - i : ℕ) : ℝ)))) := by ring
            _ = (j.choose i : ℝ) * (Bf * Bg * t ^ (-(j : ℝ))) := by rw [hpow]
    _ = (2 ^ j : ℝ) * (Bf * Bg * t ^ (-(j : ℝ))) := by
          rw [show (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 ^ j : ℝ) by
            exact_mod_cast Nat.sum_range_choose j]
    _ ≤ (2 ^ m : ℝ) * (Bf * Bg * t ^ (-(j : ℝ))) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
    _ = ((2 ^ m : ℝ) * Bf * Bg) * t ^ (-(j : ℝ)) := by ring

lemma norm_iteratedFDeriv_comp_rescaled {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} {s : Set E} {u : Set F} {x : E} {n : ℕ} {N : ℕ∞ω}
    (hs : IsOpen s) (hu : IsOpen u) (hst : Set.MapsTo f s u) (hx : x ∈ s)
    (hg : ContDiffOn ℝ N g u) (hf : ContDiffOn ℝ N f s) (hn : (n : ℕ∞ω) ≤ N)
    {t C D : ℝ} (ht : 0 < t) (_hC_nn : 0 ≤ C) (hD_ge : 1 ≤ D)
    (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C * t ^ (-(i : ℝ)))
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D * t ^ (1 - (i : ℝ))) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ (n.factorial : ℝ) * C * D ^ n * t ^ (-(n : ℝ)) := by
  let g1 : F → G := fun w => g (t • w)
  let f1 : E → F := fun y => t⁻¹ • f y
  let u1 : Set F := (fun w : F => t • w) ⁻¹' u
  have hu1 : IsOpen u1 := hu.preimage (continuous_const_smul t)
  have hcomp_eq : g ∘ f = g1 ∘ f1 := by
    ext y; simp [g1, f1, smul_smul, mul_inv_cancel₀ ht.ne']
  have hmaps1 : Set.MapsTo f1 s u1 := fun y hy => by
    simp only [u1, f1, Set.mem_preimage, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    exact hst hy
  have hg1_cd : ContDiffOn ℝ N g1 u1 :=
    hg.comp (contDiff_id.const_smul t).contDiffOn fun w hw => hw
  have hf1_cd : ContDiffOn ℝ N f1 s := hf.const_smul t⁻¹
  have hg1_bd : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i g1 u1 (f1 x)‖ ≤ C := fun i hi => by
    have hfx1 : f1 x ∈ u1 := hmaps1 hx
    let L : F →L[ℝ] F := t • ContinuousLinearMap.id ℝ F
    have hL_eq : g1 = g ∘ L := rfl
    have hu1_eq : u1 = L ⁻¹' u := rfl
    have hLfx : L (f1 x) = f x := by simp [L, f1, smul_smul, inv_mul_cancel₀ ht.ne']
    have h1 : iteratedFDerivWithin ℝ i g1 u1 (f1 x) =
        (iteratedFDerivWithin ℝ i g u (L (f1 x))).compContinuousLinearMap (fun _ => L) := by
      rw [hL_eq, hu1_eq]
      exact L.iteratedFDerivWithin_comp_right hg hu.uniqueDiffOn hu1.uniqueDiffOn hfx1
        (le_trans (Nat.cast_le.mpr hi) hn)
    have hsc : iteratedFDerivWithin ℝ i g1 u1 (f1 x) = t ^ i • iteratedFDeriv ℝ i g (f x) := by
      rw [h1, hLfx, iteratedFDerivWithin_of_isOpen i hu (hst hx)]
      refine ContinuousMultilinearMap.ext fun m => ?_
      simp [L, ContinuousMultilinearMap.map_smul_univ]
    rw [hsc, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos ht i)]
    calc t ^ i * ‖iteratedFDeriv ℝ i g (f x)‖
        ≤ t ^ i * (C * t ^ (-(i : ℝ))) := mul_le_mul_of_nonneg_left (hC i hi) (by positivity)
      _ = C * (t ^ (i : ℝ) * t ^ (-(i : ℝ))) := by rw [Real.rpow_natCast]; ring
      _ = C := by rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, mul_one]
  have hf1_bd : ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDerivWithin ℝ i f1 s x‖ ≤ (D * t⁻¹) ^ i := fun i hi1 hin => by
    rw [iteratedFDerivWithin_of_isOpen i hs hx]
    have hloc : ContDiffAt ℝ i f x :=
      ((hf.contDiffAt (hs.mem_nhds hx)).of_le (le_trans (Nat.cast_le.mpr hin) hn))
    have hsc := iteratedFDeriv_const_smul_apply' (i := i) (a := t⁻¹) (x := x) hloc
    change ‖iteratedFDeriv ℝ i (fun y => t⁻¹ • f y) x‖ ≤ _
    rw [hsc, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
    have hpow : t⁻¹ * t ^ (1 - (i : ℝ)) = (t⁻¹) ^ i := by
      rw [Real.rpow_sub ht, Real.rpow_one, Real.rpow_natCast, inv_pow, div_eq_mul_inv]
      field_simp [ht.ne']
    have hDpow : D ≤ D ^ i := le_self_pow₀ hD_ge (by omega)
    calc t⁻¹ * ‖iteratedFDeriv ℝ i f x‖
        ≤ t⁻¹ * (D * t ^ (1 - (i : ℝ))) := mul_le_mul_of_nonneg_left (hD i hi1 hin) (by positivity)
      _ = D * (t⁻¹ * t ^ (1 - (i : ℝ))) := by ring
      _ = D * (t⁻¹) ^ i := by rw [hpow]
      _ ≤ D ^ i * (t⁻¹) ^ i := mul_le_mul_of_nonneg_right hDpow (by positivity)
      _ = (D * t⁻¹) ^ i := by rw [mul_pow]
  have hmain := norm_iteratedFDerivWithin_comp_le hg1_cd hf1_cd hn hu1.uniqueDiffOn hs.uniqueDiffOn
    hmaps1 hx hg1_bd hf1_bd
  rw [← hcomp_eq, iteratedFDerivWithin_of_isOpen n hs hx] at hmain
  refine hmain.trans_eq ?_
  rw [mul_pow, inv_pow, ← Real.rpow_natCast t n, ← Real.rpow_neg ht.le]; ring

lemma norm_iteratedFDeriv_comp_unit_scale {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : ℝ → G} {f : E → ℝ} {s : Set E} {u : Set ℝ} {x : E} {n : ℕ} {N : ℕ∞ω}
    (hs : IsOpen s) (hu : IsOpen u) (hst : Set.MapsTo f s u) (hx : x ∈ s)
    (hg : ContDiffOn ℝ N g u) (hf : ContDiffOn ℝ N f s) (hn : (n : ℕ∞ω) ≤ N)
    {t C D : ℝ} (ht : 0 < t) (_hC_nn : 0 ≤ C) (hD_ge : 1 ≤ D)
    (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D * t ^ (-(i : ℝ))) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ (n.factorial : ℝ) * C * D ^ n * t ^ (-(n : ℝ)) := by
  have hmain := norm_iteratedFDerivWithin_comp_le hg hf hn hu.uniqueDiffOn hs.uniqueDiffOn
    hst hx (C := C) (D := D * t⁻¹)
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i hu (hst hx)]; exact hC i hi)
    (fun i hi1 hin => by
      rw [iteratedFDerivWithin_of_isOpen i hs hx, mul_pow, inv_pow, ← Real.rpow_natCast t i,
        ← Real.rpow_neg ht.le]
      have hDpow : D ≤ D ^ i := le_self_pow₀ hD_ge (by omega)
      exact (hD i hi1 hin).trans (mul_le_mul_of_nonneg_right hDpow (by positivity)))
  rw [iteratedFDerivWithin_of_isOpen n hs hx] at hmain
  refine hmain.trans_eq ?_
  rw [mul_pow, inv_pow, ← Real.rpow_natCast t n, ← Real.rpow_neg ht.le]; ring

lemma norm_iteratedFDeriv_norm_sq_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a x : E) (j : ℕ) (hj : 1 ≤ j) :
    ‖iteratedFDeriv ℝ j (fun y : E => ‖y - a‖ ^ 2) x‖ ≤
      if j = 1 then 2 * ‖x - a‖ else if j = 2 then 2 else 0 := by
  have hshift : iteratedFDeriv ℝ j (fun y : E => ‖y - a‖ ^ 2) x =
      iteratedFDeriv ℝ j (fun w : E => ‖w‖ ^ 2) (x - a) := by
    have hfun : (fun y : E => ‖y - a‖ ^ 2) = fun y => (fun w : E => ‖w‖ ^ 2) (y + (-a)) := by
      ext y; simp [sub_eq_add_neg]
    rw [hfun]
    simpa [sub_eq_add_neg] using iteratedFDeriv_comp_add_right j (-a) x (f := fun w : E => ‖w‖ ^ 2)
  rw [hshift]
  set w : E := x - a
  have hf1 : fderiv ℝ (fun z : E => ‖z‖ ^ 2) = fun z => (2 : ℝ) • innerSL ℝ z := by
    ext z v
    have h := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.fderiv
    rw [h]; simp [two_smul]
  have hinner_apply : ∀ v : E, ‖innerSL ℝ v‖ ≤ ‖v‖ := fun v =>
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun u => by
      simpa [Real.norm_eq_abs] using abs_real_inner_le_norm v u
  match j with
  | 0 => omega
  | 1 =>
    simp only [ite_true]
    rw [norm_iteratedFDeriv_one, hf1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (hinner_apply w) (by norm_num)
  | 2 =>
    simp only [OfNat.ofNat_ne_one, ite_false, ite_true]
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedFDeriv_succ_eq_comp_right,
      Function.comp_apply, LinearIsometryEquiv.norm_map, norm_iteratedFDeriv_one, hf1]
    have hfd2 : fderiv ℝ (fun z : E => (2 : ℝ) • innerSL ℝ z) w =
        (2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) :=
      ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt.const_smul (2 : ℝ)).fderiv
    rw [hfd2, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hinner : ‖(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        rw [one_mul]; exact hinner_apply v
    linarith
  | j' + 3 =>
    have hne1 : j' + 3 ≠ 1 := by omega
    have hne2 : j' + 3 ≠ 2 := by omega
    simp only [hne1, hne2, ite_false]
    have h0 : iteratedFDeriv ℝ (j' + 3) (fun z : E => ‖z‖ ^ 2) w = 0 := by
      have hcd : iteratedFDeriv ℝ (j' + 2) (fun z : E => (2 : ℝ) • innerSL ℝ z) w = 0 := by
        have hconst : fderiv ℝ (fun z : E => (2 : ℝ) • innerSL ℝ z) =
            fun _ => (2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) := by
          ext z u v
          exact congr_arg (fun L => L u v)
            (((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt (x := z)).const_smul (2 : ℝ)).fderiv
        rw [show j' + 2 = (j' + 1) + 1 from rfl, iteratedFDeriv_succ_eq_comp_right,
          Function.comp_apply, hconst]
        rw [iteratedFDeriv_const_zero_of_pos (by omega)]
        exact LinearIsometryEquiv.map_zero _
      rw [show j' + 3 = (j' + 2) + 1 from rfl, iteratedFDeriv_succ_eq_comp_right,
        Function.comp_apply, hf1, hcd]
      exact LinearIsometryEquiv.map_zero _
    rw [h0, norm_zero]

lemma norm_iteratedFDeriv_norm_sq_div_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a x : E) {r : ℝ} (hr : 0 < r) (hx : ‖x - a‖ ≤ 4 * r) {i : ℕ} (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (fun y : E => ‖y - a‖ ^ 2 / r ^ 2) x‖ ≤ 8 * r ^ (-(i : ℝ)) := by
  have hcd_nsq : ContDiff ℝ ∞ (fun y : E => ‖y - a‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hsc : iteratedFDeriv ℝ i (fun y : E => ‖y - a‖ ^ 2 / r ^ 2) x =
      (r ^ 2)⁻¹ • iteratedFDeriv ℝ i (fun y : E => ‖y - a‖ ^ 2) x := by
    have h1 : (fun y : E => ‖y - a‖ ^ 2 / r ^ 2) = fun y => (r ^ 2)⁻¹ • (‖y - a‖ ^ 2) := by
      ext y; simp [div_eq_inv_mul]
    rw [h1]
    exact iteratedFDeriv_const_smul_apply' (i := i) (a := (r ^ 2)⁻¹) (x := x)
      (hcd_nsq.contDiffAt.of_le (by simp))
  rw [hsc, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hr))]
  refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_norm_sq_sub_le a x i hi) (by positivity)).trans ?_
  split_ifs with h1 h2
  · subst h1
    simp only [Nat.cast_one, Real.rpow_neg_one]
    have hmul : 2 * ‖x - a‖ ≤ 8 * r := by linarith
    calc (r ^ 2)⁻¹ * (2 * ‖x - a‖) ≤ (r ^ 2)⁻¹ * (8 * r) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = 8 * r⁻¹ := by field_simp [hr.ne']
  · subst h2
    rw [show (-(2 : ℕ) : ℝ) = (-2 : ℤ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two]
    have hinv_pos : 0 < (r ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hr)
    rw [sq] at hinv_pos ⊢
    linarith
  · rw [mul_zero]; positivity

lemma radial_cutoff_contDiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) (r : ℝ) :
    ContDiff ℝ ∞ (fun y : E => stressChi (‖y - a‖ / r)) := by
  have heq : (fun y : E => stressChi (‖y - a‖ / r)) = fun y => smoothStep (‖y - a‖ ^ 2 / r ^ 2) := by
    ext y; simp [stressChi, div_pow]
  rw [heq]
  exact smoothStep_contDiff.comp (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).div_const (r ^ 2))

lemma radial_cutoff_iteratedFDeriv_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a : E) (r : ℝ), 0 < r →
      ∀ j ≤ k, ∀ x : E,
        ‖iteratedFDeriv ℝ j (fun y : E => stressChi (‖y - a‖ / r)) x‖ ≤ C * r ^ (-(j : ℝ)) := by
  obtain ⟨M, hM, hstep⟩ := smoothStep_iteratedFDeriv_bound k
  have hC_ge : 1 ≤ (k.factorial : ℝ) * M * (8 : ℝ) ^ k :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos k) hM)
      (one_le_pow₀ (by norm_num))
  refine ⟨(k.factorial : ℝ) * M * (8 : ℝ) ^ k, hC_ge, fun a r hr j hj x => ?_⟩
  have heq : (fun y : E => stressChi (‖y - a‖ / r)) = fun y => smoothStep (‖y - a‖ ^ 2 / r ^ 2) := by
    ext y; simp [stressChi, div_pow]
  rw [heq]
  by_cases hx : ‖x - a‖ ≤ 3 * r
  · have hcomp := norm_iteratedFDeriv_comp_unit_scale (g := smoothStep)
      (f := fun y : E => ‖y - a‖ ^ 2 / r ^ 2) (s := Set.univ) (u := Set.univ) (x := x)
      (n := j) (N := ∞) isOpen_univ isOpen_univ (Set.mapsTo_univ _ _) (Set.mem_univ x)
      smoothStep_contDiff.contDiffOn
      (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).div_const (r ^ 2)).contDiffOn
      (by simp) hr (by positivity) (by norm_num : (1 : ℝ) ≤ 8)
      (fun i hi => hstep i (by omega) _)
      (fun i hi1 _ => norm_iteratedFDeriv_norm_sq_div_le a x hr (by linarith) hi1)
    refine hcomp.trans ?_
    have hfac : (j.factorial : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hj
    have hpow : (8 : ℝ) ^ j ≤ (8 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hj
    gcongr
  · push Not at hx
    have hopen : IsOpen {y : E | 2 * r < ‖y - a‖} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    have hx_mem : x ∈ {y : E | 2 * r < ‖y - a‖} := by show 2 * r < ‖x - a‖; linarith
    have hev : (fun y : E => smoothStep (‖y - a‖ ^ 2 / r ^ 2)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hx_mem] with y hy
      have hy' : 2 * r < ‖y - a‖ := hy
      apply smoothStep_zero_of_four_le
      rw [le_div_iff₀ (sq_pos_of_pos hr)]
      nlinarith [norm_nonneg (y - a)]
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
    cases j with
    | zero => simp; positivity
    | succ j' => rw [iteratedFDeriv_const_zero_of_pos (by omega), norm_zero]; positivity

lemma shell_bump_contDiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) (r : ℝ) :
    ContDiff ℝ ∞ (fun y : E => shellBump (‖y - a‖ / r)) := by
  have heq : (fun y : E => shellBump (‖y - a‖ / r)) =
      fun y => stressChi (‖y - a‖ / r) - stressChi (‖y - a‖ / (r / 2)) := by
    ext y; unfold shellBump; congr 2; ring
  rw [heq]
  exact (radial_cutoff_contDiff a r).sub (radial_cutoff_contDiff a (r / 2))

lemma shell_bump_iteratedFDeriv_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a : E) (r : ℝ), 0 < r →
      ∀ j ≤ k, ∀ x : E,
        ‖iteratedFDeriv ℝ j (fun y : E => shellBump (‖y - a‖ / r)) x‖ ≤ C * r ^ (-(j : ℝ)) := by
  obtain ⟨C0, hC0, hbd⟩ := radial_cutoff_iteratedFDeriv_bound (E := E) k
  refine ⟨C0 * (1 + (2 : ℝ) ^ k), by
    have : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ k := by linarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
    nlinarith, fun a r hr j hj x => ?_⟩
  have heq : (fun y : E => shellBump (‖y - a‖ / r)) =
      (fun y => stressChi (‖y - a‖ / r)) - (fun y => stressChi (‖y - a‖ / (r / 2))) := by
    ext y; unfold shellBump; congr 2; ring
  rw [heq, congr_fun (iteratedFDeriv_sub ((radial_cutoff_contDiff a r).of_le (by simp))
    ((radial_cutoff_contDiff a (r / 2)).of_le (by simp))) x, Pi.sub_apply]
  have h1 := hbd a r hr j hj x
  have h2 := hbd a (r / 2) (by linarith) j hj x
  have hpow : (r / 2) ^ (-(j : ℝ)) = (2 : ℝ) ^ j * r ^ (-(j : ℝ)) := by
    rw [Real.div_rpow hr.le (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_natCast, div_inv_eq_mul, mul_comm]
  rw [hpow] at h2
  have h2k : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hj
  have htri := norm_sub_le (iteratedFDeriv ℝ j (fun y => stressChi (‖y - a‖ / r)) x)
    (iteratedFDeriv ℝ j (fun y => stressChi (‖y - a‖ / (r / 2))) x)
  have hrnn : 0 ≤ r ^ (-(j : ℝ)) := by positivity
  calc ‖iteratedFDeriv ℝ j (fun y => stressChi (‖y - a‖ / r)) x -
        iteratedFDeriv ℝ j (fun y => stressChi (‖y - a‖ / (r / 2))) x‖
      ≤ C0 * r ^ (-(j : ℝ)) + C0 * ((2 : ℝ) ^ j * r ^ (-(j : ℝ))) := by linarith
    _ ≤ C0 * r ^ (-(j : ℝ)) + C0 * ((2 : ℝ) ^ k * r ^ (-(j : ℝ))) := by gcongr
    _ = C0 * (1 + (2 : ℝ) ^ k) * r ^ (-(j : ℝ)) := by ring

lemma rpow_iteratedDeriv_bound {α : ℝ} (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j ≤ k, ∀ u : ℝ, 0 < u →
      ‖iteratedFDeriv ℝ j (fun t : ℝ => t ^ α) u‖ ≤ C * u ^ (α - (j : ℝ)) := by
  have hformula : ∀ j : ℕ, ∃ c : ℝ, ∀ u : ℝ, 0 < u →
      iteratedDeriv j (fun t : ℝ => t ^ α) u = c * u ^ (α - (j : ℝ)) := by
    intro j
    induction j with
    | zero => exact ⟨1, fun u _ => by simp⟩
    | succ j ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨c * (α - (j : ℝ)), fun u hu => ?_⟩
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv j (fun t : ℝ => t ^ α) =ᶠ[𝓝 u] fun t => c * t ^ (α - (j : ℝ)) := by
        filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hu)] with t ht
        exact hc t (Set.mem_Ioi.mp ht)
      rw [hev.deriv_eq]
      have hda : HasDerivAt (fun t : ℝ => t ^ (α - (j : ℝ)))
          ((α - (j : ℝ)) * u ^ (α - (j : ℝ) - 1)) u :=
        Real.hasDerivAt_rpow_const (Or.inl hu.ne')
      rw [(hda.const_mul c).deriv]
      have hexp : α - (j : ℝ) - 1 = α - ((j + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hexp]; ring
  choose coeff hcoeff using hformula
  refine ⟨1 + ∑ j ∈ Finset.range (k + 1), |coeff j|, by
    linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.range (k + 1)) => abs_nonneg (coeff j))],
    fun j hj u hu => ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hcoeff j u hu, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hu _)]
  have hle : |coeff j| ≤ 1 + ∑ i ∈ Finset.range (k + 1), |coeff i| := by
    have := Finset.single_le_sum (fun i _ => abs_nonneg (coeff i))
      (Finset.mem_range.mpr (by omega) : j ∈ Finset.range (k + 1))
    linarith
  exact mul_le_mul_of_nonneg_right hle (Real.rpow_pos_of_pos hu _).le

lemma norm_sub_rpow_iteratedFDeriv_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α : ℝ) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a x : E) (r : ℝ), 0 < r → (1 / 4) * r ≤ ‖x - a‖ → ‖x - a‖ ≤ 4 * r →
      ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun y : E => ‖y - a‖ ^ α) x‖ ≤ C * r ^ (α - (j : ℝ)) := by
  obtain ⟨C0, hC0, hpow⟩ := rpow_iteratedDeriv_bound (α := α / 2) k
  set M_ratio : ℝ := max ((1 / 16 : ℝ) ^ (α / 2)) ((16 : ℝ) ^ (α / 2)) * (16 : ℝ) ^ k
  have hM_ge : 1 ≤ M_ratio := by
    dsimp only [M_ratio]
    have hmax : (1 : ℝ) ≤ max ((1 / 16 : ℝ) ^ (α / 2)) ((16 : ℝ) ^ (α / 2)) := by
      rcases le_or_gt 0 (α / 2) with hα | hα
      · exact le_trans (Real.one_le_rpow (by norm_num) hα) (le_max_right _ _)
      · have h16 : (1 / 16 : ℝ) ^ (α / 2) = (16 : ℝ) ^ (-(α / 2)) := by
          rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        exact le_trans (by rw [h16]; exact Real.one_le_rpow (by norm_num) (by linarith)) (le_max_left _ _)
    exact one_le_mul_of_one_le_of_one_le hmax (one_le_pow₀ (by norm_num))
  have hC_ge : 1 ≤ (k.factorial : ℝ) * (C0 * M_ratio) * (8 : ℝ) ^ k :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos k)
        (one_le_mul_of_one_le_of_one_le hC0 hM_ge))
      (one_le_pow₀ (by norm_num))
  refine ⟨(k.factorial : ℝ) * (C0 * M_ratio) * (8 : ℝ) ^ k, hC_ge, fun a x r hr hlo hhi j hj => ?_⟩
  have hopen_s : IsOpen {y : E | (1 / 8) * r < ‖y - a‖} :=
    isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  have hx_s : x ∈ {y : E | (1 / 8) * r < ‖y - a‖} := by show (1 / 8) * r < ‖x - a‖; linarith
  have heq : (fun y : E => ‖y - a‖ ^ α) =ᶠ[𝓝 x]
      fun y => r ^ α • ((‖y - a‖ ^ 2 / r ^ 2) ^ (α / 2)) := by
    filter_upwards [hopen_s.mem_nhds hx_s] with y _
    simp only [smul_eq_mul]
    rw [Real.div_rpow (sq_nonneg _) (sq_nonneg _)]
    have h1 : (‖y - a‖ ^ 2) ^ (α / 2) = ‖y - a‖ ^ α := by
      rw [← Real.rpow_natCast ‖y - a‖ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
    have h2 : (r ^ 2) ^ (α / 2) = r ^ α := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]; congr 1; push_cast; ring
    rw [h1, h2, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hr _).ne']
  rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
  have hmaps : Set.MapsTo (fun y : E => ‖y - a‖ ^ 2 / r ^ 2) {y : E | (1 / 8) * r < ‖y - a‖} (Set.Ioi 0) := by
    intro y hy
    have hy' : (1 / 8) * r < ‖y - a‖ := hy
    exact Set.mem_Ioi.mpr (div_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos hr))
  have hg_cd : ContDiffOn ℝ ∞ (fun u : ℝ => u ^ (α / 2)) (Set.Ioi 0) :=
    fun u hu => (Real.contDiffAt_rpow_const_of_ne (ne_of_gt (Set.mem_Ioi.mp hu))).contDiffWithinAt
  have hf_cd : ContDiffOn ℝ ∞ (fun y : E => ‖y - a‖ ^ 2 / r ^ 2) {y : E | (1 / 8) * r < ‖y - a‖} :=
    (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).div_const (r ^ 2)).contDiffOn
  have hcd_comp : ContDiffAt ℝ j (fun y : E => (‖y - a‖ ^ 2 / r ^ 2) ^ (α / 2)) x :=
    ((hg_cd.comp hf_cd hmaps).contDiffAt (hopen_s.mem_nhds hx_s)).of_le (by simp)
  rw [iteratedFDeriv_const_smul_apply' (i := j) (a := r ^ α) (x := x) hcd_comp,
    norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr _)]
  set u0 : ℝ := ‖x - a‖ ^ 2 / r ^ 2
  have hu0_lo : 1 / 16 ≤ u0 := by
    dsimp only [u0]; rw [le_div_iff₀ (sq_pos_of_pos hr)]; nlinarith [norm_nonneg (x - a)]
  have hu0_hi : u0 ≤ 16 := by
    dsimp only [u0]; rw [div_le_iff₀ (sq_pos_of_pos hr)]; nlinarith [norm_nonneg (x - a)]
  have hcomp := norm_iteratedFDeriv_comp_unit_scale (g := fun u : ℝ => u ^ (α / 2))
    (f := fun y : E => ‖y - a‖ ^ 2 / r ^ 2) (s := {y : E | (1 / 8) * r < ‖y - a‖})
    (u := Set.Ioi 0) (x := x) (n := j) (N := ∞) hopen_s isOpen_Ioi hmaps hx_s
    hg_cd hf_cd (by simp) hr (by positivity) (by norm_num : (1 : ℝ) ≤ 8)
    (C := C0 * M_ratio)
    (fun i hi => by
      refine (hpow i (by omega) u0 (by linarith)).trans ?_
      rw [Real.rpow_sub (by linarith), Real.rpow_natCast, div_eq_mul_inv, ← inv_pow]
      have h1 : u0 ^ (α / 2) ≤ max ((1 / 16 : ℝ) ^ (α / 2)) ((16 : ℝ) ^ (α / 2)) := by
        rcases le_or_gt 0 (α / 2) with hα | hα
        · exact (Real.rpow_le_rpow (by linarith) hu0_hi hα).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hu0_lo hα.le).trans (le_max_left _ _)
      have h2 : (u0⁻¹) ^ i ≤ (16 : ℝ) ^ k := by
        have hinv : u0⁻¹ ≤ 16 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        exact (pow_le_pow_left₀ (by positivity) hinv i).trans (pow_le_pow_right₀ (by norm_num) (by omega))
      calc C0 * (u0 ^ (α / 2) * (u0⁻¹) ^ i)
          ≤ C0 * (max ((1 / 16 : ℝ) ^ (α / 2)) ((16 : ℝ) ^ (α / 2)) * (16 : ℝ) ^ k) := by
            gcongr
        _ = C0 * M_ratio := rfl)
    (fun i hi1 _ => norm_iteratedFDeriv_norm_sq_div_le a x hr hhi hi1)
  have hfac : (j.factorial : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hj
  have hpow8 : (8 : ℝ) ^ j ≤ (8 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hj
  have hstep : ‖iteratedFDeriv ℝ j (fun y : E => (‖y - a‖ ^ 2 / r ^ 2) ^ (α / 2)) x‖ ≤
      ((k.factorial : ℝ) * (C0 * M_ratio) * (8 : ℝ) ^ k) * r ^ (-(j : ℝ)) := by
    refine hcomp.trans ?_; gcongr
  calc r ^ α * ‖iteratedFDeriv ℝ j (fun y : E => (‖y - a‖ ^ 2 / r ^ 2) ^ (α / 2)) x‖
      ≤ r ^ α * (((k.factorial : ℝ) * (C0 * M_ratio) * (8 : ℝ) ^ k) * r ^ (-(j : ℝ))) :=
        mul_le_mul_of_nonneg_left hstep (Real.rpow_pos_of_pos hr _).le
    _ = ((k.factorial : ℝ) * (C0 * M_ratio) * (8 : ℝ) ^ k) * (r ^ α * r ^ (-(j : ℝ))) := by ring
    _ = ((k.factorial : ℝ) * (C0 * M_ratio) * (8 : ℝ) ^ k) * r ^ (α - (j : ℝ)) := by
        rw [← Real.rpow_add hr, sub_eq_add_neg]

/-! ## Section 3: Smooth Partition of Unity on S_R^d -/

open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea in
theorem exists_sphere_pou {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    ∃ C_pou : ℝ, 1 ≤ C_pou ∧
      ∀ (E : Set (S d)) (R r : ℝ), 0 < R → 0 < r → r ≤ 2 →
        ∃ (A : Finset (S d)) (ζ : S d → Amb d → ℝ),
          (∀ a ∈ A, a ∈ E) ∧
          (∀ a ∈ A, ∀ b ∈ A, a ≠ b → r ≤ ‖(a : Amb d) - (b : Amb d)‖) ∧
          (∀ a : S d, ContDiff ℝ ∞ (ζ a)) ∧
          (∀ (a : S d) (y : Amb d), 2 * (r * R) < ‖y - R • (a : Amb d)‖ → ζ a y = 0) ∧
          (∀ (a : S d) (y : Amb d), 0 ≤ ζ a y ∧ ζ a y ≤ 1) ∧
          (∀ y ∈ E, ∑ a ∈ A, ζ a (R • (y : Amb d)) = 1) ∧
          (∀ a ∈ A, ∀ j ≤ k, ∀ y : Amb d,
            ‖iteratedFDeriv ℝ j (ζ a) y‖ ≤ C_pou * (r * R) ^ (-(j : ℝ))) := by
  classical
  obtain ⟨C_pack, hC_pack, hpack⟩ := packing_card_le_ball hd
  obtain ⟨C_cut, hC_cut, hcut⟩ := radial_cutoff_iteratedFDeriv_bound (E := Amb d) k
  obtain ⟨C_inv, hC_inv, hpad_inv⟩ := smoothPad_inv_iteratedFDeriv_bound k
  set K_ov : ℝ := max 1 (C_pack * (8 : ℝ) ^ d)
  set C_D : ℝ := K_ov * C_cut
  set C_inv_comp : ℝ := (k.factorial : ℝ) * C_inv * C_D ^ k
  set C_pou : ℝ := (2 ^ k : ℝ) * C_cut * C_inv_comp
  have hK_ge : 1 ≤ K_ov := le_max_left _ _
  have hCD_ge : 1 ≤ C_D := one_le_mul_of_one_le_of_one_le hK_ge hC_cut
  have hCinv_ge : 1 ≤ C_inv_comp :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos k) hC_inv)
      (one_le_pow₀ hCD_ge)
  have hCpou_ge : 1 ≤ C_pou :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hC_cut)
      hCinv_ge
  refine ⟨C_pou, hCpou_ge, fun E R r hR hr0 hr2 => ?_⟩
  obtain ⟨A, hAE, hAsep, hAcov⟩ := exists_maximal_net hd E hr0 hr2
  set ρ : ℝ := r * R
  have hρ : 0 < ρ := mul_pos hr0 hR
  let raw : S d → Amb d → ℝ := fun a y => stressChi (‖y - R • (a : Amb d)‖ / ρ)
  let sumRaw : Amb d → ℝ := fun y => ∑ a ∈ A, raw a y
  let denomInv : Amb d → ℝ := fun y => (smoothPad (sumRaw y))⁻¹
  let ζ : S d → Amb d → ℝ := fun a y => if a ∈ A then raw a y * denomInv y else 0
  have hraw_cd : ∀ a : S d, ContDiff ℝ ∞ (raw a) := fun a => radial_cutoff_contDiff (R • (a : Amb d)) ρ
  have hsum_cd : ContDiff ℝ ∞ sumRaw := ContDiff.sum fun a _ => hraw_cd a
  have hsum_nn : ∀ y : Amb d, 0 ≤ sumRaw y := fun y => Finset.sum_nonneg fun a _ => stressChi_nonneg _
  have hden_cd : ContDiff ℝ ∞ denomInv :=
    (smoothPad_contDiff.comp hsum_cd).inv fun y => by
      change smoothPad (sumRaw y) ≠ 0; linarith [smoothPad_ge_half (hsum_nn y)]
  have hoverlap : ∀ y : Amb d,
      ((A.filter (fun a : S d => ‖y - R • (a : Amb d)‖ < 3 * ρ)).card : ℝ) ≤ K_ov := by
    intro y
    set F : Finset (S d) := A.filter (fun a : S d => ‖y - R • (a : Amb d)‖ < 3 * ρ)
    by_cases hne : F.Nonempty
    · obtain ⟨a0, ha0⟩ := hne
      have ha0_lt : ‖y - R • (a0 : Amb d)‖ < 3 * ρ := (Finset.mem_filter.mp ha0).2
      have hsub_ball : ∀ a ∈ F, ‖(a : Amb d) - (a0 : Amb d)‖ ≤ 6 * r := fun a ha => by
        have ha_lt : ‖y - R • (a : Amb d)‖ < 3 * ρ := (Finset.mem_filter.mp ha).2
        have htri : ‖R • ((a : Amb d) - (a0 : Amb d))‖ ≤
            ‖R • (a : Amb d) - y‖ + ‖y - R • (a0 : Amb d)‖ := by
          rw [smul_sub]; exact norm_sub_le_norm_sub_add_norm_sub _ y _
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, norm_sub_rev (R • (a : Amb d)) y] at htri
        nlinarith
      have hF_sep : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → r ≤ ‖(a : Amb d) - (b : Amb d)‖ :=
        fun a ha b hb hab => hAsep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
      have hpk := hpack a0 r (6 * r) F hr0 hr2 (by linarith) hsub_ball hF_sep
      have hdiv : (6 * r) / r = 6 := by field_simp [hr0.ne']
      rw [hdiv] at hpk
      have h68 : (6 : ℝ) ^ d ≤ (8 : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
      exact hpk.trans ((mul_le_mul_of_nonneg_left h68 hC_pack.le).trans (le_max_right 1 _))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
  have hsum_bd : ∀ j ≤ k, ∀ y : Amb d, ‖iteratedFDeriv ℝ j sumRaw y‖ ≤ C_D * ρ ^ (-(j : ℝ)) := by
    intro j hj y
    set F : Finset (S d) := A.filter (fun a : S d => ‖y - R • (a : Amb d)‖ < 3 * ρ)
    have hnear : ∀ a ∈ A, a ∉ F → iteratedFDeriv ℝ j (raw a) y = 0 := fun a ha haF => by
      have hge : 3 * ρ ≤ ‖y - R • (a : Amb d)‖ := by
        simp only [F, Finset.mem_filter, ha, true_and, not_lt] at haF; exact haF
      have hopen : IsOpen {z : Amb d | 2 * ρ < ‖z - R • (a : Amb d)‖} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      have hev : raw a =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds (by show 2 * ρ < ‖y - R • (a : Amb d)‖; linarith)] with z hz
        have hz' : 2 * ρ < ‖z - R • (a : Amb d)‖ := hz
        exact stressChi_zero_of_two_le (by rw [le_div_iff₀ hρ]; linarith)
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
      cases j with
      | zero => ext; simp
      | succ j' => exact iteratedFDeriv_const_zero_of_pos (by omega) 0 y
    have hsum_eq : iteratedFDeriv ℝ j sumRaw y = ∑ a ∈ F, iteratedFDeriv ℝ j (raw a) y := by
      have h1 := iteratedFDeriv_sum (u := A) (f := raw) (i := j)
        (fun a _ => (hraw_cd a).of_le (by simp))
      change iteratedFDeriv ℝ j (fun z => ∑ a ∈ A, raw a z) y = _
      rw [h1, Finset.sum_apply]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ A) fun a ha haF => hnear a ha haF
    rw [hsum_eq]
    calc ‖∑ a ∈ F, iteratedFDeriv ℝ j (raw a) y‖
        ≤ ∑ a ∈ F, ‖iteratedFDeriv ℝ j (raw a) y‖ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ F, (C_cut * ρ ^ (-(j : ℝ))) :=
          Finset.sum_le_sum fun a _ => hcut (R • (a : Amb d)) ρ hρ j hj y
      _ = (F.card : ℝ) * (C_cut * ρ ^ (-(j : ℝ))) := by simp
      _ ≤ K_ov * (C_cut * ρ ^ (-(j : ℝ))) := mul_le_mul_of_nonneg_right (hoverlap y) (by positivity)
      _ = C_D * ρ ^ (-(j : ℝ)) := by ring
  have hden_bd : ∀ j ≤ k, ∀ y : Amb d, ‖iteratedFDeriv ℝ j denomInv y‖ ≤ C_inv_comp * ρ ^ (-(j : ℝ)) := by
    intro j hj y
    have hcomp := norm_iteratedFDeriv_comp_unit_scale (g := fun s : ℝ => (smoothPad s)⁻¹)
      (f := sumRaw) (s := Set.univ) (u := Set.Ioi (-1 / 4 : ℝ)) (x := y) (n := j) (N := ∞)
      isOpen_univ isOpen_Ioi (fun z _ => Set.mem_Ioi.mpr (by linarith [hsum_nn z]))
      (Set.mem_univ y)
      (smoothPad_contDiff.contDiffOn.inv fun s hs => by
        have hs' : (-1 / 4 : ℝ) < s := Set.mem_Ioi.mp hs
        by_cases h0 : 0 ≤ s
        · linarith [smoothPad_ge_half h0]
        · unfold smoothPad; rw [Real.smoothTransition.one_of_one_le (by linarith)]; linarith)
      hsum_cd.contDiffOn (by simp) hρ (by positivity) hCD_ge
      (fun i hi => hpad_inv i (by omega) (sumRaw y) (hsum_nn y))
      (fun i _ hij => hsum_bd i (by omega) y)
    refine hcomp.trans ?_
    have hfac : (j.factorial : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hj
    have hpow : C_D ^ j ≤ C_D ^ k := pow_le_pow_right₀ hCD_ge hj
    dsimp only [C_inv_comp]; gcongr
  refine ⟨A, ζ, hAE, hAsep, fun a => by
      dsimp only [ζ]
      by_cases ha : a ∈ A
      · simp only [ha, ite_true]; exact (hraw_cd a).mul hden_cd
      · simp only [ha, ite_false]; exact contDiff_const, ?_, ?_, ?_, ?_⟩
  · intro a y hy
    dsimp only [ζ]
    split_ifs with ha
    · have h0 : raw a y = 0 := stressChi_zero_of_two_le (by rw [le_div_iff₀ hρ]; linarith)
      simp [h0]
    · rfl
  · intro a y
    dsimp only [ζ]
    split_ifs with ha
    · have hr_nn : 0 ≤ raw a y := stressChi_nonneg _
      have hpad_pos : 0 < smoothPad (sumRaw y) := by linarith [smoothPad_ge_half (hsum_nn y)]
      refine ⟨mul_nonneg hr_nn (inv_nonneg.mpr hpad_pos.le), ?_⟩
      have hle_sum : raw a y ≤ sumRaw y :=
        Finset.single_le_sum (fun b _ => stressChi_nonneg _) ha
      have hle_pad : sumRaw y ≤ smoothPad (sumRaw y) := by
        unfold smoothPad; linarith [Real.smoothTransition.nonneg (2 - 2 * sumRaw y)]
      change raw a y * (smoothPad (sumRaw y))⁻¹ ≤ 1
      rw [← div_eq_mul_inv, div_le_one hpad_pos]
      linarith
    · exact ⟨le_rfl, zero_le_one⟩
  · intro y hy
    obtain ⟨a0, ha0, hdist⟩ := hAcov y hy
    have hraw0 : raw a0 (R • (y : Amb d)) = 1 := by
      apply stressChi_one_of_Icc (div_nonneg (norm_nonneg _) hρ.le)
      rw [div_le_one hρ, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      exact (mul_le_mul_of_nonneg_left hdist.le hR.le).trans_eq (mul_comm R r)
    have hsum_ge1 : 1 ≤ sumRaw (R • (y : Amb d)) := by
      calc (1 : ℝ) = raw a0 (R • (y : Amb d)) := hraw0.symm
        _ ≤ ∑ a ∈ A, raw a (R • (y : Amb d)) := Finset.single_le_sum (fun b _ => stressChi_nonneg _) ha0
    have hpad_eq : smoothPad (sumRaw (R • (y : Amb d))) = sumRaw (R • (y : Amb d)) :=
      smoothPad_eq_of_one_le hsum_ge1
    have hsum_eq : ∑ a ∈ A, ζ a (R • (y : Amb d)) = ∑ a ∈ A, raw a (R • (y : Amb d)) * denomInv (R • (y : Amb d)) :=
      Finset.sum_congr rfl fun a ha => by simp [ζ, ha]
    rw [hsum_eq, ← Finset.sum_mul]
    simp only [denomInv, hpad_eq]
    exact mul_inv_cancel₀ (by linarith)
  · intro a ha j hj y
    have hfun : ζ a = fun z => raw a z * denomInv z := by ext z; simp [ζ, ha]
    rw [hfun]
    exact norm_iteratedFDeriv_mul_rescaled hρ (by positivity) (by positivity)
      ((hraw_cd a).of_le (by simp)) (hden_cd.of_le (by simp))
      (fun i hi z => hcut (R • (a : Amb d)) ρ hρ i hi z) hden_bd hj y

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs
