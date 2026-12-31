import Conjectures.EdgePublic.FerroOrderedDistinctCycleMoments.LocalSwap2b

/-
Global total-spin concentration, SO(3) rotation symmetry of torState,
and convergence of the random ±1 cycle coloring W to Unif[-2m, 2m].
Adapted from EDGE-Public (quantum-ferromagnets-cycles-diffusion V01, commit
966754083afb10833d85582cd4d2590ecd8db476).
-/

noncomputable section
namespace FerroODCM

open Equiv Equiv.Perm Finset Function Matrix Filter Topology MeasureTheory intervalIntegral
open scoped Classical BigOperators Matrix

section ColorUnif

/-- Unweighted mandatory 2-site swap bound derived from `local_swap_Z10` at `k = 2`. -/
theorem local_swap_unweighted_two {β m : ℝ} (hβ : 0 < β) (hm : mag β m) (hm_pos : 0 < m)
    (hsat : Tendsto (fun j : ℕ => av (2 * j + 1) β 0
      (fun σ => (∑ x : Tor (2 * j + 1), (len σ x : ℝ)) / (Vol (2 * j + 1) : ℝ) ^ 2))
      atTop (nhds ((2 * m) ^ 2 / 3)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∃ j₀ : ℕ, ∀ j ≥ j₀,
      let l := 2 * j + 1
      ∀ F : Perm (Tor l) → ℝ, (∀ π, 0 ≤ F π) → (∀ π, F π ≤ 1) →
        av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
          ((injTuples 2 (boxSet l r z)).card : ℝ)⁻¹ *
            ∑ f ∈ (injTuples 2 (boxSet l r z)).attach,
              F (π * Equiv.swap (f.1 0).1 (f.1 1).1)) ≤
        4 * av l β 0 F + 4 * ε := by
  obtain ⟨r₀, hr₀⟩ := local_swap_Z10 hβ hm hm_pos hsat 2 ε hε
  refine ⟨max r₀ 2, fun r hr => ?_⟩
  obtain ⟨j₀, hj₀⟩ := hr₀ r (le_trans (le_max_left _ _) hr)
  refine ⟨j₀, fun j hj => ?_⟩
  dsimp only; set l := 2 * j + 1; intro F hF0 hF1
  have h10 := (abs_lt.mp (hj₀ j hj F fun π => abs_le.mpr ⟨by linarith [hF0 π], hF1 π⟩)).2
  have hc_le1 : ((2 + 1 : ℕ) : ℝ) * ak 2 (2 * m) ≤ 1 := by
    have hη_le1 : 2 * m ≤ 1 := eta_le_one hβ hm
    rw [ak_eq_integral]
    have hbd : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ((1 + (2 * m) * z) / 2) ^ 2 ≤
        ((1 + 2 * m) / 2) * ((1 + z) / 2) ^ 2 + ((1 - 2 * m) / 2) * ((1 - z) / 2) ^ 2 := fun z hz => by
      have h1 : 0 ≤ 1 - (2 * m) ^ 2 := by nlinarith [hη_le1, hm_pos]
      have h2 : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
      nlinarith [mul_nonneg h1 h2]
    have hconv_i : ∫ z in (-1 : ℝ)..1,
        (((1 + 2 * m) / 2) * ((1 + z) / 2) ^ 2 + ((1 - 2 * m) / 2) * ((1 - z) / 2) ^ 2) =
        2 / 3 := by
      rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hI1 : ∫ z in (-1 : ℝ)..1, ((1 + z) / 2) ^ 2 = 2 / 3 := by
        have := beta_integral_sym 2 0; simp [Nat.factorial_succ] at this; linarith
      have hI2 : ∫ z in (-1 : ℝ)..1, ((1 - z) / 2) ^ 2 = 2 / 3 := by
        have := beta_integral_sym 0 2; simp [Nat.factorial_succ] at this; linarith
      rw [hI1, hI2]; ring
    have hm' := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by norm_num : (-1 : ℝ) ≤ 1)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) hbd
    linarith [hm', hconv_i]
  have hpt : ∀ π : Perm (Tor l), ∀ z : Tor l,
      (4 : ℝ)⁻¹ * (((injTuples 2 (boxSet l r z)).card : ℝ)⁻¹ *
        ∑ f ∈ (injTuples 2 (boxSet l r z)).attach,
          F (π * Equiv.swap (f.1 0).1 (f.1 1).1)) ≤
      swapAvg l r 2 z F π := fun π z => by
    unfold swapAvg
    rw [← mul_assoc, mul_comm (4 : ℝ)⁻¹, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun f _ => ?_
    have hf_inj : Function.Injective (fun i : Fin 2 => (f.1 i).1) :=
      fun i j h => (mem_filter.mp f.2).2 (Subtype.ext h)
    have hsw_eq : embPerm (fun i : Fin 2 => (f.1 i).1) hf_inj (Equiv.swap 0 1) =
        Equiv.swap (f.1 0).1 (f.1 1).1 := by
      ext x
      by_cases h0 : x = (f.1 0).1
      · subst h0; simp [embPerm_apply_mem]
      · by_cases h1 : x = (f.1 1).1
        · subst h1; simp [embPerm_apply_mem]
        · rw [embPerm_apply_notMem hf_inj _ (fun i => by fin_cases i <;> tauto),
            Equiv.swap_apply_of_ne_of_ne h0 h1]
    have hterm := Finset.single_le_sum (s := univ)
      (f := fun τ : Perm (Fin 2) =>
        (2 : ℝ) ^ ((numCyc (π * embPerm (fun i => (f.1 i).1) hf_inj τ) : ℤ) - (numCyc π : ℤ)) *
        F (π * embPerm (fun i => (f.1 i).1) hf_inj τ))
      (fun τ _ => mul_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (hF0 _)) (mem_univ (Equiv.swap (0 : Fin 2) 1))
    rw [hsw_eq] at hterm
    have hdiff_lo : -(1 : ℤ) ≤ (numCyc (π * Equiv.swap (f.1 0).1 (f.1 1).1) : ℤ) - (numCyc π : ℤ) := by
      have ht1 := trace_permMat_swap_mul π (f.1 0).1 (f.1 1).1
      rw [permMat_mul, trace_permMat_eq] at ht1
      have hp : (0 : ℝ) < (2 : ℝ) ^ numCyc π := by positivity
      have hge : (2 : ℝ) ^ numCyc π / 2 ≤ (2 : ℝ) ^ numCyc (π * Equiv.swap (f.1 0).1 (f.1 1).1) := by
        rw [ht1]; split_ifs <;> linarith
      have h2 : (2 : ℝ) ^ numCyc π ≤ (2 : ℝ) ^ (numCyc (π * Equiv.swap (f.1 0).1 (f.1 1).1) + 1) := by
        rw [pow_succ]; linarith
      have hn := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (by exact_mod_cast h2)
      omega
    have h2lo : (2 : ℝ)⁻¹ ≤ (2 : ℝ) ^ ((numCyc (π * Equiv.swap (f.1 0).1 (f.1 1).1) : ℤ) - (numCyc π : ℤ)) := by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hdiff_lo
      simpa using this
    have hf2 : ((2 : ℕ).factorial : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by norm_num
    rw [hf2]
    calc (4 : ℝ)⁻¹ * F (π * Equiv.swap (f.1 0).1 (f.1 1).1)
        = (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ * F (π * Equiv.swap (f.1 0).1 (f.1 1).1)) := by ring
      _ ≤ (2 : ℝ)⁻¹ * ((2 : ℝ) ^ ((numCyc (π * Equiv.swap (f.1 0).1 (f.1 1).1) : ℤ) - (numCyc π : ℤ)) *
            F (π * Equiv.swap (f.1 0).1 (f.1 1).1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2lo (hF0 _)) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hterm (by norm_num)
  have havg_le : (4 : ℝ)⁻¹ * av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
      ((injTuples 2 (boxSet l r z)).card : ℝ)⁻¹ *
        ∑ f ∈ (injTuples 2 (boxSet l r z)).attach, F (π * Equiv.swap (f.1 0).1 (f.1 1).1)) ≤
      av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, swapAvg l r 2 z F π) := by
    rw [av_eq_sum_prob, av_eq_sum_prob, Finset.mul_sum]
    refine Finset.sum_le_sum fun π _ => ?_
    rw [← mul_assoc, mul_comm (4 : ℝ)⁻¹, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (prob_nonneg hβ.le π)
    rw [← mul_assoc, mul_comm (4 : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hpt π z) (by positivity)
  have hav_nn : 0 ≤ av l β 0 F := by
    rw [av_eq_sum_prob]; exact Finset.sum_nonneg fun π _ => mul_nonneg (prob_nonneg hβ.le π) (hF0 π)
  dsimp only [l] at havg_le hav_nn ⊢
  have hprod : ((2 + 1 : ℕ) : ℝ) * ak 2 (2 * m) * av (2 * j + 1) β 0 F ≤ av (2 * j + 1) β 0 F :=
    mul_le_of_le_one_left hav_nn hc_le1
  have hB : (av (2 * j + 1) β 0 fun π => (Vol (2 * j + 1) : ℝ)⁻¹ * ∑ z, swapAvg (2 * j + 1) r 2 z F π) ≤
      av (2 * j + 1) β 0 F + ε :=
    calc (av (2 * j + 1) β 0 fun π => (Vol (2 * j + 1) : ℝ)⁻¹ * ∑ z, swapAvg (2 * j + 1) r 2 z F π)
        ≤ ε + ((2 + 1 : ℕ) : ℝ) * ak 2 (2 * m) * av (2 * j + 1) β 0 F := sub_le_iff_le_add.mp h10.le
      _ ≤ ε + av (2 * j + 1) β 0 F := add_le_add_right hprod ε
      _ = av (2 * j + 1) β 0 F + ε := add_comm _ _
  have hA : (4 : ℝ)⁻¹ * av (2 * j + 1) β 0 (fun π => (Vol (2 * j + 1) : ℝ)⁻¹ * ∑ z : Tor (2 * j + 1),
      ((injTuples 2 (boxSet (2 * j + 1) r z)).card : ℝ)⁻¹ *
        ∑ f ∈ (injTuples 2 (boxSet (2 * j + 1) r z)).attach,
          F (π * Equiv.swap (f.1 0).1 (f.1 1).1)) ≤
      av (2 * j + 1) β 0 F + ε :=
    le_trans (by convert havg_le) hB
  calc av (2 * j + 1) β 0 (fun π => (Vol (2 * j + 1) : ℝ)⁻¹ * ∑ z : Tor (2 * j + 1),
        ((injTuples 2 (boxSet (2 * j + 1) r z)).card : ℝ)⁻¹ *
          ∑ f ∈ (injTuples 2 (boxSet (2 * j + 1) r z)).attach,
            F (π * Equiv.swap (f.1 0).1 (f.1 1).1))
      = 4 * ((4 : ℝ)⁻¹ * av (2 * j + 1) β 0 (fun π => (Vol (2 * j + 1) : ℝ)⁻¹ * ∑ z : Tor (2 * j + 1),
          ((injTuples 2 (boxSet (2 * j + 1) r z)).card : ℝ)⁻¹ *
            ∑ f ∈ (injTuples 2 (boxSet (2 * j + 1) r z)).attach,
              F (π * Equiv.swap (f.1 0).1 (f.1 1).1))) := by ring
    _ ≤ 4 * (av (2 * j + 1) β 0 F + ε) := mul_le_mul_of_nonneg_left hA (by norm_num)
    _ = 4 * av (2 * j + 1) β 0 F + 4 * ε := by ring


private lemma gsc_comm_all {β : ℝ} (hβ : 0 < β) :
    (∀ l : ℕ, torState l β * Lp (Tor l) = Lp (Tor l) * torState l β) ∧
    (∀ l : ℕ, torState l β * Lm (Tor l) = Lm (Tor l) * torState l β) ∧
    (∀ l : ℕ, Lsq (Tor l) * torState l β = torState l β * Lsq (Tor l)) ∧
    (∀ l : ℕ, torState l β * magMat = magMat * torState l β) ∧
    (∀ l : ℕ, torHam l * Lp (Tor l) = Lp (Tor l) * torHam l) ∧
    (∀ l : ℕ, torHam l * Lm (Tor l) = Lm (Tor l) * torHam l) ∧
    (∀ l : ℕ, Lsq (Tor l) * torHam l = torHam l * Lsq (Tor l)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l; rw [torState_eq_sum_prob l hβ.le, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.smul_mul, Matrix.mul_smul, permMat_comm_Lp]
  · intro l; rw [torState_eq_sum_prob l hβ.le, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.smul_mul, Matrix.mul_smul, permMat_comm_Lm]
  · intro l; rw [torState_eq_sum_prob l hβ.le, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.mul_smul, Matrix.smul_mul, permMat_comm_Lsq]
  · intro l; rw [torState_eq_sum_prob l hβ.le, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.smul_mul, Matrix.mul_smul, permMat_comm_magMat]
  · intro l; simp only [torHam, spinHam, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, Finset.sum_mul, Finset.mul_sum, permMat_comm_Lp]
  · intro l; simp only [torHam, spinHam, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, Finset.sum_mul, Finset.mul_sum, permMat_comm_Lm]
  · intro l; simp only [torHam, spinHam, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, Finset.sum_mul, Finset.mul_sum, ← permMat_comm_Lsq]

private lemma gsc_log_lim :
    Tendsto (fun j : ℕ =>
      (Real.log ((Vol (2 * j + 1) : ℝ) + 1) + Real.log 2) / (Vol (2 * j + 1) : ℝ))
      atTop (nhds 0) := by
  have hV : Tendsto (fun j : ℕ => (Vol (2 * j + 1) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (StrictMono.tendsto_atTop fun a b hab => by
      unfold Vol; exact Nat.pow_lt_pow_left (by omega) (by norm_num))
  have hfx : Tendsto (fun x : ℝ => (Real.log x + 2) / x) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
      have := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
      simpa [Real.rpow_one] using this
    have h2 : Tendsto (fun x : ℝ => (2 : ℝ) / x) atTop (nhds 0) :=
      (tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id
    simpa [add_div] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hfx.comp hV)
    (Eventually.of_forall fun j => div_nonneg (add_nonneg
      (Real.log_nonneg (by have : (0 : ℝ) ≤ Vol (2 * j + 1) := Nat.cast_nonneg _; linarith))
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))) (Nat.cast_nonneg _))
    (Eventually.of_forall fun j => by
      have hV1 : (1 : ℝ) ≤ Vol (2 * j + 1) := by exact_mod_cast vol_pos (2 * j + 1)
      have hl1 : Real.log ((Vol (2 * j + 1) : ℝ) + 1) ≤ Real.log (2 * (Vol (2 * j + 1) : ℝ)) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith)] at hl1
      have hl2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith))

private lemma gsc_upper_tail {β m : ℝ} (hβ : 0 < β) (hm : mag β m)
    {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) :
    let η := 2 * m
    ∃ j₀ : ℕ, ∀ j ≥ j₀,
      let l := 2 * j + 1
      (∑ k ∈ univ.filter (fun k : Fin (Fintype.card (Tor l) + 1) =>
        (Vol l : ℝ) * (η + δ) < (k.val : ℝ)),
        (spinQ (Tor l) k * torState l β).trace) < α := by
  intro η
  obtain ⟨hcomm_Lp, hcomm_Lm, hcomm_Lsq, hcomm_M, hH_Lp, hH_Lm, hH_Lsq⟩ := gsc_comm_all hβ
  obtain ⟨P, hPt, hPd⟩ := hm
  obtain ⟨d, hd, hderiv⟩ := hPd (δ / 4) (by linarith)
  set h := d / 4
  have hh_pos : 0 < h := by dsimp only [h]; linarith
  have h2h_pos : 0 < 2 * h := by dsimp only [h]; linarith
  have h2h_lt : 2 * h < d := by dsimp only [h]; linarith
  have hslope : (P (2 * h) - P 0) / (2 * h) < m + δ / 4 := by
    linarith [(abs_lt.mp (hderiv (2 * h) h2h_pos h2h_lt)).2]
  have hgap : h * (η + δ) - (P (2 * h) - P 0) > h * δ / 2 := by
    have hmul := (div_lt_iff₀ h2h_pos).mp hslope
    dsimp only [η]; nlinarith
  have hp_diff : Tendsto (fun j : ℕ => press β (2 * h) (2 * j + 1) - press β 0 (2 * j + 1))
      atTop (nhds (P (2 * h) - P 0)) :=
    ((hPt (2 * h)).comp (StrictMono.tendsto_atTop fun a b hab => by omega)).sub
    ((hPt 0).comp (StrictMono.tendsto_atTop fun a b hab => by omega))
  have hev_p := (tendsto_order.mp hp_diff).2 (P (2 * h) - P 0 + h * δ / 4) (by linarith [mul_pos hh_pos hδ])
  have hev_l := (tendsto_order.mp gsc_log_lim).2 (α * (h * δ / 4)) (by positivity)
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (hev_p.and hev_l)
  refine ⟨j₀, fun j hj => ?_⟩
  obtain ⟨hpj, hlj⟩ := hj₀ j hj
  dsimp only; set l := 2 * j + 1
  have hbm := block_mag_tail_gibbs (torState l β) (torHam l)
    (torState_isHermitian l β) (torState_pos l β) (torState_trace l hβ.le)
    (torHam_isHermitian l) (hcomm_M l) (hcomm_Lsq l) (hcomm_Lp l) (hcomm_Lm l)
    (spinHam_comm_magMat _) (hH_Lsq l) (hH_Lp l) (hH_Lm l)
    (η := η) (δ := δ) hβ hh_pos hδ
  have htail := hbm.2.2.2.2
  have h0 := torState_gibbs_eq l β
  have hct : (Fintype.card (Tor l) : ℝ) = (Vol l : ℝ) := by rw [card_tor]
  rw [h0, zero_div, zero_add, hct] at htail
  have hpeq : (Real.log (NormedSpace.exp ((-β) • torHam l + (2 * h) • magMat)).trace -
      Real.log (NormedSpace.exp ((-β) • torHam l)).trace) / (Vol l : ℝ) =
      press β (2 * h) l - press β 0 l := by
    have h1 := trace_exp_tor (l := l) β (2 * h)
    have h2 := trace_exp_tor (l := l) β 0
    simp only [zero_smul, add_zero] at h2
    rw [show torHam l = spinHam (fun e : Edge l => edgeSwap e) from rfl, h1, h2,
      Real.log_mul (Real.exp_pos _).ne' (tot_wt_pos hβ.le _).ne',
      Real.log_mul (Real.exp_pos _).ne' (tot_wt_pos hβ.le _).ne', Real.log_exp]
    unfold press; ring
  rw [hpeq] at htail
  have hp_nn : 0 ≤ ∑ k ∈ univ.filter (fun k : Fin (Fintype.card (Tor l) + 1) =>
      (Vol l : ℝ) * (η + δ) < (k.val : ℝ)), (spinQ (Tor l) k * torState l β).trace :=
    Finset.sum_nonneg fun k _ => hbm.1 k
  have hfin := lt_of_le_of_lt
    ((mul_le_mul_of_nonneg_left
      (show h * δ / 4 ≤ h * (η + δ) - (press β (2 * h) l - press β 0 l) by linarith) hp_nn).trans htail) hlj
  exact lt_of_mul_lt_mul_right hfin (by positivity : (0 : ℝ) ≤ h * δ / 4)

private lemma gsc_conc {β m : ℝ} (hβ : 0 < β) (hm : mag β m) (hm_pos : 0 < m)
    (hsat : Tendsto (fun j : ℕ => av (2 * j + 1) β 0
      (fun σ => (∑ x : Tor (2 * j + 1), (len σ x : ℝ)) / (Vol (2 * j + 1) : ℝ) ^ 2))
      atTop (nhds ((2 * m) ^ 2 / 3)))
    (ε : ℝ) (hε : 0 < ε) :
    let η := 2 * m
    ∃ j₀ : ℕ, ∀ j ≥ j₀,
      let l := 2 * j + 1
      (∑ k ∈ univ.filter (fun k : Fin (Fintype.card (Tor l) + 1) =>
        ε < |(k.val : ℝ) / (Vol l : ℝ) - η|),
        (spinQ (Tor l) k * torState l β).trace) < ε := by
  intro η
  have hη_pos : 0 < η := by positivity
  have hη_le1 : η ≤ 1 := eta_le_one hβ hm
  have hglob := global_spin_L2 hβ hsat
  obtain ⟨hcomm_Lp, hcomm_Lm, hcomm_Lsq, hcomm_M, hH_Lp, hH_Lm, hH_Lsq⟩ := gsc_comm_all hβ
  set δ := min (ε / 4) (ε ^ 2 * η / 16)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  set α := min (ε / 2) (ε ^ 2 * η / 8)
  have hα_pos : 0 < α := lt_min (by linarith) (by positivity)
  obtain ⟨j1, hj1⟩ := gsc_upper_tail hβ hm hδ_pos hα_pos
  have hev_g := (tendsto_order.mp hglob).1 (η ^ 2 - ε ^ 2 * η / 8) (by linarith [show 0 < ε ^ 2 * η by positivity])
  obtain ⟨j2, hj2⟩ := eventually_atTop.mp hev_g
  refine ⟨max (max j1 j2) (Nat.ceil (16 / (ε ^ 2 * η)) + 1), fun j hj => ?_⟩
  dsimp only; set l := 2 * j + 1
  have hbm := block_mag_tail_gibbs (torState l β) (torHam l)
    (torState_isHermitian l β) (torState_pos l β) (torState_trace l hβ.le)
    (torHam_isHermitian l) (hcomm_M l) (hcomm_Lsq l) (hcomm_Lp l) (hcomm_Lm l)
    (spinHam_comm_magMat _) (hH_Lsq l) (hH_Lp l) (hH_Lm l)
    (η := η) (δ := δ) hβ (by norm_num : (0 : ℝ) < 1) hδ_pos
  set p : Fin (Fintype.card (Tor l) + 1) → ℝ := fun k => (spinQ (Tor l) k * torState l β).trace
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  have hkv_le : ∀ k : Fin (Fintype.card (Tor l) + 1), (k.val : ℝ) ≤ (Vol l : ℝ) := fun k =>
    calc (k.val : ℝ) ≤ (Fintype.card (Tor l) : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
      _ = (Vol l : ℝ) := by rw [card_tor]
  have hup : ∑ k ∈ univ.filter (fun k : Fin (Fintype.card (Tor l) + 1) =>
      η + δ < (k.val : ℝ) / (Vol l : ℝ)), p k < α := by
    have heq : (univ.filter fun k : Fin (Fintype.card (Tor l) + 1) => η + δ < (k.val : ℝ) / (Vol l : ℝ)) =
        univ.filter fun k : Fin (Fintype.card (Tor l) + 1) => (Vol l : ℝ) * (η + δ) < (k.val : ℝ) := by
      ext k; simp [lt_div_iff₀ hVpos, mul_comm]
    rw [heq]; exact hj1 j (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hj)
  have hlo_sq : η ^ 2 - ε ^ 2 * η / 8 ≤ ∑ k, ((k.val : ℝ) / (Vol l : ℝ)) ^ 2 * p k + 2 / (Vol l : ℝ) := by
    have h2 := hj2 j (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hj)
    have h4L : (4 / (Vol l : ℝ) ^ 2) * (Lsq (Tor l) * torState l β).trace =
        ∑ k, ((k.val : ℝ) / (Vol l : ℝ)) ^ 2 * p k +
        (2 / (Vol l : ℝ)) * ∑ k, ((k.val : ℝ) / (Vol l : ℝ)) * p k := by
      rw [hbm.2.2.2.1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by field_simp
    have hY1 : ∑ k, ((k.val : ℝ) / (Vol l : ℝ)) * p k ≤ 1 := by
      calc ∑ k, ((k.val : ℝ) / (Vol l : ℝ)) * p k
          ≤ ∑ k, (1 : ℝ) * p k := Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_right ((div_le_one hVpos).mpr (hkv_le k)) (hbm.1 k)
        _ = 1 := by simp [hbm.2.1]
    rw [Matrix.trace_mul_comm] at h4L
    linarith [mul_le_mul_of_nonneg_left hY1 (by positivity : (0 : ℝ) ≤ 2 / (Vol l : ℝ))]
  have h2V : 2 / (Vol l : ℝ) ≤ ε ^ 2 * η / 8 := by
    have h1 : 16 / (ε ^ 2 * η) ≤ (Vol l : ℝ) := by
      have ha : Nat.ceil (16 / (ε ^ 2 * η)) + 1 ≤ j := le_trans (le_max_right _ _) hj
      have hb := Nat.le_ceil (16 / (ε ^ 2 * η))
      have hc : (Nat.ceil (16 / (ε ^ 2 * η)) : ℝ) + 1 ≤ j := by exact_mod_cast ha
      have hd : (j : ℝ) ≤ (Vol l : ℝ) := by unfold Vol l; push_cast; nlinarith [sq_nonneg (j : ℝ)]
      linarith
    rw [div_le_iff₀ hVpos]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < ε ^ 2 * η)).mp h1
    linarith
  set Ahi := univ.filter fun k : Fin (Fintype.card (Tor l) + 1) => η + δ < (k.val : ℝ) / (Vol l : ℝ)
  set Alo := univ.filter fun k : Fin (Fintype.card (Tor l) + 1) => (k.val : ℝ) / (Vol l : ℝ) < η - ε
  have hlo_prob : ∑ k ∈ Alo, p k < ε / 2 := by
    have hbound : ∑ k, (((k.val : ℝ) / (Vol l : ℝ)) ^ 2 - η ^ 2) * p k ≤
        -(ε * η) * (∑ k ∈ Alo, p k) + 2 * δ + ∑ k ∈ Ahi, p k := by
      rw [Finset.mul_sum]
      have hpt : ∀ k : Fin (Fintype.card (Tor l) + 1),
          (((k.val : ℝ) / (Vol l : ℝ)) ^ 2 - η ^ 2) * p k ≤
          (if k ∈ Alo then -(ε * η) * p k else 0) + 2 * δ * p k +
          (if k ∈ Ahi then p k else 0) := fun k => by
        set y := (k.val : ℝ) / (Vol l : ℝ)
        have hy0 : 0 ≤ y := div_nonneg (Nat.cast_nonneg _) hVpos.le
        have hy1 : y ≤ 1 := (div_le_one hVpos).mpr (hkv_le k)
        by_cases h1 : k ∈ Alo
        · have hlt : y < η - ε := (mem_filter.mp h1).2
          have h2 : k ∉ Ahi := fun h => by have := (mem_filter.mp h).2; linarith
          simp only [h1, h2, ite_true, ite_false, add_zero]
          have hsq : y ^ 2 - η ^ 2 ≤ -(ε * η) := by
            have hdiff : y - η < -ε := by linarith
            have hsum : η ≤ y + η := by linarith
            nlinarith
          nlinarith [hbm.1 k, hδ_pos]
        · by_cases h2 : k ∈ Ahi
          · simp only [h1, h2, ite_false, ite_true, zero_add]
            have hsq : y ^ 2 - η ^ 2 ≤ 1 := by nlinarith [hy0, hy1, hη_pos]
            nlinarith [hbm.1 k, hδ_pos]
          · simp only [h1, h2, ite_false, zero_add, add_zero]
            have hle : y ≤ η + δ := by
              by_contra hgt; push Not at hgt; exact h2 (mem_filter.mpr ⟨mem_univ k, hgt⟩)
            have hsq : y ^ 2 - η ^ 2 ≤ 2 * δ := by
              rw [show y ^ 2 - η ^ 2 = (y - η) * (y + η) by ring]; nlinarith [hη_le1, hy0, hy1]
            nlinarith [hbm.1 k]
      calc _ ≤ ∑ k, ((if k ∈ Alo then -(ε * η) * p k else 0) + 2 * δ * p k +
              (if k ∈ Ahi then p k else 0)) := Finset.sum_le_sum fun k _ => hpt k
        _ = (∑ k ∈ Alo, -(ε * η) * p k) + 2 * δ * (∑ k, p k) + ∑ k ∈ Ahi, p k := by
            simp_rw [Finset.sum_add_distrib, ← Finset.sum_filter,
              Finset.filter_mem_eq_inter, Finset.univ_inter]
            congr 1; congr 1; rw [← Finset.mul_sum]
        _ = _ := by
            rw [hbm.2.1, mul_one, ← Finset.mul_sum]
    have hsub : ∑ k, (((k.val : ℝ) / (Vol l : ℝ)) ^ 2 - η ^ 2) * p k =
        (∑ k, ((k.val : ℝ) / (Vol l : ℝ)) ^ 2 * p k) - η ^ 2 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hbm.2.1, mul_one]
    rw [hsub] at hbound
    have hδ_le : 2 * δ ≤ ε ^ 2 * η / 8 := by linarith [min_le_right (ε / 4) (ε ^ 2 * η / 16)]
    have hα_le : α ≤ ε ^ 2 * η / 8 := min_le_right _ _
    have hlo_sq' : η ^ 2 - ε ^ 2 * η / 4 ≤ ∑ k, ((k.val : ℝ) / (Vol l : ℝ)) ^ 2 * p k := by linarith
    have hgt : ε * η * (∑ k ∈ Alo, p k) < ε * η * (ε / 2) := by
      have : ∑ k ∈ Ahi, p k < ε ^ 2 * η / 8 := lt_of_lt_of_le hup hα_le
      nlinarith
    exact lt_of_mul_lt_mul_left hgt (by positivity)
  have hsub_err : univ.filter (fun k : Fin (Fintype.card (Tor l) + 1) =>
      ε < |(k.val : ℝ) / (Vol l : ℝ) - η|) ⊆ Alo ∪ Ahi := fun k hk => by
    rw [mem_union]; rcases lt_abs.mp (mem_filter.mp hk).2 with h1 | h2
    · right; exact mem_filter.mpr ⟨mem_univ k, by linarith [min_le_left (ε / 4) (ε ^ 2 * η / 16)]⟩
    · left; exact mem_filter.mpr ⟨mem_univ k, by linarith⟩
  calc _ ≤ ∑ k ∈ Alo ∪ Ahi, p k := Finset.sum_le_sum_of_subset_of_nonneg hsub_err fun k _ _ => hbm.1 k
    _ ≤ (∑ k ∈ Alo, p k) + ∑ k ∈ Ahi, p k := by
        have hu := Finset.sum_union_inter (s₁ := Alo) (s₂ := Ahi) (f := p)
        have hi : 0 ≤ ∑ k ∈ Alo ∩ Ahi, p k := Finset.sum_nonneg fun k _ => hbm.1 k
        linarith
    _ < ε / 2 + ε / 2 := add_lt_add hlo_prob (lt_of_lt_of_le hup (min_le_left _ _))
    _ = ε := by ring

private lemma gsc_lip (t : ℕ) (x z : ℝ) (hx0 : 0 ≤ x) (hx3 : x ≤ 3) (hz0 : 0 ≤ z) (hz3 : z ≤ 3) :
    |x ^ t - z ^ t| ≤ (t : ℝ) * (3 : ℝ) ^ t * |x - z| := by
  induction t with
  | zero => simp
  | succ t iht =>
    have hf : x ^ (t + 1) - z ^ (t + 1) = x * (x ^ t - z ^ t) + z ^ t * (x - z) := by ring
    rw [hf]
    calc _ ≤ |x| * |x ^ t - z ^ t| + |z| ^ t * |x - z| := by
          simpa [abs_mul, abs_pow] using abs_add_le (x * (x ^ t - z ^ t)) (z ^ t * (x - z))
      _ ≤ 3 * ((t : ℝ) * (3 : ℝ) ^ t * |x - z|) + (3 : ℝ) ^ t * |x - z| := add_le_add (mul_le_mul (by rwa [abs_of_nonneg hx0]) iht (abs_nonneg _) (by norm_num))
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (by rwa [abs_of_nonneg hz0]) t) (abs_nonneg _))
      _ ≤ ((t + 1 : ℕ) : ℝ) * (3 : ℝ) ^ (t + 1) * |x - z| := by
          rw [pow_succ]; push_cast; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) t, abs_nonneg (x - z)]

private lemma gsc_moment_pt {t : ℕ} {η δ V kv pk : ℝ}
    (hη_pos : 0 < η) (hη_le1 : η ≤ 1) (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hVpos : 0 < V) (hkv0 : 0 ≤ kv) (hkv_le : kv ≤ V) (h2V : 2 / V ≤ δ) (hpk : 0 ≤ pk) :
    |((kv * (kv + 2)) / V ^ 2) ^ t - η ^ (2 * t)| * pk ≤
      (4 * (t : ℝ) * (3 : ℝ) ^ t * δ) * pk +
        (if δ < |kv / V - η| then (3 : ℝ) ^ t * pk else 0) := by
  set y := kv / V
  have hy0 : 0 ≤ y := div_nonneg hkv0 hVpos.le
  have hy1 : y ≤ 1 := (div_le_one hVpos).mpr hkv_le
  have hx_eq : (kv * (kv + 2)) / V ^ 2 = y ^ 2 + 2 * y / V := by
    dsimp only [y]; field_simp
  have hx0 : 0 ≤ y ^ 2 + 2 * y / V := by positivity
  have hx3 : y ^ 2 + 2 * y / V ≤ 3 := by
    have h1 : 2 * y / V ≤ 2 / V := div_le_div_of_nonneg_right (by linarith) hVpos.le
    have hy2 : y ^ 2 ≤ 1 := by nlinarith
    linarith
  have hη2_3 : η ^ 2 ≤ 3 := by nlinarith [hη_pos, hη_le1]
  rw [hx_eq, show η ^ (2 * t) = (η ^ 2) ^ t by rw [← pow_mul]]
  by_cases hk : δ < |y - η|
  · simp only [hk, ite_true]
    have h1 : (y ^ 2 + 2 * y / V) ^ t ≤ (3 : ℝ) ^ t := pow_le_pow_left₀ hx0 hx3 t
    have h2 : (η ^ 2) ^ t ≤ (3 : ℝ) ^ t := pow_le_pow_left₀ (sq_nonneg η) hη2_3 t
    have habs : |(y ^ 2 + 2 * y / V) ^ t - (η ^ 2) ^ t| ≤ (3 : ℝ) ^ t :=
      abs_le.mpr ⟨by linarith [pow_nonneg hx0 t], by linarith [pow_nonneg (sq_nonneg η) t]⟩
    calc |(y ^ 2 + 2 * y / V) ^ t - (η ^ 2) ^ t| * pk
        ≤ (3 : ℝ) ^ t * pk := mul_le_mul_of_nonneg_right habs hpk
      _ ≤ (4 * (t : ℝ) * (3 : ℝ) ^ t * δ) * pk + (3 : ℝ) ^ t * pk :=
          le_add_of_nonneg_left (mul_nonneg (by positivity) hpk)
  · simp only [hk, ite_false, add_zero]
    have hyη : |y - η| ≤ δ := le_of_not_gt hk
    have hdx : |(y ^ 2 + 2 * y / V) - η ^ 2| ≤ 4 * δ := by
      have h1 : |y ^ 2 - η ^ 2| ≤ 2 * δ := by
        rw [show y ^ 2 - η ^ 2 = (y - η) * (y + η) by ring, abs_mul,
          abs_of_nonneg (show 0 ≤ y + η by linarith)]
        have hsum : y + η ≤ 2 := by linarith
        calc |y - η| * (y + η) ≤ δ * 2 := mul_le_mul hyη hsum (by linarith) hδ_pos.le
          _ = 2 * δ := mul_comm _ _
      have h2 : |2 * y / V| ≤ 2 * δ := by
        rw [abs_of_nonneg (by positivity)]
        have : 2 * y / V ≤ 2 / V := div_le_div_of_nonneg_right (by linarith) hVpos.le
        linarith
      have htri := abs_add_le (y ^ 2 - η ^ 2) (2 * y / V)
      rw [show (y ^ 2 - η ^ 2) + 2 * y / V = (y ^ 2 + 2 * y / V) - η ^ 2 by ring] at htri
      linarith
    have hl := gsc_lip t (y ^ 2 + 2 * y / V) (η ^ 2) hx0 hx3 (sq_nonneg η) hη2_3
    exact mul_le_mul_of_nonneg_right (by nlinarith [show 0 ≤ (t : ℝ) * (3 : ℝ) ^ t by positivity]) hpk

private lemma gsc_moment {β m : ℝ} (hβ : 0 < β) (hm : mag β m) (hm_pos : 0 < m)
    (hsat : Tendsto (fun j : ℕ => av (2 * j + 1) β 0
      (fun σ => (∑ x : Tor (2 * j + 1), (len σ x : ℝ)) / (Vol (2 * j + 1) : ℝ) ^ 2))
      atTop (nhds ((2 * m) ^ 2 / 3))) (t : ℕ) :
    Tendsto (fun j : ℕ =>
      (torState (2 * j + 1) β * (((4 / (Vol (2 * j + 1) : ℝ) ^ 2 : ℝ) • Lsq (Tor (2 * j + 1))) ^ t)).trace)
      atTop (nhds ((2 * m) ^ (2 * t))) := by
  set η := 2 * m
  have hη_pos : 0 < η := by positivity
  have hη_le1 : η ≤ 1 := eta_le_one hβ hm
  obtain ⟨hcomm_Lp, hcomm_Lm, hcomm_Lsq, hcomm_M, hH_Lp, hH_Lm, hH_Lsq⟩ := gsc_comm_all hβ
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := min (ε / (8 * ((t : ℝ) * (3 : ℝ) ^ t + 1))) (min (1 / 2) (ε / (2 * (3 : ℝ) ^ t + 1)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hδ_half : δ ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  obtain ⟨j1, hj1⟩ := gsc_conc hβ hm hm_pos hsat δ hδ_pos
  refine ⟨max j1 (Nat.ceil (2 / δ) + 1), fun j hj => ?_⟩
  set l := 2 * j + 1
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  have hkv_le : ∀ k : Fin (Fintype.card (Tor l) + 1), (k.val : ℝ) ≤ (Vol l : ℝ) := fun k =>
    calc (k.val : ℝ) ≤ (Fintype.card (Tor l) : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
      _ = (Vol l : ℝ) := by rw [card_tor]
  have h2V : 2 / (Vol l : ℝ) ≤ δ := by
    have ha : Nat.ceil (2 / δ) + 1 ≤ j := le_trans (le_max_right _ _) hj
    have hb := Nat.le_ceil (2 / δ)
    have hc : (Nat.ceil (2 / δ) : ℝ) + 1 ≤ j := by exact_mod_cast ha
    have hd : (j : ℝ) ≤ (Vol l : ℝ) := by unfold Vol l; push_cast; nlinarith [sq_nonneg (j : ℝ)]
    rw [div_le_iff₀ hVpos]; have := (div_le_iff₀ hδ_pos).mp (show 2 / δ ≤ Vol l by linarith); linarith
  have hpow : (((4 / (Vol l : ℝ) ^ 2 : ℝ) • Lsq (Tor l)) ^ t) =
      ∑ k : Fin (Fintype.card (Tor l) + 1),
        (((k.val : ℝ) * (k.val + 2)) / (Vol l : ℝ) ^ 2) ^ t • spinQ (Tor l) k := by
    have hmul : ∀ (s : ℕ) (k : Fin (Fintype.card (Tor l) + 1)),
        (((4 / (Vol l : ℝ) ^ 2 : ℝ) • Lsq (Tor l)) ^ s) * spinQ (Tor l) k =
        (((k.val : ℝ) * (k.val + 2)) / (Vol l : ℝ) ^ 2) ^ s • spinQ (Tor l) k := fun s k => by
      induction s with
      | zero => simp
      | succ s ih =>
        rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, Matrix.smul_mul, Lsq_mul_spinQ,
          smul_smul, smul_smul, pow_succ']; congr 1; ring
    calc _ = _ * ∑ k, spinQ (Tor l) k := by rw [spinQ_sum, mul_one]
      _ = ∑ k, _ * spinQ (Tor l) k := Finset.mul_sum _ _ _
      _ = _ := Finset.sum_congr rfl fun k _ => hmul t k
  have hbm := block_mag_tail_gibbs (torState l β) (torHam l)
    (torState_isHermitian l β) (torState_pos l β) (torState_trace l hβ.le)
    (torHam_isHermitian l) (hcomm_M l) (hcomm_Lsq l) (hcomm_Lp l) (hcomm_Lm l)
    (spinHam_comm_magMat _) (hH_Lsq l) (hH_Lp l) (hH_Lm l)
    (η := η) (δ := δ) hβ (by norm_num : (0 : ℝ) < 1) hδ_pos
  set p : Fin (Fintype.card (Tor l) + 1) → ℝ := fun k => (spinQ (Tor l) k * torState l β).trace
  rw [Real.dist_eq, hpow, Finset.mul_sum, Matrix.trace_sum]
  have hsum_eq : ∑ k, (torState l β * ((((k.val : ℝ) * (k.val + 2)) / (Vol l : ℝ) ^ 2) ^ t • spinQ (Tor l) k)).trace - η ^ (2 * t) =
      ∑ k, ((((k.val : ℝ) * (k.val + 2)) / (Vol l : ℝ) ^ 2) ^ t - η ^ (2 * t)) * p k := by
    trans (∑ k, (((k.val : ℝ) * (k.val + 2)) / (Vol l : ℝ) ^ 2) ^ t * p k) - η ^ (2 * t)
    · congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm]
    · simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hbm.2.1, mul_one]
  rw [hsum_eq]
  set Bbad := univ.filter fun k : Fin (Fintype.card (Tor l) + 1) => δ < |(k.val : ℝ) / (Vol l : ℝ) - η|
  calc |∑ k, _| ≤ ∑ k, |((((k.val : ℝ) * (k.val + 2)) / (Vol l : ℝ) ^ 2) ^ t - η ^ (2 * t)) * p k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k, |(((k.val : ℝ) * (k.val + 2)) / (Vol l : ℝ) ^ 2) ^ t - η ^ (2 * t)| * p k :=
        Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_of_nonneg (hbm.1 k)]
    _ ≤ (4 * (t : ℝ) * (3 : ℝ) ^ t * δ) + (3 : ℝ) ^ t * ∑ k ∈ Bbad, p k := by
        have hs := Finset.sum_le_sum fun k (_ : k ∈ univ) =>
          gsc_moment_pt (t := t) hη_pos hη_le1 hδ_pos hδ_half hVpos (Nat.cast_nonneg _) (hkv_le k) h2V (hbm.1 k)
        simp_rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum] at hs
        rw [hbm.2.1, mul_one] at hs
        exact hs
    _ < ε / 2 + ε / 2 := by
        have hbad : ∑ k ∈ Bbad, p k < δ := hj1 j (le_trans (le_max_left _ _) hj)
        have h1 : δ ≤ ε / (8 * ((t : ℝ) * (3 : ℝ) ^ t + 1)) := min_le_left _ _
        have h2 : δ ≤ ε / (2 * (3 : ℝ) ^ t + 1) := le_trans (min_le_right _ _) (min_le_right _ _)
        have hm1 : 4 * (t : ℝ) * (3 : ℝ) ^ t * δ < ε / 2 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * ((t : ℝ) * (3 : ℝ) ^ t + 1))).mp h1
          nlinarith [hδ_pos]
        have hm2 : (3 : ℝ) ^ t * ∑ k ∈ Bbad, p k < ε / 2 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (3 : ℝ) ^ t + 1)).mp h2
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) t]
        linarith
    _ = ε := by ring

/-- Global total-spin quantum number `k / Vol l` concentrates around `η = 2 * m`. -/
lemma global_spin_conc {β m : ℝ} (hβ : 0 < β) (hm : mag β m) (hm_pos : 0 < m)
    (hsat : Tendsto (fun j : ℕ => av (2 * j + 1) β 0
      (fun σ => (∑ x : Tor (2 * j + 1), (len σ x : ℝ)) / (Vol (2 * j + 1) : ℝ) ^ 2))
      atTop (nhds ((2 * m) ^ 2 / 3))) :
    let η := 2 * m
    (∀ ε : ℝ, 0 < ε → ∃ j₀ : ℕ, ∀ j ≥ j₀,
      let l := 2 * j + 1
      (∑ k ∈ univ.filter (fun k : Fin (Fintype.card (Tor l) + 1) =>
        ε < |(k.val : ℝ) / (Vol l : ℝ) - η|),
        (spinQ (Tor l) k * torState l β).trace) < ε) ∧
    (∀ t : ℕ, Tendsto (fun j : ℕ =>
      (torState (2 * j + 1) β * (((4 / (Vol (2 * j + 1) : ℝ) ^ 2 : ℝ) • Lsq (Tor (2 * j + 1))) ^ t)).trace)
      atTop (nhds (η ^ (2 * t)))) :=
  ⟨fun ε hε => gsc_conc hβ hm hm_pos hsat ε hε, fun t => gsc_moment hβ hm hm_pos hsat t⟩

end ColorUnif

end FerroODCM
end
