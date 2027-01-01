import Conjectures.EdgePublic.GeoSmoothSlowFieldLocalEnergyDecay.ArcGaugeAndCollar

noncomputable section

theorem Conjectures.EdgePublic.GeoSmoothSlowFieldLocalEnergyDecay : (by
  classical
  exact (let Field := (ℂ → ℂ) × (ℂ → ℝ) × (ℂ → ℝ)
let dx := fun (f : ℂ → ℝ) (z : ℂ) => deriv (fun t : ℝ => f (z+(t:ℂ))) 0
let dy := fun (f : ℂ → ℝ) (z : ℂ) => deriv (fun t : ℝ => f (z+Complex.I*(t:ℂ))) 0
let B := fun (U : Field) z => dx U.2.2 z-dy U.2.1 z
let X := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => U.1 (z+(t:ℂ))) 0-Complex.I*(U.2.1 z:ℂ)*U.1 z
let Y := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => U.1 (z+Complex.I*(t:ℂ))) 0-Complex.I*(U.2.2 z:ℂ)*U.1 z
let ok := fun U : Field => ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) U.1 ∧ ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) U.2.1 ∧ ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) U.2.2
let trunc := fun (U : Field) (z : ℂ) => if ‖U.1 z‖ ≤ 1 then U.1 z else U.1 z / (‖U.1 z‖:ℂ)
let dxT := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => trunc U (z+(t:ℂ))) 0-Complex.I*(U.2.1 z:ℂ)*trunc U z
let dyT := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => trunc U (z+Complex.I*(t:ℂ))) 0-Complex.I*(U.2.2 z:ℂ)*trunc U z
let dens := fun (ell : ℝ) (U : Field) (z : ℂ) => (‖X U z‖^2+‖Y U z‖^2+B U z^2+ell*(1-‖U.1 z‖^2)^2/4)/2
let en := fun ell U => ∫ z : ℂ, dens ell U z
let degreeDensity := fun (U : Field) (z : ℂ) => (B U z*(1-‖trunc U z‖^2)+2*Complex.im (starRingEnd ℂ (dxT U z)*dyT U z))/(2*Real.pi)
let deg := fun U => ∫ z : ℂ, degreeDensity U z

let core := fun (U : Field) => ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → ‖U.1 z‖ = 1 ∧ X U z = 0 ∧ Y U z = 0 ∧ B U z = 0
let beta := fun (s : ℝ) => sInf {q : ℝ | ∃ m : ℤ, 0 < m ∧ ∃ U : Field, ok U ∧ core U ∧ deg U = (m:ℝ) ∧ q = en s U/(2*Real.pi*(m:ℝ))}
let gibbs := fun (s : ℝ) (h : ℂ → ℝ) (z : ℂ) (r : ℝ) (U : Field) =>
 ∫ w in Metric.ball z r, dens s U w-h w*B U w
let outside := fun (z : ℂ) (r : ℝ) (U V : Field) =>
 ∃ (t : ℝ) (g : ℂ → ℂ), 0 < t ∧ t < r ∧
 ContDiffOn ℝ ⊤ g {w | t < dist w z} ∧ ∀ w : ℂ, t < dist w z →
 ‖g w‖ = 1 ∧ V.1 w = g w*U.1 w ∧
 V.2.1 w = U.2.1 w + (starRingEnd ℂ (g w)*deriv (fun a : ℝ => g (w+(a:ℂ))) 0).im ∧
 V.2.2 w = U.2.2 w + (starRingEnd ℂ (g w)*deriv (fun a : ℝ => g (w+Complex.I*(a:ℂ))) 0).im
let localMin := fun (s : ℝ) (h : ℂ → ℝ) (U : Field) => ∀ (z : ℂ) (r : ℝ) (V : Field),
 0 < r → ok V → outside z r U V → gibbs s h z r U ≤ gibbs s h z r V
∀ s : ℝ, 1 ≤ s → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ R : ℝ, 40 ≤ R → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ x : ℂ, ∀ h : ℂ → ℝ, ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) h → ∀ h₀ : ℝ, |h₀| ≤ (1-δ)*beta s →
 (∀ z : ℂ, dist z x ≤ R → |h z-h₀| ≤ δ/8) →
 (∀ z : ℂ, dist z x ≤ R → Real.sqrt ((dx h z)^2+(dy h z)^2) ≤ ε) →
 ∀ U : Field, ok U → localMin s h U →
 (∫ z in Metric.ball x 2, dens s U z) ≤ C*(R^2*Real.exp (-c*δ*R)+ε^2*(δ⁻¹)*(δ⁻¹)*(δ⁻¹)*(δ⁻¹)))) := by
  dsimp only
  intro s hs
  obtain ⟨C_loc, hC_loc, hloc⟩ := GeoSlowDecay.local_energy_quadratic_bound hs (by linarith [GeoSlowDecay.beta_nonneg hs] : 0 ≤ GeoSlowDecay.beta s + 1)
  obtain ⟨C_col, hC_col, hcol⟩ := GeoSlowDecay.exists_good_collar_step hs
  let c : ℝ := 1 / (12 * C_col + 1)
  have hc_pos : 0 < c := by positivity
  have hc_lt1 : c < 1 := by dsimp [c]; rw [div_lt_one (by linarith)]; linarith
  let B_const : ℝ := 4 * ((68 * Real.pi) / (6 * C_col))
  let C : ℝ := max (C_loc * Real.exp (17 * c)) (68 * B_const / c ^ 3)
  refine ⟨C, c, by positivity, hc_pos, fun R hR δ hδ0 hδ1 ε hε0 hε1 x h hh h₀ hh₀ hh_osc hh_grad U hok hmin => ?_⟩
  have hHbd : ∀ z : ℂ, dist z x ≤ R → |h z| ≤ GeoSlowDecay.beta s + 1 := fun z hz => by
    have h1 := hh_osc z hz
    have h2 := abs_sub_abs_le_abs_sub (h z) h₀
    have h3 : |h₀| ≤ GeoSlowDecay.beta s := hh₀.trans (mul_le_of_le_one_left (GeoSlowDecay.beta_nonneg hs) (by linarith))
    linarith
  let F : ℕ → ℝ := fun j => ∫ z in Metric.ball x (4 + (j : ℝ)), GeoSlowDecay.dens s U z
  let K : ℕ := ⌊R - 12⌋₊ - 4
  have hR12 : (28 : ℝ) ≤ R - 12 := by linarith
  have hfl_ge : 28 ≤ ⌊R - 12⌋₊ := Nat.le_floor hR12
  have hfl_le : (⌊R - 12⌋₊ : ℝ) ≤ R - 12 := Nat.floor_le (by linarith)
  have hfl_gt : R - 13 < (⌊R - 12⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (R - 12)]
  have hK_eq : 4 + (K : ℝ) = (⌊R - 12⌋₊ : ℝ) := by exact_mod_cast (by dsimp [K]; omega : 4 + K = ⌊R - 12⌋₊)
  have ha0 : 0 < c * δ := mul_pos hc_pos hδ0
  have ha1 : c * δ < 1 := by nlinarith
  have hstep : ∀ j < K, F j ≤ (1 - c * δ) * F (j + 1) + B_const * δ⁻¹ * ε ^ 2 * (3 + (j : ℝ)) ^ 2 := by
    intro j hj
    have ht4 : (4 : ℝ) ≤ 4 + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have htR : (4 + (j : ℝ)) + 1 ≤ R := by
      have : (j : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hj
      linarith [hK_eq, hfl_le]
    obtain ⟨ρ, hρ1, hρ2, hJ⟩ := hcol hR hδ0 hδ1 hε0 hε1 hh hok hmin ht4 htR
    have hdv := GeoSlowDecay.dv3_step_of_collar hs hδ0 hδ1 hε0 hh hh₀ hh_osc hh_grad hok hmin ht4 htR hρ1 hρ2 hC_col hJ
    have h4j1 : (4 + (j : ℝ)) + 1 = 4 + ((j + 1 : ℕ) : ℝ) := by push_cast; ring
    dsimp [F]
    rw [h4j1] at hdv
    have hB_nn : 0 ≤ ((68 * Real.pi) / (6 * C_col)) * δ⁻¹ * ε ^ 2 := by positivity
    have hsq_le : (4 + ((j + 1 : ℕ) : ℝ)) ^ 2 ≤ 4 * (3 + (j : ℝ)) ^ 2 := by push_cast; nlinarith
    calc (∫ z in Metric.ball x (4 + (j : ℝ)), GeoSlowDecay.dens s U z)
        ≤ (1 - c * δ) * (∫ z in Metric.ball x (4 + ((j + 1 : ℕ) : ℝ)), GeoSlowDecay.dens s U z) +
          ((68 * Real.pi) / (6 * C_col)) * δ⁻¹ * ε ^ 2 * (4 + ((j + 1 : ℕ) : ℝ)) ^ 2 := hdv
      _ ≤ (1 - c * δ) * (∫ z in Metric.ball x (4 + ((j + 1 : ℕ) : ℝ)), GeoSlowDecay.dens s U z) +
          ((68 * Real.pi) / (6 * C_col)) * δ⁻¹ * ε ^ 2 * (4 * (3 + (j : ℝ)) ^ 2) :=
          by linarith only [mul_le_mul_of_nonneg_left hsq_le hB_nn]
      _ = (1 - c * δ) * (∫ z in Metric.ball x (4 + ((j + 1 : ℕ) : ℝ)), GeoSlowDecay.dens s U z) +
          B_const * δ⁻¹ * ε ^ 2 * (3 + (j : ℝ)) ^ 2 := by dsimp [B_const]; ring
  have hFK : F K ≤ C_loc * R ^ 2 := by
    have hsub : Metric.ball x (4 + (K : ℝ)) ⊆ Metric.ball x (R - 10) := Metric.ball_subset_ball (by linarith [hK_eq, hfl_le])
    exact (MeasureTheory.setIntegral_mono_set
      (GeoSlowDecay.int_on_ball (GeoSlowDecay.dens_cont hok) x (R - 10))
      (Filter.Eventually.of_forall fun z => GeoSlowDecay.dens_nonneg (by linarith) U z)
      (Filter.Eventually.of_forall fun _ hz => hsub hz)).trans (hloc R hR x h hh hHbd U hok hmin)
  have hstepG : ∀ j : ℕ, j < K → (fun n => F (n - 2)) (2 + j) ≤
      (1 - c * δ) * (fun n => F (n - 2)) (2 + j + 1) + B_const * δ⁻¹ * ε ^ 2 * (3 + (j : ℝ)) ^ 2 :=
    fun j hj => by simpa only [Nat.add_sub_cancel_left, show 2 + j + 1 - 2 = j + 1 by omega] using hstep j hj
  have hind : F 0 ≤ (1 - c * δ) ^ K * F K + (B_const * δ⁻¹ * ε ^ 2) * (68 / (c * δ) ^ 3) := by
    simpa only [Nat.sub_self, Nat.add_sub_cancel_left] using
      GeoSlowDecay.decay_induction (F := fun n => F (n - 2)) ha0 ha1 (by positivity : 0 ≤ B_const * δ⁻¹ * ε ^ 2) hstepG
  have hF2_le : (∫ z in Metric.ball x 2, GeoSlowDecay.dens s U z) ≤ F 0 := by
    dsimp [F]; simp only [Nat.cast_zero, add_zero]
    exact MeasureTheory.setIntegral_mono_set
      (GeoSlowDecay.int_on_ball (GeoSlowDecay.dens_cont hok) x 4)
      (Filter.Eventually.of_forall fun z => GeoSlowDecay.dens_nonneg (by linarith) U z)
      (Filter.Eventually.of_forall fun _ hz => Metric.ball_subset_ball (by norm_num) hz)
  have hexp_le : (1 - c * δ) ^ K ≤ Real.exp (17 * c) * Real.exp (-c * δ * R) := by
    have h1 : (1 - c * δ) ^ K ≤ Real.exp (-(c * δ) * (K : ℝ)) := by
      calc (1 - c * δ) ^ K ≤ (Real.exp (-(c * δ))) ^ K :=
              pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(c * δ))]) K
        _ = Real.exp (-(c * δ) * (K : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    have hK_ge : R - 17 ≤ (K : ℝ) := by linarith [hK_eq, hfl_gt]
    calc (1 - c * δ) ^ K ≤ Real.exp (-(c * δ) * (K : ℝ)) := h1
      _ ≤ Real.exp (-(c * δ) * (R - 17)) := Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp (17 * c * δ) * Real.exp (-c * δ * R) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (17 * c) * Real.exp (-c * δ * R) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le
  have hterm1 : (1 - c * δ) ^ K * F K ≤ C * (R ^ 2 * Real.exp (-c * δ * R)) := by
    have hF_nn : 0 ≤ F K := MeasureTheory.setIntegral_nonneg measurableSet_ball
      fun z _ => GeoSlowDecay.dens_nonneg (by linarith) U z
    calc (1 - c * δ) ^ K * F K
        ≤ (Real.exp (17 * c) * Real.exp (-c * δ * R)) * (C_loc * R ^ 2) :=
          mul_le_mul hexp_le hFK hF_nn (by positivity)
      _ = (C_loc * Real.exp (17 * c)) * (R ^ 2 * Real.exp (-c * δ * R)) := by ring
      _ ≤ C * (R ^ 2 * Real.exp (-c * δ * R)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hterm2 : (B_const * δ⁻¹ * ε ^ 2) * (68 / (c * δ) ^ 3) ≤
      C * (ε ^ 2 * δ⁻¹ * δ⁻¹ * δ⁻¹ * δ⁻¹) := by
    calc (B_const * δ⁻¹ * ε ^ 2) * (68 / (c * δ) ^ 3)
        = (68 * B_const / c ^ 3) * (ε ^ 2 * δ⁻¹ * δ⁻¹ * δ⁻¹ * δ⁻¹) := by
          field_simp [hδ0.ne', hc_pos.ne']
      _ ≤ C * (ε ^ 2 * δ⁻¹ * δ⁻¹ * δ⁻¹ * δ⁻¹) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  calc (∫ z in Metric.ball x 2, GeoSlowDecay.dens s U z)
      ≤ F 0 := hF2_le
    _ ≤ (1 - c * δ) ^ K * F K + (B_const * δ⁻¹ * ε ^ 2) * (68 / (c * δ) ^ 3) := hind
    _ ≤ C * (R ^ 2 * Real.exp (-c * δ * R)) + C * (ε ^ 2 * δ⁻¹ * δ⁻¹ * δ⁻¹ * δ⁻¹) := add_le_add hterm1 hterm2
    _ = C * (R ^ 2 * Real.exp (-c * δ * R) + ε ^ 2 * δ⁻¹ * δ⁻¹ * δ⁻¹ * δ⁻¹) := by ring
