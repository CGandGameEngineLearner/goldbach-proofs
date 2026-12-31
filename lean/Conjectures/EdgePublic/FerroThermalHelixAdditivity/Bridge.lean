import Mathlib
import Conjectures.EdgePublic.FerroSingleDeficitEntropy
import Conjectures.EdgePublic.FerroSpinGapUniformSectors

open scoped BigOperators Real
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy

namespace FerroHelix

noncomputable def Bval (l : ℕ) (t : ℝ) (p : ℕ) : ℝ :=
  t * FerroSpinGap.gap l * (p : ℝ) * (1 - (p : ℝ) / (V (torus l) : ℝ))

noncomputable def xc : ℝ :=
  (2 * Real.pi) ^ (-(3 : ℝ) / 2) * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ ((3 : ℝ) / 2)

lemma xc_pos : 0 < xc := by
  unfold xc
  refine mul_pos (by positivity) ?_
  have hs : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2))
  exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ((0 : ℝ) + 1) ^ ((3 : ℝ) / 2))
    (hs.le_tsum 0 fun j _ => by positivity)

lemma summable_p_series (b : ℝ) (hb : 0 ≤ b) :
    Summable (fun j : ℕ => Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ ((5 : ℝ) / 2)) := by
  have hs : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ ((5 : ℝ) / 2)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 5 / 2))
  refine hs.of_nonneg_of_le (fun _ => by positivity) fun j => ?_
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) j])

lemma pressure_anti {b₁ b₂ : ℝ} (h1 : 0 ≤ b₁) (h12 : b₁ ≤ b₂) :
    pressure b₂ ≤ pressure b₁ := by
  unfold pressure
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (summable_p_series b₂ (le_trans h1 h12)).tsum_le_tsum (fun j => ?_) (summable_p_series b₁ h1)
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

lemma pressure_le_exp_mul {b : ℝ} (hb : 0 ≤ b) :
    pressure b ≤ Real.exp (-b) * pressure 0 := by
  unfold pressure
  rw [← mul_assoc, mul_comm (Real.exp (-b)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← tsum_mul_left]
  refine (summable_p_series b hb).tsum_le_tsum (fun j => ?_) ((summable_p_series 0 le_rfl).mul_left _)
  simp only [neg_zero, zero_mul, Real.exp_zero]
  rw [mul_one_div]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

lemma tendsto_pressure_atTop : Tendsto pressure atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun b => ?_)
    (eventually_ge_atTop (0 : ℝ) |>.mono fun b hb => pressure_le_exp_mul hb) ?_
  · unfold pressure
    exact mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
  · simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const (pressure 0)

lemma entropy_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ entropy x := by
  unfold entropy
  refine Real.sInf_nonneg ?_
  rintro _ ⟨b, hb, rfl⟩
  exact add_nonneg (pressure_pos hb).le (mul_nonneg hb hx)

lemma entropy_le_pressure_zero {x : ℝ} (hx : 0 ≤ x) : entropy x ≤ pressure 0 := by
  simpa using entropy_le hx le_rfl

lemma entropy_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : entropy x ≤ entropy y := by
  unfold entropy
  refine le_csInf ⟨pressure 0 + 0 * y, 0, le_rfl, rfl⟩ ?_
  rintro _ ⟨b, hb, rfl⟩
  refine le_trans (csInf_le ⟨0, ?_⟩ ⟨b, hb, rfl⟩) (by nlinarith)
  rintro _ ⟨c, hc, rfl⟩
  exact add_nonneg (pressure_pos hc).le (mul_nonneg hc hx)

lemma entropy_eq_zero : entropy 0 = 0 :=
  le_antisymm entropy_zero (entropy_nonneg 0 le_rfl)

lemma entropy_eq_pressure_zero {x : ℝ} (hx : xc ≤ x) : entropy x = pressure 0 := by
  have hx0 : 0 ≤ x := xc_pos.le.trans hx
  refine le_antisymm (entropy_le_pressure_zero hx0) ?_
  unfold entropy
  refine le_csInf ⟨pressure 0 + 0 * x, 0, le_rfl, rfl⟩ ?_
  rintro _ ⟨b, hb, rfl⟩
  have hdiff : pressure 0 - pressure b ≤ b * xc := by
    unfold pressure xc
    rw [← mul_sub, ← mul_assoc, mul_comm b, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h0 := summable_p_series 0 le_rfl
    have h1 := summable_p_series b hb
    have h3 : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2))
    rw [← h0.tsum_sub h1, ← tsum_mul_left]
    refine (h0.sub h1).tsum_le_tsum (fun j => ?_) (h3.mul_left b)
    simp only [neg_zero, zero_mul, Real.exp_zero, ← sub_div]
    have hlin : 1 - Real.exp (-b * ((j : ℝ) + 1)) ≤ b * ((j : ℝ) + 1) := by
      linarith [Real.add_one_le_exp (-b * ((j : ℝ) + 1))]
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    calc (1 - Real.exp (-b * ((j : ℝ) + 1))) / ((j : ℝ) + 1) ^ ((5 : ℝ) / 2)
        ≤ (b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ ((5 : ℝ) / 2) :=
          div_le_div_of_nonneg_right hlin (by positivity)
      _ = b * (1 / ((j : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
          have hr : ((j : ℝ) + 1) ^ ((5 : ℝ) / 2) = ((j : ℝ) + 1) * ((j : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
            conv_rhs => enter [1]; rw [← Real.rpow_one ((j : ℝ) + 1)]
            rw [← Real.rpow_add hj]
            norm_num
          rw [hr]; field_simp
  nlinarith

lemma entropy_continuous_at_zero : ContinuousWithinAt entropy (Set.Ici 0) 0 := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨b, hb0, hb⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (tendsto_pressure_atTop.eventually (gt_mem_nhds (show 0 < ε / 2 by linarith)))).exists
  refine ⟨ε / (2 * (b + 1)), by positivity, fun x hx hd => ?_⟩
  have hx0 : 0 ≤ x := hx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0] at hd
  rw [Real.dist_eq, entropy_eq_zero, sub_zero, abs_of_nonneg (entropy_nonneg x hx0)]
  have h1 := entropy_le hx0 hb0
  have h2 : b * x < ε / 2 := by
    calc b * x ≤ (b + 1) * x := by nlinarith
      _ < (b + 1) * (ε / (2 * (b + 1))) := mul_lt_mul_of_pos_left hd (by linarith)
      _ = ε / 2 := by field_simp
  linarith

lemma entropy_continuousOn : ContinuousOn entropy (Set.Ici 0) := by
  intro x hx
  have hx0 : 0 ≤ x := hx
  rcases hx0.eq_or_lt with rfl | hxp
  · exact entropy_continuous_at_zero
  · -- Concave bounded nonnegative function on (0, ∞) is locally Lipschitz!
    -- Elementary bound: for any y ≥ x/2 and b ≥ 0 achieving S(y) ≤ P(b) + b*y,
    --   b * y ≤ P(0) ⇒ b ≤ 2 P(0) / x, so S(z) - S(y) ≤ (2 P(0) / x) * (z - y)!
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let L : ℝ := 4 * pressure 0 / x + 1
    have hL : 0 < L := by have := pressure_pos le_rfl; positivity
    refine ⟨min (x / 2) (ε / L), by positivity, fun y hy hd => ?_⟩
    have hy0 : 0 ≤ y := hy
    rw [Real.dist_eq] at hd
    have hyl : x / 2 ≤ y := by
      have := (abs_lt.mp hd).1; linarith [min_le_left (x / 2) (ε / L)]
    have hstep : ∀ u v : ℝ, x / 2 ≤ u → u ≤ v → entropy v - entropy u ≤ (2 * pressure 0 / x) * (v - u) := by
      intro u v hu huv
      refine le_of_forall_pos_lt_add fun δ hδ => ?_
      have hne : ({z : ℝ | ∃ b : ℝ, 0 ≤ b ∧ z = pressure b + b * u}).Nonempty :=
        ⟨pressure 0 + 0 * u, 0, le_rfl, rfl⟩
      let δ' : ℝ := min (δ / 2) (δ * x / (4 * (v - u + 1)))
      have hδ'_pos : 0 < δ' := lt_min (by linarith) (div_pos (mul_pos hδ hxp) (by linarith))
      obtain ⟨_, ⟨b, hb, rfl⟩, hbu⟩ := exists_lt_of_csInf_lt hne (show entropy u < entropy u + δ' by linarith)
      have hb_bd : b ≤ (2 * pressure 0 + 2 * δ') / x := by
        have h1 : b * u ≤ pressure 0 + δ' := by
          linarith [entropy_le_pressure_zero (by linarith : 0 ≤ u), (pressure_pos hb).le,
            entropy_nonneg u (by linarith)]
        have h2 : b * (x / 2) ≤ b * u := by nlinarith
        rw [le_div_iff₀ hxp]; linarith
      have hv := entropy_le (by linarith : 0 ≤ v) hb
      have h1 : b * (v - u) ≤ ((2 * pressure 0 + 2 * δ') / x) * (v - u) :=
        mul_le_mul_of_nonneg_right hb_bd (sub_nonneg.mpr huv)
      have h2 : (2 * δ' / x) * (v - u) ≤ δ / 2 := by
        have hd : δ' ≤ δ * x / (4 * (v - u + 1)) := min_le_right _ _
        calc (2 * δ' / x) * (v - u)
            ≤ (2 * (δ * x / (4 * (v - u + 1))) / x) * (v - u) := by
                have hvu : 0 ≤ v - u := sub_nonneg.mpr huv
                exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hxp.le) hvu
          _ = (δ / 2) * ((v - u) / (v - u + 1)) := by field_simp; ring
          _ ≤ (δ / 2) * 1 := mul_le_mul_of_nonneg_left
                ((div_le_one (by linarith)).mpr (by linarith)) (by linarith)
          _ = δ / 2 := mul_one _
      have h3 : ((2 * pressure 0 + 2 * δ') / x) * (v - u) =
          (2 * pressure 0 / x) * (v - u) + (2 * δ' / x) * (v - u) := by ring
      linarith [min_le_left (δ / 2) (δ * x / (4 * (v - u + 1)))]
    have hdiff : |entropy y - entropy x| ≤ (2 * pressure 0 / x) * |y - x| := by
      rcases le_total x y with hxy | hyx
      · rw [abs_of_nonneg (sub_nonneg.mpr (entropy_mono hx0 hxy)),
          abs_of_nonneg (sub_nonneg.mpr hxy)]
        exact hstep x y (by linarith) hxy
      · rw [abs_sub_comm, abs_sub_comm y x,
          abs_of_nonneg (sub_nonneg.mpr (entropy_mono hy0 hyx)),
          abs_of_nonneg (sub_nonneg.mpr hyx)]
        exact hstep y x hyl hyx
    rw [Real.dist_eq]
    have hd2 : |y - x| < ε / L := lt_of_lt_of_le hd (min_le_right _ _)
    calc |entropy y - entropy x| ≤ (2 * pressure 0 / x) * |y - x| := hdiff
      _ ≤ L * |y - x| := mul_le_mul_of_nonneg_right (by
            have h0 : 0 ≤ pressure 0 / x := div_nonneg (pressure_pos le_rfl).le hxp.le
            change 2 * pressure 0 / x ≤ 4 * pressure 0 / x + 1
            have : 2 * pressure 0 / x = 2 * (pressure 0 / x) := by ring
            have : 4 * pressure 0 / x = 4 * (pressure 0 / x) := by ring
            linarith) (abs_nonneg _)
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hd2 hL
      _ = ε := by field_simp

/-! ### Exact equivalence between `FerroSingleDeficitEntropy.W` and `FerroSpinGap.W` -/

lemma W_eq_spinGap (l : ℕ) (t : ℝ) (p : ℕ) :
    W (torus l) t p = FerroSpinGap.W l t p := rfl

lemma gap_bounds (l : ℕ) :
    Real.pi ^ 2 / R l ^ 2 ≤ FerroSpinGap.gap l ∧
    FerroSpinGap.gap l ≤ 2 * Real.pi ^ 2 / R l ^ 2 := by
  have hR : 3 ≤ R l := R_ge_three l
  set θ := 2 * Real.pi / R l
  have hθ0 : 0 ≤ θ := by positivity
  have hθ_hi : θ ≤ 2 * Real.pi / 3 := by
    change 2 * Real.pi / R l ≤ 2 * Real.pi / 3
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hR
  have hcos_hi : Real.cos θ ≤ 1 - θ ^ 2 / 4 := by
    have hsin_lb : ∀ u : ℝ, 0 ≤ u → u - u ^ 3 / 6 ≤ Real.sin u := fun u hu => by
      let f : ℝ → ℝ := fun t => Real.sin t - t + t ^ 3 / 6
      have hfd1 : ∀ t : ℝ, HasDerivAt f (Real.cos t - 1 + t ^ 2 / 2) t := fun t => by
        have h1 : HasDerivAt (fun x : ℝ => Real.sin x - x) (Real.cos t - 1) t :=
          (Real.hasDerivAt_sin t).sub (hasDerivAt_id t)
        have h2 : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (t ^ 2 / 2) t := by
          have := (hasDerivAt_pow 3 t).div_const (6 : ℝ)
          exact this.congr_deriv (by norm_num; ring)
        exact h1.add h2
      have hmono : Monotone f := monotone_of_deriv_nonneg (fun t => (hfd1 t).differentiableAt) fun t => by
        rw [(hfd1 t).deriv]; linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
      have h0 : f 0 ≤ f u := hmono hu
      simp only [f, Real.sin_zero] at h0; linarith
    have hu0 : 0 ≤ θ / 2 := by linarith
    have hu_hi : θ / 2 ≤ 1.05 := by
      have hp : Real.pi < 3.15 := Real.pi_lt_d2
      linarith
    have hlb : θ / 2 * (1 - (θ / 2) ^ 2 / 6) ≤ Real.sin (θ / 2) := by
      linarith [hsin_lb (θ / 2) hu0]
    have hnn : 0 ≤ θ / 2 * (1 - (θ / 2) ^ 2 / 6) :=
      mul_nonneg hu0 (by nlinarith)
    have hsq : (θ / 2 * (1 - (θ / 2) ^ 2 / 6)) ^ 2 ≤ Real.sin (θ / 2) ^ 2 :=
      pow_le_pow_left₀ hnn hlb 2
    have h2 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul (θ / 2); have := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at *; linarith
    have hfact : 1 / 2 ≤ (1 - (θ / 2) ^ 2 / 6) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (θ / 2)]
  have hcos_lo : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
  have hgap : FerroSpinGap.gap l = 1 - Real.cos θ := rfl
  rw [hgap]
  constructor
  · have : θ ^ 2 / 4 = Real.pi ^ 2 / R l ^ 2 := by simp only [θ]; ring
    linarith
  · have : θ ^ 2 / 2 = 2 * Real.pi ^ 2 / R l ^ 2 := by simp only [θ]; ring
    linarith

lemma Bval_nonneg {l p : ℕ} {t : ℝ} (ht : 0 ≤ t) (hp : 2 * p ≤ V (torus l)) :
    0 ≤ Bval l t p := by
  unfold Bval
  have hg := (gap_bounds l).1
  have hV : (0 : ℝ) < V (torus l) := by rw [V_eq_R_pow]; exact pow_pos (R_pos l) 3
  have hpV : (p : ℝ) ≤ V (torus l) := by exact_mod_cast (by omega : p ≤ V (torus l))
  have h1 : 0 ≤ 1 - (p : ℝ) / V (torus l) := sub_nonneg.mpr ((div_le_one hV).mpr hpV)
  have hgp : 0 ≤ FerroSpinGap.gap l := le_trans (by positivity) hg
  positivity

lemma Bval_ge_half {l p : ℕ} {t : ℝ} (ht : 0 ≤ t) (hp : 2 * p ≤ V (torus l)) :
    t * FerroSpinGap.gap l * (p : ℝ) / 2 ≤ Bval l t p := by
  unfold Bval
  have hV : (0 : ℝ) < V (torus l) := by rw [V_eq_R_pow]; exact pow_pos (R_pos l) 3
  have hpV : 2 * (p : ℝ) ≤ V (torus l) := by exact_mod_cast hp
  have h1 : (1 / 2 : ℝ) ≤ 1 - (p : ℝ) / V (torus l) := by
    have : (p : ℝ) / V (torus l) ≤ 1 / 2 := by rw [div_le_div_iff₀ hV (by norm_num)]; linarith
    linarith
  have hgp : 0 ≤ FerroSpinGap.gap l := le_trans (by positivity) (gap_bounds l).1
  calc t * FerroSpinGap.gap l * (p : ℝ) / 2
      = t * FerroSpinGap.gap l * (p : ℝ) * (1 / 2) := by ring
    _ ≤ t * FerroSpinGap.gap l * (p : ℝ) * (1 - (p : ℝ) / V (torus l)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)

lemma Bval_le_beta_ratio {β : ℕ → ℝ} (hp : ∀ l, 0 < β l) {l p : ℕ} (h2p : 2 * p ≤ V (torus l)) :
    Bval l (β l) p ≤ (Real.pi ^ 2 / 2) * ((β l) ^ ((5 : ℝ) / 2) / R l ^ 2) * Q β l := by
  have hV : (0 : ℝ) < V (torus l) := by rw [V_eq_R_pow]; exact pow_pos (R_pos l) 3
  have hprob : (p : ℝ) * (1 - (p : ℝ) / V (torus l)) ≤ (V (torus l) : ℝ) / 4 := by
    have hsq : 0 ≤ ((p : ℝ) - (V (torus l) : ℝ) / 2) ^ 2 := sq_nonneg _
    have hmul : (p : ℝ) * ((V (torus l) : ℝ) - (p : ℝ)) ≤ (V (torus l) : ℝ) ^ 2 / 4 := by nlinarith
    calc (p : ℝ) * (1 - (p : ℝ) / V (torus l))
        = (p : ℝ) * ((V (torus l) : ℝ) - (p : ℝ)) / V (torus l) := by field_simp
      _ ≤ ((V (torus l) : ℝ) ^ 2 / 4) / V (torus l) := div_le_div_of_nonneg_right hmul hV.le
      _ = (V (torus l) : ℝ) / 4 := by field_simp
  have hg := (gap_bounds l).2
  have hβ := hp l
  have hrpow : (β l) ^ ((5 : ℝ) / 2) * (β l) ^ (-(3 : ℝ) / 2) = β l := by
    rw [← Real.rpow_add hβ]; norm_num
  calc Bval l (β l) p
      = β l * FerroSpinGap.gap l * ((p : ℝ) * (1 - (p : ℝ) / V (torus l))) := by unfold Bval; ring
    _ ≤ β l * (2 * Real.pi ^ 2 / R l ^ 2) * ((V (torus l) : ℝ) / 4) := by
        apply mul_le_mul _ hprob (by
          have hpV : (p : ℝ) ≤ V (torus l) := by exact_mod_cast (by omega : p ≤ V (torus l))
          exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ((div_le_one hV).mpr hpV)))
          (by positivity)
        exact mul_le_mul_of_nonneg_left hg hβ.le
    _ = (Real.pi ^ 2 / 2) * ((β l) ^ ((5 : ℝ) / 2) / R l ^ 2) * Q β l := by
        unfold Q
        calc β l * (2 * Real.pi ^ 2 / R l ^ 2) * ((V (torus l) : ℝ) / 4)
            = (Real.pi ^ 2 / 2) * (1 / R l ^ 2) * (V (torus l) : ℝ) * β l := by ring
          _ = (Real.pi ^ 2 / 2) * (1 / R l ^ 2) * (V (torus l) : ℝ) *
                ((β l) ^ ((5 : ℝ) / 2) * (β l) ^ (-(3 : ℝ) / 2)) := by rw [hrpow]
          _ = _ := by ring

lemma log_p_add_two_bound {β : ℕ → ℝ} (hp : ∀ l, 0 < β l)
    (hh : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ p : ℕ, 2 * p ≤ V (torus l) →
      Real.log ((p : ℝ) + 2) ≤ ε * (Q β l + Bval l (β l) p) := by
  have hQ := Q_tendsto hp hh
  -- `p ≤ 2 B * R^2 / (π^2 β) ≤ B * Q^{2/3}` (since `R^2 / β = (R / √β)^2 = Q^{2/3}`)!
  -- So `p + 2 ≤ (Q + B) * Q^{2/3} + 2 ≤ 2 * (Q + B)^2`, hence `log(p+2) ≤ log 2 + 2 log(Q+B) ≤ ε(Q+B)`!
  filter_upwards [hQ.eventually (eventually_ge_atTop (max 2 (20 / ε ^ 2)))] with l hl p h2p
  have hQp : 0 < Q β l := Q_pos hp l
  have hBp : 0 ≤ Bval l (β l) p := Bval_nonneg (hp l).le h2p
  have hQ2 : (2 : ℝ) ≤ Q β l := le_trans (le_max_left _ _) hl
  have hQeps : 20 / ε ^ 2 ≤ Q β l := le_trans (le_max_right _ _) hl
  have hR2b : R l ^ 2 / β l = (Q β l) ^ ((2 : ℝ) / 3) := by
    rw [Q_cube hp l, ← Real.rpow_natCast (R l / Real.sqrt (β l)) 3,
      ← Real.rpow_mul (div_pos (R_pos l) (Real.sqrt_pos.mpr (hp l))).le]
    rw [show (3 : ℕ) * ((2 : ℝ) / 3) = (2 : ℝ) by norm_num, Real.rpow_two, div_pow, Real.sq_sqrt (hp l).le]
  have hp_bd : (p : ℝ) ≤ Bval l (β l) p * Q β l := by
    have h1 := Bval_ge_half (hp l).le h2p
    have hg := (gap_bounds l).1
    have h2 : β l * (Real.pi ^ 2 / R l ^ 2) * (p : ℝ) / 2 ≤ Bval l (β l) p := by
      refine le_trans ?_ h1
      have : 0 ≤ β l * (p : ℝ) := by have := hp l; positivity
      nlinarith
    have hpi : (2 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have h3 : (p : ℝ) ≤ Bval l (β l) p * (R l ^ 2 / β l) := by
      have hβ := hp l; have hR := R_pos l
      have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ R l ^ 2 / β l)
      have hsimp : β l * (Real.pi ^ 2 / R l ^ 2) * (p : ℝ) / 2 * (R l ^ 2 / β l) =
          (Real.pi ^ 2 / 2) * (p : ℝ) := by field_simp
      rw [hsimp] at this
      nlinarith [Nat.cast_nonneg (α := ℝ) p]
    rw [hR2b] at h3
    have hqle : (Q β l) ^ ((2 : ℝ) / 3) ≤ Q β l := by
      conv_rhs => rw [← Real.rpow_one (Q β l)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact h3.trans (mul_le_mul_of_nonneg_left hqle hBp)
  set S := Q β l + Bval l (β l) p
  have hS : 2 ≤ S := by linarith
  have hp2 : (p : ℝ) + 2 ≤ S ^ 2 := by nlinarith [sq_nonneg (Q β l - Bval l (β l) p)]
  have hlog : Real.log ((p : ℝ) + 2) ≤ 2 * Real.log S := by
    calc Real.log ((p : ℝ) + 2) ≤ Real.log (S ^ 2) := Real.log_le_log (by positivity) hp2
      _ = 2 * Real.log S := by rw [Real.log_pow]; ring
  -- `log S = 2 log √S ≤ 2 √S`, so `2 log S ≤ 4 √S ≤ ε S` when `S ≥ 16 / ε^2`!
  have hsqrt : Real.log S ≤ 2 * Real.sqrt S := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < S))
    have hsq : Real.log (Real.sqrt S) = Real.log S / 2 := by
      rw [Real.sqrt_eq_rpow, Real.log_rpow (by linarith)]; ring
    linarith
  have hS_eps : 16 / ε ^ 2 ≤ S := by
    have : 16 / ε ^ 2 ≤ 20 / ε ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ε)
    linarith
  have h4 : 4 * Real.sqrt S ≤ ε * S := by
    have hs : 0 < Real.sqrt S := Real.sqrt_pos.mpr (by linarith)
    have h1 : 16 ≤ ε ^ 2 * S := by linarith [(div_le_iff₀ (sq_pos_of_pos hε)).mp hS_eps]
    have h2 : (4 * Real.sqrt S) ^ 2 ≤ (ε * S) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith), mul_pow]; nlinarith
    nlinarith [mul_pos hε (by linarith : 0 < S)]
  linarith

lemma log_mul_factor_bound {β : ℕ → ℝ} (hp : ∀ l, 0 < β l)
    (hh : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0))
    (hβ : Tendsto β atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ p : ℕ, 2 * p ≤ V (torus l) →
      |Real.log (((V (torus l) : ℝ) - 2 * (p : ℝ) + 1) / ((V (torus l) : ℝ) + 1))| ≤
        ε * (Q β l + Bval l (β l) p) := by
  have hQ := Q_tendsto hp hh
  filter_upwards [hQ.eventually (eventually_ge_atTop (Real.log 2 / ε)),
    hβ.eventually (eventually_ge_atTop (16 / ε))] with l hlQ hlβ p h2p
  have hV : (0 : ℝ) < V (torus l) := by rw [V_eq_R_pow]; exact pow_pos (R_pos l) 3
  have hR : 3 ≤ R l := R_ge_three l
  have hnum_pos : (0 : ℝ) < (V (torus l) : ℝ) - 2 * p + 1 := by
    have : 2 * (p : ℝ) ≤ V (torus l) := by exact_mod_cast h2p
    linarith
  have hratio_le : ((V (torus l) : ℝ) - 2 * p + 1) / (V (torus l) + 1) ≤ 1 :=
    (div_le_one (by linarith)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) p])
  have hratio_pos : 0 < ((V (torus l) : ℝ) - 2 * p + 1) / (V (torus l) + 1) :=
    div_pos hnum_pos (by linarith)
  rw [abs_of_nonpos (Real.log_nonpos hratio_pos.le hratio_le), neg_le]
  by_cases h4 : 4 * p ≤ V (torus l)
  · have hhalf : (1 / 2 : ℝ) ≤ ((V (torus l) : ℝ) - 2 * p + 1) / (V (torus l) + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      have : 4 * (p : ℝ) ≤ V (torus l) := by exact_mod_cast h4
      linarith
    have hlog := Real.log_le_log (by norm_num) hhalf
    rw [one_div, Real.log_inv] at hlog
    have h1 : Real.log 2 ≤ ε * Q β l := by linarith [(div_le_iff₀ hε).mp hlQ]
    have h2 : 0 ≤ ε * Bval l (β l) p := mul_nonneg hε.le (Bval_nonneg (hp l).le h2p)
    linarith
  · have hlb : 1 / ((V (torus l) : ℝ) + 1) ≤ ((V (torus l) : ℝ) - 2 * p + 1) / (V (torus l) + 1) :=
      div_le_div_of_nonneg_right (by
        have : 2 * (p : ℝ) ≤ V (torus l) := by exact_mod_cast h2p
        linarith) (by linarith)
    have hlog := Real.log_le_log (by positivity) hlb
    rw [one_div, Real.log_inv] at hlog
    -- Show `log(V + 1) ≤ ε * B` since `B ≥ (β π^2 / (2 R^2)) * (V/4) ≥ β * R ≥ (16/ε) * R ≥ (1/ε) * log(2 R^3)`!
    have hB : β l * R l / 2 ≤ Bval l (β l) p := by
      have h1 := Bval_ge_half (hp l).le h2p
      have hg := (gap_bounds l).1
      have hp4 : (V (torus l) : ℝ) / 4 ≤ p := by
        have : V (torus l) < 4 * p := Nat.lt_of_not_ge h4
        have : (V (torus l) : ℝ) < 4 * p := by exact_mod_cast this
        linarith
      have hpi : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      calc β l * R l / 2 = β l * (4 / R l ^ 2) * (R l ^ 3 / 4) / 2 := by field_simp
        _ ≤ β l * FerroSpinGap.gap l * (p : ℝ) / 2 := by
            rw [← V_eq_R_pow]
            have h2 : 4 / R l ^ 2 ≤ FerroSpinGap.gap l :=
              le_trans (div_le_div_of_nonneg_right hpi (by positivity)) hg
            exact div_le_div_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left h2 (hp l).le) hp4 (by positivity)
                (mul_nonneg (hp l).le (le_trans (by positivity) hg))) (by norm_num)
        _ ≤ Bval l (β l) p := h1
    have hlogV : Real.log ((V (torus l) : ℝ) + 1) ≤ 8 * R l := by
      have hle : (V (torus l) : ℝ) + 1 ≤ Real.exp (8 * R l) := by
        rw [V_eq_R_pow]
        have h1 : 1 + R l ≤ Real.exp (R l) := by linarith [Real.add_one_le_exp (R l)]
        have h3 : (R l) ^ 3 + 1 ≤ (1 + R l) ^ 3 := by nlinarith [sq_nonneg (R l)]
        calc R l ^ 3 + 1 ≤ (1 + R l) ^ 3 := h3
          _ ≤ (Real.exp (R l)) ^ 3 := pow_le_pow_left₀ (by linarith) h1 3
          _ = Real.exp (3 * R l) := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ Real.exp (8 * R l) := Real.exp_le_exp.mpr (by linarith)
      exact (Real.log_le_log (by linarith) hle).trans_eq (Real.log_exp _)
    have hRB : 8 * R l ≤ ε * Bval l (β l) p := by
      have : 16 * R l ≤ ε * (β l * R l) := by
        have := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hlβ) (R_pos l).le
        linarith
      nlinarith [hB, hε]
    linarith [mul_nonneg hε.le (Q_pos hp l).le]

/-! ### Case 1 Upper Bound: `log W ≤ Q * S(p / Q) + ε * Q` uniformly for all `2p ≤ V` -/

lemma upper_thermal {β : ℕ → ℝ} (hp : ∀ l, 0 < β l)
    (hβ : Tendsto β atTop atTop) (hh : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ p : ℕ, 2 * p ≤ V (torus l) →
      Real.log (W (torus l) (β l) p) ≤ Q β l * entropy ((p : ℝ) / Q β l) + ε * Q β l := by
  have hplim := (pressure_limits_of_bounds hp hh (upper_pressure hp hβ hh) (lower_pressure hp hβ hh)).1
  -- Pick `Bmax` so `pressure Bmax < ε / 2`, then cover `[0, Bmax]` by a finite `δ`-net of `b`s!
  obtain ⟨Bmax, hBmax0, hBmax⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (tendsto_pressure_atTop.eventually (gt_mem_nhds (show 0 < ε / 2 by linarith)))).exists
  -- Wait: for `x ∈ [0, xc]`, we want `∃ b_i` in net with `P(b_i) + b_i * x ≤ S(x) + ε/2`.
  -- For `x ≥ xc`, `b = 0` already achieves `P(0) = S(x)`!
  -- For `x ∈ [0, xc]`, for every `b ∈ [0, Bmax]`, `b*x` changes by at most `δ * xc`!
  -- Wait: what if optimal `b` for `x` is `> Bmax`?
  -- Then `S(x) ≥ 0` and `P(Bmax) + Bmax * x < ε/2 + Bmax * x`: pick `x_0 = ε / (2*(Bmax+1))`!
  -- On `[0, x_0]`, `b = Bmax` gives `P(Bmax) + Bmax * x ≤ ε/2 + ε/2 = ε ≤ S(x) + ε`!!
  -- On `[x_0, xc]`, any `b` with `P(b) + b*x ≤ P(0)` has `b ≤ P(0) / x_0 =: B1`!
  -- So cover `[0, B1]` with step `δ = ε / (4 * (xc + 1))`!
  let x0 : ℝ := ε / (4 * (Bmax + 1))
  let B1 : ℝ := max Bmax ((pressure 0 + ε / 4) / x0)
  have hx0_pos : 0 < x0 := by positivity
  have hB1_nn : 0 ≤ B1 := le_trans hBmax0 (le_max_left _ _)
  let δ : ℝ := ε / (4 * (xc + 1))
  have hδ_pos : 0 < δ := by have := xc_pos; positivity
  let Nnet : ℕ := Nat.ceil (B1 / δ) + 2
  let bnet : Fin Nnet → ℝ := fun i => (i.val : ℝ) * δ
  have hnet_lim : ∀ᶠ l in atTop, ∀ i : Fin Nnet,
      Real.log (topZ (torus l) (β l) (bnet i)) / Q β l < pressure (bnet i) + ε / 4 := by
    refine eventually_all.mpr fun i => ?_
    have hb0 : 0 ≤ bnet i := by unfold bnet; positivity
    exact (hplim (bnet i) hb0).eventually (gt_mem_nhds (by linarith))
  have hBmax_lim : ∀ᶠ l in atTop,
      Real.log (topZ (torus l) (β l) Bmax) / Q β l < pressure Bmax + ε / 4 :=
    (hplim Bmax hBmax0).eventually (gt_mem_nhds (by linarith))
  have h0_lim : ∀ᶠ l in atTop,
      Real.log (topZ (torus l) (β l) 0) / Q β l < pressure 0 + ε / 4 :=
    (hplim 0 le_rfl).eventually (gt_mem_nhds (by linarith))
  filter_upwards [hnet_lim, hBmax_lim, h0_lim] with l hl_net hl_Bmax hl_0 p h2p
  have hQp : 0 < Q β l := Q_pos hp l
  set x : ℝ := (p : ℝ) / Q β l
  have hx0 : 0 ≤ x := by positivity
  have hterm : ∀ b : ℝ, 0 ≤ b →
      Real.log (W (torus l) (β l) p) / Q β l ≤
        Real.log (topZ (torus l) (β l) b) / Q β l + b * x := by
    intro b _
    have h1 := fixed_term h2p (β l) b
    have h2 := Real.log_le_log (mul_pos (Real.exp_pos _) (W_pos h2p (β l))) h1
    rw [Real.log_mul (Real.exp_pos _).ne' (W_pos h2p (β l)).ne', Real.log_exp] at h2
    have h3 := div_le_div_of_nonneg_right (show Real.log (W (torus l) (β l) p) ≤
        Real.log (topZ (torus l) (β l) b) + b * (p : ℝ) by linarith) hQp.le
    rw [add_div, mul_div_assoc] at h3
    exact h3
  suffices hsuff : Real.log (W (torus l) (β l) p) / Q β l ≤ entropy x + ε by
    have := mul_le_mul_of_nonneg_right hsuff hQp.le
    have hsimp : Real.log (W (torus l) (β l) p) / Q β l * Q β l = Real.log (W (torus l) (β l) p) := by
      field_simp
    linarith
  by_cases hxc : xc ≤ x
  · rw [entropy_eq_pressure_zero hxc]
    have h := hterm 0 le_rfl; rw [zero_mul, add_zero] at h; linarith
  · push Not at hxc
    by_cases hsmall : x ≤ x0
    · have h := hterm Bmax hBmax0
      have hbx : Bmax * x ≤ ε / 4 := by
        calc Bmax * x ≤ (Bmax + 1) * x0 := by nlinarith
          _ = ε / 4 := by unfold x0; field_simp
      linarith [entropy_nonneg x hx0]
    · push Not at hsmall
      have hne : ({z : ℝ | ∃ b : ℝ, 0 ≤ b ∧ z = pressure b + b * x}).Nonempty :=
        ⟨pressure 0 + 0 * x, 0, le_rfl, rfl⟩
      obtain ⟨_, ⟨b, hb, rfl⟩, hbx⟩ := exists_lt_of_csInf_lt hne (show entropy x < entropy x + ε / 4 by linarith)
      have hb_le : b ≤ B1 := by
        have h1 : b * x ≤ pressure 0 + ε / 4 := by
          linarith [entropy_le_pressure_zero hx0, (pressure_pos hb).le]
        -- Use `ε/4` absorbed? Better: just pick `b` with `δ'` = `ε/8`! Even easier: `b * x ≤ P(0)` if `b` achieves `S(x)`!
        -- Wait: `S(x)` is attained or use `P(b) + b*x < S(x) + ε/4`: since `S(x) ≤ P(0)`, if `b > B1` then `b*x > P(0) + ε/4`!
        by_contra hgt
        push Not at hgt
        have h2 : B1 * x0 < b * x := mul_lt_mul' hgt.le hsmall hx0_pos.le (by linarith)
        have h3 : pressure 0 + ε / 4 ≤ B1 * x0 := by
          have : (pressure 0 + ε / 4) / x0 ≤ B1 := le_max_right _ _
          exact (div_le_iff₀ hx0_pos).mp this
        linarith
      -- Wait: replace `b` if `b > B1` — handled cleanly by proving `entropy x < pressure b + b * x`:
      -- Let `k = ⌊b / δ⌋`: then `bnet k ≤ b ≤ bnet k + δ` and `k < Nnet`!
      let k : ℕ := Nat.floor (b / δ)
      have hb_hi : b ≤ ((k : ℝ) + 1) * δ := by
        have := (Nat.lt_floor_add_one (b / δ)).le
        have := mul_le_mul_of_nonneg_right this hδ_pos.le
        have he : b / δ * δ = b := by field_simp
        rw [he] at this
        exact this
      have hk1_lt : k + 1 < Nnet := by
        have h1 : k ≤ Nat.ceil (B1 / δ) :=
          (Nat.floor_le_ceil _).trans (Nat.ceil_mono (div_le_div_of_nonneg_right hb_le hδ_pos.le))
        unfold Nnet; omega
      have hbk1_ge : b ≤ bnet ⟨k + 1, hk1_lt⟩ := by
        change b ≤ ((k + 1 : ℕ) : ℝ) * δ
        push_cast; exact hb_hi
      have hbk1_le : bnet ⟨k + 1, hk1_lt⟩ ≤ b + δ := by
        change ((k + 1 : ℕ) : ℝ) * δ ≤ b + δ
        have hfl := (le_div_iff₀ hδ_pos).mp (Nat.floor_le (div_nonneg hb hδ_pos.le))
        push_cast; linarith
      have hpres := pressure_anti hb hbk1_ge
      have hmul : bnet ⟨k + 1, hk1_lt⟩ * x ≤ b * x + ε / 4 := by
        calc bnet ⟨k + 1, hk1_lt⟩ * x ≤ (b + δ) * x := mul_le_mul_of_nonneg_right hbk1_le hx0
          _ = b * x + δ * x := by ring
          _ ≤ b * x + δ * (xc + 1) := by nlinarith
          _ = b * x + ε / 4 := by
              have hxc1 : xc + 1 ≠ 0 := by linarith [xc_pos]
              dsimp [δ]; field_simp [hxc1]
      linarith [hterm (bnet ⟨k + 1, hk1_lt⟩) (by unfold bnet; positivity), hl_net ⟨k + 1, hk1_lt⟩]

/-! ### Case 1a Lower Bound: uniform on `[0, K]` from `FerroSingleDeficitEntropy.CanonicalLower` -/

lemma lower_thermal_point {β : ℕ → ℝ} (hp : ∀ l, 0 < β l)
    (hβ : Tendsto β atTop atTop) (hh : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0))
    {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ l in atTop, ∀ p : ℕ, 2 * p ≤ V (torus l) →
      |((p : ℝ) / Q β l) - x| < r →
      Q β l * (entropy ((p : ℝ) / Q β l) - ε) ≤ Real.log (W (torus l) (β l) p) := by
  let y : ℝ := entropy x - ε / 2
  obtain ⟨F, a, b, u, v, hF, ha, hb, hab, hline, ha', hb'⟩ := choose_line hx (show y < entropy x by dsimp [y]; linarith)
  have hR := side_ratio hp hh
  have hm := Sizing.m_tendsto hβ hR hF
  have hr := Sizing.m_ratio hβ hR hF
  obtain ⟨D, hd, hpack⟩ := line_pack hp hβ hm hF hr ha' hb'
  have hq := block_ratio hp hh hF
  have hcont_lin : Continuous (fun t : ℝ => (1 / F ^ 3) * u + v * t) := by fun_prop
  have hcont_ent : ContinuousWithinAt entropy (Set.Ici 0) x := entropy_continuousOn x hx
  have h1 : ∃ r1 > 0, ∀ t ∈ Set.Ici (0 : ℝ), dist t x < r1 → entropy t < entropy x + ε / 2 :=
    Metric.continuousWithinAt_iff.mp hcont_ent (ε / 2) (by linarith) |>.imp fun r1 ⟨hr1, h⟩ =>
      ⟨hr1, fun t ht hd => by linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ h ht hd)).2]⟩
  have h2 : ∃ r2 > 0, ∀ t : ℝ, dist t x < r2 → y < (1 / F ^ 3) * u + v * t := by
    obtain ⟨r2, hr2, h⟩ := Metric.continuousAt_iff.mp hcont_lin.continuousAt ((1 / F ^ 3) * u + v * x - y) (by linarith)
    exact ⟨r2, hr2, fun t hd => by linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ h hd)).1]⟩
  obtain ⟨r1, hr1, hr1'⟩ := h1
  obtain ⟨r2, hr2, hr2'⟩ := h2
  let r3 : ℝ := (1 / F ^ 3) * b - x
  have hr3 : 0 < r3 := by
    dsimp [r3]; rw [one_div, inv_mul_eq_div, sub_pos, lt_div_iff₀ (by positivity)]; exact hb
  let r4 : ℝ := if a = 0 then 1 else x - (1 / F ^ 3) * a
  have hr4 : 0 < r4 := by
    dsimp [r4]; split_ifs with ha0
    · norm_num
    · have ha' := ha.resolve_left ha0
      rw [one_div, inv_mul_eq_div, sub_pos, div_lt_iff₀ (by positivity)]; exact ha'
  let r : ℝ := min (min r1 r2) (min r3 r4)
  have hr_pos : 0 < r := lt_min (lt_min hr1 hr2) (lt_min hr3 hr4)
  -- Tighten endpoints on the closed interval `[max 0 (x - r/2), x + r/2]`!
  let lo : ℝ := max 0 (x - r / 2)
  let hi : ℝ := x + r / 2
  have hlo_mem : lo ∈ Set.Ici 0 := show 0 ≤ lo from le_max_left _ _
  have hhi_mem : hi ∈ Set.Ici 0 := show 0 ≤ hi by dsimp [hi]; linarith
  have hlo_dist : dist lo x < r := by
    rw [Real.dist_eq, abs_lt]
    have h1 : x - r / 2 ≤ lo := le_max_right _ _
    have h2 : lo ≤ x := max_le hx (by linarith)
    constructor <;> linarith
  have hhi_dist : dist hi x < r := by
    rw [Real.dist_eq, abs_lt]; dsimp [hi]; constructor <;> linarith
  have hlin_lo : y < (1 / F ^ 3) * u + v * lo :=
    hr2' lo (lt_of_lt_of_le hlo_dist ((min_le_left _ _).trans (min_le_right _ _)))
  have hlin_hi : y < (1 / F ^ 3) * u + v * hi :=
    hr2' hi (lt_of_lt_of_le hhi_dist ((min_le_left _ _).trans (min_le_right _ _)))
  let y_gap : ℝ := min ((1 / F ^ 3) * u + v * lo - y) ((1 / F ^ 3) * u + v * hi - y)
  have hy_gap : 0 < y_gap := lt_min (by linarith) (by linarith)
  have hhi_lt_b : hi < (1 / F ^ 3) * b := by
    have : r ≤ r3 := (min_le_right _ _).trans (min_le_left _ _)
    dsimp [hi, r3] at *; linarith
  have hlo_gt_a : a = 0 ∨ (1 / F ^ 3) * a < lo := by
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    · right
      have : r ≤ r4 := (min_le_right _ _).trans (min_le_right _ _)
      dsimp [r4] at this; rw [ite_eq_right ha0] at this
      have : x - r / 2 ≤ lo := le_max_right _ _
      linarith
  have hD0 : Tendsto (fun l => D / Q β l) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Q_tendsto hp hh)
  have hku : Tendsto (fun l => (((blocks β F l ^ 3 : ℕ) : ℝ) / Q β l) * u) atTop (𝓝 ((1 / F ^ 3) * u)) :=
    hq.mul_const u
  refine ⟨r / 2, by linarith, ?_⟩
  have hL : ∀ᶠ l in atTop, a = 0 ∨ ((blocks β F l ^ 3 : ℕ) : ℝ) / Q β l * (a : ℝ) < lo := by
    rcases hlo_gt_a with rfl | hlt
    · exact Eventually.of_forall fun _ => Or.inl rfl
    · exact ((hq.mul_const (a : ℝ)).eventually (gt_mem_nhds hlt)).mono fun _ h => Or.inr h
  filter_upwards [hL,
    (hq.mul_const (b : ℝ)).eventually (lt_mem_nhds hhi_lt_b),
    hpack,
    hku.eventually (lt_mem_nhds (show (1 / F ^ 3) * u - y_gap / 2 < (1 / F ^ 3) * u by linarith)),
    hD0.eventually (gt_mem_nhds (show (0 : ℝ) < y_gap / 2 by linarith)),
    hm.eventually (eventually_gt_atTop 0),
    (Sizing.q_tendsto hR hF).eventually (eventually_gt_atTop 1)]
    with l hl_a hl_b he hku' hD' hm' hq' p h2p hp_dist
  set t : ℝ := (p : ℝ) / Q β l
  have hQp : 0 < Q β l := Q_pos hp l
  have ht_mem : t ∈ Set.Ici 0 := show 0 ≤ t by dsimp [t]; positivity
  have ht_lo : lo ≤ t := by
    have := (abs_lt.mp hp_dist).1; exact max_le (by positivity) (by linarith)
  have ht_hi : t ≤ hi := by
    have := (abs_lt.mp hp_dist).2; dsimp [hi]; linarith
  have ht_r : dist t x < r := by
    rw [Real.dist_eq]; linarith
  have hent : entropy t < entropy x + ε / 2 :=
    hr1' t ht_mem (lt_of_lt_of_le ht_r ((min_le_left _ _).trans (min_le_left _ _)))
  have hlin_t : y + y_gap ≤ (1 / F ^ 3) * u + v * t := by
    -- linear function on `[lo, hi]` achieves min at an endpoint!
    have hl1 : y + y_gap ≤ (1 / F ^ 3) * u + v * lo := by linarith [min_le_left ((1 / F ^ 3) * u + v * lo - y) ((1 / F ^ 3) * u + v * hi - y)]
    have hl2 : y + y_gap ≤ (1 / F ^ 3) * u + v * hi := by linarith [min_le_right ((1 / F ^ 3) * u + v * lo - y) ((1 / F ^ 3) * u + v * hi - y)]
    by_cases hv : 0 ≤ v
    · nlinarith
    · nlinarith
  let k : ℕ := blocks β F l ^ 3
  have hk_a : k * a ≤ p := by
    rcases hl_a with rfl | hlt
    · simp
    · have : (k : ℝ) / Q β l * (a : ℝ) < t := hlt.trans_le ht_lo
      rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hQp] at this
      exact_mod_cast this.le
  have hk_b : p ≤ k * b := by
    have : t < (k : ℝ) / Q β l * (b : ℝ) := ht_hi.trans_lt hl_b
    rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hQp] at this
    exact_mod_cast this.le
  have hz : 0 < blocks β F l := by unfold blocks; omega
  have hsmall : blocks β F l * Sizing.m side β F l < l + 3 :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show blocks β F l < Sizing.q side β F l by
      unfold blocks; omega) hm') (Sizing.q_mul_m_le side β F l)
  obtain ⟨φ, hiφ, hfit⟩ := torus_fit l _ hsmall
  have hE := pack_cube (hp l).le hd hab _ _ hz he p hk_a hk_b D (by split <;> first | exact hd | exact le_rfl)
  have hW := earn_W (hp l).le (torus_wall l) h2p (pad_embed (hp l).le hiφ (hfit _) hE)
  have hval : entropy t - ε ≤ ((k : ℝ) * u + (p : ℝ) * v - D) / Q β l := by
    have hsplit : ((k : ℝ) * u + (p : ℝ) * v - D) / Q β l =
        ((k : ℝ) / Q β l) * u + v * t - D / Q β l := by
      dsimp [t]; ring
    rw [hsplit]
    change (k : ℝ) / Q β l * u > (1 / F ^ 3) * u - y_gap / 2 at hku'
    change D / Q β l < y_gap / 2 at hD'
    dsimp [y] at hlin_t; linarith
  have hmul := mul_le_mul_of_nonneg_right hval hQp.le
  have hsimp : ((k : ℝ) * u + (p : ℝ) * v - D) / Q β l * Q β l = (k : ℝ) * u + (p : ℝ) * v - D := by
    field_simp
  rw [hsimp] at hmul
  rw [mul_comm]
  exact hmul.trans (by simpa [k, mul_comm] using hW)

lemma lower_thermal_compact {β : ℕ → ℝ} (hp : ∀ l, 0 < β l)
    (hβ : Tendsto β atTop atTop) (hh : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0))
    {K ε : ℝ} (_hK : 0 ≤ K) (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ p : ℕ, 2 * p ≤ V (torus l) → (p : ℝ) ≤ K * Q β l →
      Q β l * (entropy ((p : ℝ) / Q β l) - ε) ≤ Real.log (W (torus l) (β l) p) := by
  have hpt : ∀ x : Set.Icc (0 : ℝ) K, ∃ r : ℝ, 0 < r ∧ ∀ᶠ l in atTop, ∀ p : ℕ,
      2 * p ≤ V (torus l) → |((p : ℝ) / Q β l) - x.val| < r →
      Q β l * (entropy ((p : ℝ) / Q β l) - ε) ≤ Real.log (W (torus l) (β l) p) :=
    fun x => lower_thermal_point hp hβ hh x.2.1 hε
  choose r hr_pos hr_ev using hpt
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover
    (fun x : Set.Icc (0 : ℝ) K => Metric.ball x.val (r x))
    (fun _ => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos ⟨x, hx⟩)⟩)
  have hall : ∀ᶠ l in atTop, ∀ x ∈ s, ∀ p : ℕ, 2 * p ≤ V (torus l) →
      |((p : ℝ) / Q β l) - x.val| < r x →
      Q β l * (entropy ((p : ℝ) / Q β l) - ε) ≤ Real.log (W (torus l) (β l) p) :=
    (Filter.eventually_all_finset s).mpr fun x _ => hr_ev x
  filter_upwards [hall] with l hl p h2p hpK
  have hQp : 0 < Q β l := Q_pos hp l
  have hmem : (p : ℝ) / Q β l ∈ Set.Icc (0 : ℝ) K :=
    ⟨by positivity, (div_le_iff₀ hQp).mpr hpK⟩
  obtain ⟨x, hx, hball⟩ := Set.mem_iUnion₂.mp (hs hmem)
  rw [Metric.mem_ball, Real.dist_eq] at hball
  exact hl x hx p h2p hball

/-! ### Case 2: Large `B ≥ C(ε) * Q` — both bounds from `FerroSpinGapUniformSectors` + `UpperPressure` -/

lemma W_le_exp_mul_W {l p : ℕ} (h2p : 2 * p ≤ V (torus l)) {t s : ℝ} (hst : s ≤ t) :
    W (torus l) t p ≤ Real.exp (-(t - s) * FerroSpinGap.E₀ l p) * W (torus l) s p := by
  rw [W_eq_spinGap, W_eq_spinGap, FerroSpinGap.W_eq_sum_kEval l p h2p t,
    FerroSpinGap.W_eq_sum_kEval l p h2p s, Finset.mul_sum]
  have hpos := FerroSpinGap.kDim_pos h2p
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have he := FerroSpinGap.E₀_le_kEval hpos i
  nlinarith

lemma exp_le_W {l p : ℕ} (h2p : 2 * p ≤ V (torus l)) (t : ℝ) :
    Real.exp (-t * FerroSpinGap.E₀ l p) ≤ W (torus l) t p := by
  rw [W_eq_spinGap, FerroSpinGap.W_eq_sum_kEval l p h2p t]
  obtain ⟨i0, hi0⟩ := FerroSpinGap.exists_kEval_eq_E₀ (FerroSpinGap.kDim_pos h2p)
  rw [← hi0]
  exact Finset.single_le_sum (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i0)

lemma case_large_B {β : ℕ → ℝ} (hp : ∀ l, 0 < β l)
    (hβ : Tendsto β atTop atTop) (hh : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ l in atTop, ∀ p : ℕ, 2 * p ≤ V (torus l) →
      C * Q β l ≤ Bval l (β l) p →
      |Real.log (W (torus l) (β l) p) - Q β l * entropy ((p : ℝ) / Q β l) + Bval l (β l) p| ≤
        ε * (Q β l + Bval l (β l) p) := by
  let η : ℝ := ε / 4
  have hη : 0 < η := by positivity
  have hη_lt : η < 1 := by dsimp [η]; linarith
  let βη : ℕ → ℝ := fun l => η * β l
  have hpη : ∀ l, 0 < βη l := fun l => mul_pos hη (hp l)
  have hβη_top : Tendsto βη atTop atTop := hβ.const_mul_atTop hη
  have hhη : Tendsto (fun l => βη l / R l ^ 2) atTop (𝓝 0) := by
    simpa [βη, mul_div_assoc] using hh.const_mul η
  have hplimη := (pressure_limits_of_bounds hpη hhη (upper_pressure hpη hβη_top hhη) (lower_pressure hpη hβη_top hhη)).1 0 le_rfl
  let C : ℝ := max (2 * pressure 0 / ε + 1) (4 * (pressure 0 + 1) * η ^ (-(3 : ℝ) / 2) / ε)
  have hC_pos : 0 < C := lt_of_lt_of_le (by have := pressure_pos le_rfl; positivity) (le_max_left _ _)
  obtain ⟨Lgap, hLgap⟩ := FerroSpinGap.final_asymptotic (ε / 4) (by linarith)
  have hQη : ∀ l, Q βη l = η ^ (-(3 : ℝ) / 2) * Q β l := fun l => by
    unfold Q βη; rw [Real.mul_rpow hη.le (hp l).le]; ring
  have hp_gt_xc : ∀ᶠ l in atTop, xc * Q β l ≤ (C * Q β l) * (R l ^ 2 / (2 * Real.pi ^ 2 * β l)) := by
    have ht : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0) := hh
    filter_upwards [ht.eventually (gt_mem_nhds (show 0 < C / (2 * Real.pi ^ 2 * (xc + 1)) by
      have := xc_pos; positivity))] with l hl
    have hQp : 0 < Q β l := Q_pos hp l
    have h1 : β l * (2 * Real.pi ^ 2 * (xc + 1)) < C * R l ^ 2 := by
      have hxc1 : 0 < xc + 1 := by linarith [xc_pos]
      have := (div_lt_iff₀ (sq_pos_of_pos (R_pos l))).mp hl
      have := mul_lt_mul_of_pos_right this (show 0 < 2 * Real.pi ^ 2 * (xc + 1) by positivity)
      field_simp [hxc1.ne'] at this; linarith
    have h2 : xc ≤ C * (R l ^ 2 / (2 * Real.pi ^ 2 * β l)) := by
      rw [mul_div_assoc', le_div_iff₀ (by have := hp l; positivity)]
      nlinarith [xc_pos, hp l]
    nlinarith
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [eventually_ge_atTop Lgap,
    hplimη.eventually (gt_mem_nhds (show pressure 0 < pressure 0 + 1 by linarith)),
    hp_gt_xc] with l hlL hlP hlxc p h2p hBC
  have hQp : 0 < Q β l := Q_pos hp l
  have hBp : 0 < Bval l (β l) p := lt_of_lt_of_le (mul_pos hC_pos hQp) hBC
  have hp1 : 1 ≤ p := by
    by_contra h0
    have : p = 0 := by omega
    subst this; simp [Bval] at hBp
  have hgap_bd := hLgap l hlL p hp1 h2p
  have hden_pos : 0 < FerroSpinGap.gap l * (p : ℝ) * (1 - (p : ℝ) / V (torus l)) := by
    have : Bval l (β l) p = β l * (FerroSpinGap.gap l * (p : ℝ) * (1 - (p : ℝ) / V (torus l))) := by
      unfold Bval; ring
    have := hp l; nlinarith
  have hE0_lo : (1 - ε / 4) * Bval l (β l) p ≤ β l * FerroSpinGap.E₀ l p := by
    have h1 : -(ε / 4) ≤ FerroSpinGap.E₀ l p / (FerroSpinGap.gap l * (p : ℝ) * (1 - (p : ℝ) / V (torus l))) - 1 :=
      (abs_le.mp hgap_bd).1
    have h2 : (1 - ε / 4) * (FerroSpinGap.gap l * (p : ℝ) * (1 - (p : ℝ) / V (torus l))) ≤ FerroSpinGap.E₀ l p :=
      (le_div_iff₀ hden_pos).mp (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 (hp l).le
    have hB : β l * (FerroSpinGap.gap l * (p : ℝ) * (1 - (p : ℝ) / V (torus l))) = Bval l (β l) p := by
      unfold Bval; ring
    nlinarith
  have hE0_hi : β l * FerroSpinGap.E₀ l p ≤ (1 + ε / 4) * Bval l (β l) p := by
    have h1 : FerroSpinGap.E₀ l p / (FerroSpinGap.gap l * (p : ℝ) * (1 - (p : ℝ) / V (torus l))) - 1 ≤ ε / 4 :=
      (abs_le.mp hgap_bd).2
    have h2 : FerroSpinGap.E₀ l p ≤ (1 + ε / 4) * (FerroSpinGap.gap l * (p : ℝ) * (1 - (p : ℝ) / V (torus l))) :=
      (div_le_iff₀ hden_pos).mp (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 (hp l).le
    have hB : β l * (FerroSpinGap.gap l * (p : ℝ) * (1 - (p : ℝ) / V (torus l))) = Bval l (β l) p := by
      unfold Bval; ring
    nlinarith
  have hpxc : xc ≤ (p : ℝ) / Q β l := by
    have h1 : Bval l (β l) p ≤ β l * (2 * Real.pi ^ 2 / R l ^ 2) * (p : ℝ) := by
      unfold Bval
      have hV : (0 : ℝ) < V (torus l) := by rw [V_eq_R_pow]; exact pow_pos (R_pos l) 3
      have hle1 : 1 - (p : ℝ) / V (torus l) ≤ 1 := sub_le_self _ (by positivity)
      calc β l * FerroSpinGap.gap l * (p : ℝ) * (1 - (p : ℝ) / V (torus l))
          ≤ β l * FerroSpinGap.gap l * (p : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hle1 (by have := hp l; have := (gap_bounds l).1; have : 0 ≤ FerroSpinGap.gap l := le_trans (by positivity) this; positivity)
        _ ≤ β l * (2 * Real.pi ^ 2 / R l ^ 2) * (p : ℝ) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (gap_bounds l).2 (hp l).le) (Nat.cast_nonneg _)
    have hp_ge : Bval l (β l) p * (R l ^ 2 / (2 * Real.pi ^ 2 * β l)) ≤ (p : ℝ) := by
      have hβ := hp l; have hR := R_pos l
      have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ R l ^ 2 / (2 * Real.pi ^ 2 * β l))
      have hsimp : β l * (2 * Real.pi ^ 2 / R l ^ 2) * (p : ℝ) * (R l ^ 2 / (2 * Real.pi ^ 2 * β l)) = p := by
        field_simp
      rw [hsimp] at this; exact this
    have := hlxc.trans ((mul_le_mul_of_nonneg_right hBC (by have := hp l; positivity)).trans hp_ge)
    exact (le_div_iff₀ hQp).mpr this
  rw [entropy_eq_pressure_zero hpxc]
  -- Lower bound: `log W ≥ -β * E₀ ≥ -(1 + ε/4) B`, and `Q * P(0) ≤ (ε/2) B`!
  have hlo : -ε * (Q β l + Bval l (β l) p) ≤ Real.log (W (torus l) (β l) p) - Q β l * pressure 0 + Bval l (β l) p := by
    have h1 := Real.log_le_log (Real.exp_pos _) (exp_le_W h2p (β l))
    rw [Real.log_exp] at h1
    have h2 : Q β l * pressure 0 ≤ (ε / 2) * Bval l (β l) p := by
      have hC1 : 2 * pressure 0 / ε ≤ C := le_trans (by linarith) (le_max_left _ _)
      have : (2 * pressure 0 / ε) * Q β l ≤ Bval l (β l) p := (mul_le_mul_of_nonneg_right hC1 hQp.le).trans hBC
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ ε / 2 by linarith)
      field_simp at this; linarith
    nlinarith
  -- Upper bound: `log W ≤ -(1 - η) β E₀ + log W(η β) ≤ -(1 - ε/2) B + (P(0)+1) η^{-3/2} Q ≤ -(1 - ε) B`!
  have hhi : Real.log (W (torus l) (β l) p) - Q β l * pressure 0 + Bval l (β l) p ≤ ε * (Q β l + Bval l (β l) p) := by
    have hstep := W_le_exp_mul_W h2p (show η * β l ≤ β l by nlinarith [hp l])
    have h1 := Real.log_le_log (W_pos h2p (β l)) hstep
    rw [Real.log_mul (Real.exp_pos _).ne' (W_pos h2p (η * β l)).ne', Real.log_exp] at h1
    have hWη : Real.log (W (torus l) (η * β l) p) ≤ (pressure 0 + 1) * η ^ (-(3 : ℝ) / 2) * Q β l := by
      have hft := fixed_term h2p (βη l) 0
      simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at hft
      have hlog := Real.log_le_log (W_pos h2p (βη l)) hft
      have hQηp : 0 < Q βη l := Q_pos hpη l
      have hlt := (div_lt_iff₀ hQηp).mp hlP
      rw [hQη l] at hlt
      exact hlog.trans (hlt.le.trans_eq (by ring))
    have hCB : (pressure 0 + 1) * η ^ (-(3 : ℝ) / 2) * Q β l ≤ (ε / 4) * Bval l (β l) p := by
      have hC2 : 4 * (pressure 0 + 1) * η ^ (-(3 : ℝ) / 2) / ε ≤ C := le_max_right _ _
      have := (mul_le_mul_of_nonneg_right hC2 hQp.le).trans hBC
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ ε / 4 by linarith)
      field_simp at this; linarith
    have hE0_c : (1 - ε / 2) * Bval l (β l) p ≤ (β l - η * β l) * FerroSpinGap.E₀ l p := by
      have : (β l - η * β l) * FerroSpinGap.E₀ l p = (1 - η) * (β l * FerroSpinGap.E₀ l p) := by ring
      rw [this]
      have h1 : (1 - η) * (1 - ε / 4) ≥ 1 - ε / 2 := by dsimp [η]; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hE0_lo (show 0 ≤ 1 - η by linarith)]
    have hQP : 0 ≤ Q β l * pressure 0 := mul_nonneg hQp.le (pressure_pos le_rfl).le
    nlinarith
  exact abs_le.mpr ⟨by linarith, hhi⟩

/-! ### Master Assembly -/

theorem helix_of_window {β : ℕ → ℝ} (hp : ∀ l, 0 < β l)
    (hβ : Tendsto β atTop atTop) (hh : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0))
    (hwin_lo : ∀ ε : ℝ, 0 < ε → ∀ C : ℝ, 0 < C → ∀ᶠ l in atTop, ∀ p : ℕ, 2 * p ≤ V (torus l) →
      xc * Q β l ≤ (p : ℝ) → Bval l (β l) p ≤ C * Q β l →
      Q β l * (pressure 0 - ε) - (1 + ε) * Bval l (β l) p ≤ Real.log (W (torus l) (β l) p))
    (hwin_hi : ∀ ε : ℝ, 0 < ε → ∀ C : ℝ, 0 < C → ∀ᶠ l in atTop, ∀ p : ℕ, 2 * p ≤ V (torus l) →
      (ε / 2) * Q β l ≤ Bval l (β l) p → Bval l (β l) p ≤ C * Q β l →
      Real.log (W (torus l) (β l) p) ≤ Q β l * (pressure 0 + ε) - (1 - ε) * Bval l (β l) p) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ l ≥ N, ∀ p : ℕ, 2 * p ≤ V (torus l) →
      |Real.log (((V (torus l) : ℝ) - 2 * p + 1) * W (torus l) (β l) p /
          (Z (torus l) (β l))) +
        Q β l * (pressure 0 - entropy ((p : ℝ) / Q β l)) + Bval l (β l) p| ≤
        ε * (Q β l + Bval l (β l) p) := by
  intro ε hε
  let δ : ℝ := min (ε / 4) (1 / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  have hδ4 : 4 * δ ≤ ε := by linarith [min_le_left (ε / 4) (1 / 4)]
  have hZlim := (pressure_limits_of_bounds hp hh (upper_pressure hp hβ hh) (lower_pressure hp hβ hh)).2
  obtain ⟨C, hC, hlarge⟩ := case_large_B hp hβ hh hδ hδ1
  have hW_lo_c := lower_thermal_compact hp hβ hh xc_pos.le (show 0 < δ / 2 by linarith)
  have hW_hi_1 := upper_thermal hp hβ hh (show 0 < δ / 2 by linarith)
  have hW_lo_w := hwin_lo δ hδ C hC
  have hW_hi_w := hwin_hi δ hδ C hC
  have hmul := log_mul_factor_bound hp hh hβ hδ
  have hZev : ∀ᶠ l in atTop,
      |Real.log (normalized (torus l) (β l)) - Q β l * pressure 0| ≤ δ * Q β l := by
    filter_upwards [hZlim.eventually (Metric.ball_mem_nhds (pressure 0) hδ)] with l hl
    change dist _ _ < δ at hl
    rw [Real.dist_eq] at hl
    have hQp := Q_pos hp l
    have := mul_le_mul_of_nonneg_right hl.le hQp.le
    have hmul : |Real.log (normalized (torus l) (β l)) / Q β l - pressure 0| * Q β l =
        |Real.log (normalized (torus l) (β l)) - Q β l * pressure 0| := by
      rw [show |Real.log (normalized (torus l) (β l)) / Q β l - pressure 0| * Q β l =
          |Real.log (normalized (torus l) (β l)) / Q β l - pressure 0| * |Q β l| by rw [abs_of_pos hQp],
        ← abs_mul, sub_mul, div_mul_cancel₀ _ hQp.ne', mul_comm (pressure 0)]
    linarith
  have hxcB : ∀ᶠ l in atTop, ∀ p : ℕ, 2 * p ≤ V (torus l) → (p : ℝ) ≤ xc * Q β l →
      Bval l (β l) p ≤ (δ / 2) * Q β l := by
    filter_upwards [hh.eventually (gt_mem_nhds (show 0 < δ / (4 * Real.pi ^ 2 * xc) by
      have := xc_pos; positivity))] with l hl p h2p hpxc
    have hV : (0 : ℝ) < V (torus l) := by rw [V_eq_R_pow]; exact pow_pos (R_pos l) 3
    have h1 : Bval l (β l) p ≤ β l * (2 * Real.pi ^ 2 / R l ^ 2) * (p : ℝ) := by
      unfold Bval
      calc β l * FerroSpinGap.gap l * (p : ℝ) * (1 - (p : ℝ) / V (torus l))
          ≤ β l * FerroSpinGap.gap l * (p : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity))
              (by have := hp l; have : 0 ≤ FerroSpinGap.gap l := le_trans (by positivity) (gap_bounds l).1; positivity)
        _ ≤ β l * (2 * Real.pi ^ 2 / R l ^ 2) * (p : ℝ) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (gap_bounds l).2 (hp l).le) (Nat.cast_nonneg _)
    have h2 : β l * (2 * Real.pi ^ 2 / R l ^ 2) * xc ≤ δ / 2 := by
      have hR := R_pos l
      have hxc := xc_pos
      have hlt : β l * (2 * Real.pi ^ 2 * xc) < (δ / 2) * R l ^ 2 := by
        have h := (div_lt_iff₀ (sq_pos_of_pos hR)).mp hl
        have h' := mul_lt_mul_of_pos_right h (show 0 < 2 * Real.pi ^ 2 * xc by positivity)
        have hsimp : δ / (4 * Real.pi ^ 2 * xc) * R l ^ 2 * (2 * Real.pi ^ 2 * xc) = (δ / 2) * R l ^ 2 := by
          field_simp; ring
        linarith
      calc β l * (2 * Real.pi ^ 2 / R l ^ 2) * xc
          = β l * (2 * Real.pi ^ 2 * xc) / R l ^ 2 := by ring
        _ ≤ ((δ / 2) * R l ^ 2) / R l ^ 2 := div_le_div_of_nonneg_right hlt.le (sq_nonneg _)
        _ = δ / 2 := by field_simp
    calc Bval l (β l) p ≤ β l * (2 * Real.pi ^ 2 / R l ^ 2) * (xc * Q β l) :=
          h1.trans (mul_le_mul_of_nonneg_left hpxc (by have := hp l; positivity))
      _ = (β l * (2 * Real.pi ^ 2 / R l ^ 2) * xc) * Q β l := by ring
      _ ≤ (δ / 2) * Q β l := mul_le_mul_of_nonneg_right h2 (Q_pos hp l).le
  have hall := hlarge.and (hW_lo_c.and (hW_hi_1.and (hW_lo_w.and (hW_hi_w.and (hmul.and (hZev.and hxcB))))))
  rw [Filter.eventually_atTop] at hall
  obtain ⟨N, hN⟩ := hall
  refine ⟨N, fun l hl p h2p => ?_⟩
  obtain ⟨hL, hLc, hH1, hLw, hHw, hM, hZ, hxcBl⟩ := hN l hl
  have hQp : 0 < Q β l := Q_pos hp l
  have hBp : 0 ≤ Bval l (β l) p := Bval_nonneg (hp l).le h2p
  have hW_bd : |Real.log (W (torus l) (β l) p) - Q β l * entropy ((p : ℝ) / Q β l) + Bval l (β l) p| ≤
      δ * (Q β l + Bval l (β l) p) := by
    by_cases hBC : C * Q β l ≤ Bval l (β l) p
    · exact hL p h2p hBC
    · push Not at hBC
      have hhi : Real.log (W (torus l) (β l) p) - Q β l * entropy ((p : ℝ) / Q β l) + Bval l (β l) p ≤
          δ * (Q β l + Bval l (β l) p) := by
        by_cases hBsm : Bval l (β l) p ≤ (δ / 2) * Q β l
        · nlinarith [hH1 p h2p]
        · push Not at hBsm
          have hpxc : xc ≤ (p : ℝ) / Q β l := by
            by_contra hlt; push Not at hlt
            have := hxcBl p h2p ((div_le_iff₀ hQp).mp hlt.le)
            linarith
          rw [entropy_eq_pressure_zero hpxc]
          linarith [hHw p h2p hBsm.le hBC.le]
      have hlo : -δ * (Q β l + Bval l (β l) p) ≤
          Real.log (W (torus l) (β l) p) - Q β l * entropy ((p : ℝ) / Q β l) + Bval l (β l) p := by
        by_cases hpxc : (p : ℝ) ≤ xc * Q β l
        · nlinarith [hLc p h2p hpxc, hxcBl p h2p hpxc]
        · push Not at hpxc
          rw [entropy_eq_pressure_zero ((le_div_iff₀ hQp).mpr hpxc.le)]
          linarith [hLw p h2p hpxc.le hBC.le]
      exact abs_le.mpr ⟨by linarith, hhi⟩
  -- Combine `log pr = log ((V-2p+1)/(V+1)) + log W - log (Z/(V+1))`!
  have hVp : (0 : ℝ) < (V (torus l) : ℝ) + 1 := by
    have : (0 : ℝ) ≤ V (torus l) := Nat.cast_nonneg _; linarith
  have hnum_p : (0 : ℝ) < (V (torus l) : ℝ) - 2 * p + 1 := by
    have : 2 * (p : ℝ) ≤ V (torus l) := by exact_mod_cast h2p
    linarith
  have hZp : 0 < Z (torus l) (β l) := by
    have := normalized_pos (torus l) (β l)
    unfold normalized at this
    exact (div_pos_iff_of_pos_right hVp).mp this
  have hlog_eq : Real.log (((V (torus l) : ℝ) - 2 * p + 1) * W (torus l) (β l) p / Z (torus l) (β l)) =
      Real.log (((V (torus l) : ℝ) - 2 * p + 1) / (V (torus l) + 1)) +
      Real.log (W (torus l) (β l) p) -
      Real.log (normalized (torus l) (β l)) := by
    have hr : ((V (torus l) : ℝ) - 2 * p + 1) * W (torus l) (β l) p / Z (torus l) (β l) =
        (((V (torus l) : ℝ) - 2 * p + 1) / (V (torus l) + 1)) *
        W (torus l) (β l) p / normalized (torus l) (β l) := by
      unfold normalized; field_simp
    rw [hr, Real.log_div (mul_pos (div_pos hnum_p hVp) (W_pos h2p (β l))).ne' (normalized_pos _ _).ne',
      Real.log_mul (div_pos hnum_p hVp).ne' (W_pos h2p (β l)).ne']
  rw [hlog_eq]
  have hsum := abs_add_le
    (Real.log (((V (torus l) : ℝ) - 2 * p + 1) / (V (torus l) + 1)))
    ((Real.log (W (torus l) (β l) p) - Q β l * entropy ((p : ℝ) / Q β l) + Bval l (β l) p) -
     (Real.log (normalized (torus l) (β l)) - Q β l * pressure 0))
  have hsum2 := abs_sub
    (Real.log (W (torus l) (β l) p) - Q β l * entropy ((p : ℝ) / Q β l) + Bval l (β l) p)
    (Real.log (normalized (torus l) (β l)) - Q β l * pressure 0)
  have hlin : Real.log (((V (torus l) : ℝ) - 2 * p + 1) / (V (torus l) + 1)) +
        Real.log (W (torus l) (β l) p) - Real.log (normalized (torus l) (β l)) +
        Q β l * (pressure 0 - entropy ((p : ℝ) / Q β l)) + Bval l (β l) p =
      Real.log (((V (torus l) : ℝ) - 2 * p + 1) / (V (torus l) + 1)) +
        ((Real.log (W (torus l) (β l) p) - Q β l * entropy ((p : ℝ) / Q β l) + Bval l (β l) p) -
         (Real.log (normalized (torus l) (β l)) - Q β l * pressure 0)) := by ring
  rw [hlin]
  have hM' := hM p h2p
  nlinarith [hsum, hsum2, hM', hW_bd, hZ, hδ4, hQp, hBp]

end FerroHelix
