import Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit.TreeMerge
import Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit.UpperPressure
import Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit.BoseRiemann
import Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit.FreeSpectral

namespace Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit

open scoped BigOperators
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy

noncomputable section

/-- Physical deficit distribution `pr l t p` (matching the target theorem). -/
def pr (l : ℕ) (t : ℝ) (p : ℕ) : ℝ :=
  ((V (torus l) : ℝ) - 2 * (p : ℝ) + 1) * W (torus l) t p / Z (torus l) t

/-- Physical deficit expectation `ma l β` (matching the target theorem). -/
def ma (l : ℕ) (t : ℝ) : ℝ :=
  ∑ p ∈ Finset.range (V (torus l) / 2 + 1), (p : ℝ) * pr l t p

/-! ### Elementary asymptotic helpers -/

lemma tendsto_beta_atTop {β : ℕ → ℝ} (hβ_pos : ∀ l, 0 < β l)
    (hu0 : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0))
    (hRu : Tendsto (fun l => R l * (β l / R l ^ 2) ^ ((35 : ℝ) / 4)) atTop atTop) :
    Tendsto β atTop atTop := by
  have hsqrt : Tendsto (fun l => Real.sqrt (β l)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hRu
    filter_upwards [hu0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with l hl
    set u := β l / R l ^ 2
    have hu_pos : 0 < u := div_pos (hβ_pos l) (pow_pos (R_pos l) 2)
    have hrpow : u ^ ((35 : ℝ) / 4) ≤ u ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hu_pos hl.le (by norm_num)
    have hmul : R l * u ^ ((35 : ℝ) / 4) ≤ R l * u ^ ((1 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hrpow (R_pos l).le
    have hsq : R l * u ^ ((1 : ℝ) / 2) = Real.sqrt (β l) := by
      rw [← Real.sqrt_eq_rpow]
      dsimp [u]
      rw [Real.sqrt_div (hβ_pos l).le, Real.sqrt_sq (R_pos l).le, mul_div_cancel₀ _ (R_pos l).ne']
    rwa [hsq] at hmul
  rw [tendsto_atTop_atTop] at hsqrt ⊢
  intro b
  obtain ⟨N, hN⟩ := hsqrt (max b 1)
  refine ⟨N, fun l hl => ?_⟩
  have h1 := hN l hl
  have hge1 : 1 ≤ Real.sqrt (β l) := (le_max_right b 1).trans h1
  have hgeb : b ≤ Real.sqrt (β l) := (le_max_left b 1).trans h1
  have hsq : Real.sqrt (β l) ^ 2 = β l := Real.sq_sqrt (hβ_pos l).le
  nlinarith

lemma tendsto_rpow_pos_zero {f : ℕ → ℝ} (_hf_pos : ∀ l, 0 < f l)
    (hf0 : Tendsto f atTop (𝓝 0)) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun l => (f l) ^ a) atTop (𝓝 0) := by
  have hcont : ContinuousAt (fun x : ℝ => x ^ a) 0 :=
    Real.continuousAt_rpow_const 0 a (Or.inr ha.le)
  have h := hcont.tendsto.comp hf0
  simpa [Function.comp_def, Real.zero_rpow ha.ne'] using h

lemma tendsto_rpow_neg_atTop {f : ℕ → ℝ} (hf_pos : ∀ l, 0 < f l)
    (hf0 : Tendsto f atTop (𝓝 0)) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun l => (f l) ^ (-a)) atTop atTop := by
  have h0 : Tendsto (fun l => (f l) ^ a) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_rpow_pos_zero hf_pos hf0 ha,
      Eventually.of_forall fun l => Real.rpow_pos_of_pos (hf_pos l) a⟩
  have hinv := tendsto_inv_nhdsGT_zero.comp h0
  refine hinv.congr fun l => ?_
  dsimp [Function.comp_apply]
  rw [Real.rpow_neg (hf_pos l).le]

lemma tendsto_exp_neg_Q_mul_rpow {f : ℕ → ℝ} (hf_pos : ∀ l, 0 < f l)
    (hf0 : Tendsto f atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) (a : ℝ) :
    Tendsto (fun l => Real.exp (-c * (f l) ^ (-(3 : ℝ) / 2)) * (f l) ^ (-a)) atTop (𝓝 0) := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 / 3 : ℝ) * max a 0 + 1)
  have hm_pos : (0 : ℝ) < (3 / 2 : ℝ) * (m : ℝ) - a := by
    have : a ≤ max a 0 := le_max_left a 0
    linarith
  have hdom : Tendsto (fun l => ((m.factorial : ℝ) / c ^ m) * (f l) ^ ((3 / 2 : ℝ) * (m : ℝ) - a))
      atTop (𝓝 0) := by
    simpa using (tendsto_rpow_pos_zero hf_pos hf0 hm_pos).const_mul ((m.factorial : ℝ) / c ^ m)
  refine squeeze_zero (fun l => mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos (hf_pos l) _).le)
    (fun l => ?_) hdom
  set x : ℝ := c * (f l) ^ (-(3 : ℝ) / 2)
  have hx : 0 < x := mul_pos hc (Real.rpow_pos_of_pos (hf_pos l) _)
  have hexp_ge : x ^ m / (m.factorial : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx.le m
  have hinv_exp : Real.exp (-x) ≤ (m.factorial : ℝ) / x ^ m := by
    rw [Real.exp_neg, le_div_iff₀ (pow_pos hx m)]
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have h1 := (div_le_iff₀ hfac).mp hexp_ge
    rw [inv_mul_le_iff₀ (Real.exp_pos x)]
    linarith
  have hxm : (x ^ m)⁻¹ * (f l) ^ (-a) = (c ^ m)⁻¹ * (f l) ^ ((3 / 2 : ℝ) * (m : ℝ) - a) := by
    dsimp [x]
    rw [mul_pow, mul_inv, mul_assoc]
    congr 1
    rw [← Real.rpow_mul_natCast (hf_pos l).le, ← Real.rpow_neg (hf_pos l).le,
      ← Real.rpow_add (hf_pos l)]
    congr 1; ring
  have hneg : -c * (f l) ^ (-(3 : ℝ) / 2) = -x := by dsimp [x]; ring
  rw [hneg]
  calc Real.exp (-x) * (f l) ^ (-a)
      ≤ ((m.factorial : ℝ) / x ^ m) * (f l) ^ (-a) :=
        mul_le_mul_of_nonneg_right hinv_exp (Real.rpow_pos_of_pos (hf_pos l) _).le
    _ = (m.factorial : ℝ) * ((x ^ m)⁻¹ * (f l) ^ (-a)) := by rw [div_eq_mul_inv, mul_assoc]
    _ = (m.factorial : ℝ) * ((c ^ m)⁻¹ * (f l) ^ ((3 / 2 : ℝ) * (m : ℝ) - a)) := by rw [hxm]
    _ = ((m.factorial : ℝ) / c ^ m) * (f l) ^ ((3 / 2 : ℝ) * (m : ℝ) - a) := by rw [div_eq_mul_inv]; ring

lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have hneg : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := by linarith
  have h1 : Real.exp x ≤ (1 - x)⁻¹ := by
    rw [← inv_inv (Real.exp x), ← Real.exp_neg]
    exact inv_anti₀ hpos hneg
  refine h1.trans ?_
  rw [inv_le_iff_one_le_mul₀ hpos]
  nlinarith

lemma topZ_half_bound {β : ℕ → ℝ} (hβ_pos : ∀ l, 0 < β l)
    (hu0 : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0))
    (hRu : Tendsto (fun l => R l * (β l / R l ^ 2) ^ ((35 : ℝ) / 4)) atTop atTop) :
    ∃ CP : ℝ, 0 < CP ∧ ∀ᶠ l in atTop,
      topZ (torus l) (β l / 2) 0 ≤ Real.exp (CP * (β l / R l ^ 2) ^ (-(3 : ℝ) / 2)) := by
  let β' : ℕ → ℝ := fun l => β l / 2
  have hβ'_pos : ∀ l, 0 < β' l := fun l => by dsimp [β']; linarith [hβ_pos l]
  have hβ_top : Tendsto β atTop atTop := tendsto_beta_atTop hβ_pos hu0 hRu
  have hβ'_top : Tendsto β' atTop atTop := by
    simpa [β', div_eq_mul_inv] using hβ_top.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)
  have hu'0 : Tendsto (fun l => β' l / R l ^ 2) atTop (𝓝 0) := by
    have h := hu0.div_const 2
    simpa [β', div_div, mul_comm] using h
  have hup := upper_pressure hβ'_pos hβ'_top hu'0
  set M : ℝ := max (pressure 0) 0 + 1
  have hM_gt : pressure 0 < M := by dsimp [M]; linarith [le_max_left (pressure 0) 0]
  have hM_pos : 0 < M := by dsimp [M]; linarith [le_max_right (pressure 0) 0]
  refine ⟨4 * M, by positivity, ?_⟩
  filter_upwards [hup 0 le_rfl M hM_gt] with l hl
  have hQ_eq : Q β' l = (2 : ℝ) ^ ((3 : ℝ) / 2) * (β l / R l ^ 2) ^ (-(3 : ℝ) / 2) := by
    unfold Q
    rw [V_eq_R_pow]
    have hRpos : 0 < R l := R_pos l
    have hβp : 0 < β l := hβ_pos l
    have hu_pos : 0 < β l / R l ^ 2 := div_pos hβp (pow_pos hRpos 2)
    dsimp [β']
    rw [Real.div_rpow hβp.le (by norm_num : (0 : ℝ) ≤ 2),
      Real.div_rpow hβp.le (sq_nonneg (R l)),
      ← Real.rpow_natCast (R l) 2, ← Real.rpow_mul hRpos.le]
    have h3 : ((2 : ℕ) : ℝ) * (-(3 : ℝ) / 2) = -(3 : ℝ) := by norm_num
    have hR3neg : R l ^ (-(3 : ℝ)) = (R l ^ 3)⁻¹ := by
      rw [Real.rpow_neg hRpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h2neg : (2 : ℝ) ^ (-(3 : ℝ) / 2) = ((2 : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
      rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h3, hR3neg, h2neg]
    have h2p : (2 : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne'
    have hR3 : R l ^ 3 ≠ 0 := (pow_pos hRpos 3).ne'
    field_simp [h2p, hR3]
  have h2le : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 4 := by
    have : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    norm_num at this; exact this
  have hQpos : 0 < Q β' l := Q_pos hβ'_pos l
  have hlog : Real.log (topZ (torus l) (β l / 2) 0) ≤ M * Q β' l :=
    ((div_lt_iff₀ hQpos).mp hl).le
  rw [← Real.exp_log (topZ_pos (torus l) (β l / 2) 0)]
  apply Real.exp_le_exp.mpr
  refine hlog.trans ?_
  rw [hQ_eq]
  have hu_nn : 0 ≤ (β l / R l ^ 2) ^ (-(3 : ℝ) / 2) :=
    (Real.rpow_pos_of_pos (div_pos (hβ_pos l) (pow_pos (R_pos l) 2)) _).le
  have hmul : M * ((2 : ℝ) ^ ((3 : ℝ) / 2) * (β l / R l ^ 2) ^ (-(3 : ℝ) / 2)) ≤
      M * (4 * (β l / R l ^ 2) ^ (-(3 : ℝ) / 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2le hu_nn) hM_pos.le
  linarith

/-! ### Uniform multiplicative comparison `W / W0 = 1 + o(u^{1/2})` -/

private lemma W_div_W0_asymp_small {β : ℕ → ℝ} (hβ_pos : ∀ l, 0 < β l)
    (hu0 : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0))
    (hRu : Tendsto (fun l => R l * (β l / R l ^ 2) ^ ((35 : ℝ) / 4)) atTop atTop)
    {C C1 Aη Aδ ε : ℝ} (hC1_pos : 0 < C1) (hε : 0 < ε) :
    ∀ᶠ l in atTop,
      (β l / R l ^ 2) ≤ 1 ∧
      1 ≤ C1 * (β l / R l ^ 2) ^ (-(5 : ℝ) / 2) ∧
      4 * C * (β l / R l ^ 2) ^ (-(5 : ℝ) / 2) / (V (torus l) : ℝ) < 1 / 2 ∧
      Aη * (β l / R l ^ 2) ^ ((1 : ℝ) / 2) * (R l * (β l / R l ^ 2) ^ ((35 : ℝ) / 4))⁻¹ < min (ε / 4) (1 / 2) ∧
      Aδ * (β l / R l ^ 2) ^ (-(45 : ℝ) / 4) / (V (torus l) : ℝ) < 1 / 2 ∧
      (2 * C1 * Aδ) * (β l / R l ^ 2) ^ (13 : ℝ) * ((R l * (β l / R l ^ 2) ^ ((35 : ℝ) / 4))⁻¹) ^ 3 < ε / 4 ∧
      Real.exp (-2 * (β l / R l ^ 2) ^ (-(3 : ℝ) / 2)) * (β l / R l ^ 2) ^ (-(1 : ℝ) / 2) < ε / 4 := by
  let u : ℕ → ℝ := fun l => β l / R l ^ 2
  change ∀ᶠ l in atTop,
    u l ≤ 1 ∧
    1 ≤ C1 * (u l) ^ (-(5 : ℝ) / 2) ∧
    4 * C * (u l) ^ (-(5 : ℝ) / 2) / (V (torus l) : ℝ) < 1 / 2 ∧
    Aη * (u l) ^ ((1 : ℝ) / 2) * (R l * (u l) ^ ((35 : ℝ) / 4))⁻¹ < min (ε / 4) (1 / 2) ∧
    Aδ * (u l) ^ (-(45 : ℝ) / 4) / (V (torus l) : ℝ) < 1 / 2 ∧
    (2 * C1 * Aδ) * (u l) ^ (13 : ℝ) * ((R l * (u l) ^ ((35 : ℝ) / 4))⁻¹) ^ 3 < ε / 4 ∧
    Real.exp (-2 * (u l) ^ (-(3 : ℝ) / 2)) * (u l) ^ (-(1 : ℝ) / 2) < ε / 4
  have hu_pos : ∀ l, 0 < u l := fun l => div_pos (hβ_pos l) (pow_pos (R_pos l) 2)
  have hInvRu : Tendsto (fun l => (R l * (u l) ^ ((35 : ℝ) / 4))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hRu
  have hInvRu3 : Tendsto (fun l => ((R l * (u l) ^ ((35 : ℝ) / 4))⁻¹) ^ 3) atTop (𝓝 0) := by
    simpa using hInvRu.pow 3
  have hV_small : Tendsto (fun l => 4 * C * (u l) ^ (-(5 : ℝ) / 2) / (V (torus l) : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun l => (4 * C) * ((u l) ^ ((95 : ℝ) / 4) * ((R l * (u l) ^ ((35 : ℝ) / 4))⁻¹) ^ 3))
        atTop (𝓝 0) := by
      have hu95 := tendsto_rpow_pos_zero hu_pos hu0 (by norm_num : (0 : ℝ) < 95 / 4)
      simpa using (hu95.mul hInvRu3).const_mul (4 * C)
    refine h1.congr fun l => ?_
    rw [V_eq_R_pow, div_eq_mul_inv, inv_pow, mul_pow, ← Real.rpow_mul_natCast (hu_pos l).le]
    have hsum : (u l) ^ ((95 : ℝ) / 4) * ((u l) ^ ((35 : ℝ) / 4 * (3 : ℕ)))⁻¹ =
        (u l) ^ (-(5 : ℝ) / 2) := by
      rw [← Real.rpow_neg (hu_pos l).le, ← Real.rpow_add (hu_pos l),
        show (95 : ℝ) / 4 + -((35 : ℝ) / 4 * (3 : ℕ)) = -(5 : ℝ) / 2 by norm_num]
    calc 4 * C * ((u l) ^ ((95 : ℝ) / 4) * (R l ^ 3 * (u l) ^ ((35 : ℝ) / 4 * (3 : ℕ)))⁻¹)
        = 4 * C * ((u l) ^ ((95 : ℝ) / 4) * ((u l) ^ ((35 : ℝ) / 4 * (3 : ℕ)))⁻¹) * (R l ^ 3)⁻¹ := by
          rw [mul_inv]; ring
      _ = 4 * C * (u l) ^ (-(5 : ℝ) / 2) * (R l ^ 3)⁻¹ := by rw [hsum]
  have hη_small : Tendsto (fun l => Aη * (u l) ^ ((1 : ℝ) / 2) * (R l * (u l) ^ ((35 : ℝ) / 4))⁻¹) atTop (𝓝 0) := by
    have hu12 := tendsto_rpow_pos_zero hu_pos hu0 (by norm_num : (0 : ℝ) < 1 / 2)
    simpa [mul_assoc] using (hu12.mul hInvRu).const_mul Aη
  have hδ_small : Tendsto (fun l => Aδ * (u l) ^ (-(45 : ℝ) / 4) / (V (torus l) : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun l => Aδ * ((u l) ^ (15 : ℝ) * ((R l * (u l) ^ ((35 : ℝ) / 4))⁻¹) ^ 3)) atTop (𝓝 0) := by
      have hu15 := tendsto_rpow_pos_zero hu_pos hu0 (by norm_num : (0 : ℝ) < 15)
      simpa using (hu15.mul hInvRu3).const_mul Aδ
    refine h1.congr fun l => ?_
    rw [V_eq_R_pow, div_eq_mul_inv, inv_pow, mul_pow, ← Real.rpow_mul_natCast (hu_pos l).le]
    have hsum : (u l) ^ (15 : ℝ) * ((u l) ^ ((35 : ℝ) / 4 * (3 : ℕ)))⁻¹ = (u l) ^ (-(45 : ℝ) / 4) := by
      rw [← Real.rpow_neg (hu_pos l).le, ← Real.rpow_add (hu_pos l),
        show (15 : ℝ) + -((35 : ℝ) / 4 * (3 : ℕ)) = -(45 : ℝ) / 4 by norm_num]
    calc Aδ * ((u l) ^ (15 : ℝ) * (R l ^ 3 * (u l) ^ ((35 : ℝ) / 4 * (3 : ℕ)))⁻¹)
        = Aδ * ((u l) ^ (15 : ℝ) * ((u l) ^ ((35 : ℝ) / 4 * (3 : ℕ)))⁻¹) * (R l ^ 3)⁻¹ := by
          rw [mul_inv]; ring
      _ = Aδ * (u l) ^ (-(45 : ℝ) / 4) * (R l ^ 3)⁻¹ := by rw [hsum]
  have hδL_small : Tendsto (fun l => (2 * C1 * Aδ) * (u l) ^ (13 : ℝ) * ((R l * (u l) ^ ((35 : ℝ) / 4))⁻¹) ^ 3)
      atTop (𝓝 0) := by
    have hu13 := tendsto_rpow_pos_zero hu_pos hu0 (by norm_num : (0 : ℝ) < 13)
    simpa [mul_assoc] using (hu13.mul hInvRu3).const_mul (2 * C1 * Aδ)
  have hexp_small : Tendsto (fun l => Real.exp (-2 * (u l) ^ (-(3 : ℝ) / 2)) * (u l) ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
    simpa [neg_div] using tendsto_exp_neg_Q_mul_rpow hu_pos hu0 (by norm_num : (0 : ℝ) < 2) ((1 : ℝ) / 2)
  have hL_top : Tendsto (fun l => C1 * (u l) ^ (-(5 : ℝ) / 2)) atTop atTop := by
    simpa [neg_div] using
      Tendsto.const_mul_atTop hC1_pos (tendsto_rpow_neg_atTop hu_pos hu0 (by norm_num : (0 : ℝ) < 5 / 2))
  have hev1 : ∀ᶠ l in atTop, u l ≤ 1 ∧ 1 ≤ C1 * (u l) ^ (-(5 : ℝ) / 2) ∧
      4 * C * (u l) ^ (-(5 : ℝ) / 2) / (V (torus l) : ℝ) < 1 / 2 := by
    filter_upwards
      [hu0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)),
       hL_top.eventually (eventually_ge_atTop (1 : ℝ)),
       hV_small.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with l h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hev2 : ∀ᶠ l in atTop,
      Aη * (u l) ^ ((1 : ℝ) / 2) * (R l * (u l) ^ ((35 : ℝ) / 4))⁻¹ < min (ε / 4) (1 / 2) ∧
      Aδ * (u l) ^ (-(45 : ℝ) / 4) / (V (torus l) : ℝ) < 1 / 2 ∧
      (2 * C1 * Aδ) * (u l) ^ (13 : ℝ) * ((R l * (u l) ^ ((35 : ℝ) / 4))⁻¹) ^ 3 < ε / 4 ∧
      Real.exp (-2 * (u l) ^ (-(3 : ℝ) / 2)) * (u l) ^ (-(1 : ℝ) / 2) < ε / 4 := by
    filter_upwards
      [hη_small.eventually (Iio_mem_nhds (lt_min (by positivity : (0 : ℝ) < ε / 4) (by norm_num : (0 : ℝ) < 1 / 2))),
       hδ_small.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
       hδL_small.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 4)),
       hexp_small.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 4))] with l h4 h5 h6 h7
    exact ⟨h4, h5, h6, h7⟩
  filter_upwards [hev1, hev2] with l h123 h4567
  exact ⟨h123.1, h123.2.1, h123.2.2, h4567.1, h4567.2.1, h4567.2.2.1, h4567.2.2.2⟩

theorem W_div_W0_uniform {β : ℕ → ℝ} (hβ_pos : ∀ l, 0 < β l)
    (hu0 : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0))
    (hRu : Tendsto (fun l => R l * (β l / R l ^ 2) ^ ((35 : ℝ) / 4)) atTop atTop)
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ l ≥ N, ∀ p : ℕ, (p : ℝ) ≤ C * (β l / R l ^ 2) ^ (-(5 : ℝ) / 2) →
      2 * p ≤ V (torus l) / 2 ∧
      |W (torus l) (β l) p / W0 l (β l) p - 1| ≤ ε * (β l / R l ^ 2) ^ ((1 : ℝ) / 2) := by
  let u : ℕ → ℝ := fun l => β l / R l ^ 2
  have hu_pos : ∀ l, 0 < u l := fun l => div_pos (hβ_pos l) (pow_pos (R_pos l) 2)
  obtain ⟨CZ, hCZ, hZstar⟩ := Zstar_le_exp
  obtain ⟨CP, hCP, htopZ⟩ := topZ_half_bound hβ_pos hu0 hRu
  set C1 : ℝ := 2 * (2 * Real.pi ^ 2 * C + 4 * CZ + CP + 2) + 1
  have hC1_pos : 0 < C1 := by dsimp [C1]; positivity
  set Aη : ℝ := 10 ^ 12 * C ^ 2 * C1 ^ ((3 : ℝ) / 2)
  set Aδ : ℝ := 81 * (C + 1) ^ 3 * C1 ^ ((3 : ℝ) / 2)
  have hasymp := W_div_W0_asymp_small hβ_pos hu0 hRu (C := C) (Aη := Aη) (Aδ := Aδ) hC1_pos hε
  have hev : ∀ᶠ l in atTop,
      (u l ≤ 1 ∧ 1 ≤ C1 * (u l) ^ (-(5 : ℝ) / 2) ∧
       4 * C * (u l) ^ (-(5 : ℝ) / 2) / (V (torus l) : ℝ) < 1 / 2 ∧
       Aη * (u l) ^ ((1 : ℝ) / 2) * (R l * (u l) ^ ((35 : ℝ) / 4))⁻¹ < min (ε / 4) (1 / 2) ∧
       Aδ * (u l) ^ (-(45 : ℝ) / 4) / (V (torus l) : ℝ) < 1 / 2 ∧
       (2 * C1 * Aδ) * (u l) ^ (13 : ℝ) * ((R l * (u l) ^ ((35 : ℝ) / 4))⁻¹) ^ 3 < ε / 4 ∧
       Real.exp (-2 * (u l) ^ (-(3 : ℝ) / 2)) * (u l) ^ (-(1 : ℝ) / 2) < ε / 4) ∧
      topZ (torus l) (β l / 2) 0 ≤ Real.exp (CP * (u l) ^ (-(3 : ℝ) / 2)) := by
    filter_upwards [hasymp, htopZ] with l h1 h2
    exact ⟨h1, h2⟩
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  refine ⟨N, fun l hl p hp => ?_⟩
  rcases hN l hl with ⟨⟨hu1, hL1, hVbd, hηbd, hδbd, hδLbd, hexpbd⟩, htopZ_l⟩
  set L : ℝ := C1 * (u l) ^ (-(5 : ℝ) / 2)
  set Ql : ℝ := (u l) ^ (-(3 : ℝ) / 2)
  have hVpos : (0 : ℝ) < (V (torus l) : ℝ) := by rw [V_eq_R_pow]; exact pow_pos (R_pos l) 3
  have hp_V : 2 * p ≤ V (torus l) / 2 := by
    have h1 : 4 * (p : ℝ) ≤ 4 * C * (u l) ^ (-(5 : ℝ) / 2) := by linarith
    have h2 : 4 * C * (u l) ^ (-(5 : ℝ) / 2) < (V (torus l) : ℝ) / 2 := by
      have := (div_lt_iff₀ hVpos).mp hVbd; linarith
    have h3 : (4 * p : ℕ) < V (torus l) := by
      have : ((4 * p : ℕ) : ℝ) < (V (torus l) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  refine ⟨hp_V, ?_⟩
  have hp_V2 : 2 * p ≤ V (torus l) := by omega
  have hW0_pos : 0 < W0 l (β l) p := W0_pos (hβ_pos l).le p
  -- Lower bound on `W0 l (β l) p`: `exp(-2 π² C Ql) ≤ W0 l (β l) p`.
  have hW0_lb : Real.exp (-2 * Real.pi ^ 2 * C * Ql) ≤ W0 l (β l) p := by
    refine le_trans ?_ (W0_ge_single_mode_nonneg (l := l) (hβ_pos l).le p)
    apply Real.exp_le_exp.mpr
    have hup : u l * (p : ℝ) ≤ C * Ql := by
      calc u l * (p : ℝ)
          ≤ u l * (C * (u l) ^ (-(5 : ℝ) / 2)) := mul_le_mul_of_nonneg_left hp (hu_pos l).le
        _ = C * ((u l) ^ (1 : ℝ) * (u l) ^ (-(5 : ℝ) / 2)) := by rw [Real.rpow_one]; ring
        _ = C * Ql := by
            rw [← Real.rpow_add (hu_pos l), show (1 : ℝ) + -(5 : ℝ) / 2 = -(3 : ℝ) / 2 by norm_num]
    have : 2 * Real.pi ^ 2 * (u l * (p : ℝ)) ≤ 2 * Real.pi ^ 2 * (C * Ql) :=
      mul_le_mul_of_nonneg_left hup (by positivity)
    linarith
  have huL : u l * L = C1 * Ql := by
    dsimp [L, Ql]
    calc u l * (C1 * (u l) ^ (-(5 : ℝ) / 2))
        = C1 * ((u l) ^ (1 : ℝ) * (u l) ^ (-(5 : ℝ) / 2)) := by rw [Real.rpow_one]; ring
      _ = C1 * (u l) ^ (-(3 : ℝ) / 2) := by
          rw [← Real.rpow_add (hu_pos l), show (1 : ℝ) + -(5 : ℝ) / 2 = -(3 : ℝ) / 2 by norm_num]
  have hexp_le : Real.exp (-2 * Ql) ≤ (ε / 4) * (u l) ^ ((1 : ℝ) / 2) := by
    have hmul := mul_lt_mul_of_pos_right hexpbd (Real.rpow_pos_of_pos (hu_pos l) ((1 : ℝ) / 2))
    have hid : (u l) ^ (-(1 : ℝ) / 2) * (u l) ^ ((1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (hu_pos l)]; norm_num
    rw [mul_assoc, hid, mul_one] at hmul
    exact hmul.le
  -- Bound `Zstar l (β l / 2) ≤ exp(4 * CZ * Ql)`.
  have hZstar_l : Zstar l (β l / 2) ≤ Real.exp (4 * CZ * Ql) := by
    refine (hZstar l (β l / 2) (by have := hβ_pos l; positivity)).trans (Real.exp_le_exp.mpr ?_)
    have heq : (β l / 2 / R l ^ 2) ^ (-(3 : ℝ) / 2) = (2 : ℝ) ^ ((3 : ℝ) / 2) * Ql := by
      rw [show β l / 2 / R l ^ 2 = u l / 2 by dsimp [u]; ring,
        Real.div_rpow (hu_pos l).le (by norm_num : (0 : ℝ) ≤ 2),
        div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num; dsimp [Ql]; ring
    have h2le : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 4 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (3 : ℝ) / 2 ≤ 2)
      norm_num at this; exact this
    rw [heq]
    have hQpos : 0 < Ql := Real.rpow_pos_of_pos (hu_pos l) _
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2le hQpos.le) hCZ.le
    linarith
  -- Upper bound on `W / W0`:
  have hW_upper : W (torus l) (β l) p / W0 l (β l) p ≤ 1 + ε * (u l) ^ ((1 : ℝ) / 2) := by
    set η : ℝ := 10 ^ 12 * (p : ℝ) ^ 2 * L ^ ((3 : ℝ) / 2) / R l
    have hspec_up := W_le_exp_mul_W0_plus_tail (hβ_pos l) hL1 hp_V2 (p := p)
    have hη_le : u l * η ≤ (min (ε / 4) (1 / 2)) * (u l) ^ ((1 : ℝ) / 2) := by
      have hL32 : L ^ ((3 : ℝ) / 2) = C1 ^ ((3 : ℝ) / 2) * (u l) ^ (-(15 : ℝ) / 4) := by
        dsimp [L]
        rw [Real.mul_rpow hC1_pos.le (Real.rpow_pos_of_pos (hu_pos l) _).le,
          ← Real.rpow_mul (hu_pos l).le,
          show -(5 : ℝ) / 2 * ((3 : ℝ) / 2) = -(15 : ℝ) / 4 by norm_num]
      have hp2 : (p : ℝ) ^ 2 ≤ C ^ 2 * (u l) ^ (-(5 : ℝ)) := by
        calc (p : ℝ) ^ 2
            ≤ (C * (u l) ^ (-(5 : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg p) hp 2
          _ = C ^ 2 * ((u l) ^ (-(5 : ℝ) / 2)) ^ 2 := by rw [mul_pow]
          _ = C ^ 2 * (u l) ^ (-(5 : ℝ)) := by
              rw [← Real.rpow_mul_natCast (hu_pos l).le,
                show -(5 : ℝ) / 2 * (2 : ℕ) = -(5 : ℝ) by norm_num]
      have hmul : u l * η ≤ Aη * (u l) ^ ((1 : ℝ) / 2) * (R l * (u l) ^ ((35 : ℝ) / 4))⁻¹ * (u l) ^ ((1 : ℝ) / 2) := by
        have hstep1 : u l * η ≤ u l * (10 ^ 12 * (C ^ 2 * (u l) ^ (-(5 : ℝ))) * L ^ ((3 : ℝ) / 2) / R l) := by
          dsimp [η]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2 (by positivity))
              (Real.rpow_pos_of_pos (by linarith : 0 < L) _).le) (R_pos l).le) (hu_pos l).le
        refine hstep1.trans_eq ?_
        rw [hL32]
        have hpow : u l * (u l) ^ (-(5 : ℝ)) * (u l) ^ (-(15 : ℝ) / 4) =
            (u l) ^ ((1 : ℝ) / 2) * ((u l) ^ ((35 : ℝ) / 4))⁻¹ * (u l) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_neg (hu_pos l).le]
          nth_rw 1 [← Real.rpow_one (u l)]
          rw [← Real.rpow_add (hu_pos l), ← Real.rpow_add (hu_pos l), ← Real.rpow_add (hu_pos l),
            ← Real.rpow_add (hu_pos l),
            show (1 : ℝ) + -(5 : ℝ) + -(15 : ℝ) / 4 = (1 : ℝ) / 2 + -((35 : ℝ) / 4) + (1 : ℝ) / 2 by norm_num]
        rw [mul_inv, div_eq_mul_inv]
        dsimp [Aη]
        linear_combination (10 ^ 12 * C ^ 2 * C1 ^ ((3 : ℝ) / 2) * (R l)⁻¹) * hpow
      refine hmul.trans ?_
      exact mul_le_mul_of_nonneg_right hηbd.le (Real.rpow_pos_of_pos (hu_pos l) _).le
    have hη_half : u l * η ≤ 1 / 2 := by
      have hu12 : (u l) ^ ((1 : ℝ) / 2) ≤ 1 := Real.rpow_le_one (hu_pos l).le hu1 (by norm_num)
      have h1 : min (ε / 4) (1 / 2) * (u l) ^ ((1 : ℝ) / 2) ≤ (1 / 2) * 1 :=
        mul_le_mul (min_le_right _ _) hu12 (Real.rpow_pos_of_pos (hu_pos l) _).le (by norm_num)
      linarith
    have hη_nn : 0 ≤ u l * η :=
      mul_nonneg (hu_pos l).le (div_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Real.rpow_pos_of_pos (by linarith : 0 < L) _).le)
        (R_pos l).le)
    have hexp_η : Real.exp (u l * η) ≤ 1 + (ε / 2) * (u l) ^ ((1 : ℝ) / 2) := by
      refine (exp_le_one_add_two_mul hη_nn hη_half).trans ?_
      have h1 : min (ε / 4) (1 / 2) ≤ ε / 4 := min_le_left _ _
      have hu12_nn : 0 ≤ (u l) ^ ((1 : ℝ) / 2) := (Real.rpow_pos_of_pos (hu_pos l) _).le
      have hmul := mul_le_mul_of_nonneg_right h1 hu12_nn
      linarith
    have htail_div : Real.exp (-(u l * L) / 2) * topZ (torus l) (β l / 2) 0 / W0 l (β l) p ≤
        Real.exp (-2 * Ql) := by
      rw [div_le_iff₀ hW0_pos]
      calc Real.exp (-(u l * L) / 2) * topZ (torus l) (β l / 2) 0
          ≤ Real.exp (-(u l * L) / 2) * Real.exp (CP * Ql) :=
            mul_le_mul_of_nonneg_left htopZ_l (Real.exp_pos _).le
        _ = Real.exp (-(C1 / 2 - CP) * Ql) := by
            rw [← Real.exp_add, huL, show -(C1 * Ql) / 2 + CP * Ql = -(C1 / 2 - CP) * Ql by ring]
        _ ≤ Real.exp (-2 * Ql + -2 * Real.pi ^ 2 * C * Ql) := by
            apply Real.exp_le_exp.mpr
            have hQpos : 0 < Ql := Real.rpow_pos_of_pos (hu_pos l) _
            have hC1_ge : 2 * Real.pi ^ 2 * C + CP + 2 ≤ C1 / 2 := by dsimp [C1]; linarith
            have hmul := mul_le_mul_of_nonneg_right hC1_ge hQpos.le
            linarith
        _ = Real.exp (-2 * Ql) * Real.exp (-2 * Real.pi ^ 2 * C * Ql) := Real.exp_add _ _
        _ ≤ Real.exp (-2 * Ql) * W0 l (β l) p := mul_le_mul_of_nonneg_left hW0_lb (Real.exp_pos _).le
    have hdiv_step : W (torus l) (β l) p / W0 l (β l) p ≤
        Real.exp (u l * η) + Real.exp (-(u l * L) / 2) * topZ (torus l) (β l / 2) 0 / W0 l (β l) p := by
      have h1 := div_le_div_of_nonneg_right hspec_up hW0_pos.le
      rw [add_div, mul_div_cancel_right₀ _ hW0_pos.ne'] at h1
      exact h1
    have hεu : 0 < ε * (u l) ^ ((1 : ℝ) / 2) := mul_pos hε (Real.rpow_pos_of_pos (hu_pos l) _)
    linarith
  -- Lower bound on `W / W0`:
  have hW_lower : 1 - ε * (u l) ^ ((1 : ℝ) / 2) ≤ W (torus l) (β l) p / W0 l (β l) p := by
    set δ : ℝ := (1 + 2 * (p : ℝ)) * (27 * (p : ℝ) ^ 2 * L ^ ((3 : ℝ) / 2) / (V (torus l) : ℝ))
    have hLpos : 0 < L := by linarith only [hL1]
    have hp' : (p : ℝ) ≤ C * (u l) ^ (-(5 : ℝ) / 2) := hp
    have hL32 : L ^ ((3 : ℝ) / 2) = C1 ^ ((3 : ℝ) / 2) * (u l) ^ (-(15 : ℝ) / 4) := by
      dsimp [L]
      rw [Real.mul_rpow hC1_pos.le (Real.rpow_pos_of_pos (hu_pos l) _).le,
        ← Real.rpow_mul (hu_pos l).le,
        show -(5 : ℝ) / 2 * ((3 : ℝ) / 2) = -(15 : ℝ) / 4 by norm_num]
    have h1_le_u52 : (1 : ℝ) ≤ (u l) ^ (-(5 : ℝ) / 2) := by
      rw [show -(5 : ℝ) / 2 = -((5 : ℝ) / 2) by norm_num, Real.rpow_neg (hu_pos l).le,
        one_le_inv₀ (Real.rpow_pos_of_pos (hu_pos l) _)]
      exact Real.rpow_le_one (hu_pos l).le hu1 (by norm_num)
    have hδ_le_max : δ ≤ Aδ * (u l) ^ (-(45 : ℝ) / 4) / (V (torus l) : ℝ) := by
      have hCu_nn : 0 ≤ C * (u l) ^ (-(5 : ℝ) / 2) :=
        mul_nonneg hC.le (Real.rpow_pos_of_pos (hu_pos l) (-(5 : ℝ) / 2)).le
      have h12p : 1 + 2 * (p : ℝ) ≤ 3 * (C + 1) * (u l) ^ (-(5 : ℝ) / 2) := by
        linarith only [hp', h1_le_u52, hCu_nn,
          show 3 * (C + 1) * (u l) ^ (-(5 : ℝ) / 2) =
            3 * (C * (u l) ^ (-(5 : ℝ) / 2)) + 3 * (u l) ^ (-(5 : ℝ) / 2) by ring]
      have hp2 : (p : ℝ) ^ 2 ≤ (C + 1) ^ 2 * (u l) ^ (-(5 : ℝ)) := by
        have hp_le_C1 : (p : ℝ) ≤ (C + 1) * (u l) ^ (-(5 : ℝ) / 2) := by
          linarith only [hp', h1_le_u52,
            show (C + 1) * (u l) ^ (-(5 : ℝ) / 2) =
              C * (u l) ^ (-(5 : ℝ) / 2) + (u l) ^ (-(5 : ℝ) / 2) by ring]
        calc (p : ℝ) ^ 2
            ≤ ((C + 1) * (u l) ^ (-(5 : ℝ) / 2)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le_C1 2
          _ = (C + 1) ^ 2 * (u l) ^ (-(5 : ℝ)) := by
              rw [mul_pow, ← Real.rpow_mul_natCast (hu_pos l).le,
                show -(5 : ℝ) / 2 * (2 : ℕ) = -(5 : ℝ) by norm_num]
      have hprod : (1 + 2 * (p : ℝ)) * (27 * (p : ℝ) ^ 2 * L ^ ((3 : ℝ) / 2)) ≤
          Aδ * (u l) ^ (-(45 : ℝ) / 4) := by
        have hstep := mul_le_mul h12p
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2 (by norm_num : (0 : ℝ) ≤ 27))
            (Real.rpow_pos_of_pos hLpos ((3 : ℝ) / 2)).le)
          (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
            (Real.rpow_pos_of_pos hLpos ((3 : ℝ) / 2)).le)
          (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hC] : (0 : ℝ) ≤ C + 1))
            (Real.rpow_pos_of_pos (hu_pos l) (-(5 : ℝ) / 2)).le)
        refine hstep.trans_eq ?_
        rw [hL32]
        have hpow : (u l) ^ (-(5 : ℝ) / 2) * (u l) ^ (-(5 : ℝ)) * (u l) ^ (-(15 : ℝ) / 4) =
            (u l) ^ (-(45 : ℝ) / 4) := by
          rw [← Real.rpow_add (hu_pos l), ← Real.rpow_add (hu_pos l),
            show -(5 : ℝ) / 2 + -(5 : ℝ) + -(15 : ℝ) / 4 = -(45 : ℝ) / 4 by norm_num]
        dsimp [Aδ]
        linear_combination (81 * (C + 1) ^ 3 * C1 ^ ((3 : ℝ) / 2)) * hpow
      dsimp [δ]
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hprod hVpos.le
    have hδ_half : δ < 1 / 2 := lt_of_le_of_lt hδ_le_max hδbd
    have hδ1 : δ < 1 := by linarith only [hδ_half]
    have hspec_lo := W0_sub_tail_le_exp_mul_W (hβ_pos l) hL1 hp_V hδ1
    have htail_free : Real.exp (-(u l * L) / 2) * Zstar l (β l / 2) / W0 l (β l) p ≤ Real.exp (-2 * Ql) := by
      rw [div_le_iff₀ hW0_pos]
      calc Real.exp (-(u l * L) / 2) * Zstar l (β l / 2)
          ≤ Real.exp (-(u l * L) / 2) * Real.exp (4 * CZ * Ql) :=
            mul_le_mul_of_nonneg_left hZstar_l (Real.exp_pos _).le
        _ = Real.exp (-(C1 / 2 - 4 * CZ) * Ql) := by
            rw [← Real.exp_add, huL, show -(C1 * Ql) / 2 + 4 * CZ * Ql = -(C1 / 2 - 4 * CZ) * Ql by ring]
        _ ≤ Real.exp (-2 * Ql + -2 * Real.pi ^ 2 * C * Ql) := by
            apply Real.exp_le_exp.mpr
            have hQpos : 0 < Ql := Real.rpow_pos_of_pos (hu_pos l) _
            have hC1_ge : 2 * Real.pi ^ 2 * C + 4 * CZ + 2 ≤ C1 / 2 := by dsimp [C1]; linarith only [hCP]
            have hmul := mul_le_mul_of_nonneg_right hC1_ge hQpos.le
            linarith only [hmul,
              show -(C1 / 2 - 4 * CZ) * Ql = -(C1 / 2 * Ql) + 4 * CZ * Ql by ring,
              show (2 * Real.pi ^ 2 * C + 4 * CZ + 2) * Ql =
                2 * Real.pi ^ 2 * C * Ql + 4 * CZ * Ql + 2 * Ql by ring]
        _ = Real.exp (-2 * Ql) * Real.exp (-2 * Real.pi ^ 2 * C * Ql) := Real.exp_add _ _
        _ ≤ Real.exp (-2 * Ql) * W0 l (β l) p := mul_le_mul_of_nonneg_left hW0_lb (Real.exp_pos _).le
    have huδL : u l * (δ * L / (1 - δ)) ≤ (ε / 4) * (u l) ^ ((1 : ℝ) / 2) := by
      have h1 : δ * L / (1 - δ) ≤ 2 * δ * L := by
        have hpos : 0 < 1 - δ := by linarith only [hδ_half]
        rw [div_le_iff₀ hpos]
        have hδnn : 0 ≤ δ :=
          mul_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) p])
            (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
              (Real.rpow_pos_of_pos hLpos ((3 : ℝ) / 2)).le) hVpos.le)
        have hnn : 0 ≤ δ * L := mul_nonneg hδnn hLpos.le
        have hmul := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * (1 - δ) by linarith only [hδ_half]) hnn
        linarith only [hmul, show δ * L * (2 * (1 - δ)) = 2 * δ * L * (1 - δ) by ring]
      have h2 : u l * (δ * L / (1 - δ)) ≤ 2 * u l * L * (Aδ * (u l) ^ (-(45 : ℝ) / 4) / (V (torus l) : ℝ)) := by
        calc u l * (δ * L / (1 - δ))
            ≤ u l * (2 * δ * L) := mul_le_mul_of_nonneg_left h1 (hu_pos l).le
          _ = 2 * u l * L * δ := by ring
          _ ≤ 2 * u l * L * (Aδ * (u l) ^ (-(45 : ℝ) / 4) / (V (torus l) : ℝ)) :=
              mul_le_mul_of_nonneg_left hδ_le_max (mul_nonneg (mul_nonneg (by norm_num) (hu_pos l).le) hLpos.le)
      have heq : 2 * u l * L * (Aδ * (u l) ^ (-(45 : ℝ) / 4) / (V (torus l) : ℝ)) =
          ((2 * C1 * Aδ) * (u l) ^ (13 : ℝ) * ((R l * (u l) ^ ((35 : ℝ) / 4))⁻¹) ^ 3) * (u l) ^ ((1 : ℝ) / 2) := by
        rw [V_eq_R_pow, inv_pow, mul_pow, ← Real.rpow_mul_natCast (hu_pos l).le, div_eq_mul_inv, mul_inv]
        dsimp [L]
        have hpow : u l * (u l) ^ (-(5 : ℝ) / 2) * (u l) ^ (-(45 : ℝ) / 4) =
            (u l) ^ (13 : ℝ) * ((u l) ^ ((35 : ℝ) / 4 * (3 : ℕ)))⁻¹ * (u l) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_neg (hu_pos l).le]
          nth_rw 1 [← Real.rpow_one (u l)]
          rw [← Real.rpow_add (hu_pos l), ← Real.rpow_add (hu_pos l), ← Real.rpow_add (hu_pos l),
            ← Real.rpow_add (hu_pos l),
            show (1 : ℝ) + -(5 : ℝ) / 2 + -(45 : ℝ) / 4 = (13 : ℝ) + -((35 : ℝ) / 4 * (3 : ℕ)) + (1 : ℝ) / 2 by norm_num]
        linear_combination (2 * C1 * Aδ * (R l ^ 3)⁻¹) * hpow
      rw [heq] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right hδLbd.le (Real.rpow_pos_of_pos (hu_pos l) _).le)
    have hdiv_lo : 1 - Real.exp (-2 * Ql) ≤
        Real.exp (u l * (δ * L / (1 - δ))) * (W (torus l) (β l) p / W0 l (β l) p) := by
      have hspec_lo' : W0 l (β l) p - Real.exp (-(u l * L) / 2) * Zstar l (β l / 2) ≤
          Real.exp (u l * (δ * L / (1 - δ))) * W (torus l) (β l) p := hspec_lo
      have h1 := div_le_div_of_nonneg_right hspec_lo' hW0_pos.le
      rw [sub_div, div_self hW0_pos.ne', mul_div_assoc (Real.exp (u l * (δ * L / (1 - δ))))] at h1
      linarith only [h1, htail_free]
    have hmul_neg := mul_le_mul_of_nonneg_left hdiv_lo (Real.exp_pos (-(u l * (δ * L / (1 - δ))))).le
    rw [← mul_assoc (Real.exp (-(u l * (δ * L / (1 - δ))))), ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul] at hmul_neg
    have hexp_ge : 1 - (ε / 4) * (u l) ^ ((1 : ℝ) / 2) ≤ Real.exp (-(u l * (δ * L / (1 - δ)))) := by
      linarith only [huδL, Real.add_one_le_exp (-(u l * (δ * L / (1 - δ))))]
    have hprod_ge : 1 - ε * (u l) ^ ((1 : ℝ) / 2) ≤
        Real.exp (-(u l * (δ * L / (1 - δ)))) * (1 - Real.exp (-2 * Ql)) := by
      have h1m_nn : 0 ≤ 1 - Real.exp (-2 * Ql) := by
        have hQpos : 0 < Ql := Real.rpow_pos_of_pos (hu_pos l) _
        have hle1 : Real.exp (-2 * Ql) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hQpos])
        linarith only [hle1]
      have h1 := mul_le_mul_of_nonneg_right hexp_ge h1m_nn
      have h2 : 1 - (ε / 4) * (u l) ^ ((1 : ℝ) / 2) - Real.exp (-2 * Ql) ≤
          (1 - (ε / 4) * (u l) ^ ((1 : ℝ) / 2)) * (1 - Real.exp (-2 * Ql)) := by
        have hnn : 0 ≤ (ε / 4) * (u l) ^ ((1 : ℝ) / 2) * Real.exp (-2 * Ql) :=
          mul_nonneg (mul_nonneg (by linarith only [hε]) (Real.rpow_pos_of_pos (hu_pos l) ((1 : ℝ) / 2)).le)
            (Real.exp_pos _).le
        linarith only [hnn, show (1 - (ε / 4) * (u l) ^ ((1 : ℝ) / 2)) * (1 - Real.exp (-2 * Ql)) =
          1 - (ε / 4) * (u l) ^ ((1 : ℝ) / 2) - Real.exp (-2 * Ql) +
          (ε / 4) * (u l) ^ ((1 : ℝ) / 2) * Real.exp (-2 * Ql) by ring]
      have hεu : 0 < ε * (u l) ^ ((1 : ℝ) / 2) := mul_pos hε (Real.rpow_pos_of_pos (hu_pos l) _)
      linarith only [h1, h2, hexp_le, hεu]
    exact hprod_ge.trans hmul_neg
  rw [abs_le]
  exact ⟨by linarith only [hW_lower], by linarith only [hW_upper]⟩

/-! ### High-deficit tails for physical `W` and free `p0`, partition ratio `Z / ((V+1) Zstar)`,
    uniform `(Lp1)` ratio `pr / p0`, and expectation comparison `u (ma - m0) → 0` -/

private lemma high_deficit_phys_tails {β : ℕ → ℝ} (hβ_pos : ∀ l, 0 < β l)
    (hu0 : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0))
    {CP C0 : ℝ} (hCP : 0 < CP) (hC0_bd : 96 * (CP + 3) + 1 ≤ C0)
    (htopZ : ∀ᶠ l in atTop, topZ (torus l) (β l / 2) 0 ≤ Real.exp (CP * (β l / R l ^ 2) ^ (-(3 : ℝ) / 2))) :
    let u := fun l => β l / R l ^ 2
    ∀ᶠ l in atTop,
      let Ql := (u l) ^ (-(3 : ℝ) / 2)
      let P := Nat.floor (C0 * (u l) ^ (-(5 : ℝ) / 2))
      (∑ p ∈ (Finset.range (V (torus l) / 2 + 1)).filter (P < ·), W (torus l) (β l) p) ≤
        Real.exp (-2 * Ql) ∧
      u l * (∑ p ∈ (Finset.range (V (torus l) / 2 + 1)).filter (P < ·), (p : ℝ) * W (torus l) (β l) p) ≤
        96 * Real.exp (-2 * Ql) := by
  intro u
  have hu_pos : ∀ l, 0 < u l := fun l => div_pos (hβ_pos l) (pow_pos (R_pos l) 2)
  have hQ_top : Tendsto (fun l => (u l) ^ (-(3 : ℝ) / 2)) atTop atTop := by
    simpa [neg_div] using tendsto_rpow_neg_atTop hu_pos hu0 (by norm_num : (0 : ℝ) < 3 / 2)
  filter_upwards [htopZ, hu0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hQ_top.eventually (eventually_ge_atTop (1 : ℝ))] with l htopZ_l hu1 hQ1
  set Ql : ℝ := (u l) ^ (-(3 : ℝ) / 2)
  set P : ℕ := Nat.floor (C0 * (u l) ^ (-(5 : ℝ) / 2))
  have hRpos : 0 < R l := R_pos l
  have hP_ge : C0 * (u l) ^ (-(5 : ℝ) / 2) - 1 ≤ (P : ℝ) := by
    have := Nat.lt_floor_add_one (C0 * (u l) ^ (-(5 : ℝ) / 2)); dsimp [P]; linarith
  have huP_ge : C0 * Ql - 1 ≤ u l * (P : ℝ) := by
    have h1 : u l * (C0 * (u l) ^ (-(5 : ℝ) / 2) - 1) ≤ u l * (P : ℝ) :=
      mul_le_mul_of_nonneg_left hP_ge (hu_pos l).le
    have huC0 : u l * (C0 * (u l) ^ (-(5 : ℝ) / 2)) = C0 * Ql := by
      dsimp [Ql]
      calc u l * (C0 * (u l) ^ (-(5 : ℝ) / 2))
          = C0 * ((u l) ^ (1 : ℝ) * (u l) ^ (-(5 : ℝ) / 2)) := by rw [Real.rpow_one]; ring
        _ = C0 * (u l) ^ (-(3 : ℝ) / 2) := by
            rw [← Real.rpow_add (hu_pos l), show (1 : ℝ) + -(5 : ℝ) / 2 = -(3 : ℝ) / 2 by norm_num]
    linarith
  have hcmp := torus_compare l
  have hKpos : 0 < 24 * R l ^ 2 := by positivity
  have hshift_eq : β l / 2 + (24 * R l ^ 2) * (u l / 48) ≤ β l := by
    dsimp [u]; field_simp [hRpos.ne']; linarith
  have hphys1 : (∑ p ∈ (Finset.range (V (torus l) / 2 + 1)).filter (P < ·), W (torus l) (β l) p) ≤
      Real.exp (-2 * Ql) := by
    have ht := hcmp.tail hKpos (s := β l / 2) (t := β l) (a := u l / 48) (b := 0)
      (by have := hu_pos l; positivity) le_rfl hshift_eq P
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at ht
    refine ht.trans ?_
    calc Real.exp (-(u l / 48) * (P : ℝ)) * topZ (torus l) (β l / 2) 0
        ≤ Real.exp (-(u l / 48) * (P : ℝ)) * Real.exp (CP * Ql) :=
          mul_le_mul_of_nonneg_left htopZ_l (Real.exp_pos _).le
      _ = Real.exp (-(u l * (P : ℝ)) / 48 + CP * Ql) := by
          rw [← Real.exp_add, show -(u l / 48) * (P : ℝ) + CP * Ql = -(u l * (P : ℝ)) / 48 + CP * Ql by ring]
      _ ≤ Real.exp (-2 * Ql) := by
          apply Real.exp_le_exp.mpr
          have h96 : 96 * (CP * Ql) + 289 * Ql ≤ C0 * Ql := by
            have h := mul_le_mul_of_nonneg_right hC0_bd (by linarith : 0 ≤ Ql)
            linarith [show (96 * (CP + 3) + 1) * Ql = 96 * (CP * Ql) + 289 * Ql by ring]
          have hCPQ : 0 < CP * Ql := mul_pos hCP (by linarith)
          linarith
  have hphys2 : u l * (∑ p ∈ (Finset.range (V (torus l) / 2 + 1)).filter (P < ·), (p : ℝ) * W (torus l) (β l) p) ≤
      96 * Real.exp (-2 * Ql) := by
    have hstep1 : (u l / 96) * (∑ p ∈ (Finset.range (V (torus l) / 2 + 1)).filter (P < ·), (p : ℝ) * W (torus l) (β l) p) ≤
        Real.exp (-(u l * (P : ℝ)) / 96) * topZ (torus l) (β l) (-(u l / 48)) := by
      rw [Finset.mul_sum, topZ, Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun p hp => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q hq _ =>
          mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le
            (W_pos (by rw [Finset.mem_range] at hq; omega) _).le))
      have hpP : (P : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.le
      have hp2 : 2 * p ≤ V (torus l) := by have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1; omega
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_right ?_ (W_pos hp2 _).le
      have hxe : u l / 96 * (p : ℝ) ≤ Real.exp (u l / 96 * (p : ℝ)) := by
        linarith [Real.add_one_le_exp (u l / 96 * (p : ℝ))]
      refine hxe.trans (Real.exp_le_exp.mpr ?_)
      have : u l * (P : ℝ) ≤ u l * (p : ℝ) := mul_le_mul_of_nonneg_left hpP (hu_pos l).le
      linarith
    have hsh : topZ (torus l) (β l) (-(u l / 48)) ≤ topZ (torus l) (β l / 2) 0 := by
      have h := hcmp.shift hKpos (s := β l / 2) (t := β l) (a := u l / 48) (by have := hu_pos l; positivity) hshift_eq (-(u l / 48))
      rwa [neg_add_cancel] at h
    have hcomb : (u l / 96) * (∑ p ∈ (Finset.range (V (torus l) / 2 + 1)).filter (P < ·), (p : ℝ) * W (torus l) (β l) p) ≤
        Real.exp (-2 * Ql) := by
      calc _ ≤ Real.exp (-(u l * (P : ℝ)) / 96) * topZ (torus l) (β l / 2) 0 :=
            hstep1.trans (mul_le_mul_of_nonneg_left hsh (Real.exp_pos _).le)
        _ ≤ Real.exp (-(u l * (P : ℝ)) / 96) * Real.exp (CP * Ql) :=
            mul_le_mul_of_nonneg_left htopZ_l (Real.exp_pos _).le
        _ = Real.exp (-(u l * (P : ℝ)) / 96 + CP * Ql) := by rw [← Real.exp_add]
        _ ≤ Real.exp (-2 * Ql) := by
            apply Real.exp_le_exp.mpr
            have h96 : 96 * (CP * Ql) + 289 * Ql ≤ C0 * Ql := by
              have h := mul_le_mul_of_nonneg_right hC0_bd (by linarith : 0 ≤ Ql)
              linarith [show (96 * (CP + 3) + 1) * Ql = 96 * (CP * Ql) + 289 * Ql by ring]
            linarith
    linarith
  exact ⟨hphys1, hphys2⟩

private lemma high_deficit_free_tails {β : ℕ → ℝ} (hβ_pos : ∀ l, 0 < β l)
    (hu0 : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0))
    {CZ C0 : ℝ} (hCZ : 0 < CZ) (hC0_bd : 4 * CZ + 4 ≤ C0)
    (hZstar : ∀ l t, 0 < t → Zstar l t ≤ Real.exp (CZ * (t / R l ^ 2) ^ (-(3 : ℝ) / 2))) :
    let u := fun l => β l / R l ^ 2
    ∀ᶠ l in atTop,
      let Ql := (u l) ^ (-(3 : ℝ) / 2)
      let P := Nat.floor (C0 * (u l) ^ (-(5 : ℝ) / 2))
      (∑' k : ℕ, if P < k then p0 l (β l) k else 0) ≤ Real.exp (-2 * Ql) ∧
      u l * (∑' k : ℕ, if P < k then (k : ℝ) * p0 l (β l) k else 0) ≤ Real.exp (-2 * Ql) := by
  intro u
  have hu_pos : ∀ l, 0 < u l := fun l => div_pos (hβ_pos l) (pow_pos (R_pos l) 2)
  have hQ_top : Tendsto (fun l => (u l) ^ (-(3 : ℝ) / 2)) atTop atTop := by
    simpa [neg_div] using tendsto_rpow_neg_atTop hu_pos hu0 (by norm_num : (0 : ℝ) < 3 / 2)
  filter_upwards [hu0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hQ_top.eventually (eventually_ge_atTop (1 : ℝ))] with l hu1 hQ1
  set Ql : ℝ := (u l) ^ (-(3 : ℝ) / 2)
  set P : ℕ := Nat.floor (C0 * (u l) ^ (-(5 : ℝ) / 2))
  have hP_ge : C0 * (u l) ^ (-(5 : ℝ) / 2) - 1 ≤ (P : ℝ) := by
    have := Nat.lt_floor_add_one (C0 * (u l) ^ (-(5 : ℝ) / 2)); dsimp [P]; linarith
  have huP_ge : C0 * Ql - 1 ≤ u l * (P : ℝ) := by
    have h1 : u l * (C0 * (u l) ^ (-(5 : ℝ) / 2) - 1) ≤ u l * (P : ℝ) :=
      mul_le_mul_of_nonneg_left hP_ge (hu_pos l).le
    have huC0 : u l * (C0 * (u l) ^ (-(5 : ℝ) / 2)) = C0 * Ql := by
      dsimp [Ql]
      calc u l * (C0 * (u l) ^ (-(5 : ℝ) / 2))
          = C0 * ((u l) ^ (1 : ℝ) * (u l) ^ (-(5 : ℝ) / 2)) := by rw [Real.rpow_one]; ring
        _ = C0 * (u l) ^ (-(3 : ℝ) / 2) := by
            rw [← Real.rpow_add (hu_pos l), show (1 : ℝ) + -(5 : ℝ) / 2 = -(3 : ℝ) / 2 by norm_num]
    linarith
  have htilt := p0_exp_tilt_le (l := l) (hβ_pos l)
  have htilt_sum : Summable (fun k : ℕ => p0 l (β l) k * Real.exp (4 * u l * (k : ℝ))) := htilt.1.summable
  have hZstar_l : Zstar l (β l / 2) ≤ Real.exp (4 * CZ * Ql) := by
    refine (hZstar l (β l / 2) (by have := hβ_pos l; positivity)).trans (Real.exp_le_exp.mpr ?_)
    have heq : (β l / 2 / R l ^ 2) ^ (-(3 : ℝ) / 2) = (2 : ℝ) ^ ((3 : ℝ) / 2) * Ql := by
      rw [show β l / 2 / R l ^ 2 = u l / 2 by dsimp [u]; ring,
        Real.div_rpow (hu_pos l).le (by norm_num : (0 : ℝ) ≤ 2),
        div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num; dsimp [Ql]; ring
    have h2le : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 4 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (3 : ℝ) / 2 ≤ 2)
      norm_num at this; exact this
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2le (by linarith : 0 ≤ Ql)) hCZ.le
    linarith
  have hC0Q : 4 * (CZ * Ql) + 4 * Ql ≤ C0 * Ql := by
    have h := mul_le_mul_of_nonneg_right hC0_bd (by linarith : 0 ≤ Ql)
    linarith [show (4 * CZ + 4) * Ql = 4 * (CZ * Ql) + 4 * Ql by ring]
  have hCZQ : 0 < CZ * Ql := mul_pos hCZ (by linarith)
  have hfree1 : (∑' k : ℕ, if P < k then p0 l (β l) k else 0) ≤ Real.exp (-2 * Ql) := by
    have hmaj : ∀ k : ℕ, (if P < k then p0 l (β l) k else 0) ≤
        Real.exp (-4 * (u l * (P : ℝ))) * (p0 l (β l) k * Real.exp (4 * u l * (k : ℝ))) := by
      intro k
      split_ifs with hk
      · have hp_le : (P : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.le
        rw [mul_left_comm, ← Real.exp_add]
        have hex : 1 ≤ Real.exp (-4 * (u l * (P : ℝ)) + 4 * u l * (k : ℝ)) := by
          rw [Real.one_le_exp_iff]
          have := mul_le_mul_of_nonneg_left hp_le (hu_pos l).le; linarith
        have hmul := mul_le_mul_of_nonneg_left hex (p0_pos (l := l) (hβ_pos l) k).le
        linarith
      · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (p0_pos (hβ_pos l) k).le (Real.exp_pos _).le)
    have hsumm : Summable (fun k : ℕ => if P < k then p0 l (β l) k else 0) :=
      Summable.of_nonneg_of_le (fun k => by split_ifs <;> [exact (p0_pos (hβ_pos l) k).le; exact le_rfl])
        hmaj (htilt_sum.mul_left _)
    calc ∑' k : ℕ, (if P < k then p0 l (β l) k else 0)
        ≤ ∑' k : ℕ, Real.exp (-4 * (u l * (P : ℝ))) * (p0 l (β l) k * Real.exp (4 * u l * (k : ℝ))) :=
          hsumm.tsum_le_tsum hmaj (htilt_sum.mul_left _)
      _ = Real.exp (-4 * (u l * (P : ℝ))) * ∑' k : ℕ, p0 l (β l) k * Real.exp (4 * u l * (k : ℝ)) :=
          tsum_mul_left
      _ ≤ Real.exp (-4 * (u l * (P : ℝ))) * Zstar l (β l / 2) :=
          mul_le_mul_of_nonneg_left htilt.2 (Real.exp_pos _).le
      _ ≤ Real.exp (-4 * (u l * (P : ℝ))) * Real.exp (4 * CZ * Ql) :=
          mul_le_mul_of_nonneg_left hZstar_l (Real.exp_pos _).le
      _ = Real.exp (-4 * (u l * (P : ℝ)) + 4 * CZ * Ql) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-2 * Ql) := Real.exp_le_exp.mpr (by linarith)
  have hfree2 : u l * (∑' k : ℕ, if P < k then (k : ℝ) * p0 l (β l) k else 0) ≤ Real.exp (-2 * Ql) := by
    have hmaj : ∀ k : ℕ, u l * (if P < k then (k : ℝ) * p0 l (β l) k else 0) ≤
        Real.exp (-3 * (u l * (P : ℝ))) * (p0 l (β l) k * Real.exp (4 * u l * (k : ℝ))) := by
      intro k
      split_ifs with hk
      · have hp_le : (P : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.le
        have hxe : u l * (k : ℝ) ≤ Real.exp (u l * (k : ℝ)) := by linarith [Real.add_one_le_exp (u l * (k : ℝ))]
        have h1 : u l * ((k : ℝ) * p0 l (β l) k) ≤ Real.exp (u l * (k : ℝ)) * p0 l (β l) k := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hxe (p0_pos (hβ_pos l) k).le
        refine h1.trans ?_
        rw [mul_left_comm, mul_comm (Real.exp (u l * (k : ℝ))), ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (p0_pos (hβ_pos l) k).le
        have := mul_le_mul_of_nonneg_left hp_le (hu_pos l).le; linarith
      · rw [mul_zero]
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (p0_pos (hβ_pos l) k).le (Real.exp_pos _).le)
    have hsumm : Summable (fun k : ℕ => u l * (if P < k then (k : ℝ) * p0 l (β l) k else 0)) :=
      Summable.of_nonneg_of_le (fun k => by
        split_ifs <;> [exact mul_nonneg (hu_pos l).le (mul_nonneg (Nat.cast_nonneg k) (p0_pos (hβ_pos l) k).le);
          exact le_of_eq (mul_zero _).symm])
        hmaj (htilt_sum.mul_left _)
    rw [← tsum_mul_left]
    calc ∑' k : ℕ, u l * (if P < k then (k : ℝ) * p0 l (β l) k else 0)
        ≤ ∑' k : ℕ, Real.exp (-3 * (u l * (P : ℝ))) * (p0 l (β l) k * Real.exp (4 * u l * (k : ℝ))) :=
          hsumm.tsum_le_tsum hmaj (htilt_sum.mul_left _)
      _ = Real.exp (-3 * (u l * (P : ℝ))) * ∑' k : ℕ, p0 l (β l) k * Real.exp (4 * u l * (k : ℝ)) :=
          tsum_mul_left
      _ ≤ Real.exp (-3 * (u l * (P : ℝ))) * Real.exp (4 * CZ * Ql) :=
          mul_le_mul_of_nonneg_left (htilt.2.trans hZstar_l) (Real.exp_pos _).le
      _ = Real.exp (-3 * (u l * (P : ℝ)) + 4 * CZ * Ql) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-2 * Ql) := Real.exp_le_exp.mpr (by linarith)
  exact ⟨hfree1, hfree2⟩

lemma high_deficit_tails {β : ℕ → ℝ} (hβ_pos : ∀ l, 0 < β l)
    (hu0 : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0))
    (hRu : Tendsto (fun l => R l * (β l / R l ^ 2) ^ ((35 : ℝ) / 4)) atTop atTop) :
    let u := fun l => β l / R l ^ 2
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ᶠ l in atTop,
      let Ql := (u l) ^ (-(3 : ℝ) / 2)
      let P := Nat.floor (C0 * (u l) ^ (-(5 : ℝ) / 2))
      (∑ p ∈ (Finset.range (V (torus l) / 2 + 1)).filter (P < ·), W (torus l) (β l) p) ≤
        Real.exp (-2 * Ql) ∧
      u l * (∑ p ∈ (Finset.range (V (torus l) / 2 + 1)).filter (P < ·), (p : ℝ) * W (torus l) (β l) p) ≤
        96 * Real.exp (-2 * Ql) ∧
      (∑' k : ℕ, if P < k then p0 l (β l) k else 0) ≤ Real.exp (-2 * Ql) ∧
      u l * (∑' k : ℕ, if P < k then (k : ℝ) * p0 l (β l) k else 0) ≤ Real.exp (-2 * Ql) := by
  intro u
  obtain ⟨CZ, hCZ, hZstar⟩ := Zstar_le_exp
  obtain ⟨CP, hCP, htopZ⟩ := topZ_half_bound hβ_pos hu0 hRu
  set C0 : ℝ := max (96 * (CP + 3)) (4 * CZ + 3) + 1
  have hC0_pos : 0 < C0 := by dsimp [C0]; positivity
  refine ⟨C0, hC0_pos, ?_⟩
  have hphys := high_deficit_phys_tails hβ_pos hu0 hCP (C0 := C0)
    (by dsimp [C0]; linarith [le_max_left (96 * (CP + 3)) (4 * CZ + 3)]) htopZ
  have hfree := high_deficit_free_tails hβ_pos hu0 hCZ (C0 := C0)
    (by dsimp [C0]; linarith [le_max_right (96 * (CP + 3)) (4 * CZ + 3)]) hZstar
  filter_upwards [hphys, hfree] with l hp hf
  exact ⟨hp.1, hp.2, hf.1, hf.2⟩

lemma Zstar_ge_one {l : ℕ} {t : ℝ} (ht : 0 < t) : 1 ≤ Zstar l t := by
  have hsum := hasSum_p0_one (l := l) ht
  have hp0 : p0 l t 0 ≤ 1 := by
    have := hsum.summable.sum_le_tsum ({0} : Finset ℕ) (fun k _ => (p0_pos ht k).le)
    rwa [Finset.sum_singleton, hsum.tsum_eq] at this
  have hW0 : W0 l t 0 = 1 := by
    rw [W0_eq_W0Sub]
    unfold W0Sub
    have huniq : Unique {n : ↥(Finset.univ : Finset (NonzeroX l)) → Fin 1 // ∑ x, (n x).val = 0} :=
      { default := ⟨fun _ => ⟨0, by omega⟩, by simp⟩
        uniq := fun ⟨n, _⟩ => by ext x; exact show (n x).val = 0 from Nat.lt_one_iff.mp (n x).2 }
    rw [Fintype.sum_unique]; simp
  rw [p0, hW0] at hp0
  exact (div_le_one (Zstar_pos ht)).mp hp0

/-- Partition ratio `Z / ((V + 1) * Zstar) = 1 + o(u^{1/2})`. -/
theorem Z_div_Zstar_o_sqrt_u {β : ℕ → ℝ} (hβ_pos : ∀ l, 0 < β l)
    (hu0 : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0))
    (hRu : Tendsto (fun l => R l * (β l / R l ^ 2) ^ ((35 : ℝ) / 4)) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l in atTop,
      |Z (torus l) (β l) / (((V (torus l) : ℝ) + 1) * Zstar l (β l)) - 1| ≤
        ε * (β l / R l ^ 2) ^ ((1 : ℝ) / 2) := by
  let u : ℕ → ℝ := fun l => β l / R l ^ 2
  have hu_pos : ∀ l, 0 < u l := fun l => div_pos (hβ_pos l) (pow_pos (R_pos l) 2)
  obtain ⟨C0, hC0, htails⟩ := high_deficit_tails hβ_pos hu0 hRu
  obtain ⟨NW, hNW⟩ := W_div_W0_uniform hβ_pos hu0 hRu hC0 (show 0 < ε / 4 by positivity)
  have hInvRu3 : Tendsto (fun l => ((R l * (u l) ^ ((35 : ℝ) / 4))⁻¹) ^ 3) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hRu).pow 3
  have hP_V : Tendsto (fun l => (2 * C0) * (u l) ^ (-(5 : ℝ) / 2) / ((V (torus l) : ℝ) + 1) * (u l) ^ (-(1 : ℝ) / 2))
      atTop (𝓝 0) := by
    have hdom : Tendsto (fun l => (2 * C0) * ((u l) ^ ((93 : ℝ) / 4) * ((R l * (u l) ^ ((35 : ℝ) / 4))⁻¹) ^ 3))
        atTop (𝓝 0) := by
      have hu93 := tendsto_rpow_pos_zero hu_pos hu0 (by norm_num : (0 : ℝ) < 93 / 4)
      simpa using (hu93.mul hInvRu3).const_mul (2 * C0)
    refine squeeze_zero (fun l => by have := hu_pos l; positivity) (fun l => ?_) hdom
    have hVpos : (0 : ℝ) < (V (torus l) : ℝ) := by rw [V_eq_R_pow]; exact pow_pos (R_pos l) 3
    have hle1 : 2 * C0 * (u l) ^ (-(5 : ℝ) / 2) / ((V (torus l) : ℝ) + 1) * (u l) ^ (-(1 : ℝ) / 2) ≤
        2 * C0 * (u l) ^ (-(5 : ℝ) / 2) / (V (torus l) : ℝ) * (u l) ^ (-(1 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by have := hu_pos l; positivity) hVpos (by linarith))
        (Real.rpow_pos_of_pos (hu_pos l) _).le
    refine hle1.trans_eq ?_
    rw [V_eq_R_pow, div_eq_mul_inv, inv_pow, mul_pow, ← Real.rpow_mul_natCast (hu_pos l).le, mul_inv]
    have hpow : (u l) ^ (-(5 : ℝ) / 2) * (u l) ^ (-(1 : ℝ) / 2) =
        (u l) ^ ((93 : ℝ) / 4) * ((u l) ^ ((35 : ℝ) / 4 * (3 : ℕ)))⁻¹ := by
      rw [← Real.rpow_neg (hu_pos l).le, ← Real.rpow_add (hu_pos l), ← Real.rpow_add (hu_pos l)]
      congr 1; norm_num
    linear_combination (2 * C0 * (R l ^ 3)⁻¹) * hpow
  have hexp_sm : Tendsto (fun l => Real.exp (-2 * (u l) ^ (-(3 : ℝ) / 2)) * (u l) ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
    simpa [neg_div] using tendsto_exp_neg_Q_mul_rpow hu_pos hu0 (by norm_num : (0 : ℝ) < 2) ((1 : ℝ) / 2)
  filter_upwards [htails, eventually_ge_atTop NW,
    hP_V.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 4)),
    hexp_sm.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 4)),
    hu0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with l ht hl hPV hexp hu1
  set P : ℕ := Nat.floor (C0 * (u l) ^ (-(5 : ℝ) / 2))
  set Ql : ℝ := (u l) ^ (-(3 : ℝ) / 2)
  have hP_le : (P : ℝ) ≤ C0 * (u l) ^ (-(5 : ℝ) / 2) := Nat.floor_le (by have := hu_pos l; positivity)
  have hV1pos_pre : 0 < (V (torus l) : ℝ) + 1 := by positivity
  have hPV_bd : 2 * (P : ℝ) / ((V (torus l) : ℝ) + 1) ≤ (ε / 4) * (u l) ^ ((1 : ℝ) / 2) := by
    have h1 : 2 * (P : ℝ) / ((V (torus l) : ℝ) + 1) ≤ 2 * C0 * (u l) ^ (-(5 : ℝ) / 2) / ((V (torus l) : ℝ) + 1) :=
      div_le_div_of_nonneg_right (by linarith) hV1pos_pre.le
    have h2 := mul_lt_mul_of_pos_right hPV (Real.rpow_pos_of_pos (hu_pos l) ((1 : ℝ) / 2))
    have hid : (u l) ^ (-(1 : ℝ) / 2) * (u l) ^ ((1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (hu_pos l)]; norm_num
    rw [mul_assoc, hid, mul_one] at h2
    linarith
  have hexp_bd : Real.exp (-2 * Ql) ≤ (ε / 4) * (u l) ^ ((1 : ℝ) / 2) := by
    have h2 := mul_lt_mul_of_pos_right hexp (Real.rpow_pos_of_pos (hu_pos l) ((1 : ℝ) / 2))
    have hid : (u l) ^ (-(1 : ℝ) / 2) * (u l) ^ ((1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (hu_pos l)]; norm_num
    rw [mul_assoc, hid, mul_one] at h2
    exact h2.le
  have hP_V2 : 2 * P ≤ V (torus l) / 2 := (hNW l hl P hP_le).1
  have hP_range : P < V (torus l) / 2 + 1 := by omega
  have hZpos : 0 < Zstar l (β l) := Zstar_pos (hβ_pos l)
  have hV1pos : 0 < (V (torus l) : ℝ) + 1 := by positivity
  -- Express `Z / ((V+1) Zstar)` via `Z_multiplicity` split at `P`!
  have hZ_eq : Z (torus l) (β l) / (((V (torus l) : ℝ) + 1) * Zstar l (β l)) =
      (∑ p ∈ Finset.range (P + 1), (1 - 2 * (p : ℝ) / ((V (torus l) : ℝ) + 1)) * (W (torus l) (β l) p / Zstar l (β l))) +
      (∑ p ∈ (Finset.range (V (torus l) / 2 + 1)).filter (P < ·),
        (1 - 2 * (p : ℝ) / ((V (torus l) : ℝ) + 1)) * (W (torus l) (β l) p / Zstar l (β l))) := by
    rw [Z_multiplicity, Finset.sum_div]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (V (torus l) / 2 + 1)) (fun p => p ≤ P)]
    have hfilt1 : (Finset.range (V (torus l) / 2 + 1)).filter (fun p => p ≤ P) = Finset.range (P + 1) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have hfilt2 : (Finset.range (V (torus l) / 2 + 1)).filter (fun p => ¬ p ≤ P) =
        (Finset.range (V (torus l) / 2 + 1)).filter (P < ·) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt1, hfilt2]
    have hterm : ∀ p : ℕ, (((V (torus l) : ℝ) - 2 * (p : ℝ) + 1) * W (torus l) (β l) p) /
        (((V (torus l) : ℝ) + 1) * Zstar l (β l)) =
        (1 - 2 * (p : ℝ) / ((V (torus l) : ℝ) + 1)) * (W (torus l) (β l) p / Zstar l (β l)) := fun p => by
      field_simp [hV1pos.ne', hZpos.ne']; ring
    simp_rw [hterm]
  -- Free mass on `Finset.range (P + 1)` equals `1 - free_tail`!
  have hfree_sum : (∑ p ∈ Finset.range (P + 1), p0 l (β l) p) +
      (∑' k : ℕ, if P < k then p0 l (β l) k else 0) = 1 := by
    have h1 := hasSum_p0_one (l := l) (hβ_pos l)
    have hsplit : (∑' k : ℕ, p0 l (β l) k) =
        (∑ p ∈ Finset.range (P + 1), p0 l (β l) p) +
        (∑' k : ℕ, if P < k then p0 l (β l) k else 0) := by
      have hsub : (∑' k : ℕ, if P < k then p0 l (β l) k else 0) =
          ∑' k : ℕ, (p0 l (β l) k - if k ≤ P then p0 l (β l) k else 0) := by
        congr 1; funext k; by_cases h : P < k
        · have hn : ¬ k ≤ P := by omega
          simp [h, hn]
        · have hn : k ≤ P := by omega
          simp [h, hn]
      have hfin_sum : HasSum (fun k : ℕ => if k ≤ P then p0 l (β l) k else 0)
          (∑ p ∈ Finset.range (P + 1), p0 l (β l) p) := by
        have h : HasSum (fun k : ℕ => if k ≤ P then p0 l (β l) k else 0)
            (∑ p ∈ Finset.range (P + 1), if p ≤ P then p0 l (β l) p else 0) :=
          hasSum_sum_of_ne_finset_zero (s := Finset.range (P + 1))
            (fun k hk => by simp [Finset.mem_range] at hk; simp [show ¬ k ≤ P by omega])
        have heq : ∑ p ∈ Finset.range (P + 1), (if p ≤ P then p0 l (β l) p else 0) =
            ∑ p ∈ Finset.range (P + 1), p0 l (β l) p :=
          Finset.sum_congr rfl fun p hp => by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)]
        rwa [heq] at h
      rw [hsub, (h1.sub hfin_sum).tsum_eq, h1.tsum_eq]; ring
    rw [← hsplit, h1.tsum_eq]
  have hfree_low_le1 : ∑ p ∈ Finset.range (P + 1), p0 l (β l) p ≤ 1 := by
    have hnn : 0 ≤ ∑' k : ℕ, if P < k then p0 l (β l) k else 0 :=
      tsum_nonneg fun k => by split_ifs <;> [exact (p0_pos (hβ_pos l) k).le; exact le_rfl]
    linarith
  have hfree_low_ge : 1 - Real.exp (-2 * Ql) ≤ ∑ p ∈ Finset.range (P + 1), p0 l (β l) p := by
    linarith [ht.2.2.1]
  -- Compare low sum with `∑ p ∈ range (P+1), p0 p`
  have hlow_diff : |(∑ p ∈ Finset.range (P + 1),
      (1 - 2 * (p : ℝ) / ((V (torus l) : ℝ) + 1)) * (W (torus l) (β l) p / Zstar l (β l))) -
      ∑ p ∈ Finset.range (P + 1), p0 l (β l) p| ≤ (ε / 2) * (u l) ^ ((1 : ℝ) / 2) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm_bd : ∀ p ∈ Finset.range (P + 1),
        |(1 - 2 * (p : ℝ) / ((V (torus l) : ℝ) + 1)) * (W (torus l) (β l) p / Zstar l (β l)) - p0 l (β l) p| ≤
        ((ε / 2) * (u l) ^ ((1 : ℝ) / 2)) * p0 l (β l) p := by
      intro p hp
      have hpP : p ≤ P := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      have hpC : (p : ℝ) ≤ C0 * (u l) ^ (-(5 : ℝ) / 2) := le_trans (by exact_mod_cast hpP) hP_le
      have hWrat := (hNW l hl p hpC).2
      set r := W (torus l) (β l) p / W0 l (β l) p
      set δp := 2 * (p : ℝ) / ((V (torus l) : ℝ) + 1)
      have hfact : (1 - δp) * (W (torus l) (β l) p / Zstar l (β l)) - p0 l (β l) p =
          ((1 - δp) * (r - 1) - δp) * p0 l (β l) p := by
        dsimp [r, p0]
        have hW0ne : W0 l (β l) p ≠ 0 := (W0_pos (hβ_pos l).le p).ne'
        field_simp [hW0ne, hZpos.ne']; ring
      rw [hfact, abs_mul, abs_of_pos (p0_pos (hβ_pos l) p)]
      refine mul_le_mul_of_nonneg_right ?_ (p0_pos (hβ_pos l) p).le
      have hδp_nn : 0 ≤ δp := by dsimp [δp]; positivity
      have hδp_le : δp ≤ (ε / 4) * (u l) ^ ((1 : ℝ) / 2) := by
        refine le_trans ?_ hPV_bd
        dsimp [δp]; gcongr
      have hδp_le1 : δp ≤ 1 := by
        dsimp [δp]; rw [div_le_one hV1pos]
        have : 2 * p ≤ V (torus l) := by omega
        have : (2 * p : ℝ) ≤ (V (torus l) : ℝ) := by exact_mod_cast this
        linarith
      have h1m : |1 - δp| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
      calc |(1 - δp) * (r - 1) - δp|
          ≤ |(1 - δp) * (r - 1)| + |δp| := abs_sub _ _
        _ = |1 - δp| * |r - 1| + δp := by rw [abs_mul, abs_of_nonneg hδp_nn]
        _ ≤ 1 * ((ε / 4) * (u l) ^ ((1 : ℝ) / 2)) + (ε / 4) * (u l) ^ ((1 : ℝ) / 2) := by
            have := mul_le_mul h1m hWrat (abs_nonneg _) zero_le_one
            linarith
        _ = (ε / 2) * (u l) ^ ((1 : ℝ) / 2) := by ring
    calc ∑ p ∈ Finset.range (P + 1), _
        ≤ ∑ p ∈ Finset.range (P + 1), ((ε / 2) * (u l) ^ ((1 : ℝ) / 2)) * p0 l (β l) p :=
          Finset.sum_le_sum hterm_bd
      _ = ((ε / 2) * (u l) ^ ((1 : ℝ) / 2)) * ∑ p ∈ Finset.range (P + 1), p0 l (β l) p := by
          rw [← Finset.mul_sum]
      _ ≤ ((ε / 2) * (u l) ^ ((1 : ℝ) / 2)) * 1 :=
          mul_le_mul_of_nonneg_left hfree_low_le1 (by have := hu_pos l; positivity)
      _ = (ε / 2) * (u l) ^ ((1 : ℝ) / 2) := mul_one _
  -- Physical tail contribution in `Z / ((V+1) Zstar)` is `∈ [0, exp(-2 Ql)]`!
  have hphys_tail_nn : 0 ≤ ∑ p ∈ (Finset.range (V (torus l) / 2 + 1)).filter (P < ·),
      (1 - 2 * (p : ℝ) / ((V (torus l) : ℝ) + 1)) * (W (torus l) (β l) p / Zstar l (β l)) := by
    refine Finset.sum_nonneg fun p hp => ?_
    have hp2 : 2 * p ≤ V (torus l) := by have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1; omega
    have h1m : 0 ≤ 1 - 2 * (p : ℝ) / ((V (torus l) : ℝ) + 1) := by
      rw [sub_nonneg, div_le_one hV1pos]
      have : (2 * p : ℝ) ≤ (V (torus l) : ℝ) := by exact_mod_cast hp2
      linarith
    exact mul_nonneg h1m (div_nonneg (W_pos hp2 _).le hZpos.le)
  have hphys_tail_le : (∑ p ∈ (Finset.range (V (torus l) / 2 + 1)).filter (P < ·),
      (1 - 2 * (p : ℝ) / ((V (torus l) : ℝ) + 1)) * (W (torus l) (β l) p / Zstar l (β l))) ≤
      Real.exp (-2 * Ql) := by
    refine le_trans ?_ ht.1
    refine Finset.sum_le_sum fun p hp => ?_
    have hp2 : 2 * p ≤ V (torus l) := by have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1; omega
    have h1m : 1 - 2 * (p : ℝ) / ((V (torus l) : ℝ) + 1) ≤ 1 := by
      have : 0 ≤ 2 * (p : ℝ) / ((V (torus l) : ℝ) + 1) := by positivity
      linarith
    have hZ1 : 1 ≤ Zstar l (β l) := Zstar_ge_one (hβ_pos l)
    have hWZ : W (torus l) (β l) p / Zstar l (β l) ≤ W (torus l) (β l) p :=
      div_le_self (W_pos hp2 _).le hZ1
    calc (1 - 2 * (p : ℝ) / ((V (torus l) : ℝ) + 1)) * (W (torus l) (β l) p / Zstar l (β l))
        ≤ 1 * (W (torus l) (β l) p / Zstar l (β l)) :=
          mul_le_mul_of_nonneg_right h1m (div_nonneg (W_pos hp2 _).le hZpos.le)
      _ ≤ W (torus l) (β l) p := by linarith
  rw [hZ_eq]
  rw [abs_le] at hlow_diff ⊢
  constructor <;> linarith

/-- Uniform `(Lp1)` multiplicative ratio `|pr / p0 - 1| ≤ ε * u^{1/2}` on `0 ≤ k ≤ C u^{-5/2}`. -/
theorem pr_div_p0_uniform_o_sqrt_u {β : ℕ → ℝ} (hβ_pos : ∀ l, 0 < β l)
    (hu0 : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0))
    (hRu : Tendsto (fun l => R l * (β l / R l ^ 2) ^ ((35 : ℝ) / 4)) atTop atTop)
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ l ≥ N, ∀ k : ℕ, (k : ℝ) ≤ C * (β l / R l ^ 2) ^ (-(5 : ℝ) / 2) →
      2 * k ≤ V (torus l) ∧
      |pr l (β l) k / p0 l (β l) k - 1| ≤ ε * (β l / R l ^ 2) ^ ((1 : ℝ) / 2) := by
  let u : ℕ → ℝ := fun l => β l / R l ^ 2
  have hu_pos : ∀ l, 0 < u l := fun l => div_pos (hβ_pos l) (pow_pos (R_pos l) 2)
  set η : ℝ := min (ε / 8) (1 / 4)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  obtain ⟨NW, hNW⟩ := W_div_W0_uniform hβ_pos hu0 hRu hC hη
  have hZ := Z_div_Zstar_o_sqrt_u hβ_pos hu0 hRu hη
  have hInvRu3 : Tendsto (fun l => ((R l * (u l) ^ ((35 : ℝ) / 4))⁻¹) ^ 3) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hRu).pow 3
  have hk_V : Tendsto (fun l => (2 * C) * (u l) ^ (-(5 : ℝ) / 2) / ((V (torus l) : ℝ) + 1) * (u l) ^ (-(1 : ℝ) / 2))
      atTop (𝓝 0) := by
    have hdom : Tendsto (fun l => (2 * C) * ((u l) ^ ((93 : ℝ) / 4) * ((R l * (u l) ^ ((35 : ℝ) / 4))⁻¹) ^ 3))
        atTop (𝓝 0) := by
      have hu93 := tendsto_rpow_pos_zero hu_pos hu0 (by norm_num : (0 : ℝ) < 93 / 4)
      simpa using (hu93.mul hInvRu3).const_mul (2 * C)
    refine squeeze_zero (fun l => by have := hu_pos l; positivity) (fun l => ?_) hdom
    have hVpos : (0 : ℝ) < (V (torus l) : ℝ) := by rw [V_eq_R_pow]; exact pow_pos (R_pos l) 3
    have h1 : 2 * C * (u l) ^ (-(5 : ℝ) / 2) / ((V (torus l) : ℝ) + 1) * (u l) ^ (-(1 : ℝ) / 2) ≤
        2 * C * (u l) ^ (-(5 : ℝ) / 2) / (V (torus l) : ℝ) * (u l) ^ (-(1 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by have := hu_pos l; positivity) hVpos (by linarith))
        (Real.rpow_pos_of_pos (hu_pos l) _).le
    refine h1.trans_eq ?_
    rw [V_eq_R_pow, div_eq_mul_inv, inv_pow, mul_pow, ← Real.rpow_mul_natCast (hu_pos l).le, mul_inv]
    have hpow : (u l) ^ (-(5 : ℝ) / 2) * (u l) ^ (-(1 : ℝ) / 2) =
        (u l) ^ ((93 : ℝ) / 4) * ((u l) ^ ((35 : ℝ) / 4 * (3 : ℕ)))⁻¹ := by
      rw [← Real.rpow_neg (hu_pos l).le, ← Real.rpow_add (hu_pos l), ← Real.rpow_add (hu_pos l)]
      congr 1; norm_num
    linear_combination (2 * C * (R l ^ 3)⁻¹) * hpow
  have hev : ∀ᶠ l in atTop,
      NW ≤ l ∧
      u l ≤ 1 ∧
      |Z (torus l) (β l) / (((V (torus l) : ℝ) + 1) * Zstar l (β l)) - 1| ≤ η * (u l) ^ ((1 : ℝ) / 2) ∧
      2 * C * (u l) ^ (-(5 : ℝ) / 2) / ((V (torus l) : ℝ) + 1) * (u l) ^ (-(1 : ℝ) / 2) < η := by
    filter_upwards [eventually_ge_atTop NW, hu0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hZ, hk_V.eventually (Iio_mem_nhds hη)] with l h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  refine ⟨N, fun l hl k hk => ?_⟩
  rcases hN l hl with ⟨hlNW, hu1, hZl, hkVl⟩
  have hWk := hNW l hlNW k hk
  refine ⟨by omega, ?_⟩
  have hV1pos : 0 < (V (torus l) : ℝ) + 1 := by positivity
  have hZpos : 0 < Zstar l (β l) := Zstar_pos (hβ_pos l)
  have hW0pos : 0 < W0 l (β l) k := W0_pos (hβ_pos l).le k
  have hu12_le1 : (u l) ^ ((1 : ℝ) / 2) ≤ 1 := Real.rpow_le_one (hu_pos l).le hu1 (by norm_num)
  have hu12_pos : 0 < (u l) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos (hu_pos l) _
  set a : ℝ := 1 - 2 * (k : ℝ) / ((V (torus l) : ℝ) + 1)
  set b : ℝ := W (torus l) (β l) k / W0 l (β l) k
  set c : ℝ := Z (torus l) (β l) / (((V (torus l) : ℝ) + 1) * Zstar l (β l))
  have ha_err : |a - 1| ≤ η * (u l) ^ ((1 : ℝ) / 2) := by
    have hk_bd : 2 * (k : ℝ) / ((V (torus l) : ℝ) + 1) ≤ η * (u l) ^ ((1 : ℝ) / 2) := by
      have h1 : 2 * (k : ℝ) / ((V (torus l) : ℝ) + 1) ≤ 2 * C * (u l) ^ (-(5 : ℝ) / 2) / ((V (torus l) : ℝ) + 1) :=
        div_le_div_of_nonneg_right (by linarith) hV1pos.le
      have h2 := mul_lt_mul_of_pos_right hkVl hu12_pos
      have hid : (u l) ^ (-(1 : ℝ) / 2) * (u l) ^ ((1 : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add (hu_pos l)]; norm_num
      rw [mul_assoc, hid, mul_one] at h2
      linarith
    dsimp [a]
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
    exact hk_bd
  have hb_err : |b - 1| ≤ η * (u l) ^ ((1 : ℝ) / 2) := hWk.2
  have hc_err : |c - 1| ≤ η * (u l) ^ ((1 : ℝ) / 2) := hZl
  have hηu_le : η * (u l) ^ ((1 : ℝ) / 2) ≤ 1 / 4 := by
    have hη14 : η ≤ 1 / 4 := min_le_right _ _
    have h1 := mul_le_mul hη14 hu12_le1 hu12_pos.le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    linarith
  have hc_ge : 1 / 2 ≤ c := by linarith [(abs_le.mp hc_err).1]
  have hZne : Z (torus l) (β l) ≠ 0 := by
    have : 0 < c := by linarith
    dsimp [c] at this
    exact (div_pos_iff_of_pos_right (mul_pos hV1pos hZpos)).mp this |>.ne'
  have hrat : pr l (β l) k / p0 l (β l) k = a * b / c := by
    dsimp [pr, p0, a, b, c]
    field_simp [hV1pos.ne', hZpos.ne', hW0pos.ne', hZne]; ring
  rw [hrat]
  have hdiff : a * b / c - 1 = ((a - 1) * b + (b - 1) - (c - 1)) / c := by
    field_simp [(by linarith : c ≠ 0)]; ring
  rw [hdiff, abs_div, abs_of_pos (by linarith : 0 < c)]
  have hb_le : |b| ≤ 2 := by
    have h1 := (abs_le.mp hb_err).1; have h2 := (abs_le.mp hb_err).2
    rw [abs_le]; constructor <;> linarith
  have hnum : |(a - 1) * b + (b - 1) - (c - 1)| ≤ 4 * η * (u l) ^ ((1 : ℝ) / 2) := by
    calc |(a - 1) * b + (b - 1) - (c - 1)|
        ≤ |(a - 1) * b + (b - 1)| + |c - 1| := abs_sub _ _
      _ ≤ |(a - 1) * b| + |b - 1| + |c - 1| := by linarith [abs_add_le ((a - 1) * b) (b - 1)]
      _ = |a - 1| * |b| + |b - 1| + |c - 1| := by rw [abs_mul]
      _ ≤ (η * (u l) ^ ((1 : ℝ) / 2)) * 2 + η * (u l) ^ ((1 : ℝ) / 2) + η * (u l) ^ ((1 : ℝ) / 2) := by
          have := mul_le_mul ha_err hb_le (abs_nonneg _) (by positivity)
          linarith
      _ = 4 * η * (u l) ^ ((1 : ℝ) / 2) := by ring
  have hdiv : |(a - 1) * b + (b - 1) - (c - 1)| / c ≤ 8 * η * (u l) ^ ((1 : ℝ) / 2) := by
    rw [div_le_iff₀ (by linarith : 0 < c)]
    have hmul : 8 * η * (u l) ^ ((1 : ℝ) / 2) * (1 / 2) ≤ 8 * η * (u l) ^ ((1 : ℝ) / 2) * c :=
      mul_le_mul_of_nonneg_left hc_ge (by positivity)
    linarith
  have hηε : 8 * η ≤ ε := by have := min_le_left (ε / 8) (1 / 4); linarith
  exact hdiv.trans (mul_le_mul_of_nonneg_right hηε hu12_pos.le)

/-- High-deficit point bound on `pr l (β l) k` for `k > C0 u^{-5/2}` (used in `CharFuncLLT`). -/
theorem phys_tail_pr_point {β : ℕ → ℝ} (hβ_pos : ∀ l, 0 < β l)
    (hu0 : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0))
    (hRu : Tendsto (fun l => R l * (β l / R l ^ 2) ^ ((35 : ℝ) / 4)) atTop atTop) :
    let u := fun l => β l / R l ^ 2
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ᶠ l in atTop, ∀ k : ℕ,
      C0 * (u l) ^ (-(5 : ℝ) / 2) < (k : ℝ) → 2 * k ≤ V (torus l) →
      pr l (β l) k ≤ 2 * Real.exp (-2 * (u l) ^ (-(3 : ℝ) / 2)) := by
  intro u
  have hu_pos : ∀ l, 0 < u l := fun l => div_pos (hβ_pos l) (pow_pos (R_pos l) 2)
  obtain ⟨C0, hC0, htails⟩ := high_deficit_tails hβ_pos hu0 hRu
  have hZ := Z_div_Zstar_o_sqrt_u hβ_pos hu0 hRu (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨C0, hC0, ?_⟩
  filter_upwards [htails, hZ, hu0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with l ht hZl hu1 k hk hkV
  set P : ℕ := Nat.floor (C0 * (u l) ^ (-(5 : ℝ) / 2))
  have hkP : P < k := Nat.floor_lt (by have := hu_pos l; positivity) |>.mpr hk
  have hk_mem : k ∈ (Finset.range (V (torus l) / 2 + 1)).filter (P < ·) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hkP⟩
  have hWk_le : W (torus l) (β l) k ≤ Real.exp (-2 * (u l) ^ (-(3 : ℝ) / 2)) := by
    refine le_trans ?_ ht.1
    exact Finset.single_le_sum (f := fun p => W (torus l) (β l) p)
      (fun p hp => (W_pos (by have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1; omega) _).le)
      hk_mem
  have hV1pos : 0 < (V (torus l) : ℝ) + 1 := by positivity
  have hZ1 : 1 ≤ Zstar l (β l) := Zstar_ge_one (hβ_pos l)
  have hu12 : (u l) ^ ((1 : ℝ) / 2) ≤ 1 := Real.rpow_le_one (hu_pos l).le hu1 (by norm_num)
  have hZ_ge : ((V (torus l) : ℝ) + 1) / 2 ≤ Z (torus l) (β l) := by
    have h1 := (abs_le.mp hZl).1
    have h2 : 1 / 2 ≤ Z (torus l) (β l) / (((V (torus l) : ℝ) + 1) * Zstar l (β l)) := by linarith
    have h3 := (le_div_iff₀ (mul_pos hV1pos (Zstar_pos (hβ_pos l)))).mp h2
    calc ((V (torus l) : ℝ) + 1) / 2
        = (1 / 2) * (((V (torus l) : ℝ) + 1) * 1) := by ring
      _ ≤ (1 / 2) * (((V (torus l) : ℝ) + 1) * Zstar l (β l)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ1 hV1pos.le) (by norm_num)
      _ ≤ Z (torus l) (β l) := h3
  have hZpos : 0 < Z (torus l) (β l) := by linarith
  have hnum : (V (torus l) : ℝ) - 2 * (k : ℝ) + 1 ≤ (V (torus l) : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hWk_nn : 0 ≤ W (torus l) (β l) k := (W_pos hkV _).le
  unfold pr
  calc ((V (torus l) : ℝ) - 2 * (k : ℝ) + 1) * W (torus l) (β l) k / Z (torus l) (β l)
      ≤ ((V (torus l) : ℝ) + 1) * W (torus l) (β l) k / Z (torus l) (β l) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum hWk_nn) hZpos.le
    _ ≤ ((V (torus l) : ℝ) + 1) * W (torus l) (β l) k / (((V (torus l) : ℝ) + 1) / 2) :=
        div_le_div_of_nonneg_left (mul_nonneg hV1pos.le hWk_nn) (by positivity) hZ_ge
    _ = 2 * W (torus l) (β l) k := by field_simp [hV1pos.ne']
    _ ≤ 2 * Real.exp (-2 * (u l) ^ (-(3 : ℝ) / 2)) := by linarith

/-- Expectation comparison `u l * (ma l (β l) - m0 l (β l)) → 0` (Conclusion 5b). -/
theorem tendsto_u_mul_ma_sub_m0 {β : ℕ → ℝ} (hβ_pos : ∀ l, 0 < β l)
    (hu0 : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0))
    (hRu : Tendsto (fun l => R l * (β l / R l ^ 2) ^ ((35 : ℝ) / 4)) atTop atTop) :
    Tendsto (fun l => (β l / R l ^ 2) * (ma l (β l) - m0 l (β l))) atTop (𝓝 0) := by
  let u : ℕ → ℝ := fun l => β l / R l ^ 2
  have hu_pos : ∀ l, 0 < u l := fun l => div_pos (hβ_pos l) (pow_pos (R_pos l) 2)
  obtain ⟨CM, hCM, hm0_bd⟩ := m0_le_const_rpow
  obtain ⟨C0, hC0, htails⟩ := high_deficit_tails hβ_pos hu0 hRu
  have hZ := Z_div_Zstar_o_sqrt_u hβ_pos hu0 hRu (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Npr, hNpr⟩ := pr_div_p0_uniform_o_sqrt_u hβ_pos hu0 hRu hC0
    (show 0 < ε / (3 * CM) by positivity)
  have hexp0 : Tendsto (fun l => Real.exp (-2 * (u l) ^ (-(3 : ℝ) / 2))) atTop (𝓝 0) := by
    have h := tendsto_exp_neg_Q_mul_rpow hu_pos hu0 (by norm_num : (0 : ℝ) < 2) 0
    simpa using h
  have hev : ∀ᶠ l in atTop,
      Npr ≤ l ∧
      u l ≤ 1 ∧
      |Z (torus l) (β l) / (((V (torus l) : ℝ) + 1) * Zstar l (β l)) - 1| ≤ (1 / 2) * (u l) ^ ((1 : ℝ) / 2) ∧
      Real.exp (-2 * (u l) ^ (-(3 : ℝ) / 2)) < ε / 600 ∧
      (let Ql := (u l) ^ (-(3 : ℝ) / 2)
       let P := Nat.floor (C0 * (u l) ^ (-(5 : ℝ) / 2))
       (∑ p ∈ (Finset.range (V (torus l) / 2 + 1)).filter (P < ·), W (torus l) (β l) p) ≤ Real.exp (-2 * Ql) ∧
       u l * (∑ p ∈ (Finset.range (V (torus l) / 2 + 1)).filter (P < ·), (p : ℝ) * W (torus l) (β l) p) ≤
         96 * Real.exp (-2 * Ql) ∧
       (∑' k : ℕ, if P < k then p0 l (β l) k else 0) ≤ Real.exp (-2 * Ql) ∧
       u l * (∑' k : ℕ, if P < k then (k : ℝ) * p0 l (β l) k else 0) ≤ Real.exp (-2 * Ql)) := by
    filter_upwards [eventually_ge_atTop Npr, hu0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hZ, hexp0.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 600)), htails] with l h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  refine ⟨N, fun l hl => ?_⟩
  rcases hN l hl with ⟨hlNpr, hu1, hZl, hexp_lt, ht⟩
  rw [Real.dist_eq, sub_zero]
  set P : ℕ := Nat.floor (C0 * (u l) ^ (-(5 : ℝ) / 2))
  set Ql : ℝ := (u l) ^ (-(3 : ℝ) / 2)
  have hP_le : (P : ℝ) ≤ C0 * (u l) ^ (-(5 : ℝ) / 2) := Nat.floor_le (by have := hu_pos l; positivity)
  have hP_V2 : 2 * P ≤ V (torus l) := (hNpr l hlNpr P hP_le).1
  -- Split `ma l (β l)` and `m0 l (β l)` at `P`!
  have hma_split : ma l (β l) =
      (∑ p ∈ Finset.range (P + 1), (p : ℝ) * pr l (β l) p) +
      (∑ p ∈ (Finset.range (V (torus l) / 2 + 1)).filter (P < ·), (p : ℝ) * pr l (β l) p) := by
    unfold ma
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (V (torus l) / 2 + 1)) (fun p => p ≤ P)]
    have hf1 : (Finset.range (V (torus l) / 2 + 1)).filter (fun p => p ≤ P) = Finset.range (P + 1) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have hf2 : (Finset.range (V (torus l) / 2 + 1)).filter (fun p => ¬ p ≤ P) =
        (Finset.range (V (torus l) / 2 + 1)).filter (P < ·) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hf1, hf2]
  have hm0_split : m0 l (β l) =
      (∑ p ∈ Finset.range (P + 1), (p : ℝ) * p0 l (β l) p) +
      (∑' k : ℕ, if P < k then (k : ℝ) * p0 l (β l) k else 0) := by
    have hm := hasSum_p0_mean (l := l) (hβ_pos l)
    have hfin : HasSum (fun k : ℕ => if k ≤ P then (k : ℝ) * p0 l (β l) k else 0)
        (∑ p ∈ Finset.range (P + 1), (p : ℝ) * p0 l (β l) p) := by
      have h : HasSum (fun k : ℕ => if k ≤ P then (k : ℝ) * p0 l (β l) k else 0)
          (∑ p ∈ Finset.range (P + 1), if p ≤ P then (p : ℝ) * p0 l (β l) p else 0) :=
        hasSum_sum_of_ne_finset_zero (s := Finset.range (P + 1))
          (fun k hk => by simp [Finset.mem_range] at hk; simp [show ¬ k ≤ P by omega])
      have heq : ∑ p ∈ Finset.range (P + 1), (if p ≤ P then (p : ℝ) * p0 l (β l) p else 0) =
          ∑ p ∈ Finset.range (P + 1), (p : ℝ) * p0 l (β l) p :=
        Finset.sum_congr rfl fun p hp => by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)]
      rwa [heq] at h
    have hsub : (∑' k : ℕ, if P < k then (k : ℝ) * p0 l (β l) k else 0) =
        ∑' k : ℕ, ((k : ℝ) * p0 l (β l) k - if k ≤ P then (k : ℝ) * p0 l (β l) k else 0) := by
      congr 1; funext k; by_cases h : P < k
      · simp [h, show ¬ k ≤ P by omega]
      · simp [h, show k ≤ P by omega]
    rw [hsub, (hm.sub hfin).tsum_eq]; ring
  -- Bound the low-`p` difference:
  have hlow_sum_le : (∑ p ∈ Finset.range (P + 1), (p : ℝ) * p0 l (β l) p) ≤ m0 l (β l) := by
    have hnn : 0 ≤ ∑' k : ℕ, if P < k then (k : ℝ) * p0 l (β l) k else 0 :=
      tsum_nonneg fun k => by split_ifs <;> [exact mul_nonneg (Nat.cast_nonneg k) (p0_pos (hβ_pos l) k).le; exact le_rfl]
    linarith
  have hlow_diff : |u l * ((∑ p ∈ Finset.range (P + 1), (p : ℝ) * pr l (β l) p) -
      (∑ p ∈ Finset.range (P + 1), (p : ℝ) * p0 l (β l) p))| ≤ ε / 3 := by
    rw [abs_mul, abs_of_pos (hu_pos l), ← Finset.sum_sub_distrib]
    have habs : |∑ p ∈ Finset.range (P + 1), ((p : ℝ) * pr l (β l) p - (p : ℝ) * p0 l (β l) p)| ≤
        ((ε / (3 * CM)) * (u l) ^ ((1 : ℝ) / 2)) * ∑ p ∈ Finset.range (P + 1), (p : ℝ) * p0 l (β l) p := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hpP : p ≤ P := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      have hpC : (p : ℝ) ≤ C0 * (u l) ^ (-(5 : ℝ) / 2) := le_trans (by exact_mod_cast hpP) hP_le
      have hrat := (hNpr l hlNpr p hpC).2
      have hp0pos : 0 < p0 l (β l) p := p0_pos (hβ_pos l) p
      have hfac : (p : ℝ) * pr l (β l) p - (p : ℝ) * p0 l (β l) p =
          (pr l (β l) p / p0 l (β l) p - 1) * ((p : ℝ) * p0 l (β l) p) := by
        field_simp [hp0pos.ne']
      rw [hfac, abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg p) hp0pos.le)]
      exact mul_le_mul_of_nonneg_right hrat (mul_nonneg (Nat.cast_nonneg p) hp0pos.le)
    have hu_m0 : u l * ((u l) ^ ((1 : ℝ) / 2) * m0 l (β l)) ≤ CM := by
      have hmul : u l * (u l) ^ ((1 : ℝ) / 2) = (u l) ^ ((3 : ℝ) / 2) := by
        nth_rw 1 [← Real.rpow_one (u l)]
        rw [← Real.rpow_add (hu_pos l), show (1 : ℝ) + (1 : ℝ) / 2 = (3 : ℝ) / 2 by norm_num]
      have h1 := hm0_bd l (β l) (hβ_pos l)
      have h2 : (u l) ^ ((3 : ℝ) / 2) * m0 l (β l) ≤ CM := by
        have := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos (hu_pos l) ((3 : ℝ) / 2)).le
        rw [mul_left_comm, ← Real.rpow_add (hu_pos l)] at this
        norm_num at this; exact this
      rw [← mul_assoc, hmul]; exact h2
    calc u l * |∑ p ∈ Finset.range (P + 1), ((p : ℝ) * pr l (β l) p - (p : ℝ) * p0 l (β l) p)|
        ≤ u l * (((ε / (3 * CM)) * (u l) ^ ((1 : ℝ) / 2)) * m0 l (β l)) := by
          refine mul_le_mul_of_nonneg_left (habs.trans ?_) (hu_pos l).le
          exact mul_le_mul_of_nonneg_left hlow_sum_le (by have := hu_pos l; positivity)
      _ = (ε / (3 * CM)) * (u l * ((u l) ^ ((1 : ℝ) / 2) * m0 l (β l))) := by ring
      _ ≤ (ε / (3 * CM)) * CM := mul_le_mul_of_nonneg_left hu_m0 (by positivity)
      _ = ε / 3 := by field_simp [hCM.ne']
  -- Bound the physical tail `u * ∑_{p > P} p * pr p ≤ 192 * exp(-2 Ql) < ε / 3`!
  have hV1pos : 0 < (V (torus l) : ℝ) + 1 := by positivity
  have hZ1 : 1 ≤ Zstar l (β l) := Zstar_ge_one (hβ_pos l)
  have hu12 : (u l) ^ ((1 : ℝ) / 2) ≤ 1 := Real.rpow_le_one (hu_pos l).le hu1 (by norm_num)
  have hZ_ge : ((V (torus l) : ℝ) + 1) / 2 ≤ Z (torus l) (β l) := by
    have h1 := (abs_le.mp hZl).1
    have h2 : 1 / 2 ≤ Z (torus l) (β l) / (((V (torus l) : ℝ) + 1) * Zstar l (β l)) := by linarith
    have h3 := (le_div_iff₀ (mul_pos hV1pos (Zstar_pos (hβ_pos l)))).mp h2
    calc ((V (torus l) : ℝ) + 1) / 2
        = (1 / 2) * (((V (torus l) : ℝ) + 1) * 1) := by ring
      _ ≤ (1 / 2) * (((V (torus l) : ℝ) + 1) * Zstar l (β l)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ1 hV1pos.le) (by norm_num)
      _ ≤ Z (torus l) (β l) := h3
  have hZpos : 0 < Z (torus l) (β l) := by linarith
  have hphys_tail_nn : 0 ≤ u l * ∑ p ∈ (Finset.range (V (torus l) / 2 + 1)).filter (P < ·), (p : ℝ) * pr l (β l) p := by
    refine mul_nonneg (hu_pos l).le (Finset.sum_nonneg fun p hp => ?_)
    have hp2 : 2 * p ≤ V (torus l) := by have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1; omega
    have h1 : (2 * p : ℝ) ≤ (V (torus l) : ℝ) := by exact_mod_cast hp2
    exact mul_nonneg (Nat.cast_nonneg p) (div_nonneg (mul_nonneg (by linarith) (W_pos hp2 _).le) hZpos.le)
  have hphys_tail_le : u l * ∑ p ∈ (Finset.range (V (torus l) / 2 + 1)).filter (P < ·), (p : ℝ) * pr l (β l) p ≤
      192 * Real.exp (-2 * Ql) := by
    have hpt : ∀ p ∈ (Finset.range (V (torus l) / 2 + 1)).filter (P < ·),
        (p : ℝ) * pr l (β l) p ≤ 2 * ((p : ℝ) * W (torus l) (β l) p) := by
      intro p hp
      have hp2 : 2 * p ≤ V (torus l) := by have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1; omega
      have hWp_nn : 0 ≤ W (torus l) (β l) p := (W_pos hp2 _).le
      have hpr_le : pr l (β l) p ≤ 2 * W (torus l) (β l) p := by
        unfold pr
        calc ((V (torus l) : ℝ) - 2 * (p : ℝ) + 1) * W (torus l) (β l) p / Z (torus l) (β l)
            ≤ ((V (torus l) : ℝ) + 1) * W (torus l) (β l) p / Z (torus l) (β l) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) p]) hWp_nn) hZpos.le
          _ ≤ ((V (torus l) : ℝ) + 1) * W (torus l) (β l) p / (((V (torus l) : ℝ) + 1) / 2) :=
              div_le_div_of_nonneg_left (mul_nonneg hV1pos.le hWp_nn) (by positivity) hZ_ge
          _ = 2 * W (torus l) (β l) p := by field_simp [hV1pos.ne']
      have := mul_le_mul_of_nonneg_left hpr_le (Nat.cast_nonneg (α := ℝ) p)
      linarith
    have h1 := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (hu_pos l).le
    linarith [ht.2.1]
  have hfree_tail_nn : 0 ≤ u l * ∑' k : ℕ, if P < k then (k : ℝ) * p0 l (β l) k else 0 :=
    mul_nonneg (hu_pos l).le (tsum_nonneg fun k => by
      split_ifs <;> [exact mul_nonneg (Nat.cast_nonneg k) (p0_pos (hβ_pos l) k).le; exact le_rfl])
  have hfree_tail_le : (u l * ∑' k : ℕ, if P < k then (k : ℝ) * p0 l (β l) k else 0) ≤ Real.exp (-2 * Ql) :=
    ht.2.2.2
  have hsplit_all : u l * (ma l (β l) - m0 l (β l)) =
      u l * ((∑ p ∈ Finset.range (P + 1), (p : ℝ) * pr l (β l) p) -
        (∑ p ∈ Finset.range (P + 1), (p : ℝ) * p0 l (β l) p)) +
      (u l * ∑ p ∈ (Finset.range (V (torus l) / 2 + 1)).filter (P < ·), (p : ℝ) * pr l (β l) p) -
      (u l * ∑' k : ℕ, if P < k then (k : ℝ) * p0 l (β l) k else 0) := by
    rw [hma_split, hm0_split]; ring
  rw [hsplit_all]
  have htri1 := abs_sub
    (u l * ((∑ p ∈ Finset.range (P + 1), (p : ℝ) * pr l (β l) p) -
      (∑ p ∈ Finset.range (P + 1), (p : ℝ) * p0 l (β l) p)) +
      (u l * ∑ p ∈ (Finset.range (V (torus l) / 2 + 1)).filter (P < ·), (p : ℝ) * pr l (β l) p))
    (u l * ∑' k : ℕ, if P < k then (k : ℝ) * p0 l (β l) k else 0)
  have htri2 := abs_add_le
    (u l * ((∑ p ∈ Finset.range (P + 1), (p : ℝ) * pr l (β l) p) -
      (∑ p ∈ Finset.range (P + 1), (p : ℝ) * p0 l (β l) p)))
    (u l * ∑ p ∈ (Finset.range (V (torus l) / 2 + 1)).filter (P < ·), (p : ℝ) * pr l (β l) p)
  rw [abs_of_nonneg hphys_tail_nn] at htri2
  rw [abs_of_nonneg hfree_tail_nn] at htri1
  linarith

end
end Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit
