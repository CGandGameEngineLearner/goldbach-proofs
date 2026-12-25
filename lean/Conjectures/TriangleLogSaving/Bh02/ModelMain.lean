import Conjectures.TriangleLogSaving.Bh02.ModelParts

noncomputable section
namespace Bh02Proof
open Complex Filter Topology MeasureTheory Set Finset

private lemma f0_tail_I_P {δ β X : ℝ} {M₀ : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hβ : β = 2 / 5 - 2 * δ)
    {C_iz : ℝ} (hC_iz : 0 < C_iz) (hX_ge : 16 ≤ X) (hX_pos : 0 < X)
    (hM₀_ge1 : 1 ≤ M₀) (hM₀_hi : (M₀ : ℝ) ≤ 2 * Real.sqrt X)
    (hU₀_le_T : Real.pi * (M₀ : ℝ) ≤ X ^ 4) :
    let η : ℝ := δ / 16
    let σ₁ : ℝ := β - 1 / 2 + η
    let U₀ : ℝ := Real.pi * (M₀ : ℝ)
    let T : ℝ := X ^ 4
    let C_geom : ℝ := (1 - (2 : ℝ) ^ (-η))⁻¹
    let P : ℝ → ℂ := fun t => ∑ m ∈ Finset.Icc 1 M₀, (m : ℂ) ^ (-((σ₁ : ℂ) + (t : ℂ) * I))
    (C_iz * X ^ σ₁) * (∫ t in U₀..T, (1 + t) ^ η * ‖P t‖ / ‖(σ₁ : ℂ) + (t : ℂ) * I‖) ≤
      (48 * C_iz * C_geom * 4) * X ^ (1 / 5 - δ / 2) := by
  intro η σ₁ U₀ T C_geom P
  have hη0 : 0 < η := by dsimp only [η]; linarith
  have hη1 : η ≤ 1 / 4 := by dsimp only [η]; linarith
  have hσhi : σ₁ < 0 := by dsimp only [σ₁, η]; linarith
  have hσlo : -1 / 4 < σ₁ := by dsimp only [σ₁, η]; linarith
  have hC_geom_pos : 0 < C_geom := inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))
  have hdy := dyadic_dirichlet_integral_le hσhi hη0 hη1 hM₀_ge1 le_rfl hU₀_le_T
  have hM0_pow : (M₀ : ℝ) ^ (1 / 2 - σ₁) ≤ 4 * X ^ ((1 - 2 * σ₁) / 4) := by
    calc (M₀ : ℝ) ^ (1 / 2 - σ₁) ≤ (2 * Real.sqrt X) ^ (1 / 2 - σ₁) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hM₀_hi (by linarith)
      _ = (2 : ℝ) ^ (1 / 2 - σ₁) * X ^ ((1 - 2 * σ₁) / 4) := by
          rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg X), Real.sqrt_eq_rpow,
            ← Real.rpow_mul hX_pos.le]; congr 2; ring
      _ ≤ 4 * X ^ ((1 - 2 * σ₁) / 4) := mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 1 / 2 - σ₁ ≤ 2)).trans
            (by norm_num)) (by positivity)
  have hTη : T ^ η = X ^ (4 * η) := by
    dsimp only [T]; rw [show X ^ 4 = X ^ (4 : ℝ) by norm_num, ← Real.rpow_mul hX_pos.le]
  have hexp : X ^ σ₁ * X ^ (4 * η) * X ^ ((1 - 2 * σ₁) / 4) ≤ X ^ (1 / 5 - δ / 2) := by
    rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [σ₁, η]; linarith)
  calc _ ≤ (C_iz * X ^ σ₁) * (48 * C_geom * T ^ η * (M₀ : ℝ) ^ (1 / 2 - σ₁)) :=
        mul_le_mul_of_nonneg_left hdy (by positivity)
    _ ≤ (C_iz * X ^ σ₁) * (48 * C_geom * X ^ (4 * η) * (4 * X ^ ((1 - 2 * σ₁) / 4))) := by
        rw [hTη]; gcongr
    _ = (48 * C_iz * C_geom * 4) * (X ^ σ₁ * X ^ (4 * η) * X ^ ((1 - 2 * σ₁) / 4)) := by ring
    _ ≤ (48 * C_iz * C_geom * 4) * X ^ (1 / 5 - δ / 2) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

private lemma f0_tail_I_1 {δ β X U₀ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hβ : β = 2 / 5 - 2 * δ)
    {C_iz : ℝ} (hC_iz : 0 < C_iz) (hX_ge : 16 ≤ X) (hX_pos : 0 < X)
    (hU₀_ge1 : 1 ≤ U₀) (hU₀_le_T : U₀ ≤ X ^ 4)
    (hci_1 : IntervalIntegrable (fun t : ℝ => t ^ (δ / 16 - 1)) volume U₀ (X ^ 4)) :
    let η : ℝ := δ / 16
    let σ₁ : ℝ := β - 1 / 2 + η
    (4 * C_iz * X ^ (σ₁ / 2)) * (∫ t in U₀..(X ^ 4), t ^ (η - 1)) ≤
      (4 * C_iz / η) * X ^ (1 / 5 - δ / 2) := by
  intro η σ₁
  have hη0 : 0 < η := by dsimp only [η]; linarith
  have hint : (∫ t in U₀..(X ^ 4), t ^ (η - 1)) ≤ (X ^ 4) ^ η / η := by
    have hF : ∀ t ∈ Set.uIcc U₀ (X ^ 4), HasDerivAt (fun x : ℝ => x ^ η / η) (t ^ (η - 1)) t := by
      intro t ht; rw [Set.uIcc_of_le hU₀_le_T] at ht
      refine ((Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))).div_const η).congr_deriv ?_
      field_simp [hη0.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hci_1, ← sub_div]
    exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (by linarith only [hU₀_ge1]) η)) hη0.le
  have hTη : (X ^ 4) ^ η = X ^ (4 * η) := by
    rw [show X ^ 4 = X ^ (4 : ℝ) by norm_num, ← Real.rpow_mul hX_pos.le]
  have hneg : X ^ (σ₁ / 2) * X ^ (4 * η) ≤ 1 := by
    rw [← Real.rpow_add hX_pos]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by dsimp only [σ₁, η]; linarith)
  calc _ ≤ (4 * C_iz * X ^ (σ₁ / 2)) * (X ^ (4 * η) / η) := by
        rw [← hTη]; exact mul_le_mul_of_nonneg_left hint (by positivity)
    _ = (4 * C_iz / η) * (X ^ (σ₁ / 2) * X ^ (4 * η)) := by ring
    _ ≤ (4 * C_iz / η) * 1 := mul_le_mul_of_nonneg_left hneg (by positivity)
    _ ≤ (4 * C_iz / η) * X ^ (1 / 5 - δ / 2) := mul_le_mul_of_nonneg_left
        (Real.one_le_rpow (by linarith) (by linarith)) (by positivity)

private lemma f0_tail_I_2 {δ β X U₀ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hβ : β = 2 / 5 - 2 * δ)
    {C_iz : ℝ} (hC_iz : 0 < C_iz) (hX_ge : 16 ≤ X) (hX_pos : 0 < X)
    (hU₀_ge : Real.sqrt X / 2 ≤ U₀) (hU₀_le_T : U₀ ≤ X ^ 4)
    (hci_2 : IntervalIntegrable (fun t : ℝ => t ^ (δ / 16 - 2)) volume U₀ (X ^ 4)) :
    let η : ℝ := δ / 16
    let σ₁ : ℝ := β - 1 / 2 + η
    (8 * C_iz * Real.sqrt X * X ^ (σ₁ / 2)) * (∫ t in U₀..(X ^ 4), t ^ (η - 2)) ≤
      (16 * C_iz / (1 - η)) * X ^ (1 / 5 - δ / 2) := by
  intro η σ₁
  have hη0 : 0 < η := by dsimp only [η]; linarith
  have hη1 : η ≤ 1 / 4 := by dsimp only [η]; linarith
  have h1η : 0 < 1 - η := by linarith only [hη1]
  have hint : (∫ t in U₀..(X ^ 4), t ^ (η - 2)) ≤ U₀ ^ (η - 1) / (1 - η) := by
    have hF : ∀ t ∈ Set.uIcc U₀ (X ^ 4),
        HasDerivAt (fun x : ℝ => -(x ^ (η - 1) / (1 - η))) (t ^ (η - 2)) t := by
      intro t ht; rw [Set.uIcc_of_le hU₀_le_T] at ht
      refine (((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (lt_of_lt_of_le (by positivity) (hU₀_ge.trans ht.1))))).div_const
        (1 - η)).neg).congr_deriv ?_
      rw [show η - 1 - 1 = η - 2 by ring]; field_simp [h1η.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hci_2]
    have hTnn : 0 ≤ (X ^ 4) ^ (η - 1) / (1 - η) := div_nonneg (by positivity) h1η.le
    linarith
  have hsqU : Real.sqrt X * U₀ ^ (η - 1) ≤ 2 * X ^ (η / 2) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hU₀_ge (by linarith : η - 1 ≤ 0)
    rw [Real.div_rpow (Real.sqrt_nonneg X) (by norm_num), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hX_pos.le] at h1
    have h2 : (2 : ℝ) ^ (-(η - 1)) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : -(η - 1) ≤ 1)).trans (by norm_num)
    calc Real.sqrt X * U₀ ^ (η - 1)
        ≤ X ^ (1 / 2 : ℝ) * (X ^ (1 / 2 * (η - 1)) * 2) := by
          rw [← Real.sqrt_eq_rpow]; exact mul_le_mul_of_nonneg_left
            (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) (Real.sqrt_nonneg X)
      _ = 2 * (X ^ (1 / 2 : ℝ) * X ^ (1 / 2 * (η - 1))) := by ring
      _ = 2 * X ^ (1 / 2 + 1 / 2 * (η - 1)) := by rw [← Real.rpow_add hX_pos]
      _ = 2 * X ^ (η / 2) := by congr 2; ring
  have hneg : X ^ (σ₁ / 2) * X ^ (η / 2) ≤ 1 := by
    rw [← Real.rpow_add hX_pos]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by dsimp only [σ₁, η]; linarith)
  calc _ ≤ (8 * C_iz * Real.sqrt X * X ^ (σ₁ / 2)) * (U₀ ^ (η - 1) / (1 - η)) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = (8 * C_iz / (1 - η)) * (X ^ (σ₁ / 2) * (Real.sqrt X * U₀ ^ (η - 1))) := by ring
    _ ≤ (8 * C_iz / (1 - η)) * (X ^ (σ₁ / 2) * (2 * X ^ (η / 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqU (by positivity)) (div_nonneg (by positivity) h1η.le)
    _ = (16 * C_iz / (1 - η)) * (X ^ (σ₁ / 2) * X ^ (η / 2)) := by ring
    _ ≤ (16 * C_iz / (1 - η)) * 1 := mul_le_mul_of_nonneg_left hneg (div_nonneg (by positivity) h1η.le)
    _ ≤ (16 * C_iz / (1 - η)) * X ^ (1 / 5 - δ / 2) := mul_le_mul_of_nonneg_left
        (Real.one_le_rpow (by linarith) (by linarith)) (div_nonneg (by positivity) h1η.le)

private lemma f0_tail_pt {δ β X y C_iz : ℝ} {M₀ : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hβ : β = 2 / 5 - 2 * δ)
    (hC_iz : 0 < C_iz)
    (hbd_iz : ∀ s : ℂ, β - 1 / 2 + δ / 16 ≤ s.re → ‖invZeta (s + 1 - (β : ℂ))‖ ≤ C_iz * (1 + |s.im|) ^ (δ / 16))
    (hX_ge : 16 ≤ X) (hX_pos : 0 < X)
    (hy_lo : Real.sqrt X / 2 ≤ y) (hy_pos : 0 < y)
    (hM₀_ge1 : 1 ≤ M₀) (hM₀_lo : Real.sqrt X / 4 ≤ (M₀ : ℝ))
    (hu_sub_M0 : 0 ≤ X / y - (M₀ : ℝ) ∧ X / y - (M₀ : ℝ) ≤ 1)
    (hy_sigma_le : y ^ (β - 1 / 2 + δ / 16) ≤ 2 * X ^ ((β - 1 / 2 + δ / 16) / 2))
    (hH_rewrite : ∀ t : ℝ,
      let s : ℂ := ((β - 1 / 2 + δ / 16 : ℝ) : ℂ) + (t : ℂ) * I
      f0H X y M₀ s = (X : ℂ) ^ s * (∑ m ∈ Finset.Icc 1 M₀, (m : ℂ) ^ (-s)) / s -
        (M₀ : ℂ) * (y : ℂ) ^ s / s + (X : ℂ) * (y : ℂ) ^ (s - 1) / (s - 1))
    (hX_u_id : ∀ s : ℂ, (X : ℂ) ^ s * ((X / y : ℝ) : ℂ) ^ (1 - s) = ((X / y : ℝ) : ℂ) * (y : ℂ) ^ s ∧
      ((X / y : ℝ) : ℂ) * (y : ℂ) ^ s = (X : ℂ) * (y : ℂ) ^ (s - 1))
    (sgn : ℝ) (hsgn : |sgn| = 1) :
    let η : ℝ := δ / 16
    let σ₁ : ℝ := β - 1 / 2 + η
    let U₀ : ℝ := Real.pi * (M₀ : ℝ)
    let T : ℝ := X ^ 4
    let P : ℝ → ℂ := fun t => ∑ m ∈ Finset.Icc 1 M₀, (m : ℂ) ^ (-((σ₁ : ℂ) + (t : ℂ) * I))
    ∀ t ∈ Set.Icc U₀ T,
      ‖f0f β X y M₀ ((σ₁ : ℂ) + ((sgn * t : ℝ) : ℂ) * I)‖ ≤
        (C_iz * X ^ σ₁) * ((1 + t) ^ η * ‖P t‖ / ‖(σ₁ : ℂ) + (t : ℂ) * I‖) +
        (4 * C_iz * X ^ (σ₁ / 2)) * t ^ (η - 1) +
        (8 * C_iz * Real.sqrt X * X ^ (σ₁ / 2)) * t ^ (η - 2) := by
  intro η σ₁ U₀ T P
  let u : ℝ := X / y
  let H := f0H X y M₀
  let f := f0f β X y M₀
  have hη0 : 0 < η := by dsimp only [η]; linarith
  have hη1 : η ≤ 1 / 4 := by dsimp only [η]; linarith
  have hσhi : σ₁ < 0 := by dsimp only [σ₁, η]; linarith
  have hsq_ge : 4 ≤ Real.sqrt X := by rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]; exact Real.sqrt_le_sqrt hX_ge
  have hU₀_ge : Real.sqrt X / 2 ≤ U₀ := by dsimp only [U₀]; nlinarith [Real.pi_gt_three]
  have hU₀_ge1 : 1 ≤ U₀ := by linarith
  intro t ht
  have ht0 : 0 < t := by linarith [ht.1]
  have ht1 : 1 ≤ t := hU₀_ge1.trans ht.1
  set s : ℂ := (σ₁ : ℂ) + ((sgn * t : ℝ) : ℂ) * I
  have hs0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this; linarith
  have hs1 : s - 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this; linarith
  have hre_s : s.re = σ₁ := by simp [s]
  have him_s : |s.im| = t := by simp [s, abs_mul, hsgn, abs_of_pos ht0]
  have hns_t : t ≤ ‖s‖ := by have := Complex.abs_im_le_norm s; rwa [him_s] at this
  have hns1_t : t ≤ ‖s - 1‖ := by
    have := Complex.abs_im_le_norm (s - 1)
    have him1 : (s - 1).im = s.im := by simp
    rw [him1, him_s] at this; exact this
  have hns_eq : ‖s‖ = ‖(σ₁ : ℂ) + (t : ℂ) * I‖ := by
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hsgn with rfl | rfl
    · simp [s]
    · have : s = starRingEnd ℂ ((σ₁ : ℂ) + (t : ℂ) * I) := by simp [s, Complex.conj_ofReal]
      rw [this, Complex.norm_conj]
  have hP_norm : ‖∑ m ∈ Finset.Icc 1 M₀, (m : ℂ) ^ (-s)‖ = ‖P t‖ := by
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hsgn with rfl | rfl
    · simp [s, P]
    · have : (∑ m ∈ Finset.Icc 1 M₀, (m : ℂ) ^ (-s)) = starRingEnd ℂ (P t) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun m hm => ?_
        have hm0 : (0 : ℝ) < m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)),
          Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)),
          ← Complex.exp_conj, map_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_log hm0.le,
          Complex.conj_ofReal]
        congr 2; simp [s, Complex.conj_ofReal]
      rw [this, Complex.norm_conj]
  have hH_tail : f0H X y M₀ s = (X : ℂ) ^ s * (∑ m ∈ Finset.Icc 1 M₀, (m : ℂ) ^ (-s)) / s +
      (((u - (M₀ : ℝ) : ℝ) : ℂ) * (y : ℂ) ^ s) / s +
      (u : ℂ) * (y : ℂ) ^ s / (s * (s - 1)) := by
    have hrr := hH_rewrite (sgn * t)
    dsimp only at hrr
    change f0H X y M₀ s = _ at hrr
    rw [hrr]
    obtain ⟨_, hu2⟩ := hX_u_id s
    have halg : ∀ z a b c : ℂ, z ≠ 0 → z - 1 ≠ 0 →
        a / z - b / z + c / (z - 1) = a / z + (c - b) / z + c / (z * (z - 1)) :=
      fun z a b c hz hz1 => by field_simp [hz, hz1]; ring
    have heq := halg s ((X : ℂ) ^ s * ∑ m ∈ Finset.Icc 1 M₀, (m : ℂ) ^ (-s))
      ((M₀ : ℂ) * (y : ℂ) ^ s) ((u : ℂ) * (y : ℂ) ^ s) hs0 hs1
    rw [← hu2, heq]; push_cast; ring
  have hiz : ‖invZeta (s + 1 - (β : ℂ))‖ ≤ C_iz * (1 + t) ^ η := by
    simpa [him_s] using hbd_iz s (by dsimp only [σ₁, η] at hre_s; linarith only [hre_s])
  have h1t : (1 + t) ^ η ≤ 2 * t ^ η := by
    have h := Real.rpow_le_rpow (by linarith) (show 1 + t ≤ 2 * t by linarith) hη0.le
    rw [Real.mul_rpow (by norm_num) ht0.le] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : η ≤ 1)).trans (by norm_num))
      (by positivity))
  have hu_hi : u ≤ 2 * Real.sqrt X := by
    dsimp only [u]
    calc X / y ≤ X / (Real.sqrt X / 2) := div_le_div_of_nonneg_left hX_pos.le (by positivity) hy_lo
      _ = 2 * Real.sqrt X := by
          have : Real.sqrt X ≠ 0 := by linarith
          field_simp [this]; rw [sq]; exact (Real.mul_self_sqrt hX_pos.le).symm
  have hA : ‖(X : ℂ) ^ s * (∑ m ∈ Finset.Icc 1 M₀, (m : ℂ) ^ (-s)) / s‖ ≤
      X ^ σ₁ * ‖P t‖ / ‖(σ₁ : ℂ) + (t : ℂ) * I‖ := by
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, hre_s, hP_norm, hns_eq]
  have hB : ‖(((u - (M₀ : ℝ) : ℝ) : ℂ) * (y : ℂ) ^ s) / s‖ ≤ 2 * X ^ (σ₁ / 2) / t := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu_sub_M0.1,
      Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, hre_s]
    exact div_le_div₀ (by positivity)
      ((mul_le_of_le_one_left (by positivity) hu_sub_M0.2).trans hy_sigma_le) ht0 hns_t
  have hC : ‖(u : ℂ) * (y : ℂ) ^ s / (s * (s - 1))‖ ≤ 4 * Real.sqrt X * X ^ (σ₁ / 2) / t ^ 2 := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos hX_pos hy_pos), Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, hre_s]
    refine div_le_div₀ (by positivity) ?_ (by positivity) (by nlinarith)
    calc (X / y) * y ^ σ₁ ≤ (2 * Real.sqrt X) * (2 * X ^ (σ₁ / 2)) :=
          mul_le_mul hu_hi hy_sigma_le (Real.rpow_nonneg hy_pos.le _) (by positivity)
      _ = 4 * Real.sqrt X * X ^ (σ₁ / 2) := by ring
  dsimp only [f, f0f, H] at hH_tail ⊢; rw [norm_mul, hH_tail]
  refine (mul_le_mul hiz (norm_add_three_le _ _ _) (norm_nonneg _) (by positivity)).trans ?_
  have h1 : (C_iz * (1 + t) ^ η) * ‖(X : ℂ) ^ s * (∑ m ∈ Finset.Icc 1 M₀, (m : ℂ) ^ (-s)) / s‖ ≤
      (C_iz * X ^ σ₁) * ((1 + t) ^ η * ‖P t‖ / ‖(σ₁ : ℂ) + (t : ℂ) * I‖) := by
    calc _ ≤ (C_iz * (1 + t) ^ η) * (X ^ σ₁ * ‖P t‖ / ‖(σ₁ : ℂ) + (t : ℂ) * I‖) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
      _ = _ := by ring
  have h2 : (C_iz * (1 + t) ^ η) * ‖(((u - (M₀ : ℝ) : ℝ) : ℂ) * (y : ℂ) ^ s) / s‖ ≤
      (4 * C_iz * X ^ (σ₁ / 2)) * t ^ (η - 1) := by
    calc _ ≤ (C_iz * (2 * t ^ η)) * (2 * X ^ (σ₁ / 2) / t) :=
          mul_le_mul (by gcongr) hB (norm_nonneg _) (by positivity)
      _ = (4 * C_iz * X ^ (σ₁ / 2)) * (t ^ η / t) := by ring
      _ = (4 * C_iz * X ^ (σ₁ / 2)) * t ^ (η - 1) := by
          rw [div_eq_mul_inv (t ^ η) t, ← Real.rpow_neg_one t, ← Real.rpow_add ht0, ← sub_eq_add_neg]
  have h3 : (C_iz * (1 + t) ^ η) * ‖(u : ℂ) * (y : ℂ) ^ s / (s * (s - 1))‖ ≤
      (8 * C_iz * Real.sqrt X * X ^ (σ₁ / 2)) * t ^ (η - 2) := by
    calc _ ≤ (C_iz * (2 * t ^ η)) * (4 * Real.sqrt X * X ^ (σ₁ / 2) / t ^ 2) :=
          mul_le_mul (by gcongr) hC (norm_nonneg _) (by positivity)
      _ = (8 * C_iz * Real.sqrt X * X ^ (σ₁ / 2)) * (t ^ η / t ^ 2) := by ring
      _ = (8 * C_iz * Real.sqrt X * X ^ (σ₁ / 2)) * t ^ (η - 2) := by
          rw [show t ^ 2 = t ^ (2 : ℝ) by norm_num, div_eq_mul_inv (t ^ η) (t ^ (2 : ℝ)),
            ← Real.rpow_neg ht0.le 2, ← Real.rpow_add ht0, ← sub_eq_add_neg]
  linarith

private lemma f0_tail_one {δ β X y C_iz : ℝ} {M₀ : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hβ : β = 2 / 5 - 2 * δ)
    (hC_iz : 0 < C_iz)
    (hbd_iz : ∀ s : ℂ, β - 1 / 2 + δ / 16 ≤ s.re → ‖invZeta (s + 1 - (β : ℂ))‖ ≤ C_iz * (1 + |s.im|) ^ (δ / 16))
    (hX_ge : 16 ≤ X) (hX_pos : 0 < X)
    (hy_lo : Real.sqrt X / 2 ≤ y) (hy_pos : 0 < y)
    (hM₀_ge1 : 1 ≤ M₀) (hM₀_lo : Real.sqrt X / 4 ≤ (M₀ : ℝ)) (hM₀_hi : (M₀ : ℝ) ≤ 2 * Real.sqrt X)
    (hu_sub_M0 : 0 ≤ X / y - (M₀ : ℝ) ∧ X / y - (M₀ : ℝ) ≤ 1)
    (hy_sigma_le : y ^ (β - 1 / 2 + δ / 16) ≤ 2 * X ^ ((β - 1 / 2 + δ / 16) / 2))
    (hcf_vert : Continuous fun t : ℝ => f0f β X y M₀ (((β - 1 / 2 + δ / 16 : ℝ) : ℂ) + (t : ℂ) * I))
    (sgn : ℝ) (hsgn : |sgn| = 1) :
    let η : ℝ := δ / 16
    let σ₁ : ℝ := β - 1 / 2 + η
    let U₀ : ℝ := Real.pi * (M₀ : ℝ)
    let T : ℝ := X ^ 4
    let C_geom : ℝ := (1 - (2 : ℝ) ^ (-η))⁻¹
    let C_tail : ℝ := 8 * C_iz / η + 32 * C_iz / (1 - η) + 96 * C_iz * C_geom * 4
    ‖∫ t in U₀..T, f0f β X y M₀ ((σ₁ : ℂ) + ((sgn * t : ℝ) : ℂ) * I)‖ ≤
      (C_tail / 2) * X ^ (1 / 5 - δ / 2) := by
  intro η σ₁ U₀ T C_geom C_tail
  let u : ℝ := X / y
  let H := f0H X y M₀
  let f := f0f β X y M₀
  have hβ0 : 0 < β := by linarith
  have hβ1 : β < 1 / 2 := by linarith
  have hη0 : 0 < η := by dsimp only [η]; linarith
  have hη1 : η ≤ 1 / 4 := by dsimp only [η]; linarith
  have hσlo : -1 / 4 < σ₁ := by dsimp only [σ₁, η]; linarith
  have hσhi : σ₁ < 0 := by dsimp only [σ₁, η]; linarith
  have hC_geom_pos : 0 < C_geom := inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))
  have hsq_ge : 4 ≤ Real.sqrt X := by rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]; exact Real.sqrt_le_sqrt hX_ge
  have hU₀_ge : Real.sqrt X / 2 ≤ U₀ := by dsimp only [U₀]; nlinarith [Real.pi_gt_three]
  have hU₀_ge1 : 1 ≤ U₀ := by linarith
  have hU₀_hi : U₀ ≤ 8 * Real.sqrt X := by dsimp only [U₀]; nlinarith [Real.pi_le_four]
  have hU₀_le_T : U₀ ≤ T := by
    have hsqX : Real.sqrt X ≤ X := by nlinarith [Real.sq_sqrt hX_pos.le, hsq_ge]
    have hX2 : X ≤ X ^ 2 := by nlinarith [hX_ge]
    have hX4 : X ^ 2 ≤ X ^ 4 := by nlinarith [hX_ge, hX2]
    dsimp only [T]; nlinarith [hU₀_hi, hsqX, hX2, hX4, hX_ge]
  have hH_rewrite : ∀ t : ℝ,
      let s : ℂ := (σ₁ : ℂ) + (t : ℂ) * I
      H s = (X : ℂ) ^ s * (∑ m ∈ Finset.Icc 1 M₀, (m : ℂ) ^ (-s)) / s -
        (M₀ : ℂ) * (y : ℂ) ^ s / s + (X : ℂ) * (y : ℂ) ^ (s - 1) / (s - 1) := by
    intro t s
    have hs0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this; linarith
    dsimp only [H, f0H]
    have hterm : ∀ m ∈ Finset.Icc 1 M₀,
        (if s = 0 then (Real.log (X / ((m : ℝ) * y)) : ℂ)
          else (((X / (m : ℝ) : ℝ) : ℂ) ^ s - (y : ℂ) ^ s) / s) =
        (X : ℂ) ^ s * (m : ℂ) ^ (-s) / s - (y : ℂ) ^ s / s := fun m hm => by
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      rw [ite_eq_right hs0, sub_div]
      congr 1; congr 1
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hX_pos hm0).ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hX_pos.ne'),
        Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)),
        ← Complex.exp_add, ← Complex.ofReal_log (div_pos hX_pos hm0).le,
        ← Complex.ofReal_log hX_pos.le, ← Complex.ofReal_natCast, ← Complex.ofReal_log hm0.le,
        Real.log_div hX_pos.ne' hm0.ne']
      congr 1; push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    simp [mul_div_assoc]
  have hX_u_id : ∀ s : ℂ, (X : ℂ) ^ s * (u : ℂ) ^ (1 - s) = (u : ℂ) * (y : ℂ) ^ s ∧
      (u : ℂ) * (y : ℂ) ^ s = (X : ℂ) * (y : ℂ) ^ (s - 1) := by
    intro s
    have hu0 : 0 < u := div_pos hX_pos hy_pos
    have hXuy : (X : ℂ) = (u : ℂ) * (y : ℂ) := by
      dsimp only [u]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hy_pos.ne']
    have h2 : (u : ℂ) * (y : ℂ) ^ s = (X : ℂ) * (y : ℂ) ^ (s - 1) := by
      rw [hXuy, mul_assoc]
      congr 1
      rw [show (y : ℂ) * (y : ℂ) ^ (s - 1) = (y : ℂ) ^ (1 : ℂ) * (y : ℂ) ^ (s - 1) by rw [Complex.cpow_one],
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy_pos.ne')]
      congr 2; ring
    refine ⟨?_, h2⟩
    rw [hXuy, Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hu0.ne')
        (Complex.ofReal_ne_zero.mpr hy_pos.ne')),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu0.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy_pos.ne'),
      ← Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_log (mul_pos hu0 hy_pos).le,
      ← Complex.ofReal_log hu0.le, ← Complex.ofReal_log hy_pos.le,
      Real.log_mul hu0.ne' hy_pos.ne']
    rw [show (u : ℂ) = Complex.exp (Real.log u : ℂ) by
      rw [← Complex.ofReal_exp, Real.exp_log hu0], ← Complex.exp_add]
    congr 1; push_cast; ring
  have htail_one : ∀ sgn : ℝ, |sgn| = 1 →
      ‖∫ t in U₀..T, f ((σ₁ : ℂ) + ((sgn * t : ℝ) : ℂ) * I)‖ ≤
        (C_tail / 2) * X ^ (1 / 5 - δ / 2) := by
    intro sgn hsgn
    let P : ℝ → ℂ := fun t => ∑ m ∈ Finset.Icc 1 M₀, (m : ℂ) ^ (-((σ₁ : ℂ) + (t : ℂ) * I))
    have hP_cont : Continuous P := by
      have hall : ∀ s : Finset ℕ, (∀ m ∈ s, Continuous fun r : ℝ => (m : ℂ) ^ (-((σ₁ : ℂ) + (r : ℂ) * I))) →
          Continuous fun r : ℝ => ∑ m ∈ s, (m : ℂ) ^ (-((σ₁ : ℂ) + (r : ℂ) * I)) := fun s hs => by
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert a s ha ih =>
          have : (fun r : ℝ => ∑ m ∈ insert a s, (m : ℂ) ^ (-((σ₁ : ℂ) + (r : ℂ) * I))) =
              fun r : ℝ => (a : ℂ) ^ (-((σ₁ : ℂ) + (r : ℂ) * I)) + ∑ m ∈ s, (m : ℂ) ^ (-((σ₁ : ℂ) + (r : ℂ) * I)) :=
            funext fun r => Finset.sum_insert ha
          rw [this]
          exact (hs a (Finset.mem_insert_self a s)).add (ih fun m hm => hs m (Finset.mem_insert_of_mem hm))
      refine hall _ fun m hm => ?_
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
      have : (fun r : ℝ => (m : ℂ) ^ (-((σ₁ : ℂ) + (r : ℂ) * I))) =
          fun r : ℝ => Complex.exp (Complex.log (m : ℂ) * (-((σ₁ : ℂ) + (r : ℂ) * I))) :=
        funext fun r => Complex.cpow_def_of_ne_zero hm0 _
      rw [this]; exact Complex.continuous_exp.comp
        (continuous_const.mul ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg))
    have hpt := f0_tail_pt hδ0 hδ1 hβ hC_iz hbd_iz hX_ge hX_pos hy_lo hy_pos hM₀_ge1 hM₀_lo hu_sub_M0 hy_sigma_le hH_rewrite hX_u_id sgn hsgn
    have hci_f : IntervalIntegrable (fun t : ℝ => ‖f ((σ₁ : ℂ) + ((sgn * t : ℝ) : ℂ) * I)‖) volume U₀ T :=
      ((hcf_vert.norm).comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    have hci_P : IntervalIntegrable (fun t : ℝ =>
        (1 + t) ^ η * ‖P t‖ / ‖(σ₁ : ℂ) + (t : ℂ) * I‖) volume U₀ T :=
      (ContinuousOn.div
        (((continuous_const.add continuous_id).rpow_const fun _ => Or.inr hη0.le).mul hP_cont.norm).continuousOn
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).norm.continuousOn
        fun t _ => norm_ne_zero_iff.mpr fun h => by
          have := congrArg Complex.re h; simp at this; linarith).intervalIntegrable
    have hci_1 : IntervalIntegrable (fun t : ℝ => t ^ (η - 1)) volume U₀ T :=
      ContinuousOn.intervalIntegrable fun t ht => by
        rw [Set.uIcc_of_le hU₀_le_T] at ht
        exact (Real.continuousAt_rpow_const t _ (Or.inl (by linarith [ht.1]))).continuousWithinAt
    have hci_2 : IntervalIntegrable (fun t : ℝ => t ^ (η - 2)) volume U₀ T :=
      ContinuousOn.intervalIntegrable fun t ht => by
        rw [Set.uIcc_of_le hU₀_le_T] at ht
        exact (Real.continuousAt_rpow_const t _ (Or.inl (by linarith [ht.1]))).continuousWithinAt
    have hI_P := f0_tail_I_P hδ0 hδ1 hβ hC_iz hX_ge hX_pos hM₀_ge1 hM₀_hi hU₀_le_T
    have hI_1 := f0_tail_I_1 hδ0 hδ1 hβ hC_iz hX_ge hX_pos hU₀_ge1 hU₀_le_T hci_1
    have hI_2 := f0_tail_I_2 hδ0 hδ1 hβ hC_iz hX_ge hX_pos hU₀_ge hU₀_le_T hci_2
    refine (intervalIntegral.norm_integral_le_integral_norm hU₀_le_T).trans ?_
    have hmono := intervalIntegral.integral_mono_on hU₀_le_T hci_f
      (((hci_P.const_mul _).add (hci_1.const_mul _)).add (hci_2.const_mul _)) hpt
    rw [intervalIntegral.integral_add ((hci_P.const_mul _).add (hci_1.const_mul _)) (hci_2.const_mul _),
      intervalIntegral.integral_add (hci_P.const_mul _) (hci_1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hmono
    refine hmono.trans ?_
    have hI_P' : C_iz * X ^ σ₁ * (∫ t in U₀..T, (1 + t) ^ η * ‖P t‖ / ‖(σ₁ : ℂ) + (t : ℂ) * I‖) ≤
        48 * C_iz * C_geom * 4 * X ^ (1 / 5 - δ / 2) := hI_P
    have hI_1' : 4 * C_iz * X ^ (σ₁ / 2) * (∫ t in U₀..T, t ^ (η - 1)) ≤
        4 * C_iz / η * X ^ (1 / 5 - δ / 2) := hI_1
    have hI_2' : 8 * C_iz * Real.sqrt X * X ^ (σ₁ / 2) * (∫ t in U₀..T, t ^ (η - 2)) ≤
        16 * C_iz / (1 - η) * X ^ (1 / 5 - δ / 2) := hI_2
    have hsum := add_le_add (add_le_add hI_P' hI_1') hI_2'
    refine hsum.trans_eq ?_
    dsimp only [C_tail]; ring
  exact htail_one sgn hsgn

private lemma f0_vert_cont (hRH : RiemannHypothesis) {β X y σ₁ : ℝ} {M₀ : ℕ}
    (hX_pos : 0 < X) (hy_pos : 0 < y) (hσhi : σ₁ < 0) (hre_gt : 1 / 2 < σ₁ + 1 - β) :
    Continuous fun t : ℝ => f0f β X y M₀ ((σ₁ : ℂ) + (t : ℂ) * I) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  set s : ℂ := (σ₁ : ℂ) + (t : ℂ) * I
  have hs0 : s ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.zero_re] at this
    linarith only [this, hσhi]
  have hs1 : s - 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp only [s, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.one_re,
      Complex.zero_re] at this
    linarith only [this, hσhi]
  have hre : 1 / 2 < (s + 1 - (β : ℂ)).re := by
    have : (s + 1 - (β : ℂ)).re = σ₁ + 1 - β := by
      simp only [s, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.one_re]
    linarith only [this, hre_gt]
  have hiz_c : ContinuousAt (fun r : ℝ => invZeta (((σ₁ : ℂ) + (r : ℂ) * I) + 1 - (β : ℂ))) t := by
    have hlin : Continuous fun r : ℝ => ((σ₁ : ℂ) + (r : ℂ) * I) + 1 - (β : ℂ) :=
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add continuous_const).sub
        continuous_const
    exact ContinuousAt.comp (g := invZeta) (invZeta_differentiableAt hRH hre).continuousAt (hlin.continuousAt (x := t))
  have hcp : ∀ r : ℝ, 0 < r → ContinuousAt (fun τ : ℝ => (r : ℂ) ^ ((σ₁ : ℂ) + (τ : ℂ) * I)) t :=
    fun r hr => by
      have : (fun τ : ℝ => (r : ℂ) ^ ((σ₁ : ℂ) + (τ : ℂ) * I)) =
          fun τ : ℝ => Complex.exp (Complex.log (r : ℂ) * ((σ₁ : ℂ) + (τ : ℂ) * I)) :=
        funext fun τ => Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') _
      rw [this]; exact (Complex.continuous_exp.comp
        (continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).continuousAt
  have hH_c : ContinuousAt (fun r : ℝ => f0H X y M₀ ((σ₁ : ℂ) + (r : ℂ) * I)) t := by
    have hsum_c : ContinuousAt (fun r : ℝ => ∑ m ∈ Finset.Icc 1 M₀,
        if ((σ₁ : ℂ) + (r : ℂ) * I) = 0 then (Real.log (X / ((m : ℝ) * y)) : ℂ)
        else (((X / (m : ℝ) : ℝ) : ℂ) ^ ((σ₁ : ℂ) + (r : ℂ) * I) -
          (y : ℂ) ^ ((σ₁ : ℂ) + (r : ℂ) * I)) / ((σ₁ : ℂ) + (r : ℂ) * I)) t := by
      have hall : ∀ s : Finset ℕ, (∀ m ∈ s, ContinuousAt (fun r : ℝ =>
          if ((σ₁ : ℂ) + (r : ℂ) * I) = 0 then (Real.log (X / ((m : ℝ) * y)) : ℂ)
          else (((X / (m : ℝ) : ℝ) : ℂ) ^ ((σ₁ : ℂ) + (r : ℂ) * I) -
            (y : ℂ) ^ ((σ₁ : ℂ) + (r : ℂ) * I)) / ((σ₁ : ℂ) + (r : ℂ) * I)) t) →
          ContinuousAt (fun r : ℝ => ∑ m ∈ s,
          if ((σ₁ : ℂ) + (r : ℂ) * I) = 0 then (Real.log (X / ((m : ℝ) * y)) : ℂ)
          else (((X / (m : ℝ) : ℝ) : ℂ) ^ ((σ₁ : ℂ) + (r : ℂ) * I) -
            (y : ℂ) ^ ((σ₁ : ℂ) + (r : ℂ) * I)) / ((σ₁ : ℂ) + (r : ℂ) * I)) t := fun s hs => by
        induction s using Finset.induction_on with
        | empty => simpa using continuousAt_const
        | @insert a s ha ih =>
          have : (fun r : ℝ => ∑ m ∈ insert a s,
              if ((σ₁ : ℂ) + (r : ℂ) * I) = 0 then (Real.log (X / ((m : ℝ) * y)) : ℂ)
              else (((X / (m : ℝ) : ℝ) : ℂ) ^ ((σ₁ : ℂ) + (r : ℂ) * I) -
                (y : ℂ) ^ ((σ₁ : ℂ) + (r : ℂ) * I)) / ((σ₁ : ℂ) + (r : ℂ) * I)) =
            fun r : ℝ =>
              (if ((σ₁ : ℂ) + (r : ℂ) * I) = 0 then (Real.log (X / ((a : ℝ) * y)) : ℂ)
               else (((X / (a : ℝ) : ℝ) : ℂ) ^ ((σ₁ : ℂ) + (r : ℂ) * I) -
                 (y : ℂ) ^ ((σ₁ : ℂ) + (r : ℂ) * I)) / ((σ₁ : ℂ) + (r : ℂ) * I)) +
              ∑ m ∈ s,
                if ((σ₁ : ℂ) + (r : ℂ) * I) = 0 then (Real.log (X / ((m : ℝ) * y)) : ℂ)
                else (((X / (m : ℝ) : ℝ) : ℂ) ^ ((σ₁ : ℂ) + (r : ℂ) * I) -
                  (y : ℂ) ^ ((σ₁ : ℂ) + (r : ℂ) * I)) / ((σ₁ : ℂ) + (r : ℂ) * I) :=
            funext fun r => Finset.sum_insert ha
          rw [this]; exact (hs a (Finset.mem_insert_self a s)).add (ih fun m hm => hs m (Finset.mem_insert_of_mem hm))
      refine hall _ fun m hm => ?_
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      have hev : (fun r : ℝ =>
          if ((σ₁ : ℂ) + (r : ℂ) * I) = 0 then (Real.log (X / ((m : ℝ) * y)) : ℂ)
          else (((X / (m : ℝ) : ℝ) : ℂ) ^ ((σ₁ : ℂ) + (r : ℂ) * I) -
            (y : ℂ) ^ ((σ₁ : ℂ) + (r : ℂ) * I)) / ((σ₁ : ℂ) + (r : ℂ) * I)) =
        fun r : ℝ => (((X / (m : ℝ) : ℝ) : ℂ) ^ ((σ₁ : ℂ) + (r : ℂ) * I) -
          (y : ℂ) ^ ((σ₁ : ℂ) + (r : ℂ) * I)) / ((σ₁ : ℂ) + (r : ℂ) * I) :=
        funext fun r => ite_eq_right fun h => by
          have := congrArg Complex.re h
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.zero_re] at this
          linarith only [this, hσhi]
      rw [hev]
      exact ((hcp _ (div_pos hX_pos hm0)).sub (hcp _ hy_pos)).div
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt hs0
    have hlast_c : ContinuousAt (fun r : ℝ =>
        (X : ℂ) * (y : ℂ) ^ (((σ₁ : ℂ) + (r : ℂ) * I) - 1) / (((σ₁ : ℂ) + (r : ℂ) * I) - 1)) t := by
      have heq : (fun r : ℝ => (y : ℂ) ^ (((σ₁ : ℂ) + (r : ℂ) * I) - 1)) =
          fun r : ℝ => (y : ℂ) ^ (-1 : ℂ) * (y : ℂ) ^ ((σ₁ : ℂ) + (r : ℂ) * I) :=
        funext fun r => by
          rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy_pos.ne')]; congr 1; ring
      have heq2 : (fun r : ℝ =>
          (X : ℂ) * (y : ℂ) ^ (((σ₁ : ℂ) + (r : ℂ) * I) - 1) / (((σ₁ : ℂ) + (r : ℂ) * I) - 1)) =
          fun r : ℝ =>
          (X : ℂ) * ((y : ℂ) ^ (-1 : ℂ) * (y : ℂ) ^ ((σ₁ : ℂ) + (r : ℂ) * I)) / (((σ₁ : ℂ) + (r : ℂ) * I) - 1) :=
        funext fun r => by rw [congrFun heq r]
      rw [heq2]
      exact (continuousAt_const.mul (continuousAt_const.mul (hcp _ hy_pos))).div
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const).continuousAt hs1
    exact hsum_c.add hlast_c
  exact hiz_c.mul hH_c

private lemma f0_lo_int_bd {σ₁ U₀ T C_rem C_zet C_tail X δ : ℝ} {f : ℂ → ℂ}
    (hcf_vert : Continuous fun t : ℝ => f ((σ₁ : ℂ) + (t : ℂ) * I))
    (hmid_int : ‖(1 / (2 * (Real.pi : ℂ))) * ∫ t in (-U₀)..U₀, f ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤
      (C_rem + C_zet) * X ^ (1 / 5 - δ / 2))
    (htail_one : ∀ sgn : ℝ, |sgn| = 1 →
      ‖∫ t in U₀..T, f ((σ₁ : ℂ) + ((sgn * t : ℝ) : ℂ) * I)‖ ≤
        (C_tail / 2) * X ^ (1 / 5 - δ / 2)) :
    ‖(1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T, f ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤
      (C_rem + C_zet + C_tail) * X ^ (1 / 5 - δ / 2) := by
  have hcoef_2pi : ‖1 / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [one_div, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, one_div]
  have hcoef_le1 : (1 / (2 * Real.pi) : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith only [Real.pi_gt_three])]; linarith only [Real.pi_gt_three]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcf_vert.intervalIntegrable (-T) (-U₀))
        (hcf_vert.intervalIntegrable (-U₀) T),
      ← intervalIntegral.integral_add_adjacent_intervals (hcf_vert.intervalIntegrable (-U₀) U₀)
        (hcf_vert.intervalIntegrable U₀ T),
      mul_add, mul_add]
  have hneg_t : ‖(1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..(-U₀), f ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤
      (C_tail / 2) * X ^ (1 / 5 - δ / 2) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := U₀) (b := T)
      (fun t : ℝ => f ((σ₁ : ℂ) + (t : ℂ) * I))
    rw [← hcomp, norm_mul, hcoef_2pi]
    refine (mul_le_of_le_one_left (norm_nonneg _) hcoef_le1).trans ?_
    have h1 := htail_one (-1) (by norm_num)
    simp_rw [neg_one_mul] at h1
    exact h1
  have hpos_t : ‖(1 / (2 * (Real.pi : ℂ))) * ∫ t in U₀..T, f ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤
      (C_tail / 2) * X ^ (1 / 5 - δ / 2) := by
    rw [norm_mul, hcoef_2pi]
    refine (mul_le_of_le_one_left (norm_nonneg _) hcoef_le1).trans ?_
    have h1 := htail_one 1 (by norm_num)
    simp_rw [one_mul] at h1
    exact h1
  have htri := norm_add_three_le
    ((1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..(-U₀), f ((σ₁ : ℂ) + (t : ℂ) * I))
    ((1 / (2 * (Real.pi : ℂ))) * ∫ t in (-U₀)..U₀, f ((σ₁ : ℂ) + (t : ℂ) * I))
    ((1 / (2 * (Real.pi : ℂ))) * ∫ t in U₀..T, f ((σ₁ : ℂ) + (t : ℂ) * I))
  rw [← add_assoc]; linarith only [htri, hneg_t, hmid_int, hpos_t]

private lemma f0_I2_re_bd {β X σ₁ T C_per C_hor C_rem C_zet C_tail S_main δ : ℝ}
    {f : ℂ → ℂ} {I_vert2 : ℂ}
    (hshift : I_vert2 - invZeta (2 - (β : ℂ)) * (X : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) * (∫ t in (-T)..T, f ((σ₁ : ℂ) + (t : ℂ) * I)) -
      (1 / (2 * (Real.pi : ℂ) * I)) * (∫ σ in σ₁..2, f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) +
      (1 / (2 * (Real.pi : ℂ) * I)) * (∫ σ in σ₁..2, f ((σ : ℂ) + ((T : ℝ) : ℂ) * I)))
    (_hC_hor : C_hor = 20 * (C_hor / 20))
    (hhor1 : ‖(1 / (2 * (Real.pi : ℂ) * I)) * ∫ σ in σ₁..2, f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤
      (C_hor / 2) * X ^ (1 / 5 - δ / 2))
    (hhor2 : ‖(1 / (2 * (Real.pi : ℂ) * I)) * ∫ σ in σ₁..2, f ((σ : ℂ) + ((T : ℝ) : ℂ) * I)‖ ≤
      (C_hor / 2) * X ^ (1 / 5 - δ / 2))
    (hlo_int : ‖(1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T, f ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤
      (C_rem + C_zet + C_tail) * X ^ (1 / 5 - δ / 2))
    (hper_err : ‖I_vert2 - (S_main : ℂ)‖ ≤ C_per * X ^ (1 / 5 - δ / 2)) :
    |S_main - (invZeta (2 - (β : ℂ))).re * X| ≤
      (C_per + C_hor + C_rem + C_zet + C_tail) * X ^ (1 / 5 - δ / 2) := by
  have hsub_c : (S_main : ℂ) - invZeta (2 - (β : ℂ)) * (X : ℂ) =
      (I_vert2 - invZeta (2 - (β : ℂ)) * (X : ℂ)) - (I_vert2 - (S_main : ℂ)) := by ring
  have hre_eq : ((S_main : ℂ) - invZeta (2 - (β : ℂ)) * (X : ℂ)).re =
      S_main - (invZeta (2 - (β : ℂ))).re * X := by
    rw [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  rw [← hre_eq]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [hsub_c]
  have hsh_bd : ‖I_vert2 - invZeta (2 - (β : ℂ)) * (X : ℂ)‖ ≤
      (C_hor + C_rem + C_zet + C_tail) * X ^ (1 / 5 - δ / 2) := by
    rw [hshift]
    have htri := norm_add_three_le
      ((1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T, f ((σ₁ : ℂ) + (t : ℂ) * I))
      (-((1 / (2 * (Real.pi : ℂ) * I)) * ∫ σ in σ₁..2, f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)))
      ((1 / (2 * (Real.pi : ℂ) * I)) * ∫ σ in σ₁..2, f ((σ : ℂ) + ((T : ℝ) : ℂ) * I))
    rw [norm_neg, ← sub_eq_add_neg] at htri
    linarith only [htri, hlo_int, hhor1, hhor2]
  exact (norm_sub_le _ _).trans (by linarith only [hsh_bd, hper_err])

private lemma f0_hyp_err {δ β x : ℝ} {N D M₀ : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hβ : β = 2 / 5 - 2 * δ)
    (hx0 : 0 < x) (hN1 : 1 ≤ N) (hN_eq : N = ⌊x⌋₊)
    (hX_ge : 16 ≤ (N : ℝ) + 1 / 2) (hX_pos : 0 < (N : ℝ) + 1 / 2)
    (hD1 : 1 ≤ D) (hD_eq : D = Nat.floor (Real.sqrt ((N : ℝ) + 1 / 2)))
    (hD_le : (D : ℝ) ≤ 2 * Real.sqrt ((N : ℝ) + 1 / 2))
    (hM₀_eq : M₀ = Nat.floor (((N : ℝ) + 1 / 2) / ((D : ℝ) + 1 / 2)))
    (hiz_re_le : |(invZeta (2 - (β : ℂ))).re| ≤ 3)
    (hg0_abs_le : ∀ n : ℕ, 1 ≤ n → |g0 β n| ≤ (n : ℝ) ^ (β - 1)) :
    let X : ℝ := (N : ℝ) + 1 / 2
    let S_main : ℝ :=
      (∑ m ∈ Finset.Icc 1 M₀, ∑ d ∈ Finset.Icc 1 (N / m), g0 β d) -
      (M₀ : ℝ) * (∑ d ∈ Finset.Icc 1 D, g0 β d) +
      X * (∑ d ∈ Finset.Icc 1 D, g0 β d / (d : ℝ))
    |(∑ n ∈ Finset.Icc 1 N, f0 β n) - S_main| +
      |(invZeta (2 - (β : ℂ))).re * (X - x)| ≤ (2 * (1 + 1 / β) + 3) * X ^ (1 / 5 - δ / 2) := by
  intro X S_main
  have hβ0 : 0 < β := by linarith only [hδ1, hβ]
  have hβ1 : β < 1 / 2 := by linarith only [hδ0, hβ]
  have hdec := hyperbola_f0_decomp (β := β) hN1
  have hdiff1 : (∑ n ∈ Finset.Icc 1 N, f0 β n) - S_main =
      ∑ d ∈ Finset.Icc 1 D, g0 β d * (((N / d : ℕ) : ℝ) - X / (d : ℝ)) := by
    rw [hdec]; dsimp only [S_main, X]
    rw [← hD_eq, ← hM₀_eq]
    have hsub : (∑ d ∈ Finset.Icc 1 D, g0 β d * ((N / d : ℕ) : ℝ)) -
        (((N : ℝ) + 1 / 2) * ∑ d ∈ Finset.Icc 1 D, g0 β d / (d : ℝ)) =
        ∑ d ∈ Finset.Icc 1 D, g0 β d * (((N / d : ℕ) : ℝ) - ((N : ℝ) + 1 / 2) / (d : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [← hsub]; ring
  have hfl_diff : ∀ d : ℕ, 1 ≤ d → |((N / d : ℕ) : ℝ) - X / (d : ℝ)| ≤ 1 := fun d hd => by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have hfl : N / d = Nat.floor (X / (d : ℝ)) := by
      refine le_antisymm ?_ ?_
      · rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hd0]
        have : ((N / d * d : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_mul_le_self N d
        push_cast at this; dsimp only [X]; linarith
      · rw [Nat.le_div_iff_mul_le hd]
        by_contra hlt; push Not at hlt
        have hge : ((N + 1 : ℕ) : ℝ) ≤ ((Nat.floor (X / (d : ℝ)) * d : ℕ) : ℝ) := by exact_mod_cast hlt
        have hle : (Nat.floor (X / (d : ℝ)) : ℝ) * (d : ℝ) ≤ X :=
          (le_div_iff₀ hd0).mp (Nat.floor_le (by positivity))
        push_cast at hge; dsimp only [X] at hle; linarith
    rw [hfl, abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le (by positivity)))]
    linarith [Nat.lt_floor_add_one (X / (d : ℝ))]
  have h1 : |(∑ n ∈ Finset.Icc 1 N, f0 β n) - S_main| ≤ (1 + 1 / β) * (D : ℝ) ^ β := by
    rw [hdiff1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ d ∈ Finset.Icc 1 D, (d : ℝ) ^ (β - 1) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          rw [abs_mul]
          exact (mul_le_mul (hg0_abs_le d hd1) (hfl_diff d hd1) (abs_nonneg _) (by positivity)).trans_eq
            (mul_one _)
      _ ≤ (1 + 1 / β) * (D : ℝ) ^ β := sum_Icc_rpow_sub_one_le hβ0 (by linarith only [hβ1]) hD1
  have hDβ : (D : ℝ) ^ β ≤ 2 * X ^ (1 / 5 - δ / 2) := by
    calc (D : ℝ) ^ β ≤ (2 * Real.sqrt X) ^ β := Real.rpow_le_rpow (Nat.cast_nonneg _) hD_le hβ0.le
      _ = (2 : ℝ) ^ β * X ^ (β / 2) := by
          rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg X), Real.sqrt_eq_rpow,
            ← Real.rpow_mul hX_pos.le]; congr 2; ring
      _ ≤ 2 * X ^ (1 / 5 - δ / 2) := mul_le_mul
          ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hβ1] : β ≤ 1)).trans (by norm_num))
          (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ X by dsimp only [X]; linarith only [hX_ge]) (by linarith only [hβ, hδ0] : β / 2 ≤ 1 / 5 - δ / 2))
          (by positivity) (by norm_num)
  have h2 : |(invZeta (2 - (β : ℂ))).re * (X - x)| ≤ 3 * X ^ (1 / 5 - δ / 2) := by
    have hXx : |X - x| ≤ 1 := by
      rw [abs_le]; dsimp only [X]; rw [hN_eq]
      exact ⟨by linarith [Nat.lt_floor_add_one x], by linarith [Nat.floor_le hx0.le]⟩
    rw [abs_mul]
    calc _ ≤ 3 * 1 := mul_le_mul hiz_re_le hXx (abs_nonneg _) (by norm_num)
      _ ≤ 3 * X ^ (1 / 5 - δ / 2) :=
          mul_le_mul_of_nonneg_left (Real.one_le_rpow (show 1 ≤ X by dsimp only [X]; linarith only [hX_ge]) (by linarith only [hδ1])) (by norm_num)
  have h1' : |(∑ n ∈ Finset.Icc 1 N, f0 β n) - S_main| ≤
      (2 * (1 + 1 / β)) * X ^ (1 / 5 - δ / 2) := by
    calc |(∑ n ∈ Finset.Icc 1 N, f0 β n) - S_main|
        ≤ (1 + 1 / β) * (D : ℝ) ^ β := h1
      _ ≤ (1 + 1 / β) * (2 * X ^ (1 / 5 - δ / 2)) :=
          mul_le_mul_of_nonneg_left hDβ (by positivity)
      _ = (2 * (1 + 1 / β)) * X ^ (1 / 5 - δ / 2) := by ring
  linarith only [h1', h2]

lemma f0_count_bound (hRH : RiemannHypothesis) {δ β : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hβ : β = 2 / 5 - 2 * δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f0 β n) - (invZeta (2 - (β : ℂ))).re * x| ≤
        C * x ^ (1 / 5 - δ / 2) := by
  let η : ℝ := δ / 16
  let σ₁ : ℝ := β - 1 / 2 + η
  have hβ0 : 0 < β := by linarith
  have hβ1 : β < 1 / 2 := by linarith
  have hη0 : 0 < η := by dsimp only [η]; linarith
  have hη1 : η ≤ 1 / 4 := by dsimp only [η]; linarith
  have hσlo : -1 / 4 < σ₁ := by dsimp only [σ₁, η]; linarith
  have hσhi : σ₁ < 0 := by dsimp only [σ₁, η]; linarith
  obtain ⟨C_iz, hC_iz, hbd_iz⟩ := invZeta_bound hRH hβ0 hβ1 hη0 hη1
  obtain ⟨C_z, hC_z, hbd_z⟩ := zeta_neg_strip_le hσlo hσhi
  obtain ⟨C_em, hC_em, hbd_em⟩ := euler_maclaurin_zeta_approx hσlo hσhi
  have hs_g2 : LSeriesSummable (fun k => (g0 β k : ℂ)) (2 : ℂ) :=
    LSeriesSummable_g0 (by simp; linarith)
  have hs_g1 : LSeriesSummable (fun k => ((g0 β k / (k : ℝ) : ℝ) : ℂ)) (1 : ℂ) :=
    LSeriesSummable_g0_div (by simp; linarith)
  let M_g2 : ℝ := ∑' n : ℕ, ‖LSeries.term (fun k => (g0 β k : ℂ)) (2 : ℂ) n‖
  let M_g1 : ℝ := ∑' n : ℕ, ‖LSeries.term (fun k => ((g0 β k / (k : ℝ) : ℝ) : ℂ)) (1 : ℂ) n‖
  have hM_g2_nn : 0 ≤ M_g2 := tsum_nonneg fun _ => norm_nonneg _
  have hM_g1_nn : 0 ≤ M_g1 := tsum_nonneg fun _ => norm_nonneg _
  let C_geom : ℝ := (1 - (2 : ℝ) ^ (-η))⁻¹
  have hC_geom_pos : 0 < C_geom := inv_pos.mpr (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))
  have hiz_re_le : |(invZeta (2 - (β : ℂ))).re| ≤ 3 := by
    have hre : 1 < (2 - (β : ℂ)).re := by simp; linarith
    have hne1 : 2 - (β : ℂ) ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    rw [invZeta_eq_inv hne1]
    have hmul := LSeries_one_mul_Lseries_moebius hre
    rw [LSeries_one_eq_riemannZeta hre] at hmul
    rw [← eq_inv_of_mul_eq_one_right hmul]
    have hs_m : LSeriesSummable (fun n => (ArithmeticFunction.moebius n : ℂ)) (2 - (β : ℂ)) :=
      LSeriesSummable_of_le_const_mul_rpow (x := 1) hre ⟨1, fun _ _ => by
        rw [one_mul, sub_self, Real.rpow_zero, Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one⟩
    have hshift := hs_m.tsum_eq_zero_add
    rw [LSeries.term_zero, zero_add] at hshift
    have hsr : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [LSeries, hshift]
    refine ((norm_tsum_le_tsum_norm ((summable_nat_add_iff 1).mpr hs_m).norm).trans
      (((summable_nat_add_iff 1).mpr hs_m).norm.tsum_le_tsum (fun n => ?_) hsr)).trans
      tsum_succ_rpow_neg_three_halves_le
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), norm_div, Complex.norm_intCast,
      Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
    have hmo : |(ArithmeticFunction.moebius (n + 1) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hre_ge : 3 / 2 ≤ (2 - (β : ℂ)).re := by simp; linarith
    calc |(ArithmeticFunction.moebius (n + 1) : ℝ)| / ((n + 1 : ℕ) : ℝ) ^ (2 - (β : ℂ)).re
        ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
          div_le_div₀ zero_le_one hmo (by positivity)
            (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos n) hre_ge)
      _ = ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [one_div, Real.rpow_neg (by positivity)]
  have hg0_abs_le : ∀ n : ℕ, 1 ≤ n → |g0 β n| ≤ (n : ℝ) ^ (β - 1) := fun n hn => by
    unfold g0; rw [ite_eq_right (by omega), abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)]
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one)
  let C_hyp : ℝ := 2 * (1 + 1 / β) + 3
  let C_per : ℝ := 10 * M_g2 + 2 * M_g1 + 144
  let C_hor : ℝ := 20 * C_iz
  let C_rem : ℝ := 8 * C_iz * (C_em + 3) * (20 + 2 / η)
  let C_zet : ℝ := 40 * C_iz * C_z + 32 * C_iz * C_z / (1 - β)
  let C_tail : ℝ := 8 * C_iz / η + 32 * C_iz / (1 - η) + 96 * C_iz * C_geom * 4
  let C_main : ℝ := 2 * (C_hyp + C_per + C_hor + C_rem + C_zet + C_tail)
  let C : ℝ := max 64 C_main
  refine ⟨C, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  set N := ⌊x⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  by_cases hx16 : x < 16
  · have hsum_le : |∑ n ∈ Finset.Icc 1 N, f0 β n| ≤ 16 := by
      have hf0_bd : ∀ n : ℕ, 0 ≤ f0 β n ∧ f0 β n ≤ 1 := fun n => by
        unfold f0; split_ifs
        · norm_num
        · refine ⟨Finset.prod_nonneg fun p hp => ?_, ?_⟩
          · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
            linarith [Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith : β - 1 ≤ 0)]
          · have hle1 : ∀ s : Finset ℕ, (∀ p ∈ s, 1 ≤ p) → ∏ p ∈ s, (1 - (p : ℝ) ^ (β - 1)) ≤ 1 :=
              fun s hs => by
                induction s using Finset.induction_on with
                | empty => simp
                | @insert a s ha ih =>
                  rw [Finset.prod_insert ha]
                  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast hs a (Finset.mem_insert_self a s)
                  have hpa0 : 0 ≤ 1 - (a : ℝ) ^ (β - 1) := by
                    linarith [Real.rpow_le_one_of_one_le_of_nonpos ha1 (by linarith : β - 1 ≤ 0)]
                  have hpa1 : 1 - (a : ℝ) ^ (β - 1) ≤ 1 := by
                    linarith [Real.rpow_nonneg (Nat.cast_nonneg a) (β - 1)]
                  have hsnn : 0 ≤ ∏ p ∈ s, (1 - (p : ℝ) ^ (β - 1)) :=
                    Finset.prod_nonneg fun p hp => by
                      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hs p (Finset.mem_insert_of_mem hp)
                      linarith [Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith : β - 1 ≤ 0)]
                  have hs1 := ih fun p hp => hs p (Finset.mem_insert_of_mem hp)
                  nlinarith only [hpa0, hpa1, hsnn, hs1]
            exact hle1 n.primeFactors fun p hp => (Nat.prime_of_mem_primeFactors hp).one_le
      rw [abs_of_nonneg (Finset.sum_nonneg fun n _ => (hf0_bd n).1)]
      calc _ ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_le_sum fun n _ => (hf0_bd n).2
        _ = (N : ℝ) := by simp
        _ ≤ x := Nat.floor_le hx0.le
        _ ≤ 16 := hx16.le
    calc |(∑ n ∈ Finset.Icc 1 N, f0 β n) - (invZeta (2 - (β : ℂ))).re * x|
        ≤ |∑ n ∈ Finset.Icc 1 N, f0 β n| + |(invZeta (2 - (β : ℂ))).re| * x := by
          have hab := abs_sub (∑ n ∈ Finset.Icc 1 N, f0 β n) ((invZeta (2 - (β : ℂ))).re * x)
          rwa [abs_mul, abs_of_pos hx0] at hab
      _ ≤ 16 + 3 * 16 := by nlinarith
      _ = 64 := by norm_num
      _ ≤ C * 1 := by exact (le_max_left 64 C_main).trans_eq (mul_one C).symm
      _ ≤ C * x ^ (1 / 5 - δ / 2) :=
          mul_le_mul_of_nonneg_left (Real.one_le_rpow hx (by linarith)) (by positivity)
  · push Not at hx16
    have hN16 : 16 ≤ N := Nat.le_floor (by exact_mod_cast hx16)
    let X : ℝ := (N : ℝ) + 1 / 2
    have hX_ge : 16 ≤ X := by dsimp only [X]; linarith [show (16 : ℝ) ≤ N by exact_mod_cast hN16]
    have hX_le : X ≤ 2 * x := by dsimp only [X]; linarith [Nat.floor_le hx0.le]
    have hX_pos : 0 < X := by linarith
    have hsq_ge : 4 ≤ Real.sqrt X := by
      rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]; exact Real.sqrt_le_sqrt hX_ge
    let D : ℕ := Nat.floor (Real.sqrt X)
    have hD1 : 1 ≤ D := Nat.floor_pos.mpr (by linarith)
    have hD_le : (D : ℝ) ≤ 2 * Real.sqrt X := by
      dsimp only [D]; linarith [Nat.floor_le (Real.sqrt_nonneg X)]
    let y : ℝ := (D : ℝ) + 1 / 2
    have hy_lo : Real.sqrt X / 2 ≤ y := by
      dsimp only [y, D]; linarith [Nat.lt_floor_add_one (Real.sqrt X)]
    have hy_hi : y ≤ 2 * Real.sqrt X := by
      dsimp only [y, D]; linarith [Nat.floor_le (Real.sqrt_nonneg X)]
    have hy_pos : 0 < y := by linarith
    have hy_ge1 : 1 ≤ y := by linarith
    let u : ℝ := X / y
    let M₀ : ℕ := Nat.floor u
    have hu_lo : Real.sqrt X / 2 ≤ u := by
      dsimp only [u]; rw [le_div_iff₀ hy_pos]
      nlinarith [Real.mul_self_sqrt hX_pos.le]
    have hM₀_ge1 : 1 ≤ M₀ := Nat.floor_pos.mpr (by linarith)
    have hM₀_pos : (0 : ℝ) < M₀ := by exact_mod_cast hM₀_ge1
    have hM₀_lo : Real.sqrt X / 4 ≤ (M₀ : ℝ) := by
      dsimp only [M₀]; linarith [Nat.lt_floor_add_one u]
    have hM₀_hi : (M₀ : ℝ) ≤ 2 * Real.sqrt X := by
      calc (M₀ : ℝ) ≤ u := Nat.floor_le (by positivity)
        _ ≤ X / (Real.sqrt X / 2) := div_le_div_of_nonneg_left hX_pos.le (by positivity) hy_lo
        _ = 2 * Real.sqrt X := by
            have hsq0 : Real.sqrt X ≠ 0 := by linarith
            field_simp [hsq0]; rw [sq]; exact (Real.mul_self_sqrt hX_pos.le).symm
    have hX_div_M0_ge : y ≤ X / (M₀ : ℝ) := by
      rw [le_div_iff₀ hM₀_pos]
      have hfl := Nat.floor_le (by positivity : 0 ≤ u)
      dsimp only [M₀, u] at hfl ⊢
      rw [le_div_iff₀ hy_pos] at hfl
      linarith
    have hu_sub_M0 : 0 ≤ u - (M₀ : ℝ) ∧ u - (M₀ : ℝ) ≤ 1 :=
      ⟨sub_nonneg.mpr (Nat.floor_le (by positivity)), by dsimp only [M₀]; linarith [Nat.lt_floor_add_one u]⟩
    have hX_pow_bound : X ^ (1 / 5 - δ / 2) ≤ 2 * x ^ (1 / 5 - δ / 2) := by
      calc X ^ (1 / 5 - δ / 2) ≤ (2 * x) ^ (1 / 5 - δ / 2) :=
            Real.rpow_le_rpow hX_pos.le hX_le (by linarith)
        _ = (2 : ℝ) ^ (1 / 5 - δ / 2) * x ^ (1 / 5 - δ / 2) := Real.mul_rpow (by norm_num) hx0.le
        _ ≤ 2 * x ^ (1 / 5 - δ / 2) := mul_le_mul_of_nonneg_right
            ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 1 / 5 - δ / 2 ≤ 1)).trans (by norm_num))
            (by positivity)
    have hy_sigma_le : y ^ σ₁ ≤ 2 * X ^ (σ₁ / 2) := by
      have h1 : y ^ σ₁ ≤ (Real.sqrt X / 2) ^ σ₁ :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hy_lo hσhi.le
      rw [Real.div_rpow (Real.sqrt_nonneg X) (by norm_num), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le,
        show (1 / 2 : ℝ) * σ₁ = σ₁ / 2 by ring] at h1
      have h2 : (2 : ℝ) ^ (-σ₁) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : -σ₁ ≤ 1)).trans (by norm_num)
      exact h1.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h2 (by positivity))
    -- Hyperbola step
    let S_main : ℝ :=
      (∑ m ∈ Finset.Icc 1 M₀, ∑ d ∈ Finset.Icc 1 (N / m), g0 β d) -
      (M₀ : ℝ) * (∑ d ∈ Finset.Icc 1 D, g0 β d) +
      X * (∑ d ∈ Finset.Icc 1 D, g0 β d / (d : ℝ))
    have hhyp_err : |(∑ n ∈ Finset.Icc 1 N, f0 β n) - S_main| +
        |(invZeta (2 - (β : ℂ))).re * (X - x)| ≤ C_hyp * X ^ (1 / 5 - δ / 2) :=
      f0_hyp_err hδ0 hδ1 hβ hx0 hN1 rfl hX_ge hX_pos hD1 rfl hD_le rfl hiz_re_le hg0_abs_le
    -- Perron step
    let T : ℝ := X ^ 4
    have hT_ge1 : 1 ≤ T := one_le_pow₀ (by linarith)
    have hT_pos : 0 < T := by linarith
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hpilog2 : 1 ≤ Real.pi * Real.log 2 := by
      have h3 := Real.pi_gt_three; nlinarith only [hlog2, h3]
    let H : ℂ → ℂ := f0H X y M₀
    let f : ℂ → ℂ := f0f β X y M₀
    let I_vert2 : ℂ := (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T, f ((2 : ℂ) + (t : ℂ) * I)
    have hI2_eq := f0_I2_eq hRH hβ0 hβ1 hX_pos hy_pos (T := T) (M₀ := M₀)
    have hper_err : ‖I_vert2 - (S_main : ℂ)‖ ≤ C_per * X ^ (1 / 5 - δ / 2) := by
      dsimp only [I_vert2, f]; rw [hI2_eq]
      exact f0_per_err hδ0 hδ1 hβ hs_g2 hs_g1 hg0_abs_le hN16 hM₀_hi hpilog2
    have hshift := rect_shift_H hRH (x := X) hβ0 hβ1 hη0 hσhi (by linarith only [hX_ge]) hy_ge1 hT_ge1 M₀
    dsimp only at hshift
    have hhor_bd : ∀ sgn : ℝ, |sgn| = 1 →
        ‖(1 / (2 * (Real.pi : ℂ) * I)) *
          ∫ σ in σ₁..2, f ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
          10 * C_iz * X ^ (1 / 5 - δ / 2) :=
      fun sgn hsgn => f0_hor_bd hδ0 hδ1 hβ hC_iz hbd_iz hX_ge hX_pos hy_hi hy_pos hy_ge1 hM₀_hi sgn hsgn
    let U₀ : ℝ := Real.pi * (M₀ : ℝ)
    have hU₀_ge : Real.sqrt X / 2 ≤ U₀ := by have hpi := Real.pi_gt_three; dsimp only [U₀]; nlinarith only [hpi, hM₀_lo, hsq_ge]
    have hU₀_ge1 : 1 ≤ U₀ := by linarith only [hU₀_ge, hsq_ge]
    have hU₀_hi : U₀ ≤ 8 * Real.sqrt X := by have hpi := Real.pi_le_four; dsimp only [U₀]; nlinarith only [hpi, hM₀_hi, hsq_ge]
    have hU₀_le_T : U₀ ≤ T := by
      have hsqX : Real.sqrt X ≤ X := by nlinarith only [Real.sq_sqrt hX_pos.le, hsq_ge]
      have hX2 : X ≤ X ^ 2 := by nlinarith only [hX_ge]
      have hX4 : X ^ 2 ≤ X ^ 4 := by nlinarith only [hX_ge, hX2]
      dsimp only [T]; nlinarith only [hU₀_hi, hsqX, hX2, hX4, hX_ge]
    have hcf_vert : Continuous fun t : ℝ => f ((σ₁ : ℂ) + (t : ℂ) * I) :=
      f0_vert_cont hRH hX_pos hy_pos hσhi (by dsimp only [σ₁, η]; linarith only [hδ0])
    have hmid_bd : ∀ t : ℝ, |t| ≤ U₀ →
        ‖f ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤
          C_iz * (1 + |t|) ^ η / ‖(σ₁ : ℂ) + (t : ℂ) * I‖ *
            ((C_em + 3) * 2 * X ^ (σ₁ / 2) + C_z * X ^ σ₁ * (1 + |t|) ^ (1 / 2 - σ₁)) :=
      fun t ht => f0_mid_bd hδ0 hδ1 hβ hC_iz hC_z hC_em hbd_iz hbd_z hbd_em
        hX_ge hX_pos hy_lo hy_hi hy_pos hM₀_ge1 hM₀_lo hM₀_hi hX_div_M0_ge hu_sub_M0 hy_sigma_le t ht
    have hmid_int := f0_mid_int hδ0 hδ1 hβ hC_iz hC_z hC_em hX_ge hX_pos hM₀_ge1 hM₀_lo hM₀_hi hcf_vert hmid_bd
    have htail_one : ∀ sgn : ℝ, |sgn| = 1 →
        ‖∫ t in U₀..T, f ((σ₁ : ℂ) + ((sgn * t : ℝ) : ℂ) * I)‖ ≤
          (C_tail / 2) * X ^ (1 / 5 - δ / 2) :=
      fun sgn hsgn => f0_tail_one hδ0 hδ1 hβ hC_iz hbd_iz hX_ge hX_pos hy_lo hy_pos hM₀_ge1 hM₀_lo hM₀_hi
        hu_sub_M0 hy_sigma_le hcf_vert sgn hsgn
    have hlo_int := f0_lo_int_bd hcf_vert hmid_int htail_one
    have hI2_re : |S_main - (invZeta (2 - (β : ℂ))).re * X| ≤
        (C_per + C_hor + C_rem + C_zet + C_tail) * X ^ (1 / 5 - δ / 2) := by
      have h1 := hhor_bd (-1) (by norm_num)
      have h2 := hhor_bd 1 (by norm_num)
      simp_rw [neg_one_mul] at h1
      simp_rw [one_mul] at h2
      have hshift' : I_vert2 - invZeta (2 - (β : ℂ)) * (X : ℂ) =
          (1 / (2 * (Real.pi : ℂ))) * (∫ t in (-T)..T, f ((σ₁ : ℂ) + (t : ℂ) * I)) -
          (1 / (2 * (Real.pi : ℂ) * I)) * (∫ σ in σ₁..2, f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) +
          (1 / (2 * (Real.pi : ℂ) * I)) * (∫ σ in σ₁..2, f ((σ : ℂ) + ((T : ℝ) : ℂ) * I)) := by
        dsimp only [I_vert2, f, H, f0f, f0H] at hshift ⊢
        rw [hshift]
        have hI2 : (∫ σ in σ₁..2,
              invZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I + 1 - (β : ℂ)) *
                ((∑ m ∈ Finset.Icc 1 M₀,
                    if (σ : ℂ) + ((-T : ℝ) : ℂ) * I = 0 then (Real.log (X / ((m : ℝ) * y)) : ℂ)
                    else (((X / (m : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) -
                      (y : ℂ) ^ ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) / ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) +
                  (X : ℂ) * (y : ℂ) ^ ((σ : ℂ) + ((-T : ℝ) : ℂ) * I - 1) / ((σ : ℂ) + ((-T : ℝ) : ℂ) * I - 1))) =
            ∫ σ in (β - 1 / 2 + η)..2,
              invZeta ((σ : ℂ) - (T : ℂ) * I + 1 - (β : ℂ)) *
                ((∑ m ∈ Finset.Icc 1 M₀,
                    if (σ : ℂ) - (T : ℂ) * I = 0 then (Real.log (X / ((m : ℝ) * y)) : ℂ)
                    else (((X / (m : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) - (T : ℂ) * I) -
                      (y : ℂ) ^ ((σ : ℂ) - (T : ℂ) * I)) / ((σ : ℂ) - (T : ℂ) * I)) +
                  (X : ℂ) * (y : ℂ) ^ ((σ : ℂ) - (T : ℂ) * I - 1) / ((σ : ℂ) - (T : ℂ) * I - 1)) := by
          dsimp only [σ₁]
          refine intervalIntegral.integral_congr fun σ _ => ?_
          rw [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
        rw [hI2]
      exact f0_I2_re_bd hshift' (by ring)
        (by dsimp only [C_hor]; linarith only [h1])
        (by dsimp only [C_hor]; linarith only [h2])
        hlo_int hper_err
    calc |(∑ n ∈ Finset.Icc 1 N, f0 β n) - (invZeta (2 - (β : ℂ))).re * x|
        = |((∑ n ∈ Finset.Icc 1 N, f0 β n) - S_main) +
            (S_main - (invZeta (2 - (β : ℂ))).re * X) +
            (invZeta (2 - (β : ℂ))).re * (X - x)| := by ring_nf
      _ ≤ |(∑ n ∈ Finset.Icc 1 N, f0 β n) - S_main| +
            |S_main - (invZeta (2 - (β : ℂ))).re * X| +
            |(invZeta (2 - (β : ℂ))).re * (X - x)| := by
          linarith only [abs_add_le (((∑ n ∈ Finset.Icc 1 N, f0 β n) - S_main) +
              (S_main - (invZeta (2 - (β : ℂ))).re * X)) ((invZeta (2 - (β : ℂ))).re * (X - x)),
            abs_add_le ((∑ n ∈ Finset.Icc 1 N, f0 β n) - S_main)
              (S_main - (invZeta (2 - (β : ℂ))).re * X)]
      _ ≤ (C_hyp + C_per + C_hor + C_rem + C_zet + C_tail) * X ^ (1 / 5 - δ / 2) := by
          linarith only [hhyp_err, hI2_re]
      _ ≤ C_main * x ^ (1 / 5 - δ / 2) := by
          dsimp only [C_main]
          have hCnn : 0 ≤ C_hyp + C_per + C_hor + C_rem + C_zet + C_tail := by
            have h1β : 0 < 1 - β := by linarith only [hβ1]
            have h1η : 0 < 1 - η := by linarith only [hη1]
            dsimp only [C_hyp, C_per, C_hor, C_rem, C_zet, C_tail]; positivity
          nlinarith only [hX_pow_bound, hCnn]
      _ ≤ C * x ^ (1 / 5 - δ / 2) :=
          mul_le_mul_of_nonneg_right (le_max_right 64 C_main) (by positivity)


end Bh02Proof
