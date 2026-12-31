import Conjectures.EdgePublic.GeoDesignCodeProduct.Helpers

namespace GeoDCP

open MeasureTheory Complex Filter Topology Set
open scoped FourierTransform RealInnerProductSpace ContDiff SchwartzMap

private lemma iteratedDeriv_one_mul_eq {f g : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (t : ℝ) :
    iteratedDeriv 1 (fun x => f x * g x) t = f t * iteratedDeriv 1 g t + iteratedDeriv 1 f t * g t := by
  have he := iteratedDeriv_mul (f := f) (g := g) (n := 1) (x := t) (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))
  rw [show (fun x => f x * g x) = f * g from rfl, he, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, Nat.sub_self, iteratedDeriv_zero]

private lemma iteratedDeriv_two_mul_eq {f g : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (t : ℝ) :
    iteratedDeriv 2 (fun x => f x * g x) t =
      f t * iteratedDeriv 2 g t + 2 * iteratedDeriv 1 f t * iteratedDeriv 1 g t + iteratedDeriv 2 f t * g t := by
  have he := iteratedDeriv_mul (f := f) (g := g) (n := 2) (x := t) (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))
  rw [show (fun x => f x * g x) = f * g from rfl, he, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, Nat.sub_self, iteratedDeriv_zero,
    show Nat.choose 2 1 = 2 by decide, show 2 - 1 = 1 by decide, Nat.cast_ofNat]

private lemma iteratedDeriv_two_lin2_mul {q : ℝ → ℝ} (hq : ContDiff ℝ (⊤ : ℕ∞) q) (t : ℝ) :
    iteratedDeriv 2 (fun x => 2 * x * q x) t = 2 * t * iteratedDeriv 2 q t + 4 * iteratedDeriv 1 q t := by
  have he := iteratedDeriv_two_mul_eq (contDiff_const.mul contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => 2 * x)) hq t
  have hd1 : iteratedDeriv 1 (fun x : ℝ => 2 * x) t = 2 := by
    rw [iteratedDeriv_one]; exact (((hasDerivAt_id t).const_mul 2).congr_deriv (by ring)).deriv
  have hd2 : iteratedDeriv 2 (fun x : ℝ => 2 * x) t = 0 := by
    rw [iteratedDeriv_succ', show deriv (fun x : ℝ => 2 * x) = fun _ => 2 from
      funext fun x => (((hasDerivAt_id x).const_mul 2).congr_deriv (by ring)).deriv]
    simp
  rw [he, hd1, hd2]; ring

/-- Abstract rapid-decay wrapper hiding the large exponent `5903` from downstream tactics. -/
private lemma fourier_bumpPsi_tail_gen (ε : ℝ) (hε : 0 < ε) (p : ℕ) (hp : 4 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
    (∀ k t : ℝ, 0 < k → 0 < t →
      |((𝓕 (bumpPsi ε hε)) ((t / (2 * Real.pi * k) : ℝ) : ℂ)).re| ≤ C * (k / t) ^ 3) ∧
    (∀ k t : ℝ, 0 < k → 0 < t →
      |((𝓕 (bumpPsi ε hε)) ((t / (2 * Real.pi * k) : ℝ) : ℂ)).re| ≤ C * (k / t) ^ 4) ∧
    (∀ k t : ℝ, 1 ≤ k → k ^ ((101 : ℝ) / 100) ≤ t →
      |((𝓕 (bumpPsi ε hε)) ((t / (2 * Real.pi * k) : ℝ) : ℂ)).re| ≤
        C * k ^ (-(((p - 3 : ℕ) : ℝ) / 100)) * (k / t) ^ 3) := by
  obtain ⟨Cp, hCp_pos, hCp⟩ := fourier_bumpPsi_decay ε hε p
  obtain ⟨C0, hC0_pos, hC0⟩ := fourier_bumpPsi_decay ε hε 0
  let C1 : ℝ := Cp * (2 * Real.pi) ^ p
  have hC1_pos : 0 < C1 := mul_pos hCp_pos (pow_pos (by linarith [Real.pi_pos]) p)
  have hraw : ∀ k t : ℝ, 0 < k → 0 < t →
      |((𝓕 (bumpPsi ε hε)) ((t / (2 * Real.pi * k) : ℝ) : ℂ)).re| ≤ C1 * (k / t) ^ p := by
    intro k t hk ht
    have hpos_arg : 0 < t / (2 * Real.pi * k) := div_pos ht (mul_pos (by linarith [Real.pi_pos]) hk)
    have h1 := hCp ((t / (2 * Real.pi * k) : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos_arg] at h1
    have hdiv : |((𝓕 (bumpPsi ε hε)) ((t / (2 * Real.pi * k) : ℝ) : ℂ)).re| ≤
        Cp / (t / (2 * Real.pi * k)) ^ p :=
      (le_div_iff₀ (pow_pos hpos_arg p)).2 (by rw [mul_comm]; exact h1)
    refine hdiv.trans_eq ?_
    dsimp [C1]
    rw [div_pow, div_pow, div_div_eq_mul_div, mul_pow, mul_div_assoc, mul_div_right_comm]; ring
  have h0b : ∀ k t : ℝ, |((𝓕 (bumpPsi ε hε)) ((t / (2 * Real.pi * k) : ℝ) : ℂ)).re| ≤ C0 := fun k t => by
    simpa using hC0 ((t / (2 * Real.pi * k) : ℝ) : ℂ)
  refine ⟨max C1 C0, lt_of_lt_of_le hC0_pos (le_max_right _ _), ?_, ?_, ?_⟩
  · intro k t hk ht
    by_cases hkt : k ≤ t
    · have hrat1 : k / t ≤ 1 := (div_le_one ht).2 hkt
      calc _ ≤ C1 * (k / t) ^ p := hraw k t hk ht
        _ ≤ C1 * (k / t) ^ 3 := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (div_nonneg hk.le ht.le) hrat1 (by omega)) hC1_pos.le
        _ ≤ max C1 C0 * (k / t) ^ 3 := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (div_nonneg hk.le ht.le) 3)
    · have h1le : 1 ≤ k / t := (one_le_div ht).2 (le_of_not_ge hkt)
      calc _ ≤ C0 := h0b k t
        _ ≤ C0 * (k / t) ^ 3 := le_mul_of_one_le_right hC0_pos.le (one_le_pow₀ h1le)
        _ ≤ max C1 C0 * (k / t) ^ 3 := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (div_nonneg hk.le ht.le) 3)
  · intro k t hk ht
    by_cases hkt : k ≤ t
    · have hrat1 : k / t ≤ 1 := (div_le_one ht).2 hkt
      calc _ ≤ C1 * (k / t) ^ p := hraw k t hk ht
        _ ≤ C1 * (k / t) ^ 4 := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (div_nonneg hk.le ht.le) hrat1 hp) hC1_pos.le
        _ ≤ max C1 C0 * (k / t) ^ 4 := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (div_nonneg hk.le ht.le) 4)
    · have h1le : 1 ≤ k / t := (one_le_div ht).2 (le_of_not_ge hkt)
      calc _ ≤ C0 := h0b k t
        _ ≤ C0 * (k / t) ^ 4 := le_mul_of_one_le_right hC0_pos.le (one_le_pow₀ h1le)
        _ ≤ max C1 C0 * (k / t) ^ 4 := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (div_nonneg hk.le ht.le) 4)
  · intro k t hk1 ht
    have hkpos : 0 < k := lt_of_lt_of_le zero_lt_one hk1
    have htpos : 0 < t := lt_of_lt_of_le (Real.rpow_pos_of_pos hkpos _) ht
    have hpeq : p = (p - 3) + 3 := (Nat.sub_add_cancel (by omega : 3 ≤ p)).symm
    have hrat : k / t ≤ k ^ (-(1 : ℝ) / 100) := by
      calc k / t ≤ k / k ^ ((101 : ℝ) / 100) := div_le_div_of_nonneg_left hkpos.le (Real.rpow_pos_of_pos hkpos _) ht
        _ = k ^ (1 : ℝ) / k ^ ((101 : ℝ) / 100) := by rw [Real.rpow_one]
        _ = k ^ ((1 : ℝ) - 101 / 100) := (Real.rpow_sub hkpos 1 (101 / 100)).symm
        _ = k ^ (-(1 : ℝ) / 100) := by congr 1; norm_num
    have hsubp : (k / t) ^ (p - 3) ≤ k ^ (-(((p - 3 : ℕ) : ℝ) / 100)) :=
      (pow_le_pow_left₀ (div_nonneg hkpos.le htpos.le) hrat (p - 3)).trans_eq <| by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]; congr 1; ring
    calc _ ≤ C1 * (k / t) ^ p := hraw k t hkpos htpos
      _ = C1 * ((k / t) ^ (p - 3) * (k / t) ^ 3) := by rw [← pow_add, ← hpeq]
      _ = C1 * (k / t) ^ (p - 3) * (k / t) ^ 3 := by ring
      _ ≤ max C1 C0 * k ^ (-(((p - 3 : ℕ) : ℝ) / 100)) * (k / t) ^ 3 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (le_max_left _ _) hsubp (pow_nonneg (div_nonneg hkpos.le htpos.le) _)
              (le_trans hC1_pos.le (le_max_left _ _)))
            (pow_nonneg (div_nonneg hkpos.le htpos.le) 3)

private lemma fourier_bumpPsi_tail_59 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    (∀ k t : ℝ, 0 < k → 0 < t →
      |((𝓕 (bumpPsi ε hε)) ((t / (2 * Real.pi * k) : ℝ) : ℂ)).re| ≤ C * (k / t) ^ 3) ∧
    (∀ k t : ℝ, 0 < k → 0 < t →
      |((𝓕 (bumpPsi ε hε)) ((t / (2 * Real.pi * k) : ℝ) : ℂ)).re| ≤ C * (k / t) ^ 4) ∧
    (∀ k t : ℝ, 1 ≤ k → k ^ ((101 : ℝ) / 100) ≤ t →
      |((𝓕 (bumpPsi ε hε)) ((t / (2 * Real.pi * k) : ℝ) : ℂ)).re| ≤ C * k ^ (-(59 : ℝ)) * (k / t) ^ 3) := by
  obtain ⟨C, hCp, h3, h4, ht⟩ := fourier_bumpPsi_tail_gen ε hε 5903 (by decide)
  exact ⟨C, hCp, h3, h4, fun k t hk1 hkt => by
    have := ht k t hk1 hkt
    rw [show -(((5903 - 3 : ℕ) : ℝ) / 100) = -(59 : ℝ) by norm_num] at this
    exact this⟩

/-- Master unified Hankel discretization bound!
    For fixed `ε > 0`, `h_k(t) = 𝓕 ψ_ε(t/(2πk)) * ∑_{l=0}^L c_l J₀((l/k^2) t)` approximates
    `4 π k^2 * ∑_{l=0}^L c_l circleAvgPsi ε (l/k) (θ k)` with:
    - inner error `O_ε(M^2 k^5 θ^2 + M^2 k^{2.32} + k^{-50}) * S_c` for `θ ∈ [0, k^{-85/100}]` (where `S_c = ∑|c_l|`),
    - outer error `O_ε(M^{50} k^{4.02 - 7.5}) * S_c` for `θ ∈ [k^{-85/100}, π]`. -/

private lemma hankel_inner_mid_err
    {C0 B50 S_c : ℝ} (hC0_pos : 0 < C0) (hB50_pos : 0 < B50) (hS_nn : 0 ≤ S_c)
    {k K M : ℕ} (hk100 : 100 ≤ k) (hM1 : 1 ≤ M) (hMk : M ≤ k)
    (hK_le : (K : ℝ) ≤ 2 * (k : ℝ) ^ ((101 : ℝ) / 100))
    {h : ℝ → ℝ} (hh_smooth : ContDiff ℝ (⊤ : ℕ∞) h)
    (hh_bd : ∀ t : ℝ, |h t| ≤ S_c * C0)
    (hh_deriv_le : ∀ j ≤ 50, ∀ t : ℝ, |iteratedDeriv j h t| ≤ S_c * (2 : ℝ) ^ j * B50 * (((M : ℝ) / (k : ℝ)) ^ j))
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) ((k : ℝ) ^ (-(85 : ℝ) / 100))) :
    |(∑ m ∈ Finset.range (K + 1), (2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2) * besselJ0 (((m : ℝ) + 1 / 2) * θ)) -
      2 * ∫ t in (0 : ℝ)..((K + 1 : ℕ) : ℝ), t * h t * besselJ0 (t * θ)| ≤
      50 * S_c * (B50 + C0) * ((M : ℝ) ^ 2) * (k : ℝ) ^ ((131 : ℝ) / 100) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk100r : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk100
  have hθ0 : 0 ≤ θ := hθ.1
  have hθ1 : θ ≤ 1 := hθ.2.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hk100r]) (by norm_num))
  let φ : ℝ → ℝ := fun t => 2 * t * h t * besselJ0 (t * θ)
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ :=
    ((contDiff_const.mul contDiff_id).mul hh_smooth).mul (besselJ0_contDiff.comp (contDiff_id.mul contDiff_const))
  have hφ_d2_le : ∀ t ∈ Set.Icc (0 : ℝ) ((K + 1 : ℕ) : ℝ),
      |iteratedDeriv 2 φ t| ≤ 100 * S_c * (B50 + C0) * ((M : ℝ) ^ 2) * (k : ℝ) ^ ((3 : ℝ) / 10) := by
    intro t ht
    let bjθ : ℝ → ℝ := fun y => besselJ0 (y * θ)
    have hbjθ_sm : ContDiff ℝ (⊤ : ℕ∞) bjθ := besselJ0_contDiff.comp (contDiff_id.mul contDiff_const)
    let q : ℝ → ℝ := fun x => h x * bjθ x
    have hq_smooth : ContDiff ℝ (⊤ : ℕ∞) q := hh_smooth.mul hbjθ_sm
    have hjbθ : ∀ s : ℕ, ∀ x : ℝ, |iteratedDeriv s bjθ x| ≤ θ ^ s := by
      intro s x
      have heq : bjθ = fun y => besselJ0 (θ * y) := by ext y; dsimp [bjθ]; rw [mul_comm]
      rw [heq, iteratedDeriv_comp_const_mul (n := s) (besselJ0_contDiff.of_le (by simp)) θ, abs_mul, abs_pow, abs_of_nonneg hθ0]
      exact (mul_le_mul_of_nonneg_left (besselJ0_iteratedDeriv_abs_le_one s _) (by positivity)).trans_eq (mul_one _)
    have hMk_le1 : (M : ℝ) / (k : ℝ) ≤ 1 := by rw [div_le_one hkpos]; exact_mod_cast hMk
    have hq1 : |iteratedDeriv 1 q t| ≤ S_c * (2 * B50 * ((M : ℝ) / (k : ℝ)) + C0 * θ) := by
      rw [show q = fun x => h x * bjθ x from rfl, iteratedDeriv_one_mul_eq hh_smooth hbjθ_sm t]
      have h1' : |h t * iteratedDeriv 1 bjθ t| ≤ S_c * C0 * θ := by
        have hj1 := hjbθ 1 t; rw [pow_one] at hj1
        rw [abs_mul]; exact mul_le_mul (hh_bd t) hj1 (abs_nonneg _) (by positivity)
      have h2' : |iteratedDeriv 1 h t * bjθ t| ≤ S_c * (2 * B50 * ((M : ℝ) / (k : ℝ))) := by
        rw [abs_mul]; dsimp [bjθ]
        have hh1 : |iteratedDeriv 1 h t| ≤ S_c * (2 * B50 * ((M : ℝ) / (k : ℝ))) := by
          have hd := hh_deriv_le 1 (by omega) t
          rw [pow_one, pow_one] at hd
          linarith only [hd]
        exact (mul_le_mul hh1 (besselJ0_abs_le_one _) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      linarith only [abs_add_le (h t * iteratedDeriv 1 bjθ t) (iteratedDeriv 1 h t * bjθ t), h1', h2']
    have hq2 : |iteratedDeriv 2 q t| ≤
        S_c * (4 * B50 * ((M : ℝ) / (k : ℝ)) ^ 2 + 4 * B50 * ((M : ℝ) / (k : ℝ)) * θ + C0 * θ ^ 2) := by
      rw [show q = fun x => h x * bjθ x from rfl, iteratedDeriv_two_mul_eq hh_smooth hbjθ_sm t]
      have ha : |h t * iteratedDeriv 2 bjθ t| ≤ S_c * C0 * θ ^ 2 := by
        rw [abs_mul]; exact mul_le_mul (hh_bd t) (hjbθ 2 t) (abs_nonneg _) (by positivity)
      have hb : |2 * iteratedDeriv 1 h t * iteratedDeriv 1 bjθ t| ≤
          S_c * (4 * B50 * ((M : ℝ) / (k : ℝ)) * θ) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hh1 : |iteratedDeriv 1 h t| ≤ S_c * (2 * B50 * ((M : ℝ) / (k : ℝ))) := by
          have hd := hh_deriv_le 1 (by omega) t
          rw [pow_one, pow_one] at hd
          linarith only [hd]
        have hj1 := hjbθ 1 t; rw [pow_one] at hj1
        have hstep := mul_le_mul (mul_le_mul_of_nonneg_left hh1 (by norm_num : (0 : ℝ) ≤ 2)) hj1 (abs_nonneg _) (by positivity)
        linarith only [hstep]
      have hc : |iteratedDeriv 2 h t * bjθ t| ≤ S_c * (4 * B50 * ((M : ℝ) / (k : ℝ)) ^ 2) := by
        rw [abs_mul]; dsimp [bjθ]
        have hh2 : |iteratedDeriv 2 h t| ≤ S_c * (4 * B50 * ((M : ℝ) / (k : ℝ)) ^ 2) := by
          have hd := hh_deriv_le 2 (by omega) t
          rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at hd
          linarith only [hd]
        exact (mul_le_mul hh2 (besselJ0_abs_le_one _) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      have h12 := abs_add_le
        (h t * iteratedDeriv 2 bjθ t + 2 * iteratedDeriv 1 h t * iteratedDeriv 1 bjθ t)
        (iteratedDeriv 2 h t * bjθ t)
      have h12' := abs_add_le
        (h t * iteratedDeriv 2 bjθ t)
        (2 * iteratedDeriv 1 h t * iteratedDeriv 1 bjθ t)
      linarith only [h12, h12', ha, hb, hc]
    rw [show φ = fun x => 2 * x * q x from funext fun x => by dsimp [φ, q, bjθ]; ring,
      iteratedDeriv_two_lin2_mul hq_smooth t]
    have ht_le : t ≤ 3 * (k : ℝ) ^ ((101 : ℝ) / 100) := by
      have hge1 : (1 : ℝ) ≤ (k : ℝ) ^ ((101 : ℝ) / 100) := Real.one_le_rpow (by linarith only [hk100r]) (by norm_num)
      have : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; rfl
      linarith only [ht.2, hK_le, hge1, this]
    have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hM2ge1 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith only [hM1r]
    have hk03 : (1 : ℝ) ≤ (k : ℝ) ^ ((3 : ℝ) / 10) := Real.one_le_rpow (by linarith only [hk100r]) (by norm_num)
    have ht1 : t * ((M : ℝ) / (k : ℝ)) ^ 2 ≤ 3 * (M : ℝ) ^ 2 := by
      calc t * ((M : ℝ) / (k : ℝ)) ^ 2
          ≤ (3 * (k : ℝ) ^ ((101 : ℝ) / 100)) * ((M : ℝ) ^ 2 / (k : ℝ) ^ 2) := by
            rw [div_pow]; exact mul_le_mul_of_nonneg_right ht_le (by positivity)
        _ = 3 * (M : ℝ) ^ 2 * (k : ℝ) ^ (-(99 : ℝ) / 100) := by
            rw [show 3 * (k : ℝ) ^ ((101 : ℝ) / 100) * ((M : ℝ) ^ 2 / (k : ℝ) ^ 2) =
              3 * (M : ℝ) ^ 2 * ((k : ℝ) ^ ((101 : ℝ) / 100) / (k : ℝ) ^ (2 : ℝ)) by rw [Real.rpow_two]; ring,
              ← Real.rpow_sub hkpos]; norm_num
        _ ≤ 3 * (M : ℝ) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hk100r]) (by norm_num)) (by positivity)
        _ = 3 * (M : ℝ) ^ 2 := mul_one _
    have ht2 : t * ((M : ℝ) / (k : ℝ)) * θ ≤ 3 * (M : ℝ) ^ 2 * (k : ℝ) ^ ((3 : ℝ) / 10) := by
      have hθbd : θ ≤ (k : ℝ) ^ (-(85 : ℝ) / 100) := hθ.2
      calc t * ((M : ℝ) / (k : ℝ)) * θ
          ≤ (3 * (k : ℝ) ^ ((101 : ℝ) / 100)) * ((M : ℝ) / (k : ℝ)) * (k : ℝ) ^ (-(85 : ℝ) / 100) :=
            mul_le_mul (mul_le_mul_of_nonneg_right ht_le (by positivity)) hθbd hθ0 (by positivity)
        _ = 3 * (M : ℝ) * (k : ℝ) ^ (-(84 : ℝ) / 100) := by
            have : (k : ℝ) ^ ((101 : ℝ) / 100) / (k : ℝ) * (k : ℝ) ^ (-(85 : ℝ) / 100) =
                (k : ℝ) ^ (-(84 : ℝ) / 100) := by
              rw [show (k : ℝ) ^ ((101 : ℝ) / 100) / (k : ℝ) = (k : ℝ) ^ ((101 : ℝ) / 100) / (k : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
                ← Real.rpow_sub hkpos, ← Real.rpow_add hkpos]; norm_num
            calc (3 * (k : ℝ) ^ ((101 : ℝ) / 100)) * ((M : ℝ) / (k : ℝ)) * (k : ℝ) ^ (-(85 : ℝ) / 100)
                = 3 * (M : ℝ) * ((k : ℝ) ^ ((101 : ℝ) / 100) / (k : ℝ) * (k : ℝ) ^ (-(85 : ℝ) / 100)) := by ring
              _ = 3 * (M : ℝ) * (k : ℝ) ^ (-(84 : ℝ) / 100) := by rw [this]
        _ ≤ 3 * (M : ℝ) ^ 2 * (k : ℝ) ^ ((3 : ℝ) / 10) := by
            have hMm : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith only [hM1r]
            have hke : (k : ℝ) ^ (-(84 : ℝ) / 100) ≤ (k : ℝ) ^ ((3 : ℝ) / 10) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hk100r]) (by norm_num)
            exact mul_le_mul (by linarith only [hMm]) hke (Real.rpow_nonneg hkpos.le _) (by positivity)
    have ht3 : t * θ ^ 2 ≤ 3 * (M : ℝ) ^ 2 * (k : ℝ) ^ ((3 : ℝ) / 10) := by
      have hθbd : θ ≤ (k : ℝ) ^ (-(85 : ℝ) / 100) := hθ.2
      calc t * θ ^ 2 ≤ (3 * (k : ℝ) ^ ((101 : ℝ) / 100)) * ((k : ℝ) ^ (-(85 : ℝ) / 100)) ^ 2 :=
            mul_le_mul ht_le (pow_le_pow_left₀ hθ0 hθbd 2) (sq_nonneg _) (by positivity)
        _ = 3 * (k : ℝ) ^ (-(69 : ℝ) / 100) := by
            rw [← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hkpos.le, mul_assoc, ← Real.rpow_add hkpos]; norm_num
        _ ≤ 3 * (M : ℝ) ^ 2 * (k : ℝ) ^ ((3 : ℝ) / 10) := by
            have hk1 : (k : ℝ) ^ (-(69 : ℝ) / 100) ≤ (k : ℝ) ^ ((3 : ℝ) / 10) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hk100r]) (by norm_num)
            have hk2 : 3 * (k : ℝ) ^ (-(69 : ℝ) / 100) ≤ 3 * (k : ℝ) ^ ((3 : ℝ) / 10) := by linarith only [hk1]
            have hk3 : 3 * (k : ℝ) ^ ((3 : ℝ) / 10) ≤ 3 * (M : ℝ) ^ 2 * (k : ℝ) ^ ((3 : ℝ) / 10) := by
              nlinarith only [hM2ge1, Real.rpow_pos_of_pos hkpos ((3 : ℝ) / 10)]
            linarith only [hk2, hk3]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hq2t : t * |iteratedDeriv 2 q t| ≤
        S_c * (12 * B50 * (M : ℝ) ^ 2 + 12 * B50 * (M : ℝ) ^ 2 * (k : ℝ) ^ ((3 : ℝ) / 10) +
          3 * C0 * (M : ℝ) ^ 2 * (k : ℝ) ^ ((3 : ℝ) / 10)) := by
      have ha1 := mul_le_mul_of_nonneg_left hq2 ht.1
      have hre : t * (S_c * (4 * B50 * ((M : ℝ) / (k : ℝ)) ^ 2 + 4 * B50 * ((M : ℝ) / (k : ℝ)) * θ + C0 * θ ^ 2)) =
          (4 * S_c * B50) * (t * ((M : ℝ) / (k : ℝ)) ^ 2) +
          (4 * S_c * B50) * (t * ((M : ℝ) / (k : ℝ)) * θ) +
          (S_c * C0) * (t * θ ^ 2) := by ring
      rw [hre] at ha1
      have hs1 := mul_le_mul_of_nonneg_left ht1 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hS_nn) hB50_pos.le)
      have hs2 := mul_le_mul_of_nonneg_left ht2 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hS_nn) hB50_pos.le)
      have hs3 := mul_le_mul_of_nonneg_left ht3 (mul_nonneg hS_nn hC0_pos.le)
      linarith only [ha1, hs1, hs2, hs3]
    have hq1t : 4 * |iteratedDeriv 1 q t| ≤ S_c * (8 * B50 + 4 * C0) := by
      have hb1 : 2 * B50 * ((M : ℝ) / (k : ℝ)) + C0 * θ ≤ 2 * B50 + C0 := by
        nlinarith only [hB50_pos, hC0_pos, hMk_le1, hθ1]
      have hb2 := mul_le_mul_of_nonneg_left hb1 hS_nn
      linarith only [hq1, hb2]
    have h1x : 2 * t * |iteratedDeriv 2 q t| ≤
        S_c * (48 * B50 + 6 * C0) * (M : ℝ) ^ 2 * (k : ℝ) ^ ((3 : ℝ) / 10) := by
      have h24 : 24 * S_c * B50 * (M : ℝ) ^ 2 ≤ 24 * S_c * B50 * (M : ℝ) ^ 2 * (k : ℝ) ^ ((3 : ℝ) / 10) := by
        have hstep := mul_le_mul_of_nonneg_left hk03 (show 0 ≤ 24 * S_c * B50 * (M : ℝ) ^ 2 by positivity)
        linarith only [hstep]
      linarith only [hq2t, h24]
    have h2x : 4 * |iteratedDeriv 1 q t| ≤
        S_c * (8 * B50 + 4 * C0) * (M : ℝ) ^ 2 * (k : ℝ) ^ ((3 : ℝ) / 10) := by
      have hmk : (1 : ℝ) ≤ (M : ℝ) ^ 2 * (k : ℝ) ^ ((3 : ℝ) / 10) := by nlinarith only [hM2ge1, hk03]
      have hnn : 0 ≤ S_c * (8 * B50 + 4 * C0) := mul_nonneg hS_nn (by linarith only [hB50_pos, hC0_pos])
      have := mul_le_mul_of_nonneg_left hmk hnn
      linarith only [hq1t, this]
    have htot_c : 56 * B50 + 10 * C0 ≤ 100 * (B50 + C0) := by linarith only [hB50_pos, hC0_pos]
    have hfin := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htot_c hS_nn)
      (mul_nonneg (sq_nonneg (M : ℝ)) (Real.rpow_nonneg hkpos.le ((3 : ℝ) / 10)))
    linarith only [h1x, h2x, hfin]
  have hint_adj : 2 * ∫ t in (0 : ℝ)..((K + 1 : ℕ) : ℝ), t * h t * besselJ0 (t * θ) =
      ∑ m ∈ Finset.range (K + 1), ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), φ t := by
    rw [← intervalIntegral.integral_const_mul,
      show (fun t : ℝ => 2 * (t * h t * besselJ0 (t * θ))) = φ from funext fun t => by dsimp [φ]; ring]
    simpa using (intervalIntegral.sum_integral_adjacent_intervals (a := fun m : ℕ => (m : ℝ))
      (f := φ) (n := K + 1) fun m _ => hφ_smooth.continuous.intervalIntegrable _ _).symm
  rw [hint_adj, show (∑ m ∈ Finset.range (K + 1), (2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2) * besselJ0 (((m : ℝ) + 1 / 2) * θ)) =
      ∑ m ∈ Finset.range (K + 1), φ ((m : ℝ) + 1 / 2) from
    Finset.sum_congr rfl fun m _ => by dsimp [φ]; ring, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ m ∈ Finset.range (K + 1),
      |φ ((m : ℝ) + 1 / 2) - ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), φ t| ≤
      (100 * S_c * (B50 + C0) * ((M : ℝ) ^ 2) * (k : ℝ) ^ ((3 : ℝ) / 10)) / 8 := fun m hm => by
    rw [Nat.cast_add, Nat.cast_one]
    refine midpoint_error_le (hφ_smooth.of_le (by simp)) (by positivity) fun t ht => ?_
    have hm_le : m ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    exact hφ_d2_le t ⟨by linarith [ht.1, Nat.cast_nonneg (α := ℝ) m],
      ht.2.trans (by exact_mod_cast (by omega : m + 1 ≤ K + 1))⟩
  refine (Finset.sum_le_sum hterm).trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ 3 * (k : ℝ) ^ ((101 : ℝ) / 100) := by
    have hge1 : (1 : ℝ) ≤ (k : ℝ) ^ ((101 : ℝ) / 100) := Real.one_le_rpow (by linarith only [hk100r]) (by norm_num)
    push_cast; linarith only [hK_le, hge1]
  have hfac_nn : 0 ≤ (100 * S_c * (B50 + C0) * (M : ℝ) ^ 2 * (k : ℝ) ^ ((3 : ℝ) / 10)) / 8 := by positivity
  calc ((K + 1 : ℕ) : ℝ) * ((100 * S_c * (B50 + C0) * (M : ℝ) ^ 2 * (k : ℝ) ^ ((3 : ℝ) / 10)) / 8)
      ≤ (3 * (k : ℝ) ^ ((101 : ℝ) / 100)) *
          ((100 * S_c * (B50 + C0) * (M : ℝ) ^ 2 * (k : ℝ) ^ ((3 : ℝ) / 10)) / 8) :=
        mul_le_mul_of_nonneg_right hK1_le hfac_nn
    _ = (300 / 8) * S_c * (B50 + C0) * (M : ℝ) ^ 2 * ((k : ℝ) ^ ((101 : ℝ) / 100) * (k : ℝ) ^ ((3 : ℝ) / 10)) := by ring
    _ = (300 / 8) * S_c * (B50 + C0) * (M : ℝ) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) := by
        rw [← Real.rpow_add hkpos]; norm_num
    _ ≤ 50 * S_c * (B50 + C0) * (M : ℝ) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) := by
        have hnn : 0 ≤ S_c * (B50 + C0) * (M : ℝ) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) := by positivity
        linarith only [hnn]

private lemma hankel_inner_PJ_err {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    {C0 C_dec S_c : ℝ} (hC0_pos : 0 < C0) (hC_dec_pos : 0 < C_dec) (hS_nn : 0 ≤ S_c)
    {k K M : ℕ} (hk100 : 100 ≤ k) (hM1 : 1 ≤ M) (hkK : k ≤ K)
    {h g_b : ℝ → ℝ}
    (hh_le_gb : ∀ m : ℕ, |h ((m : ℝ) + 1 / 2)| ≤ S_c * |g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))|)
    (hg_bd : ∀ t : ℝ, |g_b (t / (2 * Real.pi * (k : ℝ)))| ≤ C0)
    (hg_dec3 : ∀ t : ℝ, 0 < t → |g_b (t / (2 * Real.pi * (k : ℝ)))| ≤ C_dec * ((k : ℝ) / t) ^ 3)
    (hg_dec4 : ∀ t : ℝ, 0 < t → |g_b (t / (2 * Real.pi * (k : ℝ)))| ≤ C_dec * ((k : ℝ) / t) ^ 4)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) ((k : ℝ) ^ (-(85 : ℝ) / 100))) :
    |(∑ m ∈ Finset.range (K + 1), (2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2) * P m (Real.cos θ)) -
      (∑ m ∈ Finset.range (K + 1), (2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2) * besselJ0 (((m : ℝ) + 1 / 2) * θ))| ≤
      S_c * (100 * (C0 + C_dec) * (k : ℝ) ^ 3 * θ ^ 2 + 50 * (C0 + C_dec) * ((M : ℝ) ^ 2) * (k : ℝ) ^ ((131 : ℝ) / 100)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk100r : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk100
  have hθ0 : 0 ≤ θ := hθ.1
  have hθ1 : θ ≤ 1 := hθ.2.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hk100r]) (by norm_num))
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm_bd : ∀ m : ℕ, |P m (Real.cos θ) - besselJ0 (((m : ℝ) + 1 / 2) * θ)| ≤
      (m : ℝ) * θ ^ 2 + θ / 2 := fun m => by
    have h1 := leg_bessel_diff h0 h1 hrec m hθ0 hθ1
    have h2 := besselJ0_abs_sub_le ((m : ℝ) * θ) (((m : ℝ) + 1 / 2) * θ)
    have hθ2 : |θ / 2| = θ / 2 := abs_of_nonneg (by linarith only [hθ0])
    rw [show (m : ℝ) * θ - ((m : ℝ) + 1 / 2) * θ = -(θ / 2) by ring, abs_neg, hθ2] at h2
    exact (abs_sub_le _ (besselJ0 ((m : ℝ) * θ)) _).trans (add_le_add h1 h2)
  have htel : ∑ m ∈ Finset.Ico (k + 1) (K + 1), (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 / (k : ℝ) := by
    have hpt : ∀ m ∈ Finset.Ico (k + 1) (K + 1), (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) := by
      intro m hm
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by have := (Finset.mem_Ico.1 hm).1; omega : 2 ≤ m)
      rw [div_sub_div _ _ (by linarith) (by linarith),
        div_le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) ^ 2) (by nlinarith : (0 : ℝ) < ((m : ℝ) - 1) * (m : ℝ))]; nlinarith
    refine (Finset.sum_le_sum hpt).trans ?_
    have ht : ∀ n : ℕ, k + 1 ≤ n →
        ∑ m ∈ Finset.Ico (k + 1) n, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) = 1 / (k : ℝ) - 1 / ((n : ℝ) - 1) := by
      intro n hn; induction n with
      | zero => omega
      | succ r ih =>
        by_cases heq : r = k
        · subst heq; simp [add_sub_cancel_right]
        · rw [Finset.sum_Ico_succ_top (by omega), ih (by omega)]; push_cast; ring
    rw [ht (K + 1) (by omega)]
    linarith [show (0 : ℝ) ≤ 1 / (((K + 1 : ℕ) : ℝ) - 1) by
      have : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith [show (1 : ℝ) ≤ (K : ℝ) by exact_mod_cast (by omega : 1 ≤ K)]
      positivity]
  have hsp_r : Finset.range (K + 1) = Finset.range (k + 1) ∪ Finset.Ico (k + 1) (K + 1) := by
    ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdj : Disjoint (Finset.range (k + 1)) (Finset.Ico (k + 1) (K + 1)) :=
    Finset.disjoint_left.2 fun m h1 h2 => by have := Finset.mem_range.1 h1; have := (Finset.mem_Ico.1 h2).1; omega
  have hsum_w : ∑ m ∈ Finset.range (K + 1), (2 * (m : ℝ) + 1) * ((m : ℝ) + 1) * |g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))| ≤
      50 * (C0 + C_dec) * (k : ℝ) ^ 3 := by
    have hlo : ∑ m ∈ Finset.range (k + 1), (2 * (m : ℝ) + 1) * ((m : ℝ) + 1) * |g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))| ≤
        12 * C0 * (k : ℝ) ^ 3 := by
      calc _ ≤ ∑ m ∈ Finset.range (k + 1), (6 * (k : ℝ) ^ 2) * C0 := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
            have h1m : (2 * (m : ℝ) + 1) * ((m : ℝ) + 1) ≤ 6 * (k : ℝ) ^ 2 := by
              have h1' : (m : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith
              have h2' : 2 * (m : ℝ) + 1 ≤ 3 * (k : ℝ) := by linarith
              nlinarith
            exact mul_le_mul h1m (hg_bd _) (abs_nonneg _) (by positivity)
        _ = ((k + 1 : ℕ) : ℝ) * (6 * (k : ℝ) ^ 2 * C0) := by simp
        _ ≤ (2 * (k : ℝ)) * (6 * (k : ℝ) ^ 2 * C0) := by gcongr; push_cast; linarith
        _ = 12 * C0 * (k : ℝ) ^ 3 := by ring
    have hhi : ∑ m ∈ Finset.Ico (k + 1) (K + 1), (2 * (m : ℝ) + 1) * ((m : ℝ) + 1) * |g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))| ≤
        32 * C_dec * (k : ℝ) ^ 3 := by
      calc _ ≤ ∑ m ∈ Finset.Ico (k + 1) (K + 1), (32 * C_dec * (k : ℝ) ^ 4) * (1 / ((m : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hmg : k + 1 ≤ m := (Finset.mem_Ico.1 hm).1
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
            have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k ≤ m)
            have hgd := hg_dec4 ((m : ℝ) + 1 / 2) (by positivity)
            have hrat : (k : ℝ) / ((m : ℝ) + 1 / 2) ≤ (k : ℝ) / (m : ℝ) := by gcongr; linarith
            have h4 : ((k : ℝ) / ((m : ℝ) + 1 / 2)) ^ 4 ≤ ((k : ℝ) / (m : ℝ)) ^ 4 :=
              pow_le_pow_left₀ (by positivity) hrat 4
            have h1m : (2 * (m : ℝ) + 1) * ((m : ℝ) + 1) ≤ 6 * (m : ℝ) ^ 2 := by
              have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
              nlinarith
            calc (2 * (m : ℝ) + 1) * ((m : ℝ) + 1) * |g_b _|
                ≤ (6 * (m : ℝ) ^ 2) * (C_dec * ((k : ℝ) / (m : ℝ)) ^ 4) :=
                  mul_le_mul h1m (hgd.trans (mul_le_mul_of_nonneg_left h4 hC_dec_pos.le)) (abs_nonneg _) (by positivity)
              _ = 6 * C_dec * (k : ℝ) ^ 4 * (1 / (m : ℝ) ^ 2) := by field_simp
              _ ≤ 32 * C_dec * (k : ℝ) ^ 4 * (1 / (m : ℝ) ^ 2) := by gcongr; norm_num
        _ = (32 * C_dec * (k : ℝ) ^ 4) * ∑ m ∈ Finset.Ico (k + 1) (K + 1), (1 / ((m : ℝ) ^ 2)) := by
            rw [Finset.mul_sum]
        _ ≤ (32 * C_dec * (k : ℝ) ^ 4) * (1 / (k : ℝ)) := by gcongr
        _ = 32 * C_dec * (k : ℝ) ^ 3 := by field_simp
    rw [hsp_r, Finset.sum_union hdj]
    nlinarith [hlo, hhi, hC0_pos, hC_dec_pos, pow_pos hkpos 3]
  have hsum_w2 : ∑ m ∈ Finset.range (K + 1), (2 * (m : ℝ) + 1) * |g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))| ≤
      50 * (C0 + C_dec) * (k : ℝ) ^ 2 := by
    have hlo : ∑ m ∈ Finset.range (k + 1), (2 * (m : ℝ) + 1) * |g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))| ≤
        6 * C0 * (k : ℝ) ^ 2 := by
      calc _ ≤ ∑ m ∈ Finset.range (k + 1), (3 * (k : ℝ)) * C0 := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
            exact mul_le_mul (by linarith) (hg_bd _) (abs_nonneg _) (by positivity)
        _ = ((k + 1 : ℕ) : ℝ) * (3 * (k : ℝ) * C0) := by simp
        _ ≤ (2 * (k : ℝ)) * (3 * (k : ℝ) * C0) := by gcongr; push_cast; linarith
        _ = 6 * C0 * (k : ℝ) ^ 2 := by ring
    have hhi : ∑ m ∈ Finset.Ico (k + 1) (K + 1), (2 * (m : ℝ) + 1) * |g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))| ≤
        3 * C_dec * (k : ℝ) ^ 2 := by
      calc _ ≤ ∑ m ∈ Finset.Ico (k + 1) (K + 1), (3 * C_dec * (k : ℝ) ^ 3) * (1 / ((m : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hmg : k + 1 ≤ m := (Finset.mem_Ico.1 hm).1
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
            have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k ≤ m)
            have hgd := hg_dec3 ((m : ℝ) + 1 / 2) (by positivity)
            have hrat : (k : ℝ) / ((m : ℝ) + 1 / 2) ≤ (k : ℝ) / (m : ℝ) := by gcongr; linarith
            have h3 : ((k : ℝ) / ((m : ℝ) + 1 / 2)) ^ 3 ≤ ((k : ℝ) / (m : ℝ)) ^ 3 :=
              pow_le_pow_left₀ (by positivity) hrat 3
            have h1m : 2 * (m : ℝ) + 1 ≤ 3 * (m : ℝ) := by linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast (by omega : 1 ≤ m)]
            calc (2 * (m : ℝ) + 1) * |g_b _|
                ≤ (3 * (m : ℝ)) * (C_dec * ((k : ℝ) / (m : ℝ)) ^ 3) :=
                  mul_le_mul h1m (hgd.trans (mul_le_mul_of_nonneg_left h3 hC_dec_pos.le)) (abs_nonneg _) (by positivity)
              _ = 3 * C_dec * (k : ℝ) ^ 3 * (1 / (m : ℝ) ^ 2) := by field_simp
        _ = (3 * C_dec * (k : ℝ) ^ 3) * ∑ m ∈ Finset.Ico (k + 1) (K + 1), (1 / ((m : ℝ) ^ 2)) := by
            rw [Finset.mul_sum]
        _ ≤ (3 * C_dec * (k : ℝ) ^ 3) * (1 / (k : ℝ)) := by gcongr
        _ = 3 * C_dec * (k : ℝ) ^ 2 := by field_simp
    rw [hsp_r, Finset.sum_union hdj]
    nlinarith [hlo, hhi, hC0_pos, hC_dec_pos, pow_pos hkpos 2]
  calc ∑ m ∈ Finset.range (K + 1), |(2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2) * P m (Real.cos θ) -
          (2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2) * besselJ0 (((m : ℝ) + 1 / 2) * θ)|
      ≤ ∑ m ∈ Finset.range (K + 1),
          S_c * ((2 * (m : ℝ) + 1) * |g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))| *
            ((m : ℝ) * θ ^ 2 + θ / 2)) := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (m : ℝ) + 1)]
        have hhm := hh_le_gb m
        have hpj := hterm_bd m
        calc (2 * (m : ℝ) + 1) * |h _| * |P m (Real.cos θ) - besselJ0 (((m : ℝ) + 1 / 2) * θ)|
            ≤ (2 * (m : ℝ) + 1) * (S_c * |g_b _|) * ((m : ℝ) * θ ^ 2 + θ / 2) := by gcongr
          _ = S_c * ((2 * (m : ℝ) + 1) * |g_b _| * ((m : ℝ) * θ ^ 2 + θ / 2)) := by ring
    _ ≤ S_c * (θ ^ 2 * (∑ m ∈ Finset.range (K + 1), (2 * (m : ℝ) + 1) * ((m : ℝ) + 1) * |g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))|) +
          (θ / 2) * (∑ m ∈ Finset.range (K + 1), (2 * (m : ℝ) + 1) * |g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))|)) := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ hS_nn
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun m _ => ?_
        have hnn : 0 ≤ (2 * (m : ℝ) + 1) * |g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))| := by positivity
        have hstep := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (show (m : ℝ) ≤ (m : ℝ) + 1 by linarith) (sq_nonneg θ)) hnn
        linarith only [hstep]
    _ ≤ S_c * (θ ^ 2 * (50 * (C0 + C_dec) * (k : ℝ) ^ 3) + (θ / 2) * (50 * (C0 + C_dec) * (k : ℝ) ^ 2)) := by gcongr
    _ ≤ S_c * (100 * (C0 + C_dec) * (k : ℝ) ^ 3 * θ ^ 2 + 50 * (C0 + C_dec) * ((M : ℝ) ^ 2) * (k : ℝ) ^ ((131 : ℝ) / 100)) := by
        have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
        have hM2ge1 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith only [hM1r]
        have hθk : θ * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ ((131 : ℝ) / 100) := by
          calc θ * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ (-(85 : ℝ) / 100) * (k : ℝ) ^ (2 : ℝ) := by
                rw [Real.rpow_two]; exact mul_le_mul_of_nonneg_right hθ.2 (by positivity)
            _ = (k : ℝ) ^ ((115 : ℝ) / 100) := by rw [← Real.rpow_add hkpos]; norm_num
            _ ≤ (k : ℝ) ^ ((131 : ℝ) / 100) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hk100r]) (by norm_num)
        have h1' : θ ^ 2 * (50 * (C0 + C_dec) * (k : ℝ) ^ 3) ≤ 100 * (C0 + C_dec) * (k : ℝ) ^ 3 * θ ^ 2 := by
          have hpos3 : 0 ≤ (C0 + C_dec) * (k : ℝ) ^ 3 * θ ^ 2 := by positivity
          linarith only [hpos3]
        have h2' : (θ / 2) * (50 * (C0 + C_dec) * (k : ℝ) ^ 2) ≤ 50 * (C0 + C_dec) * (M : ℝ) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) := by
          calc (θ / 2) * (50 * (C0 + C_dec) * (k : ℝ) ^ 2)
              = 25 * (C0 + C_dec) * (θ * (k : ℝ) ^ 2) := by ring
            _ ≤ 25 * (C0 + C_dec) * (k : ℝ) ^ ((131 : ℝ) / 100) :=
                mul_le_mul_of_nonneg_left hθk (by positivity)
            _ ≤ 50 * (C0 + C_dec) * (M : ℝ) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) := by
                have hnn : 0 ≤ (C0 + C_dec) * (k : ℝ) ^ ((131 : ℝ) / 100) := by positivity
                have hm := mul_le_mul_of_nonneg_left hM2ge1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 50) hnn)
                linarith only [hm, hnn]
        exact mul_le_mul_of_nonneg_left (add_le_add h1' h2') hS_nn

private lemma hankel_inner_bound {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    (ε : ℝ) (hε : 0 < ε)
    {C0 C_dec B50 C_in C_tail : ℝ} (hC0_pos : 0 < C0) (hC_dec_pos : 0 < C_dec) (hB50_pos : 0 < B50)
    (hCin1 : 100 * (C0 + C_dec) ≤ C_in) (hCin2 : 100 * (B50 + C0) ≤ C_in)
    (hCtail3 : 3 * C_dec ≤ C_tail)
    {k L M : ℕ} (hk100 : 100 ≤ k) (hM1 : 1 ≤ M) (hMk : M ≤ k) (hLM : L ≤ M * k) (c : ℕ → ℝ)
    (hjb_bd : ∀ t : ℝ, |∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * t)| ≤ ∑ l ∈ Finset.range (L + 1), |c l|)
    (hg_bd : ∀ t : ℝ, |(𝓕 (bumpPsi ε hε) ((t / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ)).re| ≤ C0)
    (hg_dec3 : ∀ t : ℝ, 0 < t → |(𝓕 (bumpPsi ε hε) ((t / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ)).re| ≤ C_dec * ((k : ℝ) / t) ^ 3)
    (hg_dec4 : ∀ t : ℝ, 0 < t → |(𝓕 (bumpPsi ε hε) ((t / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ)).re| ≤ C_dec * ((k : ℝ) / t) ^ 4)
    (hh_bd : ∀ t : ℝ, |(𝓕 (bumpPsi ε hε) ((t / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ)).re *
      ∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * t)| ≤ (∑ l ∈ Finset.range (L + 1), |c l|) * C0)
    (hh_dec3 : ∀ t : ℝ, 0 < t → |(𝓕 (bumpPsi ε hε) ((t / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ)).re *
      ∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * t)| ≤ (∑ l ∈ Finset.range (L + 1), |c l|) * C_dec * ((k : ℝ) / t) ^ 3)
    (hh_dec_tail : ∀ t : ℝ, (k : ℝ) ^ ((101 : ℝ) / 100) ≤ t → |(𝓕 (bumpPsi ε hε) ((t / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ)).re *
      ∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * t)| ≤ (∑ l ∈ Finset.range (L + 1), |c l|) * C_dec * (k : ℝ) ^ (-(59 : ℝ)) * ((k : ℝ) / t) ^ 3)
    (hg_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (𝓕 (bumpPsi ε hε) ((t / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ)).re))
    (hh_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (𝓕 (bumpPsi ε hε) ((t / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ)).re *
      ∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * t)))
    (hh_deriv_le : ∀ j ≤ 50, ∀ t : ℝ, |iteratedDeriv j (fun t : ℝ => (𝓕 (bumpPsi ε hε) ((t / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ)).re *
      ∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * t)) t| ≤
        (∑ l ∈ Finset.range (L + 1), |c l|) * (2 : ℝ) ^ j * B50 * (((M : ℝ) / (k : ℝ)) ^ j))
    (hK_ge : (k : ℝ) ^ ((101 : ℝ) / 100) ≤ ((k * Nat.ceil ((k : ℝ) ^ ((1 : ℝ) / 100)) : ℕ) : ℝ))
    (hK_le : ((k * Nat.ceil ((k : ℝ) ^ ((1 : ℝ) / 100)) : ℕ) : ℝ) ≤ 2 * (k : ℝ) ^ ((101 : ℝ) / 100))
    (htail_cos : ∀ θ : ℝ, |∑' m : ℕ, if m ≤ k * Nat.ceil ((k : ℝ) ^ ((1 : ℝ) / 100)) then 0 else
      (2 * (m : ℝ) + 1) * ((𝓕 (bumpPsi ε hε) ((((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ)).re *
        ∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * ((m : ℝ) + 1 / 2))) * P m (Real.cos θ)| ≤
      (∑ l ∈ Finset.range (L + 1), |c l|) * C_dec * (k : ℝ) ^ (-(50 : ℝ)))
    (hsplit_sum : ∀ θ : ℝ,
      ∑' m : ℕ, (2 * (m : ℝ) + 1) * ((𝓕 (bumpPsi ε hε) ((((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ)).re *
        ∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * ((m : ℝ) + 1 / 2))) * P m (Real.cos θ) =
      (∑ m ∈ Finset.range (k * Nat.ceil ((k : ℝ) ^ ((1 : ℝ) / 100)) + 1),
        (2 * (m : ℝ) + 1) * ((𝓕 (bumpPsi ε hε) ((((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ)).re *
          ∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * ((m : ℝ) + 1 / 2))) * P m (Real.cos θ)) +
      (∑' m : ℕ, if m ≤ k * Nat.ceil ((k : ℝ) ^ ((1 : ℝ) / 100)) then 0 else
        (2 * (m : ℝ) + 1) * ((𝓕 (bumpPsi ε hε) ((((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ)).re *
          ∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * ((m : ℝ) + 1 / 2))) * P m (Real.cos θ))) :
    let S_c : ℝ := ∑ l ∈ Finset.range (L + 1), |c l|
    let h : ℝ → ℝ := fun t => (𝓕 (bumpPsi ε hε) ((t / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ)).re *
      ∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * t)
    let f_val : ℝ → ℝ := fun θ => 4 * Real.pi * (k : ℝ) ^ 2 *
      ∑ l ∈ Finset.range (L + 1), c l * circleAvgPsi ε hε ((l : ℝ) / (k : ℝ)) ((θ * (k : ℝ) : ℝ) : ℂ)
    let θ₀ : ℝ := (k : ℝ) ^ (-(85 : ℝ) / 100)
    ∀ θ ∈ Set.Icc (0 : ℝ) θ₀,
      |(∑' m : ℕ, (2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2) * P m (Real.cos θ)) - f_val θ| ≤
        S_c * (C_in * (k : ℝ) ^ 3 * θ ^ 2 + C_in * ((M : ℝ) ^ 2) * (k : ℝ) ^ ((131 : ℝ) / 100) +
          C_tail * (k : ℝ) ^ (-(50 : ℝ))) := by
  intro S_c h f_val θ₀
  let g_b : ℝ → ℝ := fun r => (𝓕 (bumpPsi ε hε) (r : ℂ)).re
  let jb : ℝ → ℝ := fun t => ∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * t)
  let K : ℕ := k * Nat.ceil ((k : ℝ) ^ ((1 : ℝ) / 100))
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk100r : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk100
  have hS_nn : 0 ≤ S_c := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hL_le_Mk : (L : ℝ) ≤ (M : ℝ) * (k : ℝ) := by exact_mod_cast hLM
  have hC1 : 100 * (C0 + C_dec) ≤ C_in := hCin1
  have hC2 : 100 * (B50 + C0) ≤ C_in := hCin2
  have hC3 : 3 * C_dec ≤ C_tail := hCtail3
  intro θ hθ
  have hθ0 : 0 ≤ θ := hθ.1
  have hθ1 : θ ≤ 1 := hθ.2.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  -- Step 1: f_val θ = 2 ∫_0^(⊤ : ℕ∞) t * h(t) * J₀(t * θ) dt via hankel_circleAvgPsi
  have hf_eq : f_val θ = 2 * ∫ t in Set.Ioi (0 : ℝ), t * h t * besselJ0 (t * θ) := by
    dsimp [f_val, h]
    have hterm_int : ∀ l ∈ Finset.range (L + 1),
        IntegrableOn (fun t : ℝ => t * (g_b (t / (2 * Real.pi * (k : ℝ))) *
          (c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * t))) * besselJ0 (t * θ)) (Set.Ioi (0 : ℝ)) := by
      intro l _
      have hdom : IntegrableOn (fun t : ℝ =>
          if t ≤ 1 then |c l| * C0 else |c l| * C_dec * (k : ℝ) ^ 3 * t ^ (-(2 : ℝ))) (Set.Ioi (0 : ℝ)) := by
        have hun : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
          ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor
          · intro ht; by_cases h' : t ≤ 1; exact Or.inl ⟨ht, h'⟩; exact Or.inr (lt_of_not_ge h')
          · rintro (⟨ht, _⟩ | ht); exact ht; linarith
        rw [hun]
        have h1i : IntegrableOn (fun t : ℝ => if t ≤ 1 then |c l| * C0 else |c l| * C_dec * (k : ℝ) ^ 3 * t ^ (-(2 : ℝ))) (Set.Ioc 0 1) :=
          (integrableOn_const (C := |c l| * C0) (hs := by simp [Real.volume_Ioc])).congr_fun
            (fun t ht => by simp [ht.2]) measurableSet_Ioc
        have h2i : IntegrableOn (fun t : ℝ => if t ≤ 1 then |c l| * C0 else |c l| * C_dec * (k : ℝ) ^ 3 * t ^ (-(2 : ℝ))) (Set.Ioi 1) :=
          IntegrableOn.congr_fun
            ((integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := 1) (by norm_num) (by norm_num)).const_mul (|c l| * C_dec * (k : ℝ) ^ 3))
            (fun t ht => by simp [not_le.2 ht.out]) measurableSet_Ioi
        exact h1i.union h2i
      refine hdom.mono'
        ((continuous_id.mul (hg_smooth.continuous.mul
          (continuous_const.mul (besselJ0_contDiff.continuous.comp (continuous_const.mul continuous_id))))).mul
          (besselJ0_contDiff.continuous.comp (continuous_id.mul continuous_const))).aestronglyMeasurable ?_
      exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos ht]
        have hj1 := besselJ0_abs_le_one ((l : ℝ) / (k : ℝ) ^ 2 * t)
        have hj2 := besselJ0_abs_le_one (t * θ)
        split_ifs with hle
        · have hg0 := hg_bd t
          have hb1 : |g_b (t / (2 * Real.pi * (k : ℝ)))| * (|c l| * |besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * t)|) ≤ C0 * |c l| := by
            have hc1 : |c l| * |besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * t)| ≤ |c l| :=
              (mul_le_mul_of_nonneg_left hj1 (abs_nonneg _)).trans_eq (mul_one _)
            exact mul_le_mul hg0 hc1 (by positivity) hC0_pos.le
          have hb2 : t * (|g_b (t / (2 * Real.pi * (k : ℝ)))| * (|c l| * |besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * t)|)) ≤ |c l| * C0 := by
            calc _ ≤ 1 * (C0 * |c l|) := mul_le_mul hle hb1 (by positivity) zero_le_one
              _ = |c l| * C0 := by ring
          exact (mul_le_mul hb2 hj2 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
        · push Not at hle
          have hgd := hg_dec3 t ht
          have ht_pow : t * ((k : ℝ) / t) ^ 3 = (k : ℝ) ^ 3 * t ^ (-(2 : ℝ)) := by
            rw [div_pow, show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht.le, Real.rpow_natCast]
            field_simp
          have hc1 : |c l| * |besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * t)| ≤ |c l| :=
            (mul_le_mul_of_nonneg_left hj1 (abs_nonneg _)).trans_eq (mul_one _)
          have hb1 : |g_b (t / (2 * Real.pi * (k : ℝ)))| * (|c l| * |besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * t)|) ≤
              (C_dec * ((k : ℝ) / t) ^ 3) * |c l| :=
            mul_le_mul hgd hc1 (by positivity) (by positivity)
          have hb2 : t * (|g_b (t / (2 * Real.pi * (k : ℝ)))| * (|c l| * |besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * t)|)) ≤
              |c l| * C_dec * (k : ℝ) ^ 3 * t ^ (-(2 : ℝ)) :=
            calc _ ≤ t * ((C_dec * ((k : ℝ) / t) ^ 3) * |c l|) := mul_le_mul_of_nonneg_left hb1 ht.le
              _ = |c l| * C_dec * (t * ((k : ℝ) / t) ^ 3) := by ring
              _ = |c l| * C_dec * (k : ℝ) ^ 3 * t ^ (-(2 : ℝ)) := by rw [ht_pow]; ring
          exact (mul_le_mul hb2 hj2 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    have hrw : (fun t : ℝ => t * (g_b (t / (2 * Real.pi * (k : ℝ))) *
        ∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * t)) * besselJ0 (t * θ)) =
        fun t => ∑ l ∈ Finset.range (L + 1), t * (g_b (t / (2 * Real.pi * (k : ℝ))) *
          (c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * t))) * besselJ0 (t * θ) := by
      ext t; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    change 4 * Real.pi * (k : ℝ) ^ 2 * _ = 2 * ∫ t in Set.Ioi (0 : ℝ),
      t * (g_b (t / (2 * Real.pi * (k : ℝ))) *
        ∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * t)) * besselJ0 (t * θ)
    have hint_sum : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℝ),
        (∀ l ∈ s, IntegrableOn (f l) (Set.Ioi (0 : ℝ))) →
        ∫ t in Set.Ioi (0 : ℝ), ∑ l ∈ s, f l t = ∑ l ∈ s, ∫ t in Set.Ioi (0 : ℝ), f l t := by
      intro s f hfi; induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        have hrew : (fun t => ∑ l ∈ insert a s, f l t) = fun t => f a t + ∑ l ∈ s, f l t :=
          funext fun t => Finset.sum_insert ha
        have hs_i : IntegrableOn (fun t => ∑ l ∈ s, f l t) (Set.Ioi (0 : ℝ)) := by
          clear ha ih hrew; induction s using Finset.induction with
          | empty => simp
          | insert b r hb ihr =>
            exact ((hfi b (Finset.mem_insert_of_mem (Finset.mem_insert_self b r))).add
              (ihr fun l hl => hfi l (by
                rcases Finset.mem_insert.1 hl with rfl | h'
                · exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h')))).congr_fun
              (fun t _ => (Finset.sum_insert hb).symm) measurableSet_Ioi
        rw [hrew, integral_add (hfi a (Finset.mem_insert_self a s)) hs_i, Finset.sum_insert ha,
          ih fun l hl => hfi l (Finset.mem_insert_of_mem hl)]
    rw [hrw, hint_sum _ _ hterm_int, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hhank := hankel_circleAvgPsi ε hε ((l : ℝ) / (k : ℝ)) (k : ℝ) θ hkpos
    rw [show (l : ℝ) / (k : ℝ) / (k : ℝ) = (l : ℝ) / (k : ℝ) ^ 2 by ring] at hhank
    have hrw2 : (fun t : ℝ => t * (g_b (t / (2 * Real.pi * (k : ℝ))) *
        (c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * t))) * besselJ0 (t * θ)) =
        fun t => c l * (t * (𝓕 (bumpPsi ε hε) ((t / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ)).re *
          besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * t) * besselJ0 (t * θ)) := by
      ext t; dsimp [g_b]; ring
    rw [hrw2, integral_const_mul]
    linarith [congrArg (fun x => c l * x) hhank]
  -- Step 2: Split integral at K + 1, bound tail, midpoint, and P_m - J₀!
  have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  have h_int_all : IntegrableOn (fun t : ℝ => t * h t * besselJ0 (t * θ)) (Set.Ioi (0 : ℝ)) := by
    have hun : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor
      · intro ht; by_cases h' : t ≤ 1; exact Or.inl ⟨ht, h'⟩; exact Or.inr (lt_of_not_ge h')
      · rintro (⟨ht, _⟩ | ht); exact ht; linarith
    have hdom : IntegrableOn (fun t : ℝ =>
        if t ≤ 1 then S_c * C0 else S_c * C_dec * (k : ℝ) ^ 3 * t ^ (-(2 : ℝ))) (Set.Ioi (0 : ℝ)) := by
      rw [hun]
      have h1i : IntegrableOn (fun t : ℝ => if t ≤ 1 then S_c * C0 else S_c * C_dec * (k : ℝ) ^ 3 * t ^ (-(2 : ℝ))) (Set.Ioc 0 1) :=
        (integrableOn_const (C := S_c * C0) (hs := by simp [Real.volume_Ioc])).congr_fun
          (fun t ht => by simp [ht.2]) measurableSet_Ioc
      have h2i : IntegrableOn (fun t : ℝ => if t ≤ 1 then S_c * C0 else S_c * C_dec * (k : ℝ) ^ 3 * t ^ (-(2 : ℝ))) (Set.Ioi 1) :=
        IntegrableOn.congr_fun
          ((integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := 1) (by norm_num) (by norm_num)).const_mul (S_c * C_dec * (k : ℝ) ^ 3))
          (fun t ht => by simp [not_le.2 ht.out]) measurableSet_Ioi
      exact h1i.union h2i
    refine hdom.mono'
      ((continuous_id.mul hh_smooth.continuous).mul
        (besselJ0_contDiff.continuous.comp (continuous_id.mul continuous_const))).aestronglyMeasurable ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos ht]
      have hj := besselJ0_abs_le_one (t * θ)
      split_ifs with hle
      · calc t * |h t| * |besselJ0 _| ≤ 1 * (S_c * C0) * 1 := by gcongr; exact hh_bd t
          _ = S_c * C0 := by ring
      · push Not at hle
        have hhd := hh_dec3 t ht
        have ht_pow : t * ((k : ℝ) / t) ^ 3 = (k : ℝ) ^ 3 * t ^ (-(2 : ℝ)) := by
          rw [div_pow, show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht.le, Real.rpow_natCast]
          field_simp
        calc t * |h t| * |besselJ0 _| ≤ t * (S_c * C_dec * ((k : ℝ) / t) ^ 3) * 1 := by gcongr
          _ = S_c * C_dec * (t * ((k : ℝ) / t) ^ 3) := by ring
          _ = S_c * C_dec * (k : ℝ) ^ 3 * t ^ (-(2 : ℝ)) := by rw [ht_pow]; ring
  have hint_split : ∫ t in Set.Ioi (0 : ℝ), t * h t * besselJ0 (t * θ) =
      (∫ t in (0 : ℝ)..((K + 1 : ℕ) : ℝ), t * h t * besselJ0 (t * θ)) +
      (∫ t in Set.Ioi ((K + 1 : ℕ) : ℝ), t * h t * besselJ0 (t * θ)) := by
    have hun : Set.Ioi (0 : ℝ) = Set.Ioc 0 ((K + 1 : ℕ) : ℝ) ∪ Set.Ioi ((K + 1 : ℕ) : ℝ) := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor
      · intro ht; by_cases h' : t ≤ ((K + 1 : ℕ) : ℝ); exact Or.inl ⟨ht, h'⟩; exact Or.inr (lt_of_not_ge h')
      · rintro (⟨ht, _⟩ | ht); exact ht; linarith
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) ((K + 1 : ℕ) : ℝ)) (Set.Ioi ((K + 1 : ℕ) : ℝ)) :=
      Set.disjoint_left.2 fun t h1 h2 => not_lt.2 h1.2 h2.out
    rw [hun, setIntegral_union hdisj measurableSet_Ioi
      (h_int_all.mono_set Set.Ioc_subset_Ioi_self)
      (h_int_all.mono_set fun t ht => lt_trans hK1_pos ht.out),
      intervalIntegral.integral_of_le hK1_pos.le]
  have hint_tail : |2 * ∫ t in Set.Ioi ((K + 1 : ℕ) : ℝ), t * h t * besselJ0 (t * θ)| ≤
      2 * S_c * C_dec * (k : ℝ) ^ (-(50 : ℝ)) := by
    have hdom_t : IntegrableOn (fun t : ℝ =>
        S_c * C_dec * (k : ℝ) ^ (-(50 : ℝ)) * t ^ (-(2 : ℝ))) (Set.Ioi ((K + 1 : ℕ) : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := ((K + 1 : ℕ) : ℝ)) (by norm_num) hK1_pos).const_mul _
    have hnm := norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioi ((K + 1 : ℕ) : ℝ)))
      (fun t => t * h t * besselJ0 (t * θ))
    have hle_dom : ∫ t in Set.Ioi ((K + 1 : ℕ) : ℝ), ‖t * h t * besselJ0 (t * θ)‖ ≤
        ∫ t in Set.Ioi ((K + 1 : ℕ) : ℝ), S_c * C_dec * (k : ℝ) ^ (-(50 : ℝ)) * t ^ (-(2 : ℝ)) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hdom_t
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
      have htpos : 0 < t := lt_trans hK1_pos ht.out
      dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos htpos]
      have htK : (k : ℝ) ^ ((101 : ℝ) / 100) ≤ t :=
        hK_ge.trans (by linarith [ht.out, show (K : ℝ) ≤ ((K + 1 : ℕ) : ℝ) by push_cast; linarith])
      have hhd := hh_dec_tail t htK
      have hj := besselJ0_abs_le_one (t * θ)
      have ht_r : t * ((k : ℝ) ^ (-(59 : ℝ)) * ((k : ℝ) / t) ^ 3) ≤ (k : ℝ) ^ (-(50 : ℝ)) * t ^ (-(2 : ℝ)) := by
        rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg htpos.le, Real.rpow_natCast]
        calc t * ((k : ℝ) ^ (-(59 : ℝ)) * ((k : ℝ) / t) ^ 3)
            = ((k : ℝ) ^ (-(59 : ℝ)) * (k : ℝ) ^ 3) * (t ^ 2)⁻¹ := by field_simp
          _ = (k : ℝ) ^ (-(56 : ℝ)) * (t ^ 2)⁻¹ := by
              rw [← Real.rpow_natCast (k : ℝ) 3, ← Real.rpow_add hkpos]; norm_num
          _ ≤ (k : ℝ) ^ (-(50 : ℝ)) * (t ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le (by linarith only [hk100r]) (by norm_num))
                (inv_nonneg.2 (sq_nonneg t))
      have hstep1 : t * |h t| ≤ S_c * C_dec * (t * ((k : ℝ) ^ (-(59 : ℝ)) * ((k : ℝ) / t) ^ 3)) := by
        calc t * |h t| ≤ t * (S_c * C_dec * (k : ℝ) ^ (-(59 : ℝ)) * ((k : ℝ) / t) ^ 3) :=
              mul_le_mul_of_nonneg_left hhd htpos.le
          _ = S_c * C_dec * (t * ((k : ℝ) ^ (-(59 : ℝ)) * ((k : ℝ) / t) ^ 3)) := by ring
      have hstep2 : t * |h t| ≤ S_c * C_dec * (k : ℝ) ^ (-(50 : ℝ)) * t ^ (-(2 : ℝ)) := by
        calc t * |h t| ≤ S_c * C_dec * (t * ((k : ℝ) ^ (-(59 : ℝ)) * ((k : ℝ) / t) ^ 3)) := hstep1
          _ ≤ S_c * C_dec * ((k : ℝ) ^ (-(50 : ℝ)) * t ^ (-(2 : ℝ))) :=
              mul_le_mul_of_nonneg_left ht_r (mul_nonneg hS_nn hC_dec_pos.le)
          _ = S_c * C_dec * (k : ℝ) ^ (-(50 : ℝ)) * t ^ (-(2 : ℝ)) := by ring
      exact (mul_le_mul hstep2 hj (abs_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg hS_nn hC_dec_pos.le) (Real.rpow_nonneg hkpos.le _))
          (Real.rpow_nonneg htpos.le _))).trans_eq (mul_one _)
    have heval : ∫ t in Set.Ioi ((K + 1 : ℕ) : ℝ), t ^ (-(2 : ℝ)) ≤ 1 := by
      rw [integral_Ioi_rpow_of_lt (by norm_num : (-(2 : ℝ)) < -1) hK1_pos]
      norm_num
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) K]) (by norm_num)
    rw [integral_const_mul] at hle_dom
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [Real.norm_eq_abs] at hnm
    have hmul := mul_le_mul_of_nonneg_left heval (mul_nonneg (mul_nonneg hS_nn hC_dec_pos.le) (Real.rpow_nonneg hkpos.le (-(50 : ℝ))))
    linarith only [hnm, hle_dom, hmul]
  -- Step 3: Midpoint rule via hankel_inner_mid_err
  have hmid_err := hankel_inner_mid_err hC0_pos hB50_pos hS_nn hk100 hM1 hMk hK_le hh_smooth hh_bd hh_deriv_le hθ
  -- Step 4: Legendre-to-Bessel error via hankel_inner_PJ_err
  have hPJ_err := hankel_inner_PJ_err h0 h1 hrec hC0_pos hC_dec_pos hS_nn hk100 hM1
    (K := K) (h := h) (g_b := g_b)
    (Nat.le_mul_of_pos_right k (Nat.ceil_pos.2 (by positivity)))
    (fun m => by
      change |g_b _ * jb _| ≤ _; rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hjb_bd _) (abs_nonneg _))
    hg_bd hg_dec3 hg_dec4 hθ
  rw [hsplit_sum θ, hf_eq, hint_split]
  set A1 := ∑ m ∈ Finset.range (K + 1), (2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2) * P m (Real.cos θ)
  set A2 := ∑ m ∈ Finset.range (K + 1), (2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2) * besselJ0 (((m : ℝ) + 1 / 2) * θ)
  set B1 := 2 * ∫ t in (0 : ℝ)..((K + 1 : ℕ) : ℝ), t * h t * besselJ0 (t * θ)
  set T1 := ∑' m : ℕ, if m ≤ K then 0 else (2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2) * P m (Real.cos θ)
  set T2 := 2 * ∫ t in Set.Ioi ((K + 1 : ℕ) : ℝ), t * h t * besselJ0 (t * θ)
  have htri1 : |(A1 + T1) - 2 * ((∫ t in (0 : ℝ)..((K + 1 : ℕ) : ℝ), t * h t * besselJ0 (t * θ)) +
      ∫ t in Set.Ioi ((K + 1 : ℕ) : ℝ), t * h t * besselJ0 (t * θ))| ≤
      |A1 - A2| + |A2 - B1| + |T1| + |T2| := by
    have heq : (A1 + T1) - 2 * ((∫ t in (0 : ℝ)..((K + 1 : ℕ) : ℝ), t * h t * besselJ0 (t * θ)) +
        ∫ t in Set.Ioi ((K + 1 : ℕ) : ℝ), t * h t * besselJ0 (t * θ)) =
        ((A1 - A2) + (A2 - B1)) + (T1 - T2) := by dsimp [B1, T2]; ring
    rw [heq]
    linarith only [abs_add_le ((A1 - A2) + (A2 - B1)) (T1 - T2),
      abs_add_le (A1 - A2) (A2 - B1), abs_sub T1 T2]
  have h1c := mul_le_mul_of_nonneg_right hC1 (show 0 ≤ S_c * (k : ℝ) ^ 3 * θ ^ 2 by positivity)
  have h2c := mul_le_mul_of_nonneg_right (show 50 * (B50 + C0) + 50 * (C0 + C_dec) ≤ C_in by linarith only [hC1, hC2])
    (show 0 ≤ S_c * (M : ℝ) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) by positivity)
  have h3c := mul_le_mul_of_nonneg_right hC3 (show 0 ≤ S_c * (k : ℝ) ^ (-(50 : ℝ)) by positivity)
  linarith only [htri1, hPJ_err, hmid_err, htail_cos θ, hint_tail, h1c, h2c, h3c]


private lemma hankel_outer_bound {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    (ε : ℝ) (hε : 0 < ε)
    {C_dec B50 C_out C_tail : ℝ} (hC_dec_pos : 0 < C_dec) (hB50_pos : 0 < B50)
    (hCout_eq : C_out = 10 * (5 : ℝ) ^ 25 * (2 : ℝ) ^ 50 * B50)
    (hCtail_eq : C_tail = 100 * (2 : ℝ) ^ 25 * (5 : ℝ) ^ 25 * C_dec)
    {k L M : ℕ} (hk100 : 100 ≤ k) (c : ℕ → ℝ)
    (hh_dec_tail : ∀ t : ℝ, (k : ℝ) ^ ((101 : ℝ) / 100) ≤ t → |(𝓕 (bumpPsi ε hε) ((t / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ)).re *
      ∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * t)| ≤ (∑ l ∈ Finset.range (L + 1), |c l|) * C_dec * (k : ℝ) ^ (-(59 : ℝ)) * ((k : ℝ) / t) ^ 3)
    (hh_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (𝓕 (bumpPsi ε hε) ((t / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ)).re *
      ∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * t)))
    (hh_even : ∀ t : ℝ,
      ((𝓕 (bumpPsi ε hε) (((-t) / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ)).re *
        ∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * (-t))) =
      ((𝓕 (bumpPsi ε hε) ((t / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ)).re *
        ∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * t)))
    (hh_deriv_le : ∀ j ≤ 50, ∀ t : ℝ, |iteratedDeriv j (fun t : ℝ => (𝓕 (bumpPsi ε hε) ((t / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ)).re *
      ∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * t)) t| ≤
        (∑ l ∈ Finset.range (L + 1), |c l|) * (2 : ℝ) ^ j * B50 * (((M : ℝ) / (k : ℝ)) ^ j))
    (hK_ge : (k : ℝ) ^ ((101 : ℝ) / 100) ≤ ((k * Nat.ceil ((k : ℝ) ^ ((1 : ℝ) / 100)) : ℕ) : ℝ))
    (hK_le : ((k * Nat.ceil ((k : ℝ) ^ ((1 : ℝ) / 100)) : ℕ) : ℝ) ≤ 2 * (k : ℝ) ^ ((101 : ℝ) / 100))
    (h1mcos_lb : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, θ ^ 2 / 5 ≤ 1 - Real.cos θ)
    (htail_cos : ∀ θ : ℝ, |∑' m : ℕ, if m ≤ k * Nat.ceil ((k : ℝ) ^ ((1 : ℝ) / 100)) then 0 else
      (2 * (m : ℝ) + 1) * ((𝓕 (bumpPsi ε hε) ((((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ)).re *
        ∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * ((m : ℝ) + 1 / 2))) * P m (Real.cos θ)| ≤
      (∑ l ∈ Finset.range (L + 1), |c l|) * C_dec * (k : ℝ) ^ (-(50 : ℝ)))
    (hsplit_sum : ∀ θ : ℝ,
      ∑' m : ℕ, (2 * (m : ℝ) + 1) * ((𝓕 (bumpPsi ε hε) ((((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ)).re *
        ∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * ((m : ℝ) + 1 / 2))) * P m (Real.cos θ) =
      (∑ m ∈ Finset.range (k * Nat.ceil ((k : ℝ) ^ ((1 : ℝ) / 100)) + 1),
        (2 * (m : ℝ) + 1) * ((𝓕 (bumpPsi ε hε) ((((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ)).re *
          ∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * ((m : ℝ) + 1 / 2))) * P m (Real.cos θ)) +
      (∑' m : ℕ, if m ≤ k * Nat.ceil ((k : ℝ) ^ ((1 : ℝ) / 100)) then 0 else
        (2 * (m : ℝ) + 1) * ((𝓕 (bumpPsi ε hε) ((((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ)).re *
          ∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * ((m : ℝ) + 1 / 2))) * P m (Real.cos θ))) :
    let S_c : ℝ := ∑ l ∈ Finset.range (L + 1), |c l|
    let h : ℝ → ℝ := fun t => (𝓕 (bumpPsi ε hε) ((t / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ)).re *
      ∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * t)
    let θ₀ : ℝ := (k : ℝ) ^ (-(85 : ℝ) / 100)
    ∀ θ ∈ Set.Icc θ₀ Real.pi,
      |(∑' m : ℕ, (2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2) * P m (Real.cos θ))| ≤
        S_c * (C_out * ((M : ℝ) ^ 50) * (k : ℝ) ^ (-(5 : ℝ) / 2) +
          C_tail * (k : ℝ) ^ (-(10 : ℝ))) := by
  intro S_c h θ₀
  let K : ℕ := k * Nat.ceil ((k : ℝ) ^ ((1 : ℝ) / 100))
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk100r : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk100
  have hS_nn : 0 ≤ S_c := Finset.sum_nonneg fun _ _ => abs_nonneg _
  intro θ hθ
  have h1mc_lb : (k : ℝ) ^ (-(17 : ℝ) / 10) / 5 ≤ 1 - Real.cos θ := by
    have h1 := h1mcos_lb θ ⟨(Real.rpow_pos_of_pos hkpos _).le.trans hθ.1, hθ.2⟩
    have h2 : (k : ℝ) ^ (-(17 : ℝ) / 10) ≤ θ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hθ.1 2
      rwa [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le, show (-(85 : ℝ) / 100) * (2 : ℕ) = -(17 : ℝ) / 10 by norm_num] at this
    linarith
  have hden_pos : 0 < (1 - Real.cos θ) ^ 25 := pow_pos (by linarith [show 0 < (k : ℝ) ^ (-(17 : ℝ) / 10) / 5 by positivity]) 25
  let g_tr : ℕ → ℝ := fun m => if m ≤ K then h ((m : ℝ) + 1 / 2) else 0
  let g_full : ℕ → ℝ := fun m => h ((m : ℝ) + 1 / 2)
  have htr_id := lapL_iter_sum_id h0 h1 hrec 25 g_tr K (fun m hm => by simp [g_tr, show ¬ m ≤ K by omega]) (Real.cos θ)
  have hsum_tr_eq : ∑ m ∈ Finset.range (K + 1), (2 * (m : ℝ) + 1) * g_tr m * P m (Real.cos θ) =
      ∑ m ∈ Finset.range (K + 1), (2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2) * P m (Real.cos θ) :=
    Finset.sum_congr rfl fun m hm => by simp [g_tr, Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)]
  rw [hsum_tr_eq] at htr_id
  have hfull_bd : ∀ m : ℕ, |(lapL^[25] g_full) m| ≤
      S_c * (2 : ℝ) ^ 50 * B50 * ((M : ℝ) / (k : ℝ)) ^ 50 :=
    lapL_iter_bound 25 hh_even hh_smooth _ (by positivity) (hh_deriv_le 50 (by omega))
  have hdiff_bd : ∀ m : ℕ, |(lapL^[25] (fun j => g_tr j - g_full j)) m| ≤
      (2 : ℝ) ^ 25 * (S_c * C_dec * (k : ℝ) ^ (-(59 : ℝ))) := fun m =>
    lapL_iter_sup_le 25 (fun j => g_tr j - g_full j) m (by positivity) fun j _ _ => by
      dsimp [g_tr, g_full]
      split_ifs with hle
      · simp only [sub_self, abs_zero]
        exact mul_nonneg (mul_nonneg hS_nn hC_dec_pos.le) (Real.rpow_nonneg hkpos.le _)
      · push Not at hle
        rw [zero_sub, abs_neg]
        have hjK : (k : ℝ) ^ ((101 : ℝ) / 100) ≤ (j : ℝ) + 1 / 2 :=
          hK_ge.trans (by linarith [show (K : ℝ) < (j : ℝ) by exact_mod_cast hle])
        have hhd := hh_dec_tail ((j : ℝ) + 1 / 2) hjK
        have hrat1 : (k : ℝ) / ((j : ℝ) + 1 / 2) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have hk1 : (k : ℝ) ≤ (k : ℝ) ^ ((101 : ℝ) / 100) := by
            simpa using Real.rpow_le_rpow_of_exponent_le (by linarith only [hk100r] : (1 : ℝ) ≤ k) (by norm_num : (1 : ℝ) ≤ 101 / 100)
          linarith only [hk1, hjK]
        exact hhd.trans ((mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hrat1) (by positivity)).trans_eq (mul_one _))
  have hlin_lap : ∀ (r : ℕ) (f1 f2 : ℕ → ℝ) (m : ℕ),
      (lapL^[r] (fun j => f1 j + f2 j)) m = (lapL^[r] f1) m + (lapL^[r] f2) m := by
    intro r; induction r with
    | zero => intro f1 f2 m; simp
    | succ r ih =>
      intro f1 f2 m
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
      have heq : lapL (fun j => f1 j + f2 j) = fun j => lapL f1 j + lapL f2 j := by
        ext j; dsimp [lapL]; split_ifs <;> ring
      rw [heq]; exact ih _ _ m
  have htr_pt : ∀ m : ℕ, |(lapL^[25] g_tr) m| ≤
      S_c * (2 : ℝ) ^ 50 * B50 * ((M : ℝ) / (k : ℝ)) ^ 50 +
      (2 : ℝ) ^ 25 * (S_c * C_dec * (k : ℝ) ^ (-(59 : ℝ))) := fun m => by
    have heq : g_tr = fun j => g_full j + (g_tr j - g_full j) := funext fun j => by ring
    rw [heq, hlin_lap]
    exact (abs_add_le _ _).trans (add_le_add (hfull_bd m) (hdiff_bd m))
  have hsum_odd : ∑ m ∈ Finset.range (K + 25 + 1), (2 * (m : ℝ) + 1) ≤ 9 * (k : ℝ) ^ ((101 : ℝ) / 50) := by
    have hodd : ∀ n : ℕ, ∑ m ∈ Finset.range n, (2 * (m : ℝ) + 1) = (n : ℝ) ^ 2 := fun n => by
      induction n with
      | zero => simp
      | succ r ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    rw [hodd]
    have hK26 : ((K + 25 + 1 : ℕ) : ℝ) ≤ 3 * (k : ℝ) ^ ((101 : ℝ) / 100) := by
      have hge26 : (26 : ℝ) ≤ (k : ℝ) ^ ((101 : ℝ) / 100) := by
        have : (k : ℝ) ≤ (k : ℝ) ^ ((101 : ℝ) / 100) := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ k) (by norm_num : (1 : ℝ) ≤ 101 / 100)
        linarith
      push_cast; linarith [hK_le]
    calc ((K + 25 + 1 : ℕ) : ℝ) ^ 2 ≤ (3 * (k : ℝ) ^ ((101 : ℝ) / 100)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hK26 2
      _ = 9 * (k : ℝ) ^ ((101 : ℝ) / 50) := by
          rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hkpos.le]; norm_num
  have hmain_num : |(1 - Real.cos θ) ^ 25 * ∑ m ∈ Finset.range (K + 1), (2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2) * P m (Real.cos θ)| ≤
      9 * (k : ℝ) ^ ((101 : ℝ) / 50) *
        (S_c * (2 : ℝ) ^ 50 * B50 * ((M : ℝ) / (k : ℝ)) ^ 50 +
         (2 : ℝ) ^ 25 * (S_c * C_dec * (k : ℝ) ^ (-(59 : ℝ)))) := by
    rw [htr_id]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m ∈ Finset.range (K + 25 + 1), |(2 * (m : ℝ) + 1) * (lapL^[25] g_tr) m * P m (Real.cos θ)|
        ≤ ∑ m ∈ Finset.range (K + 25 + 1), (2 * (m : ℝ) + 1) *
            (S_c * (2 : ℝ) ^ 50 * B50 * ((M : ℝ) / (k : ℝ)) ^ 50 +
             (2 : ℝ) ^ 25 * (S_c * C_dec * (k : ℝ) ^ (-(59 : ℝ)))) := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (m : ℝ) + 1)]
          have h1' := mul_le_mul_of_nonneg_left (leg_abs_le_one h0 h1 hrec m ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
            (mul_nonneg (by positivity : 0 ≤ 2 * (m : ℝ) + 1) (abs_nonneg ((lapL^[25] g_tr) m)))
          rw [mul_one] at h1'
          exact h1'.trans (mul_le_mul_of_nonneg_left (htr_pt m) (by positivity))
      _ = (∑ m ∈ Finset.range (K + 25 + 1), (2 * (m : ℝ) + 1)) *
            (S_c * (2 : ℝ) ^ 50 * B50 * ((M : ℝ) / (k : ℝ)) ^ 50 +
             (2 : ℝ) ^ 25 * (S_c * C_dec * (k : ℝ) ^ (-(59 : ℝ)))) := by rw [← Finset.sum_mul]
      _ ≤ 9 * (k : ℝ) ^ ((101 : ℝ) / 50) *
            (S_c * (2 : ℝ) ^ 50 * B50 * ((M : ℝ) / (k : ℝ)) ^ 50 +
             (2 : ℝ) ^ 25 * (S_c * C_dec * (k : ℝ) ^ (-(59 : ℝ)))) :=
          mul_le_mul_of_nonneg_right hsum_odd (by positivity)
  rw [abs_mul, abs_of_pos hden_pos] at hmain_num
  have hdiv_ub : |∑ m ∈ Finset.range (K + 1), (2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2) * P m (Real.cos θ)| ≤
      S_c * (C_out * ((M : ℝ) ^ 50) * (k : ℝ) ^ (-(5 : ℝ) / 2) +
        (C_tail - C_dec) * (k : ℝ) ^ (-(10 : ℝ))) := by
    have hden_lb : (k : ℝ) ^ (-(85 : ℝ) / 2) / (5 : ℝ) ^ 25 ≤ (1 - Real.cos θ) ^ 25 := by
      have := pow_le_pow_left₀ (by positivity) h1mc_lb 25
      rwa [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hkpos.le,
        show (-(17 : ℝ) / 10) * (25 : ℕ) = -(85 : ℝ) / 2 by norm_num] at this
    have h1 := (le_div_iff₀' hden_pos).2 hmain_num
    refine h1.trans <| (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb).trans ?_
    rw [div_div_eq_mul_div, div_eq_mul_inv, show ((k : ℝ) ^ (-(85 : ℝ) / 2))⁻¹ = (k : ℝ) ^ ((85 : ℝ) / 2) by
      rw [← Real.rpow_neg hkpos.le]; norm_num]
    have hp1 : (k : ℝ) ^ ((101 : ℝ) / 50) * ((M : ℝ) / (k : ℝ)) ^ 50 * (k : ℝ) ^ ((85 : ℝ) / 2) ≤
        (M : ℝ) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2) := by
      rw [div_pow]
      have : (k : ℝ) ^ ((101 : ℝ) / 50) / (k : ℝ) ^ (50 : ℕ) * (k : ℝ) ^ ((85 : ℝ) / 2) =
          (k : ℝ) ^ (-(548 : ℝ) / 100) := by
        rw [← Real.rpow_natCast (k : ℝ) 50, ← Real.rpow_sub hkpos, ← Real.rpow_add hkpos]; norm_num
      rw [show (k : ℝ) ^ ((101 : ℝ) / 50) * ((M : ℝ) ^ 50 / (k : ℝ) ^ (50 : ℕ)) * (k : ℝ) ^ ((85 : ℝ) / 2) =
        (M : ℝ) ^ 50 * ((k : ℝ) ^ ((101 : ℝ) / 50) / (k : ℝ) ^ (50 : ℕ) * (k : ℝ) ^ ((85 : ℝ) / 2)) by ring, this]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by positivity)
    have hp2 : (k : ℝ) ^ ((101 : ℝ) / 50) * (k : ℝ) ^ (-(59 : ℝ)) * (k : ℝ) ^ ((85 : ℝ) / 2) ≤
        (k : ℝ) ^ (-(10 : ℝ)) := by
      rw [← Real.rpow_add hkpos, ← Real.rpow_add hkpos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hC_t : 9 * (2 : ℝ) ^ 25 * (5 : ℝ) ^ 25 * C_dec ≤ C_tail - C_dec := by
      rw [hCtail_eq]; nlinarith [hC_dec_pos, show (1 : ℝ) ≤ (2 : ℝ) ^ 25 * (5 : ℝ) ^ 25 by norm_num]
    rw [hCout_eq]
    have hterm1 : (9 * (k : ℝ) ^ ((101 : ℝ) / 50) * (S_c * (2 : ℝ) ^ 50 * B50 * ((M : ℝ) / (k : ℝ)) ^ 50)) *
        ((5 : ℝ) ^ 25 * (k : ℝ) ^ ((85 : ℝ) / 2)) ≤
        S_c * (10 * (5 : ℝ) ^ 25 * (2 : ℝ) ^ 50 * B50 * (M : ℝ) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2)) := by
      have hre : (9 * (k : ℝ) ^ ((101 : ℝ) / 50) * (S_c * (2 : ℝ) ^ 50 * B50 * ((M : ℝ) / (k : ℝ)) ^ 50)) *
          ((5 : ℝ) ^ 25 * (k : ℝ) ^ ((85 : ℝ) / 2)) =
          (S_c * (9 * (5 : ℝ) ^ 25 * (2 : ℝ) ^ 50 * B50)) *
            ((k : ℝ) ^ ((101 : ℝ) / 50) * ((M : ℝ) / (k : ℝ)) ^ 50 * (k : ℝ) ^ ((85 : ℝ) / 2)) := by ring
      rw [hre]
      have h1' := mul_le_mul_of_nonneg_left hp1 (by positivity : 0 ≤ S_c * (9 * (5 : ℝ) ^ 25 * (2 : ℝ) ^ 50 * B50))
      have h9 : 9 * (5 : ℝ) ^ 25 * (2 : ℝ) ^ 50 * B50 ≤ 10 * (5 : ℝ) ^ 25 * (2 : ℝ) ^ 50 * B50 := by
        nlinarith only [hB50_pos, show (0 : ℝ) < (5 : ℝ) ^ 25 * (2 : ℝ) ^ 50 by positivity]
      have h2' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h9 hS_nn)
        (by positivity : 0 ≤ (M : ℝ) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2))
      linarith only [h1', h2']
    have hterm2 : (9 * (k : ℝ) ^ ((101 : ℝ) / 50) * ((2 : ℝ) ^ 25 * (S_c * C_dec * (k : ℝ) ^ (-(59 : ℝ))))) *
        ((5 : ℝ) ^ 25 * (k : ℝ) ^ ((85 : ℝ) / 2)) ≤
        S_c * ((C_tail - C_dec) * (k : ℝ) ^ (-(10 : ℝ))) := by
      have hre : (9 * (k : ℝ) ^ ((101 : ℝ) / 50) * ((2 : ℝ) ^ 25 * (S_c * C_dec * (k : ℝ) ^ (-(59 : ℝ))))) *
          ((5 : ℝ) ^ 25 * (k : ℝ) ^ ((85 : ℝ) / 2)) =
          (S_c * (9 * (2 : ℝ) ^ 25 * (5 : ℝ) ^ 25 * C_dec)) *
            ((k : ℝ) ^ ((101 : ℝ) / 50) * (k : ℝ) ^ (-(59 : ℝ)) * (k : ℝ) ^ ((85 : ℝ) / 2)) := by ring
      rw [hre]
      have h1' := mul_le_mul_of_nonneg_left hp2 (by positivity : 0 ≤ S_c * (9 * (2 : ℝ) ^ 25 * (5 : ℝ) ^ 25 * C_dec))
      have h2' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC_t hS_nn)
        (by positivity : 0 ≤ (k : ℝ) ^ (-(10 : ℝ)))
      linarith only [h1', h2']
    have hdist : 9 * (k : ℝ) ^ ((101 : ℝ) / 50) *
          (S_c * (2 : ℝ) ^ 50 * B50 * ((M : ℝ) / (k : ℝ)) ^ 50 +
           (2 : ℝ) ^ 25 * (S_c * C_dec * (k : ℝ) ^ (-(59 : ℝ)))) *
        ((5 : ℝ) ^ 25 * (k : ℝ) ^ ((85 : ℝ) / 2)) =
        (9 * (k : ℝ) ^ ((101 : ℝ) / 50) * (S_c * (2 : ℝ) ^ 50 * B50 * ((M : ℝ) / (k : ℝ)) ^ 50)) *
          ((5 : ℝ) ^ 25 * (k : ℝ) ^ ((85 : ℝ) / 2)) +
        (9 * (k : ℝ) ^ ((101 : ℝ) / 50) * ((2 : ℝ) ^ 25 * (S_c * C_dec * (k : ℝ) ^ (-(59 : ℝ))))) *
          ((5 : ℝ) ^ 25 * (k : ℝ) ^ ((85 : ℝ) / 2)) := by ring
    rw [mul_assoc, hdist]; linarith only [hterm1, hterm2]
  rw [hsplit_sum θ]
  have ht1 : S_c * C_dec * (k : ℝ) ^ (-(50 : ℝ)) ≤ S_c * C_dec * (k : ℝ) ^ (-(10 : ℝ)) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by positivity)
  exact (abs_add_le _ _).trans (by linarith [hdiv_ub, htail_cos θ, ht1])

lemma hankel_unified_error {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (C_in C_out C_tail : ℝ), 0 < C_in ∧ 0 < C_out ∧ 0 < C_tail ∧
    ∀ (k L M : ℕ), 100 ≤ k → 1 ≤ M → M ≤ k → L ≤ M * k →
    ∀ (c : ℕ → ℝ),
      let S_c : ℝ := ∑ l ∈ Finset.range (L + 1), |c l|
      let h : ℝ → ℝ := fun t => (𝓕 (bumpPsi ε hε) ((t / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ)).re *
        ∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * t)
      let f_val : ℝ → ℝ := fun θ => 4 * Real.pi * (k : ℝ) ^ 2 *
        ∑ l ∈ Finset.range (L + 1), c l * circleAvgPsi ε hε ((l : ℝ) / (k : ℝ)) ((θ * (k : ℝ) : ℝ) : ℂ)
      let K : ℕ := k * Nat.ceil ((k : ℝ) ^ ((1 : ℝ) / 100))
      let θ₀ : ℝ := (k : ℝ) ^ (-(85 : ℝ) / 100)
      Summable (fun m : ℕ => |((2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2))|) ∧
      (∑' m : ℕ, if m ≤ K then 0 else |(2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2)|) ≤
        S_c * C_tail * (k : ℝ) ^ (-(50 : ℝ)) ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) θ₀,
        |(∑' m : ℕ, (2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2) * P m (Real.cos θ)) - f_val θ| ≤
          S_c * (C_in * (k : ℝ) ^ 3 * θ ^ 2 + C_in * ((M : ℝ) ^ 2) * (k : ℝ) ^ ((131 : ℝ) / 100) +
            C_tail * (k : ℝ) ^ (-(50 : ℝ)))) ∧
      (∀ θ ∈ Set.Icc θ₀ Real.pi,
        |(∑' m : ℕ, (2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2) * P m (Real.cos θ))| ≤
          S_c * (C_out * ((M : ℝ) ^ 50) * (k : ℝ) ^ (-(5 : ℝ) / 2) +
            C_tail * (k : ℝ) ^ (-(10 : ℝ)))) := by
  -- Extract uniform Schwartz constants for 𝓕 ψ_ε once and for all (depending ONLY on ε!)
  obtain ⟨C_dec, hC_dec_pos, hg_dec3_all, hg_dec4_all, hg_dec_tail_all⟩ := fourier_bumpPsi_tail_59 ε hε
  obtain ⟨C0, hC0_pos, hC0⟩ := fourier_bumpPsi_decay ε hε 0
  have hderiv_ex : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t, |iteratedDeriv j (fun r : ℝ => (𝓕 (bumpPsi ε hε) (r : ℂ)).re) t| ≤ C :=
    fourier_bumpPsi_deriv_bound ε hε
  let Cd : ℕ → ℝ := fun j => (hderiv_ex j).choose
  have hCd_pos : ∀ j, 0 < Cd j := fun j => (hderiv_ex j).choose_spec.1
  have hCd : ∀ j t, |iteratedDeriv j (fun r : ℝ => (𝓕 (bumpPsi ε hε) (r : ℂ)).re) t| ≤ Cd j :=
    fun j => (hderiv_ex j).choose_spec.2
  let B50 : ℝ := ∑ j ∈ Finset.range 51, Cd j
  have hB50_pos : 0 < B50 := Finset.sum_pos (fun j _ => hCd_pos j) ⟨0, Finset.mem_range.2 (by omega)⟩
  have hB50_ge : ∀ j ≤ 50, Cd j ≤ B50 := fun j hj =>
    Finset.single_le_sum (fun i _ => (hCd_pos i).le) (Finset.mem_range.2 (by omega))
  let C_in : ℝ := max (100 * (C0 + C_dec)) (100 * (B50 + C0))
  let C_out : ℝ := 10 * (5 : ℝ) ^ 25 * (2 : ℝ) ^ 50 * B50
  let C_tail : ℝ := 100 * (2 : ℝ) ^ 25 * (5 : ℝ) ^ 25 * C_dec
  refine ⟨C_in, C_out, C_tail, by positivity, by positivity, by positivity, ?_⟩
  intro k L M hk100 hM1 hMk hLM c S_c h f_val K θ₀
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hS_nn : 0 ≤ S_c := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hL_le_Mk : (L : ℝ) ≤ (M : ℝ) * (k : ℝ) := by exact_mod_cast hLM
  have hk100r : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk100
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  -- Pointwise decay of h(t) for t > 0
  let g_b : ℝ → ℝ := fun r => (𝓕 (bumpPsi ε hε) (r : ℂ)).re
  let jb : ℝ → ℝ := fun t => ∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * t)
  have hjb_bd : ∀ t : ℝ, |jb t| ≤ S_c := fun t => by
    dsimp [jb, S_c]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (besselJ0_abs_le_one _) (abs_nonneg _)).trans_eq (mul_one _)
  have hg_dec3 : ∀ t : ℝ, 0 < t → |g_b (t / (2 * Real.pi * (k : ℝ)))| ≤ C_dec * ((k : ℝ) / t) ^ 3 :=
    fun t ht => hg_dec3_all (k : ℝ) t hkpos ht
  have hg_dec4 : ∀ t : ℝ, 0 < t → |g_b (t / (2 * Real.pi * (k : ℝ)))| ≤ C_dec * ((k : ℝ) / t) ^ 4 :=
    fun t ht => hg_dec4_all (k : ℝ) t hkpos ht
  have hg_dec_tail : ∀ t : ℝ, (k : ℝ) ^ ((101 : ℝ) / 100) ≤ t →
      |g_b (t / (2 * Real.pi * (k : ℝ)))| ≤ C_dec * (k : ℝ) ^ (-(59 : ℝ)) * ((k : ℝ) / t) ^ 3 :=
    fun t ht => hg_dec_tail_all (k : ℝ) t (by linarith) ht
  have hg_bd : ∀ t : ℝ, |g_b (t / (2 * Real.pi * (k : ℝ)))| ≤ C0 := fun t => by
    have := hC0 ((t / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ); simpa [g_b] using this
  have hh_dec3 : ∀ t : ℝ, 0 < t → |h t| ≤ S_c * C_dec * ((k : ℝ) / t) ^ 3 := fun t ht => by
    change |g_b (t / (2 * Real.pi * (k : ℝ))) * jb t| ≤ _
    rw [abs_mul]
    calc |g_b (t / (2 * Real.pi * (k : ℝ)))| * |jb t|
        ≤ (C_dec * ((k : ℝ) / t) ^ 3) * S_c :=
          mul_le_mul (hg_dec3 t ht) (hjb_bd t) (abs_nonneg _) (by positivity)
      _ = S_c * C_dec * ((k : ℝ) / t) ^ 3 := by ring
  have hh_dec_tail : ∀ t : ℝ, (k : ℝ) ^ ((101 : ℝ) / 100) ≤ t →
      |h t| ≤ S_c * C_dec * (k : ℝ) ^ (-(59 : ℝ)) * ((k : ℝ) / t) ^ 3 := fun t ht => by
    change |g_b (t / (2 * Real.pi * (k : ℝ))) * jb t| ≤ _
    rw [abs_mul]
    calc |g_b (t / (2 * Real.pi * (k : ℝ)))| * |jb t|
        ≤ (C_dec * (k : ℝ) ^ (-(59 : ℝ)) * ((k : ℝ) / t) ^ 3) * S_c :=
          mul_le_mul (hg_dec_tail t ht) (hjb_bd t) (abs_nonneg _)
            (mul_nonneg (mul_nonneg hC_dec_pos.le (Real.rpow_nonneg hkpos.le _)) (pow_nonneg (div_nonneg hkpos.le (lt_of_lt_of_le (Real.rpow_pos_of_pos hkpos _) ht).le) 3))
      _ = S_c * C_dec * (k : ℝ) ^ (-(59 : ℝ)) * ((k : ℝ) / t) ^ 3 := by ring
  have hh_bd : ∀ t : ℝ, |h t| ≤ S_c * C0 := fun t => by
    change |g_b (t / (2 * Real.pi * (k : ℝ))) * jb t| ≤ _
    rw [abs_mul]
    calc |g_b (t / (2 * Real.pi * (k : ℝ)))| * |jb t|
        ≤ C0 * S_c := mul_le_mul (hg_bd t) (hjb_bd t) (abs_nonneg _) hC0_pos.le
      _ = S_c * C0 := by ring
  -- Summability of (2m+1) |h(m+1/2)|
  have hs_h : Summable (fun m : ℕ => |(2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2)|) := by
    rw [← summable_nat_add_iff 1]
    have hp2 : Summable (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1) ^ 2) :=
      ((Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2)).comp_injective Nat.succ_injective).congr
        fun m => by dsimp only [Function.comp_def]; push_cast; rfl
    refine (hp2.mul_left (3 * S_c * C_dec * (k : ℝ) ^ 3)).of_nonneg_of_le (fun _ => abs_nonneg _) fun m => ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ((m + 1 : ℕ) : ℝ) + 1)]
    have hden_p : 0 < ((m + 1 : ℕ) : ℝ) + 1 / 2 := by positivity
    have hhd := hh_dec3 (((m + 1 : ℕ) : ℝ) + 1 / 2) hden_p
    have hcmp : (m : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) + 1 / 2 := by push_cast; linarith
    have hpow_le : ((k : ℝ) / (((m + 1 : ℕ) : ℝ) + 1 / 2)) ^ 3 ≤ (k : ℝ) ^ 3 * (1 / ((m : ℝ) + 1) ^ 3) := by
      rw [div_pow, mul_one_div]
      exact div_le_div_of_nonneg_left (pow_nonneg hkpos.le 3) (by positivity) (pow_le_pow_left₀ (by positivity) hcmp 3)
    have h2m : 2 * ((m + 1 : ℕ) : ℝ) + 1 ≤ 3 * ((m : ℝ) + 1) := by push_cast; linarith
    calc (2 * ((m + 1 : ℕ) : ℝ) + 1) * |h (((m + 1 : ℕ) : ℝ) + 1 / 2)|
        ≤ (3 * ((m : ℝ) + 1)) * (S_c * C_dec * ((k : ℝ) ^ 3 * (1 / ((m : ℝ) + 1) ^ 3))) :=
          mul_le_mul h2m (hhd.trans (mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hS_nn hC_dec_pos.le)))
            (abs_nonneg _) (by positivity)
      _ = 3 * S_c * C_dec * (k : ℝ) ^ 3 * (1 / ((m : ℝ) + 1) ^ 2) := by field_simp
  -- K bounds
  have hK_ge : (k : ℝ) ^ ((101 : ℝ) / 100) ≤ (K : ℝ) := by
    dsimp [K]; push_cast
    have := Nat.le_ceil ((k : ℝ) ^ ((1 : ℝ) / 100))
    calc (k : ℝ) ^ ((101 : ℝ) / 100) = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 100) := by
          rw [← Real.rpow_add hkpos]; norm_num
      _ = (k : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 100) := by rw [Real.rpow_one]
      _ ≤ (k : ℝ) * (Nat.ceil ((k : ℝ) ^ ((1 : ℝ) / 100)) : ℝ) := mul_le_mul_of_nonneg_left this hkpos.le
  have hK_le : (K : ℝ) ≤ 2 * (k : ℝ) ^ ((101 : ℝ) / 100) := by
    dsimp [K]; push_cast
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (k : ℝ) ^ ((1 : ℝ) / 100))
    have hge1 : (1 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 100) := Real.one_le_rpow (by linarith) (by norm_num)
    calc (k : ℝ) * (Nat.ceil ((k : ℝ) ^ ((1 : ℝ) / 100)) : ℝ)
        ≤ (k : ℝ) * (2 * (k : ℝ) ^ ((1 : ℝ) / 100)) := mul_le_mul_of_nonneg_left (by linarith) hkpos.le
      _ = 2 * ((k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 100)) := by rw [Real.rpow_one]; ring
      _ = 2 * (k : ℝ) ^ ((101 : ℝ) / 100) := by rw [← Real.rpow_add hkpos]; norm_num
  have hK_gt50 : 50 ≤ K := by
    have : (100 : ℝ) ≤ (K : ℝ) := by
      have : (k : ℝ) ≤ (k : ℝ) ^ ((101 : ℝ) / 100) := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ k) (by norm_num : (1 : ℝ) ≤ 101 / 100)
      linarith
    exact_mod_cast (by linarith : (50 : ℝ) ≤ (K : ℝ))
  -- Tail sum bound for m > K: ∑_{m > K} (2m+1) |h(m+1/2)|
  have htail_sum : ∑' m : ℕ, (if m ≤ K then 0 else |(2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2)|) ≤
      S_c * C_dec * (k : ℝ) ^ (-(50 : ℝ)) := by
    have hp2 : Summable (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1) ^ 2) :=
      ((Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2)).comp_injective Nat.succ_injective).congr
        fun m => by dsimp only [Function.comp_def]; push_cast; rfl
    have hsp2 : ∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 2 := by
      have hbas : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 := by
        have hz := hasSum_zeta_two.tsum_eq
        have hpi2 : Real.pi ^ 2 < 12 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
        linarith
      rw [(Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2)).tsum_eq_zero_add] at hbas
      simpa using hbas
    have hpt : ∀ m : ℕ,
        (if m ≤ K then 0 else |(2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2)|) ≤
        (S_c * C_dec * (k : ℝ) ^ (-(51 : ℝ))) * (1 / ((m : ℝ) + 1) ^ 2) := fun m => by
      split_ifs with hle
      · positivity
      · push Not at hle
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (m : ℝ) + 1)]
        have hmK : (k : ℝ) ^ ((101 : ℝ) / 100) ≤ (m : ℝ) + 1 / 2 :=
          hK_ge.trans (by linarith [show (K : ℝ) < (m : ℝ) by exact_mod_cast hle])
        have hhd := hh_dec_tail ((m : ℝ) + 1 / 2) hmK
        have hm1 : (m : ℝ) + 1 ≤ 2 * ((m : ℝ) + 1 / 2) := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have h3 : ((k : ℝ) / ((m : ℝ) + 1 / 2)) ^ 3 ≤ 8 * (k : ℝ) ^ 3 / ((m : ℝ) + 1) ^ 3 := by
          rw [div_pow]
          have : ((m : ℝ) + 1) ^ 3 ≤ 8 * ((m : ℝ) + 1 / 2) ^ 3 :=
            (pow_le_pow_left₀ (by positivity) hm1 3).trans_eq (by ring)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc (k : ℝ) ^ 3 * ((m : ℝ) + 1) ^ 3
              ≤ (k : ℝ) ^ 3 * (8 * ((m : ℝ) + 1 / 2) ^ 3) := mul_le_mul_of_nonneg_left this (pow_nonneg hkpos.le 3)
            _ = 8 * (k : ℝ) ^ 3 * ((m : ℝ) + 1 / 2) ^ 3 := by ring
        calc (2 * (m : ℝ) + 1) * |h ((m : ℝ) + 1 / 2)|
            ≤ (2 * ((m : ℝ) + 1)) * (S_c * C_dec * (k : ℝ) ^ (-(59 : ℝ)) * (8 * (k : ℝ) ^ 3 / ((m : ℝ) + 1) ^ 3)) :=
              mul_le_mul (by linarith) (hhd.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
                (abs_nonneg _) (by positivity)
          _ = 16 * S_c * C_dec * ((k : ℝ) ^ (-(59 : ℝ)) * (k : ℝ) ^ 3) * (1 / ((m : ℝ) + 1) ^ 2) := by
              field_simp; ring
          _ ≤ S_c * C_dec * (k : ℝ) ^ (-(51 : ℝ)) * (1 / ((m : ℝ) + 1) ^ 2) := by
              have hpow_comb : (16 : ℝ) * ((k : ℝ) ^ (-(59 : ℝ)) * (k : ℝ) ^ 3) ≤ (k : ℝ) ^ (-(51 : ℝ)) := by
                have heq : (k : ℝ) ^ (-(59 : ℝ)) * (k : ℝ) ^ 3 = (k : ℝ) ^ (-(56 : ℝ)) := by
                  rw [← Real.rpow_natCast (k : ℝ) 3, ← Real.rpow_add hkpos]; norm_num
                rw [heq]
                have hk5 : (16 : ℝ) ≤ (k : ℝ) ^ (5 : ℝ) :=
                  calc (16 : ℝ) ≤ (k : ℝ) := by linarith
                    _ = (k : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
                    _ ≤ (k : ℝ) ^ (5 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
                calc (16 : ℝ) * (k : ℝ) ^ (-(56 : ℝ))
                    ≤ (k : ℝ) ^ (5 : ℝ) * (k : ℝ) ^ (-(56 : ℝ)) := mul_le_mul_of_nonneg_right hk5 (Real.rpow_nonneg hkpos.le _)
                  _ = (k : ℝ) ^ (-(51 : ℝ)) := by rw [← Real.rpow_add hkpos]; norm_num
              have hnn : 0 ≤ S_c * C_dec * (1 / ((m : ℝ) + 1) ^ 2) := by positivity
              calc 16 * S_c * C_dec * ((k : ℝ) ^ (-(59 : ℝ)) * (k : ℝ) ^ 3) * (1 / ((m : ℝ) + 1) ^ 2)
                  = (16 * ((k : ℝ) ^ (-(59 : ℝ)) * (k : ℝ) ^ 3)) * (S_c * C_dec * (1 / ((m : ℝ) + 1) ^ 2)) := by ring
                _ ≤ (k : ℝ) ^ (-(51 : ℝ)) * (S_c * C_dec * (1 / ((m : ℝ) + 1) ^ 2)) := mul_le_mul_of_nonneg_right hpow_comb hnn
                _ = S_c * C_dec * (k : ℝ) ^ (-(51 : ℝ)) * (1 / ((m : ℝ) + 1) ^ 2) := by ring
    have hsum_le : ∑' m : ℕ, (if m ≤ K then 0 else |(2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2)|) ≤
        (S_c * C_dec * (k : ℝ) ^ (-(51 : ℝ))) * 2 := by
      refine Summable.tsum_le_tsum hpt
        ((hp2.mul_left _).of_nonneg_of_le (fun m => by split_ifs <;> positivity) hpt) (hp2.mul_left _) |>.trans ?_
      rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hsp2 (by positivity)
    refine hsum_le.trans ?_
    have : 2 * (k : ℝ) ^ (-(51 : ℝ)) ≤ (k : ℝ) ^ (-(50 : ℝ)) := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
      calc 2 * (k : ℝ) ^ (-(51 : ℝ)) ≤ (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (-(51 : ℝ)) := by gcongr
        _ = (k : ℝ) ^ (-(50 : ℝ)) := by rw [← Real.rpow_add hkpos]; norm_num
    calc (S_c * C_dec * (k : ℝ) ^ (-(51 : ℝ))) * 2
        = (S_c * C_dec) * (2 * (k : ℝ) ^ (-(51 : ℝ))) := by ring
      _ ≤ (S_c * C_dec) * (k : ℝ) ^ (-(50 : ℝ)) := mul_le_mul_of_nonneg_left this (mul_nonneg hS_nn hC_dec_pos.le)
      _ = S_c * C_dec * (k : ℝ) ^ (-(50 : ℝ)) := by ring
  -- Smoothness and uniform 2R-derivative bound of h (for R = 25 and for R = 1!)
  have hg_b_smooth : ContDiff ℝ (⊤ : ℕ∞) g_b :=
    Complex.reCLM.contDiff.comp (((𝓕 (bumpPsi ε hε)).smooth ⊤).comp Complex.ofRealCLM.contDiff)
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => g_b (t / (2 * Real.pi * (k : ℝ)))) :=
    hg_b_smooth.comp (contDiff_id.div_const _)
  have hjb_smooth : ContDiff ℝ (⊤ : ℕ∞) jb := by
    dsimp [jb]
    refine ContDiff.sum fun l _ => contDiff_const.mul (besselJ0_contDiff.comp (contDiff_const.mul contDiff_id))
  have hh_smooth : ContDiff ℝ (⊤ : ℕ∞) h := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => g_b (t / (2 * Real.pi * (k : ℝ))) * jb t)
    exact hg_smooth.mul hjb_smooth
  have hh_even : ∀ t : ℝ, h (-t) = h t := fun t => by
    dsimp [h, g_b, jb]
    have h1e : 𝓕 (bumpPsi ε hε) (((-t) / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ) =
        𝓕 (bumpPsi ε hε) ((t / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ) :=
      fourier_bumpPsi_radial ε hε (by
        rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, neg_div, abs_neg])
    rw [show (𝓕 (bumpPsi ε hε) (((-t) / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ)).re =
        (𝓕 (bumpPsi ε hε) ((t / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ)).re from congrArg Complex.re h1e]
    exact congrArg ((𝓕 (bumpPsi ε hε) ((t / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ)).re * ·)
      (Finset.sum_congr rfl fun l _ => by rw [mul_neg, besselJ0_neg])
  have hh_deriv_le : ∀ j : ℕ, j ≤ 50 → ∀ t : ℝ,
      |iteratedDeriv j h t| ≤ S_c * (2 : ℝ) ^ j * B50 * (((M : ℝ) / (k : ℝ)) ^ j) := by
    intro j hj t
    have hg_it : ∀ s ≤ j, ∀ x : ℝ,
        |iteratedDeriv s (fun y : ℝ => g_b (y / (2 * Real.pi * (k : ℝ)))) x| ≤ B50 * ((M : ℝ) / (k : ℝ)) ^ s := by
      intro s hs x
      have hsc := iteratedDeriv_comp_const_mul (n := s) (hg_b_smooth.of_le (by simp)) (1 / (2 * Real.pi * (k : ℝ)))
      have heq : (fun y : ℝ => g_b (y / (2 * Real.pi * (k : ℝ)))) = fun y => g_b ((1 / (2 * Real.pi * (k : ℝ))) * y) := by
        ext y; ring
      rw [heq, hsc, abs_mul, abs_pow, abs_of_nonneg (by positivity)]
      have hrat : 1 / (2 * Real.pi * (k : ℝ)) ≤ (M : ℝ) / (k : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hkpos]
        have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
        nlinarith
      rw [mul_comm B50]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hrat s)
        ((hCd s _).trans (hB50_ge s (by omega))) (abs_nonneg _) (by positivity)
    have hjb_it : ∀ s ≤ j, ∀ x : ℝ, |iteratedDeriv s jb x| ≤ S_c * ((M : ℝ) / (k : ℝ)) ^ s := by
      intro s _ x
      dsimp [jb]
      have hsum_d : ∀ (r : ℕ), iteratedDeriv s (fun y => ∑ l ∈ Finset.range r, c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * y)) x =
          ∑ l ∈ Finset.range r, iteratedDeriv s (fun y => c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * y)) x := by
        intro r; induction r with
        | zero => simp
        | succ r ihr =>
          have hadd_f : (fun y => ∑ l ∈ Finset.range (r + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * y)) =
              fun y => (∑ l ∈ Finset.range r, c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * y)) +
                c r * besselJ0 ((r : ℝ) / (k : ℝ) ^ 2 * y) :=
            funext fun y => Finset.sum_range_succ _ r
          have hf1 : ContDiffAt ℝ (s : ℕ∞) (fun y => ∑ l ∈ Finset.range r, c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * y)) x :=
            (ContDiff.sum fun l _ => contDiff_const.mul (besselJ0_contDiff.comp (contDiff_const.mul contDiff_id))).contDiffAt.of_le (by simp)
          have hf2 : ContDiffAt ℝ (s : ℕ∞) (fun y => c r * besselJ0 ((r : ℝ) / (k : ℝ) ^ 2 * y)) x :=
            (contDiff_const.mul (besselJ0_contDiff.comp (contDiff_const.mul contDiff_id))).contDiffAt.of_le (by simp)
          rw [hadd_f, iteratedDeriv_fun_add hf1 hf2, ihr, Finset.sum_range_succ]
      rw [hsum_d (L + 1)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ l ∈ Finset.range (L + 1), |iteratedDeriv s (fun y => c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * y)) x|
          ≤ ∑ l ∈ Finset.range (L + 1), |c l| * ((M : ℝ) / (k : ℝ)) ^ s := by
            refine Finset.sum_le_sum fun l hl => ?_
            have hcd_j : ContDiff ℝ (s : ℕ∞) (fun y : ℝ => besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * y)) :=
              (besselJ0_contDiff.comp (contDiff_const.mul contDiff_id)).of_le (by simp)
            rw [iteratedDeriv_const_mul (c l) hcd_j.contDiffAt, abs_mul,
              iteratedDeriv_comp_const_mul (n := s) (besselJ0_contDiff.of_le (by simp)) ((l : ℝ) / (k : ℝ) ^ 2),
              abs_mul, abs_pow, abs_of_nonneg (show 0 ≤ (l : ℝ) / (k : ℝ) ^ 2 by positivity)]
            have hlM : (l : ℝ) / (k : ℝ) ^ 2 ≤ (M : ℝ) / (k : ℝ) := by
              have hl_le : (l : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
              rw [div_le_div_iff₀ (by positivity) hkpos]; nlinarith
            have h1b := pow_le_pow_left₀ (by positivity) hlM s
            have h2b := besselJ0_iteratedDeriv_abs_le_one s ((l : ℝ) / (k : ℝ) ^ 2 * x)
            calc |c l| * (((l : ℝ) / (k : ℝ) ^ 2) ^ s * |iteratedDeriv s besselJ0 _|)
                ≤ |c l| * (((M : ℝ) / (k : ℝ)) ^ s * 1) := by gcongr
              _ = |c l| * ((M : ℝ) / (k : ℝ)) ^ s := by ring
        _ = S_c * ((M : ℝ) / (k : ℝ)) ^ s := by rw [← Finset.sum_mul]
    have hleib := iteratedDeriv_mul (x := t) (n := j) (hg_smooth.contDiffAt.of_le (by simp))
      (hjb_smooth.contDiffAt.of_le (by simp))
    rw [show h = (fun y => g_b (y / (2 * Real.pi * (k : ℝ)))) * jb from rfl, hleib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ Finset.range (j + 1),
            |(j.choose i : ℝ) * iteratedDeriv i (fun y => g_b (y / (2 * Real.pi * (k : ℝ)))) t *
              iteratedDeriv (j - i) jb t|
        ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (B50 * ((M : ℝ) / (k : ℝ)) ^ i) *
            (S_c * ((M : ℝ) / (k : ℝ)) ^ (j - i)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi_le : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have h1b := hg_it i hi_le t
          have h2b := hjb_it (j - i) (Nat.sub_le j i) t
          have hnn : 0 ≤ (j.choose i : ℝ) := Nat.cast_nonneg _
          gcongr
      _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (S_c * B50 * ((M : ℝ) / (k : ℝ)) ^ j) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi => ?_
          have hi_le : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          calc (j.choose i : ℝ) * (B50 * ((M : ℝ) / (k : ℝ)) ^ i) * (S_c * ((M : ℝ) / (k : ℝ)) ^ (j - i))
              = (j.choose i : ℝ) * (S_c * B50 * (((M : ℝ) / (k : ℝ)) ^ i * ((M : ℝ) / (k : ℝ)) ^ (j - i))) := by ring
            _ = (j.choose i : ℝ) * (S_c * B50 * ((M : ℝ) / (k : ℝ)) ^ j) := by
                rw [← pow_add, show i + (j - i) = j by omega]
      _ = S_c * (2 : ℝ) ^ j * B50 * (((M : ℝ) / (k : ℝ)) ^ j) := by
          have hch : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = (2 : ℝ) ^ j := by
            exact_mod_cast Nat.sum_range_choose j
          rw [hch]; ring
  -- Helper: bound (2m+1) * h(m+1/2) for m > K via exact tail
  have hs_hP : ∀ θ : ℝ, Summable (fun m : ℕ => (2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2) * P m (Real.cos θ)) :=
    fun θ => (hs_h.of_norm_bounded fun m => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (leg_abs_le_one h0 h1 hrec m ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
        (abs_nonneg _)).trans_eq (mul_one _))
  have htail_cos : ∀ θ : ℝ,
      |∑' m : ℕ, (if m ≤ K then 0 else (2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2) * P m (Real.cos θ))| ≤
      S_c * C_dec * (k : ℝ) ^ (-(50 : ℝ)) := fun θ => by
    have hst : Summable (fun m : ℕ => if m ≤ K then 0 else |(2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2)|) := by
      refine hs_h.of_nonneg_of_le (fun m => by split_ifs <;> positivity) fun m => by split_ifs <;> [exact abs_nonneg _; exact le_refl _]
    have hbd_pt : ∀ m : ℕ, ‖if m ≤ K then (0 : ℝ) else (2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2) * P m (Real.cos θ)‖ ≤
        if m ≤ K then 0 else |(2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2)| := fun m => by
      split_ifs
      · simp
      · rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_left (leg_abs_le_one h0 h1 hrec m ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
          (abs_nonneg _)).trans_eq (mul_one _)
    have hs_orig : Summable (fun m : ℕ => if m ≤ K then (0 : ℝ) else (2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2) * P m (Real.cos θ)) :=
      hst.of_norm_bounded hbd_pt
    exact (norm_tsum_le_tsum_norm hs_orig.norm).trans
      ((Summable.tsum_le_tsum hbd_pt hs_orig.norm hst).trans htail_sum)
  have hsplit_sum : ∀ θ : ℝ,
      ∑' m : ℕ, (2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2) * P m (Real.cos θ) =
      (∑ m ∈ Finset.range (K + 1), (2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2) * P m (Real.cos θ)) +
      (∑' m : ℕ, if m ≤ K then 0 else (2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2) * P m (Real.cos θ)) := fun θ => by
    have h1s : Summable (fun m : ℕ => if m ≤ K then (2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2) * P m (Real.cos θ) else 0) :=
      summable_of_ne_finset_zero (s := Finset.range (K + 1)) fun m hm => by
        simp [show ¬ m ≤ K by simp only [Finset.mem_range, not_lt] at hm; omega]
    have h2s : Summable (fun m : ℕ => if m ≤ K then 0 else (2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2) * P m (Real.cos θ)) :=
      (hs_hP θ).norm.of_norm_bounded fun m => by
        split_ifs
        · simp only [norm_zero]; exact norm_nonneg _
        · exact le_refl _
    have hadd : (fun m : ℕ => (2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2) * P m (Real.cos θ)) =
        fun m => (if m ≤ K then (2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2) * P m (Real.cos θ) else 0) +
          (if m ≤ K then 0 else (2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2) * P m (Real.cos θ)) := by
      ext m; split_ifs <;> ring
    rw [hadd, h1s.tsum_add h2s, tsum_eq_sum (s := Finset.range (K + 1)) fun m hm => by
      simp [show ¬ m ≤ K by simp only [Finset.mem_range, not_lt] at hm; omega]]
    congr 1; exact Finset.sum_congr rfl fun m hm => by
      simp [Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)]
  -- 1 - cos θ ≥ θ^2 / 5 for θ ∈ [0, π]
  have h1mcos_lb : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, θ ^ 2 / 5 ≤ 1 - Real.cos θ := fun θ hθ => by
    have hsin_lb : (2 / Real.pi) * (θ / 2) ≤ Real.sin (θ / 2) :=
      Real.mul_le_sin (by linarith [hθ.1]) (by linarith [hθ.2])
    have heq : 1 - Real.cos θ = 2 * (Real.sin (θ / 2)) ^ 2 := by
      have hc := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at hc
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      linarith only [hc, hsc]
    have hpi2 : Real.pi ^ 2 ≤ 10 := by nlinarith only [Real.pi_lt_d2, Real.pi_pos]
    rw [heq]
    have hsq : ((2 / Real.pi) * (θ / 2)) ^ 2 ≤ (Real.sin (θ / 2)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith only [hθ.1])) hsin_lb 2
    have hfrac : θ ^ 2 / 5 ≤ 2 * ((2 / Real.pi) * (θ / 2)) ^ 2 := by
      have : 2 * ((2 / Real.pi) * (θ / 2)) ^ 2 = 2 * θ ^ 2 / Real.pi ^ 2 := by field_simp
      rw [this, div_le_div_iff₀ (by norm_num) (pow_pos Real.pi_pos 2)]
      nlinarith only [hpi2, sq_nonneg θ]
    linarith only [hsq, hfrac]
  refine ⟨hs_h, htail_sum.trans (by
    have hct : C_dec ≤ C_tail := by
      dsimp [C_tail]
      nlinarith only [hC_dec_pos, show (1 : ℝ) ≤ (2 : ℝ) ^ 25 * (5 : ℝ) ^ 25 by norm_num]
    have hnn : 0 ≤ S_c * (k : ℝ) ^ (-(50 : ℝ)) := mul_nonneg hS_nn (Real.rpow_nonneg hkpos.le _)
    calc S_c * C_dec * (k : ℝ) ^ (-(50 : ℝ)) = C_dec * (S_c * (k : ℝ) ^ (-(50 : ℝ))) := by ring
      _ ≤ C_tail * (S_c * (k : ℝ) ^ (-(50 : ℝ))) := mul_le_mul_of_nonneg_right hct hnn
      _ = S_c * C_tail * (k : ℝ) ^ (-(50 : ℝ)) := by ring),
    hankel_inner_bound h0 h1 hrec ε hε hC0_pos hC_dec_pos hB50_pos (le_max_left _ _) (le_max_right _ _)
      (by dsimp [C_tail]; nlinarith only [hC_dec_pos]) hk100 hM1 hMk hLM c
      hjb_bd hg_bd hg_dec3 hg_dec4 hh_bd hh_dec3 hh_dec_tail hg_smooth hh_smooth hh_deriv_le
      hK_ge hK_le htail_cos hsplit_sum,
    hankel_outer_bound h0 h1 hrec ε hε hC_dec_pos hB50_pos rfl rfl hk100 c
      hh_dec_tail hh_smooth hh_even hh_deriv_le hK_ge hK_le h1mcos_lb htail_cos hsplit_sum⟩

end GeoDCP
