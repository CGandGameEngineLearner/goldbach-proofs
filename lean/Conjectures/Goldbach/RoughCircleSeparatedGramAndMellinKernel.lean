import Mathlib

open scoped BigOperators
open MeasureTheory Set Filter Topology

namespace RoughCircleSeparatedGramAndMellinKernelAux

private noncomputable def circDist (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)

private lemma sin_pi_ge_two_circDist (θ : ℝ) :
    2 * circDist θ ≤ Real.sin (Real.pi * Int.fract θ) := by
  set x := Int.fract θ
  have hx0 : 0 ≤ x := Int.fract_nonneg θ
  have hx1 : x < 1 := Int.fract_lt_one θ
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases le_total x (1 / 2) with hx | hx
  · have h1 : 2 / Real.pi * (Real.pi * x) ≤ Real.sin (Real.pi * x) :=
      Real.mul_le_sin (by positivity) (by nlinarith)
    have h2 : 2 / Real.pi * (Real.pi * x) = 2 * x := by
      field_simp [hpi.ne']
    rw [h2] at h1
    have h3 : circDist θ ≤ x := min_le_left _ _
    linarith
  · set t := 1 - x
    have ht0 : 0 ≤ t := by linarith
    have ht1 : t ≤ 1 / 2 := by linarith
    have hsin : Real.sin (Real.pi * x) = Real.sin (Real.pi * t) := by
      have : Real.pi * x = Real.pi - Real.pi * t := by ring
      rw [this, Real.sin_pi_sub]
    rw [hsin]
    have h1 : 2 / Real.pi * (Real.pi * t) ≤ Real.sin (Real.pi * t) :=
      Real.mul_le_sin (by positivity) (by nlinarith)
    have h2 : 2 / Real.pi * (Real.pi * t) = 2 * t := by
      field_simp [hpi.ne']
    rw [h2] at h1
    have h3 : circDist θ ≤ t := min_le_right _ _
    linarith

private lemma norm_exp_two_pi_I_sub_one (θ : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * θ) - 1‖ =
      2 * Real.sin (Real.pi * Int.fract θ) := by
  set x := Int.fract θ
  have hx0 : 0 ≤ x := Int.fract_nonneg θ
  have hx1 : x ≤ 1 := le_of_lt (Int.fract_lt_one θ)
  have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * θ) =
      Complex.exp (2 * Real.pi * Complex.I * x) := by
    have hθ : (θ : ℂ) = (⌊θ⌋ : ℤ) + (x : ℂ) := by
      exact_mod_cast (Int.floor_add_fract θ).symm
    rw [hθ]
    have harg : 2 * ↑Real.pi * Complex.I * (↑⌊θ⌋ + ↑x) =
        2 * ↑Real.pi * Complex.I * ↑x + (⌊θ⌋ : ℤ) * (2 * ↑Real.pi * Complex.I) := by
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp_eq]
  set w := Complex.exp (↑(Real.pi * x) * Complex.I)
  have hfac : Complex.exp (2 * ↑Real.pi * Complex.I * ↑x) - 1 =
      w * (w - Complex.exp (-(↑(Real.pi * x) * Complex.I))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : ↑(Real.pi * x) * Complex.I + ↑(Real.pi * x) * Complex.I =
        2 * ↑Real.pi * Complex.I * ↑x := by
      push_cast
      ring
    have h2 : ↑(Real.pi * x) * Complex.I + -(↑(Real.pi * x) * Complex.I) = 0 := by ring
    rw [h1, h2, Complex.exp_zero]
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hdiff : w - Complex.exp (-(↑(Real.pi * x) * Complex.I)) =
      (2 : ℂ) * (Real.sin (Real.pi * x) : ℂ) * Complex.I := by
    dsimp only [w]
    rw [Complex.exp_mul_I, show -(↑(Real.pi * x) * Complex.I) = ↑(-(Real.pi * x)) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hdiff, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real]
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi * x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  rw [Real.norm_eq_abs, abs_of_nonneg hsin_nonneg]

private lemma part1 (N1 : ℕ) (δ θ : ℝ) (_hN1 : 1 ≤ N1) (hδ0 : 0 < δ)
    (_hδhalf : δ ≤ 1 / 2) (hδθ : δ ≤ circDist θ) :
    ‖∑ n ∈ Finset.range N1, Complex.exp (2 * Real.pi * Complex.I * (n : ℝ) * θ)‖ ≤
      1 / (2 * δ) := by
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * θ)
  have hsum : (∑ n ∈ Finset.range N1, Complex.exp (2 * Real.pi * Complex.I * (n : ℝ) * θ)) =
      ∑ n ∈ Finset.range N1, z ^ n := by
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hsum]
  have hden_ge : 4 * δ ≤ ‖z - 1‖ := by
    rw [norm_exp_two_pi_I_sub_one]
    linarith [sin_pi_ge_two_circDist θ]
  have hden_pos : 0 < ‖z - 1‖ := lt_of_lt_of_le (by linarith) hden_ge
  have hz_ne : z ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hden_pos
    exact lt_irrefl 0 hden_pos
  rw [geom_sum_eq hz_ne N1, norm_div]
  have hz_norm : ‖z‖ = 1 := by
    dsimp only [z]
    have : (2 * ↑Real.pi * Complex.I * ↑θ : ℂ) = ↑(2 * Real.pi * θ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hnum : ‖z ^ N1 - 1‖ ≤ 2 := by
    calc ‖z ^ N1 - 1‖ ≤ ‖z ^ N1‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ ^ N1 + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [hz_norm, one_pow]; norm_num
  calc ‖z ^ N1 - 1‖ / ‖z - 1‖ ≤ 2 / (4 * δ) := by
        exact div_le_div₀ (by norm_num) hnum (by linarith) hden_ge
    _ = 1 / (2 * δ) := by ring

private lemma part2 (K Q N1 : ℕ) (η : Fin K → ℝ)
    (hQ : 1 ≤ Q) (hN1 : 1 ≤ N1) (hKQ : K ≤ Q ^ 2)
    (hsep : ∀ i j : Fin K, i ≠ j → 1 / ((Q : ℝ) ^ 2) ≤ circDist (η i - η j)) :
    let G : Fin K → Fin K → ℂ := fun i j =>
      (1 / (N1 : ℂ)) * ∑ n ∈ Finset.range N1,
        Complex.exp (2 * Real.pi * Complex.I * (n : ℝ) * (η i - η j));
    ∀ i : Fin K, (∑ j : Fin K, ‖G i j‖) ≤ 1 + (Q : ℝ) ^ 4 / (2 * (N1 : ℝ)) := by
  intro G i
  have hN1_pos : (0 : ℝ) < (N1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiag : ‖G i i‖ = 1 := by
    dsimp only [G]
    simp only [sub_self, mul_zero, Complex.exp_zero,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hN1_ne : (N1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [one_div, inv_mul_cancel₀ hN1_ne, norm_one]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag]
  rcases eq_or_lt_of_le hQ with rfl | hQ2
  · have hK1 : K ≤ 1 := by simpa using hKQ
    have hempty : (Finset.univ.erase i : Finset (Fin K)) = ∅ := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false,
        not_not]
      exact Fin.ext (by omega)
    rw [hempty, Finset.sum_empty]
    have : 0 ≤ ((1 : ℕ) : ℝ) ^ 4 / (2 * (N1 : ℝ)) := by positivity
    linarith
  · have hQ_ge2 : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
    set δ : ℝ := 1 / ((Q : ℝ) ^ 2)
    have hδ0 : 0 < δ := by positivity
    have hδhalf : δ ≤ 1 / 2 := by
      dsimp only [δ]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hoff : ∀ j ∈ Finset.univ.erase i, ‖G i j‖ ≤ (Q : ℝ) ^ 2 / (2 * (N1 : ℝ)) := by
      intro j hj
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      dsimp only [G]
      rw [norm_mul, one_div, norm_inv, Complex.norm_natCast]
      have hbound := part1 N1 δ (η i - η j) hN1 hδ0 hδhalf (hsep i j hij)
      simp only [Complex.ofReal_sub] at hbound
      calc (N1 : ℝ)⁻¹ * ‖∑ n ∈ Finset.range N1,
              Complex.exp (2 * Real.pi * Complex.I * (n : ℝ) * (η i - η j))‖
          ≤ (N1 : ℝ)⁻¹ * (1 / (2 * δ)) := by
            gcongr
        _ = (Q : ℝ) ^ 2 / (2 * (N1 : ℝ)) := by
            dsimp only [δ]
            field_simp [hN1_pos.ne', hQ_pos.ne']
    have hsum_off : ∑ j ∈ Finset.univ.erase i, ‖G i j‖ ≤ (Q : ℝ) ^ 4 / (2 * (N1 : ℝ)) := by
      calc ∑ j ∈ Finset.univ.erase i, ‖G i j‖
          ≤ ∑ _j ∈ Finset.univ.erase i, ((Q : ℝ) ^ 2 / (2 * (N1 : ℝ))) :=
            Finset.sum_le_sum hoff
        _ = ((Finset.univ.erase i).card : ℝ) * ((Q : ℝ) ^ 2 / (2 * (N1 : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((Q ^ 2 : ℕ) : ℝ) * ((Q : ℝ) ^ 2 / (2 * (N1 : ℝ))) := by
            gcongr
            exact_mod_cast (Finset.card_erase_le.trans (by simpa using hKQ))
        _ = (Q : ℝ) ^ 4 / (2 * (N1 : ℝ)) := by
            push_cast
            ring
    linarith

private lemma hasDerivAt_ofReal_cpow_div {w : ℂ} (hw : w ≠ 0) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u : ℝ => (u : ℂ) ^ w / w) ((x : ℂ) ^ (w - 1)) x := by
  have hmem : (x : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hx
  have h1 : HasDerivAt (fun z : ℂ => z ^ w) (w * (x : ℂ) ^ (w - 1)) (x : ℂ) :=
    (Complex.hasStrictDerivAt_cpow_const hmem).hasDerivAt
  have h2 : HasDerivAt (fun u : ℝ => (u : ℂ) ^ w) (w * (x : ℂ) ^ (w - 1)) x :=
    h1.comp_ofReal
  have h3 : HasDerivAt (fun u : ℝ => (u : ℂ) ^ w / w) (w * (x : ℂ) ^ (w - 1) / w) x :=
    h2.div_const w
  simpa [mul_div_cancel_left₀ _ hw] using h3

private lemma part3 (s : ℂ) (hs : 0 < s.re) :
    (∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) * (u : ℂ) ^ (s - 1)) = 1 / (s * (s + 1)) := by
  have hs_ne : s ≠ 0 := fun h => by simp [h] at hs
  have hs1_re : 0 < (s + 1).re := by simp; linarith
  have hs1_ne : s + 1 ≠ 0 := fun h => by
    have : (s + 1).re = 0 := by rw [h]; simp
    linarith
  let F : ℝ → ℂ := fun u => (u : ℂ) ^ s / s - (u : ℂ) ^ (s + 1) / (s + 1)
  let f : ℝ → ℂ := fun u => ((1 - u : ℝ) : ℂ) * (u : ℂ) ^ (s - 1)
  have hF_cont : ContinuousOn F (Icc 0 1) := by
    exact ((Complex.continuous_ofReal_cpow_const hs).continuousOn.div_const s).sub
      ((Complex.continuous_ofReal_cpow_const hs1_re).continuousOn.div_const (s + 1))
  have hF_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (f x) x := by
    intro x hx
    have h1 := hasDerivAt_ofReal_cpow_div hs_ne hx.1
    have h2 := hasDerivAt_ofReal_cpow_div hs1_ne hx.1
    have hsub := h1.sub h2
    have heq : (x : ℂ) ^ (s - 1) - (x : ℂ) ^ (s + 1 - 1) = f x := by
      dsimp only [f]
      have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
      have hpow : (x : ℂ) ^ (s + 1 - 1) = (x : ℂ) * (x : ℂ) ^ (s - 1) := by
        have : s + 1 - 1 = 1 + (s - 1) := by ring
        rw [this, Complex.cpow_add _ _ hx_ne, Complex.cpow_one]
      rw [hpow]
      push_cast
      ring
    rwa [heq] at hsub
  have hf_int : IntervalIntegrable f volume 0 1 := by
    have hg : IntervalIntegrable (fun u : ℝ => u ^ (s.re - 1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hmeas : AEStronglyMeasurable f (volume.restrict (uIoc 0 1)) := by
      have hcont : ContinuousOn f (Ioc (0 : ℝ) 1) := by
        refine ContinuousOn.mul ?_ ?_
        · exact (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn
        · intro u hu
          exact (Complex.continuousAt_ofReal_cpow_const u (s - 1) (Or.inr hu.1.ne')).continuousWithinAt
      rw [Set.uIoc_of_le zero_le_one]
      exact hcont.aestronglyMeasurable measurableSet_Ioc
    refine hg.mono_fun' hmeas ?_
    change ∀ᵐ u ∂volume.restrict (uIoc 0 1), ‖f u‖ ≤ u ^ (s.re - 1)
    rw [ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun u hu => ?_
    rw [Set.uIoc_of_le zero_le_one] at hu
    dsimp only [f]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hu.2]),
      Complex.norm_cpow_eq_rpow_re_of_pos hu.1 (s - 1)]
    have hre : (s - 1).re = s.re - 1 := by simp
    rw [hre]
    have hpow_nn : 0 ≤ u ^ (s.re - 1) := Real.rpow_nonneg hu.1.le _
    nlinarith [hu.1]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont hF_deriv hf_int
  rw [hint]
  dsimp only [F]
  rw [Complex.ofReal_one, Complex.one_cpow, Complex.one_cpow, Complex.ofReal_zero,
    Complex.zero_cpow hs_ne, Complex.zero_cpow hs1_ne, zero_div, zero_div, sub_self, sub_zero]
  field_simp [hs_ne, hs1_ne]
  ring

private lemma nat_tri_step (r : ℕ) :
    r + r * (r - 1) / 2 = (r + 1) * r / 2 := by
  have heven : 2 ∣ r * (r - 1) := by
    rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · have : 2 * k + 1 - 1 = 2 * k := by omega
      rw [this]
      exact ⟨(2 * k + 1) * k, by ring⟩
  have hmul : 2 * (r + r * (r - 1) / 2) = (r + 1) * r := by
    rw [mul_add, Nat.mul_div_cancel' heven]
    cases r with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring
  omega

private lemma part4 (C u : ℝ) (m : ℕ → ℝ)
    (hC : 0 ≤ C) (_hu : 0 ≤ u) (_hm : ∀ k : ℕ, 0 ≤ m k) (hm0 : m 0 = 1)
    (hstep : ∀ k : ℕ, m (k + 1) ≤ C * (2 : ℝ) ^ ((k : ℝ) * u) * (4 : ℝ) ^ u * m k) :
    ∀ r : ℕ, m r ≤ C ^ r * (2 : ℝ) ^ (u * ((r * (r - 1) / 2 : ℕ) : ℝ)) *
      (4 : ℝ) ^ ((r : ℝ) * u) := by
  intro r
  induction r with
  | zero =>
    simp [hm0]
  | succ r ih =>
    have hfac_nn : 0 ≤ C * (2 : ℝ) ^ ((r : ℝ) * u) * (4 : ℝ) ^ u := by positivity
    calc m (r + 1)
        ≤ C * (2 : ℝ) ^ ((r : ℝ) * u) * (4 : ℝ) ^ u * m r := hstep r
      _ ≤ C * (2 : ℝ) ^ ((r : ℝ) * u) * (4 : ℝ) ^ u *
            (C ^ r * (2 : ℝ) ^ (u * ((r * (r - 1) / 2 : ℕ) : ℝ)) *
              (4 : ℝ) ^ ((r : ℝ) * u)) :=
          mul_le_mul_of_nonneg_left ih hfac_nn
      _ = (C * C ^ r) *
            ((2 : ℝ) ^ ((r : ℝ) * u) * (2 : ℝ) ^ (u * ((r * (r - 1) / 2 : ℕ) : ℝ))) *
            ((4 : ℝ) ^ u * (4 : ℝ) ^ ((r : ℝ) * u)) := by ring
      _ = C ^ (r + 1) *
            (2 : ℝ) ^ (u * (((r + 1) * (r + 1 - 1) / 2 : ℕ) : ℝ)) *
            (4 : ℝ) ^ (((r + 1 : ℕ) : ℝ) * u) := by
          rw [← pow_succ', ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
          congr 2
          · have htri : ((r + r * (r - 1) / 2 : ℕ) : ℝ) = (((r + 1) * r / 2 : ℕ) : ℝ) := by
              exact_mod_cast nat_tri_step r
            simp only [Nat.add_sub_cancel]
            rw [← htri, Nat.cast_add]
            ring
          · push_cast
            ring

end RoughCircleSeparatedGramAndMellinKernelAux

theorem Conjectures.Goldbach.RoughCircleSeparatedGramAndMellinKernel : (by
  classical
  exact
    (let circDist : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x);
      (∀ (N1 : ℕ) (δ θ : ℝ), 1 ≤ N1 → 0 < δ → δ ≤ 1 / 2 → δ ≤ circDist θ →
        ‖∑ n ∈ Finset.range N1, Complex.exp (2 * Real.pi * Complex.I * (n : ℝ) * θ)‖ ≤ 1 / (2 * δ)) ∧
      (∀ (K Q N1 : ℕ) (η : Fin K → ℝ),
        1 ≤ Q → 1 ≤ N1 → K ≤ Q ^ 2 →
        (∀ i j : Fin K, i ≠ j → 1 / ((Q : ℝ) ^ 2) ≤ circDist (η i - η j)) →
        let G : Fin K → Fin K → ℂ := fun i j =>
          (1 / (N1 : ℂ)) * ∑ n ∈ Finset.range N1,
            Complex.exp (2 * Real.pi * Complex.I * (n : ℝ) * (η i - η j));
        ∀ i : Fin K, (∑ j : Fin K, ‖G i j‖) ≤ 1 + (Q : ℝ) ^ 4 / (2 * (N1 : ℝ)))) ∧
    (∀ s : ℂ, 0 < s.re →
      (∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) * (u : ℂ) ^ (s - 1)) = 1 / (s * (s + 1))) ∧
    (∀ (C u : ℝ) (m : ℕ → ℝ),
      0 ≤ C → 0 ≤ u → (∀ k : ℕ, 0 ≤ m k) → m 0 = 1 →
      (∀ k : ℕ, m (k + 1) ≤ C * (2 : ℝ) ^ ((k : ℝ) * u) * (4 : ℝ) ^ u * m k) →
      ∀ r : ℕ,
        m r ≤ C ^ r * (2 : ℝ) ^ (u * ((r * (r - 1) / 2 : ℕ) : ℝ)) * (4 : ℝ) ^ ((r : ℝ) * u))) := by
  exact ⟨⟨RoughCircleSeparatedGramAndMellinKernelAux.part1,
    RoughCircleSeparatedGramAndMellinKernelAux.part2⟩,
    RoughCircleSeparatedGramAndMellinKernelAux.part3,
    RoughCircleSeparatedGramAndMellinKernelAux.part4⟩
