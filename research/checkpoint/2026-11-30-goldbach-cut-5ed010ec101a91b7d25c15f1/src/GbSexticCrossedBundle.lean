import OAI.NumberTheory.DirichletL.QuadraticSieve.FiniteOperator
import OAI.NumberTheory.DirichletL.QuadraticSieve.IdealQuotients

open scoped BigOperators Classical
open MeasureTheory

namespace GoldbachSexticCrossedEnergy

noncomputable def fiberSet {ι κ : Type*} [Fintype ι] (p : ι → κ) (k : κ) : Finset ι :=
  Finset.univ.filter fun i => p i = k

theorem mem_fiberSet {ι κ : Type*} [Fintype ι] (p : ι → κ) (k : κ) (i : ι) :
    i ∈ fiberSet p k ↔ p i = k := by
  unfold fiberSet
  exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩

noncomputable def fiberCard {ι κ : Type*} [Fintype ι] (p : ι → κ) (k : κ) : ℕ :=
  (fiberSet p k).card

theorem sum_pullback_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → κ) (f : κ → ℝ) (D : ℝ) (hf : ∀ k, 0 ≤ f k)
    (hD : ∀ k, (fiberCard p k : ℝ) ≤ D) :
    (∑ i, f (p i)) ≤ D * ∑ k, f k := by
  rw [← Finset.sum_fiberwise' Finset.univ p f, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  simpa only [fiberCard, fiberSet, Finset.sum_const, nsmul_eq_mul]
    using mul_le_mul_of_nonneg_right (hD k) (hf k)

theorem product_fiber_card_le {ι α β R : Type*} [Fintype ι]
    [MonoidWithZero R] [IsLeftCancelMulZero R]
    (f : ι → α × β) (hf : Function.Injective f)
    (left : α → R) (right : β → R)
    (hl : Function.Injective left) (hr : Function.Injective right)
    (hl0 : ∀ a, left a ≠ 0) (z : R)
    (divisors : Finset R) (hdiv : ∀ x, x ∣ z → x ∈ divisors) :
    fiberCard (fun i => left (f i).1 * right (f i).2) z ≤ divisors.card := by
  unfold fiberCard
  apply Finset.card_le_card_of_injOn (fun i => left (f i).1)
  · intro i hi
    have he := (mem_fiberSet _ _ _).mp hi
    exact hdiv _ ⟨right (f i).2, he.symm⟩
  · intro i hi j hj hleft
    have hi' := (mem_fiberSet _ _ _).mp hi
    have hj' := (mem_fiberSet _ _ _).mp hj
    have hright : right (f i).2 = right (f j).2 := by
      apply mul_left_cancel₀ (hl0 (f i).1)
      simpa only [hleft] using hi'.trans hj'.symm
    exact hf (Prod.ext (hl hleft) (hr hright))

theorem crossed_side_energy {ι α ρ σ κ : Type*}
    [Fintype ι] [Fintype α] [Fintype ρ] [Fintype σ] [Fintype κ]
    (row : ι → α × ρ) (column : α × σ → κ)
    (M : ρ → σ → ℂ) (a : κ → ℂ) (twist : α × σ → ℂ)
    (D E K T : ℝ) (hD : 0 ≤ D) (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hrow : ∀ x, (fiberCard row x : ℝ) ≤ D)
    (hcolumn : ∀ j, (fiberCard column j : ℝ) ≤ E)
    (htwist : ∀ x, ‖twist x‖ ^ 2 ≤ T)
    (hM : ∀ v : σ → ℂ, (∑ r, ‖∑ j, M r j * v j‖ ^ 2) ≤ K * ∑ j, ‖v j‖ ^ 2) :
    (∑ i, ‖∑ j, M (row i).2 j * (twist ((row i).1, j) * a (column ((row i).1, j)))‖ ^ 2)
      ≤ D * K * T * E * ∑ j, ‖a j‖ ^ 2 := by
  let v (s : α) (j : σ) : ℂ := twist (s, j) * a (column (s, j))
  have hRow := sum_pullback_le row (fun x => ‖∑ j, M x.2 j * v x.1 j‖ ^ 2)
    D (fun _ => sq_nonneg _) hrow
  have hCoeffs : (∑ x : α × σ, ‖v x.1 x.2‖ ^ 2) ≤ T * (E * ∑ j, ‖a j‖ ^ 2) := by
    calc
      _ ≤ ∑ x : α × σ, T * ‖a (column x)‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro x _
        rw [show v x.1 x.2 = twist x * a (column x) from rfl, norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (htwist x) (sq_nonneg _)
      _ = T * ∑ x : α × σ, ‖a (column x)‖ ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_pullback_le column (fun j => ‖a j‖ ^ 2) E (fun _ => sq_nonneg _) hcolumn) hT
  calc
    _ ≤ D * ∑ x : α × ρ, ‖∑ j, M x.2 j * v x.1 j‖ ^ 2 := hRow
    _ ≤ D * (K * ∑ x : α × σ, ‖v x.1 x.2‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hD
      simp only [Fintype.sum_prod_type, Finset.mul_sum]
      exact Finset.sum_le_sum fun s _ => by simpa only [Finset.mul_sum] using hM (v s)
    _ ≤ D * (K * (T * (E * ∑ j, ‖a j‖ ^ 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCoeffs hK) hD
    _ = _ := by ring

theorem crossed_product_bound {ι : Type*} [Fintype ι]
    (U V w : ι → ℂ) (W B₁ B₂ : ℝ) (hW : 0 ≤ W) (hw : ∀ i, ‖w i‖ ≤ W)
    (h₁ : (∑ i, ‖U i‖ ^ 2) ≤ B₁) (h₂ : (∑ i, ‖V i‖ ^ 2) ≤ B₂) :
    ‖∑ i, w i * (U i * star (V i))‖ ≤ W * (Real.sqrt B₁ * Real.sqrt B₂) := by
  calc
    _ ≤ ∑ i, ‖w i * (U i * star (V i))‖ := norm_sum_le _ _
    _ ≤ ∑ i, W * (‖U i‖ * ‖V i‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_right (hw i) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = W * ∑ i, ‖U i‖ * ‖V i‖ := (Finset.mul_sum ..).symm
    _ ≤ W * (Real.sqrt (∑ i, ‖U i‖ ^ 2) * Real.sqrt (∑ i, ‖V i‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hW
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul (Real.sqrt_le_sqrt h₁) (Real.sqrt_le_sqrt h₂)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hW

theorem integral_crossed_product_bound {ι : Type*} [Fintype ι]
    (U V w : ℝ → ι → ℂ) (b : ℝ → ℂ) (W B₁ B₂ R C : ℝ) (N : ℕ)
    (hW : 0 ≤ W) (hw : ∀ t i, ‖w t i‖ ≤ W)
    (h₁ : ∀ t, (∑ i, ‖U t i‖ ^ 2) ≤ B₁) (h₂ : ∀ t, (∑ i, ‖V t i‖ ^ 2) ≤ B₂)
    (hR : 0 ≤ R) (hb : Integrable (fun t => ‖b t‖) volume)
    (hFourier : (1 + R) ^ N * (∫ t : ℝ, ‖b t‖) ≤ C) :
    ‖∫ t : ℝ, b t * ∑ i, w t i * (U t i * star (V t i))‖ ≤
      (C / (1 + R) ^ N) * (W * (Real.sqrt B₁ * Real.sqrt B₂)) := by
  let K := W * (Real.sqrt B₁ * Real.sqrt B₂)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hmass : (∫ t : ℝ, ‖b t‖) ≤ C / (1 + R) ^ N := by
    apply (le_div_iff₀ (by positivity : 0 < (1 + R) ^ N)).mpr
    simpa only [mul_comm] using hFourier
  calc
    _ ≤ ∫ t : ℝ, ‖b t‖ * K := by
      apply norm_integral_le_of_norm_le (hb.mul_const K)
      exact Filter.Eventually.of_forall fun t => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (crossed_product_bound (U t) (V t) (w t) W B₁ B₂ hW (hw t) (h₁ t) (h₂ t))
          (norm_nonneg _)
    _ = (∫ t : ℝ, ‖b t‖) * K := integral_mul_const _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hmass hK

end GoldbachSexticCrossedEnergy

#print axioms GoldbachSexticCrossedEnergy.product_fiber_card_le
#print axioms GoldbachSexticCrossedEnergy.crossed_side_energy
#print axioms GoldbachSexticCrossedEnergy.crossed_product_bound
#print axioms GoldbachSexticCrossedEnergy.integral_crossed_product_bound


open scoped Classical
open OAI.CompletedGauss OAI.IdealMobiusDivisorSum

namespace GoldbachSexticCrossedEnergy

abbrev Eis := OAI.ActualEisensteinCubic.O

theorem row_fiber_le_divisors {ι α : Type*} [Fintype ι]
    (side : ι → α) (part : ι → Ideal Eis) (dual : ι → Eis)
    (hinj : Function.Injective (fun i => (side i, part i, dual i)))
    (hgen : ∀ i, primaryGenerator (part i) ≠ 0) (s : α) (z : Eis) (hz : z ≠ 0) :
    fiberCard (fun i => (side i, primaryGenerator (part i) * dual i)) (s, z) ≤
      (idealDivisors (Ideal.span {z})).card := by
  unfold fiberCard
  have hspan : (Ideal.span {z} : Ideal Eis) ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hz
  apply Finset.card_le_card_of_injOn part
  · intro i hi
    have hi' : primaryGenerator (part i) * dual i = z :=
      congrArg Prod.snd ((mem_fiberSet _ _ _).mp hi)
    apply (mem_idealDivisors hspan).mpr
    refine ⟨Ideal.span {dual i}, ?_⟩
    rw [← (primaryGenerator_spec (part i) (hgen i)).1, Ideal.span_singleton_mul_span_singleton, hi']
  · intro i hi j hj hij
    have heq := ((mem_fiberSet _ _ _).mp hi).trans ((mem_fiberSet _ _ _).mp hj).symm
    have hside : side i = side j := congrArg Prod.fst heq
    have hdual : dual i = dual j := by
      apply mul_left_cancel₀ (hgen i)
      simpa only [Prod.snd, hij] using congrArg Prod.snd heq
    exact hinj (Prod.ext hside (Prod.ext hij hdual))

theorem column_fiber_le_divisors_sq {ι : Type*} [Fintype ι]
    (P D I : ι → Ideal Eis) (hP : ∀ i, P i ≠ 0) (hD : ∀ i, D i ≠ 0)
    (hinj : Function.Injective (fun i => (P i, D i, I i)))
    (J : Ideal Eis) (hJ : J ≠ 0) :
    fiberCard (fun i => P i * D i * I i) J ≤ (idealDivisors J).card ^ 2 := by
  unfold fiberCard
  rw [pow_two, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun i => (P i, D i))
  · intro i hi
    have hi' : P i * D i * I i = J := (mem_fiberSet (fun j => P j * D j * I j) J i).mp hi
    apply Finset.mem_product.mpr
    refine ⟨(mem_idealDivisors hJ).mpr ⟨D i * I i, ?_⟩,
      (mem_idealDivisors hJ).mpr ⟨P i * I i, ?_⟩⟩
    · change J = P i * (D i * I i)
      rw [← mul_assoc, hi']
    · change J = D i * (P i * I i)
      rw [← mul_assoc, mul_comm (D i) (P i), hi']
  · intro i hi j hj heq
    have hPair := ((mem_fiberSet _ _ _).mp hi).trans ((mem_fiberSet _ _ _).mp hj).symm
    have hPi : P i = P j := congrArg Prod.fst heq
    have hDi : D i = D j := congrArg Prod.snd heq
    have hIi : I i = I j := by
      apply mul_left_cancel₀ (mul_ne_zero (hP i) (hD i))
      simpa only [hPi, hDi] using hPair
    exact hinj (Prod.ext hPi (Prod.ext hDi hIi))

theorem ideal_divisor_fiber_bounds (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : Ideal Eis, J ≠ 0 →
      ((idealDivisors J).card : ℝ) ^ 2 ≤ C * (Ideal.absNorm J : ℝ) ^ ε := by
  obtain ⟨C, hC, h₀⟩ := OAI.IdealDivisorBound.ideal_divisor_small_power (ε / 2) (by positivity)
  refine ⟨C ^ 2, by positivity, fun J hJ => ?_⟩
  have hNJ : (0 : ℝ) ≤ Ideal.absNorm J := Nat.cast_nonneg _
  calc
    _ ≤ (C * (Ideal.absNorm J : ℝ) ^ (ε / 2)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (h₀ J hJ) 2
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hNJ]
      norm_num

end GoldbachSexticCrossedEnergy

#print axioms GoldbachSexticCrossedEnergy.row_fiber_le_divisors
#print axioms GoldbachSexticCrossedEnergy.column_fiber_le_divisors_sq
#print axioms GoldbachSexticCrossedEnergy.ideal_divisor_fiber_bounds


open scoped BigOperators SchwartzMap
open MeasureTheory OAI.EisensteinSchwartzPoisson
open OAI.FourierBridge (logPhase logPhase_continuous_left logPhase_norm)

namespace GoldbachSexticDyadicFourier

private theorem abs_log_le_one {x : ℝ} (h₁ : 1 ≤ x) (h₂ : x ≤ 2) : |Real.log x| ≤ 1 := by
  rw [abs_of_nonneg (Real.log_nonneg h₁)]
  linarith only [Real.log_le_sub_one_of_pos (by linarith only [h₁] : 0 < x), h₂]

theorem radial_fourier_dyadic_box (W : 𝓢(ℝ, ℂ)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ∃ b : 𝓢(ℝ, ℂ),
        Integrable (fun t : ℝ => ‖b t‖) volume ∧
        (1 + R) ^ N * (∫ t : ℝ, ‖b t‖) ≤ C ∧
        ∀ x y z : ℝ, 1 ≤ x → x ≤ 2 → 1 ≤ y → y ≤ 2 → 1 ≤ z → z ≤ 2 →
          paperRadialFourier W (R * (z / (x * y))) = ∫ t : ℝ,
            (OAI.FourierBridge.logPhase t (-Real.log x) *
              OAI.FourierBridge.logPhase t (-Real.log y) *
              OAI.FourierBridge.logPhase t (Real.log z)) * b t := by
  classical
  let cut : Fin 3 → ℝ → ℂ := fun _ u => if |u| ≤ 1 then 1 else 0
  let a : Fin 3 → ℝ := ![-1, -1, 1]
  have hcut (i : Fin 3) (u : ℝ) (hu : cut i u ≠ 0) : |u| ≤ 1 := by
    by_contra h
    exact hu (by simp [cut, h])
  obtain ⟨C, hC, hbound⟩ := paperRadialFourier_log_separation_envelope W cut a
    (fun _ => 1) (by intro i; norm_num) hcut N 0
  refine ⟨C, hC, fun R hR => ?_⟩
  obtain ⟨b, hb, hInt, hL1, _⟩ := hbound R hR
  refine ⟨b, by simpa using hInt, by simpa using hL1, ?_⟩
  intro x y z hx₁ hx₂ hy₁ hy₂ hz₁ hz₂
  let u : Fin 3 → ℝ := ![Real.log x, Real.log y, Real.log z]
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx₁
  have hy : 0 < y := lt_of_lt_of_le zero_lt_one hy₁
  have hz : 0 < z := lt_of_lt_of_le zero_lt_one hz₁
  have hu (i : Fin 3) : cut i (u i) = 1 := by
    fin_cases i
    · simp [cut, u, abs_log_le_one hx₁ hx₂]
    · simp [cut, u, abs_log_le_one hy₁ hy₂]
    · simp [cut, u, abs_log_le_one hz₁ hz₂]
  have hsum : (∑ i, a i * u i) = -Real.log x + -Real.log y + Real.log z := by
    simp [Fin.sum_univ_three, a, u]
  have hExp : Real.exp (∑ i, a i * u i) = z / (x * y) := by
    rw [hsum, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
      Real.exp_log hx, Real.exp_log hy, Real.exp_log hz, div_eq_mul_inv, mul_inv_rev]
    ring
  simpa [hu, hExp, Fin.prod_univ_three, a, u] using hb u

theorem sum_radial_fourier_dyadic_box (W : 𝓢(ℝ, ℂ)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ∃ b : 𝓢(ℝ, ℂ), Integrable (fun t : ℝ => ‖b t‖) volume ∧
        (1 + R) ^ N * (∫ t : ℝ, ‖b t‖) ≤ C ∧
        ∀ {ι : Type*} [Fintype ι] (x y z : ι → ℝ) (a : ι → ℂ),
          (∀ i, 1 ≤ x i ∧ x i ≤ 2) → (∀ i, 1 ≤ y i ∧ y i ≤ 2) → (∀ i, 1 ≤ z i ∧ z i ≤ 2) →
          (∑ i, a i * paperRadialFourier W (R * (z i / (x i * y i)))) =
            ∫ t : ℝ, b t * ∑ i, a i * (OAI.FourierBridge.logPhase t (-Real.log (x i)) *
              OAI.FourierBridge.logPhase t (-Real.log (y i)) * OAI.FourierBridge.logPhase t (Real.log (z i))) := by
  obtain ⟨C, hC, hW⟩ := radial_fourier_dyadic_box W N
  refine ⟨C, hC, fun R hR => ?_⟩
  obtain ⟨b, hb, hbC, hbox⟩ := hW R hR
  refine ⟨b, hb, hbC, ?_⟩
  intro ι inst x y z a hx hy hz
  let phase (i : ι) (t : ℝ) := logPhase t (-Real.log (x i)) *
    logPhase t (-Real.log (y i)) * logPhase t (Real.log (z i))
  have hi (i : ι) : Integrable (fun t => a i * (phase i t * b t)) volume := by
    have hp : Continuous (phase i) := by
      exact ((logPhase_continuous_left _).mul (logPhase_continuous_left _)).mul (logPhase_continuous_left _)
    apply (hb.const_mul ‖a i‖).mono' (continuous_const.mul (hp.mul b.continuous)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun t => by
      change ‖a i * (phase i t * b t)‖ ≤ ‖a i‖ * ‖b t‖
      simp only [phase, norm_mul, logPhase_norm, one_mul, le_refl]
  calc
    _ = ∑ i, (∫ t : ℝ, a i * (phase i t * b t)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hbox (x i) (y i) (z i) (hx i).1 (hx i).2 (hy i).1 (hy i).2 (hz i).1 (hz i).2,
        integral_const_mul]
    _ = ∫ t : ℝ, ∑ i, a i * (phase i t * b t) := (integral_finsetSum _ (fun i _ => hi i)).symm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by
        change (∑ i, a i * (phase i t * b t)) = b t * ∑ i, a i * phase i t
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring

end GoldbachSexticDyadicFourier

#print axioms GoldbachSexticDyadicFourier.radial_fourier_dyadic_box
#print axioms GoldbachSexticDyadicFourier.sum_radial_fourier_dyadic_box


open scoped BigOperators SchwartzMap
open MeasureTheory OAI.EisensteinSchwartzPoisson
open OAI.FourierBridge (logPhase logPhase_norm)

namespace GoldbachSexticCrossedFourierBlock

theorem crossed_fourier_block (W : 𝓢(ℝ, ℂ)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ∀ {ι σ τ : Type*} [Fintype ι] [Fintype σ] [Fintype τ],
      ∀ (p : ι → σ → ℂ) (q : ι → τ → ℂ) (w : ι → ℂ)
        (x : ι → σ → ℝ) (y : ι → τ → ℝ) (z : ι → ℝ) (W₀ E₁ E₂ : ℝ),
        0 ≤ W₀ → (∀ i, ‖w i‖ ≤ W₀) →
        (∀ i j, 1 ≤ x i j ∧ x i j ≤ 2) → (∀ i k, 1 ≤ y i k ∧ y i k ≤ 2) →
        (∀ i, 1 ≤ z i ∧ z i ≤ 2) →
        (∀ t : ℝ, (∑ i, ‖∑ j, p i j * logPhase t (-Real.log (x i j))‖ ^ 2) ≤ E₁) →
        (∀ t : ℝ, (∑ i, ‖∑ k, q i k * star (logPhase t (-Real.log (y i k)))‖ ^ 2) ≤ E₂) →
        ‖∑ i, ∑ j, ∑ k, (w i * (p i j * star (q i k))) *
          paperRadialFourier W (R * (z i / (x i j * y i k)))‖ ≤
          (C / (1 + R) ^ N) * (W₀ * (Real.sqrt E₁ * Real.sqrt E₂)) := by
  obtain ⟨C, hC, hW⟩ := GoldbachSexticDyadicFourier.sum_radial_fourier_dyadic_box W N
  refine ⟨C, hC, fun R hR => ?_⟩
  obtain ⟨b, hb, hmass, hbox⟩ := hW R hR
  intro ι σ τ instι instσ instτ p q w x y z W₀ E₁ E₂ hW₀ hw hx hy hz hp hq
  let X (a : ι × σ × τ) := x a.1 a.2.1
  let Y (a : ι × σ × τ) := y a.1 a.2.2
  let Z (a : ι × σ × τ) := z a.1
  let coeff (a : ι × σ × τ) := w a.1 * (p a.1 a.2.1 * star (q a.1 a.2.2))
  let U (t : ℝ) (i : ι) := ∑ j, p i j * logPhase t (-Real.log (x i j))
  let V (t : ℝ) (i : ι) := ∑ k, q i k * star (logPhase t (-Real.log (y i k)))
  let weight (t : ℝ) (i : ι) := w i * logPhase t (Real.log (z i))
  have hw' (t : ℝ) (i : ι) : ‖weight t i‖ ≤ W₀ := by
    simpa only [weight, norm_mul, logPhase_norm, mul_one] using hw i
  have hFactor (t : ℝ) : (∑ a : ι × σ × τ, coeff a *
      (logPhase t (-Real.log (X a)) * logPhase t (-Real.log (Y a)) * logPhase t (Real.log (Z a)))) =
      ∑ i, weight t i * (U t i * star (V t i)) := by
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    have hstar : star (V t i) = ∑ k, star (q i k) * logPhase t (-Real.log (y i k)) := by
      simp only [V, star_sum, star_mul, star_star]
      apply Finset.sum_congr rfl
      intro k _
      exact mul_comm _ _
    dsimp only [U]
    rw [hstar, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [X, Y, Z, coeff, weight]
    ring
  have hEq := hbox X Y Z coeff (fun a => hx a.1 a.2.1)
    (fun a => hy a.1 a.2.2) (fun a => hz a.1)
  have hSum : (∑ i, ∑ j, ∑ k, (w i * (p i j * star (q i k))) *
      paperRadialFourier W (R * (z i / (x i j * y i k)))) =
      ∫ t : ℝ, b t * ∑ i, weight t i * (U t i * star (V t i)) := by
    simp_rw [hFactor] at hEq
    simpa only [Fintype.sum_prod_type, X, Y, Z, coeff] using hEq
  rw [hSum]
  exact GoldbachSexticCrossedEnergy.integral_crossed_product_bound U V weight b
    W₀ E₁ E₂ R C N hW₀ hw' hp hq hR.le hb hmass

theorem side_energy_with_unit_phase {ι α ρ σ κ : Type*}
    [Fintype ι] [Fintype α] [Fintype ρ] [Fintype σ] [Fintype κ]
    (row : ι → α × ρ) (column : α × σ → κ)
    (M : ρ → σ → ℂ) (a : κ → ℂ) (twist phase : α × σ → ℂ)
    (D E K T : ℝ) (hD : 0 ≤ D) (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hrow : ∀ x, (GoldbachSexticCrossedEnergy.fiberCard row x : ℝ) ≤ D)
    (hcolumn : ∀ j, (GoldbachSexticCrossedEnergy.fiberCard column j : ℝ) ≤ E)
    (htwist : ∀ x, ‖twist x‖ ^ 2 ≤ T) (hphase : ∀ x, ‖phase x‖ = 1)
    (hM : ∀ v : σ → ℂ, (∑ r, ‖∑ j, M r j * v j‖ ^ 2) ≤ K * ∑ j, ‖v j‖ ^ 2) :
    (∑ i, ‖∑ j, (M (row i).2 j * (twist ((row i).1, j) * a (column ((row i).1, j)))) *
        phase ((row i).1, j)‖ ^ 2) ≤ D * K * T * E * ∑ j, ‖a j‖ ^ 2 := by
  have hb (x : α × σ) : ‖twist x * phase x‖ ^ 2 ≤ T := by
    simpa only [norm_mul, hphase x, mul_one] using htwist x
  have hE := GoldbachSexticCrossedEnergy.crossed_side_energy row column M a
    (fun x => twist x * phase x) D E K T hD hK hT hrow hcolumn hb hM
  have hTerm (i : ι) (j : σ) :
      (M (row i).2 j * (twist ((row i).1, j) * a (column ((row i).1, j)))) * phase ((row i).1, j) =
        M (row i).2 j * ((twist ((row i).1, j) * phase ((row i).1, j)) * a (column ((row i).1, j))) := by ring
  simpa only [hTerm] using hE

structure Side (ι κ α ρ σ : Type*) where
  row : ι → α × ρ
  column : α × σ → κ
  matrix : ρ → σ → ℂ
  twist : α × σ → ℂ
  ratio : α × σ → ℝ

def Side.entry {ι κ α ρ σ : Type*} (s : Side ι κ α ρ σ) (a : κ → ℂ) (i : ι) (j : σ) : ℂ :=
  s.matrix (s.row i).2 j * (s.twist ((s.row i).1, j) * a (s.column ((s.row i).1, j)))

def Side.rowRatio {ι κ α ρ σ : Type*} (s : Side ι κ α ρ σ) (i : ι) (j : σ) : ℝ :=
  s.ratio ((s.row i).1, j)

structure SideBounds {ι κ α ρ σ : Type*}
    [Fintype ι] [Fintype α] [Fintype ρ] [Fintype σ]
    (s : Side ι κ α ρ σ) where
  rowCap : ℝ
  columnCap : ℝ
  operatorCap : ℝ
  twistCap : ℝ
  rowCap_nonneg : 0 ≤ rowCap
  columnCap_nonneg : 0 ≤ columnCap
  operatorCap_nonneg : 0 ≤ operatorCap
  twistCap_nonneg : 0 ≤ twistCap
  row_le : ∀ x, (GoldbachSexticCrossedEnergy.fiberCard s.row x : ℝ) ≤ rowCap
  column_le : ∀ j, (GoldbachSexticCrossedEnergy.fiberCard s.column j : ℝ) ≤ columnCap
  operator_le : ∀ v : σ → ℂ, (∑ r, ‖∑ j, s.matrix r j * v j‖ ^ 2) ≤ operatorCap * ∑ j, ‖v j‖ ^ 2
  twist_le : ∀ j, ‖s.twist j‖ ^ 2 ≤ twistCap
  ratio_range : ∀ j, 1 ≤ s.ratio j ∧ s.ratio j ≤ 2

def SideBounds.energyFactor {ι κ α ρ σ : Type*} [Fintype ι] [Fintype α] [Fintype ρ] [Fintype σ]
    {s : Side ι κ α ρ σ} (b : SideBounds s) : ℝ := b.rowCap * b.operatorCap * b.twistCap * b.columnCap

theorem SideBounds.energyFactor_nonneg {ι κ α ρ σ : Type*}
    [Fintype ι] [Fintype α] [Fintype ρ] [Fintype σ]
    {s : Side ι κ α ρ σ} (b : SideBounds s) : 0 ≤ b.energyFactor := by
  unfold energyFactor
  exact mul_nonneg (mul_nonneg (mul_nonneg b.rowCap_nonneg b.operatorCap_nonneg) b.twistCap_nonneg)
    b.columnCap_nonneg

theorem SideBounds.energy_with_phase {ι κ α ρ σ : Type*}
    [Fintype ι] [Fintype κ] [Fintype α] [Fintype ρ] [Fintype σ]
    {s : Side ι κ α ρ σ} (b : SideBounds s) (a : κ → ℂ)
    (phase : ℝ → ℂ) (hphase : ∀ x, ‖phase x‖ = 1) :
    (∑ i, ‖∑ j, s.entry a i j * phase (s.rowRatio i j)‖ ^ 2) ≤ b.energyFactor * ∑ j, ‖a j‖ ^ 2 :=
  side_energy_with_unit_phase s.row s.column s.matrix a s.twist (fun x => phase (s.ratio x))
    b.rowCap b.columnCap b.operatorCap b.twistCap b.rowCap_nonneg b.operatorCap_nonneg b.twistCap_nonneg
    b.row_le b.column_le b.twist_le (fun x => hphase (s.ratio x)) b.operator_le

theorem crossed_fourier_block_of_operators (W : 𝓢(ℝ, ℂ)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ∀ {ι κ α₁ ρ₁ σ₁ α₂ ρ₂ σ₂ : Type*}
        [Fintype ι] [Fintype κ] [Fintype α₁] [Fintype ρ₁] [Fintype σ₁]
        [Fintype α₂] [Fintype ρ₂] [Fintype σ₂],
      ∀ (s₁ : Side ι κ α₁ ρ₁ σ₁) (s₂ : Side ι κ α₂ ρ₂ σ₂)
        (b₁ : SideBounds s₁) (b₂ : SideBounds s₂) (a : κ → ℂ) (w : ι → ℂ) (z : ι → ℝ) (W₀ : ℝ),
        0 ≤ W₀ → (∀ i, ‖w i‖ ≤ W₀) → (∀ i, 1 ≤ z i ∧ z i ≤ 2) →
        ‖∑ i, ∑ j, ∑ k, (w i * (s₁.entry a i j * star (s₂.entry a i k))) *
          paperRadialFourier W (R * (z i / (s₁.rowRatio i j * s₂.rowRatio i k)))‖ ≤
          (C / (1 + R) ^ N) * (W₀ * (Real.sqrt b₁.energyFactor * Real.sqrt b₂.energyFactor)) *
            ∑ j, ‖a j‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := crossed_fourier_block W N
  refine ⟨C, hC, ?_⟩
  intro R hR ι κ α₁ ρ₁ σ₁ α₂ ρ₂ σ₂ instι instκ instα₁ instρ₁ instσ₁ instα₂ instρ₂ instσ₂
    s₁ s₂ b₁ b₂ a w z W₀ hW₀ hw hz
  let mass := ∑ j, ‖a j‖ ^ 2
  have hmass : 0 ≤ mass := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hblock := h R hR (s₁.entry a) (s₂.entry a) w s₁.rowRatio s₂.rowRatio z
    W₀ (b₁.energyFactor * mass) (b₂.energyFactor * mass) hW₀ hw
    (fun i j => b₁.ratio_range ((s₁.row i).1, j)) (fun i j => b₂.ratio_range ((s₂.row i).1, j)) hz
    (fun t => b₁.energy_with_phase a (fun x => logPhase t (-Real.log x)) (fun x => logPhase_norm t _))
    (fun t => b₂.energy_with_phase a (fun x => star (logPhase t (-Real.log x))) (fun x => by
      rw [norm_star, logPhase_norm]))
  apply hblock.trans_eq
  rw [Real.sqrt_mul b₁.energyFactor_nonneg, Real.sqrt_mul b₂.energyFactor_nonneg]
  calc
    _ = (C / (1 + R) ^ N) * (W₀ * (Real.sqrt b₁.energyFactor * Real.sqrt b₂.energyFactor)) *
        (Real.sqrt mass * Real.sqrt mass) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hmass]

end GoldbachSexticCrossedFourierBlock

#print axioms GoldbachSexticCrossedFourierBlock.crossed_fourier_block
#print axioms GoldbachSexticCrossedFourierBlock.side_energy_with_unit_phase
#print axioms GoldbachSexticCrossedFourierBlock.crossed_fourier_block_of_operators
