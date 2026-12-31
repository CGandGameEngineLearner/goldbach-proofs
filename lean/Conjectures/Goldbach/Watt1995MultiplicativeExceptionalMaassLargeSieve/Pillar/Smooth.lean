import Conjectures.Goldbach.Watt1995MultiplicativeExceptionalMaassLargeSieve.Pillar.Intervals
-- SPDX-License-Identifier: Apache-2.0

/-! ### Elevated -/

/-! The cost after averaging the completed left frequency over levels. -/

noncomputable section
namespace WattMean
open WattSpec

variable {q M L r s : ℕ} {Q H X A B : ℝ}

lemma elevated_height (hq : (q:ℝ) ≤ 4*Q) (hm : 0 < M) :
    ((q:ℝ)+M)^2 ≤ 2600*(M*elevation Q M) := by
  have hm' := Nat.cast_pos (α:=ℝ) |>.mpr hm
  have h₁ : (M:ℝ)^2 ≤ M*elevation Q M := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (le_max_left ..) hm'.le
  have h₂ : (bottom Q)^2 ≤ M*elevation Q M := (div_le_iff₀' hm').mp (le_max_right ..)
  have h₃ : (q:ℝ) ≤ 36*bottom Q := by
    linarith only [hq,show Q/9 ≤ bottom Q from le_max_right ..]
  have h₄ := pow_le_pow_left₀ (Nat.cast_nonneg q) h₃ 2
  nlinarith only [h₁,h₂,h₄,sq_nonneg ((q:ℝ)-M),sq_nonneg (M:ℝ)]

lemma loss_pow (Y A B : ℝ) :
    (loss Y A B ^ 2)^2 = max 1 (Y^2 / (A*B)) := by
  have hn : 0 ≤ max 1 (Y^2 / (A*B)) := zero_le_one.trans (le_max_left ..)
  rw [loss,←Real.rpow_mul_natCast hn,←Real.rpow_mul_natCast hn]
  norm_num

def mainPower (δ X Q : ℝ) (q M L : ℕ) :=
  loss (1/X) (elevation Q M) (height q L) * size δ q M * size δ q L

lemma mainPower_nn (δ X Q : ℝ) (q M L : ℕ) : 0 ≤ mainPower δ X Q q M L :=
  mul_nonneg (mul_nonneg (zero_le_one.trans (loss_one ..)) (size_nn ..)) (size_nn ..)

lemma mainPower_sq (δ X Q : ℝ) (hq : 0 < q) (M L : ℕ) :
    mainPower δ X Q q M L ^ 2 =
      (((M:ℝ)*q)^δ*((L:ℝ)*q)^δ) * ((M:ℝ)*L/q^2) *
      (area q M L * loss (1/X) (elevation Q M) (height q L)^2) := by
  rw [mainPower,mul_pow,mul_pow,size_sq δ hq,size_sq δ hq,area]
  field_simp

def profile (δ X Q : ℝ) (q M L : ℕ) :=
  front X * mainPower δ X Q q M L

lemma profile_nn (δ X Q : ℝ) (q M L : ℕ) : 0 ≤ profile δ X Q q M L :=
  mul_nonneg (front_nn _) (mainPower_nn ..)

end WattMean

namespace WattSum.Box
open WattSpec
open WattMean (elevation elevation_pos loss)

variable (p : Box)
def meanArea := max p.rectangle (p.S*p.C*Real.sqrt (p.R*(p.Q+p.N)))
def extra := p.C^2*p.D*p.S*Real.sqrt (p.R*(p.Q+p.N))
def meanPrice := max (p.width*(p.Q+p.N)) p.extra

lemma meanArea_pos : 0 < p.meanArea := p.rectangle_pos.trans_le (le_max_left ..)
lemma meanPrice_pos : 0 < p.meanPrice :=
  (mul_pos p.width_pos (add_pos p.Q_pos p.np)).trans_le (le_max_left ..)

lemma mean_price_eq :
    p.D^2*p.R*p.Q * (p.H*p.N/p.Q^2) * p.meanArea = p.N*p.meanPrice := by
  have := p.dp
  have := p.rp
  have := p.sp
  have := p.np
  have := p.Q_pos
  have := p.H_pos
  rw [meanArea,meanPrice,mul_max_of_nonneg _ _ (by positivity),mul_max_of_nonneg _ _ p.np.le]
  congr 1
  · simpa only [p.expense_zero, mul_zero,Real.rpow_zero,mul_one] using p.xeq 0
  · unfold extra H Q
    field_simp

namespace Dyad
variable {p : Box} {r s M L : ℕ} {η : ℝ} (h : p.Dyad η r s M L)

include h

lemma second_size : (↑(r*s:ℕ):ℝ)+L ≤ 4*(p.Q+p.N) := by
  linarith only [h.qu,h.lu,p.np]

lemma averaged_scale :
    (1/scale r s p.C M L)^2 * ((M:ℝ)*L) ≤ 8*(p.S^2*p.C^2*p.R) := by
  have := p.cp
  have := p.sp
  have := p.rp
  have := h.scale_pos
  calc
    _ ≤ (4*Real.pi/scale r s p.C M L)^2 * ((M:ℝ)*L) := by
      gcongr
      linarith [Real.pi_gt_three]
    _ = _ := scale_inv_sq h.rp h.sp p.cp h.ml h.ll
    _ ≤ (2*p.S)^2*p.C^2*(2*p.R) := by
      have hr := h.rr
      have hs := h.sr
      gcongr
    _ = _ := by ring

set_option maxHeartbeats 700000 in
lemma averaged_height_cost :
    area (r*s) M L ^ 2 * (1/scale r s p.C M L)^2 ≤
      (512*p.X^η*p.meanArea)^2 * (elevation p.Q M * height (r*s) L) := by
  let q := r*s
  let A := elevation p.Q M
  let B := height q L
  let x := (1/scale r s p.C M L)^2
  have hx : 0 ≤ x := sq_nonneg _
  have ha : 0 < A := elevation_pos p.Q h.ml
  have hb : 0 < B := height_pos q L
  have hu := p.Q_pos
  have hn := p.np
  have hR := p.rp
  have hS := p.sp
  have hC := p.cp
  have ht := p.meanArea_pos
  have hz := h.Z_pos
  have he : (p.S*p.C*Real.sqrt (p.R*(p.Q+p.N)))^2 ≤ p.meanArea^2 :=
    pow_le_pow_left₀ (by positivity) (le_max_right ..) _
  rw [mul_pow,Real.sq_sqrt (by positivity)] at he
  have h₁ := WattMean.elevated_height h.qu h.ml
  have h₂ := height_sum q L h.ll
  have h₃ := h.second_size
  rw [area,mul_pow,sq ((↑(r*s:ℕ):ℝ)+L)]
  calc
    _ ≤ 2600*(M*A) * ((2*(L*B)) * (4*(p.Q+p.N))) * x :=
      mul_le_mul_of_nonneg_right (mul_le_mul h₁
        (mul_le_mul h₂ h₃ (by positivity) (by positivity)) (by positivity) (by positivity)) hx
    _ = 20800*(p.Q+p.N) * (x * ((M:ℝ)*L)) * (A*B) := by ring
    _ ≤ 20800*(p.Q+p.N) * (8*(p.S^2*p.C^2*p.R)) * (A*B) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.averaged_scale
        (by positivity)) (by positivity)
    _ = 166400 * ((p.S*p.C)^2 * (p.R*(p.Q+p.N))) * (A*B) := by ring
    _ ≤ (512*p.X^η)^2 * p.meanArea^2 * (A*B) := by
      have hh : 166400 ≤ (512*p.X^η)^2 := by
        exact (show (166400:ℝ) ≤ 512^2 by norm_num).trans
          (pow_le_pow_left₀ (by norm_num) (le_mul_of_one_le_right (by norm_num) h.Z_one) _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul hh he (by positivity) (by positivity)) (by positivity)
    _ = _ := by rw [←mul_pow]

lemma averaged_area :
    area (r*s) M L * WattMean.loss (1/scale r s p.C M L) (elevation p.Q M) (height (r*s) L)^2 ≤
      512*p.X^η*p.meanArea := by
  have := h.Z_pos
  have := p.meanArea_pos
  have := p.rectangle_pos
  have ha := elevation_pos p.Q h.ml
  have hb := height_pos (r*s) L
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,WattMean.loss_pow,mul_max_of_nonneg _ _ (sq_nonneg _),mul_one]
  refine max_le (pow_le_pow_left₀ (area_pos _ h.ml h.ll).le (h.area_bound.trans ?_) _)
    (by rw [←mul_div_assoc]; exact (div_le_iff₀ (by positivity)).mpr h.averaged_height_cost)
  gcongr
  · norm_num
  · exact le_max_left ..

end Dyad
end WattSum.Box
end

/-! ### MeanPower -/

/-! Scaling the weighted trace after the level average. -/

noncomputable section
namespace WattSum.Box.Dyad
open WattSpec
variable {p : Box} {η T : ℝ} {r s M L : ℕ}
variable (h : p.Dyad η r s M L)

include h
lemma mean_power_le :
    p.D * Real.sqrt r * Real.sqrt p.Q * WattMean.mainPower η (scale r s p.C M L) p.Q (r*s) M L ≤
      32000 * (p.X^η)^4 * Real.sqrt p.N * Real.sqrt (p.meanPrice) := by
  have hx := h.Z_pos
  have hr := p.rp
  have hq := p.Q_pos
  have hn := p.np
  have he := p.meanPrice_pos
  have ha := area_pos (r*s) h.ml h.ll
  have hb := one_pos.trans_le (WattMean.loss_one (1/scale r s p.C M L) (WattMean.elevation p.Q M) (height (r*s) L))
  have ht := p.H_pos
  have hu := p.rectangle_pos
  have hv := p.meanArea_pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt hq.le,
    WattMean.mainPower_sq _ _ _ h.qp,mul_pow,mul_pow,Real.sq_sqrt hn.le,Real.sq_sqrt he.le]
  calc
    _ ≤ p.D^2 * (2*p.R) * p.Q *
        ((24*(p.X^η)^3 * (24*(p.X^η)^3)) * (1458*p.X^η*(p.H*p.N/p.Q^2)) *
          (512*p.X^η*p.meanArea)) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.rr (sq_nonneg _)) hq.le)
        (mul_le_mul (mul_le_mul (mul_le_mul h.M_loss h.L_loss (by positivity) (by positivity))
          h.ML_q (by positivity) (by positivity)) h.averaged_area (by positivity)
          (by positivity)) (by positivity) (by positivity)
    _ = (2*24^2*1458*512) * (p.X^η)^8 * (p.N*p.meanPrice) := by
      rw [←p.mean_price_eq]
      ring
    _ ≤ 32000^2 * (p.X^η)^8 * (p.N*p.meanPrice) := by gcongr; norm_num
    _ = _ := by ring

def meanFactor : ℝ := 401*401^4*32000
omit h in
lemma meanFactor_pos : 0 < meanFactor := by unfold meanFactor; positivity

lemma mean_profile_le (ht : WattEnergy.Allowance (27*p.X) T) :
    p.D * Real.sqrt r * Real.sqrt p.Q * WattMean.profile η (scale r s p.C M L) p.Q (r*s) M L ≤
      meanFactor * T * (p.X^η)^8 * Real.sqrt p.N * Real.sqrt (p.meanPrice) := by
  let Y := scale r s p.C M L
  have hy : 0 < Y := h.scale_pos
  have hw : 1+Y ≤ 401*p.X^η := by linarith only [h.Z_one,show Y ≤ _ from h.scale_hi]
  have := p.dp
  have := h.Z_pos
  have := ht.pos
  have hp := WattMean.mainPower_nn η Y p.Q (r*s) M L
  calc
    _ = (1 + |Real.log Y|)*(1+Y)^4 *
        (p.D * Real.sqrt r * Real.sqrt p.Q * WattMean.mainPower η Y p.Q (r*s) M L) := by
      unfold WattMean.profile WattMean.front Y
      ring
    _ ≤ 401*T*(401*p.X^η)^4 * (32000*(p.X^η)^4*Real.sqrt p.N * Real.sqrt (p.meanPrice)) := by
      exact mul_le_mul (mul_le_mul (h.scale_log ht) (pow_le_pow_left₀ (by positivity) hw 4)
        (by positivity) (by positivity)) h.mean_power_le (by positivity) (by positivity)
    _ = _ := by unfold meanFactor; ring

end WattSum.Box.Dyad
end

/-! ### Ten -/

/-! Tenth derivative estimates for the completed frequency and logarithmic test. -/

noncomputable section
namespace WattSpec
open MeasureTheory Filter Finset
open Bfi47Spec.Watt
open scoped FourierTransform ContDiff Topology

def cap₈ (ξ : ℝ) := (1+|ξ|)^8
lemma cap₈_pos (ξ : ℝ) : 0 < cap₈ ξ := by unfold cap₈; positivity
def major₁₀ (K ξ : ℝ) := 16384 * K * (1+ξ^2)⁻¹ / cap₈ ξ
def tax₁₀ (K : ℝ) := 16384 * K * Real.pi
lemma major₁₀_nn {K : ℝ} (h : 0 ≤ K) (ξ : ℝ) : 0 ≤ major₁₀ K ξ := by
  have := cap₈_pos ξ
  unfold major₁₀
  positivity
lemma tax₁₀_nn {K : ℝ} (h : 0 ≤ K) : 0 ≤ tax₁₀ K := by unfold tax₁₀; positivity

structure Envelope₁₀ (f : ℝ → ℂ) (K : ℝ) : Prop where
  nn : 0 ≤ K
  smooth : ContDiff ℝ ∞ f
  zero : ∀ x ∉ Set.Icc (-8:ℝ) 8, f x = 0
  deriv : ∀ j ≤ 10, ∀ x ∈ Set.Icc (-8:ℝ) 8, ‖iteratedDeriv j f x‖ ≤ K

variable {K J : ℝ} {f : ℝ → ℂ}
lemma Envelope₁₀.all (h : Envelope₁₀ f K) {j : ℕ} (hj : j ≤ 10) (x : ℝ) :
    ‖iteratedDeriv j f x‖ ≤ K := by
  by_cases hx : x ∈ Set.Icc (-8:ℝ) 8
  · exact h.deriv j hj x hx
  · have he : f =ᶠ[𝓝 x] 0 :=
      (isClosed_Icc.isOpen_compl.eventually_mem hx).mono fun y hy => h.zero y hy
    rw [he.iteratedDeriv_eq,iteratedDeriv_const_zero,norm_zero]
    exact h.nn

lemma Envelope₁₀.inverse (h : Envelope₁₀ f K) :
    Integrable (𝓕 f) ∧ ∀ x : ℝ, f x = ∫ ξ : ℝ, wave (ξ*x) * 𝓕 f ξ := by
  obtain ⟨ha,hb⟩ := fourier_inv_c2_compact (by norm_num : (-8:ℝ) ≤ 8)
    (h.smooth.of_le (by norm_cast)) h.zero
  refine ⟨ha,fun x => (hb x).trans ?_⟩
  simp only [wave,Complex.ofReal_mul,mul_assoc]

lemma growth₁₀ (ξ : ℝ) :
    (1+ξ^2)*cap₈ ξ ≤ 512*(1+(2*Real.pi*|ξ|)^10) := by
  have hx := abs_nonneg ξ
  have hp : |ξ| ≤ 2 * Real.pi * |ξ| :=
    le_mul_of_one_le_left hx (by linarith [Real.pi_gt_three])
  unfold cap₈
  rcases le_total |ξ| 1 with h|h
  · have h₂ := pow_le_pow_left₀ hx h 2
    rw [sq_abs,one_pow] at h₂
    calc
      _ ≤ (1+1)*(1+1:ℝ)^8 := by gcongr
      _ ≤ _ := by linarith only [show 0 ≤ (2*Real.pi*|ξ|)^10 by positivity]
  · have h₂ := pow_le_pow_left₀ zero_le_one h 2
    rw [sq_abs,one_pow] at h₂
    calc
      _ ≤ (ξ^2+ξ^2)*(|ξ|+|ξ|)^8 := by gcongr
      _ = 512 * |ξ|^10 := by rw [←sq_abs ξ]; ring
      _ ≤ _ := by gcongr; exact (pow_le_pow_left₀ hx hp 10).trans (le_add_of_nonneg_left zero_le_one)

lemma Envelope₁₀.hat (h : Envelope₁₀ f K) (ξ : ℝ) : ‖𝓕 f ξ‖ ≤ major₁₀ K ξ := by
  obtain ⟨h₁,h₂⟩ := fourier_ck_decay (k := 10) (by norm_num : (-8:ℝ) ≤ 8) h.nn h.nn
    (h.smooth.of_le (by simp)) h.zero (by simpa using h.all (j := 0) (by norm_num)) (h.all le_rfl) ξ
  unfold major₁₀
  rw [le_div_iff₀ (cap₈_pos _),←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ = (1+ξ^2)*cap₈ ξ*‖𝓕 f ξ‖ := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (growth₁₀ ξ) (norm_nonneg _)).trans
      (by linarith only [h₁,h₂])

lemma Envelope₁₀.inverse_int (h : Envelope₁₀ f K) (x : ℝ) :
    Integrable (fun ξ => wave (ξ*x) * 𝓕 f ξ) := by
  have hcont : Continuous (fun ξ => wave (ξ*x)) :=
    smooth_wave.continuous.comp (continuous_id.mul continuous_const)
  exact h.inverse.1.bdd_mul (c := 1) hcont.aestronglyMeasurable
    (Eventually.of_forall fun _ => (norm_wave _).le)

theorem absorb₁₀ {ι : Type*} (s : Finset ι) (a : ι → ℂ) (x : ι → ℝ) (F : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Envelope₁₀ (F i) K)
    (h : ∀ ξ, ‖∑ i ∈ s, a i * (wave (ξ*x i) * 𝓕 (F i) ξ)‖ ≤ J * cap₈ ξ * major₁₀ K ξ) :
    ‖∑ i ∈ s, a i * F i (x i)‖ ≤ J * tax₁₀ K := by
  let g := fun i ξ => a i * (wave (ξ*x i) * 𝓕 (F i) ξ)
  have hg : ∀ i ∈ s, Integrable (g i) :=
    fun i hi => ((hf i hi).inverse_int (x i)).const_mul _
  have hi := integrable_finsetSum s hg
  have he : ∑ i ∈ s, a i * F i (x i) = ∫ ξ, ∑ i ∈ s, g i ξ := by
    rw [integral_finsetSum s hg]
    refine sum_congr rfl fun i h' => ?_
    rw [(hf i h').inverse.2,←integral_const_mul]
  rw [he]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono hi.norm (integrable_inv_one_add_sq.const_mul (J*(16384*K))) ?_).trans_eq ?_
  · intro ξ
    refine (h ξ).trans_eq ?_
    dsimp only [major₁₀]
    have := cap₈_pos ξ
    field_simp
  · rw [integral_const_mul,integral_univ_inv_one_add_sq]
    unfold tax₁₀
    ring




lemma modulation₁₀ (ξ η : ℝ) :
    (1+|-(ξ-η)|)^6 * (1+|-(ξ+η)|) ≤ cap₈ ξ * cap₈ η := by
  let Z := (1+|ξ|)*(1+|η|)
  have hz : 1 ≤ Z := one_le_mul_of_one_le_of_one_le
    (by linarith [abs_nonneg ξ]) (by linarith [abs_nonneg η])
  have h₁ : 1+|-(ξ-η)| ≤ Z := by
    rw [abs_neg]
    unfold Z
    linarith only [abs_sub ξ η,mul_nonneg (abs_nonneg ξ) (abs_nonneg η)]
  have h₂ : 1+|-(ξ+η)| ≤ Z := by
    rw [abs_neg]
    unfold Z
    linarith only [abs_add_le ξ η,mul_nonneg (abs_nonneg ξ) (abs_nonneg η)]
  have hp := one_pos.trans_le hz
  calc
    _ ≤ Z^6 * Z := by gcongr
    _ = Z^7 := (pow_succ Z 6).symm
    _ ≤ Z^8 := pow_le_pow_right₀ hz (by decide)
    _ = _ := by unfold Z cap₈; rw [mul_pow]

theorem separate_shift₁₀ {ι : Type*} {J K L : ℝ} (s : Finset ι) (a : ι → ℂ) (x b : ι → ℝ)
    (F G : ι → ℝ → ℂ) (hf : ∀ i ∈ s, Envelope₁₀ (F i) K) (hg : ∀ i ∈ s, Envelope₁₀ (G i) L)
    (h : ∀ ξ η, ‖∑ i ∈ s, a i * (𝓕 (F i) ξ * 𝓕 (G i) η) * wave ((ξ-η)*x i + η*b i)‖ ≤
      J * cap₈ ξ * major₁₀ K ξ * (cap₈ η * major₁₀ L η)) :
    ‖∑ i ∈ s, a i * G i (b i-x i) * F i (x i)‖ ≤ J * tax₁₀ L * tax₁₀ K := by
  refine absorb₁₀ (J := J * tax₁₀ L) s (fun i => a i * G i (b i-x i)) x F hf ?_
  intro ξ
  have h' : ∀ η, ‖∑ i ∈ s, (a i * (wave (ξ*x i) * 𝓕 (F i) ξ)) *
      (wave (η*(b i-x i)) * 𝓕 (G i) η)‖ ≤ J * cap₈ ξ * major₁₀ K ξ * cap₈ η * major₁₀ L η := by
    intro η
    refine le_trans ?_ ((h ξ η).trans_eq (by ring))
    apply le_of_eq
    apply congrArg (fun z : ℂ => ‖z‖)
    refine sum_congr rfl fun i hi => ?_
    rw [show (ξ-η)*x i + η*b i = ξ*x i+η*(b i-x i) by ring,wave_add]
    ring
  refine le_trans ?_ ((absorb₁₀ (J := J * cap₈ ξ * major₁₀ K ξ) s (fun i => a i * (wave (ξ*x i) * 𝓕 (F i) ξ))
    (fun i => b i-x i) G hg h').trans_eq (by ring))
  apply le_of_eq
  apply congrArg (fun z : ℂ => ‖z‖)
  refine sum_congr rfl fun i hi => ?_
  ring

theorem twist_ten :
    ∃ A : ℝ, 0 < A ∧ ∀ (L ξ : ℝ), |ξ| ≤ L → Envelope₁₀ (twist ξ) (A*(1+L)^10) := by
  obtain ⟨A,hA,h⟩ := jet_cut Real.contDiff_exp Real.contDiff_exp Real.hasDerivAt_exp 10
  refine ⟨A,hA,fun L ξ hξ => ?_⟩
  have hj := (h ξ).mono le_rfl (show A*(1+|ξ|)^10 ≤ A*(1+L)^10 by gcongr)
  exact ⟨hj.nn,hj.smooth,fun u hu => by rw [twist,cut_zero hu,zero_mul],hj.bound⟩


end WattSpec

namespace WattSum
open WattSpec Finset
open scoped ContDiff

namespace Data
variable {B : ℕ → ℝ} (a : Data B) (r s : ℕ) (x y : ℝ)

theorem zLog_ten (hB : ∀ j, 0 < B j) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : Data B) (r s : ℕ) (x y : ℝ), Envelope₁₀ (a.zLog r s x y) K := by
  let M := ∑ j ∈ range 11, B j
  have hM : 0 < M := sum_pos (fun i _ => hB i) (by simp)
  obtain ⟨C,hC,hc⟩ := jet_chain (Complex.ofRealCLM.contDiff.comp Real.contDiff_exp) 10
  refine ⟨C * M * (1+‖(1:ℂ)‖)^10,by positivity,fun a r s x y => ?_⟩
  let f := fun j => iteratedDeriv j (fun z => a.test r s x y z)
  let g := fun (j : ℕ) u => f j (Real.exp u)
  have hd (j : ℕ) : deriv (g j) = fun u => 1 * ((Real.exp u:ℂ) * g (j+1) u) := by
    funext u
    have h : HasDerivAt (f j) (f (j+1) (Real.exp u)) (Real.exp u) := by
      unfold f
      rw [iteratedDeriv_succ]
      exact (a.mixedBound.1 r s j x y _).hasDerivAt
    have hh := (h.scomp u (Real.hasDerivAt_exp u)).deriv
    simpa only [g,Function.comp_def,one_mul,Complex.real_smul] using hh
  have hv (j : ℕ) (hj : j ≤ 10) (u : ℝ) (_ : u ∈ Set.Icc (-8:ℝ) 8) : ‖g j u‖ ≤ M := by
    refine le_trans (b:=B j) ?_ (single_le_sum (f:=B) (fun i _ => (hB i).le)
      (mem_range.mpr (by omega)))
    simpa [g,f] using (a.mixedBound.2.2.2 r s 0 0 j).2 x y (Real.exp u)
  have hj := hc g 1 M hM.le (fun j => (a.z_smooth r s x y j).comp Real.contDiff_exp) hd hv
  have h0 : g 0 = a.zLog r s x y := by funext u; simp [g,f,zLog]
  rw [h0] at hj
  refine ⟨hj.nn,hj.smooth,fun u hu => ?_,hj.bound⟩
  by_contra hh
  have hv' := abs_le.mp (a.zLog_active r s x y hh)
  exact hu ⟨by linarith [hv'.1],by linarith [hv'.2]⟩

end Data
end WattSum
end

/-! ### SmoothCost -/

/-! A smooth row can be used at height max(q,M), including M larger than the level.
The quadratic estimate comes from the packet bound in Bfi47Spec.Watt. -/

noncomputable section
namespace WattSpec
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open Bfi47Spec.Watt Bfi47Spec.Weighted Bfi47Spec.Sparse Bfi47Spec.Exc
open Finset
open scoped ContDiff ComplexConjugate

variable {δ K T X b : ℝ} {q M : ℕ} {W : ℝ → ℂ} {S : Finset ℕ}

def aperture := 4 * Real.pi / (R15Spec.small * Real.exp (-8))

lemma aperture_one : 1 ≤ aperture := by
  unfold aperture
  rw [one_le_div (mul_pos R15Spec.small_pos (Real.exp_pos _))]
  have h : R15Spec.small * Real.exp (-8) ≤ 1 :=
    (mul_le_of_le_one_right R15Spec.small_pos.le
      (Real.exp_le_one_iff.mpr (by norm_num))).trans R15Spec.small_le_one
  linarith [Real.pi_gt_three]

lemma smooth_losses (hδ : 0 < δ) :
    ∃ E : ℝ, 0 < E ∧ ∀ X b : ℝ, 1 ≤ X → 1 ≤ b → b ≤ aperture * X^2 →
    1 + Real.log (max 1 b) ≤ E*X^δ ∧ ∃ τ : ℕ, (τ:ℝ) ≤ E*X^δ ∧
      ∀ m : ℕ, 0 < m → m ≤ ⌊b⌋₊^2 → m.divisors.card ≤ τ := by
  have ha := one_pos.trans_le aperture_one
  have hd : 0 < δ/4 := by positivity
  obtain ⟨k,hk,h⟩ := BettinChandee.divisor_bound _ hd
  let C := (aperture^2)^(δ/4)
  have hc : 0 < C := by unfold C; positivity
  refine ⟨1+(δ/4)⁻¹*C+k*C,by positivity,fun X b hx hb hb' => ?_⟩
  have hx' := one_pos.trans_le hx
  have hb'' := one_pos.trans_le hb
  have h₁ : b^2 ≤ aperture^2 * X^4 := by
    refine (pow_le_pow_left₀ hb''.le hb' 2).trans_eq (by ring)
  have h₂ : (b^2)^(δ/4) ≤ C * X^δ := by
    refine (Real.rpow_le_rpow (sq_nonneg _) h₁ hd.le).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_natCast_mul hx'.le]
    unfold C
    congr 2
    push_cast
    ring
  rw [add_mul,add_mul,one_mul,mul_assoc,mul_assoc]
  constructor
  · rw [max_eq_right hb]
    refine le_add_of_le_of_nonneg (add_le_add (Real.one_le_rpow hx hδ.le) ?_) (by positivity)
    exact (Real.log_le_log hb'' (le_self_pow₀ hb (by decide : (2:ℕ) ≠ 0))).trans
      ((log_le_rpow_const hd _ (one_le_pow₀ hb)).trans
        (mul_le_mul_of_nonneg_left h₂ (by positivity)))
  · refine ⟨⌊k*(C*X^δ)⌋₊,(Nat.floor_le (by positivity)).trans
      (le_add_of_nonneg_left (by positivity)),?_⟩
    intro m hm hmb
    refine Nat.le_floor ((h m hm).trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hd.le).trans h₂) hk.le))
    exact (Nat.cast_le.mpr hmb).trans (by push_cast; gcongr; exact Nat.floor_le hb''.le)

def top (q M : ℕ) := max (q:ℝ) M

lemma top_one [NeZero q] (M : ℕ) : 1 ≤ top q M :=
  le_max_of_le_left (by exact_mod_cast (show 1 ≤ q from NeZero.pos q))

lemma top_eq (q : ℕ) (hm : 1 ≤ M) : top q M = M * height q M := by
  have hm' : (0:ℝ) < M := by exact_mod_cast hm
  rw [top,height,mul_max_of_nonneg _ _ hm'.le,mul_one,mul_div_cancel₀ _ hm'.ne',max_comm]

def hole (q M : ℕ) := 1 / lowHeight (R15Spec.small / top q M) M

lemma hole_eq [NeZero q] (hm : 1 ≤ M) : hole q M = aperture * top q M * M := by
  have hm' : (0:ℝ) < M := by exact_mod_cast hm
  have ht := one_pos.trans_le (top_one (q:=q) M)
  unfold hole lowHeight aperture
  field_simp [R15Spec.small_pos.ne', (Real.exp_pos (-8)).ne', Real.pi_pos.ne']

lemma hole_cost [NeZero q] (hm : 1 ≤ M) :
    hole q M ≤ aperture * (((M:ℝ)+q)*M) := by
  rw [hole_eq hm,mul_assoc]
  have := aperture_one
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (max_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
      (le_add_of_nonneg_right (Nat.cast_nonneg _))) (Nat.cast_nonneg _)) (by linarith)

lemma hole_range [NeZero q] (hm : 1 ≤ M) :
    1 ≤ hole q M ∧ hole q M ≤ aperture * ((M:ℝ)*q)^2 := by
  have h₁ : (1:ℝ) ≤ M := by exact_mod_cast hm
  have h₂ : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from NeZero.pos q)
  rw [hole_eq hm,mul_assoc,sq]
  have hp := aperture_one
  refine ⟨one_le_mul_of_one_le_of_one_le hp (one_le_mul_of_one_le_of_one_le (top_one _) h₁),
    mul_le_mul_of_nonneg_left ?_ (by linarith)⟩
  have h₃ := le_mul_of_one_le_right (Nat.cast_nonneg M : (0:ℝ) ≤ M) h₂
  exact mul_le_mul (max_le (le_mul_of_one_le_left (Nat.cast_nonneg _) h₁) h₃) h₃
    (Nat.cast_nonneg _) (by positivity)

structure Row (S : Finset ℕ) (M : ℕ) (W : ℝ → ℂ) (K : ℝ) : Prop where
  one : 1 ≤ M
  nn : 0 ≤ K
  incl : ∀ m ∈ S, 1 ≤ m ∧ M ≤ 2*m ∧ m < 2*M
  zero : ∀ m : ℕ, 0 < m → m ∉ S → W m = 0
  diff : ContDiff ℝ 2 W
  supp : ∀ x ∉ Set.Icc ((M:ℝ)/2) (2*M), W x = 0
  deriv : ∀ j : ℕ, j ≤ 2 → ∀ x, ‖iteratedDeriv j W x‖ ≤ K * (M:ℝ)^(-(j:ℤ))

lemma Row.pos (h : Row S M W K) (m : ℕ) (hm : m ∈ S) : 0 < m := (h.incl m hm).1

lemma Row.bound (h : Row S M W K) (x : ℝ) : ‖W x‖ ≤ K := by
  simpa using h.deriv 0 (by decide) x

lemma Row.cost_eq (h : Row S M W K) (q : ℕ) (ε : ℤ) (F : ℝ → ℂ) :
    R15Spec.positiveCost q ε F S (fun m => W m) =
    R15Spec.positiveCost q ε F (Icc 1 ⌊2*(M:ℝ)⌋₊) (fun m => W m) := by
  have hp : R15Gram.packet ε F S (fun m => W m) =
      R15Gram.packet ε F (Icc 1 ⌊2*(M:ℝ)⌋₊) (fun m => W m) := by
    funext z
    refine sum_subset ?_ fun m hm hn => ?_
    · intro m hm
      exact mem_Icc.mpr ⟨h.pos m hm,Nat.le_floor
        (by exact_mod_cast (h.incl m hm).2.2.le)⟩
    · simp only [h.zero m (mem_Icc.mp hm).1 hn,zero_mul]
  rw [R15Spec.positiveCost,R15Spec.positiveCost,hp]

def fee (E : ℝ) := 54 + 18 * heightK * (850 * hatC2)^2 *
    (80 * heightK^2 * E + 4096 * heightK * E * aperture)

lemma fee_pos {E : ℝ} (h : 0 < E) : 0 < fee E := by
  have := one_pos.trans_le one_le_heightK
  have := one_pos.trans_le aperture_one
  unfold fee; positivity

set_option maxHeartbeats 500000 in
lemma pay_smooth {E L u v m n : ℝ}
    (he : 0 < E) (hl : 1 ≤ L) (hm : 0 < m) (hn : 0 < n)
    (hu' : u ≤ E * L) (hv' : v ≤ E * L)
    (hb : 0 ≤ b) (hb' : b ≤ aperture * ((m+n)*m)) :
    54 * K^2 * m + 18 * heightK * (850 * hatC2 * K)^2 * n⁻¹ *
      (80 * heightK^2 * u * m^2 + 4096 * heightK * v * b) ≤
      fee E * (K^2 * (L * (1+m/n) * m)) := by
  have h₁ := one_pos.trans_le one_le_heightK
  have h₂ := one_pos.trans_le hl
  have h₃ := one_pos.trans_le aperture_one
  have h₄ : m^2 ≤ (m+n)*m := by nlinarith
  have h₅ : m ≤ L*(1+m/n)*m := le_mul_of_one_le_left hm.le
    (one_le_mul_of_one_le_of_one_le hl (le_add_of_nonneg_right (by positivity)))
  calc
    _ ≤ 54 * K^2 * (L*(1+m/n)*m) + 18 * heightK * (850*hatC2*K)^2 * n⁻¹ *
        (80 * heightK^2 * (E*L) * ((m+n)*m) + 4096 * heightK * (E*L) *
          (aperture*((m+n)*m))) := by gcongr
    _ = _ := by unfold fee; field_simp; ring

def SmoothSieve (δ C : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (ε : ℤ), |ε| = 1 →
    ∀ {S : Finset ℕ} {M : ℕ} {W : ℝ → ℂ} {K : ℝ}, Row S M W K →
      weightedExceptionalCost q ε (top q M) S (fun m => conj (W m)) ≤
        C * (K * size δ q M)^2

theorem smooth_sieve (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧ SmoothSieve δ C := by
  obtain ⟨E,hE,h⟩ := smooth_losses hδ
  refine ⟨(exceptionalMinimum^2)⁻¹ * fee E,
    by have := exceptionalMinimum_pos; have := fee_pos hE; positivity,?_⟩
  intro q iq ε he S M W K hw
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hw.one
  have hq : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from NeZero.pos q)
  have h₁ := one_le_mul_of_one_le_of_one_le hm hq
  obtain ⟨hl,τ,hτ,hdiv⟩ := h _ _ h₁ (hole_range (q:=q) hw.one).1 (hole_range hw.one).2
  refine (weightedExceptionalCost_le_positiveCost q ε (top_one M) hw.pos
    (fun m => W m)).trans ?_
  rw [hw.cost_eq,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (positiveCost_smooth_le q hm hw.nn (top_one M) (by simp)
    (by simpa using he) le_rfl hw.diff hw.supp hw.deriv hdiv).trans ?_
  rw [mul_pow K (size ..),size,Real.sq_sqrt (by positivity)]
  exact pay_smooth hE (Real.one_le_rpow h₁ hδ.le) (one_pos.trans_le hm)
    (one_pos.trans_le hq) hl hτ
    (zero_le_one.trans (hole_range hw.one).1) (hole_cost hw.one)

end WattSpec
end

/-! ### SmoothTrace -/

/-! A bilinear trace with a smooth weight on the left and an arbitrary vector on the right. -/

noncomputable section
namespace WattSpec
open MeasureTheory Filter Finset Bfi47Scs Bfi47Spec.Weighted
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped ContDiff ComplexConjugate

def rem (q M N : ℕ) (X : ℝ) := max 1 (depth X / (top q M * height q N))
lemma rem_one (q M N : ℕ) (X : ℝ) : 1 ≤ rem q M N X := le_max_left ..
lemma rem_pos (q M N : ℕ) (X : ℝ) : 0 < rem q M N X := one_pos.trans_le (rem_one ..)

variable {q r s M N : ℕ} {S T : Finset ℕ} {W φ : ℝ → ℂ} {c d : ℕ → ℂ}
  {ε : ℤ} {A B K X C D U V δ θ : ℝ}

lemma pay_rem {a : ℝ} (q' : ℕ) [NeZero q'] (M N : ℕ) (X : ℝ)
    (ha : 0 ≤ a) (hb : a ≤ θ) :
    depth X ^ a ≤ rem q' M N X ^ θ * (top q' M ^ a * height q' N ^ a) := by
  have hm := one_pos.trans_le (top_one (q:=q') M)
  have hn := height_pos q' N
  have hx := one_pos.trans_le (depth_one X)
  have he := rem_pos q' M N X
  have h : depth X ≤ rem q' M N X * (top q' M * height q' N) :=
    (div_le_iff₀ (by positivity)).mp (le_max_right ..)
  refine (Real.rpow_le_rpow hx.le h ha).trans ?_
  rw [Real.mul_rpow he.le (by positivity),Real.mul_rpow hm.le hn.le]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (rem_one ..) hb) (by positivity)

lemma size_le {L : ℕ} (hδ : 0 ≤ δ) (hl : L ≤ M) (q : ℕ) : size δ q L ≤ size δ q M := by
  unfold size
  gcongr

lemma Row.low (hS : Row S M W U) : Slot (S.filter (· < M)) ((M+1)/2) := by
  have := hS.one
  refine ⟨by omega,fun m hm => ?_⟩
  obtain ⟨hm,hl⟩ := mem_filter.mp hm
  have := (hS.incl m hm).2.1
  rw [mem_Ico]; omega

lemma Row.high (hS : Row S M W U) : Slot (S.filter (¬ · < M)) M := by
  refine ⟨hS.one,fun m hm => ?_⟩
  obtain ⟨hm,hl⟩ := mem_filter.mp hm
  exact mem_Ico.mpr ⟨le_of_not_gt hl,(hS.incl m hm).2.2⟩

namespace Both
variable [NeZero (r*s)] (P : Both r s ε A)

lemma exc_int (hS : ∀ m ∈ S, 0 < m) (hT : Slot T N) (ht : Test φ K) (hX : 0 < X)
    (c d : ℕ → ℂ) :
    let _ := P.mΩ
    Integrable (P.summand X φ S T c d) (P.μ_exc 0) := by
  let _ := P.mΩ
  obtain ⟨hf,_,_,_⟩ :=
    scs_any_formula_split P.toScsAnyRes hX ht.smooth ht.supp hS hT.pos c d
  exact hf.mono_measure (le_trans (Measure.le_add_left le_rfl)
    (Measure.le_sum (fun j => P.μ_hol j + P.μ_reg j + P.μ_exc j) 0))

lemma split_exc (hS : Row S M W U) (hT : Slot T N) (ht : Test φ K)
    (hX : 0 < X) (c d : ℕ → ℂ) :
    P.exceptional X φ S T c d =
      P.exceptional X φ (S.filter (· < M)) T c d +
      P.exceptional X φ (S.filter (¬ · < M)) T c d := by
  let _ := P.mΩ
  have hl := P.exc_int hS.low.pos hT ht hX c d
  have hh := P.exc_int hS.high.pos hT ht hX c d
  unfold exceptional
  rw [←integral_add hl hh]
  refine integral_congr_ae (ae_of_all _ fun i => ?_)
  simp only [summand,packet]
  rw [←sum_filter_add_sum_filter_not S (· < M),map_add,add_mul,mul_add]

lemma smooth_regular (hS : Row S M W U) (hT : Slot T N) (ht : Test φ K)
    (hA : 0 ≤ A) (hX : 0 < X) (he : |ε| = 1) (hC : 0 < C) (hδ : 0 ≤ δ)
    (hd : RegularSieve δ C) (d : ℕ → ℂ) :
    ‖trace r s ε X φ S T (fun m => W m) d - P.exceptional X φ S T (fun m => W m) d‖ ≤
      4 * mult A K X * C * (U * size δ (r*s) M) * Real.sqrt (cost δ (r*s) N T d) := by
  let c : ℕ → ℂ := fun m => W m
  have hu := hS.nn
  have h₀ := mult_nn X hA ht.nn
  have sub {S' : Finset ℕ} {L : ℕ} (h' : Slot S' L) (hL : L ≤ M) :
      ‖trace r s ε X φ S' T c d - P.exceptional X φ S' T c d‖ ≤
        2 * mult A K X * C * (U * size δ (r*s) M) * Real.sqrt (cost δ (r*s) N T d) := by
    refine (P.regular_bound h' hT ht hA hX he hC hd c d).trans ?_
    have hpay : Real.sqrt (cost δ (r*s) L S' c) ≤ U * size δ (r*s) M :=
      (h'.pay hu (fun m _ => hS.bound m) _ _).trans
        (mul_le_mul_of_nonneg_left (size_le hδ hL _) hu)
    gcongr
  have hs : trace r s ε X φ S T c d = trace r s ε X φ (S.filter (· < M)) T c d +
      trace r s ε X φ (S.filter (¬ · < M)) T c d :=
    (sum_filter_add_sum_filter_not S (· < M) _).symm
  change ‖trace r s ε X φ S T c d - P.exceptional X φ S T c d‖ ≤ _
  rw [hs,P.split_exc hS hT ht hX,add_sub_add_comm]
  exact (norm_add_le ..).trans ((add_le_add (sub hS.low (by omega)) (sub hS.high le_rfl)).trans_eq
    (by ring))

theorem smooth_exc (hS : Row S M W U) (hT : Slot T N) (ht : Test φ K)
    (hA : 0 ≤ A) (hX : 0 < X) (he : |ε| = 1) (hC : 0 < C) (hD : 0 < D)
    (hs : SmoothSieve δ C) (hd : ExcSieve δ D) (hg : P.Gap θ) (d : ℕ → ℂ) :
    ‖P.exceptional X φ S T (fun m => W m) d‖ ≤ mult A K X * rem (r*s) M N X ^ θ *
      (Real.sqrt C * Real.sqrt D) * (U * size δ (r*s) M) * Real.sqrt (cost δ (r*s) N T d) := by
  let _ := P.mΩ
  let c : ℕ → ℂ := fun m => W m
  have hint := P.exc_int hS.pos hT ht hX c d
  have hl := P.exc_bound_L (top_one (q:=r*s) M) hS.pos c
  have hr := P.exc_bound_R (height_one (r*s) N) hT.pos d
  have he' : ε ≠ 0 := by rintro rfl; norm_num at he
  have h₀ := mult_nn X hA ht.nn
  have h₁ := rem_pos (r*s) M N X
  have hprod : ∀ᵐ i ∂P.μ_exc 0, ‖P.summand X φ S T c d i‖ ≤
      mult A K X * rem (r*s) M N X ^ θ *
        (top (r*s) M ^ P.a i * height (r*s) N ^ P.a i) *
        (‖packet P.B S c 0 i‖ * ‖packet P.B' T d 0 i‖) := by
    unfold Gap at hg
    filter_upwards [P.on_exc ht hA hX,P.exc_kernel,hg] with i hi hi' hig
    rw [summand,norm_mul,norm_mul,Complex.norm_conj,mul_assoc (mult ..)]
    exact mul_le_mul_of_nonneg_right (hi.trans (mul_le_mul_of_nonneg_left
      (pay_rem (r*s) M N X hi'.1 hig) h₀)) (by positivity)
  refine (cs_exc (a := P.a) (u := fun i => ‖packet P.B S c 0 i‖)
    (v := fun i => ‖packet P.B' T d 0 i‖) (one_pos.trans_le (top_one (q:=r*s) M))
    (height_pos (r*s) N) (by positivity) hint hl.1 hr.1
    (hl.2.trans (hs _ 1 (by norm_num) hS)) (hr.2.trans (hd _ ε he' hT d)) hprod).trans_eq ?_
  rw [Real.sqrt_mul hC.le,Real.sqrt_mul hD.le,
    Real.sqrt_sq (mul_nonneg hS.nn (size_nn ..))]
  ring

end Both

def premium (δ θ X : ℝ) (q M N : ℕ) :=
  (1+|Real.log X|)*(1+X)^4 * rem q M N X ^ θ * size δ q M * size δ q N

lemma premium_nn (δ θ X : ℝ) (q M N : ℕ) : 0 ≤ premium δ θ X q M N := by
  have := rem_pos q M N X
  unfold premium size
  positivity

def SmoothBound (δ θ C : ℝ) : Prop :=
  ∀ {r s : ℕ}, 0 < r → 0 < s → r.Coprime s →
    ∀ {ε : ℤ}, |ε| = 1 → ∀ {X : ℝ}, 0 < X →
    ∀ {M N : ℕ} {S T : Finset ℕ} {W : ℝ → ℂ} {U : ℝ}, Row S M W U → Slot T N →
    ∀ {d : ℕ → ℂ} {V : ℝ}, 0 ≤ V → coeffSq T d ≤ N*V^2 →
      ∀ {φ : ℝ → ℂ} {K : ℝ}, Test φ K →
    ‖trace r s ε X φ S T (fun m => W m) d‖ ≤ K * (C * U * V * premium δ θ X (r*s) M N)

lemma pay_sq (hv : 0 ≤ V) (hd : coeffSq T d ≤ N*V^2) (δ : ℝ) (q : ℕ) :
    Real.sqrt (cost δ q N T d) ≤ V * size δ q N := by
  unfold size cost
  rw [←Real.sqrt_sq hv,←Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_)
  ring

theorem Spectrum.smooth_bound (hg : Spectrum θ) (hθ : 0 ≤ θ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ SmoothBound δ θ C := by
  obtain ⟨A,hA,h⟩ := hg
  obtain ⟨C,hC,hreg⟩ := regular_sieve hδ hδ'
  obtain ⟨D,hD,hexc⟩ := exc_sieve hδ
  obtain ⟨F,hF,hsm⟩ := smooth_sieve hδ
  have h₀ : 0 < A := one_pos.trans_le hA
  have hk := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1024) r7_kernel_constant
  refine ⟨r7KernelConstant*A*(4*C+Real.sqrt F*Real.sqrt D),by positivity,?_⟩
  intro r s hr hs hrs ε he X hX M N S T W U hS hT d V hv hd φ K ht
  letI : NeZero (r*s) := ⟨(Nat.mul_pos hr hs).ne'⟩
  obtain ⟨P,hp⟩ := h r s hr hs hrs ε he
  have h₁ := mult_nn X h₀.le ht.nn
  have h₂ := Real.one_le_rpow (rem_one (r*s) M N X) hθ
  have h₃ := one_pos.trans_le h₂
  have hu := hS.nn
  have hsz := size_nn δ (r*s) M
  let Z := P.exceptional X φ S T (fun m => W m) d
  calc
    _ ≤ ‖trace r s ε X φ S T (fun m => W m) d - Z‖ + ‖Z‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := add_le_add (P.smooth_regular hS hT ht h₀.le hX he hC hδ.le hreg d)
        (P.smooth_exc hS hT ht h₀.le hX he hF hD hsm hexc hp d)
    _ ≤ mult A K X * rem (r*s) M N X ^ θ * (4*C+Real.sqrt F*Real.sqrt D) *
        (U * size δ (r*s) M) * Real.sqrt (cost δ (r*s) N T d) := by
      linarith only [mul_nonneg (sub_nonneg.mpr h₂)
        (show 0 ≤ 4 * mult A K X * C * (U * size δ (r*s) M) *
          Real.sqrt (cost δ (r*s) N T d) by positivity)]
    _ ≤ mult A K X * rem (r*s) M N X ^ θ * (4*C+Real.sqrt F*Real.sqrt D) *
        (U * size δ (r*s) M) * (V * size δ (r*s) N) := by
      gcongr
      exact pay_sq hv hd _ _
    _ = _ := by unfold premium mult; ring

end WattSpec
end

/-! ### Partition -/

/-! Smooth multiplicative partition, including the frequency 1.
The modulated row is uniform up to a quadratic loss in the Mellin parameter. -/

noncomputable section
namespace WattSpec
open Real Finset Filter
open scoped ContDiff ComplexConjugate Topology

def rho (x : ℝ) := smoothTransition (2-x)
def patch (x : ℝ) := rho x - rho (2*x)
def lane (M : ℕ) := Ico ((M+1)/2) (2*M)
def patchAt (M m : ℕ) : ℂ := patch ((m:ℝ)/M)

variable {x : ℝ} {M m : ℕ}

lemma rho_one (hx : x ≤ 1) : rho x = 1 := smoothTransition.one_of_one_le (by linarith)
lemma rho_zero (hx : 2 ≤ x) : rho x = 0 := smoothTransition.zero_of_nonpos (by linarith)
lemma rho_norm (x : ℝ) : ‖(rho x:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,rho,abs_of_nonneg (smoothTransition.nonneg _)]
  exact smoothTransition.le_one _

lemma patch_l (hx : x ≤ 1/2) : patch x = 0 := by
  rw [patch,rho_one (by linarith : x ≤ 1),rho_one (by linarith),sub_self]

lemma patch_r (hx : 2 ≤ x) : patch x = 0 := by
  rw [patch,rho_zero hx,rho_zero (by linarith),sub_self]

lemma patch_smooth : ContDiff ℝ ∞ (fun x => (patch x:ℂ)) := by
  have : ContDiff ℝ ∞ rho := smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  exact Complex.ofRealCLM.contDiff.comp (this.sub (this.comp (contDiff_const.mul contDiff_id)))

lemma lane_mem (_hM : 1 ≤ M) (hm : m ∈ lane M) : 1 ≤ m ∧ M ≤ 2*m ∧ m < 2*M := by
  rw [lane,mem_Ico] at hm
  omega

lemma patch_out (hM : 1 ≤ M) (hm : m ∉ lane M) : patch ((m:ℝ)/M) = 0 := by
  have h : (0:ℝ) < M := by exact_mod_cast hM
  rw [lane,mem_Ico] at hm
  rcases le_or_gt (2*M) m with h'|h'
  · exact patch_r ((le_div_iff₀ h).mpr (by exact_mod_cast h'))
  · have ha : 2 * (m:ℝ) ≤ M := by exact_mod_cast (show 2*m ≤ M by omega)
    exact patch_l ((div_le_iff₀ h).mpr (by linarith))

lemma patchAt_zero (hM : 1 ≤ M) (hm : m ∉ lane M) : patchAt M m = 0 := by
  rw [patchAt,patch_out hM hm,Complex.ofReal_zero]

lemma telescope (hm : 1 ≤ m) (j : ℕ) :
    ∑ i ∈ range (j+1), patchAt (2^i) m = (rho ((m:ℝ)/2^j):ℂ) := by
  induction j with
  | zero =>
    have h : (1:ℝ) ≤ m := by exact_mod_cast hm
    simp [patchAt,patch,rho_zero (by linarith : 2 ≤ 2*(m:ℝ))]
  | succ j ih =>
    rw [sum_range_succ,ih,patchAt,patch,Nat.cast_pow,Nat.cast_ofNat,
      show 2*((m:ℝ)/2^(j+1)) = (m:ℝ)/2^j by rw [pow_succ]; field_simp,
      Complex.ofReal_sub]
    ring

/-- Smooth extension of log(sqrt(x)) from x ≥ 1/2. -/
def guard (x : ℝ) := x + exp (-x) * smoothTransition (2-4*x)
def phase (x : ℝ) := log (guard x) / 2
def mixed (ξ x : ℝ) := (patch x:ℂ) * (cut x * wave (ξ*phase x))
def row (M : ℕ) (ξ t : ℝ) := mixed ξ ((M:ℝ)⁻¹*t)

lemma guard_pos (x : ℝ) : 0 < guard x := by
  unfold guard
  rcases lt_or_ge 0 x with hx|hx
  · exact add_pos_of_pos_of_nonneg hx (mul_nonneg (exp_pos _).le (smoothTransition.nonneg _))
  · rw [smoothTransition.one_of_one_le (by linarith),mul_one]
    linarith [Real.add_one_le_exp (-x)]

lemma phase_diff : ContDiff ℝ ∞ phase := by
  have h : ContDiff ℝ ∞ guard := by
    unfold guard
    exact contDiff_id.add ((contDiff_exp.comp contDiff_id.neg).mul
      (smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))))
  exact (h.log (fun x => (guard_pos x).ne')).div_const _

lemma mixed_eq (hx : 1/2 ≤ x) (hu : x ≤ 2) (ξ : ℝ) :
    mixed ξ x = (patch x:ℂ) * wave (ξ*log (sqrt x)) := by
  have hp : 0 ≤ x := by linarith
  rw [mixed,phase,guard,smoothTransition.zero_of_nonpos (by linarith),mul_zero,add_zero,
    Real.log_sqrt hp,cut_one (abs_le.mpr ⟨by linarith,by linarith⟩),one_mul]

lemma mixed_off (ξ : ℝ) (hx : x ∉ Set.Icc (1/2:ℝ) 2) : mixed ξ x = 0 := by
  have h : patch x = 0 := by
    rcases le_or_gt x (1/2) with h|h
    · exact patch_l h
    · exact patch_r (le_of_not_gt fun h' => hx ⟨h.le,h'.le⟩)
  rw [mixed,h,Complex.ofReal_zero,zero_mul]

lemma lane_ratio (hM : 1 ≤ M) (hm : m ∈ lane M) :
    1/2 ≤ (m:ℝ)/M ∧ (m:ℝ)/M ≤ 2 := by
  have h : (0:ℝ) < M := by exact_mod_cast hM
  obtain ⟨_,hl,hu⟩ := lane_mem hM hm
  have hh : (M:ℝ) ≤ 2*m := by exact_mod_cast hl
  exact ⟨(le_div_iff₀ h).mpr (by linarith),(div_le_iff₀ h).mpr (by exact_mod_cast hu.le)⟩

lemma row_eq (hM : 1 ≤ M) (hm : m ∈ lane M) (ξ : ℝ) :
    row M ξ m = patchAt M m * wave (ξ * shift M m) := by
  obtain ⟨hl,hu⟩ := lane_ratio hM hm
  rw [row,←div_eq_inv_mul,mixed_eq hl hu,patchAt,shift]

lemma mixed_jet :
    ∃ A : ℝ, 0 < A ∧ ∀ ξ, Jet (mixed ξ) 2 (A*(1+|ξ|)^2) := by
  obtain ⟨B,hB,h⟩ := jet_of_smooth patch_smooth 2
  obtain ⟨L,hL,h'⟩ := jet_cut phase_diff (contDiff_infty_iff_deriv.mp phase_diff).2
    (fun x => (phase_diff.differentiable (by simp) x).hasDerivAt) 2
  refine ⟨2^2*B*L,by positivity,fun ξ => ?_⟩
  exact (h.mul (h' ξ)).mono le_rfl (le_of_eq (by ring))

lemma mixed_bound {K ξ : ℝ} (h : Jet (mixed ξ) 2 K) (j : ℕ) (hj : j ≤ 2) (x : ℝ) :
    ‖iteratedDeriv j (mixed ξ) x‖ ≤ K := by
  by_cases hx : x ∈ Set.Icc (-8:ℝ) 8
  · exact h.bound _ hj _ hx
  · have e : mixed ξ =ᶠ[𝓝 x] 0 :=
      (isClosed_Icc.isOpen_compl.eventually_mem hx).mono fun y hy =>
        mixed_off _ (fun hh => hy ⟨by linarith [hh.1],by linarith [hh.2]⟩)
    rw [e.iteratedDeriv_eq,iteratedDeriv_const_zero,norm_zero]
    exact h.nn

theorem row_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ M : ℕ, 1 ≤ M → ∀ ξ, Row (lane M) M (row M ξ) (A*(1+|ξ|)^2) := by
  obtain ⟨A,hA,h⟩ := mixed_jet
  refine ⟨A,hA,fun M hM ξ => ?_⟩
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  refine ⟨hM,(h ξ).nn,fun _ h => lane_mem hM h,?_,?_,?_,?_⟩
  · intro m _ hh
    rw [row,←div_eq_inv_mul,mixed,patch_out hM hh,Complex.ofReal_zero,zero_mul]
  · exact ((h ξ).smooth.comp (contDiff_const.mul contDiff_id)).of_le (by norm_cast)
  · intro x hx
    rw [row,←div_eq_inv_mul]
    apply mixed_off
    exact fun h' => hx ⟨by linarith [(le_div_iff₀ hm).mp h'.1],(div_le_iff₀ hm).mp h'.2⟩
  · intro j hj x
    unfold row
    rw [iteratedDeriv_comp_const_smul ((h ξ).smooth.of_le (by simp)), norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),zpow_neg,zpow_natCast,inv_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (mixed_bound (h ξ) _ hj _) (by positivity)

end WattSpec
end

/-! ### Inversion -/

/-! Eighth derivative estimates for a smooth modulated row, paying also for two row derivatives. -/

noncomputable section
namespace WattSpec
open MeasureTheory Filter Finset
open Bfi47Spec.Watt
open scoped FourierTransform ContDiff Topology

def cap₆ (ξ : ℝ) := (1+|ξ|)^6
lemma cap₆_pos (ξ : ℝ) : 0 < cap₆ ξ := by unfold cap₆; positivity
def major₈ (K ξ : ℝ) := 4096 * K * (1+ξ^2)⁻¹ / cap₆ ξ
def tax₈ (K : ℝ) := 4096 * K * Real.pi
lemma major₈_nn {K : ℝ} (h : 0 ≤ K) (ξ : ℝ) : 0 ≤ major₈ K ξ := by
  have := cap₆_pos ξ
  unfold major₈
  positivity
lemma tax₈_nn {K : ℝ} (h : 0 ≤ K) : 0 ≤ tax₈ K := by unfold tax₈; positivity

structure Envelope₈ (f : ℝ → ℂ) (K : ℝ) : Prop where
  nn : 0 ≤ K
  smooth : ContDiff ℝ ∞ f
  zero : ∀ x ∉ Set.Icc (-8:ℝ) 8, f x = 0
  deriv : ∀ j ≤ 8, ∀ x ∈ Set.Icc (-8:ℝ) 8, ‖iteratedDeriv j f x‖ ≤ K

variable {K J : ℝ} {f : ℝ → ℂ}
lemma Envelope₈.all (h : Envelope₈ f K) {j : ℕ} (hj : j ≤ 8) (x : ℝ) :
    ‖iteratedDeriv j f x‖ ≤ K := by
  by_cases hx : x ∈ Set.Icc (-8:ℝ) 8
  · exact h.deriv j hj x hx
  · have he : f =ᶠ[𝓝 x] 0 :=
      (isClosed_Icc.isOpen_compl.eventually_mem hx).mono fun y hy => h.zero y hy
    rw [he.iteratedDeriv_eq,iteratedDeriv_const_zero,norm_zero]
    exact h.nn

lemma Envelope₈.inverse (h : Envelope₈ f K) :
    Integrable (𝓕 f) ∧ ∀ x : ℝ, f x = ∫ ξ : ℝ, wave (ξ*x) * 𝓕 f ξ := by
  obtain ⟨ha,hb⟩ := fourier_inv_c2_compact (by norm_num : (-8:ℝ) ≤ 8)
    (h.smooth.of_le (by norm_cast)) h.zero
  refine ⟨ha,fun x => (hb x).trans ?_⟩
  simp only [wave,Complex.ofReal_mul,mul_assoc]

lemma growth₈ (ξ : ℝ) :
    (1+ξ^2)*cap₆ ξ ≤ 128*(1+(2*Real.pi*|ξ|)^8) := by
  have hx := abs_nonneg ξ
  have hp : |ξ| ≤ 2 * Real.pi * |ξ| :=
    le_mul_of_one_le_left hx (by linarith [Real.pi_gt_three])
  unfold cap₆
  rcases le_total |ξ| 1 with h|h
  · have h₂ := pow_le_pow_left₀ hx h 2
    rw [sq_abs,one_pow] at h₂
    calc
      _ ≤ (1+1)*(1+1:ℝ)^6 := by gcongr
      _ ≤ _ := by linarith only [show 0 ≤ (2*Real.pi*|ξ|)^8 by positivity]
  · have h₂ := pow_le_pow_left₀ zero_le_one h 2
    rw [sq_abs,one_pow] at h₂
    calc
      _ ≤ (ξ^2+ξ^2)*(|ξ|+|ξ|)^6 := by gcongr
      _ = 128 * |ξ|^8 := by rw [←sq_abs ξ]; ring
      _ ≤ _ := by gcongr; exact (pow_le_pow_left₀ hx hp 8).trans (le_add_of_nonneg_left zero_le_one)

lemma Envelope₈.hat (h : Envelope₈ f K) (ξ : ℝ) : ‖𝓕 f ξ‖ ≤ major₈ K ξ := by
  obtain ⟨h₁,h₂⟩ := fourier_ck_decay (k := 8) (by norm_num : (-8:ℝ) ≤ 8) h.nn h.nn
    (h.smooth.of_le (by simp)) h.zero (by simpa using h.all (j := 0) (by norm_num)) (h.all le_rfl) ξ
  unfold major₈
  rw [le_div_iff₀ (cap₆_pos _),←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ = (1+ξ^2)*cap₆ ξ*‖𝓕 f ξ‖ := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (growth₈ ξ) (norm_nonneg _)).trans
      (by linarith only [h₁,h₂])

lemma Envelope₈.inverse_int (h : Envelope₈ f K) (x : ℝ) :
    Integrable (fun ξ => wave (ξ*x) * 𝓕 f ξ) := by
  have hcont : Continuous (fun ξ => wave (ξ*x)) :=
    smooth_wave.continuous.comp (continuous_id.mul continuous_const)
  exact h.inverse.1.bdd_mul (c := 1) hcont.aestronglyMeasurable
    (Eventually.of_forall fun _ => (norm_wave _).le)

theorem absorb₈ {ι : Type*} (s : Finset ι) (a : ι → ℂ) (x : ι → ℝ) (F : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Envelope₈ (F i) K)
    (h : ∀ ξ, ‖∑ i ∈ s, a i * (wave (ξ*x i) * 𝓕 (F i) ξ)‖ ≤ J * cap₆ ξ * major₈ K ξ) :
    ‖∑ i ∈ s, a i * F i (x i)‖ ≤ J * tax₈ K := by
  let g := fun i ξ => a i * (wave (ξ*x i) * 𝓕 (F i) ξ)
  have hg : ∀ i ∈ s, Integrable (g i) :=
    fun i hi => ((hf i hi).inverse_int (x i)).const_mul _
  have hi := integrable_finsetSum s hg
  have he : ∑ i ∈ s, a i * F i (x i) = ∫ ξ, ∑ i ∈ s, g i ξ := by
    rw [integral_finsetSum s hg]
    refine sum_congr rfl fun i h' => ?_
    rw [(hf i h').inverse.2,←integral_const_mul]
  rw [he]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono hi.norm (integrable_inv_one_add_sq.const_mul (J*(4096*K))) ?_).trans_eq ?_
  · intro ξ
    refine (h ξ).trans_eq ?_
    dsimp only [major₈]
    have := cap₆_pos ξ
    field_simp
  · rw [integral_const_mul,integral_univ_inv_one_add_sq]
    unfold tax₈
    ring



lemma modulation (ξ η : ℝ) :
    WattSpec.cap (-(ξ-η)) * (1+|-(ξ+η)|)^2 ≤ cap₆ ξ * cap₆ η := by
  rw [abs_neg]
  have h : (1+|ξ+η|)^2 ≤ (1+|ξ|)^2 * (1+|η|)^2 := by
    rw [←mul_pow]
    gcongr
    linarith only [abs_add_le ξ η,mul_nonneg (abs_nonneg ξ) (abs_nonneg η)]
  rw [show WattSpec.cap (-(ξ-η)) = WattSpec.cap (ξ-η) by simp only [WattSpec.cap,abs_neg]]
  refine (mul_le_mul (WattSpec.cap_sub ξ η) h (sq_nonneg _)
    (mul_nonneg (WattSpec.cap_pos _).le (WattSpec.cap_pos _).le)).trans_eq ?_
  unfold WattSpec.cap cap₆
  ring

theorem separate_shift {ι : Type*} {J K L : ℝ} (s : Finset ι) (a : ι → ℂ) (x b : ι → ℝ)
    (F G : ι → ℝ → ℂ) (hf : ∀ i ∈ s, Envelope₈ (F i) K) (hg : ∀ i ∈ s, Envelope₈ (G i) L)
    (h : ∀ ξ η, ‖∑ i ∈ s, a i * (𝓕 (F i) ξ * 𝓕 (G i) η) * wave ((ξ-η)*x i + η*b i)‖ ≤
      J * cap₆ ξ * major₈ K ξ * (cap₆ η * major₈ L η)) :
    ‖∑ i ∈ s, a i * G i (b i-x i) * F i (x i)‖ ≤ J * tax₈ L * tax₈ K := by
  refine absorb₈ (J := J * tax₈ L) s (fun i => a i * G i (b i-x i)) x F hf ?_
  intro ξ
  have h' : ∀ η, ‖∑ i ∈ s, (a i * (wave (ξ*x i) * 𝓕 (F i) ξ)) *
      (wave (η*(b i-x i)) * 𝓕 (G i) η)‖ ≤ J * cap₆ ξ * major₈ K ξ * cap₆ η * major₈ L η := by
    intro η
    refine le_trans ?_ ((h ξ η).trans_eq (by ring))
    apply le_of_eq
    apply congrArg (fun z : ℂ => ‖z‖)
    refine sum_congr rfl fun i hi => ?_
    rw [show (ξ-η)*x i + η*b i = ξ*x i+η*(b i-x i) by ring,wave_add]
    ring
  refine le_trans ?_ ((absorb₈ (J := J * cap₆ ξ * major₈ K ξ) s (fun i => a i * (wave (ξ*x i) * 𝓕 (F i) ξ))
    (fun i => b i-x i) G hg h').trans_eq (by ring))
  apply le_of_eq
  apply congrArg (fun z : ℂ => ‖z‖)
  refine sum_congr rfl fun i hi => ?_
  ring

theorem twist_long :
    ∃ A : ℝ, 0 < A ∧ ∀ (L ξ : ℝ), |ξ| ≤ L → Envelope₈ (twist ξ) (A*(1+L)^8) := by
  obtain ⟨A,hA,h⟩ := jet_cut Real.contDiff_exp Real.contDiff_exp Real.hasDerivAt_exp 8
  refine ⟨A,hA,fun L ξ hξ => ?_⟩
  have hj := (h ξ).mono le_rfl (show A*(1+|ξ|)^8 ≤ A*(1+L)^8 by gcongr)
  exact ⟨hj.nn,hj.smooth,fun u hu => by rw [twist,cut_zero hu,zero_mul],hj.bound⟩


end WattSpec

namespace WattSum
open WattSpec Finset
open scoped ContDiff

namespace Data
variable {B : ℕ → ℝ} (a : Data B) (r s : ℕ) (x y : ℝ)

theorem zLog_long (hB : ∀ j, 0 < B j) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : Data B) (r s : ℕ) (x y : ℝ), Envelope₈ (a.zLog r s x y) K := by
  let M := ∑ j ∈ range 9, B j
  have hM : 0 < M := sum_pos (fun i _ => hB i) (by simp)
  obtain ⟨C,hC,hc⟩ := jet_chain (Complex.ofRealCLM.contDiff.comp Real.contDiff_exp) 8
  refine ⟨C * M * (1+‖(1:ℂ)‖)^8,by positivity,fun a r s x y => ?_⟩
  let f := fun j => iteratedDeriv j (fun z => a.test r s x y z)
  let g := fun (j : ℕ) u => f j (Real.exp u)
  have hd (j : ℕ) : deriv (g j) = fun u => 1 * ((Real.exp u:ℂ) * g (j+1) u) := by
    funext u
    have h : HasDerivAt (f j) (f (j+1) (Real.exp u)) (Real.exp u) := by
      unfold f
      rw [iteratedDeriv_succ]
      exact (a.mixedBound.1 r s j x y _).hasDerivAt
    have hh := (h.scomp u (Real.hasDerivAt_exp u)).deriv
    simpa only [g,Function.comp_def,one_mul,Complex.real_smul] using hh
  have hv (j : ℕ) (hj : j ≤ 8) (u : ℝ) (_ : u ∈ Set.Icc (-8:ℝ) 8) : ‖g j u‖ ≤ M := by
    refine le_trans (b:=B j) ?_ (single_le_sum (f:=B) (fun i _ => (hB i).le)
      (mem_range.mpr (by omega)))
    simpa [g,f] using (a.mixedBound.2.2.2 r s 0 0 j).2 x y (Real.exp u)
  have hj := hc g 1 M hM.le (fun j => (a.z_smooth r s x y j).comp Real.contDiff_exp) hd hv
  have h0 : g 0 = a.zLog r s x y := by funext u; simp [g,f,zLog]
  rw [h0] at hj
  refine ⟨hj.nn,hj.smooth,fun u hu => ?_,hj.bound⟩
  by_contra hh
  have hv' := abs_le.mp (a.zLog_active r s x y hh)
  exact hu ⟨by linarith [hv'.1],by linarith [hv'.2]⟩

end Data
end WattSum
end

/-! ### Lane -/

/-! The shift in the second Mellin inversion makes its transform independent
of m. The resulting phase on m is a smooth row. -/

noncomputable section
namespace WattSpec
open Finset Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped ComplexConjugate FourierTransform

variable {δ θ R C K L U V H A : ℝ} {r s M N m n : ℕ} {T : Finset ℕ} {ε : ℤ}

lemma lane_shift (hM : 1 ≤ M) (hm : m ∈ lane M) : |shift M m| ≤ 1 := by
  obtain ⟨hl,hu⟩ := lane_ratio hM hm
  have hp : 0 < (m:ℝ)/M := by linarith
  have h₁ : ((m:ℝ)/M)⁻¹ ≤ 2 := (inv_le_comm₀ hp (by norm_num)).mpr (by linarith)
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h₂
  rw [shift,Real.log_sqrt hp.le]
  exact abs_le.mpr ⟨by linarith,by linarith [Real.log_le_sub_one_of_pos hp]⟩

lemma geom_lane (hr : 0 < r) (hs : 0 < s) (hC : 0 < C)
    (hM : 1 ≤ M) (hT : Slot T N) (hm : m ∈ lane M) (hn : n ∈ T) (ξ : ℝ) :
    geom r s ε (fun w => linear ξ (Real.log (w / scale r s C M N))) m n =
      ∑ c ∈ spanC C, kernel r s c ε m n * linear ξ (shift M m + shift N n - coord C c) := by
  have hp : 0 < m := (lane_mem hM hm).1
  unfold geom
  rw [tsum_eq_sum (s:=spanC C)]
  · exact sum_congr rfl fun c hc => term_eq hr hs hC (mem_Icc.mp hc).1
      hM hT.one hp (hT.pos _ hn) _
  intro c hc
  rcases Nat.eq_zero_or_pos c with h|h
  · simp [geomTerm,h]
  rw [term_eq hr hs hC h hM hT.one hp (hT.pos _ hn),linear]
  have hv : shift M m + shift N n - coord C c ∉ Set.Icc (-8:ℝ) 8 :=
    fun hh => hc (in_span hC h (by
      linarith [hh.1,(abs_le.mp (lane_shift hM hm)).2,(abs_le.mp (hT.shift_le hn)).2]))
  rw [cut_zero hv,zero_mul,mul_zero]

lemma wave_conj (x : ℝ) : conj (wave (-x)) = wave x := by
  simp [wave,←Complex.exp_conj, map_ofNat]

lemma triple_phase (α β x ξ η : ℝ) :
    wave ((ξ-η)*x+η*(2*α)) =
      wave ((ξ+η)*α) * wave ((ξ-η)*β) * wave (-(ξ-η)*(α+β-x)) := by
  rw [←wave_add,←wave_add]
  exact congrArg wave (by ring)

lemma trace_lane (hr : 0 < r) (hs : 0 < s) (hC : 0 < C)
    (hM : 1 ≤ M) (hT : Slot T N) (F : ℕ → ℝ → ℂ) (G : ℝ → ℂ) (d : ℕ → ℂ) (ξ η : ℝ) :
    ∑ m ∈ lane M, ∑ n ∈ T, ∑ c ∈ spanC C, (patchAt M m * curved r s M N C ε d m n c) *
       (𝓕 (F n) ξ * 𝓕 G η) * wave ((ξ-η)*coord C c + η*(2*shift M m)) =
      𝓕 G η * trace r s ε (scale r s C M N) (linear (-(ξ-η))) (lane M) T
        (fun m => row M (-(ξ+η)) m) (rtCoeff N F d ξ η) := by
  rw [trace,mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [geom_lane hr hs hC hM hT hm hn,mul_sum,mul_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [triple_phase (shift M m) (shift N n),row_eq hM hm,neg_mul (ξ+η),map_mul,wave_conj,
    rtCoeff,curved,linear,patchAt,Complex.conj_ofReal]
  ring

def logLane (r s M : ℕ) (C : ℝ) (ε : ℤ) (T : Finset ℕ)
    (d : ℕ → ℂ) (F : ℕ → ℝ → ℂ) (G : ℝ → ℂ) :=
  ∑ m ∈ lane M, ∑ n ∈ T, ∑ c ∈ spanC C,
    patchAt M m * d n * kernel r s c ε m n * G (2*shift M m-coord C c) * F n (coord C c)

lemma logLane_eq (hM : 1 ≤ M) (hT : Slot T N)
    (F : ℕ → ℝ → ℂ) (G : ℝ → ℂ) (d : ℕ → ℂ) (hf : ∀ n ∈ T, ∀ u, F n u ≠ 0 → |u| ≤ 2) :
    logLane r s M C ε T d F G =
      ∑ m ∈ lane M, ∑ n ∈ T, ∑ c ∈ spanC C,
        (patchAt M m * curved r s M N C ε d m n c) *
          G (2*shift M m - coord C c) * F n (coord C c) := by
  refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => sum_congr rfl fun c _ => ?_
  by_cases h : F n (coord C c) = 0
  · rw [h,mul_zero,mul_zero]
  have hv : |shift M m + shift N n - coord C c| ≤ 4 :=
    (abs_sub ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans
      (by linarith [lane_shift hM hm,hT.shift_le hn,hf n hn _ h]))
  rw [curved,cut_one hv,mul_one]
  ring

lemma separate_lane {J : ℝ} (M : ℕ) (T W : Finset ℕ) (a : ℕ → ℕ → ℕ → ℂ) (x : ℕ → ℝ)
    (F : ℕ → ℝ → ℂ) (G : ℝ → ℂ) (hf : ∀ n ∈ T, Envelope₈ (F n) K) (hg : Envelope₈ G L)
    (h : ∀ ξ η, ‖∑ m ∈ lane M, ∑ n ∈ T, ∑ c ∈ W, a m n c *
       (𝓕 (F n) ξ * 𝓕 G η) * wave ((ξ-η)*x c + η*(2*shift M m))‖ ≤
      J * cap₆ ξ * major₈ K ξ * (cap₆ η * major₈ L η)) :
    ‖∑ m ∈ lane M, ∑ n ∈ T, ∑ c ∈ W,
      a m n c * G (2*shift M m - x c) * F n (x c)‖ ≤ J * tax₈ L * tax₈ K := by
  have h' := separate_shift (J:=J) (K:=K) (L:=L) (lane M ×ˢ T ×ˢ W)
    (fun p => a p.1 p.2.1 p.2.2) (fun p => x p.2.2) (fun p => 2*shift M p.1)
    (fun p => F p.2.1) (fun _ => G) (fun p hp => hf _ (mem_product.mp (mem_product.mp hp).2).1)
    (fun _ _ => hg) (by simpa only [sum_product] using h)
  simpa only [sum_product] using h'

variable {F : ℕ → ℝ → ℂ} {d : ℕ → ℂ}

lemma right_cost (hF : ∀ n ∈ T, Envelope₈ (F n) K)
    (hd : coeffSq T d ≤ N*V^2) (ξ η : ℝ) :
    coeffSq T (rtCoeff N F d ξ η) ≤ N*(V*major₈ K ξ)^2 := by
  calc
    _ ≤ ∑ n ∈ T, ‖d n‖^2 * (major₈ K ξ)^2 := by
      refine sum_le_sum fun n hn => ?_
      rw [rtCoeff,norm_mul,norm_wave,mul_one,norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) ((hF n hn).hat ξ) 2) (sq_nonneg _)
    _ ≤ _ := by
      rw [←sum_mul,mul_pow V,←mul_assoc]
      exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)

set_option maxHeartbeats 600000 in
theorem lane_bound (hR : 0 < R) (h : SmoothBound δ θ R)
    (hH : 0 < H) (ht : ∀ ξ, Test (linear ξ) (H*cap ξ))
    (hA : 0 < A) (ha : ∀ M, 1 ≤ M → ∀ ξ, Row (lane M) M (row M ξ) (A*(1+|ξ|)^2))
    (hr : 0 < r) (hs : 0 < s) (hrs : r.Coprime s) (he : |ε| = 1) (hC : 0 < C)
    (hM : 1 ≤ M) (hT : Slot T N) (F : ℕ → ℝ → ℂ) (G : ℝ → ℂ) (d : ℕ → ℂ)
    (hf : ∀ n ∈ T, ∀ u, F n u ≠ 0 → |u| ≤ 2)
    (hk : 0 ≤ K) (hF : ∀ n ∈ T, Envelope₈ (F n) K) (hG : Envelope₈ G L)
    (hv : 0 ≤ V) (hd : coeffSq T d ≤ N*V^2) :
    ‖logLane r s M C ε T d F G‖ ≤
      H * R * A * V * premium δ θ (scale r s C M N) (r*s) M N * tax₈ L * tax₈ K := by
  rw [logLane_eq hM hT F G d hf]
  refine separate_lane _ _ _ _ _ F G hF hG ?_
  intro ξ η
  rw [trace_lane hr hs hC hM hT,norm_mul]
  have hv' := mul_nonneg hv (major₈_nn hk ξ)
  have hx := scale_pos hr hs hC hM hT.one
  have hp := premium_nn δ θ (scale r s C M N) (r*s) M N
  have h₁ := major₈_nn hk ξ
  have h₂ := major₈_nn hG.nn η
  have h₃ := h hr hs hrs he hx (ha M hM (-(ξ+η))) hT hv' (right_cost hF hd ξ η) (ht (-(ξ-η)))
  refine (mul_le_mul (hG.hat η) h₃ (norm_nonneg _) h₂).trans ?_
  let P := premium δ θ (scale r s C M N) (r*s) M N
  have hP : 0 ≤ P := hp
  calc
    _ = H*R*A*V*P*major₈ K ξ*major₈ L η * (cap (-(ξ-η))*(1+|-(ξ+η)|)^2) := by unfold P; ring
    _ ≤ H*R*A*V*P*major₈ K ξ*major₈ L η * (cap₆ ξ * cap₆ η) :=
      mul_le_mul_of_nonneg_left (modulation ξ η) (by positivity)
    _ = _ := by unfold P; ring

end WattSpec
end

/-! ### SmoothBlock -/

/-! The geometric trace bound for one sign and a smooth dyadic partition. -/

noncomputable section
namespace WattSum
open Finset MeasureTheory WattEnergy WattSpec
open scoped ContDiff

variable {B : ℕ → ℝ} {M N m n r s : ℕ} {S T : Finset ℕ} {σ : ℤ}
variable {δ θ V L R A K H J η : ℝ}

namespace Box
variable (p : Box)


lemma shifted_phase (hM : 1 ≤ M) (hm : m ∈ lane M) (s : ℕ) (σ : ℤ) (y x : ℝ) :
    p.tone σ s M y * Real.exp (2*shift M m - x) = p.tone σ s m y * Real.exp (-x) := by
  rw [sub_eq_add_neg,Real.exp_add,two_mul,Real.exp_add,exp_shift hM (lane_mem hM hm).1,
      Real.mul_self_sqrt (by positivity),tone,tone]
  by_cases hs : s = 0
  · simp [hs]
  have := p.cp
  have : 0 < M := hM
  field_simp

lemma shifted_wave (a : Data B) (hM : 1 ≤ M) (hm : m ∈ lane M)
    (σ : ℤ) (s r n : ℕ) (y x : ℝ) :
    p.leftWave σ s y M (2*shift M m-x) * p.rightWave a r s y n x =
    p.leftWave σ s y m (-x) * p.rightWave a r s y n x := by
  by_cases h : p.rightWave a r s y n x = 0
  · rw [h,mul_zero,mul_zero]
  have hx := a.zLog_active r s (n/p.N) y (u:=x) h
  have h' := lane_shift hM hm
  have hx' : |2*shift M m - x| ≤ 4 := by
    rw [abs_le] at hx h' ⊢
    constructor <;> linarith [hx.1,hx.2,h'.1,h'.2]
  rw [leftWave,twist,cut_one hx',p.shifted_phase hM hm,leftWave,twist,
    cut_one (by rw [abs_neg]; linarith)]

def smoothBlock (a : Data B) (σ : ℤ) (r s M : ℕ) (T : Finset ℕ) (d : ℕ → ℂ) :=
  ∑ m ∈ lane M, ∑ n ∈ T, patchAt M m * d n * p.column a (σ*m) n r s

lemma smoothBlock_eq (a : Data B) (hr : 0 < r) (hσ : |σ| = 1) (s : ℕ)
    (hM : 1 ≤ M) (T : Finset ℕ) (d : ℕ → ℂ) :
    p.smoothBlock a σ r s M T d = ((p.D*Real.sqrt r:ℝ):ℂ) *
      ∫ y in ys, logLane r s M p.C (σ*a.sign) T d (p.rightWave a r s y)
        (p.leftWave σ s y M) := by
  let f := fun m n c y => patchAt M m * d n * WattSpec.kernel r s c (σ*a.sign) m n *
    p.leftWave σ s y m (-coord p.C c) * p.rightWave a r s y n (coord p.C c)
  have hi (m n c : ℕ) : IntegrableOn (f m n c) ys := by
    have hh := p.wave_continuous a σ r s m n (coord p.C c)
    simp only [f,mul_assoc (patchAt M m * d n * WattSpec.kernel r s c (σ*a.sign) m n)]
    exact (continuous_const.mul hh).integrableOn_Icc
  have h₁ (m n : ℕ) : IntegrableOn (fun y => ∑ c ∈ spanC p.C, f m n c y) ys :=
    integrable_finsetSum _ fun c _ => hi m n c
  have h₂ (m : ℕ) : IntegrableOn (fun y => ∑ n ∈ T, ∑ c ∈ spanC p.C, f m n c y) ys :=
    integrable_finsetSum _ fun n _ => h₁ m n

  have hlog (y : ℝ) : logLane r s M p.C (σ*a.sign) T d (p.rightWave a r s y)
        (p.leftWave σ s y M) = ∑ m ∈ lane M, ∑ n ∈ T, ∑ c ∈ spanC p.C, f m n c y := by
    refine sum_congr rfl fun m hm => sum_congr rfl fun n _ => sum_congr rfl fun c _ => ?_
    unfold f
    rw [mul_assoc (patchAt M m * d n * WattSpec.kernel r s c (σ*a.sign) m n),
      p.shifted_wave a hM hm,mul_assoc (patchAt M m * d n * WattSpec.kernel r s c (σ*a.sign) m n)]
  simp_rw [hlog]
  rw [integral_finsetSum (lane M) (fun m _ => h₂ m),mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum T (fun n _ => h₁ m n),mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [integral_finsetSum (spanC p.C) (fun c _ => hi m n c),mul_sum,p.col_span,mul_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [p.term_exact a hr (mem_Icc.mp hc).1 hσ]
  simp only [f,mul_assoc (patchAt M m * d n * WattSpec.kernel r s c (σ*a.sign) m n),integral_const_mul]
  ring

lemma smooth_slot (a : Data B)
    (hR : 0 < R) (h : SmoothBound δ θ R)
    (hH : 0 < H) (ht : ∀ ξ, WattSpec.Test (linear ξ) (H*cap ξ))
    (hJ : 0 < J) (hj : ∀ M, 1 ≤ M → ∀ ξ, Row (lane M) M (row M ξ) (J*(1+|ξ|)^2))
    (hK : 0 < K) (hf : ∀ (r s : ℕ) (x y : ℝ), Envelope₈ (a.zLog r s x y) K)
    (_hA : 0 < A) (hg : ∀ L ξ, |ξ| ≤ L → Envelope₈ (twist ξ) (A*(1+L)^8))
    (hr : 0 < r) (hs : s ∈ band p.S) (hrs : r.Coprime s) (hσ : |σ| = 1)
    (hM : 1 ≤ M) (hT : Slot T N) (hw : (M:ℝ) ≤ p.window η)
    {d : ℕ → ℂ} (hv : 0 ≤ V) (hd : Goldbach.Dyadic2k.HighModulus.BilateralLocal.coeffSq T d ≤ N*V^2) :
    ‖p.smoothBlock a σ r s M T d‖ ≤ p.D * Real.sqrt r *
      (H * R * J * V * premium δ θ (scale r s p.C M N) (r*s) M N *
        tax₈ (A*(1+45*p.X^η)^8) * tax₈ K * 2) := by
  have hs' : 0 < s := (mem_Icc.mp (band_sub _ hs)).1
  have he : |σ*a.sign| = 1 := by rw [abs_mul,hσ,one_mul]; rcases a.hs with h'|h' <;> simp [h']
  rw [p.smoothBlock_eq a hr hσ _ hM,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg p.dp.le (Real.sqrt_nonneg _))]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg p.dp.le (Real.sqrt_nonneg _))
  rw [show (2:ℝ) = volume.real ys by rw [ys,Real.volume_real_Icc]; norm_num]
  refine norm_setIntegral_le_of_norm_le_const (by rw [ys,Real.volume_Icc]; exact ENNReal.ofReal_lt_top) ?_
  intro y hy
  exact lane_bound hR h hH ht hJ hj hr hs' hrs he p.cp hM hT _ _ _
    (fun _ _ _ hh => a.zLog_active _ _ _ _ hh) hK.le
    (fun n _ => hf _ _ _ _) (hg _ _ (p.tone_le hs hσ hw hy)) hv hd

end Box
end WattSum
end
