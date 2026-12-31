import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1ArchPrep
-- SPDX-License-Identifier: Apache-2.0

/-! ### PhaseWave -/

/-! Retaining a real additive phase with polynomial dependence on its coefficient. -/

noncomputable section
namespace Bfi47

open Finset MeasureTheory Filter Goldbach.Dyadic2k.HighModulus
open scoped Classical FourierTransform SchwartzMap ContDiff


def phaseScale (a : ℤ) (M k : ℕ) : ℝ := a / ((k:ℝ)*M)
def phased (c t : ℝ) : ℂ :=
  𝓕 (dispPhiS : ℝ → ℂ) t * crossCuspExp (c*t)

lemma phased_norm (c t : ℝ) : ‖phased c t‖ = ‖𝓕 (dispPhiS : ℝ → ℂ) t‖ := by
  rw [phased,norm_mul,crossCuspExp_norm,mul_one]

lemma phase_eq (a : ℤ) (M k L : ℕ) (h : ℤ) (hm : 0 < M) :
    phased (phaseScale a M k) (h*M/(L:ℝ)) =
      𝓕 (dispPhiS : ℝ → ℂ) ((h:ℝ)*M/(L:ℝ)) * crossCuspExp ((a:ℝ)*h/((k:ℝ)*L)) := by
  unfold phased phaseScale
  congr 2
  rw [div_mul_div_comm,mul_assoc (k:ℝ),mul_comm (M:ℝ),←mul_assoc,←mul_assoc,mul_div_mul_right _ _
    (Nat.cast_pos.mpr hm).ne']

lemma phased_smooth (c : ℝ) : ContDiff ℝ ∞ (phased c) := by
  have heq : 𝓕 (dispPhiS : ℝ → ℂ) = ⇑(𝓕 dispPhiS : 𝓢(ℝ, ℂ)) :=
    (SchwartzMap.fourier_coe dispPhiS).symm
  unfold phased crossCuspExp
  rw [heq]
  exact ((𝓕 dispPhiS).smooth _).mul (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id))))

lemma phase_deriv (j : ℕ) (c t : ℝ) :
    ‖iteratedDeriv j (fun t => crossCuspExp (c*t)) t‖ = (2*Real.pi*|c|)^j := by
  let z : ℂ := 2*Real.pi*Complex.I*c
  have he (t : ℝ) : crossCuspExp (c*t) = Complex.exp (z*t) := by
    unfold crossCuspExp z
    simp only [Complex.ofReal_mul,mul_assoc]
  rw [funext he, Bfi47Spec.Bilinear.iteratedDeriv_cexp_linear,norm_mul,←he,
    crossCuspExp_norm,mul_one,norm_pow]
  unfold z
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,
    Complex.norm_I,mul_one,Complex.norm_ofNat]

lemma phased_decay (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ c t : ℝ, ‖iteratedDeriv j (phased c) t‖ * |t|^j ≤
      C*(1+|c|)^j := by
  have hD (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ,
      ‖iteratedDeriv k (𝓕 (dispPhiS : ℝ → ℂ)) u‖ * |u| ^ j ≤ C := by
    obtain ⟨C,hc,h⟩ := schwartz_fourier_deriv_decay dispPhiS k j
    refine ⟨C,hc,fun u => ?_⟩
    refine (mul_le_mul_of_nonneg_right (h u) (by positivity : 0 ≤ |u|^j)).trans ?_
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
      (le_add_of_nonneg_left zero_le_one) j) (by positivity)).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  choose D hd hd' using hD
  let G (k : ℕ) := (j.choose k:ℝ)*D k*(2*Real.pi)^(j-k)
  have hg (k : ℕ) : 0 ≤ G k := by unfold G; have := hd k; positivity
  refine ⟨1+∑ k ∈ range (j+1), G k,add_pos_of_pos_of_nonneg one_pos (sum_nonneg (fun k _ => hg k)),?_⟩
  intro c t
  have hf : ContDiff ℝ ∞ (𝓕 (dispPhiS : ℝ → ℂ)) := by
    rw [←SchwartzMap.fourier_coe]
    exact (𝓕 dispPhiS).smooth _
  have he : ContDiff ℝ ∞ (fun t => crossCuspExp (c*t)) := 
    Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)))
  rw [show phased c = (𝓕 (dispPhiS : ℝ → ℂ)) * (fun t => crossCuspExp (c*t)) from rfl,
    iteratedDeriv_mul (hf.contDiffAt.of_le (by simp)) (he.contDiffAt.of_le (by simp))]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le ..) (by positivity : 0 ≤ |t|^j)).trans ?_
  rw [add_mul,sum_mul,sum_mul]
  refine le_add_of_nonneg_of_le (by positivity) (sum_le_sum fun k _ => ?_)
  rw [norm_mul,norm_mul,Complex.norm_natCast,phase_deriv,mul_pow]
  have h : |c|^(j-k) ≤ (1+|c|)^j :=
    (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) (Nat.sub_le ..))
  refine le_trans (le_of_eq ?_) (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hd' k t) (Nat.cast_nonneg (j.choose k))) (by positivity : 0 ≤ (2*Real.pi)^(j-k)))
    h (by positivity) (hg k))
  ring

end Bfi47
end

/-! ### PhaseMellin -/

/- Adapted from BfiS1Prep and BfiS1ArchPrep in the BFI 1986 formalization
   of the Goldbach-Proofs contributors (Apache-2.0). -/

namespace Bfi47

open Finset ArithmeticFunction Filter MeasureTheory Set Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap Classical

noncomputable section

/-- Signed Stirling-like coefficients for `d^k / dv^k [F(y e^{-v})]`. -/
private def stirlingNeg : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => 0
  | n + 1, j + 1 => -(((j + 1 : ℕ) : ℝ) * stirlingNeg n (j + 1) + stirlingNeg n j)

private theorem stirlingNeg_eq_zero_of_lt {n j : ℕ} (h : n < j) : stirlingNeg n j = 0 := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j' => rfl
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j' =>
      dsimp only [stirlingNeg]
      rw [ih (by omega), ih (by omega)]; ring

private theorem contDiff_infty_iteratedDeriv {F : ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (j : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv j F) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hF
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

private theorem iteratedDeriv_comp_mul_exp_neg {F : ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (y : ℝ) (k : ℕ) :
    ∀ v : ℝ,
      iteratedDeriv k (fun t : ℝ => F (y * Real.exp (-t))) v =
        ∑ j ∈ Finset.range (k + 1),
          (stirlingNeg k j : ℂ) * iteratedDeriv j F (y * Real.exp (-v)) *
            (((y * Real.exp (-v)) ^ j : ℝ) : ℂ) := by
  have harg : ∀ v : ℝ, HasDerivAt (fun t : ℝ => y * Real.exp (-t)) (-(y * Real.exp (-v))) v := by
    intro v
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1 : ℝ) v := (hasDerivAt_id v).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-v) * (-1)) v := h1.exp
    simpa [mul_comm, mul_left_comm, mul_assoc] using h2.const_mul y
  induction k with
  | zero =>
    intro v; simp [stirlingNeg]
  | succ k ih =>
    intro v
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun t : ℝ => F (y * Real.exp (-t))) =
        fun t : ℝ => ∑ j ∈ Finset.range (k + 1),
          (stirlingNeg k j : ℂ) * iteratedDeriv j F (y * Real.exp (-t)) *
            (((y * Real.exp (-t)) ^ j : ℝ) : ℂ) := funext ih
    rw [hfun]
    have hterm_deriv (j : ℕ) :
        HasDerivAt
          (fun t : ℝ => (stirlingNeg k j : ℂ) * iteratedDeriv j F (y * Real.exp (-t)) *
            (((y * Real.exp (-t)) ^ j : ℝ) : ℂ))
          (-((stirlingNeg k j : ℂ) * iteratedDeriv (j + 1) F (y * Real.exp (-v)) *
              (((y * Real.exp (-v)) ^ (j + 1) : ℝ) : ℂ)) -
            ((j : ℕ) : ℂ) * (stirlingNeg k j : ℂ) * iteratedDeriv j F (y * Real.exp (-v)) *
              (((y * Real.exp (-v)) ^ j : ℝ) : ℂ)) v := by
      have hFj_sm : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv j F) := contDiff_infty_iteratedDeriv hF j
      have hd1 : HasDerivAt (fun t : ℝ => iteratedDeriv j F (y * Real.exp (-t)))
          (iteratedDeriv (j + 1) F (y * Real.exp (-v)) * ((-(y * Real.exp (-v)) : ℝ) : ℂ)) v := by
        have hda : HasDerivAt (iteratedDeriv j F) (iteratedDeriv (j + 1) F (y * Real.exp (-v))) (y * Real.exp (-v)) := by
          rw [iteratedDeriv_succ]
          exact (hFj_sm.differentiable (by decide) _).hasDerivAt
        have hcomp := hda.scomp v (harg v)
        have heq : (-(y * Real.exp (-v))) • iteratedDeriv (j + 1) F (y * Real.exp (-v)) =
            iteratedDeriv (j + 1) F (y * Real.exp (-v)) * ((-(y * Real.exp (-v)) : ℝ) : ℂ) := by
          rw [Complex.real_smul]; ring
        exact heq ▸ hcomp
      have hd2 : HasDerivAt (fun t : ℝ => (((y * Real.exp (-t)) ^ j : ℝ) : ℂ))
          ((((-(j : ℝ)) * (y * Real.exp (-v)) ^ j : ℝ) : ℂ)) v := by
        have hp : HasDerivAt (fun t : ℝ => (y * Real.exp (-t)) ^ j)
            ((j : ℝ) * (y * Real.exp (-v)) ^ (j - 1) * (-(y * Real.exp (-v)))) v := (harg v).pow j
        have heq : (j : ℝ) * (y * Real.exp (-v)) ^ (j - 1) * (-(y * Real.exp (-v))) =
            (-(j : ℝ)) * (y * Real.exp (-v)) ^ j := by
          cases j with
          | zero => simp
          | succ j' => simp only [Nat.add_sub_cancel, pow_succ]; ring
        rw [heq] at hp
        exact hp.ofReal_comp
      have hmul := (hd1.const_mul (stirlingNeg k j : ℂ)).mul hd2
      convert hmul using 1
      push_cast; rw [pow_succ]; push_cast; ring
    have hsum_d := HasDerivAt.fun_sum (u := Finset.range (k + 1)) fun j _ => hterm_deriv j
    rw [hsum_d.deriv, Finset.sum_sub_distrib]
    have hsum1 :
        (∑ j ∈ Finset.range (k + 1),
          -((stirlingNeg k j : ℂ) * iteratedDeriv (j + 1) F (y * Real.exp (-v)) *
            (((y * Real.exp (-v)) ^ (j + 1) : ℝ) : ℂ))) =
        ∑ m ∈ Finset.range (k + 2),
          if m = 0 then 0 else
            -((stirlingNeg k (m - 1) : ℂ) * iteratedDeriv m F (y * Real.exp (-v)) *
              (((y * Real.exp (-v)) ^ m : ℝ) : ℂ)) := by
      symm
      rw [Finset.sum_range_succ']
      simp
    have hsum2 :
        (∑ j ∈ Finset.range (k + 1),
          ((j : ℕ) : ℂ) * (stirlingNeg k j : ℂ) * iteratedDeriv j F (y * Real.exp (-v)) *
            (((y * Real.exp (-v)) ^ j : ℝ) : ℂ)) =
        ∑ m ∈ Finset.range (k + 2),
          ((m : ℕ) : ℂ) * (stirlingNeg k m : ℂ) * iteratedDeriv m F (y * Real.exp (-v)) *
            (((y * Real.exp (-v)) ^ m : ℝ) : ℂ) := by
      symm
      rw [Finset.sum_range_succ, stirlingNeg_eq_zero_of_lt (Nat.lt_succ_self k)]
      simp
    rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    cases m with
    | zero => simp [stirlingNeg]
    | succ m' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, stirlingNeg]
      push_cast; ring

/-- Arbitrary-order Fourier IBP on `[-1, 5]`: for any smooth `ψ` supported in `[-1, 5]` and `ξ ≠ 0`,
`∫ e(-ξ v) ψ(v) dv = (-c⁻¹)^m * ∫ e(-ξ v) iteratedDeriv m ψ v dv` with `c = -2 π i ξ`. -/
private theorem fourier_ibp_Icc_neg1_5 {ψ : ℝ → ℂ} (hψ_sm : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_supp : ∀ v ∉ Set.Icc (-1 : ℝ) 5, ψ v = 0) {ξ : ℝ} (hξ : ξ ≠ 0) (m : ℕ) :
    let eξ : ℝ → ℂ := fun v => Complex.exp (-(2 * Real.pi * Complex.I * (v : ℂ) * (ξ : ℂ)))
    let c : ℂ := -(2 * Real.pi * Complex.I * (ξ : ℂ))
    (∫ v : ℝ, eξ v * ψ v) = (-c⁻¹) ^ m * ∫ v : ℝ, eξ v * iteratedDeriv m ψ v := by
  intro eξ c
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero) (by exact_mod_cast hξ))
  have heξ_deriv : ∀ v : ℝ, HasDerivAt (fun t : ℝ => c⁻¹ * eξ t) (eξ v) v := by
    intro v
    have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c v := by
      simpa using ((hasDerivAt_id v).ofReal_comp).const_mul c
    have h2 : HasDerivAt eξ (eξ v * c) v := by
      have heq : eξ = fun t : ℝ => Complex.exp (c * (t : ℂ)) := by
        funext t; dsimp only [eξ, c]; congr 1; ring
      rw [heq]; exact h1.cexp
    convert h2.const_mul c⁻¹ using 1
    field_simp [hc_ne]
  have hstep : ∀ (f : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) f → (∀ v ∉ Set.Icc (-1 : ℝ) 5, f v = 0) →
      (∫ v : ℝ, eξ v * f v) = (-c⁻¹) * ∫ v : ℝ, eξ v * deriv f v := by
    intro f hf_sm hf_supp
    have hf'_supp : ∀ v ∉ Set.Icc (-1 : ℝ) 5, deriv f v = 0 := by
      intro v hv
      have hev : f =ᶠ[nhds v] 0 := Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hv) hf_supp
      rw [hev.deriv_eq]; exact deriv_const v (0 : ℂ)
    have hprod_d : ∀ v : ℝ, HasDerivAt (fun t : ℝ => (c⁻¹ * eξ t) * f t)
        (eξ v * f v + c⁻¹ * (eξ v * deriv f v)) v := by
      intro v
      have h := (heξ_deriv v).mul (hf_sm.differentiable (by decide) v).hasDerivAt
      convert h using 1; ring
    have heξ_cont : Continuous eξ := by dsimp only [eξ]; fun_prop
    have hf'_cont : Continuous (deriv f) := hf_sm.continuous_deriv (by simp)
    have hint_sub : ∀ (g : ℝ → ℂ), Continuous g → (∀ v ∉ Set.Icc (-1 : ℝ) 5, g v = 0) →
        (∫ v : ℝ, g v) = ∫ v in (-2 : ℝ)..(6 : ℝ), g v := by
      intro g hg_cont hg_supp
      have h1 : (∫ v : ℝ, g v) = ∫ v in Set.Ioc (-2 : ℝ) 6, g v := by
        symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => hg_supp v ?_
        intro hm; apply hv; exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
      rw [h1, intervalIntegral.integral_of_le (by norm_num)]
    have hftc : (∫ v in (-2 : ℝ)..(6 : ℝ), (eξ v * f v + c⁻¹ * (eξ v * deriv f v))) = 0 := by
      have hcont : Continuous (fun v => eξ v * f v + c⁻¹ * (eξ v * deriv f v)) :=
        (heξ_cont.mul hf_sm.continuous).add (continuous_const.mul (heξ_cont.mul hf'_cont))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hprod_d v) (hcont.intervalIntegrable _ _)]
      rw [hf_supp 6 (by norm_num), hf_supp (-2) (by norm_num)]; ring
    have hlin : (∫ v in (-2 : ℝ)..(6 : ℝ), eξ v * f v) +
        c⁻¹ * (∫ v in (-2 : ℝ)..(6 : ℝ), eξ v * deriv f v) = 0 := by
      calc (∫ v in (-2 : ℝ)..(6 : ℝ), eξ v * f v) +
            c⁻¹ * (∫ v in (-2 : ℝ)..(6 : ℝ), eξ v * deriv f v)
          = (∫ v in (-2 : ℝ)..(6 : ℝ), eξ v * f v) +
            ∫ v in (-2 : ℝ)..(6 : ℝ), c⁻¹ * (eξ v * deriv f v) := by
              rw [intervalIntegral.integral_const_mul]
        _ = ∫ v in (-2 : ℝ)..(6 : ℝ), (eξ v * f v + c⁻¹ * (eξ v * deriv f v)) :=
            (intervalIntegral.integral_add
              ((heξ_cont.mul hf_sm.continuous).intervalIntegrable _ _)
              ((continuous_const.mul (heξ_cont.mul hf'_cont)).intervalIntegrable _ _)).symm
        _ = 0 := hftc
    rw [hint_sub (fun v => eξ v * f v) (heξ_cont.mul hf_sm.continuous) (fun v hv => by simp [hf_supp v hv]),
      hint_sub (fun v => eξ v * deriv f v) (heξ_cont.mul hf'_cont) (fun v hv => by simp [hf'_supp v hv])]
    linear_combination hlin
  have hsupp_iter : ∀ n : ℕ, ∀ v ∉ Set.Icc (-1 : ℝ) 5, iteratedDeriv n ψ v = 0 := by
    intro n
    induction n with
    | zero => simpa only [iteratedDeriv_zero] using hψ_supp
    | succ n ih =>
      intro v hv
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv n ψ =ᶠ[nhds v] 0 :=
        Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hv) ih
      rw [hev.deriv_eq]; exact deriv_const v (0 : ℂ)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih, pow_succ, mul_assoc]
    congr 1
    rw [hstep (iteratedDeriv m ψ) (contDiff_infty_iteratedDeriv hψ_sm m) (hsupp_iter m)]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun v => by rw [iteratedDeriv_succ])


def moveMellin (c y : ℝ) : 𝓢(ℝ, ℂ) :=
  let f (v : ℝ) := ((bumpLog32 v * Real.exp (-v) : ℝ) : ℂ) * phased c (y * Real.exp (-v))
  have hcomp : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun v hv =>
      bumpLog32_support fun h0 => hv (by simp [f,h0])
  have hsm : ContDiff ℝ (⊤ : ℕ∞) f :=
    (Complex.ofRealCLM.contDiff.comp (bumpLog32_contDiff.mul (Real.contDiff_exp.comp contDiff_neg))).mul
      ((phased_smooth c).comp (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)))
  hcomp.toSchwartzMap hsm

lemma moveMellin_apply (c y v : ℝ) : moveMellin c y v =
    ((bumpLog32 v * Real.exp (-v) : ℝ) : ℂ) * phased c (y * Real.exp (-v)) := rfl

lemma moveMellin_zero (c y : ℝ) {v : ℝ} (hv : v ∉ Set.Icc (-1:ℝ) 5) :
    moveMellin c y v = 0 := by simp [moveMellin_apply,bumpLog32_eq_zero_of_not_mem hv]

theorem moveMellin_inv (c y : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (1 : ℝ) 32) :
    ((1 / r : ℝ) : ℂ) * phased c (y / r) =
      ∫ ξ : ℝ, 𝓕 (moveMellin c y : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log r) := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr.1
  have hlog_mem : Real.log r ∈ Set.Icc (0 : ℝ) 4 := by
    refine ⟨Real.log_nonneg hr.1, ?_⟩
    have h32 : Real.log r ≤ Real.log 32 := Real.log_le_log hr_pos hr.2
    have hlog32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
      have : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    have hlog2 : Real.log 2 < 3 / 4 := by linarith only [Real.log_two_lt_d9]
    linarith only [h32, hlog32, hlog2]
  have hval : moveMellin c y (Real.log r) = ((1 / r : ℝ) : ℂ) * phased c (y / r) := by
    rw [moveMellin_apply, bumpLog32_eq_one hlog_mem, one_mul,
      Real.exp_neg, Real.exp_log hr_pos, one_div, div_eq_mul_inv]
  rw [← hval]
  exact fourier_inv_schwartz (moveMellin c y) (Real.log r)

set_option maxHeartbeats 600000 in
theorem exists_move_decay (N : ℕ) :
    ∃ C_sep : ℝ, 0 < C_sep ∧ ∀ (c y ξ : ℝ),
      ‖𝓕 (moveMellin c y : ℝ → ℂ) ξ‖ ≤ C_sep * (1+|c|)^N / (1 + |ξ|) ^ N := by

  have hbm_comp : HasCompactSupport (fun v : ℝ => ((bumpLog32 v * Real.exp (-v) : ℝ) : ℂ)) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun v hv =>
      bumpLog32_support fun h0 => hv (by simp [h0])
  let bS : 𝓢(ℝ, ℂ) := hbm_comp.toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (bumpLog32_contDiff.mul (Real.contDiff_exp.comp contDiff_neg)))
  obtain ⟨B_all, hB_pos, hB⟩ := exists_schwartz_Ck_bound bS N
  choose CF hCF_pos hCF using phased_decay
  let G_bd (k : ℕ) : ℝ := ∑ j ∈ Finset.range (k + 1), |stirlingNeg k j| * CF j
  have hG_nn (k : ℕ) : 0 ≤ G_bd k := Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hCF_pos j).le
  let M_bd (k : ℕ) : ℝ := ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * B_all * G_bd (k - r)
  have hM_nn (k : ℕ) : 0 ≤ M_bd k := Finset.sum_nonneg fun r _ => by have := hG_nn (k - r); positivity
  let C_sep : ℝ := max (2 ^ N * 6 * (M_bd 0 + 1)) (6 * (M_bd N + 1))
  refine ⟨C_sep, lt_of_lt_of_le (by have := hM_nn 0; positivity) (le_max_left _ _), ?_⟩
  intro c y ξ
  let D := (1+|c|)^N
  have hD : 0 < D := by unfold D; positivity
  have hsmall : 2 ^ N * 6 * (M_bd 0 * D) ≤ C_sep * D := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hD.le)
    rw [←mul_assoc]
    gcongr
    linarith
  have hlarge : 6 * (M_bd N * D) ≤ C_sep * D := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hD.le)
    rw [←mul_assoc]
    gcongr
    linarith
  let F := phased c
  have hF_sm := phased_smooth c
  let g : ℝ → ℂ := fun v => F (y * Real.exp (-v))
  let Φ : ℝ → ℂ := fun v => moveMellin c y v
  have hΦ_eq : Φ = fun v => (bS : ℝ → ℂ) v * g v := funext fun v => moveMellin_apply c y v
  have hΦ_sm : ContDiff ℝ (⊤ : ℕ∞) Φ := (moveMellin c y).smooth (⊤ : ℕ∞)
  have hg_sm : ContDiff ℝ (⊤ : ℕ∞) g := hF_sm.comp (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg))
  have hb_sm : ContDiff ℝ (⊤ : ℕ∞) (bS : ℝ → ℂ) := bS.smooth (⊤ : ℕ∞)
  have hg_bd (k : ℕ) (hk : k ≤ N) (v : ℝ) : ‖iteratedDeriv k g v‖ ≤ G_bd k * D := by
    dsimp only [G_bd]
    rw [iteratedDeriv_comp_mul_exp_neg hF_sm y k v, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hjk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : (1+|c|)^j ≤ D := pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) (hjk.trans hk)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
      abs_pow, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hCF j c (y * Real.exp (-v))).trans
      (mul_le_mul_of_nonneg_left hpow (hCF_pos j).le)) (abs_nonneg _)
  have hΦ_bd (k : ℕ) (hk : k ≤ N) (v : ℝ) : ‖iteratedDeriv k Φ v‖ ≤ M_bd k * D := by
    dsimp only [M_bd]
    rw [Finset.sum_mul]
    rw [hΦ_eq, show (fun v => (bS : ℝ → ℂ) v * g v) = (bS : ℝ → ℂ) * g from rfl,
      iteratedDeriv_mul (hb_sm.contDiffAt.of_le (by simp)) (hg_sm.contDiffAt.of_le (by simp))]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simp only [norm_mul, Complex.norm_natCast, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hB r (hrk.trans hk) v) (hg_bd (k-r) ((Nat.sub_le ..).trans hk) v) (norm_nonneg _) hB_pos.le)
      (Nat.cast_nonneg _)
  have hsupp_iter : ∀ n : ℕ, ∀ v ∉ Set.Icc (-1 : ℝ) 5, iteratedDeriv n Φ v = 0 := by
    intro n
    induction n with
    | zero => simpa only [iteratedDeriv_zero] using fun v hv => moveMellin_zero c y hv
    | succ n ih =>
      intro v hv; rw [iteratedDeriv_succ]
      have hev : iteratedDeriv n Φ =ᶠ[nhds v] 0 :=
        Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hv) ih
      rw [hev.deriv_eq]; exact deriv_const v (0 : ℂ)
  let eξ : ℝ → ℂ := fun v => Complex.exp (-(2 * Real.pi * Complex.I * (v : ℂ) * (ξ : ℂ)))
  have heξ_norm (v : ℝ) : ‖eξ v‖ = 1 := by
    dsimp only [eξ]
    rw [show -(2 * Real.pi * Complex.I * (v : ℂ) * (ξ : ℂ)) =
      (((-(2 * Real.pi * v * ξ) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hF_eq : 𝓕 (moveMellin c y : ℝ → ℂ) ξ = ∫ v : ℝ, eξ v * Φ v := by
    rw [Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    change Complex.exp (↑(-2 * Real.pi * (ξ * v)) * Complex.I) * Φ v = eξ v * Φ v
    dsimp only [eξ]; congr 2; push_cast; ring
  have hint_bd (k : ℕ) (hk : k ≤ N) : ‖∫ v : ℝ, eξ v * iteratedDeriv k Φ v‖ ≤ 6 * (M_bd k * D) := by
    have hsplit : (∫ v : ℝ, eξ v * iteratedDeriv k Φ v) = ∫ v in Set.Icc (-1 : ℝ) 5, eξ v * iteratedDeriv k Φ v := by
      symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => by rw [hsupp_iter k v hv, mul_zero]
    rw [hsplit]
    have hvol : volume.real (Set.Icc (-1 : ℝ) 5) = 6 := by
      rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num
    refine (norm_setIntegral_le_of_norm_le_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      fun v _ => by rw [norm_mul, heξ_norm, one_mul]; exact hΦ_bd k hk v).trans_eq ?_
    rw [hvol, mul_comm]
  by_cases hξ1 : |ξ| ≤ 1
  · have hbd0 : ‖𝓕 (moveMellin c y : ℝ → ℂ) ξ‖ ≤ 6 * (M_bd 0 * D) := by
      rw [hF_eq]; simpa only [iteratedDeriv_zero] using hint_bd 0 (Nat.zero_le N)
    have hpow : (1 + |ξ|) ^ N ≤ (2 : ℝ) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
    calc ‖𝓕 (moveMellin c y : ℝ → ℂ) ξ‖ ≤ 6 * (M_bd 0 * D) := hbd0
      _ = (2 ^ N * 6 * (M_bd 0 * D)) / (2 : ℝ) ^ N := by
        field_simp [show (2 : ℝ) ^ N ≠ 0 by positivity]
      _ ≤ (2 ^ N * 6 * (M_bd 0 * D)) / (1 + |ξ|) ^ N :=
          div_le_div_of_nonneg_left (by have := hM_nn 0; positivity) (by positivity) hpow
      _ ≤ C_sep * D / (1 + |ξ|) ^ N := div_le_div_of_nonneg_right hsmall (by positivity)
  · push Not at hξ1
    have hξ_ne : ξ ≠ 0 := fun h0 => by subst h0; simp at hξ1; linarith
    have hibp := fourier_ibp_Icc_neg1_5 hΦ_sm (fun v hv => moveMellin_zero c y hv) hξ_ne N
    rw [hF_eq, hibp, norm_mul, norm_pow, norm_neg, norm_inv]
    have hc_norm : ‖-(2 * Real.pi * Complex.I * (ξ : ℂ))‖ = 2 * Real.pi * |ξ| := by
      rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [hc_norm]
    have hge : 1 + |ξ| ≤ 2 * Real.pi * |ξ| := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith only [hξ1, hpi]
    have hinv_le : ((2 * Real.pi * |ξ|)⁻¹) ^ N ≤ ((1 + |ξ|)⁻¹) ^ N :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hge) N
    calc ((2 * Real.pi * |ξ|)⁻¹) ^ N * ‖∫ v : ℝ, eξ v * iteratedDeriv N Φ v‖
        ≤ ((1 + |ξ|)⁻¹) ^ N * (6 * (M_bd N * D)) := mul_le_mul hinv_le (hint_bd N le_rfl) (norm_nonneg _) (by positivity)
      _ = (6 * (M_bd N * D)) / (1 + |ξ|) ^ N := by rw [inv_pow, div_eq_mul_inv, mul_comm]
      _ ≤ C_sep * D / (1 + |ξ|) ^ N := div_le_div_of_nonneg_right hlarge (by positivity)

end
end Bfi47

/-! ### PhaseIdentity -/

/- Adapted from BfiS1ArchPrep in the BFI 1986 formalization
   of the Goldbach-Proofs contributors (Apache-2.0). -/

namespace Bfi47

open Finset ArithmeticFunction Filter MeasureTheory Set
open scoped FourierTransform SchwartzMap ContDiff ComplexConjugate Classical
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Bfi47Spec.Exc Bfi47Spec.Weighted Bfi47Spec.Watt Bfi47Spec.Sparse Bfi47Spec.Bilinear

noncomputable section

theorem moving_h_L_identity (c : ℝ) {M₁ L L_g : ℝ} {k : ℕ} {ε_h : ℝ} {h : ℕ}
    (hLg : 0 < L_g) (hL_lo : L_g ≤ L) (hL_hi : L ≤ 8 * L_g)
    (_hεh : |ε_h| = 1) (hh : 1 ≤ h) :
    let H₀ : ℝ := (2 : ℝ) ^ k
    let y₀ : ℝ := ε_h * (2 * H₀ * M₁ / L_g)
    ((M₁ / L : ℝ) : ℂ) * phased c (ε_h * (h : ℝ) * M₁ / L) * dyadPart k (h : ℝ) =
      ((2 * M₁ / L_g : ℝ) : ℂ) *
        ∫ u : ℝ, 𝓕 (moveMellin c y₀ : ℝ → ℂ) u * crossCuspExp (u * Real.log 2) *
          crossCuspExp (u * Real.log (L / L_g)) *
          (dyadPartInv k (h : ℝ) * crossCuspExp (-u * Real.log ((h : ℝ) / H₀))) := by
  intro H₀ y₀
  have hH₀ : 0 < H₀ := by unfold H₀; positivity
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hL_pos : 0 < L := lt_of_lt_of_le hLg hL_lo
  by_cases hmem : (h : ℝ) ∈ Set.Icc (H₀ / 2) (2 * H₀)
  · set r' : ℝ := 2 * (H₀ / (h : ℝ)) * (L / L_g)
    have hr'_mem : r' ∈ Set.Icc (1 : ℝ) 32 := by
      unfold r'
      have h1 : (1 / 2 : ℝ) ≤ H₀ / (h : ℝ) := (le_div_iff₀ hh_pos).mpr (by linarith only [hmem.2])
      have h2 : H₀ / (h : ℝ) ≤ 2 := (div_le_iff₀ hh_pos).mpr (by linarith only [hmem.1])
      have h3 : (1 : ℝ) ≤ L / L_g := (one_le_div hLg).mpr hL_lo
      have h4 : L / L_g ≤ 8 := (div_le_iff₀ hLg).mpr hL_hi
      constructor <;> nlinarith only [h1, h2, h3, h4]
    have hm := moveMellin_inv c y₀ hr'_mem
    have hy_div : y₀ / r' = ε_h * (h : ℝ) * M₁ / L := by
      unfold y₀ r'; field_simp [hLg.ne', hL_pos.ne', hH₀.ne', hh_pos.ne']
    rw [hy_div] at hm
    have hlog_r' : Real.log r' = Real.log 2 + Real.log (L / L_g) - Real.log ((h : ℝ) / H₀) := by
      unfold r'
      have hrat1 : 2 * (H₀ / (h : ℝ)) * (L / L_g) = (2 * (L / L_g)) / ((h : ℝ) / H₀) := by
        field_simp [hh_pos.ne', hH₀.ne', hLg.ne']
      rw [hrat1, Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    have hpull :
        ((M₁ / L : ℝ) : ℂ) * phased c (ε_h * (h : ℝ) * M₁ / L) * dyadPart k (h : ℝ) =
        ((2 * M₁ / L_g : ℝ) : ℂ) * dyadPartInv k (h : ℝ) *
          (((1 / r' : ℝ) : ℂ) * phased c (ε_h * (h : ℝ) * M₁ / L)) := by
      rw [dyadPartInv_apply hh_pos]
      have hreal : (M₁ / L : ℝ) = (2 * M₁ / L_g) * (H₀ / (h : ℝ)) * (1 / r') := by
        unfold r'; field_simp [hLg.ne', hL_pos.ne', hH₀.ne', hh_pos.ne']
      have hC : ((M₁ / L : ℝ) : ℂ) = ((2 * M₁ / L_g : ℝ) : ℂ) * ((H₀ / (h : ℝ) : ℝ) : ℂ) * ((1 / r' : ℝ) : ℂ) := by
        exact_mod_cast hreal
      rw [hC]; unfold H₀; ring
    rw [hpull, hm, mul_assoc, ← MeasureTheory.integral_const_mul (dyadPartInv k (h : ℝ))]
    refine congrArg (((2 * M₁ / L_g : ℝ) : ℂ) * ·) (integral_congr_ae (Eventually.of_forall fun u => ?_))
    dsimp only
    have hexp : crossCuspExp (u * Real.log r') =
        crossCuspExp (u * Real.log 2) * crossCuspExp (u * Real.log (L / L_g)) *
        crossCuspExp (-u * Real.log ((h : ℝ) / H₀)) := by
      rw [← crossCuspExp_add_eq, ← crossCuspExp_add_eq, hlog_r']; congr 1; ring
    rw [hexp]; ring
  · have hd0 : dyadPart k (h : ℝ) = 0 := dyadPart_support k (h : ℝ) hmem
    have hdi0 : dyadPartInv k (h : ℝ) = 0 := dyadPartInv_eq_zero_of_not_mem hmem
    simp [hd0, hdi0]

lemma smul_bound_integrable (f : 𝓢(ℝ, ℂ)) {E : ℝ → ℂ} (hE_cont : Continuous E)
    (hE_bd : ∀ u : ℝ, ‖E u‖ ≤ 1) (d : ℂ) :
    Integrable (fun u : ℝ => f u * E u * d) := by
  have h : Integrable (fun u => ‖f u‖) := f.integrable.norm
  have he : Integrable (fun u => f u * E u) := h.mono'
    (f.continuous.mul hE_cont).aestronglyMeasurable
    (Eventually.of_forall (fun u => by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hE_bd u)))
  exact he.mul_const d

theorem integrable_move_mul_unit (c y : ℝ) {E : ℝ → ℂ} (hE_cont : Continuous E)
    (hE_bd : ∀ u : ℝ, ‖E u‖ ≤ 1) (d : ℂ) :
    Integrable (fun u : ℝ => 𝓕 (moveMellin c y : ℝ → ℂ) u * E u * d) := by
  rw [←SchwartzMap.fourier_coe]
  exact smul_bound_integrable _ hE_cont hE_bd d


end
end Bfi47

/-! ### PhaseCost -/

/-! The range of the phase, a sixth-order envelope and absorption of its loss. -/

noncomputable section
namespace Bfi47

open Finset MeasureTheory Filter Goldbach.Dyadic2k.HighModulus
open scoped Classical FourierTransform SchwartzMap ContDiff


variable {X K C ε δ : ℝ} {M N k : ℕ} {a : ℤ}
def ray (C u : ℝ) := ((C / (1+|u|)^6 : ℝ):ℂ)

lemma ray_norm (hC : 0 < C) (u : ℝ) : ‖ray C u‖ = C/(1+|u|)^6 := by
  rw [ray,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]

lemma relative_phase (hx : 1 ≤ X) (ha : (a.natAbs:ℝ) ≤ X^(1+ε/10000))
    (h : X^(1-ε/10000) ≤ ((M*N:ℕ):ℝ)) (hε : 0 < ε) (hk : N ≤ k) :
    (1 + |phaseScale a M k|)^6 ≤ 64*X^(ε/400) := by
  have hx' := one_pos.trans_le hx
  have hs : X^(1-ε/10000) ≤ (k:ℝ)*M := by
    rw [mul_comm,←Nat.cast_mul]
    exact h.trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ hk))
  have hh : |phaseScale a M k| ≤ X^(ε/5000) := by
    rw [phaseScale,abs_div,abs_of_nonneg (show 0 ≤ (k:ℝ)*M by positivity),
      ←Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
    refine (div_le_div₀ (by positivity) ha (by positivity) hs).trans_eq ?_
    rw [←Real.rpow_sub hx']
    congr 1
    ring
  refine (pow_le_pow_left₀ (by positivity) ((add_le_add (Real.one_le_rpow hx
    (show 0 ≤ ε/5000 by positivity)) hh).trans_eq (two_mul _).symm) 6).trans ?_
  rw [mul_pow,←Real.rpow_mul_natCast (by positivity : 0 ≤ X)]
  rw [show (2:ℝ)^6 = 64 by norm_num]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx ?_) (by norm_num : (0:ℝ) ≤ 64)
  push_cast
  linarith

lemma extend_log_cap (hx : 1 ≤ X) (hε : 0 < ε) (hδ : ε / 200 ≤ δ)
    (hC : 0 ≤ C) (h : C*(Real.log X)^4 ≤ (1/256 : ℝ)*X^(ε/400)) {Y : ℝ}
    (hy : Y ≤ C*X^(ε/400)) :
    Y*(Real.log X)^4 ≤ (1/256:ℝ)*X^δ := by
  have he := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ X^(ε/400))
  rw [mul_assoc (1/256:ℝ),←Real.rpow_add (one_pos.trans_le hx)] at he
  have ht := mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ (Real.log X)^4)
  rw [mul_right_comm C] at ht
  exact (ht.trans he).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (by norm_num))

lemma exists_phase_major :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ} {M N : ℕ} {X : ℝ} {a : ℤ},
      1 ≤ X → (a.natAbs:ℝ) ≤ X^(1+ε/10000) → X^(1-ε/10000) ≤ ((M*N:ℕ):ℝ) → 0 < ε →
      ∀ y, ∃ μ : ℝ → ℕ → ℂ, (∀ u, ∀ k ≥ N, ‖μ u k‖ ≤ 1) ∧
        ∀ u k, 𝓕 (moveMellin (phaseScale a M k) y : ℝ → ℂ) u =
          ray (C*X^(ε/400)) u * μ u k := by
  obtain ⟨D,hD,hf⟩ := exists_move_decay 6
  refine ⟨D*64,by positivity,?_⟩
  intro ε M N X a hx ha hp he y
  let C := D*64*X^(ε/400)
  have hc : 0 < C := by unfold C; positivity
  have ht (u : ℝ) : 0 < ‖ray C u‖ := by rw [ray_norm hc]; positivity
  refine ⟨fun u k => 𝓕 (moveMellin (phaseScale a M k) y : ℝ → ℂ) u / ray C u, ?_,?_⟩
  · intro u k hk
    rw [norm_div,div_le_one (ht u),ray_norm hc]
    refine (hf _ _ _).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    unfold C
    rw [mul_assoc D]
    exact mul_le_mul_of_nonneg_left (relative_phase hx ha hp he hk) hD.le
  intro u k
  exact (mul_div_cancel₀ _ (norm_pos_iff.mp (ht u))).symm

end Bfi47
end

/-! ### MovingDefs -/

/- Adapted from BfiS1Trunc and BfiS1RoughDiag in the BFI 1986 formalization
   of the Goldbach-Proofs contributors (Apache-2.0). -/

namespace Bfi47

open Finset ArithmeticFunction Filter MeasureTheory Set Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap Classical

noncomputable section

def movingTrunc (a : ℤ) (M₁ C₀ g H_g : ℕ) (Dset Rset : Finset ℕ) (γr : ℕ → ℝ)
    (K₁ K₂ : ℕ) (β : ℕ → ℂ) (P_k1 : ℕ → Prop) : ℂ :=
  let R'set := (Finset.Icc 1 (Rset.sup id)).filter fun r' => g * r' ∈ Rset
  ∑ d ∈ Dset, ∑ r₁' ∈ R'set, ∑ r₂' ∈ R'set,
    if r₁'.Coprime r₂' then
      let L : ℕ := d * g * r₁' * r₂'
      ((γr (g * r₁') * γr (g * r₂') * ((M₁ : ℝ) / (L : ℝ)) : ℝ) : ℂ) *
        ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
          ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
            let c_k := Nat.gcd k₁ k₂
            let k₁' := k₁ / c_k
            let k₂' := k₂ / c_k
            if k₁ ≠ k₂ ∧ c_k < C₀ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ P_k1 k₁' ∧ Odd k₂' then
              let c₂ := Nat.gcd c_k (k₂' ^ c_k)
              let c₁ := c_k / c₂
              let k₁_eff := c₁ * k₁'
              let k₂_eff := c₂ * k₂'
              let M := k₁_eff * r₂'
              let f' : ℤ := ((k₁' : ℤ) - (k₂' : ℤ)) / ((d * g : ℕ) : ℤ)
              β k₁ * starRingEnd ℂ (β k₂) *
                ∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (fun h => h ≠ 0),
                  𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (L : ℝ)) *
                  crossCuspExp (((a : ℝ) * (h : ℝ)) / ((k₁ : ℝ) * (L : ℝ))) *
                  s1InvPhaseBfi M (r₁' * k₂_eff) (a * f' * h) *
                  s1InvPhaseBfi c₁ (L * k₂_eff) ((-a) * h) *
                  s1InvPhaseBfi c₂ (L * k₁_eff) ((-a) * h)
            else 0
    else 0

def movingCoprime (a : ℤ) (M₁ g H_g : ℕ) (Dset Rset : Finset ℕ) (γr : ℕ → ℝ)
    (K₁ K₂ : ℕ) (β : ℕ → ℂ) : ℂ :=
  let R'set := (Finset.Icc 1 (Rset.sup id)).filter fun r' => g * r' ∈ Rset
  ∑ d ∈ Dset, ∑ r₁' ∈ R'set, ∑ r₂' ∈ R'set,
    if r₁'.Coprime r₂' then
      let L : ℕ := d * g * r₁' * r₂'
      ((γr (g * r₁') * γr (g * r₂') * ((M₁ : ℝ) / (L : ℝ)) : ℝ) : ℂ) *
        ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
          ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
            if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
              let f' : ℤ := ((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)
              β k₁ * starRingEnd ℂ (β k₂) *
                ∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (fun h => h ≠ 0),
                  phased (phaseScale a M₁ k₁) ((h : ℝ) * (M₁ : ℝ) / (L : ℝ)) *
                  s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * f' * h)
            else 0
    else 0

/-- Exact collapse: `movingTrunc` at `C₀ = 2`, `P_k1 = Odd` equals `movingCoprime`! -/
theorem movingTrunc_eq_coprime (a : ℤ) {M₁ g H_g K₁ K₂ : ℕ} (hK₁ : 1 ≤ K₁) (hm : 0 < M₁)
    (Dset Rset : Finset ℕ) (γr : ℕ → ℝ) (β : ℕ → ℂ) :
    movingTrunc a M₁ 2 g H_g Dset Rset γr K₁ K₂ β Odd =
      movingCoprime a M₁ g H_g Dset Rset γr K₁ K₂ β := by
  unfold movingTrunc movingCoprime
  dsimp only
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun r₁' _ => Finset.sum_congr rfl fun r₂' _ => ?_
  by_cases hcop : r₁'.Coprime r₂'
  · rw [ite_eq_left hcop, ite_eq_left hcop]; congr 1
    refine Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl fun k₂ _ => ?_
    have hk₁1 : 1 ≤ k₁ := hK₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₁).1).1
    have hlt_iff : Nat.gcd k₁ k₂ < 2 ↔ k₁.Coprime k₂ := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have := Nat.gcd_pos_of_pos_left k₂ hk₁1; omega
    by_cases hc : k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂
    · have hg1 : Nat.gcd k₁ k₂ = 1 := hc.2.1.gcd_eq_one
      have hcond1 : k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < 2 ∧ k₁ % (d * g) = k₂ % (d * g) ∧
          Odd (k₁ / Nat.gcd k₁ k₂) ∧ Odd (k₂ / Nat.gcd k₁ k₂) :=
        ⟨hc.1, hlt_iff.mpr hc.2.1, hc.2.2.1, by simpa [hg1] using hc.2.2.2.1, by simpa [hg1] using hc.2.2.2.2⟩
      rw [ite_eq_left hcond1, ite_eq_left hc]
      simp only [fun k L h => phase_eq a M₁ k L h hm,hg1, Nat.div_one, Nat.gcd_one_left, one_mul, s1InvPhaseBfi_one, mul_one]
    · have hnot : ¬ (k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < 2 ∧ k₁ % (d * g) = k₂ % (d * g) ∧
          Odd (k₁ / Nat.gcd k₁ k₂) ∧ Odd (k₂ / Nat.gcd k₁ k₂)) := by
        intro h
        have hg1 : Nat.gcd k₁ k₂ = 1 := (hlt_iff.mp h.2.1).gcd_eq_one
        exact hc ⟨h.1, hlt_iff.mp h.2.1, h.2.2.1, by simpa [hg1] using h.2.2.2.1, by simpa [hg1] using h.2.2.2.2⟩
      rw [ite_eq_right hnot, ite_eq_right hc]
  · rw [ite_eq_right hcop, ite_eq_right hcop]


end
end Bfi47
