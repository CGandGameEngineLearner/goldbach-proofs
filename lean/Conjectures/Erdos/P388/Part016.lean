import Conjectures.Erdos.P388.Part009
import Conjectures.Erdos.P388.Part015
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.RatioCircle
section FileRatioCircle
section
namespace Consecutive.Ratio.Circle

open Consecutive.Endpoint Real ComplexConjugate

theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_exp (t : ℝ) : phase t = Complex.exp ((t : ℂ)*(2*π*Complex.I)) := by
  unfold phase
  congr 1
  push_cast
  ring

theorem phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  rw [phase_exp, phase_exp, phase_exp, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem phase_conj (t : ℝ) : conj (phase t) = phase (-t) := by
  rw [phase, ← Complex.exp_conj, phase]
  congr 1
  simp [map_ofNat]

theorem phase_pow (t : ℝ) (n : ℕ) : phase t ^ n = phase (n*t) := by
  rw [phase_exp, phase_exp, ← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast,
    mul_assoc (n : ℂ) (t : ℂ)]

theorem phase_sub (s t : ℝ) : phase (s-t) = phase s * conj (phase t) := by
  rw [sub_eq_add_neg, phase_add, phase_conj]

theorem phase_int (n : ℤ) : phase (n : ℝ) = 1 := by
  rw [phase_exp, Complex.ofReal_intCast, Complex.exp_int_mul_two_pi_mul_I]

theorem phase_eq_one (s : ℝ) : phase s = 1 ↔ ∃ n : ℤ, s = (n : ℝ) := by
  constructor
  · rw [phase_exp, Complex.exp_eq_one_iff]
    rintro ⟨n,hn⟩
    refine ⟨n, Complex.ofReal_injective ?_⟩
    rw [Complex.ofReal_intCast]
    exact mul_right_cancel₀ (show (2*π*Complex.I : ℂ) ≠ 0 by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero))
        Complex.I_ne_zero) hn
  · rintro ⟨n,rfl⟩
    exact phase_int _

theorem phase_fract (x t : ℝ) : phase (Int.fract x - t) = phase (x-t) := by
  have he : x - t = (Int.fract x - t) + (⌊x⌋ : ℝ) := by linarith [Int.fract_add_floor x]
  rw [he, phase_add, phase_int, mul_one]

theorem phase_window (a t b : ℝ) (ht : 0 < t) (ht' : t < 1) (ha : a < t) (hb : t < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, ‖phase (x-t) - 1‖ < δ → Int.fract x ∈ Set.Ioo a b := by
  let F (u : ℝ) := ‖phase (u-t) - 1‖
  have hf : Continuous F := by unfold F phase; fun_prop
  have hpos : ∀ u ∈ Set.Icc (0:ℝ) 1 \ Set.Ioo a b, 0 < F u := by
    rintro u ⟨⟨hu,hu'⟩,hnot⟩
    refine norm_pos_iff.mpr (sub_ne_zero.mpr ?_)
    intro h
    obtain ⟨n,hn⟩ := (phase_eq_one _).mp h
    have hlow : (-1:ℤ) < n := by exact_mod_cast (by linarith : (-1:ℝ) < n)
    have hhigh : n < (1:ℤ) := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    have : n = 0 := by omega
    rw [this, Int.cast_zero] at hn
    exact hnot ⟨by linarith, by linarith⟩
  obtain ⟨δ,hδ,h⟩ := (isCompact_Icc.diff isOpen_Ioo).exists_forall_le' hf.continuousOn hpos
  refine ⟨δ,hδ,fun x hx => ?_⟩
  by_contra hbad
  have he := h (Int.fract x) ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,hbad⟩
  unfold F at he
  rw [phase_fract] at he
  exact hx.not_ge he

theorem two_windows :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ,
      ‖phase (x-31/32) - 1‖ < δ → ‖phase (y-1/2) - 1‖ < δ →
      15/16 < Int.fract x ∧ Int.fract y < 3/4 := by
  obtain ⟨d,hd,h⟩ := phase_window (15/16) (31/32) 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨e,he,h'⟩ := phase_window 0 (1/2) (3/4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact ⟨min d e, lt_min hd he, fun x y hx hy =>
    ⟨(h x (lt_of_lt_of_le hx (min_le_left _ _))).1,
     (h' y (lt_of_lt_of_le hy (min_le_right _ _))).2⟩⟩

end Consecutive.Ratio.Circle
end
end FileRatioCircle

-- Runs.RatioMoment
section FileRatioMoment
section
namespace Consecutive.Ratio.Circle

open Finset ComplexConjugate

noncomputable section

variable {ι : Type*} {s : Finset ℕ} {w : ℕ → ℝ} {τ δ : ℝ}

def moment (s : Finset ℕ) (w : ℕ → ℝ) (T : Finset ι) (χ : ι → ℕ → ℂ) : ℝ :=
  ∑ p ∈ s, w p * ‖∑ i ∈ T, χ i p‖^2

def corr (s : Finset ℕ) (w : ℕ → ℝ) (χ : ι → ℕ → ℂ) (i j : ι) : ℂ :=
  ∑ p ∈ s, (w p : ℂ) * (χ i p * conj (χ j p))

theorem moment_sum (s : Finset ℕ) (w : ℕ → ℝ) (T : Finset ι) (χ : ι → ℕ → ℂ) :
    (moment s w T χ : ℂ) = ∑ i ∈ T, ∑ j ∈ T, corr s w χ i j := by
  simp only [moment, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    ← Complex.mul_conj', map_sum, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  rfl

theorem moment_bound (T : Finset ι) (χ : ι → ℕ → ℂ)
    (hu : ∀ i ∈ T, ∀ p ∈ s, ‖χ i p‖ = 1)
    (ht : 0 ≤ τ) (h : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ‖corr s w χ i j‖ ≤ τ) :
    |moment s w T χ - #T * (∑ p ∈ s, w p)| ≤ (#T : ℝ)^2 * τ := by
  classical
  let W := ∑ p ∈ s, w p
  let D (i j : ι) : ℂ := if i = j then W else 0
  have hD : (#T : ℂ) * (W : ℂ) = ∑ i ∈ T, ∑ j ∈ T, D i j := by
    calc
      _ = ∑ _i ∈ T, (W : ℂ) := by rw [sum_const, nsmul_eq_mul]
      _ = _ := by
        apply sum_congr rfl
        intro i hi
        simp [D, hi]
  have he (i : ι) (hi : i ∈ T) (j : ι) (hj : j ∈ T) :
      ‖corr s w χ i j - D i j‖ ≤ τ := by
    by_cases hij : i = j
    · subst j
      have hd : corr s w χ i i = (W : ℂ) := by
        unfold corr W
        rw [Complex.ofReal_sum]
        apply sum_congr rfl
        intro p hp
        rw [Complex.mul_conj', hu i hi p hp]
        simp
      simpa [D,hd] using ht
    · simpa [D,hij] using h i hi j hj hij
  change |moment s w T χ - #T * W| ≤ _
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_natCast, moment_sum, hD, ← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ T, ‖(∑ j ∈ T, corr s w χ i j) - ∑ j ∈ T, D i j‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ T, ∑ _j ∈ T, τ := by
      apply sum_le_sum
      intro i hi
      rw [← sum_sub_distrib]
      exact (norm_sum_le _ _).trans (sum_le_sum (fun j hj => he i hi j hj))
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring

def geom (z : ℂ) (N : ℕ) : ℂ := ∑ i ∈ range N, z ^ i

theorem geom_bound {z : ℂ} (hz : ‖z‖ = 1) (hδ : 0 < δ) (h : δ ≤ ‖z-1‖) (N : ℕ) :
    δ^2 * ‖geom z N‖^2 ≤ 4 := by
  have h₁ : δ * ‖geom z N‖ ≤ 2 := by
    calc
      _ ≤ ‖z-1‖ * ‖geom z N‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
      _ = ‖z^N - 1‖ := by rw [← norm_mul,geom,mul_geom_sum]
      _ ≤ ‖z^N‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = _ := by rw [norm_pow,hz,one_pow,norm_one]; norm_num
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) h₁ 2).trans (by norm_num)

def rect (N M : ℕ) := range N ×ˢ range M

def characters (u v : ℕ → ℂ) (i : ℕ × ℕ) (p : ℕ) : ℂ := u p ^ i.1 * v p ^ i.2

theorem sum_rect (u v : ℕ → ℂ) (N M p : ℕ) :
    (∑ i ∈ rect N M, characters u v i p) = geom (u p) N * geom (v p) M := by
  rw [rect,sum_product,geom,geom,sum_mul_sum]
  rfl

theorem outside_bound {u v : ℕ → ℂ} (hu : ∀ p ∈ s, ‖u p‖ = 1) (hv : ∀ p ∈ s, ‖v p‖ = 1)
    (hw : ∀ p ∈ s, 0 ≤ w p) (hδ : 0 < δ)
    (h : ∀ p ∈ s, δ ≤ ‖u p - 1‖ ∨ δ ≤ ‖v p - 1‖) (N : ℕ) :
    δ^2 * moment s w (rect N N) (characters u v) ≤
      4 * (moment s w (rect N 1) (characters u v) + moment s w (rect 1 N) (characters u v)) := by
  rw [moment,moment,moment,← sum_add_distrib,mul_sum,mul_sum]
  apply sum_le_sum
  intro p hp
  have he (z : ℂ) : geom z 1 = 1 := by simp [geom]
  rw [sum_rect,sum_rect,sum_rect,he,he,mul_one,one_mul,norm_mul,mul_pow]
  have h₁ := mul_nonneg (hw p hp) (sq_nonneg ‖geom (u p) N‖)
  have h₂ := mul_nonneg (hw p hp) (sq_nonneg ‖geom (v p) N‖)
  rcases h p hp with h | h
  · linarith only [h₁,mul_le_mul_of_nonneg_right (geom_bound (hu p hp) hδ h N) h₂]
  · linarith only [h₂,mul_le_mul_of_nonneg_right (geom_bound (hv p hp) hδ h N) h₁]

private theorem rect_moment_bound {u v : ℕ → ℂ}
    (hu : ∀ p ∈ s, ‖u p‖ = 1) (hv : ∀ p ∈ s, ‖v p‖ = 1)
    {N : ℕ} (ht : 0 ≤ τ)
    (h : ∀ i ∈ rect N N, ∀ j ∈ rect N N, i ≠ j → ‖corr s w (characters u v) i j‖ ≤ τ)
    {A B : ℕ} (ha : A ≤ N) (hb : B ≤ N) :
    |moment s w (rect A B) (characters u v) - (A : ℝ)*B*(∑ p ∈ s, w p)| ≤
      ((A : ℝ)*B)^2 * τ := by
  have hi : rect A B ⊆ rect N N :=
    product_subset_product (range_mono ha) (range_mono hb)
  have hnorm : ∀ i ∈ rect A B, ∀ p ∈ s, ‖characters u v i p‖ = 1 := by
    intro i _ p hp
    rw [characters,norm_mul,norm_pow,norm_pow, hu p hp,hv p hp,one_pow,one_pow,mul_one]
  have hh := moment_bound (w := w) (rect A B) (characters u v) hnorm ht
    (fun i hi' j hj' => h i (hi hi') j (hi hj'))
  simpa only [rect,card_product,card_range,Nat.cast_mul] using hh

theorem simultaneous_hit {u v : ℕ → ℂ} (hu : ∀ p ∈ s, ‖u p‖ = 1)
    (hv : ∀ p ∈ s, ‖v p‖ = 1) (hw : ∀ p ∈ s, 0 ≤ w p) (hm : 0 < ∑ p ∈ s, w p)
    (hδ : 0 < δ) {N : ℕ} (hN : 24 < δ^2 * N) (ht : 0 ≤ τ)
    (hτ : 2 * (N : ℝ)^2 * τ ≤ ∑ p ∈ s, w p)
    (h : ∀ i ∈ rect N N, ∀ j ∈ rect N N, i ≠ j → ‖corr s w (characters u v) i j‖ ≤ τ) :
    ∃ p ∈ s, ‖u p - 1‖ < δ ∧ ‖v p - 1‖ < δ := by
  by_contra! hno
  have h₀ := outside_bound hu hv hw hδ
    (fun p hp => or_iff_not_imp_left.mpr (fun h' => hno p hp (lt_of_not_ge h'))) N
  have hn : 1 ≤ N := by
    by_contra! h'
    have : N = 0 := by omega
    rw [this,Nat.cast_zero,mul_zero] at hN
    norm_num at hN
  have hn' : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hn
  have h₁ := (abs_le.mp (rect_moment_bound hu hv ht h (le_refl N) (le_refl N))).1
  have h₂ := (abs_le.mp (rect_moment_bound hu hv ht h (le_refl N) hn)).2
  have h₃ := (abs_le.mp (rect_moment_bound hu hv ht h hn (le_refl N))).2
  rw [Nat.cast_one,mul_one] at h₂
  rw [Nat.cast_one,one_mul] at h₃
  let W := ∑ p ∈ s, w p
  have h₄ : (N : ℝ)^2 * W ≤ 2 * moment s w (rect N N) (characters u v) := by
    unfold W
    linarith only [h₁,mul_le_mul_of_nonneg_left hτ (sq_nonneg (N : ℝ))]
  have h₅ : 2 * (moment s w (rect N 1) (characters u v) +
      moment s w (rect 1 N) (characters u v)) ≤ 6 * N * W := by
    unfold W
    linarith only [h₂,h₃,hτ,le_mul_of_one_le_left hm.le hn']
  have h₆ : (0:ℝ) < N*W := mul_pos (by linarith) hm
  linarith only [h₀,h₅,mul_le_mul_of_nonneg_left h₄ (sq_nonneg δ),
    mul_lt_mul_of_pos_right hN h₆]

end

end Consecutive.Ratio.Circle
end
end FileRatioMoment

-- Runs.RatioPrimeWindow
section FileRatioPrimeWindow
section
namespace Consecutive.Ratio.Circle

open Filter Finset Real Chebyshev
open ArithmeticFunction (vonMangoldt)
open Consecutive.Endpoint

def window (k : ℕ) : Finset ℕ := (Ioc (4*k) (16*k)).filter Nat.Prime

theorem window_mass (k : ℕ) :
    (∑ p ∈ window k, log p) = theta ↑(16*k : ℕ) - theta ↑(4*k : ℕ) := by
  rw [theta,theta,Nat.floor_natCast,Nat.floor_natCast,window,sum_filter,sum_filter,sum_filter,
    ← sum_Ioc_consecutive _ (show 0 ≤ 4*k by omega) (show 4*k ≤ 16*k by omega)]
  ring

theorem prime_power_error (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, psi ↑(16*k : ℕ) - theta ↑(16*k : ℕ) ≤ ε*k := by
  obtain ⟨C,hC⟩ := psi_sub_theta_le_mul_sqrt
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (16*C^2 / ε^2))] with k hk
  refine (hC _).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat]
  have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < ε^2)).mp hk)
    (Nat.cast_nonneg k)
  have h₂ : (C * √(16*k : ℝ))^2 ≤ (ε*k)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [h₁]
  exact le_of_sq_le_sq h₂ (by positivity)

theorem window_mass_lower : ∀ᶠ k : ℕ in atTop, (k : ℝ) ≤ ∑ p ∈ window k, log p := by
  filter_upwards [prime_power_error 1 zero_lt_one,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (log 16))] with k he hk
  have h₁ := psi_ge (16*k)
  have h₂ := theta_le_log4_mul_x (Nat.cast_nonneg (4*k) : (0:ℝ) ≤ ↑(4*k : ℕ))
  have h₃ : (1:ℝ)/2 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₄ : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow, Nat.cast_ofNat]
  have h₅ : log (16*(k:ℝ)+1) ≤ 2*k := by
    have hu := log_le_log (show 0 < 16*(k:ℝ)+1 by positivity)
      (show 16*(k:ℝ)+1 ≤ 16*(k+1:ℝ) by linarith)
    rw [log_mul (by positivity) (by positivity)] at hu
    linarith [log_le_sub_one_of_pos (show 0 < (k:ℝ)+1 by positivity)]
  rw [window_mass]
  rw [h₄] at h₂
  simp only [Nat.cast_mul,Nat.cast_ofNat] at he h₁ h₂ ⊢
  linarith only [he,h₁,h₂,h₅,mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg k)]

theorem phase_div (ξ : ℝ) (n : ℕ) :
    phase (ξ/n) = Complex.exp (2 * Real.pi * Complex.I * ξ / n) := by
  rw [phase_exp]
  congr 1
  push_cast
  ring

private theorem prime_power_norm (k : ℕ) (ξ : ℝ) :
    ‖∑ n ∈ Ioc (4*k) (16*k) with ¬n.Prime, (vonMangoldt n : ℂ) * phase (ξ/n)‖ ≤
      psi ↑(16*k : ℕ) - theta ↑(16*k : ℕ) := by
  rw [psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,phase_norm,mul_one,Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Ioc_subset_Ioc_left (by omega)))
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

theorem window_cancel (law : MangoldtLaw) (C : ℝ) (hC : 2 ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ ξ : ℝ, (k:ℝ)^((99:ℝ)/50) ≤ |ξ| → |ξ| ≤ (k:ℝ)^C →
      ‖∑ p ∈ window k, (log p : ℂ) * phase (ξ/p)‖ ≤ ε*k := by
  filter_upwards [law C hC (ε/2) (by positivity), prime_power_error (ε/2) (by positivity)]
    with k hk he
  intro ξ hlo hhi
  have h₁ := hk ξ hlo hhi
  have h₂ := (prime_power_norm k ξ).trans he
  simp_rw [← phase_div] at h₁
  let F (n : ℕ) : ℂ := (vonMangoldt n : ℂ) * phase (ξ/n)
  have h₃ : (∑ p ∈ window k, (log p : ℂ) * phase (ξ/p)) =
      (∑ p ∈ Ioc (4*k) (16*k), F p) - ∑ p ∈ Ioc (4*k) (16*k) with ¬p.Prime, F p := by
    rw [← sum_filter_add_sum_filter_not (Ioc (4*k) (16*k)) Nat.Prime F, add_sub_cancel_right]
    apply sum_congr rfl
    intro p hp
    unfold F
    rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2]
  rw [h₃]
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Consecutive.Ratio.Circle
end
end FileRatioPrimeWindow

-- Runs.RatioFrequency
section FileRatioFrequency
section
namespace Consecutive.Ratio.Circle

open Finset Filter Real ComplexConjugate Consecutive.Endpoint

noncomputable section

def signal (x : ℕ) (t : ℝ) (p : ℕ) : ℂ := phase ((x:ℝ)/p - t)

def modes (x y : ℕ) := characters (signal x (31/32)) (signal y (1/2))

def frequency (i j : ℕ × ℕ) (x y : ℕ) : ℝ :=
  ((i.1:ℝ)-j.1)*x + ((i.2:ℝ)-j.2)*y

theorem corr_norm (k x y : ℕ) (i j : ℕ × ℕ) :
    ‖corr (window k) (fun p => log p) (modes x y) i j‖ =
      ‖∑ p ∈ window k, (log p : ℂ) * phase (frequency i j x y / p)‖ := by
  let t := ((j.1:ℝ)-i.1)*(31/32) + ((j.2:ℝ)-i.2)*(1/2)
  have h : corr (window k) (fun p => log p) (modes x y) i j =
      phase t * (∑ p ∈ window k, (log p : ℂ) * phase (frequency i j x y / p)) := by
    rw [corr,mul_sum]
    apply sum_congr rfl
    intro p _
    rw [mul_left_comm (phase t), ← phase_add]
    congr 1
    simp only [modes, characters, signal, phase_pow, ← phase_add, ← phase_sub]
    congr 1
    unfold frequency t
    ring
  rw [h, norm_mul,phase_norm,one_mul]

variable {a b : ℕ}

theorem eventual_correlation (law : MangoldtLaw) (ha : 0 < a) (hb : 0 < b)
    (C : ℝ) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ i ∈ rect N N, ∀ j ∈ rect N N, i ≠ j →
      ∀ x y l : ℕ, 0 < l → l ≤ k → x+k ≤ y → log ↑(y+l) ≤ C*log k →
      a * P x k = b * P y l →
      ‖corr (window k) (fun p => log p) (modes x y) i j‖ ≤ ε*k := by
  apply (eventually_all_finset _).mpr
  intro i _
  apply (eventually_all_finset _).mpr
  intro j _
  by_cases he : i = j
  · exact Eventually.of_forall fun _ h => (h he).elim
  have hn : (i.1:ℤ) - j.1 ≠ 0 ∨ (i.2:ℤ) - j.2 ≠ 0 := by
    by_contra! h
    exact he (Prod.ext (by omega) (by omega))
  obtain ⟨D,hD,hfreq⟩ := Consecutive.Final.frequency_bounds ha hb C hC _ _ hn
  filter_upwards [hfreq, window_cancel law D hD ε hε] with k hk h
  intro _ x y l hl hlk hxy hlo eq
  have hξ := hk x y l hl hlk hxy hlo eq
  push_cast at hξ
  rw [corr_norm]
  exact h _ hξ.1 hξ.2

theorem eventually_prime_hit (law : MangoldtLaw) (ha : 0 < a) (hb : 0 < b)
    (C : ℝ) (hC : 0 < C) :
    ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ, 0 < l → l ≤ k → x+k ≤ y →
      log ↑(y+l) ≤ C*log k → a * P x k = b * P y l →
      ∃ p ∈ window k, 15/16 < Int.fract ((x:ℝ)/p) ∧ Int.fract ((y:ℝ)/p) < 3/4 := by
  obtain ⟨δ,hδ,hwindow⟩ := two_windows
  obtain ⟨N,hN⟩ := exists_nat_gt (24 / δ^2)
  have hN' : 24 < δ^2 * N := (div_lt_iff₀' (by positivity : 0 < δ^2)).mp hN
  have hn : (0 : ℝ) < N := lt_trans (by positivity) hN
  let ε := (2*(N:ℝ)^2)⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  filter_upwards [eventual_correlation law ha hb C hC ε hε N,
    window_mass_lower, eventually_gt_atTop 0] with k hc hm hk
  intro x y l hl hlk hxy hlo eq
  have hm' : 0 < ∑ p ∈ window k, log p := (Nat.cast_pos.mpr hk).trans_le hm
  have hw : ∀ p ∈ window k, 0 ≤ log p := fun p _ => log_nat_nonneg p
  have hτ : 2 * (N : ℝ)^2 * (ε*k) ≤ ∑ p ∈ window k, log p := by
    unfold ε
    rwa [mul_inv_cancel_left₀ (by positivity)]
  obtain ⟨p,hp,hp₁,hp₂⟩ := simultaneous_hit (u := signal x (31/32)) (v := signal y (1/2))
    (fun _ _ => phase_norm _) (fun _ _ => phase_norm _) hw hm' hδ hN'
    (by positivity : 0 ≤ ε*k) hτ (fun i hi j hj hij => hc i hi j hj hij x y l hl hlk hxy hlo eq)
  exact ⟨p,hp,hwindow _ _ hp₁ hp₂⟩

end

end Consecutive.Ratio.Circle
end
end FileRatioFrequency

-- Runs.RatioLow
section FileRatioLow
section
namespace Consecutive.Ratio

open Filter Finset Real Consecutive.Endpoint

variable {a b p k x y l : ℕ}

theorem lower_block_hit (hp : 0 < p) (hpk : p ≤ 16*k)
    (hx : 15/16 < Int.fract ((x:ℝ)/p)) : p ∣ P x k := by
  rw [Int.fract_div_natCast_eq_div_natCast_mod] at hx
  have h₁ := (div_lt_div_iff₀ (by norm_num : (0:ℝ) < 16) (Nat.cast_pos.mpr hp)).mp hx
  have hx' : 15*p < (x % p)*16 := by exact_mod_cast h₁
  have hr := Nat.mod_lt x hp
  have hmem : p - x % p ∈ Icc 1 k := mem_Icc.mpr ⟨by omega,by omega⟩
  have hd : p ∣ x + (p - x % p) := by
    rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod, Nat.add_sub_of_le hr.le,Nat.mod_self]
  exact hd.trans (dvd_prod_of_mem (fun i => x + i) hmem)

theorem upper_block_miss (hp : p.Prime) (hkp : 4*k < p) (hlk : l ≤ k)
    (hy : Int.fract ((y:ℝ)/p) < 3/4) : ¬ p ∣ P y l := by
  rw [Int.fract_div_natCast_eq_div_natCast_mod] at hy
  have h₁ := (div_lt_div_iff₀ (Nat.cast_pos.mpr hp.pos) (by norm_num : (0:ℝ) < 4)).mp hy
  have hy' : (y % p)*4 < 3*p := by exact_mod_cast h₁
  intro hd
  rw [P,hp.prime.dvd_finsetProd_iff] at hd
  obtain ⟨j,hj,h⟩ := hd
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod, Nat.mod_eq_of_lt
    (show y % p+j < p by omega)] at h
  omega

theorem eventually_no_low (law : MangoldtLaw) (ha : 0 < a) (hb : 0 < b)
    (C : ℝ) (hC : 0 < C) :
    ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ, 0 < l → l ≤ k → x+k ≤ y →
      log ↑(y+l) ≤ C*log k → a * P x k ≠ b * P y l := by
  filter_upwards [Circle.eventually_prime_hit law ha hb C hC, eventually_ge_atTop b]
    with k hk hkb
  intro x y l hl hlk hxy hlo heq
  obtain ⟨p,hp,hx,hy⟩ := hk x y l hl hlk hxy hlo heq
  obtain ⟨hi,hprime⟩ := mem_filter.mp hp
  obtain ⟨hkp,hpk⟩ := mem_Ioc.mp hi
  have hd : p ∣ b * P y l := heq ▸ dvd_mul_of_dvd_right (lower_block_hit hprime.pos hpk hx) _
  have hb' := (hprime.dvd_mul.mp hd).resolve_right (upper_block_miss hprime hkp hlk hy)
  have := Nat.le_of_dvd hb hb'
  omega

end Consecutive.Ratio
end
end FileRatioLow

-- Runs.RatioEnergy
section FileRatioEnergy
section
namespace Consecutive.Endpoint

open Finset ComplexConjugate Real Consecutive.Ratio.Circle

variable {k U : ℕ} {H ξ : ℝ}

private theorem harmonic_mass (g : Good k U H ξ) :
    (∑ d ∈ Ioc U (16*k), (d : ℝ)⁻¹) ≤ H := by
  have h := (harmonic_le_one_add_log _).trans g.hlog
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
  simp only [Rat.cast_inv, Rat.cast_natCast] at h
  refine le_trans ?_ h
  apply sum_le_sum_of_subset_of_nonneg _ (fun d _ _ => by positivity)
  intro d hd
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hd
  exact mem_Icc.mpr ⟨by omega,h₂⟩

private theorem weighted_cauchy (g : Good k U H ξ) (a F : ℕ → ℂ)
    (ha : ∀ d ∈ Ioc U (16*k), ‖a d‖ ≤ H) :
    ‖∑ d ∈ Ioc U (16*k), a d * F d‖^2 ≤
      H^3 * ∑ d ∈ Ioc U (16*k), (d:ℝ) * ‖F d‖^2 := by
  let D := Ioc U (16*k)
  let f (d : ℕ) := ‖a d‖ / √(d:ℝ)
  let h (d : ℕ) := √(d:ℝ) * ‖F d‖
  have h₀ : ‖∑ d ∈ D, a d * F d‖ ≤ ∑ d ∈ D, f d * h d := by
    refine (norm_sum_le _ _).trans_eq (sum_congr rfl ?_)
    intro d hd
    have hd' : 0 < d := (Nat.zero_le _).trans_lt (mem_Ioc.mp hd).1
    unfold f h
    rw [norm_mul, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  have h₁ : (∑ d ∈ D, f d ^ 2) ≤ H^3 := by
    calc
      _ ≤ ∑ d ∈ D, H^2 * (d:ℝ)⁻¹ := by
        apply sum_le_sum
        intro d hd
        unfold f
        rw [div_pow, Real.sq_sqrt (by positivity), div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha d hd) _) (by positivity)
      _ = H^2 * (∑ d ∈ D, (d:ℝ)⁻¹) := (mul_sum ..).symm
      _ ≤ H^2 * H := mul_le_mul_of_nonneg_left (harmonic_mass g) (sq_nonneg _)
      _ = _ := by ring
  have h₂ : (∑ d ∈ D, h d ^ 2) = ∑ d ∈ D, (d:ℝ) * ‖F d‖^2 := by
    refine sum_congr rfl ?_
    intro d _
    unfold h
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  have h₃ := (pow_le_pow_left₀ (norm_nonneg _) h₀ 2).trans (sum_mul_sq_le_sq_mul_sq D f h)
  rw [h₂] at h₃
  exact h₃.trans (mul_le_mul_of_nonneg_right h₁ (by positivity))

private theorem kernel_sum {D : Finset ℕ} {K : ℝ} (hK : 0 ≤ K) (hH : 1 ≤ H)
    (h : (∑ i ∈ D, (i:ℝ)⁻¹) ≤ H) :
    (∑ i ∈ D, ∑ j ∈ D, (K/((i:ℝ)*j) + if i=j then K/i else 0)) ≤ 2*K*H^2 := by
  have hs : (∑ i ∈ D, ∑ j ∈ D, (K/((i:ℝ)*j) + if i=j then K/i else 0)) =
      K*(∑ i ∈ D, (i:ℝ)⁻¹)^2 + K*(∑ i ∈ D, (i:ℝ)⁻¹) := by
    rw [sq,sum_mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [sum_add_distrib,mul_sum]
    simp [hi,div_eq_mul_inv,mul_comm]
  rw [hs]
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (show 0 ≤ ∑ i ∈ D, (i:ℝ)⁻¹ by positivity) h 2) hK
  have h₂ := mul_le_mul_of_nonneg_left (h.trans (show H ≤ H^2 by nlinarith)) hK
  linarith only [h₁,h₂]

private theorem correlation_factor (D : Finset ℕ) (b w : ℕ → ℂ) (i j : ℕ) :
    corr D (fun d => (d:ℝ)) (fun i d => b i * w (d*i)) i j =
      (b i * conj (b j)) * (∑ d ∈ D, (d:ℂ)*w (d*i)*conj (w (d*j))) := by
  rw [corr,mul_sum]
  apply sum_congr rfl
  intro d _
  rw [map_mul,Complex.ofReal_natCast]
  ring

theorem energy_bound (g : Good k U H ξ) (a b w : ℕ → ℂ)
    (ha : ∀ d ∈ Ioc U (16*k), ‖a d‖ ≤ H)
    (hb : ∀ i ∈ Ioc U (16*k), ‖b i‖ ≤ H)
    (h : ∀ i ∈ Ioc U (16*k), ∀ j ∈ Ioc U (16*k),
      ‖∑ d ∈ Ioc U (16*k), (d:ℂ)*w (d*i)*conj (w (d*j))‖ ≤
        256*(k:ℝ)^2/H^12/((i:ℝ)*j) + if i=j then 256*(k:ℝ)^2/H^12/i else 0) :
    ‖∑ d ∈ Ioc U (16*k), a d * ∑ i ∈ Ioc U (16*k), b i*w (d*i)‖ ≤ 32*k/H := by
  let D := Ioc U (16*k)
  let K := 256*(k:ℝ)^2/H^12
  let χ (i d : ℕ) := b i * w (d*i)
  have hH : 0 < H := zero_lt_one.trans_le g.hH
  have hK : 0 ≤ K := by unfold K; positivity
  have hc : moment D (fun d => (d:ℝ)) D χ ≤ H^2 * (2*K*H^2) := by
    have hpos : 0 ≤ moment D (fun d => (d:ℝ)) D χ :=
      sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    rw [← Complex.norm_of_nonneg hpos, moment_sum]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (kernel_sum hK g.hH (harmonic_mass g))
      (sq_nonneg _))
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro j hj
    unfold χ
    rw [correlation_factor,norm_mul,norm_mul,Complex.norm_conj]
    exact mul_le_mul ((mul_le_mul (hb i hi) (hb j hj) (norm_nonneg _) hH.le).trans_eq
      (sq _).symm) (h i hi j hj) (norm_nonneg _) (sq_nonneg _)
  have hs := weighted_cauchy g a (fun d => ∑ i ∈ D, χ i d) ha
  have hu := hs.trans (mul_le_mul_of_nonneg_left hc (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  refine hu.trans ?_
  unfold K
  have h₁ := one_le_pow₀ g.hH (n := 3)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (k:ℝ))]

end Consecutive.Endpoint
end
end FileRatioEnergy
