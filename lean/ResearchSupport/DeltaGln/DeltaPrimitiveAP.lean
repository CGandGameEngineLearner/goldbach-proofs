import ResearchSupport.DeltaGln.DeltaModes
import ResearchSupport.DeltaGln.DeltaBudget
import ResearchSupport.DeltaGln.DeltaPrimitive

/-! The primitive input is used once per conductor, without a totient loss. -/
set_option autoImplicit false
noncomputable section
open Finset Filter
namespace GoldbachGL

theorem twisted_eq_prime_sum (θ : ℕ → ℝ) (m : ℕ) {h : ℕ}
    (χ : DirichletCharacter ℂ h) (y : ℕ) :
    twisted (uMoment θ m) χ y =
      ∑ p ∈ (Icc 1 y).filter Nat.Prime, DeltaEuler.coeff θ m χ p := by
  rw [twisted,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · rw [ite_eq_left hp, DeltaEuler.coeff_prime θ m χ hp]
    simp only [uMoment,primeLog,ite_eq_left hp,Complex.ofReal_mul]
    ring
  · simp [hp, uMoment,primeLog]

theorem twisted_primitive_le (θ : ℕ → ℝ) (m : ℕ) {h : ℕ}
    (χ : DirichletCharacter ℂ h) (hh : 0 < h) (y : ℕ) :
    ‖twisted (uMoment θ m) χ y‖ ≤
    ‖twisted (uMoment θ m) χ.primitiveCharacter y‖ + ((m:ℝ)+1)*Real.log h := by
  rw [twisted_eq_prime_sum,twisted_eq_prime_sum]
  exact DeltaEuler.sum_le_primitive θ m χ hh _ fun _ hp => (mem_filter.mp hp).2

theorem absorb_tails (C : ℝ) {h n : ℕ} (hh : 0 < h) (hhn : h ≤ n) :
    modeCost C n + 2 * Real.sqrt n * Real.log n + Real.log h ≤ modeCost (C+3) n := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (hh.trans_le hhn)
  have hl := Real.log_natCast_nonneg n
  have hu : Real.log h ≤ Real.log n :=
    Real.log_le_log (by exact_mod_cast hh) (by exact_mod_cast hhn)
  have hv : Real.sqrt n ≤ stripScale n := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have hvs : 1 ≤ stripScale n := Real.one_le_rpow hn (by norm_num)
  have hp : 0 < stripScale n := by linarith
  have hw : Real.log n ≤ (1 + Real.log n)^2 := by nlinarith
  have hx := mul_le_mul hv hw hl hp.le
  have hq := hu.trans (hw.trans (le_mul_of_one_le_left (sq_nonneg _) hvs))
  unfold modeCost
  linarith

def PrimitiveEstimate (θ : ℕ → ℝ) (C : ℝ) (n : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 8 * degreeCut n →
  ∀ d : ℕ, 0 < d → d ≤ (L n)^8 →
  ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → ∀ y ≤ n,
    ‖∑ k ∈ Icc 1 y, DeltaEuler.coeff θ m χ k‖ ≤ ((m:ℝ)+1) * modeCost C n

theorem modes_of_primitive {θ : ℕ → ℝ} {C : ℝ} {n : ℕ} (hn : (L n)^8 ≤ n)
    (hp : PrimitiveEstimate θ C n) :
    ∀ h ∈ J n, ∀ a < h, Nat.Coprime a h → ∀ y ≤ n,
      Modes θ (degreeCut n) h a y (modeCost (C+3) n) := by
  intro h hJ a ha ha' y hy m hm hm'
  obtain ⟨hh,hup⟩ := mem_Icc.mp hJ
  have hhn := hup.trans hn
  let : NeZero h := ⟨Nat.ne_of_gt hh⟩
  apply ap_le_twists _ ha ha'
  intro χ
  have hd := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hd' := (Nat.le_of_dvd hh χ.conductor_dvd_level).trans hup
  have hb := hp m hm hm' χ.conductor hd hd' χ.primitiveCharacter χ.primitiveCharacter_isPrimitive y hy
  have ht := twist_from_coeff θ m χ.primitiveCharacter hy (hh.trans hhn) hb
  refine (twisted_primitive_le θ m χ hh y).trans ?_
  refine (add_le_add ht le_rfl).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (absorb_tails C hh hhn) (by positivity)

end GoldbachGL
