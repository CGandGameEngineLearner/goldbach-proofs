import Conjectures.Goldbach.DswBreachCut.SliceError

noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Types
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

open Filter UniqueFactorizationMonoid
open Conjectures.Goldbach.DswProp26Bridge
open Zone
variable {T : F[X]} {η κ : ℝ} {ds : Multiset ℕ} {S : Finset (M F z)}

variable {u v l E w : ℕ} {Q D : F[X]} {a : F}

open OddTwin.AsymmetricRough
variable {α β : Multiset ℕ} {P U : F[X]}


open Conjectures.Goldbach.DswProp26Sieve

lemma polynomial_cost (hn : 1 ≤ (n:ℝ)) :
    (((n:ℝ)+1)^2 * perSlice n) * (((n:ℝ)+1)*n^2) ≤ 10^18*(n:ℝ)^17 := by
  have ha : (n:ℝ)+1 ≤ 3*n := by linarith
  have hb : (n:ℝ)+2 ≤ 3*n := by linarith
  have hr : resCost n + 2*((n:ℝ)+1) ≤ (3*(n:ℝ))^10 * 2000000000 := by
    have hs := pow_le_pow_left₀ (by positivity) hb 10
    have ht := le_self_pow₀ (by linarith : (1:ℝ) ≤ 3*n) (by decide : (10:ℕ) ≠ 0)
    unfold resCost
    linarith only [hs,ht,ha,hn]
  have hp := pow_le_pow_left₀ (by positivity) ha 2
  have hc := cost_nn n
  unfold perSlice
  apply (mul_le_mul (mul_le_mul hp (mul_le_mul hp hr (by positivity) (by positivity))
    (by positivity) (by positivity)) (mul_le_mul_of_nonneg_right ha
      (sq_nonneg (n:ℝ))) (by positivity) (by positivity)).trans
  ring_nf
  gcongr
  norm_num

lemma exp_saving {q ε η : ℝ} (hq : 1 < q) (he : 0 < ε) (hp : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (((n:ℝ)+1)^2 * perSlice n) * q^(-(η*n)) * (((n:ℝ)+1)*n^2) ≤ ε := by
  have hq' : 0 < q := by linarith
  have hv := tendsto_pow_const_div_const_pow_of_one_lt 17 (Real.one_lt_rpow hq hp)
  filter_upwards [hv.eventually (gt_mem_nhds (by positivity : (0:ℝ) < ε / 10^18)),
    eventually_ge_atTop 1] with n hn hn'
  change (n:ℝ)^17 / (q^η)^n < ε / 10^18 at hn
  have hb : (1:ℝ) ≤ n := by exact_mod_cast hn'
  rw [Real.rpow_neg hq'.le,Real.rpow_mul_natCast hq'.le,mul_right_comm]
  apply (mul_le_mul_of_nonneg_right (polynomial_cost hb) (by positivity)).trans
  rw [mul_assoc,← div_eq_mul_inv,mul_comm]
  exact ((lt_div_iff₀ (by positivity)).mp hn).le

lemma density_cost (hq : 3 ≤ Fintype.card F) {y : ℕ} (hy : y ≤ n) (h : F[X]) :
    (1/3:ℝ)^(Fintype.card F+3) ≤
      ((y:ℝ)+1)^2 * dswDensity F y h * ((n:ℝ)+1) := by
  have hd := density_lower_bound hq y h
  rw [← dswDensity_eq_smallPrimes,div_le_iff₀ (by positivity)] at hd
  apply hd.trans
  have hn : (y:ℝ)+1 ≤ n+1 := by exact_mod_cast Nat.add_le_add_right hy 1
  have hp : 0 ≤ dswDensity F y h := by
    have ha := density_lower_bound hq y h
    rw [← dswDensity_eq_smallPrimes] at ha
    exact le_trans (by positivity) ha
  rw [pow_succ,mul_comm (dswDensity F y h),mul_right_comm]
  exact mul_le_mul_of_nonneg_left hn (by positivity)


end DswBreach.Types
