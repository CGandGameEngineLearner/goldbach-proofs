import Mathlib
import Conjectures.Goldbach.AtgWheelPrefixes
import Conjectures.Goldbach.AtgWheelAssembly
open Finset Filter AtgWheel

private lemma qcos (k : ℤ) :
    (∫ t in (0:ℝ)..1/4, Real.cos (2*Real.pi*(2*k)*t)) = if k = 0 then 1/4 else 0 := by
  by_cases h : k = 0
  · simp [h]
  let a : ℝ := 2*Real.pi*(2*k)
  have ha : a ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr h))
  have hd (t : ℝ) (_ : t ∈ Set.uIcc (0:ℝ) (1/4)) :
      HasDerivAt (fun x => Real.sin (a*x)/a) (Real.cos (a*t)) t := by
    simpa [ha] using (((hasDerivAt_id' t).const_mul a).sin.div_const a)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((show Continuous (fun t => Real.cos (a*t)) by fun_prop).intervalIntegrable _ _)]
  rw [show a*(1/4) = k*Real.pi by unfold a; ring, Real.sin_int_mul_pi]
  simp [h]
private lemma foldQ (n : ℕ) (he : Even n) :
    (∫ t in (0:ℝ)..1/4, J n model err t) =
    (∑ y ∈ Icc 3 (n-3), err y * model (n-y % 30)) * (1/4) := by
  classical
  let S := Icc 3 (n-3)
  have oddm (x) (hx : model x ≠ 0) : x % 2 = 1 := by
    have h : Nat.Coprime x 30 := by by_contra h; simp [model,h] at hx
    by_contra h'
    have d : 2 ∣ Nat.gcd x 30 := Nat.dvd_gcd (by omega) (by decide)
    rw [h.gcd_eq_one] at d; omega
  have oddf (y) (hy : y ∈ S) (h : err y ≠ 0) : y % 2 = 1 := by
    by_cases hy' : y.Prime
    · obtain ⟨k,hk⟩ := hy'.odd_of_ne_two (by have := (mem_Icc.mp hy).1; omega)
      omega
    · exact oddm y (by intro e; simp [err,pr,hy',e] at h)
  rw [show J n model err = J n err model by funext t; unfold J; rw [mul_comm (wave n model t)]]
  simp_rw [AtgWheel.expand]
  have ct (y x : ℕ) : Continuous fun t => err y * model x * Real.cos (freq n y x*t) := by fun_prop
  rw [intervalIntegral.integral_finsetSum (fun y _ => (continuous_finsetSum S (fun x _ => ct y x)).intervalIntegrable _ _), sum_mul]
  apply sum_congr rfl
  intro y hy
  have yl := mem_Icc.mp hy
  rw [intervalIntegral.integral_finsetSum (fun x _ => (ct y x).intervalIntegrable _ _), sum_eq_single (n-y)]
  · have h : y ≤ n := by omega
    have e : (n-y) % 30 = (n-y % 30) % 30 := by omega
    have g : Nat.gcd (n-y) 30 = Nat.gcd (n-y % 30) 30 := by
      rw [Nat.gcd_comm, Nat.gcd_rec, e, ← Nat.gcd_rec, Nat.gcd_comm]
    have hm : model (n-y) = model (n-y % 30) := by simp only [model,Nat.Coprime,g]
    have hz : freq n y (n-y) = 0 := by unfold freq; rw [Nat.cast_sub h]; ring
    simp [hm,hz,intervalIntegral.integral_const,smul_eq_mul] <;> ring
  · intro x hx hxy
    by_cases a : err y = 0
    · simp [a]
    by_cases b : model x = 0
    · simp [b]
    have := oddm x b
    have oy := oddf y hy a
    obtain ⟨j,hj⟩ := he
    let k : ℤ := ((y:ℤ)+x-n)/2
    have ek : (y:ℤ)+x-n = 2*k := by unfold k; omega
    have nk : k ≠ 0 := by omega
    have er : (y:ℝ)+x-n = 2*k := by exact_mod_cast ek
    unfold freq
    rw [intervalIntegral.integral_const_mul, er, qcos, if_neg nk, mul_zero]
  · intro h; exact (h (mem_Icc.mpr (by constructor <;> omega))).elim

theorem Conjectures.Goldbach.AtgQuarterMixedSaving : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let l (n : ℕ) := Real.log n
  let pr (x : ℕ) := if x.Prime then l x else 0
  let model (x : ℕ) : ℝ := if Nat.Coprime x 30 then 15/4 else 0
  let err (x : ℕ) := pr x - model x
  let wave (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
    ∑ x ∈ Finset.Icc 3 (n-3), (f x:ℂ) * Complex.exp (2*Real.pi*Complex.I*x*t)
  let J (n : ℕ) (f g : ℕ → ℝ) (t : ℝ) :=
    (wave n f t * wave n g t * Complex.exp (-2*Real.pi*Complex.I*n*t)).re
  let r₀ (n : ℕ) : ℝ := 1/(6*(n:ℝ))
  let arc (n : ℕ) (f g : ℕ → ℝ) := ∫ t in r₀ n..(1/4:ℝ), J n f g t
  let full (n : ℕ) (f g : ℕ → ℝ) := ∫ t in (0:ℝ)..(1/4:ℝ), J n f g t
  exact ∀ ε : ℝ, 0 < ε → Ev fun n => |full n model err| ≤ ε*n) := by
  classical
  dsimp only
  intro ε hε
  obtain ⟨N,hN,H⟩ := Conjectures.Goldbach.AtgWheelPrefixes
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop (max 1 (30/ε))))
  refine ⟨max N M, by omega, ?_⟩
  intro n hn he
  change |∫ t in (0:ℝ)..1/4, J n model err t| ≤ ε*n
  rw [foldQ n he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
  let A := (n:ℝ)/Real.log n ^ 4
  have hA : 0 ≤ A := by unfold A; positivity
  let S := Icc 3 (n-3)
  have maps : ∀ x ∈ S, x % 30 ∈ range 30 := fun x _ => mem_range.mpr (by omega)
  have bound : |∑ x ∈ S, err x * model (n-x % 30)| ≤ 120*A := by
    rw [← sum_fiberwise_of_maps_to maps (fun x => err x * model (n-x % 30))]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _b ∈ range 30, A*4 := by
        apply sum_le_sum
        intro b hb
        rw [show (∑ x ∈ S.filter (fun x => x % 30 = b), err x*model (n-x % 30)) =
            (∑ x ∈ S.filter (fun x => x % 30 = b), err x)*model (n-b) by
              rw [sum_mul]; exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], abs_mul]
        have hm : |model (n-b)| ≤ 4 := by unfold model; split <;> norm_num
        exact mul_le_mul (H n (by omega) he (n-3) (by omega) b hb) hm (abs_nonneg _) hA
      _ = _ := by simp; ring
  apply (mul_le_mul_of_nonneg_right bound (by norm_num : (0:ℝ) ≤ 1/4)).trans
  have hl : max 1 (30/ε) ≤ Real.log n := hM n (by omega)
  have h1 := (max_le_iff.mp hl).1
  have hp : 0 < Real.log n := by linarith
  have h4 : 30/ε ≤ Real.log n ^ 4 := (max_le_iff.mp hl).2.trans (le_self_pow₀ h1 (by decide))
  have hh := (div_le_iff₀ hε).mp h4
  unfold A
  rw [show 120*((n:ℝ)/Real.log n ^ 4)*(1/4) = 30*n/Real.log n ^ 4 by ring]
  apply (div_le_iff₀ (pow_pos hp 4)).mpr
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) n)]
