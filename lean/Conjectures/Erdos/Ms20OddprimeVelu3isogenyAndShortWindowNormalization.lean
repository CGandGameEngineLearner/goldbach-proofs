import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic

namespace E5
open Polynomial

set_option maxHeartbeats 2000000 in
theorem poly : (∀ (K : Type) [Field K], (2 : K) ≠ 0 → (3 : K) ≠ 0 →
  ∀ (d₀ a b : K), d₀ ≠ 0 → b ≠ 0 → 4 * d₀ * a ^ 3 - 27 * b ≠ 0 →
    let d₁ : K := -3 * d₀
    let b₁ : K := (27 * b - 4 * a ^ 3 * d₀) / 9
    let onE : K → K → Prop := fun x y => y ^ 2 = x ^ 3 + d₀ * (a * x + b) ^ 2
    let onE' : K → K → Prop := fun u v => v ^ 2 = u ^ 3 + d₁ * (a * u + b₁) ^ 2
    let xNum : K → K := fun x => 3 * x ^ 3 + 4 * d₀ * (a ^ 2 * x ^ 2 + 3 * a * b * x + 3 * b ^ 2)
    let yFac : K → K := fun x => x ^ 3 - 4 * d₀ * b * (a * x + 2 * b)
    let φx : K → K := fun x => xNum x / (3 * x ^ 2)
    let φy : K → K → K := fun x y => y * yFac x / x ^ 3
    let xNum' : K → K := fun u => 3 * u ^ 3 + 4 * d₁ * (a ^ 2 * u ^ 2 + 3 * a * b₁ * u + 3 * b₁ ^ 2)
    let yFac' : K → K := fun u => u ^ 3 - 4 * d₁ * b₁ * (a * u + 2 * b₁)
    let φhx : K → K := fun u => xNum' u / (27 * u ^ 2)
    let φhy : K → K → K := fun u v => v * yFac' u / (27 * u ^ 3)
    let pxN : Polynomial K :=
      Polynomial.C 3 * Polynomial.X ^ 3 +
      Polynomial.C (4 * d₀) *
        (Polynomial.C (a ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (3 * a * b) * Polynomial.X + Polynomial.C (3 * b ^ 2))
    let pxD : Polynomial K := Polynomial.C 3 * Polynomial.X ^ 2
    let pyF : Polynomial K :=
      Polynomial.X ^ 3 - Polynomial.C (4 * d₀ * b) * (Polynomial.C a * Polynomial.X + Polynomial.C (2 * b))
    let pyD : Polynomial K := Polynomial.X ^ 3
    let pxN' : Polynomial K :=
      Polynomial.C 3 * Polynomial.X ^ 3 +
      Polynomial.C (4 * d₁) *
        (Polynomial.C (a ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (3 * a * b₁) * Polynomial.X + Polynomial.C (3 * b₁ ^ 2))
    let pxD' : Polynomial K := Polynomial.C 27 * Polynomial.X ^ 2
    let pyF' : Polynomial K :=
      Polynomial.X ^ 3 - Polynomial.C (4 * d₁ * b₁) * (Polynomial.C a * Polynomial.X + Polynomial.C (2 * b₁))
    let pyD' : Polynomial K := Polynomial.C 27 * Polynomial.X ^ 3
    16 * d₀ ^ 2 * b ^ 3 * (4 * d₀ * a ^ 3 - 27 * b) ≠ 0 ∧
    16 * d₁ ^ 2 * b₁ ^ 3 * (4 * d₁ * a ^ 3 - 27 * b₁) =
      16 * d₀ ^ 2 * b * (4 * d₀ * a ^ 3 - 27 * b) ^ 3 ∧
    16 * d₁ ^ 2 * b₁ ^ 3 * (4 * d₁ * a ^ 3 - 27 * b₁) ≠ 0 ∧
    (∀ x y : K, onE x y → x ≠ 0 → onE' (φx x) (φy x y)) ∧
    (∀ u v : K, onE' u v → u ≠ 0 → onE (φhx u) (φhy u v)) ∧
    (Polynomial.derivative pxN * pxD - pxN * Polynomial.derivative pxD) * pyD =
      pxD ^ 2 * pyF ∧
    (Polynomial.derivative pxN' * pxD' - pxN' * Polynomial.derivative pxD') * pyD' =
      Polynomial.C 3 * pxD' ^ 2 * pyF' ∧
    (∃ c₁ c₂ : K, c₁ = 1 ∧ c₂ = 3 ∧ c₁ * c₂ = 3 ∧
      (∀ x y : K, x ≠ 0 →
        ((Polynomial.eval x (Polynomial.derivative pxN) * Polynomial.eval x pxD -
          Polynomial.eval x pxN * Polynomial.eval x (Polynomial.derivative pxD)) /
          (Polynomial.eval x pxD) ^ 2) * y = c₁ * φy x y) ∧
      (∀ u v : K, u ≠ 0 →
        ((Polynomial.eval u (Polynomial.derivative pxN') * Polynomial.eval u pxD' -
          Polynomial.eval u pxN' * Polynomial.eval u (Polynomial.derivative pxD')) /
          (Polynomial.eval u pxD') ^ 2) * v = c₂ * φhy u v))) := by
  intro K _ h2 h3 d₀ a b hd hb hz d₁ b₁ onE onE' xNum yFac φx φy xNum' yFac' φhx φhy
    pxN pxD pyF pyD pxN' pxD' pyF' pyD'
  have h9 : (9 : K) ≠ 0 := by
    rw [show (9:K) = 3^2 by ring];exact pow_ne_zero _ h3
  have h27 : (27 : K) ≠ 0 := by
    rw [show (27:K) = 3^3 by ring];exact pow_ne_zero _ h3
  have h16 : (16 : K) ≠ 0 := by
    rw [show (16:K) = 2^4 by ring];exact pow_ne_zero _ h2
  have disc : 16 * d₁ ^ 2 * b₁ ^ 3 * (4 * d₁ * a ^ 3 - 27 * b₁) =
      16 * d₀ ^ 2 * b * (4 * d₀ * a ^ 3 - 27 * b) ^ 3 := by
    unfold d₁ b₁
    field_simp
    ring
  have derv : (Polynomial.derivative pxN * pxD - pxN * Polynomial.derivative pxD) * pyD =
      pxD ^ 2 * pyF := by
    unfold pxN pxD pyD pyF
    simp [Polynomial.derivative_mul,Polynomial.derivative_pow,Polynomial.C_ofNat]
    ring
  have derv' : (Polynomial.derivative pxN' * pxD' - pxN' * Polynomial.derivative pxD') * pyD' =
      Polynomial.C 3 * pxD' ^ 2 * pyF' := by
    unfold pxN' pxD' pyD' pyF'
    simp [Polynomial.derivative_mul,Polynomial.derivative_pow,Polynomial.C_ofNat]
    ring
  refine ⟨?_,disc,?_,?_,?_,derv,derv',1,3,rfl,rfl,one_mul _,?_,?_⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero h16 (pow_ne_zero _ hd)) (pow_ne_zero _ hb)) hz
  · rw [disc]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h16 (pow_ne_zero _ hd)) hb) (pow_ne_zero _ hz)
  · intro x y h hx
    unfold onE at h
    unfold onE' φx φy yFac xNum d₁ b₁
    rw [div_pow,mul_pow,h]
    field_simp
    ring
  · intro x y h hx
    unfold onE' d₁ b₁ at h
    unfold onE φhx φhy yFac' xNum' d₁ b₁
    rw [div_pow,mul_pow,h]
    field_simp
    ring
  · intro x y hx
    have H := congrArg (Polynomial.eval x) derv
    simp only [eval_pow,eval_mul,eval_sub] at H
    have nez : Polynomial.eval x pxD ≠ 0 := by
      simp only [pxD,eval_mul,eval_C,eval_pow,eval_X]
      exact mul_ne_zero h3 (pow_ne_zero _ hx)
    have fy : Polynomial.eval x pyF = yFac x := by
      simp [pyF,yFac]
    rw [fy,show Polynomial.eval x pyD = x^3 by simp [pyD]] at H
    unfold φy
    rw [one_mul]
    field_simp
    linear_combination y * H
  · intro x y hx
    have H := congrArg (Polynomial.eval x) derv'
    simp only [eval_pow,eval_mul,eval_sub,eval_C] at H
    have nez : Polynomial.eval x pxD' ≠ 0 := by
      simp only [pxD',eval_mul,eval_C,eval_pow,eval_X]
      exact mul_ne_zero h27 (pow_ne_zero _ hx)
    have fy : Polynomial.eval x pyF' = yFac' x := by
      simp [pyF',yFac']
    rw [fy,show Polynomial.eval x pyD' = 27*x^3 by simp [pyD']] at H
    unfold φhy
    field_simp
    linear_combination y * H
end E5

namespace E5
open scoped Classical
open Finset

private theorem card_factorial (s : Finset ℕ) (h : ∀ p ∈ s, 1 ≤ p) :
    Nat.factorial s.card ≤ ∏ p ∈ s, p := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hs ih =>
    have na : a ∉ s := fun ha => (lt_irrefl a) (hs a ha)
    have hh : insert a s ⊆ Icc 1 a := by
      intro p hp
      refine mem_Icc.mpr ⟨h p hp, ?_⟩
      rcases mem_insert.mp hp with rfl|hm
      · exact le_rfl
      · exact (hs p hm).le
    have hc := Finset.card_le_card hh
    rw [card_insert_of_notMem na, Nat.card_Icc] at hc
    rw [card_insert_of_notMem na, Nat.factorial_succ, prod_insert na]
    exact Nat.mul_le_mul (by omega) (ih fun p hp => h p (mem_insert_of_mem hp))

theorem factorial : (∀ (N : ℕ), 2 ≤ N → ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p ∧ p ∣ N) →
  Nat.factorial S.card ≤ N ∧ 4 * 3 ^ (S.card + 2) ≤ N ^ 20) := by
  intro N hn s hs
  have sub : s ⊆ N.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(hs p hp).1, (hs p hp).2, by omega⟩
  have bd : ∏ p ∈ s, p ≤ N := Nat.le_of_dvd (by omega)
    ((Finset.prod_dvd_prod_of_subset _ _ (fun p => p) sub).trans N.prod_primeFactors_dvd)
  refine ⟨(card_factorial s (fun p hp => (hs p hp).1.one_le)).trans bd, ?_⟩
  have pw : 2 ^ s.card ≤ N := by
    apply le_trans _ bd
    rw [← Finset.prod_const]
    exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun p hp => (hs p hp).1.two_le)
  calc
    4 * 3 ^ (s.card+2) = 36 * 3 ^ s.card := by rw [pow_add]; ring
    _ ≤ N^18 * (2^2)^s.card := Nat.mul_le_mul
      (le_trans (show 36 ≤ (2:ℕ)^18 by decide) (Nat.pow_le_pow_left hn _))
      (Nat.pow_le_pow_left (by decide) _)
    _ = N^18 * (2^s.card)^2 := by rw [← pow_mul, Nat.mul_comm 2, pow_mul]
    _ ≤ N^18 * N^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pw _)
    _ = N^20 := (pow_add N 18 2).symm

theorem normalization : (∀ (N n X : ℕ), 2 ≤ N → 1 ≤ n → n ≤ N ^ 20 → 4 ≤ X →
  let B : ℝ := Real.log (2 * (N : ℝ) * (X : ℝ))
  (2000 * (n : ℝ)) ^ 2 * B ^ 4 ≤ (X : ℝ) →
  Real.sqrt (X : ℝ) *
    ((B / (2 * Real.pi) + 2) * (n : ℝ) * (Real.log (N : ℝ) + Real.log (n : ℝ)) +
      (B ^ 2 / (8 * Real.pi) + 2) * (n : ℝ)) +
    (n : ℝ) * (Real.sqrt (X : ℝ) * Real.log (X : ℝ) + Real.log (N : ℝ)) ≤
    100 * (n : ℝ) * Real.sqrt (X : ℝ) * B ^ 2) := by
  intro N n X hN hn hu hX B _h
  have hN' : 2 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hX' : 4 ≤ (X:ℝ) := by exact_mod_cast hX
  have hB : 1 ≤ B := by
    refine Real.le_log_iff_exp_le (by positivity) |>.mpr ?_
    exact Real.exp_one_lt_three.le.trans (by nlinarith)
  have hBB : B ≤ B^2 := by nlinarith
  have hS : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr (by linarith)
  have lN : Real.log N ≤ B := Real.log_le_log (by positivity) (by nlinarith)
  have lX : Real.log X ≤ B := Real.log_le_log (by positivity) (by nlinarith)
  have ln : Real.log n ≤ 20*B := by
    have h := Real.log_le_log (show 0 < (n:ℝ) by positivity)
      (show (n:ℝ) ≤ (N:ℝ)^20 by exact_mod_cast hu)
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  have hpi := Real.pi_gt_three
  have a : B/(2*Real.pi) + 2 ≤ 3*B := by
    have h : B/(2*Real.pi) ≤ B := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    linarith
  have b : B^2/(8*Real.pi) + 2 ≤ 3*B^2 := by
    have h : B^2/(8*Real.pi) ≤ B^2 := (div_le_iff₀ (by positivity)).mpr
      (by nlinarith [mul_nonneg (sq_nonneg B) (show 0 ≤ Real.pi - 3 by linarith)])
    linarith
  have c : Real.log N + Real.log n ≤ 21*B := by linarith
  have d : Real.log N ≤ Real.sqrt X * B^2 :=
    (lN.trans hBB).trans (le_mul_of_one_le_left (sq_nonneg _) hS)
  calc
    _ ≤ Real.sqrt X * ((3*B)*(n:ℝ)*(21*B) + (3*B^2)*(n:ℝ)) +
        (n:ℝ) * (Real.sqrt X * B^2 + Real.sqrt X * B^2) := by
      have hL : 0 ≤ Real.log N + Real.log n := add_nonneg
        (Real.log_nonneg (by linarith)) (Real.log_nonneg hn')
      have he := lX.trans hBB
      gcongr
    _ = 68 * (n:ℝ) * Real.sqrt X * B^2 := by ring
    _ ≤ _ := by gcongr; norm_num

end E5

namespace E5
open scoped Classical
open Finset

theorem small (η : ℝ) (hη : 0 < η) (N : ℕ) (hN : 8 ≤ N)
    (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p ∧ p ∣ N) :
    let M : ℕ := Nat.ceil (Real.exp (4 * Real.log 3 / η))
    (3:ℝ)^(2*S.card) ≤ 3^(2*M) * (N:ℝ)^(η/2) := by
  intro M
  let T := S.filter (fun p => M ≤ p)
  have hsub : T ⊆ N.primeFactors := by
    intro p hp
    have h := hs p (mem_filter.mp hp).1
    exact Nat.mem_primeFactors.mpr ⟨h.1,h.2, by omega⟩
  have hprod : ∏ p ∈ T, p ≤ N := Nat.le_of_dvd (by omega)
    ((Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hsub).trans N.prod_primeFactors_dvd)
  have hp : ∀ p ∈ T, 0 < (p:ℝ) := by
    intro p h
    exact_mod_cast (hs p (mem_filter.mp h).1).1.pos
  have hh : (T.card:ℝ) * (4 * Real.log 3 / η) ≤ Real.log N := by
    calc
      _ = ∑ _p ∈ T, 4 * Real.log 3 / η := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ p ∈ T, Real.log p := by
        apply sum_le_sum
        intro p h
        apply (Real.le_log_iff_exp_le (hp p h)).mpr
        exact (Nat.le_ceil _).trans (show (M:ℝ) ≤ p by exact_mod_cast (mem_filter.mp h).2)
      _ = Real.log (∏ p ∈ T, (p:ℝ)) := (Real.log_prod (fun p h => (hp p h).ne')).symm
      _ ≤ Real.log N := Real.log_le_log (prod_pos hp) (by rw [← Nat.cast_prod]; exact_mod_cast hprod)
  have hc : S.card ≤ M + T.card := by
    have u : S.filter (fun p => ¬ M ≤ p) ⊆ range M := by
      intro p hp
      exact mem_range.mpr (lt_of_not_ge (mem_filter.mp hp).2)
    have hu := card_le_card u
    rw [card_range] at hu
    have eq : T.card + (S.filter (fun p => ¬ M ≤ p)).card = S.card :=
      card_filter_add_card_filter_not (fun p => M ≤ p)
    omega
  have hN' : 0 < (N:ℝ) := by positivity
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_rpow hN']
  push_cast
  rw [← mul_div_assoc] at hh
  have hb := (div_le_iff₀ hη).mp hh
  have hc' : (S.card:ℝ) ≤ (M:ℝ) + (T.card:ℝ) := by exact_mod_cast hc
  linarith [mul_le_mul_of_nonneg_right hc' (Real.log_nonneg (show (1:ℝ) ≤ 3 by norm_num))]

end E5

namespace E5
open Real
theorem window : (∀ (η : ℝ), 0 < η →
  let M : ℕ := Nat.ceil (Real.exp (4 * Real.log 3 / η))
  let Cη : ℝ := 2 * (72000 : ℝ) ^ 2 * (3 : ℝ) ^ (2 * M) * (16 * (2 + η) / η) ^ 4
  let N₀ : ℕ := max 8 (max (Nat.ceil ((4 : ℝ) ^ (1 / η))) (Nat.ceil (Cη ^ (4 / η))))
  ∀ (N : ℕ), N₀ ≤ N →
    ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p ∧ p ∣ N) →
      ∀ (X : ℕ), Nat.floor ((N : ℝ) ^ η) ≤ X →
        4 ≤ X ∧
        (2000 * ((4 * 3 ^ (S.card + 2) : ℕ) : ℝ)) ^ 2 *
          (Real.log (2 * (N : ℝ) * (X : ℝ))) ^ 4 ≤ (X : ℝ)) := by
  intro η hη M Cη N₀ N hN S hs X hX
  obtain ⟨h8,hs'⟩ := max_le_iff.mp hN
  obtain ⟨hn,hc⟩ := max_le_iff.mp hs'
  have hn' : (4:ℝ)^(1/η) ≤ N := Nat.ceil_le.mp hn
  have hc' : Cη^(4/η) ≤ N := Nat.ceil_le.mp hc
  have n8 : (8:ℝ) ≤ N := by exact_mod_cast h8
  have np : 0 < (N:ℝ) := by linarith
  have cp : 0 < Cη := by unfold Cη;positivity
  have ny : 4 ≤ (N:ℝ)^η := by
    have h := rpow_le_rpow (by positivity) hn' hη.le
    rwa [← rpow_mul (by norm_num : (0:ℝ) ≤ 4),div_mul_cancel₀ _ hη.ne',rpow_one] at h
  have x4 : 4 ≤ X := (Nat.le_floor (by simpa using ny : ((4:ℕ):ℝ) ≤ (N:ℝ)^η)).trans hX
  have x4' : (4:ℝ) ≤ X := by exact_mod_cast x4
  have xp : 0 < (X:ℝ) := by linarith
  have nyx : (N:ℝ)^η ≤ 2*X := by
    have hh : (⌊(N:ℝ)^η⌋₊ : ℝ) ≤ X := by exact_mod_cast hX
    linarith [Nat.lt_floor_add_one ((N:ℝ)^η)]
  have hC : Cη ≤ (2*(X:ℝ))^(1/4:ℝ) := by
    have hc₁ := rpow_le_rpow (by positivity) hc' (by positivity : 0 ≤ η/4)
    rw [← rpow_mul cp.le,show (4:ℝ)/η*(η/4) = 1 by field_simp,rpow_one] at hc₁
    have hc₂ := rpow_le_rpow (by positivity) nyx (by norm_num : (0:ℝ) ≤ 1/4)
    rw [← rpow_mul np.le,show η*(1/4:ℝ) = η/4 by ring] at hc₂
    exact hc₁.trans hc₂
  have hS : (3:ℝ)^(2*S.card) ≤ 3^(2*M) * (2*(X:ℝ))^(1/2:ℝ) := by
    have h := rpow_le_rpow (by positivity) nyx (by norm_num : (0:ℝ) ≤ 1/2)
    rw [← rpow_mul np.le,show η*(1/2:ℝ) = η/2 by ring] at h
    exact (small η hη N h8 S hs).trans (mul_le_mul_of_nonneg_left h (by positivity))
  let c := 16*(2+η)/η
  let Y := 2*(X:ℝ)
  have yp : 0 < Y := by unfold Y;positivity
  have ylog : 0 ≤ log Y := log_nonneg (by unfold Y;linarith)
  have hlog : log (2*(N:ℝ)*X) ≤ c * Y^(1/16:ℝ) := by
    have a : η*log N ≤ log Y := by
      rw [← log_rpow np]
      exact log_le_log (by positivity) nyx
    have b := log_le_sub_one_of_pos (rpow_pos_of_pos yp (1/16:ℝ))
    rw [log_rpow yp] at b
    rw [show 2*(N:ℝ)*X = N*Y by unfold Y;ring,log_mul np.ne' yp.ne']
    unfold c
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left b hη.le]
  have nn : 0 ≤ log (2*(N:ℝ)*X) := log_nonneg (by nlinarith)
  have cp' : 0 < c := by unfold c;positivity
  have hi := pow_le_pow_left₀ nn hlog 4
  have i4 : (Y^(1/16:ℝ))^4 = Y^(1/4:ℝ) := by
    rw [← rpow_mul_natCast yp.le];norm_num
  rw [mul_pow,i4] at hi
  have he : (2000 * ((4 * 3 ^ (S.card + 2) : ℕ) : ℝ))^2 = 72000^2 * (3:ℝ)^(2*S.card) := by
    push_cast
    rw [pow_add, Nat.mul_comm 2 S.card,pow_mul]
    ring
  refine ⟨x4,?_⟩
  rw [he]
  calc
    _ ≤ 72000^2 * (3^(2*M) * Y^(1/2:ℝ)) * (c^4*Y^(1/4:ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hS (by positivity)) hi (by positivity) (by positivity)
    _ = (Cη * Y^(1/2:ℝ)*Y^(1/4:ℝ))/2 := by unfold Cη c;ring
    _ ≤ (Y^(1/4:ℝ) * Y^(1/2:ℝ)*Y^(1/4:ℝ))/2 := by gcongr
    _ = X := by
      rw [← rpow_add yp,← rpow_add yp,show (1:ℝ)/4 + 1/2 + 1/4 = 1 by norm_num,rpow_one]
      unfold Y;ring
end E5

namespace E5
open scoped Classical
set_option maxHeartbeats 30000000 in
theorem leading (hp : (∀ (K : Type) [Field K], (2 : K) ≠ 0 → (3 : K) ≠ 0 →
  ∀ (d₀ a b : K), d₀ ≠ 0 → b ≠ 0 → 4 * d₀ * a ^ 3 - 27 * b ≠ 0 →
    let d₁ : K := -3 * d₀
    let b₁ : K := (27 * b - 4 * a ^ 3 * d₀) / 9
    let onE : K → K → Prop := fun x y => y ^ 2 = x ^ 3 + d₀ * (a * x + b) ^ 2
    let onE' : K → K → Prop := fun u v => v ^ 2 = u ^ 3 + d₁ * (a * u + b₁) ^ 2
    let xNum : K → K := fun x => 3 * x ^ 3 + 4 * d₀ * (a ^ 2 * x ^ 2 + 3 * a * b * x + 3 * b ^ 2)
    let yFac : K → K := fun x => x ^ 3 - 4 * d₀ * b * (a * x + 2 * b)
    let φx : K → K := fun x => xNum x / (3 * x ^ 2)
    let φy : K → K → K := fun x y => y * yFac x / x ^ 3
    let xNum' : K → K := fun u => 3 * u ^ 3 + 4 * d₁ * (a ^ 2 * u ^ 2 + 3 * a * b₁ * u + 3 * b₁ ^ 2)
    let yFac' : K → K := fun u => u ^ 3 - 4 * d₁ * b₁ * (a * u + 2 * b₁)
    let φhx : K → K := fun u => xNum' u / (27 * u ^ 2)
    let φhy : K → K → K := fun u v => v * yFac' u / (27 * u ^ 3)
    let pxN : Polynomial K :=
      Polynomial.C 3 * Polynomial.X ^ 3 +
      Polynomial.C (4 * d₀) *
        (Polynomial.C (a ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (3 * a * b) * Polynomial.X + Polynomial.C (3 * b ^ 2))
    let pxD : Polynomial K := Polynomial.C 3 * Polynomial.X ^ 2
    let pyF : Polynomial K :=
      Polynomial.X ^ 3 - Polynomial.C (4 * d₀ * b) * (Polynomial.C a * Polynomial.X + Polynomial.C (2 * b))
    let pyD : Polynomial K := Polynomial.X ^ 3
    let pxN' : Polynomial K :=
      Polynomial.C 3 * Polynomial.X ^ 3 +
      Polynomial.C (4 * d₁) *
        (Polynomial.C (a ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (3 * a * b₁) * Polynomial.X + Polynomial.C (3 * b₁ ^ 2))
    let pxD' : Polynomial K := Polynomial.C 27 * Polynomial.X ^ 2
    let pyF' : Polynomial K :=
      Polynomial.X ^ 3 - Polynomial.C (4 * d₁ * b₁) * (Polynomial.C a * Polynomial.X + Polynomial.C (2 * b₁))
    let pyD' : Polynomial K := Polynomial.C 27 * Polynomial.X ^ 3
    16 * d₀ ^ 2 * b ^ 3 * (4 * d₀ * a ^ 3 - 27 * b) ≠ 0 ∧
    16 * d₁ ^ 2 * b₁ ^ 3 * (4 * d₁ * a ^ 3 - 27 * b₁) =
      16 * d₀ ^ 2 * b * (4 * d₀ * a ^ 3 - 27 * b) ^ 3 ∧
    16 * d₁ ^ 2 * b₁ ^ 3 * (4 * d₁ * a ^ 3 - 27 * b₁) ≠ 0 ∧
    (∀ x y : K, onE x y → x ≠ 0 → onE' (φx x) (φy x y)) ∧
    (∀ u v : K, onE' u v → u ≠ 0 → onE (φhx u) (φhy u v)) ∧
    (Polynomial.derivative pxN * pxD - pxN * Polynomial.derivative pxD) * pyD =
      pxD ^ 2 * pyF ∧
    (Polynomial.derivative pxN' * pxD' - pxN' * Polynomial.derivative pxD') * pyD' =
      Polynomial.C 3 * pxD' ^ 2 * pyF' ∧
    (∃ c₁ c₂ : K, c₁ = 1 ∧ c₂ = 3 ∧ c₁ * c₂ = 3 ∧
      (∀ x y : K, x ≠ 0 →
        ((Polynomial.eval x (Polynomial.derivative pxN) * Polynomial.eval x pxD -
          Polynomial.eval x pxN * Polynomial.eval x (Polynomial.derivative pxD)) /
          (Polynomial.eval x pxD) ^ 2) * y = c₁ * φy x y) ∧
      (∀ u v : K, u ≠ 0 →
        ((Polynomial.eval u (Polynomial.derivative pxN') * Polynomial.eval u pxD' -
          Polynomial.eval u pxN' * Polynomial.eval u (Polynomial.derivative pxD')) /
          (Polynomial.eval u pxD') ^ 2) * v = c₂ * φhy u v)))) : (∀ (K : Type) [Field K], (2 : K) ≠ 0 → (3 : K) ≠ 0 →
  ∀ (d₀ a b : K), d₀ ≠ 0 → b ≠ 0 → 4 * d₀ * a ^ 3 - 27 * b ≠ 0 →
    let d₁ : K := -3 * d₀
    let b₁ : K := (27 * b - 4 * a ^ 3 * d₀) / 9
    let onE : K → K → Prop := fun x y => y ^ 2 = x ^ 3 + d₀ * (a * x + b) ^ 2
    let onE' : K → K → Prop := fun u v => v ^ 2 = u ^ 3 + d₁ * (a * u + b₁) ^ 2
    let xNum : K → K := fun x => 3 * x ^ 3 + 4 * d₀ * (a ^ 2 * x ^ 2 + 3 * a * b * x + 3 * b ^ 2)
    let yFac : K → K := fun x => x ^ 3 - 4 * d₀ * b * (a * x + 2 * b)
    let φx : K → K := fun x => xNum x / (3 * x ^ 2)
    let φy : K → K → K := fun x y => y * yFac x / x ^ 3
    let xNum' : K → K := fun u => 3 * u ^ 3 + 4 * d₁ * (a ^ 2 * u ^ 2 + 3 * a * b₁ * u + 3 * b₁ ^ 2)
    let yFac' : K → K := fun u => u ^ 3 - 4 * d₁ * b₁ * (a * u + 2 * b₁)
    let φhx : K → K := fun u => xNum' u / (27 * u ^ 2)
    let φhy : K → K → K := fun u v => v * yFac' u / (27 * u ^ 3)
    let pxN : Polynomial K :=
      Polynomial.C 3 * Polynomial.X ^ 3 +
      Polynomial.C (4 * d₀) *
        (Polynomial.C (a ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (3 * a * b) * Polynomial.X + Polynomial.C (3 * b ^ 2))
    let pxD : Polynomial K := Polynomial.C 3 * Polynomial.X ^ 2
    let pyF : Polynomial K :=
      Polynomial.X ^ 3 - Polynomial.C (4 * d₀ * b) * (Polynomial.C a * Polynomial.X + Polynomial.C (2 * b))
    let pyD : Polynomial K := Polynomial.X ^ 3
    let pxN' : Polynomial K :=
      Polynomial.C 3 * Polynomial.X ^ 3 +
      Polynomial.C (4 * d₁) *
        (Polynomial.C (a ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (3 * a * b₁) * Polynomial.X + Polynomial.C (3 * b₁ ^ 2))
    let pxD' : Polynomial K := Polynomial.C 27 * Polynomial.X ^ 2
    let pyF' : Polynomial K :=
      Polynomial.X ^ 3 - Polynomial.C (4 * d₁ * b₁) * (Polynomial.C a * Polynomial.X + Polynomial.C (2 * b₁))
    let pyD' : Polynomial K := Polynomial.C 27 * Polynomial.X ^ 3
    16 * d₀ ^ 2 * b ^ 3 * (4 * d₀ * a ^ 3 - 27 * b) ≠ 0 ∧
    16 * d₁ ^ 2 * b₁ ^ 3 * (4 * d₁ * a ^ 3 - 27 * b₁) =
      16 * d₀ ^ 2 * b * (4 * d₀ * a ^ 3 - 27 * b) ^ 3 ∧
    16 * d₁ ^ 2 * b₁ ^ 3 * (4 * d₁ * a ^ 3 - 27 * b₁) ≠ 0 ∧
    (∀ x y : K, onE x y → x ≠ 0 → onE' (φx x) (φy x y)) ∧
    (∀ u v : K, onE' u v → u ≠ 0 → onE (φhx u) (φhy u v)) ∧
    (Polynomial.derivative pxN * pxD - pxN * Polynomial.derivative pxD) * pyD =
      pxD ^ 2 * pyF ∧
    (Polynomial.derivative pxN' * pxD' - pxN' * Polynomial.derivative pxD') * pyD' =
      Polynomial.C 3 * pxD' ^ 2 * pyF' ∧
    (∃ c₁ c₂ : K, c₁ = 1 ∧ c₂ = 3 ∧ c₁ * c₂ = 3 ∧
      (∀ x y : K, x ≠ 0 →
        ((Polynomial.eval x (Polynomial.derivative pxN) * Polynomial.eval x pxD -
          Polynomial.eval x pxN * Polynomial.eval x (Polynomial.derivative pxD)) /
          (Polynomial.eval x pxD) ^ 2) * y = c₁ * φy x y) ∧
      (∀ u v : K, u ≠ 0 →
        ((Polynomial.eval u (Polynomial.derivative pxN') * Polynomial.eval u pxD' -
          Polynomial.eval u pxN' * Polynomial.eval u (Polynomial.derivative pxD')) /
          (Polynomial.eval u pxD') ^ 2) * v = c₂ * φhy u v)) ∧
    (∀ x y : K, onE x y → x ≠ 0 → y ≠ 0 → xNum x ≠ 0 →
      let lam2 : K := (3 * x ^ 2 + 2 * d₀ * a ^ 2 * x + 2 * d₀ * a * b) / (2 * y)
      let x2 : K := lam2 ^ 2 - d₀ * a ^ 2 - 2 * x
      let y2 : K := -(lam2 * (x2 - x) + y)
      x2 ≠ x ∧
      φx x ≠ 0 ∧
      let lam3 : K := (y2 - y) / (x2 - x)
      let x3 : K := lam3 ^ 2 - d₀ * a ^ 2 - x - x2
      let y3 : K := -(lam3 * (x3 - x) + y)
      onE x2 y2 ∧ onE x3 y3 ∧ φhx (φx x) = x3 ∧ φhy (φx x) (φy x y) = y3)) := by
  intro K _ h2 h3 d a b hd hb hdb d' b' onE onE' X Y fx fy X' Y' gx gy nx dx cy dy nx' dx' cy' dy'
  obtain ⟨h₁,h₂,h₃,f,g,h₆,h₇,h₈⟩ := hp K h2 h3 d a b hd hb hdb
  refine ⟨h₁,h₂,h₃,f,g,h₆,h₇,h₈,?_⟩
  intro x y he hx hy hX l u v
  let A := 3*x^2+2*d*a^2*x+2*d*a*b
  let B := x*X x
  let P := x^3+d*(a*x+b)^2
  have nb : B ≠ 0 := mul_ne_zero hx hX
  have h9 : (9:K) ≠ 0 := by rw [show (9:K)=3^2 by ring]; exact pow_ne_zero _ h3
  have h27 : (27:K) ≠ 0 := by rw [show (27:K)=3^3 by ring]; exact pow_ne_zero _ h3
  have h4 : (4:K) ≠ 0 := by rw [show (4:K)=2^2 by ring]; exact pow_ne_zero _ h2
  change y^2 = P at he
  have hl : l = A/(2*y) := rfl
  have al : 2*l*y = A := by rw [hl]; field_simp
  have fact : u - x = -B/(4*y^2) := by
    unfold u
    rw [hl]
    field_simp
    rw [he]
    unfold P A B X
    ring
  have nu : u ≠ x := sub_ne_zero.mp (fact.symm ▸ (div_ne_zero (neg_ne_zero.mpr nb)
    (mul_ne_zero h4 (pow_ne_zero _ hy))))
  have nf : fx x ≠ 0 := div_ne_zero hX (mul_ne_zero h3 (pow_ne_zero _ hx))
  refine ⟨nu,nf,?_⟩
  intro r w z
  have hu : onE u v := by
    change (-(l*(u-x)+y))^2 = u^3+d*(a*u+b)^2
    have ueq : l^2-d*a^2-2*x-u = 0 := sub_self _
    unfold P at he
    unfold A at al
    linear_combination he + (u-x)*al + (u-x)^2*ueq
  have er : r = -l + 8*y^3/B := by
    change (-(l*(u-x)+y)-y)/(u-x) = _
    rw [fact]
    field_simp
    ring
  have ew : w = x+8*P*(8*P^2-A*B)/B^2 := by
    change r^2 - d*a^2 - x - (l^2 - d*a^2 - 2*x) = _
    rw [er,hl,← he]
    field_simp
    ring
  have ez : z = y*(4*(A*B-16*P^2)*(8*P^2-A*B)/B^3-1) := by
    change -(r*(w-x)+y) = _
    rw [er,ew,hl,← he]
    field_simp
    ring
  have xeq : gx (fx x) = w := by
    rw [ew]
    unfold gx X' fx d' b' B
    field_simp
    unfold P A X
    ring
  have yeq : gy (fx x) (fy x y) = z := by
    rw [ez]
    unfold gy Y' fx fy d' b' B
    field_simp
    unfold P A X Y
    ring
  refine ⟨hu,?_,xeq,yeq⟩
  rw [← xeq,← yeq]
  exact g _ _ (f _ _ he hx) nf
end E5

theorem Conjectures.Erdos.Ms20OddprimeVelu3isogenyAndShortWindowNormalization : (letI := Classical.propDecidable;
(∀ (K : Type) [Field K], (2 : K) ≠ 0 → (3 : K) ≠ 0 →
  ∀ (d₀ a b : K), d₀ ≠ 0 → b ≠ 0 → 4 * d₀ * a ^ 3 - 27 * b ≠ 0 →
    let d₁ : K := -3 * d₀
    let b₁ : K := (27 * b - 4 * a ^ 3 * d₀) / 9
    let onE : K → K → Prop := fun x y => y ^ 2 = x ^ 3 + d₀ * (a * x + b) ^ 2
    let onE' : K → K → Prop := fun u v => v ^ 2 = u ^ 3 + d₁ * (a * u + b₁) ^ 2
    let xNum : K → K := fun x => 3 * x ^ 3 + 4 * d₀ * (a ^ 2 * x ^ 2 + 3 * a * b * x + 3 * b ^ 2)
    let yFac : K → K := fun x => x ^ 3 - 4 * d₀ * b * (a * x + 2 * b)
    let φx : K → K := fun x => xNum x / (3 * x ^ 2)
    let φy : K → K → K := fun x y => y * yFac x / x ^ 3
    let xNum' : K → K := fun u => 3 * u ^ 3 + 4 * d₁ * (a ^ 2 * u ^ 2 + 3 * a * b₁ * u + 3 * b₁ ^ 2)
    let yFac' : K → K := fun u => u ^ 3 - 4 * d₁ * b₁ * (a * u + 2 * b₁)
    let φhx : K → K := fun u => xNum' u / (27 * u ^ 2)
    let φhy : K → K → K := fun u v => v * yFac' u / (27 * u ^ 3)
    let pxN : Polynomial K :=
      Polynomial.C 3 * Polynomial.X ^ 3 +
      Polynomial.C (4 * d₀) *
        (Polynomial.C (a ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (3 * a * b) * Polynomial.X + Polynomial.C (3 * b ^ 2))
    let pxD : Polynomial K := Polynomial.C 3 * Polynomial.X ^ 2
    let pyF : Polynomial K :=
      Polynomial.X ^ 3 - Polynomial.C (4 * d₀ * b) * (Polynomial.C a * Polynomial.X + Polynomial.C (2 * b))
    let pyD : Polynomial K := Polynomial.X ^ 3
    let pxN' : Polynomial K :=
      Polynomial.C 3 * Polynomial.X ^ 3 +
      Polynomial.C (4 * d₁) *
        (Polynomial.C (a ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (3 * a * b₁) * Polynomial.X + Polynomial.C (3 * b₁ ^ 2))
    let pxD' : Polynomial K := Polynomial.C 27 * Polynomial.X ^ 2
    let pyF' : Polynomial K :=
      Polynomial.X ^ 3 - Polynomial.C (4 * d₁ * b₁) * (Polynomial.C a * Polynomial.X + Polynomial.C (2 * b₁))
    let pyD' : Polynomial K := Polynomial.C 27 * Polynomial.X ^ 3
    16 * d₀ ^ 2 * b ^ 3 * (4 * d₀ * a ^ 3 - 27 * b) ≠ 0 ∧
    16 * d₁ ^ 2 * b₁ ^ 3 * (4 * d₁ * a ^ 3 - 27 * b₁) =
      16 * d₀ ^ 2 * b * (4 * d₀ * a ^ 3 - 27 * b) ^ 3 ∧
    16 * d₁ ^ 2 * b₁ ^ 3 * (4 * d₁ * a ^ 3 - 27 * b₁) ≠ 0 ∧
    (∀ x y : K, onE x y → x ≠ 0 → onE' (φx x) (φy x y)) ∧
    (∀ u v : K, onE' u v → u ≠ 0 → onE (φhx u) (φhy u v)) ∧
    (Polynomial.derivative pxN * pxD - pxN * Polynomial.derivative pxD) * pyD =
      pxD ^ 2 * pyF ∧
    (Polynomial.derivative pxN' * pxD' - pxN' * Polynomial.derivative pxD') * pyD' =
      Polynomial.C 3 * pxD' ^ 2 * pyF' ∧
    (∃ c₁ c₂ : K, c₁ = 1 ∧ c₂ = 3 ∧ c₁ * c₂ = 3 ∧
      (∀ x y : K, x ≠ 0 →
        ((Polynomial.eval x (Polynomial.derivative pxN) * Polynomial.eval x pxD -
          Polynomial.eval x pxN * Polynomial.eval x (Polynomial.derivative pxD)) /
          (Polynomial.eval x pxD) ^ 2) * y = c₁ * φy x y) ∧
      (∀ u v : K, u ≠ 0 →
        ((Polynomial.eval u (Polynomial.derivative pxN') * Polynomial.eval u pxD' -
          Polynomial.eval u pxN' * Polynomial.eval u (Polynomial.derivative pxD')) /
          (Polynomial.eval u pxD') ^ 2) * v = c₂ * φhy u v)) ∧
    (∀ x y : K, onE x y → x ≠ 0 → y ≠ 0 → xNum x ≠ 0 →
      let lam2 : K := (3 * x ^ 2 + 2 * d₀ * a ^ 2 * x + 2 * d₀ * a * b) / (2 * y)
      let x2 : K := lam2 ^ 2 - d₀ * a ^ 2 - 2 * x
      let y2 : K := -(lam2 * (x2 - x) + y)
      x2 ≠ x ∧
      φx x ≠ 0 ∧
      let lam3 : K := (y2 - y) / (x2 - x)
      let x3 : K := lam3 ^ 2 - d₀ * a ^ 2 - x - x2
      let y3 : K := -(lam3 * (x3 - x) + y)
      onE x2 y2 ∧ onE x3 y3 ∧ φhx (φx x) = x3 ∧ φhy (φx x) (φy x y) = y3)) ∧
(∀ (N : ℕ), 2 ≤ N → ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p ∧ p ∣ N) →
  Nat.factorial S.card ≤ N ∧ 4 * 3 ^ (S.card + 2) ≤ N ^ 20) ∧
(∀ (N n X : ℕ), 2 ≤ N → 1 ≤ n → n ≤ N ^ 20 → 4 ≤ X →
  let B : ℝ := Real.log (2 * (N : ℝ) * (X : ℝ))
  (2000 * (n : ℝ)) ^ 2 * B ^ 4 ≤ (X : ℝ) →
  Real.sqrt (X : ℝ) *
    ((B / (2 * Real.pi) + 2) * (n : ℝ) * (Real.log (N : ℝ) + Real.log (n : ℝ)) +
      (B ^ 2 / (8 * Real.pi) + 2) * (n : ℝ)) +
    (n : ℝ) * (Real.sqrt (X : ℝ) * Real.log (X : ℝ) + Real.log (N : ℝ)) ≤
    100 * (n : ℝ) * Real.sqrt (X : ℝ) * B ^ 2) ∧
(∀ (η : ℝ), 0 < η →
  let M : ℕ := Nat.ceil (Real.exp (4 * Real.log 3 / η))
  let Cη : ℝ := 2 * (72000 : ℝ) ^ 2 * (3 : ℝ) ^ (2 * M) * (16 * (2 + η) / η) ^ 4
  let N₀ : ℕ := max 8 (max (Nat.ceil ((4 : ℝ) ^ (1 / η))) (Nat.ceil (Cη ^ (4 / η))))
  ∀ (N : ℕ), N₀ ≤ N →
    ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p ∧ p ∣ N) →
      ∀ (X : ℕ), Nat.floor ((N : ℝ) ^ η) ≤ X →
        4 ≤ X ∧
        (2000 * ((4 * 3 ^ (S.card + 2) : ℕ) : ℝ)) ^ 2 *
          (Real.log (2 * (N : ℝ) * (X : ℝ))) ^ 4 ≤ (X : ℝ))) := by
  exact ⟨E5.leading E5.poly, E5.factorial, E5.normalization, E5.window⟩
