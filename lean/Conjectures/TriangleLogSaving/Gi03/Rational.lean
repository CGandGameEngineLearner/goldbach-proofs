import Conjectures.TriangleLogSaving.Gi01.Core
import Conjectures.TriangleLogSaving.Gi01.ApplyMain
import Conjectures.TriangleLogSaving.Gh08.Ints
import Conjectures.TriangleLogSaving.Gi01.Pack
import Conjectures.TriangleLogSaving.Gi01.Pulse

/- SPDX-License-Identifier: Apache-2.0
   Adapted from Gi01.Cases and Gi01.Conclude of Goldbach Proofs at 133b0fd6fb.
   The finite reduced fractions needed by the window estimator all lie in
   the region of the progression estimate. No minor arc input is needed. -/
open Finset Filter Real DR AreaH FArc
open scoped Topology Classical
noncomputable section
namespace GIB.Rational

def admissible (n : ℕ) (a : ℝ) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ (log n)^10 + 1 ∧ ∃ z : ℤ, a*q = z

private theorem roomLog (d : ℕ) : ∀ᶠ y : ℝ in atTop, (2 * log y)^d ≤ y := by
  have h := (isLittleO_log_rpow_rpow_atTop (↑d) (show (0:ℝ) < 1 by norm_num)).bound
    (show (0:ℝ) < 1 / 2^d by positivity)
  filter_upwards [h, eventually_ge_atTop 1] with y hy hy1
  have hl := Real.log_nonneg hy1
  have hy0 : 0 ≤ y := by linarith
  simp only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg hy0, abs_of_nonneg (pow_nonneg hl d)] at hy
  rw [mul_comm, mul_pow]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^d)).mp
  rwa [div_mul_eq_mul_div, one_mul] at hy

private theorem chooseScale : ∀ᶠ n : ℕ in atTop, ∃ T : ℕ,
    big T n ∧ ∀ X, Scale T X → AP T X := by
  obtain ⟨B, hb⟩ := eventually_atTop.1 uniformAP
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hl.eventually (eventually_ge_atTop (B:ℝ)),
    hl.eventually (eventually_ge_atTop 1024),
    tendsto_natCast_atTop_atTop.eventually (roomLog 1000000)] with n ha hn hr
  change (B:ℝ) ≤ log n at ha
  change 1024 ≤ log n at hn
  let T := ⌈log n⌉₊
  have lo : log n ≤ T := Nat.le_ceil _
  have hi : (T:ℝ) ≤ 2*log n := by
    have hh : (T:ℝ) < log n + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  refine ⟨T, ⟨?_, lo, hi, (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 1000000).trans hr⟩,
    hb T (by exact_mod_cast ha.trans lo)⟩
  exact_mod_cast hn.trans lo

private theorem combineErr {x y z p q w : ℂ} {L c : ℝ} (hl : 0 ≤ L)
    (hx : ‖x-y‖ ≤ ‖p-q‖) (hy : ‖y-z‖*L ≤ c)
    (hp : ‖p-w‖*L ≤ c) (hq : ‖q-w‖*L ≤ c) : ‖x-z‖*L ≤ 3*c := by
  have ha := dist_triangle x y z
  have hb := dist_triangle p w q
  simp only [dist_eq_norm] at ha hb
  rw [norm_sub_rev w q] at hb
  linarith [mul_le_mul_of_nonneg_right ha hl, mul_le_mul_of_nonneg_right (hx.trans hb) hl]

theorem majorCases (maj : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (T : ℕ), big T n →
    (∀ X, Scale T X → AP T X) → ∀ a : ℝ, near n a (T^400) →
    ∀ (hi j : Bool) (η : ℝ), |η| ≤ margin n →
      ‖pattern n hi j η a - (main hi j:ℂ)*signal n 1 a‖*(log n)^2 ≤ C*n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (hi j : Bool) (a : ℝ), admissible n a →
    ‖wave n hi j a - (main hi j:ℂ)*signal n 1 a‖*(log n)^2 ≤ C*n := by
  obtain ⟨C, hc, hm⟩ := maj
  refine ⟨3*C, by positivity, ?_⟩
  filter_upwards [hm, chooseScale, eventually_ge_atTop (100:ℕ)] with n hmaj hT hn
  obtain ⟨T, g, ap⟩ := hT
  intro hi j a had
  have ha : near n a (T^400) := by
    obtain ⟨q,hq,hqt,z,hz⟩ := had
    have hn' : 0 ≤ log n := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have ht : (2:ℝ) ≤ T := by exact_mod_cast (show 2 ≤ T by have := g.1; omega)
    have h₁ : (1:ℝ) ≤ T := by linarith
    have h₂ : (q:ℝ) ≤ (T:ℝ)^400 := calc
      _ ≤ (log n)^10 + 1 := hqt
      _ ≤ (T:ℝ)^10 + 1 := by gcongr; exact g.2.1
      _ ≤ (T:ℝ)^10 * 2 := by linarith only [one_le_pow₀ (n:=10) h₁]
      _ ≤ (T:ℝ)^10 * T := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = (T:ℝ)^11 := (pow_succ _ _).symm
      _ ≤ (T:ℝ)^400 := pow_le_pow_right₀ h₁ (by decide)
    exact ⟨q,hq,by exact_mod_cast h₂,z,by rw [hz]; simp⟩
  have hz : near n 0 (T^400) := ⟨1, le_rfl, pow_pos g.scale.pos _, 0, by simp⟩
  have h0 := hmaj T g ap 0 hz hi j
  have hp : 0 ≤ margin n :=
    div_nonneg (log_nonneg (by norm_num)) (log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
  have he := (abs_of_nonneg hp).le
  rw [mul_assoc]
  exact combineErr (sq_nonneg _) (sandwich n hn hi j a)
    (hmaj T g ap a ha hi j _ he) (h0 _ (by rw [abs_neg]; exact he)) (h0 _ he)

private theorem fullWave (n : ℕ) (hi : Bool) (a : ℝ) :
    (∑ h ∈ (tones n).filter (fun h => if hi then n^2 < h.1^5 else h.1^5 ≤ n^2),
      e (a*(h.1*h.2:ℕ))) = wave n hi false a + wave n hi true a := by
  rw [← sum_filter_add_sum_filter_not _ (fun h => h.2.Prime)]
  simp only [wave, tagged, filter_filter, Bool.false_eq_true, ite_false, ite_true]

private theorem integralCurve (hi : Bool) :
    main hi true = ∫ t in (leftE hi)..(rightE hi), log (3-4*t)/(t*(1-t)) := by
  unfold main
  apply intervalIntegral.integral_congr
  intro t _
  simp only [curve, ite_true, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem addError {x y z : ℂ} {u v C L : ℝ} (hL : 0 ≤ L)
    (hx : ‖x - (u:ℂ)*z‖ * L ≤ C) (hy : ‖y - (v:ℂ)*z‖ * L ≤ C) :
    ‖x+y - ((u+v:ℝ):ℂ)*z‖ * L ≤ 2*C := by
  rw [Complex.ofReal_add, add_mul, add_sub_add_comm]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) hL).trans ?_
  rw [add_mul]
  linarith

private theorem ratioError {x y z : ℂ} {u v C L : ℝ} (hL : 0 ≤ L) (hv : 0 < v)
    (hx : ‖x - (u:ℂ)*z‖ * L ≤ C) (hy : ‖y - (v:ℂ)*z‖ * L ≤ C) :
    ‖x - ((u/v:ℝ):ℂ)*y‖ * L ≤ (1+|u/v|)*C := by
  have h : ((u/v:ℝ):ℂ) * v = (u:ℂ) := by
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hv.ne']
  rw [show x - ((u/v:ℝ):ℂ)*y = (x-u*z) - ((u/v:ℝ):ℂ)*(y-v*z) by
    rw [mul_sub, ← mul_assoc, h]; ring]
  refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) hL).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, add_mul, mul_assoc, add_mul, one_mul]
  exact add_le_add hx (mul_le_mul_of_nonneg_left hy (abs_nonneg _))

theorem conclude :
(open scoped Classical in
let F := fun a : ℝ => Real.log (3-4*a)/(a*(1-a))
let cD := ∫ a in (1/3:ℝ)..(2/5:ℝ), F a
let cE := Real.log (4/3) + cD
let cU := Real.log (3/2) + ∫ a in (2/5:ℝ)..(1/2:ℝ), F a
∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let G := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n ∧ x.Prime
let A := ((Finset.Icc 2 n) ×ˢ (Finset.Icc 2 n)).filter fun a =>
 let p := a.1
 let u := a.2
 p.Prime ∧ n < p^3 ∧ p ≤ u ∧ n ≤ 4*(p*u) ∧ 2*(p*u) < n ∧
 n < u.minFac^4
let E := A.filter fun a => a.1^5 ≤ n^2
let U := A.filter fun a => n^2 < a.1^5
let D := E.filter fun a => ¬ a.2.Prime
let phase := fun (a : ℝ) (x : ℕ) => Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (a:ℂ) * (x:ℂ))
let z := fun (C : Finset (ℕ × ℕ)) (a : ℝ) => ∑ h ∈ C, phase a (h.1*h.2)
let err := fun a : ℝ => ‖z U a - ((cU/cE:ℝ):ℂ)*z E a‖ + ‖z D a - ((cD/cE:ℝ):ℂ)*z E a‖ + ‖z E a - (cE:ℂ)*(∑ x ∈ G, phase a x)‖
∀ θ : ℝ, admissible n θ → err θ * (Real.log n)^2 ≤ K*n) := by
  intro F cD cE cU
  have hd : 0 ≤ cD := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : 0 < 1-t := by linarith [ht.2]
    exact div_nonneg (log_nonneg (by linarith [ht.2])) (by positivity)
  have he : 0 < cE := add_pos_of_pos_of_nonneg (log_pos (by norm_num)) hd
  have hD : main false true = cD := integralCurve false
  have hE : main false false + main false true = cE := by
    rw [hD]
    exact congrArg (fun t : ℝ => t + cD) (outerInt false)
  have hU : main true false + main true true = cU :=
    congrArg₂ (· + ·) (outerInt true) (integralCurve true)
  obtain ⟨C,hC,H⟩ := majorCases (applyMain shift signalBound)
  obtain ⟨N,hN⟩ := eventually_atTop.1 H
  refine ⟨(1+|cU/cE|)*(2*C) + (1+|cD/cE|)*(2*C) + 2*C, by positivity, N, ?_⟩
  intro n hn _ _ G A E U D phase z err θ had
  have hp (x : ℕ) : phase θ x = e (θ*x) := by
    unfold phase e
    push_cast
    congr 1
    ring
  have hg : G = win n 1 := by
    ext q
    simp only [G, win, mem_filter, mem_Icc, one_mul]
    constructor
    · rintro ⟨⟨_,hu⟩,hl,hh,hp'⟩
      exact ⟨⟨hp'.two_le,hu⟩,hp',hl,hh⟩
    rintro ⟨⟨hl,hu⟩,hp',hh,hq⟩
    exact ⟨⟨by omega,hu⟩,hh,hq,hp'⟩
  have hG : (∑ x ∈ G, phase θ x) = signal n 1 θ := by
    simp only [hg, hp, signal, one_mul]
  have hzE : z E θ = wave n false false θ + wave n false true θ := by
    simp only [z, hp]
    exact fullWave n false θ
  have hzU : z U θ = wave n true false θ + wave n true true θ := by
    simp only [z, hp]
    exact fullWave n true θ
  have hzD : z D θ = wave n false true θ := by
    simp only [z, hp, D, E, filter_filter, wave, tagged, Bool.false_eq_true, ite_false, ite_true]
    rfl
  have eB := addError (sq_nonneg _) (hN n hn false false θ had) (hN n hn false true θ had)
  have uB := addError (sq_nonneg _) (hN n hn true false θ had) (hN n hn true true θ had)
  have dB := hN n hn false true θ had
  rw [hE, ← hzE] at eB
  rw [hU, ← hzU] at uB
  rw [hD, ← hzD] at dB
  have h0 : 0 ≤ C*n := by positivity
  have bU := ratioError (sq_nonneg _) he uB eB
  have bD := ratioError (sq_nonneg _) he (dB.trans (by linarith only [h0] : C*n ≤ 2*(C*n))) eB
  unfold err
  rw [hG, add_mul, add_mul]
  linarith only [bU,bD,eB]

end GIB.Rational
