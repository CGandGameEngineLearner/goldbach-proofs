import Conjectures.TriangleLogSaving.Gi02.PriorBase
import Conjectures.TriangleLogSaving.Gh08.Ints

-- Adapted from our own GI01 proof (allezgavin), with the original credits.
-- Uses our verified GH08 outerInt and DC04 Fourier phase.
open Finset Filter Real DR AreaH
open scoped Topology Classical
noncomputable section
namespace FArc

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

theorem conclude (run : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (hi j : Bool) (a : ℝ),
    ‖wave n hi j a - (main hi j:ℂ)*signal n 1 a‖*(log n)^2 ≤ C*n) :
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
∀ θ : ℝ, err θ * (Real.log n)^2 ≤ K*n) := by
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
  obtain ⟨C,hC,H⟩ := run
  obtain ⟨N,hN⟩ := eventually_atTop.1 H
  refine ⟨(1+|cU/cE|)*(2*C) + (1+|cD/cE|)*(2*C) + 2*C, by positivity, N, ?_⟩
  intro n hn _ _ G A E U D phase z err θ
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
  have eB := addError (sq_nonneg _) (hN n hn false false θ) (hN n hn false true θ)
  have uB := addError (sq_nonneg _) (hN n hn true false θ) (hN n hn true true θ)
  have dB := hN n hn false true θ
  rw [hE, ← hzE] at eB
  rw [hU, ← hzU] at uB
  rw [hD, ← hzD] at dB
  have h0 : 0 ≤ C*n := by positivity
  have bU := ratioError (sq_nonneg _) he uB eB
  have bD := ratioError (sq_nonneg _) he (dB.trans (by linarith only [h0] : C*n ≤ 2*(C*n))) eB
  unfold err
  rw [hG, add_mul, add_mul]
  linarith only [bU,bD,eB]

end FArc
