import Mathlib
import Conjectures.Goldbach.AtgRestoreLogs
import Conjectures.Goldbach.VinogradovPolylogMinorSaving
import Conjectures.Goldbach.Type2MovingDiagonalMoment
-- SPDX-License-Identifier: Apache-2.0

noncomputable section
namespace MovingArc
open Real Finset Filter AtgWheel RestoreArc MeasureTheory
open Conjectures.Goldbach

def Loose (m : ℕ) (t : ℝ) := t ∈ Set.Icc (0:ℝ) 1 ∧
  ∀ q a : ℕ, 1 ≤ q → 4*(q:ℝ) ≤ L m^2 → a ≤ q → L m^2 / (4*m) < |q*t - (a:ℝ)|

def WideAp (n : ℕ) :=
  ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ L n^40 → ∀ m : ℕ, 1 ≤ m → m ≤ n → ∀ r < q, Nat.Coprime r q →
    |ap q r m - (m:ℝ) / q.totient| ≤ (n:ℝ) / L n^100

theorem eventually_wide : ∀ᶠ n : ℕ in atTop, WideAp n := by
  obtain ⟨C,hC,hAP⟩ := GrhProgressionError LFunction_eq_zero_re
  have ht := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [eventually_ready,ht.eventually (FifthAP.log_small (9*C+3) 102),ht.eventually (FifthAP.log_small 1 40)]
    with n h hs h40 q hq1 hqq m hm hmn r hr hc
  simp only [one_mul] at h40
  have hl := h.lpos
  have hl1 : 1 ≤ L n := by linarith [h.log]
  have hn := h.posR
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by linarith [h.big])
  have hq1' : (1:ℝ) ≤ q := by exact_mod_cast hq1
  have hq0 : (0:ℝ) < q := by linarith
  have hqle : (q:ℝ) ≤ n := hqq.trans (h40.trans (Real.sqrt_le_iff.mpr ⟨hn.le,by nlinarith only [hn2]⟩))
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hmle : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have hsn : 1 ≤ √(n:ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ n by linarith)
  have hu : |ap q r m - (m:ℝ)/q.totient| ≤ (9*C+3)*√n*L n^2 := by
    rcases eq_or_lt_of_le hm with h1|h2
    · subst m
      have hzero : ap q r 1 = 0 := by
        apply sum_eq_zero
        intro i hi
        have hle := mem_range.mp (mem_filter.mp hi).1
        have hnp : ¬i.Prime := fun hp => by have := hp.two_le; omega
        simp [pr,hnp]
      rw [hzero,Nat.cast_one,zero_sub,abs_neg,abs_of_nonneg (by positivity)]
      have ht := (div_le_one (FifthAP.phi_pos hq1)).mpr (FifthAP.phi_ge hq1)
      exact ht.trans (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith) hsn) (one_le_pow₀ hl1))
    have h1 : Real.log (2 * (q:ℝ) * m) ≤ 3 * L n := by
      have hv : 2 * (q:ℝ) * m ≤ (n:ℝ)^3 := by rw [pow_succ,sq]; gcongr
      have h' := Real.log_le_log (by positivity) hv
      rwa [Real.log_pow,Nat.cast_ofNat] at h'
    have h2' : 0 ≤ Real.log (2 * (q:ℝ) * m) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) hq1') hm1)
    have h3 : Real.log m ≤ L n^2 :=
      (Real.log_le_log hm0 hmle).trans (le_self_pow₀ hl1 (by decide))
    have hd := FifthAP.pre_diff m hm1 q r
    rw [Nat.floor_natCast] at hd
    rw [ap_eq hr]
    have h4 : 2 * √m * Real.log m ≤ 2*√n * L n^2 := by
      have := Real.log_nonneg hm1
      gcongr
    have h5 : C * √m * (Real.log (2 * (q:ℝ) * m))^2 ≤ C * √n * (3*L n)^2 := by gcongr
    refine (abs_sub_le _ _ _).trans ((add_le_add (hd.trans h4)
      ((hAP q r m hq1 hc h2).trans h5)).trans ?_)
    linarith only [show 0 ≤ √n * L n^2 by positivity]
  refine hu.trans ?_
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = ((9*C+3) * L n ^ 102) * √n := by ring
    _ ≤ √n * √n := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt hn.le

structure Size (n : ℕ) : Prop extends Ready n where
  large : 100*L n^40 ≤ (n:ℝ)
  more : 20 ≤ L n

theorem eventually_size : ∀ᶠ n : ℕ in atTop, Size n := by
  have ht := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have hl : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp ht
  filter_upwards [eventually_ready,ht.eventually (FifthAP.log_small 100 40),
    hl.eventually_ge_atTop 20] with n h hh hL
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h.pos
  exact ⟨h,hh.trans (Real.sqrt_le_iff.mpr ⟨h.posR.le,by nlinarith⟩),hL⟩

theorem Size.lt_pow {n : ℕ} (h : Size n) {k : ℕ} (hk : k ≤ 40) :
    100*L n^k ≤ (n:ℝ) :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [h.more]) hk)
    (by norm_num)).trans h.large

theorem Size.lt_n {n : ℕ} (h : Size n) {k : ℕ} (hk : k ≤ 40) :
    L n^k ≤ (n:ℝ) := by linarith [h.lt_pow hk,Nat.cast_nonneg (α := ℝ) n]

theorem Size.absorb {n : ℕ} (h : Size n) : 10*L n ≤ (n:ℝ)/L n^2 := by
  rw [le_div_iff₀ (pow_pos h.lpos 2)]
  linarith [h.lt_pow (show 3 ≤ 40 by decide),Nat.cast_nonneg (α := ℝ) n]

theorem phase_unit (t : ℝ) : ‖abelE t‖ = 1 := by
  unfold abelE
  rw [Complex.norm_exp]
  simp

theorem phase_add (s t : ℝ) : abelE (s+t) = abelE s * abelE t := by
  unfold abelE
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end MovingArc
end

noncomputable section
namespace MovingArc
open Real Finset Filter AtgWheel RestoreArc MeasureTheory
open Conjectures.Goldbach OAI.Problem337.RealPhase

theorem phase_sep (u : ℝ) : integerDistance u ≤ ‖abelE u - 1‖ := by
  rw [abelE,mul_comm _ Complex.I,OAI.Problem337.norm_exp_phase_sub_one]
  linarith [two_integerDistance_le_abs_sin u,integerDistance_nonneg u]

theorem periodic (l r d : ℕ) (hl : l ≤ r) (w : ℕ → ℝ)
    (hw : ∀ k, |w k| ≤ 4) (hp : ∀ k, w (d+k) = w k) (t : ℝ) :
    ‖∑ k ∈ Icc l r, (w k:ℂ) * abelE (k*t)‖ * integerDistance (d*t) ≤ 8*d := by
  let g (k : ℕ) := (w k:ℂ) * abelE (k*t)
  have he (k : ℕ) : g (d+k) = g k * abelE (d*t) := by
    unfold g
    rw [hp,Nat.cast_add,add_mul,MovingArc.phase_add]
    ring
  have hd (x : ℕ) : ‖∑ k ∈ Ico x (x+d), g k‖ ≤ 4*d := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => (4:ℝ)) (fun k _ => ?_)).trans ?_)
    · unfold g; rw [norm_mul,phase_unit,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact hw _
    · rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.add_sub_cancel_left,mul_comm]
  have hi : Icc l r = Ico l (r+1) := by ext; simp
  rw [hi]
  change ‖∑ k ∈ Ico l (r+1), g k‖ * _ ≤ _
  refine (mul_le_mul_of_nonneg_left (phase_sep _) (norm_nonneg _)).trans ?_
  rw [← norm_mul,mul_sub,mul_one,sum_mul]
  simp_rw [← he]
  rw [sum_Ico_add]
  have h₁ := sum_Ico_consecutive g (show l ≤ r+1 by omega) (Nat.le_add_right _ d)
  have h₂ := sum_Ico_consecutive g (Nat.le_add_right l d) (show l+d ≤ r+1+d by omega)
  rw [show (∑ k ∈ Ico (l+d) (r+1+d), g k) - (∑ k ∈ Ico l (r+1), g k) =
      (∑ k ∈ Ico (r+1) (r+1+d), g k) - (∑ k ∈ Ico l (l+d), g k) by
        rw [sub_eq_sub_iff_add_eq_add,add_comm, h₂, add_comm (∑ k ∈ Ico (r+1) (r+1+d), g k), h₁]]
  refine (norm_sub_le _ _).trans ((add_le_add (hd _) (hd _)).trans ?_)
  linarith

theorem k_decay {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hb : |β| < 1/2) :
    ‖abelK n β‖ * |β| ≤ 8 := by
  have hround : round β = 0 := round_eq_zero_iff.mpr ⟨(abs_lt.mp hb).1.le,(abs_lt.mp hb).2⟩
  have h := periodic 1 n 1 hn (fun _ => 1) (by norm_num) (fun _ => rfl) β
  simpa only [abelK,Complex.ofReal_one,one_mul,Nat.cast_one,mul_one,
    integerDistance,hround,Int.cast_zero,sub_zero] using h

theorem k_size (n : ℕ) (β : ℝ) : ‖abelK n β‖ ≤ n := by
  unfold abelK
  refine (norm_sum_le _ _).trans ?_
  simp [phase_unit,Nat.card_Icc]

theorem model_sep {n : ℕ} (h : Size n) {t : ℝ} (ht : Loose n t) :
    L n^2 / (4*n) ≤ integerDistance (30*t) := by
  let a := round (30*t)
  have hr : |30*t-(a:ℝ)| ≤ 1/2 := abs_sub_round _
  have h1 : 0 ≤ (a:ℤ) := by
    have ha : (-1:ℝ) < a := by linarith [(abs_le.mp hr).1,(abs_le.mp hr).2,ht.1.1]
    have : (-1:ℤ) < a := by exact_mod_cast ha
    omega
  have h2 : a ≤ 30 := by
    have ha : (a:ℝ) < 31 := by linarith [(abs_le.mp hr).1,ht.1.2]
    have : a < (31:ℤ) := by exact_mod_cast ha
    omega
  have hw := ht.2 30 a.toNat (by decide) (by norm_num; nlinarith [h.more]) (by omega)
  rw [Nat.cast_ofNat] at hw
  have he : (a.toNat:ℝ) = (a:ℝ) := by exact_mod_cast Int.toNat_of_nonneg h1
  rw [he] at hw
  exact hw.le

theorem model_cap {n : ℕ} (h : Size n) {t : ℝ} (ht : Loose n t) :
    ‖wave n model t‖ ≤ 1000*(n:ℝ)/L n^2 := by
  have hn := h.posR
  have hl := h.lpos
  have hper (k : ℕ) : model (30+k) = model k := by
    simp only [model,Nat.add_comm 30,Nat.coprime_add_self_left]
  have hh := periodic 3 (n-3) 30 (by have := h.big; omega) model model_abs hper t
  norm_num only [Nat.cast_ofNat] at hh
  unfold wave
  simp_rw [phase_eq]
  have hle := (mul_le_mul_of_nonneg_left (model_sep h ht) (norm_nonneg _)).trans hh
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hle
  rw [le_div_iff₀ (by positivity)]
  linarith only [hle,hn]

end MovingArc
end

noncomputable section
namespace MovingArc
open Real Finset Filter AtgWheel RestoreArc MeasureTheory
open Conjectures.Goldbach

variable {n q a : ℕ} {t β : ℝ}

theorem k_scaled (h : Size n) (ht : Loose n t) (hq : 1 ≤ q) (ha : a ≤ q)
    (hb : β = t-(a:ℝ)/q) (hβ : (n:ℝ)*|β| ≤ L n^40) :
    ‖abelK n β‖ * L n^2 ≤ 32 * n * q := by
  have hn := h.posR
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by linarith
  by_cases hs : 4*(q:ℝ) ≤ L n^2
  · have hu := ht.2 q a hq hs ha
    rw [show (q:ℝ)*t-a = q*β by rw [hb]; field_simp,abs_mul,abs_of_pos hq0,
      div_lt_iff₀ (by positivity)] at hu
    have hbs : |β| < 1/2 := by
      apply lt_of_mul_lt_mul_left _ hn.le
      linarith only [hβ,h.large,hn]
    have hd := k_decay h.pos hbs
    have hu' := mul_le_mul_of_nonneg_left hu.le (norm_nonneg (abelK n β))
    have hv := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (n:ℝ)*q)
    linarith only [hu',hv]
  · refine (mul_le_mul_of_nonneg_right (k_size n β) (sq_nonneg _)).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left (not_le.mp hs).le hn.le,mul_pos hn hq0]

theorem phi_ratio (h : Size n) (hq : 1 ≤ q) (hql : (q:ℝ) ≤ L n^40) :
    (q:ℝ)/q.totient ≤ 100*R n := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hh := Real.log_le_log hq0 hql
  rw [Real.log_pow,Nat.cast_ofNat] at hh
  change Real.log q ≤ 40*R n at hh
  have hl : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hr := h.rpos
  have he := div_le_div₀ (by positivity : 0 ≤ 40*R n) hh (by norm_num) hl
  refine (DeepThreeQuartersFromFareyError_aux.totient_ratio_le q hq).trans ?_
  linarith only [he,h.loglog]

theorem k_part (h : Size n) (ht : Loose n t) (hq : 1 ≤ q) (ha : a ≤ q)
    (hql : (q:ℝ) ≤ L n^40) (hb : β = t-(a:ℝ)/q) (hβ : (n:ℝ)*|β| ≤ L n^40) :
    ‖(ArithmeticFunction.moebius q:ℂ) / (q.totient:ℂ) * abelK n β‖ ≤
    3200*n*R n/L n^2 := by
  have hl := h.lpos
  have hn := h.posR
  have hφ := FifthAP.phi_pos hq
  rw [norm_mul,norm_div,Complex.norm_intCast,Complex.norm_natCast]
  have hr := (div_le_iff₀ hφ).mp (phi_ratio h hq hql)
  calc
    _ ≤ (1:ℝ)/q.totient * ‖abelK n β‖ := by
      gcongr
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ hφ (by positivity)]
      exact (k_scaled h ht hq ha hb hβ).trans
        ((mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 32*(n:ℝ))).trans_eq (by ring))

theorem approx_budget (h : Size n) (hq : 1 ≤ q) (hql : (q:ℝ) ≤ L n^40)
    (hβ : (n:ℝ)*|β| ≤ L n^40) :
    Real.log q + (q.totient:ℝ) * ((n:ℝ) / L n^100) * (1 + 2*π*n*|β|) ≤ 2*n/L n^2 := by
  have hl := h.lpos
  have hn := h.posR
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hφ := (Nat.cast_le.mpr (Nat.totient_le q)).trans hql
  have hlog : Real.log q ≤ L n := Real.log_le_log hq0 (hql.trans (h.lt_n le_rfl))
  have hshift : 1 + 2*π*n*|β| ≤ 9 * L n^40 := by
    have hv := mul_le_mul Real.pi_lt_four.le hβ (mul_nonneg hn.le (abs_nonneg _)) (by norm_num)
    linarith only [hv,show 1 ≤ L n^40 from one_le_pow₀ (by linarith only [h.more])]
  have h1 : L n ≤ (n:ℝ)/L n^2 := by linarith only [hl,h.absorb]
  refine (add_le_add hlog (mul_le_mul
    (mul_le_mul_of_nonneg_right hφ (by positivity : 0 ≤ (n:ℝ)/L n^100))
      hshift (by positivity) (by positivity))).trans ?_
  have h9 : 9 ≤ L n^18 := by
    have := le_self_pow₀ (show 1 ≤ L n by linarith only [h.more]) (show 18 ≠ 0 by decide)
    linarith only [this,h.more]
  have h2 : L n^40 * ((n:ℝ)/L n^100) * (9*L n^40) ≤ (n:ℝ)/L n^2 := by
    field_simp
    exact h9
  exact (add_le_add h1 h2).trans_eq (by ring)

theorem prime_near (h : Size n) (hap : WideAp n) (ht : Loose n t)
    (hq : 1 ≤ q) (ha : a ≤ q) (hc : a.Coprime q) (hql : (q:ℝ) ≤ L n^40)
    (hβ : (n:ℝ)*|t - (a:ℝ)/q| ≤ L n^40) :
    ‖primeSum n t‖ ≤ 4000*n*R n/L n^2 := by
  let β := t - (a:ℝ)/q
  let z := (ArithmeticFunction.moebius q:ℂ) / (q.totient:ℂ) * abelK n β
  have hh := MajorArcAbelApproximation n q a β ((n:ℝ)/L n^100)
    hq hc (by positivity) (hap q hq hql)
  change ‖primeSum n ((a:ℝ)/q + β) - z‖ ≤
    Real.log q + (q.totient:ℝ) * ((n:ℝ) / L n^100) * (1 + 2*π*n*|β|) at hh
  rw [show (a:ℝ)/q + β = t by unfold β; ring] at hh
  have hk : ‖z‖ ≤ 3200*n*R n/L n^2 := k_part h ht hq ha hql rfl hβ
  refine (norm_le_norm_sub_add (primeSum n t) z).trans
    ((add_le_add (hh.trans (approx_budget h hq hql hβ)) hk).trans ?_)
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left h.loglog h.posR.le,h.posR]

end MovingArc
end

noncomputable section
namespace MovingArc
open Real Finset Filter AtgWheel RestoreArc MeasureTheory
open Conjectures.Goldbach

def H (n : ℕ) := (Nat.log 2 (n+2))^20
def near (n : ℕ) := {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ H n ∧ a ≤ q ∧ a.Coprime q ∧
  |t-(a:ℝ)/q| ≤ (H n:ℝ)/(q*n)}

theorem vaughan : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc (0:ℝ) 1, t ∉ near n →
    ‖primeSum n t‖ ≤ (n:ℝ)/L n^2 := by
  obtain ⟨N,hN⟩ := VinogradovPolylogMinorSaving 2 (by norm_num)
  have hk : 2 * ⌈(2:ℝ)⌉₊ + 16 = 20 := by norm_num
  rw [hk] at hN
  filter_upwards [eventually_ge_atTop N] with n hn t ht hu
  have hf := (hN n hn t ht hu).2
  rw [Real.rpow_neg (Real.log_natCast_nonneg n),Real.rpow_two,← div_eq_mul_inv] at hf
  exact hf

theorem prime_bound {n : ℕ} (h : Size n) (hap : WideAp n)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 1, t ∉ near n → ‖primeSum n t‖ ≤ (n:ℝ)/L n^2)
    {t : ℝ} (ht : Loose n t) : ‖primeSum n t‖ ≤ 4000*n*R n/L n^2 := by
  have hn := h.posR
  have hl := h.lpos
  by_cases hu : t ∈ near n
  · obtain ⟨q,a,hq,hqu,ha,hc,hb⟩ := hu
    have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
    have hq0 : (0:ℝ) < q := by linarith
    have hH : (H n:ℝ) ≤ L n^40 := by
      refine (GoldbachMajorArc.Polylog.cutoff_le_log 20 (n := n) (by linarith [h.big])).trans ?_
      rw [show 40 = 2*20 from rfl,pow_mul]
      apply pow_le_pow_left₀ (by positivity)
      change 4*L n ≤ L n^2
      nlinarith [h.more]
    refine prime_near h hap ht hq ha hc ((Nat.cast_le.mpr hqu).trans hH) ?_
    have hv' := (le_div_iff₀ (mul_pos hq0 hn)).mp hb
    have hh := mul_le_mul_of_nonneg_left hq1 (mul_nonneg hn.le (abs_nonneg (t-(a:ℝ)/q)))
    linarith only [hh,hv',hH]
  · apply (hv t ht.1 hu).trans
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left h.loglog hn.le,hn]

theorem wave_bound : ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, Loose n t →
    ‖wave n err t‖ ≤ 6000*n*R n/L n^2 := by
  filter_upwards [eventually_size,eventually_wide,vaughan] with n h hap hv t ht
  have hw : wave n err t = wave n pr t - wave n model t := by
    unfold wave err
    simp only [Complex.ofReal_sub,sub_mul,sum_sub_distrib]
  have he := remove_ends h.toReady t
  rw [norm_sub_rev] at he
  have herr := he.trans (show 6 * L n ≤ (n:ℝ)/L n^2 by linarith [h.absorb,h.lpos])
  rw [hw]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_le_norm_sub_add _ (primeSum n t)).trans
      (add_le_add herr (prime_bound h hap hv ht))) (model_cap h ht)).trans ?_)
  rw [← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left h.loglog h.posR.le,h.posR]

def cap (n : ℕ) := 24000*n*R n/L n^2

structure Good (n : ℕ) : Prop extends Size n where
  sizes : ∀ m, n ≤ m → Size m
  caps : ∀ m, n ≤ m → m ≤ 2*n → ∀ t : ℝ, Loose m t → ‖wave m err t‖ ≤ cap n

theorem log_range {n m : ℕ} (h : Size n) (ha : n ≤ m) (hb : m ≤ 2*n) :
    L n ≤ L m ∧ L m ≤ L n + 1 := by
  have hn := h.posR
  have hm : (0:ℝ) < m := lt_of_lt_of_le hn (by exact_mod_cast ha)
  refine ⟨Real.log_le_log hn (by exact_mod_cast ha), (Real.log_le_log hm
    (show (m:ℝ) ≤ 2*n by exact_mod_cast hb)).trans ?_⟩
  rw [Real.log_mul (by norm_num) hn.ne',L]
  linarith [Real.log_two_lt_d9]

theorem eventually_good : ∀ᶠ n : ℕ in atTop, Good n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_size.and wave_bound)
  filter_upwards [eventually_ge_atTop N] with n hn
  have h := (hN n hn).1
  refine ⟨h,fun m hm => (hN m (hn.trans hm)).1,?_⟩
  intro m ha hb t ht
  refine ((hN m (hn.trans ha)).2 t ht).trans ?_
  obtain ⟨h1,h2⟩ := log_range h ha hb
  have hr : R m ≤ 2 * R n := by
    have hh := Real.log_le_log (h.lpos.trans_le h1)
      (show L m ≤ L n^2 by nlinarith [h.more])
    rw [Real.log_pow,Nat.cast_ofNat] at hh
    exact hh
  have hm := (hN m (hn.trans ha)).1
  have hml := hm.lpos
  have hmr := hm.rpos
  have hl := h.lpos
  have hp := h.rpos
  have hmb : (m:ℝ) ≤ 2*n := by exact_mod_cast hb
  calc
    _ ≤ 6000*(2*(n:ℝ))*(2*R n)/L n^2 := by gcongr
    _ = cap n := by unfold cap; ring

theorem cap_pos {n : ℕ} (h : Size n) : 0 < cap n := by
  have hn := h.posR
  have hl := h.lpos
  have hr := h.rpos
  unfold cap
  positivity

end MovingArc
end

noncomputable section
namespace MovingArc
open Real Finset Filter AtgWheel RestoreArc MeasureTheory TypeTwoDiagonal

instance unitFinite : IsFiniteMeasure unitMeasure := by
  unfold unitMeasure
  infer_instance

def arclet (q a : ℕ) (v : ℝ) := {t : ℝ | |q*t-(a:ℝ)| ≤ v}
def arcs (d : ℕ) (v : ℝ) := ⋃ q ∈ Icc 1 d, ⋃ a ∈ range (q+1), arclet q a v
def region (d : ℕ) (v : ℝ) := Set.Ioc (0:ℝ) (1/4) \ arcs d v
def openSet (n m : ℕ) := region (Q n) (L n^2/m)
def actual (m : ℕ) := region (Q m) (rad m)

theorem mem_arcs {d : ℕ} {v t : ℝ} :
    t ∈ arcs d v ↔ ∃ q ∈ Icc 1 d, ∃ a ∈ range (q+1), |q*t-(a:ℝ)| ≤ v := by
  simp only [arcs,Set.mem_iUnion,arclet,Set.mem_ofPred_eq,exists_prop]

theorem arcs_eq (n : ℕ) : arcs (Q n) (rad n) = major n :=
  Set.ext fun _ => mem_arcs

theorem arclet_meas (q a : ℕ) (v : ℝ) : MeasurableSet (arclet q a v) :=
  measurableSet_le (f := fun t : ℝ => |q*t-(a:ℝ)|) (by fun_prop) measurable_const

theorem region_meas (d : ℕ) (v : ℝ) : MeasurableSet (region d v) :=
  measurableSet_Ioc.diff (Finset.measurableSet_biUnion _
    (fun q _ => Finset.measurableSet_biUnion _ (fun a _ => arclet_meas q a v)))

theorem region_mono {d e : ℕ} {u v : ℝ} (hd : d ≤ e) (hu : u ≤ v) :
    region e v ⊆ region d u := by
  rintro t ⟨ht,hb⟩
  refine ⟨ht,fun h => hb ?_⟩
  obtain ⟨q,hq,a,ha,hq'⟩ := mem_arcs.mp h
  obtain ⟨h1,h2⟩ := mem_Icc.mp hq
  exact mem_arcs.mpr ⟨q,mem_Icc.mpr ⟨h1,h2.trans hd⟩,a,ha,hq'.trans hu⟩

theorem arclet_eq {q : ℕ} (hq : 1 ≤ q) (a : ℕ) (v : ℝ) :
    arclet q a v = Set.Icc (((a:ℝ)-v)/q) (((a:ℝ)+v)/q) := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  ext t
  simp only [arclet,Set.mem_ofPred_eq,abs_le,Set.mem_Icc,div_le_iff₀ hp,le_div_iff₀ hp]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

theorem arclet_vol {q : ℕ} (hq : 1 ≤ q) (a : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    volume.real (arclet q a v) = 2*v/q := by
  rw [arclet_eq hq,Real.volume_real_Icc,show ((a:ℝ)+v)/q-((a:ℝ)-v)/q = 2*v/q by ring,
    max_eq_left (by positivity)]

theorem arclet_measure {q : ℕ} (hq : 1 ≤ q) (a : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    unitMeasure.real (arclet q a v) ≤ 2*v/q := by
  rw [unitMeasure,measureReal_restrict_apply (arclet_meas _ _ _),← arclet_vol hq a hv]
  refine measureReal_mono Set.inter_subset_left ?_
  rw [arclet_eq hq]
  exact measure_Icc_lt_top.ne

theorem shell_measure {q : ℕ} (hq : 1 ≤ q) (a : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    unitMeasure.real (arclet q a v \ arclet q a u) ≤ 2*(v-u)/q := by
  have hsub : arclet q a u ⊆ arclet q a v := fun _ h => le_trans h huv
  have hfin : volume (arclet q a v) ≠ ⊤ := by rw [arclet_eq hq]; exact measure_Icc_lt_top.ne
  rw [unitMeasure,measureReal_restrict_apply ((arclet_meas _ _ _).diff (arclet_meas _ _ _))]
  refine (measureReal_mono Set.inter_subset_left
    ((measure_mono Set.sdiff_subset).trans_lt (lt_top_iff_ne_top.mpr hfin)).ne).trans ?_
  rw [measureReal_sdiff hsub (arclet_meas _ _ _) hfin,arclet_vol hq _ (hu.trans huv),arclet_vol hq _ hu]
  exact le_of_eq (by ring)

theorem cover {s : Finset ℕ} (hs : ∀ q ∈ s, 1 ≤ q) (A : ℕ → ℕ → Set ℝ)
    {v : ℝ} (hv : 0 ≤ v) (ha : ∀ q ∈ s, ∀ a, unitMeasure.real (A q a) ≤ 2*v/q) :
    unitMeasure.real (⋃ q ∈ s, ⋃ a ∈ range (q+1), A q a) ≤ 4 * s.card * v := by
  refine (measureReal_biUnion_finset_le _ _).trans
    ((sum_le_sum (g := fun _ => 4*v) (fun q hq => ?_)).trans ?_)
  · refine (measureReal_biUnion_finset_le _ _).trans
      ((sum_le_sum (fun a _ => ha q hq a)).trans ?_)
    have h1 : (1:ℝ) ≤ q := by exact_mod_cast hs q hq
    have hp : (0:ℝ) < q := by linarith
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
      ← mul_div_assoc,div_le_iff₀ hp]
    nlinarith
  · rw [sum_const,nsmul_eq_mul]
    exact le_of_eq (by ring)

theorem lost_area {d e : ℕ} {u v : ℝ} (hd : d ≤ e) (hu : 0 ≤ u) (huv : u ≤ v) :
    unitMeasure.real (region d u \ region e v) ≤ 4*d*(v-u) + 4*((e:ℝ)-d)*v := by
  let A := ⋃ q ∈ Icc 1 d, ⋃ a ∈ range (q+1), arclet q a v \ arclet q a u
  let B := ⋃ q ∈ Ioc d e, ⋃ a ∈ range (q+1), arclet q a v
  have hs : region d u \ region e v ⊆ A ∪ B := by
    rintro t ⟨⟨ht,ha⟩,hb⟩
    have he : t ∈ arcs e v := by by_contra h; exact hb ⟨ht,h⟩
    obtain ⟨q,hq,a,hqa,hav⟩ := mem_arcs.mp he
    obtain ⟨hq1,hqe⟩ := mem_Icc.mp hq
    simp only [A,B,Set.mem_union,Set.mem_iUnion,exists_prop]
    by_cases hqd : q ≤ d
    · have hq' := mem_Icc.mpr ⟨hq1,hqd⟩
      exact Or.inl ⟨q,hq',a,hqa,hav,fun hu' => ha (mem_arcs.mpr ⟨q,hq',a,hqa,hu'⟩)⟩
    · exact Or.inr ⟨q,mem_Ioc.mpr ⟨not_le.mp hqd,hqe⟩,a,hqa,hav⟩
  have h1 : ∀ q ∈ Icc 1 d, 1 ≤ q := fun _ h => (mem_Icc.mp h).1
  have h2 : ∀ q ∈ Ioc d e, 1 ≤ q := fun q h => by have := (mem_Ioc.mp h).1; omega
  refine (measureReal_mono hs).trans ((measureReal_union_le A B).trans ?_)
  refine (add_le_add
    (cover h1 (fun q a => arclet q a v \ arclet q a u) (sub_nonneg.mpr huv)
      (fun q hq a => shell_measure (h1 q hq) a hu huv))
    (cover h2 (fun q a => arclet q a v) (hu.trans huv)
      (fun q hq a => arclet_measure (h2 q hq) a (hu.trans huv)))).trans ?_
  rw [Nat.card_Icc,Nat.add_sub_cancel,Nat.card_Ioc,Nat.cast_sub hd]

end MovingArc
end

noncomputable section
namespace MovingArc
open Real Finset Filter AtgWheel RestoreArc MeasureTheory
open TypeTwoDiagonal (unitMeasure)

variable {n m l r : ℕ} {t : ℝ}

theorem uniform_loose (h : Size n) (ha : n ≤ m) (hb : m ≤ 2*n)
    (ht : t ∈ openSet n m) : Loose m t := by
  have hl := h.lpos
  have hm : (0:ℝ) < m := h.posR.trans_le (by exact_mod_cast ha)
  have hL := log_range h ha hb
  have hs : L m^2 ≤ 4*L n^2 := by
    nlinarith only [hL.1,hL.2,h.more]
  refine ⟨⟨ht.1.1.le,by linarith [ht.1.2]⟩,?_⟩
  intro q a hq hq' ha'
  have hqq : q ≤ Q n := Nat.le_floor (by linarith)
  have hx : L n^2/m < |q*t-(a:ℝ)| := by
    by_contra! hu
    exact ht.2 (mem_arcs.mpr ⟨q,mem_Icc.mpr ⟨hq,hqq⟩,a,mem_range.mpr (by omega),hu⟩)
  refine lt_of_le_of_lt ?_ hx
  rw [div_le_div_iff₀ (by positivity) hm]
  linarith only [mul_le_mul_of_nonneg_right hs hm.le]

theorem same_sub (h : Size n) (ha : n ≤ l) (hb : l ≤ r) :
    openSet n l ⊆ openSet n r :=
  region_mono le_rfl (div_le_div_of_nonneg_left (sq_nonneg _)
    (h.posR.trans_le (by exact_mod_cast ha)) (by exact_mod_cast hb))

theorem same_rad (h : Size n) (ha : n ≤ l) (hb : l ≤ r) :
    L n^2/l - L n^2/r ≤ L n^2*((r:ℝ)-l)/((n:ℝ)^2) := by
  have hn := h.posR
  have hnl : (n:ℝ) ≤ l := by exact_mod_cast ha
  have hlr : (l:ℝ) ≤ r := by exact_mod_cast hb
  have hll := hn.trans_le hnl
  have hrr := hll.trans_le hlr
  have hx := sub_nonneg.mpr hlr
  calc
    _ = L n^2*((r:ℝ)-l)/((l:ℝ)*r) := by field_simp
    _ ≤ _ := by rw [sq (n:ℝ)]; gcongr; exact ha.trans hb

theorem same_area (h : Size n) (ha : n ≤ l) (hb : l ≤ r) :
    unitMeasure.real (openSet n r \ openSet n l) ≤ 4*L n^4*((r:ℝ)-l)/(n:ℝ)^2 := by
  have hrad : L n^2/r ≤ L n^2/l := div_le_div_of_nonneg_left (sq_nonneg _)
    (h.posR.trans_le (by exact_mod_cast ha)) (by exact_mod_cast hb)
  refine (lost_area (d := Q n) le_rfl (by positivity) hrad).trans ?_
  rw [sub_self,mul_zero,zero_mul,add_zero]
  have hh := (mul_le_mul (mul_le_mul_of_nonneg_left (qle n) (by norm_num : (0:ℝ) ≤ 4))
    (same_rad h ha hb) (sub_nonneg.mpr hrad) (by positivity))
  exact hh.trans_eq (by ring)

theorem new_bounds (h : Size n) (ha : n ≤ m) (hb : m ≤ 2*n) :
    Q n ≤ Q m ∧ (Q m:ℝ)-Q n ≤ 4*L n ∧ rad m ≤ 4*L n^2/n ∧ L m^2-L n^2 ≤ 3*L n := by
  obtain ⟨hl,hu⟩ := log_range h ha hb
  have hp := h.lpos
  have hd := pow_le_pow_left₀ hp.le hl 2
  have hs := pow_le_pow_left₀ (hp.le.trans hl) hu 2
  have hr : L m^2 - L n^2 ≤ 3*L n := by linarith [h.more]
  refine ⟨Nat.floor_mono hd,?_,?_,hr⟩
  · have hx : L n^2 < (Q n:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hx,qle m,hr,h.more]
  · exact div_le_div₀ (by positivity) (by nlinarith only [hr,h.more]) h.posR
      (Nat.cast_le.mpr ha)

theorem actual_rad (h : Size n) (ha : n ≤ m) (hb : m ≤ 2*n) (hc : m ≤ r) :
    L n^2/r ≤ rad m := by
  have hs := pow_le_pow_left₀ h.lpos.le (log_range h ha hb).1 2
  exact div_le_div₀ (sq_nonneg _) hs (h.posR.trans_le (by exact_mod_cast ha))
    (Nat.cast_le.mpr hc)

theorem actual_sub (h : Size n) (ha : n ≤ m) (hb : m ≤ 2*n) (hc : m ≤ r) :
    actual m ⊆ openSet n r :=
  region_mono (new_bounds h ha hb).1 (actual_rad h ha hb hc)

theorem actual_close (h : Size n) (ha : n ≤ m) (hb : m ≤ 2*n) (hc : m ≤ r)
    (hd : (r:ℝ)-m ≤ n/L n^8) : rad m - L n^2/r ≤ 4*L n/n := by
  have hn := h.posR
  have hl := h.lpos
  have h1 := (new_bounds h ha hb).2.2.2
  have ht : (L m^2-L n^2)/m ≤ 3*L n/n :=
    div_le_div₀ (by positivity) h1 hn (Nat.cast_le.mpr ha)
  have hs : L n^2/m - L n^2/r ≤ L n/n := by
    refine (same_rad h ha hc).trans ?_
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd (sq_nonneg _)) (sq_nonneg _)).trans ?_
    field_simp
    exact one_le_pow₀ (by linarith [h.more])
  rw [rad,show L m^2/m - L n^2/r = (L m^2-L n^2)/m + (L n^2/m - L n^2/r) by ring]
  exact (add_le_add ht hs).trans_eq (by ring)

theorem actual_area (h : Size n) (ha : n ≤ m) (hb : m ≤ 2*n) (hc : m ≤ r)
    (hd : (r:ℝ)-m ≤ n/L n^8) :
    unitMeasure.real (openSet n r \ actual m) ≤ 80 * L n^3/n := by
  obtain ⟨hq,he,hu,_⟩ := new_bounds h ha hb
  have hl := h.lpos
  have hv := actual_rad h ha hb hc
  refine (lost_area hq (by positivity) hv).trans ?_
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (qle n) (by norm_num : (0:ℝ) ≤ 4))
    (actual_close h ha hb hc hd) (sub_nonneg.mpr hv) (by positivity)
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4))
    hu (rad_nonneg m) (by positivity)
  exact (add_le_add h1 h2).trans_eq (by ring)

end MovingArc
end

noncomputable section
namespace MovingArc
open Real Finset Filter AtgWheel RestoreArc MeasureTheory
open TypeTwoDiagonal (unitMeasure mass continuous_unit_integrable coefficient phase)

def Z (r : ℕ) := wave r err
def P (r : ℕ) (t : ℝ) := Z r t ^ 2
def val (n r i : ℕ) := coefficient (openSet n r) (P r) i
def trueVal (m : ℕ) := coefficient (actual m) (P m) m

theorem contZ (r : ℕ) : Continuous (Z r) := by unfold Z wave; fun_prop
theorem contP (r : ℕ) : Continuous (P r) := (contZ r).pow 2
theorem contPhase (i : ℕ) : Continuous (phase i) := by unfold phase; fun_prop
theorem phase_norm (i : ℕ) (t : ℝ) : ‖phase i t‖ = 1 := phase_unit _

variable {n l r : ℕ}

theorem W_mono (h : l ≤ r) : W l ⊆ W r := Icc_subset_Icc le_rfl (Nat.sub_le_sub_right h _)

theorem wave_diff (h : l ≤ r) (t : ℝ) :
    Z r t-Z l t = ∑ x ∈ W r \ W l, (err x:ℂ)*abelE (x*t) := by
  unfold Z wave
  simp_rw [phase_eq]
  rw [sum_sdiff_eq_sub (W_mono h)]
  rfl

theorem energy_diff (h : l ≤ r) :
    (∫ t, ‖Z r t-Z l t‖^2 ∂unitMeasure) = ∑ x ∈ W r \ W l, (err x)^2 := by
  simp_rw [wave_diff h]
  rw [unitMeasure,← intervalIntegral.integral_of_le zero_le_one]
  have hp := Conjectures.Goldbach.AnalyticLargeSieve_aux.parseval
    (W r \ W l) (fun x => (err x:ℂ)) 0
  simp only [zero_add,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hp
  exact hp

theorem step_log (h : Good n) (ha : n ≤ r) (hb : r ≤ 2*n) :
    L r ≤ 2*L n := by linarith [(log_range h.toSize ha hb).2,h.more]

theorem diff_int (h : Good n) (ha : n ≤ l) (hb : l ≤ r) (hc : r ≤ 2*n) :
    (∫ t, ‖Z r t-Z l t‖^2 ∂unitMeasure) ≤ 16*L n^2*((r:ℝ)-l) := by
  rw [energy_diff hb]
  have hr := h.sizes r (ha.trans hb)
  have hlog := step_log h (ha.trans hb) hc
  have hc' : ((W r \ W l).card:ℝ) = (r:ℝ)-l := by
    rw [← Nat.cast_sub hb,card_sdiff_of_subset (W_mono hb),W,W,Nat.card_Icc,Nat.card_Icc]
    congr 1
    have := h.big
    omega
  refine (sum_le_sum (g := fun _ => 16*L n^2) (fun i hi => ?_)).trans ?_
  · have he := err_le hr.toReady (mem_sdiff.mp hi).1
    have he' : |err i| ≤ 4 * L n := by linarith
    have := pow_le_pow_left₀ (abs_nonneg _) he' 2
    rw [sq_abs] at this
    linarith
  · rw [sum_const,nsmul_eq_mul,hc',mul_comm]

theorem Z_int (h : Good n) (ha : n ≤ r) (hb : r ≤ 2*n) :
    (∫ t, ‖Z r t‖^2 ∂unitMeasure) ≤ 48*n*L n := by
  have hr := h.sizes r ha
  have hlog := step_log h ha hb
  have hl := h.lpos
  have hl' := hr.lpos
  rw [unitMeasure,← intervalIntegral.integral_of_le zero_le_one,Z,wave_int]
  refine (err_sq hr.toReady).trans ?_
  have hh : (r:ℝ) ≤ 2*n := by exact_mod_cast hb
  calc
    _ ≤ 12*(2*(n:ℝ))*(2*L n) := by gcongr
    _ = _ := by ring

theorem cap_at (h : Good n) (ha : n ≤ r) (hb : r ≤ 2*n) {t : ℝ} (ht : t ∈ openSet n r) :
    ‖Z r t‖ ≤ cap n := h.caps r ha hb _ (uniform_loose h.toSize ha hb ht)

theorem sq_diff (x y : ℂ) :
    ‖x^2-y^2‖ ≤ (‖x‖+‖y‖)*‖x-y‖ := by
  rw [sq_sub_sq,norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)

theorem P_diff (h : Good n) (ha : n ≤ l) (hb : l ≤ r) (hc : r ≤ 2*n)
    {t : ℝ} (ht : t ∈ openSet n l) :
    ‖P r t-P l t‖ ≤ 2*cap n * ‖Z r t-Z l t‖ := by
  have h1 := cap_at h (ha.trans hb) hc (same_sub h.toSize ha hb ht)
  have h2 := cap_at h ha (hb.trans hc) ht
  exact (sq_diff _ _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

end MovingArc
end

noncomputable section
namespace MovingArc
open Real Finset Filter AtgWheel RestoreArc MeasureTheory
open TypeTwoDiagonal (unitMeasure mass continuous_unit_integrable coefficient phase fixed_bessel)

variable {U V : Set ℝ} {f g : ℝ → ℂ} {B : ℝ → ℝ} {n l r : ℕ}

theorem coef_int (hU : MeasurableSet U) (hf : Continuous f) (i : ℕ) :
    Integrable (U.indicator (fun t => f t * phase i t)) unitMeasure :=
  (continuous_unit_integrable (hf.mul (contPhase i))).indicator hU

theorem coef_split (hU : MeasurableSet U) (hV : MeasurableSet V)
    (huv : U ⊆ V) (hf : Continuous f) (hg : Continuous g) (i : ℕ) :
    coefficient V f i - coefficient U g i =
      coefficient (V \ U) f i + coefficient U (fun t => f t-g t) i := by
  unfold coefficient
  simp_rw [Set.indicator_sdiff huv,sub_mul,Set.indicator_sub]
  simp only [Pi.sub_apply]
  rw [integral_sub (coef_int hV hf _) (coef_int hU hf _),
    integral_sub (coef_int hU hf _) (coef_int hU hg _)]
  abel

theorem coef_le (hB : Integrable B unitMeasure) (hn : ∀ t, 0 ≤ B t)
    (hb : ∀ t ∈ U, ‖f t‖ ≤ B t) (i : ℕ) :
    ‖coefficient U f i‖ ≤ ∫ t, B t ∂unitMeasure := by
  apply norm_integral_le_of_norm_le hB
  apply Eventually.of_forall
  intro t
  by_cases ht : t ∈ U
  · rw [Set.indicator_of_mem ht,norm_mul,phase_norm,mul_one]
    exact hb t ht
  · rw [Set.indicator_of_notMem ht,norm_zero]
    exact hn t

theorem coef_const (hU : MeasurableSet U) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ t ∈ U, ‖f t‖ ≤ K) (i : ℕ) :
    ‖coefficient U f i‖ ≤ unitMeasure.real U * K := by
  refine (coef_le ((integrable_const K).indicator hU)
    (Set.indicator_nonneg (fun _ _ => hK)) (fun t ht => ?_) i).trans_eq ?_
  · rw [Set.indicator_of_mem ht]
    exact hb t ht
  · rw [integral_indicator_const _ hU,smul_eq_mul]

theorem mass_le (hB : Integrable B unitMeasure) (hn : ∀ t, 0 ≤ B t)
    (hb : ∀ t ∈ U, ‖f t‖^2 ≤ B t) :
    mass U f ≤ ∫ t, B t ∂unitMeasure := by
  refine integral_mono_of_nonneg ?_ hB ?_
  · exact Eventually.of_forall (Set.indicator_nonneg (fun _ _ => sq_nonneg _))
  · apply Eventually.of_forall
    intro t
    by_cases ht : t ∈ U
    · rw [Set.indicator_of_mem ht]
      exact hb t ht
    · rw [Set.indicator_of_notMem ht]
      exact hn t

theorem mass_const (hU : MeasurableSet U) {K : ℝ} (hb : ∀ t ∈ U, ‖f t‖ ≤ K) :
    mass U f ≤ unitMeasure.real U * K^2 := by
  refine (mass_le ((integrable_const (K^2)).indicator hU)
    (Set.indicator_nonneg (fun _ _ => sq_nonneg _)) (fun t ht => ?_)).trans_eq ?_
  · rw [Set.indicator_of_mem ht]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb t ht) 2
  · rw [integral_indicator_const _ hU,smul_eq_mul]

theorem sum_bound (x y : ℂ) : ‖x+y‖^2 ≤ 2*‖x‖^2 + 2*‖y‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith only [sq_nonneg (‖x‖-‖y‖)]

theorem split_bessel (hU : MeasurableSet U) (hV : MeasurableSet V)
    (huv : U ⊆ V) (hf : Continuous f) (hg : Continuous g) (s : Finset ℕ) :
    (∑ i ∈ s, ‖coefficient V f i - coefficient U g i‖^2) ≤
      2*mass (V \ U) f + 2*mass U (fun t => f t - g t) := by
  simp_rw [coef_split hU hV huv hf hg]
  refine (sum_le_sum (fun i _ => sum_bound _ _)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (fixed_bessel _ (hV.diff hU) _ hf s) (by norm_num))
    (mul_le_mul_of_nonneg_left (fixed_bessel _ hU _ (hf.sub hg) s) (by norm_num))

theorem P_le (h : Good n) (ha : n ≤ r) (hb : r ≤ 2*n)
    {t : ℝ} (ht : t ∈ openSet n r) : ‖P r t‖ ≤ cap n^2 := by
  rw [P,norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (cap_at h ha hb ht) _

theorem P_mass (h : Good n) (ha : n ≤ r) (hb : r ≤ 2*n) :
    mass (openSet n r) (P r) ≤ cap n^2 * (48*n*L n) := by
  have hi := continuous_unit_integrable ((contZ r).norm.pow 2)
  refine (mass_le (hi.const_mul (cap n^2)) (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun t ht => ?_)).trans ?_
  · rw [P,norm_pow,sq (‖Z r t‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (cap_at h ha hb ht) 2)
      (sq_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (Z_int h ha hb) (sq_nonneg _)

theorem P_mass_diff (h : Good n) (ha : n ≤ l) (hb : l ≤ r) (hc : r ≤ 2*n) :
    mass (openSet n l) (fun t => P r t-P l t) ≤
      (2*cap n)^2 * (16*L n^2*((r:ℝ)-l)) := by
  have hi := continuous_unit_integrable (((contZ r).sub (contZ l)).norm.pow 2)
  refine (mass_le (hi.const_mul ((2*cap n)^2)) (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun t ht => ?_)).trans ?_
  · exact (pow_le_pow_left₀ (norm_nonneg _) (P_diff h ha hb hc ht) 2).trans_eq (mul_pow _ _ _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (diff_int h ha hb hc) (sq_nonneg _)

end MovingArc
end

noncomputable section
namespace MovingArc
open Real Finset Filter AtgWheel RestoreArc MeasureTheory
open TypeTwoDiagonal (unitMeasure mass coefficient fixed_bessel blockSum dyadic_prefix_bound)

def rate (n : ℕ) := 10000000000*cap n^2*L n^2

variable {n l r : ℕ}

theorem rate_nn (n : ℕ) : 0 ≤ rate n := by unfold rate; positivity

theorem loglog_sq (h : Good n) : R n^2 ≤ L n^2 :=
  pow_le_pow_left₀ h.rpos.le (by linarith [h.small,h.rpos]) 2

theorem val_base (h : Good n) (s : Finset ℕ) :
    (∑ i ∈ s, ‖val n n i‖^2) ≤ rate n*n := by
  refine (fixed_bessel _ (region_meas _ _) _ (contP n) s).trans ?_
  refine (P_mass h le_rfl (by omega)).trans ?_
  have ht : 48*L n ≤ 10000000000*L n^2 := by nlinarith [h.more]
  unfold rate
  linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ cap n^2*n)]

theorem step_mass (h : Good n) (ha : n ≤ l) (hb : l ≤ r) (hc : r ≤ 2*n) :
    mass (openSet n r \ openSet n l) (P r) ≤
      2400000000*cap n^2*L n^2*((r:ℝ)-l) := by
  have hn := h.posR
  have hl := h.lpos
  have hd : 0 ≤ (r:ℝ)-l := sub_nonneg.mpr (by exact_mod_cast hb)
  refine (mass_const ((region_meas _ _).diff (region_meas _ _))
    (fun t ht => P_le h (ha.trans hb) hc ht.1)).trans ?_
  refine (mul_le_mul_of_nonneg_right (same_area h.toSize ha hb) (sq_nonneg _)).trans ?_
  calc
    _ = 2304000000*cap n^2*R n^2*((r:ℝ)-l) := by
      unfold cap
      field_simp
      ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right (loglog_sq h) (by positivity : 0 ≤ cap n^2*((r:ℝ)-l))
      linarith only [hh,show 0 ≤ cap n^2*L n^2*((r:ℝ)-l) by positivity]

theorem val_diff (h : Good n) (ha : n ≤ l) (hb : l ≤ r) (hc : r ≤ 2*n)
    (s : Finset ℕ) :
    (∑ i ∈ s, ‖val n r i-val n l i‖^2) ≤ rate n*((r:ℝ)-l) := by
  refine (split_bessel (region_meas _ _) (region_meas _ _)
    (same_sub h.toSize ha hb) (contP r) (contP l) s).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (step_mass h ha hb hc) (by norm_num))
    (mul_le_mul_of_nonneg_left (P_mass_diff h ha hb hc) (by norm_num))).trans ?_
  have hd : 0 ≤ (r:ℝ)-l := sub_nonneg.mpr (by exact_mod_cast hb)
  unfold rate
  linarith only [show 0 ≤ cap n^2*L n^2*((r:ℝ)-l) by positivity]

theorem val_moving (h : Good n) (s : Finset ℕ) (x : ℕ → ℕ) (h0 : x 0 = n)
    (hx : Monotone x) (hx' : ∀ j, x j ≤ 2*n)
    (cut : ℕ → ℕ) (k : ℕ) (hcut : ∀ i ∈ s, cut i ≤ 2^k) :
    (∑ i ∈ s, ‖val n (x (cut i)) i‖^2) ≤
      4*((k:ℝ)+1)^2*rate n*n := by
  let F (i j : ℕ) := val n (x (j+1)) i - val n (x j) i
  let E (j : ℕ) := (x (j+1):ℝ) - x j
  have ha (j : ℕ) : n ≤ x j := h0 ▸ hx (Nat.zero_le j)
  have hn (j : ℕ) : 0 ≤ E j := sub_nonneg.mpr (Nat.cast_le.mpr (hx (Nat.le_succ j)))
  have tel (i l r : ℕ) (hlr : l ≤ r) : blockSum (F i) l r = val n (x r) i-val n (x l) i :=
    sum_Ico_sub (fun j => val n (x j) i) hlr
  have tot (l r : ℕ) (hlr : l ≤ r) : blockSum E l r = (x r:ℝ)-x l :=
    sum_Ico_sub (fun j => (x j:ℝ)) hlr
  have common (S : Finset ℕ) (_ : S ⊆ s) (l r : ℕ) (_ : r ≤ 2^k) :
      (∑ i ∈ S, ‖blockSum (F i) l r‖^2) ≤ rate n * blockSum E l r := by
    by_cases hlr : l ≤ r
    · simp_rw [fun i => tel i l r hlr,tot l r hlr]
      exact val_diff h (ha l) (hx hlr) (hx' r) S
    · simp [blockSum,Ico_eq_empty_of_le (not_le.mp hlr).le]
  have hh := dyadic_prefix_bound s F E hn (2^k) (rate n) (rate_nn n)
    common cut k 0 s Subset.rfl (by simp)
  simp only [zero_add,tot _ _ (Nat.zero_le _),h0] at hh
  have hh' : (∑ i ∈ s, ‖val n (x (cut i)) i-val n n i‖^2) ≤
      ((k:ℝ)+1)^2 * rate n * n := by
    refine le_trans (le_of_eq (sum_congr rfl (fun i hi => ?_))) (hh.trans ?_)
    · rw [min_eq_right (hcut i hi),tel _ _ _ (Nat.zero_le _),h0]
    · have hx2 : (x (2^k):ℝ) ≤ 2*n := by exact_mod_cast hx' (2^k)
      exact mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg (sq_nonneg _) (rate_nn n))
  have hs : (∑ i ∈ s, ‖val n n i‖^2) ≤ ((k:ℝ)+1)^2 * rate n * n := by
    refine (val_base h s).trans ?_
    have hu := one_le_pow₀ (show (1:ℝ) ≤ k+1 by simp) (n := 2)
    have hv := mul_le_mul_of_nonneg_right hu (mul_nonneg (rate_nn n) (Nat.cast_nonneg n))
    linarith only [hv]
  have hw (i : ℕ) : ‖val n (x (cut i)) i‖^2 ≤
      2*‖val n (x (cut i)) i-val n n i‖^2+2*‖val n n i‖^2 := by
    simpa only [sub_add_cancel] using sum_bound (val n (x (cut i)) i-val n n i) (val n n i)
  refine (sum_le_sum (fun i _ => hw i)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [hh',hs]

end MovingArc
end

noncomputable section
namespace MovingArc
open Real Finset Filter AtgWheel RestoreArc MeasureTheory
open TypeTwoDiagonal (unitMeasure mass coefficient continuous_unit_integrable)

variable {n m r : ℕ}

def cost (n m r : ℕ) (t : ℝ) :=
  2/L n^4*(‖Z r t‖^2 + ‖Z m t‖^2) + L n^4 * ‖Z r t-Z m t‖^2

theorem cost_cont (n m r : ℕ) : Continuous (cost n m r) :=
  (continuous_const.mul (((contZ r).norm.pow 2).add ((contZ m).norm.pow 2))).add
    (continuous_const.mul (((contZ r).sub (contZ m)).norm.pow 2))

theorem young {x y z b : ℝ} (hb : 0 < b) :
    (x+y)*z ≤ 2/b*(x^2+y^2)+b*z^2 := by
  apply le_of_mul_le_mul_left _ hb
  rw [mul_add b (_ * _),← mul_assoc b (2/b),mul_div_cancel₀ _ hb.ne']
  nlinarith only [sq_nonneg (x-b*z),sq_nonneg (y-b*z),sq_nonneg x,sq_nonneg y]

theorem cost_bound (h : Good n) (m r : ℕ) (t : ℝ) :
    ‖P r t-P m t‖ ≤ cost n m r t :=
  (sq_diff _ _).trans (young (pow_pos h.lpos _))

theorem cost_integral (h : Good n) (ha : n ≤ m) (hb : m ≤ r) (hc : r ≤ 2*n)
    (hd : (r:ℝ)-m ≤ n/L n^8) :
    (∫ t, cost n m r t ∂unitMeasure) ≤ 210*(n:ℝ)/L n^2 := by
  have hl := h.lpos
  have hn := h.posR
  have hi (i : ℕ) : Integrable (fun t => ‖Z i t‖^2) unitMeasure := continuous_unit_integrable ((contZ i).norm.pow 2)
  have hij : Integrable (fun t => ‖Z r t-Z m t‖^2) unitMeasure := continuous_unit_integrable (((contZ r).sub (contZ m)).norm.pow 2)
  have hu : Integrable (fun t => ‖Z r t‖^2+‖Z m t‖^2) unitMeasure := (hi r).add (hi m)
  unfold cost
  rw [integral_add (hu.const_mul _) (hij.const_mul _),
    integral_const_mul,integral_const_mul,integral_add (hi r) (hi m)]
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (Z_int h (ha.trans hb) hc)
      (Z_int h ha (hb.trans hc))) (by positivity))
    (mul_le_mul_of_nonneg_left ((diff_int h ha hb hc).trans
      (mul_le_mul_of_nonneg_left hd (by positivity))) (by positivity))).trans ?_
  field_simp
  linarith only [h.more]

theorem coef_change (h : Good n) (ha : n ≤ m) (hb : m ≤ r) (hc : r ≤ 2*n)
    (hd : (r:ℝ)-m ≤ n/L n^8) :
    ‖coefficient (actual m) (fun t => P r t-P m t) m‖ ≤ 210*(n:ℝ)/L n^2 :=
  (coef_le (continuous_unit_integrable (cost_cont n m r))
    (fun t => (norm_nonneg _).trans (cost_bound h m r t))
    (fun t _ => cost_bound h m r t) m).trans (cost_integral h ha hb hc hd)

def budget (n : ℕ) := 100000000000*(n:ℝ)*R n^2/L n

theorem coef_round (h : Good n) (ha : n ≤ m) (hb : m ≤ r) (hc : r ≤ 2*n)
    (hd : (r:ℝ)-m ≤ n/L n^8) : ‖trueVal m-val n r m‖ ≤ budget n := by
  have hl := h.lpos
  have hn := h.posR
  have hsub := actual_sub h.toSize ha (hb.trans hc) hb
  have hua : MeasurableSet (actual m) := region_meas _ _
  have hub : MeasurableSet (openSet n r) := region_meas _ _
  rw [norm_sub_rev,trueVal,val,coef_split hua hub hsub (contP r) (contP m)]
  have hs := coef_const (f := P r) (hub.diff hua) (sq_nonneg (cap n))
    (fun t ht => P_le h (ha.trans hb) hc ht.1) m
  have ht := hs.trans (mul_le_mul_of_nonneg_right (actual_area h.toSize ha (hb.trans hc) hb hd)
    (sq_nonneg _))
  refine (norm_add_le _ _).trans ((add_le_add ht (coef_change h ha hb hc hd)).trans ?_)
  have hr : 1 ≤ R n^2 := one_le_pow₀ h.loglog
  have he := mul_le_mul_of_nonneg_right hr hl.le
  unfold cap budget
  field_simp
  linarith only [he,h.more]

end MovingArc
end

noncomputable section
namespace MovingArc
open Real Finset Filter AtgWheel RestoreArc MeasureTheory

def step (n : ℕ) := ⌈(n:ℝ)/L n^9⌉₊
def grid (n j : ℕ) := min (2*n) (n+j*step n)
def idx (n m : ℕ) := ⌈((m:ℝ)-n)/step n⌉₊
def depth (n : ℕ) := Nat.log 2 ⌈L n^9⌉₊ + 1

variable {n m : ℕ}

theorem depth_lower (n : ℕ) : L n^9 ≤ (2:ℝ)^depth n := by
  have hd := (Nat.lt_pow_succ_log_self (show 1<2 by decide) ⌈L n^9⌉₊).le
  exact (Nat.le_ceil _).trans (by exact_mod_cast hd)

theorem depth_upper (h : Good n) : (depth n:ℝ)+1 ≤ 22*R n := by
  let y := ⌈L n^9⌉₊
  have hl := h.lpos
  have h1 : 1 ≤ L n^9 := one_le_pow₀ (by linarith [h.more])
  have hu : (y:ℝ) ≤ L n^10 := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ L n^9)).le.trans ?_
    rw [pow_succ]
    nlinarith only [h1,h.more]
  have hy : (0:ℝ) < y := lt_of_lt_of_le (by positivity) (Nat.le_ceil (L n^9))
  have hv := Real.log_le_log hy hu
  rw [Real.log_pow,Nat.cast_ofNat] at hv
  have hd := Real.natLog_le_logb y 2
  rw [Nat.cast_ofNat,Real.logb] at hd
  have he : (Nat.log 2 y:ℝ) ≤ 20*R n := by
    have hr := h.rpos
    have hh : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact hd.trans ((div_le_div₀ (by positivity : 0 ≤ 10 * R n)
      hv (by norm_num) hh).trans_eq (by ring))
  unfold depth
  push_cast
  change (Nat.log 2 y:ℝ)+1+1 ≤ _
  linarith only [he,h.loglog]

theorem step_lower (n : ℕ) : (n:ℝ)/L n^9 ≤ step n := Nat.le_ceil _
theorem step_pos (h : Good n) : (0:ℝ) < step n := by
  have hn := h.posR
  have hl := h.lpos
  exact lt_of_lt_of_le (by positivity) (step_lower n)

theorem step_upper (h : Good n) : (step n:ℝ) ≤ n/L n^8 := by
  have hn := h.posR
  have hl := h.lpos
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ)/L n^9)).le.trans ?_
  field_simp
  nlinarith only [h.more,h.lt_n (show 9 ≤ 40 by decide),hn]

theorem grid_zero (n : ℕ) : grid n 0 = n := by simp [grid,show n ≤ 2*n by omega]
theorem grid_mono (n : ℕ) : Monotone (grid n) :=
  fun _ _ h => min_le_min le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
theorem grid_two (n j : ℕ) : grid n j ≤ 2*n := min_le_left _ _

theorem idx_le (h : Good n) (hb : m ≤ 2*n) : idx n m ≤ 2^depth n := by
  apply Nat.ceil_le.mpr
  rw [div_le_iff₀ (step_pos h),Nat.cast_pow,Nat.cast_ofNat]
  have hm : (m:ℝ) ≤ 2*n := by exact_mod_cast hb
  have hp := h.lpos
  have hs := mul_le_mul (depth_lower n) (step_lower n) (by positivity) (by positivity)
  rw [mul_div_cancel₀ _ (pow_pos hp _).ne'] at hs
  linarith only [hs,hm]

theorem grid_close (h : Good n) (ha : n ≤ m) (hb : m ≤ 2*n) :
    m ≤ grid n (idx n m) ∧ (grid n (idx n m):ℝ)-m ≤ n/L n^8 := by
  have hp := step_pos h
  have hd : (0:ℝ) ≤ (m:ℝ)-n := sub_nonneg.mpr (by exact_mod_cast ha)
  have hi : ((m:ℝ)-n)/step n ≤ idx n m := Nat.le_ceil _
  rw [div_le_iff₀ hp] at hi
  have hu : (idx n m:ℝ) < ((m:ℝ)-n)/step n+1 := Nat.ceil_lt_add_one (by positivity)
  have he := mul_lt_mul_of_pos_right hu hp
  rw [add_mul,div_mul_cancel₀ _ hp.ne'] at he
  constructor
  · refine le_min hb ?_
    have hh : (m:ℝ) ≤ n + (idx n m:ℝ)*step n := by linarith only [hi]
    exact_mod_cast hh
  · have hh : (grid n (idx n m):ℝ) ≤ n + (idx n m:ℝ)*step n := by
      exact_mod_cast (show grid n (idx n m) ≤ n+idx n m*step n from min_le_right _ _)
    linarith only [hh,he,step_upper h]

theorem approx_sum (h : Good n) (s : Finset ℕ) (hs : s ⊆ Ioc n (2*n)) :
    (∑ m ∈ s, ‖trueVal m‖^2) ≤
      2*n*budget n^2 + 8*(22*R n)^2*rate n*n := by
  have hc : (s.card:ℝ) ≤ n := by
    have hh := card_le_card hs
    rw [Nat.card_Ioc,show 2*n-n=n by omega] at hh
    exact_mod_cast hh
  have he (m : ℕ) (hm : m ∈ s) : ‖trueVal m‖^2 ≤
      2*budget n^2 + 2*‖val n (grid n (idx n m)) m‖^2 := by
    obtain ⟨ha,hb⟩ := mem_Ioc.mp (hs hm)
    obtain ⟨hl,hd⟩ := grid_close h ha.le hb
    have hr := coef_round h ha.le hl (grid_two _ _) hd
    have ht := sum_bound (trueVal m-val n (grid n (idx n m)) m) (val n (grid n (idx n m)) m)
    rw [sub_add_cancel] at ht
    refine ht.trans (add_le_add_left ?_ _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr _) (by norm_num)
  have hm := val_moving h s (grid n) (grid_zero n) (grid_mono n) (grid_two n)
    (idx n) (depth n) (fun i hi => idx_le h (mem_Ioc.mp (hs hi)).2)
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)
  · refine (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    have hh := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (depth_upper h) 2)
      (mul_nonneg (rate_nn n) (Nat.cast_nonneg n))
    linarith only [hh]

end MovingArc
end

noncomputable section
namespace MovingArc
open Real Finset Filter AtgWheel RestoreArc MeasureTheory
open TypeTwoDiagonal (unitMeasure coefficient phase)

theorem phase_eq_neg (m : ℕ) (t : ℝ) :
    phase m t = Complex.exp (-2*Real.pi*Complex.I*m*t) := by
  unfold phase
  congr 1
  push_cast
  ring

theorem value_re (m : ℕ) :
    (trueVal m).re = ∫ t in (0:ℝ)..1/4, minorJ m err t := by
  have hs : MeasurableSet (actual m) := region_meas _ _
  have hi := coef_int hs (contP m) m
  unfold trueVal coefficient
  refine (integral_re hi).symm.trans ?_
  have he (t : ℝ) :
      RCLike.re ((actual m).indicator (fun u => P m u * phase m u) t) =
        (Set.Ioc (0:ℝ) (1/4)).indicator (minorJ m err) t := by
    change ((actual m).indicator (fun u => P m u * phase m u) t).re = _
    by_cases ht : t ∈ Set.Ioc (0:ℝ) (1/4)
    · rw [Set.indicator_of_mem ht]
      by_cases hu : t ∈ major m
      · have hx : t ∉ actual m := fun hx => hx.2 (by rw [arcs_eq]; exact hu)
        rw [Set.indicator_of_notMem hx,Complex.zero_re,minorJ,if_pos hu]
      · have hx : t ∈ actual m := ⟨ht,by rw [arcs_eq]; exact hu⟩
        rw [Set.indicator_of_mem hx,P,Z,phase_eq_neg,minorJ,if_neg hu,J,sq]
    · have hx : t ∉ actual m := fun hx => ht hx.1
      rw [Set.indicator_of_notMem ht,Set.indicator_of_notMem hx,Complex.zero_re]
  simp_rw [he]
  rw [unitMeasure,setIntegral_indicator measurableSet_Ioc,Set.inter_comm,
    Set.inter_eq_self_of_subset_left (Set.Ioc_subset_Ioc le_rfl (by norm_num)),
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/4)]

theorem cut_re {m : ℕ} (h : Ready m) :
    (∫ t in r₀ m..(1/4:ℝ), minorJ m err t) = (trueVal m).re := by
  rw [value_re,minorJ_eq]
  have hi (a b : ℝ) := ind_ii ((AtgWheel.cont m err err).intervalIntegrable a b)
    (major_meas m).compl
  have hz : (∫ t in (0:ℝ)..r₀ m, (major m)ᶜ.indicator (J m err err) t) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans (by simp)
    exact fun t ht => Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (start_major h ht)) _
  have had := intervalIntegral.integral_add_adjacent_intervals (hi 0 (r₀ m)) (hi (r₀ m) (1/4))
  rw [hz,zero_add] at had
  exact had

def finalC : ℝ := 42302720000000000000000

theorem cost_final {n : ℕ} (h : Good n) (hs : finalC * R n^4 ≤ √(L n)) :
    2*n*budget n^2 + 8*(22*R n)^2*rate n*n ≤ (n:ℝ)^3/L n := by
  have hn := h.posR
  have hl := h.lpos
  have hh : finalC * R n^4 ≤ L n := hs.trans (Real.sqrt_le_iff.mpr ⟨hl.le,by nlinarith [h.more]⟩)
  calc
    _ = finalC * R n^4 * n^3/L n^2 := by
      unfold rate cap budget finalC
      field_simp
      ring
    _ ≤ _ := by field_simp; exact hh

theorem variance : ∀ᶠ n : ℕ in atTop,
    (∑ m ∈ (Ioc n (2*n)).filter Even,
      (∫ t in r₀ m..(1/4:ℝ), minorJ m err t)^2) ≤ (n:ℝ)^3/L n := by
  filter_upwards [eventually_good,log_saving finalC 4] with n h hs
  refine le_trans ?_ ((approx_sum h _ (filter_subset Even (Ioc n (2*n)))).trans (cost_final h hs))
  apply sum_le_sum
  intro m hm
  have ha := (mem_Ioc.mp (mem_filter.mp hm).1).1.le
  rw [cut_re (h.sizes m ha).toReady,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

end MovingArc

open MovingArc Filter in
theorem Conjectures.Goldbach.AtgMovingMinorVariance : (by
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
  let major (n : ℕ) (t : ℝ) := ∃ q ∈ Finset.Icc 1 (⌊l n ^ 2⌋₊), ∃ b ∈ Finset.range (q+1),
    |q*t - (b:ℝ)| ≤ l n ^ 2 / n
  let minor (n : ℕ) (t : ℝ) := @ite ℝ (major n t) (Classical.propDecidable _) 0 (J n err err t)
  let cutArc (n : ℕ) := ∫ t in r₀ n..(1/4:ℝ), minor n t
  exact Ev fun n => (∑ m ∈ (Finset.Ioc n (2*n)).filter Even, (cutArc m)^2) ≤ (n:ℝ)^3 / l n) := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp MovingArc.variance
  refine ⟨max 40003 N,le_max_left _ _,?_⟩
  intro n hn _
  exact hN n ((le_max_right _ _).trans hn)
end
