import Mathlib
import Conjectures.Bsd.UpperSsExplicitPsiV2.A
import Conjectures.Bsd.UpperSsExplicitPsiV2.B

/-!
Ported from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
OAI/NumberTheory/RankCircuits/Analytic/Zeta/{Explicit,Modulus,Psi,PNT}.
-/

noncomputable section

namespace Conjectures.Bsd.ErUpperMegaB.Zeta

/-! Explicit formula in the two-integral normalization. -/

section ExplicitSec

open Set Complex Moms Filter DirSeries

variable {K : Type*} [Field K] [NumberField K]

lemma cpow_le {z : ℂ} (hz : 0 < z.re) {x : ℝ} (hx : x ∈ Moms.I) :
    ‖(x:ℂ)^z‖ ≤ 1 := by
  rcases hx.1.eq_or_lt with e | hp
  · have hn : z ≠ 0 := by intro he; simp [he] at hz
    rw [← e, ofReal_zero, zero_cpow hn, norm_zero]
    exact zero_le_one
  rw [norm_cpow_eq_rpow_re_of_pos hp]
  exact Real.rpow_le_one hx.1 hx.2 hz.le

variable [IsGalois ℚ K]

namespace Spectrum

variable (w : Spectrum K)

lemma strip' : 0 < (1-w.z).re := by rw [sub_re, one_re]; exact sub_pos.mpr w.strip.2

lemma norm_signal {x : ℝ} (hx : x ∈ Moms.I) : ‖w.signal x‖ ≤ 2*w.mass := by
  have hp := norm_pos_iff.mpr w.ne
  have hq := norm_pos_iff.mpr w.one_sub_ne
  have h1 := cpow_le w.strip.1 hx
  have h2 := cpow_le w.strip' hx
  have hnum : ‖(((x:ℂ)^w.1 + (x:ℂ)^(1-w.1)) - 1) - (x:ℂ)‖ ≤ 4 := by
    have hj := norm_sub_le (((x:ℂ)^w.1 + (x:ℂ)^(1-w.1))-1) (x:ℂ)
    rw [norm_real, Real.norm_of_nonneg hx.1] at hj
    have hk := norm_sub_le ((x:ℂ)^w.1 + (x:ℂ)^(1-w.1)) 1
    rw [norm_one] at hk
    have hl := norm_add_le ((x:ℂ)^w.1) ((x:ℂ)^(1-w.1))
    linarith [hx.2]
  rw [signal, mass, norm_div, norm_mul, norm_mul, norm_ofNat, div_le_iff₀ (by positivity)]
  calc _ ≤ 4 := hnum
    _ = _ := by field_simp; ring

lemma signal_moment (n : ℕ) :
    Mom n w.signal (-w.fraction (n+2)) := by
  have u := (unit n).cast
  have v := (linear n).cast
  push_cast at u v
  refine (((((Moms.cpow n w.strip.1).add (Moms.cpow n w.strip')).sub u).sub v).div _).reval ?_
  rw [fraction, show (n:ℂ)+w.z+1 = -(1-(n+2)-w.z) by ring,
    show (n:ℂ)+(1-w.z)+1 = n+2-w.z by ring]
  have hs := w.strip
  have ha : 1 - ((n:ℂ)+2) - w.z ≠ 0 := by
    intro e; apply_fun Complex.re at e; simp at e
    have := Nat.cast_nonneg (α := ℝ) n
    linarith [hs.1]
  have hb : (n:ℂ)+2-w.z ≠ 0 := by
    intro e; apply_fun Complex.re at e; simp at e
    have := Nat.cast_nonneg (α := ℝ) n
    linarith [hs.2]
  have h1 := w.ne
  have h2 := w.one_sub_ne
  field_simp
  ring

end Spectrum

variable (K)

lemma waves_sum {x : ℝ} (hx : x ∈ Moms.I) :
    HasSum (fun w : Spectrum K ↦ w.signal x) (waves K x) :=
  ((summable_mass K).mul_left 2 |>.of_norm_bounded (fun w ↦ w.norm_signal hx)).hasSum

lemma wave_moment (n : ℕ) : Mom n (waves K) (-formGrad K (n+2)) := by
  have := countable_spectrum K
  have hm := Mom.tsum_both (fun w : Spectrum K ↦ w.signal_moment n)
    ((summable_mass K).mul_left 2) (by
      intro w x hx
      rw [RCLike.ofReal_eq_complex_ofReal, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hx.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hx.1 hx.2)).trans
        (w.norm_signal hx))
  refine hm.1.reval (tendsto_nhds_unique (hm.2.hasSum.comp (packet_top K)) ?_)
  simp only [Function.comp_def, Finset.sum_neg_distrib]
  exact (partial_limit K (by simp; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])).neg

lemma thr_finite (t : ℝ) : {q : PP | q.y ≤ t}.Finite := DirSeries.finite_y_le t

def thr (t : ℝ) : Finset PP := (thr_finite t).toFinset

omit [NumberField K] [IsGalois ℚ K] in
@[simp] lemma mem_thr {t : ℝ} {q : PP} : q ∈ thr t ↔ q.y ≤ t := Set.Finite.mem_toFinset _

omit [NumberField K] [IsGalois ℚ K] in
lemma ramps_cut [NumberField K] (x t : ℝ) (hx : Real.exp (-t) ≤ x) :
    ramps K x = ∑ q ∈ thr t, von K q * max (Real.exp (-q.y)-x) 0 := by
  refine tsum_eq_sum (fun q hq ↦ ?_)
  rw [mem_thr, not_le] at hq
  rw [max_eq_right (sub_nonpos.mpr ((Real.exp_le_exp.mpr (neg_le_neg hq.le)).trans hx)),
    mul_zero]

private lemma bound {x c : ℝ} (hx : x ∈ Moms.I) (hc : 0 ≤ c)
    (n : ℕ) (hn : 0 < n) (m : ℝ) (hm : 0 ≤ m) :
    ‖x^n * (m * max (c-x) 0)‖ ≤ m * c^2 := by
  by_cases h : x ≤ c
  · have hp : x^n ≤ x := by
      cases n with
      | zero => cases hn
      | succ n => rw [pow_succ]; exact mul_le_of_le_one_left hx.1 (pow_le_one₀ hx.1 hx.2)
    rw [max_eq_left (sub_nonneg.mpr h), mul_left_comm,
      Real.norm_of_nonneg (mul_nonneg hm (mul_nonneg (pow_nonneg hx.1 _) (sub_nonneg.mpr h)))]
    apply mul_le_mul_of_nonneg_left _ hm
    have := hx.1
    nlinarith [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr h)]
  rw [max_eq_right (by linarith [not_le.mp h])]
  simp
  positivity

lemma ramps_moment (n : ℕ) (hn : 0 < n) :
    Mom n (fun x ↦ (ramps K x : ℂ)) (pitch K (n+2)) := by
  have hc (q : PP) : Real.exp (-q.y) ∈ Moms.I :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr q.y_pos.le)⟩
  have hm := Mom.tsum_both
    (fun q ↦ (ramp n (hc q)).smul (von K q)) (abs_von K (σ := 2) (by norm_num))
    (fun q x hx ↦ by
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      rw [norm_real, Real.norm_of_nonneg (von_nonneg K q),
        show -2*q.y = (2:ℕ)* -q.y by push_cast; ring, Real.exp_nat_mul]
      exact bound hx (hc q).1 n hn _ (von_nonneg K q))
  refine hm.1.cast.reval ?_
  rw [pitch, total, Complex.ofReal_tsum]
  refine tsum_congr fun q ↦ ?_
  rw [term, ← Real.exp_nat_mul]
  push_cast
  ring_nf

lemma explicit {x : ℝ} (hx : x ∈ Ioc 0 1) :
    waves K x = (( (1-x)*Real.log x + offsetTerm K * (1-x) +
      d K / 2 * arch (k K) x + ramps K x : ℝ) : ℂ) := by
  refine moment_unique (g := fun x ↦ (( (1-x)*Real.log x + offsetTerm K * (1-x) +
    d K / 2 * arch (k K) x + ramps K x : ℝ) : ℂ)) ?_ hx
  intro j
  refine ⟨_, wave_moment K (2*j+2), ?_⟩
  have hn : 0 < 2*j+2 := by omega
  obtain ⟨m,hm⟩ : k K ∣ (2*j+2)+2 := by rcases k_cases K with h|h <;> rw [h] <;> omega
  have h := ((((poleTerm (2*j+2) hn).add ((line (2*j+2)).smul (offsetTerm K))).cast.add
    ((arch_moment (k K) (2*j+2) m (by rcases k_cases K with h|h <;> omega) hm).smul
      ((d K : ℂ)/2))).add (ramps_moment K (2*j+2) hn))
  push_cast at h ⊢
  refine h.reval ?_
  rw [offsetTerm, formGrad]
  push_cast
  ring

end ExplicitSec

/-! Zero side continuity and RH modulus. -/

section ModulusSec

open Set Filter

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]

lemma waves_cont : ContinuousOn (waves K) Moms.I := by
  refine continuousOn_tsum ?_ ((summable_mass K).mul_left 2) (fun w _ hx ↦ w.norm_signal hx)
  intro w
  exact ((((Complex.continuous_ofReal_cpow_const w.strip.1).add
    (Complex.continuous_ofReal_cpow_const w.strip')).sub continuous_const |>.sub
    Complex.continuous_ofReal).div_const _).continuousOn

open Complex in
lemma phase_eq (z : ℂ) (t : ℝ) :
    (Real.exp t : ℂ)^z = exp (t*z) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← ofReal_log (Real.exp_pos _).le, Real.log_exp]

open Real

lemma phase_mod {z : ℂ} (hp : 0 ≤ z.re) (hq : z.re ≤ 1)
    (u : ℝ) (hu : |u| ≤ 1) :
    ‖Complex.exp (u*z) - 1‖ ≤ 4 * min 1 (|u| * ‖z‖) := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul]
  set v := (u:ℂ) * z with hvdef
  rcases le_total ‖v‖ 1 with h | h
  · rw [min_eq_right h]
    linarith [Complex.norm_exp_sub_one_le h, norm_nonneg v]
  · rw [min_eq_left h]
    apply (norm_sub_le ..).trans
    rw [Complex.norm_exp, norm_one]
    have hv : v.re ≤ 1 := by
      simp [v]
      have := abs_le.mp hu
      nlinarith
    linarith [exp_le_exp.mpr hv, exp_one_lt_d9]

lemma phase_sub (z : ℂ) (hp : 0 ≤ z.re) (hq : z.re ≤ 1)
    (t u : ℝ) (hu : |u| ≤ 1) :
    ‖(exp (t+u) : ℂ)^z - (exp t : ℂ)^z‖ ≤ exp (t*z.re) * (4 * min 1 (|u| * ‖z‖)) := by
  rw [phase_eq, phase_eq, Complex.ofReal_add, add_mul, Complex.exp_add,
    ← mul_sub_one]
  rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (phase_mod hp hq u hu) (exp_pos _).le

lemma signal_sub (rh : RH K) (w : Spectrum K) {t u : ℝ} (ht : t ≤ 0) (hu : |u| ≤ 1) :
    ‖w.signal (exp (t+u)) - w.signal (exp t)‖ ≤
      6 * exp (t/2) * (w.mass * min 1 (|u| * w.h)) := by
  let r := min 1 (|u| * w.h)
  have he (z : ℂ) (hp : 1/2 ≤ z.re) (hq : z.re ≤ 1) (hz : ‖z‖ ≤ w.h) :
      ‖(exp (t+u) : ℂ)^z - (exp t : ℂ)^z‖ ≤ exp (t/2) * (4 * r) := by
    refine (phase_sub z (by linarith) hq t u hu).trans ?_
    have e1 : exp (t*z.re) ≤ exp (t/2) := exp_le_exp.mpr (by nlinarith)
    have e2 : 4 * min 1 (|u| * ‖z‖) ≤ 4 * r := by
      unfold r
      gcongr
    exact mul_le_mul e1 e2 (by positivity) (exp_pos _).le
  have h₁ := he w.z (rh w).ge w.strip.2.le (by unfold Spectrum.h; linarith)
  have h₂ := he (1-w.z) (by rw [Complex.sub_re, Complex.one_re, rh w]; norm_num)
    (by rw [Complex.sub_re, Complex.one_re, rh w]; norm_num)
    (by simpa [Spectrum.h] using norm_sub_le 1 w.z)
  have h₃ := he 1 (by norm_num) (by norm_num) (by simpa using w.h_one)
  simp only [Complex.cpow_one] at h₃
  rw [Spectrum.signal, Spectrum.signal, ← sub_div, norm_div,
    sub_sub_sub_comm, sub_sub_sub_cancel_right, add_sub_add_comm,
    norm_mul, norm_mul, Complex.norm_ofNat]
  have hp := norm_pos_iff.mpr w.ne
  have hq := norm_pos_iff.mpr w.one_sub_ne
  refine (div_le_div_of_nonneg_right (le_trans (norm_sub_le ..)
    (add_le_add (le_trans (norm_add_le ..) (add_le_add h₁ h₂)) h₃)) (by positivity)).trans ?_
  apply le_of_eq
  unfold r Spectrum.mass
  field_simp
  ring

lemma waves_sub (rh : RH K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t u : ℝ), 1 ≤ t → |u| ≤ exp (-t/2) →
      ‖waves K (exp (-t+u)) - waves K (exp (-t))‖ ≤ C * exp (-t) * (1+t)^2 := by
  obtain ⟨D,hD,h⟩ := weighted_mass K
  refine ⟨6 * exp 1 * D, by positivity, fun t u ht hu ↦ ?_⟩
  let a := 1 / (1+t)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := by unfold a; rw [div_le_one (by linarith)]; linarith
  let r := exp (-t/2)
  have hr : 0 < r := exp_pos _
  have hr' : |u| ≤ 1 := hu.trans (exp_le_one_iff.mpr (by linarith))
  have hx (x : ℝ) (hp : 0 < x) :
      min 1 (|u| * x) ≤ r * exp 1 * x^(1-a) := by
    calc
      _ ≤ min 1 (r*x) := by gcongr
      _ ≤ (r*x)^(1-a) := by
        rcases le_total 1 (r*x) with hl | hl
        · exact le_trans (min_le_left ..) (one_le_rpow hl (by linarith))
        · exact le_trans (min_le_right ..) (self_le_rpow_of_le_one (by positivity) hl
            (by linarith))
      _ ≤ _ := by
        rw [mul_rpow hr.le hp.le]
        gcongr
        unfold r
        rw [← exp_add, ← exp_mul, exp_le_exp]
        have : t * (1/(1+t)) ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; linarith
        unfold a
        nlinarith
  have hsum {v : ℝ} (hv : v ≤ 0) := waves_sum K ⟨(exp_pos v).le, exp_le_one_iff.mpr hv⟩
  have hu1 := abs_le.mp hr'
  refine le_of_tendsto ((hsum (v := -t+u) (by linarith)).sub (hsum (v := -t) (by linarith))).norm ?_
  filter_upwards with S
  apply le_trans (norm_sum_le ..)
  calc
    _ ≤ ∑ w ∈ S, (6*r*(r * exp 1)) * (w.mass * w.h^(1-a)) := by
      refine Finset.sum_le_sum fun w _ ↦ (signal_sub rh w (by linarith) hr').trans ?_
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hx _ w.h_pos) w.mass_pos.le)
        (by positivity)).trans (le_of_eq (by unfold r; ring))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (h a ha ha' S) (by positivity)).trans (le_of_eq ?_)
      rw [show exp (-t) = r * r by unfold r; rw [← exp_add]; ring_nf]
      simp only [a, div_pow, one_pow, div_one, div_div_eq_mul_div]
      ring

end ModulusSec

/-! PNT difference quotients. -/

section PsiSec

open Filter Set DirSeries Real
open scoped Topology

variable (K : Type*) [Field K] [NumberField K]

def psiF (t : ℝ) := ∑ q ∈ thr t, von K q

lemma psiF_nonneg (t) : 0 ≤ psiF K t :=
  Finset.sum_nonneg fun _ _ ↦ von_nonneg ..

lemma psiF_mono : Monotone (psiF K) := by
  intro t u h
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ von_nonneg ..)
  exact fun _ hq ↦ mem_thr.mpr ((mem_thr.mp hq).trans h)

lemma psi_eq (t : ℝ) : psi K t = psiF K t := by
  rw [psi, psiF, tsum_eq_sum (s := thr t)]
  · exact Finset.sum_congr rfl fun q hq => if_pos (mem_thr.mp hq)
  · exact fun q hq => if_neg (mt mem_thr.mpr hq)


lemma support (t u : ℝ) :
    exp (-t)*psiF K t * (1 - exp (-u)) ≤ u + (err K (t+u) - err K t) := by
  let S := thr (max t (t+u))
  have hs : thr t ⊆ S := fun _ hq ↦ mem_thr.mpr ((mem_thr.mp hq).trans
    (le_max_left ..))
  have h :
      psiF K t * (exp (-t) - exp (-(t+u))) + ramps K (exp (-t)) ≤
        ramps K (exp (-(t+u))) := by
    rw [psiF, Finset.sum_mul, ramps_cut K _ t le_rfl,
      ramps_cut K _ (max t (t+u)) (by gcongr; exact le_max_right ..),
      ← Finset.sum_add_distrib]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun q _ _ ↦
      mul_nonneg (von_nonneg K q) (le_max_right ..)))
    refine Finset.sum_le_sum fun q hq ↦ ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (von_nonneg K q)
    have e := exp_le_exp.mpr (neg_le_neg (mem_thr.mp hq))
    rw [max_eq_left (by linarith)]
    have := le_max_left (exp (-q.y) - exp (-(t+u))) 0
    linarith
  have he : exp (-(t+u)) = exp (-t) * exp (-u) := by rw [neg_add_rev, exp_add, mul_comm]
  simp only [err]
  rw [he] at h ⊢
  linarith

lemma quotient {t h δ : ℝ} (hp : 0 < h) (hs : h ≤ 1/2)
    (hu : |err K (t+h) - err K t| ≤ δ)
    (hl : |err K (t+ -h) - err K t| ≤ δ) :
    |exp (-t)*psiF K t - 1| * h ≤ 2*(h^2+δ) := by
  have u := support K t h
  have l := support K t (-h)
  rw [neg_neg] at l
  have hu' := Real.norm_exp_sub_one_sub_id_le (by rw [norm_neg, Real.norm_of_nonneg hp.le]; linarith : ‖-h‖ ≤ 1)
  have hl' := Real.norm_exp_sub_one_sub_id_le (by rw [Real.norm_of_nonneg hp.le]; linarith : ‖h‖ ≤ 1)
  simp only [norm_neg, Real.norm_eq_abs, sq_abs] at hu' hl'
  have hu2 := abs_le.mp hu
  have hl2 := abs_le.mp hl
  have hu3 := abs_le.mp hu'
  have hl3 := abs_le.mp hl'
  generalize exp (-t) * psiF K t = y at *
  rcases le_total 1 y with hy | hy
  · rw [abs_of_nonneg (by linarith)]
    have hx : (y-1) * (1-exp (-h)) ≤ h^2+δ := by nlinarith
    have he : h ≤ 2*(1-exp (-h)) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left he (by linarith : (0:ℝ) ≤ y-1)]
  · rw [abs_of_nonpos (by linarith)]
    have hx : (1-y) * (exp h-1) ≤ h^2+δ := by nlinarith
    have he : h ≤ 2*(exp h-1) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left he (by linarith : (0:ℝ) ≤ 1-y)]

variable [IsGalois ℚ K]

lemma err_wave :
    ∃ C M : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
    |err K t - ((waves K (exp (-t))).re + M)| ≤ C * exp (-t) * (1+t) := by
  have hd : 0 < d K/2 := by linarith [d_pos K]
  obtain ⟨A,hA,h⟩ := arch_small (k := k K) (by rcases k_cases K with h|h <;> omega)
  refine ⟨1 + |offsetTerm K| + d K/2 * A,
    -(offsetTerm K + d K/2 * arch (k K) 0), by positivity, fun t ht ↦ ?_⟩
  have hx : exp (-t) ∈ Ioc 0 1 := ⟨exp_pos _, exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
  rw [explicit K hx, Complex.ofReal_re, log_exp]
  have he := h _ (Ioc_subset_Icc_self hx)
  rw [log_exp, abs_neg, abs_of_nonneg ht] at he
  have hm := (abs_le.mp he)
  have k1 := mul_le_mul_of_nonneg_left hm.2 hd.le
  have k2 := mul_le_mul_of_nonneg_left hm.1 hd.le
  have hx0 := hx.1
  have o1 : offsetTerm K * exp (-t) ≤ |offsetTerm K| * exp (-t) * (1+t) := by
    have := mul_le_mul_of_nonneg_right (le_abs_self (offsetTerm K)) hx0.le
    nlinarith [mul_nonneg (abs_nonneg (offsetTerm K)) (mul_nonneg hx0.le ht)]
  have o2 : -(|offsetTerm K| * exp (-t) * (1+t)) ≤ offsetTerm K * exp (-t) := by
    have := mul_le_mul_of_nonneg_right (neg_abs_le (offsetTerm K)) hx0.le
    nlinarith [mul_nonneg (abs_nonneg (offsetTerm K)) (mul_nonneg hx0.le ht)]
  have xt : 0 ≤ exp (-t) * t := mul_nonneg hx0.le ht
  rw [abs_le]
  simp only [err]
  constructor <;> nlinarith

lemma err_limit : ∃ L, Tendsto (err K) atTop (𝓝 L) := by
  obtain ⟨C,M,_,h⟩ := err_wave K
  have hv := Real.tendsto_exp_neg_atTop_nhds_zero
  have ht : Tendsto (fun t ↦ exp (-t)) atTop (𝓝[Moms.I] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hv, by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      exact ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩⟩
  have hw := (waves_cont (K := K) 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp ht
  refine ⟨_, ((Complex.continuous_re.tendsto _).comp hw |>.add_const M).congr_dist ?_⟩
  have ha := (hv.add (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)).const_mul C
  simp only [add_zero, mul_zero, pow_one] at ha
  refine squeeze_zero' (Eventually.of_forall (fun _ ↦ dist_nonneg)) ?_ ha
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [dist_comm, Real.dist_eq]
  exact (h t ht).trans (le_of_eq (by ring))

lemma psiF_limit : Tendsto (fun t ↦ exp (-t)*psiF K t) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let h := min (ε/5) (1/2)
  have hp : 0 < h := lt_min (by linarith) (by norm_num)
  obtain ⟨L,hL⟩ := err_limit K
  have hs (u : ℝ) : ∀ᶠ t in atTop, |err K (t+u)-err K t| ≤ h^2 := by
    have ht := (hL.comp (tendsto_atTop_add_const_right _ u tendsto_id)).sub hL
    rw [sub_self] at ht
    filter_upwards [Metric.tendsto_nhds.mp ht (h^2) (by positivity)] with t ht
    exact le_of_lt (by simpa [Real.dist_eq] using ht)
  filter_upwards [hs h, hs (-h)] with t hr hl
  rw [Real.dist_eq]
  apply lt_of_mul_lt_mul_right _ hp.le
  have h5 : h ≤ ε/5 := min_le_left _ _
  exact (quotient K hp (min_le_right ..) hr hl).trans_lt (by nlinarith)

lemma err_diff (rh : RH K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t u : ℝ), 1 ≤ t → |u| ≤ exp (-t/2) →
      |err K (t+u) - err K t| ≤ C * exp (-t) * (1+t)^2 := by
  obtain ⟨A,M,hA,h⟩ := err_wave K
  obtain ⟨B,hB,hw⟩ := waves_sub (K := K) rh
  refine ⟨4*A+B, by positivity, fun t u ht hu ↦ ?_⟩
  have hu' : |u| ≤ 1 := hu.trans (exp_le_one_iff.mpr (by linarith))
  have hu2 := abs_le.mp hu'
  have he : exp (-(t+u)) ≤ 3*exp (-t) := by
    rw [neg_add_rev, exp_add]
    have := exp_le_exp.mpr (show -u ≤ 1 by linarith)
    have := exp_one_lt_d9
    have := exp_pos (-t)
    nlinarith
  have hE := exp_pos (-t)
  have hE' := exp_pos (-(t+u))
  have hsq : 1 + t ≤ (1+t)^2 := by nlinarith
  have h₁ := (h t (by linarith)).trans (show _ ≤ A * exp (-t) * (1+t)^2 by
    nlinarith [mul_le_mul_of_nonneg_left hsq (mul_nonneg hA.le hE.le)])
  have ht0 : 0 ≤ t+u := by linarith
  have hsq2 : 1 + (t+u) ≤ (1+t)^2 := by nlinarith
  have h₂ := (h (t+u) ht0).trans (show _ ≤ A*(3*exp (-t))*(1+t)^2 by
    have := mul_le_mul he hsq2 (by linarith) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left this hA.le])
  have h₃ := (Complex.abs_re_le_norm _).trans (hw t (-u) ht (by rwa [abs_neg]))
  rw [show -t + -u = -(t+u) by ring, Complex.sub_re] at h₃
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> nlinarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

lemma psiF_effective (rh : RH K) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      |psiF K t - exp t| ≤ C * exp (t/2) * (1+t)^2 := by
  obtain ⟨D,hD,h⟩ := err_diff K rh
  have hp := psiF_nonneg K 1
  let C := 4*(D+1) + psiF K 1 + exp 1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,fun t ht ↦ ?_⟩
  rcases le_total t 1 with hl | hl
  · calc
      _ ≤ C := by
          have h1 := psiF_nonneg K t
          have h2 := psiF_mono K hl
          have h3 := exp_pos t
          have h4 := exp_le_exp.mpr hl
          rw [abs_le]; unfold C; constructor <;> linarith
      _ ≤ _ :=
          le_trans (le_mul_of_one_le_right hC.le (one_le_exp_iff.mpr (by linarith)))
            (le_mul_of_one_le_right (by positivity) (by nlinarith))
  let u := exp (-t/2)/2
  have hx := exp_pos (-t/2)
  have hy : 0 < u := by positivity
  have hu : |u| ≤ exp (-t/2) := by rw [abs_of_pos hy]; unfold u; linarith
  have hu' : u ≤ 1/2 := by
    have := exp_le_one_iff.mpr (show -t/2 ≤ 0 by linarith)
    unfold u; linarith
  have hq := quotient K hy hu' (h t u hl hu) (h t (-u) hl (by rwa [abs_neg]))
  have hu2 : u^2 = exp (-t)/4 := by
    unfold u
    rw [div_pow, pow_two (exp _), ← exp_add]
    ring_nf
  have he : exp (-t) * psiF K t - 1 = exp (-t) * (psiF K t - exp t) := by
    rw [mul_sub, ← exp_add]; simp
  rw [hu2, he, abs_mul, abs_of_pos (exp_pos _)] at hq
  have hq' : |psiF K t - exp t| * u ≤ 2*(1/4+D*(1+t)^2) := by
    apply le_of_mul_le_mul_left _ (exp_pos (-t))
    linarith [hq]
  apply le_of_mul_le_mul_right _ hy
  refine hq'.trans ?_
  have hcc : 4*(D+1) ≤ C := by have := exp_pos 1; unfold C; linarith
  have hEu : exp (t/2) * u = 1/2 := by
    unfold u; rw [← mul_div_assoc, ← exp_add]; ring_nf; simp
  have key : C * exp (t/2) * (1+t)^2 * u = C * (1+t)^2 / 2 := by
    rw [show C * exp (t/2) * (1+t)^2 * u = C * (1+t)^2 * (exp (t/2) * u) by ring, hEu]; ring
  rw [key]
  have h1 : 1 ≤ (1+t)^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hcc (by positivity : (0:ℝ) ≤ (1+t)^2)]

end PsiSec

/-! Prime number theorem. -/

section PNTSec

open PNT Filter Real DirSeries
open scoped Topology

lemma finite_logp_le' (x : ℝ) : {p : Nat.Primes | logp p ≤ x}.Finite := by
  obtain ⟨n, hn⟩ := exists_nat_gt (exp x)
  apply Set.Finite.of_injOn _ Subtype.val_injective.injOn (Set.finite_Iio n)
  intro p (hp : logp p ≤ x)
  change p.val < n
  change log (p.val : ℝ) ≤ x at hp
  rw [log_le_iff_le_exp (by exact_mod_cast p.property.pos)] at hp
  exact_mod_cast hp.trans_lt hn

def pl (x : ℝ) : Finset Nat.Primes := (finite_logp_le' x).toFinset

@[simp] lemma mem_pl {x : ℝ} {p : Nat.Primes} : p ∈ pl x ↔ logp p ≤ x :=
  Set.Finite.mem_toFinset _

lemma W_eq_sum' (x : ℝ) : PNT.W x = ∑ p ∈ pl x, logp p := by
  rw [PNT.W, tsum_eq_sum (s := pl x)]
  · exact Finset.sum_congr rfl fun p hp => ite_eq_left (mem_pl.mp hp)
  · exact fun p hp => ite_eq_right (mt mem_pl.mpr hp)

lemma primes_card (t : ℝ) : ((pl t).card : ℝ) ≤ exp t := by
  have h : (pl t).card ≤ (Finset.Ioc 0 ⌊exp t⌋₊).card := by
    refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro p hp
    apply Finset.mem_Ioc.mpr
    exact ⟨p.property.pos, Nat.le_floor ((log_le_iff_le_exp
      (by exact_mod_cast p.property.pos)).mp (mem_pl.mp hp))⟩
  rw [Nat.card_Ioc, Nat.sub_zero] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (exp_pos t).le)

variable (K : Type*) [Field K] [NumberField K]

def singleF (t : ℝ) := ∑ p ∈ pl t, von K (p,1)

lemma single_rat (t : ℝ) : singleF ℚ t = PNT.W t := by
  simp [singleF, von, coeff_rat, PP.p, W_eq_sum']

lemma single_sum (t : ℝ) :
    singleF K t = ∑ q ∈ thr t with q.k = 1, von K q := by
  refine Finset.sum_bij (fun p _ ↦ (p,1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · simp [PP.y, PP.k, PP.p]
  · simp
  · rintro ⟨p,n⟩ h
    simp [PP.y, PP.k, PP.p] at h
    obtain rfl : n = 1 := h.2
    exact ⟨p, by simpa using h.1, rfl⟩

variable [IsGalois ℚ K]

lemma von_sum_one {t : ℝ} (ht : 0 ≤ t) (p : Nat.Primes) (S : Finset PP)
    (h : ∀ q ∈ S, q.p = p ∧ q.y ≤ t) :
    ∑ q ∈ S, von K q ≤ d K * t := by
  have hp := logp_pos p
  have hc : S.card ≤ (Finset.Ioc 0 ⌊t/logp p⌋₊).card := by
    refine Finset.card_le_card_of_injOn PP.k ?_ ?_
    · intro q hq
      obtain ⟨rfl,hq'⟩ := h q hq
      exact Finset.mem_Ioc.mpr ⟨q.k_pos, Nat.le_floor ((le_div_iff₀ hp).mpr hq')⟩
    · exact fun q hq r hr e ↦ Prod.ext ((h q hq).1.trans (h r hr).1.symm) (Subtype.ext e)
  rw [Nat.card_Ioc, Nat.sub_zero] at hc
  have hn := (le_div_iff₀ hp).mp ((Nat.cast_le.mpr hc).trans
    (Nat.floor_le (div_nonneg ht hp.le)))
  refine (Finset.sum_le_card_nsmul _ _ (d K * logp p) (fun q hq ↦ ?_)).trans ?_
  · rw [von, (h q hq).1]
    exact mul_le_mul_of_nonneg_right (coeff_le K q) hp.le
  · rw [nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hn (d_pos K).le]

lemma higher {t : ℝ} (ht : 0 ≤ t) : |psiF K t - singleF K t| ≤ exp (t/2) * (d K * t) := by
  rw [psiF, single_sum, ← Finset.sum_filter_add_sum_filter_not (thr t) (fun q ↦ q.k = 1), add_sub_cancel_left, abs_of_nonneg (Finset.sum_nonneg (fun _ _ ↦ von_nonneg ..))]
  have hp : ∀ q ∈ (thr t).filter (fun q ↦ ¬q.k = 1), q.p ∈ pl (t/2) := by
    simp only [Finset.mem_filter, mem_thr, mem_pl]
    rintro q ⟨hq,hk⟩
    have h2 : (2:ℝ) ≤ q.k := by
      have := q.k_pos
      exact_mod_cast (by omega : 2 ≤ q.k)
    have := logp_pos q.p
    simp only [PP.y] at hq
    nlinarith
  rw [← Finset.sum_fiberwise_of_maps_to hp]
  refine (Finset.sum_le_card_nsmul _ _ _ (fun p _ ↦ von_sum_one K ht p _ ?_)).trans ?_
  · intro q hq
    simp only [Finset.mem_filter, mem_thr] at hq
    exact ⟨hq.2, hq.1.1⟩
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (primes_card _) (mul_nonneg (d_pos K).le ht)

lemma prime_limit : Tendsto (fun t ↦ exp (-t)*singleF K t) atTop (𝓝 1) := by
  refine (psiF_limit K).congr_dist ?_
  have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.atTop_div_const (show (0:ℝ) < 2 by norm_num))).const_mul (2*d K)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall (fun _ ↦ dist_nonneg)) ?_ ht
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (higher K ht) (exp_pos _).le).trans ?_
  simp only [Function.comp_apply, id_eq, pow_one]
  rw [← mul_assoc, ← exp_add, show -t + t/2 = -(t/2) by ring]
  exact le_of_eq (by ring)

theorem basic_pnt : PNT.Basic := by
  letI : IsGalois ℚ ℚ := IsGalois.self ℚ
  rw [PNT.Basic, Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards with t ht
    exact (exp_pos _).ne' ht |>.elim)]
  have h := (prime_limit ℚ).sub_const 1
  rw [sub_self] at h
  refine h.congr (fun t ↦ ?_)
  rw [single_rat, exp_neg]
  have := (exp_pos t).ne'
  field_simp

theorem effective_pnt [IsGalois ℚ ℚ] (rh : RH ℚ) : PNT.Effective := by
  obtain ⟨C,hC,h⟩ := psiF_effective ℚ rh
  refine ⟨C+1, by positivity, fun t ht ↦ ?_⟩
  have he := higher ℚ ht
  rw [d_rat, single_rat] at he
  have h1 := h t ht
  have hE := exp_pos (t/2)
  have hsq : t ≤ (1+t)^2 := by nlinarith
  have hk := mul_le_mul_of_nonneg_left hsq hE.le
  rw [abs_le] at he h1 ⊢
  constructor <;> nlinarith

end PNTSec

end Conjectures.Bsd.ErUpperMegaB.Zeta
