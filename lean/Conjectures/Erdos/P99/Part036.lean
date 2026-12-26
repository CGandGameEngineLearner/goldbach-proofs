import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part034
import Conjectures.Erdos.P99.Part035

/-!
Port of HAClinton/erdos99-lean (v1.2.0, commit 9b6fb00edb36e2997ea757fab97ef02ad00e53ec)
Copyright 2026 Hunter Clinton. Licensed under the Apache License, Version 2.0.
Includes files from factory-ahmet-demirbas/erdos99-reduction (commit 6ac62e9, Apache-2.0),
which adapts Naveen18888/Erdos-99-Partial (commit d2bab08, Apache-2.0) and a lemma by
sanchan in lefttosolve2/open-math-agents (Apache-2.0).
Statement matches google-deepmind/formal-conjectures ErdosProblems/99 (commit 9097e2f,
Apache-2.0) and the frozen Goldbach task L-erdos-p99.
Adaptations: bundled and split for file-size and file-count limits, comments stripped,
inline FC99 defs, scoped limit options, instance fields exposed directly, root-prefixed
declarations placed at root scope, add-prefixed continuation lines joined, module-local
helper names disambiguated. Mathematical content unchanged.
-/

section -- E99Hoop.Sound.BoundsJet
open scoped EuclideanGeometry
open Real E99Hoop.PairCert
namespace E99Hoop.Sound.Bounds
noncomputable section
theorem iter_ofReal {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (j : ℕ) :
    iteratedDeriv j (fun t : ℝ => ((f t : ℝ) : ℂ)) = fun t : ℝ => ((iteratedDeriv j f t : ℝ) : ℂ) := by
  induction j with
  | zero => simp only [iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext t
    exact ((hf.differentiable_iteratedDeriv j (by exact_mod_cast WithTop.coe_lt_top _) t).hasDerivAt.ofReal_comp).deriv
theorem iter_sinN (n : ℝ) (j : ℕ) : iteratedDeriv j (fun t : ℝ => Real.sin (n * t)) = fun t : ℝ => n ^ j * Real.sin (n * t + j * (π / 2)) := by
  induction j with
  | zero => funext t; simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have h1 : HasDerivAt (fun t : ℝ => n * t + j * (π / 2)) n t := by simpa using ((hasDerivAt_id t).const_mul n).add_const (j * (π / 2))
    rw [(h1.sin.const_mul (n ^ j)).deriv]
    push_cast
    rw [show n * t + ((j : ℝ) + 1) * (π / 2) = (n * t + j * (π / 2)) + π / 2 by ring, Real.sin_add_pi_div_two]
    ring
theorem iter_cosN (n : ℝ) (j : ℕ) : iteratedDeriv j (fun t : ℝ => Real.cos (n * t)) = fun t : ℝ => n ^ j * Real.cos (n * t + j * (π / 2)) := by
  induction j with
  | zero => funext t; simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have h1 : HasDerivAt (fun t : ℝ => n * t + j * (π / 2)) n t := by simpa using ((hasDerivAt_id t).const_mul n).add_const (j * (π / 2))
    rw [(h1.cos.const_mul (n ^ j)).deriv]
    push_cast
    rw [show n * t + ((j : ℝ) + 1) * (π / 2) = (n * t + j * (π / 2)) + π / 2 by ring, Real.cos_add_pi_div_two]
    ring
theorem contDiff_sinN (n : ℝ) {m : WithTop ℕ∞} : ContDiff ℝ m fun t : ℝ => Real.sin (n * t) := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
theorem contDiff_cosN (n : ℝ) {m : WithTop ℕ∞} : ContDiff ℝ m fun t : ℝ => Real.cos (n * t) := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
theorem abs_iter_sinN (n : ℝ) (hn : 0 ≤ n) (j : ℕ) (t : ℝ) : |iteratedDeriv j (fun t : ℝ => Real.sin (n * t)) t| ≤ n ^ j := by
  rw [iter_sinN]
  simp only [abs_mul, abs_of_nonneg (pow_nonneg hn j)]
  exact mul_le_of_le_one_right (pow_nonneg hn j) (Real.abs_sin_le_one _)
theorem abs_iter_cosN (n : ℝ) (hn : 0 ≤ n) (j : ℕ) (t : ℝ) : |iteratedDeriv j (fun t : ℝ => Real.cos (n * t)) t| ≤ n ^ j := by
  rw [iter_cosN]
  simp only [abs_mul, abs_of_nonneg (pow_nonneg hn j)]
  exact mul_le_of_le_one_right (pow_nonneg hn j) (Real.abs_cos_le_one _)
theorem abs_iter_mul_le {f g : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (F G : ℕ → ℝ) (j : ℕ) (t : ℝ)
    (h1 : ∀ i ≤ j, |iteratedDeriv i f t| ≤ F i) (h2 : ∀ i ≤ j, |iteratedDeriv i g t| ≤ G i) :
    |iteratedDeriv j (fun x : ℝ => f x * g x) t| ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * F i * G (j - i) := by
  rw [iteratedDeriv_fun_mul (hf.of_le (by exact_mod_cast le_top)).contDiffAt (hg.of_le (by exact_mod_cast le_top)).contDiffAt]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [abs_mul, abs_mul, Nat.abs_cast]
  have h3 := h1 i hi'
  have h4 := h2 (j - i) (Nat.sub_le _ _)
  exact mul_le_mul (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)) h4 (abs_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans h3))
variable (w : WaveCoef)
def ph (t : ℝ) : ℝ := π * inner ℝ w.k (e t)
def ph1 (t : ℝ) : ℝ := π * inner ℝ w.k (J (e t))
def sinP (t : ℝ) : ℝ := Real.sin (ph w t)
def cosP (t : ℝ) : ℝ := Real.cos (ph w t)
def polP (t : ℝ) : ℝ := polK w.k (e t)
theorem ph_eq (t : ℝ) : ph w t = (w.p : ℝ) * (π * Real.cos t) + ((2 * w.q - w.p : ℤ) : ℝ) * (π * (1 / √3) * Real.sin t) := by
  rw [ph, inner_eq]
  simp [WaveCoef.k]
  ring
theorem ph1_eq (t : ℝ) : ph1 w t = ((2 * w.q - w.p : ℤ) : ℝ) * (π * (1 / √3) * Real.cos t) - (w.p : ℝ) * (π * Real.sin t) := by
  rw [ph1, inner_eq]
  simp [WaveCoef.k]
  ring
theorem hasDerivAt_ph (t : ℝ) : HasDerivAt (ph w) (ph1 w t) t := by
  have h : ph w = fun t : ℝ => (w.p : ℝ) * (π * Real.cos t) + ((2 * w.q - w.p : ℤ) : ℝ) * (π * (1 / √3) * Real.sin t) := funext (ph_eq w)
  rw [h, ph1_eq]
  refine ((((Real.hasDerivAt_cos t).const_mul π).const_mul _).add (((Real.hasDerivAt_sin t).const_mul _).const_mul _)).congr_deriv ?_
  ring
theorem hasDerivAt_ph1 (t : ℝ) : HasDerivAt (ph1 w) (-ph w t) t := by
  have h : ph1 w = fun t : ℝ => ((2 * w.q - w.p : ℤ) : ℝ) * (π * (1 / √3) * Real.cos t) - (w.p : ℝ) * (π * Real.sin t) := funext (ph1_eq w)
  rw [h, ph_eq]
  refine ((((Real.hasDerivAt_cos t).const_mul _).const_mul _).sub (((Real.hasDerivAt_sin t).const_mul π).const_mul _)).congr_deriv ?_
  ring
theorem ph1_add (t : ℝ) : ph1 w (t + π / 2) = -ph w t := by
  rw [ph1_eq, ph_eq, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  ring
theorem iter_ph1 (j : ℕ) : iteratedDeriv j (ph1 w) = fun t : ℝ => ph1 w (t + j * (π / 2)) := by
  induction j with
  | zero => funext t; simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have h1 := (hasDerivAt_ph1 w (t + j * (π / 2))).comp_add_const t (j * (π / 2))
    rw [h1.deriv, ← ph1_add]
    push_cast
    congr 1
    ring
theorem norm_J_e (t : ℝ) : ‖J (e t)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq]
  simp
theorem abs_ph_le (t : ℝ) : |ph w t| ≤ π * ‖w.k‖ := by
  rw [ph, abs_mul, abs_of_pos Real.pi_pos]
  have := abs_real_inner_le_norm w.k (e t)
  rw [norm_e, mul_one] at this
  exact mul_le_mul_of_nonneg_left this Real.pi_pos.le
theorem abs_ph1_le (t : ℝ) : |ph1 w t| ≤ π * ‖w.k‖ := by
  rw [ph1, abs_mul, abs_of_pos Real.pi_pos]
  have := abs_real_inner_le_norm w.k (J (e t))
  rw [norm_J_e, mul_one] at this
  exact mul_le_mul_of_nonneg_left this Real.pi_pos.le
theorem contDiff_ph {m : WithTop ℕ∞} : ContDiff ℝ m (ph w) := contDiff_const.mul (contDiff_const.inner ℝ contDiff_e)
theorem contDiff_ph1 {m : WithTop ℕ∞} : ContDiff ℝ m (ph1 w) := by
  have h : ph1 w = fun t : ℝ => ((2 * w.q - w.p : ℤ) : ℝ) * (π * (1 / √3) * Real.cos t) - (w.p : ℝ) * (π * Real.sin t) := funext (ph1_eq w)
  rw [h]
  exact (contDiff_const.mul (contDiff_const.mul Real.contDiff_cos)).sub (contDiff_const.mul (contDiff_const.mul Real.contDiff_sin))
theorem contDiff_sinP {m : WithTop ℕ∞} : ContDiff ℝ m (sinP w) := Real.contDiff_sin.comp (contDiff_ph w)
theorem contDiff_cosP {m : WithTop ℕ∞} : ContDiff ℝ m (cosP w) := Real.contDiff_cos.comp (contDiff_ph w)
theorem contDiff_polP {m : WithTop ℕ∞} : ContDiff ℝ m (polP w) := (contDiff_polK w.k).comp contDiff_e
theorem deriv_sinP : deriv (sinP w) = fun t : ℝ => ph1 w t * cosP w t := by
  funext t
  rw [show sinP w = fun t : ℝ => Real.sin (ph w t) from rfl, (hasDerivAt_ph w t).sin.deriv, cosP]
  ring
theorem deriv_cosP : deriv (cosP w) = fun t : ℝ => ph1 w t * -sinP w t := by
  funext t
  rw [show cosP w = fun t : ℝ => Real.cos (ph w t) from rfl, (hasDerivAt_ph w t).cos.deriv, sinP]
  ring
theorem polP_mul (t : ℝ) : Real.sin (3 * t) * polP w t = 3 * (Real.cos (3 * t) * sinP w t) := by
  by_cases h : Real.sin (3 * t) = 0
  · rw [h, sinP, ph, sin_pi_inner_row w.k_mem h]
    ring
  · rw [polP, polK_e w.k_mem h, sinP, ph]
    field_simp
theorem wt_eq (t : ℝ) : wt w t = w.c * ((polP w t : ℝ) : ℂ) + ∑ l ∈ Finset.range w.deg,
    (w.α l * ((Real.cos (((6 * (l + 1) : ℕ) : ℝ) * t) * sinP w t : ℝ) : ℂ) + w.β l * ((Real.sin (((6 * (l + 1) : ℕ) : ℝ) * t) * sinP w t : ℝ) : ℂ)) := by
  rw [wt, WaveCoef.W, WaveCoef.trigU_e, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show Real.sin (π * inner ℝ w.k (e t)) = sinP w t from rfl]
  push_cast
  ring
theorem iter_W (j : ℕ) (t : ℝ) : iteratedDeriv j (wt w) t = w.c * ((iteratedDeriv j (polP w) t : ℝ) : ℂ) + ∑ l ∈ Finset.range w.deg,
    (w.α l * ((iteratedDeriv j (fun t : ℝ => Real.cos (((6 * (l + 1) : ℕ) : ℝ) * t) * sinP w t) t : ℝ) : ℂ) +
      w.β l * ((iteratedDeriv j (fun t : ℝ => Real.sin (((6 * (l + 1) : ℕ) : ℝ) * t) * sinP w t) t : ℝ) : ℂ)) := by
  have hr : ∀ {f : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → ∀ {m : WithTop ℕ∞}, m ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) → ContDiff ℝ m fun t : ℝ => ((f t : ℝ) : ℂ) :=
    fun hf m hm => contDiff_ofReal'.comp (hf.of_le hm)
  have hj : ((j : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hc : ∀ l : ℕ, ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ => Real.cos (((6 * (l + 1) : ℕ) : ℝ) * t) * sinP w t := fun l =>
    (contDiff_cosN _).mul (contDiff_sinP w)
  have hs : ∀ l : ℕ, ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ => Real.sin (((6 * (l + 1) : ℕ) : ℝ) * t) * sinP w t := fun l =>
    (contDiff_sinN _).mul (contDiff_sinP w)
  have hP : ContDiff ℝ (⊤ : ℕ∞) (polP w) := contDiff_polP w
  rw [show wt w = _ from funext (wt_eq w)]
  rw [iteratedDeriv_fun_add (contDiff_const.mul (hr hP hj)).contDiffAt
    (ContDiff.sum fun l _ => (contDiff_const.mul (hr (hc l) hj)).add (contDiff_const.mul (hr (hs l) hj))).contDiffAt,
    iteratedDeriv_fun_sum fun l _ => ((contDiff_const.mul (hr (hc l) hj)).add (contDiff_const.mul (hr (hs l) hj))).contDiffAt,
    iteratedDeriv_const_mul_field, iter_ofReal hP]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [iteratedDeriv_fun_add (contDiff_const.mul (hr (hc l) hj)).contDiffAt (contDiff_const.mul (hr (hs l) hj)).contDiffAt,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iter_ofReal (hc l), iter_ofReal (hs l)]
structure Apri (z : ℝ) (S P : ℕ → ℝ) : Prop where
  s0 : 1 ≤ S 0
  s1 : ∀ j < 7, ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * z * S (j - i) ≤ S (j + 1)
  p1 : ∀ j < 7, ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x ^ 2 + y ^ 2 ≤ 1 ∧
    3 * (∑ i ∈ Finset.range (j + 1 + 1), ((j + 1).choose i : ℝ) * 3 ^ i * S (j + 1 - i)) +
      ∑ i ∈ Finset.range j, ((j + 1).choose (i + 1 + 1) : ℝ) * 3 ^ (i + 1 + 1) * P (j + 1 - (i + 1 + 1)) ≤ 3 * (j + 1) * x * P j ∧
    3 * (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * 3 ^ i * S (j - i)) +
      ∑ i ∈ Finset.range j, (j.choose (i + 1) : ℝ) * 3 ^ (i + 1) * P (j - (i + 1)) ≤ y * P j
variable {w} {z : ℝ} {S P : ℕ → ℝ}
theorem Apri.sin_cos (h : Apri z S P) (hz : π * ‖w.k‖ ≤ z) (j : ℕ) (hj : j ≤ 7) :
    ∀ t : ℝ, |iteratedDeriv j (sinP w) t| ≤ S j ∧ |iteratedDeriv j (cosP w) t| ≤ S j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro t
    rcases j with _ | j
    · simp only [iteratedDeriv_zero]
      exact ⟨(Real.abs_sin_le_one _).trans h.s0, (Real.abs_cos_le_one _).trans h.s0⟩
    · have h1 : ∀ i ≤ j, |iteratedDeriv i (ph1 w) t| ≤ z := fun i _ => by
        rw [iter_ph1]
        exact (abs_ph1_le w _).trans hz
      rw [iteratedDeriv_succ', iteratedDeriv_succ', deriv_sinP, deriv_cosP]
      constructor
      · exact (abs_iter_mul_le (contDiff_ph1 w) (contDiff_cosP w) (fun _ => z) S j t h1 fun i hi =>
          (ih i (by omega) (by omega) t).2).trans (h.s1 j (by omega))
      · refine (abs_iter_mul_le (contDiff_ph1 w) (contDiff_sinP w).neg (fun _ => z) S j t h1 fun i hi => ?_).trans (h.s1 j (by omega))
        rw [iteratedDeriv_fun_neg, abs_neg]
        exact (ih i (by omega) (by omega) t).1
theorem polP_leibniz (w : WaveCoef) (n : ℕ) (t : ℝ) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * iteratedDeriv i (fun t : ℝ => Real.sin (3 * t)) t * iteratedDeriv (n - i) (polP w) t =
      3 * iteratedDeriv n (fun t : ℝ => Real.cos (3 * t) * sinP w t) t := by
  rw [← iteratedDeriv_fun_mul (contDiff_sinN 3).contDiffAt (contDiff_polP w).contDiffAt, ← iteratedDeriv_const_mul_field]
  congr 1
  funext x
  exact polP_mul w x
theorem exists_max {f : ℝ → ℝ} (hf : Continuous f) (hp : Function.Periodic f (2 * π)) :
    ∃ t₀ : ℝ, (∀ t : ℝ, |f t| ≤ |f t₀|) ∧ deriv f t₀ = 0 := by
  obtain ⟨t₀, -, h0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_isMaxOn ⟨0, by simp [Real.pi_pos.le]⟩ hf.abs.continuousOn
  have h1 : ∀ t : ℝ, |f t| ≤ |f t₀| := by
    intro t
    obtain ⟨y, hy, hty⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos t
    rw [hty]
    exact h0 (Set.Ico_subset_Icc_self hy)
  refine ⟨t₀, h1, ?_⟩
  rcases le_total 0 (f t₀) with h | h
  · refine IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun t => ?_)
    have := h1 t
    rw [abs_of_nonneg h] at this
    exact (le_abs_self _).trans this
  · refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun t => ?_)
    have := h1 t
    rw [abs_of_nonpos h] at this
    exact neg_le_neg_iff.1 ((neg_le_abs _).trans this)
theorem periodic_iter {f : ℝ → ℝ} {c : ℝ} (hp : Function.Periodic f c) (j : ℕ) : Function.Periodic (iteratedDeriv j f) c := by
  intro t
  have h : (fun x : ℝ => f (x + c)) = f := funext hp
  have h2 := congrFun (iteratedDeriv_comp_add_const j f c) t
  rw [h] at h2
  exact h2.symm
theorem periodic_polP (w : WaveCoef) : Function.Periodic (polP w) (2 * π) := by
  intro t
  have : e (t + 2 * π) = e t := by apply ext2 <;> simp
  rw [polP, polP, this]
theorem Apri.pol (h : Apri z S P) (hz : π * ‖w.k‖ ≤ z) (j : ℕ) (hj : j < 7) : ∀ t : ℝ, |iteratedDeriv j (polP w) t| ≤ P j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    obtain ⟨t₀, h1, h2⟩ := exists_max ((contDiff_polP w (m := (⊤ : ℕ∞))).continuous_iteratedDeriv j (by exact_mod_cast le_top))
      (periodic_iter (periodic_polP w) j)
    rw [← iteratedDeriv_succ] at h2
    intro t
    refine (h1 t).trans ?_
    obtain ⟨x, y, hx, hy, hxy, hX, hY⟩ := h.p1 j hj
    have hR : ∀ n ≤ 7, |iteratedDeriv n (fun t : ℝ => Real.cos (3 * t) * sinP w t) t₀| ≤
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * 3 ^ i * S (n - i) := fun n hn =>
      abs_iter_mul_le (contDiff_cosN 3) (contDiff_sinP w) (fun i => 3 ^ i) S n t₀ (fun i _ => abs_iter_cosN 3 (by norm_num) i t₀)
        fun i hi => (h.sin_cos hz i (hi.trans hn) t₀).1
    have key : |Real.cos (3 * t₀)| ≥ x ∨ |Real.sin (3 * t₀)| ≥ y := by
      by_contra hcon
      push Not at hcon
      have a1 := mul_self_lt_mul_self (abs_nonneg _) hcon.1
      have a2 := mul_self_lt_mul_self (abs_nonneg _) hcon.2
      rw [abs_mul_abs_self] at a1 a2
      nlinarith [Real.sin_sq_add_cos_sq (3 * t₀)]
    have hD : ∀ i : ℕ, |iteratedDeriv i (fun t : ℝ => Real.sin (3 * t)) t₀| ≤ 3 ^ i := fun i => abs_iter_sinN 3 (by norm_num) i t₀
    rcases key with hc | hs
    · have e1 := polP_leibniz w (j + 1) t₀
      rw [Finset.sum_range_succ', Finset.sum_range_succ'] at e1
      simp only [Nat.sub_zero, zero_add, Nat.add_sub_cancel, h2, mul_zero, add_zero, Nat.choose_one_right] at e1
      have e2 : iteratedDeriv 1 (fun t : ℝ => Real.sin (3 * t)) t₀ = 3 * Real.cos (3 * t₀) := by
        rw [iter_sinN]
        simp only [pow_one, Nat.cast_one, one_mul, Real.sin_add_pi_div_two]
      rw [e2] at e1
      set Z₁ := ∑ i ∈ Finset.range j, ((j + 1).choose (i + 1 + 1) : ℝ) * iteratedDeriv (i + 1 + 1) (fun t : ℝ => Real.sin (3 * t)) t₀ *
        iteratedDeriv (j + 1 - (i + 1 + 1)) (polP w) t₀ with hZ
      have hZ1 : |Z₁| ≤ ∑ i ∈ Finset.range j, ((j + 1).choose (i + 1 + 1) : ℝ) * 3 ^ (i + 1 + 1) * P (j + 1 - (i + 1 + 1)) := by
        rw [hZ]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        have hi' := Finset.mem_range.1 hi
        rw [abs_mul, abs_mul, Nat.abs_cast]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hD _) (Nat.cast_nonneg _)) (ih _ (by omega) (by omega) t₀) (abs_nonneg _) (by positivity)
      have e3 : ((j + 1 : ℕ) : ℝ) * (3 * Real.cos (3 * t₀)) * iteratedDeriv j (polP w) t₀ =
          3 * iteratedDeriv (j + 1) (fun t : ℝ => Real.cos (3 * t) * sinP w t) t₀ - Z₁ := by linarith
      have e4 : 3 * ((j : ℝ) + 1) * |Real.cos (3 * t₀)| * |iteratedDeriv j (polP w) t₀| ≤
          3 * (∑ i ∈ Finset.range (j + 1 + 1), ((j + 1).choose i : ℝ) * 3 ^ i * S (j + 1 - i)) +
            ∑ i ∈ Finset.range j, ((j + 1).choose (i + 1 + 1) : ℝ) * 3 ^ (i + 1 + 1) * P (j + 1 - (i + 1 + 1)) := by
        have e5 := congrArg abs e3
        rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at e5
        have e6 := abs_sub (3 * iteratedDeriv (j + 1) (fun t : ℝ => Real.cos (3 * t) * sinP w t) t₀) Z₁
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at e6
        have e7 := hR (j + 1) (by omega)
        push_cast at e5
        linarith
      have e8 : 3 * ((j : ℝ) + 1) * x * |iteratedDeriv j (polP w) t₀| ≤ 3 * ((j : ℝ) + 1) * |Real.cos (3 * t₀)| * |iteratedDeriv j (polP w) t₀| := by
        gcongr
      exact le_of_mul_le_mul_left ((e8.trans e4).trans hX) (by positivity)
    · have e1 := polP_leibniz w j t₀
      rw [Finset.sum_range_succ'] at e1
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero] at e1
      set Z₁ := ∑ i ∈ Finset.range j, (j.choose (i + 1) : ℝ) * iteratedDeriv (i + 1) (fun t : ℝ => Real.sin (3 * t)) t₀ *
        iteratedDeriv (j - (i + 1)) (polP w) t₀ with hZ
      have hZ1 : |Z₁| ≤ ∑ i ∈ Finset.range j, (j.choose (i + 1) : ℝ) * 3 ^ (i + 1) * P (j - (i + 1)) := by
        rw [hZ]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        have hi' := Finset.mem_range.1 hi
        rw [abs_mul, abs_mul, Nat.abs_cast]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hD _) (Nat.cast_nonneg _)) (ih _ (by omega) (by omega) t₀) (abs_nonneg _) (by positivity)
      have e3 : Real.sin (3 * t₀) * iteratedDeriv j (polP w) t₀ =
          3 * iteratedDeriv j (fun t : ℝ => Real.cos (3 * t) * sinP w t) t₀ - Z₁ := by linarith
      have e4 : |Real.sin (3 * t₀)| * |iteratedDeriv j (polP w) t₀| ≤ 3 * (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * 3 ^ i * S (j - i)) +
          ∑ i ∈ Finset.range j, (j.choose (i + 1) : ℝ) * 3 ^ (i + 1) * P (j - (i + 1)) := by
        have e5 := congrArg abs e3
        rw [abs_mul] at e5
        have e6 := abs_sub (3 * iteratedDeriv j (fun t : ℝ => Real.cos (3 * t) * sinP w t) t₀) Z₁
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at e6
        have e7 := hR j (by omega)
        linarith
      have e8 : y * |iteratedDeriv j (polP w) t₀| ≤ |Real.sin (3 * t₀)| * |iteratedDeriv j (polP w) t₀| := by gcongr
      exact le_of_mul_le_mul_left ((e8.trans e4).trans hY) hy
theorem Apri.wave (h : Apri z S P) (hz : π * ‖w.k‖ ≤ z) (j : ℕ) (hj : j < 7) (t : ℝ) :
    ‖iteratedDeriv j (wt w) t‖ ≤ ‖w.c‖ * P j + ∑ l ∈ Finset.range w.deg, (‖w.α l‖ + ‖w.β l‖) *
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ((6 * (l + 1) : ℕ) : ℝ) ^ i * S (j - i) := by
  rw [iter_W]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)))
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h.pol hz j hj t) (norm_nonneg _)
  · have hS : ∀ i ≤ j, |iteratedDeriv i (sinP w) t| ≤ S i := fun i hi => (h.sin_cos hz i (by omega) t).1
    have h1 := abs_iter_mul_le (contDiff_cosN ((6 * (l + 1) : ℕ) : ℝ)) (contDiff_sinP w) (fun i => ((6 * (l + 1) : ℕ) : ℝ) ^ i) S j t
      (fun i _ => abs_iter_cosN _ (Nat.cast_nonneg _) i t) hS
    have h2 := abs_iter_mul_le (contDiff_sinN ((6 * (l + 1) : ℕ) : ℝ)) (contDiff_sinP w) (fun i => ((6 * (l + 1) : ℕ) : ℝ) ^ i) S j t
      (fun i _ => abs_iter_sinN _ (Nat.cast_nonneg _) i t) hS
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
end
end E99Hoop.Sound.Bounds
end

section -- E99Hoop.Sound.Sides
open scoped EuclideanGeometry
open Real E99Hoop.PairCert
namespace E99Hoop.Sound
noncomputable section
theorem chord_eq_sideVal (ws : List WaveCoef) (O : R2d) (R ψ A : ℝ) {B : ℝ} (hB : |B| < π / 2) (hc : Real.cos B = R * Real.sin A) :
    tablePhi ws (O + R • e (ψ - A)) (O + R • e (ψ + A)) = sideVal ws (O + (R * Real.cos A) • e ψ) (ψ + π / 2) B := by
  rw [← tablePhi_eq_sideVal ws _ _ hB, hc]
  have hp1 : O + R • e (ψ - A) = O + (R * Real.cos A) • e ψ - (R * Real.sin A) • e (ψ + π / 2) := by
    apply ext2
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_sub, Real.cos_add_pi_div_two]
      ring
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_sub, Real.sin_add_pi_div_two]
      ring
  have hp2 : O + R • e (ψ + A) = O + (R * Real.cos A) • e ψ + (R * Real.sin A) • e (ψ + π / 2) := by
    apply ext2
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
  rw [hp1, hp2]
theorem circSum_sides (ws : List WaveCoef) (O : R2d) (ω α : ℝ) {A₁ A₂ A₃ B₁ B₂ B₃ : ℝ} (hs : A₁ + A₂ + A₃ = π)
    (h1 : |B₁| < π / 2) (h2 : |B₂| < π / 2) (h3 : |B₃| < π / 2) (c1 : Real.cos B₁ = circR α * Real.sin A₁)
    (c2 : Real.cos B₂ = circR α * Real.sin A₂) (c3 : Real.cos B₃ = circR α * Real.sin A₃) :
    circSum (tablePhi ws) O ω α A₁ A₃ =
      sideVal ws (O + (circR α * Real.cos A₃) • e (ω + A₃)) (ω + A₃ + π / 2) B₃ +
      sideVal ws (O + (circR α * Real.cos A₁) • e (ω + 2 * A₃ + A₁)) (ω + 2 * A₃ + A₁ + π / 2) B₁ +
      sideVal ws (O + (circR α * Real.cos A₂) • e (ω + 2 * A₃ + 2 * A₁ + A₂)) (ω + 2 * A₃ + 2 * A₁ + A₂ + π / 2) B₂ := by
  rw [← chord_eq_sideVal ws O _ _ _ h1 c1, ← chord_eq_sideVal ws O _ _ _ h2 c2, ← chord_eq_sideVal ws O _ _ _ h3 c3, circSum,
    show ω + A₃ - A₃ = ω by ring, show ω + A₃ + A₃ = ω + 2 * A₃ by ring, show ω + 2 * A₃ + A₁ - A₁ = ω + 2 * A₃ by ring,
    show ω + 2 * A₃ + A₁ + A₁ = ω + 2 * A₃ + 2 * A₁ by ring, show ω + 2 * A₃ + 2 * A₁ + A₂ - A₂ = ω + 2 * A₃ + 2 * A₁ by ring,
    show ω + 2 * A₃ + 2 * A₁ + A₂ + A₂ = ω + 2 * π by linarith, e_add_two_pi]
end
end E99Hoop.Sound
noncomputable section
theorem E99Hoop.AngleShape.side {α A₁ A₂ A₃ : ℝ} (h : AngleShape α A₁ A₂ A₃) :
    (1 / 2 ≤ circR α * Real.sin A₁ ∧ circR α * Real.sin A₁ ≤ 1) ∧ (1 / 2 ≤ circR α * Real.sin A₂ ∧ circR α * Real.sin A₂ ≤ 1) ∧
      1 / 2 ≤ circR α * Real.sin A₃ ∧ circR α * Real.sin A₃ ≤ 1 := by
  obtain ⟨-, -, hR, hR1, hRs, s1, s2, s3⟩ := h.basic
  have key : ∀ A : ℝ, Real.sin α ≤ Real.sin A → 1 / 2 ≤ circR α * Real.sin A ∧ circR α * Real.sin A ≤ 1 := by
    intro A hA
    constructor
    · have := mul_le_mul_of_nonneg_left hA hR.le
      linarith
    · have := mul_le_mul_of_nonneg_left (Real.sin_le_one A) hR.le
      linarith
  exact ⟨key _ s1, key _ s2, key _ s3⟩
end
namespace E99Hoop.Sound
noncomputable section
theorem arccos_side {c : ℝ} (h0 : 1 / 2 ≤ c) (h1 : c ≤ 1) :
    0 ≤ Real.arccos c ∧ Real.arccos c ≤ π / 3 ∧ |Real.arccos c| < π / 2 ∧ Real.cos (Real.arccos c) = c := by
  have h2 := Real.arccos_nonneg c
  have h3 : Real.arccos c ≤ π / 3 := by
    rw [← Real.arccos_cos (by positivity : 0 ≤ π / 3) (by linarith [Real.pi_pos]), Real.cos_pi_div_three]
    exact Real.arccos_le_arccos h0
  refine ⟨h2, h3, ?_, Real.cos_arccos (by linarith) h1⟩
  rw [abs_of_nonneg h2]
  linarith [Real.pi_pos]
end
end E99Hoop.Sound
noncomputable section
theorem E99Hoop.PairCert.Claim.mono {Φ : R2d → R2d → ℝ} {α A₁ A₂ m m' : ℝ} (h : Claim Φ α A₁ A₂ m) (hm : m' ≤ m) : Claim Φ α A₁ A₂ m' :=
  fun O ω => (h O ω).trans (by linarith)
end
namespace E99Hoop.Sound
noncomputable section
theorem excess_rot (α A₁ A₂ : ℝ) : excess α A₂ (π - A₁ - A₂) = excess α A₁ A₂ := by
  rw [excess, excess, show π - A₂ - (π - A₁ - A₂) = A₁ by ring]
  ring
end
end E99Hoop.Sound
noncomputable section
theorem E99Hoop.PairCert.Claim.rot {Φ : R2d → R2d → ℝ} {α A₁ A₂ m : ℝ} (h : Claim Φ α A₁ A₂ m) : Claim Φ α A₂ (π - A₁ - A₂) m := by
  intro O ω
  rw [E99Hoop.Sound.excess_rot]
  refine le_trans (le_of_eq ?_) (h O (ω - 2 * (π - A₁ - A₂)))
  have e1 : e (ω - 2 * (π - A₁ - A₂)) = e (ω + 2 * A₁ + 2 * A₂) := by
    rw [← e_add_two_pi]
    congr 1
    ring
  rw [circSum, circSum, show π - A₂ - (π - A₁ - A₂) = A₁ by ring, e1, show ω - 2 * (π - A₁ - A₂) + 2 * (π - A₁ - A₂) = ω by ring]
  ring
end
namespace E99Hoop.Sound
noncomputable section
theorem claimSymm_of_mirror {Φ : R2d → R2d → ℝ} (hodd : ∀ p q : R2d, Φ q p = -Φ p q) (σ : R2d → R2d) (κ : ℝ)
    (hσ : ∀ (O : R2d) (R θ : ℝ), σ (O + R • e θ) = σ O + R • e (κ - θ)) (hΦ : ∀ p q : R2d, Φ (σ p) (σ q) = -Φ p q) : ClaimSymm Φ := by
  intro α A₁ A₂ m h O ω
  have h1 := h (σ O) (κ - ω - 2 * (π - A₁ - A₂))
  have hx : excess α A₂ A₁ = excess α A₁ A₂ := by
    rw [excess, excess, show π - A₂ - A₁ = π - A₁ - A₂ by ring]
    ring
  rw [hx]
  refine le_trans (le_of_eq ?_) h1
  have e1 : e (κ - ω - 2 * (π - A₁ - A₂) + 2 * (π - A₁ - A₂) + 2 * A₁) = e (κ - (ω + 2 * (π - A₂ - A₁) + 2 * A₂)) := by
    rw [← e_add_two_pi (κ - (ω + 2 * (π - A₂ - A₁) + 2 * A₂))]
    congr 1
    ring
  rw [circSum, circSum, e1, show κ - ω - 2 * (π - A₁ - A₂) + 2 * (π - A₁ - A₂) = κ - ω by ring,
    show κ - ω - 2 * (π - A₁ - A₂) = κ - (ω + 2 * (π - A₂ - A₁)) by ring, ← hσ, ← hσ, ← hσ, hΦ, hΦ, hΦ, ← hodd, ← hodd, ← hodd]
  ring
theorem claimSymm_A : ClaimSymm phiA := by
  refine claimSymm_of_mirror (tablePhi_odd _) mirX 0 (fun O R θ => ?_) phiA_mirror
  rw [mirX_add, mirX_smul]
  congr 2
  apply ext2 <;> simp
theorem claimSymm_R : ClaimSymm phiR := by
  refine claimSymm_of_mirror (tablePhi_odd _) (fun v => -mirX v) π (fun O R θ => ?_) phiR_mirror
  change -mirX (O + R • e θ) = -mirX O + R • e (π - θ)
  rw [mirX_add, mirX_smul, neg_add, ← smul_neg]
  congr 2
  apply ext2 <;> simp [Real.cos_pi_sub, Real.sin_pi_sub]
theorem circR_thirty : circR (π / 6) = 1 := by rw [circR, Real.sin_pi_div_six]; norm_num
theorem circR_sixty : circR (π / 3) = 1 / √3 := by
  rw [circR, Real.sin_pi_div_three]
  field_simp
theorem claim_rhomb (ws : List WaveCoef) : Claim (tablePhi ws) (π / 6) (π / 6) (π / 6) 0 := by
  intro O ω
  have hx : excess (π / 6) (π / 6) (π / 6) = 0 := by
    rw [excess, circR_thirty, show π - π / 6 - π / 6 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_six, Real.sin_pi_div_three]
    ring
  rw [hx, sub_zero, circSum, circR_thirty, one_smul, one_smul, one_smul, show π - π / 6 - π / 6 = 2 * π / 3 by ring]
  have h := tablePhi_rhomb_triangle ws (O + e (ω + 2 * (2 * π / 3))) (ω + 2 * (2 * π / 3) + 2 * (π / 6) + π / 3)
  have k1 : O + e (ω + 2 * (2 * π / 3)) + e (ω + 2 * (2 * π / 3) + 2 * (π / 6) + π / 3) = O + e (ω + 2 * (2 * π / 3) + 2 * (π / 6)) := by
    have h1 := e_add_two_pi_div_three (ω + 2 * (2 * π / 3))
    rw [show ω + 2 * (2 * π / 3) + 2 * (π / 6) + π / 3 = ω + 2 * (2 * π / 3) + π / 3 + π / 3 by ring, h1,
      show ω + 2 * (2 * π / 3) + 2 * (π / 6) = ω + 2 * (2 * π / 3) + π / 3 by ring]
    abel
  have k2 : O + e (ω + 2 * (2 * π / 3) + 2 * (π / 6)) + e (ω + 2 * (2 * π / 3) + 2 * (π / 6) + π / 3 + π / 3) = O + e ω := by
    have h1 := e_add_two_pi_div_three (ω + 2 * (2 * π / 3) + 2 * (π / 6))
    have h2 : e (ω + 2 * (2 * π / 3) + 2 * (π / 6) + π / 3) = e ω := by
      rw [← e_add_two_pi ω]
      congr 1
      ring
    rw [h1, h2]
    abel
  rw [k1, k2] at h
  linarith
theorem claim_unit (ws : List WaveCoef) : Claim (tablePhi ws) (π / 3) (π / 3) (π / 3) 0 := by
  intro O ω
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h30 : √3 ≠ 0 := by positivity
  have hx : excess (π / 3) (π / 3) (π / 3) = 0 := by
    rw [excess, circR_sixty, show π - π / 3 - π / 3 = π / 3 by ring, Real.sin_pi_div_three, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    linear_combination (√3 / 12) * h3
  rw [hx, sub_zero, circSum, circR_sixty, show π - π / 3 - π / 3 = π / 3 by ring]
  have h := tablePhi_unit_triangle ws (O + (1 / √3) • e ω) (ω + 5 * π / 6)
  have k : ∀ θ : ℝ, (1 / √3) • e θ + e (θ + 5 * π / 6) = (1 / √3) • e (θ + 2 * (π / 3)) := by
    intro θ
    have c1 : Real.cos (5 * π / 6) = -(√3 / 2) := by
      rw [show 5 * π / 6 = π - π / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six]
    have s1 : Real.sin (5 * π / 6) = 1 / 2 := by rw [show 5 * π / 6 = π - π / 6 by ring, Real.sin_pi_sub, Real.sin_pi_div_six]
    have c2 : Real.cos (2 * (π / 3)) = -(1 / 2) := by
      rw [show 2 * (π / 3) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    have s2 : Real.sin (2 * (π / 3)) = √3 / 2 := by rw [show 2 * (π / 3) = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    have h4 : 1 / √3 = √3 / 3 := by
      rw [div_eq_div_iff h30 (by norm_num)]
      linarith
    rw [h4]
    apply ext2
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_add, c1, s1, c2, s2]
      linear_combination (Real.sin θ / 6) * h3
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_add, c1, s1, c2, s2]
      linear_combination (-Real.cos θ / 6) * h3
  have k1 : O + (1 / √3) • e ω + e (ω + 5 * π / 6) = O + (1 / √3) • e (ω + 2 * (π / 3)) := by rw [add_assoc, k]
  have k2 : O + (1 / √3) • e ω + e (ω + 5 * π / 6 + π / 3) = O + (1 / √3) • e (ω + 2 * (π / 3) + 2 * (π / 3)) := by
    have h5 := k (ω + 2 * (π / 3))
    have h6 := e_add_two_pi_div_three (ω + 5 * π / 6)
    have h7 : e (ω + 2 * (π / 3) + 5 * π / 6) = e (ω + 5 * π / 6 + π / 3) - e (ω + 5 * π / 6) := by
      rw [← h6]
      congr 1
      ring
    rw [← h5, ← k, h7]
    abel
  rw [k1, k2] at h
  linarith
end
end E99Hoop.Sound
end

section -- Erdos99Lean.FaceWalk
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
def IsSide (X : Finset R2d) (a b : R2d) : Prop :=
  a ∈ X ∧ b ∈ X ∧ a ≠ b ∧ ∀ c ∈ X, 0 ≤ Erdos99.det2 (b - a) (c - a)
def InConvexPosition (X : Finset R2d) : Prop :=
  ∀ x ∈ X, x ∈ Set.extremePoints ℝ (convexHull ℝ (X : Set R2d))
noncomputable def polySucc (X : Finset R2d) (a : R2d) : R2d :=
  if h : ∃ b, IsSide X a b then h.choose else a
theorem hullVertices_eq {X : Finset R2d} (hX : InConvexPosition X) : Erdos99.hullVertices X = X :=
  Finset.filter_true_of_mem hX
theorem isSide_iff_ccw {X : Finset R2d} (hX : InConvexPosition X) (a b : R2d) :
    IsSide X a b ↔ Erdos99.IsCcwHullSide X a b := by
  unfold IsSide Erdos99.IsCcwHullSide
  rw [hullVertices_eq hX]
theorem IsSide.succ_unique {X : Finset R2d} (hX : InConvexPosition X) {a b b' : R2d}
    (h : IsSide X a b) (h' : IsSide X a b') : b = b' :=
  ((isSide_iff_ccw hX a b).1 h).succ_unique ((isSide_iff_ccw hX a b').1 h')
theorem IsSide.pred_unique {X : Finset R2d} (hX : InConvexPosition X) {a a' b : R2d}
    (h : IsSide X a b) (h' : IsSide X a' b) : a = a' :=
  ((isSide_iff_ccw hX a b).1 h).pred_unique ((isSide_iff_ccw hX a' b).1 h')
theorem exists_isSide {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) (v : R2d)
    (hv : v ∈ X) : ∃ w, IsSide X v w := by
  have hhv := hullVertices_eq hX
  have hc := Erdos99.card_ccwHullSides (X := X) (by rw [hhv]; exact h3)
  have hinj : Set.InjOn Prod.fst (Erdos99.ccwHullSides X : Set (R2d × R2d)) := by
    intro p hp q hq h
    have hp' := Erdos99.mem_ccwHullSides.1 (Finset.mem_coe.1 hp)
    have hq' := Erdos99.mem_ccwHullSides.1 (Finset.mem_coe.1 hq)
    rw [← h] at hq'
    exact Prod.ext h (hp'.succ_unique hq')
  have himg : (Erdos99.ccwHullSides X).image Prod.fst = X := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
      exact Erdos99.mem_of_mem_hullVertices (Erdos99.mem_ccwHullSides.1 hp).1
    · exact le_of_eq (by rw [Finset.card_image_of_injOn hinj, hc, hhv])
  rw [← himg] at hv
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
  exact ⟨p.2, (isSide_iff_ccw hX _ _).2 (Erdos99.mem_ccwHullSides.1 hp)⟩
theorem isSide_polySucc {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {v : R2d}
    (hv : v ∈ X) : IsSide X v (polySucc X v) := by
  have h := exists_isSide hX h3 v hv
  unfold polySucc
  rw [dif_pos h]
  exact h.choose_spec
theorem polySucc_mem {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {v : R2d}
    (hv : v ∈ X) : polySucc X v ∈ X :=
  (isSide_polySucc hX h3 hv).2.1
theorem polySucc_injOn {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {u w : R2d}
    (hu : u ∈ X) (hw : w ∈ X) (h : polySucc X u = polySucc X w) : u = w := by
  have h1 := isSide_polySucc hX h3 hu
  have h2 := isSide_polySucc hX h3 hw
  rw [h] at h1
  exact h1.pred_unique hX h2
theorem polySucc_iterate_mem {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card)
    {v : R2d} (hv : v ∈ X) (i : ℕ) : (polySucc X)^[i] v ∈ X := by
  induction i with
  | zero => exact hv
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact polySucc_mem hX h3 ih
theorem iterate_cancel {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) (i : ℕ) :
    ∀ {u w : R2d}, u ∈ X → w ∈ X → (polySucc X)^[i] u = (polySucc X)^[i] w → u = w := by
  induction i with
  | zero => exact fun _ _ h => h
  | succ i ih =>
    intro u w hu hw h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    exact polySucc_injOn hX h3 hu hw (ih (polySucc_mem hX h3 hu) (polySucc_mem hX h3 hw) h)
theorem polySucc_periodic {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {v : R2d}
    (hv : v ∈ X) : v ∈ Function.periodicPts (polySucc X) := by
  have hmaps : Set.MapsTo (fun i => (polySucc X)^[i] v) (Finset.range (X.card + 1) : Set ℕ)
      (X : Set R2d) := fun ⦃i⦄ _ => Finset.mem_coe.2 (polySucc_iterate_mem hX h3 hv i)
  obtain ⟨i, -, j, -, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [Finset.card_range]; omega) hmaps
  have heq' : (polySucc X)^[i] v = (polySucc X)^[j] v := heq
  have key : ∀ a b : ℕ, a < b → (polySucc X)^[a] v = (polySucc X)^[b] v →
      v ∈ Function.periodicPts (polySucc X) := by
    intro a b hab h
    refine Function.mk_mem_periodicPts (n := b - a) (by omega) ?_
    have e : (polySucc X)^[b] v = (polySucc X)^[a] ((polySucc X)^[b - a] v) := by
      rw [← Function.iterate_add_apply]
      congr 1
      omega
    rw [e] at h
    exact (iterate_cancel hX h3 a hv (polySucc_iterate_mem hX h3 hv _) h).symm
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h heq'
  · exact key j i h heq'.symm
theorem det2_pos_of_isSide {X : Finset R2d} (hX : InConvexPosition X) {a b c : R2d}
    (hab : IsSide X a b) (hc : c ∈ X) (hca : c ≠ a) (hcb : c ≠ b) :
    0 < Erdos99.det2 (b - a) (c - a) := by
  rcases (hab.2.2.2 c hc).lt_or_eq with h | h
  · exact h
  · exfalso
    have hhv := hullVertices_eq hX
    exact Erdos99.hullVertices_not_collinear (X := X) (by rw [hhv]; exact hab.1)
      (by rw [hhv]; exact hab.2.1) (by rw [hhv]; exact hc) hab.2.2.1 (Ne.symm hca) (Ne.symm hcb)
      h.symm
theorem not_isSide_both {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {a b : R2d}
    (hab : IsSide X a b) (hba : IsSide X b a) : False := by
  obtain ⟨c, hc, hca, hcb⟩ : ∃ c ∈ X, c ≠ a ∧ c ≠ b := by
    by_contra hno
    push Not at hno
    have hsub : X ⊆ {a, b} := by
      intro c hc
      by_cases h : c = a
      · rw [h]
        exact Finset.mem_insert_self _ _
      · rw [hno c hc h]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have h1 := Finset.card_le_card hsub
    have h2 : ({a, b} : Finset R2d).card ≤ 2 := Finset.card_le_two
    omega
  have h1 := det2_pos_of_isSide hX hab hc hca hcb
  have h2 := hba.2.2.2 c hc
  have e : Erdos99.det2 (a - b) (c - b) = - Erdos99.det2 (b - a) (c - a) := by
    unfold Erdos99.det2
    simp only [PiLp.sub_apply]
    ring
  linarith
theorem det2_cramer (u w x : R2d) :
    Erdos99.det2 u w • x = Erdos99.det2 x w • u + Erdos99.det2 u x • w := by
  rw [Erdos99.plane_ext_iff]
  unfold Erdos99.det2
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor <;> ring
theorem polySucc_cycle {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {y z : R2d}
    (hy : y ∈ X) (hz : z ∈ X) : ∃ i, (polySucc X)^[i] y = z := by
  by_contra hno
  push Not at hno
  set f := polySucc X
  set O : Finset R2d := X.filter (fun w => ∃ i, f^[i] y = w)
  have hOX : O ⊆ X := Finset.filter_subset _ _
  have hyO : y ∈ O := Finset.mem_filter.2 ⟨hy, 0, rfl⟩
  have hzO : z ∉ convexHull ℝ (O : Set R2d) := by
    intro hzc
    have hext : z ∈ Set.extremePoints ℝ (convexHull ℝ (O : Set R2d)) :=
      inter_extremePoints_subset_extremePoints_of_subset
        (convexHull_mono (Finset.coe_subset.2 hOX)) ⟨hzc, hX z hz⟩
    obtain ⟨-, i, hi⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 (extremePoints_convexHull_subset hext))
    exact hno i hi
  obtain ⟨g, u, hgO, hgz⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (O.finite_toSet.isClosed_convexHull ℝ) hzO
  obtain ⟨a, haO, hamax⟩ := O.exists_max_image (fun x => g x) ⟨y, hyO⟩
  obtain ⟨haX, i, hi⟩ := Finset.mem_filter.1 haO
  have hfaO : f a ∈ O := by
    refine Finset.mem_filter.2 ⟨polySucc_mem hX h3 haX, i + 1, ?_⟩
    rw [Function.iterate_succ_apply', hi]
  have hm0 : 0 < Function.minimalPeriod f a :=
    Function.minimalPeriod_pos_of_mem_periodicPts (polySucc_periodic hX h3 haX)
  have hpa : f (f^[Function.minimalPeriod f a - 1] a) = a :=
    calc f (f^[Function.minimalPeriod f a - 1] a)
        = f^[Function.minimalPeriod f a - 1 + 1] a :=
          (Function.iterate_succ_apply' f (Function.minimalPeriod f a - 1) a).symm
      _ = f^[Function.minimalPeriod f a] a := by
          congr 1
          omega
      _ = a := Function.iterate_minimalPeriod
  set p := f^[Function.minimalPeriod f a - 1] a
  have hpX : p ∈ X := polySucc_iterate_mem hX h3 haX _
  have hpO : p ∈ O := by
    refine Finset.mem_filter.2 ⟨hpX, (Function.minimalPeriod f a - 1) + i, ?_⟩
    rw [Function.iterate_add_apply, hi]
  have hs1 : IsSide X a (f a) := isSide_polySucc hX h3 haX
  have hs2 : IsSide X p a := by
    have h : IsSide X p (f p) := isSide_polySucc hX h3 hpX
    rwa [hpa] at h
  have hpfa : p ≠ f a := by
    intro h
    rw [h] at hs2
    exact not_isSide_both hX h3 hs1 hs2
  have h1 : 0 ≤ Erdos99.det2 (f a - a) (z - a) := hs1.2.2.2 z hz
  have h2 : 0 ≤ Erdos99.det2 (a - p) (z - p) := hs2.2.2.2 z hz
  have h3' : 0 < Erdos99.det2 (f a - a) (p - a) := det2_pos_of_isSide hX hs1 hpX hs2.2.2.1 hpfa
  have e2 : Erdos99.det2 (a - p) (z - p) = Erdos99.det2 (z - a) (p - a) := by
    unfold Erdos99.det2
    simp only [PiLp.sub_apply]
    ring
  have hg : Erdos99.det2 (f a - a) (p - a) * (g z - g a) =
      Erdos99.det2 (z - a) (p - a) * (g (f a) - g a) +
        Erdos99.det2 (f a - a) (z - a) * (g p - g a) := by
    have h := congrArg (fun v => g v) (det2_cramer (f a - a) (p - a) (z - a))
    simp only [map_add, map_smul, map_sub, smul_eq_mul] at h
    linarith
  have ha1 : g (f a) ≤ g a := hamax _ hfaO
  have ha2 : g p ≤ g a := hamax _ hpO
  have hgau : g a < u := hgO a (subset_convexHull ℝ _ (Finset.mem_coe.2 haO))
  have hα : 0 ≤ Erdos99.det2 (z - a) (p - a) := h2.trans_eq e2
  nlinarith [mul_nonneg hα (sub_nonneg.2 ha1), mul_nonneg h1 (sub_nonneg.2 ha2),
    mul_pos h3' (sub_pos.2 (hgau.trans hgz))]
theorem polySucc_minimalPeriod {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card)
    {y : R2d} (hy : y ∈ X) : Function.minimalPeriod (polySucc X) y = X.card := by
  have hm0 : 0 < Function.minimalPeriod (polySucc X) y :=
    Function.minimalPeriod_pos_of_mem_periodicPts (polySucc_periodic hX h3 hy)
  apply le_antisymm
  · have hmaps : Set.MapsTo (fun i => (polySucc X)^[i] y)
        (Finset.range (Function.minimalPeriod (polySucc X) y) : Set ℕ) (X : Set R2d) :=
      fun ⦃i⦄ _ => Finset.mem_coe.2 (polySucc_iterate_mem hX h3 hy i)
    have hinj : Set.InjOn (fun i => (polySucc X)^[i] y)
        (Finset.range (Function.minimalPeriod (polySucc X) y) : Set ℕ) := by
      intro i hi j hj h
      exact Function.iterate_injOn_Iio_minimalPeriod
        (Finset.mem_range.1 (Finset.mem_coe.1 hi)) (Finset.mem_range.1 (Finset.mem_coe.1 hj)) h
    have h := Finset.card_le_card_of_injOn _ hmaps hinj
    rwa [Finset.card_range] at h
  · have hsub : X ⊆ (Finset.range (Function.minimalPeriod (polySucc X) y)).image
        (fun i => (polySucc X)^[i] y) := by
      intro z hz
      obtain ⟨i, hi⟩ := polySucc_cycle hX h3 hy hz
      refine Finset.mem_image.2 ⟨i % Function.minimalPeriod (polySucc X) y,
        Finset.mem_range.2 (Nat.mod_lt _ hm0), ?_⟩
      rw [Function.iterate_mod_minimalPeriod_eq]
      exact hi
    calc X.card ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_image_le
      _ = _ := Finset.card_range _
theorem iterate_card {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {y : R2d}
    (hy : y ∈ X) : (polySucc X)^[X.card] y = y := by
  rw [← polySucc_minimalPeriod hX h3 hy]
  exact Function.iterate_minimalPeriod
theorem dist_iterate_le {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card)
    (hunit : ∀ a b, IsSide X a b → dist a b = 1) {v : R2d} (hv : v ∈ X) (i n : ℕ) :
    dist ((polySucc X)^[i] v) ((polySucc X)^[i + n] v) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem := polySucc_iterate_mem hX h3 hv (i + n)
    have hstep : dist ((polySucc X)^[i + n] v) ((polySucc X)^[i + (n + 1)] v) = 1 := by
      rw [show i + (n + 1) = (i + n) + 1 by omega, Function.iterate_succ_apply']
      exact hunit _ _ (isSide_polySucc hX h3 hmem)
    have htri := dist_triangle ((polySucc X)^[i] v) ((polySucc X)^[i + n] v)
      ((polySucc X)^[i + (n + 1)] v)
    push_cast
    linarith
theorem dist_walk_le {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card)
    (hunit : ∀ a b, IsSide X a b → dist a b = 1) {v : R2d} (hv : v ∈ X) (j l : ℕ)
    (hl : l ≤ 2 * j) : dist ((polySucc X)^[l] v) ((polySucc X)^[j] v) ≤ j := by
  rcases le_total l j with h | h
  · have hd := dist_iterate_le hX h3 hunit hv l (j - l)
    rw [show l + (j - l) = j by omega] at hd
    have hc : ((j - l : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j l
    linarith
  · have hd := dist_iterate_le hX h3 hunit hv j (l - j)
    rw [show j + (l - j) = l by omega, dist_comm] at hd
    have hc : ((l - j : ℕ) : ℝ) ≤ j := by exact_mod_cast (show l - j ≤ j by omega)
    linarith
theorem walk_sides {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card)
    (hunit : ∀ a b, IsSide X a b → dist a b = 1) {y : R2d} (hy : y ∈ X) (j : ℕ)
    (hj : 2 * j ≤ X.card) :
    ∃ W : Finset (Sym2 R2d), W.card = 2 * j ∧
      ∀ e ∈ W, ∃ a b, e = s(a, b) ∧ IsSide X a b ∧ dist a y ≤ j ∧ dist b y ≤ j := by
  set f := polySucc X with hf
  set y' := f^[X.card - j] y with hy'def
  have hy' : y' ∈ X := polySucc_iterate_mem hX h3 hy _
  have hyy : f^[j] y' = y := by
    rw [hy'def, ← Function.iterate_add_apply, show j + (X.card - j) = X.card by omega]
    exact iterate_card hX h3 hy
  have hmp := polySucc_minimalPeriod hX h3 hy'
  refine ⟨(Finset.range (2 * j)).image (fun i => s(f^[i] y', f^[i + 1] y')), ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi m hm h
    have hi' : i < X.card := by
      have := Finset.mem_range.1 (Finset.mem_coe.1 hi)
      omega
    have hm' : m < X.card := by
      have := Finset.mem_range.1 (Finset.mem_coe.1 hm)
      omega
    rcases Sym2.eq_iff.1 h with ⟨e1, -⟩ | ⟨e1, e2⟩
    · have hi'' : i ∈ Set.Iio (Function.minimalPeriod f y') := by
        rw [Set.mem_Iio, hmp]
        exact hi'
      have hm'' : m ∈ Set.Iio (Function.minimalPeriod f y') := by
        rw [Set.mem_Iio, hmp]
        exact hm'
      exact Function.iterate_injOn_Iio_minimalPeriod hi'' hm'' e1
    · exfalso
      have hu : f^[m] y' ∈ X := polySucc_iterate_mem hX h3 hy' m
      have hfu : f^[i] y' = f (f^[m] y') :=
        calc f^[i] y' = f^[m + 1] y' := e1
          _ = f (f^[m] y') := Function.iterate_succ_apply' f m y'
      have hffu : f (f (f^[m] y')) = f^[m] y' :=
        calc f (f (f^[m] y')) = f (f^[i] y') := by rw [hfu]
          _ = f^[i + 1] y' := (Function.iterate_succ_apply' f i y').symm
          _ = f^[m] y' := e2
      have hs1 := isSide_polySucc hX h3 hu
      have hs2 := isSide_polySucc hX h3 (polySucc_mem hX h3 hu)
      rw [← hf, hffu] at hs2
      exact not_isSide_both hX h3 hs1 hs2
  · intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
    have hi' := Finset.mem_range.1 hi
    refine ⟨f^[i] y', f^[i + 1] y', rfl, ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply']
      exact isSide_polySucc hX h3 (polySucc_iterate_mem hX h3 hy' i)
    · rw [← hyy]
      exact dist_walk_le hX h3 hunit hy' j i (by omega)
    · rw [← hyy]
      exact dist_walk_le hX h3 hunit hy' j (i + 1) (by omega)
theorem two_mul_dist_le_card {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card)
    (hunit : ∀ a b, IsSide X a b → dist a b = 1) {y z : R2d} (hy : y ∈ X) (hz : z ∈ X) :
    2 * dist z y ≤ X.card := by
  obtain ⟨i, hi⟩ := polySucc_cycle hX h3 hy hz
  have hmp := polySucc_minimalPeriod hX h3 hy
  have hk0 : 0 < X.card := by omega
  have hi' : (polySucc X)^[i % X.card] y = z := by
    rw [← hmp, Function.iterate_mod_minimalPeriod_eq]
    exact hi
  have hlt : i % X.card < X.card := Nat.mod_lt _ hk0
  have d1 := dist_iterate_le hX h3 hunit hy 0 (i % X.card)
  rw [zero_add, Function.iterate_zero_apply, hi'] at d1
  have d2 := dist_iterate_le hX h3 hunit hy (i % X.card) (X.card - i % X.card)
  rw [show i % X.card + (X.card - i % X.card) = X.card by omega, iterate_card hX h3 hy, hi'] at d2
  rw [Nat.cast_sub hlt.le] at d2
  rw [dist_comm] at d1
  linarith
theorem exists_two_sides_at {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card)
    {y : R2d} (hy : y ∈ X) : ∃ a b, IsSide X y a ∧ IsSide X b y ∧ a ≠ b := by
  have hm0 : 0 < Function.minimalPeriod (polySucc X) y :=
    Function.minimalPeriod_pos_of_mem_periodicPts (polySucc_periodic hX h3 hy)
  have hpa : polySucc X ((polySucc X)^[Function.minimalPeriod (polySucc X) y - 1] y) = y :=
    calc polySucc X ((polySucc X)^[Function.minimalPeriod (polySucc X) y - 1] y)
        = (polySucc X)^[Function.minimalPeriod (polySucc X) y - 1 + 1] y :=
          (Function.iterate_succ_apply' (polySucc X) _ y).symm
      _ = (polySucc X)^[Function.minimalPeriod (polySucc X) y] y := by
          congr 1
          omega
      _ = y := Function.iterate_minimalPeriod
  have hb := isSide_polySucc hX h3 (polySucc_iterate_mem hX h3 hy
    (Function.minimalPeriod (polySucc X) y - 1))
  rw [hpa] at hb
  refine ⟨polySucc X y, _, isSide_polySucc hX h3 hy, hb, fun h => ?_⟩
  rw [← h] at hb
  exact not_isSide_both hX h3 (isSide_polySucc hX h3 hy) hb
noncomputable def cornersR (P : Finset ℂ) : Finset R2d := P.image Erdos99.toC.symm
theorem mem_cornersR (P : Finset ℂ) (x : R2d) : x ∈ cornersR P ↔ Erdos99.toC x ∈ P := by
  unfold cornersR
  rw [Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hz
  · intro h
    exact ⟨Erdos99.toC x, h, LinearIsometryEquiv.symm_apply_apply _ x⟩
theorem card_cornersR (P : Finset ℂ) : (cornersR P).card = P.card :=
  Finset.card_image_of_injective _ Erdos99.toC.symm.injective
theorem IsFacePolygon.cornersR_subset_core {A : Finset R2d} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) : cornersR P ⊆ core A := by
  intro x hx
  have h := hP.1 ((mem_cornersR P x).1 hx)
  rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply] at h
  exact h
theorem IsFacePolygon.inConvexPosition {A : Finset R2d} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) : InConvexPosition (cornersR P) := by
  intro x hx
  have hc : Erdos99.cVerts (cornersR P) = P := Erdos99.cVerts_image_symm P
  have h := Erdos99.mem_hullVertices_of_isHV hx
    (by rw [hc]; exact hP.2.1 _ ((mem_cornersR P x).1 hx))
  exact (Finset.mem_filter.1 h).2
theorem isSide_iff_isCSide (P : Finset ℂ) (v w : R2d) :
    IsSide (cornersR P) v w ↔ Erdos99.IsCSide P (Erdos99.toC v) (Erdos99.toC w) := by
  unfold IsSide Erdos99.IsCSide
  rw [mem_cornersR, mem_cornersR]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hn : 0 < Complex.normSq (Erdos99.toC w - Erdos99.toC v) :=
      Complex.normSq_pos.2 (sub_ne_zero.2 (fun h => h3 (Erdos99.toC.injective h).symm))
    refine ⟨h1, h2, fun h => h3 (Erdos99.toC.injective h), fun c hc => ?_⟩
    have hc' : Erdos99.toC.symm c ∈ cornersR P := by
      rw [mem_cornersR, LinearIsometryEquiv.apply_symm_apply]
      exact hc
    have h5 := Erdos99.im_wc_toC v w (Erdos99.toC.symm c)
    rw [LinearIsometryEquiv.apply_symm_apply] at h5
    rw [h5]
    exact div_nonneg (h4 _ hc') hn.le
  · rintro ⟨h1, h2, h3, h4⟩
    have hn : 0 < Complex.normSq (Erdos99.toC w - Erdos99.toC v) :=
      Complex.normSq_pos.2 (sub_ne_zero.2 (Ne.symm h3))
    refine ⟨h1, h2, fun h => h3 (by rw [h]), fun y hy => ?_⟩
    have h5 := h4 _ ((mem_cornersR P y).1 hy)
    rw [Erdos99.im_wc_toC] at h5
    exact (div_nonneg_iff.1 h5).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 hn))
theorem mk_mem_cSides_of_isSide {P : Finset ℂ} {v w : R2d} (h : IsSide (cornersR P) v w) :
    s(Erdos99.toC v, Erdos99.toC w) ∈ Erdos99.cSides P := by
  have hs := (isSide_iff_isCSide P v w).1 h
  exact Finset.mem_image.2 ⟨(Erdos99.toC v, Erdos99.toC w),
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hs.1, hs.2.1⟩, hs⟩, rfl⟩
theorem IsFacePolygon.isSide_unit {A : Finset R2d} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (v w : R2d) (h : IsSide (cornersR P) v w) : dist v w = 1 := by
  have h1 := (hP.side_unit _ _ (mk_mem_cSides_of_isSide h)).2.2.2
  rwa [Erdos99.dist_toC] at h1
theorem IsFacePolygon.three_le_card {A : Finset R2d} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) :
    3 ≤ (cornersR P).card := by
  rw [card_cornersR]
  have := hP.four_le_card hsep htf hF hb
  omega
theorem IsFacePolygon.walk_sidesIn {A : Finset R2d} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F)
    {y : R2d} (hy : Erdos99.toC y ∈ P) (j : ℕ) (hj : 2 * j ≤ P.card) (S : Finset R2d)
    (hS : ∀ x ∈ core A, dist x y ≤ j → x ∈ S) :
    2 * j ≤ (sidesIn P S).card := by
  have hX := hP.inConvexPosition
  have h3 := hP.three_le_card hsep htf hF hb
  have hunit : ∀ a b, IsSide (cornersR P) a b → dist a b = 1 := hP.isSide_unit
  have hyX : y ∈ cornersR P := (mem_cornersR P y).2 hy
  obtain ⟨W, hWc, hW⟩ := walk_sides hX h3 hunit hyX j (by rw [card_cornersR]; exact hj)
  have hsub : W.image (Sym2.map Erdos99.toC) ⊆ sidesIn P S := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
    obtain ⟨a, b, rfl, hab, hay, hby⟩ := hW e' he'
    rw [Sym2.map_mk]
    unfold sidesIn
    refine Finset.mem_filter.2 ⟨mk_mem_cSides_of_isSide hab, fun z hz => ?_⟩
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · rw [LinearIsometryEquiv.symm_apply_apply]
      exact hS a (hP.cornersR_subset_core hab.1) hay
    · rw [LinearIsometryEquiv.symm_apply_apply]
      exact hS b (hP.cornersR_subset_core hab.2.1) hby
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (Sym2.map.injective Erdos99.toC.injective), hWc] at hc
  exact hc
theorem IsFacePolygon.two_mul_dist_le_card {A : Finset R2d} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F)
    {y z : R2d} (hy : Erdos99.toC y ∈ P) (hz : Erdos99.toC z ∈ P) :
    2 * dist z y ≤ P.card := by
  rw [← card_cornersR]
  exact Erdos99Lean.two_mul_dist_le_card hP.inConvexPosition
    (hP.three_le_card hsep htf hF hb) hP.isSide_unit ((mem_cornersR P y).2 hy)
    ((mem_cornersR P z).2 hz)
theorem IsNormalForm.exists_corners {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) :
    ∃ X : Finset R2d, X ⊆ core A ∧ InConvexPosition X ∧ 4 ≤ X.card ∧
      F = interior (convexHull ℝ (Erdos99.toC '' (X : Set R2d))) ∧
      (EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) F).card = X.card ∧
      (∀ a b, IsSide X a b → s(a, b) ∈ unitEdges A) ∧
      ∀ y ∈ X, ∃ a b, IsSide X y a ∧ IsSide X b y ∧ a ≠ b := by
  obtain ⟨P, hP⟩ := hA.exists_facePolygon hsep hF hb
  have himg : Erdos99.toC '' ((cornersR P : Finset R2d) : Set R2d) = (P : Set ℂ) := by
    unfold cornersR
    rw [Finset.coe_image, Set.image_image]
    simp only [LinearIsometryEquiv.apply_symm_apply, Set.image_id']
  have h3 := hP.three_le_card hsep htf hF hb
  refine ⟨cornersR P, hP.cornersR_subset_core, hP.inConvexPosition, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_cornersR]
    exact hP.four_le_card hsep htf hF hb
  · rw [himg]
    exact hP.2.2.1
  · rw [card_cornersR]
    exact hP.card_bdryEdges hF
  · intro a b hab
    rw [mk_mem_unitEdges]
    exact ⟨core_subset A (hP.cornersR_subset_core hab.1),
      core_subset A (hP.cornersR_subset_core hab.2.1), hP.isSide_unit a b hab⟩
  · intro y hy
    exact exists_two_sides_at hP.inConvexPosition h3 hy
end Erdos99Lean
end
