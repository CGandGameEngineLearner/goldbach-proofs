import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.LinearCombination

namespace Wall
noncomputable section

theorem imaginary_sum (u v : ℂ) : (u+v).im = u.im + v.im := map_add Complex.imLm u v

def W (a x y : ℝ) : ℝ := (a*x*Real.sinh x/(Real.cosh x-Real.cos y)-
 Real.log (2*(Real.cosh x-Real.cos y))+(1-a)*|x|)/2

def distinct {n : ℕ} (x y : Fin n → ℝ) : Prop :=
  ∀ i j, i ≠ j → x i ≠ x j ∨ Real.cos (y i-y j) ≠ 1

def E (a : ℝ) {n : ℕ} (x y : Fin n → ℝ) :=
  ∑ i, ∑ j, if i = j then (0:ℝ) else W a (x i-x j) (y i-y j)

def circle {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  ∏ i, ∏ j, if i = j then (1:ℝ) else ‖(1:ℂ) - Complex.exp ((↑(y i - y j) : ℂ) * Complex.I)‖

end
end Wall

namespace Wall
noncomputable section
open Finset Complex Filter Topology

def atom (x y : ℝ) (z : ℂ) : ℂ :=
  1 - Complex.exp (- (↑|x| : ℂ) * z + (y:ℂ) * I)

def slope (x y : ℝ) (z : ℂ) : ℂ := (↑|x| : ℂ) * ((atom x y z)⁻¹ - 1)

theorem atom_diff (x y : ℝ) : Differentiable ℂ (atom x y) := by
  unfold atom
  fun_prop

theorem atom_pos {x y : ℝ} (hd : x ≠ 0 ∨ Real.cos y ≠ 1)
    {z : ℂ} (hz : 0 < z.re) : 0 < (atom x y z).re := by
  unfold atom
  rw [sub_re, one_re, sub_pos]
  by_cases hx : x = 0
  · have hy := lt_of_le_of_ne (Real.cos_le_one y) (hd.resolve_left (not_not.mpr hx))
    simpa [hx, Complex.exp_re] using hy
  · apply lt_of_le_of_lt (Complex.re_le_norm _)
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    simpa using mul_neg_of_neg_of_pos (neg_neg_of_pos (abs_pos.mpr hx)) hz

theorem atom_ne {x y : ℝ} (hd : x ≠ 0 ∨ Real.cos y ≠ 1)
    {z : ℂ} (hz : 0 < z.re) : atom x y z ≠ 0 := by
  intro h
  have := atom_pos hd hz
  rw [h, zero_re] at this
  exact lt_irrefl _ this

theorem log_atom_deriv {x y : ℝ} (hd : x ≠ 0 ∨ Real.cos y ≠ 1)
    {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun t => Complex.log (atom x y t)) (slope x y z) z := by
  have h : HasDerivAt (atom x y) ((↑|x| : ℂ) * (1 - atom x y z)) z := by
    have h' := ((((hasDerivAt_id' z).const_mul (-(↑|x| : ℂ))).add_const
      ((y:ℂ) * I)).cexp.const_sub (1:ℂ))
    unfold atom
    convert h' using 1
    ring
  convert h.clog (Complex.mem_slitPlane_iff.mpr (Or.inl (atom_pos hd hz))) using 1
  unfold slope
  field_simp [atom_ne hd hz]

lemma atom_sq (x y : ℝ) :
    ‖atom x y 1‖^2 = Real.exp (-|x|) * (2 * (Real.cosh x - Real.cos y)) := by
  unfold atom
  rw [Complex.sq_norm, normSq_sub, Complex.normSq_one, one_mul, Complex.conj_re,
    Complex.normSq_eq_norm_sq, Complex.norm_exp, Complex.exp_re]
  simp only [mul_one, add_re, neg_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero,
    imaginary_sum, neg_im, mul_I_im, zero_add]
  rw [← Real.cosh_abs, Real.cosh_eq]
  have h : Real.exp (-|x|) * Real.exp |x| = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination -h

lemma atom_re (x y : ℝ) :
    (atom x y 1).re = Real.exp (-|x|) * (Real.cosh x - Real.cos y + Real.sinh |x|) := by
  unfold atom
  rw [sub_re, one_re, Complex.exp_re]
  simp only [mul_one, add_re, neg_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero,
    imaginary_sum, neg_im, mul_I_im, zero_add]
  rw [← Real.cosh_abs]
  have h : Real.exp (-|x|) * (Real.cosh |x| + Real.sinh |x|) = 1 := by
    rw [Real.cosh_add_sinh, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination -h

lemma slope_re {x y : ℝ} (hd : x ≠ 0 ∨ Real.cos y ≠ 1) :
    (slope x y 1).re = (x * Real.sinh x / (Real.cosh x - Real.cos y) - |x|) / 2 := by
  have hp := norm_pos_iff.mpr (atom_ne hd (z := 1) (by simp))
  have hc : Real.cosh x - Real.cos y ≠ 0 := by
    intro e
    have h := atom_sq x y
    rw [e, mul_zero, mul_zero] at h
    exact (pow_pos hp 2).ne' h
  have he : Real.exp (-|x|) ≠ 0 := (Real.exp_pos _).ne'
  have hh : |x| * Real.sinh |x| = x * Real.sinh x := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, Real.sinh_neg, neg_mul_neg]
  unfold slope
  rw [Complex.re_ofReal_mul, sub_re, inv_re, one_re, normSq_eq_norm_sq,
    atom_re, atom_sq, ← hh]
  field_simp
  ring

theorem W_atom {x y : ℝ} (hd : x ≠ 0 ∨ Real.cos y ≠ 1) (a : ℝ) :
    W a x y = -(Complex.log (atom x y 1)).re + a * (slope x y 1).re := by
  have hp := norm_pos_iff.mpr (atom_ne hd (z := 1) (by simp))
  have hc : 2 * (Real.cosh x - Real.cos y) ≠ 0 := by
    intro e
    have h := atom_sq x y
    rw [e, mul_zero] at h
    exact (pow_pos hp 2).ne' h
  have hl := congrArg Real.log (atom_sq x y)
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hc, Real.log_exp] at hl
  norm_num only [Nat.cast_ofNat] at hl
  rw [slope_re hd, Complex.log_re, W]
  rw [mul_assoc a x, mul_div_assoc]
  linarith

end
end Wall

namespace Wall
noncomputable section
open Finset Complex Filter Topology
variable {n : ℕ}

def cell (x y : Fin n → ℝ) (i j : Fin n) (z : ℂ) : ℂ :=
  if i = j then 1 else atom (x i - x j) (y i - y j) z

def tile (x y : Fin n → ℝ) (z : ℂ) : ℂ :=
  ∏ i, ∏ j, cell x y i j z

def charge (x y : Fin n → ℝ) (z : ℂ) : ℂ :=
  (↑((n:ℝ) * Real.log n) : ℂ) - ∑ i, ∑ j, Complex.log (cell x y i j z)

def grad (x y : Fin n → ℝ) (i j : Fin n) (z : ℂ) : ℂ :=
  if i = j then 0 else slope (x i - x j) (y i - y j) z

lemma cell_diff (x y : Fin n → ℝ) (i j : Fin n) : Differentiable ℂ (cell x y i j) := by
  change Differentiable ℂ (fun z => cell x y i j z)
  by_cases h : i = j
  · simp only [cell, h, ↓reduceIte]
    exact differentiable_const _
  · simp only [cell, h, ↓reduceIte]
    exact atom_diff _ _

theorem tile_diff (x y : Fin n → ℝ) : Differentiable ℂ (tile x y) := by
  exact Differentiable.fun_finsetProd (fun i _ => Differentiable.fun_finsetProd fun j _ => cell_diff x y i j)

lemma pair {x y : Fin n → ℝ} (h : distinct x y) {i j : Fin n} (hij : i ≠ j) :
    x i - x j ≠ 0 ∨ Real.cos (y i - y j) ≠ 1 :=
  (h i j hij).imp_left sub_ne_zero.mpr

lemma cell_ne {x y : Fin n → ℝ} (h : distinct x y) {z : ℂ} (hz : 0 < z.re)
    (i j : Fin n) : cell x y i j z ≠ 0 := by
  unfold cell
  split
  · exact one_ne_zero
  · exact atom_ne (pair h ‹_›) hz

lemma tile_ne {x y : Fin n → ℝ} (h : distinct x y) {z : ℂ} (hz : 0 < z.re) :
    tile x y z ≠ 0 :=
  prod_ne_zero_iff.mpr (fun i _ => prod_ne_zero_iff.mpr (fun j _ => cell_ne h hz i j))

theorem charge_deriv {x y : Fin n → ℝ} (h : distinct x y) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (charge x y) (-(∑ i, ∑ j, grad x y i j z)) z := by
  have hc (i j : Fin n) :
      HasDerivAt (fun w => Complex.log (cell x y i j w)) (grad x y i j z) z := by
    by_cases hij : i = j
    · simp only [cell, grad, ite_eq_left hij]
      exact hasDerivAt_const _ _
    · simp only [cell, grad, ite_eq_right hij]
      exact log_atom_deriv (pair h hij) hz
  exact (HasDerivAt.fun_sum (u := univ) (fun i _ =>
    HasDerivAt.fun_sum (u := univ) (fun j _ => hc i j))).const_sub _

lemma real_sum {α : Type} (s : Finset α) (g : α → ℂ) :
    (∑ i ∈ s, g i).re = ∑ i ∈ s, (g i).re := map_sum Complex.reLm g s

theorem charge_re {x y : Fin n → ℝ} (h : distinct x y) {z : ℂ} (hz : 0 < z.re) :
    (charge x y z).re = (n:ℝ) * Real.log n - Real.log ‖tile x y z‖ := by
  unfold charge tile
  simp only [sub_re, ofReal_re, real_sum, Complex.log_re, norm_prod]
  have hn (i j : Fin n) := norm_ne_zero_iff.mpr (cell_ne h hz i j)
  rw [Real.log_prod (fun i _ => prod_ne_zero_iff.mpr (fun j _ => hn i j))]
  refine congrArg (_ - ·) (sum_congr rfl ?_)
  intro i _
  exact (Real.log_prod (fun j _ => hn i j)).symm

theorem energy {x y : Fin n → ℝ} (h : distinct x y) (a : ℝ) :
    E a x y + (n:ℝ) * Real.log n =
      (charge x y 1).re - a * (deriv (charge x y) 1).re := by
  rw [(charge_deriv h (z := 1) (by simp)).deriv]
  unfold charge E
  simp only [sub_re, ofReal_re, real_sum, neg_re, mul_neg, sub_neg_eq_add]
  rw [add_comm, sub_eq_add_neg, add_assoc, ← sum_neg_distrib, mul_sum, ← sum_add_distrib]
  refine congrArg (_ + ·) (sum_congr rfl ?_)
  intro i _
  rw [← sum_neg_distrib, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j _
  by_cases hij : i = j
  · simp [hij, cell, grad]
  · simp only [hij, cell, grad, ↓reduceIte]
    exact W_atom (pair h hij) a

lemma tile_small (x y : Fin n → ℝ) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖tile x y z‖ ≤ ((2:ℝ)^n)^n := by
  unfold tile
  simp only [norm_prod]
  have hb (i j : Fin n) : ‖cell x y i j z‖ ≤ 2 := by
    unfold cell
    split
    · simp
    · unfold atom
      apply le_trans (norm_sub_le _ _)
      rw [norm_one, Complex.norm_exp]
      have hc : -( |x i - x j| ) * z.re ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) hz
      have hd := Real.exp_le_one_iff.mpr hc
      simpa using (show 1 + Real.exp (-|x i - x j| * z.re) ≤ 2 by linarith)
  calc
    _ ≤ ∏ _i : Fin n, ∏ _j : Fin n, (2:ℝ) :=
      prod_le_prod₀ (fun _ _ => prod_nonneg (fun _ _ => norm_nonneg _))
        (fun i _ => prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hb i j))
    _ = _ := by simp

end
end Wall

namespace Wall
noncomputable section
open Finset Matrix
open scoped ComplexConjugate

private theorem eig_prod {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = (n : ℝ) * n) :
    (∏ i, a i) ≤ (n : ℝ)^n ∧ ((∏ i, a i) = (n : ℝ)^n → ∀ i, a i = n) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  by_cases h : ∃ i, a i = 0
  · obtain ⟨i,hi⟩ := h
    rw [prod_eq_zero (mem_univ i) hi]
    exact ⟨(pow_pos hn' n).le, fun e => ((pow_pos hn' n).ne e).elim⟩
  push Not at h
  have hap (i) : 0 < a i / n := div_pos ((ha i).lt_of_ne (h i).symm) hn'
  have hp : 0 < ∏ i, a i := prod_pos (fun i _ => (ha i).lt_of_ne (h i).symm)
  have hle (i) (_ : i ∈ (univ : Finset (Fin n))) :
      Real.log (a i / n) ≤ a i / n - 1 := Real.log_le_sub_one_of_pos (hap i)
  have hsum : (∑ i, (a i / n - 1)) = 0 := by
    rw [sum_sub_distrib, ← sum_div, hs, mul_div_cancel_right₀ _ hn'.ne']
    simp
  have hlog : (∑ i, Real.log (a i / n)) =
      Real.log (∏ i, a i) - Real.log ((n : ℝ)^n) := by
    rw [← Real.log_prod (fun i _ => (hap i).ne'), prod_div_distrib,
      prod_const, card_univ, Fintype.card_fin, Real.log_div hp.ne' (pow_pos hn' n).ne']
  constructor
  · have h' := sum_le_sum hle
    rwa [hlog, hsum, sub_nonpos, Real.log_le_log_iff hp (pow_pos hn' n)] at h'
  · intro he i
    have heq := (sum_eq_sum_iff_of_le hle).mp (by rw [hlog, he, sub_self, hsum]) i (mem_univ i)
    by_contra hne
    exact (Real.log_lt_sub_one_of_pos (hap i) (mt (div_eq_one_iff_eq hn'.ne').mp hne)).ne heq

private theorem gram_det {n : ℕ} (hn : 1 ≤ n) (V : Matrix (Fin n) (Fin n) ℂ)
    (hd : ∀ i, (V * Vᴴ) i i = n) :
    ‖V.det‖ ^ 2 ≤ (n : ℝ)^n ∧ (‖V.det‖ ^ 2 = (n : ℝ)^n ↔ V * Vᴴ = n) := by
  have hh := isHermitian_mul_conjTranspose_self V
  have htr := hh.trace_eq_sum_eigenvalues
  have hdet := hh.det_eq_prod_eigenvalues
  rw [RCLike.ofReal_eq_complex_ofReal] at htr hdet
  have hs : ∑ i, hh.eigenvalues i = (n : ℝ) * n := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    rw [← htr]
    simp [Matrix.trace, Matrix.diag_apply, hd]
  have he : ‖V.det‖ ^ 2 = ∏ i, hh.eigenvalues i := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod, ← hdet, det_mul, det_conjTranspose]
    change _ = V.det * conj V.det
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  obtain ⟨hle,heq⟩ := eig_prod hn _ (eigenvalues_self_mul_conjTranspose_nonneg V) hs
  refine ⟨he.trans_le hle, ?_, ?_⟩
  · intro h
    have hh' := heq (he.symm.trans h)
    have hdiag : diagonal (RCLike.ofReal ∘ hh.eigenvalues) =
        (n : Matrix (Fin n) (Fin n) ℂ) := by
      simpa only [Function.comp_def, hh', RCLike.ofReal_natCast] using
        (diagonal_natCast n : (diagonal fun _ : Fin n => (n : ℂ)) = n)
    exact hh.spectral_theorem.trans (by rw [hdiag, map_natCast])
  · intro h
    apply Complex.ofReal_injective
    rw [he, Complex.ofReal_prod, ← hdet, h, ← diagonal_natCast]
    simp

private def ph (t : ℝ) : ℂ := Complex.exp ((t : ℂ)*Complex.I)

private theorem ph_eq (t : ℝ) : ph t = 1 ↔ Real.cos t = 1 := by
  constructor
  · intro ht
    rw [← Complex.exp_ofReal_mul_I_re]
    exact congrArg Complex.re ht
  · intro ht
    obtain ⟨m,hm⟩ := (Real.cos_eq_one_iff t).mp ht
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨m, ?_⟩
    rw [← hm]
    push_cast
    ring

private theorem ph_mul_conj (u v : ℝ) : ph u * conj (ph v) = ph (u-v) := by
  unfold ph
  rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_sub]
  congr 1
  ring

private theorem ph_pow (t : ℝ) (n : ℕ) : ph t ^ n = 1 ↔ Real.cos (n*t) = 1 := by
  rw [← ph_eq, ph, ph, ← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]

private theorem ph_dist (u v : ℝ) : ‖1 - ph (u-v)‖ = ‖ph v - ph u‖ := by
  have h : ph (u-v) * ph v = ph u := by
    unfold ph
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, sub_add_cancel]
  calc
    _ = ‖(1 - ph (u-v)) * ph v‖ := by rw [norm_mul, show ‖ph v‖ = 1 from Complex.norm_exp_ofReal_mul_I v, mul_one]
    _ = _ := by rw [sub_mul, one_mul, h]

private theorem circle_vand {n : ℕ} (y : Fin n → ℝ) :
    circle y = ‖(vandermonde (ph ∘ y)).det‖ ^ 2 := by
  have off := prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun i j => ‖ph (y i) - ph (y j)‖)
  rw [det_vandermonde]
  simp only [norm_prod, Function.comp_apply, ← prod_pow]
  refine Eq.trans ?_ (Eq.trans off.symm ?_)
  · refine prod_congr rfl fun i _ => ?_
    have he : ({i}ᶜ : Finset (Fin n)) = univ.filter fun j => ¬i = j := by
      ext j
      simp [eq_comm]
    rw [he, prod_filter]
    refine prod_congr rfl fun j _ => ?_
    rw [ite_not, ← ph_dist]
    rfl
  · refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    rw [norm_sub_rev (ph (y i)), sq]

private theorem gram_entry {n : ℕ} (y : Fin n → ℝ) (i j : Fin n) :
    (vandermonde (ph ∘ y) * (vandermonde (ph ∘ y))ᴴ) i j =
    ∑ k ∈ range n, ph (y i-y j) ^ k := by
  rw [Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range (fun k => ph (y i-y j)^k)]
  refine sum_congr rfl fun k _ => ?_
  rw [conjTranspose_apply, vandermonde_apply, vandermonde_apply]
  change ph (y i)^k.val * conj (ph (y j)^k.val) = _
  rw [map_pow, ← mul_pow, ph_mul_conj]

theorem circle_bound {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ) :
    circle y ≤ (n : ℝ)^n ∧ (distinct (fun _ => 0) y →
      (circle y = (n : ℝ)^n ↔ ∀ i j, Real.cos ((n : ℝ)*(y i-y j)) = 1)) := by
  have hd (i : Fin n) :
      (vandermonde (ph ∘ y) * (vandermonde (ph ∘ y))ᴴ) i i = n := by
    rw [gram_entry]
    simp [ph]
  obtain ⟨hbound,hcrit⟩ := gram_det hn _ hd
  rw [circle_vand]
  refine ⟨hbound, fun h => hcrit.trans ⟨?_, ?_⟩⟩
  · intro hmat i j
    by_cases he : i = j
    · simp [he]
    have hzero := gram_entry y i j
    rw [hmat, Matrix.natCast_apply, ite_eq_right he, Nat.cast_zero] at hzero
    have hmul := geom_sum_mul (ph (y i-y j)) n
    rw [← hzero, zero_mul] at hmul
    exact (ph_pow _ _).mp (sub_eq_zero.mp hmul.symm)
  · intro hcos
    ext i j
    by_cases he : i = j
    · subst j
      rw [hd, Matrix.natCast_apply, ite_eq_left rfl]
    have hne : ph (y i-y j) ≠ 1 :=
      mt (ph_eq _).mp ((h i j he).resolve_left (not_not.mpr rfl))
    rw [gram_entry, geom_sum_eq hne, (ph_pow _ _).mpr (hcos i j), sub_self, zero_div,
      Matrix.natCast_apply, ite_eq_right he, Nat.cast_zero]

end
end Wall

namespace Wall
noncomputable section
open Finset Complex Filter Topology
variable {n : ℕ}

def gap (t : ℝ) : ℝ := ‖(1:ℂ) - Complex.exp ((t:ℂ) * I)‖

lemma gap_neg (t : ℝ) : gap (-t) = gap t := by
  unfold gap
  rw [← Complex.norm_conj ((1:ℂ) - Complex.exp ((t:ℂ) * I)), map_sub, map_one,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ofReal_neg,
    mul_neg, neg_mul]

lemma atom_boundary (x y t : ℝ) :
    ‖atom x y ((t:ℂ)*I)‖ = gap (y - t*|x|) := by
  unfold atom gap
  rw [ofReal_sub, ofReal_mul]
  congr 3
  ring

lemma atom_boundary_pair (x y t : ℝ) :
    ‖atom x y ((t:ℂ)*I)‖ * ‖atom (-x) (-y) ((t:ℂ)*I)‖ =
      gap (y - t*x) * gap (y + t*x) := by
  rw [atom_boundary, atom_boundary, abs_neg, show -y - t*|x| = -(y+t*|x|) by ring, gap_neg]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]

lemma tile_boundary (x y : Fin n → ℝ) (t : ℝ) :
    ‖tile x y ((t:ℂ)*I)‖^2 =
      circle (fun i => y i - t*x i) * circle (fun i => y i + t*x i) := by
  unfold tile circle
  simp only [norm_prod]
  rw [sq]
  conv_lhs => rhs; rw [Finset.prod_comm]
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro i _
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro j _
  by_cases hij : i = j
  · simp [cell, hij]
  simp only [cell, ite_eq_right hij, ite_eq_right (Ne.symm hij)]
  rw [← neg_sub (x i) (x j), ← neg_sub (y i) (y j), atom_boundary_pair]
  rw [show y i - t * x i - (y j - t * x j) = (y i - y j) - t*(x i-x j) by ring,
      show y i + t * x i - (y j + t * x j) = (y i - y j) + t*(x i-x j) by ring]
  rfl

lemma circle_nn (y : Fin n → ℝ) : 0 ≤ circle y := by
  refine prod_nonneg (fun i _ => prod_nonneg (fun j _ => ?_))
  split <;> positivity

theorem wall_bound (hn : 1 ≤ n) (x y : Fin n → ℝ) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖tile x y z‖ ≤ (n:ℝ)^n := by
  apply PhragmenLindelof.right_half_plane_of_bounded_on_real
      (tile_diff x y).diffContOnCl _ _ _ hz
  · refine ⟨0, by norm_num, 0, Asymptotics.isBigO_iff.mpr ⟨((2:ℝ)^n)^n, ?_⟩⟩
    refine eventually_inf_principal.mpr (Eventually.of_forall fun w hw => ?_)
    simpa using tile_small x y (z := w) (le_of_lt hw)
  · refine isBoundedUnder_of_eventually_le (a := ((2:ℝ)^n)^n) ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact tile_small x y ht
  · intro t
    apply le_of_sq_le_sq _ (by positivity)
    rw [tile_boundary, sq]
    exact mul_le_mul (circle_bound hn _).1 (circle_bound hn _).1
      (circle_nn _) (by positivity)

end
end Wall

namespace Wall
noncomputable section
open Complex Finset

theorem hit_tile {n : ℕ} {x y : Fin n → ℝ} {i j : Fin n} (hx : x i ≠ x j) :
    ∃ z : ℂ, z.re = 0 ∧ z ≠ 0 ∧ tile x y z = 0 := by
  have hij : i ≠ j := fun h => hx (congrArg x h)
  have hb : ∃ b : ℝ, y i - y j ≠ b ∧ gap b = 0 := by
    by_cases h : y i - y j = 0
    · refine ⟨2 * Real.pi, ?_, ?_⟩
      · rw [h]
        exact ne_of_lt (by positivity)
      · simp [gap, Complex.exp_two_pi_mul_I]
    · exact ⟨0, h, by simp [gap]⟩
  obtain ⟨b, hne, hgap⟩ := hb
  have hd := (abs_pos.mpr (sub_ne_zero.mpr hx)).ne'
  let t := (y i - y j - b) / |x i - x j|
  have ht : t ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) hd
  refine ⟨(t : ℂ) * I, by simp, mul_ne_zero (ofReal_ne_zero.mpr ht) I_ne_zero, ?_⟩
  unfold tile
  refine prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) ?_)
  rw [cell, ite_eq_right hij, ← norm_eq_zero, atom_boundary]
  unfold t
  rw [div_mul_cancel₀ _ hd, sub_sub_cancel, hgap]

end
end Wall

namespace Wall
noncomputable section
open Complex Filter Metric Topology

private def hpMap (w : ℂ) : ℂ := (1+w)/(1-w)

private theorem disc_den {w : ℂ} (hw : ‖w‖ < 1) : 1-w ≠ 0 := by
  intro h
  rw [← sub_eq_zero.mp h, norm_one] at hw
  exact lt_irrefl _ hw

private theorem hpMap_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (hpMap w).re := by
  have h := (sq_lt_sq₀ (norm_nonneg w) zero_le_one).mpr hw
  rw [Complex.sq_norm, normSq_apply] at h
  rw [hpMap, div_re, ← add_div]
  apply div_pos _ (normSq_pos.mpr (disc_den hw))
  simp only [add_re, sub_re, imaginary_sum, sub_im, one_re, one_im]
  nlinarith

private theorem hpMap_deriv : HasDerivAt hpMap 2 0 := by
  have h := hasDerivAt_id' (𝕜 := ℂ) (0:ℂ)
  have hd := (h.const_add 1).div (h.const_sub 1) (by simp)
  convert hd using 1
  · rfl
  · norm_num

private theorem toDisc {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    ‖u-v‖ < ‖u-v+2*(v.re:ℂ)‖ := by
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm, normSq_apply, add_re, imaginary_sum, sub_re, sub_im, mul_re, mul_im,
    ofReal_re, ofReal_im, re_ofNat, im_ofNat]
  nlinarith [mul_pos hu hv]

private theorem toDisc_den {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    u-v+2*(v.re:ℂ) ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt (toDisc hu hv))

private theorem back_disc {z : ℂ} (hz : 0 < z.re) :
    ‖(z-1)/(z+1)‖ < 1 := by
  have h : ‖z-1‖ < ‖z+1‖ := by
    simpa only [one_re, ofReal_one, mul_one, show z - 1 + 2 = z + 1 by ring]
      using toDisc hz (v := 1) (by simp)
  rw [norm_div, div_lt_iff₀ ((norm_nonneg _).trans_lt h), one_mul]
  exact h

private theorem hpMap_back {z : ℂ} (hz : 0 < z.re) :
    hpMap ((z-1)/(z+1)) = z := by
  have hd : z + 1 ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp only [add_re, one_re, zero_re] at h
    linarith
  rw [hpMap,div_eq_iff (disc_den (back_disc hz))]
  field_simp
  ring

private theorem sign_deriv {v : ℂ} (h : ‖v‖ ≤ 1) (hv : 1 ≤ |v.re|) :
    ‖v‖ = 1 ∧ (v = 1 ∨ v = -1) := by
  have hn : ‖v‖ = 1 := le_antisymm h (hv.trans (abs_re_le_norm v))
  have he : |v.re| = 1 := le_antisymm ((abs_re_le_norm v).trans h) hv
  have hi := sq_norm_sub_sq_re v
  rw [hn, ← sq_abs v.re, he, sub_self] at hi
  have him := sq_eq_zero_iff.mp hi.symm
  refine ⟨hn, ?_⟩
  rcases (abs_eq zero_le_one).mp he with hr|hr
  · left
    exact Complex.ext (by simpa only [one_re] using hr) (by simpa only [one_im] using him)
  · right
    exact Complex.ext (by simpa only [neg_re, one_re] using hr)
      (by simpa only [neg_im,one_im, neg_zero] using him)

private theorem slope_den {d z : ℂ} (hd : d = 1 ∨ d = -1) (hz : z ≠ 0) :
    z+1-(z-1)*d ≠ 0 := by
  rcases hd with rfl|rfl
  · ring_nf
    norm_num
  · rw [show z+1-(z-1)*(-1) = 2*z by ring]
    exact mul_ne_zero (by norm_num) hz

private theorem exclude_slope (F : ℂ → ℂ) (hp : ∀ z : ℂ, 0 < z.re → 0 < (F z).re)
    (hs : ∃ z : ℂ, z.re = 0 ∧ z ≠ 0 ∧
      Tendsto (fun t : ℝ => (F ((t:ℂ) + z)).re) (nhdsWithin 0 (Set.Ioi 0)) atTop)
    {d : ℂ} (hd : d = 1 ∨ d = -1)
    (he : ∀ z : ℂ, 0 < z.re →
      (F z - F 1)/(F z - F 1 + 2*((F 1).re:ℂ)) = (z-1)/(z+1) * d) : False := by
  obtain ⟨z,hz,hn,hl⟩ := hs
  let g (x : ℂ) := F 1 + 2*((F 1).re:ℂ)*(x-1)*d/(x+1-(x-1)*d)
  have hg : ContinuousAt g z := by
    have h : ContinuousAt (fun x : ℂ => x) z := continuousAt_id
    exact continuousAt_const.add
      (((continuousAt_const.mul (h.sub continuousAt_const)).mul continuousAt_const).div
        ((h.add continuousAt_const).sub ((h.sub continuousAt_const).mul continuousAt_const))
        (slope_den hd hn))
  have hEq (x : ℂ) (hx : 0 < x.re) : F x = g x := by
    have hnx : x ≠ 0 := by
      intro h
      simp [h] at hx
    have hx1 : x + 1 ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      simp only [add_re, one_re, zero_re] at h'
      linarith
    have hy := he x hx
    have hd1 := toDisc_den (hp x hx) (hp 1 (by simp))
    rw [div_mul_eq_mul_div, div_eq_div_iff hd1 hx1] at hy
    dsimp only [g]
    rw [← sub_eq_iff_eq_add', eq_div_iff (slope_den hd hnx)]
    linear_combination hy
  have ht : Tendsto (fun t : ℝ => (t:ℂ) + z) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 z) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa only [ofReal_zero, zero_add] using
      (Complex.continuous_ofReal.tendsto 0).add_const z
  have hb : Tendsto (fun t : ℝ => (F ((t:ℂ) + z)).re)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (g z).re) := by
    apply ((Complex.continuous_re.tendsto _).comp (hg.tendsto.comp ht)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht'
    change (g ((t:ℂ) + z)).re = _
    rw [hEq _ (by simpa only [add_re, ofReal_re, hz, add_zero] using
      (show (0:ℝ) < t from ht'))]
  obtain ⟨t, h₁, h₂⟩ := ((hb.eventually_lt_const (lt_add_one _)).and
    (tendsto_atTop.1 hl ((g z).re + 1))).exists
  exact (not_lt_of_ge h₂) h₁

private def auxSch (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  (F (hpMap w)-F 1)/(F (hpMap w)-F 1+2*((F 1).re:ℂ))

private theorem auxSch_zero (F : ℂ → ℂ) : auxSch F 0 = 0 := by
  simp [auxSch, hpMap]

private theorem auxSch_diff (F : ℂ → ℂ)
    (hF : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ F z)
    (hp : ∀ z : ℂ, 0 < z.re → 0 < (F z).re) :
    DifferentiableOn ℂ (auxSch F) (ball 0 1) := by
  intro w hw
  have hw' := mem_ball_zero_iff.mp hw
  have ha := hpMap_pos hw'
  have h := hasDerivAt_id' (𝕜 := ℂ) w
  have hwD : DifferentiableAt ℂ hpMap w :=
    ((h.const_add 1).div (h.const_sub 1) (disc_den hw')).differentiableAt
  have hD := ((hF _ ha).comp w hwD).hasDerivAt.sub_const (F 1)
  have hn := toDisc_den (hp _ ha) (hp 1 (by simp))
  exact (hD.div (hD.add_const (2*((F 1).re:ℂ))) hn).differentiableAt.differentiableWithinAt

private theorem auxSch_deriv (F : ℂ → ℂ)
    (hF : DifferentiableAt ℂ F 1) (hp : 0 < (F 1).re) :
    deriv (auxSch F) 0 = deriv F 1 / ((F 1).re:ℂ) := by
  have hzero : hpMap 0 = 1 := by simp [hpMap]
  have hF' : HasDerivAt F (deriv F 1) (hpMap 0) := by rw [hzero]; exact hF.hasDerivAt
  have ha := (hF'.comp 0 hpMap_deriv).sub_const (F 1)
  have hn : ((F 1).re:ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  have hd := (ha.div (ha.add_const (2*((F 1).re:ℂ))) (by
    simp only [Function.comp_apply, hzero, sub_self, zero_add]
    exact mul_ne_zero (by norm_num) hn)).deriv
  change deriv (auxSch F) 0 = _ at hd
  rw [hd]
  simp only [Function.comp_apply, hzero, sub_self, zero_add, zero_mul, sub_zero]
  field_simp

theorem half_deriv (F : ℂ → ℂ) (hF : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ F z)
    (hp : ∀ z : ℂ, 0 < z.re → 0 < (F z).re)
    (hs : ∃ z : ℂ, z.re = 0 ∧ z ≠ 0 ∧
      Filter.Tendsto (fun t : ℝ => (F ((t:ℂ) + z)).re)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop) :
    |(deriv F 1).re| < (F 1).re := by
  have hp1 := hp 1 (by simp)
  have hd := auxSch_diff F hF hp
  have hm : Set.MapsTo (auxSch F) (ball 0 1) (closedBall (auxSch F 0) 1) := by
    rw [auxSch_zero]
    intro w hw
    have h := toDisc (hp _ (hpMap_pos (mem_ball_zero_iff.mp hw))) hp1
    rw [mem_closedBall_zero_iff, auxSch, norm_div, div_le_iff₀ ((norm_nonneg _).trans_lt h),
      one_mul]
    exact h.le
  have hbound := Complex.norm_deriv_le_one_of_mapsTo_ball hd hm zero_lt_one
  by_contra! h
  have hreal : 1 ≤ |(deriv (auxSch F) 0).re| := by
    rw [auxSch_deriv F (hF _ (by simp)) hp1, div_ofReal_re, abs_div, abs_of_pos hp1,
      le_div_iff₀ hp1, one_mul]
    exact h
  obtain ⟨hn,hsign⟩ := sign_deriv hbound hreal
  have heq := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hd hm
    (mem_ball_self zero_lt_one) (by rw [dslope_same, hn, div_one])
  apply exclude_slope F hp hs hsign
  intro z hz
  have he := heq (mem_ball_zero_iff.mpr (back_disc hz))
  simp only [auxSch_zero, zero_add, sub_zero, dslope_same, smul_eq_mul] at he
  rw [auxSch, hpMap_back hz] at he
  exact he

end
end Wall

namespace Wall
noncomputable section
open Finset Complex Filter Topology
variable {n : ℕ}

theorem strict_tile {x y : Fin n → ℝ} (hn : 1 ≤ n) (h : distinct x y)
    {b : ℂ} (hb : b.re = 0) (he : tile x y b = 0) {z : ℂ} (hz : 0 < z.re) :
    0 < (charge x y z).re := by
  have hp : ‖tile x y z‖ < (n:ℝ)^n := by
    apply lt_of_le_of_ne (wall_bound hn x y hz.le)
    intro e
    have hm : IsMaxOn (norm ∘ tile x y) {w : ℂ | 0 < w.re} z := by
      refine isMaxOn_iff.mpr (fun w hw => ?_)
      exact (wall_bound hn x y (le_of_lt hw)).trans_eq e.symm
    have hs : IsPreconnected {w : ℂ | 0 < w.re} :=
      (convex_halfSpace_gt Complex.reLm.isLinear (0:ℝ)).isPreconnected
    have hc := Complex.eqOn_closure_of_isPreconnected_of_isMaxOn_norm hs
      (isOpen_lt continuous_const Complex.continuous_re) (tile_diff x y).diffContOnCl hz hm
    rw [Complex.closure_setOfPred_lt_re] at hc
    exact tile_ne h hz ((hc (show 0 ≤ b.re from hb.ge)).symm.trans he)
  rw [charge_re h hz, sub_pos]
  have hl := Real.log_lt_log (norm_pos_iff.mpr (tile_ne h hz)) hp
  rwa [Real.log_pow] at hl

theorem blowup {x y : Fin n → ℝ} (h : distinct x y) {b : ℂ} (hb : b.re = 0)
    (he : tile x y b = 0) :
    Tendsto (fun t : ℝ => (charge x y ((t:ℂ) + b)).re) (𝓝[>] 0) atTop := by
  have ht : Tendsto (fun t : ℝ => ‖tile x y ((t:ℂ) + b)‖) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc : Continuous (fun t : ℝ => ‖tile x y ((t:ℂ) + b)‖) :=
        ((tile_diff x y).continuous.comp (continuous_ofReal.add continuous_const)).norm
      exact (hc.tendsto' _ _ (by simp [he])).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact norm_pos_iff.mpr (tile_ne h (by simpa [hb] using (show 0 < t from ht)))
  have hl := Real.tendsto_log_nhdsGT_zero.comp ht
  refine tendsto_atTop.mpr (fun M => ?_)
  filter_upwards [self_mem_nhdsWithin, (tendsto_atBot.mp hl) ((n:ℝ)*Real.log n-M)] with t ht ht'
  rw [charge_re h (by simpa [hb] using (show 0 < t from ht))]
  exact le_sub_comm.mp ht'

end
end Wall

namespace Wall
noncomputable section
open Filter Topology Finset

theorem planar {n : ℕ} (hn : 1 ≤ n) (a : ℝ) (y : Fin n → ℝ)
    (hd : distinct (fun _ => 0) y) :
    -(n : ℝ)*Real.log n ≤ E a (fun _ => 0) y ∧
      (E a (fun _ => 0) y = -(n : ℝ)*Real.log n ↔
        ∀ i j, Real.cos ((n : ℝ)*(y i-y j)) = 1) := by
  let b (i j : Fin n) : ℝ := if i = j then 1 else ‖atom 0 (y i-y j) 1‖
  have hcos (i j : Fin n) (hij : i ≠ j) : Real.cos (y i-y j) ≠ 1 :=
    (hd i j hij).resolve_left (not_not.mpr rfl)
  have hb (i j : Fin n) : 0 < b i j := by
    unfold b
    split
    · exact one_pos
    · exact norm_pos_iff.mpr (atom_ne (Or.inr (hcos i j ‹_›)) (by simp))
  have hc : circle y = ∏ i, ∏ j, b i j := by simp [circle, b, atom]
  have hp : 0 < circle y := by rw [hc]; exact prod_pos fun i _ => prod_pos fun j _ => hb i j
  have he : E a (fun _ => 0) y = -Real.log (circle y) := by
    rw [hc, Real.log_prod (fun i _ => (prod_pos fun j _ => hb i j).ne'), ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Real.log_prod (fun j _ => (hb i j).ne'), ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp [hij, b]
    · rw [ite_eq_right hij, sub_self, W_atom (Or.inr (hcos i j hij))]
      simp [Complex.log_re, slope, b, hij]
  obtain ⟨hl,heq⟩ := circle_bound hn y
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [he, neg_mul, ← Real.log_pow, neg_le_neg_iff, neg_inj]
  refine ⟨(Real.log_le_log_iff hp (pow_pos hn' n)).mpr hl, ?_⟩
  exact (show Real.log (circle y) = Real.log ((n:ℝ)^n) ↔ circle y = (n:ℝ)^n from
    ⟨Real.log_injOn_pos hp (pow_pos hn' n), congrArg Real.log⟩).trans (heq hd)

private theorem regular_polygon {n : ℕ} (hn : 1 ≤ n) :
    ∃ y : Fin n → ℝ, distinct (fun _ => 0) y ∧
      ∀ i j, Real.cos ((n : ℝ)*(y i-y j)) = 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let t := 2*Real.pi/(n:ℝ)
  have ht : 0 < t := by unfold t; positivity
  have he : (n : ℝ)*t = 2*Real.pi := by unfold t; field_simp
  let y := fun i : Fin n => (i.val : ℝ) * t
  have hy (i : Fin n) : 0 ≤ y i ∧ y i < 2*Real.pi := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) ht.le, ?_⟩
    rw [← he]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast i.isLt) ht
  refine ⟨y, ?_, ?_⟩
  · intro i j hij
    right
    intro h
    have he' := (Real.cos_eq_one_iff_of_lt_of_lt
      (show -(2*Real.pi) < y i - y j by linarith [hy i, hy j])
      (by linarith [hy i, hy j])).mp h
    have hv : (i.val : ℝ) = j.val := mul_right_cancel₀ ht.ne' (sub_eq_zero.mp he')
    exact hij (Fin.ext (by exact_mod_cast hv))
  · intro i j
    apply (Real.cos_eq_one_iff _).mpr
    refine ⟨(i.val : ℤ) - j.val, ?_⟩
    push_cast
    rw [← he]
    unfold y
    ring

private theorem positive_drop {a y r : ℝ} (ha : 1 < a) (hy : Real.cos y ≠ 1) (hr : r ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, W a (t*r) y < W a 0 y := by
  let f := fun t : ℝ => (a*(t*r)*Real.sinh (t*r)/(Real.cosh (t*r)-Real.cos y) -
    Real.log (2*(Real.cosh (t*r)-Real.cos y)) + (1-a)*(t*|r|))/2
  have hx := (hasDerivAt_id' (0:ℝ)).mul_const r
  have hc := hx.cosh.sub_const (Real.cos y)
  have hn : Real.cosh (0*r) - Real.cos y ≠ 0 := by simpa using sub_ne_zero.mpr hy.symm
  have hf : HasDerivAt f ((1-a)*|r|/2) 0 := by
    have hd := (((((hx.const_mul a).mul hx.sinh).div hc hn).sub
      ((hc.const_mul 2).log (mul_ne_zero two_ne_zero hn))).add
      (((hasDerivAt_id' (0:ℝ)).mul_const |r|).const_mul (1-a))).div_const 2
    simpa [f, Pi.div_def, Pi.add_def, Pi.sub_def, Pi.mul_def] using hd
  have hneg : (1-a)*|r|/2 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr ha) (abs_pos.mpr hr)) zero_lt_two
  have hd := (hasDerivAt_iff_tendsto_slope_left_right.mp hf).2.eventually_lt_const hneg
  filter_upwards [hd, self_mem_nhdsWithin] with t ht ht'
  have htp : 0 < t := ht'
  rw [slope_def_field, sub_zero, div_lt_iff₀ htp, zero_mul, sub_neg] at ht
  simpa [W, f, abs_mul, abs_of_pos htp] using ht

theorem positive_case {a : ℝ} (ha : 1 < a) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ x y : Fin n → ℝ, distinct x y ∧ E a x y < -(n:ℝ)*Real.log n := by
  refine ⟨2, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := by omega
  obtain ⟨y,hd,hreg⟩ := regular_polygon hn1
  have hcos (i j : Fin n) (hij : i ≠ j) : Real.cos (y i-y j) ≠ 1 :=
    (hd i j hij).resolve_left (not_not.mpr rfl)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i j : Fin n, i ≠ j →
      W a (t*i.val - t*j.val) (y i-y j) < W a 0 (y i-y j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have hr : (i.val : ℝ) - j.val ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (Fin.val_injective.ne hij))
    filter_upwards [positive_drop ha (hcos i j hij) hr] with t ht
    exact fun _ => by rwa [← mul_sub]
  obtain ⟨t,ht⟩ := hev.exists
  refine ⟨fun i => t*i.val, y, fun i j hij => Or.inr (hcos i j hij), ?_⟩
  rw [← (planar hn1 a y hd).2.mpr hreg]
  unfold E
  rw [← sum_product', ← sum_product']
  apply sum_lt_sum
  · rintro ⟨i,j⟩ _
    by_cases hij : i = j
    · simp [hij]
    · simpa only [ite_eq_right hij, sub_self] using (ht i j hij).le
  · let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by intro h; have e := congrArg Fin.val h; simp [i,j] at e
    refine ⟨(i,j), by simp, ?_⟩
    simpa only [ite_eq_right hij, sub_self] using ht i j hij

end
end Wall

noncomputable section
namespace Wall.Down
open Real Finset

def ell (x : ℝ) : ℝ := -Real.log (1 - Real.exp (-x))
def ell' (x : ℝ) : ℝ := -(Real.exp (-x) / (1 - Real.exp (-x)))

lemma den_pos {x : ℝ} (hx : 0 < x) : 0 < 1 - Real.exp (-x) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx))

lemma kernel_pos (a : ℝ) {x : ℝ} (hx : 0 < x) :
    W a x 0 = ell x - a*x*ell' x := by
  have hp := den_pos hx
  have h0 := (Real.exp_pos x).ne'
  have h1 : 2 * (Real.cosh x - 1) = Real.exp x * (1 - Real.exp (-x))^2 := by
    rw [Real.cosh_eq, Real.exp_neg]
    field_simp
    ring
  have h2 : Real.cosh x - 1 ≠ 0 := by
    have h3 : 0 < 2 * (Real.cosh x - 1) := h1.symm ▸ mul_pos (Real.exp_pos x) (sq_pos_of_pos hp)
    linarith
  have h3 : Real.sinh x / (Real.cosh x - 1) =
      (1 + Real.exp (-x)) / (1 - Real.exp (-x)) := by
    apply (div_eq_div_iff h2 hp.ne').mpr
    rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
    field_simp
    ring
  rw [W, Real.cos_zero, abs_of_pos hx, h1, Real.log_mul h0 (pow_ne_zero 2 hp.ne'),
    Real.log_pow, Real.log_exp, mul_div_assoc, h3, ell, ell']
  push_cast
  field_simp
  ring

lemma kernel (a : ℝ) {x : ℝ} (hx : x ≠ 0) :
    W a x 0 = ell |x| - a * |x| * ell' |x| := by
  rw [← kernel_pos a (abs_pos.mpr hx)]
  rcases lt_or_gt_of_ne hx with h | h
  · rw [abs_of_neg h]
    unfold W
    rw [Real.cosh_neg, Real.sinh_neg, abs_neg]
    ring
  · rw [abs_of_pos h]

lemma dell {x : ℝ} (hx : 0 < x) : HasDerivAt ell (ell' x) x := by
  have h := ((((hasDerivAt_id' x).neg.exp).const_sub 1).log (den_pos hx).ne').neg
  simp only [mul_neg, mul_one, neg_neg, Pi.neg_apply] at h
  exact h

def gap {n : ℕ} (i j : Fin n) : ℝ := |(i.val : ℝ) - j.val|

lemma gap_bounds {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    1 ≤ gap i j ∧ gap i j ≤ n := by
  unfold gap
  have hi : (i.val:ℝ) < n := by exact_mod_cast i.isLt
  have hj : (j.val:ℝ) < n := by exact_mod_cast j.isLt
  have ha : 0 ≤ (i.val:ℝ) := Nat.cast_nonneg _
  have hb : 0 ≤ (j.val:ℝ) := Nat.cast_nonneg _
  have hn : i.val ≠ j.val := fun he => h (Fin.ext he)
  rcases lt_or_gt_of_ne hn with h'|h'
  · have : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast h'
    rw [abs_of_neg (by linarith)]
    constructor <;> linarith
  · have : (j.val:ℝ) + 1 ≤ i.val := by exact_mod_cast h'
    rw [abs_of_pos (by linarith)]
    constructor <;> linarith

def U (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ univ.erase i, ell (t * gap i j)

def U' (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ univ.erase i, ell' (t * gap i j) * gap i j

lemma dU (n : ℕ) {t : ℝ} (ht : 0 < t) : HasDerivAt (U n) (U' n t) t := by
  unfold U U'
  refine HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum (fun j hj => ?_))
  have hpos := zero_lt_one.trans_le (gap_bounds (mem_erase.mp hj).1.symm).1
  have h := (dell (mul_pos ht hpos)).comp t ((hasDerivAt_id' t).mul_const (gap i j))
  simpa only [one_mul,Function.comp_def] using h

def line (n : ℕ) (t : ℝ) (i : Fin n) : ℝ := t * i.val

lemma apart {n : ℕ} {t : ℝ} (ht : 0 < t) {i j : Fin n} (hne : i ≠ j) :
    line n t i ≠ line n t j := by
  intro he
  exact hne (Fin.ext (Nat.cast_injective (R := ℝ) (mul_left_cancel₀ ht.ne' he)))

lemma energy (n : ℕ) (a : ℝ) {t : ℝ} (ht : 0 < t) :
    E a (line n t) (fun _ => 0) = U n t - a*t*U' n t := by
  unfold E U U'
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [mul_sum, ← sum_sub_distrib, ← filter_ne, sum_filter]
  refine sum_congr rfl (fun j _ => ?_)
  by_cases h : i = j
  · simp [h]
  · rw [ite_eq_right h, ite_eq_left h, sub_zero, kernel a (sub_ne_zero.mpr (apart ht h))]
    unfold line gap
    rw [← mul_sub, abs_mul, abs_of_pos ht]
    ring

end Wall.Down
end

noncomputable section
namespace Wall.Down
open Real Finset Filter

lemma low_scalar {d : ℝ} (h : 0 < d) (hle : d ≤ 1) :
    exp (-1) ≤ ell d := by
  have he := exp_le_exp.mpr (neg_le_neg hle)
  unfold ell
  linarith [log_le_sub_one_of_pos (den_pos h)]

lemma high_scalar {r d : ℝ} (hr : 1 < r) (hd : log r ≤ d) :
    ell d ≤ (r-1)⁻¹ := by
  have hr0 := zero_lt_one.trans hr
  have h1 : exp (-d) ≤ r⁻¹ := by
    simpa only [exp_neg,exp_log hr0] using exp_le_exp.mpr (neg_le_neg hd)
  have h2 : 0 < 1 - r⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr)
  have h3 := den_pos ((log_pos hr).trans_le hd)
  have h4 : (1-exp (-d))⁻¹ ≤ (1-r⁻¹)⁻¹ := (inv_le_inv₀ h3 h2).mpr (by linarith)
  unfold ell
  rw [← log_inv]
  calc
    _ ≤ (1-exp (-d))⁻¹ - 1 := log_le_sub_one_of_pos (inv_pos.mpr h3)
    _ ≤ (1-r⁻¹)⁻¹ - 1 := by linarith
    _ = (r-1)⁻¹ := by
      have hne := (sub_pos.mpr hr).ne'
      rw [show 1-r⁻¹ = (r-1)/r by field_simp, inv_div]
      field_simp
      ring

lemma sum_const_off {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    ∑ i : Fin n, ∑ _j ∈ univ.erase i, r = (n:ℝ) * (((n:ℝ)-1)*r) := by
  simp [sum_const, card_erase_of_mem, Nat.cast_sub hn]

lemma low {n : ℕ} (hn : 1 ≤ n) :
    (n:ℝ) * (((n:ℝ)-1)*exp (-1)) ≤ U n (n:ℝ)⁻¹ := by
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← sum_const_off hn]
  refine sum_le_sum (fun i _ => sum_le_sum (fun j hj => ?_))
  obtain ⟨ha,hb⟩ := gap_bounds (mem_erase.mp hj).1.symm
  exact low_scalar (mul_pos (inv_pos.mpr hpos) (zero_lt_one.trans_le ha))
    ((inv_mul_le_iff₀ hpos).mpr (by rwa [mul_one]))

lemma high {n : ℕ} (hn : 1 < n) : U n (log n) ≤ (n:ℝ) := by
  have h1 : 1 < (n:ℝ) := by exact_mod_cast hn
  have h2 := sub_pos.mpr h1
  calc
    _ ≤ ∑ i : Fin n, ∑ _j ∈ univ.erase i, ((n:ℝ)-1)⁻¹ := by
      refine sum_le_sum (fun i _ => sum_le_sum (fun j hj => ?_))
      exact high_scalar h1 (le_mul_of_one_le_right (log_pos h1).le
        (gap_bounds (mem_erase.mp hj).1.symm).1)
    _ = (n:ℝ) := by rw [sum_const_off hn.le, mul_inv_cancel₀ h2.ne', mul_one]

end Wall.Down
end

noncomputable section
namespace Wall.Down
open Real Finset

def gauge (n : ℕ) (q t : ℝ) : ℝ := t^q * (U n t + n * log n)

lemma gauge_d (n : ℕ) {a q t : ℝ} (ht : 0 < t) (haq : a*q = -1) :
    HasDerivAt (gauge n q)
      (q*t^(q-1)*(E a (line n t) (fun _ => 0) + n * log n)) t := by
  have hu := (dU n ht).add_const ((n:ℝ)*log n)
  have hg := (Real.hasDerivAt_rpow_const (p := q) (Or.inl ht.ne')).fun_mul hu
  have he : t^q = t^(q-1)*t := by rw [Real.rpow_sub ht,Real.rpow_one,div_mul_cancel₀ _ ht.ne']
  rw [energy n a ht]
  convert hg using 1
  · rfl
  rw [he]
  linear_combination -(t^(q-1) * t * U' n t) * haq

lemma no_drop (n : ℕ) {a q : ℝ} (hq : 0 < q) (haq : a*q = -1)
    (h : ∀ t : ℝ, 0 < t → -(n:ℝ)*log n ≤ E a (line n t) (fun _ => 0)) :
    MonotoneOn (gauge n q) (Set.Ioi 0) := by
  let g := fun t : ℝ => q*t^(q-1)*(E a (line n t) (fun _ => 0) + n * log n)
  have hh : ∀ t : ℝ, 0 < t → HasDerivAt (gauge n q) (g t) t :=
    fun _ ht => gauge_d n ht haq
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Ioi _)
  · exact fun t ht => (hh t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hh t (interior_subset ht)).hasDerivWithinAt
  · intro t ht
    have ht' : 0 < t := interior_subset ht
    exact mul_nonneg (mul_pos hq (Real.rpow_pos_of_pos ht' _)).le (by linarith [h t ht'])

end Wall.Down
end

noncomputable section
namespace Wall
open Real Finset Filter

namespace Down

lemma gap_eventually {q : ℝ} (hq : q < 1) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 1 ≤ log n ∧
      (log n)^2 ≤ (exp (-1)/8) * (n:ℝ)^(1-q) := by
  have h := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (sub_pos.mpr hq)).bound
    (show 0 < exp (-1)/8 by positivity)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, ht.eventually
    (tendsto_log_atTop.eventually (eventually_ge_atTop 1)), ht.eventually h] with n hn hl hh
  refine ⟨hn,hl,?_⟩
  simpa only [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (log n)),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (1-q))] using hh

lemma high_gauge {q : ℝ} (hq : q < 1) {n : ℕ} (hn : 2 ≤ n) (hl : 1 ≤ log n) :
    gauge n q (log n) ≤ (n:ℝ) * (2 * (log n)^2) := by
  have hl0 := zero_le_one.trans hl
  have hq' : log n ^ q ≤ log n :=
    (Real.rpow_le_rpow_of_exponent_le hl hq.le).trans_eq (Real.rpow_one _)
  unfold gauge
  calc
    _ ≤ log n ^ q * ((n:ℝ) + n*log n) :=
      mul_le_mul_of_nonneg_left (by linarith [high (n := n) hn]) (Real.rpow_nonneg hl0 _)
    _ ≤ log n * ((n:ℝ) + n*log n) :=
      mul_le_mul_of_nonneg_right hq' (by positivity)
    _ ≤ (n:ℝ) * (2 * (log n)^2) := by
      have h := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Nat.cast_nonneg n) hl) hl0
      linarith

lemma low_gauge (q : ℝ) {n : ℕ} (hn : 2 ≤ n) (hl : 1 ≤ log n) :
    (n:ℝ) * (exp (-1)/2 * (n:ℝ)^(1-q)) ≤ gauge n q (n:ℝ)⁻¹ := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n:ℝ) := by linarith
  have hu : (n:ℝ) * (((n:ℝ)/2)*exp (-1)) ≤ U n (n:ℝ)⁻¹ := by
    refine le_trans ?_ (low (n := n) (by omega))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (by linarith) (exp_pos _).le) hpos.le
  unfold gauge
  calc
    _ = ((n:ℝ)⁻¹)^q * ((n:ℝ) * (((n:ℝ)/2)*exp (-1))) := by
      rw [Real.rpow_sub hpos, Real.rpow_one, Real.inv_rpow hpos.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hu.trans (le_add_of_nonneg_right (mul_nonneg hpos.le (zero_le_one.trans hl))))
      (by positivity)

end Down

theorem negative (a : ℝ) (ha : a < -1) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ x y : Fin n → ℝ, distinct x y ∧ E a x y < -(n:ℝ)*Real.log n := by
  let q := (-a)⁻¹
  have hb : 1 < -a := by linarith
  have hq : 0 < q := inv_pos.mpr (zero_lt_one.trans hb)
  have hq' : q < 1 := inv_lt_one_of_one_lt₀ hb
  have haq : a*q = -1 := by
    unfold q
    rw [inv_neg, mul_neg, mul_inv_cancel₀ (show a ≠ 0 by linarith)]
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Down.gap_eventually hq')
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨hn2,hl,he⟩ := hN n hn
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hpos := zero_lt_one.trans hn'
  have hd : Down.gauge n q (log n) < Down.gauge n q (n:ℝ)⁻¹ := by
    refine (Down.high_gauge hq' hn2 hl).trans_lt (lt_of_lt_of_le ?_ (Down.low_gauge q hn2 hl))
    apply mul_lt_mul_of_pos_left _ hpos
    have hgt := mul_pos (exp_pos (-1)) (Real.rpow_pos_of_pos hpos (1-q))
    linarith
  by_contra h
  have hh : ∀ t : ℝ, 0 < t →
      -(n:ℝ)*log n ≤ E a (Down.line n t) (fun _ => 0) := by
    intro t ht
    exact le_of_not_gt (fun hlt => h ⟨Down.line n t,fun _ => 0,
      fun _ _ hne => Or.inl (Down.apart ht hne),hlt⟩)
  exact (not_le.mpr hd) (Down.no_drop n hq haq hh (inv_pos.mpr hpos)
    (zero_lt_one.trans_le hl) ((inv_lt_one_of_one_lt₀ hn').le.trans hl))

end Wall
end

namespace Wall
noncomputable section
variable {n : ℕ}

theorem off_plane {x y : Fin n → ℝ} (hn : 1 ≤ n) (h : distinct x y)
    (hx : ∃ i j, x i ≠ x j) {a : ℝ} (ha : |a| ≤ 1) :
    -(n:ℝ)*Real.log n < E a x y := by
  obtain ⟨i,j,hij⟩ := hx
  obtain ⟨b,hb,hb',h0⟩ := hit_tile (y := y) hij
  have h1 := half_deriv (charge x y) (fun _ hz => (charge_deriv h hz).differentiableAt)
    (fun _ hz => strict_tile hn h hb h0 hz) ⟨b,hb,hb',blowup h hb h0⟩
  have h2 := (le_abs_self (a * (deriv (charge x y) 1).re)).trans
    ((abs_mul _ _).le.trans (mul_le_of_le_one_left (abs_nonneg _) ha))
  linarith [energy h a]

theorem low {a : ℝ} (ha : |a| ≤ 1) (hn : 1 ≤ n) (x y : Fin n → ℝ) (h : distinct x y) :
    -(n:ℝ)*Real.log n ≤ E a x y ∧
    (E a x y = -(n:ℝ)*Real.log n ↔ ∀ i j, x i = x j ∧ Real.cos ((n:ℝ)*(y i-y j)) = 1) := by
  by_cases hx : ∀ i j, x i = x j
  · have hd : distinct (fun _ => 0) y := by
      intro i j hij
      exact Or.inr ((h i j hij).resolve_left (not_not.mpr (hx i j)))
    have he : E a x y = E a (fun _ => 0) y := by
      have hs (i j) : x i - x j = 0 := sub_eq_zero.mpr (hx i j)
      simp only [E, hs, sub_self]
    rw [he]
    obtain ⟨h1,h2⟩ := planar hn a y hd
    exact ⟨h1,h2.trans ⟨fun hy i j => ⟨hx i j,hy i j⟩,fun hy i j => (hy i j).2⟩⟩
  · have hi := off_plane hn h (by push Not at hx; exact hx) ha
    exact ⟨hi.le,⟨fun he => (hi.ne' he).elim, fun he => (hx (fun i j => (he i j).1)).elim⟩⟩

end
end Wall

theorem Conjectures.EdgePublic.GeoWallSharpInterval : (by
  classical
  exact (let W := fun a x y : ℝ => (a*x*Real.sinh x/(Real.cosh x-Real.cos y)-
 Real.log (2*(Real.cosh x-Real.cos y))+(1-a)*|x|)/2

let distinct := fun {n : ℕ} (x y : Fin n → ℝ) =>
 ∀ i j, i ≠ j → x i ≠ x j ∨ Real.cos (y i-y j) ≠ 1
let E := fun (a : ℝ) {n : ℕ} (x y : Fin n → ℝ) =>
 ∑ i, ∑ j, if i = j then (0:ℝ) else W a (x i-x j) (y i-y j)

∀ a : ℝ, (|a| ≤ 1 → ∀ n : ℕ, 1 ≤ n → ∀ x y : Fin n → ℝ, distinct x y →
 let B := -(n:ℝ)*Real.log n
 B ≤ E a x y ∧ (E a x y = B ↔ ∀ i j, x i = x j ∧ Real.cos ((n:ℝ)*(y i-y j)) = 1)) ∧
 (1 < |a| → ∃ N : ℕ, ∀ n ≥ N, ∃ x y : Fin n → ℝ, distinct x y ∧ E a x y < -(n:ℝ)*Real.log n))) := by
  intro W distinct E a
  constructor
  · intro ha n hn x y hd
    exact Wall.low ha hn x y hd
  · intro ha
    rcases lt_abs.mp ha with h|h
    · exact Wall.positive_case h
    · exact Wall.negative a (by linarith)
