import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part020
import Conjectures.Erdos.P99.Part033
import Conjectures.Erdos.P99.Part035
import Conjectures.Erdos.P99.Part036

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

section -- E99Hoop.Cert.CircExp
open Real
namespace E99Hoop.PairCert.CT
noncomputable section
set_option maxRecDepth 100000 in
theorem horn_cons (x a : ℕ) (l : List ℕ) : horn x (a :: l) = a + x * horn x l := rfl
set_option maxRecDepth 100000 in
theorem horn_eq (x : ℕ) (l : List ℕ) : horn x l = ∑ i ∈ Finset.range l.length, l.getD i 0 * x ^ i := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [horn_cons, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.getD_cons_succ, pow_succ]
      ring
    · simp
set_option maxRecDepth 100000 in
theorem ex_ok : (ex0.length = 13 ∧ ex1.length = 13 ∧ ex2.length = 13 ∧ ex3.length = 13) ∧ f51 = Nat.factorial 51 ∧
    ∀ j < 13, ex0.getD j 0 * Nat.factorial (4 * j + 0) = f51 * 2 ^ (100 * (51 - (4 * j + 0))) ∧
      ex1.getD j 0 * Nat.factorial (4 * j + 1) = f51 * 2 ^ (100 * (51 - (4 * j + 1))) ∧
      ex2.getD j 0 * Nat.factorial (4 * j + 2) = f51 * 2 ^ (100 * (51 - (4 * j + 2))) ∧
      ex3.getD j 0 * Nat.factorial (4 * j + 3) = f51 * 2 ^ (100 * (51 - (4 * j + 3))) := by decide +kernel
set_option maxRecDepth 100000 in
def ser (Y : ℝ) (n r : ℕ) : ℝ := ∑ j ∈ Finset.range n, Y ^ (4 * j + r) / (Nat.factorial (4 * j + r) : ℝ)
set_option maxRecDepth 100000 in
theorem horn_ser (y : ℕ) (l : List ℕ) (r : ℕ) (hr : r ≤ 3) (h13 : l.length = 13)
    (hl : ∀ j < 13, l.getD j 0 * Nat.factorial (4 * j + r) = f51 * 2 ^ (100 * (51 - (4 * j + r)))) :
    ((horn (y * y * (y * y)) l : ℕ) : ℝ) * (y : ℝ) ^ r = (f51 : ℝ) * 2 ^ 5100 * ser ((y : ℝ) * u100) 13 r := by
  rw [horn_eq, h13, ser, Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < 13 := Finset.mem_range.1 hj
  have h1 := hl j hj'
  have h2 : ((l.getD j 0 : ℕ) : ℝ) * (Nat.factorial (4 * j + r) : ℝ) = (f51 : ℝ) * 2 ^ (100 * (51 - (4 * j + r))) := by exact_mod_cast h1
  have hf : (0 : ℝ) < (Nat.factorial (4 * j + r) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h3 : (2 : ℝ) ^ 5100 = 2 ^ (100 * (51 - (4 * j + r))) * (2 ^ 100) ^ (4 * j + r) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [mul_div_assoc', eq_div_iff hf.ne', h3, u100, mul_one_div, div_pow]
  have h4 : ((2 : ℝ) ^ 100) ^ (4 * j + r) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ two_ne_zero)
  push_cast
  calc _ = ((l.getD j 0 : ℕ) : ℝ) * (Nat.factorial (4 * j + r) : ℝ) * ((y : ℝ) ^ (4 * j) * (y : ℝ) ^ r) := by ring
    _ = _ := by
      rw [h2, ← pow_add]
      field_simp
set_option maxRecDepth 100000 in
theorem exp_ser (Y : ℝ) (n : ℕ) : ∑ m ∈ Finset.range (4 * n), ((Y : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ) =
    ((ser Y n 0 - ser Y n 2 : ℝ) : ℂ) + ((ser Y n 1 - ser Y n 3 : ℝ) : ℂ) * Complex.I := by
  induction n with
  | zero => simp [ser]
  | succ n ih =>
    have e : 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 := by ring
    have h4 : Complex.I ^ (4 * n) = 1 := by rw [pow_mul, Complex.I_pow_four, one_pow]
    have h3 : Complex.I ^ 3 = -Complex.I := Complex.I_pow_three
    have h2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have s : ∀ r : ℕ, ser Y (n + 1) r = ser Y n r + Y ^ (4 * n + r) / (Nat.factorial (4 * n + r) : ℝ) := fun r => Finset.sum_range_succ _ _
    have p0 : ((Y : ℂ) * Complex.I) ^ (4 * n) = (Y : ℂ) ^ (4 * n) := by rw [mul_pow, h4, mul_one]
    have p1 : ((Y : ℂ) * Complex.I) ^ (4 * n + 1) = (Y : ℂ) ^ (4 * n + 1) * Complex.I := by rw [mul_pow, pow_add Complex.I, h4]; ring
    have p2 : ((Y : ℂ) * Complex.I) ^ (4 * n + 1 + 1) = -(Y : ℂ) ^ (4 * n + 2) := by
      rw [show 4 * n + 1 + 1 = 4 * n + 2 by ring, mul_pow, pow_add Complex.I, h4, h2]; ring
    have p3 : ((Y : ℂ) * Complex.I) ^ (4 * n + 1 + 1 + 1) = -(Y : ℂ) ^ (4 * n + 3) * Complex.I := by
      rw [show 4 * n + 1 + 1 + 1 = 4 * n + 3 by ring, mul_pow, pow_add Complex.I, h4, h3]; ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, s, s, s, s, p0, p1, p2, p3]
    push_cast
    ring
set_option maxRecDepth 100000 in
def cw90 (w : Cs) : ℂ := (((w.c : ℝ) - 2 ^ 91 : ℝ) : ℂ) + (((w.s : ℝ) - 2 ^ 91 : ℝ) : ℂ) * Complex.I
set_option maxRecDepth 100000 in
theorem expCS_eq (y : ℕ) : expCS y = ⟨(horn (y * y * (y * y)) ex0 + exH - y * y * horn (y * y * (y * y)) ex2) / exD,
    (y * horn (y * y * (y * y)) ex1 + exH - y * (y * y) * horn (y * y * (y * y)) ex3) / exD⟩ := rfl
set_option maxRecDepth 100000 in
theorem exD_eq : exD = f51 * 2 ^ 5010 := rfl
set_option maxRecDepth 100000 in
theorem exH_eq : exH = exD * 2 ^ 91 := by unfold exH; simp only [k_mul, k_pow]
set_option maxRecDepth 100000 in
theorem quot_ap {A B f : ℕ} {Q : ℝ} (hf : 0 < f) (h : (A : ℝ) - B = (f : ℝ) * 2 ^ 5100 * Q) (hQ : -2 ≤ Q) :
    |(((A + f * 2 ^ 5010 * 2 ^ 91 - B) / (f * 2 ^ 5010) : ℕ) : ℝ) - 2 ^ 91 - 2 ^ 90 * Q| ≤ 1 := by
  have hD : (0 : ℝ) < (f : ℝ) * 2 ^ 5010 := by
    have : (0 : ℝ) < f := by exact_mod_cast hf
    exact mul_pos this (pow_pos two_pos _)
  have e0 : (2 : ℝ) ^ 5100 = 2 ^ 5010 * 2 ^ 90 := by rw [← pow_add]
  have e1 : (A : ℝ) - B = (f : ℝ) * 2 ^ 5010 * (2 ^ 90 * Q) := by rw [h, e0]; ring
  have hle : B ≤ A + f * 2 ^ 5010 * 2 ^ 91 := by
    have h1 : (B : ℝ) ≤ A + f * 2 ^ 5010 * 2 ^ 91 := by
      have h2 : (f : ℝ) * 2 ^ 5010 * (2 ^ 90 * (-2)) ≤ (f : ℝ) * 2 ^ 5010 * (2 ^ 90 * Q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ (by positivity)) hD.le
      rw [← e1] at h2
      have h3 : (f : ℝ) * 2 ^ 5010 * (2 ^ 90 * (-2)) = -(f * 2 ^ 5010 * 2 ^ 91) := by ring
      rw [h3] at h2
      linarith
    exact_mod_cast h1
  have hDn : 0 < f * 2 ^ 5010 := Nat.mul_pos hf (Nat.pow_pos (by norm_num))
  have k1 := Nat.div_mul_le_self (A + f * 2 ^ 5010 * 2 ^ 91 - B) (f * 2 ^ 5010)
  have k2 := Nat.lt_div_mul_add (a := A + f * 2 ^ 5010 * 2 ^ 91 - B) hDn
  have c1 : (((A + f * 2 ^ 5010 * 2 ^ 91 - B) / (f * 2 ^ 5010) : ℕ) : ℝ) * (f * 2 ^ 5010) ≤ ((A + f * 2 ^ 5010 * 2 ^ 91 - B : ℕ) : ℝ) := by exact_mod_cast k1
  have c2 : ((A + f * 2 ^ 5010 * 2 ^ 91 - B : ℕ) : ℝ) < (((A + f * 2 ^ 5010 * 2 ^ 91 - B) / (f * 2 ^ 5010) : ℕ) : ℝ) * (f * 2 ^ 5010) + f * 2 ^ 5010 := by exact_mod_cast k2
  have c3 : ((A + f * 2 ^ 5010 * 2 ^ 91 - B : ℕ) : ℝ) = (f : ℝ) * 2 ^ 5010 * (2 ^ 91 + 2 ^ 90 * Q) := by
    rw [Nat.cast_sub hle, mul_add, ← e1]
    push_cast
    ring
  rw [c3] at c1 c2
  generalize (((A + f * 2 ^ 5010 * 2 ^ 91 - B) / (f * 2 ^ 5010) : ℕ) : ℝ) = N at *
  generalize (f : ℝ) * 2 ^ 5010 = D at *
  have d1 : N ≤ 2 ^ 91 + 2 ^ 90 * Q := by
    refine le_of_mul_le_mul_left ?_ hD
    linarith
  have d2 : 2 ^ 91 + 2 ^ 90 * Q < N + 1 := by
    refine lt_of_mul_lt_mul_left ?_ hD.le
    linarith
  rw [abs_le]
  constructor <;> linarith
set_option maxRecDepth 100000 in
theorem norm_le_two {a b : ℝ} {e : ℝ} (h1 : |a| ≤ e) (h2 : |b| ≤ e) : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ≤ 2 * e := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith
set_option maxRecDepth 100000 in
theorem ser_ap {Y : ℝ} (hY0 : 0 ≤ Y) (hy : Y ≤ 63 / 10) :
    ‖Complex.exp ((Y : ℂ) * Complex.I) - (((ser Y 13 0 - ser Y 13 2 : ℝ) : ℂ) + ((ser Y 13 1 - ser Y 13 3 : ℝ) : ℂ) * Complex.I)‖ ≤ 11600 * u100 ∧
      -2 ≤ ser Y 13 0 - ser Y 13 2 ∧ -2 ≤ ser Y 13 1 - ser Y 13 3 := by
  have hn : ‖(Y : ℂ) * Complex.I‖ = Y := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hY0]
  have hE := Complex.exp_bound' (x := (Y : ℂ) * Complex.I) (n := 4 * 13) (by
    rw [hn, div_le_iff₀ (by exact_mod_cast Nat.succ_pos _)]
    have h53 : (((4 * 13 : ℕ).succ : ℕ) : ℝ) = 53 := by norm_num
    rw [h53]
    linarith)
  rw [hn, exp_ser] at hE
  have hE2 : Y ^ (4 * 13) / (Nat.factorial (4 * 13) : ℝ) * 2 ≤ 11600 * u100 := by
    have h1 : Y ^ (4 * 13) ≤ (63 / 10) ^ (4 * 13) := pow_le_pow_left₀ hY0 hy _
    have h2 : (0 : ℝ) < (Nat.factorial (4 * 13) : ℝ) := by exact_mod_cast Nat.factorial_pos _
    calc Y ^ (4 * 13) / (Nat.factorial (4 * 13) : ℝ) * 2 ≤ (63 / 10) ^ (4 * 13) / (Nat.factorial (4 * 13) : ℝ) * 2 := by gcongr
      _ ≤ 11600 * u100 := by
        unfold u100
        norm_num [Nat.factorial]
  have hE3 := hE.trans hE2
  have hs : 11600 * u100 ≤ 1 := by unfold u100; norm_num
  have hexp : Complex.exp ((Y : ℂ) * Complex.I) = ((Real.cos Y : ℝ) : ℂ) + ((Real.sin Y : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hre := (Complex.abs_re_le_norm _).trans (hE3.trans hs)
  have him := (Complex.abs_im_le_norm _).trans (hE3.trans hs)
  rw [hexp] at hre him
  generalize ser Y 13 0 - ser Y 13 2 = C at *
  generalize ser Y 13 1 - ser Y 13 3 = S at *
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add] at hre him
  refine ⟨hE3, ?_, ?_⟩
  · have := le_abs_self (Real.cos Y - C)
    have := Real.neg_one_le_cos Y
    linarith
  · have := le_abs_self (Real.sin Y - S)
    have := Real.neg_one_le_sin Y
    linarith
set_option maxRecDepth 100000 in
theorem expCS_ap {y : ℕ} (hy : (y : ℝ) * u100 ≤ 63 / 10) :
    ‖cw90 (expCS y) / 2 ^ 90 - Complex.exp (((y : ℝ) * u100 : ℝ) * Complex.I)‖ ≤ 14000 * u100 := by
  have hu := u100_pos
  obtain ⟨⟨l0, l1, l2, l3⟩, hf, hl⟩ := ex_ok
  have hfpos : 0 < f51 := by rw [hf]; exact Nat.factorial_pos _
  have s0 := horn_ser y ex0 0 (by norm_num) l0 fun j hj => (hl j hj).1
  have s1 := horn_ser y ex1 1 (by norm_num) l1 fun j hj => (hl j hj).2.1
  have s2 := horn_ser y ex2 2 (by norm_num) l2 fun j hj => (hl j hj).2.2.1
  have s3 := horn_ser y ex3 3 (by norm_num) l3 fun j hj => (hl j hj).2.2.2
  obtain ⟨hE3, q0, q1⟩ := ser_ap (mul_nonneg (Nat.cast_nonneg y) hu.le) hy
  generalize (y : ℝ) * u100 = Y at *
  have hc : |((expCS y).c : ℝ) - 2 ^ 91 - 2 ^ 90 * (ser Y 13 0 - ser Y 13 2)| ≤ 1 := by
    rw [expCS_eq, exH_eq, exD_eq]
    refine quot_ap hfpos ?_ q0
    rw [mul_sub, ← s0, ← s2]
    push_cast
    ring
  have hsn : |((expCS y).s : ℝ) - 2 ^ 91 - 2 ^ 90 * (ser Y 13 1 - ser Y 13 3)| ≤ 1 := by
    rw [expCS_eq, exH_eq, exD_eq]
    refine quot_ap hfpos ?_ q1
    rw [mul_sub, ← s1, ← s3]
    push_cast
    ring
  generalize ser Y 13 0 - ser Y 13 2 = C at *
  generalize ser Y 13 1 - ser Y 13 3 = S at *
  have h90 : (1 : ℝ) / 2 ^ 90 = 1024 * u100 := by unfold u100; norm_num
  have hR : ‖cw90 (expCS y) / 2 ^ 90 - ((C : ℂ) + (S : ℂ) * Complex.I)‖ ≤ 2 * (1024 * u100) := by
    have e : cw90 (expCS y) / 2 ^ 90 - ((C : ℂ) + (S : ℂ) * Complex.I) =
        (((((expCS y).c : ℝ) - 2 ^ 91 - 2 ^ 90 * C) / 2 ^ 90 : ℝ) : ℂ) + (((((expCS y).s : ℝ) - 2 ^ 91 - 2 ^ 90 * S) / 2 ^ 90 : ℝ) : ℂ) * Complex.I := by
      unfold cw90
      push_cast
      field_simp
      ring
    rw [e, ← h90]
    refine norm_le_two ?_ ?_
    · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 90)]; gcongr
    · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 90)]; gcongr
  have h3 := norm_sub_le_norm_sub_add_norm_sub (cw90 (expCS y) / 2 ^ 90) ((C : ℂ) + (S : ℂ) * Complex.I) (Complex.exp ((Y : ℂ) * Complex.I))
  rw [norm_sub_rev] at hE3
  linarith
set_option maxRecDepth 100000 in
theorem toP_cx (w : Cs) : Cx (toP w) (cw90 w) := by
  have hle : 2 ^ 91 * (rX + 1) ≤ rM := by
    rw [rM_eq, rX_eq, show (2 : ℕ) ^ 1800 * 2 ^ 1800 = 2 ^ 91 * (2 ^ 1709 * 2 ^ 1800) by rw [← mul_assoc, ← pow_add 2 91 1709]]
    refine (Nat.mul_le_mul_left _ ?_).trans (Nat.le_succ _)
    calc 2 ^ 1800 + 1 ≤ 2 ^ 1800 + 2 ^ 1800 := Nat.add_le_add_left Nat.one_le_two_pow _
      _ = 2 * 2 ^ 1800 := by ring
      _ ≤ 2 ^ 1709 * 2 ^ 1800 := Nat.mul_le_mul_right _ (by calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ 1709 := Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have h1 := ((Cx.nat w.c).add ((Cx.nat w.s).mul Cx.X)).add (((Cx.nat (2 ^ 91)).mul (Cx.X.add (Cx.nat 1))).neg hle)
  refine Cx.congr h1 ?_
  unfold cw90
  push_cast
  ring
set_option maxRecDepth 100000 in
theorem toN_cx (w : Cs) : Cx (toN w) ((starRingEnd ℂ) (cw90 w)) := by
  have hle : 2 ^ 91 ≤ rM := by
    rw [rM_eq']
    have h : 2 ^ 91 ≤ 2 ^ 3600 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    exact Nat.le_add_right_of_le h
  have hz : (starRingEnd ℂ) (cw90 w) = (w.c : ℂ) + w.s * (-Complex.I) + (-((2 ^ 91 : ℕ) : ℂ) + ((2 ^ 91 : ℕ) : ℂ) * Complex.I) := by
    unfold cw90
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hb : Nat.pow 2 91 = 2 ^ 91 := rfl
  rw [hz]
  unfold toN
  rw [hb]
  generalize 2 ^ 91 = b at *
  exact ((Cx.nat w.c).add ((Cx.nat w.s).mul Cx.Y)).add (((Cx.nat b).neg hle).add ((Cx.nat b).mul Cx.X))
set_option maxRecDepth 100000 in
theorem csTab_head : csTab.head?.map (fun t : Cs => t.s) = some 165935075541487390153681296415 := by decide +kernel
set_option maxRecDepth 100000 in
theorem pi_near : |(ckA2 : ℝ) * u100 - 2 * π| ≤ 500 * u100 := by
  obtain ⟨t, l, htl⟩ : ∃ t l, csTab = t :: l := by
    rcases h : csTab with _ | ⟨t, l⟩
    · have := csTab_len
      rw [h] at this
      exact absurd this (by norm_num)
    · exact ⟨t, l, rfl⟩
  have hs := csTab_head
  have hg := csTab_good
  rw [htl] at hs hg
  have hs' : t.s = 165935075541487390153681296415 := by simpa using hs
  have h1 := (parts_of_norm hg.1).2
  rw [hs'] at h1
  have hθ0 : 0 < π / 6 / 2 ^ 62 := by have := Real.pi_pos; positivity
  have hθ1 : π / 6 / 2 ^ 62 ≤ 1 / 2 ^ 62 := by
    have := Real.pi_lt_d2
    gcongr
    linarith
  have hpi : 2 * π = 12 * 2 ^ 62 * (π / 6 / 2 ^ 62) := by field_simp; ring
  rw [hpi]
  generalize π / 6 / 2 ^ 62 = θ at *
  have h2 := Real.sin_lt hθ0
  have h3 := Real.sin_gt_sub_cube hθ0
  have h4 : θ ^ 3 ≤ (1 / 2 ^ 62) ^ 3 := pow_le_pow_left₀ hθ0.le hθ1 3
  have h5 := abs_le.1 h1
  have hk : (ckA2 : ℝ) = 7964883625991394727376702227904 := by norm_num [ckA2]
  rw [hk]
  unfold uu at h5
  unfold u100
  push_cast at h5
  norm_num at h4 h5 ⊢
  rw [abs_le]
  constructor <;> linarith [h5.1, h5.2]
set_option maxRecDepth 100000 in
theorem sqrt3_near : 2302290423542423760813183247545055291 / 2 ^ 120 ≤ √3 ∧ √3 ≤ 2302290423542423760813183247545055292 / 2 ^ 120 := by
  constructor
  · exact Real.le_sqrt_of_sq_le (by norm_num)
  · exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
theorem two_pi_div_sqrt3 : 2 * π / √3 = 2 * π * √3 / 3 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √3 := by positivity
  field_simp
  linarith
set_option maxRecDepth 100000 in
theorem kB_near : |(ckB2 : ℝ) * u100 - 2 * π / √3| ≤ 500 * u100 := by
  rw [two_pi_div_sqrt3]
  obtain ⟨a1, a2⟩ := abs_le.1 pi_near
  obtain ⟨b1, b2⟩ := sqrt3_near
  have hp := Real.pi_pos
  have hk : (ckA2 : ℝ) = 7964883625991394727376702227904 := by norm_num [ckA2]
  have hk' : (ckB2 : ℝ) = 4598527705530174284341139963231 := by norm_num [ckB2]
  rw [hk] at a1 a2
  rw [hk']
  unfold u100 at *
  have c1 : 2 * π * √3 ≤ ((7964883625991394727376702227904 + 500) * (1 / 2 ^ 100)) * (2302290423542423760813183247545055292 / 2 ^ 120) :=
    mul_le_mul (by linarith) b2 (Real.sqrt_nonneg 3) (by norm_num)
  have c2 : ((7964883625991394727376702227904 - 500) * (1 / 2 ^ 100)) * (2302290423542423760813183247545055291 / 2 ^ 120) ≤ 2 * π * √3 :=
    mul_le_mul (by linarith) b1 (by norm_num) (by linarith)
  norm_num at c1 c2 ⊢
  rw [abs_le]
  constructor <;> linarith
set_option maxRecDepth 100000 in
theorem kC_near : |(ckC2 : ℝ) * u100 - π * √3| ≤ 500 * u100 := by
  obtain ⟨a1, a2⟩ := abs_le.1 pi_near
  obtain ⟨b1, b2⟩ := sqrt3_near
  have hp := Real.pi_pos
  have hk : (ckA2 : ℝ) = 7964883625991394727376702227904 := by norm_num [ckA2]
  have hk' : (ckC2 : ℝ) = 6897791558295261426511709944847 := by norm_num [ckC2]
  rw [hk] at a1 a2
  rw [hk']
  unfold u100 at *
  have c1 : 2 * π * √3 ≤ ((7964883625991394727376702227904 + 500) * (1 / 2 ^ 100)) * (2302290423542423760813183247545055292 / 2 ^ 120) :=
    mul_le_mul (by linarith) b2 (Real.sqrt_nonneg 3) (by norm_num)
  have c2 : ((7964883625991394727376702227904 - 500) * (1 / 2 ^ 100)) * (2302290423542423760813183247545055291 / 2 ^ 120) ≤ 2 * π * √3 :=
    mul_le_mul (by linarith) b1 (by norm_num) (by linarith)
  norm_num at c1 c2 ⊢
  rw [abs_le]
  constructor <;> linarith
set_option maxRecDepth 100000 in
theorem kappa_le : 2 * π / √3 ≤ 2 * π := div_le_self (by have := Real.pi_pos; linarith) (Real.one_le_sqrt.2 (by norm_num))
set_option maxRecDepth 100000 in
theorem arg_ap {K c : ℕ} {κ C : ℝ} (hK : |(K : ℝ) * u100 - κ| ≤ 500 * u100) (h0 : 0 ≤ κ) (h1 : κ ≤ 2 * π) (hC1 : C ≤ 1) (hC0 : 0 ≤ C)
    (hc : |(c : ℝ) / 2 ^ 90 - C| ≤ 1025 * u100) : |((Nat.shiftRight (Nat.mul K c) 90 : ℕ) : ℝ) * u100 - κ * C| ≤ 7000 * u100 := by
  have hu := u100_pos
  have hκ : κ ≤ 6284 / 1000 := by have := Real.pi_lt_d4; norm_num at this ⊢; linarith
  have e : (Nat.shiftRight (Nat.mul K c) 90 : ℕ) = K * c / 2 ^ 90 := Nat.shiftRight_eq_div_pow _ _
  rw [e]
  have k1 := Nat.div_mul_le_self (K * c) (2 ^ 90)
  have k2 := Nat.lt_div_mul_add (a := K * c) (b := 2 ^ 90) (by positivity)
  have c1 : ((K * c / 2 ^ 90 : ℕ) : ℝ) * 2 ^ 90 ≤ (K : ℝ) * c := by exact_mod_cast k1
  have c2 : (K : ℝ) * c < ((K * c / 2 ^ 90 : ℕ) : ℝ) * 2 ^ 90 + 2 ^ 90 := by exact_mod_cast k2
  generalize ((K * c / 2 ^ 90 : ℕ) : ℝ) = N at *
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (c : ℝ) / 2 ^ 90 := ⟨_, rfl⟩
  have hg' : (c : ℝ) = g * 2 ^ 90 := by rw [hg]; field_simp
  rw [← hg] at hc
  rw [hg', ← mul_assoc] at c1 c2
  have d1 : N ≤ K * g := le_of_mul_le_mul_right c1 (by positivity)
  have d2 : (K : ℝ) * g - 1 ≤ N := by
    refine le_of_mul_le_mul_right (a := (2 : ℝ) ^ 90) ?_ (by positivity)
    linarith
  have t1 : |((K : ℝ) * u100 - κ) * g| ≤ 500 * u100 * (1 + 1 / 1000) := by
    rw [abs_mul]
    refine mul_le_mul hK ?_ (abs_nonneg _) (by positivity)
    have h5 : 1025 * u100 ≤ 1 / 1000 := by unfold u100; norm_num
    have := abs_le.1 hc
    rw [abs_le]
    constructor <;> linarith [this.1, this.2]
  have t2 : |κ * (g - C)| ≤ 6284 / 1000 * (1025 * u100) := by
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul hκ hc (abs_nonneg _) (by norm_num)
  have e1 : ((K : ℝ) * u100 - κ) * g + κ * (g - C) = K * g * u100 - κ * C := by ring
  have m1 := mul_le_mul_of_nonneg_right d1 hu.le
  have m2 := mul_le_mul_of_nonneg_right d2 hu.le
  have t1' := abs_le.1 t1
  have t2' := abs_le.1 t2
  rw [abs_le]
  constructor <;> linarith [t1'.1, t1'.2, t2'.1, t2'.2]
set_option maxRecDepth 100000 in
theorem exp_lip (x y : ℝ) : ‖Complex.exp ((x : ℝ) * Complex.I) - Complex.exp ((y : ℝ) * Complex.I)‖ ≤ |x - y| := by
  have h1 : Complex.exp ((x : ℝ) * Complex.I) - Complex.exp ((y : ℝ) * Complex.I) =
      Complex.exp ((y : ℝ) * Complex.I) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le
set_option maxRecDepth 100000 in
theorem expP_ap {K c : ℕ} {κ C : ℝ} (hK : |(K : ℝ) * u100 - κ| ≤ 500 * u100) (h0 : 0 ≤ κ) (h1 : κ ≤ 2 * π) (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    (hc : |(c : ℝ) / 2 ^ 90 - C| ≤ 1025 * u100) :
    Ax (toP (expCS (Nat.shiftRight (Nat.mul K c) 90))) 90 (Complex.exp ((κ * C : ℝ) * Complex.I)) 21000 ∧
      Ax (toN (expCS (Nat.shiftRight (Nat.mul K c) 90))) 90 (Complex.exp ((-(κ * C) : ℝ) * Complex.I)) 21000 := by
  have ha := arg_ap hK h0 h1 hC1 hC0 hc
  generalize Nat.shiftRight (Nat.mul K c) 90 = y at *
  have hy : (y : ℝ) * u100 ≤ 63 / 10 := by
    have h2 : κ * C ≤ 6284 / 1000 := by
      have := Real.pi_lt_d4
      norm_num at this
      calc κ * C ≤ κ * 1 := mul_le_mul_of_nonneg_left hC1 h0
        _ ≤ 6284 / 1000 := by linarith
    have h3 : 7000 * u100 ≤ 1 / 1000 := by unfold u100; norm_num
    have := (abs_le.1 ha).2
    linarith
  have h4 := expCS_ap hy
  have h5 := (exp_lip ((y : ℝ) * u100) (κ * C)).trans ha
  have h6 : ‖cw90 (expCS y) / 2 ^ 90 - Complex.exp ((κ * C : ℝ) * Complex.I)‖ ≤ (21000 : ℕ) * u100 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp (((y : ℝ) * u100 : ℝ) * Complex.I)) _).trans ?_
    rw [show ((21000 : ℕ) : ℝ) = 21000 by norm_num]
    linarith
  refine ⟨⟨_, toP_cx _, h6⟩, ⟨_, toN_cx _, ?_⟩⟩
  have h7 : (starRingEnd ℂ) (cw90 (expCS y)) / 2 ^ 90 - Complex.exp ((-(κ * C) : ℝ) * Complex.I) =
      (starRingEnd ℂ) (cw90 (expCS y) / 2 ^ 90 - Complex.exp ((κ * C : ℝ) * Complex.I)) := by
    rw [map_sub, map_div₀, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, map_pow, Complex.conj_ofNat]
    congr 2
    push_cast
    ring
  rw [h7, Complex.norm_conj]
  exact h6
end
end E99Hoop.PairCert.CT
end

section -- E99Hoop.Cert.RealsArc
open Real
namespace E99Hoop.PairCert
noncomputable section
set_option maxRecDepth 4000 in
theorem andB_iff {a b : Bool} : andB a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> simp [andB]
set_option maxRecDepth 4000 in
theorem orB_iff {a b : Bool} : orB a b = true ↔ a = true ∨ b = true := by cases a <;> cases b <;> simp [orB]
set_option maxRecDepth 4000 in
theorem ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩
set_option maxRecDepth 4000 in
theorem allL_mem {α : Type} (f : α → Bool) : ∀ l : List α, allL f l = true → ∀ x ∈ l, f x = true
  | [], _, x, hx => by simp at hx
  | a :: l, h, x, hx => by
    have h' : andB (f a) (allL f l) = true := h
    rw [andB_iff] at h'
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h'.1
    · exact allL_mem f l h'.2 x hx
set_option maxRecDepth 4000 in
theorem lenL_eq {α : Type} : ∀ l : List α, lenL l = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (lenL_eq l)
set_option maxRecDepth 4000 in
theorem lower {v : ℕ} {c : ℝ} (h : |(v : ℝ) * uu - c| ≤ 512 * uu) (h0 : 0 ≤ c) : ((v - 1024 : ℕ) : ℝ) * uu ≤ c := by
  have hu := uu_pos
  rw [sub_cast]
  have h1 := (abs_le.1 h).2
  rcases le_total ((v : ℝ) - ((1024 : ℕ) : ℝ)) 0 with h2 | h2
  · rw [max_eq_right h2, zero_mul]; exact h0
  · rw [max_eq_left h2]
    push_cast
    linarith
set_option maxRecDepth 4000 in
theorem upper {v : ℕ} {c : ℝ} (h : |(v : ℝ) * uu - c| ≤ 512 * uu) : c ≤ ((v + 1024 : ℕ) : ℝ) * uu := by
  have hu := uu_pos
  have h1 := (abs_le.1 h).1
  push_cast
  linarith
set_option maxRecDepth 4000 in
theorem circR_mul {α : ℝ} (y : ℝ) : circR α * y = y / (2 * Real.sin α) := by unfold circR; ring
set_option maxRecDepth 4000 in
theorem arcOK_sound {J sa s B : ℕ} {α σ : ℝ} (hJ : J ≤ 62) (hα : 1 / 2 ≤ Real.sin α) (ha : |(sa : ℝ) * uu - Real.sin α| ≤ 512 * uu) (hσ : 0 ≤ σ)
    (hs : |(s : ℝ) * uu - σ| ≤ 512 * uu) (h : arcOK (tabAt J) J sa s B = true) :
    B + 1 ≤ 3 * 2 ^ J ∧ |π / 6 * ((B : ℝ) / 2 ^ J) - Real.arccos (circR α * σ)| ≤ π / 6 * (((1 : ℕ) : ℝ) / 2 ^ J) := by
  have hu := uu_pos
  have hu' := uu_small
  have hpi := Real.pi_pos
  obtain ⟨g1, g2⟩ := tabAt_good hJ
  obtain ⟨t, l, htl⟩ : ∃ t l, tabAt J = t :: l := by
    cases hT : tabAt J with
    | nil => rw [hT] at g2; simp at g2
    | cons t l => exact ⟨t, l, rfl⟩
  have ht : ‖cv t - zz (π / 6 / 2 ^ J)‖ ≤ 5 * uu := by rw [htl] at g1; exact g1.1
  have hn : nthL (Cs.mk 0 0) (tabAt J) 0 = t := by rw [htl]; rfl
  unfold arcOK at h
  rw [hn] at h
  set w : Cs := csGo (tabAt J) B with hwdef
  rw [andB_iff, andB_iff, orB_iff] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h1' : B + 1 ≤ 3 * 2 ^ J := ble_iff.1 h1
  have h2' : 2 * (sa + 1024) * ((rotC t w).c + 1024) ≤ (s - 1024) * 2 ^ 160 := ble_iff.1 h2
  clear h1 h2
  have h6 : 2 * ((sa + 1024 : ℕ) : ℝ) * (((rotC t w).c + 1024 : ℕ) : ℝ) ≤ ((s - 1024 : ℕ) : ℝ) * 2 ^ 160 := by exact_mod_cast h2'
  have h7 : 2 * (((sa + 1024 : ℕ) : ℝ) * uu) * ((((rotC t w).c + 1024 : ℕ) : ℝ) * uu) ≤ ((s - 1024 : ℕ) : ℝ) * uu := by
    calc _ = 2 * ((sa + 1024 : ℕ) : ℝ) * (((rotC t w).c + 1024 : ℕ) : ℝ) * (uu * uu) := by ring
      _ ≤ ((s - 1024 : ℕ) : ℝ) * 2 ^ 160 * (uu * uu) := mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = ((s - 1024 : ℕ) : ℝ) * uu * (uu * 2 ^ 160) := by ring
      _ = _ := by rw [uu_mul, mul_one]
  clear h2' h6
  refine ⟨h1', ?_⟩
  have hw : ‖cv w - zz (π / 6 * (B / 2 ^ J))‖ ≤ 512 * uu := csAt_err hJ (by omega)
  have hp : (0 : ℝ) < 2 ^ J := by positivity
  set δ : ℝ := π / 6 / 2 ^ J with hδ
  set θ : ℝ := π / 6 * ((B : ℝ) / 2 ^ J) with hθ
  have hδ0 : 0 < δ := by positivity
  have hθ0 : 0 ≤ θ := mul_nonneg (div_nonneg hpi.le (by norm_num)) (div_nonneg (Nat.cast_nonneg _) hp.le)
  have hsum : θ + δ ≤ π / 2 := by
    have e : θ + δ = π / 6 * (((B : ℝ) + 1) / 2 ^ J) := by rw [hθ, hδ]; ring
    have h4 : ((B : ℝ) + 1) / 2 ^ J ≤ 3 := by rw [div_le_iff₀ hp]; exact_mod_cast h1'
    rw [e]
    nlinarith
  have e1 : π / 6 * (((1 : ℕ) : ℝ) / 2 ^ J) = δ := by rw [hδ, Nat.cast_one]; ring
  rw [e1, circR_mul]
  have hx : 0 < 2 * Real.sin α := by linarith
  have a1 := upper ha
  have a2 := lower ha (by linarith)
  have b1 := upper hs
  have b2 := lower hs hσ
  have k1 : Real.cos (θ + δ) ≤ (((rotC t w).c + 1024 : ℕ) : ℝ) * uu := by
    have h5 := (parts_of_norm (rotC_err hδ0.le hθ0 hsum hw ht (by linarith))).1
    have h6 := (abs_le.1 h5).1
    push_cast
    linarith
  have k2 : Real.cos (θ + δ) ≤ σ / (2 * Real.sin α) := by
    rw [le_div_iff₀ hx]
    have hc : 0 ≤ Real.cos (θ + δ) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hsum
    have h8 : Real.cos (θ + δ) * Real.sin α ≤ (((rotC t w).c + 1024 : ℕ) : ℝ) * uu * (((sa + 1024 : ℕ) : ℝ) * uu) :=
      mul_le_mul k1 a1 (by linarith) (by positivity)
    linarith
  have k3 : Real.arccos (σ / (2 * Real.sin α)) ≤ θ + δ := by
    have := Real.arccos_le_arccos k2
    rwa [Real.arccos_cos (by linarith) (by linarith)] at this
  have k4 : θ - δ ≤ Real.arccos (σ / (2 * Real.sin α)) := by
    rcases h3 with h3 | h3
    · have hB : B = 0 := Nat.eq_of_beq_eq_true h3
      have : θ = 0 := by rw [hθ, hB]; simp
      linarith [Real.arccos_nonneg (σ / (2 * Real.sin α))]
    · rcases Nat.eq_zero_or_pos B with hB | hB
      · have : θ = 0 := by rw [hθ, hB]; simp
        linarith [Real.arccos_nonneg (σ / (2 * Real.sin α))]
      have h3' : (s + 1024) * 2 ^ 160 ≤ 2 * (sa - 1024) * ((w.c * t.c + w.s * t.s) >>> 160 - 1024) := ble_iff.1 h3
      clear h3
      set X : ℕ := (w.c * t.c + w.s * t.s) >>> 160
      have h6 : ((s + 1024 : ℕ) : ℝ) * 2 ^ 160 ≤ 2 * ((sa - 1024 : ℕ) : ℝ) * ((X - 1024 : ℕ) : ℝ) := by exact_mod_cast h3'
      clear h3'
      have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
      have hd : 0 ≤ θ - δ := by
        have e : θ - δ = π / 6 * (((B : ℝ) - 1) / 2 ^ J) := by rw [hθ, hδ]; ring
        rw [e]
        have : 0 ≤ (B : ℝ) - 1 := by linarith
        positivity
      have hc : 0 ≤ Real.cos (θ - δ) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
      have m1 : ‖(starRingEnd ℂ) (cv t) - zz (-δ)‖ ≤ 5 * uu := by
        have hcj : (starRingEnd ℂ) (zz δ) = zz (-δ) := by
          apply Complex.ext <;> simp [zz]
        have e : (starRingEnd ℂ) (cv t) - zz (-δ) = (starRingEnd ℂ) (cv t - zz δ) := by
          rw [map_sub, hcj]
        rw [e, Complex.norm_conj]
        exact ht
      have m2 := mul_err (norm_zz θ) (norm_zz (-δ)) hw m1
      rw [zz_mul, ← sub_eq_add_neg] at m2
      have m3 := (abs_le.1 ((Complex.abs_re_le_norm _).trans m2)).2
      have e2 : (cv w * (starRingEnd ℂ) (cv t) - zz (θ - δ)).re = ((w.c * t.c + w.s * t.s : ℕ) : ℝ) * uu * uu - Real.cos (θ - δ) := by
        simp only [cv, zz, Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        push_cast
        ring
      rw [e2] at m3
      have m4 := (shift_err (w.c * t.c + w.s * t.s)).2
      have m5 : (X : ℝ) * uu ≤ Real.cos (θ - δ) + 1024 * uu := by nlinarith
      have m6 : ((X - 1024 : ℕ) : ℝ) * uu ≤ Real.cos (θ - δ) := by
        rw [sub_cast]
        rcases le_total ((X : ℝ) - ((1024 : ℕ) : ℝ)) 0 with h2 | h2
        · rw [max_eq_right h2, zero_mul]; exact hc
        · rw [max_eq_left h2]
          push_cast
          linarith
      have h7 : ((s + 1024 : ℕ) : ℝ) * uu ≤ 2 * (((sa - 1024 : ℕ) : ℝ) * uu) * (((X - 1024 : ℕ) : ℝ) * uu) := by
        calc _ = ((s + 1024 : ℕ) : ℝ) * uu * (uu * 2 ^ 160) := by rw [uu_mul, mul_one]
          _ = ((s + 1024 : ℕ) : ℝ) * 2 ^ 160 * (uu * uu) := by ring
          _ ≤ 2 * ((sa - 1024 : ℕ) : ℝ) * ((X - 1024 : ℕ) : ℝ) * (uu * uu) := mul_le_mul_of_nonneg_right h6 (by positivity)
          _ = _ := by ring
      have h8 : ((X - 1024 : ℕ) : ℝ) * uu * (((sa - 1024 : ℕ) : ℝ) * uu) ≤ Real.cos (θ - δ) * Real.sin α := mul_le_mul m6 a2 (mul_nonneg (Nat.cast_nonneg _) hu.le) hc
      have k5 : σ / (2 * Real.sin α) ≤ Real.cos (θ - δ) := by
        rw [div_le_iff₀ hx]
        linarith
      have := Real.arccos_le_arccos k5
      rwa [Real.arccos_cos hd (by linarith)] at this
  rw [abs_le]
  constructor <;> linarith
set_option maxRecDepth 4000 in
theorem pi_sqrt3_hi : π * √3 ≤ 7952612221854180428175495718487124770627693971165 * uu := by
  have h1 : √3 ≤ 7952612221854180428175495718487124770627693971165 / 2 ^ 160 / 3.14159265358979323847 := by
    rw [Real.sqrt_le_left (by positivity)]
    norm_num
  calc π * √3 ≤ 3.14159265358979323847 * (7952612221854180428175495718487124770627693971165 / 2 ^ 160 / 3.14159265358979323847) :=
        mul_le_mul Real.pi_lt_d20.le h1 (Real.sqrt_nonneg 3) (by norm_num)
    _ = _ := by unfold uu; field_simp
set_option maxRecDepth 4000 in
theorem pi_sqrt3_lo : 7952612221854180428150181767575102502413253143225 * uu ≤ π * √3 := by
  have h1 : 7952612221854180428150181767575102502413253143225 / 2 ^ 160 / 3.14159265358979323846 ≤ √3 := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  calc _ = 3.14159265358979323846 * (7952612221854180428150181767575102502413253143225 / 2 ^ 160 / 3.14159265358979323846) := by unfold uu; field_simp
    _ ≤ π * √3 := mul_le_mul Real.pi_gt_d20.le h1 (by positivity) Real.pi_pos.le
set_option maxRecDepth 4000 in
theorem offVal (q c : ℝ) {α : ℝ} (h : 0 < Real.sin α) : q * (4 * π * circR α / √3 / 8) * c = q * (π * √3) * c / (12 * Real.sin α) := by
  have h3 : 0 < √3 := by positivity
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e : 1 / √3 = √3 / 3 := by rw [div_eq_div_iff h3.ne' (by norm_num)]; linarith
  have e2 : q * (4 * π * circR α / √3 / 8) * c = q * (4 * π * (1 / (2 * Real.sin α)) * (1 / √3) / 8) * c := by unfold circR; ring
  rw [e2, e]
  field_simp
  ring
set_option maxRecDepth 4000 in
theorem offNum_sound {q sa x v : ℕ} {α c : ℝ} (hα : 1 / 2 ≤ Real.sin α) (ha : |(sa : ℝ) * uu - Real.sin α| ≤ 512 * uu) (hc : 0 ≤ c)
    (hv : |(v : ℝ) * uu - c| ≤ 512 * uu) (h : offNum q sa x v = true) : |(x : ℝ) - q * (4 * π * circR α / √3 / 8) * c| ≤ 1 := by
  have hu := uu_pos
  have a1 := upper ha
  have a2 := lower ha (by linarith)
  have b1 := upper hv
  have b2 := lower hv hc
  have hP := pi_sqrt3_hi
  have hQ := pi_sqrt3_lo
  unfold offNum at h
  rw [andB_iff] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : q * 7952612221854180428175495718487124770627693971165 * (v + 1024) ≤ 12 * (x + 1) * (sa - 1024) * 2 ^ 160 := ble_iff.1 h1
  have h2' : 12 * (x - 1) * (sa + 1024) * 2 ^ 160 ≤ q * 7952612221854180428150181767575102502413253143225 * (v - 1024) := ble_iff.1 h2
  clear h1 h2
  have hs0 : 0 < Real.sin α := by linarith
  rw [offVal q c hs0]
  have g1 : (q : ℝ) * 7952612221854180428175495718487124770627693971165 * ((v + 1024 : ℕ) : ℝ) ≤ 12 * ((x : ℝ) + 1) * ((sa - 1024 : ℕ) : ℝ) * 2 ^ 160 := by exact_mod_cast h1'
  have g2 : 12 * ((x - 1 : ℕ) : ℝ) * ((sa + 1024 : ℕ) : ℝ) * 2 ^ 160 ≤ (q : ℝ) * 7952612221854180428150181767575102502413253143225 * ((v - 1024 : ℕ) : ℝ) := by exact_mod_cast h2'
  clear h1' h2'
  generalize (7952612221854180428175495718487124770627693971165 : ℝ) = Ph at *
  generalize (7952612221854180428150181767575102502413253143225 : ℝ) = Pl at *
  have hps : 0 < π * √3 := by positivity
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  rw [abs_le]
  constructor
  · have k1 : (q : ℝ) * (π * √3) * c / (12 * Real.sin α) ≤ x + 1 := by
      rw [div_le_iff₀ (by positivity)]
      calc (q : ℝ) * (π * √3) * c ≤ q * (Ph * uu) * (((v + 1024 : ℕ) : ℝ) * uu) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hP hq) b1 hc (mul_nonneg hq (hps.le.trans hP))
        _ = q * Ph * ((v + 1024 : ℕ) : ℝ) * (uu * uu) := by ring
        _ ≤ 12 * ((x : ℝ) + 1) * ((sa - 1024 : ℕ) : ℝ) * 2 ^ 160 * (uu * uu) := mul_le_mul_of_nonneg_right g1 (by positivity)
        _ = 12 * ((x : ℝ) + 1) * (((sa - 1024 : ℕ) : ℝ) * uu) * (uu * 2 ^ 160) := by ring
        _ = 12 * ((x : ℝ) + 1) * (((sa - 1024 : ℕ) : ℝ) * uu) := by rw [uu_mul, mul_one]
        _ ≤ 12 * ((x : ℝ) + 1) * Real.sin α := mul_le_mul_of_nonneg_left a2 (by positivity)
        _ = _ := by ring
    linarith
  · have k0 : (x : ℝ) - 1 ≤ ((x - 1 : ℕ) : ℝ) := by rw [sub_cast]; simp
    have k1 : ((x - 1 : ℕ) : ℝ) ≤ (q : ℝ) * (π * √3) * c / (12 * Real.sin α) := by
      rw [le_div_iff₀ (by positivity)]
      calc ((x - 1 : ℕ) : ℝ) * (12 * Real.sin α) ≤ ((x - 1 : ℕ) : ℝ) * (12 * (((sa + 1024 : ℕ) : ℝ) * uu)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a1 (by norm_num)) (Nat.cast_nonneg _)
        _ = 12 * ((x - 1 : ℕ) : ℝ) * ((sa + 1024 : ℕ) : ℝ) * uu * (uu * 2 ^ 160) := by rw [uu_mul]; ring
        _ = 12 * ((x - 1 : ℕ) : ℝ) * ((sa + 1024 : ℕ) : ℝ) * 2 ^ 160 * (uu * uu) := by ring
        _ ≤ (q : ℝ) * Pl * ((v - 1024 : ℕ) : ℝ) * (uu * uu) := mul_le_mul_of_nonneg_right g2 (by positivity)
        _ = q * (Pl * uu) * (((v - 1024 : ℕ) : ℝ) * uu) := by ring
        _ ≤ q * (π * √3) * c := mul_le_mul (mul_le_mul_of_nonneg_left hQ hq) b2 (mul_nonneg (Nat.cast_nonneg _) hu.le) (mul_nonneg hq hps.le)
    linarith
set_option maxRecDepth 4000 in
theorem offOK_sound {P : Par} {st sa : ℕ} {α : ℝ} {o : Off} (hα : 1 / 2 ≤ Real.sin α) (ha : |(sa : ℝ) * uu - Real.sin α| ≤ 512 * uu)
    (h : offOK (Nat.pow 2 (Nat.add P.su 1)) st sa o = true) : OffOK P (circR α) o ∧ o.f ≤ st := by
  unfold offOK at h
  rw [andB_iff, andB_iff, andB_iff] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hf : o.f ≤ 3145728 := ble_iff.1 h2
  obtain ⟨e1, e2⟩ := parts_of_norm (csU_err hf)
  have hpi := Real.pi_pos
  have g0 : 0 ≤ ang o.f := by unfold ang; positivity
  have g1 : ang o.f ≤ π / 2 := by
    have : (o.f : ℝ) ≤ 3145728 := by exact_mod_cast hf
    unfold ang
    have h5 : (o.f : ℝ) / 2 ^ 20 ≤ 3 := by rw [div_le_iff₀ (by positivity)]; norm_num; linarith
    nlinarith
  have c0 : 0 ≤ Real.cos (ang o.f) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) g1
  have s0 : 0 ≤ Real.sin (ang o.f) := Real.sin_nonneg_of_nonneg_of_le_pi g0 (by linarith)
  have hq : ((Nat.pow 2 (Nat.add P.su 1) : ℕ) : ℝ) = 2 ^ (P.su + 1) := by
    have : Nat.pow 2 (Nat.add P.su 1) = 2 ^ (P.su + 1) := rfl
    rw [this]
    push_cast
    rfl
  have r1 := offNum_sound hα ha c0 e1 h3
  have r2 := offNum_sound hα ha s0 e2 h4
  rw [hq] at r1 r2
  exact ⟨⟨r1, r2⟩, ble_iff.1 h1⟩
end
end E99Hoop.PairCert
end

section -- E99Hoop.Cert.SmallRows
open Real
namespace E99Hoop.PairCert
noncomputable section
set_option maxRecDepth 100000 in
theorem rnd_err (S v : ℕ) : |(rnd S v : ℝ) - S * (v * uu)| ≤ 1 / 2 := by
  have h0 : rnd S v = (S * v + 2 ^ 159) / 2 ^ 160 := Nat.shiftRight_eq_div_pow _ _
  have hu := uu_pos
  have e1 := uu_mul
  have h1 : rnd S v * 2 ^ 160 ≤ S * v + 2 ^ 159 := by rw [h0]; exact Nat.div_mul_le_self _ _
  have h2 : S * v + 2 ^ 159 < (rnd S v + 1) * 2 ^ 160 := by rw [h0]; exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by positivity)
  have h1' : (rnd S v : ℝ) * 2 ^ 160 ≤ S * v + 2 ^ 159 := by exact_mod_cast h1
  have h2' : (S : ℝ) * v + 2 ^ 159 ≤ (rnd S v + 1) * 2 ^ 160 := by exact_mod_cast h2.le
  have e0 : (2 : ℝ) ^ 160 = 2 ^ 159 * 2 := by rw [← pow_succ]
  rw [e0] at e1 h1' h2'
  generalize (2 : ℝ) ^ 159 = q at e1 h1' h2'
  generalize (rnd S v : ℝ) = r at h1' h2' ⊢
  have h3 := mul_le_mul_of_nonneg_right h1' hu.le
  have h4 := mul_le_mul_of_nonneg_right h2' hu.le
  have e2 : r * (q * 2) * uu = r := by linear_combination r * e1
  have e3 : (r + 1) * (q * 2) * uu = r + 1 := by linear_combination (r + 1) * e1
  have e4 : ((S : ℝ) * v + q) * uu = S * (v * uu) + 1 / 2 := by linear_combination e1 / 2
  rw [e2, e4] at h3
  rw [e3, e4] at h4
  rw [abs_le]
  constructor <;> linarith
set_option maxRecDepth 100000 in
theorem turnsL_spec (t d : Cs) : ∀ (k : ℕ) (w : Cs), (turnsL t k w).length = k ∧ ∀ i < k, (turnsL t k w).getD i d = (rotC t)^[i] w
  | 0, _ => ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | k + 1, w => by
    have e : turnsL t (k + 1) w = w :: turnsL t k (rotC t w) := rfl
    obtain ⟨h1, h2⟩ := turnsL_spec t d k (rotC t w)
    rw [e]
    refine ⟨by rw [List.length_cons, h1], fun i hi => ?_⟩
    cases i with
    | zero => rfl
    | succ i => rw [List.getD_cons_succ, h2 i (by omega), Function.iterate_succ_apply]
set_option maxRecDepth 100000 in
theorem stepC_err {J : ℕ} (hJ : J ≤ 62) : ‖cv (stepC J) - zz (π / 6 / 2 ^ J)‖ ≤ 5 * uu := by
  obtain ⟨h1, h2⟩ := tabAt_good hJ
  unfold stepC
  cases h : tabAt J with
  | nil => rw [h] at h2; simp at h2
  | cons t l => rw [h] at h1; exact h1.1
set_option maxRecDepth 100000 in
theorem iter_err {t w : Cs} {θ φ E : ℝ} (hθ : 0 ≤ θ) (hφ : 0 ≤ φ) (hw : ‖cv w - zz φ‖ ≤ E) (ht : ‖cv t - zz θ‖ ≤ 5 * uu) :
    ∀ i : ℕ, φ + i * θ ≤ π / 2 → E + 8 * i * uu ≤ 4096 * uu → ‖cv ((rotC t)^[i] w) - zz (φ + i * θ)‖ ≤ E + 8 * i * uu
  | 0, _, _ => by simpa using hw
  | i + 1, h1, h2 => by
    have hu := uu_pos
    push_cast at h1 h2 ⊢
    have h3 : E + 8 * i * uu ≤ 4096 * uu := by nlinarith
    have ih := iter_err hθ hφ hw ht i (by nlinarith) h3
    rw [Function.iterate_succ_apply', show φ + (i + 1) * θ = (φ + i * θ) + θ by ring]
    refine (rotC_err hθ (by positivity) (by linarith) ih ht h3).trans (le_of_eq (by ring))
set_option maxRecDepth 100000 in
def pt (J b j : ℕ) : Cs := (rotC (stepC J))^[j % b] (csGo (tabAt J) (b * (j / b)))
set_option maxRecDepth 100000 in
theorem pt_err {J b j : ℕ} (hJ : J ≤ 62) (hb0 : 0 < b) (hb : b ≤ 448) (hj : j < 3 * 2 ^ J) : ‖cv (pt J b j) - zz (π / 6 * (j / 2 ^ J))‖ ≤ 4096 * uu := by
  have hu := uu_pos
  have hp : (0 : ℝ) < 2 ^ J := by positivity
  have hd := Nat.div_add_mod j b
  have hm := Nat.mod_lt j hb0
  have h1 := csAt_err (J := J) (x := b * (j / b)) hJ (by omega)
  have hj' : (j : ℝ) = ((b * (j / b) : ℕ) : ℝ) + ((j % b : ℕ) : ℝ) := by exact_mod_cast hd.symm
  have e : π / 6 * (((b * (j / b) : ℕ) : ℝ) / 2 ^ J) + ((j % b : ℕ) : ℝ) * (π / 6 / 2 ^ J) = π / 6 * (j / 2 ^ J) := by rw [hj']; ring
  have h3 : (j : ℝ) / 2 ^ J ≤ 3 := by
    rw [div_le_iff₀ hp]
    exact_mod_cast hj.le
  have hi : ((j % b : ℕ) : ℝ) ≤ 448 := by exact_mod_cast (by omega : j % b ≤ 448)
  have h4 : 512 * uu + 8 * ((j % b : ℕ) : ℝ) * uu ≤ 4096 * uu := by nlinarith
  have h2 := iter_err (by positivity) (by positivity) h1 (stepC_err hJ) (j % b) (by rw [e]; nlinarith [Real.pi_pos]) h4
  rw [e] at h2
  exact h2.trans h4
set_option maxRecDepth 100000 in
theorem rnd_near {S v : ℕ} {x : ℝ} (h : |(v : ℝ) * uu - x| ≤ 4096 * uu) (hS : S ≤ 2 ^ 100) : |(rnd S v : ℝ) - S * x| ≤ 1 / 2 + 1 / 1000 := by
  have h1 := rnd_err S v
  have hS' : (S : ℝ) ≤ 2 ^ 100 := by exact_mod_cast hS
  have h2 : (S : ℝ) * (4096 * uu) ≤ 1 / 1000 := by
    refine (mul_le_mul_of_nonneg_right hS' (by have := uu_pos; positivity)).trans ?_
    unfold uu
    norm_num
  have h3 : |(S : ℝ) * (v * uu) - S * x| ≤ S * (4096 * uu) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg S)]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg S)
  calc _ = |((rnd S v : ℝ) - S * (v * uu)) + ((S : ℝ) * (v * uu) - S * x)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)
set_option maxRecDepth 100000 in
theorem rnd_le {S v : ℕ} {x : ℝ} (h : |(v : ℝ) * uu - x| ≤ 4096 * uu) (hS : S ≤ 2 ^ 100) (hx : x ≤ 1) : rnd S v ≤ S := by
  have h1 := (abs_le.1 (rnd_near h hS)).2
  have h2 : (S : ℝ) * x ≤ S := mul_le_of_le_one_right (Nat.cast_nonneg S) hx
  have h3 : (rnd S v : ℝ) < S + 1 := by linarith
  have : rnd S v < S + 1 := by exact_mod_cast h3
  omega
set_option maxRecDepth 100000 in
theorem catL_digits (F : ℕ) (l : List ℕ) : IsPack F l.length (catL F l) (fun i => ((l.getD i 0 : ℕ) : ℤ)) := by
  have h := catL_pack (w := F) (c := 1) (f := fun i => ((l.getD i 0 : ℕ) : ℤ)) l fun z _ => by simp [IsPack]
  simpa only [one_mul, mul_one] using h
set_option maxRecDepth 100000 in
theorem getD_iota (n i d : ℕ) (h : i < n) : (iota 0 n).getD i d = i := by
  rw [iota_eq, List.getD_eq_getElem?_getD]
  simp [h]
set_option maxRecDepth 100000 in
theorem len_iota (n : ℕ) : (iota 0 n).length = n := by rw [iota_eq]; simp
set_option maxRecDepth 100000 in
theorem catL_iota (F n : ℕ) (g : ℕ → ℕ) : IsPack F n (catL F (mapL g (iota 0 n))) (fun i => ((g i : ℕ) : ℤ)) := by
  have h := catL_digits F (mapL g (iota 0 n))
  rw [mapL_eq, List.length_map, len_iota] at h
  rw [mapL_eq]
  exact h.congr fun i hi => by rw [getD_map' _ _ _ 0 _ (by rw [len_iota]; exact hi), getD_iota _ _ _ hi]
set_option maxRecDepth 100000 in
theorem quarter_pack (F S J b m : ℕ) : IsPack F (b * m) (quarter F S J b m).re (fun j => ((rnd S (pt J b j).c : ℕ) : ℤ)) ∧
    IsPack F (b * m) (quarter F S J b m).im (fun j => ((rnd S (pt J b j).s : ℕ) : ℤ)) := by
  have bl : ∀ (g : Cs → ℕ) (z : ℕ), IsPack F b (catL F (mapL g (turnsL (stepC J) b (csGo (tabAt J) (b * z))))) (fun t => ((g (pt J b (b * z + t)) : ℕ) : ℤ)) := fun g z => by
    obtain ⟨h1, h2⟩ := turnsL_spec (stepC J) ⟨0, 0⟩ b (csGo (tabAt J) (b * z))
    have h := catL_digits F (mapL g (turnsL (stepC J) b (csGo (tabAt J) (b * z))))
    rw [mapL_eq, List.length_map, h1] at h
    rw [mapL_eq]
    refine h.congr fun t ht => ?_
    have e1 : (b * z + t) % b = t := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    have e2 : (b * z + t) / b = z := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, add_zero]
    rw [getD_map' _ _ _ ⟨0, 0⟩ _ (by rw [h1]; exact ht), h2 t ht, pt, e1, e2]
  have lm : ∀ g : Pr → ℕ, (mapL g (mapL (blockQ F S J b) (iota 0 m))).length = m ∧
      ∀ z < m, (mapL g (mapL (blockQ F S J b) (iota 0 m))).getD z 0 = g (blockQ F S J b z) := fun g => by
    rw [mapL_eq, mapL_eq]
    refine ⟨by rw [List.length_map, List.length_map, len_iota], fun z hz => ?_⟩
    rw [getD_map' _ _ _ ⟨0, 0⟩ _ (by rw [List.length_map, len_iota]; exact hz), getD_map' _ _ _ 0 _ (by rw [len_iota]; exact hz), getD_iota _ _ _ hz]
  constructor
  · have h := catL_pack (w := F) (c := b) (f := fun j => ((rnd S (pt J b j).c : ℕ) : ℤ)) (mapL Pr.re (mapL (blockQ F S J b) (iota 0 m))) fun z hz => by
      rw [(lm _).1] at hz
      rw [(lm _).2 z hz]
      exact bl (fun w => rnd S w.c) z
    rw [(lm _).1] at h
    exact h
  · have h := catL_pack (w := F) (c := b) (f := fun j => ((rnd S (pt J b j).s : ℕ) : ℤ)) (mapL Pr.im (mapL (blockQ F S J b) (iota 0 m))) fun z hz => by
      rw [(lm _).1] at hz
      rw [(lm _).2 z hz]
      exact bl (fun w => rnd S w.s) z
    rw [(lm _).1] at h
    exact h
set_option maxRecDepth 100000 in
def quadC (c s : ℕ → ℕ) (q j : ℕ) : ℤ := if j < q then c j else if j < 2 * q then -s (j - q) else if j < 3 * q then -c (j - 2 * q) else s (j - 3 * q)
set_option maxRecDepth 100000 in
def quadS (c s : ℕ → ℕ) (q j : ℕ) : ℤ := if j < q then s j else if j < 2 * q then c (j - q) else if j < 3 * q then -s (j - 2 * q) else -c (j - 3 * q)
set_option maxRecDepth 100000 in
theorem placed {F q Q : ℕ} {u : ℕ → ℤ} (h : IsPack F q Q u) (a : ℕ) {N : ℕ} (hN : a + q ≤ N) :
    IsPack F N (Q * 2 ^ (F * a)) (fun j => if a ≤ j ∧ j < a + q then u (j - a) else 0) := by
  have h1 := ((zero_pack F a).append h).pad hN
  rw [zero_add] at h1
  refine h1.congr fun j _ => ?_
  by_cases h2 : j < a + q
  · by_cases h3 : j < a
    · rw [if_pos h2, if_pos h3, if_neg (by omega)]
    · rw [if_pos h2, if_neg h3, if_pos (by omega)]
  · rw [if_neg h2, if_neg (by omega)]
set_option maxRecDepth 100000 in
theorem rows_pack {F S q u v : ℕ} {c s : ℕ → ℕ} (hF : 0 < F) (hu : IsPack F q u (fun j => (c j : ℤ))) (hv : IsPack F q v (fun j => (s j : ℤ)))
    (hc : ∀ j, c j ≤ S) (hs : ∀ j, s j ≤ S) :
    IsPack F (4 * q) (rowC F S q u v) (fun j => quadC c s q j + S) ∧ IsPack F (4 * q) (rowSn F S q u v) (fun j => quadS c s q j + S) := by
  have hc' : ∀ j, (c j : ℤ) ≤ S := fun j => by exact_mod_cast hc j
  have hs' : ∀ j, (s j : ℤ) ≤ S := fun j => by exact_mod_cast hs j
  have k := const_pack hF (4 * q) S
  have u0 := hu.pad (show q ≤ 4 * q by omega)
  have v0 := hv.pad (show q ≤ 4 * q by omega)
  have u1 := placed hu q (N := 4 * q) (by omega)
  have v1 := placed hv q (N := 4 * q) (by omega)
  have u2 := placed hu (2 * q) (N := 4 * q) (by omega)
  have v2 := placed hv (2 * q) (N := 4 * q) (by omega)
  have u3 := placed hu (3 * q) (N := 4 * q) (by omega)
  have v3 := placed hv (3 * q) (N := 4 * q) (by omega)
  constructor
  · refine IsPack.congr (((k.add u0).add v3).sub (v1.add u2) fun j hj => ?_) fun j hj => ?_
    · have a1 := hc' (j - 2 * q)
      have a2 := hs' (j - q)
      have a3 := hc' j
      have a4 := hs' (j - 3 * q)
      split_ifs <;> omega
    · unfold quadC
      split_ifs <;> omega
  · refine IsPack.congr (((k.add v0).add u1).sub (v2.add u3) fun j hj => ?_) fun j hj => ?_
    · have a1 := hs' (j - 2 * q)
      have a2 := hc' (j - 3 * q)
      split_ifs <;> omega
    · unfold quadS
      split_ifs <;> omega
set_option maxRecDepth 100000 in
theorem quad_abs {c s : ℕ → ℕ} {S : ℕ} (q : ℕ) (hc : ∀ j, c j ≤ S) (hs : ∀ j, s j ≤ S) (j : ℕ) : |quadC c s q j| ≤ S ∧ |quadS c s q j| ≤ S := by
  have h : ∀ x : ℕ, x ≤ S → |(x : ℤ)| ≤ S ∧ |-(x : ℤ)| ≤ S := fun x hx => by
    rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg x)]
    exact ⟨by exact_mod_cast hx, by exact_mod_cast hx⟩
  unfold quadC quadS
  constructor <;> split_ifs <;> first | exact (h _ (hc _)).1 | exact (h _ (hs _)).1 | exact (h _ (hc _)).2 | exact (h _ (hs _)).2
set_option maxRecDepth 100000 in
theorem quad_err {c s : ℕ → ℕ} {S q : ℕ} {ε : ℝ} (hq : 0 < q)
    (h : ∀ i < q, |(c i : ℝ) - S * Real.cos (2 * π * i / (4 * q))| ≤ ε ∧ |(s i : ℝ) - S * Real.sin (2 * π * i / (4 * q))| ≤ ε) {j : ℕ} (hj : j < 4 * q) :
    |(quadC c s q j : ℝ) - S * Real.cos (2 * π * j / (4 * q))| ≤ ε ∧ |(quadS c s q j : ℝ) - S * Real.sin (2 * π * j / (4 * q))| ≤ ε := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have neg : ∀ x y : ℝ, |x - S * y| ≤ ε → |-x - S * -y| ≤ ε := fun x y h => by
    rwa [show -x - S * -y = -(x - S * y) by ring, abs_neg]
  have ang : ∀ k i : ℕ, 2 * π * ((k * q + i : ℕ) : ℝ) / (4 * q) = 2 * π * i / (4 * q) + k * (π / 2) := fun k i => by
    push_cast
    field_simp
    ring
  unfold quadC quadS
  by_cases h1 : j < q
  · simp only [if_pos h1]
    exact_mod_cast h j h1
  by_cases h2 : j < 2 * q
  · obtain ⟨i, rfl⟩ : ∃ i, j = 1 * q + i := ⟨j - q, by omega⟩
    have hi := h i (by omega)
    simp only [if_neg h1, if_pos h2, show 1 * q + i - q = i by omega]
    rw [ang, Nat.cast_one, one_mul, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    push_cast
    exact ⟨neg _ _ hi.2, hi.1⟩
  by_cases h3 : j < 3 * q
  · obtain ⟨i, rfl⟩ : ∃ i, j = 2 * q + i := ⟨j - 2 * q, by omega⟩
    have hi := h i (by omega)
    simp only [if_neg h1, if_neg h2, if_pos h3, show 2 * q + i - 2 * q = i by omega]
    rw [ang, show ((2 : ℕ) : ℝ) * (π / 2) = π by push_cast; ring, Real.cos_add_pi, Real.sin_add_pi]
    push_cast
    exact ⟨neg _ _ hi.1, neg _ _ hi.2⟩
  · obtain ⟨i, rfl⟩ : ∃ i, j = 3 * q + i := ⟨j - 3 * q, by omega⟩
    have hi := h i (by omega)
    simp only [if_neg h1, if_neg h2, if_neg h3, show 3 * q + i - 3 * q = i by omega]
    rw [ang, show 2 * π * (i : ℝ) / (4 * q) + ((3 : ℕ) : ℝ) * (π / 2) = (2 * π * (i : ℝ) / (4 * q) + π / 2) + π by push_cast; ring, Real.cos_add_pi, Real.sin_add_pi,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_neg]
    push_cast
    exact ⟨hi.2, neg _ _ hi.1⟩
set_option maxRecDepth 100000 in
theorem p166_andB_iff {a b : Bool} : andB a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> decide
set_option maxRecDepth 100000 in
theorem circle_spec {F S J b m s c : ℕ} (hF : 0 < F) (hJ : J ≤ 62) (hb0 : 0 < b) (hb : b ≤ 448) (hbm : b * m = 3 * 2 ^ J) (hS : S ≤ 2 ^ 100)
    (h : circleOK F S J b m s c = true) : ∃ fc fs : ℕ → ℤ, IsPack F (12 * 2 ^ J) c (fun j => fc j + S) ∧ IsPack F (12 * 2 ^ J) s (fun j => fs j + S) ∧
      (∀ j, |fc j| ≤ S ∧ |fs j| ≤ S) ∧ ∀ ε : ℝ, (∀ j < 3 * 2 ^ J, |(rnd S (pt J b j).c : ℝ) - S * Real.cos (π / 6 * (j / 2 ^ J))| ≤ ε ∧
          |(rnd S (pt J b j).s : ℝ) - S * Real.sin (π / 6 * (j / 2 ^ J))| ≤ ε) →
        ∀ j < 12 * 2 ^ J, |(fc j : ℝ) - S * Real.cos (2 * π * j / (12 * 2 ^ J : ℕ))| ≤ ε ∧ |(fs j : ℝ) - S * Real.sin (2 * π * j / (12 * 2 ^ J : ℕ))| ≤ ε := by
  obtain ⟨h1, h2⟩ := p166_andB_iff.1 h
  replace h1 : s = rowSn F S (b * m) (quarter F S J b m).re (quarter F S J b m).im := Nat.eq_of_beq_eq_true h1
  replace h2 : c = rowC F S (b * m) (quarter F S J b m).re (quarter F S J b m).im := Nat.eq_of_beq_eq_true h2
  obtain ⟨q1, q2⟩ := quarter_pack F S J b m
  rw [hbm] at h1 h2 q1 q2
  set q := 3 * 2 ^ J with hq
  have hq0 : 0 < q := by positivity
  have e4 : 12 * 2 ^ J = 4 * q := by rw [hq]; ring
  have near : ∀ j < q, _ := fun j hj => parts_of_norm (pt_err (b := b) hJ hb0 hb hj)
  set cc : ℕ → ℕ := fun j => if j < q then rnd S (pt J b j).c else 0
  set ss : ℕ → ℕ := fun j => if j < q then rnd S (pt J b j).s else 0
  have hc : ∀ j, cc j ≤ S := fun j => by
    by_cases hj : j < q
    · simp only [cc, if_pos hj]; exact rnd_le (near j hj).1 hS (Real.cos_le_one _)
    · simp only [cc, if_neg hj]; exact Nat.zero_le _
  have hs : ∀ j, ss j ≤ S := fun j => by
    by_cases hj : j < q
    · simp only [ss, if_pos hj]; exact rnd_le (near j hj).2 hS (Real.sin_le_one _)
    · simp only [ss, if_neg hj]; exact Nat.zero_le _
  obtain ⟨r1, r2⟩ := rows_pack (c := cc) (s := ss) hF (q1.congr fun j hj => by simp only [cc, if_pos hj]) (q2.congr fun j hj => by simp only [ss, if_pos hj]) hc hs
  refine ⟨quadC cc ss q, quadS cc ss q, by rw [e4, h2]; exact r1, by rw [e4, h1]; exact r2, quad_abs q hc hs, fun ε hε j hj => ?_⟩
  rw [e4] at hj ⊢
  rw [Nat.cast_mul]
  refine quad_err hq0 (fun i hi => ?_) hj
  have e5 : 2 * π * (i : ℝ) / (4 * (q : ℝ)) = π / 6 * (i / 2 ^ J) := by
    rw [hq]
    push_cast
    field_simp
    ring
  simp only [cc, ss, if_pos hi]
  rw [e5]
  exact hε i hi
end
end E99Hoop.PairCert
end

section -- E99Hoop.Cert.RoundErr
open scoped EuclideanGeometry
open Real
namespace E99Hoop.PairCert
noncomputable section
namespace Round
theorem prod_err {G G' E E' : ℂ} {γ b ε : ℝ} (h1 : ‖G' - G‖ ≤ γ) (h2 : ‖G‖ ≤ b) (h3 : ‖E‖ ≤ 1) (h4 : ‖E' - E‖ ≤ ε) :
    ‖G' * E' - G * E‖ ≤ (1 + ε) * γ + ε * b := by
  have hγ : 0 ≤ γ := (norm_nonneg _).trans h1
  have hb : 0 ≤ b := (norm_nonneg _).trans h2
  have h5 : ‖E'‖ ≤ 1 + ε := by
    have : E' = E + (E' - E) := by ring
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add h3 h4)
  have e1 : G' * E' - G * E = (G' - G) * E' + G * (E' - E) := by ring
  rw [e1]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, mul_comm (1 + ε)]
    exact mul_le_mul h1 h5 (norm_nonneg _) hγ
  · rw [norm_mul, mul_comm ε]
    exact mul_le_mul h2 h4 (norm_nonneg _) hb
theorem waveErr {T T' X' G₁ G₂ G₃ G₁' G₂' G₃' E₁ E₂ E₃ E₁' E₂' E₃' : ℂ} {γ₁ γ₂ γ₃ b₁ b₂ b₃ ε ξ τ : ℝ} (hT : ‖T‖ ≤ 1) (hT' : ‖T' - T‖ ≤ τ)
    (g1 : ‖G₁' - G₁‖ ≤ γ₁) (g2 : ‖G₂' - G₂‖ ≤ γ₂) (g3 : ‖G₃' - G₃‖ ≤ γ₃) (k1 : ‖G₁‖ ≤ b₁) (k2 : ‖G₂‖ ≤ b₂) (k3 : ‖G₃‖ ≤ b₃)
    (n1 : ‖E₁‖ ≤ 1) (n2 : ‖E₂‖ ≤ 1) (n3 : ‖E₃‖ ≤ 1) (e1 : ‖E₁' - E₁‖ ≤ ε) (e2 : ‖E₂' - E₂‖ ≤ ε) (e3 : ‖E₃' - E₃‖ ≤ ε)
    (hX : ‖X' - (G₁' * E₁' + G₂' * E₂' + G₃' * E₃') / 2‖ ≤ ξ) :
    ‖T' * X' - T * ((G₁ * E₁ + G₂ * E₂ + G₃ * E₃) / 2)‖ ≤
      (1 + τ) * (ξ + ((1 + ε) * (γ₁ + γ₂ + γ₃) + ε * (b₁ + b₂ + b₃)) / 2) + τ * ((b₁ + b₂ + b₃) / 2) := by
  have p1 := prod_err g1 k1 n1 e1
  have p2 := prod_err g2 k2 n2 e2
  have p3 := prod_err g3 k3 n3 e3
  have hτ : 0 ≤ τ := (norm_nonneg _).trans hT'
  have q : ∀ {G E : ℂ} {b : ℝ}, ‖G‖ ≤ b → ‖E‖ ≤ 1 → ‖G * E‖ ≤ b := by
    intro G E b h1 h2
    rw [norm_mul]
    calc ‖G‖ * ‖E‖ ≤ ‖G‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ ≤ b := by rwa [mul_one]
  have two : ‖(2 : ℂ)‖ = 2 := by simp
  have hY : ‖(G₁ * E₁ + G₂ * E₂ + G₃ * E₃) / 2‖ ≤ (b₁ + b₂ + b₃) / 2 := by
    rw [norm_div, two]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (q k1 n1) (q k2 n2))) (q k3 n3))
  have hD : ‖X' - (G₁ * E₁ + G₂ * E₂ + G₃ * E₃) / 2‖ ≤ ξ + ((1 + ε) * (γ₁ + γ₂ + γ₃) + ε * (b₁ + b₂ + b₃)) / 2 := by
    have e4 : X' - (G₁ * E₁ + G₂ * E₂ + G₃ * E₃) / 2 = (X' - (G₁' * E₁' + G₂' * E₂' + G₃' * E₃') / 2) +
        ((G₁' * E₁' - G₁ * E₁) + (G₂' * E₂' - G₂ * E₂) + (G₃' * E₃' - G₃ * E₃)) / 2 := by ring
    rw [e4]
    refine (norm_add_le _ _).trans (add_le_add hX ?_)
    rw [norm_div, two]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add p1 p2)) p3)).trans (le_of_eq ?_)
    ring
  have hT2 : ‖T'‖ ≤ 1 + τ := by
    have : T' = T + (T' - T) := by ring
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add hT hT')
  have e5 : T' * X' - T * ((G₁ * E₁ + G₂ * E₂ + G₃ * E₃) / 2) =
      T' * (X' - (G₁ * E₁ + G₂ * E₂ + G₃ * E₃) / 2) + (T' - T) * ((G₁ * E₁ + G₂ * E₂ + G₃ * E₃) / 2) := by ring
  rw [e5]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul hT2 hD (norm_nonneg _) (by linarith)
  · rw [norm_mul]
    exact mul_le_mul hT' hY (norm_nonneg _) hτ
theorem errNum {K gs S W V E u ε τ : ℝ} (hK : 0 ≤ K) (hgs : 0 ≤ gs) (hS : 0 ≤ S) (hW : 0 ≤ W) (hV : 0 ≤ V) (hE : 0 ≤ E) (hE2 : E ≤ 5 / 1000) (hu : 0 ≤ u)
    (hu2 : u ≤ 1 / 1000) (hε : ε = √2 * E) (hτ : τ = √2 * u * (2 + √2 * u)) :
    K * ((1 + τ) * (√2 * (1 / 2) * V + (1 + ε) * (3 * (√2 * 5.6 * S)) / 2)) + (1 + τ) * (1 + ε) / 2 * W * (72 * gs) + ((1 + τ) * ε + τ) / 2 * (15 * gs) ≤
      100 * K * S + 100 * gs * W + 12 * gs * E + 3 / 4 * K * V + 24 * gs * u := by
  have r0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have r1 : √2 ≤ 1.4143 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have a1 : √2 * u ≤ 1.4143 * u := mul_le_mul_of_nonneg_right r1 hu
  have a2 : √2 * E ≤ 1.4143 * E := mul_le_mul_of_nonneg_right r1 hE
  have a0 : 0 ≤ √2 * u := mul_nonneg r0 hu
  have t0 : 0 ≤ τ := by
    rw [hτ]
    exact mul_nonneg a0 (by linarith)
  have t1 : τ ≤ 2.84 * u := by
    rw [hτ]
    have : √2 * u * (2 + √2 * u) ≤ (1.4143 * u) * 2.0015 := mul_le_mul a1 (by linarith) (by linarith) (by linarith)
    linarith
  have t2 : 1 + τ ≤ 1.003 := by linarith
  have ε0 : 0 ≤ ε := by
    rw [hε]
    exact mul_nonneg r0 hE
  have ε1 : ε ≤ 1.4143 * E := by rw [hε]; exact a2
  have ε2 : 1 + ε ≤ 1.0075 := by linarith
  have b1 : (1 + τ) * (√2 * (1 / 2) * V + (1 + ε) * (3 * (√2 * 5.6 * S)) / 2) ≤ 3 / 4 * V + 100 * S := by
    have c1 : √2 * (1 / 2) * V ≤ 1.4143 * (1 / 2) * V := mul_le_mul_of_nonneg_right (by linarith) hV
    have c2 : √2 * 5.6 * S ≤ 1.4143 * 5.6 * S := mul_le_mul_of_nonneg_right (by linarith) hS
    have c3 : (1 + ε) * (3 * (√2 * 5.6 * S)) ≤ 1.0075 * (3 * (1.4143 * 5.6 * S)) :=
      mul_le_mul ε2 (by linarith) (by positivity) (by norm_num)
    have c4 : (1 + τ) * (√2 * (1 / 2) * V + (1 + ε) * (3 * (√2 * 5.6 * S)) / 2) ≤ 1.003 * (1.4143 * (1 / 2) * V + 1.0075 * (3 * (1.4143 * 5.6 * S)) / 2) :=
      mul_le_mul t2 (by linarith) (by positivity) (by norm_num)
    refine c4.trans ?_
    linarith
  have b2 : (1 + τ) * (1 + ε) / 2 ≤ 1 := by
    have : (1 + τ) * (1 + ε) ≤ 1.003 * 1.0075 := mul_le_mul t2 ε2 (by linarith) (by norm_num)
    linarith
  have b3 : ((1 + τ) * ε + τ) / 2 * 15 ≤ 12 * E + 24 * u := by
    have : (1 + τ) * ε ≤ 1.003 * (1.4143 * E) := mul_le_mul t2 ε1 ε0 (by norm_num)
    linarith
  have d1 := mul_le_mul_of_nonneg_left b1 hK
  have d2 : (1 + τ) * (1 + ε) / 2 * W * (72 * gs) ≤ 1 * W * (72 * gs) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b2 hW) (by linarith)
  have d3 := mul_le_mul_of_nonneg_left b3 hgs
  have d4 : 0 ≤ W * gs := mul_nonneg hW hgs
  linarith
theorem sum_getD {α : Type} (l : List α) (d : α) (f : α → ℝ) : (l.map f).sum = ∑ i ∈ Finset.range l.length, f (l.getD i d) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ih, add_comm]
    rfl
theorem flat_map_sum {α : Type} (l : List (List α)) (f : α → ℝ) : (l.flatten.map f).sum = (l.map fun g : List α => (g.map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatten_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
def pairs (Ws : List (List WaveCoef)) : Finset (Σ _ : ℕ, ℕ) := (Finset.range 5).sigma fun p : ℕ => Finset.range (Ws.getD p []).length
theorem flat_sum {Ws : List (List WaveCoef)} (h : Ws.length = 5) (f : WaveCoef → ℝ) : (Ws.flatten.map f).sum = ∑ x ∈ pairs Ws, f (waveAt Ws x.1 x.2) := by
  rw [flat_map_sum, sum_getD Ws [], h, pairs, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact sum_getD _ _ f
theorem getD_map' {α β : Type} (l : List α) (f : α → β) (d : α) (n : ℕ) : (l.map f).getD n (f d) = f (l.getD n d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[n]? <;> rfl
theorem wavesOf_num (Ws : List (List WaveCoef)) (p : ℕ) : waveNum (wavesOf Ws) p = (Ws.getD p []).length := by
  have h := getD_map' Ws (fun g : List WaveCoef => g.map fun w : WaveCoef => (⟨w.q.natAbs, decide (0 ≤ w.q)⟩ : Wave)) [] p
  change (wavesOf Ws).getD p [] = _ at h
  rw [waveNum, h, List.length_map]
theorem wavesOf_at (Ws : List (List WaveCoef)) (p i : ℕ) :
    ((wavesOf Ws).getD p []).getD i ⟨0, true⟩ = ⟨(waveAt Ws p i).q.natAbs, decide (0 ≤ (waveAt Ws p i).q)⟩ := by
  have h := getD_map' Ws (fun g : List WaveCoef => g.map fun w : WaveCoef => (⟨w.q.natAbs, decide (0 ≤ w.q)⟩ : Wave)) [] p
  change (wavesOf Ws).getD p [] = _ at h
  rw [h]
  exact getD_map' (Ws.getD p []) (fun w : WaveCoef => (⟨w.q.natAbs, decide (0 ≤ w.q)⟩ : Wave)) ⟨0, 0, 0, 0, fun _ => 0, fun _ => 0⟩ i
theorem waveAt_mem {Ws : List (List WaveCoef)} {p i : ℕ} (hi : i < (Ws.getD p []).length) : waveAt Ws p i ∈ Ws.getD p [] := by
  rw [waveAt, List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi
theorem Vint_re (groups : List (List Wave)) (ct sn : ℕ → ℤ) (X : ℕ → ℕ → ℕ → ℤ × ℤ) (σ : ℤ) (x y j : ℕ) :
    (Vint groups ct sn X σ x y j : ℝ) = ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (waveNum groups p),
      (cz (ct (((groups.getD p []).getD i ⟨0, true⟩).q * y), ((groups.getD p []).getD i ⟨0, true⟩).sg * sn (((groups.getD p []).getD i ⟨0, true⟩).q * y)) *
        cz (ct (p * x), σ * sn (p * x)) * cz (X p i j)).re := by
  unfold Vint Yint
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cz, Complex.mul_re, Complex.mul_im]
  push_cast
  ring
theorem Xint_cut {P : Par} (h : P.Good) (td ed : Dig) (C₁ C₂ C₃ : Corner) (p i j : ℕ) :
    ‖cz (Xint P td ed [C₁, C₂, C₃] p i j) / ((2 ^ P.sx : ℝ) : ℂ) -
        (cz (Gint P td C₁ p i j) / ((2 ^ P.sm : ℝ) : ℂ) * (cz (ed C₁.e p i ((j + C₁.rot) % P.n)) / ((2 ^ P.se : ℝ) : ℂ)) +
          cz (Gint P td C₂ p i j) / ((2 ^ P.sm : ℝ) : ℂ) * (cz (ed C₂.e p i ((j + C₂.rot) % P.n)) / ((2 ^ P.se : ℝ) : ℂ)) +
          cz (Gint P td C₃ p i j) / ((2 ^ P.sm : ℝ) : ℂ) * (cz (ed C₃.e p i ((j + C₃.rot) % P.n)) / ((2 ^ P.se : ℝ) : ℂ))) / 2‖ ≤
      √2 * (1 / 2) * (1 / 2 ^ P.sx) := by
  have hs := h.sx_hi
  have hx : (0 : ℝ) < 2 ^ P.sx := by positivity
  have hsX : (2 : ℝ) ^ P.sX * 2 ^ P.sx = 2 ^ P.sm * 2 ^ P.se * 2 := by
    rw [← pow_add, ← pow_add, ← pow_succ]
    congr 1
    unfold Par.sX
    omega
  have hsXc : ((2 ^ P.sX : ℝ) : ℂ) * ((2 ^ P.sx : ℝ) : ℂ) = ((2 ^ P.sm : ℝ) : ℂ) * ((2 ^ P.se : ℝ) : ℂ) * 2 := by exact_mod_cast hsX
  have n1 : ((2 ^ P.sX : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 : ℝ) ^ P.sX ≠ 0)
  have n2 : ((2 ^ P.sx : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have n3 : ((2 ^ P.sm : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 : ℝ) ^ P.sm ≠ 0)
  have n4 : ((2 ^ P.se : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 : ℝ) ^ P.se ≠ 0)
  set N1 : ℤ := (([C₁, C₂, C₃] : List Corner).map fun C : Corner =>
    (Gint P td C p i j).1 * (ed C.e p i ((j + C.rot) % P.n)).1 - (Gint P td C p i j).2 * (ed C.e p i ((j + C.rot) % P.n)).2).sum with hN1
  set N2 : ℤ := (([C₁, C₂, C₃] : List Corner).map fun C : Corner =>
    (Gint P td C p i j).1 * (ed C.e p i ((j + C.rot) % P.n)).2 + (Gint P td C p i j).2 * (ed C.e p i ((j + C.rot) % P.n)).1).sum with hN2
  have hcut := cut_err2 N1 N2 (m := P.sX) (by unfold Par.sX; omega)
  have hXi : Xint P td ed [C₁, C₂, C₃] p i j = ((N1 + 2 ^ (P.sX - 1)) / 2 ^ P.sX, (N2 + 2 ^ (P.sX - 1)) / 2 ^ P.sX) := rfl
  rw [← hXi] at hcut
  have hN : cz (N1, N2) = cz (Gint P td C₁ p i j) * cz (ed C₁.e p i ((j + C₁.rot) % P.n)) + cz (Gint P td C₂ p i j) * cz (ed C₂.e p i ((j + C₂.rot) % P.n)) +
      cz (Gint P td C₃ p i j) * cz (ed C₃.e p i ((j + C₃.rot) % P.n)) := by
    rw [hN1, hN2]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    apply Complex.ext
    · simp only [cz, Complex.add_re, Complex.mul_re]
      push_cast
      ring
    · simp only [cz, Complex.add_im, Complex.mul_im]
      push_cast
      ring
  set a₁ : ℂ := cz (Gint P td C₁ p i j)
  set a₂ : ℂ := cz (Gint P td C₂ p i j)
  set a₃ : ℂ := cz (Gint P td C₃ p i j)
  set d₁ : ℂ := cz (ed C₁.e p i ((j + C₁.rot) % P.n))
  set d₂ : ℂ := cz (ed C₂.e p i ((j + C₂.rot) % P.n))
  set d₃ : ℂ := cz (ed C₃.e p i ((j + C₃.rot) % P.n))
  have e1 : (a₁ / ((2 ^ P.sm : ℝ) : ℂ) * (d₁ / ((2 ^ P.se : ℝ) : ℂ)) + a₂ / ((2 ^ P.sm : ℝ) : ℂ) * (d₂ / ((2 ^ P.se : ℝ) : ℂ)) +
      a₃ / ((2 ^ P.sm : ℝ) : ℂ) * (d₃ / ((2 ^ P.se : ℝ) : ℂ))) / 2 = cz (N1, N2) / ((2 ^ P.sX : ℝ) : ℂ) / ((2 ^ P.sx : ℝ) : ℂ) := by
    rw [hN, div_div _ ((2 ^ P.sX : ℝ) : ℂ), hsXc]
    field_simp
  rw [e1, ← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_right hcut (by positivity)
end Round
end
end E99Hoop.PairCert
end

section -- E99Hoop.Sound.BoundsForm
open scoped EuclideanGeometry
open Real E99Hoop.PairCert
namespace E99Hoop.Sound.Bounds
noncomputable section
variable (w : WaveCoef)
def Sd (j : ℕ) (t : ℝ) : ℝ := iteratedDeriv j (sinP w) t
def Pd (j : ℕ) (t : ℝ) : ℝ := iteratedDeriv j (polP w) t
theorem sin_shift (x : ℝ) : Real.sin (x + ((0 : ℕ) : ℝ) * (π / 2)) = Real.sin x ∧ Real.sin (x + ((1 : ℕ) : ℝ) * (π / 2)) = Real.cos x ∧
    Real.sin (x + ((2 : ℕ) : ℝ) * (π / 2)) = -Real.sin x ∧ Real.sin (x + ((3 : ℕ) : ℝ) * (π / 2)) = -Real.cos x ∧
    Real.sin (x + ((4 : ℕ) : ℝ) * (π / 2)) = Real.sin x := by
  refine ⟨by simp, by simp [Real.sin_add_pi_div_two], ?_, ?_, ?_⟩
  · rw [show x + ((2 : ℕ) : ℝ) * (π / 2) = x + π by push_cast; ring, Real.sin_add_pi]
  · rw [show x + ((3 : ℕ) : ℝ) * (π / 2) = (x + π / 2) + π by push_cast; ring, Real.sin_add_pi, Real.sin_add_pi_div_two]
  · rw [show x + ((4 : ℕ) : ℝ) * (π / 2) = x + 2 * π by push_cast; ring, Real.sin_add_two_pi]
theorem cos_shift (x : ℝ) : Real.cos (x + ((0 : ℕ) : ℝ) * (π / 2)) = Real.cos x ∧ Real.cos (x + ((1 : ℕ) : ℝ) * (π / 2)) = -Real.sin x ∧
    Real.cos (x + ((2 : ℕ) : ℝ) * (π / 2)) = -Real.cos x ∧ Real.cos (x + ((3 : ℕ) : ℝ) * (π / 2)) = Real.sin x ∧
    Real.cos (x + ((4 : ℕ) : ℝ) * (π / 2)) = Real.cos x := by
  refine ⟨by simp, by simp [Real.cos_add_pi_div_two], ?_, ?_, ?_⟩
  · rw [show x + ((2 : ℕ) : ℝ) * (π / 2) = x + π by push_cast; ring, Real.cos_add_pi]
  · rw [show x + ((3 : ℕ) : ℝ) * (π / 2) = (x + π / 2) + π by push_cast; ring, Real.cos_add_pi, Real.cos_add_pi_div_two, neg_neg]
  · rw [show x + ((4 : ℕ) : ℝ) * (π / 2) = x + 2 * π by push_cast; ring, Real.cos_add_two_pi]
theorem cosN_forms (n t : ℝ) :
    iteratedDeriv 0 (fun t : ℝ => Real.cos (n * t) * sinP w t) t = Real.cos (n * t) * Sd w 0 t ∧
    iteratedDeriv 1 (fun t : ℝ => Real.cos (n * t) * sinP w t) t = Real.cos (n * t) * Sd w 1 t - n * Real.sin (n * t) * Sd w 0 t ∧
    iteratedDeriv 2 (fun t : ℝ => Real.cos (n * t) * sinP w t) t =
      Real.cos (n * t) * Sd w 2 t - 2 * n * Real.sin (n * t) * Sd w 1 t - n ^ 2 * Real.cos (n * t) * Sd w 0 t ∧
    iteratedDeriv 3 (fun t : ℝ => Real.cos (n * t) * sinP w t) t =
      Real.cos (n * t) * Sd w 3 t - 3 * n * Real.sin (n * t) * Sd w 2 t - 3 * n ^ 2 * Real.cos (n * t) * Sd w 1 t +
        n ^ 3 * Real.sin (n * t) * Sd w 0 t ∧
    iteratedDeriv 4 (fun t : ℝ => Real.cos (n * t) * sinP w t) t =
      Real.cos (n * t) * Sd w 4 t - 4 * n * Real.sin (n * t) * Sd w 3 t - 6 * n ^ 2 * Real.cos (n * t) * Sd w 2 t +
        4 * n ^ 3 * Real.sin (n * t) * Sd w 1 t + n ^ 4 * Real.cos (n * t) * Sd w 0 t := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := cos_shift (n * t)
  have key : ∀ j : ℕ, iteratedDeriv j (fun t : ℝ => Real.cos (n * t) * sinP w t) t =
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (n ^ i * Real.cos (n * t + i * (π / 2))) * Sd w (j - i) t := fun j => by
    rw [iteratedDeriv_fun_mul (contDiff_cosN n).contDiffAt (contDiff_sinP w).contDiffAt]
    simp only [iter_cosN, Sd]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [key] <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, Nat.choose, Nat.sub_self, Nat.sub_zero, Nat.reduceSub,
      Nat.reduceAdd] <;> push_cast <;> ring
theorem sinN_forms (n t : ℝ) :
    iteratedDeriv 0 (fun t : ℝ => Real.sin (n * t) * sinP w t) t = Real.sin (n * t) * Sd w 0 t ∧
    iteratedDeriv 1 (fun t : ℝ => Real.sin (n * t) * sinP w t) t = Real.sin (n * t) * Sd w 1 t + n * Real.cos (n * t) * Sd w 0 t ∧
    iteratedDeriv 2 (fun t : ℝ => Real.sin (n * t) * sinP w t) t =
      Real.sin (n * t) * Sd w 2 t + 2 * n * Real.cos (n * t) * Sd w 1 t - n ^ 2 * Real.sin (n * t) * Sd w 0 t ∧
    iteratedDeriv 3 (fun t : ℝ => Real.sin (n * t) * sinP w t) t =
      Real.sin (n * t) * Sd w 3 t + 3 * n * Real.cos (n * t) * Sd w 2 t - 3 * n ^ 2 * Real.sin (n * t) * Sd w 1 t -
        n ^ 3 * Real.cos (n * t) * Sd w 0 t ∧
    iteratedDeriv 4 (fun t : ℝ => Real.sin (n * t) * sinP w t) t =
      Real.sin (n * t) * Sd w 4 t + 4 * n * Real.cos (n * t) * Sd w 3 t - 6 * n ^ 2 * Real.sin (n * t) * Sd w 2 t -
        4 * n ^ 3 * Real.cos (n * t) * Sd w 1 t + n ^ 4 * Real.sin (n * t) * Sd w 0 t := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := sin_shift (n * t)
  have key : ∀ j : ℕ, iteratedDeriv j (fun t : ℝ => Real.sin (n * t) * sinP w t) t =
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (n ^ i * Real.sin (n * t + i * (π / 2))) * Sd w (j - i) t := fun j => by
    rw [iteratedDeriv_fun_mul (contDiff_sinN n).contDiffAt (contDiff_sinP w).contDiffAt]
    simp only [iter_sinN, Sd]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [key] <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, Nat.choose, Nat.sub_self, Nat.sub_zero, Nat.reduceSub,
      Nat.reduceAdd] <;> push_cast <;> ring
theorem sinP_forms (t : ℝ) :
    Sd w 0 t = sinP w t ∧ Sd w 1 t = ph1 w t * cosP w t ∧ Sd w 2 t = -(ph1 w t * ph1 w t * sinP w t + ph w t * cosP w t) ∧
    Sd w 3 t = 3 * (ph1 w t * ph w t * sinP w t) - (ph1 w t * ph1 w t * ph1 w t + ph1 w t) * cosP w t ∧
    Sd w 4 t = (ph1 w t * ph1 w t * (ph1 w t * ph1 w t) + 4 * (ph1 w t * ph1 w t) - 3 * (ph w t * ph w t)) * sinP w t +
      (6 * (ph1 w t * ph1 w t * ph w t) + ph w t) * cosP w t := by
  have hf := hasDerivAt_ph w
  have ha := hasDerivAt_ph1 w
  have hs : ∀ t : ℝ, HasDerivAt (sinP w) (ph1 w t * cosP w t) t := fun t => ((hf t).sin).congr_deriv (by rw [cosP]; ring)
  have hc : ∀ t : ℝ, HasDerivAt (cosP w) (-(ph1 w t * sinP w t)) t := fun t => ((hf t).cos).congr_deriv (by rw [sinP]; ring)
  have e1 : iteratedDeriv 1 (sinP w) = fun t : ℝ => ph1 w t * cosP w t := by rw [iteratedDeriv_one, deriv_sinP]
  have e2 : iteratedDeriv 2 (sinP w) = fun t : ℝ => -(ph1 w t * ph1 w t * sinP w t + ph w t * cosP w t) := by
    rw [iteratedDeriv_succ, e1]
    funext t
    exact (((ha t).mul (hc t)).congr_deriv (by ring)).deriv
  have e3 : iteratedDeriv 3 (sinP w) = fun t : ℝ => 3 * (ph1 w t * ph w t * sinP w t) - (ph1 w t * ph1 w t * ph1 w t + ph1 w t) * cosP w t := by
    rw [iteratedDeriv_succ, e2]
    funext t
    exact ((((((ha t).mul (ha t)).mul (hs t)).add ((hf t).mul (hc t))).neg).congr_deriv (by simp only [Pi.mul_apply]; ring)).deriv
  refine ⟨by rw [Sd, iteratedDeriv_zero], by rw [Sd, e1], by rw [Sd, e2], by rw [Sd, e3], ?_⟩
  rw [Sd, iteratedDeriv_succ, e3]
  exact (((((((ha t).mul (hf t)).mul (hs t)).const_mul 3)).sub ((((((ha t).mul (ha t)).mul (ha t)).add (ha t)).mul (hc t)))).congr_deriv
    (by simp only [Pi.mul_apply, Pi.add_apply]; ring)).deriv
theorem polP_forms (t c s : ℝ) (hc : c = Real.cos (3 * t)) (hs : s = Real.sin (3 * t)) (N0 N1 N2 N3 N4 : ℝ)
    (h0 : N0 = 3 * (c * Sd w 0 t))
    (h1 : N1 = 3 * (c * Sd w 1 t - 3 * (s * Sd w 0 t)) - 3 * (c * Pd w 0 t))
    (h2 : N2 = 3 * (c * Sd w 2 t - 6 * (s * Sd w 1 t) - 9 * (c * Sd w 0 t)) - (6 * (c * Pd w 1 t) - 9 * N0))
    (h3 : N3 = 3 * (c * Sd w 3 t - 9 * (s * Sd w 2 t) - 27 * (c * Sd w 1 t) + 27 * (s * Sd w 0 t)) -
      (9 * (c * Pd w 2 t) - 27 * N1 - 27 * (c * Pd w 0 t)))
    (h4 : N4 = 3 * (c * Sd w 4 t - 12 * (s * Sd w 3 t) - 54 * (c * Sd w 2 t) + 108 * (s * Sd w 1 t) + 81 * (c * Sd w 0 t)) -
      (12 * (c * Pd w 3 t) - 54 * N2 - 108 * (c * Pd w 1 t) + 81 * N0)) :
    Pd w 0 t * s = N0 ∧ Pd w 1 t * s = N1 ∧ Pd w 2 t * s = N2 ∧ Pd w 3 t * s = N3 ∧ Pd w 4 t * s = N4 := by
  obtain ⟨k0, k1, k2, k3, k4⟩ := cosN_forms w 3 t
  obtain ⟨g0, g1, g2, g3, g4⟩ := sin_shift (3 * t)
  simp only [← hc, ← hs] at k0 k1 k2 k3 k4 g0 g1 g2 g3 g4
  have key : ∀ j : ℕ, ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (3 ^ i * Real.sin (3 * t + i * (π / 2))) * Pd w (j - i) t =
      3 * iteratedDeriv j (fun t : ℝ => Real.cos (3 * t) * sinP w t) t := fun j => by
    rw [← polP_leibniz]
    simp only [iter_sinN, Pd]
  have q0 := key 0
  have q1 := key 1
  have q2 := key 2
  have q3 := key 3
  have q4 := key 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, g0, g1, g2, g3, g4, k0, k1, k2, k3, k4, Nat.choose, Nat.sub_self, Nat.sub_zero,
    Nat.reduceSub, Nat.reduceAdd] at q0 q1 q2 q3 q4
  push_cast at q0 q1 q2 q3 q4
  have r0 : Pd w 0 t * s = N0 := by rw [h0]; linarith
  have r1 : Pd w 1 t * s = N1 := by rw [h1]; linarith
  have r2 : Pd w 2 t * s = N2 := by rw [h2, ← r0]; linarith
  have r3 : Pd w 3 t * s = N3 := by rw [h3, ← r1]; linarith
  have r4 : Pd w 4 t * s = N4 := by rw [h4, ← r2, ← r0]; linarith
  exact ⟨r0, r1, r2, r3, r4⟩
def Xr (n : ℝ) (a b : ℤ) (t : ℝ) : ℝ := a * Real.cos (n * t) + b * Real.sin (n * t)
def Yr (n : ℝ) (a b : ℤ) (t : ℝ) : ℝ := b * Real.cos (n * t) - a * Real.sin (n * t)
def Vr (c a1 a2 a3 b1 b2 b3 : ℤ) (t : ℝ) (j : ℕ) : ℝ :=
  let T0 : ℝ := Xr 6 a1 b1 t + Xr 12 a2 b2 t + Xr 18 a3 b3 t
  let T1 : ℝ := 6 * Yr 6 a1 b1 t + 12 * Yr 12 a2 b2 t + 18 * Yr 18 a3 b3 t
  let T2 : ℝ := -(36 * Xr 6 a1 b1 t + 144 * Xr 12 a2 b2 t + 324 * Xr 18 a3 b3 t)
  let T3 : ℝ := -(216 * Yr 6 a1 b1 t + 1728 * Yr 12 a2 b2 t + 5832 * Yr 18 a3 b3 t)
  let T4 : ℝ := 1296 * Xr 6 a1 b1 t + 20736 * Xr 12 a2 b2 t + 104976 * Xr 18 a3 b3 t
  match j with
  | 0 => c * Pd w 0 t + T0 * Sd w 0 t
  | 1 => c * Pd w 1 t + T1 * Sd w 0 t + T0 * Sd w 1 t
  | 2 => c * Pd w 2 t + T2 * Sd w 0 t + 2 * (T1 * Sd w 1 t) + T0 * Sd w 2 t
  | 3 => c * Pd w 3 t + T3 * Sd w 0 t + 3 * (T2 * Sd w 1 t) + 3 * (T1 * Sd w 2 t) + T0 * Sd w 3 t
  | _ => c * Pd w 4 t + T4 * Sd w 0 t + 4 * (T3 * Sd w 1 t) + 6 * (T2 * Sd w 2 t) + 4 * (T1 * Sd w 3 t) + T0 * Sd w 4 t
theorem Vr_eq (c a1 a2 a3 b1 b2 b3 : ℤ) (t : ℝ) (j : ℕ) (hj : j ≤ 4) :
    Vr w c a1 a2 a3 b1 b2 b3 t j = c * iteratedDeriv j (polP w) t +
      (a1 * iteratedDeriv j (fun t : ℝ => Real.cos (6 * t) * sinP w t) t + b1 * iteratedDeriv j (fun t : ℝ => Real.sin (6 * t) * sinP w t) t +
      (a2 * iteratedDeriv j (fun t : ℝ => Real.cos (12 * t) * sinP w t) t + b2 * iteratedDeriv j (fun t : ℝ => Real.sin (12 * t) * sinP w t) t) +
      (a3 * iteratedDeriv j (fun t : ℝ => Real.cos (18 * t) * sinP w t) t + b3 * iteratedDeriv j (fun t : ℝ => Real.sin (18 * t) * sinP w t) t)) := by
  obtain ⟨u0, u1, u2, u3, u4⟩ := cosN_forms w 6 t
  obtain ⟨v0, v1, v2, v3, v4⟩ := cosN_forms w 12 t
  obtain ⟨x0, x1, x2, x3, x4⟩ := cosN_forms w 18 t
  obtain ⟨u0', u1', u2', u3', u4'⟩ := sinN_forms w 6 t
  obtain ⟨v0', v1', v2', v3', v4'⟩ := sinN_forms w 12 t
  obtain ⟨x0', x1', x2', x3', x4'⟩ := sinN_forms w 18 t
  interval_cases j
  · rw [u0, v0, x0, u0', v0', x0']
    simp only [Vr, Xr, Pd]
    ring
  · rw [u1, v1, x1, u1', v1', x1']
    simp only [Vr, Xr, Yr, Pd]
    ring
  · rw [u2, v2, x2, u2', v2', x2']
    simp only [Vr, Xr, Yr, Pd]
    ring
  · rw [u3, v3, x3, u3', v3', x3']
    simp only [Vr, Xr, Yr, Pd]
    ring
  · rw [u4, v4, x4, u4', v4', x4']
    simp only [Vr, Xr, Yr, Pd]
    ring
theorem wave_forms (r : IntWave) (h3 : r.α.length = 3) (t : ℝ) (j : ℕ) (hj : j ≤ 4) :
    (iteratedDeriv j (wt r.toCoef) t).re * 1048576 = Vr r.toCoef r.c.1 (r.α.getD 0 (0, 0)).1 (r.α.getD 1 (0, 0)).1 (r.α.getD 2 (0, 0)).1
      (r.β.getD 0 (0, 0)).1 (r.β.getD 1 (0, 0)).1 (r.β.getD 2 (0, 0)).1 t j ∧
    (iteratedDeriv j (wt r.toCoef) t).im * 1048576 = Vr r.toCoef r.c.2 (r.α.getD 0 (0, 0)).2 (r.α.getD 1 (0, 0)).2 (r.α.getD 2 (0, 0)).2
      (r.β.getD 0 (0, 0)).2 (r.β.getD 1 (0, 0)).2 (r.β.getD 2 (0, 0)).2 t j := by
  have hd : r.toCoef.deg = 3 := h3
  rw [iter_W, hd, Vr_eq _ _ _ _ _ _ _ _ _ _ hj, Vr_eq _ _ _ _ _ _ _ _ _ _ hj]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [show ((6 * 1 : ℕ) : ℝ) = 6 by norm_num, show ((6 * (1 + 1) : ℕ) : ℝ) = 12 by norm_num, show ((6 * (2 + 1) : ℕ) : ℝ) = 18 by norm_num]
  simp only [IntWave.toCoef, coef20, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, zero_add]
  constructor <;> ring
end
end E99Hoop.Sound.Bounds
end

section -- E99Hoop.Cert.CornerForm
open scoped EuclideanGeometry
open Real
namespace E99Hoop.PairCert
noncomputable section
def sumW (ws : List WaveCoef) (G : WaveCoef → ℝ → ℂ) (β : ℝ) (z : R2d) : ℝ := (ws.map fun w : WaveCoef => (G w β * w.E z).re).sum
theorem sumW_nil (G : WaveCoef → ℝ → ℂ) (β : ℝ) (z : R2d) : sumW [] G β z = 0 := rfl
theorem sumW_cons (w : WaveCoef) (ws : List WaveCoef) (G : WaveCoef → ℝ → ℂ) (β : ℝ) (z : R2d) :
    sumW (w :: ws) G β z = (G w β * w.E z).re + sumW ws G β z := by
  rw [sumW, List.map_cons, List.sum_cons, sumW]
theorem sumW_gw (ws : List WaveCoef) (β : ℝ) (z : R2d) : sumW ws gw β z = stepU ws β (z + (1 / 2 : ℝ) • e β) := by
  rw [sumW, stepU]
  apply congrArg List.sum
  refine List.map_congr_left fun w _ => ?_
  rw [gw, w.E_add, mul_assoc, mul_comm (w.E z)]
theorem sumW_gw_pi (ws : List WaveCoef) (β : ℝ) (z : R2d) : -sumW ws gw (β + π) z = stepU ws β (z - (1 / 2 : ℝ) • e β) := by
  have h : ∀ w : WaveCoef, (gw w (β + π) * w.E z).re = -(w.W (e β) * w.E (z - (1 / 2 : ℝ) • e β)).re := by
    intro w
    rw [gw, e_add_pi, w.W_neg, smul_neg, sub_eq_add_neg, w.E_add, mul_assoc, mul_comm (w.E z), neg_mul, Complex.neg_re]
  induction ws with
  | nil => simp [sumW, stepU]
  | cons w ws ih =>
    rw [sumW_cons, neg_add, ih, h, neg_neg]
    simp only [stepU, List.map_cons, List.sum_cons]
theorem gw_two_pi (w : WaveCoef) (β : ℝ) : gw w (β + 2 * π) = gw w β := by rw [gw, gw, e_add_two_pi]
theorem sumW_two_pi (ws : List WaveCoef) (β : ℝ) (z : R2d) : sumW ws gw (β + 2 * π) z = sumW ws gw β z := by
  rw [sumW, sumW]
  simp only [gw_two_pi]
def corner4 (ws : List WaveCoef) (G : WaveCoef → ℝ → ℂ) (z : R2d) (θ Al Bl Ac Bc : ℝ) : ℝ :=
  sumW ws G (θ + Al + π / 2 + Bl) z + sumW ws G (θ + Al + π / 2 - Bl) z - sumW ws G (θ + 3 * π / 2 - Ac + Bc) z -
    sumW ws G (θ + 3 * π / 2 - Ac - Bc) z
theorem cornerSum (ws : List WaveCoef) (G : WaveCoef → ℝ → ℂ) (O : R2d) (ω R A₁ A₂ A₃ B₁ B₂ B₃ : ℝ) :
    (ws.map fun w : WaveCoef => (w.E O * cornerX' w (G w) ω R A₁ A₂ A₃ B₁ B₂ B₃).re).sum =
      (corner4 ws G (O + R • e ω) ω A₃ B₃ A₂ B₂ + corner4 ws G (O + R • e (ω + 2 * A₃)) (ω + 2 * A₃) A₁ B₁ A₃ B₃ +
        corner4 ws G (O + R • e (ω + 2 * A₃ + 2 * A₁)) (ω + 2 * A₃ + 2 * A₁) A₂ B₂ A₁ B₁) / 2 := by
  induction ws with
  | nil => simp [corner4, sumW]
  | cons w ws ih =>
    have h2 : ∀ x : ℂ, (x / 2).re = x.re / 2 := fun x => by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
    have h : (w.E O * cornerX' w (G w) ω R A₁ A₂ A₃ B₁ B₂ B₃).re =
        ((cornerG' (G w) ω A₃ B₃ A₂ B₂ * w.E (O + R • e ω)).re +
          (cornerG' (G w) (ω + 2 * A₃) A₁ B₁ A₃ B₃ * w.E (O + R • e (ω + 2 * A₃))).re +
          (cornerG' (G w) (ω + 2 * A₃ + 2 * A₁) A₂ B₂ A₁ B₁ * w.E (O + R • e (ω + 2 * A₃ + 2 * A₁))).re) / 2 := by
      rw [w.E_add, w.E_add, w.E_add, ← Complex.add_re, ← Complex.add_re, ← h2, cornerX']
      congr 1
      ring
    have h4 : ∀ (z : R2d) (θ Al Bl Ac Bc : ℝ), corner4 (w :: ws) G z θ Al Bl Ac Bc =
        (cornerG' (G w) θ Al Bl Ac Bc * w.E z).re + corner4 ws G z θ Al Bl Ac Bc := by
      intro z θ Al Bl Ac Bc
      simp only [corner4, sumW_cons, cornerG', sub_mul, add_mul, Complex.sub_re, Complex.add_re]
      ring
    rw [List.map_cons, List.sum_cons, ih, h, h4, h4, h4]
    ring
theorem sideVal_eq (ws : List WaveCoef) (O : R2d) (R ψ A B : ℝ) (hB : Real.cos B = R * Real.sin A) :
    Sound.sideVal ws (O + (R * Real.cos A) • e ψ) (ψ + π / 2) B =
      (sumW ws gw (ψ + π / 2 + B) (O + R • e (ψ - A)) + sumW ws gw (ψ + π / 2 - B) (O + R • e (ψ - A)) -
        sumW ws gw (ψ + π / 2 + B + π) (O + R • e (ψ + A)) - sumW ws gw (ψ + π / 2 - B + π) (O + R • e (ψ + A))) / 2 := by
  have hs : Real.cos B • e (ψ + π / 2) = (1 / 2 : ℝ) • e (ψ + π / 2 + B) + (1 / 2 : ℝ) • e (ψ + π / 2 - B) := by
    apply ext2
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_add (ψ + π / 2), Real.cos_sub (ψ + π / 2)]
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_add (ψ + π / 2), Real.sin_sub (ψ + π / 2)]
      ring
  have h1 : O + R • e (ψ - A) = O + (R * Real.cos A) • e ψ - Real.cos B • e (ψ + π / 2) := by
    rw [hB]
    apply ext2
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_sub, Real.cos_add_pi_div_two]
      ring
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_sub, Real.sin_add_pi_div_two]
      ring
  have h2 : O + R • e (ψ + A) = O + (R * Real.cos A) • e ψ + Real.cos B • e (ψ + π / 2) := by
    rw [hB]
    apply ext2
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_add ψ A, Real.cos_add_pi_div_two]
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_add ψ A, Real.sin_add_pi_div_two]
      ring
  rw [sub_eq_add_neg _ (sumW ws gw (ψ + π / 2 - B + π) _), sub_eq_add_neg _ (sumW ws gw (ψ + π / 2 + B + π) _), sumW_gw_pi, sumW_gw_pi, sumW_gw,
    sumW_gw, h1, h2, hs, Sound.sideVal]
  generalize O + (R * Real.cos A) • e ψ = m
  generalize (1 / 2 : ℝ) • e (ψ + π / 2 + B) = u
  generalize (1 / 2 : ℝ) • e (ψ + π / 2 - B) = v
  rw [show m - (u + v) + u = m - v by abel, show m - (u + v) + v = m - u by abel, show m + (u + v) - u = m + v by abel,
    show m + (u + v) - v = m + u by abel]
  ring
theorem circSum_corner4 (ws : List WaveCoef) (O : R2d) (ω α A₁ A₂ A₃ : ℝ) (hs : AngleShape α A₁ A₂ A₃) :
    circSum (tablePhi ws) O ω α A₁ A₃ =
      (corner4 ws gw (O + circR α • e ω) ω A₃ (Real.arccos (circR α * Real.sin A₃)) A₂ (Real.arccos (circR α * Real.sin A₂)) +
        corner4 ws gw (O + circR α • e (ω + 2 * A₃)) (ω + 2 * A₃) A₁ (Real.arccos (circR α * Real.sin A₁)) A₃ (Real.arccos (circR α * Real.sin A₃)) +
        corner4 ws gw (O + circR α • e (ω + 2 * A₃ + 2 * A₁)) (ω + 2 * A₃ + 2 * A₁) A₂ (Real.arccos (circR α * Real.sin A₂)) A₁
          (Real.arccos (circR α * Real.sin A₁))) / 2 := by
  obtain ⟨s1, s2, s3⟩ := hs.side
  obtain ⟨-, -, b1, c1⟩ := Sound.arccos_side s1.1 s1.2
  obtain ⟨-, -, b2, c2⟩ := Sound.arccos_side s2.1 s2.2
  obtain ⟨-, -, b3, c3⟩ := Sound.arccos_side s3.1 s3.2
  have hsum : A₁ + A₂ + A₃ = π := hs.2.2.2.2
  rw [Sound.circSum_sides ws O ω α hsum b1 b2 b3 c1 c2 c3, sideVal_eq ws O _ _ _ _ c1, sideVal_eq ws O _ _ _ _ c2, sideVal_eq ws O _ _ _ _ c3]
  generalize Real.arccos (circR α * Real.sin A₁) = B₁
  generalize Real.arccos (circR α * Real.sin A₂) = B₂
  generalize Real.arccos (circR α * Real.sin A₃) = B₃
  generalize circR α = R
  have p1 : ω + A₃ - A₃ = ω := by ring
  have p2 : ω + A₃ + A₃ = ω + 2 * A₃ := by ring
  have p3 : ω + 2 * A₃ + A₁ - A₁ = ω + 2 * A₃ := by ring
  have p4 : ω + 2 * A₃ + A₁ + A₁ = ω + 2 * A₃ + 2 * A₁ := by ring
  have p5 : ω + 2 * A₃ + 2 * A₁ + A₂ - A₂ = ω + 2 * A₃ + 2 * A₁ := by ring
  have p6 : ω + 2 * A₃ + 2 * A₁ + A₂ + A₂ = ω + 2 * π := by linarith
  rw [p1, p2, p3, p4, p5, p6, e_add_two_pi]
  have q1 : ∀ B : ℝ, ω + A₃ + π / 2 + B + π = ω + 2 * A₃ + 3 * π / 2 - A₃ + B := fun B => by ring
  have q2 : ω + A₃ + π / 2 - B₃ + π = ω + 2 * A₃ + 3 * π / 2 - A₃ - B₃ := by ring
  have q3 : ω + 2 * A₃ + A₁ + π / 2 + B₁ + π = ω + 2 * A₃ + 2 * A₁ + 3 * π / 2 - A₁ + B₁ := by ring
  have q4 : ω + 2 * A₃ + A₁ + π / 2 - B₁ + π = ω + 2 * A₃ + 2 * A₁ + 3 * π / 2 - A₁ - B₁ := by ring
  have q5 : ω + 2 * A₃ + 2 * A₁ + A₂ + π / 2 + B₂ + π = ω + 3 * π / 2 - A₂ + B₂ + 2 * π := by linarith
  have q6 : ω + 2 * A₃ + 2 * A₁ + A₂ + π / 2 - B₂ + π = ω + 3 * π / 2 - A₂ - B₂ + 2 * π := by linarith
  rw [q1, q2, q3, q4, q5, q6, sumW_two_pi, sumW_two_pi]
  simp only [corner4]
  ring
theorem cornerForm' (ws : List WaveCoef) (O : R2d) (ω α A₁ A₂ A₃ : ℝ) (hs : AngleShape α A₁ A₂ A₃) :
    circSum (tablePhi ws) O ω α A₁ A₃ = (ws.map fun w : WaveCoef => (w.E O * cornerX' w (gw w) ω (circR α) A₁ A₂ A₃ (Real.arccos (circR α * Real.sin A₁))
      (Real.arccos (circR α * Real.sin A₂)) (Real.arccos (circR α * Real.sin A₃))).re).sum := by
  rw [circSum_corner4 ws O ω α A₁ A₂ A₃ hs, cornerSum ws gw]
theorem cornerForm : CornerForm := fun ws O ω α A₁ A₂ A₃ hs _ _ _ => cornerForm' ws O ω α A₁ A₂ A₃ hs
end
end E99Hoop.PairCert
end

section -- E99Hoop.Sound.Consts
open scoped EuclideanGeometry
open Real E99Hoop.PairCert
namespace E99Hoop.Sound
noncomputable section
def Good (C : StepConst) : Prop := 3 * C.l0 ≤ C.g2 ∧ 100 * C.g2 ≤ C.g4
theorem good_R : Good constR := by
  constructor <;> norm_num [StepConst.l0, StepConst.g2, StepConst.g4, StepConst.s0, StepConst.d4, constR]
theorem good_A : Good constA := by
  constructor <;> norm_num [StepConst.l0, StepConst.g2, StepConst.g4, StepConst.s0, StepConst.d4, constA]
structure FourBounds (ws : List WaveCoef) (C : StepConst) : Prop where
  k40 : ∀ t : ℝ, derivSum ws 4 0 t ≤ C.c40
  k31 : ∀ t : ℝ, derivSum ws 3 1 t ≤ C.c31
  k22 : ∀ t : ℝ, derivSum ws 2 2 t ≤ C.c22
  k21 : ∀ t : ℝ, derivSum ws 2 1 t ≤ C.c21
  k13 : ∀ t : ℝ, derivSum ws 1 3 t ≤ C.c13
  k12 : ∀ t : ℝ, derivSum ws 1 2 t ≤ C.c12
  k11 : ∀ t : ℝ, derivSum ws 1 1 t ≤ C.c11
  k04 : ∀ t : ℝ, derivSum ws 0 4 t ≤ C.c04
  k03 : ∀ t : ℝ, derivSum ws 0 3 t ≤ C.c03
  k02 : ∀ t : ℝ, derivSum ws 0 2 t ≤ C.c02
  k01 : ∀ t : ℝ, derivSum ws 0 1 t ≤ C.c01
theorem StepBounds.four {ws : List WaveCoef} {C : StepConst} (h : StepBounds ws C) : FourBounds (ws.map changed) C :=
  ⟨h.k40, h.k31, h.k22, h.k21, h.k13, h.k12, h.k11, h.k04, h.k03, h.k02, h.k01⟩
theorem FourBounds.nonneg {ws : List WaveCoef} {C : StepConst} (h : FourBounds ws C) : 0 ≤ C.c40 ∧ 0 ≤ C.c31 ∧ 0 ≤ C.c22 ∧ 0 ≤ C.c21 ∧
    0 ≤ C.c13 ∧ 0 ≤ C.c12 ∧ 0 ≤ C.c11 ∧ 0 ≤ C.c04 ∧ 0 ≤ C.c03 ∧ 0 ≤ C.c02 ∧ 0 ≤ C.c01 :=
  ⟨(derivSum_nonneg ws 4 0 0).trans (h.k40 0), (derivSum_nonneg ws 3 1 0).trans (h.k31 0), (derivSum_nonneg ws 2 2 0).trans (h.k22 0),
    (derivSum_nonneg ws 2 1 0).trans (h.k21 0), (derivSum_nonneg ws 1 3 0).trans (h.k13 0), (derivSum_nonneg ws 1 2 0).trans (h.k12 0),
    (derivSum_nonneg ws 1 1 0).trans (h.k11 0), (derivSum_nonneg ws 0 4 0).trans (h.k04 0), (derivSum_nonneg ws 0 3 0).trans (h.k03 0),
    (derivSum_nonneg ws 0 2 0).trans (h.k02 0), (derivSum_nonneg ws 0 1 0).trans (h.k01 0)⟩
theorem d4_nonneg {ws : List WaveCoef} {C : StepConst} (h : FourBounds ws C) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ C.d4 r := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h.nonneg
  rw [StepConst.d4]
  positivity
theorem d4_mono {ws : List WaveCoef} {C : StepConst} (h : FourBounds ws C) {r r' : ℝ} (hr : 0 ≤ r) (hrr : r ≤ r') : C.d4 r ≤ C.d4 r' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h.nonneg
  rw [StepConst.d4, StepConst.d4]
  gcongr
theorem kerB_eq (n : ℕ) (a b : ℤ) (ha : ((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD (j + n) 0).sum = a)
    (hb : ((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD j 0).sum = b) : kerB n = (a : ℝ) / (b : ℝ) := by
  rw [kerB, ha, hb]
theorem kerB_mem {n : ℕ} (hn : n ≤ 4) : 0 < kerB n ∧ kerB n ≤ 1 := by
  have h : ∀ n ≤ 4, 0 < ((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD (j + n) 0).sum ∧
      ((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD (j + n) 0).sum ≤
        ((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD j 0).sum := by decide
  obtain ⟨h1, h2⟩ := h n hn
  have h3 : (0 : ℝ) < ((((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD (j + n) 0).sum : ℤ) : ℝ) := by exact_mod_cast h1
  have h4 : ((((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD (j + n) 0).sum : ℤ) : ℝ) ≤
      ((((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD j 0).sum : ℤ) : ℝ) := by exact_mod_cast h2
  rw [kerB]
  exact ⟨div_pos h3 (h3.trans_le h4), (div_le_one (h3.trans_le h4)).2 h4⟩
theorem k_changed (w : WaveCoef) : (changed w).k = w.k := rfl
theorem wt_changed (w : WaveCoef) (t : ℝ) : wt (changed w) t = wt w t / ((kerB w.p.natAbs * kerB w.q.natAbs : ℝ) : ℂ) := by
  have h1 : (changed w).trigU (e t) = w.trigU (e t) / ((kerB w.p.natAbs * kerB w.q.natAbs : ℝ) : ℂ) := by
    rw [WaveCoef.trigU, WaveCoef.trigU, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [changed]
    ring
  rw [wt, wt, WaveCoef.W, WaveCoef.W, h1, k_changed]
  simp only [changed]
  ring
theorem iteratedDeriv_wt_changed (w : WaveCoef) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (wt (changed w)) t = iteratedDeriv j (wt w) t / ((kerB w.p.natAbs * kerB w.q.natAbs : ℝ) : ℂ) := by
  induction j generalizing t with
  | zero => simp only [iteratedDeriv_zero, wt_changed]
  | succ j ih =>
    have h := (hasDerivAt_wt w j t).div_const ((kerB w.p.natAbs * kerB w.q.natAbs : ℝ) : ℂ)
    rw [iteratedDeriv_succ, show iteratedDeriv j (wt (changed w)) = fun x : ℝ => iteratedDeriv j (wt w) x /
      ((kerB w.p.natAbs * kerB w.q.natAbs : ℝ) : ℂ) from funext ih]
    exact h.deriv
theorem derivSum_le_changed (ws : List WaveCoef) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) (j i : ℕ) (t : ℝ) :
    derivSum ws j i t ≤ derivSum (ws.map changed) j i t := by
  rw [derivSum_eq, derivSum_eq, List.map_map]
  refine List.sum_le_sum fun w hw => ?_
  obtain ⟨hp0, hp1⟩ := kerB_mem (hws w hw).1
  obtain ⟨hq0, hq1⟩ := kerB_mem (hws w hw).2
  have hpq : 0 < kerB w.p.natAbs * kerB w.q.natAbs := mul_pos hp0 hq0
  have hpq1 : kerB w.p.natAbs * kerB w.q.natAbs ≤ 1 := mul_le_one₀ hp1 hq0.le hq1
  simp only [Function.comp_apply, k_changed, iteratedDeriv_wt_changed]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpq]
  have hpi := Real.pi_pos
  exact mul_le_mul_of_nonneg_left (le_div_self (norm_nonneg _) hpq hpq1) (by positivity)
theorem StepBounds.four_self {ws : List WaveCoef} {C : StepConst} (h : StepBounds ws C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) :
    FourBounds ws C := by
  have k := derivSum_le_changed ws hws
  exact ⟨fun t => (k _ _ t).trans (h.k40 t), fun t => (k _ _ t).trans (h.k31 t), fun t => (k _ _ t).trans (h.k22 t),
    fun t => (k _ _ t).trans (h.k21 t), fun t => (k _ _ t).trans (h.k13 t), fun t => (k _ _ t).trans (h.k12 t),
    fun t => (k _ _ t).trans (h.k11 t), fun t => (k _ _ t).trans (h.k04 t), fun t => (k _ _ t).trans (h.k03 t),
    fun t => (k _ _ t).trans (h.k02 t), fun t => (k _ _ t).trans (h.k01 t)⟩
end
end E99Hoop.Sound
end

section -- Erdos99Lean.DiscLaw
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
noncomputable def discEdges (A : Finset R2d) (y : R2d) (ρ : ℝ) : Finset (Sym2 R2d) :=
  (unitEdges A).filter (fun e => ∃ x ∈ e, dist x y < ρ)
noncomputable def coreDisc (A : Finset R2d) (y : R2d) (r : ℝ) : Finset R2d :=
  (core A).filter (fun v => dist v y < r)
theorem mem_discEdges (A : Finset R2d) (y : R2d) (ρ : ℝ) (e : Sym2 R2d) :
    e ∈ discEdges A y ρ ↔ e ∈ unitEdges A ∧ ∃ x ∈ e, dist x y < ρ := by
  unfold discEdges
  rw [Finset.mem_filter]
theorem mem_coreDisc (A : Finset R2d) (y : R2d) (r : ℝ) (v : R2d) :
    v ∈ coreDisc A y r ↔ v ∈ core A ∧ dist v y < r := by
  unfold coreDisc
  rw [Finset.mem_filter]
theorem lipschitz_dist_pt (y : R2d) : LipschitzWith 1 (fun v : R2d => dist v y) :=
  LipschitzWith.of_dist_le_mul fun v w => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    exact abs_dist_sub_le v w y
def OnSide (P : Finset ℂ) (y : R2d) : Prop :=
  ∃ a b, IsSide (cornersR P) a b ∧ y ∈ segment ℝ a b
theorem IsFacePolygon.onSide_of_corner {A : Finset R2d} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F)
    {y : R2d} (hy : Erdos99.toC y ∈ P) : OnSide P y := by
  obtain ⟨a, b, hya, -, -⟩ := exists_two_sides_at hP.inConvexPosition
    (hP.three_le_card hsep htf hF hb) ((mem_cornersR P y).2 hy)
  exact ⟨y, a, hya, left_mem_segment ℝ y a⟩
theorem IsFacePolygon.exists_corner_near {A : Finset R2d} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) {y : R2d} (hy : OnSide P y) :
    ∃ c, Erdos99.toC c ∈ P ∧ dist c y ≤ 1 / 2 := by
  obtain ⟨a, b, hab, hyab⟩ := hy
  have h1 := dist_add_dist_of_mem_segment hyab
  have h2 := hP.isSide_unit a b hab
  rcases le_total (dist a y) (1 / 2) with h | h
  · exact ⟨a, (mem_cornersR P a).1 hab.1, h⟩
  · refine ⟨b, (mem_cornersR P b).1 hab.2.1, ?_⟩
    rw [dist_comm]
    linarith
theorem IsPinned.cut_disc {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) {P : Finset ℂ}
    (hP : IsFacePolygon A F P) {y : R2d} (hy : OnSide P y) (ρ : ℝ)
    (ha : ∀ t ∈ diamPoints A, ρ ≤ dist y t) (hlen : 2 * ρ ≤ P.card)
    (r : ℝ) (hr1 : 1 / 2 < r) (hr2 : r ≤ ρ) :
    r + 1 ≤ ((edgesLeaving A (sublevelCore A (fun v => dist v y) r)).card : ℝ) := by
  obtain ⟨c, hc, hcy⟩ := hP.exists_corner_near hy
  have hcC : c ∈ core A := hP.cornersR_subset_core ((mem_cornersR P c).2 hc)
  have hcS : c ∈ sublevelCore A (fun v => dist v y) r :=
    (mem_sublevelCore A _ r c).2 ⟨hcC, by show dist c y < r; linarith⟩
  have hSC : sublevelCore A (fun v => dist v y) r ⊆ core A :=
    fun v hv => ((mem_sublevelCore A _ r v).1 hv).1
  have hST : ∀ p ∈ sublevelCore A (fun v => dist v y) r, p ∉ diamPoints A := by
    intro p hp hpT
    have h1 : dist p y < r := ((mem_sublevelCore A _ r p).1 hp).2
    have h2 := ha p hpT
    rw [dist_comm] at h2
    linarith
  have hj : (⌊r - 1⌋₊ : ℝ) + 1 / 2 < r := by
    rcases le_or_gt 1 r with h | h
    · have := Nat.floor_le (show (0 : ℝ) ≤ r - 1 by linarith)
      linarith
    · rw [Nat.floor_eq_zero.2 (by linarith : r - 1 < 1), Nat.cast_zero]
      linarith
  have hj2 : r - 1 < (⌊r - 1⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hjP : 2 * ⌊r - 1⌋₊ ≤ P.card := by
    have h : (2 * ⌊r - 1⌋₊ : ℝ) ≤ P.card := by linarith
    exact_mod_cast h
  have hwalk := hP.walk_sidesIn hsep htf hF hb hc ⌊r - 1⌋₊ hjP
    (sublevelCore A (fun v => dist v y) r)
    (fun x hx hxc => (mem_sublevelCore A _ r x).2 ⟨hx, by
      show dist x y < r
      linarith [dist_triangle x c y]⟩)
  have hcut := hA.cut_ineq_polygon hsep htf _ ⟨c, hcS⟩ hSC hST hF hP
  have h1 : (2 * ⌊r - 1⌋₊ : ℝ) ≤
      ((sidesIn P (sublevelCore A (fun v => dist v y) r)).card : ℝ) := by
    exact_mod_cast hwalk
  have h2 : (6 : ℝ) + ((sidesIn P (sublevelCore A (fun v => dist v y) r)).card : ℝ) ≤
      2 * ((edgesLeaving A (sublevelCore A (fun v => dist v y) r)).card : ℝ) := by
    exact_mod_cast hcut
  linarith
theorem IsPinned.disc_law {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) {P : Finset ℂ}
    (hP : IsFacePolygon A F P) {y : R2d} (hy : OnSide P y) (ρ : ℝ) (hρ : 1 / 2 < ρ)
    (ha : ∀ t ∈ diamPoints A, ρ ≤ dist y t) (hlen : 2 * ρ ≤ P.card) :
    ρ ^ 2 / 2 - 1 / 8 ≤ ((discEdges A y ρ).card : ℝ) ∧
      ρ ^ 2 / 4 + 31 / 16 ≤ ((coreDisc A y (ρ + 1)).card : ℝ) := by
  have hZ1 := coarea_sublevel A (fun v => dist v y) (lipschitz_dist_pt y) (1 / 2) ρ
  have hlow : ∫ r in (1 / 2 : ℝ)..ρ, r ≤
      ∫ r in (1 / 2 : ℝ)..ρ, ((edgesLeaving A (sublevelCore A (fun v => dist v y) r)).card : ℝ) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hρ.le
    · exact continuous_id.intervalIntegrable _ _
    · exact intervalIntegrable_card_edgesLeaving A _ (1 / 2) ρ
    · intro r hr
      have h := hA.cut_disc hsep htf hF hb hP hy ρ ha hlen r hr.1 hr.2.le
      linarith
  have hI : ∫ r in (1 / 2 : ℝ)..ρ, r = ρ ^ 2 / 2 - 1 / 8 := by
    rw [integral_id]
    ring
  rw [hI] at hlow
  have hsub : touchedEdges A (fun v => dist v y) (1 / 2) ρ ⊆ discEdges A y ρ := by
    intro e he
    unfold touchedEdges at he
    rw [Finset.mem_filter] at he
    obtain ⟨x, hx, hxρ⟩ := he.2.1
    exact (mem_discEdges A y ρ e).2 ⟨he.1, x, hx, hxρ⟩
  have hE : ((touchedEdges A (fun v => dist v y) (1 / 2) ρ).card : ℝ) ≤
      ((discEdges A y ρ).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hfirst : ρ ^ 2 / 2 - 1 / 8 ≤ ((discEdges A y ρ).card : ℝ) := by linarith
  refine ⟨hfirst, ?_⟩
  have hsubA : coreDisc A y (ρ + 1) ⊆ A :=
    fun v hv => core_subset A ((mem_coreDisc A y _ v).1 hv).1
  have hsubE : discEdges A y ρ ⊆ unitEdges (coreDisc A y (ρ + 1)) := by
    intro e he
    obtain ⟨heU, x, hx, hxy⟩ := (mem_discEdges A y ρ e).1 he
    obtain ⟨p, q, rfl, hp, hq, hpq⟩ := exists_rep_of_mem_unitEdges A e heU
    have hpC : p ∈ core A := (mem_core A p).2 ⟨hp, q, hq, hpq⟩
    have hqC : q ∈ core A := (mem_core A q).2 ⟨hq, p, hp, by rw [dist_comm]; exact hpq⟩
    have hqp : dist q p = 1 := by rw [dist_comm]; exact hpq
    have key : dist p y < ρ + 1 ∧ dist q y < ρ + 1 := by
      rcases Sym2.mem_iff.1 hx with h | h
      · rw [h] at hxy
        exact ⟨by linarith, by linarith [dist_triangle q p y]⟩
      · rw [h] at hxy
        exact ⟨by linarith [dist_triangle p q y], by linarith⟩
    rw [mk_mem_unitEdges]
    exact ⟨(mem_coreDisc A y _ p).2 ⟨hpC, key.1⟩, (mem_coreDisc A y _ q).2 ⟨hqC, key.2⟩, hpq⟩
  obtain ⟨c, hc, hcy⟩ := hP.exists_corner_near hy
  have hcC : c ∈ core A := hP.cornersR_subset_core ((mem_cornersR P c).2 hc)
  obtain ⟨a, b, hca, hbc, hab⟩ := exists_two_sides_at hP.inConvexPosition
    (hP.three_le_card hsep htf hF hb) ((mem_cornersR P c).2 hc)
  have hda : dist c a = 1 := hP.isSide_unit _ _ hca
  have hdb : dist b c = 1 := hP.isSide_unit _ _ hbc
  have haC : a ∈ core A := hP.cornersR_subset_core hca.2.1
  have hbC : b ∈ core A := hP.cornersR_subset_core hbc.1
  have hcA' : c ∈ coreDisc A y (ρ + 1) :=
    (mem_coreDisc A y _ c).2 ⟨hcC, by linarith⟩
  have haA' : a ∈ coreDisc A y (ρ + 1) :=
    (mem_coreDisc A y _ a).2 ⟨haC, by linarith [dist_triangle a c y, dist_comm c a]⟩
  have hbA' : b ∈ coreDisc A y (ρ + 1) :=
    (mem_coreDisc A y _ b).2 ⟨hbC, by linarith [dist_triangle b c y]⟩
  have hcc : c ∈ core (coreDisc A y (ρ + 1)) :=
    (mem_core _ c).2 ⟨hcA', a, haA', hda⟩
  have hac : a ∈ core (coreDisc A y (ρ + 1)) :=
    (mem_core _ a).2 ⟨haA', c, hcA', by rw [dist_comm]; exact hda⟩
  have hbc' : b ∈ core (coreDisc A y (ρ + 1)) :=
    (mem_core _ b).2 ⟨hbA', c, hcA', hdb⟩
  have h3 : 3 ≤ (core (coreDisc A y (ρ + 1))).card :=
    Finset.two_lt_card.mpr ⟨c, hcc, a, hac, b, hbc', hca.2.2.1, Ne.symm hbc.2.2.1, hab⟩
  have hsep' : ∀ p ∈ coreDisc A y (ρ + 1), ∀ q ∈ coreDisc A y (ρ + 1), p ≠ q → 1 ≤ dist p q :=
    fun p hp q hq hpq => hsep p (hsubA hp) q (hsubA hq) hpq
  have htf' : TriangleFree (coreDisc A y (ρ + 1)) := by
    intro hX
    apply htf
    obtain ⟨p, hp, q, hq, r, hr, h⟩ := hX
    exact ⟨p, hsubA hp, q, hsubA hq, r, hsubA hr, h⟩
  have hedge := card_unitEdges_add_four_le _ hsep' htf' h3
  have hcore := card_core_le (coreDisc A y (ρ + 1))
  have hdisc := Finset.card_le_card hsubE
  have hN : (discEdges A y ρ).card + 4 ≤ 2 * (coreDisc A y (ρ + 1)).card := by omega
  have hR : ((discEdges A y ρ).card : ℝ) + 4 ≤ 2 * ((coreDisc A y (ρ + 1)).card : ℝ) := by
    exact_mod_cast hN
  linarith
theorem IsNormalForm.disc_law {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) {P : Finset ℂ}
    (hP : IsFacePolygon A F P) {y : R2d} (hy : OnSide P y) (ρ : ℝ) (hρ : 1 / 2 < ρ)
    (ha : ∀ t ∈ diamPoints A, ρ ≤ dist y t) (hlen : 2 * ρ ≤ P.card) :
    ρ ^ 2 / 2 - 1 / 8 ≤ ((discEdges A y ρ).card : ℝ) ∧
      ρ ^ 2 / 4 + 31 / 16 ≤ ((coreDisc A y (ρ + 1)).card : ℝ) :=
  hA.isPinned.disc_law hsep htf hF hb hP hy ρ hρ ha hlen
theorem IsPinned.depth_bound {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) {P : Finset ℂ}
    (hP : IsFacePolygon A F P) {y : R2d} (hy : OnSide P y)
    (hlen : 2 * Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) < P.card) :
    Metric.infDist y (diamPoints A : Set R2d) ≤ Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) := by
  by_contra hcon
  have hc : Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) <
      Metric.infDist y (diamPoints A : Set R2d) := not_le.1 hcon
  have hsq : Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) ^ 2 =
      2 * ((unitEdges A).card : ℝ) + 1 / 4 := Real.sq_sqrt (by positivity)
  have hs0 := Real.sqrt_nonneg (2 * ((unitEdges A).card : ℝ) + 1 / 4)
  have hu0 : (0 : ℝ) ≤ ((unitEdges A).card : ℝ) := Nat.cast_nonneg _
  have hhalf : 1 / 2 ≤ Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) := by nlinarith
  have hρ0 : Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) <
      min (Metric.infDist y (diamPoints A : Set R2d)) ((P.card : ℝ) / 2) :=
    lt_min hc (by linarith)
  have ha : ∀ t ∈ diamPoints A,
      min (Metric.infDist y (diamPoints A : Set R2d)) ((P.card : ℝ) / 2) ≤ dist y t :=
    fun t ht => (min_le_left _ _).trans (Metric.infDist_le_dist_of_mem (Finset.mem_coe.2 ht))
  have hl : 2 * min (Metric.infDist y (diamPoints A : Set R2d)) ((P.card : ℝ) / 2) ≤ P.card := by
    have h := min_le_right (Metric.infDist y (diamPoints A : Set R2d)) ((P.card : ℝ) / 2)
    linarith
  obtain ⟨h1, -⟩ := hA.disc_law hsep htf hF hb hP hy _ (by linarith) ha hl
  have hU : ((discEdges A y (min (Metric.infDist y (diamPoints A : Set R2d))
      ((P.card : ℝ) / 2))).card : ℝ) ≤ ((unitEdges A).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  nlinarith [mul_pos (sub_pos.2 hρ0) (by linarith : (0 : ℝ) <
    min (Metric.infDist y (diamPoints A : Set R2d)) ((P.card : ℝ) / 2) +
      Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4))]
theorem IsNormalForm.depth_bound {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) {P : Finset ℂ}
    (hP : IsFacePolygon A F P) {y : R2d} (hy : OnSide P y)
    (hlen : 2 * Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) < P.card) :
    Metric.infDist y (diamPoints A : Set R2d) ≤ Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) :=
  hA.isPinned.depth_bound hsep htf hF hb hP hy hlen
theorem IsPinned.rim_bound {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) {P : Finset ℂ}
    (hP : IsFacePolygon A F P) {v : R2d} (hv : Erdos99.toC v ∈ P)
    (hΔ : 1 ≤ Metric.infDist v (diamPoints A : Set R2d)) :
    (Metric.infDist v (diamPoints A : Set R2d) + 1 ≤ P.card →
        Metric.infDist v (diamPoints A : Set R2d) < 2 * Real.sqrt ((unitEdges A).card : ℝ)) ∧
      ((P.card : ℝ) < Metric.infDist v (diamPoints A : Set R2d) + 1 →
        (P.card : ℝ) ≤ 2 * Real.sqrt (((unitEdges A).card : ℝ) + 1)) := by
  set Δ := Metric.infDist v (diamPoints A : Set R2d) with hΔdef
  have hvC : v ∈ core A := hP.cornersR_subset_core ((mem_cornersR P v).2 hv)
  have hvT : ∀ t ∈ diamPoints A, Δ ≤ dist t v := fun t ht => by
    rw [dist_comm]
    exact Metric.infDist_le_dist_of_mem (Finset.mem_coe.2 ht)
  have hu0 : (0 : ℝ) ≤ ((unitEdges A).card : ℝ) := Nat.cast_nonneg _
  have hk4 : (4 : ℝ) ≤ P.card := by exact_mod_cast hP.four_le_card hsep htf hF hb
  constructor
  · intro hk
    have hf1 : (⌊Δ / 2⌋₊ : ℝ) ≤ Δ / 2 := Nat.floor_le (by linarith)
    have hf2 : Δ / 2 < (⌊Δ / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfP : 2 * ⌊Δ / 2⌋₊ ≤ P.card := by
      have h : (2 * ⌊Δ / 2⌋₊ : ℝ) ≤ P.card := by linarith
      exact_mod_cast h
    set I := (core A).filter (fun x => dist x v ≤ ⌊Δ / 2⌋₊) with hIdef
    have hvI : v ∈ I := Finset.mem_filter.2 ⟨hvC, by rw [dist_self]; positivity⟩
    have hIC : I ⊆ core A := Finset.filter_subset _ _
    have hD : ∀ t ∈ diamPoints A, Δ - ⌊Δ / 2⌋₊ ≤ Metric.infDist t (I : Set R2d) := by
      intro t ht
      rw [Metric.le_infDist ⟨v, Finset.mem_coe.2 hvI⟩]
      intro x hx
      have hx' := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
      have h1 := hvT t ht
      have h2 := dist_triangle t x v
      linarith
    have hwalk := hP.walk_sidesIn hsep htf hF hb hv ⌊Δ / 2⌋₊ hfP I
      (fun x hx hxv => Finset.mem_filter.2 ⟨hx, hxv⟩)
    have hk1 := hA.kcount_polygon hsep htf I ⟨v, hvI⟩ hIC (Δ - ⌊Δ / 2⌋₊) (by linarith) hD hF hP
    have hT : ((touchedEdges A (fun x => Metric.infDist x (I : Set R2d)) 0
        (Δ - ⌊Δ / 2⌋₊)).card : ℝ) ≤ ((unitEdges A).card : ℝ) := by
      exact_mod_cast card_touchedEdges_le A _ 0 _
    have hw : (2 * ⌊Δ / 2⌋₊ : ℝ) ≤ ((sidesIn P I).card : ℝ) := by exact_mod_cast hwalk
    have hA1 : (6 + 2 * (⌊Δ / 2⌋₊ : ℝ)) * (Δ - ⌊Δ / 2⌋₊) ≤ 2 * ((unitEdges A).card : ℝ) := by
      have hd0 : (0 : ℝ) ≤ Δ - ⌊Δ / 2⌋₊ := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hw hd0]
    have hθ : 0 ≤ (Δ - 2 * ⌊Δ / 2⌋₊) * (2 - (Δ - 2 * ⌊Δ / 2⌋₊)) :=
      mul_nonneg (by linarith) (by linarith)
    have hkey : (Δ / 2) ^ 2 < ((unitEdges A).card : ℝ) := by nlinarith
    have hsq : Real.sqrt ((Δ / 2) ^ 2) < Real.sqrt ((unitEdges A).card : ℝ) :=
      Real.sqrt_lt_sqrt (by positivity) hkey
    rw [Real.sqrt_sq (by linarith)] at hsq
    linarith
  · intro hk
    have hD : ∀ t ∈ diamPoints A, Δ - (P.card : ℝ) / 2 ≤
        Metric.infDist t ((cornersR P : Finset R2d) : Set R2d) := by
      intro t ht
      rw [Metric.le_infDist ⟨v, Finset.mem_coe.2 ((mem_cornersR P v).2 hv)⟩]
      intro x hx
      have hx' := (mem_cornersR P x).1 (Finset.mem_coe.1 hx)
      have h0 := hP.two_mul_dist_le_card hsep htf hF hb hv hx'
      have h1 := hvT t ht
      have h2 := dist_triangle t x v
      linarith
    have hall : sidesIn P (cornersR P) = Erdos99.cSides P := by
      unfold sidesIn
      apply Finset.filter_true_of_mem
      intro e he z hz
      have hzP : z ∈ P := by
        induction e using Sym2.ind with
        | h a b =>
          have hs := hP.side_unit a b he
          rcases Sym2.mem_iff.1 hz with h | h
          · rw [h]
            exact hs.1
          · rw [h]
            exact hs.2.1
      rw [mem_cornersR, LinearIsometryEquiv.apply_symm_apply]
      exact hzP
    have hcard : (sidesIn P (cornersR P)).card = P.card := by
      rw [hall, ← hP.2.2.2]
      exact hP.card_bdryEdges hF
    have hk1 := hA.kcount_polygon hsep htf (cornersR P) ⟨v, (mem_cornersR P v).2 hv⟩
      hP.cornersR_subset_core (Δ - (P.card : ℝ) / 2) (by linarith) hD hF hP
    rw [hcard] at hk1
    have hT : ((touchedEdges A (fun x => Metric.infDist x ((cornersR P : Finset R2d) : Set R2d)) 0
        (Δ - (P.card : ℝ) / 2)).card : ℝ) ≤ ((unitEdges A).card : ℝ) := by
      exact_mod_cast card_touchedEdges_le A _ 0 _
    have hpos : 0 < (6 + (P.card : ℝ)) * ((Δ - (P.card : ℝ) / 2) - ((P.card : ℝ) / 2 - 1)) :=
      mul_pos (by linarith) (by linarith)
    have hkey : ((P.card : ℝ) / 2) ^ 2 ≤ ((unitEdges A).card : ℝ) + 1 := by nlinarith
    have hsq : Real.sqrt (((P.card : ℝ) / 2) ^ 2) ≤ Real.sqrt (((unitEdges A).card : ℝ) + 1) :=
      Real.sqrt_le_sqrt hkey
    rw [Real.sqrt_sq (by positivity)] at hsq
    linarith
theorem IsNormalForm.rim_bound {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) {P : Finset ℂ}
    (hP : IsFacePolygon A F P) {v : R2d} (hv : Erdos99.toC v ∈ P)
    (hΔ : 1 ≤ Metric.infDist v (diamPoints A : Set R2d)) :
    (Metric.infDist v (diamPoints A : Set R2d) + 1 ≤ P.card →
        Metric.infDist v (diamPoints A : Set R2d) < 2 * Real.sqrt ((unitEdges A).card : ℝ)) ∧
      ((P.card : ℝ) < Metric.infDist v (diamPoints A : Set R2d) + 1 →
        (P.card : ℝ) ≤ 2 * Real.sqrt (((unitEdges A).card : ℝ) + 1)) :=
  hA.isPinned.rim_bound hsep htf hF hb hP hv hΔ
noncomputable def deepCore (A : Finset R2d) (R : ℝ) : Finset R2d :=
  (core A).filter (fun v => R < Metric.infDist v (diamPoints A : Set R2d))
theorem mem_deepCore (A : Finset R2d) (R : ℝ) (v : R2d) :
    v ∈ deepCore A R ↔ v ∈ core A ∧ R < Metric.infDist v (diamPoints A : Set R2d) := by
  unfold deepCore
  rw [Finset.mem_filter]
theorem sidesIn_mono (P : Finset ℂ) {S S' : Finset R2d} (h : S ⊆ S') : sidesIn P S ⊆ sidesIn P S' := by
  intro e he
  unfold sidesIn at he ⊢
  rw [Finset.mem_filter] at he ⊢
  exact ⟨he.1, fun z hz => h (he.2 z hz)⟩
theorem IsPinned.rim_law {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (R : ℝ) (hR : 0 < R) :
    ((sidesIn P (deepCore A R)).card : ℝ) < 4 * ((core A).card : ℝ) / R ∧
      (0 < (sidesIn P (deepCore A R)).card →
        R * (6 + ((sidesIn P (deepCore A R)).card : ℝ)) ≤ 2 * ((unitEdges A).card : ℝ)) := by
  have hC4 : 4 ≤ (core A).card := by
    have h1 := Finset.card_le_card hP.1
    rw [cVerts_card] at h1
    exact (hP.four_le_card hsep htf hF hb).trans h1
  have hC4' : (4 : ℝ) ≤ ((core A).card : ℝ) := by exact_mod_cast hC4
  have hU := card_unitEdges_add_four_le A hsep htf (by omega)
  have hU' : ((unitEdges A).card : ℝ) + 4 ≤ 2 * ((core A).card : ℝ) := by exact_mod_cast hU
  have hpos : 0 < (sidesIn P (deepCore A R)).card →
      R * (6 + ((sidesIn P (deepCore A R)).card : ℝ)) ≤ 2 * ((unitEdges A).card : ℝ) := by
    intro ha
    obtain ⟨e, he⟩ := Finset.card_pos.1 ha
    have he' := he
    unfold sidesIn at he'
    rw [Finset.mem_filter] at he'
    obtain ⟨z, hz⟩ : ∃ z, z ∈ e := ⟨e.out.1, Sym2.out_fst_mem e⟩
    have hc := (mem_deepCore A R _).1 (he'.2 z hz)
    set ψ : R2d → ℝ := fun v => -Metric.infDist v (diamPoints A : Set R2d) with hψ
    have hψL : LipschitzWith 1 ψ := by
      refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
      rw [hψ, dist_neg_neg]
      exact (Metric.lipschitz_infDist_pt (diamPoints A : Set R2d)).dist_le_mul x y
    have hcut : ∀ r ∈ Set.Ioo (-R) 0, (6 + ((sidesIn P (deepCore A R)).card : ℝ)) / 2 ≤
        ((edgesLeaving A (sublevelCore A ψ r)).card : ℝ) := by
      intro r hr
      have hsub : deepCore A R ⊆ sublevelCore A ψ r := by
        intro v hv
        have hv' := (mem_deepCore A R v).1 hv
        rw [mem_sublevelCore]
        refine ⟨hv'.1, ?_⟩
        show -Metric.infDist v (diamPoints A : Set R2d) < r
        linarith [hr.1, hv'.2]
      have hne : (sublevelCore A ψ r).Nonempty := ⟨_, hsub (he'.2 z hz)⟩
      have hSC : sublevelCore A ψ r ⊆ core A := fun v hv => ((mem_sublevelCore A ψ r v).1 hv).1
      have hST : ∀ p ∈ sublevelCore A ψ r, p ∉ diamPoints A := by
        intro p hp hpT
        have h1 : -Metric.infDist p (diamPoints A : Set R2d) < r := ((mem_sublevelCore A ψ r p).1 hp).2
        rw [Metric.infDist_zero_of_mem (Finset.mem_coe.2 hpT)] at h1
        linarith [hr.2]
      have h1 := hA.cut_ineq_polygon hsep htf _ hne hSC hST hF hP
      have h2 := Finset.card_le_card (sidesIn_mono P hsub)
      have h1' : (6 : ℝ) + ((sidesIn P (sublevelCore A ψ r)).card : ℝ) ≤
          2 * ((edgesLeaving A (sublevelCore A ψ r)).card : ℝ) := by exact_mod_cast h1
      have h2' : ((sidesIn P (deepCore A R)).card : ℝ) ≤ ((sidesIn P (sublevelCore A ψ r)).card : ℝ) := by
        exact_mod_cast h2
      linarith
    have hint := intervalIntegral.integral_mono_on_of_le_Ioo (by linarith : -R ≤ (0 : ℝ))
      intervalIntegrable_const (intervalIntegrable_card_edgesLeaving A ψ (-R) 0) hcut
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, zero_add] at hint
    have hZ1 := coarea_sublevel A ψ hψL (-R) 0
    have hT : ((touchedEdges A ψ (-R) 0).card : ℝ) ≤ ((unitEdges A).card : ℝ) := by
      exact_mod_cast card_touchedEdges_le A ψ (-R) 0
    nlinarith
  refine ⟨?_, hpos⟩
  rw [lt_div_iff₀ hR]
  rcases Nat.eq_zero_or_pos (sidesIn P (deepCore A R)).card with h0 | h0
  · rw [h0, Nat.cast_zero, zero_mul]
    linarith
  · have h := hpos h0
    linarith
theorem IsNormalForm.rim_law {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (R : ℝ) (hR : 0 < R) :
    ((sidesIn P (deepCore A R)).card : ℝ) < 4 * ((core A).card : ℝ) / R ∧
      (0 < (sidesIn P (deepCore A R)).card →
        R * (6 + ((sidesIn P (deepCore A R)).card : ℝ)) ≤ 2 * ((unitEdges A).card : ℝ)) :=
  hA.isPinned.rim_law hsep htf hF hb hP R hR
end Erdos99Lean
end

section -- E99Hoop.SecOne.Sides
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc polySucc_mem polySucc_injOn)
namespace E99Hoop.SecOne
noncomputable def ccwSides (X : Finset R2d) : Finset (R2d × R2d) :=
  (X ×ˢ X).filter (fun p => IsSide X p.1 p.2)
theorem mem_ccwSides {X : Finset R2d} {p : R2d × R2d} : p ∈ ccwSides X ↔ IsSide X p.1 p.2 := by
  unfold ccwSides
  rw [Finset.mem_filter, Finset.mem_product]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.1, h.2.1⟩, h⟩⟩
theorem ccwSides_eq_image {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) :
    ccwSides X = X.image (fun a => (a, polySucc X a)) := by
  ext ⟨a, b⟩
  rw [mem_ccwSides, Finset.mem_image]
  constructor
  · intro h
    exact ⟨a, h.1, Prod.ext rfl ((isSide_polySucc hX h3 h.1).succ_unique hX h)⟩
  · rintro ⟨c, hc, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact isSide_polySucc hX h3 hc
theorem sum_ccwSides {M : Type*} [AddCommMonoid M] {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card)
    (f : R2d × R2d → M) : ∑ p ∈ ccwSides X, f p = ∑ a ∈ X, f (a, polySucc X a) := by
  rw [ccwSides_eq_image hX h3, Finset.sum_image]
  intro a _ b _ h
  exact (Prod.ext_iff.1 h).1
theorem card_ccwSides {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) :
    (ccwSides X).card = X.card := by
  rw [Finset.card_eq_sum_ones, sum_ccwSides hX h3, ← Finset.card_eq_sum_ones]
theorem image_polySucc {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) :
    X.image (polySucc X) = X := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact polySucc_mem hX h3 ha
  · rw [Finset.card_image_of_injOn]
    intro a ha b hb h
    exact polySucc_injOn hX h3 ha hb h
theorem sum_fst {M : Type*} [AddCommMonoid M] {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card)
    (f : R2d → M) : ∑ p ∈ ccwSides X, f p.1 = ∑ a ∈ X, f a := sum_ccwSides hX h3 _
theorem sum_snd {M : Type*} [AddCommMonoid M] {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card)
    (f : R2d → M) : ∑ p ∈ ccwSides X, f p.2 = ∑ a ∈ X, f a := by
  rw [sum_ccwSides hX h3]
  conv_rhs => rw [← image_polySucc hX h3]
  rw [Finset.sum_image]
  intro a ha b hb h
  exact polySucc_injOn hX h3 ha hb h
theorem sum_ccwSides_sub {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) :
    ∑ p ∈ ccwSides X, (p.2 - p.1) = 0 := by
  rw [Finset.sum_sub_distrib, sum_fst hX h3 (fun a => a), sum_snd hX h3 (fun a => a), sub_self]
theorem exists_pred {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {b : R2d} (hb : b ∈ X) :
    ∃ a, IsSide X a b := by
  rw [← image_polySucc hX h3] at hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  exact ⟨a, isSide_polySucc hX h3 ha⟩
end E99Hoop.SecOne
end
