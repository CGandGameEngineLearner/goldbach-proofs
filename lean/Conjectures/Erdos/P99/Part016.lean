import Mathlib
import Conjectures.Erdos.P99.Part007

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

section -- E99Hoop.Cert.EScalar
open Real
namespace E99Hoop.PairCert.Tab
set_option maxRecDepth 10000 in
def dcI (su : ℕ) (x : ℤ) : ℤ := 2 ^ su - 2 * mI su x x
set_option maxRecDepth 10000 in
def dsI (su : ℕ) (x y : ℤ) : ℤ := 2 * mI su x y
set_option maxRecDepth 10000 in
def seqI (su : ℕ) (c s : ℤ) : ℕ → ℤ × ℤ
  | 0 => (c, s)
  | k + 1 => (dcI su (seqI su c s k).2, dsI su (seqI su c s k).2 (seqI su c s k).1)
set_option maxRecDepth 10000 in
def baseC (su : ℕ) (cs : List ℕ) (cl W : ℤ) : ℤ := hornerI su (mI su W W) cs cl
set_option maxRecDepth 10000 in
def baseS (su : ℕ) (sn : List ℕ) (sl W : ℤ) : ℤ := mI su W (hornerI su (mI su W W) sn sl)
set_option maxRecDepth 10000 in
def lev (su : ℕ) (cs sn : List ℕ) (cl sl W : ℤ) (k : ℕ) : ℤ × ℤ := seqI su (baseC su cs cl W) (baseS su sn sl W) k
set_option maxRecDepth 10000 in
def powI (su : ℕ) (cs sn : List ℕ) (cl sl W : ℤ) : ℕ → ℤ × ℤ
  | 0 => (2 ^ su, 0)
  | 1 => lev su cs sn cl sl W 3
  | 2 => lev su cs sn cl sl W 4
  | 3 => (mI su (lev su cs sn cl sl W 4).1 (lev su cs sn cl sl W 3).1 - mI su (lev su cs sn cl sl W 4).2 (lev su cs sn cl sl W 3).2,
      mI su (lev su cs sn cl sl W 4).1 (lev su cs sn cl sl W 3).2 + mI su (lev su cs sn cl sl W 4).2 (lev su cs sn cl sl W 3).1)
  | _ => lev su cs sn cl sl W 5
structure CoefOK (su : ℕ) (cs sn : List ℕ) (cl sl : ℤ) (M : ℕ) : Prop where
  su_lo : 24 ≤ su
  cs_len : cs.length = M
  sn_len : sn.length = M
  cs : ∀ m < M, |((cs.getD m 0 : ℕ) : ℝ) - 2 ^ su / (2 * m).factorial| ≤ 1
  sn : ∀ m < M, |((sn.getD m 0 : ℕ) : ℝ) - 2 ^ su / (2 * m + 1).factorial| ≤ 1
  cl : |(cl : ℝ) - 2 ^ su / (2 * M).factorial| ≤ 1
  sl : |(sl : ℝ) - 2 ^ su / (2 * M + 1).factorial| ≤ 1
  M_lo : 4 ≤ M
  taylor : ((91 : ℝ) / 100) ^ (2 * M + 2) / (2 * M + 2).factorial ≤ 1 / 2 ^ su
set_option maxRecDepth 10000 in
noncomputable def aC (m : ℕ) : ℝ := 1 / ((2 * m).factorial : ℝ)
set_option maxRecDepth 10000 in
noncomputable def aS (m : ℕ) : ℝ := 1 / ((2 * m + 1).factorial : ℝ)
set_option maxRecDepth 10000 in
theorem fac_anti {m n : ℕ} (h : m ≤ n) : 1 / (n.factorial : ℝ) ≤ 1 / (m.factorial : ℝ) :=
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.factorial_le h)
set_option maxRecDepth 10000 in
theorem aC_anti (m : ℕ) : aC (m + 1) ≤ aC m := fac_anti (by omega)
set_option maxRecDepth 10000 in
theorem aS_anti (m : ℕ) : aS (m + 1) ≤ aS m := fac_anti (by omega)
set_option maxRecDepth 10000 in
theorem aC_nonneg (m : ℕ) : 0 ≤ aC m := by unfold aC; positivity
set_option maxRecDepth 10000 in
theorem aS_nonneg (m : ℕ) : 0 ≤ aS m := by unfold aS; positivity
set_option maxRecDepth 10000 in
theorem aC_le (m : ℕ) : aC m ≤ 1 := by have := fac_anti (Nat.zero_le (2 * m)); simpa [aC] using this
set_option maxRecDepth 10000 in
theorem aS_le (m : ℕ) : aS m ≤ 1 := by have := fac_anti (Nat.zero_le (2 * m + 1)); simpa [aS] using this
section
variable {su : ℕ} {cs sn : List ℕ} {cl sl : ℤ} {M : ℕ}
set_option maxRecDepth 10000 in
theorem CoefOK.cs' (h : CoefOK su cs sn cl sl M) : ∀ m < cs.length, |((cs.getD m 0 : ℕ) : ℝ) - 2 ^ su * aC m| ≤ 1 := by
  intro m hm; have := h.cs m (h.cs_len ▸ hm); unfold aC; rwa [mul_one_div]
set_option maxRecDepth 10000 in
theorem CoefOK.sn' (h : CoefOK su cs sn cl sl M) : ∀ m < sn.length, |((sn.getD m 0 : ℕ) : ℝ) - 2 ^ su * aS m| ≤ 1 := by
  intro m hm; have := h.sn m (h.sn_len ▸ hm); unfold aS; rwa [mul_one_div]
set_option maxRecDepth 10000 in
theorem CoefOK.cl' (h : CoefOK su cs sn cl sl M) : |(cl : ℝ) - 2 ^ su * aC cs.length| ≤ 1 := by
  have := h.cl; rw [h.cs_len]; unfold aC; rwa [mul_one_div]
set_option maxRecDepth 10000 in
theorem CoefOK.sl' (h : CoefOK su cs sn cl sl M) : |(sl : ℝ) - 2 ^ su * aS sn.length| ≤ 1 := by
  have := h.sl; rw [h.sn_len]; unfold aS; rwa [mul_one_div]
end
set_option maxRecDepth 10000 in
theorem S_big {su : ℕ} (hs : 24 ≤ su) : (2 : ℝ) ^ 24 ≤ 2 ^ su := pow_le_pow_right₀ (by norm_num) hs
set_option maxRecDepth 10000 in
theorem sq_err {su : ℕ} (hs : 24 ≤ su) (W : ℤ) : |(mI su W W : ℝ) - 2 ^ su * ((W : ℝ) / 2 ^ su) ^ 2| ≤ 1 / 2 := by
  have := mI_err (su := su) (by omega) W W
  rwa [show (2 : ℝ) ^ su * ((W : ℝ) / 2 ^ su) ^ 2 = (W : ℝ) * W / 2 ^ su by field_simp]
set_option maxRecDepth 10000 in
theorem sq_le83 {y : ℝ} (hy : |y| ≤ 907 / 1000) : 0 ≤ y ^ 2 ∧ y ^ 2 ≤ 83 / 100 := by
  refine ⟨sq_nonneg _, ?_⟩
  have := pow_le_pow_left₀ (abs_nonneg y) hy 2
  rw [sq_abs] at this; linarith
set_option maxRecDepth 10000 in
theorem horner_bd {a : ℕ → ℝ} (ha : ∀ m : ℕ, a (m + 1) ≤ a m) (h0 : ∀ m : ℕ, 0 ≤ a m) (h1 : ∀ m : ℕ, a m ≤ 1) {su : ℕ} (hs : 24 ≤ su) {W last : ℤ}
    (hW : |(W : ℝ) / 2 ^ su| ≤ 907 / 1000) (l : List ℕ) (m : ℕ) (hc : ∀ j < l.length, |((l.getD j 0 : ℕ) : ℝ) - 2 ^ su * a (m + j)| ≤ 1)
    (hl : |(last : ℝ) - 2 ^ su * a (m + l.length)| ≤ 1) : |(hornerI su (mI su W W) l last : ℝ)| ≤ 2 ^ su + 13 := by
  obtain ⟨t0, t1⟩ := sq_le83 hW
  have e : (201 / 100 / (1 - ((W : ℝ) / 2 ^ su) ^ 2)) * (1 - ((W : ℝ) / 2 ^ su) ^ 2) = 151 / 100 + 1 / 2 := by
    rw [div_mul_cancel₀ _ (by linarith)]; norm_num
  have h := horner_err ha h0 hs t0 t1 le_rfl e (sq_err hs W) l m (h1 _) zero_le_one hc hl
  have E1 : 201 / 100 / (1 - ((W : ℝ) / 2 ^ su) ^ 2) ≤ 13 := by rw [div_le_iff₀ (by linarith)]; linarith
  obtain ⟨b1, b2⟩ := HR_bd ha h0 t0 (by linarith : ((W : ℝ) / 2 ^ su) ^ 2 ≤ 1) l.length m
  have b3 := b2.trans (h1 m)
  have S0 : (0 : ℝ) < 2 ^ su := by positivity
  have b4 : 2 ^ su * HR a (((W : ℝ) / 2 ^ su) ^ 2) l.length m ≤ 2 ^ su := by nlinarith
  have b5 := mul_nonneg S0.le b1
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]
set_option maxRecDepth 10000 in
theorem horner_top {a : ℕ → ℝ} (ha : ∀ m : ℕ, a (m + 1) ≤ a m) (h0 : ∀ m : ℕ, 0 ≤ a m) (h2 : a 2 ≤ 1 / 20) {su : ℕ} (hs : 24 ≤ su) {W last : ℤ}
    (hW : |(W : ℝ) / 2 ^ su| ≤ 907 / 1000) (l : List ℕ) (hn : 0 < l.length) (hc : ∀ j < l.length, |((l.getD j 0 : ℕ) : ℝ) - 2 ^ su * a j| ≤ 1)
    (hl : |(last : ℝ) - 2 ^ su * a l.length| ≤ 1) :
    |(hornerI su (mI su W W) l last : ℝ) - 2 ^ su * HR a (((W : ℝ) / 2 ^ su) ^ 2) l.length 0| ≤
      3 / 2 + 1535 / 1000 * ((W : ℝ) / 2 ^ su) ^ 2 / (1 - ((W : ℝ) / 2 ^ su) ^ 2) + (a 1 + 1 / 1000000) / 2 := by
  obtain ⟨C, l, rfl⟩ := List.exists_cons_of_length_pos hn
  obtain ⟨t0, t1⟩ := sq_le83 hW
  have hT := sq_err hs W
  set τ : ℝ := ((W : ℝ) / 2 ^ su) ^ 2
  set T : ℤ := mI su W W
  have q0 : 0 < 1 - τ := by linarith
  have e : (1535 / 1000 / (1 - τ)) * (1 - τ) = 151 / 100 + 1 / 20 / 2 := by rw [div_mul_cancel₀ _ q0.ne']; norm_num
  have i1 := horner_err ha h0 hs t0 t1 (by norm_num) e hT l 1 h2 (by norm_num)
    (by intro j hj; have := hc (j + 1) (by simpa using hj); rwa [List.getD_cons_succ, add_comm j 1] at this)
    (by rwa [List.length_cons, add_comm] at hl)
  have E1 : 1535 / 1000 / (1 - τ) ≤ 13 := by rw [div_le_iff₀ q0]; linarith
  have c0 := hc 0 (by simp)
  rw [List.getD_cons_zero] at c0
  obtain ⟨b1, b2⟩ := HR_bd ha h0 t0 (by linarith : τ ≤ 1) l.length 1
  have e' : hornerI su T (C :: l) last = (C : ℤ) - mI su T (hornerI su T l last) := rfl
  rw [e', List.length_cons, HR, zero_add]
  set h : ℤ := hornerI su T l last
  set H : ℝ := HR a τ l.length 1
  have r := mI_err (su := su) (by omega) T h
  have hS := S_big hs
  have hS0 : (0 : ℝ) < 2 ^ su := by positivity
  push_cast
  have hh : |(h : ℝ) / 2 ^ su| ≤ a 1 + 1 / 1000000 := by
    rw [abs_div, abs_of_pos hS0, div_le_iff₀ hS0]
    have : |(h : ℝ)| ≤ |(h : ℝ) - 2 ^ su * H| + |2 ^ su * H| := by simpa using abs_add_le ((h : ℝ) - 2 ^ su * H) (2 ^ su * H)
    rw [abs_of_nonneg (mul_nonneg hS0.le b1)] at this
    have k1 : 2 ^ su * H ≤ 2 ^ su * a 1 := mul_le_mul_of_nonneg_left b2 hS0.le
    have k2 : (13 : ℝ) ≤ 2 ^ su * (1 / 1000000) := by
      have : (13 : ℝ) ≤ 2 ^ 24 * (1 / 1000000) := by norm_num
      nlinarith
    linarith
  have k3 : (T : ℝ) * h / 2 ^ su - 2 ^ su * (τ * H) = τ * (h - 2 ^ su * H) + (T - 2 ^ su * τ) * (h / 2 ^ su) := by field_simp; ring
  have k4 : |τ * ((h : ℝ) - 2 ^ su * H)| ≤ 1535 / 1000 * τ / (1 - τ) := by
    rw [abs_mul, abs_of_nonneg t0]
    exact (mul_le_mul_of_nonneg_left i1 t0).trans (le_of_eq (by ring))
  have k5 : |((T : ℝ) - 2 ^ su * τ) * (h / 2 ^ su)| ≤ 1 / 2 * (a 1 + 1 / 1000000) := by
    rw [abs_mul]; exact mul_le_mul hT hh (abs_nonneg _) (by norm_num)
  have k6 : (C : ℝ) - (mI su T h : ℝ) - 2 ^ su * (a 0 - τ * H) =
      ((C : ℝ) - 2 ^ su * a 0) - ((mI su T h : ℝ) - T * h / 2 ^ su) - (τ * (h - 2 ^ su * H) + (T - 2 ^ su * τ) * (h / 2 ^ su)) := by
    rw [← k3]; ring
  rw [k6]
  rw [abs_le] at c0 r k4 k5 ⊢
  constructor <;> linarith [c0.1, c0.2, r.1, r.2, k4.1, k4.2, k5.1, k5.2]
section
variable {su : ℕ} {cs sn : List ℕ} {cl sl : ℤ} {M : ℕ}
set_option maxRecDepth 10000 in
theorem taylor_rest {n : ℕ} {y : ℝ} (hy : |y| ≤ 907 / 1000) : |y| ^ n / (n.factorial : ℝ) ≤ (91 / 100) ^ n / (n.factorial : ℝ) :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg y) (by linarith) n) (by positivity)
set_option maxRecDepth 10000 in
theorem baseC_err (h : CoefOK su cs sn cl sl M) {W : ℤ} (hW : |(W : ℝ) / 2 ^ su| ≤ 907 / 1000) :
    |(baseC su cs cl W : ℝ) - 2 ^ su * Real.cos ((W : ℝ) / 2 ^ su)| ≤ 276 / 100 + 1535 / 1000 * ((W : ℝ) / 2 ^ su) ^ 2 / (1 - ((W : ℝ) / 2 ^ su) ^ 2) := by
  have hM := h.M_lo
  have a1 : aC 1 = 1 / 2 := by norm_num [aC, Nat.factorial]
  have a2 : aC 2 = 1 / 24 := by norm_num [aC, Nat.factorial]
  have t := horner_top aC_anti aC_nonneg (by rw [a2]; norm_num) h.su_lo hW cs (by rw [h.cs_len]; omega) h.cs' h.cl'
  have S0 : (0 : ℝ) < 2 ^ su := by positivity
  set y : ℝ := (W : ℝ) / 2 ^ su
  have e : HR aC (y ^ 2) cs.length 0 = cosT (M + 1) y := by rw [h.cs_len]; exact HR_cos M y
  have r : 2 ^ su * |Real.cos y - cosT (M + 1) y| ≤ 1 := by
    have r1 := (cos_taylor (M + 1) y).trans (taylor_rest hW)
    have r2 := h.taylor
    rw [show 2 * (M + 1) = 2 * M + 2 by ring] at r1
    have := mul_le_mul_of_nonneg_left (r1.trans r2) S0.le
    rwa [mul_one_div_cancel S0.ne'] at this
  rw [e, a1] at t
  have r' : |2 ^ su * (Real.cos y - cosT (M + 1) y)| ≤ 1 := by rwa [abs_mul, abs_of_pos S0]
  unfold baseC
  rw [abs_le] at t r' ⊢
  constructor <;> linarith [t.1, t.2, r'.1, r'.2]
set_option maxRecDepth 10000 in
theorem baseS_err (h : CoefOK su cs sn cl sl M) {W : ℤ} (hW : |(W : ℝ) / 2 ^ su| ≤ 907 / 1000) :
    |(baseS su sn sl W : ℝ) - 2 ^ su * Real.sin ((W : ℝ) / 2 ^ su)| ≤
      |(W : ℝ) / 2 ^ su| * (159 / 100 + 1535 / 1000 * ((W : ℝ) / 2 ^ su) ^ 2 / (1 - ((W : ℝ) / 2 ^ su) ^ 2)) + 6 / 10 := by
  have hM := h.M_lo
  have hs := h.su_lo
  have a1 : aS 1 = 1 / 6 := by norm_num [aS, Nat.factorial]
  have a2 : aS 2 = 1 / 120 := by norm_num [aS, Nat.factorial]
  have t := horner_top aS_anti aS_nonneg (by rw [a2]; norm_num) h.su_lo hW sn (by rw [h.sn_len]; omega) h.sn' h.sl'
  have S0 : (0 : ℝ) < 2 ^ su := by positivity
  have m := mI_err (su := su) (by omega) W (hornerI su (mI su W W) sn sl)
  unfold baseS
  set g : ℤ := hornerI su (mI su W W) sn sl
  rw [show (W : ℝ) * g / 2 ^ su = (W : ℝ) / 2 ^ su * g by ring] at m
  set y : ℝ := (W : ℝ) / 2 ^ su
  have e : y * HR aS (y ^ 2) sn.length 0 = sinT (M + 1) y := by rw [h.sn_len]; exact HR_sin M y
  have r : 2 ^ su * |Real.sin y - sinT (M + 1) y| ≤ 91 / 1100 := by
    have r1 := (sin_taylor (M + 1) y).trans (taylor_rest hW)
    have r2 := h.taylor
    rw [show 2 * (M + 1) + 1 = (2 * M + 2) + 1 by ring] at r1
    have r3 : ((91 : ℝ) / 100) ^ (2 * M + 2 + 1) / ((2 * M + 2 + 1).factorial : ℝ) = (91 / 100) ^ (2 * M + 2) / ((2 * M + 2).factorial : ℝ) * (91 / 100 / (2 * M + 3)) := by
      rw [Nat.factorial_succ, pow_succ]; push_cast
      have : ((2 * M + 2).factorial : ℝ) ≠ 0 := by positivity
      have : (2 * (M : ℝ) + 3) ≠ 0 := by positivity
      field_simp; ring
    have r4 : (91 : ℝ) / 100 / (2 * M + 3) ≤ 91 / 1100 := by
      have : (4 : ℝ) ≤ M := by exact_mod_cast hM
      rw [div_le_iff₀ (by positivity)]; linarith
    rw [r3] at r1
    have r5 := r1.trans (mul_le_mul r2 r4 (by positivity) (by positivity))
    have := mul_le_mul_of_nonneg_left r5 S0.le
    rwa [← mul_assoc, mul_one_div_cancel S0.ne', one_mul] at this
  have r' : |2 ^ su * (Real.sin y - sinT (M + 1) y)| ≤ 91 / 1100 := by rwa [abs_mul, abs_of_pos S0]
  have t2 : |y * ((g : ℝ) - 2 ^ su * HR aS (y ^ 2) sn.length 0)| ≤ |y| * (159 / 100 + 1535 / 1000 * y ^ 2 / (1 - y ^ 2)) := by
    rw [abs_mul]; refine mul_le_mul_of_nonneg_left (t.trans ?_) (abs_nonneg y)
    rw [a1]; linarith
  have e2 : y * ((g : ℝ) - 2 ^ su * HR aS (y ^ 2) sn.length 0) = y * g - 2 ^ su * sinT (M + 1) y := by rw [← e]; ring
  rw [e2] at t2
  rw [abs_le] at t2 r' m ⊢
  constructor <;> linarith [t2.1, t2.2, r'.1, r'.2, m.1, m.2]
set_option maxRecDepth 10000 in
noncomputable def erA (su : ℕ) (cs sn : List ℕ) (cl sl W : ℤ) (k : ℕ) : ℝ := ((lev su cs sn cl sl W k).1 : ℝ) - 2 ^ su * Real.cos (2 ^ k * ((W : ℝ) / 2 ^ su))
set_option maxRecDepth 10000 in
noncomputable def erB (su : ℕ) (cs sn : List ℕ) (cl sl W : ℤ) (k : ℕ) : ℝ := ((lev su cs sn cl sl W k).2 : ℝ) - 2 ^ su * Real.sin (2 ^ k * ((W : ℝ) / 2 ^ su))
set_option maxRecDepth 10000 in
theorem erA_succ (hs : 24 ≤ su) (W : ℤ) (k : ℕ) : |erA su cs sn cl sl W (k + 1) -
    (-4 * Real.sin (2 ^ k * ((W : ℝ) / 2 ^ su)) * erB su cs sn cl sl W k - 2 * erB su cs sn cl sl W k ^ 2 / 2 ^ su)| ≤ 1 := by
  have m := mI_err (su := su) (by omega) (lev su cs sn cl sl W k).2 (lev su cs sn cl sl W k).2
  have S0 : (2 : ℝ) ^ su ≠ 0 := by positivity
  have e1 : (lev su cs sn cl sl W (k + 1)).1 = 2 ^ su - 2 * mI su (lev su cs sn cl sl W k).2 (lev su cs sn cl sl W k).2 := rfl
  unfold erA erB
  rw [e1, show (2 : ℝ) ^ (k + 1) * ((W : ℝ) / 2 ^ su) = 2 * (2 ^ k * ((W : ℝ) / 2 ^ su)) by ring, Real.cos_two_mul, Real.cos_sq']
  push_cast
  set s : ℝ := ((lev su cs sn cl sl W k).2 : ℝ)
  set q : ℝ := (mI su (lev su cs sn cl sl W k).2 (lev su cs sn cl sl W k).2 : ℝ)
  set x : ℝ := Real.sin (2 ^ k * ((W : ℝ) / 2 ^ su))
  have : (2 : ℝ) ^ su - 2 * q - 2 ^ su * (2 * (1 - x ^ 2) - 1) - (-4 * x * (s - 2 ^ su * x) - 2 * (s - 2 ^ su * x) ^ 2 / 2 ^ su) = -2 * (q - s * s / 2 ^ su) := by
    field_simp; ring
  rw [this, abs_mul]; norm_num; linarith
set_option maxRecDepth 10000 in
theorem erB_succ (hs : 24 ≤ su) (W : ℤ) (k : ℕ) : |erB su cs sn cl sl W (k + 1) -
    (2 * (Real.cos (2 ^ k * ((W : ℝ) / 2 ^ su)) * erB su cs sn cl sl W k + Real.sin (2 ^ k * ((W : ℝ) / 2 ^ su)) * erA su cs sn cl sl W k) +
      2 * (erA su cs sn cl sl W k * erB su cs sn cl sl W k) / 2 ^ su)| ≤ 1 := by
  have m := mI_err (su := su) (by omega) (lev su cs sn cl sl W k).2 (lev su cs sn cl sl W k).1
  have S0 : (2 : ℝ) ^ su ≠ 0 := by positivity
  have e1 : (lev su cs sn cl sl W (k + 1)).2 = 2 * mI su (lev su cs sn cl sl W k).2 (lev su cs sn cl sl W k).1 := rfl
  unfold erA erB
  rw [e1, show (2 : ℝ) ^ (k + 1) * ((W : ℝ) / 2 ^ su) = 2 * (2 ^ k * ((W : ℝ) / 2 ^ su)) by ring, Real.sin_two_mul]
  push_cast
  set s : ℝ := ((lev su cs sn cl sl W k).2 : ℝ)
  set c : ℝ := ((lev su cs sn cl sl W k).1 : ℝ)
  set q : ℝ := (mI su (lev su cs sn cl sl W k).2 (lev su cs sn cl sl W k).1 : ℝ)
  set x : ℝ := Real.sin (2 ^ k * ((W : ℝ) / 2 ^ su))
  set z : ℝ := Real.cos (2 ^ k * ((W : ℝ) / 2 ^ su))
  have : 2 * q - 2 ^ su * (2 * x * z) - (2 * (z * (s - 2 ^ su * x) + x * (c - 2 ^ su * z)) + 2 * ((c - 2 ^ su * z) * (s - 2 ^ su * x)) / 2 ^ su) =
      2 * (q - s * c / 2 ^ su) := by
    field_simp; ring
  rw [this, abs_mul]; norm_num; linarith
set_option maxRecDepth 10000 in
theorem lev_err (h : CoefOK su cs sn cl sl M) {W : ℤ} (hW : |(W : ℝ) / 2 ^ su| ≤ 907 / 1000) :
    (erA su cs sn cl sl W 3 ^ 2 + erB su cs sn cl sl W 3 ^ 2 ≤ 270 ^ 2 ∧ erA su cs sn cl sl W 4 ^ 2 + erB su cs sn cl sl W 4 ^ 2 ≤ 800 ^ 2 ∧
        erA su cs sn cl sl W 5 ^ 2 + erB su cs sn cl sl W 5 ^ 2 ≤ 1740 ^ 2) ∧
      (|(W : ℝ) / 2 ^ su| ≤ 786 / 1000 → erA su cs sn cl sl W 3 ^ 2 + erB su cs sn cl sl W 3 ^ 2 ≤ 70 ^ 2 ∧
        erA su cs sn cl sl W 4 ^ 2 + erB su cs sn cl sl W 4 ^ 2 ≤ 235 ^ 2 ∧ erA su cs sn cl sl W 5 ^ 2 + erB su cs sn cl sl W 5 ^ 2 ≤ 620 ^ 2) ∧
      ∀ k ≤ 4, |erA su cs sn cl sl W k| ≤ 900 ∧ |erB su cs sn cl sl W k| ≤ 900 := by
  have hS := S_big h.su_lo
  have hA := baseC_err h hW
  have hB := baseS_err h hW
  have sA := fun k : ℕ => erA_succ (cs := cs) (sn := sn) (cl := cl) (sl := sl) h.su_lo W k
  have sB := fun k : ℕ => erB_succ (cs := cs) (sn := sn) (cl := cl) (sl := sl) h.su_lo W k
  have eA : erA su cs sn cl sl W 0 = (baseC su cs cl W : ℝ) - 2 ^ su * Real.cos ((W : ℝ) / 2 ^ su) := by simp [erA, lev, seqI]
  have eB : erB su cs sn cl sl W 0 = (baseS su sn sl W : ℝ) - 2 ^ su * Real.sin ((W : ℝ) / 2 ^ su) := by simp [erB, lev, seqI]
  rw [← eA] at hA
  rw [← eB] at hB
  generalize erA su cs sn cl sl W = A at *
  generalize erB su cs sn cl sl W = B at *
  generalize (W : ℝ) / 2 ^ su = y at *
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy] at hW hB ⊢
    exact chain hS hy hW hA hB (fun k _ => sA k) (fun k _ => sB k)
  · rw [abs_of_nonpos hy] at hW hB ⊢
    have := chain (y := -y) (A := A) (B := fun k : ℕ => -B k) hS (by linarith) hW (by rwa [neg_sq]) (by rwa [neg_sq, abs_neg])
      (fun k _ => by
        have := sA k
        rw [show (2 : ℝ) ^ k * -y = -(2 ^ k * y) by ring, Real.sin_neg, neg_sq]
        rwa [show -4 * -Real.sin (2 ^ k * y) * -B k = -4 * Real.sin (2 ^ k * y) * B k by ring])
      (fun k _ => by
        have := sB k
        rw [show (2 : ℝ) ^ k * -y = -(2 ^ k * y) by ring, Real.sin_neg, Real.cos_neg, ← abs_neg]
        refine le_of_eq_of_le ?_ this
        congr 1; ring)
    simpa only [neg_sq, abs_neg] using this
set_option maxRecDepth 10000 in
theorem lev_bd (h : CoefOK su cs sn cl sl M) {W : ℤ} (hW : |(W : ℝ) / 2 ^ su| ≤ 907 / 1000) {k : ℕ} (hk : k ≤ 4) :
    |((lev su cs sn cl sl W k).1 : ℝ)| ≤ 2 ^ su + 900 ∧ |((lev su cs sn cl sl W k).2 : ℝ)| ≤ 2 ^ su + 900 := by
  obtain ⟨h1, h2⟩ := (lev_err h hW).2.2 k hk
  have S0 : (0 : ℝ) < 2 ^ su := by positivity
  unfold erA at h1; unfold erB at h2
  obtain ⟨c1, c2⟩ := abs_le.1 (Real.abs_cos_le_one (2 ^ k * ((W : ℝ) / 2 ^ su)))
  obtain ⟨s1, s2⟩ := abs_le.1 (Real.abs_sin_le_one (2 ^ k * ((W : ℝ) / 2 ^ su)))
  rw [abs_le] at h1 h2 ⊢
  rw [abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
set_option maxRecDepth 10000 in
noncomputable def cx (z : ℤ × ℤ) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
set_option maxRecDepth 10000 in
theorem norm_le_of_sq {a b N : ℝ} (hN : 0 ≤ N) (h : a ^ 2 + b ^ 2 ≤ N ^ 2) : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ≤ N := by
  rw [Complex.norm_add_mul_I]
  exact Real.sqrt_le_iff.2 ⟨hN, h⟩
set_option maxRecDepth 10000 in
theorem cx_lev (W : ℤ) (k : ℕ) : cx (lev su cs sn cl sl W k) - 2 ^ su * Complex.exp ((2 ^ k * ((W : ℝ) / 2 ^ su) : ℝ) * Complex.I) =
    (erA su cs sn cl sl W k : ℂ) + (erB su cs sn cl sl W k : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  unfold cx erA erB; push_cast; ring
set_option maxRecDepth 10000 in
theorem prod_err {S P Q : ℝ} (S0 : 0 < S) (P0 : 0 ≤ P) {z u a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hz : ‖z - S * a‖ ≤ P) (hu : ‖u - S * b‖ ≤ Q) :
    ‖z * u / S - S * (a * b)‖ ≤ P + Q + P * Q / S := by
  have S1 : (S : ℂ) ≠ 0 := by exact_mod_cast S0.ne'
  have e : z * u / S - S * (a * b) = (z - S * a) * b + a * (u - S * b) + (z - S * a) * (u - S * b) / S := by field_simp; ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_mul, hb, mul_one]; exact hz
  · rw [norm_mul, ha, one_mul]; exact hu
  · rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg S0.le]
    exact div_le_div_of_nonneg_right (mul_le_mul hz hu (norm_nonneg _) P0) S0.le
set_option maxRecDepth 10000 in
noncomputable def pwB (y : ℝ) : ℝ := if |y| ≤ 786 / 1000 then 620 else 1740
set_option maxRecDepth 10000 in
theorem pow_err (h : CoefOK su cs sn cl sl M) {W : ℤ} (hW : |(W : ℝ) / 2 ^ su| ≤ 907 / 1000) (k : ℕ) (hk : k < 5) :
    ‖cx (powI su cs sn cl sl W k) - 2 ^ su * Complex.exp ((8 * k * ((W : ℝ) / 2 ^ su) : ℝ) * Complex.I)‖ ≤ pwB ((W : ℝ) / 2 ^ su) := by
  obtain ⟨P, Q, R, P0, Q0, hPQ, hQ1, hP1, hR, h3, h4, h5⟩ : ∃ P Q R : ℝ, 0 ≤ P ∧ 0 ≤ Q ∧ P + Q + 3 ≤ R ∧ Q ≤ 800 ∧ P ≤ 270 ∧ R = pwB ((W : ℝ) / 2 ^ su) ∧
      erA su cs sn cl sl W 3 ^ 2 + erB su cs sn cl sl W 3 ^ 2 ≤ P ^ 2 ∧ erA su cs sn cl sl W 4 ^ 2 + erB su cs sn cl sl W 4 ^ 2 ≤ Q ^ 2 ∧
        erA su cs sn cl sl W 5 ^ 2 + erB su cs sn cl sl W 5 ^ 2 ≤ R ^ 2 := by
    obtain ⟨g1, g2, -⟩ := lev_err h hW
    by_cases c : |(W : ℝ) / 2 ^ su| ≤ 786 / 1000
    · obtain ⟨g3, g4, g5⟩ := g2 c
      exact ⟨70, 235, 620, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [pwB, if_pos c], g3, g4, g5⟩
    · obtain ⟨g3, g4, g5⟩ := g1
      exact ⟨270, 800, 1740, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [pwB, if_neg c], g3, g4, g5⟩
  rw [← hR]
  have hs := h.su_lo
  have hS := S_big hs
  have S0 : (0 : ℝ) < 2 ^ su := by positivity
  have f3 := norm_le_of_sq P0 h3
  have f4 := norm_le_of_sq Q0 h4
  have f5 := norm_le_of_sq (by linarith) h5
  rw [← cx_lev] at f3 f4 f5
  interval_cases k
  · have e0 : powI su cs sn cl sl W 0 = (2 ^ su, 0) := rfl
    have e1 : cx (powI su cs sn cl sl W 0) - 2 ^ su * Complex.exp ((8 * ((0 : ℕ) : ℝ) * ((W : ℝ) / 2 ^ su) : ℝ) * Complex.I) = 0 := by
      rw [e0, Nat.cast_zero, mul_zero, zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
      simp only [cx]; push_cast; ring
    rw [e1, norm_zero]; linarith
  · rw [show (8 * ((1 : ℕ) : ℝ) * ((W : ℝ) / 2 ^ su)) = 2 ^ 3 * ((W : ℝ) / 2 ^ su) by push_cast; ring]
    exact f3.trans (by linarith)
  · rw [show (8 * ((2 : ℕ) : ℝ) * ((W : ℝ) / 2 ^ su)) = 2 ^ 4 * ((W : ℝ) / 2 ^ su) by push_cast; ring]
    exact f4.trans (by linarith)
  · have e3 : cx (powI su cs sn cl sl W 3) - 2 ^ su * Complex.exp ((8 * ((3 : ℕ) : ℝ) * ((W : ℝ) / 2 ^ su) : ℝ) * Complex.I) =
        (cx (powI su cs sn cl sl W 3) - cx (lev su cs sn cl sl W 4) * cx (lev su cs sn cl sl W 3) / ((2 ^ su : ℝ) : ℂ)) +
        (cx (lev su cs sn cl sl W 4) * cx (lev su cs sn cl sl W 3) / ((2 ^ su : ℝ) : ℂ) - ((2 ^ su : ℝ) : ℂ) *
          (Complex.exp ((2 ^ 4 * ((W : ℝ) / 2 ^ su) : ℝ) * Complex.I) * Complex.exp ((2 ^ 3 * ((W : ℝ) / 2 ^ su) : ℝ) * Complex.I))) := by
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
        show (2 ^ 4 * ((W : ℝ) / 2 ^ su) + 2 ^ 3 * ((W : ℝ) / 2 ^ su)) = 8 * ((3 : ℕ) : ℝ) * ((W : ℝ) / 2 ^ su) by push_cast; ring]
      push_cast; ring
    rw [e3]
    have p := prod_err S0 Q0 (z := cx (lev su cs sn cl sl W 4)) (u := cx (lev su cs sn cl sl W 3)) (Complex.norm_exp_ofReal_mul_I (2 ^ 4 * ((W : ℝ) / 2 ^ su)))
      (Complex.norm_exp_ofReal_mul_I (2 ^ 3 * ((W : ℝ) / 2 ^ su))) (by push_cast at f4 ⊢; exact f4) (by push_cast at f3 ⊢; exact f3)
    have p2 : Q * P / 2 ^ su ≤ 1 / 2 := by
      rw [div_le_iff₀ S0]
      have : Q * P ≤ 800 * 270 := mul_le_mul hQ1 hP1 P0 (by norm_num)
      linarith
    have p3 : ‖cx (powI su cs sn cl sl W 3) - cx (lev su cs sn cl sl W 4) * cx (lev su cs sn cl sl W 3) / ((2 ^ su : ℝ) : ℂ)‖ ≤ 2 := by
      set c4 : ℤ := (lev su cs sn cl sl W 4).1 with hc4
      set s4 : ℤ := (lev su cs sn cl sl W 4).2 with hs4
      set c3 : ℤ := (lev su cs sn cl sl W 3).1 with hc3
      set s3 : ℤ := (lev su cs sn cl sl W 3).2 with hs3
      have m1 := mI_err (su := su) (by omega) c4 c3
      have m2 := mI_err (su := su) (by omega) s4 s3
      have m3 := mI_err (su := su) (by omega) c4 s3
      have m4 := mI_err (su := su) (by omega) s4 c3
      have e : cx (powI su cs sn cl sl W 3) - cx (lev su cs sn cl sl W 4) * cx (lev su cs sn cl sl W 3) / ((2 ^ su : ℝ) : ℂ) =
          (((((mI su c4 c3 : ℤ) : ℝ) - (c4 : ℝ) * c3 / 2 ^ su) - (((mI su s4 s3 : ℤ) : ℝ) - (s4 : ℝ) * s3 / 2 ^ su) : ℝ) : ℂ) +
          (((((mI su c4 s3 : ℤ) : ℝ) - (c4 : ℝ) * s3 / 2 ^ su) + (((mI su s4 c3 : ℤ) : ℝ) - (s4 : ℝ) * c3 / 2 ^ su) : ℝ) : ℂ) * Complex.I := by
        have e0 : powI su cs sn cl sl W 3 = (mI su c4 c3 - mI su s4 s3, mI su c4 s3 + mI su s4 c3) := rfl
        rw [e0]
        simp only [cx, ← hc4, ← hs4, ← hc3, ← hs3]
        push_cast
        linear_combination (-(s4 : ℂ) * s3 / 2 ^ su) * Complex.I_sq
      rw [e]
      refine norm_le_of_sq (by norm_num) ?_
      rw [abs_le] at m1 m2 m3 m4
      have q1 : ∀ x y : ℝ, -(1 / 2) ≤ x → x ≤ 1 / 2 → -(1 / 2) ≤ y → y ≤ 1 / 2 → (x - y) ^ 2 ≤ 1 := fun x y a b c d => by nlinarith
      have q2 : ∀ x y : ℝ, -(1 / 2) ≤ x → x ≤ 1 / 2 → -(1 / 2) ≤ y → y ≤ 1 / 2 → (x + y) ^ 2 ≤ 1 := fun x y a b c d => by nlinarith
      have := q1 _ _ m1.1 m1.2 m2.1 m2.2
      have := q2 _ _ m3.1 m3.2 m4.1 m4.2
      linarith
    refine (norm_add_le _ _).trans ?_
    linarith
  · rw [show (8 * ((4 : ℕ) : ℝ) * ((W : ℝ) / 2 ^ su)) = 2 ^ 5 * ((W : ℝ) / 2 ^ su) by push_cast; ring]
    exact f5
set_option maxRecDepth 10000 in
def Sml (su : ℕ) (x : ℤ) : Prop := 5 * |x| ≤ 6 * 2 ^ su
set_option maxRecDepth 10000 in
theorem sml_of_real {su : ℕ} (hs : 24 ≤ su) {x : ℤ} (hx : |(x : ℝ)| ≤ 2 ^ su + 1740) : Sml su x := by
  have hS := S_big hs
  have : (5 : ℝ) * |(x : ℝ)| ≤ 6 * 2 ^ su := by linarith
  unfold Sml; exact_mod_cast this
set_option maxRecDepth 10000 in
theorem cx_bd {z : ℤ × ℤ} {S N x : ℝ} (S0 : 0 ≤ S) (h : ‖cx z - S * Complex.exp ((x : ℝ) * Complex.I)‖ ≤ N) : ‖cx z‖ ≤ S + N ∧ |(z.1 : ℝ)| ≤ S + N ∧ |(z.2 : ℝ)| ≤ S + N := by
  have h1 : ‖cx z‖ ≤ S + N := by
    have e : cx z = S * Complex.exp ((x : ℝ) * Complex.I) + (cx z - S * Complex.exp ((x : ℝ) * Complex.I)) := by ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ h)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg S0]
  refine ⟨h1, ?_, ?_⟩
  · have := (Complex.abs_re_le_norm (cx z)).trans h1; simpa [cx] using this
  · have := (Complex.abs_im_le_norm (cx z)).trans h1; simpa [cx] using this
set_option maxRecDepth 10000 in
theorem pwB_le (y : ℝ) : pwB y ≤ 1740 := by unfold pwB; split_ifs <;> norm_num
set_option maxRecDepth 10000 in
theorem pwB_nonneg (y : ℝ) : 0 ≤ pwB y := by unfold pwB; split_ifs <;> norm_num
set_option maxRecDepth 10000 in
theorem pow_norm (h : CoefOK su cs sn cl sl M) {W : ℤ} (hW : |(W : ℝ) / 2 ^ su| ≤ 907 / 1000) {k : ℕ} (hk : k < 5) :
    ‖cx (powI su cs sn cl sl W k)‖ ≤ 2 ^ su + 1740 ∧ |((powI su cs sn cl sl W k).1 : ℝ)| ≤ 2 ^ su + 1740 ∧ |((powI su cs sn cl sl W k).2 : ℝ)| ≤ 2 ^ su + 1740 := by
  have h1 := (pow_err h hW k hk).trans (pwB_le _)
  have S0 : (0 : ℝ) ≤ 2 ^ su := by positivity
  have eS : ((2 : ℂ) ^ su) = ((2 ^ su : ℝ) : ℂ) := by rw [Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [eS] at h1
  generalize powI su cs sn cl sl W k = z at h1 ⊢
  exact cx_bd S0 h1
set_option maxRecDepth 10000 in
theorem pow_sml (h : CoefOK su cs sn cl sl M) {W : ℤ} (hW : |(W : ℝ) / 2 ^ su| ≤ 907 / 1000) {k : ℕ} (hk : k < 5) :
    Sml su (powI su cs sn cl sl W k).1 ∧ Sml su (powI su cs sn cl sl W k).2 :=
  ⟨sml_of_real h.su_lo (pow_norm h hW hk).2.1, sml_of_real h.su_lo (pow_norm h hW hk).2.2⟩
set_option maxRecDepth 10000 in
theorem lev_sml (h : CoefOK su cs sn cl sl M) {W : ℤ} (hW : |(W : ℝ) / 2 ^ su| ≤ 907 / 1000) {k : ℕ} (hk : k ≤ 5) :
    Sml su (lev su cs sn cl sl W k).1 ∧ Sml su (lev su cs sn cl sl W k).2 := by
  rcases Nat.lt_or_ge k 5 with h4 | h5
  · have := lev_bd h hW (k := k) (by omega)
    exact ⟨sml_of_real h.su_lo (this.1.trans (by linarith)), sml_of_real h.su_lo (this.2.trans (by linarith))⟩
  · obtain rfl : k = 5 := by omega
    exact pow_sml h hW (k := 4) (by norm_num)
set_option maxRecDepth 10000 in
theorem w_sml (hs : 24 ≤ su) {W : ℤ} (hW : |(W : ℝ) / 2 ^ su| ≤ 907 / 1000) : Sml su W ∧ Sml su (mI su W W) := by
  have S0 : (0 : ℝ) < 2 ^ su := by positivity
  constructor
  · refine sml_of_real hs ?_
    rw [abs_div, abs_of_pos S0, div_le_iff₀ S0] at hW; linarith
  · refine sml_of_real hs ?_
    obtain ⟨t0, t1⟩ := sq_le83 hW
    have := sq_err hs W
    rw [abs_le] at this ⊢
    constructor <;> nlinarith [this.1, this.2]
set_option maxRecDepth 10000 in
theorem horner_sml {a : ℕ → ℝ} (ha : ∀ m : ℕ, a (m + 1) ≤ a m) (h0 : ∀ m : ℕ, 0 ≤ a m) (h1 : ∀ m : ℕ, a m ≤ 1) (hs : 24 ≤ su) {W last : ℤ}
    (hW : |(W : ℝ) / 2 ^ su| ≤ 907 / 1000) (l : List ℕ) (hc : ∀ j < l.length, |((l.getD j 0 : ℕ) : ℝ) - 2 ^ su * a j| ≤ 1)
    (hl : |(last : ℝ) - 2 ^ su * a l.length| ≤ 1) {k : ℕ} (hk : k ≤ l.length) : Sml su (hornerI su (mI su W W) (l.drop k) last) := by
  refine sml_of_real hs ((horner_bd ha h0 h1 hs hW (l.drop k) k ?_ ?_).trans (by linarith))
  · intro j hj
    rw [List.length_drop] at hj
    have := hc (k + j) (by omega)
    rwa [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
  · rwa [List.length_drop, show k + (l.length - k) = l.length by omega]
end
end E99Hoop.PairCert.Tab
end

section -- E99Hoop.Slim.S03.KernelW
namespace E99Hoop.Slim.S03
open E99Hoop.PairCert
def flatL {α : Type} (l : List (List α)) : List α := @List.rec (List α) (fun _ => List α) List.nil (fun a _ ih => appL a ih) l
def lenL {α : Type} (l : List α) : Nat := @List.rec α (fun _ => Nat) 0 (fun _ _ ih => Nat.add ih 1) l
def downL (m : Nat) : List Nat := @Nat.rec (fun _ => List Nat) List.nil (fun b ih => List.cons b ih) m
structure ConW where
  F : Nat
  n : Nat
  kw : Nat
  fn : Nat
  hk : Nat
  r2 : Nat
  d2 : Nat
  ones : Nat
  lowK : Nat
  cc : Nat
  bm : Nat
  kg : Nat
  mG : Nat
  cg : Nat
  g3 : Nat
  se1 : Nat
  nb : Nat
  kP : Nat
  sX : Nat
  rnd : Nat
  mX : Nat
  q46 : Nat
  fL : Nat
  fL8 : Nat
  repL : Nat
  lown : Nat
  low3 : Nat
  lowL : Nat
  cXL : Nat
  bX : Nat
  cXb : Nat
  tt : Nat
  kY : Nat
  kYL : Nat
  tb2 : Nat
  ok : Bool
def conW (P : Par) (kw : Nat) : ConW :=
  let n : Nat := Nat.mul P.c P.nc
  let fn : Nat := Nat.mul P.F n
  let hk : Nat := Nat.mul fn kw
  let d2 : Nat := repS P.F (Nat.mul (Nat.mul 2 kw) n)
  let d1 : Nat := repS P.F (Nat.mul kw n)
  let sX : Nat := Nat.sub (Nat.add P.sm (Nat.add P.se 1)) P.sx
  let fL : Nat := Nat.mul P.F (Nat.add n 3)
  let repL : Nat := repS P.F (Nat.add n 3)
  let kY : Nat := Nat.mul (Nat.pow 2 (Nat.add P.sx 4)) P.tt
  { F := P.F
    n := n
    kw := kw
    fn := fn
    hk := hk
    r2 := repS fn (Nat.mul 2 kw)
    d2 := d2
    ones := Nat.sub (Nat.pow 2 P.F) 1
    lowK := Nat.sub (Nat.shiftLeft 1 hk) 1
    cc := Nat.mul (Nat.pow 2 (Nat.add P.sm 1)) d2
    bm := Nat.pow 2 P.sm
    kg := Nat.add (Nat.mul (Nat.mul 3 (Nat.pow 2 P.sm)) (Nat.pow 2 P.sw)) (Nat.pow 2 (Nat.sub P.sw 1))
    mG := Nat.mul (Nat.sub (Nat.pow 2 (Nat.add P.sm 3)) 1) d2
    cg := Nat.mul (Nat.mul 6 (Nat.pow 2 P.sm)) d1
    g3 := Nat.mul 3 (Nat.pow 2 P.sm)
    se1 := Nat.add P.se 1
    nb := Nat.add P.se 2
    kP := Nat.mul (Nat.pow 2 (Nat.add (Nat.add P.sm P.se) 4)) d2
    sX := sX
    rnd := Nat.mul (Nat.pow 2 (Nat.sub sX 1)) d2
    mX := Nat.mul (Nat.sub (Nat.pow 2 (Nat.add P.sx 4)) 1) d2
    q46 := Nat.sub (Nat.pow 2 (Nat.mul 46 P.F)) 1
    fL := fL
    fL8 := Nat.mul 8 fL
    repL := repL
    lown := Nat.sub (Nat.shiftLeft 1 fn) 1
    low3 := Nat.sub (Nat.pow 2 (Nat.mul 3 P.F)) 1
    lowL := Nat.sub (Nat.shiftLeft 1 fL) 1
    cXL := Nat.mul (Nat.pow 2 (Nat.add P.sx 4)) repL
    bX := Nat.mul 6 (Nat.pow 2 P.sx)
    cXb := Nat.mul 10 (Nat.pow 2 P.sx)
    tt := P.tt
    kY := kY
    kYL := Nat.mul kY repL
    tb2 := Nat.mul (Nat.mul 2 P.tt) (Nat.mul 6 (Nat.pow 2 P.sx))
    ok := Nat.ble (Nat.mul (Nat.pow 2 (Nat.add P.sx 10)) P.tt) (Nat.pow 2 P.F) }
def conB (P : Par) : Con :=
  let n : Nat := Nat.mul P.c P.nc
  let L : Nat := Nat.add n 3
  let ra : Nat := repS P.F (Nat.mul 48 L)
  { P.con with
    s48 := P.F
    rA := ra
    topA := Nat.mul (Nat.pow 2 (Nat.sub P.F 1)) ra
    top := Nat.mul (Nat.pow 2 (Nat.sub P.F 1)) (Nat.mul (repS (Nat.mul P.F L) 48) (repS P.F n)) }
variable (W : ConW)
def wideT (cls : List (List Pr)) : Nat := (fun fl : List Pr => catL W.fn (appL (mapL Pr.re fl) (mapL Pr.im fl))) (flatL cls)
def lowm (m : Nat) : Nat := Nat.sub (Nat.shiftLeft W.r2 (Nat.mul W.F m)) W.r2
def rotW (x s : Nat) : Nat :=
  Nat.add (Nat.land (Nat.shiftRight x (Nat.mul W.F s)) (lowm W (Nat.sub W.n s))) (Nat.shiftLeft (Nat.land x (lowm W s)) (Nat.mul W.F (Nat.sub W.n s)))
structure Var where
  x : Nat
  rt : List Nat
  cp : List Nat
def varOf (x : Nat) : Var := (fun l : List Nat => Var.mk x l (mapL (fun y : Nat => Nat.sub W.cc y) l)) [x, rotW W x 1, rotW W x 2, rotW W x 3]
def rowOf (v : Var) (δ : Nat) : Nat := nthL (rotW W v.x δ) v.rt δ
def cmpOf (v : Var) (δ : Nat) : Nat := nthL (Nat.sub W.cc (rotW W v.x δ)) v.cp δ
structure Dir where
  d : Nat
  w : Nat
def dirOf (K : Con) (TV : List Var) (rot β : Nat) : Dir :=
  (fun p : List Node × List Node => (fun i0 i1 o0 o1 : Node => (fun t0 : Nat => (fun dl : Node → Nat =>
      Dir.mk (rotW W (Nat.add (Nat.add (Nat.mul i0.w (rowOf W (nthL (Var.mk 0 List.nil List.nil) TV i0.r) (dl i0)))
                (Nat.mul i1.w (rowOf W (nthL (Var.mk 0 List.nil List.nil) TV i1.r) (dl i1))))
              (Nat.add (Nat.mul o0.w (cmpOf W (nthL (Var.mk 0 List.nil List.nil) TV o0.r) (dl o0)))
                (Nat.mul o1.w (cmpOf W (nthL (Var.mk 0 List.nil List.nil) TV o1.r) (dl o1)))))
            (Nat.mod (Nat.sub (Nat.add t0 W.n) rot) W.n))
        (Nat.add (Nat.add i0.w i1.w) (Nat.add o0.w o1.w)))
      (fun nd : Node => Nat.mod (Nat.sub (Nat.add (Nat.div nd.s W.F) W.n) t0) W.n))
    (Nat.div o0.s W.F))
    (nthL (Node.mk 0 0 0) p.1 0) (nthL (Node.mk 0 0 0) p.1 1) (nthL (Node.mk 0 0 0) p.2 0) (nthL (Node.mk 0 0 0) p.2 1))
  (interp K β)
structure CornerA where
  pos : Nat
  Al : Nat
  Bl : Nat
  Ac : Nat
  Bc : Nat
  e : Nat
def cornerW (K : Con) (TV : List Var) (c : CornerA) : Nat :=
  (fun l r rot : Nat => (fun da db dc dd : Dir =>
      Nat.land (Nat.shiftRight (Nat.sub (Nat.add (Nat.add da.d db.d) (Nat.mul (Nat.add W.kg (Nat.mul W.bm (Nat.add dc.w dd.w))) W.d2))
          (Nat.add (Nat.add dc.d dd.d) (Nat.mul (Nat.mul W.bm (Nat.add da.w db.w)) W.d2))) K.sw) W.mG)
    (dirOf W K TV rot (Nat.add l c.Bl)) (dirOf W K TV rot (Nat.sub l c.Bl)) (dirOf W K TV rot (Nat.add r c.Bc)) (dirOf W K TV rot (Nat.sub r c.Bc)))
  (Nat.shiftLeft (Nat.add (Nat.add c.pos c.Al) 3145728) K.ff) (Nat.shiftLeft (Nat.sub (Nat.add c.pos 9437184) c.Ac) K.ff) (Nat.div c.pos K.st)
def cornersA (a : Nat) (s : Shape) : List CornerA :=
  (fun A1 A2 : Nat => (fun A3 : Nat =>
      [CornerA.mk 0 A3 s.B3 A2 s.B2 0, CornerA.mk (Nat.mod (Nat.mul 2 A3) 12582912) A1 s.B1 A3 s.B3 s.e2,
        CornerA.mk (Nat.mod (Nat.mul 2 (Nat.add A3 A1)) 12582912) A2 s.B2 A1 s.B1 s.e3]) (Nat.sub 6291456 (Nat.add A1 A2)))
    (Nat.add (Nat.add 1048576 a) s.b1) (Nat.add (Nat.add 1048576 a) s.b2)
structure EW where
  ms : List Pr
  ec : Nat
def denseE (K : Con) (e : List (List (List Pr))) : Pr :=
  (fun fl : List Pr => Pr.mk (catL K.fc (mapL (fun x : Pr => Nat.mod x.re W.q46) fl)) (catL K.fc (mapL (fun x : Pr => Nat.mod x.im W.q46) fl))) (flatL (flatL e))
def dbl (x : Nat) : Nat := Nat.add x (Nat.shiftLeft x W.hk)
def maskOf (x b : Nat) : Nat := Nat.mul W.ones (Nat.land (Nat.shiftRight x b) W.d2)
def ewOf (d : Pr) : EW :=
  (fun er ei : Nat => EW.mk (mapL (fun b : Nat => Pr.mk (maskOf W er b) (maskOf W ei b)) (downL W.nb)) (Nat.mul W.g3 (Nat.add er ei))) (dbl W d.re) (dbl W d.im)
def mulW (x x' : Nat) (ms : List Pr) : Nat :=
  @List.rec Pr (fun _ => Nat → Nat) (fun acc => acc) (fun m _ ih acc => ih (Nat.add (Nat.add (Nat.add acc acc) (Nat.land x m.re)) (Nat.land x' m.im))) ms 0
def prodW (g : Nat) (E : EW) : Nat :=
  (fun gi gr : Nat => (fun g' : Nat => Nat.sub (Nat.add (mulW g g' E.ms) W.kP) (Nat.add (Nat.shiftLeft (Nat.add g g') W.se1) E.ec))
    (Nat.add (Nat.sub W.cg gi) (Nat.shiftLeft gr W.hk)))
  (Nat.shiftRight g W.hk) (Nat.land g W.lowK)
def cornerP (K : Con) (TV : List Var) (Es : List EW) (c : CornerA) : Nat :=
  rotW W (prodW W (cornerW W K TV c) (nthL (EW.mk List.nil 0) Es c.e)) (Nat.div c.pos K.st)
def xW (K : Con) (TV : List Var) (Es : List EW) (cs : List CornerA) : Nat :=
  (fun c0 c1 c2 : CornerA =>
      Nat.land (Nat.shiftRight (Nat.add (Nat.add (Nat.add (cornerP W K TV Es c0) (cornerP W K TV Es c1)) (cornerP W K TV Es c2)) W.rnd) W.sX) W.mX)
    (nthL (CornerA.mk 0 0 0 0 0 0) cs 0) (nthL (CornerA.mk 0 0 0 0 0 0) cs 1) (nthL (CornerA.mk 0 0 0 0 0 0) cs 2)
structure GY where
  sc : List Pr
  kn : Nat
def digW (r y : Nat) : Nat := Nat.land (Nat.shiftRight r (Nat.mul W.F y)) W.ones
def gyOf (tr : Trig) (g : List Wave) (y : Nat) : GY :=
  (fun sc : List Pr => (fun c s : Nat =>
      GY.mk sc (Nat.add (Nat.mul (Nat.mul W.bX (Nat.add c s)) W.repL) (Nat.shiftLeft (Nat.mul (Nat.add (Nat.mul W.bX c) (Nat.mul W.cXb s)) W.repL) W.fL)))
    (sumL (mapL Pr.re sc)) (sumL (mapL Pr.im sc)))
  (mapL (fun w : Wave => Pr.mk (digW W (nthL 0 tr.c w.q) y) (digW W (rowS tr w) y)) g)
structure GO where
  offs : List Nat
  ca : Nat
  ys : List (List GY)
def goOf (tr : Trig) (g : List Wave) (st : Nat) : GO :=
  GO.mk (@List.rec Wave (fun _ => Nat → List Nat) (fun _ => List.nil) (fun _ _ ih k => List.cons (Nat.mul W.fn k) (ih (Nat.add k 1))) g st)
    (Nat.add (Nat.mul (Nat.add W.kY (Nat.mul W.tb2 (lenL g))) W.repL) (Nat.shiftLeft W.kYL W.fL))
    (mapL (fun yb : Nat => mapL (fun yo : Nat => gyOf W tr g (Nat.add (Nat.mul 8 yb) yo)) [0, 1, 2, 3, 4, 5, 6, 7]) [0, 1, 2, 3, 4, 5])
def gosOf (tr : Trig) (groups : List (List Wave)) : List GO :=
  @List.rec (List Wave) (fun _ => Nat → List GO) (fun _ => List.nil) (fun g _ ih st => List.cons (goOf W tr g st) (ih (Nat.add st (lenL g)))) groups 0
def waveRows (X off : Nat) : Pr :=
  (fun xr xi : Nat => (fun xr' xi' : Nat => Pr.mk (Nat.add xr' (Nat.shiftLeft xi' W.fL)) (Nat.add xi' (Nat.shiftLeft (Nat.sub W.cXL xr') W.fL)))
      (Nat.add xr (Nat.shiftLeft (Nat.land xr W.low3) W.fn)) (Nat.add xi (Nat.shiftLeft (Nat.land xi W.low3) W.fn)))
    (Nat.land (Nat.shiftRight X off) W.lown) (Nat.land (Nat.shiftRight X (Nat.add off W.hk)) W.lown)
def foldW (A : Nat) (rows sc : List Pr) : Nat :=
  @List.rec Pr (fun _ => List Pr → Nat) (fun _ => A)
    (fun r _ ih l => @List.rec Pr (fun _ => Nat) A (fun s t _ => Nat.add (Nat.add (Nat.mul s.re r.re) (Nat.mul s.im r.im)) (ih t)) l) rows sc
def rowsY (A N : Nat) (rows : List Pr) (gy : GY) : Pr :=
  (fun v : Nat => Pr.mk (Nat.land v W.lowL) (Nat.shiftRight v W.fL)) (Nat.sub (foldW A rows gy.sc) (Nat.add N gy.kn))
def groupYW (X : Nat) (o : GO) : Pr :=
  (fun rows : List Pr => (fun S2 : Nat => (fun A N : Nat => (fun ys : List (List Pr) =>
      Pr.mk (catL W.fL8 (mapL (fun b : List Pr => catL W.fL (mapL Pr.re b)) ys)) (catL W.fL8 (mapL (fun b : List Pr => catL W.fL (mapL Pr.im b)) ys)))
     (mapL (fun blk : List GY => mapL (rowsY W A N rows) blk) o.ys))
    (Nat.add (Nat.mul W.tt (Nat.shiftLeft (Nat.land S2 W.lowL) W.fL)) o.ca) (Nat.mul W.tt (Nat.add S2 (Nat.shiftRight S2 W.fL))))
   (sumL (mapL Pr.re rows)))
  (mapL (waveRows W X) o.offs)
def shapeOKW (K KB : Con) (TV : List Var) (gos : List GO) (xs : List XRow) (a : Nat) (offs : List Off) (Es : List EW) (s : Shape) : Bool :=
  @Bool.rec (fun _ => Bool) false
    ((fun Y : List Pr => allL (testX KB s.t (Nat.add KB.topA (Nat.mul s.t KB.rA)) (Nat.add KB.topA (Nat.mul (Nat.mul 6 s.t) KB.rA))
        (Nat.mul KB.tt (sumL (mapL Pr.re Y))) (Nat.mul KB.tt (sumL (mapL Pr.im Y))) Y) xs)
      ((fun X : Nat => mapL (groupYW W X) gos) (xW W K TV Es (cornersA a s))))
    (offsOK K a offs s)
def esW (K : Con) (G : Glob) (offs : List Off) : List EW :=
  mapL (fun o : Off => ewOf W (denseE W K (eTable K G.groups (mapL (powers K G.cs G.sn G.cl G.sl G.one G.zero) (wChunks K G.sinT G.cosT o.x1 o.x2))))) offs
def groupOKW (P : Par) (G : Glob) (T : Circ) (xs : List XRow) (g : Group) : Bool :=
  (fun (K KB : Con) (W : ConW) => @Bool.rec (fun _ => Bool) false
      ((fun (TV : List Var) (gos : List GO) (Es : List EW) => allL (shapeOKW W K KB TV gos xs g.a g.offs Es) g.shapes)
        (mapL (fun cls : List (List Pr) => varOf W (wideT W cls)) T) (gosOf W G.tr G.groups) (esW W K G g.offs))
      W.ok)
    P.conS (conB P) (conW P (lenL (flatL G.groups)))
end E99Hoop.Slim.S03
end
