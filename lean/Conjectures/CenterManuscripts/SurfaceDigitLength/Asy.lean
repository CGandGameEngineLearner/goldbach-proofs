import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitLength.Asymp

/-!
A small asymptotic calculus on integer sequences (module A, part 2):
upper bounds `Ob f j` (|f T| ≤ C T^j for T ≥ 1), lower bounds `Lo f j`
(T^j ≤ c f T eventually), eventual statements `Ev`, and the forward difference
of an integer polynomial.
-/

namespace SurfaceDigitLength

open Polynomial Finset

/-- `|f T| ≤ C T ^ j` for all `T ≥ 1`. -/
def Ob (f : ℤ → ℤ) (j : ℕ) : Prop := ∃ C : ℤ, ∀ T : ℤ, 1 ≤ T → |f T| ≤ C * T ^ j

/-- `T ^ j ≤ c f T` eventually, with `c > 0`. -/
def Lo (f : ℤ → ℤ) (j : ℕ) : Prop := ∃ c T1 : ℤ, 0 < c ∧ ∀ T : ℤ, T1 ≤ T → T ^ j ≤ c * f T

/-- Eventually in `T`. -/
def Ev (P : ℤ → Prop) : Prop := ∃ T0 : ℤ, ∀ T : ℤ, T0 ≤ T → P T

lemma ev_and {P Q : ℤ → Prop} (h1 : Ev P) (h2 : Ev Q) : Ev (fun T => P T ∧ Q T) := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  exact ⟨max a b, fun T hT => ⟨ha T (le_of_max_le_left hT), hb T (le_of_max_le_right hT)⟩⟩

lemma ev_mono {P Q : ℤ → Prop} (h : Ev P) (hPQ : ∀ T, P T → Q T) : Ev Q := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, fun T hT => hPQ T (ha T hT)⟩

lemma ev_ge (a : ℤ) : Ev (fun T => a ≤ T) := ⟨a, fun _ h => h⟩

lemma ob_C_nonneg {f : ℤ → ℤ} {j : ℕ} {C : ℤ} (h : ∀ T : ℤ, 1 ≤ T → |f T| ≤ C * T ^ j) :
    0 ≤ C := by
  have := h 1 le_rfl
  simp at this
  linarith [abs_nonneg (f 1)]

lemma ob_mono {f : ℤ → ℤ} {j k : ℕ} (h : Ob f j) (hjk : j ≤ k) : Ob f k := by
  obtain ⟨C, hC⟩ := h
  have h0 := ob_C_nonneg hC
  refine ⟨C, fun T hT => (hC T hT).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT hjk) h0

lemma ob_add {f g : ℤ → ℤ} {j : ℕ} (hf : Ob f j) (hg : Ob g j) :
    Ob (fun T => f T + g T) j := by
  obtain ⟨C1, h1⟩ := hf
  obtain ⟨C2, h2⟩ := hg
  refine ⟨C1 + C2, fun T hT => ?_⟩
  have := abs_add_le (f T) (g T)
  have := h1 T hT
  have := h2 T hT
  linarith

lemma ob_neg {f : ℤ → ℤ} {j : ℕ} (hf : Ob f j) : Ob (fun T => - f T) j := by
  obtain ⟨C, h⟩ := hf
  exact ⟨C, fun T hT => by rw [abs_neg]; exact h T hT⟩

lemma ob_abs {f : ℤ → ℤ} {j : ℕ} (hf : Ob f j) : Ob (fun T => |f T|) j := by
  obtain ⟨C, h⟩ := hf
  exact ⟨C, fun T hT => by rw [abs_abs]; exact h T hT⟩

lemma ob_sub {f g : ℤ → ℤ} {j : ℕ} (hf : Ob f j) (hg : Ob g j) :
    Ob (fun T => f T - g T) j := by
  have := ob_add hf (ob_neg hg)
  simpa [sub_eq_add_neg] using this

lemma ob_mul {f g : ℤ → ℤ} {j k : ℕ} (hf : Ob f j) (hg : Ob g k) :
    Ob (fun T => f T * g T) (j + k) := by
  obtain ⟨C1, h1⟩ := hf
  obtain ⟨C2, h2⟩ := hg
  refine ⟨C1 * C2, fun T hT => ?_⟩
  rw [abs_mul, pow_add]
  have a1 := h1 T hT
  have a2 := h2 T hT
  have b1 : 0 ≤ |f T| := abs_nonneg _
  have b2 : 0 ≤ |g T| := abs_nonneg _
  calc |f T| * |g T| ≤ (C1 * T ^ j) * (C2 * T ^ k) :=
        mul_le_mul a1 a2 b2 (b1.trans a1)
    _ = C1 * C2 * (T ^ j * T ^ k) := by ring

lemma ob_const (a : ℤ) : Ob (fun _ => a) 0 := ⟨|a|, fun T _ => by simp⟩

lemma ob_const' (a : ℤ) (j : ℕ) : Ob (fun _ => a) j := ob_mono (ob_const a) (Nat.zero_le j)

lemma ob_id : Ob (fun T => T) 1 := ⟨1, fun T hT => by rw [abs_of_pos (by linarith)]; ring_nf; rfl⟩

lemma ob_pow (d : ℕ) : Ob (fun T => T ^ d) d :=
  ⟨1, fun T hT => by rw [abs_of_nonneg (pow_nonneg (by linarith) _), one_mul]⟩

lemma ob_poly (p : ℤ[X]) : Ob (fun T => p.eval T) p.natDegree :=
  ⟨cB p, fun T hT => abs_eval_le p T hT⟩

lemma ob_poly_le (p : ℤ[X]) {j : ℕ} (h : p.natDegree ≤ j) : Ob (fun T => p.eval T) j :=
  ob_mono (ob_poly p) h

lemma ob_shift {f : ℤ → ℤ} {j : ℕ} (hf : Ob f j) : Ob (fun T => f (T + 1)) j := by
  obtain ⟨C, h⟩ := hf
  have h0 := ob_C_nonneg h
  refine ⟨C * 2 ^ j, fun T hT => ?_⟩
  have a1 := h (T + 1) (by linarith)
  have a2 : (T + 1) ^ j ≤ (2 * T) ^ j := pow_le_pow_left₀ (by linarith) (by linarith) j
  rw [mul_pow] at a2
  calc |f (T + 1)| ≤ C * (T + 1) ^ j := a1
    _ ≤ C * (2 ^ j * T ^ j) := mul_le_mul_of_nonneg_left a2 h0
    _ = C * 2 ^ j * T ^ j := by ring

lemma ob_congr {f g : ℤ → ℤ} {j : ℕ} (hf : Ob f j) (h : ∀ T, f T = g T) : Ob g j := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun T hT => by rw [← h T]; exact hC T hT⟩

/-! Lower bounds. -/

lemma lo_congr {f g : ℤ → ℤ} {j : ℕ} (hf : Lo f j) (h : ∀ T, f T ≤ g T) : Lo g j := by
  obtain ⟨c, T1, hc, hT⟩ := hf
  exact ⟨c, T1, hc, fun T h1 => (hT T h1).trans (mul_le_mul_of_nonneg_left (h T) hc.le)⟩

lemma lo_poly (p : ℤ[X]) (hp : 0 < p.leadingCoeff) : Lo (fun T => p.eval T) p.natDegree := by
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hpos
  · refine ⟨1, 0, one_pos, fun T _ => ?_⟩
    rw [h0, pow_zero, one_mul]
    have hc : p = Polynomial.C (p.coeff 0) := eq_C_of_natDegree_eq_zero h0
    have hl : p.leadingCoeff = p.coeff 0 := by rw [leadingCoeff, h0]
    show 1 ≤ p.eval T
    rw [hc, eval_C]
    omega
  · refine ⟨2, 2 * cL p + 2, two_pos, fun T hT => ?_⟩
    have hL := cL_nonneg p
    have hT1 : 1 ≤ T := by linarith
    have h1 := eval_ge p hp hpos T hT1
    have hsplit : T ^ p.natDegree = T ^ (p.natDegree - 1) * T := by
      rw [← pow_succ]; congr 1; omega
    have hpw : 0 ≤ T ^ (p.natDegree - 1) := pow_nonneg (by linarith) _
    have h2 : T ≤ 2 * (T - cL p) := by linarith
    rw [hsplit]
    nlinarith

lemma lo_mul {f g : ℤ → ℤ} {j k : ℕ} (hf : Lo f j) (hg : Lo g k) :
    Lo (fun T => f T * g T) (j + k) := by
  obtain ⟨c1, a, h1, ha⟩ := hf
  obtain ⟨c2, b, h2, hb⟩ := hg
  refine ⟨c1 * c2, max (max a b) 0, mul_pos h1 h2, fun T hT => ?_⟩
  have hTa : a ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hTb : b ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT0 : 0 ≤ T := le_trans (le_max_right _ _) hT
  have x1 := ha T hTa
  have x2 := hb T hTb
  have p1 : 0 ≤ T ^ j := pow_nonneg hT0 _
  have p2 : 0 ≤ T ^ k := pow_nonneg hT0 _
  rw [pow_add]
  calc T ^ j * T ^ k ≤ (c1 * f T) * (c2 * g T) := mul_le_mul x1 x2 p2 (p1.trans x1)
    _ = c1 * c2 * (f T * g T) := by ring

lemma lo_sub {f g : ℤ → ℤ} {j i : ℕ} (hf : Lo f j) (hg : Ob g i) (hij : i < j) :
    Lo (fun T => f T - g T) j := by
  obtain ⟨c, T1, hc, hT⟩ := hf
  obtain ⟨C, hC⟩ := hg
  have hC0 := ob_C_nonneg hC
  refine ⟨2 * c, max (max T1 (2 * c * C + 1)) 1, by linarith, fun T h => ?_⟩
  have hT1 : T1 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h
  have hT2 : 2 * c * C + 1 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h
  have hT3 : 1 ≤ T := le_trans (le_max_right _ _) h
  have x1 := hT T hT1
  have x2 := hC T hT3
  have pi : 0 < T ^ i := pow_pos (by linarith) _
  have hg' : g T ≤ C * T ^ i := (le_abs_self _).trans x2
  have hTi : T ^ (i + 1) ≤ T ^ j := pow_le_pow_right₀ hT3 hij
  have hsp : T ^ (i + 1) = T ^ i * T := pow_succ _ _
  have k1 : 2 * c * g T ≤ 2 * c * (C * T ^ i) := mul_le_mul_of_nonneg_left hg' (by linarith)
  have k2 : 2 * c * (C * T ^ i) ≤ T ^ i * T := by nlinarith
  nlinarith

lemma lo_add {f g : ℤ → ℤ} {j i : ℕ} (hf : Lo f j) (hg : Ob g i) (hij : i < j) :
    Lo (fun T => f T + g T) j := by
  have := lo_sub hf (ob_neg hg) hij
  simpa [sub_eq_add_neg] using this

lemma lo_pos {f : ℤ → ℤ} {j : ℕ} (hf : Lo f j) : Ev (fun T => 0 < f T) := by
  obtain ⟨c, T1, hc, hT⟩ := hf
  refine ⟨max T1 1, fun T h => ?_⟩
  have x1 := hT T (le_trans (le_max_left _ _) h)
  have : 0 < T ^ j := pow_pos (by linarith [le_max_right T1 1]) _
  have : 0 < c * f T := by linarith
  exact pos_of_mul_pos_right this hc.le

lemma ev_lt {f g : ℤ → ℤ} {j i : ℕ} (hf : Lo f j) (hg : Ob g i) (hij : i < j) :
    Ev (fun T => g T < f T) :=
  ev_mono (lo_pos (lo_sub hf hg hij)) (fun T h => by linarith)

lemma lo_pow (d : ℕ) : Lo (fun T => T ^ d) d := ⟨1, 0, one_pos, fun T _ => by simp⟩

lemma lo_shift {f : ℤ → ℤ} {j : ℕ} (hf : Lo f j) : Lo (fun T => f (T + 1)) j := by
  obtain ⟨c, T1, hc, hT⟩ := hf
  refine ⟨c, max T1 0, hc, fun T h => ?_⟩
  have x1 := hT (T + 1) (by linarith [le_max_left T1 0])
  have : T ^ j ≤ (T + 1) ^ j := pow_le_pow_left₀ (by linarith [le_max_right T1 0]) (by linarith) j
  linarith

lemma lo_deg_le {f : ℤ → ℤ} {j k : ℕ} (hf : Lo f j) (hk : k ≤ j) : Lo f k := by
  obtain ⟨c, T1, hc, hT⟩ := hf
  refine ⟨c, max T1 1, hc, fun T h => ?_⟩
  have x1 := hT T (le_trans (le_max_left _ _) h)
  have : T ^ k ≤ T ^ j := pow_le_pow_right₀ (le_trans (le_max_right _ _) h) hk
  linarith

lemma lo_abs_poly (q : ℤ[X]) (hq : q ≠ 0) : Lo (fun T => |q.eval T|) q.natDegree := by
  have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  rcases lt_or_gt_of_ne hlc with hneg | hpos
  · have h1 : 0 < (-q).leadingCoeff := by rw [leadingCoeff_neg]; linarith
    have := lo_poly (-q) h1
    rw [natDegree_neg] at this
    exact lo_congr this (fun T => by rw [eval_neg]; exact neg_le_abs _)
  · exact lo_congr (lo_poly q hpos) (fun T => le_abs_self _)

lemma ev_le_pow {f : ℤ → ℤ} {j : ℕ} (hf : Ob f j) : Ev (fun T => f T ≤ T ^ (j + 1)) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨max C 1, fun T h => ?_⟩
  have hT1 : 1 ≤ T := le_trans (le_max_right _ _) h
  have hCT : C ≤ T := le_trans (le_max_left _ _) h
  have x := hC T hT1
  have p : 0 ≤ T ^ j := pow_nonneg (by linarith) _
  have : C * T ^ j ≤ T * T ^ j := mul_le_mul_of_nonneg_right hCT p
  show f T ≤ T ^ (j + 1)
  rw [pow_succ]
  linarith [le_abs_self (f T)]

/-! The forward difference of a polynomial. -/

/-- `p(X + 1) - p(X)`. -/
noncomputable def dl (p : ℤ[X]) : ℤ[X] := p.comp (X + 1) - p

lemma dl_eval (p : ℤ[X]) (T : ℤ) : (dl p).eval T = p.eval (T + 1) - p.eval T := by
  simp [dl, eval_comp]

lemma comp_coeff (p : ℤ[X]) (m : ℕ) :
    (p.comp (X + 1)).coeff m = (hasseDeriv m p).eval 1 := by
  have : p.comp (X + 1) = taylor 1 p := by rw [taylor_apply, map_one]
  rw [this, taylor_coeff]

lemma dl_coeff_ge (p : ℤ[X]) (m : ℕ) (hm : p.natDegree ≤ m) : (dl p).coeff m = 0 := by
  rw [dl, coeff_sub, comp_coeff]
  have hd : (hasseDeriv m p).natDegree < 1 := by
    have := natDegree_hasseDeriv_le p m
    omega
  rw [eval_eq_sum_range' hd]
  simp [hasseDeriv_coeff]

lemma dl_coeff_top (p : ℤ[X]) (hn : 1 ≤ p.natDegree) :
    (dl p).coeff (p.natDegree - 1) = (p.natDegree : ℤ) * p.leadingCoeff := by
  rw [dl, coeff_sub, comp_coeff]
  have hd : (hasseDeriv (p.natDegree - 1) p).natDegree < 2 := by
    have := natDegree_hasseDeriv_le p (p.natDegree - 1)
    omega
  rw [eval_eq_sum_range' hd]
  simp only [sum_range_succ, sum_range_zero, hasseDeriv_coeff, one_pow, mul_one, zero_add]
  have e1 : 1 + (p.natDegree - 1) = p.natDegree := by omega
  rw [e1, Nat.choose_self]
  have e2 : p.natDegree.choose (p.natDegree - 1) = p.natDegree := by
    rw [Nat.choose_symm (by omega : 1 ≤ p.natDegree), Nat.choose_one_right]
  rw [e2, leadingCoeff]
  push_cast
  ring

lemma dl_natDegree_le (p : ℤ[X]) : (dl p).natDegree ≤ p.natDegree - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  apply dl_coeff_ge
  have : p.natDegree - 1 < m := by exact_mod_cast hm
  omega

lemma dl_eq_zero (p : ℤ[X]) (h : p.natDegree = 0) : dl p = 0 := by
  ext m
  rw [coeff_zero]
  exact dl_coeff_ge p m (by omega)

lemma lo_dl (p : ℤ[X]) (hp : 0 < p.leadingCoeff) (hn : 1 ≤ p.natDegree) :
    Lo (fun T => p.eval (T + 1) - p.eval T) (p.natDegree - 1) := by
  have hc := dl_coeff_top p hn
  have hne : (dl p).coeff (p.natDegree - 1) ≠ 0 := by
    rw [hc]; positivity
  have hdeg : (dl p).natDegree = p.natDegree - 1 :=
    le_antisymm (dl_natDegree_le p) (le_natDegree_of_ne_zero hne)
  have hlc : 0 < (dl p).leadingCoeff := by
    rw [leadingCoeff, hdeg, hc]; positivity
  have := lo_poly (dl p) hlc
  rw [hdeg] at this
  exact lo_congr this (fun T => by rw [dl_eval])

/-- Eventual monotonicity of a polynomial with positive leading coefficient. -/
lemma ev_mono_poly (p : ℤ[X]) (hp : 0 < p.leadingCoeff) :
    Ev (fun T => p.eval T ≤ p.eval (T + 1)) := by
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hpos
  · refine ⟨0, fun T _ => ?_⟩
    have := dl_eval p T
    rw [dl_eq_zero p h0, eval_zero] at this
    linarith
  · exact ev_mono (lo_pos (lo_dl p hp hpos)) (fun T h => by linarith)

/-- The cross difference `K(T+1) B(T) - K(T) B(T+1)` has degree `deg K + deg B - 1`
and positive leading coefficient when `deg B < deg K`. -/
lemma lo_cross (K B : ℤ[X]) (hK : 0 < K.leadingCoeff) (hB : 0 < B.leadingCoeff)
    (hd : B.natDegree < K.natDegree) :
    Lo (fun T => K.eval (T + 1) * B.eval T - K.eval T * B.eval (T + 1))
      (K.natDegree - 1 + B.natDegree) := by
  set H := dl K * B - K * dl B with hH
  have hev : ∀ T, H.eval T = K.eval (T + 1) * B.eval T - K.eval T * B.eval (T + 1) := by
    intro T
    rw [hH, eval_sub, eval_mul, eval_mul, dl_eval, dl_eval]
    ring
  set N := K.natDegree - 1 + B.natDegree with hN
  have hK1 : 1 ≤ K.natDegree := by omega
  have c1 : (dl K * B).coeff N = (K.natDegree : ℤ) * K.leadingCoeff * B.leadingCoeff := by
    rw [hN, coeff_mul_add_eq_of_natDegree_le (dl_natDegree_le K) le_rfl, dl_coeff_top K hK1]
    rfl
  have d1 : (dl K * B).natDegree ≤ N :=
    (natDegree_mul_le).trans (Nat.add_le_add_right (dl_natDegree_le K) _)
  have c2 : (K * dl B).coeff N = K.leadingCoeff * ((B.natDegree : ℤ) * B.leadingCoeff) := by
    rcases Nat.eq_zero_or_pos B.natDegree with h0 | hpos
    · rw [dl_eq_zero B h0, mul_zero, coeff_zero, h0]; simp
    · have : N = K.natDegree + (B.natDegree - 1) := by omega
      rw [this, coeff_mul_add_eq_of_natDegree_le le_rfl (dl_natDegree_le B), dl_coeff_top B hpos]
      rfl
  have d2 : (K * dl B).natDegree ≤ N := by
    rcases Nat.eq_zero_or_pos B.natDegree with h0 | hpos
    · rw [dl_eq_zero B h0, mul_zero, natDegree_zero]; exact Nat.zero_le _
    · exact (natDegree_mul_le).trans (by have := dl_natDegree_le B; omega)
  have cH : H.coeff N = ((K.natDegree : ℤ) - B.natDegree) * K.leadingCoeff * B.leadingCoeff := by
    rw [hH, coeff_sub, c1, c2]; ring
  have hpos : 0 < H.coeff N := by
    rw [cH]
    have : (0 : ℤ) < (K.natDegree : ℤ) - B.natDegree := by
      have : (B.natDegree : ℤ) < K.natDegree := by exact_mod_cast hd
      linarith
    positivity
  have dH : H.natDegree ≤ N := (natDegree_sub_le _ _).trans (max_le d1 d2)
  have hdeg : H.natDegree = N := le_antisymm dH (le_natDegree_of_ne_zero hpos.ne')
  have hlc : 0 < H.leadingCoeff := by rw [leadingCoeff, hdeg]; exact hpos
  have := lo_poly H hlc
  rw [hdeg] at this
  exact lo_congr this (fun T => by rw [hev])

/-- `(T + 1) ^ d - T ^ d ≥ T ^ (d - 1)` for `T ≥ 0` and `d ≥ 1`. -/
lemma lo_powdiff (d : ℕ) (hd : 1 ≤ d) : Lo (fun T => (T + 1) ^ d - T ^ d) (d - 1) := by
  refine ⟨1, 0, one_pos, fun T hT => ?_⟩
  have e : d = (d - 1) + 1 := by omega
  have h1 : T ^ (d - 1) ≤ (T + 1) ^ (d - 1) := pow_le_pow_left₀ hT (by linarith) _
  have h2 : (T + 1) ^ d = (T + 1) ^ (d - 1) * T + (T + 1) ^ (d - 1) := by
    conv_lhs => rw [e]
    rw [pow_succ]; ring
  have h3 : T ^ d = T ^ (d - 1) * T := by
    conv_lhs => rw [e]
    rw [pow_succ]
  have h4 : T ^ (d - 1) * T ≤ (T + 1) ^ (d - 1) * T := mul_le_mul_of_nonneg_right h1 hT
  show T ^ (d - 1) ≤ 1 * ((T + 1) ^ d - T ^ d)
  rw [h2, h3]
  linarith

end SurfaceDigitLength
