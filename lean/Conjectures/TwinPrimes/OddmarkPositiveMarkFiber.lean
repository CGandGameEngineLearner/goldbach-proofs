import Conjectures.Goldbach.DswStepGammaProgression.Finish
-- SPDX-License-Identifier: Apache-2.0

/-!
Sharpen the two constants of the Goldbach gamma estimate.
We adapt the case split and elementary inequalities of DswStepGammaProgression
(Nine, Assembly, Boost, Prices and Finish). The estimates for the difficult
parameter ranges retain the smaller positive row sum through the last step.
At the last mark its last term must be deleted. The saving in the rank bound
covers that term, by comparison with the other entries in the row.
-/

noncomputable section
open Polynomial Finset GammaBezoutAux GammaProg GammaProg.Small GammaProg.Ranks
open scoped Classical

namespace ActaSharp
variable {t m n s d : ℕ} {q S : ℝ}

def width (t d s : ℕ) := ∑ j ∈ range (min (d+1) t),
  (t-j).choose (d-j) * (2*t-j+s).choose s

lemma width_first (ht : 1 ≤ t) (d s : ℕ) : t.choose d * A t s ≤ width t d s := by
  have h := single_le_sum (f := fun j => (t-j).choose (d-j) * (2*t-j+s).choose s)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (show 0 < min (d+1) t by omega))
  simpa only [Nat.sub_zero, A, width] using h

lemma row_last (ht : 1 ≤ t) (hd : d ≤ t) (s : ℕ) :
    row (t+1) d s = width t d s + if d = t then (t+s).choose s else 0 := by
  rw [row, ite_eq_left (by omega : d < t+1), Nat.add_sub_cancel,
    show 2*(t+1)-2=2*t by omega, P, width]
  by_cases he : d = t
  · subst d
    rw [ite_eq_left rfl, min_eq_right (by omega), sum_range_succ]
    simp only [Nat.sub_self, Nat.choose_zero_right, one_mul, show 2*t-t=t by omega]
  simp only [ite_eq_right he, min_eq_left (show d+1 ≤ t by omega), add_zero]

lemma last_lower (_ht : 1 ≤ t) (s : ℕ) :
    t * (t+s+1).choose s ≤ width t t s := by
  rw [width, min_eq_right (by omega)]
  have hsum : ∑ _j ∈ range t, (t+s+1).choose s = t * (t+s+1).choose s := by
    rw [sum_const, card_range, smul_eq_mul]
  rw [← hsum]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [Nat.choose_self,one_mul]
  exact Nat.choose_le_choose _ (by omega)

lemma last_slack (ht : 1 ≤ t) (s : ℕ) :
    (s+2)*(t+s).choose s ≤ 2 * width t t s := by
  apply le_of_mul_le_mul_right _ (show 0 < t+1 by omega)
  have h := Nat.choose_mul_succ_eq (t+s) s
  rw [show t+s+1-s=t+1 by omega] at h
  calc
    _ = ((s+2)*(t+1)) * (t+s).choose s := by ring
    _ ≤ (2*t*(t+s+1)) * (t+s).choose s := by
      apply Nat.mul_le_mul_right
      nlinarith [Nat.mul_le_mul_right s ht]
    _ = 2 * (t * (t+s+1).choose s) * (t+1) := by
      rw [mul_assoc 2 (t * _), mul_assoc t, ← h]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (last_lower ht s))

lemma saved_row (ht : 1 ≤ t) (hd : d ≤ t) (s : ℕ) :
    2*(s+2)*row (t+1) d s / (s+4) ≤ 2 * width t d s := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < s+4 by omega)
  refine (Nat.div_mul_le_self _ _).trans ?_
  rw [row_last ht hd]
  split
  · next h =>
    subst d
    linarith only [last_slack ht s]
  simp only [Nat.add_zero]
  linarith only [Nat.zero_le (width t d s)]

def alloc (q : ℝ) (n m d : ℕ) : ℝ :=
  2 * ((width (m-1) d (n-m) : ℝ) * Real.sqrt q^(n-m) +
    ((m-1).choose d : ℝ) * B (m-1) (n-m) * Real.sqrt q^(n-m+1))

lemma alloc_split (_hq : 0 ≤ q) (_ht : 1 ≤ t) (s d : ℕ) :
    alloc q (t+1+s) (t+1) d =
      2*((width t d s : ℝ)*Real.sqrt q^s +
        (t.choose d : ℝ)*B t s*Real.sqrt q^(s+1)) := by
  rw [alloc,Nat.add_sub_cancel_left,Nat.add_sub_cancel]

lemma width_formula (ht : 1 ≤ t) (hd : d ≤ t) (s : ℕ) :
    ((∑ j ∈ range (d+1), (-1:ℤ)^(d-j) * (t+1).choose j *
      (t+1+s-d+j+(t+1)-2).choose (2*(t+1)-2)) -
      (if d = t+1-1 then ((t+1+s-1).choose (t+1-1) : ℤ) else 0) : ℤ) =
    (width t d s : ℤ) := by
  have ha : (∑ j ∈ range (d+1), (-1:ℤ)^(d-j) * (t+1).choose j *
        (t+1+s-d+j+(t+1)-2).choose (2*(t+1)-2)) = (row (t+1) d s : ℤ) := by
    rw [row,ite_eq_left (by omega : d < t+1), Nat.add_sub_cancel,
      show 2*(t+1)-2=2*t by omega, ← alt_eq hd (by omega), alt]
    exact sum_congr rfl fun j _ => by rw [show t+1+s-d+j+(t+1)-2=2*t+s-d+j by omega]
  rw [ha,row_last ht hd,Nat.add_sub_cancel,show t+1+s-1=t+s by omega,
    Nat.choose_symm_of_eq_add (show t+s=t+s from rfl),Nat.cast_add]
  split <;> simp


variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}

lemma sharp_long_budget (hq : 1 ≤ q) (ht : 1 ≤ t)
    (h : Real.sqrt q*(3*(t:ℝ)-1) ≤ 2*s+t+3) (d : ℕ) :
    charBudget q (t+1+s) (t+1) d ≤ alloc q (t+1+s) (t+1) d := by
  have hs := Real.one_le_sqrt.mpr hq
  have hl := long hs ht h
  have he := (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (multi_le_long ht s d))
    (pow_nonneg (Real.sqrt_nonneg q) t)).trans hl
  rw [charBudget,Nat.add_sub_cancel,alloc_split (zero_le_one.trans hq) ht]
  calc
    _ = t.choose d * (Real.sqrt q^t * Nat.multichoose t (t+1+s-d)) *
        Real.sqrt q^(s+1) := by
      rw [show t+1+s=t+(s+1) by omega,pow_add]
      ring_nf
    _ ≤ (t.choose d : ℝ) * B t s * Real.sqrt q^(s+1) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
        (by positivity)
    _ ≤ _ := by
      have h0 : 0 ≤ (width t d s : ℝ)*Real.sqrt q^s := by positivity
      have h1 : 0 ≤ (t.choose d : ℝ)*B t s*Real.sqrt q^(s+1) := by positivity
      linarith

lemma sharp_long_range (ht : 1 ≤ t) (hd : d ≤ t) (hg : g.Monic) (he : g.natDegree = t+1)
    (hs : Squarefree g) (ha : IsCoprime a g)
    (h : Real.sqrt (Fintype.card K)*(3*(t:ℝ)-1) ≤ 2*s+t+3) :
    |prog (t+1+s) d g a - mean (t+1+s) d g| ≤
      alloc (Fintype.card K) (t+1+s) (t+1) d := by
  have hw := via_chars hg hs ha (show d ≤ t+1+s by omega)
  rw [he] at hw
  exact hw.trans (sharp_long_budget (Nat.one_le_cast.mpr Fintype.card_pos) ht h _)

lemma sharp_short_pair (ht : 1 ≤ t) (hd : d ≤ t) (hg : g.Monic) (he : g.natDegree = t+1)
    (ha : IsCoprime a g) (h : Fintype.card K ≤ 9)
    (hs : s+2 ≤ 3*t) (hu : t ≤ 2*s ∨ t+1-d ≤ s) :
    |prog (t+1+s) d g a - mean (t+1+s) d g| ≤
      alloc (Fintype.card K) (t+1+s) (t+1) d := by
  let q : ℝ := Fintype.card K
  have hq : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have hr := Real.sq_sqrt (zero_le_one.trans hq)
  have hh := short_1 (Real.one_le_sqrt.mpr hq)
    (show Real.sqrt q ≤ 3 from Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num; unfold q; exact_mod_cast h⟩) ht hd hs hu
  rw [pow_mul,hr,shorter] at hh
  have h0 := via_pairs hg ha (show d ≤ t+1+s by omega)
  rw [he,Nat.add_sub_cancel_left] at h0
  rw [alloc_split (by positivity) ht]
  exact h0.trans (mul_le_mul_of_nonneg_left (hh.trans (le_add_of_nonneg_left
    (by positivity))) (by norm_num))

lemma sharp_short_budget (hq : 0 ≤ q) (ht : 1 ≤ t) (hd : d ≤ t)
    (h : Real.sqrt q^s ≤ Real.sqrt q * (t+1+s-d).choose (s+1)) :
    2 * (q^s*(t+1+s).choose d) ≤ alloc q (t+1+s) (t+1) d := by
  rw [alloc_split hq ht]
  refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (by positivity) ?_) (by positivity)
  have he : q^s = Real.sqrt q^s * Real.sqrt q^s := by
    rw [← pow_two,← pow_mul,mul_comm s,pow_mul,Real.sq_sqrt hq]
  rw [he,mul_right_comm]
  calc
    _ ≤ Real.sqrt q * (t+1+s-d).choose (s+1) * (t+1+s).choose d * Real.sqrt q^s := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
        (by positivity)
    _ = ((t+1+s-d).choose (s+1) * (t+1+s).choose d : ℕ) * Real.sqrt q^(s+1) := by
      rw [Nat.cast_mul,pow_succ]
      ring
    _ ≤ _ := by
      rw [← Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (select ht hd s)) (by positivity)

theorem sharp_short_range (ht : 1 ≤ t) (hd : d ≤ t) (hg : g.Monic) (he : g.natDegree = t+1)
    (ha : IsCoprime a g)
    (h : Real.sqrt (Fintype.card K)^s ≤ Real.sqrt (Fintype.card K) * (t+1+s-d).choose (s+1)) :
    |prog (t+1+s) d g a - mean (t+1+s) d g| ≤
      alloc (Fintype.card K) (t+1+s) (t+1) d := by
  have hw := via_trivial hg ha (show g.natDegree ≤ t+1+s by omega) d
  rw [he,Nat.add_sub_cancel_left] at hw
  exact hw.trans (sharp_short_budget (by positivity) ht hd h)

theorem sharp_endpoints (hm : 2 ≤ m) (hn : m ≤ n) (hd : d < m) (hg : g ∈ mon m)
    (ha : IsCoprime a g) (hs : n ≤ m+1) :
    |prog n d g a - mean n d g| ≤ alloc (Fintype.card K) n m d := by
  obtain ⟨hmon,he⟩ := mem_mon_iff.mp hg
  obtain _|t := m
  · omega
  let s := n-(t+1)
  have he' : t+1+s = n := Nat.add_sub_of_le hn
  rw [← he']
  apply sharp_short_range (by omega) (by omega) hmon he ha
  have h1 : 1 ≤ Real.sqrt (Fintype.card K) := Real.one_le_sqrt.mpr
    (Nat.one_le_cast.mpr Fintype.card_pos)
  refine (pow_le_pow_right₀ h1 (show s ≤ 1 by unfold s; omega)).trans ?_
  rw [pow_one]
  exact le_mul_of_one_le_right (by positivity)
    (Nat.one_le_cast.mpr (Nat.choose_pos (by omega)))



lemma tiny_tail (ht : 1 ≤ t) (hd : d ≤ t) (hg : g.Monic) (he : g.natDegree = t+1)
    (ha : IsCoprime a g) (h : Fintype.card K ≤ 9) (hu : s < t+1-d) :
    |prog (t+1+s) d g a - mean (t+1+s) d g| ≤
      alloc (Fintype.card K) (t+1+s) (t+1) d := by
  apply sharp_short_range ht hd hg he ha
  have hS : 1 ≤ Real.sqrt (Fintype.card K) := Real.one_le_sqrt.mpr
    (Nat.one_le_cast.mpr Fintype.card_pos)
  cases s with
  | zero =>
    rw [pow_zero]
    exact one_le_mul_of_one_le_of_one_le hS
      (Nat.one_le_cast.mpr (Nat.choose_pos (by omega)))
  | succ k =>
    rw [pow_succ']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hr : Real.sqrt (Fintype.card K) ≤ 3 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by exact_mod_cast h⟩
    refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) hr k).trans ?_
    have hc := central k
    rw [Nat.choose_symm_of_eq_add (show 2*k+2=k+(k+1+1) by omega)] at hc
    exact_mod_cast hc.trans (Nat.choose_le_choose _ (by omega : 2*k+2 ≤ t+1+(k+1)-d))

lemma sharp_combine (hS : 0 ≤ S) (hq : S ≤ 3) (ht : 1 ≤ t) (hs : 3*t ≤ s+1) (d : ℕ) :
    (t.choose d : ℝ) * (3 * B t s) * S^(s+1) ≤
    2*((width t d s : ℝ)*S^s + (t.choose d : ℝ)*B t s*S^(s+1)) := by
  have hc : (t.choose d : ℝ)* A t s ≤ width t d s := by exact_mod_cast width_first ht d s
  have ha : (B t s : ℝ)*S ≤ 2 * A t s := by
    refine (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)).trans ?_
    rw [mul_comm]
    exact_mod_cast allowance ht hs
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha
    (Nat.cast_nonneg (α:=ℝ) (t.choose d))) (pow_nonneg hS s)
  have hv := mul_le_mul_of_nonneg_right hc (pow_nonneg hS s)
  rw [pow_succ]
  linarith

lemma sharp_six_budget (hq : 0 ≤ q) (hr : Real.sqrt q ≤ 3) (ht : 1 ≤ t)
    (he : t ≤ 6) (hs : 3*t ≤ s+1) (d : ℕ) :
    charBudget q (t+1+s) (t+1) d ≤ alloc q (t+1+s) (t+1) d := by
  have hh : Real.sqrt q ^ t * Nat.multichoose t (t+1+s-d) ≤ 3 * (B t s : ℝ) := by
    refine (mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg q) hr _)
      (Nat.cast_le.mpr (multi_le_long ht s d)) (by positivity) (by positivity)).trans ?_
    exact_mod_cast six ht he hs
  rw [charBudget,Nat.add_sub_cancel,alloc_split hq ht]
  calc
    _ = t.choose d * (Real.sqrt q^t * Nat.multichoose t (t+1+s-d)) *
        Real.sqrt q^(s+1) := by
      rw [show t+1+s=t+(s+1) by omega,pow_add]
      ring_nf
    _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
      (Nat.cast_nonneg _)) (by positivity)).trans (sharp_combine (Real.sqrt_nonneg _) hr ht hs d)

lemma sharp_middle_nine (ht : 7 ≤ t) (hd : d ≤ t) (hg : g.Monic) (he : g.natDegree = t+1)
    (hsq : Squarefree g) (ha : IsCoprime a g) (h : Fintype.card K ≤ 9)
    (hs : 3*t ≤ s+1) (hu : s ≤ 4*t) :
    |prog (t+1+s) d g a - mean (t+1+s) d g| ≤
      alloc (Fintype.card K) (t+1+s) (t+1) d := by
  let S := Real.sqrt (Fintype.card K)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hr : S ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num,by exact_mod_cast h⟩
  rw [alloc_split (by positivity) (by omega : 1 ≤ t)]
  refine reduction hg ha (by positivity) fun χ hχ => ?_
  have h1 := (sharp_coeffs hg hsq hχ d (t+1+s-d)).1
  have h2 := Analytic.mob_nine hg hsq hχ h (t+1+s-d)
  rw [he,Nat.add_sub_cancel] at h1 h2
  have hdn : d ≤ t+1+s := by omega
  rw [tw_eq χ hdn,norm_mul]
  refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = (t.choose d : ℝ) * (83 * (23/10:ℝ)^t * (10/9:ℝ)^(t+1+s-d) * S^t) * S^(s+1) := by
      have hpow : S^d * S^(t+1+s-d) = S^t * S^(s+1) := by
        rw [← pow_add,← pow_add,Nat.add_sub_of_le hdn,Nat.add_assoc,Nat.add_comm 1 s]
      dsimp only [S] at *
      linear_combination (t.choose d : ℝ) * (83 * (23/10:ℝ)^t * (10/9:ℝ)^(t+1+s-d)) * hpow
    _ ≤ (t.choose d : ℝ) * (2*B t s) * S^(s+1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cost_general hS hr ht hs hu d)
        (Nat.cast_nonneg _)) (by positivity)
    _ ≤ _ := by
      unfold S
      have ht' : 0 ≤ (width t d s : ℝ)*Real.sqrt (Fintype.card K)^s := by positivity
      linarith

lemma sharp_split (ht : 1 ≤ t) (hd : d ≤ t) (hg : g.Monic) (he : g.natDegree = t+1)
    (hsq : Squarefree g) (ha : IsCoprime a g) (h : Fintype.card K ≤ 9) (s : ℕ) :
    |prog (t+1+s) d g a - mean (t+1+s) d g| ≤
      alloc (Fintype.card K) (t+1+s) (t+1) d := by
  by_cases hs : s+2 ≤ 3*t
  · by_cases hu : t ≤ 2*s ∨ t+1-d ≤ s
    · exact sharp_short_pair ht hd hg he ha h hs hu
    exact tiny_tail ht hd hg he ha h (by omega)
  have hS : Real.sqrt (Fintype.card K) ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by exact_mod_cast h⟩
  by_cases hu : 4*t ≤ s
  · apply sharp_long_range ht hd hg he hsq ha
    have hx : (4:ℝ)*t ≤ s := by exact_mod_cast hu
    have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
    nlinarith
  by_cases he' : t ≤ 6
  · have hw := via_chars hg hsq ha (show d ≤ t+1+s by omega)
    rw [he] at hw
    exact hw.trans (sharp_six_budget (by positivity) hS ht he' (by omega) _)
  exact sharp_middle_nine (by omega) hd hg he hsq ha h (by omega) (by omega)

theorem sharp_small_fields (h : Fintype.card K ≤ 9) (hm : 2 ≤ m) (hn : m ≤ n) (hd : d < m)
    (hg : g ∈ mon m) (hsq : Squarefree g) (ha : IsCoprime a g) :
    |prog n d g a - mean n d g| ≤ alloc (Fintype.card K) n m d := by
  obtain ⟨hmon,he⟩ := mem_mon_iff.mp hg
  obtain _|t := m
  · omega
  simpa only [Nat.add_sub_of_le hn] using sharp_split (t := t) (d := d) (by omega) (by omega)
    hmon he hsq ha h (n-(t+1))

def sharp_limit (q : ℝ) (t s d : ℕ) : ℝ :=
  2 * (width t d s : ℝ) * Real.sqrt q ^ s +
    (39/20) * t.choose d * B t s * Real.sqrt q ^ (s+1)

lemma reserve (hq : 10 ≤ q) (hs : 2 ≤ s) : 30 ≤ Real.sqrt q^(s+1) := by
  have hx : 3 ≤ Real.sqrt q := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  calc
    _ ≤ (Real.sqrt q)^3 := by
      rw [pow_succ,Real.sq_sqrt (by linarith)]
      nlinarith
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)

lemma sharp_from_prog (hg : g.Monic) (he : g.natDegree = t+1) (ht : 1 ≤ t)
    (hd : d ≤ t) (hq : 10 ≤ Fintype.card K) (hs : 2 ≤ s)
    (h : |prog (t+1+s) d g a| ≤ sharp_limit (Fintype.card K) t s d) :
    |prog (t+1+s) d g a - mean (t+1+s) d g| ≤
      alloc (Fintype.card K) (t+1+s) (t+1) d := by
  have hy := Principal.mean_bound hg he ht hd (by omega) s
  have hr := mul_le_mul_of_nonneg_left
    (reserve (show (10:ℝ) ≤ Fintype.card K by exact_mod_cast hq) hs)
    (show 0 ≤ (t.choose d : ℝ)*B t s by positivity)
  have h0 : 0 ≤ (t.choose d : ℝ)*B t s := by positivity
  rw [alloc_split (by positivity) ht]
  unfold sharp_limit at h
  linarith only [abs_sub (prog (t+1+s) d g a) (mean (t+1+s) d g),h,hy,hr,h0]

lemma sharp_new_short (h0 : 0 ≤ q) (ht : 1 ≤ t) (hd : d ≤ t)
    (h : Real.sqrt q^s ≤ 39/20 * Real.sqrt q * (t+1+s-d).choose (s+1)) :
    q^s * (t+1+s).choose d ≤ sharp_limit q t s d := by
  have he : q^s = Real.sqrt q^s * Real.sqrt q^s := by
    rw [← pow_two,← pow_mul,mul_comm s,pow_mul,Real.sq_sqrt h0]
  rw [he,mul_right_comm]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  calc
    _ ≤ 39/20 * Real.sqrt q * (t+1+s-d).choose (s+1) * (t+1+s).choose d * Real.sqrt q^s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)
    _ = (39/20 * Real.sqrt q^(s+1)) *
        ((t+1+s-d).choose (s+1) * ((t+1+s).choose d : ℝ)) := by rw [pow_succ]; ring
    _ ≤ (39/20 * Real.sqrt q^(s+1)) * (t.choose d * (B t s : ℝ)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast select ht hd s) (by positivity)
    _ = _ := by ring

theorem sharp_short_wide (ht : 1 ≤ t) (hd : d ≤ t) (hg : g.Monic) (he : g.natDegree = t+1)
    (h : Real.sqrt (Fintype.card K)^s ≤
      39/20 * Real.sqrt (Fintype.card K) * (t+1+s-d).choose (s+1))
    (hq : 10 ≤ Fintype.card K) (hs : 2 ≤ s) (a : K[X]) :
    |prog (t+1+s) d g a - mean (t+1+s) d g| ≤
      alloc (Fintype.card K) (t+1+s) (t+1) d := by
  apply sharp_from_prog hg he ht hd hq hs
  have hw := prog_trivial hg (show g.natDegree ≤ t+1+s by omega) a d
  rw [he,Nat.add_sub_cancel_left] at hw
  exact hw.trans (sharp_new_short (by positivity) ht hd h)


open GammaProg.Labels
variable {z : ℕ}

lemma sharp_reducing (hq : 10 ≤ q) (hs : 2 ≤ s) (hw : (s:ℝ)+6 ≤ 2*q) (ht : 1 ≤ t) (hd : d ≤ t) :
    reduced_sharp q t d s + 25/18 * ((t.choose d:ℝ) * B t s) ≤ alloc q (t+1+s) (t+1) d := by
  let M := 2*(s+2)*row (t+1) d s / (s+4)
  let N := 2*(s+3)*(t.choose d * B t s) / (s+5)
  have hm : M ≤ 2 * width t d s := saved_row ht hd s
  have hn : N * (s+5) ≤ 2 * (s+3) * (t.choose d * B t s) := Nat.div_mul_le_self _ _
  have he := balance (s:=s) (A:=(t.choose d:ℝ) * B t s) (N:=N) hq hs hw
    (by positivity) (by positivity) (by exact_mod_cast hn)
  have hf := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hm)
    (pow_nonneg (Real.sqrt_nonneg q) s)
  push_cast at hf
  rw [alloc_split (by linarith) ht]
  change M * Real.sqrt q^s + N * (q/(q-1)*Real.sqrt q^(s+1)) + _ ≤ _
  linarith only [he,hf]

lemma sharp_progress (p : ℕ) [Fact p.Prime] [CharP K p] (ht : 1 ≤ t) (hd : d ≤ t)
    (hg : g.Monic) (he : g.natDegree = t+1) (hsq : Squarefree g) (ha : IsCoprime a g)
    (hq : 10 ≤ Fintype.card K) (hs : 2 ≤ s) (hw : s+6 ≤ 2*Fintype.card K) :
    |prog (t+1+s) d g a - mean (t+1+s) d g| ≤
      alloc (Fintype.card K) (t+1+s) (t+1) d := by
  have hp := prog_uniform_sharp (Fact.out : p.Prime).two_le hq ht hd hsq he ha s
  refine (abs_sub _ _).trans ((add_le_add hp (Principal.mean_bound hg he ht hd (by omega) s)).trans ?_)
  exact sharp_reducing (by exact_mod_cast hq) hs (by exact_mod_cast hw) ht hd

def sharp_Remaining (K : Type) [Field K] [Fintype K] [DecidableEq K] :=
  ∀ {t s d : ℕ} {g a : K[X]}, Middle (Fintype.card K) t s d →
    2*Fintype.card K < s+6 → g.Monic → g.natDegree = t+1 → Squarefree g → IsCoprime a g →
    |prog (t+1+s) d g a - mean (t+1+s) d g| ≤ alloc (Fintype.card K) (t+1+s) (t+1) d

lemma sharp_complete_except (hw : sharp_Remaining K) (hm : 2 ≤ m) (hn : m ≤ n) (hd : d < m)
    (hg : g ∈ mon m) (hsq : Squarefree g) (ha : IsCoprime a g) :
    |prog n d g a - mean n d g| ≤ alloc (Fintype.card K) n m d := by
  by_cases hq : Fintype.card K ≤ 9
  · exact sharp_small_fields hq hm hn hd hg hsq ha
  by_cases hs : n ≤ m+1
  · exact sharp_endpoints hm hn hd hg ha hs
  obtain ⟨hmon,he⟩ := mem_mon_iff.mp hg
  obtain _|t := m
  · omega
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn
  have ht : 1 ≤ t := by omega
  have hdt : d ≤ t := by omega
  have hqs : 10 ≤ Fintype.card K := by omega
  have hs' : 2 ≤ s := by omega
  by_cases hz : s+6 ≤ 2*Fintype.card K
  · let p := ringChar K
    have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
    exact sharp_progress p ht hdt hmon he hsq ha hqs hs' hz
  by_cases h : Real.sqrt (Fintype.card K)*(3*(t:ℝ)-1) ≤ 2*s+t+3
  · exact sharp_long_range ht hdt hmon he hsq ha h
  by_cases hl : Real.sqrt (Fintype.card K)^s ≤
      39/20 * Real.sqrt (Fintype.card K) * (t+1+s-d).choose (s+1)
  · exact sharp_short_wide ht hdt hmon he hl hqs hs' a
  exact hw ⟨by exact_mod_cast hqs,hs',ht,hdt,lt_of_not_ge h,lt_of_not_ge hl⟩
    (lt_of_not_ge hz) hmon he hsq ha

lemma sharp_reducing_charged (hq : 10 ≤ q) (hs : 8 ≤ s) (hz : z ≤ s+3)
    (hw : 2*((s:ℝ)+5) ≤ q*(2*z+3)) (ht : 1 ≤ t) (hd : d ≤ t) :
    reduced_charged q t d s z + 25/18 * ((t.choose d:ℝ) * B t s) ≤
      alloc q (t+1+s) (t+1) d := by
  let M := 2*(s+2)*row (t+1) d s / (s+4)
  let N := cap t s z d
  have hm : M ≤ 2 * width t d s := saved_row ht hd s
  have hn : N * (3*(s+5)) ≤ (6*(s+3-z)+2) * (t.choose d * B t s) :=
    Nat.div_mul_le_self _ _
  have he := charged_balance (s:=s) (A:=(t.choose d:ℝ) * B t s) (N:=N) hq hs hz hw
    (by positivity) (by exact_mod_cast hn)
  have hf := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hm)
    (pow_nonneg (Real.sqrt_nonneg q) s)
  push_cast at hf
  rw [alloc_split (by linarith) ht]
  change M * Real.sqrt q^s + N * (q/(q-1)*Real.sqrt q^(s+1)) + _ ≤ _
  linarith only [he,hf]

theorem very_large {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}
    (hm : Middle (Fintype.card K) t s d)
    (hv : (Fintype.card K)^2*(s+2)/10 < t)
    (hg : g.Monic) (he : g.natDegree = t+1) (ha : IsCoprime a g) :
    |prog (t+1+s) d g a - mean (t+1+s) d g| ≤ alloc (Fintype.card K) (t+1+s) (t+1) d := by
  obtain ⟨h1,h2⟩ := Prices.far hm hv
  have hd := hm.deg
  have hq : (1:ℝ) ≤ Fintype.card K := by linarith [hm.big]
  have h := via_pairs hg ha (show d ≤ t+1+s by omega)
  rw [he,Nat.add_sub_cancel_left] at h
  rw [alloc_split (by positivity) hm.pos]
  refine h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (by positivity)
    (le_trans (pow_le_pow_right₀ hq (show max s (min d (t+1+s-d)) ≤ t-d+(s+1) by omega))
      ?_)) (by norm_num))
  rw [pow_add]
  exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (Real.one_le_sqrt.mpr hq)))

theorem sharp_remaining : sharp_Remaining K := by
  intro t s d g a hm hw hg he hsq ha
  by_cases hv : t ≤ (Fintype.card K)^2*(s+2)/10
  · obtain ⟨z,hz,hh,hg0,hc⟩ := Prices.price hm hw hv
    let p := ringChar K
    have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
    have hq : 10 ≤ Fintype.card K := by exact_mod_cast hm.big
    have hp := prog_uniform_charged (Fact.out : p.Prime).two_le hq hm.pos hm.deg hsq he ha s
      hm.two hz hh hc
    have hm' := Principal.mean_bound hg he hm.pos hm.deg (by omega) s
    refine (abs_sub _ _).trans ((add_le_add hp hm').trans ?_)
    exact sharp_reducing_charged hm.big (by omega) (by omega) (by exact_mod_cast hg0) hm.pos hm.deg
  exact very_large hm (lt_of_not_ge hv) hg he ha


end ActaSharp

namespace ActaZeroMark
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def lower (k : ℕ) (c : Fin k → F) : F[X] := ∑ i : Fin k, C (c i) * X ^ i.val

def poly (k : ℕ) (c : Fin k → F) : F[X] := X ^ k + lower k c

omit [Fintype F] [DecidableEq F] in
theorem lower_inj (k : ℕ) : Function.Injective (lower (F := F) k) := by
  intro a b h
  funext i
  have e := congrArg (fun p : F[X] => p.coeff i.val) h
  simpa only [lower, polyOfVec_coeff, i.isLt, dite_true] using e

theorem sum_mon (n : ℕ) (P : F[X] → Prop) [DecidablePred P] (z : F[X] → ℝ) :
    (∑ y ∈ (mon n).filter P, z y) =
      ∑ c : Fin n → F, if P (poly n c) then z (poly n c) else 0 := by
  rw [sum_filter, mon_eq F]
  apply sum_image
  intro a _ b _ e
  exact lower_inj n (add_left_cancel e)

theorem phi_eq {m : ℕ} {g : F[X]} (hg : g.Monic) (hd : g.natDegree = m) :
    phi g = ((univ : Finset (Fin m → F)).filter (fun r => IsCoprime (lower m r) g)).card := by
  have dg : g.degree = m := by rw [degree_eq_natDegree hg.ne_zero, hd]
  have e : unitsAt g = ((low m).filter (fun u => IsCoprime u g)).image (fun u => g+u) := by
    ext y
    rw [unitsAt, hd, mem_filter, mem_mon_iff, mem_image]
    constructor
    · rintro ⟨⟨hy,dy⟩,c⟩
      have ey : y.degree = m := by rw [degree_eq_natDegree hy.ne_zero, dy]
      refine ⟨y-g, mem_filter.mpr ⟨mem_low_iff_degree_lt.mpr ?_, ?_⟩, by abel⟩
      · exact (degree_sub_lt_left (ey.trans dg.symm) hy.ne_zero
          (hy.leadingCoeff.trans hg.leadingCoeff.symm)).trans_eq ey
      · simpa only [mul_neg_one, sub_eq_add_neg] using c.add_mul_left_left (-1)
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨hx,hc⟩ := mem_filter.mp hx
      have dx := (mem_low_iff_degree_lt.mp hx).trans_eq dg.symm
      refine ⟨⟨hg.add_of_left dx, (natDegree_add_eq_left_of_degree_lt dx).trans hd⟩, ?_⟩
      simpa only [mul_one, add_comm x g] using hc.add_mul_left_left 1
  rw [phi, e, card_image_of_injective _ (fun _ _ h => add_left_cancel h)]
  change (((univ : Finset (Fin m → F)).image (lower m)).filter _).card = _
  rw [filter_image, card_image_of_injective _ (lower_inj m)]

omit [Fintype F] [DecidableEq F] in
theorem sign_eq (y : F[X]) : mu y = (UniqueFactorizationMonoid.moebius y : ℝ) := by
  simp [mu, UniqueFactorizationMonoid.moebius, UniqueFactorizationMonoid.normalizedFactors]

theorem scale (q : ℝ) (hq : 0 ≤ q) (n : ℕ) :
    Real.sqrt (q ^ n) = q ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hq, mul_one_div]

end ActaZeroMark

namespace ActaSharp
open ActaZeroMark

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {g a : F[X]} {n m d : ℕ}

lemma landed (hm : 2 ≤ m) (hn : m ≤ n) (hd : d < m) (hg : g.Monic)
    (hs : Squarefree g) (he : g.natDegree = m) (ha : IsCoprime a g) :
    |prog n d g a - mean n d g| ≤
      2 * ((((∑ j ∈ range (d + 1), (-1 : ℤ) ^ (d-j) * m.choose j *
         (n-d+j+m-2).choose (2*m-2)) -
         (if d = m-1 then ((n-1).choose (m-1) : ℤ) else 0) : ℤ) : ℝ) +
         (((m-1).choose d * (n+m-2).choose (2*m-3) : ℕ) : ℝ) *
           Real.sqrt (Fintype.card F)) * (Fintype.card F : ℝ) ^ (((n-m : ℕ) : ℝ)/2) := by
  refine (sharp_complete_except sharp_remaining hm hn hd (mem_mon_iff.mpr ⟨hg,he⟩) hs ha).trans_eq ?_
  obtain _|t := m
  · omega
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hr : Real.sqrt ((Fintype.card F : ℝ)^s) = Real.sqrt (Fintype.card F)^s := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (by positivity)]
  rw [alloc_split (by positivity) (show 1 ≤ t by omega),
    width_formula (by omega) (by omega), Int.cast_natCast,
    Nat.add_sub_cancel_left, Nat.add_sub_cancel, Nat.cast_mul,
    show t+1+s+(t+1)-2=2*t+s by omega, show 2*(t+1)-3=2*t-1 by omega,
    Nat.choose_symm_of_eq_add (show 2*t+s=(2*t-1)+(s+1) by omega),
    ← scale _ (by positivity), hr, B, pow_succ]
  ring

lemma total_pair (hd : d ≤ n) (g : F[X]) :
    total n d g = ∑ t ∈ mon d, ∑ b ∈ mon (n-d), if IsCoprime (t*b) g then mu b else 0 := by
  unfold total G
  rw [sum_filter]
  have h (y : F[X]) :
      (if IsCoprime y g then ∑ t ∈ (mon d).filter (fun t => t ∣ y), mu (y/t) else 0) =
      ∑ t ∈ mon d, if t ∣ y then (if IsCoprime y g then mu (y/t) else 0) else 0 := by
    by_cases h : IsCoprime y g <;> simp [h,sum_filter]
  rw [sum_congr rfl (fun y _ => h y),sum_comm]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨hm,hd'⟩ := mem_mon_iff.mp ht
  rw [← sum_filter]
  symm
  refine sum_bij (fun b _ => t*b) ?_ ?_ ?_ ?_
  · intro b hb
    obtain ⟨hb,hbd⟩ := mem_mon_iff.mp hb
    rw [mem_filter,mem_mon_iff]
    refine ⟨⟨hm.mul hb,?_⟩,dvd_mul_right t b⟩
    rw [natDegree_mul hm.ne_zero hb.ne_zero,hd',hbd,Nat.add_sub_of_le hd]
  · exact fun _ _ _ _ he => mul_left_cancel₀ hm.ne_zero he
  · intro y hy
    rw [mem_filter,mem_mon_iff] at hy
    obtain ⟨⟨hy,hn⟩,b,rfl⟩ := hy
    have hb := hm.of_mul_monic_left hy
    rw [natDegree_mul hm.ne_zero hb.ne_zero,hd'] at hn
    exact ⟨b,mem_mon_iff.mpr ⟨hb,by omega⟩,rfl⟩
  · intro b _
    rw [mul_div_cancel_left₀ _ hm.ne_zero]

lemma mon_enumerate (n : ℕ) (f : F[X] → ℝ) :
    ∑ b ∈ mon n, f b = ∑ c : Fin n → F, f (poly n c) := by
  rw [mon_eq F]
  apply sum_image
  intro a _ b _ e
  exact lower_inj n (add_left_cancel e)

lemma by_fiber (hd : d ≤ n) (g a : F[X]) :
    prog n d g a = ∑ c : Fin (n-d) → F, ∑ b : Fin d → F,
      if g ∣ poly _ c * poly _ b - a then (UniqueFactorizationMonoid.moebius (poly _ c) : ℝ)
        else 0 := by
  rw [prog_pair hd,sum_comm,mon_enumerate]
  refine sum_congr rfl fun c _ => ?_
  rw [mon_enumerate]
  refine sum_congr rfl fun b _ => ?_
  rw [sign_eq,mul_comm]

lemma whole (hd : d ≤ n) (g : F[X]) :
    total n d g = (∑ c : Fin (n-d) → F, if IsCoprime (poly _ c) g then
      (UniqueFactorizationMonoid.moebius (poly _ c) : ℝ) else 0) *
      (((univ : Finset (Fin d → F)).filter (fun b => IsCoprime (poly _ b) g)).card : ℝ) := by
  rw [total_pair hd,mon_enumerate,mul_comm,← nsmul_eq_mul,← sum_const, sum_filter]
  refine sum_congr rfl fun b _ => ?_
  rw [mon_enumerate]
  by_cases h : IsCoprime (poly d b) g
  · simp only [IsCoprime.mul_left_iff,h,true_and,ite_true,sign_eq]
  simp [IsCoprime.mul_left_iff,h]

end ActaSharp

open ActaSharp ActaZeroMark in
theorem Conjectures.TwinPrimes.OddmarkPositiveMarkFiber : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let mu : Polynomial F → ℤ := fun f => UniqueFactorizationMonoid.moebius f
      ∀ (N m d : ℕ) (g a : Polynomial F),
        2 ≤ m → m < N → 0 < d → d < m →
        g.Monic → Squarefree g → g.natDegree = m → IsCoprime a g → a.natDegree < m →
        let phi : ℝ := ((Finset.univ : Finset (Fin m → F)).filter
          (fun r => IsCoprime (mkV m r) g)).card
        let atRes := ∑ C : Fin (N-d) → F, ∑ B : Fin d → F,
          if g ∣ mkM _ C * mkM _ B - a then (mu (mkM _ C) : ℝ) else 0
        let totCop := (∑ C : Fin (N-d) → F, if IsCoprime (mkM _ C) g then (mu (mkM _ C) : ℝ) else 0) *
          (((Finset.univ : Finset (Fin d → F)).filter (fun B => IsCoprime (mkM _ B) g)).card : ℝ)
        let C1 : ℝ := ((∑ j ∈ Finset.range (d + 1),
            (-1 : ℤ) ^ (d - j) * m.choose j * (N - d + j + m - 2).choose (2 * m - 2)) -
          (if d = m - 1 then ((N - 1).choose (m - 1) : ℤ) else 0) : ℤ)
        let C2 : ℝ := (((m - 1).choose d * (N + m - 2).choose (2 * m - 3) : ℕ) : ℝ)
        |atRes - totCop / phi| ≤
          2 * (C1 + C2 * Real.sqrt q) * q ^ (((N - m : ℕ) : ℝ) / 2)) := by
  classical
  intro F _ _ _
  dsimp only
  intro n m d g a hm hn _ hd hg hs he ha _
  have h := landed hm hn.le hd hg hs he ha
  have hd' : d ≤ n := by omega
  rw [by_fiber hd',mean,whole hd',phi_eq hg he] at h
  exact h
