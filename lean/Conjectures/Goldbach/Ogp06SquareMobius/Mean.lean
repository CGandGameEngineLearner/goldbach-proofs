import Conjectures.Goldbach.Ogp06SquareMobius.Fourier

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Mean.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-!
SPDX-License-Identifier: Apache-2.0
The dyadic summation and truncation arguments here adapt the Goldbach-Proofs
contributors' Anon06Mobius.Transfer and Anon06Mobius.Mean to arbitrary weight.
-/
noncomputable section
open Finset Filter
open scoped Real
namespace OGP

def Upper (W : ℕ → ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ X : ℕ, ∑ n ∈ Ioc 0 X, W n ≤ B * X

def RawLower (W : ℕ → ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ X : ℕ, D * X ≤ ∑ n ∈ Icc 1 X, W n

def Lower (W : ℕ → ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    D * Real.log X ≤ ∑ n ∈ Icc 1 X, W n / n

def LineLower (k : ℕ) (a : ℕ → ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ, ∀ hy : 0 < y, y ≤ 1 → c / y^k ≤ E a y hy

variable {N k : ℕ} {a : ℕ → ℂ}

namespace Wave
lemma rawBound (f : Wave N k a) : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ,
    ∑ n ∈ Ioc 0 X, ‖a n‖^2 ≤ C * (X:ℝ)^k := by
  obtain ⟨B,hB,h⟩ := f.int_upper
  refine ⟨B / Real.exp (-(4 * π)), by positivity, fun X => ?_⟩
  rcases X.eq_zero_or_pos with rfl|hx
  · simp [ show k ≠ 0 from by have := f.weight; omega]
  have xp : 0 < (X:ℝ) := by positivity
  let y := (X:ℝ)⁻¹
  have hy : 0 < y := by unfold y; positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _), sum_mul]
  refine le_trans (b := ∑ n ∈ Ioc 0 X, ‖a n‖ ^ 2 * Real.exp (-(4 * π * n * y))) ?_ (le_trans (b := E a y hy) ?_ ((h y hy).trans_eq (by simp [y])))
  · refine sum_le_sum (g := fun n => ‖a n‖^2 * Real.exp (-(4 * π * n * y))) ?_
    intro n hn
    have hnx : (n:ℝ) ≤ X := by exact_mod_cast (mem_Ioc.mp hn).2
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (sq_nonneg _)
    unfold y
    rw [← div_eq_mul_inv, div_le_iff₀ xp]
    exact mul_le_mul_of_nonneg_left hnx (by positivity)
  · rw [← (f.parseval y hy).tsum_eq]
    exact (f.parseval y hy).summable.sum_le_tsum (Ioc 0 X) (fun _ _ => by positivity)

lemma mean (f : Wave N k a) : Upper (wt k a) := by
  obtain ⟨C,hC,h⟩ := f.rawBound
  let D := C * 2^(k-1)
  have hd : 0 < D := by unfold D; positivity
  refine ⟨2 * D, by positivity, ?_⟩
  intro X
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    rcases X.eq_zero_or_pos with rfl | hX
    · simp
    have xp : 0 < (X:ℝ) := by exact_mod_cast hX
    have lower : (↑(X/2:ℕ) : ℝ)*2 ≤ X := by exact_mod_cast Nat.div_mul_le_self X 2
    have hi : ∑ n ∈ Ioc (X/2) X, wt k a n ≤ D * X := by
      calc
        _ ≤ ∑ n ∈ Ioc (X/2) X, ‖a n‖^2 / ((X:ℝ)/2)^(k-1) := by
          refine sum_le_sum fun n hn => ?_
          rw [wt_eq f.weight]
          have hn' := (mem_Ioc.mp hn).1
          have hn2 : (X:ℝ) ≤ n * 2 := by exact_mod_cast (show X ≤ n*2 by omega)
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (pow_le_pow_left₀ (by positivity) (by linarith) _)
        _ ≤ C * (X:ℝ)^k / ((X:ℝ)/2)^(k-1) := by
          rw [← sum_div]
          apply div_le_div_of_nonneg_right _ (by positivity)
          refine le_trans ?_ (h X)
          exact sum_le_sum_of_subset_of_nonneg
            (fun n hn => mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1,
              (mem_Ioc.mp hn).2⟩) (fun _ _ _ => sq_nonneg _)
        _ = D * X := by
          have hk : 1 ≤ k := le_trans (by decide) f.weight
          rw [show (X:ℝ)^k = (X:ℝ)^(k-1) * X by rw [← pow_succ, Nat.sub_add_cancel hk], div_pow]
          unfold D
          field_simp
    rw [← sum_Ioc_consecutive (wt k a) (Nat.zero_le (X/2)) (Nat.div_le_self X 2)]
    have lo := ih (X/2) (by omega)
    linarith only [lo, hi, mul_le_mul_of_nonneg_left lower hd.le]

lemma weighted_bound (f : Wave N k a) (y : ℝ) (hy : 0 < y) (N : ℕ) :
    E a y hy ≤ (∑ n ∈ Icc 1 N, ‖a n‖^2) +
      Real.exp (-(2*π*N*y)) * E a (y/2) (by positivity) := by
  let t := fun n : ℕ => if n ∈ Icc 1 N then ‖a n‖^2 else 0
  have hf : HasSum t (∑ n ∈ Icc 1 N, ‖a n‖^2) := by
    have h : HasSum t (∑ n ∈ Icc 1 N, t n) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => ite_eq_right hn)
    exact (sum_congr rfl (fun n hn => show t n = ‖a n‖^2 from ite_eq_left hn)) ▸ h
  refine hasSum_le ?_ (f.parseval y hy) (hf.add ((f.parseval (y/2) (by positivity)).mul_left _))
  intro n
  have hu : 0 ≤ ‖a n‖^2 := sq_nonneg _
  by_cases hn : n ∈ Icc 1 N
  · simp only [t,ite_eq_left hn]
    refine le_trans (mul_le_of_le_one_right hu (Real.exp_le_one_iff.mpr (by
      exact neg_nonpos.mpr (by positivity)))) ?_
    exact le_add_of_nonneg_right (by positivity)
  · simp only [t,ite_eq_right hn, zero_add]
    rcases n.eq_zero_or_pos with rfl|hpos
    · simp [f.zero]
    have hN : (N:ℝ) ≤ n := by simp only [mem_Icc] at hn; exact_mod_cast (by omega : N ≤ n)
    rw [mul_left_comm (Real.exp _),← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ π * y)])) hu

lemma partial_lower (f : Wave N k a) (hl : LineLower k a) : ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
    D * (N:ℝ)^k ≤ ∑ n ∈ Icc 1 N, ‖a n‖^2 := by
  obtain ⟨c,hc,h⟩ := hl
  obtain ⟨B,hB,hb⟩ := f.int_upper
  let A := 1 + B * (2^k*2) / c
  have hx : 0 < B*(2^k*2)/c := by positivity
  have ha : 0 < A := by unfold A; linarith
  have he : Real.exp (-(2*π*A)) * (B * 2^k) ≤ c/2 := by
    rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    have hp := Real.add_one_le_exp (2*π*A)
    have h1 : A ≤ Real.exp (2*π*A) := by nlinarith only [hp,ha,Real.pi_gt_three]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (by positivity))
    unfold A
    field_simp
    linarith
  refine ⟨c / (2*A^k),by positivity,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop A] with N hn
  have hn' : 0 < (N:ℝ) := ha.trans_le hn
  let y := A / N
  have hy : 0 < y := div_pos ha hn'
  have hlo : c / y^k ≤ E a y hy := h _ hy ((div_le_one hn').mpr hn)
  have hmain := f.weighted_bound y hy N
  have htail : Real.exp (-(2*π*N*y)) * E a (y/2) (by positivity) ≤ (c/2)/y^k := by
    rw [show 2*π*N*y = 2*π*A by unfold y; field_simp]
    refine (mul_le_mul_of_nonneg_left (hb _ (by positivity : 0 < y/2)) (Real.exp_pos _).le).trans ?_
    rw [show B / (y/2)^k = B * 2^k / y^k by rw [div_pow]; field_simp,← mul_div_assoc]
    exact div_le_div_of_nonneg_right he (by positivity)
  rw [show c/(2*A^k)*(N:ℝ)^k = (c/2)/y^k by unfold y; rw [div_pow]; field_simp]
  rw [show c/2/y^k = c/y^k / 2 by ring] at htail ⊢
  linarith only [hlo,hmain,htail]

lemma rawLower (f : Wave N k a) (hl : LineLower k a) : RawLower (wt k a) := by
  obtain ⟨c,hc,h⟩ := f.partial_lower hl
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  refine ⟨min c (1/((K:ℝ)+1)), by positivity, fun X => ?_⟩
  rcases X.eq_zero_or_pos with rfl|hx
  · simp
  have hxp : 0 < (X:ℝ) := by positivity
  rcases le_or_gt K X with hle|hlt
  · refine le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hxp.le) ?_
    have hk : 1 ≤ k := le_trans (by decide) f.weight
    calc
      _ = c * (X:ℝ)^k / (X:ℝ)^(k-1) := by
        rw [show (X:ℝ)^k = (X:ℝ)^(k-1) * X by rw [← pow_succ, Nat.sub_add_cancel hk]]
        field_simp
      _ ≤ (∑ n ∈ Icc 1 X, ‖a n‖^2) / (X:ℝ)^(k-1) :=
        div_le_div_of_nonneg_right (hK X hle) (by positivity)
      _ ≤ _ := by
        rw [sum_div]
        refine sum_le_sum fun n hn => ?_
        rw [wt_eq f.weight]
        obtain ⟨hn,hnx⟩ := mem_Icc.mp hn
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hnx) _)
  have hone : wt k a 1 = 1 := by simp [wt,normalized,f.one]
  have g := single_le_sum (f := wt k a) (fun n _ => wt_nonneg _)
    (mem_Icc.mpr (show 1 ≤ 1 ∧ 1 ≤ X from ⟨le_rfl,hx⟩))
  rw [hone] at g
  refine le_trans ?_ g
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hxp.le).trans ?_
  rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one]
  exact_mod_cast (by omega : X ≤ K+1)

end Wave

theorem RawLower.harmonic {W : ℕ → ℝ} (hl : RawLower W) (hnn : ∀ n, 0 ≤ W n) : Lower W := by
  obtain ⟨D,hD,hd⟩ := hl
  let s (N : ℕ) := ∑ n ∈ Icc 1 N, W n
  have main (N : ℕ) :
      D/2 * Real.log (N+1:ℝ) + s N / (N+1:ℝ) ≤ ∑ n ∈ Icc 1 N, W n / n := by
    induction N with
    | zero => simp [s]
    | succ N ih =>
      have hi : Icc 1 (N+1) = insert (N+1) (Icc 1 N) := by ext; simp; omega
      have he : N+1 ∉ Icc 1 N := by simp
      have hs : s (N+1) = W (N+1) + s N := by unfold s; rw [hi,sum_insert he]
      rw [hi,sum_insert he,Nat.cast_succ]
      let x := (N:ℝ)+1
      have hx : 1 ≤ x := by unfold x; simp
      have hx0 : 0 < x := by linarith
      have hx1 : 0 < x+1 := by linarith
      have hlog : Real.log (x+1) - Real.log x ≤ 1/x := by
        rw [← Real.log_div hx1.ne' hx0.ne']
        refine (Real.log_le_sub_one_of_pos (div_pos hx1 hx0)).trans_eq ?_
        field_simp
        ring
      have hlow : D ≤ s (N+1)/x := by
        rw [le_div_iff₀ (by positivity)]
        simpa only [Nat.cast_succ] using hd (N+1)
      have hnn : 0 ≤ s (N+1)/x := hD.le.trans hlow
      have hq : x/(x+1) ≤ 1 := (div_le_one hx1).mpr (by linarith)
      have hr : s (N+1)/(x+1) ≤ s (N+1)/x * (x/(x+1)) := by
        exact le_of_eq (by field_simp)
      have hdiff : D/2 * (Real.log (x+1) - Real.log x) ≤ s (N+1)/x * (1-x/(x+1)) := by
        refine (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ D/2)).trans ?_
        rw [show D/2*(1/x) = D*(1/(2*x)) by ring]
        refine mul_le_mul hlow ?_ (by positivity) hnn
        field_simp
        linarith
      have hstep : D/2 * (Real.log (x+1) - Real.log x) + s (N+1)/(x+1) ≤ s (N+1)/x := by
        linarith only [hr,hdiff]
      rw [hs] at hstep
      rw [add_div (W (N+1)) (s N) (x)] at hstep
      unfold x at hstep
      rw [hs]
      linarith only [ih,hstep]
  refine ⟨D/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hn
  have hs : 0 ≤ s N := sum_nonneg fun n _ => hnn n
  refine le_trans ?_ (main N)
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr hn) (by linarith)) (by positivity))
    (by positivity)

end OGP
