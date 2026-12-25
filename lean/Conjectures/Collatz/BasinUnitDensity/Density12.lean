import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
import Conjectures.Collatz.BasinUnitDensity.Density11

/- Copyright 2026 Lech Mazur, licensed under Apache-2.0.
Adapted for version 4.36. Imports, grouping and proofs have changed.
See Density01 for the source, license and attribution notices. -/

-- Upstream module Erdos1135.Tao.Probability.HoldExpWeight
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable def taoSection7PreHoldExpWeight
    (k1 k2 : ℝ) (pre : List ℕ) : ℝ :=
  Real.exp (((pre.length + 1 : ℕ) : ℝ) * k1 +
    ((pre.sum + 3 : ℕ) : ℝ) * k2)

noncomputable def taoSection7PascalPrimeStepExpWeight
    (k1 k2 : ℝ) (b : ℕ) : ℝ :=
  Real.exp (k1 + (b : ℝ) * k2)

noncomputable def taoSection7PascalPrimeWeightedPathMass
    (k1 k2 : ℝ) (pre : List ℕ) : ℝ :=
  (pre.map fun b =>
    taoSection7PascalPrimeSourceMass b *
      taoSection7PascalPrimeStepExpWeight k1 k2 b).prod

theorem taoSection7PascalPrimeWeightedPathMass_nil
    (k1 k2 : ℝ) :
    taoSection7PascalPrimeWeightedPathMass k1 k2 [] = 1 := by
  simp [taoSection7PascalPrimeWeightedPathMass]

theorem taoSection7PascalPrimeWeightedPathMass_cons
    (k1 k2 : ℝ) (b : ℕ) (pre : List ℕ) :
    taoSection7PascalPrimeWeightedPathMass k1 k2 (b :: pre) =
      taoSection7PascalPrimeSourceMass b *
        taoSection7PascalPrimeStepExpWeight k1 k2 b *
          taoSection7PascalPrimeWeightedPathMass k1 k2 pre := by
  simp [taoSection7PascalPrimeWeightedPathMass, mul_assoc]

theorem taoSection7PascalPrimeSourceMass_nonneg (b : ℕ) :
    0 ≤ taoSection7PascalPrimeSourceMass b := by
  unfold taoSection7PascalPrimeSourceMass
  split_ifs
  · norm_num
  · exact mul_nonneg (by norm_num) (by
      unfold pascalGeom2PairMass
      exact Finset.sum_nonneg (by
        intro a _ha
        positivity))

theorem taoSection7PascalPrimeStepExpWeight_nonneg
    (k1 k2 : ℝ) (b : ℕ) :
    0 ≤ taoSection7PascalPrimeStepExpWeight k1 k2 b := by
  unfold taoSection7PascalPrimeStepExpWeight
  exact Real.exp_nonneg _

theorem taoSection7_tsum_nat_list_eq_tsum_cons_of_nil_zero
    {f : List ℕ → ℝ} (h0 : f [] = 0) :
    (∑' xs : List ℕ, f xs) =
      ∑' x : ℕ × List ℕ, f (x.1 :: x.2) := by
  classical
  let g : ℕ × List ℕ → List ℕ := fun x => x.1 :: x.2
  have hg : Function.Injective g := by
    intro x y hxy
    cases x with
    | mk xh xt =>
        cases y with
        | mk yh yt =>
            simp [g] at hxy ⊢
            exact hxy
  have hsupp : Function.support f ⊆ Set.range g := by
    intro hs hhs
    cases hs with
    | nil =>
        exfalso
        exact hhs h0
    | cons h hs =>
        exact ⟨(h, hs), rfl⟩
  exact (hg.tsum_eq (f := f) hsupp).symm

theorem taoSection7_summable_nat_list_of_summable_cons
    {f : List ℕ → ℝ}
    (h0 : f [] = 0)
    (hcons : Summable fun x : ℕ × List ℕ => f (x.1 :: x.2)) :
    Summable f := by
  classical
  let g : ℕ × List ℕ → List ℕ := fun x => x.1 :: x.2
  have hg : Function.Injective g := by
    intro x y hxy
    cases x with
    | mk xh xt =>
        cases y with
        | mk yh yt =>
            simp [g] at hxy ⊢
            exact hxy
  have hzero : ∀ xs ∉ Set.range g, f xs = 0 := by
    intro xs hxs
    cases xs with
    | nil => exact h0
    | cons b bs =>
        exfalso
        exact hxs ⟨(b, bs), rfl⟩
  exact (hg.summable_iff (f := f) hzero).mp hcons

theorem taoSection7_list_prod_nonneg_of_nonneg
    {f : ℕ → ℝ} (hf0 : ∀ b, 0 ≤ f b) :
    ∀ xs : List ℕ, 0 ≤ (xs.map f).prod
  | [] => by simp
  | b :: xs => by
      simp [mul_nonneg (hf0 b)
        (taoSection7_list_prod_nonneg_of_nonneg hf0 xs)]

noncomputable def taoSection7ListProductLengthTerm
    (f : ℕ → ℝ) (m : ℕ) (xs : List ℕ) : ℝ :=
  if xs.length = m then (xs.map f).prod else 0

theorem taoSection7ListProductLengthTerm_nonneg
    {f : ℕ → ℝ} (hf0 : ∀ b, 0 ≤ f b) (m : ℕ) :
    ∀ xs : List ℕ, 0 ≤ taoSection7ListProductLengthTerm f m xs := by
  intro xs
  unfold taoSection7ListProductLengthTerm
  split_ifs
  · exact taoSection7_list_prod_nonneg_of_nonneg hf0 xs
  · simp

theorem taoSection7ListProductLengthTerm_zero_of_length_ne
    {f : ℕ → ℝ} {m : ℕ} {xs : List ℕ}
    (h : xs.length ≠ m) :
    taoSection7ListProductLengthTerm f m xs = 0 := by
  simp [taoSection7ListProductLengthTerm, h]

theorem taoSection7ListProductLengthTerm_cons
    {f : ℕ → ℝ} (m b : ℕ) (xs : List ℕ) :
    taoSection7ListProductLengthTerm f (m + 1) (b :: xs) =
      f b * taoSection7ListProductLengthTerm f m xs := by
  unfold taoSection7ListProductLengthTerm
  by_cases h : xs.length = m
  · have hsucc : (b :: xs).length = m + 1 := by simp [h]
    simp [h, hsucc]
  · have hsucc : (b :: xs).length ≠ m + 1 := by
      intro hs
      exact h (Nat.succ.inj hs)
    simp [h]

theorem summable_taoSection7ListProductLengthTerm
    {f : ℕ → ℝ} (hf : Summable f) (hf0 : ∀ b, 0 ≤ f b) :
    ∀ m : ℕ, Summable (taoSection7ListProductLengthTerm f m) := by
  intro m
  induction m with
  | zero =>
      refine summable_of_hasFiniteSupport ?_
      refine (Set.finite_singleton ([] : List ℕ)).subset ?_
      intro xs hxs
      have hlen : xs.length = 0 := by
        by_contra hlen
        exact hxs
          (taoSection7ListProductLengthTerm_zero_of_length_ne
            (f := f) (m := 0) hlen)
      cases xs with
      | nil => simp
      | cons b bs => simp at hlen
  | succ m ih =>
      have hg : Summable (taoSection7ListProductLengthTerm f m) := ih
      have hprod : Summable fun x : ℕ × List ℕ =>
          f x.1 * taoSection7ListProductLengthTerm f m x.2 :=
        Summable.mul_of_nonneg hf hg hf0
          (taoSection7ListProductLengthTerm_nonneg hf0 m)
      refine taoSection7_summable_nat_list_of_summable_cons ?_ ?_
      · simp [taoSection7ListProductLengthTerm]
      · refine hprod.congr ?_
        intro x
        rw [taoSection7ListProductLengthTerm_cons]

theorem tsum_taoSection7ListProductLengthTerm_eq_tsum_pow
    {f : ℕ → ℝ} (hf : Summable f) (hf0 : ∀ b, 0 ≤ f b) :
    ∀ m : ℕ,
      (∑' xs : List ℕ, taoSection7ListProductLengthTerm f m xs) =
        (∑' b : ℕ, f b) ^ m := by
  intro m
  induction m with
  | zero =>
      rw [tsum_eq_single ([] : List ℕ)]
      · simp [taoSection7ListProductLengthTerm]
      · intro xs hxs
        have hlen : xs.length ≠ 0 := by
          intro hzero
          cases xs with
          | nil => exact hxs rfl
          | cons b bs => simp at hzero
        exact taoSection7ListProductLengthTerm_zero_of_length_ne
          (f := f) (m := 0) hlen
  | succ m ih =>
      have hg : Summable (taoSection7ListProductLengthTerm f m) :=
        summable_taoSection7ListProductLengthTerm hf hf0 m
      have hprod : Summable fun x : ℕ × List ℕ =>
          f x.1 * taoSection7ListProductLengthTerm f m x.2 :=
        Summable.mul_of_nonneg hf hg hf0
          (taoSection7ListProductLengthTerm_nonneg hf0 m)
      calc
        (∑' xs : List ℕ, taoSection7ListProductLengthTerm f (m + 1) xs)
            =
          ∑' x : ℕ × List ℕ,
            taoSection7ListProductLengthTerm f (m + 1) (x.1 :: x.2) := by
              apply taoSection7_tsum_nat_list_eq_tsum_cons_of_nil_zero
              simp [taoSection7ListProductLengthTerm]
        _ =
          ∑' x : ℕ × List ℕ,
            f x.1 * taoSection7ListProductLengthTerm f m x.2 := by
              apply tsum_congr
              intro x
              rw [taoSection7ListProductLengthTerm_cons]
        _ =
          (∑' b : ℕ, f b) *
            (∑' xs : List ℕ, taoSection7ListProductLengthTerm f m xs) := by
              exact (hf.tsum_mul_tsum hg hprod).symm
        _ = (∑' b : ℕ, f b) ^ (m + 1) := by
              rw [ih]
              ring

theorem taoSection7PreHoldExpWeight_nil (k1 k2 : ℝ) :
    taoSection7PreHoldExpWeight k1 k2 [] =
      Real.exp (k1 + 3 * k2) := by
  simp [taoSection7PreHoldExpWeight]

theorem taoSection7PreHoldExpWeight_cons
    (k1 k2 : ℝ) (b : ℕ) (pre : List ℕ) :
    taoSection7PreHoldExpWeight k1 k2 (b :: pre) =
      taoSection7PascalPrimeStepExpWeight k1 k2 b *
        taoSection7PreHoldExpWeight k1 k2 pre := by
  rw [taoSection7PreHoldExpWeight, taoSection7PascalPrimeStepExpWeight,
    taoSection7PreHoldExpWeight, ← Real.exp_add]
  congr 1
  simp
  ring

theorem taoSection7PascalPrimeSourcePathMass_mul_preHoldExpWeight_eq_exp_mul_weightedPathMass
    (alpha : ℝ) :
    ∀ pre : List ℕ,
      taoSection7PascalPrimeSourcePathMass pre *
        taoSection7PreHoldExpWeight alpha alpha pre =
      Real.exp (4 * alpha) *
        taoSection7PascalPrimeWeightedPathMass alpha alpha pre
  | [] => by
      rw [taoSection7PreHoldExpWeight_nil,
        taoSection7PascalPrimeWeightedPathMass_nil]
      simp [taoSection7PascalPrimeSourcePathMass]
      rw [show alpha + 3 * alpha = 4 * alpha by ring]
  | b :: pre => by
      have ih :=
        taoSection7PascalPrimeSourcePathMass_mul_preHoldExpWeight_eq_exp_mul_weightedPathMass
          alpha pre
      rw [taoSection7PreHoldExpWeight_cons]
      rw [taoSection7PascalPrimeWeightedPathMass_cons]
      simp [taoSection7PascalPrimeSourcePathMass] at ih ⊢
      calc
        taoSection7PascalPrimeSourceMass b *
              (List.map taoSection7PascalPrimeSourceMass pre).prod *
              (taoSection7PascalPrimeStepExpWeight alpha alpha b *
                taoSection7PreHoldExpWeight alpha alpha pre)
            = taoSection7PascalPrimeSourceMass b *
                taoSection7PascalPrimeStepExpWeight alpha alpha b *
                  ((List.map taoSection7PascalPrimeSourceMass pre).prod *
                    taoSection7PreHoldExpWeight alpha alpha pre) := by
                ring
        _ = taoSection7PascalPrimeSourceMass b *
                taoSection7PascalPrimeStepExpWeight alpha alpha b *
                  (Real.exp (4 * alpha) *
                    taoSection7PascalPrimeWeightedPathMass alpha alpha pre) := by
                rw [ih]
        _ = Real.exp (4 * alpha) *
              (taoSection7PascalPrimeSourceMass b *
                taoSection7PascalPrimeStepExpWeight alpha alpha b *
                  taoSection7PascalPrimeWeightedPathMass alpha alpha pre) := by
                ring

noncomputable def taoSection7PascalPrimeStepMoment (alpha : ℝ) : ℝ :=
  ∑' b : ℕ,
    taoSection7PascalPrimeSourceMass b *
      taoSection7PascalPrimeStepExpWeight alpha alpha b

theorem summable_taoSection7PascalPrimeWeightedPathMass_length
    {alpha : ℝ}
    (hs : Summable fun b : ℕ =>
      taoSection7PascalPrimeSourceMass b *
        taoSection7PascalPrimeStepExpWeight alpha alpha b)
    (m : ℕ) :
    Summable fun pre : List ℕ =>
      if pre.length = m then
        taoSection7PascalPrimeWeightedPathMass alpha alpha pre
      else 0 := by
  have hnonneg : ∀ b : ℕ,
      0 ≤ taoSection7PascalPrimeSourceMass b *
        taoSection7PascalPrimeStepExpWeight alpha alpha b := by
    intro b
    exact mul_nonneg (taoSection7PascalPrimeSourceMass_nonneg b)
      (taoSection7PascalPrimeStepExpWeight_nonneg alpha alpha b)
  change Summable (taoSection7ListProductLengthTerm
    (fun b : ℕ => taoSection7PascalPrimeSourceMass b *
      taoSection7PascalPrimeStepExpWeight alpha alpha b) m)
  exact summable_taoSection7ListProductLengthTerm hs hnonneg m

theorem tsum_taoSection7PascalPrimeWeightedPathMass_length_eq_stepMoment_pow
    {alpha : ℝ}
    (hs : Summable fun b : ℕ =>
      taoSection7PascalPrimeSourceMass b *
        taoSection7PascalPrimeStepExpWeight alpha alpha b)
    (m : ℕ) :
    (∑' pre : List ℕ,
      if pre.length = m then
        taoSection7PascalPrimeWeightedPathMass alpha alpha pre
      else 0) =
    (taoSection7PascalPrimeStepMoment alpha) ^ m := by
  have hnonneg : ∀ b : ℕ,
      0 ≤ taoSection7PascalPrimeSourceMass b *
        taoSection7PascalPrimeStepExpWeight alpha alpha b := by
    intro b
    exact mul_nonneg (taoSection7PascalPrimeSourceMass_nonneg b)
      (taoSection7PascalPrimeStepExpWeight_nonneg alpha alpha b)
  change (∑' pre : List ℕ, taoSection7ListProductLengthTerm
    (fun b : ℕ => taoSection7PascalPrimeSourceMass b *
      taoSection7PascalPrimeStepExpWeight alpha alpha b) m pre) =
    (taoSection7PascalPrimeStepMoment alpha) ^ m
  simpa [taoSection7PascalPrimeStepMoment] using
    tsum_taoSection7ListProductLengthTerm_eq_tsum_pow hs hnonneg m

theorem tsum_taoSection7PascalPrimeSourceListPMF_preHoldExpWeight_eq_exp_mul_stepMoment_pow
    {alpha : ℝ}
    (hs : Summable fun b : ℕ =>
      taoSection7PascalPrimeSourceMass b *
        taoSection7PascalPrimeStepExpWeight alpha alpha b)
    (m : ℕ) :
    (∑' pre : List ℕ,
      (taoSection7PascalPrimeSourceListPMF m pre).toReal *
        taoSection7PreHoldExpWeight alpha alpha pre) =
      Real.exp (4 * alpha) *
        (taoSection7PascalPrimeStepMoment alpha) ^ m := by
  calc
    (∑' pre : List ℕ,
      (taoSection7PascalPrimeSourceListPMF m pre).toReal *
        taoSection7PreHoldExpWeight alpha alpha pre)
        =
      ∑' pre : List ℕ,
        if pre.length = m then
          taoSection7PascalPrimeSourcePathMass pre *
            taoSection7PreHoldExpWeight alpha alpha pre
        else 0 := by
          apply tsum_congr
          intro pre
          by_cases hlen : pre.length = m
          · have hpmf :
                (taoSection7PascalPrimeSourceListPMF m pre).toReal =
                  taoSection7PascalPrimeSourcePathMass pre := by
              rw [← hlen]
              exact
                taoSection7PascalPrimeSourceListPMF_apply_length_toReal_eq_sourcePathMass
                  pre
            simp [hlen, hpmf]
          · have hpmf :
                (taoSection7PascalPrimeSourceListPMF m pre).toReal = 0 := by
              rw [taoSection7PascalPrimeSourceListPMF_apply_eq_zero_of_length_ne
                m pre hlen]
              simp
            simp [hlen, hpmf]
    _ =
      ∑' pre : List ℕ,
        if pre.length = m then
          Real.exp (4 * alpha) *
            taoSection7PascalPrimeWeightedPathMass alpha alpha pre
        else 0 := by
          apply tsum_congr
          intro pre
          by_cases hlen : pre.length = m
          · rw [ite_eq_left hlen]
            rw [ite_eq_left hlen]
            rw [taoSection7PascalPrimeSourcePathMass_mul_preHoldExpWeight_eq_exp_mul_weightedPathMass]
          · simp [hlen]
    _ =
      Real.exp (4 * alpha) *
        (∑' pre : List ℕ,
          if pre.length = m then
            taoSection7PascalPrimeWeightedPathMass alpha alpha pre
          else 0) := by
          rw [← tsum_mul_left]
          apply tsum_congr
          intro pre
          by_cases hlen : pre.length = m
          · simp [hlen]
          · simp [hlen]
    _ =
      Real.exp (4 * alpha) *
        (taoSection7PascalPrimeStepMoment alpha) ^ m := by
          rw [tsum_taoSection7PascalPrimeWeightedPathMass_length_eq_stepMoment_pow
            hs m]

theorem taoSection7PascalPrimeStepExpWeight_log_21_div_20
    (b : ℕ) :
    taoSection7PascalPrimeStepExpWeight
        (Real.log (21 / 20 : ℝ)) (Real.log (21 / 20 : ℝ)) b =
      (21 / 20 : ℝ) ^ (b + 1) := by
  unfold taoSection7PascalPrimeStepExpWeight
  rw [show Real.log (21 / 20 : ℝ) + (b : ℝ) * Real.log (21 / 20 : ℝ) =
      ((b + 1 : ℕ) : ℝ) * Real.log (21 / 20 : ℝ) by
    norm_num
    ring]
  rw [Real.exp_nat_mul]
  rw [Real.exp_log]
  norm_num

theorem summable_taoSection7PascalPrimeStepMoment_log_21_div_20 :
    Summable fun b : ℕ =>
      taoSection7PascalPrimeSourceMass b *
        taoSection7PascalPrimeStepExpWeight
          (Real.log (21 / 20 : ℝ)) (Real.log (21 / 20 : ℝ)) b := by
  refine
    (summable_taoSection7PascalPrimeSourceMass_pow_21_div_20.mul_right
      (21 / 20 : ℝ)).congr ?_
  intro b
  rw [taoSection7PascalPrimeStepExpWeight_log_21_div_20]
  rw [show (21 / 20 : ℝ) ^ (b + 1) =
      (21 / 20 : ℝ) ^ b * (21 / 20 : ℝ) by rw [pow_succ]]
  ring

theorem taoSection7PascalPrimeStepMoment_log_21_div_20_eq :
    taoSection7PascalPrimeStepMoment (Real.log (21 / 20 : ℝ)) =
      75381453 / 57760000 := by
  unfold taoSection7PascalPrimeStepMoment
  calc
    (∑' b : ℕ,
      taoSection7PascalPrimeSourceMass b *
        taoSection7PascalPrimeStepExpWeight
          (Real.log (21 / 20 : ℝ)) (Real.log (21 / 20 : ℝ)) b)
        = ∑' b : ℕ,
            (taoSection7PascalPrimeSourceMass b * (21 / 20 : ℝ) ^ b) *
              (21 / 20 : ℝ) := by
          apply tsum_congr
          intro b
          rw [taoSection7PascalPrimeStepExpWeight_log_21_div_20]
          rw [show (21 / 20 : ℝ) ^ (b + 1) =
              (21 / 20 : ℝ) ^ b * (21 / 20 : ℝ) by rw [pow_succ]]
          ring
    _ = (∑' b : ℕ,
          taoSection7PascalPrimeSourceMass b * (21 / 20 : ℝ) ^ b) *
          (21 / 20 : ℝ) := by
          rw [tsum_mul_right]
    _ = 75381453 / 57760000 := by
          rw [tsum_taoSection7PascalPrimeSourceMass_pow_21_div_20]
          norm_num

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma77TerminalHoldMoment
section
namespace Erdos1135

namespace Tao

namespace TaoSection7Lemma77

theorem lemma77TerminalHoldExpWeight_pointOfPrefix_eq_preHoldExpWeight
    (alpha : ℝ) (pre : List ℕ) :
    lemma77TerminalHoldExpWeight alpha
        (taoSection7HoldPointOfPrefix pre.length pre) =
      taoSection7PreHoldExpWeight alpha alpha pre := by
  unfold lemma77TerminalHoldExpWeight taoSection7PreHoldExpWeight
  simp [taoSection7HoldPointOfPrefix, taoSection7HoldTerminalSum]
  have hsum :
      (List.map (Int.cast ∘ Nat.cast) pre).sum =
        (List.map Nat.cast pre : List ℝ).sum := by
    induction pre with
    | nil => simp
    | cons b bs ih => simp [ih]
  rw [hsum]
  ring_nf

theorem taoSection7SourceListPMF_mul_terminalHoldExpWeight_eq_preHoldExpWeight
    (alpha : ℝ) (m : ℕ) (pre : List ℕ) :
    (taoSection7PascalPrimeSourceListPMF m pre).toReal *
        lemma77TerminalHoldExpWeight alpha
          (taoSection7HoldPointOfPrefix m pre) =
      (taoSection7PascalPrimeSourceListPMF m pre).toReal *
        taoSection7PreHoldExpWeight alpha alpha pre := by
  by_cases hlen : pre.length = m
  · have hm : m = pre.length := hlen.symm
    subst hm
    rw [lemma77TerminalHoldExpWeight_pointOfPrefix_eq_preHoldExpWeight]
  · have hpmf :
        (taoSection7PascalPrimeSourceListPMF m pre).toReal = 0 := by
      rw [taoSection7PascalPrimeSourceListPMF_apply_eq_zero_of_length_ne
        m pre hlen]
      simp
    simp [hpmf]

theorem taoSection7SourceListPMF_mul_preHoldExpWeight_eq_exp_weightedPathMass
    (alpha : ℝ) (m : ℕ) (pre : List ℕ) :
    (taoSection7PascalPrimeSourceListPMF m pre).toReal *
        taoSection7PreHoldExpWeight alpha alpha pre =
      if pre.length = m then
        Real.exp (4 * alpha) *
          taoSection7PascalPrimeWeightedPathMass alpha alpha pre
      else 0 := by
  by_cases hlen : pre.length = m
  · have hpmf :
        (taoSection7PascalPrimeSourceListPMF m pre).toReal =
          taoSection7PascalPrimeSourcePathMass pre := by
      rw [← hlen]
      exact
        taoSection7PascalPrimeSourceListPMF_apply_length_toReal_eq_sourcePathMass
          pre
    rw [ite_eq_left hlen, hpmf]
    exact
      taoSection7PascalPrimeSourcePathMass_mul_preHoldExpWeight_eq_exp_mul_weightedPathMass
        alpha pre
  · have hpmf :
        (taoSection7PascalPrimeSourceListPMF m pre).toReal = 0 := by
      rw [taoSection7PascalPrimeSourceListPMF_apply_eq_zero_of_length_ne
        m pre hlen]
      simp
    simp [hlen, hpmf]

theorem summable_taoSection7SourceListPMF_terminalHoldExpWeight
    {alpha : ℝ}
    (hs : Summable fun b : ℕ =>
      taoSection7PascalPrimeSourceMass b *
        taoSection7PascalPrimeStepExpWeight alpha alpha b)
    (m : ℕ) :
    Summable fun pre : List ℕ =>
      (taoSection7PascalPrimeSourceListPMF m pre).toReal *
        lemma77TerminalHoldExpWeight alpha
          (taoSection7HoldPointOfPrefix m pre) := by
  have hweighted := summable_taoSection7PascalPrimeWeightedPathMass_length hs m
  have hscaled : Summable fun pre : List ℕ =>
      Real.exp (4 * alpha) *
        (if pre.length = m then
          taoSection7PascalPrimeWeightedPathMass alpha alpha pre
        else 0) :=
    hweighted.mul_left (Real.exp (4 * alpha))
  refine hscaled.congr ?_
  intro pre
  by_cases hlen : pre.length = m
  · rw [taoSection7SourceListPMF_mul_terminalHoldExpWeight_eq_preHoldExpWeight]
    rw [taoSection7SourceListPMF_mul_preHoldExpWeight_eq_exp_weightedPathMass]
    simp [hlen]
  · rw [taoSection7SourceListPMF_mul_terminalHoldExpWeight_eq_preHoldExpWeight]
    rw [taoSection7SourceListPMF_mul_preHoldExpWeight_eq_exp_weightedPathMass]
    simp [hlen]

theorem taoSection7HoldSourcePrefixPMF_mul_terminalHoldExpWeight_eq
    (alpha : ℝ) (m : ℕ) (pre : List ℕ) :
    (taoSection7HoldSourcePrefixPMF (m, pre)).toReal *
        lemma77TerminalHoldExpWeight alpha
          (taoSection7HoldPointOfPrefix m pre) =
      taoSection7Geom4MissMass m *
        ((taoSection7PascalPrimeSourceListPMF m pre).toReal *
          taoSection7PreHoldExpWeight alpha alpha pre) := by
  calc
    (taoSection7HoldSourcePrefixPMF (m, pre)).toReal *
        lemma77TerminalHoldExpWeight alpha
          (taoSection7HoldPointOfPrefix m pre)
        =
      taoSection7Geom4MissMass m *
        ((taoSection7PascalPrimeSourceListPMF m pre).toReal *
          lemma77TerminalHoldExpWeight alpha
            (taoSection7HoldPointOfPrefix m pre)) := by
          rw [taoSection7HoldSourcePrefixPMF_apply_toReal]
          ring
    _ =
      taoSection7Geom4MissMass m *
        ((taoSection7PascalPrimeSourceListPMF m pre).toReal *
          taoSection7PreHoldExpWeight alpha alpha pre) := by
          rw [taoSection7SourceListPMF_mul_terminalHoldExpWeight_eq_preHoldExpWeight]

theorem summable_taoSection7HoldSourcePrefixPMF_terminalHoldExpWeight_row
    {alpha : ℝ}
    (hs : Summable fun b : ℕ =>
      taoSection7PascalPrimeSourceMass b *
        taoSection7PascalPrimeStepExpWeight alpha alpha b)
    (m : ℕ) :
    Summable fun pre : List ℕ =>
      (taoSection7HoldSourcePrefixPMF (m, pre)).toReal *
        lemma77TerminalHoldExpWeight alpha
          (taoSection7HoldPointOfPrefix m pre) := by
  have hrow := summable_taoSection7SourceListPMF_terminalHoldExpWeight hs m
  have hscaled : Summable fun pre : List ℕ =>
      taoSection7Geom4MissMass m *
        ((taoSection7PascalPrimeSourceListPMF m pre).toReal *
          lemma77TerminalHoldExpWeight alpha
            (taoSection7HoldPointOfPrefix m pre)) :=
    hrow.mul_left (taoSection7Geom4MissMass m)
  refine hscaled.congr ?_
  intro pre
  calc
    taoSection7Geom4MissMass m *
        ((taoSection7PascalPrimeSourceListPMF m pre).toReal *
          lemma77TerminalHoldExpWeight alpha
            (taoSection7HoldPointOfPrefix m pre))
        = (taoSection7HoldSourcePrefixPMF (m, pre)).toReal *
            lemma77TerminalHoldExpWeight alpha
              (taoSection7HoldPointOfPrefix m pre) := by
          rw [taoSection7HoldSourcePrefixPMF_apply_toReal]
          ring

theorem taoSection7HoldSourcePrefixPMF_terminalHoldExpWeight_row_tsum
    {alpha : ℝ}
    (hs : Summable fun b : ℕ =>
      taoSection7PascalPrimeSourceMass b *
        taoSection7PascalPrimeStepExpWeight alpha alpha b)
    (m : ℕ) :
    (∑' pre : List ℕ,
      (taoSection7HoldSourcePrefixPMF (m, pre)).toReal *
        lemma77TerminalHoldExpWeight alpha
          (taoSection7HoldPointOfPrefix m pre)) =
      taoSection7Geom4MissMass m *
        (Real.exp (4 * alpha) *
          (taoSection7PascalPrimeStepMoment alpha) ^ m) := by
  calc
    (∑' pre : List ℕ,
      (taoSection7HoldSourcePrefixPMF (m, pre)).toReal *
        lemma77TerminalHoldExpWeight alpha
          (taoSection7HoldPointOfPrefix m pre))
        =
      ∑' pre : List ℕ,
        taoSection7Geom4MissMass m *
          ((taoSection7PascalPrimeSourceListPMF m pre).toReal *
            taoSection7PreHoldExpWeight alpha alpha pre) := by
          apply tsum_congr
          intro pre
          exact taoSection7HoldSourcePrefixPMF_mul_terminalHoldExpWeight_eq
            alpha m pre
    _ =
      taoSection7Geom4MissMass m *
        (∑' pre : List ℕ,
          (taoSection7PascalPrimeSourceListPMF m pre).toReal *
            taoSection7PreHoldExpWeight alpha alpha pre) := by
          rw [tsum_mul_left]
    _ =
      taoSection7Geom4MissMass m *
        (Real.exp (4 * alpha) *
          (taoSection7PascalPrimeStepMoment alpha) ^ m) := by
          rw [
            tsum_taoSection7PascalPrimeSourceListPMF_preHoldExpWeight_eq_exp_mul_stepMoment_pow
              hs m]

theorem pmf_map_tsum_mul_ofReal
    {α β : Type*} (p : PMF α) (f : α → β) (W : β → ℝ) :
    (∑' b : β, (p.map f b) * ENNReal.ofReal (W b)) =
      ∑' a : α, p a * ENNReal.ofReal (W (f a)) := by
  classical
  calc
    (∑' b : β, (p.map f b) * ENNReal.ofReal (W b)) =
        ∑' b : β, (∑' a : α, if b = f a then p a else 0) *
          ENNReal.ofReal (W b) := by
          apply tsum_congr
          intro b
          rw [PMF.map_apply]
    _ = ∑' b : β, ∑' a : α,
        (if b = f a then p a else 0) * ENNReal.ofReal (W b) := by
          apply tsum_congr
          intro b
          rw [ENNReal.tsum_mul_right]
    _ = ∑' a : α, ∑' b : β,
        (if b = f a then p a else 0) * ENNReal.ofReal (W b) := by
          rw [tsum_comm]
    _ = ∑' a : α, p a * ENNReal.ofReal (W (f a)) := by
          apply tsum_congr
          intro a
          rw [tsum_eq_single (f a)]
          · simp
          · intro b hb
            have hne : ¬ b = f a := hb
            simp [hne]

theorem pmf_map_weighted_tsum_toReal_eq_of_finite
    {α β : Type*} (p : PMF α) (f : α → β) (W : β → ℝ)
    (hW : ∀ b, 0 ≤ W b)
    (hfinite :
      ((∑' a : α, p a * ENNReal.ofReal (W (f a))) : ENNReal) ≠ ⊤) :
    (Summable fun b : β => ((p.map f) b).toReal * W b) ∧
    (Summable fun a : α => (p a).toReal * W (f a)) ∧
    (∑' b : β, ((p.map f) b).toReal * W b) =
      ∑' a : α, (p a).toReal * W (f a) := by
  classical
  let gB : β → ENNReal := fun b => (p.map f b) * ENNReal.ofReal (W b)
  let gA : α → ENNReal := fun a => p a * ENNReal.ofReal (W (f a))
  have hENN : (∑' b : β, gB b) = ∑' a : α, gA a := by
    simpa [gB, gA] using pmf_map_tsum_mul_ofReal p f W
  have hBfinite : (∑' b : β, gB b) ≠ ⊤ := by
    rw [hENN]
    exact hfinite
  have hsumB_toReal : Summable fun b : β => (gB b).toReal :=
    ENNReal.summable_toReal hBfinite
  have hsumA_toReal : Summable fun a : α => (gA a).toReal :=
    ENNReal.summable_toReal hfinite
  have htermB : ∀ b : β, ((p.map f) b).toReal * W b = (gB b).toReal := by
    intro b
    simp [gB, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hW b)]
  have htermA : ∀ a : α, (p a).toReal * W (f a) = (gA a).toReal := by
    intro a
    simp [gA, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hW (f a))]
  refine ⟨?_, ?_, ?_⟩
  · exact hsumB_toReal.congr (fun b => (htermB b).symm)
  · exact hsumA_toReal.congr (fun a => (htermA a).symm)
  · calc
      (∑' b : β, ((p.map f) b).toReal * W b)
          = ∑' b : β, (gB b).toReal := by
            apply tsum_congr
            intro b
            exact htermB b
      _ = (∑' b : β, gB b).toReal := by
            rw [ENNReal.tsum_toReal_eq]
            intro b
            exact ENNReal.mul_ne_top (PMF.apply_ne_top (p.map f) b)
              ENNReal.ofReal_ne_top
      _ = (∑' a : α, gA a).toReal := by
            rw [hENN]
      _ = ∑' a : α, (gA a).toReal := by
            rw [ENNReal.tsum_toReal_eq]
            intro a
            exact ENNReal.mul_ne_top (PMF.apply_ne_top p a)
              ENNReal.ofReal_ne_top
      _ = ∑' a : α, (p a).toReal * W (f a) := by
            apply tsum_congr
            intro a
            exact (htermA a).symm

theorem taoSection7HoldPMF_terminalExpWeight_tsum_eq_sourcePrefix
    {alpha : ℝ}
    (hfinite :
      ((∑' x : ℕ × List ℕ,
        taoSection7HoldSourcePrefixPMF x *
          ENNReal.ofReal
            (lemma77TerminalHoldExpWeight alpha
              (taoSection7HoldPointOfPrefix x.1 x.2))) : ENNReal) ≠ ⊤) :
    (Summable fun h : TaoSection7RenewalPoint =>
      (taoSection7HoldPMF h).toReal * lemma77TerminalHoldExpWeight alpha h) ∧
    (Summable fun x : ℕ × List ℕ =>
      (taoSection7HoldSourcePrefixPMF x).toReal *
        lemma77TerminalHoldExpWeight alpha
          (taoSection7HoldPointOfPrefix x.1 x.2)) ∧
    (∑' h : TaoSection7RenewalPoint,
      (taoSection7HoldPMF h).toReal * lemma77TerminalHoldExpWeight alpha h) =
    ∑' x : ℕ × List ℕ,
      (taoSection7HoldSourcePrefixPMF x).toReal *
        lemma77TerminalHoldExpWeight alpha
          (taoSection7HoldPointOfPrefix x.1 x.2) := by
  classical
  let f : ℕ × List ℕ → TaoSection7RenewalPoint :=
    fun x => taoSection7HoldPointOfPrefix x.1 x.2
  let W : TaoSection7RenewalPoint → ℝ := lemma77TerminalHoldExpWeight alpha
  have hW : ∀ h : TaoSection7RenewalPoint, 0 ≤ W h := by
    intro h
    exact le_of_lt (Real.exp_pos _)
  have htransport :=
    pmf_map_weighted_tsum_toReal_eq_of_finite
      taoSection7HoldSourcePrefixPMF f W hW (by simpa [f, W] using hfinite)
  rcases htransport with ⟨hsumMap, hsumSource, heq⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [f, W, ← taoSection7HoldPMF_eq_sourcePrefixPMF_map] using hsumMap
  · simpa [f, W] using hsumSource
  · simpa [f, W, ← taoSection7HoldPMF_eq_sourcePrefixPMF_map] using heq

theorem summable_taoSection7HoldSourcePrefixPMF_terminalHoldExpWeight_of_summable_missSeries
    {alpha : ℝ}
    (hs : Summable fun b : ℕ =>
      taoSection7PascalPrimeSourceMass b *
        taoSection7PascalPrimeStepExpWeight alpha alpha b)
    (houter : Summable fun m : ℕ =>
      taoSection7Geom4MissMass m *
        (Real.exp (4 * alpha) *
          (taoSection7PascalPrimeStepMoment alpha) ^ m)) :
    Summable fun x : ℕ × List ℕ =>
      (taoSection7HoldSourcePrefixPMF x).toReal *
        lemma77TerminalHoldExpWeight alpha
          (taoSection7HoldPointOfPrefix x.1 x.2) := by
  have hnonneg : 0 ≤ fun x : ℕ × List ℕ =>
      (taoSection7HoldSourcePrefixPMF x).toReal *
        lemma77TerminalHoldExpWeight alpha
          (taoSection7HoldPointOfPrefix x.1 x.2) := by
    intro x
    exact mul_nonneg ENNReal.toReal_nonneg (le_of_lt (Real.exp_pos _))
  refine (summable_prod_of_nonneg (α := ℕ) (β := List ℕ) hnonneg).2 ?_
  constructor
  · intro m
    exact summable_taoSection7HoldSourcePrefixPMF_terminalHoldExpWeight_row hs m
  · refine houter.congr ?_
    intro m
    exact (taoSection7HoldSourcePrefixPMF_terminalHoldExpWeight_row_tsum hs m).symm

theorem tsum_taoSection7HoldSourcePrefixPMF_terminalHoldExpWeight_eq_missSeries_of_summable
    {alpha : ℝ}
    (hs : Summable fun b : ℕ =>
      taoSection7PascalPrimeSourceMass b *
        taoSection7PascalPrimeStepExpWeight alpha alpha b)
    (houter : Summable fun m : ℕ =>
      taoSection7Geom4MissMass m *
        (Real.exp (4 * alpha) *
          (taoSection7PascalPrimeStepMoment alpha) ^ m)) :
    (∑' x : ℕ × List ℕ,
      (taoSection7HoldSourcePrefixPMF x).toReal *
        lemma77TerminalHoldExpWeight alpha
          (taoSection7HoldPointOfPrefix x.1 x.2)) =
      ∑' m : ℕ,
        taoSection7Geom4MissMass m *
          (Real.exp (4 * alpha) *
            (taoSection7PascalPrimeStepMoment alpha) ^ m) := by
  have htotal :=
    summable_taoSection7HoldSourcePrefixPMF_terminalHoldExpWeight_of_summable_missSeries
      hs houter
  rw [Summable.tsum_prod htotal]
  apply tsum_congr
  intro m
  exact taoSection7HoldSourcePrefixPMF_terminalHoldExpWeight_row_tsum hs m

theorem summable_taoSection7TerminalHoldMissSeries_log_21_div_20 :
    Summable fun m : ℕ =>
      taoSection7Geom4MissMass m *
        (Real.exp (4 * Real.log (21 / 20 : ℝ)) *
          (taoSection7PascalPrimeStepMoment
            (Real.log (21 / 20 : ℝ))) ^ m) := by
  have hgeom : Summable fun m : ℕ =>
      ((1 / 4 : ℝ) * Real.exp (4 * Real.log (21 / 20 : ℝ))) *
        (((3 / 4 : ℝ) * (75381453 / 57760000 : ℝ)) ^ m) :=
    (summable_geometric_of_lt_one
      (by norm_num :
        0 ≤ ((3 / 4 : ℝ) * (75381453 / 57760000 : ℝ)))
      (by norm_num :
        ((3 / 4 : ℝ) * (75381453 / 57760000 : ℝ)) < 1)).mul_left
        ((1 / 4 : ℝ) * Real.exp (4 * Real.log (21 / 20 : ℝ)))
  refine hgeom.congr ?_
  intro m
  unfold taoSection7Geom4MissMass
  rw [taoSection7PascalPrimeStepMoment_log_21_div_20_eq]
  rw [mul_pow]
  ring

theorem summable_taoSection7HoldSourcePrefixPMF_terminalHoldExpWeight_log_21_div_20 :
    Summable fun x : ℕ × List ℕ =>
      (taoSection7HoldSourcePrefixPMF x).toReal *
        lemma77TerminalHoldExpWeight (Real.log (21 / 20 : ℝ))
          (taoSection7HoldPointOfPrefix x.1 x.2) :=
  summable_taoSection7HoldSourcePrefixPMF_terminalHoldExpWeight_of_summable_missSeries
    summable_taoSection7PascalPrimeStepMoment_log_21_div_20
    summable_taoSection7TerminalHoldMissSeries_log_21_div_20

theorem tsum_taoSection7HoldSourcePrefixPMF_terminalHoldExpWeight_log_21_div_20_eq_missSeries :
    (∑' x : ℕ × List ℕ,
      (taoSection7HoldSourcePrefixPMF x).toReal *
        lemma77TerminalHoldExpWeight (Real.log (21 / 20 : ℝ))
          (taoSection7HoldPointOfPrefix x.1 x.2)) =
      ∑' m : ℕ,
        taoSection7Geom4MissMass m *
          (Real.exp (4 * Real.log (21 / 20 : ℝ)) *
            (taoSection7PascalPrimeStepMoment
              (Real.log (21 / 20 : ℝ))) ^ m) :=
  tsum_taoSection7HoldSourcePrefixPMF_terminalHoldExpWeight_eq_missSeries_of_summable
    summable_taoSection7PascalPrimeStepMoment_log_21_div_20
    summable_taoSection7TerminalHoldMissSeries_log_21_div_20

theorem tsum_taoSection7TerminalHoldMissSeries_log_21_div_20_eq :
    (∑' m : ℕ,
      taoSection7Geom4MissMass m *
        (Real.exp (4 * Real.log (21 / 20 : ℝ)) *
          (taoSection7PascalPrimeStepMoment
            (Real.log (21 / 20 : ℝ))) ^ m)) =
      70207641 / 4895641 := by
  have hExp : Real.exp (4 * Real.log (21 / 20 : ℝ)) = (21 / 20 : ℝ) ^ 4 := by
    rw [show 4 * Real.log (21 / 20 : ℝ) =
        ((4 : ℕ) : ℝ) * Real.log (21 / 20 : ℝ) by norm_num]
    rw [Real.exp_nat_mul]
    rw [Real.exp_log]
    norm_num
  calc
    (∑' m : ℕ,
      taoSection7Geom4MissMass m *
        (Real.exp (4 * Real.log (21 / 20 : ℝ)) *
          (taoSection7PascalPrimeStepMoment
            (Real.log (21 / 20 : ℝ))) ^ m))
        = ∑' m : ℕ,
            ((1 / 4 : ℝ) * Real.exp (4 * Real.log (21 / 20 : ℝ))) *
              (((3 / 4 : ℝ) * (75381453 / 57760000 : ℝ)) ^ m) := by
          apply tsum_congr
          intro m
          unfold taoSection7Geom4MissMass
          rw [taoSection7PascalPrimeStepMoment_log_21_div_20_eq]
          rw [mul_pow]
          ring
    _ = ((1 / 4 : ℝ) * Real.exp (4 * Real.log (21 / 20 : ℝ))) *
          (∑' m : ℕ,
            (((3 / 4 : ℝ) * (75381453 / 57760000 : ℝ)) ^ m)) := by
          rw [tsum_mul_left]
    _ = ((1 / 4 : ℝ) * ((21 / 20 : ℝ) ^ 4)) *
          (∑' m : ℕ,
            (((3 / 4 : ℝ) * (75381453 / 57760000 : ℝ)) ^ m)) := by
          rw [hExp]
    _ = 70207641 / 4895641 := by
          rw [tsum_geometric_of_lt_one
            (by norm_num :
              0 ≤ ((3 / 4 : ℝ) * (75381453 / 57760000 : ℝ)))
            (by norm_num :
              ((3 / 4 : ℝ) * (75381453 / 57760000 : ℝ)) < 1)]
          norm_num

theorem tsum_taoSection7TerminalHoldMissSeries_log_21_div_20_le_583443_div_40000 :
    (∑' m : ℕ,
      taoSection7Geom4MissMass m *
        (Real.exp (4 * Real.log (21 / 20 : ℝ)) *
          (taoSection7PascalPrimeStepMoment
            (Real.log (21 / 20 : ℝ))) ^ m)) ≤
      583443 / 40000 := by
  rw [tsum_taoSection7TerminalHoldMissSeries_log_21_div_20_eq]
  norm_num

theorem tsum_taoSection7HoldSourcePrefixPMF_terminalHoldExpWeight_log_21_div_20_le_583443_div_40000 :
    (∑' x : ℕ × List ℕ,
      (taoSection7HoldSourcePrefixPMF x).toReal *
        lemma77TerminalHoldExpWeight (Real.log (21 / 20 : ℝ))
          (taoSection7HoldPointOfPrefix x.1 x.2)) ≤
      583443 / 40000 := by
  rw [tsum_taoSection7HoldSourcePrefixPMF_terminalHoldExpWeight_log_21_div_20_eq_missSeries]
  exact tsum_taoSection7TerminalHoldMissSeries_log_21_div_20_le_583443_div_40000

theorem tsum_taoSection7HoldSourcePrefixPMF_terminalHoldExpWeight_log_21_div_20_ne_top :
    ((∑' x : ℕ × List ℕ,
      taoSection7HoldSourcePrefixPMF x *
        ENNReal.ofReal
          (lemma77TerminalHoldExpWeight (Real.log (21 / 20 : ℝ))
            (taoSection7HoldPointOfPrefix x.1 x.2))) : ENNReal) ≠ ⊤ := by
  have hsum :=
    summable_taoSection7HoldSourcePrefixPMF_terminalHoldExpWeight_log_21_div_20
  rw [show (∑' x : ℕ × List ℕ,
      taoSection7HoldSourcePrefixPMF x *
        ENNReal.ofReal
          (lemma77TerminalHoldExpWeight (Real.log (21 / 20 : ℝ))
            (taoSection7HoldPointOfPrefix x.1 x.2))) =
      ∑' x : ℕ × List ℕ,
        ENNReal.ofReal
          ((taoSection7HoldSourcePrefixPMF x).toReal *
            lemma77TerminalHoldExpWeight (Real.log (21 / 20 : ℝ))
              (taoSection7HoldPointOfPrefix x.1 x.2)) by
        apply tsum_congr
        intro x
        calc
          taoSection7HoldSourcePrefixPMF x *
              ENNReal.ofReal
                (lemma77TerminalHoldExpWeight (Real.log (21 / 20 : ℝ))
                  (taoSection7HoldPointOfPrefix x.1 x.2))
              = ENNReal.ofReal (taoSection7HoldSourcePrefixPMF x).toReal *
                  ENNReal.ofReal
                    (lemma77TerminalHoldExpWeight (Real.log (21 / 20 : ℝ))
                      (taoSection7HoldPointOfPrefix x.1 x.2)) := by
                rw [
                  ENNReal.ofReal_toReal
                    (PMF.apply_ne_top taoSection7HoldSourcePrefixPMF x)]
          _ = ENNReal.ofReal
                ((taoSection7HoldSourcePrefixPMF x).toReal *
                  lemma77TerminalHoldExpWeight (Real.log (21 / 20 : ℝ))
                    (taoSection7HoldPointOfPrefix x.1 x.2)) := by
                rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg]]
  exact hsum.tsum_ofReal_ne_top

theorem summable_taoSection7HoldPMF_terminalHoldExpWeight_log_21_div_20 :
    Summable fun h : TaoSection7RenewalPoint =>
      (taoSection7HoldPMF h).toReal *
        lemma77TerminalHoldExpWeight (Real.log (21 / 20 : ℝ)) h :=
  (taoSection7HoldPMF_terminalExpWeight_tsum_eq_sourcePrefix
    tsum_taoSection7HoldSourcePrefixPMF_terminalHoldExpWeight_log_21_div_20_ne_top).1

theorem tsum_taoSection7HoldPMF_terminalHoldExpWeight_log_21_div_20_eq_sourcePrefix :
    (∑' h : TaoSection7RenewalPoint,
      (taoSection7HoldPMF h).toReal *
        lemma77TerminalHoldExpWeight (Real.log (21 / 20 : ℝ)) h) =
    ∑' x : ℕ × List ℕ,
      (taoSection7HoldSourcePrefixPMF x).toReal *
        lemma77TerminalHoldExpWeight (Real.log (21 / 20 : ℝ))
          (taoSection7HoldPointOfPrefix x.1 x.2) :=
  (taoSection7HoldPMF_terminalExpWeight_tsum_eq_sourcePrefix
    tsum_taoSection7HoldSourcePrefixPMF_terminalHoldExpWeight_log_21_div_20_ne_top).2.2

theorem tsum_taoSection7HoldPMF_terminalHoldExpWeight_log_21_div_20_le_15 :
    (∑' h : TaoSection7RenewalPoint,
      (taoSection7HoldPMF h).toReal *
        lemma77TerminalHoldExpWeight (Real.log (21 / 20 : ℝ)) h) ≤
      15 := by
  rw [tsum_taoSection7HoldPMF_terminalHoldExpWeight_log_21_div_20_eq_sourcePrefix]
  exact
    tsum_taoSection7HoldSourcePrefixPMF_terminalHoldExpWeight_log_21_div_20_le_583443_div_40000.trans
      (by norm_num : (583443 / 40000 : ℝ) ≤ 15)

theorem lemma77TerminalHoldExpMomentInput_log_21_div_20 :
    Lemma77TerminalHoldExpMomentInput
      (15 : ℝ) (Real.log (21 / 20 : ℝ)) where
  constants := by
    constructor
    · norm_num
    · exact Real.log_pos (by norm_num : (1 : ℝ) < 21 / 20)
  summable_weighted :=
    summable_taoSection7HoldPMF_terminalHoldExpWeight_log_21_div_20
  moment_le :=
    tsum_taoSection7HoldPMF_terminalHoldExpWeight_log_21_div_20_le_15

theorem lemma77TerminalHoldPointTailInput_log_21_div_20 :
    Lemma77TerminalHoldPointTailInput
      (15 : ℝ) (Real.log (21 / 20 : ℝ)) :=
  lemma77TerminalHoldPointTailInput_of_expMoment
    lemma77TerminalHoldExpMomentInput_log_21_div_20

end TaoSection7Lemma77

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.CanonicalFirstPassageHorizontal
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Lemma77

noncomputable def lemma77CanonicalFirstPassageHorizontalPMF
    (start : TaoSection7RenewalPoint) (s : ℕ) : PMF ℕ :=
  (lemma77CanonicalFirstPassageEndpointPMF start s).map Prod.fst

private def lemma77HorizontalFiberEquiv (r : ℕ) :
    ℤ ≃ {x : ℕ × ℤ // x.1 = r} where
  toFun ell := ⟨(r, ell), rfl⟩
  invFun x := x.1.2
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨⟨r', ell⟩, hr'⟩
    apply Subtype.ext
    simp only at hr'
    simp [hr']

theorem lemma77CanonicalFirstPassageHorizontalPMF_apply_eq_tsum_int
    (start : TaoSection7RenewalPoint) (s r : ℕ) :
    lemma77CanonicalFirstPassageHorizontalPMF start s r =
      ∑' ell : ℤ,
        lemma77CanonicalFirstPassageEndpointPMF start s (r, ell) := by
  rw [lemma77CanonicalFirstPassageHorizontalPMF,
    pmf_map_apply_eq_tsum_fiber]
  exact ((lemma77HorizontalFiberEquiv r).tsum_eq
    (fun x => lemma77CanonicalFirstPassageEndpointPMF start s x.1)).symm

private def lemma77PositiveEndpointHeightEquiv (s : ℕ) :
    ℕ ≃ {ell : ℤ // (s : ℤ) < ell} where
  toFun u := ⟨(s : ℤ) + 1 + (u : ℤ), by omega⟩
  invFun ell := (ell.1 - (s : ℤ) - 1).toNat
  left_inv u := by
    simp only
    omega
  right_inv ell := by
    apply Subtype.ext
    simp only
    omega

theorem lemma77CanonicalFirstPassageHorizontalPMF_apply_eq_tsum_overshoot
    (start : TaoSection7RenewalPoint) (s r : ℕ) :
    lemma77CanonicalFirstPassageHorizontalPMF start s r =
      ∑' u : ℕ,
        lemma77CanonicalFirstPassageEndpointPMF start s
          (r, (s : ℤ) + 1 + (u : ℤ)) := by
  rw [lemma77CanonicalFirstPassageHorizontalPMF_apply_eq_tsum_int]
  let f : ℤ → ENNReal := fun ell =>
    lemma77CanonicalFirstPassageEndpointPMF start s (r, ell)
  have hsupp : Function.support f ⊆ {ell : ℤ | (s : ℤ) < ell} := by
    intro ell hell
    exact lemma77CanonicalFirstPassageEndpointPMF_nonzero_support hell |>.2
  calc
    (∑' ell : ℤ, f ell) =
        ∑' ell : {ell : ℤ // (s : ℤ) < ell}, f ell.1 :=
      (tsum_subtype_eq_of_support_subset (f := f)
        (s := {ell : ℤ | (s : ℤ) < ell}) hsupp).symm
    _ = ∑' u : ℕ, f ((s : ℤ) + 1 + (u : ℤ)) :=
      (lemma77PositiveEndpointHeightEquiv s).tsum_eq
        (fun ell => f ell.1) |>.symm

private theorem lemma77_exp_neg_log_21_div_20_positiveOvershoot_eq
    (u : ℕ) :
    Real.exp
        (-(Real.log (21 / 20 : ℝ)) * ((u + 1 : ℕ) : ℝ)) =
      (20 / 21 : ℝ) ^ (u + 1) := by
  rw [show
    -(Real.log (21 / 20 : ℝ)) * ((u + 1 : ℕ) : ℝ) =
      ((u + 1 : ℕ) : ℝ) * (-(Real.log (21 / 20 : ℝ))) by ring]
  rw [Real.exp_nat_mul, Real.exp_neg,
    Real.exp_log (by norm_num : 0 < (21 / 20 : ℝ))]
  norm_num

theorem lemma77_summable_exp_neg_log_21_div_20_positiveOvershoot :
    Summable fun u : ℕ =>
      Real.exp
        (-(Real.log (21 / 20 : ℝ)) * ((u + 1 : ℕ) : ℝ)) := by
  have hgeom : Summable (fun u : ℕ => (20 / 21 : ℝ) ^ u) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hshift : Summable (fun u : ℕ => (20 / 21 : ℝ) ^ (u + 1)) := by
    simpa only [pow_succ'] using hgeom.mul_left (20 / 21 : ℝ)
  exact hshift.congr fun u =>
    (lemma77_exp_neg_log_21_div_20_positiveOvershoot_eq u).symm

theorem lemma77_tsum_exp_neg_log_21_div_20_positiveOvershoot :
    (∑' u : ℕ,
      Real.exp
        (-(Real.log (21 / 20 : ℝ)) * ((u + 1 : ℕ) : ℝ))) = 20 := by
  let q : ℝ := 20 / 21
  have hq0 : 0 ≤ q := by norm_num [q]
  have hq1 : q < 1 := by norm_num [q]
  calc
    (∑' u : ℕ,
        Real.exp
          (-(Real.log (21 / 20 : ℝ)) * ((u + 1 : ℕ) : ℝ))) =
        ∑' u : ℕ, q ^ (u + 1) := by
      apply tsum_congr
      intro u
      simpa [q] using
        lemma77_exp_neg_log_21_div_20_positiveOvershoot_eq u
    _ = q * ∑' u : ℕ, q ^ u := by
      simp_rw [pow_succ']
      rw [tsum_mul_left]
    _ = q * (1 - q)⁻¹ := by
      rw [tsum_geometric_of_lt_one hq0 hq1]
    _ = 20 := by norm_num [q]

def lemma77HorizontalPointwiseKernel
    (A B C : ℝ) (s r : ℕ) : ℝ :=
  C * ((1 + (s : ℝ)) ^ (-(1 / 2 : ℝ))) *
    (Real.exp
        (-A * ((lemma77CenteredHorizontalDisplacement s r) ^ 2 /
          (1 + (s : ℝ)))) +
      Real.exp (-B * |lemma77CenteredHorizontalDisplacement s r|))

theorem lemma77_tsum_pointwiseEndpointKernel_positiveOvershoot
    (C32 c32 : ℝ) (s r : ℕ) :
    (∑' u : ℕ,
      lemma77PointwiseEndpointKernel
        (c32 ^ 2) c32 (15 * C32) (Real.log (21 / 20 : ℝ))
        s r ((u + 1 : ℕ) : ℤ)) =
      lemma77HorizontalPointwiseKernel
        (c32 ^ 2) c32 (300 * C32) s r := by
  unfold lemma77PointwiseEndpointKernel lemma77HorizontalPointwiseKernel
  simp only [Int.cast_natCast]
  rw [tsum_mul_left,
    lemma77_tsum_exp_neg_log_21_div_20_positiveOvershoot]
  ring

end TaoSection7Lemma77

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.CanonicalFirstPassageTails
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Lemma77

def lemma77HorizontalIntIndex (s r : ℕ) : ℤ :=
  4 * (r : ℤ) - (s : ℤ)

theorem lemma77HorizontalIntIndex_injective (s : ℕ) :
    Function.Injective (lemma77HorizontalIntIndex s) := by
  intro r r' h
  unfold lemma77HorizontalIntIndex at h
  omega

theorem lemma77CenteredHorizontalDisplacement_eq_intIndex_div_four
    (s r : ℕ) :
    lemma77CenteredHorizontalDisplacement s r =
      (lemma77HorizontalIntIndex s r : ℝ) / 4 := by
  unfold lemma77CenteredHorizontalDisplacement lemma77HorizontalIntIndex
  push_cast
  ring

theorem lemma77HorizontalGaussianProfile_summable
    {a : ℝ} (ha : 0 < a) (s : ℕ) :
    Summable fun r : ℕ =>
      Real.exp
        (-a * ((lemma77CenteredHorizontalDisplacement s r) ^ 2 /
          (1 + (s : ℝ)))) := by
  let S : ℝ := 1 + (s : ℝ)
  let idx : ℕ → ℤ := lemma77HorizontalIntIndex s
  have hS : 0 < S := by positivity
  have ha16 : 0 < a / 16 := by positivity
  have h :=
    (lemma77ExpNegMulIntSqDiv_summable ha16 hS).comp_injective
      (lemma77HorizontalIntIndex_injective s)
  convert h using 1
  ext r
  rw [lemma77CenteredHorizontalDisplacement_eq_intIndex_div_four]
  dsimp [S, idx]
  congr 1
  ring

theorem lemma77HorizontalLinearProfile_summable
    {b : ℝ} (hb : 0 < b) (s : ℕ) :
    Summable fun r : ℕ =>
      Real.exp
        (-(b * |lemma77CenteredHorizontalDisplacement s r|)) := by
  let idx : ℕ → ℤ := lemma77HorizontalIntIndex s
  have hb4 : 0 < b / 4 := by positivity
  have h :=
    (lemma77ExpNegMulIntAbs_summable hb4).comp_injective
      (lemma77HorizontalIntIndex_injective s)
  convert h using 1
  ext r
  rw [lemma77CenteredHorizontalDisplacement_eq_intIndex_div_four]
  dsimp [idx]
  rw [abs_div]
  norm_num
  ring

theorem lemma77HorizontalGaussianProfile_tsum_le_sqrt
    {a : ℝ} (ha : 0 < a) (s : ℕ) :
    (∑' r : ℕ,
      Real.exp
        (-a * ((lemma77CenteredHorizontalDisplacement s r) ^ 2 /
          (1 + (s : ℝ))))) ≤
      (2 * Real.exp ((a / 16) / 4) * Real.exp (a / 16) / (a / 16)) *
        Real.sqrt (1 + (s : ℝ)) := by
  let S : ℝ := 1 + (s : ℝ)
  let idx : ℕ → ℤ := lemma77HorizontalIntIndex s
  let f : ℤ → ℝ := fun z =>
    Real.exp (-((a / 16) * (z : ℝ) ^ 2 / S))
  have hS : 0 < S := by positivity
  have hS1 : 1 ≤ S := by
    dsimp [S]
    exact le_add_of_nonneg_right (Nat.cast_nonneg s)
  have ha16 : 0 < a / 16 := by positivity
  have hsum_eq :
      (∑' r : ℕ,
        Real.exp
          (-a * ((lemma77CenteredHorizontalDisplacement s r) ^ 2 /
            (1 + (s : ℝ))))) =
        ∑' r : ℕ, f (idx r) := by
    apply tsum_congr
    intro r
    rw [lemma77CenteredHorizontalDisplacement_eq_intIndex_div_four]
    dsimp [f, idx, S]
    congr 1
    ring
  have hcomp : Summable fun r : ℕ => f (idx r) :=
    (lemma77ExpNegMulIntSqDiv_summable ha16 hS).comp_injective
      (lemma77HorizontalIntIndex_injective s)
  calc
    (∑' r : ℕ,
      Real.exp
        (-a * ((lemma77CenteredHorizontalDisplacement s r) ^ 2 /
          (1 + (s : ℝ))))) = ∑' r : ℕ, f (idx r) := hsum_eq
    _ ≤ ∑' z : ℤ, f z :=
      tsum_comp_le_tsum_of_inj
        (lemma77ExpNegMulIntSqDiv_summable ha16 hS)
        (fun _ => (Real.exp_pos _).le)
        (lemma77HorizontalIntIndex_injective s)
    _ ≤ (2 * Real.exp ((a / 16) / 4) * Real.exp (a / 16) / (a / 16)) *
        Real.sqrt (1 + (s : ℝ)) := by
      simpa [f, S] using
        lemma77ExpNegMulIntSqDiv_tsum_le_sqrt_explicit ha16 hS1

theorem lemma77HorizontalLinearProfile_tsum_le
    {b : ℝ} (hb : 0 < b) (s : ℕ) :
    (∑' r : ℕ,
      Real.exp (-(b * |lemma77CenteredHorizontalDisplacement s r|))) ≤
      2 * (1 - Real.exp (-(b / 4)))⁻¹ := by
  let idx : ℕ → ℤ := lemma77HorizontalIntIndex s
  let f : ℤ → ℝ := fun z =>
    Real.exp (-((b / 4) * |(z : ℝ)|))
  have hb4 : 0 < b / 4 := by positivity
  have hsum_eq :
      (∑' r : ℕ,
        Real.exp (-(b * |lemma77CenteredHorizontalDisplacement s r|))) =
        ∑' r : ℕ, f (idx r) := by
    apply tsum_congr
    intro r
    rw [lemma77CenteredHorizontalDisplacement_eq_intIndex_div_four]
    dsimp [f, idx]
    rw [abs_div]
    norm_num
    ring
  calc
    (∑' r : ℕ,
      Real.exp (-(b * |lemma77CenteredHorizontalDisplacement s r|))) =
        ∑' r : ℕ, f (idx r) := hsum_eq
    _ ≤ ∑' z : ℤ, f z :=
      tsum_comp_le_tsum_of_inj
        (lemma77ExpNegMulIntAbs_summable hb4)
        (fun _ => (Real.exp_pos _).le)
        (lemma77HorizontalIntIndex_injective s)
    _ ≤ 2 * (1 - Real.exp (-(b / 4)))⁻¹ := by
      simpa [f] using lemma77ExpNegMulIntAbs_tsum_le hb4

def lemma77HorizontalGaussianCountConstant (a : ℝ) : ℝ :=
  2 * Real.exp ((a / 16) / 4) * Real.exp (a / 16) / (a / 16)

def lemma77HorizontalLinearCountConstant (b : ℝ) : ℝ :=
  2 * (1 - Real.exp (-(b / 4)))⁻¹

theorem lemma77HorizontalGaussianCountConstant_nonneg
    {a : ℝ} (ha : 0 < a) :
    0 ≤ lemma77HorizontalGaussianCountConstant a := by
  unfold lemma77HorizontalGaussianCountConstant
  positivity

theorem lemma77HorizontalLinearCountConstant_nonneg
    {b : ℝ} (hb : 0 < b) :
    0 ≤ lemma77HorizontalLinearCountConstant b := by
  unfold lemma77HorizontalLinearCountConstant
  have hlt : Real.exp (-(b / 4)) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hpos : 0 < 1 - Real.exp (-(b / 4)) := by linarith
  positivity

theorem lemma77_rpow_neg_half_mul_sqrt_one_add (s : ℕ) :
    ((1 + (s : ℝ)) ^ (-(1 / 2 : ℝ))) *
      Real.sqrt (1 + (s : ℝ)) = 1 := by
  let S : ℝ := 1 + (s : ℝ)
  have hS : 0 < S := by positivity
  have hsqrt : 0 < Real.sqrt S := Real.sqrt_pos.2 hS
  rw [show 1 + (s : ℝ) = S by rfl]
  rw [Real.rpow_neg hS.le, ← Real.sqrt_eq_rpow]
  field_simp [hsqrt.ne']

theorem lemma77_rpow_neg_half_one_add_le_one (s : ℕ) :
    (1 + (s : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
  exact Real.rpow_le_one_of_one_le_of_nonpos
    (le_add_of_nonneg_right (Nat.cast_nonneg s)) (by norm_num)

theorem lemma77HorizontalPointwiseKernel_summable
    {a b C : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℕ) :
    Summable fun r : ℕ =>
      lemma77HorizontalPointwiseKernel a b C s r := by
  let g : ℕ → ℝ := fun r =>
    Real.exp
      (-a * ((lemma77CenteredHorizontalDisplacement s r) ^ 2 /
        (1 + (s : ℝ))))
  let l : ℕ → ℝ := fun r =>
    Real.exp (-(b * |lemma77CenteredHorizontalDisplacement s r|))
  have hg : Summable g := by
    simpa [g] using lemma77HorizontalGaussianProfile_summable ha s
  have hl : Summable l := by
    simpa [l] using lemma77HorizontalLinearProfile_summable hb s
  simpa [lemma77HorizontalPointwiseKernel, g, l] using
    (hg.add hl).mul_left
      (C * ((1 + (s : ℝ)) ^ (-(1 / 2 : ℝ))))

theorem lemma77HorizontalPointwiseKernel_tsum_le
    {a b C : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 0 ≤ C) (s : ℕ) :
    (∑' r : ℕ, lemma77HorizontalPointwiseKernel a b C s r) ≤
      C * (lemma77HorizontalGaussianCountConstant a +
        lemma77HorizontalLinearCountConstant b) := by
  let S : ℝ := 1 + (s : ℝ)
  let H : ℝ := S ^ (-(1 / 2 : ℝ))
  let g : ℕ → ℝ := fun r =>
    Real.exp (-a * ((lemma77CenteredHorizontalDisplacement s r) ^ 2 / S))
  let l : ℕ → ℝ := fun r =>
    Real.exp (-(b * |lemma77CenteredHorizontalDisplacement s r|))
  have hg : Summable g := by
    simpa [g, S] using lemma77HorizontalGaussianProfile_summable ha s
  have hl : Summable l := by
    simpa [l] using lemma77HorizontalLinearProfile_summable hb s
  have hg_bound :
      (∑' r : ℕ, g r) ≤
        lemma77HorizontalGaussianCountConstant a * Real.sqrt S := by
    simpa [g, S, lemma77HorizontalGaussianCountConstant] using
      lemma77HorizontalGaussianProfile_tsum_le_sqrt ha s
  have hl_bound :
      (∑' r : ℕ, l r) ≤ lemma77HorizontalLinearCountConstant b := by
    simpa [l, lemma77HorizontalLinearCountConstant] using
      lemma77HorizontalLinearProfile_tsum_le hb s
  have hH : 0 ≤ H := by
    dsimp [H]
    positivity
  have hCH : 0 ≤ C * H := mul_nonneg hC hH
  have hG : 0 ≤ lemma77HorizontalGaussianCountConstant a :=
    lemma77HorizontalGaussianCountConstant_nonneg ha
  have hL : 0 ≤ lemma77HorizontalLinearCountConstant b :=
    lemma77HorizontalLinearCountConstant_nonneg hb
  have hHle : H ≤ 1 := by
    simpa [H, S] using lemma77_rpow_neg_half_one_add_le_one s
  have hHsqrt : H * Real.sqrt S = 1 := by
    simpa [H, S] using lemma77_rpow_neg_half_mul_sqrt_one_add s
  calc
    (∑' r : ℕ, lemma77HorizontalPointwiseKernel a b C s r) =
        C * H * ((∑' r : ℕ, g r) + ∑' r : ℕ, l r) := by
      calc
        (∑' r : ℕ, lemma77HorizontalPointwiseKernel a b C s r) =
            ∑' r : ℕ, C * H * (g r + l r) := by
          apply tsum_congr
          intro r
          simp [lemma77HorizontalPointwiseKernel, H, S, g, l]
        _ = C * H * ((∑' r : ℕ, g r) + ∑' r : ℕ, l r) := by
          rw [tsum_mul_left, hg.tsum_add hl]
    _ ≤ C * H *
        (lemma77HorizontalGaussianCountConstant a * Real.sqrt S +
          lemma77HorizontalLinearCountConstant b) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add hg_bound hl_bound) hCH
    _ = C * (lemma77HorizontalGaussianCountConstant a +
          H * lemma77HorizontalLinearCountConstant b) := by
      calc
        C * H *
            (lemma77HorizontalGaussianCountConstant a * Real.sqrt S +
              lemma77HorizontalLinearCountConstant b) =
            C * (lemma77HorizontalGaussianCountConstant a *
                (H * Real.sqrt S) +
              H * lemma77HorizontalLinearCountConstant b) := by ring
        _ = C * (lemma77HorizontalGaussianCountConstant a +
              H * lemma77HorizontalLinearCountConstant b) := by
          rw [hHsqrt, mul_one]
    _ ≤ C * (lemma77HorizontalGaussianCountConstant a +
          lemma77HorizontalLinearCountConstant b) := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact add_le_add le_rfl (mul_le_of_le_one_left hL hHle)

def lemma77CanonicalHorizontalDeviationEvent (s : ℕ) (t : ℝ) : Set ℕ :=
  {r | t ≤ |lemma77CenteredHorizontalDisplacement s r|}

def lemma77HorizontalDeviationTailEnvelope
    (a b C : ℝ) (s : ℕ) (t : ℝ) : ℝ :=
  C *
    (lemma77HorizontalGaussianCountConstant (a / 2) *
        Real.exp (-(a / 2) * (t ^ 2 / (1 + (s : ℝ)))) +
      lemma77HorizontalLinearCountConstant (b / 2) *
        Real.exp (-(b / 2) * t))

theorem lemma77HorizontalPointwiseKernel_le_tailProduct
    {a b C t : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 0 ≤ C)
    (ht : 0 ≤ t) {s r : ℕ}
    (hr : r ∈ lemma77CanonicalHorizontalDeviationEvent s t) :
    lemma77HorizontalPointwiseKernel a b C s r ≤
      C * ((1 + (s : ℝ)) ^ (-(1 / 2 : ℝ))) *
        (Real.exp (-(a / 2) * (t ^ 2 / (1 + (s : ℝ)))) *
            Real.exp (-(a / 2) *
              ((lemma77CenteredHorizontalDisplacement s r) ^ 2 /
                (1 + (s : ℝ)))) +
          Real.exp (-(b / 2) * t) *
            Real.exp (-(b / 2) *
              |lemma77CenteredHorizontalDisplacement s r|)) := by
  let x : ℝ := lemma77CenteredHorizontalDisplacement s r
  let S : ℝ := 1 + (s : ℝ)
  have hS : 0 < S := by positivity
  have htx : t ≤ |x| := by simpa [lemma77CanonicalHorizontalDeviationEvent, x] using hr
  have hsq : t ^ 2 ≤ x ^ 2 := by
    have := (sq_le_sq₀ ht (abs_nonneg x)).2 htx
    simpa [sq_abs] using this
  have hgauss_decay :
      Real.exp (-(a / 2) * (x ^ 2 / S)) ≤
        Real.exp (-(a / 2) * (t ^ 2 / S)) := by
    rw [Real.exp_le_exp]
    have hdiv : t ^ 2 / S ≤ x ^ 2 / S :=
      div_le_div_of_nonneg_right hsq hS.le
    nlinarith [mul_le_mul_of_nonneg_left hdiv (show 0 ≤ a / 2 by positivity)]
  have hlinear_decay :
      Real.exp (-(b / 2) * |x|) ≤ Real.exp (-(b / 2) * t) := by
    rw [Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left htx (show 0 ≤ b / 2 by positivity)]
  have hgauss_split :
      Real.exp (-a * (x ^ 2 / S)) =
        Real.exp (-(a / 2) * (x ^ 2 / S)) *
          Real.exp (-(a / 2) * (x ^ 2 / S)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hlinear_split :
      Real.exp (-b * |x|) =
        Real.exp (-(b / 2) * |x|) * Real.exp (-(b / 2) * |x|) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hgauss :
      Real.exp (-a * (x ^ 2 / S)) ≤
        Real.exp (-(a / 2) * (t ^ 2 / S)) *
          Real.exp (-(a / 2) * (x ^ 2 / S)) := by
    rw [hgauss_split]
    exact mul_le_mul_of_nonneg_right hgauss_decay (Real.exp_pos _).le
  have hlinear :
      Real.exp (-b * |x|) ≤
        Real.exp (-(b / 2) * t) * Real.exp (-(b / 2) * |x|) := by
    rw [hlinear_split]
    exact mul_le_mul_of_nonneg_right hlinear_decay (Real.exp_pos _).le
  unfold lemma77HorizontalPointwiseKernel
  dsimp [x, S] at hgauss hlinear ⊢
  exact mul_le_mul_of_nonneg_left
    (add_le_add hgauss hlinear)
    (mul_nonneg hC (by positivity))

theorem lemma77HorizontalPointwiseKernel_deviation_tsum_le
    {a b C t : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 0 ≤ C)
    (ht : 0 ≤ t) (s : ℕ) :
    (∑' r : ℕ,
      (lemma77CanonicalHorizontalDeviationEvent s t).indicator
        (fun r => lemma77HorizontalPointwiseKernel a b C s r) r) ≤
      lemma77HorizontalDeviationTailEnvelope a b C s t := by
  let S : ℝ := 1 + (s : ℝ)
  let H : ℝ := S ^ (-(1 / 2 : ℝ))
  let Eg : ℝ := Real.exp (-(a / 2) * (t ^ 2 / S))
  let El : ℝ := Real.exp (-(b / 2) * t)
  let g : ℕ → ℝ := fun r =>
    Real.exp (-(a / 2) *
      ((lemma77CenteredHorizontalDisplacement s r) ^ 2 / S))
  let l : ℕ → ℝ := fun r =>
    Real.exp (-(b / 2) * |lemma77CenteredHorizontalDisplacement s r|)
  let major : ℕ → ℝ := fun r => C * H * (Eg * g r + El * l r)
  have ha2 : 0 < a / 2 := by positivity
  have hb2 : 0 < b / 2 := by positivity
  have hg : Summable g := by
    simpa [g, S] using lemma77HorizontalGaussianProfile_summable ha2 s
  have hl : Summable l := by
    simpa [l] using lemma77HorizontalLinearProfile_summable hb2 s
  have hmajor : Summable major := by
    exact (((hg.mul_left Eg).add (hl.mul_left El)).mul_left (C * H))
  have hfiltered : Summable fun r : ℕ =>
      (lemma77CanonicalHorizontalDeviationEvent s t).indicator
        (fun r => lemma77HorizontalPointwiseKernel a b C s r) r :=
    (lemma77HorizontalPointwiseKernel_summable ha hb s).indicator _
  have hpoint : ∀ r : ℕ,
      (lemma77CanonicalHorizontalDeviationEvent s t).indicator
          (fun r => lemma77HorizontalPointwiseKernel a b C s r) r ≤
        major r := by
    intro r
    by_cases hr : r ∈ lemma77CanonicalHorizontalDeviationEvent s t
    · rw [Set.indicator_of_mem hr]
      simpa [major, H, S, Eg, El, g, l] using
        lemma77HorizontalPointwiseKernel_le_tailProduct ha hb hC ht hr
    · simp only [Set.indicator, hr, ite_false]
      unfold major
      positivity
  have hsum_le := hfiltered.tsum_le_tsum hpoint hmajor
  have hg_bound :
      (∑' r : ℕ, g r) ≤
        lemma77HorizontalGaussianCountConstant (a / 2) * Real.sqrt S := by
    simpa [g, S, lemma77HorizontalGaussianCountConstant] using
      lemma77HorizontalGaussianProfile_tsum_le_sqrt ha2 s
  have hl_bound :
      (∑' r : ℕ, l r) ≤
        lemma77HorizontalLinearCountConstant (b / 2) := by
    simpa [l, lemma77HorizontalLinearCountConstant] using
      lemma77HorizontalLinearProfile_tsum_le hb2 s
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hCH : 0 ≤ C * H := mul_nonneg hC hH
  have hEg : 0 ≤ Eg := (Real.exp_pos _).le
  have hEl : 0 ≤ El := (Real.exp_pos _).le
  have hG : 0 ≤ lemma77HorizontalGaussianCountConstant (a / 2) :=
    lemma77HorizontalGaussianCountConstant_nonneg ha2
  have hL : 0 ≤ lemma77HorizontalLinearCountConstant (b / 2) :=
    lemma77HorizontalLinearCountConstant_nonneg hb2
  have hHle : H ≤ 1 := by
    simpa [H, S] using lemma77_rpow_neg_half_one_add_le_one s
  have hHsqrt : H * Real.sqrt S = 1 := by
    simpa [H, S] using lemma77_rpow_neg_half_mul_sqrt_one_add s
  calc
    (∑' r : ℕ,
      (lemma77CanonicalHorizontalDeviationEvent s t).indicator
        (fun r => lemma77HorizontalPointwiseKernel a b C s r) r) ≤
        ∑' r : ℕ, major r := hsum_le
    _ = C * H * (Eg * (∑' r : ℕ, g r) + El * (∑' r : ℕ, l r)) := by
      unfold major
      rw [tsum_mul_left, (hg.mul_left Eg).tsum_add (hl.mul_left El),
        tsum_mul_left, tsum_mul_left]
    _ ≤ C * H *
        (Eg * (lemma77HorizontalGaussianCountConstant (a / 2) * Real.sqrt S) +
          El * lemma77HorizontalLinearCountConstant (b / 2)) := by
      apply mul_le_mul_of_nonneg_left _ hCH
      exact add_le_add
        (mul_le_mul_of_nonneg_left hg_bound hEg)
        (mul_le_mul_of_nonneg_left hl_bound hEl)
    _ = C *
        (lemma77HorizontalGaussianCountConstant (a / 2) * Eg +
          H * lemma77HorizontalLinearCountConstant (b / 2) * El) := by
      calc
        C * H *
            (Eg *
                (lemma77HorizontalGaussianCountConstant (a / 2) * Real.sqrt S) +
              El * lemma77HorizontalLinearCountConstant (b / 2)) =
            C *
              (lemma77HorizontalGaussianCountConstant (a / 2) * Eg *
                  (H * Real.sqrt S) +
                H * lemma77HorizontalLinearCountConstant (b / 2) * El) := by ring
        _ = C *
            (lemma77HorizontalGaussianCountConstant (a / 2) * Eg +
              H * lemma77HorizontalLinearCountConstant (b / 2) * El) := by
          rw [hHsqrt, mul_one]
    _ ≤ C *
        (lemma77HorizontalGaussianCountConstant (a / 2) * Eg +
          lemma77HorizontalLinearCountConstant (b / 2) * El) := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left hL hHle) hEl
    _ = lemma77HorizontalDeviationTailEnvelope a b C s t := by
      rfl

theorem pmf_toOuterMeasure_le_of_apply_le_ofReal
    {α : Type*} (p : PMF α) (E : Set α) (f : α → ℝ)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf : Summable (E.indicator f))
    (hpoint : ∀ x ∈ E, p x ≤ ENNReal.ofReal (f x)) :
    p.toOuterMeasure E ≤ ENNReal.ofReal (∑' x, E.indicator f x) := by
  classical
  rw [PMF.toOuterMeasure_apply]
  calc
    (∑' x : α, E.indicator (fun x => p x) x) ≤
        ∑' x : α, E.indicator (fun x => ENNReal.ofReal (f x)) x := by
      apply tsum_le_tsum
      intro x
      by_cases hx : x ∈ E
      · simp [Set.indicator, hx, hpoint x hx]
      · simp [Set.indicator, hx]
    _ = ∑' x : α, ENNReal.ofReal (E.indicator f x) := by
      apply tsum_congr
      intro x
      by_cases hx : x ∈ E <;> simp [Set.indicator, hx]
    _ = ENNReal.ofReal (∑' x : α, E.indicator f x) := by
      symm
      apply ENNReal.ofReal_tsum_of_nonneg
      · intro x
        by_cases hx : x ∈ E <;> simp [Set.indicator, hx, hf_nonneg]
      · exact hf

def lemma77CanonicalVerticalOvershootTailEvent (s T : ℕ) : Set (ℕ × ℤ) :=
  {x | (s : ℤ) + (T : ℤ) ≤ x.2}

private def lemma77VerticalOvershootTailEquiv (s T : ℕ) :
    ℕ × ℕ ≃ {x : ℕ × ℤ // x ∈ lemma77CanonicalVerticalOvershootTailEvent s T} where
  toFun x :=
    ⟨(x.1, (s : ℤ) + (T : ℤ) + (x.2 : ℤ)), by
      simp only [lemma77CanonicalVerticalOvershootTailEvent, Set.mem_ofPred_eq]
      omega⟩
  invFun x :=
    (x.1.1, (x.1.2 - (s : ℤ) - (T : ℤ)).toNat)
  left_inv x := by
    apply Prod.ext
    · rfl
    · simp only
      omega
  right_inv x := by
    rcases x with ⟨⟨r, ell⟩, hx⟩
    simp only [lemma77CanonicalVerticalOvershootTailEvent,
      Set.mem_ofPred_eq] at hx
    apply Subtype.ext
    change (r, (s : ℤ) + (T : ℤ) +
      (ell - (s : ℤ) - (T : ℤ)).toNat) = (r, ell)
    apply Prod.ext
    · rfl
    · simp only
      omega

theorem lemma77VerticalExponentialTail_summable
    {lambda : ℝ} (hlambda : 0 < lambda) (T : ℕ) :
    Summable fun u : ℕ =>
      Real.exp (-(lambda * (((T + u : ℕ) : ℝ)))) := by
  have hbase := lemma77ExpNegMulNat_summable hlambda
  have hscaled := hbase.mul_left
    (Real.exp (-(lambda * (T : ℝ))))
  convert hscaled using 1
  ext u
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem lemma77_tsum_exp_neg_log_21_div_20_from
    (T : ℕ) :
    (∑' u : ℕ,
      Real.exp
        (-(Real.log (21 / 20 : ℝ) * (((T + u : ℕ) : ℝ))))) =
      21 * Real.exp (-(Real.log (21 / 20 : ℝ) * (T : ℝ))) := by
  let lambda : ℝ := Real.log (21 / 20 : ℝ)
  have hlambda : 0 < lambda := by
    dsimp [lambda]
    exact Real.log_pos (by norm_num : (1 : ℝ) < 21 / 20)
  have hfactor :
      (∑' u : ℕ,
        Real.exp (-(lambda * (((T + u : ℕ) : ℝ))))) =
        Real.exp (-(lambda * (T : ℝ))) *
          ∑' u : ℕ, Real.exp (-(lambda * (u : ℝ))) := by
    calc
      (∑' u : ℕ,
          Real.exp (-(lambda * (((T + u : ℕ) : ℝ))))) =
          ∑' u : ℕ,
            Real.exp (-(lambda * (T : ℝ))) *
              Real.exp (-(lambda * (u : ℝ))) := by
        apply tsum_congr
        intro u
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      _ = Real.exp (-(lambda * (T : ℝ))) *
          ∑' u : ℕ, Real.exp (-(lambda * (u : ℝ))) := by
        rw [tsum_mul_left]
  rw [show Real.log (21 / 20 : ℝ) = lambda by rfl, hfactor,
    lemma77ExpNegMulNat_tsum hlambda]
  have hexp : Real.exp (-lambda) = 20 / 21 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : 0 < (21 / 20 : ℝ))]
    norm_num
  rw [hexp]
  norm_num
  ring

theorem lemma77PointwiseEndpointKernel_verticalTail_summable
    {a b C lambda : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hC : 0 ≤ C) (hlambda : 0 < lambda) (s T : ℕ) :
    Summable fun x : ℕ × ℤ =>
      (lemma77CanonicalVerticalOvershootTailEvent s T).indicator
        (fun x => lemma77PointwiseEndpointKernel
          a b C lambda s x.1 (relativeVerticalOvershoot s x.2)) x := by
  let E : Set (ℕ × ℤ) := lemma77CanonicalVerticalOvershootTailEvent s T
  let f : ℕ × ℤ → ℝ := fun x =>
    lemma77PointwiseEndpointKernel
      a b C lambda s x.1 (relativeVerticalOvershoot s x.2)
  let h : ℕ → ℝ := fun r => lemma77HorizontalPointwiseKernel a b C s r
  let v : ℕ → ℝ := fun u =>
    Real.exp (-(lambda * (((T + u : ℕ) : ℝ))))
  have hh : Summable h := by
    simpa [h] using lemma77HorizontalPointwiseKernel_summable ha hb s (C := C)
  have hv : Summable v := by
    simpa [v] using lemma77VerticalExponentialTail_summable hlambda T
  have hh_nonneg : ∀ r, 0 ≤ h r := by
    intro r
    unfold h lemma77HorizontalPointwiseKernel
    positivity
  have hv_nonneg : ∀ u, 0 ≤ v u := fun _ => (Real.exp_pos _).le
  have hprod : Summable fun x : ℕ × ℕ => h x.1 * v x.2 :=
    hh.mul_of_nonneg hv hh_nonneg hv_nonneg
  have hcomp : Summable
      ((fun x : {x : ℕ × ℤ // x ∈ E} => f x.1) ∘
        lemma77VerticalOvershootTailEquiv s T) := by
    convert hprod using 1
    ext x
    unfold f h v
    simp only [Function.comp_apply]
    have hover :
        relativeVerticalOvershoot s
            ((s : ℤ) + (T : ℤ) + (x.2 : ℤ)) =
          ((T + x.2 : ℕ) : ℤ) := by
      unfold relativeVerticalOvershoot
      omega
    change lemma77PointwiseEndpointKernel a b C lambda s x.1
        (relativeVerticalOvershoot s
          ((s : ℤ) + (T : ℤ) + (x.2 : ℤ))) =
      lemma77HorizontalPointwiseKernel a b C s x.1 *
        Real.exp (-(lambda * (((T + x.2 : ℕ) : ℝ))))
    rw [hover]
    have hcast : ((((T + x.2 : ℕ) : ℤ) : ℝ)) =
        (T : ℝ) + (x.2 : ℝ) := by norm_cast
    unfold lemma77PointwiseEndpointKernel lemma77HorizontalPointwiseKernel
    rw [hcast]
    simp only [Nat.cast_add]
    ring_nf
  have hsub : Summable (fun x : {x : ℕ × ℤ // x ∈ E} => f x.1) :=
    (lemma77VerticalOvershootTailEquiv s T).summable_iff.mp hcomp
  have hindicator : Summable (E.indicator f) :=
    summable_subtype_iff_indicator.mp hsub
  simpa [E, f] using hindicator

theorem lemma77PointwiseEndpointKernel_verticalTail_tsum_eq
    {a b C lambda : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hC : 0 ≤ C) (hlambda : 0 < lambda) (s T : ℕ) :
    (∑' x : ℕ × ℤ,
      (lemma77CanonicalVerticalOvershootTailEvent s T).indicator
        (fun x => lemma77PointwiseEndpointKernel
          a b C lambda s x.1 (relativeVerticalOvershoot s x.2)) x) =
      (∑' r : ℕ, lemma77HorizontalPointwiseKernel a b C s r) *
        (∑' u : ℕ,
          Real.exp (-(lambda * (((T + u : ℕ) : ℝ))))) := by
  let E : Set (ℕ × ℤ) := lemma77CanonicalVerticalOvershootTailEvent s T
  let f : ℕ × ℤ → ℝ := fun x =>
    lemma77PointwiseEndpointKernel
      a b C lambda s x.1 (relativeVerticalOvershoot s x.2)
  let h : ℕ → ℝ := fun r => lemma77HorizontalPointwiseKernel a b C s r
  let v : ℕ → ℝ := fun u =>
    Real.exp (-(lambda * (((T + u : ℕ) : ℝ))))
  have hh : Summable h := by
    simpa [h] using lemma77HorizontalPointwiseKernel_summable ha hb s (C := C)
  have hv : Summable v := by
    simpa [v] using lemma77VerticalExponentialTail_summable hlambda T
  have hh_nonneg : ∀ r, 0 ≤ h r := by
    intro r
    unfold h lemma77HorizontalPointwiseKernel
    positivity
  have hv_nonneg : ∀ u, 0 ≤ v u := fun _ => (Real.exp_pos _).le
  have hprod : Summable fun x : ℕ × ℕ => h x.1 * v x.2 :=
    hh.mul_of_nonneg hv hh_nonneg hv_nonneg
  calc
    (∑' x : ℕ × ℤ, E.indicator f x) =
        ∑' x : {x : ℕ × ℤ // x ∈ E}, f x.1 := by
      exact (tsum_subtype E f).symm
    _ = ∑' x : ℕ × ℕ,
        f ((lemma77VerticalOvershootTailEquiv s T x).1) :=
      ((lemma77VerticalOvershootTailEquiv s T).tsum_eq
        (fun x : {x : ℕ × ℤ // x ∈ E} => f x.1)).symm
    _ = ∑' x : ℕ × ℕ, h x.1 * v x.2 := by
      apply tsum_congr
      intro x
      unfold f h v
      have hover :
          relativeVerticalOvershoot s
              ((s : ℤ) + (T : ℤ) + (x.2 : ℤ)) =
            ((T + x.2 : ℕ) : ℤ) := by
        unfold relativeVerticalOvershoot
        omega
      change lemma77PointwiseEndpointKernel a b C lambda s x.1
          (relativeVerticalOvershoot s
            ((s : ℤ) + (T : ℤ) + (x.2 : ℤ))) =
        lemma77HorizontalPointwiseKernel a b C s x.1 *
          Real.exp (-(lambda * (((T + x.2 : ℕ) : ℝ))))
      rw [hover]
      have hcast : ((((T + x.2 : ℕ) : ℤ) : ℝ)) =
          (T : ℝ) + (x.2 : ℝ) := by norm_cast
      unfold lemma77PointwiseEndpointKernel lemma77HorizontalPointwiseKernel
      rw [hcast]
      simp only [Nat.cast_add]
      ring_nf
    _ = (∑' r : ℕ, h r) * (∑' u : ℕ, v u) := by
      rw [hprod.tsum_prod' (fun r => hv.mul_left (h r))]
      simp_rw [tsum_mul_left]
      rw [tsum_mul_right]
    _ = (∑' r : ℕ, lemma77HorizontalPointwiseKernel a b C s r) *
        (∑' u : ℕ,
          Real.exp (-(lambda * (((T + u : ℕ) : ℝ))))) := by
      rfl

def lemma77VerticalOvershootTailEnvelope
    (a b C : ℝ) (T : ℕ) : ℝ :=
  21 * C *
    (lemma77HorizontalGaussianCountConstant a +
      lemma77HorizontalLinearCountConstant b) *
    Real.exp (-(Real.log (21 / 20 : ℝ) * (T : ℝ)))

theorem lemma77PointwiseEndpointKernel_verticalTail_tsum_le
    {a b C : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 0 ≤ C)
    (s T : ℕ) :
    (∑' x : ℕ × ℤ,
      (lemma77CanonicalVerticalOvershootTailEvent s T).indicator
        (fun x => lemma77PointwiseEndpointKernel
          a b C (Real.log (21 / 20 : ℝ)) s x.1
            (relativeVerticalOvershoot s x.2)) x) ≤
      lemma77VerticalOvershootTailEnvelope a b C T := by
  have hlambda : 0 < Real.log (21 / 20 : ℝ) :=
    Real.log_pos (by norm_num : (1 : ℝ) < 21 / 20)
  rw [lemma77PointwiseEndpointKernel_verticalTail_tsum_eq
    ha hb hC hlambda s T,
    lemma77_tsum_exp_neg_log_21_div_20_from]
  have hhorizontal := lemma77HorizontalPointwiseKernel_tsum_le ha hb hC s
  have hexp_nonneg :
      0 ≤ 21 * Real.exp
        (-(Real.log (21 / 20 : ℝ) * (T : ℝ))) := by positivity
  calc
    (∑' r : ℕ, lemma77HorizontalPointwiseKernel a b C s r) *
        (21 * Real.exp
          (-(Real.log (21 / 20 : ℝ) * (T : ℝ)))) ≤
      (C * (lemma77HorizontalGaussianCountConstant a +
          lemma77HorizontalLinearCountConstant b)) *
        (21 * Real.exp
          (-(Real.log (21 / 20 : ℝ) * (T : ℝ)))) :=
      mul_le_mul_of_nonneg_right hhorizontal hexp_nonneg
    _ = lemma77VerticalOvershootTailEnvelope a b C T := by
      unfold lemma77VerticalOvershootTailEnvelope
      ring

theorem lemma77_threeFifths_sq_div_one_add_ge_half_oneFifth
    {x : ℝ} (hx : 1 ≤ x) :
    (1 / 2 : ℝ) * x ^ (1 / 5 : ℝ) ≤
      (x ^ (3 / 5 : ℝ)) ^ 2 / (1 + x) := by
  have hx0 : 0 ≤ x := le_trans zero_le_one hx
  have hxp : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hy : 0 ≤ x ^ (1 / 5 : ℝ) := Real.rpow_nonneg hx0 _
  have hden : 0 < 1 + x := by linarith
  have hratio :
      (1 / 2 : ℝ) * x ^ (1 / 5 : ℝ) ≤
        (x * x ^ (1 / 5 : ℝ)) / (1 + x) := by
    rw [le_div_iff₀ hden]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) hy]
  have hpow :
      (x ^ (3 / 5 : ℝ)) ^ 2 = x * x ^ (1 / 5 : ℝ) := by
    calc
      (x ^ (3 / 5 : ℝ)) ^ 2 =
          (x ^ (3 / 5 : ℝ)) ^ (2 : ℝ) := by
        exact (Real.rpow_natCast (x ^ (3 / 5 : ℝ)) 2).symm
      _ = x ^ ((3 / 5 : ℝ) * 2) := by
        rw [← Real.rpow_mul hx0]
      _ = x ^ (1 + (1 / 5 : ℝ)) := by norm_num
      _ = x ^ 1 * x ^ (1 / 5 : ℝ) := Real.rpow_add hxp 1 (1 / 5)
      _ = x * x ^ (1 / 5 : ℝ) := by simp
  rwa [hpow]

end TaoSection7Lemma77

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.CanonicalFirstPassageLocalizedMass
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Lemma77

theorem pmf_compl_union_toReal_ge_half
    {α : Type*} (p : PMF α) (H V : Set α)
    (hH : (p.toOuterMeasure H).toReal ≤ 1 / 4)
    (hV : (p.toOuterMeasure V).toReal ≤ 1 / 4) :
    (1 / 2 : ℝ) ≤ (p.toOuterMeasure ((H ∪ V)ᶜ)).toReal := by
  have huniv : p.toOuterMeasure Set.univ = 1 :=
    (p.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)
  have hfinite (E : Set α) : p.toOuterMeasure E ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    calc
      p.toOuterMeasure E ≤ p.toOuterMeasure Set.univ :=
        p.toOuterMeasure.mono (Set.subset_univ E)
      _ = 1 := huniv
  have hbad : (p.toOuterMeasure (H ∪ V)).toReal ≤ 1 / 2 := by
    have hu := MeasureTheory.measure_union_le (μ := p.toOuterMeasure) H V
    have hu' :
        (p.toOuterMeasure (H ∪ V)).toReal ≤
          (p.toOuterMeasure H + p.toOuterMeasure V).toReal :=
      ENNReal.toReal_mono
        (ENNReal.add_ne_top.2 ⟨hfinite H, hfinite V⟩) hu
    rw [ENNReal.toReal_add (hfinite H) (hfinite V)] at hu'
    linarith
  have hcar : p.toOuterMeasure.IsCaratheodory (H ∪ V) := by
    change @MeasurableSet α p.toOuterMeasure.caratheodory (H ∪ V)
    rw [PMF.toOuterMeasure_caratheodory]
    trivial
  have hsplitENN :
      p.toOuterMeasure Set.univ =
        p.toOuterMeasure (Set.univ ∩ (H ∪ V)) +
          p.toOuterMeasure (Set.univ \ (H ∪ V)) :=
    hcar Set.univ
  have hsplit :
      1 = (p.toOuterMeasure (H ∪ V)).toReal +
        (p.toOuterMeasure ((H ∪ V)ᶜ)).toReal := by
    have h := congrArg ENNReal.toReal hsplitENN
    simpa [huniv, ENNReal.toReal_add, hfinite, Set.sdiff_eq] using h
  linarith

def lemma77CanonicalLocalizedEndpointEvent
    (s B : ℕ) : Set (ℕ × ℤ) :=
  {x |
    |lemma77CenteredHorizontalDisplacement s x.1| <
      (B : ℝ) * Real.sqrt (1 + (s : ℝ)) ∧
    x.2 < (s : ℤ) + (B : ℤ)}

end TaoSection7Lemma77

end

end Tao

end Erdos1135
end
