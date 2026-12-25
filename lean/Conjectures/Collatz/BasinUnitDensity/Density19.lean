import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.Collatz.BasinUnitDensity.Density18

/- Copyright 2026 Lech Mazur, licensed under Apache-2.0.
Adapted for version 4.36. Imports, grouping and proofs have changed.
See Density01 for the source, license and attribution notices. -/

-- Upstream module Erdos1135.Tao.Renewal.QEndpointFreshCount
section
namespace Erdos1135

namespace Tao

noncomputable section

theorem taoSection7QPrefixFactor_take_eq_exp_windowWhiteCount
    (epsilon : ℝ)
    (W : TaoSection7RenewalPoint → Prop) [DecidablePred W]
    (start : TaoSection7RenewalPoint)
    (fresh : List TaoSection7RenewalPoint) (P : ℕ)
    (hP : P ≤ fresh.length) :
    taoSection7QPrefixFactor epsilon W start (fresh.take P) =
      Real.exp (-(epsilon ^ 3) *
        (taoSection7Case3WindowWhiteCount
          (fun p => W (taoSection7RenewalPathPoint start fresh p)) P : ℝ)) := by
  induction P generalizing start fresh with
  | zero =>
      simp [taoSection7Case3WindowWhiteCount]
  | succ P ih =>
      cases fresh with
      | nil =>
          simp at hP
      | cons h fresh =>
          have hP' : P ≤ fresh.length := by
            simpa using hP
          have hcount :
              taoSection7Case3WindowWhiteCount
                  (fun p =>
                    W (taoSection7RenewalPathPoint start (h :: fresh) p))
                  (P + 1) =
                taoSection7QWhiteIndicator W start +
                  taoSection7Case3WindowWhiteCount
                    (fun p =>
                      W (taoSection7RenewalPathPoint (start + h) fresh p))
                    P := by
            unfold taoSection7Case3WindowWhiteCount
            rw [Finset.sum_range_succ']
            simp only [taoSection7RenewalPathPoint_zero,
              taoSection7RenewalPathPoint_cons_succ,
              taoSection7QWhiteIndicator]
            by_cases hW : W start <;> simp [hW, Nat.add_comm]
          rw [List.take_succ_cons, taoSection7QPrefixFactor_cons,
            ih (start := start + h) (fresh := fresh) hP',
            taoSection7QWhiteFactor_eq_exp_indicator,
            ← Real.exp_add, hcount, Nat.cast_add]
          congr 1
          ring

open TaoSection7Lemma77

local instance (p : Prop) : Decidable p := Classical.propDecidable p

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

theorem lemma79CanonicalEndpointFreshPMF_sourcePrefixFactor_eq_exp_windowWhiteCount
    {n J P : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {entry : TaoSection7RenewalPoint} {gap : ℕ}
    {atom : (ℕ × ℤ) × List TaoSection7RenewalPoint}
    (hPJ : P ≤ J)
    (hne : lemma79CanonicalEndpointFreshPMF J entry gap atom ≠ 0) :
    taoSection7QPrefixFactor epsilon
        (taoSection7SourceActualW n xi epsilon)
        (lemma79EndpointFreshOrigin entry atom) (atom.2.take P) =
      Real.exp (-(epsilon ^ 3) *
        (taoSection7Case3WindowWhiteCount
          (taoSection7Case3SourceCutoffPointW
            (lemma79EndpointFreshPointAt entry atom)
            n xi epsilon (n / 2)) P : ℝ)) := by
  classical
  have hlength :=
    (lemma79CanonicalEndpointFreshPMF_nonzero_support hne).2.2
  have hP : P ≤ atom.2.length := by omega
  have hcount :
      taoSection7Case3WindowWhiteCount
          (fun p =>
            taoSection7SourceActualW n xi epsilon
              (taoSection7RenewalPathPoint
                (lemma79EndpointFreshOrigin entry atom) atom.2 p)) P =
        taoSection7Case3WindowWhiteCount
          (taoSection7Case3SourceCutoffPointW
            (lemma79EndpointFreshPointAt entry atom)
            n xi epsilon (n / 2)) P := by
    apply taoSection7Case3WindowWhiteCount_congr_range
    intro p _hp
    simpa [lemma79EndpointFreshPointAt] using!
      (taoSection7Case3_sourceActualW_iff_sourceCutoffPointW_toPoint
        (renewalAt := fun q =>
          taoSection7RenewalPathPoint
            (lemma79EndpointFreshOrigin entry atom) atom.2 q)
        (n := n) (p := p) (xi := xi) (epsilon := epsilon))
  rw [taoSection7QPrefixFactor_take_eq_exp_windowWhiteCount
    epsilon (taoSection7SourceActualW n xi epsilon)
    (lemma79EndpointFreshOrigin entry atom) atom.2 P hP, hcount]

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QFiniteIteration
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable section

noncomputable def taoSection7HoldListQContinuationExpectation
    (P : ℕ) (epsilon : ℝ)
    (W : TaoSection7RenewalPoint -> Prop)
    (Q : TaoSection7RenewalPoint -> ℝ)
    (start : TaoSection7RenewalPoint) : ℝ :=
  ∑' pre : List TaoSection7RenewalPoint,
    (taoSection7HoldListPMF P pre).toReal *
      (taoSection7QPrefixFactor epsilon W start pre *
        Q (taoSection7RenewalPathPoint start pre P))

theorem taoSection7HoldListQContinuationExpectation_summable
    {P : ℕ} {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (W : TaoSection7RenewalPoint -> Prop)
    {Q : TaoSection7RenewalPoint -> ℝ}
    (hQ : TaoSection7QBounded01 Q)
    (start : TaoSection7RenewalPoint) :
    Summable fun pre : List TaoSection7RenewalPoint =>
      (taoSection7HoldListPMF P pre).toReal *
        (taoSection7QPrefixFactor epsilon W start pre *
          Q (taoSection7RenewalPathPoint start pre P)) := by
  refine Summable.of_norm_bounded
    (taoSection7HoldListPMF_summable_toReal P) ?_
  intro pre
  have hmass : 0 ≤ (taoSection7HoldListPMF P pre).toReal :=
    ENNReal.toReal_nonneg
  have hpref0 := taoSection7QPrefixFactor_nonneg epsilon W start pre
  have hpref1 := taoSection7QPrefixFactor_le_one hepsilon W start pre
  have hq := hQ (taoSection7RenewalPathPoint start pre P)
  have hproduct0 :
      0 ≤ taoSection7QPrefixFactor epsilon W start pre *
        Q (taoSection7RenewalPathPoint start pre P) :=
    mul_nonneg hpref0 hq.1
  have hproduct1 :
      taoSection7QPrefixFactor epsilon W start pre *
          Q (taoSection7RenewalPathPoint start pre P) ≤
        1 := by
    calc
      _ ≤ 1 * 1 := mul_le_mul hpref1 hq.2 hq.1 (by norm_num)
      _ = 1 := by norm_num
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hmass,
    abs_of_nonneg hproduct0]
  simpa using mul_le_mul_of_nonneg_left hproduct1 hmass

theorem taoSection7HoldPMF_mul_holdListPMF_mul_QContinuation_summable
    {P : ℕ} {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (W : TaoSection7RenewalPoint -> Prop)
    {Q : TaoSection7RenewalPoint -> ℝ}
    (hQ : TaoSection7QBounded01 Q)
    (start : TaoSection7RenewalPoint) :
    Summable fun x : TaoSection7RenewalPoint ×
        List TaoSection7RenewalPoint =>
      (taoSection7HoldPMF x.1).toReal *
        (taoSection7HoldListPMF P x.2).toReal *
        (taoSection7QPrefixFactor epsilon W (start + x.1) x.2 *
          Q (taoSection7RenewalPathPoint (start + x.1) x.2 P)) := by
  have hmass := taoSection7HoldPMF_mul_holdListPMF_summable_toReal P
  refine Summable.of_norm_bounded hmass ?_
  intro x
  have hm0 :
      0 ≤ (taoSection7HoldPMF x.1).toReal *
        (taoSection7HoldListPMF P x.2).toReal :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hpref0 :=
    taoSection7QPrefixFactor_nonneg epsilon W (start + x.1) x.2
  have hpref1 :=
    taoSection7QPrefixFactor_le_one hepsilon W (start + x.1) x.2
  have hq := hQ (taoSection7RenewalPathPoint (start + x.1) x.2 P)
  have hproduct0 :
      0 ≤ taoSection7QPrefixFactor epsilon W (start + x.1) x.2 *
        Q (taoSection7RenewalPathPoint (start + x.1) x.2 P) :=
    mul_nonneg hpref0 hq.1
  have hproduct1 :
      taoSection7QPrefixFactor epsilon W (start + x.1) x.2 *
          Q (taoSection7RenewalPathPoint (start + x.1) x.2 P) ≤
        1 := by
    calc
      _ ≤ 1 * 1 := mul_le_mul hpref1 hq.2 hq.1 (by norm_num)
      _ = 1 := by norm_num
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hm0,
    abs_of_nonneg hproduct0]
  simpa using mul_le_mul_of_nonneg_left hproduct1 hm0

theorem taoSection7HoldListQContinuationExpectation_succ
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (P : ℕ) (W : TaoSection7RenewalPoint -> Prop)
    {Q : TaoSection7RenewalPoint -> ℝ}
    (hQ : TaoSection7QBounded01 Q)
    (start : TaoSection7RenewalPoint) :
    taoSection7HoldListQContinuationExpectation
        (P + 1) epsilon W Q start =
      taoSection7QWhiteFactor epsilon W start *
        taoSection7HoldExpectationFull
          (fun h => taoSection7HoldListQContinuationExpectation
            P epsilon W Q (start + h)) := by
  unfold taoSection7HoldListQContinuationExpectation
  unfold taoSection7HoldExpectationFull
  have hnil :
      (taoSection7HoldListPMF (P + 1)
          ([] : List TaoSection7RenewalPoint)).toReal *
          (taoSection7QPrefixFactor epsilon W start [] *
            Q (taoSection7RenewalPathPoint start [] (P + 1))) = 0 := by
    rw [taoSection7HoldListPMF_succ_apply_nil]
    simp
  calc
    (∑' pre : List TaoSection7RenewalPoint,
        (taoSection7HoldListPMF (P + 1) pre).toReal *
          (taoSection7QPrefixFactor epsilon W start pre *
            Q (taoSection7RenewalPathPoint start pre (P + 1)))) =
        ∑' x : TaoSection7RenewalPoint ×
            List TaoSection7RenewalPoint,
          (taoSection7HoldListPMF (P + 1) (x.1 :: x.2)).toReal *
            (taoSection7QPrefixFactor epsilon W start (x.1 :: x.2) *
              Q (taoSection7RenewalPathPoint
                start (x.1 :: x.2) (P + 1))) := by
      exact taoSection7_tsum_list_eq_tsum_cons_of_nil_zero hnil
    _ = ∑' x : TaoSection7RenewalPoint ×
            List TaoSection7RenewalPoint,
          taoSection7QWhiteFactor epsilon W start *
            ((taoSection7HoldPMF x.1).toReal *
              (taoSection7HoldListPMF P x.2).toReal *
              (taoSection7QPrefixFactor epsilon W (start + x.1) x.2 *
                Q (taoSection7RenewalPathPoint
                  (start + x.1) x.2 P))) := by
      apply tsum_congr
      intro x
      rw [taoSection7HoldListPMF_succ_apply_cons,
        ENNReal.toReal_mul, taoSection7QPrefixFactor_cons,
        taoSection7RenewalPathPoint_cons_succ]
      ring
    _ = taoSection7QWhiteFactor epsilon W start *
          (∑' x : TaoSection7RenewalPoint ×
              List TaoSection7RenewalPoint,
            (taoSection7HoldPMF x.1).toReal *
              (taoSection7HoldListPMF P x.2).toReal *
              (taoSection7QPrefixFactor epsilon W (start + x.1) x.2 *
                Q (taoSection7RenewalPathPoint
                  (start + x.1) x.2 P))) := by
      rw [tsum_mul_left]
    _ = taoSection7QWhiteFactor epsilon W start *
          (∑' h : TaoSection7RenewalPoint,
            (taoSection7HoldPMF h).toReal *
              (∑' pre : List TaoSection7RenewalPoint,
                (taoSection7HoldListPMF P pre).toReal *
                  (taoSection7QPrefixFactor epsilon W (start + h) pre *
                    Q (taoSection7RenewalPathPoint
                      (start + h) pre P)))) := by
      congr 1
      have hsum :=
        taoSection7HoldPMF_mul_holdListPMF_mul_QContinuation_summable
          (P := P) hepsilon W hQ start
      have hfiber : ∀ h : TaoSection7RenewalPoint,
          Summable fun pre : List TaoSection7RenewalPoint =>
            (taoSection7HoldPMF h).toReal *
              (taoSection7HoldListPMF P pre).toReal *
              (taoSection7QPrefixFactor epsilon W (start + h) pre *
                Q (taoSection7RenewalPathPoint
                  (start + h) pre P)) := by
        intro h
        have hterm :=
          taoSection7HoldListQContinuationExpectation_summable
            (P := P) hepsilon W hQ (start + h)
        simpa [mul_assoc] using
          hterm.mul_left (taoSection7HoldPMF h).toReal
      rw [Summable.tsum_prod' hsum hfiber]
      apply tsum_congr
      intro h
      simpa [mul_assoc] using
        (tsum_mul_left
          (a := (taoSection7HoldPMF h).toReal)
          (f := fun pre : List TaoSection7RenewalPoint =>
            (taoSection7HoldListPMF P pre).toReal *
              (taoSection7QPrefixFactor epsilon W (start + h) pre *
                Q (taoSection7RenewalPathPoint (start + h) pre P))))
    _ = taoSection7QWhiteFactor epsilon W start *
          (∑' h : TaoSection7RenewalPoint,
            (taoSection7HoldPMF h).toReal *
              (∑' pre : List TaoSection7RenewalPoint,
                (taoSection7HoldListPMF P pre).toReal *
                  (taoSection7QPrefixFactor epsilon W (start + h) pre *
                    Q (taoSection7RenewalPathPoint
                      (start + h) pre P)))) := rfl

theorem taoSection7HoldListQContinuationExpectation_zero
    (epsilon : ℝ) (W : TaoSection7RenewalPoint -> Prop)
    (Q : TaoSection7RenewalPoint -> ℝ)
    (start : TaoSection7RenewalPoint) :
    taoSection7HoldListQContinuationExpectation
        0 epsilon W Q start = Q start := by
  unfold taoSection7HoldListQContinuationExpectation
  rw [tsum_eq_single ([] : List TaoSection7RenewalPoint)]
  · simp [taoSection7HoldListPMF_zero_apply_nil]
  · intro pre hpre
    cases pre with
    | nil => exact (hpre rfl).elim
    | cons h hs =>
        rw [taoSection7HoldListPMF_zero_apply_cons]
        simp

theorem taoSection7ActualQ_eq_holdListQContinuationExpectation
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    {W : TaoSection7RenewalPoint -> Prop}
    {Q : TaoSection7RenewalPoint -> ℝ}
    (hQ : TaoSection7ActualQFiniteLimitStatement epsilon W Q)
    (P : ℕ) (start : TaoSection7RenewalPoint) :
    Q start =
      taoSection7HoldListQContinuationExpectation
        P epsilon W Q start := by
  have hQ01 : TaoSection7QBounded01 Q := fun p =>
    ⟨taoSection7ActualQ_nonneg_of_finiteLimit hQ p,
      taoSection7ActualQ_le_one_of_finiteLimit hepsilon hQ p⟩
  induction P generalizing start with
  | zero =>
      exact
        (taoSection7HoldListQContinuationExpectation_zero
          epsilon W Q start).symm
  | succ P ih =>
      calc
        Q start = taoSection7QWhiteFactor epsilon W start *
            taoSection7HoldExpectationFull (fun h => Q (start + h)) := by
          simpa [taoSection7FullHoldQRecursionRHS] using
            (taoSection7ActualQ_fullHoldQRecursion_of_finiteLimit
              hepsilon hQ start)
        _ = taoSection7QWhiteFactor epsilon W start *
            taoSection7HoldExpectationFull
              (fun h => taoSection7HoldListQContinuationExpectation
                P epsilon W Q (start + h)) := by
          congr 1
          apply congrArg taoSection7HoldExpectationFull
          funext h
          exact ih (start + h)
        _ = taoSection7HoldListQContinuationExpectation
              (P + 1) epsilon W Q start :=
          (taoSection7HoldListQContinuationExpectation_succ
            hepsilon P W hQ01 start).symm

theorem taoSection7HoldListQContinuationExpectation_eq_master_of_le
    {P J : ℕ} (hPJ : P ≤ J)
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (W : TaoSection7RenewalPoint -> Prop)
    {Q : TaoSection7RenewalPoint -> ℝ}
    (hQ : TaoSection7QBounded01 Q)
    (start : TaoSection7RenewalPoint) :
    taoSection7HoldListQContinuationExpectation P epsilon W Q start =
      ∑' full : List TaoSection7RenewalPoint,
        (taoSection7HoldListPMF J full).toReal *
          (taoSection7QPrefixFactor epsilon W start (full.take P) *
            Q (taoSection7RenewalPathPoint start full P)) := by
  let F : List TaoSection7RenewalPoint -> ℝ := fun pre =>
    taoSection7QPrefixFactor epsilon W start pre *
      Q (taoSection7RenewalPathPoint start pre P)
  have hF0 : ∀ pre, 0 ≤ F pre := by
    intro pre
    exact mul_nonneg
      (taoSection7QPrefixFactor_nonneg epsilon W start pre)
      (hQ (taoSection7RenewalPathPoint start pre P)).1
  have hF1 : ∀ pre, F pre ≤ 1 := by
    intro pre
    have hpref1 :=
      taoSection7QPrefixFactor_le_one hepsilon W start pre
    have hq := hQ (taoSection7RenewalPathPoint start pre P)
    calc
      F pre ≤ 1 * 1 := by
        exact mul_le_mul hpref1 hq.2 hq.1 (by norm_num)
      _ = 1 := by norm_num
  have htransport :=
    pmf_map_weighted_tsum_toReal_eq_of_bounded01
      (taoSection7HoldListPMF J)
      (fun full : List TaoSection7RenewalPoint => full.take P)
      F hF0 hF1
  calc
    taoSection7HoldListQContinuationExpectation P epsilon W Q start =
        ∑' pre : List TaoSection7RenewalPoint,
          (taoSection7HoldListPMF P pre).toReal * F pre := rfl
    _ = ∑' pre : List TaoSection7RenewalPoint,
          (((taoSection7HoldListPMF J).map
            (fun full : List TaoSection7RenewalPoint => full.take P)) pre).toReal *
              F pre := by
        rw [taoSection7HoldListPMF_map_take_eq_of_le hPJ]
    _ = ∑' full : List TaoSection7RenewalPoint,
          (taoSection7HoldListPMF J full).toReal * F (full.take P) :=
        htransport.2.2
    _ = ∑' full : List TaoSection7RenewalPoint,
          (taoSection7HoldListPMF J full).toReal *
            (taoSection7QPrefixFactor epsilon W start (full.take P) *
              Q (taoSection7RenewalPathPoint start full P)) := by
        apply tsum_congr
        intro full
        dsimp [F]
        rw [show taoSection7RenewalPathPoint start (full.take P) P =
            taoSection7RenewalPathPoint start full P by
          exact taoSection7RenewalPathPoint_take_eq_of_le
            start full P P le_rfl]

theorem taoSection7ActualQ_eq_holdListQContinuationExpectation_master_of_le
    {P J : ℕ} (hPJ : P ≤ J)
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    {W : TaoSection7RenewalPoint -> Prop}
    {Q : TaoSection7RenewalPoint -> ℝ}
    (hQ : TaoSection7ActualQFiniteLimitStatement epsilon W Q)
    (start : TaoSection7RenewalPoint) :
    Q start =
      ∑' full : List TaoSection7RenewalPoint,
        (taoSection7HoldListPMF J full).toReal *
          (taoSection7QPrefixFactor epsilon W start (full.take P) *
            Q (taoSection7RenewalPathPoint start full P)) := by
  have hQ01 : TaoSection7QBounded01 Q := fun p =>
    ⟨taoSection7ActualQ_nonneg_of_finiteLimit hQ p,
      taoSection7ActualQ_le_one_of_finiteLimit hepsilon hQ p⟩
  calc
    Q start = taoSection7HoldListQContinuationExpectation
        P epsilon W Q start :=
      taoSection7ActualQ_eq_holdListQContinuationExpectation
        hepsilon hQ P start
    _ = _ :=
      taoSection7HoldListQContinuationExpectation_eq_master_of_le
        hPJ hepsilon W hQ01 start

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.SourceActualQIteration
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable section

theorem taoSection7SourceActualQ_eq_holdListContinuation_master_of_le
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon)
    {P J : ℕ} (hPJ : P ≤ J)
    (start : TaoSection7RenewalPoint) :
    taoSection7SourceActualQ n xi epsilon start =
      ∑' full : List TaoSection7RenewalPoint,
        (taoSection7HoldListPMF J full).toReal *
          (taoSection7QPrefixFactor epsilon
              (taoSection7SourceActualW n xi epsilon)
              start (full.take P) *
            taoSection7SourceActualQ n xi epsilon
              (taoSection7RenewalPathPoint start full P)) := by
  exact taoSection7ActualQ_eq_holdListQContinuationExpectation_master_of_le
    hPJ hepsilon (taoSection7SourceActualQ_finiteLimit hepsilon) start

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QEndpointFreshTower
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

open TaoSection7Case3SourceStoppingRun.Lemma79TailExpectation

theorem taoSection7PMFExpectation_bind_pair_eq
    {Pre Tail : Type*} (pi : PMF Pre) (tau : PMF Tail)
    (F : Pre → Tail → ℝ)
    (hF0 : ∀ pre tail, 0 ≤ F pre tail)
    (hF1 : ∀ pre tail, F pre tail ≤ 1) :
    taoSection7PMFExpectation
        (pi.bind fun pre => tau.map fun tail => (pre, tail))
        (fun pair => F pair.1 pair.2) =
      ∑' pre, (pi pre).toReal *
        ∑' tail, (tau tail).toReal * F pre tail := by
  let mu := pi.bind fun pre => tau.map fun tail => (pre, tail)
  let payload : Pre × Tail → ℝ := fun pair => F pair.1 pair.2
  have hsum : Summable fun pair : Pre × Tail =>
      (mu pair).toReal * payload pair :=
    taoSection7PMFExpectation_summable_of_bounded01 mu payload
      (fun pair => hF0 pair.1 pair.2)
      (fun pair => hF1 pair.1 pair.2)
  have hfiber : ∀ pre, Summable fun tail =>
      (mu (pre, tail)).toReal * payload (pre, tail) := by
    intro pre
    have hinj : Function.Injective (fun tail : Tail => (pre, tail)) := by
      intro x y hxy
      exact congrArg Prod.snd hxy
    simpa [Function.comp_apply] using! hsum.comp_injective hinj
  unfold taoSection7PMFExpectation
  change (∑' pair : Pre × Tail, (mu pair).toReal * payload pair) = _
  rw [hsum.tsum_prod' hfiber]
  apply tsum_congr
  intro pre
  calc
    (∑' tail, (mu (pre, tail)).toReal * payload (pre, tail)) =
        ∑' tail, ((pi pre).toReal * (tau tail).toReal) * F pre tail := by
      apply tsum_congr
      intro tail
      simp only [mu, payload]
      rw [lemma79_prefixFreshTail_bind_apply, ENNReal.toReal_mul]
    _ = ∑' tail, (pi pre).toReal *
        ((tau tail).toReal * F pre tail) := by
      apply tsum_congr
      intro tail
      ring
    _ = (pi pre).toReal *
        ∑' tail, (tau tail).toReal * F pre tail := by
      rw [tsum_mul_left]

theorem taoSection7SourceActualQ_le_endpointFreshContinuation_master_of_le
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon)
    {P J : ℕ} (hPJ : P ≤ J)
    (entry : TaoSection7RenewalPoint) (gap : ℕ) :
    taoSection7SourceActualQ n xi epsilon entry ≤
      taoSection7PMFExpectation
        (lemma79CanonicalEndpointFreshPMF J entry gap)
        (fun pair =>
          let origin :=
            lemma77RenewalPointOfRelativeEndpoint entry pair.1
          taoSection7QPrefixFactor epsilon
              (taoSection7SourceActualW n xi epsilon)
              origin (pair.2.take P) *
            taoSection7SourceActualQ n xi epsilon
              (taoSection7RenewalPathPoint origin pair.2 P)) := by
  let endpointPMF := lemma77CanonicalFirstPassageEndpointPMF entry gap
  let freshPMF := taoSection7HoldListPMF J
  let origin : (ℕ × ℤ) → TaoSection7RenewalPoint :=
    lemma77RenewalPointOfRelativeEndpoint entry
  let payload : (ℕ × ℤ) → List TaoSection7RenewalPoint → ℝ :=
    fun endpoint fresh =>
      taoSection7QPrefixFactor epsilon
          (taoSection7SourceActualW n xi epsilon)
          (origin endpoint) (fresh.take P) *
        taoSection7SourceActualQ n xi epsilon
          (taoSection7RenewalPathPoint (origin endpoint) fresh P)
  have hQ := taoSection7SourceActualQ_bounded01
    (n := n) (xi := xi) hepsilon
  have hpayload0 : ∀ endpoint fresh, 0 ≤ payload endpoint fresh := by
    intro endpoint fresh
    exact mul_nonneg
      (taoSection7QPrefixFactor_nonneg epsilon
        (taoSection7SourceActualW n xi epsilon)
        (origin endpoint) (fresh.take P))
      (hQ (taoSection7RenewalPathPoint (origin endpoint) fresh P)).1
  have hpayload1 : ∀ endpoint fresh, payload endpoint fresh ≤ 1 := by
    intro endpoint fresh
    have hpref := taoSection7QPrefixFactor_le_one hepsilon
      (taoSection7SourceActualW n xi epsilon)
      (origin endpoint) (fresh.take P)
    have htail :=
      (hQ (taoSection7RenewalPathPoint (origin endpoint) fresh P)).2
    calc
      payload endpoint fresh ≤ 1 * 1 := by
        exact mul_le_mul hpref htail
          (hQ (taoSection7RenewalPathPoint (origin endpoint) fresh P)).1
          (by norm_num)
      _ = 1 := by norm_num
  have hbind := taoSection7PMFExpectation_bind_pair_eq
    endpointPMF freshPMF payload hpayload0 hpayload1
  calc
    taoSection7SourceActualQ n xi epsilon entry ≤
        ∑' endpoint, (endpointPMF endpoint).toReal *
          taoSection7SourceActualQ n xi epsilon (origin endpoint) := by
      simpa [endpointPMF, origin] using
        (taoSection7SourceActualQ_le_canonicalFirstPassageEndpointExpectation
          hepsilon entry gap)
    _ = ∑' endpoint, (endpointPMF endpoint).toReal *
        ∑' fresh, (freshPMF fresh).toReal * payload endpoint fresh := by
      apply tsum_congr
      intro endpoint
      rw [taoSection7SourceActualQ_eq_holdListContinuation_master_of_le
        hepsilon hPJ (origin endpoint)]
    _ = taoSection7PMFExpectation
        (lemma79CanonicalEndpointFreshPMF J entry gap)
        (fun pair =>
          let restarted :=
            lemma77RenewalPointOfRelativeEndpoint entry pair.1
          taoSection7QPrefixFactor epsilon
              (taoSection7SourceActualW n xi epsilon)
              restarted (pair.2.take P) *
            taoSection7SourceActualQ n xi epsilon
              (taoSection7RenewalPathPoint restarted pair.2 P)) := by
      simpa [lemma79CanonicalEndpointFreshPMF, endpointPMF, freshPMF,
        origin, payload] using hbind.symm

theorem taoSection7SourceActualQ_le_endpointFreshContinuation
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon)
    {P : ℕ} (hP : P ≤ n / 2)
    (entry : TaoSection7RenewalPoint) (gap : ℕ) :
    taoSection7SourceActualQ n xi epsilon entry ≤
      taoSection7PMFExpectation
        (lemma79CanonicalEndpointFreshPMF (n / 2) entry gap)
        (fun pair =>
          let origin :=
            lemma77RenewalPointOfRelativeEndpoint entry pair.1
          taoSection7QPrefixFactor epsilon
              (taoSection7SourceActualW n xi epsilon)
              origin (pair.2.take P) *
            taoSection7SourceActualQ n xi epsilon
              (taoSection7RenewalPathPoint origin pair.2 P)) :=
  taoSection7SourceActualQ_le_endpointFreshContinuation_master_of_le
    hepsilon hP entry gap

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QEndpointFreshCloseout
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

local instance (p : Prop) : Decidable p := Classical.propDecidable p

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

noncomputable def lemma79EndpointFreshContinuationPayload
    (n P : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ)
    (entry : TaoSection7RenewalPoint) :
    ((ℕ × ℤ) × List TaoSection7RenewalPoint) → ℝ :=
  fun atom =>
    taoSection7QPrefixFactor epsilon
        (taoSection7SourceActualW n xi epsilon)
        (lemma79EndpointFreshOrigin entry atom) (atom.2.take P) *
      taoSection7SourceActualQ n xi epsilon
        (taoSection7RenewalPathPoint
          (lemma79EndpointFreshOrigin entry atom) atom.2 P)

noncomputable def lemma79EndpointFreshOuter754Weight
    (n A m P : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ)
    (entry : TaoSection7RenewalPoint) :
    ((ℕ × ℤ) × List TaoSection7RenewalPoint) → ℝ :=
  taoSection7Case3Outer754SourceWeight A m P epsilon
    (lemma79EndpointFreshHorizontalAdvance P)
    (fun atom =>
      taoSection7Case3SourceCutoffPointW
        (lemma79EndpointFreshPointAt entry atom)
        n xi epsilon (n / 2))

theorem lemma79CanonicalEndpointFreshPMF_payload_le_outer754Weight
    {n A m P J : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) (hm : 1 ≤ m)
    {entry : TaoSection7RenewalPoint} {gap : ℕ}
    {atom : (ℕ × ℤ) × List TaoSection7RenewalPoint}
    (hboundary : taoSection7QmBoundary (n / 2) m entry)
    (hPJ : P ≤ J)
    (hne : lemma79CanonicalEndpointFreshPMF J entry gap atom ≠ 0) :
    lemma79EndpointFreshContinuationPayload n P xi epsilon entry atom ≤
      (((m : ℝ) ^ A)⁻¹ *
          taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon) *
        lemma79EndpointFreshOuter754Weight
          n A m P xi epsilon entry atom := by
  let W :
      ((ℕ × ℤ) × List TaoSection7RenewalPoint) → ℕ → Prop :=
    fun z =>
      taoSection7Case3SourceCutoffPointW
        (lemma79EndpointFreshPointAt entry z)
        n xi epsilon (n / 2)
  have hfactor :
      taoSection7QPrefixFactor epsilon
          (taoSection7SourceActualW n xi epsilon)
          (lemma79EndpointFreshOrigin entry atom) (atom.2.take P) =
        taoSection7Case3Outer754SourceExponentialFactor
          P epsilon W atom := by
    simpa [W, taoSection7Case3Outer754SourceExponentialFactor,
      taoSection7Case3Outer754ExponentialFactor] using
      (lemma79CanonicalEndpointFreshPMF_sourcePrefixFactor_eq_exp_windowWhiteCount
        (n := n) (J := J) (P := P) (xi := xi)
        (epsilon := epsilon) (entry := entry) (gap := gap)
        (atom := atom) hPJ hne)
  have hQ :=
    lemma79CanonicalEndpointFreshPMF_actualQ_at_le_normalized
      (n := n) (A := A) (m := m) (P := P) (J := J)
      (xi := xi) (epsilon := epsilon) (entry := entry)
      (gap := gap) (atom := atom)
      hepsilon hm hboundary hne
  unfold lemma79EndpointFreshContinuationPayload
  rw [hfactor]
  calc
    taoSection7Case3Outer754SourceExponentialFactor P epsilon W atom *
          taoSection7SourceActualQ n xi epsilon
            (taoSection7RenewalPathPoint
              (lemma79EndpointFreshOrigin entry atom) atom.2 P) ≤
        taoSection7Case3Outer754SourceExponentialFactor P epsilon W atom *
          (((m : ℝ) ^ A)⁻¹ *
              taoSection7SourceActualQmAtCutoff
                n A (m - 1) xi epsilon *
            taoSection7Case3Outer754HorizontalFactor A m
              (lemma79EndpointFreshHorizontalAdvance P) atom) :=
      mul_le_mul_of_nonneg_left hQ (Real.exp_nonneg _)
    _ = (((m : ℝ) ^ A)⁻¹ *
          taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon) *
        lemma79EndpointFreshOuter754Weight
          n A m P xi epsilon entry atom := by
      simp only [lemma79EndpointFreshOuter754Weight,
        taoSection7Case3Outer754SourceWeight]
      ac_rfl

theorem taoSection7SourceActualQ_le_endpointFreshOuter754_of_expectation_le_one
    {n A m P : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) (hm : 1 ≤ m) (hP : P ≤ n / 2)
    (entry : TaoSection7RenewalPoint) (gap : ℕ)
    (hboundary : taoSection7QmBoundary (n / 2) m entry)
    (hsumWeight :
      Summable fun atom =>
        (lemma79CanonicalEndpointFreshPMF (n / 2) entry gap atom).toReal *
          lemma79EndpointFreshOuter754Weight
            n A m P xi epsilon entry atom)
    (hweight_le_one :
      taoSection7PMFExpectation
          (lemma79CanonicalEndpointFreshPMF (n / 2) entry gap)
          (lemma79EndpointFreshOuter754Weight
            n A m P xi epsilon entry) ≤ 1) :
    taoSection7SourceActualQ n xi epsilon entry ≤
      ((m : ℝ) ^ A)⁻¹ *
        taoSection7SourceActualQmAtCutoff
          n A (m - 1) xi epsilon := by
  let μ := lemma79CanonicalEndpointFreshPMF (n / 2) entry gap
  let payload := lemma79EndpointFreshContinuationPayload
    n P xi epsilon entry
  let weight := lemma79EndpointFreshOuter754Weight
    n A m P xi epsilon entry
  let c : ℝ := ((m : ℝ) ^ A)⁻¹ *
    taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon
  have hc : 0 ≤ c := by
    dsimp [c]
    exact mul_nonneg (by positivity)
      (taoSection7SourceActualQmAtCutoff_nonneg hepsilon)
  have hpayload0 : ∀ atom, μ atom ≠ 0 → 0 ≤ payload atom := by
    intro atom _hne
    dsimp [payload, lemma79EndpointFreshContinuationPayload]
    exact mul_nonneg
      (taoSection7QPrefixFactor_nonneg epsilon
        (taoSection7SourceActualW n xi epsilon)
        (lemma79EndpointFreshOrigin entry atom) (atom.2.take P))
      (taoSection7SourceActualQ_nonneg hepsilon
        (taoSection7RenewalPathPoint
          (lemma79EndpointFreshOrigin entry atom) atom.2 P))
  have hdom : ∀ atom, μ atom ≠ 0 → payload atom ≤ c * weight atom := by
    intro atom hne
    exact lemma79CanonicalEndpointFreshPMF_payload_le_outer754Weight
      (n := n) (A := A) (m := m) (P := P) (J := n / 2)
      (xi := xi) (epsilon := epsilon) (entry := entry) (gap := gap)
      (atom := atom) hepsilon hm hboundary hP hne
  have hclose := taoSection7PMFExpectation_zeroSafe_closeout
    μ hc hpayload0
      (by simpa [μ, weight] using hsumWeight)
      hdom
      (by simpa [μ, weight] using hweight_le_one)
  calc
    taoSection7SourceActualQ n xi epsilon entry ≤
        taoSection7PMFExpectation μ payload := by
      simpa [μ, payload, lemma79EndpointFreshContinuationPayload,
        lemma79EndpointFreshOrigin] using!
        (taoSection7SourceActualQ_le_endpointFreshContinuation
          (n := n) (xi := xi) (epsilon := epsilon)
          hepsilon hP entry gap)
    _ ≤ c := hclose.2
    _ = ((m : ℝ) ^ A)⁻¹ *
        taoSection7SourceActualQmAtCutoff
          n A (m - 1) xi epsilon := rfl

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QEndpointFreshPriorityPartition
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

local instance (p : Prop) : Decidable p := Classical.propDecidable p

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

def lemma79CanonicalEndpointFreshOuterBadJEvent
    (P m : ℕ) :
    Set ((ℕ × ℤ) × List TaoSection7RenewalPoint) :=
  taoSection7Case3Outer754LargeHorizontalEvent
    (lemma79EndpointFreshHorizontalAdvance P) m

def lemma79CanonicalEndpointFreshCutoffW
    (n : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ)
    (entry : TaoSection7RenewalPoint)
    (atom : (ℕ × ℤ) × List TaoSection7RenewalPoint)
    (q : ℕ) : Prop :=
  taoSection7Case3SourceCutoffPointW
    (lemma79EndpointFreshPointAt entry atom)
    n xi epsilon (n / 2) q

noncomputable def lemma79CanonicalEndpointFreshLowWhiteEvent
    (n P T : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ)
    (entry : TaoSection7RenewalPoint) :
    Set ((ℕ × ℤ) × List TaoSection7RenewalPoint) :=
  taoSection7Case3LowWhiteEvent
    (lemma79CanonicalEndpointFreshCutoffW n xi epsilon entry) P T

theorem
    lemma79CanonicalEndpointFreshPMF_outer754Weight_summable_and_le_priorityPartition
    {n A m P T : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) (hm : 1 ≤ m)
    (hthreshold :
      (10 : ℝ) * (A : ℝ) ≤ epsilon ^ 3 * ((T + 1 : ℕ) : ℝ))
    (entry : TaoSection7RenewalPoint) (gap : ℕ) :
    let μ := lemma79CanonicalEndpointFreshPMF (n / 2) entry gap
    let Bad := lemma79CanonicalEndpointFreshOuterBadJEvent P m
    let Low :=
      lemma79CanonicalEndpointFreshLowWhiteEvent
        n P T xi epsilon entry
    let weight :=
      lemma79EndpointFreshOuter754Weight
        n A m P xi epsilon entry
    Summable (fun atom => (μ atom).toReal * weight atom) ∧
      taoSection7PMFExpectation μ weight ≤
        (m : ℝ) ^ A * (μ.toOuterMeasure Bad).toReal +
          (10 : ℝ) ^ A * (μ.toOuterMeasure (Badᶜ ∩ Low)).toReal +
            ((10 : ℝ) ^ A * Real.exp (-((10 : ℝ) * (A : ℝ)))) *
              (μ.toOuterMeasure ((Bad ∪ Low)ᶜ)).toReal := by
  classical
  dsimp only
  let μ := lemma79CanonicalEndpointFreshPMF (n / 2) entry gap
  let Jtot := lemma79EndpointFreshHorizontalAdvance P
  let W := lemma79CanonicalEndpointFreshCutoffW n xi epsilon entry
  let Bad := lemma79CanonicalEndpointFreshOuterBadJEvent P m
  let Low :=
    lemma79CanonicalEndpointFreshLowWhiteEvent n P T xi epsilon entry
  let H := taoSection7Case3Outer754HorizontalFactor A m Jtot
  let E := taoSection7Case3Outer754SourceExponentialFactor P epsilon W
  let weight :=
    lemma79EndpointFreshOuter754Weight n A m P xi epsilon entry
  have hweight : ∀ atom, weight atom = E atom * H atom := by
    intro atom
    rfl
  have hE0 : ∀ atom, 0 ≤ E atom := by
    intro atom
    dsimp [E, taoSection7Case3Outer754SourceExponentialFactor,
      taoSection7Case3Outer754ExponentialFactor]
    positivity
  have hE1 : ∀ atom, E atom ≤ 1 := by
    intro atom
    dsimp [E, taoSection7Case3Outer754SourceExponentialFactor,
      taoSection7Case3Outer754ExponentialFactor]
    rw [Real.exp_le_one_iff]
    have hepsilon3 : 0 ≤ epsilon ^ 3 := pow_nonneg hepsilon 3
    have hcount :
        0 ≤ (taoSection7Case3WindowWhiteCount (W atom) P : ℝ) := by
      positivity
    nlinarith [mul_nonneg hepsilon3 hcount]
  have hH0 : ∀ atom, 0 ≤ H atom := by
    intro atom
    exact taoSection7Case3Outer754HorizontalFactor_nonneg atom
  have hHm : ∀ atom, H atom ≤ (m : ℝ) ^ A := by
    simpa [H, Jtot] using
      (taoSection7Case3Outer754HorizontalFactor_le_m_pow
        (A := A) (m := m) (Jtot := Jtot) hm)
  have hHmid : ∀ atom, atom ∉ Bad → H atom ≤ (10 : ℝ) ^ A := by
    simpa [H, Bad, Jtot, lemma79CanonicalEndpointFreshOuterBadJEvent] using
      (taoSection7Case3Outer754HorizontalFactor_le_ten_pow_of_not_largeHorizontal
        (A := A) (m := m) (Jtot := Jtot) hm)
  have hEtail :
      ∀ atom, atom ∉ Low →
        E atom ≤ Real.exp (-((10 : ℝ) * (A : ℝ))) := by
    intro atom hnotLow
    dsimp [E, taoSection7Case3Outer754SourceExponentialFactor,
      taoSection7Case3Outer754ExponentialFactor]
    rw [Real.exp_le_exp]
    have hcountNat :
        T + 1 ≤ taoSection7Case3WindowWhiteCount (W atom) P := by
      exact taoSection7Case3WindowWhiteCount_succ_le_of_not_lowWhiteEvent
        (by simpa [Low, lemma79CanonicalEndpointFreshLowWhiteEvent] using
          hnotLow)
    have hcount :
        ((T + 1 : ℕ) : ℝ) ≤
          (taoSection7Case3WindowWhiteCount (W atom) P : ℝ) := by
      exact_mod_cast hcountNat
    have hepsilon3 : 0 ≤ epsilon ^ 3 := pow_nonneg hepsilon 3
    have hmul :=
      mul_le_mul_of_nonneg_left hcount hepsilon3
    nlinarith [hthreshold, hmul]
  have hpartition :=
    taoSection7PMFExpectation_summable_and_le_threeRegion
      μ Bad Low weight
      (badCap := (m : ℝ) ^ A)
      (lowCap := (10 : ℝ) ^ A)
      (goodCap :=
        (10 : ℝ) ^ A * Real.exp (-((10 : ℝ) * (A : ℝ))))
      (by positivity) (by positivity) (by positivity)
      (fun atom _ => by
        rw [hweight]
        exact mul_nonneg (hE0 atom) (hH0 atom))
      (fun atom _ _ => by
        rw [hweight]
        calc
          E atom * H atom ≤ 1 * (m : ℝ) ^ A :=
            mul_le_mul (hE1 atom) (hHm atom) (hH0 atom) (by norm_num)
          _ = (m : ℝ) ^ A := one_mul _)
      (fun atom _ hnotBad _ => by
        rw [hweight]
        calc
          E atom * H atom ≤ 1 * (10 : ℝ) ^ A :=
            mul_le_mul (hE1 atom) (hHmid atom hnotBad)
              (hH0 atom) (by norm_num)
          _ = (10 : ℝ) ^ A := one_mul _)
      (fun atom _ hnotBad hnotLow => by
        rw [hweight]
        calc
          E atom * H atom ≤
              Real.exp (-((10 : ℝ) * (A : ℝ))) * (10 : ℝ) ^ A :=
            mul_le_mul (hEtail atom hnotLow) (hHmid atom hnotBad)
              (hH0 atom) (Real.exp_nonneg _)
          _ = (10 : ℝ) ^ A *
              Real.exp (-((10 : ℝ) * (A : ℝ))) := by ring)
  simpa [μ, Bad, Low, weight] using hpartition

theorem
    lemma79CanonicalEndpointFreshPMF_outer754Weight_summable_and_le_priorityPartition_one
    {n A m P T : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) (hm : 1 ≤ m)
    (hthreshold :
      (10 : ℝ) * (A : ℝ) ≤ epsilon ^ 3 * ((T + 1 : ℕ) : ℝ))
    (entry : TaoSection7RenewalPoint) (gap : ℕ) :
    let μ := lemma79CanonicalEndpointFreshPMF (n / 2) entry gap
    let Bad := lemma79CanonicalEndpointFreshOuterBadJEvent P m
    let Low :=
      lemma79CanonicalEndpointFreshLowWhiteEvent
        n P T xi epsilon entry
    let weight :=
      lemma79EndpointFreshOuter754Weight
        n A m P xi epsilon entry
    Summable (fun atom => (μ atom).toReal * weight atom) ∧
      taoSection7PMFExpectation μ weight ≤
        (m : ℝ) ^ A * (μ.toOuterMeasure Bad).toReal +
          (10 : ℝ) ^ A * (μ.toOuterMeasure (Badᶜ ∩ Low)).toReal +
            (10 : ℝ) ^ A * Real.exp (-((10 : ℝ) * (A : ℝ))) := by
  dsimp only
  let μ := lemma79CanonicalEndpointFreshPMF (n / 2) entry gap
  let Bad := lemma79CanonicalEndpointFreshOuterBadJEvent P m
  let Low :=
    lemma79CanonicalEndpointFreshLowWhiteEvent n P T xi epsilon entry
  let weight :=
    lemma79EndpointFreshOuter754Weight n A m P xi epsilon entry
  have hexact :=
    lemma79CanonicalEndpointFreshPMF_outer754Weight_summable_and_le_priorityPartition
      (n := n) (A := A) (m := m) (P := P) (T := T)
      (xi := xi) (epsilon := epsilon)
      hepsilon hm hthreshold entry gap
  have hmass :
      (μ.toOuterMeasure ((Bad ∪ Low)ᶜ)).toReal ≤ 1 :=
    taoSection7PMFEventMass_le_one μ _
  have hcoefficient :
      0 ≤ (10 : ℝ) ^ A * Real.exp (-((10 : ℝ) * (A : ℝ))) := by
    positivity
  refine ⟨by simpa [μ, weight] using hexact.1, ?_⟩
  calc
    taoSection7PMFExpectation μ weight ≤
        (m : ℝ) ^ A * (μ.toOuterMeasure Bad).toReal +
          (10 : ℝ) ^ A * (μ.toOuterMeasure (Badᶜ ∩ Low)).toReal +
            ((10 : ℝ) ^ A * Real.exp (-((10 : ℝ) * (A : ℝ)))) *
              (μ.toOuterMeasure ((Bad ∪ Low)ᶜ)).toReal := by
      simpa [μ, Bad, Low, weight] using hexact.2
    _ ≤ (m : ℝ) ^ A * (μ.toOuterMeasure Bad).toReal +
          (10 : ℝ) ^ A * (μ.toOuterMeasure (Badᶜ ∩ Low)).toReal +
            (10 : ℝ) ^ A * Real.exp (-((10 : ℝ) * (A : ℝ))) := by
      calc
        (m : ℝ) ^ A * (μ.toOuterMeasure Bad).toReal +
              (10 : ℝ) ^ A * (μ.toOuterMeasure (Badᶜ ∩ Low)).toReal +
                ((10 : ℝ) ^ A * Real.exp (-((10 : ℝ) * (A : ℝ)))) *
                  (μ.toOuterMeasure ((Bad ∪ Low)ᶜ)).toReal ≤
            (m : ℝ) ^ A * (μ.toOuterMeasure Bad).toReal +
              (10 : ℝ) ^ A * (μ.toOuterMeasure (Badᶜ ∩ Low)).toReal +
                ((10 : ℝ) ^ A * Real.exp (-((10 : ℝ) * (A : ℝ)))) * 1 := add_le_add le_rfl
            (mul_le_mul_of_nonneg_left hmass hcoefficient)
        _ = (m : ℝ) ^ A * (μ.toOuterMeasure Bad).toReal +
              (10 : ℝ) ^ A * (μ.toOuterMeasure (Badᶜ ∩ Low)).toReal +
                (10 : ℝ) ^ A * Real.exp (-((10 : ℝ) * (A : ℝ))) := by
          ring

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QEndpointFreshSupport
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

theorem lemma79CanonicalEndpointFreshPMF_fresh_all_l_ge_one
    {J : ℕ} {entry : TaoSection7RenewalPoint} {gap : ℕ}
    {endpoint : ℕ × ℤ} {fresh : List TaoSection7RenewalPoint}
    (hne :
      lemma79CanonicalEndpointFreshPMF J entry gap (endpoint, fresh) ≠ 0) :
    taoSection7AllHoldIncrementsLGeOne fresh := by
  have hprod :
      lemma77CanonicalFirstPassageEndpointPMF entry gap endpoint *
          taoSection7HoldListPMF J fresh ≠ 0 := by
    rw [← lemma79CanonicalEndpointFreshPMF_apply]
    exact hne
  exact taoSection7HoldListPMF_ne_zero_all_l_ge_one
    (right_ne_zero_of_mul hprod)

theorem lemma79CanonicalEndpointFreshPMF_used_fresh_support
    {P J : ℕ} {entry : TaoSection7RenewalPoint} {gap : ℕ}
    {endpoint : ℕ × ℤ} {fresh : List TaoSection7RenewalPoint}
    (hPJ : P ≤ J)
    (hne :
      lemma79CanonicalEndpointFreshPMF J entry gap (endpoint, fresh) ≠ 0) :
    P ≤ fresh.length ∧
      taoSection7AllHoldIncrementsLGeOne (fresh.take P) := by
  have hlength :=
    (lemma79CanonicalEndpointFreshPMF_nonzero_support hne).2.2
  refine ⟨by omega, ?_⟩
  intro h hh
  exact lemma79CanonicalEndpointFreshPMF_fresh_all_l_ge_one hne h
    (List.mem_of_mem_take hh)

theorem lemma79CanonicalEndpointFreshPMF_cornerL_lt_pointAt
    {J p fpGap : ℕ}
    {entry : TaoSection7RenewalPoint}
    {old : TaoSection7Triangle}
    {atom : (ℕ × ℤ) × List TaoSection7RenewalPoint}
    (hne :
      lemma79CanonicalEndpointFreshPMF J entry fpGap atom ≠ 0)
    (hpJ : p ≤ J)
    (hgap : old.cornerL - entry.l = (fpGap : ℤ)) :
    old.cornerL < (lemma79EndpointFreshPointAt entry atom p).l := by
  have hsupp :=
    lemma79CanonicalEndpointFreshPMF_nonzero_support hne
  have hendpoint : (fpGap : ℤ) < atom.1.2 := hsupp.2.1
  have hpLen : p ≤ atom.2.length := by
    rw [hsupp.2.2]
    exact hpJ
  have hall : taoSection7AllHoldIncrementsLGeOne atom.2 :=
    lemma79CanonicalEndpointFreshPMF_fresh_all_l_ge_one hne
  have hgrowth :=
    taoSection7RenewalPathPoint_l_growth_ge_steps
      (lemma79EndpointFreshOrigin entry atom) atom.2 p hpLen hall
  have horigin :
      old.cornerL < (lemma79EndpointFreshOrigin entry atom).l := by
    simp only [lemma79EndpointFreshOrigin,
      lemma77RenewalPointOfRelativeEndpoint_l]
    omega
  change old.cornerL <
    (taoSection7RenewalPathPoint
      (lemma79EndpointFreshOrigin entry atom) atom.2 p).l
  omega

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QEndpointFreshSurvival
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

local instance (p : Prop) : Decidable p := Classical.propDecidable p

def lemma79CanonicalSurvivalMaxTime
    (base Kcut T R : ℕ) : ℕ :=
  ((taoSection7Case3BaseKcutNextBound base Kcut T)^[R - 1]) T

noncomputable def lemma79CanonicalEndpointFreshEStarEvent
    (entry : TaoSection7RenewalPoint)
    (family : Set TaoSection7Triangle)
    (base Kcut T R : ℕ) :
    Set ((ℕ × ℤ) × List TaoSection7RenewalPoint) :=
  {atom | ∃ p : ℕ,
    p ≤ lemma79CanonicalSurvivalMaxTime base Kcut T R ∧
    ∃ Delta : TaoSection7Triangle,
      Delta ∈ family ∧
      Delta.Mem (lemma79EndpointFreshPointAt entry atom p) ∧
      taoSection7Case3LargeTriangleBoundWithBase
          (base : ℝ) Kcut p ≤ Delta.size}

theorem lemma79CanonicalEndpointFreshEStarEvent_size_lt_of_not_mem
    {entry : TaoSection7RenewalPoint}
    {family : Set TaoSection7Triangle}
    {base Kcut T R p : ℕ}
    {atom : (ℕ × ℤ) × List TaoSection7RenewalPoint}
    (hnot : atom ∉ lemma79CanonicalEndpointFreshEStarEvent
      entry family base Kcut T R)
    (hp : p ≤ lemma79CanonicalSurvivalMaxTime base Kcut T R)
    {Delta : TaoSection7Triangle}
    (hDelta : Delta ∈ family)
    (hmem : Delta.Mem (lemma79EndpointFreshPointAt entry atom p)) :
    Delta.size <
      taoSection7Case3LargeTriangleBoundWithBase (base : ℝ) Kcut p := by
  by_contra hnotLt
  exact hnot ⟨p, hp, Delta, hDelta, hmem, le_of_not_gt hnotLt⟩

theorem lemma79CanonicalSurvivalMaxTime_lt_of_iterateRoom
    {base Kcut T R P : ℕ}
    (hroom : taoSection7Case3BaseKcutNextBoundIterateRoom
      base Kcut T (R - 1) T P) :
    lemma79CanonicalSurvivalMaxTime base Kcut T R < P := by
  exact taoSection7Case3_baseKcutNextBound_iterate_lt_of_iterateRoom
    hroom (Nat.le_refl (R - 1))

theorem lemma79CanonicalSurvivalIterate_le_maxTime
    {base Kcut T R i : ℕ}
    (hi : i ≤ R - 1) :
    ((taoSection7Case3BaseKcutNextBound base Kcut T)^[i]) T ≤
      lemma79CanonicalSurvivalMaxTime base Kcut T R := by
  exact taoSection7Case3_baseKcutNextBound_iterate_le_iterate_of_le
    (base := base) (Kcut := Kcut) (T := T) (start := T) hi

theorem lemma79CanonicalEndpointFresh_exists_triangleHit_in_block
    {n P T : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {entry : TaoSection7RenewalPoint}
    {atom : (ℕ × ℤ) × List TaoSection7RenewalPoint}
    {family : Set TaoSection7Triangle}
    (hlow : atom ∈ lemma79CanonicalEndpointFreshLowWhiteEvent
      n P T xi epsilon entry)
    (hdomain : ∀ p, p ≤ P ->
      taoSection7SourcePointInDomain (n / 2)
        (lemma79EndpointFreshPointAt entry atom p))
    (hcover : TaoSection7TriangleFamilyCoverBlack
      (taoSection7SourceBlackInDomain n xi epsilon (n / 2)) family)
    {start : ℕ}
    (hblock : start + T < P) :
    ∃ q : ℕ, q ∈ Finset.Icc start (start + T) ∧
      TaoSection7Case3TriangleHit
        (lemma79EndpointFreshPointAt entry atom) family q := by
  let W := lemma79CanonicalEndpointFreshCutoffW n xi epsilon entry atom
  have hlow' : taoSection7Case3WindowWhiteCount W P ≤ T := by
    simpa [W, lemma79CanonicalEndpointFreshLowWhiteEvent,
      taoSection7Case3LowWhiteEvent, taoSection7Case3LowWhite] using hlow
  have hWwhite : ∀ q : ℕ, q ∈ Finset.Icc start (start + T) ->
      (W q ↔ taoSection7SourceWhitePoint n xi epsilon
        (lemma79EndpointFreshPointAt entry atom q)) := by
    intro q hq
    have hqBounds := Finset.mem_Icc.mp hq
    have hqP : q ≤ P := by omega
    have hqDomain := hdomain q hqP
    simp [W, lemma79CanonicalEndpointFreshCutoffW,
      taoSection7Case3SourceCutoffPointW, hqDomain]
  have hdomainBlock : ∀ q : ℕ,
      q ∈ Finset.Icc start (start + T) ->
      taoSection7SourcePointInDomain (n / 2)
        (lemma79EndpointFreshPointAt entry atom q) := by
    intro q hq
    have hqBounds := Finset.mem_Icc.mp hq
    exact hdomain q (by omega)
  rcases taoSection7Case3_low_window_produces_source_triangle_offset
      W (lemma79EndpointFreshPointAt entry atom)
      hlow' hblock hWwhite hdomainBlock hcover with
    ⟨q, hq, _hnotW, Delta, hDelta, hmem⟩
  exact ⟨q, hq, Delta, hDelta, hmem⟩

theorem lemma79CanonicalEndpointFresh_afterTriangleHit_of_small
    {entry : TaoSection7RenewalPoint}
    {atom : (ℕ × ℤ) × List TaoSection7RenewalPoint}
    {family : Set TaoSection7Triangle}
    {base Kcut q candidate : ℕ}
    {Delta : TaoSection7Triangle}
    (hall : taoSection7AllHoldIncrementsLGeOne atom.2)
    (hcandidateLen : candidate ≤ atom.2.length)
    (hqc : q ≤ candidate)
    (hstrict :
      taoSection7Case3HeightExitBound
        (taoSection7Case3ExitGapBoundWithBase base Kcut) q < candidate)
    (hDeltaMem : Delta.Mem (lemma79EndpointFreshPointAt entry atom q))
    (hDeltaSize : Delta.size <
      taoSection7Case3LargeTriangleBoundWithBase (base : ℝ) Kcut q)
    (hhit : TaoSection7Case3TriangleHit
      (lemma79EndpointFreshPointAt entry atom) family candidate) :
    TaoSection7Case3AfterTriangleHit
      (lemma79EndpointFreshPointAt entry atom) family Delta candidate := by
  have hdropLen : candidate - q ≤ (atom.2.drop q).length := by
    rw [List.length_drop]
    omega
  have hdropAll :
      taoSection7AllHoldIncrementsLGeOne (atom.2.drop q) := by
    intro h hh
    exact hall h (List.mem_of_mem_drop hh)
  have hgrowth := taoSection7Case3_sourceVerticalGrowth_of_scale_path
    (p := taoSection7RenewalPathPoint
      (lemma79EndpointFreshOrigin entry atom) atom.2 q)
    (holds := atom.2.drop q)
    (bound := taoSection7Case3LargeTriangleBoundWithBase
      (base : ℝ) Kcut)
    (gapBound := taoSection7Case3ExitGapBoundWithBase base Kcut)
    (q := q) (candidate := candidate)
    (taoSection7Case3RecurrenceScale_baseKcut base Kcut)
    hstrict hdropLen hdropAll
  have hgrowth' :
      taoSection7Case3LargeTriangleBoundWithBase (base : ℝ) Kcut q ≤
        ((((lemma79EndpointFreshPointAt entry atom candidate).l -
          (lemma79EndpointFreshPointAt entry atom q).l : ℤ) : ℝ) *
            Real.log 2) := by
    simpa [lemma79EndpointFreshPointAt,
      taoSection7RenewalPathPoint_drop_candidate_sub hqc] using hgrowth
  exact ⟨
    taoSection7Case3_cornerL_lt_of_mem_and_vertical_growth_log2_gt_size
      hDeltaMem (lt_of_lt_of_le hDeltaSize hgrowth'),
    hhit⟩

theorem lemma79CanonicalEndpointFresh_exists_next_stop
    {n P T R base Kcut : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {entry : TaoSection7RenewalPoint}
    {atom : (ℕ × ℤ) × List TaoSection7RenewalPoint}
    {family : Set TaoSection7Triangle}
    (hlow : atom ∈ lemma79CanonicalEndpointFreshLowWhiteEvent
      n P T xi epsilon entry)
    (hdomain : ∀ p, p ≤ P ->
      taoSection7SourcePointInDomain (n / 2)
        (lemma79EndpointFreshPointAt entry atom p))
    (hcover : TaoSection7TriangleFamilyCoverBlack
      (taoSection7SourceBlackInDomain n xi epsilon (n / 2)) family)
    (hall : taoSection7AllHoldIncrementsLGeOne atom.2)
    (hPLength : P ≤ atom.2.length)
    (hnotEStar : atom ∉ lemma79CanonicalEndpointFreshEStarEvent
      entry family base Kcut T R)
    {q : ℕ} {Delta : TaoSection7Triangle}
    {before after : List (ℕ × TaoSection7Triangle)}
    (hdecomp : lemma79CutoffTrace
      (lemma79EndpointFreshPointAt entry atom) family (n / 2) =
        before ++ (q, Delta) :: after)
    (hqMax : q ≤ lemma79CanonicalSurvivalMaxTime base Kcut T R)
    (hDeltaFamily : Delta ∈ family)
    (hDeltaMem : Delta.Mem (lemma79EndpointFreshPointAt entry atom q))
    (hnextP : taoSection7Case3BaseKcutNextBound base Kcut T q < P)
    (hP : P ≤ n / 2) :
    ∃ qNext Gamma rest,
      lemma79CutoffTrace
          (lemma79EndpointFreshPointAt entry atom) family (n / 2) =
        before ++ (q, Delta) :: (qNext, Gamma) :: rest ∧
      qNext ≤ taoSection7Case3BaseKcutNextBound base Kcut T q ∧
      Gamma ∈ family ∧
      Gamma.Mem (lemma79EndpointFreshPointAt entry atom qNext) := by
  let gapBound := taoSection7Case3ExitGapBoundWithBase base Kcut
  let start := taoSection7Case3LaterSearchStart gapBound q
  have hblock : start + T < P := by
    simpa [start, gapBound, taoSection7Case3BaseKcutNextBound,
      taoSection7Case3LaterSearchBound] using hnextP
  rcases lemma79CanonicalEndpointFresh_exists_triangleHit_in_block
      hlow hdomain hcover hblock with
    ⟨candidate, hcandidate, hhit⟩
  have hcandidateBounds := Finset.mem_Icc.mp hcandidate
  have hstrict : taoSection7Case3HeightExitBound gapBound q < candidate := by
    dsimp [start, taoSection7Case3LaterSearchStart] at hcandidateBounds
    omega
  have hqc : q ≤ candidate := by
    dsimp [gapBound, taoSection7Case3HeightExitBound] at hstrict
    omega
  have hcandidateP : candidate < P :=
    lt_of_le_of_lt hcandidateBounds.2 hblock
  have hcandidateLen : candidate ≤ atom.2.length :=
    le_trans (Nat.le_of_lt hcandidateP) hPLength
  have hDeltaSize :=
    lemma79CanonicalEndpointFreshEStarEvent_size_lt_of_not_mem
      hnotEStar hqMax hDeltaFamily hDeltaMem
  have hafter : TaoSection7Case3AfterTriangleHit
      (lemma79EndpointFreshPointAt entry atom) family Delta candidate :=
    lemma79CanonicalEndpointFresh_afterTriangleHit_of_small
      hall hcandidateLen hqc (by simpa [gapBound] using hstrict)
      hDeltaMem hDeltaSize hhit
  rcases lemma79CutoffTrace_next_of_decomp_of_afterTriangleHit
      hdecomp (lt_of_lt_of_le (by
        dsimp [gapBound, taoSection7Case3HeightExitBound] at hstrict
        omega) le_rfl)
      (lt_of_lt_of_le hcandidateP hP) hafter with
    ⟨qNext, Gamma, rest, hnextDecomp, hqNext, hstep⟩
  have hcandidateNext :
      candidate ≤ taoSection7Case3BaseKcutNextBound base Kcut T q := by
    exact hcandidateBounds.2
  exact ⟨qNext, Gamma, rest, hnextDecomp,
    hqNext.trans hcandidateNext, hstep.new_mem_family, hstep.new_mem⟩

theorem lemma79CanonicalEndpointFreshPMF_surviveWithinP_of_middle_not_eStar
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (family : Set TaoSection7Triangle)
    (hcover : TaoSection7TriangleFamilyCoverBlack
      (taoSection7SourceBlackInDomain n xi epsilon (n / 2)) family)
    (entry : TaoSection7RenewalPoint)
    (gap P m T R base Kcut : ℕ)
    (hboundary : taoSection7QmBoundary (n / 2) m entry)
    (hP : P ≤ n / 2)
    (hR : 0 < R)
    (hroom : taoSection7Case3BaseKcutNextBoundIterateRoom
      base Kcut T (R - 1) T P)
    {atom : (ℕ × ℤ) × List TaoSection7RenewalPoint}
    (hne : lemma79CanonicalEndpointFreshPMF
      (n / 2) entry gap atom ≠ 0)
    (hnotBad : atom ∉ lemma79CanonicalEndpointFreshOuterBadJEvent P m)
    (hlow : atom ∈ lemma79CanonicalEndpointFreshLowWhiteEvent
      n P T xi epsilon entry)
    (hnotEStar : atom ∉ lemma79CanonicalEndpointFreshEStarEvent
      entry family base Kcut T R) :
    atom.2 ∈ lemma79CanonicalSurviveWithinPEvent
      (lemma79EndpointFreshOrigin entry atom) family (n / 2) R P := by
  let pointAt := lemma79EndpointFreshPointAt entry atom
  let steps := lemma79CutoffTrace pointAt family (n / 2)
  let Next := taoSection7Case3BaseKcutNextBound base Kcut T
  have hdomainData :=
    lemma79CanonicalEndpointFreshPMF_sourceDomain_of_not_largeHorizontal
      hboundary hP hne (by
        simpa [lemma79CanonicalEndpointFreshOuterBadJEvent] using hnotBad)
  have hPLength : P ≤ atom.2.length := hdomainData.1
  have hdomain : ∀ p, p ≤ P ->
      taoSection7SourcePointInDomain (n / 2) (pointAt p) := by
    simpa [pointAt] using hdomainData.2
  have hall : taoSection7AllHoldIncrementsLGeOne atom.2 :=
    lemma79CanonicalEndpointFreshPMF_fresh_all_l_ge_one hne
  have hmaxP : lemma79CanonicalSurvivalMaxTime base Kcut T R < P :=
    lemma79CanonicalSurvivalMaxTime_lt_of_iterateRoom hroom
  have hTMax : T ≤ lemma79CanonicalSurvivalMaxTime base Kcut T R := by
    simpa using
      (lemma79CanonicalSurvivalIterate_le_maxTime
        (base := base) (Kcut := Kcut) (T := T) (R := R) (i := 0)
        (Nat.zero_le (R - 1)))
  have hTP : T < P := lt_of_le_of_lt hTMax hmaxP
  rcases lemma79CanonicalEndpointFresh_exists_triangleHit_in_block
      hlow hdomain hcover (start := 0) (by simpa using hTP) with
    ⟨candidate, hcandidate, hcandidateHit⟩
  have hcandidateBounds := Finset.mem_Icc.mp hcandidate
  have hcandidateCutoff : candidate < n / 2 :=
    lt_of_le_of_lt hcandidateBounds.2 (by omega)
  rcases lemma79CutoffTrace_exists_first_le_of_hit
      hcandidateCutoff (by simpa [pointAt] using hcandidateHit) with
    ⟨q0, Delta0, after0, hsteps0, hq0Candidate,
      _hfirst0, hDelta0Family, hDelta0Mem⟩
  have hq0T : q0 ≤ T :=
    hq0Candidate.trans (by simpa using hcandidateBounds.2)
  have hind : ∀ k : ℕ, k ≤ R - 1 ->
      ∃ before q Delta after,
        before.length = k ∧
        steps = before ++ (q, Delta) :: after ∧
        q ≤ (Next^[k]) T ∧
        Delta ∈ family ∧ Delta.Mem (pointAt q) := by
    intro k hk
    induction k with
    | zero =>
        exact ⟨[], q0, Delta0, after0, rfl,
          by simpa [steps, pointAt] using hsteps0,
          by simpa using hq0T, hDelta0Family,
          by simpa [pointAt] using hDelta0Mem⟩
    | succ k ih =>
        have hkPrev : k ≤ R - 1 := le_trans (Nat.le_succ k) hk
        rcases ih hkPrev with
          ⟨before, q, Delta, after, hbeforeLength, hdecomp,
            hqIter, hDeltaFamily, hDeltaMem⟩
        have hqMax :
            q ≤ lemma79CanonicalSurvivalMaxTime base Kcut T R :=
          hqIter.trans
            (lemma79CanonicalSurvivalIterate_le_maxTime hkPrev)
        have hnextIter :
            Next q ≤ (Next^[k + 1]) T := by
          calc
            Next q ≤ Next ((Next^[k]) T) :=
              taoSection7Case3BaseKcutNextBound_mono base Kcut T hqIter
            _ = (Next^[k + 1]) T := by
              simp [Function.iterate_succ_apply']
        have hnextP : Next q < P :=
          hnextIter.trans_lt
            (taoSection7Case3_baseKcutNextBound_iterate_lt_of_iterateRoom
              hroom hk)
        rcases lemma79CanonicalEndpointFresh_exists_next_stop
            hlow hdomain hcover hall hPLength hnotEStar
            (by simpa [steps, pointAt] using hdecomp)
            hqMax hDeltaFamily (by simpa [pointAt] using hDeltaMem)
            (by simpa [Next] using hnextP) hP with
          ⟨qNext, Gamma, rest, hnextDecomp, hqNext,
            hGammaFamily, hGammaMem⟩
        refine ⟨before ++ [(q, Delta)], qNext, Gamma, rest, ?_, ?_, ?_,
          hGammaFamily, ?_⟩
        · simp [hbeforeLength]
        · simpa [steps, pointAt, List.append_assoc] using hnextDecomp
        · exact hqNext.trans hnextIter
        · simpa [pointAt] using hGammaMem
  rcases hind (R - 1) le_rfl with
    ⟨before, q, Delta, after, hbeforeLength, hdecomp,
      hqMaxIter, _hDeltaFamily, _hDeltaMem⟩
  have haccess := tR?_append_cons_length_add_one before after q Delta
  have htR : tR? steps R = some q := by
    rw [← hdecomp] at haccess
    have hRLength : before.length + 1 = R := by omega
    simpa [hRLength] using haccess
  have hqP : q < P :=
    hqMaxIter.trans_lt (by simpa [Next] using! hroom)
  exact ⟨q, by simpa [steps, pointAt] using! htR, hqP⟩

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Prop78Case3FixedParameters
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Case3SourceStoppingRun.Lemma79TailExpectation

structure TaoSection7Case3FixedParameters
    (constants : TaoSection7Lemma710Constants)
    (A : ℕ) (epsilon : ℝ) where
  scalar : TaoSection7ClaimStarScalarPacket epsilon
  A_pos : 1 ≤ A
  Aweight : ℕ
  A_le_Aweight : A ≤ Aweight
  Aweight_ge_eight : 8 ≤ Aweight
  factorizedSlack :
    TaoSection7Case3BaseKcutFactorizedSlackSchedule
      Aweight 8 (4 * Aweight) constants
  T : ℕ
  priority_threshold :
    (10 : ℝ) * (A : ℝ) ≤ epsilon ^ 3 * ((T + 1 : ℕ) : ℝ)
  Amarkov : ℕ
  Amarkov_eq : Amarkov = Aweight + 1
  R : ℕ
  R_pos : 0 < R
  white_room :
    (T : ℝ) + ((Amarkov + 2 : ℕ) : ℝ) * Real.log 10 + epsilon <
      epsilon * (R : ℝ)
  Pmax : ℕ
  Pmax_eq :
    Pmax = lemma79CanonicalSurvivalMaxTime 8 (4 * Aweight) T R
  P : ℕ
  P_eq : P = Pmax + 1
  iterate_room :
    taoSection7Case3BaseKcutNextBoundIterateRoom
      8 (4 * Aweight) T (R - 1) T P

theorem TaoSection7Case3FixedParameters.Pmax_lt_P
    {constants : TaoSection7Lemma710Constants}
    {A : ℕ} {epsilon : ℝ}
    (h : TaoSection7Case3FixedParameters constants A epsilon) :
    h.Pmax < h.P := by
  rw [h.P_eq]
  omega

def TaoSection7Case3FixedParameters.to_absorptionInputs
    {constants : TaoSection7Lemma710Constants}
    {A : ℕ} {epsilon : ℝ}
    (h : TaoSection7Case3FixedParameters constants A epsilon) :
    TaoSection7Case3BaseKcutFiniteSumAbsorptionInputs
      (Finset.range (h.Pmax + 1))
      h.Aweight 8 (4 * h.Aweight) constants :=
  TaoSection7Case3BaseKcutFiniteSumAbsorptionInputs.of_scalarRows
    (TaoSection7Case3BaseKcutScalarRowInputs.of_factorizedSlackSchedule
      (allowed := Finset.range (h.Pmax + 1))
      (Aweight := h.Aweight) (base := 8)
      (Kcut := 4 * h.Aweight) (m := h.Pmax + 1)
      (constants := constants) h.factorizedSlack
      (lt_of_lt_of_le (by norm_num : 0 < 8) h.Aweight_ge_eight)
      (by
        intro p hp
        exact Finset.mem_range.1 hp))

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.CanonicalFirstPassageSignedSparse
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Lemma77

def lemma77SignedTranslatedHorizontalKernel
    (C c : ℝ) (shift : ℤ) (s : ℕ) (z : ℤ) : ℝ :=
  lemma77HeightPotentialKernel C c (z - shift) s

theorem lemma77SignedTranslatedHorizontalKernel_nonneg
    {C c : ℝ} (hC : 0 ≤ C) (shift : ℤ) (s : ℕ) (z : ℤ) :
    0 ≤ lemma77SignedTranslatedHorizontalKernel C c shift s z :=
  lemma77HeightPotentialKernel_nonneg hC (z - shift) s

@[simp] theorem taoLemma22GaussianWeight_neg (n : ℕ) (x : ℝ) :
    taoLemma22GaussianWeight n (-x) = taoLemma22GaussianWeight n x := by
  unfold taoLemma22GaussianWeight
  split <;> simp

theorem taoLemma22GaussianWeight_bounded_int_shift_le
    {c : ℝ} (hc : 0 < c) (s : ℕ) {z w : ℤ}
    (hshift : (((z - w : ℤ) : ℝ) ^ 2 ≤ 1 + (s : ℝ))) :
    taoLemma22GaussianWeight (1 + s)
        (c * lemma77ScalarCenteredHorizontal z s) ≤
      2 * Real.exp (c ^ 2) *
        taoLemma22GaussianWeight (1 + s)
          ((c / 2) * lemma77ScalarCenteredHorizontal w s) := by
  let x := lemma77ScalarCenteredHorizontal z s
  let y := lemma77ScalarCenteredHorizontal w s
  let S : ℝ := ((1 + s : ℕ) : ℝ)
  have hS : 0 < S := by positivity
  have hxy : (x - y) ^ 2 ≤ S := by
    rw [Int.cast_sub] at hshift
    dsimp [x, y, S, lemma77ScalarCenteredHorizontal]
    push_cast
    nlinarith [hshift]
  change taoLemma22GaussianWeight (1 + s) (c * x) ≤
    2 * Real.exp (c ^ 2) *
      taoLemma22GaussianWeight (1 + s) ((c / 2) * y)
  by_cases hnear : y ^ 2 ≤ 4 * S
  · have hm := mul_le_mul_of_nonneg_left hnear (sq_nonneg c)
    have hnum : ((c / 2) * y) ^ 2 ≤ c ^ 2 * S := by
      nlinarith [hm]
    have hq : ((c / 2) * y) ^ 2 / S ≤ c ^ 2 :=
      (div_le_iff₀ hS).2 hnum
    have hexp :
        Real.exp (-(c ^ 2)) ≤
          Real.exp (-(((c / 2) * y) ^ 2 / S)) := by
      rw [Real.exp_le_exp]
      linarith
    have hweak :
        Real.exp (-(c ^ 2)) ≤
          taoLemma22GaussianWeight (1 + s) ((c / 2) * y) := by
      rw [taoLemma22GaussianWeight, ite_eq_right (by omega)]
      exact le_trans (by simpa [S] using hexp)
        (le_add_of_nonneg_right (Real.exp_pos _).le)
    have hcoef : 0 ≤ 2 * Real.exp (c ^ 2) := by positivity
    have hscale := mul_le_mul_of_nonneg_left hweak hcoef
    have hcancel :
        (2 * Real.exp (c ^ 2)) * Real.exp (-(c ^ 2)) = 2 := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
      simp
    calc
      taoLemma22GaussianWeight (1 + s) (c * x) ≤ 2 :=
        taoLemma22GaussianWeight_le_two _ _
      _ = (2 * Real.exp (c ^ 2)) * Real.exp (-(c ^ 2)) := hcancel.symm
      _ ≤ _ := hscale
  · have hfar : 4 * S ≤ y ^ 2 := (lt_of_not_ge hnear).le
    have hfour : (2 * (x - y)) ^ 2 ≤ y ^ 2 := by
      nlinarith [hxy, hfar]
    have hd : 2 * |x - y| ≤ |y| := by
      have hsquares := sq_le_sq.mp hfour
      simpa [abs_mul] using hsquares
    have htail :
        taoLemma22GaussianWeight (1 + s) (c * x) ≤
          taoLemma22GaussianWeight (1 + s) ((c / 2) * y) := by
      rcases le_total x y with hxy' | hyx'
      · have hsmall : y - x ≤ |y| / 2 := by
          rw [abs_of_nonpos (sub_nonpos.mpr hxy')] at hd
          nlinarith
        have h := lemma77HorizontalConvolution732_weight_smallShift_le
          (c := c) (ch := c / 2) (x := y) (n := y - x)
          hc (half_pos hc) (by linarith)
          (sub_nonneg.mpr hxy') hsmall s
        convert h using 1
        ring_nf
      · have hd' : 2 * |x - y| ≤ |-y| := by simpa using hd
        have hsmall : x - y ≤ |-y| / 2 := by
          rw [abs_of_nonneg (sub_nonneg.mpr hyx')] at hd'
          nlinarith
        have h := lemma77HorizontalConvolution732_weight_smallShift_le
          (c := c) (ch := c / 2) (x := -y) (n := x - y)
          hc (half_pos hc) (by linarith)
          (sub_nonneg.mpr hyx') hsmall s
        calc
          taoLemma22GaussianWeight (1 + s) (c * x) =
              taoLemma22GaussianWeight (1 + s) (c * (-x)) := by
                rw [show c * (-x) = -(c * x) by ring,
                  taoLemma22GaussianWeight_neg]
          _ = taoLemma22GaussianWeight (1 + s)
              (c * (-y - (x - y))) := by
                congr 2
                ring
          _ ≤ taoLemma22GaussianWeight (1 + s) ((c / 2) * (-y)) := h
          _ = taoLemma22GaussianWeight (1 + s) ((c / 2) * y) := by
                rw [show (c / 2) * (-y) = -((c / 2) * y) by ring,
                  taoLemma22GaussianWeight_neg]
    have hone : 1 ≤ 2 * Real.exp (c ^ 2) := by
      nlinarith [Real.one_le_exp (sq_nonneg c)]
    exact htail.trans (by
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right hone
          (taoLemma22GaussianWeight_nonneg (1 + s) ((c / 2) * y))))

theorem lemma77HeightPotentialKernel_bounded_int_shift_le
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (s : ℕ) {z w : ℤ}
    (hshift : (((z - w : ℤ) : ℝ) ^ 2 ≤ 1 + (s : ℝ))) :
    lemma77HeightPotentialKernel C c z s ≤
      2 * Real.exp (c ^ 2) *
        lemma77HeightPotentialKernel C (c / 2) w s := by
  have hweight := taoLemma22GaussianWeight_bounded_int_shift_le
    hc s hshift
  have hfactor :
      0 ≤ C * ((1 + (s : ℝ)) ^ (-(1 / 2 : ℝ))) := by
    exact mul_nonneg hC (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hweight hfactor
  calc
    lemma77HeightPotentialKernel C c z s ≤
        (C * ((1 + (s : ℝ)) ^ (-(1 / 2 : ℝ)))) *
          (2 * Real.exp (c ^ 2) *
            taoLemma22GaussianWeight (1 + s)
              ((c / 2) * lemma77ScalarCenteredHorizontal w s)) := by
                simpa [lemma77HeightPotentialKernel,
                  lemma77ScalarCenteredHorizontal] using hmul
    _ = 2 * Real.exp (c ^ 2) *
        lemma77HeightPotentialKernel C (c / 2) w s := by
          unfold lemma77HeightPotentialKernel
          rw [show (c / 2) * ((w : ℝ) - (s : ℝ) / 4) =
            (c / 2) * lemma77ScalarCenteredHorizontal w s by rfl]
          ring

theorem lemma77SignedTranslatedHorizontalKernel_bounded_shift_le
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (shift : ℤ) (s : ℕ) {z w : ℤ}
    (hshift : (((z - w : ℤ) : ℝ) ^ 2 ≤ 1 + (s : ℝ))) :
    lemma77SignedTranslatedHorizontalKernel C c shift s z ≤
      2 * Real.exp (c ^ 2) *
        lemma77SignedTranslatedHorizontalKernel C (c / 2) shift s w := by
  apply lemma77HeightPotentialKernel_bounded_int_shift_le hC hc
  have hdiff : (z - shift) - (w - shift) = z - w := by ring
  simpa only [hdiff] using hshift

theorem lemma77SignedTranslatedHorizontalKernel_bounded_radius_le
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (shift : ℤ) (s R : ℕ) {z w : ℤ}
    (hzw : |z - w| ≤ (R : ℤ))
    (hR : (R : ℝ) ^ 2 ≤ 1 + (s : ℝ)) :
    lemma77SignedTranslatedHorizontalKernel C c shift s z ≤
      2 * Real.exp (c ^ 2) *
        lemma77SignedTranslatedHorizontalKernel C (c / 2) shift s w := by
  apply lemma77SignedTranslatedHorizontalKernel_bounded_shift_le
    hC hc shift s
  have hcast : |(((z - w : ℤ) : ℝ))| ≤ (R : ℝ) := by
    exact_mod_cast hzw
  have hsquare : (((z - w : ℤ) : ℝ) ^ 2) ≤ (R : ℝ) ^ 2 := by
    have hproduct :
        0 ≤ ((R : ℝ) - |(((z - w : ℤ) : ℝ))|) *
          ((R : ℝ) + |(((z - w : ℤ) : ℝ))|) :=
      mul_nonneg (sub_nonneg.mpr hcast)
        (add_nonneg (by positivity) (abs_nonneg _))
    nlinarith [sq_abs (((z - w : ℤ) : ℝ))]
  exact hsquare.trans hR

end TaoSection7Lemma77

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.SeparatedWindowGeometry
section
namespace Erdos1135

namespace Tao

open scoped BigOperators

noncomputable section

def taoSection7CenteredHalfOpenIntWindow (d : ℕ) (center : ℤ) : Finset ℤ :=
  let lower := center - ((d / 2 : ℕ) : ℤ)
  Finset.Ico lower (lower + (d : ℤ))

@[simp] theorem card_taoSection7CenteredHalfOpenIntWindow
    (d : ℕ) (center : ℤ) :
    (taoSection7CenteredHalfOpenIntWindow d center).card = d := by
  unfold taoSection7CenteredHalfOpenIntWindow
  rw [Int.card_Ico]
  have hdiff :
      center - ((d / 2 : ℕ) : ℤ) + (d : ℤ) -
          (center - ((d / 2 : ℕ) : ℤ)) = (d : ℤ) := by
    ring
  rw [hdiff, Int.toNat_natCast]

theorem abs_sub_center_le_of_mem_taoSection7CenteredHalfOpenIntWindow
    {d : ℕ} {center z : ℤ}
    (hz : z ∈ taoSection7CenteredHalfOpenIntWindow d center) :
    |center - z| ≤ (d : ℤ) := by
  simp only [taoSection7CenteredHalfOpenIntWindow, Finset.mem_Ico] at hz
  have hhalf : ((d / 2 : ℕ) : ℤ) ≤ (d : ℤ) := by
    exact_mod_cast Nat.div_le_self d 2
  rw [abs_le]
  constructor <;> omega

theorem taoSection7CenteredHalfOpenIntWindow_disjoint_of_width_le_abs_sub
    {d : ℕ} {c₁ c₂ : ℤ}
    (hsep : (d : ℤ) ≤ |c₁ - c₂|) :
    Disjoint (taoSection7CenteredHalfOpenIntWindow d c₁)
      (taoSection7CenteredHalfOpenIntWindow d c₂) := by
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  simp only [taoSection7CenteredHalfOpenIntWindow, Finset.mem_Ico] at hz₁ hz₂
  rcases le_total c₁ c₂ with h₁₂ | h₂₁
  · rw [abs_of_nonpos (sub_nonpos.mpr h₁₂)] at hsep
    omega
  · rw [abs_of_nonneg (sub_nonneg.mpr h₂₁)] at hsep
    omega

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.CanonicalFirstPassageSignedAverage
section
namespace Erdos1135

namespace Tao

noncomputable section

open scoped BigOperators

namespace TaoSection7Lemma77

theorem
    lemma77SignedTranslatedHorizontalKernel_centeredHalfOpen_localAverage_le
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (shift : ℤ) (s d : ℕ) (center : ℤ)
    (hd : 0 < d)
    (hd2 : (d : ℝ) ^ 2 ≤ 1 + (s : ℝ)) :
    lemma77SignedTranslatedHorizontalKernel C (c / 2) shift s center ≤
      (2 * Real.exp ((c / 2) ^ 2) / (d : ℝ)) *
        (taoSection7CenteredHalfOpenIntWindow d center).sum
          (fun w =>
            lemma77SignedTranslatedHorizontalKernel
              C (c / 4) shift s w) := by
  have hpoint :
      ∀ w ∈ taoSection7CenteredHalfOpenIntWindow d center,
        lemma77SignedTranslatedHorizontalKernel
            C (c / 2) shift s center ≤
          2 * Real.exp ((c / 2) ^ 2) *
            lemma77SignedTranslatedHorizontalKernel
              C (c / 4) shift s w := by
    intro w hw
    have hrate : (c / 2) / 2 = c / 4 := by ring
    simpa only [hrate] using
      lemma77SignedTranslatedHorizontalKernel_bounded_radius_le
        (c := c / 2) hC (half_pos hc) shift s d
        (z := center) (w := w)
        (abs_sub_center_le_of_mem_taoSection7CenteredHalfOpenIntWindow hw)
        hd2
  have hsum :
      (d : ℝ) *
          lemma77SignedTranslatedHorizontalKernel
            C (c / 2) shift s center ≤
        2 * Real.exp ((c / 2) ^ 2) *
          (taoSection7CenteredHalfOpenIntWindow d center).sum
            (fun w =>
              lemma77SignedTranslatedHorizontalKernel
                C (c / 4) shift s w) := by
    calc
      (d : ℝ) *
          lemma77SignedTranslatedHorizontalKernel
            C (c / 2) shift s center =
          (taoSection7CenteredHalfOpenIntWindow d center).sum
            (fun _ =>
              lemma77SignedTranslatedHorizontalKernel
                C (c / 2) shift s center) := by
        rw [Finset.sum_const,
          card_taoSection7CenteredHalfOpenIntWindow, nsmul_eq_mul]
      _ ≤
          (taoSection7CenteredHalfOpenIntWindow d center).sum
            (fun w =>
              2 * Real.exp ((c / 2) ^ 2) *
                lemma77SignedTranslatedHorizontalKernel
                  C (c / 4) shift s w) :=
        Finset.sum_le_sum hpoint
      _ =
          2 * Real.exp ((c / 2) ^ 2) *
            (taoSection7CenteredHalfOpenIntWindow d center).sum
              (fun w =>
                lemma77SignedTranslatedHorizontalKernel
                  C (c / 4) shift s w) := by
        rw [Finset.mul_sum]
  have hdR : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast hd
  calc
    lemma77SignedTranslatedHorizontalKernel C (c / 2) shift s center ≤
        (2 * Real.exp ((c / 2) ^ 2) *
          (taoSection7CenteredHalfOpenIntWindow d center).sum
            (fun w =>
              lemma77SignedTranslatedHorizontalKernel
                C (c / 4) shift s w)) / (d : ℝ) := by
      apply (le_div_iff₀ hdR).2
      simpa [mul_comm] using hsum
    _ =
        (2 * Real.exp ((c / 2) ^ 2) / (d : ℝ)) *
          (taoSection7CenteredHalfOpenIntWindow d center).sum
            (fun w =>
              lemma77SignedTranslatedHorizontalKernel
                C (c / 4) shift s w) := by
      ring

end TaoSection7Lemma77

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.CanonicalFirstPassageSignedTotal
section
namespace Erdos1135

namespace Tao

noncomputable section

open scoped BigOperators

namespace TaoSection7Lemma77

theorem lemma77HorizontalPointwiseKernel_sq_eq_signedTranslated
    {C r : ℝ} (hr : 0 ≤ r) (shift : ℤ) (s q : ℕ) :
    lemma77HorizontalPointwiseKernel (r ^ 2) r C s q =
      lemma77SignedTranslatedHorizontalKernel C r shift s
        ((q : ℤ) + shift) := by
  unfold lemma77HorizontalPointwiseKernel
    lemma77SignedTranslatedHorizontalKernel
    lemma77HeightPotentialKernel
  rw [taoLemma22GaussianWeight, ite_eq_right (by omega)]
  simp only [add_sub_cancel_right, Int.cast_natCast]
  unfold lemma77CenteredHorizontalDisplacement
  rw [abs_mul, abs_of_nonneg hr]
  push_cast
  ring_nf

def lemma77SignedHorizontalIntIndex (s : ℕ) (z : ℤ) : ℤ :=
  4 * z - (s : ℤ)

theorem lemma77SignedHorizontalIntIndex_injective (s : ℕ) :
    Function.Injective (lemma77SignedHorizontalIntIndex s) := by
  intro z w h
  unfold lemma77SignedHorizontalIntIndex at h
  omega

theorem lemma77ScalarCenteredHorizontal_eq_signedIndex_div_four
    (s : ℕ) (z : ℤ) :
    lemma77ScalarCenteredHorizontal z s =
      (lemma77SignedHorizontalIntIndex s z : ℝ) / 4 := by
  unfold lemma77ScalarCenteredHorizontal lemma77SignedHorizontalIntIndex
  push_cast
  ring

theorem lemma77SignedHeightGaussianProfile_summable
    {r : ℝ} (hr : 0 < r) (s : ℕ) :
    Summable fun z : ℤ =>
      Real.exp (-((r * lemma77ScalarCenteredHorizontal z s) ^ 2 /
        (1 + (s : ℝ)))) := by
  have hraw :=
    (lemma77ExpNegMulIntSqDiv_summable
      (a := r ^ 2 / 16) (S := 1 + (s : ℝ))
      (by positivity) (by positivity)).comp_injective
        (lemma77SignedHorizontalIntIndex_injective s)
  convert hraw using 1
  ext z
  rw [lemma77ScalarCenteredHorizontal_eq_signedIndex_div_four]
  congr 1
  ring

theorem lemma77SignedHeightLinearProfile_summable
    {r : ℝ} (hr : 0 < r) (s : ℕ) :
    Summable fun z : ℤ =>
      Real.exp (-|r * lemma77ScalarCenteredHorizontal z s|) := by
  have hraw :=
    (lemma77ExpNegMulIntAbs_summable (a := r / 4) (by positivity)).comp_injective
      (lemma77SignedHorizontalIntIndex_injective s)
  convert hraw using 1
  ext z
  rw [lemma77ScalarCenteredHorizontal_eq_signedIndex_div_four,
    abs_mul, abs_div, abs_of_pos hr]
  norm_num
  ring

theorem lemma77HeightPotentialKernel_int_summable
    {C r : ℝ} (hr : 0 < r) (s : ℕ) :
    Summable fun z : ℤ => lemma77HeightPotentialKernel C r z s := by
  let g : ℤ → ℝ := fun z =>
    Real.exp (-((r * lemma77ScalarCenteredHorizontal z s) ^ 2 /
      (1 + (s : ℝ))))
  let l : ℤ → ℝ := fun z =>
    Real.exp (-|r * lemma77ScalarCenteredHorizontal z s|)
  have hg : Summable g := by
    simpa [g] using lemma77SignedHeightGaussianProfile_summable hr s
  have hl : Summable l := by
    simpa [l] using lemma77SignedHeightLinearProfile_summable hr s
  simpa [lemma77HeightPotentialKernel, taoLemma22GaussianWeight,
    lemma77ScalarCenteredHorizontal, g, l] using
      (hg.add hl).mul_left
        (C * ((1 + (s : ℝ)) ^ (-(1 / 2 : ℝ))))

theorem lemma77HeightPotentialKernel_int_tsum_le
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (s : ℕ) :
    (∑' z : ℤ, lemma77HeightPotentialKernel C r z s) ≤
      C * (lemma77HorizontalGaussianCountConstant (r ^ 2) +
        lemma77HorizontalLinearCountConstant r) := by
  let S : ℝ := 1 + (s : ℝ)
  let H : ℝ := S ^ (-(1 / 2 : ℝ))
  let idx : ℤ → ℤ := lemma77SignedHorizontalIntIndex s
  let g : ℤ → ℝ := fun z =>
    Real.exp (-((r * lemma77ScalarCenteredHorizontal z s) ^ 2 / S))
  let l : ℤ → ℝ := fun z =>
    Real.exp (-|r * lemma77ScalarCenteredHorizontal z s|)
  let gRaw : ℤ → ℝ := fun u =>
    Real.exp (-((r ^ 2 / 16) * (u : ℝ) ^ 2 / S))
  let lRaw : ℤ → ℝ := fun u =>
    Real.exp (-((r / 4) * |(u : ℝ)|))
  have hS : 0 < S := by dsimp [S]; positivity
  have hS1 : 1 ≤ S := by
    dsimp [S]
    exact le_add_of_nonneg_right (Nat.cast_nonneg s)
  have ha : 0 < r ^ 2 / 16 := by positivity
  have hb : 0 < r / 4 := by positivity
  have hidx : Function.Injective idx := by
    exact lemma77SignedHorizontalIntIndex_injective s
  have hgRaw : Summable gRaw := by
    simpa [gRaw] using lemma77ExpNegMulIntSqDiv_summable ha hS
  have hlRaw : Summable lRaw := by
    simpa [lRaw] using lemma77ExpNegMulIntAbs_summable hb
  have hg_eq : ∀ z, g z = gRaw (idx z) := by
    intro z
    dsimp [g, gRaw, idx]
    rw [lemma77ScalarCenteredHorizontal_eq_signedIndex_div_four]
    congr 1
    ring
  have hl_eq : ∀ z, l z = lRaw (idx z) := by
    intro z
    dsimp [l, lRaw, idx]
    rw [lemma77ScalarCenteredHorizontal_eq_signedIndex_div_four,
      abs_mul, abs_div, abs_of_pos hr]
    norm_num
    ring
  have hg : Summable g := by
    rw [show g = gRaw ∘ idx by funext z; exact hg_eq z]
    exact hgRaw.comp_injective hidx
  have hl : Summable l := by
    rw [show l = lRaw ∘ idx by funext z; exact hl_eq z]
    exact hlRaw.comp_injective hidx
  have hg_bound :
      (∑' z : ℤ, g z) ≤
        lemma77HorizontalGaussianCountConstant (r ^ 2) * Real.sqrt S := by
    calc
      (∑' z : ℤ, g z) = ∑' z : ℤ, gRaw (idx z) :=
        tsum_congr hg_eq
      _ ≤ ∑' u : ℤ, gRaw u :=
        tsum_comp_le_tsum_of_inj hgRaw (fun _ => (Real.exp_pos _).le) hidx
      _ ≤ lemma77HorizontalGaussianCountConstant (r ^ 2) *
          Real.sqrt S := by
        simpa [gRaw, lemma77HorizontalGaussianCountConstant] using
          lemma77ExpNegMulIntSqDiv_tsum_le_sqrt_explicit ha hS1
  have hl_bound :
      (∑' z : ℤ, l z) ≤ lemma77HorizontalLinearCountConstant r := by
    calc
      (∑' z : ℤ, l z) = ∑' z : ℤ, lRaw (idx z) :=
        tsum_congr hl_eq
      _ ≤ ∑' u : ℤ, lRaw u :=
        tsum_comp_le_tsum_of_inj hlRaw (fun _ => (Real.exp_pos _).le) hidx
      _ ≤ lemma77HorizontalLinearCountConstant r := by
        simpa [lRaw, lemma77HorizontalLinearCountConstant] using
          lemma77ExpNegMulIntAbs_tsum_le hb
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hCH : 0 ≤ C * H := mul_nonneg hC hH
  have hG : 0 ≤ lemma77HorizontalGaussianCountConstant (r ^ 2) :=
    lemma77HorizontalGaussianCountConstant_nonneg (sq_pos_of_pos hr)
  have hL : 0 ≤ lemma77HorizontalLinearCountConstant r :=
    lemma77HorizontalLinearCountConstant_nonneg hr
  have hHle : H ≤ 1 := by
    simpa [H, S] using lemma77_rpow_neg_half_one_add_le_one s
  have hHsqrt : H * Real.sqrt S = 1 := by
    simpa [H, S] using lemma77_rpow_neg_half_mul_sqrt_one_add s
  calc
    (∑' z : ℤ, lemma77HeightPotentialKernel C r z s) =
        C * H * ((∑' z : ℤ, g z) + ∑' z : ℤ, l z) := by
      calc
        (∑' z : ℤ, lemma77HeightPotentialKernel C r z s) =
            ∑' z : ℤ, C * H * (g z + l z) := by
          apply tsum_congr
          intro z
          unfold lemma77HeightPotentialKernel
          rw [taoLemma22GaussianWeight, ite_eq_right (by omega)]
          simp only [H, S, g, l, lemma77ScalarCenteredHorizontal,
            Nat.cast_add, Nat.cast_one]
        _ = C * H * ((∑' z : ℤ, g z) + ∑' z : ℤ, l z) := by
          rw [tsum_mul_left, hg.tsum_add hl]
    _ ≤ C * H *
        (lemma77HorizontalGaussianCountConstant (r ^ 2) * Real.sqrt S +
          lemma77HorizontalLinearCountConstant r) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add hg_bound hl_bound) hCH
    _ = C * (lemma77HorizontalGaussianCountConstant (r ^ 2) +
          H * lemma77HorizontalLinearCountConstant r) := by
      calc
        C * H *
            (lemma77HorizontalGaussianCountConstant (r ^ 2) * Real.sqrt S +
              lemma77HorizontalLinearCountConstant r) =
            C * (lemma77HorizontalGaussianCountConstant (r ^ 2) *
                (H * Real.sqrt S) +
              H * lemma77HorizontalLinearCountConstant r) := by ring
        _ = C * (lemma77HorizontalGaussianCountConstant (r ^ 2) +
              H * lemma77HorizontalLinearCountConstant r) := by
          rw [hHsqrt, mul_one]
    _ ≤ C * (lemma77HorizontalGaussianCountConstant (r ^ 2) +
          lemma77HorizontalLinearCountConstant r) := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact add_le_add le_rfl (mul_le_of_le_one_left hL hHle)

theorem lemma77SignedTranslatedHorizontalKernel_summable
    {C r : ℝ} (hr : 0 < r) (shift : ℤ) (s : ℕ) :
    Summable fun z : ℤ =>
      lemma77SignedTranslatedHorizontalKernel C r shift s z := by
  simpa [lemma77SignedTranslatedHorizontalKernel, Function.comp_def] using
    (Equiv.subRight shift).summable_iff.mpr
      (lemma77HeightPotentialKernel_int_summable (C := C) hr s)

theorem lemma77SignedTranslatedHorizontalKernel_tsum_eq
    (C r : ℝ) (shift : ℤ) (s : ℕ) :
    (∑' z : ℤ, lemma77SignedTranslatedHorizontalKernel C r shift s z) =
      ∑' z : ℤ, lemma77HeightPotentialKernel C r z s := by
  simpa [lemma77SignedTranslatedHorizontalKernel, Function.comp_def] using
    (Equiv.subRight shift).tsum_eq
      (f := fun z : ℤ => lemma77HeightPotentialKernel C r z s)

theorem lemma77SignedTranslatedHorizontalKernel_tsum_le
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (shift : ℤ) (s : ℕ) :
    (∑' z : ℤ, lemma77SignedTranslatedHorizontalKernel C r shift s z) ≤
      C * (lemma77HorizontalGaussianCountConstant (r ^ 2) +
        lemma77HorizontalLinearCountConstant r) := by
  rw [lemma77SignedTranslatedHorizontalKernel_tsum_eq]
  exact lemma77HeightPotentialKernel_int_tsum_le hC hr s

end TaoSection7Lemma77

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.SeparatedWindowFlattening
section
namespace Erdos1135

namespace Tao

noncomputable section

open scoped BigOperators

theorem taoSection7_tsum_finset_sum_le_tsum_of_pairwiseDisjoint
    {ι α : Type*} [DecidableEq α]
    (S : Set ι) (W : ι → Finset α) (K : α → ℝ)
    (hdisj : S.PairwiseDisjoint W)
    (hK0 : ∀ x, 0 ≤ K x)
    (hK : Summable K) :
    (∑' i : S, (W i.1).sum K) ≤ ∑' x : α, K x := by
  let flat : (Σ i : S, ↥(W i.1)) → α := fun p => p.2.1
  have hflat : Function.Injective flat := by
    rintro ⟨i, x⟩ ⟨j, y⟩ hxy
    change (x : α) = (y : α) at hxy
    have hij : i = j := by
      apply Subtype.ext
      by_contra hne
      have hW : Disjoint (W i.1) (W j.1) :=
        hdisj i.2 j.2 hne
      have hxj : (x : α) ∈ W j.1 := hxy.symm ▸ y.2
      exact (Finset.disjoint_left.mp hW) x.2 hxj
    subst j
    have hxy' : x = y := Subtype.ext hxy
    subst y
    rfl
  have hflatSummable : Summable (K ∘ flat) :=
    hK.comp_injective hflat
  have hsigma :
      (∑' p : (Σ i : S, ↥(W i.1)), K (flat p)) =
        ∑' i : S, ∑' x : ↥(W i.1), K x.1 := by
    simpa only [Function.comp_apply, flat] using
      hflatSummable.tsum_sigma'
        (fun i =>
          (hasSum_fintype (fun x : ↥(W i.1) => K x.1)).summable)
  have hfiber (i : S) :
      (∑' x : ↥(W i.1), K x.1) = (W i.1).sum K := by
    rw [tsum_fintype, ← Finset.attach_eq_univ]
    exact Finset.sum_attach (W i.1) K
  calc
    (∑' i : S, (W i.1).sum K) =
        ∑' i : S, ∑' x : ↥(W i.1), K x.1 :=
      tsum_congr fun i => (hfiber i).symm
    _ = ∑' p : (Σ i : S, ↥(W i.1)), K (flat p) := hsigma.symm
    _ ≤ ∑' x : α, K x := by
      simpa only [Function.comp_apply] using!
        tsum_comp_le_tsum_of_inj hK hK0 hflat

theorem taoSection7_tsum_centeredHalfOpenIntWindow_le_tsum
    (centers : Set ℤ) (d : ℕ) (K : ℤ → ℝ)
    (hsep : centers.Pairwise
      (fun c₁ c₂ => (d : ℤ) ≤ |c₁ - c₂|))
    (hK0 : ∀ z, 0 ≤ K z)
    (hK : Summable K) :
    (∑' c : centers,
      (taoSection7CenteredHalfOpenIntWindow d c.1).sum K) ≤
        ∑' z : ℤ, K z := by
  refine taoSection7_tsum_finset_sum_le_tsum_of_pairwiseDisjoint
    centers (taoSection7CenteredHalfOpenIntWindow d) K ?_ hK0 hK
  intro c₁ hc₁ c₂ hc₂ hne
  exact taoSection7CenteredHalfOpenIntWindow_disjoint_of_width_le_abs_sub
    (hsep hc₁ hc₂ hne)

end

end Tao

end Erdos1135
end
