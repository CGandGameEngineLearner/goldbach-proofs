import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Conjectures.Collatz.BasinUnitDensity.Density20

/- Copyright 2026 Lech Mazur, licensed under Apache-2.0.
Adapted for version 4.36. Imports, grouping and proofs have changed.
See Density01 for the source, license and attribution notices. -/

-- Upstream module Erdos1135.Tao.Renewal.HoldListVerticalTail
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

private theorem lemma79PMFENNExpectation_bind
    {Alpha Beta : Type*} (mu : PMF Alpha) (nu : Alpha → PMF Beta)
    (F : Beta → ENNReal) :
    lemma79PMFENNExpectation (mu.bind nu) F =
      ∑' x, mu x * lemma79PMFENNExpectation (nu x) F := by
  classical
  unfold lemma79PMFENNExpectation
  calc
    (∑' y, (mu.bind nu) y * F y) =
        ∑' y, (∑' x, mu x * nu x y) * F y := by
      apply tsum_congr
      intro y
      rw [PMF.bind_apply]
    _ = ∑' y, ∑' x, (mu x * nu x y) * F y := by
      apply tsum_congr
      intro y
      rw [ENNReal.tsum_mul_right]
    _ = ∑' x, ∑' y, (mu x * nu x y) * F y := by
      rw [tsum_comm]
    _ = ∑' x, mu x * ∑' y, nu x y * F y := by
      apply tsum_congr
      intro x
      calc
        (∑' y, (mu x * nu x y) * F y) =
            ∑' y, mu x * (nu x y * F y) := by
          apply tsum_congr
          intro y
          ac_rfl
        _ = mu x * ∑' y, nu x y * F y :=
          ENNReal.tsum_mul_left

theorem lemma79HoldPMF_verticalExpMoment_ennreal_le
    {C alpha : ℝ}
    (hinput : Lemma77TerminalHoldExpMomentInput C alpha) :
    lemma79PMFENNExpectation taoSection7HoldPMF
        (fun h =>
          ENNReal.ofReal (Real.exp (alpha * (h.l : ℝ)))) ≤
      ENNReal.ofReal C := by
  have hpoint :
      ∀ h : TaoSection7RenewalPoint,
        Real.exp (alpha * (h.l : ℝ)) ≤
          lemma77TerminalHoldExpWeight alpha h := by
    intro h
    unfold lemma77TerminalHoldExpWeight
    apply Real.exp_le_exp.mpr
    have hj : 0 ≤ (((h.j : ℕ) : ℝ)) := Nat.cast_nonneg _
    nlinarith [hinput.constants.2]
  calc
    lemma79PMFENNExpectation taoSection7HoldPMF
        (fun h =>
          ENNReal.ofReal (Real.exp (alpha * (h.l : ℝ)))) ≤
        ∑' h, taoSection7HoldPMF h *
          ENNReal.ofReal (lemma77TerminalHoldExpWeight alpha h) := by
      unfold lemma79PMFENNExpectation
      apply tsum_le_tsum
      intro h
      exact mul_le_mul_right
        (ENNReal.ofReal_le_ofReal (hpoint h)) _
    _ = ENNReal.ofReal
        (∑' h,
          (taoSection7HoldPMF h).toReal *
            lemma77TerminalHoldExpWeight alpha h) := by
      rw [ENNReal.ofReal_tsum_of_nonneg]
      · apply tsum_congr
        intro h
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (PMF.apply_ne_top taoSection7HoldPMF h)]
      · intro h
        exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
      · exact hinput.summable_weighted
    _ ≤ ENNReal.ofReal C :=
      ENNReal.ofReal_le_ofReal hinput.moment_le

private theorem lemma79VerticalExpWeight_cons
    (alpha : ℝ) (start : TaoSection7RenewalPoint) (N : ℕ)
    (h : TaoSection7RenewalPoint)
    (hs : List TaoSection7RenewalPoint) :
    ENNReal.ofReal
        (Real.exp (alpha *
          (lemma77HoldPrefixVerticalIncrement start (N + 1) (h :: hs) :
            ℝ))) =
      ENNReal.ofReal (Real.exp (alpha * (h.l : ℝ))) *
        ENNReal.ofReal
          (Real.exp (alpha *
            (lemma77HoldPrefixVerticalIncrement start N hs : ℝ))) := by
  have hstart :=
    lemma77HoldPrefixVerticalIncrement_start_eq
      (start + h) start N hs
  have hincrement :
      lemma77HoldPrefixVerticalIncrement start (N + 1) (h :: hs) =
        h.l + lemma77HoldPrefixVerticalIncrement start N hs := by
    simp [lemma77HoldPrefixVerticalIncrement, prefixVerticalIncrement,
      taoSection7RenewalPathPoint] at hstart ⊢
    omega
  rw [hincrement, Int.cast_add, mul_add, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]

theorem lemma79HoldListPMF_verticalExpMoment_ennreal_le
    (N : ℕ) (start : TaoSection7RenewalPoint)
    {C alpha : ℝ}
    (hinput : Lemma77TerminalHoldExpMomentInput C alpha) :
    lemma79PMFENNExpectation (taoSection7HoldListPMF N)
        (fun hs =>
          ENNReal.ofReal
            (Real.exp (alpha *
              (lemma77HoldPrefixVerticalIncrement start N hs : ℝ)))) ≤
      ENNReal.ofReal C ^ N := by
  induction N with
  | zero =>
      unfold lemma79PMFENNExpectation
      rw [tsum_eq_single []]
      · simp [taoSection7HoldListPMF, lemma77HoldPrefixVerticalIncrement,
          prefixVerticalIncrement]
      · intro hs hne
        simp [taoSection7HoldListPMF, hne]
  | succ N ih =>
      let W : List TaoSection7RenewalPoint → ENNReal := fun hs =>
        ENNReal.ofReal
          (Real.exp (alpha *
            (lemma77HoldPrefixVerticalIncrement start (N + 1) hs : ℝ)))
      let WT : List TaoSection7RenewalPoint → ENNReal := fun hs =>
        ENNReal.ofReal
          (Real.exp (alpha *
            (lemma77HoldPrefixVerticalIncrement start N hs : ℝ)))
      calc
        lemma79PMFENNExpectation (taoSection7HoldListPMF (N + 1)) W =
            lemma79PMFENNExpectation
              (taoSection7HoldPMF.bind fun h =>
                (taoSection7HoldListPMF N).map fun hs => h :: hs) W := by
          rfl
        _ = ∑' h, taoSection7HoldPMF h *
            lemma79PMFENNExpectation
              ((taoSection7HoldListPMF N).map fun hs => h :: hs) W :=
          lemma79PMFENNExpectation_bind _ _ _
        _ = ∑' h, taoSection7HoldPMF h *
            lemma79PMFENNExpectation (taoSection7HoldListPMF N)
              (W ∘ fun hs => h :: hs) := by
          apply tsum_congr
          intro h
          rw [lemma79PMFENNExpectation_map]
        _ = ∑' h, taoSection7HoldPMF h *
            (ENNReal.ofReal (Real.exp (alpha * (h.l : ℝ))) *
              lemma79PMFENNExpectation (taoSection7HoldListPMF N) WT) := by
          apply tsum_congr
          intro h
          congr 1
          unfold lemma79PMFENNExpectation
          calc
            (∑' hs, taoSection7HoldListPMF N hs *
                (W ∘ fun hs => h :: hs) hs) =
                ∑' hs, taoSection7HoldListPMF N hs *
                  (ENNReal.ofReal (Real.exp (alpha * (h.l : ℝ))) *
                    WT hs) := by
              apply tsum_congr
              intro hs
              dsimp only [Function.comp_apply, W, WT]
              rw [lemma79VerticalExpWeight_cons]
            _ = ENNReal.ofReal (Real.exp (alpha * (h.l : ℝ))) *
                ∑' hs, taoSection7HoldListPMF N hs * WT hs := by
              calc
                (∑' hs, taoSection7HoldListPMF N hs *
                    (ENNReal.ofReal (Real.exp (alpha * (h.l : ℝ))) *
                      WT hs)) =
                    ∑' hs, ENNReal.ofReal
                      (Real.exp (alpha * (h.l : ℝ))) *
                        (taoSection7HoldListPMF N hs * WT hs) := by
                  apply tsum_congr
                  intro hs
                  ac_rfl
                _ = ENNReal.ofReal (Real.exp (alpha * (h.l : ℝ))) *
                    ∑' hs, taoSection7HoldListPMF N hs * WT hs :=
                  ENNReal.tsum_mul_left
        _ = (∑' h, taoSection7HoldPMF h *
              ENNReal.ofReal (Real.exp (alpha * (h.l : ℝ)))) *
            lemma79PMFENNExpectation (taoSection7HoldListPMF N) WT := by
          calc
            (∑' h, taoSection7HoldPMF h *
                (ENNReal.ofReal (Real.exp (alpha * (h.l : ℝ))) *
                  lemma79PMFENNExpectation (taoSection7HoldListPMF N) WT)) =
                ∑' h, (taoSection7HoldPMF h *
                  ENNReal.ofReal (Real.exp (alpha * (h.l : ℝ)))) *
                    lemma79PMFENNExpectation
                      (taoSection7HoldListPMF N) WT := by
              apply tsum_congr
              intro h
              ac_rfl
            _ = (∑' h, taoSection7HoldPMF h *
                  ENNReal.ofReal (Real.exp (alpha * (h.l : ℝ)))) *
                lemma79PMFENNExpectation (taoSection7HoldListPMF N) WT :=
              ENNReal.tsum_mul_right
        _ ≤ ENNReal.ofReal C * (ENNReal.ofReal C ^ N) := by
          apply mul_le_mul
          · simpa [lemma79PMFENNExpectation] using
              lemma79HoldPMF_verticalExpMoment_ennreal_le hinput
          · simpa [WT] using ih
          · exact bot_le
          · exact bot_le
        _ = ENNReal.ofReal C ^ (N + 1) := by
          rw [pow_succ']

theorem lemma79HoldListPMF_verticalTail_outerMeasure_le
    (P : ℕ) (start : TaoSection7RenewalPoint) (Y : ℝ) :
    (taoSection7HoldListPMF P).toOuterMeasure
        {fresh |
          Y ≤
            (lemma77HoldPrefixVerticalIncrement start P fresh : ℝ)} ≤
      ENNReal.ofReal
        ((15 : ℝ) ^ P *
          Real.exp
            (-(Real.log (21 / 20 : ℝ)) * Y)) := by
  let alpha : ℝ := Real.log (21 / 20 : ℝ)
  let F : List TaoSection7RenewalPoint → ENNReal := fun fresh =>
    ENNReal.ofReal
      (Real.exp
        (alpha *
          (lemma77HoldPrefixVerticalIncrement start P fresh : ℝ)))
  let cutoff : ENNReal := ENNReal.ofReal (Real.exp (alpha * Y))
  let Event : Set (List TaoSection7RenewalPoint) :=
    {fresh |
      Y ≤ (lemma77HoldPrefixVerticalIncrement start P fresh : ℝ)}
  have halpha : 0 < alpha := by
    dsimp [alpha]
    exact Real.log_pos (by norm_num : (1 : ℝ) < 21 / 20)
  have hmean :
      lemma79PMFENNExpectation (taoSection7HoldListPMF P) F ≤
        ENNReal.ofReal (15 : ℝ) ^ P := by
    simpa [F, alpha] using
      (lemma79HoldListPMF_verticalExpMoment_ennreal_le
        P start lemma77TerminalHoldExpMomentInput_log_21_div_20)
  have hsubset :
      Event ⊆ {fresh | cutoff ≤ F fresh} := by
    intro fresh hfresh
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr

    exact mul_le_mul_of_nonneg_left hfresh halpha.le
  have hmarkov :=
    lemma79_pmfToOuterMeasure_le_mul_le_expectation
      (taoSection7HoldListPMF P) F cutoff
  have hmul :
      (taoSection7HoldListPMF P).toOuterMeasure Event * cutoff ≤
        ENNReal.ofReal (15 : ℝ) ^ P := by
    calc
      (taoSection7HoldListPMF P).toOuterMeasure Event * cutoff ≤
          (taoSection7HoldListPMF P).toOuterMeasure
              {fresh | cutoff ≤ F fresh} * cutoff :=
        mul_le_mul_left
          ((taoSection7HoldListPMF P).toOuterMeasure.mono hsubset) _
      _ ≤ lemma79PMFENNExpectation (taoSection7HoldListPMF P) F :=
        hmarkov
      _ ≤ ENNReal.ofReal (15 : ℝ) ^ P := hmean
  have hcutoff0 : cutoff ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hcutoffTop : cutoff ≠ ⊤ := ENNReal.ofReal_ne_top
  have htargetMul :
      ENNReal.ofReal
          ((15 : ℝ) ^ P * Real.exp (-alpha * Y)) * cutoff =
        ENNReal.ofReal (15 : ℝ) ^ P := by
    dsimp [cutoff]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (15 : ℝ) ^ P *
      Real.exp (-alpha * Y))]
    rw [← ENNReal.ofReal_pow (by norm_num : 0 ≤ (15 : ℝ))]
    congr 1
    calc
      (15 : ℝ) ^ P * Real.exp (-alpha * Y) * Real.exp (alpha * Y) =
          (15 : ℝ) ^ P *
            (Real.exp (-alpha * Y) * Real.exp (alpha * Y)) := by
        ring
      _ = (15 : ℝ) ^ P := by
        rw [← Real.exp_add]
        ring_nf
        simp
  apply (ENNReal.mul_le_mul_iff_right hcutoff0 hcutoffTop).mp
  change cutoff *
      (taoSection7HoldListPMF P).toOuterMeasure Event ≤
    cutoff * ENNReal.ofReal
      ((15 : ℝ) ^ P *
        Real.exp (-(Real.log (21 / 20 : ℝ)) * Y))
  calc
    cutoff * (taoSection7HoldListPMF P).toOuterMeasure Event =
        (taoSection7HoldListPMF P).toOuterMeasure Event * cutoff := by
      ac_rfl
    _ ≤ ENNReal.ofReal (15 : ℝ) ^ P := hmul
    _ = ENNReal.ofReal
          ((15 : ℝ) ^ P * Real.exp (-alpha * Y)) * cutoff :=
      htargetMul.symm
    _ = cutoff * ENNReal.ofReal
          ((15 : ℝ) ^ P *
            Real.exp (-(Real.log (21 / 20 : ℝ)) * Y)) := by
      dsimp [alpha]
      ac_rfl

theorem lemma79CanonicalFreshVerticalTailEvent_outerMeasure_le
    (P X : ℕ) (start : TaoSection7RenewalPoint) :
    (taoSection7HoldListPMF P).toOuterMeasure
        (lemma79CanonicalFreshVerticalTailEvent start P X) ≤
      ENNReal.ofReal
        ((15 : ℝ) ^ P *
          Real.exp
            (-(Real.log (21 / 20 : ℝ)) * (X : ℝ))) := by
  have hEvent :
      lemma79CanonicalFreshVerticalTailEvent start P X =
        {fresh |
          (X : ℝ) ≤
            (lemma77HoldPrefixVerticalIncrement start P fresh : ℝ)} := by
    ext fresh
    simp only [lemma79CanonicalFreshVerticalTailEvent, Set.mem_ofPred_eq]
    constructor <;> intro h
    · exact_mod_cast h
    · exact_mod_cast h
  rw [hEvent]
  exact lemma79HoldListPMF_verticalTail_outerMeasure_le P start (X : ℝ)

theorem lemma79_verticalMoment_prefactor_le_alphaEighth
    (P Aweight : ℕ) (hAweight : 8 ≤ Aweight) :
    (15 : ℝ) ^ P *
        Real.exp
          (-(Real.log (21 / 20 : ℝ)) *
            ((Aweight : ℝ) ^ 2 * ((P : ℝ) + 1))) ≤
      Real.exp
        (-(Real.log (21 / 20 : ℝ) / 8) *
          ((Aweight : ℝ) ^ 2 * ((P : ℝ) + 1))) := by
  let alpha : ℝ := Real.log (21 / 20 : ℝ)
  have halpha : 0 < alpha := by
    dsimp [alpha]
    exact Real.log_pos (by norm_num : (1 : ℝ) < 21 / 20)
  have hpow : (15 : ℝ) < (21 / 20 : ℝ) ^ 56 := by
    norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hlog15 : Real.log (15 : ℝ) ≤ 56 * alpha := by
    simpa [alpha] using hlog.le
  have hAreal : (8 : ℝ) ≤ Aweight := by
    exact_mod_cast hAweight
  have hAsq : (64 : ℝ) ≤ (Aweight : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((Aweight : ℝ) - 8)]
  have hscale :
      64 * ((P : ℝ) + 1) ≤
        (Aweight : ℝ) ^ 2 * ((P : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right hAsq (by positivity)
  have hpRate :
      56 * (P : ℝ) ≤
        (7 / 8 : ℝ) *
          ((Aweight : ℝ) ^ 2 * ((P : ℝ) + 1)) := by
    nlinarith
  have hlogRate :
      (P : ℝ) * Real.log (15 : ℝ) ≤
        (7 / 8 : ℝ) * alpha *
          ((Aweight : ℝ) ^ 2 * ((P : ℝ) + 1)) := by
    calc
      (P : ℝ) * Real.log (15 : ℝ) ≤
          (P : ℝ) * (56 * alpha) :=
        mul_le_mul_of_nonneg_left hlog15 (Nat.cast_nonneg P)
      _ = (56 * (P : ℝ)) * alpha := by ring
      _ ≤ ((7 / 8 : ℝ) *
          ((Aweight : ℝ) ^ 2 * ((P : ℝ) + 1))) * alpha :=
        mul_le_mul_of_nonneg_right hpRate halpha.le
      _ = (7 / 8 : ℝ) * alpha *
          ((Aweight : ℝ) ^ 2 * ((P : ℝ) + 1)) := by ring
  have h15pow :
      (15 : ℝ) ^ P =
        Real.exp ((P : ℝ) * Real.log (15 : ℝ)) := by
    calc
      (15 : ℝ) ^ P =
          (Real.exp (Real.log (15 : ℝ))) ^ P := by
        rw [Real.exp_log (by norm_num : 0 < (15 : ℝ))]
      _ = Real.exp ((P : ℝ) * Real.log (15 : ℝ)) := by
        rw [← Real.exp_nat_mul]
  rw [h15pow, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

theorem lemma79CanonicalFreshVerticalTailEvent_outerMeasure_le_alphaEighth
    (P Aweight : ℕ) (start : TaoSection7RenewalPoint)
    (hAweight : 8 ≤ Aweight) :
    (taoSection7HoldListPMF P).toOuterMeasure
        (lemma79CanonicalFreshVerticalTailEvent
          start P (Aweight ^ 2 * (P + 1))) ≤
      ENNReal.ofReal
        (Real.exp
          (-(Real.log (21 / 20 : ℝ) / 8) *
            ((Aweight : ℝ) ^ 2 * ((P : ℝ) + 1)))) := by
  calc
    (taoSection7HoldListPMF P).toOuterMeasure
        (lemma79CanonicalFreshVerticalTailEvent
          start P (Aweight ^ 2 * (P + 1))) ≤
        ENNReal.ofReal
          ((15 : ℝ) ^ P *
            Real.exp
              (-(Real.log (21 / 20 : ℝ)) *
                ((Aweight ^ 2 * (P + 1) : ℕ) : ℝ))) :=
      lemma79CanonicalFreshVerticalTailEvent_outerMeasure_le
        P (Aweight ^ 2 * (P + 1)) start
    _ = ENNReal.ofReal
          ((15 : ℝ) ^ P *
            Real.exp
              (-(Real.log (21 / 20 : ℝ)) *
                ((Aweight : ℝ) ^ 2 * ((P : ℝ) + 1)))) := by
      congr 2
      push_cast
      ring
    _ ≤ ENNReal.ofReal
          (Real.exp
            (-(Real.log (21 / 20 : ℝ) / 8) *
              ((Aweight : ℝ) ^ 2 * ((P : ℝ) + 1)))) :=
      ENNReal.ofReal_le_ofReal
        (lemma79_verticalMoment_prefactor_le_alphaEighth
          P Aweight hAweight)

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.HoldListHorizontalTail
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Case3SourceStoppingRun.Lemma79TailExpectation

namespace TaoSection7Lemma77

theorem taoSection7HoldListPMF_horizontalTail_outerMeasure_le
    (P m : ℕ) :
    (taoSection7HoldListPMF P).toOuterMeasure
        {fresh | m ≤ 10 * lemma77HoldPrefixHorizontalDelta P fresh} ≤
      ENNReal.ofReal
        (Real.exp (((P : ℝ) / 2) - ((m : ℝ) / 160))) := by
  let t : ℝ := 1 / 16
  let F : List TaoSection7RenewalPoint → ENNReal := fun fresh =>
    ENNReal.ofReal
      (Real.exp (t * (lemma77HoldPrefixHorizontalDelta P fresh : ℝ)))
  let cutoff : ENNReal := ENNReal.ofReal (Real.exp ((m : ℝ) / 160))
  let Event : Set (List TaoSection7RenewalPoint) :=
    {fresh | m ≤ 10 * lemma77HoldPrefixHorizontalDelta P fresh}
  have hscalar := taoSection7Geom4ExpMoment_le_exp_eight_mul
    (t := t) (by norm_num [t]) (by norm_num [t])
  have hmgf := taoSection7HoldListPMF_horizontalExpMoment_ennreal
    P hscalar.1
  have hmean :
      lemma79PMFENNExpectation (taoSection7HoldListPMF P) F ≤
        ENNReal.ofReal (Real.exp ((P : ℝ) / 2)) := by
    unfold lemma79PMFENNExpectation
    change (∑' fresh, taoSection7HoldListPMF P fresh * F fresh) ≤ _
    rw [show (∑' fresh, taoSection7HoldListPMF P fresh * F fresh) =
        ENNReal.ofReal (taoSection7Geom4ExpMoment t) ^ P by
      simpa [F, t] using hmgf]
    calc
      ENNReal.ofReal (taoSection7Geom4ExpMoment t) ^ P ≤
          ENNReal.ofReal (Real.exp (8 * t)) ^ P :=
        pow_le_pow_left' (ENNReal.ofReal_le_ofReal hscalar.2) P
      _ = ENNReal.ofReal ((Real.exp (8 * t)) ^ P) := by
        rw [ENNReal.ofReal_pow (Real.exp_nonneg _)]
      _ = ENNReal.ofReal (Real.exp ((P : ℝ) / 2)) := by
        congr 1
        rw [← Real.exp_nat_mul]
        dsimp [t]
        ring_nf
  have hsubset :
      Event ⊆ {fresh | cutoff ≤ F fresh} := by
    intro fresh hfresh
    have hcast :
        (m : ℝ) ≤
          10 * (lemma77HoldPrefixHorizontalDelta P fresh : ℝ) := by
      exact_mod_cast hfresh
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    dsimp [cutoff, F, t]
    nlinarith
  have hmarkov := lemma79_pmfToOuterMeasure_le_mul_le_expectation
    (taoSection7HoldListPMF P) F cutoff
  have hmul :
      (taoSection7HoldListPMF P).toOuterMeasure Event * cutoff ≤
        ENNReal.ofReal (Real.exp ((P : ℝ) / 2)) := by
    calc
      (taoSection7HoldListPMF P).toOuterMeasure Event * cutoff ≤
          (taoSection7HoldListPMF P).toOuterMeasure
              {fresh | cutoff ≤ F fresh} * cutoff :=
        mul_le_mul_left ((taoSection7HoldListPMF P).toOuterMeasure.mono hsubset) _
      _ ≤ lemma79PMFENNExpectation (taoSection7HoldListPMF P) F := hmarkov
      _ ≤ ENNReal.ofReal (Real.exp ((P : ℝ) / 2)) := hmean
  have hcutoff0 : cutoff ≠ 0 := by
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hcutoffTop : cutoff ≠ ⊤ := ENNReal.ofReal_ne_top
  have htargetMul :
      ENNReal.ofReal
          (Real.exp (((P : ℝ) / 2) - ((m : ℝ) / 160))) * cutoff =
        ENNReal.ofReal (Real.exp ((P : ℝ) / 2)) := by
    dsimp [cutoff]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 1
    rw [← Real.exp_add]
    congr 1
    ring
  apply (ENNReal.mul_le_mul_iff_right hcutoff0 hcutoffTop).mp
  change cutoff *
      (taoSection7HoldListPMF P).toOuterMeasure Event ≤
    cutoff * ENNReal.ofReal
      (Real.exp (((P : ℝ) / 2) - ((m : ℝ) / 160)))
  calc
    cutoff * (taoSection7HoldListPMF P).toOuterMeasure Event =
        (taoSection7HoldListPMF P).toOuterMeasure Event * cutoff := by
      ac_rfl
    _ ≤
        ENNReal.ofReal (Real.exp ((P : ℝ) / 2)) := hmul
    _ = ENNReal.ofReal
          (Real.exp (((P : ℝ) / 2) - ((m : ℝ) / 160))) * cutoff :=
      htargetMul.symm
    _ = cutoff * ENNReal.ofReal
          (Real.exp (((P : ℝ) / 2) - ((m : ℝ) / 160))) := by
      ac_rfl

end TaoSection7Lemma77

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QEndpointFreshOutsideEprimeSourceWidth
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma710

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

theorem lemma79OutsideEprimeKernelWidths_of_currentScale_admissible
    {n m p fpGap R : ℕ}
    {old : TaoSection7Triangle} {entry : TaoSection7RenewalPoint}
    {M S sMin : ℝ}
    (hscale :
      TaoSection7Lemma710CurrentScaleControls
        n old entry.toPoint M S)
    (hm : 2 ≤ m)
    (hM : M = (m : ℝ))
    (hgapAlign : old.cornerL - entry.l = (fpGap : ℤ))
    (hadmissible :
      TaoSection7Case3EStarUsedOffsetAdmissible m p sMin)
    (hR : (R : ℝ) ≤ sMin / 10) :
    (R : ℝ) ^ 2 ≤ 1 + (fpGap : ℝ) ∧
      (sigmaSeparationScale sMin) ^ 2 ≤ 1 + (fpGap : ℝ) := by
  have hm_gt_one : 1 < m := by omega
  have hm_gt_one_real : (1 : ℝ) < (m : ℝ) := by
    exact_mod_cast hm_gt_one
  have hMlarge : 1 < M := by
    rw [hM]
    exact hm_gt_one_real
  have hdepth :
      old.verticalDepth entry.toPoint = (fpGap : ℤ) := by
    simpa [TaoSection7Triangle.verticalDepth,
      TaoSection7RenewalPoint.toPoint] using hgapAlign
  have hS_fpGap : S = (fpGap : ℝ) := by
    calc
      S = ((old.verticalDepth entry.toPoint : ℤ) : ℝ) :=
        hscale.S_def
      _ = ((fpGap : ℤ) : ℝ) :=
        congrArg (fun z : ℤ => (z : ℝ)) hdepth
      _ = (fpGap : ℝ) := by norm_num
  have hgap :
      M / (Real.log M) ^ 2 ≤ (fpGap : ℝ) := by
    calc
      M / (Real.log M) ^ 2 ≤ S := hscale.hMlower
      _ = (fpGap : ℝ) := hS_fpGap
  have hsMin_nonneg : 0 ≤ sMin :=
    le_trans (by norm_num) hadmissible.2.1
  have hsMin_le : sMin ≤ M ^ (2 / 5 : ℝ) := by
    calc
      sMin ≤ (m : ℝ) ^ (2 / 5 : ℝ) := hadmissible.2.2
      _ = M ^ (2 / 5 : ℝ) := by rw [hM]
  exact
    lemma79OutsideEprimeKernelWidths_of_sourceScale
      hMlarge hsMin_nonneg hsMin_le hgap hR

theorem lemma79OutsideEprimeKernelWidths_of_baseKcutSchedule
    {allowed : Finset ℕ}
    {n base m Kcut p fpGap R : ℕ}
    {old : TaoSection7Triangle} {entry : TaoSection7RenewalPoint}
    {M S : ℝ}
    (hscale :
      TaoSection7Lemma710CurrentScaleControls
        n old entry.toPoint M S)
    (hm : 2 ≤ m)
    (hM : M = (m : ℝ))
    (hgapAlign : old.cornerL - entry.l = (fpGap : ℤ))
    (hschedule :
      TaoSection7Case3BaseKcutAdmissibilitySchedule
        allowed base m Kcut)
    (hp : p ∈ allowed)
    (hR :
      (R : ℝ) ≤
        taoSection7Case3LargeTriangleBoundWithBase
          (base : ℝ) Kcut p / 10) :
    (R : ℝ) ^ 2 ≤ 1 + (fpGap : ℝ) ∧
      (sigmaSeparationScale
        (taoSection7Case3LargeTriangleBoundWithBase
          (base : ℝ) Kcut p)) ^ 2 ≤
        1 + (fpGap : ℝ) := by
  exact
    lemma79OutsideEprimeKernelWidths_of_currentScale_admissible
      hscale hm hM hgapAlign (hschedule.admissible hp) hR

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QEndpointFreshEprimeMasterWidth
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

theorem lemma79EprimeMasterWidth_of_currentScale
    {n fpGap : ℕ}
    {old : TaoSection7Triangle} {entry : TaoSection7RenewalPoint}
    {M sMin : ℝ}
    (hscale :
      TaoSection7Lemma710CurrentScaleControls
        n old entry.toPoint M (fpGap : ℝ))
    (hsMin_nonneg : 0 ≤ sMin)
    (hsMin_le : sMin ≤ M ^ (2 / 5 : ℝ)) :
    sMin ^ 2 ≤ 100 * (fpGap : ℝ) :=
  lemma79_sMin_sq_le_hundred_mul_gap
    hscale.M_large hsMin_nonneg hsMin_le hscale.hMlower

theorem lemma79EprimeMasterWidth_of_currentScale_admissible
    {n m p fpGap : ℕ}
    {old : TaoSection7Triangle} {entry : TaoSection7RenewalPoint}
    {M sMin : ℝ}
    (hscale :
      TaoSection7Lemma710CurrentScaleControls
        n old entry.toPoint M (fpGap : ℝ))
    (hM : M = (m : ℝ))
    (hadmissible :
      TaoSection7Case3EStarUsedOffsetAdmissible m p sMin) :
    sMin ^ 2 ≤ 100 * (fpGap : ℝ) := by
  apply lemma79EprimeMasterWidth_of_currentScale hscale
  · exact le_trans (by norm_num) hadmissible.2.1
  · calc
      sMin ≤ (m : ℝ) ^ (2 / 5 : ℝ) := hadmissible.2.2
      _ = M ^ (2 / 5 : ℝ) := by rw [hM]

theorem lemma79_sMin_div_sixteen_le_gap_threeFifths
    {sMin gap : ℝ}
    (hgap_nonneg : 0 ≤ gap)
    (hsMin : 1 ≤ sMin)
    (hmaster : sMin ^ 2 ≤ 100 * gap) :
    sMin / 16 ≤ gap ^ (3 / 5 : ℝ) := by
  have hsMin_nonneg : 0 ≤ sMin := le_trans (by norm_num) hsMin
  have hsMin5_nonneg : 0 ≤ sMin ^ 5 := pow_nonneg hsMin_nonneg 5
  have hsMin5_le6 : sMin ^ 5 ≤ sMin ^ 6 := by
    calc
      sMin ^ 5 ≤ sMin ^ 5 * sMin :=
        by
          simpa using
            (mul_le_mul_of_nonneg_left hsMin hsMin5_nonneg)
      _ = sMin ^ 6 := by ring
  have hcube :
      (sMin ^ 2) ^ 3 ≤ (100 * gap) ^ 3 :=
    pow_le_pow_left₀ (sq_nonneg sMin) hmaster 3
  have hsMin6_le :
      sMin ^ 6 ≤ (100 : ℝ) ^ 3 * gap ^ 3 := by
    calc
      sMin ^ 6 = (sMin ^ 2) ^ 3 := by ring
      _ ≤ (100 * gap) ^ 3 := hcube
      _ = (100 : ℝ) ^ 3 * gap ^ 3 := by ring
  have hconstant : (100 : ℝ) ^ 3 ≤ 16 ^ 5 := by
    norm_num
  have hscaled :
      (100 : ℝ) ^ 3 * gap ^ 3 ≤ 16 ^ 5 * gap ^ 3 :=
    mul_le_mul_of_nonneg_right hconstant (pow_nonneg hgap_nonneg 3)
  have hsMin5_le :
      sMin ^ 5 ≤ 16 ^ 5 * gap ^ 3 :=
    hsMin5_le6.trans (hsMin6_le.trans hscaled)
  have hdivPow :
      (sMin / 16) ^ 5 ≤ gap ^ 3 := by
    rw [div_pow]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 16 ^ 5)).2
    simpa [mul_comm] using hsMin5_le
  have hgapRpowPow :
      (gap ^ (3 / 5 : ℝ)) ^ 5 = gap ^ 3 := by
    calc
      (gap ^ (3 / 5 : ℝ)) ^ (5 : ℕ) =
          (gap ^ (3 / 5 : ℝ)) ^ (5 : ℝ) :=
        (Real.rpow_natCast (gap ^ (3 / 5 : ℝ)) 5).symm
      _ = gap ^ ((3 / 5 : ℝ) * 5) :=
        (Real.rpow_mul hgap_nonneg (3 / 5 : ℝ) 5).symm
      _ = gap ^ (3 : ℝ) := by norm_num
      _ = gap ^ (3 : ℕ) := Real.rpow_natCast gap 3
  apply
    (pow_le_pow_iff_left₀
      (div_nonneg hsMin_nonneg (by norm_num))
      (Real.rpow_nonneg hgap_nonneg _)
      (by norm_num : (5 : ℕ) ≠ 0)).1
  rw [hgapRpowPow]
  exact hdivPow

theorem lemma79EprimeMasterWidth_and_threeFifths_of_currentScale_admissible
    {n m p fpGap : ℕ}
    {old : TaoSection7Triangle} {entry : TaoSection7RenewalPoint}
    {M sMin : ℝ}
    (hscale :
      TaoSection7Lemma710CurrentScaleControls
        n old entry.toPoint M (fpGap : ℝ))
    (hM : M = (m : ℝ))
    (hadmissible :
      TaoSection7Case3EStarUsedOffsetAdmissible m p sMin) :
    sMin ^ 2 ≤ 100 * (fpGap : ℝ) ∧
      sMin / 16 ≤ (fpGap : ℝ) ^ (3 / 5 : ℝ) := by
  have hmaster :=
    lemma79EprimeMasterWidth_of_currentScale_admissible
      hscale hM hadmissible
  exact
    ⟨hmaster,
      lemma79_sMin_div_sixteen_le_gap_threeFifths
        (Nat.cast_nonneg fpGap) hadmissible.2.1 hmaster⟩

theorem lemma79EprimeMasterWidth_and_threeFifths_of_baseKcutSchedule
    {allowed : Finset ℕ}
    {n base m Kcut p fpGap : ℕ}
    {old : TaoSection7Triangle} {entry : TaoSection7RenewalPoint}
    (hscale :
      TaoSection7Lemma710CurrentScaleControls
        n old entry.toPoint (m : ℝ) (fpGap : ℝ))
    (hschedule :
      TaoSection7Case3BaseKcutAdmissibilitySchedule
        allowed base m Kcut)
    (hp : p ∈ allowed) :
    let sMin :=
      taoSection7Case3LargeTriangleBoundWithBase
        (base : ℝ) Kcut p
    sMin ^ 2 ≤ 100 * (fpGap : ℝ) ∧
      sMin / 16 ≤ (fpGap : ℝ) ^ (3 / 5 : ℝ) := by
  dsimp only
  exact
    lemma79EprimeMasterWidth_and_threeFifths_of_currentScale_admissible
      hscale rfl (hschedule.admissible hp)

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QEndpointFreshEprimeHorizontalTail
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

theorem lemma79_threeFifthsTail_le_scale
    {fpGap : ℕ} {K c sMin X : ℝ}
    (hK : 0 < K) (hc : 0 < c)
    (hsMin : 1 ≤ sMin) (hX : 1 ≤ X)
    (hmaster : sMin ^ 2 ≤ 100 * (fpGap : ℝ)) :
    K * Real.exp (-c * (fpGap : ℝ) ^ (1 / 5 : ℝ)) ≤
      (270 * K / c ^ 3) * X / sMin := by
  have hsMin_pos : 0 < sMin := lt_of_lt_of_le zero_lt_one hsMin
  have hsMin_nonneg : 0 ≤ sMin := hsMin_pos.le
  have hgap_pos : 0 < (fpGap : ℝ) := by
    by_contra hnot
    have hgap_zero : (fpGap : ℝ) = 0 :=
      le_antisymm (le_of_not_gt hnot) (Nat.cast_nonneg fpGap)
    rw [hgap_zero, mul_zero] at hmaster
    nlinarith [sq_pos_of_pos hsMin_pos]
  have hgapNat : 1 ≤ fpGap := by
    have : 0 < fpGap := by exact_mod_cast hgap_pos
    omega
  have hgap_one : (1 : ℝ) ≤ fpGap := by
    exact_mod_cast hgapNat
  let y : ℝ := (fpGap : ℝ) ^ (1 / 5 : ℝ)
  have hy_one : 1 ≤ y := by
    dsimp [y]
    exact Real.one_le_rpow hgap_one (by norm_num)
  have hy_nonneg : 0 ≤ y := le_trans zero_le_one hy_one
  have hy5 : y ^ 5 = (fpGap : ℝ) := by
    dsimp [y]
    calc
      ((fpGap : ℝ) ^ (1 / 5 : ℝ)) ^ (5 : ℕ) =
          ((fpGap : ℝ) ^ (1 / 5 : ℝ)) ^ (5 : ℝ) :=
        (Real.rpow_natCast ((fpGap : ℝ) ^ (1 / 5 : ℝ)) 5).symm
      _ = (fpGap : ℝ) ^ ((1 / 5 : ℝ) * 5) :=
        (Real.rpow_mul (Nat.cast_nonneg fpGap) (1 / 5 : ℝ) 5).symm
      _ = (fpGap : ℝ) ^ (1 : ℝ) := by norm_num
      _ = (fpGap : ℝ) := by simp
  have hy5_nonneg : 0 ≤ y ^ 5 := pow_nonneg hy_nonneg 5
  have hy5_le6 : y ^ 5 ≤ y ^ 6 := by
    calc
      y ^ 5 ≤ y ^ 5 * y := by
        simpa using mul_le_mul_of_nonneg_left hy_one hy5_nonneg
      _ = y ^ 6 := by ring
  have hsMin_sq_le :
      sMin ^ 2 ≤ (10 * y ^ 3) ^ 2 := by
    calc
      sMin ^ 2 ≤ 100 * (fpGap : ℝ) := hmaster
      _ = 100 * y ^ 5 := by rw [hy5]
      _ ≤ 100 * y ^ 6 :=
        mul_le_mul_of_nonneg_left hy5_le6 (by norm_num)
      _ = (10 * y ^ 3) ^ 2 := by ring
  have hsMin_le : sMin ≤ 10 * y ^ 3 :=
    (sq_le_sq₀ hsMin_nonneg
      (mul_nonneg (by norm_num) (pow_nonneg hy_nonneg 3))).1
      hsMin_sq_le
  have hu_nonneg : 0 ≤ c * y := mul_nonneg hc.le hy_nonneg
  have hbase_nonneg :
      0 ≤ (c * y / 3) * Real.exp (-(c * y / 3)) :=
    mul_nonneg (div_nonneg hu_nonneg (by norm_num)) (Real.exp_pos _).le
  have hmul :=
    Real.mul_exp_neg_le_exp_neg_one (c * y / 3)
  have hcube :
      ((c * y / 3) * Real.exp (-(c * y / 3))) ^ 3 ≤
        Real.exp (-1) ^ 3 :=
    pow_le_pow_left₀ hbase_nonneg hmul 3
  have hexpCube :
      Real.exp (-(c * y / 3)) ^ 3 =
        Real.exp (-(c * y)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have huCube :
      (c * y) ^ 3 * Real.exp (-(c * y)) ≤ 27 := by
    calc
      (c * y) ^ 3 * Real.exp (-(c * y)) =
          (c * y) ^ 3 * (Real.exp (-(c * y / 3)) ^ 3) := by
        rw [hexpCube]
      _ =
          27 *
            (((c * y / 3) * Real.exp (-(c * y / 3))) ^ 3) := by
        rw [mul_pow]
        ring
      _ ≤ 27 * (Real.exp (-1) ^ 3) :=
        mul_le_mul_of_nonneg_left hcube (by norm_num)
      _ = 27 * Real.exp (-3) := by
        rw [← Real.exp_nat_mul]
        congr 2
        ring
      _ ≤ 27 := by
        have hexp_le : Real.exp (-3) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by norm_num)
        nlinarith
  have hdenom : 0 < c ^ 3 * sMin :=
    mul_pos (pow_pos hc 3) hsMin_pos
  have hrhs :
      (270 * K / c ^ 3) * X / sMin =
        (270 * K * X) / (c ^ 3 * sMin) := by
    field_simp [hc.ne', hsMin_pos.ne']
  rw [hrhs]
  apply (le_div_iff₀ hdenom).2
  change
    (K * Real.exp (-c * (fpGap : ℝ) ^ (1 / 5 : ℝ))) *
        (c ^ 3 * sMin) ≤
      270 * K * X
  have hcross :
      (K * Real.exp (-(c * y))) * (c ^ 3 * sMin) ≤
        270 * K * X := by
    calc
      (K * Real.exp (-(c * y))) * (c ^ 3 * sMin) =
          (K * Real.exp (-(c * y)) * c ^ 3) * sMin := by ring
      _ ≤ (K * Real.exp (-(c * y)) * c ^ 3) * (10 * y ^ 3) :=
        mul_le_mul_of_nonneg_left hsMin_le
          (mul_nonneg
            (mul_nonneg hK.le (Real.exp_pos _).le)
            (pow_nonneg hc.le 3))
      _ = 10 * K * ((c * y) ^ 3 * Real.exp (-(c * y))) := by
        ring
      _ ≤ 10 * K * 27 :=
        mul_le_mul_of_nonneg_left huCube (mul_nonneg (by norm_num) hK.le)
      _ ≤ 270 * K * X := by
        nlinarith
  simpa [y] using hcross

theorem lemma79CanonicalFreshHorizontalTailEvent_outerMeasure_le
    (P : ℕ) (t : ℝ) :
    (taoSection7HoldListPMF P).toOuterMeasure
        (lemma79CanonicalFreshHorizontalTailEvent P t) ≤
      ENNReal.ofReal
        (Real.exp ((P : ℝ) / 2 - t / 16)) := by
  let mTail : ℕ := 10 * ⌈t⌉₊
  have hEvent :
      lemma79CanonicalFreshHorizontalTailEvent P t =
        {fresh |
          mTail ≤
            10 * lemma77HoldPrefixHorizontalDelta P fresh} := by
    ext fresh
    change
      t ≤ (lemma77HoldPrefixHorizontalDelta P fresh : ℝ) ↔
        mTail ≤ 10 * lemma77HoldPrefixHorizontalDelta P fresh
    dsimp [mTail]
    rw [Nat.mul_le_mul_left_iff (by norm_num : 0 < 10)]
    exact
      (Nat.ceil_le
        (a := t)
        (n := lemma77HoldPrefixHorizontalDelta P fresh)).symm
  rw [hEvent]
  calc
    (taoSection7HoldListPMF P).toOuterMeasure
        {fresh |
          mTail ≤ 10 * lemma77HoldPrefixHorizontalDelta P fresh} ≤
        ENNReal.ofReal
          (Real.exp
            ((P : ℝ) / 2 - (mTail : ℝ) / 160)) :=
      taoSection7HoldListPMF_horizontalTail_outerMeasure_le P mTail
    _ ≤ ENNReal.ofReal
          (Real.exp ((P : ℝ) / 2 - t / 16)) := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have htceil : t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
      dsimp [mTail]
      push_cast
      nlinarith

theorem lemma79CanonicalFreshHorizontalTailEvent_outerMeasure_le_sevenSixtyFour
    (P Aweight fpGap : ℕ) (sMin : ℝ)
    (hAweight : 8 ≤ Aweight)
    (hlarge :
      30 * ((Aweight : ℝ) ^ 2 * ((P : ℝ) + 1)) ≤ sMin)
    (hthreeFifths :
      sMin / 16 ≤ (fpGap : ℝ) ^ (3 / 5 : ℝ)) :
    (taoSection7HoldListPMF P).toOuterMeasure
        (lemma79CanonicalFreshHorizontalTailEvent
          P ((fpGap : ℝ) ^ (3 / 5 : ℝ))) ≤
      ENNReal.ofReal
        (Real.exp
          (-(7 / 64 : ℝ) *
            ((Aweight : ℝ) ^ 2 * ((P : ℝ) + 1)))) := by
  let X : ℝ := (Aweight : ℝ) ^ 2 * ((P : ℝ) + 1)
  let t : ℝ := (fpGap : ℝ) ^ (3 / 5 : ℝ)
  have hAreal : (8 : ℝ) ≤ Aweight := by
    exact_mod_cast hAweight
  have hAsq : (64 : ℝ) ≤ (Aweight : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((Aweight : ℝ) - 8)]
  have hXlower : 64 * ((P : ℝ) + 1) ≤ X := by
    dsimp [X]
    exact mul_le_mul_of_nonneg_right hAsq (by positivity)
  have hpHalf : (P : ℝ) / 2 ≤ X / 128 := by
    nlinarith
  have htLower : 15 * X / 128 ≤ t / 16 := by
    dsimp [X, t] at hlarge hthreeFifths ⊢
    nlinarith
  have hexponent :
      (P : ℝ) / 2 - t / 16 ≤ -(7 / 64 : ℝ) * X := by
    nlinarith
  calc
    (taoSection7HoldListPMF P).toOuterMeasure
        (lemma79CanonicalFreshHorizontalTailEvent P t) ≤
        ENNReal.ofReal
          (Real.exp ((P : ℝ) / 2 - t / 16)) :=
      lemma79CanonicalFreshHorizontalTailEvent_outerMeasure_le P t
    _ ≤ ENNReal.ofReal
          (Real.exp (-(7 / 64 : ℝ) * X)) :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexponent)
    _ = ENNReal.ofReal
          (Real.exp
            (-(7 / 64 : ℝ) *
              ((Aweight : ℝ) ^ 2 * ((P : ℝ) + 1)))) := by
      rfl

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QEndpointFreshEprimeMarginalMass
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

theorem lemma79CanonicalEprimeVerticalEndpointEvent_outerMeasure_eq
    (J : ℕ) (entry : TaoSection7RenewalPoint) (fpGap X : ℕ) :
    (lemma79CanonicalEndpointFreshPMF J entry fpGap).toOuterMeasure
        (lemma79CanonicalEprimeVerticalEndpointEvent fpGap X) =
      (lemma77CanonicalFirstPassageEndpointPMF entry fpGap).toOuterMeasure
        (lemma77CanonicalVerticalOvershootTailEvent fpGap X) := by
  change
    (lemma79CanonicalEndpointFreshPMF J entry fpGap).toOuterMeasure
        (Prod.fst ⁻¹'
          lemma77CanonicalVerticalOvershootTailEvent fpGap X) = _
  rw [← PMF.toOuterMeasure_map_apply,
    lemma79CanonicalEndpointFreshPMF_map_fst_eq]

theorem lemma79CanonicalEprimeFreshVerticalEvent_outerMeasure_eq
    {J p : ℕ} (hpJ : p ≤ J)
    (entry : TaoSection7RenewalPoint) (fpGap X : ℕ) :
    (lemma79CanonicalEndpointFreshPMF J entry fpGap).toOuterMeasure
        (lemma79CanonicalEprimeFreshVerticalEvent entry p X) =
      (taoSection7HoldListPMF p).toOuterMeasure
        (lemma79CanonicalFreshVerticalTailEvent entry p X) := by
  change
    (lemma79CanonicalEndpointFreshPMF J entry fpGap).toOuterMeasure
        ((fun atom :
            (ℕ × ℤ) × List TaoSection7RenewalPoint =>
              atom.2.take p) ⁻¹'
          lemma79CanonicalFreshVerticalTailEvent entry p X) = _
  rw [← PMF.toOuterMeasure_map_apply,
    lemma79CanonicalEndpointFreshPMF_map_fresh_take_eq_of_le
      (P := p) (J := J) hpJ entry fpGap]

theorem lemma79CanonicalEprimeHorizontalEndpointEvent_outerMeasure_eq
    (J : ℕ) (entry : TaoSection7RenewalPoint)
    (fpGap : ℕ) (t : ℝ) :
    (lemma79CanonicalEndpointFreshPMF J entry fpGap).toOuterMeasure
        (lemma79CanonicalEprimeHorizontalEndpointEvent fpGap t) =
      (lemma77CanonicalFirstPassageHorizontalPMF entry fpGap).toOuterMeasure
        (lemma77CanonicalHorizontalDeviationEvent fpGap t) := by
  change
    (lemma79CanonicalEndpointFreshPMF J entry fpGap).toOuterMeasure
        ((fun atom :
            (ℕ × ℤ) × List TaoSection7RenewalPoint =>
              atom.1.1) ⁻¹'
          lemma77CanonicalHorizontalDeviationEvent fpGap t) = _
  rw [← PMF.toOuterMeasure_map_apply,
    lemma79CanonicalEndpointFreshPMF_map_horizontal_eq]

theorem lemma79CanonicalEprimeFreshHorizontalEvent_outerMeasure_eq
    {J p : ℕ} (hpJ : p ≤ J)
    (entry : TaoSection7RenewalPoint) (fpGap : ℕ) (t : ℝ) :
    (lemma79CanonicalEndpointFreshPMF J entry fpGap).toOuterMeasure
        (lemma79CanonicalEprimeFreshHorizontalEvent p t) =
      (taoSection7HoldListPMF p).toOuterMeasure
        (lemma79CanonicalFreshHorizontalTailEvent p t) := by
  change
    (lemma79CanonicalEndpointFreshPMF J entry fpGap).toOuterMeasure
        ((fun atom :
            (ℕ × ℤ) × List TaoSection7RenewalPoint =>
              atom.2.take p) ⁻¹'
          lemma79CanonicalFreshHorizontalTailEvent p t) = _
  rw [← PMF.toOuterMeasure_map_apply,
    lemma79CanonicalEndpointFreshPMF_map_fresh_take_eq_of_le
      (P := p) (J := J) hpJ entry fpGap]

theorem lemma79CanonicalEndpointFreshEprimeAt_outerMeasure_le_fourMarginals
    {J p fpGap X : ℕ}
    {entry : TaoSection7RenewalPoint}
    {old : TaoSection7Triangle}
    {horizontalCenter t : ℝ}
    (hpJ : p ≤ J)
    (hgap : old.cornerL - entry.l = (fpGap : ℤ))
    (hcenter :
      horizontalCenter = entry.toPoint.jReal + (fpGap : ℝ) / 4) :
    (lemma79CanonicalEndpointFreshPMF J entry fpGap).toOuterMeasure
        (lemma79CanonicalEndpointFreshEprimeAt
          entry old horizontalCenter (2 * (X : ℝ)) (2 * t) p) ≤
      (lemma77CanonicalFirstPassageEndpointPMF entry fpGap).toOuterMeasure
          (lemma77CanonicalVerticalOvershootTailEvent fpGap X) +
        ((taoSection7HoldListPMF p).toOuterMeasure
            (lemma79CanonicalFreshVerticalTailEvent entry p X) +
          ((lemma77CanonicalFirstPassageHorizontalPMF entry fpGap).toOuterMeasure
              (lemma77CanonicalHorizontalDeviationEvent fpGap t) +
            (taoSection7HoldListPMF p).toOuterMeasure
              (lemma79CanonicalFreshHorizontalTailEvent p t))) := by
  let mu := lemma79CanonicalEndpointFreshPMF J entry fpGap
  let Eprime :=
    lemma79CanonicalEndpointFreshEprimeAt
      entry old horizontalCenter (2 * (X : ℝ)) (2 * t) p
  let Vpre := lemma79CanonicalEprimeVerticalEndpointEvent fpGap X
  let Vfresh := lemma79CanonicalEprimeFreshVerticalEvent entry p X
  let Hpre := lemma79CanonicalEprimeHorizontalEndpointEvent fpGap t
  let Hfresh := lemma79CanonicalEprimeFreshHorizontalEvent p t
  have hcover :
      ∀ atom, mu atom ≠ 0 → atom ∈ Eprime →
        atom ∈ Vpre ∪ (Vfresh ∪ (Hpre ∪ Hfresh)) := by
    intro atom hne hmem
    exact
      lemma79CanonicalEndpointFreshEprimeAt_mem_fourTail_of_support
        hpJ hne hgap hcenter hmem
  calc
    mu.toOuterMeasure Eprime ≤
        mu.toOuterMeasure Vpre +
          mu.toOuterMeasure (Vfresh ∪ (Hpre ∪ Hfresh)) :=
      taoSection7PMFEventMass_le_add_of_support_cover mu hcover
    _ ≤ mu.toOuterMeasure Vpre +
        (mu.toOuterMeasure Vfresh +
          mu.toOuterMeasure (Hpre ∪ Hfresh)) :=
      by
        gcongr
        exact MeasureTheory.measure_union_le Vfresh (Hpre ∪ Hfresh)
    _ ≤ mu.toOuterMeasure Vpre +
        (mu.toOuterMeasure Vfresh +
          (mu.toOuterMeasure Hpre + mu.toOuterMeasure Hfresh)) :=
      by
        gcongr
        exact MeasureTheory.measure_union_le Hpre Hfresh
    _ =
      (lemma77CanonicalFirstPassageEndpointPMF entry fpGap).toOuterMeasure
          (lemma77CanonicalVerticalOvershootTailEvent fpGap X) +
        ((taoSection7HoldListPMF p).toOuterMeasure
            (lemma79CanonicalFreshVerticalTailEvent entry p X) +
          ((lemma77CanonicalFirstPassageHorizontalPMF entry fpGap).toOuterMeasure
              (lemma77CanonicalHorizontalDeviationEvent fpGap t) +
            (taoSection7HoldListPMF p).toOuterMeasure
              (lemma79CanonicalFreshHorizontalTailEvent p t))) := by
      rw [
        show mu.toOuterMeasure Vpre =
            (lemma77CanonicalFirstPassageEndpointPMF entry fpGap).toOuterMeasure
              (lemma77CanonicalVerticalOvershootTailEvent fpGap X) by
          simpa [mu, Vpre] using
            lemma79CanonicalEprimeVerticalEndpointEvent_outerMeasure_eq
              J entry fpGap X,
        show mu.toOuterMeasure Vfresh =
            (taoSection7HoldListPMF p).toOuterMeasure
              (lemma79CanonicalFreshVerticalTailEvent entry p X) by
          simpa [mu, Vfresh] using
            lemma79CanonicalEprimeFreshVerticalEvent_outerMeasure_eq
              hpJ entry fpGap X,
        show mu.toOuterMeasure Hpre =
            (lemma77CanonicalFirstPassageHorizontalPMF entry fpGap).toOuterMeasure
              (lemma77CanonicalHorizontalDeviationEvent fpGap t) by
          simpa [mu, Hpre] using
            lemma79CanonicalEprimeHorizontalEndpointEvent_outerMeasure_eq
              J entry fpGap t,
        show mu.toOuterMeasure Hfresh =
            (taoSection7HoldListPMF p).toOuterMeasure
              (lemma79CanonicalFreshHorizontalTailEvent p t) by
          simpa [mu, Hfresh] using
            lemma79CanonicalEprimeFreshHorizontalEvent_outerMeasure_eq
              hpJ entry fpGap t]

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QEndpointFreshOutsideEprimeSourceMargin
section
namespace Erdos1135

namespace Tao

noncomputable section

open Filter Topology

open TaoSection7Lemma710

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

theorem lemma79OutsideEprimeErrorMargin_of_split_absorption
    {Aweight p : ℕ} {S : ℝ}
    (hJ :
      2 * S ^ (3 / 5 : ℝ) ≤
        S * (Real.log 2 / Real.log 9 - (1 / 4 : ℝ)) / 2)
    (hL :
      (Real.log 2 / Real.log 9) *
          (2 * lemma79OutsideEprimeScale Aweight p) + 1 ≤
        S * (Real.log 2 / Real.log 9 - (1 / 4 : ℝ)) / 2) :
    2 * S ^ (3 / 5 : ℝ) +
        ((Real.log 2 / Real.log 9) *
          (2 * lemma79OutsideEprimeScale Aweight p) + 1) ≤
      S * (Real.log 2 / Real.log 9 - (1 / 4 : ℝ)) := by
  linarith

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QEndpointFreshOutsideEprimeBudget
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

open TaoSection7Lemma710

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

noncomputable def lemma79OutsideEprimeMassConstant
    (C32 c32 : ℝ) : ℝ :=
  896 * Real.exp (c32 ^ 2) * Real.exp ((c32 / 2) ^ 2) *
    ((300 * C32) *
      (lemma77HorizontalGaussianCountConstant ((c32 / 4) ^ 2) +
        lemma77HorizontalLinearCountConstant (c32 / 4)))

theorem lemma79OutsideEprimeMassConstant_nonneg
    {C32 c32 : ℝ} (hC32 : 0 ≤ C32) (hc32 : 0 < c32) :
    0 ≤ lemma79OutsideEprimeMassConstant C32 c32 := by
  have hGaussian :
      0 ≤ lemma77HorizontalGaussianCountConstant ((c32 / 4) ^ 2) :=
    lemma77HorizontalGaussianCountConstant_nonneg
      (sq_pos_of_pos (by positivity))
  have hLinear :
      0 ≤ lemma77HorizontalLinearCountConstant (c32 / 4) :=
    lemma77HorizontalLinearCountConstant_nonneg (by positivity)
  unfold lemma79OutsideEprimeMassConstant
  positivity

theorem lemma79PMFEvent_outerMeasure_le_smallBranch
    {Ω : Type*} (mu : PMF Ω) (Event : Set Ω)
    {sMin X : ℝ}
    (hsMin : 1 ≤ sMin)
    (hsmall : sMin < 30 * X) :
    mu.toOuterMeasure Event ≤
      ENNReal.ofReal (30 * X / sMin) := by
  have hsMin_pos : 0 < sMin :=
    lt_of_lt_of_le (by norm_num) hsMin
  have hratio : (1 : ℝ) ≤ 30 * X / sMin :=
    (one_le_div hsMin_pos).2 hsmall.le
  calc
    mu.toOuterMeasure Event ≤ mu.toOuterMeasure Set.univ :=
      mu.toOuterMeasure.mono (Set.subset_univ Event)
    _ = 1 :=
      (mu.toOuterMeasure_apply_eq_one_iff Set.univ).2
        (Set.subset_univ _)
    _ ≤ ENNReal.ofReal (30 * X / sMin) :=
      ENNReal.one_le_ofReal.2 hratio

theorem lemma79OutsideEprimeExplicitRHS_le_scale
    {C32 c32 sMin X : ℝ} {R : ℕ}
    (hC32 : 0 ≤ C32) (hc32 : 0 < c32)
    (hsMin : 0 < sMin)
    (hwindow : (((2 * R + 1 : ℕ) : ℝ)) ≤ 7 * X)
    (hfloor :
      sMin / 32 <
        (Nat.floor (sigmaSeparationScale sMin) : ℝ)) :
    ((2 * R + 1 : ℕ) : ENNReal) *
        ENNReal.ofReal
          (lemma79NearSigmaHorizontalCenterMassBound C32 c32 sMin) ≤
      ENNReal.ofReal
        (lemma79OutsideEprimeMassConstant C32 c32 * X / sMin) := by
  let d : ℝ :=
    Nat.floor (sigmaSeparationScale sMin)
  let K : ℝ :=
    (300 * C32) *
      (lemma77HorizontalGaussianCountConstant ((c32 / 4) ^ 2) +
        lemma77HorizontalLinearCountConstant (c32 / 4))
  have hGaussian :
      0 ≤ lemma77HorizontalGaussianCountConstant ((c32 / 4) ^ 2) :=
    lemma77HorizontalGaussianCountConstant_nonneg
      (sq_pos_of_pos (by positivity))
  have hLinear :
      0 ≤ lemma77HorizontalLinearCountConstant (c32 / 4) :=
    lemma77HorizontalLinearCountConstant_nonneg (by positivity)
  have hK : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (mul_nonneg (by norm_num) hC32)
      (add_nonneg hGaussian hLinear)
  have hd : 0 < d :=
    lt_trans (by positivity : 0 < sMin / 32)
      (by simpa [d] using hfloor)
  have hrecip : 1 / d ≤ 32 / sMin := by
    calc
      1 / d ≤ 1 / (sMin / 32) :=
        one_div_le_one_div_of_le (by positivity)
          (by simpa [d] using hfloor.le)
      _ = 32 / sMin := by field_simp [hsMin.ne']
  have hfrac :
      2 * Real.exp ((c32 / 2) ^ 2) / d ≤
        (2 * Real.exp ((c32 / 2) ^ 2)) * (32 / sMin) := by
    calc
      2 * Real.exp ((c32 / 2) ^ 2) / d =
          (2 * Real.exp ((c32 / 2) ^ 2)) * (1 / d) := by ring
      _ ≤ (2 * Real.exp ((c32 / 2) ^ 2)) * (32 / sMin) :=
        mul_le_mul_of_nonneg_left hrecip (by positivity)
  have hcenter :
      (2 * Real.exp (c32 ^ 2)) *
          ((2 * Real.exp ((c32 / 2) ^ 2) / d) * K) ≤
        (2 * Real.exp (c32 ^ 2)) *
          (((2 * Real.exp ((c32 / 2) ^ 2)) * (32 / sMin)) * K) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hfrac hK) (by positivity)
  have hcenter0 :
      0 ≤ (2 * Real.exp (c32 ^ 2)) *
        ((2 * Real.exp ((c32 / 2) ^ 2) / d) * K) := by
    positivity
  have h7X0 : 0 ≤ 7 * X :=
    (show (0 : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) by positivity).trans
      hwindow
  have hreal :
      (((2 * R + 1 : ℕ) : ℝ)) *
          lemma79NearSigmaHorizontalCenterMassBound C32 c32 sMin ≤
        lemma79OutsideEprimeMassConstant C32 c32 * X / sMin := by
    change
      (((2 * R + 1 : ℕ) : ℝ)) *
          ((2 * Real.exp (c32 ^ 2)) *
            ((2 * Real.exp ((c32 / 2) ^ 2) / d) * K)) ≤ _
    calc
      _ ≤ (7 * X) *
          ((2 * Real.exp (c32 ^ 2)) *
            ((2 * Real.exp ((c32 / 2) ^ 2) / d) * K)) :=
        mul_le_mul_of_nonneg_right hwindow hcenter0
      _ ≤ (7 * X) *
          ((2 * Real.exp (c32 ^ 2)) *
            (((2 * Real.exp ((c32 / 2) ^ 2)) * (32 / sMin)) * K)) :=
        mul_le_mul_of_nonneg_left hcenter h7X0
      _ = lemma79OutsideEprimeMassConstant C32 c32 * X / sMin := by
        dsimp [lemma79OutsideEprimeMassConstant, K]
        field_simp [hsMin.ne']
        ring
  rw [← ENNReal.ofReal_natCast]
  rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hreal

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QEndpointFreshOutsideEprimeNative
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma710

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

noncomputable def lemma79OutsideEprimeNativeConstant
    (C32 c32 : ℝ) : ℝ :=
  30 + lemma79OutsideEprimeMassConstant C32 c32

theorem lemma79OutsideEprimeNativeConstant_nonneg
    {C32 c32 : ℝ} (hC32 : 0 ≤ C32) (hc32 : 0 < c32) :
    0 ≤ lemma79OutsideEprimeNativeConstant C32 c32 := by
  unfold lemma79OutsideEprimeNativeConstant
  exact add_nonneg (by norm_num)
    (lemma79OutsideEprimeMassConstant_nonneg hC32 hc32)

theorem lemma79OutsideEprimeCoefficient_le_native
    {C32 c32 coefficient X sMin : ℝ}
    (hcoefficient :
      coefficient ≤ lemma79OutsideEprimeNativeConstant C32 c32)
    (hX : 0 ≤ X) (hsMin : 0 ≤ sMin) :
    ENNReal.ofReal (coefficient * X / sMin) ≤
      ENNReal.ofReal
        (lemma79OutsideEprimeNativeConstant C32 c32 * X / sMin) := by
  apply ENNReal.ofReal_le_ofReal
  calc
    coefficient * X / sMin = coefficient * (X / sMin) := by ring
    _ ≤ lemma79OutsideEprimeNativeConstant C32 c32 * (X / sMin) :=
      mul_le_mul_of_nonneg_right hcoefficient (div_nonneg hX hsMin)
    _ = lemma79OutsideEprimeNativeConstant C32 c32 * X / sMin := by
      ring

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QEndpointFreshEStarCountable
section
namespace Erdos1135

namespace Tao

open scoped BigOperators

noncomputable section

theorem TaoSection7Case3BaseKcutFiniteSumAbsorptionInputs.sum_canonicalTerms_le
    {allowed : Finset ℕ}
    {Aweight base Kcut : ℕ}
    {constants : TaoSection7Lemma710Constants}
    (h :
      TaoSection7Case3BaseKcutFiniteSumAbsorptionInputs
        allowed Aweight base Kcut constants) :
    allowed.sum
        (fun p =>
          taoSection7Case3BaseKcutPolynomialBudgetTerm
              constants Aweight base Kcut p +
            taoSection7Case3BaseKcutExponentialBudgetTerm
              constants Aweight p) ≤
      (Aweight : ℝ) ^ 2 / ((4 : ℝ) ^ Kcut) := by
  rw [Finset.sum_add_distrib]
  exact
    (add_le_add h.polynomial_sum_le h.exponential_sum_le).trans
      h.scalar_tail_budget

open TaoSection7Lemma77

open TaoSection7Lemma710

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

theorem lemma79FixedOffsetBudget_eq_baseKcutTerms
    (constants : TaoSection7Lemma710Constants)
    (Aweight base Kcut p : ℕ) :
    constants.C710 * lemma79OutsideEprimeScale Aweight p /
          taoSection7Case3LargeTriangleBoundWithBase
            (base : ℝ) Kcut p +
        constants.C710 * Real.exp
          (-(constants.c710 * lemma79OutsideEprimeScale Aweight p)) =
      taoSection7Case3BaseKcutPolynomialBudgetTerm
          constants Aweight base Kcut p +
        taoSection7Case3BaseKcutExponentialBudgetTerm
          constants Aweight p := by
  simp only [lemma79OutsideEprimeScale,
    lemma79OutsideEprimeScaleNat,
    taoSection7Case3BaseKcutPolynomialBudgetTerm,
    taoSection7Case3BaseKcutExponentialBudgetTerm]
  push_cast
  ring_nf

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QEndpointFreshEStarUniform
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Case3SourceStoppingRun.Lemma79TailExpectation

structure TaoSection7Case3CanonicalEStarData
    {constants : TaoSection7Lemma710Constants}
    {A : ℕ} {epsilon : ℝ}
    (fixed : TaoSection7Case3FixedParameters constants A epsilon)
    (S0 : ℕ) : Prop where
  event_toReal_le :
    ∀ (n m J fpGap : ℕ)
      (entry : TaoSection7RenewalPoint)
      (family : Set TaoSection7Triangle)
      (old : TaoSection7Triangle) (M : ℝ),
      S0 ≤ fpGap →
      fixed.Pmax ≤ J →
      old.cornerL - entry.l = (fpGap : ℤ) →
      old.Mem entry.toPoint →
      TaoSection7TriangleFamilyPairwiseDisjoint family →
      old ∈ family →
      TaoSection7Lemma710CurrentScaleControls
        n old entry.toPoint M (fpGap : ℝ) →
      2 ≤ m →
      M = (m : ℝ) →
      TaoSection7Case3BaseKcutAllowedCapAdmissibility
        (Finset.range (fixed.Pmax + 1))
        8 m (4 * fixed.Aweight) fixed.Pmax →
      ((lemma79CanonicalEndpointFreshPMF J entry fpGap).toOuterMeasure
          (lemma79CanonicalEndpointFreshEStarEvent
            entry family 8 (4 * fixed.Aweight) fixed.T fixed.R)).toReal ≤
        (fixed.Aweight : ℝ) ^ 2 /
          ((4 : ℝ) ^ (4 * fixed.Aweight))

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QEndpointFreshPairFSlack
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

noncomputable def lemma79CanonicalEndpointFreshFSlackEvent
    (entry : TaoSection7RenewalPoint)
    (family : Set TaoSection7Triangle)
    (n : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ)
    (R Amarkov : ℕ) :
    Set ((ℕ × ℤ) × List TaoSection7RenewalPoint) :=
  {atom |
    atom.2 ∈ lemma79CanonicalFSlackEvent
      (lemma79EndpointFreshOrigin entry atom)
      family n xi epsilon (n / 2) R Amarkov}

theorem lemma79CanonicalEndpointFreshFSlackEvent_eq_native
    (entry : TaoSection7RenewalPoint)
    (family : Set TaoSection7Triangle)
    (n : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ)
    (R Amarkov : ℕ) :
    lemma79CanonicalEndpointFreshFSlackEvent
        entry family n xi epsilon R Amarkov =
      {atom |
        (10 : ENNReal) ^ (Amarkov + 2) *
              ENNReal.ofReal (Real.exp epsilon) <
          lemma79HoldPathCutoffTailMomentENN
            (lemma79EndpointFreshOrigin entry atom)
            family n xi epsilon (n / 2) R atom.2} := by
  ext atom
  change
    atom.2 ∈ lemma79CanonicalFSlackEvent
        (lemma79EndpointFreshOrigin entry atom)
        family n xi epsilon (n / 2) R Amarkov ↔ _
  rw [lemma79CanonicalFSlackEvent_eq_native]
  rfl

theorem lemma79CanonicalEndpointFreshPMF_fSlackEvent_outerMeasure_le
    (L : ℕ)
    (hlocalizedMass : ∀ start s,
      (1 / 2 : ℝ) ≤
        ((lemma77CanonicalFirstPassageEndpointPMF start s).toOuterMeasure
          (lemma77CanonicalLocalizedEndpointEvent s L)).toReal)
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (hcollar :
      taoSection7Case2HorizontalCollar L ^ 2 + (L : ℝ) ^ 2 ≤
        taoSection7TriangleSeparation epsilon ^ 2)
    (entry : TaoSection7RenewalPoint) (gap R Amarkov Aweight : ℕ)
    (hAmarkov : Amarkov = Aweight + 1) :
    (lemma79CanonicalEndpointFreshPMF (n / 2) entry gap).toOuterMeasure
        (lemma79CanonicalEndpointFreshFSlackEvent entry
          (taoSection7CanonicalTriangleFamily hxi hscalar)
          n xi epsilon R Amarkov) ≤
      ENNReal.ofReal (1 / ((10 : ℝ) ^ (Aweight + 3))) := by
  subst Amarkov
  let μ := lemma79CanonicalEndpointFreshPMF (n / 2) entry gap
  let family := taoSection7CanonicalTriangleFamily hxi hscalar
  let moment :
      ((ℕ × ℤ) × List TaoSection7RenewalPoint) → ENNReal :=
    fun atom =>
      lemma79HoldPathCutoffTailMomentENN
        (lemma79EndpointFreshOrigin entry atom)
        family n xi epsilon (n / 2) R atom.2
  let base := ENNReal.ofReal (Real.exp epsilon)
  let scale := (10 : ENNReal) ^ (Aweight + 1 + 2)
  have hbase0 : base ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos epsilon)).ne'
  have hbaseTop : base ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmean : lemma79PMFENNExpectation μ moment ≤ base := by
    simpa [μ, moment, base, family, lemma79EndpointFreshOrigin] using
      (lemma79CanonicalEndpointFreshPMF_all_R
        L hlocalizedMass hxi hscalar hcollar entry gap R)
  rw [lemma79CanonicalEndpointFreshFSlackEvent_eq_native]
  calc
    μ.toOuterMeasure {atom | scale * base < moment atom} ≤ scale⁻¹ := by
      simpa [mul_comm] using
        (lemma79_pmfToOuterMeasure_base_mul_scale_gt_le_inv
          μ moment base scale hbase0 hbaseTop hmean)
    _ = ENNReal.ofReal (1 / ((10 : ℝ) ^ (Aweight + 3))) := by
      dsimp [scale]
      rw [show Aweight + 1 + 2 = Aweight + 3 by omega]
      rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
      rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 10)]
      norm_num

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QEndpointFreshMiddleMass
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

noncomputable def lemma79CanonicalEndpointFreshSurviveWithinPEvent
    (entry : TaoSection7RenewalPoint)
    (family : Set TaoSection7Triangle)
    (n R P : ℕ) :
    Set ((ℕ × ℤ) × List TaoSection7RenewalPoint) :=
  {atom |
    atom.2 ∈ lemma79CanonicalSurviveWithinPEvent
      (lemma79EndpointFreshOrigin entry atom)
      family (n / 2) R P}

theorem
    lemma79CanonicalEndpointFreshLowWhite_inter_surviveWithinP_subset_fSlack
    (entry : TaoSection7RenewalPoint)
    (family : Set TaoSection7Triangle)
    (n : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ)
    (R P T Amarkov : ℕ)
    (hroom :
      (T : ℝ) + ((Amarkov + 2 : ℕ) : ℝ) * Real.log 10 +
          epsilon <
        epsilon * (R : ℝ)) :
    lemma79CanonicalEndpointFreshLowWhiteEvent
          n P T xi epsilon entry ∩
        lemma79CanonicalEndpointFreshSurviveWithinPEvent
          entry family n R P ⊆
      lemma79CanonicalEndpointFreshFSlackEvent
        entry family n xi epsilon R Amarkov := by
  intro atom hatom
  have hfixed :=
    lemma79CanonicalLowWhite_inter_surviveWithinP_subset_fSlack
      (lemma79EndpointFreshOrigin entry atom)
      family n xi epsilon (n / 2) R P T Amarkov hroom
  apply hfixed
  constructor
  · simpa [lemma79CanonicalEndpointFreshLowWhiteEvent,
      lemma79CanonicalEndpointFreshCutoffW,
      lemma79EndpointFreshPointAt, lemma79EndpointFreshOrigin,
      lemma79HoldPathPointAt] using! hatom.1
  · simpa [lemma79CanonicalEndpointFreshSurviveWithinPEvent] using hatom.2

theorem
    lemma79CanonicalEndpointFreshPMF_middle_outerMeasure_le_eStar_add_fSlack
    (L : ℕ)
    (hlocalizedMass : ∀ start s,
      (1 / 2 : ℝ) ≤
        ((lemma77CanonicalFirstPassageEndpointPMF start s).toOuterMeasure
          (lemma77CanonicalLocalizedEndpointEvent s L)).toReal)
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (hcollar :
      taoSection7Case2HorizontalCollar L ^ 2 + (L : ℝ) ^ 2 ≤
        taoSection7TriangleSeparation epsilon ^ 2)
    (entry : TaoSection7RenewalPoint) (gap P m T R Amarkov Aweight : ℕ)
    (hAmarkov : Amarkov = Aweight + 1)
    (hroom :
      (T : ℝ) + ((Amarkov + 2 : ℕ) : ℝ) * Real.log 10 +
          epsilon <
        epsilon * (R : ℝ))
    (PairEStar : Set ((ℕ × ℤ) × List TaoSection7RenewalPoint))
    (hsurvive :
      ∀ atom,
        lemma79CanonicalEndpointFreshPMF (n / 2) entry gap atom ≠ 0 →
        atom ∈
          (lemma79CanonicalEndpointFreshOuterBadJEvent P m)ᶜ ∩
            lemma79CanonicalEndpointFreshLowWhiteEvent
              n P T xi epsilon entry →
        atom ∉ PairEStar →
        atom ∈ lemma79CanonicalEndpointFreshSurviveWithinPEvent
          entry (taoSection7CanonicalTriangleFamily hxi hscalar)
          n R P) :
    (lemma79CanonicalEndpointFreshPMF (n / 2) entry gap).toOuterMeasure
        ((lemma79CanonicalEndpointFreshOuterBadJEvent P m)ᶜ ∩
          lemma79CanonicalEndpointFreshLowWhiteEvent
            n P T xi epsilon entry) ≤
      (lemma79CanonicalEndpointFreshPMF
          (n / 2) entry gap).toOuterMeasure PairEStar +
        ENNReal.ofReal (1 / ((10 : ℝ) ^ (Aweight + 3))) := by
  let μ := lemma79CanonicalEndpointFreshPMF (n / 2) entry gap
  let Middle :=
    (lemma79CanonicalEndpointFreshOuterBadJEvent P m)ᶜ ∩
      lemma79CanonicalEndpointFreshLowWhiteEvent
        n P T xi epsilon entry
  let PairSurvive :=
    lemma79CanonicalEndpointFreshSurviveWithinPEvent
      entry (taoSection7CanonicalTriangleFamily hxi hscalar) n R P
  let PairFSlack :=
    lemma79CanonicalEndpointFreshFSlackEvent entry
      (taoSection7CanonicalTriangleFamily hxi hscalar)
      n xi epsilon R Amarkov
  have hsurviveFSlack :
      lemma79CanonicalEndpointFreshLowWhiteEvent
            n P T xi epsilon entry ∩ PairSurvive ⊆ PairFSlack := by
    simpa [PairSurvive, PairFSlack] using
      (lemma79CanonicalEndpointFreshLowWhite_inter_surviveWithinP_subset_fSlack
        entry (taoSection7CanonicalTriangleFamily hxi hscalar)
        n xi epsilon R P T Amarkov hroom)
  have hcover :
      ∀ atom, μ atom ≠ 0 → atom ∈ Middle →
        atom ∈ PairEStar ∪ PairFSlack := by
    intro atom hne hmiddle
    by_cases hEStar : atom ∈ PairEStar
    · exact Or.inl hEStar
    · right
      exact hsurviveFSlack
        ⟨hmiddle.2, hsurvive atom hne hmiddle hEStar⟩
  calc
    μ.toOuterMeasure Middle ≤
        μ.toOuterMeasure PairEStar + μ.toOuterMeasure PairFSlack :=
      taoSection7PMFEventMass_le_add_of_support_cover μ hcover
    _ ≤ μ.toOuterMeasure PairEStar +
        ENNReal.ofReal (1 / ((10 : ℝ) ^ (Aweight + 3))) := add_le_add_right
        (lemma79CanonicalEndpointFreshPMF_fSlackEvent_outerMeasure_le
          L hlocalizedMass hxi hscalar hcollar
          entry gap R Amarkov Aweight hAmarkov) _

theorem
    lemma79CanonicalEndpointFreshPMF_middle_toReal_le_eStar_add_fSlack
    (L : ℕ)
    (hlocalizedMass : ∀ start s,
      (1 / 2 : ℝ) ≤
        ((lemma77CanonicalFirstPassageEndpointPMF start s).toOuterMeasure
          (lemma77CanonicalLocalizedEndpointEvent s L)).toReal)
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (hcollar :
      taoSection7Case2HorizontalCollar L ^ 2 + (L : ℝ) ^ 2 ≤
        taoSection7TriangleSeparation epsilon ^ 2)
    (entry : TaoSection7RenewalPoint) (gap P m T R Amarkov Aweight : ℕ)
    (hAmarkov : Amarkov = Aweight + 1)
    (hroom :
      (T : ℝ) + ((Amarkov + 2 : ℕ) : ℝ) * Real.log 10 +
          epsilon <
        epsilon * (R : ℝ))
    (PairEStar : Set ((ℕ × ℤ) × List TaoSection7RenewalPoint))
    (hsurvive :
      ∀ atom,
        lemma79CanonicalEndpointFreshPMF (n / 2) entry gap atom ≠ 0 →
        atom ∈
          (lemma79CanonicalEndpointFreshOuterBadJEvent P m)ᶜ ∩
            lemma79CanonicalEndpointFreshLowWhiteEvent
              n P T xi epsilon entry →
        atom ∉ PairEStar →
        atom ∈ lemma79CanonicalEndpointFreshSurviveWithinPEvent
          entry (taoSection7CanonicalTriangleFamily hxi hscalar)
          n R P) :
    ((lemma79CanonicalEndpointFreshPMF (n / 2) entry gap).toOuterMeasure
        ((lemma79CanonicalEndpointFreshOuterBadJEvent P m)ᶜ ∩
          lemma79CanonicalEndpointFreshLowWhiteEvent
            n P T xi epsilon entry)).toReal ≤
      ((lemma79CanonicalEndpointFreshPMF
          (n / 2) entry gap).toOuterMeasure PairEStar).toReal +
        1 / ((10 : ℝ) ^ (Aweight + 3)) := by
  have hnative :=
    lemma79CanonicalEndpointFreshPMF_middle_outerMeasure_le_eStar_add_fSlack
      L hlocalizedMass hxi hscalar hcollar
      entry gap P m T R Amarkov Aweight hAmarkov hroom PairEStar hsurvive
  have hEStarTop :=
    taoSection7PMFEventMass_ne_top
      (lemma79CanonicalEndpointFreshPMF (n / 2) entry gap) PairEStar
  have hrightTop : ENNReal.ofReal
      (1 / ((10 : ℝ) ^ (Aweight + 3))) ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  calc
    ((lemma79CanonicalEndpointFreshPMF (n / 2) entry gap).toOuterMeasure
        ((lemma79CanonicalEndpointFreshOuterBadJEvent P m)ᶜ ∩
          lemma79CanonicalEndpointFreshLowWhiteEvent
            n P T xi epsilon entry)).toReal ≤
      ((lemma79CanonicalEndpointFreshPMF
          (n / 2) entry gap).toOuterMeasure PairEStar +
        ENNReal.ofReal (1 / ((10 : ℝ) ^ (Aweight + 3)))).toReal :=
      ENNReal.toReal_mono
        (ENNReal.add_ne_top.2 ⟨hEStarTop, hrightTop⟩) hnative
    _ = ((lemma79CanonicalEndpointFreshPMF
          (n / 2) entry gap).toOuterMeasure PairEStar).toReal +
        1 / ((10 : ℝ) ^ (Aweight + 3)) := by
      rw [ENNReal.toReal_add hEStarTop hrightTop]
      rw [ENNReal.toReal_ofReal (by positivity)]

theorem
    lemma79CanonicalEndpointFreshPMF_middle_toReal_le_canonicalEStar_add_fSlack
    (L : ℕ)
    (hlocalizedMass : ∀ start s,
      (1 / 2 : ℝ) ≤
        ((lemma77CanonicalFirstPassageEndpointPMF start s).toOuterMeasure
          (lemma77CanonicalLocalizedEndpointEvent s L)).toReal)
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (hcollar :
      taoSection7Case2HorizontalCollar L ^ 2 + (L : ℝ) ^ 2 ≤
        taoSection7TriangleSeparation epsilon ^ 2)
    (entry : TaoSection7RenewalPoint)
    (gap P m T R Amarkov Aweight base Kcut : ℕ)
    (hboundary : taoSection7QmBoundary (n / 2) m entry)
    (hP : P ≤ n / 2)
    (hR : 0 < R)
    (hiterateRoom : taoSection7Case3BaseKcutNextBoundIterateRoom
      base Kcut T (R - 1) T P)
    (hAmarkov : Amarkov = Aweight + 1)
    (hwhiteRoom :
      (T : ℝ) + ((Amarkov + 2 : ℕ) : ℝ) * Real.log 10 +
          epsilon <
        epsilon * (R : ℝ)) :
    ((lemma79CanonicalEndpointFreshPMF (n / 2) entry gap).toOuterMeasure
        ((lemma79CanonicalEndpointFreshOuterBadJEvent P m)ᶜ ∩
          lemma79CanonicalEndpointFreshLowWhiteEvent
            n P T xi epsilon entry)).toReal ≤
      ((lemma79CanonicalEndpointFreshPMF
          (n / 2) entry gap).toOuterMeasure
        (lemma79CanonicalEndpointFreshEStarEvent entry
          (taoSection7CanonicalTriangleFamily hxi hscalar)
          base Kcut T R)).toReal +
        1 / ((10 : ℝ) ^ (Aweight + 3)) := by
  apply lemma79CanonicalEndpointFreshPMF_middle_toReal_le_eStar_add_fSlack
    L hlocalizedMass hxi hscalar hcollar entry gap P m T R
      Amarkov Aweight hAmarkov hwhiteRoom
  intro atom hne hmiddle hnotEStar
  have hsurvive :=
    lemma79CanonicalEndpointFreshPMF_surviveWithinP_of_middle_not_eStar
      (taoSection7CanonicalTriangleFamily hxi hscalar)
      (taoSection7CanonicalTriangleFamily_cover hxi hscalar)
      entry gap P m T R base Kcut hboundary hP hR hiterateRoom
      hne hmiddle.1 hmiddle.2 hnotEStar
  simpa [lemma79CanonicalEndpointFreshSurviveWithinPEvent] using hsurvive

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QEndpointFreshOuterBadJ
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

theorem lemma79CanonicalPreHorizontalEvent_subset_deviation
    {gap m : ℕ}
    (hgap :
      (gap : ℝ) ≤ (Real.log 9 / Real.log 2) * (m : ℝ)) :
    {r : ℕ | 4 * m ≤ 5 * r} ⊆
      lemma77CanonicalHorizontalDeviationEvent gap
        (((4 / 5 : ℝ) - (Real.log 9 / Real.log 2) / 4) * (m : ℝ)) := by
  intro r hr
  have hrReal : (4 : ℝ) * (m : ℝ) ≤ 5 * (r : ℝ) := by
    exact_mod_cast hr
  have hcenter :
      ((4 / 5 : ℝ) - (Real.log 9 / Real.log 2) / 4) * (m : ℝ) ≤
        (r : ℝ) - (gap : ℝ) / 4 := by
    nlinarith
  change
    ((4 / 5 : ℝ) - (Real.log 9 / Real.log 2) / 4) * (m : ℝ) ≤
      |(r : ℝ) - (gap : ℝ) / 4|
  exact hcenter.trans (le_abs_self _)

theorem lemma79CanonicalEndpointFreshPMF_suffixHorizontalTail_outerMeasure_le
    {P J : ℕ} (hPJ : P ≤ J)
    (entry : TaoSection7RenewalPoint) (gap m : ℕ) :
    (lemma79CanonicalEndpointFreshPMF J entry gap).toOuterMeasure
        {atom |
          m ≤ 10 * lemma77HoldPrefixHorizontalDelta P atom.2} ≤
      ENNReal.ofReal
        (Real.exp (((P : ℝ) / 2) - ((m : ℝ) / 160))) := by
  let project : ((ℕ × ℤ) × List TaoSection7RenewalPoint) →
      List TaoSection7RenewalPoint := fun atom => atom.2.take P
  let Event : Set (List TaoSection7RenewalPoint) :=
    {fresh | m ≤ 10 * lemma77HoldPrefixHorizontalDelta P fresh}
  have hset :
      {atom : (ℕ × ℤ) × List TaoSection7RenewalPoint |
          m ≤ 10 * lemma77HoldPrefixHorizontalDelta P atom.2} =
        project ⁻¹' Event := by
    ext atom
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact iff_of_eq (congrArg (fun q => m ≤ 10 * q)
      (lemma79HoldPrefixHorizontalDelta_take P atom.2).symm)
  rw [hset]
  rw [← PMF.toOuterMeasure_map_apply]
  rw [show (lemma79CanonicalEndpointFreshPMF J entry gap).map project =
      taoSection7HoldListPMF P by
    simpa [project] using
      (lemma79CanonicalEndpointFreshPMF_map_fresh_take_eq_of_le
        hPJ entry gap)]
  exact taoSection7HoldListPMF_horizontalTail_outerMeasure_le P m

theorem lemma79CanonicalPreHorizontalQuadraticRate_le
    {gap m : ℕ} (hm : 1 ≤ m)
    (hgap :
      (gap : ℝ) ≤ (Real.log 9 / Real.log 2) * (m : ℝ)) :
    (5 / 21 : ℝ) *
          ((4 / 5 : ℝ) - (Real.log 9 / Real.log 2) / 4) ^ 2 *
          (m : ℝ) ≤
      ((((4 / 5 : ℝ) - (Real.log 9 / Real.log 2) / 4) * (m : ℝ)) ^ 2 /
        (1 + (gap : ℝ))) := by
  let eta : ℝ := (4 / 5 : ℝ) - (Real.log 9 / Real.log 2) / 4
  have hmReal : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hratio :
      Real.log 9 / Real.log 2 ≤ (16 / 5 : ℝ) :=
    taoSection7_log9_div_log2_lt_sixteen_fifths.le
  have hgap' : (gap : ℝ) ≤ (16 / 5 : ℝ) * (m : ℝ) :=
    hgap.trans
      (mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg m))
  have hden :
      1 + (gap : ℝ) ≤ (21 / 5 : ℝ) * (m : ℝ) := by
    nlinarith
  have hgapDen : 0 < 1 + (gap : ℝ) := by positivity
  change (5 / 21 : ℝ) * eta ^ 2 * (m : ℝ) ≤
    (eta * (m : ℝ)) ^ 2 / (1 + (gap : ℝ))
  rw [show (5 / 21 : ℝ) * eta ^ 2 * (m : ℝ) =
      (eta ^ 2 * (m : ℝ)) / (21 / 5 : ℝ) by ring]
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 21 / 5) hgapDen]
  calc
    eta ^ 2 * (m : ℝ) * (1 + (gap : ℝ)) ≤
        eta ^ 2 * (m : ℝ) * ((21 / 5 : ℝ) * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hden
        (mul_nonneg (sq_nonneg eta) (Nat.cast_nonneg m))
    _ = (eta * (m : ℝ)) ^ 2 * (21 / 5 : ℝ) := by ring

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QEndpointFreshOuterBadJBoundary
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

theorem lemma79_exists_qmBoundaryFarBelow_entryTriangle_gap_bounds
    {n m : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hactive : TaoSection7Prop78ActiveCoverData n xi epsilon)
    {entry : TaoSection7RenewalPoint}
    (hboundary : taoSection7QmBoundary (n / 2) m entry)
    (hfar :
      TaoSection7QmBoundaryFarBelow
        (taoSection7Prop78BoundaryThreshold m)
        hactive.family entry) :
    ∃ Delta ∈ hactive.family,
      Delta.Mem entry.toPoint ∧
      taoSection7Prop78BoundaryThreshold m <
        (lemma79EntryVerticalGap Delta entry.toPoint : ℝ) ∧
      (lemma79EntryVerticalGap Delta entry.toPoint : ℝ) ≤
        (Real.log 9 / Real.log 2) * (m : ℝ) := by
  rcases hfar with ⟨Delta, hDelta, hmem, hfarDepth⟩
  have hdomain :=
    taoSection7QmBoundary_toPoint_sourceDomain hboundary
  have hright :
      TaoSection7TriangleRightEdgeInStrip ((n / 2 : ℕ) : ℝ) Delta :=
    hactive.rightEdge hDelta
  have hupper :=
    taoSection7Lemma710_verticalDepth_le_log9_div_log2_mul_currentM_of_domain
      hmem hdomain hright
  have hsub : n / 2 - (entry.j : ℕ) = m := by
    unfold taoSection7QmBoundary at hboundary
    omega
  have hcurrent :
      taoSection7Lemma710CurrentM n entry.toPoint = (m : ℝ) := by
    unfold taoSection7Lemma710CurrentM
    simpa [TaoSection7RenewalPoint.toPoint] using
      congrArg (fun k : ℕ => (k : ℝ)) hsub
  have hgap :
      Delta.verticalDepth entry.toPoint =
        (lemma79EntryVerticalGap Delta entry.toPoint : ℤ) := by
    simpa [TaoSection7Triangle.verticalDepth] using
      lemma79EntryVerticalGap_coe_of_mem hmem
  refine ⟨Delta, hDelta, hmem, ?_, ?_⟩
  · simpa [hgap] using hfarDepth
  · simpa [hgap, hcurrent] using hupper

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QEndpointFreshOutsideEprimeBoundary
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

theorem
    lemma79_exists_qmBoundaryFarBelow_entryTriangle_currentScaleControls
    {n m : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hactive : TaoSection7Prop78ActiveCoverData n xi epsilon)
    {entry : TaoSection7RenewalPoint}
    (hboundary : taoSection7QmBoundary (n / 2) m entry)
    (hfar :
      TaoSection7QmBoundaryFarBelow
        (taoSection7Prop78BoundaryThreshold m)
        hactive.family entry)
    (hm : 2 ≤ m) :
    ∃ Delta ∈ hactive.family,
      Delta.Mem entry.toPoint ∧
      taoSection7Prop78BoundaryThreshold m <
        (lemma79EntryVerticalGap Delta entry.toPoint : ℝ) ∧
      Delta.cornerL - entry.l =
        (lemma79EntryVerticalGap Delta entry.toPoint : ℤ) ∧
      TaoSection7Lemma710CurrentScaleControls
        n Delta entry.toPoint (m : ℝ)
          (lemma79EntryVerticalGap Delta entry.toPoint : ℝ) := by
  rcases
      lemma79_exists_qmBoundaryFarBelow_entryTriangle_gap_bounds
        hactive hboundary hfar with
    ⟨Delta, hDelta, hmem, hfarGap, hgapUpper⟩
  have hdomain :=
    taoSection7QmBoundary_toPoint_sourceDomain hboundary
  have hsub : n / 2 - (entry.j : ℕ) = m := by
    unfold taoSection7QmBoundary at hboundary
    omega
  have hcurrent :
      taoSection7Lemma710CurrentM n entry.toPoint = (m : ℝ) := by
    unfold taoSection7Lemma710CurrentM
    simpa [TaoSection7RenewalPoint.toPoint] using
      congrArg (fun k : ℕ => (k : ℝ)) hsub
  have hgap :
      Delta.verticalDepth entry.toPoint =
        (lemma79EntryVerticalGap Delta entry.toPoint : ℤ) := by
    simpa [TaoSection7Triangle.verticalDepth] using
      lemma79EntryVerticalGap_coe_of_mem hmem
  have hgapAlign :
      Delta.cornerL - entry.l =
        (lemma79EntryVerticalGap Delta entry.toPoint : ℤ) := by
    simpa [TaoSection7RenewalPoint.toPoint] using
      lemma79EntryVerticalGap_coe_of_mem hmem
  have hSdef :
      (lemma79EntryVerticalGap Delta entry.toPoint : ℝ) =
        ((Delta.verticalDepth entry.toPoint : ℤ) : ℝ) := by
    rw [hgap]
    norm_num
  have hm_gt_one : 1 < m := by omega
  have hm_gt_one_real : (1 : ℝ) < (m : ℝ) := by
    exact_mod_cast hm_gt_one
  have hMlower :
      (m : ℝ) / (Real.log (m : ℝ)) ^ 2 ≤
        (lemma79EntryVerticalGap Delta entry.toPoint : ℝ) := by
    unfold taoSection7Prop78BoundaryThreshold at hfarGap
    exact hfarGap.le
  refine ⟨Delta, hDelta, hmem, hfarGap, hgapAlign, ?_⟩
  exact
    { M_def := hcurrent.symm
      S_def := hSdef
      domain := hdomain
      M_large := hm_gt_one_real
      logM_pos := Real.log_pos hm_gt_one_real
      S_nonneg := Nat.cast_nonneg _
      hMlower := hMlower
      upper_752 := hgapUpper }

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Prop78Pointwise737
section
namespace Erdos1135

namespace Tao

noncomputable section

theorem taoSection7SourceQm_le_max_pow_of_bounded01
    {J A m : ℕ} {Q : TaoSection7Q}
    (hQ : TaoSection7QBounded01 Q) :
    taoSection7SourceQm J A Q m ≤
      ((max m 1 : ℕ) : ℝ) ^ A := by
  unfold taoSection7SourceQm
  exact csSup_le
    (taoSection7QmValueSet_nonempty J A Q m)
    (by
      intro x hx
      rcases hx with ⟨p, hp, rfl⟩
      exact taoSection7QmWeightedValue_le_max_pow_of_bounded01
        (J := J) (A := A) (m := m) (Q := Q) hQ hp)

theorem taoSection7SourceActualQmAtCutoff_le_max_pow
    {n A m : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) :
    taoSection7SourceActualQmAtCutoff n A m xi epsilon ≤
      ((max m 1 : ℕ) : ℝ) ^ A := by
  unfold taoSection7SourceActualQmAtCutoff taoSection7SourceActualQm
  exact taoSection7SourceQm_le_max_pow_of_bounded01
    (J := n / 2) (A := A) (m := m)
    (Q := taoSection7SourceActualQ n xi epsilon)
    (taoSection7SourceActualQ_bounded01
      (n := n) (xi := xi) hepsilon)

theorem taoSection7SourceActualQ_weighted_le_QmAtCutoff
    {n A m : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon)
    {p : TaoSection7RenewalPoint}
    (hp : taoSection7QmTail (n / 2) m p) :
    (taoSection7QDistanceToCutoff (n / 2) p : ℝ) ^ A *
        taoSection7SourceActualQ n xi epsilon p ≤
      taoSection7SourceActualQmAtCutoff n A m xi epsilon := by
  have hbdd := taoSection7QmValueSet_bddAbove_of_bounded01
    (J := n / 2) (A := A) (m := m)
    (Q := taoSection7SourceActualQ n xi epsilon)
    (taoSection7SourceActualQ_bounded01
      (n := n) (xi := xi) hepsilon)
  have hweighted := taoSection7QmWeightedValue_le_sourceQm
    (J := n / 2) (A := A) (k := m)
    (Q := taoSection7SourceActualQ n xi epsilon) hbdd hp
  simpa [taoSection7QmWeightedValue,
    taoSection7SourceActualQmAtCutoff,
    taoSection7SourceActualQm] using hweighted

theorem
    taoSection7SourceActualQmAtCutoff_le_threshold_pow_of_monotonicity
    {n A C : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon)
    (hC : TaoSection7Prop78Threshold A epsilon C)
    (hmono : ∀ m : ℕ, C ≤ m → m ≤ n / 2 →
      taoSection7SourceActualQmAtCutoff n A m xi epsilon ≤
        taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon) :
    ∀ m : ℕ, m ≤ n / 2 →
      taoSection7SourceActualQmAtCutoff n A m xi epsilon ≤
        (C : ℝ) ^ A := by
  have honeC : 1 ≤ C := by
    simpa [taoSection7Prop78LowerThreshold] using hC.lowerThreshold_le
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro hm_hi
      by_cases hmC : m ≤ C
      · have hmaxC : max m 1 ≤ C := max_le hmC honeC
        calc
          taoSection7SourceActualQmAtCutoff n A m xi epsilon ≤
              ((max m 1 : ℕ) : ℝ) ^ A :=
            taoSection7SourceActualQmAtCutoff_le_max_pow hepsilon
          _ ≤ (C : ℝ) ^ A :=
            pow_le_pow_left₀ (Nat.cast_nonneg _)
              (Nat.cast_le.mpr hmaxC) A
      · have hCm : C ≤ m := by omega
        exact
          (hmono m hCm hm_hi).trans
            (ih (m - 1) (by omega) (by omega))

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section5.FiveStepCompression
section
namespace Erdos1135

namespace Tao

theorem three_pow_five_mul_add_le_two_pow_eight_mul_add (q r : ℕ) :
    3 ^ (5 * q + r) ≤ 2 ^ (8 * q + 2 * r) := by
  have hbase : (3 : ℕ) ^ 5 < 2 ^ 8 := by norm_num
  have hblocks : 3 ^ (5 * q) ≤ 2 ^ (8 * q) := by
    have h := Nat.pow_le_pow_left hbase.le q
    simpa only [← Nat.pow_mul] using h
  have hrem : 3 ^ r ≤ 2 ^ (2 * r) := by
    have h := Nat.pow_le_pow_left (by norm_num : (3 : ℕ) ≤ 2 ^ 2) r
    simpa only [← Nat.pow_mul] using h
  calc
    3 ^ (5 * q + r) = 3 ^ (5 * q) * 3 ^ r := by rw [Nat.pow_add]
    _ ≤ 2 ^ (8 * q) * 2 ^ (2 * r) := Nat.mul_le_mul hblocks hrem
    _ = 2 ^ (8 * q + 2 * r) := by rw [Nat.pow_add]

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Syracuse.TruncatedValuationPacking
section
namespace Erdos1135.Tao

private theorem taoTupleWeight_eq_map_sum (as : List ℕ+) :
    taoTupleWeight as = (as.map fun a : ℕ+ => (a : ℕ)).sum := by
  unfold taoTupleWeight
  rw [List.bind_eq_flatMap]
  rw [show List.map (fun a : ℕ => a)
        (List.flatMap (fun a : ℕ+ => pure (a : ℕ)) as) =
      List.flatMap (fun a : ℕ+ => pure (a : ℕ)) as by
    exact List.map_id _]
  rw [show List.flatMap (fun a : ℕ+ => pure (a : ℕ)) as =
      List.map (fun a : ℕ+ => (a : ℕ)) as by
    simpa [Function.comp_def] using
      List.flatMap_pure_eq_map (fun a : ℕ+ => (a : ℕ)) as]

namespace BoundedValuationTuple

private noncomputable def getLength {n : ℕ} (as : List ℕ+)
    (hlen : as.length = n) : Fin n → ℕ+ :=
  fun i => as.get (Fin.cast hlen.symm i)

private theorem ofFn_getLength {n : ℕ} (as : List ℕ+)
    (hlen : as.length = n) :
    List.ofFn (getLength as hlen) = as := by
  subst n
  unfold getLength
  exact List.ofFn_get as

private theorem exists_toList_eq {n M : ℕ} (as : List ℕ+)
    (hlen : as.length = n) (hweight : taoTupleWeight as < M) :
    ∃ v : BoundedValuationTuple n M, toList v = as := by
  let f : Fin n → ℕ+ := getLength as hlen
  have hf : List.ofFn f = as := ofFn_getLength as hlen
  let g : Fin n → PNatBelow M := fun i => by
    have hmem : f i ∈ as := by
      rw [← hf]
      simp
    have hmemNat : (f i : ℕ) ∈ as.map (fun a : ℕ+ => (a : ℕ)) :=
      List.mem_map.mpr ⟨f i, hmem, rfl⟩
    have hle : (f i : ℕ) ≤ taoTupleWeight as := by
      rw [taoTupleWeight_eq_map_sum]
      exact List.le_sum_of_mem hmemNat
    exact ⟨⟨(f i : ℕ), hle.trans_lt hweight⟩, (f i).2⟩
  have hgweight : (Finset.univ.sum fun i =>
      (PNatBelow.toPNat (g i) : ℕ)) < M := by
    change (Finset.univ.sum fun i => (f i : ℕ)) < M
    have hmap : List.ofFn (fun i => (f i : ℕ)) =
        as.map (fun a : ℕ+ => (a : ℕ)) := by
      simpa [Function.comp_def] using
        congrArg (List.map fun a : ℕ+ => (a : ℕ)) hf
    calc
      (Finset.univ.sum fun i => (f i : ℕ)) =
          (List.ofFn (fun i => (f i : ℕ))).sum := List.sum_ofFn.symm
      _ = (as.map fun a : ℕ+ => (a : ℕ)).sum := congrArg List.sum hmap
      _ = taoTupleWeight as := (taoTupleWeight_eq_map_sum as).symm
      _ < M := hweight
  let v : BoundedValuationTuple n M := ⟨g, hgweight⟩
  refine ⟨v, ?_⟩
  change List.ofFn (fun i => PNatBelow.toPNat (g i)) = as
  change List.ofFn f = as
  exact hf

noncomputable def ofList {n M : ℕ} (as : List ℕ+)
    (hlen : as.length = n) (hweight : taoTupleWeight as < M) :
    BoundedValuationTuple n M :=
  Classical.choose (exists_toList_eq as hlen hweight)

@[simp] theorem toList_ofList {n M : ℕ} (as : List ℕ+)
    (hlen : as.length = n) (hweight : taoTupleWeight as < M) :
    toList (ofList as hlen hweight) = as :=
  Classical.choose_spec (exists_toList_eq as hlen hweight)

end BoundedValuationTuple

end Erdos1135.Tao
end

-- Upstream module Erdos1135.Tao.Section5.EndpointRatio
section
namespace Erdos1135

namespace Tao

noncomputable section

theorem taoTupleWeight_eq_dropLast_add_terminalValue (bs : List ℕ+) :
    taoTupleWeight bs =
      taoTupleWeight bs.dropLast + geom2PNatListTerminalValue bs := by
  by_cases hbs : bs = []
  · simp [hbs, taoTupleWeight, geom2PNatListTerminalValue]
  · calc
      taoTupleWeight bs =
          taoTupleWeight (bs.dropLast ++ [bs.getLast hbs]) := by
        rw [List.dropLast_append_getLast hbs]
      _ = taoTupleWeight bs.dropLast +
          taoTupleWeight [bs.getLast hbs] :=
        taoTupleWeight_append_trajectory _ _
      _ = taoTupleWeight bs.dropLast +
          geom2PNatListTerminalValue bs := by
        rw [geom2PNatListTerminalValue_eq_getLast hbs]
        simp [taoTupleWeight]

end

end Tao

end Erdos1135
end
