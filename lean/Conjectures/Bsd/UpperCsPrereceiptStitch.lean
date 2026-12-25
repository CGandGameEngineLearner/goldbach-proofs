import Mathlib
import Conjectures.Bsd.ClosureUpperClutchSinkV1
import Conjectures.Bsd.UpperAcBankReceipt
import Conjectures.Bsd.UpperAcTourDebitPrize

/-!
# `UpperCsPrereceiptStitch` — Standalone Package for `L-bsd-upper-cs-prereceipt-stitch`

Proves `Conjectures.Bsd.UpperClutchSinkV1.CsPreReceiptStitch` unconditionally
from merged `Conjectures.Bsd.UpperAcBankReceipt` and
`Conjectures.Bsd.UpperAcTourDebitPrize`.
Ready to stamp & submit in <1 min once `p463` (`ClosureUpperClutchSinkV1`) merges.
-/

noncomputable section

namespace Conjectures.Bsd.UpperCsPrereceiptStitchAux

open Real
open Conjectures.Bsd
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

private lemma logpos (q : Strip) : 0 ≤ Real.log (2 / q.ℓ) :=
  Real.log_nonneg ((one_le_div q.pos).2 (by linarith [q.short]))

private lemma logtax (q : Strip) (d : Recipe) : Real.log (2 / q.ℓ) ≤ q.taxLog d := by
  refine Real.log_le_log (div_pos (by norm_num) q.pos) ?_
  have h := d.jitter
  have w := q.pos
  field_simp
  linarith [d.small, d.casts]

private lemma buy_pos (q : Strip) : 0 < buy q :=
  mul_pos (mul_pos q.weight q.s_pos) q.pos

private lemma blemish_nonneg (q : Strip) : 0 ≤ blemish q := by
  have hs := q.s_pos
  have he := Real.exp_pos q.ℓ
  have hinv : 0 ≤ invWidth q := by
    unfold invWidth
    rw [show Real.exp (q.x + q.ℓ) = q.s * Real.exp q.ℓ from Real.exp_add _ _]
    have h1 : 1 ≤ Real.exp q.ℓ := Real.one_le_exp q.pos.le
    have h2 : q.s ≤ q.s * Real.exp q.ℓ := le_mul_of_one_le_right hs.le h1
    exact sub_nonneg.mpr (inv_anti₀ hs h2)
  unfold blemish hor
  exact mul_nonneg (mul_nonneg q.amp_pos.le (mul_nonneg q.amp_pos.le hinv)) (logpos q)

private lemma loss_nonneg (q : Strip) (d : Recipe) : 0 ≤ loss q d := by
  have hs := q.s_pos
  have hb : 0 < q.b := lt_of_lt_of_le zero_lt_one q.bank_one
  have hl := q.pos
  have hm := q.weight
  have hn : (0 : ℝ) < d.N := lt_of_lt_of_le zero_lt_one d.casts
  have ht : 0 ≤ q.taxLog d := (logpos q).trans (logtax q d)
  have hη : 0 < d.η := d.jitter
  have hC : 0 < q.C := q.clip
  have hamp : 0 ≤ q.amp := q.amp_pos.le
  unfold loss store premium Strip.tail
  have hp : 0 ≤ (d.N : ℝ) * q.amp / q.s * q.taxLog d := by positivity
  have hs0 : 0 ≤ Real.sqrt q.s := Real.sqrt_nonneg _
  have h1 : 0 ≤ q.b / d.N + ((1 + q.C) ^ 2)⁻¹ + Real.sqrt d.η := by positivity
  exact mul_nonneg (div_nonneg hb.le hs0) (add_nonneg hp (div_nonneg h1 hs0))

private lemma pulse_nonneg (d : Recipe) (j : Reg d) : 0 ≤ pulse d j := by
  cases j with
  | none => unfold pulse; norm_num
  | some j =>
    unfold pulse load tag
    have hn : (0 : ℝ) < d.N := lt_of_lt_of_le zero_lt_one d.casts
    positivity

private lemma moment_nonneg {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) (a : ℝ) : 0 ≤ L.moment a := by
  refine Finset.sum_nonneg fun i _ => ?_
  unfold Strip.moment
  refine MeasureTheory.integral_nonneg fun x => ?_
  have hm := (L.slot i).weight
  have hb : 0 < (L.slot i).b := lt_of_lt_of_le zero_lt_one (L.slot i).bank_one
  unfold Strip.f Strip.bankAt
  positivity

private lemma layoutBlemish_nonneg {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) : 0 ≤ layoutBlemish L :=
  Finset.sum_nonneg fun i _ => blemish_nonneg (L.slot i)

private lemma layoutError_nonneg {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) (θ : Nat.Primes → ℝ) : 0 ≤ layoutError L θ := by
  refine mul_nonneg ?_ (mul_nonneg (moment_nonneg L _) (moment_nonneg L _))
  have hp := L.d.jitter
  unfold Return.error
  rcases L.ret.sign with e | e
  · rw [e]; norm_num
  · rw [e]; norm_num; positivity

end Conjectures.Bsd.UpperCsPrereceiptStitchAux

theorem Conjectures.Bsd.UpperCsPrereceiptStitch :
    Conjectures.Bsd.UpperClutchSinkV1.CsPreReceiptStitch := by
  intro I E _ _ L r S θ G R χ fuel overhead K K' hf ho hKK' hfK' hcK' hoK' h3200 hpre
  obtain ⟨scores, tallyRA, scoreAB, echoBill, dotBill, prize,
    hnet, hsplit, hgain, htow, hpay, hdot, hecho, hprize⟩ := hpre.exists_scores
  have hK'0 : 0 ≤ K' := by linarith
  refine ⟨scores, ?_, ?_, ?_⟩
  · intro i
    exact (hnet i).trans (mul_le_mul_of_nonneg_right hKK'
      (Conjectures.Bsd.UpperCsPrereceiptStitchAux.loss_nonneg (L.slot i) L.d))
  · intro i
    have hbp : 0 < Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) :=
      Conjectures.Bsd.UpperCsPrereceiptStitchAux.buy_pos (L.slot i)
    have hbl : 0 ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish (L.slot i) :=
      Conjectures.Bsd.UpperCsPrereceiptStitchAux.blemish_nonneg (L.slot i)
    have hlo : 0 ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d :=
      Conjectures.Bsd.UpperCsPrereceiptStitchAux.loss_nonneg (L.slot i) L.d
    have hgain' : Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * tallyRA i ≤
        G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none +
          Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.pulse L.d none *
            (K' * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish (L.slot i)) :=
      (hgain i).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hKK' hbl)
        (Conjectures.Bsd.UpperCsPrereceiptStitchAux.pulse_nonneg L.d none)))
    have hrec := Conjectures.Bsd.UpperAcBankReceipt.1 L G K' fuel i (tallyRA i) (scoreAB i)
      hK'0 hfK' hbl hbp.le hlo hgain' (htow i) hbp
    rw [hsplit i]
    exact hrec
  · intro j
    have hbl : 0 ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L :=
      Conjectures.Bsd.UpperCsPrereceiptStitchAux.layoutBlemish_nonneg L
    have herr : 0 ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ :=
      Conjectures.Bsd.UpperCsPrereceiptStitchAux.layoutError_nonneg L θ
    have hdot' : dotBill j ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.pulse L.d (some j) *
        (K' * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L) :=
      (hdot j).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hKK' hbl)
        (Conjectures.Bsd.UpperCsPrereceiptStitchAux.pulse_nonneg L.d (some j)))
    have hecho' : echoBill j ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.load L.d j ^ 2 *
        (L.cover + K' * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ) :=
      (hecho j).trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hKK' herr)) (sq_nonneg _))
    exact Conjectures.Bsd.UpperAcTourDebitPrize.2 L G R χ K' j (fun i => scores i (some j))
      (echoBill j) (dotBill j) (prize j) (hpay j) hdot' hecho' (hprize j)
