import Mathlib
import Conjectures.Bsd.ClosureExportRcBalletMega

open Conjectures.Bsd.RcBalletMega
open Conjectures.Bsd.RcBalletMega.NSA
open Conjectures.Bsd.RcBalletMega.Ballet
open Conjectures.Bsd.RcBalletMega.Assembly
open Conjectures.Bsd.RcBalletMega.Square

theorem Conjectures.Bsd.RcBalletMegaSqAccountCashout : (
Conjectures.Bsd.RcBalletMega.Targets.SqAccountAndCashout
) := by
  intro sound tight K q
  have h (n : ℕ) : q.spend n + q.purse n ≤ q.err n := by
    apply (SQ.Soundness.cashout K q n).trans
    apply le_trans _ (q.err_covers n)
    exact add_le_add (add_le_add (add_le_add le_rfl (q.winter_le n)) (q.summer_le n))
      (SQ.Tight.low_short K q n)
  refine ⟨std 1, fun _ => zero_le_one, ⟨1,one_pos,0,fun n _ => ?_⟩, ?_⟩
  · simp [std]
  · intro ε hε
    refine ⟨0,fun n _ => ?_⟩
    simp only [hadd,hmul,std,one_mul]
    exact (h n).trans (le_add_of_nonneg_right (mul_nonneg hε.le (abs_nonneg _)))

