import Conjectures.Bsd.ClosureDotPort03.DOT3_R507_GraphIntegral
import Conjectures.Bsd.ClosureDotPort03.DOT3_R511_SheetInverse
/-! Actual inverse provider discharges the R507 conditional inverse input. The graph bundle, generic left iso, degree identity and compatibility remain real premises. No Envelope existence claim. NEED-PC1. -/
noncomputable section
namespace Dot3Private
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem integral_of_graph_zero_with_inverse_R511 {W : Coh} {A B L : W.C.Ob} {p : W.G.Arr}
    (h : W.Rational A B p) (pole0 : W.pole A B p = 0)
    (left right : W.C.Arr) (hL : W.Bundle L)
    (hl : Sheet.Arr.On left L A) (hr : Sheet.Arr.On right L B)
    (gl : (W.η.arr left).Iso)
    (dg : W.d L = W.deg (Sheet.HasPlus.plus A B) p.graph)
    (compat : W.η.arr right = p.comp (W.η.arr left)) :
    W.Integral A B p := by
  apply integral_of_graph_zero_R507 h pole0 left right hL hl hr gl dg compat
  intro hi
  obtain ⟨k,hk,_,hRight⟩ := inverse_of_iso_R511 left hi
  exact ⟨k, by simpa only [hl.src,hl.tgt] using hk,
    by simpa only [hl.tgt] using hRight⟩
end Dot3Private
