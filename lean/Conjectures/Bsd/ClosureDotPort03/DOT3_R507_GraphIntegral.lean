import Conjectures.Bsd.ClosureDotPort03.DOT3_R506_ObjectIdentity
import Conjectures.Bsd.ClosureExportRadcomC06Ext7
/-! Conditional actual graph-to-integral receiver; original C03/Coh/Domain.lean 22fbea7cb07a1bb2954e8f7f7dbb53550dea5421 L77–167. Real graph bundle, projection relation and inverse provider explicit; no assumed Integral existence. NEED-PC1. -/
noncomputable section
namespace Dot3Private
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
theorem integral_of_graph_zero_R507 {W : Coh} {A B L : W.C.Ob} {p : W.G.Arr}
    (h : W.Rational A B p) (pole0 : W.pole A B p = 0)
    (left right : W.C.Arr) (hL : W.Bundle L)
    (hl : Sheet.Arr.On left L A) (hr : Sheet.Arr.On right L B)
    (gl : (W.η.arr left).Iso)
    (dg : W.d L = W.deg (Sheet.HasPlus.plus A B) p.graph)
    (compat : W.η.arr right = p.comp (W.η.arr left))
    (inverse : left.Iso → ∃ k : W.C.Arr, Sheet.Arr.On k A L ∧ left.comp k = A.id) :
    W.Integral A B p := by
  have dc : W.d A ≤ W.d L := by
    change W.d A - W.deg (Sheet.HasPlus.plus A B) p.graph = 0 at pole0
    linarith
  have li := iso_of_generic_deg_R506 left hl hL gl dc
  obtain ⟨k,hk,lk⟩ := inverse li
  have ge : (W.η.arr left).comp (W.η.arr k) = (W.η.ob A).id := by
    rw [← W.η.arr_comp' left k (hk.tgt.trans hl.src.symm)
      (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) (Sheet.Map.Total.all _),
      lk,W.η.arr_id' A (Sheet.Map.Total.all _)]
  refine ⟨h.left,h.right,h.on,right.comp k,hr.comp hk,?_⟩
  rw [W.η.arr_comp' right k (hk.tgt.trans hr.src.symm)
    (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) (Sheet.Map.Total.all _),
    compat,Sheet.Arr.comp_assoc,ge,Sheet.Arr.comp_id h.on.src]
end Dot3Private
