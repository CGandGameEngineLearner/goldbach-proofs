import Conjectures.Bsd.ClosureDotPort03.DOT3_R542_CutExtend
noncomputable section
namespace Dot3Private
open Conjectures.Bsd.SeedC03

structure HostPPData_R543 {C D : Sheet} (F : C.Map D) where
  cut : C.Ob → C.Cut → D.Cut
  bot {X : C.Ob} : F.Dom X → cut X ⊥ = ⊥
  full {X : C.Ob} : F.Dom X → cut X X.full = (F.ob X).full
  sup {X : C.Ob} {U V : C.Cut} : F.Dom X → U ≤ X.full → V ≤ X.full →
    cut X (U ⊔ V) = cut X U ⊔ cut X V
  inf {X : C.Ob} {U V : C.Cut} : F.Dom X → U ≤ X.full → V ≤ X.full →
    cut X (U ⊓ V) = cut X U ⊓ cut X V
  map {f : C.Arr} {U : C.Cut} : F.Dom f.src → F.Dom f.tgt → U ≤ f.src.full →
    cut f.tgt (f.map U) = (F.arr f).map (cut f.src U)
  comap {f : C.Arr} {U : C.Cut} : F.Dom f.src → F.Dom f.tgt → U ≤ f.tgt.full →
    cut f.src (f.comap U) = (F.arr f).comap (cut f.tgt U)

namespace HostPPData_R543
variable {C D : Sheet} {F : C.Map D} (p : HostPPData_R543 F)

def piece (X : C.Ob) (U : C.Cut) : D.Cut := by
  classical
  exact if F.Dom X then p.cut X U else ⊥

theorem piece_bot (X : C.Ob) : p.piece X ⊥ = ⊥ := by
  classical
  by_cases d : F.Dom X
  · unfold piece; rw [if_pos d]; exact p.bot d
  · unfold piece; rw [if_neg d]

theorem extend_eq {X : C.Ob} {U : C.Cut} (d : F.Dom X) (u : U ≤ X.full) :
    cutExtend_R542 p.piece U = p.cut X U := by
  classical
  exact (cutExtend_single_R542 p.piece p.piece_bot u).trans (by unfold piece; rw [if_pos d])

def pp : F.PP where
  cut := cutExtend_R542 p.piece
  bot := cutExtend_bot_R542 p.piece
  full X d := (p.extend_eq d le_rfl).trans (p.full d)
  sup U V := cutExtend_sup_R542 p.piece p.piece_bot (by
    intro X U V u v
    classical
    by_cases d : F.Dom X
    · simpa only [piece,if_pos d] using p.sup d u v
    · simp only [piece,if_neg d,sup_idem]) U V
  inf U V {X} d u v := calc
    _ = p.cut X (U ⊓ V) := p.extend_eq d (inf_le_left.trans u)
    _ = p.cut X U ⊓ p.cut X V := p.inf d u v
    _ = _ := congrArg₂ (· ⊓ ·) (p.extend_eq d u).symm (p.extend_eq d v).symm
  map f U d e u := calc
    _ = p.cut f.tgt (f.map U) := p.extend_eq e (Sheet.Arr.map_le_full f U)
    _ = (F.arr f).map (p.cut f.src U) := p.map d e u
    _ = _ := congrArg (fun Z : D.Cut => (F.arr f).map Z) (p.extend_eq d u).symm
  comap f U d e u := calc
    _ = p.cut f.src (f.comap U) := p.extend_eq d (Sheet.Arr.comap_le_full f U)
    _ = (F.arr f).comap (p.cut f.tgt U) := p.comap d e u
    _ = _ := congrArg (fun Z : D.Cut => (F.arr f).comap Z) (p.extend_eq e u).symm
end HostPPData_R543
end Dot3Private
