import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaEcMrp.MrpSheet

/-!
Faithful plain-term signature export for RADCOM MRP/Initial subtree
(MRP/Initial/{Approx,Assembly,Backdrop,BackdropAPI,Border,Cell,Layout,PairCaps,
PairExact,Plotting,Service,Spool,Support,Tape,Terms,Trace,Triangle,Warm,Widen}.lean;
20 source files, 3,608 lines).
-/

noncomputable section

namespace Conjectures.Bsd.MegaEcMrp.MRP

/-- Record index type parameterized by slot type `J`. -/
structure Record (J : Type) where
  idx : J → ℕ
  valid : ∀ j, idx j = idx j

/-- Abstract record test system over a sheet category `C` and slot set `J`. -/
structure Test (C : MrpSheet) (J : Type) [Fintype J] where
  Z : C.Ob
  siteHi : Equiv.Perm J → Record J → C.Cut
  siteLo : Equiv.Perm J → Record J → C.Cut
  mass : Equiv.Perm J → Record J → ℝ
  Valid : Prop

/-- Permutation-labeled stack with an outer flag. -/
structure PermObj (C : MrpSheet) (Λ I : Type) [Fintype Λ] [Fintype I] where
  X : C.Stack Λ
  π : Λ → Equiv.Perm I
  F : C.Flag X.total
  dispersion : ℝ
  GoodWidth (K γ : ℝ) (n : ℕ) : Prop

namespace Initial

/-- Backdrop slice assembly data (MRP/Initial/{Backdrop,BackdropAPI,Layout}.lean). -/
structure Backdrop (C : MrpSheet) {J Λ : Type} [Fintype J] [Fintype Λ]
    (keep : Record J → Λ → Prop) where
  mid : Record J → C.Stack Λ
  stack : Record J → C.Stack Λ
  u : Record J → C.Arr
  v : Record J → C.Arr

/-- Single-arm slice compatibility witness (MRP/Initial/BackdropAPI.lean). -/
structure Arm {C : MrpSheet} {J Λ : Type} [Fintype J] [Fintype Λ]
    {keep : Record J → Λ → Prop}
    (b : Backdrop C keep) (t : Test C J) (X : C.Stack Λ)
    (π : Λ → Equiv.Perm J) (r : Record J) (s : Λ) (p : C.Slice) : Prop where
  valid : MrpSheet.Slice.Valid C p
  host : C.mulOb t.Z (X.part s) = p.host
  mid_eq : (b.mid r).part s = p.mid
  obj_eq : (b.stack r).part s = p.obj
  hi_eq : MrpSheet.Slice.hi C p = C.mulCut (t.siteHi (π s) r) (C.full (X.part s))
  lo_eq : MrpSheet.Slice.lo C p = C.mulCut (t.siteLo (π s) r) (C.full (X.part s))

/-- Backdrop validity and slice display laws (MRP/Initial/{Backdrop,BackdropAPI,Spool,Cell,Border}.lean). -/
class BackdropLaws : Prop where
  arm_exists {C : MrpSheet} {J Λ : Type} [Fintype J] [Fintype Λ]
      {keep : Record J → Λ → Prop}
      (b : Backdrop C keep) (t : Test C J) (X : C.Stack Λ) (π : Λ → Equiv.Perm J) :
      C.Ab → C.Biexact → t.Valid →
      ∀ r s, ∃ p : C.Slice, Arm b t X π r s p

/-- Exact pair-cap and triangle laws (MRP/Initial/{PairExact,PairCaps,Triangle,Trace,Assembly}.lean). -/
class PairExactLaws : Prop where
  pair_caps_hold {C : MrpSheet} :
    C.Ab → C.Tensor → C.Rectangle → C.Length → C.Complete →
    ∀ (X Y : C.Ob), 0 ≤ C.rk X → 0 ≤ C.rk Y →
      C.lenCut (C.full (C.mulOb X Y)) = C.lenCut (C.mulCut (C.full X) (C.full Y))

/-- Abstract world for initial seed generation (MRP/Initial/{Service,Warm}.lean). -/
structure SeedWorld (C : MrpSheet) where
  pool : Set ℕ
  k : ℕ → Bool
  base : C.Ob
  empty : C.Ob
  HasPerm : Prop
  IsTwo : Prop
  TensorTriangles : Prop
  Good : Prop
  Warm : Set ℕ → Prop

/-- Initial seed generation theorem (mirrors OAI MRP/Initial/Service.lean class InitialSeed). -/
class InitialSeed : Prop where
  warm {C : MrpSheet} (W : SeedWorld C) :
    C.Ab → C.Length → C.Complete → C.Tensor → C.Rectangle → C.Biexact →
    C.ProductLength → C.Catalytic → C.Linear → C.Compatible →
    W.Good → W.HasPerm → W.IsTwo → W.TensorTriangles →
    ∀ {work : Set ℕ}, work ⊆ W.pool →
    (∀ b : Bool, {i ∈ work | W.k i = b}.Infinite) →
    W.Warm work

end Initial

end Conjectures.Bsd.MegaEcMrp.MRP
