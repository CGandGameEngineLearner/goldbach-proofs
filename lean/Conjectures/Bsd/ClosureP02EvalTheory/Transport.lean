import Mathlib
import Conjectures.Bsd.ClosureExportRadcomCatStackC
import Conjectures.Bsd.ClosureP02EvalTheory.State

/- Place transport from the verified sheet operations.
   Adapted in part from openai/math, BSD/RADCOM/C03/Loc/Places.lean,
   revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Copyright OpenAI contributors. Apache License 2.0. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet.Map.Total
namespace EvalReduction.Core

variable {W V : Coh} {A B : W.C.Ob} {f g : W.C.Arr}

theorem lift_unique (hb : W.Bundle B) (hf : f.On A B) (hg : g.On A B)
    (e : W.η.arr f = W.η.arr g) : f = g := by
  have u : W.η.arr (f - g) = W.η.arr (g + -g) := by
    change W.η.arr (f + -g) = _
    rw [W.η.arr_add (show f.Par (-g) from hf.par hg.neg) (all _) (all _),
        W.η.arr_add (show g.Par (-g) from ⟨rfl,rfl⟩) (all _) (all _), e]
  rw [Arr.add_neg_arr, W.η.arr_zero (all _) (all _)] at u
  have hi : (f - g).im = ⊥ := by
    apply (W.bundle_iff B).mp hb
    · have ht : (f - g).tgt = B := hf.tgt
      exact ht ▸ (f - g).im_le_full
    · rw [W.η.cut_im _ (all _) (all _),u,Ob.im_zero]
  apply hf.ext hg
  intro x _
  have a := (f - g).apply_mem_im x
  rw [hi, Cut.mem_bot, Arr.sub_apply (hf.par hg)] at a
  exact sub_eq_zero.mp a

variable [W.Strict] [V.Strict] (F : W.Map V) {v : W.Place} {w : V.Place}

theorem ob_mul (X Y : W.C.Ob) : F.c.ob (X*Y) = F.c.ob X * F.c.ob Y := by
  have h : (F.c.split X Y).src = F.c.ob (X*Y) := (F.c.splits.split_on X Y).src
  rw [Sheet.Map.StrictMul.split_id X Y (all _) (all _)] at h
  exact h.symm

theorem arr_mul (i j : W.C.Arr) : F.c.arr (i*j) = F.c.arr i * F.c.arr j := by
  have e := Sheet.Map.Sym.natural (F := F.c) i j (all _) (all _) (all _) (all _)
  change (F.c.arr i * F.c.arr j).comp (F.c.split i.src j.src) =
    (F.c.split i.tgt j.tgt).comp (F.c.arr (i*j)) at e
  rw [Sheet.Map.StrictMul.split_id _ _ (all _) (all _),
    Sheet.Map.StrictMul.split_id _ _ (all _) (all _),
    Arr.comp_id (by rw [Tensor.src_mul,F.c.src_arr,F.c.src_arr]),
    Arr.id_comp (by rw [F.c.tgt_arr, Tensor.tgt_mul, ob_mul])] at e
  exact e.symm

theorem ob_sub {X : W.C.Ob} {U} (hu : U ≤ X.full) :
    F.c.ob (X.sub U) = (F.c.ob X).sub (F.c.cut U) := by
  change F.c.ob (X.incl U).src = _
  rw [← F.c.src_arr,Sheet.Map.StrictSub.incl _ _ (all _) (all _) hu]
  rfl

theorem ob_quot {X : W.C.Ob} {U} (hu : U ≤ X.full) :
    F.c.ob (X.quot U) = (F.c.ob X).quot (F.c.cut U) := by
  change F.c.ob (X.proj U).tgt = _
  rw [← F.c.tgt_arr,Sheet.Map.StrictQuot.proj _ _ (all _) (all _) hu]
  rfl

theorem rank_map (X : W.C.Ob) : V.r (F.c.ob X) = W.r X := by
  rw [Coh.r, F.eta_ob,F.rk]
  rfl

theorem reflect_bot {X : W.C.Ob} {U} (hu : U ≤ X.full) (e : F.c.cut U = ⊥) :
    U = ⊥ := by
  let Y := X.sub U
  have q : (F.c.ob Y).full = ⊥ := by
    rw [show Y = X.sub U from rfl,ob_sub F hu,e]
    let j := (F.c.ob X).incl ⊥
    have kj : j.ker = ⊥ := (F.c.ob X).mono_incl ⊥
    have ij : j.im = ⊥ := Ob.im_incl bot_le
    apply bot_unique
    intro x hx
    have k : j x = 0 := Cut.mem_bot.mp (ij ▸ j.apply_mem_im x)
    exact kj ▸ (show x ∈ j.ker from Arr.mem_ker.mpr ⟨hx,k⟩)
  have t : W.Tor Y := by
    change W.r Y = 0
    rw [← rank_map F, Coh.r, Ob.rk, ← V.η.cut_full (all _), q,V.η.cut_bot,Cut.len_bot]
  have d : W.d Y = 0 := by rw [← F.d, Coh.d, q,V.charge.zero]
  have y : Y.full = ⊥ := by
    by_contra ne
    exact d.not_gt (W.tor_pos t ne)
  have b : (X.incl U).src.full = ⊥ := y
  rw [← Ob.im_incl hu,Arr.im,b,Arr.map_bot]

variable {F} (p : F.Places v w)
include p

theorem weight_eq : w.weight = v.weight := by
  have e := F.d (v.line 1)
  rwa [p.line, w.d_line, v.d_line, mul_one, mul_one] at e

theorem one_eq : F.c.ob 1 = 1 := by simpa [v.zero,w.zero] using p.line 0

theorem incl_eq {s : ℝ} (hs : 0 ≤ s) :
    F.c.arr (W.incl (v.line (-s)) 1) = V.incl (w.line (-s)) 1 := by
  obtain ⟨a,b⟩ := ClosureP02DomChargeSpecAux.incl_spec (ClosureP02DomChargeSpecAux.below_tape v hs)
  obtain ⟨c,d⟩ := ClosureP02DomChargeSpecAux.incl_spec (ClosureP02DomChargeSpecAux.below_tape w hs)
  have hf := F.c.arr_on a
  rw [p.line,one_eq p] at hf
  apply lift_unique V.bundle_one hf c
  rw [F.eta_arr,b,F.g.arr_id (all _),d,← F.eta_ob,p.line]

theorem mapped_tape {s : ℝ} (hs : 0 ≤ s) : F.c.ob (v.tape s) = w.tape s := by
  have a := (ClosureP02DomChargeSpecAux.incl_spec (ClosureP02DomChargeSpecAux.below_tape v hs)).1
  have le := (W.incl (v.line (-s)) 1).im_le_full
  rw [a.tgt] at le
  rw [Coh.Place.tape,Coh.band,ob_quot F le,one_eq p,F.c.cut_im _ (all _) (all _),incl_eq p hs]
  rfl

theorem mapped_red {s : ℝ} (hs : 0 ≤ s) (X : W.C.Ob) :
    F.c.ob (v.red s X) = w.red s (F.c.ob X) := by
  rw [Coh.Place.red,ob_mul,mapped_tape p hs]
  rfl

theorem mapped_power {s : ℝ} (hs : 0 ≤ s) (X : W.C.Ob) :
    F.c.cut (v.power s X) = w.power s (F.c.ob X) := by
  rw [Coh.Place.power,F.c.cut_im _ (all _) (all _),Coh.Place.incoming,arr_mul,
    incl_eq p hs,F.c.arr_id (all _)]
  rfl

omit p [W.Strict] in
theorem power_le {s : ℝ} (hs : 0 ≤ s) (v : W.Place) (X : W.C.Ob) :
    v.power s X ≤ X.full := by
  have a := (ClosureP02DomChargeSpecAux.incl_spec (ClosureP02DomChargeSpecAux.below_tape v hs)).1
  have le := (v.incoming s X).im_le_full
  rw [Coh.Place.incoming, Tensor.tgt_mul,a.tgt,Ob.tgt_id, one_mul] at le
  exact le

theorem mapped_killed {s : ℝ} {X : W.C.Ob} :
    w.Killed s (F.c.ob X) ↔ v.Killed s X := by
  constructor
  · intro h
    exact ⟨h.nonneg,reflect_bot F (power_le h.nonneg v X)
      ((mapped_power p h.nonneg X).trans h.power)⟩
  · intro h
    exact ⟨h.nonneg,by rw [← mapped_power p h.nonneg,h.power,F.c.cut_bot]⟩

theorem mapped_local {X : W.C.Ob} : w.Local (F.c.ob X) ↔ v.Local X :=
  exists_congr fun _ => mapped_killed p

end EvalReduction.Core
