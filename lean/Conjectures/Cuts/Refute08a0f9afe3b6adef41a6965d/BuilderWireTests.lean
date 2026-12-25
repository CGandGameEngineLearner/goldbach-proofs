import Mathlib
import Conjectures.Bsd.ClosureLowerWaveCV1
import Conjectures.Cuts.Refute08a0f9afe3b6adef41a6965d.BuilderWires
import Conjectures.Cuts.Refute08a0f9afe3b6adef41a6965d.BuilderTest

/-!
SPDX-License-Identifier: Apache-2.0
Ported from github.com/openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2
Source file: OAI/NumberTheory/BSD/RADCOM/Cat/Builder/WireTests.lean
-/

/-!
# Simultaneous wire tests
-/

noncomputable section

namespace Conjectures.Bsd.SeedC03.Builder

open Sheet Ob Arr
namespace Wires
variable {C D : Sheet} (w : Wires C)
variable {f g a b : C.Arr} {U V : C.Cut} {X Y Z : C.Ob}

theorem comp_any (wg : w.Has g) (wf : w.Has f) : w.Has ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp (g) (f))) := by
  by_cases e : g.src = f.tgt
  · exact w.comp e.symm wg wf
  · rw [comp_of_ne e]; exact w.zero ..

theorem pair (mid : a.src = b.src) (wa : w.Has a) (wb : w.Has b) : w.Has (a.pair b) :=
  w.add ⟨mid,rfl⟩ (w.comp_any (w.inl ..) wa) (w.comp_any (w.inr ..) wb)

theorem exists_cover (f : C.Arr) :
    ∃ U a b, w.Has a ∧ w.Has b ∧ Cover f U a b :=
  ⟨_,_,_, w.fst .., w.snd .., Cover.graph f⟩

theorem simultaneous (mid : f.src = g.src) :
    ∃ U a b c, w.Has a ∧ w.Has b ∧ w.Has c ∧ Cover f U a b ∧ Cover g U a c := by
  obtain ⟨U,a,d,wa,wd,h⟩ := w.exists_cover (f.pair g)
  refine ⟨U, a, (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f.tgt.fst g.tgt) (d)), (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f.tgt.snd g.tgt) (d)), wa,
    w.comp_any (w.fst ..) wd, w.comp_any (w.snd ..) wd,
    ⟨⟨h.mid,h.src,rfl,h.full,?_⟩, h.surj⟩,
    ⟨⟨h.mid,h.src.trans mid,rfl,h.full,?_⟩, by rw [← mid]; exact h.surj⟩⟩
  · intro x hx
    rw [Arr.comp_apply, ← h.eq x hx]; have hp : Arr.Par ((f.tgt.inl g.tgt).comp f) ((f.tgt.inr g.tgt).comp g) := ⟨mid, rfl⟩; rw [Arr.pair, Arr.add_apply hp, Arr.comp_apply, Arr.comp_apply]; change _ = (f.tgt.fst g.tgt) (f.tgt.zip g.tgt (f (a x)) (g (a x))); rw [Ob.fst_zip, Ob.id_apply (f.apply_mem _)]
  · intro x hx
    rw [Arr.comp_apply, ← h.eq x hx]; have hp : Arr.Par ((f.tgt.inl g.tgt).comp f) ((f.tgt.inr g.tgt).comp g) := ⟨mid, rfl⟩; rw [Arr.pair, Arr.add_apply hp, Arr.comp_apply, Arr.comp_apply]; change _ = (f.tgt.snd g.tgt) (f.tgt.zip g.tgt (f (a x)) (g (a x))); rw [Ob.snd_zip, Ob.id_apply (g.apply_mem _)]

theorem add_cover (p : f.Par g) :
    ∃ U a b c, w.Has a ∧ w.Has b ∧ w.Has c ∧ b.Par c ∧
      Cover f U a b ∧ Cover g U a c ∧ Cover (f + g) U a (b + c) := by
  obtain ⟨U,a,b,c,wa,wb,wc,h,k⟩ := w.simultaneous p.src
  have q : b.Par c := ⟨h.mid.symm.trans k.mid,h.tgt.trans (p.tgt.trans k.tgt.symm)⟩
  refine ⟨_,_,_,_,wa,wb,wc,q,h,k, ⟨h.mid,h.src,h.tgt,h.full,?_⟩, h.surj⟩
  intro x hx
  rw [add_apply p, h.eq x hx, k.eq x hx, add_apply q]

theorem comp_cover (mid : f.tgt = g.src) :
    ∃ U a b c, w.Has a ∧ w.Has b ∧ w.Has c ∧
      Cover f U a b ∧ Test g U b c ∧ Cover ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp (g) (f))) U a c := by
  obtain ⟨U,a,b,c,wa,wb,wc,h,k⟩ := w.simultaneous (show f.src = ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp (g) (f))).src from rfl)
  refine ⟨_,_,_,_,wa,wb,wc,h,
    ⟨h.mid.symm.trans k.mid, h.tgt.trans mid, k.tgt, h.mid ▸ h.full, ?_⟩, k⟩
  intro x hx
  rw [← h.eq x hx]
  exact k.eq x hx

end Wires

end Conjectures.Bsd.SeedC03.Builder
