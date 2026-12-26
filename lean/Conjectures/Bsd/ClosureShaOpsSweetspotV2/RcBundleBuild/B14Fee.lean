import Conjectures.Bsd.ClosureShaAvImpossibleV1.I01ArBase
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I01bArRank
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03Stage
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03bMotion
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03cPortal
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03dBundle1
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03eBundle2
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03fBundle3
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03gBundle4
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03hBundle5
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03iWc
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.RcBundleBuild.B13Closure

-- Copyright 2025 OpenAI. All rights reserved.
-- Licensed under the Apache License, Version 2.0.
-- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
-- (OAI/NumberTheory/ShaFiniteness/Bundle/Build/Fee.lean)


/-!
# Pole estimates via attaching an output
-/

section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR

namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj Tower
namespace WC

variable {V : Type} {wt : V → ℝ}
namespace Anchor
variable {W : WC wt} (R : Anchor W) [R.Law] {A B C D E : W.Bundle}

variable {f : (Stage.Obj.Hom (A.obj) (B.obj))} {g : ∀ v, (Tower.Hom (A.loc v) (B.loc v))}
include R


variable {k l : ℝ}

theorem graphOn_le (X : A.obj.Cut) :
    (A.prod B).deg (f.graphOn X) ≤ A.deg X := by
  have hi : (f.graphOn X) ⊓ (A.obj.fst B.obj).ker = ⊥ := by
    apply le_bot_iff.mp
    intro p hp
    have he : p.1 = 0 := hp.2
    exact Prod.ext he (by rw [← (Obj.Hom.mem_graphOn.mp hp.1).2, he, map_zero]; rfl)
  exact ((R.fst A B).inject (f.graphOn X) hi).trans_eq (congrArg A.deg (f.fst_map_graphOn X))

variable {R}

theorem Wire.integral (h : R.Wire A B f g) : A.Integral B f := by
  rw [Bundle.Integral, Bundle.Fee, WithBot.coe_zero, add_zero]
  have e : (A.obj.id.prod f).map ⊤ = f.graph := by
    apply le_antisymm
    · exact Obj.Hom.map_le.mpr fun _ _ => rfl
    · intro p hp
      exact Obj.Hom.mem_map.mpr ⟨p.1,trivial,Prod.ext rfl hp⟩
  rw [← e]
  apply ((R.id A).prod h).inject
  exact le_bot_iff.mp fun x hx => congrArg Prod.fst (Obj.Hom.mem_ker.mp hx.2)

/-- Cost of adjoining an output, also in the presence of spectator
coordinates. -/
theorem attach (h : A.Fee B f k) {w w'} (hw : R.Wire C A w w') (X) :
    C.deg X ≤ (C.prod B).deg ((f.comp w).graphOn X) + ↑k := by
  let p := (w.comp (C.obj.fst B.obj)).prod (C.obj.snd B.obj)
  have he : X.prod ⊤ ⊓ p.comap f.graph = (f.comp w).graphOn X := by
    apply Cut.ext; intro
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,trivial⟩,h.2⟩⟩
  have hj : p.map (X.prod ⊤) ⊔ f.graph =
      (⊤ : A.obj.Cut).prod ⊤ := by
    apply le_antisymm (fun _ _ => ⟨trivial,trivial⟩)
    rintro ⟨x,y⟩ -
    exact Cut.mem_sup.mpr ⟨_, p.map_mem (x := (0,y-f x)) ⟨X.zero_mem,trivial⟩,
      (x,f x), rfl, Prod.ext (show w 0 + x = x by simp) (sub_add_cancel ..)⟩
  have t := ((hw.comp (R.fst C B)).prod (R.snd C B)).grade (X.prod ⊤) f.graph
  have t1 : (C.prod B).deg (X.prod ⊤) + (A.prod B).deg f.graph ≤ (C.prod B).deg ((f.comp w).graphOn X) + (A.prod B).deg ((⊤ : A.obj.Cut).prod ⊤) :=
    t.trans_eq (congrArg₂ (· + ·) (congrArg (C.prod B).deg he) (congrArg (A.prod B).deg hj))
  have t2 : C.deg X + B.deg ⊤ + (A.prod B).deg f.graph ≤ (C.prod B).deg ((f.comp w).graphOn X) + (A.deg ⊤ + B.deg ⊤) := by
    exact (congrArg (· + (A.prod B).deg f.graph) (R.deg_prod C B X ⊤).symm).trans_le (t1.trans_eq (congrArg ((C.prod B).deg ((f.comp w).graphOn X) + ·) (R.deg_prod A B ⊤ ⊤)))
  apply (WithBot.add_le_add_iff_right
    (WithBot.add_ne_bot.mpr ⟨R.good_top A, R.good_top B⟩)).mp
  calc
    C.deg X + (A.deg ⊤ + B.deg ⊤) = C.deg X + B.deg ⊤ + A.deg ⊤ := by ac_rfl
    _ ≤ C.deg X + B.deg ⊤ + ((A.prod B).deg f.graph + ↑k) := add_le_add le_rfl h
    _ = C.deg X + B.deg ⊤ + (A.prod B).deg f.graph + ↑k := (add_assoc ..).symm
    _ ≤ _ := (add_le_add t2 (le_refl (↑k : WithBot ℝ))).trans_eq (add_right_comm ..)

/-- Two-stage circuit: pay to attach an f-output to the graph of u;
then retain only input and a designated output. -/
private theorem combineFee {u w w' z z'} {r : (Stage.Obj.Hom (C.obj) (E.obj))}
    (h : A.Fee B f k) (hu : C.Fee D u l)
    (hw : R.Wire (C.prod D) A w w')
    (hz : R.Wire ((C.prod D).prod B) E z z')
    (hr : ∀ x, z ((x,u x),f (w (x,u x))) = r x) :
    C.Fee E r (k+l) := by
  let X := (f.comp w).graphOn u.graph
  have hp := ((R.fst C D).comp (R.fst (C.prod D) B)).prod hz
  let p := ((C.obj.fst D.obj).comp (((Stage.Obj.prod (C.obj) (D.obj))).fst B.obj)).prod z
  have hi : X ⊓ p.ker = ⊥ := by
    apply le_bot_iff.mp
    rintro ⟨⟨x,y⟩,b⟩ hx
    have e : x = 0 := congrArg Prod.fst (Obj.Hom.mem_ker.mp hx.2)
    obtain ⟨rfl,rfl⟩ : u x = y ∧ (f.comp w) (x,y) = b := Obj.Hom.mem_graphOn.mp hx.1
    have hu0 : u x = 0 := e ▸ map_zero u
    have hw0 : (f.comp w) (x, u x) = 0 := (congrArg (f.comp w) (Prod.ext e hu0)).trans (map_zero (f.comp w))
    exact Prod.ext (Prod.ext e hu0) hw0
  have hm : p.map X = r.graph := by
    apply le_antisymm
    · apply Obj.Hom.map_le.mpr
      rintro ⟨⟨x,y⟩,b⟩ hx
      obtain ⟨rfl,rfl⟩ : u x = y ∧ (f.comp w) (x,y) = b := Obj.Hom.mem_graphOn.mp hx
      exact (hr x).symm
    · intro t ht
      exact Obj.Hom.mem_map.mpr ⟨((t.1,u t.1),f (w (t.1,u t.1))),⟨rfl,rfl⟩,
        Prod.ext rfl ((hr t.1).trans ht)⟩
  rw [Bundle.Fee, WithBot.coe_add, ← add_assoc, ← hm]
  exact le_trans hu (add_le_add
    ((attach h hw _).trans (add_le_add (hp.inject X hi) le_rfl)) le_rfl)

variable (R)

theorem compFee (h : A.Fee B f k) {u} (hu : C.Fee A u l) :
    C.Fee B (f.comp u) (k+l) :=
  combineFee h hu (R.snd C A) (R.snd (C.prod A) B) (fun _ => rfl)

theorem addFee (h : A.Fee B f k) {u} (hu : A.Fee B u l) :
    A.Fee B (f+u) (k+l) :=
  combineFee h hu (R.fst A B)
    ((R.snd (A.prod B) B).add ((R.snd A B).comp (R.fst (A.prod B) B))) (fun _ => rfl)

theorem negFee (h : A.Fee B f k) : A.Fee B (-f) k := by
  simpa only [zero_add] using! R.compFee (R.id B).neg.integral h

end Anchor
end WC

end Conjectures.Bsd.ShaAvImpossibleV1
