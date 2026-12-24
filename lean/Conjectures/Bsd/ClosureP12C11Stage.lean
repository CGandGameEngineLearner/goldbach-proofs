import Mathlib
import Conjectures.Bsd.ClosureExportRadcomP10P12Sig

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.P10P12Sig

/-- The tensor unit cannot vanish. Its image maps onto the normalized
unit in the target, and the cut map preserves the bottom element. -/
lemma nonzero_coherence (D : Coh) : (1 : D.C.Ob).full ≠ ⊥ := by
  intro h
  have full : (D.η.ob 1).full = ⊥ := by
    rw [← Map.PP.full (F := D.η) 1 (Map.Total.all _),h,Map.PP.bot]
  have emp (f : D.G.Arr) : f.map ⊥ = ⊥ := by
    apply Cut.sg_injective
    exact AddSubgroup.map_bot _
  have u := D.η.splits.unit_iso.2
  unfold Arr.Epi Arr.im at u
  rw [D.η.splits.unit_on.src,D.η.splits.unit_on.tgt,full,emp,Rectangle.full_one] at u
  have h1 := ProductLength.len_one (C:=D.G)
  rw [← u] at h1
  have h0 := (Length.charge D.G).zero
  exact zero_ne_one (h0.symm.trans h1)

theorem Conjectures.Bsd.ClosureP12C11Stage : (Conjectures.Bsd.P10P12Sig.C11Stage) := by
  constructor
  intro up G W V D lv lg cg tg sg F Φ ι U free L pp shift rig a ha A large
  refine ⟨ι,U,free,D,L,pp,shift,rig,⟨?_⟩⟩
  exact ⟨fun _ => 1,fun _ => nonzero_coherence D,by simp;omega⟩
