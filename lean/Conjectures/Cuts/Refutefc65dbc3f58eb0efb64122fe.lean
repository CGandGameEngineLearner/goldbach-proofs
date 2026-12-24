import Mathlib
import Conjectures.Bsd.ClosureExportRadcomP10P12Sig
import Conjectures.Cuts.Refutefc65dbc3f58eb0efb64122fe.UpTheory
import Conjectures.Cuts.Refutea63b9703b11a217a31427206.CohInst

/- Refutation of the P11b C12Stage interface of
   ClosureExportRadcomP10P12Sig.

   The interface asks, for every joint limit N that flattens a pair of
   joint limits L and M, for a spectrum of a nonzero objects of the
   target that are all values of N. Only L is assumed to be shifted; M
   and N are arbitrary. So M and N can send every object to zero, and
   then no value of N is a nonzero object. This already fails for a = 1.

   All four coherent systems are the verified model
   Conjectures.Cuts.Refutea63b9703b11a217a31427206.Counterexample.W.
   L sends every object with empty fiber to zero and every other object
   to one fixed nonzero object, so it preserves full cuts and nonzero
   objects; M and N are the same construction with zero as the fixed
   object. The phase group is the trivial one and the core action has
   no orbits.

   The ultraproduct models come from the ultraproduct theorem. Its
   verified proof, Conjectures.Bsd.ClosureP01SheetUpTheory (contributor
   yanshaokai), cannot be imported next to ClosureExportRadcomP10P12Sig
   because the two declare the same helper names, so the helper modules
   UpSheet, UpBuilder and UpTheory of this entry are a copy of it in
   which the clashing names carry the suffix _up.

   Signature source: openai/math, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0,
   lean/OAI/NumberTheory/BSD/RADCOM/C12/Stage.lean. -/

noncomputable section

namespace Conjectures.Bsd.C12StageClash

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.P10P12Sig

variable {C D : Sheet}

theorem zeroFull : (0 : C.Ob).full = ⊥ := Cut.sg_injective C.fiber_zero

theorem fiberBot {X : C.Ob} (h : X.full = ⊥) : C.fiber X = ⊥ :=
  congrArg Cut.sg h

theorem arrExt {f g : C.Arr} (hs : f.src = g.src) (ht : f.tgt = g.tgt)
    (hr : f.run = g.run) : f = g := by
  cases f
  cases g
  cases hs
  cases ht
  cases hr
  rfl

theorem zeroAddZero (X Y X' Y' : C.Ob) : X.zero Y + X'.zero Y' = X.zero Y := by
  refine arrExt rfl rfl ?_
  ext x
  change (0 : C.El) + C.pr Y ((0 : C.El →+ C.El) (C.pr X x)) = 0
  rw [AddMonoidHom.zero_apply, map_zero, add_zero]

theorem zeroCompZero (X Y Y' Z : C.Ob) :
    Arr.comp (Y'.zero Z) (X.zero Y) = X.zero Z := by
  refine arrExt rfl rfl ?_
  ext x
  rfl

theorem idEqZero {X : C.Ob} (h : X.full = ⊥) : X.id = X.zero X := by
  refine arrExt rfl rfl ?_
  ext x
  have hx : C.pr X x ∈ C.fiber X := C.pr_mem X x
  rw [fiberBot h] at hx
  exact AddSubgroup.mem_bot.mp hx

theorem mapBot (f : C.Arr) : f.map ⊥ = ⊥ :=
  Cut.sg_injective (AddSubgroup.map_bot f.run)

theorem comapLe (f : C.Arr) (U : C.Cut) : f.comap U ≤ f.src.full :=
  fun _ hx => (AddSubgroup.mem_inf.mp hx).1

theorem plusFullBot {X Y : C.Ob} (hX : X.full = ⊥) (hY : Y.full = ⊥) :
    (HasPlus.plus X Y).full = ⊥ := by
  apply Cut.sg_injective
  change C.fiber (C.plus X Y) = ⊥
  rw [eq_bot_iff]
  intro z hz
  have h1 : C.fst X Y z = 0 := by
    have h := C.tgt_rule (C.fst_rule X Y) z
    rw [fiberBot hX] at h
    exact AddSubgroup.mem_bot.mp h
  have h2 : C.snd X Y z = 0 := by
    have h := C.tgt_rule (C.snd_rule X Y) z
    rw [fiberBot hY] at h
    exact AddSubgroup.mem_bot.mp h
  have h3 := C.pair_fst_snd X Y z
  rw [h1, h2, map_zero, map_zero, add_zero, C.pr_self _ hz] at h3
  exact AddSubgroup.mem_bot.mpr h3.symm

theorem isoFullBot {f : C.Arr} (hf : f.Iso) (hs : f.src.full = ⊥) :
    f.tgt.full = ⊥ := by
  have he : f.map f.src.full = f.tgt.full := hf.2
  rw [← he, hs]
  exact mapBot f

open Classical in
/-- Objects with empty fiber go to zero, every other object to Z. -/
def constOb (Z : D.Ob) (A : C.Ob) : D.Ob := if A.full = ⊥ then 0 else Z

open Classical in
/-- The bottom cut goes to bottom, every other cut to the full cut of Z. -/
def constCut (Z : D.Ob) (U : C.Cut) : D.Cut := if U = ⊥ then ⊥ else Z.full

theorem constOb_of_bot {Z : D.Ob} {A : C.Ob} (h : A.full = ⊥) :
    constOb Z A = 0 := ite_eq_left h

theorem constOb_of_ne {Z : D.Ob} {A : C.Ob} (h : A.full ≠ ⊥) :
    constOb Z A = Z := ite_eq_right h

theorem constCut_bot (Z : D.Ob) : constCut Z (⊥ : C.Cut) = ⊥ := ite_eq_left rfl

theorem constCut_of_ne {Z : D.Ob} {U : C.Cut} (h : U ≠ ⊥) :
    constCut Z U = Z.full := ite_eq_right h

/-- With zero as the fixed object every object goes to zero. -/
theorem constOb_zero (A : C.Ob) : constOb (0 : D.Ob) A = 0 := by
  by_cases h : A.full = ⊥
  · exact constOb_of_bot h
  · exact constOb_of_ne h

/-- With zero as the fixed object every cut goes to bottom. -/
theorem constCut_zero (U : C.Cut) : constCut (0 : D.Ob) U = ⊥ := by
  by_cases h : U = ⊥
  · rw [h]
    exact constCut_bot 0
  · rw [constCut_of_ne h]
    exact zeroFull

/-- The sheet map: constant at Z away from the objects with empty fiber. -/
def constMap (C D : Sheet) (Z : D.Ob) : C.Map D where
  Dom A := A.full = ⊥
  dom_zero := zeroFull
  dom_plus := plusFullBot
  dom_iso := isoFullBot
  ob := constOb Z
  arr f := (constOb Z f.src).zero (constOb Z f.tgt)
  src_arr _ := rfl
  tgt_arr _ := rfl
  arr_id' X hX := by
    change (constOb Z X).zero (constOb Z X) = (constOb Z X).id
    rw [constOb_of_bot hX]
    exact (idEqZero zeroFull).symm
  arr_add' f g _ _ _ := (zeroAddZero _ _ _ _).symm
  arr_comp' g f _ _ _ _ := (zeroCompZero _ _ _ _).symm

theorem constCut_full (Z : D.Ob) (A : C.Ob) :
    constCut Z A.full = (constOb Z A).full := by
  by_cases h : A.full = ⊥
  · rw [constOb_of_bot h, h, constCut_bot]
    exact zeroFull.symm
  · rw [constOb_of_ne h, constCut_of_ne h]

instance constPP (C D : Sheet) (Z : D.Ob) : (constMap C D Z).PP where
  cut := constCut Z
  bot := constCut_bot Z
  sup U V := by
    by_cases hU : U = ⊥
    · by_cases hV : V = ⊥
      · rw [hU, hV, sup_idem, constCut_bot, sup_idem]
      · rw [hU, bot_sup_eq, constCut_bot, bot_sup_eq]
    · have h : U ⊔ V ≠ ⊥ := by
        intro h
        have hle : U ≤ U ⊔ V := le_sup_left
        rw [h] at hle
        exact hU (le_bot_iff.mp hle)
      by_cases hV : V = ⊥
      · rw [hV, sup_bot_eq, constCut_bot, sup_bot_eq]
      · rw [constCut_of_ne h, constCut_of_ne hU, constCut_of_ne hV, sup_idem]
  full X _ := constCut_full Z X
  inf U V {X} hX hU hV := by
    have hX' : X.full = ⊥ := hX
    rw [hX'] at hU hV
    rw [le_bot_iff.mp hU, le_bot_iff.mp hV, inf_idem, constCut_bot, inf_idem]
  map f U hs _ hU := by
    have hs' : f.src.full = ⊥ := hs
    rw [hs'] at hU
    change constCut Z (f.map U) =
      ((constOb Z f.src).zero (constOb Z f.tgt)).map (constCut Z U)
    rw [le_bot_iff.mp hU, mapBot, constCut_bot, mapBot]
  comap f U hs _ _ := by
    have hs' : f.src.full = ⊥ := hs
    change constCut Z (f.comap U) =
      ((constOb Z f.src).zero (constOb Z f.tgt)).comap (constCut Z U)
    have e1 : f.comap U = ⊥ := by
      have h := comapLe f U
      rw [hs'] at h
      exact le_bot_iff.mp h
    have e2 : ((constOb Z f.src).zero (constOb Z f.tgt)).comap (constCut Z U) = ⊥ := by
      have h := comapLe ((constOb Z f.src).zero (constOb Z f.tgt)) (constCut Z U)
      have h0 : ((constOb Z f.src).zero (constOb Z f.tgt)).src.full = ⊥ := by
        change (constOb Z f.src).full = ⊥
        rw [constOb_of_bot hs']
        exact zeroFull
      rw [h0] at h
      exact le_bot_iff.mp h
    rw [e1, e2, constCut_bot]

/-- The verified coherent system used for all four systems. -/
abbrev target : Coh :=
  Conjectures.Cuts.Refutea63b9703b11a217a31427206.Counterexample.W

/-- The length structure of the verified model. -/
instance targetLength : target.C.Length :=
  (inferInstance : Conjectures.Cuts.Refutea63b9703b11a217a31427206.G.Length)

/-- A nonzero object of the target. -/
def point : target.C.Ob :=
  Conjectures.Cuts.Refutea63b9703b11a217a31427206.Counterexample.A

theorem point_full_ne_bot : point.full ≠ ⊥ := by
  intro h
  have hm : Conjectures.Cuts.Refutea63b9703b11a217a31427206.Counterexample.e0 ∈
      target.C.fiber point :=
    Conjectures.Cuts.Refutea63b9703b11a217a31427206.Counterexample.e0_mem_fiber
  rw [fiberBot h] at hm
  exact Conjectures.Cuts.Refutea63b9703b11a217a31427206.Counterexample.e0_ne_zero
    (AddSubgroup.mem_bot.mp hm)

/-- The trivial phase group. -/
def trivialGroup : QGroup where
  carrier := {1}
  norm_eq_one' := by
    rintro q rfl
    simp
  isClosed' := isClosed_singleton
  one_mem' := rfl
  mul_mem' := by
    rintro p q rfl rfl
    simp
  inv_mem' := by
    rintro q rfl
    simp

/-- The core action without orbits. -/
def emptyAction : CoreAction target trivialGroup where
  Orbit _ _ := False

/-- A countably incomplete ultrafilter on a type of the required universe. -/
theorem exists_freeUl : ∃ H : Ultrafilter (ULift.{1} ℕ), FreeUl H := by
  let U : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
  refine ⟨U.map ULift.up, ⟨ULift.down, ?_⟩⟩
  change Filter.map ULift.down ((U.map ULift.up : Ultrafilter (ULift.{1} ℕ)) :
    Filter (ULift.{1} ℕ)) ≤ Filter.atTop
  rw [Ultrafilter.coe_map, Filter.map_map]
  change Filter.map id (U : Filter ℕ) ≤ Filter.atTop
  rw [Filter.map_id]
  exact Ultrafilter.of_le _

end Conjectures.Bsd.C12StageClash

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet in
open Conjectures.Bsd.P10P12Sig Conjectures.Bsd.C12StageClash in
theorem Conjectures.Cuts.Refutefc65dbc3f58eb0efb64122fe : ¬ (Conjectures.Bsd.P10P12Sig.C12Stage) := by
  intro h
  obtain ⟨U, hU⟩ := exists_freeUl
  have up : Sheet.UPTheory := Conjectures.Cuts.Refutefc65dbc3f58eb0efb64122fe.upTheory
  let L : Joint U target target :=
    ⟨constMap target.C target.C point, constMap target.G target.G 0,
      Classical.choice (up.exists_model U (fun _ => target.C))⟩
  let M : Joint U target target :=
    ⟨constMap target.C target.C 0, constMap target.G target.G 0,
      Classical.choice (up.exists_model U (fun _ => target.C))⟩
  let N : Joint (fubiniUl U (fun _ => U)) target target :=
    ⟨constMap target.C target.C 0, constMap target.G target.G 0,
      Classical.choice (up.exists_model _ (fun _ => target.C))⟩
  have hShift : @Shifted _ U target target targetLength L
      (constPP target.C target.C point) :=
    ⟨fun X => constCut_full point X, fun X hX => by
      change (constOb point X).full ≠ ⊥
      rw [constOb_of_ne hX]
      exact point_full_ne_bot⟩
  have hRig : @Rig _ U target target target targetLength trivialGroup
      (constMap target.C target.C point) L (constPP target.C target.C point)
      emptyAction :=
    ⟨fun A hA => by
      change (constOb point A).full ≠ ⊥
      rw [constOb_of_ne hA]
      exact point_full_ne_bot, hShift⟩
  have hFlat : @Flatten _ _ U U target target target targetLength targetLength
      L (constPP target.C target.C point) M (constPP target.C target.C 0)
      N (constPP target.C target.C 0) :=
    ⟨fun A => by
      change constOb (0 : target.C.Ob) (constOb point A) = constOb (0 : target.C.Ob) A
      rw [constOb_zero, constOb_zero],
     fun f => by
      change (constOb (0 : target.C.Ob) (constOb point f.src)).zero
          (constOb (0 : target.C.Ob) (constOb point f.tgt)) =
        (constOb (0 : target.C.Ob) f.src).zero (constOb (0 : target.C.Ob) f.tgt)
      rw [constOb_zero, constOb_zero, constOb_zero, constOb_zero],
     fun X => by
      change constCut (0 : target.C.Ob) (constCut point X) =
        constCut (0 : target.C.Ob) X
      rw [constCut_zero, constCut_zero]⟩
  let c : CalBase target 1 Unit trivialGroup :=
    { witness := fun _ => point
      nonzero := fun _ => point_full_ne_bot
      card_ge := by
        rw [Fintype.card_unit] }
  obtain ⟨S, hS⟩ := @C12Stage.align h up 1 Nat.one_pos trivialGroup
    target target target target targetLength targetLength
    (constMap target.C target.C point) emptyAction _ U hU
    L (constPP target.C target.C point) hRig Unit _ c _ U hU
    M (constPP target.C target.C 0) N (constPP target.C target.C 0) hFlat
  obtain ⟨X, hX⟩ := hS ⟨0, Nat.one_pos⟩
  apply S.nonzero ⟨0, Nat.one_pos⟩
  rw [← hX]
  change (constOb (0 : target.C.Ob) X).full = ⊥
  rw [constOb_zero]
  exact zeroFull
