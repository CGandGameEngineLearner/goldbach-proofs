import Mathlib
import Conjectures.Bsd.ClosurePatchUpperBalletAirV4.NsaResidueV4
import Conjectures.Bsd.ClosureDotPort02.AssemblyRecipe
import Conjectures.Bsd.ClosureExportErUpperMegaA.M05SquareAndArchive
import Conjectures.Bsd.ClosureExportErUpperMegaA.M08Ballet

/-!
Faithful Ballet V4 interface fixing Audit Bugs 1, 2a, 2b, and 3:
- Bug 1 (`SpaceObjV2` lacked `nd_eq_zero`): `SpaceObjV4` enforces a true metric
  (`nd_eq_zero : ∀ f g, (nd f g).val = 0 → f = g`).
- Bug 2a (`Strip.clip : 0 ≤ C` in `M08Ballet.lean:27`): `StripV4` is literally
  `OAI.NumberTheory.RankCircuits.Assembly.Strip` from `ClosureDotPort02.AssemblyRecipe`
  (verbatim `clip : 0 < C`).
- Bug 2b (`SpaceObjV2.nudged` unconstrained + `∃ tick` in `RunMachineV2`):
  `SpaceObjV4.nudged` is defined verbatim from `OAI/Assembly/Nudge.lean:18`
  via `cut` and `subLe` (with order and `cut_antitone` laws from
  `OAI/Flags/Flag.lean:62`); `tickV4` is defined concretely from `kickV4` and
  `segFlag` (verbatim `OAI/Torque/Ballet/{Kick,Run}.lean`), removing `∃ tick`!
- Bug 3 (`Scale.res` in `M02NsaObjScale.lean:608`): uses `NsaResidueV4.resV4`.

Attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
No extra public theorems, lemmas, or typeclass instances are exported.
-/

noncomputable section

namespace Conjectures.Bsd.PatchUpperBalletAirV4.BalletV4

open Conjectures.Bsd.ErUpperMegaA.NSA
open Conjectures.Bsd.ErUpperMegaA.Growth
open Conjectures.Bsd.ErUpperMegaA.ScaleSeq
open Conjectures.Bsd.PatchUpperBalletAirV4.NSA

/-! ## Section 1: Verbatim `Recipe` and `Strip` (reusing `ClosureDotPort02.AssemblyRecipe`) -/

abbrev RecipeV4 := OAI.NumberTheory.RankCircuits.Assembly.Recipe
abbrev StripV4 := OAI.NumberTheory.RankCircuits.Assembly.Strip
abbrev DirV4 := Conjectures.Bsd.ErUpperMegaA.Ballet.Dir
abbrev CardV4 := Conjectures.Bsd.ErUpperMegaA.Ballet.Card

abbrev RunIdxV4 (d : RecipeV4) := Fin d.N
abbrev RegV4 (d : RecipeV4) := Option (RunIdxV4 d)

/-- Verbatim `Strip.δ` (OAI/Assembly/Paint.lean:22). -/
def deltaV4 (q : StripV4) (d : RecipeV4) : ℝ :=
  1 / ((d.N : ℝ) * Real.sqrt q.s)

/-- Verbatim `Strip.premium` (OAI/Assembly/Price.lean:36). -/
def premiumV4 (q : StripV4) (d : RecipeV4) : ℝ :=
  (d.N : ℝ) * q.amp / q.s * q.taxLog d

/-- Verbatim `Strip.store` (OAI/Assembly/Price.lean:33). -/
def storeV4 (q : StripV4) : ℝ :=
  q.b / Real.sqrt q.s

/-- Verbatim `Strip.loss` (OAI/Assembly/Price.lean:37). -/
def lossV4 (q : StripV4) (d : RecipeV4) : ℝ :=
  storeV4 q * (premiumV4 q d + (q.b / (d.N : ℝ) + q.tail + Real.sqrt d.η) / Real.sqrt q.s)

/-- Verbatim `Ballet.no` (OAI/Torque/Ballet/Seams.lean:48). -/
def noV4 {d : RecipeV4} : RegV4 d → ℕ
  | .none => 0
  | .some j => j.val + 1

/-- Verbatim `Ballet.budget` (OAI/Torque/Ballet/Seams.lean:53). -/
def budgetV4 {d : RecipeV4} (q : StripV4) : RegV4 d → ℝ
  | .none => (d.N : ℝ) * (8 * (1 + q.C) * deltaV4 q d)
  | .some _ => 8 * (1 + q.C) * deltaV4 q d

/-- Verbatim `Ballet.tempo` (OAI/Torque/Ballet/Seams.lean:106). -/
def tempoV4 (d : RecipeV4) (ε : HReal) : HReal :=
  ε / std (d.N : ℝ)

/-- Verbatim `Ballet.φ` (OAI/Torque/Ballet/Run.lean:27). -/
def phiV4 (d : RecipeV4) (k : ℕ) : ℝ :=
  if d.rank then (k : ℝ) else 0

/-- Verbatim `Ballet.room` (OAI/Torque/Ballet/Run.lean:30). -/
def roomV4 (d : RecipeV4) (q : StripV4) (K : ℝ) : ℝ :=
  K * deltaV4 q d * (1 + q.C + (d.N : ℝ) * q.tail)

/-! ## Section 2: True-metric `SpaceObjV4` with derived `nudged` (no unconstrained field) -/

/-- Space object with genuine metric (`nd_eq_zero`), ordered `subLe`,
antitone cuts, invertible isometric automorphism action, and nonempty zero box.
`nudged` is NOT a field — it is defined verbatim from `OAI/Assembly/Nudge.lean:18`. -/
structure SpaceObjV4 (G : Scale) (κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G) where
  Carrier : Conjectures.Bsd.ErUpperMegaA.NSA.Obj.{0}
  dim : G.R
  dim_nonneg : 0 ≤ dim
  volumeUnit : G.R
  mass : G.R
  Sub : Type
  Flag : Type
  Aut : Type
  cut : Flag → HReal → Sub
  subDim : Sub → G.R
  subLe : Sub → Sub → Prop
  subInf : Sub → Sub → Sub
  subTop : Sub
  subBot : Sub
  subDelta : Sub → Sub → G.R
  subLeak : Sub → Sub → G.R
  box : Flag → HReal → Prop
  nd : Flag → Flag → G.R
  npair : Flag → Flag → G.R
  ntail : Flag → Flag → G.R → G.R
  ntr : Flag → G.R
  fits : Flag → Scale → Prop
  scaleFlag : HReal → Flag → Flag
  addFlag : Flag → Flag → Flag
  segFlag : Flag → Flag → HReal → Flag
  moveAut : Aut → Flag → Flag
  autOne : Aut
  autMul : Aut → Aut → Aut
  autInv : Aut → Aut
  zeroFlag : Flag
  unitPt : Flag → G.R × G.R
  zero_box : ∀ c : HReal, 0 ≤ c → box zeroFlag c
  box_mono : ∀ f c d, c ≤ d → box f c → box f d
  nd_nonneg : ∀ f g, 0 ≤ (nd f g).val
  nd_self : ∀ f, (nd f f).val = 0
  nd_eq_zero : ∀ f g, (nd f g).val = 0 → f = g
  nd_symm : ∀ f g, (nd f g).val = (nd g f).val
  nd_triangle : ∀ f g h, (nd f h).val ≤ (nd f g).val + (nd g h).val
  moveAut_one : ∀ f, moveAut autOne f = f
  moveAut_mul : ∀ a b f, moveAut (autMul a b) f = moveAut a (moveAut b f)
  moveAut_inv_left : ∀ a f, moveAut (autInv a) (moveAut a f) = f
  moveAut_inv_right : ∀ a f, moveAut a (moveAut (autInv a) f) = f
  moveAut_nd : ∀ a f g, (nd (moveAut a f) (moveAut a g)).val = (nd f g).val
  addFlag_zero : ∀ f, addFlag f zeroFlag = f
  zero_addFlag : ∀ f, addFlag zeroFlag f = f
  addFlag_assoc : ∀ f g h, addFlag (addFlag f g) h = addFlag f (addFlag g h)
  scaleFlag_one : ∀ f, scaleFlag 1 f = f
  scaleFlag_zero : ∀ f, scaleFlag 0 f = zeroFlag
  segFlag_self : ∀ f t, segFlag f f t = f
  subDim_nonneg : ∀ U, 0 ≤ (subDim U).val
  subDim_bot : (subDim subBot).val = 0
  subLe_refl : ∀ U, subLe U U
  subLe_trans : ∀ U V W, subLe U V → subLe V W → subLe U W
  subLe_antisymm : ∀ U V, subLe U V → subLe V U → U = V
  subBot_le : ∀ U, subLe subBot U
  le_subTop : ∀ U, subLe U subTop
  cut_antitone : ∀ f s t, s ≤ t → subLe (cut f t) (cut f s)

/-- Verbatim `HX.Obj.Flag.Nudged` (OAI/NumberTheory/RankCircuits/Assembly/Nudge.lean:18).
Determined strictly by `V.cut` and `V.subLe` (never an unconstrained field). -/
def SpaceObjV4.nudged {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    (V : SpaceObjV4 G κ) (X Y : V.Flag) (k : HReal) : Prop :=
  (∀ t : HReal, V.subLe (V.cut X t) (V.cut Y (t - k))) ∧
  (∀ t : HReal, V.subLe (V.cut Y t) (V.cut X (t - k)))

def prodObjV4 {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    (V W : SpaceObjV4 G κ) : SpaceObjV4 G κ where
  Carrier := ProdObj V.Carrier W.Carrier
  dim := V.dim + W.dim
  dim_nonneg := add_nonneg V.dim_nonneg W.dim_nonneg
  volumeUnit := V.volumeUnit + W.volumeUnit
  mass := V.mass + W.mass
  Sub := V.Sub × W.Sub
  Flag := V.Flag × W.Flag
  Aut := V.Aut × W.Aut
  cut f u := (V.cut f.1 u, W.cut f.2 u)
  subDim s := V.subDim s.1 + W.subDim s.2
  subLe s t := V.subLe s.1 t.1 ∧ W.subLe s.2 t.2
  subInf s t := (V.subInf s.1 t.1, W.subInf s.2 t.2)
  subTop := (V.subTop, W.subTop)
  subBot := (V.subBot, W.subBot)
  subDelta s t := V.subDelta s.1 t.1 + W.subDelta s.2 t.2
  subLeak s t := V.subLeak s.1 t.1 + W.subLeak s.2 t.2
  box f c := V.box f.1 c ∧ W.box f.2 c
  nd f g := V.nd f.1 g.1 + W.nd f.2 g.2
  npair f g := V.npair f.1 g.1 + W.npair f.2 g.2
  ntail f g c := V.ntail f.1 g.1 c + W.ntail f.2 g.2 c
  ntr f := V.ntr f.1 + W.ntr f.2
  fits f s := V.fits f.1 s ∧ W.fits f.2 s
  scaleFlag c f := (V.scaleFlag c f.1, W.scaleFlag c f.2)
  addFlag f g := (V.addFlag f.1 g.1, W.addFlag f.2 g.2)
  segFlag f g t := (V.segFlag f.1 g.1 t, W.segFlag f.2 g.2 t)
  moveAut a f := (V.moveAut a.1 f.1, W.moveAut a.2 f.2)
  autOne := (V.autOne, W.autOne)
  autMul a b := (V.autMul a.1 b.1, W.autMul a.2 b.2)
  autInv a := (V.autInv a.1, W.autInv a.2)
  zeroFlag := (V.zeroFlag, W.zeroFlag)
  unitPt f := ((V.unitPt f.1).1 + (W.unitPt f.2).1, (V.unitPt f.1).2 + (W.unitPt f.2).2)
  zero_box c hc := ⟨V.zero_box c hc, W.zero_box c hc⟩
  box_mono f c d hcd hf := ⟨V.box_mono f.1 c d hcd hf.1, W.box_mono f.2 c d hcd hf.2⟩
  nd_nonneg f g := add_nonneg (V.nd_nonneg f.1 g.1) (W.nd_nonneg f.2 g.2)
  nd_self f := show (V.nd f.1 f.1).val + (W.nd f.2 f.2).val = 0 by
    rw [V.nd_self, W.nd_self, add_zero]
  nd_eq_zero f g h := by
    have hsum : (V.nd f.1 g.1).val + (W.nd f.2 g.2).val = 0 := h
    have h1 : (V.nd f.1 g.1).val = 0 := by linarith [V.nd_nonneg f.1 g.1, W.nd_nonneg f.2 g.2]
    have h2 : (W.nd f.2 g.2).val = 0 := by linarith [V.nd_nonneg f.1 g.1, W.nd_nonneg f.2 g.2]
    exact Prod.ext (V.nd_eq_zero f.1 g.1 h1) (W.nd_eq_zero f.2 g.2 h2)
  nd_symm f g := show (V.nd f.1 g.1).val + (W.nd f.2 g.2).val =
      (V.nd g.1 f.1).val + (W.nd g.2 f.2).val by rw [V.nd_symm, W.nd_symm]
  nd_triangle f g h := show (V.nd f.1 h.1).val + (W.nd f.2 h.2).val ≤
      ((V.nd f.1 g.1).val + (W.nd f.2 g.2).val) +
      ((V.nd g.1 h.1).val + (W.nd g.2 h.2).val) by
    linarith [V.nd_triangle f.1 g.1 h.1, W.nd_triangle f.2 g.2 h.2]
  moveAut_one f := Prod.ext (V.moveAut_one f.1) (W.moveAut_one f.2)
  moveAut_mul a b f := Prod.ext (V.moveAut_mul a.1 b.1 f.1) (W.moveAut_mul a.2 b.2 f.2)
  moveAut_inv_left a f := Prod.ext (V.moveAut_inv_left a.1 f.1) (W.moveAut_inv_left a.2 f.2)
  moveAut_inv_right a f := Prod.ext (V.moveAut_inv_right a.1 f.1) (W.moveAut_inv_right a.2 f.2)
  moveAut_nd a f g := show (V.nd (V.moveAut a.1 f.1) (V.moveAut a.1 g.1)).val +
      (W.nd (W.moveAut a.2 f.2) (W.moveAut a.2 g.2)).val =
      (V.nd f.1 g.1).val + (W.nd f.2 g.2).val by rw [V.moveAut_nd, W.moveAut_nd]
  addFlag_zero f := Prod.ext (V.addFlag_zero f.1) (W.addFlag_zero f.2)
  zero_addFlag f := Prod.ext (V.zero_addFlag f.1) (W.zero_addFlag f.2)
  addFlag_assoc f g h := Prod.ext (V.addFlag_assoc f.1 g.1 h.1) (W.addFlag_assoc f.2 g.2 h.2)
  scaleFlag_one f := Prod.ext (V.scaleFlag_one f.1) (W.scaleFlag_one f.2)
  scaleFlag_zero f := Prod.ext (V.scaleFlag_zero f.1) (W.scaleFlag_zero f.2)
  segFlag_self f t := Prod.ext (V.segFlag_self f.1 t) (W.segFlag_self f.2 t)
  subDim_nonneg U := add_nonneg (V.subDim_nonneg U.1) (W.subDim_nonneg U.2)
  subDim_bot := show (V.subDim V.subBot).val + (W.subDim W.subBot).val = 0 by
    rw [V.subDim_bot, W.subDim_bot, add_zero]
  subLe_refl U := ⟨V.subLe_refl U.1, W.subLe_refl U.2⟩
  subLe_trans U V' W' h1 h2 := ⟨V.subLe_trans U.1 V'.1 W'.1 h1.1 h2.1,
    W.subLe_trans U.2 V'.2 W'.2 h1.2 h2.2⟩
  subLe_antisymm U V' h1 h2 := Prod.ext (V.subLe_antisymm U.1 V'.1 h1.1 h2.1)
    (W.subLe_antisymm U.2 V'.2 h1.2 h2.2)
  subBot_le U := ⟨V.subBot_le U.1, W.subBot_le U.2⟩
  le_subTop U := ⟨V.le_subTop U.1, W.le_subTop U.2⟩
  cut_antitone f s t hst := ⟨V.cut_antitone f.1 s t hst, W.cut_antitone f.2 s t hst⟩

structure CurveV4 (G : Scale) (κC κH : Conjectures.Bsd.ErUpperMegaA.HX.Sig G) where
  RoofH : Scale
  RoofH_pos : 0 < RoofH.v
  pays : Conjectures.Bsd.ErUpperMegaA.NSA.Obj.{0}
  Bundle : SpaceObjV4 G κC → (Conjectures.Bsd.ErUpperMegaA.Square.HPrime → SpaceObjV4 G κH) → Type
  bundleHeight : ∀ {V V'}, Bundle V V' → V.Flag → G.R
  bundlePair : ∀ {V V'}, Bundle V V' → Bundle (prodObjV4 V V) V'
  bundleD : ∀ {V V'}, Bundle V V' → V.Sub → G.R
  bundleD_bot : ∀ {V V'} (b : Bundle V V'), (bundleD b V.subBot).val = 0
  bundleHeight_nonneg : ∀ {V V'} (b : Bundle V V') (f : V.Flag), 0 ≤ (bundleHeight b f).val
  bundleSpec : ∀ {V V'}, Bundle V V' → Conjectures.Bsd.ErUpperMegaA.Square.Swatch →
    Conjectures.Bsd.ErUpperMegaA.Square.HPrime → V.Sub → G.R → Prop
  bundleRefund : ∀ {V V'}, Bundle V V' → Conjectures.Bsd.ErUpperMegaA.Square.Swatch →
    Conjectures.Bsd.ErUpperMegaA.Square.HPrime → V.Sub → V.Sub → G.R
  graded : Prop
  compact : Prop

/-! ## Section 3: Verbatim `PlayV4`, concrete `kickV4`/`tickV4`, and `BalletV4` theorems -/

structure SpinV4 {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    (V : SpaceObjV4 G κ) where
  base : V.Flag
  run : (HNat → HReal) → V.Flag

structure PlayV4 {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    (d : RecipeV4) (q : StripV4) (ε : HReal) (V : SpaceObjV4 G κ) where
  P : V.Flag
  y : SpinV4 V
  x : SpinV4 V
  M : ℕ → V.Aut
  vote : ℕ → V.Flag
  sorted : ℕ → DirV4 → (prodObjV4 V V).Flag
  setting : ℕ → ℝ → DirV4 → (prodObjV4 V V).Flag → Prop
  shake : ℕ → ℝ → (prodObjV4 V V).Flag
  dip : ℕ → ℝ → ℝ → ℝ → (prodObjV4 V V).Flag
  rampAmt : RunIdxV4 d → ℝ
  dip_cancel : ∀ j s t h,
    (prodObjV4 V V).addFlag (dip j s t h) (dip j (-s) t h) = (prodObjV4 V V).zeroFlag

def feeV4 {G : Scale} {κC κH : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {C : CurveV4 G κC κH} {V : SpaceObjV4 G κC}
    {V' : Conjectures.Bsd.ErUpperMegaA.Square.HPrime → SpaceObjV4 G κH}
    (a : C.Bundle V V') (ε : HReal) (F : V.Flag) : HReal :=
  (C.bundleHeight a F).val / (resV4 G ε).val

def costV4 {G : Scale} {κC κH : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {C : CurveV4 G κC κH} {V : SpaceObjV4 G κC}
    {V' : Conjectures.Bsd.ErUpperMegaA.Square.HPrime → SpaceObjV4 G κH}
    (a : C.Bundle V V') (ε : HReal) (m : ℝ) (F U : V.Flag) : HReal :=
  feeV4 a ε F + (G.ofReal (m / 2)).val * (V.nd F U).val ^ 2

def SpanV4 {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    (V : SpaceObjV4 G κ) (X Y : V.Flag) (e : ℝ) : Prop :=
  (V.nd X Y).val ≤ std e

def PlayV4.Y {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : RecipeV4} {q : StripV4} {ε : HReal} {V : SpaceObjV4 G κ}
    (p : PlayV4 d q ε V) (u : HReal) : V.Flag :=
  p.y.run (fun _ => tempoV4 d ε * u)

def PlayV4.X {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : RecipeV4} {q : StripV4} {ε : HReal} {V : SpaceObjV4 G κ}
    (p : PlayV4 d q ε V) (u : HReal) : V.Flag :=
  p.x.run (fun _ => tempoV4 d ε * u)

def PlayV4.center {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : RecipeV4} {q : StripV4} {ε : HReal} {V : SpaceObjV4 G κ}
    (p : PlayV4 d q ε V) (r : RegV4 d) : V.Flag :=
  V.moveAut (p.M (noV4 r)) p.y.base

def PlayV4.ante {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : RecipeV4} {q : StripV4} {ε : HReal} {V : SpaceObjV4 G κ}
    (p : PlayV4 d q ε V) (r : RegV4 d) : V.Flag :=
  V.moveAut (p.M (noV4 r)) p.x.base

def PlayV4.post {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : RecipeV4} {q : StripV4} {ε : HReal} {V : SpaceObjV4 G κ}
    (p : PlayV4 d q ε V) : RegV4 d → V.Flag
  | .none => if d.rank then V.moveAut (p.M 0) (p.x.run (fun _ => ε)) else p.ante .none
  | .some j => p.ante (.some j)

def PlayV4.goal {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : RecipeV4} {q : StripV4} {ε : HReal} {V : SpaceObjV4 G κ}
    (p : PlayV4 d q ε V) (j : RunIdxV4 d) : V.Flag :=
  V.moveAut (p.M (noV4 (.some j))) (p.vote (noV4 (.some j)))

/-- Concrete verbatim `Play.kick` (OAI/Torque/Ballet/Kick.lean:41). -/
def PlayV4.kick {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : RecipeV4} {q : StripV4} {ε : HReal} {V : SpaceObjV4 G κ}
    (p : PlayV4 d q ε V) (j : ℕ) (W : (prodObjV4 V V).Flag)
    (s t h : ℝ) (X : (prodObjV4 V V).Flag) : (prodObjV4 V V).Flag :=
  let P := prodObjV4 V V
  let sc := std (deltaV4 q d * h)
  P.addFlag
    (P.addFlag
      (P.addFlag
        (P.addFlag X (P.scaleFlag sc (p.shake j s)))
        (p.dip j s t h))
      (P.scaleFlag sc W))
    (p.dip j (-s) t h)

/-- Concrete verbatim `Play.tick` (OAI/Torque/Ballet/Run.lean:51-53):
NO arbitrary existential `tick` operator! -/
def PlayV4.tick {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : RecipeV4} {q : StripV4} {ε : HReal} {V : SpaceObjV4 G κ}
    (p : PlayV4 d q ε V) (r : RunIdxV4 d) (W : (prodObjV4 V V).Flag)
    (t h : ℝ) (X : (prodObjV4 V V).Flag) : (prodObjV4 V V).Flag :=
  (prodObjV4 V V).segFlag
    (p.kick (r.val + 1) W 1 t h X)
    (p.kick (r.val + 1) W (-1) t h X)
    (std (1 / 2 : ℝ))

def openingV4 {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : RecipeV4} {q : StripV4} {ε : HReal} {V : SpaceObjV4 G κ}
    (p : PlayV4 d q ε V) (S : ℕ → V.Flag) (r : RunIdxV4 d) :
    (prodObjV4 V V).Flag :=
  (V.moveAut (p.M (r.val + 1)) (V.addFlag p.y.base (V.scaleFlag (std (p.rampAmt r)) p.P)),
    V.moveAut (p.M 0) (S r.val))

def endingV4 {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : RecipeV4} {q : StripV4} {ε : HReal} {V : SpaceObjV4 G κ}
    (p : PlayV4 d q ε V) (S : ℕ → V.Flag) (r : RunIdxV4 d) :
    (prodObjV4 V V).Flag :=
  (p.goal r, V.moveAut (p.M 0) (S (r.val + 1)))

structure PlayV4.Packs {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : RecipeV4} {q : StripV4} {ε : HReal} {V : SpaceObjV4 G κ}
    (p : PlayV4 d q ε V) (z : G.R) : Prop where
  box : V.box p.P (1 / 2)
  y_zero : p.y.run (fun _ => 0) = p.y.base
  x_zero : p.x.run (fun _ => 0) = p.x.base
  y_trace : ∀ u : HReal, Grow 2 u 1 → V.ntr (p.y.run (fun _ => u)) = V.ntr p.y.base
  x_trace : ∀ u : HReal, Grow 2 u 1 → V.ntr (p.x.run (fun _ => u)) = V.ntr p.x.base
  y_neutral : ∀ u : HReal, Grow 2 u 1 → Much 2 (V.npair p.P (p.y.run (fun _ => u))).val 1
  x_neutral : ∀ u : HReal, Grow 2 u 1 → Much 2 (V.npair p.P (p.x.run (fun _ => u))).val 1
  z_pos : 0 < z.val

structure PlayV4.Angle {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : RecipeV4} {q : StripV4} {ε : HReal} {V : SpaceObjV4 G κ}
    (p : PlayV4 d q ε V) (K : ℝ) : Prop where
  line : ∃ A : ℝ, 0 ≤ A ∧ A ≤ K ∧ ∀ u v : HReal, Grow 2 u 1 → Grow 2 v 1 →
    AlmostEq 2 (V.nd (p.Y u) (p.Y v)).val ((G.ofReal (A * deltaV4 q d)).val * (resV4 G |u - v|).val)
  tail : ∀ s c : ℝ, IsSign s → 0 < c →
    (V.ntail (p.Y (std s)) (p.Y 0) (G.ofReal (-(deltaV4 q d * c)))).val ≤
      std (deltaV4 q d * (K / (1 + c) ^ 2)) ∧
    (V.ntail (p.Y 0) (p.Y (std s)) (G.ofReal (-(deltaV4 q d * c)))).val ≤
      std (deltaV4 q d * (K / (1 + c) ^ 2))
  lipschitz : ∀ u v : HReal, Grow 2 u 1 → Grow 2 v 1 →
    AlmostLE 2 (V.nd (p.X u) (p.X v)).val ((G.ofReal (K * deltaV4 q d)).val * (resV4 G |u - v|).val)
  switch : ∀ j : ℕ, j < d.N →
    ((V.nd (p.Y j) (p.X (j + 1))).val ^ 2 - (V.nd (p.Y j) (p.X j)).val ^ 2) ≤
      std (K * (deltaV4 q d) ^ 2)

structure PlayV4.Gate {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : RecipeV4} {q : StripV4} {ε : HReal} {V : SpaceObjV4 G κ}
    (p : PlayV4 d q ε V) (j : ℕ) (R : (prodObjV4 V V).Flag) : Prop where
  box : (prodObjV4 V V).box R 4
  size : ∀ D : DirV4, AlmostLE 2 ((prodObjV4 V V).npair R R).val
    ((prodObjV4 V V).npair (p.sorted j D) (p.sorted j D)).val
  match_pair : ∀ (k : ℝ) (D : DirV4) (S T : (prodObjV4 V V).Flag),
    p.setting j k D S → p.setting j k D T →
    AlmostEq 2
      (((prodObjV4 V V).npair R S).val - ((prodObjV4 V V).npair R T).val)
      (((prodObjV4 V V).npair (p.sorted j D) S).val -
        ((prodObjV4 V V).npair (p.sorted j D) T).val)

structure PlayV4.Quota {G : Scale} {κC κH : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {C : CurveV4 G κC κH} {d : RecipeV4} {q : StripV4} {ε : HReal} {V : SpaceObjV4 G κC}
    {V' : Conjectures.Bsd.ErUpperMegaA.Square.HPrime → SpaceObjV4 G κH}
    (p : PlayV4 d q ε V) (a : C.Bundle V V') (K : ℝ) : Prop where
  gate : ∀ j : ℕ, 0 < j → j ≤ d.N →
    ∃ R : (prodObjV4 V V).Flag, p.Gate j R ∧
      feeV4 (C.bundlePair a) ε R ≤ std (K * premiumV4 q d)
  ramp : ∀ j : ℕ, 0 < j → j ≤ d.N →
    feeV4 a ε (V.moveAut (p.M j) p.P) ≤ std (K * premiumV4 q d)
  jitter : ∀ (j : ℕ) (s : ℝ), j ≤ d.N → IsSign s →
    feeV4 a ε (V.moveAut (p.M j) p.P) ≤ std (K * premiumV4 q d)

structure FloorV4 {G : Scale} {κC κH : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    (C : CurveV4 G κC κH) (V : SpaceObjV4 G κC) (ε : HReal) : Prop where
  pos : 0 < ε
  small : Grow 2 ε 1
  inv : C.RoofH.Mod ε⁻¹
  large : Scale.lt (QS 400000) G
  dim_pos : 0 < V.dim.val
  dim : AlmostLE (resV4 G C.RoofH.v).val V.dim.val 1
  inv_dim : AlmostLE (resV4 G C.RoofH.v).val 1 V.dim.val

structure FitV4 {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : RecipeV4} {q : StripV4} {ε : HReal} {V : SpaceObjV4 G κ}
    (p : PlayV4 d q ε V) (z : G.R) (K : ℝ) : Prop where
  small : Grow 2 ε 1
  large : Scale.lt (QS 400000) G
  wide : (resV4 G G.v⁻¹).val ≤ V.dim.val
  pack : p.Packs z
  angle : p.Angle K
  one : 1 ≤ K

/-- Verbatim `Play.Run` (OAI/Torque/Ballet/Run.lean:69-77) using concrete `p.tick`. -/
structure RunV4 {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : RecipeV4} {q : StripV4} {ε : HReal} {V : SpaceObjV4 G κ}
    (p : PlayV4 d q ε V) (K : ℝ) (S : ℕ → V.Flag) : Prop where
  zero : SpanV4 V (S 0) p.y.base 0
  approx : ∀ k : ℕ, k ≤ d.N →
    SpanV4 V (S k) (p.Y (std (phiV4 d k))) (20 * roomV4 d q K)
  approach : ∀ (r : RunIdxV4 d) (W : (prodObjV4 V V).Flag), p.Gate (r.val + 1) W →
    ∀ (reach : ℝ → (prodObjV4 V V).Flag → Prop),
    (∃ X, reach 0 X ∧ SpanV4 (prodObjV4 V V) X (openingV4 p S r) 0) →
    (∀ t u, t ≤ u → ∀ X, reach t X → reach u X) →
    (∀ t h, 0 ≤ t → 0 < h → t + h ≤ q.C →
      ∀ X, reach t X → reach (t + h) (p.tick r W t h X)) →
    ∀ e : ℝ, 0 < e →
    ∃ X, reach q.C X ∧ SpanV4 (prodObjV4 V V) X (endingV4 p S r) e

/-- Verbatim `Play.Perform` (OAI/Torque/Ballet/Seams.lean:77-84) using derived
`V.nudged` (OAI/Assembly/Nudge.lean:18). -/
def PlayV4.Perform {G : Scale} {κC κH : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {C : CurveV4 G κC κH} {d : RecipeV4} {q : StripV4} {ε : HReal} {V : SpaceObjV4 G κC}
    {V' : Conjectures.Bsd.ErUpperMegaA.Square.HPrime → SpaceObjV4 G κH}
    (p : PlayV4 d q ε V) (a : C.Bundle V V') (m K : ℝ) : Prop :=
  ∀ F : RegV4 d → V.Flag, (∀ r, V.fits (F r) C.RoofH) →
    (∀ r, Much 2 (V.nd (F r) (p.center r)).val 1) →
    ∃ T : RegV4 d → V.Flag,
      (∀ r, V.nudged (T r) (F r) (std (budgetV4 q r))) ∧
      (∀ j, Much 2 (V.nd (T (.some j)) (p.goal j)).val 1) ∧
      (∑ r : RegV4 d, (costV4 a ε m (T r) (p.post r) - costV4 a ε m (F r) (p.ante r))) ≤
        std (K * lossV4 q d)

/-- Verbatim `Ballet.Theorem` (OAI/Torque/Ballet/Seams.lean:199-216). -/
def BalletTheoremV4 : Prop :=
  ∀ m : ℝ, 0 < m → ∀ K : ℝ, 1 ≤ K → ∃ K' : ℝ, 1 ≤ K' ∧
    ∀ {G : Scale} {κC κH : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
      {C : CurveV4 G κC κH} {V : SpaceObjV4 G κC}
      {V' : Conjectures.Bsd.ErUpperMegaA.Square.HPrime → SpaceObjV4 G κH}
      {d : RecipeV4} {q : StripV4} {ε : HReal}
      (p : PlayV4 d q ε V) {z : G.R} (a : C.Bundle V V'),
      FloorV4 C V ε → p.Packs z → p.Angle K → p.Quota a K → p.Perform a m K'

/-- Verbatim `have_run` hypothesis of `Ballet.of_run` (OAI/Torque/Ballet/Chain.lean:92). -/
def BalletRunTheoremV4 : Prop :=
  ∀ {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : RecipeV4} {q : StripV4} {ε : HReal} {V : SpaceObjV4 G κ}
    (p : PlayV4 d q ε V) {z : G.R} {K : ℝ},
    FitV4 p z K → ∃ S : ℕ → V.Flag, RunV4 p K S

/-- Verbatim `Ballet.of_run` (OAI/Torque/Ballet/Chain.lean:92): no broken
`∃ tick` `RunMachine` hypothesis. -/
def BalletPerformanceOfRunV4 : Prop :=
  BalletRunTheoremV4 → BalletTheoremV4

end Conjectures.Bsd.PatchUpperBalletAirV4.BalletV4
