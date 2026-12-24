import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC14C15a
import Conjectures.Bsd.ClosureExportRadcomBook2Keep

/-!
Faithful signature-only mirror of the dual sheet category and dual cut API
(sources: Cat/Back/Defs.lean and C14/Back/Defs.lean,
openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.MegaC14C15.Sheet

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

/-- Data of the strict mirror on a sheet category. -/
structure Mirror (C : Sheet) where
  cat : Sheet
  ob : C.Ob ≃ cat.Ob
  arr : C.Arr ≃ cat.Arr
  perp : C.Ob → C.Cut → cat.Cut
  orth : C.Ob → cat.Cut → C.Cut

variable {C : Sheet}

/-- Core laws of the strict mirror. -/
structure Mirror.Laws (m : Mirror C) : Prop where
  arr_on (f) : Arr.On (m.arr f) (m.ob f.tgt) (m.ob f.src)
  ob_zero : m.ob 0 = 0
  ob_plus (X Y) : m.ob (Ob.plus X Y) = Ob.plus (m.ob X) (m.ob Y)
  arr_id (X) : m.arr X.id = (m.ob X).id
  arr_comp {f g : C.Arr} : f.tgt = g.src → m.arr (Arr.comp g f) = Arr.comp (m.arr f) (m.arr g)
  arr_add {f g : C.Arr} : f.Par g → m.arr (f + g) = m.arr f + m.arr g
  arr_fst (X Y) : m.arr (Ob.fst X Y) = Ob.inl (m.ob X) (m.ob Y)
  arr_snd (X Y) : m.arr (Ob.snd X Y) = Ob.inr (m.ob X) (m.ob Y)
  perp_le (X U) : m.perp X U ≤ (m.ob X).full
  orth_le (X V) : m.orth X V ≤ X.full
  perp_orth (X V) : m.perp X (m.orth X V) = V ⊓ (m.ob X).full
  orth_perp (X U) : m.orth X (m.perp X U) = U ⊓ X.full
  perp_anti (X) : Antitone (m.perp X)
  orth_anti (X) : Antitone (m.orth X)
  perp_comap (f : C.Arr) {U} : U ≤ f.tgt.full →
    m.perp f.src (f.comap U) = (m.arr f).map (m.perp f.tgt U)

/-- Existence of a strict mirror with laws. -/
class MirrorExists : Prop where
  mirror (C : Sheet) : ∃ m : Mirror C, m.Laws

/-- Package bundling a mirror together with dual category structure instances. -/
structure BackKit (C : Sheet) extends Mirror C where
  ab [C.Ab] : cat.Ab
  tens [C.Tensor] : cat.Tensor
  rect [C.Tensor] [C.Ab] [C.Biexact] [C.Rectangle] :
    letI := tens
    cat.Rectangle
  bi [C.Tensor] [C.Biexact] :
    letI := tens
    cat.Biexact
  charge : C.Charge → cat.Charge
  length [C.Length] : cat.Length
  ranked [C.Length] [C.Ranked] :
    letI := length
    cat.Ranked
  complete [C.Length] [C.Complete] :
    letI := length
    cat.Complete
  prod [C.Tensor] [C.Ab] [C.Biexact] [C.Rectangle] [C.Length] [C.ProductLength] :
    letI := tens
    letI := rect
    letI := length
    cat.ProductLength

namespace BackKit

/-- Compatibility laws for a mirror package. -/
structure Laws (k : BackKit C) : Prop extends k.toMirror.Laws where
  arr_incl [C.Ab] (X U) :
    letI := k.ab
    k.arr (X.incl U) = (k.ob X).proj (k.perp X U)
  arr_proj [C.Ab] (X U) :
    letI := k.ab
    k.arr (X.proj U) = (k.ob X).incl (k.perp X U)
  ob_one [C.Tensor] :
    letI := k.tens
    k.ob 1 = 1
  ob_mul [C.Tensor] (X Y) :
    letI := k.tens
    k.ob (X * Y) = k.ob X * k.ob Y
  arr_mul [C.Tensor] (f g) :
    letI := k.tens
    k.arr (f * g) = k.arr f * k.arr g
  arr_swap [C.Tensor] (X Y) :
    letI := k.tens
    k.arr (Ob.swap X Y) = Ob.swap (k.ob Y) (k.ob X)
  charge_perp (q : C.Charge) {X U} : U ≤ X.full →
    k.charge q (k.perp X U) = q.obj X - q U
  len_perp [C.Length] {X U} : U ≤ X.full →
    letI := k.length
    len (k.perp X U) = X.rk - len U

/-- Classical choice of a mirror package satisfying laws whenever one exists. -/
def pick (C : Sheet) : {k : BackKit C // (∃ k' : BackKit C, k'.Laws) → k.Laws} := by
  classical
  by_cases h : ∃ k : BackKit C, k.Laws
  · exact ⟨h.choose, fun _ => h.choose_spec⟩
  · exact ⟨{
      cat := C
      ob := Equiv.refl _
      arr := Equiv.refl _
      perp := fun _ => id
      orth := fun _ => id
      ab := inferInstance
      tens := inferInstance
      rect := inferInstance
      bi := inferInstance
      charge := id
      length := inferInstance
      ranked := inferInstance
      complete := inferInstance
      prod := inferInstance
    }, fun e => (h e).elim⟩

end BackKit

def backKit (C : Sheet) : BackKit C := (BackKit.pick C).val

/-- Service asserting that every sheet carries a lawful dual category. -/
class BackAPI : Prop where
  laws (C : Sheet) : (backKit C).Laws

def Back (C : Sheet) : Sheet := (backKit C).cat

instance backAb [C.Ab] : (Back C).Ab := (backKit C).ab
instance backTensor [C.Tensor] : (Back C).Tensor := (backKit C).tens
instance backRect [C.Tensor] [C.Ab] [C.Biexact] [C.Rectangle] : (Back C).Rectangle := (backKit C).rect
instance backBiexact [C.Tensor] [C.Biexact] : (Back C).Biexact := (backKit C).bi
instance backLength [C.Length] : (Back C).Length := (backKit C).length
instance backRanked [C.Length] [C.Ranked] : (Back C).Ranked := (backKit C).ranked
instance backComplete [C.Length] [C.Complete] : (Back C).Complete := (backKit C).complete
instance backProd [C.Tensor] [C.Ab] [C.Biexact] [C.Rectangle] [C.Length] [C.ProductLength] :
    (Back C).ProductLength := (backKit C).prod

def obBack (X : C.Ob) : (Back C).Ob := (backKit C).ob X
def obFront (Y : (Back C).Ob) : C.Ob := (backKit C).ob.symm Y
def arrBack (f : C.Arr) : (Back C).Arr := (backKit C).arr f
def arrFront (g : (Back C).Arr) : C.Arr := (backKit C).arr.symm g

def obPerp (X : C.Ob) (U : C.Cut) : (Back C).Cut := (backKit C).perp X U
def obOrth (X : C.Ob) (V : (Back C).Cut) : C.Cut := (backKit C).orth X V
def chargeBack (q : C.Charge) : (Back C).Charge := (backKit C).charge q

/-- Typed dual rectangle via intersection of cylinders. -/
def obRmul [C.Tensor] [C.Rectangle] (X Y : C.Ob) (U V : (Back C).Cut) : (Back C).Cut :=
  obPerp (X * Y) (obOrth X U * Y.full ⊔ X.full * obOrth Y V)

/-- Dual rectangle on back cuts. -/
def cutRmul [C.Tensor] [C.Rectangle] (U V : (Back C).Cut) : (Back C).Cut :=
  Cut.extend (fun X u => Cut.extend (fun Y v => obRmul (obFront X) (obFront Y) u v) V) U

end Conjectures.Bsd.MegaC14C15.Sheet

namespace Conjectures.Bsd.MegaC14C15.Coh

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.MegaC14C15.Sheet

variable (W : Coh)

/-- Generic dual host. -/
def H (A : W.C.Ob) : (Back W.G).Ob := obBack (W.η.ob A)

/-- Generic arrow of a dual coherent arrow. -/
def Harr (f : (Back W.C).Arr) : (Back W.G).Arr := arrBack (W.η.arr (arrFront f))

/-- Length charge on dual torsion cuts. -/
def bmass : (Back W.C).Charge := chargeBack W.charge

/-- A dual cut inside the generic fiber of a bundle. -/
structure BHost (A : W.C.Ob) (X : (Back W.G).Cut) : Prop where
  bundle : W.Bundle A
  le : X ≤ (H W A).full

/-- A rational dual cut in a bundle. -/
structure Regular (A : W.C.Ob) (X : (Back W.G).Cut) : Prop extends BHost W A X where
  reg : W.Reg A (obOrth (W.η.ob A) X)

/-- Dual cost: degree of the associated primal quotient. -/
def cost (A : W.C.Ob) (X : (Back W.G).Cut) : ℝ :=
  W.d A - W.deg A (obOrth (W.η.ob A) X)

/-- A neutral cut in a neutral bundle. -/
structure Free (A : W.C.Ob) (X : (Back W.G).Cut) : Prop extends Regular W A X where
  neutral : W.Neutral A
  zero_cost : cost W A X = 0

/-- Nonzero neutral bundle. -/
structure Register (A : W.C.Ob) : Prop where
  neutral : W.Neutral A
  pos : 0 < W.r A

/-- Dual saturated subobject (primal quotient). -/
def bpre (A : W.C.Ob) (X : (Back W.G).Cut) : W.C.Ob :=
  W.post A (obOrth (W.η.ob A) X)

def binc (A : W.C.Ob) (X : (Back W.G).Cut) : (Back W.C).Arr :=
  arrBack (W.proj A (obOrth (W.η.ob A) X))

def bpost (A : W.C.Ob) (X : (Back W.G).Cut) : W.C.Ob :=
  W.pre A (obOrth (W.η.ob A) X)

def bproj (A : W.C.Ob) (X : (Back W.G).Cut) : (Back W.C).Arr :=
  arrBack (W.inc A (obOrth (W.η.ob A) X))

namespace Place

variable {W} (v : W.Place)

/-- Normalized place with extended specialization. -/
structure Normal : Prop extends v.Extended where
  one : v.weight = 1

/-- Dual interval object. -/
def bred (h : ℝ) (A : W.C.Ob) : (Back W.C).Ob :=
  obBack (v.red h A)

def bredArr (h : ℝ) (f : (Back W.C).Arr) : (Back W.C).Arr :=
  arrBack (v.redArr h (arrFront f))

/-- Specialization of a dual cut. -/
def bar (h : ℝ) (A : W.C.Ob) (X : (Back W.G).Cut) : (Back W.C).Cut :=
  obPerp (v.red h A) (v.spec h A (obOrth (W.η.ob A) X))

/-- Modification with a dual cut target. -/
def toward (h : ℝ) (A : W.C.Ob) (U : (Back W.C).Cut) : W.C.Ob :=
  v.shift h (v.modif h A (obOrth (v.red h A) U))

/-- Line shift in dual growing direction. -/
def bline (s : ℝ) : (Back W.C).Ob := obBack (v.line (-s))

/-- Include an initial interval of duration s. -/
def paste (s h : ℝ) (A : W.C.Ob) : (Back W.C).Arr :=
  arrBack (v.down h s A)

/-- Remove an initial interval of duration s. -/
def tail (s h : ℝ) (A : W.C.Ob) : (Back W.C).Arr :=
  arrBack (v.up (h - s) h A)

/-- Intersection on initial-duration interval via paste preimage. -/
def frontPart (s h : ℝ) (A : W.C.Ob) (U : (Back W.C).Cut) : (Back W.C).Cut :=
  (paste v s h A).comap U

/-- Image on suffix-duration interval removing the line shift. -/
def tailPart (s h : ℝ) (A : W.C.Ob) (U : (Back W.C).Cut) : (Back W.C).Cut :=
  cutRmul (bline v (-s)).full ((tail v s h A).map U)

/-- Lift suffix cut allowing the whole initial interval. -/
def tailPre (s h : ℝ) (A : W.C.Ob) (V : (Back W.C).Cut) : (Back W.C).Cut :=
  (tail v s h A).comap (cutRmul (bline v s).full V)

end Place

end Conjectures.Bsd.MegaC14C15.Coh
