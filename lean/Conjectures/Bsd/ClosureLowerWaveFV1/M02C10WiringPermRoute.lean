import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC05Ext2
import Conjectures.Bsd.ClosureExportRadcomC10C13i
import Conjectures.Bsd.ClosureLowerWaveFV1.M01C09EnergySkyWeaver

/-!
Wave-F C10/Perm/Route pure signature-only reserve module (carrier 349).
Verbatim interface signatures for `C10/{Letter,Wiring,Actual/Service,Qry/Service,
Stage/Service,Var/Service,Site/Service,Slots/Service,PreRaw/Service,Assembly/Service}`
and `C05/Perm/Image` (`HasPerm.MapService` reused from `ClosureExportRadcomC05Ext2`,
zero `CatStackA` conflict).
Fully disjoint from Waves A/B/C/D (`p277`, `p293`, `p313`, `p317`) and Wave E (`p347`).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

open Filter Set Topology
open scoped BigOperators Classical Quaternion

namespace Conjectures.Bsd.LowerWaveFV1

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC07 (QGroup)
open Conjectures.Bsd.SeedC10C13b (HasPerm)

/-! ### C10.Letter: complement slots and slot powers (`C10/Letter`) -/

/-- Complement slots for an embedding `e : I ↪ K`. -/
def Rest {I K : Type*} (e : I ↪ K) := {k : K // k ∉ Set.range e}

namespace Rest

variable {I K : Type*} (e : I ↪ K)

instance [Fintype K] : Fintype (Rest e) :=
  inferInstanceAs (Fintype {k : K // k ∉ Set.range e})

def emb : Rest e ↪ K := Function.Embedding.subtype _

def split : I ⊕ Rest e ≃ K :=
  (Equiv.sumCongr (Equiv.ofInjective _ e.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range e))

end Rest

section Letter

open Finset

variable {C : Sheet} [C.Tensor] {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

/-- Ambient object on `I` slots with trailing coefficient `Y` (`C10/Letter`). -/
def letter (X : C.Ob) (I : Type*) [Fintype I] (Y : C.Ob) : C.Ob :=
  (univ.ten fun _ : I => X) * Y

/-- Contravariant slot relabeling with identity coefficient. -/
def letterRename (X : C.Ob) (e : I ≃ K) (Y : C.Ob) : C.Arr :=
  Ob.reTen (fun _ => X) e * Y.id

/-- Peel slots into two blocks with corresponding coefficients. -/
def letterPeel (X : C.Ob) (e : I ⊕ J ≃ K) (Y Z : C.Ob) : C.Arr :=
  Ob.splitTen (fun _ => X) e * (Y * Z).id

/-- Expose an embedded subword, keeping the full coefficient on that side. -/
def letterExtract (X : C.Ob) (e : I ↪ K) (Y : C.Ob) : C.Arr :=
  letterPeel X (Rest.split e) Y 1

/-- Coefficient arrow acting in an `I`-slot context. -/
def withCoeff (X : C.Ob) (I : Type*) [Fintype I] (f : C.Arr) : C.Arr :=
  (univ.ten fun _ : I => X).id * f

/-- Expected typing law for `letterRename` / `letterPeel` / `letterExtract` / `withCoeff`. -/
def LetterCoherenceSpec : Prop :=
  ∀ {C : Sheet} [C.Tensor] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (X : C.Ob) (Y Z : C.Ob) (e : I ≃ K) (e2 : I ⊕ J ≃ K) (emb : I ↪ K) (f : C.Arr),
    (letterRename X e Y).src = letter X K Y ∧
    (letterRename X e Y).tgt = letter X I Y ∧
    (letterPeel X e2 Y Z).src = letter X K (Y * Z) ∧
    (letterExtract X emb Y).src = letter X K Y ∧
    (withCoeff X I f).src = letter X I f.src ∧
    (withCoeff X I f).tgt = letter X I f.tgt

end Letter

/-! ### C10.Actual.Room and C10.Room.Service (`C10/Actual/Service`) -/

/-- Free ultrafilter predicate (`Cat/FreeUl`). -/
class FreeUl {ι : Type*} (U : Ultrafilter ι) : Prop where
  exists_tendsto : ∃ n : ι → ℕ, Tendsto n U atTop

/-- C10 Kit realization interface (`C10/Qry/Service`, `C10/Stage/Service`,
`C10/Var/Service`, `C10/Site/Service`, `C10/Assembly/Service`). -/
structure KitSpec where
  N : Sheet
  ab : N.Ab
  tensor : N.Tensor
  length : N.Length
  complete : N.Complete
  beta : ℝ
  beta_pos : 0 < beta
  Law : Prop
  CostLimit : Prop
  FirstVar : Prop
  PosReturn : Prop
  WingReturn : Prop
  WingLift : Prop
  Freeze : Prop
  Recovery : Prop
  EndpointLaw : Prop
  Var : Prop
  Calib : Prop
  OfSky : Prop
  HasSites : Prop
  Root : Type
  Slots : Type
  SlotEval : Root → Type
  SlotLaw : Slots → Prop
  SlotNatural : ∀ {r : Root}, SlotEval r → Slots → Prop
  SlotRunOK : ∀ {r : Root}, SlotEval r → Slots → Prop
  SlotGateway : Slots → Prop
  Request : ℝ → Prop

/-- C10 Room interface connecting C09 Weaver/Sky to C10 Kit (`C10/Actual/Service`). -/
structure RoomSpec (W : Coh) (G : QGroup) (a : ℕ) where
  good : Prop
  optimal : Prop
  seq : Prop
  limit : KitSpec
  sky : Sky G a
  skyData : Sky.MatrixData sky
  skyLaw : Sky.MatrixLaw sky skyData

/-- Public Task 5 target: `C10.Room.Service` + `C09.Spine` glue (`C10/Actual/Service`). -/
class RoomService : Prop where
  exists_room {W : Coh} [W.Core] {G : QGroup} (hG : G.Full)
      {a : ℕ} (L : WeaverSpec W G) (hm : L.masked)
      (S : Sky G a) (M : Sky.MatrixData S) [Sky.MatrixLaw S M]
      (hlink : WeaverLink L S) :
    ∃ r : RoomSpec W G a, r.sky = S ∧ r.good

/-! ### C10.Wiring service DAG (`C10/{Qry,Stage,Var,Site,Slots,PreRaw,Assembly}/Service`) -/

class QueryService : Prop where
  law {W : Coh} [W.Core] {G : QGroup} (hG : G.Full)
      {a : ℕ} (r : RoomSpec W G a) (hg : r.good) (ho : r.optimal) :
    r.limit.Law
  seq {W : Coh} [W.Core] {G : QGroup} (hG : G.Full)
      {a : ℕ} (r : RoomSpec W G a) (hg : r.good) (ho : r.optimal) :
    r.seq

class FirstVarService : Prop where
  out (s : KitSpec) : s.Law → s.FirstVar

class WingLiftService : Prop where
  out (s : KitSpec) : s.Law → s.WingReturn → s.WingLift

class ReturnService : Prop where
  pos (s : KitSpec) : s.Law → s.PosReturn
  wing (s : KitSpec) : s.Law → s.WingReturn

class FreezeService : Prop where
  out (s : KitSpec) : s.Law → s.FirstVar → s.Freeze

class RecoveryService : Prop where
  out (s : KitSpec) : s.Law → s.FirstVar → s.WingLift → s.Recovery

class EndpointService : Prop where
  out (s : KitSpec) : s.Law → s.CostLimit → s.EndpointLaw

class VarService : Prop where
  out (s : KitSpec) : s.Law → s.FirstVar → s.Recovery → s.Var

class SitesService : Prop where
  sites (s : KitSpec) :
    s.OfSky → s.Calib → s.Law → s.FirstVar → s.EndpointLaw → s.HasSites

/-- Combined Public Task 6 target: query, variation, return, recovery, endpoint, and site services. -/
def C10QueryVarSitesTheory : Prop :=
  QueryService ∧ FirstVarService ∧ WingLiftService ∧ ReturnService ∧
  FreezeService ∧ RecoveryService ∧ EndpointService ∧ VarService ∧ SitesService

/-- Slot, Gateway, and Assembly services (`C10/{Slots,PreRaw,Assembly}/Service`). -/
class SlotTheory : Prop where
  provides {W : Coh} [W.Core] {G : QGroup} (hG : G.Full)
      {a : ℕ} (r : RoomSpec W G a) (hg : r.good) (ho : r.optimal)
      (hlaw : r.limit.Law) (hcost : r.limit.CostLimit) (hrec : r.limit.Recovery) :
    ∀ root : r.limit.Root, ∃ (S : r.limit.Slots) (E : r.limit.SlotEval root),
      r.limit.SlotLaw S ∧ r.limit.SlotNatural E S ∧ r.limit.SlotRunOK E S

class GatewayService : Prop where
  gateway (s : KitSpec) (S : s.Slots) :
    s.SlotLaw S → s.SlotGateway S

class AssemblyService : Prop where
  request (s : KitSpec) :
    s.Law → s.FirstVar → s.Recovery → s.EndpointLaw → s.Var → s.HasSites →
    (∀ root : s.Root, ∃ (S : s.Slots) (E : s.SlotEval root),
      s.SlotLaw S ∧ s.SlotNatural E S ∧ s.SlotRunOK E S ∧ s.SlotGateway S) →
    ∀ {ε : ℝ}, 0 < ε → s.Request ε

/-- Combined Public Task 7 target: `SlotTheory`, `GatewayService`, `AssemblyService`, and `LetterCoherenceSpec`. -/
def C10SlotsGatewayAssemblyTheory : Prop :=
  SlotTheory ∧ GatewayService ∧ AssemblyService ∧ LetterCoherenceSpec

/-! ### C05.Perm.Image bridge (`CatStackA`-free reuse of `ClosureExportRadcomC05Ext2`) -/

/-- Exact signature check reusing canonical `SeedC10C13b.HasPerm.MapService` (`C05/Perm/Image`). -/
def PermMapTransportSpec : Prop :=
  SeedC10C13b.HasPerm.MapService →
    ∀ {C D : Sheet} [C.Ab] [C.Length] [C.Complete] [D.Ab] [D.Length] [D.Complete]
      (F : C.Map D) [F.Total] [F.PP] [F.LengthPreserving],
      HasPerm C → HasPerm D

/-- C10 Spine target (`C10/Spine`) parameterized over `KitSpec` and `HasPerm`. -/
def C10SpineTarget : Prop :=
  ∀ {W : Coh} [W.Core] {G : QGroup}, G.Full →
    ∀ {a : ℕ} (r : RoomSpec W G a), r.good → r.optimal →
      r.limit.CostLimit → r.limit.OfSky → r.limit.Calib →
      letI := r.limit.length
      letI := r.limit.complete
      HasPerm r.limit.N →
        ∀ {ε : ℝ}, 0 < ε → r.limit.Request ε

/-- Public Task 8 target: `HasPerm.MapService` transport + `C10.spine` wiring reduction. -/
def C10PermMapAndSpineTheory : Prop :=
  PermMapTransportSpec ∧
  (C10QueryVarSitesTheory → C10SlotsGatewayAssemblyTheory → C10SpineTarget)

/-- End-to-end Wave-F route combining C09 Stage + C10 Wiring + `HasPerm` transport. -/
def WaveFRouteToSpine : Prop :=
  C09StageSpec ∧ C10PermMapAndSpineTheory

end Conjectures.Bsd.LowerWaveFV1
