import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC09C10.H08a_C09Sky

/-!
Faithful explicit signature export for `C10.Kit`, `C10.Room`, and `C09.Spine`
(part B of `C09.Spine`).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`C10/Qry/{Atom,Kit,Geo,Calib,Star}.lean`, `C10/Sweep/Defs.lean`,
`C10/Actual/{Room,RoomLaws,AtomLaw,Exit,RoomGood}.lean`, `C09/Spine.lean`.
-/
noncomputable section
namespace Conjectures.Bsd.RadcomMegaC09C10
open Filter Set Topology
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC10C13 Conjectures.Bsd.SeedC10C13b Conjectures.Bsd.SeedC10C13b.C10Q

namespace C10

namespace Sweep
abbrev Vol := ∀ {K : Type} [Fintype K], SeedC03.HMat K → ℝ
def path (c s : ℝ) : ℝ := 1 + s * (c - 1)
def rate (c s : ℝ) : ℝ := (c - 1) / path c s
def test {K : Type} [Finite K] (r c : ℝ) (b : SeedC03.QCol K) (D : SeedC03.HMat K) (s : ℝ) :
    SeedC03.HMat (K ⊕ Unit) :=
  C09.hmatAug (D - (s / path c s) • b.cov) ((path c s)⁻¹ • b) (rate c s - rate r s)
def bill (V : Vol) (a : ℕ) {K : Type} [Fintype K] (r c : ℝ)
    (b : SeedC03.QCol K) (D : SeedC03.HMat K) : ℝ :=
  ⨆ s : Set.Icc (0 : ℝ) 1, path c s ^ a * V (test r c b D s)
def peelMap {I J K : Type} (f : I → J) (q : J) : I ⊕ (K ⊕ Unit) → J ⊕ K :=
  Sum.elim (Sum.inl <| f ·) (Sum.elim Sum.inr fun _ => Sum.inl q)
def Peel {J K : Type} [Finite J] [Finite K] (D : SeedC03.HMat (J ⊕ K)) (q : J) (m c : ℝ)
    (b : SeedC03.QCol K) (C : SeedC03.HMat K) : Prop :=
  0 < c ∧ ∃ I : Type, ∃ _ : Fintype I, ∃ f : I ↪ J,
    (∀ j, j ∈ Set.range f ↔ j ≠ q) ∧ ∃ A B C₀,
      C09.hmatSelect (peelMap f q) D = C09.hmatBlock A B C₀ ∧
      A.PosDef ∧ m = A.det ∧ C09.hmatSchur A B C₀ = C09.hmatAug C b c
end Sweep

inductive PlugTo : Plug → Plug → Prop
  | anc : PlugTo .anc .anc
  | spr (w : NW → ℝ) {r r' : ℝ} : r' ≤ r → PlugTo (.spr w r) (.spr w r')
  | ind (w : NW → ℝ) {l r l' r' : ℝ} : l ≤ l' → r' ≤ r →
      PlugTo (.ind w l r) (.ind w l' r')

def IndPassive {I : Type} (v : Ind I) : Prop := v.ask = 0

structure Atom (I : Type) where
  spr : Pins I
  tint : spr.J ↪ Shade
  K : Type
  fin : Fintype K
  ind : K → Ind I
  ink : K ↪ ℕ
  bg : C09.Edges K C09.Packet

local instance atomFin (I : Type) (A : Atom I) : Fintype A.K := A.fin

def Atom.plusBg {I : Type} (A : Atom I) (E : C09.Edges A.K C09.Packet) : Atom I :=
  { A with bg := A.bg + E }

structure AtomEmb {I I' : Type} [Finite I] (f : I ↪ I') (A : Atom I) (B : Atom I') where
  spr : A.spr.J ↪ B.spr.J
  ind : A.K ↪ B.K
  cols : B.spr.mat * (SeedC03.QMat.select spr).adj =
    (SeedC03.QMat.select f).adj * A.spr.mat
  verts : ∀ k, B.ind (ind k) = (A.ind k).map f
  edges : ∀ k l, B.bg.toFun (ind k) (ind l) = A.bg.toFun k l

structure AtomEmb.Preserving {I I' : Type} [Finite I] {f : I ↪ I'} {A : Atom I} {B : Atom I'}
    (e : AtomEmb f A B) : Prop where
  tint : ∀ j, B.tint (e.spr j) = A.tint j
  ink : ∀ k, B.ink (e.ind k) = A.ink k

structure AtomEmb.Full {I I' : Type} [Finite I] {f : I ↪ I'} {A : Atom I} {B : Atom I'}
    (e : AtomEmb f A B) : Prop where
  spr : Function.Surjective e.spr
  ind : Function.Surjective e.ind

structure AtomSplit {I₁ I₂ I : Type} [Finite I₁] [Finite I₂]
    {A₁ : Atom I₁} {A₂ : Atom I₂} {A : Atom I} {f₁ : I₁ ↪ I} {f₂ : I₂ ↪ I}
    (e₁ : AtomEmb f₁ A₁ A) (e₂ : AtomEmb f₂ A₂ A) : Prop where
  disj_spr : Disjoint (Set.range e₁.spr) (Set.range e₂.spr)
  cover_spr (j) : j ∈ Set.range e₁.spr ∨ j ∈ Set.range e₂.spr
  disj_ind : Disjoint (Set.range e₁.ind) (Set.range e₂.ind)
  cover_ind (k) : k ∈ Set.range e₁.ind ∨ k ∈ Set.range e₂.ind
  bg_cross (k₁ k₂) : A.bg.toFun (e₁.ind k₁) (e₂.ind k₂) = 0

structure AtomGrow {I : Type} [Finite I] (A B : Atom I) (v : Ind I) (k : ℕ) where
  e : AtomEmb (.refl _) A B
  pos : B.K
  pres : e.Preserving
  spr : Function.Surjective e.spr
  ne (i) : e.ind i ≠ pos
  image (j) : j = pos ∨ j ∈ Set.range e.ind
  ind : B.ind pos = v
  ink : B.ink pos = k
  bg (j) : B.bg.toFun pos j = 0

structure Kit extends Fees where
  a : ℕ
  pos : 0 < a
  N : Sheet
  ab : N.Ab
  tensor : N.Tensor
  rectangle : N.Rectangle
  biexact : N.Biexact
  length : N.Length
  ranked : N.Ranked
  tag : N.Tag
  rk_mul (X Y : N.Ob) : (X * Y).rk = X.rk * Y.rk
  rk_one : (1 : N.Ob).rk = 1
  extra : ℕ ↪ ℝ
  plug : Hue → Plug → N.Ob
  retag (c d : Hue) (p : Plug) : N.Arr
  exit (c : Hue) (p p' : Plug) : N.Arr
  atom {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I) : N.Cut
  passive (tag tag' : ℕ) (b b' : ℝ) (p : C09.Packet) : N.Cut
  vol {J K : Type} [Fintype J] [Fintype K] (bg : C09.Edges K C09.Packet)
      (D : SeedC03.HMat (J ⊕ K)) : ℝ

local instance kitAb (s : Kit) : s.N.Ab := s.ab
local instance kitTensor (s : Kit) : s.N.Tensor := s.tensor
local instance kitRect (s : Kit) : s.N.Rectangle := s.rectangle
local instance kitBiexact (s : Kit) : s.N.Biexact := s.biexact
local instance kitLen (s : Kit) : s.N.Length := s.length
local instance kitRanked (s : Kit) : s.N.Ranked := s.ranked
local instance kitTag (s : Kit) : s.N.Tag := s.tag

/-- Lexicographic Fubini ultrafilter on `NW = ℕ × ℕ` (`C10/Qry/Signal.lean`). -/
def natUl : Ultrafilter ℕ := Ultrafilter.of atTop
def nwUl : Ultrafilter NW := natUl.bind fun n => natUl.map fun m => (n, m)

/-- Limit quaternion of a query signal (`C10/Qry/Signal.lean`). -/
def signalQ (σ : Signal) : Quaternion ℝ :=
  limUnder nwUl (fun x => (σ.val x).q)

/-- Frobenius trace `p + 1 - #E(𝔽_p)` for a short Weierstrass curve (`EC/Defs.lean:114`). -/
def curveTr (E : Curve) (p : Nat.Primes) : ℤ :=
  (p.val : ℤ) + 1 - (1 + Nat.card {xy : ZMod p.val × ZMod p.val //
    xy.2 ^ 2 = xy.1 ^ 3 + (E.a : ZMod p.val) * xy.1 + (E.b : ZMod p.val)} : ℤ)

namespace Kit
variable (s : Kit) {I : Type} [Fintype I]

def window (v : Ind I) (k : ℕ) (l r : ℝ) : s.N.Ob := s.plug (.ind k) (s.indPlug v l r)
def full (v : Ind I) (k : ℕ) : s.N.Ob := s.window v k 0 v.h
def project (v : Ind I) (k : ℕ) (l r : ℝ) : s.N.Arr :=
  s.exit (.ind k) (s.indPlug v 0 v.h) (s.indPlug v l r)
def pinWindows (P : Pins I) (t : P.J ↪ Shade) (r : P.J → ℝ) : s.N.Ob :=
  finTen Finset.univ fun j => s.plug (.spr (t j)) (s.sprPlug P j (r j))
def plate (P : Pins I) (t : P.J ↪ Shade) : s.N.Ob := s.pinWindows P t (fun _ => 1)
def tray (A : Atom I) : s.N.Ob := finTen Finset.univ fun k => s.full (A.ind k) (A.ink k)
def trayOn (A : Atom I) (S : Finset A.K) : s.N.Ob :=
  finTen S fun k => s.full (A.ind k) (A.ink k)
def panel (A : Atom I) : s.N.Ob := s.plate A.spr A.tint * s.tray A
def anc (t : I ↪ ℕ) : s.N.Ob := finTen Finset.univ fun i => s.plug (.anc (t i)) .anc
def board (t : I ↪ ℕ) (A : Atom I) : s.N.Ob := s.anc t * s.panel A

def offRange {I₁ I₂ : Type} [Fintype I₂] (f : I₁ ↪ I₂) : Finset I₂ := by
  classical exact Finset.univ.filter fun j => j ∉ Set.range f

def panelRest {I' : Type} [Fintype I'] {A : Atom I} {B : Atom I'} {f : I ↪ I'}
    (e : AtomEmb f A B) : s.N.Ob :=
  finTen (offRange e.spr) (fun j => s.plug (.spr (B.tint j)) (s.sprPlug B.spr j 1)) *
    trayOn s B (offRange e.ind)

def boardRest {I' : Type} [Fintype I'] {A : Atom I} {B : Atom I'} {f : I ↪ I'}
    (t' : I' ↪ ℕ) (e : AtomEmb f A B) : s.N.Ob :=
  finTen (offRange f) (fun i => s.plug (.anc (t' i)) .anc) * panelRest s e

def boardMap {I' : Type} [Fintype I'] {A : Atom I} {B : Atom I'} {f : I ↪ I'}
    (t : I ↪ ℕ) (t' : I' ↪ ℕ) (e : AtomEmb f A B) : s.N.Arr :=
  finTen Finset.univ (fun i => s.retag (.anc (t i)) (.anc (t' (f i))) .anc) *
    (finTen Finset.univ (fun j =>
      s.retag (.spr (A.tint j)) (.spr (B.tint (e.spr j))) (s.sprPlug A.spr j 1)) *
     finTen Finset.univ (fun k =>
      s.retag (.ind (A.ink k)) (.ind (B.ink (e.ind k))) (s.indPlug (A.ind k) 0 (A.ind k).h)))

def passivePanel (A : Atom I) (i j : A.K) (p : C09.Packet) : s.N.Cut := by
  classical
  exact (s.plate A.spr A.tint).full *
    (s.passive (A.ink i) (A.ink j) (A.ind i).b (A.ind j).b p *
      (trayOn s A (Finset.univ.filter fun k => k ≠ i ∧ k ≠ j)).full)

def trial [s.N.Complete] {ι : Type} (X Y : s.N.Ob) (v : Ind I) (k : ℕ)
    (C : s.N.Cut) (p : Pens ι s.N.Cut) (lo : ι → ℝ) : s.N.Cut :=
  meets ((X.id * (s.full v k).swap Y).map (C * Y.full))
    fun i => (X.id * Y.id * s.project v k (lo i) (lo i + p.w i)).comap
      (p.tgt i * (s.window v k (lo i) (lo i + p.w i)).full)

def indVol {K : Type} [Fintype K] (bg : C09.Edges K C09.Packet) (D : SeedC03.HMat K) : ℝ :=
  s.vol (J := Empty) bg (C09.hmatBlock (C09.hmatDiag (Empty.elim)) 0 D)

def bareVol : Sweep.Vol := fun D => indVol s 0 D

def Atom.eff (A : Atom I) (k : A.K) : ℝ := (A.ind k).b - A.bg.fee k
def Atom.raw (A : Atom I) (a : ℕ) : SeedC03.HMat ((I ⊕ A.spr.J) ⊕ A.K) :=
  C09.hmatBlock
    (C09.hmatBlock (C09.hmatDiag fun _ : I => (1 : ℝ)) A.spr.mat
      (C09.hmatDiag fun _ : A.spr.J => (1 : ℝ)))
    (C09.qmatVcat (C09.qmatOfFun fun i k => signalQ ((A.ind k).ask i)) 0)
    (C09.hmatDiag fun k => Atom.eff A k / a)

def exitInd (t : I ↪ ℕ) (A : Atom I) (k : A.K) (l r : ℝ) : s.N.Arr := by
  classical
  exact (s.anc t * s.plate A.spr A.tint).id *
    finTen Finset.univ (fun j =>
      if j = k then s.project (A.ind j) (A.ink j) l r
      else (s.full (A.ind j) (A.ink j)).id)

def exitSpr (t : I ↪ ℕ) (A : Atom I) (q : A.spr.J) (r : ℝ) : s.N.Arr := by
  classical
  exact (s.anc t).id *
    (finTen Finset.univ (fun j =>
      if j = q then s.exit (.spr (A.tint j)) (s.sprPlug A.spr j 1) (s.sprPlug A.spr j r)
      else (s.plug (.spr (A.tint j)) (s.sprPlug A.spr j 1)).id) *
     (s.tray A).id)

/-- Plug laws (`C10/Actual/AtomLaw.lean:136`). -/
class PlugLaw : Prop where
  plug_apart {c d : Hue} {p q : Plug} (h : c ≠ d) : (s.plug c p).Apart (s.plug d q)
  plug_apart_extra (c p) (Y : s.N.Ob) (k) : (s.plug c p).Apart (Y.tag (s.extra k))
  retag_on (c d p) : Arr.On (s.retag c d p) (s.plug c p) (s.plug d p)
  retag_self (c p) : s.retag c c p = (s.plug c p).id
  retag_comp (c d e p) : Arr.comp (s.retag d e p) (s.retag c d p) = s.retag c e p
  exit_on (c p q) : Arr.On (s.exit c p q) (s.plug c p) (s.plug c q)
  exit_self (c p) : s.exit c p p = (s.plug c p).id
  exit_epi (c) {p q : Plug} (h : PlugTo p q) : (s.exit c p q).Epi
  exit_comp (c) {p q u : Plug} (h : PlugTo p q) (h' : PlugTo q u) :
    Arr.comp (s.exit c q u) (s.exit c p q) = s.exit c p u
  retag_exit (c d p q) :
    Arr.comp (s.retag c d q) (s.exit c p q) = Arr.comp (s.exit d p q) (s.retag c d p)
  rk_plug_anc (c) : (s.plug c .anc).rk = 1
  rk_plug_spr_le (c w r) : (s.plug c (.spr w r)).rk ≤ 1
  rk_plug_spr (c) {w : NW → ℝ} {r : ℝ} (hw : 1 ≤ w) (hp : 0 < r) (hr : r ≤ 1) :
    (s.plug c (.spr w r)).rk = r ^ s.a
  rk_plug_ind_le (c w l r) : (s.plug c (.ind w l r)).rk ≤ max (r - l) 0
  rk_plug_ind (c) {w : NW → ℝ} {l r : ℝ} (hl : l ≤ r) (hw : ∀ x, r - l ≤ w x) :
    (s.plug c (.ind w l r)).rk = r - l

/-- Elementary atom laws (`C10/Actual/AtomLaw.lean:168`). -/
class AtomLaw : Prop extends PlugLaw s where
  atom_le {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I) :
    s.atom t A ≤ (s.board t A).full
  atom_free {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I)
      (hm : A.spr.mat = 0) (hi : ∀ k, (A.ind k).ask = 0) (hb : A.bg = 0) :
    s.atom t A = (s.board t A).full
  atom_emb {I I' : Type} [Fintype I] [Fintype I'] {A : Atom I} {B : Atom I'} {f : I ↪ I'}
      (t' : I' ↪ ℕ) {e : AtomEmb f A B} (he : e.Preserving) :
    s.atom t' B ≤ s.atom (f.trans t') A * (boardRest s t' e).full
  atom_iso {I I' : Type} [Fintype I] [Fintype I'] {A : Atom I} {B : Atom I'} {f : I ↪ I'}
      (t : I ↪ ℕ) (t' : I' ↪ ℕ) {e : AtomEmb f A B}
      (hf : Function.Surjective f) (he : e.Full) :
    s.atom t' B = (boardMap s t t' e).map (s.atom t A)
  atom_split {I₁ I₂ I : Type} [Fintype I₁] [Fintype I₂] [Fintype I]
      {A₁ : Atom I₁} {A₂ : Atom I₂} {A : Atom I} {f₁ : I₁ ↪ I} {f₂ : I₂ ↪ I}
      (t : I ↪ ℕ) {e₁ : AtomEmb f₁ A₁ A} {e₂ : AtomEmb f₂ A₂ A}
      (h : AtomSplit e₁ e₂) (h₁ : e₁.Preserving) (h₂ : e₂.Preserving) :
    s.atom t A = s.atom (f₁.trans t) A₁ * s.atom (f₂.trans t) A₂
  atom_passive {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I)
      {i j : A.K} (h : i ≠ j) (hi : IndPassive (A.ind i)) (hj : IndPassive (A.ind j))
      (hz : A.bg.toFun i j = 0) (p : C09.Packet) :
    s.atom t (A.plusBg (C09.Edges.single i j p)) =
      s.atom t A ⊓ (s.anc t).full * passivePanel s A i j p

/-- Raw matrix calibration (`C10/Qry/Calib.lean:22`). -/
class Calib : Prop where
  len_atom {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I) :
    len (s.atom t A) = s.vol A.bg (Atom.raw A s.a)
  len_ker_exitInd {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I) (k : A.K)
      {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ (A.ind k).h) :
    len (s.atom t A ⊓ (s.exitInd t A k l r).ker) =
      s.vol A.bg (Atom.raw A s.a - ((r - l) / s.a) • SeedC03.HMat.diagId {Sum.inr k})
  len_ker_exitSpr_le {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I)
      (q : A.spr.J) {r m c : ℝ} {b : SeedC03.QCol A.K} {C : SeedC03.HMat A.K}
      (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hbg : A.bg = 0)
      (peel : Sweep.Peel (Atom.raw A s.a) (Sum.inr q) m c b C) :
    len (s.atom t A ⊓ (s.exitSpr t A q r).ker) ≤
      m ^ s.a * Sweep.bill (bareVol s) s.a r c b C

end Kit

structure Room (W : SeedC03.Coh) [W.Core] (G : QGroup) (a : ℕ) where
  N : Sheet
  ab : N.Ab
  tensor : N.Tensor
  rectangle : N.Rectangle
  biexact : N.Biexact
  length : N.Length
  ranked : N.Ranked
  tag : N.Tag
  complete : N.Complete
  rk_mul (X Y : N.Ob) : (X * Y).rk = X.rk * Y.rk
  rk_one : (1 : N.Ob).rk = 1
  widen : N.Map W.C
  widen_total : widen.Total
  widen_pp : widen.PP
  widen_neutral (A : N.Ob) : W.Neutral (widen.ob A)
  widen_iff (A : W.C.Ob) : W.Neutral A → ∃ B : N.Ob, widen.ob B = A
  Φ : CoreAction W G
  sky : C09.Sky G a
  pos : 0 < a
  extra : ℕ ↪ ℝ
  fees : Fees
  toll : NW → Pulse → ℝ
  plug : NW → Hue → Plug → N.Ob
  retag : NW → Hue → Hue → Plug → N.Arr
  exit : NW → Hue → Plug → Plug → N.Arr
  atom {I : Type} [Fintype I] : NW → (I ↪ ℕ) → Atom I → N.Cut
  passive : NW → ℕ → ℕ → ℝ → ℝ → C09.Packet → N.Cut
  query {I : Type} [Fintype I] : NW → (I ↪ ℕ) → Atom I → (I → Pulse) → W.G.Cut

namespace Room
variable {W : SeedC03.Coh} [W.Core] {G : QGroup} {a : ℕ} (r : Room W G a)

local instance roomAb : r.N.Ab := r.ab
local instance roomTensor : r.N.Tensor := r.tensor
local instance roomRect : r.N.Rectangle := r.rectangle
local instance roomBiexact : r.N.Biexact := r.biexact
local instance roomLen : r.N.Length := r.length
local instance roomRanked : r.N.Ranked := r.ranked
local instance roomTag : r.N.Tag := r.tag
local instance roomComplete : r.N.Complete := r.complete
local instance roomWidenTotal : r.widen.Total := r.widen_total
local instance roomWidenPP : r.widen.PP := r.widen_pp

def νηOb (A : r.N.Ob) : W.G.Ob := W.η.ob (r.widen.ob A)
def νηArr (f : r.N.Arr) : W.G.Arr := W.η.arr (r.widen.arr f)
def νηCut (U : r.N.Cut) : W.G.Cut := W.η.cut (r.widen.cut U)

def due {I : Type} [Fintype I] (x : NW) (p : I → Pulse) : ℝ :=
  ∑ i, r.toll x (p i)

def kit (x : NW) : Kit where
  toFees := r.fees
  a := a
  pos := r.pos
  N := r.N
  ab := r.ab
  tensor := r.tensor
  rectangle := r.rectangle
  biexact := r.biexact
  length := r.length
  ranked := r.ranked
  tag := r.tag
  rk_mul := r.rk_mul
  rk_one := r.rk_one
  extra := r.extra
  plug := r.plug x
  retag := r.retag x
  exit := r.exit x
  atom := r.atom x
  passive := r.passive x
  vol := r.sky.spreadVol

structure LimitEnv where
  M : UP.Model nwUl (fun _ : NW => r.N)
  ab : M.D.Ab
  tensor : M.D.Tensor
  rectangle : M.D.Rectangle
  biexact : M.D.Biexact
  tag : M.D.Tag
  rk_mul (X Y : M.D.Ob) : (X * Y).rk = X.rk * Y.rk
  rk_one : (1 : M.D.Ob).rk = 1

def limit (E : r.LimitEnv) : Kit where
  toFees := r.fees
  a := a
  pos := r.pos
  N := E.M.D
  ab := E.ab
  tensor := E.tensor
  rectangle := E.rectangle
  biexact := E.biexact
  length := E.M.length
  ranked := E.M.ranked
  tag := E.tag
  rk_mul := E.rk_mul
  rk_one := E.rk_one
  extra := r.extra
  plug c p := E.M.data.ob (fun x => (r.kit x).plug c p)
  retag c d p := E.M.data.arr (fun x => (r.kit x).retag c d p)
  exit c p q := E.M.data.arr (fun x => (r.kit x).exit c p q)
  atom t A := E.M.data.cut (fun x => (r.kit x).atom t A)
  passive k l b b' p := E.M.data.cut (fun x => (r.kit x).passive k l b b' p)
  vol := r.sky.spreadVol

def pulseRt (p : Pulse) (z : Z G) : Pulse :=
  Pulse.make (z.g • p.q) (p.offset + z.t)

structure Fits {ι : Type} (lo w : ι → ℝ) (h : ℝ) : Prop where
  nonneg (i) : 0 ≤ lo i
  width (i) : 0 ≤ w i
  bound (i) : lo i + w i ≤ h

class Atoms : Prop where
  law (x) : (r.kit x).AtomLaw

class QueryLaw : Prop extends Atoms r where
  toll_nonneg (x p) : 0 ≤ r.toll x p
  toll_zero (x) : r.toll x 0 = 0
  toll_rt (x) (p : Pulse) (z : Z G) : r.toll x (pulseRt p z) = z.R * r.toll x p
  indFee_eq (σ x) : r.fees.indFee σ x = r.toll x (σ.val x)
  query_le {I : Type} [Fintype I] (x) (t : I ↪ ℕ) (A : Atom I) (p) :
    r.query x t A p ≤ r.νηCut ((r.kit x).atom t A)
  query_zero {I : Type} [Fintype I] (x) (t : I ↪ ℕ) (A : Atom I) :
    r.query x t A 0 = r.νηCut ((r.kit x).atom t A)
  query_code {I : Type} [Fintype I] (x) (t : I ↪ ℕ) (A : Atom I) (p) :
    r.Φ.Code (r.widen.ob ((r.kit x).board t A)) (r.query x t A p)
  query_tr {I : Type} [Fintype I] (x) (t : I ↪ ℕ) (A : Atom I) (p z) :
    r.Φ.tr (r.widen.ob ((r.kit x).board t A)) (r.query x t A p) z =
      r.query x t A (fun i => pulseRt (p i) z)
  query_emb {I I' : Type} [Fintype I] [Fintype I']
      {A : Atom I} {B : Atom I'} {f : I ↪ I'} (x) (t' : I' ↪ ℕ) (p)
      {e : AtomEmb f A B} (he : e.Preserving) :
    r.query x t' B p ≤
      r.query x (f.trans t') A (p ∘ f) * (r.νηOb (Kit.boardRest (r.kit x) t' e)).full
  query_iso {I I' : Type} [Fintype I] [Fintype I']
      {A : Atom I} {B : Atom I'} {f : I ↪ I'} (x) (t : I ↪ ℕ) (t' : I' ↪ ℕ) (p)
      {e : AtomEmb f A B} (hf : Function.Surjective f) (he : e.Full) :
    r.query x t' B p =
      (r.νηArr (Kit.boardMap (r.kit x) t t' e)).map (r.query x t A (p ∘ f))
  query_split {I₁ I₂ I : Type} [Fintype I₁] [Fintype I₂] [Fintype I]
      {A₁ : Atom I₁} {A₂ : Atom I₂} {A : Atom I} {f₁ : I₁ ↪ I} {f₂ : I₂ ↪ I}
      (x) (t : I ↪ ℕ) (p)
      {e₁ : AtomEmb f₁ A₁ A} {e₂ : AtomEmb f₂ A₂ A}
      (h : AtomSplit e₁ e₂) (h₁ : e₁.Preserving) (h₂ : e₂.Preserving) :
    r.query x t A p =
      r.query x (f₁.trans t) A₁ (p ∘ f₁) * r.query x (f₂.trans t) A₂ (p ∘ f₂)

def boardOb (x : NW) {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I) : r.N.Ob :=
  (r.kit x).board t A

class TrialLaw : Prop where
  query_pressure {ι I : Type} [Fintype ι] [Fintype I]
      (x) (t : I ↪ ℕ) {A B : Atom I} {v : Ind I} {k : ℕ} (g : AtomGrow A B v k)
      (q : I → Pulse) (hq : ∀ i, (v.ask i).val x = q i)
      (Y : r.N.Ob) (p : Pens ι r.N.Cut)
      (ht : ∀ i, p.tgt i ≤ (r.boardOb x t A * Y).full)
      {lo : ι → ℝ} (h : Fits lo p.w v.h) :
    ((W.D (r.widen.ob (r.boardOb x t A * Y))).restrict
        (· ≤ r.query x t A q * (r.νηOb Y).full)).P
        (p.map r.νηCut) (v.b + r.due x q) =
      letI : (r.kit x).N.Complete := r.complete
      len (Kit.trial (r.kit x) ((r.kit x).board t A) Y v k ((r.kit x).atom t B) p lo)

class Secants [UPTheory] : Prop where
  query_loss {I : Type} [Fintype I] (x) (t : I ↪ ℕ) (A : Atom I)
      (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ p : I → Pulse, (∀ i, ‖(p i).q‖ ≤ C) →
      (∀ i, p i ≠ 0 → K ≤ (p i).offset) →
      len ((r.kit x).atom t A) - len (r.query x t A p) < ε
  query_len (E : r.LimitEnv) {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I) (σ : I → Signal) :
    Tendsto (fun x => len (r.query x t A fun i => (σ i).val x))
      nwUl (𝓝 (E.M.length.eval ((r.limit E).atom t A)))
  query_secant (E : r.LimitEnv) {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I) (σ : I → Signal)
      (q : SeedC03.QCol I) (hq : ∀ i, q.toMatrix i () = signalQ (σ i))
      {s c : ℝ} (hs : 0 < s)
      (hc : c < -(((r.limit E).vol A.bg (Kit.Atom.raw A a +
        C09.hmatBlock (C09.hmatBlock (s • q.cov) 0 (C09.hmatDiag fun _ : A.spr.J => (0 : ℝ)))
          0 (C09.hmatDiag fun _ : A.K => (0 : ℝ))) -
        (r.limit E).vol A.bg (Kit.Atom.raw A a)) / s)) :
    ∀ᶠ x in (nwUl : Filter NW),
      let p := fun i => (σ i).val x
      let U := r.query x t A p
      c < W.deg (r.widen.ob ((r.kit x).board t A)) U + r.due x p * len U

class Good [UPTheory] : Prop extends QueryLaw r, TrialLaw r, Secants r where
  skyLaw : r.sky.MatrixLaw
  atomLaw (E : r.LimitEnv) : (r.limit E).AtomLaw
  calib (E : r.LimitEnv) : (r.limit E).Calib

end Room
end C10

namespace C09

/-- `C09.Spine` provider class (`C09/Spine.lean:13`). -/
class Spine [ev : SeedC04.EvalTheory] [UPTheory] : Prop where
  room {E : Curve} {a : ℕ} (ha : 0 < a) (hord : HasOrder E a)
      {W : SeedC03.Coh} [W.Here] [W.Dense] [W.Trimmed] [Coh.Monster W]
      [W.Scaled] [W.TorComplete]
      {P : SeedC04.GoodSet} {G : QGroup} (hG : G.Full)
      {R : Rotation (@SeedC03.Coh.evalBase ev W _ P) G}
      (htrace : R.Trace (C10.curveTr E))
      (hready : ∃ F : PhaseRF W P G, F.Ready R) :
    HasTapes (mkRotor ev R) ∧
    ∃ r : C10.Room W G a, r.Φ = (mkRotor ev R).action ∧ r.Good

end C09
end Conjectures.Bsd.RadcomMegaC09C10
