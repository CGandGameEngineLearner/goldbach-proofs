import Mathlib
import Conjectures.Bsd.ClosureShaFlatsIndstepV1
import Conjectures.Bsd.ShaAvInitP269StarEuclidean.Compression
import Conjectures.Bsd.ShaAvInitP269StarEuclidean.Encoding

section
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/HeckeWeil/Flats/Press/Cache.
Modified for the frozen system with explicit cost and growth estimates.
https://www.apache.org/licenses/LICENSE-2.0 -/
open scoped Classical
open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.UpperFlatsV1
open Conjectures.Bsd.ShaFlatsIndstepV1



section
noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Circuit
namespace Turn

variable {c : Scale} {f : Format c} (t : Turn f)

abbrev Map := Layout t.g t.k f.D × (Bool → Routes t.g t.k f.D t.D)

abbrev Pack := t.Map × (Vec t.k → f.Code)

abbrev Cache := t.Pack × t.Ticket

abbrev Tray := Bool × (t.g.C → t.g.S × t.Cache)

abbrev Payload := t.Tray × Digit c

def map (p : t.Pat) (b : t.Boxes) : t.Map :=
  (p.layout b, fun m => (p.plan m).routes b)

def tray (p : t.Pat) (m : Bool) (data : t.Box → t.Cache) (w : t.Cell) : t.Tray :=
  (m, fun a =>
    let r := (p.plan m).pullNode (w, a)
    (r.2, data r.1))

variable {t : Turn f}

def tile (s : Stock f) (v : t.Pack) : Tile t.g t.k f.D f.J :=
  ⟨v.1.1, s.decode ∘ v.2⟩

def node (P : t.Protocol) (s : Stock f) (m : Bool) (v : t.g.S × t.Cache) :
    Node t.g t.k f.D t.D f.J :=
  let a := tile s v.2.1
  ⟨a, (P.seller a).sheet v.2.2, v.2.1.1.2 m, v.1⟩

def gate (P : t.Protocol) (s : Stock f) (v : t.Payload) : Gate t.D t.Slots :=
  let b : Batch t.g t.k f.D t.D f.J := ⟨node P s v.1.1 ∘ v.1.2⟩
  b.gate.digit v.2

structure Memory (P : t.Protocol) (s : Stock f) where
  n : ℕ
  room : n + 3 ≤ c.p
  box : Placement c t.Boxes
  box_at : box.start = floorAt c n
  cell : Stock t.next
  cell_at : cell.p.start = floorAt c (n + 1)
  save : t.Cache ↪ Word c
  write : t.Payload ↪ Word c
  law (v) : cell.gate (write v) = gate P s v

variable (t : Turn f)

lemma boxesCard : Nat.card t.Boxes ≤ c.E / c.H * c.p ^ 3 := by
  rw [show Nat.card t.Boxes = Nat.card f.B * Nat.card t.g.R.ty from Nat.card_prod _ _]
  exact ((Toll.power (baseSpace f)).mul (t.branches.of t.copies)).asPower

lemma cellsCard : Nat.card t.Cells ≤ c.E / c.H * c.p ^ 3 := by
  rw [show Nat.card t.Cells = Nat.card f.B * Nat.card t.g.L.ty from Nat.card_prod _ _]
  exact ((Toll.power (baseSpace f)).mul (t.branches.of t.hosts)).asPower

lemma bitBound : Poly c 2 (Nat.clog 2 (cap c)) := by
  unfold cap
  rw [shield_eq]
  exact ((Poly.le (c := c) (le_refl c.p)).log.pow (Poly.num c (by decide : 2040 ≤ 1000000000000000000))).cl

lemma costLabel : Poly c 1 (width t.g.S.ty) := by
  rw [Circuit.width_alpha]
  exact (t.branches.of t.sites).sizeBound

lemma mapWidth : Poly c 9 (width t.Map) := by
  change Poly c _ (width (Layout t.g t.k f.D × (Bool → Routes t.g t.k f.D t.D)))
  rw [width_prod,width_fun,show Nat.card Bool = 2 by simp]
  exact t.layoutBound.add ((Poly.num c (x:=2) (by decide)).mul t.routesBound)

set_option synthInstance.maxSize 2048 in
lemma ticketWidth : Poly c 7 (width t.Ticket) := by
  change Poly c _ (width ((t.g.A → Fin (cap c+1)) × Signed (cap c) × Fin (cap c+1) × Fin (cap c+1)))
  rw [width_prod,width_prod,width_prod,width_fun,width_fin]
  have q := SizeLog.ofCl (bitBound (c:=c))
  have u := q.more.cl
  exact (((t.branches.of t.edges).mul u).add
    ((Caps.signed_width c q).add (u.add u))).up (by decide)

lemma cacheFee : width t.Cache ≤ 3*t.τ*f.codeBits := by
  change width ((t.Map × (Vec t.k → Bits f.codeBits)) × t.Ticket) ≤ _
  rw [width_prod,width_prod,width_fun,width_bits,card_vector]
  have b : 1 ≤ t.τ := by have := t.ample;rw [shield_eq] at this;omega
  have a : c.p^20 ≤ t.τ*f.codeBits :=
    le_trans (Nat.le_mul_of_pos_left _ f.started) (Nat.le_mul_of_pos_left _ b)
  have u := (t.mapWidth.limit (v:=20) (by decide)).trans a
  have v := (t.ticketWidth.limit (v:=20) (by decide)).trans a
  have z := Nat.mul_le_mul_right f.codeBits t.pack
  rw [Nat.mul_assoc];omega

lemma cacheSmall : width t.Cache ≤ word c := by
  have a := (Poly.num c (x:=3) (by decide)).mul t.branches
  have b := (Poly.le f.early).mul (Poly.unit c 20)
  exact t.cacheFee.trans ((a.mul b).shielded (by decide))

set_option synthInstance.maxSize 2048 in
lemma payloadSize : width t.Payload ≤ t.next.codeBits := by
  change width ((Bool × (t.g.C → t.g.S × t.Cache)) × Fin (cap c)) ≤ _
  rw [width_prod,width_prod,width_fun,width_prod,width_bool,width_fin]
  have big : 1000000 ≤ t.τ := by simpa only [shield_eq] using t.ample
  have a : c.p ^ 20 ≤ f.codeBits := Nat.le_mul_of_pos_left _ f.started
  have e := (t.costLabel.limit (v:=20) (by decide)).trans a
  have q := ((bitBound (c:=c)).limit (v:=20) (by decide)).trans a
  have one : 1 ≤ f.codeBits := le_trans (Nat.one_le_pow _ _ (Poly.pos c)) a
  have step : f.codeBits ≤ t.τ*f.codeBits := Nat.le_mul_of_pos_left _ (by omega)
  have u : width t.g.S.ty + width t.Cache ≤ 4 * (t.τ * f.codeBits) := by
    have h := t.cacheFee
    rw [Nat.mul_assoc] at h;omega
  have l := Nat.mul_le_mul t.seats u
  have step' : t.τ * f.codeBits ≤ t.τ^2*f.codeBits :=
    Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
  rw [show t.τ * (4 * (t.τ * f.codeBits)) = 4 * (t.τ^2*f.codeBits) by ring] at l
  have w : 6 * t.τ ^ 2 ≤ t.τ ^ shield 100 := by
    rw [shield_eq]
    apply le_trans (Nat.mul_le_mul_right _ (show 6 ≤ t.τ by omega))
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by decide)
  rw [show t.next.codeBits = t.next.progress * c.p ^ 20 from rfl,t.progress_next,mul_assoc]
  change _ ≤ t.τ ^ shield 100 * f.codeBits
  apply le_trans _ (Nat.mul_le_mul_right _ w)
  rw [Nat.mul_assoc 6]
  omega

variable {t : Turn f}

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
lemma memory (P : t.Protocol) (s : Stock f) (n : ℕ) (room : n + 3 ≤ c.p) :
    ∃ m : Memory P s, m.n = n := by
  obtain ⟨b, hb⟩ := place (c := c) (B := t.Boxes) n (by omega) (t.boxesCard.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Poly.pos c) (by decide))))
  have : Finite t.Cache := Bus.finite _
  have : Finite t.Payload := Bus.finite _
  obtain ⟨save⟩ := file_encode (c := c) (A := t.Cache) (short_of_width _ _ t.cacheSmall)
  have short := t.payloadSize
  obtain ⟨cell, w, hc, law⟩ :=
    Stock.create t.next (n + 1) (by omega) (gate P s) (short_of_width _ _ short)
  exact ⟨⟨n, room, b, hb, cell, hc, save, w, law⟩, rfl⟩

variable (t : Turn f)

abbrev BoxFile := t.Box → Word c

abbrev CellFile := t.Cell → Word c

abbrev Secret := t.BoxFile × t.CellFile

namespace Memory

variable {t : Turn f} {P : t.Protocol} {s : Stock f} (m : Memory P s)

def o : Offset c t.Y := m.cell.o

def saved := m.box.tape m.o

lemma first : m.saved.Before (floorAt c (m.n + 1)) := by
  rw [floorAt, add_mul, one_mul, ← floorAt, ← m.box_at]
  exact m.box.before m.o

lemma second : m.cell.tape.After (floorAt c (m.n + 1)) := by
  rw [← m.cell_at]
  exact m.cell.p.after m.cell.o

def tape : Tape c t.Secret :=
  m.saved.join m.cell.tape m.first m.second

lemma before : m.tape.Before (floorAt c (m.n + 3)) := by
  apply Tape.before_join
  · unfold floorAt; gcongr; omega
  · intro i
    apply (m.cell.p.before m.cell.o i).trans_le
    rw [m.cell_at]
    simp only [floorAt, add_mul]
    omega

lemma after : m.tape.After (floorAt c m.n) := by
  rintro (i | i)
  · rw [← m.box_at]; exact m.box.after m.o i
  · exact le_trans (by unfold floorAt; gcongr; omega) (m.second i)

def ticket := field m.save ⟨fun _ => 0, default, 0, 0⟩

def digit := field m.write ⟨0, pow_pos (Poly.pos c) _⟩

def tickets (b : t.BoxFile) := m.ticket ∘ b

def digits (b : t.CellFile) := m.digit ∘ b

end Memory

namespace Point

variable {t : Turn f} {P : t.Protocol} {s : Stock f} (x : Point P s) (m : Memory P s)

def pack (b : t.Box) : t.Pack :=
  (t.map x.net b.1, fun k => s.short (x.b (b.1.1, (t.mix x.i).get (b.2, k))))

def cache (z : t.Tickets) (b : t.Box) : t.Cache := (x.pack b, z b)

def tray (z : t.Tickets) := t.tray x.net (x.mode z) (x.cache z)

def boxes (z : t.Tickets) : t.BoxFile := m.save ∘ x.cache z

def cells (z : t.Tickets) (j : t.Digits) : t.CellFile :=
  fun w => m.write (x.tray z w, j w)

lemma tickets (z) : m.tickets (x.boxes m z) = z := funext fun b =>
  field_write _ _ (x.pack b) (z b)

lemma digits_read (z j) : m.digits (x.cells m z j) = j := funext fun w =>
  field_write _ _ (x.tray z w) (j w)

lemma gate_next (z j w) :
    m.cell.gate (x.cells m z j w) = ((x.swap z).raw.digit j).gate w :=
  m.law (x.tray z w, j w)

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Turn.Point
end
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/HeckeWeil/Flats/Press/Builder.
Modified for the frozen system with explicit cost and growth estimates.
https://www.apache.org/licenses/LICENSE-2.0 -/
open scoped Classical
open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.UpperFlatsV1
open Conjectures.Bsd.ShaFlatsIndstepV1

open Conjectures.Bsd.FlatsIndstepDeployApiV1 (batch sortCost)


section
noncomputable section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Classical

open scoped Circuit
open Circuit
namespace Turn

variable {c : Scale} {f : Format c} (t : Turn f)

abbrev Card := Bool × (t.g.C → t.Y × t.g.S)
lemma young : Nat.card t.Y ≤ c.q / c.p ^ shield 300 := by
  refine le_trans ?_ (Caps.firstSmall c)
  change Nat.card (Vec t.h × Vec (lo c)) ≤ Nat.card (Vec (hi c) × Vec (lo c))
  rw [Nat.card_prod, Nat.card_prod, card_vector, card_vector, card_vector]
  exact Nat.mul_le_mul_right _ (Scale.expLe (t.high.trans f.high))

lemma sizeY : Nat.card t.Y ≤ c.H := by
  exact t.young.trans ((Nat.div_le_self ..).trans (c.q_eq.le.trans (Nat.div_le_self ..)))

lemma sumRoom (v : t.Y → ℕ) (h : ∀ y, v y ≤ c.p ^ shield 2050) :
    (∑ y, v y) < rad c := by
  have a : 1 < c.H := by
      rw [c.H_eq]
      have := c.levels.p
      have := c.bit_bound
      have := c.levels.j
      have := c.dH_eq
      exact Nat.one_lt_two_pow (by omega)
  apply lt_of_le_of_lt (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i))
  rw [sum_const,card_univ,smul_eq_mul,←Nat.card_eq_fintype_card,shield_eq]
  apply lt_of_le_of_lt (Nat.mul_le_mul t.sizeY (Caps.pH c (by decide)))
  rw [←sq,rad]
  exact Nat.pow_lt_pow_right a (by decide)

lemma capRoom (c : Scale) : cap c ≤ c.p ^ shield 2050 :=
  (Poly.shr (c := c) (u := 2040) (x := cap c) le_rfl).shielded (by decide)

lemma rest (n : ℕ) (hn : n ≤ c.p) : strip c + n * strip c ≤ rent c := by
  have e : 1+n ≤ c.p ^ 8 :=
    ((Poly.one c).add (Poly.le hn)).limit (by decide)
  rw [rent,←one_add_mul,strip]
  apply (Nat.le_div_iff_mul_le (pow_pos (Poly.pos c) _)).mpr
  rw [mul_comm (1+n),mul_assoc]
  apply le_trans _ (Nat.div_mul_le_self (c.T ^ 2) (c.p ^ 13))
  apply Nat.mul_le_mul_left
  exact (Nat.mul_le_mul_right (c.p^5) e).trans (pow_add c.p 8 5).symm.le

lemma reportCost {K : Type} [Finite K] (h : Poly c 2 (Nat.card K)) :
    Poly c 4 (width (Report c K)) := by
  change Poly _ _ (width (K → Fin (rad c)))
  rw [width_fun,width_fin]
  exact h.mul (SizeLog.radBound c).cl

lemma cardWidth : Poly c 4 (width t.Card) := by
  change Poly _ _ (width (Bool × (t.g.C → t.Y × t.g.S)))
  rw [width_prod,width_bool,width_fun,width_prod]
  exact (Poly.one c).add ((t.branches.of t.seats).mul (t.middleWidth.add t.costLabel))

lemma boxFoot : Toll c 3 (Nat.card t.Boxes) := Toll.power t.boxesCard
lemma cellFoot : Toll c 3 (Nat.card t.Cells) := Toll.power t.cellsCard

lemma boxBus : Poly c 20002 (width t.Boxes) := by
  change Poly _ _ (width (f.B × t.g.R))
  rw [width_prod,Circuit.width_alpha]
  exact (addressCap f).add (t.branches.of t.copies).sizeBound

lemma cellBus : Poly c 20002 (width t.Cells) := by
  change Poly _ _ (width (f.B × t.g.L))
  rw [width_prod,Circuit.width_alpha]
  exact (addressCap f).add (t.branches.of t.hosts).sizeBound

lemma innerSize (c : Scale) : Poly c 11000 (width c.Inner) := by
  change Poly _ _ (width (Fin c.pageCount × Fin c.innerFill))
  rw [width_prod,width_fin,width_fin]
  have l := (Caps.addr_log c).of (Nat.le_add_left c.innerFill c.extFill)
  exact ((Caps.page_log c).cl.add l.cl).up (by decide)

lemma staffSort : Toll c 170000
    (2 ^ shield 80 * sortCost (Nat.card t.Boxes + Nat.card (t.Cells × t.g.C))
      (width t.Boxes + width c.Inner)) := by
  rw [Nat.card_prod t.Cells t.g.C.ty]
  exact Toll.sort ((t.boxFoot.add (t.cellFoot.mul (t.branches.of t.seats))).up (v:=100000) (by decide))
    ((t.boxBus.add (innerSize c)).up (v:=40000) (by decide)) (by decide : 80 ≤ 1000)

abbrev Returns := Form c t.Cells Unit

def returns (j : t.Digits) : t.Returns := fill c fun w _ => (j w).val

lemma returns_eq (j w k) : (t.returns j w k).val = ∑ y, (j (w, y)).val :=
  fill_eq c (fun w _ => (j w).val) _ _ (t.sumRoom _ (fun y => (Nat.le_of_lt (j (w,y)).isLt).trans (capRoom c)))

lemma roll_returns (j) : roll (t.returns j) () = ∑ w, (j w).val :=
  roll_eq (fun w _ => (j w).val) _ (t.returns_eq j) ()



abbrev Builder := Validator c t.Card (Option t.g.C) Unit

namespace Memory

variable {t : Turn f} {P : t.Protocol} {s : Stock f} (m : Memory P s)

def check (a : t.Card) (w : Word c) (file : t.g.C → Word c) : Mark Unit :=
  (∃ v : t.g.C → t.Cache, m.save ∘ v = file ∧
    w = m.write ((a.1, fun k => ((a.2 k).2, v k)), m.digit w), fun _ => (m.digit w).val)

lemma check_save (a w v) :
    m.check a w (m.save ∘ v) =
      (w = m.write ((a.1, fun k => ((a.2 k).2, v k)), m.digit w), fun _ => (m.digit w).val) := by
  unfold check
  have e (v') : m.save ∘ v' = m.save ∘ v ↔ v' = v :=
    ⟨fun h => funext fun k => m.save.injective (congrFun h k), by rintro rfl; rfl⟩
  simp [e]

def construct (a : t.Card) (y : t.Y) (z : Option t.g.C → Bits c.q) :=
  m.check a (m.o.see (z none) y) fun k => m.o.see (z (some k)) ((a.2 k).1 + y)

lemma builder :
    ∃ v : t.Builder, Reserved (m.n + 2) (m.n + 3) (v.Need m.construct) := by
  have h : Nat.card (Option t.g.C.ty) ≤ c.maxInputs := by
    rw [Nat.card_eq_fintype_card,Fintype.card_option, ←Nat.card_eq_fintype_card,Scale.maxInputs]
    exact ((t.branches.of t.seats).add (Poly.one c)).shielded (by decide)
  refine Validator.build _ (fun a y l => ?_) t.young ?_
    (short_of_width _ _ (t.cardWidth.shielded (by decide))) h (by have := m.room; omega)
  · refine (Read.map ((m.o.read (l none) y).pair
        (Read.array fun k => m.o.read (l (some k)) ((a.2 k).1 + y)))
      (fun p => m.check a p.1 p.2)).le ?_
    intro _
    have w : Poly c 128 (word c) := Poly.shr le_rfl
    exact (w.add ((t.branches.of t.seats).mul w)).shielded (by decide)
  · rw [show Nat.card Unit = 1 by simp]
    exact (Poly.one c).shielded (by decide)

def loc : t.Cells → c.Inner := m.cell.p.loc

def build (v : t.Builder) (p : t.Pat) (mode : Bool) (r : t.Returns) :=
  let pull := (p.plan mode).pull
  let source := batch m.box.loc (fun q : t.Cells × t.g.C => (pull q.1 q.2).1)
  v.jobs (fun w => (mode, fun k => (pull w k).2)) r fun w k =>
    if h : k.isSome then source (w, k.get h) else m.loc w

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
lemma fixed_build (v : t.Builder) (b : Bool) :
    Gates (fun p : t.Pat × Bool × t.Returns => m.build v p.1 b p.2.2)
      (toll c 205000) := by
  let X := t.Pat × Bool × t.Returns
  have h := Cost.own X
  let pull := fun p : X => (p.1.plan b).pull
  have a : Cost (.own X) (fun p : X =>
      patternTuple t.g t.k f.D t.D f.B t.Y p.1) 0 := h.fst
  have u : Cost (.own X) (fun p : X =>
      planTuple t.g t.k f.D t.D f.B t.Y (p.1.plan b)) 0 := a.snd.snd.eval b
  have r : Cost (.own X) pull 0 := u.snd.fst
  have sel : Cost (.own X)
      (fun p => fun q : t.Cells × t.g.C => (pull p q.1 q.2).1) 0 :=
    Cost.piZero fun q => ((r.eval q.1).eval q.2).fst
  have v1 : 2 * width (t.Card × Report c Unit) ≤ c.h := by
    rw [width_prod]
    have cc : Poly c 2 (Nat.card Unit) := (Poly.one c).of (by simp) |>.up (by decide)
    exact (t.cardWidth.add (reportCost cc)).twoShort (by decide)
  have v2 := t.cellFoot.up (v := 8) (by decide)
  have jobs := v.jobs_gates (I := t.Cells) v1 v2.asPower
  let z := fun p : X => batch m.box.loc (fun q : t.Cells × t.g.C => (pull p q.1 q.2).1)
  have wire := ((Cost.const (.own X) (⇑m.box.loc)).pair sel).map
    Conjectures.Bsd.FlatsIndstepDeployApiV1.GatesAux.batch_wire
  have src : Cost (.own X) z (toll c 170000) := wire.le (by
    simp only [Nat.zero_add]; exact t.staffSort.out)
  let D := (Deck.own X).add z
  have args : Cost D (fun p => fun i : t.Cells =>
      (b,fun k => (pull p i k).2)) 0 := by
    apply Cost.piZero
    intro i
    exact (Cost.const D b).pair (Cost.piZero fun j => (((r.weaken z).eval i).eval j).snd)
  have loc : Cost D (fun p => fun i : t.Cells => fun k : Option t.g.C =>
      if h : k.isSome then z p (i, k.get h) else m.loc i) 0 := by
    apply Cost.piZero
    intro i
    apply Cost.piZero
    rintro (_ | k)
    · exact Cost.const D (m.loc i)
    · exact (Cost.last _ z).eval (i,k)
  have all := (args.pair ((h.snd.snd.weaken z).pair loc)).map jobs
  exact (src.bind all).le (by
    simp only [zero_add]
    exact ((Toll.raw c 170000).add (Toll.sh c 200000)).lim (by decide))

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 2048 in
lemma build_gates (v : t.Builder) :
    Gates (fun p : t.Pat × Bool × t.Returns => m.build v p.1 p.2.1 p.2.2)
      (toll c (shield 210000)) := by
  let X := t.Pat × Bool × t.Returns
  have mode := (Cost.own X).snd.fst.map Gates.true_eq
  have h := Cost.itePin mode (m.fixed_build v true) (m.fixed_build v false)
  have eq (p : X) :
      (if p.2.1 = true then m.build v p.1 true p.2.2 else m.build v p.1 false p.2.2)
       = m.build v p.1 p.2.1 p.2.2 := by cases q : p.2.1 <;> rfl
  refine (h.congr eq).le ?_
  rw [width_fun]
  simp only [zero_add]
  have w := (t.cellFoot.mul (Caps.job_width c)).left (Poly.num c (x:=4) (by decide))
  exact (((Toll.raw c 205000).add (Toll.raw c 205000)).add w).shielded (by decide)

end Memory

namespace Point

variable {t : Turn f} {P : t.Protocol} {s : Stock f} (x : Point P s) (m : Memory P s)

lemma sum_inject {I J : Type} [Fintype I] [Fintype J] (g : J → ℕ)
    {e : I → J} (he : Function.Injective e) :
    ∑ i, g (e i) ≤ ∑ j, g j := by
  rw [← sum_image (f := g) (s := univ) he.injOn]
  exact sum_le_sum_of_subset (subset_univ _)

lemma build_uses (v : t.Builder) (mode r a) :
    (∑ w, (m.build v x.net mode r w).uses a) ≤ rent c := by
  simp only [Memory.build, Validator.jobs, v.uses, Fintype.sum_option, sum_add_distrib]
  have le := sum_inject
    (fun z : t.Boxes × t.g.S => if (m.box.loc z.1).1 = a then 1 else 0)
    ((x.net.plan mode).base_inj (x.valid.bij mode).1)
  rw [Fintype.sum_prod_type] at le
  conv_rhs at le => rw [Fintype.sum_prod_type_right]
  exact le_trans (Nat.add_le_add (m.cell.p.charge a)
    (le.trans (sum_le_sum fun _ _ => m.box.charge a))) (by
    rw [sum_const,card_univ,smul_eq_mul,←Nat.card_eq_fintype_card]
    exact rest _ (t.sites.trans (t.small.trans (Caps.Mp c))))

lemma built (v : t.Builder) (d e u) (need : v.Need m.construct d)
    (z) (hb : m.saved.get u = x.boxes m z) (b : t.CellFile) (get : m.cell.tape.get u = b)
    (j) (tj : m.digits b = j) (r) :
    verdict d e u (m.build v x.net (x.mode z) r) =
      yes (b = x.cells m z j ∧ r = t.returns j) := by
  let g (w) : Mark Unit := (b w = x.cells m z j w, fun _ => (j w).val)
  dsimp only [Memory.build]
  rw [need.eval _ _ _ _ _ (fun i y => g (i, y))]
  · rw [claims_iff _ (t.returns j) (t.returns_eq j)]
    simp only [g, ← funext_iff]
  · intro i y
    let seat := (x.net.plan (x.mode z)).pullNode
    let arg : t.Card := (x.mode z, fun k => ((x.net.plan (x.mode z)).pull i k).2)
    change m.check arg (m.cell.tape.get u (i, y))
      (fun k => m.saved.get u (seat ((i, y), k)).1) = _
    rw [hb, get]
    subst j
    exact m.check_save arg (b (i, y)) (fun k => x.cache z (seat ((i, y), k)).1)

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Turn.Point
end
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/HeckeWeil/Flats/Press/Cashier.
Modified for the frozen system with explicit cost and growth estimates.
https://www.apache.org/licenses/LICENSE-2.0 -/
open scoped Classical
open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.UpperFlatsV1
open Conjectures.Bsd.ShaFlatsIndstepV1



section
noncomputable section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Circuit
namespace Turn

variable {c : Scale} {f : Format c} (t : Turn f)

abbrev Field := Bool ⊕ (Bool ⊕ Bool)

abbrev Field.lo : Field := .inl false

abbrev Field.hi : Field := .inl true

abbrev Field.pos : Field := .inr (.inl false)

abbrev Field.neg : Field := .inr (.inl true)

abbrev Field.cost (m : Bool) : Field := .inr (.inr m)

abbrev Invoice := Form c t.Boxes Field

def charge (s : Stock f) (supply : t.Pack) (k : t.Ticket) : Field → ℕ
  | .inl false => k.lo.val
  | .inl true => k.hi.val
  | .inr (.inl false) => k.exponent.val.toNat
  | .inr (.inl true) => (-k.exponent.val).toNat
  | .inr (.inr m) => (supply.1.2 m).kept (tile s supply).req (fee k)

def pick (r : t.Invoice) :=
  decide (roll r (.cost true) < roll r (.cost false))

def delta (r : t.Invoice) : ℤ :=
  (roll r .pos : ℤ) - roll r .neg

def within (P : t.Protocol) (r : t.Invoice) : Prop :=
  roll r .lo ≤ P.budget ∧ roll r .hi ≤ P.budget

abbrev Cashier := Validator c (t.Index × t.Map) Bool Field

lemma six : Nat.card Field = 6 := by simp [Field]
lemma classCard : Poly c 2 (Nat.card Field) := by
  rw [six]
  exact (Poly.num c (by decide)).up (by decide)

lemma tick_size : Poly c 10 (width (t.Index × t.Map)) := by
  rw [width_prod]
  have e : Poly c 3 (width t.Index) := by
    change Poly _ _ (width (Fin (Mix.rounds f.n t.k (lo c))))
    rw [width_fin]
    have z := t.indexSize
    rw [Nat.card_fin] at z
    exact z.sizeBound
  exact e.add t.mapWidth

namespace Memory

variable {t : Turn f} {P : t.Protocol} {s : Stock f} (m : Memory P s)

def tally (p : t.Pack) (w : Word c) : Mark Field :=
  let k := m.ticket w
  ((P.seller (tile s p)).valid k ∧ w = m.save (p, k), t.charge s p k)

def inspect (a : t.Index × t.Map) (y : t.Y) (z : Bool → Bits c.q) : Mark Field :=
  m.tally (a.2, fun k => s.short (s.o.see (z false) ((t.mix a.1).get (y, k))))
    (m.o.see (z true) y)

lemma cashier :
    ∃ v : t.Cashier, Reserved (m.n + 1) (m.n + 2) (v.Need m.inspect) := by
  have : Finite (t.Index × t.Map) := Bus.finite _
  refine Validator.build _ (fun a y l => ?_) t.young ((classCard (c:=c)).shielded (by decide))
    (short_of_width _ _ (t.tick_size.shielded (by decide))) ?_ (by have := m.room; omega)
  · refine (Read.map
      ((Read.array fun k => s.o.read (l false) ((t.mix a.1).get (y,k))).pair (m.o.read (l true) y))
      (fun p => m.tally (a.2,s.short ∘ p.1) p.2)).le ?_
    intro _
    have w : Poly c 128 (word c) := Poly.shr le_rfl
    have z : Poly c 1 (Nat.card (Vec t.k)) := by
      rw [card_vector]
      exact t.branches.of t.pack
    exact ((z.mul w).add w).shielded (by decide)
  · rw [show Nat.card Bool = 2 by simp]
    exact (Poly.num c (x:=2) (by decide)).shielded (by decide)

def sell (v : t.Cashier) (p : t.Pat) (i : t.Index) (r : t.Invoice) :=
  v.jobs (fun b => (i, t.map p b)) r fun b flag => if flag then m.box.loc b else s.p.loc b.1

set_option maxHeartbeats 3500000 in
set_option synthInstance.maxSize 2048 in
lemma sell_gates (v : t.Cashier) :
    Gates (fun a : t.Pat × t.Index × t.Invoice => m.sell v a.1 a.2.1 a.2.2)
      (toll c (shield 210000)) := by
  let X := t.Pat × t.Index × t.Invoice
  have own := Cost.own X
  have pp : Cost (.own X) (fun x : X => Circuit.patternTuple t.g t.k f.D t.D f.B t.Y x.1) 0 := own.fst
  have req : Cost (.own X) (fun x : X => fun b : t.Boxes => (x.2.1,t.map x.1 b)) 0 := by
    apply Cost.piZero
    intro b
    have routes (i : Bool) : Cost (.own X) (fun x : X =>
        Circuit.planTuple t.g t.k f.D t.D f.B t.Y (x.1.plan i)) 0 := pp.snd.snd.eval i
    exact own.snd.fst.pair ((pp.fst.eval b).pair
      (Cost.piZero fun i => (routes i).snd.snd.eval b))
  have len : 2 * width ((t.Index × t.Map) × Report c Field) ≤ c.h := by
    rw [width_prod]
    exact (t.tick_size.add (reportCost classCard)).twoShort (by decide)
  have gate := v.jobs_gates (I := t.Boxes) len (t.boxFoot.up (v:=8) (by decide)).asPower
  have addr := Cost.const (.own X)
    (fun (b : t.Boxes) (flag : Bool) => if flag then m.box.loc b else s.p.loc b.1)
  exact ((req.pair (own.snd.snd.pair addr)).map gate).le (by
    simp only [zero_add]
    exact (Toll.sh c 200000).shielded (by decide))

lemma sell_uses (v : t.Cashier) (p i r a) :
    (∑ b, (m.sell v p i r b).uses a) ≤ rent c := by
  simp only [sell, Validator.jobs, v.uses, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
    sum_add_distrib]
  refine le_trans (Nat.add_le_add (m.box.charge a) le_rfl) ?_
  rw [Fintype.sum_prod_type, sum_comm]
  refine le_trans (Nat.add_le_add le_rfl (sum_le_sum fun _ _ => s.p.charge a)) (by
    rw [sum_const,card_univ,smul_eq_mul,←Nat.card_eq_fintype_card]
    exact rest _ (t.copies.trans (t.small.trans (Caps.Mp c))))

end Memory

namespace Point

variable {t : Turn f} {P : t.Protocol} {s : Stock f} (x : Point P s) (m : Memory P s)

def cost (z : t.Tickets) (b : t.Box) := t.charge s (x.pack b) (z b)

def invoice (z) := fill c (x.cost z)

lemma cost_le (z b k) : x.cost z b k ≤ c.p ^ (shield 2050) := by
  have h (i d) : (tile s (x.pack b)).req i d ≤ f.loadCap := by
    change x.net.ask x.row.web b i d ≤ _
    unfold Pattern.ask
    split
    · exact (x.row.web.load_one _ _).trans (x.load _)
    · exact Nat.zero_le _
  rcases k with (_ | _) | ((_ | _) | q) <;> simp only [cost, charge]
  · exact (Nat.le_of_lt_succ (z b).lo.isLt).trans (capRoom c)
  · exact (Nat.le_of_lt_succ (z b).hi.isLt).trans (capRoom c)
  · have v := (z b).exponent.bound
    exact le_trans (by omega) (capRoom c)
  · have v := (z b).exponent.bound
    exact le_trans (by omega) (capRoom c)
  · have dir : Poly c 1 (Nat.card f.D.ty) := (Poly.parameter c).of f.dirs
    have bn : Poly c 1 (Nat.card (Vec t.k)) := by
      rw [card_vector]
      exact t.branches.of t.pack
    have cost : Poly c 2002 f.loadCap := (Poly.le f.early).mul (Poly.shr le_rfl)
    have vol : Poly c 2040 (cap c) := Poly.shr le_rfl
    have a := ((bn.mul (dir.mul cost)).add ((t.branches.of t.edges).mul vol)).shielded
      (v:=2050) (by decide)
    apply le_trans _ a
    unfold Routes.kept
    apply Nat.add_le_add
    · rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
      apply le_trans (b:=∑ _ : Vec t.k, ∑ _ : f.D, f.loadCap)
      · refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        split
        · exact h _ _
        · exact Nat.zero_le _
      · simp
    · rw [Nat.card_eq_fintype_card]
      apply le_trans (b:=∑ _ : t.g.A, cap c)
      · refine sum_le_sum fun i _ => ?_
        split
        · exact Nat.le_of_lt_succ ((z b).width i).isLt
        · exact Nat.zero_le _
      · simp

lemma invoice_eq (z b k) :
    (x.invoice z b k).val = ∑ y, x.cost z (b, y) k :=
  fill_eq _ _ _ _ (t.sumRoom _ (fun y => x.cost_le z (b,y) k))

lemma roll_invoice (z k) : roll (x.invoice z) k = ∑ b, x.cost z b k :=
  roll_eq _ _ (x.invoice_eq z) k

lemma pick (z) : t.pick (x.invoice z) = x.mode z := by
  rw [Turn.pick, x.roll_invoice, x.roll_invoice]
  rfl

lemma within (z) :
    x.auction.accepts z ∧ t.within P (x.invoice z) ↔ x.wins z := by
  rw [Turn.within, x.roll_invoice, x.roll_invoice]
  rfl

lemma delta (z) : t.delta (x.invoice z) = Auction.change z := by
  rw [Turn.delta, x.roll_invoice, x.roll_invoice, Auction.change]
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  change (↑(z b).exponent.val.toNat : ℤ) - ↑(-(z b).exponent.val).toNat = _
  omega

lemma sold (v : t.Cashier) (d e u) (need : v.Need m.inspect d)
    (see : x.b = s.tape.get u) (b : t.BoxFile) (get : m.saved.get u = b)
    (z) (tz : m.tickets b = z) (r) :
    verdict d e u (m.sell v x.net x.i r) =
      yes (x.auction.accepts z ∧ r = x.invoice z ∧ b = x.boxes m z) := by
  let f (w) : Mark Field := ((x.auction.panel w |>.valid (z w)) ∧
    b w = x.boxes m z w, x.cost z w)
  rw [Memory.sell, need.eval _ _ _ _ _ (fun i y => f (i, y))]
  · rw [claims_iff _ (x.invoice z) (x.invoice_eq z)]
    simp only [f, forall_and, ← funext_iff, Auction.accepts]
    rw [and_assoc, @and_comm (b = _)]
  · intro i y
    have h : f (i, y) = m.tally (x.pack (i, y)) (b (i, y)) := by
      subst z
      rfl
    rw [h, ← get]
    unfold pack
    rw [see]
    rfl

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Turn.Point
end
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/HeckeWeil/Flats/Press/Tune, Step, Iteration.
Modified for the frozen system with explicit cost and growth estimates.
https://www.apache.org/licenses/LICENSE-2.0 -/
open scoped Classical
open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.UpperFlatsV1
open Conjectures.Bsd.ShaFlatsIndstepV1

open Conjectures.Bsd.FlatsIndstepDeployApiV1 (peak le_peak)
namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl
def LayerRule : Prop := ∀ {c : Scale} {f : Format c} (t : Turn f)
    (P : t.Protocol) (st : Stock f) (n : ℕ), n + 3 ≤ c.p →
    ∃ st' : Stock t.next, Advance (st.stage P.before P.limit) (st'.stage P.after P.next) n 3
end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl


section
noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

namespace Tune

def low (r : ℕ) := r ^ (shield 10000)

def high (r : ℕ) := r ^ (shield 30000)

variable {rates : Market → ℕ} {k : ℕ} {D D' : Alphabet} {a b : Weight} {r : ℝ}
  {m : Move k D D'}

def size (s : Sound rates a b r m) : ℕ :=
  let g := m.shape
  max (max (max (Nat.card g.S.ty) (Nat.card g.A.ty)) (max (Nat.card g.R.ty) (Nat.card g.L.ty)))
    (max (max (Nat.card g.C.ty) (Nat.card g.T.ty)) (max (rates g.market)
      (max s.bound.choose (max (Nat.card D'.ty)
        (max (Nat.card m.stencil.H.ty) (peak fun i => (m.stencil.path i).length))))))

variable (s : Strategy rates)

def complexity : ℕ :=
  max (peak fun i => size (s.sound i))
    (max (max (Nat.card (s.D 0).ty) (s.last + 1))
      (max (max ⌈(s.weight 0).a⌉₊ ⌈(s.weight 0).b⌉₊) (max (shield 1000000) (2 ^ s.k))))

def Fits (D D' : Alphabet) (rates : Market → ℕ) (r p : ℕ) (m : Move k D D') : Prop :=
  ∃ tax ≤ p, Stamp.Offers m.shape.market.listing (Demand k D) (rates m.shape.market)
    (low r) (high r) tax

structure Tuned (c : Scale) (τ : ℕ) : Prop where
  bounded : complexity s ≤ τ
  huge : τ ^ 8 ≤ c.M
  fits i : Fits _ _ rates c.r c.p (s.move i)

def Armed (c : Scale) : Prop :=
  ∃ rates, ∃ s : Strategy rates, ∃ τ, Tuned s c τ

open Filter in

theorem armed [Technique] [Stamp.API] (k : ℕ) (fail : ¬ EucFlatOAI (k + 1)) :
    Scale.Large k Armed := by
  let r := fun m : Market => (Stamp.API.stamps m.listing).choose
  obtain ⟨s⟩ := Technique.exists_strategy (by omega) fail r
  unfold Scale.Large
  filter_upwards [eventually_ge_atTop (complexity s ^ 8)] with M hM
  refine Eventually.of_forall fun _ => Eventually.of_forall fun R => ?_
  have h (i) : ∃ tax, Stamp.Offers (s.move i).shape.market.listing (Demand s.k (s.D i))
      (r (s.move i).shape.market) (low (2 ^ R)) (high (2 ^ R)) tax := by
    obtain ⟨B, _, q⟩ := (Stamp.API.stamps (s.move i).shape.market.listing).choose_spec.2
      (Demand s.k (s.D i)) (low (2 ^ R)) (high (2 ^ R)) (by unfold low; positivity) (by unfold high; positivity)
    exact ⟨B, q⟩
  choose B q using h
  filter_upwards [eventually_ge_atTop (peak B)] with d hd c _ e _ f g
  refine ⟨r, s, complexity s, le_rfl, e.symm ▸ hM, fun i => ⟨B i, ?_, ?_⟩⟩
  · exact (le_peak B i).trans (hd.trans (by
    rw [← g]
    have := c.levels.s
    have := c.levels.p
    have := Poly.dp c
    omega))
  · rw [c.r_eq, f]; exact q i

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Tune
end
end


section
noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

namespace Tune

variable {c : Scale} {f : Format c}
variable {rates : Market → ℕ} {k : ℕ} {D D' : Alphabet} {a b : Weight} {r : ℝ}
  {m : Move k D D'}

def slack (c : Scale) (x : ℕ) := x / c.r ^ 6

def budget (c : Scale) (x : ℕ) := x / c.r ^ 9

set_option maxHeartbeats 4000000 in
theorem step (build : LayerRule) (v : Sound rates a b r m)
    (eqd : f.D = D) (nn : 0 ≤ r)
    (τ : ℕ) (ample : (shield 1000000) ≤ τ) (small : τ ≤ c.M)
    (sq : size v ≤ τ) (pack : 2 ^ k ≤ τ)
    (fits : Fits D D' rates c.r c.p m)
    (room : τ ^ (shield 100) * f.progress ≤ c.p) (hi : k ≤ f.n)
    (s : Stock f) (n : ℕ) (time : n + 3 ≤ c.p)
    (x y : ℕ) (lo : target c ≤ x) (bound : x ≤ c.E * c.p)
    (left : r * x + slack c x ≤ (y : ℝ)) :
    ∃ (f' : Format c) (s' : Stock f'),
      f'.D = D' ∧ f'.progress = τ ^ (shield 100) * f.progress ∧ f'.n = f.n - k ∧
      Advance (s.stage a x) (s'.stage b y) n 3 := by
  subst D
  simp only [size, max_le_iff] at sq
  obtain ⟨⟨⟨hS, hA⟩, hR, hL⟩, ⟨hC, hT⟩, hN, hcost, hD, hH, hlen⟩ := sq
  let t : Turn f :=
    ⟨τ, ample, small, room, m.shape, hS, hA, hR, hL, hC, hT, D', hD.trans small, k, pack,
      f.n - k, (Nat.sub_add_cancel hi).symm, m.stencil, hH,
      fun i => (le_peak (fun j => (m.stencil.path j).length) i).trans hlen⟩
  obtain ⟨tax, htax, o⟩ := fits
  obtain ⟨sell, hon⟩ := seller o f.J (Turn.cap c)
  
  have cash : v.bound.choose * (2 * budget c x) +
      v.bound.choose * (tax + 1) * Fintype.card (f.B × t.Z) ≤ slack c x := by
    have : v.bound.choose ≤ τ := hcost
    exact Progress.cash t (hcost.trans small) htax lo
  let P : t.Protocol :=
    { before := a
      after := b
      limit := x
      next := y
      budget := budget c x
      N := rates m.shape.market
      L := low c.r
      H := high c.r
      tax := tax
      seller := sell
      honest := hon
      modest := hN
      small := htax
      bar := bound
      cheap := (Nat.div_le_self ..).trans bound
      low := (Progress.rates _ (hN.trans small) lo).1
      high := (Progress.rates _ (hN.trans small) lo).2
      valid := v.valid
      bound := by
        intro w fees w' good mixed safe _ fair cheap out
        refine (v.bound.choose_spec _ _ w fees w' tax good mixed fair out).trans
          (le_trans ?_ left)
        rw [add_assoc]
        refine add_le_add (mul_le_mul_of_nonneg_left safe nn) ?_
        exact_mod_cast (le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ cheap) le_rfl) cash) }
  obtain ⟨s', h⟩ := build t P s n time
  exact ⟨t.next, s', rfl, rfl, rfl, h⟩

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Tune
end
end


section
noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

namespace Tune

variable {rates : Market → ℕ}

def cycles (c : Scale) := (shield 501) * c.S

def steps (s : Strategy rates) (c : Scale) := cycles c * (s.last + 1)

def base (c : Scale) (j : ℕ) := target c * 2 ^ j

def drift (c : Scale) (x : ℕ) := x / c.r ^ 3

def bar (c : Scale) (x i : ℕ) := x + i * drift c x

variable {c : Scale} {τ : ℕ}

def At (s : Strategy rates) (τ : ℕ) (g : c.Prepared)
    (l : ℕ) (i : Fin (s.last + 1)) (x : ℕ) : Prop :=
  ∃ (f : Format c) (k : Stock f), f.D = s.D i ∧
    f.progress = (τ ^ (shield 100)) ^ l ∧ f.n + l * s.k = hi c ∧
    Run (Seed.origin g) (k.stage (s.weight i) x) (1 + 3 * l)

variable {s : Strategy rates} (h : Tuned s c τ)
include h

lemma Tuned.τ_le : τ ≤ c.M := (Nat.le_self_pow (by decide : 8 ≠ 0) τ).trans h.huge

lemma Tuned.bounds :
    (shield 1000000) ≤ τ ∧ 2 ^ s.k ≤ τ ∧ s.last + 1 ≤ τ ∧
    (∀ i, size (s.sound i) ≤ τ) ∧
    Nat.card (s.D 0).ty ≤ c.M ∧ (s.weight 0).a ≤ c.M ∧ (s.weight 0).b ≤ c.M := by
  have b := h.bounded
  simp only [complexity, max_le_iff] at b
  obtain ⟨v, ⟨d, l⟩, ⟨a, w⟩, p, k⟩ := b
  exact ⟨p, k, l, fun i => (le_peak _ i).trans v, d.trans h.τ_le,
    Nat.ceil_le.mp (a.trans h.τ_le), Nat.ceil_le.mp (w.trans h.τ_le)⟩

lemma Tuned.last : s.last + 1 ≤ c.M := h.bounds.2.2.1.trans h.τ_le

lemma Tuned.room (l : ℕ) (le : l ≤ steps s c) : (τ ^ (shield 100)) ^ l ≤ c.p := by
  obtain ⟨big, _, count, _⟩ := h.bounds
  have lt : τ * ((shield 100) * l) ≤ c.dp := Progress.room c big h.huge count le
  calc
    _ ≤ ((2 ^ τ) ^ (shield 100)) ^ l := Nat.pow_le_pow_left
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) _
    _ ≤ _ := by
      rw [← pow_mul, ← pow_mul,c.p_eq]
      apply Scale.expLe
      exact lt

variable (g : c.Prepared)

lemma first : At s τ g 0 0 (base c (cycles c)) := by
  obtain ⟨_, _, _, _, dirs, ha, hb⟩ := h.bounds
  obtain ⟨e⟩ : Nonempty (Scale.Dir ↪ s.D 0) :=
    Function.Embedding.nonempty_of_card_le (by simpa using s.size)
  obtain ⟨k, run⟩ := Seed.start g (s.D 0) dirs (s.weight 0) ha hb
    (base c (cycles c)) (Progress.initial c) e
  exact ⟨_, k, rfl, by rw [pow_zero], by rw [zero_mul, add_zero], run.run (by decide)⟩

variable (build : LayerRule)
include build

set_option maxHeartbeats 3500000 in
lemma advance (l i j) (lt : l < steps s c) (hj : j ≤ cycles c)
    (y : ℕ) (here : At s τ g l i (bar c (base c j) i.val))
    (le : ratio i * bar c (base c j) i.val + slack c (bar c (base c j) i.val) ≤ (y : ℝ)) :
    At s τ g (l + 1) (nextPhase i) y := by
  obtain ⟨f, k, d, p, n, r⟩ := here
  obtain ⟨big, pack, count, m, _⟩ := h.bounds
  have room : τ ^ (shield 100) * f.progress ≤ c.p := by
    rw [p, ← pow_succ']
    exact h.room _ lt
  have hi : s.k ≤ f.n := by
    have bk : s.k ≤ τ := Nat.lt_two_pow_self.le.trans pack
    have : s.k + l * s.k ≤ hi c := by
      have w := Progress.room c big h.huge count (show l+1 ≤ shield 501 * c.S * (s.last + 1) from lt)
      have a : l+1 ≤ shield 100 * (l+1) := Nat.le_mul_of_pos_left _ (by rw [shield_eq];decide)
      rw [add_comm, ←add_one_mul, mul_comm]
      apply le_trans (Nat.mul_le_mul bk a)
      exact w.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 20))
    omega
  have time : 1 + 3 * l + 3 ≤ c.p := by
    have hh := Progress.time c h.last (show l+1 ≤ shield 501 * c.S * (s.last+1) from lt)
    omega
  obtain ⟨f', k', d', p', n', adv⟩ := step build (s.sound i) d (by unfold ratio; split <;> norm_num)
    τ big h.τ_le (m i) pack (h.fits i) room hi k (1 + 3 * l) time
    (bar c (base c j) i.val) y
      ((Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < 2) j)).trans (Nat.le_add_right ..))
      (by
        have high : 2 * base c j ≤ c.E*c.p := Progress.per_step c hj
        have w := Progress.spill c (base c j) i.val (i.isLt.le.trans h.last)
        unfold bar drift;omega) le
  exact ⟨_, k', d', by rw [p', p, ← pow_succ'], by rw [add_mul]; omega,
    by rw [mul_add, mul_one, ← add_assoc]; exact r.trans adv (by decide) time⟩

lemma cycle (l j) (bounds : l + (s.last + 1) ≤ steps s c) (hj : j + 1 ≤ cycles c)
    (start : At s τ g l 0 (base c (j + 1))) :
    At s τ g (l + (s.last + 1)) 0 (base c j) := by
  let x := base c (j + 1)
  have phase (i : ℕ) (hi : i < s.last + 1) : At s τ g (l + i) ⟨i, hi⟩ (bar c x i) := by
    induction i with
    | zero => rw [bar, zero_mul, add_zero]; exact start
    | succ i ih =>
      let a : Fin (s.last + 1) := ⟨i, by omega⟩
      have ne : a.val ≠ s.last := by dsimp [a]; omega
      have eq : nextPhase a = ⟨i + 1, hi⟩ := by simp [nextPhase, ne]; rfl
      rw [← eq, ← add_assoc]
      apply advance h g build (l + i) a _ (by omega) hj _ (ih (by omega))
      rw [ratio, ite_eq_right ne, one_mul]
      norm_cast
      have le : slack c (bar c (base c (j + 1)) i) ≤ drift c (base c (j + 1)) := by
        exact Progress.reset c _ _ ((Nat.le_succ i).trans (hi.le.trans h.last))
      apply (Nat.add_le_add le_rfl le).trans
      rw [bar, bar, add_mul, one_mul, ← add_assoc]
  let z : Fin (s.last + 1) := ⟨s.last, Nat.lt_succ_self _⟩
  have eq : nextPhase z = 0 := by simp [nextPhase, z]
  rw [← eq, ← add_assoc]
  apply advance h g build _ z _ (by omega) hj _ (phase _ _)
  rw [ratio, ite_eq_left (show z.val = s.last from rfl)]
  have a : bar c x z.val + 4 * slack c (bar c x z.val) ≤ 4 * base c j := by
    have drop : x = 2 * base c j := by
      unfold x base
      rw [pow_succ];ring
    have extra : z.val * drift c x + 4 * slack c (bar c x z.val) ≤ base c j := by
      rw [drop,mul_comm 2]
      exact Progress.quarter c (base c j) z.val (z.isLt.le.trans h.last)
    unfold bar at *
    omega
  have b : (bar c x z.val : ℝ) + 4 * slack c (bar c x z.val) ≤ 4 * (base c j : ℝ) := by
    exact_mod_cast a
  dsimp only [x] at b
  linarith only [b]

lemma finish : At s τ g (steps s c) 0 (target c) := by
  have loop (j) (hj : j ≤ cycles c) :
      At s τ g (j * (s.last + 1)) 0 (base c (cycles c - j)) := by
    induction j with
    | zero => rw [zero_mul, Nat.sub_zero]; exact first h g
    | succ j ih =>
      rw [add_mul, one_mul]
      apply cycle h g build
      · simpa only [add_mul, one_mul, steps] using Nat.mul_le_mul_right (s.last + 1) hj
      · omega
      · rw [show cycles c - (j + 1) + 1 = cycles c - j by omega]
        exact ih (by omega)
  simpa only [steps, Nat.sub_self, base, pow_zero, mul_one] using loop _ le_rfl

omit h in

theorem compressed [Technique] [Stamp.API] (k : ℕ) (fail : ¬ EucFlatOAI (k + 1)) :
    Scale.Large k Compressed := by
  refine (armed k fail).mono ?_
  rintro c _ ⟨_, s, _, h⟩ g
  obtain ⟨f, p, _, _, _, r⟩ := finish h g build
  exact ⟨_, p, _, 1 + 3 * steps s c, Progress.time c h.last le_rfl, r⟩

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Tune
end
end
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Adapted to the registered induction interfaces from openai/math at
25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/HeckeWeil/Flats/Press/
Branch.
Changes include explicit sum transformations, bit encodings and size estimates.
https://www.apache.org/licenses/LICENSE-2.0 -/

noncomputable section
open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.UpperFlatsV1
open Conjectures.Bsd.FlatsIndstepDeployApiV1 (bits ofBits ofBits_lt bits_ofBits ofBits_bits)

section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Circuit Classical

namespace Turn

variable {c : Scale} {f : Format c} (t : Turn f)

abbrev Seed := t.Summary × t.Invoice × t.Returns

abbrev Branch := t.Seed × t.Secret

abbrev Play := t.Tickets × t.Digits

def change (a : Header f) (inv : t.Invoice) (ret : t.Returns) : ℤ :=
  a.exponent.val + (t.delta inv + ↑(roll ret ()))

def exponent (a : Header f) (inv : t.Invoice) (ret : t.Returns) :
    Signed (radius c) :=
  let n := t.change a inv ret
  if h : n.natAbs ≤ radius c then ⟨n, h⟩ else default

open Conjectures.Bsd.FlatsIndstepDeployApiV1 (span)

lemma rollSpan {I K : Type} [Fintype I] [Finite K]
    (hI : Toll c 500 (Nat.card I)) (k : K) :
    Poly c 10006 (span (fun r : Form c I K => roll r k)) := by
  have bound := (hI.budget_log (by decide)).mul (SizeLog.radBound c)
  exact gateSpan _ (fun r : Form c I K => roll_bound r k) bound

lemma rollGates {I K : Type} [Fintype I] [Finite K]
    (hI : Toll c 500 (Nat.card I)) (k : K) :
    Gates (fun r : Form c I K => roll r k) (toll c 15000) := by
  let z := fun (r : Form c I K) i => (r i k).val
  have free (i : I) : Cost (.own (Form c I K)) (fun r => z r i) 0 :=
    Conjectures.Bsd.FlatsIndstepDeployApiV1.CostAux.fin_val (((Cost.own (Form c I K)).eval i).eval k)
  have cost := Conjectures.Bsd.FlatsIndstepDeployApiV1.CostAux.sumNat (f := z) (ks := fun _ => 0) Finset.univ free
  rw [Finset.sum_const_zero,zero_add,Finset.card_univ,←Nat.card_eq_fintype_card] at cost
  exact cost.le ((hI.mul ((Poly.num c (x:=16) (by decide)).mul (rollSpan hI k))).lim (by decide))

lemma radSize (c : Scale) : SizeLog c 10004 (radius c) := by
  exact (Toll.graph_log c).mul ((SizeLog.big c).pow (Poly.num c (by decide)))

lemma voteBound : Toll c 500 (Nat.card t.Boxes) :=
  t.boxesBound.up (by decide)

lemma returnBound : Toll c 500 (Nat.card t.Cells) :=
  t.cellsBound.up (by decide)

lemma pick_gates : Gates t.pick (toll c (shield 200000)) := by
  have r := Conjectures.Bsd.FlatsIndstepDeployApiV1.CostAux.ltNat (rollGates t.voteBound (Field.cost true))
    (rollGates t.voteBound (Field.cost false))
  have m : Poly c 10006 (max
      (span (fun p : t.Invoice => roll p (Field.cost true)))
      (span (fun p : t.Invoice => roll p (Field.cost false)))) :=
    max_le (rollSpan t.voteBound _).out (rollSpan t.voteBound _).out
  have cost := Toll.plain ((Poly.num c (x:=16) (by decide)).mul m)
  have base := Toll.raw c 15000
  exact (Cost.decide_wire _ r).le (((base.add base).add cost).shielded (by decide))

private lemma codeResult (m : ℕ) (a : Signed m) (x y z : ℕ) :
    let b := a.val + ((x : ℤ) - y + z)
    let w := (Signed.equiv m a).val + x + z
    (Signed.equiv m (if h : b.natAbs ≤ m then ⟨b,h⟩ else default)).val =
      if y ≤ w ∧ w - y ≤ 2 * m then w - y else m := by
  have ha := a.bound
  dsimp only
  split
  · have cond : y ≤ (Signed.equiv m a).val + x + z ∧
        (Signed.equiv m a).val + x + z - y ≤ 2 * m := by
      simp only [Signed.equiv,Equiv.coe_fn_mk]
      omega
    rw [ite_eq_left cond]
    simp only [Signed.equiv,Equiv.coe_fn_mk]
    omega
  · have defeq : (Signed.equiv m default).val = m := by
      change ((0 : ℤ) + m).toNat = m
      simp
    have cond : ¬ (y ≤ (Signed.equiv m a).val + x + z ∧
        (Signed.equiv m a).val + x + z - y ≤ 2 * m) := by
      simp only [Signed.equiv,Equiv.coe_fn_mk]
      omega
    rw [defeq,ite_eq_right cond]

private lemma plusSize {m n u v : ℕ} (h : SizeLog c m u) (j : SizeLog c n v) :
    SizeLog c (max m n + 1) (u + v) := by
  have e := Nat.add_le_add (h.up (le_max_left m n)).out (j.up (le_max_right m n)).out
  rw [← mul_two, ← pow_succ] at e
  have a := ((Poly.unit c (max m n)).add (Poly.one c)).exp
  rw [Nat.max_zero] at a
  exact a.of e

private lemma spanFrom {X : Type} {u : ℕ} {x : X → ℕ}
    (h : ∀ s, SizeLog c u (x s)) :
    Poly c (u+1) (span x) :=
  gateSpan x (fun s => (h s).out) (show SizeLog c u (2 ^ c.p ^ u) from le_rfl)

private lemma spanMax {a b i j : ℕ} (x : Poly c i a) (y : Poly c j b) :
    Poly c (max i j) (max a b) := max_le (x.limit (le_max_left i j)) (y.limit (le_max_right i j))

private lemma bitFee {a b i j : ℕ} (x : Poly c i a) (y : Poly c j b) :
    Toll c (1 + max i j) (16 * max a b) :=
  Toll.plain ((Poly.num c (x:=16) (by decide)).mul (spanMax x y))

set_option maxHeartbeats 2800000 in
private lemma offsetCost {X : Type} [Finite X] {D : Deck X}
    {a u v w : X → ℕ} {m : ℕ} (hm : SizeLog c 10004 m)
    (ha : Cost D a 0)
    (hu : Cost D u (toll c 15000)) (hv : Cost D v (toll c 15000)) (hw : Cost D w (toll c 15000))
    (sa : ∀ p, a p ≤ 2*m)
    (su : ∀ p, SizeLog c 10005 (u p)) (sv : ∀ p, SizeLog c 10005 (v p))
    (sw : ∀ p, SizeLog c 10005 (w p)) :
    Cost D (fun p =>
      let r := a p + u p + w p
      if v p ≤ r ∧ r - v p ≤ 2*m then r - v p else m) (toll c 200000) := by
  have s2 := (Poly.num c (x:=2) (by decide)).log.mul hm
  have sma := gateSpan a sa s2
  have smu := spanFrom su
  have smv := spanFrom sv
  have smw := spanFrom sw
  have sml := gateSpan (fun _ : X => 2 * m) (fun _ => le_rfl) s2
  have smm := gateSpan (fun _ : X => m) (fun _ => le_rfl) hm
  have fr (p : X) := plusSize (s2.of (sa p)) (su p)
  have sr (p : X) := plusSize (fr p) (sw p)
  have ea := spanFrom fr
  have eb := spanFrom sr
  have ed := spanFrom (fun p : X => (sr p).of (Nat.sub_le _ (v p)))
  have z := Toll.plain ((Poly.one c).of (Nat.zero_le _))
  have one := Toll.plain (Poly.one c)
  have hi := Toll.raw c 15000
  have costA := (z.add hi).add (bitFee sma smu)
  have costB := (costA.add hi).add (bitFee ea smw)
  have costD := (costB.add hi).add (bitFee eb smv)
  have costL := (hi.add costB).add ((bitFee smv eb).add one)
  have costR := (costD.add z).add ((bitFee ed sml).add one)
  have cond := (costL.add costR).add one
  have endcost := Toll.plain ((Poly.num c (x:=4) (by decide)).mul (spanMax ed smm))
  have fee := (cond.add (costD.add z)).add endcost
  have x := Conjectures.Bsd.FlatsIndstepDeployApiV1.CostAux.addNat (Conjectures.Bsd.FlatsIndstepDeployApiV1.CostAux.addNat ha hu) hw
  have d := Conjectures.Bsd.FlatsIndstepDeployApiV1.CostAux.subNat x hv
  have lo := Conjectures.Bsd.FlatsIndstepDeployApiV1.CostAux.leNat hv x
  have up := Conjectures.Bsd.FlatsIndstepDeployApiV1.CostAux.leNat d (Cost.const D (2 * m))
  have compute := Conjectures.Bsd.FlatsIndstepDeployApiV1.CostAux.iteNat (lo.andProp up) d (Cost.const D m)
  exact compute.le (fee.lim (by decide))

private lemma reportSize {I K : Type} [Fintype I]
    (hI : Toll c 500 (Nat.card I)) (k : K) (r : Form c I K) :
    SizeLog c 10005 (roll r k) :=
  ((hI.budget_log (by decide)).mul (SizeLog.radBound c)).of (roll_bound r k)

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 2048 in
lemma exponent_gates :
    Gates (fun p : Header f × t.Invoice × t.Returns => t.exponent p.1 p.2.1 p.2.2)
      (toll c (shield 200000)) := by
  let X := Header f × t.Invoice × t.Returns
  let D := Deck.own X
  let x := fun p : X => (Signed.equiv (radius c) p.1.exponent).val
  let u := fun p : X => roll p.2.1 Field.pos
  let v := fun p : X => roll p.2.1 Field.neg
  let w := fun p : X => roll p.2.2 ()
  have own := Cost.own X
  have header : Cost D (fun p => headerTuple f p.1) 0 := own.fst
  have h : Cost D (fun p => Signed.equiv (radius c) p.1.exponent) 0 := header.snd.snd
  have ha : Cost D x 0 := Conjectures.Bsd.FlatsIndstepDeployApiV1.CostAux.fin_val h
  have hu : Cost D u (toll c 15000) :=
    (own.snd.fst.map (rollGates t.voteBound Field.pos)).le (by rw [zero_add])
  have hv : Cost D v (toll c 15000) :=
    (own.snd.fst.map (rollGates t.voteBound Field.neg)).le (by rw [zero_add])
  have hw : Cost D w (toll c 15000) :=
    (own.snd.snd.map (rollGates t.returnBound ())).le (by rw [zero_add])
  have bound (p : X) : x p ≤ 2 * radius c := Nat.le_of_lt_succ (Signed.equiv _ p.1.exponent).isLt
  let : Finite X := Bus.finite X
  have out := offsetCost (radSize c) ha hu hv hw bound
    (fun p => reportSize t.voteBound Field.pos p.2.1)
    (fun p => reportSize t.voteBound Field.neg p.2.1)
    (fun p => reportSize t.returnBound () p.2.2)
  change Gates (fun p : X => Signed.equiv (radius c) (t.exponent p.1 p.2.1 p.2.2)) _
  rw [shield_eq]
  apply Conjectures.Bsd.FlatsIndstepDeployApiV1.GatesAux.via_fin
  exact out.congr fun p => (codeResult _ p.1.exponent (u p) (v p) (w p)).symm

def header (g : Frame t.D t.Cells t.Y) (l : t.NewLines) (n : Signed (radius c)) :
    Header t.next := ⟨g, l, n⟩

lemma header_gates :
    Gates (fun p : Frame t.D t.Cells t.Y × t.NewLines × Signed (radius c) =>
      t.header p.1 p.2.1 p.2.2) 0 := by
  exact Cost.own (Frame t.D t.Cells t.Y × t.NewLines × Signed (radius c))

def update (a : Header f) (r : t.Seed) : Header t.next :=
  let p := t.pattern a r.1
  let mode := t.pick r.2.1
  t.header (p.plan mode).graph (t.send a.lines p mode (t.vote r.1))
    (t.exponent a r.2.1 r.2.2)

private lemma graphSizeBound :
    Toll c 30000 (width (Frame t.D t.Cells t.Y)) := by
  change Toll c 30000 (width (t.Cells → Port t.D → t.Cells × t.Y))
  rw [width_fun,width_fun,width_prod]
  have cell : Poly c 20002 (width t.Cells) := by
    change Poly c 20002 (width (f.B × t.g.L.ty))
    rw [width_prod, Circuit.width_alpha]
    exact (addressCap f).add (t.branches.of t.hosts).sizeBound
  exact (t.cellsBound.mul (t.turnDirs.mul (cell.add t.middleWidth))).up (by decide)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
private lemma chosen :
    Gates (fun p : t.Pat × Bool => (p.1.plan p.2).graph) (toll c 100000) := by
  let X := t.Pat × Bool
  let D := Deck.own X
  have h := Cost.own X
  have p : Cost D (fun x => Circuit.patternTuple _ _ _ _ _ _ x.1) 0 := h.fst
  have q (u : Bool) : Cost D (fun x => Circuit.planTuple _ _ _ _ _ _ (x.1.plan u)) 0 :=
    p.snd.snd.eval u
  have pick := Cost.itePin (h.snd.map Gates.true_eq) (q true).fst (q false).fst
  refine (pick.congr ?_).le ?_
  · intro x
    cases e : x.2 <;> simp [Circuit.planTuple, e]
  · simp only [Nat.zero_add]
    exact (t.graphSizeBound.left (Poly.num c (x := 4) (by decide))).lim (by decide)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
lemma update_gates :
    Gates (fun p : Header f × t.Seed => t.update p.1 p.2) (toll c (shield 240000)) := by
  let X := Header f × t.Seed
  let D := Deck.own X
  have h := Cost.own X
  have a : Cost D (fun p => headerTuple f p.1) 0 := h.fst
  have design := (h.fst.pair h.snd.fst).map t.pattern_gates
  have m := h.snd.snd.fst.map t.pick_gates
  have graph := (design.pair m).map t.chosen
  have votes := h.snd.fst.map t.vote_gates
  have send := (a.snd.fst.pair (design.pair (m.pair votes))).map t.send_gates
  have exp := (h.fst.pair h.snd.snd).map t.exponent_gates
  have whole := (graph.pair (send.pair exp)).map t.header_gates
  have d := Toll.sh c 230000
  have e := Toll.sh c 200000
  have g := (d.add e).add (Toll.raw c 100000)
  have l := (d.add (e.add e)).add (Toll.sh c 210000)
  refine whole.le ?_
  simp only [Nat.zero_add,Nat.add_zero]
  exact (g.add (l.add e)).shielded (by decide)

variable {t : Turn f} {P : t.Protocol} {s : Stock f}

def Memory.decode (m : Memory P s) (b : t.Branch) : t.Play :=
  (m.tickets b.2.1, m.digits b.2.2)

namespace Point

variable (x : Point P s) (m : Memory P s)

def seed (z : t.Tickets) (j : t.Digits) : t.Seed :=
  (x.summary, x.invoice z, t.returns j)

def branch (r : t.Play) : t.Branch :=
  (x.seed r.1 r.2, x.boxes m r.1, x.cells m r.1 r.2)

lemma left : Function.LeftInverse m.decode (x.branch m) :=
  fun _ => Prod.ext (x.tickets m _) (x.digits_read m _ _)

def legal (b : t.Branch) : Prop :=
  P.window x.a ∧ x.wins (m.decode b).1 ∧ b = x.branch m (m.decode b)

def up (z j) := t.update x.a (x.seed z j)

private lemma sumBudget {I K : Type} [Fintype I]
    (hc : Nat.card I ≤ c.E / c.H * c.p ^ 3) (r : Form c I K) (k : K) :
    roll r k ≤ c.E * c.H ^ 9 := by
  have hm := hc.trans (Nat.mul_le_mul (Nat.div_le_self _ _)
    (radialBudget (Poly.unit c 3) (by decide)))
  apply (roll_bound r k).trans
  apply (Nat.mul_le_mul_right (rad c) hm).trans
  rw [rad, mul_assoc]
  exact Nat.mul_le_mul_left _ (by rw [show c.H ^ 9 = c.H * c.H ^ 8 from pow_succ' _ 8])

private lemma boundedChange (hw : P.window x.a) (z j) :
    (t.change x.a (x.invoice z) (t.returns j)).natAbs ≤ radius c := by
  have r : c.r ≤ c.p := by
    rw [c.r_eq,c.p_eq]
    have := c.levels.ds
    have := c.levels.s
    have := c.levels.p
    exact Scale.expLe (by omega)
  have heavy : 5 ≤ c.H := radialBudget (Poly.num c (by decide)) (by decide)
  have H : 0 < c.H := by omega
  have a : aim c ≤ c.E * c.H ^ 9 := by
    unfold aim
    rw [Nat.mul_comm _ c.E]
    apply Nat.mul_le_mul_left
    exact (radialBudget ((Poly.num c (x := 64) (by decide)).mul (Poly.le r))
      (by decide)).trans (Nat.le_self_pow (by decide) _)
  have b : P.limit ≤ c.E * c.H ^ 9 :=
    P.bar.trans (Nat.mul_le_mul_left _
      ((radialBudget (Poly.le le_rfl) (by decide)).trans (Nat.le_self_pow (by decide) _)))
  have c1 := sumBudget t.boxesCard (x.invoice z) Field.pos
  have c2 := sumBudget t.boxesCard (x.invoice z) Field.neg
  have c3 := sumBudget t.cellsCard (t.returns j) ()
  have bound : 5 * (c.E * c.H ^ 9) ≤ radius c := by
    rw [radius, mul_comm 5, mul_assoc]
    exact Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_left (c.H ^ 9) heavy).trans
        ((pow_succ c.H 9).symm.le.trans (Nat.pow_le_pow_right H (by decide))))
  apply le_trans _ bound
  unfold Protocol.window at hw
  unfold change Turn.delta
  omega

lemma up_exponent (hw : P.window x.a) (z j) :
    (x.up z j).exponent.val = x.shift z j := by
  have small := x.boundedChange hw z j
  change (t.exponent x.a (x.invoice z) (t.returns j)).val = _
  simp only [exponent, small, ↓reduceDIte]
  simp only [change, x.delta, t.roll_returns, shift]

lemma up_lines (z j) :
    (x.up z j).lines = x.net.nextLines (x.mode z) (t.mix x.i) x.a.lines := by
  change t.send x.a.lines x.net (t.pick (x.invoice z)) x.i = _
  rw [t.send_eq, x.pick]

lemma up_ext (z j) (e) :
    (x.up z j).lines.ext (air e) = (x.swap z).nextExt (x.ext e) := by
  rw [x.up_lines]
  exact (x.net.advance_nextLines (x.mode z) (t.mix x.i) x.a.lines (air e)).symm

lemma up_row (z j) :
    m.cell.row (x.up z j) (x.cells m z j) = (x.swap z).raw.digit j := by
  have g : (x.up z j).graph = (x.swap z).raw.graph := by
    change (x.net.plan (t.pick (x.invoice z))).graph = _
    rw [x.pick]
    rfl
  have a : m.cell.gate ∘ x.cells m z j = ((x.swap z).raw.digit j).gate :=
    funext (x.gate_next m z j)
  exact congrArg₂ Row.mk g a

lemma up_valid (z j) (hz : x.wins z) :
    m.cell.Valid P.after P.next (x.up z j) (x.cells m z j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [x.up_lines]
    exact x.net.thin_nextLines _ _ _ x.valid x.ok.thin
  · rw [x.up_row]
    exact (x.swap z).raw_good
  · rw [x.up_row]
    exact (x.swap z).raw.digit_small j
  · rw [x.up_row]
    exact x.load_next z hz.1
  · rw [x.up_row]
    exact x.safe_next z hz

def value (e : c.Exterior) (b : t.Branch) := m.cell.value (t.update x.a b.1) b.2.2 e

lemma value_eq (hw : P.window x.a) (e) (r : t.Play) :
    x.value m e (x.branch m r) = x.term e r.1 r.2 := by
  change m.cell.value (x.up r.1 r.2) (x.cells m r.1 r.2) e = _
  change 2 ^ (x.up r.1 r.2).exponent.val *
    ((m.cell.row (x.up r.1 r.2) (x.cells m r.1 r.2)).eval
      ((x.up r.1 r.2).lines.ext (air e)) : ℚ) = _
  erw [x.up_exponent hw, x.up_row, x.up_ext]; rfl

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
lemma near_all (e : c.Exterior) :
    NearV3 (aim c) (s.value x.a x.b e)
      (∑ b, if x.legal m b then x.value m e b else 0) := by
  by_cases hw : P.window x.a
  · simp only [legal, hw, true_and]
    have pay := sum_pay _ _ (x.left m) (fun r => x.wins r.1) (x.value m e)
    have aux := Eq.mp (congrArg (NearV3 (aim c) (s.value x.a x.b e)) pay.symm) (by
      simp_rw [x.value_eq m hw]
      rw [Fintype.sum_prod_type]
      exact x.near e hw)
    refine Eq.mp (congrArg (NearV3 _ _) (sum_congr rfl ?_)) aux
    intro b _
    split <;> rfl
  · simp only [legal, hw, false_and, ↓reduceIte, sum_const_zero]
    exact x.ok.far e (le_of_not_ge hw)

lemma legal_ok (b) (h : x.legal m b) :
    m.cell.Valid P.after P.next (t.update x.a b.1) b.2.2 := by
  rw [h.2.2]
  exact x.up_valid m (m.decode b).1 (m.decode b).2 h.2.1

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Turn.Point

end
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/HeckeWeil/Flats/Press/Layer.
Modified for the frozen system with explicit cost and growth estimates.
https://www.apache.org/licenses/LICENSE-2.0 -/
open scoped Classical
open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.UpperFlatsV1
open Conjectures.Bsd.ShaFlatsIndstepV1



section
noncomputable section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Circuit Classical
open RadixWire
namespace Turn

variable {c : Scale} {f : Format c} (t : Turn f)

abbrev Tests := f.B ⊕ t.Boxes ⊕ t.Cells

structure Staff where
  surveyor : t.Surveyor
  cashier : t.Cashier
  builder : t.Builder

namespace Verification
open Conjectures.Bsd.FlatsIndstepDeployApiV1 (span)
open RadixWire
variable {c : Scale} {f : Format c} {t : Turn f}

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 2048 in
lemma window (P : t.Protocol) : Gates P.window (toll c 50000) := by
  let r := radius c
  let b := aim c + P.limit
  by_cases h : r ≤ b
  · exact ((Cost.const (.own (Header f)) True).congr (x' := P.window) (fun a =>
      propext (iff_true_intro (a.exponent.bound.trans h)).symm)).le (Nat.zero_le _)
  let T := Fin (2*r+1)
  let l : T := ⟨r-b, by omega⟩
  let u : T := ⟨r+b, by omega⟩
  have h₀ : Cost (.own (Header f)) (fun a => headerTuple f a) 0 := Cost.own (Header f)
  have q : Cost (.own (Header f)) (fun a => Signed.equiv r a.exponent) 0 := h₀.snd.snd
  have va := ((Cost.const _ l).pair q).map (RadixWire.Gates.fin_le _)
  have vb := (q.pair (Cost.const _ u)).map (RadixWire.Gates.fin_le _)
  have cap : SizeLog c 10004 r := radSize c
  have lg : Poly c 10006 (Nat.clog 2 (2*r+1)) :=
    (((Poly.num c (x:=2) (by decide)).log.mul cap).more).cl
  have one := Poly.one c
  have fee := ((Poly.num c (x:=8) (by decide)).mul lg).add one
  refine ((va.andProp vb).congr ?_).le ?_
  · intro a
    apply propext
    change r-b ≤ (a.exponent.val + (r:ℤ)).toNat ∧
      (a.exponent.val + (r:ℤ)).toNat ≤ r+b ↔ a.exponent.val.natAbs ≤ b
    have e : a.exponent.val.natAbs ≤ r := a.exponent.bound
    omega
  · simp only [zero_add]
    exact (Toll.plain ((fee.add fee).add one)).lim (by decide)

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 2048 in
lemma perCounter (P : t.Protocol) (k : Field) :
    Gates (fun r : t.Invoice => roll r k ≤ P.budget) (toll c 50000) := by
  have e := t.boxFoot.up (v:=500) (by decide)
  have rc := rollGates (I:=t.Boxes) (K:=Field) e k
  have rs := rollSpan (I:=t.Boxes) (K:=Field) e k
  have bound : SizeLog c 10004 P.budget :=
    ((Toll.graph_log c).mul (Poly.le (c:=c) (le_refl c.p)).log).of P.cheap
  have h := gateSpan (fun _ : t.Invoice => P.budget) (fun _ => le_rfl) bound
  have b : Poly c 10006 (max (span (fun r : t.Invoice => roll r k)) (span (fun _ : t.Invoice => P.budget))) :=
    max_le rs.out (h.limit (by decide))
  have m := Conjectures.Bsd.FlatsIndstepDeployApiV1.CostAux.leNat rc
    (Cost.const (.own t.Invoice) P.budget)
  exact m.le (((Toll.raw c 15000).add (Toll.plain
    (((Poly.num c (x:=16) (by decide)).mul b).add (Poly.one c)))).lim (by decide))

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 2048 in
lemma cut (P : t.Protocol) :
    Gates (t.within P) (toll c 60000) := by
  have a := Toll.raw c 50000
  exact (Cost.andProp (perCounter P .lo) (perCounter P .hi)).le
    (((a.add a).add (Toll.plain (Poly.one c))).lim (by decide))

variable (t : Turn f)

lemma asks : Toll c 500 (Nat.card t.Tests) := by
  change Toll c _ (Nat.card (f.B ⊕ t.Boxes ⊕ t.Cells))
  rw [Nat.card_sum,Nat.card_sum]
  exact ((Toll.base f).add (t.boxFoot.add t.cellFoot)).up (by decide)

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 2048 in
lemma space : Toll c 500 (width t.Seed) := by
  change Toll _ _ (width ((f.B → t.Measure → Fin (rad c)) ×
    (t.Boxes → Field → Fin (rad c)) × (t.Cells → Unit → Fin (rad c))))
  simp only [width_prod,width_fun,width_fin,show Nat.card Unit = 1 by simp]
  have h : Poly c 2 (Nat.clog 2 (rad c)) := (SizeLog.radBound c).cl
  have x := (Toll.base f).mul (t.measureSize.mul h)
  have y := t.boxFoot.mul (classCard.mul h)
  have z := t.cellFoot.mul ((Poly.one c).mul h)
  exact (x.add (y.add z)).up (by decide)

lemma canPay (c : Scale) {n : ℕ} (a : Toll c 500 n) : n ≤ 3 * PressStarEucl.charge c :=
  le_trans (a.shielded (by decide : 500 ≤ 1000000000)) (Nat.le_mul_of_pos_left _ (by decide))

end Verification

namespace Memory

variable {t : Turn f} {P : t.Protocol} {s : Stock f} (m : Memory P s)
variable (v : t.Staff)

def need (d : c.Dictionary) : Prop :=
  v.surveyor.Need (t.census s) d ∧ v.cashier.Need m.inspect d ∧ v.builder.Need m.construct d

lemma staff : ∃ v : t.Staff, Reserved m.n (m.n + 3) (m.need v) := by
  obtain ⟨u, hu⟩ := t.surveyor s m.n (by have := m.room; omega)
  obtain ⟨j, hj⟩ := m.cashier
  obtain ⟨k, hk⟩ := m.builder
  exact ⟨⟨u, j, k⟩, hu.and (hj.and hk)⟩

def jobs (a : Header f) (r : t.Seed) : Prop × (t.Tests → c.Job) :=
  let p := t.pattern a r.1
  (P.window a ∧ t.within P r.2.1,
    concat (t.survey s v.surveyor r.1) (concat
      (m.sell v.cashier p (t.vote r.1) r.2.1)
      (m.build v.builder p (t.pick r.2.1) r.2.2)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 2048 in
lemma gates :
    Gates (fun z : Header f × t.Seed => (t.update z.1 z.2, m.jobs v z.1 z.2))
      (3 * PressStarEucl.charge c - 1) := by
  let X := Header f × t.Seed
  have h := Cost.own X
  have sr := h.snd.fst
  have inv := h.snd.snd.fst
  have rt := h.snd.snd.snd
  have permit := (h.fst.map (Verification.window P)).andProp (inv.map (Verification.cut P))
  have vote := sr.map (t.vote_gates)
  have p := (h.fst.pair sr).map (t.pattern_gates)
  have mode := inv.map (t.pick_gates)
  have a := sr.map (t.survey_gates s v.surveyor)
  have b := (p.pair (vote.pair inv)).map (m.sell_gates v.cashier)
  have z := (p.pair (mode.pair rt)).map (m.build_gates v.builder)
  have jobs := (a.pair ((b.pair z).map concat_gates)).map concat_gates
  have update := h.map t.update_gates
  have done := update.pair (permit.pair jobs)
  refine done.le ?_
  simp only [zero_add,add_zero]
  have ct := (Toll.raw c 50000).add (Toll.raw c 60000)
  have auth := ct.add (Toll.plain (Poly.one c))
  have u := Toll.sh c 210000
  have v' := Toll.sh c 200000
  have p' := Toll.sh c 230000
  have slot := (p'.add v').add u
  have all := (Toll.sh c 240000).add (auth.add (u.add (slot.add slot)))
  have e := all.shielded (v:=1000000000) (by decide)
  have pos : 0 < toll c (shield 1000000000) := Caps.poll_pos c _
  unfold PressStarEucl.charge
  omega

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 2048 in
lemma uses (x : Point P s) (b) (h : x.legal m b) (a) :
    (∑ k, ((m.jobs v x.a b.1).2 k).uses a) ≤ 3 * rent c := by
  have e : b.1.1 = x.summary := congrArg (fun z => z.1.1) h.2.2
  simp only [jobs, e]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  exact le_trans (Nat.add_le_add (t.survey_uses s _ _ _)
    (Nat.add_le_add (m.sell_uses _ _ _ _ _) (x.build_uses m _ _ _ _))) (by omega)

private lemma verifyGate {A B : Prop} {q : ℚ} (h : A → q = yes B) :
    yes A * q = yes (A ∧ B) := by
  by_cases a : A
  · rw [h a, yes_and]
  · simp [yes, a]

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 2048 in
lemma correct (x : Point P s) (d e u)
    (hv : m.need v d) (see : x.b = s.tape.get u)
    (r : t.Seed) (sb : t.BoxFile) (sc : t.CellFile)
    (hb : m.saved.get u = sb) (hc : m.cell.tape.get u = sc) :
    audit d e u (m.jobs v x.a r) = yes (x.legal m (r, sb, sc)) := by
  let z := m.tickets sb
  let j := m.digits sc
  let sellOK := x.auction.accepts z ∧ r.2.1 = x.invoice z ∧ sb = x.boxes m z
  let builtOK := sc = x.cells m z j ∧ r.2.2 = t.returns j
  have eq : x.legal m (r, sb, sc) ↔
      (P.window x.a ∧ t.within P r.2.1) ∧
      (r.1 = x.summary ∧ sellOK ∧ builtOK) := by
    change P.window x.a ∧ x.wins z ∧
      (r, sb, sc) = ((x.summary, x.invoice z, t.returns j), x.boxes m z, x.cells m z j) ↔ _
    rcases r with ⟨q, i, k⟩
    simp only [Prod.mk.injEq, sellOK, builtOK, ← x.within]
    constructor
    · rintro ⟨w, ⟨a, b⟩, ⟨qv, iv, kv⟩, bv, cv⟩
      exact ⟨⟨w, by rw [iv]; exact b⟩, qv, ⟨a, iv, bv⟩, cv, kv⟩
    · rintro ⟨⟨w, b⟩, qv, ⟨a, iv, bv⟩, cv, kv⟩
      exact ⟨w, ⟨a, by rw [← iv]; exact b⟩, ⟨qv, iv, kv⟩, bv, cv⟩
  rw [eq, jobs, audit_eq, verdict_concat, verdict_concat,
    x.verified _ _ _ _ hv.1 see]
  refine verifyGate fun _ => verifyGate fun h => ?_
  rw [h]
  change verdict d e u (m.sell _ x.net x.i _) *
    verdict d e u (m.build _ x.net _ _) = _
  rw [x.sold m _ _ _ _ hv.2.1 see sb hb z rfl]
  refine verifyGate fun ok => ?_
  rw [ok.2.1, x.pick]
  exact x.built m _ _ _ _ hv.2.2 z (hb.trans ok.2.2) sc hc j rfl _

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 2048 in
def draft :
    Draft (s.stage P.before P.limit) (m.cell.stage P.after P.next) where
  Seed := t.Seed
  Secret := t.Secret
  Index := t.Tests
  tape := m.tape
  need := m.need v
  valid a b i j := ∀ h, Point.legal ⟨a, b, h⟩ m (i, j)
  info := t.update
  hide _ j := j.2
  jobs := m.jobs v

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 2048 in
lemma valid_iff (x : Point P s) (i j) :
    (m.draft v).valid x.a x.b i j ↔ x.legal m (i, j) :=
  ⟨fun h => h x.ok, fun h _ => h⟩

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 2048 in
lemma sound (res : Reserved m.n (m.n + 3) (m.need v)) :
    (m.draft v).Sound m.n 3 (aim c) where
  width_le := Verification.canPay c (Verification.space t)
  count := Verification.canPay c (Verification.asks t)
  before := m.before
  after := m.after
  dict := res
  gates := m.gates v
  view _ := rfl
  ok a b i j h k := Point.legal_ok ⟨a, b, h⟩ m (i, j) (k h)
  load a b i j p h k := m.uses v ⟨a, b, h⟩ (i, j) (k h) p
  test a u i d e h need := by
    let x : Point P s := ⟨a, s.tape.get u, h⟩
    change audit d e u (m.jobs v a i) = yes ((m.draft v).valid x.a x.b i _)
    rw [m.valid_iff]
    exact m.correct v x d e u need rfl i _ _ rfl rfl
  near a b e h := by
    let x : Point P s := ⟨a, b, h⟩
    have g := x.near_all m e
    rw [Fintype.sum_prod_type] at g
    refine Eq.mp (congrArg (NearV3 _ _) (sum_congr rfl fun i _ => sum_congr rfl ?_)) g
    intro j _
    change _ = (m.draft v).pay x.a x.b e i j
    by_cases q : x.legal m (i, j)
    · rw [Draft.pay, ite_eq_left ((m.valid_iff v x i j).mpr q), ite_eq_left q]
      rfl
    · rw [Draft.pay, ite_eq_right (mt (m.valid_iff v x i j).mp q), ite_eq_right q]

end Memory

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 2048 in
theorem layer (P : t.Protocol) (s : Stock f) (n : ℕ) (room : n + 3 ≤ c.p) :
    ∃ s' : Stock t.next,
      Advance (s.stage P.before P.limit) (s'.stage P.after P.next) n 3 := by
  obtain ⟨m, rfl⟩ := memory P s n room
  obtain ⟨v, hv⟩ := m.staff
  exact ⟨m.cell, m.draft v, m.sound v hv⟩

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Turn
end
end
end
