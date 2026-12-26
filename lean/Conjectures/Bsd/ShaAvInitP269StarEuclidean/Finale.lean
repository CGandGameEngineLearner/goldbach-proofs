import Mathlib
import Conjectures.Bsd.ShaAvInitP269StarEuclidean.Compression
import Conjectures.Bsd.ShaAvInitP269StarEuclidean.Encoding

section
/- SPDX-License-Identifier: Apache-2.0
Adapted to the registered Euclidean induction interfaces from
openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2.
OAI/NumberTheory/HeckeWeil/Flats/Press/
Index, Ribbon.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.UpperFlatsV1
open Conjectures.Bsd.ShaFlatsIndstepV1

section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Circuit Classical

variable {c : Scale}

namespace Format

variable (f : Format c)

/-- Cable family by base and outgoing direction. -/
abbrev Arc := f.B × f.D

/-- Claimed width totals per arc. -/
abbrev Totals := Form c f.B f.D

/-- One offset per outgoing direction. -/
abbrev Locator := f.D → Span f.X (f.loadCap + 1)

/-- Extended header. -/
abbrev Front := Header f × f.Totals

end Format

namespace Format
variable (f : Format c)

lemma dBound : Poly c 1 (Nat.card f.D.ty) := Poly.le (f.dirs.trans (Caps.Mp c))
lemma arBound : Toll c 402 (Nat.card f.Arc) := by
  rw [Arc,Nat.card_prod]
  exact (Toll.base f).mul f.dBound

lemma loadBound : Poly c 2002 f.loadCap :=
  (Poly.le f.early).mul (Poly.shr le_rfl)

lemma qFactor : Nat.card f.X * c.p ^ 1980 ≤ c.q := by
  rw [show Nat.card f.X = 2 ^ f.n * 2 ^ lo c by
        rw [Format.X,Lane,Nat.card_prod,card_vector,card_vector],
      c.p_eq,←pow_mul,←pow_add,←pow_add,c.q_pow]
  apply Scale.expLe
  have h := f.high
  unfold lo hi block Scale.qLog
  unfold hi at h
  rw [shield_eq]
  have := c.levels.j
  have := c.dH_eq
  omega

lemma busX : Nat.card f.X ≤ c.q / c.p ^ shield 300 := by
  rw [shield_eq,Nat.le_div_iff_mul_le (pow_pos (Poly.pos _) _)]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Poly.pos c) (by decide))).trans f.qFactor

lemma sum_load : Nat.card f.X * f.loadCap ≤ c.q * c.p ^ 22 := by
  apply (Nat.mul_le_mul_left _ f.loadBound.out).trans
  rw [show c.p ^ 2002 = c.p ^ 1980 * c.p ^ 22 from pow_add c.p 1980 22, ←mul_assoc]
  exact Nat.mul_le_mul_right _ f.qFactor

lemma radCap (c : Scale) : c.q * c.p ^ 22 < rad c := by
  rw [rad,c.H_eq,c.p_eq,c.q_pow,←pow_mul,←pow_add,←pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  unfold Scale.qLog
  have := c.levels.j
  have := c.dH_eq
  have := c.levels.p
  have := c.bit_bound
  omega

lemma locatorSize : width f.Locator ≤ word c := by
  have hX := (SizeLog.chunk c).of (f.busX.trans (Nat.div_le_self _ _))
  have h : SizeLog c 3 (f.loadCap + 1) := by
    have a : SizeLog c 2 f.loadCap := by
      apply SizeLog.of _ f.loadBound.out
      rw [c.p_eq,←pow_mul]
      have b : Poly c 2 (c.dp * 2002) :=
        (Poly.le (Poly.dp c)).mul (Poly.num c (by decide))
      exact b.exp
    exact a.more
  change width (f.D.ty → Fin (Nat.card f.X * (f.loadCap + 1) + 1)) ≤ _
  rw [width_fun,width_fin,word]
  exact (f.dBound.mul (hX.mul h).more.cl).shielded (by decide)

lemma reportSize : Poly c 3 (width (Report c f.D)) := by
  change Poly c _ (width (f.D.ty → Fin (c.H ^ 8)))
  rw [width_fun,width_fin]
  exact f.dBound.mul (SizeLog.radBound c).cl

lemma totalsSize : Toll c 404 (width f.Totals) := by
  change Toll c _ (width (f.B → Report c f.D))
  rw [width_fun]
  exact (Toll.base f).mul f.reportSize

end Format

/-- Static parameters of indexing; `p` where to put the offset file. -/
structure Index (f : Format c) where
  s : Stock f
  w : Weight
  p : Placement c f.B

namespace Index

/-- Encode offsets. -/
def enc (f : Format c) : f.Locator ↪ Word c :=
  (file_encode (short_of_width _ _ f.locatorSize)).some

/-- Decode offsets. -/
def dec (f : Format c) := Function.invFun (enc f)

lemma dec_enc (f : Format c) (l : f.Locator) : dec f (enc f l) = l :=
  Function.leftInverse_invFun (enc f).injective _

variable {f : Format c} (k : Index f)

/-- Cable width from metadata (clipped). -/
def len (m : Word c) (d : f.D) : Fin (f.loadCap + 1) :=
  ⟨min ((k.s.gate m).w (d, false)) f.loadCap, by omega⟩

/-- Widths by lane on arc (clipped). -/
def stripe (b : f.File) (e : f.Arc) (i : f.X) := k.len (b (e.1, i)) e.2

/-- Canonical offset file. -/
def offsets (b : f.File) : f.File :=
  fun z => enc f (fun d => spool (k.stripe b (z.1, d)) z.2)

/-- Canonical totals. -/
def totals (b : f.File) : f.Totals := fill c fun z d => (k.len (b z) d).val

lemma totals_eq (b : f.File) (v : f.B) (d : f.D) :
    (k.totals b v d).val = ∑ i, (k.len (b (v, i)) d).val :=
  fill_eq _ _ _ _ (by
    have a : ∑ y, (k.len (b (v,y)) d).val ≤ Nat.card f.X * f.loadCap := by
      simpa only [sum_const,card_univ,smul_eq_mul,Nat.card_eq_fintype_card] using
        (sum_le_sum (s := univ) fun y _ => Nat.le_of_lt_succ (k.len (b (v,y)) d).isLt)
    exact (a.trans f.sum_load).trans_lt (Format.radCap c))

/-- Final exponent window. -/
def window (a : Header f) : Prop :=
  a.exponent.val.natAbs < aim c + target c

/-- Canonical indexing within window. -/
def fit (a : Header f) (b : f.File) (t : f.Totals) (z : f.File) : Prop :=
  window a ∧ z = k.offsets b ∧ t = k.totals b

/-- Tape for offset file. -/
def tape := k.p.tape k.s.o

/-- Indexed row stage. -/
abbrev stage : Stage c where
  Public := f.Front
  Local := f.File × f.File
  view u := (k.s.tape.get u, k.tape.get u)
  ok a b := k.s.Valid k.w (target c) a.1 b.1 ∧ k.fit a.1 b.1 a.2 b.2
  value a b := k.s.value a.1 b.1

/-- A valid indexed leaf. -/
structure Point where
  front : f.Front
  files : f.File × f.File
  ok : k.stage.ok front files

/-- Single lane's check and contribution to reported totals. -/
def check (i : f.X) (m l z y : Word c) : Mark f.D :=
  (z = enc f (fun d => spool.step i (dec f y d) (k.len l d)),
    fun d => (k.len m d).val)

/-- Lane mark on actual files. -/
def checks (b z : f.File) (v : f.B) (i : f.X) :=
  k.check i (b (v, i)) (b (v, spool.prev i)) (z (v, i)) (z (v, spool.prev i))

lemma spec (b z : f.File) (t : f.Totals) :
    (∀ v, Claims (k.checks b z v) (t v)) ↔ z = k.offsets b ∧ t = k.totals b := by
  rw [claims_iff _ (k.totals b) (k.totals_eq b)]
  refine and_congr_left' ?_
  rw [Prod.forall]
  simp only [checks, check]
  constructor
  · intro h
    funext ⟨v, i⟩
    have e (d) := spool.unique (k.stripe b (v, d)) (fun i => dec f (z (v, i)) d)
      (fun i => by rw [h v i, dec_enc]; rfl) (spool.prev i)
    rw [h v i]
    exact congrArg (enc f) (funext fun d => by rw [e]; exact spool.step_eq ..)
  · rintro rfl v i
    simp only [offsets, dec_enc]
    exact congrArg (enc f) (funext fun d => (spool.step_eq ..).symm)

/-- Lap on two chunks (row metadata and offsets). -/
def test (_ : Unit) (i : f.X) (box : Bool → Bits c.q) : Mark f.D :=
  k.check i (k.s.o.see (box false) i) (k.s.o.see (box false) (spool.prev i))
    (k.s.o.see (box true) i) (k.s.o.see (box true) (spool.prev i))

lemma test_read (a : Unit) (i : f.X) (label : Bool → c.Size) :
    Read (fun x => k.test a i (x ∘ label)) (fun _ => probe c) :=
  ((((k.s.o.read (label false) i).pair (k.s.o.read _ _)).pair
    ((k.s.o.read _ _).pair (k.s.o.read _ _))).map
      (fun p => k.check i p.1.1 p.1.2 p.2.1 p.2.2)).le fun _ => by
        have h : Poly c 128 (word c) := Poly.shr le_rfl
        exact ((h.add h).add (h.add h)).shielded (by decide)

/-- Chunks for indexing jobs. -/
def src (v : f.B) (b : Bool) := if b then k.p.loc v else k.s.p.loc v

/-- Protocol: one job per base verifies canonical extension; public window filter. -/
abbrev draft (w : Validator c Unit Bool f.D) :
    Draft (k.s.stage k.w (target c)) k.stage where
  Seed := f.Totals
  Secret := f.File
  Index := f.B
  tape := k.tape
  need := w.Need k.test
  valid := k.fit
  info := Prod.mk
  hide := Prod.mk
  jobs a t := (window a, w.jobs (fun _ => ()) t k.src)

variable (w : Validator c Unit Bool f.D)

private lemma sign_window {M : ℕ} (e : ℕ) :
    Gates (fun s : Signed M => s.val.natAbs < e)
      (2 * (8 * Nat.clog 2 (2*M+1) + 1) + 1) := by
  let T := Signed M
  let N := 2*M+1
  let D := Deck.own T
  let x := Signed.equiv M
  have first : Cost D (fun p => x p) 0 := Cost.own T
  by_cases k : e = 0
  · subst e
    exact ((Cost.const _ False).congr (fun s => propext (by simp))).le (Nat.zero_le _)
  by_cases h : M < e
  · exact ((Cost.const _ True).congr
      (fun s => propext (iff_true_intro (s.bound.trans_lt h)).symm)).le (Nat.zero_le _)
  let l : Fin N := ⟨M-e+1,by unfold N;omega⟩
  let u : Fin N := ⟨M+e-1,by unfold N;omega⟩
  have low := ((Cost.const D l).pair first).map (RadixWire.Gates.fin_le N)
  have high := (first.pair (Cost.const D u)).map (RadixWire.Gates.fin_le N)
  refine ((low.andProp high).congr ?_).le (by unfold N;omega)
  intro s
  apply propext
  change (l.val ≤ (x s).val ∧ (x s).val ≤ u.val) ↔ _
  have hs := s.bound
  simp only [l,x,u,Signed.equiv,Equiv.coe_fn_mk]
  omega

private lemma window_gate (f : Format c) :
    Gates (window (f := f)) (c.p ^ 11000) := by
  have h : Cost (.own (Header f)) (fun a => headerTuple f a) 0 := Cost.own _
  have b := (((Poly.num c (x := 2) (by decide)).log.mul (Seed.radiusSize c)).more).cl
  have v := (Poly.num c (x := 2) (by decide)).mul
    (((Poly.num c (x := 8) (by decide)).mul b).add (Poly.one c))
  exact (h.snd.snd.map (sign_window (aim c + target c))).le
    (by rw [zero_add];exact (v.add (Poly.one c)).limit (by decide))

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2200000 in

lemma gates : Gates (k.draft w).plan (charge c - 1) := by
  change Gates (fun p : Header f × f.Totals =>
    ((p.1, p.2), window p.1, w.jobs (fun _ => ()) p.2 k.src)) _
  have ht : Poly c 0 (width Unit) := by
    rw [Poly,pow_zero]
    change Nat.card Empty ≤ _
    simp
  have hh : 2 * width (Unit × Report c f.D) ≤ c.h := by
    rw [width_prod,c.h_eq,shield_eq]
    exact ((Poly.num c (x := 2) (by decide)).mul (ht.add f.reportSize)).limit (by decide)
  have gw := w.jobs_gates (I := f.B) hh ((baseSpace f).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Poly.pos c) (by decide))))
  let D := Deck.own (Header f × f.Totals)
  have a := Cost.own (Header f × f.Totals)
  have b := a.fst.map (window_gate f)
  have z := ((Cost.const D (fun _ : f.B => ())).pair
    (a.snd.pair (Cost.const D k.src))).map gw
  refine (a.pair (b.pair z)).le ?_
  simp only [zero_add,add_zero]
  apply Nat.le_sub_of_add_le
  exact (((Toll.plain (Poly.unit c 11000)).add (Toll.sh c 200000)).add
    (Toll.plain (Poly.one c))).shielded (by decide)

lemma advance {n} (hn : n < c.p) (start : k.p.start = floorAt c n) :
    Advance (k.s.stage k.w (target c)) k.stage n 1 := by
  obtain ⟨w, hw⟩ := Validator.build k.test k.test_read f.busX
    (f.dBound.shielded (by decide)) (by simp)
    (by rw [show Nat.card Bool = 2 by simp,Scale.maxInputs];
        exact (Poly.num c (by decide)).shielded (by decide)) hn
  refine ⟨k.draft w, {
    width_le := show width f.Totals ≤ _ from by rw [one_mul]; exact f.totalsSize.shielded (by decide)
    count := show Nat.card f.B ≤ _ from by rw [one_mul]; exact (Toll.base f).shielded (by decide)
    before := ?_
    after := start ▸ k.p.after k.s.o
    dict := hw
    gates := by rw [one_mul]; exact k.gates _
    view _ := rfl
    ok _ _ _ _ := And.intro
    load := ?_
    test := ?_
    near := ?_
  }⟩
  · rw [show floorAt c (n + 1) = k.p.start + strip c by rw [start]; simp [floorAt, add_mul]]
    exact k.p.before k.s.o
  · intro a b t z p _ _
    change (∑ v, (w.job () (t v) (k.src v)).uses p) ≤ _
    simp only [Validator.uses, Fintype.sum_bool, src, ite_true, ite_false, Bool.false_eq_true,
      sum_add_distrib]
    apply (add_le_add (k.p.charge p) (k.s.p.charge p)).trans
    rw [one_mul,rent,Nat.le_div_iff_mul_le (pow_pos (Poly.pos c) 5),←mul_two,mul_assoc]
    apply le_trans _ (Nat.div_mul_le_self (c.T ^ 2) (c.p ^ 13))
    exact Nat.mul_le_mul_left _ (((Poly.num c (x := 2) (by decide)).mul
      (Poly.unit c 5)).limit (by decide))
  · intro a u t d x _ need
    change w.Need k.test d at need
    change audit d x u (window a, w.jobs (fun _ => ()) t k.src) =
      yes (k.fit a (k.s.tape.get u) t (k.tape.get u))
    rw [audit_eq, need.eval _ _ _ _ _ (k.checks (k.s.tape.get u) (k.tape.get u))
      (fun _ _ => rfl), spec, ← yes_and]
    rfl
  · intro a b x ok
    simp only [Draft.pay, draft, fit]
    by_cases h : window a
    · simp only [h, true_and, ite_and, sum_ite_eq', mem_univ, ↓reduceIte]
      exact NearV3.refl _
    · simp only [h, false_and, ite_false, sum_const_zero]
      exact Stock.Valid.far ok _ (not_lt.mp h)

/-- Claimed arc width. -/
def claim (a : f.Front) (e : f.Arc) := (a.2 e.1 e.2).val

/-- Total claimed width. -/
def total (a : f.Front) := ∑ e, claim a e

namespace Point

variable {k : Index f} (x : k.Point)

/-- Indexed leaf's row. -/
def row : f.Row := k.s.row x.front.1 x.files.1

lemma W : x.row.web.W ≤ target c := x.ok.1.W

lemma window : window x.front.1 := x.ok.2.1

/-- Cable widths by lane. -/
def bits (e : f.Arc) := k.stripe x.files.1 e

lemma bits_eq (e : f.Arc) (i) : (x.bits e i).val = x.row.width ((e.1, i), e.2) :=
  min_eq_left ((x.row.web.load_one _ _).trans (x.ok.1.load _))

lemma bits_sum (e : f.Arc) : ∑ i, (x.bits e i).val = claim x.front e := by
  rw [claim, x.ok.2.2.2, totals_eq]; rfl

lemma offset (e : f.Arc) (i) :
    dec f (x.files.2 (e.1, i)) e.2 = spool (x.bits e) i := by
  rw [x.ok.2.2.1, offsets, dec_enc]
  rfl

lemma total_eq : total x.front = x.row.web.W := by
  rw [total, Fabric.W, Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact sum_congr rfl fun v _ => by simp only [← x.bits_sum, x.bits_eq]; exact sum_comm

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Index.Point

end

section

/-! Tape for variable-width payloads.

Given widths `w` and an injective layout of their bits in scratch, produce a `Tape` of
assignments (`page w`); `tape_get` reads a value using the `w i` bits there.
-/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Circuit

namespace Ribbon

/-- Recode bits as bounded number. -/
def codec (n : ℕ) : Bits n ≃ Fin (2 ^ n) :=
  Fintype.equivOfCardEq (by simp [Bits])

/-- Read number from first `n` bits. -/
def parse (n : ℕ) (f : ℕ → Bool) := (codec n (fun i => f i.val)).val

lemma parse_eq (n : ℕ) {f g} (h : ∀ i < n, f i = g i) : parse n f = parse n g :=
  congrArg (fun x => (codec n x).val) (funext fun i => h _ i.isLt)

variable {I : Type} [Fintype I] (w : I → ℕ)

/-- Bit vectors correspond to assignments. -/
def pack : ((Σ i, Fin (w i)) → Bool) ≃ ↥(page w) where
  toFun bits :=
    ⟨fun i => (codec _ (fun j => bits ⟨i, j⟩)).val, mem_page.mpr fun _ => Fin.isLt _⟩
  invFun p r := (codec _).symm ⟨p.1 r.1, mem_page.mp p.2 _⟩ r.2
  left_inv bits := by funext r; simp
  right_inv p := Subtype.ext (funext fun i => congrArg Fin.val
    ((codec _).apply_symm_apply ⟨p.1 i, mem_page.mp p.2 _⟩))

variable {c : Scale} (loc : I → ℕ → SiteBit c)

/-- Distinct scratch bit per payload bit. -/
def Injective : Prop :=
  ∀ i j, ∀ a < w i, ∀ b < w j, loc i a = loc j b → i = j ∧ a = b

/-- Tape of assignments using bit layout. -/
def tape (inj : Injective w loc) : Tape c ↥(page w) where
  I := Σ i, Fin (w i)
  project := pack w
  loc := {
    toFun r := loc r.1 r.2
    inj' := by
      rintro ⟨i, a⟩ ⟨j, b⟩ e
      obtain ⟨rfl, h⟩ := inj i j _ a.isLt _ b.isLt e
      rw [Fin.ext h]
  }

variable (inj : Injective w loc)

lemma tape_fee : (tape w loc inj).fee = ∑ i, w i := by simp [tape, Tape.fee]

lemma tape_get (u) (i) : ((tape w loc inj).get u).val i =
    parse (w i) (fun a => u (loc i a).1 (loc i a).2) := rfl

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Ribbon

end



/- SPDX-License-Identifier: Apache-2.0
Adapted to the registered Euclidean induction interfaces from
openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2.
OAI/NumberTheory/HeckeWeil/Flats/Press/
Package.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.UpperFlatsV1
open Conjectures.Bsd.ShaFlatsIndstepV1

section

/-! Packing cable payload into scratch addresses.

Allocate a fresh chunk interval per arc by running sums, publicly (`addr_gates`). Prove fit
and injectivity at valid leaves (`Point`), using `W` reduced to `target`; realize cable
assignment as independent tape `payload`.
-/


open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Circuit

namespace Index

variable (c : Scale)

/-- Exclusive bound on chunks per arc. -/
def limit := c.p ^ 64

/-- Chunk index or count on arc. -/
abbrev Part := Fin (limit c)

/-- Chunk by arc bit offset (wrapping). -/
def part (i : ℕ) : Part c := ⟨(i / c.q) % limit c, Nat.mod_lt _ (show 0 < limit c from pow_pos (Poly.pos c) _)⟩

/-- Bit within chunk. -/
def pin (i : ℕ) : Fin c.q := ⟨i % c.q, Nat.mod_lt _ c.q_bound⟩

/-- Scratch depth budget after reservation for tapes. -/
def room := c.innerFill - floorAt c c.p

private def spare := c.r ^ 2000

lemma spare_two : 2 ≤ spare c :=
  (show 2 ≤ 16 by decide).trans (c.r_large.trans (Nat.le_self_pow (by decide) _))

lemma spare_small : 2 * spare c ≤ c.p := by
  have h : 2 * spare c ≤ c.r ^ 2001 := by
    rw [pow_succ' c.r 2000]
    exact Nat.mul_le_mul_right _ ((show 2 ≤ 16 by decide).trans c.r_large)
  apply h.trans
  rw [c.r_eq,c.p_eq,←pow_mul]
  apply Scale.expLe
  obtain ⟨_,_,_,_,a,b,d,_⟩ := c.levels
  omega

lemma full_budget : c.innerFill * spare c = c.T ^ 2 := by
  rw [Scale.innerFill,shield_eq]
  apply Nat.div_mul_cancel
  rw [c.T_eq,c.r_eq,←pow_mul,←pow_mul]
  apply pow_dvd_pow
  obtain ⟨_,_,_,_,a,b,d,e,_,f,_⟩ := c.levels
  omega

lemma depth_budget : c.T ^ 2 ≤ room c * (2 * spare c) := by
  have he : floorAt c c.p * (2 * spare c) ≤ c.T ^ 2 := by
    rw [floorAt,strip,mul_comm c.p,mul_assoc]
    refine le_trans ?_ (Nat.div_mul_le_self (c.T ^ 2) (c.p ^ 13))
    apply Nat.mul_le_mul_left
    exact (Nat.mul_le_mul_left _ (spare_small c)).trans
      ((sq _).symm.le.trans (Nat.pow_le_pow_right (Poly.pos c) (by decide)))
  have h : room c * (2 * spare c) + floorAt c c.p * (2 * spare c) = 2 * c.T ^ 2 := by
    rw [← add_mul,room,Nat.sub_add_cancel (slot_space le_rfl),mul_left_comm, full_budget]
  omega

lemma room_pos : 0 < room c := by
  have ht : 0 < c.T ^ 2 := pow_pos c.t_pos _
  have hd := depth_budget c
  by_contra! h
  rw [show room c = 0 by omega,zero_mul] at hd
  omega

lemma target_fit : target c / c.q * c.q * (2 * spare c) ≤ c.E := by
  rw [target,shield_eq]
  refine (Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)).trans ?_
  apply le_trans (b := c.E / c.r ^ 4000 * c.r ^ 4000) _ (Nat.div_mul_le_self _ _)
  apply Nat.mul_le_mul_left
  apply (Nat.mul_le_mul_right _ (spare_two c)).trans
  rw [spare,←pow_add]

lemma full_space : 2 * c.E ≤ room c * c.pageCount * c.q * (2 * spare c) := by
  have h : 2 * c.E ≤ c.pageCount * c.T ^ 2 * c.q := by
    rw [Caps.pages]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ c.k_lower)
  apply h.trans
  calc
    _ ≤ c.pageCount * (room c * (2 * spare c)) * c.q :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (depth_budget c))
    _ = _ := by ring

/-- Placement in reserved depths, separate from all run tapes. -/
def slot (i : ℕ) : c.Inner :=
  (⟨i % c.pageCount, Nat.mod_lt _ (Conjectures.Bsd.FlatsIndstepDeployApiV1.ScaleAux.pageCount_pos c)⟩,
   ⟨floorAt c c.p + ((i / c.pageCount) % room c), by
     have := Nat.mod_lt (i / c.pageCount) (room_pos c)
     unfold room at *
     omega⟩)

lemma depth_slot (i : ℕ) : floorAt c c.p ≤ depth (slot c i) :=
  Nat.le_add_right ..

lemma slot_inj {i j} (hi : i < room c * c.pageCount) (hj : j < room c * c.pageCount)
    (e : slot c i = slot c j) : i = j := by
  have d : 0 < c.pageCount := Conjectures.Bsd.FlatsIndstepDeployApiV1.ScaleAux.pageCount_pos c
  simp only [slot, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul d).mpr hi),
    Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul d).mpr hj),
    Prod.mk.injEq, Fin.mk.injEq, add_right_inj] at e
  rw [← Nat.mod_add_div i c.pageCount, e.1, e.2, Nat.mod_add_div]

variable {c : Scale} {f : Format c}

/-- Allocate floor(arc total/q)+1 chunks. -/
def chunks (a : f.Front) (e : f.Arc) : Part c :=
  ⟨(claim a e / c.q + 1) % limit c, Nat.mod_lt _ (show 0 < limit c from pow_pos (Poly.pos c) _)⟩

/-- Cable chunk location by public allocation. -/
def addr (a : f.Front) (e : f.Arc) (i : Part c) : c.Inner :=
  slot c ((spool (chunks a) e).val + i.val)

private lemma arc_fit (f : Format c) :
    Fintype.card f.Arc * c.q * (2 * spare c) ≤ c.E := by
  rw [← Nat.card_eq_fintype_card,Format.Arc,Nat.card_prod]
  have d : c.q * c.p ^ 20 ≤ c.H := by
    rw [c.q_eq]; exact Nat.div_mul_le_self ..
  calc
    _ ≤ (c.E / c.H * c.p ^ 2 * c.p) * c.q * c.p :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul (baseSpace f)
        (f.dirs.trans (Caps.Mp c)))) (spare_small c)
    _ = c.E / c.H * (c.q * c.p ^ 4) := by ring
    _ ≤ c.E / c.H * c.H := Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Poly.pos c) (by decide))).trans d)
    _ ≤ c.E := Nat.div_mul_le_self ..

private lemma arc_space (f : Format c) :
    target c / c.q + Fintype.card f.Arc ≤ room c * c.pageCount := by
  refine le_of_mul_le_mul_right ?_ (show 0 < c.q * (2 * spare c) from Nat.mul_pos c.q_bound
    (Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide) (spare_two c))))
  rw [add_mul, ←mul_assoc _ c.q (2*spare c), ←mul_assoc _ c.q (2*spare c), ←mul_assoc _ c.q (2*spare c)]
  exact (Nat.add_le_add (target_fit c) (arc_fit f)).trans
    ((two_mul _).symm.le.trans (full_space c))

private lemma chunk_bound (f : Format c) : Nat.card f.X * f.loadCap / c.q + 1 < limit c := by
  have h := Nat.div_le_of_le_mul f.sum_load
  have e : 1 < c.p ^ 22 := one_lt_pow₀ (Poly.two c) (by decide)
  calc
    _ < c.p ^ 22 + c.p ^ 22 := Nat.add_lt_add_of_le_of_lt h e
    _ ≤ c.p ^ 22 * c.p := by rw [←mul_two];exact Nat.mul_le_mul_left _ (Poly.two c)
    _ ≤ limit c := by rw [←pow_succ];exact Nat.pow_le_pow_right (Poly.pos c) (by decide)

private lemma bound_limit (c : Scale) : Poly c 64 (limit c) := Poly.unit c _

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1200000 in
private lemma chargeSlot {σ : Type} [Finite σ] {D : Deck σ}
    {x : σ → ℕ} {m n : ℕ} (h : DigitCost c D m n x)
    (hm : m ≤ 20000) (hn : n ≤ 40000) :
    Cost D (fun p => slot c (x p)) (c.p ^ 90000) := by
  have hr : SizeLog c 10001 (c.T ^ 2) := (Caps.Tlog c).pow (Poly.num c (by decide))
  have hf : SizeLog c 10001 (floorAt c c.p) :=
    hr.of ((slot_space le_rfl).trans (Nat.div_le_self ..))
  have hq : SizeLog c 10001 (room c) := hr.of ((Nat.sub_le ..).trans (Nat.div_le_self ..))
  have b := DigitCost.constant D (Caps.page_log c)
  have first := h.remainder b
  have last := (DigitCost.constant D hf).plus ((h.quot b).remainder (DigitCost.constant D hq))
  have a := first.finite (fun p => (slot c (x p)).1) (fun _ => rfl)
  have d := last.finite (fun p => (slot c (x p)).2) (fun _ => rfl)
  refine (a.pair d).le ?_
  exact ((Poly.unit c _).add (Poly.unit c _)).limit (by omega)

set_option maxHeartbeats 2400000 in
lemma chunks_gates : Gates (chunks (f := f)) (toll c (shield 100000)) := by
  let D := Deck.own f.Front
  letI : Finite f.Front := Bus.finite _
  have a : Cost D (chunks (f := f)) (Nat.card f.Arc * c.p ^ 1000) := by
    apply Cost.piConst
    intro e
    have hc : Cost D (fun p => claim p e) 0 :=
      (((Cost.own f.Front).snd.eval e.1).eval e.2).map (RadixWire.Gates.fin_val _)
    have u := DigitCost.wire hc (SizeLog.radBound c)
      (fun p => (p.2 e.1 e.2).isLt)
    have z := ((u.quot (DigitCost.constant _ (SizeLog.chunk c))).plus
      (DigitCost.constant _ (Poly.one c).log)).remainder
        (DigitCost.constant D (bound_limit c).log)
    have hx := z.finite (fun p => chunks p e) (fun _ => rfl)
    exact hx.le (Nat.pow_le_pow_right (Poly.pos c) (by decide))
  exact a.le ((f.arBound.mul (Poly.unit c 1000)).shielded (by decide))

private lemma offset_cost :
    Gates (@spool f.Arc _ (limit c)) (toll c 170000) := by
  have mk : Gates (fun x : f.Arc → Fin (limit c) => fun i => ((),x i)) 0 :=
    Cost.piZero fun i => (Cost.const _ ()).pair ((Cost.own _).eval i)
  have h := mk.comp (Conjectures.Bsd.FlatsIndstepDeployApiV1.Seg.offset_gates
    (ι := f.Arc) (α := Unit) (d := limit c))
  refine h.le ?_
  rw [zero_add]
  have u : Poly c 0 (width Unit) := by
    change Nat.card Empty ≤ c.p ^ 0
    simp
  exact (Toll.sort (f.arBound.up (by decide))
    ((u.add (bound_limit c).log.cl).up (by decide)) (by decide)).out

set_option maxHeartbeats 2200000 in
private lemma slots_cost :
    Gates (fun k : f.Arc → Span f.Arc (limit c) => fun (e : f.Arc) (i : Part c) =>
      slot c ((k e).val + i.val)) (toll c 300000) := by
  let T := f.Arc → Span f.Arc (limit c)
  let D := Deck.own T
  have b : SizeLog c 10004 (Nat.card f.Arc * limit c + 1) :=
    ((f.arBound.mul (bound_limit _)).add (Toll.plain (Poly.one c))).budget_log (by decide)
  have h : Cost D (fun k => fun e i => slot c ((k e).val + (i : Part c).val))
      (Nat.card f.Arc * (Nat.card (Part c) * c.p ^ 90000)) := by
    apply Cost.piConst
    intro e
    apply Cost.piConst
    intro i
    have x : Cost D (fun p => (p e).val) 0 :=
      ((Cost.own T).eval e).map (RadixWire.Gates.fin_val _)
    have y := (DigitCost.wire x b (fun p => (p e).isLt)).plus
      (DigitCost.constant D ((bound_limit c).of i.isLt.le).log)
    exact chargeSlot y (by decide) (by decide)
  refine h.le ?_
  rw [Part,Nat.card_fin]
  exact (f.arBound.mul ((bound_limit c).mul (Poly.unit c 90000))).lim (by decide)

lemma addr_gates : Gates (addr (f := f)) (toll c (shield 10000000)) := by
  have h := ((chunks_gates (f := f)).comp offset_cost).comp slots_cost
  exact h.le ((((Toll.sh c 100000).add (Toll.raw c 170000)).add
    (Toll.raw c 300000)).shielded (by decide))

namespace Point

variable {k : Index f} (x : k.Point)

lemma chunks_eq (e : f.Arc) :
    (chunks x.front e).val = claim x.front e / c.q + 1 :=
  Nat.mod_eq_of_lt (by
    rw [← x.bits_sum]
    have h : (∑ i, (x.bits e i).val) ≤ Nat.card f.X * f.loadCap := by
      simpa only [sum_const,card_univ,smul_eq_mul,Nat.card_eq_fintype_card] using
        (sum_le_sum (s := univ) fun i _ => Nat.le_of_lt_succ (x.bits e i).isLt)
    exact (Nat.add_le_add_right (Nat.div_le_div_right h) _).trans_lt (chunk_bound f))

lemma chunks_sum : (∑ e, (chunks x.front e).val) ≤ room c * c.pageCount := by
  calc
    _ ≤ total x.front / c.q + Fintype.card f.Arc := by
      simp only [x.chunks_eq, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one, total, add_le_add_iff_right]
      rw [Nat.le_div_iff_mul_le c.q_bound, sum_mul]
      exact sum_le_sum fun _ _ => Nat.div_mul_le_self ..
    _ ≤ _ := by rw [x.total_eq]; exact (Nat.add_le_add_right (Nat.div_le_div_right x.W) _).trans (arc_space f)

lemma addr_inj {e e'} {i j : Part c}
    (hi : i < chunks x.front e) (hj : j < chunks x.front e')
    (h : addr x.front e i = addr x.front e' j) : e = e' ∧ i = j := by
  have small (e) (i : Part c) (hi : i < chunks x.front e) :
      (spool (chunks x.front) e).val + i.val < room c * c.pageCount :=
    ((Nat.add_lt_add_left hi _).trans_le (spool.fits _ e)).trans_le x.chunks_sum
  obtain ⟨he, eq⟩ := spool.inj (chunks x.front) hi hj
    (slot_inj c (small _ _ hi) (small _ _ hj) h)
  exact ⟨he, Fin.ext eq⟩

/-- Bit index within the arc. -/
def off (e : f.Arc) (i : f.X) (j : ℕ) :=
  (spool (x.bits e) i).val + j

lemma part_valid (e : f.Arc) (i : f.X) (j : ℕ)
    (h : j < x.row.width ((e.1, i), e.2)) :
    part c (x.off e i j) < chunks x.front e ∧
    (part c (x.off e i j)).val = x.off e i j / c.q := by
  have small : x.off e i j / c.q < (chunks x.front e).val := by
    rw [x.chunks_eq, Nat.lt_succ_iff, ← x.bits_sum]
    apply Nat.div_le_div_right
    rw [← x.bits_eq e] at h
    exact (Nat.add_le_add_left h.le _).trans (spool.fits _ _)
  have he := Nat.mod_eq_of_lt (small.trans (chunks x.front e).isLt)
  exact ⟨he.trans_lt small, he⟩

/-- Location of one payload bit. -/
def loc (z : Cable f.D f.B f.X) (j : ℕ) : SiteBit c :=
  let e := (z.1.1, z.2)
  let n := x.off e z.1.2 j
  (addr x.front e (part c n), pin c n)

lemma inj : Ribbon.Injective x.row.width x.loc := by
  rintro ⟨⟨v, i⟩, d⟩ ⟨⟨v', i'⟩, d'⟩ j hj j' hj' h
  simp only [loc, pin, Prod.mk.injEq, Fin.mk.injEq] at h
  have a := x.part_valid (v, d) i j hj
  have b := x.part_valid (v', d') i' j' hj'
  obtain ⟨he, p⟩ := x.addr_inj a.1 b.1 h.1
  cases he
  have n : x.off (v, d) i j = x.off (v, d) i' j' := by
    rw [← Nat.mod_add_div (x.off (v, d) i j) c.q, h.2, ← a.2, p, b.2, Nat.mod_add_div]
  rw [← x.bits_eq (v, d)] at hj hj'
  obtain ⟨rfl, rfl⟩ := spool.inj _ hj hj' n
  exact ⟨rfl, rfl⟩

/-- Cable tape for leaf. -/
def payload : Tape c ↥(x.row.input) := Ribbon.tape _ _ x.inj

lemma fee : x.payload.fee = x.row.web.W :=
  (Ribbon.tape_fee _ _ x.inj).trans (Fintype.sum_prod_type _)

lemma after {n} (h : n ≤ c.p) : x.payload.After (floorAt c n) :=
  fun _ => (Nat.mul_le_mul_right _ h).trans (depth_slot ..)

lemma get (u z) : (x.payload.get u).val z =
    Ribbon.parse (x.row.width z) (fun j => u (x.loc z j).1 (x.loc z j).2) := rfl

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Index.Point

end



/- SPDX-License-Identifier: Apache-2.0
Adapted to the registered Euclidean induction interfaces from
openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2.
OAI/NumberTheory/HeckeWeil/Flats/Press/
Bench, Meter.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.UpperFlatsV1
open Conjectures.Bsd.ShaFlatsIndstepV1

section


open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Circuit Classical

variable {c : Scale}

namespace Format

variable (f : Format c)

/-- Incident arc side. -/
abbrev Side := Port f.D

/-- Line slot. -/
abbrev Jack := Vec f.n × f.J

/-- Input names for evaluation job. -/
abbrev Name := Unit ⊕ f.Side ⊕ f.Jack ⊕ (f.Side × Index.Part c)

lemma sideCap : Poly c 2 (Nat.card f.Side) := by
  rw [Side,Port,Nat.card_prod,show Nat.card Bool = 2 by simp]
  exact f.dBound.mul (Poly.num c (by decide))
lemma jackCap : Poly c 21 (Nat.card f.Jack) := by
  have h : Poly c 20 (Nat.card (Vec f.n)) := by
    rw [card_vector]
    apply Poly.of (Poly.unit c 20)
    rw [c.p_eq, ←pow_mul,mul_comm c.dp]
    exact Scale.expLe f.high
  rw [Jack,Nat.card_prod]
  exact h.mul (Poly.le (f.slots.trans f.early))
lemma nameCap : Poly c 69 (Nat.card f.Name) := by
  rw [Name,Nat.card_sum,Nat.card_sum,Nat.card_sum,Nat.card_prod f.Side (Index.Part c),
    Index.Part,Nat.card_fin,show Nat.card Unit = 1 by simp]
  exact (Poly.one c).add (f.sideCap.add (f.jackCap.add (f.sideCap.mul (Poly.unit c 64))))

lemma x_width : Poly c 2 (width f.X) := by
  change Poly c _ (width (Vec f.n × Vec (lo c)))
  rw [width_prod,Circuit.width_vec,Circuit.width_vec]
  have a : f.n ≤ c.dH := by
    have b := f.high
    unfold hi at b
    have := c.levels.j
    have := c.dH_eq
    omega
  have b : lo c ≤ c.dH := (Nat.sub_le ..).trans (Nat.sub_le ..)
  exact (Poly.le (a.trans (Poly.dpH c))).add (Poly.le (b.trans (Poly.dpH c)))

end Format

namespace Index

variable (f : Format c)

/-- Data for key: shifts to source lane, exterior presences/shifts, chunk counts. -/
structure Panel where
  turn : f.Side → f.X
  ext : f.Jack → Option (Stripe c)
  want : f.Side → Part c

def panelTuple : Panel f ≃ (f.Side → f.X) × (f.Jack → Option (Stripe c)) × (f.Side → Part c) where
  toFun w := (w.turn,w.ext,w.want)
  invFun p := ⟨p.1,p.2.1,p.2.2⟩
  left_inv w := rfl
  right_inv p := rfl

instance : Bus (Panel f) := Bus.equiv (panelTuple f)
instance : Finite (Bus.Pin (Panel f)) :=
  inferInstanceAs (Finite (Bus.Pin ((f.Side → f.X) × (f.Jack → Option (Stripe c)) × (f.Side → Part c))))

lemma panel_width : Poly c 68 (width (Panel f)) := by
  change Poly c _ (width ((f.Side → f.X) × (f.Jack → Option (Stripe c)) × (f.Side → Part c)))
  rw [width_prod,width_prod,width_fun,width_fun,width_fun,widthOption]
  have q : Poly c 1 (width (Stripe c)) := by
    rw [show width (Stripe c) = lo c from Circuit.width_vec _]
    exact Poly.le ((Nat.sub_le ..).trans ((Nat.sub_le ..).trans (Poly.dpH c)))
  have u : Poly c 64 (width (Part c)) := by
    rw [show width (Part c) = Nat.clog 2 (limit c) from width_fin _]
    exact (Poly.unit c 64).log.cl
  exact (f.sideCap.mul f.x_width).add
    ((f.jackCap.mul (q.add (Poly.one c))).add (f.sideCap.mul u))

variable {f : Format c}

/-- Row file input. -/
def main : f.Name := .inl ()

/-- Offset file input. -/
def index (p : f.Side) : f.Name := .inr (.inl p)

/-- Exterior input name. -/
def line (j : f.Jack) : f.Name := .inr (.inr (.inl j))

/-- Cable input name. -/
def plug (p : f.Side) (i : Part c) : f.Name := .inr (.inr (.inr (p, i)))

namespace Panel

variable (w : Panel f)

/-- Name active. -/
def on : f.Name → Prop
  | .inl _ => True
  | .inr (.inl _) => True
  | .inr (.inr (.inl j)) => (w.ext j).isSome
  | .inr (.inr (.inr (p, i))) => i < w.want p

/-- Port assignment to active names. -/
def ports : Ports c f.Name :=
  Ports.make {a | w.on a} ⟨main, mem_filter.mpr ⟨mem_univ _, trivial⟩⟩
    ((card_le_univ _).trans (by
      rw [←Nat.card_eq_fintype_card,Scale.maxInputs]
      exact f.nameCap.shielded (by decide)))

lemma live (n) : n ∈ w.ports.live ↔ w.on n := mem_filter.trans (and_iff_right (mem_univ _))

/-- Present lines. -/
def wired : Finset f.Jack := {j | (w.ext j).isSome}

lemma sum (cost : f.Name → ℕ) :
    ∑ n ∈ w.ports.live, cost n =
      cost main + (∑ p, cost (index p)) + (∑ j ∈ w.wired, cost (line j)) +
        ∑ p, ∑ i ∈ Iio (w.want p), cost (plug p i) := by
  change ∑ n ∈ {a | w.on a}, cost n = _
  have h (p) : Iio (w.want p) = ({i | i < w.want p} : Finset _) := by ext; simp
  rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [wired,h,sum_filter,Fintype.sum_prod_type,on,add_assoc,index,plug,line,main]
  simp only [univ_unique, PUnit.default_eq_unit, ↓reduceIte, sum_singleton]
  have same (P : Prop) (d e : Decidable P) : @ite ℕ P d = @ite ℕ P e := by
    rw [Subsingleton.elim d e]
  congr! <;> exact same _ _ _

lemma arity : w.ports.size.val + 1 =
    1 + Fintype.card f.Side + #w.wired + ∑ p, (w.want p).val := by
  rw [Ports.arity]
  simpa using w.sum (fun _ => 1)

end Panel

variable (k : Index f) (a : f.Front) (v : f.B)

/-- Source base and shift of an incident arc. -/
def origin (p : f.Side) :=
  if p.2 then a.1.graph.dart v p else (v, 0)

/-- Incident arc. -/
def arc (p : f.Side) : f.Arc := ((origin a v p).1, p.1)

/-- Exterior line assigned at slot. -/
def socket (j : f.Jack) := a.1.lines v j.1 j.2

/-- Build key data. -/
def panel : Panel f where
  turn p := (origin a v p).2
  ext j := (socket a v j).map Prod.snd
  want p := chunks a (arc a v p)

/-- Fallback exterior address. -/
def dummy (c : Scale) : c.Outer := (⟨0, Conjectures.Bsd.FlatsIndstepDeployApiV1.ScaleAux.pageCount_pos c⟩, ⟨0, Conjectures.Bsd.FlatsIndstepDeployApiV1.ScaleAux.extFill_pos c⟩)

/-- Exterior chunk address. -/
def input (j : f.Jack) : c.Outer :=
  ((socket a v j).getD (dummy c, 0)).1

/-- Address by input name. -/
def sources : f.Name → Ref c :=
  concat (fun _ => inner (k.s.p.loc v)) <|
    concat (fun p => inner (k.p.loc (arc a v p).1)) <|
      concat (fun j => outer (input a v j))
        (fun r => inner (addr a (arc a v r.1) r.2))

/-- Evaluation job for a base. -/
def job (key : Panel f → c.TaskKey) (a : f.Front) (v : f.B) :=
  (panel a v).ports.job (key (panel a v)) (k.sources a v)

lemma input_ok (j) (o t) (h : socket a v j = some (o, t)) :
    j ∈ (panel a v).wired ∧ input a v j = o ∧ (panel a v).ext j = some t := by
  simp [input, panel, h, Panel.wired]

lemma wired (j) (h : j ∈ (panel a v).wired) :
    ∃ t, socket a v j = some (input a v j, t) := by
  cases e : socket a v j with
  | none => simp [panel, Panel.wired, e] at h
  | some u => exact ⟨u.2, by simp [input, e]⟩

lemma hits {A : Type} (s : Finset A) {n} (loc : A → c.Page × Fin n) (inj : Set.InjOn loc ↑s)
    (p : c.Page) : (∑ i ∈ s, if (loc i).1 = p then 1 else 0) ≤ n := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  refine le_trans (card_le_card_of_injOn (fun i => (loc i).2) (fun _ _ => mem_univ _) ?_) (by simp)
  intro i hi j hj e
  obtain ⟨hi, pi⟩ := mem_filter.mp hi
  obtain ⟨hj, pj⟩ := mem_filter.mp hj
  exact inj hi hj (Prod.ext (pi.trans pj.symm) e)

namespace Point

variable {k : Index f} (x : k.Point) (p : c.Page)

lemma arc_inj (s : f.Side) : Function.Injective (fun v => (arc x.front v s).1) := by
  by_cases h : s.2
  · simp only [arc, origin, h, ite_true]
    have left : Function.LeftInverse (fun v => (x.front.1.graph.dart v (rev s)).1)
        (fun v => (x.front.1.graph.dart v s).1) :=
      fun v => congrArg Prod.fst (x.ok.1.good.1 s (v, 0))
    exact left.injective
  · simp only [arc, origin, ite_eq_right h]; exact Function.injective_id (α := f.B)

/-- Charge exterior uses at most one exterior fill, by line thinness. -/
lemma hits_line :
    (∑ v, ∑ j ∈ (panel x.front v).wired, if (input x.front v j).1 = p then 1 else 0) ≤
      c.extFill := by
  rw [sum_sigma']
  apply hits _ (fun i : (Σ _ : f.B, f.Jack) => input x.front i.1 i.2)
  rintro ⟨v, j⟩ h ⟨v', j'⟩ h' e
  obtain ⟨_, hw⟩ := wired x.front v j (mem_sigma.mp h).2
  obtain ⟨_, hw'⟩ := wired x.front v' j' (mem_sigma.mp h').2
  change input x.front v j = input x.front v' j' at e
  rw [e] at hw
  cases show (v, j) = (v', j') from x.ok.1.thin.base hw hw'
  rfl

/-- Charge cable uses at most one inner fill per side, by allocation injectivity. -/
lemma hits_plug (s : f.Side) :
    (∑ v, ∑ i ∈ Iio ((panel x.front v).want s),
        if (addr x.front (arc x.front v s) i).1 = p then 1 else 0) ≤ c.innerFill := by
  rw [sum_sigma']
  apply hits _ (fun i : (Σ _ : f.B, Part c) => addr x.front (arc x.front i.1 s) i.2)
  rintro ⟨v, j⟩ h ⟨v', j'⟩ h' e
  have g : j < chunks x.front (arc x.front v s) := mem_Iio.mp (mem_sigma.mp h).2
  have g' : j' < chunks x.front (arc x.front v' s) := mem_Iio.mp (mem_sigma.mp h').2
  obtain ⟨he, rfl⟩ := x.addr_inj g g' e
  rw [x.arc_inj s (congrArg Prod.fst he)]

lemma uses (key) : (∑ v, (k.job key x.front v).uses p) ≤
    c.extFill + c.T ^ 2 / c.r ^ shield 1500 := by
  let b := ∑ _s : f.Side, c.innerFill
  have h : strip c + b + c.extFill + b ≤ c.extFill + c.T ^ 2 / c.r ^ shield 1500 := by
    have : strip c + b + b ≤ c.T ^ 2 / c.r ^ shield 1500 := by
      have h : strip c ≤ c.innerFill := by
        rw [strip, Scale.innerFill, shield_eq]
        apply Nat.div_le_div_left _ (pow_pos (by have := c.r_large;omega) _)
        exact ((Nat.pow_le_pow_right (by have := c.r_large;omega) (by decide : 2000 ≤ 4006)).trans
          (Progress.savings c)).trans (Nat.le_self_pow (by decide) _)
      have e : b = Fintype.card f.Side * c.innerFill := by simp [b]
      have q : 1 + Fintype.card f.Side + Fintype.card f.Side ≤ c.r := by
        rw [←Nat.card_eq_fintype_card,Format.Side,Port,Nat.card_prod,show Nat.card Bool = 2 by simp]
        have := Progress.revenue c
        have := f.dirs
        omega
      rw [e,shield_eq]
      apply (Nat.le_div_iff_mul_le (pow_pos (by have := c.r_large;omega) _)).mpr
      refine (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.add_le_add_right h _) _)).trans ?_
      rw [←one_mul c.innerFill,one_mul,show ∀ a b : ℕ, a + b * a + b * a = a * (1+b+b) by intros;ring,
        mul_assoc]
      rw [Scale.innerFill,shield_eq]
      refine le_trans ?_ (Nat.div_mul_le_self (c.T^2) (c.r^2000))
      apply Nat.mul_le_mul_left
      refine (Nat.mul_le_mul_right _ q).trans ?_
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by have := c.r_large;omega) (by decide)
    omega
  apply le_trans _ h
  simp only [job, Ports.uses, Panel.sum, sum_add_distrib]
  refine add_le_add (add_le_add (add_le_add (k.s.p.charge _) ?_) (x.hits_line _)) ?_
  · rw [sum_comm]
    exact sum_le_sum fun s _ => hits univ
      (fun v => k.p.loc (arc x.front v s).1)
      ((k.p.loc.injective.comp (x.arc_inj s)).injOn) p
  · rw [sum_comm]
    exact sum_le_sum fun s _ => x.hits_plug p s

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Index.Point

end

section

/-! One-lane sign evaluation and its adaptive time budget.

Given a panel, produce processor for the job: per lane read metadata to get gate and
offsets, read exterior letters and incident cable values, and return sign. Use `scan_sign`
to scan lanes and multiply, guaranteeing correctness when per-lane and total times fit (see
Evaluate.lean).
-/

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Circuit

namespace Index.Panel

variable {c : Scale} {f : Format c}
variable (w : Panel f) (k : Index f) (i : f.X)

/-- Exterior bit for given line shift. -/
def airBit (j : f.J) (s : Stripe c) (y : Inbox c) (b : Block c) :=
  y (w.ports.number (line (i.1, j))) (Seed.grid c (s + i.2, b))

/-- Exterior letter: read block if present. -/
def letter (y : Inbox c) (j : f.J) :=
  (w.ext (i.1, j)).elim 0 fun s => (Seed.blockEquiv c (w.airBit i j s y)).val

/-- Letter bits charged when present. -/
def letterTime (j : f.J) := if (w.ext (i.1, j)).isSome then L c else 0

lemma letter_read (j : f.J) : Read (fun y => w.letter i y j) (fun _ => w.letterTime i j) := by
  unfold letter letterTime
  cases w.ext (i.1, j) with
  | none => exact Read.const _
  | some s =>
    have h : Read (w.airBit i j s) (fun _ => L c) :=
      ((Read.array (fun _ => Read.bit _ _))).le (fun _ => by simp [Block,L])
    exact h.map (fun z => (Seed.blockEquiv c z).val)

/-- Gate from row input. -/
def gate (y : Inbox c) :=
  k.s.gate (k.s.o.see (y (w.ports.number main)) i)

lemma gate_read : Read (w.gate k i) (fun _ => word c) :=
  (k.s.o.read _ _).map _

/-- Cable offset from index file. -/
def start (p : f.Side) (y : Inbox c) :=
  (dec f (k.s.o.see (y (w.ports.number (index p))) (w.turn p + i)) p.1).val

/-- Read bit on arc. -/
def stripBit (p : f.Side) (y : Inbox c) (n : ℕ) :=
  y (w.ports.number (plug p (part c n))) (pin c n)

/-- Read variable-width payload on arc. -/
def strip (p : f.Side) (begin length : ℕ) (y : Inbox c) :=
  Ribbon.parse length (fun j => w.stripBit p y (begin + j))

lemma strip_read (p : f.Side) (begin length : ℕ) :
    Read (w.strip p begin length) (fun _ => length) := by
  have h : Read (fun y (i : Fin length) => w.stripBit p y (begin + i.val)) (fun _ => length) :=
    (Read.array (fun _ => Read.bit _ _)).le (fun _ => by simp)
  exact h.map (fun z => (Ribbon.codec length z).val)

/-- Incident cable value. -/
def feed (y : Inbox c) (p : f.Side) :=
  w.strip p (w.start k i p y) ((w.gate k i y).w p) y

lemma feed_read (p : f.Side) : Read (fun y => w.feed k i y p)
    (fun y => word c + word c + (w.gate k i y).w p) :=
  have h : Read (w.start k i p) (fun _ => word c) :=
    (k.s.o.read _ _).map (fun z => (dec f z p.1).val)
  (h.pair (w.gate_read k i)).bind (fun z => w.strip_read p z.1 (z.2.w p))

/-- Sign by local reads. -/
def sign (y : Inbox c) :=
  SignType.sign ((w.gate k i y).sign (w.letter i y) (w.feed k i y))

/-- Total exterior charge this lane. -/
def extTime := ∑ j, w.letterTime i j

/-- Time charged: metadata budget + exterior time + widths. -/
def time (y : Inbox c) :=
  probe c + w.extTime i + ∑ p, (w.gate k i y).w p

lemma sign_read : Read (w.sign k i) (w.time k i) :=
  ((((w.gate_read k i).pair (Read.pi (w.letter_read i))).pair
    (Read.pi (w.feed_read k i))).map
      (fun z => SignType.sign (z.1.1.sign z.1.2 z.2))).le fun y => by
        rw [time, extTime, sum_add_distrib]
        have : word c + (∑ _ : f.Side, (word c + word c)) ≤ probe c := by
          rw [sum_const,card_univ,smul_eq_mul,←Nat.card_eq_fintype_card,probe]
          have h : Poly c 128 (word c) := Poly.shr le_rfl
          exact (h.add (f.sideCap.mul (h.add h))).shielded (by decide)
        rw [← add_assoc]
        exact Nat.add_le_add (by omega) le_rfl

lemma ext_time_le : w.extTime i ≤ c.p ^ shield 2048 := by
  unfold extTime letterTime
  refine (sum_le_sum (fun j _ => show (if (w.ext (i.1,j)).isSome then L c else 0) ≤
    L c from by split <;> simp)).trans ?_
  rw [sum_const,card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,Caps.L_def]
  exact ((Poly.le (f.slots.trans f.early)).mul (Poly.unit c 2000)).shielded (by decide)

/-- Each present exterior chunk costs q over its low lanes. -/
lemma ext_time_sum : (∑ i, w.extTime i) = #w.wired * c.q := by
  have h : Fintype.card (Vec (lo c)) * L c = c.q := Caps.loL c
  unfold extTime letterTime
  rw [Fintype.sum_prod_type, ← sum_const_nat (fun _ _ => rfl), wired, sum_filter,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : (w.ext (v, j)).isSome
  · simpa [e] using h
  · simp [e]

/-- Computes scanned sign product whenever query charges fit. -/
def Computes (p : c.Processor) : Prop :=
  ∀ y : Inbox c, (∀ i, w.time k i y ≤ maxLap c) →
    (∑ i, w.time k i y) ≤ 8 * (w.ports.size.val + 1) * c.q →
    p.eval (w.ports.size.val + 1) y = ∏ i, w.sign k i y

lemma computes : ∃ p, w.Computes k p := by
  obtain ⟨p, h⟩ := scan_sign _ _ (w.sign_read k) (f.busX.trans (Nat.div_le_self ..))
  exact ⟨p, h _⟩

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Index.Panel

end
end
end
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Adapted to the registered Euclidean induction interfaces from
openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2.
OAI/NumberTheory/HeckeWeil/Flats/Press/
Evaluate.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.UpperFlatsV1
open Conjectures.Bsd.ShaFlatsIndstepV1

section

/-! The sign jobs on validated paths.

Prove correct reading (in particular, cable reads through live plugs agree with payload
tape), time bounds, dictionary reservation; `Point.result` gives verdict on a consistent
scratch.
-/

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Circuit Classical

namespace Index.Point

variable {c : Scale} {f : Format c} {k : Index f}
variable (x : k.Point) (key : Panel f → c.TaskKey) (ext : c.Exterior) (u : c.Scratch)
variable (see : x.files = k.stage.view u) (v : f.B)



/-- Incident cable. -/
def cable (p : f.Side) (i : f.X) : Cable f.D f.B f.X :=
  let e := arc x.front v p
  ((e.1, (panel x.front v).turn p + i), e.2)

lemma feed_eq (b) (p : f.Side) (i) :
    x.row.graph.feed b (v, i) p = b (x.cable v p i) := by
  rcases p with ⟨d, _ | _⟩
  · simp [Frame.feed, cable, panel, arc, origin]
  · rfl

lemma size_eq (p : f.Side) (i) :
    (x.row.gate (v, i)).w p = x.row.width (x.cable v p i) := by
  rcases p with ⟨d, _ | _⟩
  · simp [cable, panel, arc, origin]; rfl
  · exact x.ok.1.good.2 (v, i) (d, true)

/-- Actual evaluation job inputs. -/
def data : Inbox c := (k.job key x.front v).input ext u



lemma access (n) (h : (panel x.front v).on n) :
    (x.data key ext u v) ((panel x.front v).ports.number n) = fetch ext u (k.sources x.front v n) :=
  Ports.input _ (key (panel x.front v)) _ _ _ ((panel x.front v).live n |>.mpr h)

lemma letter (i : f.X) :
    (panel x.front v).letter i (x.data key ext u v) = x.front.1.lines.ext (air ext) (v, i) := by
  funext j
  cases h : socket x.front v (i.1, j) with
  | none =>
    unfold socket at h
    simp [Panel.letter, panel, Lines.ext, Lines.spot, socket, h]
  | some o =>
    obtain ⟨_, inp, shift⟩ := input_ok x.front v (i.1, j) o.1 o.2 h
    have on : (panel x.front v).on (line (i.1, j)) := by simp [line, Panel.on, shift]
    have src : (x.data key ext u v) ((panel x.front v).ports.number (line (i.1, j))) = ext o.1 := by
      rw [x.access _ _ _ _ _ on, ← inp]
      exact outer_get ..
    unfold socket at h
    simp only [Panel.letter, shift, Option.elim_some, Lines.ext, Lines.spot, h,
      Option.map_some, air]
    unfold Panel.airBit; rw [src]

include see

lemma gate (i) : (panel x.front v).gate k i (x.data key ext u v) = x.row.gate (v, i) := by
  rw [Panel.gate, x.access _ _ _ _ main trivial]
  change k.s.gate (k.s.o.see (fetch ext u (inner _)) i) = k.s.gate (x.files.1 (v, i))
  rw [see, inner_get]; rfl

lemma start (p) (i) (j) :
    (panel x.front v).start k i p (x.data key ext u v) + j = x.off (arc x.front v p) ((panel x.front v).turn p + i) j := by
  rw [off, ← x.offset, see, Panel.start, x.access _ _ _ _ (index p) trivial]
  have : fetch ext u (k.sources x.front v (index p)) =
      u (k.p.loc (arc x.front v p).1) := inner_get ..
  rw [this]; rfl

/-- Feed is exactly from payload tape. -/
lemma feed (i) :
    (panel x.front v).feed k i (x.data key ext u v) = x.row.graph.feed (x.payload.get u).val (v, i) := by
  funext p
  rw [Panel.feed, x.gate _ _ _ see, size_eq, Panel.strip, feed_eq, get]
  apply Ribbon.parse_eq
  intro j hj
  rw [x.start _ _ _ see, Panel.stripBit]
  have g := (x.part_valid (arc x.front v p) ((panel x.front v).turn p + i) j hj).1
  rw [x.access _ _ _ _ (plug p _) g]
  exact congrFun (inner_get _ _ _) (x.loc (x.cable v p i) j).2

lemma lap (i) : (panel x.front v).time k i (x.data key ext u v) ≤ maxLap c := by
  rw [Panel.time, x.gate _ _ _ see]
  have h : (∑ p, (x.row.gate (v, i)).w p) ≤ f.loadCap := x.ok.1.load _
  have hp : Poly c 256 (probe c) := Poly.shr le_rfl
  have hq : Poly c 2048 ((panel x.front v).extTime i) := Poly.shr (Panel.ext_time_le ..)
  exact ((hp.add hq).add (f.loadBound.of h)).shielded (by decide)

/-- Cable reads on a side, summed over lanes, fit in plug allowance. -/
lemma per_side (p) : (∑ i, ((panel x.front v).gate k i (x.data key ext u v)).w p) ≤ ((panel x.front v).want p).val * c.q := by
  calc
    _ = claim x.front (arc x.front v p) := by
      rw [← x.bits_sum]
      apply Fintype.sum_equiv (Equiv.addLeft ((panel x.front v).turn p))
      intro i
      rw [x.gate _ _ _ see, size_eq, x.bits_eq]; rfl
    _ ≤ _ := by
      change _ ≤ (chunks x.front (arc x.front v p)).val * _
      rw [x.chunks_eq]
      exact ((Nat.div_lt_iff_lt_mul c.q_bound).mp (Nat.lt_succ_self _)).le

/-- Also charge metadata and exterior; covered by arity × q. -/
lemma total_time :
    (∑ i, (panel x.front v).time k i (x.data key ext u v)) ≤ 8 * ((panel x.front v).ports.size.val + 1) * c.q := by
  rw [mul_assoc]
  apply le_trans _ (Nat.le_mul_of_pos_left _ (by decide))
  unfold Panel.time
  rw [sum_add_distrib, sum_add_distrib, Panel.ext_time_sum, Panel.arity, add_mul, add_mul]
  have hc : (∑ _i : f.X, probe c) ≤ (1 + Fintype.card f.Side) * c.q := by
    rw [sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, probe, shield_eq]
    have hu := (Nat.le_div_iff_mul_le (pow_pos (Poly.pos c) (shield 300))).mp f.busX
    rw [shield_eq] at hu
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Poly.pos c) (by decide))).trans
      (hu.trans (Nat.le_mul_of_pos_left _ (by omega)))
  exact add_le_add (add_le_add hc le_rfl) (by
    rw [sum_comm, sum_mul]
    exact sum_le_sum fun _ _ => x.per_side _ _ _ see _ _)

omit see

/-- Gate factor on cable data. -/
def factor (b) (z : f.Pos) :=
  (x.row.gate z).sign (x.front.1.lines.ext (air ext) z) (x.row.graph.feed b z)

lemma cast (i : ℤ) (h : |i| ≤ 1) : (SignType.sign i : ℚ) = (i : ℚ) := by
  rw [abs_le] at h
  rcases (show i = -1 ∨ i = 0 ∨ i = 1 by omega) with rfl | rfl | rfl <;> norm_num

include see in
lemma sign (d : c.Dictionary)
    (works : (panel x.front v).Computes k (d (panel x.front v).ports.size (key (panel x.front v)))) :
    ((k.job key x.front v).eval d ext u : ℚ) =
      ∏ i, (x.factor ext (x.payload.get u).val (v, i) : ℚ) := by
  change ((d (panel x.front v).ports.size (key (panel x.front v))).eval ((panel x.front v).ports.size.val + 1) (x.data key ext u v) : ℚ) = _
  rw [works (x.data key ext u v) (x.lap _ _ _ see _) (x.total_time _ _ _ see _), cast_sign_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [Panel.sign, x.gate _ _ _ see, x.letter, x.feed _ _ _ see]
  exact cast _ (x.ok.1.small _ _ _)

/-- Product on cable assignment. -/
def product (b : ↥(x.row.input)) := ∏ z, (x.factor ext b.val z : ℚ)

lemma value : k.stage.value x.front x.files ext =
    2 ^ x.front.1.exponent.val * ∑ b, x.product ext b := by
  change _ * ((x.row.eval _) : ℚ) = _
  rw [Row.eval, ← sum_attach, attach_eq_univ, Int.cast_sum]
  simp only [Int.cast_prod]; rfl

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Index.Point

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Index

open scoped Circuit Classical

variable {c : Scale} {f : Format c} (k : Index f)

/-- Dictionary obligation for evaluation jobs. -/
def Works (key : Panel f → c.TaskKey) (d : c.Dictionary) : Prop :=
  ∀ w i, Panel.Computes w k (d i (key w))

lemma reserve {n} (no : n < c.p) :
    ∃ key, Reserved n (n + 1) (k.Works key) := by
  have : Finite (Panel f) := Bus.finite _
  exact dedicate (fun w => Panel.Computes w k) (fun w => w.computes k)
    (short_of_width _ _ ((panel_width f).shielded (v := 500) (by decide))) no

lemma Point.result {k : Index f} (x : k.Point) {key d} (h : k.Works key d)
    (ext : c.Exterior) (u : c.Scratch) (see : x.files = k.stage.view u) :
    verdict d ext u (k.job key x.front) = x.product ext (x.payload.get u) := by
  rw [product, Fintype.prod_prod_type]
  exact prod_congr rfl fun _ _ => x.sign key ext u see _ d (h _ _)

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Index

end
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Assembly of evaluation jobs. Adapted from openai/math,
25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/HeckeWeil/Flats/Press/Assembly.lean.
Direct circuit constructions and explicit gate bounds. -/
noncomputable section
open scoped Classical
open Conjectures.Bsd.FlatsIndstepDeployApiV1 (batch)

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Index
open scoped Circuit

variable {c : Scale} {f : Format c}

private lemma optRight {σ A B : Type} [Bus A] [Bus B] {D : Deck σ}
    {x : σ → Option (A × B)} (h : Cost D x 0) :
    Cost D (fun s => (x s).map Prod.snd) 0 := by
  apply Cost.zero_send
  rintro (_|i)
  · refine (h.send_wire.eval none).congr ?_
    intro s
    cases x s <;> rfl
  · refine (h.send_wire.eval (some (Sum.inr i))).congr ?_
    intro s
    cases x s <;> rfl

private lemma freeAfter {σ A B : Type} [Bus A] [Bus B] {D : Deck σ}
    {x : σ → A} {y : σ → B} {n : ℕ} (hx : Cost D x n) (hy : Cost (D.add x) y 0) :
    Cost D y n := (hx.bind hy).le (le_of_eq (add_zero _))

private lemma freeCat {σ I J A : Type} [Bus A] {D : Deck σ}
    {x : σ → I → A} {y : σ → J → A} {n m : ℕ} (hx : Cost D x n) (hy : Cost D y m) :
    Cost D (fun s => concat (x s) (y s)) (n+m) :=
  (hx.pair hy).map concat_gates

private lemma bWidth (f : Format c) : Poly c 20001 (width f.B) :=
  ((Poly.le f.early).mul ((Toll.hwidth c).pow 2)).of f.bus_size
private lemma aWidth (f : Format c) : Poly c 20002 (width f.Arc) := by
  change Poly _ _ (width (f.B × f.D.ty))
  rw [width_prod, Circuit.width_alpha]
  exact (bWidth f).add f.dBound.log.cl
private lemma partWidth (c : Scale) : Poly c 64 (width (Part c)) := by
  rw [show width (Part c) = Nat.clog 2 (limit c) from width_fin _]
  exact (Poly.unit c 64).log.cl

private lemma outerWidth (c : Scale) : Poly c 10005 (width c.Outer) := by
  change Poly _ _ (width (Fin c.pageCount × Fin c.extFill))
  rw [width_prod,width_fin,width_fin]
  exact (Caps.page_log c).cl.add ((Caps.addr_log c).of (Nat.le_add_right ..)).cl

private lemma innerWidth (c : Scale) : Poly c 10005 (width c.Inner) := by
  change Poly _ _ (width (Fin c.pageCount × Fin c.innerFill))
  rw [width_prod,width_fin,width_fin]
  exact (Caps.page_log c).cl.add ((Caps.addr_log c).of (Nat.le_add_left ..)).cl

private lemma refWidth (c : Scale) : Poly c 10005 (width (Ref c)) := by
  change Poly _ _ (width (Fin c.pageCount × Fin (c.extFill+c.innerFill)))
  rw [width_prod,width_fin,width_fin]
  exact (Caps.page_log c).cl.add (Caps.addr_log c).cl

private lemma stripeWidth (c : Scale) : Poly c 1 (width (Stripe c)) := by
  rw [show width (Stripe c) = lo c from Circuit.width_vec _]
  exact Poly.le ((Nat.sub_le ..).trans ((Nat.sub_le ..).trans (Poly.dpH c)))

private lemma bsCard (f : Format c) : Toll c 403 (Nat.card (f.B × f.Side)) := by
  rw [Nat.card_prod]
  exact (Toll.base f).mul f.sideCap

private lemma codedFields (f : Format c) :
    Cost (.own f.Front) (fun p => headerTuple f p.1) 0 :=
  (Cost.own f.Front).fst

private lemma dart_free (f : Format c) :
    Cost (.own f.Front) (fun p => p.1.graph.dart) 0 :=
  (codedFields f).fst

private lemma turn_free (v : f.B) (p : f.Side) :
    Cost (.own f.Front) (fun a => origin a v p) 0 := by
  by_cases e : p.2 = true
  · simp only [origin, ite_eq_left e]
    exact ((dart_free f).eval v).eval p
  · simp only [origin, ite_eq_right e]
    exact Cost.const _ (v, (0 : f.X))

private lemma lookup_free (f : Format c) :
    Cost (.own f.Front) (fun a (p : f.B × f.Side) => arc a p.1 p.2) 0 :=
  Cost.piZero fun p => (turn_free p.1 p.2).fst.pair (Cost.const _ p.2.1)

private lemma socket_free (v : f.B) (j : f.Jack) :
    Cost (.own f.Front) (fun a => socket a v j) 0 :=
  ((((codedFields f).snd.fst.eval v).eval j.1).eval j.2)

private lemma outer_free :
    Gates (@outer c) 0 := by
  have h := Cost.own c.Outer
  have y : Cost (.own c.Outer) (fun a => a.2.castAdd c.innerFill) 0 :=
    RadixWire.Cost.fin (fun a : c.Outer => (a.2.castAdd c.innerFill).isLt)
      (h.snd.map (RadixWire.Gates.fin_val _))
  exact h.fst.pair y

lemma outer_gates : Gates (@outer c) (c.h ^ 8) := outer_free.le (Nat.zero_le _)

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 2048 in
lemma panel_gates : Gates (panel (f := f)) (toll c (shield 10000000)) := by
  let D := Deck.own f.Front
  let n := fun a : f.Front => batch (chunks a) (fun r : f.B × f.Side => arc a r.1 r.2)
  have t : Cost D n (toll c (shield 10000000)) := by
    have z := ((Cost.pair (chunks_gates (f := f)) (lookup_free f))).map
      Conjectures.Bsd.FlatsIndstepDeployApiV1.GatesAux.batch_wire
    apply z.le
    rw [add_zero]
    have a := Toll.sort ((f.arBound.add (bsCard f)).up (by decide))
      (((aWidth f).add (partWidth c)).up (by decide)) (k := 80) (by decide)
    exact ((Toll.sh c 100000).add a).shielded (by decide)
  apply freeAfter t
  apply Cost.piZero
  intro v
  have u : Cost (D.add n) (fun a p => (origin a v p).2) 0 :=
    Cost.piZero fun p => ((turn_free v p).snd.weaken n)
  have s : Cost (D.add n) (fun a j => (socket a v j).map Prod.snd) 0 :=
    Cost.piZero fun j => (optRight (socket_free v j)).weaken n
  have w : Cost (D.add n) (fun a p => n a (v,p)) 0 :=
    Cost.piZero fun p => (Cost.last D n).eval (v,p)
  exact u.pair (s.pair w)

private lemma input_bound (v : f.B) (j : f.Jack) :
    Cost (.own f.Front) (fun a => outer (input a v j)) (c.p ^ 11000) := by
  have q := ((socket_free v j).pair (Cost.const _ (dummy c, (0 : Stripe c)))).map
    Conjectures.Bsd.FlatsIndstepDeployApiV1.GatesAux.getD
  refine (q.fst.map outer_free).le ?_
  simp only [zero_add, add_zero]
  rw [width_prod]
  exact ((Poly.num c (x := 4) (by decide)).mul
    ((outerWidth c).add (stripeWidth c))).limit (v := 11000) (by decide)

private lemma locate_free (f : Format c) :
    Cost (.own f.Front) (fun a (r : f.B × f.Side) => (arc a r.1 r.2).1) 0 :=
  Cost.piZero fun r => ((lookup_free f).eval r).fst

private lemma location_cost (k : Index f) :
    Cost (.own f.Front) (fun a (r : f.B × f.Side) => k.p.loc (arc a r.1 r.2).1)
      (toll c 170000) := by
  let D := Deck.own f.Front
  refine (((Cost.const D (fun v => k.p.loc v)).pair (locate_free f)).map
    Conjectures.Bsd.FlatsIndstepDeployApiV1.GatesAux.batch_wire).le ?_
  simp only [zero_add]
  exact (Toll.sort (((Toll.base f).add (bsCard f)).up (by decide))
    (((bWidth f).add (innerWidth c)).up (by decide)) (by decide)).out

private lemma plugs_cost (f : Format c) :
    Cost (.own f.Front) (fun a (r : f.B × f.Side) => addr a (arc a r.1 r.2))
      (toll c 11000000) := by
  have z := ((Cost.pair (addr_gates (f := f)) (lookup_free f))).map
    Conjectures.Bsd.FlatsIndstepDeployApiV1.GatesAux.batch_wire
  apply z.le
  rw [add_zero]
  have u : Poly c 10069 (width (Part c → c.Inner)) := by
    rw [width_fun, show Nat.card (Part c) = limit c from Nat.card_fin _]
    exact (Poly.unit c 64).mul (innerWidth c)
  have a := Toll.sort ((f.arBound.add (bsCard f)).up (by decide))
    (((aWidth f).add u).up (by decide)) (k := 80) (by decide)
  exact ((Toll.sh c 10000000).add a).lim (by decide)

lemma inner_wire {σ : Type} {D : Deck σ} {x : σ → c.Inner} (h : Cost D x 0) :
    Cost D (fun p => inner (x p)) (c.p ^ 80000) := by
  refine (h.map inner_gates).le ?_
  rw [zero_add]
  exact ((Toll.hwidth c).pow 8).out

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 2048 in
lemma sources_gates (k : Index f) : Gates k.sources (toll c (shield 20000000)) := by
  let D := Deck.own f.Front
  let A := fun (a : f.Front) (r : f.B × f.Side) => k.p.loc (arc a r.1 r.2).1
  let B := fun (a : f.Front) (r : f.B × f.Side) => addr a (arc a r.1 r.2)
  let E := (D.add A).add B
  have h₁ : Cost D A (toll c 170000) := location_cost k
  have h₂ : Cost D B (toll c 11000000) := plugs_cost f
  have q : Cost E k.sources (Nat.card f.B * c.p ^ 90000) := by
    have a := (Cost.last D A).weaken B
    have b := Cost.last (D.add A) B
    apply Cost.piConst
    intro v
    have x : Cost E (fun p s => inner (A p (v,s))) (Nat.card f.Side * c.p ^ 80000) :=
      Cost.piConst fun s => inner_wire (a.eval (v,s))
    have y : Cost E (fun p j => outer (input p v j)) (Nat.card f.Jack * c.p ^ 11000) :=
      Cost.piConst fun j => ((input_bound v j).weaken A).weaken B
    have z : Cost E (fun p (i : f.Side × Part c) => inner (B p (v,i.1) i.2))
        (Nat.card (f.Side × Part c) * c.p ^ 80000) :=
      Cost.piConst fun i => inner_wire ((b.eval (v,i.1)).eval i.2)
    have h₀ := Cost.const E (fun _ : Unit => inner (k.s.p.loc v))
    refine (freeCat h₀ (freeCat x (freeCat y z))).le ?_
    rw [zero_add,Nat.card_prod f.Side (Part c),show Nat.card (Part c) = limit c from Nat.card_fin _]
    have x' := f.sideCap.mul (Poly.unit c 80000)
    have y' := f.jackCap.mul (Poly.unit c 11000)
    have z' := (f.sideCap.mul (Poly.unit c 64)).mul (Poly.unit c 80000)
    exact (x'.add (y'.add z')).limit (by decide)
  exact (Cost.bind₂ h₁ h₂ q).le ((((Toll.raw c 170000).add (Toll.raw c 11000000)).add
    ((Toll.base f).mul (Poly.unit c 90000))).shielded (by decide))

private lemma selector {σ I A : Type} [Finite I] [Bus I] [Bus A]
    [Finite (Bus.Pin I)] [Finite (Bus.Pin A)] {D : Deck σ}
    {z : σ → I → A} {p : σ → I} (hz : Cost D z 0) (hp : Cost D p 0) :
    Cost D (fun s => z s (p s))
      (width A * (Nat.card I * (2 * width I + 1) + 4 * (1 + Nat.card I))) := by
  apply Cost.pins
  intro j
  let F := fun s i => p s = i ∧ Bus.send (z s i) j = true
  have q : Cost D F (Nat.card I * (2 * width I + 1)) := by
    apply Cost.piConst
    intro i
    have e := (hp.pair (Cost.const _ i)).map Gates.eq_pin
    have w := ((hz.eval i).send_wire.eval j).map Gates.true_eq
    exact (e.andProp w).le (by omega)
  have r := q.map Gates.existsFin
  refine (Cost.decide_wire (fun s => ∃ i, F s i) r).congr ?_
  intro s
  simp [F]

private lemma size_card (c : Scale) : Poly c 128 (Nat.card c.Size) := by
  rw [show Nat.card c.Size = c.maxInputs from Nat.card_fin _,Scale.maxInputs,shield_eq]
  exact Poly.unit _ _

private lemma admin_bound (f : Format c) :
    Poly c 40000 (width (c.Size × c.TaskKey × (c.Size → Fin (Nat.card f.Name)))) := by
  change Poly _ _ (width (Fin c.maxInputs × Bits c.keyBits × (Fin c.maxInputs → Fin (Nat.card f.Name))))
  rw [width_prod,width_prod,width_fin,width_bits,width_fun,Nat.card_fin,width_fin]
  have hp : Poly c 128 c.maxInputs := Poly.shr le_rfl
  have hk : Poly c 512 c.keyBits := Poly.shr le_rfl
  exact (hp.log.cl.add (hk.add (hp.mul f.nameCap.log.cl))).up (by decide)

private lemma select_bound (f : Format c) :
    Poly c 20000 (Nat.card c.Size *
      (width (Ref c) * (Nat.card (Fin (Nat.card f.Name)) * (2 * width (Fin (Nat.card f.Name)) + 1)
      + 4 * (1 + Nat.card (Fin (Nat.card f.Name)))))) := by
  rw [Nat.card_fin (Nat.card f.Name),width_fin]
  have a := f.nameCap.mul (((Poly.num c (x := 2) (by decide)).mul f.nameCap.log.cl).add (Poly.one c))
  have b := (Poly.num c (x := 4) (by decide)).mul ((Poly.one c).add f.nameCap)
  exact ((size_card c).mul ((refWidth c).mul (a.add b))).up (v := 20000) (by decide)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2400000 in
private lemma finish_job {σ : Type} {D : Deck σ} (e : f.Name ≃ Fin (Nat.card f.Name))
    {orders : σ → f.B → c.Size × c.TaskKey × (c.Size → Fin (Nat.card f.Name))}
    {src : σ → f.B → f.Name → Ref c} (ho : Cost D orders 0) (hs : Cost D src 0) :
    Cost D (fun a v => (⟨(orders a v).1, (orders a v).2.1,
      fun i => src a v (e.symm ((orders a v).2.2 i))⟩ : c.Job))
      (toll c 300000) := by
  refine Cost.le (Cost.piConst (k := c.p ^ 20000) ?_) ?_
  · intro v
    have hdr := ho.eval v
    have table : Cost D (fun a j => src a v (e.symm j)) 0 :=
      Cost.piZero fun j => (hs.eval v).eval (e.symm j)
    have hs0 : Cost D (fun a i => src a v (e.symm ((orders a v).2.2 i))) (c.p ^ 20000) := by
      refine Cost.le (Cost.piConst ?_) (select_bound f).out
      intro i
      exact selector table (hdr.snd.snd.eval i)
    have hm := hdr.fst.pair (hdr.snd.fst.pair hs0)
    exact hm.le (by rw [zero_add,zero_add])
  · exact ((Toll.base f).mul (Poly.unit c 20000)).lim (by decide)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3600000 in
lemma job_gates (k : Index f) (key : Panel f → c.TaskKey) :
    Gates (k.job key) (toll c (shield 30000000)) := by
  let e := Finite.equivFin f.Name
  let admin := fun w : Panel f =>
    (w.ports.size, key w, fun i => e (w.ports.name i))
  have h : 2 * width (Panel f) ≤ c.h := by
    rw [c.h_eq,shield_eq]
    exact ((Poly.num c (x := 2) (by decide)).mul (panel_width f)).limit (by decide)
  let z := fun a : f.Front => tabulate c admin (panel a) h
  let D := Deck.own f.Front
  have hc : Cost D z (toll c 12000000) := by
    have hg := (panel_gates (f := f)).comp (Circuit.tabulate_gates c admin h)
    apply hg.le
    have u := Toll.tab ((Toll.base f).up (by decide)) (admin_bound f)
    exact ((Toll.sh c 10000000).add u).lim (by decide)
  have src : Cost D k.sources (toll c (shield 20000000)) := k.sources_gates
  have hh := finish_job e ((Cost.last D z).weaken k.sources)
    (Cost.last (D.add z) k.sources)
  refine ((Cost.bind₂ hc src hh).congr ?_).le ?_
  · intro a
    funext v
    simp [tabulate, z, admin, job, Ports.job, Function.comp_def]
  · exact ((((Toll.raw c 12000000).add (Toll.sh c 20000000)).add
      (Toll.raw c 300000))).shielded (by decide)

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Index
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Adapted to the registered Euclidean induction interfaces from
openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2.
OAI/NumberTheory/HeckeWeil/Flats/Press/
Finale.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.UpperFlatsV1
open Conjectures.Bsd.ShaFlatsIndstepV1

section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Circuit Classical

namespace Index

variable {c : Scale} {f : Format c} {k : Index f}

private def coded (fee : ℕ) (a : f.Front) : ℕ :=
  ((Signed.equiv (radius c) a.1.exponent).val + fee + c.shellExp + total a -
    (radius c + volume c)) % (2 * c.shellExp + 1)

/-- Use a fixed finite code even outside the valid exponent window.
Inside the window, the modulo in the output code never changes it. -/
def weight (fee : ℕ) (a : f.Front) : Signed c.shellExp :=
  (Signed.equiv c.shellExp).symm ⟨coded fee a, Nat.mod_lt _ (Nat.succ_pos _)⟩

lemma volume_le (c : Scale) : volume c ≤ 2 * (c.r * c.E) := by
  have h : c.k ≤ c.r := by
    have := Progress.revenue c
    have := c.k_upper
    omega
  rw [volume,SiteBit, Nat.card_prod, Scale.Inner, Nat.card_prod, Scale.Page,
    Nat.card_fin, Nat.card_fin, Nat.card_fin]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (show c.innerFill ≤ c.T ^ 2 from Nat.div_le_self ..))).trans ?_
  rw [Caps.pages, mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)

private lemma adjusted {S R V F T : ℕ} (u : Signed R)
    (h : ((F:ℤ) + T - V + u.val).natAbs ≤ S) :
    ((Signed.equiv S).symm ⟨((Signed.equiv R u).val + F + S + T - (R + V)) %
      (2*S+1), Nat.mod_lt _ (Nat.succ_pos _)⟩).val =
      (F:ℤ) + T - V + u.val := by
  have hu := u.bound
  have he : (Signed.equiv R u).val + F + S + T - (R + V) < 2*S + 1 := by
    simp only [Signed.equiv, Equiv.coe_fn_mk]
    omega
  change (((((Signed.equiv R u).val + F + S + T - (R + V)) % (2*S+1) : ℕ) : ℤ) - S) = _
  rw [Nat.mod_eq_of_lt he]
  simp only [Signed.equiv, Equiv.coe_fn_mk]
  omega

lemma Point.weight_eq (x : k.Point) {fee} (h : fee ≤ c.E) :
    (weight fee x.front).val =
      (fee : ℤ) + x.payload.fee - volume c + x.front.1.exponent.val := by
  have win := x.window
  unfold Index.window at win
  have hw := x.W
  unfold weight coded
  rw [x.fee, ← x.total_eq]
  rw [← x.total_eq] at hw
  apply adjusted
  have hr := c.r_large
  have he : c.E ≤ c.r * c.E := Nat.le_mul_of_pos_left _ (by omega)
  have hf : 70 * (c.r * c.E) ≤ c.shellExp := by
    rw [Scale.shellExp, ←mul_assoc]
    apply Nat.mul_le_mul_right
    rw [pow_succ' c.r 2, mul_comm 70]
    exact Nat.mul_le_mul_left _ ((show 70 ≤ 16 ^ 2 by decide).trans (Nat.pow_le_pow_left hr _))
  have ht : target c ≤ c.E := Nat.div_le_self ..
  have hv := volume_le c
  rw [aim, mul_assoc] at win
  omega

private lemma total_bound (a : f.Front) : total a ≤ Nat.card f.Arc * rad c := by
  unfold total
  apply (sum_le_sum (s := univ) (f := claim a)
    (g := fun _ => rad c) (fun e _ => (a.2 e.1 e.2).isLt.le)).trans
  rw [sum_const,card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

private lemma total_small (f : Format c) : SizeLog c 10005 (Nat.card f.Arc * rad c) :=
  (f.arBound.budget_log (by decide)).mul (SizeLog.radBound c)

private lemma total_gate (f : Format c) : Gates (total (f := f)) (toll c 200000) := by
  have : Finite f.Front := Bus.finite _
  have h (e : f.Arc) : Cost (.own f.Front) (fun a => claim a e) 0 :=
    (((Cost.own f.Front).snd.eval e.1).eval e.2).map (RadixWire.Gates.fin_val _)
  have k := Conjectures.Bsd.FlatsIndstepDeployApiV1.CostAux.sumNat
    (f := claim (f := f)) (ks := fun _ => 0) univ h
  rw [sum_const_zero, zero_add, card_univ, ←Nat.card_eq_fintype_card] at k
  have s : Poly c 10006 (Conjectures.Bsd.FlatsIndstepDeployApiV1.span (total (f := f))) :=
    Conjectures.Bsd.FlatsIndstepDeployApiV1.span_le_of_lt
      (fun a => Nat.lt_of_succ_le ((Nat.succ_le_succ (total_bound a)).trans
        (total_small f).more.out))
  exact k.le ((f.arBound.mul ((Poly.num c (x := 16) (by decide)).mul s)).lim (by decide))

private lemma volume_small (c : Scale) : SizeLog c 10006 (volume c) := by
  rw [volume, SiteBit,Nat.card_prod,Scale.Inner,Nat.card_prod,Scale.Page,
    Nat.card_fin,Nat.card_fin,Nat.card_fin]
  have a := (Caps.page_log c).mul ((Caps.addr_log c).of
    (Nat.le_add_left c.innerFill c.extFill))
  exact (a.mul (SizeLog.chunk c)).up (by decide)

private lemma sizeMinus {σ : Type} [Finite σ] {D : Deck σ} {m n u v : ℕ} {x y : σ → ℕ}
    (hx : DigitCost c D m n x) (hy : DigitCost c D u v y) :
    DigitCost c D m (max (max n v + 1) (1 + max m u) + 1) (fun s => x s - y s) := by
  constructor
  · exact fun s => (Nat.sub_le ..).trans_lt (hx.bits s)
  · apply (Conjectures.Bsd.FlatsIndstepDeployApiV1.CostAux.subNat hx.gate hy.gate).le
    have hs : Poly c (max m u) (max (Conjectures.Bsd.FlatsIndstepDeployApiV1.span x)
        (Conjectures.Bsd.FlatsIndstepDeployApiV1.span y)) :=
      max_le (hx.span_bound.limit (le_max_left _ _)) (hy.span_bound.limit (le_max_right _ _))
    exact (((Poly.unit c n).add (Poly.unit c v)).add
      ((Poly.num c (x := 16) (by decide)).mul hs)).out

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2500000 in
private lemma weight_gate (f : Format c) (fee : ℕ) (lim : fee ≤ c.E) :
    Gates (weight (f := f) fee) (toll c 300000) := by
  have : Finite f.Front := Bus.finite _
  let D := (Deck.own f.Front).add (total (f := f))
  have ta : Cost D (total (f := f)) 0 := Cost.last _ _
  have u := DigitCost.wire ta (total_small f).more
    (fun a => Nat.lt_succ_of_le (total_bound a))
  have ha : Cost D (fun a => headerTuple f a.1) 0 :=
    (Cost.own f.Front).fst.weaken (total (f := f))
  have hx : Cost D (fun a => Signed.equiv (radius c) a.1.exponent) 0 := ha.snd.snd
  have nr := ((Poly.num c (x := 2) (by decide)).log.mul (Seed.radiusSize c)).more
  have ns := ((Poly.num c (x := 2) (by decide)).log.mul (Caps.shellExp c)).more
  have y := DigitCost.wire (hx.map (RadixWire.Gates.fin_val _)) nr
    (fun a => (Signed.equiv (radius c) a.1.exponent).isLt)
  have y₁ := y.plus (DigitCost.constant D ((Toll.graph_log c).of lim))
  have y₂ := (y₁.plus (DigitCost.constant D (Caps.shellExp c))).plus u
  have v := (DigitCost.constant D (Seed.radiusSize c)).plus (DigitCost.constant D (volume_small c))
  have z := (sizeMinus y₂ v).remainder (DigitCost.constant D ns)
  have h : Cost D (weight (f := f) fee) (c.p ^ 100000) := by
    have w := z.finite (fun a => Signed.equiv _ (weight fee a)) (by
      intro a; simp only [weight, Equiv.apply_symm_apply]; rfl)
    exact w.le (Nat.pow_le_pow_right (Poly.pos c) (by decide))
  exact (Cost.bind (total_gate f) h).le
    (((Toll.raw c 200000).add (Toll.plain (Poly.unit c 100000))).lim (by decide))

variable {g : c.Prepared}
variable (v : Draft (Seed.origin g) k.stage) (key : Panel f → c.TaskKey)

/-- Append scoring jobs to validation jobs. -/
def order (i : v.Seed) : Order c (v.Index ⊕ f.B) :=
  let plan := v.plan ((), i)
  (weight v.tape.fee plan.1, plan.2.1, concat plan.2.2 (k.job key plan.1))

variable {n : ℕ} (hn : n < c.p) (hv : v.Sound 0 n (quality c n))
include hn hv

lemma cheap : v.tape.fee ≤ c.E := (v.tape.fee_le hv.before).trans (scratch_limit c (by omega))


lemma order_gates : Gates (order v key) (Order.budget c) := by
  let data := fun i => v.plan ((),i)
  let D := Deck.own v.Seed
  have q : Cost D data (n * charge c - 1) :=
    (((Cost.const _ (() : Unit)).pair (Cost.own v.Seed)).map hv.gates).le
      (le_of_eq (zero_add _))
  let E := D.add data
  have a : Cost E data 0 := Cost.last _ _
  have b := a.fst.map (weight_gate f v.tape.fee (cheap v hn hv))
  have j := a.fst.map (k.job_gates key)
  have m := (a.snd.snd.pair j).map concat_gates
  refine (q.bind (b.pair (a.snd.fst.pair m))).le ?_
  simp only [zero_add,add_zero]
  have h := ((Toll.sh c 1000000000).left (Poly.le hn.le)).of (Nat.sub_le (n*charge c) 1)
  exact (h.add ((Toll.raw c 300000).add (Toll.sh c 30000000))).shielded (by decide)

variable (d : c.Dictionary) (need : v.need d) (works : k.Works key d)
variable (i : v.Seed) (e : c.Exterior)
include need

omit hn in
lemma eval (u) :
    assess d e (order v key i) u =
      2 ^ (weight v.tape.fee (v.info () i)).val *
        (yes (v.valid () () i (v.tape.get u)) *
          verdict d e u (k.job key (v.info () i))) := by
  simp only [assess, order, Draft.plan]
  have h : audit d e u ((v.jobs () i).1, (v.jobs () i).2) =
      yes (v.valid () () i (v.tape.get u)) :=
    hv.test () u i d e trivial need
  rw [← h, audit_eq, audit_eq, verdict_concat, mul_assoc]

/-- Assessment nonzero implies valid path; use quota bounds. -/
lemma uses (u p) (nz : assess d e (order v key i) u ≠ 0) :
    (∑ j, ((order v key i).2.2 j).uses p) ≤ c.quota := by
  have valid : v.valid () () i (v.tape.get u) := by
    by_contra h
    rw [eval v key hv d need] at nz
    simp [yes, h] at nz
  let x : k.Point := ⟨_, _, hv.ok _ _ _ _ trivial valid⟩
  rw [Fintype.sum_sum_type]
  exact (add_le_add (hv.load _ _ _ _ p trivial valid) (x.uses p key)).trans (by
    unfold Scale.quota Scale.extFill
    have : n * rent c + c.T ^ 2 / c.r ^ shield 1500 + c.T ^ 2 / c.r ^ shield 1100 ≤
        c.T ^ 2 / c.r ^ shield 1000 := by
      rw [shield_eq,shield_eq,shield_eq]
      have rp : 0 < c.r := by have := c.r_large;omega
      have hm : n * rent c ≤ c.T ^ 2 / c.r ^ 1100 := by
        rw [rent,Nat.le_div_iff_mul_le (pow_pos rp _),mul_comm n,mul_assoc]
        refine le_trans ?_ (Nat.div_mul_le_self (c.T ^ 2) (c.p ^ 5))
        apply Nat.mul_le_mul_left
        have he : c.r ^ 1100 ≤ c.p :=
          (Nat.pow_le_pow_right rp (by decide : 1100 ≤ 4006)).trans (Progress.savings c)
        exact (Nat.mul_le_mul hn.le he).trans ((sq _).symm.le.trans
          (Nat.pow_le_pow_right (Poly.pos c) (by decide)))
      have hl : c.T ^ 2 / c.r ^ 1500 ≤ c.T ^ 2 / c.r ^ 1100 :=
        Nat.div_le_div_left (Nat.pow_le_pow_right rp (by decide)) (pow_pos rp _)
      refine le_trans (b := c.T ^ 2 / c.r ^ 1100 * 3) (by omega) ?_
      rw [Nat.le_div_iff_mul_le (pow_pos rp _),mul_assoc]
      refine le_trans ?_ (Nat.div_mul_le_self (c.T ^ 2) (c.r ^ 1100))
      apply Nat.mul_le_mul_left
      have hr : 3 ≤ c.r := by have := c.r_large;omega
      apply (Nat.mul_le_mul_right _ hr).trans
      rw [← pow_succ']
      exact Nat.pow_le_pow_right rp (by decide)
    have : c.T ^ 2 / c.r ^ shield 1000 ≤ c.T ^ 2 := Nat.div_le_self ..
    omega)

include works

/-- Partition scratch by run tape; valid leaves use `Tape.account` with payload. -/
lemma sum_eval : (∑ u, assess d e (order v key i) u) = ∑ j, v.pay () () e i j := by
  rw [← sum_fiberwise _ v.tape.get]
  refine sum_congr rfl fun j _ => ?_
  unfold Draft.pay
  split
  · rename_i valid
    let x : k.Point := ⟨_, _, hv.ok _ _ _ _ trivial valid⟩
    change _ = k.stage.value x.front x.files e
    rw [x.value, mul_sum]
    apply v.tape.account x.payload hv.before (x.after (by simpa using hn.le))
    intro u h
    have see : x.files = k.stage.view u := by rw [hv.view, h]
    rw [eval v key hv d need, h, yes, ite_eq_left valid, one_mul]
    change 2 ^ (weight v.tape.fee x.front).val * verdict d e u (k.job key x.front) = _
    rw [x.result works _ _ see, x.weight_eq (cheap v hn hv), zpow_add₀ (by decide), mul_assoc]
  · rename_i invalid
    exact sum_eq_zero fun u h => by
      rw [eval v key hv d need, (mem_filter.mp h).2, yes, ite_eq_right invalid, zero_mul, mul_zero]

omit hn hv need works

lemma tasks (r : Run (Seed.origin g) k.stage n) (hn : n < c.p) :
    ∃ t : c.Tasks, ∀ x, NearV3 (10 * c.r * c.E) (g.eval (Seed.unlane c) x) (t.eval x) := by
  obtain ⟨_, v, hv⟩ := r
  obtain ⟨key, res⟩ := k.reserve (n := 0 + n) (by simpa)
  obtain ⟨d, need, works⟩ := (hv.dict.and res).exists_dict
  have hb := (Toll.sh c 1000000000).left (Poly.le hn.le)
  obtain ⟨t, h⟩ := Order.tasks d (order v key) ((hb.of hv.width_le).shielded (by decide))
    (by rw [Nat.card_sum]; exact ((hb.of hv.count).add (Toll.base f)).shielded (by decide))
    (order_gates v key hn hv) (uses v key hn hv d need)
  refine ⟨t, fun x => ?_⟩
  rw [h]; simp_rw [sum_eval v key hn hv d need works]
  exact (hv.near () () x trivial).mono (by
    rw [quality,mul_assoc,mul_assoc]
    have h := (Caps.pE c).trans (Nat.le_mul_of_pos_left _ (show 0 < c.r by have := c.r_large;omega))
    omega)

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Index

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

theorem feedback {c : Scale} (h : Compressed c) (d : c.Deploy) : c.Feedback := by
  obtain ⟨worker, tag, deploy⟩ := d
  refine ⟨worker, tag, Seed.unlane c, fun g => ?_⟩
  obtain ⟨f, s, w, n, hn, r⟩ := h g
  obtain ⟨p, start⟩ := place (c := c) (B := f.B) n (by omega)
    ((baseSpace f).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Poly.pos c) (by decide))))
  let k : Index f := ⟨s, w, p⟩
  have r' := r.trans (k.advance (by omega) start) (by decide) (by omega)
  obtain ⟨t, spec⟩ := Index.tasks r' (by omega)
  obtain ⟨plan, eq⟩ := deploy t
  exact ⟨plan, fun x => by rw [← eq]; exact spec x⟩

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

end
end
end
