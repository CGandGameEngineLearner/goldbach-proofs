import Mathlib
import Conjectures.Bsd.ClosureShaFlatsIndstepV1
import Conjectures.Bsd.FlatsIndstepDeployApiV1.M09DeployScanScriptBlocks
import Conjectures.Bsd.UpperSsFlatsBarrierV3.P07MapsStageOrderRunStock
import Conjectures.Bsd.UpperSsFlatsBarrierV3.P11ProtocolCacheTune

/-!
`Press` Wave 5 (`P12`): `Builder`, `Cashier`, `Branch`.
Verbatim port with Apache-2.0 attribution from `openai/math` at commit
`25d68c071b4859f800ddbe07a3d51f37830104d2`:
`OAI/NumberTheory/HeckeWeil/Flats/Press/{Builder,Cashier,Branch}.lean`.
-/

noncomputable section

open Finset
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.FlatsIndstepDeployApiV1 hiding
  shield_eq width_bool width_fin width_fun width_prod

namespace Conjectures.Bsd.UpperSsFlatsBarrierV3.Press

open scoped Circuit Classical

/-! ## 0. Shared Arithmetic & Width Helpers for P12 -/

section P12Helpers

private lemma p12_pow_lt_H7 (c : Scale) {m : ℕ} (hm : m ≤ 5000) : c.p ^ m < c.H ^ 7 := by
  rw [c.p_eq, c.H_eq, ← pow_mul, ← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  obtain ⟨_, _, _, _, _, _, _, aj, aH, _, _⟩ := c.levels
  nlinarith

private lemma p12_card_Y_le_H {c : Scale} {f : Format c} (t : Turn f) :
    Fintype.card t.Y ≤ c.H := by
  change Fintype.card (Vec t.h × Vec (lo c)) ≤ c.H
  rw [Fintype.card_prod, card_vec, card_vec, ← pow_add, c.H_eq]
  apply Nat.pow_le_pow_right (by decide)
  have h1 := t.high.trans f.high
  have h2 := hi_add_lo_add_block c
  omega

private lemma p12_card_Y_le_div {c : Scale} {f : Format c} (t : Turn f) :
    Nat.card t.Y ≤ c.q / c.p ^ shield 300 := by
  have hY : Nat.card t.Y ≤ Nat.card (First c) := by
    change Nat.card (Vec t.h × Vec (lo c)) ≤ Nat.card (Vec (hi c) × Vec (lo c))
    simp only [Nat.card_prod, card_vector]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (t.high.trans f.high))
  exact hY.trans (Seed.card_first_le_div c)

private lemma p12_width_Y_le {c : Scale} {f : Format c} (t : Turn f) :
    width t.Y ≤ c.p := by
  change width (Vec t.h × Vec (lo c)) ≤ c.p
  rw [width_prod, Circuit.width_vec, Circuit.width_vec]
  have h1 := t.high.trans f.high
  have h2 := hi_add_lo_add_block c
  have h3 := dH_le_p c
  omega

private lemma p12_card_Boxes_le {c : Scale} {f : Format c} (t : Turn f) :
    Nat.card t.Boxes ≤ c.E / c.H * c.p ^ 3 := by
  change Nat.card (f.B × t.g.R.ty) ≤ _
  rw [Nat.card_prod]
  calc Nat.card f.B * Nat.card t.g.R.ty
      ≤ (c.E / c.H * c.p ^ 2) * c.p := Nat.mul_le_mul f.card_B_le (t.copies.trans t.tau_le_p)
    _ = c.E / c.H * c.p ^ 3 := by ring

private lemma p12_card_Cells_le {c : Scale} {f : Format c} (t : Turn f) :
    Nat.card t.Cells ≤ c.E / c.H * c.p ^ 3 := by
  change Nat.card (f.B × t.g.L.ty) ≤ _
  rw [Nat.card_prod]
  calc Nat.card f.B * Nat.card t.g.L.ty
      ≤ (c.E / c.H * c.p ^ 2) * c.p := Nat.mul_le_mul f.card_B_le (t.hosts.trans t.tau_le_p)
    _ = c.E / c.H * c.p ^ 3 := by ring

private lemma p12_width_Boxes_le {c : Scale} {f : Format c} (t : Turn f) :
    width t.Boxes ≤ 2 * c.p ^ 20001 := by
  change width (f.B × t.g.R.ty) ≤ _
  rw [width_prod, Circuit.width_alpha]
  have hB := f.width_B_le
  have hR : Nat.clog 2 (Nat.card t.g.R.ty) ≤ c.p :=
    (clog_two_le_self _).trans (t.copies.trans t.tau_le_p)
  have hp1 : c.p ≤ c.p ^ 20001 := by simpa using p_pow_le_p_pow c (by decide : 1 ≤ 20001)
  omega

private lemma p12_width_Cells_le {c : Scale} {f : Format c} (t : Turn f) :
    width t.Cells ≤ 2 * c.p ^ 20001 := by
  change width (f.B × t.g.L.ty) ≤ _
  rw [width_prod, Circuit.width_alpha]
  have hB := f.width_B_le
  have hL : Nat.clog 2 (Nat.card t.g.L.ty) ≤ c.p :=
    (clog_two_le_self _).trans (t.hosts.trans t.tau_le_p)
  have hp1 : c.p ≤ c.p ^ 20001 := by simpa using p_pow_le_p_pow c (by decide : 1 ≤ 20001)
  omega

private lemma p12_width_inner_le (c : Scale) : width c.Inner ≤ 4 * c.h := by
  unfold Scale.Inner Scale.Page
  rw [width_prod, width_fin, width_fin]
  have hpc : c.pageCount ≤ 2 ^ (3 * c.h) := by
    unfold Scale.pageCount
    have hP : c.P / c.q / c.T ≤ 2 ^ (2 * c.h) := by
      have h1 : c.P / c.q / c.T ≤ c.P := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
      have h2 : c.P ≤ c.E := by rw [c.E_eq]; exact Nat.le_mul_of_pos_left _ (ScaleAux.T_pos c)
      exact (h1.trans h2).trans (E_le_two_pow_two_h c)
    have h2k : 2 * c.k ≤ 2 ^ c.h := by
      have hp100 := p_ge_100 c
      have hk : c.k ≤ c.p := c.k_upper.trans (M_le_p c)
      have h1 : 2 * c.k ≤ 2 ^ (c.dp + 1) := by rw [pow_succ, ← c.p_eq]; omega
      refine h1.trans (Nat.pow_le_pow_right (by decide) ?_)
      obtain ⟨_, _, _, _, _, _, ap, aj, aH, at', ah⟩ := c.levels
      omega
    calc 2 * c.k * (c.P / c.q / c.T) ≤ 2 ^ c.h * 2 ^ (2 * c.h) := Nat.mul_le_mul h2k hP
      _ = 2 ^ (3 * c.h) := by rw [← pow_add]; ring_nf
  have hif : c.innerFill ≤ 2 ^ c.h := by
    unfold Scale.innerFill
    refine (Nat.div_le_self _ _).trans ?_
    rw [c.T_eq, ← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have := c.h_lower
    unfold scaleGap at this
    rw [shield_eq] at this
    omega
  have hc1 : Nat.clog 2 c.pageCount ≤ 3 * c.h :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hpc
  have hc2 : Nat.clog 2 c.innerFill ≤ c.h :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hif
  omega

private lemma p12_mul_strip_le_rent (c : Scale) {k : ℕ} (hk : k ≤ c.p ^ 2) :
    k * strip c ≤ rent c := by
  unfold strip rent
  have hp : 0 < c.p := ScaleAux.p_pos c
  have h1 : k * (c.T ^ 2 / c.p ^ 13) ≤ c.p ^ 8 * (c.T ^ 2 / (c.p ^ 5 * c.p ^ 8)) := by
    have hpow : c.p ^ 13 = c.p ^ 5 * c.p ^ 8 := by ring
    rw [← hpow]
    exact Nat.mul_le_mul_right _ (hk.trans (p_pow_le_p_pow c (by decide)))
  refine h1.trans ?_
  rw [← Nat.div_div_eq_div_mul, mul_comm]
  exact Nat.div_mul_le_self _ _

private lemma p12_roll_lt_two_pow {c : Scale} {I K : Type} [Fintype I]
    (hI : Nat.card I ≤ c.E / c.H * c.p ^ 3) (r : Form c I K) (k : K) :
    roll r k < 2 ^ (2 * c.h) := by
  have h1 := roll_bound r k
  have hE : c.E / c.H = 2 ^ (c.eLog - c.dH) := by
    rw [c.e_pow, c.H_eq, Scale.expDiv]
    obtain ⟨_, _, _, _, _, _, ap, aj, aH, at', ah⟩ := c.levels
    unfold Scale.eLog Scale.boxLog; omega
  have h2 : Nat.card I * rad c < 2 ^ (2 * c.h) := by
    unfold rad
    rw [c.H_eq, ← pow_mul]
    calc Nat.card I * 2 ^ (c.dH * 8)
        ≤ (c.E / c.H * c.p ^ 3) * 2 ^ (c.dH * 8) := Nat.mul_le_mul_right _ hI
      _ = 2 ^ (c.eLog - c.dH + c.dp * 3 + c.dH * 8) := by
        rw [hE, c.p_eq, ← pow_mul, ← pow_add, ← pow_add]
      _ < 2 ^ (2 * c.h) := by
        apply Nat.pow_lt_pow_right (by decide)
        obtain ⟨_, _, _, _, _, _, ap, aj, aH, at', ah⟩ := c.levels
        unfold Scale.eLog Scale.boxLog; omega
  exact h1.trans_lt h2

private lemma p12_radius_lt_two_pow (c : Scale) : radius c < 2 ^ (3 * c.h) := by
  unfold radius
  have hE := E_le_two_pow_two_h c
  have hH : c.H ^ 20 < 2 ^ c.h := by
    rw [c.H_eq, ← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    obtain ⟨_, _, _, _, _, _, ap, aj, aH, at', ah⟩ := c.levels
    omega
  calc c.E * c.H ^ 20 < 2 ^ (2 * c.h) * 2 ^ c.h :=
        Nat.mul_lt_mul_of_le_of_lt hE hH (by positivity)
    _ = 2 ^ (3 * c.h) := by rw [← pow_add]; ring_nf

end P12Helpers

/-! ## 1. Builder (`Press/Builder.lean`) -/

section BuilderSec

namespace Turn

variable {c : Scale} {f : Format c} (t : Turn f)

/-- Digit report. -/
abbrev Returns := Form c t.Cells Unit

/-- Intended digit report. -/
def returns (j : t.Digits) : t.Returns := fill c fun w _ => (j w).val

lemma returns_eq (j w k) : (t.returns j w k).val = ∑ y, (j (w, y)).val := by
  apply fill_eq
  have hY := p12_card_Y_le_H t
  have hstep (y : t.Y) : (j (w, y)).val ≤ c.p ^ 2040 :=
    (j (w, y)).isLt.le.trans_eq (by unfold cap; rw [shield_eq])
  calc (∑ y : t.Y, (j (w, y)).val)
      ≤ ∑ _y : t.Y, c.p ^ 2040 := sum_le_sum fun y _ => hstep y
    _ = Fintype.card t.Y * c.p ^ 2040 := by rw [sum_const, card_univ, smul_eq_mul]
    _ ≤ c.H * c.p ^ 2040 := Nat.mul_le_mul_right _ hY
    _ < c.H * c.H ^ 7 := Nat.mul_lt_mul_of_pos_left (p12_pow_lt_H7 c (by decide)) (ScaleAux.H_pos c)
    _ = rad c := by unfold rad; ring

lemma roll_returns (j) : roll (t.returns j) () = ∑ w, (j w).val :=
  roll_eq (fun w _ => (j w).val) _ (t.returns_eq j) ()

/-- Parameters to job: mode, plus shifts and sites for pulls. -/
abbrev Card := Bool × (t.g.C → t.Y × t.g.S)

/-- Validator for cell jobs. -/
abbrev Builder := Validator c t.Card (Option t.g.C) Unit

private lemma width_card_le : width t.Card ≤ c.p ^ 4 := by
  have hp100 := p_ge_100 c
  have hC : Nat.card t.g.C.ty ≤ c.p := t.seats.trans t.tau_le_p
  have wS : width t.g.S.ty ≤ c.p := by
    rw [Circuit.width_alpha]; exact (clog_two_le_self _).trans (t.sites.trans t.tau_le_p)
  have wY := p12_width_Y_le t
  unfold Card
  rw [width_prod, width_bool, width_fun, width_prod]
  calc 1 + Nat.card t.g.C.ty * (width t.Y + width t.g.S.ty)
      ≤ 1 + c.p * (c.p + c.p) := by gcongr
    _ = 1 + 2 * c.p ^ 2 := by ring
    _ ≤ 3 * c.p ^ 2 := by have := ScaleAux.p_pos c; nlinarith
    _ ≤ c.p ^ 4 := mul_p_pow_le c (by omega) (by decide)

namespace Memory

variable {t : Turn f} {P : t.Protocol} {s : Stock f} (m : Memory P s)

/-- Local test: check pulled data parses, check cell word canonical given this data, and
contribute recovered digit. -/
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

/-- One lap's test: cell chunk and one box chunk per pull. -/
def construct (a : t.Card) (y : t.Y) (z : Option t.g.C → Bits c.q) :=
  m.check a (m.o.see (z none) y) fun k => m.o.see (z (some k)) ((a.2 k).1 + y)

lemma builder :
    ∃ v : t.Builder, Reserved (m.n + 2) (m.n + 3) (v.Need m.construct) := by
  have hp100 := p_ge_100 c
  refine Validator.build _ (fun a y l => ?_) (p12_card_Y_le_div t) ?_
    (short_of_width _ _ (t.width_card_le.trans (by rw [shield_eq]; exact p_pow_le_p_pow c (by decide))))
    ?_ (by have := m.room; omega)
  · exact (Read.map ((m.o.read (l none) y).pair
        (Read.array fun k => m.o.read (l (some k)) ((a.2 k).1 + y)))
      (fun p => m.check a p.1 p.2)).le (fun _ => by
        unfold word probe; rw [shield_eq, shield_eq]
        have hC : Nat.card t.g.C.ty ≤ c.p := t.seats.trans t.tau_le_p
        calc c.p ^ 128 + Nat.card t.g.C.ty * c.p ^ 128
            ≤ c.p ^ 128 + c.p * c.p ^ 128 := by gcongr
          _ = (1 + c.p) * c.p ^ 128 := by ring
          _ ≤ (2 * c.p) * c.p ^ 128 := Nat.mul_le_mul_right _ (by omega)
          _ = 2 * c.p ^ 129 := by ring
          _ ≤ c.p ^ 256 := mul_p_pow_le c (by omega) (by decide))
  · rw [Nat.card_unique, shield_eq]; exact Nat.one_le_pow _ _ (ScaleAux.p_pos c)
  · rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
    unfold Scale.maxInputs; rw [shield_eq]
    have hC : Nat.card t.g.C.ty ≤ c.p := t.seats.trans t.tau_le_p
    have h1 : Nat.card t.g.C.ty + 1 ≤ 2 * c.p := by omega
    exact h1.trans (by simpa [pow_one] using mul_p_pow_le c (by omega : 2 ≤ c.p) (by decide : 1 + 1 ≤ 128))

/-- Cell file chunk by base. -/
def loc : t.Cells → c.Inner := m.cell.p.loc

/-- Issue jobs: batch lookup addresses for pulled boxes. -/
def build (v : t.Builder) (p : t.Pat) (mode : Bool) (r : t.Returns) :=
  let pull := (p.plan mode).pull
  let source := batch m.box.loc (fun q : t.Cells × t.g.C => (pull q.1 q.2).1)
  v.jobs (fun w => (mode, fun k => (pull w k).2)) r fun w k =>
    if h : k.isSome then source (w, k.get h) else m.loc w

lemma build_gates (v : t.Builder) :
    Gates (fun p : t.Pat × Bool × t.Returns => m.build v p.1 p.2.1 p.2.2)
      (toll c (shield 210000)) := by
  unfold build
  let S := t.Pat × Bool × t.Returns
  let D0 := Deck.own S
  have hp : Cost D0 (fun a : S => a.1) 0 := CostAux.fst (CostAux.own S)
  have hm : Cost D0 (fun a : S => a.2.1) 0 := CostAux.fst (CostAux.snd (CostAux.own S))
  have hr : Cost D0 (fun a : S => a.2.2) 0 := CostAux.snd (CostAux.snd (CostAux.own S))
  have hmt : Cost D0 (fun a : S => a.2.1 = true) 0 := CostAux.map hm GatesAux.true_eq
  have hpt : Cost D0 (fun a : S => (a.1.plan true).pull) 0 :=
    CostAux.fst (CostAux.snd (CostAux.eval (CostAux.snd (CostAux.snd hp)) true))
  have hpf : Cost D0 (fun a : S => (a.1.plan false).pull) 0 :=
    CostAux.fst (CostAux.snd (CostAux.eval (CostAux.snd (CostAux.snd hp)) false))
  have hpull : Cost D0 (fun a : S => (a.1.plan a.2.1).pull)
      (4 * width (t.Cells → t.g.C → t.Boxes × t.Y × t.g.S)) :=
    CostAux.le (CostAux.congr (CostAux.itePin hmt hpt hpf)
      (fun a => by cases a.2.1 <;> rfl))
      (by change 0 + (0 + 0) + 4 * width (t.Cells → t.g.C → t.Boxes × t.Y × t.g.S) ≤ _; omega)
  let fPull : S → (t.Cells → t.g.C → t.Boxes × t.Y × t.g.S) :=
    fun a => (a.1.plan a.2.1).pull
  let D1 := deckAdd D0 fPull
  have hpull1 : Cost D1 fPull 0 := CostAux.last D0 fPull
  have haddr : Cost D1 (fun (a : S) (q : t.Cells × t.g.C) => (fPull a q.1 q.2).1) 0 := by
    have h := CostAux.pi (D := D1) (ks := fun _ => 0) fun q : t.Cells × t.g.C =>
      CostAux.fst (CostAux.eval (CostAux.eval hpull1 q.1) q.2)
    simpa using h
  have hsrc_batch := CostAux.map
    (CostAux.pair (CostAux.const D1 (fun b : t.Boxes => m.box.loc b)) haddr)
    (GatesAux.batch_wire (ι := t.Boxes) (κ := t.Cells × t.g.C) (α := c.Inner))
  let fSrc : S → (t.Cells × t.g.C → c.Inner) :=
    fun a => batch m.box.loc (fun q : t.Cells × t.g.C => (fPull a q.1 q.2).1)
  let D2 := deckAdd D1 fSrc
  have hm2 : Cost D2 (fun a : S => a.2.1) 0 := CostAux.weaken (CostAux.weaken hm fPull) fSrc
  have hr2 : Cost D2 (fun a : S => a.2.2) 0 := CostAux.weaken (CostAux.weaken hr fPull) fSrc
  have hpull2 : Cost D2 fPull 0 := CostAux.weaken hpull1 fSrc
  have hsrc2 : Cost D2 fSrc 0 := CostAux.last D1 fSrc
  have hargs : Cost D2 (fun (a : S) (w : t.Cells) => (a.2.1, fun k => (fPull a w k).2)) 0 := by
    have h := CostAux.pi (D := D2) (ks := fun _ => 0) fun w : t.Cells =>
      CostAux.pair hm2 (by
        have h' := CostAux.pi (D := D2) (ks := fun _ => 0) fun k : t.g.C =>
          CostAux.snd (CostAux.eval (CostAux.eval hpull2 w) k)
        simpa using h')
    simpa using h
  have hlocs : Cost D2 (fun (a : S) (w : t.Cells) (k : Option t.g.C) =>
      if h : k.isSome then fSrc a (w, k.get h) else m.loc w) 0 := by
    have h := CostAux.pi (D := D2) (ks := fun _ => 0)
      (x := fun (a : S) (w : t.Cells) (k : Option t.g.C) =>
        if h : k.isSome then fSrc a (w, k.get h) else m.loc w) fun w : t.Cells => by
      have h' := CostAux.pi (D := D2) (ks := fun _ => 0)
        (x := fun (a : S) (k : Option t.g.C) =>
          if h : k.isSome then fSrc a (w, k.get h) else m.loc w) fun k : Option t.g.C => by
        cases k with
        | none => exact CostAux.const D2 (m.loc w)
        | some k' => exact CostAux.eval hsrc2 (w, k')
      simpa using h'
    simpa using h
  have hp100 := p_ge_100 c
  have hsmall : 2 * width (t.Card × Report c Unit) ≤ c.h := by
    rw [width_prod, h_eq_p_pow]
    have hrep : width (Report c Unit) ≤ 8 * c.p := by
      have := width_report_le c (K := Unit)
      rwa [Nat.card_unique, one_mul] at this
    have h1 : width t.Card ≤ c.p ^ 4 := t.width_card_le
    have h2 : 8 * c.p ≤ c.p ^ 4 := by
      simpa [pow_one] using mul_p_pow_le c (by omega : 8 ≤ c.p) (by decide : 1 + 1 ≤ 4)
    have h3 : 4 * c.p ^ 4 ≤ c.p ^ 10000 := mul_p_pow_le c (by omega) (by decide)
    omega
  have hbases : Nat.card t.Cells ≤ c.E / c.H * c.p ^ 8 :=
    (p12_card_Cells_le t).trans (Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide)))
  have hjobs := CostAux.map (CostAux.pair hargs (CostAux.pair hr2 hlocs))
    (v.jobs_gates (I := t.Cells) hsmall hbases)
  have hall := CostAux.bind hpull (CostAux.bind hsrc_batch hjobs)
  refine CostAux.le hall ?_
  have hC : Nat.card t.g.C.ty ≤ c.p := t.seats.trans t.tau_le_p
  have hwPull : 4 * width (t.Cells → t.g.C → t.Boxes × t.Y × t.g.S) ≤ toll c 100000 := by
    rw [width_fun, width_fun, width_prod (α := t.Boxes), width_prod (α := t.Y), toll_eq]
    have wB := p12_width_Boxes_le t
    have wY := p12_width_Y_le t
    have wS : width t.g.S.ty ≤ c.p := by
      rw [Circuit.width_alpha]; exact (clog_two_le_self _).trans (t.sites.trans t.tau_le_p)
    have h1 : width t.Boxes + (width t.Y + width t.g.S.ty) ≤ 4 * c.p ^ 20001 := by
      have : c.p ≤ c.p ^ 20001 := by simpa using p_pow_le_p_pow c (by decide : 1 ≤ 20001)
      omega
    calc 4 * (Nat.card t.Cells * (Nat.card t.g.C.ty * (width t.Boxes + (width t.Y + width t.g.S.ty))))
        ≤ 4 * ((c.E / c.H * c.p ^ 3) * (c.p * (4 * c.p ^ 20001))) := by gcongr; exact p12_card_Cells_le t
      _ = 16 * (c.E / c.H * c.p ^ 20005) := by ring
      _ ≤ c.p * (c.E / c.H * c.p ^ 20005) := Nat.mul_le_mul_right _ (by omega)
      _ = c.E / c.H * c.p ^ 20006 := by ring
      _ ≤ c.E / c.H * c.p ^ 100000 := Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide))
  have hsort : 2 ^ shield 80 * sortCost (Nat.card t.Boxes + Nat.card (t.Cells × t.g.C))
      (width t.Boxes + width c.Inner) ≤ toll c 100000 := by
    have hN : Nat.card t.Boxes + Nat.card (t.Cells × t.g.C) ≤ c.E / c.H * c.p ^ 5 := by
      rw [Nat.card_prod (α := t.Cells)]
      have h1 : Nat.card t.Boxes ≤ c.E / c.H * c.p ^ 4 :=
        (p12_card_Boxes_le t).trans (Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide)))
      have h2 : Nat.card t.Cells * Nat.card t.g.C.ty ≤ c.E / c.H * c.p ^ 4 := by
        calc Nat.card t.Cells * Nat.card t.g.C.ty
            ≤ (c.E / c.H * c.p ^ 3) * c.p := Nat.mul_le_mul (p12_card_Cells_le t) hC
          _ = c.E / c.H * c.p ^ 4 := by ring
      calc Nat.card t.Boxes + Nat.card t.Cells * Nat.card t.g.C.ty
          ≤ 2 * (c.E / c.H * c.p ^ 4) := by omega
        _ ≤ c.p * (c.E / c.H * c.p ^ 4) := Nat.mul_le_mul_right _ (by omega)
        _ = c.E / c.H * c.p ^ 5 := by ring
    have hW : width t.Boxes + width c.Inner ≤ c.p ^ 20002 := by
      have w1 := p12_width_Boxes_le t
      have w2 : width c.Inner ≤ 4 * c.p ^ 10000 := by
        rw [← h_eq_p_pow]; exact p12_width_inner_le c
      have w3 : 4 * c.p ^ 10000 ≤ c.p ^ 20001 := mul_p_pow_le c (by omega) (by decide)
      have w4 : 3 * c.p ^ 20001 ≤ c.p ^ 20002 := mul_p_pow_le c (by omega) (by decide)
      omega
    have hpow : 2 ^ shield 80 ≤ 2 ^ shield 1000 :=
      Nat.pow_le_pow_right (by decide) (by rw [shield_eq, shield_eq]; decide)
    exact (Nat.mul_le_mul_right _ hpow).trans
      (sortCost_toll_le c (by decide) hN hW (by decide))
  rw [shield_eq 200000, shield_eq 210000]
  have h1 : toll c 100000 ≤ toll c 200000 := toll_mono c (by decide)
  have h3 : 3 * toll c 200000 ≤ toll c 210000 := mul_toll_le c (by omega) (by decide)
  omega

end Memory

namespace Point

variable {t : Turn f} {P : t.Protocol} {s : Stock f} (x : Point P s) (m : Memory P s)

lemma sum_inject {I J : Type} [Fintype I] [Fintype J] (g : J → ℕ)
    {e : I → J} (he : Function.Injective e) :
    ∑ i, g (e i) ≤ ∑ j, g j := by
  rw [← sum_image (f := g) (s := univ) he.injOn]
  exact sum_le_sum_of_subset (subset_univ _)

/-- Per-page charge: use injectivity at base level to bound across all pulls. -/
lemma build_uses (v : t.Builder) (mode r a) :
    (∑ w, (m.build v x.net mode r w).uses a) ≤ rent c := by
  simp only [Memory.build, Validator.jobs, v.uses, Fintype.sum_option, sum_add_distrib]
  have le := sum_inject
    (fun z : t.Boxes × t.g.S => if (m.box.loc z.1).1 = a then 1 else 0)
    ((x.net.plan mode).base_inj (x.valid.bij mode).1)
  rw [Fintype.sum_prod_type] at le
  conv_rhs at le => rw [Fintype.sum_prod_type_right]
  refine le_trans (Nat.add_le_add (m.cell.p.charge a)
    (le.trans (sum_le_sum fun _ _ => m.box.charge a))) ?_
  rw [sum_const, card_univ, smul_eq_mul]
  have hS : Fintype.card t.g.S.ty ≤ c.p := by
    rw [← Nat.card_eq_fintype_card]; exact t.sites.trans t.tau_le_p
  have hp100 := p_ge_100 c
  have h1 : strip c + Fintype.card t.g.S.ty * strip c = (1 + Fintype.card t.g.S.ty) * strip c := by
    ring
  rw [h1]
  exact p12_mul_strip_le_rent c (by nlinarith)

/-- Given box file correct, jobs verify exactly cell file and returns (relative to digits
read). -/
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

end Point

end Turn

end BuilderSec

/-! ## 2. Cashier (`Press/Cashier.lean`) -/

section CashierSec

namespace Turn

variable {c : Scale} {f : Format c} (t : Turn f)

/-- Box counters. -/
abbrev Field := Bool ⊕ (Bool ⊕ Bool)

/-- Low counter. -/
abbrev Field.lo : Field := .inl false

/-- High counter. -/
abbrev Field.hi : Field := .inl true

/-- Positive exponent part. -/
abbrev Field.pos : Field := .inr (.inl false)

/-- Negative exponent part (magnitude). -/
abbrev Field.neg : Field := .inr (.inl true)

/-- Emitted width charged here in mode. -/
abbrev Field.cost (m : Bool) : Field := .inr (.inr m)

/-- Box reports. -/
abbrev Invoice := Form c t.Boxes Field

/-- Local contribution: low and high counters, positive and negative parts of exponent,
emitted widths in each mode. -/
def charge (s : Stock f) (supply : t.Pack) (k : t.Ticket) : Field → ℕ
  | .inl false => k.lo.val
  | .inl true => k.hi.val
  | .inr (.inl false) => k.exponent.val.toNat
  | .inr (.inl true) => (-k.exponent.val).toNat
  | .inr (.inr m) => (supply.1.2 m).kept (tile s supply).req (fee k)

/-- Pick mode by reported emitted widths. -/
def pick (r : t.Invoice) :=
  decide (roll r (.cost true) < roll r (.cost false))

/-- Ticket exponent sum from report. -/
def delta (r : t.Invoice) : ℤ :=
  (roll r .pos : ℤ) - roll r .neg

/-- Cut test on reported counters. -/
def within (P : t.Protocol) (r : t.Invoice) : Prop :=
  roll r .lo ≤ P.budget ∧ roll r .hi ≤ P.budget

/-- Validator for box jobs. -/
abbrev Cashier := Validator c (t.Index × t.Map) Bool Field

private lemma width_map_le : width t.Map ≤ 22 * c.p ^ 4 := by
  have hp100 := p_ge_100 c
  have hτ : t.τ ≤ c.p := t.tau_le_p
  have hS : Nat.card t.g.S.ty ≤ c.p := t.sites.trans hτ
  have hA : Nat.card t.g.A.ty ≤ c.p := t.edges.trans hτ
  have hT : Nat.card t.g.T.ty ≤ c.p := t.labels.trans hτ
  have hVk : Nat.card (Vec t.k) ≤ c.p := by rw [card_vector]; exact t.pack.trans hτ
  have hD : Nat.card (Port f.D) ≤ 2 * c.p := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    have := f.dirs.trans (M_le_p c); omega
  have hBool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; decide
  have wS : width t.g.S.ty ≤ c.p := by rw [Circuit.width_alpha]; exact (clog_two_le_self _).trans hS
  have wT : width t.g.T.ty ≤ c.p := by rw [Circuit.width_alpha]; exact (clog_two_le_self _).trans hT
  have wD' : width t.D.ty ≤ c.p := by
    rw [Circuit.width_alpha]; exact (clog_two_le_self _).trans (t.dirs.trans (M_le_p c))
  have wTrace : width (Trace t.g t.D) ≤ 3 * c.p := by
    change width (Option t.D.ty × t.g.T.ty) ≤ _
    rw [width_prod, width_option]; omega
  have wLayout : width (Layout t.g t.k f.D) ≤ 4 * c.p ^ 3 := by
    change width ((Vec t.k → Bool) × (Vec t.k → t.g.S) × (Vec t.k → Port f.D → t.g.S)) ≤ _
    rw [width_prod, width_prod, width_fun, width_fun, width_fun, width_fun, width_bool]
    have h1 : Nat.card (Vec t.k) * 1 ≤ c.p ^ 3 := by
      have : c.p ≤ c.p ^ 3 := by simpa using p_pow_le_p_pow c (by decide : 1 ≤ 3)
      omega
    have h2 : Nat.card (Vec t.k) * width t.g.S.ty ≤ c.p ^ 3 := by
      calc Nat.card (Vec t.k) * width t.g.S.ty ≤ c.p * c.p := Nat.mul_le_mul hVk wS
        _ = c.p ^ 2 := by ring
        _ ≤ c.p ^ 3 := p_pow_le_p_pow c (by decide)
    have h3 : Nat.card (Vec t.k) * (Nat.card (Port f.D) * width t.g.S.ty) ≤ 2 * c.p ^ 3 := by
      calc Nat.card (Vec t.k) * (Nat.card (Port f.D) * width t.g.S.ty)
          ≤ c.p * ((2 * c.p) * c.p) := Nat.mul_le_mul hVk (Nat.mul_le_mul hD wS)
        _ = 2 * c.p ^ 3 := by ring
    omega
  have wRoutes : width (Routes t.g t.k f.D t.D) ≤ 9 * c.p ^ 3 := by
    change width ((Vec t.k → Port f.D → Trace t.g t.D) × (t.g.A → Trace t.g t.D)) ≤ _
    rw [width_prod, width_fun, width_fun, width_fun]
    have h1 : Nat.card (Vec t.k) * (Nat.card (Port f.D) * width (Trace t.g t.D)) ≤ 6 * c.p ^ 3 := by
      calc Nat.card (Vec t.k) * (Nat.card (Port f.D) * width (Trace t.g t.D))
          ≤ c.p * ((2 * c.p) * (3 * c.p)) := Nat.mul_le_mul hVk (Nat.mul_le_mul hD wTrace)
        _ = 6 * c.p ^ 3 := by ring
    have h2 : Nat.card t.g.A.ty * width (Trace t.g t.D) ≤ 3 * c.p ^ 3 := by
      calc Nat.card t.g.A.ty * width (Trace t.g t.D)
          ≤ c.p * (3 * c.p) := Nat.mul_le_mul hA wTrace
        _ = 3 * c.p ^ 2 := by ring
        _ ≤ 3 * c.p ^ 3 := Nat.mul_le_mul_left 3 (p_pow_le_p_pow c (by decide))
    omega
  unfold Map
  rw [width_prod, width_fun, hBool]
  have h1 : 4 * c.p ^ 3 ≤ 4 * c.p ^ 4 := Nat.mul_le_mul_left 4 (p_pow_le_p_pow c (by decide))
  have h2 : 2 * (9 * c.p ^ 3) ≤ 18 * c.p ^ 4 := by
    have := p_pow_le_p_pow c (by decide : 3 ≤ 4); omega
  omega

private lemma width_index_map_le : width (t.Index × t.Map) ≤ c.p ^ 5 := by
  have hp100 := p_ge_100 c
  rw [width_prod, width_fin]
  have wI : Nat.clog 2 (Mix.rounds f.n t.k (lo c)) ≤ c.p ^ 2 :=
    (clog_two_le_self _).trans (by simpa [Nat.card_fin] using t.card_index_le)
  have wM := t.width_map_le
  have h1 : c.p ^ 2 ≤ c.p ^ 4 := p_pow_le_p_pow c (by decide)
  have h2 : 23 * c.p ^ 4 ≤ c.p ^ 5 := mul_p_pow_le c (by omega) (by decide)
  omega

namespace Memory

variable {t : Turn f} {P : t.Protocol} {s : Stock f} (m : Memory P s)

/-- Check ticket validity and box word against expected pack data (`p`), contribute
statistics. -/
def tally (p : t.Pack) (w : Word c) : Mark Field :=
  let k := m.ticket w
  ((P.seller (tile s p)).valid k ∧ w = m.save (p, k), t.charge s p k)

/-- Lap: two chunks (old file and box file). Job parameters are mixer index and local
pattern info. -/
def inspect (a : t.Index × t.Map) (y : t.Y) (z : Bool → Bits c.q) : Mark Field :=
  m.tally (a.2, fun k => s.short (s.o.see (z false) ((t.mix a.1).get (y, k))))
    (m.o.see (z true) y)

lemma cashier :
    ∃ v : t.Cashier, Reserved (m.n + 1) (m.n + 2) (v.Need m.inspect) := by
  let _ : Finite (Layout t.g t.k f.D) := Finite.of_equiv _ (Circuit.layoutEquiv t.g t.k f.D).symm
  let _ : Finite (Routes t.g t.k f.D t.D) :=
    Finite.of_equiv _ (Circuit.routesEquiv t.g t.k f.D t.D).symm
  let _ : Finite t.Map := inferInstance
  have hp100 := p_ge_100 c
  refine Validator.build _ (fun a y l => ?_) (p12_card_Y_le_div t) ?_
    (short_of_width _ _
      (t.width_index_map_le.trans (by rw [shield_eq]; exact p_pow_le_p_pow c (by decide))))
    ?_ (by have := m.room; omega)
  · exact (Read.map
      ((Read.array fun k => s.o.read (l false) ((t.mix a.1).get (y, k))).pair (m.o.read (l true) y))
      (fun p => m.tally (a.2, s.short ∘ p.1) p.2)).le (fun _ => by
        unfold word probe; rw [shield_eq, shield_eq]
        have hk : Nat.card (Vec t.k) ≤ c.p := by rw [card_vector]; exact t.pack.trans t.tau_le_p
        calc Nat.card (Vec t.k) * c.p ^ 128 + c.p ^ 128
            ≤ c.p * c.p ^ 128 + c.p ^ 128 := by gcongr
          _ = (c.p + 1) * c.p ^ 128 := by ring
          _ ≤ (2 * c.p) * c.p ^ 128 := Nat.mul_le_mul_right _ (by omega)
          _ = 2 * c.p ^ 129 := by ring
          _ ≤ c.p ^ 256 := mul_p_pow_le c (by omega) (by decide))
  · have hF : Nat.card Field = 6 := by
      rw [Nat.card_eq_fintype_card]; decide
    rw [hF, shield_eq]
    exact (by omega : 6 ≤ c.p).trans (by simpa using p_pow_le_p_pow c (by decide : 1 ≤ 32))
  · rw [Nat.card_eq_fintype_card, Fintype.card_bool]
    unfold Scale.maxInputs; rw [shield_eq]
    exact (by omega : 2 ≤ c.p).trans (by simpa using p_pow_le_p_pow c (by decide : 1 ≤ 128))

/-- Issue jobs. -/
def sell (v : t.Cashier) (p : t.Pat) (i : t.Index) (r : t.Invoice) :=
  v.jobs (fun b => (i, t.map p b)) r fun b flag => if flag then m.box.loc b else s.p.loc b.1

lemma sell_gates (v : t.Cashier) :
    Gates (fun a : t.Pat × t.Index × t.Invoice => m.sell v a.1 a.2.1 a.2.2)
      (toll c (shield 210000)) := by
  unfold sell map
  let S := t.Pat × t.Index × t.Invoice
  let D0 := Deck.own S
  have hp : Cost D0 (fun a : S => a.1) 0 := CostAux.fst (CostAux.own S)
  have hi : Cost D0 (fun a : S => a.2.1) 0 := CostAux.fst (CostAux.snd (CostAux.own S))
  have hr : Cost D0 (fun a : S => a.2.2) 0 := CostAux.snd (CostAux.snd (CostAux.own S))
  have hargs : Cost D0 (fun (a : S) (b : t.Boxes) =>
      (a.2.1, (a.1.layout b, fun mode => (a.1.plan mode).routes b))) 0 := by
    have h := CostAux.pi (D := D0) (ks := fun _ => 0) fun b : t.Boxes =>
      CostAux.pair hi (CostAux.pair
        (CostAux.eval (CostAux.fst hp) b)
        (by
          have h' := CostAux.pi (D := D0) (ks := fun _ => 0) fun mode : Bool =>
            CostAux.eval (CostAux.snd (CostAux.snd (CostAux.eval (CostAux.snd (CostAux.snd hp)) mode))) b
          simpa using h'))
    simpa [Circuit.patternEquiv, Circuit.planEquiv] using h
  have hlocs : Cost D0 (fun (_ : S) (b : t.Boxes) (flag : Bool) =>
      if flag then m.box.loc b else s.p.loc b.1) 0 :=
    CostAux.const D0 _
  have hp100 := p_ge_100 c
  have hsmall : 2 * width ((t.Index × t.Map) × Report c Field) ≤ c.h := by
    rw [width_prod, h_eq_p_pow]
    have hF : Nat.card Field = 6 := by rw [Nat.card_eq_fintype_card]; decide
    have hrep : width (Report c Field) ≤ 48 * c.p := by
      have := width_report_le c (K := Field)
      rw [hF] at this; omega
    have h1 := t.width_index_map_le
    have h2 : 48 * c.p ≤ c.p ^ 5 := by
      simpa [pow_one] using mul_p_pow_le c (by omega : 48 ≤ c.p) (by decide : 1 + 1 ≤ 5)
    have h3 : 4 * c.p ^ 5 ≤ c.p ^ 10000 := mul_p_pow_le c (by omega) (by decide : 5 + 1 ≤ 10000)
    omega
  have hbases : Nat.card t.Boxes ≤ c.E / c.H * c.p ^ 8 :=
    (p12_card_Boxes_le t).trans (Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide)))
  have h := CostAux.map (CostAux.pair hargs (CostAux.pair hr hlocs))
    (v.jobs_gates (I := t.Boxes) hsmall hbases)
  refine CostAux.le h ?_
  rw [shield_eq, shield_eq]
  exact (by omega : 0 + (0 + 0) + toll c 200000 ≤ toll c 200000).trans (toll_mono c (by decide))

lemma sell_uses (v : t.Cashier) (p i r a) :
    (∑ b, (m.sell v p i r b).uses a) ≤ rent c := by
  simp only [sell, Validator.jobs, v.uses, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
    sum_add_distrib]
  refine le_trans (Nat.add_le_add (m.box.charge a) le_rfl) ?_
  rw [Fintype.sum_prod_type, sum_comm]
  refine le_trans (Nat.add_le_add le_rfl (sum_le_sum fun _ _ => s.p.charge a)) ?_
  rw [sum_const, card_univ, smul_eq_mul]
  have hR : Fintype.card t.g.R.ty ≤ c.p := by
    rw [← Nat.card_eq_fintype_card]; exact t.copies.trans t.tau_le_p
  have hp100 := p_ge_100 c
  have h1 : strip c + Fintype.card t.g.R.ty * strip c = (1 + Fintype.card t.g.R.ty) * strip c := by
    ring
  rw [h1]
  exact p12_mul_strip_le_rent c (by nlinarith)

end Memory

namespace Point

variable {t : Turn f} {P : t.Protocol} {s : Stock f} (x : Point P s) (m : Memory P s)

/-- Intended statistics per box. -/
def cost (z : t.Tickets) (b : t.Box) := t.charge s (x.pack b) (z b)

/-- Intended box reports given tickets. -/
def invoice (z) := fill c (x.cost z)

lemma cost_le (z b k) : x.cost z b k ≤ c.p ^ shield 2050 := by
  have hp100 := p_ge_100 c
  have hcap : cap c = c.p ^ 2040 := by unfold cap; rw [shield_eq]
  have h (i d) : (tile s (x.pack b)).req i d ≤ f.loadCap := by
    change x.net.ask x.row.web b i d ≤ _
    unfold Pattern.ask
    split
    · exact (x.row.web.load_one _ _).trans (x.load _)
    · exact Nat.zero_le _
  rw [shield_eq]
  rcases k with (_ | _) | ((_ | _) | q) <;> simp only [cost, charge]
  · exact ((Nat.lt_succ_iff.mp (z b).lo.isLt).trans_eq hcap).trans
      (p_pow_le_p_pow c (by decide))
  · exact ((Nat.lt_succ_iff.mp (z b).hi.isLt).trans_eq hcap).trans
      (p_pow_le_p_pow c (by decide))
  · have hb : (z b).exponent.val.natAbs ≤ c.p ^ 2040 := (z b).exponent.bound.trans_eq hcap
    exact (by omega : (z b).exponent.val.toNat ≤ c.p ^ 2040).trans (p_pow_le_p_pow c (by decide))
  · have hb : (z b).exponent.val.natAbs ≤ c.p ^ 2040 := (z b).exponent.bound.trans_eq hcap
    exact (by omega : (-(z b).exponent.val).toNat ≤ c.p ^ 2040).trans
      (p_pow_le_p_pow c (by decide))
  · simp only [Routes.kept, fee]
    have hloadCap : f.loadCap ≤ c.p ^ 2002 := by
      unfold Format.loadCap; rw [shield_eq]
      calc f.progress * c.p ^ 2001 ≤ c.p * c.p ^ 2001 := Nat.mul_le_mul_right _ f.early
        _ = c.p ^ 2002 := by ring
    have hD : Fintype.card f.D.ty ≤ c.p := by
      rw [← Nat.card_eq_fintype_card]; exact f.dirs.trans (M_le_p c)
    have h2k : 2 ^ t.k ≤ c.p := t.pack.trans t.tau_le_p
    have hA : Fintype.card t.g.A.ty ≤ c.p := by
      rw [← Nat.card_eq_fintype_card]; exact t.edges.trans t.tau_le_p
    have h1 : (∑ i : Vec t.k, ∑ d : f.D.ty,
        if ((x.pack b).1.2 q |>.old i (d, false)).1.isSome then
          (tile s (x.pack b)).req i (d, false) else 0) ≤ c.p ^ 2004 := by
      calc (∑ i : Vec t.k, ∑ d : f.D.ty,
            if ((x.pack b).1.2 q |>.old i (d, false)).1.isSome then
              (tile s (x.pack b)).req i (d, false) else 0)
          ≤ ∑ _i : Vec t.k, ∑ _d : f.D.ty, f.loadCap :=
            sum_le_sum fun i _ => sum_le_sum fun d _ => by split <;> [exact h i (d, false); exact Nat.zero_le _]
        _ = 2 ^ t.k * (Fintype.card f.D.ty * f.loadCap) := by
            simp only [sum_const, card_univ, card_vec, smul_eq_mul]
        _ ≤ c.p * (c.p * c.p ^ 2002) := by gcongr
        _ = c.p ^ 2004 := by ring
    have h2 : (∑ a : t.g.A.ty,
        if ((x.pack b).1.2 q |>.supply a).1.isSome then ((z b).width a).val else 0) ≤
        c.p ^ 2041 := by
      calc (∑ a : t.g.A.ty,
            if ((x.pack b).1.2 q |>.supply a).1.isSome then ((z b).width a).val else 0)
          ≤ ∑ _a : t.g.A.ty, c.p ^ 2040 :=
            sum_le_sum fun a _ => by
              split
              · exact (Nat.lt_succ_iff.mp ((z b).width a).isLt).trans_eq hcap
              · exact Nat.zero_le _
        _ = Fintype.card t.g.A.ty * c.p ^ 2040 := by rw [sum_const, card_univ, smul_eq_mul]
        _ ≤ c.p * c.p ^ 2040 := Nat.mul_le_mul_right _ hA
        _ = c.p ^ 2041 := by ring
    have h3 : c.p ^ 2004 ≤ c.p ^ 2041 := p_pow_le_p_pow c (by decide)
    have h4 : 2 * c.p ^ 2041 ≤ c.p ^ 2050 := mul_p_pow_le c (by omega) (by decide)
    omega

/-- Invoice reports fit. -/
lemma invoice_eq (z b k) :
    (x.invoice z b k).val = ∑ y, x.cost z (b, y) k := by
  apply fill_eq
  have hY := p12_card_Y_le_H t
  have hle (y : t.Y) : x.cost z (b, y) k ≤ c.p ^ 2050 := by
    have := x.cost_le z (b, y) k
    rwa [shield_eq] at this
  calc (∑ y : t.Y, x.cost z (b, y) k)
      ≤ ∑ _y : t.Y, c.p ^ 2050 := sum_le_sum fun y _ => hle y
    _ = Fintype.card t.Y * c.p ^ 2050 := by rw [sum_const, card_univ, smul_eq_mul]
    _ ≤ c.H * c.p ^ 2050 := Nat.mul_le_mul_right _ hY
    _ < c.H * c.H ^ 7 := Nat.mul_lt_mul_of_pos_left (p12_pow_lt_H7 c (by decide)) (ScaleAux.H_pos c)
    _ = rad c := by unfold rad; ring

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

/-- Jobs verify exactly ticket acceptance, invoice report and canonical box file (relative
to tickets read). -/
lemma sold (v : t.Cashier) (d e u) (need : v.Need m.inspect d)
    (see : x.b = s.tape.get u) (b : t.BoxFile) (get : m.saved.get u = b)
    (z) (tz : m.tickets b = z) (r) :
    verdict d e u (m.sell v x.net x.i r) =
      yes (x.auction.accepts z ∧ r = x.invoice z ∧ b = x.boxes m z) := by
  let f' (w) : Mark Field := ((x.auction.panel w |>.valid (z w)) ∧
    b w = x.boxes m z w, x.cost z w)
  rw [Memory.sell, need.eval _ _ _ _ _ (fun i y => f' (i, y))]
  · rw [claims_iff _ (x.invoice z) (x.invoice_eq z)]
    simp only [f', forall_and, ← funext_iff, Auction.accepts]
    rw [and_assoc, @and_comm (b = _)]
  · intro i y
    have h : f' (i, y) = m.tally (x.pack (i, y)) (b (i, y)) := by
      subst z
      rfl
    rw [h, ← get]
    unfold pack
    rw [see]
    rfl

end Point

end Turn

end CashierSec

/-! ## 3. Branch (`Press/Branch.lean`) -/

section BranchSec

namespace Turn

variable {c : Scale} {f : Format c} (t : Turn f)

/-- Public guesses: three reports. -/
abbrev Seed := t.Summary × t.Invoice × t.Returns

/-- Branch: add private files. -/
abbrev Branch := t.Seed × t.Secret

instance : Fintype t.Seed := by
  let _ : Fintype t.Summary := inferInstance
  let _ : Fintype t.Invoice := inferInstance
  let _ : Fintype t.Returns := inferInstance
  exact inferInstance

instance : Fintype t.Secret := by
  let _ : Fintype t.BoxFile := inferInstance
  let _ : Fintype t.CellFile := inferInstance
  exact inferInstance

instance : Fintype t.Branch := inferInstance

/-- Underlying tickets/digits. -/
abbrev Play := t.Tickets × t.Digits

/-- New exponent from reports. -/
def change (a : Header f) (inv : t.Invoice) (ret : t.Returns) : ℤ :=
  a.exponent.val + (t.delta inv + ↑(roll ret ()))

/-- Exponent update with overflow fallback. -/
def exponent (a : Header f) (inv : t.Invoice) (ret : t.Returns) :
    Signed (radius c) :=
  let n := t.change a inv ret
  if h : n.natAbs ≤ radius c then ⟨n, h⟩ else default

lemma exponent_gates :
    Gates (fun p : Header f × t.Invoice × t.Returns => t.exponent p.1 p.2.1 p.2.2)
      (toll c (shield 200000)) := by
  let S := Header f × t.Invoice × t.Returns
  have : Finite (Header f) := bus_finite (Header f)
  let D0 := Deck.own S
  let R := radius c
  have hR_lt : R < 2 ^ (3 * c.h) := p12_radius_lt_two_pow c
  have h2R_lt : 2 * R < 2 ^ (3 * c.h + 1) := by rw [pow_succ]; omega
  have hp100 := p_ge_100 c
  have h3h4 : 3 * c.h + 3 ≤ 4 * c.h := by
    have : 3 ≤ c.h := by
      rw [h_eq_p_pow]
      exact (by omega : 3 ≤ c.p).trans (by simpa using p_pow_le_p_pow c (by decide : 1 ≤ 10000))
    omega
  have hpos_lt (p : S) : roll p.2.1 .pos < 2 ^ (2 * c.h) :=
    p12_roll_lt_two_pow (p12_card_Boxes_le t) p.2.1 .pos
  have hneg_lt (p : S) : roll p.2.1 .neg < 2 ^ (2 * c.h) :=
    p12_roll_lt_two_pow (p12_card_Boxes_le t) p.2.1 .neg
  have hret_lt (p : S) : roll p.2.2 () < 2 ^ (2 * c.h) :=
    p12_roll_lt_two_pow (p12_card_Cells_le t) p.2.2 ()
  have hhdr0 : Cost D0 (fun p : S => headerEquiv f p.1) 0 := CostAux.fst (CostAux.own S)
  have hexp0 : Cost D0 (fun p : S => p.1.exponent) 0 := CostAux.snd (CostAux.snd hhdr0)
  have hu : Cost D0 (fun p : S => (Signed.equiv R p.1.exponent).val) 0 :=
    CostAux.fin_val (CostAux.congr hexp0 (fun _ => rfl))
  have hu_lt (p : S) : (Signed.equiv R p.1.exponent).val < 2 ^ (3 * c.h + 1) := by
    have := (Signed.equiv R p.1.exponent).isLt
    rw [pow_succ]; omega
  have hinv : Cost D0 (fun p : S => p.2.1) 0 := CostAux.fst (CostAux.snd (CostAux.own S))
  have hret0 : Cost D0 (fun p : S => p.2.2) 0 := CostAux.snd (CostAux.snd (CostAux.own S))
  have hpos : Cost D0 (fun p : S => roll p.2.1 .pos)
      (Nat.card t.Boxes * (16 * (2 * c.h))) := by
    have h := CostAux.sumNat (D := D0) (f := fun (p : S) (b : t.Boxes) => (p.2.1 b .pos).val)
      (ks := fun _ => 0) univ (fun b => CostAux.fin_val (CostAux.eval (CostAux.eval hinv b) .pos))
    rw [sum_const_zero, zero_add, card_univ, ← Nat.card_eq_fintype_card] at h
    exact CostAux.le h (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 16 (span_le_of_lt hpos_lt)))
  have hneg : Cost D0 (fun p : S => roll p.2.1 .neg)
      (Nat.card t.Boxes * (16 * (2 * c.h))) := by
    have h := CostAux.sumNat (D := D0) (f := fun (p : S) (b : t.Boxes) => (p.2.1 b .neg).val)
      (ks := fun _ => 0) univ (fun b => CostAux.fin_val (CostAux.eval (CostAux.eval hinv b) .neg))
    rw [sum_const_zero, zero_add, card_univ, ← Nat.card_eq_fintype_card] at h
    exact CostAux.le h (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 16 (span_le_of_lt hneg_lt)))
  have hret : Cost D0 (fun p : S => roll p.2.2 ())
      (Nat.card t.Cells * (16 * (2 * c.h))) := by
    have h := CostAux.sumNat (D := D0) (f := fun (p : S) (w : t.Cells) => (p.2.2 w ()).val)
      (ks := fun _ => 0) univ (fun w => CostAux.fin_val (CostAux.eval (CostAux.eval hret0 w) ()))
    rw [sum_const_zero, zero_add, card_univ, ← Nat.card_eq_fintype_card] at h
    exact CostAux.le h (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 16 (span_le_of_lt hret_lt)))
  have hup := CostAux.addNat hu hpos
  have hP := CostAux.addNat hup hret
  have hQ := CostAux.addNat (CostAux.const D0 (2 * R)) hneg
  have hok1 := CostAux.leNat hneg hP
  have hok2 := CostAux.leNat hP hQ
  have hok : Cost D0 (fun p : S =>
      roll p.2.1 .neg ≤ (Signed.equiv R p.1.exponent).val + roll p.2.1 .pos + roll p.2.2 () ∧
      (Signed.equiv R p.1.exponent).val + roll p.2.1 .pos + roll p.2.2 () ≤
        2 * R + roll p.2.1 .neg) _ :=
    CostAux.map (CostAux.pair hok1 hok2) GatesAux.andProp
  have hsub := CostAux.subNat hP hneg
  have hout := CostAux.iteNat hok hsub (CostAux.const D0 R)
  have hout_lt (p : S) :
      (if roll p.2.1 .neg ≤ (Signed.equiv R p.1.exponent).val + roll p.2.1 .pos + roll p.2.2 () ∧
          (Signed.equiv R p.1.exponent).val + roll p.2.1 .pos + roll p.2.2 () ≤
            2 * R + roll p.2.1 .neg then
        (Signed.equiv R p.1.exponent).val + roll p.2.1 .pos + roll p.2.2 () - roll p.2.1 .neg
      else R) < 2 * R + 1 := by
    split <;> omega
  have hfin := CostAux.fin (n := 2 * R + 1) hout_lt hout
  have hcongr := CostAux.congr hfin
    (show ∀ p : S, _ = Signed.equiv R (t.exponent p.1 p.2.1 p.2.2) from fun p => by
      apply Fin.ext
      have hu_eq : (Signed.equiv R p.1.exponent).val = (p.1.exponent.val + ↑(radius c)).toNat := rfl
      have hchg : t.change p.1 p.2.1 p.2.2 =
          p.1.exponent.val + (↑(roll p.2.1 .pos) - ↑(roll p.2.1 .neg) + ↑(roll p.2.2 ())) := rfl
      have hexp := p.1.exponent.bound
      dsimp only [exponent]
      by_cases h2 : (t.change p.1 p.2.1 p.2.2).natAbs ≤ radius c
      · have h1 :
            roll p.2.1 .neg ≤ (Signed.equiv R p.1.exponent).val + roll p.2.1 .pos + roll p.2.2 () ∧
            (Signed.equiv R p.1.exponent).val + roll p.2.1 .pos + roll p.2.2 () ≤
              2 * R + roll p.2.1 .neg := by rw [hu_eq]; rw [hchg] at h2; dsimp only [R]; omega
        rw [ite_eq_left h1, dite_eq_left h2, hu_eq]
        change (p.1.exponent.val + ↑(radius c)).toNat + roll p.2.1 .pos + roll p.2.2 () -
            roll p.2.1 .neg =
          (t.change p.1 p.2.1 p.2.2 + ↑(radius c)).toNat
        rw [hchg]
        omega
      · have h1 :
            ¬ (roll p.2.1 .neg ≤ (Signed.equiv R p.1.exponent).val + roll p.2.1 .pos + roll p.2.2 () ∧
              (Signed.equiv R p.1.exponent).val + roll p.2.1 .pos + roll p.2.2 () ≤
                2 * R + roll p.2.1 .neg) := by rw [hu_eq]; rw [hchg] at h2; dsimp only [R]; omega
        rw [ite_eq_right h1, dite_eq_right h2]
        change radius c = (0 + (radius c : ℤ)).toNat
        omega)
  have hsp_u : span (fun p : S => (Signed.equiv R p.1.exponent).val) ≤ 4 * c.h :=
    span_le_of_lt (fun p => (hu_lt p).trans (Nat.pow_lt_pow_right (by decide) (by omega)))
  have hsp_pos : span (fun p : S => roll p.2.1 .pos) ≤ 4 * c.h :=
    span_le_of_lt (fun p => (hpos_lt p).trans (Nat.pow_lt_pow_right (by decide) (by omega)))
  have hsp_neg : span (fun p : S => roll p.2.1 .neg) ≤ 4 * c.h :=
    span_le_of_lt (fun p => (hneg_lt p).trans (Nat.pow_lt_pow_right (by decide) (by omega)))
  have hsp_ret : span (fun p : S => roll p.2.2 ()) ≤ 4 * c.h :=
    span_le_of_lt (fun p => (hret_lt p).trans (Nat.pow_lt_pow_right (by decide) (by omega)))
  have hsp_2R : span (fun _ : S => 2 * R) ≤ 4 * c.h :=
    span_le_of_lt (fun _ => h2R_lt.trans (Nat.pow_lt_pow_right (by decide) (by omega)))
  have hsp_R : span (fun _ : S => R) ≤ 4 * c.h :=
    span_le_of_lt (fun _ => hR_lt.trans (Nat.pow_lt_pow_right (by decide) (by omega)))
  have hsp_up : span (fun p : S => (Signed.equiv R p.1.exponent).val + roll p.2.1 .pos) ≤ 4 * c.h :=
    span_le_of_lt (fun p => by
      have h1 := hu_lt p
      have h2 := (hpos_lt p).trans (Nat.pow_lt_pow_right (by decide) (show 2 * c.h < 3 * c.h + 1 by omega))
      have h3 : 2 ^ (3 * c.h + 1) + 2 ^ (3 * c.h + 1) = 2 ^ (3 * c.h + 2) := by rw [pow_succ]; ring
      exact (Nat.add_lt_add h1 h2).trans_le (h3.le.trans (Nat.pow_le_pow_right (by decide) (by omega))))
  have hsp_P : span (fun p : S =>
      (Signed.equiv R p.1.exponent).val + roll p.2.1 .pos + roll p.2.2 ()) ≤ 4 * c.h :=
    span_le_of_lt (fun p => by
      have h1 := hu_lt p
      have h2 := (hpos_lt p).trans (Nat.pow_lt_pow_right (by decide) (show 2 * c.h < 3 * c.h + 1 by omega))
      have h3 := (hret_lt p).trans (Nat.pow_lt_pow_right (by decide) (show 2 * c.h < 3 * c.h + 1 by omega))
      have h4 : 2 ^ (3 * c.h + 1) + 2 ^ (3 * c.h + 1) + 2 ^ (3 * c.h + 1) ≤ 2 ^ (3 * c.h + 3) := by
        rw [show 3 * c.h + 3 = (3 * c.h + 1) + 2 by omega, pow_add 2 (3 * c.h + 1) 2]; omega
      exact (by omega : _ < 2 ^ (3 * c.h + 1) + 2 ^ (3 * c.h + 1) + 2 ^ (3 * c.h + 1)).trans_le
        (h4.trans (Nat.pow_le_pow_right (by decide) h3h4)))
  have hsp_Q : span (fun p : S => 2 * R + roll p.2.1 .neg) ≤ 4 * c.h :=
    span_le_of_lt (fun p => by
      have h1 := h2R_lt
      have h2 := (hneg_lt p).trans (Nat.pow_lt_pow_right (by decide) (show 2 * c.h < 3 * c.h + 1 by omega))
      have h3 : 2 ^ (3 * c.h + 1) + 2 ^ (3 * c.h + 1) = 2 ^ (3 * c.h + 2) := by rw [pow_succ]; ring
      exact (Nat.add_lt_add h1 h2).trans_le (h3.le.trans (Nat.pow_le_pow_right (by decide) (by omega))))
  have hsp_sub : span (fun p : S =>
      (Signed.equiv R p.1.exponent).val + roll p.2.1 .pos + roll p.2.2 () - roll p.2.1 .neg) ≤ 4 * c.h :=
    span_le_of_lt (fun p => (Nat.sub_le _ _).trans_lt (by
      have h1 := hu_lt p
      have h2 := (hpos_lt p).trans (Nat.pow_lt_pow_right (by decide) (show 2 * c.h < 3 * c.h + 1 by omega))
      have h3 := (hret_lt p).trans (Nat.pow_lt_pow_right (by decide) (show 2 * c.h < 3 * c.h + 1 by omega))
      have h4 : 2 ^ (3 * c.h + 1) + 2 ^ (3 * c.h + 1) + 2 ^ (3 * c.h + 1) ≤ 2 ^ (3 * c.h + 3) := by
        rw [show 3 * c.h + 3 = (3 * c.h + 1) + 2 by omega, pow_add 2 (3 * c.h + 1) 2]; omega
      exact (by omega : _ < 2 ^ (3 * c.h + 1) + 2 ^ (3 * c.h + 1) + 2 ^ (3 * c.h + 1)).trans_le
        (h4.trans (Nat.pow_le_pow_right (by decide) h3h4))))
  change Cost D0 (fun p : S => Signed.equiv R (t.exponent p.1 p.2.1 p.2.2)) (toll c (shield 200000))
  refine CostAux.le hcongr ?_
  rw [shield_eq, toll_eq]
  have hB1 : Nat.card t.Boxes * (16 * (2 * c.h)) ≤ c.E / c.H * c.p ^ 10004 := by
    rw [h_eq_p_pow]
    calc Nat.card t.Boxes * (16 * (2 * c.p ^ 10000))
        ≤ (c.E / c.H * c.p ^ 3) * (32 * c.p ^ 10000) :=
          Nat.mul_le_mul (p12_card_Boxes_le t) (le_of_eq (by ring))
      _ = 32 * (c.E / c.H * c.p ^ 10003) := by ring
      _ ≤ c.p * (c.E / c.H * c.p ^ 10003) := Nat.mul_le_mul_right _ (by omega)
      _ = c.E / c.H * c.p ^ 10004 := by ring
  have hC1 : Nat.card t.Cells * (16 * (2 * c.h)) ≤ c.E / c.H * c.p ^ 10004 := by
    rw [h_eq_p_pow]
    calc Nat.card t.Cells * (16 * (2 * c.p ^ 10000))
        ≤ (c.E / c.H * c.p ^ 3) * (32 * c.p ^ 10000) :=
          Nat.mul_le_mul (p12_card_Cells_le t) (le_of_eq (by ring))
      _ = 32 * (c.E / c.H * c.p ^ 10003) := by ring
      _ ≤ c.p * (c.E / c.H * c.p ^ 10003) := Nat.mul_le_mul_right _ (by omega)
      _ = c.E / c.H * c.p ^ 10004 := by ring
  have hlin : 2000 * c.h + 100 ≤ c.E / c.H * c.p ^ 10004 := by
    have h1 : 2000 * c.h + 100 ≤ 2001 * c.p ^ 10000 := by
      rw [h_eq_p_pow]; have : 100 ≤ c.p ^ 10000 := (by omega : 100 ≤ c.p).trans
        (by simpa using p_pow_le_p_pow c (by decide : 1 ≤ 10000))
      omega
    have h2 : 2001 ≤ c.p := (by decide : 2001 ≤ 2 ^ 11).trans (two_pow_le_p c (by decide))
    have h3 : 2001 * c.p ^ 10000 ≤ c.p ^ 10004 := mul_p_pow_le c h2 (by decide)
    exact (h1.trans h3).trans (Nat.le_mul_of_pos_left _ (E_div_H_pos c))
  have hfin_le : 12 * (c.E / c.H * c.p ^ 10004) ≤ c.E / c.H * c.p ^ 200000 := by
    calc 12 * (c.E / c.H * c.p ^ 10004)
        ≤ c.p * (c.E / c.H * c.p ^ 10004) := Nat.mul_le_mul_right _ (by omega)
      _ = c.E / c.H * c.p ^ 10005 := by ring
      _ ≤ c.E / c.H * c.p ^ 200000 := Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide))
  omega

/-- Assemble new header. -/
def header (g : Frame t.D t.Cells t.Y) (l : t.NewLines) (n : Signed (radius c)) :
    Header t.next := ⟨g, l, n⟩

lemma header_gates :
    Gates (fun p : Frame t.D t.Cells t.Y × t.NewLines × Signed (radius c) =>
      t.header p.1 p.2.1 p.2.2) 0 := by
  change Cost (Deck.own (t.next.Graph × t.next.Lines × Signed (radius c)))
    (fun p : t.next.Graph × t.next.Lines × Signed (radius c) => p) 0
  exact CostAux.own _

/-- Header update from reports. -/
def update (a : Header f) (r : t.Seed) : Header t.next :=
  let p := t.pattern a r.1
  let mode := t.pick r.2.1
  t.header (p.plan mode).graph (t.send a.lines p mode (t.vote r.1))
    (t.exponent a r.2.1 r.2.2)

lemma pick_gates : Gates t.pick (toll c (shield 200000)) := by
  unfold pick
  let D0 := Deck.own t.Invoice
  have hp100 := p_ge_100 c
  have ht_lt (r : t.Invoice) : roll r (.cost true) < 2 ^ (2 * c.h) :=
    p12_roll_lt_two_pow (p12_card_Boxes_le t) r (.cost true)
  have hf_lt (r : t.Invoice) : roll r (.cost false) < 2 ^ (2 * c.h) :=
    p12_roll_lt_two_pow (p12_card_Boxes_le t) r (.cost false)
  have ht : Cost D0 (fun r : t.Invoice => roll r (.cost true))
      (Nat.card t.Boxes * (16 * (2 * c.h))) := by
    have h := CostAux.sumNat (D := D0) (f := fun (r : t.Invoice) (b : t.Boxes) => (r b (.cost true)).val)
      (ks := fun _ => 0) univ
      (fun b => CostAux.fin_val (CostAux.eval (CostAux.eval (CostAux.own t.Invoice) b) (.cost true)))
    rw [sum_const_zero, zero_add, card_univ, ← Nat.card_eq_fintype_card] at h
    exact CostAux.le h (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 16 (span_le_of_lt ht_lt)))
  have hf : Cost D0 (fun r : t.Invoice => roll r (.cost false))
      (Nat.card t.Boxes * (16 * (2 * c.h))) := by
    have h := CostAux.sumNat (D := D0) (f := fun (r : t.Invoice) (b : t.Boxes) => (r b (.cost false)).val)
      (ks := fun _ => 0) univ
      (fun b => CostAux.fin_val (CostAux.eval (CostAux.eval (CostAux.own t.Invoice) b) (.cost false)))
    rw [sum_const_zero, zero_add, card_univ, ← Nat.card_eq_fintype_card] at h
    exact CostAux.le h (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 16 (span_le_of_lt hf_lt)))
  have hlt := CostAux.ltNat ht hf
  have hdec : Cost D0 (fun r : t.Invoice => decide (roll r (.cost true) < roll r (.cost false))) _ :=
    CostAux.decide_wire _ hlt
  have hspt : span (fun r : t.Invoice => roll r (.cost true)) ≤ 2 * c.h := span_le_of_lt ht_lt
  have hspf : span (fun r : t.Invoice => roll r (.cost false)) ≤ 2 * c.h := span_le_of_lt hf_lt
  refine CostAux.le hdec ?_
  rw [shield_eq, toll_eq]
  have hB1 : Nat.card t.Boxes * (16 * (2 * c.h)) ≤ c.E / c.H * c.p ^ 10004 := by
    rw [h_eq_p_pow]
    calc Nat.card t.Boxes * (16 * (2 * c.p ^ 10000))
        ≤ (c.E / c.H * c.p ^ 3) * (32 * c.p ^ 10000) :=
          Nat.mul_le_mul (p12_card_Boxes_le t) (le_of_eq (by ring))
      _ = 32 * (c.E / c.H * c.p ^ 10003) := by ring
      _ ≤ c.p * (c.E / c.H * c.p ^ 10003) := Nat.mul_le_mul_right _ (by omega)
      _ = c.E / c.H * c.p ^ 10004 := by ring
  have hlin : 16 * (2 * c.h) ≤ c.E / c.H * c.p ^ 10004 := by
    rw [h_eq_p_pow]
    have hmul : 16 * (2 * c.p ^ 10000) = 32 * c.p ^ 10000 := by ring
    rw [hmul]
    exact (mul_p_pow_le c (by omega : 32 ≤ c.p) (by decide : 10000 + 1 ≤ 10004)).trans
      (Nat.le_mul_of_pos_left _ (E_div_H_pos c))
  have h3 : 4 * (c.E / c.H * c.p ^ 10004) ≤ c.E / c.H * c.p ^ 200000 := by
    calc 4 * (c.E / c.H * c.p ^ 10004)
        ≤ c.p * (c.E / c.H * c.p ^ 10004) := Nat.mul_le_mul_right _ (by omega)
      _ = c.E / c.H * c.p ^ 10005 := by ring
      _ ≤ c.E / c.H * c.p ^ 200000 := Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide))
  omega

lemma update_gates :
    Gates (fun p : Header f × t.Seed => t.update p.1 p.2) (toll c (shield 240000)) := by
  unfold update
  let S := Header f × t.Seed
  let D0 := Deck.own S
  have ha : Cost D0 (fun p : S => p.1) 0 := CostAux.fst (CostAux.own S)
  have hr1 : Cost D0 (fun p : S => p.2.1) 0 := CostAux.fst (CostAux.snd (CostAux.own S))
  have hr2 : Cost D0 (fun p : S => p.2.2.1) 0 :=
    CostAux.fst (CostAux.snd (CostAux.snd (CostAux.own S)))
  have hr3 : Cost D0 (fun p : S => p.2.2.2) 0 :=
    CostAux.snd (CostAux.snd (CostAux.snd (CostAux.own S)))
  have hpat := CostAux.map (CostAux.pair ha hr1) t.pattern_gates
  let fPat : S → t.Pat := fun p => t.pattern p.1 p.2.1
  let D1 := deckAdd D0 fPat
  have hmode := CostAux.map (CostAux.weaken hr2 fPat) t.pick_gates
  let fMode : S → Bool := fun p => t.pick p.2.2.1
  let D2 := deckAdd D1 fMode
  have hpat2 : Cost D2 fPat 0 := CostAux.weaken (CostAux.last D0 fPat) fMode
  have hmode2 : Cost D2 fMode 0 := CostAux.last D1 fMode
  have ha2 : Cost D2 (fun p : S => p.1) 0 := CostAux.weaken (CostAux.weaken ha fPat) fMode
  have hr12 : Cost D2 (fun p : S => p.2.1) 0 := CostAux.weaken (CostAux.weaken hr1 fPat) fMode
  have hr22 : Cost D2 (fun p : S => p.2.2.1) 0 := CostAux.weaken (CostAux.weaken hr2 fPat) fMode
  have hr32 : Cost D2 (fun p : S => p.2.2.2) 0 := CostAux.weaken (CostAux.weaken hr3 fPat) fMode
  have hgraph : Cost D2 (fun p : S => (fPat p |>.plan (fMode p)).graph)
      (4 * width (Frame t.D t.Cells t.Y)) := by
    have hmt : Cost D2 (fun p : S => fMode p = true) 0 := CostAux.map hmode2 GatesAux.true_eq
    have hgt : Cost D2 (fun p : S => (fPat p |>.plan true).graph) 0 :=
      CostAux.fst (CostAux.eval (CostAux.snd (CostAux.snd hpat2)) true)
    have hgf : Cost D2 (fun p : S => (fPat p |>.plan false).graph) 0 :=
      CostAux.fst (CostAux.eval (CostAux.snd (CostAux.snd hpat2)) false)
    exact CostAux.le (CostAux.congr (CostAux.itePin hmt hgt hgf)
      (fun p => by cases fMode p <;> rfl))
      (by change 0 + (0 + 0) + 4 * width (Frame t.D t.Cells t.Y) ≤ _; omega)
  have hvote := CostAux.map hr12 t.vote_gates
  have hlines := CostAux.map
    (CostAux.pair (CostAux.fst (CostAux.snd ha2))
      (CostAux.pair hpat2 (CostAux.pair hmode2 hvote)))
    t.send_gates
  have hexp := CostAux.map (CostAux.pair ha2 (CostAux.pair hr22 hr32)) t.exponent_gates
  have hhdr := CostAux.map (CostAux.pair hgraph (CostAux.pair hlines hexp)) t.header_gates
  have hall := CostAux.bind hpat (CostAux.bind hmode hhdr)
  refine CostAux.le hall ?_
  have hp100 := p_ge_100 c
  have hwGraph : 4 * width (Frame t.D t.Cells t.Y) ≤ toll c 200000 := by
    change 4 * width (t.Cells → Port t.D → t.Cells × t.Y) ≤ _
    rw [width_fun, width_fun, width_prod, toll_eq]
    have hD' : Nat.card (Port t.D) ≤ 2 * c.p := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
      have := t.dirs.trans (M_le_p c); omega
    have wC := p12_width_Cells_le t
    have wY := p12_width_Y_le t
    have hCY : width t.Cells + width t.Y ≤ 3 * c.p ^ 20001 := by
      have : c.p ≤ c.p ^ 20001 := by simpa using p_pow_le_p_pow c (by decide : 1 ≤ 20001)
      omega
    calc 4 * (Nat.card t.Cells * (Nat.card (Port t.D) * (width t.Cells + width t.Y)))
        ≤ 4 * ((c.E / c.H * c.p ^ 3) * ((2 * c.p) * (3 * c.p ^ 20001))) := by
          gcongr; exact p12_card_Cells_le t
      _ = 24 * (c.E / c.H * c.p ^ 20005) := by ring
      _ ≤ c.p * (c.E / c.H * c.p ^ 20005) := Nat.mul_le_mul_right _ (by omega)
      _ = c.E / c.H * c.p ^ 20006 := by ring
      _ ≤ c.E / c.H * c.p ^ 200000 := Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide))
  simp only [shield_eq]
  have h1 : toll c 200000 ≤ toll c 230000 := toll_mono c (by decide)
  have h2 : toll c 210000 ≤ toll c 230000 := toll_mono c (by decide)
  have h6 : 6 * toll c 230000 ≤ toll c 240000 := mul_toll_le c (by omega) (by decide)
  omega

variable {t : Turn f} {P : t.Protocol} {s : Stock f}

/-- Recover play from branch. -/
def Memory.decode (m : Memory P s) (b : t.Branch) : t.Play :=
  (m.tickets b.2.1, m.digits b.2.2)

namespace Point

variable (x : Point P s) (m : Memory P s)

/-- Canonical reports. -/
def seed (z : t.Tickets) (j : t.Digits) : t.Seed :=
  (x.summary, x.invoice z, t.returns j)

/-- Canonical globals and files for a play. -/
def branch (r : t.Play) : t.Branch :=
  (x.seed r.1 r.2, x.boxes m r.1, x.cells m r.1 r.2)

lemma left : Function.LeftInverse m.decode (x.branch m) :=
  fun _ => Prod.ext (x.tickets m _) (x.digits_read m _ _)

/-- Legality: precisely one branch per winning play (and none outside window). -/
def legal (b : t.Branch) : Prop :=
  P.window x.a ∧ x.wins (m.decode b).1 ∧ b = x.branch m (m.decode b)

/-- Updated header on canonical reports. -/
def up (z j) := t.update x.a (x.seed z j)

/-- Intended exponent fits on such branch. -/
lemma up_exponent (hw : P.window x.a) (z j) :
    (x.up z j).exponent.val = x.shift z j := by
  have small : (t.change x.a (x.invoice z) (t.returns j)).natAbs ≤ radius c := by
    unfold Protocol.window at hw
    unfold change Turn.delta
    have hpos : roll (x.invoice z) .pos ≤ Fintype.card t.Boxes * rad c := by
      have := roll_bound (x.invoice z) .pos
      rwa [Nat.card_eq_fintype_card] at this
    have hneg : roll (x.invoice z) .neg ≤ Fintype.card t.Boxes * rad c := by
      have := roll_bound (x.invoice z) .neg
      rwa [Nat.card_eq_fintype_card] at this
    have hret : roll (t.returns j) () ≤ Fintype.card t.Cells * rad c := by
      have := roll_bound (t.returns j) ()
      rwa [Nat.card_eq_fintype_card] at this
    have hp100 := p_ge_100 c
    have hB : Fintype.card t.Boxes * rad c ≤ c.E * c.H ^ 8 := by
      rw [← Nat.card_eq_fintype_card]
      have h1 : Nat.card t.Boxes ≤ c.E / c.H * c.p ^ 3 := p12_card_Boxes_le t
      have h2 : c.p ^ 3 ≤ c.H := by
        rw [c.p_eq, c.H_eq, ← pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        obtain ⟨_, _, _, _, _, _, _, aj, aH, _, _⟩ := c.levels; nlinarith
      calc Nat.card t.Boxes * rad c
          ≤ (c.E / c.H * c.p ^ 3) * c.H ^ 8 := Nat.mul_le_mul_right _ h1
        _ ≤ (c.E / c.H * c.H) * c.H ^ 8 := by gcongr
        _ = c.E * c.H ^ 8 := by rw [Nat.div_mul_cancel (H_dvd_E c)]
    have hC : Fintype.card t.Cells * rad c ≤ c.E * c.H ^ 8 := by
      rw [← Nat.card_eq_fintype_card]
      have h1 : Nat.card t.Cells ≤ c.E / c.H * c.p ^ 3 := p12_card_Cells_le t
      have h2 : c.p ^ 3 ≤ c.H := by
        rw [c.p_eq, c.H_eq, ← pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        obtain ⟨_, _, _, _, _, _, _, aj, aH, _, _⟩ := c.levels; nlinarith
      calc Nat.card t.Cells * rad c
          ≤ (c.E / c.H * c.p ^ 3) * c.H ^ 8 := Nat.mul_le_mul_right _ h1
        _ ≤ (c.E / c.H * c.H) * c.H ^ 8 := by gcongr
        _ = c.E * c.H ^ 8 := by rw [Nat.div_mul_cancel (H_dvd_E c)]
    have haim : aim c ≤ c.E * c.H ^ 8 := by
      unfold aim
      have hr : 64 * c.r ≤ c.H ^ 8 := by
        have h1 : 64 ≤ 2 ^ 6 := by decide
        have h2 : c.r = 2 ^ c.R := c.r_eq
        rw [h2, c.H_eq, ← pow_mul]
        calc 64 * 2 ^ c.R ≤ 2 ^ 6 * 2 ^ c.R := Nat.mul_le_mul_right _ h1
          _ = 2 ^ (6 + c.R) := (pow_add 2 6 c.R).symm
          _ ≤ 2 ^ (c.dH * 8) := Nat.pow_le_pow_right (by decide) (by
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := c.levels
              omega)
      calc 64 * c.r * c.E = c.E * (64 * c.r) := by ring
        _ ≤ c.E * c.H ^ 8 := Nat.mul_le_mul_left _ hr
    have hlim : P.limit ≤ c.E * c.H ^ 8 := by
      have hpH : c.p ≤ c.H ^ 8 := by
        rw [c.p_eq, c.H_eq, ← pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        obtain ⟨_, _, _, _, _, _, _, aj, aH, _, _⟩ := c.levels; omega
      exact P.bar.trans (Nat.mul_le_mul_left _ hpH)
    have hrad : 5 * (c.E * c.H ^ 8) ≤ radius c := by
      unfold radius
      have h5 : 5 ≤ c.H ^ 12 := by
        have hH2 : 2 ≤ c.H := by
          rw [c.H_eq]
          exact Nat.le_self_pow (by obtain ⟨_, _, _, _, _, _, _, _, aH, _, _⟩ := c.levels; omega) 2
        calc 5 ≤ 2 ^ 12 := by decide
          _ ≤ c.H ^ 12 := Nat.pow_le_pow_left hH2 12
      calc 5 * (c.E * c.H ^ 8) = c.E * (5 * c.H ^ 8) := by ring
        _ ≤ c.E * (c.H ^ 12 * c.H ^ 8) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h5)
        _ = c.E * c.H ^ 20 := by ring
    omega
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

/-- Child satisfies invariant for winning play. -/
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

/-- New term value given branch. -/
def value (e : c.Exterior) (b : t.Branch) := m.cell.value (t.update x.a b.1) b.2.2 e

/-- Thus child value on canonical branch within window is the intended term. -/
lemma value_eq (hw : P.window x.a) (e) (r : t.Play) :
    x.value m e (x.branch m r) = x.term e r.1 r.2 := by
  change m.cell.value (x.up r.1 r.2) (x.cells m r.1 r.2) e = _
  dsimp only [Stock.value]
  rw [x.up_exponent hw, x.up_row, x.up_ext]
  rfl

/-- Sum over legal branches approximates parent: expansion over winning plays within window;
discard otherwise. -/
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

end Point

end Turn

end BranchSec

end Conjectures.Bsd.UpperSsFlatsBarrierV3.Press
