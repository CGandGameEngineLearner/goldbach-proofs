import Mathlib
import Conjectures.Bsd.ClosureShaFlatsIndstepV1
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Balance
import Conjectures.Bsd.FlatsIndstepDeployApiV1.M09DeployScanScriptBlocks
import Conjectures.Bsd.UpperSsFlatsBarrierV3.P07MapsStageOrderRunStock
import Conjectures.Bsd.UpperSsFlatsBarrierV3.P09IndexRibbonPackageBench

/-!
`Press` Wave 6 (`P10`): `Assembly`, `Meter`, `Evaluate`, `Finale`.
Source attribution: `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0):
`OAI/NumberTheory/HeckeWeil/Flats/Press/{Assembly,Meter,Evaluate,Finale}.lean`.
-/

noncomputable section

open Finset
open scoped Classical
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.FlatsIndstepDeployApiV1
open Conjectures.Bsd.PatchUpperFaithfulV3.V3

namespace Conjectures.Bsd.UpperSsFlatsBarrierV3.Press

open scoped Circuit

/-! ## 1. `Assembly` (`Press/Assembly.lean`) -/

section AssemblySec

namespace Index

variable {c : Scale} {f : Format c} (k : Index f)

lemma outer_gates : Gates (@outer c) (c.h ^ 8) := by
  let D0 := Deck.own c.Outer
  have h1 : Cost D0 (fun a : c.Outer => a.1) 0 := CostAux.fst (CostAux.own c.Outer)
  have h2 : Cost D0 (fun a : c.Outer => a.2.castAdd c.innerFill) 0 :=
    CostAux.fin (fun a => (a.2.castAdd c.innerFill).isLt)
      (CostAux.fin_val (CostAux.snd (CostAux.own c.Outer)))
  exact CostAux.le (CostAux.pair h1 h2) (Nat.zero_le _)

private lemma origin_cost {σ : Type} {D : Deck σ} {aF : σ → f.Front}
    (ha : Cost D aF 0) (v : f.B) (p : f.Side) :
    Cost D (fun s => origin (aF s) v p) 0 := by
  unfold origin
  cases hp : p.2
  · exact CostAux.const D (v, 0)
  · have hhdr : Cost D (fun s => headerEquiv f (aF s).1) 0 := CostAux.fst ha
    have hgr : Cost D (fun s => (aF s).1.graph) 0 := CostAux.fst hhdr
    exact CostAux.eval (CostAux.eval hgr v) p

private lemma arc_cost {σ : Type} {D : Deck σ} {aF : σ → f.Front}
    (ha : Cost D aF 0) (v : f.B) (p : f.Side) :
    Cost D (fun s => arc (aF s) v p) 0 :=
  CostAux.pair (CostAux.fst (origin_cost ha v p)) (CostAux.const D p.1)

private lemma socket_cost {σ : Type} {D : Deck σ} {aF : σ → f.Front}
    (ha : Cost D aF 0) (v : f.B) (j : f.Jack) :
    Cost D (fun s => socket (aF s) v j) 0 := by
  have hhdr : Cost D (fun s => headerEquiv f (aF s).1) 0 := CostAux.fst ha
  have hlin : Cost D (fun s => (aF s).1.lines) 0 := CostAux.fst (CostAux.snd hhdr)
  exact CostAux.eval (CostAux.eval (CostAux.eval hlin v) j.1) j.2

lemma panel_gates : Gates (panel (f := f)) (toll c (shield 10000000)) := by
  let D0 := Deck.own f.Front
  have hch : Cost D0 (chunks (f := f)) (toll c (shield 100000)) := chunks_gates (f := f)
  have hq : Cost D0 (fun (a : f.Front) (r : f.B × f.Side) => arc a r.1 r.2) 0 := by
    have hpi : Cost D0 (fun (a : f.Front) (r : f.B × f.Side) => arc a r.1 r.2)
        (∑ _r : f.B × f.Side, 0) :=
      CostAux.pi fun r => arc_cost (CostAux.own f.Front) r.1 r.2
    simpa using hpi
  let nF : f.Front → f.B × f.Side → Part c :=
    fun a => batch (chunks a) (fun r : f.B × f.Side => arc a r.1 r.2)
  have hn : Cost D0 nF
      (toll c (shield 100000) +
        2 ^ shield 80 * sortCost (Nat.card f.Arc + Nat.card (f.B × f.Side))
          (width f.Arc + width (Part c))) :=
    CostAux.le (CostAux.map (CostAux.pair hch hq)
      (GatesAux.batch_wire (ι := f.Arc) (κ := f.B × f.Side) (α := Part c))) (by omega)
  let D1 := deckAdd D0 nF
  have ha1 : Cost D1 (fun a : f.Front => a) 0 := CostAux.weaken (CostAux.own f.Front) nF
  have hn1 : Cost D1 nF 0 := CostAux.last D0 nF
  have hmap : Gates (Option.map (@Prod.snd c.Outer (Stripe c))) (4 * (width (Stripe c) + 1)) :=
    CostAux.le (P09Aux.option_map_gates (CostAux.snd (CostAux.own (c.Outer × Stripe c)))) (by omega)
  have hper : ∀ v : f.B,
      Cost D1 (fun a : f.Front => panel a v)
        (∑ _j : f.Jack, (4 * (width (Stripe c) + 1))) := by
    intro v
    have hturn : Cost D1 (fun (a : f.Front) (p : f.Side) => (origin a v p).2) 0 := by
      have hpi : Cost D1 (fun (a : f.Front) (p : f.Side) => (origin a v p).2)
          (∑ _p : f.Side, 0) :=
        CostAux.pi fun p => CostAux.snd (origin_cost ha1 v p)
      simpa using hpi
    have hext : Cost D1 (fun (a : f.Front) (j : f.Jack) => (socket a v j).map Prod.snd)
        (∑ _j : f.Jack, (4 * (width (Stripe c) + 1))) :=
      CostAux.pi fun j =>
        CostAux.le (CostAux.map (socket_cost ha1 v j) hmap) (by omega)
    have hwant : Cost D1 (fun (a : f.Front) (p : f.Side) => nF a (v, p)) 0 := by
      have hpi : Cost D1 (fun (a : f.Front) (p : f.Side) => nF a (v, p)) (∑ _p : f.Side, 0) :=
        CostAux.pi fun p => CostAux.eval hn1 (v, p)
      simpa using hpi
    have hpack : Cost D1 (fun a : f.Front =>
        ((fun p => (origin a v p).2), (fun j => (socket a v j).map Prod.snd),
          (fun p => nF a (v, p)))) (∑ _j : f.Jack, (4 * (width (Stripe c) + 1))) :=
      CostAux.le (CostAux.pair hturn (CostAux.pair hext hwant)) (by omega)
    have hpack' : Cost D1 (fun a : f.Front => panelEquiv f (panel a v))
        (∑ _j : f.Jack, (4 * (width (Stripe c) + 1))) :=
      CostAux.congr hpack (fun _ => rfl)
    exact hpack'
  have htot := CostAux.bind hn (CostAux.pi hper)
  refine CostAux.le htot ?_
  rw [sum_const, card_univ, smul_eq_mul, sum_const, card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  have hdp := P09Aux.dp_ge_1000 c
  have hp := p_ge_100 c
  have h1 : toll c (shield 100000) ≤ toll c 1000000 := by
    rw [FlatsIndstepDeployApiV1.shield_eq]; exact P09Aux.toll_mono c (by decide)
  have h2 : 2 ^ shield 80 *
      sortCost (Nat.card f.Arc + Nat.card (f.B × f.Side)) (width f.Arc + width (Part c)) ≤
      toll c 1000000 := by
    rw [FlatsIndstepDeployApiV1.shield_eq]
    have hcard_sum : Nat.card f.Arc + Nat.card (f.B × f.Side) ≤ toll c 4 := by
      have hA : Nat.card f.Arc ≤ toll c 3 := P09Aux.card_Arc_le_toll f
      have hBS : Nat.card (f.B × f.Side) = 2 * Nat.card f.Arc := by
        unfold Format.Side Port Format.Arc
        rw [Nat.card_prod, Nat.card_prod, Nat.card_prod,
          Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
        ring
      have h3 : 3 * toll c 3 ≤ toll c 4 := by
        rw [P09Aux.toll_pow2 c 3, P09Aux.toll_pow2 c 4]
        calc 3 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + 3 * c.dp)
            ≤ 2 ^ 2 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + 3 * c.dp) := by
              gcongr; decide
          _ = 2 ^ (2 + (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + 3 * c.dp)) :=
              (pow_add _ _ _).symm
          _ ≤ 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + 4 * c.dp) :=
              Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hw : width f.Arc + width (Part c) ≤ 2 ^ (20003 * c.dp) := by
      have hwB : width f.B ≤ 2 ^ (20001 * c.dp) := by
        calc width f.B ≤ f.progress * c.h ^ 2 := f.bus_size
          _ ≤ c.p * c.h ^ 2 := Nat.mul_le_mul_right _ f.early
          _ = 2 ^ (20001 * c.dp) := by
              rw [c.p_eq, ScaleAux.h_pow2 c, ← pow_mul, ← pow_add]; congr 1; omega
      have hwD : width f.D ≤ 2 ^ c.dp := by
        rw [Circuit.width_alpha]
        have hdp_le : c.dp ≤ 2 ^ c.dp := Nat.lt_two_pow_self.le
        exact (ScaleAux.clog_le_of_le_pow ((f.dirs.trans (P09Aux.M_le_p c)).trans
          (by rw [c.p_eq]))).trans hdp_le
      have hwP : width (Part c) ≤ 2 ^ (2 * c.dp) := by
        unfold Part
        rw [FlatsIndstepDeployApiV1.width_fin, limit_pow2 c, Nat.clog_pow 2 _ (by decide)]
        calc 64 * c.dp ≤ 2 ^ 6 * 2 ^ c.dp := by
              have : c.dp ≤ 2 ^ c.dp := Nat.lt_two_pow_self.le; omega
          _ = 2 ^ (6 + c.dp) := (pow_add _ _ _).symm
          _ ≤ 2 ^ (2 * c.dp) := Nat.pow_le_pow_right (by decide) (by omega)
      unfold Format.Arc
      rw [FlatsIndstepDeployApiV1.width_prod]
      have hle1 : 2 ^ c.dp ≤ 2 ^ (20001 * c.dp) := Nat.pow_le_pow_right (by decide) (by omega)
      have hle2 : 2 ^ (2 * c.dp) ≤ 2 ^ (20001 * c.dp) := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 3 * 2 ^ (20001 * c.dp) ≤ 2 ^ (20003 * c.dp) := by
        calc 3 * 2 ^ (20001 * c.dp) ≤ 2 ^ 2 * 2 ^ (20001 * c.dp) := by gcongr; decide
          _ = 2 ^ (2 + 20001 * c.dp) := (pow_add _ _ _).symm
          _ ≤ 2 ^ (20003 * c.dp) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact P09Aux.sortCost_le_toll c (a := 4) (b := 20003) (by decide) (by decide)
      hcard_sum hw (by decide)
  have h3 : Nat.card f.B * (Nat.card f.Jack * (4 * (width (Stripe c) + 1))) ≤ toll c 1000000 := by
    have hJack : Nat.card f.Jack ≤ 2 ^ (21 * c.dp) := by
      unfold Format.Jack
      rw [Nat.card_prod, card_vector]
      have h2n : 2 ^ f.n ≤ 2 ^ (20 * c.dp) := Nat.pow_le_pow_right (by decide) f.high
      have hJ : Nat.card f.J ≤ 2 ^ c.dp := by rw [← c.p_eq]; exact f.slots.trans f.early
      calc 2 ^ f.n * Nat.card f.J ≤ 2 ^ (20 * c.dp) * 2 ^ c.dp := Nat.mul_le_mul h2n hJ
        _ = 2 ^ (21 * c.dp) := by rw [← pow_add]; congr 1; omega
    have hwS : 4 * (width (Stripe c) + 1) ≤ 2 ^ (2 * c.dp) := by
      change 4 * (width (Vec (lo c)) + 1) ≤ 2 ^ (2 * c.dp)
      rw [Circuit.width_vec]
      have hlo : lo c ≤ c.p := by
        have := hi_add_lo_add_block c; have := dH_le_p c; omega
      have hle : 4 * (lo c + 1) ≤ 8 * c.p := by omega
      rw [c.p_eq] at hle
      refine hle.trans ?_
      rw [P09Aux.eight_mul_pow2]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    calc Nat.card f.B * (Nat.card f.Jack * (4 * (width (Stripe c) + 1)))
        ≤ toll c 2 * (2 ^ (21 * c.dp) * 2 ^ (2 * c.dp)) :=
          Nat.mul_le_mul (P09Aux.card_B_le_toll f) (Nat.mul_le_mul hJack hwS)
      _ = toll c 2 * 2 ^ (23 * c.dp) := by rw [← pow_add]; congr 2; omega
      _ ≤ toll c 1000000 := P09Aux.toll_mul_pow2_le c (by decide)
  have h10000 : toll c (shield 10000000) = toll c 10000000 := by rw [FlatsIndstepDeployApiV1.shield_eq]
  rw [h10000, P09Aux.toll_pow2 c 10000000]
  have h4 : 3 * toll c 1000000 ≤
      2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + 10000000 * c.dp) := by
    rw [P09Aux.toll_pow2 c 1000000]
    calc 3 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + 1000000 * c.dp)
        ≤ 2 ^ 2 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + 1000000 * c.dp) := by
          gcongr; decide
      _ = 2 ^ (2 + (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + 1000000 * c.dp)) :=
          (pow_add _ _ _).symm
      _ ≤ 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + 10000000 * c.dp) :=
          Nat.pow_le_pow_right (by decide) (by omega)
  omega

private lemma sources_body_cost
    {D1 : Deck f.Front} (ha1 : Cost D1 (fun a : f.Front => a) 0)
    (whereF : f.Front → f.B × f.Side → c.Inner) (hw1 : Cost D1 whereF 0)
    (plugsF : f.Front → f.B × f.Side → Part c → c.Inner) (hp1 : Cost D1 plugsF 0)
    (v : f.B) :
    Cost D1 (fun a : f.Front =>
      concat (fun _ : Unit => inner (k.s.p.loc v)) <|
        concat (fun p => inner (whereF a (v, p))) <|
          concat (fun j => outer (input a v j))
            (fun r : f.Side × Part c => inner (plugsF a (v, r.1) r.2)))
      ((∑ _p : f.Side, c.h ^ 8) +
        (∑ _j : f.Jack, (4 * width (c.Outer × Stripe c) + c.h ^ 8)) +
        (∑ _r : f.Side × Part c, c.h ^ 8)) := by
  have h0 : Cost D1 (fun (_ : f.Front) (_ : Unit) => inner (k.s.p.loc v)) 0 :=
    CostAux.const D1 _
  have h1 : Cost D1 (fun (a : f.Front) (p : f.Side) => inner (whereF a (v, p)))
      (∑ _p : f.Side, c.h ^ 8) :=
    CostAux.pi fun p =>
      CostAux.le (CostAux.map (CostAux.eval hw1 (v, p)) (inner_gates (c := c))) (by omega)
  have h2 : Cost D1 (fun (a : f.Front) (j : f.Jack) => outer (input a v j))
      (∑ _j : f.Jack, (4 * width (c.Outer × Stripe c) + c.h ^ 8)) :=
    CostAux.pi fun j => by
      have hpair : Cost D1 (fun a : f.Front => (socket a v j, (dummy c, (0 : Stripe c)))) 0 :=
        CostAux.le (CostAux.pair (socket_cost ha1 v j) (CostAux.const D1 (dummy c, (0 : Stripe c))))
          (by omega)
      have hgetD1 := CostAux.map hpair (GatesAux.getD (α := c.Outer × Stripe c))
      have hgetD : Cost D1 (fun a : f.Front => (socket a v j).getD (dummy c, 0))
          (4 * width (c.Outer × Stripe c)) :=
        CostAux.le hgetD1 (by omega)
      exact CostAux.le (CostAux.map (CostAux.fst hgetD) (outer_gates (c := c))) (by omega)
  have h3 : Cost D1 (fun (a : f.Front) (r : f.Side × Part c) => inner (plugsF a (v, r.1) r.2))
      (∑ _r : f.Side × Part c, c.h ^ 8) :=
    CostAux.pi fun r =>
      CostAux.le (CostAux.map (CostAux.eval (CostAux.eval hp1 (v, r.1)) r.2)
        (inner_gates (c := c))) (by omega)
  have hc1 := CostAux.map (CostAux.pair h2 h3) (concat_gates (I := f.Jack) (J := f.Side × Part c))
  have hc2 := CostAux.map (CostAux.pair h1 hc1)
    (concat_gates (I := f.Side) (J := f.Jack ⊕ (f.Side × Part c)))
  have hc3 := CostAux.map (CostAux.pair h0 hc2)
    (concat_gates (I := Unit) (J := f.Side ⊕ (f.Jack ⊕ (f.Side × Part c))))
  exact CostAux.le hc3 (by omega)

lemma sources_gates : Gates k.sources (toll c (shield 20000000)) := by
  let D0 := Deck.own f.Front
  have hqB : Cost D0 (fun (a : f.Front) (r : f.B × f.Side) => (arc a r.1 r.2).1) 0 := by
    have hpi : Cost D0 (fun (a : f.Front) (r : f.B × f.Side) => (arc a r.1 r.2).1)
        (∑ _r : f.B × f.Side, 0) :=
      CostAux.pi fun r => CostAux.fst (arc_cost (CostAux.own f.Front) r.1 r.2)
    simpa using hpi
  have hqA : Cost D0 (fun (a : f.Front) (r : f.B × f.Side) => arc a r.1 r.2) 0 := by
    have hpi : Cost D0 (fun (a : f.Front) (r : f.B × f.Side) => arc a r.1 r.2)
        (∑ _r : f.B × f.Side, 0) :=
      CostAux.pi fun r => arc_cost (CostAux.own f.Front) r.1 r.2
    simpa using hpi
  let whereF : f.Front → f.B × f.Side → c.Inner :=
    fun a => batch (fun v => k.p.loc v) (fun r : f.B × f.Side => (arc a r.1 r.2).1)
  let plugsF : f.Front → f.B × f.Side → Part c → c.Inner :=
    fun a => batch (addr a) (fun r : f.B × f.Side => arc a r.1 r.2)
  have hwhere1 := CostAux.map (CostAux.pair (CostAux.const D0 (fun v => k.p.loc v)) hqB)
    (GatesAux.batch_wire (ι := f.B) (κ := f.B × f.Side) (α := c.Inner))
  have hwhere : Cost D0 whereF
      (2 ^ shield 80 * sortCost (Nat.card f.B + Nat.card (f.B × f.Side))
        (width f.B + width c.Inner)) :=
    CostAux.le hwhere1 (by omega)
  have hplugs1 := CostAux.map (CostAux.pair (addr_gates (f := f)) hqA)
    (GatesAux.batch_wire (ι := f.Arc) (κ := f.B × f.Side) (α := Part c → c.Inner))
  have hplugs : Cost D0 plugsF
      (toll c (shield 10000000) +
        2 ^ shield 80 * sortCost (Nat.card f.Arc + Nat.card (f.B × f.Side))
          (width f.Arc + width (Part c → c.Inner))) :=
    CostAux.le hplugs1 (by omega)
  let wpF : f.Front → (f.B × f.Side → c.Inner) × (f.B × f.Side → Part c → c.Inner) :=
    fun a => (whereF a, plugsF a)
  have hwp := CostAux.pair hwhere hplugs
  let D1 := deckAdd D0 wpF
  have ha1 : Cost D1 (fun a : f.Front => a) 0 := CostAux.weaken (CostAux.own f.Front) wpF
  have hw1 : Cost D1 whereF 0 := CostAux.fst (CostAux.last D0 wpF)
  have hp1 : Cost D1 plugsF 0 := CostAux.snd (CostAux.last D0 wpF)
  have hper : ∀ v : f.B,
      Cost D1 (fun a : f.Front => k.sources a v)
        ((∑ _p : f.Side, c.h ^ 8) +
          (∑ _j : f.Jack, (4 * width (c.Outer × Stripe c) + c.h ^ 8)) +
          (∑ _r : f.Side × Part c, c.h ^ 8)) := fun v =>
    CostAux.congr (sources_body_cost k ha1 whereF hw1 plugsF hp1 v) (fun _ => rfl)
  have htot := CostAux.bind hwp (CostAux.pi hper)
  refine CostAux.le htot ?_
  have hdp := P09Aux.dp_ge_1000 c
  have hcard_BS : Nat.card (f.B × f.Side) = 2 * Nat.card f.Arc := by
    unfold Format.Side Port Format.Arc
    rw [Nat.card_prod, Nat.card_prod, Nat.card_prod,
      Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    ring
  have hcard_sum : Nat.card f.Arc + Nat.card (f.B × f.Side) ≤ toll c 4 := by
    have hA : Nat.card f.Arc ≤ toll c 3 := P09Aux.card_Arc_le_toll f
    have h3 : 3 * toll c 3 ≤ toll c 4 := by
      rw [P09Aux.toll_pow2 c 3, P09Aux.toll_pow2 c 4]
      calc 3 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + 3 * c.dp)
          ≤ 2 ^ 2 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + 3 * c.dp) := by
            gcongr; decide
        _ = 2 ^ (2 + (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + 3 * c.dp)) :=
            (pow_add _ _ _).symm
        _ ≤ 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + 4 * c.dp) :=
            Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hcard_sumB : Nat.card f.B + Nat.card (f.B × f.Side) ≤ toll c 4 := by
    have hB : Nat.card f.B ≤ toll c 3 := (P09Aux.card_B_le_toll f).trans (P09Aux.toll_mono c (by decide))
    have hA : Nat.card f.Arc ≤ toll c 3 := P09Aux.card_Arc_le_toll f
    have h3 : 3 * toll c 3 ≤ toll c 4 := by
      rw [P09Aux.toll_pow2 c 3, P09Aux.toll_pow2 c 4]
      calc 3 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + 3 * c.dp)
          ≤ 2 ^ 2 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + 3 * c.dp) := by
            gcongr; decide
        _ = 2 ^ (2 + (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + 3 * c.dp)) :=
            (pow_add _ _ _).symm
        _ ≤ 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + 4 * c.dp) :=
            Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hwB : width f.B ≤ 2 ^ (20001 * c.dp) := by
    calc width f.B ≤ f.progress * c.h ^ 2 := f.bus_size
      _ ≤ c.p * c.h ^ 2 := Nat.mul_le_mul_right _ f.early
      _ = 2 ^ (20001 * c.dp) := by
          rw [c.p_eq, ScaleAux.h_pow2 c, ← pow_mul, ← pow_add]; congr 1; omega
  have hwIn : width c.Inner ≤ 2 ^ (10001 * c.dp) := by
    refine (P09Aux.width_inner_le c).trans ?_
    rw [ScaleAux.h_pow2 c]
    calc 3 * 2 ^ (10000 * c.dp) ≤ 2 ^ 2 * 2 ^ (10000 * c.dp) := by gcongr; decide
      _ = 2 ^ (2 + 10000 * c.dp) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (10001 * c.dp) := Nat.pow_le_pow_right (by decide) (by omega)
  have hwPartIn : width (Part c → c.Inner) ≤ 2 ^ (10065 * c.dp) := by
    rw [FlatsIndstepDeployApiV1.width_pi, tally_eq, sum_const, card_univ, smul_eq_mul, Fintype.card_fin, limit_pow2 c]
    calc 2 ^ (64 * c.dp) * width c.Inner
        ≤ 2 ^ (64 * c.dp) * 2 ^ (10001 * c.dp) := Nat.mul_le_mul_left _ hwIn
      _ = 2 ^ (10065 * c.dp) := by rw [← pow_add]; congr 1; omega
  have hwArc : width f.Arc ≤ 2 ^ (20002 * c.dp) := by
    unfold Format.Arc; rw [FlatsIndstepDeployApiV1.width_prod]
    have hwD : width f.D ≤ 2 ^ (20001 * c.dp) := by
      rw [Circuit.width_alpha]
      exact (ScaleAux.clog_le_of_le_pow ((f.dirs.trans (P09Aux.M_le_p c)).trans
        (by rw [c.p_eq]))).trans (by
          exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    have h2 : 2 * 2 ^ (20001 * c.dp) ≤ 2 ^ (20002 * c.dp) := by
      rw [P09Aux.two_mul_pow2]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hW1 : 2 ^ shield 80 *
      sortCost (Nat.card f.B + Nat.card (f.B × f.Side)) (width f.B + width c.Inner) ≤
      toll c 10000000 := by
    rw [FlatsIndstepDeployApiV1.shield_eq]
    apply P09Aux.sortCost_le_toll c (a := 4) (b := 20002) (by decide) (by decide) hcard_sumB ?_
      (by decide)
    have hle : 2 ^ (10001 * c.dp) ≤ 2 ^ (20001 * c.dp) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 * 2 ^ (20001 * c.dp) ≤ 2 ^ (20002 * c.dp) := by
      rw [P09Aux.two_mul_pow2]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hW2 : 2 ^ shield 80 *
      sortCost (Nat.card f.Arc + Nat.card (f.B × f.Side))
        (width f.Arc + width (Part c → c.Inner)) ≤ toll c 10000000 := by
    rw [FlatsIndstepDeployApiV1.shield_eq]
    apply P09Aux.sortCost_le_toll c (a := 4) (b := 20003) (by decide) (by decide) hcard_sum ?_
      (by decide)
    have hle : 2 ^ (10065 * c.dp) ≤ 2 ^ (20002 * c.dp) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 * 2 ^ (20002 * c.dp) ≤ 2 ^ (20003 * c.dp) := by
      rw [P09Aux.two_mul_pow2]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hW3 : (∑ _v : f.B,
      ((∑ _p : f.Side, c.h ^ 8) +
        (∑ _j : f.Jack, (4 * width (c.Outer × Stripe c) + c.h ^ 8)) +
        (∑ _r : f.Side × Part c, c.h ^ 8))) ≤ toll c 10000000 := by
    simp only [sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    have hOutS : 4 * width (c.Outer × Stripe c) ≤ c.h ^ 8 := by
      change 4 * width (c.Outer × Vec (lo c)) ≤ c.h ^ 8
      rw [FlatsIndstepDeployApiV1.width_prod, Circuit.width_vec]
      have h1 := P09Aux.width_outer_le c
      have h2 : lo c ≤ c.h := by
        have := hi_add_lo_add_block c; have := P09Aux.dH_le_dT c
        have := P09Aux.dT_le_h_div c; omega
      have hh : 16 * c.h ≤ c.h ^ 8 := by
        have hh100 : 16 ≤ c.h := by
          have := ScaleAux.h_ge c; have := ScaleAux.dT_ge c; have := ScaleAux.dJ_ge c
          have := P09Aux.dp_ge_1000 c; omega
        calc 16 * c.h ≤ c.h * c.h := Nat.mul_le_mul_right _ hh100
          _ = c.h ^ 2 := (sq c.h).symm
          _ ≤ c.h ^ 8 := Nat.pow_le_pow_right (ScaleAux.h_pos c) (by decide)
      omega
    have hSide : Nat.card f.Side ≤ 2 ^ (2 * c.dp) := by
      unfold Format.Side Port
      rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
      have hD : Nat.card f.D ≤ 2 ^ c.dp := by rw [← c.p_eq]; exact f.dirs.trans (P09Aux.M_le_p c)
      calc Nat.card f.D * 2 ≤ 2 ^ c.dp * 2 := Nat.mul_le_mul_right 2 hD
        _ = 2 ^ (c.dp + 1) := (pow_succ _ _).symm
        _ ≤ 2 ^ (2 * c.dp) := Nat.pow_le_pow_right (by decide) (by omega)
    have hJack : Nat.card f.Jack ≤ 2 ^ (21 * c.dp) := by
      unfold Format.Jack
      rw [Nat.card_prod, card_vector]
      have h2n : 2 ^ f.n ≤ 2 ^ (20 * c.dp) := Nat.pow_le_pow_right (by decide) f.high
      have hJ : Nat.card f.J ≤ 2 ^ c.dp := by rw [← c.p_eq]; exact f.slots.trans f.early
      calc 2 ^ f.n * Nat.card f.J ≤ 2 ^ (20 * c.dp) * 2 ^ c.dp := Nat.mul_le_mul h2n hJ
        _ = 2 ^ (21 * c.dp) := by rw [← pow_add]; congr 1; omega
    have hSP : Nat.card (f.Side × Part c) ≤ 2 ^ (66 * c.dp) := by
      rw [Nat.card_prod, Nat.card_fin, limit_pow2 c]
      calc Nat.card f.Side * 2 ^ (64 * c.dp) ≤ 2 ^ (2 * c.dp) * 2 ^ (64 * c.dp) :=
            Nat.mul_le_mul_right _ hSide
        _ = 2 ^ (66 * c.dp) := by rw [← pow_add]; congr 1; omega
    have hinner : Nat.card f.Side * c.h ^ 8 +
        Nat.card f.Jack * (4 * width (c.Outer × Stripe c) + c.h ^ 8) +
        Nat.card (f.Side × Part c) * c.h ^ 8 ≤ 2 ^ (80070 * c.dp) := by
      have hh8 : c.h ^ 8 = 2 ^ (80000 * c.dp) := by
        rw [ScaleAux.h_pow2 c, ← pow_mul]; congr 1; omega
      have hle1 : Nat.card f.Side ≤ 2 ^ (66 * c.dp) :=
        hSide.trans (Nat.pow_le_pow_right (by decide) (by omega))
      have hle2 : Nat.card f.Jack ≤ 2 ^ (66 * c.dp) :=
        hJack.trans (Nat.pow_le_pow_right (by decide) (by omega))
      calc Nat.card f.Side * c.h ^ 8 +
            Nat.card f.Jack * (4 * width (c.Outer × Stripe c) + c.h ^ 8) +
            Nat.card (f.Side × Part c) * c.h ^ 8
          ≤ 2 ^ (66 * c.dp) * c.h ^ 8 + 2 ^ (66 * c.dp) * (2 * c.h ^ 8) +
              2 ^ (66 * c.dp) * c.h ^ 8 := by gcongr; omega
        _ = 4 * (2 ^ (66 * c.dp) * 2 ^ (80000 * c.dp)) := by rw [hh8]; ring
        _ = 2 ^ (2 + 66 * c.dp + 80000 * c.dp) := by
            rw [← pow_add, P09Aux.four_mul_pow2]; congr 1; omega
        _ ≤ 2 ^ (80070 * c.dp) := Nat.pow_le_pow_right (by decide) (by omega)
    calc Nat.card f.B * (Nat.card f.Side * c.h ^ 8 +
          Nat.card f.Jack * (4 * width (c.Outer × Stripe c) + c.h ^ 8) +
          Nat.card (f.Side × Part c) * c.h ^ 8)
        ≤ toll c 2 * 2 ^ (80070 * c.dp) := Nat.mul_le_mul (P09Aux.card_B_le_toll f) hinner
      _ ≤ toll c 10000000 := P09Aux.toll_mul_pow2_le c (by decide)
  have h20M : toll c (shield 20000000) = toll c 20000000 := by rw [FlatsIndstepDeployApiV1.shield_eq]
  have h10M : toll c (shield 10000000) = toll c 10000000 := by rw [FlatsIndstepDeployApiV1.shield_eq]
  rw [h20M, h10M, P09Aux.toll_pow2 c 20000000]
  have h4 : 4 * toll c 10000000 ≤
      2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + 20000000 * c.dp) := by
    rw [P09Aux.toll_pow2 c 10000000, P09Aux.four_mul_pow2]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

lemma panel_small (f : Format c) : 2 * width (Panel f) ≤ c.h := by
  have h1 := width_panel_le f
  have hp := p_ge_100 c
  rw [c.h_eq, FlatsIndstepDeployApiV1.shield_eq]
  exact (Nat.mul_le_mul_left 2 h1).trans (mul_p_pow_le c (by omega) (by decide))

lemma job_gates (key) : Gates (k.job key) (toll c (shield 30000000)) := by
  let e := Finite.equivFin f.Name
  let admin : Panel f → c.Size × c.TaskKey × (c.Size → Fin (Nat.card f.Name)) :=
    fun w => (w.ports.size, key w, fun i => e (w.ports.name i))
  let D0 := Deck.own f.Front
  let ordersF : f.Front → f.B → c.Size × c.TaskKey × (c.Size → Fin (Nat.card f.Name)) :=
    fun a => tabulate c admin (panel a) (panel_small f)
  let srcF : f.Front → f.B → f.Name → Ref c := k.sources
  have horders : Cost D0 ordersF
      (toll c (shield 10000000) +
        2 ^ shield 1000 * sortCost (2 ^ (c.h / 2) + Nat.card f.B)
          (c.h + width (c.Size × c.TaskKey × (c.Size → Fin (Nat.card f.Name))))) :=
    CostAux.map (panel_gates (f := f)) (Circuit.tabulate_gates c admin (panel_small f))
  have hsrc : Cost D0 srcF (toll c (shield 20000000)) := k.sources_gates
  let osF := fun a => (ordersF a, srcF a)
  have hos := CostAux.pair horders hsrc
  let D1 := deckAdd D0 osF
  have ho1 : Cost D1 ordersF 0 := CostAux.fst (CostAux.last D0 osF)
  have hs1 : Cost D1 srcF 0 := CostAux.snd (CostAux.last D0 osF)
  have hper : ∀ v : f.B,
      Cost D1 (fun a : f.Front =>
        (⟨(ordersF a v).1, (ordersF a v).2.1,
          fun i : c.Size => srcF a v (e.symm ((ordersF a v).2.2 i))⟩ : c.Job))
        (∑ _i : c.Size,
          (64 * (1 + Nat.card (Fin (Nat.card f.Name))) *
            (width (Ref c) + width (Fin (Nat.card f.Name))))) := by
    intro v
    have hsz : Cost D1 (fun a : f.Front => (ordersF a v).1) 0 :=
      CostAux.fst (CostAux.eval ho1 v)
    have hky : Cost D1 (fun a : f.Front => (ordersF a v).2.1) 0 :=
      CostAux.fst (CostAux.snd (CostAux.eval ho1 v))
    have hnm : Cost D1 (fun a : f.Front => (ordersF a v).2.2) 0 :=
      CostAux.snd (CostAux.snd (CostAux.eval ho1 v))
    let table : f.Front → Fin (Nat.card f.Name) → Ref c := fun a j => srcF a v (e.symm j)
    have htab : Cost D1 table 0 := by
      have hpi : Cost D1 table (∑ _j : Fin (Nat.card f.Name), 0) :=
        CostAux.pi fun j => CostAux.eval (CostAux.eval hs1 v) (e.symm j)
      simpa using hpi
    have hread : Cost D1
        (fun (a : f.Front) (i : c.Size) => table a ((ordersF a v).2.2 i))
        (∑ _i : c.Size,
          (64 * (1 + Nat.card (Fin (Nat.card f.Name))) *
            (width (Ref c) + width (Fin (Nat.card f.Name))))) :=
      CostAux.pi fun i =>
        CostAux.le (CostAux.read (ι := Fin (Nat.card f.Name)) (α := Ref c) htab (CostAux.eval hnm i))
          (by omega)
    exact CostAux.le (CostAux.pair hsz (CostAux.pair hky hread)) (by omega)
  have htot := CostAux.bind hos (CostAux.pi hper)
  refine CostAux.congr (CostAux.le htot ?_) (fun a => funext fun v => by
    simp [ordersF, srcF, tabulate, admin, job, Ports.job, Function.comp_def, e])
  have hdp := P09Aux.dp_ge_1000 c
  have hp := p_ge_100 c
  have hName : Nat.card f.Name ≤ c.p ^ 128 := by
    rw [Nat.card_eq_fintype_card]; exact (card_name_le f).trans (by unfold Scale.maxInputs; rw [FlatsIndstepDeployApiV1.shield_eq])
  have hWAdmin : width (c.Size × c.TaskKey × (c.Size → Fin (Nat.card f.Name))) ≤ 2 ^ (10000 * c.dp) := by
    have h1 : width c.Size = Nat.clog 2 c.maxInputs := FlatsIndstepDeployApiV1.width_fin
    have h2 : width c.TaskKey = c.keyBits := by
      change width (Fin c.keyBits → Bool) = c.keyBits
      rw [FlatsIndstepDeployApiV1.width_pi, tally_eq, sum_const, card_univ,
        ← Nat.card_eq_fintype_card, smul_eq_mul, Nat.card_fin,
        FlatsIndstepDeployApiV1.width_bool, mul_one]
    have h3 : Nat.card c.Size = c.maxInputs := Nat.card_fin _
    rw [FlatsIndstepDeployApiV1.width_prod, FlatsIndstepDeployApiV1.width_prod, h1, h2,
      FlatsIndstepDeployApiV1.width_pi, tally_eq, sum_const, card_univ,
      ← Nat.card_eq_fintype_card, smul_eq_mul, h3, FlatsIndstepDeployApiV1.width_fin,
      Scale.maxInputs, Scale.keyBits,
      FlatsIndstepDeployApiV1.shield_eq, FlatsIndstepDeployApiV1.shield_eq]
    have hc1 : Nat.clog 2 (c.p ^ 128) ≤ 128 * c.dp := by
      rw [c.p_eq, ← pow_mul, mul_comm c.dp 128, Nat.clog_pow 2 _ (by decide)]
    have hc2 : Nat.clog 2 (Nat.card f.Name) ≤ 128 * c.dp := by
      apply ScaleAux.clog_le_of_le_pow
      refine hName.trans ?_
      rw [c.p_eq, ← pow_mul, mul_comm c.dp 128]
    have hp1 : 128 * c.dp ≤ c.p := by
      have : 128 * c.dp ≤ 2 ^ (7 + c.dp) := by
        have : c.dp ≤ 2 ^ c.dp := Nat.lt_two_pow_self.le
        rw [pow_add]; omega
      rw [c.p_eq]
      exact (by
        have h1 : 128 * c.dp ≤ 2 ^ c.dp := by
          have h2 : c.dp ≤ 2 ^ (c.dp - 8) := by
            have hlt : c.dp - 8 < 2 ^ (c.dp - 8) := Nat.lt_two_pow_self
            have hpow : 2 ^ 9 ≤ 2 ^ (c.dp - 8) := Nat.pow_le_pow_right (by decide) (by omega)
            have : c.dp - 8 + 8 = c.dp := by omega
            have hlt2 : 8 ≤ 2 ^ (c.dp - 8) := by omega
            have hrec : ∀ m, 4 ≤ m → m + 8 ≤ 2 ^ m := by
              intro m hm
              induction m with
              | zero => omega
              | succ m ih =>
                by_cases h4 : 4 ≤ m
                · have := ih h4; rw [pow_succ]; omega
                · have hm3 : m = 3 := by omega
                  subst hm3; decide
            have := hrec (c.dp - 8) (by omega)
            omega
          calc 128 * c.dp ≤ 2 ^ 7 * 2 ^ (c.dp - 8) := Nat.mul_le_mul_left 128 h2
            _ = 2 ^ (7 + (c.dp - 8)) := (pow_add _ _ _).symm
            _ ≤ 2 ^ c.dp := Nat.pow_le_pow_right (by decide) (by omega)
        exact h1)
    have hsum : 128 * c.dp + c.p ^ 512 + c.p ^ 128 * (128 * c.dp) ≤ c.p ^ 10000 := by
      have h1 : 128 * c.dp ≤ c.p ^ 512 := hp1.trans (by simpa using p_pow_le_p_pow c (by decide : 1 ≤ 512))
      have h2 : c.p ^ 128 * (128 * c.dp) ≤ c.p ^ 512 := by
        calc c.p ^ 128 * (128 * c.dp) ≤ c.p ^ 128 * c.p := Nat.mul_le_mul_left _ hp1
          _ = c.p ^ 129 := by ring
          _ ≤ c.p ^ 512 := p_pow_le_p_pow c (by decide)
      have h3 : 3 * c.p ^ 512 ≤ c.p ^ 10000 := mul_p_pow_le c (by omega) (by decide)
      omega
    have heq : c.p ^ 10000 = 2 ^ (10000 * c.dp) := by rw [c.p_eq, ← pow_mul, mul_comm]
    rw [← heq]
    have hmul : c.p ^ 128 * Nat.clog 2 (Nat.card f.Name) ≤ c.p ^ 128 * (128 * c.dp) :=
      Nat.mul_le_mul_left _ hc2
    omega
  have hT1 : 2 ^ shield 1000 *
      sortCost (2 ^ (c.h / 2) + Nat.card f.B)
        (c.h + width (c.Size × c.TaskKey × (c.Size → Fin (Nat.card f.Name)))) ≤
      toll c 10000000 := by
    rw [FlatsIndstepDeployApiV1.shield_eq]
    have hn : 2 ^ (c.h / 2) + Nat.card f.B ≤ toll c 3 := by
      have hhalf : 2 ^ (c.h / 2) ≤ toll c 2 := by
        rw [P09Aux.toll_pow2 c 2]
        apply Nat.pow_le_pow_right (by decide)
        have := P09Aux.dH_le_dT c; have := P09Aux.dT_le_h_div c; have := ScaleAux.dp_ge c; omega
      have hB := P09Aux.card_B_le_toll f
      have h2 : 2 * toll c 2 ≤ toll c 3 := by
        rw [P09Aux.toll_pow2 c 2, P09Aux.toll_pow2 c 3, P09Aux.two_mul_pow2]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hw : c.h + width (c.Size × c.TaskKey × (c.Size → Fin (Nat.card f.Name))) ≤
        2 ^ (10001 * c.dp) := by
      rw [ScaleAux.h_pow2 c]
      have h2 : 2 * 2 ^ (10000 * c.dp) ≤ 2 ^ (10001 * c.dp) := by
        rw [P09Aux.two_mul_pow2]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact P09Aux.sortCost_le_toll c (a := 3) (b := 10001) (by decide) (by decide) hn hw (by decide)
  have hT2 : (∑ _v : f.B, ∑ _i : c.Size,
      64 * (1 + Nat.card (Fin (Nat.card f.Name))) *
        (width (Ref c) + width (Fin (Nat.card f.Name)))) ≤ toll c 10000000 := by
    simp only [sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, Nat.card_fin,
      FlatsIndstepDeployApiV1.width_fin]
    have hSize : Nat.card c.Size = 2 ^ (128 * c.dp) := by
      unfold Scale.Size Scale.maxInputs
      rw [Nat.card_fin, c.p_eq, FlatsIndstepDeployApiV1.shield_eq, ← pow_mul, mul_comm]
    have hN1 : 1 + Nat.card f.Name ≤ 2 ^ (129 * c.dp) := by
      have h1 : Nat.card f.Name ≤ 2 ^ (128 * c.dp) := by
        refine hName.trans ?_; rw [c.p_eq, ← pow_mul, mul_comm]
      have h2 : 2 * 2 ^ (128 * c.dp) ≤ 2 ^ (129 * c.dp) := by
        rw [P09Aux.two_mul_pow2]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have hpos : 1 ≤ 2 ^ (128 * c.dp) := Nat.one_le_pow _ _ (by decide)
      omega
    have hRefW : width (Ref c) + Nat.clog 2 (Nat.card f.Name) ≤ 2 ^ (10001 * c.dp) := by
      have h1 := P09Aux.width_ref_le c
      have h2 : Nat.clog 2 (Nat.card f.Name) ≤ c.h := by
        apply ScaleAux.clog_le_of_le_pow
        refine hName.trans ?_
        rw [c.p_eq, ← pow_mul, mul_comm c.dp 128]
        apply Nat.pow_le_pow_right (by decide)
        have := P09Aux.dp_mul_lt_h c 128 (by decide); omega
      have h4 : 4 * c.h ≤ 2 ^ (10001 * c.dp) := by
        rw [ScaleAux.h_pow2 c, P09Aux.four_mul_pow2]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hinner : c.maxInputs * (64 * (1 + Nat.card f.Name) *
        (width (Ref c) + Nat.clog 2 (Nat.card f.Name))) ≤ 2 ^ (10300 * c.dp) := by
      have hM : c.maxInputs = 2 ^ (128 * c.dp) := ScaleAux.maxInputs_pow2 c
      rw [hM]
      calc 2 ^ (128 * c.dp) * (64 * (1 + Nat.card f.Name) *
            (width (Ref c) + Nat.clog 2 (Nat.card f.Name)))
          ≤ 2 ^ (128 * c.dp) * (2 ^ 6 * 2 ^ (129 * c.dp) * 2 ^ (10001 * c.dp)) := by gcongr; decide
        _ = 2 ^ (128 * c.dp + (6 + 129 * c.dp + 10001 * c.dp)) := by
            rw [← pow_add, ← pow_add, ← pow_add]
        _ ≤ 2 ^ (10300 * c.dp) := Nat.pow_le_pow_right (by decide) (by omega)
    calc Nat.card f.B * (c.maxInputs *
          (64 * (1 + Nat.card f.Name) * (width (Ref c) + Nat.clog 2 (Nat.card f.Name))))
        ≤ toll c 2 * 2 ^ (10300 * c.dp) := Nat.mul_le_mul (P09Aux.card_B_le_toll f) hinner
      _ ≤ toll c 10000000 := P09Aux.toll_mul_pow2_le c (by decide)
  have h10M : toll c (shield 10000000) = toll c 10000000 := by rw [FlatsIndstepDeployApiV1.shield_eq]
  have h20M : toll c (shield 20000000) = toll c 20000000 := by rw [FlatsIndstepDeployApiV1.shield_eq]
  have h30M : toll c (shield 30000000) = toll c 30000000 := by rw [FlatsIndstepDeployApiV1.shield_eq]
  rw [h10M, h20M, h30M]
  have h10_20 : toll c 10000000 ≤ toll c 20000000 := P09Aux.toll_mono c (by decide)
  have h4 : 4 * toll c 20000000 ≤ toll c 30000000 := by
    rw [P09Aux.toll_pow2 c 20000000, P09Aux.toll_pow2 c 30000000,
      P09Aux.four_mul_pow2]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

end Index

end AssemblySec

/-! ## 2. `Meter` (`Press/Meter.lean`) -/

section MeterSec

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
      ((Read.array (fun _ => Read.bit _ _))).le (fun _ => by
        simp [Block, L])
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
        have hbudget : word c + (∑ _ : f.Side, (word c + word c)) ≤ probe c := by
          rw [sum_const, card_univ, smul_eq_mul]
          unfold word probe Format.Side Port
          rw [Fintype.card_prod, Fintype.card_bool, ← Nat.card_eq_fintype_card,
            FlatsIndstepDeployApiV1.shield_eq, FlatsIndstepDeployApiV1.shield_eq]
          have hD : Nat.card f.D ≤ c.p := f.dirs.trans (P09Aux.M_le_p c)
          have hp := p_ge_100 c
          have h1 : c.p ^ 128 + Nat.card f.D * 2 * (c.p ^ 128 + c.p ^ 128) ≤ 5 * c.p ^ 129 := by
            calc c.p ^ 128 + Nat.card f.D * 2 * (c.p ^ 128 + c.p ^ 128)
                ≤ c.p ^ 128 + c.p * 2 * (2 * c.p ^ 128) := by gcongr; omega
              _ = c.p ^ 128 + 4 * c.p ^ 129 := by ring
              _ ≤ 5 * c.p ^ 129 := by
                  have : c.p ^ 128 ≤ c.p ^ 129 := p_pow_le_p_pow c (by decide); omega
          exact h1.trans (mul_p_pow_le c (by omega) (by decide))
        rw [← add_assoc]
        exact Nat.add_le_add (by omega) le_rfl

lemma ext_time_le : w.extTime i ≤ c.p ^ shield 2048 := by
  unfold extTime letterTime
  rw [FlatsIndstepDeployApiV1.shield_eq]
  have h1 : (∑ j : f.J, if (w.ext (i.1, j)).isSome then L c else 0) ≤ Nat.card f.J * L c := by
    calc (∑ j : f.J, if (w.ext (i.1, j)).isSome then L c else 0)
        ≤ ∑ _j : f.J, L c := sum_le_sum fun _ _ => by split <;> simp
      _ = Nat.card f.J * L c := by simp [Nat.card_eq_fintype_card]
  have hJ : Nat.card f.J ≤ c.p := f.slots.trans f.early
  have hL : L c = c.p ^ 2000 := by
    unfold L block
    rw [FlatsIndstepDeployApiV1.shield_eq, c.p_eq, ← pow_mul, mul_comm]
  calc w.extTime i ≤ Nat.card f.J * L c := h1
    _ ≤ c.p * c.p ^ 2000 := by rw [← hL]; exact Nat.mul_le_mul_right _ hJ
    _ = c.p ^ 2001 := by ring
    _ ≤ c.p ^ 2048 := p_pow_le_p_pow c (by decide)

/-- Each present exterior chunk costs q over its low lanes. -/
lemma ext_time_sum : (∑ i, w.extTime i) = w.wired.card * c.q := by
  have h : Fintype.card (Vec (lo c)) * L c = c.q := P09Aux.card_lo_mul_L c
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
  obtain ⟨p, h⟩ := scan_sign _ _ (w.sign_read k) (P09Aux.card_X_le_q f)
  exact ⟨p, h _⟩

end Index.Panel

end MeterSec

/-! ## 3. `Evaluate` (`Press/Evaluate.lean`) -/

section EvaluateSec

private lemma cast_sign_mul (a b : SignType) :
    (((a * b : SignType) : ℚ)) = (a : ℚ) * (b : ℚ) := by
  cases a <;> cases b <;> norm_num

private lemma cast_sign_prod {ι : Type} [Fintype ι] (f : ι → SignType) :
    (((∏ i, f i : SignType) : ℚ)) = ∏ i, (f i : ℚ) := by
  induction Finset.univ (α := ι) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, cast_sign_mul, ih]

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
    (panel x.front v).start k i p (x.data key ext u v) + j =
      x.off (arc x.front v p) ((panel x.front v).turn p + i) j := by
  rw [off, ← x.offset, see, Panel.start, x.access _ _ _ _ (index p) trivial]
  have : fetch ext u (k.sources x.front v (index p)) =
      u (k.p.loc (arc x.front v p).1) := inner_get ..
  rw [this]; rfl

/-- Feed is exactly from payload tape. -/
lemma feed (i) :
    (panel x.front v).feed k i (x.data key ext u v) =
      x.row.graph.feed (x.payload.get u).val (v, i) := by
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
  have h1 : (∑ p, (x.row.gate (v, i)).w p) ≤ f.loadCap := x.ok.1.load _
  have h2 : (panel x.front v).extTime i ≤ c.p ^ shield 2048 := (panel x.front v).ext_time_le i
  have h3 := P09Aux.loadCap_le f
  unfold probe maxLap
  rw [FlatsIndstepDeployApiV1.shield_eq, FlatsIndstepDeployApiV1.shield_eq]
  rw [FlatsIndstepDeployApiV1.shield_eq] at h2
  have hp := p_ge_100 c
  have hp256 : c.p ^ 256 ≤ c.p ^ 2048 := p_pow_le_p_pow c (by decide)
  have hp2002 : c.p ^ 2002 ≤ c.p ^ 2048 := p_pow_le_p_pow c (by decide)
  have h3000 : 3 * c.p ^ 2048 ≤ c.p ^ 3000 := mul_p_pow_le c (by omega) (by decide)
  omega

/-- Cable reads on a side, summed over lanes, fit in plug allowance. -/
lemma per_side (p) :
    (∑ i, ((panel x.front v).gate k i (x.data key ext u v)).w p) ≤
      ((panel x.front v).want p).val * c.q := by
  calc
    _ = claim x.front (arc x.front v p) := by
      rw [← x.bits_sum]
      apply Fintype.sum_equiv (Equiv.addLeft ((panel x.front v).turn p))
      intro i
      rw [x.gate _ _ _ see, size_eq, x.bits_eq]; rfl
    _ ≤ _ := by
      change _ ≤ (chunks x.front (arc x.front v p)).val * _
      rw [x.chunks_eq]
      exact ((Nat.div_lt_iff_lt_mul (ScaleAux.q_pos c)).mp (Nat.lt_succ_self _)).le

/-- Also charge metadata and exterior; covered by arity * q. -/
lemma total_time :
    (∑ i, (panel x.front v).time k i (x.data key ext u v)) ≤
      8 * ((panel x.front v).ports.size.val + 1) * c.q := by
  rw [mul_assoc]
  apply le_trans _ (Nat.le_mul_of_pos_left _ (by decide))
  unfold Panel.time
  rw [sum_add_distrib, sum_add_distrib, Panel.ext_time_sum, Panel.arity, add_mul, add_mul]
  refine add_le_add (add_le_add ?_ le_rfl) (by
    rw [sum_comm, sum_mul]
    exact sum_le_sum fun _ _ => x.per_side _ _ _ see _ _)
  rw [sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  have hX := P09Aux.card_X_le_q_div_p300 f
  unfold probe
  rw [FlatsIndstepDeployApiV1.shield_eq] at hX ⊢
  have hp256 : c.p ^ 256 ≤ c.p ^ 300 := p_pow_le_p_pow c (by decide)
  have hqle : Nat.card f.X * c.p ^ 256 ≤ c.q :=
    (Nat.mul_le_mul hX hp256).trans (Nat.div_mul_le_self _ _)
  exact hqle.trans (Nat.le_mul_of_pos_left c.q (by omega))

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
  change ((d (panel x.front v).ports.size (key (panel x.front v))).eval
    ((panel x.front v).ports.size.val + 1) (x.data key ext u v) : ℚ) = _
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

end Index.Point

namespace Index

variable {c : Scale} {f : Format c} (k : Index f)

/-- Dictionary obligation for evaluation jobs. -/
def Works (key : Panel f → c.TaskKey) (d : c.Dictionary) : Prop :=
  ∀ w i, Panel.Computes w k (d i (key w))

lemma reserve {n} (no : n < c.p) :
    ∃ key, Reserved n (n + 1) (k.Works key) := by
  have _ : Finite (Panel f) := bus_finite (Panel f)
  refine dedicate (fun w => Panel.Computes w k) (fun w => w.computes k)
    (short_of_width _ _ ?_) no
  unfold keyspace
  rw [FlatsIndstepDeployApiV1.shield_eq]
  exact (width_panel_le f).trans (p_pow_le_p_pow c (by decide))

lemma Point.result {k : Index f} (x : k.Point) {key d} (h : k.Works key d)
    (ext : c.Exterior) (u : c.Scratch) (see : x.files = k.stage.view u) :
    verdict d ext u (k.job key x.front) = x.product ext (x.payload.get u) := by
  rw [product, Fintype.prod_prod_type]
  exact prod_congr rfl fun _ _ => x.sign key ext u see _ d (h _ _)

end Index

end EvaluateSec

/-! ## 4. `Finale` (`Press/Finale.lean`) -/

section FinaleSec

namespace Index

variable {c : Scale} {f : Format c} {k : Index f}

/-- Public exponent adjusted for averaging out scratch bits not read into either the run
tape or the leaf's payload tape. -/
def weight (fee : ℕ) (a : f.Front) : Signed c.shellExp :=
  let z := (fee : ℤ) + total a - volume c + a.1.exponent.val
  if h : z.natAbs ≤ c.shellExp then ⟨z, h⟩ else default

lemma Point.weight_eq (x : k.Point) {fee} (h : fee ≤ c.E) :
    (weight fee x.front).val =
      (fee : ℤ) + x.payload.fee - volume c + x.front.1.exponent.val := by
  have win := x.window
  unfold Index.window at win
  have hw := x.W
  unfold weight
  rw [x.fee, x.total_eq]
  refine congrArg Signed.val (dite_eq_left ?_)
  have hvol : volume c ≤ c.E := P09Aux.volume_le_E c
  have htgt : target c ≤ c.E := Nat.div_le_self _ _
  have hr : 100 ≤ c.r := by
    have := ScaleAux.R_ge c; have := ScaleAux.R0_ge c; have := ScaleAux.M_ge c
    rw [c.r_eq]; exact le_trans (by decide : 100 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by decide) (by omega))
  have hshell : 68 * (c.r * c.E) ≤ c.shellExp := by
    unfold Scale.shellExp
    have hr2 : 68 * c.r ≤ c.r ^ 3 := by
      have hsq : 68 ≤ c.r ^ 2 := by nlinarith
      calc 68 * c.r ≤ c.r ^ 2 * c.r := Nat.mul_le_mul_right c.r hsq
        _ = c.r ^ 3 := by ring
    calc 68 * (c.r * c.E) = (68 * c.r) * c.E := by ring
      _ ≤ c.r ^ 3 * c.E := Nat.mul_le_mul_right c.E hr2
  have haim : aim c + target c ≤ 65 * (c.r * c.E) := by
    have haim_eq : aim c = 64 * (c.r * c.E) := by unfold aim; ring
    have hE : c.E ≤ c.r * c.E := Nat.le_mul_of_pos_left c.E (ScaleAux.r_pos c)
    omega
  have hE : c.E ≤ c.r * c.E := Nat.le_mul_of_pos_left c.E (ScaleAux.r_pos c)
  omega

lemma weight_gates (fee : ℕ) (hfee : fee ≤ c.E) :
    Gates (weight (f := f) fee) (toll c (shield 10000000)) := by
  have _ : Finite f.Front := bus_finite f.Front
  let D0 := Deck.own f.Front
  have hrad_tot : ∀ a : f.Front, total a < 2 ^ (c.h + c.h / 2) := by
    intro a
    have hsum : total a ≤ Nat.card f.Arc * rad c := by
      unfold total claim
      calc ∑ e : f.Arc, (a.2 e.1 e.2).val
          ≤ ∑ _e : f.Arc, rad c := sum_le_sum fun e _ => (a.2 e.1 e.2).isLt.le
        _ = Nat.card f.Arc * rad c := by simp [Nat.card_eq_fintype_card]
    refine hsum.trans_lt ?_
    have hArc := P09Aux.card_Arc_le_toll f
    rw [P09Aux.toll_pow2 c 3] at hArc
    unfold rad
    rw [c.H_eq, ← pow_mul, mul_comm c.dH 8]
    calc Nat.card f.Arc * 2 ^ (8 * c.dH)
        ≤ 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + 3 * c.dp) * 2 ^ (8 * c.dH) :=
          Nat.mul_le_mul_right _ hArc
      _ = 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + 3 * c.dp + 8 * c.dH) :=
          (pow_add _ _ _).symm
      _ < 2 ^ (c.h + c.h / 2) := by
          apply Nat.pow_lt_pow_right (by decide)
          have := P09Aux.dH_le_dT c; have := P09Aux.dT_le_h_div c
          have := P09Aux.dp_mul_lt_h c 10003 (by decide)
          have := ScaleAux.dp_ge c
          have hh100 : 100 ≤ c.h := by
            have := ScaleAux.h_ge c; have := ScaleAux.dT_ge c; have := ScaleAux.dJ_ge c
            have := P09Aux.dp_ge_1000 c; omega
          omega
  have hlt2h_tot : ∀ a : f.Front, total a < 2 ^ (2 * c.h) := fun a =>
    (hrad_tot a).trans (Nat.pow_lt_pow_right (by decide) (by have := ScaleAux.h_pos c; omega))
  have hcl : ∀ e : f.Arc, Cost D0 (fun a : f.Front => claim a e) 0 := fun e =>
    CostAux.fin_val (CostAux.eval (CostAux.eval (CostAux.snd (CostAux.own f.Front)) e.1) e.2)
  have htotF : Cost D0 (total (f := f))
      ((∑ _e : f.Arc, 0) + (univ : Finset f.Arc).card * (16 * span (total (f := f)))) :=
    CostAux.sumNat Finset.univ hcl
  have hsptot : span (total (f := f)) ≤ 2 * c.h := span_le_of_lt hlt2h_tot
  let D1 := deckAdd D0 (total (f := f))
  have ha1 : Cost D1 (fun a : f.Front => a) 0 := CostAux.weaken (CostAux.own f.Front) (total (f := f))
  have ht1 : Cost D1 (total (f := f)) 0 := CostAux.last D0 (total (f := f))
  let M := radius c
  let S := c.shellExp
  let Q := volume c + M
  let expF : f.Front → ℕ := fun a => (Signed.equiv M a.1.exponent).val
  have hhe1 : Cost D1 (fun a : f.Front => headerEquiv f a.1) 0 := CostAux.fst ha1
  have hexp1 : Cost D1 expF 0 :=
    CostAux.fin_val (P09Aux.signed_equiv_cost (CostAux.snd (CostAux.snd hhe1)))
  have hrad2h := P09Aux.radius_lt_two_pow_2h c
  have hvolE := P09Aux.volume_le_E c
  have hsum_lt : ∀ a : f.Front,
      fee + total a + expF a + S < 2 ^ (2 * c.h) := by
    intro a
    have hexp_le : expF a ≤ 2 * M := Nat.le_of_lt_succ (Signed.equiv M a.1.exponent).isLt
    have h4 : 2 ^ (c.h + c.h / 2) + (4 * M + 4 * S + 4 * c.E) < 2 ^ (2 * c.h) := by
      have hh : 100 ≤ c.h := by
        have := ScaleAux.h_ge c; have := ScaleAux.dT_ge c; have := ScaleAux.dJ_ge c
        have := P09Aux.dp_ge_1000 c; omega
      have h1 : 2 ^ (c.h + c.h / 2) ≤ 2 ^ (2 * c.h - 2) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 4 * M + 4 * S + 4 * c.E < 2 ^ (2 * c.h - 1) := by
        have hM1 : M ≤ 2 ^ (c.h + c.h / 2) := by
          unfold M radius
          rw [ScaleAux.E_pow2 c, c.H_eq, ← pow_mul, ← pow_add]
          apply Nat.pow_le_pow_right (by decide)
          have := P09Aux.dH_le_dT c; have := P09Aux.dT_le_h_div c
          have := P09Aux.dp_mul_lt_h c 10000 (by decide); omega
        have hS1 : S ≤ 2 ^ (c.h + c.h / 2) := by
          unfold S Scale.shellExp
          rw [c.r_eq, ScaleAux.E_pow2 c, ← pow_mul, ← pow_add]
          apply Nat.pow_le_pow_right (by decide)
          have := P09Aux.R_le_dp c; have := P09Aux.dT_le_h_div c
          have := P09Aux.dp_mul_lt_h c 10003 (by decide); omega
        have hE1 : c.E ≤ 2 ^ (c.h + c.h / 2) := by
          rw [ScaleAux.E_pow2 c]
          apply Nat.pow_le_pow_right (by decide)
          have := P09Aux.dT_le_h_div c; have := P09Aux.dp_mul_lt_h c 10000 (by decide); omega
        calc 4 * M + 4 * S + 4 * c.E ≤ 12 * 2 ^ (c.h + c.h / 2) := by omega
          _ < 2 ^ 4 * 2 ^ (c.h + c.h / 2) := by gcongr; decide
          _ = 2 ^ (4 + (c.h + c.h / 2)) := (pow_add _ _ _).symm
          _ ≤ 2 ^ (2 * c.h - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpow : 2 ^ (2 * c.h) = 2 * 2 ^ (2 * c.h - 1) := by
        conv_lhs => rw [show 2 * c.h = (2 * c.h - 1) + 1 by omega, pow_succ, mul_comm]
      have hpow2 : 2 ^ (2 * c.h - 2) ≤ 2 ^ (2 * c.h - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have := hrad_tot a
    omega
  have hQS_lt : Q + S < 2 ^ (2 * c.h) := by
    dsimp only [Q, M, S]; omega
  let PF : f.Front → ℕ := fun a => fee + total a + expF a
  have hft : Cost D1 (fun a : f.Front => fee + total a) (16 * (2 * c.h)) :=
    CostAux.le (CostAux.addN (2 * c.h)
      (fun _ => by omega) hlt2h_tot (CostAux.const D1 fee) ht1) (by omega)
  have hPF : Cost D1 PF (32 * (2 * c.h)) :=
    CostAux.le (CostAux.addN (2 * c.h)
      (fun a => lt_of_le_of_lt (by omega) (hsum_lt a))
      (fun a => lt_of_le_of_lt (by omega) (hsum_lt a))
      hft hexp1) (by omega)
  let D2 := deckAdd D1 PF
  have hP2 : Cost D2 PF 0 := CostAux.last D1 PF
  have hPS : Cost D2 (fun a : f.Front => PF a + S) (16 * (2 * c.h)) :=
    CostAux.le (CostAux.addN (2 * c.h)
      (fun a => lt_of_le_of_lt (by dsimp only [PF]; omega) (hsum_lt a))
      (fun _ => by dsimp only [S]; omega)
      hP2 (CostAux.const D2 S)) (by omega)
  have hcond1 : Cost D2 (fun a : f.Front => Q ≤ PF a + S) (32 * (2 * c.h) + 1) := by
    have hlt := CostAux.ltN (2 * c.h)
      (fun a => by dsimp only [PF]; exact hsum_lt a)
      (fun _ => lt_of_le_of_lt (Nat.le_add_right Q S) hQS_lt)
      hPS (CostAux.const D2 Q)
    exact CostAux.congr (CostAux.le (CostAux.map hlt GatesAux.notProp) (by omega))
      (fun _ => propext (by omega))
  have hcond2 : Cost D2 (fun a : f.Front => PF a ≤ Q + S) (16 * (2 * c.h) + 1) := by
    have hlt := CostAux.ltN (2 * c.h)
      (fun _ => hQS_lt)
      (fun a => lt_of_le_of_lt (by dsimp only [PF]; omega) (hsum_lt a))
      (CostAux.const D2 (Q + S)) hP2
    exact CostAux.congr (CostAux.le (CostAux.map hlt GatesAux.notProp) (by omega))
      (fun _ => propext (by omega))
  have hcond : Cost D2 (fun a : f.Front => Q ≤ PF a + S ∧ PF a ≤ Q + S) (48 * (2 * c.h) + 3) :=
    CostAux.le (CostAux.map (CostAux.pair hcond1 hcond2) GatesAux.andProp) (by omega)
  have hsub : Cost D2 (fun a : f.Front => PF a + S - Q) (32 * (2 * c.h)) :=
    CostAux.le (CostAux.subN (2 * c.h)
      (fun a => by dsimp only [PF]; exact hsum_lt a)
      (fun _ => lt_of_le_of_lt (Nat.le_add_right Q S) hQS_lt)
      hPS (CostAux.const D2 Q)) (by omega)
  let defVal : ℕ := (Signed.equiv S default).val
  have hdef_lt : defVal < 2 ^ (2 * c.h) := by
    have h1 : defVal ≤ 2 * S := Nat.le_of_lt_succ (Signed.equiv S default).isLt
    dsimp only [S] at h1; omega
  have hite : Cost D2
      (fun a : f.Front => if Q ≤ PF a + S ∧ PF a ≤ Q + S then PF a + S - Q else defVal)
      (84 * (2 * c.h) + 3) :=
    CostAux.le (CostAux.iteN (2 * c.h)
      (fun a => (Nat.sub_le _ _).trans_lt (by dsimp only [PF]; exact hsum_lt a))
      (fun _ => hdef_lt)
      hcond hsub (CostAux.const D2 defVal)) (by omega)
  have hfin : Cost D2
      (fun a : f.Front => (⟨if Q ≤ PF a + S ∧ PF a ≤ Q + S then PF a + S - Q else defVal,
        by
          split
          · rename_i h; omega
          · exact (Signed.equiv S default).isLt⟩ : Fin (2 * S + 1)))
      (84 * (2 * c.h) + 3) :=
    CostAux.fin _ hite
  have hsig : Cost D2 (weight (f := f) fee) (84 * (2 * c.h) + 3) := by
    refine CostAux.congr (P09Aux.signed_symm_cost hfin) fun a => ?_
    have hval : a.1.exponent.val = (expF a : ℤ) - (M : ℤ) := by
      have h1 := congrArg Signed.val ((Signed.equiv M).left_inv a.1.exponent)
      simpa [expF, Signed.equiv] using h1.symm
    have hz : ((fee : ℤ) + total a - volume c + a.1.exponent.val) = (PF a : ℤ) - (Q : ℤ) := by
      dsimp only [PF, Q]; rw [hval]; push_cast; ring
    have hiff : ((fee : ℤ) + total a - volume c + a.1.exponent.val).natAbs ≤ S ↔
        Q ≤ PF a + S ∧ PF a ≤ Q + S := by
      rw [hz]; omega
    have hEq : ∀ x y : Signed c.shellExp, x.val = y.val → x = y := by
      rintro ⟨vx, bx⟩ ⟨vy, by_⟩ h; subst h; rfl
    apply hEq
    change ((if Q ≤ PF a + S ∧ PF a ≤ Q + S then PF a + S - Q else defVal : ℕ) : ℤ) - (S : ℤ) =
      (weight (f := f) fee a).val
    unfold weight
    dsimp only
    split_ifs with h1 h2 h3
    · show ((PF a + S - Q : ℕ) : ℤ) - (S : ℤ) = (fee : ℤ) + total a - volume c + a.1.exponent.val
      rw [hz]; omega
    · exact absurd (hiff.mpr h1) h2
    · exact absurd (hiff.mp h3) h1
    · exact congrArg Signed.val ((Signed.equiv S).symm_apply_apply default)
  have htot := CostAux.bind htotF (CostAux.bind hPF hsig)
  refine CostAux.le htot ?_
  simp only [sum_const_zero, zero_add, card_univ, ← Nat.card_eq_fintype_card, FlatsIndstepDeployApiV1.shield_eq]
  have hdp := P09Aux.dp_ge_1000 c
  have hhpos := ScaleAux.h_pos c
  have h1 : Nat.card f.Arc * (16 * span (total (f := f))) ≤ toll c 1000000 := by
    have hsp : 16 * span (total (f := f)) ≤ 2 ^ (10001 * c.dp) := by
      have hle : 16 * span (total (f := f)) ≤ 32 * c.h := by omega
      refine hle.trans ?_
      rw [ScaleAux.h_pow2 c, P09Aux.t32_mul_pow2]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    calc Nat.card f.Arc * (16 * span (total (f := f)))
        ≤ toll c 3 * 2 ^ (10001 * c.dp) := Nat.mul_le_mul (P09Aux.card_Arc_le_toll f) hsp
      _ ≤ toll c 1000000 := P09Aux.toll_mul_pow2_le c (by decide)
  have h2 : 32 * (2 * c.h) + (84 * (2 * c.h) + 3) ≤ toll c 1000000 := by
    have hle : 32 * (2 * c.h) + (84 * (2 * c.h) + 3) ≤ 256 * c.h := by omega
    refine hle.trans ?_
    rw [ScaleAux.h_pow2 c, P09Aux.toll_pow2 c 1000000, P09Aux.t256_mul_pow2]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2 * toll c 1000000 ≤ toll c 10000000 := by
    rw [P09Aux.toll_pow2 c 1000000, P09Aux.toll_pow2 c 10000000,
      P09Aux.two_mul_pow2]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

variable {g : c.Prepared}
variable (v : Draft (Seed.origin g) k.stage) (key : Panel f → c.TaskKey)

/-- Append scoring jobs to validation jobs. -/
def order (i : v.Seed) : Order c (v.Index ⊕ f.B) :=
  let plan := v.plan ((), i)
  (weight v.tape.fee plan.1, plan.2.1, concat plan.2.2 (k.job key plan.1))

variable {n : ℕ} (hn : n < c.p) (hv : v.Sound 0 n (quality c n))
include hn hv

lemma cheap : v.tape.fee ≤ c.E := by
  refine (v.tape.fee_le hv.before).trans ?_
  have hfl : floorAt c (0 + n) ≤ c.innerFill := by
    rw [zero_add]
    have h1 : floorAt c n ≤ floorAt c c.p := Nat.mul_le_mul_right _ hn.le
    have h2 : floorAt c c.p ≤ c.innerFill := by have := P09Aux.room_pos c; omega
    exact h1.trans h2
  calc c.pageCount * floorAt c (0 + n) * c.q
      ≤ c.pageCount * c.innerFill * c.q := by gcongr
    _ = volume c := (P09Aux.volume_eq c).symm
    _ ≤ c.E := P09Aux.volume_le_E c

lemma order_gates : Gates (order v key) (Order.budget c) := by
  let D0 := Deck.own v.Seed
  let planF : v.Seed → f.Front × Prop × (v.Index → c.Job) := fun i => v.plan ((), i)
  have hplan : Cost D0 planF (n * charge c - 1) :=
    CostAux.le (CostAux.map (CostAux.pair (CostAux.const D0 ()) (CostAux.own v.Seed)) hv.gates)
      (by omega)
  let D1 := deckAdd D0 planF
  have hp1 : Cost D1 planF 0 := CostAux.last D0 planF
  have hwt : Cost D1 (fun i : v.Seed => weight v.tape.fee (planF i).1)
      (toll c (shield 10000000)) :=
    CostAux.le (CostAux.map (CostAux.fst hp1) (weight_gates v.tape.fee (cheap v hn hv))) (by omega)
  have hok : Cost D1 (fun i : v.Seed => (planF i).2.1) 0 :=
    CostAux.fst (CostAux.snd hp1)
  have hjb : Cost D1 (fun i : v.Seed => k.job key (planF i).1)
      (toll c (shield 30000000)) :=
    CostAux.le (CostAux.map (CostAux.fst hp1) (k.job_gates key)) (by omega)
  have hcat : Cost D1 (fun i : v.Seed => concat (planF i).2.2 (k.job key (planF i).1))
      (toll c (shield 30000000)) :=
    CostAux.le (CostAux.map (CostAux.pair (CostAux.snd (CostAux.snd hp1)) hjb)
      (concat_gates (I := v.Index) (J := f.B))) (by omega)
  have htot := CostAux.bind hplan (CostAux.pair hwt (CostAux.pair hok hcat))
  refine CostAux.le htot ?_
  unfold Order.budget charge
  simp only [FlatsIndstepDeployApiV1.shield_eq]
  have hdp := P09Aux.dp_ge_1000 c
  have h1 : n * toll c 1000000000 ≤ toll c 1000000001 := by
    calc n * toll c 1000000000 ≤ c.p * toll c 1000000000 := Nat.mul_le_mul_right _ hn.le
      _ = toll c 1000000000 * 2 ^ (1 * c.dp) := by rw [c.p_eq, one_mul, mul_comm]
      _ ≤ toll c 1000000001 := P09Aux.toll_mul_pow2_le c (by decide)
  have h2 : toll c 10000000 ≤ toll c 1000000001 := P09Aux.toll_mono c (by decide)
  have h3 : toll c 30000000 ≤ toll c 1000000001 := P09Aux.toll_mono c (by decide)
  have h4 : 3 * toll c 1000000001 ≤ toll c 2000000000 := by
    rw [P09Aux.toll_pow2 c 1000000001, P09Aux.toll_pow2 c 2000000000]
    calc 3 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + 1000000001 * c.dp)
        ≤ 2 ^ 2 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + 1000000001 * c.dp) := by
          gcongr; decide
      _ = 2 ^ (2 + (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + 1000000001 * c.dp)) :=
          (pow_add _ _ _).symm
      _ ≤ 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + 2000000000 * c.dp) :=
          Nat.pow_le_pow_right (by decide) (by omega)
  omega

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
  refine (add_le_add (hv.load _ _ _ _ p trivial valid) (x.uses p key)).trans ?_
  unfold Scale.quota Scale.extFill
  have hR := P09Aux.R_le_dp c
  have hT := ScaleAux.dT_ge c
  have hJ := ScaleAux.dJ_ge c
  have hdp := P09Aux.dp_ge_1000 c
  have h1 : n * rent c + c.T ^ 2 / c.r ^ shield 1500 + c.T ^ 2 / c.r ^ shield 1100 ≤
      c.T ^ 2 / c.r ^ shield 1000 := by
    have ha : n * rent c ≤ 2 ^ (2 * c.dT - 1100 * c.R) := by
      calc n * rent c ≤ c.p * rent c := Nat.mul_le_mul_right _ hn.le
        _ = 2 ^ (2 * c.dT - 4 * c.dp) := by
            rw [c.p_eq, P09Aux.rent_pow2 c, ← pow_add]; congr 1; omega
        _ ≤ 2 ^ (2 * c.dT - 1100 * c.R) := by
            apply Nat.pow_le_pow_right (by decide)
            have := ScaleAux.dp_ge c; have := ScaleAux.S_ge c; have := ScaleAux.dS_ge c; omega
    have hb : c.T ^ 2 / c.r ^ shield 1500 ≤ 2 ^ (2 * c.dT - 1100 * c.R) := by
      rw [c.T_eq, c.r_eq, FlatsIndstepDeployApiV1.shield_eq, ← pow_mul, ← pow_mul, mul_comm c.dT 2, mul_comm c.R 1500,
        Nat.pow_div (by omega) (by decide)]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hc : c.T ^ 2 / c.r ^ shield 1100 = 2 ^ (2 * c.dT - 1100 * c.R) := by
      rw [c.T_eq, c.r_eq, FlatsIndstepDeployApiV1.shield_eq, ← pow_mul, ← pow_mul, mul_comm c.dT 2, mul_comm c.R 1100]
      exact Nat.pow_div (by omega) (by decide)
    have hd : c.T ^ 2 / c.r ^ shield 1000 = 2 ^ (2 * c.dT - 1000 * c.R) := by
      rw [c.T_eq, c.r_eq, FlatsIndstepDeployApiV1.shield_eq, ← pow_mul, ← pow_mul, mul_comm c.dT 2, mul_comm c.R 1000]
      exact Nat.pow_div (by omega) (by decide)
    have hRpos : 10 ≤ c.R := by
      have := ScaleAux.R_ge c; have := ScaleAux.R0_ge c; have := ScaleAux.M_ge c; omega
    have h3 : 3 * 2 ^ (2 * c.dT - 1100 * c.R) ≤ 2 ^ (2 * c.dT - 1000 * c.R) := by
      calc 3 * 2 ^ (2 * c.dT - 1100 * c.R) ≤ 2 ^ 2 * 2 ^ (2 * c.dT - 1100 * c.R) := by gcongr; decide
        _ = 2 ^ (2 + (2 * c.dT - 1100 * c.R)) := (pow_add _ _ _).symm
        _ ≤ 2 ^ (2 * c.dT - 1000 * c.R) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h2 : c.T ^ 2 / c.r ^ shield 1000 ≤ c.T ^ 2 := Nat.div_le_self _ _
  omega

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
  have hdp := P09Aux.dp_ge_1000 c
  have hnc : n * charge c ≤ toll c 1000000001 := by
    unfold charge; rw [FlatsIndstepDeployApiV1.shield_eq]
    calc n * toll c 1000000000 ≤ c.p * toll c 1000000000 := Nat.mul_le_mul_right _ hn.le
      _ = toll c 1000000000 * 2 ^ (1 * c.dp) := by rw [c.p_eq, one_mul, mul_comm]
      _ ≤ toll c 1000000001 := P09Aux.toll_mul_pow2_le c (by decide)
  have hshort : width v.Seed ≤ Order.budget c := by
    unfold Order.budget; rw [FlatsIndstepDeployApiV1.shield_eq]
    exact hv.width_le.trans (hnc.trans (P09Aux.toll_mono c (by decide)))
  have hcount : Nat.card (v.Index ⊕ f.B) ≤ Order.budget c := by
    rw [Nat.card_sum]
    unfold Order.budget; rw [FlatsIndstepDeployApiV1.shield_eq]
    have h1 := hv.count.trans hnc
    have h2 : Nat.card f.B ≤ toll c 1000000001 :=
      (P09Aux.card_B_le_toll f).trans (P09Aux.toll_mono c (by decide))
    have h3 : 2 * toll c 1000000001 ≤ toll c 2000000000 := by
      rw [P09Aux.toll_pow2 c 1000000001, P09Aux.toll_pow2 c 2000000000,
        P09Aux.two_mul_pow2]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨t, h⟩ := Order.tasks d (order v key) hshort hcount
    (order_gates v key hn hv) (uses v key hn hv d need)
  refine ⟨t, fun x => ?_⟩
  rw [h]; simp_rw [sum_eval v key hn hv d need works]
  refine (hv.near () () x trivial).mono ?_
  unfold quality
  have hnp : n ≤ c.E := by
    refine hn.le.trans ?_
    rw [c.p_eq, ScaleAux.E_pow2 c]
    apply Nat.pow_le_pow_right (by decide)
    have := ScaleAux.dT_ge c; have := ScaleAux.dJ_ge c; have := ScaleAux.dp_ge c; omega
  have hrE : c.E ≤ c.r * c.E := Nat.le_mul_of_pos_left c.E (ScaleAux.r_pos c)
  have h10 : 10 * c.r * c.E = 10 * (c.r * c.E) := by ring
  have h32 : 32 * c.r * c.E = 32 * (c.r * c.E) := by ring
  omega

end Index

theorem feedback {c : Scale} (h : Compressed c) (d : c.Deploy) : c.Feedback := by
  obtain ⟨worker, tag, deploy⟩ := d
  refine ⟨worker, tag, Seed.unlane c, fun g => ?_⟩
  obtain ⟨f, s, w, n, hn, r⟩ := h g
  have hB4 : Nat.card f.B ≤ c.E / c.H * c.p ^ 4 :=
    (P09Aux.card_B_le f).trans (Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide)))
  obtain ⟨p, start⟩ := place (c := c) (B := f.B) n (by omega) hB4
  let k : Index f := ⟨s, w, p⟩
  have r' := r.trans (k.advance (by omega) start) (by decide) (by omega)
  obtain ⟨t, spec⟩ := Index.tasks r' (by omega)
  obtain ⟨plan, eq⟩ := deploy t
  exact ⟨plan, fun x => by rw [← eq]; exact spec x⟩

end FinaleSec

end Conjectures.Bsd.UpperSsFlatsBarrierV3.Press
