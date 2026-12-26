import Mathlib
import Conjectures.Bsd.ClosureShaFlatsIndstepV1
import Conjectures.Bsd.UpperSsFlatsBarrierV3.G03bRefreshStrategy
import Conjectures.Bsd.UpperSsFlatsBarrierV3.P08DesignFileStartCompSurvey
import Conjectures.Bsd.UpperSsFlatsBarrierV3.P10AssemblyMeterEvalFinale
import Conjectures.Bsd.UpperSsFlatsBarrierV3.P11ProtocolCacheTune
import Conjectures.Bsd.UpperSsFlatsBarrierV3.P12BuilderCashierBranch

/-!
`Press` Wave 6 (`P13`): `Layer`, `Step`, `Iteration`, `Result`.
Exports `pressFeedbackProp : PressFeedbackProp` using `Geo.technique` and `Finale.feedback`.
Verbatim port with Apache-2.0 attribution from `openai/math` at commit
`25d68c071b4859f800ddbe07a3d51f37830104d2`:
`OAI/NumberTheory/HeckeWeil/Flats/Press/{Layer,Step,Iteration,Result}.lean`.
-/

noncomputable section

open Finset
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.UpperFlatsV1 (EucFlatOAI)
open Conjectures.Bsd.FlatsIndstepDeployApiV1 hiding
  shield_eq width_bool width_fin width_fun width_prod

namespace Conjectures.Bsd.UpperSsFlatsBarrierV3.Press

open scoped Circuit Classical

/-! ## 0. Shared Arithmetic Helpers for P13 -/

section P13Helpers

private lemma p13_card_Boxes_le {c : Scale} {f : Format c} (t : Turn f) :
    Nat.card t.Boxes ≤ c.E / c.H * c.p ^ 3 := by
  change Nat.card (f.B × t.g.R.ty) ≤ _
  rw [Nat.card_prod]
  calc Nat.card f.B * Nat.card t.g.R.ty
      ≤ (c.E / c.H * c.p ^ 2) * c.p := Nat.mul_le_mul f.card_B_le (t.copies.trans t.tau_le_p)
    _ = c.E / c.H * c.p ^ 3 := by ring

private lemma p13_card_Cells_le {c : Scale} {f : Format c} (t : Turn f) :
    Nat.card t.Cells ≤ c.E / c.H * c.p ^ 3 := by
  change Nat.card (f.B × t.g.L.ty) ≤ _
  rw [Nat.card_prod]
  calc Nat.card f.B * Nat.card t.g.L.ty
      ≤ (c.E / c.H * c.p ^ 2) * c.p := Nat.mul_le_mul f.card_B_le (t.hosts.trans t.tau_le_p)
    _ = c.E / c.H * c.p ^ 3 := by ring

private lemma p13_roll_lt_two_pow {c : Scale} {I K : Type} [Fintype I]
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

private lemma p13_radius_lt_two_pow (c : Scale) : radius c < 2 ^ (3 * c.h) := by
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

private lemma p13_M_le_r (c : Scale) : 2 * c.M ≤ c.r := by
  rw [c.r_eq]
  have hM := c.M_lower; have hR0 := c.R0_lower; have hR := c.R_lower
  unfold scaleGap at *; rw [shield_eq] at *
  have h1 : 2 * c.M ≤ 2 ^ (c.M + 1) := by
    have : c.M < 2 ^ c.M := Nat.lt_two_pow_self
    rw [pow_succ]; omega
  exact h1.trans (Nat.pow_le_pow_right (by decide) (by omega))

private lemma p13_r_ge_100 (c : Scale) : 100 ≤ c.r := by
  have := p13_M_le_r c; have := c.M_lower; unfold scaleGap at *; rw [shield_eq] at *; omega

private lemma p13_r_pow_le_s (c : Scale) {k : ℕ} (hk : k ≤ 10 ^ 12) : c.r ^ k ≤ c.s := by
  rw [c.r_eq, c.s_eq, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have hdS := c.dS_lower; have hS := c.S_lower
  unfold scaleGap at *; rw [shield_eq] at *
  have h1 : c.R * k ≤ c.R * 10 ^ 12 := Nat.mul_le_mul_left _ hk
  have h2 : c.R * 10 ^ 12 ≤ 10 ^ 18 * c.R := by nlinarith
  omega

private lemma p13_r_pow_le_p (c : Scale) {k : ℕ} (hk : k ≤ 10 ^ 12) : c.r ^ k ≤ c.p :=
  (p13_r_pow_le_s c hk).trans (by simpa using s_pow_le_p c (by decide : 1 ≤ 10 ^ 18))

private lemma p13_r_pow_dvd_E (c : Scale) {k : ℕ} (hk : k ≤ 10 ^ 12) : c.r ^ k ∣ c.E := by
  rw [c.r_eq, ScaleAux.E_pow2 c, ← pow_mul]
  apply pow_dvd_pow 2
  have hdS := c.dS_lower; have hS := c.S_lower; have hdp := c.dp_lower
  have hdJ := c.dJ_lower; have hdT := c.dT_lower
  unfold scaleGap at *; rw [shield_eq] at *
  have h1 : c.R * k ≤ c.S := by nlinarith
  omega

end P13Helpers

/-! ## 1. Layer (`Press/Layer.lean`) -/

section LayerSec

namespace Turn

variable {c : Scale} {f : Format c} (t : Turn f)

/-- Verification job indices. -/
abbrev Tests := f.B ⊕ t.Boxes ⊕ t.Cells

/-- Validators for the three checks. -/
structure Staff where
  surveyor : t.Surveyor
  cashier : t.Cashier
  builder : t.Builder

namespace Memory

variable {t : Turn f} {P : t.Protocol} {s : Stock f} (m : Memory P s)
variable (v : t.Staff)

/-- Dictionary obligations for the checks. -/
def need (d : c.Dictionary) : Prop :=
  v.surveyor.Need (t.census s) d ∧ v.cashier.Need m.inspect d ∧ v.builder.Need m.construct d

lemma staff : ∃ v : t.Staff, Reserved m.n (m.n + 3) (m.need v) := by
  obtain ⟨u, hu⟩ := t.surveyor s m.n (by have := m.room; omega)
  obtain ⟨j, hj⟩ := m.cashier
  obtain ⟨k, hk⟩ := m.builder
  exact ⟨⟨u, j, k⟩, hu.and (hj.and hk)⟩

/-- Public filter (window and cut) and all verification jobs. -/
def jobs (a : Header f) (r : t.Seed) : Prop × (t.Tests → c.Job) :=
  let p := t.pattern a r.1
  (P.window a ∧ t.within P r.2.1,
    concat (t.survey s v.surveyor r.1) (concat
      (m.sell v.cashier p (t.vote r.1) r.2.1)
      (m.build v.builder p (t.pick r.2.1) r.2.2)))

lemma gates :
    Gates (fun z : Header f × t.Seed => (t.update z.1 z.2, m.jobs v z.1 z.2))
      (3 * Press.charge c - 1) := by
  let S := Header f × t.Seed
  have : Finite (Header f) := bus_finite (Header f)
  let D0 := Deck.own S
  have hp100 := p_ge_100 c
  have ha : Cost D0 (fun z : S => z.1) 0 := CostAux.fst (CostAux.own S)
  have hr1 : Cost D0 (fun z : S => z.2.1) 0 := CostAux.fst (CostAux.snd (CostAux.own S))
  have hr2 : Cost D0 (fun z : S => z.2.2.1) 0 :=
    CostAux.fst (CostAux.snd (CostAux.snd (CostAux.own S)))
  have hr3 : Cost D0 (fun z : S => z.2.2.2) 0 :=
    CostAux.snd (CostAux.snd (CostAux.snd (CostAux.own S)))
  have hup := CostAux.map (CostAux.own S) t.update_gates
  -- Window predicate via Signed.equiv
  let R := radius c
  let B := aim c + P.limit
  have hR_lt : R < 2 ^ (3 * c.h) := p13_radius_lt_two_pow c
  have hB_lt : B < 2 ^ (3 * c.h) := by
    have haim : aim c ≤ c.E * c.H ^ 8 := by
      unfold aim
      have hr : 64 * c.r ≤ c.H ^ 8 := by
        rw [c.r_eq, c.H_eq, ← pow_mul]
        calc 64 * 2 ^ c.R ≤ 2 ^ 6 * 2 ^ c.R := Nat.mul_le_mul_right _ (by decide)
          _ = 2 ^ (6 + c.R) := (pow_add _ _ _).symm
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
    have h2 : 2 * (c.E * c.H ^ 8) ≤ radius c := by
      unfold radius
      have hH2 : 2 ≤ c.H ^ 12 := by
        rw [c.H_eq, ← pow_mul]
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2)
          (show 1 ≤ c.dH * 12 by obtain ⟨_, _, _, _, _, _, _, _, aH, _, _⟩ := c.levels; omega)
      calc 2 * (c.E * c.H ^ 8) = c.E * (2 * c.H ^ 8) := by ring
        _ ≤ c.E * (c.H ^ 12 * c.H ^ 8) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hH2)
        _ = c.E * c.H ^ 20 := by ring
    exact (by omega : B ≤ radius c).trans_lt hR_lt
  have hhdr0 : Cost D0 (fun z : S => headerEquiv f z.1) 0 := CostAux.fst (CostAux.own S)
  have hexp0 : Cost D0 (fun z : S => z.1.exponent) 0 := CostAux.snd (CostAux.snd hhdr0)
  have hu : Cost D0 (fun z : S => (Signed.equiv R z.1.exponent).val) 0 :=
    CostAux.fin_val (CostAux.congr hexp0 (fun _ => rfl))
  have hu_lt (z : S) : (Signed.equiv R z.1.exponent).val < 2 ^ (3 * c.h + 1) := by
    have := (Signed.equiv R z.1.exponent).isLt; rw [pow_succ]; omega
  have huB := CostAux.addNat hu (CostAux.const D0 B)
  have hw1 := CostAux.leNat (CostAux.const D0 R) huB
  have hw2 := CostAux.leNat hu (CostAux.const D0 (R + B))
  have hwin := CostAux.congr (CostAux.map (CostAux.pair hw1 hw2) GatesAux.andProp)
    (show ∀ z : S, _ = P.window z.1 from fun z => by
      unfold Protocol.window
      simp only [Signed.equiv, Equiv.coe_fn_mk, R, B]
      have hb := z.1.exponent.bound
      apply propext; omega)
  -- Within predicate
  have hlo_lt (z : S) : roll z.2.2.1 .lo < 2 ^ (2 * c.h) :=
    p13_roll_lt_two_pow (p13_card_Boxes_le t) z.2.2.1 .lo
  have hhi_lt (z : S) : roll z.2.2.1 .hi < 2 ^ (2 * c.h) :=
    p13_roll_lt_two_pow (p13_card_Boxes_le t) z.2.2.1 .hi
  have hlo : Cost D0 (fun z : S => roll z.2.2.1 .lo)
      (Nat.card t.Boxes * (16 * (2 * c.h))) := by
    have h := CostAux.sumNat (D := D0) (f := fun (z : S) (b : t.Boxes) => (z.2.2.1 b .lo).val)
      (ks := fun _ => 0) univ (fun b => CostAux.fin_val (CostAux.eval (CostAux.eval hr2 b) .lo))
    rw [sum_const_zero, zero_add, card_univ, ← Nat.card_eq_fintype_card] at h
    exact CostAux.le h (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 16 (span_le_of_lt hlo_lt)))
  have hhi : Cost D0 (fun z : S => roll z.2.2.1 .hi)
      (Nat.card t.Boxes * (16 * (2 * c.h))) := by
    have h := CostAux.sumNat (D := D0) (f := fun (z : S) (b : t.Boxes) => (z.2.2.1 b .hi).val)
      (ks := fun _ => 0) univ (fun b => CostAux.fin_val (CostAux.eval (CostAux.eval hr2 b) .hi))
    rw [sum_const_zero, zero_add, card_univ, ← Nat.card_eq_fintype_card] at h
    exact CostAux.le h (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 16 (span_le_of_lt hhi_lt)))
  have hbud_lt : P.budget < 2 ^ (3 * c.h) := by
    have hpH : c.p ≤ c.H ^ 20 := by
      rw [c.p_eq, c.H_eq, ← pow_mul]; apply Nat.pow_le_pow_right (by decide)
      obtain ⟨_, _, _, _, _, _, _, aj, aH, _, _⟩ := c.levels; omega
    exact (P.cheap.trans (Nat.mul_le_mul_left _ hpH)).trans_lt (p13_radius_lt_two_pow c)
  have hwi1 := CostAux.leNat hlo (CostAux.const D0 P.budget)
  have hwi2 := CostAux.leNat hhi (CostAux.const D0 P.budget)
  have hwithin := CostAux.congr (CostAux.map (CostAux.pair hwi1 hwi2) GatesAux.andProp)
    (show ∀ z : S, _ = t.within P z.2.2.1 from fun _ => rfl)
  have hpred := CostAux.map (CostAux.pair hwin hwithin) GatesAux.andProp
  -- Pattern + three job families
  have hpat := CostAux.map (CostAux.pair ha hr1) t.pattern_gates
  let fPat : S → t.Pat := fun z => t.pattern z.1 z.2.1
  let D1 := deckAdd D0 fPat
  have hpat1 : Cost D1 fPat 0 := CostAux.last D0 fPat
  have hr11 : Cost D1 (fun z : S => z.2.1) 0 := CostAux.weaken hr1 fPat
  have hr21 : Cost D1 (fun z : S => z.2.2.1) 0 := CostAux.weaken hr2 fPat
  have hr31 : Cost D1 (fun z : S => z.2.2.2) 0 := CostAux.weaken hr3 fPat
  have hsurv := CostAux.map hr11 (t.survey_gates s v.surveyor)
  have hvote := CostAux.map hr11 t.vote_gates
  have hsell := CostAux.map (CostAux.pair hpat1 (CostAux.pair hvote hr21)) (m.sell_gates v.cashier)
  have hpick := CostAux.map hr21 t.pick_gates
  have hbuild := CostAux.map (CostAux.pair hpat1 (CostAux.pair hpick hr31)) (m.build_gates v.builder)
  have hc1 := CostAux.map (CostAux.pair hsell hbuild) (concat_gates (I := t.Boxes) (J := t.Cells))
  have hc2 := CostAux.map (CostAux.pair hsurv hc1)
    (concat_gates (I := f.B) (J := t.Boxes ⊕ t.Cells))
  have hjobs_fn := CostAux.bind hpat hc2
  have hjobs := CostAux.pair hpred hjobs_fn
  have hfull := CostAux.pair hup hjobs
  refine CostAux.le hfull ?_
  have h3h4 : 3 * c.h + 2 ≤ 4 * c.h := by
    have : 3 ≤ c.h := by
      rw [h_eq_p_pow]
      exact (by omega : 3 ≤ c.p).trans (by simpa using p_pow_le_p_pow c (by decide : 1 ≤ 10000))
    omega
  have hsp_u : span (fun z : S => (Signed.equiv R z.1.exponent).val) ≤ 4 * c.h :=
    span_le_of_lt (fun z => (hu_lt z).trans (Nat.pow_lt_pow_right (by decide) (by omega)))
  have hsp_B : span (fun _ : S => B) ≤ 4 * c.h :=
    span_le_of_lt (fun _ => hB_lt.trans (Nat.pow_lt_pow_right (by decide) (by omega)))
  have hsp_R : span (fun _ : S => R) ≤ 4 * c.h :=
    span_le_of_lt (fun _ => hR_lt.trans (Nat.pow_lt_pow_right (by decide) (by omega)))
  have hsp_uB : span (fun z : S => (Signed.equiv R z.1.exponent).val + B) ≤ 4 * c.h :=
    span_le_of_lt (fun z => by
      have h1 := hu_lt z
      have h2 := hB_lt.trans (Nat.pow_lt_pow_right (by decide) (show 3 * c.h < 3 * c.h + 1 by omega))
      have h3 : 2 ^ (3 * c.h + 1) + 2 ^ (3 * c.h + 1) = 2 ^ (3 * c.h + 2) := by rw [pow_succ]; ring
      exact (Nat.add_lt_add h1 h2).trans_le (h3.le.trans (Nat.pow_le_pow_right (by decide) h3h4)))
  have hsp_RB : span (fun _ : S => R + B) ≤ 4 * c.h :=
    span_le_of_lt (fun _ => by
      have h3 : 2 ^ (3 * c.h) + 2 ^ (3 * c.h) = 2 ^ (3 * c.h + 1) := by rw [pow_succ]; ring
      exact (Nat.add_lt_add hR_lt hB_lt).trans_le
        (h3.le.trans (Nat.pow_le_pow_right (by decide) (by omega))))
  have hsp_lo : span (fun z : S => roll z.2.2.1 .lo) ≤ 4 * c.h :=
    span_le_of_lt (fun z => (hlo_lt z).trans (Nat.pow_lt_pow_right (by decide) (by omega)))
  have hsp_hi : span (fun z : S => roll z.2.2.1 .hi) ≤ 4 * c.h :=
    span_le_of_lt (fun z => (hhi_lt z).trans (Nat.pow_lt_pow_right (by decide) (by omega)))
  have hsp_bud : span (fun _ : S => P.budget) ≤ 4 * c.h :=
    span_le_of_lt (fun _ => hbud_lt.trans (Nat.pow_lt_pow_right (by decide) (by omega)))
  have hB1 : Nat.card t.Boxes * (16 * (2 * c.h)) ≤ toll c 240000 := by
    rw [toll_eq, h_eq_p_pow]
    calc Nat.card t.Boxes * (16 * (2 * c.p ^ 10000))
        ≤ (c.E / c.H * c.p ^ 3) * (32 * c.p ^ 10000) :=
          Nat.mul_le_mul (p13_card_Boxes_le t) (le_of_eq (by ring))
      _ = 32 * (c.E / c.H * c.p ^ 10003) := by ring
      _ ≤ c.p * (c.E / c.H * c.p ^ 10003) := Nat.mul_le_mul_right _ (by omega)
      _ = c.E / c.H * c.p ^ 10004 := by ring
      _ ≤ c.E / c.H * c.p ^ 240000 := Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide))
  have hlin : 1000 * c.h + 100 ≤ toll c 240000 := by
    rw [toll_eq]
    have h1 : 1000 * c.h + 100 ≤ 1001 * c.p ^ 10000 := by
      rw [h_eq_p_pow]; have : 100 ≤ c.p ^ 10000 := (by omega : 100 ≤ c.p).trans
        (by simpa using p_pow_le_p_pow c (by decide : 1 ≤ 10000))
      omega
    have h2 : 1001 ≤ c.p := (by decide : 1001 ≤ 2 ^ 10).trans (two_pow_le_p c (by decide))
    have h3 : 1001 * c.p ^ 10000 ≤ c.p ^ 240000 := mul_p_pow_le c h2 (by decide)
    exact (h1.trans h3).trans (Nat.le_mul_of_pos_left _ (E_div_H_pos c))
  unfold Press.charge
  simp only [shield_eq]
  have hm1 : toll c 200000 ≤ toll c 240000 := toll_mono c (by decide)
  have hm2 : toll c 210000 ≤ toll c 240000 := toll_mono c (by decide)
  have hm3 : toll c 230000 ≤ toll c 240000 := toll_mono c (by decide)
  have h12 : 12 * toll c 240000 ≤ toll c 1000000000 := mul_toll_le c (by omega) (by decide)
  have hpos : 1 ≤ toll c 1000000000 := toll_pos c 1000000000
  omega

/-- Page budget on legal branches: for builder use that pattern is the intended one. -/
lemma uses (x : Point P s) (b) (h : x.legal m b) (a) :
    (∑ k, ((m.jobs v x.a b.1).2 k).uses a) ≤ 3 * rent c := by
  have e : b.1.1 = x.summary := congrArg (fun z => z.1.1) h.2.2
  simp only [jobs, e]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  exact le_trans (Nat.add_le_add (t.survey_uses s _ _ _)
    (Nat.add_le_add (m.sell_uses _ _ _ _ _) (x.build_uses m _ _ _ _))) (by omega)

private lemma guard {A B : Prop} {q : ℚ} (h : A → q = yes B) :
    yes A * q = yes (A ∧ B) := by
  by_cases a : A
  · rw [h a, yes_and]
  · simp [yes, a]

/-- Combined verification: survey forces true summary and thus pattern; then cashier forces
valid tickets, true invoice and box file; then builder forces cell file and returns. -/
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
  refine guard fun _ => guard fun h => ?_
  rw [h]
  change verdict d e u (m.sell _ x.net x.i _) *
    verdict d e u (m.build _ x.net _ _) = _
  rw [x.sold m _ _ _ _ hv.2.1 see sb hb z rfl]
  refine guard fun ok => ?_
  rw [ok.2.1, x.pick]
  exact x.built m _ _ _ _ hv.2.2 z (hb.trans ok.2.2) sc hc j rfl _

/-- Package: validity as legality (only matters on valid parents). -/
def draft :
    Draft (s.stage P.before P.limit) (m.cell.stage P.after P.next) :=
  let _ : Fintype t.Summary := inferInstance
  let _ : Fintype t.Invoice := inferInstance
  let _ : Fintype t.Returns := inferInstance
  let _ : Fintype t.BoxFile := inferInstance
  let _ : Fintype t.CellFile := inferInstance
  let _ : Ready (Report c t.Measure) := readyPi
  let _ : Ready (Report c Field) := readyPi
  let _ : Ready (Report c Unit) := readyPi
  let _ : Ready t.Summary := readyPi
  let _ : Ready t.Invoice := readyPi
  let _ : Ready t.Returns := readyPi
  let _ : Ready (t.Invoice × t.Returns) := readyProd
  let _ : Ready t.Seed := readyProd
  { Seed := t.Seed
    Secret := t.Secret
    Index := t.Tests
    tape := m.tape
    need := m.need v
    valid := fun a b i j => ∀ h, Point.legal ⟨a, b, h⟩ m (i, j)
    info := t.update
    hide := fun _ j => j.2
    jobs := m.jobs v }

lemma valid_iff (x : Point P s) (i j) :
    (m.draft v).valid x.a x.b i j ↔ x.legal m (i, j) :=
  ⟨fun h => h x.ok, fun h _ => h⟩

lemma sound (res : Reserved m.n (m.n + 3) (m.need v)) :
    (m.draft v).Sound m.n 3 (aim c) := by
  let _ : Fintype t.Summary := inferInstance
  let _ : Fintype t.Invoice := inferInstance
  let _ : Fintype t.Returns := inferInstance
  let _ : Fintype t.BoxFile := inferInstance
  let _ : Fintype t.CellFile := inferInstance
  have hp100 := p_ge_100 c
  refine
    { width_le := by
        change width t.Seed ≤ 3 * Press.charge c
        unfold Seed Summary Invoice Returns Press.charge
        rw [width_prod, width_prod, width_fun (ι := f.B), width_fun (ι := t.Boxes),
          width_fun (ι := t.Cells), shield_eq, toll_eq]
        have hM : Nat.card t.Measure ≤ 3 * c.p ^ 2 := by
          unfold Measure
          rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
          have hD : Nat.card f.D.ty ≤ c.p := f.dirs.trans (M_le_p c)
          have hI := t.card_index_le
          have : c.p ≤ c.p ^ 2 := by nlinarith
          omega
        have hF : Nat.card Field = 6 := by rw [Nat.card_eq_fintype_card]; decide
        have h1 : Nat.card f.B * width (Report c t.Measure) ≤ c.E / c.H * c.p ^ 6 := by
          calc Nat.card f.B * width (Report c t.Measure)
              ≤ (c.E / c.H * c.p ^ 2) * ((3 * c.p ^ 2) * (8 * c.p)) :=
                Nat.mul_le_mul f.card_B_le ((width_report_le c).trans (Nat.mul_le_mul_right _ hM))
            _ = 24 * (c.E / c.H * c.p ^ 5) := by ring
            _ ≤ c.p * (c.E / c.H * c.p ^ 5) := Nat.mul_le_mul_right _ (by omega)
            _ = c.E / c.H * c.p ^ 6 := by ring
        have h2 : Nat.card t.Boxes * width (Report c Field) ≤ c.E / c.H * c.p ^ 6 := by
          calc Nat.card t.Boxes * width (Report c Field)
              ≤ (c.E / c.H * c.p ^ 3) * (6 * (8 * c.p)) :=
                Nat.mul_le_mul (p13_card_Boxes_le t) (by have := width_report_le c (K := Field); rwa [hF] at this)
            _ = 48 * (c.E / c.H * c.p ^ 4) := by ring
            _ ≤ c.p * (c.E / c.H * c.p ^ 4) := Nat.mul_le_mul_right _ (by omega)
            _ = c.E / c.H * c.p ^ 5 := by ring
            _ ≤ c.E / c.H * c.p ^ 6 := Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide))
        have h3 : Nat.card t.Cells * width (Report c Unit) ≤ c.E / c.H * c.p ^ 6 := by
          calc Nat.card t.Cells * width (Report c Unit)
              ≤ (c.E / c.H * c.p ^ 3) * (1 * (8 * c.p)) :=
                Nat.mul_le_mul (p13_card_Cells_le t) (by have := width_report_le c (K := Unit); rwa [Nat.card_unique] at this)
            _ = 8 * (c.E / c.H * c.p ^ 4) := by ring
            _ ≤ c.p * (c.E / c.H * c.p ^ 4) := Nat.mul_le_mul_right _ (by omega)
            _ = c.E / c.H * c.p ^ 5 := by ring
            _ ≤ c.E / c.H * c.p ^ 6 := Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide))
        have hle : c.E / c.H * c.p ^ 6 ≤ c.E / c.H * c.p ^ 1000000000 :=
          Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide))
        omega
      count := by
        change Nat.card t.Tests ≤ 3 * Press.charge c
        unfold Tests Press.charge
        rw [Nat.card_sum, Nat.card_sum, shield_eq, toll_eq]
        have h1 : Nat.card f.B ≤ c.E / c.H * c.p ^ 1000000000 :=
          f.card_B_le.trans (Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide)))
        have h2 : Nat.card t.Boxes ≤ c.E / c.H * c.p ^ 1000000000 :=
          (p13_card_Boxes_le t).trans (Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide)))
        have h3 : Nat.card t.Cells ≤ c.E / c.H * c.p ^ 1000000000 :=
          (p13_card_Cells_le t).trans (Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide)))
        omega
      before := m.before
      after := m.after
      dict := res
      gates := m.gates v
      view := fun _ => rfl
      ok := fun a b i j h k => Point.legal_ok ⟨a, b, h⟩ m (i, j) (k h)
      load := fun a b i j p h k => m.uses v ⟨a, b, h⟩ (i, j) (k h) p
      test := fun a u i d e h need => by
        let x : Point P s := ⟨a, s.tape.get u, h⟩
        change audit d e u (m.jobs v a i) = yes ((m.draft v).valid x.a x.b i _)
        rw [m.valid_iff]
        exact m.correct v x d e u need rfl i _ _ rfl rfl
      near := fun a b e h => by
        let x : Point P s := ⟨a, b, h⟩
        have g := x.near_all m e
        rw [Fintype.sum_prod_type] at g
        refine Eq.mp (congrArg (NearV3 _ _) (sum_congr rfl fun i _ => sum_congr rfl ?_)) g
        intro j _
        change _ = (m.draft v).pay x.a x.b e i j
        by_cases q : x.legal m (i, j)
        · rw [Draft.pay, ite_eq_left ((m.valid_iff v x i j).mpr q), ite_eq_left q]
          rfl
        · rw [Draft.pay, ite_eq_right (mt (m.valid_iff v x i j).mp q), ite_eq_right q] }

end Memory

/-- Protocol parameters suffice to advance (three slots) between stock stages. -/
theorem layer (P : t.Protocol) (s : Stock f) (n : ℕ) (room : n + 3 ≤ c.p) :
    ∃ s' : Stock t.next,
      Advance (s.stage P.before P.limit) (s'.stage P.after P.next) n 3 := by
  obtain ⟨m, rfl⟩ := memory P s n room
  obtain ⟨v, hv⟩ := m.staff
  exact ⟨m.cell, m.draft v, m.sound v hv⟩

end Turn

end LayerSec

/-! ## 2. Step (`Press/Step.lean`) -/

section StepSec

namespace Tune

variable {c : Scale} {f : Format c}
variable {rates : Market → ℕ} {k : ℕ} {D D' : Alphabet} {a b : Weight} {r : ℝ}
  {m : Move k D D'}

/-- Potential slack for additive errors. -/
def slack (c : Scale) (x : ℕ) := x / c.r ^ 6

/-- Cut budget per counter. -/
def budget (c : Scale) (x : ℕ) := x / c.r ^ 9

/-- With room in all parameters and enough remaining high bits, advance one layer, going
from potential limit `x` to `y`. -/
theorem step (v : Sound rates a b r m)
    (eqd : f.D = D) (nn : 0 ≤ r)
    (τ : ℕ) (ample : shield 1000000 ≤ τ) (small : τ ≤ c.M)
    (sq : size v ≤ τ) (pack : 2 ^ k ≤ τ)
    (fits : Fits D D' rates c.r c.p m)
    (room : τ ^ shield 100 * f.progress ≤ c.p) (hi : k ≤ f.n)
    (s : Stock f) (n : ℕ) (time : n + 3 ≤ c.p)
    (x y : ℕ) (lo : target c ≤ x) (bound : x ≤ c.E * c.p)
    (left : r * x + slack c x ≤ (y : ℝ)) :
    ∃ (f' : Format c) (s' : Stock f'),
      f'.D = D' ∧ f'.progress = τ ^ shield 100 * f.progress ∧ f'.n = f.n - k ∧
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
  have hr100 := p13_r_ge_100 c
  have hMr := p13_M_le_r c
  have hp100 := p_ge_100 c
  have hrpos : 0 < c.r := by omega
  have hx_ge : c.E / c.r ^ 4000 ≤ x := by unfold target at lo; rwa [shield_eq] at lo
  -- Additive costs fit the slack.
  have cash : v.bound.choose * (2 * budget c x) +
      v.bound.choose * (tax + 1) * Fintype.card (f.B × t.Z) ≤ slack c x := by
    have hterm1 : v.bound.choose * (2 * budget c x) ≤ slack c x / 2 := by
      unfold budget slack
      have h1 : 2 * v.bound.choose ≤ c.r := (Nat.mul_le_mul_left 2 (hcost.trans small)).trans hMr
      have h2 : 2 * (2 * v.bound.choose) ≤ c.r ^ 3 := by
        calc 2 * (2 * v.bound.choose) ≤ 2 * c.r := Nat.mul_le_mul_left 2 h1
          _ ≤ c.r * c.r := Nat.mul_le_mul_right _ (by omega)
          _ = c.r ^ 2 := by ring
          _ ≤ c.r ^ 3 := Nat.pow_le_pow_right hrpos (by decide)
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
      calc v.bound.choose * (2 * (x / c.r ^ 9)) * 2
          = (2 * (2 * v.bound.choose)) * (x / (c.r ^ 6 * c.r ^ 3)) := by
            rw [show c.r ^ 9 = c.r ^ 6 * c.r ^ 3 by ring]; ring
        _ ≤ c.r ^ 3 * (x / c.r ^ 6 / c.r ^ 3) := by
            rw [← Nat.div_div_eq_div_mul]; exact Nat.mul_le_mul_right _ h2
        _ ≤ x / c.r ^ 6 := Nat.mul_div_le _ _
    have hterm2 : v.bound.choose * (tax + 1) * Fintype.card (f.B × t.Z) ≤ slack c x / 2 := by
      have hZ : Fintype.card t.Z ≤ c.H / c.p ^ 2000 := by
        change Fintype.card ((Vec t.h × Vec (Press.lo c)) × Vec k) ≤ _
        rw [Fintype.card_prod, Fintype.card_prod, card_vec, card_vec, card_vec,
          ← pow_add, ← pow_add]
        have heq : t.h + Press.lo c + k = f.n + Press.lo c := by
          have : t.h + k = f.n := t.eqn.symm; omega
        rw [heq, c.H_eq, c.p_eq, ← pow_mul, Nat.pow_div]
        · apply Nat.pow_le_pow_right (by decide)
          have h1 := f.high; have h2 := hi_add_lo_add_block c
          unfold block at h2; rw [shield_eq] at h2; omega
        · have h2 := hi_add_lo_add_block c
          unfold block at h2; rw [shield_eq] at h2; omega
        · decide
      have hH_dvd : c.p ^ 2000 ∣ c.H := by
        rw [c.p_eq, c.H_eq, ← pow_mul]
        apply pow_dvd_pow 2
        have h2 := hi_add_lo_add_block c
        unfold block at h2; rw [shield_eq] at h2; omega
      have hBZ : Fintype.card (f.B × t.Z) ≤ c.E / c.p ^ 1998 := by
        rw [Fintype.card_prod, ← Nat.card_eq_fintype_card (α := f.B)]
        have h1 : Nat.card f.B * Fintype.card t.Z ≤ (c.E / c.H * c.p ^ 2) * (c.H / c.p ^ 2000) :=
          Nat.mul_le_mul f.card_B_le hZ
        have h2 : (c.E / c.H * c.p ^ 2) * (c.H / c.p ^ 2000) = c.E / c.p ^ 1998 := by
          obtain ⟨qE, hqE⟩ := H_dvd_E c
          obtain ⟨qH, hqH⟩ := hH_dvd
          have hp2 : 0 < c.p ^ 2 := pow_pos (ScaleAux.p_pos c) 2
          have hp1998 : 0 < c.p ^ 1998 := pow_pos (ScaleAux.p_pos c) 1998
          have hp2000 : c.p ^ 2000 = c.p ^ 2 * c.p ^ 1998 := by ring
          rw [hqE, Nat.mul_div_cancel_left _ (ScaleAux.H_pos c), hqH,
            Nat.mul_div_cancel_left _ (pow_pos (ScaleAux.p_pos c) 2000), hp2000]
          have : c.p ^ 2 * c.p ^ 1998 * qH * qE = c.p ^ 1998 * (c.p ^ 2 * qH * qE) := by ring
          rw [this, Nat.mul_div_cancel_left _ hp1998]
          ring
        exact h1.trans_eq h2
      have hcoeff : v.bound.choose * (tax + 1) ≤ c.p ^ 3 := by
        have h1 : v.bound.choose ≤ c.p := (hcost.trans small).trans (M_le_p c)
        have h2 : tax + 1 ≤ 2 * c.p := by omega
        calc v.bound.choose * (tax + 1) ≤ c.p * (2 * c.p) := Nat.mul_le_mul h1 h2
          _ = 2 * c.p ^ 2 := by ring
          _ ≤ c.p ^ 3 := mul_p_pow_le c (by omega) (by decide)
      have hleft : v.bound.choose * (tax + 1) * Fintype.card (f.B × t.Z) ≤ c.E / c.p ^ 1995 := by
        have hp1998 : c.p ^ 1998 = c.p ^ 1995 * c.p ^ 3 := by ring
        calc v.bound.choose * (tax + 1) * Fintype.card (f.B × t.Z)
            ≤ c.p ^ 3 * (c.E / c.p ^ 1998) := Nat.mul_le_mul hcoeff hBZ
          _ = c.p ^ 3 * (c.E / c.p ^ 1995 / c.p ^ 3) := by rw [hp1998, Nat.div_div_eq_div_mul]
          _ ≤ c.E / c.p ^ 1995 := Nat.mul_div_le _ _
      have hright : c.E / c.p ^ 1995 ≤ slack c x / 2 := by
        unfold slack
        rw [Nat.div_div_eq_div_mul]
        have hdiv : c.E / (c.r ^ 4000 * (c.r ^ 6 * 2)) ≤ x / (c.r ^ 6 * 2) := by
          rw [← Nat.div_div_eq_div_mul]
          exact Nat.div_le_div_right hx_ge
        refine le_trans ?_ hdiv
        apply Nat.div_le_div_left _ (by positivity)
        have hr4007 : c.r ^ 4000 * (c.r ^ 6 * 2) ≤ c.r ^ 4007 := by
          have : 2 ≤ c.r := by omega
          calc c.r ^ 4000 * (c.r ^ 6 * 2) ≤ c.r ^ 4000 * (c.r ^ 6 * c.r) := by gcongr
            _ = c.r ^ 4007 := by ring
        exact hr4007.trans ((p13_r_pow_le_p c (by decide)).trans
          (by simpa using p_pow_le_p_pow c (by decide : 1 ≤ 1995)))
      exact hleft.trans hright
    omega
  have hbud_big : x ≤ c.r ^ 9 * (budget c x + 1) := by
    unfold budget
    have := Nat.lt_div_mul_add (a := x) (b := c.r ^ 9) (by positivity)
    rw [mul_add, mul_one]
    rw [mul_comm] at this
    omega
  have haim_le_x : aim c ≤ c.r ^ 4002 * x := by
    unfold aim
    have hE_le : c.E ≤ c.r ^ 4000 * x := by
      have hdvd := p13_r_pow_dvd_E c (k := 4000) (by decide)
      calc c.E = c.r ^ 4000 * (c.E / c.r ^ 4000) := (Nat.mul_div_cancel' hdvd).symm
        _ ≤ c.r ^ 4000 * x := Nat.mul_le_mul_left _ hx_ge
    calc 64 * c.r * c.E ≤ c.r * c.r * (c.r ^ 4000 * x) := by gcongr; omega
      _ = c.r ^ 4002 * x := by ring
  have hgoal_le : Turn.goal c x ≤ 3 * c.r ^ 4002 * x := by
    have hx1 : x ≤ c.r ^ 4002 * x := Nat.le_mul_of_pos_left _ (by positivity)
    calc Turn.goal c x = x + 2 * aim c := by unfold Turn.goal; omega
      _ ≤ c.r ^ 4002 * x + 2 * (c.r ^ 4002 * x) := Nat.add_le_add hx1 (Nat.mul_le_mul_left 2 haim_le_x)
      _ = 3 * c.r ^ 4002 * x := by ring
  have hrisk_le : risk (rates m.shape.market) x ≤ 3 * c.r * x := by
    unfold risk
    have hN1 : rates m.shape.market + 1 ≤ c.r := by
      have := hN.trans small; omega
    calc x + (rates m.shape.market + 1) * (2 * x)
        ≤ c.r * x + c.r * (2 * x) := Nat.add_le_add (Nat.le_mul_of_pos_left _ hrpos)
          (Nat.mul_le_mul_right _ hN1)
      _ = 3 * c.r * x := by ring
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
      low := by
        unfold low; rw [shield_eq]
        have h1 : Turn.goal c x + risk (rates m.shape.market) x ≤ c.r ^ 4004 * x := by
          have hr1 : c.r ≤ c.r ^ 4002 := by simpa using Nat.pow_le_pow_right hrpos (by decide : 1 ≤ 4002)
          have h6 : 6 * c.r ^ 4002 ≤ c.r ^ 4004 := by
            calc 6 * c.r ^ 4002 ≤ c.r ^ 2 * c.r ^ 4002 := Nat.mul_le_mul_right _ (by nlinarith)
              _ = c.r ^ 4004 := by ring
          calc Turn.goal c x + risk (rates m.shape.market) x
              ≤ 3 * c.r ^ 4002 * x + 3 * c.r * x := Nat.add_le_add hgoal_le hrisk_le
            _ ≤ 3 * c.r ^ 4002 * x + 3 * c.r ^ 4002 * x := by gcongr
            _ = (6 * c.r ^ 4002) * x := by ring
            _ ≤ c.r ^ 4004 * x := Nat.mul_le_mul_right _ h6
        calc Turn.goal c x + risk (rates m.shape.market) x
            ≤ c.r ^ 4004 * x := h1
          _ ≤ c.r ^ 4004 * (c.r ^ 9 * (budget c x + 1)) := Nat.mul_le_mul_left _ hbud_big
          _ = c.r ^ (4004 + 9) * (budget c x + 1) := by rw [← mul_assoc, ← pow_add]
          _ ≤ c.r ^ 10000 * (budget c x + 1) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hrpos (by omega))
      high := by
        unfold low high; rw [shield_eq, shield_eq]
        have h1 : Turn.goal c x + c.r ^ 10000 * risk (rates m.shape.market) x ≤ c.r ^ 10003 * x := by
          have hgoal2 : Turn.goal c x ≤ c.r ^ 10002 * x := by
            calc Turn.goal c x ≤ 3 * c.r ^ 4002 * x := hgoal_le
              _ ≤ c.r * c.r ^ 4002 * x := by gcongr; omega
              _ = c.r ^ 4003 * x := by ring
              _ ≤ c.r ^ 10002 * x :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hrpos (by decide))
          have hrisk2 : c.r ^ 10000 * risk (rates m.shape.market) x ≤ 3 * c.r ^ 10001 * x := by
            calc c.r ^ 10000 * risk (rates m.shape.market) x
                ≤ c.r ^ 10000 * (3 * c.r * x) := Nat.mul_le_mul_left _ hrisk_le
              _ = 3 * c.r ^ 10001 * x := by ring
          have h3 : 3 * c.r ^ 10001 ≤ c.r ^ 10002 := by
            calc 3 * c.r ^ 10001 ≤ c.r * c.r ^ 10001 := Nat.mul_le_mul_right _ (by omega)
              _ = c.r ^ 10002 := by ring
          have h4 : 2 * c.r ^ 10002 ≤ c.r ^ 10003 := by
            calc 2 * c.r ^ 10002 ≤ c.r * c.r ^ 10002 := Nat.mul_le_mul_right _ (by omega)
              _ = c.r ^ 10003 := by ring
          calc Turn.goal c x + c.r ^ 10000 * risk (rates m.shape.market) x
              ≤ c.r ^ 10002 * x + 3 * c.r ^ 10001 * x := Nat.add_le_add hgoal2 hrisk2
            _ ≤ c.r ^ 10002 * x + c.r ^ 10002 * x := by gcongr
            _ = (2 * c.r ^ 10002) * x := by ring
            _ ≤ c.r ^ 10003 * x := Nat.mul_le_mul_right _ h4
        calc Turn.goal c x + c.r ^ 10000 * risk (rates m.shape.market) x
            ≤ c.r ^ 10003 * x := h1
          _ ≤ c.r ^ 10003 * (c.r ^ 9 * (budget c x + 1)) := Nat.mul_le_mul_left _ hbud_big
          _ = c.r ^ 10012 * (budget c x + 1) := by rw [← mul_assoc, ← pow_add]
          _ ≤ c.r ^ 30000 * (budget c x + 1) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hrpos (by decide))
      valid := v.valid
      bound := by
        intro w fees w' good mixed safe _ fair cheap out
        refine (v.bound.choose_spec _ _ w fees w' tax good mixed fair out).trans
          (le_trans ?_ left)
        rw [add_assoc]
        refine add_le_add (mul_le_mul_of_nonneg_left safe nn) ?_
        exact_mod_cast (le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ cheap) le_rfl) cash) }
  obtain ⟨s', h⟩ := t.layer P s n time
  exact ⟨t.next, s', rfl, rfl, rfl, h⟩

end Tune

end StepSec

/-! ## 3. Iteration (`Press/Iteration.lean`) -/

section IterationSec

namespace Tune

variable {rates : Market → ℕ}

/-- Number of full cycles. -/
def cycles (c : Scale) := shield 501 * c.S

/-- Number of layers. -/
def steps (s : Strategy rates) (c : Scale) := cycles c * (s.last + 1)

/-- Remaining cycles j. -/
def base (c : Scale) (j : ℕ) := target c * 2 ^ j

/-- Allowed potential drift per nonfinal step. -/
def drift (c : Scale) (x : ℕ) := x / c.r ^ 3

/-- Potential limit at phase `i` for cycle starting at `x`. -/
def bar (c : Scale) (x i : ℕ) := x + i * drift c x

variable {c : Scale} {τ : ℕ}

/-- Reached phase `i` with potential limit `x` after `l` steps, tracking progress and lane
bits. -/
def At (s : Strategy rates) (τ : ℕ) (g : c.Prepared)
    (l : ℕ) (i : Fin (s.last + 1)) (x : ℕ) : Prop :=
  ∃ (f : Format c) (k : Stock f), f.D = s.D i ∧
    f.progress = (τ ^ shield 100) ^ l ∧ f.n + l * s.k = hi c ∧
    Run (Seed.origin g) (k.stage (s.weight i) x) (1 + 3 * l)

section
variable {s : Strategy rates} (h : Tuned s c τ)
include h

lemma Tuned.τ_le : τ ≤ c.M := (Nat.le_self_pow (by decide) τ).trans h.huge

lemma Tuned.bounds :
    shield 1000000 ≤ τ ∧ 2 ^ s.k ≤ τ ∧ s.last + 1 ≤ τ ∧
    (∀ i, size (s.sound i) ≤ τ) ∧
    Nat.card (s.D 0).ty ≤ c.M ∧ (s.weight 0).a ≤ c.M ∧ (s.weight 0).b ≤ c.M := by
  have b := h.bounded
  simp only [complexity, max_le_iff] at b
  obtain ⟨v, ⟨d, l⟩, ⟨a, w⟩, p, k⟩ := b
  exact ⟨p, k, l, fun i => (le_peak _ i).trans v, d.trans h.τ_le,
    Nat.ceil_le.mp (a.trans h.τ_le), Nat.ceil_le.mp (w.trans h.τ_le)⟩

lemma Tuned.last : s.last + 1 ≤ c.M := h.bounds.2.2.1.trans h.τ_le

/-- Growth factors stay in budget. -/
lemma Tuned.room (l : ℕ) (le : l ≤ steps s c) : (τ ^ shield 100) ^ l ≤ c.p := by
  obtain ⟨big, _, count, _⟩ := h.bounds
  rw [shield_eq] at big ⊢
  have lt : τ * (100 * l) ≤ c.dp := by
    have hl : l ≤ 501 * c.S * τ := by
      refine le.trans ?_
      unfold steps cycles; rw [shield_eq]
      exact Nat.mul_le_mul_left _ count
    have h50100 : 50100 * τ ^ 2 ≤ τ ^ 8 := by
      have h1 : 50100 ≤ τ := by omega
      have h2 : τ ^ 3 ≤ τ ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
      calc 50100 * τ ^ 2 ≤ τ * τ ^ 2 := Nat.mul_le_mul_right _ h1
        _ = τ ^ 3 := by ring
        _ ≤ τ ^ 8 := h2
    rw [c.dp_eq]
    calc τ * (100 * l) ≤ τ * (100 * (501 * c.S * τ)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl)
      _ = (50100 * τ ^ 2) * c.S := by ring
      _ ≤ τ ^ 8 * c.S := Nat.mul_le_mul_right _ h50100
      _ ≤ c.M * c.S := Nat.mul_le_mul_right _ h.huge
  calc
    _ ≤ ((2 ^ τ) ^ 100) ^ l := Nat.pow_le_pow_left
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) _
    _ ≤ c.p := by
      rw [← pow_mul, ← pow_mul, c.p_eq]
      exact Nat.pow_le_pow_right (by decide) lt

variable (g : c.Prepared)

lemma first : At s τ g 0 0 (base c (cycles c)) := by
  obtain ⟨_, _, _, _, dirs, ha, hb⟩ := h.bounds
  obtain ⟨e⟩ : Nonempty (Scale.Dir ↪ s.D 0) :=
    Function.Embedding.nonempty_of_card_le (by simpa using s.size)
  have hbig : Seed.big c ≤ base c (cycles c) := by
    unfold Seed.big base target cycles
    rw [shield_eq, shield_eq, shield_eq]
    have hpow : 2 ^ (c.S * 501) = c.s * c.s ^ 500 := by
      rw [c.s_eq, ← pow_mul, ← pow_add]; congr 1; ring
    rw [mul_comm 501 c.S, hpow, ← mul_assoc]
    apply Nat.mul_le_mul_right
    have hdvd := p13_r_pow_dvd_E c (k := 4000) (by decide)
    have hrs := p13_r_pow_le_s c (k := 4000) (by decide)
    calc c.E = c.E / c.r ^ 4000 * c.r ^ 4000 := (Nat.div_mul_cancel hdvd).symm
      _ ≤ c.E / c.r ^ 4000 * c.s := Nat.mul_le_mul_left _ hrs
  obtain ⟨k, run⟩ := Seed.start g (s.D 0) dirs (s.weight 0) ha hb
    (base c (cycles c)) hbig e
  exact ⟨_, k, rfl, by rw [pow_zero], by rw [zero_mul, add_zero], run.run (by decide)⟩

/-- Thus can always take next step within schedule. -/
lemma advance (l i j) (lt : l < steps s c) (hj : j ≤ cycles c)
    (y : ℕ) (here : At s τ g l i (bar c (base c j) i.val))
    (le : ratio i * bar c (base c j) i.val + slack c (bar c (base c j) i.val) ≤ (y : ℝ)) :
    At s τ g (l + 1) (nextPhase i) y := by
  obtain ⟨f, k, d, p, n, r⟩ := here
  obtain ⟨big, pack, count, m, _⟩ := h.bounds
  have hbig_val : 1000000 ≤ τ := by rwa [shield_eq] at big
  have room : τ ^ shield 100 * f.progress ≤ c.p := by
    rw [p, ← pow_succ']
    exact h.room _ lt
  have hsteps_le : steps s c ≤ c.dp / 10 := by
    unfold steps cycles; rw [shield_eq]
    have h1 : 10 * (501 * c.S * (s.last + 1)) ≤ c.M * c.S := by
      have h2 : 5010 * (s.last + 1) ≤ τ ^ 8 := by
        have h5 : 5010 ≤ τ := by omega
        have h3 : τ ^ 2 ≤ τ ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
        calc 5010 * (s.last + 1) ≤ τ * τ := Nat.mul_le_mul h5 count
          _ = τ ^ 2 := by ring
          _ ≤ τ ^ 8 := h3
      calc 10 * (501 * c.S * (s.last + 1)) = (5010 * (s.last + 1)) * c.S := by ring
        _ ≤ τ ^ 8 * c.S := Nat.mul_le_mul_right _ h2
        _ ≤ c.M * c.S := Nat.mul_le_mul_right _ h.huge
    rw [c.dp_eq]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr (by rw [mul_comm]; exact h1)
  have hi : s.k ≤ f.n := by
    have bk : s.k ≤ τ := Nat.lt_two_pow_self.le.trans pack
    have hlk : s.k + l * s.k ≤ hi c := by
      have h1 : (l + 1) * s.k ≤ c.dp := by
        have hl : l + 1 ≤ steps s c := lt
        have h501 : 501 * τ ^ 2 ≤ τ ^ 8 := by
          have h5 : 501 ≤ τ := by omega
          have h3 : τ ^ 3 ≤ τ ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
          calc 501 * τ ^ 2 ≤ τ * τ ^ 2 := Nat.mul_le_mul_right _ h5
            _ = τ ^ 3 := by ring
            _ ≤ τ ^ 8 := h3
        rw [c.dp_eq]
        calc (l + 1) * s.k ≤ (501 * c.S * (s.last + 1)) * τ := by
              unfold steps cycles at hl; rw [shield_eq] at hl; exact Nat.mul_le_mul hl bk
          _ ≤ (501 * c.S * τ) * τ := by gcongr
          _ = (501 * τ ^ 2) * c.S := by ring
          _ ≤ τ ^ 8 * c.S := Nat.mul_le_mul_right _ h501
          _ ≤ c.M * c.S := Nat.mul_le_mul_right _ h.huge
      unfold hi
      calc s.k + l * s.k = (l + 1) * s.k := by ring
        _ ≤ c.dp := h1
        _ ≤ 20 * c.dp := by omega
    omega
  have time : 1 + 3 * l + 3 ≤ c.p := by
    have hdp := dp_le_p c
    have hp100 := p_ge_100 c
    omega
  have hbar_lo : target c ≤ bar c (base c j) i.val := by
    unfold bar base
    exact (Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_add_right _ _)
  have hbar_hi : bar c (base c j) i.val ≤ c.E * c.p := by
    have hbase_le : base c j ≤ c.E * c.s ^ 501 := by
      unfold base target
      have h1 : 2 ^ j ≤ 2 ^ (cycles c) := Nat.pow_le_pow_right (by decide) hj
      have h2 : 2 ^ (cycles c) = c.s ^ 501 := by
        unfold cycles; rw [shield_eq, c.s_eq, ← pow_mul, mul_comm]
      calc c.E / c.r ^ shield 4000 * 2 ^ j ≤ c.E * 2 ^ (cycles c) :=
            Nat.mul_le_mul (Nat.div_le_self _ _) h1
        _ = c.E * c.s ^ 501 := by rw [h2]
    have hi_le : i.val ≤ c.r ^ 3 := by
      have h1 : i.val ≤ c.M := (i.isLt.le).trans h.last
      have h2 := p13_M_le_r c
      have hr := p13_r_ge_100 c
      have h3 : c.r ≤ c.r ^ 3 := by simpa using Nat.pow_le_pow_right (by omega : 0 < c.r) (by decide : 1 ≤ 3)
      omega
    have hbar2 : bar c (base c j) i.val ≤ 2 * base c j := by
      unfold bar drift
      have h1 : i.val * (base c j / c.r ^ 3) ≤ c.r ^ 3 * (base c j / c.r ^ 3) :=
        Nat.mul_le_mul_right _ hi_le
      have h2 : c.r ^ 3 * (base c j / c.r ^ 3) ≤ base c j := Nat.mul_div_le _ _
      omega
    have h2s : 2 * c.s ^ 501 ≤ c.p := by
      have hs2 : 2 ≤ c.s := by
        rw [c.s_eq]
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2)
          (show 1 ≤ c.S by rw [c.S_eq]; exact Nat.one_le_pow _ _ (by decide))
      calc 2 * c.s ^ 501 ≤ c.s * c.s ^ 501 := Nat.mul_le_mul_right _ hs2
        _ = c.s ^ 502 := by ring
        _ ≤ c.p := s_pow_le_p c (by decide)
    calc bar c (base c j) i.val ≤ 2 * base c j := hbar2
      _ ≤ 2 * (c.E * c.s ^ 501) := Nat.mul_le_mul_left 2 hbase_le
      _ = c.E * (2 * c.s ^ 501) := by ring
      _ ≤ c.E * c.p := Nat.mul_le_mul_left _ h2s
  obtain ⟨f', k', d', p', n', adv⟩ := step (s.sound i) d (by unfold ratio; split <;> norm_num)
    τ big h.τ_le (m i) pack (h.fits i) room hi k (1 + 3 * l) time
    (bar c (base c j) i.val) y hbar_lo hbar_hi le
  exact ⟨_, k', d', by rw [p', p, ← pow_succ'], by rw [add_mul]; omega,
    by rw [mul_add, mul_one, ← add_assoc]; exact r.trans adv (by decide) time⟩

lemma cycle (l j) (bounds : l + (s.last + 1) ≤ steps s c) (hj : j + 1 ≤ cycles c)
    (start : At s τ g l 0 (base c (j + 1))) :
    At s τ g (l + (s.last + 1)) 0 (base c j) := by
  let x := base c (j + 1)
  have hr100 := p13_r_ge_100 c
  have hMr := p13_M_le_r c
  have hrpos : 0 < c.r := by omega
  have hbar2 (i : ℕ) (hi : i < s.last + 1) : bar c x i ≤ 2 * x := by
    unfold bar drift
    have hi_le : i ≤ c.r ^ 3 := by
      have h1 : i ≤ c.M := hi.le.trans h.last
      have h2 : c.r ≤ c.r ^ 3 := by simpa using Nat.pow_le_pow_right hrpos (by decide : 1 ≤ 3)
      omega
    calc x + i * (x / c.r ^ 3) ≤ x + c.r ^ 3 * (x / c.r ^ 3) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hi_le) _
      _ ≤ x + x := Nat.add_le_add_left (Nat.mul_div_le _ _) _
      _ = 2 * x := by ring
  have phase (i : ℕ) (hi : i < s.last + 1) : At s τ g (l + i) ⟨i, hi⟩ (bar c x i) := by
    induction i with
    | zero => rw [bar, zero_mul, add_zero]; exact start
    | succ i ih =>
      let a : Fin (s.last + 1) := ⟨i, by omega⟩
      have ne : a.val ≠ s.last := by dsimp [a]; omega
      have eq : nextPhase a = ⟨i + 1, hi⟩ := by simp [nextPhase, ne]; rfl
      rw [← eq, ← add_assoc]
      apply advance h g (l + i) a _ (by omega) hj _ (ih (by omega))
      rw [ratio, ite_eq_right ne, one_mul]
      norm_cast
      have le : slack c (bar c x i) ≤ drift c x := by
        unfold slack drift
        have h1 : bar c x i ≤ 2 * x := hbar2 i (by omega)
        have h2 : 2 * c.r ^ 3 ≤ c.r ^ 6 := by
          have : 2 ≤ c.r ^ 3 := (by omega : 2 ≤ c.r).trans
            (by simpa using Nat.pow_le_pow_right hrpos (by decide : 1 ≤ 3))
          calc 2 * c.r ^ 3 ≤ c.r ^ 3 * c.r ^ 3 := Nat.mul_le_mul_right _ this
            _ = c.r ^ 6 := by ring
        calc bar c x i / c.r ^ 6 ≤ (2 * x) / c.r ^ 6 := Nat.div_le_div_right h1
          _ ≤ (2 * x) / (2 * c.r ^ 3) := Nat.div_le_div_left h2 (by positivity)
          _ = x / c.r ^ 3 := Nat.mul_div_mul_left _ _ (by decide)
      apply (Nat.add_le_add le_rfl le).trans
      rw [bar, bar, add_mul, one_mul, ← add_assoc]
  let z : Fin (s.last + 1) := ⟨s.last, Nat.lt_succ_self _⟩
  have eq : nextPhase z = 0 := by simp [nextPhase, z]
  rw [← eq, ← add_assoc]
  apply advance h g _ z _ (by omega) hj _ (phase _ _)
  rw [ratio, ite_eq_left (show z.val = s.last from rfl)]
  have a : bar c x z.val + 4 * slack c (bar c x z.val) ≤ 4 * base c j := by
    have drop : x ≤ 2 * base c j := by
      dsimp only [x]; unfold base; rw [pow_succ]; exact le_of_eq (by ring)
    have h1 : z.val * drift c x ≤ base c j / 2 := by
      unfold drift
      have hz : 4 * z.val ≤ c.r ^ 3 := by
        have hzM : z.val ≤ c.M := (Nat.le_succ s.last).trans h.last
        have : 2 * c.r ≤ c.r ^ 3 := by
          calc 2 * c.r ≤ c.r * c.r := Nat.mul_le_mul_right _ (by omega)
            _ = c.r ^ 2 := by ring
            _ ≤ c.r ^ 3 := Nat.pow_le_pow_right hrpos (by decide)
        omega
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
      calc z.val * (x / c.r ^ 3) * 2
          ≤ z.val * ((2 * base c j) / c.r ^ 3) * 2 := by gcongr
        _ = (2 * z.val) * ((2 * base c j) / c.r ^ 3) := by ring
        _ ≤ (c.r ^ 3 / 2) * ((2 * base c j) / c.r ^ 3) :=
            Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega))
        _ ≤ (c.r ^ 3 * ((2 * base c j) / c.r ^ 3)) / 2 := by
            rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
            calc c.r ^ 3 / 2 * ((2 * base c j) / c.r ^ 3) * 2
                = (c.r ^ 3 / 2 * 2) * ((2 * base c j) / c.r ^ 3) := by ring
              _ ≤ c.r ^ 3 * ((2 * base c j) / c.r ^ 3) :=
                  Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
        _ ≤ (2 * base c j) / 2 := Nat.div_le_div_right (Nat.mul_div_le _ _)
        _ = base c j := Nat.mul_div_cancel_left _ (by decide)
    have h2 : 4 * slack c (bar c x z.val) ≤ base c j / 2 := by
      unfold slack
      have hbar4 : bar c x z.val ≤ 4 * base c j := (hbar2 z.val z.isLt).trans (by omega)
      have h32 : 32 ≤ c.r ^ 6 := (by omega : 32 ≤ c.r).trans
        (by simpa using Nat.pow_le_pow_right hrpos (by decide : 1 ≤ 6))
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
      calc 4 * (bar c x z.val / c.r ^ 6) * 2
          ≤ 8 * ((4 * base c j) / c.r ^ 6) := by
            have := Nat.div_le_div_right (c := c.r ^ 6) hbar4; omega
        _ ≤ 8 * ((4 * base c j) / 32) := Nat.mul_le_mul_left 8 (Nat.div_le_div_left h32 (by decide))
        _ = 8 * (base c j / 8) := by
            rw [show (32 : ℕ) = 4 * 8 by decide, Nat.mul_div_mul_left _ _ (by decide)]
        _ ≤ base c j := Nat.mul_div_le _ _
    have extra : z.val * drift c x + 4 * slack c (bar c x z.val) ≤ base c j := by omega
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
      apply cycle h g
      · simpa only [add_mul, one_mul, steps] using Nat.mul_le_mul_right (s.last + 1) hj
      · omega
      · rw [show cycles c - (j + 1) + 1 = cycles c - j by omega]
        exact ih (by omega)
  simpa only [steps, Nat.sub_self, base, pow_zero, mul_one] using loop _ le_rfl

end

private lemma large_mono {k : ℕ} {P Q : Scale → Prop}
    (h : Scale.Large k P) (imp : ∀ c, c.k = k → P c → Q c) : Scale.Large k Q :=
  h.mono fun _ h1 => h1.mono fun _ h2 => h2.mono fun _ h3 => h3.mono fun _ h4 c hk hM hR0 hR hdS =>
    imp c hk (h4 c hk hM hR0 hR hdS)

private lemma large_and {k : ℕ} {P Q : Scale → Prop}
    (hP : Scale.Large k P) (hQ : Scale.Large k Q) : Scale.Large k (fun c => P c ∧ Q c) :=
  (hP.and hQ).mono fun _ ⟨p1, q1⟩ => (p1.and q1).mono fun _ ⟨p2, q2⟩ =>
    (p2.and q2).mono fun _ ⟨p3, q3⟩ => (p3.and q3).mono fun _ ⟨p4, q4⟩ c hk hM hR0 hR hdS =>
      ⟨p4 c hk hM hR0 hR hdS, q4 c hk hM hR0 hR hdS⟩

/-- Expansions achieving target potential. -/
theorem compressed (hTech : Technique) (hStamp : Stamp.API)
    (k : ℕ) (fail : ¬ EucFlatOAI (k + 1)) :
    Scale.Large k Compressed := by
  have : Technique := hTech
  have : Stamp.API := hStamp
  refine large_mono (armed k fail) ?_
  rintro c _ ⟨_, s, τ, h⟩ g
  obtain ⟨f, p, _, _, _, r⟩ := finish h g
  have htime : 1 + 3 * steps s c + 2 ≤ c.p := by
    obtain ⟨big, _, count, _⟩ := h.bounds
    rw [shield_eq] at big
    have hsteps : steps s c ≤ c.dp / 10 := by
      unfold steps cycles; rw [shield_eq]
      have h1 : 10 * (501 * c.S * (s.last + 1)) ≤ c.M * c.S := by
        have h2 : 5010 * (s.last + 1) ≤ τ ^ 8 := by
          have h5 : 5010 ≤ τ := by omega
          have h3 : τ ^ 2 ≤ τ ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
          calc 5010 * (s.last + 1) ≤ τ * τ := Nat.mul_le_mul h5 count
            _ = τ ^ 2 := by ring
            _ ≤ τ ^ 8 := h3
        calc 10 * (501 * c.S * (s.last + 1)) = (5010 * (s.last + 1)) * c.S := by ring
          _ ≤ τ ^ 8 * c.S := Nat.mul_le_mul_right _ h2
          _ ≤ c.M * c.S := Nat.mul_le_mul_right _ h.huge
      rw [c.dp_eq]
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr (by rw [mul_comm]; exact h1)
    have hdp := dp_le_p c
    have hp100 := p_ge_100 c
    omega
  exact ⟨_, p, _, 1 + 3 * steps s c, htime, r⟩

end Tune

end IterationSec

/-! ## 4. Result (`Press/Result.lean`) -/

section ResultSec

/-- Pillar 1 (`L-bsd-flats-indstep-press-result-v1` / `Press/Result.lean` + `Press/Geo/Strategy.lean`):
constructs `FeedbackAPI` from `TensorPriceLawsProp`, `EucMeshAPI`, `Stamp.API`, and `Scale.DeployAPI`. -/
theorem pressFeedbackProp : PressFeedbackProp := by
  intro hLaws hMesh hStamp hDeploy
  have : Scale.DeployAPI := hDeploy
  exact
    { feedback := fun k _ fail =>
        Tune.large_mono
          (Tune.large_and (Tune.compressed (Geo.technique hLaws hMesh) hStamp k fail)
            (Scale.DeployAPI.large k))
          fun _ _ h => feedback h.1 h.2 }

end ResultSec

end Conjectures.Bsd.UpperSsFlatsBarrierV3.Press
