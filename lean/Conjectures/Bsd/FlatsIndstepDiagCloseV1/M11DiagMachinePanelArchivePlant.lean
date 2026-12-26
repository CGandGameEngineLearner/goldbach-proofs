import Mathlib
import Conjectures.Bsd.FlatsIndstepDiagCloseV1.M10DiagParallelGather

/-!
Diag Machine, Panel, Archive, and Plant for `FlatsIndstepDiagCloseV1`.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/HeckeWeil/Flats/Diag/{Machine,Panel,Archive,Plant}.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.FlatsIndstepDiagCloseV1

open scoped Classical
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.PatchUpperFaithfulV3.V3

namespace Diag

/-! ### Shared arithmetic helpers for Machine/Panel/Archive/Plant -/

def receive_def {α : Type} [Bus α] (fallback : α) (b : Bus.Pin α → Bool) : α :=
  (decode? α b).getD fallback

lemma receive_eq {α : Type} [Bus α] {fallback : α} {b : Bus.Pin α → Bool} {a : α}
    (h : ∀ i, b i = Bus.send a i) : receive_def fallback b = a := by
  simp [receive_def, (decode_eq b a).mpr (funext h)]

lemma receive_gates {α : Type} [Bus α] [Finite (Bus.Pin α)] [Ready α] (fallback : α) :
    Gates (receive_def fallback) (4096 * (1 + width α)) := by
  let S := Bus.Pin α → Bool
  let D0 := Deck.own S
  have hdec := GatesAux.decode (α := α)
  have hgd := CostAux.map (CostAux.pair hdec (CostAux.const D0 fallback)) (GatesAux.getD (α := α))
  exact CostAux.le hgd (by omega)

lemma k_mul_le_s (c : Scale) (a : ℕ) (ha : a ≤ 1024) : a * c.k ≤ c.s := by
  have hk := ScaleAux.k_le_S c
  have hS := ScaleAux.S_ge c; have hdS := ScaleAux.dS_ge c
  have hR := ScaleAux.R_ge c; have hR0 := ScaleAux.R0_ge c; have hM := ScaleAux.M_ge c
  rw [c.s_eq]
  have h1 : a * c.k ≤ 2 ^ 10 * 2 ^ c.dS := by
    rw [← c.S_eq]; have : a ≤ 2 ^ 10 := by omega
    exact Nat.mul_le_mul this hk
  calc a * c.k ≤ 2 ^ 10 * 2 ^ c.dS := h1
    _ = 2 ^ (10 + c.dS) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ c.S := ScaleAux.two_pow_le_two_pow_iff (by omega)

lemma P_div_q_pow2 (c : Scale) :
    c.P / c.q = 2 ^ (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp)) := by
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  rw [ScaleAux.P_pow2 c, ScaleAux.q_pow2 c, Nat.pow_div (by omega) (by decide)]

lemma pageCount_mul_T (c : Scale) : c.pageCount * c.T = 2 * c.k * (c.P / c.q) := by
  unfold Scale.pageCount
  obtain ⟨m, hm⟩ := ScaleAux.q_mul_T_dvd_P c
  have hq : 0 < c.q := ScaleAux.q_pos c
  have hT : 0 < c.T := ScaleAux.T_pos c
  have hPq : c.P / c.q = c.T * m := by
    rw [hm, mul_assoc, Nat.mul_div_cancel_left _ hq]
  rw [hPq, Nat.mul_div_cancel_left _ hT]
  ring

lemma settingLen_pow2 (c : Scale) :
    c.settingLen = 2 ^ (c.h + 10000 * c.dp - 4 * c.S - 8 * c.dJ) := by
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  unfold Scale.settingLen
  rw [ScaleAux.P_pow2 c, c.J_eq, ← pow_mul, mul_comm c.dJ 8,
    Nat.pow_div (by omega) (by decide)]

lemma E_div_J_pow2 (c : Scale) (m : ℕ) (hm : m ≤ 20) :
    c.E / c.J ^ m = 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - m * c.dJ) := by
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hle : m * c.dJ ≤ c.dT + (c.h + 10000 * c.dp - 4 * c.S) := by
    have : m * c.dJ ≤ 20 * c.dJ := Nat.mul_le_mul_right c.dJ hm
    omega
  rw [ScaleAux.E_pow2 c, c.J_eq, ← pow_mul, mul_comm c.dJ m, Nat.pow_div hle (by decide)]

lemma clog_addr_le (c : Scale) : Nat.clog 2 (c.extFill + c.innerFill) ≤ 2 * c.dT := by
  apply ScaleAux.clog_le_of_le_pow
  have h1 : c.extFill + c.innerFill ≤ c.T ^ 2 := by
    unfold Scale.extFill Scale.innerFill
    have hdiv : c.T ^ 2 / c.r ^ shield 2000 ≤ c.T ^ 2 / c.r ^ shield 1000 := by
      apply Nat.div_le_div_left
      · rw [shield_eq, shield_eq]
        exact Nat.pow_le_pow_right (ScaleAux.r_pos c) (by decide)
      · exact pow_pos (ScaleAux.r_pos c) _
    have hle := Nat.div_le_self (c.T ^ 2) (c.r ^ shield 1000)
    omega
  calc c.extFill + c.innerFill ≤ c.T ^ 2 := h1
    _ = 2 ^ (2 * c.dT) := by rw [c.T_eq, ← pow_mul, mul_comm c.dT 2]

lemma H_div_q_pow2 (c : Scale) : c.H / c.q = 2 ^ (20 * c.dp) := by
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdH := c.dH_eq
  rw [c.H_eq, ScaleAux.q_pow2 c, Nat.pow_div (by omega) (by decide)]
  congr 1; omega

lemma H_div_q_pos (c : Scale) : 0 < c.H / c.q := by
  rw [H_div_q_pow2 c]; exact pow_pos (by decide : 0 < 2) _

lemma H_div_q_mul_q (c : Scale) : c.H / c.q * c.q = c.H := by
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdH := c.dH_eq
  rw [H_div_q_pow2 c, ScaleAux.q_pow2 c, ← pow_add, c.H_eq]
  congr 1; omega

lemma T_div_H_pow2 (c : Scale) : c.T / c.H = 2 ^ (c.dT - c.dH) := by
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hdH := c.dH_eq
  rw [c.T_eq, c.H_eq, Nat.pow_div (by omega) (by decide)]

lemma T_div_H_mul (c : Scale) : c.T / c.H * c.H = c.T := by
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hdH := c.dH_eq
  rw [T_div_H_pow2 c, c.H_eq, ← pow_add, c.T_eq]
  congr 1; omega

/-! ### Machine (`Diag/Machine.lean`) -/

def rows (c : Scale) := c.E / c.H / c.J ^ 4
abbrev Row (c : Scale) := Fin (rows c)
abbrev Col (c : Scale) := Fin c.H
abbrev Position (c : Scale) := Row c × Col c
abbrev Base (c : Scale) := Position c → Bool
abbrev Instruction (c : Scale) := Eqn (Position c)
abbrev Software (c : Scale) := Position c → Instruction c
abbrev Control (c : Scale) := Bool × Signed c.shellExp
abbrev Fields (c : Scale) := c.Setting × (c.Slot → c.Addr)
abbrev Display (c : Scale) := Control c × (c.Tick → Fields c)
abbrev Batch (c : Scale) := Fin (c.T / c.H)

lemma rows_pow2 (c : Scale) :
    rows c = 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH - 4 * c.dJ) := by
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  unfold rows
  rw [E_div_H_pow2 c, c.J_eq, ← pow_mul, mul_comm c.dJ 4, Nat.pow_div (by omega) (by decide)]

lemma rows_pos (c : Scale) : 0 < rows c := by
  rw [rows_pow2 c]; exact pow_pos (by decide : 0 < 2) _

lemma rows_mul_H (c : Scale) : rows c * c.H = c.E / c.J ^ 4 := by
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  rw [rows_pow2 c, c.H_eq, ← pow_add, E_div_J_pow2 c 4 (by decide)]
  congr 1; omega

def stripe (c : Scale) : c.Tick ≃ Batch c × Col c :=
  (finCongr (T_div_H_mul c).symm).trans finProdFinEquiv.symm

lemma stripe_gates (c : Scale) : Gates (stripe c) 0 := by
  let S := c.Tick
  let D0 := Deck.own S
  have hv : Cost D0 (fun t : S => t.val) 0 := CostAux.fin_val (CostAux.own S)
  have hdiv : Cost D0 (fun t : S => t.val / c.H) 0 := by
    have h1 := CostAux.map hv (GatesAux.divTwo c.dH)
    exact CostAux.congr (CostAux.le h1 (by omega)) (fun t => by rw [c.H_eq])
  have hmod : Cost D0 (fun t : S => t.val % c.H) 0 := by
    have h1 := CostAux.map hv (GatesAux.modTwo c.dH)
    exact CostAux.congr (CostAux.le h1 (by omega)) (fun t => by rw [c.H_eq])
  have h1 : Cost D0 (fun t : S => (stripe c t).1) 0 :=
    CostAux.fin (fun t => (stripe c t).1.isLt) hdiv
  have h2 : Cost D0 (fun t : S => (stripe c t).2) 0 :=
    CostAux.fin (fun t => (stripe c t).2.isLt) hmod
  exact CostAux.pair h1 h2

def firstCol (c : Scale) : Col c := ⟨0, ScaleAux.H_pos c⟩

def idle (c : Scale) : c.Cmd := ⟨default, fun _ _ => ⟨0, ScaleAux.addr_pos c⟩, default⟩

def idleData (c : Scale) : Fields c := (default, fun _ => ⟨0, ScaleAux.addr_pos c⟩)

lemma width_control_le (c : Scale) : width (Control c) ≤ 2 * c.h := by
  simp only [Control, width_prod, width_bool, SignedAux.width_eq]
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hclog : Nat.clog 2 (2 * c.shellExp + 1) ≤ 2 * c.h - 1 := by
    apply ScaleAux.clog_le_of_le_pow
    unfold Scale.shellExp
    rw [c.r_eq, ← pow_mul, mul_comm c.R 3, ScaleAux.E_pow2 c, ← pow_add]
    have hp : 1 ≤ 2 ^ (3 * c.R + (c.dT + (c.h + 10000 * c.dp - 4 * c.S))) :=
      pow_pos (by decide : 0 < 2) _
    calc 2 * 2 ^ (3 * c.R + (c.dT + (c.h + 10000 * c.dp - 4 * c.S))) + 1
        ≤ 4 * 2 ^ (3 * c.R + (c.dT + (c.h + 10000 * c.dp - 4 * c.S))) := by omega
      _ = 2 ^ (2 + (3 * c.R + (c.dT + (c.h + 10000 * c.dp - 4 * c.S)))) := by rw [pow_add]; ring
      _ ≤ 2 ^ (2 * c.h - 1) := ScaleAux.two_pow_le_two_pow_iff (by omega)
  omega

lemma width_fields_le (c : Scale) : width (Fields c) ≤ c.P / c.J ^ 7 := by
  simp only [Fields, width_prod, width_fun, width_bool, width_fin, Nat.card_fin, mul_one]
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  have hPJ7 : c.P / c.J ^ 7 = 2 ^ (c.h + 10000 * c.dp - 4 * c.S - 7 * c.dJ) := by
    rw [ScaleAux.P_pow2 c, c.J_eq, ← pow_mul, mul_comm c.dJ 7, Nat.pow_div (by omega) (by decide)]
  have h1 : c.settingLen ≤ 2 ^ (c.h + 10000 * c.dp - 4 * c.S - 7 * c.dJ - 1) := by
    rw [settingLen_pow2 c]; exact ScaleAux.two_pow_le_two_pow_iff (by omega)
  have h2 : Nat.card c.Slot * Nat.clog 2 (c.extFill + c.innerFill) ≤
      2 ^ (c.h + 10000 * c.dp - 4 * c.S - 7 * c.dJ - 1) := by
    have hsl : Nat.card c.Slot = 2 * c.k * (c.P / c.q) := by
      rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, pageCount_mul_T c]
    have h2k : 2 * c.k ≤ 2 ^ c.S := by have := k_mul_le_s c 2 (by decide); rwa [c.s_eq] at this
    have haddr : Nat.clog 2 (c.extFill + c.innerFill) ≤ 2 ^ (10001 * c.dp) := by
      have ha := clog_addr_le c
      have : 2 * c.dT ≤ c.h := by omega
      rw [ScaleAux.h_pow2 c] at this
      exact ha.trans (this.trans (ScaleAux.two_pow_le_two_pow_iff (by omega)))
    rw [hsl, P_div_q_pow2 c]
    calc 2 * c.k * 2 ^ (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp)) *
          Nat.clog 2 (c.extFill + c.innerFill)
        ≤ 2 ^ c.S * 2 ^ (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp)) * 2 ^ (10001 * c.dp) := by
          gcongr
      _ = 2 ^ (c.S + (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp)) + 10001 * c.dp) := by
          rw [pow_add, pow_add]
      _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
  rw [hPJ7]
  have hsum : 2 ^ (c.h + 10000 * c.dp - 4 * c.S - 7 * c.dJ - 1) +
      2 ^ (c.h + 10000 * c.dp - 4 * c.S - 7 * c.dJ - 1) =
      2 ^ (c.h + 10000 * c.dp - 4 * c.S - 7 * c.dJ) := by
    rw [← two_mul, ← pow_succ', show c.h + 10000 * c.dp - 4 * c.S - 7 * c.dJ - 1 + 1 =
      c.h + 10000 * c.dp - 4 * c.S - 7 * c.dJ by omega]
  omega

lemma layout_room (c : Scale) :
    Nat.card (Bus.Pin (Control c) ⊕ (Batch c × Bus.Pin (Fields c))) ≤ Nat.card (Row c) := by
  simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin, card_pin]
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  have h1 : width (Control c) ≤ 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH - 4 * c.dJ - 1) := by
    calc width (Control c) ≤ 2 * c.h := width_control_le c
      _ = 2 ^ (1 + 10000 * c.dp) := by rw [ScaleAux.h_pow2 c, pow_add, pow_one]
      _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
  have h2 : c.T / c.H * width (Fields c) ≤
      2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH - 4 * c.dJ - 1) := by
    have hPJ7 : c.P / c.J ^ 7 = 2 ^ (c.h + 10000 * c.dp - 4 * c.S - 7 * c.dJ) := by
      rw [ScaleAux.P_pow2 c, c.J_eq, ← pow_mul, mul_comm c.dJ 7, Nat.pow_div (by omega) (by decide)]
    calc c.T / c.H * width (Fields c)
        ≤ 2 ^ (c.dT - c.dH) * 2 ^ (c.h + 10000 * c.dp - 4 * c.S - 7 * c.dJ) := by
          rw [T_div_H_pow2 c, ← hPJ7]; exact Nat.mul_le_mul_left _ (width_fields_le c)
      _ = 2 ^ (c.dT - c.dH + (c.h + 10000 * c.dp - 4 * c.S - 7 * c.dJ)) := (pow_add 2 _ _).symm
      _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
  rw [rows_pow2 c]
  have hsum : 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH - 4 * c.dJ - 1) +
      2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH - 4 * c.dJ - 1) =
      2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH - 4 * c.dJ) := by
    rw [← two_mul, ← pow_succ', show c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH - 4 * c.dJ - 1 + 1 =
      c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH - 4 * c.dJ by omega]
  omega

def layout (c : Scale) : (Bus.Pin (Control c) ⊕ (Batch c × Bus.Pin (Fields c))) ↪ Row c :=
  embed (layout_room c)

def controlRow (c : Scale) (p : Bus.Pin (Control c)) := layout c (.inl p)

def fieldRow (c : Scale) (i : Batch c) (p : Bus.Pin (Fields c)) := layout c (.inr (i, p))

def location (c : Scale) : Bus.Pin (Display c) ↪ Position c where
  toFun
    | .inl p => (controlRow c p, firstCol c)
    | .inr ⟨t, p⟩ => (fieldRow c (stripe c t).1 p, (stripe c t).2)
  inj' := by
    rintro (p | ⟨t, p⟩) (q | ⟨v, q⟩) e
    all_goals have h := (layout c).injective (congrArg Prod.fst e)
    · cases h; rfl
    · cases h
    · cases h
    · have h' := Sum.inr.inj h
      have c1 := congrArg Prod.fst h'
      have c2 := congrArg Prod.snd e
      have tv : t = v := (stripe c).injective (Prod.ext c1 c2)
      subst v; cases h'; rfl

def control {c : Scale} (d : Base c) : Control c :=
  receive_def default (fun p => d (controlRow c p, firstCol c))

def fields {c : Scale} (d : Base c) (t : c.Tick) : Fields c :=
  receive_def (idleData c) (fun p => d (fieldRow c (stripe c t).1 p, (stripe c t).2))

def display {c : Scale} (d : Base c) : Display c := (control d, fields d)

lemma display_location {c : Scale} (d : Base c) (a : Display c)
    (h : ∀ p, d (location c p) = Bus.send a p) :
    display d = a :=
  Prod.ext (receive_eq fun p => h (.inl p))
    (funext fun t => receive_eq fun p => h (.inr ⟨t, p⟩))

def readout {c : Scale} (v : Display c) : c.Cmd :=
  ⟨fun t => (v.2 t).1, fun t => (v.2 t).2, v.1.2⟩

def sendCmd {c : Scale} (x : Option c.Cmd) : Display c :=
  let d := x.getD (idle c)
  ((x.isSome, d.exponent), fun t => (d.setting t, d.addr t))

def command {c : Scale} (d : Base c) := readout (display d)

def runs {c : Scale} (p : Software c) (d : Base c) : Prop :=
  Sat p d ∧ (control d).1

def machine {c : Scale} (p : Software c) (w : c.Cmd → ℚ) : ℚ :=
  ∑ d, if runs p d then w (command d) else 0

lemma width_display_le (c : Scale) : width (Display c) ≤ c.E / c.J ^ 6 := by
  have hD : width (Display c) = width (Control c) + c.T * width (Fields c) := by
    change width (Control c × (Fin c.T → Fields c)) = _
    rw [width_prod, width_fun, Nat.card_fin]
  rw [hD]
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hPJ7 : c.P / c.J ^ 7 = 2 ^ (c.h + 10000 * c.dp - 4 * c.S - 7 * c.dJ) := by
    rw [ScaleAux.P_pow2 c, c.J_eq, ← pow_mul, mul_comm c.dJ 7, Nat.pow_div (by omega) (by decide)]
  have hc := width_control_le c
  have hf := width_fields_le c
  have ha : width (Control c) ≤ 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 6 * c.dJ - 1) := by
    calc width (Control c) ≤ 2 * c.h := hc
      _ = 2 ^ (1 + 10000 * c.dp) := by rw [ScaleAux.h_pow2 c, pow_add, pow_one]
      _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
  have hb : c.T * width (Fields c) ≤ 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 6 * c.dJ - 1) := by
    calc c.T * width (Fields c) ≤ 2 ^ c.dT * 2 ^ (c.h + 10000 * c.dp - 4 * c.S - 7 * c.dJ) := by
          rw [c.T_eq, ← hPJ7]; exact Nat.mul_le_mul_left _ hf
      _ = 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S - 7 * c.dJ)) := (pow_add 2 _ _).symm
      _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
  rw [E_div_J_pow2 c 6 (by decide)]
  have hsum : 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 6 * c.dJ - 1) +
      2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 6 * c.dJ - 1) =
      2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 6 * c.dJ) := by
    rw [← two_mul, ← pow_succ', show c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 6 * c.dJ - 1 + 1 =
      c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 6 * c.dJ by omega]
  omega

lemma width_cmd_le (c : Scale) : width c.Cmd ≤ c.E / c.J ^ 6 := by
  have h1 : width c.Cmd ≤ width (Display c) := by
    have hL : width c.Cmd =
        c.T * width c.Setting + (c.T * width (c.Slot → c.Addr) + width (Signed c.shellExp)) := by
      change width ((Fin c.T → c.Setting) × (Fin c.T → c.Slot → c.Addr) × Signed c.shellExp) = _
      rw [width_prod, width_prod, width_fun (ι := Fin c.T) (α := c.Setting),
        width_fun (ι := Fin c.T) (α := c.Slot → c.Addr), Nat.card_fin]
    have hR : width (Display c) =
        (1 + width (Signed c.shellExp)) + c.T * (width c.Setting + width (c.Slot → c.Addr)) := by
      change width ((Bool × Signed c.shellExp) × (Fin c.T → c.Setting × (c.Slot → c.Addr))) = _
      rw [width_prod, width_prod, width_bool,
        width_fun (ι := Fin c.T) (α := c.Setting × (c.Slot → c.Addr)), width_prod, Nat.card_fin]
    rw [hL, hR, Nat.mul_add]
    omega
  exact h1.trans (width_display_le c)

lemma sendCmd_gates {c : Scale} : Gates (sendCmd (c := c)) (4 * width c.Cmd) := by
  let S := Option c.Cmd
  let D0 := Deck.own S
  let dF : S → c.Cmd := fun x => x.getD (idle c)
  have hd : Cost D0 dF (4 * width c.Cmd) :=
    CostAux.le (CostAux.map (CostAux.pair (CostAux.own S) (CostAux.const D0 (idle c))) GatesAux.getD) (by omega)
  let D1 := deckAdd D0 dF
  have his : Cost D1 (fun x : S => x.isSome) 0 :=
    CostAux.weaken (CostAux.map (CostAux.own S) GatesAux.isSome) dF
  have hde : Cost D1 (fun x : S => Scale.cmdEquiv c (dF x)) 0 := CostAux.last D0 dF
  have hset : Cost D1 (fun x : S => (dF x).setting) 0 := CostAux.fst hde
  have haddr : Cost D1 (fun x : S => (dF x).addr) 0 := CostAux.fst (CostAux.snd hde)
  have hexp : Cost D1 (fun x : S => (dF x).exponent) 0 := CostAux.snd (CostAux.snd hde)
  have htf : Cost D1 (fun (x : S) (t : c.Tick) => ((dF x).setting t, (dF x).addr t)) 0 := by
    have hpi : Cost D1 (fun (x : S) (t : c.Tick) => ((dF x).setting t, (dF x).addr t)) (∑ _t : c.Tick, 0) :=
      CostAux.pi fun t => CostAux.pair (CostAux.eval hset t) (CostAux.eval haddr t)
    exact CostAux.le hpi (by simp)
  exact CostAux.le (CostAux.bind hd (CostAux.pair (CostAux.pair his hexp) htf)) (by omega)

theorem load_plan {c : Scale} (u : c.Plan) :
    ∃ p : Software c, ∀ w, machine p w = ∑ b, (u.cmd b).elim 0 w := by
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hEJ65 : 5 * (c.E / c.J ^ 6) ≤ c.E / c.J ^ 5 := by
    rw [E_div_J_pow2 c 6 (by decide), E_div_J_pow2 c 5 (by decide)]
    calc 5 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 6 * c.dJ)
        ≤ 2 ^ 3 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 6 * c.dJ) := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ (3 + (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 6 * c.dJ)) := (pow_add 2 _ _).symm
      _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
  have cost : Gates (fun b => sendCmd (u.cmd b)) (c.E / c.J ^ 5) := by
    have h1 := CostAux.map u.gates (sendCmd_gates (c := c))
    have hw := width_cmd_le c
    refine CostAux.le h1 ?_
    unfold Scale.planCost at *
    omega
  have hroom : width (Display c) + (u.bits + c.E / c.J ^ 5) ≤ Nat.card (Position c) := by
    have hpos : Nat.card (Position c) = c.E / c.J ^ 4 := by
      simp only [Position, Row, Col, Nat.card_prod, Nat.card_fin, rows_mul_H c]
    have hwD : width (Display c) ≤ c.E / c.J ^ 6 := width_display_le c
    have hub : u.bits ≤ c.E / c.J ^ 6 := u.small
    have hEJ54 : 3 * (c.E / c.J ^ 5) ≤ c.E / c.J ^ 4 := by
      rw [E_div_J_pow2 c 5 (by decide), E_div_J_pow2 c 4 (by decide)]
      calc 3 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 5 * c.dJ)
          ≤ 2 ^ 2 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 5 * c.dJ) := Nat.mul_le_mul_right _ (by decide)
        _ = 2 ^ (2 + (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 5 * c.dJ)) := (pow_add 2 _ _).symm
        _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
    rw [hpos]
    omega
  obtain ⟨p, h⟩ := program cost hroom (location c) display display_location
  refine ⟨p, fun w => ?_⟩
  specialize h (fun v => if v.1.1 then w (readout v) else 0)
  unfold machine
  refine Eq.trans ?_ (h.trans ?_)
  · apply Finset.sum_congr rfl
    intro d _
    by_cases ok : Sat p d <;> simp [ok, runs, display, command]
    split <;> simp_all
  · apply Finset.sum_congr rfl
    intro b _
    cases u.cmd b <;> rfl

/-! ### Panel (`Diag/Panel.lean`) -/

def checkColumn {c : Scale} (d : Base c) (l : Col c) (p : Row c → Instruction c) : Prop :=
  ∀ r, d (r, l) = (p r).2 (d (p r).1.1) (d (p r).1.2)

lemma checkColumn_iff {c : Scale} (p : Software c) (d : Base c) :
    (∀ l, checkColumn d (laneCode c l) (fun r => p (r, laneCode c l))) ↔ Sat p d := by
  constructor
  · rintro h ⟨r, i⟩
    obtain ⟨l, rfl⟩ := (laneCode c).surjective i
    exact h l r
  · exact fun h _ _ => h _

def pullFields {c : Scale} (d : Base c) (ts : Batch c → c.Tick) : Batch c → Fields c :=
  fun i => fields d (ts i)

def tableOf {c : Scale} {σ : Type} (db : σ × c.Lane → Row c → Bool) (t : σ) : Base c :=
  fun i => db (t, (laneCode c).symm i.2) i.1

lemma gatherPrice_rows_le (c : Scale) {N W : ℕ}
    (hN : N ≤ 4 * rows c) (hW : W ≤ 4 * c.h) :
    gatherPrice c N W ≤ c.E / c.H / 4 := by
  unfold gatherPrice
  rw [shield_eq]
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  have h1N : 1 + N ≤ 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH - 4 * c.dJ + 3) := by
    have hr1 : 1 ≤ rows c := rows_pos c
    calc 1 + N ≤ 8 * rows c := by omega
      _ = 2 ^ 3 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH - 4 * c.dJ) := by rw [rows_pow2 c]; ring
      _ = 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH - 4 * c.dJ + 3) := by rw [← pow_add, add_comm]
  have hclogN : Nat.clog 2 N ≤ 2 * c.h := by
    apply ScaleAux.clog_le_of_le_pow
    exact (Nat.le_add_left N 1).trans (h1N.trans (ScaleAux.two_pow_le_two_pow_iff (by omega)))
  have hM1 : 1 + c.dH + Nat.clog 2 N ≤ 2 ^ (10003 * c.dp) := by
    have : 1 + c.dH + Nat.clog 2 N ≤ 4 * c.h := by omega
    calc _ ≤ 4 * c.h := this
      _ = 2 ^ (2 + 10000 * c.dp) := by rw [ScaleAux.h_pow2 c, pow_add]; ring
      _ ≤ 2 ^ (10003 * c.dp) := ScaleAux.two_pow_le_two_pow_iff (by omega)
  have hW1 : 1 + c.dH + Nat.clog 2 N + W ≤ 2 ^ (10004 * c.dp) := by
    have : 1 + c.dH + Nat.clog 2 N + W ≤ 8 * c.h := by omega
    calc _ ≤ 8 * c.h := this
      _ = 2 ^ (3 + 10000 * c.dp) := by rw [ScaleAux.h_pow2 c, pow_add]; ring
      _ ≤ 2 ^ (10004 * c.dp) := ScaleAux.two_pow_le_two_pow_iff (by omega)
  rw [E_div_H_pow2 c, show (4 : ℕ) = 2 ^ 2 by decide, Nat.pow_div (by omega) (by decide)]
  calc 2 ^ 400 * (1 + N) * (1 + c.dH + Nat.clog 2 N) ^ 3 * (1 + c.dH + Nat.clog 2 N + W)
      ≤ 2 ^ 400 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH - 4 * c.dJ + 3) *
        (2 ^ (10003 * c.dp)) ^ 3 * 2 ^ (10004 * c.dp) := by gcongr
    _ = 2 ^ (400 + (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH - 4 * c.dJ + 3) +
        3 * (10003 * c.dp) + 10004 * c.dp) := by
        rw [← pow_mul, mul_comm (10003 * c.dp) 3]; simp only [← pow_add]
    _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)

lemma width_row_le (c : Scale) : width (Row c) ≤ 2 * c.h := by
  rw [width_fin]
  apply ScaleAux.clog_le_of_le_pow
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  rw [rows_pow2 c]
  exact ScaleAux.two_pow_le_two_pow_iff (by omega)

lemma control_cost {c : Scale} {σ : Type} {D : Deck (σ × c.Lane)} [Slides D]
    {db : σ × c.Lane → Row c → Bool} {k : ℕ} (hd : Cost D db k) :
    Cost D (fun s => control (tableOf db s.1)) (k + c.E / c.H) := by
  refine CostAux.bind hd ?_
  let D1 := deckAdd D db
  have hg := gather_cost (D := D1) (CostAux.last D db)
    (CostAux.const D1 (fun p : Bus.Pin (Control c) => (controlRow c p, firstCol c)))
  have hrec := CostAux.map hg (receive_gates (α := Control c) default)
  refine CostAux.le hrec ?_
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  have hwc := width_control_le c
  have hwr := width_row_le c
  have hgp : gatherPrice c (Nat.card (Row c) + Nat.card (Bus.Pin (Control c))) (width (Row c) + width Bool) ≤
      c.E / c.H / 4 := by
    apply gatherPrice_rows_le c
    · rw [Nat.card_fin, card_pin]
      have : 2 * c.h ≤ rows c := by
        rw [rows_pow2 c]
        calc 2 * c.h = 2 ^ (1 + 10000 * c.dp) := by rw [ScaleAux.h_pow2 c, pow_add, pow_one]
          _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
      omega
    · rw [width_bool]; have := ScaleAux.h_pos c; omega
  have hr2 : 4096 * (1 + width (Control c)) ≤ c.E / c.H / 4 := by
    rw [E_div_H_pow2 c, show (4 : ℕ) = 2 ^ 2 by decide, Nat.pow_div (by omega) (by decide)]
    have : 4096 * (1 + width (Control c)) ≤ 2 ^ 14 * c.h := by have := ScaleAux.h_pos c; omega
    calc _ ≤ 2 ^ 14 * 2 ^ (10000 * c.dp) := by rwa [ScaleAux.h_pow2 c] at this
      _ = 2 ^ (14 + 10000 * c.dp) := (pow_add 2 _ _).symm
      _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
  omega

lemma evalBool2_gates : Gates (fun q : (Bool → Bool → Bool) × Bool × Bool => q.1 q.2.1 q.2.2) 32 := by
  let S := (Bool → Bool → Bool) × Bool × Bool
  let D0 := Deck.own S
  have hf : Cost D0 (fun q : S => q.1) 0 := CostAux.fst (CostAux.own S)
  have ha : Cost D0 (fun q : S => q.2.1 = true) 0 :=
    CostAux.map (CostAux.fst (CostAux.snd (CostAux.own S))) GatesAux.true_eq
  have hb : Cost D0 (fun q : S => q.2.2 = true) 0 :=
    CostAux.map (CostAux.snd (CostAux.snd (CostAux.own S))) GatesAux.true_eq
  have htt := CostAux.eval (CostAux.eval hf true) true
  have htf := CostAux.eval (CostAux.eval hf true) false
  have hft := CostAux.eval (CostAux.eval hf false) true
  have hff := CostAux.eval (CostAux.eval hf false) false
  have ht := CostAux.itePin hb htt htf
  have hf' := CostAux.itePin hb hft hff
  have hres := CostAux.itePin ha ht hf'
  rw [width_bool] at hres
  refine CostAux.congr (CostAux.le hres (by omega)) (fun q => ?_)
  cases q.2.1 <;> cases q.2.2 <;> rfl

lemma checkColumn_cost {c : Scale} {σ : Type} {D : Deck (σ × c.Lane)} [Slides D]
    {db : σ × c.Lane → Row c → Bool} {p : σ × c.Lane → Row c → Instruction c} {k k' : ℕ}
    (hd : Cost D db k) (hp : Cost D p k') :
    Cost D (fun s => checkColumn (tableOf db s.1) (pid s) (p s))
      (k + (k' + c.E / c.H)) := by
  refine CostAux.bind hd (CostAux.bind (CostAux.weaken hp db) ?_)
  let D2 := deckAdd (deckAdd D db) p
  have hd2 : Cost D2 db 0 := CostAux.weaken (CostAux.last D db) p
  have hp2 : Cost D2 p 0 := CostAux.last (deckAdd D db) p
  have hreqA : Cost D2 (fun (s : σ × c.Lane) (r : Row c) => (r, pid s)) 0 := by
    have hpi : Cost D2 (fun (s : σ × c.Lane) (r : Row c) => (r, pid s)) (∑ _r : Row c, 0) :=
      CostAux.pi fun r => CostAux.pair (CostAux.const D2 r) (Slides.pid_cost (D := D2))
    exact CostAux.le hpi (by simp)
  have hreqB : Cost D2 (fun (s : σ × c.Lane) (r : Row c) => (p s r).1.1) 0 := by
    have hpi : Cost D2 (fun (s : σ × c.Lane) (r : Row c) => (p s r).1.1) (∑ _r : Row c, 0) :=
      CostAux.pi fun r => CostAux.fst (CostAux.fst (CostAux.eval hp2 r))
    exact CostAux.le hpi (by simp)
  have hreqD : Cost D2 (fun (s : σ × c.Lane) (r : Row c) => (p s r).1.2) 0 := by
    have hpi : Cost D2 (fun (s : σ × c.Lane) (r : Row c) => (p s r).1.2) (∑ _r : Row c, 0) :=
      CostAux.pi fun r => CostAux.snd (CostAux.fst (CostAux.eval hp2 r))
    exact CostAux.le hpi (by simp)
  let aF := fun s => gather db s (fun r => (r, pid s))
  let bF := fun s => gather db s (fun r => (p s r).1.1)
  let dF := fun s => gather db s (fun r => (p s r).1.2)
  have ha := gather_cost hd2 hreqA
  have hb := gather_cost hd2 hreqB
  have hd' := gather_cost hd2 hreqD
  let D5 := deckAdd (deckAdd (deckAdd D2 aF) bF) dF
  have ha5 : Cost D5 aF 0 := CostAux.weaken (CostAux.weaken (CostAux.last D2 aF) bF) dF
  have hb5 : Cost D5 bF 0 := CostAux.weaken (CostAux.last _ bF) dF
  have hd5 : Cost D5 dF 0 := CostAux.last _ dF
  have hp5 : Cost D5 p 0 := CostAux.weaken (CostAux.weaken (CostAux.weaken hp2 aF) bF) dF
  have hchk_pi : Cost D5 (fun (s : σ × c.Lane) (r : Row c) => aF s r = (p s r).2 (bF s r) (dF s r))
      (∑ _r : Row c, 34) := by
    refine CostAux.pi fun r => ?_
    have hev := CostAux.map
      (CostAux.pair (CostAux.snd (CostAux.eval hp5 r))
        (CostAux.pair (CostAux.eval hb5 r) (CostAux.eval hd5 r)))
      evalBool2_gates
    have heq := CostAux.map (CostAux.pair (CostAux.eval ha5 r) hev) (GatesAux.eq_pin (α := Bool))
    rw [width_bool] at heq
    exact CostAux.le heq (by omega)
  have hall := CostAux.map hchk_pi (GatesAux.allFin (ι := Row c))
  have htot := CostAux.bind ha (CostAux.bind (CostAux.weaken hb aF)
    (CostAux.bind (CostAux.weaken (CostAux.weaken hd' aF) bF) hall))
  refine CostAux.congr (CostAux.le htot ?_) (fun s => ?_)
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.card_fin]
    have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
    have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
    have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
    have hdH := c.dH_eq
    have hwr := width_row_le c
    have hgp : gatherPrice c (rows c + rows c) (width (Row c) + width Bool) ≤
        c.E / c.H / 4 := by
      apply gatherPrice_rows_le c
      · omega
      · rw [width_bool]; have := ScaleAux.h_pos c; omega
    have h35 : rows c * 34 + rows c ≤ c.E / c.H / 4 := by
      rw [rows_pow2 c, E_div_H_pow2 c, show (4 : ℕ) = 2 ^ 2 by decide, Nat.pow_div (by omega) (by decide)]
      calc _ = 35 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH - 4 * c.dJ) := by ring
        _ ≤ 2 ^ 6 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH - 4 * c.dJ) := Nat.mul_le_mul_right _ (by decide)
        _ = 2 ^ (6 + (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH - 4 * c.dJ)) := (pow_add 2 _ _).symm
        _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
    omega
  · rfl

lemma pullFields_cost {c : Scale} {σ : Type} {D : Deck (σ × c.Lane)} [Slides D]
    {db : σ × c.Lane → Row c → Bool} {ts : σ × c.Lane → Batch c → c.Tick} {k k' : ℕ}
    (hd : Cost D db k) (ht : Cost D ts k') :
    Cost D (fun s => pullFields (tableOf db s.1) (ts s)) (k + (k' + c.E / c.H)) := by
  let _ : NeZero (c.extFill + c.innerFill) := ⟨(ScaleAux.addr_pos c).ne'⟩
  let _ : Ready c.Addr := inferInstance
  let _ : Ready (c.Slot → c.Addr) := readyPi
  let _ : Ready c.Setting := readyPi
  let _ : Ready (Fields c) := readyProd
  refine CostAux.bind hd (CostAux.bind (CostAux.weaken ht db) ?_)
  let D2 := deckAdd (deckAdd D db) ts
  have hd2 : Cost D2 db 0 := CostAux.weaken (CostAux.last D db) ts
  have ht2 : Cost D2 ts 0 := CostAux.last (deckAdd D db) ts
  have hdata : Cost D2 (fun (s : σ × c.Lane) (i : Batch c) (p : Bus.Pin (Fields c)) => db s (fieldRow c i p)) 0 := by
    have hpi : Cost D2 (fun (s : σ × c.Lane) (i : Batch c) (p : Bus.Pin (Fields c)) => db s (fieldRow c i p))
        (∑ _i : Batch c, 0) :=
      CostAux.pi fun i => by
        have h1 : Cost D2 (fun (s : σ × c.Lane) (p : Bus.Pin (Fields c)) => db s (fieldRow c i p))
            (tally (fun _ : Bus.Pin (Fields c) => 0)) :=
          CostAux.pi' _ _ fun p => CostAux.eval hd2 (fieldRow c i p)
        rwa [tally_zero] at h1
    exact CostAux.le hpi (by simp)
  have hreq : Cost D2 (fun (s : σ × c.Lane) (i : Batch c) => stripe c (ts s i)) 0 := by
    have hpi : Cost D2 (fun (s : σ × c.Lane) (i : Batch c) => stripe c (ts s i)) (∑ _i : Batch c, 0) :=
      CostAux.pi fun i => CostAux.le (CostAux.map (CostAux.eval ht2 i) (stripe_gates c)) (by omega)
    exact CostAux.le hpi (by simp)
  let bF := fun s => gather (fun t i p => db t (fieldRow c i p)) s (fun i => stripe c (ts s i))
  have hb := gather_cost hdata hreq
  have hout : Cost (deckAdd D2 bF) (fun (s : σ × c.Lane) (i : Batch c) => receive_def (idleData c) (bF s i))
      (∑ _i : Batch c, 4096 * (1 + width (Fields c))) :=
    CostAux.pi fun i => CostAux.le (CostAux.map (CostAux.eval (CostAux.last D2 bF) i) (receive_gates (idleData c))) (by omega)
  have htot := CostAux.bind hb hout
  refine CostAux.congr (CostAux.le htot ?_) (fun s => rfl)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, zero_add]
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  have hPJ7 : c.P / c.J ^ 7 = 2 ^ (c.h + 10000 * c.dp - 4 * c.S - 7 * c.dJ) := by
    rw [ScaleAux.P_pow2 c, c.J_eq, ← pow_mul, mul_comm c.dJ 7, Nat.pow_div (by omega) (by decide)]
  have hwf := width_fields_le c
  have hEH2 : c.E / c.H / 2 = 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH - 1) := by
    rw [E_div_H_pow2 c]
    have ha : c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH =
        (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH - 1) + 1 := by omega
    conv_lhs => rw [ha, pow_succ]
    exact Nat.mul_div_cancel _ (by decide)
  have hgp : gatherPrice c (Nat.card (Batch c) + Nat.card (Batch c))
      (width (Batch c) + width (Bus.Pin (Fields c) → Bool)) ≤ c.E / c.H / 2 := by
    unfold gatherPrice
    rw [shield_eq, Nat.card_fin, width_fin, width_fun, width_bool, card_pin, mul_one]
    have h1N : 1 + (c.T / c.H + c.T / c.H) ≤ 2 ^ (c.dT - c.dH + 2) := by
      rw [T_div_H_pow2 c]
      have hp : 1 ≤ 2 ^ (c.dT - c.dH) := pow_pos (by decide : 0 < 2) _
      calc 1 + (2 ^ (c.dT - c.dH) + 2 ^ (c.dT - c.dH)) ≤ 4 * 2 ^ (c.dT - c.dH) := by omega
        _ = 2 ^ (c.dT - c.dH + 2) := by rw [pow_add]; ring
    have hclog : Nat.clog 2 (c.T / c.H + c.T / c.H) ≤ c.dT := by
      apply ScaleAux.clog_le_of_le_pow
      exact (Nat.le_add_left _ 1).trans (h1N.trans (ScaleAux.two_pow_le_two_pow_iff (by omega)))
    have hclogB : Nat.clog 2 (c.T / c.H) ≤ c.dT := by
      rw [T_div_H_pow2 c, Nat.clog_pow 2 _ (by decide)]; omega
    have hM1 : 1 + c.dH + Nat.clog 2 (c.T / c.H + c.T / c.H) ≤ 2 ^ (10002 * c.dp) := by
      have : 1 + c.dH + Nat.clog 2 (c.T / c.H + c.T / c.H) ≤ c.h := by omega
      rw [ScaleAux.h_pow2 c] at this
      exact this.trans (ScaleAux.two_pow_le_two_pow_iff (by omega))
    have hW1 : 1 + c.dH + Nat.clog 2 (c.T / c.H + c.T / c.H) + (Nat.clog 2 (c.T / c.H) + width (Fields c)) ≤
        2 ^ (c.h + 10000 * c.dp - 4 * c.S - 7 * c.dJ + 2) := by
      have ha : 1 + c.dH + Nat.clog 2 (c.T / c.H + c.T / c.H) + Nat.clog 2 (c.T / c.H) ≤
          2 ^ (c.h + 10000 * c.dp - 4 * c.S - 7 * c.dJ) := by
        have : 1 + c.dH + Nat.clog 2 (c.T / c.H + c.T / c.H) + Nat.clog 2 (c.T / c.H) ≤ c.h := by omega
        rw [ScaleAux.h_pow2 c] at this
        exact this.trans (ScaleAux.two_pow_le_two_pow_iff (by omega))
      rw [hPJ7] at hwf
      calc _ ≤ 2 ^ (c.h + 10000 * c.dp - 4 * c.S - 7 * c.dJ) +
            2 ^ (c.h + 10000 * c.dp - 4 * c.S - 7 * c.dJ) := by omega
        _ = 2 ^ (c.h + 10000 * c.dp - 4 * c.S - 7 * c.dJ + 1) := by rw [pow_succ, mul_two]
        _ ≤ 2 ^ (c.h + 10000 * c.dp - 4 * c.S - 7 * c.dJ + 2) := ScaleAux.two_pow_le_two_pow_iff (by omega)
    rw [hEH2]
    calc _ ≤ 2 ^ 400 * 2 ^ (c.dT - c.dH + 2) * (2 ^ (10002 * c.dp)) ^ 3 *
            2 ^ (c.h + 10000 * c.dp - 4 * c.S - 7 * c.dJ + 2) := by gcongr
      _ = 2 ^ (400 + (c.dT - c.dH + 2) + 3 * (10002 * c.dp) +
            (c.h + 10000 * c.dp - 4 * c.S - 7 * c.dJ + 2)) := by
            rw [← pow_mul, mul_comm (10002 * c.dp) 3]; simp only [← pow_add]
      _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
  have hout_le : c.T / c.H * (4096 * (1 + width (Fields c))) ≤ c.E / c.H / 2 := by
    rw [T_div_H_pow2 c, hEH2]
    rw [hPJ7] at hwf
    have hp : 1 ≤ 2 ^ (c.h + 10000 * c.dp - 4 * c.S - 7 * c.dJ) := pow_pos (by decide : 0 < 2) _
    have h1w : 1 + width (Fields c) ≤ 2 ^ 1 * 2 ^ (c.h + 10000 * c.dp - 4 * c.S - 7 * c.dJ) := by omega
    calc 2 ^ (c.dT - c.dH) * (4096 * (1 + width (Fields c)))
        ≤ 2 ^ (c.dT - c.dH) * (2 ^ 12 * (2 ^ 1 * 2 ^ (c.h + 10000 * c.dp - 4 * c.S - 7 * c.dJ))) := by
          gcongr; decide
      _ = 2 ^ (c.dT - c.dH + 13 + (c.h + 10000 * c.dp - 4 * c.S - 7 * c.dJ)) := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
  omega

/-! ### Archive (`Diag/Archive.lean`) -/

def per (c : Scale) := c.extFill / (c.H / c.q)
def privatePer (c : Scale) := c.innerFill / (c.H / c.q)
abbrev Surface (c : Scale) := c.Page × Fin (per c)
abbrev Hidden (c : Scale) := c.Page × Fin (privatePer c)
abbrev Band (c : Scale) := Fin (per c + privatePer c)

lemma per_mul (c : Scale) : per c * (c.H / c.q) = c.extFill := by
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c
  apply Nat.div_mul_cancel
  unfold Scale.extFill
  apply Nat.dvd_sub
  · rw [H_div_q_pow2 c, c.T_eq, ← pow_mul, mul_comm c.dT 2]
    exact pow_dvd_pow 2 (by omega)
  · rw [H_div_q_pow2 c, shield_eq, c.T_eq, c.r_eq, ← pow_mul, mul_comm c.dT 2,
      ← pow_mul, mul_comm c.R 1000, Nat.pow_div (by omega) (by decide)]
    exact pow_dvd_pow 2 (by omega)

lemma privatePer_mul (c : Scale) : privatePer c * (c.H / c.q) = c.innerFill := by
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c
  apply Nat.div_mul_cancel
  unfold Scale.innerFill
  rw [H_div_q_pow2 c, shield_eq, c.T_eq, c.r_eq, ← pow_mul, mul_comm c.dT 2,
    ← pow_mul, mul_comm c.R 2000, Nat.pow_div (by omega) (by decide)]
  exact pow_dvd_pow 2 (by omega)

lemma per_pos (c : Scale) : 0 < per c := by
  have h1 := per_mul c
  have h2 := ScaleAux.extFill_pos c
  by_contra! h0
  rw [Nat.le_zero.mp h0, zero_mul] at h1
  omega

def surface (c : Scale) : Fin c.extFill ≃ Fin (per c) × c.Slice :=
  (finCongr (per_mul c).symm).trans finProdFinEquiv.symm

def hidden (c : Scale) : Fin c.innerFill ≃ Fin (privatePer c) × c.Slice :=
  (finCongr (privatePer_mul c).symm).trans finProdFinEquiv.symm

def ports (c : Scale) : c.Outer ≃ Surface c × c.Slice :=
  ((Equiv.refl _).prodCongr (surface c)).trans (Equiv.prodAssoc ..).symm

def sockets (c : Scale) : c.Inner ≃ Hidden c × c.Slice :=
  ((Equiv.refl _).prodCongr (hidden c)).trans (Equiv.prodAssoc ..).symm

def plaza (c : Scale) := (ports c).toEmbedding

def chunks {c : Scale} {I R : Type} (e : I ≃ R × c.Slice) (u : c.Unlane) :
    (c.Lane → R → Bool) ≃ (I → Bits c.q) where
  toFun y i j := y (u.symm ((e i).2, j)) (e i).1
  invFun x l r := x (e.symm (r, (u l).1)) (u l).2
  left_inv y := by funext; simp
  right_inv x := by funext; simp

def scratch {c : Scale} (u : c.Unlane) : (c.Lane → Hidden c → Bool) ≃ c.Scratch :=
  chunks (sockets c) u

def face {c : Scale} (u : c.Unlane) : (c.Lane → Surface c → Bool) ≃ c.Exterior :=
  chunks (ports c) u

lemma pick_face {c : Scale} (u : c.Unlane) (x : c.Exterior) (r : Surface c) (l : c.Lane) :
    pick (plaza c) u x r l = (face u).symm x l r := by
  let i := (ports c).symm (r, (u l).1)
  have hi : plaza c i = (r, (u l).1) := (ports c).apply_symm_apply _
  unfold pick
  rw [← hi, (plaza c).injective.extend_apply]; rfl

def archive {c : Scale} (u : c.Unlane) (x : c.Exterior) (y : c.Lane → Hidden c → Bool)
    (l : c.Lane) (p : c.Page) : Band c → Bool :=
  Fin.append (fun r => (face u).symm x l (p, r)) (fun r => y l (p, r))

def segment {c : Scale} (a : c.Addr) : Band c × c.Slice :=
  if h : a.val < c.extFill then
    let z := surface c ⟨a.val, h⟩
    (Fin.castAdd _ z.1, z.2)
  else
    let z := hidden c ⟨a.val - c.extFill, by omega⟩
    (Fin.natAdd _ z.1, z.2)

lemma fetch_archive {c : Scale} (u : c.Unlane) (x : c.Exterior) (y : c.Lane → Hidden c → Bool)
    (p : c.Page) (a : c.Addr) (i : Fin c.q) :
    Scale.fetch x (scratch u y) p a i =
      archive u x y (u.symm ((segment a).2, i)) p (segment a).1 := by
  induction a using Fin.addCases with
  | left j =>
    simp [segment, archive, Scale.fetch]
    exact (congrFun (congrFun ((face u).apply_symm_apply x) (p, j)) i).symm
  | right j =>
    simp [segment, archive, Scale.fetch]
    rfl

private lemma span_addr_val_le (c : Scale) : span (fun a : c.Addr => a.val) ≤ 2 * c.dT :=
  span_le_of_lt (fun a => a.isLt.trans_le
    ((Nat.le_pow_clog (by decide : 1 < 2) _).trans (ScaleAux.two_pow_le_two_pow_iff (clog_addr_le c))))

private lemma span_extFill_le (c : Scale) : span (fun _ : c.Addr => c.extFill) ≤ 2 * c.dT :=
  span_le_of_lt (fun _ => (Nat.lt_add_of_pos_right (by
    have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
    have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
    have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c
    unfold Scale.innerFill; rw [shield_eq, c.T_eq, c.r_eq, ← pow_mul, mul_comm c.dT 2,
      ← pow_mul, mul_comm c.R 2000, Nat.pow_div (by omega) (by decide)]
    exact pow_pos (by decide : 0 < 2) _)).trans_le
    ((Nat.le_pow_clog (by decide : 1 < 2) _).trans (ScaleAux.two_pow_le_two_pow_iff (clog_addr_le c))))

private lemma segment_left_cost {c : Scale} :
    Cost (deckPull (Deck.own c.Addr) (Subtype.val : {a : c.Addr // a.val < c.extFill} → c.Addr))
      (fun w : {a : c.Addr // a.val < c.extFill} =>
        let z := surface c ⟨w.1.val, w.2⟩
        (Fin.castAdd (privatePer c) z.1, z.2)) 0 := by
  let S1 := {a : c.Addr // a.val < c.extFill}
  let D1 := deckPull (Deck.own c.Addr) (Subtype.val : S1 → c.Addr)
  have hv : Cost D1 (fun w : S1 => w.1.val) 0 := CostAux.pull (CostAux.fin_val (CostAux.own c.Addr)) Subtype.val
  have hdiv : Cost D1 (fun w : S1 => w.1.val / (c.H / c.q)) 0 := by
    have h1 := CostAux.map hv (GatesAux.divTwo (20 * c.dp))
    exact CostAux.congr (CostAux.le h1 (by omega)) (fun w => by rw [H_div_q_pow2 c])
  have hmod : Cost D1 (fun w : S1 => w.1.val % (c.H / c.q)) 0 := by
    have h1 := CostAux.map hv (GatesAux.modTwo (20 * c.dp))
    exact CostAux.congr (CostAux.le h1 (by omega)) (fun w => by rw [H_div_q_pow2 c])
  have hlt1 : ∀ w : S1, w.1.val / (c.H / c.q) < per c + privatePer c := fun w => by
    have h1 : w.1.val / (c.H / c.q) < per c := by
      rw [Nat.div_lt_iff_lt_mul (H_div_q_pos c), per_mul c]; exact w.2
    omega
  have hlt2 : ∀ w : S1, w.1.val % (c.H / c.q) < c.H / c.q := fun w =>
    Nat.mod_lt _ (H_div_q_pos c)
  refine CostAux.congr (CostAux.pair (CostAux.fin hlt1 hdiv) (CostAux.fin hlt2 hmod)) (fun w => ?_)
  apply Prod.ext <;> apply Fin.ext <;> simp [surface, finProdFinEquiv]

private lemma segment_right_cost {c : Scale} :
    Cost (deckPull (Deck.own c.Addr) (Subtype.val : {a : c.Addr // ¬a.val < c.extFill} → c.Addr))
      (fun w : {a : c.Addr // ¬a.val < c.extFill} =>
        let z := hidden c ⟨w.1.val - c.extFill, by omega⟩
        (Fin.natAdd (per c) z.1, z.2)) (128 * c.dT) := by
  let S2 := {a : c.Addr // ¬a.val < c.extFill}
  let D2 := deckPull (Deck.own c.Addr) (Subtype.val : S2 → c.Addr)
  have hspE := span_extFill_le c
  have hsp1 : span (fun w : S2 => w.1.val) ≤ 2 * c.dT :=
    span_le_of_lt (fun w => w.1.isLt.trans_le
      ((Nat.le_pow_clog (by decide : 1 < 2) _).trans (ScaleAux.two_pow_le_two_pow_iff (clog_addr_le c))))
  have hsp2 : span (fun _ : S2 => c.extFill) ≤ 2 * c.dT :=
    span_le_of_lt (fun _ =>
      (span_lt (fun _ : c.Addr => c.extFill) ⟨0, ScaleAux.addr_pos c⟩).trans_le
        (ScaleAux.two_pow_le_two_pow_iff hspE))
  have hv : Cost D2 (fun w : S2 => w.1.val) 0 := CostAux.pull (CostAux.fin_val (CostAux.own c.Addr)) Subtype.val
  have hsub : Cost D2 (fun w : S2 => w.1.val - c.extFill) (32 * c.dT) :=
    CostAux.le (CostAux.subNat hv (CostAux.const D2 c.extFill)) (by omega)
  have hdiv : Cost D2 (fun w : S2 => (w.1.val - c.extFill) / (c.H / c.q)) (32 * c.dT) := by
    have h1 := CostAux.map hsub (GatesAux.divTwo (20 * c.dp))
    exact CostAux.congr (CostAux.le h1 (by omega)) (fun w => by rw [H_div_q_pow2 c])
  have hmod : Cost D2 (fun w : S2 => (w.1.val - c.extFill) % (c.H / c.q)) (32 * c.dT) := by
    have h1 := CostAux.map hsub (GatesAux.modTwo (20 * c.dp))
    exact CostAux.congr (CostAux.le h1 (by omega)) (fun w => by rw [H_div_q_pow2 c])
  have hsp3 : span (fun _ : S2 => per c) ≤ 2 * c.dT :=
    span_le_of_lt (fun _ =>
      ((Nat.div_le_self _ _).trans_lt (span_lt (fun _ : c.Addr => c.extFill) ⟨0, ScaleAux.addr_pos c⟩)).trans_le
        (ScaleAux.two_pow_le_two_pow_iff hspE))
  have hsp4 : span (fun w : S2 => (w.1.val - c.extFill) / (c.H / c.q)) ≤ 2 * c.dT :=
    span_le_of_lt (fun w => ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)).trans_lt
      (w.1.isLt.trans_le ((Nat.le_pow_clog (by decide : 1 < 2) _).trans (ScaleAux.two_pow_le_two_pow_iff (clog_addr_le c)))))
  have hadd : Cost D2 (fun w : S2 => per c + (w.1.val - c.extFill) / (c.H / c.q)) (64 * c.dT) :=
    CostAux.le (CostAux.addNat (CostAux.const D2 (per c)) hdiv) (by omega)
  have hlt1 : ∀ w : S2, per c + (w.1.val - c.extFill) / (c.H / c.q) < per c + privatePer c := fun w => by
    have h1 : (w.1.val - c.extFill) / (c.H / c.q) < privatePer c := by
      rw [Nat.div_lt_iff_lt_mul (H_div_q_pos c), privatePer_mul c]; have := w.1.isLt; omega
    omega
  have hlt2 : ∀ w : S2, (w.1.val - c.extFill) % (c.H / c.q) < c.H / c.q := fun w =>
    Nat.mod_lt _ (H_div_q_pos c)
  refine CostAux.congr (CostAux.le (CostAux.pair (CostAux.fin hlt1 hadd) (CostAux.fin hlt2 hmod)) (by omega)) (fun w => ?_)
  apply Prod.ext <;> apply Fin.ext <;> simp [hidden, finProdFinEquiv]

lemma segment_cost {c : Scale} : Gates (@segment c) c.s := by
  have ha : Cost (Deck.own c.Addr) (fun a : c.Addr => a.val) 0 := CostAux.fin_val (CostAux.own c.Addr)
  have hlt := CostAux.ltNat ha (CostAux.const (Deck.own c.Addr) c.extFill)
  have hspA := span_addr_val_le c
  have hspE := span_extFill_le c
  have hlt' : Cost (Deck.own c.Addr) (fun a : c.Addr => a.val < c.extFill) (32 * c.dT + 1) :=
    CostAux.le hlt (by omega)
  have hdite := CostAux.ditePin
    (fun (a : c.Addr) (h : a.val < c.extFill) => let z := surface c ⟨a.val, h⟩; (Fin.castAdd _ z.1, z.2))
    (fun (a : c.Addr) (h : ¬a.val < c.extFill) => let z := hidden c ⟨a.val - c.extFill, by omega⟩; (Fin.natAdd _ z.1, z.2))
    hlt' segment_left_cost segment_right_cost
  refine CostAux.le hdite ?_
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c
  have hwB : width (Fin (per c + privatePer c) × c.Slice) ≤ 2 * c.dT + 20 * c.dp := by
    simp only [Scale.Slice, width_prod, width_fin, H_div_q_pow2 c, Nat.clog_pow 2 _ (by decide)]
    have h1 : per c + privatePer c ≤ c.extFill + c.innerFill :=
      Nat.add_le_add (Nat.div_le_self _ _) (Nat.div_le_self _ _)
    have h2 : Nat.clog 2 (per c + privatePer c) ≤ 2 * c.dT :=
      (Nat.clog_mono_right 2 h1).trans (clog_addr_le c)
    omega
  have hdT_s : 200 * c.dT + 80 * c.dp ≤ c.s := by
    have h1 : c.dT = 2 ^ (4 * c.dS) := by rw [c.dT_eq, c.S_eq, ← pow_mul, mul_comm c.dS 4]
    have h2 : 200 * c.dT + 80 * c.dp ≤ 2 ^ 9 * 2 ^ (4 * c.dS) := by omega
    rw [c.s_eq]
    calc _ ≤ 2 ^ 9 * 2 ^ (4 * c.dS) := h2
      _ = 2 ^ (9 + 4 * c.dS) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ c.S := ScaleAux.two_pow_le_two_pow_iff (by omega)
  omega

def front {c : Scale} {G : Type} (u : c.Unlane) (s : View c G) := (face u).symm s.1.1 s.2

lemma front_free {c : Scale} {G : Type} (u : c.Unlane) :
    Cost (start u (plaza c) G) (front u) 0 :=
  CostAux.congr (outside_free u (plaza c)) (fun _ => funext fun _ => pick_face ..)

def back {c : Scale} {G : Type} (u : c.Unlane) (y : View c G → Hidden c → Bool) (t : Scene c G) :
    c.Scratch :=
  scratch u (fun l => y (t, l))

def hydrate {c : Scale} (x : c.Exterior) (z : c.Scratch) (w : Batch c → Fields c) :
    Batch c → c.Input :=
  fun i => ((w i).1, fun j => Scale.fetch x z j.1 ((w i).2 j))

abbrev Request (c : Scale) := Batch c × Fin c.T × Fin c.q

def ticket {c : Scale} (u : c.Unlane) (p : c.Page) (w : Batch c → Fields c) :
    Request c → Band c × Col c :=
  let z (i : Request c) := segment ((w i.1).2 (p, i.2.1))
  let toLane := batch (fun a => laneCode c (u.symm a)) (fun i => ((z i).2, i.2.2))
  fun i => ((z i).1, toLane i)

lemma card_request_eq (c : Scale) : Nat.card (Request c) = c.T ^ 2 / (c.H / c.q) := by
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hdH := c.dH_eq
  simp only [Request, Batch, Nat.card_prod, Nat.card_fin]
  rw [T_div_H_pow2 c, H_div_q_pow2 c, c.T_eq, ScaleAux.q_pow2 c,
    ← pow_mul, mul_comm c.dT 2, Nat.pow_div (by omega) (by decide), ← pow_add, ← pow_add]
  congr 1; omega

lemma card_request_le_two_per (c : Scale) : Nat.card (Request c) ≤ 2 * per c := by
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hdH := c.dH_eq
  have h1 : c.T ^ 2 ≤ 2 * c.extFill := by
    unfold Scale.extFill
    have hdiv : c.T ^ 2 / c.r ^ shield 1000 ≤ c.T ^ 2 / 2 := by
      apply Nat.div_le_div_left
      · rw [shield_eq, c.r_eq, ← pow_mul, mul_comm c.R 1000]
        exact (by decide : 2 = 2 ^ 1).trans_le (ScaleAux.two_pow_le_two_pow_iff (by omega))
      · decide
    omega
  have hmul : Nat.card (Request c) * (c.H / c.q) ≤ (2 * per c) * (c.H / c.q) := by
    rw [mul_assoc, per_mul c, card_request_eq c]
    exact (Nat.div_mul_le_self _ _).trans h1
  exact le_of_mul_le_mul_right hmul (H_div_q_pos c)

lemma per_le_T2_div (c : Scale) : per c ≤ c.T ^ 2 / (c.H / c.q) := by
  unfold per Scale.extFill
  exact Nat.div_le_div_right (Nat.sub_le _ _)

lemma privatePer_le_per (c : Scale) : privatePer c ≤ per c := by
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c
  unfold privatePer per
  apply Nat.div_le_div_right
  unfold Scale.innerFill Scale.extFill
  have h1 : c.T ^ 2 / c.r ^ shield 2000 ≤ c.T ^ 2 / 4 := by
    apply Nat.div_le_div_left
    · rw [shield_eq, c.r_eq, ← pow_mul, mul_comm c.R 2000]
      exact (by decide : 4 = 2 ^ 2).trans_le (ScaleAux.two_pow_le_two_pow_iff (by omega))
    · decide
  have h2 : c.T ^ 2 / c.r ^ shield 1000 ≤ c.T ^ 2 / 4 := by
    apply Nat.div_le_div_left
    · rw [shield_eq, c.r_eq, ← pow_mul, mul_comm c.R 1000]
      exact (by decide : 4 = 2 ^ 2).trans_le (ScaleAux.two_pow_le_two_pow_iff (by omega))
    · decide
  omega

lemma ticket_cost {c : Scale} (u : c.Unlane) (p : c.Page) :
    Gates (ticket u p) (per c * c.s ^ 4) := by
  let S := Batch c → Fields c
  let D0 := Deck.own S
  let zF : S → Request c → Band c × c.Slice := fun w i => segment ((w i.1).2 (p, i.2.1))
  have hz : Cost D0 zF (∑ _i : Request c, c.s) :=
    CostAux.pi fun i => CostAux.le (CostAux.map (CostAux.eval (CostAux.snd (CostAux.eval (CostAux.own S) i.1)) (p, i.2.1)) segment_cost) (by omega)
  let D1 := deckAdd D0 zF
  have hz1 : Cost D1 zF 0 := CostAux.last D0 zF
  have haddr : Cost D1 (fun (w : S) (i : Request c) => ((zF w i).2, i.2.2)) 0 := by
    have hpi : Cost D1 (fun (w : S) (i : Request c) => ((zF w i).2, i.2.2)) (∑ _i : Request c, 0) :=
      CostAux.pi fun i => CostAux.pair (CostAux.snd (CostAux.eval hz1 i)) (CostAux.const D1 i.2.2)
    exact CostAux.le hpi (by simp)
  let toLaneF : S → Request c → Col c := fun w => batch (fun a => laneCode c (u.symm a)) (fun i => ((zF w i).2, i.2.2))
  have hbatch := CostAux.map (CostAux.pair (CostAux.const D1 (fun a => laneCode c (u.symm a))) haddr)
    (GatesAux.batch_wire (ι := c.Slice × Fin c.q) (κ := Request c) (α := Col c))
  have hout_inner : Cost (deckAdd D1 toLaneF) (fun (w : S) (i : Request c) => ((zF w i).1, toLaneF w i)) 0 := by
    have hpi : Cost (deckAdd D1 toLaneF) (fun (w : S) (i : Request c) => ((zF w i).1, toLaneF w i)) (∑ _i : Request c, 0) :=
      CostAux.pi fun i => CostAux.pair (CostAux.fst (CostAux.eval (CostAux.weaken hz1 toLaneF) i))
        (CostAux.eval (CostAux.last D1 toLaneF) i)
    exact CostAux.le hpi (by simp)
  have htot := CostAux.bind hz (CostAux.bind hbatch hout_inner)
  refine CostAux.le htot ?_
  unfold sortCost
  rw [shield_eq, shield_eq]
  have hreq_eq : Fintype.card (Request c) = Nat.card (Request c) := (Nat.card_eq_fintype_card).symm
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hreq_eq, zero_add, add_zero]
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hdH := c.dH_eq
  have hreq_le := card_request_le_two_per c
  have hH_le : Nat.card (c.Slice × Fin c.q) ≤ per c := by
    rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, H_div_q_mul_q c]
    have h1 : 2 * c.H ≤ Nat.card (Request c) := by
      rw [card_request_eq c, H_div_q_pow2 c, c.H_eq, c.T_eq, ← pow_mul, mul_comm c.dT 2,
        Nat.pow_div (by omega) (by decide)]
      calc 2 * 2 ^ c.dH = 2 ^ (1 + c.dH) := by rw [pow_add, pow_one]
        _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
    omega
  set N := Nat.card (c.Slice × Fin c.q) + Nat.card (Request c)
  have hN_le : 1 + N ≤ 4 * per c := by have := per_pos c; omega
  have hclogN : Nat.clog 2 N ≤ 2 * c.dT := by
    apply ScaleAux.clog_le_of_le_pow
    have h1 := per_le_T2_div c
    have h2 : N ≤ 3 * per c := by omega
    have h3 : 3 * (c.T ^ 2 / (c.H / c.q)) ≤ c.T ^ 2 := by
      have : 4 ≤ c.H / c.q := by rw [H_div_q_pow2 c]; exact (by decide : 4 = 2 ^ 2).trans_le (ScaleAux.two_pow_le_two_pow_iff (by omega))
      calc 3 * (c.T ^ 2 / (c.H / c.q)) ≤ (c.H / c.q) * (c.T ^ 2 / (c.H / c.q)) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ c.T ^ 2 := Nat.mul_div_le _ _
    calc N ≤ c.T ^ 2 := h2.trans ((Nat.mul_le_mul_left 3 h1).trans h3)
      _ = 2 ^ (2 * c.dT) := by rw [c.T_eq, ← pow_mul, mul_comm c.dT 2]
  have hw_le : width (c.Slice × Fin c.q) + width (Col c) ≤ 2 * c.dH := by
    simp only [Scale.Slice, Col, width_prod, width_fin]
    rw [H_div_q_pow2 c, ScaleAux.q_pow2 c, c.H_eq,
      Nat.clog_pow 2 _ (by decide), Nat.clog_pow 2 _ (by decide), Nat.clog_pow 2 _ (by decide)]
    omega
  have hdT_s : 1 + 2 * c.dT + 2 * c.dH ≤ c.s := by
    have h1 : c.dT = 2 ^ (4 * c.dS) := by rw [c.dT_eq, c.S_eq, ← pow_mul, mul_comm c.dS 4]
    rw [c.s_eq]
    calc 1 + 2 * c.dT + 2 * c.dH ≤ 4 * 2 ^ (4 * c.dS) := by omega
      _ = 2 ^ (2 + 4 * c.dS) := by rw [pow_add]; ring
      _ ≤ 2 ^ c.S := ScaleAux.two_pow_le_two_pow_iff (by omega)
  have h1log : 1 + Nat.clog 2 N ≤ c.s := by omega
  have h1logW : 1 + Nat.clog 2 N + (width (c.Slice × Fin c.q) + width (Col c)) ≤ c.s := by omega
  have hconst : 2 ^ 80 * 2 ^ 64 * 4 + 2 ≤ c.s := by
    rw [c.s_eq]; exact (by norm_num : 2 ^ 80 * 2 ^ 64 * 4 + 2 ≤ 2 ^ 150).trans (ScaleAux.two_pow_le_two_pow_iff (by omega))
  have hs1 : 1 ≤ c.s := ScaleAux.s_pos c
  have hA : Nat.card (Request c) * c.s ≤ 2 * per c * c.s ^ 3 := by
    have : c.s ≤ c.s ^ 3 := by
      calc c.s = c.s ^ 1 := (pow_one c.s).symm
        _ ≤ c.s ^ 3 := Nat.pow_le_pow_right hs1 (by decide)
    exact Nat.mul_le_mul hreq_le this
  have hB : 2 ^ 80 * (2 ^ 64 * (1 + N) * (1 + Nat.clog 2 N) ^ 2 *
      (1 + Nat.clog 2 N + (width (c.Slice × Fin c.q) + width (Col c)))) ≤
      (2 ^ 80 * 2 ^ 64 * 4) * per c * c.s ^ 3 := by
    calc _ ≤ 2 ^ 80 * (2 ^ 64 * (4 * per c) * c.s ^ 2 * c.s) := by gcongr
      _ = (2 ^ 80 * 2 ^ 64 * 4) * per c * c.s ^ 3 := by ring
  calc Nat.card (Request c) * c.s +
        2 ^ 80 * (2 ^ 64 * (1 + N) * (1 + Nat.clog 2 N) ^ 2 *
          (1 + Nat.clog 2 N + (width (c.Slice × Fin c.q) + width (Col c))))
      ≤ 2 * per c * c.s ^ 3 + (2 ^ 80 * 2 ^ 64 * 4) * per c * c.s ^ 3 := Nat.add_le_add hA hB
    _ = per c * ((2 ^ 80 * 2 ^ 64 * 4 + 2) * c.s ^ 3) := by ring
    _ ≤ per c * (c.s * c.s ^ 3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hconst)
    _ = per c * c.s ^ 4 := by ring

lemma pageCount_mul_per_le (c : Scale) : c.pageCount * per c ≤ 2 * c.k * (c.E / c.H) := by
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  have hper := per_le_T2_div c
  have h1 : c.pageCount * (c.T ^ 2 / (c.H / c.q)) = 2 * c.k * (c.E / c.H) := by
    have hpc : c.pageCount = 2 * c.k * (c.P / c.q / c.T) := rfl
    have hPqT : c.P / c.q / c.T = 2 ^ (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp) - c.dT) := by
      rw [P_div_q_pow2 c, c.T_eq, Nat.pow_div (by omega) (by decide)]
    have hT2 : c.T ^ 2 / (c.H / c.q) = 2 ^ (2 * c.dT - 20 * c.dp) := by
      rw [c.T_eq, ← pow_mul, mul_comm c.dT 2, H_div_q_pow2 c, Nat.pow_div (by omega) (by decide)]
    rw [hpc, hPqT, hT2, E_div_H_pow2 c, mul_assoc, ← pow_add]
    congr 2; omega
  exact (Nat.mul_le_mul_left _ hper).trans_eq h1

lemma hydrate_cost {c : Scale} {G : Type} {D : Deck (View c G)} [Slides D] (u : c.Unlane)
    {y : View c G → Hidden c → Bool} {w : View c G → Batch c → Fields c}
    {k m n : ℕ}
    (hx : Cost D (front u) k) (hy : Cost D y m) (hw : Cost D w n) :
    Cost D (fun s => hydrate s.1.1 (back u y s.1) (w s))
      (k + (m + (n + c.E / c.H * c.s ^ 8))) := by
  refine CostAux.bind hx (CostAux.bind (CostAux.weaken hy (front u))
    (CostAux.bind (CostAux.weaken (CostAux.weaken hw (front u)) y) ?_))
  let D3 := deckAdd (deckAdd (deckAdd D (front u)) y) w
  have hx3 : Cost D3 (front u) 0 := CostAux.weaken (CostAux.weaken (CostAux.last D (front u)) y) w
  have hy3 : Cost D3 y 0 := CostAux.weaken (CostAux.last _ y) w
  have hw3 : Cost D3 w 0 := CostAux.last _ w
  let bF : View c G → c.Page → Request c → Bool := fun s p =>
    gather (fun t => Fin.append (fun r => front u t (p, r)) (fun r => y t (p, r))) s (ticket u p (w s))
  have hb : Cost D3 bF
      (∑ _p : c.Page, (per c * c.s ^ 4 +
        gatherPrice c (Nat.card (Band c) + Nat.card (Request c)) (width (Band c) + width Bool))) := by
    refine CostAux.pi fun p => ?_
    have hdat : Cost D3 (fun (t : View c G) (r : Band c) =>
        Fin.append (fun a => front u t (p, a)) (fun b => y t (p, b)) r) 0 := by
      have hpi : Cost D3 (fun (t : View c G) (r : Band c) =>
          Fin.append (fun a => front u t (p, a)) (fun b => y t (p, b)) r) (∑ _r : Band c, 0) :=
        CostAux.pi fun r => by
          refine Fin.addCases (fun a => ?_) (fun b => ?_) r
          · exact CostAux.congr (CostAux.eval hx3 (p, a)) (fun _ => by simp [Fin.append_left])
          · exact CostAux.congr (CostAux.eval hy3 (p, b)) (fun _ => by simp [Fin.append_right])
      exact CostAux.le hpi (by simp)
    have htkt : Cost D3 (fun s => ticket u p (w s)) (per c * c.s ^ 4) :=
      CostAux.le (CostAux.map hw3 (ticket_cost u p)) (by omega)
    have hg := gather_cost hdat htkt
    exact CostAux.le hg (by simp only [zero_add]; exact le_refl _)
  have hout_inner : Cost (deckAdd D3 bF)
      (fun (s : View c G) (i : Batch c) => ((w s i).1, fun (j : c.Slot) (l : Fin c.q) => bF s j.1 (i, j.2, l))) 0 := by
    have hpi : Cost (deckAdd D3 bF)
        (fun (s : View c G) (i : Batch c) => ((w s i).1, fun (j : c.Slot) (l : Fin c.q) => bF s j.1 (i, j.2, l)))
        (∑ _i : Batch c, 0) :=
      CostAux.pi fun i => by
        have hwi := CostAux.fst (CostAux.eval (CostAux.weaken hw3 bF) i)
        have hsock : Cost (deckAdd D3 bF) (fun (s : View c G) (j : c.Slot) (l : Fin c.q) => bF s j.1 (i, j.2, l)) 0 := by
          have h1 : Cost (deckAdd D3 bF) (fun (s : View c G) (j : c.Slot) (l : Fin c.q) => bF s j.1 (i, j.2, l))
              (∑ _j : c.Slot, ∑ _l : Fin c.q, 0) :=
            CostAux.pi fun j => CostAux.pi fun l => CostAux.eval (CostAux.eval (CostAux.last D3 bF) j.1) (i, j.2, l)
          exact CostAux.le h1 (by simp)
        exact CostAux.pair hwi hsock
    exact CostAux.le hpi (by simp)
  have htot := CostAux.bind hb hout_inner
  refine CostAux.congr (CostAux.le htot ?_) (fun s => ?_)
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, add_zero]
    have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
    have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
    have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hdH := c.dH_eq
    have hgp : gatherPrice c (Nat.card (Band c) + Nat.card (Request c)) (width (Band c) + width Bool) ≤
        per c * c.s ^ 5 := by
      unfold gatherPrice
      rw [shield_eq, Nat.card_fin, width_fin, width_bool]
      have hpr := privatePer_le_per c
      have hreq := card_request_le_two_per c
      set N := (per c + privatePer c) + Nat.card (Request c)
      have h1N : 1 + N ≤ 5 * per c := by have := per_pos c; omega
      have hclogN : Nat.clog 2 N ≤ 2 * c.dT := by
        apply ScaleAux.clog_le_of_le_pow
        have h1 := per_le_T2_div c
        have h2 : N ≤ 4 * per c := by omega
        have h3 : 4 * (c.T ^ 2 / (c.H / c.q)) ≤ c.T ^ 2 := by
          have : 4 ≤ c.H / c.q := by rw [H_div_q_pow2 c]; exact (by decide : 4 = 2 ^ 2).trans_le (ScaleAux.two_pow_le_two_pow_iff (by omega))
          calc 4 * (c.T ^ 2 / (c.H / c.q)) ≤ (c.H / c.q) * (c.T ^ 2 / (c.H / c.q)) := Nat.mul_le_mul_right _ this
            _ ≤ c.T ^ 2 := Nat.mul_div_le _ _
        calc N ≤ c.T ^ 2 := h2.trans ((Nat.mul_le_mul_left 4 h1).trans h3)
          _ = 2 ^ (2 * c.dT) := by rw [c.T_eq, ← pow_mul, mul_comm c.dT 2]
      have hclogB : Nat.clog 2 (per c + privatePer c) ≤ 2 * c.dT :=
        (Nat.clog_mono_right 2 (by omega : per c + privatePer c ≤ N)).trans hclogN
      have hdT_s : 1 + c.dH + 2 * c.dT + (2 * c.dT + 1) ≤ c.s := by
        have h1 : c.dT = 2 ^ (4 * c.dS) := by rw [c.dT_eq, c.S_eq, ← pow_mul, mul_comm c.dS 4]
        rw [c.s_eq]
        calc 1 + c.dH + 2 * c.dT + (2 * c.dT + 1) ≤ 8 * 2 ^ (4 * c.dS) := by omega
          _ = 2 ^ (3 + 4 * c.dS) := by rw [pow_add]; ring
          _ ≤ 2 ^ c.S := ScaleAux.two_pow_le_two_pow_iff (by omega)
      have h1log : 1 + c.dH + Nat.clog 2 N ≤ c.s := by omega
      have h1logW : 1 + c.dH + Nat.clog 2 N + (Nat.clog 2 (per c + privatePer c) + 1) ≤ c.s := by omega
      have hconst : 2 ^ 400 * 5 ≤ c.s := by
        rw [c.s_eq]
        calc 2 ^ 400 * 5 ≤ 2 ^ 400 * 2 ^ 3 := Nat.mul_le_mul_left _ (by decide)
          _ = 2 ^ 403 := (pow_add 2 400 3).symm
          _ ≤ 2 ^ c.S := ScaleAux.two_pow_le_two_pow_iff (by omega)
      calc 2 ^ 400 * (1 + N) * (1 + c.dH + Nat.clog 2 N) ^ 3 *
            (1 + c.dH + Nat.clog 2 N + (Nat.clog 2 (per c + privatePer c) + 1))
          ≤ 2 ^ 400 * (5 * per c) * c.s ^ 3 * c.s := by gcongr
        _ = per c * ((2 ^ 400 * 5) * c.s ^ 4) := by ring
        _ ≤ per c * (c.s * c.s ^ 4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hconst)
        _ = per c * c.s ^ 5 := by ring
    have hs1 : 1 ≤ c.s := ScaleAux.s_pos c
    have h45 : per c * c.s ^ 4 ≤ per c * c.s ^ 5 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (by decide))
    have hpc := pageCount_mul_per_le c
    have h4k : 4 * c.k ≤ c.s ^ 3 := by
      have h1 := k_mul_le_s c 4 (by decide)
      calc 4 * c.k ≤ c.s := h1
        _ = c.s ^ 1 := (pow_one c.s).symm
        _ ≤ c.s ^ 3 := Nat.pow_le_pow_right hs1 (by decide)
    calc c.pageCount * (per c * c.s ^ 4 +
          gatherPrice c (Nat.card (Band c) + Nat.card (Request c)) (width (Band c) + width Bool))
        ≤ c.pageCount * (2 * (per c * c.s ^ 5)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (c.pageCount * per c) * c.s ^ 5 := by ring
      _ ≤ 2 * (2 * c.k * (c.E / c.H)) * c.s ^ 5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hpc)
      _ = c.E / c.H * ((4 * c.k) * c.s ^ 5) := by ring
      _ ≤ c.E / c.H * (c.s ^ 3 * c.s ^ 5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4k)
      _ = c.E / c.H * c.s ^ 8 := by ring
  · funext i
    apply Prod.ext
    · rfl
    funext j l
    simp only [hydrate, back, gather, ticket, batch, Function.comp_apply,
      Equiv.symm_apply_apply, fetch_archive, bF]
    rfl

/-! ### Plant (`Diag/Plant.lean`) -/

def partition (c : Scale) : c.Partition :=
  Fintype.equivOfCardEq (by
    simp only [Scale.pageCount, TipV3, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin])

def zones (c : Scale) := c.P / c.q / c.T
abbrev Strip (c : Scale) := Fin (zones c) × Fin (per c)
abbrev Chip (c : Scale) := Bus.Pin (Row c → Instruction c)
def tracks (c : Scale) := Nat.card (Strip c) - Nat.card (Chip c)
def length (c : Scale) := tracks c * c.H

lemma zones_mul_T2_mul_q (c : Scale) : zones c * (c.T ^ 2 * c.q) = c.E := by
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  unfold zones
  rw [P_div_q_pow2 c, c.T_eq, Nat.pow_div (by omega) (by decide), ← pow_mul, mul_comm c.dT 2,
    ScaleAux.q_pow2 c, ← pow_add, ← pow_add, ScaleAux.E_pow2 c]
  congr 1; omega

lemma card_chip_mul_H_le (c : Scale) : Nat.card (Chip c) * c.H ≤ c.E / c.r ^ shield 1000 := by
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  rw [card_pin]
  have hwI : width (Instruction c) ≤ 5 * c.h := by
    simp only [Instruction, Eqn, Position, Col, width_prod, width_fun, width_bool,
      Nat.card_eq_fintype_card, Fintype.card_bool, mul_one]
    have hwr := width_row_le c
    have hwC : width (Fin c.H) = c.dH := by rw [width_fin, c.H_eq, Nat.clog_pow 2 _ (by decide)]
    rw [hwC]; omega
  rw [width_fun, Nat.card_fin, mul_assoc, mul_comm (width (Instruction c)), ← mul_assoc, rows_mul_H c]
  rw [E_div_J_pow2 c 4 (by decide), shield_eq, ScaleAux.E_pow2 c, c.r_eq, ← pow_mul, mul_comm c.R 1000,
    Nat.pow_div (by omega) (by decide)]
  calc 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 4 * c.dJ) * width (Instruction c)
      ≤ 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 4 * c.dJ) * (8 * 2 ^ (10000 * c.dp)) := by
        rw [← ScaleAux.h_pow2 c]; exact Nat.mul_le_mul_left _ (by omega)
    _ = 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 4 * c.dJ + 3 + 10000 * c.dp) := by
        rw [pow_add, pow_add]; ring
    _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)

lemma strip_cover (c : Scale) : Nat.card (Strip c) * c.H = zones c * (c.extFill * c.q) := by
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, mul_assoc]
  congr 1
  calc per c * c.H = per c * (c.H / c.q * c.q) := by rw [H_div_q_mul_q c]
    _ = (per c * (c.H / c.q)) * c.q := by ring
    _ = c.extFill * c.q := by rw [per_mul c]

lemma tracks_exact (c : Scale) : tracks c + Nat.card (Chip c) = Nat.card (Strip c) := by
  apply Nat.sub_add_cancel
  apply le_of_mul_le_mul_right _ (ScaleAux.H_pos c)
  rw [strip_cover c]
  have h1 := card_chip_mul_H_le c
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have h2 : c.E / c.r ^ shield 1000 ≤ zones c * (c.extFill * c.q) := by
    have hT2 : c.T ^ 2 ≤ 2 * c.extFill := by
      unfold Scale.extFill
      have hdiv : c.T ^ 2 / c.r ^ shield 1000 ≤ c.T ^ 2 / 2 := by
        apply Nat.div_le_div_left
        · rw [shield_eq, c.r_eq, ← pow_mul, mul_comm c.R 1000]
          exact (by decide : 2 = 2 ^ 1).trans_le (ScaleAux.two_pow_le_two_pow_iff (by omega))
        · decide
      omega
    have hE2 : c.E ≤ 2 * (zones c * (c.extFill * c.q)) := by
      rw [← zones_mul_T2_mul_q c]
      calc zones c * (c.T ^ 2 * c.q) ≤ zones c * ((2 * c.extFill) * c.q) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hT2)
        _ = 2 * (zones c * (c.extFill * c.q)) := by ring
    have hEdiv : c.E / c.r ^ shield 1000 ≤ c.E / 2 := by
      apply Nat.div_le_div_left
      · rw [shield_eq, c.r_eq, ← pow_mul, mul_comm c.R 1000]
        exact (by decide : 2 = 2 ^ 1).trans_le (ScaleAux.two_pow_le_two_pow_iff (by omega))
      · decide
    omega
  exact h1.trans h2

lemma length_bound (c : Scale) :
    length c ≤ c.E ∧ c.E ≤ length c + c.E / c.r ^ shield 900 := by
  let d := c.T ^ 2 / c.r ^ shield 1000
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have outer : Nat.card (Strip c) * c.H + zones c * (d * c.q) = c.E := by
    have a : c.extFill + d = c.T ^ 2 := Nat.sub_add_cancel (Nat.div_le_self _ _)
    rw [strip_cover c, ← mul_add, ← add_mul, a, zones_mul_T2_mul_q c]
  have hzd : zones c * (d * c.q) = c.E / c.r ^ shield 1000 := by
    have hr_dvd : c.r ^ shield 1000 ∣ c.T ^ 2 := by
      rw [shield_eq, c.r_eq, c.T_eq, ← pow_mul, ← pow_mul]
      exact pow_dvd_pow 2 (by omega)
    have hmul : zones c * (d * c.q) * c.r ^ shield 1000 = c.E := by
      calc zones c * (d * c.q) * c.r ^ shield 1000
          = zones c * ((d * c.r ^ shield 1000) * c.q) := by ring
        _ = zones c * (c.T ^ 2 * c.q) := by rw [Nat.div_mul_cancel hr_dvd]
        _ = c.E := zones_mul_T2_mul_q c
    rw [← hmul, Nat.mul_div_cancel _ (pow_pos (ScaleAux.r_pos c) _)]
  have total : Nat.card (Chip c) * c.H + zones c * (d * c.q) ≤ c.E / c.r ^ shield 900 := by
    rw [hzd]
    have h1 := card_chip_mul_H_le c
    have h2 : 2 * (c.E / c.r ^ shield 1000) ≤ c.E / c.r ^ shield 900 := by
      rw [shield_eq, shield_eq, ScaleAux.E_pow2 c, c.r_eq, ← pow_mul, ← pow_mul,
        mul_comm c.R 1000, mul_comm c.R 900, Nat.pow_div (by omega) (by decide),
        Nat.pow_div (by omega) (by decide)]
      calc 2 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 1000 * c.R)
          = 2 ^ (1 + (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 1000 * c.R)) := by rw [pow_add, pow_one]
        _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
    omega
  rw [← tracks_exact c, add_mul] at outer
  unfold length
  omega

def splitStrip (c : Scale) : Strip c ≃ (Fin (tracks c) ⊕ Chip c) :=
  (Finite.equivFin _).trans ((finCongr (by rw [Nat.card_sum, Nat.card_fin, tracks_exact])).trans
    (Finite.equivFin _).symm)

def surfaceLayout (c : Scale) : Surface c ≃ TipV3 c.k × (Fin (tracks c) ⊕ Chip c) :=
  (((partition c).prodCongr (.refl _)).trans (Equiv.prodAssoc ..)).trans
    ((Equiv.refl _).prodCongr (splitStrip c))

abbrev Rail (c : Scale) := c.Lane → Bits (tracks c)

lemma rail_card (c : Scale) : Nat.card (Rail c) = 2 ^ length c := by
  rw [Nat.card_fun, card_bits, card_lane c, ← pow_mul]
  rfl

def center (c : Scale) : TipV3 c.k := (false, ⟨0, c.k_lower⟩)

def blankInstruction (c : Scale) : Instruction c :=
  let i : Position c := (⟨0, rows_pos c⟩, ⟨0, ScaleAux.H_pos c⟩)
  ((i, i), fun _ _ => false)

def tracksAt {c : Scale} (x : Surface c → Bool) (t : TipV3 c.k) : Bits (tracks c) :=
  fun i => x ((surfaceLayout c).symm (t, .inl i))

def chipAt {c : Scale} (x : Surface c → Bool) : Row c → Instruction c :=
  receive_def (fun _ => blankInstruction c)
    (fun i => x ((surfaceLayout c).symm (center c, .inr i)))

def rails {c : Scale} (u : c.Unlane) (x : c.Exterior) (t : TipV3 c.k) : Rail c :=
  fun l => tracksAt ((face u).symm x l) t

def software {c : Scale} (u : c.Unlane) (x : c.Exterior) : Software c :=
  fun i => chipAt ((face u).symm x ((laneCode c).symm i.2)) i.1

def stripeOf {c : Scale} (p : Software c) (i : Col c) : Row c → Instruction c :=
  fun r => p (r, i)

def plant {c : Scale} (u : c.Unlane) (p : Software c) (f : TipV3 c.k → Rail c) : c.Exterior :=
  face u (fun l r =>
    let a := surfaceLayout c r
    Sum.elim (f a.1 l) (Bus.send (stripeOf p (laneCode c l))) a.2)

lemma rails_plant {c : Scale} (u : c.Unlane) (p : Software c) (f : TipV3 c.k → Rail c) :
    rails u (plant u p f) = f := by
  funext t l i; simp [rails, plant, tracksAt]

lemma software_plant {c : Scale} (u : c.Unlane) (p : Software c) (f : TipV3 c.k → Rail c) :
    software u (plant u p f) = p := by
  have A (i : Col c) :
      chipAt ((face u).symm (plant u p f) ((laneCode c).symm i)) = stripeOf p i := by
    apply receive_eq; simp [plant]
  funext j
  unfold software; rw [A]; rfl

lemma plant_local {c : Scale} (u : c.Unlane) (p : Software c)
    {f g : TipV3 c.k → Rail c} (o : c.Outer)
    (h : f ((partition c) o.1).1 = g ((partition c) o.1).1) :
    plant u p f o = plant u p g o := by
  have h' : f (surfaceLayout c (ports c o).1).1 = g (surfaceLayout c (ports c o).1).1 := h
  funext i
  simp only [plant, face, chunks, Equiv.coe_fn_mk, h']

lemma rails_cost {c : Scale} (G : Type) (u : c.Unlane) (t : TipV3 c.k) :
    Cost (start u (plaza c) G) (fun s => rails u s.1.1 t s.2) 0 := by
  have hpi : Cost (start u (plaza c) G) (fun s => tracksAt (front u s) t) (∑ _i : Fin (tracks c), 0) :=
    CostAux.pi fun i => CostAux.eval (front_free u) ((surfaceLayout c).symm (t, .inl i))
  exact CostAux.le hpi (by simp)

lemma software_cost {c : Scale} (G : Type) (u : c.Unlane) :
    Cost (start u (plaza c) G)
      (fun s => stripeOf (software u s.1.1) (pid s)) (c.E / c.H) := by
  let _ : NeZero (rows c) := ⟨(rows_pos c).ne'⟩
  let _ : NeZero c.H := ⟨(ScaleAux.H_pos c).ne'⟩
  let _ : Ready (Position c) := readyProd
  let _ : Ready (Position c × Position c) := readyProd
  let _ : Ready (Bool → Bool → Bool) := by
    let _ : Ready (Bool → Bool) := readyPi
    exact readyPi
  let _ : Ready (Instruction c) := readyProd
  let _ : Ready (Row c → Instruction c) := readyPi
  have hin : Cost (start u (plaza c) G)
      (fun (s : View c G) (i : Chip c) => front u s ((surfaceLayout c).symm (center c, .inr i))) 0 := by
    have h1 : Cost (start u (plaza c) G)
        (fun (s : View c G) (i : Chip c) => front u s ((surfaceLayout c).symm (center c, .inr i)))
        (tally (fun _ : Chip c => 0)) :=
      CostAux.pi' _ _ fun i => CostAux.eval (front_free u) ((surfaceLayout c).symm (center c, .inr i))
    rwa [tally_zero] at h1
  have hrec := CostAux.map hin (receive_gates (α := Row c → Instruction c) (fun _ => blankInstruction c))
  refine CostAux.congr (CostAux.le hrec ?_) (fun s => ?_)
  · have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
    have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
    have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
    have hdH := c.dH_eq
    have hchip := card_chip_mul_H_le c
    rw [card_pin] at hchip
    have h1 : width (Row c → Instruction c) ≤ c.E / c.H / c.r ^ 1000 := by
      have hmul : width (Row c → Instruction c) * c.H ≤ (c.E / c.H / c.r ^ 1000) * c.H := by
        have hEq : (c.E / c.H / c.r ^ 1000) * c.H = c.E / c.r ^ shield 1000 := by
          rw [shield_eq, E_div_H_pow2 c, c.r_eq, ← pow_mul, mul_comm c.R 1000,
            Nat.pow_div (by omega) (by decide), c.H_eq, ← pow_add,
            ScaleAux.E_pow2 c, Nat.pow_div (by omega) (by decide)]
          congr 1; omega
        rw [hEq]; exact hchip
      exact le_of_mul_le_mul_right hmul (ScaleAux.H_pos c)
    have h4096 : 4096 * (1 + c.E / c.H / c.r ^ 1000) ≤ c.E / c.H := by
      rw [E_div_H_pow2 c, c.r_eq, ← pow_mul, mul_comm c.R 1000, Nat.pow_div (by omega) (by decide)]
      have hp : 1 ≤ 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH - 1000 * c.R) :=
        pow_pos (by decide : 0 < 2) _
      calc 4096 * (1 + 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH - 1000 * c.R))
          ≤ 2 ^ 13 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH - 1000 * c.R) := by omega
        _ = 2 ^ (13 + (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH - 1000 * c.R)) := (pow_add 2 _ _).symm
        _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
    omega
  · funext r; simp [stripeOf, software, chipAt, pid, front, Equiv.symm_apply_apply]

end Diag
end Conjectures.Bsd.FlatsIndstepDiagCloseV1
