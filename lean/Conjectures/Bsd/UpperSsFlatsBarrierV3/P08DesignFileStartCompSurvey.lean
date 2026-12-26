import Mathlib
import Conjectures.Bsd.ClosureShaFlatsIndstepV1
import Conjectures.Bsd.FlatsIndstepDeployApiV1.M09DeployScanScriptBlocks
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Balance
import Conjectures.Bsd.UpperSsFlatsBarrierV3.P02TreeScanTableValidator
import Conjectures.Bsd.UpperSsFlatsBarrierV3.P06DigitLineBlockSeedBusesFormat
import Conjectures.Bsd.UpperSsFlatsBarrierV3.P07MapsStageOrderRunStock

/-!
`Press` Wave 4: `Design`, `File`, `Start`, `Compressed`, `Survey`.
Verbatim port with Apache-2.0 attribution from `openai/math` at commit
`25d68c071b4859f800ddbe07a3d51f37830104d2`:
`OAI/NumberTheory/HeckeWeil/Flats/Press/{Design,File,Start,Compressed,Survey}.lean`.
-/

noncomputable section

open Finset
open Conjectures.Bsd.ShaFlatsIndstepV1 hiding shield_eq width_unit width_bool width_prop width_fin width_prod width_pi width_fun width_subtype
open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.FlatsIndstepDeployApiV1

namespace Conjectures.Bsd.UpperSsFlatsBarrierV3.Press

open scoped Circuit Classical

/-! ## 0. Shared Scale, Width, and Toll Helpers -/

section P08ScaleHelpers

lemma dp_le_p (c : Scale) : c.dp ≤ c.p := by
  rw [c.p_eq]; exact Nat.lt_two_pow_self.le

lemma s_pow_le_p (c : Scale) {k : ℕ} (hk : k ≤ 10 ^ 18) : c.s ^ k ≤ c.p := by
  rw [c.s_eq, c.p_eq, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have hdp := ScaleAux.dp_ge c
  calc c.S * k ≤ c.S * 10 ^ 18 := Nat.mul_le_mul_left _ hk
    _ = 10 ^ 18 * c.S := by ring
    _ ≤ c.dp := hdp

lemma two_pow_le_p (c : Scale) {k : ℕ} (hk : k ≤ 10 ^ 18) : 2 ^ k ≤ c.p := by
  rw [c.p_eq]
  apply Nat.pow_le_pow_right (by decide)
  have hdp := ScaleAux.dp_ge c
  have hS : 1 ≤ c.S := by rw [c.S_eq]; exact Nat.one_le_pow _ _ (by decide)
  nlinarith

lemma two_pow_h_le_E_div_H (c : Scale) : 2 ^ c.h ≤ c.E / c.H := by
  rw [c.e_pow, c.H_eq, Scale.expDiv]
  · apply Nat.pow_le_pow_right (by decide)
    obtain ⟨_, _, _, _, _, _, ap, aj, aH, at', ah⟩ := c.levels
    unfold Scale.eLog Scale.boxLog
    omega
  · obtain ⟨_, _, _, _, _, _, ap, aj, aH, at', ah⟩ := c.levels
    unfold Scale.eLog Scale.boxLog
    omega

lemma E_le_two_pow_two_h (c : Scale) : c.E ≤ 2 ^ (2 * c.h) := by
  rw [c.e_pow]
  apply Nat.pow_le_pow_right (by decide)
  obtain ⟨_, _, _, _, _, _, ap, aj, aH, at', ah⟩ := c.levels
  unfold Scale.eLog Scale.boxLog
  omega

lemma toll_eq (c : Scale) (grade : ℕ) : toll c grade = c.E / c.H * c.p ^ grade :=
  toll_eq_p_pow c grade

lemma toll_add_le (c : Scale) {a b m : ℕ} (ha : a + 1 ≤ m) (hb : b + 1 ≤ m) :
    toll c a + toll c b ≤ toll c m := by
  have hp100 := p_ge_100 c
  have h1 : toll c a ≤ toll c (m - 1) := toll_mono c (by omega)
  have h2 : toll c b ≤ toll c (m - 1) := toll_mono c (by omega)
  calc toll c a + toll c b
      ≤ toll c (m - 1) + toll c (m - 1) := Nat.add_le_add h1 h2
    _ = 2 * toll c (m - 1) := by ring
    _ ≤ c.p * toll c (m - 1) := Nat.mul_le_mul_right _ (by omega)
    _ = toll c m := by
      rw [toll_eq, toll_eq]
      have hm : m = (m - 1) + 1 := by omega
      conv_rhs => rw [hm, pow_succ]
      ring

lemma Format.card_B_le {c : Scale} (f : Format c) :
    Nat.card f.B ≤ c.E / c.H * c.p ^ 2 :=
  Press.card_B_le c f

lemma Format.width_B_le {c : Scale} (f : Format c) :
    width f.B ≤ c.p ^ 20001 := by
  calc width f.B
      ≤ f.progress * c.h ^ 2 := f.bus_size
    _ ≤ c.p * (c.p ^ 10000) ^ 2 := by rw [h_eq_p_pow]; exact Nat.mul_le_mul_right _ f.early
    _ = c.p ^ 20001 := by rw [← pow_mul]; ring

lemma Turn.tau_le_p {c : Scale} {f : Format c} (t : Turn f) : t.τ ≤ c.p :=
  t.small.trans (M_le_p c)

lemma clog_rad_le (c : Scale) : Nat.clog 2 (rad c) ≤ 8 * c.p := by
  unfold rad
  rw [c.H_eq, ← pow_mul, Nat.clog_pow 2 _ (by decide : 1 < 2)]
  have := dH_le_p c
  omega

lemma clog_rad_succ_le (c : Scale) : Nat.clog 2 (rad c + 1) ≤ 9 * c.p := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  unfold rad
  rw [c.H_eq, ← pow_mul]
  have hdH := dH_le_p c
  have hp := p_ge_100 c
  have h1 : 1 ≤ 2 ^ (c.dH * 8) := Nat.one_le_pow _ _ (by decide)
  calc 2 ^ (c.dH * 8) + 1 ≤ 2 ^ (c.dH * 8) + 2 ^ (c.dH * 8) := by omega
    _ = 2 ^ (c.dH * 8 + 1) := by rw [pow_succ]; ring
    _ ≤ 2 ^ (9 * c.p) := Nat.pow_le_pow_right (by decide) (by omega)

lemma clog_two_le_self (n : ℕ) : Nat.clog 2 n ≤ n :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le

lemma sortCost_toll_le (c : Scale) {N W a b m : ℕ}
    (ha : a ≤ 1000) (hN : N ≤ c.E / c.H * c.p ^ a) (hW : W ≤ c.p ^ b)
    (hm : a + 20004 + max 10001 b ≤ m) :
    2 ^ shield 1000 * sortCost N W ≤ toll c m := by
  have hp100 := p_ge_100 c
  have hEHpos := E_div_H_pos c
  have hpa_pos : 1 ≤ c.p ^ a := Nat.one_le_pow _ _ (ScaleAux.p_pos c)
  have hN_pow : N ≤ 2 ^ (3 * c.h) := by
    have h1 : c.E / c.H ≤ 2 ^ (2 * c.h) := (Nat.div_le_self _ _).trans (E_le_two_pow_two_h c)
    have h2 : c.p ^ a ≤ 2 ^ c.h := by
      rw [c.p_eq, ← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      obtain ⟨_, _, _, _, _, _, ap, aj, aH, at', ah⟩ := c.levels
      nlinarith
    calc N ≤ c.E / c.H * c.p ^ a := hN
      _ ≤ 2 ^ (2 * c.h) * 2 ^ c.h := Nat.mul_le_mul h1 h2
      _ = 2 ^ (3 * c.h) := by rw [← pow_add]; ring_nf
  have hclog : Nat.clog 2 N ≤ 3 * c.h :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hN_pow
  have hclog1 : 1 + Nat.clog 2 N ≤ c.p ^ 10001 := by
    have h1 : 1 + Nat.clog 2 N ≤ 4 * c.p ^ 10000 := by
      rw [← h_eq_p_pow]; have := c.h_pos; omega
    exact h1.trans (mul_p_pow_le c (by omega) (by decide))
  have hclog2 : (1 + Nat.clog 2 N) ^ 2 ≤ c.p ^ 20002 := by
    calc (1 + Nat.clog 2 N) ^ 2 ≤ (c.p ^ 10001) ^ 2 := Nat.pow_le_pow_left hclog1 2
      _ = c.p ^ 20002 := by rw [← pow_mul]
  have hN1 : 1 + N ≤ 2 * (c.E / c.H * c.p ^ a) := by
    have : 1 ≤ c.E / c.H * c.p ^ a := Nat.mul_pos hEHpos hpa_pos
    omega
  have hCW : 1 + Nat.clog 2 N + W ≤ 2 * c.p ^ max 10001 b := by
    have h1 : 1 + Nat.clog 2 N ≤ c.p ^ max 10001 b :=
      hclog1.trans (p_pow_le_p_pow c (le_max_left _ _))
    have h2 : W ≤ c.p ^ max 10001 b :=
      hW.trans (p_pow_le_p_pow c (le_max_right _ _))
    omega
  have hconst : 2 ^ 1000 * 2 ^ 64 * 2 * 2 ≤ c.p := by
    have h1 : 2 ^ 1000 * 2 ^ 64 * 2 * 2 = 2 ^ 1066 := by
      rw [mul_assoc (2 ^ 1000 * 2 ^ 64), show (2 : ℕ) * 2 = 2 ^ 2 by decide, ← pow_add, ← pow_add]
    rw [h1]
    exact two_pow_le_p c (by decide)
  unfold sortCost
  rw [shield_eq 1000, shield_eq 64, toll_eq]
  set A := (2 : ℕ) ^ 1000
  set B := (2 : ℕ) ^ 64
  set P1 := c.p ^ a
  set P2 := c.p ^ 20002
  set P3 := c.p ^ max 10001 b
  have hPmul : P1 * P2 * P3 = c.p ^ (a + 20002 + max 10001 b) := by
    dsimp only [P1, P2, P3]; rw [← pow_add, ← pow_add]
  have hconst' : A * B * 2 * 2 ≤ c.p := hconst
  have hrearr (x1 x2 x3 x4 x5 x6 : ℕ) :
      x1 * (x2 * (2 * (x3 * x4)) * x5 * (2 * x6)) =
      (x1 * x2 * 2 * 2) * (x3 * (x4 * x5 * x6)) := by ring
  calc A * (B * (1 + N) * (1 + Nat.clog 2 N) ^ 2 * (1 + Nat.clog 2 N + W))
      ≤ A * (B * (2 * (c.E / c.H * P1)) * P2 * (2 * P3)) := by gcongr
    _ = (A * B * 2 * 2) * (c.E / c.H * (P1 * P2 * P3)) := hrearr A B (c.E / c.H) P1 P2 P3
    _ = (A * B * 2 * 2) * (c.E / c.H * c.p ^ (a + 20002 + max 10001 b)) := by rw [hPmul]
    _ ≤ c.p * (c.E / c.H * c.p ^ (a + 20002 + max 10001 b)) :=
      Nat.mul_le_mul_right _ hconst'
    _ = c.E / c.H * (c.p ^ (a + 20002 + max 10001 b) * c.p) := by rw [mul_left_comm, mul_comm c.p]
    _ = c.E / c.H * c.p ^ (a + 20003 + max 10001 b) := by
      rw [← pow_succ, show (a + 20002 + max 10001 b) + 1 = a + 20003 + max 10001 b by omega]
    _ ≤ c.E / c.H * c.p ^ m := Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by omega))

lemma castSigned_gates {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    Gates (fun x : Signed m₁ => (⟨x.val, x.bound.trans h⟩ : Signed m₂))
      (16 * (Nat.clog 2 (2 * m₂ + 1) + 1)) := by
  let f : Signed m₁ → Signed m₂ := fun x => ⟨x.val, x.bound.trans h⟩
  change Cost (Deck.own (Signed m₁)) (fun x => Signed.equiv m₂ (f x)) _
  let D0 := Deck.own (Signed m₁)
  have hval : Cost D0 (fun x : Signed m₁ => (Signed.equiv m₁ x).val) 0 :=
    CostAux.fin_val (CostAux.own (Signed m₁))
  have hadd := CostAux.addNat hval (CostAux.const D0 (m₂ - m₁))
  have hfin : Cost D0 (fun x : Signed m₁ =>
      (⟨(Signed.equiv m₁ x).val + (m₂ - m₁), by
        have hx := (Signed.equiv m₁ x).isLt
        omega⟩ : Fin (2 * m₂ + 1))) _ :=
    CostAux.fin _ hadd
  have hsp1 : span (fun x : Signed m₁ => (Signed.equiv m₁ x).val) ≤ Nat.clog 2 (2 * m₂ + 1) :=
    span_le_of_lt (fun x => by
      have hx := (Signed.equiv m₁ x).isLt
      have hc := Nat.le_pow_clog (by decide : 1 < 2) (2 * m₂ + 1)
      omega)
  have hsp2 : span (fun _ : Signed m₁ => m₂ - m₁) ≤ Nat.clog 2 (2 * m₂ + 1) + 1 :=
    span_le_of_lt (fun _ => by
      have hc := Nat.le_pow_clog (by decide : 1 < 2) (2 * m₂ + 1)
      have hp := pow_pos (by decide : 0 < 2) (Nat.clog 2 (2 * m₂ + 1))
      rw [pow_succ]; omega)
  refine CostAux.congr (CostAux.le hfin (by omega)) (fun x => ?_)
  apply Fin.ext
  change (x.val + ↑m₁).toNat + (m₂ - m₁) = (x.val + ↑m₂).toNat
  have hb := x.bound
  omega

lemma Turn.card_index_le {c : Scale} {f : Format c} (t : Turn f) :
    Nat.card t.Index ≤ c.p ^ 2 := by
  rw [Nat.card_fin]
  unfold Mix.rounds
  have hp100 := p_ge_100 c
  have hdH := dH_le_p c
  have hhl : f.n + lo c + 1 ≤ c.dH := by
    have h1 := f.high
    have h2 := hi_add_lo_add_block c
    have hbl : 1 ≤ block c := by
      unfold block; rw [shield_eq]
      have := ScaleAux.dp_ge c
      have hS : 1 ≤ c.S := by rw [c.S_eq]; exact Nat.one_le_pow _ _ (by decide)
      nlinarith
    omega
  have h1 : f.n + lo c + 1 ≤ c.p := by omega
  have h2 : 2 ^ t.k ≤ c.p := t.pack.trans t.tau_le_p
  calc (f.n + lo c + 1) * 2 ^ t.k ≤ c.p * c.p := Nat.mul_le_mul h1 h2
    _ = c.p ^ 2 := by ring

lemma width_report_le (c : Scale) {K : Type} [Finite K] :
    width (Report c K) ≤ Nat.card K * (8 * c.p) := by
  unfold Report
  rw [width_fun, width_fin]
  exact Nat.mul_le_mul_left _ (clog_rad_le c)

lemma Turn.width_data_le {c : Scale} {f : Format c} (t : Turn f) :
    width (Fin (rad c + 1) ×
      (t.stencil.H → Report c (Port f.D) × (Port f.D → Vec t.k))) ≤ c.p ^ 5 := by
  have hp100 := p_ge_100 c
  have hD : Nat.card (Port f.D) ≤ 2 * c.p := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    have := f.dirs.trans (M_le_p c)
    omega
  have hH : Nat.card t.stencil.H.ty ≤ c.p := t.paths.trans t.tau_le_p
  have hk : t.k ≤ c.p := t.k_le.trans t.tau_le_p
  rw [width_prod, width_fin, width_fun]
  have hrep : width (Report c (Port f.D)) ≤ 16 * c.p ^ 2 := by
    calc width (Report c (Port f.D))
        ≤ Nat.card (Port f.D) * (8 * c.p) := width_report_le c
      _ ≤ (2 * c.p) * (8 * c.p) := Nat.mul_le_mul_right _ hD
      _ = 16 * c.p ^ 2 := by ring
  have hvec : width (Port f.D → Vec t.k) ≤ 2 * c.p ^ 2 := by
    rw [width_fun, Circuit.width_vec]
    calc Nat.card (Port f.D) * t.k ≤ (2 * c.p) * c.p := Nat.mul_le_mul hD hk
      _ = 2 * c.p ^ 2 := by ring
  have hpair : width (Report c (Port f.D) × (Port f.D → Vec t.k)) ≤ 18 * c.p ^ 2 := by
    rw [width_prod]; omega
  have hrad := clog_rad_succ_le c
  have h2 : Nat.card t.stencil.H.ty * width (Report c (Port f.D) × (Port f.D → Vec t.k)) ≤
      18 * c.p ^ 3 := by
    calc Nat.card t.stencil.H.ty * width (Report c (Port f.D) × (Port f.D → Vec t.k))
        ≤ c.p * (18 * c.p ^ 2) := Nat.mul_le_mul hH hpair
      _ = 18 * c.p ^ 3 := by ring
  have h9 : 9 * c.p ≤ 9 * c.p ^ 3 := by
    have : c.p ≤ c.p ^ 3 := by simpa using p_pow_le_p_pow c (by decide : 1 ≤ 3)
    omega
  have h27 : 27 * c.p ^ 3 ≤ c.p ^ 5 := mul_p_pow_le c (by omega) (by decide)
  omega

lemma Turn.two_mul_width_data_le {c : Scale} {f : Format c} (t : Turn f) :
    2 * width (Fin (rad c + 1) ×
      (t.stencil.H → Report c (Port f.D) × (Port f.D → Vec t.k))) ≤ c.h := by
  have hp100 := p_ge_100 c
  rw [h_eq_p_pow]
  calc 2 * width (Fin (rad c + 1) ×
        (t.stencil.H → Report c (Port f.D) × (Port f.D → Vec t.k)))
      ≤ 2 * c.p ^ 5 := Nat.mul_le_mul_left 2 t.width_data_le
    _ ≤ c.p ^ 10000 := mul_p_pow_le c (by omega) (by decide)

lemma Turn.width_local_le {c : Scale} {f : Format c} (t : Turn f) :
    width (Press.Local t.g t.k f.D t.D t.stencil.H) ≤ c.p ^ 10 := by
  have hp100 := p_ge_100 c
  have hτ : t.τ ≤ c.p := t.tau_le_p
  have hS : Nat.card t.g.S.ty ≤ c.p := t.sites.trans hτ
  have hA : Nat.card t.g.A.ty ≤ c.p := t.edges.trans hτ
  have hR : Nat.card t.g.R.ty ≤ c.p := t.copies.trans hτ
  have hL : Nat.card t.g.L.ty ≤ c.p := t.hosts.trans hτ
  have hC : Nat.card t.g.C.ty ≤ c.p := t.seats.trans hτ
  have hT : Nat.card t.g.T.ty ≤ c.p := t.labels.trans hτ
  have hH : Nat.card t.stencil.H.ty ≤ c.p := t.paths.trans hτ
  have hVk : Nat.card (Vec t.k) ≤ c.p := by rw [card_vector]; exact t.pack.trans hτ
  have hD : Nat.card (Port f.D) ≤ 2 * c.p := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    have := f.dirs.trans (M_le_p c); omega
  have hD' : Nat.card (Port t.D) ≤ 2 * c.p := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    have := t.dirs.trans (M_le_p c); omega
  have hBool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; decide
  have wAlpha (a : Alphabet) (ha : Nat.card a.ty ≤ c.p) : width a.ty ≤ c.p := by
    rw [Circuit.width_alpha]; exact (clog_two_le_self _).trans ha
  have wS : width t.g.S.ty ≤ c.p := wAlpha t.g.S hS
  have wR : width t.g.R.ty ≤ c.p := wAlpha t.g.R hR
  have wL : width t.g.L.ty ≤ c.p := wAlpha t.g.L hL
  have wT : width t.g.T.ty ≤ c.p := wAlpha t.g.T hT
  have wH : width t.stencil.H.ty ≤ c.p := wAlpha t.stencil.H hH
  have wD' : width t.D.ty ≤ c.p := wAlpha t.D (t.dirs.trans (M_le_p c))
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
  let _ : Finite (Bus.Pin (t.g.R → Layout t.g t.k f.D)) := inferInstance
  let _ : Finite (Bus.Pin (Vec t.k → t.g.R)) := inferInstance
  let _ : Finite (Bus.Pin (Bool → t.g.L → Port t.D → t.stencil.H × t.g.L)) := inferInstance
  let _ : Finite (Bus.Pin (Bool → t.g.L → t.g.C → t.stencil.H × t.g.R × t.g.S)) := inferInstance
  let _ : Finite (Bus.Pin (Bool → t.g.R → Routes t.g t.k f.D t.D)) := inferInstance
  change width ((t.g.R → Layout t.g t.k f.D) ×
    (Vec t.k → t.g.R) ×
    (Bool → t.g.L → Port t.D → t.stencil.H × t.g.L) ×
    (Bool → t.g.L → t.g.C → t.stencil.H × t.g.R × t.g.S) ×
    (Bool → t.g.R → Routes t.g t.k f.D t.D)) ≤ _
  rw [width_prod, width_prod, width_prod, width_prod,
    width_fun, width_fun, width_fun, width_fun, width_fun, width_fun,
    width_fun, width_fun, width_fun, width_fun,
    width_prod, width_prod, width_prod, hBool]
  have t1 : Nat.card t.g.R.ty * width (Layout t.g t.k f.D) ≤ 4 * c.p ^ 4 := by
    calc Nat.card t.g.R.ty * width (Layout t.g t.k f.D)
        ≤ c.p * (4 * c.p ^ 3) := Nat.mul_le_mul hR wLayout
      _ = 4 * c.p ^ 4 := by ring
  have t2 : Nat.card (Vec t.k) * width t.g.R.ty ≤ c.p ^ 4 := by
    calc Nat.card (Vec t.k) * width t.g.R.ty ≤ c.p * c.p := Nat.mul_le_mul hVk wR
      _ = c.p ^ 2 := by ring
      _ ≤ c.p ^ 4 := p_pow_le_p_pow c (by decide)
  have t3 : 2 * (Nat.card t.g.L.ty * (Nat.card (Port t.D) * (width t.stencil.H.ty + width t.g.L.ty))) ≤
      8 * c.p ^ 4 := by
    calc 2 * (Nat.card t.g.L.ty * (Nat.card (Port t.D) * (width t.stencil.H.ty + width t.g.L.ty)))
        ≤ 2 * (c.p * ((2 * c.p) * (c.p + c.p))) := by gcongr
      _ = 8 * c.p ^ 3 := by ring
      _ ≤ 8 * c.p ^ 4 := Nat.mul_le_mul_left 8 (p_pow_le_p_pow c (by decide))
  have t4 : 2 * (Nat.card t.g.L.ty * (Nat.card t.g.C.ty *
      (width t.stencil.H.ty + (width t.g.R.ty + width t.g.S.ty)))) ≤ 6 * c.p ^ 4 := by
    calc 2 * (Nat.card t.g.L.ty * (Nat.card t.g.C.ty *
          (width t.stencil.H.ty + (width t.g.R.ty + width t.g.S.ty))))
        ≤ 2 * (c.p * (c.p * (c.p + (c.p + c.p)))) := by gcongr
      _ = 6 * c.p ^ 3 := by ring
      _ ≤ 6 * c.p ^ 4 := Nat.mul_le_mul_left 6 (p_pow_le_p_pow c (by decide))
  have t5 : 2 * (Nat.card t.g.R.ty * width (Routes t.g t.k f.D t.D)) ≤ 18 * c.p ^ 4 := by
    calc 2 * (Nat.card t.g.R.ty * width (Routes t.g t.k f.D t.D))
        ≤ 2 * (c.p * (9 * c.p ^ 3)) := by gcongr
      _ = 18 * c.p ^ 4 := by ring
  have hsum : 37 * c.p ^ 4 ≤ c.p ^ 10 := mul_p_pow_le c (by omega) (by decide)
  omega

end P08ScaleHelpers

/-! ## 1. Design (`Press/Design.lean`) -/

section DesignSec

namespace Turn

variable {c : Scale} {f : Format c} (t : Turn f)

/-- Cable width totals, per base and signed direction. -/
abbrev Totals (f : Format c) := f.B → Report c (Port f.D)

/-- Public level from reported totals (clipped). -/
def level (w : Totals f) : Fin (rad c + 1) :=
  let sums := fun b => ∑ d, (w b d).val
  let count := ∑ b, if 0 < sums b then 1 else 0
  let q := (∑ b, sums b) / (count * Fintype.card t.Z) + 1
  ⟨min q (rad c), Nat.lt_succ_of_le (min_le_right ..)⟩

lemma level_gates : Gates t.level (toll c (shield 200000)) := by
  unfold level
  have hp100 := p_ge_100 c
  have hdH := dH_le_p c
  have hD : Fintype.card (Port f.D) ≤ 2 * c.p := by
    rw [← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
      Fintype.card_bool]
    have := f.dirs.trans (M_le_p c); omega
  have hB : Fintype.card f.B ≤ c.E / c.H * c.p ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact f.card_B_le
  let D0 := Deck.own (Totals f)
  let sums (w : Totals f) (b : f.B) : ℕ := ∑ d : Port f.D, (w b d).val
  have hsums_lt (w : Totals f) (b : f.B) : sums w b < 2 ^ (9 * c.dH) := by
    have h1 : sums w b ≤ Fintype.card (Port f.D) * rad c := by
      calc sums w b ≤ ∑ _d : Port f.D, rad c := sum_le_sum fun d _ => (w b d).isLt.le
        _ = Fintype.card (Port f.D) * rad c := by rw [sum_const, card_univ, smul_eq_mul]
    have h2 : Fintype.card (Port f.D) < c.H := by
      rw [c.H_eq]
      have hdp : 2 * c.p ≤ 2 ^ (c.dp + 1) := by rw [c.p_eq, pow_succ]; ring_nf; exact le_rfl
      have h3 : c.dp + 1 < c.dH := by
        obtain ⟨_, _, _, _, _, _, ap, aj, aH, _, _⟩ := c.levels; omega
      exact (hD.trans hdp).trans_lt (Nat.pow_lt_pow_right (by decide) h3)
    calc sums w b ≤ Fintype.card (Port f.D) * rad c := h1
      _ < c.H * rad c := Nat.mul_lt_mul_of_pos_right h2 (pow_pos (ScaleAux.H_pos c) 8)
      _ = c.H ^ 9 := by unfold rad; ring
      _ = 2 ^ (9 * c.dH) := by rw [c.H_eq, ← pow_mul, mul_comm]
  have hsp_sum (b : f.B) : span (fun w : Totals f => sums w b) ≤ 9 * c.dH :=
    span_le_of_lt (fun w => hsums_lt w b)
  have hsums_cost (b : f.B) : Cost D0 (fun w : Totals f => sums w b)
      (Fintype.card (Port f.D) * (16 * (9 * c.dH))) := by
    have h := CostAux.sumNat (D := D0) (f := fun (w : Totals f) (d : Port f.D) => (w b d).val)
      (ks := fun _ => 0) univ (fun d =>
        CostAux.fin_val (CostAux.eval (CostAux.eval (CostAux.own (Totals f)) b) d))
    rw [sum_const_zero, zero_add, card_univ] at h
    exact CostAux.le h (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 16 (hsp_sum b)))
  have htotal_lt (w : Totals f) : (∑ b : f.B, sums w b) < 2 ^ (2 * c.h) := by
    have h1 : (∑ b : f.B, sums w b) ≤ Fintype.card f.B * 2 ^ (9 * c.dH) :=
      (sum_le_sum fun b _ => (hsums_lt w b).le).trans (by rw [sum_const, card_univ, smul_eq_mul])
    have h2 : c.E / c.H * c.p ^ 2 * 2 ^ (9 * c.dH) < 2 ^ (2 * c.h) := by
      have hE : c.E / c.H = 2 ^ (c.eLog - c.dH) := by
        rw [c.e_pow, c.H_eq, Scale.expDiv]
        obtain ⟨_, _, _, _, _, _, ap, aj, aH, at', ah⟩ := c.levels
        unfold Scale.eLog Scale.boxLog; omega
      rw [hE, c.p_eq, ← pow_mul, ← pow_add, ← pow_add]
      apply Nat.pow_lt_pow_right (by decide)
      obtain ⟨_, _, _, _, _, _, ap, aj, aH, at', ah⟩ := c.levels
      unfold Scale.eLog Scale.boxLog; omega
    exact h1.trans_lt ((Nat.mul_le_mul_right _ hB).trans_lt h2)
  have hsp_total : span (fun w : Totals f => ∑ b : f.B, sums w b) ≤ 2 * c.h :=
    span_le_of_lt htotal_lt
  have htotal_cost := CostAux.sumNat (D := D0) (f := sums) univ hsums_cost
  let ind (w : Totals f) (b : f.B) : ℕ := if 0 < sums w b then 1 else 0
  have hind_cost (b : f.B) : Cost D0 (fun w => ind w b)
      (Fintype.card (Port f.D) * (16 * (9 * c.dH)) + 16 * (9 * c.dH) + 4) := by
    have hlt := CostAux.ltNat (CostAux.const D0 0) (hsums_cost b)
    have hite := CostAux.iteNat hlt (CostAux.const D0 1) (CostAux.const D0 0)
    have hsp0 : span (fun _ : Totals f => (0 : ℕ)) ≤ 1 := span_le_of_lt (fun _ => by decide)
    have hsp1 : span (fun _ : Totals f => (1 : ℕ)) ≤ 1 := span_le_of_lt (fun _ => by decide)
    have hspb := hsp_sum b
    have hdHpos : 1 ≤ 9 * c.dH := by
      obtain ⟨_, _, _, _, _, _, ap, aj, aH, _, _⟩ := c.levels; omega
    exact CostAux.le hite (by omega)
  have hcount_cost := CostAux.sumNat (D := D0) (f := ind) univ hind_cost
  have hcount_lt (w : Totals f) : (∑ b : f.B, ind w b) < 2 ^ (2 * c.h) := by
    have h1 : (∑ b : f.B, ind w b) ≤ Fintype.card f.B := by
      calc (∑ b : f.B, ind w b) ≤ ∑ _b : f.B, 1 := sum_le_sum fun b _ => by unfold ind; split <;> omega
        _ = Fintype.card f.B := by simp
    exact (h1.trans hB).trans_lt (by
      have hE := E_le_two_pow_two_h c
      have hdiv : c.E / c.H * c.p ^ 2 < 2 ^ (2 * c.h) := by
        rw [c.e_pow, c.H_eq, Scale.expDiv, c.p_eq, ← pow_mul, ← pow_add]
        · apply Nat.pow_lt_pow_right (by decide)
          obtain ⟨_, _, _, _, _, _, ap, aj, aH, at', ah⟩ := c.levels
          unfold Scale.eLog Scale.boxLog; omega
        · obtain ⟨_, _, _, _, _, _, ap, aj, aH, at', ah⟩ := c.levels
          unfold Scale.eLog Scale.boxLog; omega
      exact hdiv)
  have hsp_count : span (fun w : Totals f => ∑ b : f.B, ind w b) ≤ 2 * c.h :=
    span_le_of_lt hcount_lt
  have hZ_lt : Fintype.card t.Z < 2 ^ (2 * c.h) := by
    have hZ : Fintype.card t.Z = 2 ^ (t.h + lo c + t.k) := by
      change Fintype.card ((Vec t.h × Vec (lo c)) × Vec t.k) = _
      simp [Fintype.card_prod, ← pow_add]
    rw [hZ]
    apply Nat.pow_lt_pow_right (by decide)
    have h1 := t.eqn; have h2 := f.high; have h3 := hi_add_lo_add_block c
    obtain ⟨_, _, _, _, _, _, ap, aj, aH, at', ah⟩ := c.levels
    omega
  have hsp_Z : span (fun _ : Totals f => Fintype.card t.Z) ≤ 2 * c.h :=
    span_le_of_lt (fun _ => hZ_lt)
  have hden := CostAux.mulNat hcount_cost (CostAux.const D0 (Fintype.card t.Z))
  have hsp_den : span (fun w : Totals f => (∑ b : f.B, ind w b) * Fintype.card t.Z) ≤ 4 * c.h :=
    span_le_of_lt (fun w => by
      rw [show 4 * c.h = 2 * c.h + 2 * c.h by ring, pow_add]
      exact Nat.mul_lt_mul'' (hcount_lt w) hZ_lt)
  have hdiv := CostAux.divNat htotal_cost hden
  have hsp_div : span (fun w : Totals f =>
      (∑ b : f.B, sums w b) / ((∑ b : f.B, ind w b) * Fintype.card t.Z)) ≤ 2 * c.h :=
    span_le_of_lt (fun w => (Nat.div_le_self _ _).trans_lt (htotal_lt w))
  have hq := CostAux.addNat hdiv (CostAux.const D0 1)
  have hsp_q : span (fun w : Totals f =>
      (∑ b : f.B, sums w b) / ((∑ b : f.B, ind w b) * Fintype.card t.Z) + 1) ≤ 2 * c.h + 1 :=
    span_le_of_lt (fun w => by
      have h1 := (Nat.div_le_self (∑ b : f.B, sums w b)
        ((∑ b : f.B, ind w b) * Fintype.card t.Z)).trans_lt (htotal_lt w)
      have h2 : 1 ≤ 2 ^ (2 * c.h) := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ]; omega)
  have hsp_rad : span (fun _ : Totals f => rad c) ≤ 2 * c.h :=
    span_le_of_lt (fun _ => by
      unfold rad; rw [c.H_eq, ← pow_mul]
      apply Nat.pow_lt_pow_right (by decide)
      obtain ⟨_, _, _, _, _, _, ap, aj, aH, at', ah⟩ := c.levels; omega)
  have hmin := CostAux.minNat hq (CostAux.const D0 (rad c))
  have hfin := CostAux.fin (n := rad c + 1) (fun _ => Nat.lt_succ_of_le (min_le_right ..)) hmin
  refine CostAux.le hfin ?_
  rw [shield_eq, toll_eq]
  simp only [sum_const, card_univ, smul_eq_mul]
  rw [shield_eq, shield_eq]
  have hch : c.h = c.p ^ 10000 := h_eq_p_pow c
  have hsp1 : span (fun _ : Totals f => (1 : ℕ)) ≤ 1 := span_le_of_lt (fun _ => by decide)
  have hB1 : Fintype.card f.B * (Fintype.card (Port f.D) * (16 * (9 * c.dH))) ≤
      c.E / c.H * c.p ^ 5 := by
    calc Fintype.card f.B * (Fintype.card (Port f.D) * (16 * (9 * c.dH)))
        ≤ (c.E / c.H * c.p ^ 2) * ((2 * c.p) * (16 * (9 * c.p))) := by gcongr
      _ = 288 * (c.E / c.H * c.p ^ 4) := by ring
      _ ≤ c.p * (c.E / c.H * c.p ^ 4) := Nat.mul_le_mul_right _ (by
          have : 288 ≤ 2 ^ 9 := by decide
          exact this.trans (two_pow_le_p c (by decide)))
      _ = c.E / c.H * c.p ^ 5 := by ring
  have hB2 : Fintype.card f.B * (16 * span (fun w : Totals f => ∑ b : f.B, sums w b)) ≤
      c.E / c.H * c.p ^ 10003 := by
    calc Fintype.card f.B * (16 * span (fun w : Totals f => ∑ b : f.B, sums w b))
        ≤ (c.E / c.H * c.p ^ 2) * (16 * (2 * c.h)) := by gcongr
      _ = 32 * (c.E / c.H * c.p ^ 10002) := by rw [hch]; ring
      _ ≤ c.p * (c.E / c.H * c.p ^ 10002) := Nat.mul_le_mul_right _ (by omega)
      _ = c.E / c.H * c.p ^ 10003 := by ring
  have hB3 : Fintype.card f.B * (Fintype.card (Port f.D) * (16 * (9 * c.dH)) + 16 * (9 * c.dH) + 4) ≤
      c.E / c.H * c.p ^ 6 := by
    have hinner : Fintype.card (Port f.D) * (16 * (9 * c.dH)) + 16 * (9 * c.dH) + 4 ≤
        500 * c.p ^ 2 := by
      have : Fintype.card (Port f.D) * (16 * (9 * c.dH)) ≤ (2 * c.p) * (16 * (9 * c.p)) := by gcongr
      nlinarith
    calc Fintype.card f.B * (Fintype.card (Port f.D) * (16 * (9 * c.dH)) + 16 * (9 * c.dH) + 4)
        ≤ (c.E / c.H * c.p ^ 2) * (500 * c.p ^ 2) := Nat.mul_le_mul hB hinner
      _ = 500 * (c.E / c.H * c.p ^ 4) := by ring
      _ ≤ c.p * (c.E / c.H * c.p ^ 4) := Nat.mul_le_mul_right _ (by
          have : 500 ≤ 2 ^ 9 := by decide
          exact this.trans (two_pow_le_p c (by decide)))
      _ = c.E / c.H * c.p ^ 5 := by ring
      _ ≤ c.E / c.H * c.p ^ 6 := Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide))
  have hB4 : Fintype.card f.B * (16 * span (fun w : Totals f => ∑ b : f.B, ind w b)) ≤
      c.E / c.H * c.p ^ 10003 := by
    calc Fintype.card f.B * (16 * span (fun w : Totals f => ∑ b : f.B, ind w b))
        ≤ (c.E / c.H * c.p ^ 2) * (16 * (2 * c.h)) := by gcongr
      _ = 32 * (c.E / c.H * c.p ^ 10002) := by rw [hch]; ring
      _ ≤ c.p * (c.E / c.H * c.p ^ 10002) := Nat.mul_le_mul_right _ (by omega)
      _ = c.E / c.H * c.p ^ 10003 := by ring
  have hmul_term : span (fun w : Totals f => ∑ b : f.B, ind w b) *
      (2048 * (1 + span (fun w : Totals f => ∑ b : f.B, ind w b) +
        span (fun _ : Totals f => Fintype.card t.Z))) ≤ c.p ^ 20002 := by
    have h1 : 1 + span (fun w : Totals f => ∑ b : f.B, ind w b) +
        span (fun _ : Totals f => Fintype.card t.Z) ≤ 5 * c.h := by
      have := c.h_pos; omega
    calc span (fun w : Totals f => ∑ b : f.B, ind w b) *
          (2048 * (1 + span (fun w : Totals f => ∑ b : f.B, ind w b) +
            span (fun _ : Totals f => Fintype.card t.Z)))
        ≤ (2 * c.h) * (2048 * (5 * c.h)) := by gcongr
      _ = 20480 * c.p ^ 20000 := by rw [hch]; ring
      _ ≤ c.p ^ 2 * c.p ^ 20000 := Nat.mul_le_mul_right _ (by
          have : 20480 ≤ 2 ^ 15 := by decide
          have : 2 ^ 15 ≤ c.p := two_pow_le_p c (by decide)
          nlinarith)
      _ = c.p ^ 20002 := by ring
  have hdiv_term : span (fun w : Totals f => ∑ b : f.B, sums w b) *
      (65536 * (1 + span (fun w : Totals f => ∑ b : f.B, sums w b) +
        span (fun w : Totals f => (∑ b : f.B, ind w b) * Fintype.card t.Z))) ≤ c.p ^ 20002 := by
    have h1 : 1 + span (fun w : Totals f => ∑ b : f.B, sums w b) +
        span (fun w : Totals f => (∑ b : f.B, ind w b) * Fintype.card t.Z) ≤ 7 * c.h := by
      have := c.h_pos; omega
    calc span (fun w : Totals f => ∑ b : f.B, sums w b) *
          (65536 * (1 + span (fun w : Totals f => ∑ b : f.B, sums w b) +
            span (fun w : Totals f => (∑ b : f.B, ind w b) * Fintype.card t.Z)))
        ≤ (2 * c.h) * (65536 * (7 * c.h)) := by gcongr
      _ = 917504 * c.p ^ 20000 := by rw [hch]; ring
      _ ≤ c.p ^ 2 * c.p ^ 20000 := Nat.mul_le_mul_right _ (by
          have : 917504 ≤ 2 ^ 20 := by decide
          have : 2 ^ 20 ≤ c.p := two_pow_le_p c (by decide)
          nlinarith)
      _ = c.p ^ 20002 := by ring
  have hrest :
      16 * max (span (fun w : Totals f =>
        (∑ b : f.B, sums w b) / ((∑ b : f.B, ind w b) * Fintype.card t.Z)))
        (span (fun _ : Totals f => (1 : ℕ))) +
      32 * max (span (fun w : Totals f =>
        (∑ b : f.B, sums w b) / ((∑ b : f.B, ind w b) * Fintype.card t.Z) + 1))
        (span (fun _ : Totals f => rad c)) ≤ c.p ^ 10002 := by
    have h1 : max (span (fun w : Totals f =>
        (∑ b : f.B, sums w b) / ((∑ b : f.B, ind w b) * Fintype.card t.Z)))
        (span (fun _ : Totals f => (1 : ℕ))) ≤ 2 * c.h := by
      have := c.h_pos; omega
    have h2 : max (span (fun w : Totals f =>
        (∑ b : f.B, sums w b) / ((∑ b : f.B, ind w b) * Fintype.card t.Z) + 1))
        (span (fun _ : Totals f => rad c)) ≤ 3 * c.h := by
      have := c.h_pos; omega
    have h3 : 16 * (2 * c.h) + 32 * (3 * c.h) = 128 * c.p ^ 10000 := by rw [hch]; ring
    have h4 : 128 * c.p ^ 10000 ≤ c.p ^ 10002 := by
      have : 128 ≤ c.p := (by decide : 128 ≤ 2 ^ 7).trans (two_pow_le_p c (by decide))
      exact mul_p_pow_le c this (by decide)
    omega
  have hEHpos := E_div_H_pos c
  have hle1 : c.p ^ 20002 ≤ c.E / c.H * c.p ^ 20002 := Nat.le_mul_of_pos_left _ hEHpos
  have hle2 : c.p ^ 10002 ≤ c.E / c.H * c.p ^ 20002 :=
    (p_pow_le_p_pow c (by decide)).trans hle1
  have hle3 : c.E / c.H * c.p ^ 5 ≤ c.E / c.H * c.p ^ 20002 :=
    Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide))
  have hle4 : c.E / c.H * c.p ^ 6 ≤ c.E / c.H * c.p ^ 20002 :=
    Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide))
  have hle5 : c.E / c.H * c.p ^ 10003 ≤ c.E / c.H * c.p ^ 20002 :=
    Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide))
  have hfin_le : 7 * (c.E / c.H * c.p ^ 20002) ≤ c.E / c.H * c.p ^ 200000 := by
    calc 7 * (c.E / c.H * c.p ^ 20002)
        ≤ c.p * (c.E / c.H * c.p ^ 20002) := Nat.mul_le_mul_right _ (by omega)
      _ = c.E / c.H * (c.p ^ 20002 * c.p) := by rw [mul_left_comm, mul_comm c.p]
      _ = c.E / c.H * c.p ^ 20003 := by rw [← pow_succ]
      _ ≤ c.E / c.H * c.p ^ 200000 := Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide))
  change
    ((Fintype.card f.B * (Fintype.card (Port f.D) * (16 * (9 * c.dH))) +
      Fintype.card f.B * (16 * span (fun w : Totals f => ∑ b : f.B, sums w b))) +
     (Fintype.card f.B * (Fintype.card (Port f.D) * (16 * (9 * c.dH)) + 16 * (9 * c.dH) + 4) +
      Fintype.card f.B * (16 * span (fun w : Totals f => ∑ b : f.B, ind w b)) + 0 +
      span (fun w : Totals f => ∑ b : f.B, ind w b) *
        (2048 * (1 + span (fun w : Totals f => ∑ b : f.B, ind w b) +
          span (fun _ : Totals f => Fintype.card t.Z)))) +
     span (fun w : Totals f => ∑ b : f.B, sums w b) *
       (65536 * (1 + span (fun w : Totals f => ∑ b : f.B, sums w b) +
         span (fun w : Totals f => (∑ b : f.B, ind w b) * Fintype.card t.Z))) + 0 +
     16 * max (span (fun w : Totals f =>
       (∑ b : f.B, sums w b) / ((∑ b : f.B, ind w b) * Fintype.card t.Z)))
       (span (fun _ : Totals f => (1 : ℕ))) + 0 +
     32 * max (span (fun w : Totals f =>
       (∑ b : f.B, sums w b) / ((∑ b : f.B, ind w b) * Fintype.card t.Z) + 1))
       (span (fun _ : Totals f => rad c))) ≤ c.E / c.H * c.p ^ 200000
  omega

/-- Stencil locations per base. -/
abbrev Loc := f.B → t.stencil.H → f.B × t.Y

/-- Finite window data. -/
abbrev Data := Fin (rad c + 1) ×
  (t.stencil.H → Report c (Port f.D) × (Port f.D → Vec t.k))

/-- Pattern data before plugging in addresses. -/
abbrev Local := f.B → Press.Local t.g t.k f.D t.D t.stencil.H

/-- Short data per base determining stencil rule input: global level plus totals and pack
shifts from a neighborhood. No addresses. -/
def data (g : t.PackedGraph) (w : Totals f) (loc : t.Loc) : f.B → t.Data :=
  let sources := fun b => (w b, fun d => (g.dart b d).2.2)
  let found := batch sources (fun p : f.B × t.stencil.H => (loc p.1 p.2).1)
  let q := t.level w
  fun b => (q, fun h => found (b, h))

/-- Window from finite data. -/
def window (x : t.Data) : Window t.k f.D t.stencil.H where
  μ h d := ((x.2 h).1 d).val / (Fintype.card t.Z : ℝ)
  shift h := (x.2 h).2
  level := x.1.val

/-- Therefore arbitrary stencil rule by tabulation. -/
def rules (x : f.B → t.Data) : t.Local :=
  tabulate c (fun d => t.stencil.rule (t.window d)) x t.two_mul_width_data_le

/-- Plug in locations. -/
def assemble (loc : t.Loc) (rules : t.Local) : t.Pat :=
  t.stencil.assemble loc rules

/-- Public design: pattern from graph and totals. -/
def design (g : t.PackedGraph) (w : Totals f) : t.Pat :=
  let loc := t.locations g
  t.assemble loc (t.rules (t.data g w loc))

lemma data_gates :
    Gates (fun p : t.PackedGraph × Totals f × t.Loc => t.data p.1 p.2.1 p.2.2)
      (toll c (shield 210000)) := by
  unfold data
  let S := t.PackedGraph × Totals f × t.Loc
  let D0 := Deck.own S
  have hg : Cost D0 (fun p : S => p.1.dart) 0 := CostAux.fst (CostAux.own S)
  have hw : Cost D0 (fun p : S => p.2.1) 0 := CostAux.fst (CostAux.snd (CostAux.own S))
  have hloc : Cost D0 (fun p : S => p.2.2) 0 := CostAux.snd (CostAux.snd (CostAux.own S))
  have hsrc : Cost D0 (fun (p : S) (b : f.B) => (p.2.1 b, fun d => (p.1.dart b d).2.2)) 0 := by
    have h := CostAux.pi (D := D0)
      (x := fun (p : S) (b : f.B) => (p.2.1 b, fun d => (p.1.dart b d).2.2))
      (ks := fun _ => 0) fun b => by
        have h1 : Cost D0 (fun p : S => p.2.1 b) 0 := CostAux.eval hw b
        have h2 : Cost D0 (fun (p : S) (d : Port f.D) => (p.1.dart b d).2.2) 0 := by
          have hp := CostAux.pi (D := D0)
            (x := fun (p : S) (d : Port f.D) => (p.1.dart b d).2.2)
            (ks := fun _ => 0) fun d =>
              CostAux.snd (CostAux.snd (CostAux.eval (CostAux.eval hg b) d))
          simpa using hp
        exact CostAux.pair h1 h2
    simpa using h
  have haddr : Cost D0 (fun (p : S) (bh : f.B × t.stencil.H) => (p.2.2 bh.1 bh.2).1) 0 := by
    have h := CostAux.pi (D := D0)
      (x := fun (p : S) (bh : f.B × t.stencil.H) => (p.2.2 bh.1 bh.2).1)
      (ks := fun _ => 0) fun bh =>
        CostAux.fst (CostAux.eval (CostAux.eval hloc bh.1) bh.2)
    simpa using h
  have hfound := CostAux.map (CostAux.pair hsrc haddr)
    (GatesAux.batch_wire (ι := f.B) (κ := f.B × t.stencil.H)
      (α := Report c (Port f.D) × (Port f.D → Vec t.k)))
  have hq : Cost D0 (fun p : S => t.level p.2.1) (toll c (shield 200000)) :=
    CostAux.le (CostAux.map hw t.level_gates) (by omega)
  have hout := CostAux.bind (CostAux.pair hq hfound) (by
    let D1 := deckAdd D0 (fun p : S => (t.level p.2.1,
      batch (fun b => (p.2.1 b, fun d => (p.1.dart b d).2.2))
        (fun bh : f.B × t.stencil.H => (p.2.2 bh.1 bh.2).1)))
    have hlast : Cost D1 (fun p : S => (t.level p.2.1,
        batch (fun b => (p.2.1 b, fun d => (p.1.dart b d).2.2))
          (fun bh : f.B × t.stencil.H => (p.2.2 bh.1 bh.2).1))) 0 := CostAux.last D0 _
    have hpi := CostAux.pi (D := D1)
      (x := fun (p : S) (b : f.B) => (t.level p.2.1, fun h =>
        batch (fun b => (p.2.1 b, fun d => (p.1.dart b d).2.2))
          (fun bh : f.B × t.stencil.H => (p.2.2 bh.1 bh.2).1) (b, h)))
      (ks := fun _ => 0) fun b =>
        CostAux.pair (CostAux.fst hlast) (by
          have hp := CostAux.pi (D := D1)
            (x := fun (p : S) (h : t.stencil.H) =>
              batch (fun b => (p.2.1 b, fun d => (p.1.dart b d).2.2))
                (fun bh : f.B × t.stencil.H => (p.2.2 bh.1 bh.2).1) (b, h))
            (ks := fun _ => 0) fun h => CostAux.eval (CostAux.snd hlast) (b, h)
          simpa using hp)
    simpa using hpi)
  refine CostAux.le hout ?_
  have hp100 := p_ge_100 c
  have hB := f.card_B_le
  have hH : Nat.card t.stencil.H.ty ≤ c.p := t.paths.trans t.tau_le_p
  have hN : Nat.card f.B + Nat.card (f.B × t.stencil.H.ty) ≤ c.E / c.H * c.p ^ 4 := by
    rw [Nat.card_prod]
    have h1 : Nat.card f.B * Nat.card t.stencil.H.ty ≤ c.E / c.H * c.p ^ 3 := by
      calc Nat.card f.B * Nat.card t.stencil.H.ty
          ≤ (c.E / c.H * c.p ^ 2) * c.p := Nat.mul_le_mul hB hH
        _ = c.E / c.H * c.p ^ 3 := by ring
    have h2 : c.E / c.H * c.p ^ 2 ≤ c.E / c.H * c.p ^ 3 :=
      Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide))
    calc Nat.card f.B + Nat.card f.B * Nat.card t.stencil.H.ty
        ≤ 2 * (c.E / c.H * c.p ^ 3) := by omega
      _ ≤ c.p * (c.E / c.H * c.p ^ 3) := Nat.mul_le_mul_right _ (by omega)
      _ = c.E / c.H * c.p ^ 4 := by ring
  have hW : width f.B + width (Report c (Port f.D) × (Port f.D → Vec t.k)) ≤ c.p ^ 20002 := by
    have hD : Nat.card (Port f.D) ≤ 2 * c.p := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
      have := f.dirs.trans (M_le_p c); omega
    have hk : t.k ≤ c.p := t.k_le.trans t.tau_le_p
    have hrep : width (Report c (Port f.D)) ≤ 16 * c.p ^ 2 := by
      calc width (Report c (Port f.D))
          ≤ Nat.card (Port f.D) * (8 * c.p) := width_report_le c
        _ ≤ (2 * c.p) * (8 * c.p) := Nat.mul_le_mul_right _ hD
        _ = 16 * c.p ^ 2 := by ring
    have hvec : width (Port f.D → Vec t.k) ≤ 2 * c.p ^ 2 := by
      rw [width_fun, Circuit.width_vec]
      calc Nat.card (Port f.D) * t.k ≤ (2 * c.p) * c.p := Nat.mul_le_mul hD hk
        _ = 2 * c.p ^ 2 := by ring
    rw [width_prod]
    have h1 := f.width_B_le
    have h2 : 18 * c.p ^ 2 ≤ c.p ^ 20001 := mul_p_pow_le c (by omega) (by decide)
    have h3 : 2 * c.p ^ 20001 ≤ c.p ^ 20002 := mul_p_pow_le c (by omega) (by decide)
    omega
  have hsort : 2 ^ shield 80 * sortCost (Nat.card f.B + Nat.card (f.B × t.stencil.H.ty))
      (width f.B + width (Report c (Port f.D) × (Port f.D → Vec t.k))) ≤
      toll c 100000 := by
    have hpow : 2 ^ shield 80 ≤ 2 ^ shield 1000 :=
      Nat.pow_le_pow_right (by decide) (by rw [shield_eq, shield_eq]; decide)
    exact (Nat.mul_le_mul_right _ hpow).trans
      (sortCost_toll_le c (by decide) hN hW (by decide))
  rw [shield_eq 200000, shield_eq 210000]
  have hadd := toll_add_le c (a := 200000) (b := 100000) (m := 210000) (by decide) (by decide)
  omega

lemma rules_gates : Gates t.rules (toll c (shield 200000)) := by
  unfold rules
  have h := Circuit.tabulate_gates c (I := f.B) (fun d => t.stencil.rule (t.window d))
    t.two_mul_width_data_le
  refine CostAux.le h ?_
  have hp100 := p_ge_100 c
  have hN : 2 ^ (c.h / 2) + Nat.card f.B ≤ c.E / c.H * c.p ^ 3 := by
    have h1 : 2 ^ (c.h / 2) ≤ c.E / c.H :=
      (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)).trans (two_pow_h_le_E_div_H c)
    have h2 : c.E / c.H ≤ c.E / c.H * c.p ^ 2 :=
      Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (ScaleAux.p_pos c))
    have h3 := f.card_B_le
    calc 2 ^ (c.h / 2) + Nat.card f.B
        ≤ 2 * (c.E / c.H * c.p ^ 2) := by omega
      _ ≤ c.p * (c.E / c.H * c.p ^ 2) := Nat.mul_le_mul_right _ (by omega)
      _ = c.E / c.H * c.p ^ 3 := by ring
  have hW : c.h + width (Press.Local t.g t.k f.D t.D t.stencil.H) ≤ c.p ^ 10001 := by
    have h1 := t.width_local_le
    have h2 : c.p ^ 10 ≤ c.p ^ 10000 := p_pow_le_p_pow c (by decide)
    have h3 : 2 * c.p ^ 10000 ≤ c.p ^ 10001 := mul_p_pow_le c (by omega) (by decide)
    rw [h_eq_p_pow]; omega
  rw [shield_eq 200000]
  exact sortCost_toll_le c (by decide) hN hW (by decide)

lemma assemble_gates :
    Gates (fun p : t.Loc × t.Local => t.assemble p.1 p.2) (toll c (shield 200000)) := by
  let S := t.Loc × t.Local
  let D0 := Deck.own S
  have hloc : Cost D0 (fun p : S => p.1) 0 := CostAux.fst (CostAux.own S)
  have hrules : Cost D0 (fun p : S => p.2) 0 := CostAux.snd (CostAux.own S)
  let locFlat (p : S) (bh : f.B × t.stencil.H) : f.B × t.Y := p.1 bh.1 bh.2
  have hlocFlat : Cost D0 locFlat 0 := by
    have h := CostAux.pi (D := D0) (x := locFlat) (ks := fun _ => 0) fun bh =>
      CostAux.eval (CostAux.eval hloc bh.1) bh.2
    simpa using h
  let Q1 := Bool × f.B × t.g.L × Port t.D
  let q1 (p : S) (q : Q1) : f.B × t.stencil.H :=
    (q.2.1, ((p.2 q.2.1).dart q.1 q.2.2.1 q.2.2.2).1)
  have hq1 : Cost D0 q1 0 := by
    have h := CostAux.pi (D := D0) (x := q1) (ks := fun _ => 0) fun q => by
      have hrb : Cost D0 (fun p : S => Circuit.localEquiv t.g t.k f.D t.D t.stencil.H (p.2 q.2.1)) 0 :=
        CostAux.eval hrules q.2.1
      have hdart : Cost D0 (fun p : S => (p.2 q.2.1).dart) 0 :=
        CostAux.fst (CostAux.snd (CostAux.snd hrb))
      have h1 : Cost D0 (fun p : S => ((p.2 q.2.1).dart q.1 q.2.2.1 q.2.2.2).1) 0 :=
        CostAux.fst (CostAux.eval (CostAux.eval (CostAux.eval hdart q.1) q.2.2.1) q.2.2.2)
      exact CostAux.pair (CostAux.const D0 q.2.1) h1
    simpa using h
  let res1 (p : S) : Q1 → f.B × t.Y := batch (locFlat p) (q1 p)
  have hres1 := CostAux.map (CostAux.pair hlocFlat hq1)
    (GatesAux.batch_wire (ι := f.B × t.stencil.H) (κ := Q1) (α := f.B × t.Y))
  let Q2 := Bool × f.B × t.g.L × t.g.C
  let q2 (p : S) (q : Q2) : f.B × t.stencil.H :=
    (q.2.1, ((p.2 q.2.1).pull q.1 q.2.2.1 q.2.2.2).1)
  have hq2 : Cost D0 q2 0 := by
    have h := CostAux.pi (D := D0) (x := q2) (ks := fun _ => 0) fun q => by
      have hrb : Cost D0 (fun p : S => Circuit.localEquiv t.g t.k f.D t.D t.stencil.H (p.2 q.2.1)) 0 :=
        CostAux.eval hrules q.2.1
      have hpull : Cost D0 (fun p : S => (p.2 q.2.1).pull) 0 :=
        CostAux.fst (CostAux.snd (CostAux.snd (CostAux.snd hrb)))
      have h1 : Cost D0 (fun p : S => ((p.2 q.2.1).pull q.1 q.2.2.1 q.2.2.2).1) 0 :=
        CostAux.fst (CostAux.eval (CostAux.eval (CostAux.eval hpull q.1) q.2.2.1) q.2.2.2)
      exact CostAux.pair (CostAux.const D0 q.2.1) h1
    simpa using h
  let res2 (p : S) : Q2 → f.B × t.Y := batch (locFlat p) (q2 p)
  have hres2 := CostAux.map (CostAux.pair hlocFlat hq2)
    (GatesAux.batch_wire (ι := f.B × t.stencil.H) (κ := Q2) (α := f.B × t.Y))
  have hboth : Cost D0 (fun p : S => t.assemble p.1 p.2) _ := CostAux.bind (CostAux.pair hres1 hres2) (by
    let D1 := deckAdd D0 (fun p : S => (res1 p, res2 p))
    have hrules1 : Cost D1 (fun p : S => p.2) 0 := CostAux.weaken hrules _
    have hr1 : Cost D1 res1 0 := CostAux.fst (CostAux.last D0 _)
    have hr2 : Cost D1 res2 0 := CostAux.snd (CostAux.last D0 _)
    have hlay : Cost D1 (fun (p : S) (b : t.Boxes) => (p.2 b.1).layout b.2) 0 := by
      have h := CostAux.pi (D := D1)
        (x := fun (p : S) (b : t.Boxes) => (p.2 b.1).layout b.2)
        (ks := fun _ => 0) fun b : t.Boxes => by
        have hrb : Cost D1 (fun p : S => Circuit.localEquiv t.g t.k f.D t.D t.stencil.H (p.2 b.1)) 0 :=
          CostAux.eval hrules1 b.1
        exact CostAux.eval (CostAux.fst hrb) b.2
      simpa using h
    have hown : Cost D1 (fun (p : S) (b : f.B) => (p.2 b).owner) 0 := by
      have h := CostAux.pi (D := D1)
        (x := fun (p : S) (b : f.B) => (p.2 b).owner)
        (ks := fun _ => 0) fun b : f.B => by
        have hrb : Cost D1 (fun p : S => Circuit.localEquiv t.g t.k f.D t.D t.stencil.H (p.2 b)) 0 :=
          CostAux.eval hrules1 b
        exact CostAux.fst (CostAux.snd hrb)
      simpa [Circuit.localEquiv] using h
    have hplan : Cost D1 (fun (p : S) (m : Bool) => (t.assemble p.1 p.2).plan m) 0 := by
      have h := CostAux.pi (D := D1)
        (x := fun (p : S) (m : Bool) => (t.assemble p.1 p.2).plan m)
        (ks := fun _ => 0) fun m : Bool => by
        have hgr : Cost D1 (fun p : S => ((t.assemble p.1 p.2).plan m).graph) 0 := by
          change Cost D1 (fun p : S => Circuit.frameEquiv _ _ _ (((t.assemble p.1 p.2).plan m).graph)) 0
          have hp := CostAux.pi (D := D1)
            (x := fun (p : S) (v : t.Cells) => (((t.assemble p.1 p.2).plan m).graph).dart v)
            (ks := fun _ => 0) fun v : t.Cells => by
            have hp2 := CostAux.pi (D := D1)
              (x := fun (p : S) (d : Port t.D) => (((t.assemble p.1 p.2).plan m).graph).dart v d)
              (ks := fun _ => 0) fun d : Port t.D => by
              have hrb : Cost D1 (fun p : S => Circuit.localEquiv t.g t.k f.D t.D t.stencil.H (p.2 v.1)) 0 :=
                CostAux.eval hrules1 v.1
              have hdart := CostAux.fst (CostAux.snd (CostAux.snd hrb))
              have ht2 := CostAux.snd (CostAux.eval (CostAux.eval (CostAux.eval hdart m) v.2) d)
              have hz := CostAux.eval hr1 (m, v.1, v.2, d)
              exact CostAux.pair (CostAux.pair (CostAux.fst hz) ht2) (CostAux.snd hz)
            simpa using hp2
          simpa [Circuit.frameEquiv] using hp
        have hpl : Cost D1 (fun p : S => ((t.assemble p.1 p.2).plan m).pull) 0 := by
          have hp := CostAux.pi (D := D1)
            (x := fun (p : S) (v : t.Cells) => ((t.assemble p.1 p.2).plan m).pull v)
            (ks := fun _ => 0) fun v : t.Cells => by
            have hp2 := CostAux.pi (D := D1)
              (x := fun (p : S) (a : t.g.C) => ((t.assemble p.1 p.2).plan m).pull v a)
              (ks := fun _ => 0) fun a : t.g.C => by
              have hrb : Cost D1 (fun p : S => Circuit.localEquiv t.g t.k f.D t.D t.stencil.H (p.2 v.1)) 0 :=
                CostAux.eval hrules1 v.1
              have hpull := CostAux.fst (CostAux.snd (CostAux.snd (CostAux.snd hrb)))
              have ht := CostAux.eval (CostAux.eval (CostAux.eval hpull m) v.2) a
              have hz := CostAux.eval hr2 (m, v.1, v.2, a)
              exact CostAux.pair (CostAux.pair (CostAux.fst hz) (CostAux.fst (CostAux.snd ht)))
                (CostAux.pair (CostAux.snd hz) (CostAux.snd (CostAux.snd ht)))
            simpa using hp2
          simpa [Circuit.frameEquiv] using hp
        have hrt : Cost D1 (fun p : S => ((t.assemble p.1 p.2).plan m).routes) 0 := by
          have hp := CostAux.pi (D := D1)
            (x := fun (p : S) (b : t.Boxes) => ((t.assemble p.1 p.2).plan m).routes b)
            (ks := fun _ => 0) fun b : t.Boxes => by
            have hrb : Cost D1 (fun p : S => Circuit.localEquiv t.g t.k f.D t.D t.stencil.H (p.2 b.1)) 0 :=
              CostAux.eval hrules1 b.1
            have hrts := CostAux.snd (CostAux.snd (CostAux.snd (CostAux.snd hrb)))
            exact CostAux.eval (CostAux.eval hrts m) b.2
          simpa using hp
        change Cost D1 (fun p : S => Circuit.planEquiv _ _ _ _ _ _ ((t.assemble p.1 p.2).plan m)) 0
        exact CostAux.pair hgr (CostAux.pair hpl hrt)
      simpa using h
    change Cost D1 (fun p : S => Circuit.patternEquiv _ _ _ _ _ _ (t.assemble p.1 p.2)) 0
    exact CostAux.pair hlay (CostAux.pair hown hplan))
  refine CostAux.le hboth ?_
  have hp100 := p_ge_100 c
  have hB := f.card_B_le
  have hH : Nat.card t.stencil.H.ty ≤ c.p := t.paths.trans t.tau_le_p
  have hL : Nat.card t.g.L.ty ≤ c.p := t.hosts.trans t.tau_le_p
  have hC : Nat.card t.g.C.ty ≤ c.p := t.seats.trans t.tau_le_p
  have hD' : Nat.card (Port t.D) ≤ 2 * c.p := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    have := t.dirs.trans (M_le_p c); omega
  have hBool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; decide
  have hBH : Nat.card (f.B × t.stencil.H.ty) ≤ c.E / c.H * c.p ^ 3 := by
    rw [Nat.card_prod]
    calc Nat.card f.B * Nat.card t.stencil.H.ty
        ≤ (c.E / c.H * c.p ^ 2) * c.p := Nat.mul_le_mul hB hH
      _ = c.E / c.H * c.p ^ 3 := by ring
  have hQ1 : Nat.card Q1 ≤ c.E / c.H * c.p ^ 5 := by
    unfold Q1
    rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, hBool]
    calc 2 * (Nat.card f.B * (Nat.card t.g.L.ty * Nat.card (Port t.D)))
        ≤ 2 * ((c.E / c.H * c.p ^ 2) * (c.p * (2 * c.p))) := by gcongr
      _ = 4 * (c.E / c.H * c.p ^ 4) := by ring
      _ ≤ c.p * (c.E / c.H * c.p ^ 4) := Nat.mul_le_mul_right _ (by omega)
      _ = c.E / c.H * c.p ^ 5 := by ring
  have hQ2 : Nat.card Q2 ≤ c.E / c.H * c.p ^ 5 := by
    unfold Q2
    rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, hBool]
    calc 2 * (Nat.card f.B * (Nat.card t.g.L.ty * Nat.card t.g.C.ty))
        ≤ 2 * ((c.E / c.H * c.p ^ 2) * (c.p * c.p)) := by gcongr
      _ = 2 * (c.E / c.H * c.p ^ 4) := by ring
      _ ≤ c.p * (c.E / c.H * c.p ^ 4) := Nat.mul_le_mul_right _ (by omega)
      _ = c.E / c.H * c.p ^ 5 := by ring
  have hN1 : Nat.card (f.B × t.stencil.H.ty) + Nat.card Q1 ≤ c.E / c.H * c.p ^ 6 := by
    have h1 : c.E / c.H * c.p ^ 3 ≤ c.E / c.H * c.p ^ 5 :=
      Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide))
    calc Nat.card (f.B × t.stencil.H.ty) + Nat.card Q1
        ≤ 2 * (c.E / c.H * c.p ^ 5) := by omega
      _ ≤ c.p * (c.E / c.H * c.p ^ 5) := Nat.mul_le_mul_right _ (by omega)
      _ = c.E / c.H * c.p ^ 6 := by ring
  have hN2 : Nat.card (f.B × t.stencil.H.ty) + Nat.card Q2 ≤ c.E / c.H * c.p ^ 6 := by
    have h1 : c.E / c.H * c.p ^ 3 ≤ c.E / c.H * c.p ^ 5 :=
      Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide))
    calc Nat.card (f.B × t.stencil.H.ty) + Nat.card Q2
        ≤ 2 * (c.E / c.H * c.p ^ 5) := by omega
      _ ≤ c.p * (c.E / c.H * c.p ^ 5) := Nat.mul_le_mul_right _ (by omega)
      _ = c.E / c.H * c.p ^ 6 := by ring
  have hW : width (f.B × t.stencil.H.ty) + width (f.B × t.Y) ≤ c.p ^ 20002 := by
    have wH : width t.stencil.H.ty ≤ c.p := by
      rw [Circuit.width_alpha]; exact (clog_two_le_self _).trans hH
    have wY : width t.Y ≤ c.p := by
      change width (Vec t.h × Vec (lo c)) ≤ c.p
      rw [width_prod, Circuit.width_vec, Circuit.width_vec]
      have h1 := t.high.trans f.high
      have h2 := hi_add_lo_add_block c
      have h3 := dH_le_p c
      omega
    rw [width_prod, width_prod]
    have hB1 := f.width_B_le
    have h2 : c.p + c.p ≤ c.p ^ 20001 := by
      have : c.p + c.p ≤ c.p ^ 2 := by nlinarith
      exact this.trans (p_pow_le_p_pow c (by decide : 2 ≤ 20001))
    have h3 : 3 * c.p ^ 20001 ≤ c.p ^ 20002 := mul_p_pow_le c (by omega) (by decide)
    omega
  have hpow : 2 ^ shield 80 ≤ 2 ^ shield 1000 :=
    Nat.pow_le_pow_right (by decide) (by rw [shield_eq, shield_eq]; decide)
  have h1 := (Nat.mul_le_mul_right _ hpow).trans
    (sortCost_toll_le c (by decide) hN1 hW (m := 100000) (by decide))
  have h2 := (Nat.mul_le_mul_right _ hpow).trans
    (sortCost_toll_le c (by decide) hN2 hW (m := 100000) (by decide))
  rw [shield_eq 200000]
  have hadd := toll_add_le c (a := 100000) (b := 100000) (m := 200000) (by decide) (by decide)
  omega

lemma design_gates :
    Gates (fun p : t.PackedGraph × Totals f => t.design p.1 p.2)
      (toll c (shield 220000)) := by
  unfold design
  let S := t.PackedGraph × Totals f
  let D0 := Deck.own S
  have hg : Cost D0 (fun p : S => p.1) 0 := CostAux.fst (CostAux.own S)
  have hw : Cost D0 (fun p : S => p.2) 0 := CostAux.snd (CostAux.own S)
  have hloc := CostAux.map hg t.locations_gates
  have hdata := CostAux.map (CostAux.pair hg (CostAux.pair hw hloc)) t.data_gates
  have hrules := CostAux.map hdata t.rules_gates
  have hass := CostAux.map (CostAux.pair hloc hrules) t.assemble_gates
  refine CostAux.le hass ?_
  simp only [shield_eq]
  have h1 : toll c 200000 ≤ toll c 210000 := toll_mono c (by decide)
  have h2 : 5 * toll c 210000 ≤ toll c 220000 :=
    mul_toll_le c (by have := p_ge_100 c; omega) (by decide)
  omega

variable (r : Fabric f.D f.B t.Z)

/-- Correct if totals correct and load bound (level clipping inert). -/
lemma design_eq (w : Totals f) (hw : ∀ b d, (w b d).val = r.total b d)
    (cap : ∀ z, r.load z ≤ f.loadCap) :
    t.design r.graph w = t.stencil.pattern r := by
  have hl : (t.level w).val = r.level := by
    have eq : (∑ b, if 0 < ∑ d, r.total b d then 1 else 0) = (univ.filter fun b => r.live b).card := by
      rw [Finset.card_filter]
      exact sum_congr rfl fun b _ => if_congr Iff.rfl rfl rfl
    dsimp only [level]
    simp_rw [hw, eq]
    apply min_eq_left
    refine (r.level_le _ cap).trans ?_
    unfold Format.loadCap rad
    rw [shield_eq, c.p_eq, c.H_eq, ← pow_mul, ← pow_mul]
    have h1 : f.progress * 2 ^ (c.dp * 2001) + 1 ≤ 2 ^ (c.dp * 2003) := by
      have hp100 := p_ge_100 c
      have hfp : f.progress ≤ 2 ^ c.dp := by rw [← c.p_eq]; exact f.early
      have hpos : 1 ≤ 2 ^ (c.dp * 2002) := Nat.one_le_pow _ _ (by decide)
      calc f.progress * 2 ^ (c.dp * 2001) + 1
          ≤ 2 ^ c.dp * 2 ^ (c.dp * 2001) + 1 := by gcongr
        _ = 2 ^ (c.dp * 2002) + 1 := by rw [← pow_add]; congr 1; ring
        _ ≤ 2 ^ (c.dp * 2002) + 2 ^ (c.dp * 2002) := by omega
        _ = 2 ^ (c.dp * 2002 + 1) := by rw [pow_succ]; ring
        _ ≤ 2 ^ (c.dp * 2003) := Nat.pow_le_pow_right (by decide) (by
            have := ScaleAux.dp_ge c; have hS : 1 ≤ c.S := by rw [c.S_eq]; exact Nat.one_le_pow _ _ (by decide)
            nlinarith)
    refine h1.trans (Nat.pow_le_pow_right (by decide) ?_)
    obtain ⟨_, _, _, _, _, _, ap, aj, aH, _, _⟩ := c.levels
    omega
  unfold design Stencil.pattern
  refine congrArg (t.stencil.assemble _) (funext fun b => ?_)
  refine congrArg t.stencil.rule ?_
  simp [window, data, batch, Stencil.window, locations, hw, hl, funext_iff, Fabric.mean]

end Turn

end DesignSec

/-! ## 2. File (`Press/File.lean`) -/

section FileSec

variable {c : Scale} {I K : Type}

/-- Reports by base `I`. -/
abbrev Form (c : Scale) (I K : Type) := I → Report c K

variable {Y : Type} [Fintype Y]

/-- Sum lane contributions into reports (mod radix; we'll use with sums fitting). -/
def fill (c : Scale) (f : I × Y → K → ℕ) : Form c I K :=
  fun i k => ⟨(∑ y, f (i, y) k) % rad c, Nat.mod_lt _ (pow_pos (ScaleAux.H_pos c) 8)⟩

lemma fill_eq (c : Scale) (f : I × Y → K → ℕ) (i : I) (k : K)
    (h : (∑ y, f (i, y) k) < rad c) :
    (fill c f i k).val = ∑ y, f (i, y) k := Nat.mod_eq_of_lt h

lemma claims_iff (test : I → Y → Mark K) (form : Form c I K)
    (hf : ∀ i k, (form i k).val = ∑ y, (test i y).2 k) (r : Form c I K) :
    (∀ i, Claims (test i) (r i)) ↔ (∀ z : I × Y, (test z.1 z.2).1) ∧ r = form := by
  constructor
  · intro h
    refine ⟨fun z => (h z.1).1 z.2, ?_⟩
    ext i k
    exact ((h i).2 k).trans (hf i k).symm
  · rintro ⟨h, rfl⟩ i
    exact ⟨fun y => h (i, y), hf i⟩

/-- Aggregate across bases. -/
def roll [Fintype I] (r : Form c I K) (k : K) := ∑ i, (r i k).val

lemma roll_eq [Fintype I] (f : I × Y → K → ℕ) (form : Form c I K)
    (hf : ∀ i k, (form i k).val = ∑ y, f (i, y) k) (k) :
    roll form k = ∑ z, f z k := by
  rw [Fintype.sum_prod_type]
  simp only [roll, hf]

lemma roll_bound [Fintype I] (r : Form c I K) (k : K) :
    roll r k ≤ Nat.card I * rad c := by
  unfold roll
  calc ∑ i : I, (r i k).val ≤ ∑ _i : I, rad c := sum_le_sum fun i _ => (r i k).isLt.le
    _ = Nat.card I * rad c := by rw [sum_const, card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

variable {A S : Type} [Fintype S]

lemma inner_gates : Gates (@inner c) (c.h ^ 8) := by
  unfold inner Fin.natAdd
  let D0 := Deck.own c.Inner
  have h1 : Cost D0 (fun a : c.Inner => a.1) 0 := CostAux.fst (CostAux.own c.Inner)
  have h2 : Cost D0 (fun a : c.Inner => a.2.val) 0 :=
    CostAux.fin_val (CostAux.snd (CostAux.own c.Inner))
  have hadd := CostAux.addNat (CostAux.const D0 c.extFill) h2
  have hfin := CostAux.fin (n := c.extFill + c.innerFill) (fun a => Nat.add_lt_add_left a.2.isLt _) hadd
  refine CostAux.le (CostAux.pair h1 hfin) ?_
  have hsp1 : span (fun _ : c.Inner => c.extFill) ≤ 2 * c.dT + 1 :=
    span_le_of_lt (fun _ => by
      have h1 : c.extFill ≤ c.T ^ 2 := Nat.sub_le _ _
      have h2 : c.T ^ 2 = 2 ^ (2 * c.dT) := by rw [c.T_eq, ← pow_mul, mul_comm]
      have h3 : 2 ^ (2 * c.dT) < 2 ^ (2 * c.dT + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
      omega)
  have hsp2 : span (fun a : c.Inner => a.2.val) ≤ 2 * c.dT + 1 :=
    span_le_of_lt (fun a => by
      have h1 : a.2.val < c.innerFill := a.2.isLt
      have h2 : c.innerFill ≤ c.T ^ 2 := Nat.div_le_self _ _
      have h3 : c.T ^ 2 = 2 ^ (2 * c.dT) := by rw [c.T_eq, ← pow_mul, mul_comm]
      have h4 : 2 ^ (2 * c.dT) < 2 ^ (2 * c.dT + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
      omega)
  have hch : 16 * (2 * c.dT + 1) ≤ c.h := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, ah⟩ := c.levels; omega
  have hle : c.h ≤ c.h ^ 8 := by
    simpa using Nat.pow_le_pow_right c.h_pos (by decide : 1 ≤ 8)
  omega

namespace Validator

variable (v : Validator c A S K)

/-- Issue validator jobs (one per base). -/
def jobs (args : I → A) (r : Form c I K) (src : I → S → c.Inner) : I → c.Job :=
  fun i => v.job (args i) (r i) (src i)

/-- Circuit using bulk lookup for keys: reports and parameters short; source addresses
needn't be. -/
lemma jobs_gates [Fintype I] [Bus A] [Finite (Bus.Pin A)] [Finite K]
    (small : 2 * width (A × Report c K) ≤ c.h)
    (bases : Nat.card I ≤ c.E / c.H * c.p ^ 8) :
    Gates (fun p : (I → A) × Form c I K × (I → S → c.Inner) =>
      v.jobs p.1 p.2.1 p.2.2) (toll c (shield 200000)) := by
  let P := (I → A) × Form c I K × (I → S → c.Inner)
  let D0 := Deck.own P
  have hargs : Cost D0 (fun p : P => p.1) 0 := CostAux.fst (CostAux.own P)
  have hr : Cost D0 (fun p : P => p.2.1) 0 := CostAux.fst (CostAux.snd (CostAux.own P))
  have hsrc : Cost D0 (fun p : P => p.2.2) 0 := CostAux.snd (CostAux.snd (CostAux.own P))
  have hpair : Cost D0 (fun (p : P) (i : I) => (p.1 i, p.2.1 i)) 0 := by
    have h := CostAux.pi (D := D0) (ks := fun _ => 0) fun i =>
      CostAux.pair (CostAux.eval hargs i) (CostAux.eval hr i)
    simpa using h
  have hkeys := CostAux.map hpair (Circuit.tabulate_gates c (I := I) v.key small)
  have hpi := CostAux.bind hkeys (by
    let D1 := deckAdd D0 (fun p : P => tabulate c v.key (fun i => (p.1 i, p.2.1 i)) small)
    have hk1 : Cost D1 (fun p : P => tabulate c v.key (fun i => (p.1 i, p.2.1 i)) small) 0 :=
      CostAux.last D0 _
    have hs1 : Cost D1 (fun p : P => p.2.2) 0 := CostAux.weaken hsrc _
    exact CostAux.pi (D := D1) (ks := fun _ => c.maxInputs * c.h ^ 8) fun i => by
      have hsz : Cost D1 (fun _ : P => v.ports.size) 0 := CostAux.const D1 v.ports.size
      have hki : Cost D1 (fun p : P => v.key (p.1 i, p.2.1 i)) 0 := CostAux.eval hk1 i
      have hinner : Cost D1 (fun (p : P) (j : c.Size) => inner (p.2.2 i (v.ports.name j)))
          (c.maxInputs * c.h ^ 8) := by
        have hp := CostAux.pi (D := D1) (ks := fun _ => c.h ^ 8) fun j : c.Size =>
          CostAux.le (CostAux.map (CostAux.eval (CostAux.eval hs1 i) (v.ports.name j)) inner_gates)
            (by omega)
        simpa [sum_const, card_univ, smul_eq_mul] using hp
      have hjob : Cost D1 (fun p : P => (⟨v.ports.size, v.key (p.1 i, p.2.1 i),
          fun j => inner (p.2.2 i (v.ports.name j))⟩ : c.Job)) (c.maxInputs * c.h ^ 8) := by
        change Cost D1 (fun p : P => Scale.jobEquiv c _) _
        exact CostAux.le (CostAux.pair hsz (CostAux.pair hki hinner)) (by omega)
      exact hjob)
  refine CostAux.le hpi ?_
  have hp100 := p_ge_100 c
  have hN : 2 ^ (c.h / 2) + Nat.card I ≤ c.E / c.H * c.p ^ 9 := by
    have h1 : 2 ^ (c.h / 2) ≤ c.E / c.H :=
      (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)).trans (two_pow_h_le_E_div_H c)
    have h2 : c.E / c.H ≤ c.E / c.H * c.p ^ 8 :=
      Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (ScaleAux.p_pos c))
    calc 2 ^ (c.h / 2) + Nat.card I
        ≤ 2 * (c.E / c.H * c.p ^ 8) := by omega
      _ ≤ c.p * (c.E / c.H * c.p ^ 8) := Nat.mul_le_mul_right _ (by omega)
      _ = c.E / c.H * c.p ^ 9 := by ring
  have hW : c.h + width c.TaskKey ≤ c.p ^ 10001 := by
    have wk : width c.TaskKey = c.p ^ 512 := by
      change width (Bits c.keyBits) = _
      rw [width_bits]; unfold Scale.keyBits; rw [shield_eq]
    rw [h_eq_p_pow, wk]
    have h1 : c.p ^ 512 ≤ c.p ^ 10000 := p_pow_le_p_pow c (by decide)
    have h2 : 2 * c.p ^ 10000 ≤ c.p ^ 10001 := mul_p_pow_le c (by omega) (by decide)
    omega
  have htab := sortCost_toll_le c (by decide) hN hW (m := 100000) (by decide)
  have hloop : (∑ _i : I, c.maxInputs * c.h ^ 8) ≤ toll c 100000 := by
    rw [sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, toll_eq]
    have hm : c.maxInputs = c.p ^ 128 := by unfold Scale.maxInputs; rw [shield_eq]
    rw [hm, h_eq_p_pow, ← pow_mul]
    calc Nat.card I * (c.p ^ 128 * c.p ^ (10000 * 8))
        ≤ (c.E / c.H * c.p ^ 8) * (c.p ^ 128 * c.p ^ (10000 * 8)) := Nat.mul_le_mul_right _ bases
      _ = c.E / c.H * c.p ^ (8 + (128 + 10000 * 8)) := by
        rw [mul_assoc (c.E / c.H), ← pow_add, ← pow_add]
      _ ≤ c.E / c.H * c.p ^ 100000 := Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide))
  rw [shield_eq 200000]
  have hadd := toll_add_le c (a := 100000) (b := 100000) (m := 200000) (by decide) (by decide)
  omega

end Validator

/-- Job product (without summing out scratch). -/
def verdict [Fintype I] (d : c.Dictionary) (x : c.Exterior) (u : c.Scratch)
    (jobs : I → c.Job) : ℚ :=
  ∏ i, ((jobs i).eval d x u : ℚ)

lemma yes_and (P Q : Prop) : yes (P ∧ Q) = yes P * yes Q := by
  by_cases h : P <;> simp [h, yes]

lemma verdict_concat {J : Type} [Fintype I] [Fintype J] (d : c.Dictionary) (x u)
    (a : I → c.Job) (b : J → c.Job) :
    verdict d x u (concat a b) = verdict d x u a * verdict d x u b := by
  rw [verdict, Fintype.prod_sum_type]; rfl

lemma audit_eq [Fintype I] (d : c.Dictionary) (x u) (P : Prop) (jobs : I → c.Job) :
    audit d x u (P, jobs) = yes P * verdict d x u jobs := by
  by_cases h : P <;> simp [audit, verdict, h, yes]

/-- Job verdict in terms of abstract marks as long as scratch access matches. -/
lemma Validator.Need.eval {v : Validator c A S K}
    {test : A → Y → (S → Bits c.q) → Mark K} {d}
    (h : v.Need test d) [Fintype I] (x u args r src)
    (raw : I → Y → Mark K)
    (eqn : ∀ i y, test (args i) y (u ∘ src i) = raw i y) :
    verdict d x u (v.jobs args r src) = yes (∀ i, Claims (raw i) (r i)) := by
  unfold Validator.Need at h
  simp_rw [verdict, Validator.jobs, h, cast_bitSign, eqn, prod_yes]

/-- Reindex a sum supported on uniquely constructed branches. -/
lemma sum_pay {B D : Type} [Fintype B] [Fintype D]
    (write : D → B) (decode : B → D) (left : Function.LeftInverse decode write)
    (wins : D → Prop) (value : B → ℚ) :
    (∑ b, if wins (decode b) ∧ b = write (decode b) then value b else 0) =
      ∑ d, if wins d then value (write d) else 0 := by
  rw [← sum_filter, ← sum_filter]
  refine sum_bij' (fun b _ => decode b) (fun d _ => write d) ?_ ?_ ?_ ?_ ?_
    <;> simp [left _]
    <;> grind

lemma short_of_width (B : Type) [Bus B] [Finite (Bus.Pin B)] (n : ℕ) (h : width B ≤ n) :
    Nat.clog 2 (Nat.card B) ≤ n :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    ((Bus.card B).trans (Nat.pow_le_pow_right (by decide) h))

/-- Recover the last field of a private word. -/
def field {B D : Type} (write : B × D ↪ Word c) (defaultVal : D) : Word c → D :=
  Function.extend write Prod.snd fun _ => defaultVal

lemma field_write {B D : Type} (write : B × D ↪ Word c) (e : D) (b : B) (d : D) :
    field write e (write (b, d)) = d := write.injective.extend_apply ..

end FileSec

/-! ## 3. Start (`Press/Start.lean`) -/

section StartSec

/-- Stage with no data. -/
abbrev emptyStage {c : Scale} (value : c.Exterior → ℚ) : Stage c where
  Public := Unit
  Local := Unit
  view _ := ()
  ok _ _ := True
  value _ _ := value

namespace Seed

variable {c : Scale} (g : c.Prepared)

/-- Initial stage: prepared value. -/
abbrev origin := emptyStage (g.eval (unlane c))

/-- Initial potential bound. -/
def big (c : Scale) := c.E * c.s ^ shield 500

variable (D : Alphabet) (dirs : Nat.card D.ty ≤ c.M)

/-- Start progress `1`. -/
abbrev fmt (dirs : Nat.card D.ty ≤ c.M) : Format c where
  n := hi c
  high := le_rfl
  progress := 1
  started := le_rfl
  early := ScaleAux.p_pos c
  B := Fin g.n
  bases := by rw [Nat.card_fin, one_mul]; exact g.small
  bus_size := by
    rw [width_fin, one_mul]
    have h1 : g.n ≤ 2 ^ (2 * c.h) :=
      g.small.trans ((graphSize_le c).trans (by
        have hE : c.E / c.H = 2 ^ (c.eLog - c.dH) := by
          rw [c.e_pow, c.H_eq, Scale.expDiv]
          obtain ⟨_, _, _, _, _, _, ap, aj, aH, at', ah⟩ := c.levels
          unfold Scale.eLog Scale.boxLog; omega
        rw [hE, c.p_eq, ← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        obtain ⟨_, _, _, _, _, _, ap, aj, aH, at', ah⟩ := c.levels
        unfold Scale.eLog Scale.boxLog; omega))
    have h2 : Nat.clog 2 g.n ≤ 2 * c.h :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h1
    have h3 : 2 ≤ c.h := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, ah⟩ := c.levels; omega
    nlinarith
  D := D
  dirs := dirs
  J := alphabet Unit
  slots := by simp

variable (e : Scale.Dir ↪ D)

include e in
lemma potential (j) (w : Weight) (ha : w.a ≤ c.M) (hb : w.b ≤ c.M) :
    (row e g j).web.potential w ≤ big c := by
  let r := (row e g j).web
  let n := Fintype.card (Fin g.n × First c)
  let l := 12 * L c
  have hW : r.W ≤ n * l := by
    unfold r n l
    rw [Seed.W]
    conv_rhs => rw [Fintype.card_prod, Fintype.card_fin]
    have : 6 * L c ≤ 12 * L c := by omega
    calc g.n * (Fintype.card (First c) * (6 * L c))
        = (g.n * Fintype.card (First c)) * (6 * L c) := by ring
      _ ≤ (g.n * Fintype.card (First c)) * (12 * L c) := Nat.mul_le_mul_left _ this
  have hv : r.V ≤ (n : ℝ) * l := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have en : r.energy = (n : ℝ) * (l : ℝ) ^ 2 := by
      unfold r Fabric.energy
      simp_rw [load]
      rw [sum_const, nsmul_eq_mul, card_univ]
    rw [en]
    calc
      _ ≤ (n : ℝ) * ((n : ℝ) * (l : ℝ) ^ 2) := by gcongr; exact r.n_le
      _ = _ := by ring
  change w.a * r.W + w.b * r.V ≤ _
  have : 0 ≤ r.V := Real.sqrt_nonneg _
  calc
    _ ≤ (c.M : ℝ) * ((n : ℝ) * l) + (c.M : ℝ) * ((n : ℝ) * l) := by gcongr; exact_mod_cast hW
    _ ≤ _ := by
      norm_cast
      unfold big n l
      rw [shield_eq, Fintype.card_prod, Fintype.card_fin]
      have hFL : Fintype.card (First c) * L c = c.H := by
        change Fintype.card (Vec (hi c) × Vec (lo c)) * 2 ^ block c = c.H
        rw [Fintype.card_prod, card_vec, card_vec, ← pow_add, ← pow_add, ← hi_add_lo_add_block c,
          c.H_eq]
      have hgn : g.n * c.H ≤ c.E * c.s ^ 400 := by
        calc g.n * c.H ≤ c.graphSize * c.H := Nat.mul_le_mul_right _ g.small
          _ ≤ c.graphExp := Nat.div_mul_le_self _ _
          _ = c.E * c.s ^ 400 := by unfold Scale.graphExp; rw [shield_eq]
      have h24M : 24 * c.M ≤ c.s ^ 100 := by
        rw [c.s_eq, ← pow_mul]
        have hM : c.M ≤ c.S := by
          obtain ⟨_, _, a0, ar, ad, aS, _, _, _, _, _⟩ := c.levels; omega
        have h1 : 24 * c.M ≤ 2 ^ (5 + c.S) := by
          have h24 : 24 ≤ 2 ^ 5 := by decide
          have hMS : c.M ≤ 2 ^ c.S := hM.trans Nat.lt_two_pow_self.le
          rw [pow_add]; exact Nat.mul_le_mul h24 hMS
        refine h1.trans (Nat.pow_le_pow_right (by decide) ?_)
        have hS := c.bit_bound
        omega
      calc c.M * (g.n * Fintype.card (First c) * (12 * L c)) +
            c.M * (g.n * Fintype.card (First c) * (12 * L c))
          = 24 * c.M * (g.n * (Fintype.card (First c) * L c)) := by ring
        _ = 24 * c.M * (g.n * c.H) := by rw [hFL]
        _ ≤ c.s ^ 100 * (c.E * c.s ^ 400) := Nat.mul_le_mul h24M hgn
        _ = c.E * c.s ^ 500 := by ring

lemma graphExp_le_radius (c : Scale) : c.graphExp ≤ radius c := by
  unfold Scale.graphExp radius
  rw [shield_eq]
  apply Nat.mul_le_mul_left
  have h1 : c.s ^ 400 ≤ c.p := s_pow_le_p c (by decide)
  have h2 : c.p ≤ c.H := by
    rw [c.p_eq, c.H_eq]
    apply Nat.pow_le_pow_right (by decide)
    obtain ⟨_, _, _, _, _, _, _, aj, aH, _, _⟩ := c.levels; omega
  have h3 : c.H ≤ c.H ^ 20 := by
    simpa using Nat.pow_le_pow_right (ScaleAux.H_pos c) (by decide : 1 ≤ 20)
  exact h1.trans (h2.trans h3)

/-- Initial header for exponent. -/
def head (dirs : Nat.card D.ty ≤ c.M) (e : Scale.Dir ↪ D)
    (j : c.GraphIndex) : Header (fmt g D dirs) :=
  ⟨graph e g, lines g, ⟨j.val, j.bound.trans (graphExp_le_radius c)⟩⟩

/-- Job parameters. -/
abbrev Token (c : Scale) := Params c × Bool

/-- Gate description adding lane. -/
abbrev Message (c : Scale) := Token c × First c

/-- Job parameters by exponent and base. -/
def token (j : c.GraphIndex) (v : Fin g.n) : Token c := (params g v, g.flag v j)

/-- Canonical initial file. -/
def make (write : Message c ↪ Word c) (j) (z : Fin g.n × First c) :=
  write (token g j z.1, z.2)

variable (s : Stock (fmt g D dirs))

/-- Local word test (empty statistics). -/
def test (write : Message c ↪ Word c) (z : Token c) (y : First c)
    (box : Unit → Bits c.q) : Mark Empty :=
  (s.o.see (box ()) y = write (z, y), Empty.elim)

/-- Verification job per base. -/
def work (v : Validator c (Token c) Unit Empty) (j : c.GraphIndex) (b : Fin g.n) : c.Job :=
  v.job (token g j b) Empty.elim (fun _ => s.p.loc b)

/-- Charge flag circuits (part of `Prepared`). -/
lemma gates (v : Validator c (Token c) Unit Empty) :
    Gates (fun p : Unit × c.GraphIndex =>
      (head g D dirs e p.2, True, work g D dirs s v p.2))
      (1 * charge c - 1) := by
  let task (b : Fin g.n) (flag : Bool) : c.Job :=
    v.job (params g b, flag) Empty.elim (fun _ => s.p.loc b)
  let S := Unit × c.GraphIndex
  let D0 := Deck.own S
  have hj : Cost D0 (fun p : S => p.2) 0 := CostAux.snd (CostAux.own S)
  have hexp : Cost D0 (fun p : S => (head g D dirs e p.2).exponent)
      (16 * (Nat.clog 2 (2 * radius c + 1) + 1)) := by
    change Cost D0 (fun p : S => (⟨p.2.val, p.2.bound.trans (graphExp_le_radius c)⟩ : Signed (radius c))) _
    exact CostAux.le (CostAux.map hj (castSigned_gates (graphExp_le_radius c))) (by omega)
  have hhead : Cost D0 (fun p : S => head g D dirs e p.2)
      (16 * (Nat.clog 2 (2 * radius c + 1) + 1)) := by
    change Cost D0 (fun p : S => headerEquiv _ (head g D dirs e p.2)) _
    have h := CostAux.pair (CostAux.const D0 (graph e g))
      (CostAux.pair (CostAux.const D0 (lines g)) hexp)
    exact CostAux.le h (by omega)
  have hwork : Cost D0 (fun (p : S) (b : Fin g.n) => work g D dirs s v p.2 b)
      (∑ _b : Fin g.n, (c.h ^ 2 + 4 * width c.Job)) := by
    refine CostAux.pi fun b => ?_
    have hfl : Cost D0 (fun p : S => g.flag b p.2) (c.h ^ 2) :=
      CostAux.le (CostAux.map hj (g.gates b)) (by omega)
    have hflp : Cost D0 (fun p : S => g.flag b p.2 = true) (c.h ^ 2) :=
      CostAux.le (CostAux.map hfl GatesAux.true_eq) (by omega)
    have hite := CostAux.itePin hflp (CostAux.const D0 (task b true))
      (CostAux.const D0 (task b false))
    refine CostAux.congr (CostAux.le hite (by omega)) (fun p => ?_)
    unfold work token task
    cases g.flag b p.2 <;> rfl
  have hall := CostAux.pair hhead (CostAux.pair (CostAux.const D0 True) hwork)
  refine CostAux.le hall ?_
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, one_mul, zero_add]
  have hp100 := p_ge_100 c
  have hrad_clog : Nat.clog 2 (2 * radius c + 1) ≤ 3 * c.h := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    unfold radius
    rw [c.e_pow, c.H_eq, ← pow_mul, ← pow_add]
    have h1 : 1 ≤ 2 ^ (c.eLog + c.dH * 20) := Nat.one_le_pow _ _ (by decide)
    calc 2 * 2 ^ (c.eLog + c.dH * 20) + 1
        ≤ 2 ^ (c.eLog + c.dH * 20 + 2) := by rw [pow_succ, pow_succ]; omega
      _ ≤ 2 ^ (3 * c.h) := Nat.pow_le_pow_right (by decide) (by
          obtain ⟨_, _, _, _, _, _, ap, aj, aH, at', ah⟩ := c.levels
          unfold Scale.eLog Scale.boxLog; omega)
  have hhead_le : 16 * (Nat.clog 2 (2 * radius c + 1) + 1) ≤ c.p ^ 10002 := by
    have h1 : 16 * (3 * c.h + 1) ≤ 64 * c.p ^ 10000 := by
      rw [← h_eq_p_pow]; have := c.h_pos; omega
    exact (by omega : 16 * (Nat.clog 2 (2 * radius c + 1) + 1) ≤ 16 * (3 * c.h + 1)).trans
      (h1.trans (mul_p_pow_le c (by omega) (by decide)))
  have hwJob : width c.Job ≤ c.p ^ 10130 := by
    change width (c.Size × c.TaskKey × (c.Size → c.Page × c.Addr)) ≤ _
    rw [width_prod, width_prod, width_bits, width_fun, width_prod, width_fin, width_fin, width_fin]
    have hsz : c.maxInputs = c.p ^ 128 := by unfold Scale.maxInputs; rw [shield_eq]
    have hkb : c.keyBits = c.p ^ 512 := by unfold Scale.keyBits; rw [shield_eq]
    have hc1 : Nat.clog 2 c.maxInputs ≤ c.p ^ 128 := by rw [hsz]; exact clog_two_le_self _
    have hpc : Nat.clog 2 c.pageCount ≤ 2 * c.h := by
      apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      unfold Scale.pageCount
      have h1 : c.P / c.q / c.T ≤ c.P := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
      have h2 : 2 * c.k * c.P ≤ 2 ^ (2 * c.h) := by
        have hk : 2 * c.k ≤ 2 ^ (c.M + 1) := by
          have : c.k ≤ 2 ^ c.M := c.k_upper.trans Nat.lt_two_pow_self.le
          rw [pow_succ]; omega
        rw [c.box_pow]
        calc 2 * c.k * 2 ^ c.boxLog ≤ 2 ^ (c.M + 1) * 2 ^ c.boxLog := Nat.mul_le_mul_right _ hk
          _ = 2 ^ (c.M + 1 + c.boxLog) := (pow_add _ _ _).symm
          _ ≤ 2 ^ (2 * c.h) := Nat.pow_le_pow_right (by decide) (by
              obtain ⟨_, _, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
              unfold Scale.boxLog; omega)
      exact (Nat.mul_le_mul_left _ h1).trans h2
    have had : Nat.clog 2 (c.extFill + c.innerFill) ≤ c.h := by
      apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      have h1 : c.extFill ≤ c.T ^ 2 := Nat.sub_le _ _
      have h2 : c.innerFill ≤ c.T ^ 2 := Nat.div_le_self _ _
      have h3 : c.T ^ 2 = 2 ^ (2 * c.dT) := by rw [c.T_eq, ← pow_mul, mul_comm]
      calc c.extFill + c.innerFill ≤ 2 ^ (2 * c.dT + 1) := by rw [pow_succ]; omega
        _ ≤ 2 ^ c.h := Nat.pow_le_pow_right (by decide) (by
            obtain ⟨_, _, _, _, _, _, _, _, _, _, ah⟩ := c.levels; omega)
    have h4 : Nat.card c.Size * (Nat.clog 2 c.pageCount + Nat.clog 2 (c.extFill + c.innerFill)) ≤
        3 * c.p ^ 10128 := by
      rw [Nat.card_fin, hsz]
      calc c.p ^ 128 * (Nat.clog 2 c.pageCount + Nat.clog 2 (c.extFill + c.innerFill))
          ≤ c.p ^ 128 * (2 * c.h + c.h) := by gcongr
        _ = 3 * c.p ^ 10128 := by rw [h_eq_p_pow]; ring
    have h5 : c.p ^ 128 ≤ c.p ^ 10128 := p_pow_le_p_pow c (by decide)
    have h6 : c.p ^ 512 ≤ c.p ^ 10128 := p_pow_le_p_pow c (by decide)
    have h7 : 5 * c.p ^ 10128 ≤ c.p ^ 10130 := mul_p_pow_le c (by omega) (by decide)
    rw [hkb]; omega
  have hper : c.h ^ 2 + 4 * width c.Job ≤ c.p ^ 20001 := by
    have h1 : c.h ^ 2 = c.p ^ 20000 := by rw [h_eq_p_pow, ← pow_mul]
    have h2 : c.p ^ 10130 ≤ c.p ^ 20000 := p_pow_le_p_pow c (by decide)
    have h3 : 5 * c.p ^ 20000 ≤ c.p ^ 20001 := mul_p_pow_le c (by omega) (by decide)
    omega
  have hgn : g.n * (c.h ^ 2 + 4 * width c.Job) ≤ c.E / c.H * c.p ^ 20002 := by
    calc g.n * (c.h ^ 2 + 4 * width c.Job)
        ≤ c.graphSize * c.p ^ 20001 := Nat.mul_le_mul g.small hper
      _ ≤ (c.E / c.H * c.p) * c.p ^ 20001 := Nat.mul_le_mul_right _ (graphSize_le c)
      _ = c.E / c.H * c.p ^ 20002 := by ring
  have hhead_le2 : 16 * (Nat.clog 2 (2 * radius c + 1) + 1) ≤ c.E / c.H * c.p ^ 20002 :=
    (hhead_le.trans (p_pow_le_p_pow c (by decide))).trans
      (Nat.le_mul_of_pos_left _ (E_div_H_pos c))
  unfold charge
  rw [shield_eq, toll_eq]
  have hfinal : 2 * (c.E / c.H * c.p ^ 20002) + 1 ≤ c.E / c.H * c.p ^ 1000000000 := by
    have hEH := E_div_H_pos c
    have hp20002 : 1 ≤ c.E / c.H * c.p ^ 20002 :=
      Nat.mul_pos hEH (Nat.one_le_pow _ _ (ScaleAux.p_pos c))
    calc 2 * (c.E / c.H * c.p ^ 20002) + 1
        ≤ 3 * (c.E / c.H * c.p ^ 20002) := by omega
      _ ≤ c.p * (c.E / c.H * c.p ^ 20002) := Nat.mul_le_mul_right _ (by omega)
      _ = c.E / c.H * (c.p ^ 20002 * c.p) := by rw [mul_left_comm, mul_comm c.p]
      _ = c.E / c.H * c.p ^ 20003 := by rw [← pow_succ]
      _ ≤ c.E / c.H * c.p ^ 1000000000 := Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide))
  omega

lemma card_message_clog_le (c : Scale) :
    Nat.clog 2 (Nat.card (Message c)) ≤ c.p ^ 20 := by
  let _ : Finite (Bool → ZMod 2 → Bool → SignType) := inferInstance
  let _ : Finite ((Scale.Dir → Bool) → Bool → ZMod 2 → Bool → SignType) := inferInstance
  let _ : Finite Truth := inferInstance
  let _ : Finite (Params c) := inferInstance
  let _ : Finite (Message c) := inferInstance
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  unfold Message Token Params
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_fin,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  have ht : Nat.card Truth ≤ 2 ^ 65536 := by
    have := card_truth; rwa [shield_eq] at this
  have hdb : Nat.card (Scale.Dir → Block c) = 2 ^ (6 * block c) := by
    rw [Nat.card_fun, Nat.card_fin, card_vector, ← pow_mul, mul_comm]
  have hfc : Nat.card (First c) = 2 ^ (hi c + lo c) := by
    change Nat.card (Vec (hi c) × Vec (lo c)) = _
    rw [Nat.card_prod, card_vector, card_vector, ← pow_add]
  have hdH_pow : c.dH ≤ 2 ^ c.dH := Nat.lt_two_pow_self.le
  rw [hdb, hfc]
  calc Nat.card Truth * (2 ^ (6 * block c) * c.dH) * 2 * 2 ^ (hi c + lo c)
      ≤ 2 ^ 65536 * (2 ^ (6 * block c) * 2 ^ c.dH) * 2 ^ 1 * 2 ^ (hi c + lo c) := by gcongr; norm_num
    _ = 2 ^ (65536 + 6 * block c + c.dH + 1 + (hi c + lo c)) := by
      simp only [← pow_add]; congr 1; ring
    _ ≤ 2 ^ (c.p ^ 20) := by
      apply Nat.pow_le_pow_right (by decide)
      have hp100 := p_ge_100 c
      have hdH := dH_le_p c
      have hdp := dp_le_p c
      have hbl : block c = 2000 * c.dp := by unfold block; rw [shield_eq]
      have hhl : hi c + lo c ≤ c.dH := by have := hi_add_lo_add_block c; omega
      have h1 : 65536 + 6 * block c + c.dH + 1 + (hi c + lo c) ≤ 12003 * c.p + 65537 := by
        rw [hbl]; omega
      have h2 : 12003 * c.p + 65537 ≤ c.p ^ 20 := by
        have h3 : 77540 ≤ c.p := (by decide : 77540 ≤ 2 ^ 17).trans (two_pow_le_p c (by decide))
        have h4 : 12003 * c.p + 65537 ≤ c.p * c.p := by nlinarith
        have h5 : c.p * c.p = c.p ^ 2 := by ring
        exact h4.trans (h5 ▸ p_pow_le_p_pow c (by decide))
      omega

lemma card_first_le_div (c : Scale) : Nat.card (First c) ≤ c.q / c.p ^ shield 300 := by
  change Nat.card (Vec (hi c) × Vec (lo c)) ≤ _
  rw [Nat.card_prod, card_vector, card_vector, ← pow_add, c.q_pow, c.p_eq, shield_eq, ← pow_mul,
    Scale.expDiv]
  · apply Nat.pow_le_pow_right (by decide)
    have h1 := hi_add_lo_add_block c
    unfold hi block at h1
    unfold hi Scale.qLog
    rw [shield_eq] at h1
    omega
  · obtain ⟨_, _, _, _, _, _, _, aj, aH, _, _⟩ := c.levels
    unfold Scale.qLog; omega

lemma strip_le_rent (c : Scale) : strip c ≤ rent c := by
  unfold strip rent
  exact Nat.div_le_div_left (p_pow_le_p_pow c (by decide)) (pow_pos (ScaleAux.p_pos c) 5)

/-- Thus one `Advance` using one slot. -/
lemma start (weight : Weight) (ha : weight.a ≤ c.M) (hb : weight.b ≤ c.M)
    (limit : ℕ) (l : big c ≤ limit) (e : Scale.Dir ↪ D) :
    ∃ s : Stock (fmt g D dirs), Advance (origin g) (s.stage weight limit) 0 1 := by
  let _ : Finite (Bool → ZMod 2 → Bool → SignType) := inferInstance
  let _ : Finite ((Scale.Dir → Bool) → Bool → ZMod 2 → Bool → SignType) := inferInstance
  let _ : Finite Truth := inferInstance
  let _ : Finite (Params c) := inferInstance
  let _ : Finite (Token c) := inferInstance
  let _ : Finite (Message c) := inferInstance
  obtain ⟨s, w, bot, read⟩ := Stock.create (fmt g D dirs) 0 (ScaleAux.p_pos c)
    (fun z : Message c => gate e z.1.1 z.1.2 z.2)
    (by
      unfold Format.codeBits; dsimp only [fmt]; rw [one_mul]
      exact card_message_clog_le c)
  obtain ⟨v, hv⟩ := Validator.build (test g D dirs s w) (fun z y label =>
    ((s.o.read (label ()) y).map (fun r => (r = w (z, y), Empty.elim))).le (fun _ => by
      unfold word probe; rw [shield_eq, shield_eq]; exact p_pow_le_p_pow c (by decide)))
    (card_first_le_div c) (by simp)
    (by
      have h1 : Nat.card (Token c) ≤ Nat.card (Message c) := by
        conv_rhs => unfold Message; rw [Nat.card_prod]
        exact Nat.le_mul_of_pos_right (Nat.card (Token c)) (by
          change 0 < Nat.card (Vec (hi c) × Vec (lo c))
          rw [Nat.card_prod, card_vector, card_vector]; positivity)
      exact ((Nat.clog_mono_right 2 h1).trans (card_message_clog_le c)).trans
        (by rw [shield_eq]; exact p_pow_le_p_pow c (by decide)))
    (by
      rw [Nat.card_unique]
      unfold Scale.maxInputs; rw [shield_eq]
      exact Nat.one_le_pow _ _ (ScaleAux.p_pos c))
    (ScaleAux.p_pos c)
  have eq (j) : s.row (head g D dirs e j) (make g w j) = row e g j := by
    have h : s.gate ∘ make g w j = (row e g j).gate := funext fun _ => read _
    unfold Stock.row; rw [h]; rfl
  refine ⟨s,
    { Seed := c.GraphIndex
      Secret := (fmt g D dirs).File
      Index := Fin g.n
      tape := s.tape
      need := v.Need (test g D dirs s w)
      valid := fun _ _ j z => z = make g w j
      info := fun _ => head g D dirs e
      hide := fun _ z => z
      jobs := fun _ j => (True, work g D dirs s v j) },
    { width_le := by
        change width c.GraphIndex ≤ _
        rw [one_mul]
        unfold charge
        rw [shield_eq, toll_eq]
        change width (Fin (2 * c.graphExp + 1)) ≤ _
        rw [width_fin]
        have h1 : Nat.clog 2 (2 * c.graphExp + 1) ≤ 3 * c.h := by
          apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
          unfold Scale.graphExp; rw [shield_eq, c.e_pow, c.s_eq, ← pow_mul, ← pow_add]
          have hpos : 1 ≤ 2 ^ (c.eLog + c.S * 400) := Nat.one_le_pow _ _ (by decide)
          calc 2 * 2 ^ (c.eLog + c.S * 400) + 1
              ≤ 2 ^ (c.eLog + c.S * 400 + 2) := by rw [pow_succ, pow_succ]; omega
            _ ≤ 2 ^ (3 * c.h) := Nat.pow_le_pow_right (by decide) (by
                obtain ⟨_, _, _, _, _, _, ap, aj, aH, at', ah⟩ := c.levels
                unfold Scale.eLog Scale.boxLog; omega)
        have h2 : 3 * c.h ≤ c.p ^ 1000000000 := by
          rw [h_eq_p_pow]
          exact mul_p_pow_le c (by have := p_ge_100 c; omega) (by decide)
        exact (h1.trans h2).trans (Nat.le_mul_of_pos_left _ (E_div_H_pos c))
      count := by
        change Nat.card (Fin g.n) ≤ _
        rw [Nat.card_fin, one_mul]
        unfold charge; rw [shield_eq, toll_eq]
        exact g.small.trans ((graphSize_le c).trans
          (Nat.mul_le_mul_left _ (by simpa using p_pow_le_p_pow c (by decide : 1 ≤ 1000000000))))
      before := by
        have := s.p.before s.o
        rw [bot, floorAt, zero_mul, zero_add] at this
        rw [floorAt, zero_add, one_mul]
        exact this
      after := fun _ => by simp [floorAt]
      dict := hv
      gates := gates g D dirs e s v
      view := fun _ => rfl
      ok := ?_
      load := ?_
      test := ?_
      near := ?_ }⟩
  · intro _ _ j z _ h
    change z = _ at h; subst z
    change s.Valid weight limit (head g D dirs e j) _
    refine ⟨thin g, ?_, ?_, ?_, ?_⟩ <;> rw [eq]
    · exact good ..
    · exact small e g j
    · intro z; rw [load]
      unfold Format.loadCap L block
      dsimp only [fmt]
      rw [one_mul, shield_eq, shield_eq, c.p_eq, ← pow_mul]
      have h12 : 12 ≤ 2 ^ c.dp := (by decide : 12 ≤ 100).trans (by rw [← c.p_eq]; exact p_ge_100 c)
      calc 12 * 2 ^ (2000 * c.dp)
          ≤ 2 ^ c.dp * 2 ^ (2000 * c.dp) := Nat.mul_le_mul_right _ h12
        _ = 2 ^ (c.dp * 2001) := by rw [← pow_add]; congr 1; ring
    · exact (potential g D e j weight ha hb).trans (by exact_mod_cast l)
  · intro _ _ j _ p _ _
    change (∑ b, (work g D dirs s v j b).uses p) ≤ _
    simp only [work, v.uses, Fintype.sum_unique]
    rw [one_mul]
    exact (s.p.charge p).trans (strip_le_rent c)
  · intro _ u j d x _ need
    change v.Need (test g D dirs s w) d at need
    change audit d x u (True, work g D dirs s v j) = yes (s.tape.get u = make g w j)
    rw [audit, ite_eq_left trivial]
    unfold Validator.Need at need
    simp_rw [work, need, cast_bitSign]
    rw [prod_yes]
    apply congrArg yes
    simp only [Claims, test]
    apply propext
    constructor
    · intro h; funext ⟨b, y⟩; exact (h b).1 y
    · exact fun h b => ⟨fun y => congrFun h (b, y), fun k => k.elim⟩
  · intro _ _ x _
    simp only [Draft.pay, Stock.stage]
    simp_rw [sum_ite_eq' univ, ite_eq_left (mem_univ _), Stock.value, eq]
    dsimp only [head]
    suffices (g.eval (unlane c) x) = _ from this ▸ NearV3.refl _
    exact sum_congr rfl fun j _ => congrArg (_ * ·) (eval e g j x).symm

end Seed

end StartSec

/-! ## 4. Compressed (`Press/Compressed.lean`) -/

section CompressedSec

variable (c : Scale)

/-- Final potential (hence width) bound needed. -/
def target := c.E / c.r ^ shield 4000

/-- Can expand any prepared network to a stage with target potential and leave room for two
final slots. -/
def Compressed : Prop :=
  ∀ g : c.Prepared, ∃ (f : Format c) (s : Stock f) (w : Weight) (n : ℕ),
    n + 2 ≤ c.p ∧ Run (Seed.origin g) (s.stage w (target c)) n

end CompressedSec

/-! ## 5. Survey (`Press/Survey.lean`) -/

section SurveySec

namespace Turn

variable {c : Scale} {f : Format c} (t : Turn f)

/-- Claims for port totals and mixer scores. -/
abbrev Measure := Port f.D ⊕ t.Index

/-- Survey report. -/
abbrev Summary := Form c f.B t.Measure

/-- Contribution per new lane (use mixer index zero for totals). -/
def record (w : t.Index → Vec t.k → Port f.D → ℕ) : t.Measure → ℕ
  | .inl d => ∑ k, w 0 k d
  | .inr i => score (w i)

/-- Arbitrary fixed choice (tabulatable). -/
def choose (best : t.Index → Prop) : t.Index :=
  if h : ∃ i, best i then h.choose else 0

/-- Pick mixer minimizing aggregate score. -/
def vote (r : t.Summary) : t.Index :=
  t.choose fun i => ∀ j, roll r (.inr i) ≤ roll r (.inr j)

lemma two_mul_width_index_prop_le : 2 * width (t.Index → Prop) ≤ c.h := by
  rw [width_fun, width_prop, mul_one, h_eq_p_pow]
  have hp100 := p_ge_100 c
  calc 2 * Nat.card t.Index ≤ 2 * c.p ^ 2 := Nat.mul_le_mul_left 2 t.card_index_le
    _ ≤ c.p ^ 10000 := mul_p_pow_le c (by omega) (by decide)

lemma vote_gates : Gates t.vote (toll c (shield 200000)) := by
  unfold vote
  let D0 := Deck.own t.Summary
  have hroll_lt (r : t.Summary) (i : t.Index) : roll r (.inr i) < 2 ^ (2 * c.h) := by
    have h1 := roll_bound r (.inr i)
    have h2 : Nat.card f.B * rad c < 2 ^ (2 * c.h) := by
      have hB := f.card_B_le
      have hE : c.E / c.H = 2 ^ (c.eLog - c.dH) := by
        rw [c.e_pow, c.H_eq, Scale.expDiv]
        obtain ⟨_, _, _, _, _, _, ap, aj, aH, at', ah⟩ := c.levels
        unfold Scale.eLog Scale.boxLog; omega
      unfold rad
      rw [c.H_eq, ← pow_mul]
      calc Nat.card f.B * 2 ^ (c.dH * 8)
          ≤ (c.E / c.H * c.p ^ 2) * 2 ^ (c.dH * 8) := Nat.mul_le_mul_right _ hB
        _ = 2 ^ (c.eLog - c.dH + c.dp * 2 + c.dH * 8) := by
          rw [hE, c.p_eq, ← pow_mul, ← pow_add, ← pow_add]
        _ < 2 ^ (2 * c.h) := by
          apply Nat.pow_lt_pow_right (by decide)
          obtain ⟨_, _, _, _, _, _, ap, aj, aH, at', ah⟩ := c.levels
          unfold Scale.eLog Scale.boxLog; omega
    exact h1.trans_lt h2
  have hsp_roll (i : t.Index) : span (fun r : t.Summary => roll r (.inr i)) ≤ 2 * c.h :=
    span_le_of_lt (fun r => hroll_lt r i)
  have hrolls : Cost D0 (fun (r : t.Summary) (i : t.Index) => roll r (.inr i))
      (Nat.card t.Index * (Nat.card f.B * (16 * (2 * c.h)))) := by
    have h := CostAux.pi (D := D0)
      (x := fun (r : t.Summary) (i : t.Index) => roll r (.inr i))
      (ks := fun _ => Nat.card f.B * (16 * (2 * c.h))) fun i => by
      have hs := CostAux.sumNat (D := D0) (f := fun (r : t.Summary) (b : f.B) => (r b (.inr i)).val)
        (ks := fun _ => 0) univ (fun b =>
          CostAux.fin_val (CostAux.eval (CostAux.eval (CostAux.own t.Summary) b) (.inr i)))
      rw [sum_const_zero, zero_add, card_univ, ← Nat.card_eq_fintype_card] at hs
      exact CostAux.le hs (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 16 (hsp_roll i)))
    simpa only [sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] using h
  have hbest : Cost D0 (fun (r : t.Summary) (i : t.Index) =>
      ∀ j : t.Index, roll r (.inr i) ≤ roll r (.inr j))
      (Nat.card t.Index * (Nat.card f.B * (16 * (2 * c.h))) +
        Nat.card t.Index * (Nat.card t.Index * (16 * (2 * c.h) + 1) + Nat.card t.Index)) := by
    refine CostAux.bind hrolls ?_
    let D1 := deckAdd D0 (fun (r : t.Summary) (i : t.Index) => roll r (.inr i))
    have hl : Cost D1 (fun (r : t.Summary) (i : t.Index) => roll r (.inr i)) 0 := CostAux.last D0 _
    have h := CostAux.pi (D := D1)
      (x := fun (r : t.Summary) (i : t.Index) => ∀ j : t.Index, roll r (.inr i) ≤ roll r (.inr j))
      (ks := fun _ => Nat.card t.Index * (16 * (2 * c.h) + 1) + Nat.card t.Index) fun i => by
        have hle := CostAux.pi (D := D1)
          (x := fun (r : t.Summary) (j : t.Index) => roll r (.inr i) ≤ roll r (.inr j))
          (ks := fun _ => 16 * (2 * c.h) + 1) fun j => by
          have hc := CostAux.leNat (CostAux.eval hl i) (CostAux.eval hl j)
          have hsi := hsp_roll i
          have hsj := hsp_roll j
          exact CostAux.le hc (by omega)
        have hall := CostAux.map hle (GatesAux.allFin (ι := t.Index))
        simpa only [sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] using hall
    simpa only [sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] using h
  have htab : Cost D0 (fun r : t.Summary =>
      tabulate c t.choose (fun _ : Unit => fun i => ∀ j, roll r (.inr i) ≤ roll r (.inr j))
        t.two_mul_width_index_prop_le ())
      ((Nat.card t.Index * (Nat.card f.B * (16 * (2 * c.h))) +
        Nat.card t.Index * (Nat.card t.Index * (16 * (2 * c.h) + 1) + Nat.card t.Index)) +
        2 ^ shield 1000 * sortCost (2 ^ (c.h / 2) + Nat.card Unit) (c.h + width t.Index)) := by
    have hconst : Cost D0 (fun (r : t.Summary) (_ : Unit) (i : t.Index) =>
        ∀ j : t.Index, roll r (.inr i) ≤ roll r (.inr j))
        (Nat.card t.Index * (Nat.card f.B * (16 * (2 * c.h))) +
          Nat.card t.Index * (Nat.card t.Index * (16 * (2 * c.h) + 1) + Nat.card t.Index)) := by
      have h := CostAux.pi (D := D0)
        (x := fun (r : t.Summary) (_ : Unit) (i : t.Index) =>
          ∀ j : t.Index, roll r (.inr i) ≤ roll r (.inr j))
        (ks := fun _ : Unit =>
          Nat.card t.Index * (Nat.card f.B * (16 * (2 * c.h))) +
          Nat.card t.Index * (Nat.card t.Index * (16 * (2 * c.h) + 1) + Nat.card t.Index))
        (fun _ => hbest)
      simpa using h
    exact CostAux.eval (CostAux.map hconst
      (Circuit.tabulate_gates c (I := Unit) t.choose t.two_mul_width_index_prop_le)) ()
  refine CostAux.le htab ?_
  have hp100 := p_ge_100 c
  have hI := t.card_index_le
  have hB := f.card_B_le
  have hEHpos := E_div_H_pos c
  have hpart1 : Nat.card t.Index * (Nat.card f.B * (16 * (2 * c.h))) ≤ toll c 100000 := by
    rw [toll_eq, h_eq_p_pow]
    calc Nat.card t.Index * (Nat.card f.B * (16 * (2 * c.p ^ 10000)))
        ≤ c.p ^ 2 * ((c.E / c.H * c.p ^ 2) * (16 * (2 * c.p ^ 10000))) := by gcongr
      _ = 32 * (c.E / c.H * (c.p ^ 2 * c.p ^ 2 * c.p ^ 10000)) := by ring
      _ = 32 * (c.E / c.H * c.p ^ 10004) := by rw [← pow_add, ← pow_add]
      _ ≤ c.p * (c.E / c.H * c.p ^ 10004) := Nat.mul_le_mul_right _ (by omega)
      _ = c.E / c.H * c.p ^ 10005 := by rw [show (10005 : ℕ) = 10004 + 1 by decide, pow_succ]; ring
      _ ≤ c.E / c.H * c.p ^ 100000 := Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide))
  have hpart2 : Nat.card t.Index * (Nat.card t.Index * (16 * (2 * c.h) + 1) + Nat.card t.Index) ≤
      toll c 100000 := by
    rw [toll_eq]
    have h1 : Nat.card t.Index * (Nat.card t.Index * (16 * (2 * c.h) + 1) + Nat.card t.Index) ≤
        c.p ^ 2 * (c.p ^ 2 * (33 * c.h) + c.p ^ 2) := by
      have := c.h_pos
      gcongr
      omega
    have h2 : c.p ^ 2 * (c.p ^ 2 * (33 * c.h) + c.p ^ 2) ≤ 34 * c.p ^ 10004 := by
      have hch1 : 1 ≤ c.h := c.h_pos
      have hle : c.p ^ 2 * (c.p ^ 2 * (33 * c.h) + c.p ^ 2) ≤
          c.p ^ 2 * (c.p ^ 2 * (33 * c.h) + c.p ^ 2 * c.h) := by
        gcongr; exact Nat.le_mul_of_pos_right _ hch1
      calc c.p ^ 2 * (c.p ^ 2 * (33 * c.h) + c.p ^ 2)
          ≤ c.p ^ 2 * (c.p ^ 2 * (33 * c.h) + c.p ^ 2 * c.h) := hle
        _ = 34 * (c.p ^ 4 * c.h) := by ring
        _ = 34 * c.p ^ 10004 := by rw [h_eq_p_pow, ← pow_add]
    have h3 : 34 * c.p ^ 10004 ≤ c.p ^ 100000 := mul_p_pow_le c (by omega) (by decide)
    exact (h1.trans (h2.trans h3)).trans (Nat.le_mul_of_pos_left _ hEHpos)
  have hpart3 : 2 ^ shield 1000 * sortCost (2 ^ (c.h / 2) + Nat.card Unit) (c.h + width t.Index) ≤
      toll c 100000 := by
    have hN : 2 ^ (c.h / 2) + Nat.card Unit ≤ c.E / c.H * c.p ^ 1 := by
      rw [Nat.card_unique, pow_one]
      have h1 : 2 ^ (c.h / 2) ≤ c.E / c.H :=
        (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)).trans (two_pow_h_le_E_div_H c)
      calc 2 ^ (c.h / 2) + 1 ≤ 2 * (c.E / c.H) := by omega
        _ ≤ c.p * (c.E / c.H) := Nat.mul_le_mul_right _ (by omega)
        _ = c.E / c.H * c.p := by ring
    have hW : c.h + width t.Index ≤ c.p ^ 10001 := by
      rw [width_fin, h_eq_p_pow]
      have hwi : Nat.clog 2 (Mix.rounds f.n t.k (lo c)) ≤ c.p ^ 2 :=
        (clog_two_le_self _).trans (by simpa [Nat.card_fin] using t.card_index_le)
      have h1 : c.p ^ 2 ≤ c.p ^ 10000 := p_pow_le_p_pow c (by decide)
      have h2 : 2 * c.p ^ 10000 ≤ c.p ^ 10001 := mul_p_pow_le c (by omega) (by decide)
      omega
    exact sortCost_toll_le c (by decide) hN hW (by decide)
  rw [shield_eq 200000]
  have h3 : 3 * toll c 100000 ≤ toll c 200000 := mul_toll_le c (by omega) (by decide)
  omega

lemma wins_vote (r : t.Summary) (j : t.Index) :
    roll r (.inr (t.vote r)) ≤ roll r (.inr j) := by
  obtain ⟨i, hi⟩ := Finite.exists_min (fun i => roll r (.inr i))
  have h : ∃ i, ∀ j, roll r (.inr i) ≤ roll r (.inr j) := ⟨i, hi⟩
  rw [vote, choose, dite_eq_left h]
  exact h.choose_spec j

/-- Extract reported totals. -/
def totals (r : t.Summary) : Totals f := fun b d => r b (.inl d)

/-- Then design pattern. -/
def pattern (a : Header f) (r : t.Summary) : t.Pat :=
  t.design (t.packGraph a.graph (t.vote r)) (t.totals r)

lemma pattern_gates :
    Gates (fun p : Header f × t.Summary => t.pattern p.1 p.2)
      (toll c (shield 230000)) := by
  unfold pattern
  let S := Header f × t.Summary
  let D0 := Deck.own S
  have hp1 : Cost D0 (fun p : S => headerEquiv f p.1) 0 := CostAux.fst (CostAux.own S)
  have ha : Cost D0 (fun p : S => p.1.graph) 0 := CostAux.fst hp1
  have hr : Cost D0 (fun p : S => p.2) 0 := CostAux.snd (CostAux.own S)
  have hv := CostAux.map hr t.vote_gates
  have hpg := CostAux.map (CostAux.pair ha hv) t.packGraph_gates
  have htot : Cost D0 (fun p : S => t.totals p.2) 0 := by
    have h := CostAux.pi (D := D0)
      (x := fun (p : S) (b : f.B) => t.totals p.2 b)
      (ks := fun _ => 0) fun b : f.B => by
      have hp := CostAux.pi (D := D0)
        (x := fun (p : S) (d : Port f.D) => p.2 b (.inl d))
        (ks := fun _ => 0) fun d : Port f.D =>
        CostAux.eval (CostAux.eval hr b) (.inl d)
      have hp0 : Cost D0 (fun (p : S) (d : Port f.D) => p.2 b (.inl d)) 0 := by
        simpa only [sum_const_zero] using hp
      exact hp0
    simpa only [sum_const_zero] using h
  have hd := CostAux.map (CostAux.pair hpg htot) t.design_gates
  refine CostAux.le hd ?_
  simp only [shield_eq]
  have h1 : toll c 200000 ≤ toll c 220000 := toll_mono c (by decide)
  have h2 : 3 * toll c 220000 ≤ toll c 230000 :=
    mul_toll_le c (by have := p_ge_100 c; omega) (by decide)
  omega

/-- Validator for survey jobs. -/
abbrev Surveyor := Validator c Unit Unit t.Measure

variable (s : Stock f)

/-- Lap mark: one pack per mixer from a single chunk of the old file. -/
def census (_ : Unit) (y : t.Y) (z : Unit → Bits c.q) : Mark t.Measure :=
  (True, t.record fun i k =>
    (s.gate (s.o.see (z ()) ((t.mix i).get (y, k)))).w)

lemma surveyor (n) (hn : n < c.p) :
    ∃ v : t.Surveyor, Reserved n (n + 1) (v.Need (t.census s)) := by
  have hp100 := p_ge_100 c
  refine Validator.build _ (fun _ y label => ?_) ?_ ?_ ?_ ?_ hn
  · exact ((Read.array fun i => Read.array fun k =>
      s.o.read (label ()) ((t.mix i).get (y, k))).map
      (fun m => (True, t.record fun i k => (s.gate (m i k)).w))).le (fun _ => by
        unfold word probe; rw [shield_eq, shield_eq]
        have hI := t.card_index_le
        have hk : Nat.card (Vec t.k) ≤ c.p := by rw [card_vector]; exact t.pack.trans t.tau_le_p
        calc Nat.card t.Index * (Nat.card (Vec t.k) * c.p ^ 128)
            ≤ c.p ^ 2 * (c.p * c.p ^ 128) := by gcongr
          _ = c.p ^ 131 := by ring
          _ ≤ c.p ^ 256 := p_pow_le_p_pow c (by decide))
  · have hY : Nat.card t.Y ≤ Nat.card (First c) := by
      change Nat.card (Vec t.h × Vec (lo c)) ≤ Nat.card (Vec (hi c) × Vec (lo c))
      simp only [Nat.card_prod, card_vector]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (t.high.trans f.high))
    exact hY.trans (Seed.card_first_le_div c)
  · unfold Measure
    rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
      shield_eq]
    have hD : Nat.card f.D.ty ≤ c.p := f.dirs.trans (M_le_p c)
    have hI := t.card_index_le
    have h1 : Nat.card f.D.ty * 2 + Nat.card t.Index ≤ 3 * c.p ^ 2 := by
      have : c.p ≤ c.p ^ 2 := by nlinarith
      omega
    exact h1.trans (mul_p_pow_le c (by omega) (by decide : 2 + 1 ≤ 32))
  · rw [Nat.card_unique]; simp
  · rw [Nat.card_unique]; unfold Scale.maxInputs; rw [shield_eq]
    exact Nat.one_le_pow _ _ (ScaleAux.p_pos c)

/-- Issue survey jobs. -/
def survey (v : t.Surveyor) (r : t.Summary) :=
  v.jobs (fun _ => ()) r fun b _ => s.p.loc b

lemma survey_gates (v : t.Surveyor) :
    Gates (t.survey s v) (toll c (shield 210000)) := by
  unfold survey
  have hp100 := p_ge_100 c
  have hsmall : 2 * width (Unit × Report c t.Measure) ≤ c.h := by
    rw [width_prod, width_unit, zero_add, h_eq_p_pow]
    have hM : Nat.card t.Measure ≤ 3 * c.p ^ 2 := by
      unfold Measure
      rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
      have hD : Nat.card f.D.ty ≤ c.p := f.dirs.trans (M_le_p c)
      have hI := t.card_index_le
      have : c.p ≤ c.p ^ 2 := by nlinarith
      omega
    calc 2 * width (Report c t.Measure)
        ≤ 2 * (Nat.card t.Measure * (8 * c.p)) := Nat.mul_le_mul_left 2 (width_report_le c)
      _ ≤ 2 * ((3 * c.p ^ 2) * (8 * c.p)) := by gcongr
      _ = 48 * c.p ^ 3 := by ring
      _ ≤ c.p ^ 10000 := mul_p_pow_le c (by omega) (by decide)
  have hbases : Nat.card f.B ≤ c.E / c.H * c.p ^ 8 :=
    f.card_B_le.trans (Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide)))
  let D0 := Deck.own t.Summary
  have h := CostAux.map
    (CostAux.pair (CostAux.const D0 (fun _ : f.B => ()))
      (CostAux.pair (CostAux.own t.Summary) (CostAux.const D0 (fun (b : f.B) (_ : Unit) => s.p.loc b))))
    (v.jobs_gates (I := f.B) hsmall hbases)
  refine CostAux.le h ?_
  rw [shield_eq, shield_eq]
  exact (by omega : 0 + (0 + 0) + toll c 200000 ≤ toll c 200000).trans (toll_mono c (by decide))

lemma survey_uses (v : t.Surveyor) (r p) :
    (∑ b, (t.survey s v r b).uses p) ≤ rent c := by
  simp only [survey, Validator.jobs, v.uses, Fintype.sum_unique]
  exact (s.p.charge p).trans (Seed.strip_le_rent c)

end Turn

end SurveySec

end Conjectures.Bsd.UpperSsFlatsBarrierV3.Press
