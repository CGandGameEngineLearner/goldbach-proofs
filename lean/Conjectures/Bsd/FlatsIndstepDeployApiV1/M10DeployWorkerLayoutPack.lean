import Mathlib
import Conjectures.Bsd.FlatsIndstepDeployApiV1.M09DeployScanScriptBlocks

/-!
Deploy Worker, Layout, and Pack for `FlatsIndstepDeployApiV1`.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/HeckeWeil/Flats/Deploy/{Worker,Layout,Pack}.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.FlatsIndstepDeployApiV1

open scoped Classical
open Finset
open Conjectures.Bsd.ShaFlatsIndstepV1

namespace ScaleDeploy

/-! ### Shared arithmetic & SignType helpers -/

lemma cast_sign_prod {α : Type*} (s : Finset α) (f : α → SignType) :
    ((∏ i ∈ s, f i : SignType) : ℚ) = ∏ i ∈ s, (f i : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih]
    cases f a <;> cases (∏ i ∈ s, f i) <;> simp

lemma signMul_gates : Gates (fun p : SignType × SignType => p.1 * p.2) 64 := by
  let S := SignType × SignType
  let D0 := Deck.own S
  have h1 : Cost D0 (fun p : S => p.1) 0 := CostAux.fst (CostAux.own S)
  have h2 : Cost D0 (fun p : S => p.2) 0 := CostAux.snd (CostAux.own S)
  have hp1 : Cost D0 (fun p : S => p.1 = SignType.pos) (2 * width SignType) :=
    CostAux.le (CostAux.map (CostAux.pair h1 (CostAux.const D0 SignType.pos)) GatesAux.eq_pin) (by omega)
  have hn1 : Cost D0 (fun p : S => p.1 = SignType.neg) (2 * width SignType) :=
    CostAux.le (CostAux.map (CostAux.pair h1 (CostAux.const D0 SignType.neg)) GatesAux.eq_pin) (by omega)
  have hp2 : Cost D0 (fun p : S => p.2 = SignType.pos) (2 * width SignType) :=
    CostAux.le (CostAux.map (CostAux.pair h2 (CostAux.const D0 SignType.pos)) GatesAux.eq_pin) (by omega)
  have hn2 : Cost D0 (fun p : S => p.2 = SignType.neg) (2 * width SignType) :=
    CostAux.le (CostAux.map (CostAux.pair h2 (CostAux.const D0 SignType.neg)) GatesAux.eq_pin) (by omega)
  have hneg : Cost D0 (fun p : S => -p.2) (2 * width SignType + 2 * width SignType + 8 * width SignType) := by
    have ha := CostAux.itePin hn2 (CostAux.const D0 SignType.pos) (CostAux.const D0 SignType.zero)
    have hb := CostAux.itePin hp2 (CostAux.const D0 SignType.neg) ha
    refine CostAux.congr (CostAux.le hb (by omega)) (fun p => ?_)
    cases p.2 <;> simp
  have hmid := CostAux.itePin hn1 hneg (CostAux.const D0 SignType.zero)
  have hres := CostAux.itePin hp1 h2 hmid
  have hw : width SignType = 2 := by
    change width (Option Bool) = 2
    rw [width_option, width_bool]
  refine CostAux.congr (CostAux.le hres (by rw [hw]; omega)) (fun p => ?_)
  cases p.1 <;> simp

lemma signProd_gates {ι : Type} [Fintype ι] (s : Finset ι) :
    Gates (fun f : ι → SignType => ∏ i ∈ s, f i) (64 * s.card) := by
  induction s using Finset.induction_on with
  | empty =>
    exact CostAux.le (CostAux.const (Deck.own (ι → SignType)) (1 : SignType)) (by simp)
  | @insert a s ha ih =>
    have h1 := CostAux.map (CostAux.pair (CostAux.eval (CostAux.own (ι → SignType)) a) ih) signMul_gates
    rw [Finset.card_insert_of_notMem ha]
    refine CostAux.congr (CostAux.le h1 (by omega)) (fun f => ?_)
    exact (Finset.prod_insert ha).symm

lemma pageCount_mul_T (c : Scale) : c.pageCount * c.T = 2 * c.k * (c.P / c.q) := by
  unfold Scale.pageCount
  obtain ⟨m, hm⟩ := ScaleAux.q_mul_T_dvd_P c
  have hq : 0 < c.q := ScaleAux.q_pos c
  have hT : 0 < c.T := ScaleAux.T_pos c
  have hPq : c.P / c.q = c.T * m := by
    rw [hm, mul_assoc, Nat.mul_div_cancel_left _ hq]
  rw [hPq, Nat.mul_div_cancel_left _ hT]
  ring

lemma pageCount_le (c : Scale) : c.pageCount ≤ 2 * c.k * c.P := by
  unfold Scale.pageCount
  exact Nat.mul_le_mul_left _ ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _))

lemma clog_pageCount_le (c : Scale) : Nat.clog 2 c.pageCount ≤ 2 * c.h := by
  apply ScaleAux.clog_le_of_le_pow
  have hk : 2 * c.k ≤ 2 ^ (2 * c.S) := by
    have hk1 := ScaleAux.k_le_S c
    have hS := ScaleAux.S_ge c
    have hdS := ScaleAux.dS_ge c
    have hR := ScaleAux.R_ge c
    have hR0 := ScaleAux.R0_ge c
    have hM := ScaleAux.M_ge c
    have := Nat.lt_two_pow_self (n := c.S)
    calc 2 * c.k ≤ 2 * c.S := by omega
      _ ≤ 2 ^ c.S + 2 ^ c.S := by omega
      _ = 2 ^ (c.S + 1) := by rw [pow_succ, mul_two]
      _ ≤ 2 ^ (2 * c.S) := ScaleAux.two_pow_le_two_pow_iff (by omega)
  have hdp := ScaleAux.dp_ge c
  have hS := ScaleAux.S_ge c
  have hdS := ScaleAux.dS_ge c
  have hR := ScaleAux.R_ge c
  have hR0 := ScaleAux.R0_ge c
  have hM := ScaleAux.M_ge c
  have hh := ScaleAux.h_ge c
  have hdT := ScaleAux.dT_ge c
  have hdJ := ScaleAux.dJ_ge c
  calc c.pageCount ≤ 2 * c.k * c.P := pageCount_le c
    _ ≤ 2 ^ (2 * c.S) * 2 ^ (c.h + 10000 * c.dp - 4 * c.S) := by
        rw [ScaleAux.P_pow2 c]; exact Nat.mul_le_mul_right _ hk
    _ = 2 ^ (2 * c.S + (c.h + 10000 * c.dp - 4 * c.S)) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (2 * c.h) := ScaleAux.two_pow_le_two_pow_iff (by omega)

lemma P_div_q_pow2 (c : Scale) :
    c.P / c.q = 2 ^ (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp)) := by
  have hdp := ScaleAux.dp_ge c
  have hS := ScaleAux.S_ge c
  have hdJ := ScaleAux.dJ_ge c
  have hdT := ScaleAux.dT_ge c
  have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  rw [ScaleAux.P_pow2 c, ScaleAux.q_pow2 c, Nat.pow_div (by omega) (by decide)]

lemma P_div_h_pow2 (c : Scale) :
    c.P / c.h = 2 ^ (c.h - 4 * c.S) := by
  have hdp := ScaleAux.dp_ge c
  have hS := ScaleAux.S_ge c
  have hdJ := ScaleAux.dJ_ge c
  have hdT := ScaleAux.dT_ge c
  have hh := ScaleAux.h_ge c
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c; have hdS := ScaleAux.dS_ge c
  rw [ScaleAux.P_pow2 c]
  nth_rw 2 [ScaleAux.h_pow2 c]
  rw [Nat.pow_div (by omega) (by decide)]
  congr 1; omega

lemma P_div_q_mul_q_div_h (c : Scale) :
    (c.P / c.q) * (c.q / c.h) = c.P / c.h := by
  have hdp := ScaleAux.dp_ge c
  have hS := ScaleAux.S_ge c
  have hdJ := ScaleAux.dJ_ge c
  have hdT := ScaleAux.dT_ge c
  have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c; have hdS := ScaleAux.dS_ge c
  rw [P_div_q_pow2 c, P_div_h_pow2 c, ScaleAux.q_pow2 c]
  nth_rw 2 [ScaleAux.h_pow2 c]
  rw [Nat.pow_div (by omega) (by decide), ← pow_add]
  congr 1; omega

lemma P_div_q_mul_q (c : Scale) : (c.P / c.q) * c.q = c.P := by
  have hdp := ScaleAux.dp_ge c
  have hS := ScaleAux.S_ge c
  have hdJ := ScaleAux.dJ_ge c
  have hdT := ScaleAux.dT_ge c
  have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  rw [P_div_q_pow2 c, ScaleAux.q_pow2 c, ← pow_add, ScaleAux.P_pow2 c]
  congr 1; omega

lemma bankCount_mul_bankLen_le (c : Scale) :
    bankCount c * bankLen c ≤ 4 * c.k * (c.P / c.q) + 2 * c.maxInputs := by
  unfold bankCount bankLen
  rw [add_mul, one_mul, pageCount_mul_T c]
  have h1 : 2 * c.k * (c.P / c.q) / c.maxInputs * (2 * c.maxInputs) =
      2 * (2 * c.k * (c.P / c.q) / c.maxInputs * c.maxInputs) := by ring
  have h2 := Nat.div_mul_le_self (2 * c.k * (c.P / c.q)) c.maxInputs
  have h3 : 2 * (2 * c.k * (c.P / c.q)) = 4 * c.k * (c.P / c.q) := by ring
  omega

lemma bankCount_mul_bankLen_mul_q_le (c : Scale) :
    bankCount c * bankLen c * c.q ≤ 4 * c.k * c.P + 2 * c.maxInputs * c.q := by
  calc bankCount c * bankLen c * c.q
      ≤ (4 * c.k * (c.P / c.q) + 2 * c.maxInputs) * c.q :=
        Nat.mul_le_mul_right c.q (bankCount_mul_bankLen_le c)
    _ = 4 * c.k * ((c.P / c.q) * c.q) + 2 * c.maxInputs * c.q := by ring
    _ = 4 * c.k * c.P + 2 * c.maxInputs * c.q := by rw [P_div_q_mul_q c]

lemma two_maxInputs_mul_q_le_P (c : Scale) : 2 * c.maxInputs * c.q ≤ c.P := by
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c; have hdS := ScaleAux.dS_ge c
  have hdp := ScaleAux.dp_ge c
  have hS := ScaleAux.S_ge c
  have hdJ := ScaleAux.dJ_ge c
  have hdT := ScaleAux.dT_ge c
  have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  rw [ScaleAux.maxInputs_pow2 c, ScaleAux.q_pow2 c, ScaleAux.P_pow2 c]
  calc 2 * 2 ^ (128 * c.dp) * 2 ^ (c.dH - 20 * c.dp)
      = 2 ^ (1 + 128 * c.dp + (c.dH - 20 * c.dp)) := by rw [pow_add, pow_add, pow_one]
    _ ≤ 2 ^ (c.h + 10000 * c.dp - 4 * c.S) := ScaleAux.two_pow_le_two_pow_iff (by omega)

lemma k_mul_le_s (c : Scale) (a : ℕ) (ha : a ≤ 1024) : a * c.k ≤ c.s := by
  have hk := ScaleAux.k_le_S c
  have hS := ScaleAux.S_ge c
  have hdS := ScaleAux.dS_ge c
  have hR := ScaleAux.R_ge c
  have hR0 := ScaleAux.R0_ge c
  have hM := ScaleAux.M_ge c
  rw [c.s_eq]
  have h1 : a * c.k ≤ 2 ^ 10 * 2 ^ c.dS := by
    rw [← c.S_eq]; have : a ≤ 2 ^ 10 := by omega
    exact Nat.mul_le_mul this hk
  calc a * c.k ≤ 2 ^ 10 * 2 ^ c.dS := h1
    _ = 2 ^ (10 + c.dS) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ c.S := ScaleAux.two_pow_le_two_pow_iff (by omega)

lemma bankCount_mul_bankLen_mul_q_le_Ps (c : Scale) :
    bankCount c * bankLen c * c.q ≤ c.P * c.s := by
  have h1 := bankCount_mul_bankLen_mul_q_le c
  have h2 := two_maxInputs_mul_q_le_P c
  have h3 : 4 * c.k + 1 ≤ c.s := by
    have := k_mul_le_s c 8 (by decide); have := c.k_lower; omega
  calc bankCount c * bankLen c * c.q
      ≤ 4 * c.k * c.P + c.P := by linarith
    _ = c.P * (4 * c.k + 1) := by ring
    _ ≤ c.P * c.s := Nat.mul_le_mul_left c.P h3

lemma settingLen_pow2 (c : Scale) :
    c.settingLen = 2 ^ (c.h + 10000 * c.dp - 4 * c.S - 8 * c.dJ) := by
  have hdp := ScaleAux.dp_ge c
  have hS := ScaleAux.S_ge c
  have hdJ := ScaleAux.dJ_ge c
  have hdT := ScaleAux.dT_ge c
  have hh := ScaleAux.h_ge c
  unfold Scale.settingLen
  rw [ScaleAux.P_pow2 c, c.J_eq, ← pow_mul, mul_comm c.dJ 8,
    Nat.pow_div (by omega) (by decide)]

lemma taskCost_pow2 (c : Scale) :
    c.taskCost = 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 9 * c.dJ) := by
  have hdp := ScaleAux.dp_ge c
  have hS := ScaleAux.S_ge c
  have hdJ := ScaleAux.dJ_ge c
  have hdT := ScaleAux.dT_ge c
  have hh := ScaleAux.h_ge c
  unfold Scale.taskCost
  rw [ScaleAux.E_pow2 c, c.J_eq, ← pow_mul, mul_comm c.dJ 9,
    Nat.pow_div (by omega) (by decide)]

lemma E_div_J_pow2 (c : Scale) (m : ℕ) (hm : m ≤ 20) :
    c.E / c.J ^ m = 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - m * c.dJ) := by
  have hdp := ScaleAux.dp_ge c
  have hS := ScaleAux.S_ge c
  have hdJ := ScaleAux.dJ_ge c
  have hdT := ScaleAux.dT_ge c
  have hh := ScaleAux.h_ge c
  have hle : m * c.dJ ≤ c.dT + (c.h + 10000 * c.dp - 4 * c.S) := by
    have : m * c.dJ ≤ 20 * c.dJ := Nat.mul_le_mul_right c.dJ hm
    omega
  rw [ScaleAux.E_pow2 c, c.J_eq, ← pow_mul, mul_comm c.dJ m,
    Nat.pow_div hle (by decide)]

lemma pow2_le_J (c : Scale) (a : ℕ) (ha : a ≤ 1000000 * c.dp) : 2 ^ a ≤ c.J := by
  have hdJ := ScaleAux.dJ_ge c
  rw [c.J_eq]
  exact ScaleAux.two_pow_le_two_pow_iff (by omega)

lemma two_pow_le_s (c : Scale) (a : ℕ) (ha : a ≤ 10000) : 2 ^ a ≤ c.s := by
  have hS := ScaleAux.S_ge c
  have hdS := ScaleAux.dS_ge c
  have hR := ScaleAux.R_ge c
  have hR0 := ScaleAux.R0_ge c
  have hM := ScaleAux.M_ge c
  rw [c.s_eq]
  exact ScaleAux.two_pow_le_two_pow_iff (by omega)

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

lemma NeZero_pageCount (c : Scale) : NeZero c.pageCount := ⟨(ScaleAux.pageCount_pos c).ne'⟩
lemma NeZero_T (c : Scale) : NeZero c.T := ⟨(ScaleAux.T_pos c).ne'⟩
lemma NeZero_maxInputs (c : Scale) : NeZero c.maxInputs := ⟨(ScaleAux.maxInputs_pos c).ne'⟩
lemma NeZero_q (c : Scale) : NeZero c.q := ⟨(ScaleAux.q_pos c).ne'⟩
lemma NeZero_q_div_h (c : Scale) : NeZero (c.q / c.h) := ⟨(ScaleAux.q_div_h_pos c).ne'⟩
lemma NeZero_two_pow_h (c : Scale) : NeZero (2 ^ c.h) := ⟨(pow_pos (by decide : 0 < 2) c.h).ne'⟩
lemma NeZero_addr (c : Scale) : NeZero (c.extFill + c.innerFill) := ⟨(ScaleAux.addr_pos c).ne'⟩

/-! ### Worker (`Deploy/Worker.lean`) -/

instance (c : Scale) : Finite (Challenge c) := Finite.of_equiv _ (challengeEquiv c).symm
instance (c : Scale) : Finite (Sheet c) := Finite.of_equiv _ (sheetEquiv c).symm

structure Pageant (c : Scale) where
  keypad : Keypad c
  script : Bank c → Script c
  slot : Bank c → Position c → c.Slot

def pageantEquiv (c : Scale) :
    Pageant c ≃ Keypad c × (Bank c → Script c) × (Bank c → Position c → c.Slot) where
  toFun p := (p.keypad, p.script, p.slot)
  invFun q := ⟨q.1, q.2.1, q.2.2⟩
  left_inv p := by cases p; rfl
  right_inv q := by cases q; rfl

instance (c : Scale) : Bus (Pageant c) := Bus.equiv (pageantEquiv c)
instance (c : Scale) : Finite (Bus.Pin (Pageant c)) :=
  inferInstanceAs (Finite (Bus.Pin (Keypad c × (Bank c → Script c) × (Bank c → Position c → c.Slot))))
instance (c : Scale) : Ready (Pageant c) := by
  let _ : NeZero c.pageCount := NeZero_pageCount c
  let _ : NeZero c.T := NeZero_T c
  let _ : Ready c.Slot := readyProd
  let _ : Ready (Position c → c.Slot) := readyPi
  let _ : Ready (Bank c → Position c → c.Slot) := readyPi
  let _ : Ready (Bank c → Script c) := readyPi
  let _ : Ready (Keypad c) := readyPi
  let _ : Ready ((Bank c → Script c) × (Bank c → Position c → c.Slot)) := readyProd
  let _ : Ready (Keypad c × (Bank c → Script c) × (Bank c → Position c → c.Slot)) := readyProd
  exact ReadyAux.equiv (pageantEquiv c)

lemma pageant_width {c : Scale} : width (Pageant c) ≤ c.settingLen := by
  change width (Keypad c × (Bank c → Script c) × (Bank c → Position c → c.Slot)) ≤ c.settingLen
  simp only [width_prod, width_fun, width_option, width_fin, width_bool, Nat.card_fin, mul_one]
  have hdp := ScaleAux.dp_ge c
  have hS := ScaleAux.S_ge c
  have hdS := ScaleAux.dS_ge c
  have hR := ScaleAux.R_ge c
  have hR0 := ScaleAux.R0_ge c
  have hM := ScaleAux.M_ge c
  have hdJ := ScaleAux.dJ_ge c
  have hdT := ScaleAux.dT_ge c
  have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  have hset := settingLen_pow2 c
  have h1 : Nat.card (Challenge c) ≤ c.settingLen / 4 := by
    have hch := challenge_card c
    rw [hset, show (4 : ℕ) = 2 ^ 2 by decide, Nat.pow_div (by omega) (by decide)]
    exact hch.trans (ScaleAux.two_pow_le_two_pow_iff (by omega))
  have hbl := bankCount_mul_bankLen_le c
  have h2a : Nat.clog 2 c.maxInputs + c.keyBits + 1 ≤ 2 ^ (600 * c.dp) := by
    have hm : Nat.clog 2 c.maxInputs = 128 * c.dp := by
      rw [ScaleAux.maxInputs_pow2 c, Nat.clog_pow 2 _ (by decide)]
    have hk : c.keyBits = 2 ^ (512 * c.dp) := by
      unfold Scale.keyBits; rw [c.p_eq, shield_eq, ← pow_mul, mul_comm]
    rw [hm, hk]
    have := Nat.lt_two_pow_self (n := 512 * c.dp)
    calc 128 * c.dp + 2 ^ (512 * c.dp) + 1 ≤ 2 ^ (512 * c.dp) + 2 ^ (512 * c.dp) := by omega
      _ = 2 ^ (512 * c.dp + 1) := by rw [pow_succ, mul_two]
      _ ≤ 2 ^ (600 * c.dp) := ScaleAux.two_pow_le_two_pow_iff (by omega)
  have hbb_le : bankCount c * bankLen c ≤ 2 ^ (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp) + c.S) := by
    have h4k : 4 * c.k ≤ 2 ^ (c.S - 1) := by
      have hk := ScaleAux.k_le_S c
      have : 4 * c.k ≤ 2 ^ 2 * 2 ^ c.dS := by rw [← c.S_eq]; omega
      exact this.trans ((pow_add 2 2 c.dS).symm.trans_le (ScaleAux.two_pow_le_two_pow_iff (by omega)))
    have hm2 : 2 * c.maxInputs ≤ 2 ^ (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp) + (c.S - 1)) := by
      rw [ScaleAux.maxInputs_pow2 c]
      calc 2 * 2 ^ (128 * c.dp) = 2 ^ (1 + 128 * c.dp) := by rw [pow_add, pow_one]
        _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
    calc bankCount c * bankLen c
        ≤ 4 * c.k * (c.P / c.q) + 2 * c.maxInputs := hbl
      _ ≤ 2 ^ (c.S - 1) * 2 ^ (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp)) +
          2 ^ (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp) + (c.S - 1)) := by
          rw [P_div_q_pow2 c]; exact Nat.add_le_add (Nat.mul_le_mul_right _ h4k) hm2
      _ = 2 ^ (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp) + (c.S - 1)) +
          2 ^ (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp) + (c.S - 1)) := by
          rw [← pow_add, add_comm (c.S - 1)]
      _ = 2 ^ (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp) + (c.S - 1) + 1) := by
          rw [pow_succ, mul_two]
      _ = 2 ^ (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp) + c.S) := by
          congr 1; omega
  have h2 : bankCount c * (bankLen c * (Nat.clog 2 c.maxInputs + c.keyBits + 1)) ≤ c.settingLen / 4 := by
    rw [← mul_assoc, hset, show (4 : ℕ) = 2 ^ 2 by decide, Nat.pow_div (by omega) (by decide)]
    calc bankCount c * bankLen c * (Nat.clog 2 c.maxInputs + c.keyBits + 1)
        ≤ 2 ^ (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp) + c.S) * 2 ^ (600 * c.dp) :=
          Nat.mul_le_mul hbb_le h2a
      _ = 2 ^ (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp) + c.S + 600 * c.dp) :=
          (pow_add 2 _ _).symm
      _ ≤ 2 ^ (c.h + 10000 * c.dp - 4 * c.S - 8 * c.dJ - 2) :=
          ScaleAux.two_pow_le_two_pow_iff (by omega)
  have h3a : Nat.clog 2 c.pageCount + Nat.clog 2 c.T ≤ 2 ^ (10002 * c.dp) := by
    have hp := clog_pageCount_le c
    have hT : Nat.clog 2 c.T = c.dT := by rw [c.T_eq, Nat.clog_pow 2 _ (by decide)]
    rw [hT]
    have hh2 := ScaleAux.h_pow2 c
    calc Nat.clog 2 c.pageCount + c.dT ≤ 2 * c.h + c.h := by omega
      _ ≤ 4 * c.h := by omega
      _ = 2 ^ 2 * 2 ^ (10000 * c.dp) := by rw [hh2]; ring
      _ = 2 ^ (2 + 10000 * c.dp) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (10002 * c.dp) := ScaleAux.two_pow_le_two_pow_iff (by omega)
  have h3 : bankCount c * (bankLen c * (Nat.clog 2 c.pageCount + Nat.clog 2 c.T)) ≤ c.settingLen / 4 := by
    rw [← mul_assoc, hset, show (4 : ℕ) = 2 ^ 2 by decide, Nat.pow_div (by omega) (by decide)]
    calc bankCount c * bankLen c * (Nat.clog 2 c.pageCount + Nat.clog 2 c.T)
        ≤ 2 ^ (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp) + c.S) * 2 ^ (10002 * c.dp) :=
          Nat.mul_le_mul hbb_le h3a
      _ = 2 ^ (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp) + c.S + 10002 * c.dp) :=
          (pow_add 2 _ _).symm
      _ ≤ 2 ^ (c.h + 10000 * c.dp - 4 * c.S - 8 * c.dJ - 2) :=
          ScaleAux.two_pow_le_two_pow_iff (by omega)
  omega

def Pageant.showing {c : Scale} (p : Pageant c) : c.Setting := enc pageant_width p

def Pageant.reading {c : Scale} (p : Pageant c) (x : c.Socket) (b : Bank c) : Shelf c :=
  fun a => x (p.slot b a.1) a.2

def Presents {c : Scale} (w : c.Worker) : Prop :=
  ∀ (p : Pageant c) (d : c.Dictionary), Keypad.Opens p.keypad d →
    (∀ b, Script.fits (p.script b)) →
    ∀ x, w (p.showing, x) = ∏ b, (Script.value (p.script b) d (p.reading x b) : ℚ)

namespace Player

abbrev Slice (c : Scale) := Fin (c.q / c.h)
abbrev Taps (c : Scale) := Fin 2 → Call (2 ^ c.h) c.topWidth

structure Guesses (c : Scale) where
  shelf : Bank c → Shelf c
  sheet : Bank c → Sheet c

def guessesEquiv (c : Scale) : Guesses c ≃ (Bank c → Shelf c) × (Bank c → Sheet c) where
  toFun g := (g.shelf, g.sheet)
  invFun p := ⟨p.1, p.2⟩
  left_inv g := by cases g; rfl
  right_inv p := by cases p; rfl

lemma guesses_ext {c : Scale} {a b : Guesses c} (h1 : a.shelf = b.shelf) (h2 : a.sheet = b.sheet) :
    a = b := by
  cases a; cases b; cases h1; cases h2; rfl

instance (c : Scale) : Bus (Guesses c) := Bus.equiv (guessesEquiv c)
instance (c : Scale) : Finite (Bus.Pin (Guesses c)) :=
  inferInstanceAs (Finite (Bus.Pin ((Bank c → Shelf c) × (Bank c → Sheet c))))
instance (c : Scale) : Ready (Guesses c) := by
  let _ : Ready (Shelf c) := readyPi
  let _ : Ready (Bank c → Shelf c) := readyPi
  let _ : Ready (Bank c → Sheet c) := readyPi
  let _ : Ready ((Bank c → Shelf c) × (Bank c → Sheet c)) := readyProd
  exact ReadyAux.equiv (guessesEquiv c)
instance (c : Scale) : Finite (Guesses c) := Finite.of_equiv _ (guessesEquiv c).symm
instance (c : Scale) : Fintype (Guesses c) := Fintype.ofFinite _

lemma sock_len (c : Scale) :
    Nat.card (c.Slot × Slice c) + Nat.card (Bank c × Position c × Slice c) ≤ 2 ^ c.h := by
  simp only [Nat.card_prod, Nat.card_fin, pageCount_mul_T c]
  have hdp := ScaleAux.dp_ge c
  have hS := ScaleAux.S_ge c
  have hdS := ScaleAux.dS_ge c
  have hR := ScaleAux.R_ge c
  have hR0 := ScaleAux.R0_ge c
  have hM := ScaleAux.M_ge c
  have hdJ := ScaleAux.dJ_ge c
  have hdT := ScaleAux.dT_ge c
  have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  have h1 : 2 * c.k * (c.P / c.q) * (c.q / c.h) ≤ 2 ^ (c.h - 2) := by
    rw [mul_assoc, P_div_q_mul_q_div_h c, P_div_h_pow2 c]
    have h2k : 2 * c.k ≤ 2 ^ c.S := by
      have := k_mul_le_s c 2 (by decide); rwa [c.s_eq] at this
    calc 2 * c.k * 2 ^ (c.h - 4 * c.S) ≤ 2 ^ c.S * 2 ^ (c.h - 4 * c.S) :=
          Nat.mul_le_mul_right _ h2k
      _ = 2 ^ (c.S + (c.h - 4 * c.S)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (c.h - 2) := ScaleAux.two_pow_le_two_pow_iff (by omega)
  have h2 : bankCount c * (bankLen c * (c.q / c.h)) ≤ 2 ^ (c.h - 1) := by
    rw [← mul_assoc]
    have hbb := bankCount_mul_bankLen_le c
    have h2a : 4 * c.k * (c.P / c.q) * (c.q / c.h) ≤ 2 ^ (c.h - 2) := by
      rw [mul_assoc, P_div_q_mul_q_div_h c, P_div_h_pow2 c]
      have h4k : 4 * c.k ≤ 2 ^ c.S := by
        have := k_mul_le_s c 4 (by decide); rwa [c.s_eq] at this
      calc 4 * c.k * 2 ^ (c.h - 4 * c.S) ≤ 2 ^ c.S * 2 ^ (c.h - 4 * c.S) :=
            Nat.mul_le_mul_right _ h4k
        _ = 2 ^ (c.S + (c.h - 4 * c.S)) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (c.h - 2) := ScaleAux.two_pow_le_two_pow_iff (by omega)
    have h2b : 2 * c.maxInputs * (c.q / c.h) ≤ 2 ^ (c.h - 2) := by
      calc 2 * c.maxInputs * (c.q / c.h) ≤ 2 * c.maxInputs * c.q :=
            Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
        _ = 2 * 2 ^ (128 * c.dp) * 2 ^ (c.dH - 20 * c.dp) := by
            rw [ScaleAux.maxInputs_pow2 c, ScaleAux.q_pow2 c]
        _ = 2 ^ (1 + 128 * c.dp + (c.dH - 20 * c.dp)) := by rw [pow_add, pow_add, pow_one]
        _ ≤ 2 ^ (c.h - 2) := ScaleAux.two_pow_le_two_pow_iff (by omega)
    have hsum : 2 ^ (c.h - 2) + 2 ^ (c.h - 2) = 2 ^ (c.h - 1) := by
      rw [← two_mul, ← pow_succ', show c.h - 2 + 1 = c.h - 1 by omega]
    calc bankCount c * bankLen c * (c.q / c.h)
        ≤ (4 * c.k * (c.P / c.q) + 2 * c.maxInputs) * (c.q / c.h) :=
          Nat.mul_le_mul_right _ hbb
      _ = 4 * c.k * (c.P / c.q) * (c.q / c.h) + 2 * c.maxInputs * (c.q / c.h) := by ring
      _ ≤ 2 ^ (c.h - 2) + 2 ^ (c.h - 2) := Nat.add_le_add h2a h2b
      _ = 2 ^ (c.h - 1) := hsum
  have htot : 2 ^ (c.h - 2) + 2 ^ (c.h - 1) ≤ 2 ^ c.h := by
    have ha : 2 ^ (c.h - 2) ≤ 2 ^ (c.h - 1) := ScaleAux.two_pow_le_two_pow_iff (by omega)
    have hb : 2 ^ (c.h - 1) + 2 ^ (c.h - 1) = 2 ^ c.h := by
      rw [← two_mul, ← pow_succ', show c.h - 1 + 1 = c.h by omega]
    omega
  omega

lemma sock_width (c : Scale) :
    width (((c.Slot × Slice c) × Bits c.h) × Fin (2 ^ c.h)) ≤ c.topWidth := by
  simp only [width_prod, width_fun, width_fin, width_bool, Nat.card_fin, mul_one,
    Nat.clog_pow 2 c.h (by decide)]
  have hdp := ScaleAux.dp_ge c
  have hS := ScaleAux.S_ge c
  have hdS := ScaleAux.dS_ge c
  have hR := ScaleAux.R_ge c
  have hR0 := ScaleAux.R0_ge c
  have hM := ScaleAux.M_ge c
  have hdJ := ScaleAux.dJ_ge c
  have hdT := ScaleAux.dT_ge c
  have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  have hp := clog_pageCount_le c
  have hT : Nat.clog 2 c.T = c.dT := by rw [c.T_eq, Nat.clog_pow 2 _ (by decide)]
  have hqh : Nat.clog 2 (c.q / c.h) ≤ c.dH := by
    apply ScaleAux.clog_le_of_le_pow
    calc c.q / c.h ≤ c.q := Nat.div_le_self _ _
      _ = 2 ^ (c.dH - 20 * c.dp) := ScaleAux.q_pow2 c
      _ ≤ 2 ^ c.dH := ScaleAux.two_pow_le_two_pow_iff (Nat.sub_le _ _)
  unfold Scale.topWidth
  rw [shield_eq]
  have hs : 8 ≤ c.s ^ 104 := by
    have : 2 ^ 3 ≤ c.s := two_pow_le_s c 3 (by decide)
    have : 1 ≤ c.s := by omega
    calc 8 = 8 * 1 := (mul_one 8).symm
      _ ≤ c.s * c.s ^ 103 := Nat.mul_le_mul (by omega) (Nat.one_le_pow _ _ (by omega))
      _ = c.s ^ 104 := by rw [← pow_succ']
  have h6 : 6 * c.h ≤ c.h * c.s ^ 104 := by
    rw [mul_comm 6 c.h]; exact Nat.mul_le_mul_left c.h (by omega)
  omega

lemma ask_len (c : Scale) :
    Nat.card (Challenge c) + Nat.card (Bank c × BlockId c) ≤ 2 ^ c.h := by
  simp only [Nat.card_prod, Nat.card_fin]
  have hdp := ScaleAux.dp_ge c
  have hS := ScaleAux.S_ge c
  have hdS := ScaleAux.dS_ge c
  have hR := ScaleAux.R_ge c
  have hR0 := ScaleAux.R0_ge c
  have hM := ScaleAux.M_ge c
  have hdJ := ScaleAux.dJ_ge c
  have hdT := ScaleAux.dT_ge c
  have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  have h1 : Nat.card (Challenge c) ≤ 2 ^ (c.h - 1) :=
    (challenge_card c).trans (ScaleAux.two_pow_le_two_pow_iff (by omega))
  have hmc : microCount c = 64 * c.s * bankLen c * (c.q / c.h) := by
    unfold microCount microLen
    have h1 : 64 * bankLen c * c.q = 64 * c.s * bankLen c * (c.q / c.h) * (c.h / c.s) := by
      have hqh := ScaleAux.q_div_h_mul c
      have hhs : c.s * (c.h / c.s) = c.h := Nat.mul_div_cancel' (ScaleAux.s_dvd_h c)
      calc 64 * bankLen c * c.q
          = 64 * bankLen c * (c.q / c.h * c.h) := by rw [hqh]
        _ = 64 * bankLen c * (c.q / c.h * (c.s * (c.h / c.s))) := by rw [hhs]
        _ = 64 * c.s * bankLen c * (c.q / c.h) * (c.h / c.s) := by ring
    rw [h1, Nat.mul_div_cancel _ (ScaleAux.h_div_s_pos c)]
  have h2 : bankCount c * microCount c ≤ 2 ^ (c.h - 1) := by
    rw [hmc]
    have hbb := bankCount_mul_bankLen_le c
    have hre : bankCount c * (64 * c.s * bankLen c * (c.q / c.h)) =
        64 * c.s * (bankCount c * bankLen c * (c.q / c.h)) := by ring
    rw [hre]
    have h2a : 64 * c.s * (4 * c.k * (c.P / c.q) * (c.q / c.h)) ≤ 2 ^ (c.h - 2) := by
      rw [mul_assoc (4 * c.k), P_div_q_mul_q_div_h c, P_div_h_pow2 c]
      have h256 : 256 * c.k ≤ c.s := k_mul_le_s c 256 (by decide)
      calc 64 * c.s * (4 * c.k * 2 ^ (c.h - 4 * c.S))
          = (256 * c.k) * c.s * 2 ^ (c.h - 4 * c.S) := by ring
        _ ≤ c.s * c.s * 2 ^ (c.h - 4 * c.S) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h256)
        _ = 2 ^ (2 * c.S + (c.h - 4 * c.S)) := by
            rw [c.s_eq, ← pow_add, ← pow_add]; congr 1; omega
        _ ≤ 2 ^ (c.h - 2) := ScaleAux.two_pow_le_two_pow_iff (by omega)
    have h2b : 64 * c.s * (2 * c.maxInputs * (c.q / c.h)) ≤ 2 ^ (c.h - 2) := by
      calc 64 * c.s * (2 * c.maxInputs * (c.q / c.h))
          ≤ 2 ^ 7 * 2 ^ c.S * (2 ^ (128 * c.dp) * 2 ^ (c.dH - 20 * c.dp)) := by
            rw [← c.s_eq, ← ScaleAux.maxInputs_pow2 c, ← ScaleAux.q_pow2 c]
            have : 64 * c.s * (2 * c.maxInputs * (c.q / c.h)) =
                128 * c.s * (c.maxInputs * (c.q / c.h)) := by ring
            rw [this]
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.div_le_self _ _))
        _ = 2 ^ (7 + c.S + (128 * c.dp + (c.dH - 20 * c.dp))) := by
            rw [pow_add, pow_add, pow_add]
        _ ≤ 2 ^ (c.h - 2) := ScaleAux.two_pow_le_two_pow_iff (by omega)
    have hsum : 2 ^ (c.h - 2) + 2 ^ (c.h - 2) = 2 ^ (c.h - 1) := by
      rw [← two_mul, ← pow_succ', show c.h - 2 + 1 = c.h - 1 by omega]
    calc 64 * c.s * (bankCount c * bankLen c * (c.q / c.h))
        ≤ 64 * c.s * ((4 * c.k * (c.P / c.q) + 2 * c.maxInputs) * (c.q / c.h)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hbb)
      _ = 64 * c.s * (4 * c.k * (c.P / c.q) * (c.q / c.h)) +
          64 * c.s * (2 * c.maxInputs * (c.q / c.h)) := by ring
      _ ≤ 2 ^ (c.h - 2) + 2 ^ (c.h - 2) := Nat.add_le_add h2a h2b
      _ = 2 ^ (c.h - 1) := hsum
  have hb : 2 ^ (c.h - 1) + 2 ^ (c.h - 1) = 2 ^ c.h := by
    rw [← two_mul, ← pow_succ', show c.h - 1 + 1 = c.h by omega]
  omega

lemma ask_width (c : Scale) :
    width ((Challenge c × Bool) × Fin (2 ^ c.h)) ≤ c.topWidth := by
  simp only [width_prod, width_bool, width_fin, Nat.clog_pow 2 c.h (by decide)]
  have hch := width_challenge_le c
  have hh := ScaleAux.h_ge c
  have hdT := ScaleAux.dT_ge c
  have hdJ := ScaleAux.dJ_ge c
  have hdp := ScaleAux.dp_ge c
  have hS := ScaleAux.S_ge c
  have hdS := ScaleAux.dS_ge c
  have hR := ScaleAux.R_ge c
  have hR0 := ScaleAux.R0_ge c
  have hM := ScaleAux.M_ge c
  unfold Scale.topWidth
  rw [shield_eq]
  have hs : 4 ≤ c.s ^ 104 := by
    have : 2 ^ 2 ≤ c.s := two_pow_le_s c 2 (by decide)
    calc 4 = 4 * 1 := (mul_one 4).symm
      _ ≤ c.s * c.s ^ 103 := Nat.mul_le_mul (by omega) (Nat.one_le_pow _ _ (by omega))
      _ = c.s ^ 104 := by rw [← pow_succ']
  have h3 : 3 * c.h ≤ c.h * c.s ^ 104 := by
    rw [mul_comm 3 c.h]; exact Nat.mul_le_mul_left c.h (by omega)
  omega

def lanes (c : Scale) : Slice c × Fin c.h ≃ Fin c.q :=
  Fintype.equivOfCardEq (by simp [Slice, ScaleAux.q_div_h_mul c])

def requests {c : Scale} (p : Pageant c) : Bank c × Position c × Slice c → c.Slot × Slice c :=
  fun i => (p.slot i.1 i.2.1, i.2.2)

def chunks {c : Scale} (x : c.Socket) : c.Slot × Slice c → Bits c.h :=
  fun i j => x i.1 (lanes c (i.2, j))

def responses {c : Scale} (g : Guesses c) : Bank c × Position c × Slice c → Bits c.h :=
  fun i j => g.shelf i.1 (i.2.1, lanes c (i.2.2, j))

def challenges {c : Scale} (p : Pageant c) (g : Guesses c) :
    Bank c × BlockId c → Challenge c :=
  let all := fun b => Sheet.play (p.script b) (g.shelf b) (g.sheet b)
  fun i => all i.1 i.2

lemma challenges_gates {c : Scale} :
    Gates (fun q : Pageant c × Guesses c => challenges q.1 q.2) (c.P * c.s ^ 16) := by
  let S := Pageant c × Guesses c
  let D0 := Deck.own S
  have hp : Cost D0 (fun q : S => pageantEquiv c q.1) 0 := CostAux.fst (CostAux.own S)
  have hg : Cost D0 (fun q : S => guessesEquiv c q.2) 0 := CostAux.snd (CostAux.own S)
  have hsc : Cost D0 (fun q : S => q.1.script) 0 := CostAux.fst (CostAux.snd hp)
  have hsh : Cost D0 (fun q : S => q.2.shelf) 0 := CostAux.fst hg
  have hst : Cost D0 (fun q : S => q.2.sheet) 0 := CostAux.snd hg
  let allF : S → Bank c → BlockId c → Challenge c :=
    fun q b => Sheet.play (q.1.script b) (q.2.shelf b) (q.2.sheet b)
  have hall : Cost D0 allF (∑ _b : Bank c, bankLen c * c.q * c.s ^ 8) := by
    refine CostAux.pi fun b => ?_
    have h1 := CostAux.map
      (CostAux.pair (CostAux.eval hsc b)
        (CostAux.pair (CostAux.eval hsh b) (CostAux.eval hst b)))
      (play_gates (c := c))
    exact CostAux.le h1 (by omega)
  have hout_inner : Cost (deckAdd D0 allF) (fun (q : S) (i : Bank c × BlockId c) => allF q i.1 i.2) 0 := by
    have hpi : Cost (deckAdd D0 allF) (fun (q : S) (i : Bank c × BlockId c) => allF q i.1 i.2)
        (∑ _i : Bank c × BlockId c, 0) :=
      CostAux.pi fun i => CostAux.eval (CostAux.eval (CostAux.last D0 allF) i.1) i.2
    exact CostAux.le hpi (by simp)
  have hout := CostAux.bind hall hout_inner
  refine CostAux.le hout ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, add_zero]
  have hbb := bankCount_mul_bankLen_mul_q_le_Ps c
  have hs1 : 1 ≤ c.s := ScaleAux.s_pos c
  calc bankCount c * (bankLen c * c.q * c.s ^ 8)
      = (bankCount c * bankLen c * c.q) * c.s ^ 8 := by ring
    _ ≤ (c.P * c.s) * c.s ^ 8 := Nat.mul_le_mul_right _ hbb
    _ = c.P * c.s ^ 9 := by ring
    _ ≤ c.P * c.s ^ 16 := Nat.mul_le_mul_left c.P (Nat.pow_le_pow_right hs1 (by decide))

instance slotSliceNonempty (c : Scale) : Nonempty (c.Slot × Slice c) :=
  ⟨((⟨0, ScaleAux.pageCount_pos c⟩, ⟨0, ScaleAux.T_pos c⟩), ⟨0, ScaleAux.q_div_h_pos c⟩)⟩

def Pass {c : Scale} (p : Pageant c) (x : c.Socket) (g : Guesses c) (t : Taps c) : Prop :=
  (∀ b, (g.sheet b).states 0 = Micro.clean) ∧
  LoadTag.verify (sock_width c) (chunks x) (requests p) (responses g) (t 0) ∧
  LoadTag.verify (ask_width c) p.keypad (challenges p g) (fun _ => true) (t 1)

lemma pass_part1_gates {c : Scale} :
    Gates (fun g : Guesses c => ∀ b : Bank c, (g.sheet b).states 0 = Micro.clean)
      (c.P * c.s ^ 16) := by
  let S := Guesses c
  let D0 := Deck.own S
  have hge : Cost D0 (fun g : S => guessesEquiv c g) 0 := CostAux.own S
  have hst : Cost D0 (fun g : S => g.sheet) 0 := CostAux.snd hge
  have hclean_all : Cost D0 (fun (g : S) (b : Bank c) => (g.sheet b).states 0 = Micro.clean)
      (∑ _b : Bank c, 2 * width (Saved c)) := by
    refine CostAux.pi fun b => ?_
    have hsb : Cost D0 (fun g : S => sheetEquiv c (g.sheet b)) 0 := CostAux.eval hst b
    have hs0 : Cost D0 (fun g : S => (g.sheet b).states 0) 0 := CostAux.eval (CostAux.fst hsb) 0
    have h1 := CostAux.map (CostAux.pair hs0 (CostAux.const D0 Micro.clean)) GatesAux.eq_pin
    exact CostAux.le h1 (by omega)
  have hpart1 := CostAux.map hclean_all (GatesAux.allFin (ι := Bank c))
  refine CostAux.le hpart1 ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.card_fin]
  have hdp := ScaleAux.dp_ge c; have hS := ScaleAux.S_ge c; have hdS := ScaleAux.dS_ge c
  have hR := ScaleAux.R_ge c; have hR0 := ScaleAux.R0_ge c; have hM := ScaleAux.M_ge c
  have hs1 : 1 ≤ c.s := ScaleAux.s_pos c
  have hwSaved : width (Saved c) ≤ c.h := by
    change width (c.TaskState × SignType) ≤ c.h
    rw [width_prod, width_fun, width_bool, Nat.card_fin, mul_one]
    have hws : width SignType = 2 := by change width (Option Bool) = 2; rw [width_option, width_bool]
    rw [hws]
    have hst' : c.stateBits = 2 ^ (4096 * c.dp) := by
      unfold Scale.stateBits; rw [c.p_eq, shield_eq, ← pow_mul, mul_comm]
    rw [hst', ScaleAux.h_pow2 c]
    have h4 : 2 ^ 1 ≤ 2 ^ (4096 * c.dp) := ScaleAux.two_pow_le_two_pow_iff (by omega)
    calc 2 ^ (4096 * c.dp) + 2 ≤ 2 ^ (4096 * c.dp) + 2 ^ (4096 * c.dp) := by omega
      _ = 2 ^ (4096 * c.dp + 1) := by rw [pow_succ, mul_two]
      _ ≤ 2 ^ (10000 * c.dp) := ScaleAux.two_pow_le_two_pow_iff (by omega)
  have hbc : bankCount c * c.h ≤ c.P * c.s := by
    have h1 := bankCount_mul_bankLen_mul_q_le_Ps c
    have h2 : c.h ≤ bankLen c * c.q := by
      have hbl : 1 ≤ bankLen c := bankLen_pos c
      have hhq : c.h ≤ c.q := Nat.le_of_dvd (ScaleAux.q_pos c) (ScaleAux.h_dvd_q c)
      calc c.h = 1 * c.h := (one_mul _).symm
        _ ≤ bankLen c * c.q := Nat.mul_le_mul hbl hhq
    calc bankCount c * c.h ≤ bankCount c * (bankLen c * c.q) := Nat.mul_le_mul_left _ h2
      _ = bankCount c * bankLen c * c.q := by ring
      _ ≤ c.P * c.s := h1
  have h3s : 3 ≤ c.s ^ 15 := by
    have : 2 ^ 2 ≤ c.s := two_pow_le_s c 2 (by decide)
    calc 3 ≤ c.s := by omega
      _ = c.s * 1 := (mul_one _).symm
      _ ≤ c.s * c.s ^ 14 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hs1)
      _ = c.s ^ 15 := by rw [← pow_succ']
  calc bankCount c * (2 * width (Saved c)) + bankCount c
      ≤ bankCount c * (2 * c.h) + bankCount c * c.h := by
        have := ScaleAux.h_pos c; gcongr; exact Nat.le_mul_of_pos_right _ this
    _ = 3 * (bankCount c * c.h) := by ring
    _ ≤ 3 * (c.P * c.s) := Nat.mul_le_mul_left 3 hbc
    _ = c.P * (3 * c.s) := by ring
    _ ≤ c.P * (c.s ^ 15 * c.s) := Nat.mul_le_mul_left c.P (Nat.mul_le_mul_right c.s h3s)
    _ = c.P * c.s ^ 16 := by ring

lemma loadtag_cost_le (c : Scale) :
    2 ^ (shield 50) * (1 + 2 ^ c.h) * (1 + c.topWidth) ≤ c.P * c.s ^ 115 := by
  rw [shield_eq]
  have hdp := ScaleAux.dp_ge c; have hS := ScaleAux.S_ge c; have hdS := ScaleAux.dS_ge c
  have hR := ScaleAux.R_ge c; have hR0 := ScaleAux.R0_ge c; have hM := ScaleAux.M_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hs1 : 1 ≤ c.s := ScaleAux.s_pos c
  have h1 : 1 + 2 ^ c.h ≤ 2 * 2 ^ c.h := by
    have := pow_pos (by decide : 0 < 2) c.h; omega
  have h2 : 1 + c.topWidth ≤ 2 * (c.h * c.s ^ 104) := by
    unfold Scale.topWidth; rw [shield_eq]
    have : 1 ≤ c.h * c.s ^ 104 := Nat.mul_pos (ScaleAux.h_pos c) (pow_pos hs1 _)
    omega
  have h3 : 2 ^ c.h * c.h = c.P * c.s ^ 4 := by
    rw [ScaleAux.P_pow2 c, c.s_eq, ← pow_mul, mul_comm c.S 4]
    nth_rw 2 [ScaleAux.h_pow2 c]
    rw [← pow_add, ← pow_add]
    congr 1; omega
  have h4 : 2 ^ 52 ≤ c.s ^ 7 := by
    have : 2 ^ 52 ≤ c.s := two_pow_le_s c 52 (by decide)
    calc 2 ^ 52 ≤ c.s := this
      _ = c.s * 1 := (mul_one _).symm
      _ ≤ c.s * c.s ^ 6 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hs1)
      _ = c.s ^ 7 := by rw [← pow_succ']
  calc 2 ^ 50 * (1 + 2 ^ c.h) * (1 + c.topWidth)
      ≤ 2 ^ 50 * (2 * 2 ^ c.h) * (2 * (c.h * c.s ^ 104)) := by gcongr
    _ = 2 ^ 52 * (2 ^ c.h * c.h) * c.s ^ 104 := by ring
    _ = 2 ^ 52 * (c.P * c.s ^ 4) * c.s ^ 104 := by rw [h3]
    _ = c.P * (2 ^ 52 * c.s ^ 108) := by ring
    _ ≤ c.P * (c.s ^ 7 * c.s ^ 108) := Nat.mul_le_mul_left c.P (Nat.mul_le_mul_right _ h4)
    _ = c.P * c.s ^ 115 := by ring

lemma chunks_zero {c : Scale} : Gates (chunks (c := c)) 0 := by
  let D0 := Deck.own c.Socket
  have hpi : Cost D0 (chunks (c := c)) (∑ _i : c.Slot × Slice c, 0) :=
    CostAux.pi fun i => by
      have hpi2 : Cost D0 (fun (x : c.Socket) (j : Fin c.h) => x i.1 (lanes c (i.2, j)))
          (∑ _j : Fin c.h, 0) :=
        CostAux.pi fun j => CostAux.eval (CostAux.eval (CostAux.own c.Socket) i.1) (lanes c (i.2, j))
      exact CostAux.le hpi2 (by simp)
  exact CostAux.le hpi (by simp)

lemma requests_zero {c : Scale} : Gates (requests (c := c)) 0 := by
  let D0 := Deck.own (Pageant c)
  have hpe : Cost D0 (fun p : Pageant c => pageantEquiv c p) 0 := CostAux.own (Pageant c)
  have hsl : Cost D0 (fun p : Pageant c => p.slot) 0 := CostAux.snd (CostAux.snd hpe)
  have hpi : Cost D0 (requests (c := c)) (∑ _i : Bank c × Position c × Slice c, 0) :=
    CostAux.pi fun i =>
      CostAux.pair (CostAux.eval (CostAux.eval hsl i.1) i.2.1) (CostAux.const D0 i.2.2)
  exact CostAux.le hpi (by simp)

lemma responses_zero {c : Scale} : Gates (responses (c := c)) 0 := by
  let D0 := Deck.own (Guesses c)
  have hge : Cost D0 (fun g : Guesses c => guessesEquiv c g) 0 := CostAux.own (Guesses c)
  have hsh : Cost D0 (fun g : Guesses c => g.shelf) 0 := CostAux.fst hge
  have hpi : Cost D0 (responses (c := c)) (∑ _i : Bank c × Position c × Slice c, 0) :=
    CostAux.pi fun i => by
      have hpi2 : Cost D0 (fun (g : Guesses c) (j : Fin c.h) => g.shelf i.1 (i.2.1, lanes c (i.2.2, j)))
          (∑ _j : Fin c.h, 0) :=
        CostAux.pi fun j => CostAux.eval (CostAux.eval hsh i.1) (i.2.1, lanes c (i.2.2, j))
      exact CostAux.le hpi2 (by simp)
  exact CostAux.le hpi (by simp)

private lemma readySlotSlice (c : Scale) : Ready (c.Slot × Slice c) := by
  let _ : NeZero c.pageCount := NeZero_pageCount c
  let _ : NeZero c.T := NeZero_T c
  let _ : NeZero (c.q / c.h) := NeZero_q_div_h c
  let _ : Ready c.Slot := readyProd
  exact readyProd

private lemma readyBitsH (c : Scale) : Ready (Bits c.h) := readyPi

private lemma sock_verify_gates {c : Scale} :
    Gates (fun q : ((c.Slot × Slice c → Bits c.h) × (Bank c × Position c × Slice c → c.Slot × Slice c) ×
        (Bank c × Position c × Slice c → Bits c.h)) × Call (2 ^ c.h) c.topWidth =>
      LoadTag.verify (sock_width c) q.1.1 q.1.2.1 q.1.2.2 q.2)
      (c.P * c.s ^ 115) := by
  let _ : Ready (c.Slot × Slice c) := readySlotSlice c
  let _ : Ready (Bits c.h) := readyBitsH c
  let S := ((c.Slot × Slice c → Bits c.h) × (Bank c × Position c × Slice c → c.Slot × Slice c) ×
      (Bank c × Position c × Slice c → Bits c.h)) × Call (2 ^ c.h) c.topWidth
  let D0 := Deck.own S
  have hrec := CostAux.map (CostAux.fst (CostAux.own S))
    (LoadTag.records_zero (ι := c.Slot × Slice c) (α := Bits c.h)
      (κ := Bank c × Position c × Slice c) (n := 2 ^ c.h))
  have htest := CostAux.map (CostAux.pair hrec (CostAux.snd (CostAux.own S)))
    (LoadTag.test_gates (sock_width c))
  have hlt := loadtag_cost_le c
  exact CostAux.le htest (by omega)

lemma pass_part2_gates {c : Scale} :
    Gates (fun q : Pageant c × c.Socket × Guesses c × Call (2 ^ c.h) c.topWidth =>
      LoadTag.verify (sock_width c) (chunks q.2.1) (requests q.1) (responses q.2.2.1) q.2.2.2)
      (c.P * c.s ^ 115) := by
  let S := Pageant c × c.Socket × Guesses c × Call (2 ^ c.h) c.topWidth
  let D0 := Deck.own S
  have hp : Cost D0 (fun q : S => q.1) 0 := CostAux.fst (CostAux.own S)
  have hx : Cost D0 (fun q : S => q.2.1) 0 := CostAux.fst (CostAux.snd (CostAux.own S))
  have hg : Cost D0 (fun q : S => q.2.2.1) 0 := CostAux.fst (CostAux.snd (CostAux.snd (CostAux.own S)))
  have ht : Cost D0 (fun q : S => q.2.2.2) 0 := CostAux.snd (CostAux.snd (CostAux.snd (CostAux.own S)))
  have hchunks : Cost D0 (fun q : S => chunks q.2.1) 0 := CostAux.le (CostAux.map hx chunks_zero) (by omega)
  have hreqs : Cost D0 (fun q : S => requests q.1) 0 := CostAux.le (CostAux.map hp requests_zero) (by omega)
  have hresps : Cost D0 (fun q : S => responses q.2.2.1) 0 := CostAux.le (CostAux.map hg responses_zero) (by omega)
  have htest := CostAux.map (CostAux.pair (CostAux.pair hchunks (CostAux.pair hreqs hresps)) ht)
    (sock_verify_gates (c := c))
  exact CostAux.le htest (by omega)

lemma pass_part3_gates {c : Scale} :
    Gates (fun q : Pageant c × Guesses c × Call (2 ^ c.h) c.topWidth =>
      LoadTag.verify (ask_width c) q.1.keypad (challenges q.1 q.2.1) (fun _ => true) q.2.2)
      (c.P * c.s ^ 16 + c.P * c.s ^ 115) := by
  let S := Pageant c × Guesses c × Call (2 ^ c.h) c.topWidth
  let D0 := Deck.own S
  have hp : Cost D0 (fun q : S => q.1) 0 := CostAux.fst (CostAux.own S)
  have hg : Cost D0 (fun q : S => q.2.1) 0 := CostAux.fst (CostAux.snd (CostAux.own S))
  have ht : Cost D0 (fun q : S => q.2.2) 0 := CostAux.snd (CostAux.snd (CostAux.own S))
  have hpe : Cost D0 (fun q : S => pageantEquiv c q.1) 0 := hp
  have hkp : Cost D0 (fun q : S => q.1.keypad) 0 := CostAux.fst hpe
  have hchal : Cost D0 (fun q : S => challenges q.1 q.2.1) (c.P * c.s ^ 16) :=
    CostAux.le (CostAux.map (CostAux.pair hp hg) (challenges_gates (c := c))) (by omega)
  have hrec : Cost D0 (fun q : S => LoadTag.records (n := 2 ^ c.h) q.1.keypad (challenges q.1 q.2.1) (fun _ => true))
      (c.P * c.s ^ 16) :=
    CostAux.le (CostAux.map (CostAux.pair hkp (CostAux.pair hchal (CostAux.const D0 (fun _ => true))))
      (LoadTag.records_zero (n := 2 ^ c.h))) (by omega)
  have htest := CostAux.map (CostAux.pair hrec ht) (LoadTag.test_gates (ask_width c))
  have hlt := loadtag_cost_le c
  exact CostAux.le htest (by omega)

lemma pass_gates {c : Scale} :
    Gates (fun q : Pageant c × c.Socket × Guesses c × Taps c =>
      Pass q.1 q.2.1 q.2.2.1 q.2.2.2) (c.P * c.s ^ shield 120) := by
  let S := Pageant c × c.Socket × Guesses c × Taps c
  let D0 := Deck.own S
  have hp : Cost D0 (fun q : S => q.1) 0 := CostAux.fst (CostAux.own S)
  have hx : Cost D0 (fun q : S => q.2.1) 0 := CostAux.fst (CostAux.snd (CostAux.own S))
  have hg : Cost D0 (fun q : S => q.2.2.1) 0 := CostAux.fst (CostAux.snd (CostAux.snd (CostAux.own S)))
  have ht : Cost D0 (fun q : S => q.2.2.2) 0 := CostAux.snd (CostAux.snd (CostAux.snd (CostAux.own S)))
  have h1 := CostAux.map hg (pass_part1_gates (c := c))
  have h2 := CostAux.map (CostAux.pair hp (CostAux.pair hx (CostAux.pair hg (CostAux.eval ht 0))))
    (pass_part2_gates (c := c))
  have h3 := CostAux.map (CostAux.pair hp (CostAux.pair hg (CostAux.eval ht 1)))
    (pass_part3_gates (c := c))
  have h23 := CostAux.map (CostAux.pair h2 h3) GatesAux.andProp
  have htot := CostAux.map (CostAux.pair h1 h23) GatesAux.andProp
  refine CostAux.le htot ?_
  rw [shield_eq]
  have hs1 : 1 ≤ c.s := ScaleAux.s_pos c
  have hP1 : 1 ≤ c.P := ScaleAux.P_pos c
  have h16 : c.P * c.s ^ 16 ≤ c.P * c.s ^ 115 :=
    Nat.mul_le_mul_left c.P (Nat.pow_le_pow_right hs1 (by decide))
  have h5s : 5 ≤ c.s ^ 5 := by
    have : 2 ^ 3 ≤ c.s := two_pow_le_s c 3 (by decide)
    calc 5 ≤ c.s := by omega
      _ = c.s * 1 := (mul_one _).symm
      _ ≤ c.s * c.s ^ 4 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hs1)
      _ = c.s ^ 5 := by rw [← pow_succ']
  have h2le : 2 ≤ c.P * c.s ^ 115 := by
    have : 2 ≤ c.s := by have := two_pow_le_s c 1 (by decide); omega
    calc 2 ≤ c.s := this
      _ = 1 * c.s := (one_mul _).symm
      _ ≤ c.P * c.s ^ 115 := Nat.mul_le_mul hP1 (by
          calc c.s = c.s * 1 := (mul_one _).symm
            _ ≤ c.s * c.s ^ 114 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hs1)
            _ = c.s ^ 115 := by rw [← pow_succ'])
  calc 0 + c.P * c.s ^ 16 + (0 + c.P * c.s ^ 115 + (0 + (c.P * c.s ^ 16 + c.P * c.s ^ 115)) + 1) + 1
      ≤ 5 * (c.P * c.s ^ 115) := by omega
    _ = c.P * (5 * c.s ^ 115) := by ring
    _ ≤ c.P * (c.s ^ 5 * c.s ^ 115) := Nat.mul_le_mul_left c.P (Nat.mul_le_mul_right _ h5s)
    _ = c.P * c.s ^ 120 := by ring

def emit {c : Scale} (p : Pageant c) (x : c.Socket) (g : Guesses c) : Taps c :=
  ![LoadTag.witness (sock_width c) (chunks x) (requests p) (responses g),
    LoadTag.witness (ask_width c) p.keypad (challenges p g) (fun _ => true)]

lemma resp_iff {c : Scale} (p : Pageant c) (x : c.Socket) (g : Guesses c) :
    responses g = chunks x ∘ requests p ↔ g.shelf = p.reading x := by
  constructor
  · intro e; funext b; funext ⟨j, k⟩
    obtain ⟨⟨i, l⟩, rfl⟩ := (lanes c).surjective k
    exact congrFun (congrFun e (b, j, i)) l
  · intro e; unfold responses; rw [e]; rfl

lemma pass_iff {c : Scale} (p : Pageant c) (x : c.Socket) (g : Guesses c) (t : Taps c) :
    Pass p x g t ∧ (∀ i, (t i).Valid) ↔
      g.shelf = p.reading x ∧
      (∀ b, Sheet.Won p.keypad (p.script b) (g.shelf b) (g.sheet b)) ∧
      t = emit p x g := by
  have sv := LoadTag.verify_iff (sock_width c) (sock_len c) (chunks x) (requests p)
    (responses g)
  have av := LoadTag.verify_iff (ask_width c) (ask_len c) p.keypad (challenges p g)
    (fun _ => true)
  rw [resp_iff] at sv
  constructor
  · rintro ⟨⟨start, s, a⟩, v⟩
    obtain ⟨read, ts⟩ := (sv _).mp ⟨s, v 0⟩
    obtain ⟨answers, ta⟩ := (av _).mp ⟨a, v 1⟩
    exact ⟨read, fun b => ⟨start b, fun i => congrFun answers.symm (b, i)⟩,
      funext <| Fin.forall_fin_two.mpr ⟨ts, by simpa [emit] using ta⟩⟩
  · rintro ⟨read, w, rfl⟩
    obtain ⟨s, vs⟩ := (sv (emit p x g 0)).mpr ⟨read, rfl⟩
    obtain ⟨a, va⟩ := (av (emit p x g 1)).mpr ⟨funext (fun i => ((w i.1).2 i.2).symm), by simp [emit]⟩
    exact ⟨⟨fun b => (w b).1, s, a⟩, Fin.forall_fin_two.mpr ⟨vs, va⟩⟩

def rate {c : Scale} (q : c.Setting × c.Socket) (t : Taps c) (z : Option (Guesses c)) :
    SignType :=
  let p := dec pageant_width q.1
  if h : p.isSome ∧ z.isSome then
    let g := z.get h.2
    if Pass (p.get h.1) q.2 g t then ∏ b, (g.sheet b).sign else 0
  else 0

def worker (c : Scale) : c.Worker := fun q =>
  ∑ t, (∑ g, (rate q t (some g) : ℚ)) * ∏ i, (t i).eval

lemma width_guesses_le (c : Scale) : width (Guesses c) ≤ c.P * c.s ^ 4 := by
  change width ((Bank c → Shelf c) × (Bank c → Sheet c)) ≤ c.P * c.s ^ 4
  rw [width_prod, width_fun (ι := Bank c) (α := Shelf c), width_fun (ι := Bank c) (α := Sheet c)]
  have hwShelf : width (Shelf c) = bankLen c * c.q := by
    simp [Shelf, ReadAt, Position, width_fun, width_bool, Nat.card_prod, Nat.card_fin]
  have hwSheet : width (Sheet c) =
      (microCount c + 1) * (c.stateBits + 2) +
        microCount c * microLen c * (Nat.clog 2 (bankLen c) + Nat.clog 2 c.q) := by
    change width ((Fin (microCount c + 1) → Saved c) × (BlockId c × MicroId c → ReadAt c)) = _
    have hws : width SignType = 2 := by change width (Option Bool) = 2; rw [width_option, width_bool]
    simp [Saved, ReadAt, Position, BlockId, MicroId, width_prod, width_fun, width_fin, width_bool,
      Nat.card_prod, Nat.card_fin, hws]
  rw [hwShelf, hwSheet, Nat.card_fin]
  have hdp := ScaleAux.dp_ge c
  have hS := ScaleAux.S_ge c
  have hdS := ScaleAux.dS_ge c
  have hR := ScaleAux.R_ge c
  have hR0 := ScaleAux.R0_ge c
  have hM := ScaleAux.M_ge c
  have hdJ := ScaleAux.dJ_ge c
  have hdT := ScaleAux.dT_ge c
  have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  have hbb := bankCount_mul_bankLen_mul_q_le_Ps c
  have h1 : bankCount c * (bankLen c * c.q) ≤ c.P * c.s := by
    rw [← mul_assoc]; exact hbb
  have hst : c.stateBits + 2 ≤ microLen c * c.s := by
    have hsb : c.stateBits = 2 ^ (4096 * c.dp) := by
      unfold Scale.stateBits; rw [c.p_eq, shield_eq, ← pow_mul, mul_comm]
    rw [hsb, microLen_pow2 c, c.s_eq, ← pow_add]
    have h2 : 2 ^ 1 ≤ 2 ^ (4096 * c.dp) := ScaleAux.two_pow_le_two_pow_iff (by omega)
    calc 2 ^ (4096 * c.dp) + 2 ≤ 2 ^ (4096 * c.dp) + 2 ^ (4096 * c.dp) := by omega
      _ = 2 ^ (4096 * c.dp + 1) := by rw [pow_succ, mul_two]
      _ ≤ 2 ^ (10000 * c.dp - c.S + c.S) := ScaleAux.two_pow_le_two_pow_iff (by omega)
  have hmc1 : (microCount c + 1) * (c.stateBits + 2) ≤ 128 * bankLen c * c.q * c.s := by
    have hmc_pos := microCount_pos c
    have hle : microCount c + 1 ≤ 2 * microCount c := by omega
    calc (microCount c + 1) * (c.stateBits + 2)
        ≤ (2 * microCount c) * (microLen c * c.s) := Nat.mul_le_mul hle hst
      _ = 2 * (microCount c * microLen c) * c.s := by ring
      _ = 2 * (64 * bankLen c * c.q) * c.s := by rw [microCount_mul c]
      _ = 128 * bankLen c * c.q * c.s := by ring
  have hlog : Nat.clog 2 (bankLen c) + Nat.clog 2 c.q ≤ c.s := by
    have hbl : Nat.clog 2 (bankLen c) ≤ 1 + 128 * c.dp := by
      unfold bankLen
      rw [ScaleAux.maxInputs_pow2 c, show 2 * 2 ^ (128 * c.dp) = 2 ^ (1 + 128 * c.dp) by rw [pow_add, pow_one],
        Nat.clog_pow 2 _ (by decide)]
    have hq : Nat.clog 2 c.q ≤ c.dH := by
      rw [ScaleAux.q_pow2 c, Nat.clog_pow 2 _ (by decide)]; omega
    have hS1 : 1 ≤ c.S := by omega
    have hS2 : c.S ^ 2 ≤ c.S ^ 4 := Nat.pow_le_pow_right hS1 (by decide)
    have h1 : 1 + 128 * c.dp + c.dH ≤ c.S ^ 4 := by nlinarith [c.dJ_eq, c.dH_eq, hdJ]
    rw [c.s_eq]
    calc Nat.clog 2 (bankLen c) + Nat.clog 2 c.q ≤ c.S ^ 4 := by omega
      _ = 2 ^ (4 * c.dS) := by rw [c.S_eq, ← pow_mul, mul_comm c.dS 4]
      _ ≤ 2 ^ c.S := ScaleAux.two_pow_le_two_pow_iff (by omega)
  have hsh2 : width (Sheet c) ≤ 256 * (bankLen c * c.q) * c.s := by
    rw [hwSheet, microCount_mul c]
    have ha : 64 * bankLen c * c.q * (Nat.clog 2 (bankLen c) + Nat.clog 2 c.q) ≤
        64 * bankLen c * c.q * c.s := Nat.mul_le_mul_left _ hlog
    have hring : 128 * bankLen c * c.q * c.s + 64 * bankLen c * c.q * c.s ≤
        256 * (bankLen c * c.q) * c.s := by nlinarith
    omega
  have h257 : 257 ≤ c.s ^ 2 := by
    have : 2 ^ 9 ≤ c.s := two_pow_le_s c 9 (by decide)
    have hs1 : 1 ≤ c.s := ScaleAux.s_pos c
    calc 257 ≤ c.s := by omega
      _ = c.s * 1 := (mul_one _).symm
      _ ≤ c.s * c.s := Nat.mul_le_mul_left _ hs1
      _ = c.s ^ 2 := (pow_two c.s).symm
  calc bankCount c * (bankLen c * c.q) +
        bankCount c * ((microCount c + 1) * (c.stateBits + 2) +
          microCount c * microLen c * (Nat.clog 2 (bankLen c) + Nat.clog 2 c.q))
      = bankCount c * (bankLen c * c.q) + bankCount c * width (Sheet c) := by rw [hwSheet]
    _ ≤ c.P * c.s + bankCount c * (256 * (bankLen c * c.q) * c.s) :=
        Nat.add_le_add h1 (Nat.mul_le_mul_left _ hsh2)
    _ = c.P * c.s + 256 * (bankCount c * bankLen c * c.q) * c.s := by ring
    _ ≤ c.P * c.s + 256 * (c.P * c.s) * c.s := by gcongr
    _ ≤ 257 * (c.P * c.s ^ 2) := by
        have hs1 : 1 ≤ c.s := ScaleAux.s_pos c
        have : c.P * c.s ≤ c.P * c.s ^ 2 :=
          Nat.mul_le_mul_left c.P (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hs1)
        linarith
    _ = c.P * (257 * c.s ^ 2) := by ring
    _ ≤ c.P * (c.s ^ 2 * c.s ^ 2) := Nat.mul_le_mul_left c.P (Nat.mul_le_mul_right _ h257)
    _ = c.P * c.s ^ 4 := by ring

lemma taggable {c : Scale} : c.Taggable (worker c) := by
  have hs1 : 1 ≤ c.s := ScaleAux.s_pos c
  have hP1 : 1 ≤ c.P := ScaleAux.P_pos c
  have h2s : 2 ≤ c.s := by have := two_pow_le_s c 1 (by decide); omega
  refine ⟨2, h2s, (fun r => ∑ g, (rate r.1 r.2 (some g) : ℚ)), ?_, fun _ => rfl⟩
  have hwg := width_guesses_le c
  have hwg_wc : width (Guesses c) ≤ c.workerCost := by
    unfold Scale.workerCost; rw [shield_eq]
    exact hwg.trans (Nat.mul_le_mul_left c.P (Nat.pow_le_pow_right hs1 (by decide)))
  refine ⟨width (Guesses c), hwg_wc, (fun z => rate z.1.1 z.1.2 (dec le_rfl z.2)), ?_, ?_⟩
  · -- Prove Gates for rate
    let S := ((c.Setting × c.Socket) × Taps c) × Bits (width (Guesses c))
    let D0 := Deck.own S
    have hq1 : Cost D0 (fun z : S => z.1.1.1) 0 := CostAux.fst (CostAux.fst (CostAux.fst (CostAux.own S)))
    have hq2 : Cost D0 (fun z : S => z.1.1.2) 0 := CostAux.snd (CostAux.fst (CostAux.fst (CostAux.own S)))
    have ht : Cost D0 (fun z : S => z.1.2) 0 := CostAux.snd (CostAux.fst (CostAux.own S))
    have hb : Cost D0 (fun z : S => z.2) 0 := CostAux.snd (CostAux.own S)
    let pF : S → Option (Pageant c) := fun z => dec pageant_width z.1.1.1
    let gF : S → Option (Guesses c) := fun z => dec le_rfl z.2
    have hpF : Cost D0 pF (2 ^ 24 * (1 + c.settingLen)) :=
      CostAux.le (CostAux.map hq1 (GatesAux.dec_bound pageant_width)) (by omega)
    have hgF : Cost D0 gF (2 ^ 24 * (1 + width (Guesses c))) :=
      CostAux.le (CostAux.map hb (GatesAux.dec_bound (α := Guesses c) le_rfl)) (by omega)
    let D1 := deckAdd (deckAdd D0 pF) gF
    have hp1 : Cost D1 pF 0 := CostAux.weaken (CostAux.last D0 pF) gF
    have hg1 : Cost D1 gF 0 := CostAux.last (deckAdd D0 pF) gF
    have hq2_1 : Cost D1 (fun z : S => z.1.1.2) 0 := CostAux.weaken (CostAux.weaken hq2 pF) gF
    have ht_1 : Cost D1 (fun z : S => z.1.2) 0 := CostAux.weaken (CostAux.weaken ht pF) gF
    have hcond : Cost D1 (fun z : S => (pF z).isSome ∧ (gF z).isSome) 1 := by
      have ha : Cost D1 (fun z : S => (pF z).isSome = true) 0 :=
        CostAux.map (CostAux.map hp1 GatesAux.isSome) GatesAux.true_eq
      have hb' : Cost D1 (fun z : S => (gF z).isSome = true) 0 :=
        CostAux.map (CostAux.map hg1 GatesAux.isSome) GatesAux.true_eq
      exact CostAux.le (CostAux.map (CostAux.pair ha hb') GatesAux.andProp) (by omega)
    have hthen : Cost (deckPull D1 Subtype.val)
        (fun w : {z : S // (pF z).isSome ∧ (gF z).isSome} =>
          if Pass ((pF w.1).get w.2.1) w.1.1.1.2 ((gF w.1).get w.2.2) w.1.1.2 then
            ∏ b : Bank c, (((gF w.1).get w.2.2).sheet b).sign
          else 0)
        (c.P * c.s ^ shield 120 + 64 * bankCount c + 4 * width SignType) := by
      have hpg : Cost (deckPull D1 Subtype.val) (fun w : {z : S // (pF z).isSome ∧ (gF z).isSome} => (pF w.1).get w.2.1) 0 :=
        CostAux.get (fun w => w.2.1) (CostAux.pull hp1 Subtype.val)
      have hgg : Cost (deckPull D1 Subtype.val) (fun w : {z : S // (pF z).isSome ∧ (gF z).isSome} => (gF w.1).get w.2.2) 0 :=
        CostAux.get (fun w => w.2.2) (CostAux.pull hg1 Subtype.val)
      have hpass := CostAux.map
        (CostAux.pair hpg (CostAux.pair (CostAux.pull hq2_1 Subtype.val)
          (CostAux.pair hgg (CostAux.pull ht_1 Subtype.val))))
        (pass_gates (c := c))
      have hsigns : Cost (deckPull D1 Subtype.val)
          (fun (w : {z : S // (pF z).isSome ∧ (gF z).isSome}) (b : Bank c) =>
            (((gF w.1).get w.2.2).sheet b).sign) 0 := by
        have hge : Cost (deckPull D1 Subtype.val)
            (fun w : {z : S // (pF z).isSome ∧ (gF z).isSome} => guessesEquiv c ((gF w.1).get w.2.2)) 0 := hgg
        have hsh := CostAux.snd hge
        have hpi : Cost (deckPull D1 Subtype.val)
            (fun (w : {z : S // (pF z).isSome ∧ (gF z).isSome}) (b : Bank c) =>
              (((gF w.1).get w.2.2).sheet b).sign) (∑ _b : Bank c, 0) :=
          CostAux.pi fun b => by
            have hsb : Cost (deckPull D1 Subtype.val)
                (fun w : {z : S // (pF z).isSome ∧ (gF z).isSome} =>
                  sheetEquiv c (((gF w.1).get w.2.2).sheet b)) 0 := CostAux.eval hsh b
            exact CostAux.snd (CostAux.eval (CostAux.fst hsb) (Fin.last _))
        exact CostAux.le hpi (by simp)
      have hprod := CostAux.map hsigns (signProd_gates (Finset.univ : Finset (Bank c)))
      simp only [Finset.card_univ, Fintype.card_fin] at hprod
      have hite := CostAux.itePin hpass hprod (CostAux.const _ (0 : SignType))
      exact CostAux.le hite (by omega)
    have hdite := CostAux.ditePin
      (fun (z : S) (h : (pF z).isSome ∧ (gF z).isSome) =>
        if Pass ((pF z).get h.1) z.1.1.2 ((gF z).get h.2) z.1.2 then
          ∏ b : Bank c, (((gF z).get h.2).sheet b).sign
        else 0)
      (fun (_ : S) _ => (0 : SignType))
      hcond hthen (CostAux.const _ (0 : SignType))
    have hbind := CostAux.bind hpF (CostAux.bind (CostAux.weaken hgF pF) hdite)
    refine CostAux.le hbind ?_
    unfold Scale.workerCost
    rw [shield_eq, shield_eq]
    have hws : width SignType = 2 := by change width (Option Bool) = 2; rw [width_option, width_bool]
    rw [hws]
    have hset : c.settingLen ≤ c.P := Nat.div_le_self _ _
    have h24 : 2 ^ 24 ≤ c.s := two_pow_le_s c 24 (by decide)
    have hbc : bankCount c ≤ c.P * c.s := by
      have h1 := bankCount_mul_bankLen_mul_q_le_Ps c
      have h2 : 1 ≤ bankLen c * c.q := Nat.mul_pos (bankLen_pos c) (ScaleAux.q_pos c)
      calc bankCount c = bankCount c * 1 := (mul_one _).symm
        _ ≤ bankCount c * (bankLen c * c.q) := Nat.mul_le_mul_left _ h2
        _ = bankCount c * bankLen c * c.q := by ring
        _ ≤ c.P * c.s := h1
    have ht1 : 2 ^ 24 * (1 + c.settingLen) ≤ c.P * c.s ^ 2 := by
      have : 1 + c.settingLen ≤ 2 * c.P := by omega
      have h2s' : 2 * 2 ^ 24 ≤ c.s ^ 2 := by
        calc 2 * 2 ^ 24 ≤ c.s * c.s := Nat.mul_le_mul h2s h24
          _ = c.s ^ 2 := (pow_two c.s).symm
      calc 2 ^ 24 * (1 + c.settingLen) ≤ 2 ^ 24 * (2 * c.P) := Nat.mul_le_mul_left _ this
        _ = c.P * (2 * 2 ^ 24) := by ring
        _ ≤ c.P * c.s ^ 2 := Nat.mul_le_mul_left c.P h2s'
    have ht2 : 2 ^ 24 * (1 + width (Guesses c)) ≤ c.P * c.s ^ 6 := by
      have : 1 + width (Guesses c) ≤ 2 * (c.P * c.s ^ 4) := by
        have : 1 ≤ c.P * c.s ^ 4 := Nat.mul_pos hP1 (pow_pos hs1 _)
        omega
      have h2s' : 2 * 2 ^ 24 ≤ c.s ^ 2 := by
        calc 2 * 2 ^ 24 ≤ c.s * c.s := Nat.mul_le_mul h2s h24
          _ = c.s ^ 2 := (pow_two c.s).symm
      calc 2 ^ 24 * (1 + width (Guesses c)) ≤ 2 ^ 24 * (2 * (c.P * c.s ^ 4)) := Nat.mul_le_mul_left _ this
        _ = c.P * (2 * 2 ^ 24 * c.s ^ 4) := by ring
        _ ≤ c.P * (c.s ^ 2 * c.s ^ 4) := Nat.mul_le_mul_left c.P (Nat.mul_le_mul_right _ h2s')
        _ = c.P * c.s ^ 6 := by ring
    have ht3 : 64 * bankCount c ≤ c.P * c.s ^ 2 := by
      have h64 : 64 ≤ c.s := two_pow_le_s c 6 (by decide)
      calc 64 * bankCount c ≤ c.s * (c.P * c.s) := Nat.mul_le_mul h64 hbc
        _ = c.P * c.s ^ 2 := by ring
    have hle120 : ∀ m ≤ 120, c.P * c.s ^ m ≤ c.P * c.s ^ 120 := fun m hm =>
      Nat.mul_le_mul_left c.P (Nat.pow_le_pow_right hs1 hm)
    have h6s : 6 ≤ c.s ^ 8 := by
      have : 2 ^ 3 ≤ c.s := two_pow_le_s c 3 (by decide)
      calc 6 ≤ c.s := by omega
        _ = c.s * 1 := (mul_one _).symm
        _ ≤ c.s * c.s ^ 7 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hs1)
        _ = c.s ^ 8 := by rw [← pow_succ']
    have h17 : 17 ≤ c.P * c.s ^ 120 := by
      have : 2 ^ 5 ≤ c.s := two_pow_le_s c 5 (by decide)
      calc 17 ≤ c.s := by omega
        _ = 1 * c.s := (one_mul _).symm
        _ ≤ c.P * c.s ^ 120 := Nat.mul_le_mul hP1 (by
            calc c.s = c.s * 1 := (mul_one _).symm
              _ ≤ c.s * c.s ^ 119 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hs1)
              _ = c.s ^ 120 := by rw [← pow_succ'])
    have ha := hle120 2 (by decide)
    have hb' := hle120 6 (by decide)
    calc 2 ^ 24 * (1 + c.settingLen) +
          (2 ^ 24 * (1 + width (Guesses c)) +
            (1 + (c.P * c.s ^ 120 + 64 * bankCount c + 4 * 2) + 0 + 4 * 2))
        ≤ 5 * (c.P * c.s ^ 120) + 17 := by omega
      _ ≤ 6 * (c.P * c.s ^ 120) := by omega
      _ = c.P * (6 * c.s ^ 120) := by ring
      _ ≤ c.P * (c.s ^ 8 * c.s ^ 120) := Nat.mul_le_mul_left c.P (Nat.mul_le_mul_right _ h6s)
      _ = c.P * c.s ^ 128 := by ring
  · intro x
    exact (sum_dec (h := le_rfl) (fun y => (rate x.1 x.2 y : ℚ)) (by simp [rate])).symm

lemma presents {c : Scale} : Presents (worker c) := by
  intro p d k f x
  choose u won sign using fun b => k (p.script b) (f b) (p.reading x b)
  let g0 : Guesses c := ⟨p.reading x, u⟩
  let t0 := emit p x g0
  have h (t : Taps c) (g : Guesses c) :
      (rate (p.showing, x) t (some g) : ℚ) * ∏ i, (t i).eval =
        if t = t0 ∧ g = g0 then ∏ b, ((u b).sign : ℚ) else 0 := by
    have iff : Pass p x g t ∧ (∀ i, (t i).Valid) ↔ t = t0 ∧ g = g0 := by
      rw [pass_iff]
      constructor
      · rintro ⟨read, w, rfl⟩
        rw [read] at w
        have : g = g0 := guesses_ext read (funext fun b => (won b _).mp (w b))
        exact ⟨by rw [this], this⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, fun b => (won b _).mpr rfl, rfl⟩
    simp only [rate, Pageant.showing, dec_enc, Option.isSome_some, true_and, dite_true,
      Option.get_some]
    split_ifs with ok uniq uniq
    · have v := (iff.mpr uniq).2
      simp [Call.eval, v, uniq.2, g0, cast_sign_prod]
    · rw [← iff, not_and] at uniq
      obtain ⟨i, e⟩ := not_forall.mp (uniq ok)
      rw [prod_eq_zero (mem_univ i) (by simp [Call.eval, e]), mul_zero]
    · exact (ok (iff.mpr uniq).1).elim
    · simp
  simp only [worker, sum_mul, h]
  rw [sum_eq_single_of_mem t0 (mem_univ _)]
  · simp [sign]
  · intro t _ ne; simp [ne]

end Player

/-! ### Theater: Layout & Pack (`Deploy/Layout.lean`, `Deploy/Pack.lean`) -/

namespace Theater

abbrev Tick (c : Scale) := Fin c.T
abbrev Occ (c : Scale) (n : ℕ) := Fin n × c.Size
abbrev Seat (c : Scale) := Tick c × Bank c × Position c

structure Layout (c : Scale) (n : ℕ) where
  seat : Fin n → Seat c
  index : Occ c n → Fin c.T

def layoutEquiv (c : Scale) (n : ℕ) :
    Layout c n ≃ (Fin n → Seat c) × (Occ c n → Fin c.T) where
  toFun l := (l.seat, l.index)
  invFun p := ⟨p.1, p.2⟩
  left_inv l := by cases l; rfl
  right_inv p := by cases p; rfl

instance (c : Scale) (n : ℕ) : Bus (Layout c n) := Bus.equiv (layoutEquiv c n)
instance (c : Scale) : Finite c.Job := Finite.of_equiv _ (Scale.jobEquiv c).symm
instance (c : Scale) (n : ℕ) : Finite (c.Roster n) := Finite.of_equiv _ (Scale.rosterEquiv c n).symm
instance (c : Scale) (n : ℕ) : Finite (Layout c n) := Finite.of_equiv _ (layoutEquiv c n).symm
instance (c : Scale) (n : ℕ) : Finite (Bus.Pin (Layout c n)) :=
  inferInstanceAs (Finite (Bus.Pin ((Fin n → Seat c) × (Occ c n → Fin c.T))))

open Script Seg

section LayoutDef
variable {c : Scale} {n : ℕ} (r : c.Roster n) (l : Layout c n)

def active (o : Occ c n) : Prop := o.2 ≤ (r.jobs o.1).size

def shifted (o : Occ c n) : Seat c :=
  let s := l.seat o.1
  (s.1, s.2.1, move s.2.2 o.2)

def jack (o : Occ c n) : Tick c × c.Slot :=
  ((l.seat o.1).1, ((r.jobs o.1).src o.2).1, l.index o)

structure Safe : Prop where
  spot ⦃o o'⦄ : active r o → active r o' → shifted l o = shifted l o' → o = o'
  pin ⦃o o'⦄ : active r o → active r o' → jack r l o = jack r l o' → o = o'

def content : Seat c → Option (c.Size × c.TaskKey) :=
  scatter (fun j => (l.seat j, some ((r.jobs j).size, (r.jobs j).key)))

def sockets : Seat c → c.Slot :=
  let a := scatter (fun o => (shifted l o, if active r o then some (jack r l o).2 else none))
  fun s => (a s).getD (⟨0, ScaleAux.pageCount_pos c⟩, ⟨0, ScaleAux.T_pos c⟩)

def patch : Tick c → c.Slot → c.Addr :=
  let a := scatter (fun o => (jack r l o,
    if active r o then some (((r.jobs o.1).src o.2).2) else none))
  fun t s => (a (t, s)).getD ⟨0, ScaleAux.addr_pos c⟩

def pageants (k : Keypad c) : Tick c → Pageant c :=
  let entries := content r l
  let order := sockets r l
  fun t => ⟨k, fun b j => entries (t, b, j), fun b j => order (t, b, j)⟩

def compile (k : Keypad c) : c.Cmd :=
  let p := pageants r l k
  ⟨fun t => (p t).showing, patch r l, r.exponent⟩

end LayoutDef

/-! ### Shared `compile` & `pack` asymptotic bounds -/

lemma seat_card_le (c : Scale) : Nat.card (Seat c) ≤ c.taskCost := by
  simp only [Seat, Tick, Bank, Position, Nat.card_prod, Nat.card_fin]
  have hdp := ScaleAux.dp_ge c
  have hS := ScaleAux.S_ge c
  have hdS := ScaleAux.dS_ge c
  have hR := ScaleAux.R_ge c
  have hR0 := ScaleAux.R0_ge c
  have hM := ScaleAux.M_ge c
  have hdJ := ScaleAux.dJ_ge c
  have hdT := ScaleAux.dT_ge c
  have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  have hbb := bankCount_mul_bankLen_le c
  rw [← mul_assoc, mul_comm c.T (bankCount c), mul_assoc (bankCount c), mul_comm c.T (bankLen c), ← mul_assoc]
  have h4k : 4 * c.k ≤ 2 ^ c.S := by
    have := k_mul_le_s c 4 (by decide); rwa [c.s_eq] at this
  have h1 : 4 * c.k * (c.P / c.q) * c.T ≤ 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 9 * c.dJ - 1) := by
    rw [P_div_q_pow2 c, c.T_eq]
    calc 4 * c.k * 2 ^ (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp)) * 2 ^ c.dT
        ≤ 2 ^ c.S * 2 ^ (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp)) * 2 ^ c.dT := by gcongr
      _ = 2 ^ (c.S + (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp)) + c.dT) := by
          rw [pow_add, pow_add]
      _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
  have h2 : 2 * c.maxInputs * c.T ≤ 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 9 * c.dJ - 1) := by
    rw [ScaleAux.maxInputs_pow2 c, c.T_eq]
    calc 2 * 2 ^ (128 * c.dp) * 2 ^ c.dT = 2 ^ (1 + 128 * c.dp + c.dT) := by
          rw [pow_add, pow_add, pow_one]
      _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
  rw [taskCost_pow2 c]
  have hsum : 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 9 * c.dJ - 1) +
      2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 9 * c.dJ - 1) =
      2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 9 * c.dJ) := by
    rw [← two_mul, ← pow_succ', show c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 9 * c.dJ - 1 + 1 =
      c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 9 * c.dJ by omega]
  calc bankCount c * bankLen c * c.T
      ≤ (4 * c.k * (c.P / c.q) + 2 * c.maxInputs) * c.T := Nat.mul_le_mul_right c.T hbb
    _ = 4 * c.k * (c.P / c.q) * c.T + 2 * c.maxInputs * c.T := by ring
    _ ≤ _ + _ := Nat.add_le_add h1 h2
    _ = _ := hsum

lemma tick_slot_card_le (c : Scale) : Nat.card (Tick c × c.Slot) ≤ c.taskCost := by
  simp only [Tick, Nat.card_prod, Nat.card_fin]
  have h1 : c.T * (c.pageCount * c.T) = c.T * (2 * c.k * (c.P / c.q)) := by
    rw [pageCount_mul_T c]
  rw [h1]
  have hdp := ScaleAux.dp_ge c
  have hS := ScaleAux.S_ge c
  have hdS := ScaleAux.dS_ge c
  have hR := ScaleAux.R_ge c
  have hR0 := ScaleAux.R0_ge c
  have hM := ScaleAux.M_ge c
  have hdJ := ScaleAux.dJ_ge c
  have hdT := ScaleAux.dT_ge c
  have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  have h2k : 2 * c.k ≤ 2 ^ c.S := by
    have := k_mul_le_s c 2 (by decide); rwa [c.s_eq] at this
  rw [taskCost_pow2 c, P_div_q_pow2 c, c.T_eq]
  calc 2 ^ c.dT * (2 * c.k * 2 ^ (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp)))
      ≤ 2 ^ c.dT * (2 ^ c.S * 2 ^ (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp))) := by gcongr
    _ = 2 ^ (c.dT + c.S + (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp))) := by
        rw [pow_add, pow_add, mul_assoc]
    _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)

lemma sortCost_task_le (c : Scale) {N W : ℕ}
    (hN : N ≤ 2 * c.taskCost * c.maxInputs) (hW : W ≤ 4 * c.h) :
    2 ^ (shield 120) * sortCost N W ≤ c.E / c.J ^ 8 := by
  unfold sortCost
  rw [shield_eq, shield_eq]
  have hdp := ScaleAux.dp_ge c
  have hS := ScaleAux.S_ge c
  have hdS := ScaleAux.dS_ge c
  have hR := ScaleAux.R_ge c
  have hR0 := ScaleAux.R0_ge c
  have hM := ScaleAux.M_ge c
  have hdJ := ScaleAux.dJ_ge c
  have hdT := ScaleAux.dT_ge c
  have hh := ScaleAux.h_ge c
  have htc := taskCost_pow2 c
  have hN_pow : 1 + N ≤ 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 9 * c.dJ + 128 * c.dp + 2) := by
    have h1 : 1 ≤ c.taskCost * c.maxInputs := by
      rw [htc, ScaleAux.maxInputs_pow2 c]; exact Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)
    have hN' : N ≤ 2 * (c.taskCost * c.maxInputs) := by rw [← mul_assoc]; exact hN
    calc 1 + N ≤ 4 * (c.taskCost * c.maxInputs) := by omega
      _ = 2 ^ 2 * (2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 9 * c.dJ) * 2 ^ (128 * c.dp)) := by
          rw [htc, ScaleAux.maxInputs_pow2 c]; ring
      _ = 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 9 * c.dJ + 128 * c.dp + 2) := by
          rw [pow_add, pow_add]; ring
  have hclogN : Nat.clog 2 N ≤ 2 * c.h := by
    apply ScaleAux.clog_le_of_le_pow
    exact (Nat.le_add_left N 1).trans (hN_pow.trans (ScaleAux.two_pow_le_two_pow_iff (by omega)))
  have h1log : 1 + Nat.clog 2 N ≤ 2 ^ (10002 * c.dp) := by
    rw [ScaleAux.h_pow2 c] at hclogN
    have : 1 ≤ 2 ^ (10000 * c.dp) := pow_pos (by decide : 0 < 2) (10000 * c.dp)
    calc 1 + Nat.clog 2 N ≤ 4 * 2 ^ (10000 * c.dp) := by omega
      _ = 2 ^ 2 * 2 ^ (10000 * c.dp) := rfl
      _ = 2 ^ (2 + 10000 * c.dp) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (10002 * c.dp) := ScaleAux.two_pow_le_two_pow_iff (by omega)
  have h1logW : 1 + Nat.clog 2 N + W ≤ 2 ^ (10004 * c.dp) := by
    have h4h : 4 * c.h = 2 ^ (2 + 10000 * c.dp) := by rw [ScaleAux.h_pow2 c, pow_add]; ring
    have : 2 ^ (10002 * c.dp) ≤ 2 ^ (10003 * c.dp) := ScaleAux.two_pow_le_two_pow_iff (by omega)
    have : 2 ^ (2 + 10000 * c.dp) ≤ 2 ^ (10003 * c.dp) := ScaleAux.two_pow_le_two_pow_iff (by omega)
    calc 1 + Nat.clog 2 N + W ≤ 2 ^ (10003 * c.dp) + 2 ^ (10003 * c.dp) := by omega
      _ = 2 ^ (10003 * c.dp + 1) := by rw [pow_succ, mul_two]
      _ ≤ 2 ^ (10004 * c.dp) := ScaleAux.two_pow_le_two_pow_iff (by omega)
  rw [E_div_J_pow2 c 8 (by decide)]
  calc 2 ^ 120 * (2 ^ 64 * (1 + N) * (1 + Nat.clog 2 N) ^ 2 * (1 + Nat.clog 2 N + W))
      ≤ 2 ^ 120 * (2 ^ 64 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 9 * c.dJ + 128 * c.dp + 2) *
          (2 ^ (10002 * c.dp)) ^ 2 * 2 ^ (10004 * c.dp)) := by gcongr
    _ = 2 ^ (120 + 64 + (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 9 * c.dJ + 128 * c.dp + 2) +
          2 * (10002 * c.dp) + 10004 * c.dp) := by
        rw [← pow_mul, mul_comm (10002 * c.dp) 2, ← pow_add, ← pow_add, ← pow_add, ← pow_add]; ring_nf
    _ ≤ 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 8 * c.dJ) :=
        ScaleAux.two_pow_le_two_pow_iff (by omega)

lemma width_seat_le (c : Scale) : width (Seat c) ≤ 3 * c.h := by
  simp only [Seat, Tick, Bank, Position, width_prod, width_fin]
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c; have hdS := ScaleAux.dS_ge c
  have hdp := ScaleAux.dp_ge c
  have hS := ScaleAux.S_ge c
  have hdJ := ScaleAux.dJ_ge c
  have hdT := ScaleAux.dT_ge c
  have hh := ScaleAux.h_ge c
  have hT : Nat.clog 2 c.T = c.dT := by rw [c.T_eq, Nat.clog_pow 2 _ (by decide)]
  have hbc : Nat.clog 2 (bankCount c) ≤ 2 * c.h := by
    apply ScaleAux.clog_le_of_le_pow
    have h1 := seat_card_le c
    have h2 : bankCount c ≤ Nat.card (Seat c) := by
      simp only [Seat, Tick, Bank, Position, Nat.card_prod, Nat.card_fin]
      have : 1 ≤ c.T * bankLen c := Nat.mul_pos (ScaleAux.T_pos c) (bankLen_pos c)
      calc bankCount c = bankCount c * 1 := (mul_one _).symm
        _ ≤ bankCount c * (c.T * bankLen c) := Nat.mul_le_mul_left _ this
        _ = c.T * (bankCount c * bankLen c) := by ring
    exact h2.trans (h1.trans (by rw [taskCost_pow2 c]; exact ScaleAux.two_pow_le_two_pow_iff (by omega)))
  have hbl : Nat.clog 2 (bankLen c) ≤ 1 + 128 * c.dp := by
    unfold bankLen
    rw [ScaleAux.maxInputs_pow2 c, show 2 * 2 ^ (128 * c.dp) = 2 ^ (1 + 128 * c.dp) by rw [pow_add, pow_one],
      Nat.clog_pow 2 _ (by decide)]
  rw [hT]; omega

lemma active_occ_gates {c : Scale} {n : ℕ} (o : Occ c n) :
    Gates (fun r : c.Roster n => active r o) (128 * (1 + Nat.clog 2 c.maxInputs)) := by
  let D0 := Deck.own (c.Roster n)
  have hr : Cost D0 (fun r : c.Roster n => Scale.rosterEquiv c n r) 0 := CostAux.own (c.Roster n)
  have hjobs : Cost D0 (fun r : c.Roster n => r.jobs) 0 := CostAux.fst hr
  have hje : Cost D0 (fun r : c.Roster n => Scale.jobEquiv c (r.jobs o.1)) 0 := CostAux.eval hjobs o.1
  have h1 := CostAux.map (CostAux.pair (CostAux.const D0 o.2) (CostAux.fst hje)) GatesAux.fin_le
  exact CostAux.le h1 (by omega)

lemma shifted_occ_gates {c : Scale} {n : ℕ} (o : Occ c n) :
    Gates (fun l : Layout c n => shifted l o) (2 ^ 12 * (1 + Nat.clog 2 (bankLen c))) := by
  let S := Layout c n
  let D0 := Deck.own S
  have hl : Cost D0 (fun l : S => layoutEquiv c n l) 0 := CostAux.own S
  have hseat : Cost D0 (fun l : S => l.seat) 0 := CostAux.fst hl
  have hso := CostAux.eval hseat o.1
  have ht := CostAux.fst hso
  have hb := CostAux.fst (CostAux.snd hso)
  have hp := CostAux.snd (CostAux.snd hso)
  have hsum := CostAux.addNat (CostAux.fin_val hp) (CostAux.const D0 o.2.val)
  have hlt := CostAux.ltNat hsum (CostAux.const D0 (bankLen c))
  have hsp1 : span (fun l : S => (l.seat o.1).2.2.val) ≤ Nat.clog 2 (bankLen c) :=
    span_le_of_lt (fun l => (l.seat o.1).2.2.isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) _))
  have hsp2 : span (fun _ : S => o.2.val) ≤ Nat.clog 2 (bankLen c) :=
    span_le_of_lt (fun _ => (o.2.isLt.trans (by unfold bankLen; have := ScaleAux.maxInputs_pos c; omega)).trans_le
      (Nat.le_pow_clog (by decide : 1 < 2) _))
  have hspb : span (fun _ : S => bankLen c) ≤ 1 + Nat.clog 2 (bankLen c) :=
    span_le_of_lt (fun _ => by
      have := Nat.le_pow_clog (by decide : 1 < 2) (bankLen c)
      rw [pow_add, pow_one]; have := pow_pos (by decide : 0 < 2) (Nat.clog 2 (bankLen c)); omega)
  have hsps : span (fun l : S => (l.seat o.1).2.2.val + o.2.val) ≤ 1 + Nat.clog 2 (bankLen c) :=
    span_le_of_lt (fun l => by
      have h1 := (l.seat o.1).2.2.isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) (bankLen c))
      have h2 := (o.2.isLt.trans (by unfold bankLen; have := ScaleAux.maxInputs_pos c; omega)).trans_le
        (Nat.le_pow_clog (by decide : 1 < 2) (bankLen c))
      rw [pow_add, pow_one]; omega)
  have hthen := CostAux.fin (fun w : {l : S // (l.seat o.1).2.2.val + o.2.val < bankLen c} => w.2)
    (CostAux.pull hsum Subtype.val)
  have hmv := CostAux.ditePin
    (fun (l : S) (h : (l.seat o.1).2.2.val + o.2.val < bankLen c) =>
      (⟨(l.seat o.1).2.2.val + o.2.val, h⟩ : Position c))
    (fun (l : S) _ => (l.seat o.1).2.2)
    hlt hthen (CostAux.pull hp Subtype.val)
  have hpos_w : width (Position c) = Nat.clog 2 (bankLen c) := width_fin
  have htot := CostAux.pair ht (CostAux.pair hb hmv)
  exact CostAux.le htot (by rw [hpos_w]; omega)

lemma jack_occ_gates {c : Scale} {n : ℕ} (o : Occ c n) :
    Gates (fun x : c.Roster n × Layout c n => jack x.1 x.2 o) 0 := by
  let S := c.Roster n × Layout c n
  let D0 := Deck.own S
  have hr : Cost D0 (fun x : S => Scale.rosterEquiv c n x.1) 0 := CostAux.fst (CostAux.own S)
  have hl : Cost D0 (fun x : S => layoutEquiv c n x.2) 0 := CostAux.snd (CostAux.own S)
  have hjobs : Cost D0 (fun x : S => x.1.jobs) 0 := CostAux.fst hr
  have hseat : Cost D0 (fun x : S => x.2.seat) 0 := CostAux.fst hl
  have hidx : Cost D0 (fun x : S => x.2.index) 0 := CostAux.snd hl
  have hje : Cost D0 (fun x : S => Scale.jobEquiv c (x.1.jobs o.1)) 0 := CostAux.eval hjobs o.1
  have hsr := CostAux.eval (CostAux.snd (CostAux.snd hje)) o.2
  exact CostAux.pair (CostAux.fst (CostAux.eval hseat o.1))
    (CostAux.pair (CostAux.fst hsr) (CostAux.eval hidx o))

lemma task_small_term (c : Scale) {A B : ℕ}
    (hA : A ≤ c.taskCost * c.maxInputs) (hB : B ≤ 2 ^ 20 * c.h) :
    A * B ≤ c.E / c.J ^ 8 := by
  have hdp := ScaleAux.dp_ge c; have hS := ScaleAux.S_ge c; have hdS := ScaleAux.dS_ge c
  have hR := ScaleAux.R_ge c; have hR0 := ScaleAux.R0_ge c; have hM := ScaleAux.M_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  rw [E_div_J_pow2 c 8 (by decide)]
  calc A * B ≤ (c.taskCost * c.maxInputs) * (2 ^ 20 * c.h) := Nat.mul_le_mul hA hB
    _ = 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 9 * c.dJ + 128 * c.dp + 20 + 10000 * c.dp) := by
        rw [taskCost_pow2 c, ScaleAux.maxInputs_pow2 c, ScaleAux.h_pow2 c,
          pow_add, pow_add, pow_add]; ring
    _ ≤ 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 8 * c.dJ) :=
        ScaleAux.two_pow_le_two_pow_iff (by omega)

lemma sortCost_100_task_le (c : Scale) {N W : ℕ}
    (hN : N ≤ 2 * c.taskCost * c.maxInputs) (hW : W ≤ 4 * c.h) :
    2 ^ (shield 100) * sortCost N W ≤ c.E / c.J ^ 8 := by
  have h1 := sortCost_task_le c hN hW
  have h2 : 2 ^ (shield 100) ≤ 2 ^ (shield 120) := by
    rw [shield_eq, shield_eq]; exact ScaleAux.two_pow_le_two_pow_iff (by decide)
  exact (Nat.mul_le_mul_right _ h2).trans h1

lemma width_seat_slot_le (c : Scale) : width (Seat c) + width c.Slot ≤ 4 * c.h := by
  simp only [Seat, Tick, Bank, Position, width_prod, width_fin]
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hT : Nat.clog 2 c.T = c.dT := by rw [c.T_eq, Nat.clog_pow 2 _ (by decide)]
  have hbc : Nat.clog 2 (bankCount c) ≤ c.h + c.dT := by
    apply ScaleAux.clog_le_of_le_pow
    have hseat_c := seat_card_le c
    have h2 : bankCount c ≤ Nat.card (Seat c) := by
      simp only [Seat, Tick, Bank, Position, Nat.card_prod, Nat.card_fin]
      have : 1 ≤ c.T * bankLen c := Nat.mul_pos (ScaleAux.T_pos c) (bankLen_pos c)
      calc bankCount c = bankCount c * 1 := (mul_one _).symm
        _ ≤ bankCount c * (c.T * bankLen c) := Nat.mul_le_mul_left _ this
        _ = c.T * (bankCount c * bankLen c) := by ring
    exact h2.trans (hseat_c.trans (by rw [taskCost_pow2 c]; exact ScaleAux.two_pow_le_two_pow_iff (by omega)))
  have hbl : Nat.clog 2 (bankLen c) ≤ 1 + 128 * c.dp := by
    unfold bankLen
    rw [ScaleAux.maxInputs_pow2 c, show 2 * 2 ^ (128 * c.dp) = 2 ^ (1 + 128 * c.dp) by rw [pow_add, pow_one],
      Nat.clog_pow 2 _ (by decide)]
  have hpc : Nat.clog 2 c.pageCount ≤ c.h + 10000 * c.dp := by
    apply ScaleAux.clog_le_of_le_pow
    have h2k : 2 * c.k ≤ 2 ^ c.S := by have := k_mul_le_s c 2 (by decide); rwa [c.s_eq] at this
    calc c.pageCount ≤ 2 * c.k * c.P := pageCount_le c
      _ ≤ 2 ^ c.S * 2 ^ (c.h + 10000 * c.dp - 4 * c.S) := by rw [ScaleAux.P_pow2 c]; gcongr
      _ = 2 ^ (c.S + (c.h + 10000 * c.dp - 4 * c.S)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (c.h + 10000 * c.dp) := ScaleAux.two_pow_le_two_pow_iff (by omega)
  rw [hT]; omega

lemma content_gates {c : Scale} {n : ℕ} (hn : n ≤ c.taskCost) :
    Gates (fun x : c.Roster n × Layout c n => content x.1 x.2) (c.E / c.J ^ 8) := by
  let S := c.Roster n × Layout c n
  let D0 := Deck.own S
  have hr : Cost D0 (fun x : S => Scale.rosterEquiv c n x.1) 0 := CostAux.fst (CostAux.own S)
  have hl : Cost D0 (fun x : S => layoutEquiv c n x.2) 0 := CostAux.snd (CostAux.own S)
  have hjobs : Cost D0 (fun x : S => x.1.jobs) 0 := CostAux.fst hr
  have hseat : Cost D0 (fun x : S => x.2.seat) 0 := CostAux.fst hl
  have hcont_in : Cost D0 (fun (x : S) (j : Fin n) =>
      (x.2.seat j, some ((x.1.jobs j).size, (x.1.jobs j).key))) 0 := by
    have hpi : Cost D0 (fun (x : S) (j : Fin n) =>
        (x.2.seat j, some ((x.1.jobs j).size, (x.1.jobs j).key))) (∑ _j : Fin n, 0) :=
      CostAux.pi fun j => by
        have hje : Cost D0 (fun x : S => Scale.jobEquiv c (x.1.jobs j)) 0 := CostAux.eval hjobs j
        exact CostAux.pair (CostAux.eval hseat j)
          (CostAux.map (CostAux.pair (CostAux.fst hje) (CostAux.fst (CostAux.snd hje))) GatesAux.someOpt)
    exact CostAux.le hpi (by simp)
  have hcont := CostAux.map hcont_in (scatter_gates (ι := Fin n) (α := Seat c) (β := c.Size × c.TaskKey))
  refine CostAux.le hcont ?_
  rw [zero_add]
  apply sortCost_100_task_le c
  · rw [Nat.card_fin]
    have h1 := seat_card_le c
    have hm1 : 1 ≤ c.maxInputs := ScaleAux.maxInputs_pos c
    have : n + Nat.card (Seat c) ≤ 2 * c.taskCost := by omega
    calc n + Nat.card (Seat c) ≤ (2 * c.taskCost) * 1 := by omega
      _ ≤ 2 * c.taskCost * c.maxInputs := Nat.mul_le_mul_left _ hm1
  · have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
    have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
    have hwSeat := width_seat_le c
    have hwKey : width (c.Size × c.TaskKey) ≤ c.h := by
      simp only [width_prod, width_fin, width_fun, width_bool, Nat.card_fin, mul_one]
      have hm : Nat.clog 2 c.maxInputs = 128 * c.dp := by
        rw [ScaleAux.maxInputs_pow2 c, Nat.clog_pow 2 _ (by decide)]
      have hk : c.keyBits = 2 ^ (512 * c.dp) := by
        unfold Scale.keyBits; rw [c.p_eq, shield_eq, ← pow_mul, mul_comm]
      rw [hm, hk, ScaleAux.h_pow2 c]
      have := Nat.lt_two_pow_self (n := 512 * c.dp)
      calc 128 * c.dp + 2 ^ (512 * c.dp) ≤ 2 ^ (512 * c.dp) + 2 ^ (512 * c.dp) := by omega
        _ = 2 ^ (512 * c.dp + 1) := by rw [pow_succ, mul_two]
        _ ≤ 2 ^ (10000 * c.dp) := ScaleAux.two_pow_le_two_pow_iff (by omega)
    omega

lemma sockets_gates {c : Scale} {n : ℕ} (hn : n ≤ c.taskCost) :
    Gates (fun x : c.Roster n × Layout c n => sockets x.1 x.2) (3 * (c.E / c.J ^ 8)) := by
  let S := c.Roster n × Layout c n
  let D0 := Deck.own S
  have hr : Cost D0 (fun x : S => x.1) 0 := CostAux.fst (CostAux.own S)
  have hl : Cost D0 (fun x : S => x.2) 0 := CostAux.snd (CostAux.own S)
  have hsock_in : Cost D0 (fun (x : S) (o : Occ c n) =>
      (shifted x.2 o, if active x.1 o then some (jack x.1 x.2 o).2 else none))
      (∑ _o : Occ c n, (2 ^ 12 * (1 + Nat.clog 2 (bankLen c)) + 128 * (1 + Nat.clog 2 c.maxInputs) +
        4 * width (Option c.Slot))) := by
    refine CostAux.pi fun o => ?_
    have hact := CostAux.map hr (active_occ_gates o)
    have hsh := CostAux.map hl (shifted_occ_gates o)
    have hjk := CostAux.map (CostAux.own S) (jack_occ_gates o)
    have hval := CostAux.itePin hact (CostAux.map (CostAux.snd hjk) GatesAux.someOpt)
      (CostAux.const D0 (none : Option c.Slot))
    exact CostAux.le (CostAux.pair hsh hval) (by omega)
  let scF : S → Seat c → Option c.Slot :=
    fun x => scatter (fun o => (shifted x.2 o, if active x.1 o then some (jack x.1 x.2 o).2 else none))
  have hsock_sc := CostAux.map hsock_in (scatter_gates (ι := Occ c n) (α := Seat c) (β := c.Slot))
  have hgd_inner : Cost (deckAdd D0 scF) (fun (x : S) (s : Seat c) =>
      (scF x s).getD (⟨0, ScaleAux.pageCount_pos c⟩, ⟨0, ScaleAux.T_pos c⟩))
      (∑ _s : Seat c, 4 * width c.Slot) := by
    refine CostAux.pi fun s => ?_
    have h1 := CostAux.map
      (CostAux.pair (CostAux.eval (CostAux.last D0 scF) s)
        (CostAux.const _ ((⟨0, ScaleAux.pageCount_pos c⟩, ⟨0, ScaleAux.T_pos c⟩) : c.Slot)))
      GatesAux.getD
    exact CostAux.le h1 (by omega)
  have hbind := CostAux.bind hsock_sc hgd_inner
  refine CostAux.le hbind ?_
  have hocc_c : Nat.card (Occ c n) = n * c.maxInputs := by simp [Occ, Nat.card_prod, Nat.card_fin]
  have hocc_le : Nat.card (Occ c n) ≤ c.taskCost * c.maxInputs := by
    rw [hocc_c]; exact Nat.mul_le_mul_right _ hn
  have hseat_c := seat_card_le c
  have hocc_eq : Fintype.card (Occ c n) = Nat.card (Occ c n) := (Nat.card_eq_fintype_card).symm
  have hseat_eq : Fintype.card (Seat c) = Nat.card (Seat c) := (Nat.card_eq_fintype_card).symm
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hocc_eq, hseat_eq]
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hwSlot : width c.Slot ≤ 3 * c.h := by
    simp only [width_prod, width_fin]
    have hp := clog_pageCount_le c
    have hT : Nat.clog 2 c.T = c.dT := by rw [c.T_eq, Nat.clog_pow 2 _ (by decide)]
    rw [hT]; omega
  have hbl_log : Nat.clog 2 (bankLen c) ≤ c.h := by
    unfold bankLen
    rw [ScaleAux.maxInputs_pow2 c, show 2 * 2 ^ (128 * c.dp) = 2 ^ (1 + 128 * c.dp) by rw [pow_add, pow_one],
      Nat.clog_pow 2 _ (by decide), ScaleAux.h_pow2 c]
    have := Nat.lt_two_pow_self (n := 10000 * c.dp); omega
  have hmi_log : Nat.clog 2 c.maxInputs ≤ c.h := by
    rw [ScaleAux.maxInputs_pow2 c, Nat.clog_pow 2 _ (by decide), ScaleAux.h_pow2 c]
    have := Nat.lt_two_pow_self (n := 10000 * c.dp); omega
  have ha1 : Nat.card (Occ c n) *
      (2 ^ 12 * (1 + Nat.clog 2 (bankLen c)) + 128 * (1 + Nat.clog 2 c.maxInputs) +
        4 * width (Option c.Slot)) ≤ c.E / c.J ^ 8 :=
    task_small_term c hocc_le (by rw [width_option]; have := ScaleAux.h_pos c; omega)
  have ha2 : 2 ^ (shield 100) * sortCost (Nat.card (Occ c n) + Nat.card (Seat c))
      (width (Seat c) + width c.Slot) ≤ c.E / c.J ^ 8 := by
    apply sortCost_100_task_le c
    · have : Nat.card (Seat c) ≤ c.taskCost * c.maxInputs :=
        hseat_c.trans (Nat.le_mul_of_pos_right _ (ScaleAux.maxInputs_pos c))
      rw [mul_assoc]; omega
    · exact width_seat_slot_le c
  have ha3 : Nat.card (Seat c) * (4 * width c.Slot) ≤ c.E / c.J ^ 8 :=
    task_small_term c (hseat_c.trans (Nat.le_mul_of_pos_right _ (ScaleAux.maxInputs_pos c))) (by omega)
  omega

lemma patch_gates {c : Scale} {n : ℕ} (hn : n ≤ c.taskCost) :
    Gates (fun x : c.Roster n × Layout c n => patch x.1 x.2) (3 * (c.E / c.J ^ 8)) := by
  let S := c.Roster n × Layout c n
  let D0 := Deck.own S
  have hr : Cost D0 (fun x : S => x.1) 0 := CostAux.fst (CostAux.own S)
  have hre : Cost D0 (fun x : S => Scale.rosterEquiv c n x.1) 0 := hr
  have hjobs : Cost D0 (fun x : S => x.1.jobs) 0 := CostAux.fst hre
  have hpatch_in : Cost D0 (fun (x : S) (o : Occ c n) =>
      (jack x.1 x.2 o, if active x.1 o then some (((x.1.jobs o.1).src o.2).2) else none))
      (∑ _o : Occ c n, (128 * (1 + Nat.clog 2 c.maxInputs) + 4 * width (Option c.Addr))) := by
    refine CostAux.pi fun o => ?_
    have hact := CostAux.map hr (active_occ_gates o)
    have hjk := CostAux.map (CostAux.own S) (jack_occ_gates o)
    have hje : Cost D0 (fun x : S => Scale.jobEquiv c (x.1.jobs o.1)) 0 := CostAux.eval hjobs o.1
    have hsr := CostAux.eval (CostAux.snd (CostAux.snd hje)) o.2
    have hval := CostAux.itePin hact (CostAux.map (CostAux.snd hsr) GatesAux.someOpt)
      (CostAux.const D0 (none : Option c.Addr))
    exact CostAux.le (CostAux.pair hjk hval) (by omega)
  let scF : S → Tick c × c.Slot → Option c.Addr :=
    fun x => scatter (fun o => (jack x.1 x.2 o, if active x.1 o then some (((x.1.jobs o.1).src o.2).2) else none))
  have hpatch_sc := CostAux.map hpatch_in (scatter_gates (ι := Occ c n) (α := Tick c × c.Slot) (β := c.Addr))
  have hgd_inner : Cost (deckAdd D0 scF) (fun (x : S) (t : Tick c) (s : c.Slot) =>
      (scF x (t, s)).getD ⟨0, ScaleAux.addr_pos c⟩)
      (∑ _t : Tick c, ∑ _s : c.Slot, 4 * width c.Addr) := by
    refine CostAux.pi fun t => CostAux.pi fun s => ?_
    have h1 := CostAux.map
      (CostAux.pair (CostAux.eval (CostAux.last D0 scF) (t, s))
        (CostAux.const _ (⟨0, ScaleAux.addr_pos c⟩ : c.Addr)))
      GatesAux.getD
    exact CostAux.le h1 (by omega)
  have hbind := CostAux.bind hpatch_sc hgd_inner
  refine CostAux.le hbind ?_
  have hocc_c : Nat.card (Occ c n) = n * c.maxInputs := by simp [Occ, Nat.card_prod, Nat.card_fin]
  have hocc_le : Nat.card (Occ c n) ≤ c.taskCost * c.maxInputs := by
    rw [hocc_c]; exact Nat.mul_le_mul_right _ hn
  have hts_c := tick_slot_card_le c
  have hocc_eq : Fintype.card (Occ c n) = Nat.card (Occ c n) := (Nat.card_eq_fintype_card).symm
  have hts_eq : Fintype.card (Tick c) * Fintype.card c.Slot = Nat.card (Tick c × c.Slot) := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hocc_eq, ← mul_assoc, hts_eq]
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hwAddr : width c.Addr ≤ 2 * c.dT := by rw [width_fin]; exact clog_addr_le c
  have hmi_log : Nat.clog 2 c.maxInputs ≤ c.h := by
    rw [ScaleAux.maxInputs_pow2 c, Nat.clog_pow 2 _ (by decide), ScaleAux.h_pow2 c]
    have := Nat.lt_two_pow_self (n := 10000 * c.dp); omega
  have ha1 : Nat.card (Occ c n) *
      (128 * (1 + Nat.clog 2 c.maxInputs) + 4 * width (Option c.Addr)) ≤ c.E / c.J ^ 8 :=
    task_small_term c hocc_le (by rw [width_option]; have := ScaleAux.h_pos c; omega)
  have ha2 : 2 ^ (shield 100) * sortCost (Nat.card (Occ c n) + Nat.card (Tick c × c.Slot))
      (width (Tick c × c.Slot) + width c.Addr) ≤ c.E / c.J ^ 8 := by
    apply sortCost_100_task_le c
    · have : Nat.card (Tick c × c.Slot) ≤ c.taskCost * c.maxInputs :=
        hts_c.trans (Nat.le_mul_of_pos_right _ (ScaleAux.maxInputs_pos c))
      rw [mul_assoc]; omega
    · simp only [width_prod, width_fin]
      have hp := clog_pageCount_le c
      have hT : Nat.clog 2 c.T = c.dT := by rw [c.T_eq, Nat.clog_pow 2 _ (by decide)]
      have haddr := clog_addr_le c
      rw [hT]; omega
  have ha3 : Nat.card (Tick c × c.Slot) * (4 * width c.Addr) ≤ c.E / c.J ^ 8 :=
    task_small_term c (hts_c.trans (Nat.le_mul_of_pos_right _ (ScaleAux.maxInputs_pos c))) (by omega)
  have hts_mul : Nat.card (Tick c × c.Slot) * 4 * width c.Addr =
      Nat.card (Tick c × c.Slot) * (4 * width c.Addr) := by ring
  rw [hts_mul]
  omega

lemma compile_gates {c : Scale} {n : ℕ} (k : Keypad c) (hn : n ≤ c.taskCost) :
    Gates (fun x : c.Roster n × Layout c n => compile x.1 x.2 k)
      (c.E / c.J ^ 7) := by
  let S := c.Roster n × Layout c n
  let D0 := Deck.own S
  have hre : Cost D0 (fun x : S => Scale.rosterEquiv c n x.1) 0 := CostAux.fst (CostAux.own S)
  have hexp : Cost D0 (fun x : S => x.1.exponent) 0 := CostAux.snd hre
  have hcont : Cost D0 (fun x : S => content x.1 x.2) (c.E / c.J ^ 8) := content_gates hn
  have hsock : Cost D0 (fun x : S => sockets x.1 x.2) (3 * (c.E / c.J ^ 8)) := sockets_gates hn
  have hpatch : Cost D0 (fun x : S => patch x.1 x.2) (3 * (c.E / c.J ^ 8)) := patch_gates hn
  have hset_all : Cost (deckAdd (deckAdd D0 (fun x : S => content x.1 x.2)) (fun x : S => sockets x.1 x.2))
      (fun (x : S) (t : Tick c) => (pageants x.1 x.2 k t).showing) 0 := by
    let D2 := deckAdd (deckAdd D0 (fun x : S => content x.1 x.2)) (fun x : S => sockets x.1 x.2)
    have hc2 : Cost D2 (fun x : S => content x.1 x.2) 0 := CostAux.weaken (CostAux.last D0 _) _
    have hs2 : Cost D2 (fun x : S => sockets x.1 x.2) 0 := CostAux.last _ _
    have hpi : Cost D2 (fun (x : S) (t : Tick c) => (pageants x.1 x.2 k t).showing) (∑ _t : Tick c, 0) :=
      CostAux.pi fun t => by
        have hscr : Cost D2 (fun (x : S) (b : Bank c) (j : Position c) => content x.1 x.2 (t, b, j)) 0 := by
          have h1 : Cost D2 (fun (x : S) (b : Bank c) (j : Position c) => content x.1 x.2 (t, b, j))
              (∑ _b : Bank c, ∑ _j : Position c, 0) :=
            CostAux.pi fun b => CostAux.pi fun j => CostAux.eval hc2 (t, b, j)
          exact CostAux.le h1 (by simp)
        have hord : Cost D2 (fun (x : S) (b : Bank c) (j : Position c) => sockets x.1 x.2 (t, b, j)) 0 := by
          have h1 : Cost D2 (fun (x : S) (b : Bank c) (j : Position c) => sockets x.1 x.2 (t, b, j))
              (∑ _b : Bank c, ∑ _j : Position c, 0) :=
            CostAux.pi fun b => CostAux.pi fun j => CostAux.eval hs2 (t, b, j)
          exact CostAux.le h1 (by simp)
        have hpg : Cost D2 (fun x : S => pageants x.1 x.2 k t) 0 :=
          CostAux.pair (CostAux.const D2 k) (CostAux.pair hscr hord)
        exact CostAux.le (CostAux.map hpg (GatesAux.enc_zero pageant_width)) (by omega)
    exact CostAux.le hpi (by simp)
  have hset := CostAux.bind hcont (CostAux.bind (CostAux.weaken hsock _) hset_all)
  have hcmd : Cost D0 (fun x : S => Scale.cmdEquiv c (compile x.1 x.2 k))
      (c.E / c.J ^ 8 + (3 * (c.E / c.J ^ 8) + 0) + (3 * (c.E / c.J ^ 8) + 0)) :=
    CostAux.pair hset (CostAux.pair hpatch hexp)
  refine CostAux.le hcmd ?_
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  rw [E_div_J_pow2 c 8 (by decide), E_div_J_pow2 c 7 (by decide)]
  calc _ ≤ 8 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 8 * c.dJ) := by omega
    _ = 2 ^ (3 + (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 8 * c.dJ)) := by rw [pow_add]; ring
    _ ≤ 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 7 * c.dJ) :=
        ScaleAux.two_pow_le_two_pow_iff (by omega)

namespace Safe

variable {c : Scale} {n : ℕ} {r : c.Roster n} {l : Layout c n} (h : Safe r l)
include h

lemma seat_inj : Function.Injective l.seat := by
  let a : c.Size := ⟨0, ScaleAux.maxInputs_pos c⟩
  have ac (j) : active r (j, a) := Nat.zero_le _
  intro i j e
  exact congrArg Prod.fst (h.spot (ac i) (ac j) (by simp [shifted, e]))

lemma filled (j : Fin n) :
    content r l (l.seat j) = some ((r.jobs j).size, (r.jobs j).key) :=
  scatter_eq _ (i := j) rfl (fun _ _ e => h.seat_inj (congrArg Prod.fst e))

lemma tick_reads {o : Occ c n} (ho : active r o) :
    sockets r l (shifted l o) = (jack r l o).2 := by
  simp only [sockets]
  rw [scatter_eq _ (i := o) (b := (jack r l o).2) (by rw [ite_eq_left ho])]
  · rfl
  · intro j u e
    split at e
    · exact h.spot ‹_› ho (congrArg Prod.fst e)
    · simp only [Prod.mk.injEq] at e; cases e.2

lemma tick_addr {o : Occ c n} (ho : active r o) :
    patch r l (l.seat o.1).1 (jack r l o).2 = ((r.jobs o.1).src o.2).2 := by
  simp only [patch]
  rw [scatter_eq _ (i := o) (b := ((r.jobs o.1).src o.2).2) (by rw [ite_eq_left ho]; rfl)]
  · rfl
  · intro j u e
    split at e
    · exact h.pin ‹_› ho (congrArg Prod.fst e)
    · simp only [Prod.mk.injEq] at e; cases e.2

lemma fits (k : Keypad c) (t : Tick c) (b : Bank c) : Script.fits ((pageants r l k t).script b) := by
  let cell (j : Position c) := content r l (t, b, j)
  let A := Σ j, Fin (itemSize (cell j))
  have aux (a : A) : ∃ o : Occ c n,
      l.seat o.1 = (t, b, a.1) ∧ o.2.val = a.2.val ∧ active r o := by
    have hlt := a.2.isLt
    generalize a.2.val = v at hlt ⊢
    cases e : cell a.1 with
    | none =>
      rw [e] at hlt; exact (Nat.not_lt_zero _ hlt).elim
    | some key =>
      obtain ⟨j, ej⟩ := scatter_has _ e
      have et : ((r.jobs j).size, (r.jobs j).key) = key :=
        Option.some.inj (congrArg Prod.snd ej)
      rw [e, ← et] at hlt
      have le : v ≤ (r.jobs j).size.val := Nat.le_of_lt_succ hlt
      exact ⟨(j, ⟨_, le.trans_lt (r.jobs j).size.isLt⟩), congrArg Prod.fst ej, rfl, le⟩
  choose o seat index ok using aux
  let f := fun a => (shifted l (o a)).2.2
  have inj : Function.Injective f := by
    intro a d e
    have eq : o a = o d :=
      h.spot (ok a) (ok d) (Prod.ext (by simp [shifted, seat])
        (Prod.ext (by simp [shifted, seat]) e))
    have : a.1 = d.1 := by simpa [seat] using congrArg (fun z => l.seat z.1) eq
    have eqi : a.2.val = d.2.val := by rw [← index, ← index, eq]
    rcases a with ⟨j, i⟩; rcases d with ⟨j', i'⟩
    change j = j' at this; subst j'
    rw [show i = i' from Fin.ext eqi]
  change (∑ j, itemSize (cell j)) ≤ bankLen c
  simpa [A] using Fintype.card_le_of_injective f inj

lemma input_eq (k : Keypad c) (x : c.Exterior) (u : c.Scratch) (j : Fin n) :
    let s := l.seat j
    input s.2.2 (r.jobs j).size ((pageants r l k s.1).reading
        ((compile r l k).socket x u s.1) s.2.1) = (r.jobs j).input x u := by
  dsimp only
  funext i z
  simp only [input, Scale.Job.input]
  split
  · have ac : active r (j, i) := ‹_›
    let o := (j, i)
    change Scale.fetch x u (sockets r l (shifted l o)).1
      (patch r l (l.seat o.1).1 (sockets r l (shifted l o))) z = _
    rw [h.tick_reads ac, h.tick_addr ac]; rfl
  · rfl

lemma eval_eq {d : c.Dictionary} {k : Keypad c} (hd : Keypad.Opens k d)
    {w : c.Worker} (hw : Presents w) (x : c.Exterior) :
    r.eval d x = (compile r l k).eval w x := by
  let page := pageants r l k
  let cmd := compile r l k
  unfold Scale.Roster.eval Scale.Cmd.eval
  refine congrArg (_ * ·) (sum_congr rfl (fun u _ => ?_))
  let vote (s : Seat c) : ℚ :=
    itemSign d ((page s.1).reading (cmd.socket x u s.1) s.2.1)
      s.2.2 (content r l s)
  refine Eq.trans (b := ∏ s, vote s) ?_ ?_
  · apply Fintype.prod_of_injective _ h.seat_inj
    · intro s hs
      have : content r l s = none := by
        cases e : content r l s with
        | none => rfl
        | some a =>
          obtain ⟨j, ej⟩ := scatter_has _ e
          exact (hs ⟨j, congrArg Prod.fst ej⟩).elim
      simp [vote, this, itemSign]
    · intro j
      simp only [vote, h.filled, itemSign, Option.elim_some, page, cmd, h.input_eq]
      rfl
  · rw [Fintype.prod_prod_type]
    refine prod_congr rfl (fun t _ => Eq.trans ?_ (hw (page t) d hd (h.fits k t) _).symm)
    rw [Fintype.prod_prod_type]
    exact prod_congr rfl fun b _ => by rw [Script.value, cast_sign_prod]; rfl

end Safe

/-! ### Pack (`Deploy/Pack.lean`) -/

abbrev Casting (c : Scale) (n : ℕ) := Fin n → Tick c

section PackDef
variable {c : Scale} {n : ℕ} (r : c.Roster n) (g : Casting c n)

def load (t : Tick c) (p : c.Page) :=
  ∑ j, if g j = t then (r.jobs j).uses p else 0

def Balanced : Prop := ∀ t p, load r g t p ≤ c.T

def spans (j : Fin n) : Tick c × Fin (c.maxInputs + 1) :=
  (g j, ⟨(r.jobs j).size.val + 1, Nat.succ_lt_succ (r.jobs j).size.isLt⟩)

def ports (o : Occ c n) : (Tick c × c.Page) × Fin 2 :=
  ((g o.1, ((r.jobs o.1).src o.2).1), if active r o then 1 else 0)

def home (c : Scale) (s : ℕ) : Bank c × Position c :=
  let b := s / c.maxInputs
  (if h : b < bankCount c then ⟨_, h⟩ else ⟨0, bankCount_pos c⟩,
    ⟨s % c.maxInputs,
     lt_trans (Nat.mod_lt _ (ScaleAux.maxInputs_pos c))
       (by unfold bankLen; have := ScaleAux.maxInputs_pos c; omega)⟩)

def slotOf (c : Scale) (s : ℕ) : Fin c.T :=
  if h : s < c.T then ⟨_, h⟩ else ⟨0, ScaleAux.T_pos c⟩

def pack : Prop × Layout c n :=
  let starts := offset (spans r g)
  let pins := offset (ports r g)
  ((∀ j, (starts j).val ≤ c.pageCount * c.T) ∧
     (∀ o, active r o → (pins o).val < c.T),
   ⟨fun j => (g j, home c (starts j).val), fun o => slotOf c (pins o).val⟩)

end PackDef

lemma starts_offset_gates {c : Scale} {n : ℕ} (hn : n ≤ c.taskCost) :
    Gates (fun q : c.Roster n × Casting c n => offset (spans q.1 q.2)) (2 * (c.E / c.J ^ 8)) := by
  let S := c.Roster n × Casting c n
  let D0 := Deck.own S
  have hr : Cost D0 (fun q : S => Scale.rosterEquiv c n q.1) 0 := CostAux.fst (CostAux.own S)
  have hjobs : Cost D0 (fun q : S => q.1.jobs) 0 := CostAux.fst hr
  have hg : Cost D0 (fun q : S => q.2) 0 := CostAux.snd (CostAux.own S)
  have hspans : Cost D0 (fun q : S => spans q.1 q.2)
      (∑ _j : Fin n, (2 ^ 8 * (1 + Nat.clog 2 c.maxInputs))) := by
    refine CostAux.pi fun j => ?_
    have hje : Cost D0 (fun q : S => Scale.jobEquiv c (q.1.jobs j)) 0 := CostAux.eval hjobs j
    have hsz : Cost D0 (fun q : S => (q.1.jobs j).size) 0 := CostAux.fst hje
    have hsucc := CostAux.succNat (CostAux.fin_val hsz)
    have hsp : span (fun q : S => (q.1.jobs j).size.val) ≤ Nat.clog 2 c.maxInputs :=
      span_le_of_lt (fun q => (q.1.jobs j).size.isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) _))
    have hfin := CostAux.fin (fun q => Nat.succ_lt_succ (q.1.jobs j).size.isLt) hsucc
    exact CostAux.le (CostAux.pair (CostAux.eval hg j) hfin) (by omega)
  have hstarts := CostAux.map hspans (offset_gates (ι := Fin n) (α := Tick c) (d := c.maxInputs + 1))
  refine CostAux.le hstarts ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.card_fin]
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hmi_log : Nat.clog 2 c.maxInputs = 128 * c.dp := by
    rw [ScaleAux.maxInputs_pow2 c, Nat.clog_pow 2 _ (by decide)]
  have hmi1_log : Nat.clog 2 (c.maxInputs + 1) ≤ 1 + 128 * c.dp := by
    apply ScaleAux.clog_le_of_le_pow
    rw [ScaleAux.maxInputs_pow2 c, pow_add, pow_one]
    have := pow_pos (by decide : 0 < 2) (128 * c.dp); omega
  have hT_log : Nat.clog 2 c.T = c.dT := by rw [c.T_eq, Nat.clog_pow 2 _ (by decide)]
  have hn_occ : n ≤ c.taskCost * c.maxInputs := hn.trans (Nat.le_mul_of_pos_right _ (ScaleAux.maxInputs_pos c))
  have hb1 : n * (2 ^ 8 * (1 + Nat.clog 2 c.maxInputs)) ≤ c.E / c.J ^ 8 :=
    task_small_term c hn_occ (by rw [hmi_log, ScaleAux.h_pow2 c]; have := Nat.lt_two_pow_self (n := 10000 * c.dp); omega)
  have hs1 : 2 ^ (shield 120) * sortCost n (width (Tick c) + Nat.clog 2 (c.maxInputs + 1)) ≤ c.E / c.J ^ 8 := by
    apply sortCost_task_le c
    · calc n ≤ c.taskCost := hn
        _ ≤ 2 * c.taskCost * c.maxInputs := by have := ScaleAux.maxInputs_pos c; nlinarith
    · rw [width_fin, hT_log]; omega
  omega

lemma ports_offset_gates {c : Scale} {n : ℕ} (hn : n ≤ c.taskCost) :
    Gates (fun q : c.Roster n × Casting c n => offset (ports q.1 q.2)) (2 * (c.E / c.J ^ 8)) := by
  let S := c.Roster n × Casting c n
  let D0 := Deck.own S
  have hr : Cost D0 (fun q : S => q.1) 0 := CostAux.fst (CostAux.own S)
  have hre : Cost D0 (fun q : S => Scale.rosterEquiv c n q.1) 0 := hr
  have hjobs : Cost D0 (fun q : S => q.1.jobs) 0 := CostAux.fst hre
  have hg : Cost D0 (fun q : S => q.2) 0 := CostAux.snd (CostAux.own S)
  have hports : Cost D0 (fun q : S => ports q.1 q.2)
      (∑ _o : Occ c n, (128 * (1 + Nat.clog 2 c.maxInputs) + 4 * width (Fin 2))) := by
    refine CostAux.pi fun o => ?_
    have hact := CostAux.map hr (active_occ_gates o)
    have hje : Cost D0 (fun q : S => Scale.jobEquiv c (q.1.jobs o.1)) 0 := CostAux.eval hjobs o.1
    have hpg := CostAux.fst (CostAux.eval (CostAux.snd (CostAux.snd hje)) o.2)
    have hbit := CostAux.itePin hact (CostAux.const D0 (1 : Fin 2)) (CostAux.const D0 (0 : Fin 2))
    exact CostAux.le (CostAux.pair (CostAux.pair (CostAux.eval hg o.1) hpg) hbit) (by omega)
  have hpins := CostAux.map hports (offset_gates (ι := Occ c n) (α := Tick c × c.Page) (d := 2))
  refine CostAux.le hpins ?_
  have hocc_c : Nat.card (Occ c n) = n * c.maxInputs := by simp [Occ, Nat.card_prod]
  have hocc_le : Nat.card (Occ c n) ≤ c.taskCost * c.maxInputs := by
    rw [hocc_c]; exact Nat.mul_le_mul_right _ hn
  have hocc_eq : Fintype.card (Occ c n) = Nat.card (Occ c n) := (Nat.card_eq_fintype_card).symm
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hocc_eq]
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hmi_log : Nat.clog 2 c.maxInputs = 128 * c.dp := by
    rw [ScaleAux.maxInputs_pow2 c, Nat.clog_pow 2 _ (by decide)]
  have hT_log : Nat.clog 2 c.T = c.dT := by rw [c.T_eq, Nat.clog_pow 2 _ (by decide)]
  have hw2 : width (Fin 2) = 1 := by rw [width_fin]; decide
  have hb2 : Nat.card (Occ c n) * (128 * (1 + Nat.clog 2 c.maxInputs) + 4 * width (Fin 2)) ≤ c.E / c.J ^ 8 :=
    task_small_term c hocc_le (by rw [hw2, hmi_log, ScaleAux.h_pow2 c]; have := Nat.lt_two_pow_self (n := 10000 * c.dp); omega)
  have hs2 : 2 ^ (shield 120) * sortCost (Nat.card (Occ c n))
      (width (Tick c × c.Page) + Nat.clog 2 2) ≤ c.E / c.J ^ 8 := by
    apply sortCost_task_le c
    · rw [mul_assoc]; omega
    · rw [width_prod, width_fin, width_fin, hT_log]
      have hp := clog_pageCount_le c
      have : Nat.clog 2 2 = 1 := by decide
      omega
  omega

lemma pack_post_gates {c : Scale} {n : ℕ} (hn : n ≤ c.taskCost) :
    Gates (fun w : (c.Roster n × Casting c n) ×
        (Fin n → Fin (Nat.card (Fin n) * (c.maxInputs + 1) + 1)) ×
        (Occ c n → Fin (Nat.card (Occ c n) * 2 + 1)) =>
      (((∀ j, (w.2.1 j).val ≤ c.pageCount * c.T) ∧
        (∀ o, active w.1.1 o → (w.2.2 o).val < c.T)),
       (⟨fun j => (w.1.2 j, home c (w.2.1 j).val), fun o => slotOf c (w.2.2 o).val⟩ : Layout c n)))
      (5 * (c.E / c.J ^ 8)) := by
  let M1 := Nat.card (Fin n) * (c.maxInputs + 1) + 1
  let M2 := Nat.card (Occ c n) * 2 + 1
  let S := (c.Roster n × Casting c n) × (Fin n → Fin M1) × (Occ c n → Fin M2)
  let D0 := Deck.own S
  have hr : Cost D0 (fun w : S => w.1.1) 0 := CostAux.fst (CostAux.fst (CostAux.own S))
  have hg : Cost D0 (fun w : S => w.1.2) 0 := CostAux.snd (CostAux.fst (CostAux.own S))
  have hst : Cost D0 (fun w : S => w.2.1) 0 := CostAux.fst (CostAux.snd (CostAux.own S))
  have hpn : Cost D0 (fun w : S => w.2.2) 0 := CostAux.snd (CostAux.snd (CostAux.own S))
  have hsp_st (j : Fin n) : span (fun w : S => (w.2.1 j).val) ≤ Nat.clog 2 M1 :=
    span_le_of_lt (fun w => (w.2.1 j).isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) M1))
  have hsp_pn (o : Occ c n) : span (fun w : S => (w.2.2 o).val) ≤ Nat.clog 2 M2 :=
    span_le_of_lt (fun w => (w.2.2 o).isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) M2))
  have hsp_pT : span (fun _ : S => c.pageCount * c.T) ≤ 1 + Nat.clog 2 (c.pageCount * c.T) :=
    span_le_of_lt (fun _ => by
      have := Nat.le_pow_clog (by decide : 1 < 2) (c.pageCount * c.T)
      rw [pow_add, pow_one]; have := pow_pos (by decide : 0 < 2) (Nat.clog 2 (c.pageCount * c.T)); omega)
  have hsp_T : span (fun _ : S => c.T) ≤ 1 + c.dT :=
    span_le_of_lt (fun _ => by rw [c.T_eq, pow_add, pow_one]; have := pow_pos (by decide : 0 < 2) c.dT; omega)
  have hsp_bc : span (fun _ : S => bankCount c) ≤ 1 + Nat.clog 2 (bankCount c) :=
    span_le_of_lt (fun _ => by
      have := Nat.le_pow_clog (by decide : 1 < 2) (bankCount c)
      rw [pow_add, pow_one]; have := pow_pos (by decide : 0 < 2) (Nat.clog 2 (bankCount c)); omega)
  have hcond1_pi : Cost D0 (fun (w : S) (j : Fin n) => (w.2.1 j).val ≤ c.pageCount * c.T)
      (∑ _j : Fin n, (32 * (1 + Nat.clog 2 M1 + Nat.clog 2 (c.pageCount * c.T)))) := by
    refine CostAux.pi fun j => ?_
    have hle := CostAux.leNat (CostAux.fin_val (CostAux.eval hst j)) (CostAux.const D0 (c.pageCount * c.T))
    have := hsp_st j
    exact CostAux.le hle (by omega)
  have hcond1 := CostAux.map hcond1_pi (GatesAux.allFin (ι := Fin n))
  have hcond2_pi : Cost D0 (fun (w : S) (o : Occ c n) => active w.1.1 o → (w.2.2 o).val < c.T)
      (∑ _o : Occ c n, (128 * (1 + Nat.clog 2 c.maxInputs) + 32 * (1 + Nat.clog 2 M2 + c.dT) + 1)) := by
    refine CostAux.pi fun o => ?_
    have hact := CostAux.map hr (active_occ_gates o)
    have hlt := CostAux.ltNat (CostAux.fin_val (CostAux.eval hpn o)) (CostAux.const D0 c.T)
    have himp := CostAux.map (CostAux.pair hact hlt) GatesAux.impProp
    have := hsp_pn o
    exact CostAux.le himp (by omega)
  have hcond2 := CostAux.map hcond2_pi (GatesAux.allFin (ι := Occ c n))
  have hcond := CostAux.map (CostAux.pair hcond1 hcond2) GatesAux.andProp
  have hlay1 : Cost D0 (fun (w : S) (j : Fin n) => (w.1.2 j, home c (w.2.1 j).val))
      (∑ _j : Fin n, (32 * (1 + Nat.clog 2 M1 + Nat.clog 2 (bankCount c)) + 4 * Nat.clog 2 (bankCount c))) := by
    refine CostAux.pi fun j => ?_
    have hsval : Cost D0 (fun w : S => (w.2.1 j).val) 0 := CostAux.fin_val (CostAux.eval hst j)
    have hdiv : Cost D0 (fun w : S => (w.2.1 j).val / c.maxInputs) 0 := by
      have h1 := CostAux.map hsval (GatesAux.divTwo (128 * c.dp))
      refine CostAux.congr (CostAux.le h1 (by omega)) (fun w => ?_)
      exact congrArg (fun d => (w.2.1 j).val / d) (ScaleAux.maxInputs_pow2 c).symm
    have hmod : Cost D0 (fun w : S => (w.2.1 j).val % c.maxInputs) 0 := by
      have h1 := CostAux.map hsval (GatesAux.modTwo (128 * c.dp))
      refine CostAux.congr (CostAux.le h1 (by omega)) (fun w => ?_)
      exact congrArg (fun d => (w.2.1 j).val % d) (ScaleAux.maxInputs_pow2 c).symm
    have hsp_div : span (fun w : S => (w.2.1 j).val / c.maxInputs) ≤ Nat.clog 2 M1 :=
      span_le_of_lt (fun w => (Nat.div_le_self _ _).trans_lt
        ((w.2.1 j).isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) M1)))
    have hlt := CostAux.ltNat hdiv (CostAux.const D0 (bankCount c))
    have hbank := CostAux.ditePin
      (fun (w : S) (h : (w.2.1 j).val / c.maxInputs < bankCount c) =>
        (⟨(w.2.1 j).val / c.maxInputs, h⟩ : Bank c))
      (fun (_ : S) _ => (⟨0, bankCount_pos c⟩ : Bank c))
      hlt
      (CostAux.fin (fun u => u.2) (CostAux.pull hdiv Subtype.val))
      (CostAux.const _ (⟨0, bankCount_pos c⟩ : Bank c))
    have hpos : Cost D0 (fun w : S => (⟨(w.2.1 j).val % c.maxInputs,
        lt_trans (Nat.mod_lt _ (ScaleAux.maxInputs_pos c))
          (by unfold bankLen; have := ScaleAux.maxInputs_pos c; omega)⟩ : Position c)) 0 :=
      CostAux.fin _ hmod
    have hwb : width (Bank c) = Nat.clog 2 (bankCount c) := width_fin
    exact CostAux.le (CostAux.pair (CostAux.eval hg j) (CostAux.pair hbank hpos))
      (by rw [hwb]; omega)
  have hlay2 : Cost D0 (fun (w : S) (o : Occ c n) => slotOf c (w.2.2 o).val)
      (∑ _o : Occ c n, (32 * (1 + Nat.clog 2 M2 + c.dT) + 4 * c.dT)) := by
    refine CostAux.pi fun o => ?_
    have hpval : Cost D0 (fun w : S => (w.2.2 o).val) 0 := CostAux.fin_val (CostAux.eval hpn o)
    have hlt := CostAux.ltNat hpval (CostAux.const D0 c.T)
    have hsl := CostAux.ditePin
      (fun (w : S) (h : (w.2.2 o).val < c.T) => (⟨(w.2.2 o).val, h⟩ : Fin c.T))
      (fun (_ : S) _ => (⟨0, ScaleAux.T_pos c⟩ : Fin c.T))
      hlt
      (CostAux.fin (fun u => u.2) (CostAux.pull hpval Subtype.val))
      (CostAux.const _ (⟨0, ScaleAux.T_pos c⟩ : Fin c.T))
    have hwT : width (Fin c.T) = c.dT := by rw [width_fin, c.T_eq, Nat.clog_pow 2 _ (by decide)]
    have := hsp_pn o
    exact CostAux.le hsl (by rw [hwT]; omega)
  have hlay : Cost D0 (fun w : S => (⟨fun j => (w.1.2 j, home c (w.2.1 j).val),
      fun o => slotOf c (w.2.2 o).val⟩ : Layout c n)) _ :=
    CostAux.pair hlay1 hlay2
  refine CostAux.le (CostAux.pair hcond hlay) ?_
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hocc_c : Nat.card (Occ c n) = n * c.maxInputs := by simp [Occ, Nat.card_prod]
  have hocc_le : Nat.card (Occ c n) ≤ c.taskCost * c.maxInputs := by
    rw [hocc_c]; exact Nat.mul_le_mul_right _ hn
  have hocc_eq : Fintype.card (Occ c n) = Nat.card (Occ c n) := (Nat.card_eq_fintype_card).symm
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.card_fin, hocc_eq]
  have hmi_log : Nat.clog 2 c.maxInputs = 128 * c.dp := by
    rw [ScaleAux.maxInputs_pow2 c, Nat.clog_pow 2 _ (by decide)]
  have hpT_log : Nat.clog 2 (c.pageCount * c.T) ≤ 3 * c.h := by
    apply ScaleAux.clog_le_of_le_pow
    rw [pageCount_mul_T c, P_div_q_pow2 c]
    have h2k : 2 * c.k ≤ 2 ^ c.S := by have := k_mul_le_s c 2 (by decide); rwa [c.s_eq] at this
    calc 2 * c.k * 2 ^ (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp))
        ≤ 2 ^ c.S * 2 ^ (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp)) := by gcongr
      _ = 2 ^ (c.S + (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp))) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (3 * c.h) := ScaleAux.two_pow_le_two_pow_iff (by omega)
  have hbc_log : Nat.clog 2 (bankCount c) ≤ 3 * c.h := by
    apply ScaleAux.clog_le_of_le_pow
    have h1 := seat_card_le c
    have h2 : bankCount c ≤ Nat.card (Seat c) := by
      simp only [Seat, Tick, Bank, Position, Nat.card_prod, Nat.card_fin]
      have : 1 ≤ c.T * bankLen c := Nat.mul_pos (ScaleAux.T_pos c) (bankLen_pos c)
      calc bankCount c = bankCount c * 1 := (mul_one _).symm
        _ ≤ bankCount c * (c.T * bankLen c) := Nat.mul_le_mul_left _ this
        _ = c.T * (bankCount c * bankLen c) := by ring
    exact h2.trans (h1.trans (by rw [taskCost_pow2 c]; exact ScaleAux.two_pow_le_two_pow_iff (by omega)))
  have hM1_log : Nat.clog 2 M1 ≤ 2 * c.h := by
    apply ScaleAux.clog_le_of_le_pow
    have hm1 : c.maxInputs + 1 ≤ 2 * c.maxInputs := by have := ScaleAux.maxInputs_pos c; omega
    have h1 : 1 ≤ c.taskCost * c.maxInputs := Nat.mul_pos (by rw [taskCost_pow2 c]; exact pow_pos (by decide) _)
      (ScaleAux.maxInputs_pos c)
    have h2 : c.taskCost * (2 * c.maxInputs) = 2 * (c.taskCost * c.maxInputs) := by ring
    calc M1 = n * (c.maxInputs + 1) + 1 := by simp [M1]
      _ ≤ c.taskCost * (2 * c.maxInputs) + 1 := by gcongr
      _ ≤ 4 * (c.taskCost * c.maxInputs) := by omega
      _ = 2 ^ (2 + (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 9 * c.dJ) + 128 * c.dp) := by
          rw [taskCost_pow2 c, ScaleAux.maxInputs_pow2 c, pow_add, pow_add]; ring
      _ ≤ 2 ^ (2 * c.h) := ScaleAux.two_pow_le_two_pow_iff (by omega)
  have hM2_log : Nat.clog 2 M2 ≤ 2 * c.h := by
    apply ScaleAux.clog_le_of_le_pow
    have h1 : 1 ≤ c.taskCost * c.maxInputs := Nat.mul_pos (by rw [taskCost_pow2 c]; exact pow_pos (by decide) _)
      (ScaleAux.maxInputs_pos c)
    calc M2 = Nat.card (Occ c n) * 2 + 1 := rfl
      _ ≤ c.taskCost * c.maxInputs * 2 + 1 := by gcongr
      _ ≤ 4 * (c.taskCost * c.maxInputs) := by omega
      _ = 2 ^ (2 + (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 9 * c.dJ) + 128 * c.dp) := by
          rw [taskCost_pow2 c, ScaleAux.maxInputs_pow2 c, pow_add, pow_add]; ring
      _ ≤ 2 ^ (2 * c.h) := ScaleAux.two_pow_le_two_pow_iff (by omega)
  have hn_occ : n ≤ c.taskCost * c.maxInputs := hn.trans (Nat.le_mul_of_pos_right _ (ScaleAux.maxInputs_pos c))
  have hb3 : n * (32 * (1 + Nat.clog 2 M1 + Nat.clog 2 (c.pageCount * c.T))) + n ≤ c.E / c.J ^ 8 := by
    have : n * (32 * (1 + Nat.clog 2 M1 + Nat.clog 2 (c.pageCount * c.T))) + n =
        n * (32 * (1 + Nat.clog 2 M1 + Nat.clog 2 (c.pageCount * c.T)) + 1) := by ring
    rw [this]; exact task_small_term c hn_occ (by omega)
  have hb4 : Nat.card (Occ c n) * (128 * (1 + Nat.clog 2 c.maxInputs) + 32 * (1 + Nat.clog 2 M2 + c.dT) + 1) +
      Nat.card (Occ c n) ≤ c.E / c.J ^ 8 := by
    have : Nat.card (Occ c n) * (128 * (1 + Nat.clog 2 c.maxInputs) + 32 * (1 + Nat.clog 2 M2 + c.dT) + 1) +
        Nat.card (Occ c n) =
        Nat.card (Occ c n) * (128 * (1 + Nat.clog 2 c.maxInputs) + 32 * (1 + Nat.clog 2 M2 + c.dT) + 2) := by ring
    rw [this]
    have hdp_le_h : 128 * c.dp ≤ c.h := by
      rw [ScaleAux.h_pow2 c]; have := Nat.lt_two_pow_self (n := 10000 * c.dp); omega
    exact task_small_term c hocc_le (by rw [hmi_log]; omega)
  have hb5 : n * (32 * (1 + Nat.clog 2 M1 + Nat.clog 2 (bankCount c)) + 4 * Nat.clog 2 (bankCount c)) ≤ c.E / c.J ^ 8 :=
    task_small_term c hn_occ (by omega)
  have hb6 : Nat.card (Occ c n) * (32 * (1 + Nat.clog 2 M2 + c.dT) + 4 * c.dT) ≤ c.E / c.J ^ 8 :=
    task_small_term c hocc_le (by omega)
  have h1le : 1 ≤ c.E / c.J ^ 8 := by rw [E_div_J_pow2 c 8 (by decide)]; exact pow_pos (by decide : 0 < 2) _
  omega

lemma pack_gates {c : Scale} {n : ℕ} (hn : n ≤ c.taskCost) :
    Gates (fun q : c.Roster n × Casting c n => pack q.1 q.2)
      (c.E / c.J ^ 7) := by
  let S := c.Roster n × Casting c n
  let D0 := Deck.own S
  have hstarts : Cost D0 (fun q : S => offset (spans q.1 q.2)) (2 * (c.E / c.J ^ 8)) :=
    starts_offset_gates hn
  have hpins : Cost D0 (fun q : S => offset (ports q.1 q.2)) (2 * (c.E / c.J ^ 8)) :=
    ports_offset_gates hn
  have htot := CostAux.map (CostAux.pair (CostAux.own S) (CostAux.pair hstarts hpins))
    (pack_post_gates hn)
  refine CostAux.le htot ?_
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  rw [E_div_J_pow2 c 8 (by decide), E_div_J_pow2 c 7 (by decide)]
  have h16 : 9 ≤ 2 ^ 4 := by decide
  calc _ ≤ 9 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 8 * c.dJ) := by omega
    _ ≤ 2 ^ 4 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 8 * c.dJ) := Nat.mul_le_mul_right _ h16
    _ = 2 ^ (4 + (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 8 * c.dJ)) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 7 * c.dJ) :=
        ScaleAux.two_pow_le_two_pow_iff (by omega)

lemma pack_safe {c : Scale} {n : ℕ} (r : c.Roster n) (g : Casting c n) (h : (pack r g).1) :
    Safe r (pack r g).2 := by
  let l := (pack r g).2
  constructor
  · let s := offset (spans r g)
    have where_eq (o : Occ c n) :
        c.maxInputs * (shifted l o).2.1.val + (shifted l o).2.2.val = (s o.1).val + o.2.val := by
      let a := (s o.1).val
      have hb : a / c.maxInputs < bankCount c :=
        Nat.lt_succ_of_le (Nat.div_le_div_right (h.1 o.1))
      have hm : a % c.maxInputs + o.2.val < bankLen c := by
        unfold bankLen; rw [two_mul]
        exact Nat.add_lt_add (Nat.mod_lt _ (ScaleAux.maxInputs_pos c)) o.2.isLt
      change c.maxInputs * (home c a).1.val + (move (home c a).2 o.2).val = a + _
      simp only [home, move, dite_eq_left hb, dite_eq_left hm, ← Nat.add_assoc, Nat.div_add_mod]
    intro o p ao ap e
    have ei := offset_inj (spans r g) (i := o.1) (j := p.1)
      (by have q := congrArg Prod.fst e; exact q) (k := o.2.val) (l := p.2.val)
      (Nat.lt_succ_of_le ao) (Nat.lt_succ_of_le ap)
    have hi : (s o.1).val + o.2.val = (s p.1).val + p.2.val := by
      rw [← where_eq, ← where_eq]
      change shifted l o = shifted l p at e
      rw [e]
    exact Prod.ext (ei hi).1 (Fin.ext (ei hi).2)
  · intro o p ao ap e
    refine (offset_inj (ports r g) (k := 0) (l := 0) ?_ ?_ ?_ ?_).1
    · exact Prod.ext (by have q := congrArg Prod.fst e; exact q) (congrArg (fun x => x.2.1) e)
    · simp [ports, ao]
    · simp [ports, ap]
    · have k := congrArg (fun z => z.2.2.val) e
      change (slotOf c _).val = (slotOf c _).val at k
      simpa only [slotOf, dite_eq_left (h.2 _ ao), dite_eq_left (h.2 _ ap), Nat.add_zero] using k

lemma sum_uses {c : Scale} (j : c.Job) : (∑ p, j.uses p) = j.size.val + 1 := by
  unfold Scale.Job.uses
  rw [sum_comm]
  simp only [ite_and]
  simp
  rw [show ({x | x ≤ j.size} : Finset c.Size) = Iic j.size by ext; simp, Fin.card_Iic]

lemma pack_ok {c : Scale} {n : ℕ} (r : c.Roster n) (g : Casting c n) (b : Balanced r g) :
    (pack r g).1 := by
  constructor
  · intro j
    refine (Nat.le_add_right ..).trans ((offset_end (spans r g) j).trans ?_)
    have agg : (∑ p, load r g (g j) p) ≤ c.pageCount * c.T := by
      simpa using (sum_le_sum (s := univ) fun p _ => b (g j) p)
    unfold load at agg
    rw [sum_comm] at agg
    have hagg : (∑ x, if g x = g j then (r.jobs x).size.val + 1 else 0) ≤ c.pageCount * c.T := by
      simpa [sum_uses] using agg
    refine le_trans ?_ hagg
    apply Finset.sum_le_sum; intro x _; by_cases hgx : g x = g j <;> simp [spans, hgx]
  · intro o ao
    have ep := offset_end (ports r g) o
    let t := g o.1
    let p := ((r.jobs o.1).src o.2).1
    refine lt_of_lt_of_le ?_ (b t p)
    refine lt_of_lt_of_le ?_ (ep.trans ?_)
    · exact Nat.lt_add_of_pos_right (by simp [ports, ao])
    · rw [Fintype.sum_prod_type]
      unfold load
      apply sum_le_sum
      intro j _
      simp only [ports, Prod.mk.injEq]
      change (∑ i, if g j = t ∧ ((r.jobs j).src i).1 = p then
        (if active r (j, i) then (1 : Fin 2) else 0).val else 0) ≤ _
      split
      · apply sum_le_sum
        intro i _; clear ep ao b; unfold active; dsimp only
        split_ifs <;> simp_all
      · rename_i h; simp [h]

end Theater
end ScaleDeploy
end Conjectures.Bsd.FlatsIndstepDeployApiV1
