import Mathlib
import Conjectures.Bsd.FlatsIndstepDeployApiV1.M07SortBatch

/-!
Scale hierarchy bounds, padded bit encoding `enc`/`dec`, and `LoadTag` verification.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/HeckeWeil/Flats/Deploy/{Code,LoadTag}.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.FlatsIndstepDeployApiV1

open Conjectures.Bsd.ShaFlatsIndstepV1
open scoped Classical
open Finset

/-! ## Scale hierarchy helpers -/

namespace ScaleAux

lemma scaleGap_eq : scaleGap = 1000000000000000000 := by
  unfold scaleGap; exact shield_eq _

lemma M_ge (c : Scale) : 10 ^ 18 ≤ c.M := by
  have := c.M_lower; rw [scaleGap_eq] at this; omega

lemma R0_ge (c : Scale) : 10 ^ 18 * c.M ≤ c.R0 := by
  have := c.R0_lower; rw [scaleGap_eq] at this; omega

lemma R_ge (c : Scale) : 10 ^ 18 * c.R0 ≤ c.R := by
  have := c.R_lower; rw [scaleGap_eq] at this; omega

lemma dS_ge (c : Scale) : 10 ^ 18 * c.R ≤ c.dS := by
  have := c.dS_lower; rw [scaleGap_eq] at this; omega

lemma S_ge (c : Scale) : 10 ^ 18 * c.dS ≤ c.S := by
  have := c.S_lower; rw [scaleGap_eq] at this; omega

lemma dp_ge (c : Scale) : 10 ^ 18 * c.S ≤ c.dp := by
  have := c.dp_lower; rw [scaleGap_eq] at this; omega

lemma dJ_ge (c : Scale) : 10 ^ 18 * c.dp ≤ c.dJ := by
  have := c.dJ_lower; rw [scaleGap_eq] at this; omega

lemma dT_ge (c : Scale) : 10 ^ 18 * c.dJ ≤ c.dT := by
  have := c.dT_lower; rw [scaleGap_eq] at this; omega

lemma h_ge (c : Scale) : 10 ^ 18 * c.dT ≤ c.h := by
  have := c.h_lower; rw [scaleGap_eq] at this; omega

lemma h_pow2 (c : Scale) : c.h = 2 ^ (10000 * c.dp) := by
  rw [c.h_eq, c.p_eq, shield_eq, ← pow_mul, mul_comm]

lemma q_pow2 (c : Scale) : c.q = 2 ^ (c.dH - 20 * c.dp) := by
  have hle : 20 * c.dp ≤ c.dH := by
    have := c.dH_eq; have := dJ_ge c; omega
  rw [c.q_eq, c.H_eq, c.p_eq, ← pow_mul, mul_comm c.dp 20]
  exact Nat.pow_div hle (by decide)

lemma P_pow2 (c : Scale) : c.P = 2 ^ (c.h + 10000 * c.dp - 4 * c.S) := by
  have hle : 4 * c.S ≤ c.h + 10000 * c.dp := by
    have := dp_ge c; omega
  have hnum : 2 ^ c.h * c.h = 2 ^ (c.h + 10000 * c.dp) := by
    calc 2 ^ c.h * c.h = 2 ^ c.h * 2 ^ (10000 * c.dp) := by rw [h_pow2 c]
      _ = 2 ^ (c.h + 10000 * c.dp) := (pow_add 2 _ _).symm
  rw [c.P_eq, hnum, c.s_eq, ← pow_mul, mul_comm c.S 4]
  exact Nat.pow_div hle (by decide)

lemma E_pow2 (c : Scale) : c.E = 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S)) := by
  rw [c.E_eq, c.T_eq, P_pow2 c, ← pow_add]

lemma r_pos (c : Scale) : 0 < c.r := by rw [c.r_eq]; exact pow_pos (by decide) _
lemma s_pos (c : Scale) : 0 < c.s := by rw [c.s_eq]; exact pow_pos (by decide) _
lemma p_pos (c : Scale) : 0 < c.p := by rw [c.p_eq]; exact pow_pos (by decide) _
lemma J_pos (c : Scale) : 0 < c.J := by rw [c.J_eq]; exact pow_pos (by decide) _
lemma H_pos (c : Scale) : 0 < c.H := by rw [c.H_eq]; exact pow_pos (by decide) _
lemma T_pos (c : Scale) : 0 < c.T := by rw [c.T_eq]; exact pow_pos (by decide) _
lemma h_pos (c : Scale) : 0 < c.h := by rw [h_pow2 c]; exact pow_pos (by decide) _
lemma q_pos (c : Scale) : 0 < c.q := by rw [q_pow2 c]; exact pow_pos (by decide) _
lemma P_pos (c : Scale) : 0 < c.P := by rw [P_pow2 c]; exact pow_pos (by decide) _
lemma E_pos (c : Scale) : 0 < c.E := by rw [E_pow2 c]; exact pow_pos (by decide) _

lemma h_dvd_q (c : Scale) : c.h ∣ c.q := by
  rw [h_pow2 c, q_pow2 c]
  apply pow_dvd_pow 2
  have := c.dH_eq; have := dJ_ge c; omega

lemma q_div_h_mul (c : Scale) : c.q / c.h * c.h = c.q :=
  Nat.div_mul_cancel (h_dvd_q c)

lemma q_div_h_pos (c : Scale) : 0 < c.q / c.h :=
  Nat.div_pos (Nat.le_of_dvd (q_pos c) (h_dvd_q c)) (h_pos c)

lemma s_dvd_h (c : Scale) : c.s ∣ c.h := by
  rw [c.s_eq, h_pow2 c]
  apply pow_dvd_pow 2
  have := dp_ge c; omega

lemma h_div_s_pos (c : Scale) : 0 < c.h / c.s :=
  Nat.div_pos (Nat.le_of_dvd (h_pos c) (s_dvd_h c)) (s_pos c)

lemma q_mul_T_dvd_P (c : Scale) : c.q * c.T ∣ c.P := by
  rw [q_pow2 c, c.T_eq, P_pow2 c, ← pow_add]
  apply pow_dvd_pow 2
  have h1 := c.dH_eq
  have h2 := dT_ge c
  have h3 := h_ge c
  have h4 := dp_ge c
  omega

lemma pageCount_pos (c : Scale) : 0 < c.pageCount := by
  unfold Scale.pageCount
  rw [Nat.div_div_eq_div_mul]
  have hd : 0 < c.P / (c.q * c.T) :=
    Nat.div_pos (Nat.le_of_dvd (P_pos c) (q_mul_T_dvd_P c)) (Nat.mul_pos (q_pos c) (T_pos c))
  have hk := c.k_lower
  positivity

lemma maxInputs_pow2 (c : Scale) : c.maxInputs = 2 ^ (128 * c.dp) := by
  unfold Scale.maxInputs
  rw [c.p_eq, shield_eq, ← pow_mul, mul_comm]

lemma maxInputs_pos (c : Scale) : 0 < c.maxInputs := by
  rw [maxInputs_pow2 c]; exact pow_pos (by decide) _

lemma extFill_pos (c : Scale) : 0 < c.extFill := by
  unfold Scale.extFill
  rw [c.T_eq, c.r_eq, shield_eq, ← pow_mul, ← pow_mul]
  have h1 : 1000 * c.R < 2 * c.dT := by
    have := M_ge c; have := R0_ge c; have := R_ge c
    have := dS_ge c; have := S_ge c; have := dp_ge c; have := dJ_ge c; have := dT_ge c; omega
  have hlt : 2 ^ (c.R * 1000) < 2 ^ (c.dT * 2) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have hdiv : 2 ^ (c.dT * 2) / 2 ^ (c.R * 1000) < 2 ^ (c.dT * 2) := by
    have hgt1 : 1 < 2 ^ (c.R * 1000) := by
      have : 0 < c.R * 1000 := by have := M_ge c; have := R0_ge c; have := R_ge c; omega
      exact Nat.one_lt_two_pow (by omega)
    exact Nat.div_lt_self (pow_pos (by decide) _) hgt1
  omega

lemma addr_pos (c : Scale) : 0 < c.extFill + c.innerFill :=
  Nat.add_pos_left (extFill_pos c) _

lemma two_pow_le_two_pow_iff {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

lemma clog_le_of_le_pow {x a : ℕ} (h : x ≤ 2 ^ a) : Nat.clog 2 x ≤ a :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h

lemma J_pow_dvd_P (c : Scale) (m : ℕ) (hm : m ≤ 20) : c.J ^ m ∣ c.P := by
  rw [c.J_eq, P_pow2 c, ← pow_mul]
  apply pow_dvd_pow 2
  have hmul : c.dJ * m ≤ c.dJ * 20 := Nat.mul_le_mul_left c.dJ hm
  have := dT_ge c; have := h_ge c; have := dp_ge c; omega

lemma J_pow_dvd_E (c : Scale) (m : ℕ) (hm : m ≤ 20) : c.J ^ m ∣ c.E := by
  rw [c.E_eq]; exact dvd_mul_of_dvd_right (J_pow_dvd_P c m hm) _

lemma k_le_S (c : Scale) : c.k ≤ c.S := by
  have := c.k_upper; have := R0_ge c; have := R_ge c; have := dS_ge c; have := S_ge c; omega

lemma k_le_s (c : Scale) : c.k ≤ c.s := by
  have h1 := k_le_S c
  rw [c.s_eq]
  exact h1.trans (Nat.lt_two_pow_self.le)

lemma P_le_two_pow_h_mul_h (c : Scale) : c.P ≤ 2 ^ c.h * c.h := by
  rw [c.P_eq]; exact Nat.div_le_self _ _

lemma two_pow_h_le_P (c : Scale) : 2 ^ c.h ≤ c.P := by
  rw [P_pow2 c]
  apply two_pow_le_two_pow_iff
  have := dp_ge c; omega

end ScaleAux

/-! ## Padded bit encoding (`Deploy/Code.lean`) -/

section Code
variable {n : ℕ} {α : Type} [Bus α] [Finite (Bus.Pin α)] (h : width α ≤ n)

def enc (_h : width α ≤ n) (a : α) : Bits n := fun i =>
  if hi : i.val < width α then Bus.send a ((Finite.equivFin (Bus.Pin α)).symm ⟨i.val, hi⟩)
  else false

def dec (u : Bits n) : Option α :=
  let b : Bus.Pin α → Bool := fun q => u ((Finite.equivFin (Bus.Pin α) q).castLE h)
  let z := decode? α b
  if hz : z.isSome then
    if enc h (z.get hz) = u then z else none
  else none

@[simp] theorem dec_enc (a : α) : dec h (enc h a) = some a := by
  have g : decode? α (fun q => enc h a ((Finite.equivFin (Bus.Pin α) q).castLE h)) =
      some a := (decode_eq ..).mpr <| by
        funext p
        let j := Finite.equivFin (Bus.Pin α) p
        have hp : (j.castLE h).val < width α := j.isLt
        unfold enc
        erw [dite_eq_left hp]
        change Bus.send a ((Finite.equivFin (Bus.Pin α)).symm j) = Bus.send a p
        exact congrArg (Bus.send a) (Equiv.symm_apply_apply _ _)
  simp [dec, g]

theorem dec_eq {u : Bits n} {a : α} : dec h u = some a ↔ u = enc h a := by
  refine ⟨?_, fun e => e ▸ dec_enc ..⟩
  simp only [dec]; generalize decode? α _ = z
  cases z <;> simp
  rintro e rfl; exact e.symm

theorem enc_injective : Function.Injective (enc h) :=
  fun _ _ e => Option.some.inj (by simpa using congrArg (dec h) e)

theorem GatesAux.enc_zero : Gates (enc h) 0 := by
  unfold enc
  have hpi : Cost (.own α) (fun a (i : Fin n) =>
      if hi : i.val < width α then Bus.send a ((Finite.equivFin (Bus.Pin α)).symm ⟨i.val, hi⟩)
      else false) (∑ _i : Fin n, 0) := by
    refine CostAux.pi fun i => ?_
    by_cases hi : i.val < width α
    · simp only [hi, ↓reduceDIte]
      exact CostAux.eval (CostAux.send_wire (CostAux.own α)) _
    · simp only [hi, ↓reduceDIte]
      exact CostAux.const (.own α) false
  exact CostAux.le hpi (by simp)

theorem GatesAux.dec_bound [Ready α] :
    Gates (dec h) (2 ^ 24 * (1 + n)) := by
  unfold dec
  let D0 := Deck.own (Bits n)
  let bf : Bits n → Bus.Pin α → Bool := fun u q => u ((Finite.equivFin (Bus.Pin α) q).castLE h)
  have hbf : Cost D0 bf 0 := by
    have h1 := CostAux.pi' (D := D0) bf (fun _ => 0)
      (fun q => CostAux.eval (CostAux.own (Bits n)) ((Finite.equivFin (Bus.Pin α) q).castLE h))
    rwa [tally_zero] at h1
  let zf : Bits n → Option α := fun u => decode? α (bf u)
  have hzf : Cost D0 zf (2048 * (1 + width α)) :=
    CostAux.le (CostAux.map hbf GatesAux.decode) (by omega)
  let D1 := deckAdd D0 zf
  have hz1 : Cost D1 zf 0 := CostAux.last D0 zf
  have hu1 : Cost D1 (fun u : Bits n => u) 0 := CostAux.weaken (CostAux.own (Bits n)) zf
  have hisSome : Cost D1 (fun u : Bits n => (zf u).isSome = true) 0 :=
    CostAux.map (CostAux.map hz1 GatesAux.isSome) GatesAux.true_eq
  have hbranch : Cost (deckPull D1 (@Subtype.val (Bits n) (fun u => (zf u).isSome = true)))
      (fun t : {u : Bits n // (zf u).isSome = true} =>
        if enc h ((zf t.1).get t.2) = t.1 then zf t.1 else none)
      (2 * n + 4 * (width α + 1)) := by
    let D2 := deckPull D1 (@Subtype.val (Bits n) (fun u => (zf u).isSome = true))
    have hz2 : Cost D2 (fun t : {u : Bits n // (zf u).isSome = true} => zf t.1) 0 :=
      CostAux.pull hz1 Subtype.val
    have hu2 : Cost D2 (fun t : {u : Bits n // (zf u).isSome = true} => t.1) 0 :=
      CostAux.pull hu1 Subtype.val
    have hget : Cost D2 (fun t : {u : Bits n // (zf u).isSome = true} => (zf t.1).get t.2) 0 :=
      CostAux.get (fun t => t.2) hz2
    have henc : Cost D2 (fun t : {u : Bits n // (zf u).isSome = true} => enc h ((zf t.1).get t.2)) 0 :=
      CostAux.map hget (GatesAux.enc_zero h)
    have heq : Cost D2 (fun t : {u : Bits n // (zf u).isSome = true} =>
        enc h ((zf t.1).get t.2) = t.1) (2 * n) := by
      have h1 := CostAux.map (CostAux.pair henc hu2) (GatesAux.eq_pin (α := Bits n))
      rw [width_fun, width_bool, Nat.card_fin, mul_one] at h1
      exact CostAux.le h1 (by omega)
    have hite := CostAux.itePin heq hz2 (CostAux.const D2 (none : Option α))
    rw [width_option] at hite
    exact CostAux.le hite (by omega)
  have hdite := CostAux.ditePin
    (fun (u : Bits n) (hz : (zf u).isSome = true) =>
      if enc h ((zf u).get hz) = u then zf u else none)
    (fun _ _ => (none : Option α))
    hisSome hbranch (CostAux.const _ none)
  have htot := CostAux.bind hzf hdite
  rw [width_option] at htot
  exact CostAux.le htot (by omega)

theorem sum_dec {M : Type*} [AddCommMonoid M] [Fintype α] (f : Option α → M)
    (zero : f none = 0) :
    ∑ u, f (dec h u) = ∑ a, f (some a) := by
  symm
  apply Fintype.sum_of_injective _ (enc_injective h)
  · intro u hu
    cases e : dec h u with
    | none => exact zero
    | some a => exact False.elim (hu ⟨a, ((dec_eq h).mp e).symm⟩)
  · simp

end Code

/-! ## Permutation-tag batched lookup (`Deploy/LoadTag.lean`) -/

namespace LoadTag

variable {α ι κ : Type} {n w : ℕ}

abbrev Log (ι α : Type) (n : ℕ) := Fin n → ι × α

variable [Bus ι] [Bus α] [Finite (Bus.Pin ι)] [Finite (Bus.Pin α)]

def Agrees (u : Log ι α n) : Prop :=
  ∀ i j, (u i).1 = (u j).1 → (u i).2 = (u j).2

def key (u : Log ι α n) (i : Fin n) := serial (u i).1

def ordered (a b : (ι × α) × Fin n) : Prop :=
  serial a.1.1 ≤ serial b.1.1 ∧
    (serial a.1.1 = serial b.1.1 → a.1.2 = b.1.2 ∧ a.2 < b.2)

omit [Bus α] [Finite (Bus.Pin α)] in
lemma ordered_trans {a b d : (ι × α) × Fin n} (h₁ : ordered a b) (h₂ : ordered b d) :
    ordered a d := by
  refine ⟨h₁.1.trans h₂.1, fun h => ?_⟩
  obtain ⟨e, i⟩ := h₁.2 (h₁.1.antisymm (h₂.1.trans_eq h.symm))
  obtain ⟨f, j⟩ := h₂.2 (h₂.1.antisymm (h.symm.trans_le h₁.1))
  exact ⟨e.trans f, i.trans j⟩

omit [Bus α] [Finite (Bus.Pin α)] in
lemma ordered_iff (u : Log ι α n) (σ : Equiv.Perm (Fin n)) :
    (∀ i j, i < j → ordered (u (σ i), σ i) (u (σ j), σ j)) ↔
      Agrees u ∧ σ = Tuple.sort (key u) := by
  rw [Tuple.eq_sort_iff]
  constructor
  · intro h
    refine ⟨?_, monotone_iff_forall_lt.mpr (fun i j he => (h i j he).1),
      fun i j hle e => ?_⟩
    · intro i j
      obtain ⟨i, rfl⟩ := σ.surjective i
      obtain ⟨j, rfl⟩ := σ.surjective j
      intro e
      rcases lt_trichotomy i j with lt | rfl | gt
      · exact ((h _ _ lt).2 (congrArg serial e)).1
      · rfl
      · exact ((h _ _ gt).2 (congrArg serial e.symm)).1.symm
    · rcases hle.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact ((h i j hlt).2 e).2.le
  · rintro ⟨a, m, t⟩ i j hij
    refine ⟨m hij.le, fun e => ⟨a _ _ (serial_injective e), ?_⟩⟩
    exact lt_of_le_of_ne (t hij.le e) (σ.injective.ne hij.ne)

lemma call_ext {p q : Call n w} (h1 : p.dst = q.dst) (h2 : p.src = q.src) (h3 : p.tgt = q.tgt) :
    p = q := by
  cases p; cases q; cases h1; cases h2; cases h3; rfl

variable (hw : width ((ι × α) × Fin n) ≤ w)

def call (u : Log ι α n) (σ : Equiv.Perm (Fin n)) : Call n w :=
  ⟨σ.symm, fun i => enc hw (u i, i), fun i => enc hw (u (σ i), σ i)⟩

lemma valid_call (u : Log ι α n) (σ : Equiv.Perm (Fin n)) : (call hw u σ).Valid :=
  ⟨σ.symm.bijective, by simp [call]⟩

def increasing (x : Fin n → (ι × α) × Fin n) : Prop :=
  ∀ i j, i < j → ordered (x i) (x j)

def test (u : Log ι α n) (p : Call n w) : Prop :=
  let xs := fun i => (dec hw (p.tgt i)).getD (u i, i)
  p.src = (fun i => enc hw (u i, i)) ∧
    increasing xs

lemma test_call (u : Log ι α n) (σ : Equiv.Perm (Fin n)) :
    test hw u (call hw u σ) ↔ Agrees u ∧ σ = Tuple.sort (key u) := by
  simp [test, call, increasing, ordered_iff]

lemma test_iff (u : Log ι α n) (p : Call n w) :
    test hw u p ∧ p.Valid ↔ Agrees u ∧ p = call hw u (Tuple.sort (key u)) := by
  constructor
  · rintro ⟨h, hp⟩
    let σ := (Equiv.ofBijective _ hp.1).symm
    have e : p = call hw u σ := by
      refine call_ext rfl h.1 ?_
      funext i
      obtain ⟨j, rfl⟩ := hp.1.2 i
      rw [hp.2, h.1]
      change _ = enc hw (u (σ (σ.symm j)), σ (σ.symm j))
      rw [σ.apply_symm_apply]
    rw [e, test_call] at h
    exact ⟨h.1, e.trans (by rw [h.2])⟩
  · rintro ⟨a, rfl⟩
    exact ⟨(test_call ..).mpr ⟨a, rfl⟩, valid_call ..⟩

lemma ordered_gates :
    Gates (fun p : ((ι × α) × Fin n) × ((ι × α) × Fin n) => ordered p.1 p.2)
      (2 ^ 12 * (1 + width ((ι × α) × Fin n))) := by
  let S := ((ι × α) × Fin n) × ((ι × α) × Fin n)
  let D0 := Deck.own S
  have ha : Cost D0 (fun p : S => p.1) 0 := CostAux.fst (CostAux.own S)
  have hb : Cost D0 (fun p : S => p.2) 0 := CostAux.snd (CostAux.own S)
  have hsa : Cost D0 (fun p : S => serial p.1.1.1) 0 :=
    CostAux.map (CostAux.fst (CostAux.fst ha)) GatesAux.serial_wire
  have hsb : Cost D0 (fun p : S => serial p.2.1.1) 0 :=
    CostAux.map (CostAux.fst (CostAux.fst hb)) GatesAux.serial_wire
  have hle : Cost D0 (fun p : S => serial p.1.1.1 ≤ serial p.2.1.1) (128 * (1 + width ι)) := by
    have h1 := CostAux.map (CostAux.pair hsa hsb) (GatesAux.fin_le (n := 2 ^ width ι))
    rw [Nat.clog_pow 2 (width ι) (by decide)] at h1
    exact CostAux.le h1 (by omega)
  have heq : Cost D0 (fun p : S => serial p.1.1.1 = serial p.2.1.1) (2 * width ι) := by
    have h1 := CostAux.map (CostAux.pair hsa hsb) (GatesAux.eq_pin (α := Fin (2 ^ width ι)))
    rw [width_fin, Nat.clog_pow 2 (width ι) (by decide)] at h1
    exact CostAux.le h1 (by omega)
  have hveq : Cost D0 (fun p : S => p.1.1.2 = p.2.1.2) (2 * width α) :=
    CostAux.le (CostAux.map (CostAux.pair (CostAux.snd (CostAux.fst ha)) (CostAux.snd (CostAux.fst hb)))
      GatesAux.eq_pin) (by omega)
  have hilt : Cost D0 (fun p : S => p.1.2 < p.2.2) (128 * (1 + Nat.clog 2 n)) :=
    CostAux.le (CostAux.map (CostAux.pair (CostAux.snd ha) (CostAux.snd hb)) GatesAux.fin_lt) (by omega)
  have hand := CostAux.map (CostAux.pair hveq hilt) GatesAux.andProp
  have himp := CostAux.map (CostAux.pair heq hand) GatesAux.impProp
  have htot := CostAux.map (CostAux.pair hle himp) GatesAux.andProp
  refine CostAux.le htot ?_
  simp only [width_prod, width_fin]
  omega

lemma increasing_gates :
    Gates (increasing (α := α) (ι := ι) (n := n))
      (2 ^ 24 * n * (1 + width ((ι × α) × Fin n))) := by
  let S := Fin n → (ι × α) × Fin n
  let D0 := Deck.own S
  have hpi : Cost D0
      (fun (x : S) (j : Fin n) =>
        let i : Fin n := ⟨j.val - 1, by omega⟩; i ≥ j ∨ ordered (x i) (x j))
      (∑ _j : Fin n, (2 ^ 12 * (1 + width ((ι × α) × Fin n)) + 1)) := by
    refine CostAux.pi fun j => ?_
    let i : Fin n := ⟨j.val - 1, by omega⟩
    have hge : Cost D0 (fun _ : S => i ≥ j) 0 := CostAux.const D0 _
    have hord : Cost D0 (fun x : S => ordered (x i) (x j))
        (2 ^ 12 * (1 + width ((ι × α) × Fin n))) := by
      have h1 := CostAux.map (CostAux.pair (CostAux.eval (CostAux.own S) i) (CostAux.eval (CostAux.own S) j))
        ordered_gates
      exact CostAux.le h1 (by omega)
    have h2 := CostAux.map (CostAux.pair hge hord) GatesAux.orProp
    exact CostAux.le h2 (by omega)
  have hall := CostAux.map hpi (GatesAux.allFin (ι := Fin n))
  have hbound :
      (∑ _j : Fin n, (2 ^ 12 * (1 + width ((ι × α) × Fin n)) + 1)) + Nat.card (Fin n) ≤
      2 ^ 24 * n * (1 + width ((ι × α) × Fin n)) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.card_fin]
    have h1 : 2 ^ 12 * (1 + width ((ι × α) × Fin n)) + 1 + 1 ≤
        2 ^ 24 * (1 + width ((ι × α) × Fin n)) := by omega
    calc n * (2 ^ 12 * (1 + width ((ι × α) × Fin n)) + 1) + n
        = n * (2 ^ 12 * (1 + width ((ι × α) × Fin n)) + 1 + 1) := by ring
      _ ≤ n * (2 ^ 24 * (1 + width ((ι × α) × Fin n))) := Nat.mul_le_mul_left n h1
      _ = 2 ^ 24 * n * (1 + width ((ι × α) × Fin n)) := by ring
  refine CostAux.congr (CostAux.le hall hbound) ?_
  intro x
  dsimp only
  apply propext
  constructor
  · intro h i j lt
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      let k : Fin n := ⟨j.val - 1, by omega⟩
      have kj : k < j := by simp [k, Fin.lt_def]; omega
      have ik : i ≤ k := by simp [k, Fin.le_def]; omega
      have b := (h j).resolve_left kj.not_ge
      rcases ik.lt_or_eq with e | e
      · exact ordered_trans (ih k kj e) b
      · exact e.symm ▸ b
  · exact fun h _ => or_iff_not_imp_left.mpr (fun e => h _ _ (not_le.mp e))

lemma call_src_gates : Gates (fun p : Call n w => p.src) 0 := by
  have heq : Cost (.own (Call n w)) (fun p : Call n w => callEquiv n w p) 0 :=
    CostAux.own (Call n w)
  exact CostAux.fst (CostAux.snd heq)

lemma call_tgt_gates : Gates (fun p : Call n w => p.tgt) 0 := by
  have heq : Cost (.own (Call n w)) (fun p : Call n w => callEquiv n w p) 0 :=
    CostAux.own (Call n w)
  exact CostAux.snd (CostAux.snd heq)

lemma test_gates [Ready ι] [Ready α] :
    Gates (fun p : Log ι α n × Call n w => test hw p.1 p.2)
      (2 ^ (shield 50) * (1 + n) * (1 + w)) := by
  unfold test
  let S := Log ι α n × Call n w
  let D0 := Deck.own S
  have hu : Cost D0 (fun p : S => p.1) 0 := CostAux.fst (CostAux.own S)
  have hp : Cost D0 (fun p : S => p.2) 0 := CostAux.snd (CostAux.own S)
  have hsrc : Cost D0 (fun p : S => p.2.src) 0 := CostAux.map hp call_src_gates
  have htgt : Cost D0 (fun p : S => p.2.tgt) 0 := CostAux.map hp call_tgt_gates
  have henc_all : Cost D0 (fun p : S => fun i : Fin n => enc hw (p.1 i, i)) 0 := by
    have hpi : Cost D0 (fun p : S => fun i : Fin n => enc hw (p.1 i, i)) (∑ _i : Fin n, 0) :=
      CostAux.pi fun i =>
        CostAux.map (CostAux.pair (CostAux.eval hu i) (CostAux.const D0 i)) (GatesAux.enc_zero hw)
    simpa using hpi
  have heq_src : Cost D0 (fun p : S => p.2.src = fun i => enc hw (p.1 i, i)) (2 * (n * w)) := by
    have h1 := CostAux.map (CostAux.pair hsrc henc_all) (GatesAux.eq_pin (α := Fin n → Bits w))
    rw [width_fun, width_fun, width_bool, Nat.card_fin, Nat.card_fin, mul_one] at h1
    exact CostAux.le h1 (by omega)
  have hxs : Cost D0 (fun p : S => fun i : Fin n => (dec hw (p.2.tgt i)).getD (p.1 i, i))
      (∑ _i : Fin n, (2 ^ 24 * (1 + w) + 4 * width ((ι × α) × Fin n))) := by
    refine CostAux.pi fun i => ?_
    have hdec := CostAux.map (CostAux.eval htgt i) (GatesAux.dec_bound hw)
    have hdef : Cost D0 (fun p : S => (p.1 i, i)) 0 :=
      CostAux.pair (CostAux.eval hu i) (CostAux.const D0 i)
    have hgd := CostAux.map (CostAux.pair hdec hdef) (GatesAux.getD (α := (ι × α) × Fin n))
    exact CostAux.le hgd (by omega)
  have hinc := CostAux.map hxs (increasing_gates (α := α) (ι := ι) (n := n))
  have htot := CostAux.map (CostAux.pair heq_src hinc) GatesAux.andProp
  refine CostAux.le htot ?_
  rw [shield_eq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h1 : 2 * w + (2 ^ 24 * (1 + w) + 4 * w) + 2 ^ 24 * (1 + w) + 1 ≤
      2 ^ 50 * (1 + w) := by omega
  have h2 : 2 * (n * w) + (n * (2 ^ 24 * (1 + w) + 4 * width ((ι × α) × Fin n)) +
      2 ^ 24 * n * (1 + width ((ι × α) × Fin n))) + 1 ≤
      (1 + n) * (2 ^ 50 * (1 + w)) := by
    have ha : n * (2 ^ 24 * (1 + w) + 4 * width ((ι × α) × Fin n)) ≤
        n * (2 ^ 24 * (1 + w) + 4 * w) := Nat.mul_le_mul_left n (by omega)
    have hb : 2 ^ 24 * n * (1 + width ((ι × α) × Fin n)) ≤ 2 ^ 24 * n * (1 + w) :=
      Nat.mul_le_mul_left _ (by omega)
    have hc : 2 * (n * w) + (n * (2 ^ 24 * (1 + w) + 4 * w) + 2 ^ 24 * n * (1 + w)) + 1 ≤
        (1 + n) * (2 * w + (2 ^ 24 * (1 + w) + 4 * w) + 2 ^ 24 * (1 + w) + 1) := by
      have : n * (2 * w + (2 ^ 24 * (1 + w) + 4 * w) + 2 ^ 24 * (1 + w) + 1) =
          2 * (n * w) + n * (2 ^ 24 * (1 + w) + 4 * w) + 2 ^ 24 * n * (1 + w) + n := by ring
      nlinarith
    exact (by omega : _ ≤ _).trans (hc.trans (Nat.mul_le_mul_left (1 + n) h1))
  calc _ ≤ (1 + n) * (2 ^ 50 * (1 + w)) := h2
    _ = 2 ^ 50 * (1 + n) * (1 + w) := by ring

variable [Finite ι] [Finite κ] [Nonempty ι] (hn : Nat.card ι + Nat.card κ ≤ n)

def records (data : ι → α) (keys : κ → ι) (values : κ → α) : Log ι α n :=
  let e := (Finite.equivFin ι).symm
  let f := (Finite.equivFin κ).symm
  let u := Fin.append (fun j => (e j, data (e j)))
    (fun j => (keys (f j), values (f j)))
  let z : ι := Classical.ofNonempty
  fun j => if hj : j.val < Nat.card ι + Nat.card κ then u ⟨j.val, hj⟩ else (z, data z)

omit [Finite (Bus.Pin ι)] [Finite (Bus.Pin α)] in
lemma records_zero :
    Gates (fun p : (ι → α) × (κ → ι) × (κ → α) =>
      records (n := n) p.1 p.2.1 p.2.2) 0 := by
  unfold records
  let S := (ι → α) × (κ → ι) × (κ → α)
  let D0 := Deck.own S
  let e := (Finite.equivFin ι).symm
  let f := (Finite.equivFin κ).symm
  let z : ι := Classical.ofNonempty
  have h1 : Cost D0 (fun p : S => fun j => (e j, p.1 (e j))) 0 := by
    have hpi : Cost D0 (fun p : S => fun j => (e j, p.1 (e j))) (∑ _j : Fin (Nat.card ι), 0) :=
      CostAux.pi fun j =>
        CostAux.pair (CostAux.const D0 (e j)) (CostAux.eval (CostAux.fst (CostAux.own S)) (e j))
    simpa using hpi
  have h2 : Cost D0 (fun p : S => fun j => (p.2.1 (f j), p.2.2 (f j))) 0 := by
    have hpi : Cost D0 (fun p : S => fun j => (p.2.1 (f j), p.2.2 (f j))) (∑ _j : Fin (Nat.card κ), 0) :=
      CostAux.pi fun j =>
        CostAux.pair
          (CostAux.eval (CostAux.fst (CostAux.snd (CostAux.own S))) (f j))
          (CostAux.eval (CostAux.snd (CostAux.snd (CostAux.own S))) (f j))
    simpa using hpi
  have hu : Cost D0 (fun p : S => Fin.append (fun j => (e j, p.1 (e j)))
      (fun j => (p.2.1 (f j), p.2.2 (f j)))) 0 :=
    CostAux.map (CostAux.pair h1 h2) GatesAux.append_fin
  have hpi : Cost D0 (fun p : S => fun j : Fin n =>
      if hj : j.val < Nat.card ι + Nat.card κ then
        Fin.append (fun j => (e j, p.1 (e j))) (fun j => (p.2.1 (f j), p.2.2 (f j))) ⟨j.val, hj⟩
      else (z, p.1 z)) (∑ _j : Fin n, 0) := by
    refine CostAux.pi fun j => ?_
    by_cases hj : j.val < Nat.card ι + Nat.card κ
    · simp only [hj, ↓reduceDIte]
      exact CostAux.eval hu ⟨j.val, hj⟩
    · simp only [hj, ↓reduceDIte]
      exact CostAux.pair (CostAux.const D0 z) (CostAux.eval (CostAux.fst (CostAux.own S)) z)
  exact CostAux.le hpi (by simp)

omit [Bus ι] [Bus α] [Finite (Bus.Pin ι)] [Finite (Bus.Pin α)] in
include hn in
lemma agrees_records (data : ι → α) (keys : κ → ι) (values : κ → α) :
    Agrees (records (n := n) data keys values) ↔ values = data ∘ keys := by
  constructor
  · intro h
    funext i
    let j := ((Finite.equivFin κ) i).natAdd (Nat.card ι)
    let l := ((Finite.equivFin ι) (keys i)).castAdd (Nat.card κ)
    specialize h (j.castLE hn) (l.castLE hn)
    simp only [records, Fin.val_castLE, dite_eq_left j.isLt, dite_eq_left l.isLt, Fin.eta] at h
    simpa [j, l] using h
  · rintro rfl
    let v := records (n := n) data keys (data ∘ keys)
    have e (i : Fin n) : (v i).2 = data (v i).1 := by
      unfold v; simp only [records]
      split
      · generalize (⟨_, _⟩ : Fin _) = j
        induction j using Fin.addCases <;> simp
      · rfl
    intro i j h
    exact (e i).trans ((congrArg data h).trans (e j).symm)

def verify (data : ι → α) (keys : κ → ι) (values : κ → α) (p : Call n w) : Prop :=
  test hw (records data keys values) p

def witness (data : ι → α) (keys : κ → ι) (values : κ → α) : Call n w :=
  let u : Log ι α n := records data keys values
  call hw u (Tuple.sort (key u))

include hn in
lemma verify_iff (data : ι → α) (keys : κ → ι) (values : κ → α) (p : Call n w) :
    verify hw data keys values p ∧ p.Valid ↔
      values = data ∘ keys ∧ p = witness hw data keys values := by
  rw [verify, test_iff, agrees_records hn]; rfl

end LoadTag

end Conjectures.Bsd.FlatsIndstepDeployApiV1
