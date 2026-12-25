import Mathlib
import Conjectures.Bsd.ClosureShaFlatsIndstepV1
import Conjectures.Bsd.FlatsIndstepSpeedRadixV1.Step

/-!
Arity-reduction radix factorization for Tag calls (`Speed.RadixAPI`).
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
OAI/NumberTheory/HeckeWeil/Flats/Speed/Radix/*.lean.
-/

noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Radix

open scoped Classical BigOperators Conjectures.Bsd.ShaFlatsIndstepV1.RadixWire
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Speed
open Conjectures.Bsd.ShaFlatsIndstepV1.RadixWire

private def cost (k n w : ℕ) : ℕ := 2 ^ (shield 2000000 * (1 + k)) * n * w

private def Reduced (n b w k count : ℕ) : Prop :=
  ∃ (p : Bank) (V : Call n w × p.α → Prop × (Fin count → Call b (4 * w)))
      (witness : Call n w → p.α),
    width p.α ≤ cost k n w ∧
    Gates V (cost k n w) ∧
    ∀ c u, ((V (c, u)).1 ∧ ∀ i, ((V (c, u)).2 i).Valid) ↔ u = witness c ∧ c.Valid

variable {t b B m n w k count : ℕ}

private def widen (c : Call b w) : Call b (4 * w) :=
  ⟨c.dst, fun i => pad _ (c.src i), fun i => pad _ (c.tgt i)⟩

private lemma widen_gates (b w : ℕ) : Gates (widen (b := b) (w := w)) 0 := by
  have hown : Cost (.own (Call b w)) (fun c : Call b w => (c.dst, c.src, c.tgt)) 0 :=
    Cost.own (Call b w)
  have hdst : Cost (.own (Call b w)) (fun c : Call b w => c.dst) 0 := hown.fst
  have hsrc : Cost (.own (Call b w)) (fun c : Call b w => fun i => pad (4 * w) (c.src i)) 0 :=
    Cost.piZero (fun i => (hown.snd.fst.eval i).map (pad_gates (4 * w) (Bits w)))
  have htgt : Cost (.own (Call b w)) (fun c : Call b w => fun i => pad (4 * w) (c.tgt i)) 0 :=
    Cost.piZero (fun i => (hown.snd.snd.eval i).map (pad_gates (4 * w) (Bits w)))
  exact (hdst.pair (hsrc.pair htgt)).le (by omega)

private lemma base : Reduced b b w 0 1 := by
  have g : Gates (fun p : Call b w × Unit => (True, fun _ : Fin 1 => widen p.1)) (cost 0 b w) :=
    ((Cost.const _ True).pair (Cost.piZero (fun _ : Fin 1 =>
      ((Cost.own (Call b w × Unit)).fst.map (widen_gates b w))))).le (Nat.zero_le _)
  refine ⟨{ α := Unit }, (fun p => (True, fun _ => widen p.1)), fun _ => (), ?_, g, ?_⟩
  · change width Unit ≤ _
    rw [width_unit]; exact Nat.zero_le _
  · rintro c ⟨⟩
    simp only [Call.Valid, widen, true_and, forall_const]
    have hw : width (Bits w) ≤ 4 * w := by rw [width_bits]; omega
    simp only [(pad_inj (W := 4 * w) (α := Bits w) hw).eq_iff]

private def flatten {α : Type} (x : Fin n → Fin m → α) : Fin (n * m) → α :=
  fun i => x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

private lemma flatten_all {α : Type} {P : α → Prop} (x : Fin n → Fin m → α) :
    (∀ i, P (flatten x i)) ↔ ∀ j l, P (x j l) :=
  finProdFinEquiv.symm.forall_congr_left.trans (by simp [flatten])

private lemma flatten_gates {α : Type} [Bus α] (n m : ℕ) :
    Gates (fun x : Fin n → Fin m → α => flatten x) 0 :=
  Cost.piZero (fun i => ((Cost.own _).eval (finProdFinEquiv.symm i).1).eval (finProdFinEquiv.symm i).2)

set_option synthInstance.maxSize 512 in
private lemma step (f : Frame t b B m n) (ht : 256 ≤ t) (hb : b = t ^ 128)
    (hB : 0 < B) (hn : n = B * b) (hm : n = t * m) (hw : Nat.clog 2 n ≤ w)
    (h : Reduced m b w k count) :
    Reduced n b w (k + 1) (B + B + t * count) := by
  obtain ⟨p, V, wit, wide, gates, ok⟩ := h
  let W := Frame.Witness B b n w × (Fin t → p.α)
  let V' (q : Call n w × W) : Prop × (Fin (B + B + t * count) → Call b (4 * w)) :=
    let first := f.run q.1 q.2.1
    let more := fun i => V (first.2.2 i, q.2.2 i)
    (first.1 ∧ (∀ i, (more i).1),
      concat first.2.1 (flatten (fun i => (more i).2)))
  have hb_le_n : b ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_left b hB
  have ht_le_b : t ≤ b := by rw [hb]; exact le_self_pow₀ (by omega) (by omega)
  have ht_le_n : t ≤ n := ht_le_b.trans hb_le_n
  have hclog_pos : 1 ≤ Nat.clog 2 n := by
    have := Nat.clog_mono_right 2 (show 2 ≤ n by omega)
    have h2 : Nat.clog 2 2 = 1 := by decide
    omega
  have hw_pos : 1 ≤ w := le_trans hclog_pos hw
  have hclog_b : Nat.clog 2 b ≤ w := (Nat.clog_mono_right 2 hb_le_n).trans hw
  have hpow_step : 2 ^ shield 1002000 + 2 ^ (shield 2000000 * (1 + k)) + 2 ≤
      2 ^ (shield 2000000 * (1 + (k + 1))) := by
    have h1 : 2 ^ (shield 2000000 * (1 + (k + 1))) =
        2 ^ shield (2000000 * (1 + (k + 1))) := by rw [shield_eq, shield_eq]
    have h0 : 2 ^ (shield 2000000 * (1 + k)) =
        2 ^ shield (2000000 * (1 + k)) := by rw [shield_eq, shield_eq]
    rw [h1, h0]
    have ha : 2 ^ shield 1002000 ≤ 2 ^ shield (2000000 * (1 + k)) :=
      pow_shield_le (by nlinarith)
    have hb2 : 2 ≤ 2 ^ shield (2000000 * (1 + k)) :=
      le_pow_shield 1 (by norm_num) (by nlinarith)
    have hmul : 4 * 2 ^ shield (2000000 * (1 + k)) ≤ 2 ^ shield (2000000 * (1 + (k + 1))) :=
      mul_pow_shield_le (d := 2) (by norm_num) (by nlinarith)
    generalize 2 ^ shield 1002000 = a at ha ⊢
    generalize 2 ^ shield (2000000 * (1 + k)) = b' at ha hb2 hmul ⊢
    generalize 2 ^ shield (2000000 * (1 + (k + 1))) = c' at hmul ⊢
    omega
  have g : Gates V' (cost (k + 1) n w) := by
    let Q := Call n w × W
    have hfirst : Cost (.own Q) (fun q => f.run q.1 q.2.1) (2 ^ shield 1002000 * n * w) :=
      (((Cost.own Q).fst.pair (Cost.own Q).snd.fst).map (f.run_gates ht hb hB hn hm hw)).le
        (Nat.le_of_eq (zero_add _))
    have hbody : Cost (.own Q) V'
        (2 ^ shield 1002000 * n * w + (t * cost k m w + (t + 1))) := by
      apply hfirst.bind
      let D1 := (Deck.own Q).add (fun q => f.run q.1 q.2.1)
      have hq1 : Cost D1 (id : Q → Q) 0 := (Cost.own Q).weaken _
      have hf1 : Cost D1 (fun q => f.run q.1 q.2.1) 0 := Cost.last _ _
      have hmore : Cost D1 (fun q => fun i : Fin t => V ((f.run q.1 q.2.1).2.2 i, q.2.2 i))
          (t * cost k m w) := by
        simpa [Nat.card_fin] using Cost.piConst (ι := Fin t) (fun i =>
          (((hf1.snd.snd.eval i).pair (hq1.snd.snd.eval i)).map gates).le
            (Nat.le_of_eq (zero_add _)))
      apply hmore.bind
      let D2 := D1.add (fun q => fun i : Fin t => V ((f.run q.1 q.2.1).2.2 i, q.2.2 i))
      have hf2 : Cost D2 (fun q => f.run q.1 q.2.1) 0 := hf1.weaken _
      have hm2 : Cost D2 (fun q => fun i : Fin t => V ((f.run q.1 q.2.1).2.2 i, q.2.2 i)) 0 :=
        Cost.last _ _
      have hall : Cost D2 (fun q => ∀ i : Fin t, (V ((f.run q.1 q.2.1).2.2 i, q.2.2 i)).1) t := by
        simpa [Nat.card_fin] using (Cost.piZero (fun i => (hm2.eval i).fst)).map
          (Gates.allFin (ι := Fin t))
      have hbool : Cost D2
          (fun q => (f.run q.1 q.2.1).1 ∧ ∀ i : Fin t, (V ((f.run q.1 q.2.1).2.2 i, q.2.2 i)).1)
          (t + 1) :=
        (hf2.fst.andProp hall).le (by omega)
      have hflat : Cost D2
          (fun q => flatten (fun i : Fin t => (V ((f.run q.1 q.2.1).2.2 i, q.2.2 i)).2)) 0 :=
        ((Cost.piZero (fun i => (hm2.eval i).snd)).map (flatten_gates t count)).le (by omega)
      have hcat : Cost D2
          (fun q => concat (f.run q.1 q.2.1).2.1
            (flatten (fun i : Fin t => (V ((f.run q.1 q.2.1).2.2 i, q.2.2 i)).2))) 0 :=
        ((hf2.snd.fst.pair hflat).map concat_gates).le (by omega)
      exact (hbool.pair hcat).le (by omega)
    refine hbody.le ?_
    unfold cost at hbody ⊢
    have htm : t * (2 ^ (shield 2000000 * (1 + k)) * m * w) =
        2 ^ (shield 2000000 * (1 + k)) * n * w := by
      rw [hm]; ring
    have ht1 : t + 1 ≤ 2 * (n * w) := by
      have hnw : 1 ≤ n * w := Nat.mul_pos (by omega) hw_pos
      have : t ≤ n * w := ht_le_n.trans (Nat.le_mul_of_pos_right n hw_pos)
      omega
    have hmul := Nat.mul_le_mul_right (n * w) hpow_step
    rw [htm]
    generalize 2 ^ shield 1002000 = s1 at hmul ⊢
    generalize 2 ^ (shield 2000000 * (1 + k)) = s2 at hmul ⊢
    generalize 2 ^ (shield 2000000 * (1 + (k + 1))) = s3 at hmul ⊢
    nlinarith
  have wide' : width W ≤ cost (k + 1) n w := by
    dsimp only [W, Frame.Witness, Rows, Slots, Rec]
    simp only [width_prod, width_fun, Nat.card_prod, Nat.card_fin, width_fin, width_bool, mul_one]
    rw [← hn]
    have htab : n * (Nat.clog 2 n + w) + B * (b * Nat.clog 2 b) ≤ 3 * (n * w) := by
      have hBb : B * (b * Nat.clog 2 b) = n * Nat.clog 2 b := by rw [← mul_assoc, ← hn]
      rw [hBb]
      nlinarith
    have ht_wide : t * width p.α ≤ 2 ^ (shield 2000000 * (1 + k)) * n * w := by
      have h1 := Nat.mul_le_mul_left t wide
      unfold cost at h1
      have h2 : t * (2 ^ (shield 2000000 * (1 + k)) * m * w) =
          2 ^ (shield 2000000 * (1 + k)) * n * w := by
        rw [hm]; ring
      exact h1.trans_eq h2
    unfold cost
    have h6 : 6 ≤ 2 ^ shield 1002000 := le_pow_shield 3 (by norm_num) (by omega)
    have hmul := Nat.mul_le_mul_right (n * w) hpow_step
    generalize 2 ^ shield 1002000 = s1 at h6 hmul ⊢
    generalize 2 ^ (shield 2000000 * (1 + k)) = s2 at ht_wide hmul ⊢
    generalize 2 ^ (shield 2000000 * (1 + (k + 1))) = s3 at hmul ⊢
    have h6nw : 6 * (n * w) ≤ s1 * (n * w) := Nat.mul_le_mul_right (n * w) h6
    have hs2 : s2 * n * w = s2 * (n * w) := by ring
    have hs3 : s3 * n * w = s3 * (n * w) := by ring
    rw [hs2] at ht_wide
    rw [hs3]
    rw [add_mul, add_mul] at hmul
    omega
  let wit' (c : Call n w) : W :=
    (f.witness c, fun i => wit ((f.run c (f.witness c)).2.2 i))
  have check (c : Call n w) (u : W) :
      ((V' (c, u)).1 ∧ ∀ i, ((V' (c, u)).2 i).Valid) ↔ u = wit' c ∧ c.Valid := by
    simp only [V', concat_all, flatten_all]
    constructor
    · obtain ⟨u1, y⟩ := u
      rintro ⟨⟨a, b⟩, c1, c2⟩
      have child := fun i => (ok _ _).mp ⟨b i, c2 i⟩
      obtain ⟨rfl, v⟩ := (f.run_verify hw _ _).mp ⟨a, c1, fun i => (child i).2⟩
      exact ⟨Prod.ext rfl (funext (fun i => (child i).1)), v⟩
    · rintro ⟨rfl, v⟩
      obtain ⟨a, c1, ch⟩ := (f.run_verify hw _ _).mpr ⟨rfl, v⟩
      have more := fun i => (ok _ _).mpr ⟨rfl, ch i⟩
      exact ⟨⟨a, fun i => (more i).1⟩, c1, fun i => (more i).2⟩
  exact ⟨{ α := W }, V', wit', wide', g, check⟩

private lemma routes (t b : ℕ) (ht : 256 ≤ t) (bt : Binary t) (hb : b = t ^ 128)
    (k : ℕ) {n : ℕ} (hn : n = t ^ k * b) (hw : Nat.clog 2 n ≤ w) :
    Reduced n b w k ((2 * k + 1) * t ^ k) := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, one_mul] at hn
    rw [hn]; simpa using (base (b := b) (w := w))
  | succ k ih =>
    let B := t ^ k * t
    let m := t ^ k * b
    have tk : 0 < t ^ k := pow_pos (by omega) k
    have hB : 0 < B := Nat.mul_pos tk (by omega)
    have nb : n = B * b := by rw [hn, pow_succ]
    have pb : b = t * t ^ 127 := by rw [hb, show (128 : ℕ) = 127 + 1 by rfl, pow_succ']
    have nm : n = t * m := by
      rw [hn, pow_succ]; dsimp [m]; ring
    have ms : m = B * t ^ 127 := by
      dsimp [m, B]; rw [pb]; ring
    have bm : Binary m := (bt.pow k).mul (hb.symm ▸ bt.pow 128)
    obtain ⟨f⟩ := frame ht hb pb hB ms bm nm
    have mn : m ≤ n := by rw [nm]; exact Nat.le_mul_of_pos_left m (by omega)
    have hwm : Nat.clog 2 m ≤ w := (Nat.clog_mono_right 2 mn).trans hw
    have r := step f ht hb hB nb nm hw (ih (n := m) rfl hwm)
    rwa [show B + B + t * ((2 * k + 1) * t ^ k) = (2 * (k + 1) + 1) * t ^ (k + 1) by
      dsimp [B]; rw [pow_succ]; ring] at r

private lemma flag_value (v : Prop) (X : Fin count → Call b w) :
    (((if v then (1 : SignType) else 0) : SignType) : ℚ) * (∏ i, (X i).eval) =
      (if v ∧ ∀ i, (X i).Valid then (1 : ℚ) else 0) := by
  by_cases h : v
  · by_cases g : ∀ i, (X i).Valid
    · simp [h, g, Call.eval]
    obtain ⟨i, hi⟩ := not_forall.mp g
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Call.eval, hi])]
    simp [g]
  · simp [h]

private lemma realise {target : ℕ} (hle : count ≤ target) (h : Reduced n b w k count) :
    ∃ (p : Bank)
      (f : Call n w × p.α → SignType × (Fin target → Call b (4 * w))),
      width p.α ≤ cost k n w ∧
      Gates f (256 * (1 + cost k n w)) ∧
      ∀ x, ∑ u, ((f (x, u)).1 : ℚ) * ∏ i, ((f (x, u)).2 i).eval = x.eval := by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨p, V, wit, wide, gates, ok⟩ := h
  refine ⟨p, (fun q =>
    let v := V q
    (if v.1 then 1 else 0, concat v.2 (fun _ => Call.idle _ _))), wide, ?_, fun c => ?_⟩
  · have h1 : Cost (.own (Call n w × p.α))
        (fun q => (if (V q).1 then (1 : SignType) else 0,
          concat (V q).2 (fun _ : Fin z => Call.idle b (4 * w))))
        (cost k n w + 0) := by
      apply gates.bind
      have hv : Cost ((Deck.own (Call n w × p.α)).add V) V 0 := Cost.last _ _
      have hs : Cost ((Deck.own (Call n w × p.α)).add V)
          (fun q => if (V q).1 then (1 : SignType) else 0) 0 :=
        hv.fst.map Gates.iteSign
      have hc : Cost ((Deck.own (Call n w × p.α)).add V)
          (fun q => concat (V q).2 (fun _ : Fin z => Call.idle b (4 * w))) 0 :=
        ((hv.snd.pair (Cost.const _ _)).map concat_gates).le (by omega)
      exact (hs.pair hc).le (by omega)
    exact h1.le (by generalize cost k n w = C; omega)
  · dsimp only
    have hterm : ∀ u : p.α,
        (((if (V (c, u)).1 then (1 : SignType) else 0) : SignType) : ℚ) *
          (∏ i : Fin (count + z), (concat (V (c, u)).2 (fun _ => Call.idle b (4 * w)) i).eval) =
        (if u = wit c ∧ c.Valid then (1 : ℚ) else 0) := by
      intro u
      rw [flag_value]
      simp only [concat_all, Call.valid_idle, implies_true, and_true, ok]
    refine (Finset.sum_congr rfl fun u _ => hterm u).trans ?_
    by_cases hc : c.Valid <;> simp [hc, Call.eval]

theorem radixAPI_proof : RadixAPI where
  radix := by
    intro g d D n b w Dlarge _ dBin Dd g_eq n_eq b_eq _ wg _
    have Dpos : 1 ≤ D := le_trans (Nat.one_le_pow _ _ (by decide)) Dlarge
    have d1024 : 1024 ≤ d :=
      le_trans (le_pow_shield 10 (by norm_num) (by omega)) (Dlarge.trans Dd)
    let e := d / 128
    let t := 2 ^ e
    have ht : 256 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ e)
    have hb : b = t ^ 128 := by
      have h128 : Binary 128 := Or.inr ⟨7, by norm_num⟩
      have hdvd : 128 ∣ d := Binary.dvd h128 dBin (by decide) (by omega)
      have de : e * 128 = d := Nat.div_mul_cancel hdvd
      rw [b_eq, ← de, pow_mul]
    let k := 128 * (D - 1)
    have atpow : t ^ k = b ^ (D - 1) := by
      calc t ^ k = t ^ (128 * (D - 1)) := rfl
        _ = (t ^ 128) ^ (D - 1) := pow_mul t 128 (D - 1)
        _ = b ^ (D - 1) := by rw [hb]
    have hn : n = t ^ k * b := by
      rw [atpow, ← pow_succ, Nat.sub_add_cancel Dpos, b_eq, ← pow_mul, n_eq, g_eq, Nat.mul_comm D d]
    have hw : Nat.clog 2 n ≤ w := by
      rw [n_eq, Nat.clog_pow _ _ (by decide : 1 < 2)]
      have h1 : 1 ≤ 2 ^ shield 1000000000 := Nat.one_le_pow _ _ (by decide)
      calc g = 1 * g := (one_mul g).symm
        _ ≤ 2 ^ shield 1000000000 * g := Nat.mul_le_mul_right g h1
        _ ≤ w := wg
    have hle : (2 * k + 1) * t ^ k ≤ radixSlots D n b := by
      unfold radixSlots radixExtra
      rw [shield_eq, hn]
      have hbpos : 0 < b := by rw [b_eq]; positivity
      have hmul_div : 2 ^ 20 * D * (t ^ k * b) / b = 2 ^ 20 * D * t ^ k := by
        rw [show 2 ^ 20 * D * (t ^ k * b) = (2 ^ 20 * D * t ^ k) * b by ring]
        exact Nat.mul_div_cancel _ hbpos
      rw [hmul_div]
      have hk_bd : 2 * k + 1 ≤ 2 ^ 20 * D := by
        dsimp [k]; omega
      exact Nat.mul_le_mul_right (t ^ k) hk_bd
    obtain ⟨p, f, wide, gates, ev⟩ := realise hle (routes t b ht (Binary.two_pow e) hb k hn hw)
    have hnw_pos : 1 ≤ n * w := by
      have hn_pos : 1 ≤ n := by rw [n_eq]; exact Nat.one_le_pow _ _ (by decide)
      have hg_pos : 1 ≤ g := by rw [g_eq]; exact Nat.mul_pos Dpos (by omega)
      have hw_pos : 1 ≤ w := by
        have h1 : 1 ≤ 2 ^ shield 1000000000 := Nat.one_le_pow _ _ (by decide)
        calc 1 = 1 * 1 := rfl
          _ ≤ 2 ^ shield 1000000000 * g := Nat.mul_le_mul h1 hg_pos
          _ ≤ w := wg
      exact Nat.mul_pos hn_pos hw_pos
    have hexp : 2000000 * (1 + k) + 9 ≤ 1000000000000000 * D := by
      dsimp [k]; omega
    have hcost_le : cost k n w ≤ radixFee D * n * w := by
      unfold cost radixFee
      have hp : 2 ^ (shield 2000000 * (1 + k)) ≤ 2 ^ (shield 1000000000000000 * D) := by
        have ha : 2 ^ (shield 2000000 * (1 + k)) = 2 ^ shield (2000000 * (1 + k)) := by
          rw [shield_eq, shield_eq]
        have hb1 : 2 ^ (shield 1000000000000000 * D) =
            2 ^ shield (1000000000000000 * D) := by
          rw [shield_eq, shield_eq]
        rw [ha, hb1]
        exact pow_shield_le (by omega)
      exact Nat.mul_le_mul_right w (Nat.mul_le_mul_right n hp)
    have hgates_le : 256 * (1 + cost k n w) ≤ radixFee D * n * w := by
      unfold cost radixFee
      have hp1 : 1 ≤ 2 ^ (shield 2000000 * (1 + k)) := Nat.one_le_pow _ _ (by decide)
      have h1 : 1 ≤ 2 ^ (shield 2000000 * (1 + k)) * n * w := by
        rw [mul_assoc]
        exact Nat.mul_le_mul hp1 hnw_pos
      have h2 : 256 * (1 + 2 ^ (shield 2000000 * (1 + k)) * n * w) ≤
          512 * (2 ^ (shield 2000000 * (1 + k)) * n * w) := by
        generalize 2 ^ (shield 2000000 * (1 + k)) * n * w = M at h1 ⊢
        omega
      have h3 : 512 * (2 ^ (shield 2000000 * (1 + k)) * n * w) ≤
          2 ^ (shield 1000000000000000 * D) * n * w := by
        have hpow : 512 * 2 ^ (shield 2000000 * (1 + k)) ≤ 2 ^ (shield 1000000000000000 * D) := by
          have ha : 2 ^ (shield 2000000 * (1 + k)) = 2 ^ shield (2000000 * (1 + k)) := by
            rw [shield_eq, shield_eq]
          have hb1 : 2 ^ (shield 1000000000000000 * D) =
              2 ^ shield (1000000000000000 * D) := by
            rw [shield_eq, shield_eq]
          rw [ha, hb1]
          exact mul_pow_shield_le (d := 9) (by norm_num) (by omega)
        have hmul := Nat.mul_le_mul_right w (Nat.mul_le_mul_right n hpow)
        calc
          512 * (2 ^ (shield 2000000 * (1 + k)) * n * w)
              = 512 * 2 ^ (shield 2000000 * (1 + k)) * n * w := by ring
          _ ≤ 2 ^ (shield 1000000000000000 * D) * n * w := hmul
      exact h2.trans h3
    exact ⟨p, f, wide.trans hcost_le, gates.le hgates_le, ev⟩

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Radix

theorem Conjectures.Bsd.FlatsIndstepSpeedRadixV1 :
    (Conjectures.Bsd.ShaFlatsIndstepV1.Speed.RadixAPI) :=
  Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Radix.radixAPI_proof
