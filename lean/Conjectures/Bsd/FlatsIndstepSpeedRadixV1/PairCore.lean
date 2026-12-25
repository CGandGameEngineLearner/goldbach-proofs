import Mathlib
import Conjectures.Bsd.FlatsIndstepSpeedRadixV1.Fabric

/-!
Greedy matching, private-neighbor peeling, recursive pairing, color matching
PairAPI, and binary compaction (Greedy, Peel, Pair, Compact) for
FlatsIndstepSpeedRadixV1.
-/

noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Radix

open scoped Classical BigOperators Conjectures.Bsd.ShaFlatsIndstepV1.RadixWire
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Speed
open Conjectures.Bsd.ShaFlatsIndstepV1.RadixWire

variable {E I J C α : Type}

/-! ## 0. Shielded Power Arithmetic (Never Evaluates Huge Exponents) -/

lemma pow_shield_le {a b : ℕ} (h : a ≤ b) : 2 ^ shield a ≤ 2 ^ shield b := by
  rw [shield_eq, shield_eq]; exact Nat.pow_le_pow_right (by decide : 0 < 2) h

lemma pow_shield_add (a b : ℕ) : 2 ^ shield (a + b) = 2 ^ shield a * 2 ^ shield b := by
  rw [shield_eq, shield_eq, shield_eq, pow_add]

lemma pow_shield_small (a : ℕ) : 2 ^ shield a = 2 ^ a := by rw [shield_eq]

lemma le_pow_shield {c a : ℕ} (b : ℕ) (hc : c ≤ 2 ^ b) (hba : b ≤ a) :
    c ≤ 2 ^ shield a :=
  hc.trans ((pow_shield_small b).symm ▸ pow_shield_le hba)

lemma mul_pow_shield_le {c a d b : ℕ} (hc : c ≤ 2 ^ d) (hda : d + a ≤ b) :
    c * 2 ^ shield a ≤ 2 ^ shield b := by
  have h1 : c * 2 ^ shield a ≤ 2 ^ shield d * 2 ^ shield a :=
    Nat.mul_le_mul_right _ (by rw [shield_eq]; exact hc)
  rw [← pow_shield_add] at h1
  exact h1.trans (pow_shield_le hda)

/-! ## 1. Fall Helper and Greedy Partial Matching (Greedy) -/

section Fall
variable {n : ℕ}

def Fall (p : Fin (n + 1) → Prop) (e : Fin n) : Prop :=
  p e.castSucc ∧ ¬ p e.succ

lemma stay {p : Fin (n + 1) → Prop} (h : p 0) (g : ∀ e, ¬ Fall p e) :
    ∀ k, p k := Fin.induction h (fun e ih => by_contra (fun no => g e ⟨ih, no⟩))

lemma fall_unique {p : Fin (n + 1) → Prop} (hp : Antitone p) {e f : Fin n}
    (he : Fall p e) (hf : Fall p f) : e = f := by
  rcases lt_trichotomy e f with h | h | h
  · exact (he.2 (hp (h : e.succ ≤ f.castSucc) hf.1)).elim
  · exact h
  · exact (hf.2 (hp (h : f.succ ≤ e.castSucc) he.1)).elim

end Fall

abbrev PairMask (I : Type) := (I → Prop) × (I → Prop)

structure Almost (r : Link I I) (p : PairMask I) : Prop where
  matching : r.Matching
  dom : r.dom ≤ p.1
  ran : r.ran ≤ p.2
  eq : pop (fun i => p.1 i ∧ ¬ r.dom i) = pop (fun j => p.2 j ∧ ¬ r.ran j)
  few : pop (fun i => p.1 i ∧ ¬ r.dom i) ≤ sparse I

namespace Greedy
variable {n : ℕ} (s t : Fin n → I)

def flags (p : PairMask I) : Fin (n + 1) → PairMask I :=
  run n p fun e q =>
    (writeAt (s e) q.1 (q.1 (s e) ∧ ¬ q.2 (t e)),
     writeAt (t e) q.2 (q.2 (t e) ∧ ¬ q.1 (s e)))

def picked (p : PairMask I) : Fin n → Prop :=
  let u := flags s t p
  fun e => (u e.castSucc).1 (s e) ∧ (u e.castSucc).2 (t e)

lemma flags_gates : Gates (flags s t) (4 * n) := by
  have h := Cost.run_wire (D := Deck.own (PairMask I)) (n := n)
    (init := id)
    (step := fun _ e q =>
      (writeAt (s e) q.1 (q.1 (s e) ∧ ¬ q.2 (t e)),
       writeAt (t e) q.2 (q.2 (t e) ∧ ¬ q.1 (s e))))
    (ks := fun _ => 4) (Cost.own (PairMask I)) (fun e => by
      have hq : Cost ((Deck.own (PairMask I)).add
          (fun p => run n p (fun e q =>
            (writeAt (s e) q.1 (q.1 (s e) ∧ ¬ q.2 (t e)),
             writeAt (t e) q.2 (q.2 (t e) ∧ ¬ q.1 (s e)))) e.castSucc))
          (fun p => run n p (fun e q =>
            (writeAt (s e) q.1 (q.1 (s e) ∧ ¬ q.2 (t e)),
             writeAt (t e) q.2 (q.2 (t e) ∧ ¬ q.1 (s e)))) e.castSucc) 0 := Cost.last _ _
      have ha1 := (hq.fst.eval (s e)).andProp (hq.snd.eval (t e)).notProp
      have ha2 := (hq.snd.eval (t e)).andProp (hq.fst.eval (s e)).notProp
      exact ((writeAt_cost (s e) hq.fst ha1).pair (writeAt_cost (t e) hq.snd ha2)).le (by omega))
  exact h.le (by simp [Finset.sum_const, smul_eq_mul, mul_comm])

lemma picked_gates : Gates (picked s t) (256 * n) := by
  have h1 : Cost (.own (PairMask I)) (picked s t) (4 * n + n) := by
    apply (flags_gates s t).bind
    have hu : Cost ((Deck.own (PairMask I)).add (flags s t)) (flags s t) 0 := Cost.last _ _
    have hp := Cost.piConst (fun e : Fin n =>
      ((hu.eval e.castSucc).fst.eval (s e)).andProp ((hu.eval e.castSucc).snd.eval (t e)))
    exact hp.le (by rw [Nat.card_fin]; omega)
  exact h1.le (by omega)

end Greedy

open Greedy

private lemma greedy_ok [Finite I] (s t : Fin (richSize I) → I)
    (hr : Rich fun e => (s e, t e)) (p : PairMask I) (hp : pop p.1 = pop p.2) :
    Almost (edge s t (picked s t p)) p := by
  let r := edge s t (picked s t p)
  let x i k := (flags s t p k).1 i
  let y j k := (flags s t p k).2 j
  have mx i : Antitone (x i) := by
    rw [Fin.antitone_iff_succ_le]
    intro e
    simp only [x, flags, run_succ, writeAt]
    split
    · subst i; exact And.left
    · exact le_rfl
  have my j : Antitone (y j) := by
    rw [Fin.antitone_iff_succ_le]
    intro e
    simp only [y, flags, run_succ, writeAt]
    split
    · subst j; exact And.left
    · exact le_rfl
  have fx i e : Fall (x i) e ↔ picked s t p e ∧ s e = i := by
    by_cases h : i = s e
    · subst i
      simp only [Fall, x, picked, flags, run_succ, writeAt, ite_true]
      tauto
    simp [Fall, x, flags, run_succ, writeAt, h, Ne.symm h]
  have fy j e : Fall (y j) e ↔ picked s t p e ∧ t e = j := by
    by_cases h : j = t e
    · subst j
      simp only [Fall, y, picked, flags, run_succ, writeAt, ite_true]
      tauto
    simp [Fall, y, flags, run_succ, writeAt, h, Ne.symm h]
  have M : r.Matching := by
    constructor
    · rintro i j j' ⟨e, h, a, rfl⟩ ⟨f, g, b, rfl⟩
      exact congrArg t (fall_unique (mx i) ((fx _ _).2 ⟨h, a⟩) ((fx _ _).2 ⟨g, b⟩))
    · rintro i i' j ⟨e, h, rfl, a⟩ ⟨f, g, rfl, b⟩
      exact congrArg s (fall_unique (my j) ((fy _ _).2 ⟨h, a⟩) ((fy _ _).2 ⟨g, b⟩))
  have ha : r.dom ≤ p.1 := by
    rintro _ ⟨_, e, h, rfl, _⟩
    exact mx _ (Fin.zero_le e.castSucc) h.1
  have hb : r.ran ≤ p.2 := by
    rintro _ ⟨_, e, h, _, rfl⟩
    exact my _ (Fin.zero_le e.castSucc) h.2
  have eq : pop (fun i => p.1 i ∧ ¬ r.dom i) = pop (fun j => p.2 j ∧ ¬ r.ran j) := by
    have := pop_sdiff_add ha
    have := pop_sdiff_add hb
    have := M.pop
    omega
  refine ⟨M, ha, hb, eq, ?_⟩
  change pop (fun i => p.1 i ∧ ¬ r.dom i) ≤ _
  by_contra! big
  obtain ⟨e, ⟨a, c⟩, ⟨b, d⟩⟩ := hr _ _ big (big.trans_eq eq)
  apply c
  refine ⟨t e, e, ⟨stay (p := x _) a ?_ _, stay (p := y _) b ?_ _⟩, rfl, rfl⟩
  · intro f fall
    obtain ⟨h, g⟩ := (fx _ _).1 fall
    exact c ⟨_, f, h, g, rfl⟩
  · intro f fall
    obtain ⟨h, g⟩ := (fy _ _).1 fall
    exact d ⟨_, f, h, rfl, g⟩

lemma greedy [Finite I] :
    ∃ (f : Fabric I I) (pick : PairMask I → f.Knob),
      f.toll ≤ 2 ^ shield 600 * Nat.card I ∧
      Gates pick (2 ^ shield 600 * Nat.card I) ∧
      ∀ p, pop p.1 = pop p.2 → Almost (f.get (pick p)) p := by
  obtain ⟨edges, h⟩ := rich_exists (I := I)
  let s e := (edges e).1
  let t e := (edges e).2
  have h1 : 128 * Nat.card (Fin (richSize I)) ≤ 2 ^ shield 600 * Nat.card I := by
    rw [Nat.card_fin, richSize, ← mul_assoc]
    exact Nat.mul_le_mul_right (Nat.card I)
      (mul_pow_shield_le (d := 8) (by norm_num) (by omega))
  have h2 : 256 * richSize I ≤ 2 ^ shield 600 * Nat.card I := by
    rw [richSize, ← mul_assoc]
    exact Nat.mul_le_mul_right (Nat.card I)
      (mul_pow_shield_le (d := 8) (by norm_num) (by omega))
  exact ⟨Fabric.edges s t, picked s t, h1, (picked_gates s t).le h2, greedy_ok s t h⟩

/-! ## 2. Private-Neighbor Peeling (Peel) -/

lemma pop_fibre [Finite E] [Fintype J] (t : E → J) (x : E → Prop) :
    ∑ j, pop (fun e => t e = j ∧ x e) = pop x := by
  let _ := Fintype.ofFinite E
  simp only [pop_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : x e <;> simp [h]

private lemma hits_excess [Finite E] [Finite J] (t : E → J) (x : E → Prop)
    {z : J → Prop} (hz : ∀ j, z j → ¬ solo t x j) :
    pop (hits t x) + pop z ≤ pop x := by
  let _ := Fintype.ofFinite J
  rw [pop_eq, pop_eq, ← Finset.sum_add_distrib, ← pop_fibre t x]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : z j
  · have hns := hz j h
    unfold solo at hns
    push Not at hns
    obtain ⟨e, e', a, b, a', b', ne⟩ := hns
    simp only [ite_eq_left h, ite_eq_left (show hits t x j from ⟨e, a, b⟩)]
    have hnt : Nontrivial {e // t e = j ∧ x e} :=
      ⟨⟨⟨e, a, b⟩, ⟨e', a', b'⟩, fun eq => ne (congrArg Subtype.val eq)⟩⟩
    exact Finite.one_lt_card
  · simp only [ite_eq_right h, add_zero]
    split
    next hi =>
      by_contra! hz0
      obtain ⟨e, a, b⟩ := hi
      exact pop_zero.mp (Nat.lt_one_iff.mp hz0) e ⟨a, b⟩
    · omega

namespace Peel

variable (f : I × Fin 16 → J)

def privateMask (a : I → Prop) : I → Fin 16 → Prop :=
  let s := solo f (fun e => a e.1)
  fun i k => s (f (i, k))

def nextMask (a : I → Prop) : I → Prop :=
  let p := privateMask f a
  fun i => a i ∧ ¬ ∃ k, p i k

def take (a : I → Prop) : I × Fin 16 → Prop :=
  let p := privateMask f a
  fun e => a e.1 ∧ p e.1 e.2 ∧ ∀ k, p e.1 k → e.2 ≤ k

lemma privateMask_gates [Finite I] [Finite J] :
    Gates (privateMask f) (64 * Nat.card I) := by
  have h1 : Cost (.own (I → Prop)) (fun a => fun e : I × Fin 16 => a e.1) 0 :=
    Cost.piZero (fun e => (Cost.own (I → Prop)).eval e.1)
  have h2 : Cost (.own (I → Prop)) (fun a => solo f (fun e => a e.1)) (64 * Nat.card I) := by
    have hcard : 4 * Nat.card (I × Fin 16) = 64 * Nat.card I := by
      rw [Nat.card_prod, Nat.card_fin]; omega
    exact (h1.map (solo_gates f)).le (by omega)
  have h3 : Cost (.own (I → Prop)) (privateMask f) (64 * Nat.card I + 0) := by
    apply h2.bind
    exact Cost.piZero (fun i => Cost.piZero (fun k => (Cost.last _ _).eval (f (i, k))))
  exact h3.le (by omega)

lemma nextMask_gates [Finite I] [Finite J] :
    Gates (nextMask f) (200 * Nat.card I) := by
  have h1 : Cost (.own (I → Prop)) (nextMask f) (64 * Nat.card I + Nat.card I * 70) := by
    apply (privateMask_gates f).bind
    apply Cost.piConst
    intro i
    have hex : Cost ((Deck.own (I → Prop)).add (privateMask f))
        (fun a => ∃ k : Fin 16, privateMask f a i k) (4 * (1 + 16)) := by
      have hp : Cost ((Deck.own (I → Prop)).add (privateMask f))
          (fun a => privateMask f a i) 0 := (Cost.last _ _).eval i
      simpa [Nat.card_fin] using hp.map (Gates.existsFin (ι := Fin 16))
    exact (((Cost.own (I → Prop)).weaken _).eval i |>.andProp hex.notProp).le (by omega)
  exact h1.le (by nlinarith)

lemma take_gates [Finite I] [Finite J] :
    Gates (take f) (1024 * Nat.card I) := by
  have h1 : Cost (.own (I → Prop)) (take f) (64 * Nat.card I + Nat.card (I × Fin 16) * 40) := by
    apply (privateMask_gates f).bind
    apply Cost.piConst
    intro e
    have hp : Cost ((Deck.own (I → Prop)).add (privateMask f))
        (fun a => privateMask f a e.1) 0 := (Cost.last _ _).eval e.1
    have hall : Cost ((Deck.own (I → Prop)).add (privateMask f))
        (fun a => ∀ k : Fin 16, privateMask f a e.1 k → e.2 ≤ k) 32 := by
      have himp : Cost ((Deck.own (I → Prop)).add (privateMask f))
          (fun a => fun k : Fin 16 => privateMask f a e.1 k → e.2 ≤ k) 16 := by
        have hstep := Cost.piConst (D := (Deck.own (I → Prop)).add (privateMask f))
          (ι := Fin 16) (k := 1)
          (z := fun a (k : Fin 16) => privateMask f a e.1 k → e.2 ≤ k) (fun k => by
            by_cases hk : e.2 ≤ k
            · exact ((Cost.const _ True).congr (fun a => propext (by simp [hk]))).le (by omega)
            · exact ((hp.eval k).notProp.congr (fun a => propext (by simp [hk]))).le (by omega))
        exact hstep.le (by simp)
      exact (himp.map (Gates.allFin (ι := Fin 16))).le (by simp)
    have hconj := (((Cost.own (I → Prop)).weaken _).eval e.1).andProp
      ((hp.eval e.2).andProp hall)
    exact hconj.le (by omega)
  rw [Nat.card_prod, Nat.card_fin] at h1
  exact h1.le (by nlinarith)

lemma drop [Finite I] [Finite J] (hf : Fan f) {a} (ha : pop a ≤ sparse I) :
    2 * pop (nextMask f a) ≤ pop a := by
  let b := nextMask f a
  have hb : pop b ≤ sparse I :=
    (pop_mono (a := b) (fun _ h => h.1)).trans ha
  have : 13 * pop a + 13 * pop b ≤ pop a * 16 := by
    apply (Nat.add_le_add (hf a ha) (hf b hb)).trans
    have e := pop_lift (J := Fin 16) a
    rw [Nat.card_fin] at e
    rw [← e]
    apply hits_excess
    rintro j ⟨⟨i, k⟩, rfl, _, h⟩ sing
    exact h ⟨k, sing⟩
  change 2 * pop b ≤ _
  omega

def rounds (I : Type) : ℕ := Nat.clog 2 (Nat.card I) + 1

def states (a : I → Prop) : Fin (rounds I + 1) → I → Prop :=
  run (rounds I) a fun _ u => nextMask f u

def pick (a : I → Prop) : I × Fin 16 → Prop :=
  let u := states f a
  let v := fun k : Fin (rounds I) => take f (u k.castSucc)
  fun e => ∃ k, v k e

lemma states_gates [Finite I] [Finite J] :
    Gates (states f) (rounds I * (200 * Nat.card I)) := by
  have h := Cost.run_wire (D := Deck.own (I → Prop)) (n := rounds I)
    (init := id) (step := fun _ _ u => nextMask f u) (ks := fun _ => 200 * Nat.card I)
    (Cost.own (I → Prop)) (fun _ => ((Cost.last _ _).map (nextMask_gates f)).le (by omega))
  exact h.le (by simp [Finset.sum_const, smul_eq_mul])

lemma pick_gates [Finite I] [Finite J] :
    Gates (pick f) (2 ^ 100 * Nat.card I * (1 + Nat.clog 2 (Nat.card I))) := by
  have h1 : Cost (.own (I → Prop)) (pick f)
      (rounds I * (200 * Nat.card I) +
       (rounds I * (1024 * Nat.card I) +
        Nat.card (I × Fin 16) * (4 * (1 + rounds I)))) := by
    apply (states_gates f).bind
    have hv : Cost ((Deck.own (I → Prop)).add (states f))
        (fun a => fun k : Fin (rounds I) => take f (states f a k.castSucc))
        (rounds I * (1024 * Nat.card I)) := by
      simpa [Nat.card_fin] using Cost.piConst (fun k : Fin (rounds I) =>
        (((Cost.last _ _).eval k.castSucc).map (take_gates f)).le (by omega))
    apply hv.bind
    apply Cost.piConst
    intro e
    have hve : Cost (((Deck.own (I → Prop)).add (states f)).add
        (fun a (k : Fin (rounds I)) => take f (states f a k.castSucc)))
        (fun a => fun k : Fin (rounds I) => take f (states f a k.castSucc) e) 0 :=
      Cost.piZero (fun k => ((Cost.last _ _).eval k).eval e)
    exact (hve.map (Gates.existsFin (ι := Fin (rounds I)))).le (by rw [Nat.card_fin]; omega)
  rw [Nat.card_prod, Nat.card_fin] at h1
  have hbd : rounds I * (200 * Nat.card I) +
      (rounds I * (1024 * Nat.card I) + Nat.card I * 16 * (4 * (1 + rounds I))) ≤
      2 ^ 100 * Nat.card I * (1 + Nat.clog 2 (Nat.card I)) := by
    unfold rounds
    have hc : (2000 : ℕ) ≤ 2 ^ 100 := by norm_num
    nlinarith
  exact h1.le hbd

lemma step (a) (k : Fin (rounds I)) : states f a k.succ = nextMask f (states f a k.castSucc) := by
  rw [states, run_succ]

lemma anti (a) : Antitone (states f a) := by
  apply Fin.antitone_iff_succ_le.mpr; intro k
  rw [step]
  exact fun _ h => h.1

lemma finish [Finite I] [Finite J] (hf : Fan f) {a} (ha : pop a ≤ sparse I) :
    ∀ i, ¬ states f a (Fin.last _) i := by
  have g (k) : 2 ^ k.val * pop (states f a k) ≤ pop a := by
    induction k using Fin.induction with
    | zero => simp [states, run_zero]
    | succ k ih =>
      rw [step, Fin.val_succ, pow_succ, mul_assoc]
      apply le_trans _ ih
      exact Nat.mul_le_mul_left _ (drop f hf ((pop_mono (anti f a (Fin.zero_le _))).trans ha))
  rw [← pop_zero]
  by_contra h
  have h1 := g (Fin.last _)
  rw [Fin.val_last] at h1
  have h2 : 2 ^ rounds I ≤ Nat.card I :=
    (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)).trans (h1.trans (pop_le _))
  have h3 : Nat.card I < 2 ^ rounds I := by
    unfold rounds
    have hp := Nat.le_pow_clog (by decide : 1 < 2) (Nat.card I)
    have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self (Nat.clog 2 (Nat.card I)))
    omega
  omega

lemma fall {a e k} (h : take f (states f a k.castSucc) e) :
    Fall (fun m => states f a m e.1) k :=
  ⟨h.1, by dsimp; rw [step]; exact fun g => g.2 ⟨_, h.2.1⟩⟩

lemma matching (a) : (edge Prod.fst f (pick f a)).Matching where
  right_unique := by
    rintro i j j' ⟨⟨i, k⟩, ⟨s, h⟩, rfl, rfl⟩ ⟨⟨i', k'⟩, ⟨s', g⟩, eq, rfl⟩
    change i' = i at eq
    subst i'
    cases fall_unique (fun _ _ le => anti f a le i) (fall f h) (fall f g)
    have : k = k' := le_antisymm (h.2.2 _ g.2.1) (g.2.2 _ h.2.1)
    cases this; rfl
  left_unique := by
    rintro _ _ _ ⟨e, ⟨s, h⟩, rfl, rfl⟩ ⟨e', ⟨s', g⟩, rfl, eq⟩
    apply congrArg Prod.fst
    rcases le_total s.castSucc s'.castSucc with le | le
    · exact h.2.1 e e' rfl h.1 eq (anti f a le _ g.1)
    · exact g.2.1 e e' eq.symm (anti f a le _ h.1) rfl g.1

lemma dom [Finite I] [Finite J] (hf : Fan f) {a} (ha : pop a ≤ sparse I) :
    (edge Prod.fst f (pick f a)).dom = a := by
  ext i
  constructor
  · rintro ⟨_, e, ⟨s, h⟩, rfl, _⟩
    exact anti f a (Fin.zero_le s.castSucc) _ h.1
  intro hi
  by_contra no
  refine finish f hf ha i (stay (p := fun m => states f a m i) hi ?_ _)
  intro s
  simp only [Fall, step]
  rintro ⟨b, c⟩
  let P := privateMask f (states f a s.castSucc) i
  have hP : ∃ k, P k := by_contra fun g => c ⟨b, g⟩
  obtain ⟨k, h, min⟩ := Finset.exists_min_image (Finset.univ.filter P) id
    (by simpa [Finset.Nonempty])
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, id_eq] at h min
  exact no ⟨_, (i, k), ⟨s, b, h, min⟩, rfl, rfl⟩

end Peel

lemma peel [Finite I] [Finite J] [Nonempty J] (size : Nat.card J = children I) :
    ∃ (f : Fabric I J) (pick : (I → Prop) → f.Knob),
      f.toll ≤ 2 ^ 100 * Nat.card I ∧
      Gates pick (2 ^ 100 * Nat.card I * (1 + Nat.clog 2 (Nat.card I))) ∧
      ∀ a, pop a ≤ sparse I → (f.get (pick a)).Matches a (f.get (pick a)).ran := by
  obtain ⟨t, h⟩ := fan_exists size
  have ht : (Fabric.edges Prod.fst t).toll ≤ 2 ^ 100 * Nat.card I := by
    change 128 * Nat.card (I × Fin 16) ≤ _
    rw [Nat.card_prod, Nat.card_fin]
    have hc : 128 * 16 ≤ 2 ^ 100 := by norm_num
    nlinarith
  exact ⟨Fabric.edges Prod.fst t, Peel.pick t, ht, Peel.pick_gates t,
    fun a ha => ⟨Peel.matching t a, Peel.dom t h ha, rfl⟩⟩

/-! ## 3. Recursive Exact Pairing and Color Matching PairAPI (Pair) -/

lemma Link.Matches.pop {r : Link I J} {a b} (h : r.Matches a b) :
    pop a = pop b := by
  rw [← h.dom, ← h.ran]
  exact h.matching.pop

lemma Almost.done [Finite I] {r : Link I I} {p} (h : Almost r p) (small : sparse I = 0) :
    r.Matches p.1 p.2 := by
  have z := h.few
  rw [small, Nat.le_zero] at z
  exact ⟨h.matching,
    le_antisymm h.dom (fun i a => by_contra fun b => pop_zero.mp z i ⟨a, b⟩),
    le_antisymm h.ran (fun j a => by_contra fun b =>
      pop_zero.mp (h.eq.symm.trans z) j ⟨a, b⟩)⟩

lemma pair [Finite I] :
    ∃ (f : Fabric I I) (pick : PairMask I → f.Knob),
      f.toll ≤ 2 ^ shield 1000 * Nat.card I ∧
      Gates pick (2 ^ shield 1000 * Nat.card I * (1 + Nat.clog 2 (Nat.card I))) ∧
      ∀ p, pop p.1 = pop p.2 → (f.get (pick p)).Matches p.1 p.2 := by
  induction hh : Nat.card I using Nat.strong_induction_on generalizing I with
  | _ n ih =>
    subst n
    obtain ⟨f, u, ft, ug, fu⟩ := greedy (I := I)
    by_cases small : sparse I = 0
    · have hft : f.toll ≤ 2 ^ shield 1000 * Nat.card I :=
        ft.trans (Nat.mul_le_mul_right _ (pow_shield_le (by omega)))
      have hug : Gates u (2 ^ shield 1000 * Nat.card I * (1 + Nat.clog 2 (Nat.card I))) := by
        refine ug.le ?_
        have h1 : 2 ^ shield 600 ≤ 2 ^ shield 1000 := pow_shield_le (by omega)
        have h2 : 1 ≤ 1 + Nat.clog 2 (Nat.card I) := by omega
        exact (Nat.mul_le_mul_right (Nat.card I) h1).trans (Nat.le_mul_of_pos_right _ h2)
      exact ⟨f, u, hft, hug, fun p h => (fu p h).done small⟩
    have pos := Nat.pos_of_ne_zero small
    have hcard_big : 2 ^ 256 ≤ Nat.card I := by
      have : 1 ≤ Nat.card I / 2 ^ 256 := pos
      exact (Nat.le_div_iff_mul_le (by positivity)).mp this |>.trans_eq' (by simp)
    have hchild_pos : 0 < children I := by
      unfold children
      exact Nat.div_pos (le_trans (by norm_num) hcard_big) (by positivity)
    have hchild_lt : children I < Nat.card I :=
      Nat.div_lt_self (lt_of_lt_of_le (by positivity) hcard_big) (by norm_num)
    have : Nonempty (Fin (children I)) := ⟨⟨0, hchild_pos⟩⟩
    obtain ⟨g, v, gt, vg, gv⟩ := peel (I := I) (J := Fin (children I)) (Nat.card_fin (children I))
    obtain ⟨h, w, ht, wg, hw⟩ := ih (children I) hchild_lt (I := Fin (children I)) (Nat.card_fin _)
    let pick (p : PairMask I) : f.Knob × g.Knob × h.Knob × g.Knob :=
      let k := u p
      let dom := (f.get k).dom
      let ran := (f.get k).ran
      let x := v (fun i => p.1 i ∧ ¬ dom i)
      let y := v (fun j => p.2 j ∧ ¬ ran j)
      (k, x, w ((g.get x).ran, (g.get y).ran), y)
    have hclog_le : Nat.clog 2 (children I) ≤ Nat.clog 2 (Nat.card I) :=
      Nat.clog_mono_right 2 hchild_lt.le
    have hchild_mul : 2 ^ 100 * children I ≤ Nat.card I := by
      unfold children; exact Nat.mul_div_le (Nat.card I) (2 ^ 100)
    have gates : Gates pick (2 ^ shield 1000 * Nat.card I * (1 + Nat.clog 2 (Nat.card I))) := by
      have hk : Cost (.own (PairMask I)) u (2 ^ shield 600 * Nat.card I) := ug
      have hbody : Cost (.own (PairMask I)) pick
          (2 ^ shield 600 * Nat.card I +
           (f.toll + (f.toll +
            (2 * Nat.card I + 2 ^ 100 * Nat.card I * (1 + Nat.clog 2 (Nat.card I)) +
             (2 * Nat.card I + 2 ^ 100 * Nat.card I * (1 + Nat.clog 2 (Nat.card I)) +
              (g.toll + g.toll +
               2 ^ shield 1000 * children I * (1 + Nat.clog 2 (children I)))))))) := by
        apply hk.bind
        have hdom : Cost ((Deck.own (PairMask I)).add u) (fun p => (f.get (u p)).dom) f.toll :=
          ((Cost.last _ _).map f.dom).le (by omega)
        apply hdom.bind
        have hran : Cost (((Deck.own (PairMask I)).add u).add (fun p => (f.get (u p)).dom))
            (fun p => (f.get (u p)).ran) f.toll :=
          (((Cost.last _ _).weaken _).map f.ran).le (by omega)
        apply hran.bind
        let D3 := (((Deck.own (PairMask I)).add u).add (fun p => (f.get (u p)).dom)).add
            (fun p => (f.get (u p)).ran)
        have hu3 : Cost D3 u 0 := ((Cost.last _ _).weaken _).weaken _
        have hdom3 : Cost D3 (fun p => (f.get (u p)).dom) 0 := (Cost.last _ _).weaken _
        have hran3 : Cost D3 (fun p => (f.get (u p)).ran) 0 := Cost.last _ _
        have hp3 : Cost D3 (id : PairMask I → PairMask I) 0 :=
          (((Cost.own (PairMask I)).weaken _).weaken _).weaken _
        let fx : PairMask I → g.Knob := fun p => v (fun i => p.1 i ∧ ¬ (f.get (u p)).dom i)
        let fy : PairMask I → g.Knob := fun p => v (fun j => p.2 j ∧ ¬ (f.get (u p)).ran j)
        have hmx : Cost D3 (fun p => fun i => p.1 i ∧ ¬ (f.get (u p)).dom i) (2 * Nat.card I) := by
          have := Cost.piConst (fun i => (hp3.fst.eval i).andProp (hdom3.eval i).notProp)
          exact this.le (by omega)
        have hx : Cost D3 fx
            (2 * Nat.card I + 2 ^ 100 * Nat.card I * (1 + Nat.clog 2 (Nat.card I))) :=
          hmx.map vg
        apply hx.bind
        have hmy : Cost (D3.add fx) (fun p => fun j => p.2 j ∧ ¬ (f.get (u p)).ran j) (2 * Nat.card I) := by
          have := Cost.piConst (fun j => ((hp3.weaken fx).snd.eval j).andProp ((hran3.weaken fx).eval j).notProp)
          exact this.le (by omega)
        have hy : Cost (D3.add fx) fy
            (2 * Nat.card I + 2 ^ 100 * Nat.card I * (1 + Nat.clog 2 (Nat.card I))) :=
          hmy.map vg
        apply hy.bind
        let D5 := (D3.add fx).add fy
        have hfx5 : Cost D5 fx 0 := (Cost.last D3 fx).weaken fy
        have hfy5 : Cost D5 fy 0 := Cost.last (D3.add fx) fy
        have hxr : Cost D5 (fun p => (g.get (fx p)).ran) g.toll :=
          (hfx5.map g.ran).le (by omega)
        have hyr : Cost D5 (fun p => (g.get (fy p)).ran) g.toll :=
          (hfy5.map g.ran).le (by omega)
        have hw0 : Cost D5
            (fun p => w ((g.get (fx p)).ran, (g.get (fy p)).ran))
            (g.toll + g.toll + 2 ^ shield 1000 * children I * (1 + Nat.clog 2 (children I))) :=
          (hxr.pair hyr).map wg
        exact (((hu3.weaken fx).weaken fy).pair (hfx5.pair (hw0.pair hfy5))).le (by omega)
      refine hbody.le ?_
      have hwg : 2 ^ shield 1000 * children I ≤ 2 ^ shield 900 * Nat.card I := by
        rw [show (1000 : ℕ) = 900 + 100 by rfl, pow_shield_add, mul_assoc, pow_shield_small 100]
        exact Nat.mul_le_mul_left _ hchild_mul
      have hL : 1 ≤ 1 + Nat.clog 2 (Nat.card I) := by omega
      have hclog_mul : 2 ^ shield 1000 * children I * (1 + Nat.clog 2 (children I)) ≤
          2 ^ shield 900 * Nat.card I * (1 + Nat.clog 2 (Nat.card I)) :=
        Nat.mul_le_mul hwg (Nat.add_le_add_left hclog_le 1)
      have h600 : 2 ^ shield 600 ≤ 2 ^ shield 900 := pow_shield_le (by omega)
      have h100 : 2 ^ 100 ≤ 2 ^ shield 900 := by
        rw [← pow_shield_small 100]; exact pow_shield_le (by omega)
      have h4 : 4 ≤ 2 ^ shield 900 := le_pow_shield 2 (by norm_num) (by omega)
      have h10 : 10 * 2 ^ shield 900 ≤ 2 ^ shield 1000 :=
        mul_pow_shield_le (d := 4) (by norm_num) (by omega)
      have hrest : 2 ^ shield 600 * Nat.card I + f.toll + f.toll + 2 * Nat.card I + 2 * Nat.card I +
          g.toll + g.toll ≤ (3 * 2 ^ shield 600 + 4 + 2 * 2 ^ 100) * Nat.card I := by
        nlinarith [ft, gt]
      have hrest2 : (3 * 2 ^ shield 600 + 4 + 2 * 2 ^ 100) * Nat.card I ≤
          (3 * 2 ^ shield 600 + 4 + 2 * 2 ^ 100) * Nat.card I * (1 + Nat.clog 2 (Nat.card I)) :=
        Nat.le_mul_of_pos_right _ hL
      have hcoeff : 3 * 2 ^ shield 600 + 4 + 4 * 2 ^ 100 + 2 ^ shield 900 ≤ 2 ^ shield 1000 := by
        nlinarith [h600, h100, h4, h10]
      have hmul_fin := Nat.mul_le_mul_right (Nat.card I * (1 + Nat.clog 2 (Nat.card I))) hcoeff
      nlinarith [hrest, hrest2, hclog_mul, hmul_fin]
    have htoll : (f.join (g.seq (h.seq g.flip))).toll ≤ 2 ^ shield 1000 * Nat.card I := by
      change 256 * (f.toll + (g.toll + (h.toll + g.toll)) + Nat.card I + Nat.card I) ≤ _
      have hht : h.toll ≤ 2 ^ shield 900 * Nat.card I := by
        refine ht.trans ?_
        rw [show (1000 : ℕ) = 900 + 100 by rfl, pow_shield_add, mul_assoc, pow_shield_small 100]
        exact Nat.mul_le_mul_left _ hchild_mul
      have h600 : 2 ^ shield 600 ≤ 2 ^ shield 900 := pow_shield_le (by omega)
      have h100 : 2 ^ 100 ≤ 2 ^ shield 900 := by
        rw [← pow_shield_small 100]; exact pow_shield_le (by omega)
      have h2 : 2 ≤ 2 ^ shield 900 := le_pow_shield 1 (by norm_num) (by omega)
      have hmul : 256 * 5 * 2 ^ shield 900 ≤ 2 ^ shield 1000 :=
        mul_pow_shield_le (d := 11) (by norm_num) (by omega)
      nlinarith [ft, gt, hht]
    refine ⟨f.join (g.seq (h.seq g.flip)), pick, htoll, gates, fun p hp => ?_⟩
    have m := fu p hp
    have x := gv _ m.few
    have y := gv _ (m.eq.symm.trans_le m.few)
    have z := hw (_, _) (x.pop.symm.trans (m.eq.trans y.pop))
    exact m.matching.fill m.dom m.ran (x.seq (z.seq y.flip))

def balanced (a b : I → C) : Prop :=
  ∀ c, pop (fun i => a i = c) = pop (fun j => b j = c)

lemma glue [Finite I] (a b : I → C) (r : C → Link I I)
    (h : balanced a b → ∀ c, (r c).Matches (fun i => a i = c) (fun j => b j = c)) :
    ∃ e : Equiv.Perm I, (balanced a b → ∀ i, b (e i) = a i) ∧
      ∀ i j, (if balanced a b then ∃ c, (r c).pairs i j else i = j) ↔ e i = j := by
  by_cases bal : balanced a b
  case neg => exact ⟨.refl _, by simp [bal], by simp [bal]⟩
  simp only [bal, true_implies, ite_true]
  have hl c i j (p : (r c).pairs i j) : a i = c := by
    have : (r c).dom i := ⟨j, p⟩; rw [(h bal c).dom] at this; exact this
  have hr c i j (p : (r c).pairs i j) : b j = c := by
    have : (r c).ran j := ⟨i, p⟩; rw [(h bal c).ran] at this; exact this
  choose f hf using show ∀ i, ∃ j, (r (a i)).pairs i j from by
    intro i; change (r _).dom i; rw [(h bal _).dom]
  have eq i j (p : ∃ c, (r c).pairs i j) : f i = j := by
    obtain ⟨c, p⟩ := p; cases hl _ _ _ p
    exact (h bal _).matching.right_unique (hf i) p
  have surj : Function.Surjective f := by
    intro j
    have : (r (b j)).ran j := by rw [(h bal _).ran]
    obtain ⟨i, p⟩ := this
    exact ⟨i, eq _ _ ⟨_, p⟩⟩
  refine ⟨.ofBijective f ((Finite.surjective_iff_bijective).mp surj),
    fun i => hr _ _ _ (hf i), fun i j => ⟨eq _ _, ?_⟩⟩
  rintro rfl
  exact ⟨_, hf i⟩

private lemma pre_glue (flag : Prop) (r : C → Link I I) (f : I → I)
    (h : ∀ i j, (if flag then ∃ c, (r c).pairs i j else i = j) ↔ f i = j)
    (y : I → Prop) (i) :
    (if flag then ∃ c, (r c).pre y i else y i) ↔ y (f i) := by
  by_cases b : flag
  · simp only [ite_eq_left b] at *
    constructor
    · rintro ⟨c, j, p, a⟩
      rw [(h i j).mp ⟨c, p⟩]; exact a
    · intro a
      obtain ⟨c, p⟩ := (h i _).mpr rfl
      exact ⟨c, _, p, a⟩
  · simp only [ite_eq_right b] at *
    rw [(h i i).mp rfl]

private lemma Cost.eqN {σ : Type} {D : Deck σ} (n : ℕ) {x y : σ → ℕ} {k l : ℕ}
    (fx : ∀ s, x s < 2 ^ n) (fy : ∀ s, y s < 2 ^ n)
    (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s = y s) (k + l + 2 * n) := by
  apply hx.bind₂ hy
  have be : Gates (fun p : Bool × Bool => p.1 = p.2) 1 :=
    Gates.binary (fun a b => @decide (a = b) (Classical.propDecidable _))
  have hbits : Cost ((D.add x).add y)
      (fun s => fun i : Fin n => (x s).testBit i = (y s).testBit i) n := by
    simpa [Nat.card_fin, mul_one] using Cost.piConst (fun i : Fin n =>
      ((((Cost.last D x).weaken y).map (Gates.testBit i)).pair
        ((Cost.last (D.add x) y).map (Gates.testBit i))).map be)
  have hall : Cost ((D.add x).add y)
      (fun s => ∀ i : Fin n, (x s).testBit i = (y s).testBit i) (2 * n) :=
    (hbits.map (Gates.allFin (ι := Fin n))).le (by rw [Nat.card_fin]; omega)
  exact hall.congr (fun s => propext ⟨fun h => Nat.eq_of_testBit_eq (fun i => by
    rcases lt_or_ge i n with hl | hg
    · exact h ⟨i, hl⟩
    · rw [Nat.testBit_lt_two_pow ((fx s).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hg)),
          Nat.testBit_lt_two_pow ((fy s).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hg))]),
    fun h i => by rw [h]⟩)

private lemma transport [Finite I] [Bus C] [Finite (Bus.Pin C)] [Bus α] [Finite (Bus.Pin α)]
    (f : Fabric I I) (u : PairMask I → f.Knob)
    (ft : f.toll ≤ 2 ^ shield 1000 * Nat.card I)
    (ug : Gates u (2 ^ shield 1000 * Nat.card I * (1 + Nat.clog 2 (Nat.card I))))
    (π : (I → C) → (I → C) → Equiv.Perm I)
    (h : ∀ a b i j, (if balanced a b then
        ∃ c, (f.get (u ((fun s => a s = c), (fun t => b t = c)))).pairs i j
      else i = j) ↔ π a b i = j) :
    Gates (fun p : (I → C) × (I → C) × (I → α) =>
      (fun i => p.2.2 (π p.1 p.2.1 i))) (pairCost I C α) := by
  let _ := Bus.finite C
  let _ := Bus.finite α
  let nbits := Nat.clog 2 (Nat.card I) + 1
  have hpow : Nat.card I < 2 ^ nbits := by
    have hp := Nat.le_pow_clog (by decide : 1 < 2) (Nat.card I)
    have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self (Nat.clog 2 (Nat.card I)))
    dsimp [nbits]; omega
  let P := (I → C) × (I → C) × (I → α)
  let ma (p : P) (c : C) (i : I) : Prop := p.1 i = c
  let mb (p : P) (c : C) (i : I) : Prop := p.2.1 i = c
  have hma : Cost (.own P) ma (Nat.card C * (Nat.card I * (2 * width C))) :=
    Cost.piConst (fun c => Cost.piConst (fun i =>
      ((((Cost.own P).fst.eval i).pair (Cost.const _ c)).map Gates.eq_pin).le (by omega)))
  have hmb : Cost (.own P) mb (Nat.card C * (Nat.card I * (2 * width C))) :=
    Cost.piConst (fun c => Cost.piConst (fun i =>
      ((((Cost.own P).snd.fst.eval i).pair (Cost.const _ c)).map Gates.eq_pin).le (by omega)))
  let D2 := ((Deck.own P).add ma).add mb
  have hma2 : Cost D2 ma 0 := (Cost.last _ _).weaken _
  have hmb2 : Cost D2 mb 0 := Cost.last _ _
  have hp2 : Cost D2 (id : P → P) 0 := ((Cost.own P).weaken _).weaken _
  let kn (p : P) (c : C) : f.Knob := u (ma p c, mb p c)
  have hkn : Cost D2 kn
      (Nat.card C * (2 ^ shield 1000 * Nat.card I * (1 + Nat.clog 2 (Nat.card I)))) :=
    Cost.piConst (fun c => (((hma2.eval c).pair (hmb2.eval c)).map ug).le (by omega))
  let fl (p : P) : Prop := balanced p.1 p.2.1
  have hfl : Cost D2 fl
      (Nat.card C * (2 * (4096 * Nat.card I * (1 + Nat.clog 2 (Nat.card I))) + 2 * nbits) + Nat.card C) := by
    have hper : Cost D2 (fun p => fun c : C => pop (ma p c) = pop (mb p c))
        (Nat.card C * (2 * (4096 * Nat.card I * (1 + Nat.clog 2 (Nat.card I))) + 2 * nbits)) :=
      Cost.piConst (fun c =>
        (Cost.eqN nbits (fun p => lt_of_le_of_lt (pop_le _) hpow)
          (fun p => lt_of_le_of_lt (pop_le _) hpow)
          ((hma2.eval c).map pop_gates) ((hmb2.eval c).map pop_gates)).le (by omega))
    exact (hper.map (Gates.allFin (ι := C))).le (by omega)
  let D4 := (D2.add kn).add fl
  have hkn4 : Cost D4 kn 0 := (Cost.last _ _).weaken _
  have hfl4 : Cost D4 fl 0 := Cost.last _ _
  have hp4 : Cost D4 (id : P → P) 0 := (hp2.weaken _).weaken _
  have hz : Cost D4
      (fun p => fun t : Bus.Pin (I → α) =>
        decide (if fl p then ∃ c, (f.get (kn p c)).pre (fun i => Bus.send (p.2.2 i) t.2 = true) t.1
                else Bus.send (p.2.2 t.1) t.2 = true))
      (width α * (Nat.card C * f.toll + Nat.card I * (4 * (1 + Nat.card C) + 4))) := by
    let fbyd (p : P) (d : Bus.Pin α) (i : I) : Bool :=
      decide (if fl p then ∃ c, (f.get (kn p c)).pre (fun j => Bus.send (p.2.2 j) d = true) i
              else Bus.send (p.2.2 i) d = true)
    have hbyd : Cost D4 fbyd
        (width α * (Nat.card C * f.toll + Nat.card I * (4 * (1 + Nat.card C) + 4))) := by
      apply Cost.piConst
      intro d
      have hy : Cost D4 (fun p => fun j : I => Bus.send (p.2.2 j) d = true) 0 :=
        Cost.piZero (fun j => (((hp4.snd.snd.eval j).send_wire.eval d).map Gates.true_eq))
      let all_d (p : P) (c : C) : I → Prop :=
        (f.get (kn p c)).pre (fun j => Bus.send (p.2.2 j) d = true)
      have hall : Cost D4 all_d (Nat.card C * f.toll) :=
        Cost.piConst (fun c => (((hkn4.eval c).pair hy).map f.pre).le (by omega))
      apply hall.bind
      apply Cost.piConst
      intro i
      have hex : Cost (D4.add all_d)
          (fun p => ∃ c : C, all_d p c i) (4 * (1 + Nat.card C)) :=
        ((Cost.piZero (fun c => ((Cost.last D4 all_d).eval c).eval i)).map
          (Gates.existsFin (ι := C))).le (by omega)
      have hite : Cost (D4.add all_d)
          (fun p => if fl p then ∃ c : C, all_d p c i
                    else Bus.send (p.2.2 i) d = true)
          (4 * (1 + Nat.card C) + 4) := by
        have h := Cost.itePin (hfl4.weaken all_d) hex ((hy.weaken all_d).eval i)
        rw [width_prop] at h
        exact h.le (by omega)
      exact hite.decide_wire _
    rw [← add_zero (width α * (Nat.card C * f.toll + Nat.card I * (4 * (1 + Nat.card C) + 4)))]
    apply hbyd.bind
    exact Cost.piZero (fun t : Bus.Pin (I → α) => ((Cost.last D4 fbyd).eval t.2).eval t.1)
  have htot : Cost (.own P)
      (fun p => fun t : Bus.Pin (I → α) =>
        decide (if fl p then ∃ c, (f.get (kn p c)).pre (fun i => Bus.send (p.2.2 i) t.2 = true) t.1
                else Bus.send (p.2.2 t.1) t.2 = true))
      (pairCost I C α) := by
    have hcomb := hma.bind₂ hmb (hkn.bind₂ hfl hz)
    refine hcomb.le ?_
    unfold pairCost
    let N := 1 + Nat.card I
    let M := 1 + Nat.card C
    let W := 1 + width C + width α + Nat.clog 2 (Nat.card I)
    have hI : Nat.card I ≤ N := by dsimp [N]; omega
    have hC : Nat.card C ≤ M := by dsimp [M]; omega
    have hwC : width C ≤ W := by dsimp [W]; omega
    have hwA : width α ≤ W := by dsimp [W]; omega
    have hcl : 1 + Nat.clog 2 (Nat.card I) ≤ W := by dsimp [W]; omega
    have hnb : nbits ≤ W := by dsimp [nbits, W]; omega
    have hM1 : 1 ≤ M := by dsimp [M]; omega
    have hM8 : M ≤ M ^ 8 := le_self_pow₀ hM1 (by omega)
    have h1 : Nat.card C * (Nat.card I * (2 * width C)) ≤ 2 * M * N * W := by
      have := Nat.mul_le_mul hC (Nat.mul_le_mul hI (Nat.mul_le_mul_left 2 hwC))
      linarith
    have h2 : Nat.card C * (2 ^ shield 1000 * Nat.card I * (1 + Nat.clog 2 (Nat.card I))) ≤
        2 ^ shield 1000 * M * N * W := by
      have := Nat.mul_le_mul hC (Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ shield 1000) hI) hcl)
      linarith
    have h3 : Nat.card C * (2 * (4096 * Nat.card I * (1 + Nat.clog 2 (Nat.card I))) + 2 * nbits) + Nat.card C ≤
        10000 * M * N * W := by
      have ha : 2 * (4096 * Nat.card I * (1 + Nat.clog 2 (Nat.card I))) ≤ 8192 * N * W := by
        have := Nat.mul_le_mul hI hcl; nlinarith
      have hb : 2 * nbits ≤ 2 * N * W := by
        have hN1 : 1 ≤ N := by dsimp [N]; omega
        nlinarith [Nat.mul_le_mul hN1 hnb]
      have hc : Nat.card C ≤ M * N * W := by
        have hNW : 1 ≤ N * W := Nat.mul_pos (by dsimp [N]; omega) (by dsimp [W]; omega)
        nlinarith [Nat.mul_le_mul hC hNW]
      have hd : Nat.card C * (2 * (4096 * Nat.card I * (1 + Nat.clog 2 (Nat.card I))) + 2 * nbits) ≤
          M * (8192 * N * W + 2 * N * W) := Nat.mul_le_mul hC (by omega)
      nlinarith
    have h4 : width α * (Nat.card C * f.toll + Nat.card I * (4 * (1 + Nat.card C) + 4)) ≤
        (2 ^ shield 1000 + 8) * M * N * W := by
      have ha : Nat.card C * f.toll ≤ 2 ^ shield 1000 * M * N := by
        have := Nat.mul_le_mul hC (ft.trans (Nat.mul_le_mul_left (2 ^ shield 1000) hI))
        linarith
      have hb : Nat.card I * (4 * (1 + Nat.card C) + 4) ≤ 8 * M * N := by
        have : 4 * (1 + Nat.card C) + 4 ≤ 8 * M := by dsimp [M]; omega
        have := Nat.mul_le_mul hI this
        nlinarith
      have hc := Nat.mul_le_mul hwA (show Nat.card C * f.toll + Nat.card I * (4 * (1 + Nat.card C) + 4) ≤
          (2 ^ shield 1000 + 8) * M * N by linarith)
      nlinarith
    have hbig : (4 + 2 ^ shield 1000 + 10000 + (2 ^ shield 1000 + 8)) ≤ 2 ^ shield 1000000 := by
      have hsmall : 4 + 10000 + 8 ≤ 2 ^ shield 1000 := le_pow_shield 14 (by norm_num) (by omega)
      have hmul : 3 * 2 ^ shield 1000 ≤ 2 ^ shield 1000000 :=
        mul_pow_shield_le (d := 2) (by norm_num) (by omega)
      linarith only [hsmall, hmul]
    have hMNW : (4 + 2 ^ shield 1000 + 10000 + (2 ^ shield 1000 + 8)) * (M * N * W) ≤
        2 ^ shield 1000000 * M ^ 8 * N * W := by
      have hstep1 := Nat.mul_le_mul_right (M * N * W) hbig
      have hstep2 : 2 ^ shield 1000000 * (M * N * W) ≤ 2 ^ shield 1000000 * (M ^ 8 * N * W) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right W (Nat.mul_le_mul_right N hM8))
      have hassoc : 2 ^ shield 1000000 * (M ^ 8 * N * W) = 2 ^ shield 1000000 * M ^ 8 * N * W := by
        rw [← mul_assoc, ← mul_assoc]
      exact hstep1.trans (hstep2.trans_eq hassoc)
    have hsum :
        Nat.card C * (Nat.card I * (2 * width C)) + Nat.card C * (Nat.card I * (2 * width C)) +
          (Nat.card C * (2 ^ shield 1000 * Nat.card I * (1 + Nat.clog 2 (Nat.card I))) +
            (Nat.card C * (2 * (4096 * Nat.card I * (1 + Nat.clog 2 (Nat.card I))) + 2 * nbits) + Nat.card C) +
            width α * (Nat.card C * f.toll + Nat.card I * (4 * (1 + Nat.card C) + 4))) ≤
          (4 + 2 ^ shield 1000 + 10000 + (2 ^ shield 1000 + 8)) * (M * N * W) := by
      simp only [add_mul]
      rw [show 2 * M * N * W = 2 * (M * N * W) by rw [mul_assoc, mul_assoc, mul_assoc]] at h1
      rw [show 2 ^ shield 1000 * M * N * W = 2 ^ shield 1000 * (M * N * W) by rw [mul_assoc, mul_assoc, mul_assoc]] at h2
      rw [show 10000 * M * N * W = 10000 * (M * N * W) by rw [mul_assoc, mul_assoc, mul_assoc]] at h3
      rw [show (2 ^ shield 1000 + 8) * M * N * W = 2 ^ shield 1000 * (M * N * W) + 8 * (M * N * W) by
        rw [mul_assoc, mul_assoc, mul_assoc, add_mul]] at h4
      linarith
    exact hsum.trans hMNW
  unfold Gates
  rw [← cost_send]
  refine htot.congr ?_
  intro p; funext t
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact pre_glue _ _ _ (h _ _) (fun i => Bus.send (p.2.2 i) t.2 = true) t.1

theorem pairAPI_inst : PairAPI where
  pair := by
    intro I C _ _ _
    obtain ⟨f, u, ft, ug, fu⟩ := pair (I := I)
    let r (a b : I → C) c := f.get (u ((fun i => a i = c), (fun j => b j = c)))
    choose π hπ hedge using fun a b => glue a b (r a b) (fun h c => fu (_, _) (h c))
    refine ⟨π, hπ, ?_⟩
    intro α _ _
    refine ⟨transport f u ft ug π hedge, transport f.flip u ft ug (fun a b => (π a b).symm) ?_⟩
    intro a b i j
    rw [Equiv.symm_apply_eq, eq_comm (a := i) (b := j)]
    exact (hedge a b j i).trans eq_comm

/-! ## 4. Color Pairing and Binary Compaction (Compact) -/

lemma pop_fin (n k : ℕ) (hle : k ≤ n) : pop (fun i : Fin n => i.val < k) = k := by
  let e : {i : Fin n // i.val < k} ≃ Fin k :=
    ⟨fun i => ⟨i.1.val, i.2⟩, fun i => ⟨⟨i.val, by omega⟩, i.isLt⟩, fun _ => rfl, fun _ => rfl⟩
  rw [pop, Nat.card_congr e, Nat.card_fin]

def matchColor [Finite I] [Bus C] [Finite (Bus.Pin C)] :
    (I → C) → (I → C) → Equiv.Perm I :=
  (pairAPI_inst.pair I C).choose

lemma matchColor_eq [Finite I] [Bus C] [Finite (Bus.Pin C)] (a b : I → C)
    (h : ∀ z, pop (fun i => a i = z) = pop (fun i => b i = z)) (i : I) :
    b (matchColor a b i) = a i :=
  (pairAPI_inst.pair I C).choose_spec.1 a b h i

def scatterColor [Finite I] [Bus C] [Finite (Bus.Pin C)] (a b : I → C) (x : I → α) : I → α :=
  fun i => x ((matchColor a b).symm i)

def gatherColor [Finite I] [Bus C] [Finite (Bus.Pin C)] (a b : I → C) (x : I → α) : I → α :=
  fun i => x (matchColor a b i)

lemma scatterColor_gates [Finite I] [Bus C] [Finite (Bus.Pin C)] [Bus α] [Finite (Bus.Pin α)] :
    Gates (fun p : (I → C) × (I → C) × (I → α) =>
      scatterColor p.1 p.2.1 p.2.2) (pairCost I C α) :=
  ((pairAPI_inst.pair I C).choose_spec.2 α).2

lemma gatherColor_gates [Finite I] [Bus C] [Finite (Bus.Pin C)] [Bus α] [Finite (Bus.Pin α)] :
    Gates (fun p : (I → C) × (I → C) × (I → α) =>
      gatherColor p.1 p.2.1 p.2.2) (pairCost I C α) :=
  ((pairAPI_inst.pair I C).choose_spec.2 α).1

lemma matchColor_prop [Finite I] (a b : I → Prop) (h : pop a = pop b) (i : I) :
    b (matchColor a b i) ↔ a i := by
  apply Iff.of_eq
  apply matchColor_eq
  intro z
  by_cases hz : z
  · simpa [hz] using h
  · simp only [hz, eq_iff_iff, iff_false]
    let _ := Fintype.ofFinite I
    unfold pop at *
    simp only [Nat.card_eq_fintype_card] at *
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h]

def compactCost (I α : Type) [Bus α] : ℕ :=
  2 ^ shield 1000100 * (1 + Nat.card I) * (1 + width α + Nat.clog 2 (Nat.card I))

def compact [Finite I] (p : I → Prop) : I ≃ Fin (Nat.card I) :=
  (matchColor p (fun i => (Finite.equivFin I i).val < pop p)).trans (Finite.equivFin I)

lemma compact_lt [Finite I] (p : I → Prop) (i : I) : (compact p i).val < pop p ↔ p i := by
  refine matchColor_prop p (fun j => (Finite.equivFin I j).val < pop p) ?_ i
  symm
  conv => rhs; rw [← pop_fin _ _ (pop_le p)]
  exact Nat.card_congr ((Finite.equivFin I).subtypeEquiv (fun _ => Iff.rfl))

lemma compact_symm [Finite I] (p : I → Prop) (i : Fin (Nat.card I)) :
    p ((compact p).symm i) ↔ i.val < pop p := by
  rw [← compact_lt p, Equiv.apply_symm_apply]

def pack [Finite I] (p : I → Prop) (x : I → α) : Fin (Nat.card I) → α :=
  fun i => x ((compact p).symm i)

def unpack [Finite I] (p : I → Prop) (x : Fin (Nat.card I) → α) : I → α :=
  fun i => x (compact p i)

private lemma prop_size : Nat.card Prop = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_prop]

private lemma pairCost_prop_le_compactCost [Finite I] [Bus α] :
    4096 * Nat.card I * (1 + Nat.clog 2 (Nat.card I)) +
      Nat.card I * (8 * (Nat.clog 2 (Nat.card I) + 1)) +
      pairCost I Prop α ≤ compactCost I α := by
  unfold pairCost compactCost
  rw [prop_size, width_prop]
  let N := 1 + Nat.card I
  let W := 1 + width α + Nat.clog 2 (Nat.card I)
  have hI : Nat.card I ≤ N := by dsimp [N]; omega
  have hcl : 1 + Nat.clog 2 (Nat.card I) ≤ W := by dsimp [W]; omega
  have hW2 : 1 + 1 + width α + Nat.clog 2 (Nat.card I) ≤ 2 * W := by dsimp [W]; omega
  have h1 : 4096 * Nat.card I * (1 + Nat.clog 2 (Nat.card I)) ≤ 4096 * N * W := by
    have := Nat.mul_le_mul hI hcl; nlinarith
  have h2 : Nat.card I * (8 * (Nat.clog 2 (Nat.card I) + 1)) ≤ 8 * N * W := by
    have := Nat.mul_le_mul hI (show Nat.clog 2 (Nat.card I) + 1 ≤ W by dsimp [W]; omega)
    nlinarith
  have h3 : 2 ^ shield 1000000 * (1 + 2) ^ 8 * N * (1 + 1 + width α + Nat.clog 2 (Nat.card I)) ≤
      2 ^ shield 1000000 * 3 ^ 8 * 2 * (N * W) := by
    have := Nat.mul_le_mul_left (2 ^ shield 1000000 * 3 ^ 8 * N) hW2
    nlinarith
  have hc : 4096 + 8 + 2 ^ shield 1000000 * 3 ^ 8 * 2 ≤ 2 ^ shield 1000100 := by
    have hsub : 4096 + 8 ≤ 2 ^ shield 1000000 := le_pow_shield 13 (by norm_num) (by omega)
    have hmul : (1 + 3 ^ 8 * 2) * 2 ^ shield 1000000 ≤ 2 ^ shield 1000100 :=
      mul_pow_shield_le (d := 15) (by norm_num) (by omega)
    nlinarith
  have hfinal := Nat.mul_le_mul_right (N * W) hc
  dsimp [N, W] at h1 h2 h3 hfinal ⊢
  nlinarith

lemma pack_gates [Finite I] [Bus α] [Finite (Bus.Pin α)] :
    Gates (fun p : (I → Prop) × (I → α) => pack p.1 p.2) (compactCost I α) := by
  let nbits := Nat.clog 2 (Nat.card I) + 1
  have hpow : Nat.card I < 2 ^ nbits := by
    have hp := Nat.le_pow_clog (by decide : 1 < 2) (Nat.card I)
    have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self (Nat.clog 2 (Nat.card I)))
    dsimp [nbits]; omega
  have hpop : Cost (.own ((I → Prop) × (I → α))) (fun p => pop p.1)
      (4096 * Nat.card I * (1 + Nat.clog 2 (Nat.card I))) :=
    ((Cost.own _).fst.map pop_gates).le (by omega)
  have htot : Cost (.own ((I → Prop) × (I → α))) (fun p => pack p.1 p.2)
      (4096 * Nat.card I * (1 + Nat.clog 2 (Nat.card I)) +
        (Nat.card I * (8 * nbits) + pairCost I Prop α)) := by
    apply hpop.bind
    let D1 := (Deck.own ((I → Prop) × (I → α))).add (fun p => pop p.1)
    have hlast : Cost D1 (fun p => pop p.1) 0 := Cost.last _ _
    have hmask : Cost D1
        (fun p => fun i : I => (Finite.equivFin I i).val < pop p.1)
        (Nat.card I * (8 * nbits)) := by
      apply Cost.piConst
      intro i
      exact (Cost.ltN nbits
        (D := D1)
        (x := fun _ => (Finite.equivFin I i).val)
        (y := fun p => pop p.1)
        (fun _ => lt_trans (Finite.equivFin I i).isLt hpow)
        (fun p => lt_of_le_of_lt (pop_le p.1) hpow)
        (Cost.const D1 ((Finite.equivFin I i).val))
        hlast).le (by omega)
    let fscat (p : (I → Prop) × (I → α)) : I → α :=
      scatterColor p.1 (fun i => (Finite.equivFin I i).val < pop p.1) p.2
    have hscat : Cost D1
        fscat (Nat.card I * (8 * nbits) + pairCost I Prop α) := by
      have hp0 : Cost D1 id 0 := (Cost.own ((I → Prop) × (I → α))).weaken (fun p => pop p.1)
      have hmap := (hp0.fst.pair (hmask.pair hp0.snd)).map scatterColor_gates
      exact hmap.le (by simp only [zero_add, add_zero, le_rfl])
    rw [← add_zero (Nat.card I * (8 * nbits) + pairCost I Prop α)]
    apply hscat.bind
    exact Cost.piZero (fun i : Fin (Nat.card I) =>
      (Cost.last D1 fscat).eval ((Finite.equivFin I).symm i))
  exact htot.le (by dsimp [nbits]; linarith [pairCost_prop_le_compactCost (I := I) (α := α)])

lemma unpack_gates [Finite I] [Bus α] [Finite (Bus.Pin α)] :
    Gates (fun p : (I → Prop) × (Fin (Nat.card I) → α) => unpack p.1 p.2) (compactCost I α) := by
  let nbits := Nat.clog 2 (Nat.card I) + 1
  have hpow : Nat.card I < 2 ^ nbits := by
    have hp := Nat.le_pow_clog (by decide : 1 < 2) (Nat.card I)
    have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self (Nat.clog 2 (Nat.card I)))
    dsimp [nbits]; omega
  have hpop : Cost (.own ((I → Prop) × (Fin (Nat.card I) → α))) (fun p => pop p.1)
      (4096 * Nat.card I * (1 + Nat.clog 2 (Nat.card I))) :=
    ((Cost.own _).fst.map pop_gates).le (by omega)
  have htot : Cost (.own ((I → Prop) × (Fin (Nat.card I) → α))) (fun p => unpack p.1 p.2)
      (4096 * Nat.card I * (1 + Nat.clog 2 (Nat.card I)) +
        (Nat.card I * (8 * nbits) + pairCost I Prop α)) := by
    apply hpop.bind
    let D1 := (Deck.own ((I → Prop) × (Fin (Nat.card I) → α))).add (fun p => pop p.1)
    have hlast : Cost D1 (fun p => pop p.1) 0 := Cost.last _ _
    have hmask : Cost D1
        (fun p => fun i : I => (Finite.equivFin I i).val < pop p.1)
        (Nat.card I * (8 * nbits)) := by
      apply Cost.piConst
      intro i
      exact (Cost.ltN nbits
        (D := D1)
        (x := fun _ => (Finite.equivFin I i).val)
        (y := fun p => pop p.1)
        (fun _ => lt_trans (Finite.equivFin I i).isLt hpow)
        (fun p => lt_of_le_of_lt (pop_le p.1) hpow)
        (Cost.const D1 ((Finite.equivFin I i).val))
        hlast).le (by omega)
    have hp0 : Cost D1 id 0 := (Cost.own ((I → Prop) × (Fin (Nat.card I) → α))).weaken (fun p => pop p.1)
    have hpull : Cost D1
        (fun p => fun i : I => p.2 (Finite.equivFin I i)) 0 :=
      Cost.piZero (fun i => hp0.snd.eval (Finite.equivFin I i))
    have hmap := (hp0.fst.pair (hmask.pair hpull)).map gatherColor_gates
    exact hmap.le (by simp only [zero_add, add_zero, le_rfl])
  exact htot.le (by dsimp [nbits]; linarith [pairCost_prop_le_compactCost (I := I) (α := α)])

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Radix
