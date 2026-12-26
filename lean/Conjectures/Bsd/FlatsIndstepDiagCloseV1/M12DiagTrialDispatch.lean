import Mathlib
import Conjectures.Bsd.FlatsIndstepDiagCloseV1.M11DiagMachinePanelArchivePlant

/-!
Diag Trial and Dispatch for `FlatsIndstepDiagCloseV1`.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/HeckeWeil/Flats/Diag/{Trial,Dispatch}.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.FlatsIndstepDiagCloseV1

open scoped Classical
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.PatchUpperFaithfulV3.V3

namespace Diag

/-! ### Trial (`Diag/Trial.lean`) -/

def input {c : Scale} (m : c.Cmd) (x : c.Exterior) (z : c.Scratch) : c.Tick → c.Input :=
  fun t => (m.setting t, m.socket x z t)

def weight {c : Scale} (f : (c.Tick → c.Input) → ℚ) (x : c.Exterior) (m : c.Cmd) : ℚ :=
  2 ^ m.exponent.val * ∑ z, f (input m x z)

lemma shellExp_add_fastExp_le_graphExp (c : Scale) :
    c.shellExp + c.fastExp ≤ c.graphExp := by
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  unfold Scale.shellExp Scale.fastExp Scale.graphExp
  rw [shield_eq, shield_eq, ScaleAux.E_pow2 c, c.r_eq, c.s_eq, ← pow_mul, ← pow_mul, ← pow_mul,
    mul_comm c.R 3, mul_comm c.S 300, mul_comm c.S 400, ← pow_add, ← pow_add, ← pow_add]
  have h1 : 2 ^ (3 * c.R + (c.dT + (c.h + 10000 * c.dp - 4 * c.S))) ≤
      2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) + 400 * c.S - 1) :=
    ScaleAux.two_pow_le_two_pow_iff (by omega)
  have h2 : 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) + 300 * c.S) ≤
      2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) + 400 * c.S - 1) :=
    ScaleAux.two_pow_le_two_pow_iff (by omega)
  have hsum : 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) + 400 * c.S - 1) +
      2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) + 400 * c.S - 1) =
      2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) + 400 * c.S) := by
    rw [← two_mul, ← pow_succ', show c.dT + (c.h + 10000 * c.dp - 4 * c.S) + 400 * c.S - 1 + 1 =
      c.dT + (c.h + 10000 * c.dp - 4 * c.S) + 400 * c.S by omega]
  omega

def addIndex (c : Scale) (a : Signed c.shellExp) (b : Signed c.fastExp) : c.GraphIndex :=
  ⟨a.val + b.val, (Int.natAbs_add_le _ _).trans
    ((Nat.add_le_add a.bound b.bound).trans (shellExp_add_fastExp_le_graphExp c))⟩

lemma two_graphExp_add_one_le (c : Scale) : 2 * c.graphExp + 1 ≤ 2 ^ (2 * c.h) := by
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  unfold Scale.graphExp
  rw [shield_eq, ScaleAux.E_pow2 c, c.s_eq, ← pow_mul, mul_comm c.S 400, ← pow_add]
  have hp : 1 ≤ 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) + 400 * c.S) :=
    pow_pos (by decide : 0 < 2) _
  calc 2 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) + 400 * c.S) + 1
      ≤ 4 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) + 400 * c.S) := by omega
    _ = 2 ^ (2 + (c.dT + (c.h + 10000 * c.dp - 4 * c.S) + 400 * c.S)) := by rw [pow_add]; ring
    _ ≤ 2 ^ (2 * c.h) := ScaleAux.two_pow_le_two_pow_iff (by omega)

lemma addIndex_cost {c : Scale} :
    Gates (fun p : Signed c.shellExp × Signed c.fastExp => addIndex c p.1 p.2) (c.E / c.H) := by
  let S := Signed c.shellExp × Signed c.fastExp
  let D0 := Deck.own S
  have hsf := shellExp_add_fastExp_le_graphExp c
  have h2g := two_graphExp_add_one_le c
  have ha : Cost D0 (fun p : S => (Signed.equiv c.shellExp p.1).val) 0 :=
    CostAux.fin_val (CostAux.fst (CostAux.own S))
  have hb : Cost D0 (fun p : S => (Signed.equiv c.fastExp p.2).val) 0 :=
    CostAux.fin_val (CostAux.snd (CostAux.own S))
  let off : ℕ := c.graphExp - c.shellExp - c.fastExp
  have hspA : span (fun p : S => (Signed.equiv c.shellExp p.1).val) ≤ 2 * c.h :=
    span_le_of_lt (fun p => (Signed.equiv c.shellExp p.1).isLt.trans_le
      ((by omega : 2 * c.shellExp + 1 ≤ 2 * c.graphExp + 1).trans h2g))
  have hspB : span (fun p : S => (Signed.equiv c.fastExp p.2).val) ≤ 2 * c.h :=
    span_le_of_lt (fun p => (Signed.equiv c.fastExp p.2).isLt.trans_le
      ((by omega : 2 * c.fastExp + 1 ≤ 2 * c.graphExp + 1).trans h2g))
  have hspOff : span (fun _ : S => off) ≤ 2 * c.h :=
    span_le_of_lt (fun _ => (by omega : off < 2 * c.graphExp + 1).trans_le h2g)
  have h1 : Cost D0 (fun p : S => (Signed.equiv c.shellExp p.1).val +
      (Signed.equiv c.fastExp p.2).val) (32 * c.h) :=
    CostAux.le (CostAux.addNat ha hb) (by omega)
  have hsp1 : span (fun p : S => (Signed.equiv c.shellExp p.1).val +
      (Signed.equiv c.fastExp p.2).val) ≤ 2 * c.h :=
    span_le_of_lt (fun p => by
      have haLt := (Signed.equiv c.shellExp p.1).isLt
      have hbLt := (Signed.equiv c.fastExp p.2).isLt
      exact (by omega : (Signed.equiv c.shellExp p.1).val + (Signed.equiv c.fastExp p.2).val <
        2 * c.graphExp + 1).trans_le h2g)
  have h2 : Cost D0 (fun p : S => (Signed.equiv c.shellExp p.1).val +
      (Signed.equiv c.fastExp p.2).val + off) (64 * c.h) :=
    CostAux.le (CostAux.addNat h1 (CostAux.const D0 off)) (by omega)
  have hlt : ∀ p : S, (Signed.equiv c.shellExp p.1).val +
      (Signed.equiv c.fastExp p.2).val + off < 2 * c.graphExp + 1 := fun p => by
    have haLt := (Signed.equiv c.shellExp p.1).isLt
    have hbLt := (Signed.equiv c.fastExp p.2).isLt
    omega
  have hfin : Cost D0 (fun p : S => (⟨(Signed.equiv c.shellExp p.1).val +
      (Signed.equiv c.fastExp p.2).val + off, hlt p⟩ : Fin (2 * c.graphExp + 1))) (64 * c.h) :=
    CostAux.fin hlt h2
  have hcongr : Cost D0 (fun p : S => Signed.equiv c.graphExp (addIndex c p.1 p.2)) (64 * c.h) := by
    refine CostAux.congr hfin (fun p => ?_)
    apply Fin.ext
    simp only [Signed.equiv, addIndex, Equiv.coe_fn_mk, off]
    have haB := p.1.bound
    have hbB := p.2.bound
    omega
  have h64 : 64 * c.h ≤ c.E / c.H := by
    have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
    have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
    have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
    have hdH := c.dH_eq
    rw [E_div_H_pow2 c]
    calc 64 * c.h = 2 ^ 6 * 2 ^ (10000 * c.dp) := by rw [ScaleAux.h_pow2 c]; ring
      _ = 2 ^ (6 + 10000 * c.dp) := (pow_add 2 _ _).symm
      _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
  exact CostAux.le hcongr h64

structure Engine {c : Scale} (f : c.Fast) where
  k : ℕ
  size : k ≤ c.fastCost
  judge : ((Bits f.b × (Batch c → c.Input)) × Bits k) → SignType
  gates : Gates judge c.fastCost
  valid : ∀ s, f.localSum s = ∑ w, (judge (s, w) : ℚ)

lemma engine {c : Scale} (f : c.Fast) : Nonempty (Engine f) := by
  obtain ⟨k, h, judge, hg, hv⟩ := f.cheap
  exact ⟨⟨k, h, judge, hg, hv⟩⟩

def rest {c : Scale} (f : c.Fast) : c.FastInst f.b :=
  ⟨⟨0, by simp⟩, fun _ _ => false, fun _ _ => ⟨0, ScaleAux.T_pos c⟩⟩

def trial {c : Scale} {f : c.Fast} (e : Engine f) (p : Software c) (x : c.Exterior)
    (j : c.GraphIndex) (d : Base c) (z : c.Scratch) (a : Bits f.a) (w : Bits e.k)
    (i : Col c) : SignType :=
  let ctrl := control d
  let ok := checkColumn d i (stripeOf p i)
  let opt := f.inst a
  let t := opt.getD (rest f)
  let y := hydrate x z (pullFields d (t.read i))
  if (ok ∧ ctrl.1) ∧ opt.isSome ∧ j = addIndex c ctrl.2 t.exponent then
    e.judge ((t.code i, y), w)
  else 0

abbrev Witness {c : Scale} {f : c.Fast} (e : Engine f) :=
  Base c × c.Scratch × Bits f.a × (c.Lane → Bits e.k)

def runTrial {c : Scale} {f : c.Fast} (e : Engine f) (p : Software c) (x : c.Exterior)
    (j : c.GraphIndex) (w : Witness e) : ℚ :=
  ∏ l, (trial e p x j w.1 w.2.1 w.2.2.1 (w.2.2.2 l) (laneCode c l) : ℚ)

lemma prod_guard {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (g : ι → SignType) :
    (∏ i, ((if p i then g i else 0 : SignType) : ℚ)) =
      if ∀ i, p i then ∏ i, (g i : ℚ) else 0 := by
  split
  · rename_i h; simp [h]
  · rename_i h
    obtain ⟨i, hi⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [ite_eq_right hi]; simp

lemma trial_total {c : Scale} {f : c.Fast} (e : Engine f) (p : Software c) (x : c.Exterior) :
    (∑ j : c.GraphIndex, 2 ^ j.val * ∑ w, runTrial e p x j w) =
      machine p (weight f.eval x) := by
  have form (d : Base c) (z : c.Scratch) (a : Bits f.a)
      (w : c.Lane → Bits e.k) (j : c.GraphIndex) :
      runTrial e p x j (d, z, a, w) =
        let t := (f.inst a).getD (rest f)
        if runs p d ∧ (f.inst a).isSome ∧
            j = addIndex c (command d).exponent t.exponent then
          ∏ l,
            (e.judge ((t.code (laneCode c l),
              input (command d) x z ∘ t.read (laneCode c l)), w l) : ℚ)
        else 0 := by
    simp only [runTrial, trial]
    rw [prod_guard]
    have hcc : (∀ l : c.Lane, checkColumn d (laneCode c l) (stripeOf p (laneCode c l))) ↔ Sat p d :=
      checkColumn_iff p d
    simp only [forall_and, forall_const, hcc, runs]
    congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Witness, Fintype.sum_prod_type, form]
  unfold machine
  apply Finset.sum_congr rfl
  intro d _
  by_cases ok : runs p d
  case neg => simp [ok]
  rw [ite_eq_left ok]
  simp only [weight, Scale.Fast.eval, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro z _
  apply Finset.sum_congr rfl; intro a _
  cases hia : f.inst a with
  | none => simp
  | some t =>
    simp [ok, addIndex]
    rw [← Finset.mul_sum, ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    apply congrArg (_ * ·)
    rw [← (laneCode c).prod_comp (fun i =>
      f.localSum (t.code i, input (command d) x z ∘ t.read i))]
    simp_rw [e.valid]
    rw [Fintype.prod_sum]

/-! ### Dispatch (`Diag/Dispatch.lean`) -/

abbrev Guesses {c : Scale} {f : c.Fast} (e : Engine f) :=
  Row c ⊕ Hidden c ⊕ Fin e.k ⊕ Option (Fin f.a)

abbrev Here {c : Scale} {f : c.Fast} (e : Engine f) := View c (Guesses e)

def bitDB {c : Scale} {f : c.Fast} (e : Engine f) (s : Here e) : Row c → Bool :=
  fun i => advice s (.inl i)

def bitHidden {c : Scale} {f : c.Fast} (e : Engine f) (s : Here e) : Hidden c → Bool :=
  fun i => advice s (.inr (.inl i))

def bitLocal {c : Scale} {f : c.Fast} (e : Engine f) (s : Here e) : Bits e.k :=
  fun i => advice s (.inr (.inr (.inl i)))

def modeBits {c : Scale} {f : c.Fast} (e : Engine f) (a : Guesses e → Bool) : Bool × Bits f.a :=
  (a (.inr (.inr (.inr none))), fun i => a (.inr (.inr (.inr (some i)))))

def broadcast {c : Scale} {f : c.Fast} (e : Engine f) (s : Here e) : Bool × Bits f.a :=
  modeBits e (s.1.2.2 0)

lemma fastPublic_le (c : Scale) : c.fastPublic ≤ 2 ^ (100000 * c.dT) := by
  unfold Scale.fastPublic
  rw [shield_eq, c.T_eq, ← pow_mul, mul_comm c.dT 100000]

lemma fastCost_eq (c : Scale) : c.fastCost = c.E / c.H * c.s ^ 300 := by
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  unfold Scale.fastCost Scale.fastExp
  rw [E_div_H_pow2 c, shield_eq, ScaleAux.E_pow2 c, c.s_eq, c.H_eq, ← pow_mul, mul_comm c.S 300,
    ← pow_add, Nat.pow_div (by omega) (by decide), ← pow_add]
  congr 1; omega

lemma fastPublic_mul_H_le (c : Scale) : 2 ^ 10 * (1 + c.H) * (c.fastPublic + c.dH) ≤ c.E / c.H := by
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  have h1H : 1 + c.H ≤ 2 ^ (c.dH + 1) := by
    rw [c.H_eq, pow_succ, mul_two]
    have := pow_pos (by decide : 0 < 2) c.dH; omega
  have hfp : c.fastPublic + c.dH ≤ 2 ^ (100001 * c.dT) := by
    have h1 := fastPublic_le c
    have h2 : c.dH ≤ 2 ^ (100000 * c.dT) :=
      (Nat.lt_two_pow_self (n := c.dH)).le.trans (ScaleAux.two_pow_le_two_pow_iff (by omega))
    calc c.fastPublic + c.dH ≤ 2 ^ (100000 * c.dT) + 2 ^ (100000 * c.dT) := Nat.add_le_add h1 h2
      _ = 2 ^ (100000 * c.dT + 1) := by rw [pow_succ, mul_two]
      _ ≤ 2 ^ (100001 * c.dT) := ScaleAux.two_pow_le_two_pow_iff (by omega)
  rw [E_div_H_pow2 c]
  calc 2 ^ 10 * (1 + c.H) * (c.fastPublic + c.dH)
      ≤ 2 ^ 10 * 2 ^ (c.dH + 1) * 2 ^ (100001 * c.dT) := by gcongr
    _ = 2 ^ (10 + (c.dH + 1) + 100001 * c.dT) := by simp only [← pow_add]
    _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)

lemma broadcast_cost {c : Scale} {f : c.Fast} (u : c.Unlane) (e : Engine f) :
    Cost (start u (plaza c) (Guesses e)) (broadcast e) (c.E / c.H) := by
  let D0 := start u (plaza c) (Guesses e)
  have hdat : Cost D0 (fun (t : Here e) (_ : Unit) => modeBits e (advice t)) 0 := by
    have hmb : Cost D0 (fun t : Here e => modeBits e (advice t)) 0 := by
      have h1 : Cost D0 (fun t : Here e => advice t (.inr (.inr (.inr none)))) 0 :=
        CostAux.eval (advice_free u (plaza c)) _
      have h2 : Cost D0 (fun (t : Here e) (i : Fin f.a) => advice t (.inr (.inr (.inr (some i))))) 0 := by
        have hpi : Cost D0 (fun (t : Here e) (i : Fin f.a) => advice t (.inr (.inr (.inr (some i)))))
            (∑ _i : Fin f.a, 0) :=
          CostAux.pi fun i => CostAux.eval (advice_free u (plaza c)) _
        exact CostAux.le hpi (by simp)
      exact CostAux.pair h1 h2
    have hpi : Cost D0 (fun (t : Here e) (_ : Unit) => modeBits e (advice t)) (∑ _u : Unit, 0) :=
      CostAux.pi fun _ => hmb
    exact CostAux.le hpi (by simp)
  have hreq : Cost D0 (fun (_ : Here e) (_ : Unit) => ((), laneCode c 0)) 0 :=
    CostAux.const D0 _
  have hg := gather_cost hdat hreq
  have heval := CostAux.eval hg ()
  refine CostAux.congr (CostAux.le heval ?_) (fun s => by simp [gather, broadcast, advice])
  unfold gatherPrice
  rw [shield_eq, zero_add, zero_add, Nat.card_unique, width_unit, zero_add,
    width_prod, width_bool, width_fun, width_bool, Nat.card_fin, mul_one]
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  have hclog2 : Nat.clog 2 (1 + 1) = 1 := by decide
  rw [hclog2]
  have h1 : 1 + c.dH + 1 ≤ 2 ^ (10002 * c.dp) := by
    have : 1 + c.dH + 1 ≤ c.h := by omega
    rw [ScaleAux.h_pow2 c] at this
    exact this.trans (ScaleAux.two_pow_le_two_pow_iff (by omega))
  have h2 : 1 + c.dH + 1 + (1 + f.a) ≤ 2 ^ (100002 * c.dT) := by
    have hfa := f.a_le.trans (fastPublic_le c)
    have hdh : 1 + c.dH + 1 + 1 ≤ 2 ^ (100000 * c.dT) :=
      (Nat.lt_two_pow_self (n := 1 + c.dH + 1 + 1)).le.trans (ScaleAux.two_pow_le_two_pow_iff (by omega))
    calc 1 + c.dH + 1 + (1 + f.a) ≤ 2 ^ (100000 * c.dT) + 2 ^ (100000 * c.dT) := by omega
      _ = 2 ^ (100000 * c.dT + 1) := by rw [pow_succ, mul_two]
      _ ≤ 2 ^ (100002 * c.dT) := ScaleAux.two_pow_le_two_pow_iff (by omega)
  rw [E_div_H_pow2 c]
  calc 2 ^ 400 * (1 + (1 + 1)) * (1 + c.dH + 1) ^ 3 * (1 + c.dH + 1 + (1 + f.a))
      ≤ 2 ^ 400 * 2 ^ 2 * (2 ^ (10002 * c.dp)) ^ 3 * 2 ^ (100002 * c.dT) := by gcongr; decide
    _ = 2 ^ (400 + 2 + 3 * (10002 * c.dp) + 100002 * c.dT) := by
        rw [← pow_mul, mul_comm (10002 * c.dp) 3]; simp only [← pow_add]
    _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)

def echo {c : Scale} (u : c.Unlane) (x : c.Exterior) (l : c.Lane) : Prop :=
  ∀ i, rails u x (false, i) l = rails u x (true, i) l

def echoAll {c : Scale} (u : c.Unlane) (x : c.Exterior) : ℚ :=
  if ∀ l, echo u x l then 1 else 0

def dispatch {c : Scale} {f : c.Fast} (u : c.Unlane) (e : Engine f) (s : Here e) : SignType :=
  let m := broadcast e s
  if m.1 then
    if modeBits e (advice s) = m then
      trial e (software u s.1.1) s.1.1 (phase s)
        (tableOf (bitDB e) s.1) (back u (bitHidden e) s.1) m.2 (bitLocal e s) (pid s)
    else 0
  else
    if advice s = (fun _ => false) ∧ phase s = default ∧ echo u s.1.1 s.2 then 1 else 0

private lemma tracks_le_E_div_H (c : Scale) : tracks c ≤ c.E / c.H := by
  have hlen := (length_bound c).1
  unfold length at hlen
  exact (Nat.le_div_iff_mul_le (ScaleAux.H_pos c)).mpr hlen

private lemma echo_cost {c : Scale} {f : c.Fast} (u : c.Unlane) (e : Engine f) :
    Cost (start u (plaza c) (Guesses e)) (fun s => echo u s.1.1 s.2) (c.E / c.H * c.s) := by
  let D0 := start u (plaza c) (Guesses e)
  have hpi : Cost D0 (fun (s : Here e) (i : Fin c.k) =>
      rails u s.1.1 (false, i) s.2 = rails u s.1.1 (true, i) s.2)
      (∑ _i : Fin c.k, (2 * width (Bits (tracks c)))) :=
    CostAux.pi fun i => by
      have h1 := CostAux.map (CostAux.pair (rails_cost (Guesses e) u (false, i))
        (rails_cost (Guesses e) u (true, i))) (GatesAux.eq_pin (α := Bits (tracks c)))
      exact CostAux.le h1 (by omega)
  have hall := CostAux.map hpi (GatesAux.allFin (ι := Fin c.k))
  refine CostAux.le hall ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    width_fun, width_bool, Nat.card_fin, mul_one]
  have htr := tracks_le_E_div_H c
  have hEH : 1 ≤ c.E / c.H := by rw [E_div_H_pow2 c]; exact pow_pos (by decide : 0 < 2) _
  have h3k := k_mul_le_s c 3 (by decide)
  calc c.k * (2 * tracks c) + c.k ≤ c.k * (2 * (c.E / c.H)) + c.k * (c.E / c.H) := by nlinarith
    _ = c.E / c.H * (3 * c.k) := by ring
    _ ≤ c.E / c.H * c.s := Nat.mul_le_mul_left _ h3k

private lemma card_guesses_le (c : Scale) {f : c.Fast} (e : Engine f) :
    Nat.card (Guesses e) ≤ c.E / c.H * c.s ^ 305 := by
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  have hopt : Nat.card (Option (Fin f.a)) = f.a + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
  simp only [Guesses, Row, Hidden, Nat.card_sum, Nat.card_prod, Nat.card_fin, hopt]
  have hrow : rows c ≤ c.E / c.H := by
    rw [rows_pow2 c, E_div_H_pow2 c]; exact ScaleAux.two_pow_le_two_pow_iff (by omega)
  have hhid : c.pageCount * privatePer c ≤ c.E / c.H * c.s := by
    calc c.pageCount * privatePer c ≤ c.pageCount * per c :=
          Nat.mul_le_mul_left _ (privatePer_le_per c)
      _ ≤ 2 * c.k * (c.E / c.H) := pageCount_mul_per_le c
      _ = c.E / c.H * (2 * c.k) := by ring
      _ ≤ c.E / c.H * c.s := Nat.mul_le_mul_left _ (k_mul_le_s c 2 (by decide))
  have hek : e.k ≤ c.E / c.H * c.s ^ 300 := by rw [← fastCost_eq c]; exact e.size
  have hfa : f.a + 1 ≤ c.E / c.H := by
    have h1 := fastPublic_mul_H_le c
    have h2 := f.a_le
    have hH := ScaleAux.H_pos c
    nlinarith
  have hs1 : 1 ≤ c.s := ScaleAux.s_pos c
  have hs2 : 4 ≤ c.s := by
    rw [c.s_eq]; exact (by decide : 4 = 2 ^ 2).trans_le (ScaleAux.two_pow_le_two_pow_iff (by omega))
  have h1 : 1 ≤ c.s ^ 300 := Nat.one_le_pow _ _ hs1
  have h2 : c.s ≤ c.s ^ 300 := by
    calc c.s = c.s ^ 1 := (pow_one c.s).symm
      _ ≤ c.s ^ 300 := Nat.pow_le_pow_right hs1 (by decide)
  have h3 : 4 * c.s ^ 300 ≤ c.s ^ 305 := by
    calc 4 * c.s ^ 300 ≤ c.s * c.s ^ 300 := Nat.mul_le_mul_right _ hs2
      _ = c.s ^ 301 := (pow_succ' c.s 300).symm
      _ ≤ c.s ^ 305 := Nat.pow_le_pow_right hs1 (by decide)
  calc rows c + (c.pageCount * privatePer c + (e.k + (f.a + 1)))
      ≤ c.E / c.H * c.s ^ 300 + (c.E / c.H * c.s ^ 300 + (c.E / c.H * c.s ^ 300 + c.E / c.H * c.s ^ 300)) := by
        have hEH1 : c.E / c.H ≤ c.E / c.H * c.s ^ 300 := Nat.le_mul_of_pos_right _ (by omega)
        have hEHs : c.E / c.H * c.s ≤ c.E / c.H * c.s ^ 300 := Nat.mul_le_mul_left _ h2
        omega
    _ = c.E / c.H * (4 * c.s ^ 300) := by ring
    _ ≤ c.E / c.H * c.s ^ 305 := Nat.mul_le_mul_left _ h3

private lemma width_fastInst_le (c : Scale) (b : ℕ) (hb : b ≤ c.fastPublic) :
    width (c.FastInst b) ≤ c.E / c.H / 64 := by
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  have hW : width (c.FastInst b) =
      width (Signed c.fastExp) + (c.H * b + c.H * (c.T / c.H * c.dT)) := by
    change width (Signed c.fastExp × (Fin c.H → Bits b) × (Fin c.H → Fin (c.T / c.H) → Fin c.T)) = _
    rw [width_prod, width_prod, width_fun (ι := Fin c.H) (α := Bits b),
      width_fun (ι := Fin c.H) (α := Fin (c.T / c.H) → Fin c.T),
      width_fun (ι := Fin b) (α := Bool), width_bool,
      width_fun (ι := Fin (c.T / c.H)) (α := Fin c.T), width_fin,
      Nat.card_fin, Nat.card_fin, Nat.card_fin, mul_one, c.T_eq, Nat.clog_pow 2 _ (by decide)]
  rw [hW]
  have hw1 : width (Signed c.fastExp) ≤ 2 * c.h := by
    rw [SignedAux.width_eq]
    apply ScaleAux.clog_le_of_le_pow
    have hfg := shellExp_add_fastExp_le_graphExp c
    exact (by omega : 2 * c.fastExp + 1 ≤ 2 * c.graphExp + 1).trans (two_graphExp_add_one_le c)
  have hEH64 : c.E / c.H / 64 = 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH - 6) := by
    rw [E_div_H_pow2 c, show (64 : ℕ) = 2 ^ 6 by decide, Nat.pow_div (by omega) (by decide)]
  rw [hEH64]
  have h1 : width (Signed c.fastExp) ≤ 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH - 8) := by
    calc width (Signed c.fastExp) ≤ 2 * c.h := hw1
      _ = 2 ^ (1 + 10000 * c.dp) := by rw [ScaleAux.h_pow2 c, pow_add, pow_one]
      _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
  have h2 : c.H * b ≤ 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH - 8) := by
    calc c.H * b ≤ 2 ^ c.dH * 2 ^ (100000 * c.dT) := by
          rw [c.H_eq]; exact Nat.mul_le_mul_left _ (hb.trans (fastPublic_le c))
      _ = 2 ^ (c.dH + 100000 * c.dT) := (pow_add 2 _ _).symm
      _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
  have h3 : c.H * (c.T / c.H * c.dT) ≤ 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH - 8) := by
    have hHT : c.H * (c.T / c.H) = c.T := by
      rw [T_div_H_pow2 c, c.H_eq, ← pow_add, show c.dH + (c.dT - c.dH) = c.dT by omega, c.T_eq]
    calc c.H * (c.T / c.H * c.dT) = c.T * c.dT := by rw [← mul_assoc, hHT]
      _ ≤ 2 ^ c.dT * 2 ^ c.dT := by
          rw [c.T_eq]; exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le)
      _ = 2 ^ (c.dT + c.dT) := (pow_add 2 _ _).symm
      _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
  have h4 : 4 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH - 8) =
      2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH - 6) := by
    calc 4 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH - 8)
        = 2 ^ 2 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH - 8) := by ring
      _ = 2 ^ (2 + (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH - 8)) := (pow_add 2 _ _).symm
      _ = _ := by congr 1; omega
  omega

private lemma bitDB_cost {c : Scale} {f : c.Fast} (u : c.Unlane) (e : Engine f) :
    Cost (deckAdd (start u (plaza c) (Guesses e)) (broadcast e)) (bitDB e) 0 := by
  have hpi : Cost (deckAdd (start u (plaza c) (Guesses e)) (broadcast e)) (bitDB e) (∑ _r : Row c, 0) :=
    CostAux.pi fun r => CostAux.eval (CostAux.weaken (advice_free u (plaza c)) (broadcast e)) (Sum.inl r)
  exact CostAux.le hpi (by simp)

private lemma bitHidden_cost {c : Scale} {f : c.Fast} (u : c.Unlane) (e : Engine f) :
    Cost (deckAdd (start u (plaza c) (Guesses e)) (broadcast e)) (bitHidden e) 0 := by
  have hpi : Cost (deckAdd (start u (plaza c) (Guesses e)) (broadcast e)) (bitHidden e) (∑ _h : Hidden c, 0) :=
    CostAux.pi fun h => CostAux.eval (CostAux.weaken (advice_free u (plaza c)) (broadcast e)) (Sum.inr (Sum.inl h))
  exact CostAux.le hpi (by simp)

private lemma bitLocal_cost {c : Scale} {f : c.Fast} (u : c.Unlane) (e : Engine f) :
    Cost (deckAdd (start u (plaza c) (Guesses e)) (broadcast e)) (bitLocal e) 0 := by
  have hpi : Cost (deckAdd (start u (plaza c) (Guesses e)) (broadcast e)) (bitLocal e) (∑ _k : Fin e.k, 0) :=
    CostAux.pi fun k => CostAux.eval (CostAux.weaken (advice_free u (plaza c)) (broadcast e)) (Sum.inr (Sum.inr (Sum.inl k)))
  exact CostAux.le hpi (by simp)

private def trialInst {c : Scale} {f : c.Fast} (e : Engine f) (s : Here e) : c.FastInst f.b :=
  (f.inst (broadcast e s).2).getD (rest f)

private lemma trialInst_cost {c : Scale} {f : c.Fast} (u : c.Unlane) (e : Engine f) :
    Cost (deckAdd (start u (plaza c) (Guesses e)) (broadcast e)) (trialInst e) (2 * (c.E / c.H)) := by
  let D1 := deckAdd (start u (plaza c) (Guesses e)) (broadcast e)
  have hm2 : Cost D1 (fun s => (broadcast e s).2) 0 := CostAux.snd (CostAux.last _ (broadcast e))
  have hopt : Cost D1 (fun s => f.inst (broadcast e s).2) c.fastPublic :=
    CostAux.le (CostAux.map hm2 f.gates) (by omega)
  have ht := CostAux.map (CostAux.pair hopt (CostAux.const D1 (rest f))) GatesAux.getD
  refine CostAux.le ht ?_
  have hfpH := fastPublic_mul_H_le c
  have hwFI := width_fastInst_le c f.b f.b_le
  have hH := ScaleAux.H_pos c
  have hfp : c.fastPublic ≤ c.E / c.H := by nlinarith
  omega

private lemma trial_cond1_cost {c : Scale} {f : c.Fast} (u : c.Unlane) (e : Engine f) :
    Cost (deckAdd (deckAdd (start u (plaza c) (Guesses e)) (broadcast e)) (trialInst e))
      (fun s =>
        checkColumn (tableOf (bitDB e) s.1) (pid s) (stripeOf (software u s.1.1) (pid s)) ∧
          (control (tableOf (bitDB e) s.1)).1 = true)
      (4 * (c.E / c.H)) := by
  let D1 := deckAdd (start u (plaza c) (Guesses e)) (broadcast e)
  let D2 := deckAdd D1 (trialInst e)
  have hdb : Cost D2 (bitDB e) 0 := CostAux.weaken (bitDB_cost u e) (trialInst e)
  have hsw : Cost D2 (fun s => stripeOf (software u s.1.1) (pid s)) (c.E / c.H) :=
    CostAux.weaken (CostAux.weaken (software_cost (Guesses e) u) (broadcast e)) (trialInst e)
  have hctrl : Cost D2 (fun s => control (tableOf (bitDB e) s.1)) (c.E / c.H) :=
    CostAux.le (control_cost hdb) (by omega)
  have hok : Cost D2 (fun s => checkColumn (tableOf (bitDB e) s.1) (pid s)
      (stripeOf (software u s.1.1) (pid s))) (2 * (c.E / c.H)) :=
    CostAux.le (checkColumn_cost hdb hsw) (by omega)
  have hctrl1 : Cost D2 (fun s => (control (tableOf (bitDB e) s.1)).1 = true) (c.E / c.H) :=
    CostAux.le (CostAux.map (CostAux.fst hctrl) GatesAux.true_eq) (by omega)
  have hEH : 1 ≤ c.E / c.H := by rw [E_div_H_pow2 c]; exact pow_pos (by decide : 0 < 2) _
  exact CostAux.le (CostAux.map (CostAux.pair hok hctrl1) GatesAux.andProp) (by omega)

private lemma trial_isSome_cost {c : Scale} {f : c.Fast} (u : c.Unlane) (e : Engine f) :
    Cost (deckAdd (deckAdd (start u (plaza c) (Guesses e)) (broadcast e)) (trialInst e))
      (fun s => (f.inst (broadcast e s).2).isSome = true) (c.E / c.H) := by
  let D1 := deckAdd (start u (plaza c) (Guesses e)) (broadcast e)
  let D2 := deckAdd D1 (trialInst e)
  have hm2 : Cost D2 (fun s => (broadcast e s).2) 0 :=
    CostAux.weaken (CostAux.snd (CostAux.last _ (broadcast e))) (trialInst e)
  have hopt : Cost D2 (fun s => f.inst (broadcast e s).2) (c.E / c.H) := by
    have h1 := CostAux.map hm2 f.gates
    have hfpH := fastPublic_mul_H_le c; have hH := ScaleAux.H_pos c
    exact CostAux.le h1 (by nlinarith)
  have his : Cost D2 (fun s => (f.inst (broadcast e s).2).isSome) (c.E / c.H) :=
    CostAux.le (CostAux.map hopt (GatesAux.isSome (α := c.FastInst f.b))) (by omega)
  exact CostAux.le (CostAux.map his GatesAux.true_eq) (by omega)

private lemma width_graphIndex_le (c : Scale) : width c.GraphIndex ≤ c.E / c.H := by
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  rw [SignedAux.width_eq]
  have h2 := ScaleAux.clog_le_of_le_pow (two_graphExp_add_one_le c)
  rw [E_div_H_pow2 c]
  calc Nat.clog 2 (2 * c.graphExp + 1) ≤ 2 * c.h := h2
    _ = 2 ^ (1 + 10000 * c.dp) := by rw [ScaleAux.h_pow2 c, pow_add, pow_one]
    _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)

private lemma trial_eqJ_cost {c : Scale} {f : c.Fast} (u : c.Unlane) (e : Engine f) :
    Cost (deckAdd (deckAdd (start u (plaza c) (Guesses e)) (broadcast e)) (trialInst e))
      (fun s => phase s = addIndex c (control (tableOf (bitDB e) s.1)).2 (trialInst e s).exponent)
      (4 * (c.E / c.H)) := by
  let D1 := deckAdd (start u (plaza c) (Guesses e)) (broadcast e)
  let D2 := deckAdd D1 (trialInst e)
  have hdb : Cost D2 (bitDB e) 0 := CostAux.weaken (bitDB_cost u e) (trialInst e)
  have hctrl : Cost D2 (fun s => control (tableOf (bitDB e) s.1)) (c.E / c.H) :=
    CostAux.le (control_cost hdb) (by omega)
  have hte : Cost D2 (fun s => Scale.fastInstEquiv c f.b (trialInst e s)) 0 :=
    CostAux.last D1 (trialInst e)
  have htExp : Cost D2 (fun s => (trialInst e s).exponent) 0 := CostAux.fst hte
  have hai : Cost D2 (fun s => addIndex c (control (tableOf (bitDB e) s.1)).2 (trialInst e s).exponent)
      (2 * (c.E / c.H)) := by
    have h0 := CostAux.map (CostAux.pair (CostAux.snd hctrl) htExp) (addIndex_cost (c := c))
    exact CostAux.congr (CostAux.le h0 (by omega)) (fun _ => rfl)
  have hph : Cost D2 (phase (c := c) (G := Guesses e)) 0 :=
    CostAux.weaken (CostAux.weaken (phase_free u (plaza c)) (broadcast e)) (trialInst e)
  have h1 := CostAux.map (CostAux.pair hph hai) (GatesAux.eq_pin (α := c.GraphIndex))
  have hwG := width_graphIndex_le c
  exact CostAux.congr (CostAux.le h1 (by omega)) (fun _ => rfl)

private lemma trial_cond2_cost {c : Scale} {f : c.Fast} (u : c.Unlane) (e : Engine f) :
    Cost (deckAdd (deckAdd (start u (plaza c) (Guesses e)) (broadcast e)) (trialInst e))
      (fun s =>
        (f.inst (broadcast e s).2).isSome = true ∧
        phase s = addIndex c (control (tableOf (bitDB e) s.1)).2 (trialInst e s).exponent)
      (6 * (c.E / c.H)) := by
  have hEH : 1 ≤ c.E / c.H := by rw [E_div_H_pow2 c]; exact pow_pos (by decide : 0 < 2) _
  exact CostAux.le (CostAux.map (CostAux.pair (trial_isSome_cost u e) (trial_eqJ_cost u e)) GatesAux.andProp) (by omega)

private lemma trial_cond_cost {c : Scale} {f : c.Fast} (u : c.Unlane) (e : Engine f) :
    Cost (deckAdd (deckAdd (start u (plaza c) (Guesses e)) (broadcast e)) (trialInst e))
      (fun s =>
        (checkColumn (tableOf (bitDB e) s.1) (pid s) (stripeOf (software u s.1.1) (pid s)) ∧
          (control (tableOf (bitDB e) s.1)).1) ∧
        (f.inst (broadcast e s).2).isSome ∧
        phase s = addIndex c (control (tableOf (bitDB e) s.1)).2 (trialInst e s).exponent)
      (11 * (c.E / c.H)) := by
  have hEH : 1 ≤ c.E / c.H := by rw [E_div_H_pow2 c]; exact pow_pos (by decide : 0 < 2) _
  exact CostAux.le (CostAux.map (CostAux.pair (trial_cond1_cost u e) (trial_cond2_cost u e)) GatesAux.andProp) (by omega)

private lemma trial_judge_cost {c : Scale} {f : c.Fast} (u : c.Unlane) (e : Engine f) :
    Cost (deckAdd (deckAdd (start u (plaza c) (Guesses e)) (broadcast e)) (trialInst e))
      (fun s => e.judge (((trialInst e s).code (pid s),
        hydrate s.1.1 (back u (bitHidden e) s.1)
          (pullFields (tableOf (bitDB e) s.1) ((trialInst e s).read (pid s)))), bitLocal e s))
      (c.E / c.H * c.s ^ 305) := by
  let D1 := deckAdd (start u (plaza c) (Guesses e)) (broadcast e)
  let D2 := deckAdd D1 (trialInst e)
  have hte : Cost D2 (fun s => Scale.fastInstEquiv c f.b (trialInst e s)) 0 :=
    CostAux.last D1 (trialInst e)
  have htCode : Cost D2 (fun s => (trialInst e s).code) 0 := CostAux.fst (CostAux.snd hte)
  have htRead : Cost D2 (fun s => (trialInst e s).read) 0 := CostAux.snd (CostAux.snd hte)
  have hpid2 : Cost D2 (pid (c := c) (σ := Scene c (Guesses e))) 0 := Slides.pid_cost
  have hfpH := fastPublic_mul_H_le c
  have hcodeI : Cost D2 (fun s => (trialInst e s).code (pid s)) (c.E / c.H) := by
    refine CostAux.le (CostAux.read htCode hpid2) ?_
    rw [zero_add, zero_add, Nat.card_fin, width_fun, width_bool, width_fin, Nat.card_fin, mul_one,
      c.H_eq, Nat.clog_pow 2 _ (by decide), ← c.H_eq]
    have hfb := f.b_le
    calc 64 * (1 + c.H) * (f.b + c.dH) ≤ 2 ^ 10 * (1 + c.H) * (c.fastPublic + c.dH) := by gcongr; decide
      _ ≤ c.E / c.H := hfpH
  have hreadI : Cost D2 (fun s => (trialInst e s).read (pid s)) (c.E / c.H) := by
    refine CostAux.le (CostAux.read htRead hpid2) ?_
    rw [zero_add, zero_add, Nat.card_fin, width_fun, width_fin, width_fin, Nat.card_fin,
      c.T_eq, c.H_eq, Nat.clog_pow 2 _ (by decide), Nat.clog_pow 2 _ (by decide), ← c.T_eq, ← c.H_eq]
    have hTd : c.T / c.H * c.dT ≤ c.fastPublic := by
      have h1 : c.T / c.H ≤ c.T := Nat.div_le_self _ _
      have h2 : c.dT ≤ c.T := by rw [c.T_eq]; exact Nat.lt_two_pow_self.le
      calc c.T / c.H * c.dT ≤ c.T * c.T := Nat.mul_le_mul h1 h2
        _ = c.T ^ 2 := (sq c.T).symm
        _ ≤ c.T ^ shield 100000 := by
            rw [shield_eq]; exact Nat.pow_le_pow_right (ScaleAux.T_pos c) (by decide)
    calc 64 * (1 + c.H) * (c.T / c.H * c.dT + c.dH)
        ≤ 2 ^ 10 * (1 + c.H) * (c.fastPublic + c.dH) := by gcongr; decide
      _ ≤ c.E / c.H := hfpH
  have hdb : Cost D2 (bitDB e) 0 := CostAux.weaken (bitDB_cost u e) (trialInst e)
  have hfr : Cost D2 (front u) 0 := CostAux.weaken (CostAux.weaken (front_free u) (broadcast e)) (trialInst e)
  have hhid : Cost D2 (bitHidden e) 0 := CostAux.weaken (bitHidden_cost u e) (trialInst e)
  have hloc : Cost D2 (bitLocal e) 0 := CostAux.weaken (bitLocal_cost u e) (trialInst e)
  have hpf : Cost D2 (fun s => pullFields (tableOf (bitDB e) s.1) ((trialInst e s).read (pid s)))
      (2 * (c.E / c.H)) :=
    CostAux.le (pullFields_cost hdb hreadI) (by omega)
  have hy : Cost D2 (fun s => hydrate s.1.1 (back u (bitHidden e) s.1)
      (pullFields (tableOf (bitDB e) s.1) ((trialInst e s).read (pid s))))
      (2 * (c.E / c.H) + c.E / c.H * c.s ^ 8) :=
    CostAux.le (hydrate_cost u hfr hhid hpf) (by omega)
  have hjudge := CostAux.map (CostAux.pair (CostAux.pair hcodeI hy) hloc) e.gates
  refine CostAux.le hjudge ?_
  rw [fastCost_eq c]
  have hs1 : 1 ≤ c.s := ScaleAux.s_pos c
  have hs8le : 8 ≤ c.s := by
    have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
    have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c
    rw [c.s_eq]; exact (by decide : 8 = 2 ^ 3).trans_le (ScaleAux.two_pow_le_two_pow_iff (by omega))
  have hs8 : c.s ^ 8 ≤ c.s ^ 300 := Nat.pow_le_pow_right hs1 (by decide)
  have h1s : 1 ≤ c.s ^ 300 := Nat.one_le_pow _ _ hs1
  have hEH300 : c.E / c.H ≤ c.E / c.H * c.s ^ 300 := Nat.le_mul_of_pos_right _ h1s
  have hEHs8 : c.E / c.H * c.s ^ 8 ≤ c.E / c.H * c.s ^ 300 := Nat.mul_le_mul_left _ hs8
  have h305 : 5 * c.s ^ 300 ≤ c.s ^ 305 := by
    calc 5 * c.s ^ 300 ≤ c.s * c.s ^ 300 := Nat.mul_le_mul_right _ (by omega)
      _ = c.s ^ 301 := (pow_succ' c.s 300).symm
      _ ≤ c.s ^ 305 := Nat.pow_le_pow_right hs1 (by decide)
  calc c.E / c.H + (2 * (c.E / c.H) + c.E / c.H * c.s ^ 8) + 0 + c.E / c.H * c.s ^ 300
      ≤ 4 * (c.E / c.H * c.s ^ 300) + c.E / c.H * c.s ^ 300 := by omega
    _ = c.E / c.H * (5 * c.s ^ 300) := by ring
    _ ≤ c.E / c.H * c.s ^ 305 := Nat.mul_le_mul_left _ h305

private lemma trial_branch_cost {c : Scale} {f : c.Fast} (u : c.Unlane) (e : Engine f) :
    Cost (deckAdd (start u (plaza c) (Guesses e)) (broadcast e))
      (fun s => trial e (software u s.1.1) s.1.1 (phase s)
        (tableOf (bitDB e) s.1) (back u (bitHidden e) s.1)
        (broadcast e s).2 (bitLocal e s) (pid s))
      (c.E / c.H * c.s ^ 310) := by
  let D1 := deckAdd (start u (plaza c) (Guesses e)) (broadcast e)
  let D2 := deckAdd D1 (trialInst e)
  have hite := CostAux.itePin (trial_cond_cost u e) (trial_judge_cost u e) (CostAux.const D2 (0 : SignType))
  have htot := CostAux.bind (trialInst_cost u e) hite
  refine CostAux.congr (CostAux.le htot ?_) (fun s => rfl)
  have hwSign : width SignType = 2 := by
    change width (Option Bool) = 2; rw [width_option, width_bool]
  rw [hwSign]
  have hs1 : 1 ≤ c.s := ScaleAux.s_pos c
  have hsLarge : 100 ≤ c.s := by
    have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
    have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c
    rw [c.s_eq]; exact (by decide : 100 ≤ 2 ^ 7).trans (ScaleAux.two_pow_le_two_pow_iff (by omega))
  have hEH : 1 ≤ c.E / c.H := by rw [E_div_H_pow2 c]; exact pow_pos (by decide : 0 < 2) _
  have h1 : c.E / c.H ≤ c.E / c.H * c.s ^ 305 := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hs1)
  have h310 : 25 * c.s ^ 305 ≤ c.s ^ 310 := by
    calc 25 * c.s ^ 305 ≤ c.s * c.s ^ 305 := Nat.mul_le_mul_right _ (by omega)
      _ = c.s ^ 306 := (pow_succ' c.s 305).symm
      _ ≤ c.s ^ 310 := Nat.pow_le_pow_right hs1 (by decide)
  calc 2 * (c.E / c.H) + (11 * (c.E / c.H) + (c.E / c.H * c.s ^ 305 + 0) + 4 * 2)
      ≤ c.E / c.H * (25 * c.s ^ 305) := by nlinarith
    _ ≤ c.E / c.H * c.s ^ 310 := Nat.mul_le_mul_left _ h310

private lemma else_branch_cost {c : Scale} {f : c.Fast} (u : c.Unlane) (e : Engine f) :
    Cost (deckAdd (start u (plaza c) (Guesses e)) (broadcast e))
      (fun s => if advice s = (fun _ => false) ∧ phase s = default ∧ echo u s.1.1 s.2 then (1 : SignType) else 0)
      (c.E / c.H * c.s ^ 310) := by
  let D0 := start u (plaza c) (Guesses e)
  let D1 := deckAdd D0 (broadcast e)
  have hadv := CostAux.weaken (advice_free u (plaza c)) (broadcast e)
  have heqA := CostAux.map (CostAux.pair hadv (CostAux.const D1 (fun _ : Guesses e => false)))
    (GatesAux.eq_pin (α := Guesses e → Bool))
  have heqP := CostAux.map (CostAux.pair (CostAux.weaken (phase_free u (plaza c)) (broadcast e))
    (CostAux.const D1 (default : c.GraphIndex))) (GatesAux.eq_pin (α := c.GraphIndex))
  have hech := CostAux.weaken (echo_cost u e) (broadcast e)
  have hc2 := CostAux.map (CostAux.pair heqP hech) GatesAux.andProp
  have hcond := CostAux.map (CostAux.pair heqA hc2) GatesAux.andProp
  have hite := CostAux.itePin hcond (CostAux.const D1 (1 : SignType)) (CostAux.const D1 (0 : SignType))
  refine CostAux.le hite ?_
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  have hwG : width (Guesses e → Bool) ≤ c.E / c.H * c.s ^ 305 := by
    rw [width_fun, width_bool, mul_one]; exact card_guesses_le c e
  have hwPh : width c.GraphIndex ≤ c.E / c.H := by
    rw [SignedAux.width_eq]
    have h1 : Nat.clog 2 (2 * c.graphExp + 1) ≤ 2 * c.h :=
      ScaleAux.clog_le_of_le_pow (two_graphExp_add_one_le c)
    rw [E_div_H_pow2 c]
    calc Nat.clog 2 (2 * c.graphExp + 1) ≤ 2 * c.h := h1
      _ = 2 ^ (1 + 10000 * c.dp) := by rw [ScaleAux.h_pow2 c, pow_add, pow_one]
      _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
  have hwSign : width SignType = 2 := by
    change width (Option Bool) = 2; rw [width_option, width_bool]
  rw [hwSign]
  have hs1 : 1 ≤ c.s := ScaleAux.s_pos c
  have hsLarge : 100 ≤ c.s := by
    rw [c.s_eq]; exact (by decide : 100 ≤ 2 ^ 7).trans (ScaleAux.two_pow_le_two_pow_iff (by omega))
  have hEH : 1 ≤ c.E / c.H := by rw [E_div_H_pow2 c]; exact pow_pos (by decide : 0 < 2) _
  have h1 : c.E / c.H ≤ c.E / c.H * c.s ^ 305 := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hs1)
  have hs1_305 : c.s ≤ c.s ^ 305 := by
    calc c.s = c.s ^ 1 := (pow_one c.s).symm
      _ ≤ c.s ^ 305 := Nat.pow_le_pow_right hs1 (by decide)
  have h2 : c.E / c.H * c.s ≤ c.E / c.H * c.s ^ 305 := Nat.mul_le_mul_left _ hs1_305
  have h3 : 20 * (c.E / c.H * c.s ^ 305) ≤ c.E / c.H * c.s ^ 310 := by
    have : 20 * c.s ^ 305 ≤ c.s ^ 310 := by
      calc 20 * c.s ^ 305 ≤ c.s * c.s ^ 305 := Nat.mul_le_mul_right _ (by omega)
        _ = c.s ^ 306 := (pow_succ' c.s 305).symm
        _ ≤ c.s ^ 310 := Nat.pow_le_pow_right hs1 (by decide)
    calc 20 * (c.E / c.H * c.s ^ 305) = c.E / c.H * (20 * c.s ^ 305) := by ring
      _ ≤ c.E / c.H * c.s ^ 310 := Nat.mul_le_mul_left _ this
  omega

lemma dispatch_cost {c : Scale} {f : c.Fast} (u : c.Unlane) (e : Engine f) :
    Cost (start u (plaza c) (Guesses e)) (dispatch u e) (budget c) := by
  let D0 := start u (plaza c) (Guesses e)
  let D1 := deckAdd D0 (broadcast e)
  have hm : Cost D1 (broadcast e) 0 := CostAux.last D0 (broadcast e)
  have hm1 : Cost D1 (fun s => (broadcast e s).1 = true) 0 :=
    CostAux.map (CostAux.fst hm) GatesAux.true_eq
  have hmb : Cost D1 (fun s => modeBits e (advice s)) 0 := by
    have h1 : Cost D1 (fun s : Here e => advice s (.inr (.inr (.inr none)))) 0 :=
      CostAux.eval (CostAux.weaken (advice_free u (plaza c)) (broadcast e)) _
    have h2 : Cost D1 (fun (s : Here e) (i : Fin f.a) => advice s (.inr (.inr (.inr (some i))))) 0 := by
      have hpi : Cost D1 (fun (s : Here e) (i : Fin f.a) => advice s (.inr (.inr (.inr (some i)))))
          (∑ _i : Fin f.a, 0) :=
        CostAux.pi fun i => CostAux.eval (CostAux.weaken (advice_free u (plaza c)) (broadcast e)) _
      exact CostAux.le hpi (by simp)
    exact CostAux.pair h1 h2
  have heqM := CostAux.map (CostAux.pair hmb hm) (GatesAux.eq_pin (α := Bool × Bits f.a))
  have hthen := CostAux.itePin heqM (trial_branch_cost u e) (CostAux.const D1 (0 : SignType))
  have hout := CostAux.itePin hm1 hthen (else_branch_cost u e)
  have htot := CostAux.bind (broadcast_cost u e) hout
  refine CostAux.congr (CostAux.le htot ?_) (fun s => by simp [dispatch])
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  have hwM : width (Bool × Bits f.a) ≤ c.E / c.H := by
    rw [width_prod, width_bool, width_fun, width_bool, Nat.card_fin, mul_one]
    have h1 := fastPublic_mul_H_le c; have h2 := f.a_le; have hH := ScaleAux.H_pos c
    nlinarith
  have hwSign : width SignType = 2 := by
    change width (Option Bool) = 2; rw [width_option, width_bool]
  rw [hwSign]
  unfold budget; rw [shield_eq]
  have hs1 : 1 ≤ c.s := ScaleAux.s_pos c
  have hsLarge : 100 ≤ c.s := by
    rw [c.s_eq]; exact (by decide : 100 ≤ 2 ^ 7).trans (ScaleAux.two_pow_le_two_pow_iff (by omega))
  have hEH : 1 ≤ c.E / c.H := by rw [E_div_H_pow2 c]; exact pow_pos (by decide : 0 < 2) _
  have h1 : c.E / c.H ≤ c.E / c.H * c.s ^ 310 := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hs1)
  have h2 : 25 * (c.E / c.H * c.s ^ 310) ≤ c.E / c.H * c.s ^ 360 := by
    have : 25 * c.s ^ 310 ≤ c.s ^ 360 := by
      calc 25 * c.s ^ 310 ≤ c.s * c.s ^ 310 := Nat.mul_le_mul_right _ (by omega)
        _ = c.s ^ 311 := (pow_succ' c.s 310).symm
        _ ≤ c.s ^ 360 := Nat.pow_le_pow_right hs1 (by decide)
    calc 25 * (c.E / c.H * c.s ^ 310) = c.E / c.H * (25 * c.s ^ 310) := by ring
      _ ≤ c.E / c.H * c.s ^ 360 := Nat.mul_le_mul_left _ this
  omega

lemma dispatch_sum {c : Scale} {f : c.Fast} (u : c.Unlane) (e : Engine f)
    [Fintype (c.Lane → Guesses e → Bool)] (x : c.Exterior) (j : c.GraphIndex) :
    (∑ a, ∏ l, (dispatch u e ((x, j, a), l) : ℚ)) =
      (if j = default then echoAll u x else 0) +
      ∑ w, runTrial e (software u x) x j w := by
  let term : Option (Witness e) → ℚ :=
    fun w => w.elim (if j = default then echoAll u x else 0)
      (runTrial e (software u x) x j)
  conv_rhs =>
    change term none + ∑ w, term (some w)
    rw [← Fintype.sum_option]
  let put : Witness e → c.Lane → Guesses e → Bool :=
    fun w l => Sum.elim (fun r => w.1 (r, laneCode c l))
      (Sum.elim ((scratch u).symm w.2.1 l)
        (Sum.elim (w.2.2.2 l) (fun o => o.elim true w.2.2.1)))
  let blank : c.Lane → Guesses e → Bool := fun _ _ => false
  let read a : Witness e :=
    (tableOf (bitDB e) (x, j, a), back u (bitHidden e) (x, j, a),
      (modeBits e (a 0)).2, fun l => bitLocal e ((x, j, a), l))
  have sent w l : modeBits e (put w l) = (true, w.2.2.1) := rfl
  have left w : read (put w) = w := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · funext i
      change w.1 (i.1, laneCode c ((laneCode c).symm i.2)) = w.1 i
      rw [Equiv.apply_symm_apply]
    · exact (scratch u).apply_symm_apply w.2.1
  let test (w : Witness e) l :=
    trial e (software u x) x j w.1 w.2.1 w.2.2.1 (w.2.2.2 l) (laneCode c l)
  have per a l : dispatch u e ((x, j, a), l) =
      if (modeBits e (a 0)).1 then
        if modeBits e (a l) = modeBits e (a 0) then test (read a) l else 0
      else if a l = blank l ∧ j = default ∧ echo u x l then 1 else 0 := by rfl
  refine sum_cert (fun w => w.elim blank put)
    (fun a => if (modeBits e (a 0)).1 then some (read a) else none)
    ?_ ?_ ?_
  · rintro (_ | w)
    · rfl
    · simp [sent, left]
  · rintro (_ | w)
    · change (∏ l, (dispatch u e ((x, j, blank), l) : ℚ)) =
        if j = default then echoAll u x else 0
      have no : ¬(modeBits e (blank 0)).1 := Bool.false_ne_true
      simp only [per, ite_eq_right no]
      rw [prod_guard]
      by_cases h : j = default <;> simp [h, echoAll]
    · change (∏ l, (dispatch u e ((x, j, put w), l) : ℚ)) = ∏ l, (test w l : ℚ)
      simp [per, sent, left]
  · intro a ha
    simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies] at ha
    by_cases m : (modeBits e (a 0)).1
    · rw [ite_eq_left m]
      change a = put (read a)
      funext l i
      have h : modeBits e (a l) = modeBits e (a 0) := by
        by_contra hn
        apply ha l
        rw [per, ite_eq_left m, ite_eq_right hn]; simp
      rcases i with r | i | k | (_ | q)
      · change _ = a ((laneCode c).symm (laneCode c l)) (.inl r)
        rw [Equiv.symm_apply_apply]
      · let z := fun l => bitHidden e ((x, j, a), l)
        exact congrFun (congrFun ((scratch u).symm_apply_apply z).symm l) i
      · rfl
      · exact (congrArg Prod.fst h).trans m
      · exact congrFun (congrArg Prod.snd h) q
    · rw [ite_eq_right m]
      change a = blank
      funext l
      by_contra hn
      apply ha l
      rw [per, ite_eq_right m]
      simp [hn]

lemma test_graph {c : Scale} (u : c.Unlane) (f : c.Fast) :
    ∃ g : c.Prepared, ∀ x, g.eval u x =
      echoAll u x + machine (software u x) (weight f.eval x) := by
  obtain ⟨e⟩ := engine f
  have hSurf : Nat.card (Surface c) ≤ budget c := by
    unfold Surface budget; rw [shield_eq, Nat.card_prod, Nat.card_fin, Nat.card_fin]
    have h1 := pageCount_mul_per_le c
    have h2 := k_mul_le_s c 2 (by decide)
    have hs1 : 1 ≤ c.s := ScaleAux.s_pos c
    have h3 : c.s ≤ c.s ^ 360 := by
      calc c.s = c.s ^ 1 := (pow_one c.s).symm
        _ ≤ c.s ^ 360 := Nat.pow_le_pow_right hs1 (by decide)
    calc c.pageCount * per c ≤ 2 * c.k * (c.E / c.H) := h1
      _ = c.E / c.H * (2 * c.k) := by ring
      _ ≤ c.E / c.H * c.s := Nat.mul_le_mul_left _ h2
      _ ≤ c.E / c.H * c.s ^ 360 := Nat.mul_le_mul_left _ h3
  have hGues : Nat.card (Guesses e) ≤ budget c := by
    unfold budget; rw [shield_eq]
    exact (card_guesses_le c e).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (ScaleAux.s_pos c) (by decide)))
  obtain ⟨g, h⟩ := compile u (plaza c) hSurf hGues _ (dispatch_cost u e)
  refine ⟨g, fun x => ?_⟩
  unfold Scale.Prepared.eval
  simp_rw [h, dispatch_sum, mul_add]
  rw [Finset.sum_add_distrib, trial_total]
  have z : (default : c.GraphIndex).val = 0 := rfl
  simp [z]

end Diag
end Conjectures.Bsd.FlatsIndstepDiagCloseV1
