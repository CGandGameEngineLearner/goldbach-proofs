import Mathlib
import Conjectures.Bsd.ClosureShaFlatsIndstepV1
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Dyadic
import Conjectures.Bsd.ShaAvInitP269StarEuclidean.Markets
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Balance
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.BusRules
import Conjectures.Bsd.FlatsIndstepDeployApiV1.M09DeployScanScriptBlocks

section
/- SPDX-License-Identifier: Apache-2.0
Adaptation of openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/HeckeWeil/Flats/{Scale,Barrier,Induction}.lean.
We derive the size constraints directly and use the exported trip obstruction. -/
noncomputable section
namespace Conjectures.Bsd.ShaFlatsIndstepV1
open Filter Conjectures.Bsd.UpperFlatsV1
open Conjectures.Bsd.PatchUpperFaithfulV3.V3

namespace Scale.Large
variable {k : ℕ} {P Q : Scale → Prop}
theorem mono (h : Large k P) (f : ∀ c : Scale, c.k = k → P c → Q c) : Large k Q :=
  Eventually.mono h fun _ h => h.mono fun _ h => h.mono fun _ h => h.mono fun _ h c e u v w x =>
    f c e (h c e u v w x)

theorem and (h : Large k P) (j : Large k Q) : Large k fun c => P c ∧ Q c := by
  unfold Large at *
  filter_upwards [h, j] with _ a b
  filter_upwards [a, b] with _ a b
  filter_upwards [a, b] with _ a b
  filter_upwards [a, b] with _ a b c e u v w x
  exact ⟨a c e u v w x, b c e u v w x⟩

private theorem square (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ => rw [pow_succ 2]; nlinarith

set_option maxHeartbeats 1600000 in
theorem exists_scale (h : Large k Q) (kpos : 1 ≤ k) : ∃ c : Scale, c.k = k ∧ Q c := by
  unfold Large at h
  obtain ⟨M, h, hk, hm⟩ := (h.and ((eventually_ge_atTop k).and
    (eventually_ge_atTop (2 * scaleGap)))).exists
  have hm' : scaleGap ≤ M := by omega
  obtain ⟨R0, h, ha⟩ := (h.and (eventually_ge_atTop (scaleGap * M))).exists
  obtain ⟨R, h, hb⟩ := (h.and (eventually_ge_atTop (scaleGap * R0))).exists
  obtain ⟨dS, hQ, hc⟩ := (h.and (eventually_ge_atTop (scaleGap * R))).exists
  let S := 2 ^ dS
  let dp := M * S
  let dJ := S ^ 2
  let dH := 10 * dJ
  let dT := S ^ 4
  let r0 := 2 ^ R0
  let r := 2 ^ R
  let s := 2 ^ S
  let p := 2 ^ dp
  let J := 2 ^ dJ
  let H := 2 ^ dH
  let T := 2 ^ dT
  let h := p ^ shield 10000
  let P := 2 ^ h * h / s ^ 4
  let E := T * P
  let q := H / p ^ 20
  have lg : 4 ≤ scaleGap := by rw [scaleGap,shield_eq]; decide
  have A : M ≤ R0 := le_trans (Nat.le_mul_of_pos_left _ (by omega)) ha
  have B : R0 ≤ R := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hb
  have C : R ≤ dS := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hc
  have D : dS ≤ S := Nat.lt_two_pow_self.le
  have Sq : dS ^ 2 ≤ S := square _ (by omega)
  have S_lower : S ≥ scaleGap * dS := by
    rw [sq] at Sq
    exact le_trans (Nat.mul_le_mul_right _ (by omega)) Sq
  have dp_lower : dp ≥ scaleGap * S := Nat.mul_le_mul_right _ hm'
  have dJ_lower : dJ ≥ scaleGap * dp := by
    rw [show dJ = S*S from sq _, show dp = M*S by rfl, ←mul_assoc]
    exact Nat.mul_le_mul_right _ (ha.trans (by omega))
  have dT_lower : dT ≥ scaleGap * dJ := by
    have w : scaleGap ≤ S ^ 2 := (show scaleGap ≤ S by omega).trans (Nat.le_self_pow (by decide) _)
    exact (Nat.mul_le_mul_right dJ w).trans (by rw [show dJ = S^2 by rfl,←pow_add])
  have h_lower : h ≥ scaleGap * dT := by
    have L : scaleGap ≤ S := by omega
    have G : S ≤ dp := (Nat.le_mul_of_pos_left _ (by omega))
    have Lp : S ≤ p := G.trans Nat.lt_two_pow_self.le
    have hh : S ^ 5 ≤ p ^ shield 10000 :=
      (Nat.pow_le_pow_left Lp _).trans (Nat.pow_le_pow_right (by omega) (by rw [shield_eq]; decide))
    apply le_trans _ hh
    rw [show dT = S ^ 4 by rfl, pow_succ S 4,mul_comm scaleGap]
    exact Nat.mul_le_mul_left _ L
  let c : Scale := {
    k, M, R0, R, dS, S, dp, dJ, dH, dT, r0, r, s, p, J, H, T, h, P, E, q
    k_upper := hk
    k_lower := kpos
    M_lower := hm'
    R0_lower := ha
    R_lower := hb
    dS_lower := hc
    S_eq := rfl
    S_lower
    dp_eq := rfl
    dp_lower
    dJ_eq := rfl
    dJ_lower
    dH_eq := rfl
    dT_eq := rfl
    dT_lower
    r0_eq := rfl
    r_eq := rfl
    s_eq := rfl
    p_eq := rfl
    J_eq := rfl
    H_eq := rfl
    T_eq := rfl
    h_eq := rfl
    h_lower
    P_eq := rfl
    E_eq := rfl
    q_eq := rfl }
  exact ⟨c, rfl, hQ c rfl rfl rfl rfl rfl⟩
end Scale.Large

namespace Scale
variable (c : Scale)

private theorem overhead : 3 * (4 * c.k + 2) + c.k ≤ c.r := by
  rw [c.r_eq]
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  exact le_trans (by omega) (Nat.lt_two_pow_self (n := c.R)).le

private theorem payoff :
    2 * c.k * (c.E / c.r ^ shield 900) + c.r + c.s ^ shield 500 ≤ c.tripSave := by
  have e1 : c.E / c.r ^ shield 900 = 2 ^ (c.eLog - c.R * 900) := by
    rw [shield_eq];exact c.exp_saved 900 (by decide)
  have e2 : c.tripSave = 2 ^ (c.eLog - c.R * 500) := by
    rw [tripSave, shield_eq];exact c.exp_saved 500 (by decide)
  rw [e1, e2, c.s_eq, shield_eq,←pow_mul]
  have a := c.factor_k
  have y : 2 * c.k * 2 ^ (c.eLog - c.R * 900) ≤ 2 ^ (c.R + 1 + (c.eLog - c.R * 900)) := by
    rw [pow_add, pow_succ, mul_comm (2 ^ c.R)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a)
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  have ht : c.dT ≤ c.eLog := Nat.le_add_right ..
  apply expAdd (b:=c.S*500) (a:=c.eLog - c.R*500 - 1) _ (le_refl _) (by omega) (by omega)
  exact expAdd y c.r_eq.le (by omega) (by omega)

private theorem blocked (t : NoTripOfEucFlatOAIProp) (h : EucFlatOAI c.k) : ¬c.Trip := by
  rintro ⟨n, h₀, h₁, A, finite, card, d, near, sz, price⟩
  have oh := c.overhead
  have b : c.E * (2 * c.k * (c.E / c.r ^ shield 900) + 3 * (4 * c.k + 2)) +
      (c.E * c.s ^ shield 500 + c.k * n) ≤ c.E * c.tripSave := by
    calc
      _ ≤ c.E * ((2 * c.k * (c.E / c.r ^ shield 900) + 3 * (4 * c.k + 2)) +
          (c.s ^ shield 500 + c.k)) := by
        conv => rhs; rw [mul_add, mul_add c.E (c.s ^ shield 500),mul_comm c.E c.k]
        gcongr
      _ ≤ _ := Nat.mul_le_mul_left _ (by have := c.payoff; omega)
  have a : c.E * (3 * (4 * c.k + 2)) + c.k * n ≤ c.r * c.E := by
    apply le_trans _ (Nat.mul_le_mul_right c.E oh)
    rw [add_mul, mul_comm (3 * _)]
    gcongr
  exact t c.k n c.E _ _ _ _ c.k_lower c.energy_pos h₀ h₁ b a h
    ⟨A, finite, card, d, near, sz, price⟩

theorem inductiveClosure (t : NoTripOfEucFlatOAIProp)
    (f : FeedbackAPI) (a : SpeedAPI) (d : DiagonalAPI) :
    ∀ k, 2 ≤ k → EucFlatOAI k → EucFlatOAI (k + 1) := by
  intro k hk ih
  by_contra fail
  have hk' : 1 ≤ k := by omega
  have feed := f.feedback k hk' fail
  have run := a.speed k hk fail
  have diag := d.diagonal k hk
  obtain ⟨s,e,⟨fb,sp⟩,dt⟩ := Large.exists_scale (Large.and (Large.and feed run) diag) hk'
  exact s.blocked t (e.symm ▸ ih) (dt fb sp)
end Scale
end Conjectures.Bsd.ShaFlatsIndstepV1
end
end

section
noncomputable section
namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl
open Scale
def Poly (c : Scale) (m x : ℕ) := x ≤ c.p ^ m
def SizeLog (c : Scale) (m x : ℕ) := x ≤ 2 ^ (c.p ^ m)

variable {c : Scale} {x y k u v : ℕ}

namespace Poly
theorem two (c : Scale) : 2 ≤ c.p := by
  rw [c.p_eq]
  obtain ⟨_,a,b,d,e,h,p,_⟩ := c.levels
  exact le_trans (show 2 ≤ 2^1 by decide) (expLe (by omega))
theorem pos (c : Scale) : 0 < c.p := Nat.lt_of_lt_of_le (by decide) (two c)
theorem dp (c : Scale) : c.dp ≤ c.p := by rw [c.p_eq]; exact Nat.lt_two_pow_self.le
theorem dpH (c : Scale) : c.dH ≤ c.p := by
  obtain ⟨_,a,b,d,e,h,p,j,r,t,_⟩ := c.levels
  have H : c.dH ≤ c.S ^ 4 := by rw [← c.dT_eq];omega
  have S : c.S ^ 4 ≤ c.s := by
    have e := c.s_strong
    rw [c.dT_eq] at e; omega
  exact H.trans (S.trans (by rw [c.s_eq,c.p_eq]; apply expLe; omega))
theorem huge (c : Scale) : 1000000000000000000 ≤ c.p := by
  obtain ⟨_,a,b,d,e,h,p,_⟩ := c.levels
  exact le_trans (by omega) (dp c)
theorem out (a : Poly c u x) : x ≤ c.p ^ u := a
theorem unit (c : Scale) (m : ℕ) : Poly c m (c.p ^ m) := le_rfl
theorem one (c : Scale) : Poly c 0 1 := by rw [Poly,pow_zero]
theorem of (a : Poly c u x) (e : y ≤ x) : Poly c u y := e.trans a.out
theorem le (e : x ≤ c.p) : Poly c 1 x := by rw [Poly, pow_one];exact e
theorem num (c : Scale) (h : x ≤ 1000000000000000000) : Poly c 1 x := le (h.trans (huge c))
theorem mul (a : Poly c u x) (b : Poly c v y) : Poly c (u+v) (x*y) := by
  rw [Poly,pow_add];exact Nat.mul_le_mul a.out b.out
theorem pow (a : Poly c u x) (n : ℕ) : Poly c (u*n) (x^n) := by
  rw [Poly,pow_mul];exact Nat.pow_le_pow_left a.out _
theorem up (a : Poly c u x) (h : u ≤ v) : Poly c v x :=
  a.out.trans (Nat.pow_le_pow_right (pos c) h)
theorem add (a : Poly c u x) (b : Poly c v y) : Poly c (max u v + 1) (x+y) := by
  have e := Nat.add_le_add (a.up (le_max_left u v)).out (b.up (le_max_right u v)).out
  rw [← mul_two] at e
  rw [Poly,pow_succ]
  exact e.trans (Nat.mul_le_mul_left _ (two c))
theorem limit (a : Poly c u x) (h : u ≤ v) : x ≤ c.p ^ v := (a.up h).out
theorem shielded (a : Poly c u x) (h : u ≤ v) : x ≤ c.p ^ shield v := by
  rw [shield_eq]; exact a.limit h
theorem exp (a : Poly c u x) : SizeLog c u (2 ^ x) := expLe a.out
theorem log (a : Poly c u x) : SizeLog c u x := Nat.lt_two_pow_self.le.trans a.exp
theorem shr (h : x ≤ c.p ^ shield u) : Poly c u x := by rw [shield_eq] at h; exact h
end Poly

namespace SizeLog
theorem out (a : SizeLog c u x) : x ≤ 2 ^ (c.p ^ u) := a
theorem of (a : SizeLog c u x) (e : y ≤ x) : SizeLog c u y := e.trans a.out
theorem cl (a : SizeLog c u x) : Poly c u (Nat.clog 2 x) :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr a.out
theorem ofCl (h : Poly c u (Nat.clog 2 x)) : SizeLog c u x :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp h.out
theorem up (a : SizeLog c u x) (h : u ≤ v) : SizeLog c v x :=
  ofCl (a.cl.up h)
theorem mul (a : SizeLog c u x) (b : SizeLog c v y) : SizeLog c (max u v+1) (x*y) := by
  apply (a.cl.add b.cl).exp.of
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1<2) _) (Nat.le_pow_clog (by decide : 1<2) _)
theorem more (a : SizeLog c u x) : SizeLog c (u+1) (x+1) := by
  have e : 1 ≤ 2 ^ (c.p ^ u) := Nat.one_le_pow _ _ (by decide)
  have h := Nat.add_le_add a.out e
  rw [← mul_two,← pow_succ] at h
  have t := (Poly.add (Poly.unit c u) (Poly.one c)).exp
  rw [Nat.max_zero] at t
  apply t.of
  exact h
theorem pow (a : SizeLog c u x) (h : Poly c v y) : SizeLog c (u+v) (x^y) := by
  apply ((Poly.unit c u).mul h).exp.of
  rw [pow_mul];exact Nat.pow_le_pow_left a.out _
theorem big (c : Scale) : SizeLog c 1 c.H := by
  rw [c.H_eq];exact (Poly.le (Poly.dpH c)).exp
theorem chunk (c : Scale) : SizeLog c 1 c.q :=
  (big c).of (c.q_eq.le.trans (Nat.div_le_self _ _))
theorem radBound (c : Scale) : SizeLog c 2 (c.H ^ 8) :=
  (big c).pow (Poly.num c (by decide))
theorem state (a : SizeLog c u x) (h : u ≤ 4096) : x ≤ 2 ^ c.stateBits := by
  rw [Scale.stateBits,shield_eq];exact (a.up h).out
end SizeLog
end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

end

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/HeckeWeil/Flats/Press/Tree, Keys, Scan, Check, Ports, Validator, Tape, Table.
Modified for the frozen system with explicit cost and growth estimates.
https://www.apache.org/licenses/LICENSE-2.0 -/
open scoped Classical
open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.UpperFlatsV1
open Conjectures.Bsd.ShaFlatsIndstepV1



section
noncomputable section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

abbrev Inbox (c : Scale) := c.Size → Bits c.q

inductive Tree (c : Scale) (α : Type)
  | leaf (a : α)
  | node (i : c.Size) (j : Fin c.q) (sub : Bool → Tree c α)

variable {c : Scale} {α β : Type}

namespace Tree

def eval (x : Inbox c) : Tree c α → α
  | leaf a => a
  | node i j sub => eval x (sub (x i j))

def time (x : Inbox c) : Tree c α → ℕ
  | leaf _ => 0
  | node i j sub => time x (sub (x i j)) + 1

def bind (f : α → Tree c β) : Tree c α → Tree c β
  | leaf a => f a
  | node i j s => node i j fun b => bind f (s b)

lemma eval_bind (f : α → Tree c β) (t : Tree c α) (x) :
    (t.bind f).eval x = (f (t.eval x)).eval x := by
  induction t <;> simp [bind, eval, *]

lemma time_bind (f : α → Tree c β) (t : Tree c α) (x) :
    (t.bind f).time x = (f (t.eval x)).time x + t.time x := by
  induction t <;> simp [bind, time, eval, *, add_assoc]

end Tree

def Read (f : Inbox c → α) (n : Inbox c → ℕ) : Prop :=
  ∃ t : Tree c α, ∀ x, t.eval x = f x ∧ t.time x ≤ n x

namespace Read

lemma const (a : α) : Read (fun _ : Inbox c => a) (fun _ => 0) :=
  ⟨.leaf a, fun _ => ⟨rfl, le_rfl⟩⟩

lemma bit (i : c.Size) (j : Fin c.q) : Read (fun x => x i j) (fun _ => 1) :=
  ⟨.node i j .leaf, fun _ => ⟨rfl, le_rfl⟩⟩

variable {f : Inbox c → α} {n : Inbox c → ℕ}

lemma le {m : Inbox c → ℕ} (h : Read f n) (hm : ∀ x, n x ≤ m x) : Read f m := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, fun x => ⟨(ht x).1, (ht x).2.trans (hm x)⟩⟩

lemma bind (h : Read f n) {g : α → Inbox c → β} {m : α → Inbox c → ℕ}
    (hg : ∀ a, Read (g a) (m a)) :
    Read (fun x => g (f x) x) (fun x => n x + m (f x) x) := by
  obtain ⟨t, ht⟩ := h
  choose s hs using hg
  refine ⟨t.bind s, fun x => ?_⟩
  rw [Tree.eval_bind, Tree.time_bind, (ht x).1, add_comm]
  exact ⟨(hs _ x).1, Nat.add_le_add (ht x).2 (hs _ x).2⟩

lemma map (h : Read f n) (g : α → β) : Read (fun x => g (f x)) n := by
  simpa using h.bind (fun a => const (g a))

lemma pair (h : Read f n) {g : Inbox c → β} {m : Inbox c → ℕ} (hg : Read g m) :
    Read (fun x => (f x, g x)) (fun x => n x + m x) :=
  h.bind fun a => hg.map (Prod.mk a)

lemma pi {I : Type} [Fintype I] {B : I → Type} {g : ∀ i, Inbox c → B i}
    {m : I → Inbox c → ℕ}
    (hg : ∀ i, Read (g i) (m i)) :
    Read (fun x i => g i x) (fun x => ∑ i, m i x) := by
  classical
  let d (i : I) := g i (fun _ _ => false)
  have aux (s : Finset I) :
      Read (fun x i => if i ∈ s then g i x else d i) (fun x => ∑ i ∈ s, m i x) := by
    induction s using Finset.induction_on with
    | empty => simpa using const (c := c) d
    | @insert i s hi ih =>
      have h := ((hg i).pair ih).map (fun p => Function.update p.2 i p.1)
      simp only [sum_insert hi]
      convert h using 1
      funext x j
      by_cases hj : j = i
      · subst j; simp
      · simp [hj]
  simpa using aux univ

lemma array {I : Type} [Fintype I] {B : I → Type} {g : ∀ i, Inbox c → B i}
    {m : Inbox c → ℕ}
    (hg : ∀ i, Read (g i) m) :
    Read (fun x i => g i x) (fun x => Nat.card I * m x) := by
  simpa [Nat.card_eq_fintype_card] using pi hg

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Read
end
end


section
noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

variable (c : Scale)

def keyspace := c.p ^ (shield 500)

def slots : (Fin c.p × Bits (keyspace c)) ↪ c.TaskKey :=
  (Function.Embedding.nonempty_of_card_le (by
    change Fintype.card (Fin c.p × (Fin (keyspace c) → Bool)) ≤ Fintype.card (Fin c.keyBits → Bool)
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool]
    have e : Poly c 500 (keyspace c) := by rw [keyspace,shield_eq]; exact Poly.unit c _
    have a : SizeLog c 1 c.p := (Poly.le le_rfl).log
    rw [Scale.keyBits,shield_eq]
    exact ((a.mul e.exp).up (by decide)).out)).some

def part : c.TaskKey → ℕ := Function.extend (slots c) (fun p => p.1.val) (fun _ => 0)

variable {c : Scale}

def Reserved (l h : ℕ) (P : c.Dictionary → Prop) : Prop :=
  l ≤ h ∧ ∃ d : c.Dictionary, ∀ e : c.Dictionary,
    (∀ i k, l ≤ part c k → part c k < h → e i k = d i k) → P e

namespace Reserved

variable {P Q : c.Dictionary → Prop} {l m h : ℕ}

lemma exists_dict (p : Reserved l h P) : ∃ d, P d :=
  p.2.imp fun d f => f d (fun _ _ _ _ => rfl)

lemma and (p : Reserved l m P) (q : Reserved m h Q) :
    Reserved l h (fun d => P d ∧ Q d) := by
  obtain ⟨a, d, hd⟩ := p
  obtain ⟨b, e, he⟩ := q
  refine ⟨a.trans b, fun i k => if part c k < m then d i k else e i k,
    fun f hf => ⟨hd f (fun i k s t => ?_), he f (fun i k s t => ?_)⟩⟩
  · exact (hf i k s (t.trans_le b)).trans (ite_eq_left t)
  · exact (hf i k (a.trans s) t).trans (ite_eq_right (not_lt_of_ge s))

end Reserved

def emptyProcessor (c : Scale) : c.Processor :=
  ⟨default, fun _ => none, fun s _ => s, fun _ => 0⟩

lemma dedicate {A : Type} [Finite A] (P : A → c.Processor → Prop)
    (able : ∀ a, ∃ p, P a p) (small : Nat.clog 2 (Nat.card A) ≤ keyspace c)
    {n} (hn : n < c.p) :
    ∃ key : A → c.TaskKey, Reserved n (n + 1) fun d => ∀ a i, P a (d i (key a)) := by
  let := Fintype.ofFinite A
  choose proc hp using able
  obtain ⟨e⟩ : Nonempty (A ↪ Bits (keyspace c)) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa only [Bits, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
        Nat.card_eq_fintype_card] using
        (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp small)
  let key (a : A) := slots c (⟨n, hn⟩, e a)
  have inj : Function.Injective key := fun _ _ h =>
    e.injective (Prod.mk.inj ((slots c).injective h)).2
  refine ⟨key, Nat.le_succ _, fun _ => Function.extend key proc (fun _ => emptyProcessor c),
    fun d hd a i => ?_⟩
  dsimp only at hd
  have v : part c (key a) = n := (slots c).injective.extend_apply ..
  rw [hd i _ v.ge (by omega), inj.extend_apply]
  exact hp _

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl
end
end


section
noncomputable section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Classical

variable {c : Scale} {α β : Type}

namespace Tree

def Stays (pool : Finset (Tree c α)) (x : Inbox c) : Tree c α → Prop
  | leaf a => leaf a ∈ pool
  | node i j s => node i j s ∈ pool ∧ Stays pool x (s (x i j))

lemma Stays.mono {pool pool' : Finset (Tree c α)} (sub : pool ⊆ pool') {x t}
    (h : Stays pool x t) : Stays pool' x t := by
  induction t with
  | leaf => exact sub h
  | node _ _ _ ih => exact ⟨sub h.1, ih _ h.2⟩

def next (t : Tree c α) (b : Bool) : Tree c α :=
  match t with
  | .leaf _ => t
  | .node _ _ s => s b

def test : Tree c α → Option (c.Size × Fin c.q)
  | leaf _ => none
  | node i j _ => some (i, j)

def hull : ℕ → Tree c α → Finset (Tree c α)
  | 0, _ => ∅
  | n + 1, t => insert t (hull n (t.next false) ∪ hull n (t.next true))

lemma card_hull (n : ℕ) (t : Tree c α) : #(hull n t) < 2 ^ n := by
  induction n generalizing t with
  | zero => simp [hull]
  | succ n ih =>
    rw [hull, pow_succ]
    refine lt_of_le_of_lt ((card_insert_le ..).trans
      (Nat.add_le_add_right (card_union_le ..) 1)) ?_
    have := ih (t.next false)
    have := ih (t.next true)
    omega

lemma bind_stays {pool : Finset (Tree c β)} {t : Tree c α} {g : α → Tree c β}
    {x n} (sub : hull n (t.bind g) ⊆ pool)
    (ht : t.time x ≤ n) (hg : Stays pool x (g (t.eval x))) :
    Stays pool x (t.bind g) := by
  induction t generalizing n with
  | leaf => exact hg
  | node i j s ih =>
    rw [time] at ht
    cases n with
    | zero => omega
    | succ n =>
      rw [hull] at sub
      obtain ⟨a, e⟩ := insert_subset_iff.mp sub
      obtain ⟨l, r⟩ := union_subset_iff.mp e
      exact ⟨a, ih _ (by cases x i j <;> assumption) (Nat.le_of_succ_le_succ ht) hg⟩

def value : Tree c SignType → SignType
  | leaf a => a
  | _ => 0

lemma processor (t : Tree c SignType) (pool : Finset (Tree c SignType))
    (card : pool.card ≤ 2 ^ c.stateBits) :
    ∃ p : c.Processor, ∀ ar x, t.time x ≤ 8 * ar * c.q → Stays pool x t →
      p.eval ar x = t.eval x := by
  obtain ⟨e⟩ : Nonempty (pool ↪ c.TaskState) := by
    apply Function.Embedding.nonempty_of_card_le
    change Fintype.card pool ≤ Fintype.card (Fin c.stateBits → Bool)
    simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using card
  let put (u : Tree c SignType) := if h : u ∈ pool then e ⟨u, h⟩ else default
  let get := Function.extend e (fun a => a.val) (fun _ => t)
  have id {u} (h : u ∈ pool) : get (put u) = u := by
    rw [show put u = e ⟨u, h⟩ by simp [put, h]]
    exact e.injective.extend_apply ..
  let p : c.Processor := {
    start := put t
    query := test ∘ get
    step s b := put ((get s).next b)
    finish := value ∘ get }
  refine ⟨p, fun ar x => ?_⟩
  change _ → _ → p.finish (((p.run x)^[8 * ar * c.q]) (put t)) = t.eval x
  generalize 8 * ar * c.q = n
  generalize t = u
  intro h hs
  induction n generalizing u with
  | zero =>
    cases u with
    | node => rw [time] at h; omega
    | leaf =>
      rw [Function.iterate_zero_apply]
      dsimp only [p, Function.comp_apply]
      rw [id hs]
      rfl
  | succ n ih =>
    have step (v) : p.run x v = put ((get v).next
        ((get v).test.elim false fun a => x a.1 a.2)) := rfl
    rw [Function.iterate_succ_apply, step]
    cases u with
    | leaf a =>
      rw [id hs]
      exact ih _ (show (leaf a).time x ≤ n from Nat.zero_le _) hs
    | node i j s =>
      rw [id hs.1]
      exact ih _ (Nat.le_of_succ_le_succ h) hs.2

end Tree

open Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Tree

lemma scan {I A B : Type} [Fintype I] [AddCommMonoid A] [Finite B]
    (code : A → B) (step : B → A → B)
    (hstep : ∀ a v, step (code a) v = code (a + v))
    (finish : B → SignType)
    (f : I → Inbox c → A) (time : I → Inbox c → ℕ)
    (h : ∀ i, Read (f i) (time i))
    (limit : ℕ) (small : (1 + Nat.card I * 2 ^ limit) * Nat.card B ≤ 2 ^ c.stateBits) :
    ∃ p : c.Processor, ∀ ar x, (∀ i, time i x ≤ limit) →
      (∑ i, time i x) ≤ 8 * ar * c.q →
      p.eval ar x = finish (code (∑ i, f i x)) := by
  let := Fintype.ofFinite B
  have aux (s : Finset I) :
      ∃ (t : B → Tree c SignType) (p : Finset (Tree c SignType)),
        Finset.card p ≤ (1 + Finset.card s * 2 ^ limit) * Fintype.card B ∧
        ∀ a x, (∀ i, time i x ≤ limit) →
          (t (code a)).eval x = finish (code (a + ∑ i ∈ s, f i x)) ∧
          (t (code a)).time x ≤ ∑ i ∈ s, time i x ∧
          Stays p x (t (code a)) := by
    induction s using Finset.induction_on with
    | empty =>
      let t (b : B) : Tree c SignType := leaf (finish b)
      refine ⟨t, univ.image t, ?_, fun a x _ => ?_⟩
      · simpa using (card_image_le (s := univ) (f := t))
      · rw [sum_empty, sum_empty, add_zero]
        exact ⟨rfl, le_rfl, mem_image_of_mem _ (mem_univ (code a))⟩
    | @insert i s hi ih =>
      obtain ⟨t, p, cnt, ht⟩ := ih
      obtain ⟨u, hu⟩ := h i
      let v (b : B) := u.bind fun y => t (step b y)
      let d := univ.biUnion fun b => hull limit (v b)
      refine ⟨v, p ∪ d, ?_, fun a x hx => ?_⟩
      · have dc : #d ≤ ∑ _ : B, 2 ^ limit :=
          card_biUnion_le.trans (sum_le_sum fun _ _ => (card_hull ..).le)
        rw [sum_const, card_univ, smul_eq_mul] at dc
        refine (card_union_le ..).trans ((Nat.add_le_add cnt dc).trans ?_)
        rw [card_insert_of_notMem hi]
        apply le_of_eq
        ring
      · obtain ⟨e, r, w⟩ := ht (a + f i x) x hx
        rw [sum_insert hi, sum_insert hi, ← add_assoc]
        dsimp only [v]
        rw [eval_bind, time_bind, (hu x).1, hstep, add_comm (Tree.time x _)]
        refine ⟨e, Nat.add_le_add (hu x).2 r, bind_stays ?_ ((hu x).2.trans (hx i)) ?_⟩
        · intro z hz
          exact mem_union_right _ (mem_biUnion.mpr ⟨code a, mem_univ _, hz⟩)
        · rw [(hu x).1, hstep]
          exact w.mono subset_union_left
  obtain ⟨t, pool, cnt, ht⟩ := aux univ
  obtain ⟨p, hp⟩ := processor (t (code 0)) pool (cnt.trans (by
    simpa [Nat.card_eq_fintype_card] using small))
  refine ⟨p, fun ar x hx hr => ?_⟩
  obtain ⟨e, r, w⟩ := ht 0 x hx
  rw [hp _ _ (r.trans hr) w, e, zero_add]

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl
end
end


section
noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Classical

variable (c : Scale)

def rad := c.H ^ 8

abbrev Report (K : Type) := K → Fin (rad c)

abbrev Mark (K : Type) := Prop × (K → ℕ)

variable {c : Scale} {I K : Type}

def Claims [Fintype I] (f : I → Mark K) (r : Report c K) : Prop :=
  (∀ i, (f i).1) ∧ ∀ k, (r k).val = ∑ i, (f i).2 k

def bitSign (P : Prop) : SignType := if P then 1 else 0

namespace Check

def data (m : Mark K) : Option K → ℕ
  | none => if m.1 then 0 else 1
  | some k => m.2 k

def clip (c : Scale) (a : Option K → ℕ) (k : Option K) : Fin (rad c + 1) :=
  ⟨min (a k) (rad c), by omega⟩

def step (b : Option K → Fin (rad c + 1)) (a : Option K → ℕ) :=
  clip c fun k => (b k).val + a k

lemma step_eq (a a' : Option K → ℕ) : step (clip c a) a' = clip c (a + a') := by
  funext k
  exact Fin.ext (by simp [step, clip]; omega)

def finish (r : Report c K) (b : Option K → Fin (rad c + 1)) :=
  bitSign ((b none).val = 0 ∧ ∀ k, (r k).val = (b (some k)).val)

lemma finish_clip [Fintype I] (r : Report c K) (f : I → Mark K) :
    finish r (clip c (∑ i, data (f i))) = bitSign (Claims f r) := by
  have pos : 0 < rad c := by rw [rad,c.H_eq]; positivity
  simp only [finish, clip, Finset.sum_apply, data, Claims]
  congr 1
  apply propext
  apply and_congr
  · rw [show ∀ x, min x (rad c) = 0 ↔ x = 0 by omega]
    simp
  · exact forall_congr' fun k => by omega

end Check

open Check

def maxLap (c : Scale) := c.p ^ (shield 3000)

def probe (c : Scale) := c.p ^ (shield 256)

lemma scan_check [Fintype I] [Finite K]
    (r : Report c K) (f : I → Inbox c → Mark K)
    (hf : ∀ i, Read (f i) (fun _ => probe c))
    (hi : Nat.card I ≤ c.q / c.p ^ (shield 300))
    (hk : Nat.card K ≤ c.p ^ (shield 32)) :
    ∃ p : c.Processor, ∀ ar x, 1 ≤ ar →
      p.eval ar x = bitSign (Claims (fun i => f i x) r) := by
  obtain ⟨p, hp⟩ := scan (clip c) step step_eq (finish r) _ _
    (fun i => (hf i).map data) (probe c) (by
      have l : Poly c 256 (probe c) := by rw [probe,shield_eq];exact Poly.unit c _
      have q := (SizeLog.chunk c).of (hi.trans (Nat.div_le_self _ _))
      have e : Poly c 33 (Nat.card (Option K)) := by
        letI := Fintype.ofFinite K
        rw [Nat.card_eq_fintype_card,Fintype.card_option,←Nat.card_eq_fintype_card]
        exact (Poly.shr hk).add (Poly.one c)
      have b : SizeLog c (3+33) (Nat.card (Option K → Fin (rad c+1))) := by
        rw [Nat.card_fun,Nat.card_fin]; exact (SizeLog.radBound c).more.pow e
      rw [add_comm 1]
      exact (((q.mul l.exp).more).mul b).state (by decide))
  refine ⟨p, fun ar x ha => ?_⟩
  rw [hp ar x (fun _ => le_rfl) (by
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,←Nat.card_eq_fintype_card]
    have hg : probe c ≤ c.p ^ shield 300 := by
      rw [probe,shield_eq,shield_eq]; exact Nat.pow_le_pow_right (Poly.pos c) (by decide)
    exact (Nat.mul_le_mul hi hg).trans
      ((Nat.div_mul_le_self ..).trans (Nat.le_mul_of_pos_left _ (by omega))))]
  exact finish_clip _ _

lemma scan_sign [Fintype I] (f : I → Inbox c → SignType) (time : I → Inbox c → ℕ)
    (h : ∀ i, Read (f i) (time i)) (hi : Nat.card I ≤ c.q) :
    ∃ p : c.Processor, ∀ ar x, (∀ i, time i x ≤ maxLap c) →
      (∑ i, time i x) ≤ 8 * ar * c.q →
      p.eval ar x = ∏ i, f i x := by
  obtain ⟨p, hp⟩ := scan Additive.toMul (fun a x => a * Additive.toMul x)
    (fun _ _ => rfl) id _ _ (fun i => (h i).map Additive.ofMul)
    (maxLap c) (by
      have l : Poly c 3000 (maxLap c) := by rw [maxLap,shield_eq];exact Poly.unit c _
      have hsign : SizeLog c 1 (Nat.card SignType) :=
        (Poly.num c (x := 3) (by decide)).log.of (by rw [Nat.card_eq_fintype_card]; decide)
      rw [add_comm 1]
      exact ((((SizeLog.chunk c).of hi).mul l.exp).more.mul hsign).state (by decide))
  exact ⟨p, fun ar x h1 h2 => by rw [hp _ _ h1 h2]; simp⟩

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl
end
end


section
noncomputable section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Classical

variable {c : Scale} {S : Type}

abbrev Ref (c : Scale) := c.Page × c.Addr

def outer (a : c.Outer) : Ref c := (a.1, a.2.castAdd _)

def inner (a : c.Inner) : Ref c := (a.1, a.2.natAdd _)

def fetch (x : c.Exterior) (u : c.Scratch) (r : Ref c) := Scale.fetch x u r.1 r.2

lemma outer_get (x : c.Exterior) (u : c.Scratch) (a : c.Outer) :
    fetch x u (outer a) = x a := by simp [fetch, Scale.fetch, outer]

lemma inner_get (x : c.Exterior) (u : c.Scratch) (a : c.Inner) :
    fetch x u (inner a) = u a := by simp [fetch, Scale.fetch, inner]

structure Ports (c : Scale) (S : Type) where
  size : c.Size
  live : Finset S
  name : c.Size → S
  number : S → c.Size
  iso : ∀ i s, (i ≤ size ∧ name i = s) ↔ s ∈ live ∧ number s = i

namespace Ports

variable (p : Ports c S)

lemma sum {M : Type} [AddCommMonoid M] (f : S → M) :
    ∑ i ∈ Iic p.size, f (p.name i) = ∑ s ∈ p.live, f s := by
  refine sum_nbij' p.name p.number
    (fun i hi => ((p.iso _ _).mp ⟨mem_Iic.mp hi, rfl⟩).1)
    (fun s hs => mem_Iic.mpr ((p.iso _ _).mpr ⟨hs, rfl⟩).1)
    (fun i hi => ((p.iso _ _).mp ⟨mem_Iic.mp hi, rfl⟩).2)
    (fun s hs => ((p.iso _ _).mpr ⟨hs, rfl⟩).2)
    (fun _ _ => rfl)

lemma arity : p.size.val + 1 = #p.live := by simpa using p.sum fun _ => (1 : ℕ)

variable (k : c.TaskKey) (src : S → Ref c)

def job : c.Job := ⟨p.size, k, src ∘ p.name⟩

lemma uses (a) :
    (p.job k src).uses a = ∑ s ∈ p.live, if (src s).1 = a then 1 else 0 := by
  rw [← p.sum]
  have e : Iic p.size = univ.filter (· ≤ p.size) := by ext; simp
  simp only [Scale.Job.uses, job, Function.comp_apply, e, sum_filter, ← ite_and]
  congr 1

lemma input (x u) {s} (h : s ∈ p.live) :
    (p.job k src).input x u (p.number s) = fetch x u (src s) := by
  obtain ⟨le, n⟩ := (p.iso _ _).mpr ⟨h, rfl⟩
  simp [Scale.Job.input, job, le, n, fetch]

def make (live : Finset S) (hne : live.Nonempty) (small : live.card ≤ c.maxInputs) : Ports c S := by
  have pos := card_pos.mpr hne
  let n : c.Size := ⟨live.card - 1, by omega⟩
  let e : (Iic n) ≃ live := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe]
    simp [n]; omega)
  let name (i : c.Size) := if h : i ∈ Iic n then (e ⟨i, h⟩).val else hne.choose
  let number (s : S) := if h : s ∈ live then (e.symm ⟨s, h⟩).val else n
  refine ⟨n, live, name, number, fun i s => ?_⟩
  rw [← mem_Iic]
  constructor
  · rintro ⟨hi, rfl⟩; simp [name, number, hi, -mem_Iic, Subtype.property]
  · rintro ⟨hs, rfl⟩; simp [name, number, hs, -mem_Iic, Subtype.property]

lemma full [Fintype S] [Nonempty S] (small : Nat.card S ≤ c.maxInputs) :
    ∃ p : Ports c S, p.live = univ :=
  ⟨make univ univ_nonempty (by simpa [Nat.card_eq_fintype_card] using small), rfl⟩

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Ports
end
end


section
noncomputable section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

variable {c : Scale} {A S I K : Type}
  [Fintype S] [Fintype I]

structure Validator (c : Scale) (A S K : Type) [Fintype S] where
  ports : Ports c S
  full : ports.live = univ
  key : A × Report c K → c.TaskKey

namespace Validator

variable (v : Validator c A S K)

def job (a : A) (r : Report c K) (src : S → c.Inner) :=
  v.ports.job (v.key (a, r)) (inner ∘ src)

lemma uses (a r src p) :
    (v.job a r src).uses p = ∑ s, if (src s).1 = p then 1 else 0 := by
  rw [job, Ports.uses, v.full]; rfl

variable (test : A → I → (S → Bits c.q) → Mark K)

def Need (d : c.Dictionary) : Prop :=
  ∀ a r src x u, (v.job a r src).eval d x u =
    bitSign (Claims (fun i => test a i (u ∘ src)) r)

lemma build [Finite A] [Nonempty S] [Finite K]
    (hf : ∀ a i (label : S → c.Size),
      Read (fun z => test a i (z ∘ label)) (fun _ => probe c))
    (hi : Nat.card I ≤ c.q / c.p ^ (shield 300))
    (hk : Nat.card K ≤ c.p ^ (shield 32))
    (ha : Nat.clog 2 (Nat.card A) ≤ c.p ^ (shield 400))
    (hs : Nat.card S ≤ c.maxInputs)
    {n} (hn : n < c.p) :
    ∃ v : Validator c A S K, Reserved n (n + 1) (v.Need test) := by
  obtain ⟨p, full⟩ := Ports.full hs
  let P (t : A × Report c K) (r : c.Processor) := ∀ ar z, 1 ≤ ar →
    r.eval ar z = bitSign (Claims (fun i => test t.1 i (z ∘ p.number)) t.2)
  obtain ⟨key, le, d, hd⟩ := dedicate P (fun t =>
    scan_check t.2 _ (fun i => hf t.1 i p.number) hi hk) (by
      have b : SizeLog c (2 + 32) (Nat.card (Report c K)) := by
        change SizeLog _ _ (Nat.card (K → Fin (c.H ^ 8)))
        rw [Nat.card_fun,Nat.card_fin]
        exact (SizeLog.radBound c).pow (Poly.shr hk)
      rw [Nat.card_prod,keyspace,shield_eq]
      exact ((SizeLog.ofCl (Poly.shr ha)).mul b).cl.limit (by decide)) hn
  let w : Validator c A S K := ⟨p, full, key⟩
  refine ⟨w, le, d, fun e he a r src x u => ?_⟩
  let j := w.job a r src
  have inp : j.input x u ∘ p.number = u ∘ src := by
    funext s
    exact (p.input _ _ _ _ (show s ∈ p.live by simp [full])).trans (inner_get ..)
  have h := hd e he (a, r) j.size (j.size.val + 1) (j.input x u) (by omega)
  rw [inp] at h
  exact h

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Validator
end
end


section
noncomputable section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Classical

abbrev SiteBit (c : Scale) := c.Inner × Fin c.q

def depth {c : Scale} (a : c.Inner) := a.2.val

def volume (c : Scale) := Nat.card (SiteBit c)

structure Tape (c : Scale) (X : Type) where
  I : Type
  [finite : Finite I]
  loc : I ↪ SiteBit c
  project : (I → Bool) ≃ X

instance {c : Scale} {X : Type} (t : Tape c X) : Finite t.I := t.finite

variable {c : Scale} {X Y : Type}

namespace Tape

variable (t : Tape c X)

def get (u : c.Scratch) : X := t.project fun i => u (t.loc i).1 (t.loc i).2

def fee : ℕ := Nat.card t.I

lemma card : Nat.card X = 2 ^ t.fee := by
  rw [← Nat.card_congr t.project, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool]
  rfl

def Before (d : ℕ) : Prop := ∀ i, depth (t.loc i).1 < d

def After (d : ℕ) : Prop := ∀ i, d ≤ depth (t.loc i).1

lemma fee_le {d} (h : t.Before d) : t.fee ≤ c.pageCount * d * c.q := by
  let f (i : t.I) : (c.Page × Fin d) × Fin c.q :=
    (((t.loc i).1.1, ⟨_, h i⟩), (t.loc i).2)
  have inj : Function.Injective f := by
    intro i j e
    simp only [f, depth, Prod.mk.injEq, Fin.mk.injEq] at e
    exact t.loc.injective (Prod.ext (Prod.ext e.1.1 (Fin.ext e.1.2)) e.2)
  simpa only [Nat.card_prod, Scale.Page, Nat.card_fin, fee] using
    Nat.card_le_card_of_injective f inj

lemma fiber_eq (x y : X) : #{u | t.get u = x} = #{u | t.get u = y} := by
  let perm := Function.extend t.loc
    (fun i => Equiv.swap (t.project.symm x i) (t.project.symm y i))
    (fun _ => Equiv.refl _)
  let e : c.Scratch ≃ c.Scratch := Equiv.piCongrRight fun a =>
    Equiv.piCongrRight fun b => perm (a, b)
  apply card_equiv e
  intro u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, get, ← Equiv.eq_symm_apply, funext_iff]
  refine forall_congr' fun i => ?_
  change _ ↔ perm (t.loc i) (u _ _) = _
  rw [show perm (t.loc i) = Equiv.swap (t.project.symm x i) (t.project.symm y i) from
      t.loc.injective.extend_apply _ _ _]
  constructor
  · intro h
    rw [h, Equiv.swap_apply_left]
  · intro h
    exact (Equiv.swap _ _).injective (h.trans (Equiv.swap_apply_left _ _).symm)

lemma fiber [Finite X] (x : X) :
    (#{u | t.get u = x} : ℚ) = 2 ^ ((volume c : ℤ) - t.fee) := by
  let := Fintype.ofFinite X
  have n : Fintype.card (c.Scratch) = 2 ^ volume c := by
    simp [Scale.Scratch, Bits, volume, SiteBit, Nat.card_eq_fintype_card, ← pow_mul']
  rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, zpow_natCast]
  rw [eq_div_iff (by positivity), mul_comm]
  norm_cast
  rw [← t.card, Nat.card_eq_fintype_card, ← n]
  rw [← smul_eq_mul, ← card_univ, ← sum_const]
  rw [sum_congr rfl (fun y _ => t.fiber_eq x y)]
  exact (sum_card_fiberwise_eq_card_filter univ univ t.get).trans (by simp)

variable (s : Tape c Y) {d : ℕ} (ht : t.Before d) (hs : s.After d)

def join (ht : t.Before d) (hs : s.After d) : Tape c (X × Y) where
  I := t.I ⊕ s.I
  loc := {
    toFun := Sum.elim t.loc s.loc
    inj' := by
      have h (i j) : t.loc i ≠ s.loc j := fun e => by
        have hi := ht i
        rw [e] at hi
        exact hi.not_ge (hs j)
      rintro (i | i) (j | j) e
      · exact congrArg _ (t.loc.injective e)
      · exact (h _ _ e).elim
      · exact (h _ _ e.symm).elim
      · exact congrArg _ (s.loc.injective e) }
  project := (Equiv.sumArrowEquivProdArrow ..).trans (t.project.prodCongr s.project)

lemma get_join (u) : (t.join s ht hs).get u = (t.get u, s.get u) := rfl

lemma before_join {d'} (le : d ≤ d') (last : s.Before d') : (t.join s ht hs).Before d' := by
  rintro (i | i)
  · exact (ht i).trans_le le
  · exact last i

lemma fee_join : (t.join s ht hs).fee = t.fee + s.fee := Nat.card_sum

end Tape

lemma Tape.uniform (t : Tape c X) [Finite X] (x : X) (v : ℚ) :
    (∑ u, if t.get u = x then v else 0) = 2 ^ ((volume c : ℤ) - t.fee) * v := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, t.fiber]

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl
end
end


section
noncomputable section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

variable (c : Scale)

def word := c.p ^ (shield 128)

abbrev Word := Bits (word c)

def strip := c.T ^ 2 / c.p ^ 13

structure Offset (Y : Type) where
  bit : (Y × Fin (word c)) ↪ Fin c.q

structure Placement (B : Type) where
  loc : B ↪ c.Inner
  start : ℕ
  assign b : depth (loc b) ∈ Ico start (start + strip c)

variable {c : Scale} {B Y : Type}

def offset [Finite Y] (small : Nat.card Y ≤ c.q / word c) : Offset c Y := by
  letI := Fintype.ofFinite Y
  exact ⟨(Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,←Nat.card_eq_fintype_card]
    exact (Nat.mul_le_mul_right _ small).trans (Nat.div_mul_le_self ..))).some⟩

lemma placement [Finite B] (start : ℕ) (h : start + strip c ≤ c.innerFill)
    (small : Nat.card B ≤ c.pageCount * strip c) :
    ∃ p : Placement c B, p.start = start := by
  let := Fintype.ofFinite B
  obtain ⟨e⟩ : Nonempty (B ↪ c.Page × Fin (strip c)) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa only [Scale.Page,Fintype.card_prod,Fintype.card_fin,Nat.card_eq_fintype_card] using small)
  let k (b : B) := start + (e b).2.val
  let loc (b : B) : c.Inner := ((e b).1, ⟨k b, by unfold k; omega⟩)
  have inj : Function.Injective loc := by
    intro a b eq
    simp only [loc, Prod.mk.injEq, Fin.mk.injEq, k, Nat.add_left_cancel_iff] at eq
    exact e.injective (Prod.ext eq.1 (Fin.ext eq.2))
  refine ⟨⟨⟨loc, inj⟩, start, fun b => ?_⟩, rfl⟩
  change k b ∈ _
  rw [mem_Ico]
  unfold k
  omega

def Offset.see (o : Offset c Y) (x : Bits c.q) (y : Y) : Word c :=
  fun b => x (o.bit (y, b))

lemma Offset.read (o : Offset c Y) (i : c.Size) (y : Y) :
    Read (fun x => o.see (x i) y) (fun _ => word c) :=
  (Read.array (fun b => Read.bit i (o.bit (y, b)))).le (by simp)

namespace Placement

variable (p : Placement c B)

lemma charge [Fintype B] (a : c.Page) : (∑ b, if (p.loc b).1 = a then 1 else 0) ≤ strip c := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  apply le_trans (card_le_card_of_injOn (fun b => depth (p.loc b))
      (fun b _ => p.assign b) ?_)
  · simp
  · intro b hb b' hb' eq
    exact p.loc.injective (Prod.ext ((mem_filter.mp hb).2.trans
      (mem_filter.mp hb').2.symm) (Fin.ext eq))

variable [Finite B] [Finite Y] (o : Offset c Y)

def tape : Tape c (B × Y → Word c) where
  I := (B × Y) × Fin (word c)
  loc := {
    toFun i := (p.loc i.1.1, o.bit (i.1.2, i.2))
    inj' := by
      rintro ⟨⟨b, y⟩, i⟩ ⟨⟨d, z⟩, j⟩ h
      simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      rfl }
  project := Equiv.curry ..

lemma before : (p.tape o).Before (p.start + strip c) :=
  fun i => (mem_Ico.mp (p.assign i.1.1)).2

lemma after : (p.tape o).After p.start :=
  fun i => (mem_Ico.mp (p.assign i.1.1)).1

lemma get (u) (b y) : (p.tape o).get u (b, y) = o.see (u (p.loc b)) y := rfl

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Placement
end
end
end

section
/- Explicit grade estimates for finite tables and circuit costs. -/
noncomputable section
open Conjectures.Bsd.FlatsIndstepDeployApiV1 (sortCost)
namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open Scale

theorem tollPower (c : Scale) (n : ℕ) : toll c n = c.E / c.H * c.p ^ n := by
  rw [toll, c.p_eq, ← pow_mul, Nat.mul_comm n]

def Toll (c : Scale) (u x : ℕ) := x ≤ toll c u

namespace Toll

variable {c : Scale} {x y u v n w k : ℕ}

theorem out (a : Toll c u x) : x ≤ toll c u := a

theorem asPower (a : Toll c u x) : x ≤ c.E / c.H * c.p ^ u := (tollPower c u) ▸ a.out

theorem power (a : x ≤ c.E / c.H * c.p ^ u) : Toll c u x := by
  rw [Toll,tollPower]; exact a

theorem raw (c : Scale) (u : ℕ) : Toll c u (toll c u) := le_rfl

theorem sh (c : Scale) (u : ℕ) : Toll c u (toll c (shield u)) := by
  rw [shield_eq]; exact raw c u

theorem of (a : Toll c u x) (e : y ≤ x) : Toll c u y := e.trans a.out

theorem up (a : Toll c u x) (h : u ≤ v) : Toll c v x :=
  power (a.asPower.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Poly.pos c) h)))

theorem lim (a : Toll c u x) (h : u ≤ v) : x ≤ toll c v := (a.up h).out

theorem shielded (a : Toll c u x) (h : u ≤ v) : x ≤ toll c (shield v) := by
  rw [shield_eq]; exact a.lim h

theorem mul (a : Toll c u x) (b : Poly c v y) : Toll c (u+v) (x*y) := by
  apply power
  rw [pow_add, ← mul_assoc]
  exact Nat.mul_le_mul a.asPower b.out

theorem left (a : Toll c u x) (b : Poly c v y) : Toll c (u+v) (y*x) := by
  rw [Nat.mul_comm y]
  exact a.mul b

theorem add (a : Toll c u x) (b : Toll c v y) : Toll c (max u v + 1) (x+y) := by
  apply power
  have e := Nat.add_le_add (a.up (le_max_left u v)).asPower (b.up (le_max_right u v)).asPower
  rw [pow_succ, ← mul_assoc]
  rw [← mul_two] at e
  exact e.trans (Nat.mul_le_mul_left _ (Poly.two c))

theorem half (c : Scale) : c.dH + c.h / 2 ≤ c.eLog := by
  obtain ⟨_, _, _, _, _, _, _, hJ, hH, ht, hh⟩ := c.levels
  unfold eLog boxLog
  have hs := c.levels.p
  omega

theorem large (c : Scale) : 2 ^ (c.h/2) ≤ c.E / c.H := by
  rw [c.e_pow,c.H_eq,expDiv]
  · exact expLe (by have := half c; omega)
  · have := half c; omega

theorem lo (c : Scale) : 1 ≤ c.E / c.H :=
  (show 1 ≤ (2 : ℕ) ^ (c.h/2) from Nat.one_le_pow _ _ (by decide)).trans (large c)

theorem plain (a : Poly c u x) : Toll c u x :=
  power (a.out.trans (Nat.le_mul_of_pos_left _ (lo c)))

theorem narrow (c : Scale) : Toll c 0 (2 ^ (c.h/2)) := by
  apply power; rw [pow_zero, mul_one]; exact large c

theorem hwidth (c : Scale) : Poly c 10000 c.h := Poly.shr c.h_eq.le

theorem graph (c : Scale) : Toll c 400 c.graphSize := by
  have s : c.s ≤ c.p := by
    rw [c.s_eq,c.p_eq]
    apply expLe
    have := c.levels.p
    omega
  have d : c.H ∣ c.E := by
    rw [c.H_eq,c.e_pow]
    exact pow_dvd_pow 2 (by have := half c; omega)
  apply power
  rw [Scale.graphSize, Scale.graphExp, shield_eq]
  calc
    _ = c.E / c.H * c.s ^ 400 := by
      rw [Nat.mul_comm (c.E / c.H), Nat.mul_comm c.E, Nat.mul_div_assoc _ d]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left s _)

theorem base (f : Format c) : Toll c 401 (Nat.card f.B) :=
  ((graph c).left (Poly.le f.early)).of f.bases

theorem graph_log (c : Scale) : SizeLog c 10003 c.E := by
  have ht : Poly c 1 c.dT := by
    apply Poly.le
    have h := c.s_strong
    have hs : c.s ≤ c.p := by
      rw [c.s_eq,c.p_eq]; apply expLe
      have := c.levels.p
      omega
    omega
  have prod := (Poly.le (Poly.dp c)).mul (Poly.num c (x := 10000) (by decide))
  have a := ht.add ((hwidth c).add prod)
  rw [c.e_pow]
  exact ((a.of (show c.eLog ≤ _ by unfold Scale.eLog Scale.boxLog; omega)).up (by decide)).exp

theorem budget_log (a : Toll c u x) (h : u ≤ 1000000000000000000) : SizeLog c 10004 x := by
  have t := (graph_log c).mul ((Poly.unit c 1).log.pow (Poly.num c h))
  rw [pow_one] at t
  exact t.of (a.asPower.trans (Nat.mul_le_mul_right _ (Nat.div_le_self _ _)))

theorem smallPow {k : ℕ} (c : Scale) (h : k ≤ 1000) : Poly c 1 (2 ^ shield k) := by
  apply Poly.le
  rw [shield_eq,c.p_eq]
  apply expLe
  obtain ⟨_, a,b,d,e,f,g,_⟩ := c.levels
  omega

theorem sortWide (hi : Toll c 100001 n) (hw : Poly c 40001 w) (hk : k ≤ 1000) :
    Toll c 170000 (2 ^ shield k * sortCost n w) := by
  have a := (Poly.one c).add (hi.budget_log (by decide)).cl
  have p := ((plain (Poly.one c)).add hi).left (smallPow (k := 64) c (by decide))
  exact ((((p.mul (a.pow 2)).mul (a.add hw)).left (smallPow c hk)).up (by decide))

theorem sort (hi : Toll c 100000 n) (hw : Poly c 40000 w) (hk : k ≤ 1000) :
    Toll c 170000 (2 ^ shield k * sortCost n w) :=
  sortWide (hi.up (by decide)) (hw.up (by decide)) hk

theorem tab (hi : Toll c 100000 n) (hw : Poly c 40000 w) :
    Toll c 170000 (2 ^ shield 1000 * sortCost (2 ^ (c.h / 2) + n) (c.h + w)) :=
  sortWide ((narrow c).add hi) ((hwidth c).add hw) le_rfl

end Toll

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/HeckeWeil/Flats/Press/Stage, Stock.
Modified for the frozen system with explicit cost and growth estimates.
https://www.apache.org/licenses/LICENSE-2.0 -/
open scoped Classical
open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.UpperFlatsV1
open Conjectures.Bsd.ShaFlatsIndstepV1



section
noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Classical

variable (c : Scale)

def charge := toll c (shield 1000000000)

def rent := c.T ^ 2 / c.p ^ 5

def floorAt (n : ℕ) := n * strip c

def aim := 64 * c.r * c.E

def quality (n : ℕ) := 32 * c.r * c.E - n

structure Stage where
  Public : Type
  [bus : Bus Public]
  Local : Type
  view : c.Scratch → Local
  ok : Public → Local → Prop
  value : Public → Local → c.Exterior → ℚ

instance {c : Scale} (s : Stage c) : Bus s.Public := s.bus

variable {c : Scale}

def audit {I : Type} [Fintype I] (d : c.Dictionary) (x : c.Exterior) (u : c.Scratch)
    (a : Prop × (I → c.Job)) : ℚ :=
  if a.1 then ∏ i, ((a.2 i).eval d x u : ℚ) else 0

def yes (P : Prop) : ℚ := if P then 1 else 0

structure Draft (s t : Stage c) where
  Seed : Type
  Secret : Type
  Index : Type
  [fin_seed : Fintype Seed]
  [fin_secret : Fintype Secret]
  [fin_index : Fintype Index]
  [bus : Bus Seed]
  [pins : Finite (Bus.Pin Seed)]
  [ready : Ready Seed]
  
  tape : Tape c Secret
  
  need : c.Dictionary → Prop
  valid : s.Public → s.Local → Seed → Secret → Prop
  
  info : s.Public → Seed → t.Public
  
  hide : s.Local → Secret → t.Local
  
  jobs : s.Public → Seed → Prop × (Index → c.Job)

section
variable {s t : Stage c} (v : Draft s t)
instance : Fintype v.Seed := v.fin_seed
instance : Fintype v.Secret := v.fin_secret
instance : Fintype v.Index := v.fin_index
instance : Bus v.Seed := v.bus
instance : Finite (Bus.Pin v.Seed) := v.pins
instance : Ready v.Seed := v.ready
end

namespace Draft

variable {s t : Stage c} (v : Draft s t)

def plan (p : s.Public × v.Seed) := (v.info p.1 p.2, v.jobs p.1 p.2)

def pay (a : s.Public) (b : s.Local) (x : c.Exterior) (i : v.Seed) (j : v.Secret) : ℚ :=
  if v.valid a b i j then t.value (v.info a i) (v.hide b j) x else 0

structure Sound (start length precision : ℕ) : Prop where
  width_le : width v.Seed ≤ length * charge c
  count : Nat.card v.Index ≤ length * charge c
  before : v.tape.Before (floorAt c (start + length))
  after : v.tape.After (floorAt c start)
  dict : Reserved start (start + length) v.need
  gates : Gates v.plan (length * charge c - 1)
  view (u) : t.view u = v.hide (s.view u) (v.tape.get u)
  ok (a b i j) : s.ok a b → v.valid a b i j → t.ok (v.info a i) (v.hide b j)
  load (a b i j p) : s.ok a b → v.valid a b i j →
    (∑ k, ((v.jobs a i).2 k).uses p) ≤ length * rent c
  test (a u i d x) : s.ok a (s.view u) → v.need d →
    audit d x u (v.jobs a i) = yes (v.valid a (s.view u) i (v.tape.get u))
  near (a b x) : s.ok a b →
    NearV3 precision (s.value a b x) (∑ i, ∑ j, v.pay a b x i j)

end Draft

def Advance (s t : Stage c) (start length : ℕ) : Prop :=
  ∃ v : Draft s t, v.Sound start length (aim c)

def Run (s t : Stage c) (n : ℕ) : Prop :=
  0 < n ∧ ∃ v : Draft s t, v.Sound 0 n (quality c n)

variable {I J A : Type}

def concat (x : I → A) (y : J → A) : I ⊕ J → A := Sum.elim x y

lemma concat_gates [Bus A] :
    Gates (fun p : (I → A) × (J → A) => concat p.1 p.2) 0 := by
  refine Makes.sub ?_
  rintro _ ⟨⟨i | j, k⟩, rfl⟩
  · exact ⟨Sum.inl ⟨i, k⟩, rfl⟩
  · exact ⟨Sum.inr ⟨j, k⟩, rfl⟩

def serialTest (a : Prop × (I → c.Job)) (b : Prop × (J → c.Job)) :=
  (a.1 ∧ b.1, concat a.2 b.2)

lemma audit_serial [Fintype I] [Fintype J] (d : c.Dictionary) (x u)
    (a : Prop × (I → c.Job)) (b : Prop × (J → c.Job)) :
    audit d x u (serialTest a b) = audit d x u a * audit d x u b := by
  by_cases h : a.1 <;> by_cases k : b.1 <;>
    simp [audit, serialTest, h, k, Fintype.prod_sum_type, concat]

lemma rent_serial [Fintype I] [Fintype J]
    (a : Prop × (I → c.Job)) (b : Prop × (J → c.Job)) (p : c.Page) :
    (∑ k, ((serialTest a b).2 k).uses p) =
      (∑ k, (a.2 k).uses p) + ∑ k, (b.2 k).uses p := by
  rw [Fintype.sum_sum_type]; rfl

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl
end
end

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl
open Scale
noncomputable section

lemma pPower (c : Scale) : 2 ≤ c.p := Poly.two c
lemma charge_eq (c : Scale) : charge c = c.E / c.H * c.p ^ 1000000000 := by
  rw [charge,toll,shield_eq,c.p_eq,← pow_mul,mul_comm 1000000000]
lemma graph_eq (c : Scale) : c.graphSize = c.E / c.H * c.s ^ 400 := by
  have h : c.H ∣ c.E := by
    rw [c.H_eq,c.e_pow]
    apply pow_dvd_pow 2
    unfold Scale.eLog
    obtain ⟨_,_,_,_,_,_,_,_,e,y,_⟩ := c.levels;omega
  rw [graphSize,graphExp,shield_eq,Nat.mul_comm c.E, Nat.mul_div_assoc _ h, Nat.mul_comm (c.E / c.H)]
lemma graph_fit (c : Scale) : c.graphSize ≤ c.E / c.H * c.p := by
  rw [graph_eq,c.s_eq,c.p_eq,←pow_mul]
  apply Nat.mul_le_mul_left
  apply expLe
  have := c.levels.p
  omega

lemma slot_space {c : Scale} {n : ℕ} (hn : n ≤ c.p) : floorAt c n ≤ c.innerFill := by
  have hr : c.r ^ shield 2000 ≤ c.p := by
    rw [c.r_eq,c.p_eq,shield_eq,←pow_mul]
    apply expLe
    obtain ⟨_,_,_,_,a,b,d,_⟩ := c.levels
    omega
  rw [floorAt,strip,innerFill]
  apply (Nat.le_div_iff_mul_le (by rw [c.r_eq]; positivity)).mpr
  rw [mul_comm n, mul_assoc]
  refine (Nat.mul_le_mul_left _ ?_).trans (Nat.div_mul_le_self ..)
  have h := Nat.mul_le_mul hn hr
  rw [←sq] at h
  exact h.trans (Nat.pow_le_pow_right (Poly.pos c) (by decide))

lemma scaleSeats (c : Scale) :
    c.E / c.H * c.p ^ 4 ≤ c.pageCount * strip c := by
  have B : c.dT ≤ c.boxLog := by
    unfold boxLog
    obtain ⟨_,_,_,_,_,_,r,j,_,t,l⟩ := c.levels
    omega
  have J : c.dH ≤ c.dT := by
    have := c.levels.t;have := c.dH_eq;omega
  have a : c.dJ ≥ 1000000000000000000 * c.dp := c.levels.j
  have j := c.dH_eq
  have t := c.levels.t
  have l := c.levels.big
  have r := c.levels.p
  have f := c.levels.j
  have he : c.dH ≤ c.eLog := J.trans (Nat.le_add_right ..)
  have hF : c.qLog + c.dT ≤ c.boxLog := by unfold qLog boxLog;omega
  have ea : c.E / c.H * c.p ^ 4 = 2 ^ (c.eLog - c.dH + c.dp * 4) := by
    rw [c.e_pow,c.H_eq,expDiv he,c.p_eq,←pow_mul,←pow_add]
  have eb : strip c = 2 ^ (c.dT * 2 - c.dp * 13) := by
    rw [strip,c.T_eq,c.p_eq,←pow_mul,←pow_mul,expDiv (by omega)]
  have ec : c.P / c.q / c.T = 2 ^ (c.boxLog - c.qLog - c.dT) := by
    rw [c.box_pow,c.q_pow,c.T_eq,expDiv (by omega),expDiv (by omega)]
  rw [pageCount,ea,eb,ec,mul_assoc,←pow_add]
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) c.k_lower))
  apply expLe
  unfold eLog qLog
  unfold qLog at hF
  omega

variable {c : Scale}
lemma laneSpace (f : Format c) : Nat.card f.X ≤ c.q / word c := by
  change Nat.card (Vec f.n × Vec (lo c)) ≤ _
  rw [Nat.card_prod,card_vector,card_vector, ← pow_add]
  have a := f.high
  have b := c.levels.j
  have d := c.dH_eq
  apply (Nat.le_div_iff_mul_le (by rw [word,c.p_eq];positivity)).mpr
  rw [word,shield_eq,c.p_eq,←pow_mul,←pow_add,c.q_pow]
  apply expLe
  unfold lo hi block qLog
  unfold hi at a
  rw [shield_eq]
  omega

lemma baseSpace (f : Format c) : Nat.card f.B ≤ c.E / c.H * c.p ^ 2 := by
  apply f.bases.trans
  rw [mul_comm f.progress,sq,← mul_assoc]
  exact Nat.mul_le_mul (graph_fit c) f.early

end
end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl


section
noncomputable section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Circuit Classical

variable {c : Scale}

namespace Format

variable (f : Format c)

abbrev Code := Bits f.codeBits

abbrev Pos := f.B × f.X

abbrev File := f.Pos → Word c

end Format

structure Stock (f : Format c) where
  p : Placement c f.B
  o : Offset c f.X
  short : Word c → f.Code
  decode : f.Code → Gate f.D f.J

def radius (c : Scale) := c.E * c.H ^ 20

variable (f : Format c)

structure Header where
  graph : f.Graph
  lines : f.Lines
  exponent : Signed (radius c)

def headerTuple : Header f ≃ f.Graph × f.Lines × Signed (radius c) where
  toFun a := (a.graph,a.lines,a.exponent)
  invFun a := ⟨a.1,a.2.1,a.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
set_option synthInstance.maxSize 2048 in
instance : Bus (Header f) := Bus.equiv (headerTuple f)
set_option synthInstance.maxSize 2048 in
instance : Finite (Bus.Pin (Header f)) :=
  inferInstanceAs (Finite (Bus.Pin (f.Graph × f.Lines × Signed (radius c))))

variable {f : Format c}

namespace Stock

variable (s : Stock f)

def tape := s.p.tape s.o

def gate (w : Word c) := s.decode (s.short w)

def row (a : Header f) (b : f.File) : f.Row :=
  ⟨a.graph, s.gate ∘ b⟩

structure Valid (weight : Weight) (limit : ℕ) (a : Header f) (b : f.File) : Prop where
  thin : a.lines.Thin
  good : (s.row a b).web.Good
  small : (s.row a b).Small
  load z : (s.row a b).web.load z ≤ f.loadCap
  safe : (s.row a b).web.potential weight ≤ limit

def value (a : Header f) (b : f.File) (x : c.Exterior) : ℚ :=
  2 ^ a.exponent.val * ((s.row a b).eval (a.lines.ext (air x)) : ℚ)

abbrev stage (weight : Weight) (limit : ℕ) : Stage c where
  Public := Header f
  Local := f.File
  view := s.tape.get
  ok := s.Valid weight limit
  value := s.value

namespace Valid

variable {s : Stock f} {weight : Weight} {limit : ℕ} {a : Header f} {b : f.File}

lemma W (h : s.Valid weight limit a b) : (s.row a b).web.W ≤ limit := by
  exact_mod_cast ((s.row a b).web.potential_ge weight).trans h.safe

lemma far (h : s.Valid weight limit a b) (x : c.Exterior)
    (e : aim c + limit ≤ a.exponent.val.natAbs) :
    NearV3 (aim c) (s.value a b x) 0 := by
  refine NearV3.far _ (Coeff.mono ⟨⟨_, rfl⟩, ?_⟩ h.W) e
  exact_mod_cast (s.row a b).abs_eval_le h.small _

end Valid
end Stock

lemma file_encode {A : Type} [Finite A] (h : Nat.clog 2 (Nat.card A) ≤ word c) :
    Nonempty (A ↪ Word c) := by
  let := Fintype.ofFinite A
  exact Function.Embedding.nonempty_of_card_le (by
    simpa only [Word,Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.card_eq_fintype_card] using
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp h)

def spacing (f : Format c) : Offset c f.X := offset (laneSpace f)

lemma place {B : Type} [Finite B] (n) (room : n < c.p)
    (small : Nat.card B ≤ c.E / c.H * c.p ^ 4) :
    ∃ p : Placement c B, p.start = floorAt c n :=
  placement _ (by
    rw [show floorAt c n + strip c = floorAt c (n+1) by rw [floorAt, floorAt,Nat.succ_mul]]
    exact slot_space room) (small.trans (scaleSeats c))

lemma Stock.create (f : Format c) (n : ℕ) (room : n < c.p) {A : Type} [Finite A]
    (read : A → Gate f.D f.J) (small : Nat.clog 2 (Nat.card A) ≤ f.codeBits) :
    ∃ (s : Stock f) (write : A ↪ Word c),
      s.p.start = floorAt c n ∧ ∀ a, s.gate (write a) = read a := by
  let := Fintype.ofFinite A
  obtain ⟨p, hp⟩ := place (B := f.B) n room ((baseSpace f).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Poly.pos c) (by decide))))
  obtain ⟨k⟩ : Nonempty (A ↪ f.Code) := Function.Embedding.nonempty_of_card_le (by
      simpa only [Format.Code,Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.card_eq_fintype_card] using
        (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp small)
  obtain ⟨w⟩ := file_encode (A := f.Code) (c := c) (by
    apply Nat.clog_le_of_le_pow
    rw [show Nat.card f.Code = 2 ^ f.codeBits by simp [Format.Code,Bits],word]
    apply Scale.expLe
    exact ((Poly.le f.early).mul (Poly.unit c 20)).shielded (by decide))
  let d := Function.extend k read (fun _ => ⟨fun _ => 0, fun _ _ => 0⟩)
  refine ⟨⟨p, spacing f, Function.invFun w, d⟩, k.trans w, hp, fun a => ?_⟩
  change d (Function.invFun w (w (k a))) = _
  rw [Function.leftInverse_invFun w.injective]
  exact k.injective.extend_apply ..

lemma prod_yes {I : Type} [Fintype I] (P : I → Prop) :
    ∏ i, yes (P i) = yes (∀ i, P i) := by
  by_cases h : ∀ i, P i
  · simp [yes, h]
  rw [show yes (∀ i, P i) = 0 from ite_eq_right h]
  obtain ⟨i, hi⟩ := not_forall.mp h
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

lemma cast_bitSign (P : Prop) : (bitSign P : ℚ) = yes P := by
  by_cases h : P <;> simp [bitSign, yes, h]

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl
end
end
end

section
/- Size estimates for the first and last compression passes. -/
noncomputable section
namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl
namespace Caps

variable (c : Scale)

lemma Mp : c.M ≤ c.p := by
  refine le_trans ?_ (Poly.dp c)
  obtain ⟨_,a,b,d,e,f,g,_⟩ := c.levels; omega

lemma kp : c.k ≤ c.p := c.k_upper.trans (Mp c)
lemma sp : c.s ≤ c.p := by
  rw [c.s_eq,c.p_eq]
  exact Scale.expLe (by have := c.levels.p;omega)

lemma pH {m : ℕ} (h : m ≤ 10 ^ 18) : c.p ^ m ≤ c.H := by
  rw [c.p_eq,c.H_eq,←pow_mul]
  apply Scale.expLe
  have h1 := Nat.mul_le_mul_right c.dp h
  rw [mul_comm] at h1
  have h2 := Conjectures.Bsd.FlatsIndstepDeployApiV1.ScaleAux.dJ_ge c
  exact h1.trans (h2.trans (by rw [c.dH_eq];omega))

lemma pE : c.p ≤ c.E := by
  rw [c.p_eq,c.e_pow]
  have := c.levels.j
  have := c.levels.t
  apply Scale.expLe
  unfold Scale.eLog
  omega

lemma Hlog : SizeLog c 1 c.H := SizeLog.big c
lemma Tlog : SizeLog c 10000 c.T := by
  rw [c.T_eq]
  exact ((Toll.hwidth c).of (by have := c.levels.big;omega)).exp
lemma Plog : SizeLog c 10003 c.P :=
  (Toll.graph_log c).of (by rw [c.E_eq];exact Nat.le_mul_of_pos_left _ c.t_pos)

lemma page_log : SizeLog c 10004 c.pageCount := by
  have h : SizeLog c 2 (2 * c.k) := ((Poly.num c (x := 2) (by decide)).mul (Poly.le (kp c))).log
  exact h.mul ((Plog c).of ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)))

lemma addr_log : SizeLog c 10002 (c.extFill + c.innerFill) := by
  have h := (Tlog c).pow (Poly.num c (x := 2) (by decide))
  have t : c.extFill + c.innerFill ≤ c.T ^ 2 + c.T ^ 2 :=
    Nat.add_le_add (Nat.sub_le ..) (Nat.div_le_self ..)
  apply SizeLog.of _ t
  rw [← mul_two]
  exact h.mul ((Poly.num c (x := 2) (by decide)).log)

lemma job_width : Poly c 11000 (width c.Job) := by
  change Poly c _ (width (c.Size × c.TaskKey × (c.Size → c.Page × c.Addr)))
  rw [width_prod, width_prod]
  change Poly c 11000 (width (Fin c.maxInputs) + (width (Bits c.keyBits) +
    width (Fin c.maxInputs → Fin c.pageCount × Fin (c.extFill+c.innerFill))))
  rw [width_fin,width_bits,width_fun,Nat.card_fin,width_prod,width_fin,width_fin]
  have a : Poly c 128 c.maxInputs := Poly.shr le_rfl
  have b : Poly c 512 c.keyBits := Poly.shr le_rfl
  exact (a.log.cl.add (b.add (a.mul ((page_log c).cl.add (addr_log c).cl)))).up (by decide)

lemma signed_width {x n : ℕ} (h : SizeLog c n x) :
    Poly c (max 1 n+2) (width (Signed x)) := by
  rw [Conjectures.Bsd.FlatsIndstepDeployApiV1.SignedAux.width_eq]
  exact (((Poly.num c (x := 2) (by decide)).log.mul h).more).cl

lemma graphExp : SizeLog c 10004 c.graphExp := by
  rw [Scale.graphExp, shield_eq]
  exact (Toll.graph_log c).mul (((Poly.le (sp c)).pow 400).log)

lemma shellExp : SizeLog c 10004 c.shellExp := by
  have r : c.r ≤ c.p := by
    rw [c.r_eq, c.p_eq]
    have := c.levels.ds
    have := c.levels.s
    have := c.levels.p
    exact Scale.expLe (by omega)
  exact (((Poly.le r).pow 3).log.mul (Toll.graph_log c))

lemma pages : c.pageCount * c.T ^ 2 * c.q = 2 * c.k * c.E := by
  have eq : c.P / c.q / c.T * (c.q * c.T) = c.P := by
    rw [Nat.div_div_eq_div_mul, Nat.div_mul_cancel (Conjectures.Bsd.FlatsIndstepDeployApiV1.ScaleAux.q_mul_T_dvd_P c)]
  rw [Scale.pageCount, c.E_eq]
  calc
    _ = 2 * c.k * (c.T * (c.P / c.q / c.T * (c.q * c.T))) := by ring
    _ = _ := by rw [eq]

lemma toll_le {n : ℕ} (hn : n ≤ 10 ^ 18) : toll c n ≤ c.E := by
  rw [tollPower]
  exact (Nat.mul_le_mul_left _ (pH c hn)).trans (Nat.div_mul_le_self ..)

lemma poll_pos (n : ℕ) : 0 < toll c n := by
  rw [tollPower]; exact Nat.mul_pos (Toll.lo c) (pow_pos (Poly.pos c) _)

lemma p_unit : Poly c 1 c.p := Poly.le le_rfl

lemma L_def : L c = c.p ^ 2000 := by
  rw [L, block, shield_eq, c.p_eq, ← pow_mul, mul_comm 2000]

lemma loL : Fintype.card (Vec (lo c)) * L c = c.q := by
  rw [card_vec,L, ←pow_add,c.q_pow]
  congr 1
  unfold lo hi block Scale.qLog
  rw [shield_eq]
  have := c.levels.j
  have := c.dH_eq
  omega

lemma firstL : Fintype.card (First c) * L c = c.H := by
  rw [Fintype.card_prod,card_vec,mul_assoc,loL,c.q_pow,c.H_eq,←pow_add]
  congr 1
  unfold hi Scale.qLog
  have := c.levels.j
  have := c.dH_eq
  omega

lemma firstSmall : Nat.card (First c) ≤ c.q / c.p ^ shield 300 := by
  rw [Nat.card_eq_fintype_card]
  apply (Nat.le_div_iff_mul_le (pow_pos (Poly.pos _) _)).mpr
  rw [Fintype.card_prod,card_vec,card_vec,shield_eq,c.p_eq,←pow_mul,←pow_add,
    ←pow_add,c.q_pow]
  apply Scale.expLe
  unfold lo hi block Scale.qLog
  rw [shield_eq]
  have := c.levels.j
  have := c.dH_eq
  omega

end Caps
end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl
end
end

section
/- Integer estimates for the parameter hierarchy and the iteration in
openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2,
HeckeWeil/Flats/Press/Step and Iteration. Apache-2.0. -/
noncomputable section
namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl
open Scale

namespace Progress
variable {c : Scale} {x y n m : ℕ}
theorem revenue (c : Scale) : 1000000 * (c.M + 1) ≤ c.r := by
  rw [c.r_eq]
  obtain ⟨_,l,u,v,_⟩ := c.levels
  exact le_trans (by omega) (Nat.lt_two_pow_self (n:=c.R)).le

theorem capital (c : Scale) : c.M ≤ c.p := by
  have a : c.M ≤ c.dp := by
    rw [c.dp_eq]
    exact Nat.le_mul_of_pos_right _ (by have := c.bit_bound;omega)
  exact a.trans (Poly.dp c)

theorem savings (c : Scale) : c.r ^ 4006 ≤ c.p := by
  rw [c.r_eq,c.p_eq,←pow_mul]
  apply expLe
  obtain ⟨_,_,_,_,a,b,d,_⟩ := c.levels;omega

theorem recovery (c : Scale) : c.r ^ shield 4000 * (c.E / c.r ^ shield 4000) = c.E := by
  apply Nat.mul_div_cancel'
  rw [c.e_pow,c.r_eq,shield_eq,←pow_mul]
  apply pow_dvd_pow
  have h : c.dT ≤ c.eLog := Nat.le_add_right ..
  obtain ⟨_,_,_,_,a,b,d,e,_,q,_⟩ := c.levels;omega

theorem initial (c : Scale) :
    c.E * c.s ^ shield 500 ≤ c.E / c.r ^ shield 4000 * 2 ^ (shield 501 * c.S) := by
  have b : c.r ^ shield 4000 * c.s ^ shield 500 ≤ 2 ^ (shield 501 * c.S) := by
    rw [c.r_eq,c.s_eq,shield_eq,shield_eq,shield_eq,←pow_mul,←pow_mul,←pow_add]
    apply expLe
    have := c.levels.ds;have := c.levels.s;omega
  have a := Nat.mul_le_mul_left (c.E / c.r ^ shield 4000) b
  rw [←mul_assoc, Nat.mul_comm (c.E / _),recovery] at a
  exact a

theorem per_step (c : Scale) {j : ℕ} (hj : j ≤ shield 501 * c.S) :
    2 * ((c.E / c.r ^ shield 4000) * 2 ^ j) ≤ c.E * c.p := by
  rw [mul_left_comm, ←pow_succ',c.p_eq]
  apply Nat.mul_le_mul (Nat.div_le_self _ _)
  rw [shield_eq] at hj
  apply expLe
  have := c.levels.p
  have := c.bit_bound
  omega

theorem room (c : Scale) {τ l u : ℕ} (big : shield 1000000 ≤ τ)
    (huge : τ^8 ≤ c.M) (cnt : u ≤ τ) (limit : l ≤ shield 501 * c.S * u) :
    τ * (shield 100 * l) ≤ c.dp := by
  rw [shield_eq] at big limit ⊢
  have h : τ * (100 * (501 * c.S * τ)) = (50100 * τ ^ 2) * c.S := by ring
  have p : 50100 ≤ τ ^ 6 := le_trans (by omega) (Nat.le_self_pow (by decide) τ)
  have v := Nat.mul_le_mul_right (τ^2) p
  rw [← pow_add] at v
  rw [c.dp_eq]
  exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (limit.trans (Nat.mul_le_mul_left _ cnt))))
    (h.le.trans (Nat.mul_le_mul_right _ (v.trans huge)))

theorem time (c : Scale) {l u : ℕ} (count : u ≤ c.M)
    (limit : l ≤ shield 501 * c.S * u) : 1 + 3 * l + 2 ≤ c.p := by
  rw [shield_eq] at limit
  have h : 501 * c.S * u ≤ 501 * c.dp := by
    rw [c.dp_eq,Nat.mul_assoc, Nat.mul_comm c.M]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ count)
  have b : 2000 ≤ c.dp := by have := c.bit_bound;have := c.levels.p;omega
  have p : c.dp^2 ≤ c.p := by
    rw [c.p_eq]
    have square (i : ℕ) (hi : 4 ≤ i) : i ^ 2 ≤ 2 ^ i := by
      induction i,hi using Nat.le_induction with
      | base => decide
      | succ => rw [pow_succ 2];nlinarith
    exact square _ (by omega)
  exact le_trans (by omega) ((Nat.mul_le_mul_right c.dp b).trans (by rw [←sq];exact p))

theorem spill (c : Scale) (x i : ℕ) (hi : i ≤ c.M) :
    4 * (i * (x / c.r ^ 3)) ≤ x := by
  have r := revenue c
  have a : 4*i ≤ c.r^3 := le_trans (by omega) (Nat.le_self_pow (by decide) c.r)
  rw [←mul_assoc]
  exact (Nat.mul_le_mul_right _ a).trans (Nat.mul_div_le ..)

theorem reset (c : Scale) (x i : ℕ) (hi : i ≤ c.M) :
    (x + i * (x / c.r ^ 3)) / c.r ^ 6 ≤ x / c.r ^ 3 := by
  have r := c.r_large
  have a := spill c x i hi
  have g : x + i * (x / c.r ^ 3) ≤ x * c.r ^ 3 :=
    le_trans (by omega) (Nat.mul_le_mul_left x (le_trans (show 2 ≤ c.r by omega) (Nat.le_self_pow (by decide) c.r)))
  have p : 0 < c.r ^ 3 := pow_pos (by omega) _
  rw [show 6=3+3 by rfl,pow_add,←Nat.div_div_eq_div_mul]
  exact Nat.div_le_div_right ((Nat.div_le_div_right g).trans (Nat.mul_div_cancel _ p).le)

theorem quarter (c : Scale) (b i : ℕ) (hi : i ≤ c.M) :
    i * ((b*2) / c.r^3) + 4 * ((b*2 + i*((b*2) / c.r^3)) / c.r^6) ≤ b := by
  have h := spill c (b*2) i hi
  have r := c.r_large
  have hr : 32 ≤ c.r ^ 6 := by
    have := Nat.pow_le_pow_left r 6
    norm_num at this
    omega
  have v := (Nat.mul_le_mul_right ((b*2 + i*((b*2) / c.r^3)) / c.r^6) hr).trans (Nat.mul_div_le ..)
  omega

theorem volume (t : Format c) :
    Nat.card t.X * c.p ^ 2000 ≤ c.H := by
  change Nat.card (Vec t.n × Vec (lo c)) * _ ≤ _
  rw [Nat.card_prod,card_vector,card_vector,c.p_eq,c.H_eq,←pow_mul,←pow_add,←pow_add]
  apply expLe
  have a := t.high
  have b := c.levels.j
  have d := c.dH_eq
  unfold lo hi block
  unfold hi at a
  rw [shield_eq]
  omega

theorem box_vol {f : Format c} (t : Turn f) :
    Fintype.card (f.B × t.Z) * c.p ^ 1998 ≤ c.E := by
  have eq : Nat.card t.Z = Nat.card f.X := by
    change Nat.card ((Vec t.h × Vec (lo c)) × Vec t.k) = Nat.card (Vec f.n × Vec (lo c))
    rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, card_vector, card_vector, card_vector,
      card_vector,t.eqn, pow_add]; ring
  rw [←Nat.card_eq_fintype_card, Nat.card_prod,eq]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (baseSpace f))).trans ?_
  calc
    _ = (c.E / c.H) * (Nat.card f.X * c.p ^ (2+1998)) := by rw [pow_add];ring
    _ ≤ c.E / c.H * c.H := Nat.mul_le_mul_left _ (volume f)
    _ ≤ _ := Nat.div_mul_le_self ..

theorem cash {f : Format c} (t : Turn f) {n tax x : ℕ}
    (hn : n ≤ c.M) (ht : tax ≤ c.p) (low : c.E / c.r ^ shield 4000 ≤ x) :
    n * (2 * (x / c.r ^ 9)) + n * (tax+1) * Fintype.card (f.B × t.Z) ≤ x / c.r ^ 6 := by
  have a : 4*n ≤ c.r^3 := by
    have := revenue c
    exact le_trans (by omega) (Nat.le_self_pow (by decide) c.r)
  have e : 2 * (n * (2 * (x / c.r ^ 9)) * c.r ^ 6) ≤ x := by
    calc
      _ = (4 * n) * c.r ^ 6 * (x / c.r ^ 9) := by ring
      _ ≤ c.r ^ 3 * c.r ^ 6 * (x / c.r ^ 9) := by gcongr
      _ ≤ x := by rw [←pow_add]; exact Nat.mul_div_le ..
  have hh : 2 * (n * (tax+1) * Fintype.card (f.B × t.Z) * c.r ^ 6) ≤ x := by
    have m := Nat.mul_le_mul_left (c.r ^ shield 4000) low
    have h1 : c.E ≤ c.r ^ shield 4000 * x := by
      rw [recovery] at m
      exact m
    have rb : 0 < c.r := by have := c.r_large;omega
    apply Nat.le_of_mul_le_mul_left _ (pow_pos rb (shield 4000))
    refine le_trans ?_ h1
    have t1 := (Poly.le (hn.trans (capital c))).mul ((Poly.le ht).add (Poly.one c))
    have t2 := ((Poly.num c (x:=2) (by decide)).mul t1).mul (Poly.le (savings c))
    apply le_trans _ (box_vol t)
    rw [shield_eq]
    calc
      _ = Fintype.card (f.B × t.Z) * (2*(n*(tax+1)) * c.r ^ (4000+6)) := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (t2.limit (by decide))
  apply (Nat.le_div_iff_mul_le (pow_pos (by have := c.r_large;omega) _)).mpr
  rw [add_mul]
  omega

end Progress
end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Progress
variable {c : Scale} {x n : ℕ}
theorem risk_le (x : ℕ) (h : n ≤ c.M) :
    risk n x ≤ c.r * x := by
  rw [risk]
  have z := revenue c
  calc
    _ = (1 + 2 * (n+1)) * x := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem cost_le (low : c.E / c.r ^ shield 4000 ≤ x) :
    aim c + (aim c + x) ≤ c.r ^ 4004 * x := by
  have v := Nat.mul_le_mul_left (c.r ^ shield 4000) low
  rw [recovery,shield_eq] at v
  have r := c.r_large
  have rp : 0 < c.r := by omega
  have bd : 129 ≤ c.r ^ 3 := by
    apply le_trans _ (Nat.pow_le_pow_left r 3)
    decide
  have o : 1 ≤ c.r ^ 4001 := Nat.one_le_pow _ _ rp
  unfold aim
  calc
    _ ≤ 64 * c.r * (c.r^4000*x) + (64 * c.r * (c.r^4000*x) + 1*x) := by rw [one_mul];gcongr
    _ = (128*c.r^4001 + 1)*x := by rw [show c.r^4001 = c.r*c.r^4000 from pow_succ' ..];ring
    _ ≤ (129*c.r^4001)*x := by gcongr;omega
    _ ≤ c.r^3*c.r^4001*x := by gcongr
    _ = _ := by rw [←pow_add]

theorem purchase {y d : ℕ} (hr : 16 ≤ c.r)
    (h : y ≤ c.r^d*x) {k : ℕ} (e : d+9 ≤ k) : y ≤ c.r^k*(x/c.r^9+1) := by
  have p : 0 < c.r := by omega
  have a : x ≤ c.r^9 * (x / c.r^9+1) := by
    rw [mul_add,mul_one,mul_comm (c.r ^ 9)]
    exact (Nat.lt_div_mul_add (pow_pos p _)).le
  apply h.trans
  apply (Nat.mul_le_mul_left _ a).trans
  rw [←mul_assoc,←pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right p e)

theorem rates (n : ℕ) (hn : n ≤ c.M) (low : c.E / c.r ^ shield 4000 ≤ x) :
    aim c + (aim c + x) + risk n x ≤ c.r ^ shield 10000 * (x / c.r^9 + 1) ∧
    aim c + (aim c + x) + c.r ^ shield 10000 * risk n x ≤
      c.r ^ shield 30000 * (x / c.r^9 + 1) := by
  have hr := c.r_large
  have rp : 0 < c.r := by omega
  have bound {a b j : ℕ} (p : a ≤ c.r^j*x) (q : b ≤ c.r^j*x) :
      a+b ≤ c.r^(j+1)*x := by
    apply (Nat.add_le_add p q).trans
    rw [←two_mul,pow_succ',←mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  rw [shield_eq,shield_eq]
  have r := risk_le x hn
  have v := cost_le low
  constructor
  · exact purchase hr (bound v (r.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) c.r)))) (by decide)
  · have a : c.r^10000*risk n x ≤ c.r^10001*x := by
      rw [pow_succ c.r 10000, mul_assoc]
      exact Nat.mul_le_mul_left _ r
    exact purchase hr (bound (v.trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right rp (by decide : 4004 ≤ 10001)))) a) (by decide)

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Progress
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/HeckeWeil/Flats/Press/File.
Modified for the frozen system with explicit cost and growth estimates.
https://www.apache.org/licenses/LICENSE-2.0 -/
open scoped Classical
open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.UpperFlatsV1
open Conjectures.Bsd.ShaFlatsIndstepV1



section
noncomputable section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Classical

variable {c : Scale} {I K : Type}

abbrev Form (c : Scale) (I K : Type) := I → Report c K

variable {Y : Type} [Fintype Y]

def fill (c : Scale) (f : I × Y → K → ℕ) : Form c I K :=
  fun i k => ⟨(∑ y, f (i, y) k) % rad c, Nat.mod_lt _ (by rw [rad,c.H_eq]; positivity)⟩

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

def roll [Fintype I] (r : Form c I K) (k : K) := ∑ i, (r i k).val

lemma roll_eq [Fintype I] (f : I × Y → K → ℕ) (form : Form c I K)
    (hf : ∀ i k, (form i k).val = ∑ y, f (i, y) k) (k) :
    roll form k = ∑ z, f z k := by
  rw [Fintype.sum_prod_type]
  simp only [roll, hf]

lemma roll_bound [Fintype I] (r : Form c I K) (k : K) :
    roll r k ≤ Nat.card I * rad c := by
  unfold roll
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (r i k).isLt.le)).trans
    (by simp [Nat.card_eq_fintype_card])

variable {A S : Type} [Fintype S]

lemma inner_gates : Gates (@inner c) (c.h ^ 8) := by
  have h := Cost.own c.Inner
  let N := c.dT * 2 + 1
  have q : c.T ^ 2 < 2 ^ N := by
    rw [c.T_eq, ←pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  have b : c.extFill < 2 ^ N := (Nat.sub_le ..).trans_lt q
  have y : ∀ s : c.Inner, s.2.val < 2 ^ N := fun s =>
    s.2.isLt.trans_le ((Nat.div_le_self ..).trans q.le)
  have a := RadixWire.Cost.addN (D := .own c.Inner) (x := fun _ => c.extFill)
    (y := fun p => p.2.val) N (fun _ => b) y (Cost.const _ c.extFill)
      (h.snd.map (RadixWire.Gates.fin_val _))
  have j : Cost (.own c.Inner) (fun s : c.Inner => s.2.natAdd c.extFill) (0+ (0+0) + 16*N) :=
    RadixWire.Cost.fin (fun s : c.Inner => (s.2.natAdd c.extFill).isLt) a
  refine (h.fst.pair j).le (le_trans ?_ (Nat.le_self_pow (by decide : 8 ≠ 0) c.h))
  have e := c.levels.big
  have l := c.levels.t
  have d := c.levels.j
  have p := c.levels.p
  have := c.bit_bound
  unfold N
  omega

namespace Validator

variable (v : Validator c A S K)

def jobs (args : I → A) (r : Form c I K) (src : I → S → c.Inner) : I → c.Job :=
  fun i => v.job (args i) (r i) (src i)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3200000 in
lemma jobs_gates [Fintype I] [Bus A] [Finite (Bus.Pin A)] [Finite K]
    (small : 2 * width (A × Report c K) ≤ c.h)
    (bases : Nat.card I ≤ c.E / c.H * c.p ^ 8) :
    Gates (fun p : (I → A) × Form c I K × (I → S → c.Inner) =>
      v.jobs p.1 p.2.1 p.2.2) (toll c (shield 200000)) := by
  let X := (I → A) × Form c I K × (I → S → c.Inner)
  let key := fun p : X => tabulate c v.key (fun i => (p.1 i,p.2.1 i)) small
  have own := Cost.own X
  have inp : Cost (.own X) (fun p : X => fun i => (p.1 i,p.2.1 i)) 0 :=
    Cost.piZero fun i => (own.fst.eval i).pair (own.snd.fst.eval i)
  have sz : Toll c 8 (Nat.card I) := by rw [Toll,tollPower];exact bases
  have tk : Poly c 40000 (width c.TaskKey) := by
    rw [show width c.TaskKey = c.keyBits from width_bits _,Scale.keyBits,shield_eq]
    exact (Poly.unit c 512).up (by decide)
  have ku : Cost (.own X) key (toll c 170000) := by
    have h := inp.map (Circuit.tabulate_gates c v.key small)
    exact h.le (by rw [zero_add];exact (Toll.tab (sz.up (by decide)) tk).out)
  let points := fun (p : X) (i : I) (j : c.Size) => inner (p.2.2 i (v.ports.name j))
  have pc : Cost (.own X) points (Nat.card I * (Nat.card c.Size * c.h ^ 8)) := by
    apply Cost.piConst
    intro i
    apply Cost.piConst
    intro j
    exact (((own.snd.snd.eval i).eval (v.ports.name j)).map inner_gates).le
      (le_of_eq (zero_add _))
  have aa : Poly c 128 (Nat.card c.Size) := by
    rw [show Nat.card c.Size = c.maxInputs from Nat.card_fin _, Scale.maxInputs, shield_eq]
    exact Poly.unit c _
  have ab : Poly c 10000 c.h := by rw [c.h_eq,shield_eq]; exact Poly.unit c _
  have lim := (sz.mul (aa.mul (ab.pow 8)))
  have assemble : Gates (fun p : (I → c.TaskKey) × (I → c.Size → Ref c) =>
      fun i => (⟨v.ports.size, p.1 i, p.2 i⟩ : c.Job)) 0 := by
    apply Cost.piZero
    intro i
    let T := (I → c.TaskKey) × (I → c.Size → Ref c)
    have e := Cost.own T
    exact (Cost.const _ v.ports.size).pair ((e.fst.eval i).pair (e.snd.eval i))
  exact ((ku.pair pc).map assemble).le (by
    rw [add_zero]
    have p : Toll c 170000 (toll c 170000) := le_rfl
    exact (p.add lim).shielded (by decide))

end Validator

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

lemma Validator.Need.eval {v : Validator c A S K}
    {test : A → Y → (S → Bits c.q) → Mark K} {d}
    (h : v.Need test d) [Fintype I] (x u args r src)
    (raw : I → Y → Mark K)
    (eqn : ∀ i y, test (args i) y (u ∘ src i) = raw i y) :
    verdict d x u (v.jobs args r src) = yes (∀ i, Claims (raw i) (r i)) := by
  unfold Validator.Need at h
  simp_rw [verdict, Validator.jobs, h, cast_bitSign, eqn, prod_yes]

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
    Nat.clog 2 (Nat.card B) ≤ n := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ((Bus.card B).trans (Scale.expLe h))

def field {B D : Type} (write : B × D ↪ Word c) (defaultVal : D) : Word c → D :=
  Function.extend write Prod.snd fun _ => defaultVal

lemma field_write {B D : Type} (write : B × D ↪ Word c) (e : D) (b : B) (d : D) :
    field write e (write (b, d)) = d := write.injective.extend_apply ..

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl
end
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Derived from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/HeckeWeil/Flats/Press/Path.lean and Design.lean.
Explicit arithmetic, finite lookups and gate accounting for the registered format.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open scoped Classical
open Conjectures.Bsd.FlatsIndstepDeployApiV1 (batch sortCost)
namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl
open scoped Circuit

section
variable {c : Scale} {u x : ℕ}

lemma Poly.twoShort (h : Poly c u x) (e : u+1 ≤ 10000) : 2*x ≤ c.h := by
  rw [c.h_eq,shield_eq]
  exact ((Poly.num c (x := 2) (by decide)).mul h).limit (by omega)

lemma Poly.parameter (c : Scale) : Poly c 1 c.M := by
  apply Poly.le
  have h := Nat.le_mul_of_pos_right c.M (show 0 < c.S by have := c.bit_bound; omega)
  rw [← c.dp_eq] at h
  exact h.trans (Poly.dp c)

lemma Poly.sizeBound (a : Poly c u x) : Poly c u (Nat.clog 2 x) :=
  a.of (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)

lemma addressCap (f : Format c) : Poly c 20001 (width f.B) :=
  ((Poly.le f.early).mul ((Toll.hwidth c).pow 2)).of f.bus_size

lemma baseDirs (f : Format c) : Poly c 2 (Nat.card (Port f.D)) := by
  rw [Nat.card_prod, show Nat.card Bool = 2 by simp]
  exact ((Poly.parameter c).of f.dirs).mul (Poly.num c (by decide))

lemma hiLo (f : Format c) : f.n + lo c ≤ c.dH := by
  have h : hi c ≤ c.dH := by
    have := c.levels.j
    have := c.dH_eq
    unfold hi
    omega
  have := f.high
  unfold lo
  omega

lemma oldWidth (f : Format c) : Poly c 1 (width f.X) := by
  change Poly _ _ (width (Vec f.n × Vec (lo c)))
  rw [width_prod, Circuit.width_vec, Circuit.width_vec]
  exact Poly.le ((hiLo f).trans (Poly.dpH c))

end

namespace Turn

variable {c : Scale} {f : Format c} (t : Turn f)

abbrev PackedGraph := Frame f.D f.B t.Z

def packGraph (g : f.Graph) (i : t.Index) : t.PackedGraph :=
  g.pack (t.mix i).get

lemma branches : Poly c 1 t.τ := (Poly.parameter c).of t.small

lemma indexSize : Poly c 3 (Nat.card t.Index) := by
  rw [Nat.card_fin, Mix.rounds]
  have hn := Poly.le (c := c) ((hiLo f).trans (Poly.dpH c))
  exact (hn.add (Poly.one c)).mul (t.branches.of t.pack)

lemma middleSize : Poly c 1 (t.h + lo c + t.k) := by
  have he := t.eqn
  have hb := hiLo f
  exact Poly.le ((show t.h + lo c + t.k ≤ c.dH by omega).trans (Poly.dpH c))

lemma packWidth : Poly c 1 (width t.Z) := by
  change Poly _ _ (width ((Vec t.h × Vec (lo c)) × Vec t.k))
  rw [width_prod, width_prod, Circuit.width_vec, Circuit.width_vec, Circuit.width_vec]
  exact t.middleSize

lemma middleWidth : Poly c 1 (width t.Y) := by
  change Poly _ _ (width (Vec t.h × Vec (lo c)))
  rw [width_prod, Circuit.width_vec, Circuit.width_vec]
  exact t.middleSize.of (Nat.le_add_right ..)

lemma ixShift : 2 * width (t.Index × f.X) ≤ c.h := by
  rw [width_prod]
  have hw : Poly c 3 (width t.Index) := by
    change Poly _ _ (width (Fin (Mix.rounds f.n t.k (lo c))))
    rw [width_fin]
    have h := t.indexSize.sizeBound
    rw [Nat.card_fin] at h
    exact h
  exact (hw.add (oldWidth f)).twoShort (by decide)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma packGraph_gates :
    Gates (fun p : f.Graph × t.Index => t.packGraph p.1 p.2)
      (toll c (shield 200000)) := by
  let X := f.Graph × t.Index
  let D := Deck.own X
  let cv := fun a : t.Index × f.X => (t.mix a.1).get.symm a.2
  let look := fun (p : X) (bd : f.B × Port f.D) => (p.2,(p.1.dart bd.1 bd.2).2)
  have dart : Cost D (fun p => p.1.dart) 0 := (Cost.own X).fst
  have ask : Cost D look 0 :=
    Cost.piZero fun q => (Cost.own X).snd.pair (((dart.eval q.1).eval q.2).snd)
  have table := ask.map (Circuit.tabulate_gates c cv t.ixShift)
  have price : Toll c 403 (Nat.card (f.B × Port f.D)) := by
    rw [Nat.card_prod]
    exact (Toll.base f).mul (baseDirs f)
  have cost := Toll.tab (price.up (by decide)) (t.packWidth.up (by decide))
  refine Cost.le (table.bind (l := 0) ?_) (by rw [zero_add, add_zero]; exact cost.shielded (by decide))
  let get := fun p => tabulate c cv (look p) t.ixShift
  change Cost (D.add get) (fun p : X =>
    fun b d => ((p.1.dart b d).1, get p (b,d))) 0
  exact Cost.piZero fun b => Cost.piZero fun d =>
    (((dart.weaken get).eval b).eval d).fst.pair ((Cost.last D get).eval (b,d))

def walk (path : List (Port f.D)) (g : t.PackedGraph)
    (pts : f.B → f.B × t.Z) : f.B → f.B × t.Z :=
  fun b => g.walk path (pts b)

private lemma walkSort :
    Toll c 170000 (2 ^ shield 80 * sortCost (Nat.card f.B + Nat.card f.B)
      (width f.B + width (f.B × t.Z))) := by
  rw [width_prod]
  exact Toll.sort (((Toll.base f).add (Toll.base f)).up (by decide))
    (((addressCap f).add ((addressCap f).add t.packWidth)).up (by decide)) (by decide)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
private lemma walkStep (d : Port f.D) :
    Gates (fun p : t.PackedGraph × (f.B → f.B × t.Z) =>
      (p.1, fun b => p.1.send d (p.2 b))) (toll c (shield 200000)) := by
  let X := t.PackedGraph × (f.B → f.B × t.Z)
  let D := Deck.own X
  have h := Cost.own X
  have dart : Cost D (fun p => p.1.dart) 0 := h.fst
  have tab : Cost D (fun p b => p.1.dart b d) 0 := Cost.piZero fun b => (dart.eval b).eval d
  have sel : Cost D (fun p b => (p.2 b).1) 0 := Cost.piZero fun b => (h.snd.eval b).fst
  have data := (tab.pair sel).map Conjectures.Bsd.FlatsIndstepDeployApiV1.GatesAux.batch_wire
  let v := fun p : X => batch (fun b => p.1.dart b d) (fun b => (p.2 b).1)
  let k := 2 ^ 20 * (t.h + lo c + t.k)
  have vec : Cost (D.add v) (fun p : X => fun b => p.1.send d (p.2 b)) (Nat.card f.B * k) := by
    apply Cost.piConst
    intro b
    have datum := (Cost.last D v).eval b
    have prev := ((h.snd.eval b).snd.weaken v)
    have sum := (datum.snd.pair prev).map Circuit.add_full
    exact (datum.fst.pair sum).le (by simp only [Nat.zero_add]; exact le_rfl)
  have con := data.bind ((h.fst.weaken v).pair vec)
  have kp : Poly c 2 k := (Poly.num c (x := 2 ^ 20) (by decide)).mul t.middleSize
  refine con.le ?_
  simp only [Nat.zero_add]
  exact (t.walkSort.add ((Toll.base f).mul kp)).shielded (by decide)

lemma walk_gates (path : List (Port f.D)) :
    Gates (fun p : t.PackedGraph × (f.B → f.B × t.Z) =>
      t.walk path p.1 p.2) (path.length * toll c (shield 200000)) := by
  induction path with
  | nil =>
    rw [List.length_nil, zero_mul]
    exact (Cost.own (t.PackedGraph × (f.B → f.B × t.Z))).snd
  | cons d path ih =>
    rw [List.length_cons, add_mul, one_mul, add_comm]
    exact Cost.map (t.walkStep d) ih

def locations (g : t.PackedGraph) : f.B → t.stencil.H → f.B × t.Y :=
  t.stencil.loc g

lemma locations_gates : Gates t.locations (toll c (shield 210000)) := by
  let init := fun b : f.B => (b,(0 : t.Z))
  let walks := fun (p : t.PackedGraph) (j : t.stencil.H) => t.walk (t.stencil.path j) p init
  have route (j : t.stencil.H) : Gates (fun p => walks p j) (t.τ * toll c (shield 200000)) :=
    (((Cost.own t.PackedGraph).pair (Cost.const _ init)).map (t.walk_gates (t.stencil.path j))).le
      (by simp only [Nat.zero_add]; exact Nat.mul_le_mul_right _ (t.length j))
  have all := Cost.piConst (D := .own t.PackedGraph) (z := walks) route
  have est := ((Toll.sh c 200000).left t.branches).left (t.branches.of t.paths)
  refine Cost.le (all.bind (l := 0) ?_) (by rw [Nat.add_zero]; exact est.shielded (by decide))
  have p := Cost.last (Deck.own t.PackedGraph) walks
  apply Cost.piZero
  intro b
  apply Cost.piZero
  intro j
  exact ((p.eval j).eval b).fst.pair (((p.eval j).eval b).snd.fst)

end Turn
end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl


section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Circuit Classical

namespace Turn

variable {c : Scale} {f : Format c} (t : Turn f)

abbrev Totals (f : Format c) := f.B → Report c (Port f.D)

def level (w : Totals f) : Fin (rad c + 1) :=
  let sums := fun b => ∑ d, (w b d).val
  let count := ∑ b, if 0 < sums b then 1 else 0
  let q := (∑ b, sums b) / (count * Fintype.card t.Z) + 1
  ⟨min q (rad c), Nat.lt_succ_of_le (min_le_right ..)⟩

open Conjectures.Bsd.FlatsIndstepDeployApiV1 (peak span peak_le)

private lemma boundMax {c : Scale} {m n a b : ℕ} (h : Poly c m a) (k : Poly c n b) :
    Poly c (max m n) (max a b) :=
  max_le (h.limit (le_max_left ..)) (k.limit (le_max_right ..))

theorem gateSpan {X : Type} {c : Scale} {m n : ℕ} (x : X → ℕ)
    (h : ∀ i, x i ≤ m) (e : SizeLog c n m) :
    Poly c (n+1) (span x) :=
  (e.of (peak_le x h)).more.cl

private lemma groupBound {I X : Type} [Fintype I] (q : X → I → ℕ)
    {k : ℕ} (h : ∀ a i, q a i ≤ k) (a : X) :
    (∑ i, q a i) ≤ Nat.card I * k := by
  rw [Nat.card_eq_fintype_card]
  exact (Finset.sum_le_card_nsmul _ _ _ (fun i _ => h a i)).trans
    (by rw [Finset.card_univ,smul_eq_mul])

lemma baseAdd {X : Type} [Finite X] {D : Deck X}
    {m : ℕ} (q : X → f.B → ℕ)
    (h : ∀ b, Cost D (fun x => q x b) (c.p ^ 100))
    (e : SizeLog c 20 m) (u : ∀ x b, q x b ≤ m) :
    Cost D (fun x => ∑ b, q x b) (toll c 15000) := by
  have h₀ := Toll.base f
  have h₁ := gateSpan _ (groupBound q u) ((h₀.budget_log (by decide)).mul e)
  have g := Conjectures.Bsd.FlatsIndstepDeployApiV1.CostAux.sumNat (D := D) (f := q) (ks := fun _ => c.p ^ 100) Finset.univ h
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card] at g
  exact g.le (((h₀.mul (Poly.unit c 100)).add
    (h₀.mul ((Poly.num c (x := 16) (by decide)).mul h₁))).lim (by decide))

lemma packedCard : Nat.card t.Z ≤ c.H := by
  change Nat.card ((Vec t.h × Vec (lo c)) × Vec t.k) ≤ c.H
  rw [Nat.card_prod, Nat.card_prod, card_vector, card_vector, card_vector,
    ← pow_add, ← pow_add, c.H_eq]
  apply Scale.expLe
  have := t.eqn
  have := hiLo f
  omega

private lemma unitSum (b : f.B) :
    Cost (.own (Totals f)) (fun w => ∑ d, (w b d).val) (c.p ^ 20) := by
  let q := fun (w : Totals f) d => (w b d).val
  have cnt := baseDirs f
  have h (w : Totals f) d : q w d ≤ rad c := (w b d).isLt.le
  have fee := gateSpan _ (groupBound q h) (cnt.log.mul (SizeLog.radBound c))
  have u := Conjectures.Bsd.FlatsIndstepDeployApiV1.CostAux.sumNat (D := .own (Totals f)) (f := q) (ks := fun _ => 0) Finset.univ
    (fun d => Conjectures.Bsd.FlatsIndstepDeployApiV1.CostAux.fin_val (((Cost.own (Totals f)).eval b).eval d))
  rw [Finset.sum_const_zero, zero_add, Finset.card_univ, ← Nat.card_eq_fintype_card] at u
  exact u.le ((cnt.mul ((Poly.num c (x := 16) (by decide)).mul fee)).limit (by decide))

private lemma activeBit (b : f.B) :
    Cost (.own (Totals f)) (fun w => if 0 < ∑ d, (w b d).val then (1 : ℕ) else 0)
      (c.p ^ 100) := by
  let X := Totals f
  let sum := fun w : X => ∑ d, (w b d).val
  have h : ∀ w : X, sum w ≤ Nat.card (Port f.D) * rad c :=
    groupBound (fun (w : X) d => (w b d).val) (fun w i => (w b i).isLt.le)
  have hb := gateSpan sum h ((baseDirs f).log.mul (SizeLog.radBound c))
  have ul := Conjectures.Bsd.FlatsIndstepDeployApiV1.CostAux.ltN (x := fun _ : X => 0) (y := sum) (c.p ^ 4)
    (fun _ => by positivity)
    (fun w => (Conjectures.Bsd.FlatsIndstepDeployApiV1.span_lt sum w).trans_le (Scale.expLe hb.out))
    (Cost.const (.own X) 0) (unitSum b)
  have act := Conjectures.Bsd.FlatsIndstepDeployApiV1.CostAux.iteN 1 (fun _ => by decide) (fun _ => by decide) ul
    (Cost.const (.own X) 1) (Cost.const (.own X) 0)
  exact act.le (by
    simp only [Nat.zero_add,Nat.add_zero,Nat.mul_one]
    exact (((Poly.unit c 20).add ((Poly.num c (x := 16) (by decide)).mul
      (Poly.unit c 4))).add (Poly.num c (x := 4) (by decide))).limit (by decide))

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxSize 2048 in
lemma level_gates : Gates t.level (toll c (shield 200000)) := by
  let X := Totals f
  let D := Deck.own X
  let a := fun (w : X) b => ∑ d, (w b d).val
  let e := fun (w : X) b => if 0 < a w b then 1 else 0
  let num := fun w : X => ∑ b, a w b
  let count := fun w : X => ∑ b, e w b
  let den := fun w : X => count w * Fintype.card t.Z
  have u (w : X) (b : f.B) : a w b ≤ Nat.card (Port f.D) * rad c :=
    groupBound (fun (w : X) d => (w b d).val) (fun w i => (w b i).isLt.le) w
  have v (w : X) (b : f.B) : e w b ≤ 1 := by unfold e; split <;> decide
  have atMost := (Toll.base f).budget_log (by decide)
  have small := (baseDirs f).log.mul (SizeLog.radBound c)
  have root := Toll.raw c 15000
  have nC : Cost D num (toll c 15000) :=
    baseAdd a (fun b => (unitSum b).le (Nat.pow_le_pow_right (Poly.pos c) (by decide))) (small.up (by decide)) u
  have cC : Cost D count (toll c 15000) :=
    baseAdd e activeBit ((Poly.one c).log.up (by decide)) v
  have nh := gateSpan num (groupBound a u) (atMost.mul small)
  have hc (w : X) : count w ≤ Nat.card f.B := by
    simpa only [Nat.mul_one] using groupBound e v w
  have hz : Fintype.card t.Z ≤ c.H := by rw [← Nat.card_eq_fintype_card]; exact t.packedCard
  have cz := gateSpan (fun _ : X => Fintype.card t.Z) (fun _ => hz) (SizeLog.big c)
  have ch := gateSpan count hc atMost
  have dh := gateSpan den (fun w => Nat.mul_le_mul (hc w) hz) (atMost.mul (SizeLog.big c))
  have cost := Conjectures.Bsd.FlatsIndstepDeployApiV1.CostAux.mulNat cC (Cost.const D (Fintype.card t.Z))
  have div := Conjectures.Bsd.FlatsIndstepDeployApiV1.CostAux.divNat nC cost
  have plus := Conjectures.Bsd.FlatsIndstepDeployApiV1.CostAux.succNat div
  have cap := Conjectures.Bsd.FlatsIndstepDeployApiV1.CostAux.minNat plus (Cost.const D (rad c))
  have zero := Toll.plain ((Poly.one c).of (Nat.zero_le _))
  have mulCost := root.add zero |>.add (Toll.plain
    (ch.mul ((Poly.num c (x := 2048) (by decide)).mul (((Poly.one c).add ch).add cz))))
  have divCost := (root.add mulCost).add (Toll.plain
    (nh.mul ((Poly.num c (x := 65536) (by decide)).mul (((Poly.one c).add nh).add dh))))
  have quo := gateSpan (fun w => num w / den w)
    (fun w => (Nat.div_le_self _ _).trans (groupBound a u w)) (atMost.mul small)
  have suc := gateSpan (fun w => Nat.succ (num w / den w))
    (fun w => Nat.succ_le_succ ((Nat.div_le_self _ _).trans (groupBound a u w))) (atMost.mul small).more
  have rd := gateSpan (fun _ : X => rad c) (fun _ => le_rfl) (SizeLog.radBound c)
  have plusCost := divCost.add (Toll.plain ((Poly.num c (x := 16) (by decide)).mul
    (boundMax quo (Poly.one c))))
  have fee := (plusCost.add zero).add (Toll.plain ((Poly.num c (x := 32) (by decide)).mul
    (boundMax suc rd)))
  apply Conjectures.Bsd.FlatsIndstepDeployApiV1.GatesAux.via_fin
  refine cap.le ?_
  rw [shield_eq,shield_eq]
  exact fee.shielded (by decide)


abbrev Loc := f.B → t.stencil.H → f.B × t.Y

abbrev Data := Fin (rad c + 1) ×
  (t.stencil.H → Report c (Port f.D) × (Port f.D → Vec t.k))

abbrev Local := f.B → PressStarEucl.Local t.g t.k f.D t.D t.stencil.H

def data (g : t.PackedGraph) (w : Totals f) (loc : t.Loc) : f.B → t.Data :=
  let sources := fun b => (w b, fun d => (g.dart b d).2.2)
  let found := batch sources (fun p : f.B × t.stencil.H => (loc p.1 p.2).1)
  let q := t.level w
  fun b => (q, fun h => found (b, h))

def window (x : t.Data) : Window t.k f.D t.stencil.H where
  μ h d := ((x.2 h).1 d).val / (Fintype.card t.Z : ℝ)
  shift h := (x.2 h).2
  level := x.1.val

def rules (x : f.B → t.Data) : t.Local :=
  batch (fun d => t.stencil.rule (t.window d)) x

def assemble (loc : t.Loc) (rules : t.Local) : t.Pat :=
  t.stencil.assemble loc rules

def design (g : t.PackedGraph) (w : Totals f) : t.Pat :=
  let loc := t.locations g
  t.assemble loc (t.rules (t.data g w loc))

lemma radialBudget {u x : ℕ} (h : Poly c u x) (hu : u ≤ 1000000000000000000) :
    x ≤ c.H := by
  apply h.out.trans
  rw [c.p_eq, ← pow_mul, c.H_eq]
  apply Scale.expLe
  rw [mul_comm]
  exact (Nat.mul_le_mul_right _ hu).trans (c.levels.j.trans
    (by rw [c.dH_eq]; omega))

lemma loadCapBudget (f : Format c) : Poly c 2002 f.loadCap := by
  rw [Format.loadCap,shield_eq]
  exact (Poly.le f.early).mul (Poly.unit c 2001)

lemma loadCapBound (f : Format c) : f.loadCap + 1 ≤ rad c := by
  exact (radialBudget ((loadCapBudget f).add (Poly.one c)) (by decide)).trans
    (Nat.le_self_pow (by decide : 8 ≠ 0) _)

private lemma bitLength : Poly c 1 (Nat.card (Vec t.k)) := by
  rw [card_vector]
  exact t.branches.of t.pack

private lemma alphabetSize (a : Alphabet) (h : Nat.card a.ty ≤ c.p) :
    Poly c 1 (width a.ty) := by
  rw [Circuit.width_alpha]
  exact (Poly.le h).sizeBound

lemma turnDirs : Poly c 2 (Nat.card (Port t.D)) := by
  rw [Nat.card_prod,show Nat.card Bool = 2 by simp]
  exact ((Poly.parameter c).of t.dirs).mul (Poly.num c (by decide))

lemma layoutBound : Poly c 6 (width (Layout t.g t.k f.D)) := by
  change Poly c 6 (width ((Vec t.k → Bool) × (Vec t.k → t.g.S) ×
    (Vec t.k → Port f.D → t.g.S)))
  rw [width_prod,width_prod,width_fun,width_bool,width_fun,width_fun,width_fun]
  have s := alphabetSize t.g.S (t.sites.trans (t.small.trans (Poly.parameter c).out |>.trans (pow_one _).le))
  exact (t.bitLength.mul (Poly.one c)).add
    ((t.bitLength.mul s).add (t.bitLength.mul ((baseDirs f).mul s)))

lemma traceBound : Poly c 3 (width (Trace t.g t.D)) := by
  change Poly c 3 (width (Option t.D.ty × t.g.T.ty))
  rw [width_prod]
  have wa := alphabetSize t.D (t.dirs.trans ((Poly.parameter c).out.trans (pow_one _).le))
  have wt := alphabetSize t.g.T (t.labels.trans (t.branches.out.trans (pow_one _).le))
  have wo : width (Option t.D.ty) = width t.D.ty + 1 := by
    change Nat.card (Option (Bus.Pin t.D.ty)) = Nat.card (Bus.Pin t.D.ty) + 1
    let := Fintype.ofFinite (Bus.Pin t.D.ty)
    rw [Nat.card_eq_fintype_card,Fintype.card_option,Nat.card_eq_fintype_card]
  rw [wo]
  exact (wa.add (Poly.one c)).add wt

lemma routesBound : Poly c 7 (width (Routes t.g t.k f.D t.D)) := by
  change Poly c 7 (width ((Vec t.k → Port f.D → Trace t.g t.D) × (t.g.A → Trace t.g t.D)))
  rw [width_prod,width_fun,width_fun,width_fun]
  exact (t.bitLength.mul ((baseDirs f).mul t.traceBound)).add
    ((t.branches.of t.edges).mul t.traceBound)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
lemma localBound : Poly c 15 (width (PressStarEucl.Local t.g t.k f.D t.D t.stencil.H)) := by
  let A := t.g
  let H := t.stencil.H
  change Poly c 15 (width ((A.R → Layout A t.k f.D) × (Vec t.k → A.R) ×
    (Bool → A.L → Port t.D → H × A.L) ×
    (Bool → A.L → A.C → H × A.R × A.S) ×
    (Bool → A.R → Routes A t.k f.D t.D)))
  have two : Poly c 1 (Nat.card Bool) := by rw [show Nat.card Bool = 2 by simp]; exact Poly.num c (by decide)
  have size (a : Alphabet) (h : Nat.card a.ty ≤ t.τ) : Poly c 1 (width a.ty) :=
    alphabetSize a (h.trans (t.branches.out.trans (pow_one _).le))
  have ra := t.branches.of t.copies
  have ho := t.branches.of t.hosts
  have se := t.branches.of t.seats
  have h := size H t.paths
  have l := size A.L t.hosts
  have r := size A.R t.copies
  have s := size A.S t.sites
  have dart := two.mul (ho.mul (t.turnDirs.mul (h.add l)))
  have pull := two.mul (ho.mul (se.mul (h.add (r.add s))))
  have routes := two.mul (ra.mul t.routesBound)
  dsimp only [A,H]
  simp only [width_prod,width_fun]
  exact ((ra.mul t.layoutBound).add ((t.bitLength.mul r).add
    (dart.add (pull.add routes)))).up (by decide)

abbrev Sample := Report c (Port f.D) × (Port f.D → Vec t.k)

lemma sampleBound : Poly c 5 (width t.Sample) := by
  change Poly c 5 (width (((Port f.D) → Fin (rad c)) × (Port f.D → Vec t.k)))
  rw [width_prod,width_fun,width_fin,width_fun,Circuit.width_vec]
  exact ((baseDirs f).mul (SizeLog.radBound c).cl).add
    ((baseDirs f).mul (t.branches.of t.k_le))

lemma dataBound : Poly c 7 (width t.Data) := by
  change Poly c 7 (width (Fin (rad c + 1) × (t.stencil.H → t.Sample)))
  rw [width_prod,width_fin,width_fun]
  exact (SizeLog.radBound c).more.cl.add ((t.branches.of t.paths).mul t.sampleBound)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
lemma data_gates :
    Gates (fun p : t.PackedGraph × Totals f × t.Loc => t.data p.1 p.2.1 p.2.2)
      (toll c (shield 210000)) := by
  let X := t.PackedGraph × Totals f × t.Loc
  let D := Deck.own X
  let src := fun (p : X) (b : f.B) => (p.2.1 b,fun d => (p.1.dart b d).2.2)
  let loc := fun (p : X) (z : f.B × t.stencil.H) => (p.2.2 z.1 z.2).1
  have h := Cost.own X
  have dart : Cost D (fun p => p.1.dart) 0 := h.fst
  have a : Cost D src 0 := Cost.piZero fun b =>
    (h.snd.fst.eval b).pair (Cost.piZero fun d => ((dart.eval b).eval d).snd.snd)
  have z : Cost D loc 0 := Cost.piZero fun q => ((h.snd.snd.eval q.1).eval q.2).fst
  have pull := (a.pair z).map Conjectures.Bsd.FlatsIndstepDeployApiV1.GatesAux.batch_wire
  have price : Toll c 402 (Nat.card (f.B × t.stencil.H)) := by
    rw [Nat.card_prod]
    exact (Toll.base f).mul (t.branches.of t.paths)
  have cost := Toll.sort (((Toll.base f).add price).up (by decide))
    (((addressCap f).add t.sampleBound).up (by decide)) (by decide : 80 ≤ 1000)
  have level := h.snd.fst.map t.level_gates
  have tmp := pull.pair level
  refine Cost.le (tmp.bind (l := 0) ?_) ?_
  · have words := Cost.last D (fun p => (batch (src p) (loc p), t.level p.2.1))
    apply Cost.piZero
    intro b
    exact words.snd.pair (Cost.piZero fun j => words.fst.eval (b,j))
  · simp only [Nat.zero_add,Nat.add_zero]
    exact (cost.add (Toll.sh c 200000)).shielded (by decide)

set_option synthInstance.maxSize 2048 in
lemma rules_gates : Gates t.rules (toll c (shield 200000)) := by
  have h := Circuit.tabulate_gates (I := f.B) c (fun d => t.stencil.rule (t.window d))
    (t.dataBound.twoShort (by decide))
  exact h.le ((Toll.tab ((Toll.base f).up (by decide))
    (t.localBound.up (by decide))).shielded (by decide))
private lemma selectSignal {X I A : Type} [Bus I] [Bus A]
    [Finite I] [Finite (Bus.Pin I)] [Finite (Bus.Pin A)] {D : Deck X}
    {z : X → I → A} {p : X → I}
    (tab : Cost D z 0) (sel : Cost D p 0) :
    Cost D (fun x => z x (p x))
      (width A * (Nat.card I * (2 * width I + 1) + 4 * (1 + Nat.card I))) := by
  apply Cost.pins
  intro j
  let test := fun x i => p x = i ∧ Bus.send (z x i) j = true
  have all : Cost D test (Nat.card I * (2 * width I + 1)) := by
    apply Cost.piConst
    intro i
    have a := (sel.pair (Cost.const _ i)).map Gates.eq_pin
    have b := ((tab.eval i).send_wire.eval j).map Gates.true_eq
    exact (a.andProp b).le (by omega)
  have yes := all.map Gates.existsFin
  exact (Cost.decide_wire (fun x => ∃ i, test x i) yes).congr (by intro x; simp [test])

private lemma grab {X : Type} {D : Deck X}
    {z : X → t.stencil.H → f.B × t.Y} {p : X → t.stencil.H}
    (tab : Cost D z 0) (sel : Cost D p 0) :
    Cost D (fun x => z x (p x)) (c.p ^ 25000) := by
  have hw : Poly c 20002 (width (f.B × t.Y)) := by
    rw [width_prod]
    exact (addressCap f).add t.middleWidth
  have hc := t.branches.of t.paths
  have ha := alphabetSize t.stencil.H (hc.out.trans (pow_one _).le)
  have v := hc.mul (((Poly.num c (x:=2) (by decide)).mul ha).add (Poly.one c))
  have w := (Poly.num c (x:=4) (by decide)).mul ((Poly.one c).add hc)
  exact (selectSignal tab sel).le ((hw.mul (v.add w)).limit (by decide))

lemma cellsBound : Toll c 402 (Nat.card t.Cells) := by
  rw [Nat.card_prod]
  exact (Toll.base f).mul (t.branches.of t.hosts)

lemma boxesBound : Toll c 402 (Nat.card t.Boxes) := by
  rw [Nat.card_prod]
  exact (Toll.base f).mul (t.branches.of t.copies)

set_option maxHeartbeats 3500000 in
set_option synthInstance.maxSize 2048 in
lemma assemble_gates :
    Gates (fun p : t.Loc × t.Local => t.assemble p.1 p.2) (toll c (shield 200000)) := by
  let X := t.Loc × t.Local
  let D := Deck.own X
  let r := fun p : X => t.assemble p.1 p.2
  have h := Cost.own X
  have localData (b : f.B) :
      Cost D (fun p => Circuit.localTuple t.g t.k f.D t.D t.stencil.H (p.2 b)) 0 :=
    h.snd.eval b
  have layout : Cost D (fun p => (r p).layout) 0 :=
    Cost.piZero fun b => (localData b.1).fst.eval b.2
  have owner : Cost D (fun p => (r p).owner) 0 :=
    Cost.piZero fun b => (localData b).snd.fst
  have plans (m : Bool) : Cost D (fun p => (r p).plan m) (toll c 32000) := by
    have dg (v : t.Cells) (d : Port t.D) :
        Cost D (fun p => ((r p).plan m).graph.dart v d) (c.p ^ 25001) := by
      have a := ((((localData v.1).snd.snd.fst.eval m).eval v.2).eval d)
      have z := t.grab (h.fst.eval v.1) a.fst
      have fee := Poly.unit c 25000
      exact ((z.fst.pair a.snd).pair z.snd).le
        (by rw [Nat.add_zero]; exact (fee.add fee).out)
    have graph : Cost D (fun p => ((r p).plan m).graph)
        (Nat.card t.Cells * (Nat.card (Port t.D) * c.p ^ 25001)) := by
      change Cost D (fun p => ((r p).plan m).graph.dart) _
      apply Cost.piConst
      intro v
      exact Cost.piConst (z := fun p => ((r p).plan m).graph.dart v) (dg v)
    have pg (v : t.Cells) (j : t.g.C) :
        Cost D (fun p => ((r p).plan m).pull v j) (c.p ^ 25001) := by
      have a := ((((localData v.1).snd.snd.snd.fst.eval m).eval v.2).eval j)
      have z := t.grab (h.fst.eval v.1) a.fst
      have fee := Poly.unit c 25000
      exact ((z.fst.pair a.snd.fst).pair (z.snd.pair a.snd.snd)).le
        (by simp only [Nat.add_zero]; exact (fee.add fee).out)
    have pull : Cost D (fun p => ((r p).plan m).pull)
        (Nat.card t.Cells * (Nat.card t.g.C.ty * c.p ^ 25001)) := by
      apply Cost.piConst
      intro v
      exact Cost.piConst (z := fun p => ((r p).plan m).pull v) (pg v)
    have routes : Cost D (fun p => ((r p).plan m).routes) 0 :=
      Cost.piZero fun b => (((localData b.1).snd.snd.snd.snd).eval m).eval b.2
    have left := t.cellsBound.mul (t.turnDirs.mul (Poly.unit c 25001))
    have right := t.cellsBound.mul ((t.branches.of t.seats).mul (Poly.unit c 25001))
    exact (graph.pair (pull.pair routes)).le
      (by rw [Nat.add_zero]; exact (left.add right).lim (by decide))
  have plan := Cost.piConst (D := D) (z := fun p => (r p).plan) plans
  have cost := (Toll.raw c 32000).left (Poly.num c (x := 2) (by decide))
  exact (layout.pair (owner.pair plan)).le (by
    simp only [Nat.zero_add, show Nat.card Bool = 2 by simp]
    exact cost.shielded (by decide))

lemma design_gates :
    Gates (fun p : t.PackedGraph × Totals f => t.design p.1 p.2)
      (toll c (shield 220000)) := by
  let X := t.PackedGraph × Totals f
  have p := Cost.own X
  have loc := p.fst.map t.locations_gates
  have data := (p.fst.pair (p.snd.pair loc)).map t.data_gates
  have rules := data.map t.rules_gates
  have calcG := (loc.pair rules).map t.assemble_gates
  have h1 := Toll.sh c 210000
  have h2 := Toll.sh c 200000
  refine calcG.le ?_
  simp only [Nat.zero_add]
  exact ((h1.add ((h1.add h1).add h2)).add h2).shielded (by decide)

variable (r : Fabric f.D f.B t.Z)

lemma design_eq (w : Totals f) (hw : ∀ b d, (w b d).val = r.total b d)
    (cap : ∀ z, r.load z ≤ f.loadCap) :
    t.design r.graph w = t.stencil.pattern r := by
  have hl : (t.level w).val = r.level := by
    have eq : (∑ b, if 0 < ∑ d, r.total b d then 1 else 0) = #{b | r.live b} := by
      calc
        _ = ∑ b, if r.live b then 1 else 0 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases h : r.live b
          · rw [ite_eq_left h, ite_eq_left (show 0 < ∑ d, r.total b d from h)]
          · rw [ite_eq_right h, ite_eq_right (show ¬ 0 < ∑ d, r.total b d from h)]
        _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    dsimp only [level]
    simp_rw [hw, eq]
    exact min_eq_left ((r.level_le _ cap).trans (loadCapBound f))
  unfold design Stencil.pattern
  refine congrArg (t.stencil.assemble _) (funext fun b => ?_)
  refine congrArg t.stencil.rule ?_
  simp [window, data, batch, Stencil.window, locations, hw, hl, funext_iff, Fabric.mean]

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Turn

end
end
end
