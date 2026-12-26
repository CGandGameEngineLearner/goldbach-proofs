import Mathlib
import Conjectures.Bsd.ClosureShaFlatsIndstepV1
import Conjectures.Bsd.FlatsIndstepDeployApiV1.M09DeployScanScriptBlocks

/-!
Press P02: Adaptive query trees, dictionary key allocation, port assignments,
bounded-state scanning, private scratch tapes, metadata checks, table placements,
validators, and rank-order offset spooling.

Source attribution: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
`OAI/NumberTheory/HeckeWeil/Flats/Press/{Tree,Keys,Ports,Scan,Tape,Check,Table,Validator,Prefix}.lean`.
-/

noncomputable section

open Finset

namespace Conjectures.Bsd.UpperSsFlatsBarrierV3.Press

open scoped Classical
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.FlatsIndstepDeployApiV1

/-! ## Local Scale Helpers -/

section ScaleHelpers

lemma p_ge_100 (c : Scale) : 100 ≤ c.p := by
  have hdp := ScaleAux.dp_ge c
  have hSpos : 1 ≤ c.S := by rw [c.S_eq]; exact Nat.one_le_pow _ _ (by decide)
  have h1 : c.dp ≤ c.p := by rw [c.p_eq]; exact Nat.lt_two_pow_self.le
  omega

lemma dH_le_p (c : Scale) : c.dH ≤ c.p := by
  have hM := ScaleAux.M_ge c
  have hSpos : 1 ≤ c.S := by rw [c.S_eq]; exact Nat.one_le_pow _ _ (by decide)
  have hS1 : c.S ≤ 2 ^ c.S := Nat.lt_two_pow_self.le
  have h1 : 10 * c.S ^ 2 ≤ 2 ^ 4 * (2 ^ c.S) ^ 2 := by
    have h10 : 10 ≤ 2 ^ 4 := by decide
    gcongr
  rw [c.dH_eq, c.dJ_eq, c.p_eq, c.dp_eq]
  calc 10 * c.S ^ 2 ≤ 2 ^ 4 * (2 ^ c.S) ^ 2 := h1
    _ = 2 ^ (4 + 2 * c.S) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ 2 ^ (c.M * c.S) := Nat.pow_le_pow_right (by decide) (by nlinarith)

lemma q_le_two_pow_dH (c : Scale) : c.q ≤ 2 ^ c.dH := by
  rw [ScaleAux.q_pow2 c]
  exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)

lemma p_pow_le_p_pow (c : Scale) {a b : ℕ} (h : a ≤ b) : c.p ^ a ≤ c.p ^ b :=
  Nat.pow_le_pow_right (ScaleAux.p_pos c) h

lemma mul_p_pow_le (c : Scale) {k a b : ℕ} (hk : k ≤ c.p) (hab : a + 1 ≤ b) :
    k * c.p ^ a ≤ c.p ^ b := by
  calc k * c.p ^ a ≤ c.p * c.p ^ a := Nat.mul_le_mul_right _ hk
    _ = c.p ^ (a + 1) := by rw [pow_succ, mul_comm]
    _ ≤ c.p ^ b := p_pow_le_p_pow c hab

lemma card_bits_eq (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by
  simp [Bits, Fintype.card_bool, Fintype.card_fin]

lemma natCard_bits_eq (n : ℕ) : Nat.card (Bits n) = 2 ^ n := by
  rw [Nat.card_eq_fintype_card, card_bits_eq]

end ScaleHelpers

/-! ## 1. Query Trees (`Press/Tree.lean`) -/

section TreeSec

/-- Input chunks to a job (padded). -/
abbrev Inbox (c : Scale) := c.Size → Bits c.q

/-- Query tree (no size bound). -/
inductive Tree (c : Scale) (α : Type)
  | leaf (a : α)
  | node (i : c.Size) (j : Fin c.q) (sub : Bool → Tree c α)

variable {c : Scale} {α β : Type}

namespace Tree

/-- Result by following queries. -/
def eval (x : Inbox c) : Tree c α → α
  | leaf a => a
  | node i j sub => eval x (sub (x i j))

/-- Number of queries on input. -/
def time (x : Inbox c) : Tree c α → ℕ
  | leaf _ => 0
  | node i j sub => time x (sub (x i j)) + 1

/-- Continue depending on result. -/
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

/-- Query complexity bound (may depend on actual input). -/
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

end Read

end TreeSec

/-! ## 2. Task Dictionary Namespaces (`Press/Keys.lean`) -/

section KeysSec

variable (c : Scale)

/-- Bits available within a slot. -/
def keyspace := c.p ^ shield 500

/-- Key allocation, a family per slot. -/
def slots : (Fin c.p × Bits (keyspace c)) ↪ c.TaskKey :=
  (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_prod, Fintype.card_fin, card_bits_eq, card_bits_eq,
      c.p_eq, ← pow_add]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    unfold keyspace Scale.keyBits
    rw [shield_eq, shield_eq]
    have hp100 := p_ge_100 c
    have hdp_le : c.dp ≤ c.p := by rw [c.p_eq]; exact Nat.lt_two_pow_self.le
    have hp_le : c.p ≤ c.p ^ 500 := by
      simpa using p_pow_le_p_pow c (by decide : 1 ≤ 500)
    have h512 : 2 * c.p ^ 500 ≤ c.p ^ 512 := mul_p_pow_le c (by omega) (by decide)
    omega)).some

/-- Slot number by dictionary key. -/
def part : c.TaskKey → ℕ := Function.extend (slots c) (fun p => p.1.val) (fun _ => 0)

variable {c : Scale}

/-- Dictionary obligation that can be fulfilled within an interval of slots. -/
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

/-- Do-nothing processor for inhabitation. -/
def emptyProcessor (c : Scale) : c.Processor :=
  ⟨default, fun _ => none, fun s _ => s, fun _ => 0⟩

/-- Fulfill a family of processor requirements with one slot. -/
lemma dedicate {A : Type} [Finite A] (P : A → c.Processor → Prop)
    (able : ∀ a, ∃ p, P a p) (small : Nat.clog 2 (Nat.card A) ≤ keyspace c)
    {n} (hn : n < c.p) :
    ∃ key : A → c.TaskKey, Reserved n (n + 1) fun d => ∀ a i, P a (d i (key a)) := by
  let _ := Fintype.ofFinite A
  choose proc hp using able
  obtain ⟨e⟩ : Nonempty (A ↪ Bits (keyspace c)) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [card_bits_eq, ← Nat.card_eq_fintype_card]
      exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp small)
  let key (a : A) := slots c (⟨n, hn⟩, e a)
  have inj : Function.Injective key := fun _ _ h =>
    e.injective (Prod.mk.inj ((slots c).injective h)).2
  refine ⟨key, Nat.le_succ _, fun _ => Function.extend key proc (fun _ => emptyProcessor c),
    fun d hd a i => ?_⟩
  dsimp only at hd
  have v : part c (key a) = n := (slots c).injective.extend_apply ..
  rw [hd i _ v.ge (by omega), inj.extend_apply]
  exact hp _

end KeysSec

/-! ## 3. Port Assignments (`Press/Ports.lean`) -/

section PortsSec

variable {c : Scale} {S : Type}

/-- Chunk reference. -/
abbrev Ref (c : Scale) := c.Page × c.Addr

/-- Reference exterior. -/
def outer (a : c.Outer) : Ref c := (a.1, a.2.castAdd _)

/-- Reference scratch. -/
def inner (a : c.Inner) : Ref c := (a.1, a.2.natAdd _)

/-- Chunk by reference. -/
def fetch (x : c.Exterior) (u : c.Scratch) (r : Ref c) := Scale.fetch x u r.1 r.2

lemma outer_get (x : c.Exterior) (u : c.Scratch) (a : c.Outer) :
    fetch x u (outer a) = x a := by simp [fetch, Scale.fetch, outer]

lemma inner_get (x : c.Exterior) (u : c.Scratch) (a : c.Inner) :
    fetch x u (inner a) = u a := by simp [fetch, Scale.fetch, inner]

/-- Port assignment: bijection of live names with active slots. -/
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

lemma arity : p.size.val + 1 = p.live.card := by simpa using p.sum fun _ => (1 : ℕ)

variable (k : c.TaskKey) (src : S → Ref c)

/-- Job accessing inputs by name. -/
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

/-- Allocate ports to live names given size hypotheses. -/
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

end Ports

end PortsSec

/-! ## 4. Bounded-State Tree Scanning (`Press/Scan.lean`) -/

section ScanSec

variable {c : Scale} {α β : Type}

namespace Tree

/-- On given inbox, stays within given state pool. -/
def Stays (pool : Finset (Tree c α)) (x : Inbox c) : Tree c α → Prop
  | leaf a => leaf a ∈ pool
  | node i j s => node i j s ∈ pool ∧ Stays pool x (s (x i j))

lemma Stays.mono {pool pool' : Finset (Tree c α)} (sub : pool ⊆ pool') {x t}
    (h : Stays pool x t) : Stays pool' x t := by
  induction t with
  | leaf => exact sub h
  | node _ _ _ ih => exact ⟨sub h.1, ih _ h.2⟩

/-- State transition from query answer. -/
def next (t : Tree c α) (b : Bool) : Tree c α :=
  match t with
  | .leaf _ => t
  | .node _ _ s => s b

/-- Query index if active. -/
def test : Tree c α → Option (c.Size × Fin c.q)
  | leaf _ => none
  | node i j _ => some (i, j)

/-- Subtrees through depth `n-1`. -/
def hull : ℕ → Tree c α → Finset (Tree c α)
  | 0, _ => ∅
  | n + 1, t => insert t (hull n (t.next false) ∪ hull n (t.next true))

lemma card_hull (n : ℕ) (t : Tree c α) : (hull n t).card < 2 ^ n := by
  induction n generalizing t with
  | zero => simp [hull]
  | succ n ih =>
    rw [hull, pow_succ]
    refine lt_of_le_of_lt ((card_insert_le ..).trans
      (Nat.add_le_add_right (card_union_le ..) 1)) ?_
    have := ih (t.next false)
    have := ih (t.next true)
    omega

/-- Augment state pool by the hull to the query limit. -/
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

/-- Readout (meaningful at leaves). -/
def value : Tree c SignType → SignType
  | leaf a => a
  | _ => 0

/-- Encode states from given pool. -/
lemma processor (t : Tree c SignType) (pool : Finset (Tree c SignType))
    (card : pool.card ≤ 2 ^ c.stateBits) :
    ∃ p : c.Processor, ∀ ar x, t.time x ≤ 8 * ar * c.q → Stays pool x t →
      p.eval ar x = t.eval x := by
  obtain ⟨e⟩ : Nonempty (pool ↪ c.TaskState) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe, card_bits_eq]
    exact card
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

/-- Scan through laps `I`, contributing values to accumulator (`B` codes its state). -/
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
  let _ := Fintype.ofFinite B
  have aux (s : Finset I) :
      ∃ (t : B → Tree c SignType) (p : Finset (Tree c SignType)),
        p.card ≤ (1 + s.card * 2 ^ limit) * Fintype.card B ∧
        ∀ a x, (∀ i, time i x ≤ limit) →
          (t (code a)).eval x = finish (code (a + ∑ i ∈ s, f i x)) ∧
          (t (code a)).time x ≤ ∑ i ∈ s, time i x ∧
          Tree.Stays p x (t (code a)) := by
    induction s using Finset.induction_on with
    | empty =>
      let t (b : B) : Tree c SignType := Tree.leaf (finish b)
      refine ⟨t, univ.image t, ?_, fun a x _ => ?_⟩
      · simpa using (card_image_le (s := univ) (f := t))
      · rw [sum_empty, sum_empty, add_zero]
        exact ⟨rfl, le_rfl, mem_image_of_mem _ (mem_univ (code a))⟩
    | @insert i s hi ih =>
      obtain ⟨t, p, cnt, ht⟩ := ih
      obtain ⟨u, hu⟩ := h i
      let v (b : B) := u.bind fun y => t (step b y)
      let d := univ.biUnion fun b => Tree.hull limit (v b)
      refine ⟨v, p ∪ d, ?_, fun a x hx => ?_⟩
      · have dc : d.card ≤ ∑ _ : B, 2 ^ limit :=
          card_biUnion_le.trans (sum_le_sum fun _ _ => (Tree.card_hull ..).le)
        rw [sum_const, card_univ, smul_eq_mul] at dc
        refine (card_union_le ..).trans ((Nat.add_le_add cnt dc).trans ?_)
        rw [card_insert_of_notMem hi]
        apply le_of_eq
        ring
      · obtain ⟨e, r, w⟩ := ht (a + f i x) x hx
        rw [sum_insert hi, sum_insert hi, ← add_assoc]
        dsimp only [v]
        rw [Tree.eval_bind, Tree.time_bind, (hu x).1, hstep, add_comm (Tree.time x _)]
        refine ⟨e, Nat.add_le_add (hu x).2 r, Tree.bind_stays ?_ ((hu x).2.trans (hx i)) ?_⟩
        · intro z hz
          exact mem_union_right _ (mem_biUnion.mpr ⟨code a, mem_univ _, hz⟩)
        · rw [(hu x).1, hstep]
          exact w.mono subset_union_left
  obtain ⟨t, pool, cnt, ht⟩ := aux univ
  obtain ⟨p, hp⟩ := Tree.processor (t (code 0)) pool (cnt.trans (by
    simpa [Nat.card_eq_fintype_card] using small))
  refine ⟨p, fun ar x hx hr => ?_⟩
  obtain ⟨e, r, w⟩ := ht 0 x hx
  rw [hp _ _ (r.trans hr) w, e, zero_add]

end ScanSec

/-! ## 5. Private Scratch Tapes (`Press/Tape.lean`) -/

section TapeSec

/-- Scratch bit index. -/
abbrev SiteBit (c : Scale) := c.Inner × Fin c.q

/-- Scratch depth in page. -/
def depth {c : Scale} (a : c.Inner) := a.2.val

/-- All scratch bits (count). -/
def volume (c : Scale) := Nat.card (SiteBit c)

/-- Private guesses drawn from distinct scratch bits. -/
structure Tape (c : Scale) (X : Type) where
  I : Type
  [finite : Finite I]
  loc : I ↪ SiteBit c
  project : (I → Bool) ≃ X

instance {c : Scale} {X : Type} (t : Tape c X) : Finite t.I := t.finite

variable {c : Scale} {X Y : Type}

namespace Tape

variable (t : Tape c X)

/-- Read guesses. -/
def get (u : c.Scratch) : X := t.project fun i => u (t.loc i).1 (t.loc i).2

/-- Number of bits drawn. -/
def fee : ℕ := Nat.card t.I

lemma card : Nat.card X = 2 ^ t.fee := by
  rw [← Nat.card_congr t.project, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool]
  rfl

/-- Reads strictly before depth. -/
def Before (d : ℕ) : Prop := ∀ i, depth (t.loc i).1 < d

/-- Reads at or after depth. -/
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

lemma fiber_eq (x y : X) :
    (univ.filter fun u => t.get u = x).card = (univ.filter fun u => t.get u = y).card := by
  let perm := Function.extend t.loc
    (fun i => Equiv.swap (t.project.symm x i) (t.project.symm y i))
    (fun _ => Equiv.refl _)
  let e : c.Scratch ≃ c.Scratch := Equiv.piCongrRight fun a =>
    Equiv.piCongrRight fun b => perm (a, b)
  apply card_equiv e
  intro u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, get, ← Equiv.eq_symm_apply, funext_iff]
  refine forall_congr' fun i => ?_
  have he : e u (t.loc i).1 (t.loc i).2 = perm (t.loc i) (u (t.loc i).1 (t.loc i).2) := rfl
  rw [he]
  have hperm : perm (t.loc i) = Equiv.swap (t.project.symm x i) (t.project.symm y i) :=
    t.loc.injective.extend_apply _ _ _
  rw [hperm]
  constructor
  · intro h
    rw [h, Equiv.swap_apply_left]
  · intro h
    exact (Equiv.swap _ _).injective (h.trans (Equiv.swap_apply_left _ _).symm)

/-- Number of scratch settings per outcome. -/
lemma fiber [Finite X] (x : X) :
    ((univ.filter fun u => t.get u = x).card : ℚ) = 2 ^ ((volume c : ℤ) - t.fee) := by
  let _ := Fintype.ofFinite X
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

/-- Join tapes disjoint by depth. -/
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

lemma uniform [Finite X] (x : X) (v : ℚ) :
    (∑ u, if t.get u = x then v else 0) = 2 ^ ((volume c : ℤ) - t.fee) * v := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, t.fiber]

end Tape

end TapeSec

/-! ## 6. Metadata Verification Jobs (`Press/Check.lean`) -/

section CheckSec

variable (c : Scale)

/-- Report digit bound. -/
def rad := c.H ^ 8

/-- Claimed sums. -/
abbrev Report (K : Type) := K → Fin (rad c)

/-- Per lap: test result and statistics. -/
abbrev Mark (K : Type) := Prop × (K → ℕ)

variable {c : Scale} {I K : Type}

/-- The statistics pass and match the claimed sums. -/
def Claims [Fintype I] (f : I → Mark K) (r : Report c K) : Prop :=
  (∀ i, (f i).1) ∧ ∀ k, (r k).val = ∑ i, (f i).2 k

/-- Success indicator. -/
def bitSign (P : Prop) : SignType := if P then 1 else 0

namespace Check

/-- Lap statistics with failure indicator. -/
def data (m : Mark K) : Option K → ℕ
  | none => if m.1 then 0 else 1
  | some k => m.2 k

/-- Cap at overflow value. -/
def clip (c : Scale) (a : Option K → ℕ) (k : Option K) : Fin (rad c + 1) :=
  ⟨min (a k) (rad c), by omega⟩

/-- Accumulate clipped sums. -/
def step (b : Option K → Fin (rad c + 1)) (a : Option K → ℕ) :=
  clip c fun k => (b k).val + a k

lemma step_eq (a a' : Option K → ℕ) : step (clip c a) a' = clip c (a + a') := by
  funext k
  exact Fin.ext (by simp [step, clip]; omega)

/-- Test all sums (no overflow can pass). -/
def finish (r : Report c K) (b : Option K → Fin (rad c + 1)) :=
  bitSign ((b none).val = 0 ∧ ∀ k, (r k).val = (b (some k)).val)

lemma finish_clip [Fintype I] (r : Report c K) (f : I → Mark K) :
    finish r (clip c (∑ i, data (f i))) = bitSign (Claims f r) := by
  have pos : 0 < rad c := pow_pos (ScaleAux.H_pos c) 8
  simp only [finish, clip, Finset.sum_apply, data, Claims]
  congr 1
  apply propext
  apply and_congr
  · rw [show ∀ x, min x (rad c) = 0 ↔ x = 0 by omega]
    simp
  · exact forall_congr' fun k => by omega

end Check

/-- Lap query budget in terminal evaluation. -/
def maxLap (c : Scale) := c.p ^ shield 3000

/-- Query budget per verification lap. -/
def probe (c : Scale) := c.p ^ shield 256

/-- Verify by scanning, counting failures and adding statistics (all clipped). -/
lemma scan_check [Fintype I] [Finite K]
    (r : Report c K) (f : I → Inbox c → Mark K)
    (hf : ∀ i, Read (f i) (fun _ => probe c))
    (hi : Nat.card I ≤ c.q / c.p ^ shield 300)
    (hk : Nat.card K ≤ c.p ^ shield 32) :
    ∃ p : c.Processor, ∀ ar x, 1 ≤ ar →
      p.eval ar x = bitSign (Claims (fun i => f i x) r) := by
  let _ := Fintype.ofFinite K
  have hsmall :
      (1 + Nat.card I * 2 ^ probe c) * Nat.card (Option K → Fin (rad c + 1)) ≤ 2 ^ c.stateBits := by
    have hp100 := p_ge_100 c
    have hdH := dH_le_p c
    have hq := q_le_two_pow_dH c
    have hI : Nat.card I ≤ 2 ^ c.dH := hi.trans ((Nat.div_le_self _ _).trans hq)
    have hL : 1 + Nat.card I * 2 ^ probe c ≤ 2 ^ (1 + c.dH + probe c) := by
      have h1 : 1 ≤ 2 ^ (c.dH + probe c) := Nat.one_le_pow _ _ (by decide)
      calc 1 + Nat.card I * 2 ^ probe c
          ≤ 1 + 2 ^ c.dH * 2 ^ probe c := by gcongr
        _ = 1 + 2 ^ (c.dH + probe c) := by rw [pow_add]
        _ ≤ 2 ^ (c.dH + probe c) + 2 ^ (c.dH + probe c) := by omega
        _ = 2 ^ (1 + c.dH + probe c) := by
          rw [show 1 + c.dH + probe c = (c.dH + probe c) + 1 by omega, pow_succ]; ring
    have hrad : rad c + 1 ≤ 2 ^ (8 * c.dH + 1) := by
      unfold rad
      rw [c.H_eq, ← pow_mul, mul_comm, pow_succ]
      have h1 : 1 ≤ 2 ^ (8 * c.dH) := Nat.one_le_pow _ _ (by decide)
      omega
    have hR : Nat.card (Option K → Fin (rad c + 1)) ≤ 2 ^ ((8 * c.dH + 1) * (Nat.card K + 1)) := by
      rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := Option K), Fintype.card_option,
        ← Nat.card_eq_fintype_card]
      calc (rad c + 1) ^ (Nat.card K + 1)
          ≤ (2 ^ (8 * c.dH + 1)) ^ (Nat.card K + 1) := Nat.pow_le_pow_left hrad _
        _ = 2 ^ ((8 * c.dH + 1) * (Nat.card K + 1)) := (pow_mul _ _ _).symm
    have hK2 : Nat.card K + 1 ≤ 2 * c.p ^ 32 := by
      rw [shield_eq] at hk
      have h1 : 1 ≤ c.p ^ 32 := Nat.one_le_pow _ _ (ScaleAux.p_pos c)
      omega
    have hexpR : (8 * c.dH + 1) * (Nat.card K + 1) ≤ c.p ^ 34 := by
      have h1 : 8 * c.dH + 1 ≤ 9 * c.p := by omega
      have h18 : 18 * c.p ^ 33 ≤ c.p ^ 34 := mul_p_pow_le c (by omega) (by decide)
      calc (8 * c.dH + 1) * (Nat.card K + 1)
          ≤ (9 * c.p) * (2 * c.p ^ 32) := Nat.mul_le_mul h1 hK2
        _ = 18 * c.p ^ 33 := by rw [show c.p ^ 33 = c.p * c.p ^ 32 by rw [pow_succ, mul_comm]]; ring
        _ ≤ c.p ^ 34 := h18
    have hexp : 1 + c.dH + probe c + (8 * c.dH + 1) * (Nat.card K + 1) ≤ c.stateBits := by
      unfold probe Scale.stateBits
      rw [shield_eq, shield_eq]
      have hp34 : c.p ^ 34 ≤ c.p ^ 256 := p_pow_le_p_pow c (by decide)
      have h1p : 1 + c.dH ≤ c.p ^ 256 := by
        have h2p : 2 * c.p ≤ c.p ^ 2 := by nlinarith
        have hp2 : c.p ^ 2 ≤ c.p ^ 256 := p_pow_le_p_pow c (by decide)
        omega
      have h4096 : 3 * c.p ^ 256 ≤ c.p ^ 4096 := mul_p_pow_le c (by omega) (by decide)
      omega
    calc (1 + Nat.card I * 2 ^ probe c) * Nat.card (Option K → Fin (rad c + 1))
        ≤ 2 ^ (1 + c.dH + probe c) * 2 ^ ((8 * c.dH + 1) * (Nat.card K + 1)) := Nat.mul_le_mul hL hR
      _ = 2 ^ (1 + c.dH + probe c + (8 * c.dH + 1) * (Nat.card K + 1)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ c.stateBits := Nat.pow_le_pow_right (by decide) hexp
  obtain ⟨p, hp⟩ := scan (Check.clip c) Check.step Check.step_eq (Check.finish r) _ _
    (fun i => (hf i).map Check.data) (probe c) hsmall
  refine ⟨p, fun ar x ha => ?_⟩
  have htime : (∑ _i : I, probe c) ≤ 8 * ar * c.q := by
    rw [sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    unfold probe
    rw [shield_eq]
    rw [shield_eq] at hi
    have hp256 : c.p ^ 256 ≤ c.p ^ 300 := p_pow_le_p_pow c (by decide)
    have hqle : Nat.card I * c.p ^ 256 ≤ c.q := by
      calc Nat.card I * c.p ^ 256
          ≤ (c.q / c.p ^ 300) * c.p ^ 300 := Nat.mul_le_mul hi hp256
        _ ≤ c.q := Nat.div_mul_le_self _ _
    have h8 : c.q ≤ 8 * ar * c.q := Nat.le_mul_of_pos_left c.q (by omega)
    exact hqle.trans h8
  rw [hp ar x (fun _ => le_rfl) htime]
  exact Check.finish_clip _ _

/-- Scan for terminal job returning product of signs. -/
lemma scan_sign [Fintype I] (f : I → Inbox c → SignType) (time : I → Inbox c → ℕ)
    (h : ∀ i, Read (f i) (time i)) (hi : Nat.card I ≤ c.q) :
    ∃ p : c.Processor, ∀ ar x, (∀ i, time i x ≤ maxLap c) →
      (∑ i, time i x) ≤ 8 * ar * c.q →
      p.eval ar x = ∏ i, f i x := by
  have hsmall :
      (1 + Nat.card I * 2 ^ maxLap c) * Nat.card SignType ≤ 2 ^ c.stateBits := by
    have hp100 := p_ge_100 c
    have hdH := dH_le_p c
    have hq := q_le_two_pow_dH c
    have hI : Nat.card I ≤ 2 ^ c.dH := hi.trans hq
    have hL : 1 + Nat.card I * 2 ^ maxLap c ≤ 2 ^ (1 + c.dH + maxLap c) := by
      have h1 : 1 ≤ 2 ^ (c.dH + maxLap c) := Nat.one_le_pow _ _ (by decide)
      calc 1 + Nat.card I * 2 ^ maxLap c
          ≤ 1 + 2 ^ c.dH * 2 ^ maxLap c := by gcongr
        _ = 1 + 2 ^ (c.dH + maxLap c) := by rw [pow_add]
        _ ≤ 2 ^ (c.dH + maxLap c) + 2 ^ (c.dH + maxLap c) := by omega
        _ = 2 ^ (1 + c.dH + maxLap c) := by
          rw [show 1 + c.dH + maxLap c = (c.dH + maxLap c) + 1 by omega, pow_succ]; ring
    have hSign : Nat.card SignType ≤ 2 ^ 2 := by
      rw [Nat.card_eq_fintype_card]; decide
    have hexp : 1 + c.dH + maxLap c + 2 ≤ c.stateBits := by
      unfold maxLap Scale.stateBits
      rw [shield_eq, shield_eq]
      have h1p : 1 + c.dH + 2 ≤ c.p ^ 3000 := by
        have h2p : 2 * c.p ≤ c.p ^ 2 := by nlinarith
        have hp2 : c.p ^ 2 ≤ c.p ^ 3000 := p_pow_le_p_pow c (by decide)
        omega
      have h4096 : 2 * c.p ^ 3000 ≤ c.p ^ 4096 := mul_p_pow_le c (by omega) (by decide)
      omega
    calc (1 + Nat.card I * 2 ^ maxLap c) * Nat.card SignType
        ≤ 2 ^ (1 + c.dH + maxLap c) * 2 ^ 2 := Nat.mul_le_mul hL hSign
      _ = 2 ^ (1 + c.dH + maxLap c + 2) := (pow_add _ _ _).symm
      _ ≤ 2 ^ c.stateBits := Nat.pow_le_pow_right (by decide) hexp
  obtain ⟨p, hp⟩ := scan Additive.toMul (fun a x => a * Additive.toMul x)
    (fun _ _ => rfl) id _ _ (fun i => (h i).map Additive.ofMul)
    (maxLap c) hsmall
  exact ⟨p, fun ar x h1 h2 => by rw [hp _ _ h1 h2]; simp⟩

end CheckSec

/-! ## 7. Private Metadata Tables & Placements (`Press/Table.lean`) -/

section TableSec

variable (c : Scale)

/-- Bits per word. -/
def word := c.p ^ shield 128

/-- Word of private metadata. -/
abbrev Word := Bits (word c)

/-- Depth band for a file (chunk count per page). -/
def strip := c.T ^ 2 / c.p ^ 13

/-- One metadata word per lane packed into a chunk. -/
structure Offset (Y : Type) where
  bit : (Y × Fin (word c)) ↪ Fin c.q

/-- One chunk location per base within a depth band. -/
structure Placement (B : Type) where
  loc : B ↪ c.Inner
  start : ℕ
  assign b : depth (loc b) ∈ Ico start (start + strip c)

variable {c : Scale} {B Y : Type}

/-- Allocate lane words given room. -/
def offset [Finite Y] (small : Nat.card Y ≤ c.q / word c) : Offset c Y := by
  let _ := Fintype.ofFinite Y
  exact ⟨(Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact (Nat.mul_le_mul_right (word c) small).trans (Nat.div_mul_le_self _ _))).some⟩

lemma placement [Finite B] (start : ℕ) (h : start + strip c ≤ c.innerFill)
    (small : Nat.card B ≤ c.pageCount * strip c) :
    ∃ p : Placement c B, p.start = start := by
  let _ := Fintype.ofFinite B
  obtain ⟨e⟩ : Nonempty (B ↪ c.Page × Fin (strip c)) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        ← Nat.card_eq_fintype_card]
      exact small)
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

/-- Read word at lane. -/
def Offset.see (o : Offset c Y) (x : Bits c.q) (y : Y) : Word c :=
  fun b => x (o.bit (y, b))

lemma Offset.read (o : Offset c Y) (i : c.Size) (y : Y) :
    Read (fun x => o.see (x i) y) (fun _ => word c) :=
  (Read.array (fun b => Read.bit i (o.bit (y, b)))).le (by simp)

namespace Placement

variable (p : Placement c B)

/-- Per-page cost of using these locations once. -/
lemma charge [Fintype B] (a : c.Page) : (∑ b, if (p.loc b).1 = a then 1 else 0) ≤ strip c := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  apply le_trans (card_le_card_of_injOn (fun b => depth (p.loc b))
      (fun b _ => p.assign b) ?_)
  · simp
  · intro b hb b' hb' eq
    exact p.loc.injective (Prod.ext ((mem_filter.mp hb).2.trans
      (mem_filter.mp hb').2.symm) (Fin.ext eq))

variable [Finite B] [Finite Y] (o : Offset c Y)

/-- Tape for an entire file. -/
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

end Placement

end TableSec

/-! ## 8. Dictionary Validators (`Press/Validator.lean`) -/

section ValidatorSec

variable {c : Scale} {A S I K : Type} [Fintype S] [Fintype I]

/-- Family of metadata verification jobs sharing a local test. -/
structure Validator (c : Scale) (A S K : Type) [Fintype S] where
  ports : Ports c S
  full : ports.live = univ
  key : A × Report c K → c.TaskKey

namespace Validator

variable (v : Validator c A S K)

/-- Job determined by local parameters, report, and scratch addresses. -/
def job (a : A) (r : Report c K) (src : S → c.Inner) :=
  v.ports.job (v.key (a, r)) (inner ∘ src)

lemma uses (a r src p) :
    (v.job a r src).uses p = ∑ s, if (src s).1 = p then 1 else 0 := by
  rw [job, Ports.uses, v.full]; rfl

variable (test : A → I → (S → Bits c.q) → Mark K)

/-- Dictionary requirement: job verifies exactly the local tests and report. -/
def Need (d : c.Dictionary) : Prop :=
  ∀ a r src x u, (v.job a r src).eval d x u =
    bitSign (Claims (fun i => test a i (u ∘ src)) r)

/-- Build a validator using one dictionary slot under size bounds. -/
lemma build [Finite A] [Nonempty S] [Finite K]
    (hf : ∀ a i (label : S → c.Size),
      Read (fun z => test a i (z ∘ label)) (fun _ => probe c))
    (hi : Nat.card I ≤ c.q / c.p ^ shield 300)
    (hk : Nat.card K ≤ c.p ^ shield 32)
    (ha : Nat.clog 2 (Nat.card A) ≤ c.p ^ shield 400)
    (hs : Nat.card S ≤ c.maxInputs)
    {n} (hn : n < c.p) :
    ∃ v : Validator c A S K, Reserved n (n + 1) (v.Need test) := by
  obtain ⟨p, full⟩ := Ports.full hs
  let P (t : A × Report c K) (r : c.Processor) := ∀ ar z, 1 ≤ ar →
    r.eval ar z = bitSign (Claims (fun i => test t.1 i (z ∘ p.number)) t.2)
  have hsmall : Nat.clog 2 (Nat.card (A × Report c K)) ≤ keyspace c := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    have hp100 := p_ge_100 c
    have hdH := dH_le_p c
    have hA : Nat.card A ≤ 2 ^ (c.p ^ 400) := by
      rw [shield_eq] at ha
      exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp ha
    have hRep : Nat.card (Report c K) ≤ 2 ^ (8 * c.dH * c.p ^ 32) := by
      unfold Report rad
      rw [Nat.card_fun, Nat.card_fin, c.H_eq, ← pow_mul, ← pow_mul]
      rw [shield_eq] at hk
      apply Nat.pow_le_pow_right (by decide)
      calc c.dH * (8 * Nat.card K) = 8 * c.dH * Nat.card K := by ring
        _ ≤ 8 * c.dH * c.p ^ 32 := Nat.mul_le_mul_left _ hk
    have hexp : c.p ^ 400 + 8 * c.dH * c.p ^ 32 ≤ keyspace c := by
      unfold keyspace
      rw [shield_eq]
      have h8 : 8 * c.dH * c.p ^ 32 ≤ c.p ^ 34 := by
        have h1 : 8 * c.dH * c.p ^ 32 ≤ 8 * c.p * c.p ^ 32 := by gcongr
        have h2 : 8 * c.p * c.p ^ 32 = 8 * c.p ^ 33 := by
          rw [show c.p ^ 33 = c.p * c.p ^ 32 by rw [pow_succ, mul_comm]]; ring
        have h3 : 8 * c.p ^ 33 ≤ c.p ^ 34 := mul_p_pow_le c (by omega) (by decide)
        omega
      have h34 : c.p ^ 34 ≤ c.p ^ 400 := p_pow_le_p_pow c (by decide)
      have h500 : 2 * c.p ^ 400 ≤ c.p ^ 500 := mul_p_pow_le c (by omega) (by decide)
      omega
    rw [Nat.card_prod]
    calc Nat.card A * Nat.card (Report c K)
        ≤ 2 ^ (c.p ^ 400) * 2 ^ (8 * c.dH * c.p ^ 32) := Nat.mul_le_mul hA hRep
      _ = 2 ^ (c.p ^ 400 + 8 * c.dH * c.p ^ 32) := (pow_add _ _ _).symm
      _ ≤ 2 ^ keyspace c := Nat.pow_le_pow_right (by decide) hexp
  obtain ⟨key, le, d, hd⟩ := dedicate P (fun t =>
    scan_check t.2 _ (fun i => hf t.1 i p.number) hi hk) hsmall hn
  let w : Validator c A S K := ⟨p, full, key⟩
  refine ⟨w, le, d, fun e he a r src x u => ?_⟩
  let j := w.job a r src
  have inp : j.input x u ∘ p.number = u ∘ src := by
    funext s
    exact (p.input _ _ _ _ (show s ∈ p.live by simp [full])).trans (inner_get ..)
  have h := hd e he (a, r) j.size (j.size.val + 1) (j.input x u) (by omega)
  rw [inp] at h
  exact h

end Validator

end ValidatorSec

/-! ## 9. Unkeyed Leading-Slice Spooling (`Press/Prefix.lean`) -/

section PfxSec

variable {I : Type} [Fintype I] {d : ℕ}

/-- Range for offsets. -/
abbrev Span (I : Type) (d : ℕ) := Fin (Nat.card I * d + 1)

/-- Rank-order exclusive offsets via `Seg.offset`. -/
def spool (w : I → Fin d) : I → Span I d :=
  Seg.offset (fun i => ((), w i))

namespace spool

variable (w : I → Fin d)

lemma fits (i) : (spool w i).val + (w i).val ≤ ∑ j, (w j).val := by
  simpa [spool] using Seg.offset_end (fun i => ((), w i)) i

lemma inj {i j} {k l : ℕ} (hi : k < (w i).val) (hj : l < (w j).val)
    (e : (spool w i).val + k = (spool w j).val + l) : i = j ∧ k = l :=
  Seg.offset_inj (i := i) (j := j) (fun i => ((), w i)) rfl hi hj e

/-- Rank in leading order. -/
def rank (i : I) := ((Finite.equivFin I) i).val

/-- Predecessor (self at first). -/
def prev (i : I) : I :=
  (Finite.equivFin I).symm ⟨rank i - 1, lt_of_le_of_lt (Nat.sub_le ..) ((Finite.equivFin I) i).isLt⟩

lemma prev_rank (i : I) : rank (prev i) = rank i - 1 := by simp [rank, prev]

/-- Exclusive offset from predecessor, resetting at first (fallback on overflow). -/
def step (i : I) (last : Span I d) (wLast : Fin d) : Span I d :=
  if rank i = 0 then 0 else
    let v := last.val + wLast.val
    if h : v < Nat.card I * d + 1 then ⟨v, h⟩ else 0

lemma step_eq (i : I) :
    step i (spool w (prev i)) (w (prev i)) = spool w i := by
  unfold step
  split
  · rename_i h
    unfold rank at h
    exact Fin.ext (by simp [spool, Seg.offset, Seg.charge, h])
  · rename_i h
    have hrank : rank (prev i) + 1 = rank i := by rw [prev_rank]; omega
    unfold rank at hrank
    have he := Seg.charge_step (fun i => ((), w i)) (prev i) ()
    rw [hrank, ite_eq_left rfl] at he
    change (spool w i).val = (spool w (prev i)).val + (w (prev i)).val at he
    simp only [← he, dite_eq_left (spool w i).isLt]

lemma unique (x : I → Span I d) (e : ∀ i, x i = step i (x (prev i)) (w (prev i))) (i) :
    x i = spool w i := by
  refine (measure rank).wf.induction (C := fun j => x j = spool w j) i ?_
  intro i ih
  rw [e i, ← step_eq w i]
  by_cases h : rank i = 0
  · simp [step, h]
  · rw [ih (prev i) (show rank (prev i) < rank i by rw [prev_rank]; omega)]

lemma gates :
    Gates (spool (I := I) (d := d))
      (2 ^ shield 120 * sortCost (Nat.card I) (width Unit + Nat.clog 2 d)) := by
  have hpair : Gates (fun (w : I → Fin d) (i : I) => ((), w i)) 0 := by
    have hpi : Cost (Deck.own (I → Fin d)) (fun (w : I → Fin d) (i : I) => ((), w i))
        (tally (fun _ : I => 0)) :=
      CostAux.pi' (D := Deck.own (I → Fin d)) (fun w i => ((), w i)) (fun _ => 0)
        (fun i => CostAux.pair (CostAux.const (Deck.own (I → Fin d)) ())
          (CostAux.eval (CostAux.own (I → Fin d)) i))
    rwa [tally_zero] at hpi
  have hg := CostAux.map hpair (Seg.offset_gates (ι := I) (α := Unit) (d := d))
  exact CostAux.le hg (by omega)

end spool

end PfxSec

end Conjectures.Bsd.UpperSsFlatsBarrierV3.Press
