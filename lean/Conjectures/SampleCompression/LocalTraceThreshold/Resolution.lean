import Mathlib
import Conjectures.SampleCompression.LocalTraceThreshold.Bouquet

namespace PairMarks

open Finset
open scoped Classical

/-!
A clause is a bit set of literals. Even positions ask for false and odd
positions for true. A step refers to two earlier clauses by their indices
and specifies the question on which to resolve. No search is done here.
-/

def Holds (a : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ x, c.testBit (2 * x + (a x).toNat) = true

variable {a : ℕ → Bool} {c d : ℕ}

theorem Holds.top (a : ℕ → Bool) : Holds a 3 := by
  refine ⟨0, ?_⟩
  cases a 0 <;> decide

theorem Holds.orLeft (h : Holds a c) (b : ℕ) : Holds a (c ||| b) := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x,by rw [Nat.testBit_or,hx]; rfl⟩

theorem Holds.orRight (h : Holds a c) (b : ℕ) : Holds a (b ||| c) := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x,by simp only [Nat.testBit_or,hx,Bool.or_true]⟩

theorem Holds.single {x : ℕ} {b : Bool} (h : a x = b) :
    Holds a (1 <<< (2 * x + b.toNat)) :=
  ⟨x,by simp only [h, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_true]⟩

/-- Toggling a literal known to be false cannot lose a witness. -/
theorem Holds.toggle (h : Holds a c) (x : ℕ) (b : Bool) (ne : a x ≠ b) :
    Holds a (c ^^^ (1 <<< (2 * x + b.toNat))) := by
  obtain ⟨y,hy⟩ := h
  have diff : 2 * y + (a y).toNat ≠ 2 * x + b.toNat := by
    by_cases eq : y = x
    · subst y
      cases hb : a x <;> cases b <;> simp_all
    · have sm : ∀ q : Bool, q.toNat ≤ 1 := by decide
      have := sm (a y)
      have := sm b
      omega
  refine ⟨y,?_⟩
  rw [Nat.testBit_xor, hy, Nat.one_shiftLeft, Nat.testBit_two_pow]
  simp [Ne.symm diff]

def resolveAt (x c d : ℕ) : ℕ :=
  (c ^^^ (1 <<< (2*x))) ||| (d ^^^ (1 <<< (2*x+1)))

theorem Holds.resolve (x : ℕ) (left : Holds a c) (right : Holds a d) :
    Holds a (resolveAt x c d) := by
  cases h : a x
  · exact (right.toggle x true (by rw [h]; decide)).orRight _
  · exact (left.toggle x false (by rw [h]; decide)).orLeft _

abbrev JoinStep := ℕ × ℕ × ℕ

/-- Clauses are digits of fixed bit width, newest first. A missing reference
or an entry outside the available width gives a tautology. The seed 1 acts as
an end marker and is never read as a clause. -/
def digit (w D : ℕ) : ℕ := if D < (1 <<< w) then 3 else D % (1 <<< w)

def entry (w D i : ℕ) : ℕ := digit w (D >>> (w * i))

def put (w D c : ℕ) : ℕ :=
  (if c < (1 <<< w) then c else 3) + (D <<< w)

variable {w : ℕ}

theorem entry_put (hw : 3 < 2^w) (D c i : ℕ) : entry w (put w D c) (i+1) = entry w D i := by
  have small : (if c < 2^w then c else 3) < 2^w := by split <;> assumption
  have tail : put w D c >>> w = D := by
    rw [put,Nat.shiftRight_eq_div_pow,Nat.one_shiftLeft,Nat.shiftLeft_eq,
      Nat.add_mul_div_right _ _ (lt_trans (by decide : 0 < (3:ℕ)) hw),
      Nat.div_eq_of_lt small, Nat.zero_add]
  rw [entry, Nat.mul_add, Nat.mul_one, Nat.add_comm, Nat.shiftRight_add, tail]
  rfl

def Sound (a : ℕ → Bool) (w D : ℕ) := ∀ i, Holds a (entry w D i)

theorem Sound.push {D : ℕ} (s : Sound a w D) (hw : 3 < 2^w)
    (h : Holds a c) : Sound a w (put w D c) := by
  intro i
  cases i with
  | succ i => rw [entry_put hw]; exact s i
  | zero =>
    simp only [entry, Nat.mul_zero, Nat.shiftRight_zero, digit, Nat.one_shiftLeft]
    split
    · exact Holds.top a
    · rw [put,Nat.one_shiftLeft,Nat.shiftLeft_eq,Nat.add_mul_mod_self_right]
      split
      next lt => rwa [Nat.mod_eq_of_lt lt]
      next => rw [Nat.mod_eq_of_lt hw]; exact Holds.top a

theorem start_sound {D : ℕ} (hw : 3 < 2^w) (L : List ℕ) (s : Sound a w D)
    (all : ∀ t ∈ L, Holds a t) : Sound a w (L.foldl (put w) D) := by
  induction L generalizing D with
  | nil => exact s
  | cons c L ih =>
    rw [List.foldl_cons]
    exact ih (s.push hw (all _ List.mem_cons_self)) fun _ t => all _ (List.mem_cons_of_mem _ t)

def extend (w D : ℕ) (s : JoinStep) : ℕ :=
  put w D (resolveAt s.2.2 (entry w D s.1) (entry w D s.2.1))

theorem chain_holds (hw : 3 < 2^w) (L : List JoinStep) {D : ℕ} (s : Sound a w D) :
    Sound a w (L.foldl (extend w) D) := by
  induction L generalizing D with
  | nil => exact s
  | cons j L ih =>
    rw [List.foldl_cons]
    exact ih (s.push hw (Holds.resolve j.2.2 (s j.1) (s j.2.1)))

theorem check_empty {L : List JoinStep} {D : List ℕ}
    (width : 2 ≤ w) (all : ∀ t ∈ D, Holds a t)
    (em : entry w (L.foldl (extend w) (D.foldl (put w) 1)) 0 = 0) : False := by
  have hw : 3 < 2^w := lt_of_lt_of_le (by decide : 3 < (2:ℕ)^2)
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) width)
  have s : Sound a w 1 := by
    intro i
    have small : 1 >>> (w*i) < 2^w :=
      lt_of_le_of_lt (Nat.shiftRight_le _ _) (lt_trans (by decide : 1 < (3:ℕ)) hw)
    rw [entry,digit,Nat.one_shiftLeft,ite_eq_left small]
    exact Holds.top a
  have c := chain_holds hw L (start_sound hw D s all) 0
  rw [em] at c
  obtain ⟨x,hx⟩ := c
  simp at hx

end PairMarks

namespace PairMarks

private def atomIndex (t : Bool × Bool × Bool) : ℕ :=
  t.1.toNat + 2 * t.2.1.toNat + 4 * t.2.2.toNat

private def atomTrace (n : ℕ) (i j z : Fin 5) : Bool × Bool × Bool :=
  (fiveWord n i, fiveWord n j, fiveWord n z)

private def atomMask (rows : List ℕ) (i j z : Fin 5) : ℕ :=
  rows.foldr (fun n m => (1 <<< atomIndex (atomTrace n i j z)) ||| m) 0

/-- The low two bits store the ordered labels. The next eight record the
realized triples, with the first coordinate least significant. -/
def traceKey (rows : List ℕ) (v : ℕ) (i j z : Fin 5) : ℕ :=
  4 * atomMask rows i j z + (fiveWord v i).toNat + 2 * (fiveWord v j).toNat

noncomputable def answer (d : TraceRule) (tag : ℕ) : Bool :=
  d ((tag % 4).testBit 0) ((tag % 4).testBit 1)
    {t | (tag / 4).testBit (atomIndex t) = true}

private theorem atomIndex_eq :
    ∀ a b : Bool × Bool × Bool, atomIndex a = atomIndex b ↔ a = b := by
  rintro ⟨a,b,c⟩ ⟨u,v,w⟩
  revert a b c u v w
  decide

private theorem atomMask_bit (rows : List ℕ) (i j z : Fin 5) (t : Bool × Bool × Bool) :
    (atomMask rows i j z).testBit (atomIndex t) = true ↔
      ∃ n ∈ rows, atomTrace n i j z = t := by
  induction rows with
  | nil => simp [atomMask]
  | cons n rows ih =>
    change ((1 <<< atomIndex (atomTrace n i j z)) ||| atomMask rows i j z).testBit
      (atomIndex t) = true ↔ _
    rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, atomIndex_eq, ih]
    simp

private theorem atomMask_views (rows : List ℕ) (i j z : Fin 5) :
    {t | (atomMask rows i j z).testBit (atomIndex t) = true} =
      Views (fiveClass rows) i j z := by
  apply Set.ext
  intro t
  rw [Set.mem_ofPred_eq, atomMask_bit]
  constructor
  · rintro ⟨n,hn,ht⟩
    exact ⟨fiveWord n,⟨n,hn,rfl⟩,ht⟩
  · rintro ⟨_,⟨n,hn,rfl⟩,ht⟩
    exact ⟨n,hn,ht⟩

private theorem answer_pack (d : TraceRule) (m : ℕ) (a b : Bool) :
    answer d (4 * m + a.toNat + 2 * b.toNat) =
      d a b {t | m.testBit (atomIndex t) = true} := by
  have low : a.toNat + 2 * b.toNat < 4 := by cases a <;> cases b <;> decide
  have rem : (4 * m + a.toNat + 2 * b.toNat) % 4 = a.toNat + 2 * b.toNat := by omega
  have quot : (4 * m + a.toNat + 2 * b.toNat) / 4 = m := by omega
  rw [answer, rem, quot]
  cases a <;> cases b <;> rfl

theorem traceKey_answer (d : TraceRule) (rows : List ℕ) (v : ℕ) (i j z : Fin 5) :
    answer d (traceKey rows v i j z) =
      d (fiveWord v i) (fiveWord v j) (Views (fiveClass rows) i j z) := by
  rw [traceKey, answer_pack, atomMask_views]

end PairMarks

namespace PairMarks

open Finset
open scoped Classical

/-- A block records five-column words, a center, one observed word, and a
list of checks on that word. Each check uses ten decimal digits, one per
unordered pair in lexicographic order starting at the units digit. Digit
z (or z+5 after swapping the first two columns) asks for the prediction
at z. Reading an endpoint contributes a tautology. -/
structure Block where
  rows : List ℕ
  center : ℕ
  sample : ℕ
  choices : List ℕ

def Block.ok (p : Block) : Bool :=
  fiveCheck p.rows p.center && p.rows.contains p.sample

private def slots : List (Fin 5 × Fin 5 × ℕ) :=
  [(0,1,0),(0,2,1),(0,3,2),(0,4,3),(1,2,4),(1,3,5),(1,4,6),(2,3,7),(2,4,8),(3,4,9)]

def Block.bit (p : Block) (i j : Fin 5) (digit : ℕ) : ℕ :=
  let z : Fin 5 := ⟨digit % 5, Nat.mod_lt _ (by decide)⟩
  if z = i ∨ z = j then 3 else
    let tag := if digit < 5 then traceKey p.rows p.sample i j z
      else traceKey p.rows p.sample j i z
    1 <<< (2 * tag + (fiveWord p.sample z).toNat)

def Block.clause (p : Block) (n : ℕ) : ℕ :=
  slots.foldr (fun t c => p.bit t.1 t.2.1 (n / 10^t.2.2 % 10) ||| c) 0

def Block.realized (p : Block) (d : TraceRule) : Prop :=
  ∃ i j : Fin 5, i ≠ j ∧ ∀ k, k ≠ i → k ≠ j →
    d (fiveWord p.sample i) (fiveWord p.sample j) (Views (fiveClass p.rows) i j k) =
      fiveWord p.sample k

variable {p : Block} {d : TraceRule}

private def Responds (d : TraceRule) (p : Block) (i j : Fin 5) : Prop :=
  ∀ k, k ≠ i → k ≠ j →
    d (fiveWord p.sample i) (fiveWord p.sample j) (Views (fiveClass p.rows) i j k) =
      fiveWord p.sample k

private theorem Responds.swap {i j : Fin 5} (fits : Responds d p i j) (sym : Anonymous d) :
    Responds d p j i := by
  intro k kj ki
  rw [sym, views_swap]
  exact fits k ki kj

private theorem bit_holds (sym : Anonymous d) {i j : Fin 5} (good : Responds d p i j)
    (digit : ℕ) : Holds (answer d) (p.bit i j digit) := by
  unfold Block.bit
  dsimp only
  split
  · exact Holds.top _
  next h =>
    apply Holds.single
    push Not at h
    split
    · rw [traceKey_answer]
      exact good _ h.1 h.2
    · rw [traceKey_answer]
      exact good.swap sym _ h.2 h.1

private theorem holds_fold {α : Type} {a : ℕ → Bool} (f : α → ℕ) (L : List α) {x : α}
    (mem : x ∈ L) (h : Holds a (f x)) :
    Holds a (L.foldr (fun w c => f w ||| c) 0) := by
  induction L with
  | nil => simp at mem
  | cons y L ih =>
    rcases List.mem_cons.mp mem with eq | s
    · subst x
      exact h.orLeft _
    · exact (ih s).orRight _

theorem Block.realized.holds (sym : Anonymous d) (good : p.realized d) (n : ℕ) :
    Holds (answer d) (p.clause n) := by
  have covers : ∀ i j : Fin 5, i < j → ∃ t ∈ slots, t.1 = i ∧ t.2.1 = j := by decide
  obtain ⟨i,j,ne,hit⟩ := good
  have sorted {i j : Fin 5} (lt : i < j) (r : Responds d p i j) :
      Holds (answer d) (p.clause n) := by
    obtain ⟨t, ht, rfl, rfl⟩ := covers i j lt
    exact holds_fold (fun t : Fin 5 × Fin 5 × ℕ => p.bit t.1 t.2.1 (n / 10^t.2.2 % 10))
      slots ht (bit_holds sym r _)
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact sorted lt hit
  · exact sorted gt (Responds.swap (p := p) (i := i) (j := j) hit sym)

end PairMarks

namespace PairMarks

open Finset
open scoped Classical

def tests (B : List Block) : List ℕ :=
  B.flatMap fun p => p.choices.map p.clause

def FiveBarrier : Prop :=
  ∃ (X : Type) (_ : Finite X) (H : Set (X → Bool)) (c : X → Bool), c ∈ H ∧
    GoodAt H c ∧ NoFive H ∧ ∀ d, Anonymous d → ¬ FitsOffFive d H

theorem blocks_barrier (B : List Block)
    (checked : B.all Block.ok = true)
    (inconsistent : ∀ a, (∀ t ∈ tests B, Holds a t) → False) : FiveBarrier := by
  let I := {p : Block // p ∈ B}
  have : Finite I := (List.finite_toSet B).to_subtype
  let H : I → Set (Fin 5 → Bool) := fun i => fiveClass i.val.rows
  let c : I → Fin 5 → Bool := fun i => fiveWord i.val.center
  have sound (i : I) : c i ∈ H i ∧ GoodAt (H i) (c i) ∧ NoFive (H i) ∧
      fiveWord i.val.sample ∈ H i := by
    have ok := List.all_eq_true.mp checked _ i.property
    simp only [Block.ok, Bool.and_eq_true, List.contains_iff_mem] at ok
    obtain ⟨r,g,s⟩ := fiveCheck_sound ok.1
    exact ⟨r,g,s,_,ok.2,rfl⟩
  have center : ∀ i, c i ∈ H i := fun i => (sound i).1
  let Y : I → Type := fun _ => Fin 5
  refine ⟨Sigma Y, inferInstance, bouquet H c, bouquetCenter c, bouquet_center_mem,
    bouquet_good (fun i => (sound i).2.1),
    bouquet_noFive center (fun i => (sound i).2.2.1), ?_⟩
  intro d sym fits
  apply inconsistent (answer d)
  intro t ht
  simp only [tests, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨p, hp, n, hn, rfl⟩ := ht
  apply Block.realized.holds sym
  let i : I := ⟨p,hp⟩
  have fit : FitsOffFive d (H i) := bouquet_fitsFive (Y := Y) center fits i
  obtain ⟨a,_,b,_,ne,eq⟩ := fit _ (sound i).2.2.2 univ (by simp)
  exact ⟨a,b,ne,fun k => eq k (mem_univ k)⟩

end PairMarks
