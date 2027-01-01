import Mathlib

/-! Shared lemmas and checking primitives from the author's proof of
L-oeis-kimberling-third-gap-density. This excerpt omits the previous
frequency argument and uses a separate namespace so the two results
can be imported together. -/

namespace MatchedGaps

/-! Clark Kimberling's system of three complementary sequences, OEIS
A299634, A299635 and A299636. The initial index is zero throughout. -/

namespace Kimberling

def Used (a b c : ℕ → ℕ) (n x : ℕ) :=
  ∃ i ≤ n, x = a i ∨ x = b i ∨ x = c i

structure Triple (a b c : ℕ → ℕ) : Prop where
  ha : a 0 = 1
  hb : b 0 = 2
  hc : c 0 = 3
  first (n : ℕ) : IsLeast {k | 2*b n ≤ k ∧ ¬ Used a b c n k} (a (n+1))
  second (n : ℕ) :
    IsLeast {k | 1 ≤ k ∧ ¬ Used a b c n k ∧ k ≠ a (n+1)} (b (n+1))
  third (n : ℕ) : c (n+1) = a (n+1) + b (n+1)

namespace Triple
variable {a b c : ℕ → ℕ} (S : Triple a b c)
include S

theorem full (n x : ℕ) (hx : 0 < x) (h : x ≤ b n) : Used a b c n x := by
  cases n with
  | zero =>
    rw [S.hb] at h
    exact ⟨0,le_rfl,by rw [S.ha,S.hb]; omega⟩
  | succ n =>
    by_cases hn : Used a b c n x
    · obtain ⟨i,hi,r⟩ := hn
      exact ⟨i,by omega,r⟩
    refine ⟨n+1,le_rfl,?_⟩
    by_cases he : x = a (n+1)
    · exact Or.inl he
    exact Or.inr (Or.inl (le_antisymm h ((S.second n).2 ⟨hx,hn,he⟩)))

theorem riseB : StrictMono b := by
  refine strictMono_nat_of_lt_succ fun n => lt_of_not_ge fun h => ?_
  exact (S.second n).1.2.1 (S.full n _ (S.second n).1.1 h)

theorem bmin (n : ℕ) : 2 + n ≤ b n := by
  induction n with
  | zero => simp [S.hb]
  | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (S.riseB n.lt_succ_self))

theorem riseA : StrictMono a := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have hp : 2*b n ≤ a (n+1) ∧ ¬Used a b c n (a (n+1)) := (S.first n).1
  cases n with
  | zero => have := S.bmin 0; rw [S.ha]; have := hp.1; omega
  | succ n =>
    have hu : ¬ Used a b c n (a (n+1+1)) := by
      rintro ⟨i,hi,h⟩
      exact hp.2 ⟨i,by omega,h⟩
    have hw := (S.first n).2 ⟨le_trans (Nat.mul_le_mul_left 2 (S.riseB n.lt_succ_self).le) hp.1, hu⟩
    rcases hw.eq_or_lt with e|e
    · exact (hp.2 ⟨n+1,le_rfl,Or.inl e.symm⟩).elim
    · exact e

theorem total (n : ℕ) : c n = a n + b n := by
  cases n with
  | zero => rw [S.ha,S.hb,S.hc]
  | succ n => exact S.third n

theorem cgap {i j : ℕ} (h : i < j) : c i + 2 ≤ c j := by
  rw [S.total,S.total]
  have := S.riseA h
  have := S.riseB h
  omega

theorem riseC : StrictMono c := fun _ _ h =>
  lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) (S.cgap h)

theorem ap (i : ℕ) : 0 < a i := lt_of_lt_of_le (by rw [S.ha]; decide) (S.riseA.monotone (Nat.zero_le i))

theorem ab : ∀ i j, a i ≠ b j := by
  intro i j he
  rcases lt_or_ge j i with h|h
  · cases i with
    | zero => omega
    | succ k => exact (S.first k).1.2 ⟨j,by omega,Or.inr (Or.inl he)⟩
  · cases j with
    | zero => have : i = 0 := by omega
              rw [this,S.ha,S.hb] at he; omega
    | succ k =>
      rcases h.eq_or_lt with rfl|hi
      · exact (S.second k).1.2.2 he.symm
      · exact (S.second k).1.2.1 ⟨i,by omega,Or.inl he.symm⟩

theorem ac : ∀ i j, a i ≠ c j := by
  intro i j he
  rcases le_or_gt i j with h|h
  · have := S.riseA.monotone h
    have := S.bmin j
    rw [S.total] at he
    omega
  cases i with
  | zero => omega
  | succ k => exact (S.first k).1.2 ⟨j,by omega,Or.inr (Or.inr he)⟩

theorem bc : ∀ i j, b i ≠ c j := by
  intro i j he
  rcases le_or_gt i j with h|h
  · have := S.riseB.monotone h
    have := S.ap j
    rw [S.total] at he
    omega
  cases i with
  | zero => omega
  | succ k => exact (S.second k).1.2.1 ⟨j,by omega,Or.inr (Or.inr he)⟩

/-- At most one obstruction at and just after twice the previous mex. -/
theorem under (n : ℕ) : a n < 2*b n ∧ a (n+1) ≤ 2*b n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have low : a n < 2*b n := by
      cases n with
      | zero => rw [S.ha,S.hb]; omega
      | succ i =>
        have := (ih i i.lt_succ_self).2
        have hh : b i < b (i+1) := S.riseB i.lt_succ_self
        change a (i+1) < 2 * b (i+1)
        omega
    refine ⟨low, ?_⟩
    by_contra! h
    have forced (x : ℕ) (hl : 2*b n ≤ x) (hu : x ≤ 2*b n + 1) :
        ∃ i, x = c i := by
      have hx : Used a b c n x := by
        by_contra hh
        have := (S.first n).2 ⟨hl,hh⟩
        omega
      obtain ⟨i,hi,r⟩ := hx
      have := S.riseA.monotone hi
      have := S.riseB.monotone hi
      have := S.bmin n
      exact ⟨i, by omega⟩
    obtain ⟨i,hi⟩ := forced _ le_rfl (by omega)
    obtain ⟨j,hj⟩ := forced _ (by omega) le_rfl
    rcases lt_or_ge i j with e|e
    · have := S.cgap e; omega
    · have := S.riseC.monotone e; omega

theorem delay (n : ℕ) (h : 2*b n < a (n+1)) : Used a b c n (2*b n) := by
  by_contra hn
  exact h.not_ge ((S.first n).2 ⟨le_rfl,hn⟩)

theorem below (n : ℕ) : c n < 3*b n := by
  rw [S.total]
  have := (S.under n).1
  omega

theorem above (n : ℕ) : 3*b n < c (n+1) := by
  rw [S.total]
  have h₁ : 2*b n ≤ a (n+1) := (S.first n).1.1
  have h₂ : b n < b (n+1) := S.riseB n.lt_succ_self
  omega

end Triple
end Kimberling

/-! Local incidence rules for the three complementary sequences. -/

namespace Kimberling

def InSeq (s : ℕ → ℕ) (t : ℕ) : Prop := ∃ i, s i = t

def Close (c : ℕ → ℕ) (t : ℕ) := InSeq c t ∧ InSeq c (t+2)

namespace Triple
variable {a b c : ℕ → ℕ} (S : Triple a b c)
include S

theorem no_bc (t : ℕ) (h : InSeq b t) : ¬ InSeq c t := by
  obtain ⟨i,hi⟩ := h
  rintro ⟨j,hj⟩
  exact S.bc _ _ (hi.trans hj.symm)

theorem apart {x y : ℕ} (hx : InSeq c x) (hy : InSeq c y) (h : x < y) : x + 2 ≤ y := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact S.cgap (S.riseC.lt_iff_lt.mp h)

theorem missed (x : ℕ) (hx : 2 ≤ x) (h : ¬ InSeq b x) (g : ¬ InSeq c x) :
    ∃ i, a (i+1) = x := by
  obtain ⟨i,_,hi⟩ := S.full x x (by omega) (by have := S.bmin x; omega)
  rcases hi with he|he|he
  · cases i with
    | zero => rw [S.ha] at he; omega
    | succ k => exact ⟨k,he.symm⟩
  · exact (h ⟨_,he.symm⟩).elim
  · exact (g ⟨_,he.symm⟩).elim

theorem skip (i : ℕ) : InSeq c (2*b i) ↔ a (i+1) = 2*b i + 1 := by
  have h₁ : 2*b i ≤ a (i+1) := (S.first i).1.1
  have h₂ := (S.under i).2
  constructor
  · rintro ⟨j,hj⟩
    have := S.ac (i+1) j
    omega
  · intro ha
    obtain ⟨j,hj,e⟩ := S.delay i (by omega)
    have := S.riseA.monotone hj
    have := S.riseB.monotone hj
    have := (S.under i).1
    have := S.bmin i
    exact ⟨j,by omega⟩

theorem even_b (x : ℕ) (hx : 1 ≤ x) :
    InSeq b (2*x) ↔ ¬ InSeq b x ∧ ¬ InSeq c (2*x) := by
  constructor
  · intro h
    have hc := S.no_bc _ h
    refine ⟨?_,hc⟩
    obtain ⟨j,hj⟩ := h
    rintro ⟨i,hi⟩
    have he := (S.skip i).not.mp (by rwa [hi])
    have h₁ : 2*b i ≤ a (i+1) := (S.first i).1.1
    have h₂ := (S.under i).2
    have := S.ab (i+1) j
    omega
  · rintro ⟨h,g⟩
    by_contra hh
    obtain ⟨i,hi⟩ := S.missed _ (by omega) hh g
    have h₁ : 2*b i ≤ a (i+1) := (S.first i).1.1
    have h₂ := (S.under i).2
    exact h ⟨i,by omega⟩

theorem odd_b (x : ℕ) (hx : 1 ≤ x) :
    InSeq b (2*x+1) ↔ ¬ InSeq c (2*x+1) ∧ ¬(InSeq b x ∧ InSeq c (2*x)) := by
  constructor
  · intro h
    refine ⟨S.no_bc _ h, ?_⟩
    obtain ⟨j,hj⟩ := h
    rintro ⟨⟨i,hi⟩,hc⟩
    have he := (S.skip i).mp (by rwa [hi])
    exact S.ab (i+1) j (by omega)
  · rintro ⟨g,h⟩
    by_contra hh
    obtain ⟨i,hi⟩ := S.missed _ (by omega) hh g
    have h₁ : 2*b i ≤ a (i+1) := (S.first i).1.1
    have h₂ := (S.under i).2
    have he : b i = x := by omega
    refine h ⟨⟨i,he⟩,?_⟩
    rw [← he,S.skip]
    omega

end Triple
end Kimberling

namespace Kimberling
namespace Triple

variable {a b c : ℕ → ℕ} (S : Triple a b c)
include S

theorem follows {i u : ℕ} (h : b i = u) (j : ℕ) (hj : 0 < j) (h' : InSeq b (u+j)) :
    b (i+1) ≤ u+j := by
  obtain ⟨k,hk⟩ := h'
  have he : i < k := S.riseB.lt_iff_lt.mp (by omega)
  exact (S.riseB.monotone he).trans hk.le

theorem place {i u d e : ℕ} (hu : b i = u) (hd : b (i+1) = u+d)
    (he : e ≤ 1) (hf : InSeq c (2*u) ↔ e = 1) :
    c (i+1) = 3*u+d+e := by
  rw [S.total]
  have hs := S.skip i
  rw [hu,hf] at hs
  have h₁ : 2*b i ≤ a (i+1) := (S.first i).1.1
  have h₂ := (S.under i).2
  omega

theorem unique {i u d e w : ℕ} (hu : b i = u) (hd : b (i+1) = u+d)
    (he : e ≤ 1) (hf : InSeq c (2*u) ↔ e = 1)
    (lo : 0 < w) (hi : w ≤ 3*d) :
    InSeq c (3*u+w) ↔ d+e = w := by
  have hs := S.place hu hd he hf
  constructor
  · rintro ⟨j,hj⟩
    have hl : i < j := S.riseC.lt_iff_lt.mp (by have := S.below i; omega)
    have hr : j < i+1+1 := S.riseC.lt_iff_lt.mp (by have := S.above (i+1); omega)
    rw [show j = i+1 by omega] at hj
    omega
  · intro h
    exact ⟨i+1,by omega⟩

end Triple
end Kimberling

/-! A small language for local clauses. The origin is u, and w is the
offset of the inspected c value from 3u. -/

namespace Kimberling
namespace Patterns

inductive Signal
  | b (j : ℕ)
  | c (j : ℕ)
  | db (j : ℕ)
  | dc (j : ℕ)
  | child

abbrev Row := List (Signal × Bool)
open Signal

def read (p q : ℕ → ℕ) (u w : ℕ) : Signal → Prop
  | .b i => InSeq p (u+i)
  | .c i => InSeq q (u+i)
  | .db i => InSeq p (2*u+i)
  | .dc i => InSeq q (2*u+i)
  | .child => InSeq q (3*u+w)

def Fits (f : Signal → Prop) (s : Row) :=
  ∃ l ∈ s, if l.2 then f l.1 else ¬ f l.1

theorem cons {f : Signal → Prop} {l : Signal} {p : Bool} {s : Row} :
    Fits f ((l,p)::s) ↔ (if p then f l else ¬ f l) ∨ Fits f s := by
  simp [Fits, or_and_right, exists_or]

theorem nil {f : Signal → Prop} : ¬Fits f [] := by simp [Fits]

def interval (a t : ℕ) : Row := (List.range' a t).map (fun i => (.b i,true))

theorem fits_interval (f : Signal → Prop) (a t : ℕ) :
    Fits f (interval a t) ↔ ∃ i, a ≤ i ∧ i < a+t ∧ f (.b i) := by
  simp [Fits, interval, List.mem_range']
  constructor
  · rintro ⟨m,hm,h⟩
    exact ⟨a+m,by omega,by omega,h⟩
  · rintro ⟨i,hi,hj,h⟩
    exact ⟨i-a,by omega,by rwa [Nat.add_sub_of_le hi]⟩

def localRow (z : ℕ) : Row :=
  match z with
  | 0 => [(.b 0,false),(.c 0,false)]
  | 1 => interval 0 6
  | 2 => [(.c 0,false),(.c 1,false)]
  | 3 => [(.c 0,false),(.c 2,false)]
  | 4 => [(.db 0,false),(.b 0,false)]
  | 5 => [(.b 0,true),(.dc 0,true),(.db 0,true)]
  | 6 => [(.db 1,false),(.b 0,false),(.dc 0,false)]
  | 7 => [(.db 1,true),(.dc 1,true),(.b 0,true)]
  | 8 => [(.db 1,true),(.dc 1,true),(.dc 0,true)]
  | _ => [(.b 0,false),(.b 1,false),(.b 2,false),(.dc 0,false)]

/-- The c term is generated by the last b at or before u+k, which
in these clauses is u. The sign at the double fixes the delay bit. -/
def orderRow (z k w e m : ℕ) : Row :=
  let d := w-e
  (.b 0,false) :: (.dc 0, decide (e=0)) ::
  match z with
  | 14 => (.child,false) :: interval 1 k
  | 15 => (.child,false) :: (.b d,true) :: interval 1 k
  | 16 => (.child,false) :: (.b m,false) :: interval 1 k
  | _ => (.child,true) :: (.b d,false) :: interval 1 (d-1)

end Patterns
end Kimberling

/-! Resolution of propositional clauses by natural-number masks.
The positive and negative masks are disjunctions. A clash between the
negative mask on the left and the positive mask on the right is removed
only when it is unique. The guards make every instruction sound. -/

namespace Deduced

structure Clause where
  pos : ℕ
  neg : ℕ

namespace Clause

def Holds (v : ℕ → Prop) (a : Clause) : Prop :=
  (∃ i, a.pos.testBit i = true ∧ v i) ∨ ∃ i, a.neg.testBit i = true ∧ ¬ v i

def cut (a b : Clause) : Clause :=
  let u := a.neg &&& b.pos
  if u &&& (u-1) == 0 then
    ⟨a.pos ||| (b.pos ^^^ u), b.neg ||| (a.neg ^^^ u)⟩
  else a

variable {v : ℕ → Prop} {a b : Clause}

theorem Holds.cut (ha : Holds v a) (hb : Holds v b) : Holds v (a.cut b) := by
  let u := a.neg &&& b.pos
  change Holds v (if u &&& (u-1) == 0 then
      ⟨a.pos ||| (b.pos ^^^ u), b.neg ||| (a.neg ^^^ u)⟩ else a)
  split
  · rename_i hu
    rw [beq_iff_eq] at hu
    rcases ha with ⟨i,hi,h⟩|⟨i,hi,h⟩
    · exact Or.inl ⟨i, by simp [hi], h⟩
    rcases hb with ⟨j,hj,k⟩|⟨j,hj,k⟩
    · by_cases hi' : u.testBit i = true
      · by_cases hj' : u.testBit j = true
        · have hn : u ≠ 0 := fun hz => by simp [hz] at hi'
          obtain ⟨d,hd⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hn).mp hu
          rw [hd,Nat.testBit_two_pow,decide_eq_true_eq] at hi' hj'
          exact (h (hi'.symm.trans hj' ▸ k)).elim
        exact Or.inl ⟨j, by simp [hj,hj'], k⟩
      exact Or.inr ⟨i, by simp [hi,hi'], h⟩
    exact Or.inr ⟨j, by simp [hj], k⟩
  · exact ha

theorem empty : ¬ Holds v ⟨0,0⟩ := by simp [Holds]

def single (x : ℕ) (p : Bool) : Clause :=
  if p then ⟨1 <<< x,0⟩ else ⟨0,1 <<< x⟩

def union (a b : Clause) : Clause := ⟨a.pos ||| b.pos, a.neg ||| b.neg⟩

theorem holds_single {x : ℕ} {p : Bool} :
    Holds v (single x p) ↔ if p then v x else ¬v x := by
  cases p <;> simp [single,Holds,Nat.shiftLeft_eq,Nat.testBit_two_pow]

theorem holds_union : Holds v (a.union b) ↔ Holds v a ∨ Holds v b := by
  simp only [Holds,union,Nat.testBit_or,Bool.or_eq_true]
  grind

end Clause

end Deduced

namespace Deduced

abbrev Table := ℕ → Clause
def Valid (v : ℕ → Prop) (f : Table) : Prop := ∀ j, (f j).Holds v

def Covered (v : ℕ → Prop) (r : Table) (n : ℕ) := ∀ j < n, (r j).Holds v

def same (a b : Clause) := a.pos == b.pos && a.neg == b.neg

def checkAll (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | j+1 => f j && checkAll f j

theorem checked {f : ℕ → Bool} {n : ℕ} (h : checkAll f n = true) :
    ∀ j < n, f j = true := by
  induction n with
  | zero => intros; omega
  | succ i ih =>
    rw [checkAll,Bool.and_eq_true] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hl|rfl
    · exact ih h.2 j hl
    · exact h.1

theorem first {v : ℕ → Prop} {r : Table} : Covered v r 0 := by
  intro j hj
  omega

theorem impossible {v : ℕ → Prop} {r : Table} {n : ℕ}
    (h : Covered v r n) (i : ℕ) (hi : i < n) (hh : same (r i) ⟨0,0⟩ = true) : False := by
  have he : r i = ⟨0,0⟩ := by
    cases h₁ : r i
    rw [h₁,same,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at hh
    exact congrArg₂ Clause.mk hh.1 hh.2
  have hs := h i hi
  rw [he] at hs
  exact Clause.empty hs

end Deduced

namespace Kimberling
namespace Patterns
open Deduced

/-- Coordinate labels represent affine functions on the integer parameter n. -/
abbrev Spot := ℕ × ℕ

def coord (n : ℕ) (s : Spot) := s.1*n+s.2
def scale (s : Spot) (d r : ℕ) : Spot := (d*s.1,d*s.2+r)

theorem scaled (s : Spot) (d r n : ℕ) :
    coord n (scale s d r) = d * coord n s + r := by
  simp only [coord,scale]
  ring

def val (b c : ℕ → ℕ) (n : ℕ) (pts : ℕ → Spot) (i : ℕ) : Prop :=
  InSeq (if i % 2 = 0 then b else c) (coord n (pts (i/2)))

def always : Clause := ⟨1,1⟩

theorem holds_always {v : ℕ → Prop} : always.Holds v := by
  by_cases h : v 0
  · exact Or.inl ⟨0,by decide,h⟩
  exact Or.inr ⟨0,by decide,h⟩

/-- Mislabelled inputs can only yield a tautology. -/
def sign (pts : ℕ → Spot) (x : ℕ) (s : Spot) (red yes : Bool) : Clause :=
  if pts x == s then Clause.single (2*x+red.toNat) yes else always

theorem sign_sound {b c : ℕ → ℕ} {n : ℕ} {pts : ℕ → Spot} {x : ℕ} {s : Spot}
    {red yes : Bool}
    (h : if yes then InSeq (if red then c else b) (coord n s)
      else ¬ InSeq (if red then c else b) (coord n s)) :
    (sign pts x s red yes).Holds (val b c n pts) := by
  unfold sign
  split
  · rename_i he
    rw [beq_iff_eq] at he
    rw [Clause.holds_single,val]
    have hp : (2*x+red.toNat)/2 = x := by cases red <;> simp; omega
    rw [hp,he]
    cases red <;> simpa [Nat.add_mod,Nat.mul_mod] using h
  · exact holds_always

structure Gate where
  here : ℕ
  double : ℕ
  third : ℕ
  z : ℕ
  k : ℕ
  w : ℕ
  e : ℕ
  m : ℕ

def Gate.emit (g : Gate) (pts : ℕ → Spot) (s : Signal) (t : Bool) : Clause :=
  let p := pts g.here
  match s with
  | .b i => sign pts (g.here+i) (scale p 1 i) false t
  | .c i => sign pts (g.here+i) (scale p 1 i) true t
  | .db i => sign pts (g.double+i) (scale p 2 i) false t
  | .dc i => sign pts (g.double+i) (scale p 2 i) true t
  | .child => sign pts g.third (scale p 3 g.w) true t

theorem Gate.emit_sound {b c : ℕ → ℕ} {n : ℕ} {pts : ℕ → Spot} {g : Gate} {s : Signal}
    {t : Bool} (h : if t then Patterns.read b c (coord n (pts g.here)) g.w s
                 else ¬ Patterns.read b c (coord n (pts g.here)) g.w s) :
    (g.emit pts s t).Holds (val b c n pts) := by
  cases s <;> unfold Gate.emit <;> apply sign_sound <;>
    simpa only [Patterns.read,scaled,one_mul,Bool.false_eq_true,ite_false,ite_true] using h

def Gate.sum (g : Gate) (pts : ℕ → Spot) : Row → Clause
  | [] => ⟨0,0⟩
  | (s,t)::l => (g.emit pts s t).union (g.sum pts l)

theorem Gate.sum_sound {b c : ℕ → ℕ} {n : ℕ} {pts : ℕ → Spot} {g : Gate}
    {r : Row} (h : Fits (Patterns.read b c (coord n (pts g.here)) g.w) r) :
    (g.sum pts r).Holds (val b c n pts) := by
  induction r with
  | nil => exact (nil h).elim
  | cons l r ih =>
    rcases l with ⟨s,t⟩
    rw [sum,Clause.holds_union]
    exact (cons.mp h).imp Gate.emit_sound ih

end Patterns
end Kimberling

namespace Kimberling.Patterns


/-- The certificate only needs a finite family of increasing affine
functions. The family is fixed independently of the sequences. -/
def usable (p : Spot) : Prop := 1 ≤ p.1 ∧ 4 ≤ p.2

instance decUsable (p : Spot) : Decidable (usable p) := by unfold usable; infer_instance

end Kimberling.Patterns

namespace Deduced

def field (a shift mask : ℕ) : ℕ := (a >>> shift) &&& mask

def page (data : ℕ → ℕ) (bits i : ℕ) : ℕ :=
  field (data (i >>> 7)) ((i &&& 127)*bits) ((1 <<< bits)-1)

end Deduced

namespace Kimberling.Patterns
open Deduced

def location (areas : ℕ → ℕ) (i : ℕ) : Spot :=
  let x := page areas 64 i
  (x >>> 32, x &&& 4294967295)

end Kimberling.Patterns

namespace Kimberling
open Finset Patterns

/-- If finitely many strictly increasing affine maps send each input
to a marked sequence value under at least one of the maps, the marked
indices have positive lower density. -/
theorem affine_count {I : Type*} [Fintype I] [Nonempty I] (F : I → Spot)
    (hF : ∀ t, 1 ≤ (F t).1) (c : ℕ → ℕ) (hc : ∀ i, i < c i)
    (p : ℕ → Prop) [DecidablePred p]
    (hit : ∀ x, ∃ t i, c i = coord x (F t) ∧ p i) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ n, n ≤ ((range (K*n)).filter p).card := by
  classical
  choose t i hi hp using hit
  let L := ∑ t, ((F t).1 + (F t).2)
  let M := Fintype.card I
  have hM : 0 < M := Fintype.card_pos
  refine ⟨L*M+1,by omega,?_⟩
  intro n
  let hits := (range ((L*M+1)*n)).filter p
  have himage : Set.MapsTo (fun x => (t x,i x)) (range (M*n) : Finset ℕ)
      (univ ×ˢ hits : Finset (I × ℕ)) := by
    intro x hx
    have hx' : x < M*n := mem_range.mp hx
    have hs : (F (t x)).1 + (F (t x)).2 ≤ L :=
      single_le_sum (f:=fun u => (F u).1+(F u).2)
        (fun _ _ => Nat.zero_le _) (mem_univ (t x))
    have hb : i x < (L*M+1)*n := by
      calc
        i x < c (i x) := hc _
        _ = (F (t x)).1*x+(F (t x)).2 := hi x
        _ ≤ ((F (t x)).1+(F (t x)).2)*(M*n) := by
          rw [add_mul]
          exact add_le_add (Nat.mul_le_mul_left _ hx'.le)
            (Nat.le_mul_of_pos_right _ (by omega))
        _ ≤ L*(M*n) := Nat.mul_le_mul_right _ hs
        _ ≤ (L*M+1)*n := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_range.mpr hb,hp x⟩⟩
  have hinj : Function.Injective (fun x => (t x,i x)) := by
    intro x y h
    obtain ⟨ht,hj⟩ := Prod.mk.inj h
    have he := hi x
    rw [ht,hj,hi,coord,coord] at he
    exact Nat.eq_of_mul_eq_mul_left (hF _) (Nat.add_right_cancel he.symm)
  have hh := card_le_card_of_injOn _ himage hinj.injOn
  rw [card_range, card_product, card_univ] at hh
  exact Nat.le_of_mul_le_mul_left hh hM

end Kimberling

end MatchedGaps
