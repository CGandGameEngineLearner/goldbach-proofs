import Conjectures.TriangleLogSaving.Ks02.Inv
import Conjectures.TriangleLogSaving.Ks02.Data
/- Uses the scaled inverse and four relations we constructed for KB03.
   The last row of the KB03 design will not be used as a measurement. -/
namespace KSD
open Finset KAO

def U := (range 175).erase 85
def Z0 : Finset ℕ := {4,8,10,13,15,17,21,23,25,28,30,31,32,42,44,49,57,58,59,71,86,
  90,92,95,96,98,101,103,104,110,111,113,123,124,126,127,129,133,136,137,138,139,
  147,149,152,154,155,158}
def Z6 : Finset ℕ := {4,13,86,95,123,154}
def Z9 : Finset ℕ := {10,13,15,92,95,96,152,154,155}

abbrev Quad := ℤ × ℤ × ℤ × ℤ
def det3 (a b c u v w f g h : ℤ) :=
  a*(v*h-w*g) - b*(u*h-w*f) + c*(u*g-v*f)
def det (a b c d : Quad) :=
  a.1 * det3 b.2.1 b.2.2.1 b.2.2.2 c.2.1 c.2.2.1 c.2.2.2 d.2.1 d.2.2.1 d.2.2.2 -
  a.2.1 * det3 b.1 b.2.2.1 b.2.2.2 c.1 c.2.2.1 c.2.2.2 d.1 d.2.2.1 d.2.2.2 +
  a.2.2.1 * det3 b.1 b.2.1 b.2.2.2 c.1 c.2.1 c.2.2.2 d.1 d.2.1 d.2.2.2 -
  a.2.2.2 * det3 b.1 b.2.1 b.2.2.1 c.1 c.2.1 c.2.2.1 d.1 d.2.1 d.2.2.1

def col (i : ℕ) : Quad :=
  if i < 175 then ((vec i).1,(vec i).2.1,(vec i).2.2.1,(vec i).2.2.2.1)
  else if i = 175 then (2,3,5,7) else if i = 176 then (11,13,17,19)
  else if i = 177 then (23,29,31,37) else (41,43,47,53)

def minor (a b c d : ℕ) := det (col a) (col b) (col c) (col d)
def read (x i : ℕ) : ℤ :=
  if i < 175 then (vec i).2.2.2.2 + 2*adj 154 i - 2*adj x i else 0

def delta (a b c d x : ℕ) :=
  minor a b c d * read x 85 - minor 85 b c d * read x a - minor a 85 c d * read x b -
    minor a b 85 d * read x c - minor a b c 85 * read x d

def screen (a b c d : ℕ) : Prop :=
  minor a b c d ≠ 0 ∧
  ((175 ≤ d ∧ minor a b c 85 ≠ 0) ∨ (175 ≤ c ∧ minor a b 85 d ≠ 0) ∨
   (175 ≤ b ∧ minor a 85 c d ≠ 0) ∨ (175 ≤ a ∧ minor 85 b c d ≠ 0) ∨
   (∀ x ∈ Z0, delta a b c d x ≠ 0) ∨
   (∀ x ∈ Z0, delta a b c d x ≠ 0 ↔ x ∈ Z6) ∨
   (∀ x ∈ Z0, delta a b c d x ≠ 0 ↔ x ∈ Z9))
instance screenDec (a b c d : ℕ) : Decidable (screen a b c d) := by unfold screen;infer_instance
def valid (l : List ℕ) :=
  let a := l.getD 0 175
  let b := l.getD 1 176
  let c := l.getD 2 177
  let d := l.getD 3 178
  decide (a ∉ ({b,c,d,85} : Finset ℕ) ∧ b ∉ ({c,d,85} : Finset ℕ) ∧
    c ∉ ({d,85} : Finset ℕ) ∧ d ≠ 85 ∧ l.toFinset ⊆ {a,b,c,d} ∧ screen a b c d)
end KSD
