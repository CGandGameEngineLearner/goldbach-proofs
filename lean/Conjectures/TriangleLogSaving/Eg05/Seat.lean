import Conjectures.TriangleLogSaving.Eg05.DoubleGate

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05

inductive Seat
| pq
| ps
| rq
| rs
deriving DecidableEq

namespace Seat
variable {R : Type}

def atEdge : Fin 4 → Seat
  | 0 => pq
  | 1 => ps
  | 2 => rq
  | 3 => rs

def turn (o : Seat) (x : Oct R) : Oct R :=
  match o with
  | pq => x
  | ps => x.col
  | rq => x.row
  | rs => x.row.col

def order (o : Seat) (x : Oct R) : Oct R :=
  match o with
  | pq => x
  | ps => ⟨x.a,x.b,x.c,x.d,x.e,x.h,x.g,x.f⟩
  | rq => ⟨x.a,x.b,x.g,x.d,x.e,x.f,x.c,x.h⟩
  | rs => ⟨x.a,x.b,x.g,x.d,x.e,x.h,x.c,x.f⟩

lemma turn_turn (o : Seat) (x : Oct R) : o.turn (o.turn x) = x := by cases o <;> rfl
lemma order_order (o : Seat) (x : Oct R) : o.order (o.order x) = x := by cases o <;> rfl
lemma order_map {T : Type} (o : Seat) (x : Oct R) (f : R → T) :
    o.order (x.map f) = (o.order x).map f := by cases o <;> rfl
lemma turn_map {T : Type} (o : Seat) (x : Oct R) (f : R → T) :
    o.turn (x.map f) = (o.turn x).map f := by cases o <;> rfl
lemma turn_mem (o : Seat) (U : Box) (x : Seed) :
    o.turn x ∈ (o.turn U).points ↔ x ∈ U.points := by
  cases o
  · exact Iff.rfl
  · exact Oct.col_mem
  · exact Oct.row_mem
  · exact Oct.col_mem.trans Oct.row_mem
lemma order_mem (o : Seat) (U : Box) (x : Seed) :
    o.order x ∈ (o.order U).points ↔ x ∈ U.points := by
  refine Oct.mem_points.trans (Iff.trans ?_ Oct.mem_points.symm)
  cases o <;> simp only [order] <;> tauto

def reorder (o : Seat) (p : Piece) := twig (o.order (plant ((0,0),p)))
lemma redo (o : Seat) (a : Core) (p : Piece) :
    plant (a,o.reorder p) = o.order (plant (a,p)) := by cases o <;> rfl
lemma reorder_reorder (o : Seat) (p : Piece) : o.reorder (o.reorder p) = p := by cases o <;> rfl
lemma reorder_mem (o : Seat) (U : Box) (p : Piece) :
    o.reorder p ∈ (o.order U).pieces ↔ p ∈ U.pieces := by
  cases o <;> simp only [reorder,order,twig,plant,Oct.pieces,Band.terms,Oct.left,
    Oct.right,Band.base,mem_product] <;> tauto
lemma reorder_load (o : Seat) (p : Piece) : load (o.reorder p) = load p := by
  cases o <;> simp only [load,mass3,mass2,reorder,order,twig,plant] <;> ring

abbrev Coeff := (ℤ × ℤ) × ℤ × ℤ
def lines (o : Seat) (a : Core) (p : Twin) : Coeff :=
  let a₁ : ℤ := a.1
  let b : ℤ := a.2
  let d : ℤ := p.1.1
  let g : ℤ := p.1.2
  let e : ℤ := p.2.1
  let h : ℤ := p.2.2
  match o with
  | pq => let J := d*g+e*h-e*d
          ((d*g,b*J),e*h,a₁*J)
  | ps => let J := b*e+(h-b)*g
          ((b*e,d*J),J,a₁*g*h)
  | rq => let J := a₁*(d-h)+h*g
          ((J,b*h*g),a₁*d,e*J)
  | rs => let J := a₁*h-g*h+g*b
          ((J,a₁*h*d),J,b*g*e)

def seatX (o : Seat) (a : Core) (p : Twin) (i : ℕ) :=
  (o.lines a p).1.1*i - (o.lines a p).1.2
def seatY (o : Seat) (a : Core) (p : Twin) (j : ℕ) :=
  (o.lines a p).2.1*j - (o.lines a p).2.2

lemma signs (o : Seat) (a : Core) (p : Twin) (i j : ℕ) :
    (o.seatX a p i = (lift (o.turn (o.order (cell a p i j)))).P ∨
     o.seatX a p i = -(lift (o.turn (o.order (cell a p i j)))).P) ∧
    (o.seatY a p j = (lift (o.turn (o.order (cell a p i j)))).Q ∨
     o.seatY a p j = -(lift (o.turn (o.order (cell a p i j)))).Q) := by
  cases o <;> simp only [seatX,seatY,lines,turn,order,cell,lift,Oct.map,plant,Oct.row,
    Oct.col,Oct.P,Oct.Q,Oct.J,Oct.X,Oct.Y]
  all_goals constructor <;> first | (left; ring1) | (right; ring1)

def firstGate (o : Seat) (T : Finset ℕ) (a : Core) (p : Twin) :=
  gate T (o.lines a p).1.1 (o.lines a p).1.2
def secondGate (o : Seat) (T : Finset ℕ) (a : Core) (p : Twin) :=
  gate T (o.lines a p).2.1 (o.lines a p).2.2

def head (x : Seed) : Twin := ((x.d,x.g),(x.e,x.h))
def mark (o : Seat) (T U : Finset ℕ) : Mark :=
  fun _ x => let y := o.order x
             o.firstGate T (stem y) (head y) y.f * o.secondGate U (stem y) (head y) y.c

lemma mark_eq (o : Seat) (T U : Finset ℕ) (k : ℕ) (a : Core) (p : Twin) (i j : ℕ) :
    o.mark T U k (o.order (cell a p i j)) = o.firstGate T a p i * o.secondGate U a p j := by
  cases o <;> rfl

lemma mark_nonneg (o : Seat) (T U : Finset ℕ) (k : ℕ) (x : Seed) :
    0 ≤ o.mark T U k x := mul_nonneg (gate_nonneg _ _ _ _) (gate_nonneg _ _ _ _)

end Seat
end EG05
end
