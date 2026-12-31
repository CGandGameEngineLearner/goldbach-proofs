import Conjectures.TriangleLogSaving.Lc02.Defs

namespace LC02

abbrev Row := ℕ × ℕ
abbrev Col := ℕ × ℕ × ℕ × ℕ
def items (c : Col) : List Row :=
  [(cell c.1 0,c.2.1), (cell c.1 1,c.2.2.1), (cell c.1 2,c.2.2.2)]

-- The row and divisor checks follow Conjectures.TriangleLogSaving.Dn05.Core (DC1429).
def chk (r : Row) : Bool :=
  let x := r.1
  let p := r.2
  decide (N ≤ 4*x ∧ x < N/2 ∧
    (p = 0 ∨ (p < x/p ∧ p ≤ D ∧ N < p^3 ∧ x = p*(x/p))))
def facs (r : Row) : List ℕ :=
  (N-r.1) :: (if r.2 = 0 then [r.1] else [r.2,r.1/r.2])
def vis (r : Row) : List ℕ :=
  if r.2 = 0 then [] else if r.1/r.2 ≤ D then [r.2,r.1/r.2] else [r.2]
def ok (r : Row) := chk r = true ∧ ∀ p ∈ facs r, Nat.Prime p
def inputs (L : List Col) := (L.map Prod.fst).toFinset
def seen (L : List Col) := (L.flatMap items).flatMap vis
def Valid (L : List Col) := (∀ c ∈ L, c.1 < k) ∧ (∀ r ∈ L.flatMap items, ok r)

lemma Valid.append {L M : List Col} (h : Valid L) (g : Valid M) : Valid (L ++ M) := by
  constructor
  · intro c hc
    exact (List.mem_append.mp hc).elim (h.1 _) (g.1 _)
  · intro r hr
    rw [List.flatMap_append,List.mem_append] at hr
    exact hr.elim (h.2 _) (g.2 _)

end LC02
