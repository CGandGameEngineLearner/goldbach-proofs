import Mathlib
namespace GR
abbrev Node := Finset ℤ × Finset ℤ
def nextX (C : Finset ℤ) (F : Node → Finset ℤ) (a : Node) : Finset Node :=
  (((F a) ×ˢ C).filter fun t => t.1-t.2 ∉ a.1).image fun t => (insert (t.1-t.2) a.1, a.2)
def nextY (H : Finset ℤ) (F : Node → Finset ℤ) (a : Node) : Finset Node :=
  (((F a) ×ˢ H).filter fun t => t.1-t.2 ∉ a.2).image fun t => (a.1, insert (t.1-t.2) a.2)
def reach (C H : Finset ℤ) (F : Node → Finset ℤ) : ℕ → Finset Node
  | 0 => {({0},∅)}
  | n+1 => (reach C H F n).biUnion (fun a => nextX C F a ∪ nextY H F a)
def fits (P E : Finset ℤ) (p : ℤ) (a : Node) : Prop :=
  (∀ j ∈ a.1, p+j ∈ P) ∧ (∀ j ∈ a.2, p+j ∈ E)
end GR
