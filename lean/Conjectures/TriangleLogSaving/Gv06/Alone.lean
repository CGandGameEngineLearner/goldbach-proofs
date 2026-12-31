import Conjectures.TriangleLogSaving.Gv06.Lot

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PairG

open scoped Topology

open CellP

def Alone (b : ℕ) (E : Finset Row) (e : Row) (x : ℕ) :=
  ∀ a ∈ E, a ≠ e → (a.y = e.y ∨ a.y-a.d = e.y-e.d) → x+e.u-a.u ∉ starts b

def fine (b m : ℕ) (E : Finset Row) (e : Row) :=
  (starts b).filter fun x => Clean (x+e.u) m e ∧ Alone b E e x

def Few (N : ℕ) (δ : ℝ) :=
  ∀ d : ℤ, d ≠ 0 → d.natAbs ≤ N →
    ((pair N d).card:ℝ) * tau N ^ 3 ≤ δ * N
def Thin (N : ℕ) (δ : ℝ) :=
  ∀ d e : ℕ, 0 < d → 0 < e → d ≤ N → e ≤ N → d ≠ e →
    ((triple N d e).card:ℝ) * tau N ^ 4 ≤ δ * N

def Large (N b m Q : ℕ) (d : ℕ) (Z : Finset Row) :=
  (∀ e ∈ Z, e.d = d ∧ step b m e.d ∧ 685*b ≤ e.u-e.d ∧ e.u-e.d < 686*b ∧
  850*b ≤ e.y ∧ e.y < 851*b ∧ e.u % Q = e.y % Q ∧ e.u % m ≠ e.y % m ∧
  (e.u-e.d).Prime ∧ e.y.Prime ∧ Odd e.u ∧ Odd (e.y-e.d) ∧
  safe N e.u ∧ safe N (e.y-e.d)) ∧
  Set.InjOn Row.u (Z : Set Row) ∧ Set.InjOn Row.y (Z : Set Row)

def Trim (N b m Q : ℕ) (d : ℕ) (Z : Finset Row) :=
  (∀ e ∈ Z, e.d = d ∧ Legal N b m Q e ∧
    ∀ i, step b m i → d ≠ i → ¬(e.u-i).Prime) ∧
  Set.InjOn Row.u (Z : Set Row) ∧ Set.InjOn Row.y (Z : Set Row)

end PairG
