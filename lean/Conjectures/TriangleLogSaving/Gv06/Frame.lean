import Conjectures.TriangleLogSaving.Gv06.Base

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PairG

open scoped Topology

open CellP

structure Frame (N b m Q : ℕ) : Prop where
  bn : 1000000 ≤ b
  mp : 0 < m
  lo : 1500*b ≤ N
  hi : N ≤ 4000*b
  ml : 100*(b:ℝ) ≤ m*tau N
  mh : m*tau N ≤ 200*b
  top : ∀ n : ℕ, 1199*b ≤ n → n ≤ 1203*b → mD n = m
  qp : 0 < Q
  qs : (Q:ℝ) ≤ tau N ^ 12
  qy : Q ≤ boundP N
  all : ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ Real.log (Real.log N) → q ∣ Q
  yn : boundP N < b
  tl : 1000 ≤ tau N
  size : tau N ^ 20 ≤ N
  logs : ∀ w : ℕ, b ≤ w → Real.log N ≤ 2*Real.log w

def step (b m d : ℕ) : Prop := 190*b ≤ d ∧ d < 192*b ∧ 2*m ∣ d

structure Row where
  d : ℕ
  u : ℕ
  y : ℕ
  deriving DecidableEq

def Legal (N b m Q : ℕ) (e : Row) : Prop :=
  step b m e.d ∧ 685*b ≤ e.u-e.d ∧ e.u-e.d < 686*b ∧
  850*b ≤ e.y ∧ e.y < 851*b ∧ e.u % Q = e.y % Q ∧ e.u % m ≠ e.y % m ∧
  (e.u-e.d).Prime ∧ e.y.Prime ∧ Odd e.u ∧ Odd (e.y-e.d) ∧
  safe N e.u ∧ safe N (e.y-e.d) ∧ ¬ e.u.Prime ∧ ¬ (e.y-e.d).Prime

def Supply (N b m Q : ℕ) (E : Finset Row) : Prop :=
  (∀ e ∈ E, Legal N b m Q e) ∧ Set.InjOn Row.u (E : Set Row) ∧
    Set.InjOn (fun e => (e.d,e.y)) (E : Set Row)

def starts (b : ℕ) := (Ico (324*b) (325*b)).filter Nat.Prime

def A (n : ℕ) := ((Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n).filter Nat.Prime
def B (n : ℕ) := ((Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n).filter fun x => (n-x).Prime
def Clean (n m : ℕ) (e : Row) : Prop :=
  (∀ a ∈ A n, a % m = (n-e.u) % m → a = n-e.u) ∧
  (∀ a ∈ A n, a % m ≠ (n-e.y) % m)
def Batch (N b m Q n : ℕ) (E : Finset Row) : Prop :=
  Supply N b m Q E ∧
  (∀ e ∈ E, n-e.u ∈ starts b ∧ Clean n m e) ∧
  Set.InjOn Row.y (E : Set Row) ∧ Set.InjOn (fun e => e.y-e.d) (E : Set Row)

end PairG
