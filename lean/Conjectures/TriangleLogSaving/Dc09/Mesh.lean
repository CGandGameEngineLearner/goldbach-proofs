import Conjectures.TriangleLogSaving.Dc09.Frame

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Dike

open scoped Topology

open Wdg Lanes
variable {K Z N D : ℕ} {X V d δ u : ℝ}

def Permit (K M i x y : ℕ) : Prop := x < y ∧ y < K^2 ∧
    (i = 0 → y < M) ∧ (i = 1 → x < M) ∧
    (i+1 = 2*K → K^2 ≤ y+M) ∧ (i = 2*K → K^2 ≤ x+M)

def near (K i x y : ℕ) : Prop := i = 0 ∨ i = 2*K ∨ y ≤ x+K
def rateR (K i x y : ℕ) : ℝ := if near K i x y then 1/r K i else 1
def avoid (K i x y : ℕ) : Prop := i ≠ K ∨ x+y+1 ≠ K^2
def main (K i x y : ℕ) : Prop := i < K ∨ (i = K ∧ x+y+1 < K^2)
def peer (K i x y : ℕ) (b : Bool) := if main K i x y then b else !b
def offset (K : ℕ) (u : ℝ) (x : ℕ) (b : Bool) := ((x:ℝ)+(if b then 1/2 else 0)+u/4)*pitch K
def wid (K : ℕ) (u : ℝ) := (1-u)*pitch K/2
def baseP (K : ℕ) (V d u : ℝ) (i x : ℕ) (b : Bool) := lo V d i (offset K u x b) (wid K u)
def nets (K M i : ℕ) :=
  ((range (K^2) ×ˢ range (K^2)).filter fun e => Permit K M i e.1 e.2 ∧ avoid K i e.1 e.2)
def lanes (K M i : ℕ) := nets K M i ×ˢ (univ : Finset Bool)
def block (K Z N : ℕ) (V d u : ℝ) (i x y : ℕ) (b : Bool) :=
  arc Z N (spanH (wid K u)) (baseP K V d u i x b)
    (spanH (wid K u)) (baseP K V d u (i+1) y (peer K i x y b))
def arcs (K Z N : ℕ) (V d δ u : ℝ) (i : ℕ) : Finset (ℕ × ℕ) :=
  (lanes K (edgeN K δ) i).biUnion fun c => block K Z N V d u i c.1.1 c.1.2 c.2
def feesR (K M i : ℕ) (f : ℕ → ℕ → ℝ) :=
  ∑ e ∈ nets K M i, rateR K i e.1 e.2 * max (f i e.1 - f (i+1) e.2) 0

def target (K M : ℕ) (u : ℝ) :=
  min ((9/4-10*u)*(M:ℝ)^2) ((9/13-10*u)*(K:ℝ)^3 - 20*(K:ℝ)^2)

end Dike
