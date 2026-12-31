import Conjectures.TriangleLogSaving.Dc06.Proto
import Conjectures.TriangleLogSaving.Dc06.Arc
import Conjectures.TriangleLogSaving.Dc06.Seed

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Spill

open scoped Topology

open Lanes Wdg
variable {m b r C J K Z N D : ℕ} {X V d δ u : ℝ}
variable {M : ℕ → ℕ → ℕ} {L R : ℕ → ℕ × ℕ} {x y : ℕ → ℕ}

structure Env (m K Z N D : ℕ) (X V d δ η : ℝ) : Prop extends Site K Z N D X V d δ where
  mp : 10^6 ≤ m
  scale : 10^12*m^2 ≤ K
  eps : 0 < η
  sm : η ≤ 1/1000
  inv : 1 ≤ (m:ℝ)*η
  thin : (K:ℝ)*δ^2 ≤ 1/10^10
  tinyD : (m:ℝ)*δ ≤ 1/100

def w (m : ℕ) (δ : ℝ) := δ / (m:ℝ)
def A (m : ℕ) (δ : ℝ) := (1-2*δ)*w m δ
def B (m : ℕ) (δ : ℝ) := A m δ/2
def P (m : ℕ) (t : ℕ × ℕ) (V δ : ℝ) := V*(1-((t.1:ℝ)+2)*w m δ)
def Q (m : ℕ) (t : ℕ × ℕ) (d δ : ℝ) (z : ℝ) := d*(1+((t.2:ℝ)+1+z)*w m δ)
def bin (b : ℕ) (V δ : ℝ) (p : ℕ) := ⌊(b:ℝ)*(Real.log (V/p)/δ)^2⌋₊
def sizeOK (Z : ℕ) (a U : ℝ) :=
  (100 ≤ U ∧ (Z:ℝ) ≤ U^4 ∧ (1+a)*U ≤ Z) ∧ 1 ≤ a*(log Z)^3 ∧ a ≤ 1/100

def qty (m N : ℕ) (X δ : ℝ) := sg N*X*(A m δ*B m δ)
def load (m N : ℕ) (X V d δ u : ℝ) :=
  ⌊(1-40*u)*qty m N X δ/rate X V d⌋₊
def width (m K i : ℕ) (δ : ℝ) :=
  if i = 0 ∨ i = 2*K+1 then B m δ
  else if i = 1 ∨ i = 2*K then A m δ else h K
def lane (m K c j : ℕ) := c*(K/m^2)+j
def mark (m K : ℕ) (s t : ℕ × ℕ) (l i : ℕ) (V d δ : ℝ) :=
  if i = 0 then Q m s d δ 0
  else if i = 2*K+1 then Q m t d δ (1/2)
  else if i = 1 then P m s V δ else if i = 2*K then P m t V δ else pos K V δ l i
def level (m K Z : ℕ) (s t : ℕ × ℕ) (l i : ℕ) (V d δ : ℝ) :=
  band Z (width m K i δ) (mark m K s t l i V d δ)
def arch (m K Z N : ℕ) (s t : ℕ × ℕ) (l i : ℕ) (V d δ : ℝ) :=
  arc Z N (width m K i δ) (mark m K s t l i V d δ)
    (width m K (i+1) δ) (mark m K s t l (i+1) V d δ)
def road (m K Z N : ℕ) (s t : ℕ × ℕ) (c i : ℕ) (V d δ : ℝ) :=
  (range (K/m^2)).biUnion fun j => arch m K Z N s t (lane m K c j) i V d δ

end Spill
