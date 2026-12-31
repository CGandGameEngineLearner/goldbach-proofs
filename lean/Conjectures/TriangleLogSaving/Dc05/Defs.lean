import Mathlib

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Wdg

open scoped Topology

def sg (N : ℕ) := 2 * ∏ p ∈ (Icc 3 N).filter Nat.Prime,
    (1 - 1/((p:ℝ)-1)^2) * (if p ∣ N then ((p:ℝ)-1)/((p:ℝ)-2) else 1)

def box (Z : ℕ) (u v : ℝ) := (Icc 2 Z).filter fun (p : ℕ) => p.Prime ∧ u ≤ (p:ℝ) ∧ (p:ℝ) < v

def amount (Z N p : ℕ) (V v : ℝ) := ∑ q ∈ (box Z V v).filter (fun q => (N-p*q).Prime),
    log q * log (N-p*q : ℕ)

def pair (Z N : ℕ) (U V u v : ℝ) :=
  ((box Z U u) ×ˢ (box Z V v)).filter fun pq => (N-pq.1*pq.2).Prime

def Nice (Z N : ℕ) : Prop :=
  ∀ U V u v : ℝ, 0 < U → 0 < V → (Z:ℝ) ≤ U^4 → (Z:ℝ) ≤ V^4 →
    U ≤ u → u ≤ 2*U → V ≤ v → v ≤ 2*V → (Z:ℝ)/8 ≤ U*V → u*v ≤ 2*(Z:ℝ)/3 →
    (∑ p ∈ box Z U u, |amount Z N p V v - sg N * (v-V)|) ≤ U*V/log Z^12

def endpoint (N D : ℕ) (V a : ℝ) :=
  let I := (Icc 1 N).filter fun x => N ≤ 4*x ∧ 2*x < N
  let R := I.filter fun x => (N-x).Prime ∧ N < x.minFac^3
  let F := R.filter fun x => ¬∃ r : ℕ, r^2 = x
  let E := F.filter fun x => ¬x.Prime ∧ D < x/x.minFac
  E.filter fun x => log (V/x.minFac) ≤ a

def rate (X V d : ℝ) := log V * log d * log X

structure Geo (Z N D : ℕ) (X V d δ : ℝ) : Prop where
  even : Even N
  nz : Z ≤ N
  zn : 8*N ≤ 9*Z
  large : 100 ≤ log Z
  half : (N:ℝ) = 2*X
  vp : 0 < V
  prod : V*d = X
  big : (Z:ℝ) ≤ (V/2)^4
  wide : 100 ≤ V
  gap : 2*V ≤ d
  low : d ≤ D
  high : (D:ℝ) ≤ d+1
  pos : 0 ≤ δ
  tiny : δ ≤ 1/8
  lower : 1 ≤ 12*(log Z)^2*δ
  cube : (V * exp (-δ))^3 = (N:ℝ)

def qbot (D : ℕ) := (D:ℝ) + 1
def qtop (D : ℕ) (d a : ℝ) := max (qbot D) (d*exp a)
def pside (V a : ℝ) := V * exp (-a)
def stripe (Z N D : ℕ) (V d a b c : ℝ) :=
    pair Z N (pside V b) (qbot D) (pside V a) (qtop D d c)

variable {Z N D : ℕ} {X V d δ : ℝ}

theorem ex {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1/8) :
    1 ≤ exp a ∧ exp a ≤ 8/7 ∧ 7/8 ≤ exp (-a) ∧ exp (-a) ≤ 1 := by
  have h1 := Real.add_one_le_exp (-a)
  have h2 : (7:ℝ)/8 ≤ exp (-a) := by linarith
  refine ⟨one_le_exp_iff.mpr ha,?_,h2,exp_le_one_iff.mpr (by linarith)⟩
  rw [exp_neg] at h2
  rw [le_inv_comm₀ (by norm_num) (exp_pos a)] at h2
  norm_num at h2
  exact h2

end Wdg
