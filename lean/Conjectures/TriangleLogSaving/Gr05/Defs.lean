import Mathlib

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Crown

open scoped Topology


def level (N : ℕ) : ℝ := log N
def root (N : ℕ) : ℝ := sqrt (level N)
def Y (N : ℕ) : ℕ := ⌊exp (sqrt (log (23*N : ℝ)))⌋₊
def cash (N : ℕ) : ℝ := ∏ p ∈ (Y N).primesLE, ((p:ℝ) / (p-1))
def clean (N x : ℕ) : Prop := ∀ p ∈ (Y N).primesLE, ¬p ∣ x
def rough (N x : ℕ) : ℝ := if clean N x then 1 else 0
def pw (x : ℕ) : ℝ := if x.Prime then log x else 0
def cent (N : ℕ) := Icc (13*N) (15*N)
def targ (N : ℕ) := Icc (22*N) (23*N)
def off (N : ℕ) := Icc 0 (8*N)
def area (N : ℕ) := Icc (12*N) (16*N)
def hi (N z u : ℕ) := z+u-4*N
def lo (N z u : ℕ) := z+4*N-u
def arm (N n z u : ℕ) : Prop :=
  hi N z u ∈ area N ∧ lo N z u ∈ area N ∧
  (hi N z u).Prime ∧ (lo N z u).Prime ∧ (n-hi N z u).Prime
def pay (N n z u : ℕ) : ℝ :=
  if hi N z u ∈ area N ∧ lo N z u ∈ area N then
    pw (hi N z u) * pw (lo N z u) * pw (n-hi N z u) else 0
def rows (N n u v : ℕ) := (cent N).filter fun z =>
  arm N n z u ∧ arm N n z v ∧ clean N z
def score (N n u v : ℕ) := (rows N n u v).filter Nat.Prime
def prizes (N n u v : ℕ) (w : ℕ → ℝ) :=
  ∑ z ∈ cent N, w z * pay N n z u * pay N n z v
def wave (α : ℝ) (z : ℕ) : ℂ :=
  Complex.exp ((2*Real.pi*(α*z) : ℝ) * Complex.I)
def compare (N : ℕ) (h : ℤ) (z : ℕ) :=
  (cash N * rough N z - pw z) * rough N ((z:ℤ)+h).toNat
def Uniform (N : ℕ) := ∀ h : ℤ, |h| ≤ (2:ℤ)*N → ∀ lo hi : ℕ, 13*N ≤ lo → hi ≤ 15*N →
  ∀ α : ℝ, ‖∑ z ∈ Icc lo hi, (compare N h z : ℂ) * wave α z‖ * (level N)^30 ≤ N


def rack (N : ℕ) : ℝ := (N:ℝ) ^ (1 / 10000 : ℝ)
def Far (N : ℕ) (α : ℝ) : Prop :=
  ∀ (q : ℕ) (a : ℤ), 0 < q → (q:ℝ) ≤ (rack N)^500 →
    (rack N)^500 < (N:ℝ) * |α*q-(a:ℝ)|

end Crown
