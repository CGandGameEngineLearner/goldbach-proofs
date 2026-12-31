import Conjectures.TriangleLogSaving.Gu02.Defs

open Finset Filter
open scoped Classical
noncomputable section
namespace ShiftR

structure Stage (k h n m d e b : ℕ) : Prop where
  high : 100000 ≤ h
  mpos : 1024 ≤ m
  npos : 100000 ≤ n
  dp : 1 ≤ d
  kH : k = h^2
  nH : n = m*h
  mE : m = h^2*e
  eD : e = h*d
  mK : m = 2^k
  big : h < 2*b
  little : 10*b ≤ 7*h
  wheel : 210 ∣ b
  evenM : Even m
  evenE : 8 ∣ e
  em : 1024 ≤ e
  h3 : ¬ 3 ∣ h
  levels : dy k (n/(k*k)) = d ∧ dy k (m/k) = e
  bounds : 2^k ≤ n ∧ n ≤ 4^k

namespace Stage
variable {k h n m d e b : ℕ} (w : Stage k h n m d e b)
include w

theorem hp : 0 < h := by have := w.high; omega
theorem mp : 0 < m := by have := w.mpos; omega
theorem ep : 0 < e := by have := w.em; omega
theorem evenB : Even b := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 210) w.wheel)
theorem evenN : Even n := w.nH ▸ w.evenM.mul_right h
theorem hm : n < 2*(b*m) := by
  simpa only [w.nH, mul_left_comm, mul_comm, mul_assoc] using Nat.mul_lt_mul_of_pos_right w.big w.mp
theorem hu : 10*(b*m) ≤ 7*n := by
  simpa only [w.nH, mul_left_comm, mul_comm, mul_assoc] using Nat.mul_le_mul_right m w.little
theorem dm : d ∣ e := ⟨h, by rw [w.eD,mul_comm]⟩
theorem divides : e ∣ m := ⟨h^2, by rw [w.mE,mul_comm]⟩
theorem nd : n = k^2*d := by rw [w.nH,w.mE,w.eD,w.kH]; ring
theorem ne' : n = h^3*e := by rw [w.nH,w.mE]; ring
theorem kd : k*d = e*h := by rw [w.kH,w.eD]; ring
end Stage

def smallF (n : ℕ) (l : ℝ) (D : Finset ℤ) := (Finset.Icc (n/8+1) (n/5)).filter fun (x : ℕ) =>
  ∀ a ∈ D, l < Real.log (((x:ℤ)+a).natAbs.minFac)
def largeF (n : ℕ) (l : ℝ) (D : Finset ℤ) := (Finset.range n).filter fun (x : ℕ) =>
  ∀ a ∈ D, l < Real.log (((x:ℤ)+a).natAbs.minFac)

def root4 (n m b : ℕ) : Finset ℤ := {-(3*(n:ℤ)),(210:ℤ)-3*n,(210:ℤ)+↑(b*m)-3*n,(420:ℤ)+↑(b*m)-3*n}
def root6 (n m b : ℕ) := root4 n m b ∪ {(n:ℤ)-m,(n:ℤ)+m}
def root5 (n m b : ℕ) := insert ((n:ℤ)+210+↑(b*m)) (root4 n m b)

def FloorG (n : ℕ) (l t : ℝ) := ∀ r : ℕ, 1 ≤ r → r ≤ 6 → ∀ D : Finset ℤ, D.card ≤ r →
    (∀ p : ℕ, p.Prime → (D.image fun a : ℤ => (a : ZMod p)).card < p) →
    (∀ x : ℕ, n < 8*x → 5*x ≤ n → ∀ a ∈ D, ((x:ℤ)+a).natAbs ≠ 1) →
    100000*(n:ℝ) ≤ t^(25*r) * (smallF n l D).card

def RoofG (n : ℕ) (l t : ℝ) := ∀ D : Finset ℤ, 1 ≤ D.card → D.card ≤ 12 →
  (∀ a ∈ D, |a| ≤ 4*(n:ℤ)) →
  ((largeF n l D).card:ℝ) * t^(24*D.card-1) ≤ n

structure FieldG (k h n : ℕ) (l t : ℝ) : Prop where
  high : 1000 ≤ t
  level : 2 ≤ l
  tk : t^100 = (k:ℝ)
  th : t^50 = (h:ℝ)
  lo : FloorG n l t
  hi : RoofG n l t
end ShiftR
