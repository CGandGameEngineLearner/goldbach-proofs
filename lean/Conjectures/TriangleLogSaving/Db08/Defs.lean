import Mathlib

open Finset
namespace DBEnd
open scoped Classical
noncomputable def sigma := fun N : ℕ => ∏ p ∈ (Finset.Icc 3 N).filter (fun p => p.Prime ∧ p ∣ N), ((p:ℝ)-1)/((p:ℝ)-2)

noncomputable def F (N : ℕ) : Finset ℕ :=
  let I := (Finset.Icc 1 N).filter fun x => N ≤ 4*x ∧ 2*x < N
  let R := I.filter fun x => (N-x).Prime ∧ N < x.minFac^3
  R.filter fun x => ¬∃ r : ℕ, r^2 = x

noncomputable def tailD (N D : ℕ) := (F N).filter fun x => ¬x.Prime ∧ D < x/x.minFac

def base (K : ℕ) : ℕ := 2^K
def W (K : ℕ) : ℕ := 2^(K/256)
noncomputable def L (K : ℕ) : ℝ := Real.log ↑((8:ℕ)^K)
noncomputable def width (K A : ℕ) : ℕ := ⌈(base K : ℝ) / L K ^ A⌉₊ + 1

def small (w : ℕ) : Finset ℕ := (Icc 2 w).filter Nat.Prime
noncomputable def nu (N p : ℕ) : ℝ := if p ∣ N then 1 else 2
noncomputable def factor (N w : ℕ) := ∏ p ∈ small w, (1 - nu N p / (p:ℝ))
noncomputable def err (w : ℕ) : ℝ := (((w^8 : ℕ):ℝ) * (1+Real.log ↑(w^8:ℕ)))^2

noncomputable def leftP (K A : ℕ) :=
  (range (width K A)).filter fun i => (base K+i).Prime

noncomputable def rightP (N K A p : ℕ) :=
  (range (width K A * base K)).filter fun i =>
    (base K ^ 2 / 2 + i).Prime ∧ (N-p*(base K ^ 2 / 2 + i)).Prime ∧
    2*(p*(base K ^ 2 / 2 + i)) < N
end DBEnd
