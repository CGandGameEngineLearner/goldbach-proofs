import Mathlib

namespace Linnik2.Short
open Finset Real Filter
open scoped BigOperators Topology Classical
noncomputable section

def w (p : ℕ) : ℝ := if p.Prime then Real.log (p:ℝ) else 0
def corr (N h : ℕ) := ∑ p ∈ Icc 1 (N-h), w p * w (p+h)
def twin (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
def singular (h : ℕ) : ℝ := 2 * (∏' p : ℕ, twin p) *
  ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
def diff (d : ℕ × ℕ) := d.1 - d.2 + (d.2 - d.1)
def shifts (l : ℕ) :=
  ((Finset.Icc 1 l).powersetCard 2).image (fun J => ∑ j ∈ J, (2:ℕ)^j)
def len (N : ℕ) := Nat.log 2 N / 20
def domain (N : ℕ) := (Ico 1 N).filter Odd
def pairs (l : ℕ) := ((shifts l).product (shifts l)).filter fun d => d.1 ≠ d.2
def avg (l m : ℕ) : ℝ := (∑ d ∈ shifts l, w (m-d)) / ((shifts l).card:ℝ)

lemma w_nonneg (n : ℕ) : 0 ≤ w n := by
  unfold w
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_lt.le)
  exact le_rfl

end
end Linnik2.Short
