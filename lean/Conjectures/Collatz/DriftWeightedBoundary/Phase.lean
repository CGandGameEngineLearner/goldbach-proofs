import Conjectures.Collatz.DriftWeightedBoundary.Flow
import Conjectures.Collatz.DriftPairs

noncomputable section
namespace DWB
open Finset CollatzDriftPairs

def delta (x h : ℕ) : ℂ := atom (3*x+1)^h - atom (3*x)^h

def mainTerm (S : Finset ℕ) (f : ℕ → ℝ) (h : ℕ) : ℂ :=
  ∑ x ∈ S.filter (fun x => x % 2 = 1), (f x : ℂ) * delta x h

theorem atom_norm (x : ℕ) : ‖atom x‖ = 1 := by
  simp [atom,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem atom_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    atom (a*b) = atom a * atom b := by
  have eq : phase (a*b) = phase a + phase b := by
    unfold phase
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity),add_div]
  rw [atom,eq,Complex.ofReal_add,mul_add,Complex.exp_add]
  rfl

theorem atom_half {a : ℕ} (ha : 0 < a) (he : a % 2 = 0) : atom (a/2) = atom a := by
  have h2 : atom 2 = 1 := by
    simp only [atom,phase,Nat.cast_ofNat,div_self log_two_pos.ne',Complex.ofReal_one,
      mul_one,Complex.exp_two_pi_mul_I]
  have h := atom_mul (a:=2) (b:=a/2) (by decide) (by omega)
  rw [show 2 * (a/2) = a by omega,h2,one_mul] at h
  exact h.symm

/-- Halving preserves the phase. On the odd steps the discrepancy from
multiplication by 3 separates from the error of one pushforward. -/
theorem phase_bound {S : Finset ℕ} {f : ℕ → ℝ}
    (hf : ∀ x ∈ S, 0 < x ∧ 0 ≤ f x ∧ f x ≤ 1) (h : ℕ) :
    ‖1 - atom 3 ^ h‖ * ‖∑ x ∈ S.filter (fun x => x % 2 = 1), (f x : ℂ) * atom x ^ h‖ ≤
      2 * boundary S f + ‖mainTerm S f h‖ := by
  let E := ∑ x ∈ S, (f x : ℂ) * (atom (T x) ^ h - atom x ^ h)
  have hE : ‖E‖ ≤ 2 * boundary S f :=
    boundary_error hf (fun x => atom x ^ h) (fun x => by simp [norm_pow,atom_norm])
  have heq : E = mainTerm S f h -
      (1 - atom 3 ^ h) * (∑ x ∈ S.filter (fun x => x % 2 = 1), (f x : ℂ) * atom x ^ h) := by
    rw [mainTerm,mul_sum,← sum_sub_distrib,sum_filter]
    apply sum_congr rfl
    intro x hx
    have hx' := (hf x hx).1
    by_cases ho : x % 2 = 1
    · rw [ite_eq_left ho,T,ite_eq_right (by omega : ¬ x % 2 = 0),
        atom_half (a:=3*x+1) (by omega) (by omega),delta,atom_mul (by decide) hx',mul_pow]
      ring
    · have ht : x % 2 = 0 := by omega
      rw [ite_eq_right ho,T,ite_eq_left ht,atom_half hx' ht,sub_self,mul_zero]
  have hh := norm_sub_le (mainTerm S f h) E
  rw [heq,sub_sub_cancel,← heq] at hh
  rw [← norm_mul]
  exact hh.trans (by linarith)

end DWB
end
