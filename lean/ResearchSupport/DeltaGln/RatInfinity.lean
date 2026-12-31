import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.ChebyshevPolynomial

/-! The two-dimensional summands are unchanged by the sign character.
Only the central line in even symmetric degree can change parity.
Adapted from gln ChebyshevPolynomial.lean 82–92 and LocalTwists.lean 73–87. -/
set_option autoImplicit false
noncomputable section
namespace GoldbachGL.Rational
open Complex Finset
open QuaternionForms QuaternionForms.WeilReal
open GeneralLinearForms.ClassicalNewforms
open FiniteCoverTheory (HasShifts)
open scoped ComplexConjugate

def archParams (m r : ℕ) : Multiset ℂ :=
  ((Multiset.range ((m+1)/2)).bind fun j : ℕ =>
    {((m : ℂ) - 2*j) * (11 : ℕ) / 2, ((m : ℂ) - 2*j) * (11 : ℕ) / 2 + 1}) +
    if 2 ∣ m then {(r : ℂ)} else 0

private def pairs (m : ℕ) (w : WeilReal) : ℂ :=
  ∑ j ∈ range ((m+1)/2),
    ((phase w ^ 11) ^ (m - 2*j) + conj (phase w ^ 11) ^ (m - 2*j))

private theorem sign_pairs (m : ℕ) (w : WeilReal) : Cheb.sg w * pairs m w = pairs m w := by
  by_cases z : phase w = 0
  · have h : pairs m w = 0 := by
      unfold pairs
      apply sum_eq_zero
      intro j hj
      have := mem_range.mp hj
      simp [z, show m - 2 * j ≠ 0 by omega]
    rw [h, mul_zero]
  · simp [Cheb.sg, z]

private theorem signed_shifts (m : ℕ) : HasShifts
    (fun w => pairs m w + if 2 ∣ m then Cheb.sg w ^ (m/2+1) else 0)
    (archParams m ((m/2 + 1) % 2)) := by
  unfold pairs archParams
  refine .add (Cheb.hs_sum _ _ _ fun j l => ?_) ?_
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (show 2*j < m by omega)
    convert HasShifts.induced 0 (Nat.mul_pos (show 0 < 11 by decide) k.succ_pos) using 2 with w
    · rw [show 2*j + k + 1 - 2*j = k + 1 by omega, ← map_pow, add_conj, pow_mul]
      simp
    · push_cast
      ring
    · congr 1
      push_cast
      ring
  · split_ifs
    · simpa using Cheb.hs_line (m/2 + 1) 0
    · exact .zero

theorem twisted_shifts {m e : ℕ} {f g : WeilReal → ℂ} {x : ℂ}
    (hx : x = 1 ∨ x = -1)
    (hf : HasShifts f ((ArchimedeanType.hol 11).shifts e m))
    (hg : HasShifts g {(1-x)/2}) :
    ∃ r : ℕ, r ≤ 1 ∧ HasShifts (g * f) (archParams m r) := by
  rcases hx with rfl | rfl
  · obtain rfl : g = 1 := hg.unique (by simpa [Pi.one_def] using HasShifts.one 0)
    refine ⟨m/2 % 2, by omega, ?_⟩
    rw [one_mul]
    exact hf
  · have eg : g = Cheb.sg := hg.unique (by unfold Cheb.sg; simpa using HasShifts.sign 0)
    have ef : f = fun w => pairs m w + if 2 ∣ m then Cheb.sg w ^ (m/2) else 0 :=
      hf.unique (Cheb.hol e m (n := 11) (by decide))
    refine ⟨(m/2 + 1) % 2, by omega, ?_⟩
    rw [eg, ef]
    convert signed_shifts m using 1
    funext w
    simp only [Pi.mul_apply, mul_add, sign_pairs]
    split_ifs <;> simp [pow_succ, mul_comm]

end GoldbachGL.Rational
