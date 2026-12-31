import ResearchSupport.DeltaGln.DeltaGamma
import Mathlib.Algebra.BigOperators.Fin

/-! Exact decomposition of the proposed real-place factor of a twisted
weight-12 symmetric power. The central character contributes either parity.
This is an identity of gamma factors, independent of automorphy. -/
set_option autoImplicit false
noncomputable section
open Finset Complex
namespace GoldbachGL.DeltaGamma

def pairShift (m j : ℕ) : ℝ := 11 * ((m - 2*j : ℕ) : ℝ) / 2

def slot (m ε i : ℕ) : ℝ :=
  if i < 2*((m+1)/2) then pairShift m (i/2) + ((i%2 : ℕ) : ℝ) else (ε:ℝ)

def shifts (m ε : ℕ) (j : Fin (m+1)) := slot m ε j.val

def mixedArch (m ε : ℕ) (s : ℂ) : ℂ :=
  (∏ j ∈ range ((m+1)/2), (Gammaℂ (s + pairShift m j))⁻¹) *
    (if m%2 = 0 then (Gammaℝ (s + ε))⁻¹ else 1)

theorem shifts_bounds (m : ℕ) {ε : ℕ} (hε : ε ≤ 1) (j : Fin (m+1)) :
    0 ≤ shifts m ε j ∧ shifts m ε j ≤ 12 * ((m+1:ℕ):ℝ) := by
  unfold shifts slot pairShift
  split
  · have hi : ((j.val%2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : j.val%2 ≤ 1)
    have hu : ((m - 2*(j.val/2) : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le _ _
    constructor
    · positivity
    · push_cast
      linarith [(Nat.cast_nonneg (α:=ℝ) m)]
  · have hε' : (ε : ℝ) ≤ 1 := by exact_mod_cast hε
    constructor
    · positivity
    · push_cast
      linarith [(Nat.cast_nonneg (α:=ℝ) m)]

theorem slot_pair (m ε j : ℕ) (hj : j < (m+1)/2) :
    slot m ε (2*j) = pairShift m j ∧ slot m ε (2*j+1) = pairShift m j + 1 := by
  unfold slot
  rw [ite_eq_left (by omega : 2*j < 2*((m+1)/2)),
    ite_eq_left (by omega : 2*j+1 < 2*((m+1)/2)),
    show 2*j/2=j by omega, show (2*j+1)/2=j by omega,
    show 2*j%2=0 by omega, show (2*j+1)%2=1 by omega]
  simp

theorem paired_product (m ε : ℕ) (s : ℂ) (k : ℕ) (hk : k ≤ (m+1)/2) :
    (∏ i ∈ range (2*k), (Gammaℝ (s + slot m ε i))⁻¹) =
      ∏ j ∈ range k, (Gammaℂ (s + pairShift m j))⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨he, ho⟩ := slot_pair m ε k hk
    rw [show 2*(k+1) = 2*k+1+1 by omega, prod_range_succ, prod_range_succ,
      prod_range_succ, ih (by omega), he, ho, ofReal_add, ofReal_one,
      ← add_assoc, mul_assoc, ← mul_inv, Gammaℝ_mul_Gammaℝ_add_one]

theorem arch_shifts (m ε : ℕ) (s : ℂ) : arch (shifts m ε) s = mixedArch m ε s := by
  unfold arch shifts mixedArch
  rw [Fin.prod_univ_eq_prod_range (fun i => (Gammaℝ (s + slot m ε i))⁻¹)]
  have h := paired_product m ε s ((m+1)/2) le_rfl
  by_cases he : m%2 = 0
  · have hc : slot m ε (2*((m+1)/2)) = (ε:ℝ) := by simp [slot]
    conv_lhs => rw [show m+1 = 2*((m+1)/2)+1 by omega, prod_range_succ, h, hc]
    rw [ite_eq_left he, Complex.ofReal_natCast]
  · conv_lhs => rw [show m+1 = 2*((m+1)/2) by omega, h]
    rw [ite_eq_right he, mul_one]

theorem strip_shifts (Ξ : ℂ → ℂ) (m ε : ℕ) (s : ℂ) :
    strip Ξ (shifts m ε) s = Ξ s * mixedArch m ε s := by rw [strip, arch_shifts]

end GoldbachGL.DeltaGamma
