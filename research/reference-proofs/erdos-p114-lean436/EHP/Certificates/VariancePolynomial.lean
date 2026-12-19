module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic

@[expose] public section

namespace EHP.Certificates

/-- The labels in a term record its variables with repetitions. -/
def variancePolynomialValue {ι K : Type*} [Field K] [CharZero K]
    (c : ι → K) : List (ℚ × List ι) → K
  | [] => 0
  | (a,js)::terms => (a:K)*(js.map c).prod + variancePolynomialValue c terms

def variancePolynomialMajorant {ι : Type*} (C : ι → ℚ) : List (ℚ × List ι) → ℚ
  | [] => 0
  | (a,js)::terms => |a| * (js.map C).prod + variancePolynomialMajorant C terms

/-- Take absolute values after collecting equal monomials in the complex
variance polynomial. The upper bound is a finite rational calculation. -/
theorem norm_variancePolynomialValue_le {ι : Type*} (c : ι → ℂ) (C : ι → ℚ)
    (h : ∀ j, ‖c j‖ ≤ (C j:ℝ)) (terms : List (ℚ × List ι)) :
    ‖variancePolynomialValue c terms‖ ≤ (variancePolynomialMajorant C terms:ℝ) := by
  have product_bound (js : List ι) : ‖(js.map c).prod‖ ≤ ((js.map C).prod:ℚ) := by
    induction js with
    | nil => simp
    | cons j tail ih =>
      simp only [List.map_cons,List.prod_cons,norm_mul,Rat.cast_mul]
      exact mul_le_mul (h j) ih (norm_nonneg _) ((norm_nonneg _).trans (h j))
  induction terms with
  | nil => simp [variancePolynomialValue,variancePolynomialMajorant]
  | cons t terms ih =>
    obtain ⟨a,js⟩ := t
    refine (norm_add_le _ _).trans ?_
    simp only [variancePolynomialMajorant,Rat.cast_add,Rat.cast_mul,Rat.cast_abs,
      norm_mul,Complex.norm_ratCast]
    exact add_le_add (mul_le_mul_of_nonneg_left (product_bound js) (abs_nonneg _)) ih

end EHP.Certificates
