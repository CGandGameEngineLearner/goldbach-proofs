import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.LinesUni

/-!
Tests of Lemma lines24 and the line configuration `v - m_h u + m_h^2 w = 0`, `m_h = 4^(h+1)`.
-/

namespace SurfaceCore

open MvPolynomial

noncomputable section

/-- A test at the point `(r, b^2, 1)`:
`[p(P)^2] + α p(P) + β q(P) + c0 + c1 e = 0`. -/
structure Test where
  r : ℤ
  b : ℤ
  sq : Bool
  α : ℚ
  β : ℚ
  c0 : ℚ
  c1 : ℚ

/-- The point of a test. -/
def Test.pt (τ : Test) : Fin 3 → ℤ := ![τ.r, τ.b ^ 2, 1]

/-- The value of a test. -/
def Test.val (τ : Test) (p q : P3) (e : ℕ) : ℚ :=
  (if τ.sq then ((eval τ.pt p : ℤ) : ℚ) ^ 2 else 0) + τ.α * ((eval τ.pt p : ℤ) : ℚ) +
    τ.β * ((eval τ.pt q : ℤ) : ℚ) + τ.c0 + τ.c1 * e

/-- Slopes of the lines. -/
def mh (h : ℕ) : ℤ := 4 ^ (h + 1)

/-- The line `v - m_h u + m_h^2 w`. -/
def Lf (h : ℕ) : P3 := X 1 - C (mh h) * X 0 + C (mh h ^ 2) * X 2

/-- Intersection of lines `i` and `j`. -/
def ipt (i j : ℕ) : Fin 3 → ℤ := ![mh i + mh j, mh i * mh j, 1]

theorem Lf_ipt (h i j : ℕ) : eval (ipt i j) (Lf h) = (mh i - mh h) * (mh j - mh h) := by
  simp [Lf, ipt]; ring

theorem mh_pos (h : ℕ) : 0 < mh h := by unfold mh; positivity

theorem mh_inj {a b : ℕ} (h : mh a = mh b) : a = b := by
  unfold mh at h
  have h' : (4 : ℕ) ^ (a + 1) = 4 ^ (b + 1) := by exact_mod_cast h
  have := Nat.pow_right_injective (by norm_num : 2 ≤ 4) h'
  omega

theorem mh_sq (h : ℕ) : mh h = (2 ^ (h + 1)) ^ 2 := by
  unfold mh; rw [← pow_mul, mul_comm, pow_mul]; norm_num

theorem ipt_eq (i j : ℕ) : ipt i j = ![mh i + mh j, (2 ^ (i + 1) * 2 ^ (j + 1)) ^ 2, 1] := by
  rw [ipt, mh_sq i, mh_sq j]; congr 1; congr 1; ring

theorem eval_prod_Lf (s : Finset ℕ) (i j : ℕ) :
    eval (ipt i j) (∏ h ∈ s, Lf h) = ∏ h ∈ s, (mh i - mh h) * (mh j - mh h) := by
  rw [map_prod]; exact Finset.prod_congr rfl (fun h _ => Lf_ipt h i j)

end

end SurfaceCore
