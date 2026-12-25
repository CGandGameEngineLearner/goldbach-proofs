import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.Arithmetic
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

section

noncomputable section

namespace ExplicitBounds.AbsNormFinrankPosTheory

open NumberField

theorem abcStatementIdentity_5 (F : Type) [Field F] [NumberField F] (y : F) :
    AbcStatement.ht (y + 1) ≤ AbcStatement.ht y + Real.log 2 ∧ AbcStatement.ht (2 * y) ≤ AbcStatement.ht y + Real.log 2 ∧
      AbcStatement.ht y⁻¹ = AbcStatement.ht y ∧ AbcStatement.ht (y ^ 2) = 2 * AbcStatement.ht y ∧
      AbcStatement.ht (-y) = AbcStatement.ht y := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := mod_cast Module.finrank_pos
  have mapDomainEqDegree : ((Height.totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F :=
    mod_cast totalWeight_eq_finrank F
  have h2 : Height.logHeight₁ (2 : F) ≤ Module.finrank ℚ F * Real.log 2 := by
    have := Height.logHeight₁_add_le (1 : F) 1
    rw [Height.logHeight₁_one, mapDomainEqDegree] at this
    norm_num at this ⊢
    linarith
  have h1 := Height.logHeight₁_add_le y (1 : F)
  rw [Height.logHeight₁_one, mapDomainEqDegree] at h1
  have h3 := Height.logHeight₁_mul_le (2 : F) y
  have key (a b : ℝ) (h : a ≤ Module.finrank ℚ F * Real.log 2 + b) :
      a / Module.finrank ℚ F ≤ b / Module.finrank ℚ F + Real.log 2 := by
    rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
    linarith
  unfold AbcStatement.ht
  rw [Height.logHeight₁_inv, Height.logHeight₁_pow, Height.logHeight₁_neg]
  exact ⟨key _ _ (by linarith), key _ _ (by linarith), rfl, by push_cast; ring, rfl⟩

private theorem abcStatementBound_13 {F : Type} [Field F] [NumberField F] (y : F) :
    AbcStatement.ht (2 * (1 + y)⁻¹ - 1) ≤ AbcStatement.ht y + 3 * Real.log 2 := by
  obtain ⟨A, -, -, -, -⟩ := abcStatementIdentity_5 F y
  obtain ⟨-, -, B, -, -⟩ := abcStatementIdentity_5 F (y + 1)
  obtain ⟨-, C, -, -, -⟩ := abcStatementIdentity_5 F (y + 1)⁻¹
  obtain ⟨-, -, -, -, D⟩ := abcStatementIdentity_5 F (2 * (y + 1)⁻¹)
  obtain ⟨E, -, -, -, -⟩ := abcStatementIdentity_5 F (-(2 * (y + 1)⁻¹))
  obtain ⟨-, -, -, -, G⟩ := abcStatementIdentity_5 F (-(2 * (y + 1)⁻¹) + 1)
  have e : 2 * (1 + y)⁻¹ - 1 = -(-(2 * (y + 1)⁻¹) + 1) := by rw [add_comm y]; ring
  calc AbcStatement.ht (2 * (1 + y)⁻¹ - 1) = AbcStatement.ht (-(2 * (y + 1)⁻¹) + 1) := e ▸ G
    _ ≤ AbcStatement.ht (2 * (y + 1)⁻¹) + Real.log 2 := D ▸ E
    _ ≤ AbcStatement.ht (y + 1) + Real.log 2 + Real.log 2 := by
      gcongr
      exact B ▸ C
    _ ≤ AbcStatement.ht y + Real.log 2 + Real.log 2 + Real.log 2 := by gcongr
    _ = AbcStatement.ht y + 3 * Real.log 2 := by ring

theorem abcStatementBound_9 {F : Type} [Field F] [NumberField F] (X : F) (hX : X ≠ -1) :
    2 * AbcStatement.ht X - 5 ≤ AbcStatement.ht (explicitBounds_57 X) ∧ AbcStatement.ht (explicitBounds_57 X) ≤ 2 * AbcStatement.ht X + 5 := by
  have hX1 : 1 + X ≠ 0 := fun h => hX (eq_neg_of_add_eq_zero_right h)
  have differentiableOnEqExp : 7 * Real.log 2 < 5 := by linarith [Real.log_two_lt_d9]
  set Y := 2 * (1 + X)⁻¹ - 1 with hAlgebraMapEqAeval
  have hXY : 2 * (1 + Y)⁻¹ - 1 = X := by
    rw [hAlgebraMapEqAeval, add_sub_cancel]
    field_simp
    ring
  have hContinuousEqBy : explicitBounds_57 X = -(Y ^ 2) + 1 := by
    rw [explicitBounds_57, hAlgebraMapEqAeval]
    field_simp
    ring
  have hY := abcStatementBound_13 Y
  rw [hXY] at hY
  have hX' := abcStatementBound_13 X
  rw [← hAlgebraMapEqAeval] at hX'
  obtain ⟨-, -, -, hsq, -⟩ := abcStatementIdentity_5 F Y
  obtain ⟨U1Impl, -, -, -, -⟩ := abcStatementIdentity_5 F (-(Y ^ 2))
  obtain ⟨-, -, -, -, U2Impl⟩ := abcStatementIdentity_5 F (Y ^ 2)
  obtain ⟨Vleft, -, -, -, -⟩ := abcStatementIdentity_5 F (-explicitBounds_57 X)
  obtain ⟨-, -, -, -, Vright⟩ := abcStatementIdentity_5 F (explicitBounds_57 X)
  rw [← hContinuousEqBy, U2Impl, hsq] at U1Impl
  rw [show -explicitBounds_57 X + 1 = Y ^ 2 by rw [hContinuousEqBy]; ring, Vright, hsq] at Vleft
  have lin (a b c : ℝ) (hab : a ≤ b + 3 * Real.log 2) (hba : b ≤ a + 3 * Real.log 2)
      (hcb : c ≤ 2 * b + Real.log 2) (hbc : 2 * b ≤ c + Real.log 2) :
      2 * a - 5 ≤ c ∧ c ≤ 2 * a + 5 := by
    constructor <;> linarith
  exact lin _ _ _ hY hX' U1Impl Vleft

end ExplicitBounds.AbsNormFinrankPosTheory
