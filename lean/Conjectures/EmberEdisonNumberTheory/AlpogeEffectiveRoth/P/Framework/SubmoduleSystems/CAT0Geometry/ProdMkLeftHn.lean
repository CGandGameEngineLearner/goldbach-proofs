module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace RadialMetricAction
variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {n n' x y z : X}
theorem matrixIdentity_21 (h : n ⊞₂ n' = 0) : radius n' = radius n ∧ conePairing n n' = -radius n ^ 2 ∧ dist n n' = 2 * radius n := by
  have h₁ : radius n' = radius n := by rw [← distIdentity_4 n n', h, radius]
  have h₂ : conePairing n n' = -radius n ^ 2 := by
    have := powEqMatrix n n'
    rw [h, h₁, valueEqZero_8] at this
    linarith
  refine ⟨h₁, h₂, ?_⟩
  rw [← pow_left_inj₀ dist_nonneg (mul_nonneg zero_le_two (valueNonneg n)) two_ne_zero, integrableOnEqIoi, h₁, h₂]
  ring
theorem valueEqZero_68 (h : radius n' = radius n) (h' : conePairing n n' ≤ -radius n ^ 2) : n ⊞₂ n' = 0 := by
  have h₁ : radius (n ⊞₂ n') ^ 2 ≤ 0 := by rw [powEqMatrix, h]; linarith
  exact iffDistEqZeroDistIdentity.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h₁ (sq_nonneg _)))
theorem valueEqZero_12 (h : n ⊞₂ n' = 0) (a : ℝ≥0) : a • n ⊞₂ a • n' = 0 := by rw [← boxIdentity, h, valueEqZero_10]
theorem matrixNonpos_2 (h : n ⊞₂ n' = 0) (z : X) : conePairing z n + conePairing z n' ≤ 0 := by simpa [h] using matrixBound z n n'
theorem IdealIndRenameBindData.symm (h : IdealIndRenameBindData n n' z) : IdealIndRenameBindData n' n z := (add_comm _ _).trans h
theorem evalIff_2 (n n' : X) : IdealIndRenameBindData n n' 0 := by simp [IdealIndRenameBindData]
theorem matrixIdentitySmul (h : n ⊞₂ n' = 0) : IdealIndRenameBindData n n' n := by simp [IdealIndRenameBindData, matrixEqPow, (matrixIdentity_21 h).2.1]
theorem IdealIndRenameBindData.smul (hz : IdealIndRenameBindData n n' z) (a : ℝ≥0) : IdealIndRenameBindData n n' (a • z) := by
  rw [IdealIndRenameBindData, matrixIdentity_4, matrixIdentity_4, ← mul_add, hz, mul_zero]
theorem IdealIndRenameBindData.stepCondition (hz : IdealIndRenameBindData n n' z) (a : ℝ≥0) : IdealIndRenameBindData (a • n) (a • n') z := by
  rw [IdealIndRenameBindData, matrixIdentity_2, matrixIdentity_2, ← mul_add, hz, mul_zero]
theorem IdealIndRenameBindData.box (h : n ⊞₂ n' = 0) (hx : IdealIndRenameBindData n n' x) (hy : IdealIndRenameBindData n n' y) : IdealIndRenameBindData n n' (x ⊞₂ y) := by
  have h₁ := matrixBound n x y
  have h₂ := matrixBound n' x y
  rw [matrixIdentity n, matrixIdentity n, matrixIdentity n] at h₁
  rw [matrixIdentity n', matrixIdentity n', matrixIdentity n'] at h₂
  exact le_antisymm (matrixNonpos_2 h _) (by linarith [hx.ge, hy.ge])
theorem isClosedInProof_6 (n n' : X) : IsClosed {z | IdealIndRenameBindData n n' z} :=
  isClosed_eq ((continuousGtMatrix.comp (.prodMk_left n)).add (continuousGtMatrix.comp (.prodMk_left n'))) continuous_const
theorem isClosedProjIdentity (h : n ⊞₂ n' = 0) : IsCompleteCAT0.IsClosedConvexNonempty {z | IdealIndRenameBindData n n' z} :=
  ⟨isClosedInProof_6 n n', projIdentity_7 (fun a _ hx => IdealIndRenameBindData.smul hx a) fun _ hx _ hy => IdealIndRenameBindData.box h hx hy, 0, evalIff_2 n n'⟩
theorem IdealIndRenameBindData.matrixIdentity_15 (h : n ⊞₂ n' = 0) (hx : IdealIndRenameBindData n n' x) (hy : IdealIndRenameBindData n n' y) :
    conePairing n (x ⊞₂ y) = conePairing n x + conePairing n y := by
  have h₁ := matrixBound n' x y
  have h₂ := matrixNonpos_2 h (x ⊞₂ y)
  rw [matrixIdentity n', matrixIdentity n', matrixIdentity n'] at h₁
  refine le_antisymm ?_ (matrixBound n x y)
  rw [matrixIdentity n, matrixIdentity n, matrixIdentity n]
  linarith [hx.ge, hy.ge]
theorem IdealIndRenameBindData.equivEqZero (h : n ⊞₂ n' = 0) (hx : IdealIndRenameBindData n n' x) : x ⊞₂ n ⊞₂ n' = x := by
  obtain ⟨hn, hi, -⟩ := matrixIdentity_21 h
  have h₁ : radius (x ⊞₂ n ⊞₂ n') ^ 2 = radius x ^ 2 := by
    rw [powEqMatrix, powEqMatrix, matrixIdentity _ n', IdealIndRenameBindData.matrixIdentity_15 ((boxMidIdentityEq n' n).trans h) hx.symm (matrixIdentitySmul h).symm,
      matrixIdentity n', matrixIdentity n', hn, hi]
    linarith [hx.ge, hx.le]
  have h₂ := matrixBound x (x ⊞₂ n) n'
  have h₃ := matrixBound x x n
  have h₄ : dist x (x ⊞₂ n ⊞₂ n') ^ 2 ≤ 0 := by
    rw [matrixEqPow] at h₃
    rw [integrableOnEqIoi, h₁]
    linarith [hx.ge]
  exact (eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h₄ (sq_nonneg _)))).symm
theorem IdealIndRenameBindData.matrixBound (h : n ⊞₂ n' = 0) (hx : IdealIndRenameBindData n n' x) (hz : IdealIndRenameBindData n n' z) :
    conePairing z (x ⊞₂ n) = conePairing z x + conePairing z n := by
  have h₁ := RadialMetricAction.matrixBound z (x ⊞₂ n) n'
  rw [hx.equivEqZero h] at h₁
  exact le_antisymm (by linarith [hz.ge]) (RadialMetricAction.matrixBound z x n)
theorem IdealIndRenameBindData.distBound (h : n ⊞₂ n' = 0) (hx : IdealIndRenameBindData n n' x) (hy : IdealIndRenameBindData n n' y) :
    dist (x ⊞₂ n) (y ⊞₂ n) = dist x y := by
  have h₁ := RadialMetricAction.distBound x n y n
  have h₂ := RadialMetricAction.distBound (x ⊞₂ n) n' (y ⊞₂ n) n'
  rw [hx.equivEqZero h, hy.equivEqZero h] at h₂
  rw [dist_self, add_zero] at h₁ h₂
  exact le_antisymm h₁ h₂
theorem IdealIndRenameBindData.elimInProof (h : n ⊞₂ n' = 0) (hx : IdealIndRenameBindData n n' x) (hy : IdealIndRenameBindData n n' y) : x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) := by
  have hn : radius (x ⊞₂ y ⊞₂ n) ^ 2 = radius (x ⊞₂ (y ⊞₂ n)) ^ 2 := by
    rw [powEqMatrix, powEqMatrix, powEqMatrix, powEqMatrix, matrixIdentity _ n, hx.matrixIdentity_15 h hy, hy.matrixBound h hx,
      matrixIdentity n, matrixIdentity n]
    ring
  refine wIdentity (le_of_sq_le_sq hn.le (valueNonneg _)) ?_
  have h₁ := RadialMetricAction.matrixBound (x ⊞₂ y ⊞₂ n) y n
  have h₂ : ∀ z, conePairing z x + conePairing z y + conePairing z n ≤ conePairing (x ⊞₂ y ⊞₂ n) z := fun z => by
    rw [matrixIdentity _ z]
    linarith [RadialMetricAction.matrixBound z (x ⊞₂ y) n, RadialMetricAction.matrixBound z x y]
  have hx' := h₂ x
  have hy' := h₂ y
  have hn' := h₂ n
  rw [matrixEqPow] at hx' hy' hn'
  rw [matrixIdentity y x] at hy'
  rw [matrixIdentity n x, matrixIdentity n y] at hn'
  rw [powEqMatrix, powEqMatrix, hy.matrixBound h hx]
  linarith
theorem IdealIndRenameBindData.addIdentity_25 (h : n ⊞₂ n' = 0) (hx : IdealIndRenameBindData n n' x) (a b : ℝ≥0) :
    x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n ∧ x ⊞₂ (a + b) • n ⊞₂ b • n' = x ⊞₂ a • n := by
  have ha := (matrixIdentitySmul h).smul a
  have h₁ : x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n := by
    rw [(hx.stepCondition b).elimInProof (valueEqZero_12 h b) (ha.stepCondition b), addIdentity_5]
  exact ⟨h₁, by rw [← h₁, ((hx.box h ha).stepCondition b).equivEqZero (valueEqZero_12 h b)]⟩
theorem matrixIdentityHnEq {m m' : X} (h : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (h₁ : IdealIndRenameBindData n n' m) (h₂ : IdealIndRenameBindData n n' m') :
    (m ⊞₂ n) ⊞₂ (m' ⊞₂ n') = 0 ∧ ∀ z, IdealIndRenameBindData n n' z → IdealIndRenameBindData m m' z → IdealIndRenameBindData (m ⊞₂ n) (m' ⊞₂ n') z := by
  have h' : n' ⊞₂ n = 0 := (boxMidIdentityEq n' n).trans h
  obtain ⟨hn, hi, -⟩ := matrixIdentity_21 h
  obtain ⟨hn', hi', -⟩ := matrixIdentity_21 hm
  have h₃ : conePairing m n + conePairing m' n = 0 := by
    rw [matrixIdentity m, matrixIdentity m', ← h₁.matrixIdentity_15 h h₂, hm, matrixEqZero]
  have e₁ : conePairing m n + conePairing m n' = 0 := h₁
  have e₂ : conePairing m' n + conePairing m' n' = 0 := h₂
  have hsq : radius (m' ⊞₂ n') ^ 2 = radius (m ⊞₂ n) ^ 2 := by
    rw [powEqMatrix, powEqMatrix, hn, hn']
    linarith
  refine ⟨valueEqZero_68 ((pow_left_inj₀ (valueNonneg _) (valueNonneg _) two_ne_zero).1 hsq) (le_of_eq ?_),
    fun z hz hz' => ?_⟩
  · rw [h₂.symm.matrixBound h' (h₁.box h (matrixIdentitySmul h)).symm, matrixIdentity _ m', matrixIdentity _ n', h₁.matrixBound h h₂,
      h₁.symm.matrixIdentity_15 h' (matrixIdentitySmul h).symm, powEqMatrix, matrixIdentity m' m, matrixIdentity n' m, matrixIdentity n' n, hi, hi']
    linarith
  · rw [IdealIndRenameBindData, h₁.matrixBound h hz, h₂.symm.matrixBound h' hz.symm]
    linarith [hz.ge, hz.le, hz'.ge, hz'.le]
end RadialMetricAction

end ArithmeticProofFramework
