module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.MatrixEqZero
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegrableMeasurableEquiv

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 RealValuedLattice
namespace BinaryForms
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

namespace OfLeAddMulLipschitzWithTheory

theorem submonoidEndEqZero (s : OnePoint K) (z : M.F) : submonoidEnd_2.isIntegralToSubring s z (⊥ : submonoidEnd_2 Λ M) = 0 := by
  rw [← submonoidEnd_2.subEqBot_7, submonoidEnd_2.matrixIdentity_50, L2Filtration.botEqZero, matrixEqZero_2]
theorem submonoidEndIdentity_2 (s : OnePoint K) (z : M.F) : submonoidEnd_2.isIntegralToSubring s z (⊤ : submonoidEnd_2 Λ M) = z.firstMoment := by
  rw [← submonoidEnd_2.subEqTop_4, submonoidEnd_2.matrixIdentity_50, L2Filtration.topIdentity_3]
theorem submonoidEndIdentity (s : OnePoint K) (z : M.F) (x : submonoidEnd_2 Λ M) : submonoidEnd.isIntegralToSubring s z (L2Filtration.ofLatticeElement x) = submonoidEnd_2.isIntegralToSubring s z x :=
  L2Filtration.stepIocEq (submonoidEndEqZero s z) x
theorem mulIdentity_37 (s : OnePoint K) (z : M.F) (a : ℝ≥0) (ξ : submonoidEnd Λ M) : submonoidEnd.isIntegralToSubring s z (a • ξ) = a * submonoidEnd.isIntegralToSubring s z ξ :=
  L2Filtration.mulIdentity_265 (submonoidEndEqZero s z) a ξ

omit [Infinite K] in
def stepFin (c : SaturatedFiltration M) (a : ℝ) (ha : 0 < a) : SaturatedFiltration M where
  step b := c.step (b / a)
  fin := c.fin.subset (range_subset_iff.2 fun _ => mem_range_self _)
  deg _ := c.deg _
  anti _ _ h := c.anti (div_le_div_of_nonneg_right h ha.le)
  left b := by
    obtain ⟨ε, hε, h⟩ := c.left (b / a)
    refine ⟨ε * a, mul_pos hε ha, fun t ht => h _ ⟨?_, div_le_div_of_nonneg_right ht.2 ha.le⟩⟩
    rw [lt_div_iff₀ ha, sub_mul, div_mul_cancel₀ _ ha.ne']
    exact ht.1
  low := c.low.elim fun b h => ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', h]⟩
  high := c.high.elim fun b h => ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', h]⟩

theorem stepFinIdentity (c : SaturatedFiltration M) {a : ℝ≥0} (ha : 0 < a) (f : ℕ) :
    (stepFin c a ha).submonoidEnd_3 Λ f = a • c.submonoidEnd_3 Λ f :=
  L2Filtration.ext (funext fun b => (L2Filtration.stepBoundInProof ha.ne' (c.submonoidEnd_3 Λ f) b).symm)

omit [Infinite K] in
def stepConst (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) : SaturatedFiltration M where
  step a := if a ≤ 0 then SaturatedFamily.const ⊤ else if a ≤ 1 then 𝔟 else SaturatedFamily.const ⊥
  fin := (toFinite {SaturatedFamily.const ⊤, 𝔟, SaturatedFamily.const ⊥}).subset (range_subset_iff.2 fun a => by split_ifs <;> simp)
  deg a := by split_ifs; exacts [(SaturatedFamily.constEqZero _).1, h, (SaturatedFamily.constEqZero _).1]
  anti a b hab := by
    have top : ∀ 𝔠 : SaturatedFamily M, 𝔠 ≤ SaturatedFamily.const ⊤ := fun 𝔠 e => le_top.trans (SaturatedFamily.constEqTop e).ge
    have bot : ∀ 𝔠 : SaturatedFamily M, SaturatedFamily.const ⊥ ≤ 𝔠 := fun 𝔠 e => (SaturatedFamily.constEqBot_2 e).le.trans bot_le
    dsimp only
    split_ifs <;> first | exact top _ | exact bot _ | exact le_rfl | linarith
  left a := by
    rcases le_or_gt a 0 with h₀ | h₀
    · exact ⟨1, one_pos, fun t ht => by rw [ite_eq_left h₀, ite_eq_left (ht.2.trans h₀)]⟩
    rcases le_or_gt a 1 with h₁ | h₁
    · refine ⟨a, h₀, fun t ht => ?_⟩
      rw [ite_eq_right h₀.not_ge, ite_eq_left h₁, ite_eq_right (by linarith [ht.1]), ite_eq_left (ht.2.trans h₁)]
    · refine ⟨a - 1, sub_pos.2 h₁, fun t ht => ?_⟩
      rw [ite_eq_right h₀.not_ge, ite_eq_right h₁.not_ge, ite_eq_right (by linarith [ht.1]),
        ite_eq_right (by linarith [ht.1])]
  low := ⟨0, ite_eq_left le_rfl⟩
  high := ⟨2, by rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]⟩

theorem stepConstEqSubmonoidEnd (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) (f : ℕ) :
    (stepConst 𝔟 h).submonoidEnd_3 Λ f = L2Filtration.ofLatticeElement (submonoidEnd_2.gen Λ f 𝔟 h) := by
  refine submonoidEnd.submonoidEndStepEq _ _ fun s => L2Filtration.ext (funext fun a => ?_)
  change SaturatedFamily.fiber (if a ≤ 0 then SaturatedFamily.const ⊤ else if a ≤ 1 then 𝔟 else SaturatedFamily.const ⊥) _ =
    ((L2Filtration.ofLatticeElement (submonoidEnd_2.gen Λ f 𝔟 h)).step a).1 s
  rw [L2Filtration.stepEqBot_2]
  split_ifs
  exacts [(SaturatedFamily.constEqS ..).trans (submonoidEnd_2.submonoidEndEqTop s).symm, rfl, (SaturatedFamily.constEqS ..).trans (submonoidEnd_2.submonoidEndEqBot s).symm]

variable (c c' : SaturatedFiltration M) (f : ℕ) (s : OnePoint K) (z z' : M.F)

omit [Infinite K] in
private theorem matrixNeZero_3 : (toZeroMatrix s).det ≠ 0 := by rw [matrixEqOne_2]; exact one_ne_zero
omit [Infinite K] in
private theorem starPos : (0 : ℝ) < Λ.Q f := NNReal.coe_pos.2 (Λ.starPos f)

private theorem subIdentity_13 : c.isIntegralToSubring (toZeroMatrix (Λ.down f s)) (Λ.Q f • z) = Λ.Q f * submonoidEnd.isIntegralToSubring s z (c.submonoidEnd_3 Λ f) := by
  rw [SaturatedFiltration.constSubmonoidEndEq, mul_div_cancel₀ _ (starPos f).ne']

private theorem matrixIdentitySqrtSqEq : √(c.limUnderCofinite c) = radius (c.submonoidEnd_3 Λ f) := by
  rw [← SaturatedFiltration.matrixIdentity_123 (Λ := Λ) c c f, matrixEqPow, Real.sqrt_sq (valueNonneg _)]

private theorem distIdentity_122 : c.matrixStep c' = dist (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f) := by
  rw [SaturatedFiltration.matrixStep, ← SaturatedFiltration.matrixIdentity_123 (Λ := Λ) c c f, ← SaturatedFiltration.matrixIdentity_123 (Λ := Λ) c' c' f,
    ← SaturatedFiltration.matrixIdentity_123 (Λ := Λ) c c' f, matrixEqPow, matrixEqPow, ← integrableOnEqIoi, Real.sqrt_sq dist_nonneg]

private theorem negOneSmulNegNeZeroEq : c.fiber (onePointMatrix (toZeroMatrix (Λ.down f s))) = (c.submonoidEnd_3 Λ f).ringHomBound s := by
  rw [SaturatedFiltration.matrixTendstoNhdsUniqueEq]
  rcases onePointAddNegEqZeroEq (Λ.down f s) with e | e
  · rw [e]
  · refine L2Filtration.ext (funext fun a => ?_)
    rw [e, ← neg_one_smul K]
    exact (c.step a).matrixMatrixIdentityEq _ (neg_ne_zero.2 one_ne_zero)

private theorem tendstoGtMatrix_22 :
    Tendsto (fun v : OnePoint K => conePairing z (c.fiber (homogeneousCoords v))) cofinite (𝓝 (conePairing (submonoidEnd.coeffEqSupport Λ z) (c.submonoidEnd_3 Λ f))) := by
  have := (submonoidEnd.tendstoGtMatrix (submonoidEnd.coeffEqSupport Λ z) (c.submonoidEnd_3 Λ f)).comp
    (Function.LeftInverse.injective (Λ.sIdentity_7 f)).tendsto_cofinite
  simpa only [Function.comp_def, submonoidEnd.zIdentity_3, SaturatedFiltration.matrixTendstoNhdsUniqueEq, Λ.sIdentity_7] using this

theorem piFiniteIccLe : submonoidEnd.isIntegralToSubring s z (c.submonoidEnd_3 Λ f) + conePairing (submonoidEnd.coeffEqSupport Λ z') (c.submonoidEnd_3 Λ f) ≤ submonoidEnd.isIntegralToSubring s (z ⊞₂ z') (c.submonoidEnd_3 Λ f) := by
  have := c.addBound_8 (matrixNeZero_3 (Λ.down f s)) (Λ.Q f • z) (Λ.Q f • z') (tendstoGtMatrix_22 (Λ := Λ) c f _)
  rw [← boxIdentity, subIdentity_13, subIdentity_13, submonoidEnd.matrixLintegralCongrEq, matrixIdentity_4, ← mul_add] at this
  exact le_of_mul_le_mul_left this (starPos f)

theorem matrixBound_46 : submonoidEnd.isIntegralToSubring s z (c.submonoidEnd_3 Λ f) ≤ conePairing z ((c.submonoidEnd_3 Λ f).ringHomBound s) := by
  have := c.matrixBound_3 (matrixNeZero_3 (Λ.down f s)) (Λ.Q f • z)
  rw [subIdentity_13, negOneSmulNegNeZeroEq, matrixIdentity_4] at this
  exact le_of_mul_le_mul_left this (starPos f)

theorem subLeDist_14 : (submonoidEnd.isIntegralToSubring s z (c.submonoidEnd_3 Λ f) - submonoidEnd.isIntegralToSubring s z' (c.submonoidEnd_3 Λ f)) -
    (submonoidEnd.isIntegralToSubring s z (c'.submonoidEnd_3 Λ f) - submonoidEnd.isIntegralToSubring s z' (c'.submonoidEnd_3 Λ f)) ≤ dist z z' * dist (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f) := by
  have := c.subLeDist_7 (matrixNeZero_3 (Λ.down f s)) c' (Λ.Q f • z) (Λ.Q f • z')
  rw [subIdentity_13, subIdentity_13, subIdentity_13, subIdentity_13, RadialMetricAction.distIdentity, distIdentity_122 (Λ := Λ) c c' f, ← mul_sub, ← mul_sub, ← mul_sub,
    mul_assoc] at this
  exact le_of_mul_le_mul_left this (starPos f)

theorem subLeDist_17 : submonoidEnd.isIntegralToSubring s z (c.submonoidEnd_3 Λ f) - submonoidEnd.isIntegralToSubring s z' (c.submonoidEnd_3 Λ f) ≤ dist z z' * radius (c.submonoidEnd_3 Λ f) := by
  have := c.subLeDist (matrixNeZero_3 (Λ.down f s)) (Λ.Q f • z) (Λ.Q f • z')
  rw [subIdentity_13, subIdentity_13, RadialMetricAction.distIdentity, matrixIdentitySqrtSqEq (Λ := Λ) c f, ← mul_sub, mul_assoc] at this
  exact le_of_mul_le_mul_left this (starPos f)

theorem subIdentityMulLeftCommGt : IsGeodesicallyConcave fun z => submonoidEnd.isIntegralToSubring s z (c.submonoidEnd_3 Λ f) := fun z z' t ht => by
  have := c.leOfTendstoOfTendstoConstMul (matrixNeZero_3 (Λ.down f s)) (Λ.Q f • z) (Λ.Q f • z') t ht
  rw [← RadialMetricAction.isometrySmulClosureEq _ _ _ ht, subIdentity_13, subIdentity_13, subIdentity_13, mul_left_comm, mul_left_comm t, ← mul_add] at this
  exact le_of_mul_le_mul_left this (starPos f)

theorem matrixLeSub_3 : conePairing (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f) - √(dist z z' ^ 2 + radius (c.submonoidEnd_3 Λ f) ^ 2 -
    2 * (submonoidEnd.isIntegralToSubring s z' (c.submonoidEnd_3 Λ f) - submonoidEnd.isIntegralToSubring s z (c.submonoidEnd_3 Λ f))) * radius (c'.submonoidEnd_3 Λ f) ≤
      submonoidEnd.isIntegralToSubring s z' (c'.submonoidEnd_3 Λ f) - submonoidEnd.isIntegralToSubring s z (c'.submonoidEnd_3 Λ f) := by
  have := (stepFin c (Λ.Q f) (Λ.starPos f)).matrixLeGam (matrixNeZero_3 (Λ.down f s)) c' (Λ.Q f • z) (Λ.Q f • z')
  rw [subIdentity_13, subIdentity_13, subIdentity_13, subIdentity_13, matrixIdentitySqrtSqEq (Λ := Λ) c' f, ← SaturatedFiltration.matrixIdentity_123 (Λ := Λ) _ _ f,
    ← SaturatedFiltration.matrixIdentity_123 (Λ := Λ) _ _ f, stepFinIdentity c (Λ.starPos f), mulIdentity_37, mulIdentity_37, matrixEqPow, valuationIdentity_3,
    matrixIdentity_4, RadialMetricAction.distIdentity] at this
  have root : ∀ d n u v : ℝ, √((Λ.Q f * d) ^ 2 + (Λ.Q f * n) ^ 2 - 2 * (Λ.Q f * (Λ.Q f * u) - Λ.Q f * (Λ.Q f * v))) =
      Λ.Q f * √(d ^ 2 + n ^ 2 - 2 * (u - v)) := fun d n u v => by
    rw [← Real.sqrt_sq (starPos (Λ := Λ) f).le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (starPos f).le]
    congr 1
    ring
  rw [root, mul_assoc, ← mul_sub, ← mul_sub] at this
  exact le_of_mul_le_mul_left this (starPos f)

end OfLeAddMulLipschitzWithTheory
end BinaryForms
end ArithmeticProofFramework
