import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitBoundsAssembly.ExportDepth

namespace ExplicitBounds.EffectiveInequalities.RationalAbc
open Arithmetic

private lemma depthSizeBound (j : ℕ) (hj : 2 ≤ j) : 4 ≤ depthSize j ∧ 86 * j + 11 ≤ 11 *
    (2 * depthSize j + 5) := by
  unfold depthSize
  omega

private lemma depthBound_4 (j : ℕ) (hj : 2 ≤ j) : 16 ≤ depth j :=
  calc 16 = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ depthSize j := Nat.pow_le_pow_right (by norm_num) (depthSizeBound j hj).1

private lemma sizeDepthLeSize (j : ℕ) : (injOnDistinct j + 2) ^ 3 * (sizeDepth j + 1) ≤ size j := by
  unfold size minSize
  omega

theorem depthBoundDepth : DepthSizeDepthCondition := by
  intro j hj
  have hL := (depthSizeBound j hj).2
  have hm := depthBound_4 j hj
  have heightLeFinrank := sizeDepthLeSize j
  have hs : 289 ≤ (depth j + 1) ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IsFirstStageAdmissible sizeDepth depthSizeSize mvPolynomialIdentity injOnDistinct
    generalize (depth j + 1) ^ 2 = s at hs ⊢
    generalize 2 * depthSize j + 5 = t at hL ⊢
    have key : j * (3092 * s + 1) ≤ 396 * s * t := by nlinarith
    nlinarith [key]
  · unfold mvPolynomialIdentity
    omega
  · have hr : 3 * injOnDistinct j + 5 ≤ (injOnDistinct j + 2) ^ 3 := by
      generalize injOnDistinct j = r
      have h4 : 2 ^ 2 ≤ (r + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      calc 3 * r + 5 ≤ 2 ^ 2 * (r + 2) := by norm_num; omega
        _ ≤ (r + 2) ^ 2 * (r + 2) := Nat.mul_le_mul_right _ h4
        _ = (r + 2) ^ 3 := by ring
    have : (injOnDistinct j + 2) ^ 3 ≤ (injOnDistinct j + 2) ^ 3 * (sizeDepth j + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  · have hN : depth j + 1 ≤ sizeDepth j + 1 := by
      unfold sizeDepth mvPolynomialIdentity
      nlinarith
    have : sizeDepth j + 1 ≤ (injOnDistinct j + 2) ^ 3 * (sizeDepth j + 1) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega

end ExplicitBounds.EffectiveInequalities.RationalAbc
