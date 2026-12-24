import Conjectures.CenterManuscripts.MazurCompositeExclusions.ExceptionalProducts
import Conjectures.CenterManuscripts.MazurCompositeExclusions.TwoIsogenyMultiples
import Conjectures.CenterManuscripts.MazurCompositeExclusions.TwoTorsionNormalization

open scoped WeierstrassCurve.Affine

namespace MazurTorsion.Kubert

open TwoIsogeny
open TwoTorsionNormalization

private lemma targetOrigin_addOrderOf
    (a b : ℚ) [(sourceCurve a b).IsElliptic] :
    addOrderOf (targetOrigin a b) = 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply addOrderOf_eq_prime
  · simpa only [two_nsmul] using targetOrigin_add_self a b
  · exact targetOrigin_ne_zero a b

theorem no_rational_point_of_order_twenty
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Q : E.toAffine.Point) :
    addOrderOf Q ≠ 20 := by
  intro hQ
  let T : E.toAffine.Point := (10 : ℕ) • Q
  have hTorder : addOrderOf T = 2 := by
    dsimp only [T]
    rw [addOrderOf_nsmul' Q (by norm_num), hQ]
    norm_num
  obtain ⟨D⟩ :=
    TwoTorsionNormalization.exists_data_of_order_two E T hTorder
  letI := D.source_isElliptic
  let Q₀ := D.sourcePullback Q
  have hQ₀order : addOrderOf Q₀ = 20 := by
    dsimp only [Q₀]
    rw [D.addOrderOf_sourcePullback, hQ]
  have hmid :
      (10 : ℕ) • Q₀ = sourceOrigin D.a D.b := by
    dsimp only [Q₀]
    apply D.nsmul_sourcePullback_eq_sourceOrigin
    rfl
  obtain ⟨C, hCorder, hindependent⟩ :=
    exists_order_ten_image_independent Q₀ hQ₀order hmid
  obtain ⟨f, hf⟩ :=
    IndependentCyclicGenerators.exists_embedding
      (targetOrigin D.a D.b) C
      (targetOrigin_addOrderOf D.a D.b) 10 hCorder
      hindependent
  exact
    (forbidsEmbedding_zmod_two_prod_ten
      (targetCurve D.a D.b)) f hf

theorem no_rational_point_of_order_twenty_four
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Q : E.toAffine.Point) :
    addOrderOf Q ≠ 24 := by
  intro hQ
  let T : E.toAffine.Point := (12 : ℕ) • Q
  have hTorder : addOrderOf T = 2 := by
    dsimp only [T]
    rw [addOrderOf_nsmul' Q (by norm_num), hQ]
    norm_num
  obtain ⟨D⟩ :=
    TwoTorsionNormalization.exists_data_of_order_two E T hTorder
  letI := D.source_isElliptic
  let Q₀ := D.sourcePullback Q
  have hQ₀order : addOrderOf Q₀ = 24 := by
    dsimp only [Q₀]
    rw [D.addOrderOf_sourcePullback, hQ]
  have hmid :
      (12 : ℕ) • Q₀ = sourceOrigin D.a D.b := by
    dsimp only [Q₀]
    apply D.nsmul_sourcePullback_eq_sourceOrigin
    rfl
  obtain ⟨C, hCorder, hindependent⟩ :=
    exists_order_twelve_image_independent Q₀ hQ₀order hmid
  obtain ⟨f, hf⟩ :=
    IndependentCyclicGenerators.exists_embedding
      (targetOrigin D.a D.b) C
      (targetOrigin_addOrderOf D.a D.b) 12 hCorder
      hindependent
  exact
    (forbidsEmbedding_zmod_two_prod_twelve
      (targetCurve D.a D.b)) f hf

theorem rationalPoint_addOrderOf_ne_twenty
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Q : (E⁄ℚ).Point) :
    addOrderOf Q ≠ 20 := by
  haveI : (E⁄ℚ).IsElliptic :=
    inferInstanceAs (E.map (algebraMap ℚ ℚ)).IsElliptic
  exact no_rational_point_of_order_twenty (E⁄ℚ) Q

theorem rationalPoint_addOrderOf_ne_twenty_four
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Q : (E⁄ℚ).Point) :
    addOrderOf Q ≠ 24 := by
  haveI : (E⁄ℚ).IsElliptic :=
    inferInstanceAs (E.map (algebraMap ℚ ℚ)).IsElliptic
  exact no_rational_point_of_order_twenty_four (E⁄ℚ) Q

end MazurTorsion.Kubert
