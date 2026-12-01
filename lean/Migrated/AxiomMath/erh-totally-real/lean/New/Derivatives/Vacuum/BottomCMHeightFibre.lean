import Lib.Shimura.Uniformisation.LieChartDerivative
import New.Derivatives.Vacuum.BottomCMEmbeddingMean
import New.Derivatives.Vacuum.BottomCMModelDimension
import New.Derivatives.Vacuum.YuanZhangMarkedBridge

/-!
# The geometric bottom height from the vacuum complex fibre

An order-linear realization of the vacuum CM torus on an integral abelian
scheme determines carbon-4's entire bottom model family. Differentiating
the exponential proves the required Lie polynomials. The exact analytic
height formula consequently has just one geometric height on its left.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Arakelov
open scoped Classical
namespace ERH.BottomCMModelFamily

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (P : Parameters k)
  {K : Type} [Field K] [NumberField K] (η : K →+* ℂ)
  {A : Over (Spec (of (𝓞 K)))} [IsAbelianScheme A] [ModuleObj (𝓞 P.F) A]
  {X : Over (Spec (of ℂ))} [New.AddObj X] [ModuleObj (𝓞 P.F) X]
  {p : (Over.map (complexBase η)).obj X ⟶ A}
  (hp : IsGroupBaseChange (R := 𝓞 P.F) (complexBase η) p)
  (u : Uniformisation X (↥P.vacuumBottomCMType.val → ℂ))
  (hu : ∀ (a : 𝓞 P.F) w, u.expMap (fun i ↦ i.val (a : P.F) * w i) = a • u.expMap w)
  {κ : Type} [Finite κ] {N : LineBundle A.left κ} (hN : N.IsProjEmbedding A.hom)


include hp hu in
/-- A generic chart for the order action with the vacuum CM characteristic
polynomial, obtained from the specified exponential on the complex fibre. -/
theorem vacuumLieType_of_dimension (hd : SmoothOfRelativeDimension (Module.finrank ℚ k) A.hom) :
    ∃ (V : A.left.Opens) (z : Fin (Module.finrank ℚ k) → Γ(A.left, V))
      (m : 𝓞 P.F → Matrix (Fin (Module.finrank ℚ k)) (Fin (Module.finrank ℚ k)) (of K)),
      IsLieChart A (genericBase K) V z m ∧ ∀ a : 𝓞 P.F, ((m a).map η).charpoly =
        ∏ i : ↥P.vacuumBottomCMType.1, (Polynomial.X - Polynomial.C (i.1 (a : P.F))) := by
  obtain ⟨V, z, m, hm⟩ := exists_isLieChart (O := 𝓞 P.F) hd (genericBase K)
  refine ⟨V, z, m, hm (φ := 𝟙 (of K)) (by simp), ?_⟩
  let T (a : 𝓞 P.F) := Matrix.diagonal fun i : ↥P.vacuumBottomCMType.1 ↦ i.1 (a : P.F)
  let F (a : 𝓞 P.F) := (T a).toLin'.toContinuousLinearMap
  have he (a : 𝓞 P.F) (w) : u.expMap (F a w) = a • u.expMap w := by
    refine Eq.trans (congrArg u.expMap (funext fun i ↦ ?_)) (hu a w)
    exact Matrix.mulVec_diagonal _ _ i
  obtain ⟨D, _, hD⟩ := u.exists_lieChartDerivative he (hm (specMap_comp_genericBase η)) hp
    (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, P.card_bottomCMType_val])
  intro a
  have hconj : D.conj (T a).toLin' = ((m a).map η).toLin' := by
    apply LinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := D.surjective v
    simpa [LinearEquiv.conj_apply, F, Matrix.toLin'_apply] using hD a w
  rw [← Matrix.charpoly_toLin', ← hconj, D.charpoly_conj, Matrix.charpoly_toLin',
    Matrix.charpoly_diagonal]

include hp u hu hN in
/-- The projective integral model gives the dimension required in the
vacuum characteristic-polynomial comparison. -/
theorem vacuumLieType_of_uniformisation :
    ∃ (V : A.left.Opens) (z : Fin (Module.finrank ℚ k) → Γ(A.left, V))
      (m : 𝓞 P.F → Matrix (Fin (Module.finrank ℚ k)) (Fin (Module.finrank ℚ k)) (of K)),
      IsLieChart A (genericBase K) V z m ∧ ∀ a : 𝓞 P.F, ((m a).map η).charpoly =
        ∏ i : ↥P.vacuumBottomCMType.1, (Polynomial.X - Polynomial.C (i.1 (a : P.F))) :=
  vacuumLieType_of_dimension P η hp u hu (by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, P.card_bottomCMType_val]
      using smoothOfRelativeDimension_of_complexFibre hN hp u)

/-- The same integral model at all the bottom CM types, using its vacuum
uniformisation for its CM type at the original embedding. -/
def ofVacuumFibre : ERH.BottomCMModelFamily P :=
  ofVacuumModel P η hN (by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, P.card_bottomCMType_val]
      using smoothOfRelativeDimension_of_complexFibre hN hp u)
    (vacuumLieType_of_uniformisation P η hp u hu hN)

/-- The distinguished embedding at the vacuum type is exactly the one used
to realize the given complex fibre. -/
theorem ofVacuumFibre_embK_vacuum :
    (ofVacuumFibre P η hp u hu hN).embK P.vacuumBottomCMType = η := by
  change (orbitRepresentative P P.vacuumBottomCMType).toRingHom.comp η = η
  rw [orbitRepresentative_vacuum]
  rfl

/-- Each reading is the actual stable geometric height of the input scheme. -/
theorem ofVacuumFibre_height (Φ : P.BottomCMType) :
    (ofVacuumFibre P η hp u hu hN).height Φ = faltingsHeight A := rfl

/-- On this physical orbit the receiver's averaged-height assertion is
equivalent to the exact zero-derivative formula for the one integral model. -/
theorem yuanZhangAveraged_ofVacuumFibre_iff :
    ERH.YuanZhangAveraged P (ofVacuumFibre P η hp u hu hN).height ↔
      faltingsHeight A = -(1 / 2 : ℝ) * (logDeriv P.completedQuadL 0).re -
        (Module.finrank ℚ k : ℝ) / 4 * (Real.eulerMascheroniConstant + Real.log (4 * Real.pi)) := by
  let M := ofVacuumFibre P η hp u hu hN
  have hmean : (∑ Φ, M.height Φ) / (Fintype.card P.BottomCMType : ℝ) = faltingsHeight A := by
    rw [← M.avgOverComplexEmbsOf_typeAtEmbedding M.height]
    exact avgOverComplexEmbsOf_const K (faltingsHeight A)
  constructor
  · intro h
    exact hmean.symm.trans (h.avg_eq.trans (ERH.yuanZhangAveraged_rhs_eq_completedLogDeriv_zero P))
  · intro h
    exact M.yuanZhangAveraged_of_completedLogDeriv_zero (fun _ _ ↦ rfl) (hmean.trans h)

include hp u hu hN in
/-- Apply the resulting averaged height to the receiver's marked scale table
at stage `s`. The source equality is stated directly on the integral scheme
whose vacuum fibre was used to construct the family. -/
theorem scaleMean_of_vacuumFibre (s : ℕ)
    (hheight : faltingsHeight A = -(1 / 2 : ℝ) * (logDeriv P.completedQuadL 0).re -
      (Module.finrank ℚ k : ℝ) / 4 * (Real.eulerMascheroniConstant + Real.log (4 * Real.pi)))
    {L : IntermediateField ℚ ℂ} [NumberField L] (μ : (L →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (hconst : ∀ i j : P.Φ s, avgOverComplexEmbs L (fun e ↦ μ e i) =
      avgOverComplexEmbs L (fun e ↦ μ e j))
    (hdet : ∑ i : P.Φ s, avgOverComplexEmbs L (fun e ↦ μ e i) =
      2 * (Module.finrank P.F (P.E s) : ℝ) * faltingsHeight A + ERH.MarkedCotangent.stageDiscrCorrection P s)
    (i : P.Φ s) : avgOverComplexEmbs L (fun e ↦ μ e i) = -Real.log (P.bigOmega s) :=
  ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight P s
    (ofVacuumFibre P η hp u hu hN) ((yuanZhangAveraged_ofVacuumFibre_iff P η hp u hu hN).2 hheight)
    μ hconst hdet i

end ERH.BottomCMModelFamily
