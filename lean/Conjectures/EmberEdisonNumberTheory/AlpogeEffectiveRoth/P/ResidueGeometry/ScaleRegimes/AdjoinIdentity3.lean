import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.LamIsRat
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.TowerStepDistances.SubmoduleBound3
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SitesLam2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.TowerStepDistances.SubmoduleBound2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.LamIsRat2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.AdjoinIdentity

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
variable [Arithmetic.ScaleRegime.subringInProof]
open RadialMetricAction
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.Arithmetic.ScaleRegime.arithmeticInProof_23 {s : Sc} {𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s} {x} {z ε ε' D D' : ℝ} (h : Arithmetic.ScaleRegime.IsRatValuationIdentityCondition d 𝒮 x z ε D) (hε : ε ≤ ε')
    (hD : D ≤ D') : Arithmetic.ScaleRegime.IsRatValuationIdentityCondition d 𝒮 x z ε' D' := fun L hL =>
  let ⟨y, hy, hl⟩ := h L hL
  ⟨y, hy.mono le_rfl hD, hl.mono hε hε⟩
variable (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.Arithmetic.ScaleRegime.injectiveIdentity_2
    [Arithmetic.ScaleRegime.Bd (n : ℝ)] [Arithmetic.ScaleRegime.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s) x (y : A.M.F) (L : MixedSampleSpace → ℤ) (z ς e ε D : ℝ),
    (∀ p, Eqv (x p) ∧ Le (x p) (entropyFiltration (𝒮 p).W)) → s.logSubIff n C₀ ≤ z → MeasureUniformOnCondition s.J z L → IsRat d y ((Arithmetic.ScaleRegime.sumIffAeval s) + 1) D →
    Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ς e y x L → ς ≤ ε → e + s.tiImpl 1 ≤ ε → Arithmetic.ScaleRegime.IsRatValuationIdentityCondition d 𝒮 x z ε D := by
  filter_upwards [Arithmetic.ScaleRegime.arithmeticSubIff_8 (A := A) (n := n) h₀ 1 (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.arithmeticSubIff_7 n (C₀ := C₀) (by omega)]
    with s isOpenMemTarget mulEqCard 𝒮 x y L z ς e ε D hx hz hL hy hl renamingInProof_10 he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g,
    (isOpenMemTarget 𝒮 ς e _ x _ L' hx (mulEqCard z L' hz hL') hg (hl.g (fun p => (hx p).1) hL.detLog g)).mono renamingInProof_10 he⟩
theorem _root_.Arithmetic.ScaleRegime.lamBound_28 (C₁ : ℕ)
    [Arithmetic.ScaleRegime.Bd (n : ℝ)] [Arithmetic.ScaleRegime.Bd (C₀ : ℝ)] [Arithmetic.ScaleRegime.Bd (C : ℝ)] (hAddLeArithmetic : 30 * C₁ + 79 ≤ Arithmetic.ScaleRegime.subringInProof.be) : ∃ C' : ℕ, C' = 30 * C₁ + 77 ∧ (∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s) (j : ℕ) (α z ς e ε D : ℝ) (L : MixedSampleSpace → ℤ)
    (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n → α ∈ Set.Icc (0 : ℝ) 1 → s.logSubIff n C₀ ≤ z → MeasureUniformOnCondition s.J z L →
    IsRat d w (s.lam ^ C₁) D → D ≤ 2 * s.J ^ 2 → (EvalGtNcardCondition ς fun p => dist (A.reduceFiltration p.1 w) ((𝒮 p).evalEqZero_2 (u p)) ≤ e) →
    (∀ p E, FilterPrimesPrimesCondition s E L → dist (projFixedByStabilizer L (u p)) ((𝒮 p).T.ValuationMvPolynomialCondition j α E) ≤ s.tiImpl 1) →
    ς + s.tiImpl 1 ≤ ε → e + 4 * s.tiImpl 1 ≤ ε → ε ≤ 1 / 2 →
    Arithmetic.ScaleRegime.IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.ValuationMvPolynomialCondition j α) z ε (D + s.lam ^ C')) := by
  obtain ⟨C', hArithmetic_2, hproj⟩ := Arithmetic.ScaleRegime.bLeIsRat (n := n) hA h₀ (C₁ + 1) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hproj,
    Arithmetic.ScaleRegime.arithmeticSubIff_3 (n := n) hA h₀ 1 (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.injectiveIdentity_2 (n := n) hA h₀,
    Arithmetic.ScaleRegime.arithmeticSubIff_7 n (C₀ := C₀) (by omega),
    Arithmetic.ScaleRegime.antitoneStrictBound,
    Arithmetic.ScaleRegime.arithmeticSubIff_2,
    Arithmetic.ScaleRegime.powBoundInProof_19 n 0 1 (Arithmetic.ScaleRegime.xLeSubring_2 (n : ℝ)),
    Arithmetic.ScaleRegime.cLeLam 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))]
    with s hproj hSupIdentity htrImpl mulEqCard ⟨_, erImpl, pos, anti⟩ hw hn hl 𝒮 j α z ς e ε D L w u hj hα hz hL logHeightLeNum hD isOpenMemTarget hu renamingInProof_10 he hε
  clear hAddLeArithmetic hArithmetic_2
  have tiImpl : s.tiImpl (C₁ + 1) ≤ s.tiImpl 1 := anti (by omega)
  have hw₀ : 0 ≤ windowMass (Arithmetic.ScaleRegime.subringMembership s) := by linarith [hw.hLe_7, hw.pos]
  obtain ⟨w', hRationalPointUnivCard, -, hred⟩ := hproj 𝒮 L w _ D u hL.detLog logHeightLeNum (pow_le_pow_right₀ hl (by omega)) hD
  have lift : Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 (ς + s.tiImpl 1) (e + 2 * s.tiImpl 1) w' (fun p => (𝒮 p).T.ValuationMvPolynomialCondition j α) L :=
    (isOpenMemTarget.depGt hred).mono (by linarith) fun p ⟨h₁, h₂⟩ E hE => by
      have h₃ := hu p E hE
      rw [← (𝒮 p).distIdentity_8] at h₃
      linarith [dist_triangle (A.reduceFiltration p.1 w') ((𝒮 p).evalEqZero_2 (projFixedByStabilizer L (u p))) ((𝒮 p).evalEqZero_2 ((𝒮 p).T.ValuationMvPolynomialCondition j α E))]
  have unit : √(n * windowMass (Arithmetic.ScaleRegime.subringMembership s)) ≤ 1 := by
    have h₁ : (Arithmetic.ScaleRegime.erImpl s) 1 ≤ 1 := by simpa [Arithmetic.ScaleRegime.erImpl] using erImpl (Nat.zero_le 1)
    have h₂ : n * windowMass (Arithmetic.ScaleRegime.subringMembership s) ≤ n * (Arithmetic.ScaleRegime.erImpl s) 2 := by gcongr; exact hw.expBound_2
    rw [pow_zero, mul_one] at hn
    exact Real.sqrt_le_one.2 (by linarith)
  obtain ⟨y, hy, hlift⟩ := hSupIdentity 𝒮 _ _ _ _ w' _ L (fun p E hE => ⟨((𝒮 p).T.toNNRealEqPow j hj α hα E hE).1,
    (mulBoundInProof_12 _ hj hα hw₀ hE).trans unit, ((icc_5 _ hj hα).isCentered E hE).eNNRealLeBall⟩) (mulEqCard z L hz hL) (by linarith)
    (by linarith [pos 1]) hRationalPointUnivCard lift
  exact htrImpl 𝒮 _ y L z _ _ ε _ (fun p => ⟨(icc_5 _ hj hα).eqv, loLe _ hj hα⟩) hz hL hy hlift renamingInProof_10 (by linarith)
end ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
