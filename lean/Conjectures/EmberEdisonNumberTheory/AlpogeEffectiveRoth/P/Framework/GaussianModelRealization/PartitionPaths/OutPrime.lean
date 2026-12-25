module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.ArithmeticAction

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
namespace DupNamespaceIsDenseTheory
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {ι ι' : ℕ ↪ ℕ}

theorem rangeIdentity_13 {n : ℕ} {d : FpSpace p} (hd : IsSupportedBelow p n d) :
    linearForm p ι d = fun ω => ∑ α : Fin n, d α * coordVar p (ι α) ω := funext fun ω => by
  rw [linearForm, Finsupp.sum_of_support_subset _ hd _ (by simp), Finset.sum_range]
theorem atTopInProof_20 (d : FpSpace p) : ∀ᶠ n in atTop, IsSupportedBelow p n d :=
  (eventually_gt_atTop (d.support.sup id)).mono fun _ hn _ hl =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt hn)
omit [Fact p.Prime] in
theorem disjointInProof_9 {s : Finset ℕ} {I : Finset MixedAlphabetIndex} (h : ∀ l ∈ s, coordIndex p (ι l) ∉ I) :
    Disjoint (cardLeMul p ι s) I := Finset.disjoint_left.2 (Finset.forall_mem_image.2 h)
omit [Fact p.Prime] in
theorem iNotMem_3 (ι : ℕ ↪ ℕ) (I : Finset MixedAlphabetIndex) : ∀ᶠ l in atTop, coordIndex p (ι l) ∉ I := by
  have inj : Function.Injective fun l => coordIndex p (ι l) := fun _ _ h => ι.injective (congrArg Prod.snd h)
  exact Nat.cofinite_eq_atTop ▸ inj.tendsto_cofinite.eventually I.eventually_cofinite_notMem

theorem isUnitLeMul (ι : ℕ ↪ ℕ) {n : ℕ} {B : FamElimInrDepNilData} {E : Fin n → MixedSampleSpace → ZMod p} (hE : IsUniformLocal fun ω α => E α ω)
    (hB : B.Is fun ω α => E α ω) : ∃ g : mixedRenamingGroup,
      (∀ d, IsSupportedBelow p n d → moveVar g (linearForm p ι d) = fun ω => ∑ α : Fin n, d α * E α ω) ∧
        g • negCoordinateFiltration W (cardLeMul p ι (Finset.range n)) = B.existsCharZeroIsAlgClosed W := by
  obtain ⟨g, hg, evalEqFderiv⟩ := FamElimInrDepNilData.mvPolynomialEqAlgOfSize logHeightLeLog hB hE (Fin.valEmbedding.trans ι)
  refine ⟨g, fun d hd => ?_, ?_⟩
  · simp only [rangeIdentity_13 hd, ← hg]
    rfl
  · rw [← FamElimInrDepNilData.subIdentityBackEq evalEqFderiv, FamElimInrDepNilData.existsCharZeroIsAlgClosed]
    congr 2
    ext m
    simp [cardLeMul, Fin.exists_iff]

theorem dIdentity_5 {d : FpSpace p} (hd : d ≠ 0) : ∃ g : eventuallyFixingGL p, g.1 (e p 0) = d := by
  obtain ⟨φ, fin, h₁, h₂⟩ : ∃ φ : FpDual p, (∀ᶠ n in atTop, φ (e p n) = 0) ∧ φ (e p 0) = 1 ∧ φ d ≠ 0 := by
    by_cases h : d 0 = 0
    · obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hd
      have : l ≠ 0 := fun e => hl (e ▸ h)
      refine ⟨coordFunctional p 0 + coordFunctional p l, (eventually_gt_atTop l).mono fun n hn => ?_, by simp [e, coordFunctional, this],
        by simpa [coordFunctional, h] using hl⟩
      simp [e, coordFunctional, hn.ne, hn.ne_zero.symm]
    · exact ⟨coordFunctional p 0, (eventually_gt_atTop 0).mono fun n hn => by simp [e, coordFunctional, hn.ne], by simp [e, coordFunctional], h⟩
  let f : FpSpace p →ₗ[ZMod p] FpSpace p := LinearMap.id + φ.smulRight (d - e p 0)
  let f' : FpSpace p →ₗ[ZMod p] FpSpace p := LinearMap.id - φ.smulRight ((φ d)⁻¹ • (d - e p 0))
  have inv : f ∘ₗ f' = LinearMap.id ∧ f' ∘ₗ f = LinearMap.id := by
    constructor <;>
    · refine LinearMap.ext fun x => ?_
      simp only [f, f', LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply, map_add, map_sub, LinearMap.map_smul, h₁]
      match_scalars <;> field_simp <;> ring
  refine ⟨⟨LinearEquiv.ofLinearMap f f' inv.1 inv.2, fin.mono fun n hn => ?_⟩, ?_⟩
  · exact show f (e p n) = e p n by simp [f, hn]
  · exact show f (e p 0) = d by simp [f, h₁]

theorem constIndicatorBase : IsBoundedWeight p 1 := IsBoundedWeight.const 1

variable [W.IsDense]
def outPrime (W : ResidueGaussianGeometry p) [W.IsDense] (ι : ℕ ↪ ℕ) : WeightedProjectiveModel p W.M where
  M₀ := W.M
  mass := W.mass
  a := arithmeticActionImpl W ι
  X := rootIff_2 W ι
  B := (measurableSetEqIoc W.mass (rootIff_2 W ι)).some
  φ := SubmoduleSystem.Hom.idImpl _
  rank_app _ _ _ := rfl
theorem outPrimeIdentity_2 {d : FpSpace p} (hd : d ≠ 0) : (outPrime W ι).F 1 d = entropyFiltration W (linearForm p ι d) := (outPrime W ι).allIdentity hd
theorem outPrimeEqForms {φ : FpDual p} (h₀ : φ ≠ 0) {s : Finset ℕ} (hs : LowStepFtopData s φ) :
    (outPrime W ι).H 1 φ = formsInProof_2 W ι s φ := ((outPrime W ι).rangeIdentity_17 (hs.cofiniteEqAtTopEventuallyCofinite h₀)).trans (rangeSInfIdentity hs)

variable {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ)
include hγ
theorem outPrimeIdentity_3 (g : eventuallyFixingGL p) {d : FpSpace p} (hd : d ≠ 0) : supportEqAlgebraMap ι g • (outPrime W ι).F γ d = (outPrime W ι).F γ (g.1 d) := by
  rw [WeightedProjectiveModel.F, WeightedProjectiveModel.F, dite_eq_left hγ, dite_eq_left hγ]
  exact ((outPrime W ι).B.ofWeight ⟨γ, hγ⟩).smul_F g d hd

theorem submoduleMatrixOutPrime {d₀ : FpSpace p} (h₀ : d₀ ≠ 0) : IsFixedByStabilizer (linearForm p ι d₀) ((outPrime W ι).F γ d₀) := fun g hg => by
  obtain ⟨I, hI⟩ := g.2
  obtain ⟨i, hi, signIdentity⟩ :=
    ((atTopInProof_20 d₀).and (eventually_forall_ge_atTop.2 (iNotMem_3 (p := p) ι I))).exists
  refine (outPrime W ι).pullIffPullMem (submoduleSubmoduleMatrixMem {g}) i d₀ h₀ hi (fun c d hd hl => ?_) (fun φ hφ hInjectiveEqMvPolynomial => ?_) hγ g rfl
  · rintro g rfl
    have ne : c • d₀ + d ≠ 0 := fun h => by
      obtain ⟨l, mem⟩ := Finsupp.support_nonempty_iff.2 hd
      have zero : d₀ l = 0 := Finsupp.notMem_support_iff.1 fun h => (Finset.mem_range.1 (hi h)).not_ge (hl l mem)
      exact Finsupp.mem_support_iff.1 mem (by simpa [zero] using DFunLike.congr_fun h l)
    have fix : moveVar g (linearForm p ι d) = linearForm p ι d :=
      Renaming.zIdentity_2 hI (disjointInProof_9 fun l mem => signIdentity l (hl l mem)).symm (dependsOnInProof_8 subset_rfl)
    rw [outPrimeIdentity_2 ne]
    refine submoduleMatrix_3 (locInProof_8 _) g (funext fun ω => ?_)
    simp only [formEqSym, mulEqMvPolynomial]
    exact congrArg₂ (c * · + ·) (congrFun hg ω) (congrFun fix ω)
  · rintro g rfl
    obtain ⟨n, hn⟩ := (atTopRange hφ).exists
    have existsComputableEffectiveCase : LowStepFtopData (Finset.Ico i n) φ := fun l hl =>
      (lt_or_ge l i).elim (hInjectiveEqMvPolynomial l) fun h => hn l (by simpa [h] using hl)
    rw [outPrimeEqForms hφ.1 existsComputableEffectiveCase]
    exact formsInProof_3 _ φ g I hI (disjointInProof_9 fun l hl => signIdentity l (Finset.mem_Ico.1 hl).1)

omit hγ in
theorem dNeTendsto (W : ResidueGaussianGeometry p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : ∃ g : ℕ → mixedRenamingGroup,
    (∀ d, ∀ᶠ n in atTop, moveVar (g n) (linearForm p ι d) = linearForm p ι' d) ∧ ∀ γ, IsBoundedWeight p γ → ∀ d, d ≠ 0 →
      Tendsto (fun n => g n • (outPrime W ι).F γ d) atTop (𝓝 ((outPrime W ι').F γ d)) := by
  choose g hg neg using fun n =>
    isUnitLeMul (W := W) ι (coordGt logHeightLeLog (Fin.valEmbedding.trans ι')) (rangeImageGtCoord ι' (logHeightLeLog (p := p)) n)
  have carry : ∀ n d, IsSupportedBelow p n d → moveVar (g n) (linearForm p ι d) = linearForm p ι' d := fun n d hd =>
    (hg n d hd).trans (rangeIdentity_13 hd).symm
  refine ⟨g, fun d => (atTopInProof_20 d).mono fun n => carry n d, fun γ hγ => ?_⟩
  refine ((outPrime W ι).toLinearMapMembership (outPrime W ι') (tendstoGtAtTop_15 g) 1 0 (fun d hd => ?_) (fun φ hφ _ => ?_) hγ).1
  · have h₀ : d ≠ 0 := fun h => hd (by simp [h, IsSupportedBelow])
    refine tendsto_const_nhds.congr' ((atTopInProof_20 d).mono fun n hn => ?_)
    exact (outPrimeIdentity_2 h₀).trans (by simp only [outPrimeIdentity_2 h₀, locIdentity _ (locInProof_8 d), carry n d hn])
  · refine tendsto_const_nhds.congr' ((atTopRange hφ).mono fun n hn => ?_)
    refine (outPrimeEqForms hφ.1 hn).trans ?_
    have : moveVar (g n) (formsImpl ι (hyp (Finset.range n) φ)) = formsImpl ι' (hyp (Finset.range n) φ) :=
      funext fun ω => funext fun d => congrFun (carry n d.1 d.2.1) ω
    simp only [outPrimeEqForms hφ.1 hn, formsEqLoc, this, neg]
    exact congrArg (_ ⊞₂ ·) (one_smul _ _).symm

omit hγ in
theorem outPrimeIdentity (W : ResidueGaussianGeometry p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : (outPrime W ι).m = (outPrime W ι').m := by
  obtain ⟨g, -, lim⟩ := dNeTendsto W ι ι'
  have h₀ : e p 0 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  refine Measure.ext fun I hI => ?_
  have coneAckMembershipNe := (constIndicatorBase (p := p)).indicatorInProof hI
  have statement_eq_proof_type := (continuousGtMatrix.tendsto _).comp ((lim _ coneAckMembershipNe _ h₀).prodMk_nhds (lim 1 constIndicatorBase _ h₀))
  have mass : ∀ ι, conePairing ((outPrime W ι).F (I.indicator 1) (e p 0)) ((outPrime W ι).F 1 (e p 0)) = (outPrime W ι).m.real I :=
    fun ι => by
      rw [WeightedProjectiveModel.matrixEqIntegral _ coneAckMembershipNe constIndicatorBase h₀, ← integral_indicator_one hI]
      refine integral_congr_ae (.of_forall fun μ => ?_)
      by_cases h : μ ∈ I <;> simp [h]
  simp only [Function.comp_def, matrixIdentity_11, mass] at statement_eq_proof_type
  exact (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).1
    (tendsto_nhds_unique tendsto_const_nhds statement_eq_proof_type)

theorem outPrimeEqLoc (ι ι' : ℕ ↪ ℕ) {d : FpSpace p} (hd : d ≠ 0) :
    (outPrime W ι').F γ d = locInProof_3 (linearForm p ι (e p 0)) ((outPrime W ι).F γ (e p 0)) (linearForm p ι' d) := by
  have h₀ : e p 0 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  have fix := submoduleMatrixOutPrime (W := W) (ι := ι) hγ h₀
  obtain ⟨h, rfl⟩ := dIdentity_5 hd
  obtain ⟨g, carry, lim⟩ := dNeTendsto W ι ι'
  rw [← outPrimeIdentity_3 hγ h h₀, ← locIdentity_11, ← (eqvEqY (linearIndependentUniqueIffLinear h₀) fix).1 _ _ (linearIndependentUniqueIffLinear h₀)]
  refine congrArg _ (tendsto_nhds_unique (lim γ hγ _ h₀) (tendsto_const_nhds.congr' ?_))
  filter_upwards [carry (e p 0)] with n hn
  rw [← hn, locIdentity_6 fix]
end DupNamespaceIsDenseTheory

end ArithmeticProofFramework.ResidueGeometry
