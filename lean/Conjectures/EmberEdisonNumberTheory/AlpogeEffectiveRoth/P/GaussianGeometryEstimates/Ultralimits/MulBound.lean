module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.Isomorphic
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.IsBigOCompTendsto
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.FilterIdentity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits

open RadialMetricAction IsBigOReflAsymptoticsTheory
namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)
variable {σ τ : Type} [Fintype σ] [Fintype τ]
theorem bothLamGt [DecidableEq σ] {Z : σ → submoduleProjectiveVarieties} {E E'} (h : R.FilterPrimesPrimesCondition Z E) (h' : R.FilterPrimesPrimesCondition Z E') (a) :
    S.CondSuccCondition (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  have both := S.lamInProof_3.and (h.1.and h'.1)
  induction a using Pi.single_induction with
  | zero =>
    exact isLittleOZeroMono (both.mono fun p hp => (valueEqZero_87 hp.1 hp.2.1).trans (valueEqZero_87 hp.1 hp.2.2).symm)
  | add a b ha hb =>
    exact ((isLittleOZeroMono (both.mono fun p hp => hp.1.add _ a b hp.2.1)).trans (matrixInProof_149 ha hb)).trans
      (isLittleOZeroMono (both.mono fun p hp => (hp.1.add _ a b hp.2.2).symm))
  | single q t =>
    exact ((isLittleOZeroMono (both.mono fun p hp => singleIdentity_23 hp.1 hp.2.1 q t)).trans
      (rootFilterPrimesGt (h.comp (only q.1)) (h'.comp (only q.1)) _)).trans
      (isLittleOZeroMono (both.mono fun p hp => (singleIdentity_23 hp.1 hp.2.2 q t).symm))

private theorem polynomialIdentityEqRes [DecidableEq σ] {Z : σ → submoduleProjectiveVarieties} {E} (hE : R.FilterPrimesPrimesCondition Z E) {x : S.X} {a}
    (h : S.KillingFormToSubmoduleCondition x fun p => S.ζ p (E p) a) (g : ProjectiveVarietiesImpl) :
    S.KillingFormToSubmoduleCondition (g • x) fun p => S.ζ p (fun α => moveVar (g p.1) (E p α)) a :=
  (h.valuationStrictBound g).congr (isLittleOZeroMono ((S.lamInProof_3.and hE.1).mono fun p hp => hp.1.zMod_5 _ a (g p.1) hp.2))

theorem singleGt_2 {Z : submoduleProjectiveVarieties} {z} (h : R.MeasureUniformOnCondition Z z) (j : Fin R.n) : ∃ x : S.X, S.D x ≤ (j + 1) * S.κ * R.logHeightLeFinrank_2 z ∧
    ∀ E, R.FilterPrimesPrimesCondition (fun _ : Unit => Z) E → S.KillingFormToSubmoduleCondition x fun p => S.ζ p (E p) (Pi.single ((), j) 1) := by
  obtain ⟨L, y, E₀, hL, adm, height, hat, isOpenMemTarget⟩ := S.lift z (h.2.1 ()) j
  obtain ⟨x, rep⟩ := filterIdentity_2 adm hat.1 isOpenMemTarget
  obtain ⟨g, hg⟩ := UltrafilterFilterAtTopUniformOnData.existsProjectiveVarietiesReal hL.1 h.1 (UltrafilterFilterAtTopUniformOnData.LocMeasureCondition_2.monoValueNonneg hL h)
  refine ⟨g • x, (S.antisymmInvSmulSmulEq g x).trans_le ((S.csInfLeInlConditionLe rep).trans height), fun E hE => ?_⟩
  exact (S.polynomialIdentityEqRes hat ⟨y, rep, isOpenMemTarget⟩ g).congr (S.bothLamGt ((hat.smul hL.1 g).fIdentityIsBigO hg) hE _)

private theorem overIdentity [DecidableEq σ] {Z : σ → submoduleProjectiveVarieties} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.MeasureUniformOnCondition (Z α) (z α)) {E} (hE : R.FilterPrimesPrimesCondition Z E) (a : σ × Fin R.n → ℝ≥0) :
    ∃ x : S.X, S.D x ≤ ∑ q, a q * ((q.2 + 1) * S.κ * R.logHeightLeFinrank_2 (z q.1)) ∧ S.KillingFormToSubmoduleCondition x fun p => S.ζ p (E p) a := by
  have both := S.lamInProof_3.and hE.1
  induction a using Pi.single_induction with
  | zero =>
    refine ⟨0, ?_, polynomialIdentityEqZero.congr (isLittleOZeroMono (both.mono fun p hp => (valueEqZero_87 hp.1 hp.2).symm))⟩
    simpa using (S.natAbsEqMul_2 0 0).le
  | add a b ha hb =>
    obtain ⟨x, hx, submatrixInProof⟩ := ha
    obtain ⟨y, hy, ry⟩ := hb
    refine ⟨x ⊞ y, (S.addBound_47 x y).trans ((add_le_add hx hy).trans_eq ?_),
      (submatrixInProof.box ry).congr (isLittleOZeroMono (both.mono fun p hp => (hp.1.add _ a b hp.2).symm))⟩
    simp only [Pi.add_apply, NNReal.coe_add, add_mul (a _ : ℝ), Finset.sum_add_distrib]
  | single q t =>
    obtain ⟨x, hx, submatrixInProof⟩ := S.singleGt_2 (h q.1) q.2
    refine ⟨t • x, ?_, ((submatrixInProof _ (hE.comp (only q.1))).smul t).congr (isLittleOZeroMono (both.mono fun p hp => ?_))⟩
    · rw [S.natAbsEqMul_2, Finset.sum_eq_single q (fun r _ hr => by simp [hr]) (by simp), Pi.single_eq_same]
      exact mul_le_mul_of_nonneg_left hx t.coe_nonneg
    · rw [← singleIdentity_23 hp.1 hp.2 q 1, ← hp.1.smul _ t _ hp.2, ← Pi.single_smul, smul_eq_mul, mul_one]

omit [Fintype σ] in
private theorem locInProof_43 {Z : σ → submoduleProjectiveVarieties} (h : ∀ α, ∃ z, R.MeasureUniformOnCondition (Z α) z) (α : σ) (i : ℕ) : Loc (Z α i) :=
  (h α).choose_spec.1 () i

theorem overIdentityUnfoldGt [DecidableEq σ] {Z : σ → submoduleProjectiveVarieties} (h : ∀ α, ∃ z, R.MeasureUniformOnCondition (Z α) z) {E} (hE : R.FilterPrimesPrimesCondition Z E) (a) :
    S.KillingFormToSubmoduleCondition (S.K Z a) fun p => S.ζ p (E p) a := by
  obtain ⟨x, -, hx⟩ := S.overIdentity (fun α => (h α).choose_spec) hE a
  unfold K
  split_ifs with good
  · obtain ⟨E', hEImpl, red⟩ := good.2.choose_spec
    exact red.congr (S.bothLamGt (subsingletonElimInProof_3 _ _ hEImpl) hE a)
  · exact absurd ⟨locInProof_43 h, x, E, subsingletonElimInProof_3 _ _ hE, hx⟩ good

private theorem aEqZero_7 {Z : σ → submoduleProjectiveVarieties} (hi : ¬ R.MeasureUniformOnCondition_2 Z) (a) : S.K Z a = 0 :=
  dite_eq_right fun ⟨l, _, _, hE, _⟩ => hi (@UltrafilterFilterAtTopUniformOnData.FilterPrimesPrimesCondition.primesIffFIdentity _ _ _ (_) _ _ hE l)

theorem combIdentity_2 [DecidableEq σ] (Z : σ → submoduleProjectiveVarieties) (h : ∀ α, ∃ z, R.MeasureUniformOnCondition (Z α) z) (hi : R.MeasureUniformOnCondition_2 Z) :
    ∃ c : CombAddIdentityMatrixCombData S.X (σ × Fin R.n) (cardEqT σ R.n S.κ), c.comb = S.K Z := by
  obtain ⟨E, hE⟩ := UltrafilterFilterAtTopUniformOnData.zModLePow (locInProof_43 h) hi
  have both := S.lamInProof_3.and hE.1
  have red := S.overIdentityUnfoldGt h hE
  refine ⟨⟨S.K Z, fun a b => ?_, fun t a => ?_, fun a b => ?_⟩, rfl⟩
  · exact ((red _).congr (isLittleOZeroMono (both.mono fun p hp => hp.1.add _ a b hp.2))).isomorphicImpl
      ((red a).box (red b))
  · exact ((red _).congr (isLittleOZeroMono (both.mono fun p hp => hp.1.smul _ t a hp.2))).isomorphicImpl ((red a).smul t)
  · exact tendsto_nhds_unique ((red a).tendstoGtLim (red b)) (tendstoGtMatrix_12 hE.1 a b)
theorem locLamGt (Z : σ → submoduleProjectiveVarieties) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0) (h : ∀ α, ∃ z, R.MeasureUniformOnCondition (Z α) z)
    (hi : R.MeasureUniformOnCondition_2 Z) (ha : ∀ p, p.1 ∉ Set.range e → a p = 0) :
    S.K Z a = S.K (Z ∘ e) fun p => a (e p.1, p.2) := by
  classical
  obtain ⟨E, hE⟩ := UltrafilterFilterAtTopUniformOnData.zModLePow (locInProof_43 h) hi
  exact ((S.overIdentityUnfoldGt h hE a).congr (isLittleOZeroMono ((S.lamInProof_3.and hE.1).mono fun p hp =>
    hp.1.sub _ e a hp.2 ha))).isomorphicImpl (S.overIdentityUnfoldGt (fun β => h (e β)) (hE.comp e) _)
theorem impSmulGt (Z : σ → submoduleProjectiveVarieties) (g : ProjectiveVarietiesImpl) (a) (h : ∀ α, ∃ z, R.MeasureUniformOnCondition (Z α) z) :
    g • S.K Z a = S.K (fun α => g • Z α) a := by
  classical
  have h' : ∀ α, ∃ z, R.MeasureUniformOnCondition (g • Z α) z := fun α => (h α).imp fun z hz => UltrafilterFilterAtTopUniformOnData.LocMeasureCondition_2.smul hz g
  by_cases hi : R.MeasureUniformOnCondition_2 Z
  · obtain ⟨E, hE⟩ := UltrafilterFilterAtTopUniformOnData.zModLePow (locInProof_43 h) hi
    exact (S.polynomialIdentityEqRes hE (S.overIdentityUnfoldGt h hE a) g).isomorphicImpl (S.overIdentityUnfoldGt h' (hE.smul (locInProof_43 h) g) a)
  · rw [S.aEqZero_7 hi, S.aEqZero_7 fun hi' => hi
      (hi'.monoValueNonneg_2 (locInProof_43 h') (locInProof_43 h) (UltrafilterFilterAtTopUniformOnData.zeroGtCongrGt (locInProof_43 h) g))]
    have zero : S.filterInProof_13 g 0 = 0 := by simpa only [RadialMetricAction.zero_smul'] using S.filterIdentity_7 g 0 0
    exact Subtype.ext zero
theorem impLocEq (Z Z' : σ → submoduleProjectiveVarieties) (a) (h : ∀ α, ∃ z, R.MeasureUniformOnCondition (Z α) z) (l : ∀ α i, Loc (Z' α i))
    (e : ∀ α, R.RealCondition_2 (Z α) (Z' α)) : S.K Z a = S.K Z' a := by
  classical
  have h' : ∀ α, ∃ z, R.MeasureUniformOnCondition (Z' α) z := fun α => (h α).imp fun z hz =>
    UltrafilterFilterAtTopUniformOnData.LocMeasureCondition_2.monoValueNonneg_2 hz (fun _ => l α) (UltrafilterFilterAtTopUniformOnData.monoValueNonneg_3 hz.1 (fun _ => l α) fun _ => e α)
  by_cases hi : R.MeasureUniformOnCondition_2 Z
  · obtain ⟨E, hE⟩ := UltrafilterFilterAtTopUniformOnData.zModLePow (locInProof_43 h) hi
    exact (S.overIdentityUnfoldGt h hE a).isomorphicImpl (S.overIdentityUnfoldGt h' (hE.fIdentityIsBigO e) a)
  · rw [S.aEqZero_7 hi, S.aEqZero_7 fun hi' => hi
      (hi'.monoValueNonneg_2 l (locInProof_43 h) (UltrafilterFilterAtTopUniformOnData.monoValueNonneg_3 (locInProof_43 h) l e).symm)]
theorem updateIdentity_2 [DecidableEq σ] (Z : σ → submoduleProjectiveVarieties) (α γ : σ) (β χ : uniformOnInProof) (a) (hNeInProof : α ≠ γ)
    (h : ∀ α, ∃ z, R.MeasureUniformOnCondition (Z α) z) (hi : R.MeasureUniformOnCondition_2 Z) (hβ : R.FilterExpCondition_2 β) (bothInProof_3 : R.FilterExpCondition_2 χ)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.MeasureUniformOnCondition (β • Z α + χ • Z γ) z)
    (hl : ∀ l, subMembership (fun j => a (α, j)) l ≤ subMembership (fun j => a (γ, j)) l) :
    S.K (Function.update Z α (β • Z α + χ • Z γ)) a = S.K Z a := by
  obtain ⟨E, hE⟩ := UltrafilterFilterAtTopUniformOnData.zModLePow (locInProof_43 h) hi
  have h' : ∀ δ, ∃ z, R.MeasureUniformOnCondition (Function.update Z α (β • Z α + χ • Z γ) δ) z := fun δ => by
    by_cases hδ : δ = α
    · rwa [hδ, Function.update_self]
    · rw [Function.update_of_ne hδ]
      exact h δ
  refine ((S.overIdentityUnfoldGt h' (hE.mvPolynomialDvdAeval hNeInProof hβ h0) a).congr (isLittleOZeroMono ?_)).isomorphicImpl (S.overIdentityUnfoldGt h hE a)
  filter_upwards [S.lamInProof_3, hE.1, IndexOfDiscreteTheory.filterPrimesIsUnit hβ h0] with p hζ hu unit using hζ.mvPolynomialDvdAeval _ a α γ _ _ hNeInProof unit hu hl
theorem mulBoundInProof_50 (Z : submoduleProjectiveVarieties) (z) (a : Fin R.n → ℝ≥0) (h : R.MeasureUniformOnCondition Z z) :
    S.D (S.K (fun _ : Unit => Z) fun p => a p.2) ≤ eNNRealLeMetric R.n S.κ a * R.logHeightLeFinrank_2 z := by
  obtain ⟨E, hE⟩ := UltrafilterFilterAtTopUniformOnData.zModLePow h.1 (UltrafilterFilterAtTopUniformOnData.LocMeasureCondition_2.cardCompTendsto h)
  obtain ⟨x, hx, red⟩ := S.overIdentity (z := fun _ => z) (fun _ => h) hE fun p => a p.2
  rw [(S.overIdentityUnfoldGt (fun _ => ⟨z, h⟩) hE _).isomorphicImpl red]
  refine hx.trans_eq ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, eNNRealLeMetric, Finset.sum_mul, mul_assoc]
end IndepCondition

end ArithmeticProofFramework.Ultralimits
