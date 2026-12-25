module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.FlatPar
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

section Products
variable {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense] {σ : Type} [Fintype σ] {Γ : σ → Type}
  {Z : ∀ α, MixedSampleSpace → Γ α} {x y V : σ → W.M.F}
theorem spanIdentity_41 (h : MutuallyIndependent Z) (hx : ∀ α, IsPolarToInvariants (x α) ∧ IsFixedByStabilizer (Z α) (x α)) (hV : ∀ α, IsPolarToInvariants (V α) ∧ IsFixedByStabilizer (Z α) (V α))
    (hs : ∀ α, IsPolarToInvariants (x α ⊞₂ V α)) (t : ℝ≥0) :
    boxSum Finset.univ x ⊞₂ t • boxSum Finset.univ V = boxSum Finset.univ fun α => x α ⊞₂ t • V α := by
  obtain ⟨Z', -, ind⟩ := isRatLeSqrt Unit (Loc.productSubmodules h.1)
  rw [spanIdentity_3]
  refine (matrixConditionEqDist h ind.symm (fun α => (smulBoxIdentityGe (x α) (V α)).coneGen) ?_ (fun α => ⟨1, 0, by simp⟩)
    (fun α => ⟨0, t, by simp⟩) (submoduleMatrixIsClosed Z').1.zero (submoduleMatrixIsClosed Z').1.zero).2.2.2
  rintro α _ ⟨a, b, rfl⟩
  exact ⟨isClosedMatrixCondition (hx α).1 (hV α).1 (hs α) (fun u hu => ⟨(hx α).1.matrixEqZero_10 ((hx α).2.monoSubsetUnionLeft (h.1 α)) hu,
      (hV α).1.matrixEqZero_10 ((hV α).2.monoSubsetUnionLeft (h.1 α)) hu⟩) a b,
    (submoduleMatrixIsClosed _).1.box _ ((submoduleMatrixIsClosed _).1.smul a _ (hx α).2) _ ((submoduleMatrixIsClosed _).1.smul b _ (hV α).2)⟩

theorem spanUniv_16 (h : MutuallyIndependent Z) (hx : ∀ α, IsPolarToInvariants (x α) ∧ IsFixedByStabilizer (Z α) (x α)) (hy : ∀ α, IsPolarToInvariants (y α) ∧ IsFixedByStabilizer (Z α) (y α))
    (hV : ∀ α, IsPolarToInvariants (V α) ∧ IsFixedByStabilizer (Z α) (V α)) (mvPolynomialBound_2 : ∀ α, IsPolarToInvariants (x α ⊞₂ V α)) (subIsSymm : ∀ α, IsPolarToInvariants (y α ⊞₂ V α))
    (isOpenMemTarget : ∀ α, IsAsymptotic (V α) (x α) (y α)) : IsAsymptotic (boxSum Finset.univ V) (boxSum Finset.univ x) (boxSum Finset.univ y) := by
  refine tendstoIff_3.2 (squeeze_zero (fun _ => dist_nonneg) (fun t => ?_)
    (by simpa using tendsto_finsetSum Finset.univ fun α _ => tendstoIff_3.1 (isOpenMemTarget α)))
  rw [spanIdentity_41 h hx hV mvPolynomialBound_2, spanIdentity_41 h hy hV subIsSymm]
  exact distBound_7 _ _ _

theorem iInfCongrConeEq {Δ Θ : Type} {Y : MixedSampleSpace → Δ} {Y' : MixedSampleSpace → Θ} (h : Indep Y Y') {V Ξ x y : W.M.F} (hN : IsPolarToInvariants V)
    (hV : IsFixedByStabilizer Y V) (powerSeriesCoeff_13 : IsFixedByStabilizer Y' Ξ) (hx : IsFixedByStabilizer Y' x) (hy : IsFixedByStabilizer Y' y) : asymptoticDist (V ⊞₂ Ξ) x y = asymptoticDist Ξ x y := by
  refine congrArg iInf (funext fun t => ?_)
  have hN := hN.smul t
  have hV := (submoduleMatrixIsClosed Y).1.smul t _ hV
  have powerSeriesCoeff_13 := (submoduleMatrixIsClosed Y').1.smul t _ powerSeriesCoeff_13
  have split : ∀ z : W.M.F, IsFixedByStabilizer Y' z → z ⊞₂ t • (V ⊞₂ Ξ) = t • V ⊞₂ (z ⊞₂ t • Ξ) := fun z hz => by
    rw [boxIdentity, boxMidIdentityEq z, boxMidIdentityEq z, (distIdentity_3 h hN hV powerSeriesCoeff_13 hz).2]
  rw [split x hx, split y hy, (distIdentity_3 h hN hV ((submoduleMatrixIsClosed Y').1.box _ hx _ powerSeriesCoeff_13) ((submoduleMatrixIsClosed Y').1.box _ hy _ powerSeriesCoeff_13)).1]
end Products

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {σ : Type} [Fintype σ] [DecidableEq σ]
  {n : ℕ}

theorem matrixConditionMatrix_2 {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) : IsPolarToInvariants (truncEntropySum W n E) ∧ IsFixedByStabilizer E (truncEntropySum W n E) := by
  obtain ⟨E', -, ind⟩ := isRatLeSqrt Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.rangeIdentity ind.symm
  obtain ⟨D⟩ := nonempty_primeDigitModel (W := W)
  exact (matrixSpanRange (D := D) hE hB).2.1

theorem spanUnivIdentity_3 {E : σ → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω) {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {x y : W.M.F} (hx : IsFixedByStabilizer (fun ω β => E (i β) ω) x) (hy : IsFixedByStabilizer (fun ω β => E (i β) ω) y) :
    asymptoticDist (spanUniv_4 W n E) x y = asymptoticDist (spanUniv_4 W n (E ∘ i)) x y := by
  obtain ⟨D⟩ := nonempty_primeDigitModel (W := W)
  obtain ⟨𝒦, h⟩ := existsFlatIndicatorIdentity D hE
  have xiImpl := fun α => matrixConditionMatrix_2 (W := W) ((iffCardSubmoduleIndep.1 hE).1 α)
  have split : spanUniv_4 W n E = (boxSum (Finset.univ.map i)ᶜ fun α => truncEntropySum W n (E α)) ⊞₂ spanUniv_4 W n (E ∘ i) := by
    rw [spanUniv_4, spanUniv_4, ← Finset.union_compl (Finset.univ.map i), h.flat.spanIdentity_29 disjoint_compl_right fun α _ => h.xiImpl α,
      h.flat.spanIdentity_7 i fun β _ => h.xiImpl _, boxMidIdentityEq]
    rfl
  have ind : Indep (fun ω (α : ((Finset.univ.map i)ᶜ : Finset σ)) => E α ω) fun ω β => E (i β) ω :=
    indepGt_3 hE (· ∈ (Finset.univ.map i)ᶜ) (fun _ _ e => funext fun α => e α α.2)
      fun _ _ e => funext fun β => e _ (by simp)
  rw [split]
  exact iInfCongrConeEq ind (h.topInProof_2 _ (h.flat.spanMembership fun α _ => h.xiImpl α))
    ((submoduleMatrixIsClosed _).1.spanInProof fun α hα => (xiImpl α).2.mono fun _ _ e => congrFun e ⟨α, hα⟩)
    ((submoduleMatrixIsClosed _).1.spanInProof fun β _ => (xiImpl (i β)).2.mono fun _ _ e => congrFun e β) hx hy

private theorem zMod_8 {E L : σ → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω) (hL : PolynomialIdentityCondition_2 E L)
    {γ : σ → ℕ → ℝ → ℝ≥0} (hγ : ∀ α i, IsBoundedWeight p (γ α i)) (t : ℝ≥0) :
    (boxSum Finset.univ fun α => digitFiltration D n (γ α) (L α)) ⊞₂ ((Fintype.card σ : ℝ≥0) * t) • spanUniv_4 W n E =
      boxSum Finset.univ fun α => boxSum (Finset.range n) fun i =>
        D.weightedFiltration (γ α i) (digitAt p i ∘ L α) ⊞₂ t • entropyFiltration W (zModQ i E) := by
  obtain ⟨𝒦, h⟩ := existsFlatIndicatorIdentity D (hL.valuationIdentity_2 hE)
  have low : ∀ i ∈ Finset.range n, t • entropyFiltration W (zModQ i E) ∈ 𝒦 := fun i hi =>
    h.flat.smul t _ (hL.flatEq (W := W) (Finset.mem_range.1 hi).le ▸ h.low (Finset.mem_range.1 hi).le)
  rw [mul_smul, ← Finset.card_univ, ← spanEqCard, spanUnivEqSpan hE, spanIdentity_3,
    ← h.flat.spanIdentity_5 (fun α _ => h.spanRange_2 (hγ α) α) fun _ _ => h.flat.spanMembership low]
  exact spanIdentity fun α _ => (h.flat.spanIdentity_5 (fun i hi => h.indicatorIdentity (hγ α i) α i (Finset.mem_range.1 hi)) low).symm

theorem spanUnivGtSpan {E : σ → MixedSampleSpace → ZMod (p ^ (n + 1))} (hE : IsUniformLocal fun ω α => E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0} (hγ : ∀ α i, IsBoundedWeight p (γ α i)) :
    IsAsymptotic (spanUniv_4 W (n + 1) E) (boxSum Finset.univ fun α => digitFiltration D (n + 1) (γ α) (natDegreeNeEval (g α) E))
      (boxSum Finset.univ fun α => digitFiltration D (n + 1) (γ α) (submoduleZMod_33 (g α) E)) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, ∀ α, ∀ i < n + 1, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ α i μ ≤ t := by
    choose b hb using fun a : σ × Fin (n + 1) => (hγ a.1 a.2).2
    obtain ⟨t, ht⟩ := Finite.exists_le b
    exact ⟨t, fun α i hi μ hμ => (hb (α, ⟨i, hi⟩) ⟨μ, hμ, rfl⟩).trans (ht _)⟩
  have statement_eq_proof_type := submoduleZModGt_4 E hg
  refine leAntisymmTransEq_2 (t := Fintype.card σ * t) ?_
  rw [zMod_8 hE (mapSumMapMulGt E hg) hγ, zMod_8 hE statement_eq_proof_type hγ]
  refine spanIdentity fun α _ => spanIdentity fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  obtain ⟨κ, hκ⟩ := zModIdentity_55 hi (g α)
  have ind : Indep (digitAt p i ∘ submoduleZMod_33 (g α) E) (zModQ i E) := (indepSubmoduleZMod (statement_eq_proof_type.valuationIdentity_2 hE) hi.le).symm.mono
    (fun _ _ e => congrFun e ⟨(α, ⟨i, hi⟩), le_rfl⟩) fun ω ω' e => funext ((statement_eq_proof_type i hi.le ω ω').2 (congrFun e))
  rw [← addIdentity_10 (D.eqv _ (hγ α i)) (D.succHG (hγ α i) (ht α i hi))
    ((iffCardSubmoduleIndep.1 (zModGt (statement_eq_proof_type.valuationIdentity_2 hE))).1 (α, ⟨i, hi⟩)) ind κ, zModEqSubmoduleZMod _ _ hi]
  exact congrArg (fun e => D.weightedFiltration (γ α i) e ⊞₂ _) (funext fun ω => hκ fun β => E β ω)

theorem spanUnivGtAdd {E : σ → MixedSampleSpace → ZMod (p ^ (n + 1))} (hE : IsUniformLocal fun ω α => E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0} (hγ : ∀ α i, IsBoundedWeight p (γ α i))
    {x : σ → W.M.F} (hx : ∀ α, IsFixedByStabilizer (natDegreeNeEval (g α) E) (x α))
    (h : ∀ α, IsAsymptotic (truncEntropySum W (n + 1) (natDegreeNeEval (g α) E)) (x α) (digitFiltration D (n + 1) (γ α) (natDegreeNeEval (g α) E))) (hp : 3 ≤ p) :
    IsAsymptotic (spanUniv_4 W (n + 1) E) (boxSum Finset.univ x)
      (boxSum Finset.univ fun α => digitFiltration D (n + 1) (γ α) (submoduleZMod_33 (g α) E)) := by
  obtain ⟨valuationIdentity_2, ind⟩ := iffCardSubmoduleIndep.1 ((mapSumMapMulGt E hg).valuationIdentity_2 hE)
  have casesZero := fun α => ((h α).zMod_3 (valuationIdentity_2 α) hp (hγ α)).1
  have ny := fun α => ((IsAsymptotic.reflImpl _ (digitFiltration D (n + 1) (γ α) (natDegreeNeEval (g α) E))).zMod_3 (valuationIdentity_2 α) hp (hγ α)).1
  have := spanUniv_16 ind (fun α => ⟨by simpa using casesZero α 0, hx α⟩)
    (fun α => ⟨by simpa using ny α 0, (spanRange_5 (hγ α)).eqv.aevalEqU (valuationIdentity_2 α)⟩) (fun α => matrixConditionMatrix_2 (valuationIdentity_2 α))
    (fun α => by simpa using casesZero α 1) (fun α => by simpa using ny α 1) h
  refine IsAsymptotic.trans ?_ (spanUnivGtSpan hE hg hγ)
  rwa [← (mapSumMapMulGt E hg).subgroupInProof_22 hE]

end ArithmeticProofFramework.ResidueGeometry
