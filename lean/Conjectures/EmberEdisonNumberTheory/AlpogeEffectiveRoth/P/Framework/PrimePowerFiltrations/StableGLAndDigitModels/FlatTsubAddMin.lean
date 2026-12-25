module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.AddIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.IsDenseEqvTheory_2
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {n : ℕ}

def zMod_71 (p n : ℕ) [Fact p.Prime] : ZMod (p ^ n) ≃ (Fin n → ZMod p) := Equiv.ofBijective _ (bijectiveGtZMod n)
theorem zModIdentity_33 {i : ℕ} (hi : i < n) (v : Fin n → ZMod p) : digitAt p i ((zMod_71 p n).symm v) = v ⟨i, hi⟩ :=
  congrFun ((zMod_71 p n).apply_symm_apply v) ⟨i, hi⟩
def zMod_59 (D : PrimeDigitModel W) (γ : ℕ → ℝ → ℝ≥0) (E : MixedSampleSpace → Fin n → ZMod p) : W.M.F := digitFiltration D n γ ((zMod_71 p n).symm ∘ E)

variable [W.IsDense] (D : PrimeDigitModel W) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsBoundedWeight p (γ i)) (hγ' : ∀ i, IsBoundedWeight p (γ' i))
  {E E' : MixedSampleSpace → Fin n → ZMod p}
omit [W.IsDense] in
theorem zModEqSpan {E : MixedSampleSpace → Fin n → ZMod p} {u : ℕ → W.M.F}
    (h : ∀ i : Fin n, D.weightedFiltration (γ i) (fun ω => E ω i) = u i) : zMod_59 D γ E = boxSum (Finset.range n) u :=
  spanIdentity fun i hi => (congrArg _ (funext fun ω => zModIdentity_33 (Finset.mem_range.1 hi) (E ω))).trans
    (h ⟨i, Finset.mem_range.1 hi⟩)
theorem zModIdentity_106 (hE : IsUniformLocal E) : zMod_59 D (fun _ => 1) E = entropyFiltration W E :=
  (spanRangeIdentity_2 (submoduleIndep hE _)).trans
    (leAntisymmSetoidBoundEq (fun _ _ e => congrArg (zMod_71 p n).symm e) fun _ _ e => (zMod_71 p n).symm.injective e)
theorem zModMembership_5 (hE : IsUniformLocal E) : ∃ 𝒦 : Set W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧
    ∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, IsBoundedWeight p (γ i)) → zMod_59 D γ E ∈ 𝒦 := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun α ω => E ω α) hE
  refine ⟨𝒦, flat, fun γ hγ => (smulBox flat).spanInProof fun i hi => ?_⟩
  exact (congrArg (D.weightedFiltration (γ i)) (funext fun ω => zModIdentity_33 (Finset.mem_range.1 hi) (E ω))).symm ▸
    mem (γ i) ⟨i, Finset.mem_range.1 hi⟩ (hγ i)
include hγ
theorem zMod_66 : IsCenteredEquivariant (zMod_59 (n := n) D γ) :=
  ⟨(spanRange_5 hγ).eqv.comp (uniqueApplySymmApply _), fun _ hE => (spanRange_5 hγ).isCentered _ (submoduleIndep hE _)⟩
theorem zModIdentity_92 (hE : IsUniformLocal E) : zMod_59 D γ (fun ω => -E ω) = zMod_59 D γ E := by
  refine zModEqSpan D fun i => ?_
  have := D.mvPolynomialIdentity (hγ i) ((iffCardSubmoduleIndep (E := fun α ω => E ω α)).1 hE |>.1 i) (c := -1) (by simp)
  simp only [neg_mul, one_mul] at this
  exact this.trans (congrArg _ (funext fun ω => (zModIdentity_33 i.2 (E ω)).symm))
include hγ'
theorem zModIdentity_89 (hE : IsUniformLocal E) : zMod_59 D (γ + γ') E = zMod_59 D γ E ⊞₂ zMod_59 D γ' E :=
  (spanRangeIdentity hγ hγ' 1 (submoduleIndep hE _)).1
theorem zModEqSpan_4 (hE : IsUniformLocal (pairVariables E E')) : zMod_59 D γ E ⊞₂ zMod_59 D γ' E' = boxSum (Finset.range n) fun i =>
    D.weightedFiltration (γ i) (digitAt p i ∘ (zMod_71 p n).symm ∘ E) ⊞₂ D.weightedFiltration (γ' i) (digitAt p i ∘ (zMod_71 p n).symm ∘ E') := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun (α : Fin n ⊕ Fin n) ω => Sum.elim (E ω) (E' ω) α)
    (submoduleIndep hE (Equiv.sumArrowEquivProdArrow _ _ _).symm)
  refine spanIdentity_5 flat (fun i hi => ?_) fun i hi => ?_
  · exact (congrArg (D.weightedFiltration (γ i)) (funext fun ω => zModIdentity_33 (Finset.mem_range.1 hi) (E ω))).symm ▸
      mem (γ i) (.inl ⟨i, Finset.mem_range.1 hi⟩) (hγ i)
  · exact (congrArg (D.weightedFiltration (γ' i)) (funext fun ω => zModIdentity_33 (Finset.mem_range.1 hi) (E' ω))).symm ▸
      mem (γ' i) (.inr ⟨i, Finset.mem_range.1 hi⟩) (hγ' i)
theorem zMod_138 (h : ∀ i μ, γ i μ ≤ γ' i μ) : Le (zMod_59 (n := n) D γ) (zMod_59 D γ') := fun E E' hE => by
  rw [zModEqSpan_4 D hγ hγ' hE, zModEqSpan_4 D hγ hγ' (submoduleHA (addGt_12 hE))]
  refine spanIdentity fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  simp only [Function.comp_def, zModIdentity_33 hi, Pi.add_apply]
  refine D.le (hγ i) (hγ' i) (fun μ _ => h i μ) _ _ (indepIff.2 ⟨?_, ?_, ?_⟩)
  · exact ((iffCardSubmoduleIndep (E := fun α ω => E ω α)).1 (submoduleSubmoduleHA hE)).1 _
  · exact ((iffCardSubmoduleIndep (E := fun α ω => E' ω α)).1 (submoduleHASubmodule hE)).1 _
  · exact (indepInProof_6 hE).mono (fun _ _ e => congrFun e _) fun _ _ e => congrFun e _

theorem zModIdentity_44 {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (hLamBound_3 : ∀ i μ, γ i μ ≤ ϱ) (hE : IsUniformLocal (pairVariables E E')) :
    projFixedByStabilizer E (zMod_59 D γ E' ⊞₂ zMod_59 D γ' fun ω => E ω + E' ω) = zMod_59 D (γ' ⊓ γ) E := by
  have pxImpl : ∀ i, IsBoundedWeight p ((γ' ⊓ γ) i) := fun i => (hγ' i).min (hγ i).1
  have pa : ∀ i, IsBoundedWeight p ((ϱ⁻¹ • (γ - γ')) i) := fun i => ((hγ i).intermediateFieldGt (hγ' i).1).smul ϱ⁻¹
  have pb : ∀ i, IsBoundedWeight p ((γ' - γ) i) := fun i => (hγ' i).intermediateFieldGt (hγ i).1
  have pc : ∀ i, IsBoundedWeight p ((1 - ϱ⁻¹ • (γ - γ')) i) := fun i => (IsBoundedWeight.const 1).intermediateFieldGt (pa i).1
  have ac : ϱ⁻¹ • (γ - γ') + (1 - ϱ⁻¹ • (γ - γ')) = fun _ => 1 := by
    funext i μ
    refine add_tsub_cancel_of_le ?_
    change ϱ⁻¹ * (γ i μ - γ' i μ) ≤ 1
    rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 h0), mul_one]
    exact tsub_le_self.trans (hLamBound_3 i μ)
  have xa : γ' ⊓ γ + ϱ • ϱ⁻¹ • (γ - γ') = γ := by
    rw [smul_inv_smul₀ h0]
    funext i μ
    exact (add_comm _ _).trans ((congrArg _ (min_comm _ _)).trans tsub_add_min)
  have submoduleInProof_41 : γ' ⊓ γ + (γ' - γ) = γ' := funext₂ fun i μ => (add_comm _ _).trans tsub_add_min
  have compl : ∀ E : MixedSampleSpace → Fin n → ZMod p, IsUniformLocal E →
      zMod_59 D (ϱ⁻¹ • (γ - γ')) E ⊞₂ zMod_59 D (1 - ϱ⁻¹ • (γ - γ')) E = entropyFiltration W E := fun E hE => by
    rw [← zModIdentity_89 D pa pc hE, ac, zModIdentity_106 D hE]
  have add : ∀ δ : ℕ → ℝ → ℝ≥0, (∀ i, IsBoundedWeight p (δ i)) → ∀ E : MixedSampleSpace → Fin n → ZMod p, IsUniformLocal E →
      conePairing (zMod_59 D δ E) (entropyFiltration W E) = conePairing (zMod_59 D δ E) (zMod_59 D (ϱ⁻¹ • (γ - γ')) E) +
        conePairing (zMod_59 D δ E) (zMod_59 D (1 - ϱ⁻¹ • (γ - γ')) E) := fun δ hδ E hE => by
    obtain ⟨𝒦, flat, mem⟩ := zModMembership_5 D hE
    rw [← compl E hE, flat.add _ (mem _ pa) _ (mem _ pc) _ (mem _ hδ)]
  have sum : ∀ E : MixedSampleSpace → Fin n → ZMod p, IsUniformLocal E → zMod_59 D (γ' ⊓ γ) E ⊞₂ zMod_59 D (γ' - γ) E = zMod_59 D γ' E := fun E hE => by
    rw [← zModIdentity_89 D pxImpl pb hE, submoduleInProof_41]
  have := addIdentity_56 (zMod_66 D pa) (zMod_66 D pc) (zMod_66 D pxImpl) (zMod_66 D pb)
    ⟨fun g E hE => by rw [sum E hE, sum _ (hE.locInProof g), (zMod_66 D hγ').eqv g E hE],
      fun E hE => by rw [sum E hE]; exact (zMod_66 D hγ').isCentered E hE⟩
    (zMod_138 D pc pc fun _ _ => le_rfl) (zMod_138 D pxImpl pxImpl fun _ _ => le_rfl)
    (fun E E' hE => by
      beta_reduce
      rw [sum E' (submoduleHASubmodule hE)]
      exact zMod_138 D pxImpl hγ' (fun _ _ => min_le_left _ _) E E' hE)
    (fun E hE => zModIdentity_92 D pxImpl hE) compl (fun E hE => (add _ pxImpl E hE).le) (fun E hE => ?_) ϱ hE
  · rwa [sum _ (submoduleHASubmodule (addGt_2 hE)), zMod_59, zMod_59, ← (spanRangeIdentity pa pa ϱ (submoduleIndep (submoduleHASubmodule hE) _)).2.1,
      ← (spanRangeIdentity (γ' := ϱ • ϱ⁻¹ • (γ - γ')) pxImpl (fun i => (pa i).smul ϱ) 1 (submoduleIndep (submoduleHASubmodule hE) _)).1,
      xa] at this
  · rw [add _ pb E hE, zMod_59, zMod_59, (spanRangeIdentity pb pa 1 (submoduleIndep hE _)).2.2, Finset.sum_eq_zero, zero_add]
    refine fun i _ => integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    rcases le_total (γ i μ) (γ' i μ) with h | h <;> simp [tsub_eq_zero_of_le h]

end ArithmeticProofFramework.ResidueGeometry.IsDenseEqvTheory_2
