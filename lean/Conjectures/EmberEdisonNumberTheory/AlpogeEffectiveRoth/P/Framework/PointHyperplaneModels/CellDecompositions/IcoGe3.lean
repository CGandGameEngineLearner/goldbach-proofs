module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.SupportMonomialDistinct

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
open BinaryForms
variable {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{0} K}

theorem SupportMonomialTopRangeKyData.clsIdentity_2 {V V' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {e : BinaryForms.TopIntSmulSubData M} (he : SupportMonomialTopRangeKyData V V' κ θ R e)
    (hκ : κ ≠ 0) (d : FiniteMassSubmoduleSystem.LaxHom M N) (hd : L2Filtration.IsOpposite (d.mapFiltration V) (d.mapFiltration V')) :
    ∃ e' : BinaryForms.TopIntSmulSubData N, SupportMonomialTopRangeKyData (d.mapFiltration V) (d.mapFiltration V') κ θ R e' ∧ e'.z = d.mapFiltration e.z ∧ e'.z' = d.mapFiltration e.z' := by
  obtain ⟨e', heImpl⟩ := existsCellIffInvNeZero hd hκ θ R
  have hz : e'.z = d.mapFiltration e.z := by
    rw [heImpl.z, he.z]
    exact (zIdentityIdentity _ _ _ R κ θ V).symm
  obtain ⟨comapBound, prod, -⟩ := matrixIdentity_36 d hd he.comapBoundZeroLeOneLe.2
  refine ⟨e', heImpl, hz, heImpl.yIdentity_9 (valueEqZero_68 ?_ ?_) comapBound⟩
  · rw [hz, matrixIdentityLipschitzWithEq, matrixIdentityLipschitzWithEq, (matrixIdentity_21 e.topInProof).1]
  · rw [hz, matrixIdentityLipschitzWithEq, ← (matrixIdentity_21 e.topInProof).2.1]
    exact (L2Filtration.matrixIdentity_311 _ _ _ (by rw [matrixIdentity, matrixIdentity V]; exact prod.le) (he.stepIdentity_45 hκ)).le

theorem iteratedPreimageIdentity_3 {e : BinaryForms.TopIntSmulSubData M} {e' : BinaryForms.TopIntSmulSubData N} (d : FiniteMassSubmoduleSystem.LaxHom M N) (hR : e'.R = e.R) (hz : e'.z = d.mapFiltration e.z)
    (hz' : e'.z' = d.mapFiltration e.z') {S : M.Sub Unit} (hS : L2Filtration.PairingsCancelAt e.z e.z' S)
    (hS' : L2Filtration.PairingsCancelAt e'.z e'.z' (d.app Unit S)) {m : ℤ} (hm : m ∈ mulMemLinearMap e') :
    d.app Unit S ⊓ iteratedPreimage e' m = d.app Unit (S ⊓ iteratedPreimage e m) := by
  have le : ∀ m, d.app Unit (S ⊓ iteratedPreimage e m) ≤ d.app Unit S ⊓ iteratedPreimage e' m := fun m => by
    rw [iteratedPreimage, iteratedPreimage, hz, hz']
    exact ((d.app Unit).monotone.map_inf_le _ _).trans (inf_le_inf_left _ ((d.app Unit).monotone.map_inf_le _ _))
  have sum : ∑ m ∈ mulMemLinearMap e', val (d.app Unit (S ⊓ iteratedPreimage e m)) = ∑ m ∈ mulMemLinearMap e', val (d.app Unit S ⊓ iteratedPreimage e' m) := by
    rw [← iteratedPreimageIdentity hS', mulMemLinearMap, hR]
    simp only [FiniteMassSubmoduleSystem.subCardEq, d.rank_app]
    exact (iteratedPreimageIdentity hS).symm
  exact (RealValuedLattice.aEqB_3 (le m)
    ((Finset.sum_eq_sum_iff_of_le fun m _ => RealValuedLattice.strictMonotoneLe (le m)).1 sum m hm).ge).symm

theorem matrixIdentity_609 {ι : Type} [Fintype ι] {e : BinaryForms.TopIntSmulSubData M} {x y : ι → M.F} {z : M.F}
    (hx : ∀ i, L2Filtration.PairingsCancelOnSteps e.z e.z' (x i)) (hy : ∀ i, L2Filtration.PairingsCancelOnSteps e.z e.z' (y i)) (hz : L2Filtration.PairingsCancelOnSteps e.z e.z' z)
    {σ : ℤ → ι → ι} (hσ : ∀ m, Function.Bijective (σ m))
    (h : ∀ i, ∀ m ∈ mulMemLinearMap e, ∀ t, (x i).step t ⊓ iteratedPreimage e m = (y (σ m i)).step t ⊓ iteratedPreimage e m) :
    ∑ i, conePairing (x i) z = ∑ i, conePairing (y i) z := by
  rw [Finset.sum_congr rfl fun i _ => L2Filtration.integrableEqStep (x i) z,
    Finset.sum_congr rfl fun i _ => L2Filtration.integrableEqStep (y i) z,
    ← integral_finsetSum _ fun i _ => L2Filtration.integrableGtStep_2 _ z,
    ← integral_finsetSum _ fun i _ => L2Filtration.integrableGtStep_2 _ z]
  congr 1
  ext t
  simp only [Finset.sum_sub_distrib, matrixIdentity_189 (hx _ t) hz, matrixIdentity_189 (hy _ t) hz]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [h _ m hm]
  exact (hσ m).sum_comp fun i => conePairing (L2Filtration.ofLatticeElement ((y i).step t ⊓ iteratedPreimage e m)) z

private theorem atTopIdentity_2 {J : ℕ} (hJImpl : 0 < J) (m : ℤ) : ∃ σ : Fin J → Fin J, Function.Bijective σ ∧
    ∀ i : Fin J, Int.fract ((((i : ℕ) : ℝ) - m) / J) = ((σ i : ℕ) : ℝ) / J := by
  have hJ' : (0 : ℤ) < J := Nat.cast_pos.2 hJImpl
  have nonneg : ∀ k : ℤ, 0 ≤ k % J := fun k => Int.emod_nonneg k hJ'.ne'
  refine ⟨fun i => ⟨(((i : ℕ) - m) % J).toNat, (Int.toNat_lt (nonneg _)).2 (Int.emod_lt_of_pos _ hJ')⟩,
    Finite.injective_iff_bijective.1 fun i i' h => Fin.ext ?_, fun i => ?_⟩
  · have e : (((i : ℕ) : ℤ) - m) % J = ((i' : ℕ) - m) % J := by
      have := congrArg (fun k : Fin J => ((k : ℕ) : ℤ)) h
      simpa only [Int.toNat_of_nonneg (nonneg _)] using this
    have e' := Int.ModEq.add_right m e
    rw [sub_add_cancel, sub_add_cancel] at e'
    exact Nat.ModEq.eq_of_lt_of_lt (Int.natCast_modEq_iff.1 e') i.2 i'.2
  · rw [← Int.cast_natCast (R := ℝ) (Int.toNat _), Int.toNat_of_nonneg (nonneg _),
      ← Int.fract_div_intCast_eq_div_intCast_mod]
    push_cast
    rfl

variable [Infinite K] {p : ℕ} [Fact p.Prime] {Λ : Frobenius K} {α α' β β' : M.F}
theorem icoGe_3 (hM : M.mass = 1) (H : ComapBoundStepData α α' β β') (hβ : L2Filtration.IsOpposite β' β) (ξ : submonoidEnd Λ M)
    (hξ : ∀ t, L2Filtration.PairingsCancelOnSteps (α ⊞₂ β) (α' ⊞₂ β') (ξ.ringHomBound t)) (s : OnePoint K) (d : FiniteMassSubmoduleSystem.LaxHom M N)
    (hd : L2Filtration.IsOpposite (d.mapFiltration (α ⊞₂ β)) (d.mapFiltration (α' ⊞₂ β'))) (z : N.F)
    (hz : L2Filtration.PairingsCancelOnSteps (d.mapFiltration (α ⊞₂ β)) (d.mapFiltration (α' ⊞₂ β')) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ realInProof_75 : ℕ, ∀ ϱ ≥ realInProof_75, ∀ j, ∃ θ ∈ Set.Ico (0 : ℝ) 1,
      conePairing (d.mapFiltration (ξ.subInProof_12 j s (supportMonomial_3 p hβ j θ ϱ))) z - ε ≤ conePairing (d.mapFiltration (ξ.subInProof_12 j s (supportMonomial_3 p H.hValueEqZero_2 j θ ϱ))) z := by
  have hn := valueNonneg z
  obtain ⟨realInProof_75, J, hJImpl, main⟩ := supportMonomialDistinct (p := p) hM H hβ ξ hξ s (show 0 < ε / (radius z + 1) by positivity)
  refine ⟨realInProof_75, fun ϱ hLamBound_3 j => ?_⟩
  obtain ⟨e, c, κ, R, hκ, he, hc, isOpenMemTarget⟩ := main ϱ hLamBound_3 j
  obtain ⟨e', heImpl, ez, hBp⟩ := he.clsIdentity_2 hκ d hd
  have hAevalIffEval : ∀ t, L2Filtration.PairingsCancelOnSteps e.z e.z' (ξ.ringHomBound t) := fun t => he.comapBound (hξ t)
  have toSubringInProof := fun i => ξ.submonoidEndHz j s (c i) e.topInProof hAevalIffEval (hc i).comapBound.1 (hc i).comapBound.2
  have isNonarchimedeanFactorial := fun θ => ξ.submonoidEndHz j s (supportMonomial_3 p H.hValueEqZero_2 j θ ϱ) e.topInProof hAevalIffEval (H.supportMonomial_6 he j θ ϱ).1
    (H.supportMonomial_6 he j θ ϱ).2
  have down : ∀ {x : M.F}, L2Filtration.PairingsCancelOnSteps e.z e.z' x → L2Filtration.PairingsCancelOnSteps e'.z e'.z' (d.mapFiltration x) := fun hx => by
    have topInProof := e'.topInProof
    rw [ez, hBp] at topInProof ⊢
    exact (matrixIdentity_36 d topInProof hx).1
  choose σ hσ fract using atTopIdentity_2 hJImpl
  have perm : ∑ i, conePairing (d.mapFiltration (ξ.subInProof_12 j s (c i))) z =
      ∑ i : Fin J, conePairing (d.mapFiltration (ξ.subInProof_12 j s (supportMonomial_3 p H.hValueEqZero_2 j ((i : ℕ) / J) ϱ))) z := by
    refine matrixIdentity_609 (fun i => down (toSubringInProof i)) (fun i => down (isNonarchimedeanFactorial _)) (heImpl.comapBound hz) hσ fun i m hm t => ?_
    have hR := heImpl.range.trans he.range.symm
    refine (iteratedPreimageIdentity_3 d hR ez hBp (toSubringInProof i t) (down (toSubringInProof i) t) hm).trans
      (Eq.trans ?_ (iteratedPreimageIdentity_3 d hR ez hBp (isNonarchimedeanFactorial _ t) (down (isNonarchimedeanFactorial _) t) hm).symm)
    rw [stepIdentity_43 j s ξ hAevalIffEval (hc i).comapBound (H.supportMonomial_6 he j _ ϱ) ((hc i).eq m), fract]
  have term : ∀ i : Fin J, conePairing (d.mapFiltration (ξ.subInProof_12 j s (supportMonomial_3 p hβ j ((i : ℕ) / J) ϱ))) z - conePairing (d.mapFiltration (ξ.subInProof_12 j s (c i))) z ≤
      radius z * dist (ξ.subInProof_12 j s (c i)) (ξ.subInProof_12 j s (supportMonomial_3 p hβ j ((i : ℕ) / J) ϱ)) := fun i => by
    rw [matrixIdentity _ z, matrixIdentity _ z, dist_comm]
    refine (matrixLeDist _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hn)
    simpa using (lipschitzWithInProof_3 d).dist_le_mul _ _
  have sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => term i
  rw [Finset.sum_sub_distrib, perm, ← Finset.mul_sum] at sum
  have small : radius z * (J * (ε / (radius z + 1))) ≤ J * ε := by
    rw [mul_left_comm, ← mul_div_assoc]
    gcongr
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) ⟨⟨0, hJImpl⟩, Finset.mem_univ _⟩
    (f := fun i : Fin J => conePairing (d.mapFiltration (ξ.subInProof_12 j s (supportMonomial_3 p hβ j ((i : ℕ) / J) ϱ))) z - ε)
    (g := fun i : Fin J => conePairing (d.mapFiltration (ξ.subInProof_12 j s (supportMonomial_3 p H.hValueEqZero_2 j ((i : ℕ) / J) ϱ))) z) (by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left isOpenMemTarget hn])
  exact ⟨_, ⟨by positivity, (div_lt_one (Nat.cast_pos.2 hJImpl)).2 (Nat.cast_lt.2 i.2)⟩, hi⟩

end ArithmeticProofFramework.ResidueGeometry
