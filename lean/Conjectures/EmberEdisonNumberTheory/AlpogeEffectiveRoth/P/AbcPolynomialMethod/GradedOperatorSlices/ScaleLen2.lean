import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.ArithmeticCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.DepNonneg

open scoped BigOperators
noncomputable section
namespace Arithmetic.AbcPolynomialMethod
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials (ProjectiveVarietiesCondition elimInr finsuppWeight)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2 aevalEqZero_3)

section Images
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

private theorem subBound_62 (f : M.toSubmoduleSystem.subalgebraEnd) (B C : M.Sub Unit) :
    B.subInProof_3 f ⊓ C ≤ (B ⊓ Sub.subInProof_18 f C).subInProof_3 f := by
  rintro y ⟨⟨x, hx, rfl⟩, hy⟩
  exact ⟨x, ⟨hx, hy⟩, rfl⟩

private theorem subLeRel_5 (f : M.toSubmoduleSystem.subalgebraEnd) (B C : M.Sub Unit) :
    rank B - rank (B ⊓ Sub.subInProof_18 f C) ≤ RealValuedLattice.rel (B.subInProof_3 f) C := by
  have hkerImpl : B ⊓ Sub.subInProof_18 f C ⊓ Sub.subInProof_18 f ⊥ = B ⊓ Sub.subInProof_18 f ⊥ := by
    rw [inf_assoc, inf_eq_right.2 ((Sub.galoisConnectionSub f).monotone_u bot_le)]
  have hB := subIdentity_6 f B
  have hU := subIdentity_6 f (B ⊓ Sub.subInProof_18 f C)
  have himgImpl := strictMono_rank.monotone (subBound_62 f B C)
  rw [hkerImpl] at hU
  rw [RealValuedLattice.rel, subCardEq, subCardEq]
  linarith

end Images

theorem scaleLen_2 : ArithmeticCondition_35 := by
  intro scale _ len signIdentity res isOpenMemTarget word kernel hValueEqZero_4 p _ ι _ _ dep n a e σ S z T x K hT hx hK hLamEqZero
  set P := distBound_6 (Fintype.card (elimInr dep)) n a e σ
  obtain ⟨hΔ, hN, heN, hSpectralNormIdentity, -⟩ := scale _ n a e σ P S.sizes rfl
  have hb : (1 : ℝ) ≤ Fintype.card (elimInr dep) := by exact_mod_cast S.sizes.blocks
  have he := S.sizes.completionIdentity
  have inlInr : 0 < P.N := by linarith
  have hσ : 0 < σ := by linarith
  have h3bImpl : 3 * (Fintype.card (elimInr dep) : ℝ) ≤ 2 * Fintype.card (elimInr dep) * P.Δ := by nlinarith
  have hMulIdentity_307 : e * P.N ≤ P.N / 4 := by nlinarith
  set Z := S.Z
  set H : Set (elimInr dep → ℕ) :=
    {t | ∀ β, P.Δ + 3 ≤ elimInrDep_5 p t β ∧ elimInrDep_5 p t β < 2 * P.Δ + 3}
  set f := Z.ϱ (S.E z)
  set C := K.eval Z.cardIdentity
  set U := Z.G.intermediateFieldGt H ⊓ Sub.subInProof_18 f C
  have hsum : ∀ t ∈ H, ∑ β, elimInrDep_5 p t β ≤ Fintype.card (elimInr dep) * (2 * P.Δ + 3) :=
      fun t ht => by
    have := Finset.sum_le_card_nsmul Finset.univ (elimInrDep_5 p t) (2 * P.Δ + 3)
      fun β _ => (ht β).2.le
    rwa [Finset.card_univ, nsmul_eq_mul] at this
  obtain ⟨ρ⟩ := res p ι dep Z.toPrimeDepElimInrDepData ⌈P.N⌉₊
  have hlowImpl : U ≤ Z.G.intermediateFieldGt {t | depInProof_31 p 1 t ≤ 2 * e * P.N} :=
    inf_le_left.trans (Z.G.sBoundSubLe fun t ht _ => by
      have := hsum t ht
      simp only [Set.mem_ofPred_eq, depInProof_31, Pi.one_apply, one_mul]
      linarith)
  have hkill := hValueEqZero_4 p ι dep n a e σ S ρ z K U hK hLamEqZero hlowImpl ((Sub.galoisConnectionSub f _ _).2 inf_le_right)
  have hEqInProof_42 := ρ.short H U (fun t ht β => by
      have := Nat.le_ceil P.N
      linarith [(ht β).2]) inf_le_left fun t ht => hkill _ (by
      rw [PrimePowerModules.WittCellGeometry.ProbabilityTheoryInductionOnMinTheory.sumIdentity_100]
      have := hsum t ht
      change ∑ β, elimInrDep_5 p t β < _
      linarith)
  have prodMulDistribHprod : elimInrDep_9 dep n a e - 3 / 2 * (Fintype.card (elimInr dep) : ℝ) / σ ≤
      rank (Z.G.intermediateFieldGt H) - rank (Z.G.intermediateFieldGt H ⊓ Z.kernel ⌈P.N⌉₊) := kernel p ι dep n a e σ S
  have himgImpl : (Z.G.intermediateFieldGt H).subInProof_3 f ≤ Z.L.lift (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P (.t z T x)) := by
    refine le_trans ?_ (isOpenMemTarget p ι dep n a e σ S z T x hT).1
    refine le_sup_of_le_left (ComplSubsetComplComplUnionTheory.monotoneLLe f (Z.G.sBoundSubLe fun t ht _ => ?_))
    have hcard : ((aevalEqZero_3 dep T).card : ℝ) ≤ Fintype.card (elimInr dep) := by
      exact_mod_cast Finset.card_le_univ _
    have hle := Finset.sum_le_card_nsmul (aevalEqZero_3 dep T)
      (fun β => elimInrDep_5 p t β - P.Δ + 6) (P.Δ + 9) fun β _ => by linarith [(ht β).2]
    rw [nsmul_eq_mul] at hle
    have hxNImpl : e * P.N ≤ x * P.N := mul_le_mul_of_nonneg_right hx inlInr.le
    have : ((aevalEqZero_3 dep T).card : ℝ) * (P.Δ + 9) ≤
        Fintype.card (elimInr dep) * (P.Δ + 9) := mul_le_mul_of_nonneg_right hcard (by linarith)
    change ∑ β ∈ aevalEqZero_3 dep T, (elimInrDep_5 p t β - P.Δ + 6) ≤ x * P.N
    nlinarith
  obtain ⟨hK0, fixInProof_3, -⟩ := signIdentity p ι dep n a e σ S
  obtain ⟨⟨hOSubsetK, hKM⟩, -, injectiveWord⟩ := word p ι dep n a e σ S K hK
  have hSizeZModEqSupLe : sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P (.t z T x) ≤ S.X.M P := sup_le inf_le_left fixInProof_3
  have hlift := (len p (elimInr dep) _ S.Ω Z.N _ _ _ S.X.toMatrixMvPolynomialMatrixZeroLocus P Z.G _ Z.L _ _ hSizeZModEqSupLe).1
    (hK0.trans le_sup_right) (hK0.trans hOSubsetK) hKM
  have hrel : rank (Z.G.intermediateFieldGt H) - rank U ≤ RealValuedLattice.rel ((Z.G.intermediateFieldGt H).subInProof_3 f) C :=
    subLeRel_5 f (Z.G.intermediateFieldGt H) C
  have hRelBound : RealValuedLattice.rel (Z.L.lift (K.eval (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P))) C ≤
      (subalgebraMvPolynomial_2 K : ℝ) * (5 * (Fintype.card (elimInr dep) : ℝ) / σ) := injectiveWord
  have hmono := RealValuedLattice.relBound_3 himgImpl C
  have htriImpl := RealValuedLattice.relBound_2 (Z.L.lift (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P (.t z T x)))
    (Z.L.lift (K.eval (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P))) C
  have habs : -(1 / (4 * σ)) ≤
      RealValuedLattice.rel (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P (.t z T x)) (K.eval (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P)) -
      RealValuedLattice.rel (Z.L.lift (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P (.t z T x)))
        (Z.L.lift (K.eval (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P))) :=
    (abs_le.1 hlift.1).1
  have hErrBound : 3 / 2 * (Fintype.card (elimInr dep) : ℝ) / σ + 1 / (4 * σ) ≤
      5 * Fintype.card (elimInr dep) / σ := by
    rw [div_add_div _ _ hσ.ne' (by positivity), div_le_div_iff₀ (by positivity) hσ]
    nlinarith
  have hsplit : ((subalgebraMvPolynomial_2 K : ℝ) + 1) * (5 * (Fintype.card (elimInr dep) : ℝ) / σ) =
      (subalgebraMvPolynomial_2 K : ℝ) * (5 * Fintype.card (elimInr dep) / σ) + 5 * Fintype.card (elimInr dep) / σ := by ring
  linarith

end Arithmetic.AbcPolynomialMethod
