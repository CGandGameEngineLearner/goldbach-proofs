import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.ArithmeticCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.ExistsLimSig
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.RankDimensionComparison.ArithmeticAbelianHeightsCondition

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AbcPolynomialMethod
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (intermediateFieldAlgebraicClosure subringInProof MatrixMvPolynomialMatrixZeroLocus IdealIndRenameBindData natDegreeNeEval aevalIdentity_3 existsCastSubmatrix morGt fIff aevalEqZero_3)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryMeasureRealMonoTheory (ArithmeticAbelianHeightsCondition_2 measurableSetBound_2 sumIdentity_175
  singleIdentity_52 singleEqMorGt cellEqFIff aevalIdentityEqSum)

section Sets
variable {B : Type}

private theorem subringIdentity_33 (P : IdealIndRenameBindData) : P.subringInProof_28 \ P.subringPadicAlgCl = P.subringInProof_28 ∩
    ((⋃ β : B, {ω : subringInProof B | P.A + P.Δ ≤ morGt ω β}) ∪ ⋃ β : B, {ω : subringInProof B | P.R ≤ (ω β).2}) := by
  ext ω
  simp only [IdealIndRenameBindData.subringInProof_28, IdealIndRenameBindData.subringPadicAlgCl, IdealIndRenameBindData.subringInProof_49, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union,
    Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hM, hg⟩
    refine ⟨hM, ?_⟩
    by_contra h
    push Not at h
    exact hg ⟨fun β => ⟨(hM β).1, h.1 β⟩, fun β => ⟨(hM β).2, h.2 β⟩⟩
  · rintro ⟨hM, h⟩
    refine ⟨hM, fun ⟨hvImpl, hx⟩ => ?_⟩
    rcases h with ⟨β, hβ⟩ | ⟨β, hβ⟩
    · exact (not_le.2 (hvImpl β).2) hβ
    · exact (not_le.2 (hx β).2) hβ

private theorem subringInclusion_2 (P : IdealIndRenameBindData) : (P.subringPadicAlgCl : Set (subringInProof B)) ⊆ P.subringInProof_28 :=
  fun _ hω β => ⟨(hω.1 β).1, (hω.2 β).1⟩
end Sets

section mEInProof
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {κ : ℝ}

private theorem existsSub_10 (X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ) (P : IdealIndRenameBindData) (z : B → ℤ) :
    ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, rank (g S) = rank S) ∧
      (∀ s t c, g (X.Y 0 s t c) = X.Y z s t c) ∧ g (X.M P) = X.M P ∧ g (X.submoduleMatrix_5 P) = X.submoduleMatrix_5 P := by
  obtain ⟨g, len, hg⟩ := X.move z
  have level : ∀ s t c, s ≤ t → ArithmeticAbelianHeightsCondition_2 X.C g {ω | c ≤ natDegreeNeEval s t ω} := fun s t c h =>
    ⟨measurableSetBound_2 s t c, by rw [← X.oneIdentity_7, hg, X.fix z s t c h]⟩
  have v : ∀ β c, ArithmeticAbelianHeightsCondition_2 X.C g {ω | c ≤ morGt ω β} := fun β c => by
    simpa only [singleEqMorGt] using level (Pi.single β 1) (Pi.single β 1) c le_rfl
  have x : ∀ β c, ArithmeticAbelianHeightsCondition_2 X.C g {ω : subringInProof B | c ≤ (ω β).2} := fun β c => by
    simpa only [singleIdentity_52] using level 0 (Pi.single β 1) c zero_le
  have M : ArithmeticAbelianHeightsCondition_2 X.C g P.subringInProof_28 := by
    have : P.subringInProof_28 = ⋂ β : B, ({ω : subringInProof B | P.A ≤ morGt ω β} ∩ {ω | 0 ≤ (ω β).2}) := by
      ext ω
      simp [IdealIndRenameBindData.subringInProof_28]
    rw [this]
    exact .memIInter fun β => (v β P.A).aevalIdentity_24 (x β 0)
  have K : ArithmeticAbelianHeightsCondition_2 X.C g (P.subringInProof_28 \ P.subringPadicAlgCl) := by
    rw [subringIdentity_33]
    exact M.aevalIdentity_24 ((ArithmeticAbelianHeightsCondition_2.indicatorInProof_2 fun β => v β _).mvPolynomialNeAeval_2 (ArithmeticAbelianHeightsCondition_2.indicatorInProof_2 fun β => x β _))
  exact ⟨g, len, hg, M.2, K.2⟩

private theorem cellEqReal (X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ) (P : IdealIndRenameBindData) {E : Set (subringInProof B)}
    (hE : MeasurableSet E) :
    rank (X.C.cell E ⊓ X.M P) - rank (X.C.cell E ⊓ X.submoduleMatrix_5 P) = (existsCastSubmatrix j κ).real (E ∩ P.subringPadicAlgCl) := by
  have hM := P.measurableSetSubring (B := B)
  have hK := hM.diff (P.measurableSetSubring_2 (B := B))
  rw [MatrixMvPolynomialMatrixZeroLocus.M, MatrixMvPolynomialMatrixZeroLocus.submoduleMatrix_5, ← X.C.hCellIdentity _ _ hE hM, ← X.C.hCellIdentity _ _ hE hK,
    cellEqFIff X (hE.inter hM), cellEqFIff X (hE.inter hK), Set.inter_sdiff_distrib_left,
    measureReal_sdiff (Set.inter_subset_inter_right _ (subringInclusion_2 P))
      (hE.inter P.measurableSetSubring_2)]
  ring

private theorem subEqReal_2 (X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ) (P : IdealIndRenameBindData) (z : B → ℤ) (s t : B → ℝ≥0) (c : ℝ) :
    rank (X.Y z s t c ⊓ X.M P) - rank (X.Y z s t c ⊓ X.submoduleMatrix_5 P) =
      (existsCastSubmatrix j κ).real ({ω | c ≤ natDegreeNeEval s t ω} ∩ P.subringPadicAlgCl) := by
  obtain ⟨g, len, hg, hM, hK⟩ := existsSub_10 X P z
  rw [← hg, ← hM, ← hK, ← g.map_inf, ← g.map_inf, len, len, X.oneIdentity_7]
  exact cellEqReal X P (measurableSetBound_2 s t c)
end mEInProof

private theorem injectiveInProof_109 {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)}
    {f : M.toSubmoduleSystem.subalgebraEnd} (h : IsUnit f) : Function.Injective f.1 := by
  obtain ⟨u, rfl⟩ := h
  refine Function.LeftInverse.injective (g := (↑u⁻¹ : M.toSubmoduleSystem.subalgebraEnd).1) fun x => ?_
  calc (↑u⁻¹ : M.toSubmoduleSystem.subalgebraEnd).1 ((u : M.toSubmoduleSystem.subalgebraEnd).1 x)
      = ((↑u⁻¹ * ↑u : M.toSubmoduleSystem.subalgebraEnd)).1 x := rfl
    _ = x := by rw [u.inv_mul]; rfl

theorem shiftLen : LiftConditionCondition_23 := by
  intro _ shift len cardBound_2 signIdentity p _ ι _ _ dep n a e σ S z T θ hT
  set b := Fintype.card (PrimePowerModules.WittCoordinatePolynomials.elimInr dep)
  set P := distBound_6 b n a e σ
  obtain ⟨eReal_11, fixInProof_3, -⟩ := signIdentity p ι dep n a e σ S
  have hKM : S.X.submoduleMatrix_5 P ≤ S.X.M P := eReal_11.trans fixInProof_3
  have hσ : 0 < σ := by
    obtain ⟨hb1, hn1, ⟨he, -⟩, ⟨ha, -⟩, hl⟩ := S.sizes
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
    exact lt_of_lt_of_le (div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hb' 3)) hn')
      (by linarith)) (pow_pos he 2)) hl
  obtain ⟨π, hd⟩ := S.dist
  set f := S.Z.ϱ (S.E z)
  have inj : Function.Injective f.1 :=
    injectiveInProof_109 ((shift p ι dep S.Z.toPrimeDepElimInrDepData).2 _ (hd.aevalIffSumAlgEquiv z))
  set U := aevalEqZero_3 dep T
  have hUne : U.Nonempty := by
    obtain ⟨l, hl⟩ := hT
    exact ⟨⟨(l, 0), (S.depth l).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩
  set c : ℝ := U.card * P.A - θ * P.N with hc
  set H : Set (PrimePowerModules.WittCoordinatePolynomials.elimInr dep → ℕ) :=
    {t | ∑ β ∈ U, (elimInrDep_5 p t β - P.Δ + 6) ≤ θ * P.N}
  set Y := S.X.Y (fun β => z β.1.1) (aevalIdentity_3 U) 0 c
  have hQ : (S.Z.G.intermediateFieldGt H).subInProof_3 f ≤ S.Z.L.lift Y := by
    refine (Sub.galoisConnectionSub f).l_le (S.Z.G.coordLeWithZero fun t ht => (Sub.galoisConnectionSub f).le_u ?_)
    refine S.Z.point z U t c ?_
    have split : ∑ β ∈ U, (P.A + P.Δ - 6 - elimInrDep_5 p t β) +
        ∑ β ∈ U, (elimInrDep_5 p t β - P.Δ + 6) = U.card * P.A := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun _ _ => by ring, Finset.sum_const,
        nsmul_eq_mul]
    have ht' : ∑ β ∈ U, (elimInrDep_5 p t β - P.Δ + 6) ≤ θ * P.N := ht
    linarith
  have logInProof_161 : S.Z.L.lift Y ≤ S.Z.L.lift (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P (.t z T θ)) := by
    rw [← S.Z.L.hLiftIdentity Y]
    exact S.Z.L.mono (sup_le_sup (inf_comm _ _).le eReal_11)
  simp only [FIffDepPointDepData.cardIdentity, sizeZMod]
  refine ⟨sup_le (hQ.trans logInProof_161) (S.Z.L.mono le_sup_right), ?_⟩
  have two := ((len p _ (fIff dep) S.Ω S.Z.N (σ ^ 2) (1 / (4 * σ)) 3 S.X.toMatrixMvPolynomialMatrixZeroLocus P S.Z.G (elimInrDep_5 p)
    S.Z.L (Y ⊓ S.X.M P ⊔ S.X.submoduleMatrix_5 P) (S.X.idealMvPowerSeries P) (sup_le inf_le_right hKM)).1 le_sup_right eReal_11 fixInProof_3).2
  have join : Y ⊓ S.X.M P ⊔ S.X.submoduleMatrix_5 P ⊔ S.X.idealMvPowerSeries P = S.X.M P ⊓ Y ⊔ S.X.idealMvPowerSeries P := by
    rw [sup_assoc, sup_eq_right.2 eReal_11, inf_comm]
  rw [join, S.Z.L.hLiftIdentity] at two
  have hME_2 := (S.Z.L.length Y).2
  have hAevalIdentityIdentity_5 := subEqReal_2 S.X.toMatrixMvPolynomialMatrixZeroLocus P (fun β => z β.1.1) (aevalIdentity_3 U) 0 c
  set E' := {ω : subringInProof (PrimePowerModules.WittCoordinatePolynomials.elimInr dep) | c + 9 * U.card ≤ natDegreeNeEval (aevalIdentity_3 U) 0 ω}
  have mE' : MeasurableSet E' := measurableSetBound_2 _ _ _
  have hCellIdentity_6 := (S.Z.L.length (S.X.C.cell E')).1
  have hMEIdentity := cellEqReal S.X.toMatrixMvPolynomialMatrixZeroLocus P mE'
  have sumsImpl : ∀ ω : subringInProof (PrimePowerModules.WittCoordinatePolynomials.elimInr dep), natDegreeNeEval (aevalIdentity_3 U) 0 ω = ∑ β ∈ U, (ω β).1 :=
    fun ω => by rw [sumIdentity_175, aevalIdentityEqSum]
  have hsub : S.Z.L.lift (S.X.C.cell E') ≤ S.Z.G.intermediateFieldGt H := by
    refine (S.Z.L.lift_le E' mE').trans (S.Z.G.sBoundSubLe fun t ht _ => ?_)
    obtain ⟨ω, ⟨hω, -⟩, aevalInProof_80⟩ := ht
    have hlinImpl : c + 9 * U.card ≤ ∑ β ∈ U, (ω β).1 := by rw [← sumsImpl]; exact hω
    have powNeZero : ∀ β ∈ U, elimInrDep_5 p t β - P.Δ + 6 ≤ P.A + 9 - (ω β).1 := fun β _ => by
      have := (abs_le.1 (aevalInProof_80 β)).1
      simp only [IdealIndRenameBindData.y] at this
      linarith
    have total := Finset.sum_le_sum powNeZero
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at total
    change ∑ β ∈ U, (elimInrDep_5 p t β - P.Δ + 6) ≤ θ * P.N
    linarith
  have hME : rank ((S.Z.G.intermediateFieldGt H).subInProof_3 f) = rank (S.Z.G.intermediateFieldGt H) :=
    ComplSubsetComplComplUnionTheory.addZero_2 inj _
  have diteEqLeftOfEqTrue := powLePowLeftSuccLeSuccLe hsub
  have complexInProof_14 := cardBound_2 _ (fIff dep) σ c (9 * U.card) U hσ (by positivity) hUne
  have cover : {ω | c ≤ natDegreeNeEval (aevalIdentity_3 U) 0 ω} ∩ P.subringPadicAlgCl ⊆ (E' ∩ P.subringPadicAlgCl) ∪
      {ω | c ≤ ∑ β ∈ U, (ω β).1 ∧ ∑ β ∈ U, (ω β).1 ≤ c + 9 * U.card} := by
    rintro ω ⟨hω, hg⟩
    by_cases deep : c + 9 * U.card ≤ natDegreeNeEval (aevalIdentity_3 U) 0 ω
    · exact .inl ⟨deep, hg⟩
    · have hScIdentity_4 : c ≤ natDegreeNeEval (aevalIdentity_3 U) 0 ω := hω
      rw [sumsImpl] at hScIdentity_4 deep
      exact .inr ⟨hScIdentity_4, (not_le.1 deep).le⟩
  have mass := (measureReal_mono (μ := existsCastSubmatrix (fIff dep) (σ ^ 2)) cover (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  have triImpl := RealValuedLattice.relBound_2 (S.Z.L.lift (S.X.M P ⊓ Y ⊔ S.X.idealMvPowerSeries P))
    (S.Z.L.lift Y ⊔ S.Z.L.lift (S.X.idealMvPowerSeries P)) ((S.Z.G.intermediateFieldGt H).subInProof_3 f ⊔ S.Z.L.lift (S.X.idealMvPowerSeries P))
  have sup := RealValuedLattice.relLeENNReal (S.Z.L.lift Y) ((S.Z.G.intermediateFieldGt H).subInProof_3 f) (S.Z.L.lift (S.X.idealMvPowerSeries P))
  have hRelIdentity_6 : RealValuedLattice.rel (S.Z.L.lift Y) ((S.Z.G.intermediateFieldGt H).subInProof_3 f) =
      rank (S.Z.L.lift Y) - rank ((S.Z.G.intermediateFieldGt H).subInProof_3 f) := by
    rw [RealValuedLattice.rel, inf_eq_right.2 hQ]
    rfl
  have card : (U.card : ℝ) ≤ b := Nat.cast_le.2 (Finset.card_le_univ U)
  have bound : 2 / 5 * (9 * U.card) / σ + 3 * (1 / (4 * σ)) ≤ (18 / 5 * b + 3 / 4) / σ := by
    rw [show 2 / 5 * (9 * (U.card : ℝ)) / σ + 3 * (1 / (4 * σ)) = (18 / 5 * U.card + 3 / 4) / σ by
      field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith) hσ.le
  linarith

end Arithmetic.AbcPolynomialMethod
