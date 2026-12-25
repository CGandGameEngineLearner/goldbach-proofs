import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.ArithmeticCondition

open scoped BigOperators
noncomputable section
namespace Arithmetic.AbcPolynomialMethod
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (intermediateFieldAlgebraicClosure SubalgebraEndIdemSupportIdentityData aevalEqZero_3 fIff)
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials (ProjectiveVarietiesCondition elimInr idealMvPowerSeries finsuppWeight submoduleDep_10 submoduleDep_9 valuationLtOne_2)

section CMFieldPropertiesImpl
variable {ι V : Type} {L : Type*} [Lattice L]

private theorem evalBoundInProof_20 (f : IhCases ι V → L) (w : V) (ws : List V) (T : Finset ι)
    (θ : ℝ) :
    ∀ v ∈ w :: ws, f (.t v T θ) ≤ (zMod_41 w ws T θ).eval f := by
  intro v hvImpl
  unfold zMod_41 submoduleInProof_6.submoduleInProof_45
  induction ws with
  | nil =>
    rw [List.mem_singleton] at hvImpl
    subst hvImpl
    rfl
  | cons u us ih =>
    simp only [List.map_cons, List.foldr_cons, submoduleInProof_6.eval]
    rcases List.mem_cons.1 hvImpl with rfl | hv'
    · exact (ih List.mem_cons_self).trans le_sup_right
    · rcases List.mem_cons.1 hv' with rfl | hv''
      · exact le_sup_left
      · exact (ih (List.mem_cons_of_mem _ hv'')).trans le_sup_right

private theorem forAllData_25 (q : IhCases ι V → Prop) (w : V) (ws : List V) (T : Finset ι)
    (θ : ℝ) (h : ∀ v, q (.t v T θ)) : (zMod_41 w ws T θ).ForAllDataInProof q := by
  unfold zMod_41 submoduleInProof_6.submoduleInProof_45
  induction ws with
  | nil => exact h w
  | cons u us ih =>
    simp only [List.map_cons, List.foldr_cons, submoduleInProof_6.ForAllDataInProof]
    exact ⟨h u, ih⟩
end CMFieldPropertiesImpl

section Cells
variable {p : ℕ} {ι : Type} {dep : ι → ℕ}

private theorem sBoundHzeroLe [Fact p.Prime] {N : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {κ : Type} (G : SubalgebraEndIdemSupportIdentityData N κ)
    (f : N.toSubmoduleSystem.subalgebraEnd) {s s' : Set κ}
    (h : ∀ u t, t ∈ s → G.π u * f * G.π t ≠ 0 → u ∈ s') :
    (G.intermediateFieldGt s).subInProof_3 f ≤ G.intermediateFieldGt s' := by
  classical
  refine G.sBound_3 fun t ht => ?_
  have hzeroImpl : G.degreeOfEqMinpoly s'ᶜ * f * G.π t = 0 := by
    simp only [SubalgebraEndIdemSupportIdentityData.degreeOfEqMinpoly, Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with hu
    · by_contra hNeInProof
      exact hu (h u t ht hNeInProof)
    · simp
  have hsplit : f * G.π t = G.degreeOfEqMinpoly s' * (f * G.π t) := by
    have h1 : G.degreeOfEqMinpoly s' + G.degreeOfEqMinpoly s'ᶜ = 1 := by
      rw [← G.unionEqAdd disjoint_compl_right, Set.union_compl_self, G.univEqOne_2]
    calc f * G.π t = (G.degreeOfEqMinpoly s' + G.degreeOfEqMinpoly s'ᶜ) * (f * G.π t) := by rw [h1, one_mul]
      _ = G.degreeOfEqMinpoly s' * (f * G.π t) := by rw [add_mul, ← mul_assoc      (G.degreeOfEqMinpoly s'ᶜ), hzeroImpl, add_zero]
  change (Sub.subInProof_3 (G.degreeOfEqMinpoly {t}) ⊤).subInProof_3 f ≤ Sub.subInProof_3 (G.degreeOfEqMinpoly s') ⊤
  rw [← Sub.mulIdentity_15, G.inlIdentitySumEqSingleEq, hsplit, Sub.mulIdentity_15]
  exact Sub.monotoneLLe _ le_top

private theorem hneSupportLe [Fact p.Prime] [Fintype ι] [DecidableEq ι]
    (shift : AddSubmonoidPderivCondition) (Z : PrimeDepElimInrDepData p dep) (ω : ι → ℝ) (φ : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep)
    {s s' : Set (elimInr dep → ℕ)}
    (h : ∀ a ∈ φ.support, ∀ u t, t ∈ s →
      depInProof_31 p ω u = depInProof_31 p ω t + finsuppWeight p ω a → u ∈ s') :
    (Z.G.intermediateFieldGt s).subInProof_3 (Z.ϱ φ) ≤ Z.G.intermediateFieldGt s' := by
  refine sBoundHzeroLe Z.G _ fun u t ht hNeInProof => ?_
  obtain ⟨a, ha, hne'⟩ :
      ∃ a ∈ φ.support, Z.G.π u * Z.ϱ (MvPolynomial.monomial a 1) * Z.G.π t ≠ 0 := by
    by_contra hallImpl
    simp only [not_exists, not_and, ne_eq, not_not] at hallImpl
    apply hNeInProof
    conv_lhs => rw [φ.as_sum]
    simp only [map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hm : MvPolynomial.monomial a (φ.coeff a) =
        φ.coeff a • MvPolynomial.monomial a (1 : intermediateFieldAlgebraicClosure p) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hm, map_smul, mul_smul_comm, smul_mul_assoc, hallImpl a ha, smul_zero]
  exact h a ha u t ht ((shift p ι dep Z).1 a t u hne' ω)

private theorem depIdentity_76 [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (t : elimInr dep → ℕ) :
    depInProof_31 p (valuationLtOne_2 T) t = ∑ β ∈ aevalEqZero_3 dep T, elimInrDep_5 p t β := by
  simp only [depInProof_31, valuationLtOne_2, aevalEqZero_3, Finset.sum_filter, ite_mul, one_mul, zero_mul]

private theorem valueNonneg_419 (t : elimInr dep → ℕ) (β : elimInr dep) : 0 ≤ elimInrDep_5 p t β := by
  unfold elimInrDep_5
  positivity

private theorem sumNonnegOneApplyLe [Fintype ι] (t : elimInr dep → ℕ) :
    0 ≤ depInProof_31 p (1 : ι → ℝ) t :=
  Finset.sum_nonneg fun β _ => by
    rw [Pi.one_apply, one_mul]
    exact valueNonneg_419 t β
end Cells

theorem hdistLog : DepConditionHeightTransferCondition := by
  intro scale shift len signIdentity isOpenMemTarget word point p _ ι _ _ dep n a e σ S z w ws T T' x x' hT hTT' hz
  set P := distBound_6 (Fintype.card (elimInr dep)) n a e σ
  obtain ⟨hΔ, hArithmeticIdentity_2, heN, hMulEqMulNonneg_5, -, -, hσ, -⟩ := scale _ n a e σ P S.sizes rfl
  set b : ℝ := (Fintype.card (elimInr dep) : ℝ) with hb
  have hb1 : (1 : ℝ) ≤ b := by
    rw [hb]
    exact_mod_cast S.sizes.blocks
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have he := S.sizes.completionIdentity
  have hσ1 : 1 ≤ σ := by nlinarith
  have hCardEqLeAddRight : σ ≤ p := (le_self_pow₀ hσ1 (by norm_num : (3 : ℕ) ≠ 0)).trans S.prime
  have hNpos : 0 < P.N := by linarith
  have hAddIdentity_324 : (1 + e) * P.N ≤ p := by nlinarith
  obtain ⟨π, hπ⟩ := S.dist
  have hE :=
    point p ι dep π S.E hπ ((1 + e) * P.N) (x * P.N) z (w :: ws) T (mul_pos (by linarith) hNpos)
      hAddIdentity_324 hz
  have hT' : T'.Nonempty := hT.mono hTT'
  have hSignIdentityIdentity := signIdentity p ι dep n a e σ S
  have hW := word p ι dep n a e σ S (zMod_41 w ws T (x + x' + e))
    (forAllData_25 _ w ws T _ fun _ => hT)
  have argumentInProof_6 := isOpenMemTarget p ι dep n a e σ S z T' x' hT'
  set Jm := (zMod_41 w ws T (x + x' + e)).eval S.Z.cardIdentity
  have hBaseChangeIdentity_3 : ∀ v ∈ w :: ws, S.Z.cardIdentity (.t v T (x + x' + e)) ≤ Jm :=
    evalBoundInProof_20 S.Z.cardIdentity w ws T _
  have hLiftEqLeSupRight : S.Z.L.lift (S.X.idealMvPowerSeries P) ≤ Jm := le_sup_right.trans (hBaseChangeIdentity_3 w List.mem_cons_self)
  set sz : Set (elimInr dep → ℕ) :=
    {t | ∑ β ∈ aevalEqZero_3 dep T', (elimInrDep_5 p t β - P.Δ + 6) ≤ x' * P.N} with heightLeFinrank
  have hzeroImpl : (S.Z.G.intermediateFieldGt sz).subInProof_3 (S.Z.ϱ 0) ≤ Jm := by
    rw [map_zero, Sub.botIdentity]
    exact bot_le
  have haddImpl : ∀ f g, (S.Z.G.intermediateFieldGt sz).subInProof_3 (S.Z.ϱ f) ≤ Jm →
      (S.Z.G.intermediateFieldGt sz).subInProof_3 (S.Z.ϱ g) ≤ Jm → (S.Z.G.intermediateFieldGt sz).subInProof_3 (S.Z.ϱ (f + g)) ≤ Jm :=
    fun f g hf hg => by
    rw [map_add]
    exact (Sub.addBound_11 _ _ _).trans (sup_le hf hg)
  have hsub : aevalEqZero_3 dep T ⊆ aevalEqZero_3 dep T' := fun β hβ => by
    simp only [aevalEqZero_3, Finset.mem_filter] at hβ ⊢
    exact ⟨hβ.1, hTT' hβ.2⟩
  have hcard : ((aevalEqZero_3 dep T').card : ℝ) ≤ b := by
    rw [hb]
    exact_mod_cast Finset.card_le_univ _
  have hlowImpl : ∀ v ∈ w :: ws, ∀ φ ∈ submoduleDep_10 p dep (intermediateFieldAlgebraicClosure p) (valuationLtOne_2 T) (x * P.N),
      (S.Z.G.intermediateFieldGt sz).subInProof_3 (S.Z.ϱ (S.E v * φ)) ≤ Jm := by
    intro v hvImpl φ hφ
    rw [map_mul, Sub.mulIdentity_15]
    refine (Sub.monotoneLLe _ (hneSupportLe shift S.Z.toPrimeDepElimInrDepData (valuationLtOne_2 T) φ
      (s' := {t | ∑ β ∈ aevalEqZero_3 dep T, (elimInrDep_5 p t β - P.Δ + 6) ≤ (x + x' + e) * P.N})
      ?_)).trans
      (le_sup_left.trans (hBaseChangeIdentity_3 v hvImpl))
    intro c hc u t ht hut
    have hc' : finsuppWeight p (valuationLtOne_2 T) c ≤ x * P.N := ((MvPolynomial.mem_restrictSupport_iff _).1 hφ) hc
    rw [depIdentity_76, depIdentity_76] at hut
    have hmono :
        ∑ β ∈ aevalEqZero_3 dep T, elimInrDep_5 p t β ≤ ∑ β ∈ aevalEqZero_3 dep T', elimInrDep_5 p t β :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun β _ _ => valueNonneg_419 t β
    rw [heightLeFinrank] at ht
    simp only [Set.mem_ofPred_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul] at ht ⊢
    have h1 : ((aevalEqZero_3 dep T').card : ℝ) * P.Δ ≤ b * P.Δ :=
      mul_le_mul_of_nonneg_right hcard (by linarith)
    have h2 : 0 ≤ ((aevalEqZero_3 dep T).card : ℝ) * (P.Δ - 6) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    nlinarith
  have hAddBound_17 : ∀ χ ∈ submoduleDep_9 p dep (intermediateFieldAlgebraicClosure p) 1 ((1 + e) * P.N),
      (S.Z.G.intermediateFieldGt sz).subInProof_3 (S.Z.ϱ χ) ≤ Jm := by
    intro χ hχ
    refine (hneSupportLe shift S.Z.toPrimeDepElimInrDepData 1 χ ?_).trans
      (hSignIdentityIdentity.2.2.1.trans hLiftEqLeSupRight)
    intro c hc u t _ hut
    have hc' : (1 + e) * P.N ≤ finsuppWeight p 1 c := ((MvPolynomial.mem_restrictSupport_iff _).1 hχ) hc
    have := sumNonnegOneApplyLe (p := p) t
    simp only [Set.mem_ofPred_eq]
    linarith
  have hzmImpl : S.Z.cardIdentity (.t z T' x') ≤ Jm := by
    refine sup_le ?_ hLiftEqLeSupRight
    obtain ⟨y, hy, χ, hχ, hScale_3⟩ := Submodule.mem_sup.1 hE
    rw [← hScale_3]
    refine haddImpl y χ ?_ (hAddBound_17 χ hχ)
    refine Submodule.iSup_induction _ (motive := fun f => (S.Z.G.intermediateFieldGt sz).subInProof_3 (S.Z.ϱ f) ≤ Jm) hy
      (fun v f hf => ?_) hzeroImpl haddImpl
    refine Submodule.iSup_induction _ (motive := fun f => (S.Z.G.intermediateFieldGt sz).subInProof_3 (S.Z.ϱ f) ≤ Jm) hf
      (fun hvImpl g hg => ?_) hzeroImpl haddImpl
    obtain ⟨φ, hφ, rfl⟩ := hg
    exact hlowImpl v hvImpl φ hφ
  set laurentSeries := sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P (.t z T' x')
  set J := (zMod_41 w ws T (x + x' + e)).eval (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P)
  have hLaurentSeriesEqSupLe : laurentSeries ≤ S.X.M P := sup_le inf_le_left hSignIdentityIdentity.2.1
  have hSubmoduleMatrixEqLeSupRight : S.X.submoduleMatrix_5 P ≤ laurentSeries := hSignIdentityIdentity.1.trans le_sup_right
  have hlen := ((len p (elimInr dep) (fIff dep) S.Ω S.Z.N (σ ^ 2) (1 / (4 * σ)) 3 S.X.toMatrixMvPolynomialMatrixZeroLocus P S.Z.G
    (elimInrDep_5 p) S.Z.L laurentSeries J hLaurentSeriesEqSupLe).1 hSubmoduleMatrixEqLeSupRight (hSignIdentityIdentity.1.trans hW.1.1) hW.1.2).1
  have hrel : RealValuedLattice.rel (S.Z.L.lift laurentSeries) (S.Z.L.lift J) ≤
      RealValuedLattice.rel (S.Z.L.lift laurentSeries) (S.Z.cardIdentity (.t z T' x')) :=
    sub_le_sub_left (RealValuedLattice.strict.monotone (inf_le_inf_left _ (hzmImpl.trans hW.2.1))) _
  have hSpaceMvPolynomial : 0 < σ := by linarith
  have hsum : (18 / 5 * b + 3 / 4) / σ + 1 / (4 * σ) = (18 / 5 * b + 1) / σ := by
    field_simp
    ring
  calc RealValuedLattice.rel laurentSeries J ≤ RealValuedLattice.rel (S.Z.L.lift laurentSeries) (S.Z.L.lift J) + 1 / (4 * σ) := by
        linarith [(abs_le.1 hlen).2]
    _ ≤ (18 / 5 * b + 3 / 4) / σ + 1 / (4 * σ) := by linarith [argumentInProof_6.2]
    _ = (18 / 5 * b + 1) / σ := hsum
    _ ≤ 5 * b / σ := div_le_div_of_nonneg_right (by linarith) hSpaceMvPolynomial.le

end Arithmetic.AbcPolynomialMethod
