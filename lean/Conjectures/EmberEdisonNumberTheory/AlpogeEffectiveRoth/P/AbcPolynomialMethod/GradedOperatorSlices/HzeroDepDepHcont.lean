import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.ArithmeticCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.DepEx

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AbcPolynomialMethod
open ArithmeticProofFramework
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (intermediateFieldAlgebraicClosure IdealIndRenameBindData CardSubMembershipCondition fIff aevalEqZero_3 aevalIdentity_3 subalgebraMvPolynomial_2 atomSupEq)
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials (elimInr idealMvPowerSeries submoduleDep_5 wittVector_2 submoduleDep submoduleDep_6 submoduleDep_4 valuationLtOne_2 ev depIffSupport depIffSupport_4 depIffSupport_5)

section Spaces
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem submoduleDepBound_25 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ < γ') :
    submoduleDep p dep (intermediateFieldAlgebraicClosure p) ω γ ≤ submoduleDep_6 p dep (intermediateFieldAlgebraicClosure p) ω γ' :=
  fun _ hQ => depIffSupport_4.2 fun a ha => lt_of_le_of_lt (depIffSupport.1 hQ a ha) h

private theorem submoduleDepBound_20 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    submoduleDep_6 p dep (intermediateFieldAlgebraicClosure p) ω γ ≤ submoduleDep_6 p dep (intermediateFieldAlgebraicClosure p) ω γ' :=
  fun _ hQ => depIffSupport_4.2 fun a ha => lt_of_lt_of_le (depIffSupport_4.1 hQ a ha) h

private theorem submoduleDepBound_22 {y : PrimePowerModules.WittCoordinatePolynomials.Pt p ι (intermediateFieldAlgebraicClosure p)} {ω : ι → ℝ} {θ θ' : ℝ}
    (h : θ' ≤ θ) :
    submoduleDep_4 dep (intermediateFieldAlgebraicClosure p) y ω θ ≤ submoduleDep_4 dep (intermediateFieldAlgebraicClosure p) y ω θ' :=
  fun _ hQ => depIffSupport_5.2 fun a ha => lt_of_le_of_lt h (depIffSupport_5.1 hQ a ha)

private theorem depIdentity_22 {n : ℕ} (hDepPos_3 : ∀ l, dep l ≤ n) (z : ι → ℤ) :
    ev (intermediateFieldAlgebraicClosure p) dep (wittVector_2 p (intermediateFieldAlgebraicClosure p) fun l => (((z l : ZMod (p ^ n))).val : ℤ)) =
      ev (intermediateFieldAlgebraicClosure p) dep (wittVector_2 p (intermediateFieldAlgebraicClosure p) z) :=
  PrimePowerModules.WittCoordinatePolynomials.evalIdentity_5 fun l =>
    PrimePowerModules.WittCoordinatePolynomials.wittVectorIdentity_5 (G.AtomsMeasurableSetBiInterTheory.zModZMOD (hDepPos_3 l) _)

private theorem submoduleSubmoduleLeSubmoduleDep [DecidableEq ι] (N N' : ℝ) :
    ∀ x : submoduleInProof_6 (IhCases ι (ι → ℤ)), submoduleSubmodule_4 p dep N N' x ≤ submoduleDep_6 p dep (intermediateFieldAlgebraicClosure p) 1 N'
  | .atom (.t _ _ _) => inf_le_right
  | .atom (.c _ _) => inf_le_right
  | .sup x _ => inf_le_left.trans (submoduleSubmoduleLeSubmoduleDep N N' x)
  | .inf x y => sup_le (submoduleSubmoduleLeSubmoduleDep N N' x) (submoduleSubmoduleLeSubmoduleDep N N' y)
end Spaces

section CMFieldPropertiesImpl
variable {ι : Type}

private theorem pointEqMul {V V' : Type} (e : ℝ) (g : V → V') (w : V) (ws : List V)
    (T : Finset ι) (c : ℝ) :
    ((zMod_41 w ws T c).map (maxIdentitySubmodule e)).map (G.pointInProof g) =
      zMod_41 (g w) (ws.map g) T ((1 - e) * c - e) := by
  induction ws with
  | nil => rfl
  | cons v ws ih =>
    simp only [zMod_41, submoduleInProof_6.submoduleInProof_45, List.map_cons, List.foldr_cons] at ih ⊢
    exact congrArg (submoduleInProof_6.sup _) ih

private theorem pointForAllData {V : Type} (e : ℝ) (g : V → ι → ℤ) {k : ℕ} {K : submoduleInProof_6 (IhCases ι V)}
    (hK : K.ForAllDataInProof (IhCases.SubringLamCondition k)) : ((K.map (maxIdentitySubmodule e)).map (G.pointInProof g)).ForAllDataInProof NatAbsMinCondition := by
  have h : (K.map (maxIdentitySubmodule e)).ForAllDataInProof fun a => NatAbsMinCondition (G.pointInProof g a) :=
    submoduleInProof_6.ForAllDataInProof.accCard (fun a ha => by
      cases a with
      | t z T θ => exact ha.1
      | c ω γ => exact ha.1) hK
  exact submoduleInProof_6.ForAllDataInProof.accCard (fun _ ha => ha) h
end CMFieldPropertiesImpl

section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : Ultralimits.BotStepLinesCases W n} {κ : ℝ}
  {X : G.matrixInProof_2 dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ n)}

private theorem pointIdentity_12 (d : CardSubMembershipCondition ζ κ (fIff dep) X) (Y : SubComapBoundInfLeDepData p W.M (fIff dep) κ)
    (hY : Y.toMatrixMvPolynomialMatrixZeroLocus = d.aMemIntermediateField) {s : UltrafilterTendstoAtTopRepData} {P : IdealIndRenameBindData} {σ : ℝ} (hNeInProof : Nonempty (G.FamElimInrDepNilData dep))
    (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N) {V : Type} (y : V → ι → ℤ)
    (x : submoduleInProof_6 (IhCases ι V)) :
    G.subInProof_4 s ζ X σ y x =
      (x.map (G.pointInProof fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))).eval (sizeZMod Y.toMatrixMvPolynomialMatrixZeroLocus P) := by
  unfold G.subInProof_4
  rw [submoduleInProof_6.evalIdentity_8, submoduleInProof_6.evalIdentity_17, hY]
  congr 1
  funext a
  cases a with
  | t z T θ => exact G.depDepIdentity.depIdentity_7 d hNeInProof hA hN hΔ _ T θ
  | c ω γ => exact G.depDepIdentity.valAlgebraMap d hNeInProof hA hN hΔ ω γ
end Prime

theorem hzeroDepDepHcont : ArithmeticCondition_53 := by
  intro scale aMemIntermediateField submoduleIdentity cells upper lower unit depConstantTuple bound ι _ _ dep n c E hNeInProof hDepPos_3 hc hE
  obtain ⟨ha3Impl, hexpImpl, hENNRealGt, modelInProof_49⟩ := bound ι dep n c E (sqrtLog (c * n))
    (Fintype.card (elimInr dep)) (logSqrtLog c n E) hNeInProof hDepPos_3 hc hE rfl rfl rfl
  set b : ℝ := (Fintype.card (elimInr dep) : ℝ) with hb
  set a : ℝ := (sqrtLog (c * n) : ℝ) with ha
  set F : ℝ := (logSqrtLog c n E : ℝ) with hF
  have hDepIdentity_17 : Nonempty (G.FamElimInrDepNilData dep) := ⟨⟨(hNeInProof.some, 0), (hDepPos_3 hNeInProof.some).1⟩⟩
  have hb1 : 1 ≤ Fintype.card (elimInr dep) := Fintype.card_pos_iff.2 hDepIdentity_17
  have hIfPosIdentity : (1 : ℝ) ≤ b := by rw [hb]; exact_mod_cast hb1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (hDepPos_3 hNeInProof.some).1.trans_le (hDepPos_3 hNeInProof.some).2
  have hMap_7 : (4 : ℝ) ≤ E := by exact_mod_cast hE
  set e : ℝ := 1 / (E : ℝ) with he
  have he0 : 0 < e := by positivity
  have hBijectiveKerEqSpanEq : e ≤ 1 / 4 := by rw [he]; exact one_div_le_one_div_of_le (by norm_num) hMap_7
  have hOneLeMul_5 : (E : ℝ) = 1 / e := by rw [he, one_div_one_div]
  have hna : 0 < (n : ℝ) * a := by positivity
  let s : UltrafilterTendstoAtTopRepData := ⟨n * a, e / (2 * b), hna, by positivity⟩
  have hsN : s.N = e / (2 * b) / (n * a) := rfl
  have coeffInProof_53 : b ≤ b ^ 3 := le_self_pow₀ hIfPosIdentity (by norm_num)
  have hMulIdentity_273 : 3 ≤ (n : ℝ) * a := by nlinarith only [hn1, ha3Impl]
  have hE2Impl : (E : ℝ) ≤ (E : ℝ) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have hPowIdentity_846 : 0 ≤ b ^ 3 * ((n : ℝ) * a) * (E : ℝ) := by positivity
  have hmapPow : 5 * b ≤ F := by
    have expInProof_148 : (16 : ℝ) ≤ (E : ℝ) ^ 2 := by nlinarith only [hMap_7]
    have h1 := mul_le_mul hMulIdentity_273 expInProof_148 (by norm_num) hna.le
    have hx := mul_le_mul coeffInProof_53 h1 (by norm_num) (by positivity)
    linarith only [hx, modelInProof_49, hIfPosIdentity]
  have hF1Impl : 1 ≤ F := by linarith
  have hMulEqBy_181 : 2 * b * (n * a) ≤ F * e := by
    rw [he, mul_one_div, le_div_iff₀ (by positivity)]
    have hEMembership :=
      mul_le_mul_of_nonneg_left (mul_le_mul coeffInProof_53 hE2Impl (by positivity) (by positivity)) hna.le
    have h0 : 0 ≤ (n : ℝ) * a * (b * E) := by positivity
    linarith only [hEMembership, h0, modelInProof_49]
  refine ⟨s, ?_, ?_, ?_, ?_, ?_⟩
  · change (n : ℝ) * a ≤ F
    linarith only [hMulEqBy_181, mul_nonneg hna.le (by linarith : 0 ≤ 2 * b - 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ F) (by linarith : 0 ≤ 1 - e)]
  · change e / (2 * b) ≤ 1
    rw [div_le_one (by positivity)]
    linarith
  · change e / (2 * b) / (n * a) ≤ 1
    rw [div_le_one hna, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul hMulIdentity_273 hIfPosIdentity zero_le_one hna.le, hBijectiveKerEqSpanEq]
  · change 1 ≤ F * (e / (2 * b) / (n * a))
    rw [← mul_div_assoc, ← mul_div_assoc, div_div, le_div_iff₀ (by positivity)]
    linarith
  intro p _ _ W ζ σ X V y k hk ex valuationIdentity_2 hσ hp
  have hσ' : ((k : ℝ) + 1) * F ^ 2 ≤ σ := by rw [hF]; exact_mod_cast hσ
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hIntermediateFieldIdentity_2 : (k : ℝ) * F * F ≤ σ := by linarith only [hσ', sq_nonneg F]
  have logHeightInProof_9 : F ≤ k * F * F := by
    have := mul_le_mul hk1Impl (le_mul_of_one_le_left (by linarith) hF1Impl : F ≤ F * F) (by linarith)
      (by linarith)
    linarith only [this]
  have hHmapPowIdentity : 5 ≤ σ := by linarith only [logHeightInProof_9, hIntermediateFieldIdentity_2, hmapPow, hIfPosIdentity]
  have algebraMapInProof_146 : 0 < σ := by linarith
  have expInProof_151 : 320 * b ^ 3 * n * a / e ^ 2 ≤ σ := by
    have he2Impl : e ^ 2 = 1 / (E : ℝ) ^ 2 := by rw [he, div_pow, one_pow]
    rw [he2Impl, div_div_eq_mul_div, div_one]
    linarith only [modelInProof_49, logHeightInProof_9, hIntermediateFieldIdentity_2]
  have sizes : PairFilterLogUpdateCommData (Fintype.card (elimInr dep)) n a e σ :=
    ⟨hb1, (hDepPos_3 hNeInProof.some).1.trans_le (hDepPos_3 hNeInProof.some).2, ⟨he0, hBijectiveKerEqSpanEq⟩, ⟨ha3Impl, hexpImpl⟩, expInProof_151⟩
  set P := distBound_6 (Fintype.card (elimInr dep)) n a e σ with hP
  obtain ⟨h80, -, -, -, -, -, -, hCutEqMin⟩ := scale _ n a e σ P sizes rfl
  have hByIdentity_482 : (125 : ℝ) ≤ p := by
    have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) hHmapPowIdentity 3
    norm_num at h5
    linarith only [h5, hp]
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hByIdentity_482
  have hDepIdentity_14 : ∀ l, dep l ≤ n := fun l => (hDepPos_3 l).2
  have lt : ∀ β : elimInr dep, fIff dep β < n := fun β => lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2
  obtain ⟨fromBlocksIdentity⟩ := ex.blocks (fIff dep) X lt valuationIdentity_2
  let d : CardSubMembershipCondition ζ (σ ^ 2) (fIff dep) X := ⟨ex, lt, valuationIdentity_2, fromBlocksIdentity⟩
  obtain ⟨Y, hY⟩ := aMemIntermediateField p W n ζ (σ ^ 2) (elimInr dep) (fIff dep) X d
  obtain ⟨padicIntDistinct, algebraMapInProof_149⟩ := d.existsAtTop hp2
  obtain ⟨D, ⟨wd⟩, hD⟩ :=
    (algebraMapInProof_149.and (submoduleIdentity p (elimInr dep) (fIff dep) W.M (σ ^ 2) Y.toMatrixMvPolynomialMatrixZeroLocus P padicIntDistinct (1 / (4 * σ))
      (by positivity))).exists
  obtain ⟨M⟩ := hD (by rw [hY]; exact wd)
  obtain ⟨π, ePImpl, hdist, hcell⟩ := cells p ι dep
  have hAddEqBy_141 : 0 ≤ P.R + P.Δ := by
    have hR : P.R = σ ^ 2 := rfl
    rw [hR]
    linarith only [sq_nonneg σ, h80, hIfPosIdentity]
  obtain ⟨Z⟩ := hcell W.M (σ ^ 2) Y.toMatrixMvPolynomialMatrixZeroLocus P D (1 / (4 * σ)) hAddEqBy_141 (hCutEqMin.trans_le hp) M
  let S : PrimeDepDepthDepData p dep n a e σ := ⟨hDepPos_3, sizes, hp, W.M, Y, ePImpl, ⟨π, hdist⟩, Z⟩
  have absoluteValueInProof_13 : P.A = s.A * σ := rfl
  have hPN : P.N = s.N * σ := rfl
  have hMulIdentity_93 : P.Δ = s.ε * P.N := rfl
  have hMulPosIdentity_11 : 0 < P.N := by rw [hPN]; exact mul_pos s.valuePos_7 algebraMapInProof_146
  have logHeightLeFinrank := pointIdentity_12 d Y hY hDepIdentity_17 absoluteValueInProof_13 hPN hMulIdentity_93 y
  have hF0 : 0 ≤ F := by linarith
  refine ⟨fun _ _ => mul_nonneg hF0 (RealValuedLattice.relNonneg _ _), fun _ _ _ => ?_,
    fun _ _ _ => ?_, ?_, ?_⟩
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (RealValuedLattice.relBound_2 _ _ _) hF0
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (RealValuedLattice.relBound_14 _ _ _) hF0
  · intro z w ws T T' a' c' hT hTT' hyp
    rw [logHeightLeFinrank, logHeightLeFinrank, pointEqMul]
    have key := upper p ι dep n a e σ S (fun l => (((y z l : ZMod (p ^ n))).val : ℤ))
      (fun l => (((y w l : ZMod (p ^ n))).val : ℤ))
      (ws.map fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))
      T T' ((1 - e) * (c' - a') - e) ((1 - e) * a' - e) hT hTT' (fun Q hQ hvImpl => ?_)
    · rw [show (1 - e) * (c' - a') - e + ((1 - e) * a' - e) + e = (1 - e) * c' - e by ring] at key
      calc F * RealValuedLattice.rel _ _ ≤ F * (5 * b / σ) := mul_le_mul_of_nonneg_left key hF0
        _ ≤ 1 / k := by
          rw [mul_div_assoc', div_le_div_iff₀ algebraMapInProof_146 (by positivity)]
          have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmapPow hF0)
            (by linarith : (0 : ℝ) ≤ k)
          linarith only [h5, hIntermediateFieldIdentity_2]
    · have hQ' : Q ∈ submoduleDep_6 p dep (intermediateFieldAlgebraicClosure p) 1 ((1 + 3 * e) * ((1 - e) * (s.N * σ))) := by
        refine submoduleDepBound_20 ?_ hQ
        rw [← hPN]
        linarith only [mul_nonneg (mul_nonneg he0.le hMulPosIdentity_11.le) (by linarith : 0 ≤ 1 - 3 * e)]
      have h0 := hyp Q hQ' fun v hv' => by
        refine submoduleDepBound_22 (θ := ((1 - e) * (c' - a') - e) * P.N) ?_ ?_
        · rw [← hPN]
          linarith only [mul_nonneg (mul_nonneg he0.le hMulPosIdentity_11.le) (by linarith : 0 ≤ 1 - 2 * e)]
        · rw [G.depDepIdentity.depIdentity_15 hDepIdentity_14]
          refine hvImpl _ ?_
          rcases List.mem_cons.1 hv' with rfl | h
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_map_of_mem h)
      rw [← depIdentity_22 hDepIdentity_14] at h0
      exact h0
  · intro z T a' K Q hT ha' hK hwK hQ hA
    rw [logHeightLeFinrank, logHeightLeFinrank]
    have hx : e ≤ (1 - e) * a' - e := by
      linarith only [mul_nonneg (by linarith : 0 ≤ 1 - e) (by linarith : 0 ≤ a' - 3 * e),
        mul_nonneg he0.le (by linarith : 0 ≤ 1 - 3 * e)]
    have key := lower p ι dep n a e σ S (fun l => (((y z l : ZMod (p ^ n))).val : ℤ)) T
      ((1 - e) * a' - e)
      ((K.map (maxIdentitySubmodule e)).map (G.pointInProof fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))) hT hx
      (pointForAllData e _ hK) (fun G' hG' => ?_)
    · set K' := (K.map (maxIdentitySubmodule e)).map (G.pointInProof fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))
        with hK'
      have hw : (subalgebraMvPolynomial_2 K' : ℝ) ≤ k := by
        rw [hK', atomSupEq, atomSupEq]
        exact_mod_cast hwK
      have hErrBound : F * ((subalgebraMvPolynomial_2 K' + 1) * (5 * b / σ)) ≤ 1 := by
        rw [← mul_div_assoc, mul_div_assoc', div_le_one algebraMapInProof_146]
        have h1 : ((subalgebraMvPolynomial_2 K' : ℝ) + 1) * (5 * b) ≤ ((k : ℝ) + 1) * F :=
          mul_le_mul (by linarith) hmapPow (by positivity) (by positivity)
        linarith only [mul_le_mul_of_nonneg_left h1 hF0, hσ']
      calc (1 : ℝ) ≤ F * elimInrDep_9 dep n a e - F * ((subalgebraMvPolynomial_2 K' + 1) * (5 * b / σ)) := by linarith
        _ = F * (elimInrDep_9 dep n a e - (subalgebraMvPolynomial_2 K' + 1) * (5 * b / σ)) := by ring
        _ ≤ F * RealValuedLattice.rel _ _ := mul_le_mul_of_nonneg_left key hF0
    · have hQ' :
          ev (intermediateFieldAlgebraicClosure p) dep (wittVector_2 p (intermediateFieldAlgebraicClosure p) fun l => (((y z l : ZMod (p ^ n))).val : ℤ)) Q ≠ 0 := by
        rw [depIdentity_22 hDepIdentity_14]
        exact hQ
      obtain ⟨H, hH, hGH⟩ := unit p ι dep _ Q G' (2 * e * P.N) hQ'
      obtain ⟨h, hmem⟩ := hA H (submoduleDepBound_25 (by
        rw [← hPN]
        linarith only [mul_pos (mul_pos he0 hMulPosIdentity_11) (show 0 < 1 - 3 * e by linarith)]) hH)
      have hFH := depConstantTuple p ι V dep (s.N * σ) e y
        (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) K
        (fun v l => (G.AtomsMeasurableSetBiInterTheory.zModZMOD (hDepPos_3 l).2 _).symm) ⟨Q * H, h⟩ hmem
      rw [show G' = Q * H + (G' - Q * H) by ring]
      exact Submodule.add_mem_sup hFH ⟨hGH, Submodule.sub_mem _ hG' (submoduleSubmoduleLeSubmoduleDep _ _ _ hFH)⟩

end Arithmetic.AbcPolynomialMethod
