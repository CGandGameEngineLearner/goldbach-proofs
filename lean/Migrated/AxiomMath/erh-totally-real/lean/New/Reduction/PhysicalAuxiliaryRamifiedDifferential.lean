import New.Reduction.PhysicalAuxiliaryRamifiedQuadratic
import New.Derivatives.Sharpness.JointStageOrderAdjoint
import New.Derivatives.Sharpness.MarkedStageCubicalFrame

/-! # The integral Rosati comparison for the gradient of the physical auxiliary theta frame -/

noncomputable section

open New New.Raynaud New.Variety New.MarkedFrame NumberField MvPowerSeries
  AlgebraicGeometry CategoryTheory CommRingCat
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open Tate.FormalInverse Tate.LogDerivativeUnitOfCube Tate.LogDerivativeLink Tate.PoincareDefect
open Tate.PartialEvaluation
open scoped Classical MonoidalCategory

namespace ERH.JointStageRealization

attribute [local instance] geometricChartAlgebra
variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]

/-- Differentiating the integral two-point adjoint unit gives an integral series in the
actual algebraic coordinates for the defect of each logarithmic derivative. -/
theorem physicalAuxiliaryRosatiDifferential (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    (a : 𝓞 (P.E s)) (i : P.Φ s) :
    let J := (JointStageRealization.exists_physical P s).choose
    let ρ := ιₚ.comp J.model.K.val.toRingHom
    let Xe := fun j ↦ (J.model.X j).map ρ
    let h := pderiv i (mvLogOf (J.model.U.map ρ))
    ∃ Cₐ : MvPowerSeries (P.Φ s) (valRingCp P.d),
      rescale (fun j ↦ ιₚ (Φ j (a : P.E s))) h -
        (ιₚ (Φ i ((star a : 𝓞 (P.E s)) : P.E s))) • h = (seriesToCp Cₐ).subst Xe := by
  intro J ρ Xe h
  let G := J.chartStage.toIntegralCMStage P s
  let := G.action
  let V := valRingCp P.d
  let χ (b : 𝓞 (P.E s)) (j : P.Φ s) := ιₚ (Φ j (b : P.E s))
  let U := J.model.U.map ρ
  have u₁ : constantCoeff U = 1 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,one,_,_⟩ := physicalAuxiliaryCMComparison P s
    exact one
  have hor (j : P.Φ s) : constantCoeff (Xe j) = 0 := by simp [Xe,J.model.hX₀]
  obtain ⟨Y,hY⟩ := J.exists_originScalarChart P.d
  let S (b : 𝓞 (P.E s)) (j : P.Φ s) :=
    ((formalOrderPullback hY V b) (MvPowerSeries.X j)).map V.subtype
  have cent (b : 𝓞 (P.E s)) (j : P.Φ s) : constantCoeff (S b j) = 0 := by
    simp only [S,constantCoeff_map,formalOrderPullback_center,map_zero]
  have act (b : 𝓞 (P.E s)) : ∀ j, (S b j).subst Xe = rescale (χ b) (Xe j) :=
    J.orderChart_dilates_modelX P.d Y hY b
  let Sp := S (P.d : 𝓞 (P.E s))
  have scaled (j : P.Φ s) : (Xe j).subst (fun l ↦ (P.d : ℂ_[P.d]) • (MvPowerSeries.X l :
      MvPowerSeries (P.Φ s) ℂ_[P.d])) = (Sp j).subst Xe := by
    have eqn := (act (P.d : 𝓞 (P.E s)) j).symm
    simp only [χ, map_natCast, rescale_eq_subst] at eqn
    convert eqn using 2
  have frame := GeometricSuppliers.cubicalFrame_of_jointStage J P.d
  obtain ⟨Q,Vq,pair,symm,axis,power,vu⟩ :=
    Cubical.CubicalFrame.exists_poincareSeries frame P.d Sp (cent _) scaled
  have poin : IsPoincare P.d (C (constantCoeff U)⁻¹ * U) Xe Sp Q Vq := ⟨pair,symm,axis,power,vu⟩
  obtain ⟨W,_,bounded,adj⟩ := J.orderChart_poincareAdjoint P.d Y hY a
  let v := fun j ↦ jac Xe j i
  obtain ⟨int,_⟩ := (ConjugateHostEndpoint.h_eig_modelStage_iff_padic_primitive_X_columns J).mp
    (physical_hasPrimitiveAxes P s) P.d
  have vnorm (j) : ‖v j‖ ≤ 1 := by simpa only [v,jac_apply,Xe,coeff_map,ρ,RingHom.comp_apply,AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using int j i
  have eig : (jac (S (star a))).mulVec v = χ (star a) i • v := by
    funext j
    have eqn := Tate.MulSeriesJacobian.jac_of_subst_eq_rescale hor (cent (star a)) (act (star a))
    have hc := congrFun (congrFun eqn j) i
    rw [Matrix.mul_diagonal] at hc
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      v, mul_comm (χ (star a) i)] using hc
  have qs : swap Q = Q := by rw [swap_eq_rename,symm]
  let f := hy Q v
  have normdef (d) : ‖coeff d (f.subst (S a) - C (χ (star a) i) * f)‖ ≤ 1 :=
    norm_coeff_adjoint_le qs axis (cent a) (cent (star a)) (adj Sp Q Vq poin) eig bounded vnorm d
  let Lg (j : P.Φ s) := pderiv j (mvLogOf U)
  have deriv (j : P.Φ s) : Lg j * U = pderiv j U := by
    have e := deriv_exp_series (constantCoeff_mvLogOf u₁) j
    rw [expSubst_mvLogOf u₁] at e
    exact (mul_comm _ _).trans e.symm
  let Kp := Q.subst (pairParameters Xe Xe)
  have kpair : Kp * (rename Sum.inl U * rename Sum.inr U) =
      C (constantCoeff U) * U.subst (fun j ↦ X (Sum.inl j) + X (Sum.inr j)) := by
    have pp := poin.1
    rw [u₁, inv_one,map_one,one_mul] at pp
    simpa only [Kp,pairParameters,u₁,map_one,one_mul] using pp
  have reading : h - C (constantCoeff h) = f.subst Xe :=
    logDerivative_eq_hy_subst (by simp [u₁]) kpair deriv hor rfl i
  obtain ⟨B,hB⟩ := mem_range_seriesToCp_iff.2 normdef
  have chint : ‖χ (star a) i‖ ≤ 1 := norm_ringOfIntegers_le (ιₚ.comp (Φ i)) (star a)
  let β : V := ⟨χ (star a) i, chint⟩
  let c : V := ⟨constantCoeff h, physicalAuxiliaryLogLinear P s i⟩
  refine ⟨B + C ((1-β)*c), ?_⟩
  have hs := hasSubst_of_constantCoeff_zero hor
  have hsa := hasSubst_of_constantCoeff_zero (cent a)
  have comp : (f.subst (S a)).subst Xe = rescale (χ a) (f.subst Xe) := by
    rw [subst_comp_subst_apply hsa hs,Tate.RescaleSubst.rescale_subst _ hs,funext (act a)]
  have expB := congrArg (subst Xe) hB
  rw [← coe_substAlgHom hs,map_sub,map_mul,coe_substAlgHom,comp,subst_C,← reading] at expB
  change rescale (χ a) h - χ (star a) i • h = _
  have rc : rescale (χ a) (C (constantCoeff h)) = C (constantCoeff h) := by
    ext d
    by_cases hd : d = 0 <;> simp [coeff_rescale,coeff_C,hd]
  rw [map_add,subst_add hs,expB,seriesToCp, map_C,subst_C,map_sub,rc]
  change _ = _ + C ((1 - χ (star a) i) * constantCoeff h)
  rw [smul_eq_C_mul]
  simp only [map_mul,map_sub,map_one]
  ring


/-- On the ramified face the logarithmic differential of the multiplication unit is π times
an integral function in every CM chart reading the physical parameters. -/
theorem physicalRamifiedLieDifferential (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    {T Z : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[P.d]}
    (t₀ : ∀ j, constantCoeff (T j) = 0) (z₀ : ∀ j, constantCoeff (Z j) = 0)
    (tz : ∀ j, (T j).subst Z = MvPowerSeries.X j) (zt : ∀ j, (Z j).subst T = MvPowerSeries.X j)
    (cm : ∀ (a : 𝓞 (P.E s)) j, ∃ H : MvPowerSeries (P.Φ s) (valRingCp P.d),
      rescale (fun l ↦ ιₚ (Φ l (a : P.E s))) (T j) = (seriesToCp H).subst T) :
    let R := (JointStageRealization.exists_physical P s).choose
    let α := ιₚ.comp R.model.K.val.toRingHom
    let mask (j : P.Φ s) : ℂ_[P.d] := if ‖ιₚ (Φ j (P.rE s))‖ < 1 then 1 else 0
    let F := rescale mask (mvLogOf (R.model.U.map α))
    let π := AuxPrimeRamified.ramPi P s
    let V := AuxPrimeRamified.ramQ P s • F - rescale (fun _ ↦ π) F
    (∀ j, ((R.model.X j).map α).subst Z ∈ seriesToCp.range) →
      ∀ i, ∃ B : MvPowerSeries (P.Φ s) (valRingCp P.d),
        (pderiv i V).subst Z = π • seriesToCp B := by
  intro R α mask F π V coord i
  let L := mvLogOf (R.model.U.map α)
  let q := AuxPrimeRamified.ramQ P s
  let h := pderiv i L
  let b := P.rEInt s
  let χ (j : P.Φ s) := ιₚ (Φ j (b : P.E s))
  have hs := hasSubst_of_constantCoeff_zero z₀
  by_cases hi : ‖ιₚ (Φ i (P.rE s))‖ < 1
  · have val (j : P.Φ s) (hj : ‖ιₚ (Φ j (P.rE s))‖ < 1) : χ j = π :=
      by simpa [χ,b] using (AuxPrimeRamified.ramPi_eq P s ⟨j,hj⟩).symm
    have starVal : ιₚ (Φ i ((star b : 𝓞 (P.E s)) : P.E s)) = -π := by
      rw [show star b = -b from P.star_rEInt]
      push_cast
      simpa only [map_neg] using congrArg Neg.neg (val i hi)
    obtain ⟨Cₐ,adj⟩ := physicalAuxiliaryRosatiDifferential P s b i
    let Xe := fun j ↦ (R.model.X j).map α
    change rescale χ h - _ • h = (seriesToCp Cₐ).subst Xe at adj
    rw [starVal] at adj
    choose J hJ using coord
    have j₀ (j) : constantCoeff (J j) = 0 := by
      apply Subtype.ext
      change constantCoeff (seriesToCp (J j)) = 0
      rw [hJ j,Cubical.constantCoeff_subst_of_zero z₀, constantCoeff_map,R.model.hX₀,map_zero]
    have x₀ (j) : constantCoeff (Xe j) = 0 := by simp [Xe,R.model.hX₀]
    have int : (rescale χ h - (-π) • h).subst Z ∈ seriesToCp.range := by
      refine ⟨Cₐ.subst J,?_⟩
      rw [adj, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero x₀) hs, seriesToCp,
        map_subst (hasSubst_of_constantCoeff_zero j₀)]
      exact congrArg (fun f ↦ ((MvPowerSeries.map _ Cₐ).subst f)) (funext hJ)
    obtain ⟨D,hD⟩ := restrict_ramified_comparison P s t₀ z₀ tz zt cm int
    change seriesToCp D = (rescale mask (rescale χ h - (-π) • h)).subst Z at hD
    have commute : rescale mask (rescale χ h) = rescale (fun _ ↦ π) (rescale mask h) := by
      rw [rescale_rescale,rescale_rescale]
      apply congrArg (fun f ↦ rescale f h)
      funext j
      by_cases hj : ‖ιₚ (Φ j (P.rE s))‖ < 1 <;> simp [mask,hj,val]
    have resc (c : ℂ_[P.d]) : rescale mask (c • h) = c • rescale mask h := by
      ext d; simp only [coeff_rescale,coeff_smul]; ring
    have ident : pderiv i V = (-π) • (rescale mask (rescale χ h - (-π) • h)) := by
      have m₁ : mask i = 1 := ite_eq_left hi
      simp only [V,F,Derivation.map_smul,map_sub,pderiv_rescale,m₁,one_smul,commute,resc]
      rw [smul_sub,smul_smul, neg_mul_neg, ← sq,AuxPrimeRamified.ramPi_sq P s]
      change q • rescale mask h - π • _ = _
      module
    refine ⟨-D,?_⟩
    rw [ident,subst_smul hs,← hD,map_neg,neg_smul,smul_neg]
  · refine ⟨0, ?_⟩
    have mz : mask i = 0 := ite_eq_right hi
    simp [V,F,Derivation.map_smul,pderiv_rescale,mz]
    rw [← coe_substAlgHom hs,map_zero]

end ERH.JointStageRealization
