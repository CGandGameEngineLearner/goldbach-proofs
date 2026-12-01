import Lib.GroupScheme.Tate.FormalInverse
import New.Derivatives.Divisibility.AuxPrimeDieudonne
import New.Reduction.PhysicalArithmeticOriginAtlas
import New.Derivatives.Vacuum.VacuumFromNumberFieldModel

/-! # Good-prime Cartier data and weighted Schur divisibility on the normalized physical stage -/

noncomputable section

open New New.Space New.Variety NumberField MvPowerSeries
namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]

/-- One physical coordinate in each marked column measures every rescaling of that
axis exactly. The row can depend on the place, but is fixed before the radii. -/
theorem physical_rescaledCoordinateColumns (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let R := (JointStageRealization.exists_physical P s).choose
    ∃ row : P.Φ s → P.Φ s, ∀ (u : P.Φ s → ℂ_[p]) (τ : P.Φ s),
      let linear (i : P.Φ s) := coeff (Finsupp.single τ 1)
        (((R.model.X i).map (ιₚ.comp R.model.K.val.toRingHom)).rescale u)
      (∀ i, ‖linear i‖ ≤ ‖u τ‖) ∧ ‖linear (row τ)‖ = ‖u τ‖ := by
  intro R
  obtain ⟨bounded, primitive⟩ := (ConjugateHostEndpoint.h_eig_modelStage_iff_padic_primitive_X_columns R).mp
    (JointStageRealization.physical_hasPrimitiveAxes P s) p
  choose row unitColumn using primitive
  refine ⟨row, ?_⟩
  intro u τ linear
  have entry (i : P.Φ s) : ‖linear i‖ =
      ‖u τ‖ * ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ := by
    dsimp only [linear]
    rw [coeff_rescale, Finsupp.prod_single_index (by simp), pow_one, norm_mul, coeff_map]
    rfl
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [entry]
    exact mul_le_of_le_one_right (norm_nonneg _) (bounded i τ)
  · rw [entry, unitColumn, mul_one]

open CategoryTheory AlgebraicGeometry CommRingCat PointFn New.Arakelov New.MarkedFrame in
/-- On the integral point of the physical exit disk, the centered regular coordinates
read each subradius as the maximum norm of its marked linear column. The same row
attains this maximum throughout the closed disk, including collapsed axes. -/
theorem physical_exitCoordinateRadii (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let R := (JointStageRealization.exists_physical P s).choose
    let b := specMap (Parameters.embValRingToValRingCp (p := p)) ≫ integralBase R.chartField.val.toRingHom p
    let o := b ≫ (0 : Over.mk (𝟙 _) ⟶ R.chartStage.principal.group).left
    ∃ row : P.Φ s → P.Φ s, ∀ (u : P.Φ s → ℂ_[p]),
      (∀ i, ‖u i‖ ≤ ‖(P.exists_splitWildExitScale s p i).choose‖) →
      ∃ point : R.ReadsPadicExitCoordinates u, ∀ τ : P.Φ s,
        let linear (i : P.Φ s) :=
          let f := ofSection (R.originCoords i)
          coeff (Finsupp.single τ 1) (seriesToCp (f _ point.choose - C (f _ o)))
        (∀ i, ‖linear i‖ ≤ ‖u τ‖) ∧ ‖linear (row τ)‖ = ‖u τ‖ := by
  intro R b o
  obtain ⟨row, columns⟩ := physical_rescaledCoordinateColumns P s p
  obtain ⟨_, _, _, _, _, _, tangents, _⟩ := JointStageRealization.physicalDivisibilityStageData P s
  have disk := DivisibilityAssembly.hasSplitWildOriginDisk_of_integralMarkedTangents (p := p)
    R.model R.modelStage tangents
  refine ⟨row, fun u hu ↦ ?_⟩
  let point := R.exists_padicExitCoordinates disk u hu
  refine ⟨point, ?_⟩
  intro τ linear
  have read (i : P.Φ s) : linear i = coeff (Finsupp.single τ 1)
      (((R.model.X i).map (ιₚ.comp R.model.K.val.toRingHom)).rescale u) :=
    congrArg (coeff (Finsupp.single τ 1)) (point.choose_spec.2.2.2 i)
  simpa only [read] using columns u τ

/-- At a good prime, the actual factory parameters have integral first derivatives
and each marked column has a unit entry. -/
theorem physical_goodPrime_columns (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p]
    (hq : ¬p ∣ P.q₁ s) (hd : p ≠ P.d) :
    let R := (JointStageRealization.exists_physical P s).choose
    (∀ i j : P.Φ s, ‖ιₚ (R.model.K.val (coeff (Finsupp.single j 1) (R.model.X i)))‖ ≤ 1) ∧
      ∀ j : P.Φ s, ∃ i : P.Φ s, ‖ιₚ (R.model.K.val (coeff (Finsupp.single j 1) (R.model.X i)))‖ = 1 :=
  (JointStageRealization.exists_physical P s).choose.physicalJacobianColumns
    (JointStageRealization.exists_physical P s).choose_spec.1 p (ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hq hd)

/-- At a good prime the CM-word boundary is exactly the boundary of the
integral exit disk, for each marked embedding of the selected stage. -/
theorem physical_goodPrime_radius_eq_exitScale (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] (hq : ¬p ∣ P.q₁ s) (hd : p ≠ P.d) (τ : P.Φ s) :
    (p : ℝ) ^ (-(cmFieldWord (P.E s) p).radius p ((cmFieldWord_markEquiv (P.E s) p).symm τ)) =
      ‖(P.exists_splitWildExitScale s p τ).choose‖ := by
  let word := cmFieldWord (P.E s) p
  let j := (cmFieldWord_markEquiv (P.E s) p).symm τ
  have disc := not_dvd_discr_of_not_dvd_q₁ P hq
  have exits := word.one_div_sub_radius_eq_tsum_exitTimes (p := p) j
  rw [show word.exitTimes j = P.frobExitSet s p τ from cmFieldWord_exitTimes_eq_frobExitSet P hq disc hd τ] at exits
  have gain : (P.splitWildExitGain s p τ : ℝ) = 1 / ((p : ℝ) - 1) - word.radius p j := by
    rw [exits, P.splitWildExitGain_eq_splitWildPartnerGain_of_dvd_q₁_not_dvd_discr τ, P.splitWildPartnerGain_eq_tsum]
    apply tsum_congr
    intro e
    by_cases he : 0 < e
    · rw [ite_eq_left he, ← P.frobPatternWeight_eq_frobPartnerWeight hq disc he τ,
        frobPatternWeight_eq_indicator_of_ne_d P hd τ e]
      by_cases mem : e ∈ P.frobExitSet s p τ <;> simp [mem, he, one_div, inv_pow]
    · simp [he]
  rw [(P.exists_splitWildExitScale s p τ).choose_spec, gain, sub_sub_cancel]

/-- The normalized physical frame has the CM Cartier laws and its centered
coordinates are integral at the radii prescribed by the marked word. -/
theorem physical_goodPrime_cmFieldInputs (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p]
    (hq : ¬p ∣ P.q₁ s) (hd : p ≠ P.d) :
    let R := (JointStageRealization.exists_physical P s).choose
    ‖ιₚ (R.model.K.val (constantCoeff R.model.U))‖ ≤ 1 ∧
      ∃ C : CMFieldPatternInputs (P.E s) p (ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hq hd)
        (three_le_of_not_dvd_q₁ P hq) (rename (Equiv.prodPUnit (P.Φ s)).symm
          ((thetaModelNormU P R.model).map (ιₚ.comp R.model.K.val.toRingHom))),
      ∀ i : P.Φ s, ((R.model.X i).map (ιₚ.comp R.model.K.val.toRingHom)).rescale
        (fun j : P.Φ s ↦ (C.t j : ℂ_[p])) ∈ seriesToCp.range := by
  intro R
  let hu := ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hq hd
  let hp3 := three_le_of_not_dvd_q₁ P hq
  obtain ⟨tan, good⟩ := R.modelStage_physicalDivisibilityData
    (JointStageRealization.exists_physical P s).choose_spec.axes
  have bounds := (good p hq hd).hasCMCartierBounds (hu := hu) hp3 tan
  refine ⟨bounds.1, (exists_cmFieldPatternInputs_iff_offCharacter _ _ _ _ _ ?_ _).mpr
    ⟨bounds.2.1, bounds.2.2.1, ?_⟩⟩
  · rw [constantCoeff_map, constantCoeff_thetaModelNormU, map_one]
  · intro i d
    simpa only [coeff_map, physical_goodPrime_radius_eq_exitScale P s p hq hd] using
      JointStageRealization.physicalParameter_exitCoefficientBound P s p i d

open Raynaud in
/-- Conjugation by a strict good-prime chart takes every iterate of the actual
Cartier substitution to multiplication by the corresponding power of `p`. -/
theorem cartier_mul_in_strict_chart (P : Parameters k) (s p : ℕ) [hp : Fact p.Prime] [PadicPlace p]
    (hq : ¬p ∣ P.q₁ s) (hd : p ≠ P.d) (y : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[p])
    (y0 : ∀ i, constantCoeff (y i) = 0) :
    let C := (physical_goodPrime_cmFieldInputs P s p hq hd).2.choose
    let scalar := fun _ : P.Φ s ↦ (p : ℂ_[p])
    let B := fun i ↦ (p : ℂ_[p]) • seriesToCp (MvPowerSeries.X i + C.Nl i)
    (∀ i, (y i).rescale scalar = (p : ℂ_[p]) • (y i + (seriesToCp (C.Nl i)).subst y)) →
    HasSubst B ∧ (∀ i, (B i).subst y = (y i).rescale scalar) ∧
      ∀ (n : ℕ) (F : MvPowerSeries (P.Φ s) ℂ_[p]), ((subst B)^[n] F).subst y =
        (F.subst y).rescale (fun _ ↦ (p : ℂ_[p]) ^ n) := by
  intro C scalar B pmul
  have hy := hasSubst_of_constantCoeff_zero y0
  let n := fun i ↦ seriesToCp (MvPowerSeries.X i + C.Nl i)
  have ny (i) : (n i).subst y = y i + (seriesToCp (C.Nl i)).subst y := by
    change (((MvPowerSeries.X i + C.Nl i).map (valRingCp p).subtype).subst y) = _
    rw [map_add, map_X, ← coe_substAlgHom hy, map_add, coe_substAlgHom hy, subst_X hy]
  have byCoord (i) : (B i).subst y = (y i).rescale scalar := by
    change ((p : ℂ_[p]) • n i).subst y = _
    rw [subst_smul hy, ny]
    exact (pmul i).symm
  have n0 (i) : constantCoeff (n i) = 0 := by
    have h := congrArg constantCoeff (byCoord i)
    rw [Cubical.constantCoeff_subst_of_zero y0, constantCoeff_rescale_mv, y0] at h
    change constantCoeff ((p : ℂ_[p]) • n i) = 0 at h
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_smul, coeff_zero_eq_constantCoeff_apply] at h
    exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hB : HasSubst B := hasSubst_of_constantCoeff_zero fun i ↦ by
    change constantCoeff ((p : ℂ_[p]) • n i) = 0
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_smul, coeff_zero_eq_constantCoeff_apply, n0, mul_zero]
  refine ⟨hB, byCoord, fun n F ↦ ?_⟩
  induction n with
  | zero => simp only [Function.iterate_zero_apply, pow_zero, ← Pi.one_def, rescale_one, RingHom.id_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply', subst_comp_subst_apply hB hy, funext byCoord,
      ← rescale_subst_eq scalar hy, ih, rescale_rescale]
    exact congrArg (fun c ↦ (F.subst y).rescale c) (funext fun _ ↦ (pow_succ (p : ℂ_[p]) n).symm)

open CategoryTheory AlgebraicGeometry CommRingCat PointFn New.Arakelov in
/-- The centered value of a physical origin parameter on a rescaling of the chosen
valuation-ring point. The center is the zero section of the same chart field. -/
def _root_.ERH.JointStageRealization.centeredExitParameter {P : Parameters k} {s p : ℕ}
    [Fact p.Prime] [PadicPlace p] (J : JointStageRealization P s) {t : P.Φ s → ℂ_[p]}
    (point : J.ReadsPadicExitCoordinates t) (a : P.Φ s → valRingCp p) (i : P.Φ s) :
    MvPowerSeries (P.Φ s) (valRingCp p) :=
  let b := specMap (Parameters.embValRingToValRingCp (p := p)) ≫ integralBase J.chartField.val.toRingHom p
  let o := b ≫ (0 : Over.mk (𝟙 _) ⟶ J.chartStage.principal.group).left
  let f := ofSection (J.originCoords i)
  f _ (specMap (rescale a) ≫ point.choose) - MvPowerSeries.C (f _ o)

open Raynaud Tate.FormalInverse CategoryTheory AlgebraicGeometry CommRingCat PointFn New.Arakelov in
open scoped Classical in
/-- Integral Cartier coordinates for the actual physical parameters at a good prime.
The same strict chart reads the normalized frame and every centered coordinate.
Every integral multiplication pullback evaluates the regular parameter on a
rescaling of one valuation-ring point of the marked origin chart.
Their Jacobian is the integral invertible physical differential times the diagonal
of the prescribed scales, so each column attains its CM-word radius. -/
theorem physical_goodPrime_integralCartierReadings (P : Parameters k) (s p : ℕ)
    [hp : Fact p.Prime] [PadicPlace p] (hq : ¬p ∣ P.q₁ s) (hd : p ≠ P.d) :
    let J := (JointStageRealization.exists_physical P s).choose
    let C := (physical_goodPrime_cmFieldInputs P s p hq hd).2.choose
    let α := ιₚ.comp J.model.K.val.toRingHom
    let t := fun i ↦ (C.t i : ℂ_[p])
    let B := fun i ↦ (p : ℂ_[p]) • seriesToCp (MvPowerSeries.X i + C.Nl i)
    ∃ Y Z S : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp p),
      (∀ i, constantCoeff (Y i) = 0) ∧ (∀ i, constantCoeff (Z i) = 0) ∧
      (∀ i (d : P.Φ s →₀ ℕ), d.degree ≤ 1 → coeff d (Y i) = coeff d (MvPowerSeries.X i)) ∧
      jac Z = 1 ∧ (∀ i, (Y i).subst Z = MvPowerSeries.X i) ∧ (∀ i, (Z i).subst Y = MvPowerSeries.X i) ∧
      (∀ i, (seriesToCp (Y i)).rescale (fun _ ↦ (p : ℂ_[p])) =
        (p : ℂ_[p]) • (seriesToCp (Y i) + (seriesToCp (C.Nl i)).subst (fun j ↦ seriesToCp (Y j)))) ∧
      C.Fc.subst (fun j ↦ seriesToCp (Y j)) = ((thetaModelNormU P J.model).map α).rescale t ∧
      (∀ i, seriesToCp ((S i).subst Y) = ((J.model.X i).map α).rescale t) ∧
      (∀ (n : ℕ) i,
        ((subst B)^[n] (seriesToCp (S i))).subst (fun j ↦ seriesToCp (Y j)) =
          ((J.model.X i).map α).rescale (fun j ↦ t j * (p : ℂ_[p]) ^ n)) ∧
      (∃ point : J.ReadsPadicExitCoordinates t, ∀ (n : ℕ) (i : P.Φ s) (a : P.Φ s → valRingCp p),
        let μ := fun j ↦ (p : valRingCp p) • (MvPowerSeries.X j + C.Nl j)
        (((subst μ)^[n] (S i)).subst Y).rescale a =
          J.centeredExitParameter point (fun j ↦ (p : valRingCp p) ^ n * a j) i) ∧
      (∃ D : (Matrix (P.Φ s) (P.Φ s) (valRingCp p))ˣ,
        (∀ i j, ((D.val i j : valRingCp p) : ℂ_[p]) = α (coeff (Finsupp.single j 1) (J.model.X i))) ∧
        jac S = D.val * Matrix.diagonal C.t) ∧
      ∀ j, let r := (p : ℝ) ^ (-(cmFieldWord (P.E s) p).radius p ((cmFieldWord_markEquiv (P.E s) p).symm j))
        (∀ i, ‖((coeff (Finsupp.single j 1) (S i) : valRingCp p) : ℂ_[p])‖ ≤ r) ∧
          ∃ i, ‖((coeff (Finsupp.single j 1) (S i) : valRingCp p) : ℂ_[p])‖ = r := by
  intro J C α t B
  have low (i : P.Φ s) (d : P.Φ s →₀ ℕ) (h : d.degree < 2) : coeff d (C.Nl i) = 0 := by
    obtain ⟨R, hR, law⟩ := C.hNl i
    let j := (cmFieldWord_markEquiv (P.E s) p).symm i
    have height : 2 ≤ p ^ (cmFieldWord (P.E s) p).predExp j :=
      hp.out.two_le.trans (Nat.le_self_pow (by rw [NativeCMWord.predExp]; omega) p)
    rw [law, map_add, map_neg, coeff_X_pow, coeff_smul, hR d h, ite_eq_right, neg_zero, mul_zero, add_zero]
    rintro rfl
    rw [Finsupp.degree_single] at h
    exact (Nat.not_lt_of_ge height) h
  have lowCp (i : P.Φ s) (d : P.Φ s →₀ ℕ) (h : d.degree < 2) : coeff d (seriesToCp (C.Nl i)) = 0 := by
    change ((coeff d (C.Nl i) : valRingCp p) : ℂ_[p]) = 0
    rw [low i d h]; rfl
  obtain ⟨y, zero, strict, acts⟩ := exists_chart (fun i ↦ seriesToCp (C.Nl i)) lowCp
  have small (i : P.Φ s) (d : P.Φ s →₀ ℕ) (h : d.degree ≤ 1) : ‖coeff d (y i)‖ ≤ 1 := by
    rw [strict i d h, coeff_X]
    split_ifs <;> simp
  have bounds := norm_coeff_le_one_of_functionalEquation C.Nl low y zero small acts
  let Y (i : P.Φ s) : MvPowerSeries (P.Φ s) (valRingCp p) := fun d ↦ ⟨y i d, bounds i d⟩
  have read (i) : seriesToCp (Y i) = y i := by ext d; rfl
  have strictY (i) (d : P.Φ s →₀ ℕ) (h : d.degree ≤ 1) : coeff d (Y i) = coeff d (MvPowerSeries.X i) := by
    apply Subtype.ext
    change coeff d (y i) = ((coeff d (MvPowerSeries.X i : MvPowerSeries (P.Φ s) (valRingCp p)) : valRingCp p) : ℂ_[p])
    rw [strict i d h, coeff_X, coeff_X]
    split_ifs <;> rfl
  have zeroY (i) : constantCoeff (Y i) = 0 := Subtype.ext (zero i)
  have jacY : jac Y = 1 := by
    rw [← jac_X]
    exact Matrix.ext fun i j ↦ strictY i (Finsupp.single j 1) (by simp)
  obtain ⟨Z, zeroZ, jacZ, yz, zy⟩ := exists_inverse_of_jac_eq_one zeroY jacY
  obtain ⟨tan, _⟩ := J.modelStage_physicalDivisibilityData (JointStageRealization.exists_physical P s).choose_spec.axes
  have disk := DivisibilityAssembly.hasSplitWildOriginDisk_of_integralMarkedTangents (p := p) J.model J.modelStage tan
  have radius (j) : ‖t j‖ ≤ ‖(P.exists_splitWildExitScale s p j).choose‖ :=
    ((C.ht_norm j).trans (physical_goodPrime_radius_eq_exitScale P s p hq hd j)).le
  let point := J.exists_padicExitCoordinates disk t radius
  let base := specMap (Parameters.embValRingToValRingCp (p := p)) ≫ integralBase J.chartField.val.toRingHom p
  let o := base ≫ (0 : Over.mk (𝟙 _) ⟶ J.chartStage.principal.group).left
  let L (i : P.Φ s) := let f := ofSection (J.originCoords i)
    f _ point.choose - MvPowerSeries.C (f _ o)
  have hL (i) : seriesToCp (L i) = ((J.model.X i).map α).rescale t := point.choose_spec.2.2.2 i
  let S (i : P.Φ s) := (L i).subst Z
  have lifted (i) : seriesToCp ((S i).subst Y) = ((J.model.X i).map α).rescale t :=
    (congrArg seriesToCp (subst_subst_cancel zeroZ zeroY zy (L i))).trans (hL i)
  have zeroL (i) : constantCoeff (L i) = 0 := by
    apply Subtype.ext
    have h := congrArg constantCoeff (hL i)
    change constantCoeff (seriesToCp (L i)) = constantCoeff (((J.model.X i).map α).rescale t) at h
    simp only [seriesToCp, Raynaud.constantCoeff_rescale_mv, constantCoeff_map, J.model.hX₀, map_zero] at h
    exact h
  have jacS : jac S = jac L := by
    rw [show jac S = jac L * jac Z from jac_subst zeroL zeroZ, jacZ, Matrix.mul_one]
  have tangent (i j : P.Φ s) : ((coeff (Finsupp.single j 1) (S i) : valRingCp p) : ℂ_[p]) =
      t j * α (coeff (Finsupp.single j 1) (J.model.X i)) := by
    rw [show coeff (Finsupp.single j 1) (S i) = coeff (Finsupp.single j 1) (L i) from
      congrFun (congrFun jacS i) j]
    have h := congrArg (coeff (Finsupp.single j 1)) (hL i)
    rw [coeff_rescale, Finsupp.prod_single_index (by simp), pow_one, coeff_map] at h
    exact h
  have iterated (n : ℕ) (i : P.Φ s) :
      ((subst B)^[n] (seriesToCp (S i))).subst (fun j ↦ seriesToCp (Y j)) =
        ((J.model.X i).map α).rescale (fun j ↦ t j * (p : ℂ_[p]) ^ n) := by
    obtain ⟨_, _, conjugates⟩ := cartier_mul_in_strict_chart P s p hq hd y zero acts
    have atChart : (seriesToCp (S i)).subst y = ((J.model.X i).map α).rescale t := by
      rw [← lifted, seriesToCp, map_subst (hasSubst_of_constantCoeff_zero zeroY)]
      exact congrArg (subst · (seriesToCp (S i))) (funext read).symm
    simp only [read]
    change ((subst B)^[n] (seriesToCp (S i))).subst y = _
    rw [show ((subst B)^[n] (seriesToCp (S i))).subst y = _ from conjugates n _, atChart, rescale_rescale]
    rfl
  refine ⟨Y, Z, S, zeroY, zeroZ, strictY, jacZ, yz, zy, ?_, ?_, lifted, iterated, ?_, ?_, ?_⟩
  · simpa only [read] using acts
  · have frame := congrArg (rename (Equiv.prodPUnit (P.Φ s))) (C.hu_eq y zero strict acts)
    rw [ERH.rename_rescale, rename_rename, rename_rename] at frame
    change ((rename id _).rescale _) = rename id _ at frame
    rw [rename_id_apply, rename_id_apply] at frame
    change ((thetaModelNormU P J.model).map α).rescale t = C.Fc.subst y at frame
    simpa only [read] using frame.symm
  · refine ⟨point, ?_⟩
    intro n i a μ
    let f := ofSection (J.originCoords i)
    let r := fun _ : P.Φ s ↦ (p : valRingCp p) ^ n
    let v := fun j ↦ r j * a j
    have hμ : HasSubst μ := hasSubst_of_constantCoeff_zero fun j ↦ by
      change constantCoeff ((p : valRingCp p) • (MvPowerSeries.X j + C.Nl j)) = 0
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_smul, map_add (coeff _), low j 0 (by simp),
        add_zero, coeff_zero_eq_constantCoeff_apply, constantCoeff_X, mul_zero]
    have image (j) : seriesToCp (μ j) = B j := by
      simp only [μ, B, seriesToCp, smul_eq_C_mul, map_mul, map_natCast]
    have mapped (m : ℕ) : seriesToCp ((subst μ)^[m] (S i)) = (subst B)^[m] (seriesToCp (S i)) := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        change (((subst μ)^[m] (S i)).subst μ).map _ = _
        rw [map_subst hμ]
        change (seriesToCp ((subst μ)^[m] (S i))).subst (fun j ↦ seriesToCp (μ j)) = _
        rw [ih, funext image]
    have eqn : seriesToCp (((subst μ)^[n] (S i)).subst Y) = seriesToCp ((L i).rescale r) := by
      change (((subst μ)^[n] (S i)).subst Y).map _ = ((L i).rescale r).map _
      rw [map_subst (hasSubst_of_constantCoeff_zero zeroY), New.map_rescale]
      change (seriesToCp ((subst μ)^[n] (S i))).subst (fun j ↦ seriesToCp (Y j)) =
        (seriesToCp (L i)).rescale _
      rw [mapped, iterated, hL, rescale_rescale]
      apply congrArg (fun u ↦ ((J.model.X i).map α).rescale u)
      funext j
      simp [r]
    have integral : ((subst μ)^[n] (S i)).subst Y = (L i).rescale r :=
      MvPowerSeries.ext fun d ↦ Subtype.ext (congrArg (coeff d) eqn)
    have evaluated : f _ (specMap (rescale v) ≫ point.choose) = (f _ point.choose).rescale v :=
      isRegularOn_ofSection (J.originCoords i) (ofHom (rescale v)) point.choose point.choose_spec.1
    have central : (MvPowerSeries.C (f _ o)).rescale v = MvPowerSeries.C (f _ o) := by
      rw [rescale_eq_subst, subst_C]
    rw [integral, rescale_rescale]
    change rescale v (f _ point.choose - MvPowerSeries.C (f _ o)) =
      f _ (specMap (rescale v) ≫ point.choose) - MvPowerSeries.C (f _ o)
    rw [map_sub, evaluated, central]
  · let M := jac J.model.X
    obtain ⟨integralM, detM⟩ := J.physicalJacobian
      (JointStageRealization.exists_physical P s).choose_spec.1 p
      (ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hq hd)
    let D : Matrix (P.Φ s) (P.Φ s) (valRingCp p) :=
      fun i j ↦ ⟨α (M i j), norm_le_one_of_isIntegral α (integralM i j)⟩
    have mapD : (valRingCp p).subtype.mapMatrix D = α.mapMatrix M := rfl
    have detD := ((valRingCp p).subtype.map_det D).trans ((congrArg Matrix.det mapD).trans (α.map_det M).symm)
    obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det D).mpr <|
      isUnit_integer_iff_norm_eq_one.mpr ((congrArg (‖·‖) detD).trans detM)
    refine ⟨U, ?_, ?_⟩
    · rw [hU]; exact fun _ _ ↦ rfl
    · rw [hU]
      ext i j
      rw [Matrix.mul_diagonal]
      exact (tangent i j).trans (mul_comm _ _)
  · intro j r
    obtain ⟨bounded, primitive⟩ := physical_goodPrime_columns P s p hq hd
    obtain ⟨i, hi⟩ := primitive j
    constructor
    · intro l
      rw [tangent, norm_mul, show ‖t j‖ = r from C.ht_norm j]
      exact mul_le_of_le_one_right (le_of_lt (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.out.pos) _)) (bounded l j)
    · refine ⟨i, ?_⟩
      rw [tangent, norm_mul, show ‖α _‖ = 1 from hi, mul_one]
      exact C.ht_norm j

open Raynaud in
/-- In the selected integral chart, the CM scalar and its conjugate compose in
either order to the actual Cartier substitution iterated by the residue degree.
The identity holds on every valuation-ring series, including at exponent zero. -/
theorem physical_goodPrime_cartierDualCoordinates (P : Parameters k) (s p : ℕ) [Fact p.Prime]
    [PadicPlace p] (hq : ¬p ∣ P.q₁ s) (hd : p ≠ P.d) (a : 𝓞 (P.E s)) (f m : ℕ)
    (norm : a * star a = (p : 𝓞 (P.E s)) ^ f) :
    let C := (physical_goodPrime_cmFieldInputs P s p hq hd).2.choose
    let chart := physical_goodPrime_integralCartierReadings P s p hq hd
    let Y := chart.choose
    let Z := chart.choose_spec.choose
    let eig (b : 𝓞 (P.E s)) (i : P.Φ s) : valRingCp p :=
      ⟨ιₚ (Φ i (b : P.E s)), norm_le_one_of_isIntegral (ιₚ.comp (Φ i)) b.prop⟩
    let action (b : 𝓞 (P.E s)) (i : P.Φ s) := ((Y i).rescale (fun j ↦ eig b j ^ m)).subst Z
    let μ := fun j : P.Φ s ↦ (p : valRingCp p) • (MvPowerSeries.X j + C.Nl j)
    (∀ b i, (action b i).subst Y = (Y i).rescale (fun j ↦ eig b j ^ m)) ∧
      ∀ F : MvPowerSeries (P.Φ s) (valRingCp p),
        (F.subst (action a)).subst (action (star a)) = (subst μ)^[f * m] F ∧
        (F.subst (action (star a))).subst (action a) = (subst μ)^[f * m] F := by
  intro C chart Y Z eig action μ
  obtain ⟨_, y0, z0, _, _, yz, zy, pmul, _⟩ := chart.choose_spec.choose_spec
  have hy := hasSubst_of_constantCoeff_zero y0
  have hz := hasSubst_of_constantCoeff_zero z0
  have act (b i) : (action b i).subst Y = (Y i).rescale (fun j ↦ eig b j ^ m) := by
    rw [show action b i = _ from rfl, subst_comp_subst_apply hz hy, funext zy]
    exact congrFun MvPowerSeries.subst_self _
  have lift {F G : MvPowerSeries (P.Φ s) (valRingCp p)} (e : seriesToCp F = seriesToCp G) : F = G :=
    MvPowerSeries.ext fun l ↦ Subtype.ext (congrArg (coeff l) e)
  let y (j) := seriesToCp (Y j)
  have yCp0 (j) : constantCoeff (y j) = 0 := by
    change constantCoeff ((Y j).map (valRingCp p).subtype) = 0
    rw [constantCoeff_map, y0, map_zero]
  obtain ⟨_, coord, _⟩ := cartier_mul_in_strict_chart P s p hq hd y yCp0 pmul
  have mulY (i) : (μ i).subst Y = (Y i).rescale (fun _ ↦ (p : valRingCp p)) := by
    apply lift
    change ((subst Y (μ i)).map _) = (((Y i).rescale _).map _)
    rw [map_subst hy, New.map_rescale]
    simpa only [μ, y, seriesToCp, smul_eq_C_mul, map_mul, map_natCast, Function.comp_def] using coord i
  have transport (B : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp p)) (u : P.Φ s → valRingCp p)
      (diag : ∀ i, (B i).subst Y = (Y i).rescale u) (F : MvPowerSeries (P.Φ s) (valRingCp p)) :
      (F.subst B).subst Y = (F.subst Y).rescale u := by
    have hb : HasSubst B := hasSubst_of_constantCoeff_zero fun i ↦ by
      have c := congrArg constantCoeff (diag i)
      rw [Cubical.constantCoeff_subst_of_zero y0] at c
      exact c.trans (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index,
        one_mul, coeff_zero_eq_constantCoeff_apply, y0])
    rw [subst_comp_subst_apply hb hy, funext diag, Tate.RescaleSubst.rescale_subst u hy]
  have iter (n : ℕ) (F : MvPowerSeries (P.Φ s) (valRingCp p)) :
      ((subst μ)^[n] F).subst Y = (F.subst Y).rescale (fun _ ↦ (p : valRingCp p) ^ n) := by
    induction n with
    | zero => simp only [Function.iterate_zero_apply, pow_zero, ← Pi.one_def, rescale_one, RingHom.id_apply]
    | succ n ih =>
      rw [Function.iterate_succ_apply', transport μ _ mulY, ih, rescale_rescale]
      exact congrArg (fun u ↦ (F.subst Y).rescale u) (funext fun _ ↦ (pow_succ (p : valRingCp p) n).symm)
  have scalar : (fun j ↦ eig a j ^ m) * (fun j ↦ eig (star a) j ^ m) =
      fun _ ↦ (p : valRingCp p) ^ (f * m) := by
    funext j
    apply Subtype.ext
    let η := (ιₚ.comp (Φ j)).comp (algebraMap (𝓞 (P.E s)) (P.E s))
    change η a ^ m * η (star a) ^ m = (p : ℂ_[p]) ^ (f * m)
    rw [← mul_pow, ← map_mul, norm, map_pow, map_natCast, pow_mul]
  refine ⟨act, fun F ↦ ⟨?_, ?_⟩⟩ <;>
    apply Tate.FormalInverse.subst_injective y0 z0 yz <;>
    change (subst _ _).subst Y = ((subst μ)^[f * m] F).subst Y <;>
    rw [transport _ _ (act _) _, transport _ _ (act _) _, rescale_rescale, iter]
  · rw [scalar]
  · rw [mul_comm, scalar]

/-- Weighted Schur divisibility at every good prime for all ranks on the
original standard data and the primitive physical scales. -/
theorem physical_goodPrime_weightedSchur (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p]
    (hq : ¬p ∣ P.q₁ s) (hd : p ≠ P.d)
    (n n' : Type) [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] :
    let V := (stdSpace (P.E s) n).hom (stdSpace (P.E s) n')
    WeightedSchurDivisibility (Φ := P.Φ s) (n := n) (n' := n')
      (P.frobExitSet s p) (P.partner s p) (P.frobPatternWeight s p) (fun τ ↦ P.frobPatternWeight s p τ 0)
      {F | ∃ f ∈ P.standardData V 1, F = (V.jetSeriesPi (physicalPrimitiveCoordinates P s).scale f).map ιₚ} := by
  let J := (JointStageRealization.exists_physical P s).choose
  let inputs := physical_goodPrime_cmFieldInputs P s p hq hd
  obtain ⟨Y, _, S, _, _, _, _, _, _, _, _, coords, _⟩ := physical_goodPrime_integralCartierReadings P s p hq hd
  apply weightedSchurDivisibility_of_thetaModel_cmFieldInputs P J.model P.hasIntegralVacuum
    (J.exists_unit_ratShift p) hq hd inputs.1 inputs.2.choose (fun i ↦ ⟨(S i).subst Y, coords i⟩)
  intro τ
  rw [← (JointStageRealization.exists_physical P s).choose_spec.1, div_self (J.model.hs_upper_ne τ), map_one, norm_one]

open New.MarkedFrame in
private theorem physical_frame_constantCoeff (P : Parameters k) (s : ℕ) :
    let J := (JointStageRealization.exists_physical P s).choose
    constantCoeff J.model.U = 1 := by
  intro J
  apply J.model.K.val.injective
  have h := congrArg PowerSeries.constantCoeff ((JointStageRealization.physicalFrame_reading P s).2 0)
  change PowerSeries.constantCoeff (alongLine 0 (J.model.U.map J.model.K.val.toRingHom)) = _ at h
  rw [constantCoeff_alongLine, constantCoeff_taylorAtZero, constantCoeff_map] at h
  refine h.trans ?_
  simpa only [Pi.zero_apply, mul_zero, Pi.zero_def, map_one] using (JointStageRealization.physicalFrame_reading P s).1

open New.Variety New.MarkedFrame in
/-- Integer multiplication on the signed physical frame over any closed subdisk of
the exit polydisk. The integral unit is normalized at the origin, including on
subdisks where a marked axis has collapsed. -/
theorem physical_exitFrame_multiplicationUnit (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p]
    (t : P.Φ s → ℂ_[p]) (ht : ∀ i, ‖t i‖ ≤ ‖(P.exists_splitWildExitScale s p i).choose‖) :
    let J := (JointStageRealization.exists_physical P s).choose
    let H := (J.model.U.map (ιₚ.comp J.model.K.val.toRingHom)).rescale t
    ∃ W : ℕ → (MvPowerSeries (P.Φ s) (valRingCp p))ˣ,
      W 1 = 1 ∧ (∀ m, constantCoeff (W m).val = 1 ∧
        H.rescale (fun _ ↦ (m : ℂ_[p])) = seriesToCp (W m).val * H ^ (m ^ 2)) ∧
      ∀ a b, (W (a * b)).val = ((W a).val.rescale (fun _ ↦ (b : valRingCp p))) * (W b).val ^ (a ^ 2) := by
  intro J H
  let G := canonicalCMStage P s
  let B := rename (fun i : P.Φ s ↦ (i, ())) (J.model.U.map J.model.K.val.toRingHom)
  obtain ⟨r, hr⟩ := P.exists_complex_splitWildExitScale s p 0
  have rad (i) : ‖ιₚ (r i)‖ = ‖(P.exists_splitWildExitScale s p i).choose‖ := by
    simpa only [Pi.zero_apply, Rat.cast_zero, sub_zero, (P.exists_splitWildExitScale s p i).choose_spec]
      using (hr i).2
  obtain ⟨D, inside, read, _⟩ := JointStageRealization.physicalSignedExitDisk P s p r (fun i ↦ (rad i).le)
  let e : (P.Φ s × Unit) ≃ P.Φ s := Equiv.prodPUnit _
  let transport : MvPowerSeries (P.Φ s × Unit) ℂ_[p] →+* MvPowerSeries (P.Φ s) ℂ_[p] :=
    (rescale t).comp (rename e).toRingHom
  have frame : transport (B.map ιₚ) = H := by
    change (rename e ((rename _ _).map ιₚ)).rescale t = H
    rw [← rename_map, rename_rename]
    change (rename id ((J.model.U.map J.model.K.val.toRingHom).map ιₚ)).rescale t = H
    rw [rename_id_apply, MvPowerSeries.map_map]
  have one : constantCoeff H = 1 := by
    rw [show H = _ from rfl, Raynaud.constantCoeff_rescale_mv, constantCoeff_map,
      physical_frame_constantCoeff P s, map_one]
  have powers (m : ℕ) : ∃ w : (MvPowerSeries (P.Φ s) (valRingCp p))ˣ, constantCoeff w.val = 1 ∧
      H.rescale (fun _ ↦ (m : ℂ_[p])) = seriesToCp w.val * H ^ (m ^ 2) := by
    obtain ⟨V, integral, law⟩ := G.chart.power_basis_unit_on_disk G.principal.section G.principal.isSection
      J.model.s_upper r (fun i ↦ (hr i).1) B D inside read m
    have scalar : transport ((B.map ιₚ).rescale (fun _ ↦ (m : ℂ_[p]))) =
        H.rescale (fun _ ↦ (m : ℂ_[p])) := by
      rw [← frame]
      change (rename e _).rescale t = ((rename e _).rescale t).rescale _
      rw [ERH.rename_rescale, rescale_rescale, rescale_rescale, mul_comm t]
    have localLaw := congrArg transport law
    rw [map_pow, frame, map_mul, scalar] at localLaw
    have rescaled : (V.rescale (fun q ↦ t q.1)) ∈ seriesToCp.range :=
      Raynaud.mem_range_seriesToCp_iff.mpr (fun d ↦ by
        have top := integral d
        simp only [coeff_rescale, norm_mul, Finsupp.prod, norm_prod, norm_pow] at top ⊢
        refine le_trans (mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ ?_ ?_) (norm_nonneg _)) top
        · exact fun _ _ ↦ pow_nonneg (norm_nonneg _) _
        · exact fun q _ ↦ pow_le_pow_left₀ (norm_nonneg _) ((ht q.1).trans_eq (rad q.1).symm) _)
    obtain ⟨S, hS⟩ := rescaled
    let T := rename e S
    have value : seriesToCp T = transport V := by
      change (rename e S).map (valRingCp p).subtype = (rename e V).rescale t
      change S.map (valRingCp p).subtype = _ at hS
      rw [← rename_map, hS, ERH.rename_rescale]
      rfl
    rw [← value] at localLaw
    have cc := congrArg constantCoeff localLaw
    rw [map_pow, map_mul, Raynaud.constantCoeff_rescale_mv (fun _ ↦ (m : ℂ_[p])) H, one, one_pow, one_mul,
      seriesToCp, constantCoeff_map] at cc
    have cT : constantCoeff T = 1 := Subtype.ext cc.symm
    have unit : IsUnit T := isUnit_iff_constantCoeff.mpr (cT ▸ isUnit_one)
    refine ⟨unit.unit⁻¹, ?_, ?_⟩
    · have h := congrArg constantCoeff (Units.inv_mul unit.unit)
      rwa [map_mul, unit.unit_spec, cT, mul_one, map_one] at h
    · have cancel : (unit.unit⁻¹).val * T = 1 := by simpa only [unit.unit_spec] using Units.inv_mul unit.unit
      rw [localLaw, mul_left_comm, ← map_mul, cancel, map_one, mul_one]
  choose W normalized pull using powers
  have injective : Function.Injective (seriesToCp : MvPowerSeries (P.Φ s) (valRingCp p) →+* _) :=
    fun _ _ eq ↦ MvPowerSeries.ext fun d ↦ Subtype.ext (congrArg (coeff d) eq)
  have nz : H ≠ 0 := fun zero ↦ zero_ne_one <| by simpa only [zero, map_zero] using one
  refine ⟨W, ?_, fun m ↦ ⟨normalized m, pull m⟩, ?_⟩
  · apply Units.ext
    apply injective
    have atOne := pull 1
    simp only [Nat.cast_one, ← Pi.one_def, rescale_one, RingHom.id_apply, one_pow, pow_one] at atOne
    apply mul_right_cancel₀ nz
    simpa only [Units.val_one, map_one, one_mul] using atOne.symm
  · intro a b
    apply injective
    let c (n : ℕ) := fun _ : P.Φ s ↦ (n : ℂ_[p])
    have product : c a * c b = c (a * b) := funext fun _ ↦ (Nat.cast_mul a b).symm
    have eq := congrArg (rescale (c b)) (pull a)
    rw [map_mul, map_pow, rescale_rescale, product, pull, pull, mul_pow (seriesToCp (W b).val),
      ← pow_mul, show b ^ 2 * a ^ 2 = (a * b) ^ 2 by ring] at eq
    apply mul_right_cancel₀ (pow_ne_zero ((a * b) ^ 2) nz)
    simpa only [seriesToCp, map_mul, map_pow, New.map_rescale, Function.comp_def, map_natCast,
      c, mul_assoc] using eq

/-- Restricting the signed multiplication unit gives the unit chosen on the
smaller exit disk, even along a coordinate which vanishes there. -/
theorem physical_exitFrame_multiplicationUnit_rescale (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] (t : P.Φ s → ℂ_[p])
    (ht : ∀ i, ‖t i‖ ≤ ‖(P.exists_splitWildExitScale s p i).choose‖)
    (b : P.Φ s → valRingCp p) (m : ℕ) :
    let u (i : P.Φ s) := t i * (b i : ℂ_[p])
    let hu (i) : ‖u i‖ ≤ ‖(P.exists_splitWildExitScale s p i).choose‖ := by
      change ‖t i * (b i : ℂ_[p])‖ ≤ _
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (mem_valRingCp.mp (b i).property)).trans (ht i)
    Units.map (rescale b).toMonoidHom ((physical_exitFrame_multiplicationUnit P s p t ht).choose m) =
      (physical_exitFrame_multiplicationUnit P s p u hu).choose m := by
  intro u hu
  let J := (JointStageRealization.exists_physical P s).choose
  let H := (J.model.U.map (ιₚ.comp J.model.K.val.toRingHom)).rescale t
  let c := (valRingCp p).subtype ∘ b
  let h := H.rescale c
  let W := (physical_exitFrame_multiplicationUnit P s p t ht).choose m
  let V := (physical_exitFrame_multiplicationUnit P s p u hu).choose m
  have frame : h = (J.model.U.map (ιₚ.comp J.model.K.val.toRingHom)).rescale u :=
    rescale_rescale _ t c
  have one : constantCoeff h = 1 := by
    rw [frame, Raynaud.constantCoeff_rescale_mv, constantCoeff_map, physical_frame_constantCoeff P s, map_one]
  have nz : h ≠ 0 := fun e ↦ zero_ne_one (by simpa only [e, map_zero] using one)
  let times := fun _ : P.Φ s ↦ (m : ℂ_[p])
  have outer : H.rescale times = seriesToCp W.val * H ^ (m ^ 2) :=
    ((physical_exitFrame_multiplicationUnit P s p t ht).choose_spec.2.1 m).2
  have inner : h.rescale times = seriesToCp V.val * h ^ (m ^ 2) := by
    rw [frame]
    exact ((physical_exitFrame_multiplicationUnit P s p u hu).choose_spec.2.1 m).2
  have commute : (H.rescale times).rescale c = h.rescale times := by
    calc
      _ = H.rescale (times * c) := rescale_rescale H times c
      _ = H.rescale (c * times) := congrArg (fun a ↦ H.rescale a) (mul_comm times c)
      _ = _ := (rescale_rescale H c times).symm
  rw [outer, map_mul, map_pow, inner] at commute
  have eq : seriesToCp (W.val.rescale b) = seriesToCp V.val := by
    rw [seriesToCp, New.map_rescale]
    exact mul_right_cancel₀ (pow_ne_zero (m ^ 2) nz) commute
  exact Units.ext (MvPowerSeries.ext fun d ↦ Subtype.ext (congrArg (coeff d) eq))

/-- On every closed exit subdisk the translated prefactor is the integral cleared
torsion factor at the divided radii times the inverse of the signed multiplication
unit at those same radii. Both factors refer to the supplied clearing denominator. -/
theorem physical_exitLinePrefactor_eq_clearedFactor (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] (t : P.Φ s → ℂ_[p])
    (ht : ∀ i, ‖t i‖ ≤ ‖(P.exists_splitWildExitScale s p i).choose‖)
    (γ : P.E s) (m : ℕ) (hm : p.Coprime m)
    (hγ : finiteImage id ((m : P.E s) * γ) ∈ Ô (P.E s)) :
    let J := (JointStageRealization.exists_physical P s).choose
    let v (i : P.Φ s) := t i / (m : ℂ_[p])
    let hv (i) : ‖v i‖ ≤ ‖(P.exists_splitWildExitScale s p i).choose‖ := by
      simpa only [v, norm_div, hm.norm_natCast_eq_one ℂ_[p], div_one] using ht i
    let W := (physical_exitFrame_multiplicationUnit P s p v hv).choose
    let lattice : m • (fun _ : Unit ↦ γ) ∈ idealLattice (P.E s) Unit := by
      intro ⟨⟩
      simpa [nsmul_eq_mul, finiteImage] using hγ
    let K := (JointStageRealization.physicalTorsionFactor_on_all_exitScales P s p
      (fun _ : Unit ↦ γ) m hm lattice).choose
    ∃ A : MvPowerSeries (P.Φ s × Unit) (valRingCp p),
      seriesToCp A = K.rescale (fun q ↦ v q.1) ∧
      (J.model.splitWildLinePrefactor (finiteImage id γ)).rescale (fun q ↦ t q.1) =
        seriesToCp (rename (fun i ↦ (i, ())) ((W m)⁻¹).val * A) := by
  intro J v hv W lattice K
  let e : P.Φ s ≃ P.Φ s × Unit := (Equiv.prodPUnit _).symm
  let U := J.model.U.map (ιₚ.comp J.model.K.val.toRingHom)
  let B := rename e U
  let lift (S : MvPowerSeries (P.Φ s) (valRingCp p)) := seriesToCp (rename e S)
  let V := stdSpace (P.E s) Unit
  let jet := (V.jetSeriesPi J.model.s_upper (V.ϱ
    (finVec (fun _ : Unit ↦ finiteImage id γ)) (J.model.a • V.vacElem))).map (ιₚ (p := p))
  have nz : (m : ℂ_[p]) ≠ 0 := norm_pos_iff.mp ((hm.norm_natCast_eq_one ℂ_[p]).symm ▸ zero_lt_one)
  have cancel (i) : (m : ℂ_[p]) * v i = t i := mul_div_cancel₀ _ nz
  have renameU (r : P.Φ s → ℂ_[p]) :
      rename e (U.rescale r) = B.rescale (fun q ↦ r q.1) := ERH.rename_rescale e r U
  have lift_eq (S) : rename e (seriesToCp S) = lift S :=
    rename_map _ _ _
  have mult := ((physical_exitFrame_multiplicationUnit P s p v hv).choose_spec.2.1 m).2
  change (U.rescale v).rescale (fun _ ↦ (m : ℂ_[p])) = seriesToCp (W m).val * (U.rescale v) ^ (m ^ 2) at mult
  have vt : v * (fun _ ↦ (m : ℂ_[p])) = t := funext fun i ↦ (mul_comm _ _).trans (cancel i)
  rw [rescale_rescale, vt] at mult
  have pulled := congrArg (rename e) mult
  rw [map_mul, map_pow, renameU, renameU, lift_eq] at pulled
  have inverse : lift ((W m)⁻¹).val * lift (W m).val = 1 := by
    simp only [lift, ← map_mul, Units.inv_mul, map_one]
  have power : (B.rescale (fun q ↦ v q.1)) ^ (m ^ 2) =
      lift ((W m)⁻¹).val * B.rescale (fun q ↦ t q.1) := by
    rw [pulled, ← mul_assoc, inverse, one_mul]
  obtain ⟨factor, integral⟩ := (JointStageRealization.physicalTorsionFactor_on_all_exitScales
    P s p (fun _ : Unit ↦ γ) m hm lattice).choose_spec
  obtain ⟨A, hA⟩ := integral v hv
  refine ⟨A, hA, ?_⟩
  have cleared : jet.rescale (fun _ ↦ (m : ℂ_[p])) = B ^ (m ^ 2) * K := by
    change (V.jetSeriesPi (fun i ↦ (m : ℂ) * J.model.s_upper i)
      (V.ϱ (finVec (finiteImage (fun _ : Unit ↦ γ))) (J.model.a • V.vacElem))).map ιₚ = B ^ (m ^ 2) * K at factor
    rw [V.jetSeriesPi_mul_eq_rescale (fun _ ↦ (m : ℂ)), New.map_rescale] at factor
    have label : finiteImage (fun _ : Unit ↦ γ) = fun _ : Unit ↦ finiteImage id γ :=
      funext fun ⟨⟩ ↦ rfl
    simpa only [Function.comp_def, map_natCast, label] using factor
  have atDisk := congrArg (rescale (fun q : P.Φ s × Unit ↦ v q.1)) cleared
  have mt : (fun _ : P.Φ s × Unit ↦ (m : ℂ_[p])) * (fun q ↦ v q.1) = fun q ↦ t q.1 :=
    funext fun q ↦ cancel q.1
  rw [rescale_rescale, mt, map_mul, map_pow, power, ← hA] at atDisk
  have hU : constantCoeff J.model.U = 1 := physical_frame_constantCoeff P s
  have normU : thetaModelNormU P J.model = J.model.U := by
    simp only [thetaModelNormU, hU, inv_one, map_one, one_mul]
  have one : constantCoeff B = 1 := by
    rw [show B = _ from rfl, constantCoeff_rename, constantCoeff_map, hU, map_one]
  have rigid := congrArg (rescale (fun q : P.Φ s × Unit ↦ t q.1)) (mul_invOfUnit B 1 one)
  rw [map_mul, map_one] at rigid
  unfold ThetaModel.splitWildLinePrefactor
  dsimp only
  rw [normU]
  change (jet * B.invOfUnit 1).rescale _ = seriesToCp (rename e ((W m)⁻¹).val * A)
  rw [map_mul, atDisk, map_mul]
  change ((lift ((W m)⁻¹).val * _) * _) * _ = lift ((W m)⁻¹).val * seriesToCp A
  rw [mul_assoc (lift ((W m)⁻¹).val * _) _ _, mul_mul_mul_comm, rigid, mul_one]

/-- On a restricted physical exit disk, each coefficient of a rational translate's
line prefactor is its marked monomial times the coefficient of the integral
cleared factor corrected by the inverse multiplication unit on the divided disk. -/
theorem physical_exitLinePrefactor_imageCoefficient (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] (t : P.Φ s → ℂ_[p])
    (ht : ∀ i, ‖t i‖ ≤ ‖(P.exists_splitWildExitScale s p i).choose‖)
    (γ : P.E s) (m : ℕ) (hm : p.Coprime m)
    (hγ : finiteImage id ((m : P.E s) * γ) ∈ Ô (P.E s))
    (b : P.Φ s → valRingCp p) (d : (P.Φ s × Unit) →₀ ℕ) :
    let J := (JointStageRealization.exists_physical P s).choose
    let v (i : P.Φ s) := t i / (m : ℂ_[p])
    let hv (i) : ‖v i‖ ≤ ‖(P.exists_splitWildExitScale s p i).choose‖ := by
      simpa only [v, norm_div, hm.norm_natCast_eq_one ℂ_[p], div_one] using ht i
    let W := (physical_exitFrame_multiplicationUnit P s p v hv).choose m
    let A := (physical_exitLinePrefactor_eq_clearedFactor P s p t ht γ m hm hγ).choose
    let F := J.model.splitWildLinePrefactor (finiteImage id γ)
    let c := coeff d (rename (fun i : P.Φ s ↦ (i, ())) W⁻¹.val * A)
    let image := coeff d (F.rescale (fun q ↦ t q.1 * (b q.1 : ℂ_[p])))
    let weight := d.prod (fun q e ↦ ‖(b q.1 : ℂ_[p])‖ ^ e)
    image = d.prod (fun q e ↦ (b q.1 : ℂ_[p]) ^ e) * (c : ℂ_[p]) ∧
      ‖image‖ = weight * ‖(c : ℂ_[p])‖ ∧ ‖image‖ ≤ weight := by
  intro J v hv W A F c image weight
  let a (q : P.Φ s × Unit) := (b q.1 : ℂ_[p])
  let base := F.rescale (fun q ↦ t q.1)
  have baseRead : base = seriesToCp (rename (fun i : P.Φ s ↦ (i, ())) W⁻¹.val * A) :=
    (physical_exitLinePrefactor_eq_clearedFactor P s p t ht γ m hm hγ).choose_spec.2
  have integral : coeff d base = (c : ℂ_[p]) := congrArg (coeff d) baseRead
  have restrict : base.rescale a = F.rescale (fun q ↦ t q.1 * a q) :=
    rescale_rescale F (fun q ↦ t q.1) a
  have value : image = d.prod (fun q e ↦ a q ^ e) * (c : ℂ_[p]) := by
    calc
      image = coeff d (base.rescale a) := congrArg (coeff d) restrict.symm
      _ = d.prod (fun q e ↦ a q ^ e) * coeff d base := coeff_rescale base a d
      _ = _ := congrArg (d.prod (fun q e ↦ a q ^ e) * ·) integral
  have norm : ‖image‖ = weight * ‖(c : ℂ_[p])‖ := by
    rw [value, norm_mul]
    simp only [Finsupp.prod, norm_prod, norm_pow, weight, a]
  have nonneg : 0 ≤ weight := Finset.prod_nonneg fun q _ ↦ pow_nonneg (norm_nonneg _) _
  exact ⟨value, norm, norm.trans_le (mul_le_of_le_one_right nonneg c.property)⟩

open Raynaud in
/-- The integral frame correction for every iterate of the actual Cartier
multiplication. Its first value is the prescribed lift of the pth power mod p,
rescaled at the chosen CM-word boundary. -/
theorem physical_goodPrime_cartierPowerUnits (P : Parameters k) (s p : ℕ)
    [hp : Fact p.Prime] [PadicPlace p] (hq : ¬p ∣ P.q₁ s) (hd : p ≠ P.d) :
    let C := (physical_goodPrime_cmFieldInputs P s p hq hd).2.choose
    let μ := fun i ↦ (p : valRingCp p) • (MvPowerSeries.X i + C.Nl i)
    let B := fun i ↦ (p : ℂ_[p]) • seriesToCp (MvPowerSeries.X i + C.Nl i)
    let D := C.hFmul.choose
    let H₀ := C.hFmul.choose_spec.choose
    let Q := (D ^ p + (p : valRingCp p) • H₀).rescale C.t
    ∃ U : ℕ → (MvPowerSeries (P.Φ s) (valRingCp p))ˣ, U 0 = 1 ∧ (U 1).val = Q ∧
      (∀ n, (U (n + 1)).val = (U n).val.subst μ * Q ^ ((p ^ 2) ^ n)) ∧
      ∀ n, constantCoeff (U n).val = 1 ∧
        (subst B)^[n] C.Fc = seriesToCp (U n).val * C.Fc ^ ((p ^ 2) ^ n) := by
  intro C μ B D H₀ Q
  let d := p ^ 2
  let N (i : P.Φ s) := MvPowerSeries.X i + C.Nl i
  have nz (i : P.Φ s) : constantCoeff (N i) = 0 := by
    obtain ⟨E, low, e⟩ := C.hNl i
    have e0 : constantCoeff E = 0 := (coeff_zero_eq_constantCoeff_apply ..).symm.trans (low 0 (by simp))
    simp [N, e, e0, hp.out.ne_zero]
  have mz (i : P.Φ s) : constantCoeff (μ i) = 0 := by
    change constantCoeff ((p : valRingCp p) • N i) = 0
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_smul, coeff_zero_eq_constantCoeff_apply, nz, mul_zero]
  have hμ := hasSubst_of_constantCoeff_zero mz
  have mapped (i : P.Φ s) : seriesToCp (μ i) = B i := by
    simp only [μ, B, seriesToCp, smul_eq_C_mul, map_mul, map_natCast]
  have bz (i : P.Φ s) : constantCoeff (B i) = 0 := by
    rw [← mapped, seriesToCp, constantCoeff_map, mz, map_zero]
  have hB := hasSubst_of_constantCoeff_zero bz
  have nCp (i : P.Φ s) : constantCoeff (seriesToCp (N i)) = 0 := by
    rw [seriesToCp, constantCoeff_map, nz, map_zero]
  have reading : seriesToCp Q =
      (seriesToCp (D ^ p + (p : valRingCp p) • H₀)).rescale (fun j ↦ (C.t j : ℂ_[p])) :=
    New.map_rescale (valRingCp p).subtype C.t _
  have first : C.Fc.subst B = seriesToCp Q * C.Fc ^ d := by
    rw [reading, mul_comm]
    exact (subst_rescale_eq (fun _ ↦ (p : ℂ_[p])) (hasSubst_of_constantCoeff_zero nCp) C.Fc).symm.trans
      C.hFmul.choose_spec.choose_spec
  have q0 : constantCoeff Q = 1 := by
    have e := congrArg constantCoeff first
    rw [Cubical.constantCoeff_subst_of_zero bz, map_mul, map_pow, C.hFc1, one_pow, mul_one,
      seriesToCp, constantCoeff_map] at e
    exact Subtype.ext e.symm
  let L : ℕ → MvPowerSeries (P.Φ s) (valRingCp p) :=
    Nat.rec 1 (fun n u ↦ u.subst μ * Q ^ (d ^ n))
  have step (n : ℕ) : L (n + 1) = (L n).subst μ * Q ^ (d ^ n) := rfl
  have normalized (n : ℕ) : constantCoeff (L n) = 1 := by
    induction n with
    | zero => exact map_one _
    | succ n ih => rw [step, map_mul, Cubical.constantCoeff_subst_of_zero mz, ih, map_pow, q0, one_pow, one_mul]
  let V (n : ℕ) := (MvPowerSeries.isUnit_iff_constantCoeff.mpr ((normalized n) ▸ isUnit_one)).unit
  have val (n : ℕ) : (V n : MvPowerSeries (P.Φ s) (valRingCp p)) = L n := IsUnit.unit_spec _
  have atOne : L 1 = Q := by
    change (1 : MvPowerSeries (P.Φ s) (valRingCp p)).subst μ * Q ^ (d ^ 0) = Q
    rw [← coe_substAlgHom hμ, map_one, pow_zero, pow_one, one_mul]
  refine ⟨V, Units.ext (val 0), (val 1).trans atOne, fun n ↦ ?_, fun n ↦ ⟨(val n) ▸ normalized n, ?_⟩⟩
  · exact (val (n + 1)).trans ((step n).trans
      (congrArg (fun f : MvPowerSeries (P.Φ s) (valRingCp p) ↦ f.subst μ * Q ^ (d ^ n)) (val n).symm))
  · rw [val]
    change (subst B)^[n] C.Fc = seriesToCp (L n) * C.Fc ^ (d ^ n)
    induction n with
    | zero => simp only [Function.iterate_zero_apply, show L 0 = 1 from rfl, map_one, pow_zero, pow_one, one_mul]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, ← coe_substAlgHom hB, map_mul, map_pow, coe_substAlgHom hB,
        first, mul_pow, ← pow_mul C.Fc d (d ^ n), step n, map_mul, map_pow]
      have sub (f : MvPowerSeries (P.Φ s) (valRingCp p)) :
          seriesToCp (f.subst μ) = (seriesToCp f).subst B := by
        rw [seriesToCp, map_subst hμ]
        exact congrArg (subst · (seriesToCp f)) (funext mapped)
      rw [sub, mul_assoc, pow_succ' d n]

/-- In C2's selected strict coordinates, the prescribed Cartier power unit
is the cubical multiplication unit on the very same physical exit disk. -/
theorem physical_goodPrime_cartierPowerUnit_eq_exitFrame (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] (hq : ¬p ∣ P.q₁ s) (hd : p ≠ P.d) :
    let C := (physical_goodPrime_cmFieldInputs P s p hq hd).2.choose
    let t := fun i ↦ (C.t i : ℂ_[p])
    let ht (i : P.Φ s) : ‖t i‖ ≤ ‖(P.exists_splitWildExitScale s p i).choose‖ := by
      change ‖(C.t i : ℂ_[p])‖ ≤ _
      rw [C.ht_norm, physical_goodPrime_radius_eq_exitScale P s p hq hd]
    let W := (physical_exitFrame_multiplicationUnit P s p t ht).choose
    let U := (physical_goodPrime_cartierPowerUnits P s p hq hd).choose
    let Y := (physical_goodPrime_integralCartierReadings P s p hq hd).choose
    ∀ n : ℕ, (U n).val.subst Y = (W (p ^ n)).val := by
  intro C t ht W U Y n
  let J := (JointStageRealization.exists_physical P s).choose
  let H := (J.model.U.map (ιₚ.comp J.model.K.val.toRingHom)).rescale t
  let y := fun i ↦ seriesToCp (Y i)
  obtain ⟨_, _, y0, _, _, _, _, _, pmul, read, _⟩ :=
    (physical_goodPrime_integralCartierReadings P s p hq hd).choose_spec
  have zero (i) : constantCoeff (y i) = 0 := by
    change constantCoeff ((Y i).map (valRingCp p).subtype) = 0
    rw [constantCoeff_map, show constantCoeff (Y i) = 0 from y0 i, map_zero]
  have frame : C.Fc.subst y = H := by
    change C.Fc.subst y = ((thetaModelNormU P J.model).map (ιₚ.comp J.model.K.val.toRingHom)).rescale t at read
    have hU : constantCoeff J.model.U = 1 := physical_frame_constantCoeff P s
    simpa only [thetaModelNormU, hU, inv_one, map_one, one_mul] using read
  obtain ⟨_, _, conjugates⟩ := cartier_mul_in_strict_chart P s p hq hd y zero pmul
  let B := fun i ↦ (p : ℂ_[p]) • seriesToCp (MvPowerSeries.X i + C.Nl i)
  have cartier := conjugates n C.Fc
  change (((subst B)^[n]) C.Fc).subst y = (C.Fc.subst y).rescale _ at cartier
  rw [((physical_goodPrime_cartierPowerUnits P s p hq hd).choose_spec.2.2.2 n).2,
    ← coe_substAlgHom (hasSubst_of_constantCoeff_zero zero), map_mul, map_pow, coe_substAlgHom,
    frame] at cartier
  have exponent : (p ^ n) ^ 2 = (p ^ 2) ^ n := by rw [← pow_mul, Nat.mul_comm, pow_mul]
  have cubical := ((physical_exitFrame_multiplicationUnit P s p t ht).choose_spec.2.1 (p ^ n)).2
  change H.rescale (fun _ ↦ ((p ^ n : ℕ) : ℂ_[p])) = seriesToCp (W (p ^ n)).val * H ^ (p ^ n) ^ 2 at cubical
  rw [Nat.cast_pow, exponent] at cubical
  have one : constantCoeff H = 1 := by
    rw [show H = _ from rfl, Raynaud.constantCoeff_rescale_mv, constantCoeff_map,
      physical_frame_constantCoeff P s, map_one]
  have nz : H ≠ 0 := fun h ↦ zero_ne_one <| by simpa only [h, map_zero] using one
  have eq := mul_right_cancel₀ (pow_ne_zero ((p ^ 2) ^ n) nz) (cartier.trans cubical)
  have mapped : seriesToCp ((U n).val.subst Y) = seriesToCp (W (p ^ n)).val := by
    rw [seriesToCp, map_subst (hasSubst_of_constantCoeff_zero y0)]
    exact eq
  exact MvPowerSeries.ext fun d ↦ Subtype.ext (congrArg (coeff d) mapped)


section

open CategoryTheory AlgebraicGeometry New.MarkedFrame New.Arakelov ERH.ThetaModel
open scoped Classical MonoidalCategory

/-- On the selected stage, the auxiliary formal group has strict tangent coordinates and integral
CM endomorphisms. In its inverse chart the actual signed section is the integral origin expansion
evaluated on the linear coordinate readings. -/
theorem _root_.ERH.JointStageRealization.physicalAuxiliaryFormalGroup_signedSection
    (P : Parameters k) (s : ℕ) [PadicPlace P.d] :
    let R := (JointStageRealization.exists_physical P s).choose
    let α := ιₚ.comp R.model.K.val.toRingHom
    let G := R.modelStage
    let i := canonicalCMStageOver_originIdx P s R.model.K R.le_modelK
    let y := (canonicalCMStageOver_primitiveFormalPoint P s R.model.K R.le_modelK).choose
    ∃ (T Z : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[P.d])
      (L Gp : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp P.d)),
      (∀ j, constantCoeff (T j) = 0) ∧ (∀ j, constantCoeff (Z j) = 0) ∧
      (∀ j (d : P.Φ s →₀ ℕ), d.degree ≤ 1 →
        coeff d (T j) = coeff d (MvPowerSeries.X j : MvPowerSeries _ ℂ_[P.d])) ∧
      (∀ j, (T j).subst Z = MvPowerSeries.X j) ∧ (∀ j, (Z j).subst T = MvPowerSeries.X j) ∧
      CubicalMultiplication.HasIntegralAddition (p := P.d) Z ∧
      (∀ (a : 𝓞 (P.E s)) (j : P.Φ s), ∃ H : MvPowerSeries (P.Φ s) (valRingCp P.d),
        rescale (fun l ↦ ιₚ (Φ l (a : P.E s))) (T j) = (seriesToCp H).subst T) ∧
      (∀ j, rescale (fun _ ↦ (P.d : ℂ_[P.d])) (T j) = (seriesToCp (Gp j)).subst T) ∧
      (let κ := IsLocalRing.ResidueField (valRingCp P.d)
       let Q := MvPowerSeries (P.Φ s) κ ⧸ Ideal.span
         (Set.range fun j ↦ (Gp j).map (IsLocalRing.residue (valRingCp P.d)))
       FiniteDimensional κ Q ∧ Module.finrank κ Q ≤ P.d ^ AuxPrimeDieudonne.auxOrbitHeight P s) ∧
      (∀ j, seriesToCp (L j) = ∑ l : P.Φ s, C (coeff (Finsupp.single l 1) ((R.model.X j).map α)) * MvPowerSeries.X l) ∧
      (∀ j, ((R.model.X j).map α).subst Z = seriesToCp (L j)) ∧
      (((G.principal.section i _ y).map α).subst (fun q ↦ Z q.1) =
        seriesToCp ((R.integralVacuumSectionSeries.map (ringOfIntegersToValRingCp P.d)).subst L)) ∧
      (let W := stdSpace (P.E s) Unit
       ((R.model.U.map α).subst Z) *
         seriesToCp ((R.integralVacuumSectionSeries.map (ringOfIntegersToValRingCp P.d)).subst L) =
         ((R.model.a • W.jetSeriesPi R.model.s_upper W.vacElem).map ιₚ).subst (fun q ↦ Z q.1)) := by
  intro R α G i y
  obtain ⟨V,z,aff,et,land,x,hx,coords,_⟩ :=
    ThetaModel.exists_modelStage_signedChart_of_jointStageRealization (p := P.d) R
  obtain ⟨int, prim⟩ := (ConjugateHostEndpoint.h_eig_modelStage_iff_padic_primitive_X_columns R).mp
    (JointStageRealization.physical_hasPrimitiveAxes P s) P.d
  let β := New.Parameters.embValRingToValRingCp (p := P.d)
  have bounds (i j : P.Φ s) : ‖coeff (Finsupp.single j 1) (chartParam z β x i)‖ ≤ 1 := by
    rw [coords i, coeff_map]
    exact int i j
  have units (j : P.Φ s) : ∃ i : P.Φ s, ‖coeff (Finsupp.single j 1) (chartParam z β x i)‖ = 1 := by
    obtain ⟨i,h⟩ := prim j
    exact ⟨i, by rw [coords i, coeff_map]; exact h⟩
  obtain ⟨T,Z,_,L,_,Gp,t₀,t₁,z₀,tz,zt,_,_,_,l₀,_,linear,read,_,add,cm,mul,rank,_⟩ :=
    AuxPrimeDieudonne.exists_aux_formalGroup_of_primitive_etaleChart G R.model.s_upper aff et land x hx bounds units
  have coord (j : P.Φ s) : ((R.model.X j).map α).subst Z = seriesToCp (L j) := by
    rw [← coords j, read j, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero t₀)
      (hasSubst_of_constantCoeff_zero z₀), show (fun l ↦ (T l).subst Z) = MvPowerSeries.X from funext tz,
      MvPowerSeries.subst_self, id_eq]
  refine ⟨T,Z,L,Gp,t₀,z₀,t₁,tz,zt,add,cm,mul,rank,?_,coord,
    JointStageRealization.modelStage_signedSection_in_integralChart P s P.d Z L z₀ l₀ coord,
    JointStageRealization.physicalVacuum_in_integralChart P s P.d Z L z₀ l₀ coord⟩
  intro j
  rw [linear j]
  change (∑ l : P.Φ s, C _ * MvPowerSeries.X l : MvPowerSeries _ (valRingCp P.d)).map _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_mul, MvPowerSeries.map_C, map_X, ← coords j]
  rfl

end

open CategoryTheory AlgebraicGeometry CommRingCat PointFn New.Arakelov New.MarkedFrame Filter Topology in
private theorem cmSimilitude_diskReading (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p]
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K)
    (j : G.principal.chart) (origin : LandsIn (0 : Over.mk (𝟙 _) ⟶ G.principal.group).left (G.principal.line.opens j))
    (x : (P.Φ s × Unit → ℂ) → (P.Φ s × Unit → ℂ)) (x0 : x 0 = 0) (cont : Continuous x)
    (D : IntegralMarkedDisk p (fun z ↦ (G.chart.integralChartPoint (p := p) (x z)).left))
    (b : 𝓞 (P.E s)) (n : ℕ) (hn : b * star b = (n : 𝓞 (P.E s)))
    (T : MvPowerSeries (P.Φ s × Unit) ℂ)
    (source : ReadsTaylor T (fun z ↦ G.chart.basis (x z) j))
    (image : ReadsTaylor (T.rescale (fun q ↦ Φ q.1 (b : P.E s)))
      (fun z ↦ G.chart.basis (cmActionFock (P.E s) Unit b (x z)) j)) :
    ∃ S : (MvPowerSeries (P.Φ s × Unit) (embValRing (p := p)))ˣ,
      T.rescale (fun q ↦ Φ q.1 (b : P.E s)) * S.val.map embValRing.subtype = T ^ n := by
  let := G.action
  let C := G.chart
  let O := C.originDisk x D
  let L := (G.principal.line.pull (b • 𝟙 G.principal.group).left).mul (G.principal.line.pow n).inv
  let ij : G.principal.chart × (Fin n → G.principal.chart) := (j, fun _ ↦ j)
  have fixed : (0 : Over.mk (𝟙 _) ⟶ G.principal.group).left ≫ (b • 𝟙 G.principal.group).left = (0 : Over.mk (𝟙 _) ⟶ G.principal.group).left := by
    change ((0 : Over.mk (𝟙 _) ⟶ G.principal.group) ≫ (b • 𝟙 G.principal.group)).left = _
    rw [ModuleObj.comp_smul, Category.comp_id, smul_zero]
  have atZero : LandsIn (0 : Over.mk (𝟙 _) ⟶ G.principal.group).left (L.opens ij) :=
    landsIn_inf.mpr ⟨landsIn_preimage.mpr (fixed.symm ▸ origin), (landsIn_iInf _).mpr fun _ ↦ origin⟩
  have occupied : LandsIn O.point (L.opens ij) := by
    apply ERH.GeometricSuppliers.landsIn_formalPoint_of_constantSection
    rw [show specMap constantCoeff ≫ O.point = _ from C.originDisk_constantCoeff_eq_origin x x0 D]
    exact atZero.comp _
  have originC : LandsIn (C.point (x 0)) (L.opens ij) := by
    rw [x0, SignedCharts.point_zero]
    exact atZero.comp _
  obtain ⟨iso, ⟨_, mark⟩, _⟩ := G.existsUnique_cmVarietyIso P s
  obtain ⟨F, frame, _, law⟩ := (G.toIntegralCMStage P s).exists_markedSimilitude P s iso mark b hn
  have unit := frame.2 ij _ O.point occupied
  refine ⟨unit.unit, ?_⟩
  rw [IsUnit.unit_spec]
  have regular := O.reads (F ij) (frame.1.1 ij) occupied
  refine (image.mul regular).eq_of_germ (source.pow n) ?_
  filter_upwards [(cont.tendsto 0).eventually ((C.holomorphic _ (isRegularOn_ofSection 0) originC).1)] with z hz
  have value := law (x z) ij hz
  change C.basis (cmActionFock (P.E s) Unit b (x z)) j * F ij _ (C.point (x z)) =
    ∏ _ : Fin n, C.basis (x z) j at value
  change C.basis (cmActionFock (P.E s) Unit b (x z)) j * F ij _ (C.point (x z)) = C.basis (x z) j ^ n
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using value

open CategoryTheory AlgebraicGeometry CommRingCat PointFn New.Arakelov New.MarkedFrame Filter Topology in
/-- The signed physical frame on a closed exit polydisk transforms under any integral
CM norm similitude by a rigidified unit over the valuation ring. -/
theorem physical_exitFrame_cmSimilitudeUnit (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] (t : P.Φ s → ℂ_[p])
    (ht : ∀ i, ‖t i‖ ≤ ‖(P.exists_splitWildExitScale s p i).choose‖)
    (b : 𝓞 (P.E s)) (n : ℕ) (norm : b * star b = (n : 𝓞 (P.E s))) :
    let J := (JointStageRealization.exists_physical P s).choose
    let H := (J.model.U.map (ιₚ.comp J.model.K.val.toRingHom)).rescale t
    constantCoeff H = 1 ∧ ∃ W : (MvPowerSeries (P.Φ s) (valRingCp p))ˣ,
      constantCoeff W.val = 1 ∧ H.rescale (fun i ↦ ιₚ (Φ i (b : P.E s))) =
        seriesToCp W.val * H ^ n := by
  intro J H
  let G := canonicalCMStage P s
  let C := G.chart
  let j := canonicalCMStage_originIdx P s
  let g (i : P.Φ s) := Φ i (b : P.E s)
  let x (a : P.Φ s → ℂ) (z : P.Φ s × Unit → ℂ) (q : P.Φ s × Unit) :=
    (a q.1 * J.model.s_upper q.1) * z q
  let e : (P.Φ s × Unit) ≃ P.Φ s := Equiv.prodPUnit _
  let V := J.model.U.map J.model.K.val.toRingHom
  let B := rename e.symm V
  obtain ⟨r, hr⟩ := P.exists_complex_splitWildExitScale s p 0
  have rad (i : P.Φ s) : ‖ιₚ (r i)‖ = ‖(P.exists_splitWildExitScale s p i).choose‖ := by
    simpa only [Pi.zero_apply, Rat.cast_zero, sub_zero, (P.exists_splitWildExitScale s p i).choose_spec]
      using (hr i).2
  let T := B.rescale (fun q ↦ r q.1)
  obtain ⟨D, _, source, _⟩ := JointStageRealization.physicalSignedExitDisk P s p r (fun i ↦ (rad i).le)
  change ReadsTaylor T (fun z ↦ C.basis (x r z) j) at source
  have target : ReadsTaylor (T.rescale (fun q ↦ g q.1))
      (fun z ↦ C.basis (cmActionFock (P.E s) Unit b (x r z)) j) := by
    have composite : T.rescale (fun q ↦ g q.1) = B.rescale (fun q ↦ (g * r) q.1) := by
      change (B.rescale _).rescale _ = _
      rw [rescale_rescale]
      exact congrArg (fun h : P.Φ s × Unit → ℂ ↦ B.rescale h) (funext fun q ↦ mul_comm _ _)
    have diag (z) : cmActionFock (P.E s) Unit b (x r z) = x (g * r) z := by
      funext q
      simp only [cmActionFock_apply, x, g, Pi.mul_apply]
      ring
    simp only [composite, diag]
    exact JointStageRealization.canonicalStage_frame_readsTaylor P s (g * r)
  obtain ⟨S, reading⟩ := cmSimilitude_diskReading P s p G j (canonicalCMStage_originIdx_landsIn P s)
    (x r) (funext fun q ↦ mul_zero _) (by dsimp only [x]; fun_prop) D b n norm T source target
  let d (i : P.Φ s) : valRingCp p := ⟨t i / ιₚ (r i), by
    change ‖t i / ιₚ (r i)‖ ≤ 1
    rw [norm_div, div_le_one (norm_pos_iff.mpr ((map_ne_zero ιₚ).mpr (hr i).1)), rad]
    exact ht i⟩
  let dC (i : P.Φ s) := (d i : ℂ_[p])
  let A : MvPowerSeries (P.Φ s × Unit) ℂ →+* MvPowerSeries (P.Φ s) ℂ_[p] :=
    (rescale dC).comp ((MvPowerSeries.map ιₚ).comp (rename e).toRingHom)
  let I : MvPowerSeries (P.Φ s × Unit) (embValRing (p := p)) →+* MvPowerSeries (P.Φ s) (valRingCp p) :=
    (rescale d).comp ((MvPowerSeries.map Parameters.embValRingToValRingCp).comp (rename e).toRingHom)
  have scale (a : P.Φ s → ℂ) (U : MvPowerSeries (P.Φ s × Unit) ℂ) :
      A (U.rescale (fun q ↦ a q.1)) = (A U).rescale (fun i ↦ ιₚ (a i)) := by
    change ((rename e (U.rescale _)).map ιₚ).rescale dC = _
    rw [ERH.rename_rescale, New.map_rescale, rescale_rescale]
    change _ = (((rename e U).map ιₚ).rescale dC).rescale _
    rw [rescale_rescale]
    exact congrArg (fun h ↦ ((rename e U).map ιₚ).rescale h) (funext fun i ↦ mul_comm _ _)
  have atH : A T = H := by
    change A ((rename e.symm V).rescale (fun q ↦ r q.1)) = _
    rw [scale]
    change (((rename e (rename e.symm V)).map ιₚ).rescale dC).rescale _ = _
    rw [rename_rename]
    change (((rename id V).map ιₚ).rescale dC).rescale _ = _
    rw [rename_id_apply, rescale_rescale, show V.map ιₚ = J.model.U.map (ιₚ.comp J.model.K.val.toRingHom)
      from MvPowerSeries.map_map ..]
    exact congrArg (fun h ↦ (J.model.U.map (ιₚ.comp J.model.K.val.toRingHom)).rescale h)
      (funext fun i ↦ div_mul_cancel₀ _ ((map_ne_zero ιₚ).mpr (hr i).1))
  have integral : A (S.val.map embValRing.subtype) = seriesToCp (I S.val) := by
    change ((rename e (S.val.map embValRing.subtype)).map ιₚ).rescale dC =
      (((rename e S.val).map Parameters.embValRingToValRingCp).rescale d).map (valRingCp p).subtype
    rw [rename_map, MvPowerSeries.map_map, New.map_rescale, MvPowerSeries.map_map]
    rfl
  let Z := Units.map I.toMonoidHom S
  have image := congrArg A reading
  change A (T.rescale (fun q ↦ g q.1) * S.val.map embValRing.subtype) = A (T ^ n) at image
  rw [map_mul, map_pow, scale g T, atH, integral] at image
  change H.rescale (fun i ↦ ιₚ (g i)) * seriesToCp Z.val = H ^ n at image
  have eqn : H.rescale (fun i ↦ ιₚ (g i)) = seriesToCp Z⁻¹.val * H ^ n := by
    rw [← image, mul_left_comm, ← map_mul]
    simp
  have one : constantCoeff H = 1 := by
    rw [show H = _ from rfl, Raynaud.constantCoeff_rescale_mv, constantCoeff_map,
      physical_frame_constantCoeff P s, map_one]
  refine ⟨one, Z⁻¹, ?_, eqn⟩
  have cc := congrArg constantCoeff eqn
  rw [map_mul, map_pow, Raynaud.constantCoeff_rescale_mv, one, one_pow, mul_one,
    seriesToCp, constantCoeff_map] at cc
  exact Subtype.ext cc.symm

/-- A signed CM multiplier on the outer disk restricts to the chosen multiplier
on the specified inner disk. The diagonal may vanish on some axes. -/
theorem physical_exitFrame_cmSimilitudeUnit_rescale (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] (t u : P.Φ s → ℂ_[p])
    (hu : ∀ i, ‖u i‖ ≤ ‖(P.exists_splitWildExitScale s p i).choose‖)
    (c : P.Φ s → valRingCp p) (scale : ∀ i, u i = t i * (c i : ℂ_[p]))
    (b : 𝓞 (P.E s)) (N : ℕ) (norm : b * star b = (N : 𝓞 (P.E s))) :
    let J := (JointStageRealization.exists_physical P s).choose
    let H := (J.model.U.map (ιₚ.comp J.model.K.val.toRingHom)).rescale t
    ∀ U : (MvPowerSeries (P.Φ s) (valRingCp p))ˣ,
      H.rescale (fun i ↦ ιₚ (Φ i (b : P.E s))) = seriesToCp U.val * H ^ N →
      Units.map (rescale c).toMonoidHom U =
        (physical_exitFrame_cmSimilitudeUnit P s p u hu b N norm).2.choose := by
  intro J H U outer
  let V := (physical_exitFrame_cmSimilitudeUnit P s p u hu b N norm).2.choose
  let h := (J.model.U.map (ιₚ.comp J.model.K.val.toRingHom)).rescale u
  let a := (valRingCp p).subtype ∘ c
  let eig (i : P.Φ s) := ιₚ (Φ i (b : P.E s))
  have restriction : H.rescale a = h := by
    rw [show H = _ from rfl, rescale_rescale]
    exact congrArg (fun d ↦ (J.model.U.map (ιₚ.comp J.model.K.val.toRingHom)).rescale d)
      (funext fun i ↦ (scale i).symm)
  have atImage : h.rescale eig = seriesToCp V.val * h ^ N :=
    (physical_exitFrame_cmSimilitudeUnit P s p u hu b N norm).2.choose_spec.2
  have commutes : (H.rescale eig).rescale a = h.rescale eig := by
    calc
      _ = H.rescale (eig * a) := rescale_rescale H eig a
      _ = H.rescale (a * eig) := congrArg (fun d ↦ H.rescale d) (mul_comm eig a)
      _ = (H.rescale a).rescale eig := (rescale_rescale H a eig).symm
      _ = h.rescale eig := congrArg (rescale eig) restriction
  rw [outer, map_mul, map_pow, restriction, atImage] at commutes
  have one : constantCoeff h = 1 := (physical_exitFrame_cmSimilitudeUnit P s p u hu b N norm).1
  have nz : h ≠ 0 := fun e ↦ zero_ne_one (by simpa only [e, map_zero] using one)
  have eq : seriesToCp (U.val.rescale c) = seriesToCp V.val := by
    rw [seriesToCp, New.map_rescale]
    exact mul_right_cancel₀ (pow_ne_zero N nz) commutes
  exact Units.ext (MvPowerSeries.ext fun d ↦ Subtype.ext (congrArg (coeff d) eq))

/-- Multiplying two integral CM similitudes on the closed physical exit disk composes
their rigidified frame units. Either pullback order gives the chosen unit for the
product, with the exponent given by the norm of the outer similitude. -/
theorem physical_exitFrame_cmSimilitudeUnit_mul (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] (t : P.Φ s → ℂ_[p])
    (ht : ∀ i, ‖t i‖ ≤ ‖(P.exists_splitWildExitScale s p i).choose‖)
    (a b : 𝓞 (P.E s)) (A B : ℕ)
    (ha : a * star a = (A : 𝓞 (P.E s))) (hb : b * star b = (B : 𝓞 (P.E s))) :
    let unit := fun c n h ↦ (physical_exitFrame_cmSimilitudeUnit P s p t ht c n h).2.choose
    let eig (c : 𝓞 (P.E s)) (i : P.Φ s) : valRingCp p :=
      ⟨ιₚ (Φ i (c : P.E s)), norm_le_one_of_isIntegral (ιₚ.comp (Φ i)) c.prop⟩
    let hab : (a * b) * star (a * b) = ((A * B : ℕ) : 𝓞 (P.E s)) := by
      rw [star_mul, mul_comm (star b), mul_mul_mul_comm, ha, hb, Nat.cast_mul]
    let W := unit (a * b) (A * B) hab
    W = Units.map (rescale (eig b)).toMonoidHom (unit a A ha) * (unit b B hb) ^ A ∧
      W = Units.map (rescale (eig a)).toMonoidHom (unit b B hb) * (unit a A ha) ^ B := by
  intro unit eig hab W
  let J := (JointStageRealization.exists_physical P s).choose
  let H := (J.model.U.map (ιₚ.comp J.model.K.val.toRingHom)).rescale t
  let diag (c : 𝓞 (P.E s)) := (valRingCp p).subtype ∘ eig c
  have law (c n h) : H.rescale (diag c) = seriesToCp (unit c n h).val * H ^ n :=
    (physical_exitFrame_cmSimilitudeUnit P s p t ht c n h).2.choose_spec.2
  have one : constantCoeff H = 1 := (physical_exitFrame_cmSimilitudeUnit P s p t ht a A ha).1
  have nz : H ≠ 0 := fun z ↦ zero_ne_one (by simpa only [z, map_zero] using one)
  have axes : diag a * diag b = diag (a * b) := funext fun i ↦
    (map_mul (((ιₚ (p := p)).comp (Φ i)).comp (algebraMap (𝓞 (P.E s)) (P.E s))) a b).symm
  have compose (x y : 𝓞 (P.E s)) (l m : ℕ) (hx hy)
      (mult : diag x * diag y = diag (a * b)) (degree : m * l = A * B) :
      W = Units.map (rescale (eig y)).toMonoidHom (unit x l hx) * (unit y m hy) ^ l := by
    have eqn := congrArg (rescale (diag y)) (law x l hx)
    rw [rescale_rescale, mult, law _ _ hab, map_mul, map_pow, law _ _ hy,
      mul_pow, ← pow_mul, degree, ← mul_assoc] at eqn
    have eq : seriesToCp W.val =
        seriesToCp ((unit x l hx).val.rescale (eig y) * (unit y m hy).val ^ l) := by
      simpa only [seriesToCp, map_mul, map_pow, New.map_rescale, diag] using
        mul_right_cancel₀ (pow_ne_zero (A * B) nz) eqn
    exact Units.ext (MvPowerSeries.ext fun d ↦ Subtype.ext (congrArg (coeff d) eq))
  exact ⟨compose a b A B ha hb axes (Nat.mul_comm B A),
    compose b a B A hb ha ((mul_comm _ _).trans axes) rfl⟩

/-- The two conjugate CM pullbacks factor the selected integer multiplication
unit on the same physical exit disk, in either order. -/
theorem physical_exitFrame_cmNormFactorization (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] (t : P.Φ s → ℂ_[p])
    (ht : ∀ i, ‖t i‖ ≤ ‖(P.exists_splitWildExitScale s p i).choose‖)
    (b : 𝓞 (P.E s)) (N : ℕ) (hN : b * star b = (N : 𝓞 (P.E s))) :
    let J := (JointStageRealization.exists_physical P s).choose
    let H := (J.model.U.map (ιₚ.comp J.model.K.val.toRingHom)).rescale t
    let eig (c : 𝓞 (P.E s)) (i : P.Φ s) : valRingCp p :=
      ⟨ιₚ (Φ i (c : P.E s)), norm_le_one_of_isIntegral (ιₚ.comp (Φ i)) c.prop⟩
    let W := (physical_exitFrame_multiplicationUnit P s p t ht).choose N
    constantCoeff H = 1 ∧ ∃ U V : (MvPowerSeries (P.Φ s) (valRingCp p))ˣ,
      constantCoeff U.val = 1 ∧ H.rescale (fun i ↦ (eig b i : ℂ_[p])) = seriesToCp U.val * H ^ N ∧
      constantCoeff V.val = 1 ∧ H.rescale (fun i ↦ (eig (star b) i : ℂ_[p])) = seriesToCp V.val * H ^ N ∧
      W.val = U.val.rescale (eig (star b)) * V.val ^ N ∧
      W.val = V.val.rescale (eig b) * U.val ^ N := by
  intro J H eig W
  have hn : star b * star (star b) = (N : 𝓞 (P.E s)) := by rwa [star_star, mul_comm]
  let unit := fun c n h ↦ (physical_exitFrame_cmSimilitudeUnit P s p t ht c n h).2.choose
  have law (c n h) := (physical_exitFrame_cmSimilitudeUnit P s p t ht c n h).2.choose_spec
  have one : constantCoeff H = 1 := (physical_exitFrame_cmSimilitudeUnit P s p t ht b N hN).1
  refine ⟨one, unit b N hN, unit (star b) N hn, (law _ _ hN).1, (law _ _ hN).2,
    (law _ _ hn).1, (law _ _ hn).2, ?_⟩
  obtain ⟨forward, reverse⟩ := physical_exitFrame_cmSimilitudeUnit_mul P s p t ht b (star b) N N hN hn
  have square : (b * star b) * star (b * star b) = ((N * N : ℕ) : 𝓞 (P.E s)) := by
    rw [hN, star_natCast, Nat.cast_mul]
  have same : W = unit (b * star b) (N * N) square := by
    have eqn := (law _ _ square).2
    have axes (i : P.Φ s) : ιₚ (p := p) (Φ i ((b * star b : 𝓞 (P.E s)) : P.E s)) = (N : ℂ_[p]) := by
      rw [hN]
      exact map_natCast (((ιₚ (p := p)).comp (Φ i)).comp (algebraMap (𝓞 (P.E s)) (P.E s))) N
    have integer : H.rescale (fun _ ↦ (N : ℂ_[p])) = seriesToCp W.val * H ^ (N ^ 2) :=
      ((physical_exitFrame_multiplicationUnit P s p t ht).choose_spec.2.1 N).2
    change H.rescale _ = seriesToCp (unit _ _ square).val * H ^ (N * N) at eqn
    simp only [axes] at eqn
    rw [sq] at integer
    have nz : H ≠ 0 := fun z ↦ zero_ne_one (by simpa only [z, map_zero] using one)
    have eq := mul_right_cancel₀ (pow_ne_zero (N * N) nz) (integer.symm.trans eqn)
    exact Units.ext (MvPowerSeries.ext fun d ↦ Subtype.ext (congrArg (coeff d) eq))
  exact ⟨congrArg Units.val (same.trans forward), congrArg Units.val (same.trans reverse)⟩

/-- The rigidified CM multiplier after successive pullbacks by one marked diagonal. -/
def cmFrameIterate {σ : Type*} {p : ℕ} [Fact p.Prime] (b : σ → valRingCp p) (q : ℕ)
    (U : (MvPowerSeries σ (valRingCp p))ˣ) : ℕ → (MvPowerSeries σ (valRingCp p))ˣ
  | 0 => 1
  | n + 1 => Units.map (rescale b).toMonoidHom (cmFrameIterate b q U n) * U ^ (q ^ n)

theorem cmFrameIterate_pullback {σ : Type} {p : ℕ} [Fact p.Prime]
    (b : σ → valRingCp p) (q : ℕ) (U : (MvPowerSeries σ (valRingCp p))ˣ)
    (H : MvPowerSeries σ ℂ_[p])
    (step : H.rescale (fun i ↦ (b i : ℂ_[p])) = seriesToCp U.val * H ^ q) (n : ℕ) :
    H.rescale (fun i ↦ (b i : ℂ_[p]) ^ n) = seriesToCp (cmFrameIterate b q U n).val * H ^ (q ^ n) := by
  induction n with
  | zero =>
    simp only [cmFrameIterate, pow_zero, ← Pi.one_def, rescale_one, RingHom.id_apply, Units.val_one,
      seriesToCp, map_one, one_mul, pow_one]
  | succ n ih =>
    have scalars : (fun i ↦ (b i : ℂ_[p]) ^ n) * (fun i ↦ (b i : ℂ_[p])) =
        fun i ↦ (b i : ℂ_[p]) ^ (n + 1) := funext fun i ↦ (pow_succ _ n).symm
    rw [← scalars, ← rescale_rescale, ih, map_mul, map_pow, step, mul_pow, ← pow_mul,
      Nat.mul_comm q (q ^ n), ← pow_succ]
    change _ = seriesToCp (((cmFrameIterate b q U n).val.rescale b) * U.val ^ (q ^ n)) * _
    simp only [seriesToCp, map_mul, map_pow, New.map_rescale, mul_assoc]
    rfl

/-- A multiplier specified by its pullback on the physical frame is the iterate
of the one-step multiplier whenever the CM scalar and degree are powers. -/
theorem physical_frameUnit_eq_iterate (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p]
    (u : P.Φ s → ℂ_[p]) (hu : ∀ i, ‖u i‖ ≤ ‖(P.exists_splitWildExitScale s p i).choose‖)
    (q : ℕ) (c z : 𝓞 (P.E s)) (hc : c * star c = (q : 𝓞 (P.E s))) (n N : ℕ)
    (power : z = c ^ n) (degree : q ^ n = N) (D : (MvPowerSeries (P.Φ s) (valRingCp p))ˣ) :
    let J := (JointStageRealization.exists_physical P s).choose
    let H := (J.model.U.map (ιₚ.comp J.model.K.val.toRingHom)).rescale u
    let eig (i : P.Φ s) : valRingCp p :=
      ⟨ιₚ (Φ i (c : P.E s)), norm_le_one_of_isIntegral (ιₚ.comp (Φ i)) c.prop⟩
    H.rescale (fun i ↦ ιₚ (Φ i (z : P.E s))) = seriesToCp D.val * H ^ N →
      D = cmFrameIterate eig q (physical_exitFrame_cmSimilitudeUnit P s p u hu c q hc).2.choose n := by
  intro J H eig read
  let start := physical_exitFrame_cmSimilitudeUnit P s p u hu c q hc
  have step : H.rescale (fun i ↦ (eig i : ℂ_[p])) = seriesToCp start.2.choose.val * H ^ q := start.2.choose_spec.2
  have iterated := cmFrameIterate_pullback eig q start.2.choose H step n
  have axes : (fun i ↦ ιₚ (Φ i (z : P.E s))) = fun i ↦ (eig i : ℂ_[p]) ^ n := by
    funext i
    rw [power]
    exact map_pow ((ιₚ.comp (Φ i)).comp (algebraMap (𝓞 (P.E s)) (P.E s))) c n
  rw [axes] at read
  rw [degree] at iterated
  have one : constantCoeff H = 1 := start.1
  have nz : H ≠ 0 := fun e ↦ zero_ne_one (by simpa only [e, map_zero] using one)
  have eq := mul_right_cancel₀ (pow_ne_zero N nz) (read.symm.trans iterated)
  exact Units.ext (MvPowerSeries.ext fun e ↦ Subtype.ext (congrArg (coeff e) eq))

/-- On a closed subdisk of the physical exit disk, the iterates of the two
one-step CM frame units factor the integer multiplier in either order. -/
theorem physical_exitFrame_cmNormIterates (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] (t : P.Φ s → ℂ_[p])
    (ht : ∀ i, ‖t i‖ ≤ ‖(P.exists_splitWildExitScale s p i).choose‖)
    (a : 𝓞 (P.E s)) (q : ℕ) (norm : a * star a = (q : 𝓞 (P.E s))) (n : ℕ) :
    let J := (JointStageRealization.exists_physical P s).choose
    let H := (J.model.U.map (ιₚ.comp J.model.K.val.toRingHom)).rescale t
    let eig (c : 𝓞 (P.E s)) (i : P.Φ s) : valRingCp p :=
      ⟨ιₚ (Φ i (c : P.E s)), norm_le_one_of_isIntegral (ιₚ.comp (Φ i)) c.prop⟩
    let iter (c : 𝓞 (P.E s)) (h : c * star c = (q : 𝓞 (P.E s))) :=
      cmFrameIterate (eig c) q (physical_exitFrame_cmSimilitudeUnit P s p t ht c q h).2.choose n
    let F := iter a norm
    let V := iter (star a) (by rwa [star_star, mul_comm])
    let N := q ^ n
    let W := (physical_exitFrame_multiplicationUnit P s p t ht).choose N
    constantCoeff H = 1 ∧ constantCoeff F.val = 1 ∧
      H.rescale (fun i ↦ (eig a i : ℂ_[p]) ^ n) = seriesToCp F.val * H ^ N ∧
      constantCoeff V.val = 1 ∧
      H.rescale (fun i ↦ (eig (star a) i : ℂ_[p]) ^ n) = seriesToCp V.val * H ^ N ∧
      W.val = F.val.rescale (fun i ↦ eig (star a) i ^ n) * V.val ^ N ∧
      W.val = V.val.rescale (fun i ↦ eig a i ^ n) * F.val ^ N := by
  intro J H eig iter F V N W
  have hn : star a * star (star a) = (q : 𝓞 (P.E s)) := by rwa [star_star, mul_comm]
  have normPower : a ^ n * star (a ^ n) = (N : 𝓞 (P.E s)) := by
    rw [star_pow, ← mul_pow, norm, Nat.cast_pow]
  obtain ⟨one, A, B, rigidA, forward, rigidB, back, first, second⟩ :=
    physical_exitFrame_cmNormFactorization P s p t ht (a ^ n) N normPower
  have eqA : A = F := physical_frameUnit_eq_iterate P s p t ht q a (a ^ n) norm n N rfl rfl A forward
  have eqB : B = V := physical_frameUnit_eq_iterate P s p t ht q (star a) (star (a ^ n)) hn n N
    (star_pow a n) rfl B back
  have axes (c : 𝓞 (P.E s)) : eig (c ^ n) = fun i ↦ eig c i ^ n := by
    funext i
    apply Subtype.ext
    exact map_pow ((ιₚ.comp (Φ i)).comp (algebraMap (𝓞 (P.E s)) (P.E s))) c n
  change H.rescale (fun i ↦ (eig (a ^ n) i : ℂ_[p])) = _ at forward
  change H.rescale (fun i ↦ (eig (star (a ^ n)) i : ℂ_[p])) = _ at back
  change W.val = A.val.rescale (eig (star (a ^ n))) * B.val ^ N at first
  change W.val = B.val.rescale (eig (a ^ n)) * A.val ^ N at second
  rw [eqA] at rigidA forward first second
  rw [eqB] at rigidB back first second
  rw [axes] at forward second
  rw [star_pow, axes] at back first
  exact ⟨one, rigidA, forward, rigidB, back, first, second⟩

/-- In the selected strict Cartier chart the recursive unit for multiplication
by `p^(f*m)` is the product of the signed multipliers for an integral CM
similitude and its conjugate. Each pullback order uses the same two units. -/
theorem physical_goodPrime_cartierDualFrame (P : Parameters k) (s p : ℕ) [Fact p.Prime]
    [PadicPlace p] (hq : ¬p ∣ P.q₁ s) (hd : p ≠ P.d) (a : 𝓞 (P.E s)) (f m : ℕ)
    (norm : a * star a = (p : 𝓞 (P.E s)) ^ f) :
    let J := (JointStageRealization.exists_physical P s).choose
    let C := (physical_goodPrime_cmFieldInputs P s p hq hd).2.choose
    let t := fun i ↦ (C.t i : ℂ_[p])
    let H := (J.model.U.map (ιₚ.comp J.model.K.val.toRingHom)).rescale t
    let Y := (physical_goodPrime_integralCartierReadings P s p hq hd).choose
    let U := (physical_goodPrime_cartierPowerUnits P s p hq hd).choose
    let eig (c : 𝓞 (P.E s)) (i : P.Φ s) : valRingCp p :=
      ⟨ιₚ (Φ i (c : P.E s)), norm_le_one_of_isIntegral (ιₚ.comp (Φ i)) c.prop⟩
    let N := p ^ (f * m)
    constantCoeff H = 1 ∧ ∃ W V : (MvPowerSeries (P.Φ s) (valRingCp p))ˣ,
      constantCoeff W.val = 1 ∧ H.rescale (fun i ↦ ιₚ (Φ i (a : P.E s)) ^ m) = seriesToCp W.val * H ^ N ∧
      constantCoeff V.val = 1 ∧ H.rescale (fun i ↦ (eig (star a) i : ℂ_[p]) ^ m) = seriesToCp V.val * H ^ N ∧
      (U (f * m)).val.subst Y = W.val.rescale (fun i ↦ eig (star a) i ^ m) * V.val ^ N ∧
      (U (f * m)).val.subst Y = V.val.rescale (fun i ↦ eig a i ^ m) * W.val ^ N := by
  intro J C t H Y U eig N
  have ht (i : P.Φ s) : ‖t i‖ ≤ ‖(P.exists_splitWildExitScale s p i).choose‖ := by
    change ‖(C.t i : ℂ_[p])‖ ≤ _
    rw [C.ht_norm, physical_goodPrime_radius_eq_exitScale P s p hq hd]
  let q := p ^ f
  have ha : a * star a = (q : 𝓞 (P.E s)) := by simpa only [q, Nat.cast_pow] using norm
  obtain ⟨one, rigidF, front, rigidV, back, first, second⟩ :=
    physical_exitFrame_cmNormIterates P s p t ht a q ha m
  have degree : q ^ m = N := (pow_mul p f m).symm
  rw [degree] at front back first second
  have integer := physical_goodPrime_cartierPowerUnit_eq_exitFrame P s p hq hd (f * m)
  exact ⟨one, _, _, rigidF, front, rigidV, back, integer.trans first, integer.trans second⟩

end ERH.VacuumDescent.CubicalFibreModel
