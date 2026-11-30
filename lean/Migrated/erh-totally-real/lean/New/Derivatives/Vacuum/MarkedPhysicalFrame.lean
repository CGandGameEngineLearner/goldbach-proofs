import New.Derivatives.Vacuum.MarkedChartConstruction
import New.Derivatives.Vacuum.MarkedRosatiGerms
import New.Derivatives.Vacuum.MarkedPhysicalRotation
import New.Derivatives.Vacuum.MarkedRosatiHessian
import New.Derivatives.Vacuum.RankOneMarkedTranslates

/-! # The rank-one physical frame at a nonzero endpoint level -/

noncomputable section

namespace New.Parameters

open CategoryTheory AlgebraicGeometry NumberField MvPowerSeries Space Variety MarkedFrame

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
    {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {O κ ι Y : Type} [CommRing O] [ValuativeArc O] {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A]
    [ModuleObj (𝓞 (P.E s)) A] {U : Uniformisation A (P.Φ s × Unit → ℂ)} {L : LineBundle A.left κ}
    [Finite ι] [Fintype Y] {q : ℕ} {t : P.Φ s → ℂ} {f : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ}

set_option maxHeartbeats 250000 in
/-- The integral primitive section and its norm-form frame supply the rank-one
generator needed at every algebraic level. Rotation and the centered Hessians
are constructed on this frame using only two-variable Rosati comparisons. -/
def integralFrameFactorization_of_rosati
    (C : ClearedThetaChart (stdSpace (P.E s) Unit) (intVacuum (stdSpace (P.E s) Unit)) U L q t f ι Y)
    (hc : CenteredAtIdentity C.point.complexPoint) (hi : CenteredAtIdentity C.point.integralPoint)
    (hΛ : U.lattice = realLattice (P.E s) Unit) (hpar : L.picClass.ParallelogramLaw)
    (he : ∀ (b : 𝓞 (P.E s)) z, U.expMap (cmActionFock (P.E s) Unit b z) = b • U.expMap z)
    (hq : p.Coprime q) (hqO : IsUnit (q : O)) (hemb : C.line.IsProjEmbedding A.hom)
    (hnorm : ‖constantCoeff (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p])‖ ≤ 1)
    (hadj : ∀ b : 𝓞 (P.E s), (SmoothChart.maximal p _).unitMem
      (poincare f (fun i ↦ ιₚ (Φ i.1 (b : P.E s))) 1 /
        poincare f 1 (fun i ↦ ιₚ (Φ i.1 ((star b : 𝓞 (P.E s)) : P.E s)))))
    {δ : 𝓞 (P.E s)} (hδ : δ ≠ 0)
    (hδadj : ∀ x y : A ⟶ A, L.picClass.pairing x (star δ • y) = L.picClass.pairing (δ • x) y)
    (x : Unit → 𝔸f (P.E s)) (hx : x ∈ integralAfter δ (fun w ↦ (p : 𝓞 (P.E s)) ∈ w.asIdeal)) :
    IntegralFrameFactorization (((stdSpace (P.E s) Unit).jetSeriesPi
      (markedDerivativeScale t δ P.markedDiscrClearer)
      ((stdSpace (P.E s) Unit).finHeisenbergOp x (intVacuum (stdSpace (P.E s) Unit)))).map ιₚ) := by
  apply Classical.choice
  let W := stdSpace (P.E s) Unit
  let χ (i : P.Φ s × Unit) := ιₚ.comp (Φ i.1)
  let act (b : 𝓞 (P.E s)) (i : P.Φ s × Unit) := χ i (b : P.E s)
  have hb (b : 𝓞 (P.E s)) (i) : ‖act b i‖ ≤ 1 := norm_ringOfIntegers_le (χ i) b
  obtain ⟨ω,htrace,hn⟩ := HasPrimitiveRoot5040.exists_add_star_eq_one_mul_star_eq_two (E := P.E s)
  have ht : act ω + act (star ω) = 1 := by
    funext i
    exact (map_add ((χ i).comp (algebraMap (𝓞 (P.E s)) (P.E s))) _ _).symm.trans (by rw [htrace, map_one]; rfl)
  have hm : act ω * act (star ω) = 2 := by
    funext i
    exact (map_mul ((χ i).comp (algebraMap (𝓞 (P.E s)) (P.E s))) _ _).symm.trans (by rw [hn, map_ofNat]; rfl)
  obtain ⟨r,hr,hr1⟩ := exists_norm_one_rotation (E := P.E s)
  have hvac : W.entireTheta (intVacuum W) = P.vacuumScale s • W.entireTheta W.vacElem := by
    rw [intVacuum, Fintype.card_unique, pow_one, ← W.entireThetaHom_apply, map_smul, W.entireThetaHom_apply]
  have hθ : IsThetaFunction (idealLattice (P.E s) Unit) (W.entireTheta (intVacuum W)) :=
    W.isThetaFunction_iff.mpr ⟨_,hvac.symm⟩
  have hne : W.entireTheta (intVacuum W) ≠ 0 := by
    rw [hvac]
    exact smul_ne_zero (P.vacuumScale_ne_zero s) W.entireTheta_vacElem_ne_zero
  have hrot := C.rotation_mem hc hi hΛ hq hqO hemb hpar hθ hne r hr
  refine nonempty_integralFrameFactorization_of_smooth_section W ?_ _
    (hasSmoothMarkedTranslates_of_cm_chart W C hc hi hΛ hpar he hq hδ hδadj) x hx
  refine factorization_of_centered P f hnorm
    ((SmoothChart.maximal p _).norm_gradient_le_one_of_rotation f χ r hr1 hrot) (SmoothChart.maximal p _) ?_ ?_
  · have hω := hadj ω
    have hs := hadj (star ω)
    rw [star_star] at hs
    exact centeredHessian_mem_of_trace_one (SmoothChart.maximal p _) f (act ω) (act (star ω))
      (hb _) (hb _) ht hm hω hs
  · intro i j _
    refine ⟨_, _, P.marked_ne_conjugate s i.1 j.1, fun b ↦ ?_⟩
    rw [map_sub]
    let v : 𝓞 (P.E s) := ⟨algebraMap P.F (P.E s) (b : P.F), b.isIntegral_coe.map (IsScalarTower.toAlgHom ℤ P.F (P.E s))⟩
    have h := (SmoothChart.maximal p _).norm_adjoint_mul_hessian_le_one f _ _ (hadj v) i j
    change ‖constantCoeff (hessian f i j) * (ιₚ (Φ i.1 (v : P.E s)) - ιₚ (star (Φ j.1 (v : P.E s))))‖ ≤ 1
    rw [← map_star_complex]
    exact h

/-- The finite Heisenberg semicharacter is a unit at every reading. Its inverse
changes the frame normalization and preserves the log Hessian exactly. -/
private def removePhase {X : Type} {F : MvPowerSeries X ℂ_[p]}
    (c : ℂ_[p]) (hc : ‖c‖ = 1) (H : IntegralFrameFactorization (c • F)) :
    IntegralFrameFactorization F where
  smooth := H.smooth
  eval_integral := H.eval_integral
  deriv_mem := H.deriv_mem
  frame := c⁻¹ • H.frame
  factor := H.factor
  logGradient := H.logGradient
  factor_mem := H.factor_mem
  eq_mul := by
    rw [smul_mul_assoc, ← H.eq_mul, smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mp (hc.trans_ne one_ne_zero)),
      one_smul]
  frame_integral := by simpa [smul_eq_C_mul, hc] using H.frame_integral
  gradient_integral := H.gradient_integral
  frame_deriv i := by rw [Derivation.map_smul, H.frame_deriv, smul_mul_assoc]
  hessian_mem := H.hessian_mem

/-- A factorization of the signed section at all nonzero algebraic pullbacks
supplies the literal rational-frame hypothesis of the rank-one endpoint caller. -/
theorem rationalMarkedFramesAt_of_physicalFactorizations
    {δ : 𝓞 (P.E s)} (hδ : δ ≠ 0) {D : ℕ}
    (H : ∀ (b : 𝓞 (P.E s)), b ≠ 0 → ∀ x ∈ integralAfter b (fun w ↦ (p : 𝓞 (P.E s)) ∈ w.asIdeal),
      let W := stdSpace (P.E s) Unit
      Nonempty (IntegralFrameFactorization
        ((W.jetSeriesPi (markedDerivativeScale t b D) (W.finHeisenbergOp x (intVacuum W))).map ιₚ))) :
    RationalMarkedFramesAt (p := p) (stdSpace (P.E s) Unit) t δ D := by
  intro γ m hm hγ
  let W := stdSpace (P.E s) Unit
  have hm0 : m ≠ 0 := fun h ↦ (Fact.out : p.Prime).ne_one (by simpa [h] using hm)
  have hx : finiteImage γ ∈ integralAfter ((m : 𝓞 (P.E s)) * δ) (fun w ↦ (p : 𝓞 (P.E s)) ∈ w.asIdeal) := by
    intro i w _
    have hl := mem_Ô.mp (hγ i) w
    have hmul : finiteImage id ((m : P.E s) * (δ * γ i)) =
        algebraMap (P.E s) (𝔸f (P.E s)) (((m : 𝓞 (P.E s)) * δ : 𝓞 (P.E s)) : P.E s) * finiteImage γ i := by
      simp [finiteImage, mul_comm, mul_left_comm, mul_assoc]
    rw [hmul] at hl
    exact hl
  obtain ⟨B⟩ := H _ (mul_ne_zero (Nat.cast_ne_zero.mpr hm0) hδ) _ hx
  obtain ⟨c,hc,hphase⟩ := W.exists_isOfFinOrder_finHeisenbergOp_eq_smul_rho (finiteImage γ)
  change IntegralFrameFactorization ((W.jetSeriesPi _ (W.finHeisenbergOp _ (intVacuum W))).map ιₚ) at B
  simp only [hphase, _root_.smul_apply, map_smul, smul_eq_C_mul, map_mul, map_C] at B
  rw [← smul_eq_C_mul] at B
  exact ⟨removePhase (ιₚ c) (ιₚ.isOfFinOrder hc).norm_eq_one B⟩

/-- The same chart supplies the raw rational translates at every auxiliary
prime-to-p multiple of the level, as required by the physical endpoint. -/
theorem rationalMarkedFramesAt_of_rosati
    (C : ClearedThetaChart (stdSpace (P.E s) Unit) (intVacuum (stdSpace (P.E s) Unit)) U L q t f ι Y)
    (hc : CenteredAtIdentity C.point.complexPoint) (hi : CenteredAtIdentity C.point.integralPoint)
    (hΛ : U.lattice = realLattice (P.E s) Unit) (hpar : L.picClass.ParallelogramLaw)
    (he : ∀ (b : 𝓞 (P.E s)) z, U.expMap (cmActionFock (P.E s) Unit b z) = b • U.expMap z)
    (hq : p.Coprime q) (hqO : IsUnit (q : O)) (hemb : C.line.IsProjEmbedding A.hom)
    (hnorm : ‖constantCoeff (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p])‖ ≤ 1)
    (hadj : ∀ b : 𝓞 (P.E s), (SmoothChart.maximal p _).unitMem
      (poincare f (fun i ↦ ιₚ (Φ i.1 (b : P.E s))) 1 /
        poincare f 1 (fun i ↦ ιₚ (Φ i.1 ((star b : 𝓞 (P.E s)) : P.E s)))))
    (hclass : ∀ (b : 𝓞 (P.E s)) (x y : A ⟶ A),
      L.picClass.pairing x (star b • y) = L.picClass.pairing (b • x) y)
    {δ : 𝓞 (P.E s)} (hδ : δ ≠ 0) :
    RationalMarkedFramesAt (p := p) (stdSpace (P.E s) Unit) t δ P.markedDiscrClearer :=
  rationalMarkedFramesAt_of_physicalFactorizations hδ fun b hb x hx ↦
    ⟨integralFrameFactorization_of_rosati C hc hi hΛ hpar he hq hqO hemb hnorm hadj hb (hclass b) x hx⟩

set_option maxHeartbeats 350000 in
/-- Construct the rational frames for the physical upper profile on the same
primitive section, using the integral Rosati law of its line. -/
theorem rationalMarkedFramesAt_of_thetaPresentation (M : ERH.ThetaModel P s)
    {N : LineBundle A.left ι} {θ : (P.Φ s × Unit → ℂ) → ι → ℂ} {χ : (P.Φ s × Unit → ℂ) → ℂ}
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) N
      (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ)
    (hΛ : U.lattice = realLattice (P.E s) Unit) (hq : p.Coprime q)
    (hqO : IsUnit (q : O)) (hemb : N.IsProjEmbedding A.hom)
    (hpull : N.picClass = (L.pull (q • 𝟙 A).left).picClass)
    (hpar : L.picClass.ParallelogramLaw)
    (hsec : (fun z ↦ Space.entireTheta (intVacuum (stdSpace (P.E s) Unit)) (q • z)) ∈ LinearMap.range (thetaEval H))
    (he : ∀ (b : 𝓞 (P.E s)) z, U.expMap (cmActionFock (P.E s) Unit b z) = b • U.expMap z)
    (hclass : ∀ {B : Over (Spec ⟨O⟩)} (b : 𝓞 (P.E s)) (x y : B ⟶ A),
      L.picClass.pairing (b • x) y = L.picClass.pairing x (star b • y))
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) (fun j ↦ M.s_upper j.1) p Y)
    (hc : CenteredAtIdentity M₁.complexPoint) (hi : CenteredAtIdentity M₁.integralPoint)
    (i : ι) (hθ₀ : θ 0 i ≠ 0) (hnorm : ‖ιₚ (θ 0 i)‖ ≤ 1)
    (hco : LandsIn M₁.complexPoint (N.opens i)) (hio : LandsIn M₁.integralPoint (N.opens i))
    {T : Over (Spec ⟨O⟩)} [IsAbelianScheme T] {V : Uniformisation T (Fin 2 × (P.Φ s × Unit) → ℂ)}
    {Y₂ : Type} [Fintype Y₂]
    (M₂ : MatchedFormalPoint (atGeneric V.expMap) (fun j ↦ (q : ℂ)⁻¹ * M.s_upper j.2.1) p Y₂)
    (x y : T ⟶ A) (hx : ∀ z, V.expMap z ≫ x = U.expMap (fun j ↦ z (0,j)))
    (hy : ∀ z, V.expMap z ≫ y = U.expMap (fun j ↦ z (1,j)))
    (hc₂ : ∀ a b : 𝓞 (P.E s), LandsIn M₂.complexPoint ((a • x + b • y).left ⁻¹ᵁ N.opens i))
    (hi₂ : ∀ a b : 𝓞 (P.E s), LandsIn M₂.integralPoint ((a • x + b • y).left ⁻¹ᵁ N.opens i))
    {δ : 𝓞 (P.E s)} (hδ : δ ≠ 0) :
    RationalMarkedFramesAt (p := p) (stdSpace (P.E s) Unit) M.s_upper δ P.markedDiscrClearer := by
  let W := stdSpace (P.E s) Unit
  have hvac : W.entireTheta (intVacuum W) = P.vacuumScale s • W.entireTheta W.vacElem := by
    rw [intVacuum, Fintype.card_unique, pow_one, ← W.entireThetaHom_apply, map_smul, W.entireThetaHom_apply]
  have hq0 : q ≠ 0 := fun h ↦ (Fact.out : p.Prime).ne_one (by simpa [h] using hq)
  obtain ⟨G,C,hM,hN,h₀,hG⟩ := exists_clearedThetaChart H hΛ hq0 hpull hsec
    (W.isThetaFunction_iff.mpr ⟨_,hvac.symm⟩) (by rw [hvac]; exact smul_ne_zero (P.vacuumScale_ne_zero s) W.entireTheta_vacElem_ne_zero)
    M₁ i hθ₀ hco hio
  apply rationalMarkedFramesAt_of_rosati C (hM ▸ hc) (hM ▸ hi) hΛ hpar he hq hqO (hN ▸ hemb) ?_ ?_
    (fun b x y ↦ (hclass b x y).symm) hδ
  · change ‖constantCoeff ((MvPowerSeries.map ιₚ) (G : MvPowerSeries (P.Φ s × Unit) ℂ))‖ ≤ 1
    rwa [constantCoeff_map, h₀]
  · intro b
    have hpair : N.picClass.pairing (b • x) y = N.picClass.pairing x (star b • y) := by
      rw [hpull, ← Pic.pull_picClass, pull_nsmul_eq_sq_smul hpar]
      rw [hpar.nsmul_pairing_eq_pairing_nsmul, hpar.nsmul_pairing_eq_pairing_nsmul,
        hpar.pairing_nsmul_left, hpar.pairing_nsmul_left, hclass]
    exact rosati_unitMem_of_pairing_raw (E := P.E s) (n := Unit) (q := q)
      (t := fun j ↦ (q : ℂ)⁻¹ * M.s_upper j.1) H M₂ x y hx hy he b hpair i hθ₀ hc₂ hi₂ G hG

end New.Parameters
