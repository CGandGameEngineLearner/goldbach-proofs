import New.Derivatives.Vacuum.TranslatedCubicalBasis

/-! # Multiplication on the translated cubical line

The Gaussian-normalized analytic basis has the same quadratic weight as
the cubical frame. Rigidification identifies the constants for two charts.
-/

noncomputable section

open New New.Space NumberField CategoryTheory AlgebraicGeometry
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel.SignedCharts

variable {L E E' : Type} [Field L] [Field E] [CMType E] [WeilData E]
  [Field E'] [CMType E'] [WeilData E'] {ι : L →+* ℂ}
  {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))}

private theorem realImage_multiple (m : ℕ) (γ : Unit → E) :
    realImage (m • γ) = m • realImage γ :=
  (realImageHom (E := E) (n := Unit)).map_nsmul m γ

private theorem basisReading_eq (C : SignedCharts ι M E) (γ : Unit → E) (i : M.chart) :
    C.basisReading γ i = Complex.exp (-(fockForm _ (realImage γ) (realImage γ) / 2)) *
      C.basis (realImage γ) i := by
  simp [basisReading, ratShift, RealComplexForm.thetaShift_apply]

private theorem basisReading_at_zero (C : SignedCharts ι M E) (i : M.chart) :
    C.basisReading 0 i = C.basis 0 i := by
  rw [basisReading_eq, realImage_zero]
  simp

private theorem basisReading_power_frame (C : SignedCharts ι M E) (m : ℕ) :
    ∃ c : ℂ, ∀ (γ : Unit → E) i j, LandsIn (C.point (realImage γ)) (M.line.opens i) →
      LandsIn (C.point (realImage (m • γ))) (M.line.opens j) →
      C.basisReading γ i ^ (m ^ 2) * M.frame m (fun _ ↦ i, j) _ (C.point (realImage γ)) =
        c * C.basisReading (m • γ) j := by
  obtain ⟨c,hc⟩ := C.power_basis m
  refine ⟨c, fun γ i j hi hj ↦ ?_⟩
  have h := hc (realImage γ) i j hi (realImage_multiple m γ ▸ hj)
  have hd : cmDiag (m : E) (realImage γ) = realImage (m • γ) := by
    rw [cmDiag_realImage, Nat.cast_smul_eq_nsmul]
  have hQ := fockForm_cmDiag_eq_mul (a := (m : E)) (N := m^2) (by simp [pow_two])
    (realImage γ) (realImage γ)
  rw [hd] at hQ
  rw [basisReading_eq, basisReading_eq, mul_pow, mul_assoc, h, ← Complex.exp_nat_mul, hQ,
    realImage_multiple]
  rw [mul_left_comm]
  congr 2
  ring

/-- Multiples of geometrically conjugate centres are conjugate. -/
theorem point_nsmul_of_matched (τ : ℂ ≃+* ℂ) (C : SignedCharts ι M E)
    (D : SignedCharts (τ.toRingHom.comp ι) M E') (γ : Unit → E) (δ : Unit → E')
    (hx : specMap τ.toRingHom ≫ C.point (realImage γ) = D.point (realImage δ)) (m : ℕ) :
    specMap τ.toRingHom ≫ C.point (realImage (m • γ)) = D.point (realImage (m • δ)) := by
  rw [realImage_multiple, realImage_multiple, ← C.point_multiple, ← D.point_multiple,
    ← Category.assoc, hx]

private theorem map_frame (τ : ℂ ≃+* ℂ) (C : SignedCharts ι M E)
    (D : SignedCharts (τ.toRingHom.comp ι) M E') {z : InfinitePlace E × Unit → ℂ}
    {w : InfinitePlace E' × Unit → ℂ} (hx : specMap τ.toRingHom ≫ C.point z = D.point w)
    (m : ℕ) {i j : M.chart} (hi : LandsIn (C.point z) (M.line.opens i))
    (hj : LandsIn (C.point (m • z)) (M.line.opens j)) :
    τ (M.frame m (fun _ ↦ i,j) _ (C.point z)) = M.frame m (fun _ ↦ i,j) _ (D.point w) := by
  have h := (M.cubical m).1.1 (fun _ ↦ i,j) (CommRingCat.ofHom τ.toRingHom)
    (C.point z) (C.frame_lands hi hj)
  change M.frame m _ _ (specMap τ.toRingHom ≫ C.point z) = τ _ at h
  rwa [hx, eq_comm] at h

private theorem point_zero_eq {L E : Type} [Field L] [Field E] [CMType E] [WeilData E]
    {σ : L →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))}
    (C : SignedCharts σ M E) : C.point 0 = complexBase σ ≫ M.origin := by
  let π : Over.mk (complexBase σ) ⟶ Over.mk (𝟙 _) := Over.homMk (complexBase σ)
  have h : π ≫ (0 : Over.mk (𝟙 _) ⟶ M.group) = 0 := by simp
  change (C.expMap 0).left = (π ≫ (0 : Over.mk (𝟙 _) ⟶ M.group)).left
  rw [map_zero, h]

/-- A conjugate pair of rational centres stays conjugate under multiplication,
and the transport scalar is raised to the square of the multiplier. -/
theorem translatedLinePhase_nsmul (τ : ℂ ≃+* ℂ) (C : SignedCharts ι M E)
    (D : SignedCharts (τ.toRingHom.comp ι) M E') (γ : Unit → E) (δ : Unit → E')
    (hx : specMap τ.toRingHom ≫ C.point (realImage γ) = D.point (realImage δ)) (m : ℕ) :
    translatedLinePhase τ C D (m • γ) (m • δ) = translatedLinePhase τ C D γ δ ^ (m ^ 2) := by
  obtain ⟨c,hc⟩ := basisReading_power_frame C m
  obtain ⟨d,hd⟩ := basisReading_power_frame D m
  obtain ⟨j,hj⟩ := (M.line.pull M.origin).exists_landsIn (complexBase ι)
  have hb : specMap τ.toRingHom ≫ complexBase ι = complexBase (τ.toRingHom.comp ι) :=
    (Spec.map_comp _ _).symm
  have hz : specMap τ.toRingHom ≫ C.point 0 = D.point 0 := by
    rw [point_zero_eq C, point_zero_eq D, ← Category.assoc, hb]
  have hzj : LandsIn (C.point 0) (M.line.opens j) := point_zero_eq C ▸ landsIn_preimage.mp hj
  have hdj : LandsIn (D.point 0) (M.line.opens j) := hz ▸ hzj.comp _
  have hr := M.rigidified.1.1 j (CommRingCat.ofHom τ.toRingHom) (complexBase ι) hj
  change M.rigidification j _ (specMap τ.toRingHom ≫ complexBase ι) = τ _ at hr
  rw [hb] at hr
  have h0 : τ (C.basis 0 j) = D.basis 0 j := by
    apply mul_right_cancel₀ ((M.rigidified.2 j _ _ (hb ▸ hj.comp _)).ne_zero)
    rw [D.rigidified j (hb ▸ hj.comp _), hr, ← map_mul, C.rigidified j hj, map_one]
  have hcz := hc 0 j j (by simpa only [realImage_zero] using hzj)
    (by simpa only [nsmul_zero, realImage_zero] using hzj)
  have hdz := hd 0 j j (by simpa only [realImage_zero] using hdj)
    (by simpa only [nsmul_zero, realImage_zero] using hdj)
  simp only [nsmul_zero, realImage_zero, basisReading_at_zero C] at hcz
  simp only [nsmul_zero, realImage_zero, basisReading_at_zero D] at hdz
  have hcz' := congrArg τ hcz
  simp only [map_mul, map_pow, h0, map_frame τ C D hz m hzj (by simpa using hzj)] at hcz'
  have hcmap := mul_right_cancel₀ (D.nonzero _ _ hdj) (hcz'.symm.trans hdz)
  have hdne : d ≠ 0 := by
    intro h
    rw [h, zero_mul] at hdz
    exact (mul_ne_zero (pow_ne_zero _ (D.nonzero _ _ hdj))
      ((M.cubical m).2 _ _ _ (D.frame_lands hdj (by simpa using hdj))).ne_zero) hdz
  have hx' := point_nsmul_of_matched τ C D γ δ hx m
  obtain ⟨i,hi⟩ := M.line.exists_landsIn (C.point (realImage γ))
  obtain ⟨k,hk⟩ := M.line.exists_landsIn (C.point (realImage (m • γ)))
  have hk' := hx' ▸ hk.comp (specMap τ.toRingHom)
  have hi' := hx ▸ hi.comp (specMap τ.toRingHom)
  have h := congrArg τ (hc γ i k hi hk)
  simp only [map_mul, map_pow, hcmap, map_frame τ C D hx m hi (realImage_multiple m γ ▸ hk)] at h
  have g := hd δ i k hi' hk'
  rw [translatedLinePhase_eq_div _ _ _ _ _ hx' hk, translatedLinePhase_eq_div _ _ _ _ _ hx hi,
    div_pow, div_eq_div_iff (D.basisReading_ne_zero _ hk') (pow_ne_zero _ (D.basisReading_ne_zero _ hi'))]
  apply mul_left_cancel₀ hdne
  linear_combination (D.basisReading δ i ^ (m ^ 2)) * (-h) + (τ (C.basisReading γ i)) ^ (m ^ 2) * g

private theorem evenPeriod (γ : Unit → E) (N : ℕ) (hp : (N : E) • γ ∈ idealLattice E Unit) :
    (2 * N) • γ ∈ idealLattice E Unit ∧ stdLattice.semichar (finiteImage ((2 * N) • γ)) = 1 := by
  rw [Nat.cast_smul_eq_nsmul] at hp
  rw [mul_smul]
  refine ⟨(idealLattice E Unit).nsmul_mem hp 2, ?_⟩
  have hs := semichar_finiteImage_smul_eq_pow (a := (2 : E)) (N := 4) (by norm_num) (N • γ)
  rw [show (2 : E) • (N • γ) = (2 : ℕ) • (N • γ) by simp [two_smul]] at hs
  rw [hs, show 4 = 2 * 2 by decide, pow_mul, sq (stdLattice.semichar _),
    stdLattice.semichar_mul_self (mem_idealLattice.mp hp), one_pow]

private theorem point_evenPeriod (C : SignedCharts ι M E) (γ : Unit → E) (N : ℕ)
    (hp : (N : E) • γ ∈ idealLattice E Unit) :
    C.point (realImage ((1 + 2 * N) • γ)) = C.point (realImage γ) := by
  rw [add_smul, one_smul, realImage_add]
  simp only [point, map_add, add_zero, C.period _ (evenPeriod γ N hp).1]

private theorem basisReading_evenPeriod (C : SignedCharts ι M E) (γ : Unit → E) (N : ℕ)
    (hp : (N : E) • γ ∈ idealLattice E Unit) {i : M.chart}
    (hi : LandsIn (C.point (realImage γ)) (M.line.opens i)) :
    C.basisReading ((1 + 2 * N) • γ) i = C.basisReading γ i := by
  obtain ⟨hl,hχ⟩ := evenPeriod γ N hp
  rw [basisReading_eq, basisReading_eq, add_smul, one_smul, realImage_add,
    C.automorphy _ hl _ i hi, ahMultiplier, hχ, inv_one, one_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [realImage_multiple]
  simp only [map_add, _root_.add_apply, map_nsmul, _root_.smul_apply]
  simp only [nsmul_eq_mul]
  ring

/-- On matched rational points killed by N the Gaussian-normalized basis phase
has order dividing 4N. The proof uses the even period 2Nγ on the same ray. -/
theorem translatedLinePhase_order_dvd_four_mul (τ : ℂ ≃+* ℂ) (C : SignedCharts ι M E)
    (D : SignedCharts (τ.toRingHom.comp ι) M E') (γ : Unit → E) (δ : Unit → E') (N : ℕ)
    (hp : (N : E) • γ ∈ idealLattice E Unit) (hp' : (N : E') • δ ∈ idealLattice E' Unit)
    (hx : specMap τ.toRingHom ≫ C.point (realImage γ) = D.point (realImage δ)) :
    orderOf (translatedLinePhase τ C D γ δ) ∣ 4 * N := by
  let a := translatedLinePhase τ C D γ δ
  let m := 1 + 2 * N
  obtain ⟨i,hi⟩ := M.line.exists_landsIn (C.point (realImage γ))
  have hmi : LandsIn (C.point (realImage (m • γ))) (M.line.opens i) := point_evenPeriod C γ N hp ▸ hi
  have hm : a ^ (m ^ 2) = a := by
    rw [← translatedLinePhase_nsmul τ C D γ δ hx m,
      translatedLinePhase_eq_div _ _ _ _ _ (point_nsmul_of_matched τ C D γ δ hx m) hmi,
      basisReading_evenPeriod C γ N hp hi, basisReading_evenPeriod D δ N hp' (hx ▸ hi.comp _)]
    exact (translatedLinePhase_eq_div _ _ _ _ _ hx hi).symm
  have htwo : a ^ (N ^ 2 * 2) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (translatedLinePhase_order_dvd τ C D rfl γ δ N hp hp' hx)
  have hne : a ≠ 0 := by
    rw [show a = _ from translatedLinePhase_eq_div _ _ _ _ _ hx hi]
    exact div_ne_zero ((map_ne_zero τ).2 (C.basisReading_ne_zero _ hi)) (D.basisReading_ne_zero _ (hx ▸ hi.comp _))
  apply orderOf_dvd_of_pow_eq_one
  change a ^ (4 * N) = 1
  apply mul_left_cancel₀ hne
  rw [mul_one]
  rw [show m ^ 2 = 1 + (4 * N + N ^ 2 * 2 * 2) by dsimp [m]; ring, pow_add, pow_one,
    pow_add, pow_mul a (N ^ 2 * 2) 2, htwo, one_pow, mul_one] at hm
  exact hm

end ERH.VacuumDescent.CubicalFibreModel.SignedCharts
