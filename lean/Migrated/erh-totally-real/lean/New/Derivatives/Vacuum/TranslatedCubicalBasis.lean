import New.Derivatives.Vacuum.CubicalFibreEvaluation

/-! # Cubical transport of a translated local basis

The value of the translated analytic basis gives the scalar on the
entire fibre, including a base point of the global sections.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Space
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel

variable {L : Type} [Field L] {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))}
variable {E : Type} [Field E] [CMType E] [WeilData E]
variable {ι : L →+* ℂ} {S : M.chart → PointFn M.X}
variable {F : (InfinitePlace E × Unit → ℂ) → ℂ}

/-- The translated analytic basis itself, evaluated at the origin. -/
def TorsionCharts.basisReading (D : M.TorsionCharts ι F S) (γ : Unit → E) (i : M.chart) : ℂ :=
  ratShift γ (fun _ ↦ D.basis γ i) 0

/-- The cubical frame computes the signed power of a local basis reading. -/
theorem TorsionCharts.basisReading_pow_mul_frame (D : M.TorsionCharts ι F S)
    (γ : Unit → E) (N : ℕ) (hper : (N : E) • γ ∈ idealLattice E Unit)
    {i j : M.chart} (hi : LandsIn (D.point γ) (M.line.opens i))
    (hj : LandsIn (complexBase ι) ((M.line.pull M.origin).opens j)) :
    (D.basisReading γ i) ^ (N ^ 2) * M.frame N (fun _ ↦ i, j) _ (D.point γ) *
        (M.rigidification j _ (complexBase ι)) ^ (N ^ 2) =
      (stdLattice.semichar (finiteImage ((N : E) • γ)))⁻¹ *
        M.frame N (fun _ ↦ j, j) _ (complexBase ι ≫ M.origin) := by
  have ho : D.point 0 = complexBase ι ≫ M.origin := D.period_point 0 (zero_mem _)
  have hj₀ : LandsIn (D.point 0) (M.line.opens j) := ho ▸ landsIn_preimage.mp hj
  have hjγ : LandsIn (D.point ((N : E) • γ)) (M.line.opens j) :=
    D.period_point _ hper ▸ landsIn_preimage.mp hj
  obtain ⟨c, hc⟩ := D.power_basis N
  have hγ := hc γ i j hi hjγ
  rw [D.period_basis _ hper j hj] at hγ
  have h₀ := hc 0 j j hj₀ (by simpa only [smul_zero] using hj₀)
  simp only [smul_zero] at h₀
  have hpower : D.basis γ i ^ (N ^ 2) * M.frame N (fun _ ↦ i, j) _ (D.point γ) =
      ahMultiplier ((N : E) • γ) 0 *
        (D.basis 0 j ^ (N ^ 2) * M.frame N (fun _ ↦ j, j) _ (complexBase ι ≫ M.origin)) := by
    rw [← ho, h₀, hγ, mul_left_comm]
  have hA : ahMultiplier ((N : E) • γ) 0 ≠ 0 :=
    mul_ne_zero (inv_ne_zero (semichar_ne_zero _)) (Complex.exp_ne_zero _)
  rw [TorsionCharts.basisReading, ratShift_zero_pow_eq_semichar_inv_mul_div_ahMultiplier (a := (N : E)) (N := N ^ 2)
    (by simp [pow_two])]
  have hrpow : D.basis 0 j ^ (N ^ 2) * M.rigidification j _ (complexBase ι) ^ (N ^ 2) = 1 := by
    rw [← mul_pow, D.rigidified_basis j hj, one_pow]
  field_simp [hA, semichar_ne_zero]
  linear_combination (M.rigidification j _ (complexBase ι)) ^ (N ^ 2) * hpower +
    ahMultiplier ((N : E) • γ) 0 *
      M.frame N (fun _ ↦ j, j) _ (complexBase ι ≫ M.origin) * hrpow

variable {E' : Type} [Field E'] [CMType E'] [WeilData E']
variable {F' : (InfinitePlace E' × Unit → ℂ) → ℂ}

private theorem frame_lands_of_period (D : M.TorsionCharts ι F S)
    (N : ℕ) (γ : Unit → E) (hp : (N : E) • γ ∈ idealLattice E Unit)
    {i j : M.chart} (hi : LandsIn (D.point γ) (M.line.opens i))
    (hj : LandsIn (complexBase ι) ((M.line.pull M.origin).opens j)) :
    LandsIn (D.point γ) (((M.line.pow (N ^ 2)).mul (M.line.pull (M.multiple N)).inv).opens
      (fun _ ↦ i, j)) := by
  refine landsIn_inf.mpr ⟨(landsIn_iInf _).2 fun _ ↦ hi, landsIn_preimage.mpr ?_⟩
  rw [D.multiple_point, D.period_point _ hp]
  exact landsIn_preimage.mp hj

/-- Naturality of the cubical frames and rigidification gives the signed
power identity on the fibre, for any common chart containing the point. -/
theorem TorsionCharts.map_signed_basisReading_pow (D : M.TorsionCharts ι F S) (τ : ℂ →+* ℂ)
    {η : L →+* ℂ} (he : τ.comp ι = η) (D' : M.TorsionCharts η F' S)
    (γ : Unit → E) (γ' : Unit → E') (N : ℕ)
    (hp : (N : E) • γ ∈ idealLattice E Unit) (hp' : (N : E') • γ' ∈ idealLattice E' Unit)
    (hx : specMap τ ≫ D.point γ = D'.point γ') {i : M.chart} (hi : LandsIn (D.point γ) (M.line.opens i)) :
    τ (stdLattice.semichar (finiteImage ((N : E) • γ)) * (D.basisReading γ i) ^ (N ^ 2)) =
      stdLattice.semichar (finiteImage ((N : E') • γ')) * (D'.basisReading γ' i) ^ (N ^ 2) := by
  subst η
  obtain ⟨j, hj⟩ := (M.line.pull M.origin).exists_landsIn (complexBase ι)
  have hbase : specMap τ ≫ complexBase ι = complexBase (τ.comp ι) := (Spec.map_comp _ _).symm
  have hzero : specMap τ ≫ (complexBase ι ≫ M.origin) = complexBase (τ.comp ι) ≫ M.origin := by
    rw [← Category.assoc, hbase]
  have hfi := frame_lands_of_period D N γ hp hi hj
  have ho : D.point 0 = complexBase ι ≫ M.origin := D.period_point _ (zero_mem _)
  have hfj := frame_lands_of_period D N 0 (by simp)
    (ho ▸ landsIn_preimage.mp hj) hj
  rw [ho] at hfj
  have hr := M.rigidified.1.1 j (CommRingCat.ofHom τ) (complexBase ι) hj
  have hft := (M.cubical N).1.1 (fun _ ↦ i, j) (CommRingCat.ofHom τ) (D.point γ) hfi
  have hfo := (M.cubical N).1.1 (fun _ ↦ j, j) (CommRingCat.ofHom τ) (complexBase ι ≫ M.origin) hfj
  change M.rigidification j _ (specMap τ ≫ complexBase ι) = τ _ at hr
  change M.frame N _ _ (specMap τ ≫ D.point γ) = τ _ at hft
  change M.frame N _ _ (specMap τ ≫ (complexBase ι ≫ M.origin)) = τ _ at hfo
  rw [hx] at hft
  rw [hbase] at hr
  rw [hzero] at hfo
  have hfne : τ (M.frame N (fun _ ↦ i, j) _ (D.point γ)) ≠ 0 := (map_ne_zero τ).mpr (((M.cubical N).2 (fun _ ↦ i, j) _ _ hfi).ne_zero)
  have hrne := (map_ne_zero τ).mpr ((M.rigidified.2 j _ _ hj).ne_zero)
  have fromSource := congrArg τ (D.basisReading_pow_mul_frame γ N hp hi hj)
  have fromTarget := D'.basisReading_pow_mul_frame γ' N hp' (hx ▸ hi.comp _) (hbase ▸ hj.comp _)
  rw [hr, hft, hfo] at fromTarget
  simp only [map_mul, map_pow, map_inv₀] at fromSource ⊢
  have hχ := (map_ne_zero τ).2 (semichar_ne_zero (finiteImage ((N : E) • γ)))
  have hχ' := semichar_ne_zero (finiteImage ((N : E') • γ'))
  apply mul_right_cancel₀ (pow_ne_zero (N ^ 2) hrne)
  apply mul_right_cancel₀ hfne
  field_simp [hχ, hχ'] at fromSource fromTarget
  linear_combination fromSource - fromTarget

/-- In a chart the reading of a section is its coordinate times the
translated basis, including when the coordinate vanishes. -/
theorem TorsionCharts.ratShift_eq_basisReading_mul (C : M.TorsionCharts ι F S)
    (γ : Unit → E) {i : M.chart} (hi : LandsIn (C.point γ) (M.line.opens i)) :
    ratShift γ F 0 = C.basisReading γ i * S i _ (C.point γ) := by
  simp only [TorsionCharts.basisReading, ratShift, thetaShift_apply_apply, zero_add, C.section_eq γ i hi, mul_assoc]

namespace SignedCharts

variable {η : L →+* ℂ}

/-- Coordinate of a translated local basis at the rational lift. -/
def basisReading (C : SignedCharts ι M E) (γ : Unit → E) (i : M.chart) : ℂ :=
  ratShift γ (fun _ ↦ C.basis (realImage γ) i) 0

theorem basisReading_ne_zero (C : SignedCharts ι M E) (γ : Unit → E) {i : M.chart}
    (hi : LandsIn (C.point (realImage γ)) (M.line.opens i)) : C.basisReading γ i ≠ 0 := by
  exact mul_ne_zero (Complex.exp_ne_zero _) (C.nonzero _ _ hi)

theorem basisReading_transition (C : SignedCharts ι M E) (γ : Unit → E) {i j : M.chart}
    (hi : LandsIn (C.point (realImage γ)) (M.line.opens i)) (hj : LandsIn (C.point (realImage γ)) (M.line.opens j)) :
    C.basisReading γ i * M.line.transition i j _ (C.point (realImage γ)) = C.basisReading γ j := by
  simp only [basisReading, ratShift, thetaShift_apply_apply, mul_assoc, C.transition _ i j hi hj]

/-- Scalar of the actual conjugating map on a translated fibre in its
two analytic bases. The source chart is eliminated by the transition law. -/
def translatedLinePhase (τ : ℂ ≃+* ℂ) (C : SignedCharts ι M E) (D : SignedCharts η M E')
    (γ : Unit → E) (δ : Unit → E') : ℂ :=
  let i := (M.line.exists_landsIn (C.point (realImage γ))).choose
  τ (C.basisReading γ i) / D.basisReading δ i

theorem translatedLinePhase_eq_div (τ : ℂ ≃+* ℂ) (C : SignedCharts ι M E) (D : SignedCharts η M E')
    (γ : Unit → E) (δ : Unit → E')
    (hpt : specMap τ.toRingHom ≫ C.point (realImage γ) = D.point (realImage δ))
    {j : M.chart} (hj : LandsIn (C.point (realImage γ)) (M.line.opens j)) :
    translatedLinePhase τ C D γ δ = τ (C.basisReading γ j) / D.basisReading δ j := by
  let h := M.line.exists_landsIn (C.point (realImage γ))
  let i := h.choose
  have hi := h.choose_spec
  have di := hpt ▸ hi.comp (specMap τ.toRingHom)
  have dj := hpt ▸ hj.comp (specMap τ.toRingHom)
  have natural := M.line.regular i j (CommRingCat.ofHom τ.toRingHom) (C.point (realImage γ)) (landsIn_inf.mpr ⟨hi, hj⟩)
  change M.line.transition i j _ (specMap τ.toRingHom ≫ C.point (realImage γ)) = τ _ at natural
  rw [hpt] at natural
  change τ (C.basisReading γ i) / D.basisReading δ i = _
  apply (div_eq_div_iff (D.basisReading_ne_zero δ di) (D.basisReading_ne_zero δ dj)).2
  rw [← D.basisReading_transition δ di dj, ← C.basisReading_transition γ hi hj, map_mul, natural]
  ring

/-- The signed power follows from the actual bases, also on a fibre on
which every global section vanishes. -/
theorem translatedLinePhase_signed_pow (τ : ℂ ≃+* ℂ) (C : SignedCharts ι M E) (D : SignedCharts η M E')
    (he : τ.toRingHom.comp ι = η) (γ : Unit → E) (δ : Unit → E') (N : ℕ)
    (hp : (N : E) • γ ∈ idealLattice E Unit) (hp' : (N : E') • δ ∈ idealLattice E' Unit)
    (hpt : specMap τ.toRingHom ≫ C.point (realImage γ) = D.point (realImage δ)) :
    τ (stdLattice.semichar (finiteImage ((N : E) • γ))) * translatedLinePhase τ C D γ δ ^ (N ^ 2) =
      stdLattice.semichar (finiteImage ((N : E') • δ)) := by
  have zeroSec : M.line.IsSection 0 := by simp [LineBundle.IsSection, PointFn.IsRegularOn]
  obtain ⟨i, hi⟩ := M.line.exists_landsIn (C.point (realImage γ))
  have h := (C.torsionCharts zeroSec).map_signed_basisReading_pow τ.toRingHom he (D.torsionCharts zeroSec)
    γ δ N hp hp' hpt hi
  change τ (_ * (C.basisReading γ i) ^ (N ^ 2)) = _ * (D.basisReading δ i) ^ (N ^ 2) at h
  rw [map_mul, map_pow] at h
  rw [translatedLinePhase_eq_div τ C D γ δ hpt hi, div_pow, ← mul_div_assoc]
  exact (div_eq_iff (pow_ne_zero _ (D.basisReading_ne_zero δ (hpt ▸ hi.comp _)))).2 h

/-- The actual fibre scalar has order dividing the signed level. -/
theorem translatedLinePhase_order_dvd (τ : ℂ ≃+* ℂ) (C : SignedCharts ι M E) (D : SignedCharts η M E')
    (he : τ.toRingHom.comp ι = η) (γ : Unit → E) (δ : Unit → E') (N : ℕ)
    (hp : (N : E) • γ ∈ idealLattice E Unit) (hp' : (N : E') • δ ∈ idealLattice E' Unit)
    (hpt : specMap τ.toRingHom ≫ C.point (realImage γ) = D.point (realImage δ)) :
    orderOf (translatedLinePhase τ C D γ δ) ∣ N ^ 2 * 2 := by
  apply orderOf_dvd_of_pow_eq_one
  have hs := translatedLinePhase_signed_pow τ C D he γ δ N hp hp' hpt
  have hc : τ (stdLattice.semichar (finiteImage ((N : E) • γ))) ^ 2 = 1 := by
    rw [← map_pow, sq, stdLattice.semichar_mul_self (mem_idealLattice.mp hp), map_one]
  have hd : stdLattice.semichar (finiteImage ((N : E') • δ)) ^ 2 = 1 := by
    rw [sq, stdLattice.semichar_mul_self (mem_idealLattice.mp hp')]
  have hsquare : (τ (stdLattice.semichar (finiteImage ((N : E) • γ))) *
      translatedLinePhase τ C D γ δ ^ (N ^ 2)) ^ 2 = stdLattice.semichar (finiteImage ((N : E') • δ)) ^ 2 :=
    congrArg (fun z : ℂ ↦ z ^ 2) hs
  rw [mul_pow, hc, one_mul, hd] at hsquare
  rwa [pow_mul]

/-- The fibre transport as an element of the group of signed-level roots
of unity. Its complex value is the chart-independent basis ratio. -/
def translatedLineRoot (τ : ℂ ≃+* ℂ) (C : SignedCharts ι M E) (D : SignedCharts η M E')
    (he : τ.toRingHom.comp ι = η) (γ : Unit → E) (δ : Unit → E') {N : ℕ} (hN : N ≠ 0)
    (hp : (N : E) • γ ∈ idealLattice E Unit) (hp' : (N : E') • δ ∈ idealLattice E' Unit)
    (hpt : specMap τ.toRingHom ≫ C.point (realImage γ) = D.point (realImage δ)) : rootsOfUnity (N ^ 2 * 2) ℂ :=
  let _ : NeZero (N ^ 2 * 2) := ⟨by positivity⟩
  rootsOfUnity.mkOfPowEq (translatedLinePhase τ C D γ δ)
    (orderOf_dvd_iff_pow_eq_one.mp (translatedLinePhase_order_dvd τ C D he γ δ N hp hp' hpt))

/-- The same scalar acts on all integral section readings. -/
theorem translatedLinePhase_mul_reading (τ : ℂ ≃+* ℂ) (C : SignedCharts ι M E) (D : SignedCharts η M E')
    (γ : Unit → E) (δ : Unit → E') (hpt : specMap τ.toRingHom ≫ C.point (realImage γ) = D.point (realImage δ))
    (hS : M.line.IsSection S) :
    τ (ratShift γ (C.sectionFunction S) 0) = translatedLinePhase τ C D γ δ * ratShift δ (D.sectionFunction S) 0 := by
  obtain ⟨i, hi⟩ := M.line.exists_landsIn (C.point (realImage γ))
  have hd := hpt ▸ hi.comp (specMap τ.toRingHom)
  have nat := hS.1 i (CommRingCat.ofHom τ.toRingHom) (C.point (realImage γ)) hi
  change S i _ (specMap τ.toRingHom ≫ C.point (realImage γ)) = τ _ at nat
  rw [hpt] at nat
  rw [(C.torsionCharts hS).ratShift_eq_basisReading_mul γ hi, (D.torsionCharts hS).ratShift_eq_basisReading_mul δ hd,
    translatedLinePhase_eq_div τ C D γ δ hpt hi, map_mul]
  change τ (C.basisReading γ i) * τ _ = _ * (D.basisReading δ i * S i _ (D.point (realImage δ)))
  rw [nat, ← mul_assoc, div_mul_cancel₀ _ (D.basisReading_ne_zero δ hd)]
  rfl

/-- Exact semilinear cocycle for composable geometric conjugations on
translated marked lines. No choice of a nonvanishing section enters. -/
theorem translatedLinePhase_trans {G : Type} [Field G] [CMType G] [WeilData G] {κ : L →+* ℂ}
    (τ ν : ℂ ≃+* ℂ) (C : SignedCharts ι M E) (D : SignedCharts η M E') (B : SignedCharts κ M G)
    (γ : Unit → E) (δ : Unit → E') (θ : Unit → G)
    (hx : specMap τ.toRingHom ≫ C.point (realImage γ) = D.point (realImage δ))
    (hy : specMap ν.toRingHom ≫ D.point (realImage δ) = B.point (realImage θ)) :
    translatedLinePhase (τ.trans ν) C B γ θ =
      ν (translatedLinePhase τ C D γ δ) * translatedLinePhase ν D B δ θ := by
  obtain ⟨i, hi⟩ := M.line.exists_landsIn (C.point (realImage γ))
  have hd := hx ▸ hi.comp (specMap τ.toRingHom)
  have hc : specMap (τ.trans ν).toRingHom ≫ C.point (realImage γ) = B.point (realImage θ) := by
    rw [show specMap (τ.trans ν).toRingHom = specMap ν.toRingHom ≫ specMap τ.toRingHom from
        Spec.map_comp (CommRingCat.ofHom τ.toRingHom) (CommRingCat.ofHom ν.toRingHom),
      Category.assoc, hx, hy]
  rw [translatedLinePhase_eq_div _ C B γ θ hc hi, translatedLinePhase_eq_div _ C D γ δ hx hi,
    translatedLinePhase_eq_div _ D B δ θ hy hd, map_div₀]
  change ν (τ _) / _ = _
  field_simp [(map_ne_zero ν).2 (D.basisReading_ne_zero δ hd), B.basisReading_ne_zero θ (hy ▸ hd.comp _)]

end SignedCharts

end ERH.VacuumDescent.CubicalFibreModel
