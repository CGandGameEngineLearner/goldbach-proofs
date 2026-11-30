import New.Derivatives.Vacuum.CubicalFibreUniformisation
import New.Derivatives.Vacuum.CubicalSectionDegree
import New.Derivatives.Vacuum.PhysicalThetaTransport

/-! # Conjugate torsion readings of the same rigidified integral section -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Space
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel

variable {L : Type} [Field L] {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))}
variable {E : Type} [Field E] [CMType E] [WeilData E]
variable {ι : L →+* ℂ} {S : M.chart → PointFn M.X}
variable {F : (InfinitePlace E × Unit → ℂ) → ℂ}

/-- The analytic signed charts are determined by their point map and their bases. -/
theorem SignedCharts.ext_expMap_basis {C D : SignedCharts ι M E}
    (hf : C.expMap = D.expMap) (hb : C.basis = D.basis) : C = D := by
  cases C
  cases D
  cases hf
  cases hb
  rfl

/-- Evaluate the algebraic cubical power frame at the torsion point and at the rigidified origin.
This identity leaves only a finite-order phase outside the algebraic coefficients. -/
theorem TorsionCharts.ratShift_pow_mul_frame (D : M.TorsionCharts ι F S)
    (γ : Unit → E) (N : ℕ) (hper : (N : E) • γ ∈ idealLattice E Unit)
    {i j : M.chart} (hi : LandsIn (D.point γ) (M.line.opens i))
    (hj : LandsIn (complexBase ι) ((M.line.pull M.origin).opens j)) :
    (ratShift γ F 0) ^ (N ^ 2) * M.frame N (fun _ ↦ i, j) _ (D.point γ) *
        (M.rigidification j _ (complexBase ι)) ^ (N ^ 2) =
      (stdLattice.semichar (finiteImage ((N : E) • γ)))⁻¹ * (S i _ (D.point γ)) ^ (N ^ 2) *
        M.frame N (fun _ ↦ j, j) _ (complexBase ι ≫ M.origin) :=
  D.atComplexPoint.ratShift_pow_mul_frame γ N hper hi hj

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

/-- Cubical rigidification transports the signed power of a reading at a
division point across a field embedding. The semicharacters are
evaluated on the periods in the respective Weil coordinates. -/
theorem TorsionCharts.map_signed_ratShift_pow (D : M.TorsionCharts ι F S) (τ : ℂ →+* ℂ)
    {η : L →+* ℂ} (he : τ.comp ι = η) (D' : M.TorsionCharts η F' S) (hS : M.line.IsSection S)
    (γ : Unit → E) (γ' : Unit → E') (N : ℕ)
    (hp : (N : E) • γ ∈ idealLattice E Unit) (hp' : (N : E') • γ' ∈ idealLattice E' Unit)
    (hx : specMap τ ≫ D.point γ = D'.point γ') :
    τ (stdLattice.semichar (finiteImage ((N : E) • γ)) * (ratShift γ F 0) ^ (N ^ 2)) =
      stdLattice.semichar (finiteImage ((N : E') • γ')) * (ratShift γ' F' 0) ^ (N ^ 2) := by
  subst η
  obtain ⟨i, hi⟩ := M.line.exists_landsIn (D.point γ)
  obtain ⟨j, hj⟩ := (M.line.pull M.origin).exists_landsIn (complexBase ι)
  have hbase : specMap τ ≫ complexBase ι = complexBase (τ.comp ι) := (Spec.map_comp _ _).symm
  have hzero : specMap τ ≫ (complexBase ι ≫ M.origin) = complexBase (τ.comp ι) ≫ M.origin := by
    rw [← Category.assoc, hbase]
  have hfi := frame_lands_of_period D N γ hp hi hj
  have ho : D.point 0 = complexBase ι ≫ M.origin := D.period_point _ (zero_mem _)
  have hfj := frame_lands_of_period D N 0 (by simp)
    (ho ▸ landsIn_preimage.mp hj) hj
  rw [ho] at hfj
  have hs := hS.1 i (CommRingCat.ofHom τ) (D.point γ) hi
  have hr := M.rigidified.1.1 j (CommRingCat.ofHom τ) (complexBase ι) hj
  have hft := (M.cubical N).1.1 (fun _ ↦ i, j) (CommRingCat.ofHom τ) (D.point γ) hfi
  have hfo := (M.cubical N).1.1 (fun _ ↦ j, j) (CommRingCat.ofHom τ) (complexBase ι ≫ M.origin) hfj
  change S i _ (specMap τ ≫ D.point γ) = τ _ at hs
  change M.rigidification j _ (specMap τ ≫ complexBase ι) = τ _ at hr
  change M.frame N _ _ (specMap τ ≫ D.point γ) = τ _ at hft
  change M.frame N _ _ (specMap τ ≫ (complexBase ι ≫ M.origin)) = τ _ at hfo
  rw [hx] at hs hft
  rw [hbase] at hr
  rw [hzero] at hfo
  have hfne : τ (M.frame N (fun _ ↦ i, j) _ (D.point γ)) ≠ 0 := (map_ne_zero τ).mpr (((M.cubical N).2 (fun _ ↦ i, j) _ _ hfi).ne_zero)
  have hrne := (map_ne_zero τ).mpr ((M.rigidified.2 j _ _ hj).ne_zero)
  have fromSource := congrArg τ (D.ratShift_pow_mul_frame γ N hp hi hj)
  have fromTarget := D'.ratShift_pow_mul_frame γ' N hp' (hx ▸ hi.comp _) (hbase ▸ hj.comp _)
  rw [hs, hr, hft, hfo] at fromTarget
  simp only [map_mul, map_pow, map_inv₀] at fromSource ⊢
  have hχ := (map_ne_zero τ).2 (semichar_ne_zero (finiteImage ((N : E) • γ)))
  have hχ' := semichar_ne_zero (finiteImage ((N : E') • γ'))
  apply mul_right_cancel₀ (pow_ne_zero (N ^ 2) hrne)
  apply mul_right_cancel₀ hfne
  field_simp [hχ, hχ'] at fromSource fromTarget
  linear_combination fromSource - fromTarget

/-- The absolute value of the image of a cubical reading agrees with the reading after transporting
its algebraic torsion point to the conjugate complex fibre. The signed charts, period labels
and Weil data on the two complex fibres may differ. -/
theorem TorsionCharts.norm_map_ratShift_eq (D : M.TorsionCharts ι F S) (τ : ℂ →+* ℂ)
    {η : L →+* ℂ} (he : τ.comp ι = η) (D' : M.TorsionCharts η F' S) (hS : M.line.IsSection S)
    (γ : Unit → E) (γ' : Unit → E') (hx : specMap τ ≫ D.point γ = D'.point γ') :
    ‖τ (ratShift γ F 0)‖ = ‖ratShift γ' F' 0‖ := by
  subst η
  obtain ⟨a, ha, hγ⟩ := exists_nat_pos_smul_mem_idealLattice γ
  obtain ⟨b, hb, hγ'⟩ := exists_nat_pos_smul_mem_idealLattice γ'
  let N := a * b
  have hp : (N : E) • γ ∈ idealLattice E Unit := by
    simpa only [N, Nat.cast_mul, mul_comm (a : E) b, mul_smul, Nat.cast_smul_eq_nsmul] using
      (idealLattice E Unit).nsmul_mem hγ b
  have hp' : (N : E') • γ' ∈ idealLattice E' Unit := by
    simpa only [N, Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul] using
      (idealLattice E' Unit).nsmul_mem hγ' a
  have h := congrArg (fun z : ℂ ↦ ‖z‖) (D.map_signed_ratShift_pow τ rfl D' hS γ γ' N hp hp' hx)
  have hχ : ‖τ (stdLattice.semichar (finiteImage ((N : E) • γ)))‖ = 1 :=
    ((τ : ℂ →* ℂ).isOfFinOrder (stdLattice.isOfFinOrder_semichar
    (finiteImage ((N : E) • γ)))).norm_eq_one
  have hχ' := (stdLattice.isOfFinOrder_semichar (finiteImage ((N : E') • γ'))).norm_eq_one
  simp only [map_mul, map_pow, norm_mul, norm_pow, hχ, hχ', one_mul] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (pow_ne_zero 2 (mul_ne_zero ha hb))).mp h

/-- The geometric input at a conjugate fibre. Its signed chart must realize the
specified Weil polarization and finite level on the specified integral model. -/
structure UniformizingChart (η : L →+* ℂ) (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L))))
    (E : Type) [Field E] [CMType E] [WeilData E] extends SignedCharts η M E where
  surjective : Function.Surjective expMap
  kernel : ∀ z, expMap z = 0 → z ∈ realLattice E Unit

/-- Complex uniformization of one conjugate of the same integral abelian scheme.
The exponential is onto and has precisely the period lattice of its signed chart. -/
structure ArchUniformization (η : L →+* ℂ) (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))) where
  field : Type
  [fieldInst : Field field]
  [typeInst : CMType field]
  [weilInst : WeilData field]
  chart : UniformizingChart η M field

attribute [instance] ArchUniformization.fieldInst ArchUniformization.typeInst ArchUniformization.weilInst

/-- Rational division labels cover the algebraic conjugates of torsion points.
Only the algebraic point is transported through the field embedding. -/
theorem ArchUniformization.exists_label {η : L →+* ℂ} (U : ArchUniformization η M)
    (C : SignedCharts ι M E) (ρ : ℂ →+* ℂ) (he : ρ.comp ι = η) (γ : Unit → E) :
    ∃ δ : Unit → U.field, specMap ρ ≫ C.point (realImage γ) = U.chart.point (realImage δ) := by
  let f : Over.mk (complexBase η) ⟶ Over.mk (complexBase ι) :=
    Over.homMk (specMap ρ) (by rw [← he]; exact (Spec.map_comp _ _).symm)
  obtain ⟨z, hz⟩ := U.chart.surjective (f ≫ C.expMap (realImage γ))
  obtain ⟨N, hN, hper⟩ := exists_nat_pos_smul_mem_idealLattice γ
  have hNz : U.chart.expMap (N • z) = 0 := by
    rw [map_nsmul, hz, ← comp_nsmul, ← map_nsmul]
    have hr : N • realImage γ = realImage ((N : E) • γ) := by
      ext p
      simp [realImage_smul_apply, nsmul_eq_mul]
    rw [hr, C.period _ hper, comp_zero]
  obtain ⟨l, -, hl⟩ := mem_realLattice.mp (U.chart.kernel _ hNz)
  have hdiv : realImage ((N : U.field)⁻¹ • l) = z := by
    ext p
    have h := congrFun hl p
    simp [realImage_smul_apply, h, nsmul_eq_mul, Nat.cast_ne_zero.mpr hN]
  refine ⟨(N : U.field)⁻¹ • l, ?_⟩
  rw [hdiv]
  exact congrArg (fun g : Over.mk (complexBase η) ⟶ M.group ↦ g.left) hz.symm

/-- Scalar of an actual integral section in the normalized vacuum line of a signed chart. -/
def SignedCharts.vacuumCoefficient {η : L →+* ℂ} (C : SignedCharts η M E)
    (s : M.line.H0 (𝓞 L)) : ℂ :=
  ((stdSpace E Unit).isThetaFunction_iff.mp (C.isThetaFunction s.property.1)).choose

private theorem SignedCharts.sectionFunction_eq_coord {η : L →+* ℂ} (C : SignedCharts η M E)
    (b : Module.Basis Unit (𝓞 L) (M.line.H0 (𝓞 L))) (hS : M.line.IsSection S) :
    C.sectionFunction S = (η ((b.repr (integralSection hS) () : 𝓞 L) : L)) •
      C.sectionFunction (b ()).val := by
  let a := b.repr (integralSection hS) ()
  have hb : a • b () = integralSection hS := by simpa [a] using b.sum_repr (integralSection hS)
  ext z
  obtain ⟨i, hi⟩ := M.line.exists_landsIn (C.point z)
  have hc := congrArg (fun t : M.line.H0 (𝓞 L) ↦ t.val i (CommRingCat.of ℂ) (C.point z)) hb
  change (Spec.preimage (C.point z ≫ M.group.hom)).hom a * (b ()).val i _ (C.point z) = _ at hc
  rw [show C.point z ≫ M.group.hom = complexBase η from Over.w (C.expMap z)] at hc
  simp only [complexBase, specMap, Spec.preimage_map, CommRingCat.hom_ofHom, RingHom.comp_apply] at hc
  change C.sectionFunction S z = η (a : L) * C.sectionFunction (b ()).val z
  rw [C.sectionFunction_eq hS hi, C.sectionFunction_eq (b ()).property.1 hi,
    ← show η (a : L) * (b ()).val i _ (C.point z) = S i _ (C.point z) by
      simpa [integralSection, hi] using hc, mul_left_comm]

/-- Squared L² norm of the integral reference section in the normalized adelic
theta model, with probability Haar measure on the quotient by rational vectors. -/
def SignedCharts.quotientNormSq {η : L →+* ℂ} (C : SignedCharts η M E) (s : M.line.H0 (𝓞 L)) : ℝ :=
  let V := stdSpace E Unit
  let f := C.vacuumCoefficient s • V.vacElem
  (quotMean V.ratVectors (fun x : Unit → 𝔸 E ↦ f x * (starRingEnd ℂ) (f x))).re

/-- In the unit vacuum basis the square norm of the adelic section is exactly
the square absolute value of its unique vacuum coefficient. -/
theorem SignedCharts.quotientNormSq_eq {η : L →+* ℂ} (C : SignedCharts η M E) (s : M.line.H0 (𝓞 L)) :
    C.quotientNormSq s = ‖C.vacuumCoefficient s‖ ^ 2 := by
  let V := stdSpace E Unit
  let c := C.vacuumCoefficient s
  change (quotMean V.ratVectors fun x : Unit → 𝔸 E ↦
    (c • V.vacElem) x * (starRingEnd ℂ) ((c • V.vacElem) x)).re = ‖c‖ ^ 2
  rw [← V.dataInner_eq_quotMean]
  simp [map_smulₛₗ, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm, -Complex.ofReal_pow]

open MeasureTheory in
open scoped New.IsDualFamily in
private theorem quotientMean_of_surjective_mod_periods
    {A B : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    (Λ : AddSubgroup A) (Γ : AddSubgroup B) [CompactSpace (A ⧸ Λ)] [CompactSpace (B ⧸ Γ)]
    (φ : A →+ B) (hφ : Continuous φ) (hmap : Λ ≤ Γ.comap φ)
    (hs : ∀ b : B, ∃ a : A, b - φ a ∈ Γ) {F : B → ℂ} (hF : IsContPeriodic Γ F) :
    quotMean Λ (fun a ↦ F (φ a)) = quotMean Γ F := by
  let ψ := QuotientAddGroup.map Λ Γ φ hmap
  have hψ : Continuous ψ := (QuotientAddGroup.isQuotientMap_mk Λ).continuous_iff.mpr
    (QuotientAddGroup.continuous_mk.comp hφ)
  have hsurj : Function.Surjective ψ := by
    intro q
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨a, ha⟩ := hs b
    exact ⟨QuotientAddGroup.mk a, (QuotientAddGroup.eq_iff_sub_mem.mpr ha).symm⟩
  have hp : MeasurePreserving ψ (.addHaarMeasure ⊤) (.addHaarMeasure ⊤) :=
    ψ.measurePreserving hψ hsurj (by simp)
  have hread (q : A ⧸ Λ) : F (φ q.out) = F (ψ q).out := by
    rw [← hF.apply_out_mk (φ q.out)]
    congr 2
    change ψ (QuotientAddGroup.mk q.out) = ψ q
    rw [QuotientAddGroup.out_eq']
  change (∫ q : A ⧸ Λ, F (φ q.out) ∂.addHaarMeasure ⊤) = _
  simp_rw [hread]
  unfold quotMean
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hF.continuous_out.aestronglyMeasurable]

private theorem vacuum_norm_finite_period {E : Type} [Field E] [CMType E] [WeilData E]
    (V : Space E Unit 1) (u : Unit → 𝔸f E) (hu : u ∈ stdLattice E Unit) (x : Unit → 𝔸 E) :
    ‖V.vacElem (x + finVec u)‖ = ‖V.vacElem x‖ := by
  have h := congrArg (fun f : 𝒮 V ↦ ‖f x‖) (V.finHeisenbergOp_vacElem hu)
  simpa [Space.finHeisenbergOp, Space.rho_apply, Space.smul_apply, norm_mul,
    (stdLattice.isOfFinOrder_semichar u).norm_eq_one, Heisenberg.norm_eq_one] using h

/-- Haar mean of the squared cubist norm on the uniformizing torus. The local
representative is reweighted by the real Weil Gaussian in Fock coordinates. -/
def SignedCharts.torusNormSq {η : L →+* ℂ} (C : SignedCharts η M E) (s : M.line.H0 (𝓞 L)) : ℝ :=
  (quotMean (realLattice E Unit).toAddSubgroup (fun z ↦
    ((‖C.sectionFunction s.val z * Fock.realVac z‖ ^ 2 : ℝ) : ℂ))).re

/-- The square norm in the adelic model is the probability mean of the square
cubist norm of the signed section on the actual compact complex torus. -/
theorem SignedCharts.quotientNormSq_eq_torusMean
    {η : L →+* ℂ} (C : SignedCharts η M E) (s : M.line.H0 (𝓞 L)) :
    C.quotientNormSq s = C.torusNormSq s := by
  let V := stdSpace E Unit
  let c := C.vacuumCoefficient s
  let F (x : Unit → 𝔸 E) : ℂ := (‖(c • V.vacElem) x‖ ^ 2 : ℝ)
  let Γ : AddSubgroup (Unit → 𝔸 E) := {
    carrier := {r | ∀ x, ‖V.vacElem (x + r)‖ = ‖V.vacElem x‖}
    zero_mem' := by simp
    add_mem' := fun ha hb x ↦ by rw [← add_assoc, hb, ha]
    neg_mem' := fun {r} hr x ↦ by simpa using (hr (x + -r)).symm }
  have hF : IsContPeriodic Γ F := by
    refine ⟨by fun_prop (disch := assumption), fun r hr x ↦ ?_⟩
    change ∀ x, ‖V.vacElem (x + r)‖ = ‖V.vacElem x‖ at hr
    simp only [F, Space.smul_apply, norm_mul, add_comm r, hr]
  have hrat (γ : Unit → E) : V.vecAtPoint γ ∈ Γ := by
    intro x
    simpa only [add_comm x, norm_mul, Heisenberg.norm_eq_one, one_mul] using
      congrArg (‖·‖) (V.apply_vecAtPoint_add V.vacElem γ x)
  have hfin (u : Unit → 𝔸f E) (hu : u ∈ stdLattice E Unit) : finVec u ∈ Γ :=
    vacuum_norm_finite_period V u hu
  have hle : V.ratVectors ≤ Γ := by rintro _ ⟨γ, rfl⟩; exact hrat γ
  let qmap := QuotientAddGroup.map V.ratVectors Γ (AddMonoidHom.id _) hle
  have hqmap : Continuous qmap := (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
    QuotientAddGroup.continuous_mk
  have hsurj : Function.Surjective qmap := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨QuotientAddGroup.mk x, rfl⟩
  let : CompactSpace ((Unit → 𝔸 E) ⧸ Γ) :=
    ⟨hsurj.range_eq ▸ isCompact_range hqmap⟩
  let A := adelicSum E (1 : Unit → ℤˣ)
  have hsplit (z : InfinitePlace E × Unit → ℂ) (y : Unit → 𝔸f E) :
      A.equiv (z, y) = realVec z + finVec y := by
    rw [show (z, y) = (z, 0) + (0, y) by simp, map_add, adelicSum_real_eq_realVec]
    congr 1
    change (adelicSum E (1 : Unit → ℤˣ)).equiv (0, y) = finVec y
    aesop (add simp adelicSum)
  have hγ (γ : Unit → E) : realVec (realImage γ) + finVec (finiteImage γ) ∈ Γ := by
    rw [← hsplit, ← vecAtPoint_eq_adelicSum γ V]
    exact hrat γ
  have hmap : (realLattice E Unit).toAddSubgroup ≤ Γ.comap realVec := by
    intro z hz
    obtain ⟨γ, h, rfl⟩ := mem_realLattice.mp hz
    exact (Γ.add_mem_cancel_right (hfin _ (mem_idealLattice.mp h))).mp (hγ γ)
  have hs (x : Unit → 𝔸 E) : ∃ z, x - realVec z ∈ Γ := by
    obtain ⟨⟨z, y⟩, rfl⟩ := A.equiv.surjective x
    obtain ⟨γ, h, -⟩ := exists_finiteImage_approx V.vacElem_mem_finitePart y
    refine ⟨z - realImage γ, ?_⟩
    rw [hsplit, map_sub]
    have hdiff : finVec (finiteImage γ - y) = finVec (finiteImage γ) - finVec y := by
      ext i <;> simp [finVec, mul_sub]
    have h := Γ.sub_mem (hγ γ) (hfin _ h)
    rw [hdiff] at h
    convert h using 1
    abel
  have hmean := quotientMean_of_surjective_mod_periods (realLattice E Unit).toAddSubgroup Γ
    realVec continuous_realVec hmap hs hF
  have hr := quotMean_comp V.ratVectors (AddMonoidHom.id _) hF hle Function.surjective_id continuous_id
  have hc : c • V.entireTheta V.vacElem = C.sectionFunction s.val :=
    (V.isThetaFunction_iff.mp (C.isThetaFunction s.property.1)).choose_spec
  have htheta : V.entireTheta (c • V.vacElem) = C.sectionFunction s.val := by
    rw [← entireThetaHom_apply, map_smul, entireThetaHom_apply, hc]
  have hz (z : InfinitePlace E × Unit → ℂ) :
      (c • V.vacElem) (realVec z) = C.sectionFunction s.val z * Fock.realVac z := by
    have ht := congrFun htheta z
    exact (div_eq_iff (by simp [Fock.realVac])).mp ht
  have hadd : C.quotientNormSq s = (quotMean V.ratVectors F).re := by
    apply congrArg Complex.re
    apply congrArg (quotMean V.ratVectors)
    funext x
    exact (Complex.mul_conj _).trans (congrArg (fun r : ℝ ↦ (r : ℂ)) (Complex.normSq_eq_norm_sq _))
  rw [hadd, show quotMean V.ratVectors F = quotMean Γ F from hr, ← hmean]
  simp only [SignedCharts.torusNormSq, F, hz]

/-- The archimedean metric in an integral frame is determined by its analytic
vacuum coefficient at one representative of each infinite place. -/
def vacuumMetric (b : Module.Basis Unit (𝓞 L) (M.line.H0 (𝓞 L)))
    (U : ∀ w : InfinitePlace L, ArchUniformization w.embedding M) : SectionLineMetric M :=
  ⟨b, fun w ↦ Real.log (Real.sqrt ((U w).chart.torusNormSq (b ())))⟩

private theorem norm_le_exp_log (x : ℝ) (hx : 0 ≤ x) : x ≤ Real.exp (Real.log x) := by
  rcases hx.eq_or_lt with rfl | h
  · exact (Real.exp_pos _).le
  · exact (Real.exp_log h).ge

/-- Gaussian bound for all rational division labels at a representative place,
in the metric of the same integral section. -/
theorem norm_ratShift_le_vacuumMetric
    (b : Module.Basis Unit (𝓞 L) (M.line.H0 (𝓞 L)))
    (U : ∀ w : InfinitePlace L, ArchUniformization w.embedding M)
    (hS : M.line.IsSection S) (w : InfinitePlace L)
    {rate : ℝ} (hr : 0 < rate) (hw : ∀ v : InfinitePlace (U w).field,
      rate ≤ Real.pi * (New.Φ v (WeilData.j : (U w).field)).im) (δ : Unit → (U w).field) :
    ‖ratShift δ ((U w).chart.sectionFunction S) 0‖ ≤
      Real.exp ((vacuumMetric b U).logNorm hS w + ((Core.numInfPlaces (U w).field : ℝ) + 1 / 2) *
        Real.log (1 / (1 - Real.exp (-rate / 4)))) := by
  let V := stdSpace (U w).field Unit
  let a := w.embedding ((b.repr (integralSection hS) () : 𝓞 L) : L)
  let c := (U w).chart.vacuumCoefficient (b ())
  have hbase : c • V.entireTheta V.vacElem = (U w).chart.sectionFunction (b ()).val :=
    ((stdSpace (U w).field Unit).isThetaFunction_iff.mp ((U w).chart.isThetaFunction (b ()).property.1)).choose_spec
  have htheta : V.entireTheta ((a * c) • V.vacElem) = (U w).chart.sectionFunction S := by
    rw [← entireThetaHom_apply, map_smul, entireThetaHom_apply, ← smul_smul, hbase]
    exact ((U w).chart.sectionFunction_eq_coord b hS).symm
  obtain ⟨y, hy⟩ := (V.range_apply_finVec_eq_range_ratShift_entireTheta
    (V.finitePart.smul_mem (a * c) V.vacElem_mem_finitePart)).symm.subset ⟨δ, rfl⟩
  change ((a * c) • V.vacElem) (finVec y) = ratShift δ (V.entireTheta _) 0 at hy
  rw [htheta, V.smul_apply] at hy
  rw [← hy]
  apply norm_smul_vacElem_le_of_gaussianRate _ hr hw
  change ‖a * c‖ ≤ Real.exp (Real.log (w _) + Real.log (Real.sqrt _))
  rw [← SignedCharts.quotientNormSq_eq_torusMean, SignedCharts.quotientNormSq_eq, Real.sqrt_sq (norm_nonneg _)]
  rw [norm_mul, Real.exp_add, ← w.norm_embedding_eq]
  exact mul_le_mul (norm_le_exp_log ‖a‖ (norm_nonneg _)) (norm_le_exp_log ‖c‖ (norm_nonneg _))
    (norm_nonneg _) (Real.exp_pos _).le

/-- One complex uniformization per infinite place controls every field conjugate.
The two embeddings at a complex place give the same absolute value. -/
theorem norm_conjugate_ratShift_le_vacuumMetric
    (C : SignedCharts ι M E) (b : Module.Basis Unit (𝓞 L) (M.line.H0 (𝓞 L)))
    (U : ∀ w : InfinitePlace L, ArchUniformization w.embedding M)
    (hS : M.line.IsSection S) {rate : ℝ} (hr : 0 < rate)
    (hw : ∀ w (v : InfinitePlace (U w).field),
      rate ≤ Real.pi * (New.Φ v (WeilData.j : (U w).field)).im)
    (hd : ∀ w, Core.numInfPlaces (U w).field = Core.numInfPlaces E)
    (τ : ℂ ≃+* ℂ) (γ : Unit → E) :
    ‖τ (ratShift γ (C.sectionFunction S) 0)‖ ≤
      Real.exp ((vacuumMetric b U).logNorm hS (InfinitePlace.mk (τ.toRingHom.comp ι)) +
        ((Core.numInfPlaces E : ℝ) + 1 / 2) * Real.log (1 / (1 - Real.exp (-rate / 4)))) := by
  let w := InfinitePlace.mk (τ.toRingHom.comp ι)
  have atPlace (ρ : ℂ →+* ℂ) (he : ρ.comp ι = w.embedding) :
      ‖ρ (ratShift γ (C.sectionFunction S) 0)‖ ≤ Real.exp ((vacuumMetric b U).logNorm hS w +
        ((Core.numInfPlaces E : ℝ) + 1 / 2) * Real.log (1 / (1 - Real.exp (-rate / 4)))) := by
    obtain ⟨δ, hδ⟩ := (U w).exists_label C ρ he γ
    rw [(C.torsionCharts hS).norm_map_ratShift_eq ρ he ((U w).chart.torsionCharts hS) hS γ δ hδ, ← hd w]
    exact norm_ratShift_le_vacuumMetric b U hS w hr (hw w) δ
  rcases InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding w) with h | h
  · exact atPlace τ.toRingHom h.symm
  · have he : ((starRingEnd ℂ).comp τ.toRingHom).comp ι = w.embedding := by
      ext x
      have hx := RingHom.congr_fun h x
      change star (w.embedding x) = τ (ι x) at hx
      change star (τ (ι x)) = w.embedding x
      rw [← hx, star_star]
    exact (Complex.norm_conj (τ (ratShift γ (C.sectionFunction S) 0))).ge.trans
      (atPlace ((starRingEnd ℂ).comp τ.toRingHom) he)

section ActualClass

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}

/-- The reciprocity pair on the bottom CM field, in the normalization of the
base-field form of the main theorem of complex multiplication. -/
structure BottomCMTransport (P : Parameters k) (σ : ℂ ≃+* ℂ) where
  polarizer : P.Fˣ
  idele : (𝔸f P.F)ˣ
  norm_eq : idele.val * star idele.val =
    finAdeleIncl ℚ P.F (IntrinsicWeil.cyclotomicUnit σ).val.val * algebraMap P.F (𝔸f P.F) polarizer.val
  positive : ∀ φ : P.F →+* ℂ, 0 < (φ P.rF).im → 0 < (σ (φ (polarizer.val⁻¹ * P.j₀))).im

/-- Unconditional existence of `BottomCMTransport P σ` for every totally real `k`, `P : Parameters k`,
and `σ : ℂ ≃+* ℂ`, via `ERH.PhysicalTransport.exists_actualClass_base_reciprocity_of_cyclotomic`. -/
def BottomCMTransport.canonical (P : Parameters k) (σ : ℂ ≃+* ℂ) : BottomCMTransport P σ :=
  let h := ERH.PhysicalTransport.exists_actualClass_base_reciprocity_of_cyclotomic P σ
    (IntrinsicWeil.cyclotomicUnit σ) (IntrinsicWeil.map_ψf_eq_cyclotomicUnit σ P.F)
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2⟩

instance (P : Parameters k) (σ : ℂ ≃+* ℂ) : Nonempty (BottomCMTransport P σ) :=
  ⟨BottomCMTransport.canonical P σ⟩

/-- The chosen conjugate polarization and finite level for the analytic charts.
Both come from a single integral rescaling of the bottom reciprocity pair. -/
def BottomCMTransport.presentation {σ : ℂ ≃+* ℂ} (B : BottomCMTransport P σ) (n : ℕ) :
    let pe := (CMType.conjBy (E := P.E n) σ).toPlaceEmbedding
    let E' := WithPlaceEmbedding (P.E n) pe
    {W : WeilData E' // (∃ (b : P.Fˣ) (d : 𝓞 P.F),
      (d : P.F) = B.polarizer.val * b.val * star b.val ∧ (4 : 𝓞 P.F) ∣ d - 1 ∧
      @WeilData.j E' _ _ W = (algebraMap P.F (P.E n) (d : P.F))⁻¹ * algebraMap P.F (P.E n) P.j₀ ∧
      @WeilData.α E' _ _ W = (principalIdele (Units.map (algebraMap P.F (P.E n)).toMonoidHom b) *
        Units.map (finAdeleIncl P.F (P.E n)).toMonoidHom B.idele) * P.α n) ∧
      ∀ v, uniformGaussianRate P ≤ Real.pi * (pe.Φ v (@WeilData.j E' _ _ W)).im} := by
  apply Classical.choice
  let pe := (CMType.conjBy (E := P.E n) σ).toPlaceEmbedding
  obtain ⟨b, d, W, hd, -, hmod, -, hj, hα, -, -, -, hr⟩ :=
    IntrinsicWeil.exists_explicit_stageUniform_actualClass_weilData_conjBy_of_baseField P n σ
      pe.Φ pe.mk_Φ (placeEquivOfRingEquiv (P.E n) σ) (CMType.conjBy_Phi σ) B.norm_eq B.positive
  exact ⟨⟨W, ⟨b, d, hd, hmod, hj, hα⟩, hr⟩⟩

/-- A lift to the complex field of a representative embedding of the coefficient field. -/
def liftToEmbedding [NumberField L] (ι η : L →+* ℂ) : ℂ ≃+* ℂ :=
  (New.exists_ringEquiv_extend rfl ι η ι.injective η.injective).choose

theorem liftToEmbedding_comp [NumberField L] (ι η : L →+* ℂ) :
    (liftToEmbedding ι η).toRingHom.comp ι = η :=
  RingHom.ext (New.exists_ringEquiv_extend rfl ι η ι.injective η.injective).choose_spec

/-- Identification of the signed chart with a uniformization of the algebraic
complex fibre (Shimura–Taniyama, Lang, Complex Multiplication, Ch. I §4).
Its equality of period lattices uses the specified finite Weil level. -/
structure GeometricFibreChart (η : L →+* ℂ) (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L))))
    (E : Type) [Field E] [CMType E] [WeilData E] where
  uniformization : Uniformisation ((Over.pullback (complexBase η)).obj M.group) (InfinitePlace E × Unit → ℂ)
  lattice_eq : uniformization.lattice = realLattice E Unit
  chart : SignedCharts η M E
  exp_eq : chart.expMap = (complexPointEquiv (Variety.isGroupBaseChange_counit (complexBase η)
    (A := M.group))).toAddMonoidHom.comp uniformization.expMap

/-- Surjectivity and detection of periods follow from the uniformization of
the scheme fibre and the additive equivalence with points over the embedding. -/
def GeometricFibreChart.toUniformizingChart {η : L →+* ℂ} (F : GeometricFibreChart η M E) :
    UniformizingChart η M E where
  toSignedCharts := F.chart
  surjective := by
    rw [F.exp_eq]
    exact (complexPointEquiv _).surjective.comp F.uniformization.surjective
  kernel z hz := by
    rw [F.exp_eq, AddMonoidHom.comp_apply] at hz
    have hzero : F.uniformization.expMap z = 0 :=
      (map_eq_zero_iff _ (complexPointEquiv _).injective).mp hz
    exact F.lattice_eq ▸ (F.uniformization.eq_zero_iff z).mpr hzero

/-- A presentation of the geometric fibre in the normalized actual transport class. -/
abbrev ActualClassChart [NumberField L] (P : Parameters k) (n : ℕ) (ι η : L →+* ℂ)
    (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L))))
    (B : BottomCMTransport P (liftToEmbedding ι η)) :=
  let E' := WithPlaceEmbedding (P.E n) (CMType.conjBy (E := P.E n) (liftToEmbedding ι η)).toPlaceEmbedding
  letI : WeilData E' := (B.presentation n).val
  GeometricFibreChart η M E'

/-- The furnished fibre has the stage dimension by construction. Its rate follows
from the norm and positivity of the bottom reciprocity pair. -/
def actualClassUniformization [NumberField L] {n : ℕ} {ι η : L →+* ℂ}
    {B : BottomCMTransport P (liftToEmbedding ι η)} (C : ActualClassChart P n ι η M B) :
    ArchUniformization η M where
  field := WithPlaceEmbedding (P.E n) (CMType.conjBy (E := P.E n) (liftToEmbedding ι η)).toPlaceEmbedding
  weilInst := (B.presentation n).val
  chart := by
    letI := (B.presentation n).val
    exact C.toUniformizingChart

theorem actualClassUniformization_rate [NumberField L] {n : ℕ} {ι η : L →+* ℂ}
    {B : BottomCMTransport P (liftToEmbedding ι η)} (C : ActualClassChart P n ι η M B)
    (v : InfinitePlace (actualClassUniformization C).field) :
    uniformGaussianRate P ≤ Real.pi * (New.Φ v (WeilData.j : (actualClassUniformization C).field)).im :=
  (B.presentation n).property.2 v

/-- Every algebraic conjugate has the Gaussian bound in the physical metric
constructed from the actual-class fibres of the same integral section. -/
theorem norm_conjugate_ratShift_le_actualClassMetric [NumberField L] {n : ℕ} {ι : L →+* ℂ}
    (C : SignedCharts ι M (P.E n)) (b : Module.Basis Unit (𝓞 L) (M.line.H0 (𝓞 L)))
    (hS : M.line.IsSection S) {B : ∀ σ, BottomCMTransport P σ}
    (fibres : ∀ w : InfinitePlace L, ActualClassChart P n ι w.embedding M (B _))
    (τ : ℂ ≃+* ℂ) (γ : Unit → P.E n) :
    ‖τ (ratShift γ (C.sectionFunction S) 0)‖ ≤
      Real.exp ((vacuumMetric b (fun w ↦ actualClassUniformization (fibres w))).logNorm hS
        (InfinitePlace.mk (τ.toRingHom.comp ι)) + ((Core.numInfPlaces (P.E n) : ℝ) + 1 / 2) *
          Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4)))) :=
  norm_conjugate_ratShift_le_vacuumMetric C b _ hS (uniformGaussianRate_pos P)
    (fun w ↦ actualClassUniformization_rate (fibres w)) (fun _ ↦ rfl) τ γ

end ActualClass

private theorem SignedCharts.integralSection_expansion {η : L →+* ℂ} (C : SignedCharts η M E)
    (hS : M.line.IsSection S) :
    C.vacuumCoefficient (integralSection hS) • (stdSpace E Unit).entireTheta (stdSpace E Unit).vacElem =
      C.sectionFunction S := by
  have hc := ((stdSpace E Unit).isThetaFunction_iff.mp
    (C.isThetaFunction (integralSection hS).property.1)).choose_spec
  apply hc.trans
  funext z
  obtain ⟨i, hi⟩ := M.line.exists_landsIn (C.point z)
  rw [C.sectionFunction_eq (integralSection hS).property.1 hi, C.sectionFunction_eq hS hi]
  simp [integralSection, hi]

/-- In the rank-one integral pushforward the scalar of the signed section transports
with the algebraic coordinate of that section in any integral basis. -/
theorem SignedCharts.vacuumCoefficient_eq_coord {η : L →+* ℂ} (C : SignedCharts η M E)
    (b : Module.Basis Unit (𝓞 L) (M.line.H0 (𝓞 L))) (hS : M.line.IsSection S) :
    C.vacuumCoefficient (integralSection hS) =
      η ((b.repr (integralSection hS) () : 𝓞 L) : L) * C.vacuumCoefficient (b ()) := by
  let V := stdSpace E Unit
  have coeff (s : M.line.H0 (𝓞 L)) :
      C.vacuumCoefficient s • V.entireTheta V.vacElem = C.sectionFunction s.val :=
    (V.isThetaFunction_iff.mp (C.isThetaFunction s.property.1)).choose_spec
  apply smul_left_injective ℂ V.entireTheta_vacElem_ne_zero
  dsimp only
  rw [mul_smul, C.integralSection_expansion hS, coeff]
  exact C.sectionFunction_eq_coord b hS

/-- A nonzero torsion reading of the source detects a positive square norm of
the same section on every uniformly parametrized conjugate fibre. -/
theorem ArchUniformization.torusNormSq_pos_of_reading {η : L →+* ℂ} (U : ArchUniformization η M)
    (C : SignedCharts ι M E) (ρ : ℂ →+* ℂ) (he : ρ.comp ι = η)
    (hS : M.line.IsSection S) {γ : Unit → E} (hγ : ratShift γ (C.sectionFunction S) 0 ≠ 0) :
    0 < U.chart.torusNormSq (integralSection hS) := by
  rw [← SignedCharts.quotientNormSq_eq_torusMean, SignedCharts.quotientNormSq_eq]
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  intro hc
  obtain ⟨δ, hδ⟩ := U.exists_label C ρ he γ
  have hconj := (C.torsionCharts hS).norm_map_ratShift_eq ρ he (U.chart.torsionCharts hS) hS γ δ hδ
  let V := stdSpace U.field Unit
  have hzero : U.chart.vacuumCoefficient (integralSection hS) • V.entireTheta V.vacElem =
      U.chart.sectionFunction S :=
    U.chart.integralSection_expansion hS
  rw [hc, zero_smul] at hzero
  rw [← hzero, map_zero, Pi.zero_apply, norm_zero, norm_eq_zero, map_eq_zero] at hconj
  exact hγ hconj

/-- On a section with a nonzero torsion reading, the placewise log norm of the
metrized integral line equals the logarithm of the physical torus L² norm. -/
theorem vacuumMetric_logNorm_eq_log_torusNorm [NumberField L]
    (C : SignedCharts ι M E) (b : Module.Basis Unit (𝓞 L) (M.line.H0 (𝓞 L)))
    (U : ∀ w : InfinitePlace L, ArchUniformization w.embedding M)
    (hS : M.line.IsSection S) {γ : Unit → E} (hγ : ratShift γ (C.sectionFunction S) 0 ≠ 0)
    (w : InfinitePlace L) :
    (vacuumMetric b U).logNorm hS w =
      Real.log (Real.sqrt ((U w).chart.torusNormSq (integralSection hS))) := by
  have hp := (U w).torusNormSq_pos_of_reading C (liftToEmbedding ι w.embedding).toRingHom
    (liftToEmbedding_comp ι w.embedding) hS hγ
  rw [← SignedCharts.quotientNormSq_eq_torusMean, SignedCharts.quotientNormSq_eq,
    (U w).chart.vacuumCoefficient_eq_coord b hS, norm_mul] at hp
  change Real.log (w _) + Real.log (Real.sqrt ((U w).chart.torusNormSq (b ()))) = _
  simp only [← SignedCharts.quotientNormSq_eq_torusMean, SignedCharts.quotientNormSq_eq,
    Real.sqrt_sq (norm_nonneg _)]
  rw [(U w).chart.vacuumCoefficient_eq_coord b hS, norm_mul, ← w.norm_embedding_eq]
  have hprod := sq_pos_iff.mp hp
  exact (Real.log_mul (left_ne_zero_of_mul hprod) (right_ne_zero_of_mul hprod)).symm

open scoped nonZeroDivisors

/-- The exact weighted mean of the physical section height on a single stage.
The dimension factor is the degree over the bottom CM field. -/
theorem torusHeight_mean_eq_of_averagedColmez
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] (P : Parameters k) (n : ℕ)
    [NumberField L] (ι : L →ₐ[ℚ] ℂ) (C : SignedCharts ι.toRingHom M (P.E n))
    (hS : M.line.IsSection S) (b : Module.Basis Unit (𝓞 L) (M.line.H0 (𝓞 L)))
    (U : ∀ w : InfinitePlace L, ArchUniformization w.embedding M)
    {γ : Unit → P.E n} (hγ : ratShift γ (C.sectionFunction S) 0 ≠ 0)
    (survives : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], M.NonzeroOnSpecialFibre ι.toRingHom S p)
    (J : FractionalIdeal (𝓞 P.F)⁰ P.F) (hJ : J ≠ 0) (H : P.BottomCMType → SerreTensorHeight P.F)
    (hAvg : YuanZhangAveraged P (fun Φ ↦
      (H Φ).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F))))
    (bost : (vacuumMetric b U).normalizedDegree =
      -((H P.vacuumBottomCMType).height (ModuleCat.of (𝓞 P.F) (halfIdealModule P n)) / 2 +
        (Core.numInfPlaces (P.E n) : ℝ) / 4 * Real.log (2 * Real.pi))) :
    (∑ w : InfinitePlace L, (w.mult : ℝ) *
      Real.log (Real.sqrt ((U w).chart.torusNormSq (integralSection hS)))) / Module.finrank ℚ L =
      (Module.finrank P.F (P.E n) : ℝ) * bottomColmezHeight P / 2 +
        (Core.numInfPlaces (P.E n) : ℝ) / 4 * Real.log (2 * Real.pi) := by
  simp_rw [← vacuumMetric_logNorm_eq_log_torusNorm C b U hS hγ]
  rw [(vacuumMetric b U).mean_logNorm_eq_neg_degree ι hS survives, bost, neg_neg,
    inducedHeight_eq_finrank_mul_colmez P n hAvg (fun _ ↦ P.vacuumBottomCMType)
      (halfIdeal_stableHeightProduct P n J hJ (H P.vacuumBottomCMType))]

/-- The height field of the cubical vacuum endpoint on the specified integral section.
The arithmetic inputs are the averaged Colmez identity and Bost's degree formula
(Pazuki, Theorem 3.4(v)) for the metric of this principal pushforward, with probability
Haar measure. The metric integrates the squared norm of the Gaussian-weighted signed section on its torus.
At each place the signed uniformization must present that very complex fibre. -/
theorem exists_cubicalHeight_of_averagedColmez
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] (P : Parameters k)
    (L : ℕ → Type) [∀ n, Field (L n)] [∀ n, NumberField (L n)]
    (ι : ∀ n, L n →ₐ[ℚ] ℂ) (model : ∀ n, CubicalFibreModel (Spec (CommRingCat.of (𝓞 (L n)))))
    (S : ∀ n, (model n).chart → PointFn (model n).X) (hS : ∀ n, (model n).line.IsSection (S n))
    (chart : ∀ n, SignedCharts (ι n).toRingHom (model n) (P.E n))
    (theta : ∀ (n q : ℕ) [Fact q.Prime] [PadicPlace q],
      Nonempty (((chart n).torsionCharts (hS n)).ReducedThetaStructure q (if q = 2 then 3 else 2)))
    (par : ∀ n, (model n).line.picClass.ParallelogramLaw)
    (primitive : ∀ (n q : ℕ) [Fact q.Prime] [PadicPlace q],
      reducedPowerSection (σ := (ι n).toRingHom) (p := q) (N := 1) (hS n) ≠ 0)
    (b : ∀ n, Module.Basis Unit (𝓞 (L n)) ((model n).line.H0 (𝓞 (L n))))
    (B : ∀ σ, BottomCMTransport P σ)
    (fibres : ∀ n (w : InfinitePlace (L n)),
      ActualClassChart P n (ι n).toRingHom w.embedding (model n) (B _))
    (J : FractionalIdeal (𝓞 P.F)⁰ P.F) (hJ : J ≠ 0)
    (H : P.BottomCMType → SerreTensorHeight P.F)
    (hAvg : YuanZhangAveraged P (fun Φ ↦
      (H Φ).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F))))
    (bost : ∀ n, (vacuumMetric (b n) (fun w ↦ actualClassUniformization (fibres n w))).normalizedDegree =
      -((H P.vacuumBottomCMType).height (ModuleCat.of (𝓞 P.F) (halfIdealModule P n)) / 2 +
        (Core.numInfPlaces (P.E n) : ℝ) / 4 * Real.log (2 * Real.pi))) :
    ∃ (C : ℝ) (height : ∀ n, InfinitePlace (L n) → ℝ),
      (∀ n, (∑ w : InfinitePlace (L n), (w.mult : ℝ) * height n w) / Module.finrank ℚ (L n) ≤
        C * (P.q₁ n : ℝ) ^ 2 / 2 + (Core.numInfPlaces (P.E n) : ℝ) / 4 * Real.log (2 * Real.pi)) ∧
      (∀ n (τ : ℂ ≃+* ℂ) (γ : Unit → P.E n), ‖τ (ratShift γ ((chart n).sectionFunction (S n)) 0)‖ ≤
        Real.exp (height n (InfinitePlace.mk (τ.toRingHom.comp (ι n).toRingHom)) +
          ((Core.numInfPlaces (P.E n) : ℝ) + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4))))) := by
  let U n (w : InfinitePlace (L n)) := actualClassUniformization (fibres n w)
  let m n := vacuumMetric (b n) (U n)
  have action (n q : ℕ) [Fact q.Prime] [PadicPlace q] :=
    (theta n q).some.ofNonzeroReduction (hS n) (par n) (by split <;> decide) (primitive n q)
  have reading (n : ℕ) : ∃ γ : Unit → P.E n, ratShift γ ((chart n).sectionFunction (S n)) 0 ≠ 0 := by
    let : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
    let : PadicPlace 2 := ⟨complexToCp (New.exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl
      (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl 2)) (algebraMap ℚ ℂ).injective
      (algebraMap ℚ (PadicAlgCl 2)).injective).choose⟩
    obtain ⟨γ, -, hγ⟩ := (action n 2).exists_unit_ratShift (by decide) (hS n)
    change ‖ιₚ (ratShift γ ((chart n).sectionFunction (S n)) 0)‖ = 1 at hγ
    refine ⟨γ, fun hz ↦ zero_ne_one (α := ℝ) ?_⟩
    simpa only [hz, map_zero, norm_zero] using hγ
  let height n (w : InfinitePlace (L n)) :=
    Real.log (Real.sqrt ((U n w).chart.torusNormSq (integralSection (hS n))))
  have physical (n : ℕ) (w : InfinitePlace (L n)) : (m n).logNorm (hS n) w = height n w :=
    vacuumMetric_logNorm_eq_log_torusNorm (chart n) (b n) (U n) (hS n) (reading n).choose_spec w
  refine ⟨max (bottomColmezHeight P) 0, height, ?_, ?_⟩
  · apply cubicalVacuumMean_of_yuanZhang P hAvg L _ _ (fun _ _ ↦ P.vacuumBottomCMType)
      (fun n ↦ halfIdeal_stableHeightProduct P n J hJ (H P.vacuumBottomCMType))
    intro n
    rw [inducedHeight_eq_finrank_mul_colmez P n hAvg (fun _ ↦ P.vacuumBottomCMType)
      (halfIdeal_stableHeightProduct P n J hJ (H P.vacuumBottomCMType))]
    exact (torusHeight_mean_eq_of_averagedColmez P n (ι n) (chart n) (hS n) (b n) (U n)
      (reading n).choose_spec (fun p _ _ ↦ ((chart n).torsionCharts (hS n)).nonzeroOnSpecialFibre
        (hS n) (action n p) (by split <;> decide)) J hJ H hAvg (bost n)).le
  · intro n τ γ
    rw [← physical]
    exact norm_conjugate_ratShift_le_actualClassMetric (chart n) (b n) (hS n) (fibres n) τ γ

end ERH.VacuumDescent.CubicalFibreModel
