import New.Derivatives.Vacuum.ConjugateJetReduction
import New.Derivatives.Vacuum.MarkedLieCoordinates
import New.Derivatives.Vacuum.MarkedTraceOneJets
import New.Derivatives.Vacuum.MarkedUnitCalibration
import New.Derivatives.Vacuum.MarkedGeometricDescent
import New.Derivatives.Vacuum.MarkedDivisionPhase
import New.Derivatives.Vacuum.TranslatedCubicalGerm

/-! # The finite-part vacuum from the marked cubical section

The calibrated action on the group determines the translated line phases and
the integral semicharacter. The trace-one Picard frame determines the full
origin basis from the first-order tangent comparison on the marked charts.
The resulting comparison includes translates through zeros of the section.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry NumberField New New.Space Filter Topology
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel

variable {L E E' : Type} [Field L] [NumberField L] [Field E] [CMType E] [WeilData E]
  [Field E'] [CMType E'] [WeilData E'] {ι : L →+* ℂ}
  {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))}

/-- The per-place scaled ray used by the rank-one vacuum jets. -/
def jetRay {I : Type} (a : I → ℂ) (n : I × Unit → ℕ) (z : ℂ) : I × Unit → ℂ :=
  fun p ↦ a p.1 * (z * (n p : ℂ))

private theorem jetRay_analytic {I : Type} [Fintype I] (a : I → ℂ) (n : I × Unit → ℕ) :
    AnalyticAt ℂ (jetRay a n) 0 := by
  let d : I × Unit → ℂ := fun p ↦ a p.1 * n p
  have he : jetRay a n = fun z : ℂ ↦ z • d := by ext z p; dsimp [jetRay, d]; ring
  rw [he]
  exact analyticAt_id.smul analyticAt_const

private theorem jetRay_zero {I : Type} (a : I → ℂ) (n : I × Unit → ℕ) : jetRay a n 0 = 0 := by
  ext p
  simp [jetRay]

private theorem jetRay_double {I : Type} (a : I → ℂ) (n : I × Unit → ℕ) (z : ℂ) :
    jetRay a n (2 * z) = 2 • jetRay a n z := by
  ext p
  simp only [jetRay, two_nsmul, Pi.add_apply]
  ring

/-- Test the tangent modulo `X²` and a single quadratic basis coefficient on each
natural tangent direction in one occupied chart. -/
def SignedCharts.ConjugateOriginRays (C : SignedCharts ι M E) (τ : ℂ ≃+* ℂ)
    (C' : SignedCharts (τ.toRingHom.comp ι) M E')
    (e : InfinitePlace E ≃ InfinitePlace E') (s : InfinitePlace E → ℂ) (s' : InfinitePlace E' → ℂ) : Prop :=
  ∃ k, LandsIn (C.point 0) (M.line.opens k) ∧ ∀ n : InfinitePlace E × Unit → ℕ,
    let w := jetRay s n
    let v := jetRay s' (fun q ↦ n (e.symm q.1, q.2))
    (∀ t u, IsTaylorArc (fun z ↦ C.point (w z)) t → IsTaylorArc (fun z ↦ C'.point (v z)) u →
      specMap (FormalRay.trunc 2) ≫ specMap (PowerSeries.map τ.toRingHom) ≫ t = specMap (FormalRay.trunc 2) ≫ u) ∧
      τ (PowerSeries.coeff 2 (C.basisTaylor k w)) = PowerSeries.coeff 2 (C'.basisTaylor k v)

/-- The geometric conjugate represents the required target adelic label modulo
its standard lattice, with precisely the scalar by which this period acts. -/
def SignedCharts.MatchesDivisionPhases (C : SignedCharts ι M E) (τ : ℂ ≃+* ℂ)
    (C' : SignedCharts (τ.toRingHom.comp ι) M E') (β : 𝔸f E →+ 𝔸f E') : Prop :=
  ∀ γ : Unit → E, ∃ δ : Unit → E',
    let u := β ∘ finiteImage γ - finiteImage δ
    u ∈ stdLattice E' Unit ∧
    specMap τ.toRingHom ≫ C.point (realImage (-γ)) = C'.point (realImage (-δ)) ∧
    SignedCharts.translatedLinePhase τ C C' (-γ) (-δ) =
      (stdLattice.selfDualAddChar E' (stdLattice.half * star u ⬝ᵥ finiteImage δ) : ℂ)⁻¹ *
        (stdLattice.semichar u)⁻¹

section CalibratedDivision

open New.Variety

variable {pe : PlaceEmbedding E} [W : WeilData (WithPlaceEmbedding E pe)]

/-- Conjugation carries rational division points to the prescribed normalized
finite classes. This condition involves only the group, with no line readings. -/
def SignedCharts.MatchesDivisionCentres (C : SignedCharts ι M E) (σ : ℂ ≃+* ℂ)
    (D : SignedCharts (σ.toRingHom.comp ι) M (WithPlaceEmbedding E pe)) : Prop :=
  ∀ (γ : Unit → E) (δ : Unit → WithPlaceEmbedding E pe),
    finiteImage (E := E) γ - (show Unit → 𝔸f E from finiteImage (E := WithPlaceEmbedding E pe) δ) ∈
      stdLattice E Unit →
    specMap σ.toRingHom ≫ C.point (realImage (E := E) γ) =
      D.point (realImage (E := WithPlaceEmbedding E pe) δ)

omit [NumberField L] in
/-- The CM action on full torsion in the ratio of the two physical Weil frames
matches the division centres at the normalized labels. -/
theorem matchesDivisionCentres_of_frame (σ : ℂ ≃+* ℂ)
    (C : GeometricFibreChart ι M E)
    (D : GeometricFibreChart (σ.toRingHom.comp ι) M (WithPlaceEmbedding E pe))
    (f : (𝔸f E)ˣ)
    (hf : ∀ y : Unit → 𝔸f E, specMap σ.toRingHom ≫ (markedTorsionPoint C.uniformization C.lattice_eq
      (torsionClass ((WeilData.α (E := E)).inv • y))).left =
      (markedTorsionPoint D.uniformization D.lattice_eq
        (torsionClass ((show 𝔸f E from W.α.inv) • (f.val • y)))).left)
    (hframe : f = (show (𝔸f E)ˣ from W.α) * (WeilData.α (E := E))⁻¹) :
    C.chart.MatchesDivisionCentres σ D.chart := by
  intro γ δ h
  have hm := (identity_labels_iff_frame σ C D f hf).2 hframe γ
  let T (t : AdelicTorsion E Unit) := (markedTorsionPoint D.uniformization D.lattice_eq t).left
  have ht := congrArg T (torsionClass_eq_iff.mpr h)
  have hδ := congrArg Over.Hom.left (markedTorsionPoint_apply (E := WithPlaceEmbedding E pe)
    D.uniformization D.lattice_eq δ)
  simpa only [SignedCharts.point, D.exp_eq, markedExpMap, markedExpMapOfBaseChange] using
    (hm.trans ht).trans hδ


omit [NumberField L] in
/-- The physical uniformising map remains immersive after projection to the integral group. -/
theorem GeometricFibreChart.immersive_point (G : GeometricFibreChart ι M E) :
    IsHolomorphicImmersionAt G.chart.point 0 := by
  let h := Variety.isGroupBaseChange_counit (complexBase ι) (A := M.group)
  have he : G.chart.point = fun z ↦ atGeneric G.uniformization.expMap z ≫
      ((Over.mapPullbackAdj (complexBase ι)).counit.app M.group).left := by
    funext z
    simp [SignedCharts.point, G.exp_eq, complexPointEquiv_left]
  rw [he]
  exact G.uniformization.isHolomorphicImmersionAt_of_isPullback h.isPullback 0

omit [NumberField L] in
/-- The unit selected by geometric CM reciprocity simultaneously fixes all normalized labels. -/
theorem calibrated_division_centres (σ : ℂ ≃+* ℂ)
    [ModuleObj (𝓞 E) M.group]
    (G : GeometricFibreChart ι M E) (B : GeometricFibreChart (σ.toRingHom.comp ι) M (WithPlaceEmbedding E pe))
    (hG : G.IsCMMarked) (hB : B.IsCMMarked) :
    let a := (existsUnique_conjugateTorsionUnit σ G B hG hB).choose
    let D := B.reframe a
    letI := W.reframe a
    G.chart.MatchesDivisionCentres σ D.chart := by
  let a := (existsUnique_conjugateTorsionUnit σ G B hG hB).choose
  let D := B.reframe a
  have hf := calibrated_frame_on_torsion σ G B hG hB
  let := W.reframe a
  exact matchesDivisionCentres_of_frame σ G D _ hf rfl

omit [NumberField L] in
/-- Division centres determine the signed action on the line. On a lift of
level kN the phase has order dividing 4kN. Taking k = 4N kills it after
multiplication by k. The same rational multiplier gives the ordinary
representative at the original level, so the two Heisenberg factors are one. -/
theorem SignedCharts.MatchesDivisionCentres.phases (C : SignedCharts ι M E) (σ : ℂ ≃+* ℂ)
    (D : SignedCharts (σ.toRingHom.comp ι) M (WithPlaceEmbedding E pe))
    (hc : C.MatchesDivisionCentres σ D) :
    C.MatchesDivisionPhases σ D (AddMonoidHom.id (𝔸f E)) := by
  intro γ
  obtain ⟨N,hN,hγ⟩ := exists_nat_pos_smul_mem_idealLattice γ
  let k := 4 * N
  have hk : k ≠ 0 := mul_ne_zero (by decide) hN
  let v := (k : E)⁻¹ • (-γ)
  have hkv : (k : E) • v = -γ := by simp [v, ← mul_smul, Nat.cast_ne_zero.mpr hk]
  have hv : ((k * N : ℕ) : E) • v ∈ idealLattice E Unit := by
    rw [Nat.mul_comm k N, Nat.cast_mul, mul_smul, hkv, smul_neg]
    exact neg_mem hγ
  obtain ⟨q,hlat,hq⟩ := ERH.CMReciprocity.exists_rational_on_marked_level_ordinary
    (pe := pe) 1 (mul_ne_zero hk hN)
  have hg : ((k * N : ℕ) : E) • γ ∈ idealLattice E Unit := by
    simpa only [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul] using (idealLattice E Unit).nsmul_mem hγ k
  have g := hq γ hg
  have vq := hq v hv
  simp only [Units.val_one, Subring.coe_one, one_smul] at g vq
  let w : Unit → WithPlaceEmbedding E pe := q.val • v
  let δ : Unit → WithPlaceEmbedding E pe := q.val • γ
  have hw : ((k * N : ℕ) : WithPlaceEmbedding E pe) • w ∈ idealLattice (WithPlaceEmbedding E pe) Unit :=
    (smul_comm q.val ((k * N : ℕ) : E) v) ▸ hlat _ hv
  have hx := hc v w vq.1
  have hv' : k • v = -γ := by simpa only [Nat.cast_smul_eq_nsmul] using hkv
  have hw' : k • w = -δ := by
    change k • (q.val • v) = -(q.val • γ)
    rw [smul_comm k q.val, hv', smul_neg]
  have hpow := orderOf_dvd_iff_pow_eq_one.mp
    (SignedCharts.translatedLinePhase_order_dvd_four_mul σ C D v w (k * N) hv hw hx)
  have he : k ^ 2 = 4 * (k * N) := by dsimp [k]; ring
  have phase := SignedCharts.translatedLinePhase_nsmul σ C D v w hx k
  rw [hv', hw', he, hpow] at phase
  have pt := SignedCharts.point_nsmul_of_matched σ C D v w hx k
  rw [hv', hw'] at pt
  refine ⟨δ, g.1, pt, ?_⟩
  let x : Unit → 𝔸f (WithPlaceEmbedding E pe) := finiteImage (E := E) γ
  let y : Unit → 𝔸f (WithPlaceEmbedding E pe) := finiteImage (E := WithPlaceEmbedding E pe) δ
  change SignedCharts.translatedLinePhase σ C D (-γ) (-δ) =
    (stdLattice.selfDualAddChar (WithPlaceEmbedding E pe) (stdLattice.half * (star (x-y) ⬝ᵥ y)) : ℂ)⁻¹ *
      (stdLattice.semichar (E := WithPlaceEmbedding E pe) (x-y))⁻¹
  have hχ : stdLattice.selfDualAddChar (WithPlaceEmbedding E pe) (stdLattice.half * (star (x-y) ⬝ᵥ y)) = 1 := g.2.1
  have hε : stdLattice.semichar (E := WithPlaceEmbedding E pe) (x-y) = 1 := g.2.2.1
  rw [hχ, hε, inv_one, mul_one]
  exact phase

private theorem semichar_add_four {B : Type} [Field B] [CMType B] [WeilData B]
    {x z : Unit → 𝔸f B} (hx : x ∈ stdLattice B Unit) (hz : z ∈ stdLattice B Unit) :
    stdLattice.semichar (x + (4 : ℕ) • z) = stdLattice.semichar x := by
  obtain ⟨hχ,hε⟩ := ERH.PhysicalTransport.division_period_characters
    ((stdLattice B Unit).nsmul_mem hx 2) hz
  have h4 := (stdLattice B Unit).nsmul_mem hz 4
  have h := stdLattice.finVac_add x h4
  change stdLattice.finVac x * stdLattice.finVac ((4 : ℕ) • z) *
    (stdLattice.selfDualAddChar B (stdLattice.half * (star ((4 : ℕ) • z) ⬝ᵥ x)) : ℂ) = _ at h
  rw [stdLattice.finVac_of_mem hx, stdLattice.finVac_of_mem h4, stdLattice.finVac_of_mem (add_mem hx h4)] at h
  simpa only [show (2 * 2 : ℕ) = 4 from rfl, hχ, hε, OneMemClass.coe_one, mul_one] using h.symm

private theorem period_reading_four {B : Type} [Field B] [CMType B] [WeilData B]
    (γ : Unit → B) {x y : Unit → 𝔸f B} (hx : x ∈ stdLattice B Unit)
    (hy : (4 : ℕ) • y = x) (hl : finiteImage γ - y ∈ stdLattice B Unit) :
    (4 : B) • γ ∈ idealLattice B Unit ∧
    stdLattice.semichar (finiteImage ((4 : B) • γ)) = stdLattice.semichar x := by
  have he : finiteImage ((4 : B) • γ) = x + (4 : ℕ) • (finiteImage γ - y) := by
    rw [ofNat_smul_eq_nsmul, map_nsmul, smul_sub, hy, add_sub_cancel]
  exact ⟨mem_idealLattice.mpr (he ▸ add_mem hx ((stdLattice B Unit).nsmul_mem hl 4)),
    he ▸ semichar_add_four hx hl⟩

omit [NumberField L] in
/-- A calibrated action on division centres forces the unpowered integral
semicharacter in the raw CM datum. Lift an integral label divided by four
in the two marked charts. Their phase has order dividing sixteen, the
power in the signed cubical comparison at level four. -/
theorem SignedCharts.MatchesDivisionCentres.map_semichar (C : SignedCharts ι M E) (σ : ℂ ≃+* ℂ)
    (D : SignedCharts (σ.toRingHom.comp ι) M (WithPlaceEmbedding E pe))
    (hc : C.MatchesDivisionCentres σ D) (x : Unit → 𝔸f E) (hx : x ∈ stdLattice E Unit) :
    σ (stdLattice.semichar (E := E) x) = stdLattice.semichar (E := WithPlaceEmbedding E pe) x := by
  let a := (isUnit_natCast_finAdele (E := E) (by decide : (4 : ℕ) ≠ 0)).unit
  let y := a.inv • x
  have hy : (4 : ℕ) • y = x := by
    change (4 : ℕ) • (a.inv • x) = x
    rw [← Nat.cast_smul_eq_nsmul (R := 𝔸f E)]
    change a.val • (a.inv • x) = x
    rw [← mul_smul, a.val_inv, one_smul]
  obtain ⟨γ,hγ⟩ := exists_markedLabel (E := E) (torsionClass y)
  obtain ⟨δ,hδ⟩ := exists_markedLabel (E := WithPlaceEmbedding E pe) (torsionClass y)
  have hγ' := torsionClass_eq_iff.mp hγ
  have hδ' := torsionClass_eq_iff.mp hδ
  obtain ⟨hp,hs⟩ := period_reading_four (B := E) γ hx hy hγ'
  obtain ⟨hp',ht⟩ := period_reading_four (B := WithPlaceEmbedding E pe) δ hx hy hδ'
  have hm := hc γ δ (torsionClass_eq_iff.mp (hγ.trans hδ.symm))
  have hpow := orderOf_dvd_iff_pow_eq_one.mp
    (SignedCharts.translatedLinePhase_order_dvd_four_mul σ C D γ δ 4 hp hp' hm)
  have h := SignedCharts.translatedLinePhase_signed_pow σ C D rfl γ δ 4 hp hp' hm
  rw [show (4 ^ 2 : ℕ) = 4 * 4 from rfl, hpow, mul_one] at h
  norm_num1 at h
  rw [hs, ht] at h
  exact h


omit [NumberField L] in
/-- On the chosen pair of geometric charts, matching division centres identifies the
self-dual characters at every finite adele and the semicharacters in every finite rank.
At level N the pairing of the integral numerators 1 and Nz reads the character at z. -/
theorem SignedCharts.MatchesDivisionCentres.map_characters
    (G : GeometricFibreChart ι M E) (σ : ℂ ≃+* ℂ)
    (D : GeometricFibreChart (σ.toRingHom.comp ι) M (WithPlaceEmbedding E pe))
    (hc : G.chart.MatchesDivisionCentres σ D.chart) (law : M.line.picClass.ParallelogramLaw) :
    (∀ z : 𝔸f E, σ (stdLattice.selfDualAddChar E z) =
      stdLattice.selfDualAddChar (WithPlaceEmbedding E pe) z) ∧
    (∀ {n : Type*} [Fintype n] (x : n → 𝔸f E), x ∈ stdLattice E n →
      σ (stdLattice.semichar (E := E) x) = stdLattice.semichar (E := WithPlaceEmbedding E pe) x) := by
  constructor
  · intro z
    obtain ⟨N, hN, hNz⟩ := exists_forall_mul_mem_Ô (fun _ : Unit ↦ z)
    let d := (isUnit_natCast_finAdele (E := E) hN).unit
    let E' := WithPlaceEmbedding E pe
    have lifts (a : Ô E) :
        ∃ (γ : Unit → E) (δ : Unit → E'),
          torsionClass (finiteImage γ) = torsionClass (fun _ : Unit ↦ d.inv * a.val) ∧
          torsionClass (finiteImage (E := E') δ) = torsionClass (fun _ : Unit ↦ d.inv * a.val) ∧
          (N : E) • γ ∈ idealLattice E Unit ∧
          specMap σ.toRingHom ≫ (markedExpMap G.uniformization (realImage γ)).left =
            (markedExpMap D.uniformization (realImage (E := E') δ)).left := by
      obtain ⟨γ, hγ⟩ := exists_markedLabel (E := E) (torsionClass (fun _ : Unit ↦ d.inv * a.val))
      obtain ⟨δ, hδ⟩ := exists_markedLabel (E := E') (torsionClass (fun _ : Unit ↦ d.inv * a.val))
      refine ⟨γ, δ, hγ, hδ, ?_, ?_⟩
      · apply (CMReciprocity.nsmul_torsionClass_finiteImage_eq_zero_iff N γ).1
        rw [hγ, ← map_nsmul, torsionClass_eq_zero]
        intro i
        change N • (d.inv * a.val) ∈ Ô E
        rw [nsmul_eq_mul, show (N : 𝔸f E) = d.val from rfl, ← mul_assoc, d.val_inv, one_mul]
        exact a.prop
      · simpa only [SignedCharts.point, G.exp_eq, D.exp_eq, markedExpMap, markedExpMapOfBaseChange]
          using hc γ δ (torsionClass_eq_iff.mp (hγ.trans hδ.symm))
    let y : Ô E := ⟨(N : 𝔸f E) * z, hNz ()⟩
    obtain ⟨γ, γ', hg, hg', hNγ, pg⟩ := lifts 1
    obtain ⟨δ, δ', hd, hd', hNδ, pd⟩ := lifts y
    have pair := map_ratPhase_on_signedFibres σ G D law δ γ δ' γ' pd pg hNδ hNγ
    rw [ratPhase_eq_markedDivisionPair hN 1 y γ δ hg hd,
      ratPhase_eq_markedDivisionPair (E := E') hN 1 y γ' δ' hg' hd'] at pair
    have arg : d.inv * star (1 : 𝔸f E) * y.val = z := by
      rw [star_one, mul_one]
      change d.inv * (d.val * z) = z
      rw [← mul_assoc, d.inv_val, one_mul]
    exact (congrArg (fun v ↦ σ (stdLattice.selfDualAddChar E v)) arg.symm).trans
      (pair.trans (congrArg (stdLattice.selfDualAddChar E') arg))
  · intro n _ x hx
    exact stdLattice.map_semichar_of_unit (E := E) (E' := WithPlaceEmbedding E pe) σ.toRingHom id
      (fun z hz ↦ hc.map_semichar G.chart σ D.chart (fun _ : Unit ↦ z) (fun _ ↦ hz)) hx

end CalibratedDivision

section CMTangent

/-- The actual CM marking of the two origin charts on the common group. -/
structure SignedCharts.CMTangentMarking (C : SignedCharts ι M E) (σ : ℂ ≃+* ℂ)
    [WeilData (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)]
    (D : SignedCharts (σ.toRingHom.comp ι) M (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding))
    [ModuleObj (𝓞 E) M.group] : Prop where
  source_immersive : IsHolomorphicImmersionAt C.point 0
  target_immersive : IsHolomorphicImmersionAt D.point 0
  source_action : ∀ a w, C.expMap (cmActionFock E Unit a w) = a • C.expMap w
  target_action : ∀ (a : 𝓞 E) w, D.expMap
    (cmActionFock (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) Unit a w) = a • D.expMap w
  dimension : SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) M.group.hom

omit [NumberField L] in
/-- Reframing a CM-marked uniformisation preserves the two immersive differentials
and their integral CM action. -/
theorem GeometricFibreChart.tangentMarking_reframe (σ : ℂ ≃+* ℂ)
    [T : WeilData (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)] [ModuleObj (𝓞 E) M.group]
    (G : GeometricFibreChart ι M E)
    (B : GeometricFibreChart (σ.toRingHom.comp ι) M (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding))
    (hG : G.IsCMMarked) (hB : B.IsCMMarked) (a : (Ô E)ˣ)
    (hdim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) M.group.hom) :
    let D := B.reframe a
    letI := T.reframe a
    G.chart.CMTangentMarking σ D.chart := by
  let D := B.reframe a
  let := T.reframe a
  refine ⟨G.immersive_point, D.immersive_point, ?_, ?_, hdim⟩
  · intro b z
    rw [G.exp_eq]
    exact hG b z
  · intro b z
    rw [D.exp_eq]
    exact hB b z

variable {σ : ℂ ≃+* ℂ} [WeilData (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)]
  {C : SignedCharts ι M E} {D : SignedCharts (σ.toRingHom.comp ι) M (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)}
  [ModuleObj (𝓞 E) M.group]

/-- The target scale obtained from the conjugate tangent lines on the common CM model. -/
def SignedCharts.CMTangentMarking.scale (A : C.CMTangentMarking σ D) (s : InfinitePlace E → ℂ)
    (j : InfinitePlace E) : ℂ :=
  let i := (placeEquivOfRingEquiv E σ).symm j
  σ (s i) * (C.exists_cm_tangent_scales σ D A.source_immersive A.target_immersive
    A.source_action A.target_action A.dimension).choose i

omit [NumberField L] in
theorem SignedCharts.CMTangentMarking.scale_ne (A : C.CMTangentMarking σ D) {s : InfinitePlace E → ℂ}
    (hs : ∀ i, s i ≠ 0) (j : InfinitePlace E) : A.scale s j ≠ 0 :=
  mul_ne_zero ((map_ne_zero σ.toRingHom).2 (hs _)) ((C.exists_cm_tangent_scales σ D
    A.source_immersive A.target_immersive A.source_action A.target_action A.dimension).choose_spec.1 _)

omit [NumberField L] in
/-- For the geometrically determined scale, only one quadratic basis comparison
per ray remains at the origin. -/
theorem SignedCharts.CMTangentMarking.originRays (A : C.CMTangentMarking σ D) (s : InfinitePlace E → ℂ)
    {k : M.chart} (hk : LandsIn (C.point 0) (M.line.opens k))
    (hq : ∀ n : InfinitePlace E × Unit → ℕ, σ (PowerSeries.coeff 2 (C.basisTaylor k (jetRay s n))) =
      PowerSeries.coeff 2 (D.basisTaylor k (jetRay (A.scale s) (fun q ↦ n ((placeEquivOfRingEquiv E σ).symm q.1,q.2))))) :
    C.ConjugateOriginRays σ D (placeEquivOfRingEquiv E σ) s (A.scale s) := by
  refine ⟨k,hk,fun n ↦ ⟨?_, hq n⟩⟩
  let w (p : InfinitePlace E × Unit) := s p.1 * (n p : ℂ)
  have core := (C.exists_cm_tangent_scales σ D A.source_immersive A.target_immersive
    A.source_action A.target_action A.dimension).choose_spec.2 w
  intro t u ht hu
  apply core t u
  · convert ht using 2
    congr 1; ext p
    simp [jetRay, w, mul_left_comm]
  · convert hu using 2
    congr 1; ext p
    simp [jetRay, w, CMTangentMarking.scale, mul_left_comm, mul_comm, mul_assoc]
    exact Or.inl (Or.inl (Or.inl rfl))

omit [NumberField L] in
/-- A nonzero target coordinate measures the comparison scale on a marked
eigenline by the ratio of its two actual Hodge readings. -/
theorem SignedCharts.CMTangentMarking.scale_eq_coordinate_ratio (A : C.CMTangentMarking σ D)
    (s : InfinitePlace E → ℂ) (i : InfinitePlace E) {I : Type} {U : M.X.Opens}
    (z : I → Γ(M.X,U)) (hU : LandsIn (C.point 0) U) (j : I)
    (hn : D.coordinateDeriv z (Pi.single (placeEquivOfRingEquiv E σ i, ()) 1) j ≠ 0) :
    A.scale s (placeEquivOfRingEquiv E σ i) =
      σ (C.coordinateDeriv z (Pi.single (i,()) (s i)) j) /
        D.coordinateDeriv z (Pi.single (placeEquivOfRingEquiv E σ i,()) 1) j := by
  classical
  let e := placeEquivOfRingEquiv E σ
  let F := C.exists_cm_tangent_scales σ D A.source_immersive A.target_immersive
    A.source_action A.target_action A.dimension
  let w : InfinitePlace E × Unit → ℂ := Pi.single (i,()) (s i)
  have h := congrFun (show σ.toRingHom ∘ C.coordinateDeriv z w = _ from
    C.map_coordinateDeriv_of_first σ.toRingHom D z hU w _ (F.choose_spec.2 w)) j
  have he : (fun p : InfinitePlace E × Unit ↦ σ (w (e.symm p.1,p.2)) * F.choose (e.symm p.1)) =
      A.scale s (e i) • (Pi.single (e i,()) 1 : InfinitePlace E × Unit → ℂ) := by
    ext ⟨p,⟨⟩⟩
    by_cases hp : p = e i
    · subst p; simp [w, SignedCharts.CMTangentMarking.scale, e]
    · have hp' : e.symm p ≠ i := fun hh ↦ hp ((e.symm_apply_eq).mp hh)
      simp [w, hp, hp']
  change σ (C.coordinateDeriv z w j) = D.coordinateDeriv z _ j at h
  rw [he] at h
  have hs := congrFun ((D.coordinateDeriv z).map_smul (A.scale s (e i)) (Pi.single (e i, ()) 1)) j
  exact (eq_div_iff hn).mpr (h.trans hs).symm

end CMTangent

omit [NumberField L] in
private theorem raw_basis (C : SignedCharts ι M E) {k : M.chart}
    (hk : LandsIn (C.point 0) (M.line.opens k)) {w : ℂ → (InfinitePlace E × Unit → ℂ)}
    (hw : AnalyticAt ℂ w 0) (hw0 : w 0 = 0) :
    (taylorAtZero fun x ↦ C.basis (w x) k) = PowerSeries.C (C.basis 0 k) * C.basisTaylor k w := by
  have h := (C.analytic (w 0) k (hw0 ▸ hk)).comp hw
  have he : (fun x ↦ C.basis (w x) k / C.basis 0 k) =
      fun x ↦ (C.basis 0 k)⁻¹ * C.basis (w x) k := by ext; rw [div_eq_inv_mul]
  rw [SignedCharts.basisTaylor, he, taylorAtZero_mul (f := fun _ ↦ (C.basis 0 k)⁻¹) (g := fun x ↦ C.basis (w x) k) analyticAt_const h,
    taylorAtZero_const, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (C.nonzero _ _ hk), map_one, one_mul]

/-- The phase on the marked fibre acts on the full Taylor series of any
integral section. It is independent of the natural tangent direction. -/
theorem SignedCharts.translatedLinePhase_mul_sectionTaylor (C : SignedCharts ι M E) (τ : ℂ ≃+* ℂ)
    (C' : SignedCharts (τ.toRingHom.comp ι) M E') {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    {e : InfinitePlace E ≃ InfinitePlace E'} {s : InfinitePlace E → ℂ} {s' : InfinitePlace E' → ℂ}
    (hray : C.ConjugateOriginRays τ C' e s s') (γ : Unit → E) (δ : Unit → E')
    (centre : specMap τ.toRingHom ≫ C.point (realImage γ) = C'.point (realImage δ))
    (n : InfinitePlace E × Unit → ℕ) :
    PowerSeries.map τ.toRingHom (taylorAtZero fun z ↦ ratShift γ (C.sectionFunction S) (jetRay s n z)) =
      PowerSeries.C (SignedCharts.translatedLinePhase τ C C' γ δ) *
        taylorAtZero (fun z ↦ ratShift δ (C'.sectionFunction S) (jetRay s' (fun q ↦ n (e.symm q.1, q.2)) z)) := by
  obtain ⟨k,hk,rays⟩ := hray
  obtain ⟨hfirst,hq⟩ := rays n
  let w := jetRay s n
  let v := jetRay s' (fun q ↦ n (e.symm q.1, q.2))
  obtain ⟨t,ht⟩ := exists_taylorArc ((C.holomorphic (w 0)).comp (g := w) (jetRay_analytic _ _))
  obtain ⟨u,hu⟩ := exists_taylorArc ((C'.holomorphic (v 0)).comp (g := v) (jetRay_analytic _ _))
  have eqArc := C.map_originTaylorArc_of_tangent τ.toRingHom C' (jetRay_double _ _) (jetRay_double _ _)
    (jetRay_zero _ _) (jetRay_zero _ _) ht hu (hfirst t u ht hu)
  have ht' := eqArc.symm ▸ hu
  obtain ⟨i,hi⟩ := M.line.exists_landsIn (C.point (realImage γ))
  have base : specMap τ.toRingHom ≫ complexBase ι = complexBase (τ.toRingHom.comp ι) := (Spec.map_comp _ _).symm
  have hpz {F : Type} [Field F] [CMType F] [WeilData F] {η : L →+* ℂ}
      (X : SignedCharts η M F) : X.point 0 = complexBase η ≫ M.origin := by
    let q : Over.mk (complexBase η) ⟶ Over.mk (𝟙 _) := Over.homMk (complexBase η)
    have h : q ≫ (0 : Over.mk (𝟙 _) ⟶ M.group) = 0 := by simp
    change (X.expMap 0).left = (q ≫ (0 : Over.mk (𝟙 _) ⟶ M.group)).left
    rw [map_zero, h]
  have ho : specMap τ.toRingHom ≫ C.point 0 = C'.point 0 := by
    rw [hpz C, hpz C', ← Category.assoc, base]
  have hk' := ho ▸ hk.comp (specMap τ.toRingHom)
  have hj : LandsIn (complexBase ι) ((M.line.pull M.origin).opens k) := landsIn_preimage.mpr (hpz C ▸ hk)
  have hj' := base ▸ hj.comp (specMap τ.toRingHom)
  have nat := M.rigidified.1.1 k (CommRingCat.ofHom τ.toRingHom) (complexBase ι) hj
  change M.rigidification k _ (specMap τ.toRingHom ≫ complexBase ι) = τ _ at nat
  rw [base] at nat
  have hval : τ (C.basis 0 k) = C'.basis 0 k := by
    apply mul_right_cancel₀ ((M.rigidified.2 k _ _ hj').ne_zero)
    rw [C'.rigidified k hj', nat, ← map_mul, C.rigidified k hj, map_one]
  refine C.map_ratShift_sectionTaylor C' τ.toRingHom hS γ δ (jetRay_analytic _ _) (jetRay_analytic _ _)
    (jetRay_zero _ _) (jetRay_zero _ _) hi hk ho centre ht ht' ?_ ?_
  · rw [raw_basis C hk (jetRay_analytic _ _) (jetRay_zero _ _),
      raw_basis C' hk' (jetRay_analytic _ _) (jetRay_zero _ _), map_mul, PowerSeries.map_C]
    congr 1
    · exact congrArg PowerSeries.C hval
    · exact C.map_basisTaylor_of_quadratic τ.toRingHom C' hk (jetRay_analytic _ _) (jetRay_analytic _ _)
        (jetRay_zero _ _) (jetRay_zero _ _) (jetRay_double _ _) (jetRay_double _ _) ht ht' hq
  · have hi' := centre ▸ hi.comp (specMap τ.toRingHom)
    have val (D : SignedCharts ι M E) : D.shiftBasis γ i k 0 = D.basisReading γ i / D.basis 0 k := by
      simp only [SignedCharts.shiftBasis, SignedCharts.basisReading, ratShift, thetaShift_apply_apply, zero_add]
    have val' : C'.shiftBasis δ i k 0 = C'.basisReading δ i / C'.basis 0 k := by
      simp only [SignedCharts.shiftBasis, SignedCharts.basisReading, ratShift, thetaShift_apply_apply, zero_add]
    rw [val, val', map_div₀, SignedCharts.translatedLinePhase_eq_div τ C C' γ δ centre hi]
    change τ _ / τ _ = _
    rw [hval]
    field_simp [C'.basisReading_ne_zero δ hi', C'.nonzero _ _ hk']
    exact (mul_div_cancel_right₀ _ (C'.basisReading_ne_zero δ hi')).symm

end ERH.VacuumDescent.CubicalFibreModel

namespace ERH.ConjugateDatum

/-- One finite-part vector works for every adelic translate. A marked
representative may differ from the target label by a standard period, whose
Heisenberg phase is retained. -/
theorem exists_finitePart_of_marked_section
    {L E E' : Type} [Field L] [NumberField L] [Field E] [CMType E] [WeilData E]
    [Field E'] [CMType E'] [WeilData E'] {ι : L →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))}
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (C : SignedCharts ι M E) (τ : ℂ ≃+* ℂ) (C' : SignedCharts (τ.toRingHom.comp ι) M E')
    {a : ℂ} (ha : a ≠ 0)
    (hsrc : C.sectionFunction S = a • (stdSpace E Unit).entireTheta (stdSpace E Unit).vacElem)
    (e : InfinitePlace E ≃ InfinitePlace E') (s : InfinitePlace E → ℂ) (s' : InfinitePlace E' → ℂ)
    {β : 𝔸f E →+ 𝔸f E'} (hβ : Continuous β)
    (hray : C.ConjugateOriginRays τ C' e s s') (hmark : C.MatchesDivisionPhases τ C' β) :
    ∃ F : 𝒮 (stdSpace E' Unit), F ∈ (stdSpace E' Unit).finitePart ∧ ∀ x : Unit → 𝔸f E,
      IsJetConjugateToPi τ.toRingHom e s s'
        ((stdSpace E Unit).ϱ (finVec x) (stdSpace E Unit).vacElem)
        ((stdSpace E' Unit).ϱ (finVec (β ∘ x)) F) := by
  refine exists_finitePart_isJetConjugateToPi_of_signedCharts_nat_lineTaylor
    hS C τ C' ha hsrc e s s' hβ fun γ ↦ ?_
  obtain ⟨δ,hu,hpt,hphase⟩ := hmark γ
  let V := stdSpace E' Unit
  let x := β ∘ finiteImage γ
  let φ := SignedCharts.translatedLinePhase τ C C' (-γ) (-δ)
  let U := {y : Unit → 𝔸f E' | V.ϱ (finVec y) V.vacElem = V.ϱ (finVec x) V.vacElem}
  have hU : U ∈ 𝓝 x := ((Space.isLocallyConstant_rho_finVec V.vacElem_mem_finitePart).isOpen_fiber _).mem_nhds rfl
  refine ⟨U, hU, fun γ' hγ' n ↦ ?_⟩
  have ht := congrArg V.entireTheta hγ'
  have raw := (ERH.PhysicalTransport.rho_finVec_eq_phase_smul_finiteImage V x δ hu).2
  change V.entireTheta (V.ϱ (finVec x) V.vacElem) = _ at raw
  have hfun : ratShift (-γ') (V.entireTheta V.vacElem) = φ • ratShift (-δ) (V.entireTheta V.vacElem) := by
    change V.entireTheta (V.ϱ (finVec (finiteImage γ')) V.vacElem) = _ at ht
    rw [V.entireTheta_rho, raw] at ht
    dsimp only [φ]
    rw [hphase]
    exact ht
  obtain ⟨b,hb⟩ := V.isThetaFunction_iff.mp (C'.isThetaFunction hS)
  have hsec : ratShift (-γ') (C'.sectionFunction S) = φ • ratShift (-δ) (C'.sectionFunction S) := by
    rw [← hb, map_smul, map_smul, hfun, smul_comm]
  have he := C.translatedLinePhase_mul_sectionTaylor τ C' hS hray (-γ) (-δ) hpt n
  rw [hsec]
  refine he.trans ?_
  ext j
  simp [φ, coeff_taylorAtZero, iteratedDeriv_const_mul_field, mul_div_assoc]
  exact Or.inl rfl

end ERH.ConjugateDatum

namespace ERH.IntrinsicWeil

/-- Polarized conjugate charts, their origin tangent rays, and their action on
the marked division points at the prescribed logarithmic scales. -/
def HasMarkedConjugateSectionAt
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s)
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 TM.K)))}
    (C : SignedCharts TM.K.val.toRingHom M (P.E s)) (F : IntermediateField ℚ ℂ) [NumberField F]
    (μ : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ) (σ : ℂ ≃+* ℂ)
    (W : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)) : Prop :=
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    let e := placeEquivOfRingEquiv (P.E s) σ
    letI := W
    ∃ (_ : ModuleObj (𝓞 (P.E s)) M.group) (D : SignedCharts (σ.toRingHom.comp TM.K.val.toRingHom) M E')
      (A : C.CMTangentMarking σ D) (i : M.chart),
      LandsIn (C.point 0) (M.line.opens i) ∧
      (∀ τ, Real.log (‖A.scale TM.s_upper (e τ)‖ ^ 2) = μ (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) ∧
      (∀ n : P.Φ s × Unit → ℕ, σ (PowerSeries.coeff 2 (C.basisTaylor i (jetRay TM.s_upper n))) =
        PowerSeries.coeff 2 (D.basisTaylor i (jetRay (A.scale TM.s_upper) (fun q ↦ n (e.symm q.1,q.2))))) ∧
      C.MatchesDivisionCentres σ D

/-- An immersive CM marking constructs the first-order comparison and the target
scale on the actual height line. The remaining tests are the height of that
scale, the degree-two basis reading and the action on division points. -/
theorem HasMarkedConjugateSectionAt.exists_vacuumJet
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s)
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 TM.K)))}
    (C : SignedCharts TM.K.val.toRingHom M (P.E s)) (F : IntermediateField ℚ ℂ) [NumberField F]
    (μ : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ) (σ : ℂ ≃+* ℂ)
    [W : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)]
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S) (hsrc : C.sectionFunction S = TM.F_vac)
    (hphysical : HasMarkedConjugateSectionAt TM C F μ σ W) :
    let e := placeEquivOfRingEquiv (P.E s) σ
    ∃ t : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) → ℂ,
      (∀ w, t w ≠ 0) ∧
      (∀ τ, Real.log (‖t (e τ)‖ ^ 2) = μ (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) ∧
      @IsRankOneVacuumJetConj k _ _ _ P s TM.s_upper σ (CMType.conjBy σ).toPlaceEmbedding.Φ
        (CMType.conjBy σ).toPlaceEmbedding.mk_Φ e W t := by
  obtain ⟨instanceCM,D,A,i,hi,height,hq,centres⟩ := hphysical
  let : ModuleObj (𝓞 (P.E s)) M.group := instanceCM
  refine ⟨A.scale TM.s_upper, A.scale_ne TM.hs_upper_ne, height, ?_⟩
  exact ERH.ConjugateDatum.exists_finitePart_of_marked_section hS C σ D TM.ha_ne hsrc _ _ _
    (β := AddMonoidHom.id (𝔸f (P.E s))) continuous_id (A.originRays _ hi hq) (centres.phases C σ D)

/-- Mark the two physical charts for each automorphism and compare the height
of the tangent scale with the height table. -/
def HasMarkedConjugateSections
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s)
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 TM.K)))}
    (G : GeometricFibreChart TM.K.val.toRingHom M (P.E s)) (F : IntermediateField ℚ ℂ) [NumberField F]
    (μ : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (hdim : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) M.group.hom) : Prop :=
  ∀ σ : ℂ ≃+* ℂ,
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    let e := placeEquivOfRingEquiv (P.E s) σ
    ∃ (_ : ModuleObj (𝓞 (P.E s)) M.group) (T : WeilData E')
      (B : GeometricFibreChart (σ.toRingHom.comp TM.K.val.toRingHom) M E')
      (hG : G.IsCMMarked) (hB : B.IsCMMarked),
      let a := (existsUnique_conjugateTorsionUnit σ G B hG hB).choose
      let A := G.tangentMarking_reframe σ B hG hB a hdim
      letI := T.reframe a
      ∀ τ, Real.log (‖A.scale TM.s_upper (e τ)‖ ^ 2) =
        μ (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ

/-- The projective theta powers descend the geometric frame. Its calibrated
action supplies all translates of one vector for the raw one-sided endpoint. -/
theorem rawOneSidedCMThetaConjugation_of_marked_sections
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s)
    {D₀ : PrincipalThetaModel TM.K} (law : D₀.line.picClass.ParallelogramLaw)
    (G : GeometricFibreChart TM.K.val.toRingHom (D₀.model law) (P.E s)) (F : IntermediateField ℚ ℂ) [NumberField F]
    (μ : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    {S : D₀.chart → PointFn D₀.group.left} (hS : D₀.line.IsSection S) (hsrc : G.chart.sectionFunction S = TM.F_vac)
    (powers : HasMarkedThetaPowers (E := P.E s) D₀ G.uniformization)
    (hphysical : HasMarkedConjugateSections TM G F μ powers.relativeDimension) :
    RawOneSidedCMThetaConjugation P s TM.s_upper F μ := by
  intro σ
  obtain ⟨action,T,B,hG,hB,hm⟩ := hphysical σ
  let : ModuleObj (𝓞 (P.E s)) (D₀.model law).group := action
  obtain ⟨q,b₀,hdesc⟩ := powers.geometricFrame_descends P s law G σ B hG hB
  let a := (existsUnique_conjugateTorsionUnit σ G B hG hB).choose
  let D := B.reframe a
  let A := G.tangentMarking_reframe σ B hG hB a powers.relativeDimension
  have hc := calibrated_division_centres σ G B hG hB
  obtain ⟨pair,hb,hj⟩ := exists_bottomCMTransport_of_signedFrame P s σ G B hG hB law b₀ q hdesc
  have halpha : (show (𝔸f (P.E s))ˣ from (T.reframe a).α) =
      principalIdele q * b₀.map (finAdeleIncl P.F (P.E s)).toMonoidHom * P.α s := by
    exact div_eq_iff_eq_mul.mp hdesc
  let W := T.reframe a
  let : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) := W
  have centres : G.chart.MatchesDivisionCentres σ D.chart := hc
  refine exists_raw_of_principal_stage_frame P s TM.s_upper F μ σ pair.polarizer b₀ q W
    (hb ▸ pair.norm_eq) pair.positive hj halpha
    (fun z hz ↦ centres.map_semichar G.chart σ D.chart (fun _ : Unit ↦ z) (fun _ ↦ hz)) ?_
  obtain ⟨i,hi⟩ := D₀.line.exists_landsIn (G.chart.point 0)
  refine HasMarkedConjugateSectionAt.exists_vacuumJet TM G.chart F μ σ hS hsrc
    ⟨action,D.chart,A,i,hi,hm,?_,centres⟩
  intro n
  let e := placeEquivOfRingEquiv (P.E s) σ
  let v : P.Φ s × Unit → ℂ := fun p ↦ TM.s_upper p.1 * n p
  let scales := G.chart.exists_cm_tangent_scales σ D.chart A.source_immersive A.target_immersive
    A.source_action A.target_action A.dimension
  have hD : D.IsCMMarked := hB
  have he := G.map_basisTaylor_of_traceOne P s σ D hG hD powers.1 scales.choose hi scales.choose_spec.2 v
  have srcRay : (fun z : ℂ ↦ z • v) = jetRay TM.s_upper n := by
    ext z p; dsimp [v,jetRay]; ring
  have dstRay : (fun z : ℂ ↦ z • (fun p : P.Φ s × Unit ↦
      σ (v (e.symm p.1,p.2)) * scales.choose (e.symm p.1))) =
      jetRay (A.scale TM.s_upper) (fun q ↦ n (e.symm q.1,q.2)) := by
    ext z p
    simp only [jetRay, SignedCharts.CMTangentMarking.scale, v, map_mul, map_natCast, Pi.smul_apply, smul_eq_mul]
    change z * (σ _ * _ * scales.choose _) = σ _ * scales.choose _ * (z * _)
    ring
  have basisEq := (congrArg (fun ray ↦ PowerSeries.map σ.toRingHom
    (G.chart.basisTaylor i ray)) srcRay.symm).trans (he.trans
      (congrArg (D.chart.basisTaylor i) dstRay))
  exact congrArg (PowerSeries.coeff 2) basisEq

end ERH.IntrinsicWeil
