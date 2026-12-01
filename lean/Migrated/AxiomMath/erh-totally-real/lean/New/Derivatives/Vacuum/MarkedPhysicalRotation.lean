import New.Derivatives.Vacuum.MarkedThetaSymmetry

/-! # Norm-one rotation on the marked frame of the primitive section -/

noncomputable section
namespace New.MarkedFrame

open CategoryTheory AlgebraicGeometry NumberField MvPowerSeries Space Variety

variable {p : ℕ} [Fact p.Prime] {X : Type} [Fintype X]

omit [Fintype X] in
private theorem unitMem_div {A : SmoothChart p X} {u v : (MvPowerSeries X ℂ_[p])ˣ}
    (hu : A.unitMem u) (hv : A.unitMem v) : A.unitMem (u / v) := by
  exact ⟨A.ring.mul_mem hu.1 hv.2, by simpa [div_eq_mul_inv] using A.ring.mul_mem hv.1 hu.2⟩

private theorem maximal_dilate {a : X → ℂ_[p]} (ha : ∀ i, ‖a i‖ ≤ 1)
    {A : SmoothChart p X} {u : (MvPowerSeries X ℂ_[p])ˣ} (hu : A.unitMem u) :
    (SmoothChart.maximal p X).unitMem (dilate a u) :=
  ⟨⟨A.rescaled a ha, _, hu.1, rfl⟩, ⟨A.rescaled a ha, _, hu.2, rfl⟩⟩

omit [Fintype X] in
private theorem dilate_dilate {K : Type} [CommRing K] (a b : X → K) (u : (MvPowerSeries X K)ˣ) :
    dilate a (dilate b u) = dilate (a * b) u := by
  apply Units.ext
  simp [dilate, rescale_rescale, mul_comm]

/-- Descent of the rotation comparison through a tame presentation and its
integral change of frame. Both the unit and its inverse descend. -/
private theorem rotation_of_cleared {A B : SmoothChart p X} {u g f : (MvPowerSeries X ℂ_[p])ˣ}
    {a b : X → ℂ_[p]} (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hu : A.unitMem u) (hg : B.unitMem (dilate b g / g)) (heq : g = dilate a f * u) :
    (SmoothChart.maximal p X).unitMem (dilate b f / f) := by
  let T := SmoothChart.maximal p X
  have hu' : T.unitMem u := ⟨⟨A, hu.1⟩, ⟨A, hu.2⟩⟩
  have hg' : T.unitMem (dilate b g / g) := ⟨⟨B, hg.1⟩, ⟨B, hg.2⟩⟩
  have h := unitMem_div hg' (unitMem_div (maximal_dilate hb hu) hu')
  have hfactor : (dilate b g / g) / (dilate b u / u) = dilate a (dilate b f / f) := by
    rw [heq]
    change (Units.map _ _ / _) / _ = Units.map _ _
    rw [map_mul, map_div]
    change (_ * _ / _) / _ = dilate a (dilate b f) / _
    rw [dilate_dilate a b, mul_comm a b, ← dilate_dilate b a]
    simp only [dilate]
    rw [mul_div_mul_comm, mul_div_cancel_right]
  rw [hfactor] at h
  have hi : ∀ i, ‖a⁻¹ i‖ ≤ 1 := by intro i; simp [ha]
  have h' := maximal_dilate hi h
  have hae : a⁻¹ * a = 1 := by
    funext i
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mp ((ha i).trans_ne one_ne_zero))
  rw [dilate_dilate, hae] at h'
  simpa [dilate] using h'

variable [PadicPlace p] {E n O κ ι Y : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype Y] [CommRing O] [ValuativeArc O]
    {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A] {U : Uniformisation A (InfinitePlace E × n → ℂ)}
    {L : LineBundle A.left κ} {W : Space E n 1} {φ : 𝒮 W} {q : ℕ}
    {t : InfinitePlace E → ℂ} {f : (MvPowerSeries (InfinitePlace E × n) ℂ_[p])ˣ}

open ERH.VacuumDescent in
/-- On the same chart as the signed section, every norm-one CM rotation gives
an integral comparison on the original marked frame, including at wild primes. -/
theorem ClearedThetaChart.rotation_mem [Finite ι] (C : ClearedThetaChart W φ U L q t f ι Y)
    (hc : CenteredAtIdentity C.point.complexPoint) (hi : CenteredAtIdentity C.point.integralPoint)
    (hΛ : U.lattice = realLattice E n) (hq : p.Coprime q) (hqO : IsUnit (q : O))
    (hemb : C.line.IsProjEmbedding A.hom) (hpar : L.picClass.ParallelogramLaw)
    (hφ : IsThetaFunction (idealLattice E n) (Space.entireTheta φ)) (hφ0 : Space.entireTheta φ ≠ 0)
    (r : 𝓞 E) (hr : r * star r = 1) :
    (SmoothChart.maximal p _).unitMem (dilate (fun i ↦ ιₚ (Φ i.1 (r : E))) f / f) := by
  have hq0 : q ≠ 0 := fun h ↦ (Fact.out : p.Prime).ne_one (by simpa [h] using hq)
  obtain ⟨R,hR,hE,hL⟩ := C.exists_rotation hΛ hq0 hqO hemb hpar hφ hφ0 r hr
  let X := InfinitePlace E × n
  let b (x : X) := Φ x.1 (r : E)
  let Q := cmActionFock E n r
  have he (z) : atGeneric U.expMap (Q z) = atGeneric U.expMap z ≫ R.left := by
    simp [atGeneric, Q, ← hE]
  have hB : pullForm Q (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) =
      pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _) := pullForm_rotation q r hr
  let d := C.theta 0 C.index
  have hd : d ≠ 0 := C.nonzero
  have h0 : constantCoeff C.series = d := by
    have h := congrArg PowerSeries.constantCoeff (C.readsFrame 0)
    simp [alongLine] at h
    exact (constantCoeff_C _).symm.trans h
  let G := (isUnit_iff_constantCoeff.mpr (h0 ▸ hd.isUnit)).unit
  let c := Units.map (MvPowerSeries.C (σ := X)).toMonoidHom (Units.mk0 d hd)
  let F := G / c
  have hF : ReadsNormalizedCoord (fun z ↦ C.theta z C.index) (fun x ↦ t x.1) F :=
    readsNormalizedCoord_div_const (differentiable_of_mem_thetaSpace (C.coords.mem_thetaSpace C.index))
      hd G C.readsFrame
  have hθ := C.point.rotation_unitMem C.coords U.holomorphicAt U.atGeneric_add_of_mem R.left Q b
    (fun _ ↦ rfl) he (hΛ ▸ (isHermitianAction_realLattice E n).map_mem r) hB hL _ C.nonzero
    (landsIn_inf.mpr ⟨C.complexOpen, hc.landsIn_endomorphism C.complexOpen R⟩)
    (landsIn_inf.mpr ⟨C.integralOpen, hi.landsIn_endomorphism C.integralOpen R⟩) F hF
  let I := (MvPowerSeries.map (σ := X) ιₚ).toMonoidHom
  let a (_ : X) := (q : ℂ_[p])
  let v := Units.map (coordinatePullback C.point.param C.point.centered).toMonoidHom C.frameUnit
  have hv := SmoothChart.ofGroupLaw_unitMem C.point.param C.point.centered C.point.law C.point.addition
    C.point.tangent C.frameUnit
  have heq : Units.map I G = dilate a f * v := Units.ext C.frame_eq
  have hconst : dilate (ιₚ ∘ b) (Units.map I c) = Units.map I c := by
    apply Units.ext
    change rescale _ ((MvPowerSeries.map ιₚ) (MvPowerSeries.C d)) = _
    change rescale _ ((MvPowerSeries.map ιₚ) (MvPowerSeries.C d)) = (MvPowerSeries.map ιₚ) (MvPowerSeries.C d)
    rw [map_C, rescale_eq_subst, subst_C]
  have hr' : dilate (ιₚ ∘ b) (Units.map I F) / Units.map I F =
      dilate (ιₚ ∘ b) (Units.map I G) / Units.map I G := by
    dsimp only [F]
    rw [map_div]
    change Units.map _ _ / _ = _
    rw [map_div]
    change (dilate _ _ / dilate _ (Units.map I c)) / _ = _
    rw [hconst, div_div_div_cancel_right]
  change (SmoothChart.ofGroupLaw _ _ _ _ _).unitMem (dilate (ιₚ ∘ b) (Units.map I F) / Units.map I F) at hθ
  rw [hr'] at hθ
  exact rotation_of_cleared (fun _ ↦ hq.norm_natCast_eq_one ℂ_[p])
    (fun i ↦ norm_ringOfIntegers_le (ιₚ.comp (Φ i.1)) r) hv hθ heq

end New.MarkedFrame
