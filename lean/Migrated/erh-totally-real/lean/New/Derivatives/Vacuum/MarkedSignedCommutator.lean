import New.Derivatives.Vacuum.FibreWeilPairing
import New.Derivatives.Vacuum.MarkedFibreBaseChange

/-! # The algebraic commutator on the conjugate signed fibre -/

noncomputable section
open CategoryTheory AlgebraicGeometry New New.Variety New.Space NumberField
open scoped MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

variable {A D : Over (Spec (CommRingCat.of ℂ))} [AddObj A] [AddObj D]
    [ModuleObj ℤ A] [ModuleObj ℤ D] {I : Type}

/-- Pull back the two algebraic translation isomorphisms and their four local
coefficients. Regularity on the occupied charts conjugates their commutator
by the chosen field map. -/
theorem HasFibreCommutator.pull {N : LineBundle A.left I} {x y : ComplexPoint A} {c : ℂ}
    (h : HasFibreCommutator N x y c) (σ : ℂ →+* ℂ)
    {f : (Over.map (specMap σ)).obj D ⟶ A} (H : IsGroupBaseChange (R := ℤ) (specMap σ) f) :
    HasFibreCommutator (A := D) (N.pull f.left) (H.pullSection x) (H.pullSection y) (σ c) := by
  obtain ⟨u,v,hu,hv,i,j,k,s,hi,hj,hk,hs,e⟩ := h
  have frame (z : ComplexPoint A) (w : I × I → PointFn A.left)
      (hw : (N.mul (N.pull (translation z).left).inv).IsFrame w) :
      ((N.pull f.left).mul ((N.pull f.left).pull (translation (H.pullSection z)).left).inv).IsFrame
        (fun a ↦ (w a).pull f.left) := by
    have comp : (N.pull (translation z).left).pull f.left =
        (N.pull f.left).pull (translation (H.pullSection z)).left := by
      rw [← LineBundle.pull_comp, ← LineBundle.pull_comp,H.translation_comp]
    rw [← comp]
    exact hw.pull f.left
  have lands {z : ComplexPoint A} {i : I} (hz : LandsIn z.left (N.opens i)) :
      LandsIn (H.pullSection z).left ((N.pull f.left).opens i) := by
    apply landsIn_preimage.mpr
    rw [H.pullSection_comp]
    exact hz.comp _
  have readCoeff {z t : ComplexPoint A} {a b : I} {w : I × I → PointFn A.left}
      (hw : (N.mul (N.pull (translation t).left).inv).IsFrame w)
      (ha : LandsIn z.left (N.opens a)) (hb : LandsIn (z+t).left (N.opens b)) :
      (w (a,b)).pull f.left (.of ℂ) (H.pullSection z).left = σ (w (a,b) (.of ℂ) z.left) := by
    rw [PointFn.pull,H.pullSection_comp]
    apply hw.1.1 (a,b) (CommRingCat.ofHom σ)
    exact landsIn_inf.mpr ⟨ha,landsIn_preimage.mpr (by simpa [← Over.comp_left,translation,comp_add] using hb)⟩
  refine ⟨_,_,frame x u hu, frame y v hv,i,j,k,s, by simpa using lands hi, lands hj, lands hk,
    by simpa using lands hs, ?_⟩
  have ux := readCoeff hu hi (by simpa only [zero_add] using hj)
  have vy := readCoeff hv hi (by simpa only [zero_add] using hk)
  simp only [map_zero] at ux vy
  rw [ux, readCoeff hv hj hs, vy, readCoeff hu hk (add_comm y x ▸ hs)]
  simpa only [map_mul] using congrArg σ e

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    {η : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}

/-- On a marked uniformisation the given signed bases read the Weil pairing on
the actual fibre of each tensor power, even if the section vanishes at zero. -/
theorem GeometricFibreChart.ratPhase_of_fibreCommutator (C : GeometricFibreChart η M E)
    {n : ℕ} {γ δ : Unit → E} {c : ℂ}
    (h : HasFibreCommutator ((M.line.pull ((Over.mapPullbackAdj (complexBase η)).counit.app M.group).left).pow n)
      (C.uniformization.expMap (realImage γ)) (C.uniformization.expMap (realImage δ)) c) :
    c = ratPhase ((n : E) • γ) δ := by
  let u := C.uniformization
  let π := ((Over.mapPullbackAdj (complexBase η)).counit.app M.group).left
  let t := atGeneric (O := ℂ) u.expMap
  have point (z) : t z ≫ π = (C.chart.expMap z).left := by
    rw [C.exp_eq]
    exact (complexPointEquiv_left (M := M) (Variety.isGroupBaseChange_counit (O := ℤ) (complexBase η)) _).symm
  have lands {z i} (hi : LandsIn (t z) ((M.line.pull π).opens i)) :
      LandsIn (C.chart.expMap z).left (M.line.opens i) := point z ▸ landsIn_preimage.mp hi
  let F : AnalyticPowerFrame (M.line.pull π) t 1 :=
    { value := C.chart.basis
      unit := fun _ _ hi ↦ C.chart.nonzero _ _ (lands hi)
      analytic := fun _ _ hi ↦ C.chart.analytic _ _ (lands hi)
      changeChart := fun z i j hi hj ↦ by
        simpa only [pow_one, LineBundle.pull_transition,PointFn.pull,point] using
          C.chart.transition z i j (lands hi) (lands hj) }
  have data := isAppellHumbert_realLattice (cmActionFock_traceOneStarInt E Unit)
  rw [← C.lattice_eq] at data
  have val := power_riemannPhase_of_fibreCommutator u F data (by
    intro l hl z i hi
    rw [C.lattice_eq] at hl
    obtain ⟨γ,hγ,rfl⟩ := mem_realLattice.mp hl
    simpa only [F,canonicalMultiplier_realImage (cmActionFock_traceOneStarInt E Unit), ahMultiplier] using
      C.chart.automorphy γ hγ z i (lands hi)) n h
  rw [val,ratPhase, ratRiemannForm, RealComplexForm.riemannPhase, coe_fourierChar_eq_exp]
  have realn : realImage ((n : E) • γ) = n • realImage γ := by
    rw [Nat.cast_smul_eq_nsmul]
    exact realImageHom.map_nsmul n γ
  rw [realn, map_nsmul (fockForm (InfinitePlace E × Unit)).riemannForm]
  simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]

end ERH.VacuumDescent.CubicalFibreModel
