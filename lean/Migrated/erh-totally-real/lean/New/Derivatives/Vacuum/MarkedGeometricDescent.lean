import New.Derivatives.Vacuum.MarkedFrameEndomorphisms
import New.Derivatives.Vacuum.MarkedPeriodSymmetries

/-! # Bottom descent of the geometric CM frame on the marked theta model

The stage Galois action on the source period lattice is algebraic. Its
conjugate therefore has a rational action on the divisions of 1. These
readings force the calibrated geometric idele class to descend to the bottom
CM field. No choice of an Artin preimage or system of Frobenius lifts occurs.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry New New.Variety NumberField

namespace ERH.VacuumDescent.CubicalFibreModel

variable {K E F : Type} [Field K] [Field E] [CMType E] [W : WeilData E] [Field F]
    [Algebra F E] {η : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}

private theorem idealPoint_eq_of_sub_integral (C : GeometricFibreChart η M E)
    {x y : 𝔸f E} (h : W.α.inv * (x-y) ∈ Ô E) : C.idealPoint x = C.idealPoint y := by
  unfold GeometricFibreChart.idealPoint
  congr 2
  apply torsionClass_eq_iff.mpr
  intro i
  exact mul_sub W.α.inv x y ▸ h

/-- Algebraicity on rational periods gives the action on every adelic label
by simultaneous strong approximation in the two period neighbourhoods. -/
theorem GeometricFibreChart.map_idealPoint_of_rational_periods (C : GeometricFibreChart η M E)
    (g : Gal(E/F)) (φ : (Over.pullback (complexBase η)).obj M.group ⟶
      (Over.pullback (complexBase η)).obj M.group)
    (period : ∀ r : E, C.uniformization.expMap (realImage (fun _ : Unit ↦ r)) ≫ φ =
      C.uniformization.expMap (realImage (fun _ : Unit ↦ g r))) (x : 𝔸f E) :
    C.idealPoint x ≫ φ = C.idealPoint (adeleMap g.toRingHom x) := by
  let T := adeleMap g.toRingHom
  let U : Set (𝔸f E) := {z | W.α.inv * (x-z) ∈ Ô E}
  let V : Set (𝔸f E) := {z | W.α.inv * (T x-T z) ∈ Ô E}
  have hu : IsOpen U := isOpen_Ô.preimage (by fun_prop)
  have hv : IsOpen V := isOpen_Ô.preimage (by dsimp [T]; fun_prop)
  obtain ⟨r,hr,hg⟩ := denseRange_algebraMap_finAdele.exists_mem_open (hu.inter hv)
    (show (U ∩ V).Nonempty from ⟨x,by simp [U,V]⟩)
  have h : C.idealPoint (T x) = C.idealPoint (T (algebraMap E (𝔸f E) r)) :=
    idealPoint_eq_of_sub_integral C hg
  change C.idealPoint x ≫ φ = C.idealPoint (T x)
  rw [idealPoint_eq_of_sub_integral C hr,h,adeleMap_algebraMap,C.idealPoint_rat,C.idealPoint_rat,period]
  rfl

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] [NumberField K]
    (P : Parameters k) (s : ℕ) {D : PrincipalThetaModel K}

/-- The calibrated finite frame on two conjugate CM-marked charts of the
physical model comes from the bottom field up to one principal stage idele. -/
theorem HasMarkedThetaPowers.geometricFrame_descends
    (par : D.line.picClass.ParallelogramLaw)
    (G : GeometricFibreChart η (D.model par) (P.E s))
    (powers : HasMarkedThetaPowers (E := P.E s) D G.uniformization)
    (σ : ℂ ≃+* ℂ) {pe : PlaceEmbedding (P.E s)} [WeilData (WithPlaceEmbedding (P.E s) pe)]
    [ModuleObj (𝓞 (P.E s)) (D.model par).group]
    (B : GeometricFibreChart (σ.toRingHom.comp η) (D.model par) (WithPlaceEmbedding (P.E s) pe))
    (hG : G.IsCMMarked) (hB : B.IsCMMarked) :
    let f := markedPairFrame pe (existsUnique_conjugateTorsionUnit σ G B hG hB).choose
    ∃ (q : (P.E s)ˣ) (b : (𝔸f P.F)ˣ),
      f = principalIdele q * b.map (finAdeleIncl P.F (P.E s)).toMonoidHom := by
  apply exists_bottomFrame_of_periodEndomorphisms σ G B hG hB
  intro g
  obtain ⟨φ,add,period⟩ := powers.exists_galois_endomorphism P s G.lattice_eq par g
  exact ⟨φ,add,G.map_idealPoint_of_rational_periods g φ period⟩

end ERH.VacuumDescent.CubicalFibreModel
