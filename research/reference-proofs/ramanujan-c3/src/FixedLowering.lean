import RadiusCriterion
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
noncomputable section
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L]

theorem fixed_lowering (u : L ≃ₗ⁅ℂ⁆ L) (hu : Function.Involutive u)
    (e x : L) (he : e ≠ 0) (hn : IsNilpotent (LieAlgebra.ad ℂ L e))
    (hue : u e = e) (hx : ⁅e,⁅e,x⁆⁆ = (-2 : ℂ) • e) :
    ∃ h f, IsSl2Triple h e f ∧ u f = f ∧
      ∀ (v : L ≃ₗ⁅ℂ⁆ L) (z : ℂˣ), Function.Commute v u → v e = (z : ℂ) • e →
        v ⁅e,x⁆ = ⁅e,x⁆ → v f = (↑z⁻¹ : ℂ) • f := by
  let y := (2 : ℂ)⁻¹ • (x + u x)
  have hy : ⁅e,⁅e,y⁆⁆ = (-2 : ℂ) • e := by
    have h := congrArg u hx
    rw [LieEquiv.map_lie,LieEquiv.map_lie,hue,map_smul,hue] at h
    simp only [y,lie_smul,lie_add,hx,h]
    rw [← two_smul ℂ]
    exact inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0) _
  obtain ⟨f,hf⟩ := liftDoubleBracket e y he hn hy
  have rigid := (Conjectures.GeneralizedRamanujan.LoweringRigidity L _ e f hf).2
  have uy : u y = y := by simp [y,hu x,add_comm]
  have uh : u ⁅e,y⁆ = ⁅e,y⁆ := by rw [LieEquiv.map_lie,hue,uy]
  refine ⟨_,f,hf,by simpa using rigid u 1 uh (by simp [hue]),?_⟩
  intro v z hc ve vh
  apply rigid v z _ ve
  have ha : ⁅e,y⁆ = (2 : ℂ)⁻¹ • (⁅e,x⁆ + u ⁅e,x⁆) := by
    rw [LieEquiv.map_lie,hue]
    simp only [y,lie_smul,lie_add]
  rw [ha,map_smul,map_add,hc ⁅e,x⁆,vh]
