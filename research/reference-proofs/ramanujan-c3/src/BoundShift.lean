import Criterion
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η) (p : PlaceLift v)

theorem DualDegreeData.torus_bound (i j : Fin m) :
    ∃ R : ℝ, ∀ a : ℤ, ‖((asGL m).symm (d.element ^ a)).val i j‖ ≤ R := by
  obtain ⟨I,c,h⟩ := D.target.regular i j
  refine ⟨∑ b ∈ I, ‖c b‖,?_⟩
  intro a
  let z := ∏ i, coEval (d.a i) (d.z i)
  have hu (i : Fin r) : ‖(z i : ℂ)‖ = 1 := by
    simp [z,Finset.prod_apply,coEval,norm_prod,norm_zpow,d.unitary]
  have unit (b : Weight r) : ‖(wtEval b (z ^ a) : ℂ)‖ = 1 := by
    simp [wtEval,norm_prod,norm_zpow,hu]
  change ‖((asGL m).symm ((asGL m (D.target.t z)) ^ a)).val i j‖ ≤ _
  rw [← map_zpow, MulEquiv.symm_apply_apply, ← map_zpow]
  specialize h (z ^ a)
  dsimp only at h
  rw [h]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,unit,mul_one,le_refl]

theorem DualDegreeData.unshift_bound (i j : Fin m) :
    ∃ R : ℝ, ∀ w, ‖((d.shift p w)⁻¹).val.val (Pi.single j 1) i‖ ≤ R := by
  obtain ⟨R,h⟩ := d.torus_bound i j
  refine ⟨R,fun w => ?_⟩
  let a := (placeDegree k v : ℤ) * (p.frame.degree w).toAdd
  let g := (asGL m).symm (d.element ^ (-a))
  have he : ((d.shift p w)⁻¹).val = asGL m g := by
    simp [g,zpow_neg,shift,weilValue,a]
  rw [he]
  change ‖(Matrix.mulVec g.val (Pi.single j 1)) i‖ ≤ R
  simpa [Matrix.mulVec_single,g] using h (-a)
