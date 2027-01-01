import Spherical127
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η) (p : PlaceLift v)

theorem DualDegreeData.center_spectrum (a : ℤ) :
    UnitRoots (d.element ^ a).val := by
  let ρ := (Units.coeHom _).comp (zpowersHom _ d.element)
  have hb : UniformEntries ρ := by
    intro x l
    apply bound_functional (fun w => ρ w x) _ l
    intro i
    choose R hR using d.torus_bound i
    refine ⟨∑ j, R j * ‖x j‖,fun w => ?_⟩
    let g := (asGL m).symm (d.element ^ w.toAdd)
    have e : ρ w = (asGL m g).val := by rw [show asGL m g = _ from
      (asGL m).apply_symm_apply (d.element ^ w.toAdd)];rfl
    rw [e]
    change ‖∑ j, g.val i j * x j‖ ≤ _
    apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum fun j _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hR j w.toAdd) (norm_nonneg _)
  exact fun _ hx _ he => eigen_norm_eq ρ hb (Multiplicative.ofAdd a) hx he

#print axioms DualDegreeData.center_spectrum
