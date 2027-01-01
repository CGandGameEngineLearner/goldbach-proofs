import Conjectures.LanglandsBridges.V4SpMinimalPeriodFrobeniusBlockRigidity.Defs
import Conjectures.LanglandsBridges.V24Part7CuspidalSumWithAllMatrixTests
namespace MF
variable {k H L J : Type} [Field k] [Group H] [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]

private noncomputable def matAct (U : H →* Matrix L L k) :
    Representation k H (L → k) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp U

private lemma matSS (U : H →* Matrix L L k)
    (hU : ∀ W : Submodule k (L → k),
      (∀ g x, x ∈ W → (U g).mulVec x ∈ W) →
      ∃ W' : Submodule k (L → k), (∀ g x, x ∈ W' → (U g).mulVec x ∈ W') ∧ IsCompl W W') :
    IsSemisimpleModule (MonoidAlgebra k H) (matAct U).asModule := by
  apply (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp
  constructor
  intro W
  obtain ⟨V,hV,hc⟩ := hU W.toSubmodule (fun g _ hx => W.apply_mem_toSubmodule g hx)
  refine ⟨⟨V, fun g {_} => hV g _⟩, ?_⟩
  exact ⟨disjoint_iff.mpr (Subrepresentation.toSubmodule_injective hc.inf_eq_bot),
    codisjoint_iff.mpr (Subrepresentation.toSubmodule_injective hc.sup_eq_top)⟩

private lemma matTr (U : H →* Matrix L L k) (A : H →* Matrix J J k)
    (htr : ∀ g, Matrix.trace (U g) = Matrix.trace (A g)) (r : MonoidAlgebra k H) :
    LinearMap.trace k (matAct U).asModule (Algebra.lsmul k k (matAct U).asModule r) =
    LinearMap.trace k (matAct A).asModule (Algebra.lsmul k k (matAct A).asModule r) := by
  change LinearMap.trace k (L → k) ((matAct U).asAlgebraHom r) =
    LinearMap.trace k (J → k) ((matAct A).asAlgebraHom r)
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single g z =>
    simp only [Representation.asAlgebraHom_single, map_smul]
    change z • LinearMap.trace k (L → k) (Matrix.toLin' (U g)) =
      z • LinearMap.trace k (J → k) (Matrix.toLin' (A g))
    rw [Matrix.trace_toLin'_eq, Matrix.trace_toLin'_eq, htr]

theorem equivMat [CharZero k] (r : H →* Matrix L L k) (s : H →* Matrix J J k)
    (hr : SS r) (hs : SS s) (ht : ∀ g, (r g).trace = (s g).trace) :
    ∃ (D : Matrix J L k) (E : Matrix L J k),
      D*E=1 ∧ E*D=1 ∧ ∀ g, s g * D = D * r g := by
  let := matSS r hr
  let := matSS s hs
  obtain ⟨e⟩ := CuspidalSteps.trace_equiv k (MonoidAlgebra k H) (matAct r).asModule
    (matAct s).asModule (matTr r s ht)
  let f := (matAct r).asModuleEquiv.symm.trans
    ((e.restrictScalars k).trans (matAct s).asModuleEquiv)
  have hf (g : H) : (Matrix.toLin' (s g)).comp f.toLinearMap =
      f.toLinearMap.comp (Matrix.toLin' (r g)) := by
    apply LinearMap.ext
    intro x
    change matAct s g ((matAct s).asModuleEquiv (e ((matAct r).asModuleEquiv.symm x))) =
      (matAct s).asModuleEquiv (e ((matAct r).asModuleEquiv.symm (matAct r g x)))
    rw [Representation.asModuleEquiv_symm_map_rho, map_smul,
      Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
  refine ⟨LinearMap.toMatrix' f.toLinearMap, LinearMap.toMatrix' f.symm.toLinearMap, ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, show f.toLinearMap.comp f.symm.toLinearMap = LinearMap.id from
      LinearMap.ext (fun x => f.apply_symm_apply x),LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, show f.symm.toLinearMap.comp f.toLinearMap = LinearMap.id from
      LinearMap.ext (fun x => f.symm_apply_apply x),LinearMap.toMatrix'_id]
  · intro g
    simpa only [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin'] using
      congrArg LinearMap.toMatrix' (hf g)
end MF
