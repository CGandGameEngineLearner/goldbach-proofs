import Mathlib
import Conjectures.SampleCompression.LinearVotingUnion.GVCubeFixed

namespace GV

theorem cube (I : Type) [Fintype I] (F : (I → ℝ) → I → ℝ)
    (hF : Continuous F) (hB : ∀ a i, F a i ∈ Set.Icc (0:ℝ) 1) :
    ∃ a, F a = a := by
  let n := Fintype.card I
  let e : I ≃ Fin n := Fintype.equivFin I
  let unpack : (@Cube.unit_cube n) → (I → ℝ) := fun x i => x.val (e i)
  have hc : Continuous unpack := by
    exact continuous_pi fun i => (continuous_apply (e i)).comp (show Continuous (fun x : @Cube.unit_cube n => x.val) from continuous_induced_dom)
  let g : C(@Cube.unit_cube n, @Cube.unit_cube n) :=
    ⟨fun x => ⟨fun j => F (unpack x) (e.symm j),
       fun j => (hB _ (e.symm j)).1, fun j => (hB _ (e.symm j)).2⟩,
     (continuous_pi fun j => (continuous_apply (e.symm j)).comp (hF.comp hc)).subtype_mk _⟩
  obtain ⟨x, hx⟩ := Cube.fixed_point_unit_cube g
  refine ⟨unpack x, ?_⟩
  funext i
  have heq := congrArg (fun a : @Cube.unit_cube n => a.val (e i)) hx
  change F (unpack x) (e.symm (e i)) = unpack x i at heq
  rwa [e.symm_apply_apply] at heq

end GV
