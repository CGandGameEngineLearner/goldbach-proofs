import Lib.Shimura.WeakNeron.TorsionPolarization.DualGenerators
import Lib.Shimura.WeakNeron.TorsionPolarization.BasisCombinations

/-! # Testing minors after multiplication by a generating family -/

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace New.WeakNeron.TorsionPolarization.Reconstruction
open CubePerf

variable {Y Z : Scheme.{0}} {κ η ι I J : Type} {L : LineBundle Y κ}
    {M : LineBundle Y η} {B : LineBundle Y ι}

theorem pull_generates (π : Z ⟶ Y) {u : I → Sec L}
    (hu : ∀ x : Y, ∃ k a, x ∈ Y.basicOpen ((u k).f a)) :
    ∀ z : Z, ∃ k a, z ∈ Z.basicOpen ((pullSheafSection π (u k)).f a) := by
  intro z
  obtain ⟨k,a,ha⟩ := hu (π z)
  refine ⟨k,a,?_⟩
  change z ∈ Z.basicOpen ((π.app (L.opens a)).hom ((u k).f a))
  rw [← Scheme.preimage_basicOpen]
  exact ha

theorem isUnit_of_chart {s : Sec L} (i j : κ) {U : Y.Opens} (hi : U ≤ L.opens i)
    (hj : U ≤ L.opens j) (h : IsUnit (coord s j hj)) : IsUnit (coord s i hi) := by
  rw [coord_congr s i j hi hj]
  exact ((transUnit L i j).isUnit.map (rs Y (le_inf hi hj))).mul h

variable (d : I → Sec (M.inv.mul B)) (e : J → Sec (M.mul B)) (z : I → Sec B)

/-- After multiplication by generators of the opposite twist all kernel tests
take values in the same cube of the untwisted line. -/
def TestedCompatible : Prop :=
  ∀ k l v i j (U : Y.Opens) (hi : U ≤ M.opens i) (hj : U ≤ B.opens j),
    twistCoord (e v) i j hi hj * twistCoord (d l) i j hi hj * coord (z k) j hj =
    twistCoord (e v) i j hi hj * twistCoord (d k) i j hi hj * coord (z l) j hj

theorem testedCompatible_iff (he : ∀ x : Y, ∃ v a, x ∈ Y.basicOpen ((e v).f a)) :
    TestedCompatible d e z ↔ Compatible d z := by
  constructor
  · intro h k l i j U hi hj
    let W (a : J × (η × ι)) := Y.basicOpen ((e a.1).f a.2)
    have hW : ⨆ a, W a = ⊤ := by
      apply top_unique
      intro x _
      obtain ⟨v,a,hv⟩ := he x
      exact Opens.mem_iSup.2 ⟨(v,a),hv⟩
    apply eq_of_cover W hW
    intro a
    let V := U ⊓ W a
    let hV : V ≤ U := inf_le_left
    let hVa : V ≤ W a := inf_le_right
    let hi' := hV.trans hi
    let hj' := hV.trans hj
    have hl : W a ≤ (M.mul B).opens a.2 := Y.basicOpen_le _
    have hunit : IsUnit (coord (e a.1) a.2 (hVa.trans hl)) := by
      apply isUnit_of_basicOpen
      exact fun y hy ↦ (mem_basicOpen_rs (hVa.trans hl) _ hy).2 (hVa hy)
    have hcancel := isUnit_of_chart (i,j) a.2 (le_inf hi' hj') (hVa.trans hl) hunit
    have ht := h k l a.1 i j V hi' hj'
    have eq' : twistCoord (d l) i j hi' hj' * coord (z k) j hj' =
        twistCoord (d k) i j hi' hj' * coord (z l) j hj' := by
      apply hcancel.mul_left_cancel
      simpa only [mul_assoc] using ht
    rw [map_mul,map_mul,show rs Y hV (coord (z k) j hj) = _ from rs_rs hj hV _,
      show rs Y hV (coord (z l) j hj) = _ from rs_rs hj hV _,
      show rs Y hV (twistCoord (d l) i j hi hj) = _ from rs_rs _ hV _,
      show rs Y hV (twistCoord (d k) i j hi hj) = _ from rs_rs _ hV _]
    exact (mul_comm ..).trans (eq'.trans (mul_comm ..))
  · intro h k l v i j U hi hj
    linear_combination twistCoord (e v) i j hi hj * h k l i j U hi hj

end New.WeakNeron.TorsionPolarization.Reconstruction
