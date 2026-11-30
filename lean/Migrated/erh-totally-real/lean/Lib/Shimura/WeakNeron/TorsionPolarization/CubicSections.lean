import Lib.Shimura.WeakNeron.TorsionPolarization.DualGenerators
import Lib.Shimura.WeakNeron.TorsionPolarization.ConstantSections

/-! # Cubic equations in a fixed projective twist -/

noncomputable section

open AlgebraicGeometry CategoryTheory
namespace New.WeakNeron.TorsionPolarization.Reconstruction
open CubePerf

variable {Y Z : Scheme.{0}} {η ι : Type} {M : LineBundle Y η} {B : LineBundle Y ι}

theorem diag_le (B : LineBundle Y ι) {j : ι} {U : Y.Opens} (hj : U ≤ B.opens j) :
    U ≤ (B.pow 3).opens (fun _ ↦ j) := le_iInf fun _ ↦ hj

private theorem tr_cube (j p : ι) {U : Y.Opens} (hj : U ≤ B.opens j) (hp : U ≤ B.opens p) :
    tr (B.pow 3) (fun _ ↦ j) (fun _ ↦ p) (diag_le B hj) (diag_le B hp) = tr B j p hj hp ^ 3 := by
  refine eq_of_ofSection_eq fun A x hx ↦ ?_
  simp only [pow_succ, pow_zero, one_mul, tr, map_mul, Pi.mul_apply, rs, PointFn.ofSection_map _ _ hx,
    ofSection_transUnit (B.pow 3) _ _ (hx.mono (le_inf (diag_le B hj) (diag_le B hp))),
    ofSection_transUnit B j p (hx.mono (le_inf hj hp))]
  simp [LineBundle.pow, pow_succ]

/-- Cancellation of the two opposite line factors leaves a section of the cube.
The equality is valid in every simultaneous local trivialization. -/
theorem exists_cubic_product (e : Sec (M.mul B)) (d : Sec (M.inv.mul B)) (z : Sec B) :
    ∃ a : Sec (B.pow 3), ∀ i j {U : Y.Opens} (hi : U ≤ M.opens i) (hj : U ≤ B.opens j),
      coord a (fun _ ↦ j) (diag_le B hj) =
        twistCoord e i j hi hj * twistCoord d i j hi hj * coord z j hj := by
  let W (a : η × ι) := M.opens a.1 ⊓ B.opens a.2
  let v (a : η × ι) : Γ(Y,W a) :=
    twistCoord e a.1 a.2 (U := W a) inf_le_left inf_le_right *
    twistCoord d a.1 a.2 (U := W a) inf_le_left inf_le_right *
    coord z a.2 (U := W a) inf_le_right
  have hv (a : η × ι) {U : Y.Opens} (ha : U ≤ W a) :
      rs Y ha (v a) =
        twistCoord e a.1 a.2 (ha.trans inf_le_left) (ha.trans inf_le_right) *
        twistCoord d a.1 a.2 (ha.trans inf_le_left) (ha.trans inf_le_right) *
        coord z a.2 (ha.trans inf_le_right) := by
    exact ((rs Y ha).map_mul _ _).trans (congrArg₂ (· * ·)
      (((rs Y ha).map_mul _ _).trans (congrArg₂ (· * ·) (rs_rs _ ha (e.f a)) (rs_rs _ ha (d.f a))))
      (rs_rs _ ha (z.f a.2)))
  obtain ⟨s,hs⟩ := exists_section (M := B.pow 3) W (fun a _ ↦ a.2)
    (fun _ ↦ diag_le B inf_le_right) (M.mul B).cover v (by
      intro a b U ha hb
      let ai := ha.trans inf_le_left
      let bi := hb.trans inf_le_left
      let aj := ha.trans inf_le_right
      let bj := hb.trans inf_le_right
      have he := coord_congr e a b (le_inf ai aj) (le_inf bi bj)
      rw [tr_product (P := M) a.1 b.1 a.2 b.2 ai bi aj bj] at he
      rw [hv a ha, hv b hb, tr_cube a.2 b.2 aj bj, coord_congr z a.2 b.2 aj bj,
        show twistCoord e a.1 a.2 ai aj = _ from he]
      have hd := dual_transport d a.1 b.1 a.2 b.2 ai bi aj bj
      linear_combination (tr B a.2 b.2 aj bj)^2 * twistCoord e b.1 b.2 bi bj * coord z b.2 bj * hd)
  exact ⟨s,fun i j _ hi hj ↦ (rs_rs _ (le_inf hi hj) _).symm.trans <|
    (congrArg (rs Y (le_inf hi hj)) (hs (i,j))).trans (hv (i,j) (le_inf hi hj))⟩

private theorem pull_coord (π : Z ⟶ Y) {L : LineBundle Y ι} (s : Sec L) (i : ι)
    {V : Y.Opens} (hV : V ≤ L.opens i) {U : Z.Opens} (hU : U ≤ π ⁻¹ᵁ V) :
    (π.appLE V U hU).hom (coord s i hV) =
      coord (pullSheafSection π s) i (hU.trans (π.preimage_mono hV)) := by
  change (π.appLE V U hU).hom ((Y.presheaf.map (homOfLE hV).op).hom (s.f i)) =
    (Z.presheaf.map (homOfLE (hU.trans (π.preimage_mono hV))).op).hom
      ((π.app (L.opens i)).hom (s.f i))
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE, ← CommRingCat.comp_apply,
    Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]

/-- The cubic product formula after an arbitrary scalar extension, restricted to
any open in simultaneous inverse-image charts. -/
theorem pull_cubic_product (π : Z ⟶ Y) {e : Sec (M.mul B)} {d : Sec (M.inv.mul B)}
    {z : Sec B} {a : Sec (B.pow 3)}
    (h : ∀ i j {V : Y.Opens} (hi : V ≤ M.opens i) (hj : V ≤ B.opens j),
      coord a (fun _ ↦ j) (diag_le B hj) =
        twistCoord e i j hi hj * twistCoord d i j hi hj * coord z j hj)
    (i : η) (j : ι) {U : Z.Opens} (hi : U ≤ π ⁻¹ᵁ M.opens i) (hj : U ≤ π ⁻¹ᵁ B.opens j) :
    coord (pullSheafSection π a) (fun _ ↦ j) (hj.trans (π.preimage_mono (diag_le B le_rfl))) =
      coord (pullSheafSection π e) (i,j) (le_inf hi hj) *
      coord (pullSheafSection π d) (i,j) (le_inf hi hj) * coord (pullSheafSection π z) j hj := by
  have hU : U ≤ π ⁻¹ᵁ (M.opens i ⊓ B.opens j) := le_inf hi hj
  have eqn := congrArg (π.appLE _ _ hU).hom (h i j inf_le_left inf_le_right)
  simp only [map_mul, twistCoord] at eqn
  exact (pull_coord π a _ _ hU).symm.trans <| eqn.trans <|
    congrArg₂ (· * ·) (congrArg₂ (· * ·) (pull_coord π e _ _ hU) (pull_coord π d _ _ hU))
      (pull_coord π z _ _ hU)

end New.WeakNeron.TorsionPolarization.Reconstruction
