import Lib.Shimura.WeakNeron.TorsionPolarization.KernelRepresentatives
import Lib.Shimura.WeakNeron.TorsionPolarization.CubicSections
import Lib.Shimura.WeakNeron.TorsionPolarization.CubicKernel
import Lib.Shimura.WeakNeron.TorsionPolarization.GeneratorFrameColumns
import Lib.Shimura.WeakNeron.TorsionPolarization.SectionEquationCoordinates

/-! # The section matrix from generators of the two opposite twists -/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits
namespace New.WeakNeron.TorsionPolarization.Reconstruction
open CubePerf SectionEquations

variable {Y : Scheme.{0}} {η ι R : Type} [CommRing R]

/-- Given generators of the two opposite twists and universal bases for the twist
and its cube, the cubic equations present the sections of the original line
over every test ring, in the original chart convention. -/
def sectionMatrix_of_twisted_generators (f : Y ⟶ Spec (.of R)) (M : LineBundle Y η)
    (B : LineBundle Y ι) {r t : ℕ} (d : Fin r → Sec (M.inv.mul B)) (e : Fin t → Sec (M.mul B))
    (hd : ∀ x : Y, ∃ i a, x ∈ Y.basicOpen ((d i).f a))
    (he : ∀ x : Y, ∃ i a, x ∈ Y.basicOpen ((e i).f a))
    (b : UniversalSectionBasis f B) (b₃ : UniversalSectionBasis f (B.pow 3)) : SectionMatrix f M := by
  classical
  choose A hA using fun (v : Fin t) (k : Fin r) (w : Fin b.rank) ↦
    exists_cubic_product (e v) (d k) (b.basisSection w)
  choose C hC using fun v k w ↦ base_coefficients b₃ (A v k w)
  refine ⟨r*b.rank, r*(r*(t*b₃.rank)), matrix C, Fin r × (η × ι), domain d, fun a ↦ a.2.1,
    fun a ↦ (domain_le d a).trans inf_le_left, domain_cover d hd, frameColumn d b, ?_⟩
  intro S _ g Z π f' h
  let D (k : Fin r) : Sec ((M.pull π).inv.mul (B.pull π)) := pullSheafSection π (d k)
  let F (v : Fin t) : Sec ((M.pull π).mul (B.pull π)) := pullSheafSection π (e v)
  let A' (v : Fin t) (k : Fin r) (w : Fin b.rank) := pullSheafSection π (A v k w)
  let b' (w : Fin b.rank) := pullSheafSection π (b.basisSection w)
  let hδ (j : ι) := π.preimage_mono (diag_le B (j := j) le_rfl)
  have hA' (v k w i j) (U : Z.Opens) (hi : U ≤ (M.pull π).opens i) (hj : U ≤ (B.pull π).opens j) :
      coord (A' v k w) (fun _ ↦ j) (hj.trans (hδ j)) =
        twistCoord (F v) i j hi hj * twistCoord (D k) i j hi hj * coord (b' w) j hj :=
    pull_cubic_product π (hA v k w) i j hi hj
  have ht (x : Fin (r*b.rank) → S) :
      ((matrix C).map g).mulVec x = 0 ↔ Compatible D (blockSections b h x) :=
    (mulVec_eq_zero_iff_combine b₃ A C hC h x).trans <|
      (combine_cubic_iff f' D F b' A' (fun j _ ↦ j) hδ hA' (fun k w ↦ x (col r b.rank (k,w)))).trans
        (testedCompatible_iff D F _ (pull_generates π he))
  obtain ⟨E,hE⟩ := exists_kernel_equiv b h D (pull_generates π hd) _ ht
  exact ⟨E,fun v a ↦ frameColumn_eval d b h v.1 (E v) (hE v) a⟩

end New.WeakNeron.TorsionPolarization.Reconstruction
