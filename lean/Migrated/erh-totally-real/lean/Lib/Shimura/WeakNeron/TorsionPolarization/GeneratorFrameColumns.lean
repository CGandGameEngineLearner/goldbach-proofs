import Lib.Shimura.WeakNeron.TorsionPolarization.BasisCombinations
import Lib.Shimura.WeakNeron.TorsionPolarization.DualGenerators
import Lib.Shimura.WeakNeron.TorsionPolarization.SectionEquations

/-! # Local columns of the matrix presentation of global sections
On the open where a specified generator of the twisted dual is a frame, its
block of the kernel vector determines the section by division by that generator.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
namespace New.WeakNeron.TorsionPolarization.Reconstruction
open CubePerf SectionEquations

variable {Y Z : Scheme.{0}} {η ι : Type} {M : LineBundle Y η} {B : LineBundle Y ι}
    {R S : Type} [CommRing R] [CommRing S] {f : Y ⟶ Spec (.of R)} {r : ℕ}
    (d : Fin r → Sec (M.inv.mul B)) (basis : UniversalSectionBasis f B)

/-- Column of the universal evaluation formula on a generator chart. -/
def frameColumn (v : Fin (r*basis.rank)) (a : Fin r × (η × ι)) : Γ(Y,domain d a) :=
  let iw := (col r basis.rank).symm v
  if iw.1 = a.1 then
    coord (basis.basisSection iw.2) a.2.2 ((domain_le d a).trans inf_le_right) * ↑(frameUnit d a)⁻¹
  else 0

private theorem pull_coord {N : LineBundle Y ι} (π : Z ⟶ Y) (s : Sec N) (i : ι) {U : Y.Opens}
    (hi : U ≤ N.opens i) :
    coord (pullSheafSection π s) i (π.preimage_mono hi) = (π.app U).hom (coord s i hi) :=
  congrArg (fun q ↦ q.hom (s.f i)) (π.naturality (homOfLE hi).op).symm

/-- On the actual preimage of the generator open, the local matrix columns evaluate the
represented section after arbitrary base change. -/
theorem frameColumn_eval {g : R →+* S} {π : Z ⟶ Y} {f' : Z ⟶ Spec (.of S)}
    (h : IsPullback π f' f (specMap g)) (x : Fin (r*basis.rank) → S) (s : Sec (M.pull π))
    (rep : Represents (M := M.pull π) (B := B.pull π) (fun l ↦ pullSheafSection π (d l))
      (fun i ↦ basisEquiv basis h (fun w ↦ x (col r basis.rank (i,w)))) s) (a : Fin r × (η × ι)) :
    coord s a.2.1 (π.preimage_mono ((domain_le d a).trans inf_le_left)) =
      ∑ v, cst f' (π ⁻¹ᵁ domain d a) (x v) * (π.app (domain d a)).hom (frameColumn d basis v a) := by
  classical
  let W := domain d a
  let hM : W ≤ M.opens a.2.1 := (domain_le d a).trans inf_le_left
  let hB : W ≤ B.opens a.2.2 := (domain_le d a).trans inf_le_right
  let φ := (π.app W).hom
  let v (w : Fin basis.rank) := coord (basis.basisSection w) a.2.2 hB
  let u := frameUnit d a
  have hp := rep a.1 a.2.1 a.2.2 (π ⁻¹ᵁ W) (π.preimage_mono hM) (π.preimage_mono hB)
  have hu : twistCoord (P := (M.pull π).inv) (B := B.pull π) (pullSheafSection π (d a.1)) a.2.1 a.2.2 (π.preimage_mono hM)
      (π.preimage_mono hB) = φ u.val := pull_coord π (d a.1) a.2 (domain_le d a)
  rw [hu] at hp
  let z (w : Fin (r*basis.rank)) := cst f' (π ⁻¹ᵁ W) (x w)
  have sumEq : coord s a.2.1 (π.preimage_mono hM) * φ u.val =
      ∑ w, z (col r basis.rank (a.1,w)) * φ (v w) := by
    refine hp.trans ((coord_combine f' (fun w ↦ pullSheafSection π (basis.basisSection w))
      (fun w ↦ x (col r basis.rank (a.1,w))) a.2.2 (π.preimage_mono hB)).trans ?_)
    exact Finset.sum_congr rfl fun w _ ↦ congrArg (z (col r basis.rank (a.1,w)) * ·)
      (pull_coord π (basis.basisSection w) a.2.2 hB)
  change coord s a.2.1 (π.preimage_mono hM) = ∑ w, z w * φ (frameColumn d basis w a)
  calc
    _ = (∑ w, z (col r basis.rank (a.1,w)) * φ (v w)) * φ (↑u⁻¹) := by
      rw [← sumEq,mul_assoc,← map_mul,Units.mul_inv,map_one,mul_one]
    _ = ∑ w, z (col r basis.rank (a.1,w)) * φ (v w * ↑u⁻¹) := by
      simp only [Finset.sum_mul,map_mul,mul_assoc]
    _ = _ := by
      simpa only [frameColumn,apply_ite φ,map_zero,v,u] using
        (sum_supported a.1 z (fun w ↦ φ (v w * ↑u⁻¹))).symm

end New.WeakNeron.TorsionPolarization.Reconstruction
