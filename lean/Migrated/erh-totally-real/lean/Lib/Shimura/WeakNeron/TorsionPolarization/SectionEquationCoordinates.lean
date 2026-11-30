import Lib.Shimura.WeakNeron.TorsionPolarization.BasisCombinations
import Lib.Shimura.WeakNeron.TorsionPolarization.SectionEquations

/-! # Comparing the finite coefficient equations with the section identities -/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace New.WeakNeron.TorsionPolarization.SectionEquations
open CubePerf Reconstruction

variable {Y Z : Scheme} {κ R S : Type} [CommRing R] [CommRing S]
    {N : LineBundle Y κ} {f : Y ⟶ Spec (.of R)} {g : R →+* S}
    {π : Z ⟶ Y} {f' : Z ⟶ Spec (.of S)} {r a t : ℕ}

/-- The kernel of the coordinate matrix consists of the tuples satisfying the actual
geometric section identities over the marked test algebra. -/
theorem mulVec_eq_zero_iff_combine (b : UniversalSectionBasis f N)
    (U : Fin t → Fin r → Fin a → Sec N) (C : Fin t → Fin r → Fin a → Fin b.rank → R)
    (hC : ∀ j l w i, (U j l w).f i = ∑ v, cst f (N.opens i) (C j l w v) * (b.basisSection v).f i)
    (h : IsPullback π f' f (specMap g)) (x : Fin (r*a) → S) :
    ((matrix C).map g).mulVec x = 0 ↔ ∀ (i l : Fin r) (j : Fin t),
      combine f' (fun w ↦ pullSheafSection π (U j l w)) (fun w ↦ x (col r a (i,w))) =
      combine f' (fun w ↦ pullSheafSection π (U j i w)) (fun w ↦ x (col r a (l,w))) := by
  have expand (i l : Fin r) (j : Fin t) :
      combine f' (fun w ↦ pullSheafSection π (U j l w)) (fun w ↦ x (col r a (i,w))) =
      basisEquiv b h (fun v ↦ ∑ w, x (col r a (i,w)) * g (C j l w v)) := by
    have eqn := funext fun w ↦ pull_linear_combination h (hC j l w)
    rw [eqn, combine_combine, basisEquiv_apply]
  rw [mulVec_eq_zero_iff]
  constructor
  · intro eqn i l j
    rw [expand, expand, funext (eqn i l j)]
  · intro eqn i l j v
    exact congrFun ((basisEquiv b h).injective
      ((expand i l j).symm.trans ((eqn i l j).trans (expand l i j)))) v

end New.WeakNeron.TorsionPolarization.SectionEquations
