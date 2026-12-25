import Mathlib
import Conjectures.Bsd.ClosureShaStarEuclidGoalV1
import Conjectures.Bsd.ShaStarEuclideanOfFlatsV1.B08Bursa

theorem Conjectures.Bsd.ShaStarEuclideanOfFlatsV1 :
    Conjectures.Bsd.ShaStarEuclidGoalV1.StarEuclideanOfFlatsProp := by
  intro hflats E _ _ _
  obtain ⟨p, hp⟩ := hflats.exists_price (Module.finrank ℝ E)
  let f := (stdOrthonormalBasis ℝ E).repr
  refine ⟨Conjectures.Bsd.ShaStarEuclideanOfFlatsV1.bursaMPrice (p.pull f), fun x y => ?_⟩
  rw [Conjectures.Bsd.ShaStarEuclideanOfFlatsV1.bursaDist, p.d_pull, hp, f.isometry.dist_eq]
