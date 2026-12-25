import Mathlib
import Conjectures.Bsd.ClosureUpperFlatsV1

theorem Conjectures.Bsd.UpperFlatsEucBase012V1 : (Conjectures.Bsd.UpperFlatsV1.EucFlatBase012Prop) := by
  intro hL
  obtain ⟨p, hp⟩ := hL.plane ℚ
  refine ⟨?_, ?_, ⟨p, hp⟩⟩
  · refine ⟨p.pull (fun _ => 0), ?_⟩
    funext x y
    rw [ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.d_pull, hp,
      Subsingleton.elim x y, dist_self, dist_self]
  · refine ⟨p.pull (fun x => WithLp.toLp 2 fun i : Fin 2 => if i = 0 then x 0 else 0), ?_⟩
    funext x y
    rw [ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.d_pull, hp]
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    congr 1
    simp [Fin.sum_univ_two]
