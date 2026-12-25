import Mathlib
import Conjectures.Bsd.ClosureUpperFlatsV1

theorem Conjectures.Bsd.UpperFlatsEucInductionV1 : (Conjectures.Bsd.UpperFlatsV1.EucInductionAssemblyProp) := by
  intro hL hstep
  obtain ⟨p, hp⟩ := hL.plane ℚ
  have h0 : Conjectures.Bsd.UpperFlatsV1.EucFlatOAI 0 := by
    refine ⟨p.pull (fun _ => 0), ?_⟩
    funext x y
    rw [ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.d_pull, hp,
      Subsingleton.elim x y, dist_self, dist_self]
  have h1 : Conjectures.Bsd.UpperFlatsV1.EucFlatOAI 1 := by
    refine ⟨p.pull (fun x => WithLp.toLp 2 fun i : Fin 2 => if i = 0 then x 0 else 0), ?_⟩
    funext x y
    rw [ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.d_pull, hp]
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    congr 1
    simp [Fin.sum_univ_two]
  have h2 : Conjectures.Bsd.UpperFlatsV1.EucFlatOAI 2 := ⟨p, hp⟩
  have hge2 : ∀ m : ℕ, Conjectures.Bsd.UpperFlatsV1.EucFlatOAI (m + 2) := by
    intro m
    induction m with
    | zero => exact h2
    | succ m ih => exact hstep (m + 2) (Nat.le_add_left 2 m) ih
  intro k
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | m + 2 => exact hge2 m
