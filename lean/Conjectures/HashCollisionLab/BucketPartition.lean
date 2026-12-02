import Mathlib

/-- Restores the registered lemma `L-hash-collision-lab-bucket-partition`. -/

theorem Conjectures.HashCollisionLab.BucketPartition :
    ∀ (n m : ℕ) (h : Fin n → Fin m), let size := fun y : Fin m => (Finset.univ.filter (fun x : Fin n => h x = y)).card; Finset.sum Finset.univ size = n := by
  intro n m h
  dsimp only
  have hfib := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
    (f := h) (fun x _ => Finset.mem_univ (h x))
  simpa using hfib.symm
