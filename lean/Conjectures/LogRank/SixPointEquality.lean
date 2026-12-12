import Mathlib

/-- Restores the registered lemma `L-log-rank-six-point-equality`. -/

theorem Conjectures.LogRank.SixPointEquality :
    ∀ A : Finset (Fin 6), A.card = 3 → let L := (Finset.univ : Finset (Fin 6)).powersetCard 3; (L.filter (fun B => (A ∩ B).card ≠ 1 ∧ (A ∩ B).card ≠ 2)).card = 2 ∧ L.card = 20 := by
  set_option maxRecDepth 100000 in
  decide
