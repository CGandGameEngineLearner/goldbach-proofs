import Conjectures.CenterManuscripts.TreeDiameterRatio.Discard

/- Mathematics from Ziyu Neroli, The parity of the diameter of unlabelled trees, Dec 2026. -/

open TreeRatio Filter SimpleGraph

theorem Conjectures.CenterManuscripts.TreeDiameterRatio : (by
  classical
  exact let C := fun (n : ℕ) (b : ℕ) => Nat.card {s : Set (SimpleGraph (Fin n)) | ∃ G : SimpleGraph (Fin n), G.IsTree ∧ G.diam % 2 = b ∧ s = {H | Nonempty (G ≃g H)}}; Filter.Tendsto (fun n => (C n 0 : ℝ) / C n 1) Filter.atTop (nhds 1) ∧ (∀ᶠ n in Filter.atTop, 0 < C n 1)) := by
  classical
  obtain ⟨ρ,h⟩ := critical_exists
  obtain ⟨C,hc⟩ := estimates h
  have hp : 0 < C := by linarith [hc.one]
  exact ratio_of_estimates h.pos (by positivity : 0 ≤ 4*C^3)
    (excess_nn h hc) (weight_mass h.tend) cutoff_tend (total_shift h)
    (small_limit h hc) (excess_limit h hc) (dominate h hc)
