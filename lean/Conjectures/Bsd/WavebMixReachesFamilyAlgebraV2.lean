import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

theorem Conjectures.Bsd.WavebMixReachesFamilyAlgebraV2 :
    (∀ {T : Conjectures.Bsd.SeedEcTower.Tower} {W : Conjectures.Bsd.SeedC03.Coh} {a : ℕ} (M : Conjectures.Bsd.MegaC14C15.Mix T W a) {b : Conjectures.Bsd.MegaC14C15.Mix.Frame a} {Q P : Conjectures.Bsd.SeedEcTower.HMat ℕ} {s : Finset (Conjectures.Bsd.MegaC14C15.Sheet.Back W.G).Arr}, M.Reaches b Q P s → (s = ∅ → (M.H b Q).full = ⊥) ∧ ((M.H b Q).full ≠ ⊥ → s.Nonempty) ∧ (∀ t u : Finset (Conjectures.Bsd.MegaC14C15.Sheet.Back W.G).Arr, M.Reaches b Q P t → (∀ f, f ∈ u ↔ f ∈ s ∨ f ∈ t) → M.Reaches b Q P u) ∧ (∀ t : Finset (Conjectures.Bsd.MegaC14C15.Sheet.Back W.G).Arr, t ⊆ s → (∀ U : (Conjectures.Bsd.MegaC14C15.Sheet.Back W.G).Cut, U ≤ (M.H b Q).full → (∀ f ∈ t, U ≤ f.ker) → U = ⊥) → M.Reaches b Q P t)) := by
  intro T W a M b Q P s h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hs
    apply h.joint le_rfl
    rw [hs]
    simp
  · intro hfull
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    exact hfull (h.joint le_rfl (by rw [hempty]; simp))
  · intro t u ht hu
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro f hf
      rcases (hu f).mp hf with hf | hf
      · exact h.typed hf
      · exact ht.typed hf
    · intro f hf
      rcases (hu f).mp hf with hf | hf
      · exact h.integral hf
      · exact ht.integral hf
    · intro f d m hf hd1 hd2 gs hadm
      rcases (hu f).mp hf with hf | hf
      · exact h.map_ker hf hd1 hd2 gs hadm
      · exact ht.map_ker hf hd1 hd2 gs hadm
    · intro U hU hker
      exact h.joint hU (fun f hf => hker f ((hu f).mpr (Or.inl hf)))
  · intro t hts hj
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro f hf
      exact h.typed (hts hf)
    · intro f hf
      exact h.integral (hts hf)
    · intro f d m hf hd1 hd2 gs hadm
      exact h.map_ker (hts hf) hd1 hd2 gs hadm
    · intro U hU hker
      exact hj U hU hker
