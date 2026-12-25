import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

theorem Conjectures.Bsd.WavebMixReachesDetection :
    (∀ {T : Conjectures.Bsd.SeedEcTower.Tower} {W : Conjectures.Bsd.SeedC03.Coh} {a : ℕ} (M : Conjectures.Bsd.MegaC14C15.Mix T W a) {b : Conjectures.Bsd.MegaC14C15.Mix.Frame a} {Q P : Conjectures.Bsd.SeedEcTower.HMat ℕ} {s : Finset (Conjectures.Bsd.MegaC14C15.Sheet.Back W.G).Arr}, M.Reaches b Q P s → (s.Nonempty ∨ (M.H b Q).full = ⊥) ∧ (∀ U : (Conjectures.Bsd.MegaC14C15.Sheet.Back W.G).Cut, U ≤ (M.H b Q).full → U ≠ ⊥ → ∃ f ∈ s, ¬ U ≤ f.ker ∧ ∀ d m, b.Fits Q d → b.Fits P d → ∀ gs : Conjectures.Bsd.MegaC14C15.GaugeSpec T.E, Conjectures.Bsd.MegaC14C15.LitMult.Adm gs d m → f.map (M.short b Q d m).ker ≤ (M.short b P d m).ker) ∧ (∀ f ∈ s, ∀ d m, b.Fits Q d → b.Fits P d → ∀ gs : Conjectures.Bsd.MegaC14C15.GaugeSpec T.E, Conjectures.Bsd.MegaC14C15.LitMult.Adm gs d m → f.map (M.short b Q d m).ker ≤ (M.short b P d m).ker)) := by
  intro T W a M b Q P s h
  refine ⟨?_, ?_, ?_⟩
  · by_cases hs : s.Nonempty
    · exact Or.inl hs
    · refine Or.inr (h.joint le_rfl ?_)
      rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp
  · intro U hU hne
    have hex : ∃ f ∈ s, ¬ U ≤ f.ker := by
      by_contra hc
      push_neg at hc
      exact hne (h.joint hU hc)
    obtain ⟨f, hf, hker⟩ := hex
    exact ⟨f, hf, hker, fun d m hd1 hd2 gs hadm =>
      h.map_ker hf hd1 hd2 gs hadm⟩
  · intro f hf d m hd1 hd2 gs hadm
    exact h.map_ker hf hd1 hd2 gs hadm
