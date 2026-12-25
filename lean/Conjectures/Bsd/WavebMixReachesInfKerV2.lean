import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1



theorem Conjectures.Bsd.WavebMixReachesInfKerV2 : (∀ {T : Conjectures.Bsd.SeedEcTower.Tower} {W : Conjectures.Bsd.SeedC03.Coh} {a : ℕ} (M : Conjectures.Bsd.MegaC14C15.Mix T W a) {b : Conjectures.Bsd.MegaC14C15.Mix.Frame a} {Q P : Conjectures.Bsd.SeedEcTower.HMat ℕ} {s : Finset (Conjectures.Bsd.MegaC14C15.Sheet.Back W.G).Arr}, M.Reaches b Q P s → (∀ U : (Conjectures.Bsd.MegaC14C15.Sheet.Back W.G).Cut, U ≤ (M.H b Q).full → ((∀ f ∈ s, U ≤ f.ker) ↔ U = ⊥)) ∧ (∀ hsne : s.Nonempty, (M.H b Q).full ⊓ s.inf' hsne (fun f => f.ker) = ⊥ ∧ ∀ U : (Conjectures.Bsd.MegaC14C15.Sheet.Back W.G).Cut, U ≤ s.inf' hsne (fun f => f.ker) ↔ ∀ f ∈ s, U ≤ f.ker)) := by
  intro T W a M b Q P s h
  constructor
  · intro U hu
    exact ⟨h.joint hu, fun e _ _ => e.symm ▸ bot_le⟩
  · intro hs
    refine ⟨h.joint inf_le_left ?_,fun U => Finset.le_inf'_iff _ _⟩
    intro f hf
    exact inf_le_right.trans (Finset.inf'_le _ hf)
