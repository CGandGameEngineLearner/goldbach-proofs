import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1



theorem Conjectures.Bsd.WavebMixRestoresDetection : (∀ {T : Conjectures.Bsd.SeedEcTower.Tower} {W : Conjectures.Bsd.SeedC03.Coh} {a : ℕ} (M : Conjectures.Bsd.MegaC14C15.Mix T W a) (hR : M.Restores) {b : Conjectures.Bsd.MegaC14C15.Mix.Frame a} {Q P D : Conjectures.Bsd.SeedEcTower.HMat ℕ}, b.OK Q → b.OK P → D.Step → D.On b.aux → Conjectures.Bsd.MegaC14C15.hmatInner D b.gram = 0 → P - D ≤ Q → ∃ s : Finset (Conjectures.Bsd.MegaC14C15.Sheet.Back W.G).Arr, M.Reaches b Q P s ∧ (∀ U : (Conjectures.Bsd.MegaC14C15.Sheet.Back W.G).Cut, U ≤ (M.H b Q).full → U ≠ ⊥ → ∃ f ∈ s, ¬ U ≤ f.ker ∧ Conjectures.Bsd.SeedC03.Sheet.Arr.On f (M.H b Q) (M.H b P) ∧ W.Integral (M.obj b P) (M.obj b Q) (Conjectures.Bsd.MegaC14C15.Sheet.arrFront f) ∧ (∀ d m, b.Fits Q d → b.Fits P d → ∀ gs : Conjectures.Bsd.MegaC14C15.GaugeSpec T.E, Conjectures.Bsd.MegaC14C15.LitMult.Adm gs d m → f.map (M.short b Q d m).ker ≤ (M.short b P d m).ker)) ∧ ((M.H b Q).full ≠ ⊥ → s.Nonempty ∧ ∃ f ∈ s, ¬ (M.H b Q).full ≤ f.ker)) := by
  classical
  intro T W a M hR b Q P D hQ hP hD hon orth hle
  obtain ⟨s,h⟩ := hR.reaches hQ hP hD hon orth hle
  have detects {U} (hU : U ≤ (M.H b Q).full) (hne : U ≠ ⊥) : ∃ f ∈ s, ¬ U ≤ f.ker := by
    by_contra! hall
    exact hne (h.joint hU hall)
  refine ⟨s,h,?_,?_⟩
  · intro U hU hne
    obtain ⟨f,hf,hk⟩ := detects hU hne
    exact ⟨f,hf,hk,h.typed hf,h.integral hf,fun _ _ => h.map_ker hf⟩
  · intro hne
    obtain ⟨f,hf,hk⟩ := detects le_rfl hne
    exact ⟨⟨f,hf⟩,f,hf,hk⟩
