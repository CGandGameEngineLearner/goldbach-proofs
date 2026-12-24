import Mathlib
import Conjectures.Bsd.ClosureExportTowerBridge.BridgeDefs

theorem Conjectures.Bsd.ClosureEctowerRenwidthSelecton : (∀ {ι κ γ δ : Type} {C S : Type} [SetLike S (Quaternion ℝ)] [SubringClass S (Quaternion ℝ)] {K : C → S} {c : ι → C} {d : κ → C} {c' : γ → C} {d' : δ → C} {s : Finset ι} {t : Finset κ} {A : Conjectures.Bsd.SeedEcTower.QMat ι κ} {f : ι → κ} (hf : ∀ i ∈ s, d (f i) = c i), (Conjectures.Bsd.SeedEcTower.QMat.selectOn s f).Graded K c d) := by
  classical
  intro ι κ γ δ C S _ _ K c d _ _ s _ _ f hf
  constructor
  · intro i j h
    rw [Conjectures.Bsd.SeedEcTower.QMat.selectOn_apply] at h
    split at h
    · next h' => exact (hf i h'.1).symm.trans (congrArg d h'.2)
    · exact (h rfl).elim
  · intro i j
    rw [Conjectures.Bsd.SeedEcTower.QMat.selectOn_apply]
    split
    · exact one_mem _
    · exact zero_mem _
