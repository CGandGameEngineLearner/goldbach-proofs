import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

open Conjectures.Bsd.LowerWaveEV1
open scoped Quaternion

theorem Conjectures.Bsd.WaveeP347OriPlaceDiag :
    (∀ (e f g : Conjectures.Bsd.C06StageSig.Face) (i : ℕ), Conjectures.Bsd.LowerWaveEV1.oriPlacePerm e f e.a = f.a ∧ Conjectures.Bsd.LowerWaveEV1.oriPlacePerm e f e.b = f.b ∧ (i ≠ e.a → i ≠ e.b → Conjectures.Bsd.LowerWaveEV1.oriPlacePerm e f i = i) ∧ Conjectures.Bsd.LowerWaveEV1.oriPlacePerm e e i = i ∧ (Conjectures.Bsd.LowerWaveEV1.oriPlacePerm e f i = f.a ∨ Conjectures.Bsd.LowerWaveEV1.oriPlacePerm e f i = f.b ∨ Conjectures.Bsd.LowerWaveEV1.oriPlacePerm e f i = i) ∧ (∀ j, j = e.a ∨ j = e.b → Conjectures.Bsd.LowerWaveEV1.oriPlacePerm e f j = f.a ∨ Conjectures.Bsd.LowerWaveEV1.oriPlacePerm e f j = f.b) ∧ (i ≠ f.a → i ≠ f.b → Conjectures.Bsd.LowerWaveEV1.oriPlacePerm f g (Conjectures.Bsd.LowerWaveEV1.oriPlacePerm e f i) = Conjectures.Bsd.LowerWaveEV1.oriPlacePerm e g i) ∧ (∀ {ι : Type} (A B : Conjectures.Bsd.SeedC03.HMat ι) (c : ℝ) (s : Finset ι), Conjectures.Bsd.LowerWaveEV1.hmatDiag (0 : Conjectures.Bsd.SeedC03.HMat ι) ∧ Conjectures.Bsd.LowerWaveEV1.hmatDiag (Conjectures.Bsd.SeedC03.HMat.diagId s) ∧ (Conjectures.Bsd.LowerWaveEV1.hmatDiag A → Conjectures.Bsd.LowerWaveEV1.hmatDiag B → Conjectures.Bsd.LowerWaveEV1.hmatDiag (A + B)) ∧ (Conjectures.Bsd.LowerWaveEV1.hmatDiag A → Conjectures.Bsd.LowerWaveEV1.hmatDiag B → Conjectures.Bsd.LowerWaveEV1.hmatDiag (A - B)) ∧ (Conjectures.Bsd.LowerWaveEV1.hmatDiag A → Conjectures.Bsd.LowerWaveEV1.hmatDiag (c • A)) ∧ (Conjectures.Bsd.LowerWaveEV1.hmatDiag A → Conjectures.Bsd.LowerWaveEV1.hmatDiag (-A)) ∧ (Conjectures.Bsd.LowerWaveEV1.hmatDiag A ↔ ∀ i j, i ≠ j → A i j = 0) ∧ ((∀ k ∈ s, (Conjectures.Bsd.SeedC03.HMat.diagId s).diagonal k = 1) ∧ (∀ k : ι, k ∉ s → (Conjectures.Bsd.SeedC03.HMat.diagId s).diagonal k = 0)))) := by
  classical
  intro e f g i
  have hplace : ∀ (u v : Conjectures.Bsd.C06StageSig.Face) (j : ℕ),
      oriPlacePerm u v j = if j = u.a then v.a
        else if j = u.b then v.b else j := fun u v j => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hplace, if_pos rfl]
  · rw [hplace, if_neg (Ne.symm e.ne), if_pos rfl]
  · intro h1 h2
    rw [hplace, if_neg h1, if_neg h2]
  · rw [hplace]
    by_cases h1 : i = e.a
    · rw [if_pos h1, h1]
    · by_cases h2 : i = e.b
      · rw [if_neg h1, if_pos h2, h2]
      · rw [if_neg h1, if_neg h2]
  · rw [hplace]
    by_cases h1 : i = e.a
    · rw [if_pos h1]; exact Or.inl rfl
    · by_cases h2 : i = e.b
      · rw [if_neg h1, if_pos h2]; exact Or.inr (Or.inl rfl)
      · rw [if_neg h1, if_neg h2]; exact Or.inr (Or.inr rfl)
  · intro j hj
    rcases hj with rfl | rfl
    · rw [hplace, if_pos rfl]; exact Or.inl rfl
    · rw [hplace, if_neg (Ne.symm e.ne), if_pos rfl]
      exact Or.inr rfl
  · intro hfa hfb
    rw [hplace e f i]
    by_cases h1 : i = e.a
    · rw [if_pos h1, hplace f g f.a, if_pos rfl, hplace e g i, if_pos h1]
    · by_cases h2 : i = e.b
      · rw [if_neg h1, if_pos h2, hplace f g f.b,
          if_neg (Ne.symm f.ne), if_pos rfl, hplace e g i, if_neg h1,
          if_pos h2]
      · rw [if_neg h1, if_neg h2, hplace f g i, if_neg hfa, if_neg hfb,
          hplace e g i, if_neg h1, if_neg h2]
  · intro ι A B c s
    have hdiagId : ∀ (t : Finset ι) (j k : ι),
        (Conjectures.Bsd.SeedC03.HMat.diagId t) j k
          = if j ∈ t then (if j = k then 1 else 0) else 0 := by
      intro t j k
      by_cases hj : j ∈ t <;> by_cases hjk : j = k <;>
        simp [Conjectures.Bsd.SeedC03.HMat.diagId,
        Conjectures.Bsd.SeedC03.QMat.diagId, hj, hjk]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j k _
      rfl
    · intro j k hjk
      rw [hdiagId]
      by_cases hj : j ∈ s
      · rw [if_pos hj, if_neg hjk]
      · rw [if_neg hj]
    · intro hA hB j k hjk
      show A j k + B j k = 0
      rw [hA hjk, hB hjk]
      simp
    · intro hA hB j k hjk
      show A j k - B j k = 0
      rw [hA hjk, hB hjk]
      simp
    · intro hA j k hjk
      show c • A j k = 0
      rw [hA hjk]
      simp
    · intro hA j k hjk
      show (-A) j k = 0
      have : (-A) j k = -A j k := rfl
      rw [this, hA hjk]
      simp
    · constructor
      · intro h j k hjk
        exact h hjk
      · intro h j k hjk
        exact h j k hjk
    · constructor
      · intro k hk
        show ((Conjectures.Bsd.SeedC03.HMat.diagId s) k k).re = 1
        rw [hdiagId, if_pos hk, if_pos rfl]
        simp
      · intro k hk
        show ((Conjectures.Bsd.SeedC03.HMat.diagId s) k k).re = 0
        rw [hdiagId, if_neg hk]
        simp
