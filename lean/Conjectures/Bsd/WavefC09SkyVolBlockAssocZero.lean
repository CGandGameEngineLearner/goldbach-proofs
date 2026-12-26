import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09SkyVolBlockAssocZero :
    (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [S.Laws], ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {E' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G} {F' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges κ G} {G' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges μ G}, E'.Lsc → F'.Lsc → G'.Lsc → (∀ (k : ι → ℝ) (l : κ → ℝ) (m : μ → ℝ), S.vol ((E'.block F').block G') (Sum.elim (Sum.elim k l) m) = S.vol E' k * S.vol F' l * S.vol G' m) ∧ (∀ (k : ι → ℝ) (l : κ → ℝ), S.vol (E'.block Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge) (Sum.elim k l) = S.vol E' k * ∏ i, max (l i) 0) ∧ (∀ (l : κ → ℝ) (k : ι → ℝ), S.vol (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge.block E') (Sum.elim l k) = (∏ i, max (l i) 0) * S.vol E' k) ∧ (∀ (k : ι → ℝ) (l : κ → ℝ), (∃ i : κ, l i ≤ 0) → S.vol (E'.block Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge) (Sum.elim k l) = 0)) := by
  classical
  intro G a S _
  have hzero_profile :
      (0 : Conjectures.Bsd.SeedC08.Profile G).Lsc := by
    exact lowerSemicontinuous_const
  have hzero_lsc : ∀ {ι : Type},
      (ProfileEdges.zeroEdge : ProfileEdges ι G).Lsc := by
    intro ι x y
    exact hzero_profile
  have hblock_lsc : ∀ {ι κ : Type} {E' : ProfileEdges ι G}
      {F' : ProfileEdges κ G}, E'.Lsc → F'.Lsc → (E'.block F').Lsc := by
    intro ι κ E' F' hE hF x y
    cases x with
    | inl i =>
      cases y with
      | inl j => exact hE i j
      | inr j => exact hzero_profile
    | inr i =>
      cases y with
      | inl j => exact hzero_profile
      | inr j => exact hF i j
  intro ι κ μ _ _ _ E' F' G' hE hF hG
  refine ⟨fun k l m => ?_, fun k l => ?_, fun l k => ?_,
    fun k l hl => ?_⟩
  · rw [Sky.Basic.block (S := S) (hblock_lsc hE hF) hG
      (Sum.elim k l) m, Sky.Basic.block (S := S) hE hF k l]
  · rw [Sky.Basic.block (S := S) hE hzero_lsc k l,
      Sky.Basic.zero (S := S) l]
  · rw [Sky.Basic.block (S := S) hzero_lsc hE l k,
      Sky.Basic.zero (S := S) l]
  · obtain ⟨i, hi⟩ := hl
    rw [Sky.Basic.block (S := S) hE hzero_lsc k l,
      Sky.Basic.zero (S := S) l]
    have hprod : (∏ i, max (l i) 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_right hi)
    rw [hprod, mul_zero]
