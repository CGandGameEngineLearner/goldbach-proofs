import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09SkyVolBlockCoordinateConvex :
    (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [S.Laws], ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {E' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G} {F' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges κ G}, E'.Lsc → F'.Lsc → ∀ (k : ι → ℝ) (l : κ → ℝ) (i : ι), 0 ≤ S.vol F' l → (∀ x y w : ℝ, 0 ≤ w → w ≤ 1 → S.vol (E'.block F') (Sum.elim (k + Conjectures.Bsd.LowerWaveFV1.atOne i (w * x + (1 - w) * y)) l) ≤ w * S.vol (E'.block F') (Sum.elim (k + Conjectures.Bsd.LowerWaveFV1.atOne i x) l) + (1 - w) * S.vol (E'.block F') (Sum.elim (k + Conjectures.Bsd.LowerWaveFV1.atOne i y) l)) ∧ (∀ s t : ℝ, s ≤ t → 0 ≤ S.vol (E'.block F') (Sum.elim (k + Conjectures.Bsd.LowerWaveFV1.atOne i t) l) - S.vol (E'.block F') (Sum.elim (k + Conjectures.Bsd.LowerWaveFV1.atOne i s) l) ∧ S.vol (E'.block F') (Sum.elim (k + Conjectures.Bsd.LowerWaveFV1.atOne i t) l) - S.vol (E'.block F') (Sum.elim (k + Conjectures.Bsd.LowerWaveFV1.atOne i s) l) ≤ (t - s) * (S.vol (E'.erase i) (Conjectures.Bsd.LowerWaveFV1.verase k i) * S.vol F' l)) ∧ ∀ j : κ, 0 ≤ S.vol E' k → ∀ x y w : ℝ, 0 ≤ w → w ≤ 1 → S.vol (E'.block F') (Sum.elim k (l + Conjectures.Bsd.LowerWaveFV1.atOne j (w * x + (1 - w) * y))) ≤ w * S.vol (E'.block F') (Sum.elim k (l + Conjectures.Bsd.LowerWaveFV1.atOne j x)) + (1 - w) * S.vol (E'.block F') (Sum.elim k (l + Conjectures.Bsd.LowerWaveFV1.atOne j y))) := by
  classical
  intro G a S _
  intro ι κ _ _ E' F' hE hF k l i hl
  have htwo : ∀ {μ : Type} [Finite μ]
      {E'' : ProfileEdges μ G} (hE'' : E''.Lsc) (u : μ → ℝ) (j : μ)
      (x y w : ℝ), 0 ≤ w → w ≤ 1 →
      S.vol E'' (u + atOne j (w * x + (1 - w) * y)) ≤
        w * S.vol E'' (u + atOne j x) +
          (1 - w) * S.vol E'' (u + atOne j y) := by
    intro μ _ E'' hE'' u j x y w hw hw1
    have hc := Sky.Basic.convex (S := S) hE'' u j
    have h := hc.2 (Set.mem_univ x) (Set.mem_univ y) hw
      (show (0 : ℝ) ≤ 1 - w by linarith)
      (show w + (1 - w) = 1 by ring)
    simpa [smul_eq_mul] using h
  have hadd : ∀ (s t : ℝ), k + atOne i s + atOne i t =
      k + atOne i (s + t) := by
    intro s t
    funext j
    by_cases hj : j = i
    · subst hj
      simp [atOne]
      ring
    · simp [atOne, hj]
  have hverase : ∀ s : ℝ, verase (k + atOne i s) i = verase k i := by
    intro s
    funext ⟨j, hj⟩
    simp [verase, atOne, hj]
  refine ⟨?_, ?_, ?_⟩
  · intro x y w hw hw1
    rw [Sky.Basic.block (S := S) hE hF _ l,
      Sky.Basic.block (S := S) hE hF _ l,
      Sky.Basic.block (S := S) hE hF _ l]
    have h := mul_le_mul_of_nonneg_right
      (htwo hE k i x y w hw hw1) hl
    have e : (w * S.vol E' (k + atOne i x) +
        (1 - w) * S.vol E' (k + atOne i y)) * S.vol F' l =
        w * (S.vol E' (k + atOne i x) * S.vol F' l) +
          (1 - w) * (S.vol E' (k + atOne i y) * S.vol F' l) := by ring
    linarith [h, e]
  · intro s t hst
    rw [Sky.Basic.block (S := S) hE hF _ l,
      Sky.Basic.block (S := S) hE hF _ l]
    have hsec := Sky.Basic.secant (S := S) hE (k + atOne i s) i
      (sub_nonneg.mpr hst)
    rw [hadd s (t - s), show s + (t - s) = t by ring, hverase s] at hsec
    constructor
    · have h := mul_le_mul_of_nonneg_right hsec.1 hl
      have e : S.vol E' (k + atOne i t) * S.vol F' l -
          S.vol E' (k + atOne i s) * S.vol F' l =
          (S.vol E' (k + atOne i t) - S.vol E' (k + atOne i s)) *
            S.vol F' l := by ring
      rw [e]
      exact mul_nonneg hsec.1 hl
    · have h := mul_le_mul_of_nonneg_right hsec.2 hl
      have e1 : S.vol E' (k + atOne i t) * S.vol F' l -
          S.vol E' (k + atOne i s) * S.vol F' l =
          (S.vol E' (k + atOne i t) - S.vol E' (k + atOne i s)) *
            S.vol F' l := by ring
      have e2 : (t - s) * (S.vol (E'.erase i) (verase k i) *
          S.vol F' l) =
          ((t - s) * S.vol (E'.erase i) (verase k i)) *
            S.vol F' l := by ring
      rw [e1, e2]
      exact h
  · intro j hk x y w hw hw1
    rw [Sky.Basic.block (S := S) hE hF k _,
      Sky.Basic.block (S := S) hE hF k _,
      Sky.Basic.block (S := S) hE hF k _]
    have h := mul_le_mul_of_nonneg_left
      (htwo hF l j x y w hw hw1) hk
    have e : S.vol E' k * (w * S.vol F' (l + atOne j x) +
        (1 - w) * S.vol F' (l + atOne j y)) =
        w * (S.vol E' k * S.vol F' (l + atOne j x)) +
          (1 - w) * (S.vol E' k * S.vol F' (l + atOne j y)) := by ring
    linarith [h, e]
