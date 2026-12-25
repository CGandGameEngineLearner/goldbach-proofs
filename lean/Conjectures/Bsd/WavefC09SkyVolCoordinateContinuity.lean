import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09SkyVolCoordinateContinuity :
    (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [S.Laws], ∀ {ι : Type} [Fintype ι] {E' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G}, E'.Lsc → ∀ (k : ι → ℝ) (i : ι), (∀ s t : ℝ, s ≤ t → 0 ≤ S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i t) - S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i s) ∧ S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i t) - S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i s) ≤ (t - s) * S.vol (E'.erase i) (Conjectures.Bsd.LowerWaveFV1.verase k i)) ∧ 0 ≤ S.vol (E'.erase i) (Conjectures.Bsd.LowerWaveFV1.verase k i) ∧ (∀ s t : ℝ, dist (S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i t)) (S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i s)) ≤ S.vol (E'.erase i) (Conjectures.Bsd.LowerWaveFV1.verase k i) * dist t s) ∧ Continuous (fun t : ℝ => S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i t))) := by
  classical
  intro G a S _ ι _ E' hE k i
  have hadd : ∀ (s t : ℝ), k + atOne i s + atOne i t = k + atOne i (s + t) := by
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
  have key : ∀ s t : ℝ, s ≤ t →
      0 ≤ S.vol E' (k + atOne i t) - S.vol E' (k + atOne i s) ∧
      S.vol E' (k + atOne i t) - S.vol E' (k + atOne i s) ≤
        (t - s) * S.vol (E'.erase i) (verase k i) := by
    intro s t hst
    have hsec := Sky.Basic.secant (S := S) hE (k + atOne i s) i
      (sub_nonneg.mpr hst)
    rw [hadd s (t - s), show s + (t - s) = t by ring, hverase s] at hsec
    exact hsec
  have hV : 0 ≤ S.vol (E'.erase i) (verase k i) := by
    have h01 := key 0 1 (by norm_num)
    linarith [h01.1, h01.2]
  have hdist : ∀ s t : ℝ,
      dist (S.vol E' (k + atOne i t)) (S.vol E' (k + atOne i s)) ≤
        S.vol (E'.erase i) (verase k i) * dist t s := by
    intro s t
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total s t with hst | hst
    · have hk := key s t hst
      rw [abs_of_nonneg (by linarith [hk.1]),
        abs_of_nonneg (sub_nonneg.mpr hst), mul_comm]
      exact hk.2
    · have hk := key t s hst
      rw [abs_of_nonpos (by linarith [hk.1]),
        abs_of_nonpos (by linarith [hst] : t - s ≤ 0)]
      have hneg : -(S.vol E' (k + atOne i t) - S.vol E' (k + atOne i s)) =
          S.vol E' (k + atOne i s) - S.vol E' (k + atOne i t) := by ring
      rw [hneg]
      have hmul : S.vol (E'.erase i) (verase k i) * -(t - s) =
          (s - t) * S.vol (E'.erase i) (verase k i) := by ring
      rw [hmul]
      exact hk.2
  refine ⟨key, hV, hdist, ?_⟩
  rw [continuous_iff_continuousAt]
  intro s
  have hbound : ∀ t : ℝ,
      ‖S.vol E' (k + atOne i t) - S.vol E' (k + atOne i s)‖ ≤
        S.vol (E'.erase i) (verase k i) * |t - s| := by
    intro t
    rw [Real.norm_eq_abs]
    have hd := hdist s t
    rwa [Real.dist_eq, Real.dist_eq] at hd
  have hlim : Filter.Tendsto
      (fun t : ℝ => S.vol (E'.erase i) (verase k i) * |t - s|)
      (nhds s) (nhds 0) := by
    have h1 : Filter.Tendsto (fun t : ℝ => |t - s|) (nhds s) (nhds 0) := by
      have hca : ContinuousAt (fun t : ℝ => |t - s|) s :=
        (continuousAt_id.sub continuousAt_const).abs
      simpa [ContinuousAt] using hca
    simpa using h1.const_mul (S.vol (E'.erase i) (verase k i))
  have h0 := squeeze_zero_norm hbound hlim
  have hadd' := h0.add_const (S.vol E' (k + atOne i s))
  simpa [ContinuousAt] using hadd'
