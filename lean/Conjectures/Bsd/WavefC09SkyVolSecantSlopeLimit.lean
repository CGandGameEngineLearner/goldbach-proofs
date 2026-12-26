import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09SkyVolSecantSlopeLimit :
    (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [S.Laws], ∀ {ι : Type} [Finite ι] {E' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G}, E'.Lsc → ∀ (k : ι → ℝ) (i : ι), ∃ L : ℝ, Filter.Tendsto (fun n : ℕ => (S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i (n : ℝ)) - S.vol E' k) / (n : ℝ)) Filter.atTop (nhds L) ∧ L ≤ S.vol (E'.erase i) (Conjectures.Bsd.LowerWaveFV1.verase k i) ∧ 0 ≤ L ∧ ∀ n : ℕ, (S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i (n : ℝ)) - S.vol E' k) / (n : ℝ) ≤ L) := by
  intro G a S _
  intro ι _ E' hE k i
  have hadd : ∀ (s t : ℝ), k + atOne i s + atOne i t =
      k + atOne i (s + t) := by
    intro s t
    funext j
    by_cases hj : j = i
    · subst hj
      simp [atOne]
      ring
    · simp [atOne, hj]
  have hk0 : k + atOne i (0 : ℝ) = k := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp [atOne]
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
    rw [hk0] at h01
    linarith [h01.1, h01.2]
  set slope : ℕ → ℝ := fun n : ℕ =>
    (S.vol E' (k + atOne i (n : ℝ)) - S.vol E' k) / (n : ℝ) with hslope
  have hslope0 : slope 0 = 0 := by
    simp [hslope]
  have hslope_nonneg : ∀ n : ℕ, 0 ≤ slope n := by
    intro n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · rw [hn, hslope0]
    · have h := (key 0 (n : ℝ) (by positivity)).1
      rw [hk0] at h
      exact div_nonneg (by linarith) (by positivity)
  have hslope_le : ∀ n : ℕ,
      slope n ≤ S.vol (E'.erase i) (verase k i) := by
    intro n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · rw [hn, hslope0]
      exact hV
    · have h := (key 0 (n : ℝ) (by positivity)).2
      rw [hk0] at h
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [hslope]
      simp only []
      rw [div_le_iff₀ hn']
      have h' : S.vol E' (k + atOne i (n : ℝ)) - S.vol E' k ≤
          (n : ℝ) * S.vol (E'.erase i) (verase k i) := by
        have := h
        simpa using this
      linarith [h']
  have hmono_slope : Monotone slope := by
    intro m n hmn
    rcases Nat.eq_zero_or_pos m with hm | hm
    · rw [hm, hslope0]
      exact hslope_nonneg n
    · rcases eq_or_lt_of_le hmn with hmn' | hmn'
      · rw [← hmn']
      · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
        have hn' : (0 : ℝ) < n := by
          exact_mod_cast lt_of_lt_of_le hm hmn
        have hmn'' : (m : ℝ) < n := by exact_mod_cast hmn'
        have hc := Sky.Basic.convex (S := S) hE k i
        have hw : (0 : ℝ) ≤ (m : ℝ) / n := by positivity
        have hw1 : (m : ℝ) / n ≤ 1 := by
          rw [div_le_one hn']
          linarith
        have htwo : S.vol E' (k + atOne i
              (((m : ℝ) / n) * (n : ℝ) + (1 - (m : ℝ) / n) * 0)) ≤
            ((m : ℝ) / n) * S.vol E' (k + atOne i (n : ℝ)) +
              (1 - (m : ℝ) / n) * S.vol E' (k + atOne i (0 : ℝ)) := by
          have h := hc.2 (Set.mem_univ (n : ℝ)) (Set.mem_univ (0 : ℝ)) hw
            (show (0 : ℝ) ≤ 1 - (m : ℝ) / n by linarith)
            (show (m : ℝ) / n + (1 - (m : ℝ) / n) = 1 by ring)
          simpa [smul_eq_mul] using h
        have harg : ((m : ℝ) / n) * (n : ℝ) +
            (1 - (m : ℝ) / n) * 0 = (m : ℝ) := by
          field_simp
          ring
        rw [harg, hk0] at htwo
        have hdiff : S.vol E' (k + atOne i (m : ℝ)) - S.vol E' k ≤
            ((m : ℝ) / n) *
              (S.vol E' (k + atOne i (n : ℝ)) - S.vol E' k) := by
          have e : ((m : ℝ) / n) * S.vol E' (k + atOne i (n : ℝ)) +
              (1 - (m : ℝ) / n) * S.vol E' k - S.vol E' k =
              ((m : ℝ) / n) *
                (S.vol E' (k + atOne i (n : ℝ)) - S.vol E' k) := by ring
          linarith [htwo, e]
        show slope m ≤ slope n
        rw [hslope]
        simp only []
        rw [div_le_iff₀ hm', div_mul_eq_mul_div, le_div_iff₀ hn']
        have hmul := mul_le_mul_of_nonneg_left hdiff
          (le_of_lt hn')
        have e1 : (n : ℝ) * (((m : ℝ) / n) *
            (S.vol E' (k + atOne i (n : ℝ)) - S.vol E' k)) =
            (m : ℝ) * (S.vol E' (k + atOne i (n : ℝ)) -
              S.vol E' k) := by
          field_simp
        nlinarith [hmul, e1, hm', hn']
  have hbdd : BddAbove (Set.range slope) :=
    ⟨S.vol (E'.erase i) (verase k i), fun _ ⟨n, hn⟩ => hn ▸ hslope_le n⟩
  refine ⟨iSup slope, tendsto_atTop_ciSup hmono_slope hbdd,
    ciSup_le hslope_le, ?_,
    fun n => le_ciSup hbdd n⟩
  have h0 := le_ciSup hbdd 0
  rw [hslope0] at h0
  exact h0
