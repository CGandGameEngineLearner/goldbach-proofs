import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09SkyVolEraseFactorBound :
    (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [S.Laws], ∀ {ι : Type} [Finite ι] {E' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G}, E'.Lsc → ∀ (k : ι → ℝ) (i : ι), S.vol E' k ≤ max (k i) 0 * S.vol (E'.erase i) (Conjectures.Bsd.LowerWaveFV1.verase k i) ∧ 0 ≤ S.vol (E'.erase i) (Conjectures.Bsd.LowerWaveFV1.verase k i) ∧ (k i ≤ 0 → S.vol E' k ≤ 0) ∧ (S.vol (E'.erase i) (Conjectures.Bsd.LowerWaveFV1.verase k i) = 0 → S.vol E' k ≤ 0) ∧ ∀ t : ℝ, 0 ≤ t → S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i t) ≤ max (k i + t) 0 * S.vol (E'.erase i) (Conjectures.Bsd.LowerWaveFV1.verase k i)) := by
  classical
  intro G a S _
  intro ι _ E' hE k i
  have hadd : ∀ (u : ι → ℝ) (s t : ℝ),
      u + atOne i s + atOne i t = u + atOne i (s + t) := by
    intro u s t
    funext j
    by_cases hj : j = i
    · subst hj
      simp [atOne]
      ring
    · simp [atOne, hj]
  have hk0 : ∀ u : ι → ℝ, u + atOne i (0 : ℝ) = u := by
    intro u
    funext j
    by_cases hj : j = i
    · subst hj
      simp [atOne]
    · simp [atOne, hj]
  have hverase : ∀ (u : ι → ℝ) (s : ℝ),
      verase (u + atOne i s) i = verase u i := by
    intro u s
    funext ⟨j, hj⟩
    simp [verase, atOne, hj]
  have hcoord : ∀ (u : ι → ℝ) (s : ℝ), (u + atOne i s) i = u i + s := by
    intro u s
    simp [atOne]
  have hV : 0 ≤ S.vol (E'.erase i) (verase k i) := by
    have hsec := Sky.Basic.secant (S := S) hE k i (show (0:ℝ) ≤ 1 by norm_num)
    linarith [hsec.1, hsec.2]
  have hmain : ∀ u : ι → ℝ,
      S.vol E' u ≤ max (u i) 0 * S.vol (E'.erase i) (verase u i) := by
    intro u
    by_cases hu : 0 ≤ u i
    · have hbase : S.vol E' (u + atOne i (-(u i))) ≤ 0 := by
        haveI := Fintype.ofFinite ι
        have h := Sky.Basic.bound (S := S) hE (u + atOne i (-(u i)))
        have hprod : (∏ j, max ((u + atOne i (-(u i))) j) 0) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          rw [hcoord]
          simp
        rwa [hprod] at h
      have hsec := Sky.Basic.secant (S := S) hE (u + atOne i (-(u i))) i hu
      rw [hadd u (-(u i)) (u i), show -(u i) + u i = 0 by ring, hk0,
        hverase] at hsec
      rw [max_eq_left hu]
      linarith [hsec.2, hbase]
    · push_neg at hu
      haveI := Fintype.ofFinite ι
      have h := Sky.Basic.bound (S := S) hE u
      have hprod : (∏ j, max (u j) 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_right (le_of_lt hu))
      rw [hprod] at h
      rw [max_eq_right (le_of_lt hu), zero_mul]
      exact h
  refine ⟨hmain k, hV, ?_, ?_, ?_⟩
  · intro hi
    have h := hmain k
    rw [max_eq_right hi, zero_mul] at h
    exact h
  · intro hzero
    have h := hmain k
    rw [hzero, mul_zero] at h
    exact h
  · intro t ht
    have h := hmain (k + atOne i t)
    rw [hcoord, hverase] at h
    exact h
