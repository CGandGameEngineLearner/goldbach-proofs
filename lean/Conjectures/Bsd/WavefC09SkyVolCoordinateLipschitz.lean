import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09SkyVolCoordinateLipschitz :
    (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [S.Laws], ∀ {ι : Type} [Fintype ι] {E' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G}, E'.Lsc → ∀ k k' : ι → ℝ, (∀ i, k i ≤ k' i) → S.vol E' k ≤ S.vol E' k' ∧ S.vol E' k' - S.vol E' k ≤ ∑ i, (k' i - k i) * S.vol (E'.erase i) (Conjectures.Bsd.LowerWaveFV1.verase k' i)) := by
  classical
  intro G a S _
  have hmono : ∀ {ι : Type} [Fintype ι]
      {E' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G}, E'.Lsc →
      ∀ k k' : ι → ℝ, (∀ i, k i ≤ k' i) → S.vol E' k ≤ S.vol E' k' := by
    intro ι hι E' hE k k' hk
    have key : ∀ t : Finset ι, S.vol E' k ≤
        S.vol E' (k + ∑ i ∈ t, atOne i (k' i - k i)) := by
      intro t
      induction t using Finset.induction with
      | empty => simp
      | insert x t hx ih =>
        rw [Finset.sum_insert hx]
        have hsec : (0 : ℝ) ≤
            S.vol E' ((k + ∑ i ∈ t, atOne i (k' i - k i)) +
              atOne x (k' x - k x)) -
            S.vol E' (k + ∑ i ∈ t, atOne i (k' i - k i)) :=
          (Sky.Basic.secant (S := S) hE _ x (sub_nonneg.mpr (hk x))).1
        have heq : k + (atOne x (k' x - k x) +
            ∑ i ∈ t, atOne i (k' i - k i)) =
            (k + ∑ i ∈ t, atOne i (k' i - k i)) +
              atOne x (k' x - k x) := by
          funext j
          simp only [Pi.add_apply]
          ring
        rw [heq]
        linarith [ih, hsec]
    have h := key Finset.univ
    have heq : k + ∑ i ∈ Finset.univ, atOne i (k' i - k i) = k' := by
      funext j
      have hj : (∑ i ∈ Finset.univ, atOne i (k' i - k i)) j =
          k' j - k j := by
        simp [atOne, Finset.sum_apply]
      rw [Pi.add_apply, hj]
      ring
    rwa [heq] at h
  intro ι hι E' hE k k' hk
  have key : ∀ t : Finset ι,
      S.vol E' (k + ∑ i ∈ t, atOne i (k' i - k i)) - S.vol E' k ≤
        ∑ i ∈ t, (k' i - k i) * S.vol (E'.erase i) (verase k' i) := by
    intro t
    induction t using Finset.induction with
    | empty => simp
    | insert x t hx ih =>
      have hwle : ∀ j : ι,
          (k + ∑ i ∈ t, atOne i (k' i - k i)) j ≤ k' j := by
        intro j
        have hsum : (∑ i ∈ t, atOne i (k' i - k i)) j =
            if j ∈ t then k' j - k j else 0 := by
          rw [Finset.sum_apply]
          simp only [atOne]
          exact Finset.sum_ite_eq t j (fun i => k' i - k i)
        by_cases hj : j ∈ t
        · rw [Pi.add_apply, hsum, if_pos hj]
          linarith [hk j]
        · rw [Pi.add_apply, hsum, if_neg hj, add_zero]
          exact hk j
      have hsec := (Sky.Basic.secant (S := S) hE
        (k + ∑ i ∈ t, atOne i (k' i - k i)) x
        (sub_nonneg.mpr (hk x))).2
      have herase : (E'.erase x).Lsc := fun i j => hE i.1 j.1
      have hle2 : S.vol (E'.erase x)
            (verase (k + ∑ i ∈ t, atOne i (k' i - k i)) x) ≤
          S.vol (E'.erase x) (verase k' x) :=
        hmono herase _ _ (fun j => hwle j.1)
      have hbound : (k' x - k x) * S.vol (E'.erase x)
            (verase (k + ∑ i ∈ t, atOne i (k' i - k i)) x) ≤
          (k' x - k x) * S.vol (E'.erase x) (verase k' x) :=
        mul_le_mul_of_nonneg_left hle2 (sub_nonneg.mpr (hk x))
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      have heq : k + (atOne x (k' x - k x) +
          ∑ i ∈ t, atOne i (k' i - k i)) =
          (k + ∑ i ∈ t, atOne i (k' i - k i)) +
            atOne x (k' x - k x) := by
        funext j
        simp only [Pi.add_apply]
        ring
      rw [heq]
      linarith [ih, hsec, hbound]
  have h := key Finset.univ
  have heq : k + ∑ i ∈ Finset.univ, atOne i (k' i - k i) = k' := by
    funext j
    have hj : (∑ i ∈ Finset.univ, atOne i (k' i - k i)) j =
        k' j - k j := by
      simp [atOne, Finset.sum_apply]
    rw [Pi.add_apply, hj]
    ring
  rw [heq] at h
  exact ⟨hmono hE k k' hk, h⟩
