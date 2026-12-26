import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09SkyVolLatticeMonotone :
    (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [S.Laws], ∀ {ι : Type} [Fintype ι] {E' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G}, E'.Lsc → ∀ k k' : ι → ℝ, ((∀ i : ι, k i ≤ k' i) → S.vol E' k ≤ S.vol E' k') ∧ S.vol E' (fun i => min (k i) (k' i)) ≤ min (S.vol E' k) (S.vol E' k') ∧ max (S.vol E' k) (S.vol E' k') ≤ S.vol E' (fun i => max (k i) (k' i)) ∧ |S.vol E' k - S.vol E' k'| ≤ S.vol E' (fun i => max (k i) (k' i)) - S.vol E' (fun i => min (k i) (k' i)) ∧ ∀ k'' : ι → ℝ, (∀ i : ι, k i ≤ k'' i) → (∀ i : ι, k'' i ≤ k' i) → S.vol E' k ≤ S.vol E' k'' ∧ S.vol E' k'' ≤ S.vol E' k') := by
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
  intro ι _ E' hE k k'
  have hmin_le_k : S.vol E' (fun i => min (k i) (k' i)) ≤ S.vol E' k :=
    hmono hE _ _ (fun i => min_le_left (k i) (k' i))
  have hmin_le_k' : S.vol E' (fun i => min (k i) (k' i)) ≤ S.vol E' k' :=
    hmono hE _ _ (fun i => min_le_right (k i) (k' i))
  have hk_le_max : S.vol E' k ≤ S.vol E' (fun i => max (k i) (k' i)) :=
    hmono hE _ _ (fun i => le_max_left (k i) (k' i))
  have hk'_le_max : S.vol E' k' ≤ S.vol E' (fun i => max (k i) (k' i)) :=
    hmono hE _ _ (fun i => le_max_right (k i) (k' i))
  refine ⟨fun hk => hmono hE k k' hk, le_min hmin_le_k hmin_le_k',
    max_le hk_le_max hk'_le_max, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> linarith
  · intro k'' hk1 hk2
    exact ⟨hmono hE k k'' hk1, hmono hE k'' k' hk2⟩
