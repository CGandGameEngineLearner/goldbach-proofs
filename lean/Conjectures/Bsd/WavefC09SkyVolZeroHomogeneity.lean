import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09SkyVolZeroHomogeneity :
    (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [S.Laws], (∀ {ι : Type} [Fintype ι] (k : ι → ℝ) {c : ℝ}, 0 ≤ c → S.vol Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge (fun i => c * k i) = c ^ (Fintype.card ι) * S.vol Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge k) ∧ (∀ {ι : Type} [Fintype ι] (c : ℝ), S.vol Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge (fun _ : ι => c) = (max c 0) ^ (Fintype.card ι)) ∧ (∀ {ι : Type} [Fintype ι] [Nonempty ι], S.vol Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge (0 : ι → ℝ) = 0) ∧ (∀ {ι : Type} [Fintype ι] (k k' : ι → ℝ), (∀ i, k i ≤ k' i) → S.vol Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge k ≤ S.vol Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge k')) := by
  classical
  intro G a S _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ι _ k c hc
    rw [Sky.Basic.zero (S := S) (fun i => c * k i),
      Sky.Basic.zero (S := S) k]
    have hmax : ∀ i : ι, max (c * k i) 0 = c * max (k i) 0 := by
      intro i
      rcases le_total (k i) 0 with h | h
      · rw [max_eq_right h, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc h),
          mul_zero]
      · rw [max_eq_left h, max_eq_left (mul_nonneg hc h)]
    rw [Finset.prod_congr rfl (fun i _ => hmax i), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ]
  · intro ι _ c
    rw [Sky.Basic.zero (S := S) (fun _ : ι => c)]
    simp [Finset.prod_const, Finset.card_univ]
  · intro ι _ _
    rw [Sky.Basic.zero (S := S) (0 : ι → ℝ)]
    obtain ⟨i⟩ := ‹Nonempty ι›
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  · intro ι _ k k' hk
    rw [Sky.Basic.zero (S := S) k, Sky.Basic.zero (S := S) k']
    have key : ∀ t : Finset ι, (∏ i ∈ t, max (k i) 0) ≤
        ∏ i ∈ t, max (k' i) 0 := by
      intro t
      induction t using Finset.induction with
      | empty => simp
      | insert x t hx ih =>
        rw [Finset.prod_insert hx, Finset.prod_insert hx]
        apply mul_le_mul (max_le_max (hk x) le_rfl) ih
        · apply Finset.prod_nonneg
          intro i _
          exact le_max_right (k i) 0
        · exact le_max_right (k' x) 0
    exact key Finset.univ
