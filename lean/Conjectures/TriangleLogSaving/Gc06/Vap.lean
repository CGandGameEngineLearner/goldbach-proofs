import Conjectures.TriangleLogSaving.Gc06.VapCore
import Conjectures.TriangleLogSaving.Gc06.VapPairs

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GQ03 with original credits.
namespace TileC
open GreenTao Finset Filter Real
open scoped Classical
noncomputable section

theorem vap (l : ℕ) (hl : 1 ≤ l) (α : ℝ) (ha : 0 < α) :
    ∃ ρ c : ℝ, 0 < ρ ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N.Prime → N₀ ≤ N →
      ∀ S : Finset (ZMod N), (∀ x ∈ S, 50*N ≤ 100*x.val ∧ 100*x.val ≤ 51*N) →
        α*N ≤ (S.card:ℝ) →
        c * N^3 ≤ ∑ d : ZMod N, ∑ x : ZMod N, ∑ z : ZMod N,
          if 0 < d.val ∧ ρ*N + (100*l:ℝ)*d.val + z.val ≤ (x.val:ℝ) ∧ prog l S x d ∧ prog l S z d
          then (1:ℝ) else 0 := by
  obtain ⟨ρ, δ, hρ, hδ, K, hk⟩ := vapPairs α ha
  obtain ⟨c, hc, R, hr⟩ := vapCore l hl ρ δ hρ hδ
  refine ⟨ρ, δ*c, hρ, by positivity, max K R, ?_⟩
  intro N _ hn hN S hs hcard
  obtain ⟨E,hE,he⟩ := hk N (by omega) S hcard
  let F (d x z : ZMod N) : ℝ :=
    if 0 < d.val ∧ ρ*N + (100*l:ℝ)*d.val + z.val ≤ (x.val:ℝ) ∧ prog l S x d ∧ prog l S z d
    then 1 else 0
  have pos (d x z : ZMod N) : 0 ≤ F d x z := by unfold F; split <;> norm_num
  have bound (e : ZMod N) (hne : e ∈ E) :
      c*N^2 ≤ ∑ d : ZMod N, ∑ z : ZMod N, F d (z+e) z := by
    refine (hr N hn (by omega) _ (fun z hz => hs z (mem_filter.mp hz).1) (he e hne)).trans ?_
    refine sum_le_sum fun d _ => sum_le_sum fun z _ => ?_
    split
    · rename_i h
      obtain ⟨hd,hv,hp⟩ := h
      have hz := (mem_filter.mp (hp 0 (by simp))).2.2
      simp only [Int.cast_zero, zero_mul, add_zero] at hz
      unfold F
      refine le_of_eq (ite_eq_left ⟨hd, by linarith, ?_, ?_⟩).symm
      · intro j hj
        rw [add_right_comm]
        exact (mem_filter.mp (hp j hj)).2.1
      · exact fun j hj => (mem_filter.mp (hp j hj)).1
    · exact pos _ _ _
  calc
    δ*c*N^3 = δ*N*(c*N^2) := by ring
    _ ≤ (E.card:ℝ)*(c*N^2) := by gcongr
    _ = ∑ _e ∈ E, c*(N:ℝ)^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ e ∈ E, ∑ d : ZMod N, ∑ z : ZMod N, F d (z+e) z := sum_le_sum bound
    _ ≤ ∑ e : ZMod N, ∑ d : ZMod N, ∑ z : ZMod N, F d (z+e) z :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => pos _ _ _
    _ = ∑ d : ZMod N, ∑ x : ZMod N, ∑ z : ZMod N, F d x z := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [sum_comm, sum_comm (f := fun x z => F d x z)]
      exact sum_congr rfl fun z _ => Equiv.sum_comp (Equiv.addLeft z) (fun x => F d x z)

end
end TileC
