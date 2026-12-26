import Mathlib

theorem Conjectures.GeneralizedRamanujan.DegreeNorm : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] (s : V →+ V) (d b ξ : V) (h : ℕ), 0 < h → (s^[h]) d=d → s ξ=ξ → d+b=s d+ξ → (∑ i ∈ Finset.range h, (s^[i]) b)=h • ξ) := by
  intro V _ s d b ξ h _ hd hx e
  have step (i : ℕ) :
      (s^[i]) d + (s^[i]) b = (s^[i+1]) d + ξ := by
    induction i with
    | zero => exact e
    | succ i ih =>
      have t := congrArg s ih
      rw [map_add, map_add, hx] at t
      simpa only [Function.iterate_succ_apply'] using t
  have aux (n : ℕ) :
      d + (∑ i ∈ Finset.range n, (s^[i]) b) = (s^[n]) d + n • ξ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih, add_right_comm, step, succ_nsmul]
      abel
  exact add_left_cancel (by simpa only [hd] using aux h :
    d + (∑ i ∈ Finset.range h, (s^[i]) b) = d + h • ξ)
