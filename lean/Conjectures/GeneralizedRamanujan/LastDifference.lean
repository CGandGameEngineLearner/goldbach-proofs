import Mathlib

/-- Volume 4, S5 (edge-temperedness, C3 generic temperedness), manuscript
`04-temperedness/paper.md#L242`: in a finite nilpotent chain `v, T v, ..., T^k v = 0`
with `v ≠ 0`, the last nonzero iterate `T^j v` (`j < k`) satisfies `T (T^j v) = 0`. -/
theorem Conjectures.GeneralizedRamanujan.LastDifference : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V) (v : V) (k : ℕ), v ≠ 0 → (T^k) v=0 → ∃ j < k, (T^j) v ≠ 0 ∧ T ((T^j) v)=0) := by
  intro V _ _ T v k
  -- Strong induction on the vanishing order `k`.
  refine Nat.strong_induction_on k (fun n ih hv h0 => ?_)
  rcases Nat.eq_zero_or_pos n with hzero | hpos
  · -- `n = 0`: `(T^0) v = v = 0`, contradicting `v ≠ 0`.
    subst hzero
    simp at h0
    exact absurd h0 hv
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hpos).symm⟩
    by_cases hprev : (T^m) v = 0
    · -- The chain already vanishes at step `m`: recurse.
      obtain ⟨j, hj, h1, h2⟩ := ih m (Nat.lt_succ_self m) hv hprev
      exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
    · -- Otherwise `j = m` is the last nonzero iterate.
      refine ⟨m, Nat.lt_succ_self m, hprev, ?_⟩
      have hstep : T ((T ^ m) v) = (T ^ (m + 1)) v := by
        rw [pow_succ', mul_apply_eq_comp]
      rw [hstep]
      exact h0
