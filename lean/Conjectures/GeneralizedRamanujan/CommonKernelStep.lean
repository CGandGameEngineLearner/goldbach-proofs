import Mathlib

/-!
# L-generalized-ramanujan-common-kernel-step

Source (fixed revision, EDGE-Public, Volume 4 / `04-temperedness`, paper.md#L242):
https://github.com/LUOLINGc325/EDGE-Public/blob/9eae387a1d9a97f76bf88f0f92381f17e39277b2/papers/function-field-ramanujan-and-reciprocity/04-temperedness/paper.md#L242

Statement formalized here (S5, C3 generic temperedness step):

For a `ℂ`-vector space `V`, an endomorphism `T`, a vector `v`, and a `ℂ`-submodule
`U ⊆ V` with `v ∈ U`, `v ≠ 0`, `U` invariant under `T` (i.e. `T x ∈ U` for all `x ∈ U`),
and some `k : ℕ` with `(T^k) v = 0`, there is a nonzero `w ∈ U` with `T w = 0` that lies
in the cyclic span `span ℂ (range (j ↦ T^j v))`.

Proof: take the least `k` with `T^k v = 0` (exists by hypothesis, and is positive since
`v ≠ 0`). Write `k = m + 1`; then `w := T^m v` is nonzero (minimality), is killed by `T`
(`T w = T^{m+1} v = 0`), lies in `U` (invariance of `U` under `T`, by induction on the
exponent), and lies in the cyclic span (it is itself a member of the orbit).
-/

theorem Conjectures.GeneralizedRamanujan.CommonKernelStep : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V) (v : V) (U : Submodule ℂ V), v ∈ U → v ≠ 0 → (∀ x ∈ U, T x ∈ U) → (∃ k : ℕ, (T^k) v=0) → ∃ w ∈ U, w ≠ 0 ∧ T w=0 ∧ w ∈ Submodule.span ℂ (Set.range fun j : ℕ => (T^j) v)) := by
  intro V _ _ T v U hv hv0 hU hnil
  classical
  -- the orbit of `v` stays inside the `T`-invariant submodule `U`
  have hmem : ∀ j : ℕ, (T^j) v ∈ U := by
    intro j
    induction j with
    | zero => simpa using hv
    | succ j ih =>
        have h1 : (T^(j+1)) v = T ((T^j) v) := by
          rw [pow_succ']
          rfl
        rw [h1]
        exact hU _ ih
  -- least exponent killing `v`
  have hkmin : ∀ j < Nat.find hnil, (T^j) v ≠ 0 := fun j hj => Nat.find_min hnil hj
  have hkspec : (T^(Nat.find hnil)) v = 0 := Nat.find_spec hnil
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Nat.find hnil = m + 1 := by
    have hpos : 0 < Nat.find hnil := by
      rcases Nat.eq_zero_or_pos (Nat.find hnil) with h | h
      · rw [h, pow_zero] at hkspec
        exact absurd hkspec hv0
      · exact h
    exact ⟨Nat.find hnil - 1, by omega⟩
  refine ⟨(T^m) v, hmem m, ?_, ?_, ?_⟩
  · rw [hm] at hkmin
    exact hkmin m (Nat.lt_succ_self m)
  · have h1 : (T^(m+1)) v = T ((T^m) v) := by
      rw [pow_succ']
      rfl
    rw [hm] at hkspec
    rw [h1] at hkspec
    exact hkspec
  · exact Submodule.subset_span (Set.mem_range_self m)
