import Conjectures.TriangleLogSaving.Oz03.ZBase

/- Reuse of the erasure proof by bfvx, goldbach-proofs
   98656dae187e2d16de2b341f10edbd4aa48af92e (Apache-2.0).
   Its required lemmas are bundled under separate names so this
   proof checks independently of the new registry entries. -/

/- The bisection argument adapts the strict-subset argument from
   rrnadesuwa's Ou04, goldbach-proofs ff81ac94af31a1074557311bac1b6604cc735c2a,
   Apache-2.0. Here the two cuts are arbitrary small subsets of the domain. -/
namespace OZ03Ext
open PairErasure Finset

private lemma value_on_cut {m : ℕ → ℝ} {U : Finset ℕ} (hu : U ⊆ D) :
    obs U m = (∑ x ∈ D, m x) - 2 * ∑ x ∈ U, m x := by
  have sub : D.filter (fun x => x ∈ U) = U := by
    ext x
    rw [mem_filter, and_iff_right_of_imp (fun hx => hu hx)]
  unfold obs
  rw [← sub, sum_filter, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [sub]
  by_cases h : x ∈ U <;> simp [h]
  ring

private lemma strict_sum {m : ℕ → ℝ} (pm : Pos m) {U V : Finset ℕ}
    (h : U ⊆ V) (hv : V ⊆ D) (ne : U ≠ V) :
    ∑ x ∈ U, m x < ∑ x ∈ V, m x := by
  have hn : (V \ U).Nonempty := sdiff_nonempty.mpr fun t => ne (Subset.antisymm h t)
  have hp : 0 < ∑ x ∈ V \ U, m x :=
    sum_pos (fun x hx => pm x (hv (mem_sdiff.mp hx).1)) hn
  rw [← sum_sdiff h]
  exact lt_add_of_pos_left _ hp

set_option maxRecDepth 8192 in
theorem incompatible {m : ℕ → ℝ} (pm : Pos m) {U V : Finset ℕ}
    (hu : U ⊆ D) (hv : V ⊆ D) (su : U.card ≤ 56) (sv : V.card ≤ 56)
    (ne : U ≠ V) (nc : ¬ ((U ∩ V).Nonempty ∧ ¬ U ⊆ V ∧ ¬ V ⊆ U))
    (z : obs U m = 0) : obs V m ≠ 0 := by
  intro zv
  rw [value_on_cut hu] at z
  rw [value_on_cut hv] at zv
  apply nc
  refine ⟨?_, fun le => ?_, fun ge => ?_⟩
  · by_contra empty
    have ds : Disjoint U V :=
      disjoint_left.mpr fun x hx hy => empty ⟨x, mem_inter.mpr ⟨hx, hy⟩⟩
    have proper : U ∪ V ≠ D := by
      intro eq
      have sz := card_union_le U V
      rw [eq] at sz
      have n : D.card = 171 := card_range _
      omega
    have smaller := strict_sum pm (union_subset hu hv) (Subset.refl D) proper
    rw [sum_union ds] at smaller
    linarith only [smaller, z, zv]
  · linarith only [strict_sum pm le hv ne, z, zv]
  · linarith only [strict_sum pm ge hu ne.symm, z, zv]

set_option maxRecDepth 8192 in
private theorem winners_small : ∀ k ∈ range 42,
    OW02.w k ⊆ D ∧ (OW02.w k).card ≤ 56 := by decide +kernel

lemma win_props {k : ℕ} (hk : k < 42) :
    OW02.w k ⊆ D ∧ (OW02.w k).card ≤ 56 :=
  winners_small k (mem_range.mpr hk)

end OZ03Ext
