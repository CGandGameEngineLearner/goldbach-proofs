import Mathlib

set_option maxHeartbeats 1700000 in
theorem Conjectures.TriangleLogSaving.Gw01 : (open scoped Classical in
let R := fun (S : Finset ℕ) (d : ℕ) => (S.filter fun x => x+d ∈ S).card
let u := fun (S : Finset ℕ) (i : ℕ) => if i ∈ S then (1:ℤ) else 0
∀ D : ℕ, ∀ S T : Finset ℕ, S ⊆ Finset.Icc 0 D → T ⊆ Finset.Icc 0 D →
  0 ∈ S → D ∈ S → 0 ∈ T → D ∈ T →
  (∀ i ≤ D, u S i + u S (D-i) = u T i + u T (D-i)) →
  ∀ i j : ℕ, i ≤ D → j ≤ D →
  u S i ≠ u T i → (∀ k < i, u S k = u T k) →
  u S (D-j) ≠ u T j → (∀ k < j, u S (D-k) = u T k) →
  i+j < D ∧ (∀ d : ℕ, D-(i+j) < d → R S d = R T d) ∧
  (R S (D-(i+j)) : ℤ) - R T (D-(i+j)) =
    (u S i - u T i) * (u S (D-j) - u T j)) := by
  classical
  intro R u D S T hs ht _ _ _ _ symm i j hi hj ni fi nj fj
  have bi : 2*i < D := by
    by_contra h
    have hd := symm i hi
    rcases (show D-i < i ∨ D-i = i by omega) with hd'|hd'
    · have := fi _ hd'
      omega
    · rw [hd'] at hd
      omega
  have bj : 2*j < D := by
    by_contra h
    have hd := symm j hj
    rcases (show D-j < j ∨ D-j = j by omega) with hd'|hd'
    · have := fj _ hd'
      rw [Nat.sub_sub_self hj] at this
      omega
    · rw [hd'] at hd nj
      omega
  have extR (U : Finset ℕ) (h : U ⊆ Finset.Icc 0 D) (d : ℕ) :
      (R U d : ℤ) = ∑ k ∈ Finset.range (D-d+1), u U k * u U (k+d) := by
    have he : U.filter (fun k => k+d ∈ U) =
        (Finset.range (D-d+1)).filter (fun k => k ∈ U ∧ k+d ∈ U) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun z => ⟨by have := (Finset.mem_Icc.mp (h z.2)).2; omega,z⟩, And.right⟩
    unfold R
    rw [he, ← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro k _
    by_cases a : k ∈ U <;> by_cases b : k+d ∈ U <;> simp [u,a,b]
  let A := fun k => u S k - u T k
  let B := fun k => u S (D-k) - u T k
  have dif (d : ℕ) (hd : d ≤ D) :
      (R S d : ℤ) - R T d = ∑ k ∈ Finset.range (D-d+1), A k * B (D-d-k) := by
    rw [extR S hs, extR T ht]
    let q := fun k => A k * u T (D-d-k)
    have qe : ∑ k ∈ Finset.range (D-d+1), (q k - q (D-d-k)) = 0 := by
      rw [Finset.sum_sub_distrib]
      have hm := Finset.sum_range_reflect q (D-d+1)
      simp only [Nat.add_sub_cancel] at hm
      exact sub_eq_zero.mpr hm.symm
    rw [← Finset.sum_sub_distrib]
    conv_rhs => rw [← add_zero (∑ k ∈ Finset.range (D-d+1), A k * B (D-d-k)), ← qe]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_range] at hk
    have hz := symm (D-d-k) (by omega)
    rw [show D-(D-d-k)=k+d by omega] at hz
    unfold q A B
    rw [show D-(D-d-k)=k+d by omega, show D-d-(D-d-k)=k by omega]
    linear_combination u T k * hz
  refine ⟨by omega, ?_, ?_⟩
  · intro d hd
    by_cases h : d ≤ D
    · apply Int.ofNat_inj.mp
      apply sub_eq_zero.mp
      rw [dif d h]
      apply Finset.sum_eq_zero
      intro k hk
      simp only [Finset.mem_range] at hk
      by_cases a : k < i
      · simp [A, fi k a]
      · unfold B
        rw [fj (D-d-k) (by omega), sub_self, mul_zero]
    · have emp (U : Finset ℕ) (hu : U ⊆ Finset.Icc 0 D) : R U d = 0 := by
        unfold R
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro k hk
        have := (Finset.mem_Icc.mp (hu (Finset.mem_filter.mp hk).2)).2
        omega
      rw [emp S hs, emp T ht]
  · rw [dif _ (by omega), Nat.sub_sub_self (show i+j ≤ D by omega), Finset.sum_eq_single i]
    · rw [show i+j-i=j by omega]
    · intro k hk hne
      simp only [Finset.mem_range] at hk
      by_cases a : k < i
      · simp [A, fi k a]
      · unfold B
        rw [fj _ (show i+j-k < j by omega), sub_self, mul_zero]
    · intro h
      exact (h (Finset.mem_range.mpr (by omega))).elim
