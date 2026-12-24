import Conjectures.Cuts.Refute8e28fb178936150f184b229a.Data

namespace KAO
open Finset

lemma coverExtend (i k : ℕ) (l : List ℕ) (T U : Finset ℕ)
    (hsub : T ⊆ U) (hg : ∀ x ∈ T, ∀ y ∈ T, x < y → y ∈ nbr x)
    (hlen : l.length + k ≤ 3) (hc : check k i l U = true) :
    ∃ m : List ℕ, m.length ≤ 3 ∧ prod4 (probe m) (vec i) ≠ 0 ∧
      ∀ x, x ∈ T ∨ x ∈ l → x ∈ m := by
  induction k generalizing l T U with
  | zero =>
    rw [check, Bool.and_eq_true] at hc
    have he : U = ∅ := of_decide_eq_true hc.1
    refine ⟨l, hlen, of_decide_eq_true hc.2, ?_⟩
    intro x hx
    rcases hx with h|h
    · have hu := hsub h
      rw [he] at hu
      exact False.elim (notMem_empty _ hu)
    · exact h
  | succ k ih =>
    rw [check, Bool.and_eq_true] at hc
    by_cases hn : T.Nonempty
    · let x := T.min' hn
      have hx : x ∈ T := min'_mem T hn
      have hnext : T.erase x ⊆ U ∩ nbr x := by
        intro y hy
        obtain ⟨hne,hyt⟩ := mem_erase.mp hy
        have hlt : x < y := lt_of_le_of_ne (min'_le T y hyt) hne.symm
        exact mem_inter.mpr ⟨hsub hyt, hg x hx y hyt hlt⟩
      have hg' : ∀ a ∈ T.erase x, ∀ b ∈ T.erase x, a < b → b ∈ nbr a :=
        fun a ha b hb => hg a (mem_erase.mp ha).2 b (mem_erase.mp hb).2
      have hc' := (of_decide_eq_true hc.2) x (hsub hx)
      obtain ⟨m, hm, hv, hcov⟩ := ih (x :: l) (T.erase x) (U ∩ nbr x)
        hnext hg' (by rw [List.length_cons]; omega) hc'
      refine ⟨m, hm, hv, ?_⟩
      intro y hy
      apply hcov
      rcases hy with h|h
      · by_cases hxy : y = x
        · exact Or.inr (List.mem_cons.mpr (Or.inl hxy))
        · exact Or.inl (mem_erase.mpr ⟨hxy,h⟩)
      · exact Or.inr (List.mem_cons.mpr (Or.inr h))
    · refine ⟨l, by omega, of_decide_eq_true hc.1, ?_⟩
      exact fun x hx => hx.resolve_left fun h => hn ⟨x,h⟩

lemma coverClique (T : Finset ℕ) (hi : T ⊆ I) (hne : T.Nonempty)
    (hg : ∀ i ∈ T, ∀ j ∈ T, i < j → j ∈ nbr i)
    (hc : ∀ i ∈ I, check 3 i [] (nbr i) = true) :
    ∃ i ∈ T, ∃ l : List ℕ, l.length ≤ 3 ∧ prod4 (probe l) (vec i) ≠ 0 ∧
       ∀ j ∈ T, j ≠ i → j ∈ l := by
  let i := T.min' hne
  have hit : i ∈ T := min'_mem T hne
  have hsub : T.erase i ⊆ nbr i := by
    intro j hj
    obtain ⟨hji,hjt⟩ := mem_erase.mp hj
    exact hg i hit j hjt (lt_of_le_of_ne (min'_le T j hjt) hji.symm)
  have hg' : ∀ a ∈ T.erase i, ∀ b ∈ T.erase i, a < b → b ∈ nbr a :=
    fun a ha b hb => hg a (mem_erase.mp ha).2 b (mem_erase.mp hb).2
  obtain ⟨l,hlen,hprod,hcover⟩ := coverExtend i 3 [] (T.erase i) (nbr i)
    hsub hg' (by decide) (hc i (hi hit))
  exact ⟨i,hit,l,hlen,hprod,fun j hj hji => hcover j (Or.inl (mem_erase.mpr ⟨hji,hj⟩))⟩

end KAO
