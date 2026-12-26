import Mathlib

theorem Conjectures.MolsTen.WeierstrassProductInequality : ∀ (ι : Type) (s : Finset ι) (a : ι → ℝ), (∀ i ∈ s, 0 ≤ a i) → (∀ i ∈ s, a i ≤ 1) → 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  intro ι s a ha0 ha1
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    have hax0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hax1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
    have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, a i ≤ 1 := fun i hi => ha1 i (Finset.mem_insert_of_mem hi)
    have hih := ih hs0 hs1
    have hprod_nonneg : 0 ≤ ∏ i ∈ s, (1 - a i) :=
      Finset.prod_nonneg fun i hi => by linarith [hs1 i hi]
    have hprod_le : ∏ i ∈ s, (1 - a i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi => by linarith [hs1 i hi]) (fun i hi => by linarith [hs0 i hi])
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hmul : a x * (∏ i ∈ s, (1 - a i)) ≤ a x := by
      have h := mul_le_mul_of_nonneg_left hprod_le hax0
      simpa using h
    nlinarith [hih, hmul, hprod_nonneg, hax0, hax1]
