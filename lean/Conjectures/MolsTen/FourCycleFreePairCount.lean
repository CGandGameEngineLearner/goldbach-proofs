import Mathlib

theorem Conjectures.MolsTen.FourCycleFreePairCount : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool), (∀ x y : Fin n, adj x y = adj y x) → (∀ x : Fin n, adj x x = false) → (∀ x y : Fin n, x ≠ y → (Finset.univ.filter (fun z => adj x z = true ∧ adj y z = true)).card ≤ 1) → (∑ x : Fin n, (Finset.univ.filter (fun y => adj x y = true)).card * ((Finset.univ.filter (fun y => adj x y = true)).card - 1)) ≤ n * (n - 1) := by
  intro n adj _hsymm _hirr hcommon
  classical
  -- Expand each term as a count of ordered pairs of distinct neighbours.
  have hexpand : ∀ x : Fin n,
      (Finset.univ.filter (fun y => adj x y = true)).card
          * ((Finset.univ.filter (fun y => adj x y = true)).card - 1)
        = ∑ y : Fin n, ∑ z : Fin n,
            (if y ≠ z ∧ adj x y = true ∧ adj x z = true then 1 else 0) := by
    intro x
    set N := Finset.univ.filter (fun y => adj x y = true) with hN
    have hinner : ∀ y : Fin n,
        (∑ z : Fin n, (if y ≠ z ∧ adj x y = true ∧ adj x z = true then 1 else 0))
          = if adj x y = true then N.card - 1 else 0 := by
      intro y
      by_cases hy : adj x y = true
      · rw [if_pos hy]
        have hcong : ∀ z : Fin n,
            (if y ≠ z ∧ adj x y = true ∧ adj x z = true then 1 else 0)
              = if z ∈ N.erase y then 1 else 0 := by
          intro z
          by_cases hz : z ∈ N.erase y
          · rw [Finset.mem_erase] at hz
            have hzN : adj x z = true := by
              have := hz.2
              rw [hN] at this
              exact (Finset.mem_filter.mp this).2
            simp [hz, Ne.symm hz.1, hy, hzN]
          · have hnot : ¬ (y ≠ z ∧ adj x y = true ∧ adj x z = true) := by
              intro h
              apply hz
              rw [Finset.mem_erase]
              exact ⟨Ne.symm h.1, by
                rw [hN]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, h.2.2⟩⟩
            simp [hz, hnot]
        rw [Finset.sum_congr rfl (fun z _ => hcong z), Finset.sum_boole]
        have hyN : y ∈ N := by
          rw [hN]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.card_erase_of_mem hyN, Nat.cast_id]
      · rw [if_neg hy]
        apply Finset.sum_eq_zero
        intro z _
        simp [hy]
    rw [Finset.sum_congr rfl (fun y _ => hinner y)]
    rw [← Finset.sum_filter]
    have hfilter : Finset.univ.filter (fun y => adj x y = true) = N := rfl
    rw [hfilter, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl (fun x _ => hexpand x)]
  -- Swap the order of counting: group by the ordered pair (y, z).
  have hswap : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
        (if y ≠ z ∧ adj x y = true ∧ adj x z = true then 1 else 0))
      = ∑ y : Fin n, ∑ z : Fin n, ∑ x : Fin n,
          (if y ≠ z ∧ adj x y = true ∧ adj x z = true then 1 else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    exact Finset.sum_comm
  rw [hswap]
  have hbound : ∀ y z : Fin n,
      (∑ x : Fin n, (if y ≠ z ∧ adj x y = true ∧ adj x z = true then 1 else 0))
        ≤ if y ≠ z then 1 else 0 := by
    intro y z
    by_cases hyz : y ≠ z
    · rw [if_pos hyz]
      have hcong : ∀ x : Fin n,
          (if y ≠ z ∧ adj x y = true ∧ adj x z = true then 1 else 0)
            = if x ∈ Finset.univ.filter
                (fun w => adj y w = true ∧ adj z w = true) then 1 else 0 := by
        intro x
        by_cases hx : adj x y = true ∧ adj x z = true
        · have hmem : x ∈ Finset.univ.filter
              (fun w => adj y w = true ∧ adj z w = true) := by
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ x, by rw [_hsymm y x]; exact hx.1,
              by rw [_hsymm z x]; exact hx.2⟩
          simp [hyz, hx, hmem]
        · have hnotmem : x ∉ Finset.univ.filter
              (fun w => adj y w = true ∧ adj z w = true) := by
            rw [Finset.mem_filter]
            push_neg
            intro _
            by_contra hcon
            push_neg at hcon
            apply hx
            exact ⟨by rw [← _hsymm y x]; exact hcon.1,
              by rw [← _hsymm z x]; exact hcon.2⟩
          simp [hx, hnotmem]
      rw [Finset.sum_congr rfl (fun x _ => hcong x), Finset.sum_boole,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact hcommon y z hyz
    · rw [if_neg hyz]
      have hzero : (∑ x : Fin n,
          (if y ≠ z ∧ adj x y = true ∧ adj x z = true then 1 else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        simp [hyz]
      omega
  calc (∑ y : Fin n, ∑ z : Fin n, ∑ x : Fin n,
          (if y ≠ z ∧ adj x y = true ∧ adj x z = true then 1 else 0))
      ≤ ∑ y : Fin n, ∑ z : Fin n, (if y ≠ z then 1 else 0) :=
        Finset.sum_le_sum (fun y _ =>
          Finset.sum_le_sum (fun z _ => hbound y z))
    _ = n * (n - 1) := by
        have hrow : ∀ y : Fin n,
            (∑ z : Fin n, (if y ≠ z then 1 else 0)) = n - 1 := by
          intro y
          rw [Finset.sum_boole]
          have hset : Finset.univ.filter (fun z => y ≠ z)
              = Finset.univ.erase y := by
            ext z
            simp [Finset.mem_erase, ne_comm]
          rw [hset, Finset.card_erase_of_mem (Finset.mem_univ y),
            Finset.card_univ, Fintype.card_fin, Nat.cast_id]
        rw [Finset.sum_congr rfl (fun y _ => hrow y), Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]
