import Mathlib

theorem Conjectures.MolsTen.MooreGraphGirthFiveBound : ∀ (v d : ℕ) (adj : Fin v → Fin v → Bool), 0 < v → (∀ x y : Fin v, adj x y = adj y x) → (∀ x : Fin v, adj x x = false) → (∀ x : Fin v, (Finset.univ.filter (fun y => adj x y = true)).card = d) → (∀ x y : Fin v, adj x y = true → ∀ z : Fin v, ¬ (adj x z = true ∧ adj y z = true)) → (∀ x y : Fin v, x ≠ y → (Finset.univ.filter (fun z => adj x z = true ∧ adj y z = true)).card ≤ 1) → d ^ 2 + 1 ≤ v := by
  intro v d adj hv hsymm hirr hdeg htri hcommon
  classical
  obtain ⟨x0⟩ : Nonempty (Fin v) := ⟨⟨0, hv⟩⟩
  set N : Finset (Fin v) := Finset.univ.filter (fun y => adj x0 y = true) with hN
  set T : Finset (Fin v) := N.biUnion
    (fun y => (Finset.univ.filter (fun z => adj y z = true)).erase x0) with hT
  have hNcard : N.card = d := hdeg x0
  have hx0N : x0 ∉ N := by
    rw [hN]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hirr x0]
    exact Bool.false_ne_true
  have hx0T : x0 ∉ T := by
    rw [hT, Finset.mem_biUnion]
    rintro ⟨y, -, hy⟩
    rw [Finset.mem_erase] at hy
    exact hy.1 rfl
  have hdisjNT : Disjoint N T := by
    rw [Finset.disjoint_left]
    intro z hzN hzT
    rw [hN] at hzN
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hzN
    rw [hT, Finset.mem_biUnion] at hzT
    obtain ⟨y, hyN, hz⟩ := hzT
    rw [hN] at hyN
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyN
    rw [Finset.mem_erase, Finset.mem_filter] at hz
    exact htri x0 y hyN z ⟨hzN, hz.2.2⟩
  have hdisjT : ∀ y1 ∈ N, ∀ y2 ∈ N, y1 ≠ y2 →
      Disjoint ((Finset.univ.filter (fun z => adj y1 z = true)).erase x0)
        ((Finset.univ.filter (fun z => adj y2 z = true)).erase x0) := by
    intro y1 hy1 y2 hy2 hy
    rw [hN] at hy1 hy2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [Finset.mem_erase, Finset.mem_filter] at hz1 hz2
    have hsub : ({x0, z} : Finset (Fin v)) ⊆
        Finset.univ.filter (fun w => adj y1 w = true ∧ adj y2 w = true) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ w, ?_, ?_⟩
      · rcases hw with rfl | rfl
        · rw [hsymm y1 w]; exact hy1
        · exact hz1.2.2
      · rcases hw with rfl | rfl
        · rw [hsymm y2 w]; exact hy2
        · exact hz2.2.2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm hz1.1)] at hle
    have hle1 := hcommon y1 y2 hy
    omega
  have hTcard : T.card = d * (d - 1) := by
    rw [hT, Finset.card_biUnion hdisjT]
    have hpiece : ∀ y ∈ N,
        ((Finset.univ.filter (fun z => adj y z = true)).erase x0).card
          = d - 1 := by
      intro y hy
      rw [hN] at hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hx0mem : x0 ∈ Finset.univ.filter (fun z => adj y z = true) := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ x0, ?_⟩
        rw [hsymm y x0]; exact hy
      rw [Finset.card_erase_of_mem hx0mem, hdeg y]
    rw [Finset.sum_congr rfl hpiece, Finset.sum_const, hNcard, smul_eq_mul]
  have htotal : (insert x0 (N ∪ T)).card = 1 + d + d * (d - 1) := by
    have hx0not : x0 ∉ N ∪ T := by simp [hx0N, hx0T]
    rw [Finset.card_insert_of_notMem hx0not,
      Finset.card_union_of_disjoint hdisjNT, hNcard, hTcard]
    omega
  have hle : (insert x0 (N ∪ T)).card ≤ v := by
    have h := Finset.card_le_card (Finset.subset_univ (insert x0 (N ∪ T)))
    rwa [Finset.card_univ, Fintype.card_fin] at h
  rw [htotal] at hle
  have harith : d ^ 2 + 1 = 1 + d + d * (d - 1) := by
    cases d with
    | zero => simp
    | succ e =>
      simp only [Nat.add_sub_cancel]
      ring
  omega
