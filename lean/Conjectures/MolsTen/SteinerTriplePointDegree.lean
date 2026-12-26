import Mathlib

theorem Conjectures.MolsTen.SteinerTriplePointDegree : ∀ (α : Type) [Fintype α] [DecidableEq α] (blocks : Finset (Finset α)) (p : α), (∀ B ∈ blocks, B.card = 3) → (∀ x y : α, x ≠ y → ∃! B : Finset α, B ∈ blocks ∧ x ∈ B ∧ y ∈ B) → 2 * (blocks.filter (fun B => p ∈ B)).card + 1 = Fintype.card α := by
  intro α _ _ blocks p hcard hpair
  classical
  set S := blocks.filter (fun B => p ∈ B) with hS
  have hunion : S.biUnion (fun B => B.erase p) = Finset.univ.erase p := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ,
      true_and, hS, Finset.mem_filter]
    constructor
    · rintro ⟨B, ⟨hB, hpB⟩, hxne, hxB⟩
      exact ⟨hxne, trivial⟩
    · intro ⟨hxne, _⟩
      obtain ⟨B, ⟨hB, hpB, hxB⟩, _⟩ := hpair p x (Ne.symm hxne)
      exact ⟨B, ⟨hB, hpB⟩, hxne, hxB⟩
  have hdisj : ∀ B ∈ S, ∀ C ∈ S, B ≠ C →
      Disjoint (B.erase p) (C.erase p) := by
    intro B hB C hC hne
    simp only [hS, Finset.mem_filter] at hB hC
    rw [Finset.disjoint_left]
    intro x hxB hxC
    simp only [Finset.mem_erase] at hxB hxC
    obtain ⟨D, _, huniq⟩ := hpair p x (Ne.symm hxB.1)
    have hBD : B = D := huniq B ⟨hB.1, hB.2, hxB.2⟩
    have hCD : C = D := huniq C ⟨hC.1, hC.2, hxC.2⟩
    exact hne (hBD.trans hCD.symm)
  have hcount : (S.biUnion (fun B => B.erase p)).card
      = ∑ B ∈ S, (B.erase p).card := Finset.card_biUnion hdisj
  rw [hunion] at hcount
  have herase : ∀ B ∈ S, (B.erase p).card = 2 := by
    intro B hB
    simp only [hS, Finset.mem_filter] at hB
    rw [Finset.card_erase_of_mem hB.2, hcard B hB.1]
  rw [Finset.sum_congr rfl herase, Finset.sum_const, smul_eq_mul] at hcount
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨p⟩
  have huniv : (Finset.univ.erase p).card = Fintype.card α - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ]
  rw [huniv] at hcount
  omega
