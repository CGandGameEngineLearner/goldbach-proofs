import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

theorem Conjectures.Bsd.WaveeP347PairedMarksWeight :
    (∀ (p q : Finset Conjectures.Bsd.LowerWaveEV1.PairedPos) (A : Conjectures.Bsd.SeedC03.HMat ℕ), (∀ x : ℕ, x ∈ Conjectures.Bsd.LowerWaveEV1.pairedMarks p ↔ (∃ y ∈ p, y.a = x) ∨ ∃ y ∈ p, y.b = x) ∧ (Conjectures.Bsd.LowerWaveEV1.pairedMarks p).card ≤ 2 * p.card ∧ (∀ hd : Disjoint p q, Conjectures.Bsd.LowerWaveEV1.pairedMarks (p.disjUnion q hd) = Conjectures.Bsd.LowerWaveEV1.pairedMarks p ∪ Conjectures.Bsd.LowerWaveEV1.pairedMarks q) ∧ (p ⊆ q → Conjectures.Bsd.LowerWaveEV1.pairedMarks p ⊆ Conjectures.Bsd.LowerWaveEV1.pairedMarks q) ∧ (∀ y ∈ p, Conjectures.Bsd.SeedC03.color y.b = Conjectures.Bsd.SeedC03.Color.M) ∧ (∀ y : Conjectures.Bsd.LowerWaveEV1.PairedPos, Conjectures.Bsd.LowerWaveEV1.pairedMarks (@Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq _)) y ∅) = {y.a, y.b} ∧ (Conjectures.Bsd.LowerWaveEV1.pairedMarks (@Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq _)) y ∅)).card = 2 ∧ y.a ∈ Conjectures.Bsd.LowerWaveEV1.pairedMarks (@Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq _)) y ∅) ∧ y.b ∈ Conjectures.Bsd.LowerWaveEV1.pairedMarks (@Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq _)) y ∅)) ∧ Conjectures.Bsd.LowerWaveEV1.pairedMarks ∅ = ∅ ∧ Conjectures.Bsd.LowerWaveEV1.pairedWeight ∅ A = 1 ∧ (∀ y : Conjectures.Bsd.LowerWaveEV1.PairedPos, y ∉ p → Conjectures.Bsd.LowerWaveEV1.pairedWeight (@Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq _)) y p) A = (A.diagonal y.b + A.diagonal y.a) * Conjectures.Bsd.LowerWaveEV1.pairedWeight p A) ∧ (∀ hd : Disjoint p q, Conjectures.Bsd.LowerWaveEV1.pairedWeight (p.disjUnion q hd) A = Conjectures.Bsd.LowerWaveEV1.pairedWeight p A * Conjectures.Bsd.LowerWaveEV1.pairedWeight q A) ∧ ((∀ y ∈ p, 0 < A.diagonal y.b + A.diagonal y.a) → 0 < Conjectures.Bsd.LowerWaveEV1.pairedWeight p A) ∧ ((∀ y ∈ p, 0 ≤ A.diagonal y.b + A.diagonal y.a) → 0 ≤ Conjectures.Bsd.LowerWaveEV1.pairedWeight p A) ∧ (∀ C : ℝ, 0 ≤ C → (∀ y ∈ p, 0 ≤ A.diagonal y.b + A.diagonal y.a) → (∀ y ∈ p, A.diagonal y.b + A.diagonal y.a ≤ C) → Conjectures.Bsd.LowerWaveEV1.pairedWeight p A ≤ C ^ p.card) ∧ ∀ A' : Conjectures.Bsd.SeedC03.HMat ℕ, A' ∈ Conjectures.Bsd.LowerWaveEV1.pairedHigh p ↔ (A' - (100 : ℝ) • Conjectures.Bsd.SeedC03.HMat.diagId (Conjectures.Bsd.LowerWaveEV1.pairedMarks p)).PosDefOn (Conjectures.Bsd.LowerWaveEV1.pairedMarks p)) := by
  letI : DecidableEq Conjectures.Bsd.LowerWaveEV1.PairedPos :=
    Classical.decEq _
  intro p q A
  have hmem : ∀ (u : Finset Conjectures.Bsd.LowerWaveEV1.PairedPos)
      (x : ℕ), x ∈ Conjectures.Bsd.LowerWaveEV1.pairedMarks u ↔
      (∃ y ∈ u, y.a = x) ∨ ∃ y ∈ u, y.b = x := by
    intro u x
    unfold Conjectures.Bsd.LowerWaveEV1.pairedMarks
    simp [Finset.mem_union, Finset.mem_image]
  have hbound : ∀ (u : Finset Conjectures.Bsd.LowerWaveEV1.PairedPos)
      (C : ℝ), 0 ≤ C →
      (∀ y ∈ u, 0 ≤ A.diagonal y.b + A.diagonal y.a) →
      (∀ y ∈ u, A.diagonal y.b + A.diagonal y.a ≤ C) →
      Conjectures.Bsd.LowerWaveEV1.pairedWeight u A ≤ C ^ u.card := by
    intro u
    induction u using Finset.induction with
    | empty =>
      intro C _ _ _
      simp [Conjectures.Bsd.LowerWaveEV1.pairedWeight]
    | insert y u hy ih =>
      intro C hC hnonneg hle
      have hprod : Conjectures.Bsd.LowerWaveEV1.pairedWeight
          (insert y u) A =
          (A.diagonal y.b + A.diagonal y.a) *
            Conjectures.Bsd.LowerWaveEV1.pairedWeight u A := by
        unfold Conjectures.Bsd.LowerWaveEV1.pairedWeight
        rw [Finset.prod_insert hy]
      rw [hprod, Finset.card_insert_of_notMem hy, pow_succ]
      have h1 : A.diagonal y.b + A.diagonal y.a ≤ C :=
        hle y (Finset.mem_insert_self y u)
      have h2 : Conjectures.Bsd.LowerWaveEV1.pairedWeight u A ≤
          C ^ u.card :=
        ih C hC (fun z hz => hnonneg z (Finset.mem_insert_of_mem hz))
          (fun z hz => hle z (Finset.mem_insert_of_mem hz))
      have h3 : 0 ≤ Conjectures.Bsd.LowerWaveEV1.pairedWeight u A := by
        unfold Conjectures.Bsd.LowerWaveEV1.pairedWeight
        exact Finset.prod_nonneg (fun z hz =>
          hnonneg z (Finset.mem_insert_of_mem hz))
      have h4 : 0 ≤ A.diagonal y.b + A.diagonal y.a :=
        hnonneg y (Finset.mem_insert_self y u)
      calc (A.diagonal y.b + A.diagonal y.a) *
            Conjectures.Bsd.LowerWaveEV1.pairedWeight u A
          ≤ C * C ^ u.card :=
            mul_le_mul h1 h2 h3 hC
        _ = C ^ u.card * C := by ring
  refine ⟨fun x => hmem p x, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · unfold Conjectures.Bsd.LowerWaveEV1.pairedMarks
    have h1 := Finset.card_union_le (p.image
      Conjectures.Bsd.LowerWaveEV1.PairedPos.a)
      (p.image Conjectures.Bsd.LowerWaveEV1.PairedPos.b)
    have h2 := Finset.card_image_le (s := p)
      (f := Conjectures.Bsd.LowerWaveEV1.PairedPos.a)
    have h3 := Finset.card_image_le (s := p)
      (f := Conjectures.Bsd.LowerWaveEV1.PairedPos.b)
    omega
  · intro hd
    ext x
    rw [hmem, Finset.mem_union, hmem, hmem]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · rcases Finset.mem_disjUnion.mp hy with hy | hy
        · exact Or.inl (Or.inl ⟨y, hy, rfl⟩)
        · exact Or.inr (Or.inl ⟨y, hy, rfl⟩)
      · rcases Finset.mem_disjUnion.mp hy with hy | hy
        · exact Or.inl (Or.inr ⟨y, hy, rfl⟩)
        · exact Or.inr (Or.inr ⟨y, hy, rfl⟩)
    · rintro ((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) |
        (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩))
      · exact Or.inl ⟨y, Finset.mem_disjUnion.mpr (Or.inl hy), rfl⟩
      · exact Or.inr ⟨y, Finset.mem_disjUnion.mpr (Or.inl hy), rfl⟩
      · exact Or.inl ⟨y, Finset.mem_disjUnion.mpr (Or.inr hy), rfl⟩
      · exact Or.inr ⟨y, Finset.mem_disjUnion.mpr (Or.inr hy), rfl⟩
  · intro hpq x hx
    rw [hmem] at hx ⊢
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact Or.inl ⟨y, hpq hy, rfl⟩
    · exact Or.inr ⟨y, hpq hy, rfl⟩
  · intro y hy
    exact y.color_b
  · intro y
    have hsing : Conjectures.Bsd.LowerWaveEV1.pairedMarks (insert y ∅) =
        {y.a, y.b} := by
      ext x
      rw [hmem]
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false,
        Finset.mem_singleton]
      constructor
      · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
        · rw [hz]; exact Or.inl rfl
        · rw [hz]; exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact Or.inl ⟨y, rfl, rfl⟩
        · exact Or.inr ⟨y, rfl, rfl⟩
    refine ⟨hsing, ?_, ?_, ?_⟩
    · rw [hsing, Finset.card_pair y.ne]
    · rw [hsing]; simp
    · rw [hsing]; simp
  · simp [Conjectures.Bsd.LowerWaveEV1.pairedMarks]
  · simp [Conjectures.Bsd.LowerWaveEV1.pairedWeight]
  · intro y hy
    unfold Conjectures.Bsd.LowerWaveEV1.pairedWeight
    rw [Finset.prod_insert hy]
  · intro hd
    unfold Conjectures.Bsd.LowerWaveEV1.pairedWeight
    rw [Finset.prod_disjUnion]
  · intro hpos
    unfold Conjectures.Bsd.LowerWaveEV1.pairedWeight
    exact Finset.prod_pos hpos
  · intro hnonneg
    unfold Conjectures.Bsd.LowerWaveEV1.pairedWeight
    exact Finset.prod_nonneg hnonneg
  · intro C hC hnonneg hle
    exact hbound p C hC hnonneg hle
  · intro A'
    rfl
