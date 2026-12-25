import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

theorem Conjectures.Bsd.WaveeP347TransferStepUnionDecomp :
    (∀ {s : ℕ → Finset ℕ} {B' : ℕ → Conjectures.Bsd.SeedC03.HMat ℕ} {N : Conjectures.Bsd.SeedC03.Sheet} [N.Length] {Y : ℕ → N.Ob}, Conjectures.Bsd.LowerWaveEV1.TransferStepData s B' N Y → (∀ m Nn : ℕ, s (m + Nn) = s m ∪ Finset.biUnion (Finset.range Nn) (fun i => s (m + i + 1) \ s (m + i))) ∧ (∀ m Nn : ℕ, Disjoint (s m) (Finset.biUnion (Finset.range Nn) (fun i => s (m + i + 1) \ s (m + i))) ∧ (Finset.biUnion (Finset.range Nn) (fun i => s (m + i + 1) \ s (m + i))).card = ∑ i ∈ Finset.range Nn, (s (m + i + 1) \ s (m + i)).card) ∧ (∀ m Nn i : ℕ, i < Nn → s (m + i + 1) \ s (m + i) ⊆ s (m + Nn)) ∧ (∀ m i j : ℕ, i < j → Disjoint (s (m + i + 1) \ s (m + i)) (s (m + j + 1) \ s (m + j)))) := by
  intro s B' N _ Y h
  have hmono : ∀ m n : ℕ, m ≤ n → s m ⊆ s n := by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show m + (k + 1) = (m + k) + 1 from by omega]
      exact ih.trans (h.mono (m + k))
  have hpair : ∀ m i j : ℕ, i < j →
      Disjoint (s (m + i + 1) \ s (m + i)) (s (m + j + 1) \ s (m + j)) := by
    intro m i j hij
    rw [Finset.disjoint_left]
    intro x hx hxj
    have hx1 : x ∈ s (m + i + 1) := (Finset.mem_sdiff.mp hx).1
    have hxj' : x ∈ s (m + j) := hmono (m + i + 1) (m + j) (by omega) hx1
    exact (Finset.mem_sdiff.mp hxj).2 hxj'
  refine ⟨?_, ?_, ?_, hpair⟩
  · intro m Nn
    induction Nn with
    | zero => simp
    | succ Nn ih =>
      have hstep : s (m + (Nn + 1)) =
          s (m + Nn) ∪ (s (m + Nn + 1) \ s (m + Nn)) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · intro hx
          by_cases hx0 : x ∈ s (m + Nn)
          · exact Or.inl hx0
          · exact Or.inr ⟨hx, hx0⟩
        · rintro (hx | ⟨hx, -⟩)
          · exact h.mono (m + Nn) hx
          · exact hx
      rw [hstep, Finset.range_add_one, Finset.biUnion_insert]
      nth_rewrite 1 [ih]
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
  · intro m Nn
    constructor
    · rw [Finset.disjoint_left]
      intro x hx hxU
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hxU
      exact (Finset.mem_sdiff.mp hi).2 (hmono m (m + i) (by omega) hx)
    · apply Finset.card_biUnion
      intro i _ j _ hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hpair m i j hlt
      · exact (hpair m j i hgt).symm
  · intro m Nn i hi x hx
    exact hmono (m + i + 1) (m + Nn) (by omega) (Finset.mem_sdiff.mp hx).1
