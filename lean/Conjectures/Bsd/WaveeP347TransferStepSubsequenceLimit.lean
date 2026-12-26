import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

theorem Conjectures.Bsd.WaveeP347TransferStepSubsequenceLimit :
    (∀ {s : ℕ → Finset ℕ} {B' : ℕ → Conjectures.Bsd.SeedC03.HMat ℕ} {N : Conjectures.Bsd.SeedC03.Sheet} [N.Length] {Y : ℕ → N.Ob}, Conjectures.Bsd.LowerWaveEV1.TransferStepData s B' N Y → ∀ φ : ℕ → ℕ, StrictMono φ → (⋃ n : ℕ, (s (φ n) : Set ℕ)) = ⋃ n : ℕ, (s n : Set ℕ) ∧ (⋂ n : ℕ, (s (φ n) : Set ℕ)) = (s (φ 0) : Set ℕ) ∧ (Filter.Tendsto (fun n : ℕ => (s (φ n)).card) Filter.atTop Filter.atTop ↔ Filter.Tendsto (fun n : ℕ => (s n).card) Filter.atTop Filter.atTop) ∧ ((∃ N : ℕ, ∀ n : ℕ, N ≤ n → s (φ n) = s (φ N)) ↔ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → s n = s N)) := by
  intro s B' N _ Y h φ hφ
  have hmono : ∀ m n : ℕ, m ≤ n → s m ⊆ s n := by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show m + (k + 1) = (m + k) + 1 from by omega]
      exact ih.trans (h.mono (m + k))
  have hle : ∀ n : ℕ, n ≤ φ n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have hlt : φ n < φ (n + 1) := hφ (by omega)
      omega
  have hcardmono : ∀ m n : ℕ, m ≤ n → (s m).card ≤ (s n).card :=
    fun m n hmn => Finset.card_le_card (hmono m n hmn)
  have htend : ∀ ψ : ℕ → ℕ, Monotone ψ →
      (Filter.Tendsto (fun n : ℕ => (s (ψ n)).card)
          Filter.atTop Filter.atTop ↔
        ∀ B : ℕ, ∃ n : ℕ, B < (s (ψ n)).card) := by
    intro ψ hψ
    constructor
    · intro ht B
      rw [Filter.tendsto_atTop_atTop] at ht
      obtain ⟨i, hi⟩ := ht (B + 1)
      exact ⟨i, by
        have := hi i le_rfl
        omega⟩
    · intro hB
      rw [Filter.tendsto_atTop_atTop]
      intro B
      obtain ⟨n, hn⟩ := hB B
      exact ⟨n, fun m hm => le_trans (le_of_lt hn)
        (hcardmono (ψ n) (ψ m) (hψ hm))⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Finset.mem_coe]
    constructor
    · rintro ⟨n, hx⟩
      exact ⟨φ n, hx⟩
    · rintro ⟨n, hx⟩
      exact ⟨n, hmono n (φ n) (hle n) hx⟩
  · ext x
    simp only [Set.mem_iInter, Finset.mem_coe]
    constructor
    · intro hx
      exact hx 0
    · intro hx n
      exact hmono (φ 0) (φ n) (hφ.monotone (Nat.zero_le n)) hx
  · have h1 : Filter.Tendsto (fun n : ℕ => (s (φ n)).card)
        Filter.atTop Filter.atTop ↔
        ∀ B : ℕ, ∃ n : ℕ, B < (s n).card := by
      constructor
      · intro ht B
        obtain ⟨n, hn⟩ := (htend φ hφ.monotone).mp ht B
        exact ⟨φ n, hn⟩
      · intro hB
        apply (htend φ hφ.monotone).mpr
        intro B
        obtain ⟨n, hn⟩ := hB B
        exact ⟨n, lt_of_lt_of_le hn (hcardmono n (φ n) (hle n))⟩
    have h2 : Filter.Tendsto (fun n : ℕ => (s n).card)
        Filter.atTop Filter.atTop ↔
        ∀ B : ℕ, ∃ n : ℕ, B < (s n).card := by
      constructor
      · intro ht B
        obtain ⟨n, hn⟩ := (htend id monotone_id).mp ht B
        exact ⟨n, hn⟩
      · intro hB
        apply (htend id monotone_id).mpr
        intro B
        obtain ⟨n, hn⟩ := hB B
        exact ⟨n, hn⟩
    exact h1.trans h2.symm
  · constructor
    · rintro ⟨N0, hN0⟩
      refine ⟨φ N0, fun n hn => ?_⟩
      have hnN : N0 ≤ n := le_trans (hle N0) hn
      have hsub1 : s n ⊆ s (φ n) := hmono n (φ n) (hle n)
      have hsub2 : s (φ N0) ⊆ s n := hmono (φ N0) n hn
      have heq : s (φ n) = s (φ N0) := hN0 n hnN
      exact Finset.Subset.antisymm (heq ▸ hsub1) hsub2
    · rintro ⟨N0, hN0⟩
      refine ⟨N0, fun n hn => ?_⟩
      have e1 : s (φ n) = s N0 := hN0 (φ n) (le_trans hn (hle n))
      have e2 : s (φ N0) = s N0 := hN0 (φ N0) (hle N0)
      rw [e1, e2]
