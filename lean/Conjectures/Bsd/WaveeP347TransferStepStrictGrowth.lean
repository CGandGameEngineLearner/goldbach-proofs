import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

theorem Conjectures.Bsd.WaveeP347TransferStepStrictGrowth :
    (∀ {s : ℕ → Finset ℕ} {B' : ℕ → Conjectures.Bsd.SeedC03.HMat ℕ} {N : Conjectures.Bsd.SeedC03.Sheet} [N.Length] {Y : ℕ → N.Ob}, Conjectures.Bsd.LowerWaveEV1.TransferStepData s B' N Y → ((∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ s n ⊂ s (n + 1)) ↔ Filter.Tendsto (fun n : ℕ => (s n).card) Filter.atTop Filter.atTop) ∧ ((∃ N : ℕ, ∀ n : ℕ, N ≤ n → s (n + 1) = s n) ↔ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → s n = s N) ∧ ∀ m n : ℕ, m ≤ n → s m = s n → ∀ k : ℕ, m ≤ k → k ≤ n → s k = s m) := by
  classical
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
  have hcardmono : ∀ m n : ℕ, m ≤ n → (s m).card ≤ (s n).card :=
    fun m n hmn => Finset.card_le_card (hmono m n hmn)
  have htend : Filter.Tendsto (fun n : ℕ => (s n).card)
        Filter.atTop Filter.atTop ↔
      ∀ B : ℕ, ∃ n : ℕ, B < (s n).card := by
    constructor
    · intro ht B
      rw [Filter.tendsto_atTop_atTop] at ht
      obtain ⟨i, hi⟩ := ht (B + 1)
      exact ⟨i, by have := hi i le_rfl; omega⟩
    · intro hB
      rw [Filter.tendsto_atTop_atTop]
      intro B
      obtain ⟨n, hn⟩ := hB B
      exact ⟨n, fun m hm => le_trans (le_of_lt hn) (hcardmono n m hm)⟩
  have hconst : ∀ N : ℕ, (∀ n : ℕ, N ≤ n → s (n + 1) = s n) →
      ∀ n : ℕ, N ≤ n → s n = s N := by
    intro N hN n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show N + (k + 1) = (N + k) + 1 from by omega,
        hN (N + k) (Nat.le_add_right N k)]
      exact ih (Nat.le_add_right N k)
  refine ⟨?_, ⟨fun ⟨N, hN⟩ => ⟨N, hconst N hN⟩,
    fun ⟨N, hN⟩ => ⟨N, fun n hn => by
      rw [hN (n + 1) (le_trans hn (Nat.le_succ n)), hN n hn]⟩⟩, ?_⟩
  · constructor
    · intro hstrict
      apply htend.mpr
      intro B
      induction B with
      | zero =>
        obtain ⟨n, -, hss⟩ := hstrict 0
        exact ⟨n + 1, by
          have := Finset.card_lt_card hss
          omega⟩
      | succ B ih =>
        obtain ⟨n, hn⟩ := ih
        obtain ⟨m, hm, hss⟩ := hstrict n
        refine ⟨m + 1, ?_⟩
        have h1 := Finset.card_lt_card hss
        have h2 := hcardmono n m hm
        omega
    · intro ht
      by_contra hc
      push_neg at hc
      obtain ⟨N, hN⟩ := hc
      have hstep : ∀ n : ℕ, N ≤ n → s (n + 1) = s n := by
        intro n hn
        by_contra hne
        exact hN n hn (Finset.ssubset_iff_subset_ne.mpr
          ⟨h.mono n, fun he => hne he.symm⟩)
      obtain ⟨n, hn⟩ := htend.mp ht (s N).card
      have hge : (s n).card ≤ (s (max n N)).card :=
        hcardmono n (max n N) (le_max_left n N)
      have heq : s (max n N) = s N :=
        hconst N hstep (max n N) (le_max_right n N)
      have heqcard : (s (max n N)).card = (s N).card :=
        congrArg Finset.card heq
      omega
  · intro m n hmn heq k hmk hkn
    exact Finset.Subset.antisymm
      (heq ▸ hmono k n hkn) (hmono m k hmk)
