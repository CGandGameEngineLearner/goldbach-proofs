import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

theorem Conjectures.Bsd.WaveeP347TransferStepFiniteCapture :
    (∀ {s : ℕ → Finset ℕ} {B' : ℕ → Conjectures.Bsd.SeedC03.HMat ℕ} {N : Conjectures.Bsd.SeedC03.Sheet} [N.Length] {Y : ℕ → N.Ob}, Conjectures.Bsd.LowerWaveEV1.TransferStepData s B' N Y → ∀ t : Finset ℕ, ((t : Set ℕ) ⊆ ⋃ n : ℕ, (s n : Set ℕ) ↔ ∃ n : ℕ, t ⊆ s n) ∧ ((∃ n : ℕ, t ⊆ s n) → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → t ⊆ s n) ∧ ((∀ n : ℕ, Disjoint t (s n)) ↔ ∀ x : ℕ, x ∈ t → ∀ n : ℕ, x ∉ s n) ∧ (∀ n m : ℕ, n ≤ m → t ∩ s n ⊆ t ∩ s m) ∧ ((∃ n : ℕ, t ⊆ s n) → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (t ∩ s n).card = t.card)) := by
  intro s B' N _ Y h t
  have hmono : ∀ m n : ℕ, m ≤ n → s m ⊆ s n := by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show m + (k + 1) = (m + k) + 1 from by omega]
      exact ih.trans (h.mono (m + k))
  have hcap : (t : Set ℕ) ⊆ ⋃ n : ℕ, (s n : Set ℕ) ↔
      ∃ n : ℕ, t ⊆ s n := by
    constructor
    · intro ht
      induction t using Finset.induction with
      | empty => exact ⟨0, Finset.empty_subset _⟩
      | insert x t hxt ih =>
        have ht' : (t : Set ℕ) ⊆ ⋃ n : ℕ, (s n : Set ℕ) := by
          intro y hy
          exact ht (Finset.mem_coe.mpr
            (Finset.mem_insert_of_mem (Finset.mem_coe.mp hy)))
        obtain ⟨n1, hn1⟩ := ih ht'
        have hx : x ∈ ⋃ n : ℕ, (s n : Set ℕ) :=
          ht (Finset.mem_coe.mpr (Finset.mem_insert_self x t))
        obtain ⟨n2, hn2⟩ := Set.mem_iUnion.mp hx
        refine ⟨max n1 n2, Finset.insert_subset ?_ ?_⟩
        · exact hmono n2 (max n1 n2) (le_max_right n1 n2)
            (Finset.mem_coe.mp hn2)
        · exact hn1.trans (hmono n1 (max n1 n2) (le_max_left n1 n2))
    · rintro ⟨n, hn⟩ x hx
      exact Set.mem_iUnion.mpr ⟨n, hn (Finset.mem_coe.mp hx)⟩
  refine ⟨hcap, fun ⟨n, hn⟩ => ⟨n, fun m hm =>
      hn.trans (hmono n m hm)⟩, ?_,
    fun n m hnm => Finset.inter_subset_inter (Finset.Subset.refl t)
      (hmono n m hnm), fun ⟨n, hn⟩ => ⟨n, fun m hm => ?_⟩⟩
  · constructor
    · intro hd x hx n
      exact Finset.disjoint_left.mp (hd n) hx
    · intro hd n
      rw [Finset.disjoint_left]
      intro x hx hxs
      exact hd x hx n hxs
  · have hsub : t ⊆ s m := hn.trans (hmono n m hm)
    rw [Finset.inter_eq_left.mpr hsub]
