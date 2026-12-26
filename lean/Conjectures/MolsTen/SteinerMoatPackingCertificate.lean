import Mathlib

theorem Conjectures.MolsTen.SteinerMoatPackingCertificate : ∀ (n m : ℕ) (S : Fin m → Finset (Fin n)) (y : Fin m → ℝ) (E : Finset (Fin n × Fin n)) (c : Fin n × Fin n → ℝ), (∀ i, 0 ≤ y i) → (∀ i, ∃ e ∈ E, (e.1 ∈ S i ∧ e.2 ∉ S i) ∨ (e.1 ∉ S i ∧ e.2 ∈ S i)) → (∀ e ∈ E, ∑ i ∈ Finset.univ.filter (fun i => (e.1 ∈ S i ∧ e.2 ∉ S i) ∨ (e.1 ∉ S i ∧ e.2 ∈ S i)), y i ≤ c e) → ∑ i, y i ≤ ∑ e ∈ E, c e := by
  intro n m S y E c hy hcross hdual
  have hswap : ∑ i, ∑ e ∈ E.filter (fun e => (e.1 ∈ S i ∧ e.2 ∉ S i) ∨ (e.1 ∉ S i ∧ e.2 ∈ S i)), y i
      = ∑ e ∈ E, ∑ i ∈ Finset.univ.filter (fun i => (e.1 ∈ S i ∧ e.2 ∉ S i) ∨ (e.1 ∉ S i ∧ e.2 ∈ S i)), y i := by
    calc ∑ i, ∑ e ∈ E.filter (fun e => (e.1 ∈ S i ∧ e.2 ∉ S i) ∨ (e.1 ∉ S i ∧ e.2 ∈ S i)), y i
        = ∑ i, ∑ e ∈ E, (if (e.1 ∈ S i ∧ e.2 ∉ S i) ∨ (e.1 ∉ S i ∧ e.2 ∈ S i) then y i else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_filter]
      _ = ∑ e ∈ E, ∑ i, (if (e.1 ∈ S i ∧ e.2 ∉ S i) ∨ (e.1 ∉ S i ∧ e.2 ∈ S i) then y i else 0) :=
          Finset.sum_comm
      _ = ∑ e ∈ E, ∑ i ∈ Finset.univ.filter (fun i => (e.1 ∈ S i ∧ e.2 ∉ S i) ∨ (e.1 ∉ S i ∧ e.2 ∈ S i)), y i := by
          apply Finset.sum_congr rfl
          intro e _
          rw [Finset.sum_filter]
  calc ∑ i, y i
      ≤ ∑ i, ∑ e ∈ E.filter (fun e => (e.1 ∈ S i ∧ e.2 ∉ S i) ∨ (e.1 ∉ S i ∧ e.2 ∈ S i)), y i := by
        apply Finset.sum_le_sum
        intro i _
        obtain ⟨e, heE, hecross⟩ := hcross i
        exact Finset.single_le_sum (fun e _ => hy i)
          (Finset.mem_filter.mpr ⟨heE, hecross⟩)
    _ = ∑ e ∈ E, ∑ i ∈ Finset.univ.filter (fun i => (e.1 ∈ S i ∧ e.2 ∉ S i) ∨ (e.1 ∉ S i ∧ e.2 ∈ S i)), y i :=
        hswap
    _ ≤ ∑ e ∈ E, c e := by
        apply Finset.sum_le_sum
        intro e he
        exact hdual e he
