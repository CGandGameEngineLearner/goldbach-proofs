import Mathlib



theorem Conjectures.Collatz.ValleyCrossing : (by
  classical
  exact (
    let path : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun m x k e =>
      (∀ i : ℕ, i ≤ m → x i % 2 = 1) ∧
      (∀ i : ℕ, i < m → 0 < k i ∧ 0 < e i ∧
        2 ^ k i * (2 ^ e i * x (i + 1) + 1) = 3 ^ k i * (x i + 1))
    ∀ (m : ℕ) (x k e : ℕ → ℕ), 0 < m → path m x k e →
    ∀ (τ t b X R H : ℕ) (B : ℕ → ℕ), τ < t → t ≤ b → b ≤ m →
    0 < X → 0 < R → 0 < H →
    (∀ i : ℕ, i ≤ m → X ≤ x i) →
    3 ^ (H-1) * (X+1) ≤ 2 ^ H * R * X →
    x τ < B τ →
    (∀ i : ℕ, τ ≤ i → i < t → R * B i ≤ B (i+1)) →
    (∀ i : ℕ, t ≤ i → i ≤ b → B t ≤ x i) →
    
    ∃ j : ℕ, τ ≤ j ∧ j < t ∧ x j < B j ∧ H ≤ k j ∧ 2 ^ H ∣ x j + 1 ∧
      ∀ i : ℕ, j < i → i ≤ b → R * x j < x i)) := by
  intro path m x k e _ hp τ t b X R H B hτ ht hb hX hR hH low ratio start grow tail
  let S := (Finset.Ico τ t).filter (fun i => x i < B i)
  have ne : S.Nonempty := ⟨τ,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl,hτ⟩,start⟩⟩
  let j := S.max' ne
  obtain ⟨hmem,hj⟩ := Finset.mem_filter.mp (S.max'_mem ne)
  obtain ⟨hjl,hjt⟩ := Finset.mem_Ico.mp hmem
  have up (i) (li : j < i) (ui : i ≤ t) : R*x j < B i := by
    induction i,li using Nat.le_induction with
    | base => exact (Nat.mul_lt_mul_of_pos_left hj hR).trans_le (grow j hjl hjt)
    | succ i li ih =>
      exact (ih (by omega)).trans_le ((Nat.le_mul_of_pos_left _ hR).trans (grow i (by omega) (by omega)))
  have later (i) (li : j < i) (ui : i ≤ b) : R*x j < x i := by
    rcases lt_or_ge i t with l|l
    · apply (up i li l.le).trans_le
      by_contra! e
      have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,l⟩,e⟩
      exact li.not_ge (Finset.le_max' S i this)
    exact (up t hjt le_rfl).trans_le (tail i l ui)
  obtain ⟨_,ep,eq⟩ := hp.2 j (by omega)
  have large : H ≤ k j := by
    by_contra! small
    have lx := low j (by omega)
    have bound : 3^(H-1)*(x j+1) ≤ 2^H*R*x j := by
      apply Nat.le_of_mul_le_mul_right _ hX
      calc
        _ ≤ 3^(H-1)*(X+1)*x j := by nlinarith only [Nat.mul_le_mul_left (3^(H-1)) lx]
        _ ≤ _ := by nlinarith only [Nat.mul_le_mul_right (x j) ratio]
    have step := later (j+1) (by omega) (by omega)
    have ee := Nat.pow_le_pow_right (by decide : 0 < 2) ep
    have s : 2*R*x j < 2^(e j)*x (j+1)+1 := by
      nlinarith only [step,Nat.mul_le_mul_right (x (j+1)) ee]
    let d := H-1-k j
    have p : k j+d = H-1 := by unfold d; omega
    have el : 3^d * (3^(k j)*(x j+1)) = 3^(H-1)*(x j+1) := by
      rw [← mul_assoc, ← pow_add,Nat.add_comm,p]
    have er : 2^d * (2^(k j)*(2*R*x j)) = 2^H*R*x j := by
      rw [show H = d+k j+1 by omega,pow_succ,pow_add]
      ring
    have z := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left s
      (show 0 < 2^k j by positivity)) (show 0 < 2^d by positivity)
    rw [er,eq] at z
    exact z.not_ge (le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) d))
      (el.le.trans bound))
  have div : 2^(k j) ∣ 3^(k j)*(x j+1) := ⟨_,eq.symm⟩
  have cop : Nat.Coprime (2^(k j)) (3^(k j)) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  exact ⟨j,hjl,hjt,hj,large,(pow_dvd_pow 2 large).trans (cop.dvd_of_dvd_mul_left div),later⟩
