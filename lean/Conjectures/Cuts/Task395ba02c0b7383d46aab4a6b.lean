import Mathlib

theorem Conjectures.Cuts.Task395ba02c0b7383d46aab4a6b :
    ∀ (x1 x2 x3 x4 : ℕ) (x5 : ℕ → Bool), (0 : ℕ) < x3 → x4 < x3 → {x8 ∈ Finset.Icc x1 x2 | x8 % x3 = x4 ∧ x5 (x8 / x3) = Bool.true}.card = {x8 ∈ Finset.Ico ((x1 - x4) ⌈/⌉ x3) ((x2 + (1 : ℕ) - x4) ⌈/⌉ x3) | x5 x8 = Bool.true}.card := by
  intro a b c d f hc hd
  classical
  rw [Nat.ceilDiv_eq_add_pred_div, Nat.ceilDiv_eq_add_pred_div]
  refine Finset.card_bij (fun x _ => x / c) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hx ⊢
    obtain ⟨⟨hax, hxb⟩, hmod, hf⟩ := hx
    have hxq : c * (x / c) + d = x := by rw [← hmod]; exact Nat.div_add_mod x c
    have hxd0 : c * (x / c) = x - d := by omega
    have hxd : (x / c) * c = x - d := by rw [Nat.mul_comm]; exact hxd0
    have hxe : (x - d + c - 1) / c = x / c := by
      rw [← hxd]
      have h1 : (x / c) * c ≤ (x / c) * c + c - 1 := by omega
      have h2 : (x / c) * c + c - 1 < ((x / c) + 1) * c := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      exact Nat.div_eq_of_lt_le h1 h2
    refine ⟨⟨?_, ?_⟩, hf⟩
    · have hmono : (a - d + c - 1) / c ≤ (x - d + c - 1) / c := by
        apply Nat.div_le_div_right
        omega
      rw [hxe] at hmono
      exact hmono
    · rw [Nat.lt_div_iff_mul_lt hc, hxd]
      omega
  · intro u hu v hv heq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hu hv
    obtain ⟨_, hmu, _⟩ := hu
    obtain ⟨_, hmv, _⟩ := hv
    have e1 : c * (u / c) + d = u := by rw [← hmu]; exact Nat.div_add_mod u c
    have e2 : c * (v / c) + d = v := by rw [← hmv]; exact Nat.div_add_mod v c
    rw [← e1, ← e2, heq]
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_Ico] at hy
    obtain ⟨⟨hylo, hyhi⟩, hf⟩ := hy
    have hmod : (c * y + d) % c = d := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
    have hdiv : (c * y + d) / c = y := by
      rw [Nat.mul_add_div hc, Nat.div_eq_of_lt hd, Nat.add_zero]
    refine ⟨c * y + d, ?_, hdiv⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, hmod, by rw [hdiv]; exact hf⟩
    · have hge : a - d ≤ c * y := by
        rw [Nat.div_le_iff_le_mul_add_pred hc] at hylo
        omega
      omega
    · have hlt : c * y < b + 1 - d := by
        rw [Nat.lt_div_iff_mul_lt hc, Nat.mul_comm y c] at hyhi
        omega
      omega
