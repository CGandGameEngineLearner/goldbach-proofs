import Mathlib

theorem Conjectures.MolsTen.FranklModPTownBound : ∀ (p n m : ℕ) (A : Fin m → Finset (Fin n)), Nat.Prime p → (∀ i : Fin m, (A i).card % p ≠ 0) → (∀ i j : Fin m, i ≠ j → ((A i ∩ A j).card) % p = 0) → m ≤ n := by
  intro p n m A hp hdiag hoff
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  set x : Fin m → Fin n → ZMod p :=
    fun i t => if t ∈ A i then 1 else 0 with hx
  have hdot : ∀ i j : Fin m,
      ∑ t : Fin n, x i t * x j t = ((A i ∩ A j).card : ZMod p) := by
    intro i j
    have hcong : ∀ t : Fin n, x i t * x j t
        = if t ∈ A i ∩ A j then (1 : ZMod p) else 0 := by
      intro t
      rw [hx]
      simp only []
      by_cases hi : t ∈ A i <;> by_cases hj : t ∈ A j <;>
        simp [hi, hj, Finset.mem_inter]
    rw [Finset.sum_congr rfl (fun t _ => hcong t)]
    rw [Finset.sum_boole]
    have hfilter : Finset.univ.filter (fun t => t ∈ A i ∩ A j) = A i ∩ A j := by
      ext t
      simp
    rw [hfilter]
  have hcast_ne : ∀ i : Fin m, ((A i).card : ZMod p) ≠ 0 := by
    intro i h0
    apply hdiag i
    have hdvd : p ∣ (A i).card := by
      have h := (CharP.cast_eq_zero_iff (ZMod p) p (A i).card).mp h0
      exact h
    exact Nat.mod_eq_zero_of_dvd hdvd
  have hcast_off : ∀ i j : Fin m, i ≠ j →
      ((A i ∩ A j).card : ZMod p) = 0 := by
    intro i j hij
    rw [CharP.cast_eq_zero_iff (ZMod p) p]
    exact Nat.dvd_of_mod_eq_zero (hoff i j hij)
  have hli : LinearIndependent (ZMod p) x := by
    rw [linearIndependent_iff']
    intro s g hsum j hj
    have hcoord : ∀ t : Fin n, ∑ i ∈ s, g i * x i t = 0 := by
      intro t
      have h := congrFun hsum t
      simpa [Finset.sum_apply] using h
    have hdotj : ∑ i ∈ s, g i * (∑ t : Fin n, x j t * x i t) = 0 := by
      calc ∑ i ∈ s, g i * (∑ t : Fin n, x j t * x i t)
          = ∑ i ∈ s, ∑ t : Fin n, x j t * (g i * x i t) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro t _
            ring
        _ = ∑ t : Fin n, ∑ i ∈ s, x j t * (g i * x i t) := Finset.sum_comm
        _ = ∑ t : Fin n, x j t * (∑ i ∈ s, g i * x i t) := by
            apply Finset.sum_congr rfl
            intro t _
            rw [Finset.mul_sum]
        _ = 0 := by
            apply Finset.sum_eq_zero
            intro t _
            rw [hcoord t, mul_zero]
    have hterm : ∀ i ∈ s, g i * (∑ t : Fin n, x j t * x i t)
        = if i = j then g j * ((A j).card : ZMod p) else 0 := by
      intro i _
      by_cases hij : i = j
      · subst hij
        rw [hdot i i]
        simp [Finset.inter_self]
      · rw [hdot j i, hcast_off j i (Ne.symm hij)]
        simp [hij]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s j
      (fun _ => g j * ((A j).card : ZMod p)), if_pos hj] at hdotj
    rcases mul_eq_zero.mp hdotj with h | h
    · exact h
    · exact absurd h (hcast_ne j)
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hle
  exact hle
