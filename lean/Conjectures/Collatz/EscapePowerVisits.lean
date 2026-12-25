import Mathlib

theorem Conjectures.Collatz.EscapePowerVisits : (
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; ∀ β : ℝ, 0 < β → ∀ x : ℕ, x ≥ 1 → (∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, 1 ≤ i → (Nat.cast (Tn i x) : ℝ) ^ β ≤ C * (i : ℝ)) → ∃ c : ℝ, 0 < c ∧ ∀ K : ℕ, ∃ k a : ℕ, ∃ I : Finset ℕ, K ≤ k ∧ (∀ i ∈ I, a ≤ Tn i x ∧ Tn i x < a + 2 ^ k) ∧ c * (2 : ℝ) ^ (β * (k : ℝ)) ≤ (I.card : ℝ))
) := by
  intro T R β hb x _ h
  obtain ⟨C,hc,h⟩ := h
  refine ⟨1 / (4*C),by positivity,fun K => ?_⟩
  have he : 1 < (2:ℝ)^β := Real.one_lt_rpow (by norm_num) hb
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (4*C) he
  let k := m+K
  let y := (2:ℝ)^(β*(k:ℝ))
  have hy : 4*C < y := by
    unfold y
    rw [Real.rpow_mul_natCast (by norm_num)]
    exact hm.trans_le (pow_le_pow_right₀ he.le (by unfold k;omega))
  let v := y/(2*C)
  have hv : 0 ≤ v := by unfold v y; positivity
  refine ⟨k,0,Finset.Ioc 0 ⌊v⌋₊,by unfold k; omega,?_,?_⟩
  · intro i hi
    obtain ⟨lo,up⟩ := Finset.mem_Ioc.mp hi
    refine ⟨Nat.zero_le _,?_⟩
    have a : (i:ℝ) ≤ v := (Nat.cast_le.mpr up).trans (Nat.floor_le hv)
    change (i:ℝ) ≤ y/(2*C) at a
    rw [le_div_iff₀ (by positivity)] at a
    have b : (R i x:ℝ)^β < y := by linarith [h i lo]
    unfold y at b
    rw [mul_comm β,Real.rpow_natCast_mul (by norm_num),Real.rpow_lt_rpow_iff
        (by positivity) (by positivity) hb] at b
    rw [zero_add]
    exact_mod_cast b
  · rw [Nat.card_Ioc,Nat.sub_zero,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
    have a := Nat.lt_floor_add_one v
    change y/(2*C) < _ at a
    rw [div_lt_iff₀ (by positivity)] at a
    change y ≤ _
    linarith
