import Mathlib

theorem Conjectures.EdgePublic.TypeiiBoundaryChordTurn : (by
  classical
  exact (∀ (n : ℕ) (θ l : ℕ → ℝ) (T β : ℝ),
  0 < β → β ≤ Real.pi / 3 → 0 ≤ T → T ≤ Real.pi →
  θ 0 = T / 2 → θ n = -(T / 2) →
  (∀ j < n, 0 ≤ θ j - θ (j + 1) ∧ θ j - θ (j + 1) ≤ β) →
  (∀ j ≤ n, 2 * Real.sin (β / 2) ≤ l j) →
  let a := ∑ j ∈ Finset.range (n + 1), l j * Real.cos (θ j)
  2 * Real.sin ((T + β) / 2) ≤ a ∧ (a ≤ 1 → T + β ≤ Real.pi / 3))) := by
  classical
  intro n θ l T β hβ hβpi hT hTpi hzero hn hdrop hlen
  have hmono (i j : ℕ) (hij : i ≤ j) : j ≤ n → θ j ≤ θ i := by
    induction hij with
    | refl => exact fun _ => le_rfl
    | @step j hij ih =>
      intro hjn
      have hd := (hdrop j (by omega)).1
      have hi := ih (by omega)
      linarith
  have hbound (j : ℕ) (hj : j ≤ n) : -(T / 2) ≤ θ j ∧ θ j ≤ T / 2 := by
    have hu := hmono 0 j (Nat.zero_le j) hj
    have hl := hmono j n hj le_rfl
    rw [hzero] at hu
    rw [hn] at hl
    exact ⟨hl, hu⟩
  have hcos (j : ℕ) (hj : j ≤ n) : 0 ≤ Real.cos (θ j) := by
    apply Real.cos_nonneg_of_mem_Icc
    obtain ⟨hl, hu⟩ := hbound j hj
    constructor <;> linarith
  have hover (j : ℕ) (hj : j < n) :
      Real.sin (θ j - β / 2) ≤ Real.sin (θ (j + 1) + β / 2) := by
    obtain ⟨hd0, hdβ⟩ := hdrop j hj
    obtain ⟨hl, hu⟩ := hbound j (by omega)
    obtain ⟨hl', hu'⟩ := hbound (j + 1) (by omega)
    have hs : 0 ≤ Real.sin (((θ (j + 1) + β / 2) - (θ j - β / 2)) / 2) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi <;> linarith [Real.pi_pos]
    have hc : 0 ≤ Real.cos (((θ (j + 1) + β / 2) + (θ j - β / 2)) / 2) := by
      apply Real.cos_nonneg_of_mem_Icc
      constructor <;> linarith
    have he := Real.sin_sub_sin (θ (j + 1) + β / 2) (θ j - β / 2)
    nlinarith [mul_nonneg hs hc]
  let f : ℕ → ℝ := fun j => Real.sin (θ j + β / 2) - Real.sin (θ j - β / 2)
  have htel (m : ℕ) (hm : m ≤ n) :
      Real.sin (θ 0 + β / 2) - Real.sin (θ m - β / 2) ≤
        ∑ j ∈ Finset.range (m + 1), f j := by
    induction m with
    | zero => simp [f]
    | succ m ih =>
      have hi := ih (by omega)
      have ho := hover m (by omega)
      rw [Finset.sum_range_succ]
      dsimp [f] at *
      linarith
  have hid (j : ℕ) : f j = 2 * Real.sin (β / 2) * Real.cos (θ j) := by
    dsimp [f]
    rw [Real.sin_add, Real.sin_sub]
    ring
  have hprojection : 2 * Real.sin ((T + β) / 2) ≤
      ∑ j ∈ Finset.range (n + 1), l j * Real.cos (θ j) := by
    have hh := htel n le_rfl
    have ea : θ 0 + β / 2 = (T + β) / 2 := by rw [hzero]; ring
    have eb : θ n - β / 2 = -((T + β) / 2) := by rw [hn]; ring
    rw [ea, eb, Real.sin_neg] at hh
    calc
      2 * Real.sin ((T + β) / 2) ≤ ∑ j ∈ Finset.range (n + 1), f j := by linarith
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
        rw [hid]
        exact mul_le_mul_of_nonneg_right (hlen j hjn) (hcos j hjn)
  refine ⟨hprojection, ?_⟩
  intro ha
  have hsle : 2 * Real.sin ((T + β) / 2) ≤ 1 := hprojection.trans ha
  have hx0 : 0 ≤ (T + β) / 2 := by linarith
  have hxhi : (T + β) / 2 ≤ 2 * Real.pi / 3 := by linarith
  by_contra hf
  have hxlow : Real.pi / 6 < (T + β) / 2 := by linarith
  by_cases hx : (T + β) / 2 ≤ Real.pi / 2
  · have hsin := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 6) hx hxlow
    rw [Real.sin_pi_div_six] at hsin
    linarith
  · have hu : Real.pi / 6 < Real.pi - (T + β) / 2 := by linarith [Real.pi_pos]
    have hv : Real.pi - (T + β) / 2 ≤ Real.pi / 2 := by linarith
    have hsin := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 6) hv hu
    rw [Real.sin_pi_div_six, Real.sin_pi_sub] at hsin
    linarith
