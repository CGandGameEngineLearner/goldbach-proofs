import Mathlib

namespace ValleyAux

variable (T : ℕ → ℕ) (hT : ∀ a, T a = if a % 2 = 0 then a / 2 else (3 * a + 1) / 2)
include hT

theorem odd_phase (x k Y : ℕ) (h0 : 3 ^ k * (x + 1) = 2 ^ k * Y) :
    ∀ j ≤ k, 3 ^ (k - j) * (T^[j] x + 1) = 2 ^ (k - j) * Y ∧ x ≤ T^[j] x := by
  intro j
  induction j with
  | zero =>
    intro _
    simpa using h0
  | succ j ih =>
    intro hj
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    obtain ⟨d, hd⟩ : ∃ d, k - j = d + 1 := ⟨k - j - 1, by omega⟩
    rw [hd] at ih1
    have hk : k - (j + 1) = d := by omega
    rw [hk, Function.iterate_succ_apply']
    set a := T^[j] x with ha
    have hodd : (a + 1) % 2 = 0 := by
      have h2 : 2 ∣ 3 ^ (d + 1) * (a + 1) := by
        rw [ih1, pow_succ]
        exact ⟨2 ^ d * Y, by ring⟩
      have hc : Nat.Coprime 2 (3 ^ (d + 1)) := by
        apply Nat.Coprime.pow_right
        norm_num
      exact Nat.mod_eq_zero_of_dvd (hc.dvd_of_dvd_mul_left h2)
    obtain ⟨c, hc⟩ : ∃ c, a + 1 = 2 * c := ⟨(a + 1) / 2, by omega⟩
    have hTa : T a = 3 * c - 1 := by
      rw [hT a, if_neg (by omega)]
      omega
    have hc1 : 1 ≤ c := by omega
    rw [hTa]
    constructor
    · have e1 : 3 * c - 1 + 1 = 3 * c := by omega
      rw [e1]
      rw [hc, pow_succ, pow_succ] at ih1
      have : 3 ^ d * (3 * c) * 2 = 2 ^ d * Y * 2 := by linarith
      have h2 : 3 ^ d * (3 * c) = 2 ^ d * Y := by omega
      exact h2
    · omega

theorem even_phase (y e : ℕ) : ∀ i ≤ e, T^[i] (2 ^ e * y) = 2 ^ (e - i) * y := by
  intro i
  induction i with
  | zero =>
    intro _
    simp
  | succ i ih =>
    intro hi
    rw [Function.iterate_succ_apply', ih (by omega)]
    obtain ⟨d, hd⟩ : ∃ d, e - i = d + 1 := ⟨e - i - 1, by omega⟩
    rw [hd, show e - (i + 1) = d by omega, hT, if_pos (by rw [pow_succ]; simp [Nat.mul_mod, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm])]
    rw [pow_succ]
    have : 2 ^ d * 2 * y = 2 * (2 ^ d * y) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]

theorem block (x y k e X : ℕ) (hx : x % 2 = 1) (hk : 0 < k) (he : 0 < e)
    (h : 2 ^ k * (2 ^ e * y + 1) = 3 ^ k * (x + 1)) (hX : X ≤ x) (hY : X ≤ y) :
    T^[k + e] x = y ∧ ∀ t ≤ k + e, X ≤ T^[t] x := by
  have hA := odd_phase T hT x k (2 ^ e * y + 1) h.symm
  have hk' := (hA k le_rfl).1
  rw [Nat.sub_self, pow_zero, pow_zero, one_mul, one_mul] at hk'
  have hTk : T^[k] x = 2 ^ e * y := by omega
  have hB := even_phase T hT y e
  constructor
  · rw [add_comm, Function.iterate_add_apply, hTk, hB e le_rfl, Nat.sub_self, pow_zero, one_mul]
  · intro t ht
    by_cases htk : t ≤ k
    · exact le_trans hX (hA t htk).2
    · obtain ⟨i, rfl⟩ : ∃ i, t = i + k := ⟨t - k, by omega⟩
      rw [Function.iterate_add_apply, hTk, hB i (by omega)]
      have : 1 ≤ 2 ^ (e - i) := Nat.one_le_two_pow
      calc X ≤ y := hY
        _ = 1 * y := (one_mul y).symm
        _ ≤ 2 ^ (e - i) * y := Nat.mul_le_mul_right y this

end ValleyAux

theorem Conjectures.Collatz.ValleyReplay : (by
  classical
  exact (
    let T : ℕ → ℕ := fun a => if a % 2 = 0 then a / 2 else (3 * a + 1) / 2
    let path : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun m x k e =>
      (∀ i : ℕ, i ≤ m → x i % 2 = 1) ∧
      (∀ i : ℕ, i < m → 0 < k i ∧ 0 < e i ∧
        2 ^ k i * (2 ^ e i * x (i + 1) + 1) = 3 ^ k i * (x i + 1))
    let K : (ℕ → ℕ) → ℕ → ℕ := fun k j => ∑ i ∈ Finset.range j, k i
    let N : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ := fun k e j =>
      ∑ i ∈ Finset.range j, (k i + e i)
    ∀ (m : ℕ) (x k e : ℕ → ℕ), 0 < m → path m x k e →
    
    ∀ X : ℕ, (∀ i : ℕ, i ≤ m → X ≤ x i) →
    (∀ j : ℕ, j ≤ m → T^[N k e j] (x 0) = x j) ∧
    (∀ u : ℕ, u ≤ N k e m ∨ x m = x 0 → X ≤ T^[u] (x 0)))) := by
  intro T path K N m x k e hm hpath X hX
  have hT : ∀ a, T a = if a % 2 = 0 then a / 2 else (3 * a + 1) / 2 := fun a => rfl
  obtain ⟨hodd, hstep⟩ := hpath
  have hN : ∀ j, N k e (j + 1) = N k e j + (k j + e j) := by
    intro j
    simp only [N]
    rw [Finset.sum_range_succ]
  have hblock : ∀ i, i < m → T^[k i + e i] (x i) = x (i + 1) ∧
      ∀ t ≤ k i + e i, X ≤ T^[t] (x i) := by
    intro i hi
    obtain ⟨hk, he, heq⟩ := hstep i hi
    exact ValleyAux.block T hT (x i) (x (i + 1)) (k i) (e i) X (hodd i (by omega)) hk he heq
      (hX i (by omega)) (hX (i + 1) (by omega))
  have hA : ∀ j, j ≤ m → T^[N k e j] (x 0) = x j := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [N]
    | succ j ih =>
      intro hj
      rw [hN, Nat.add_comm (N k e j), Function.iterate_add_apply, ih (by omega)]
      exact (hblock j (by omega)).1
  have hB : ∀ j, j ≤ m → ∀ u ≤ N k e j, X ≤ T^[u] (x 0) := by
    intro j
    induction j with
    | zero =>
      intro _ u hu
      have hu0 : u = 0 := by
        simp [N] at hu
        omega
      subst hu0
      simpa using hX 0 (by omega)
    | succ j ih =>
      intro hj u hu
      by_cases hu' : u ≤ N k e j
      · exact ih (by omega) u hu'
      · rw [hN] at hu
        obtain ⟨t, rfl⟩ : ∃ t, u = t + N k e j := ⟨u - N k e j, by omega⟩
        rw [Function.iterate_add_apply, hA j (by omega)]
        exact (hblock j (by omega)).2 t (by omega)
  refine ⟨hA, ?_⟩
  intro u hu
  rcases hu with hu | hu
  · exact hB m le_rfl u hu
  · have hper : Function.IsPeriodicPt T (N k e m) (x 0) := by
      have h := hA m le_rfl
      rw [hu] at h
      exact h
    have hpos : 0 < N k e m := by
      have h1 : N k e m = N k e (m - 1) + (k (m - 1) + e (m - 1)) := by
        rw [← hN]
        congr 1
        omega
      have := (hstep (m - 1) (by omega)).1
      omega
    rw [← hper.iterate_mod_apply]
    exact hB m le_rfl _ (Nat.le_of_lt (Nat.mod_lt _ hpos))
