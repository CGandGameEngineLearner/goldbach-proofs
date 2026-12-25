import Mathlib

namespace ArcShortcutAux

def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def S (x : ℕ) : ℕ := if x % 4 = 3 then (3 * x + 1) / 2 else (3 * x + 1) / 4

theorem T_half (y : ℕ) (h : y % 2 = 0) : T y = y / 2 := by
  unfold T; rw [if_pos h]

theorem T_small (z : ℕ) (h : z ≤ 2) : T z ≤ 2 := by
  unfold T; split_ifs <;> omega

theorem S_odd (y : ℕ) (h1 : y % 2 = 1) (h5 : y % 8 ≠ 5) : S y % 2 = 1 := by
  unfold S; split_ifs <;> omega

theorem T_eq_S (y : ℕ) (h : y % 4 = 3) : T y = S y := by
  unfold T S; split_ifs <;> omega

theorem TT_eq_S (y : ℕ) (h : y % 8 = 1) : T (T y) = S y := by
  unfold T S; split_ifs <;> omega

theorem T_even (y : ℕ) (h : y % 8 = 1) : T y % 2 = 0 := by
  unfold T; split_ifs <;> omega

theorem S_eq (y : ℕ) (h1 : y % 2 = 1) (h5 : y % 8 ≠ 5) :
    0 < (if y % 4 = 3 then 1 else 2) ∧
      2 ^ (if y % 4 = 3 then 1 else 2) * S y = 3 * y + 1 := by
  unfold S; split_ifs <;> omega

theorem key (t n : ℕ) (ht : 2 < t) (hn : 0 < n) (hper : T^[n] t = t)
    (havoid : ∀ i, i < n → T^[i] t % 8 ≠ 5) :
    ∃ (K : ℕ) (x a : ℕ → ℕ), 0 < K ∧
      ((∀ i : ℕ, i ≤ K → x i % 2 = 1) ∧
        (∀ i : ℕ, i < K → 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1)) ∧
      x K = x 0 ∧ Set.InjOn x (Set.Iio K) ∧
      (∀ i : ℕ, i < K → 1 < x i ∧ a i ≤ 2) := by
  have hP : Function.IsPeriodicPt T n t := hper
  have hmod : ∀ i, T^[i] t = T^[i % n] t := fun i => (hP.iterate_mod_apply i).symm
  have hav : ∀ i, T^[i] t % 8 ≠ 5 := by
    intro i
    rw [hmod]
    exact havoid _ (Nat.mod_lt _ hn)
  have hsm : ∀ k z, z ≤ 2 → T^[k] z ≤ 2 := by
    intro k
    induction k with
    | zero => intro z hz; simpa using hz
    | succ k ih =>
      intro z hz
      rw [Function.iterate_succ_apply']
      exact T_small _ (ih z hz)
  have hbig : ∀ i, 2 < T^[i] t := by
    intro i
    by_contra h
    push_neg at h
    have e1 : T^[n - i % n] (T^[i % n] t) = t := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.mod_lt _ hn).le, hper]
    have e2 := hsm (n - i % n) (T^[i % n] t) (by rw [← hmod]; exact h)
    omega
  have hodd : ∃ r, T^[r] t % 2 = 1 := by
    by_contra hne
    push_neg at hne
    have hall : ∀ r, T^[r] t * 2 ^ r = t := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Function.iterate_succ_apply', pow_succ]
        have he := hne r
        obtain ⟨c, hc⟩ : ∃ c, T^[r] t = 2 * c := ⟨T^[r] t / 2, by omega⟩
        rw [T_half _ (by omega), hc, Nat.mul_div_cancel_left c (by norm_num)]
        rw [hc] at ih
        rw [← ih]
        ring
    have h1 := hall n
    rw [hper] at h1
    have h2 : 1 < 2 ^ n := Nat.one_lt_two_pow hn.ne'
    nlinarith
  obtain ⟨r, hr⟩ := hodd
  have hprop : ∀ k, 2 < T^[k] (T^[r] t) ∧ T^[k] (T^[r] t) % 8 ≠ 5 := by
    intro k
    rw [← Function.iterate_add_apply]
    exact ⟨hbig _, hav _⟩
  have fwd : ∀ j, ∃ k, S^[j] (T^[r] t) = T^[k] (T^[r] t) ∧ S^[j] (T^[r] t) % 2 = 1 := by
    intro j
    induction j with
    | zero => exact ⟨0, rfl, hr⟩
    | succ j ih =>
      obtain ⟨k, hk, ho⟩ := ih
      have hp := hprop k
      rw [Function.iterate_succ_apply', hk]
      rw [hk] at ho
      have hso := S_odd _ ho hp.2
      by_cases h3 : T^[k] (T^[r] t) % 4 = 3
      · exact ⟨k + 1, by rw [Function.iterate_succ_apply', T_eq_S _ h3], hso⟩
      · have h1 : T^[k] (T^[r] t) % 8 = 1 := by omega
        exact ⟨k + 2, by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', TT_eq_S _ h1], hso⟩
  have fwd2 : ∀ j, 2 < S^[j] (T^[r] t) ∧ S^[j] (T^[r] t) % 8 ≠ 5 ∧ S^[j] (T^[r] t) % 2 = 1 := by
    intro j
    obtain ⟨k, hk, ho⟩ := fwd j
    have hp := hprop k
    rw [← hk] at hp
    exact ⟨hp.1, hp.2, ho⟩
  have back : ∀ k, ∃ j, (S^[j] (T^[r] t) = T^[k] (T^[r] t) ∧ k ≤ 2 * j) ∨
      (S^[j] (T^[r] t) % 8 = 1 ∧ T (S^[j] (T^[r] t)) = T^[k] (T^[r] t) ∧ k ≤ 2 * j + 1) := by
    intro k
    induction k with
    | zero => exact ⟨0, Or.inl ⟨rfl, le_refl _⟩⟩
    | succ k ih =>
      obtain ⟨j, h | h⟩ := ih
      · obtain ⟨hj, hk⟩ := h
        have hq := fwd2 j
        by_cases h3 : S^[j] (T^[r] t) % 4 = 3
        · refine ⟨j + 1, Or.inl ⟨?_, by omega⟩⟩
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← hj, T_eq_S _ h3]
        · have h1 : S^[j] (T^[r] t) % 8 = 1 := by omega
          refine ⟨j, Or.inr ⟨h1, ?_, by omega⟩⟩
          rw [Function.iterate_succ_apply', ← hj]
      · obtain ⟨h1, h2, hk⟩ := h
        refine ⟨j + 1, Or.inl ⟨?_, by omega⟩⟩
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← h2, TT_eq_S _ h1]
  have hx0 : T^[n] (T^[r] t) = T^[r] t := by
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]
  obtain ⟨J, hJ, hJpos⟩ : ∃ J, S^[J] (T^[r] t) = T^[r] t ∧ 0 < J := by
    obtain ⟨J, h | h⟩ := back n
    · rw [hx0] at h
      exact ⟨J, h.1, by omega⟩
    · exfalso
      obtain ⟨h1, h2, _⟩ := h
      have := T_even _ h1
      rw [h2, hx0] at this
      omega
  have hS : Function.IsPeriodicPt S J (T^[r] t) := hJ
  refine ⟨Function.minimalPeriod S (T^[r] t), fun j => S^[j] (T^[r] t),
    fun j => if S^[j] (T^[r] t) % 4 = 3 then 1 else 2, hS.minimalPeriod_pos hJpos, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i _
    exact (fwd2 i).2.2
  · intro i _
    have hq := fwd2 i
    show 0 < (if S^[i] (T^[r] t) % 4 = 3 then 1 else 2) ∧
      2 ^ (if S^[i] (T^[r] t) % 4 = 3 then 1 else 2) * S^[i + 1] (T^[r] t) = 3 * S^[i] (T^[r] t) + 1
    rw [Function.iterate_succ_apply']
    exact S_eq _ hq.2.2 hq.2.1
  · show S^[Function.minimalPeriod S (T^[r] t)] (T^[r] t) = S^[0] (T^[r] t)
    rw [Function.iterate_minimalPeriod]
    rfl
  · exact Function.iterate_injOn_Iio_minimalPeriod
  · intro i _
    refine ⟨by show 1 < S^[i] (T^[r] t); have := (fwd2 i).1; omega, ?_⟩
    show (if S^[i] (T^[r] t) % 4 = 3 then 1 else 2) ≤ 2
    split_ifs <;> omega

end ArcShortcutAux

theorem Conjectures.Collatz.ArcShortcut : (by
  classical
  exact ((let seg : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun n x a =>
      (∀ i : ℕ, i ≤ n → x i % 2 = 1) ∧
      (∀ i : ℕ, i < n → 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    let cyc : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun K x a =>
      0 < K ∧ seg K x a ∧ x K = x 0 ∧ Set.InjOn x (Set.Iio K) ∧
      (∀ i : ℕ, i < K → 1 < x i ∧ a i ≤ 2);
    ¬ ∃ (K : ℕ) (x a : ℕ → ℕ), cyc K x a) →
    let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; ∀ t n : ℕ, 2 < t → 0 < n → Tn n t = t →
      ∃ i : ℕ, i < n ∧ Tn i t % 8 = 5)) := by
  intro hno T Tn t n ht hn hper
  have hTn : ∀ k x, Tn k x = ArcShortcutAux.T^[k] x := by
    intro k x
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← ih]
      rfl
  by_contra hcon
  push_neg at hcon
  rw [hTn] at hper
  have havoid : ∀ i, i < n → ArcShortcutAux.T^[i] t % 8 ≠ 5 := by
    intro i hi
    rw [← hTn]
    exact hcon i hi
  exact hno (ArcShortcutAux.key t n ht hn hper havoid)
