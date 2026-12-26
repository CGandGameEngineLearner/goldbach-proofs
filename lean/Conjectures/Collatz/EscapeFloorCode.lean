import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.Collatz.EscapeFloorCode : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let S : ℕ → ℕ → Prop := fun x n => ∀ i j : ℕ, i < j → j ≤ n → T^[i] x ≠ T^[j] x; let W : ℕ → ℕ → ℕ := fun x n => ((Finset.range n).filter (fun i => T^[i] x % 2 = 1)).card; let G : ℕ → ℕ → Prop := fun x n => S x n ∧ (∀ i : ℕ, i ≤ n → x ≤ T^[i] x) ∧ T^[n] x ≤ 4 * x; ∀ n x : ℕ, 0 < n → 2 * n * 2 ^ n ≤ x → (G x n ↔ ((∀ j : ℕ, 0 < j → j ≤ n → 2 ^ j < 3 ^ W x j) ∧ 3 ^ W x n < 4 * 2 ^ n)))) := by
  classical
  intro T S W G n x hn hx
  let F (y k : ℕ) := 3 ^ W y k
  have odd (y k) : F y k % 2 = 1 := by
    simpa [F, Nat.ModEq] using (show 3 ≡ 1 [MOD 2] by decide).pow (W y k)
  have ne (y k) (hk : 0 < k) : F y k ≠ 2 ^ k := by
    have he := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 hk.ne')
    have := odd y k
    omega
  have step (y k : ℕ) : ∃ c : ℕ, 0 < c ∧ F y (k+1) = F y k * c ∧
      c * T^[k] y ≤ 2 * T^[k+1] y ∧ 2 * T^[k+1] y ≤ c * T^[k] y + 1 := by
    rw [Function.iterate_succ_apply']
    by_cases h : T^[k] y % 2 = 1
    · have hw : W y (k+1) = W y k + 1 := by
        simp [W, Finset.range_add_one, Finset.filter_insert, h]
      refine ⟨3, by decide, by simp [F, hw, pow_succ], ?_⟩
      generalize T^[k] y = z at h ⊢
      unfold T
      split <;> omega
    · have hw : W y (k+1) = W y k := by
        simp [W, Finset.range_add_one, Finset.filter_insert, h]
      refine ⟨1, by decide, by simp [F, hw], ?_⟩
      generalize T^[k] y = z at h ⊢
      unfold T
      split <;> omega
  have low (y k : ℕ) : F y k * y ≤ 2 ^ k * T^[k] y := by
    induction k with
    | zero => simp [F, W]
    | succ k ih =>
      obtain ⟨c,_,hc,he,_⟩ := step y k
      rw [hc, pow_succ]
      linarith only [Nat.mul_le_mul_left c ih, Nat.mul_le_mul_left (2^k) he]
  have upper (y k Z : ℕ) (h : ∀ i : ℕ, 0 < i → i ≤ k → Z ≤ 2 * T^[i] y) :
      2 ^ k * T^[k] y * Z ≤ F y k * y * Z + 2 ^ k * T^[k] y * k := by
    induction k with
    | zero => simp [F, W]
    | succ k ih =>
      obtain ⟨c,_,hc,hl,hu⟩ := step y k
      have ih' := ih (fun i hi hj => h i hi (by omega))
      rw [hc, pow_succ]
      linarith only [Nat.mul_le_mul_left c ih', Nat.mul_le_mul_left (2^k*k) hl,
        Nat.mul_le_mul_left (2^k*Z) hu, Nat.mul_le_mul_left (2^k) (h (k+1) (by omega) le_rfl)]
  have asc (y k Z : ℕ) (hk : 0 < k) (h : ∀ i : ℕ, 0 < i → i ≤ k → Z ≤ 2 * T^[i] y)
      (hb : 2^k * k < Z) (hy : 0 < T^[k] y) (he : y ≤ T^[k] y) : 2 ^ k < F y k := by
    by_contra! hf
    have hf' := lt_of_le_of_ne hf (ne y k hk)
    have hh := Nat.mul_le_mul_right (T^[k] y * Z) (show F y k + 1 ≤ 2 ^ k from hf')
    linarith only [upper y k Z h, hh, Nat.mul_le_mul_left (F y k * Z) he,
      Nat.mul_lt_mul_of_pos_left hb hy]
  have simple (Z : ℕ) (hz : 2^n * n < Z)
      (h : ∀ i : ℕ, 0 < i → i ≤ n → Z ≤ 2 * T^[i] x) : S x n := by
    intro i j hij hj heq
    let k := j - i
    have hk : 0 < k := by unfold k; omega
    have he : T^[k] (T^[i] x) = T^[i] x := by
      rw [← Function.iterate_add_apply, show k + i = j by unfold k; omega, heq]
    have hh (r : ℕ) (hr : 0 < r) (hrk : r ≤ k) : Z ≤ 2 * T^[r] (T^[i] x) := by
      rw [← Function.iterate_add_apply]
      apply h <;> unfold k at * <;> omega
    have hp : 0 < T^[k] (T^[i] x) := by have := hh k hk le_rfl; omega
    have hb : 2^k * k < Z :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by unfold k; omega))
        (by unfold k; omega)) hz
    have ht := asc _ _ _ hk hh hb hp he.ge
    have hl := low (T^[i] x) k
    rw [he] at hl hp
    exact (Nat.not_lt_of_ge hl) (Nat.mul_lt_mul_of_pos_right ht hp)
  have hx0 : 0 < x := by
    have hp : 0 < 2^n := by positivity
    have ht := Nat.mul_le_mul_left (2*n) hp
    omega
  have hz : 2^n * n < 2*x := by rw [mul_comm (2^n) n]; rw [mul_assoc] at hx; omega
  constructor
  · rintro ⟨_,hm,he⟩
    constructor
    · intro j hj hjn
      exact asc x j (2*x) hj (fun i _ hi => Nat.mul_le_mul_left _ (hm i (by omega)))
        (lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hjn) hjn) hz)
        (lt_of_lt_of_le hx0 (hm j hjn)) (hm j hjn)
    · have h : F x n ≤ 4 * 2^n := by
        apply Nat.le_of_mul_le_mul_right _ hx0
        linarith only [low x n, Nat.mul_le_mul_left (2 ^ n) he]
      change F x n < _
      have := odd x n
      omega
  · rintro ⟨hm,ht⟩
    have hmin (i : ℕ) (hi : i ≤ n) : x ≤ T^[i] x := by
      by_cases h0 : i = 0
      · simp [h0]
      have h1 : 2 ^ i < F x i := hm i (by omega) hi
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^i by positivity)
      exact (Nat.mul_le_mul_right x h1.le).trans (low x i)
    have ho (i : ℕ) (_ : 0 < i) (hi : i ≤ n) := Nat.mul_le_mul_left 2 (hmin i hi)
    refine ⟨simple _ hz ho, hmin, ?_⟩
    have he := upper x n (2*x) ho
    have hlt : F x n + 1 ≤ 4 * 2^n := ht
    by_contra! hn'
    have hs : 2^n * n < 2^n * (2*x) := by
      apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
      have := Nat.le_mul_of_pos_left n (by positivity : 0 < 2^n)
      omega
    have hk : 4 * (2^n * n) ≤ 2*x := by rw [mul_comm (2^n) n]; rw [mul_assoc] at hx; omega
    have hmul := Nat.mul_lt_mul_of_pos_right hn' (Nat.sub_pos_of_lt hs)
    have hineq : 4*x * (2^n * (2*x)) + T^[n] x * (2^n * n) <
        T^[n] x * (2^n * (2*x)) + 4*x * (2^n * n) := by
      rw [Nat.mul_sub, Nat.mul_sub] at hmul
      have h1 := Nat.mul_le_mul_left (4*x) hs.le
      have h2 := Nat.mul_le_mul_left (T^[n] x) hs.le
      omega
    linarith only [he, hineq, Nat.mul_le_mul_right (x * (2*x)) hlt, Nat.mul_le_mul_left x hk]
