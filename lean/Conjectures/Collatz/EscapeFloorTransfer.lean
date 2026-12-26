import Mathlib.Data.Finset.Max
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

theorem Conjectures.Collatz.EscapeFloorTransfer : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let S : ℕ → ℕ → Prop := fun x n => ∀ i j : ℕ, i < j → j ≤ n → T^[i] x ≠ T^[j] x; let R : ℕ → ℕ → Prop := fun x n => S x n ∧ max x (T^[n] x) ≤ 4 * min x (T^[n] x) ∧ (∀ i : ℕ, i ≤ n → min x (T^[n] x) ≤ T^[i] x); ∀ C X : ℕ, (∀ x n : ℕ, 0 < x → R x n → max x (T^[n] x) ≤ X → n ^ 20 ≤ C * max x (T^[n] x)) → (∀ x n : ℕ, 0 < x → S x n → max x (T^[n] x) ≤ X → n ^ 20 ≤ 64 ^ 20 * C * max x (T^[n] x)))) := by
  classical
  intro T S R C X bound x n hx hs hxmax
  have combine (a b Y : ℕ) (ha : a^20 ≤ Y) (hb : 2*b^20 ≤ 32^20*Y) :
      (a+b)^20 ≤ 32^20*Y := by
    by_cases h : b ≤ 31*a
    · have h1 := Nat.pow_le_pow_left (show a+b ≤ 32*a by omega) 20
      rw [mul_pow] at h1
      exact h1.trans (Nat.mul_le_mul_left _ ha)
    · have h1 := Nat.pow_le_pow_left (show 31*(a+b) ≤ 32*b by omega) 20
      rw [mul_pow, mul_pow] at h1
      norm_num at h1 hb ⊢
      omega
  have descend (f : ℕ → ℕ) (m : ℕ) (pos : ∀ i, 0 < f i)
      (step : ∀ i < m, f i ≤ 2 * f (i+1))
      (last : ∀ i ≤ m, f m ≤ f i)
      (localBound : ∀ i j : ℕ, i ≤ j → j ≤ m → f i ≤ X → f j ≤ f i →
        f i ≤ 4 * f j → (∀ k, i ≤ k → k ≤ j → f j ≤ f k) → (j-i)^20 ≤ C * f i)
      (start : f 0 ≤ X) : m^20 ≤ 32^20 * (C * f 0) := by
    suffices h : ∀ d i : ℕ, d + i = m → f i ≤ X → d^20 ≤ 32^20 * (C * f i) from
      h m 0 (by omega) start
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i hi hiX
      have him : i ≤ m := by omega
      by_cases h : f i ≤ 4 * f m
      · have h1 := localBound i m him le_rfl hiX (last i him) h (fun k _ hk => last k hk)
        rw [show m-i=d by omega] at h1
        exact h1.trans (Nat.le_mul_of_pos_left _ (by decide))
      have ex : ∃ j, i ≤ j ∧ j ≤ m ∧ 2 * f j ≤ f i := ⟨m, him, le_rfl, by omega⟩
      let j := Nat.find ex
      obtain ⟨hij,hjm,hj⟩ := Nat.find_spec ex
      change i ≤ j at hij
      change j ≤ m at hjm
      change 2 * f j ≤ f i at hj
      have hlt : i < j := by
        by_contra! hh
        have hji : j = i := by omega
        rw [hji] at hj
        have := pos i
        omega
      have early (k : ℕ) (hik : i ≤ k) (hkj : k < j) : f i < 2 * f k := by
        by_contra! hk
        exact Nat.find_min ex hkj ⟨hik, by omega, hk⟩
      have hj4 : f i ≤ 4 * f j := by
        have h1 := early (j-1) (by omega) (by omega)
        have h2 := step (j-1) (by omega)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h2
        omega
      have h1 := localBound i j hij hjm hiX (by omega) hj4 (by
        intro k hik hkj
        rcases hkj.eq_or_lt with rfl|hk
        · exact le_rfl
        · have := early k hik hk
          omega)
      have h2 := ih (m-j) (by omega) j (by omega) (by omega)
      have hc := Nat.mul_le_mul_left C hj
      rw [← mul_assoc, mul_comm C 2, mul_assoc] at hc
      have h3 := Nat.mul_le_mul_left (32^20) hc
      rw [← mul_assoc, mul_comm (32^20) 2, mul_assoc] at h3
      rw [show d = j-i + (m-j) by omega]
      exact combine _ _ _ h1 ((Nat.mul_le_mul_left 2 h2).trans h3)
  let f := fun i => T^[i] x
  have pos (i : ℕ) : 0 < f i := by
    induction i with
    | zero => exact hx
    | succ i ih =>
      change 0 < T^[i+1] x
      rw [Function.iterate_succ_apply']
      change 0 < T (f i)
      unfold T
      split <;> omega
  have step (i : ℕ) : f i ≤ 2*f (i+1) ∧ f (i+1) ≤ 2*f i := by
    have h := pos i
    rw [show f (i+1) = T (f i) from Function.iterate_succ_apply' T i x]
    unfold T
    split <;> omega
  have segment (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n)
      (hX : max (f i) (f j) ≤ X) (hr : max (f i) (f j) ≤ 4 * min (f i) (f j))
      (hmin : ∀ k, i ≤ k → k ≤ j → min (f i) (f j) ≤ f k) :
      (j-i)^20 ≤ C * max (f i) (f j) := by
    have add (k : ℕ) : T^[k] (f i) = f (k+i) := (Function.iterate_add_apply T k i x).symm
    have e : T^[j-i] (f i) = f j := by rw [add, Nat.sub_add_cancel hij]
    rw [← e] at hX hr ⊢
    apply bound _ _ (pos i) _ hX
    refine ⟨?_,hr,?_⟩
    · intro u v huv hv
      rw [add, add]
      exact hs (u+i) (v+i) (by omega) (by omega)
    · intro k hk
      rw [e, add]
      exact hmin _ (by omega) (by omega)
  obtain ⟨m,hm,low⟩ := Finset.exists_min_image (Finset.range (n+1)) f
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hmn := Finset.mem_range.mp hm
  have hlow (i : ℕ) (hi : i ≤ n) := low i (Finset.mem_range.mpr (by omega))
  change max (f 0) (f n) ≤ X at hxmax
  have hleft : m^20 ≤ 32^20 * (C * f 0) := by
    refine descend f m pos (fun i _ => (step i).1) (fun i hi => hlow i (by omega)) ?_ (by omega)
    intro i j hij hj hi hji hr hmin
    have hh := segment i j hij (by omega)
    rw [max_eq_left hji, min_eq_right hji] at hh
    exact hh hi hr hmin
  have hright : (n-m)^20 ≤ 32^20 * (C * f n) := by
    refine descend (fun i => f (n-i)) (n-m) (fun i => pos _) ?_ ?_ ?_ ?_
    · intro i hi
      have h := (step (n-(i+1))).2
      rw [show n-(i+1)+1 = n-i by omega] at h
      exact h
    · intro i hi
      rw [show n-(n-m) = m by omega]
      exact hlow _ (by omega)
    · intro i j hij hj hi hji hr hmin
      have hh := segment (n-j) (n-i) (by omega) (by omega)
      rw [max_eq_right hji, min_eq_left hji, show n-i-(n-j) = j-i by omega] at hh
      apply hh hi hr
      intro k hk hki
      have hl := hmin (n-k) (by omega) (by omega)
      rw [show n-(n-k) = k by omega] at hl
      exact hl
    · exact (le_max_right _ _).trans hxmax
  let M := max (f 0) (f n)
  have hmax : (max m (n-m))^20 ≤ 32^20 * (C*M) := by
    rcases le_total m (n-m) with h|h
    · rw [max_eq_right h]
      exact hright.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_max_right _ _)))
    · rw [max_eq_left h]
      exact hleft.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_max_left _ _)))
  have h := Nat.pow_le_pow_left (show n ≤ 2 * max m (n-m) by omega) 20
  rw [mul_pow] at h
  change n^20 ≤ 64^20*C*M
  exact h.trans ((Nat.mul_le_mul_left _ hmax).trans_eq (by ring))
