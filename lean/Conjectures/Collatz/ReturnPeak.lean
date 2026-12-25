import Mathlib

open Finset

theorem Conjectures.Collatz.ReturnPeak : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let Y : ℕ → ℕ → Bool := fun r y : ℕ => P r (Tn 2 y) && !(P r (T y)); ∀ M p : ℕ, 2 < M → 0 < p → Tn p M = M → (∀ i : ℕ, i < p → Tn i M ≤ M) → let d := Nat.log 3 (4 * M); ∃ y : ℕ, 3 ^ d < y ∧ y < 2 * 3 ^ d ∧ y % 3 ≠ 0 ∧ ∀ r : ℕ, p ≤ r → Y r y = true)) := by
  intro T U P Y M p hM hp he bound d
  have add (i j x : ℕ) : U (i+j) x = U j (U i x) := by
    induction j with
    | zero => rfl
    | succ j ih => exact congrArg T ih
  have reduce (i) : U (p+i) M = U i M := by rw [add,he]
  have maxM (i : ℕ) : U i M ≤ M := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases h : i < p
      · exact bound i h
      · rw [← Nat.add_sub_of_le (le_of_not_gt h),reduce]
        exact ih _ (by omega)
  let z := U (p-1) M
  have ez : T z = M := by
    change U (p-1+1) M = M
    rwa [Nat.sub_add_cancel hp]
  have zM : 3*z + 1 = 2*M := by
    have := maxM (p-1)
    change z ≤ M at this
    dsimp [T] at ez
    split at ez <;> omega
  have nz (i : ℕ) : U i M % 3 ≠ 0 := by
    induction i with
    | zero => change M % 3 ≠ 0; omega
    | succ i ih =>
      change T (U i M) % 3 ≠ 0
      dsimp [T]; split <;> omega
  have low : 3^d ≤ 4*M := Nat.pow_log_le_self 3 (by omega)
  have high : 4*M < 3^d*3 := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have ds : 0 < d := Nat.log_pos (by decide) (by omega)
  have md : 3^d % 3 = 0 := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero ds.ne'
    rw [ha,pow_succ,Nat.mul_mod_left]
  have pick : ∃ i, M < 2 * U i M ∧ 3^d < 4 * U i M ∧ 4 * U i M < 2*3^d := by
    by_cases h : 4*M < 2*3^d
    · refine ⟨0,?_⟩
      change M < 2*M ∧ 3^d < 4*M ∧ _
      have a : M % 3 ≠ 0 := nz 0
      exact ⟨by omega,by omega,h⟩
    · exact ⟨p-1,show M < 2*z ∧ 3^d < 4*z ∧ 4*z < 2*3^d by omega⟩
  obtain ⟨i,big,l,u⟩ := pick
  refine ⟨4*U i M,l,u,by have := nz i; omega,?_⟩
  intro r hr
  have dbl (w : ℕ) : T (2*w) = w := by dsimp [T]; split <;> omega
  have first : T (4*U i M) = 2*U i M := by rw [show 4*U i M = 2*(2*U i M) by omega,dbl]
  have pos : P r (U i M) = true := by
    simp only [P,decide_eq_true_eq,card_pos,Finset.Nonempty,mem_filter,mem_Icc]
    exact ⟨by omega,p,⟨hp,hr⟩,by rw [← add, Nat.add_comm,reduce]⟩
  have neg : P r (2 * U i M) = false := by
    by_contra! h
    have h' : P r (2*U i M) = true := by simpa using h
    simp only [P,decide_eq_true_eq,card_pos,Finset.Nonempty,mem_filter,mem_Icc] at h'
    obtain ⟨_,k,⟨hk,_⟩,e⟩ := h'
    have hq : U (1 + (k-1)) (2*U i M) = 2*U i M := by rwa [show 1+(k-1) = k by omega]
    rw [add] at hq
    change U (k-1) (T (2 * U i M)) = _ at hq
    rw [dbl,← add] at hq
    exact big.not_ge (hq ▸ maxM _)
  change (P r (T (T (4*U i M))) && !(P r (T (4*U i M)))) = true
  rw [first,dbl,pos,neg]
  rfl
