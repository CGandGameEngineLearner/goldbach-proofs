import Mathlib



theorem Conjectures.Collatz.BasinGateFamily : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let g : ℕ → ℕ := fun i => (4 ^ (3 * i + 2) - 1) / 3; Function.Injective g ∧ ∀ i : ℕ, 1 < g i ∧ g i % 2 = 1 ∧ g i % 3 ≠ 0 ∧ R (g i) 1 ∧ ∀ s : ℕ, 1 < s → s % 2 = 1 → R (g i) s → s = g i)) := by
  intro T U R g
  have calcG (i : ℕ) :
      3 * g i + 1 = 4 ^ (3*i+2) ∧ 1 < g i ∧ g i % 2 = 1 ∧ g i % 3 = 2 := by
    induction i with
    | zero => decide
    | succ i ih =>
      have p : 4 ^ (3 * (i+1) + 2) = 4 ^ (3*i+2) * 64 := by
        rw [show 3 * (i+1)+2 = 3*i+2+3 by omega, pow_add]
        norm_num
      have e : g (i+1) = (4 ^ (3 * (i+1)+2) - 1)/3 := rfl
      omega
  have step (x k : ℕ) : U (k+1) x = U k (T x) := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg T ih
  have halve (m : ℕ) : T (2^(m+1)) = 2^m := by
    dsimp [T]
    rw [pow_succ]
    split <;> omega
  have finish (m : ℕ) : U m (2^m) = 1 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [step,halve,ih]
  have allpow (m k : ℕ) : ∃ n : ℕ, U k (2^m) = 2^n := by
    induction k with
    | zero => exact ⟨m,rfl⟩
    | succ k ih =>
      obtain ⟨n,e⟩ := ih
      change ∃ n : ℕ, T (U k (2^m)) = 2^n
      rw [e]
      cases n with
      | zero => exact ⟨1,rfl⟩
      | succ n => exact ⟨n,halve n⟩
  constructor
  · apply StrictMono.injective
    apply strictMono_nat_of_lt_succ
    intro i
    have a := (calcG i).1
    have b := (calcG (i+1)).1
    rw [show 3 * (i+1)+2 = 3*i+2+3 by omega, pow_add] at b
    norm_num at b
    omega
  intro i
  obtain ⟨e,h,o,r⟩ := calcG i
  have hg : T (g i) = 2^(6*i+3) := by
    dsimp [T]
    rw [if_neg (show g i % 2 ≠ 0 by omega),e, show (4:ℕ) = 2 ^ 2 by decide, ← pow_mul,
      show 2*(3*i+2) = (6*i+3)+1 by omega,pow_succ]
    omega
  refine ⟨h,o,by omega,⟨6*i+3+1,?_⟩,?_⟩
  · exact (step (g i) (6*i+3)).trans ((congrArg (U (6*i+3)) hg).trans (finish (6*i+3)))
  · rintro s hs ho ⟨k,hk⟩
    cases k with
    | zero => exact hk.symm
    | succ k =>
      rw [step,hg] at hk
      obtain ⟨n,hn⟩ := allpow (6*i+3) k
      rw [hk] at hn
      cases n with
      | zero => simp at hn; omega
      | succ n => rw [pow_succ] at hn; omega
