import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

theorem Conjectures.Collatz.ArcMixedReplay : (by
  classical
  exact (let seg := fun (n : ℕ) (x a : ℕ → ℕ) =>
      (∀ i ≤ n, x i % 2 = 1) ∧
      (∀ i < n, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    ∀ (n r : ℕ) (x a : ℕ → ℕ), r ≤ n → seg n x a →
      let L := ∑ j ∈ Finset.range (n - r), a (r + j);
      ∀ z : ℕ, x r ≤ z →
        ((∃ y : ℕ → ℕ, seg n y a ∧ y r = z) ↔
         (2 ^ (L + 1) * 3 ^ r ∣ z - x r)))) := by
  classical
  intro seg n r x a hr hx
  obtain ⟨hxodd, hstep⟩ := hx
  let tail := fun i => ∑ j ∈ Finset.range (n-i), a (i+j)
  have tail_succ (i : ℕ) (hi : i < n) : tail i = tail (i+1) + a i := by
    dsimp [tail]
    rw [show n - i = n - (i + 1) + 1 by omega, Finset.sum_range_succ']
    rw [Nat.add_zero]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => congrArg a (by omega))
  intro L z hz
  change (∃ y : ℕ → ℕ, ((∀ i ≤ n, y i % 2 = 1) ∧
    (∀ i < n, 0 < a i ∧ 2 ^ a i * y (i + 1) = 3 * y i + 1)) ∧ y r = z) ↔
    2 ^ (tail r + 1) * 3 ^ r ∣ z - x r
  constructor
  · rintro ⟨y,⟨hyodd,hsy⟩,rfl⟩
    let D := fun i => y i - x i
    have hd (i : ℕ) (hi : i < n) : 2 ^ a i * D (i+1) = 3 * D i := by
      dsimp [D]
      rw [Nat.mul_sub, (hsy i hi).2, (hstep i hi).2, Nat.mul_sub]
      omega
    have hcop (u v : ℕ) : Nat.Coprime (2^u) (3^v) :=
      ((by decide : Nat.Coprime 2 3).pow_left u).pow_right v
    have hf (i : ℕ) (hi : i ≤ n) : 3 ^ i ∣ D i := by
      induction i with
      | zero => simp
      | succ i ih =>
        apply (hcop (a i) (i+1)).symm.dvd_of_dvd_mul_left
        rw [hd i hi, pow_succ']
        exact Nat.mul_dvd_mul_left 3 (ih (by omega))
    have hb (k i : ℕ) (hi : i+k=n) : 2 ^ (tail i + 1) ∣ D i := by
      induction k generalizing i with
      | zero =>
        have : i=n := by omega
        subst i
        simp only [tail, Nat.sub_self, Finset.range_zero, Finset.sum_empty, Nat.zero_add, pow_one]
        have := hxodd n le_rfl
        have := hyodd n le_rfl
        dsimp [D]
        omega
      | succ k ih =>
        apply (hcop (tail i+1) 1).dvd_of_dvd_mul_left
        rw [pow_one, ← hd i (by omega), tail_succ i (by omega),
          show tail (i+1) + a i + 1 = a i + (tail (i+1)+1) by omega, pow_add]
        exact Nat.mul_dvd_mul_left _ (ih (i+1) (by omega))
    exact (hcop (tail r+1) r).mul_dvd_of_dvd_of_dvd (hb (n-r) r (by omega)) (hf r hr)
  · rintro ⟨c,hc⟩
    let y := fun i => x i + 2 ^ (tail i + 1) * 3 ^ i * c
    refine ⟨y,⟨?_,?_⟩,?_⟩
    · intro i hi
      dsimp [y]
      have h := hxodd i hi
      rw [pow_succ', Nat.mul_assoc, Nat.mul_assoc 2]
      omega
    · intro i hi
      refine ⟨(hstep i hi).1,?_⟩
      dsimp [y]
      rw [Nat.mul_add, (hstep i hi).2, tail_succ i hi,
        show tail (i+1) + a i + 1 = a i + (tail (i+1)+1) by omega, pow_add (2:ℕ) (a i), pow_succ (3:ℕ)]
      ring
    · dsimp [y]
      omega
