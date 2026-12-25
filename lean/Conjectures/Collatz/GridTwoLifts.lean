import Mathlib



theorem Conjectures.Collatz.GridTwoLifts : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let q : ℕ → ℕ → ℕ := fun h n => ∑ i ∈ Finset.range h, (Tn i n % 2); let E : ℕ → ℕ → ℕ → Prop := fun h l n => ∀ i : ℕ, i < l → Tn h (n + i) = Tn h n; let S : ℕ → ℕ → ℕ → Prop := fun h l n => E h l n ∧ ∀ i : ℕ, i < l → q h (n + i) = q h n; let B : ℕ → ℕ → ℕ := fun h l => cnt (2 ^ h) (fun n => ¬ S h l n); ∀ h l n u v : ℕ, u ≠ v → (S h l n ↔ E h l (n + u * 2 ^ h) ∧ E h l (n + v * 2 ^ h)))) := by
  intro T U cnt q E S B h l n u v hn
  have lift (k x b : ℕ) : U k (x+b*2^k) = U k x + 3^q k x*b := by
    induction k generalizing b with
    | zero => simp [U,q]
    | succ k ih =>
      have recU (y : ℕ) : U (k+1) y = T (U k y) := rfl
      have recQ : q (k+1) x = q k x + U k x % 2 := Finset.sum_range_succ _ _
      rw [recU,recU,recQ,show b*2^(k+1) = (b*2)*2^k by ring,ih,
        show 3^q k x*(b*2) = 2*(3^q k x*b) by ring,pow_add]
      by_cases hb : U k x % 2 = 0
      · rw [hb, pow_zero, mul_one]
        dsimp [T]
        split_ifs <;> omega
      · rw [show U k x % 2 = 1 by omega,pow_one,
          show 3^q k x * 3 * b = 3 * (3^q k x * b) by ring]
        dsimp [T]
        split_ifs <;> omega
  have test (b : ℕ) : E h l (n+b*2^h) ↔ ∀ i < l,
      U h (n+i) + 3^q h (n+i)*b = U h n + 3^q h n*b := by
    unfold E
    apply forall_congr'
    intro i
    rw [Nat.add_right_comm, lift,lift]
  rw [test,test]
  constructor
  · rintro ⟨a,c⟩
    constructor <;> intro i hi <;> rw [a i hi,c i hi]
  · rintro ⟨a,c⟩
    have eql (i : ℕ) (hi : i < l) : 3^q h (n+i) = 3^q h n := by
      specialize a i hi
      specialize c i hi
      rcases lt_or_gt_of_ne hn with lu|lu <;>
        rcases lt_trichotomy (3^q h (n+i)) (3^q h n) with e|e|e <;>
        first | exact e | nlinarith
    constructor
    · intro i hi
      have e := a i hi
      rw [eql i hi] at e
      exact Nat.add_right_cancel e
    · intro i hi
      exact (pow_right_strictMono₀ (by decide : (1:ℕ) < 3)).injective (eql i hi)
