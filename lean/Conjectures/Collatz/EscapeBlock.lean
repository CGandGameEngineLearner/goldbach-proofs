import Mathlib

open Finset

namespace Itinerary

/-- A length-n residue word in an affine process with unit slopes
determines the initial state modulo the nth power of the base.
The transition rules may change with time. -/
theorem recover {d : ℕ} (U : ℕ → ℕ → ℕ) (a b : ℕ → ℕ → ℕ)
    (unit : ∀ i r, d.Coprime (a i r))
    (step : ∀ i x, d * U (i+1) x =
      a i (U i x % d) * U i x + b i (U i x % d))
    {n x y : ℕ} (word : ∀ i < n, U i x % d = U i y % d) :
    U 0 x ≡ U 0 y [MOD d^n] := by
  suffices aux : ∀ k i : ℕ, i+k ≤ n → U i x ≡ U i y [MOD d^k] from
    aux n 0 (by omega)
  intro k
  induction k with
  | zero => simp [Nat.ModEq,Nat.mod_one]
  | succ k ih =>
    intro i hi
    have h := (ih (i+1) (by omega)).mul_left' d
    rw [step,step,word i (by omega),← pow_succ'] at h
    exact Nat.ModEq.cancel_left_of_coprime ((unit _ _).pow_left _)
      (Nat.ModEq.add_right_cancel' _ h)

def code (U : ℕ → ℕ → ℕ) (n x : ℕ) := (range n).filter (fun i => U i x % 2 = 1)

theorem binary (U : ℕ → ℕ → ℕ) (start : ∀ x, U 0 x = x)
    (step : ∀ i x, U (i+1) x =
      if U i x % 2 = 0 then U i x / 2 else (3*U i x+1) / 2)
    (n : ℕ) {x y : ℕ} (eq : code U n x = code U n y) :
    x ≡ y [MOD 2^n] := by
  have moves (i z : ℕ) :
      2 * U (i+1) z = (if U i z % 2 = 0 then 1 else 3) * U i z + U i z % 2 := by
    rw [step]
    split <;> omega
  have word (i) (hi : i < n) : U i x % 2 = U i y % 2 := by
    have e : i ∈ code U n x ↔ i ∈ code U n y := by rw [eq]
    simp only [code,mem_filter,mem_range,hi,true_and] at e
    omega
  have h := recover U (fun _ r => if r = 0 then 1 else 3) (fun _ r => r)
    (by intro i r; split <;> decide) moves word
  rwa [start,start] at h

end Itinerary

/-- Two-sided growth with rounded odd steps.  The correction in the
upper estimate is at most half the multiplicative growth minus one half. -/
private lemma trajectoryBounds (T : ℕ → ℕ) (U : ℕ → ℕ → ℕ)
    (branch : ∀ x, T x = if x % 2 = 0 then x/2 else (3*x+1)/2)
    (start : ∀ x, U 0 x = x) (step : ∀ j x, U (j+1) x = T (U j x))
    (n x : ℕ) :
    let k := ((range n).filter fun i => U i x % 2 = 1).card
    3^k * x ≤ 2^n * U n x ∧ 2^n * (2*U n x + 1) ≤ 3^k * (2*x + 2^n) := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    let s := (range n).filter fun i => U i x % 2 = 1
    let m := 3^s.card
    have hm : 1 ≤ m := by unfold m; exact Nat.one_le_pow _ _ (by decide)
    have hd := Nat.mul_le_mul_left (2^n) hm
    have a : m*x ≤ 2^n*U n x := ih.1
    have b : 2^n*(2*U n x+1) ≤ m*(2*x+2^n) := ih.2
    have mem : n ∉ s := fun h => (Nat.lt_irrefl n) (mem_range.mp (mem_filter.mp h).1)
    by_cases h : U n x % 2 = 1
    · have e : 2 * T (U n x) = 3*U n x+1 := by rw [branch]; split <;> omega
      have f : ((range (n+1)).filter fun i => U i x % 2 = 1).card = s.card+1 := by
        rw [range_add_one,filter_insert,ite_eq_left h,card_insert_of_notMem mem]
      dsimp only
      rw [f,pow_succ,pow_succ,step]
      change m*3*x ≤ _ ∧ _ ≤ m*3*_
      constructor <;> nlinarith only [a,b,hd,congrArg (2^n * ·) e,Nat.zero_le (2^n)]
    · have e : 2 * T (U n x) = U n x := by rw [branch]; split <;> omega
      have f : ((range (n+1)).filter fun i => U i x % 2 = 1).card = s.card := by
        rw [range_add_one,filter_insert,ite_eq_right h]
      dsimp only
      rw [f,pow_succ,step]
      change m*x ≤ _ ∧ _ ≤ m*_
      constructor <;> nlinarith only [a,b,hd,congrArg (2^n * ·) e]

theorem Conjectures.Collatz.EscapeBlock : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let S : ℕ → ℕ := fun k => ∑ s ∈ Finset.range (k + 1), min (k.choose s) (2 * 3 ^ s); ∀ k q : ℕ, ∀ A : Finset ℕ, (∀ n ∈ A, q * 2 ^ k ≤ n ∧ n < (q + 1) * 2 ^ k) → Set.InjOn (Tn k) (↑A : Set ℕ) → A.card ≤ S k)) := by
  intro T U S k q A box inj
  let W x := (range k).filter fun i => U i x % 2 = 1
  have sub (x : ℕ) : W x ⊆ range k := filter_subset _ _
  have into : Set.MapsTo (fun x => (W x).card) A (range (k+1) : Finset ℕ) := by
    intro x _
    exact mem_range.mpr (Nat.lt_succ_of_le ((card_le_card (sub x)).trans_eq (card_range k)))
  rw [card_eq_sum_card_fiberwise into]
  apply sum_le_sum
  intro s _
  refine le_min ?_ ?_
  · have e : ((range k).powersetCard s).card = k.choose s := by simp
    rw [← e]
    apply card_le_card_of_injOn W
    · exact fun x hx => mem_powersetCard.mpr ⟨sub x,(mem_filter.mp hx).2⟩
    intro x hx y hy eq
    have h := Itinerary.binary U (fun _ => rfl) (fun _ _ => rfl) k (x := x) (y := y) eq
    have a := box x (mem_filter.mp hx).1
    have b := box y (mem_filter.mp hy).1
    rw [add_mul,one_mul] at a b
    apply h.eq_of_abs_lt
    rw [abs_lt]
    constructor <;> omega
  · have e : (Ico (q*3^s) (q*3^s+2*3^s)).card = 2*3^s := by simp
    rw [← e]
    refine card_le_card_of_injOn (U k) ?_ (inj.mono (fun x hx => (mem_filter.mp hx).1))
    intro x hx
    obtain ⟨h,m⟩ := mem_filter.mp hx
    have tr : 3^(W x).card * x ≤ 2^k * U k x ∧
        2^k * (2*U k x + 1) ≤ 3^(W x).card * (2*x + 2^k) :=
      trajectoryBounds T U (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) k x
    change (W x).card = s at m
    rw [m] at tr
    obtain ⟨lo,hi⟩ := box x h
    rw [add_mul,one_mul] at hi
    have pos : 0 < 2^k := by positivity
    refine mem_Ico.mpr ⟨Nat.le_of_mul_le_mul_left ?_ pos,?_⟩
    · apply le_trans _ tr.1
      exact (show 2^k * (q*3^s) = 3^s*(q*2^k) by ring).trans_le (Nat.mul_le_mul_left _ lo)
    · have z : 2*U k x + 1 ≤ 2*(q*3^s + 2*3^s) := by
        apply Nat.le_of_mul_le_mul_left _ pos
        apply tr.2.trans
        exact (Nat.mul_le_mul_left _ (show 2*x+2^k ≤ 2*(q*2^k)+4*2^k by omega)).trans_eq
          (by ring)
      omega
