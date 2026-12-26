import Mathlib

open Finset
open scoped Classical
namespace CollatzFusion

private def step (x : ℕ) := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

private def run (k x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => step y) k

private def oddCount (k x : ℕ) := ((range k).filter fun i => run i x % 2 = 1).card

private def state (k x : ℕ) := (run k x, oddCount k x)

private lemma translate (h x c : ℕ) :
    run h (x + c * 2^h) = run h x + c * 3^oddCount h x ∧
    oddCount h (x + c * 2^h) = oddCount h x := by
  have more (k y : ℕ) : oddCount (k+1) y =
      oddCount k y + if run k y % 2 = 1 then 1 else 0 := by
    simp only [oddCount, card_filter, sum_range_succ]
  induction h generalizing c with
  | zero =>
    simp only [oddCount, card_filter, sum_range_zero, pow_zero, mul_one, and_true]
    rfl
  | succ k ih =>
    rw [show c * 2^(k+1) = (c*2) * 2^k by ring, more, more]
    obtain ⟨he, ho⟩ := ih (c*2)
    change step (run k _) = step (run k x) + _ ∧ _
    rw [he, ho]
    have he2 : c * 2 * 3 ^ oddCount k x = c * 3 ^ oddCount k x * 2 := by ring
    rw [he2]
    by_cases h1 : run k x % 2 = 1
    · simp only [step, show (run k x + c * 3 ^ oddCount k x * 2) % 2 = 1 by omega,
        h1, if_true, if_false, Nat.one_ne_zero, pow_succ, ← mul_assoc]
      constructor <;> first | trivial | omega
    · have h0 : run k x % 2 = 0 := by omega
      simp only [step, show (run k x + c * 3 ^ oddCount k x * 2) % 2 = 0 by omega,
        h0, if_true, if_false, Nat.zero_ne_one, add_zero]
      constructor <;> first | trivial | omega

private lemma repeatEq (h x y : ℕ) :
    state h (x + 2^h) = state h (y + 2^h) ↔ state h x = state h y := by
  have tr (t : ℕ) := translate h t 1
  simp only [one_mul] at tr
  simp only [state, Prod.mk.injEq, (tr x).1, (tr y).1, (tr x).2, (tr y).2]
  by_cases e : oddCount h x = oddCount h y <;> simp [e]

private def window (f : ℕ → ℕ × ℕ) (x n : ℕ) :=
  ∃ i, i < n ∧ f (x+i) ≠ f x

private def cuts (f : ℕ → ℕ × ℕ) (x : ℕ) := f x ≠ f (x+1)

private lemma leftRule (f : ℕ → ℕ × ℕ) (x n : ℕ) :
    window f x (n+2) ↔ cuts f x ∨ window f (x+1) (n+1) := by
  by_cases c : cuts f x
  · exact iff_of_true ⟨1, by omega, Ne.symm c⟩ (.inl c)
  rw [or_iff_right c]
  have e : f x = f (x+1) := not_ne_iff.mp c
  constructor
  · rintro ⟨i, hi, h⟩
    cases i with
    | zero => exact (h rfl).elim
    | succ i =>
      refine ⟨i, by omega, ?_⟩
      rw [show x + 1 + i = x + i.succ by omega, ← e]
      exact h
  · rintro ⟨i, hi, h⟩
    refine ⟨i+1, by omega, ?_⟩
    rw [show x + (i+1) = x+1+i by omega, e]
    exact h

private lemma rightRule (f : ℕ → ℕ × ℕ) (x n : ℕ) :
    window f x (n+2) ↔ window f x (n+1) ∨ cuts f (x+n) := by
  by_cases w : window f x (n+1)
  · obtain ⟨i, hi, h⟩ := w
    exact iff_of_true ⟨i, by omega, h⟩ (.inl ⟨i, hi, h⟩)
  have e : f (x+n) = f x := by
    by_contra h
    exact w ⟨n, by omega, h⟩
  rw [or_iff_right w, cuts, e, ne_comm, add_assoc]
  constructor
  · rintro ⟨i, hi, h⟩
    by_cases a : i < n+1
    · exact (w ⟨i, a, h⟩).elim
    rwa [← show i = n+1 by omega]
  · exact fun h => ⟨n+1, by omega, h⟩

private lemma middle (f : ℕ → ℕ × ℕ) (x n : ℕ) :
    (∀ i, 0 < i → i < n+1 → ¬cuts f (x+i)) ↔ ¬window f (x+1) (n+1) := by
  induction n with
  | zero =>
    constructor
    · rintro _ ⟨i, hi, h⟩
      rw [show i = 0 by omega] at h
      exact h rfl
    · intro _ i a b
      omega
  | succ n ih =>
    rw [rightRule, not_or, ← ih, show x+1+n=x+(n+1) by omega]
    constructor
    · intro h
      exact ⟨fun i a b => h i a (by omega), h _ (by omega) (by omega)⟩
    · rintro ⟨h, e⟩ i a b
      by_cases l : i < n+1
      · exact h i a l
      rwa [show i = n+1 by omega]

private lemma countShift (h k : ℕ) :
    (∑ x ∈ range (2^h), if window (state h) (x+1) k then 1 else 0) =
    ∑ x ∈ range (2^h), if window (state h) x k then 1 else 0 := by
  let g := fun x => if window (state h) x k then 1 else 0
  have eq : window (state h) (2^h) k ↔ window (state h) 0 k := by
    unfold window
    apply exists_congr
    intro i
    rw [zero_add, add_comm (2^h), show state h (2^h) = state h (0 + 2^h) by rw [zero_add]]
    exact and_congr_right' (not_congr (repeatEq h i 0))
  have gq : g (2^h) = g 0 := by simp only [g, eq]
  exact Nat.add_right_cancel ((sum_range_succ' g (2^h)).symm.trans
    ((sum_range_succ g (2^h)).trans (congrArg (_ + ·) gq)))

private lemma bins (a b m : Prop) :
    (if a ∨ m then 1 else 0) + (if m ∨ b then 1 else 0) =
    (if m then 1 else 0) + (if a ∨ m ∨ b then 1 else 0) +
    (if a ∧ b ∧ ¬m then 1 else 0) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hm : m <;> simp [ha,hb,hm]

private lemma countVar (h d : ℕ) :
    let f := state h
    let B := fun n => ((range (2^h)).filter fun x => window f x n).card
    2 * B (d+1+1) = B (d+1) + B (d+1+2) +
      ((range (2^h)).filter fun x =>
        cuts f x ∧ cuts f (x+(d+1)) ∧ ∀ i, 0 < i → i < d+1 → ¬cuts f (x+i)).card := by
  dsimp only
  simp only [two_mul, card_filter]
  conv =>
    lhs
    rhs
    rw [← countShift]
  conv =>
    rhs
    lhs
    lhs
    rw [← countShift]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [leftRule _ x d, leftRule _ x (d+1), rightRule _ (x+1) d,
    show x+1+d=x+(d+1) by omega, middle]
  convert bins (cuts (state h) x) (cuts (state h) (x+(d+1)))
    (window (state h) (x+1) (d+1)) using 1 <;> congr!

end CollatzFusion

open CollatzFusion

theorem Conjectures.Collatz.ImageFusionBoundaries : (
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let J : ℕ → ℕ → ℕ := fun h x => ((Finset.range h).filter (fun i => V i x % 2 = 1)).card; let P : ℕ → ℕ → ℕ × ℕ := fun h x => (V h x, J h x); ∀ h : ℕ, (let q := 2 ^ h; let B : ℕ → ℕ := fun k => ((Finset.range q).filter (fun x => ∃ i : ℕ, i < k ∧ P h (x + i) ≠ P h x)).card; let A : ℕ → Prop := fun x => P h x ≠ P h (x + 1); ∀ D : ℕ, 0 < D → 2 * B (D + 1) = B D + B (D + 2) + ((Finset.range q).filter (fun x => A x ∧ A (x + D) ∧ ∀ i : ℕ, 0 < i → i < D → ¬ A (x + i))).card))
) := by
  classical
  intro T V J P h q B A D hD
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hD.ne'
  subst D
  convert countVar h d using 1 <;> congr!
