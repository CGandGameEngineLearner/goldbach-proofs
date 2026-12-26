import Mathlib

namespace CollatzCensus

def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def V (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k

def Q (N x d : ℕ) : Prop := V (N + d) x = V N (x + 1)

open scoped Classical in
noncomputable def row (N D x : ℕ) : ℕ :=
  ((Finset.range N).filter (fun d => ¬ (Q N x d ↔ Q N x (d + D)))).card

noncomputable def E (N D : ℕ) : ℕ := ∑ x ∈ Finset.Icc 1 N, row N D x

def Bounded : Prop :=
  ∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → V p x = x → x ≤ M

def Sparse : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ E N D ^ 6 ≤ N ^ 7

@[simp] theorem v_zero (x : ℕ) : V 0 x = x := rfl

theorem v_succ (n x : ℕ) : V (n+1) x = T (V n x) := rfl

theorem v_add (m n x : ℕ) : V (m+n) x = V m (V n x) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, v_succ, ih, v_succ]

theorem v_add' (m n x : ℕ) : V (m+n) x = V n (V m x) := by
  rw [Nat.add_comm, v_add]

theorem v_pos (n : ℕ) {x : ℕ} (hx : 0 < x) : 0 < V n x := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [v_succ, T]
    split <;> omega

theorem v_mul {p x : ℕ} (hp : V p x = x) (j : ℕ) : V (j*p) x = x := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.succ_mul, v_add, hp, ih]

end CollatzCensus
