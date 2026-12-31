
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum


/-! An elementary three-string calculation. On arrays the commutator of
the forward difference and the weighted reverse difference is diagonal.
A highest weight cannot be negative in characteristic zero. -/
namespace LanglandsGaloisGeo.WeightsChebotarev.Strings
variable {K : Type*} [Field K]
abbrev Array3 (K : Type*) := ℕ → ℕ → ℕ → K

def D (f : Array3 K) (i j k : ℕ) := f (i+1) j k + f i (j+1) k - f i j (k+1)

def c (A i : ℕ) : K := i * ((A : K) + 1 - i)

def R (A B C : ℕ) (f : Array3 K) (i j k : ℕ) : K :=
  c A i * f (i-1) j k + c B j * f i (j-1) k - c C k * f i j (k-1)

def wt (A B C i j k : ℕ) : K := (A : K) + B + C - 2*(i+j+k)

variable (A B C : ℕ)

theorem comm (f : Array3 K) (i j k : ℕ) :
    D (R A B C f) i j k = R A B C (D f) i j k + wt A B C i j k * f i j k := by
  have h (a b : ℕ) (g : ℕ → K) : c a b * g (b-1+1) = c a b * g b := by
    cases b <;> simp [c]
  have e₁ := h A i (fun t => f t j k)
  have e₂ := h B j (fun t => f i t k)
  have e₃ := h C k (fun t => f i j t)
  simp only [D, R, Nat.add_sub_cancel, mul_sub, mul_add, e₁, e₂, e₃]
  simp only [c, wt, Nat.cast_add, Nat.cast_one]
  ring

def raise (f : Array3 K) : ℕ → Array3 K
  | 0 => f
  | n+1 => R A B C (raise f n)

theorem ladder (f : Array3 K) (hf : ∀ i j k, D f i j k = 0) (n i j k : ℕ) :
    D (raise A B C f (n+1)) i j k =
      ((n : K)+1) * (wt A B C i j k + (n : K)) * raise A B C f n i j k := by
  induction n generalizing i j k with
  | zero => simp [raise, comm, R, hf]
  | succ n ih =>
    rw [raise, comm]
    have step (a x : ℕ) (w w' : K) (he : x ≠ 0 → w' = w+2) (t : K) :
        c a x * (((n : K)+1) * (w'+n) * t) =
          c a x * (((n : K)+1) * (w+2+n) * t) := by
      by_cases hx : x = 0
      · simp [hx,c]
      rw [he hx]
    unfold R
    rw [ih, ih, ih, step A i (wt A B C i j k) _ (by
          intro hi; unfold wt; rw [Nat.cast_sub (by omega : 1 ≤ i)]; push_cast; ring),
        step B j (wt A B C i j k) _ (by
          intro hj; unfold wt; rw [Nat.cast_sub (by omega : 1 ≤ j)]; push_cast; ring),
        step C k (wt A B C i j k) _ (by
          intro hk; unfold wt; rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring)]
    rw [raise]
    unfold R
    push_cast
    ring

def Box (f : Array3 K) : Prop := ∀ i j k, A < i ∨ B < j ∨ C < k → f i j k = 0

theorem support {f : Array3 K} (h : Box A B C f) (n : ℕ) : Box A B C (raise A B C f n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro i j k e
    let g := raise A B C f n
    have e₁ : c A i * g (i-1) j k = 0 := by
      by_cases hi : i = A+1
      · simp [c, hi]
      rw [show g (i-1) j k = 0 from ih _ _ _ (by omega), mul_zero]
    have e₂ : c B j * g i (j-1) k = 0 := by
      by_cases hj : j = B+1
      · simp [c, hj]
      rw [show g i (j-1) k = 0 from ih _ _ _ (by omega), mul_zero]
    have e₃ : c C k * g i j (k-1) = 0 := by
      by_cases hk : k = C+1
      · simp [c, hk]
      rw [show g i j (k-1) = 0 from ih _ _ _ (by omega), mul_zero]
    change R A B C g i j k = 0
    rw [R, e₁, e₂, e₃, add_zero, sub_zero]

theorem vanish [CharZero K] {f : Array3 K} (h : Box A B C f)
    (hf : ∀ i j k, D f i j k = 0) (i j k : ℕ) (hw : A+B+C < 2*(i+j+k)) : f i j k = 0 := by
  suffices ∀ n : ℕ, ∀ i j k : ℕ, A+B+C < 2*(i+j+k)-n →
      raise A B C f n i j k = 0 from this 0 i j k (by omega)
  intro n
  by_cases hn : n ≤ 2*(A+B+C)+1
  · induction hn using Nat.decreasingInduction with
    | self => exact fun i j k e => support A B C h _ _ _ _ (by omega)
    | of_succ n _ ih =>
      intro i j k e
      have he := ladder A B C f hf n i j k
      rw [D, ih _ _ _ (by omega), ih _ _ _ (by omega), ih _ _ _ (by omega), add_zero, sub_zero] at he
      have h₁ : (n : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have h₂ : wt A B C i j k + (n : K) ≠ 0 := by
        intro heq
        have bad : ((A+B+C+n : ℕ) : K) = ↑(2*(i+j+k) : ℕ) := by
          push_cast
          unfold wt at heq
          rw [← sub_eq_zero, show (A : K)+B+C+n-2*(i+j+k) =
            (A : K)+B+C-2*(i+j+k)+n by ring, heq]
        have := Nat.cast_injective (R := K) bad
        omega
      exact (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero h₁ h₂)
  exact fun i j k e => support A B C h _ _ _ _ (by omega)

end LanglandsGaloisGeo.WeightsChebotarev.Strings
