import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

section
open Finset
namespace PairSequence

variable {R : Type*} [CommRing R] [IsDomain R] [NeZero (2 : R)]

def conv (a : ℕ → R) (k : ℕ) : R :=
  ∑ i ∈ range (k+1), a i * a (k-i)

def energy (T : R) (p s : ℕ → R) (k : ℕ) : R :=
  ∑ i ∈ range (k+1), (T - p i - s (k-i))^2

def known (T : R) (c d : ℕ → R) (k : ℕ) : R :=
  ∑ i ∈ range (k+1), ((2*T - c i - c (k-i))^2 + 2*(d i)^2)

theorem sum_pair (k : ℕ) (f g : ℕ → R)
    (h : ∀ i ≤ k, f i + f (k-i) = g i + g (k-i)) :
    ∑ i ∈ range (k+1), f i = ∑ i ∈ range (k+1), g i := by
  have e := sum_congr (s₁ := range (k+1)) rfl
    (fun i hi => h i (Nat.le_of_lt_succ (mem_range.mp hi)))
  have aux (u : ℕ → R) : ∑ i ∈ range (k+1), u (k-i) = ∑ i ∈ range (k+1), u i := by
    simpa using sum_range_reflect u (k+1)
  rw [sum_add_distrib, sum_add_distrib, aux f, aux g, ← two_mul, ← two_mul] at e
  exact mul_left_cancel₀ two_ne_zero e

theorem mixed (T : R) (p s : ℕ → R) (k : ℕ) :
    4 * energy T p s k = known T (p+s) (p-s) k - 2 * conv (p-s) k := by
  unfold energy known conv
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_pair
  intro i hi
  simp only [Nat.sub_sub_self hi, Pi.add_apply, Pi.sub_apply]
  ring

def first (a : ℕ → R) (j : ℕ) := a j ≠ 0 ∧ ∀ t < j, a t = 0

omit [IsDomain R] [NeZero (2 : R)] in
theorem conv_neg (a : ℕ → R) (k : ℕ) : conv (-a) k = conv a k := by
  simp [conv]

omit [NeZero (2 : R)] in
theorem square_zero {x : R} (h : x^2 = 0) : x = 0 := by
  rw [pow_two] at h
  exact (mul_eq_zero.mp h).elim id id

theorem step {a b : ℕ → R} {i j : ℕ}
    (ha : first a j) (hb : first b j) (hji : j < i)
    (prev : ∀ t < i, a t = b t) (eq : conv a (j+i) = conv b (j+i)) :
    a i = b i := by
  let S := range (j+i+1)
  have memj : j ∈ S := mem_range.mpr (by omega)
  have memi : i ∈ S.erase j := mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
  let f := fun u : ℕ → R => fun t : ℕ => u t * u (j+i-t)
  have tail : ∑ t ∈ (S.erase j).erase i, f a t = ∑ t ∈ (S.erase j).erase i, f b t := by
    refine sum_congr rfl ?_
    intro t ht
    simp only [S, mem_erase, mem_range] at ht
    dsimp only [f]
    by_cases lo : t < j
    · rw [ha.2 _ lo, hb.2 _ lo, zero_mul, zero_mul]
    by_cases hi : i < t
    · rw [ha.2 (j+i-t) (by omega), hb.2 (j+i-t) (by omega), mul_zero, mul_zero]
    rw [prev t (by omega), prev (j+i-t) (by omega)]
  change ∑ t ∈ S, f a t = ∑ t ∈ S, f b t at eq
  rw [← sum_erase_add S _ memj, ← sum_erase_add S (f b) memj,
    ← sum_erase_add _ _ memi, ← sum_erase_add _ (f b) memi, tail] at eq
  have eq' := add_left_cancel (add_assoc _ _ _ |>.symm.trans (eq.trans (add_assoc _ _ _)))
  simp only [f, Nat.add_sub_cancel, Nat.add_sub_cancel_left, ← prev j hji] at eq'
  have same : 2 * (a j * a i) = 2 * (a j * b i) := by
    rw [mul_comm (a i) (a j), mul_comm (b i) (a j)] at eq'
    simpa only [two_mul] using eq'
  exact mul_left_cancel₀ ha.1 (mul_left_cancel₀ two_ne_zero same)

theorem orient {a b : ℕ → R} {m j : ℕ} (ha : first a j) (hb : first b j)
    (start : a j = b j) (sq : ∀ i ≤ m, a i ^ 2 = b i ^ 2)
    (read : ∀ i ≤ m, j < i → a i ≠ 0 → conv a (j+i) = conv b (j+i)) :
    ∀ i ≤ m, a i = b i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases lo : i < j
    · rw [ha.2 _ lo, hb.2 _ lo]
    by_cases equal : i = j
    · exact equal ▸ start
    by_cases z : a i = 0
    · have q := sq i hi
      rw [z, zero_pow (by decide : 2 ≠ 0)] at q
      exact z.trans (square_zero q.symm).symm
    exact step ha hb (by omega) (fun t ht => ih t ht (by omega)) (read i hi (by omega) z)

theorem signs {a b : ℕ → R} {m : ℕ} (sq : ∀ i ≤ m, a i ^ 2 = b i ^ 2)
    (read : ∀ j i, first a j → j < i → i ≤ m → a i ≠ 0 → conv a (j+i) = conv b (j+i)) :
    (∀ i ≤ m, a i = b i) ∨ (∀ i ≤ m, a i = -b i) := by
  classical
  by_cases found : ∃ i, i ≤ m ∧ a i ≠ 0
  · let j := Nat.find found
    have spec : j ≤ m ∧ a j ≠ 0 := Nat.find_spec found
    have ha : first a j := by
      refine ⟨spec.2, fun t ht => ?_⟩
      by_contra bad
      exact Nat.find_min found ht ⟨by omega, bad⟩
    have hb : first b j := by
      constructor
      · intro bad
        have u := sq j spec.1
        rw [bad, zero_pow (by decide : 2 ≠ 0)] at u
        exact ha.1 (square_zero u)
      · intro t ht
        have u := sq t (by omega)
        rw [ha.2 t ht, zero_pow (by decide : 2 ≠ 0)] at u
        exact square_zero u.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sq j spec.1) with eq | eq
    · exact Or.inl (orient ha hb eq sq (fun i hi lt nz => read j i ha lt hi nz))
    · have neg : first (-b) j :=
        ⟨by simpa using hb.1, fun t ht => by simp [hb.2 t ht]⟩
      exact Or.inr (orient (b := -b) ha neg eq (fun i hi => by simpa using sq i hi)
        (fun i hi lt nz => by rw [conv_neg]; exact read j i ha lt hi nz))
  left
  intro i hi
  have z : a i = 0 := Classical.byContradiction fun h => found ⟨i, hi, h⟩
  have q := sq i hi
  rw [z, zero_pow (by decide : 2 ≠ 0)] at q
  exact z.trans (square_zero q.symm).symm

def flip (n : ℕ) (p : ℕ → R) (i : ℕ) := p n - p (n-i)

def paired (n : ℕ) (p q : ℕ → R) (i : ℕ) :=
  (p i = q i ∧ flip n p i = flip n q i) ∨
  (p i = flip n q i ∧ flip n p i = q i)

def windows (n : ℕ) (p : ℕ → R) (k : ℕ) :=
  energy (p n) p (flip n p) k

omit [IsDomain R] [NeZero (2 : R)] in
theorem propagate {n i : ℕ} {p q : ℕ → R} (total : p n = q n)
    (half : ∀ t ≤ n/2, paired n p q t) (hi : i ≤ n) : paired n p q i := by
  by_cases sm : i ≤ n/2
  · exact half i sm
  have h := half (n-i) (by omega)
  simp only [paired, flip, Nat.sub_sub_self hi, total] at h ⊢
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨sub_right_inj.mp h₂, congrArg (q n - ·) h₁⟩
  · right
    constructor
    · rw [← h₂, sub_sub_cancel]
    · rw [h₁, sub_sub_cancel]

omit [IsDomain R] [NeZero (2 : R)] in
theorem invariants {n i : ℕ} {p q : ℕ → R} (h : paired n p q i) :
    (p + flip n p) i = (q + flip n q) i ∧
    ((p - flip n p) i)^2 = ((q - flip n q) i)^2 := by
  simp only [Pi.add_apply, Pi.sub_apply]
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂]; exact ⟨rfl, rfl⟩
  · rw [h₁, h₂]; constructor <;> ring

theorem from_window {n k : ℕ} {p q : ℕ → R} (total : p n = q n)
    (half : ∀ t ≤ n/2, paired n p q t) (hk : k < n)
    (obs : windows n p k = windows n q k) :
    conv (p - flip n p) k = conv (q - flip n q) k := by
  have fixed : known (p n) (p + flip n p) (p - flip n p) k =
      known (q n) (q + flip n q) (q - flip n q) k := by
    refine sum_congr rfl ?_
    intro i hi
    have e := mem_range.mp hi
    obtain ⟨a,b⟩ := invariants (propagate (i := i) total half (by omega))
    have c := (invariants (propagate (i := k-i) total half (by omega))).1
    rw [total, a, b, c]
  unfold windows at obs
  have h := congrArg (fun x : R => 4*x) obs
  rw [mixed, mixed, fixed] at h
  exact mul_left_cancel₀ two_ne_zero (sub_right_inj.mp h)

theorem from_windows {n : ℕ} {p q : ℕ → R} (total : p n = q n)
    (half : ∀ t ≤ n/2, paired n p q t)
    (obs : ∀ j i, first (p - flip n p) j → j < i → i ≤ n/2 →
      p i ≠ flip n p i → windows n p (j+i) = windows n q (j+i)) :
    (∀ i ≤ n, p i = q i) ∨ (∀ i ≤ n, p i = flip n q i) := by
  have sq := fun i hi => (invariants (half i hi)).2
  have h := signs sq (fun j i fj lt hi nz =>
    from_window total half (by omega) (obs j i fj lt hi (sub_ne_zero.mp nz)))
  rcases h with h | h
  · have eq (i : ℕ) (hi : i ≤ n/2) : p i = q i ∧ flip n p i = flip n q i := by
      have a := (invariants (half i hi)).1
      have b := h i hi
      simp only [Pi.add_apply, Pi.sub_apply] at a b
      constructor
      · apply mul_left_cancel₀ (two_ne_zero (α := R))
        linear_combination a + b
      · apply mul_left_cancel₀ (two_ne_zero (α := R))
        linear_combination a - b
    left
    intro i hi
    by_cases low : i ≤ n/2
    · exact (eq i low).1
    have e := (eq (n-i) (by omega)).2
    simp only [flip, total, Nat.sub_sub_self hi] at e
    exact sub_right_inj.mp e
  · have eq (i : ℕ) (hi : i ≤ n/2) : p i = flip n q i ∧ flip n p i = q i := by
      have a := (invariants (half i hi)).1
      have b := h i hi
      simp only [Pi.add_apply, Pi.sub_apply] at a b
      constructor
      · apply mul_left_cancel₀ (two_ne_zero (α := R))
        linear_combination a + b
      · apply mul_left_cancel₀ (two_ne_zero (α := R))
        linear_combination a - b
    right
    intro i hi
    by_cases low : i ≤ n/2
    · exact (eq i low).1
    have e := (eq (n-i) (by omega)).2
    simp only [flip, total, Nat.sub_sub_self hi] at e
    simp only [flip, ← e, sub_sub_cancel]

end PairSequence
end

theorem Conjectures.ArxivProblems.UnorientedEndpointsWindowRecovery :
  (by
  classical
  exact ∀ (R : Type) [CommRing R] [IsDomain R] [NeZero (2 : R)] (n : ℕ) (p q : ℕ → R),
    let rev := fun (a : ℕ → R) (i : ℕ) => a n - a (n-i)
    let win := fun (a : ℕ → R) (k : ℕ) =>
      ∑ i ∈ Finset.range (k+1), (a n - a i - rev a (k-i))^2
    p n = q n →
    (∀ i ≤ n/2, (p i = q i ∧ rev p i = rev q i) ∨
      (p i = rev q i ∧ rev p i = q i)) →
    (∀ j i, ((p - rev p) j ≠ 0 ∧ ∀ t < j, (p - rev p) t = 0) →
      j < i → i ≤ n/2 → p i ≠ rev p i → win p (j+i) = win q (j+i)) →
    (∀ i ≤ n, p i = q i) ∨ (∀ i ≤ n, p i = rev q i)) := by
  intro R _ _ _ n p q rev win total ends obs
  exact PairSequence.from_windows total ends obs
