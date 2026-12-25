import Mathlib
namespace OBPack
open Finset

abbrev ZV := ℕ → ℤ
abbrev Sparse := List (ℕ × ℤ)
def B : ℤ := 16777216

lemma sep (n : ℕ) (f : ℕ → ℤ) (h : ∀ i < n, |f i| < B)
    (e : ∑ i ∈ range n, f i * B ^ i = 0) : ∀ i < n, f i = 0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ', pow_zero, mul_one] at e
    have eq : (∑ i ∈ range n, f (i+1)*B^i)*B + f 0 = 0 := by
      simpa only [sum_mul, mul_assoc, ←pow_succ] using e
    have dv : B ∣ f 0 := ⟨-(∑ i ∈ range n, f (i+1)*B^i),by linarith⟩
    have z : f 0 = 0 := by
      by_contra bad
      exact (not_le.mpr (h 0 (by omega))) (Int.le_of_dvd (abs_pos.mpr bad) (by rcases abs_choice (f 0) with j|j <;> rw [j]; exact dv; exact dvd_neg.mpr dv))
    rw [z,add_zero] at eq
    have g := ih (fun i => f (i+1)) (fun i hi => h _ (by omega))
      ((mul_eq_zero.mp eq).resolve_right (by decide : B ≠ 0))
    rintro (_|i) hi
    · exact z
    exact g _ (by omega)

def mass : Sparse → ℤ
 | [] => 0
 | (_,a)::l => |a| + mass l

def mix (u : ZV) : Sparse → ℤ
 | [] => 0
 | (i,a)::l => a * u i + mix u l

def row (A : ℕ → ZV) (l : Sparse) (x : ℕ) : ℤ := mix (fun i => A i x) l
def code (n : ℕ) (u : ZV) := ∑ x ∈ range n, u x * B^x

lemma bound (u : ZV) (l : Sparse) (h : ∀ p ∈ l, |u p.1| ≤ 1) : |mix u l| ≤ mass l := by
  induction l with
  | nil => simp [mass,mix]
  | cons p l ih =>
    obtain ⟨i,a⟩ := p
    rw [mix,mass]
    apply (abs_add_le _ _).trans
    apply add_le_add _ (ih (fun p hp => h p (List.mem_cons_of_mem _ hp)))
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (h (i,a) (by simp))

lemma pack (n : ℕ) (A : ℕ → ZV) (k : ZV) (l : Sparse)
    (h : ∀ p ∈ l, k p.1 = code n (A p.1)) :
    mix k l = code n (row A l) := by
  induction l with
  | nil => simp [mix,code,row]
  | cons p l ih =>
    obtain ⟨i,a⟩ := p
    have e : k i = code n (A i) := h (i,a) (by simp)
    rw [mix,e,ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]
    simp only [code, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    simp only [row, mix]
    ring
end OBPack
namespace OBPack
open Finset
lemma transfer (n : ℕ) (A C : ℕ → ZV) (k m : ZV) (l t : Sparse)
    (ha : ∀ p ∈ l, k p.1 = code n (A p.1))
    (hc : ∀ p ∈ t, m p.1 = code n (C p.1))
    (ua : ∀ i x, |A i x| ≤ 1) (uc : ∀ i x, |C i x| ≤ 1)
    (bd : mass l + mass t < B) (h : mix k l = mix m t) :
    ∀ i < n, row A l i = row C t i := by
  rw [pack n A _ _ ha,pack n C _ _ hc] at h
  have z : ∑ x ∈ range n, (row A l x - row C t x)*B^x = 0 := by
    simp only [sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr h
  intro i hi
  refine sub_eq_zero.mp (sep n _ ?_ z i hi)
  intro j _
  apply lt_of_le_of_lt _ bd
  exact (abs_sub _ _).trans (add_le_add (bound _ l (fun p _ => ua p.1 j))
    (bound _ t (fun p _ => uc p.1 j)))

noncomputable def dot (n : ℕ) (v : ZV) (a : ℕ → ℝ) := ∑ x ∈ range n, (v x : ℝ)*a x
lemma consDot (n : ℕ) (i : ℕ) (m : ℤ) (A : ℕ → ZV) (l : Sparse) (a : ℕ → ℝ) :
    dot n (row A ((i,m)::l)) a = (m : ℝ) * dot n (A i) a + dot n (row A l) a := by
  simp only [dot,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp only [row,mix,Int.cast_add,Int.cast_mul]
  ring

lemma dotZero (n : ℕ) (A : ℕ → ZV) (l : Sparse) (a : ℕ → ℝ)
    (h : ∀ p ∈ l, dot n (A p.1) a = 0) : dot n (row A l) a = 0 := by
  induction l with
  | nil => simp [dot,row,mix]
  | cons p l ih =>
    obtain ⟨i,m⟩ := p
    have z : dot n (A i) a = 0 := h (i,m) (by simp)
    rw [consDot,z,ih (fun p hp => h p (List.mem_cons_of_mem _ hp)),mul_zero,add_zero]
end OBPack
