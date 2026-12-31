import ResearchSupport.DeltaGln.EDisplacements
/-! Expand the exact finite variance into the diagonal and positive displacements. -/
set_option autoImplicit false
open Finset Filter
noncomputable section
namespace GoldbachGL

theorem square_split (s : Finset ℕ) (f : ℕ → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i)^2/c =
    ∑ i ∈ s, (f i ^ 2/c + 2 * (∑ j ∈ s.filter (i < ·), f i * f j / c)) := by
  let b := fun i j => if i < j then f i * f j / c else 0
  have he : ∀ i j, f i * f j/c =
      (if i = j then f j^2/c else 0) + (b i j + b j i) := by
    intro i j
    rcases lt_trichotomy i j with h|h|h
    · simp [b,h,h.ne,not_lt.mpr h.le]
    · subst j
      simp [b,pow_two]
    · simp [b,h,h.ne',not_lt.mpr h.le,mul_comm]
  have sum_div (g : ℕ → ℝ) : (∑ i ∈ s, g i) / c = ∑ i ∈ s, g i / c := by
    simp only [div_eq_mul_inv, sum_mul]
  rw [pow_two, sum_mul_sum, sum_div, sum_add_distrib, ← mul_sum]
  have hi : ∀ i ∈ s, (∑ j ∈ s, if i = j then f j ^ 2 / c else 0) = f i^2/c := by
    intro i h
    exact (sum_ite_eq s i _).trans (ite_eq_left h)
  have hc : (∑ i ∈ s, ∑ j ∈ s, b j i) = ∑ i ∈ s, ∑ j ∈ s, b i j := sum_comm
  have hs : (∑ i ∈ s, (∑ j ∈ s, f i * f j) / c) =
      (∑ i ∈ s, ∑ j ∈ s, if i = j then f j ^ 2 / c else 0) +
      ((∑ i ∈ s, ∑ j ∈ s, b i j) + ∑ i ∈ s, ∑ j ∈ s, b j i) := by
    simp_rw [sum_div, he, sum_add_distrib]
  rw [hs, sum_congr rfl hi, hc, ← two_mul]
  simp_rw [sum_filter]
  rfl

def up (n q k : ℕ) (f : ℕ → ℝ) :=
  ∑ j ∈ (fiber n q (k%q)).filter (k < ·),
    f k * f j / ((fiber n q (k%q)).card : ℝ)

theorem up_eq (f : ℕ → ℝ) {n q k : ℕ} (hq : 0 < q) :
    up n q k f = ∑ h ∈ Icc 1 (n/q), step f n k h q := by
  unfold up step
  rw [← sum_filter]
  symm
  apply sum_bij (fun i _ => k+i*q)
  · intro i hi
    obtain ⟨hi,hle⟩ := mem_filter.mp hi
    have hip := (mem_Icc.mp hi).1
    have hm : 0 < i*q := Nat.mul_pos hip hq
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),
      Nat.add_mul_mod_self_right _ _ _⟩,by omega⟩
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel he)
  · intro j hj
    obtain ⟨hj,hlt⟩ := mem_filter.mp hj
    obtain ⟨hj,hmod⟩ := mem_filter.mp hj
    have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
    have hd : q ∣ j-k := (Nat.modEq_iff_dvd' hlt.le).mp hmod.symm
    obtain ⟨i,hi⟩ := hd
    have he : k+i*q = j := by rw [Nat.mul_comm, ← hi]; omega
    have hip : 1 ≤ i := by
      by_contra hn
      have h0 : i = 0 := by omega
      rw [h0,Nat.zero_mul,Nat.add_zero] at he
      omega
    exact ⟨i, mem_filter.mpr ⟨mem_Icc.mpr
      ⟨hip,(Nat.le_div_iff_mul_le hq).mpr (by omega)⟩,by omega⟩, he⟩
  · intro i _
    rfl

def diagonal (n q : ℕ) (f : ℕ → ℝ) :=
  ∑ k ∈ range (n+1), f k ^ 2 / ((fiber n q (k%q)).card : ℝ)
def energy (n q : ℕ) (f : ℕ → ℝ) :=
  ∑ r ∈ range q, (∑ k ∈ fiber n q r, f k)^2 / ((fiber n q r).card : ℝ)

theorem energy_identity (f : ℕ → ℝ) {n q : ℕ} (hq : 0 < q) :
    energy n q f = diagonal n q f + 2 * (∑ h ∈ Icc 1 (n/q), disp f n q h) := by
  let row := fun k => f k^2 / ((fiber n q (k%q)).card : ℝ) + 2 * up n q k f
  have hf : energy n q f = ∑ r ∈ range q, ∑ k ∈ fiber n q r, row k := by
    apply sum_congr rfl
    intro r _
    rw [square_split]
    apply sum_congr rfl
    intro i hi
    have hm := (mem_filter.mp hi).2
    unfold row up
    rw [hm]
  have he : (∑ r ∈ range q, ∑ k ∈ fiber n q r, row k) = ∑ k ∈ range (n+1), row k :=
    sum_fiberwise_of_maps_to (g:=fun i => i%q)
      (fun i _ => mem_range.mpr (Nat.mod_lt _ hq)) row
  rw [hf, he]
  unfold row diagonal
  rw [sum_add_distrib, ← mul_sum]
  have hterm : ∀ h, disp f n q h = ∑ k ∈ range (n+1), step f n k h q := by
    intro h
    unfold disp step
    rw [sum_filter]
  simp_rw [up_eq f hq, hterm]
  rw [sum_comm (s:=range (n+1)) (t:=Icc 1 (n/q))]

theorem diagonal_bound {n q : ℕ} (hn : 1 ≤ n) (hq : 0 < q) :
    diagonal n q w ≤ 4 * q * (Real.log n)^2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl := Real.log_natCast_nonneg n
  calc
    _ ≤ ∑ k ∈ range (n+1), |w k| * (Real.log n * (2 * (q:ℝ)/n)) := by
      apply sum_le_sum
      intro k hk
      have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
      have he : w k ^ 2 / ((fiber n q (k%q)).card : ℝ)
          = |w k| * (|w k| * recip n k q) := by
        unfold recip
        rw [← mul_assoc, ← sq, sq_abs]
        ring
      rw [he]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (w_bound hkn) (recip_bound hn hkn hq)
        (recip_nonneg _ _ _) hl) (abs_nonneg _)
    _ = (∑ k ∈ range (n+1), |w k|) * (Real.log n * (2 * (q:ℝ)/n)) := by rw [sum_mul]
    _ ≤ (2*n*Real.log n) * (Real.log n * (2 * (q:ℝ)/n)) :=
      mul_le_mul_of_nonneg_right (w_sum hn) (by positivity)
    _ = _ := by field_simp; ring

end GoldbachGL
