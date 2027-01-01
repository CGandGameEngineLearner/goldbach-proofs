import Mathlib
import Conjectures.Oeis.AngeliniPowerEnvelope.RunningMaximum

namespace Angelini
namespace Folds
variable {a : ℕ → ℕ} (f : Folds a)
include f

theorem starts : a 3 = 2 ∧ a 7 = 3 := by
  have u := f.odd 1 (by decide)
  have v := f.odd 2 (by decide)
  have z := f.odd 3 (by decide)
  have d : a 2 = 1 := (f.dbl 1).trans f.one
  norm_num [Jump, f.one, d] at u v z
  omega

/-- At a position congruent to 3 modulo 8 it is enough to inspect
earlier terms and the two much smaller indices k and 4k-1. -/
theorem off_axis (k : ℕ) (hk : 0 < k) :
    a (8*k+3) ≤ a (8*k+1) ∨
    a (8*k+3) ≤ a (8*k-3) ∨
    a (8*k+3) ≤ 4*a k ∨
    a (8*k+3) ≤ a (4*k-1)+a k := by
  have x : Jump (a (4*k-1)) (a k) (a (4*k+1)) := by
    rw [← f.dbl k]; exact f.pulse (by omega) (by omega)
  have y : Jump (a (8*k-1)) (a k) (a (8*k+1)) := by
    rw [← f.dbl k, ← f.dbl (2*k)]
    exact f.pulse (by omega) (by omega)
  have z : Jump (a (8*k+1)) (a (4*k+1)) (a (8*k+3)) :=
    f.pulse (by omega) (by omega)
  have q : Jump (a (8*k-3)) (a (4*k-1)) (a (8*k-1)) :=
    f.pulse (by omega) (by omega)
  have pos := f.positive (8*k-3) (by omega)
  unfold Jump at x y z q
  omega

end Folds
end Angelini

/-! A monotone majorant which fits the three-scale recurrence exactly. -/
namespace Angelini

structure Profile (w : ℕ → ℝ) : Prop where
  rise : StrictMono w
  zero : w 0 = 0
  two : 1 < w 2
  four : w 4 = 2
  eight : 3 < w 8
  triple : ∀ n : ℕ, 0 < n → 2*w n < w (3*n)
  sextuple : ∀ n : ℕ, 0 < n → 4*w n < w (6*n)
  join : ∀ n : ℕ, 0 < n → w (2*n)+w n < w (4*n)
  cycle : ∀ n, w (8*n) = 2*w (2*n)+2*w n

noncomputable def weight (s : ℝ) (n : ℕ) : ℝ :=
  2*(n : ℝ)^s / ((2 : ℝ)^s)^2

theorem cubic : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ((2 : ℝ)^s)^3 = 2*((2 : ℝ)^s+1) := by
  let g : ℝ → ℝ := fun s => ((2 : ℝ)^s)^3 - 2*((2 : ℝ)^s+1)
  have c : Continuous g := by unfold g; fun_prop
  have a : g 0 < 0 := by norm_num [g]
  have b : 0 < g 1 := by norm_num [g]
  obtain ⟨s,⟨l,r⟩,e⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1)
    c.continuousOn (show 0 ∈ Set.Icc (g 0) (g 1) from ⟨a.le,b.le⟩)
  exact ⟨s,lt_of_le_of_ne l (by rintro rfl; linarith),
    lt_of_le_of_ne r (by rintro rfl; linarith),sub_eq_zero.mp e⟩

theorem weight_mul (s : ℝ) (m n : ℕ) :
    weight s (m*n) = (m:ℝ)^s * weight s n := by
  unfold weight
  rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
  ring

theorem rpow_switch {x : ℝ} (h : 0 ≤ x) (s : ℝ) (n : ℕ) :
    (x^n)^s = (x^s)^n := by
  rw [← Real.rpow_natCast_mul h, mul_comm, Real.rpow_mul_natCast h]

theorem power_profile {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (root : ((2 : ℝ)^s)^3 = 2*((2 : ℝ)^s+1)) : Profile (weight s) := by
  set r := (2:ℝ)^s with er
  have r₀ : 1 < r := Real.one_lt_rpow (by norm_num) hs
  have r₁ : 7/4 < r := by
    by_contra! e
    nlinarith [mul_nonneg (sub_nonneg.mpr e)
      (show (0:ℝ) ≤ r^2+7/4*r+(7/4)^2-2 by nlinarith)]
  have r₂ : r < 2 := by
    rw [er]
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hs'
  have p (n : ℕ) (hn : 0 < n) : 0 < weight s n := by unfold weight; positivity
  have a : (4:ℝ)^s = r^2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, rpow_switch (by norm_num),er]
  have b : (8:ℝ)^s = r^3 := by
    rw [show (8:ℝ) = 2^3 by norm_num, rpow_switch (by norm_num),er]
  have d : (2:ℝ) < 3^s := by
    have aux := Real.rpow_lt_rpow (by norm_num : (0:ℝ) ≤ 8)
      (by norm_num : (8:ℝ) < 3^2) hs
    rw [b, rpow_switch (by norm_num)] at aux
    nlinarith [show (0:ℝ) < 3^s by positivity]
  have e : (4:ℝ) < 6^s := by
    have aux := Real.rpow_lt_rpow (by norm_num : (0:ℝ) ≤ 2^5)
      (by norm_num : (2:ℝ)^5 < 6^2) hs
    rw [rpow_switch (by norm_num), rpow_switch (by norm_num), ← er] at aux
    have lower : (7/4:ℝ)^5 ≤ r^5 := by gcongr
    nlinarith [show (0:ℝ) < 6^s by positivity]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro u v h
    apply div_lt_div_of_pos_right _ (by positivity)
    exact mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow (by positivity) (by exact_mod_cast h) hs) (by norm_num)
  · simp [weight, Real.zero_rpow hs.ne']
  · unfold weight
    rw [Nat.cast_ofNat, ← er, lt_div_iff₀ (by positivity)]
    nlinarith
  · unfold weight
    rw [Nat.cast_ofNat, a, ← er, div_eq_iff (by positivity)]
  · unfold weight
    rw [Nat.cast_ofNat, b, ← er, lt_div_iff₀ (by positivity)]
    nlinarith [mul_pos (sq_pos_of_pos (show 0 < r by linarith))
      (show 0 < 2*r-3 by linarith)]
  · intro n hn
    rw [weight_mul, Nat.cast_ofNat]
    exact mul_lt_mul_of_pos_right d (p n hn)
  · intro n hn
    rw [weight_mul, Nat.cast_ofNat]
    exact mul_lt_mul_of_pos_right e (p n hn)
  · intro n hn
    rw [weight_mul, weight_mul, Nat.cast_ofNat, Nat.cast_ofNat, a, ← er]
    nlinarith [mul_pos (show 0 < r^2-r-1 by nlinarith [sq_nonneg (r-7/4)]) (p n hn)]
  · intro n
    rw [weight_mul, weight_mul, Nat.cast_ofNat, Nat.cast_ofNat, b, ← er, root]
    ring

end Angelini

/-! Transfer to a pointwise bound, without rounding up to the next
power of two. The only possible contact point is the third term. -/
namespace Angelini
variable {a : ℕ → ℕ} {w : ℕ → ℝ}

theorem Profile.initial_bound (p : Profile w) (n : ℕ) (hn : 2 ≤ n)
    (bound : ∀ i < n, (a i : ℝ) ≤ w (i+1))
    (sharp : ∀ i < n, i ≠ 3 → (a i : ℝ) < w (i+1)) :
    (peak a n : ℝ) ≤ w n ∧ (n ≠ 4 → (peak a n : ℝ) < w n) := by
  obtain ⟨i,hi,e⟩ := Finset.exists_mem_eq_sup (Finset.range n)
    ⟨0,Finset.mem_range.mpr (by omega)⟩ a
  rw [Finset.mem_range] at hi
  have one := p.two.trans_le (p.rise.monotone hn)
  rw [peak, e, Nat.cast_max, Nat.cast_one]
  refine ⟨max_le one.le ((bound i hi).trans (p.rise.monotone hi)), fun ne =>
    max_lt one ?_⟩
  by_cases t : i = 3
  · exact (bound i hi).trans_lt (p.rise (by omega))
  exact (sharp i hi t).trans_le (p.rise.monotone hi)

namespace Folds
variable (f : Folds a)
include f

theorem below (p : Profile w) (i : ℕ) (ne : i ≠ 3) :
    (a i : ℝ) < w (i+1) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have bound (j : ℕ) (hj : j < i) : (a j : ℝ) ≤ w (j+1) := by
      by_cases hj' : j = 3
      · subst j
        rw [f.starts.1, show 3+1 = 4 by rfl, p.four]
        norm_num
      exact (ih j hj hj').le
    have past (j : ℕ) (hj : j < i) : (a j : ℝ) < w (i+1) :=
      (bound j hj).trans_lt (p.rise (by omega))
    rcases Nat.even_or_odd i with ⟨j,e⟩ | ⟨j,e⟩
    · by_cases z : i = 0
      · rw [z,f.zero,Nat.cast_zero,← p.zero]
        exact p.rise (by decide)
      have := past j (by omega)
      rw [show a i = a j by rw [show i = 2*j by omega, f.dbl]]
      exact this
    rcases Nat.even_or_odd j with ⟨k,hk⟩ | ⟨k,hk⟩
    · by_cases z : j = 0
      · rw [show i = 1 by omega, f.one, Nat.cast_one]
        exact p.two
      have c := (f.odd j (by omega)).cap
      rw [show a j = a k by rw [show j = 2*k by omega, f.dbl], ← e] at c
      have c' : (a i : ℝ) ≤ max (a (2*j-1) : ℝ) (2*(a k : ℝ)) := by exact_mod_cast c
      refine c'.trans_lt (max_lt (past _ (by omega)) ?_)
      exact (mul_le_mul_of_nonneg_left (bound k (by omega)) (by norm_num : (0:ℝ) ≤ 2)).trans_lt
        ((p.triple (k+1) (by omega)).trans_le (p.rise.monotone (by omega)))
    rcases Nat.even_or_odd k with ⟨l,hl⟩ | ⟨l,hl⟩
    · have e' : i = 8*l+3 := by omega
      have c := f.off_axis l (by omega)
      rw [← e'] at c
      rcases c with c|c|c|c
      · exact (Nat.cast_le.mpr c).trans_lt (past _ (by omega))
      · exact (Nat.cast_le.mpr c).trans_lt (past _ (by omega))
      · have c' : (a i : ℝ) ≤ 4*(a l : ℝ) := by exact_mod_cast c
        exact c'.trans_lt ((mul_le_mul_of_nonneg_left
          (bound l (by omega)) (by norm_num : (0:ℝ) ≤ 4)).trans_lt
          ((p.sextuple (l+1) (by omega)).trans_le (p.rise.monotone (by omega))))
      · have c' : (a i : ℝ) ≤ a (4*l-1) + (a l : ℝ) := by exact_mod_cast c
        have e₁ := (bound (4*l-1) (by omega)).trans
          (p.rise.monotone (show 4*l-1+1 ≤ 2*(2*l+1) by omega))
        have e₂ := (bound l (by omega)).trans (p.rise.monotone (show l+1 ≤ 2*l+1 by omega))
        exact c'.trans_lt ((add_le_add e₁ e₂).trans_lt
          ((p.join (2*l+1) (by omega)).trans_le (p.rise.monotone (by omega))))
    · by_cases z : l = 0
      · rw [show i = 7 by omega, f.starts.2, Nat.cast_ofNat]
        exact p.eight
      have r (n : ℕ) (h : 2 ≤ n) (hi : n ≤ i) :
          (peak a n : ℝ) ≤ w n ∧ (n ≠ 4 → (peak a n : ℝ) < w n) :=
        p.initial_bound n h (fun u hu => bound u (by omega)) (fun u hu => ih u (by omega))
      obtain ⟨b,c⟩ := r (l+1) (by omega) (by omega)
      obtain ⟨d,g⟩ := r (2*(l+1)) (by omega) (by omega)
      have x := (cap_peak a (8*(l+1)) i (by omega)).trans (f.three_scales (l+1))
      have x' : (a i : ℝ) ≤ 2*(peak a (2*(l+1)) : ℝ)+2*(peak a (l+1) : ℝ) := by
        exact_mod_cast x
      rw [show i+1 = 8*(l+1) by omega, p.cycle]
      by_cases t : l+1 = 4
      · specialize g (by omega); linarith
      · specialize c t; linarith

theorem pointwise (p : Profile w) (i : ℕ) :
    (a i : ℝ) ≤ w (i+1) ∧ ((a i : ℝ) = w (i+1) ↔ i = 3) := by
  by_cases e : i = 3
  · subst i
    norm_num [f.starts.1, p.four]
  have h := f.below p i e
  exact ⟨h.le,iff_of_false h.ne e⟩

end Folds
end Angelini
