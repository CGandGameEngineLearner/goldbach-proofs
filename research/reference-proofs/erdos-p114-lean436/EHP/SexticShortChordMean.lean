module

public import EHP.MobiusPairChordMean
public import EHP.ChordBoundaryMass

@[expose] public section
noncomputable section
open Complex Finset MeasureTheory
open scoped ENNReal BigOperators

namespace EHP
namespace ChordTaylorBounds

/-- Rational bounds on the Taylor coefficient when the chord parameter lies in [c,1]. -/
def bounds (x c : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1,1)
  | 1 => (x*c,x)
  | k+2 =>
    let a := bounds x c k
    let b := bounds x c (k+1)
    let u := 2*((k:ℚ)+1)+x
    let v := (k:ℚ)+x
    ((u*min b.1 (c*b.1)-v*a.2)/((k:ℚ)+2),
     (u*max b.2 (c*b.2)-v*a.1)/((k:ℚ)+2))

private theorem scaled_bounds (l z u c C : ℝ) (hl : l≤z) (hu : z≤u)
    (hC : 0≤C) (hc : c≤C) (h1 : C≤1) :
    min l (c*l) ≤ C*z ∧ C*z ≤ max u (c*u) := by
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left hl hC)
    rcases le_total 0 l with h | h
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right hc h)
    · exact (min_le_left _ _).trans (by simpa using mul_le_mul_of_nonpos_right h1 h)
  · apply le_trans (mul_le_mul_of_nonneg_left hu hC)
    rcases le_total 0 u with h | h
    · exact (by simpa using mul_le_mul_of_nonneg_right h1 h : C*u≤u).trans (le_max_left _ _)
    · exact (mul_le_mul_of_nonpos_right hc h).trans (le_max_right _ _)

theorem mem_bounds (x c : ℚ) (hx : 0≤x) (hc : 0≤c) (C : ℝ)
    (hlo : (c:ℝ)≤C) (hhi : C≤1) (k : ℕ) :
    ((bounds x c k).1:ℝ) ≤ chordTaylorCoefficient x C k ∧
      chordTaylorCoefficient x C k ≤ ((bounds x c k).2:ℝ) := by
  have hx' : (0:ℝ)≤x := by exact_mod_cast hx
  have hc' : 0≤C := (Rat.cast_nonneg.mpr hc).trans hlo
  induction k using Nat.twoStepInduction with
  | zero => simp [bounds,chordTaylorCoefficient]
  | one =>
    simp only [bounds,chordTaylorCoefficient,Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_left hlo hx',by simpa using mul_le_mul_of_nonneg_left hhi hx'⟩
  | more k h₀ h₁ =>
    have h := scaled_bounds _ _ _ _ _ h₁.1 h₁.2 hc' hlo hhi
    have hA : 0≤2*((k:ℝ)+1)+(x:ℝ) := by positivity
    have hB : 0≤(k:ℝ)+(x:ℝ) := by positivity
    have hD : 0≤(k:ℝ)+2 := by positivity
    simp only [bounds, chordTaylorCoefficient, Rat.cast_div, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_add, Rat.cast_ofNat, Rat.cast_one, Rat.cast_natCast, Rat.cast_min, Rat.cast_max,
      mul_assoc]
    exact ⟨div_le_div_of_nonneg_right (sub_le_sub (mul_le_mul_of_nonneg_left h.1 hA)
        (mul_le_mul_of_nonneg_left h₀.2 hB)) hD,
      div_le_div_of_nonneg_right (sub_le_sub (mul_le_mul_of_nonneg_left h.2 hA)
        (mul_le_mul_of_nonneg_left h₀.1 hB)) hD⟩

def energy (x c : ℚ) (J : ℕ) : ℚ :=
  ∑ k∈range J, (max 0 (bounds x c k).1)^2

theorem energy_le (x c : ℚ) (hx : 0≤x) (hc : 0≤c) (C : ℝ)
    (hlo : (c:ℝ)≤C) (hhi : C≤1) (J : ℕ) :
    (energy x c J:ℝ) ≤ ∑ k∈range J, chordTaylorCoefficient x C k ^ 2 := by
  simp only [energy,Rat.cast_sum,Rat.cast_pow,Rat.cast_max,Rat.cast_zero]
  apply sum_le_sum
  intro k _
  have h := (mem_bounds x c hx hc C hlo hhi k).1
  rcases le_total 0 ((bounds x c k).1:ℝ) with h₀ | h₀
  · rw [max_eq_right h₀]
    exact pow_le_pow_left₀ h₀ h 2
  · rw [max_eq_left h₀,zero_pow (by decide : 2≠0)]
    exact sq_nonneg _

end ChordTaylorBounds

/-- Nine Taylor coefficients suffice uniformly for sextic chords of half-length at most 1/54. -/
theorem sextic_short_chord_pair_mean (d : ℝ) (hd : d/2≤1/54) :
    PairMeanLowerAt 6 d (21/20) := by
  intro a b ha hb hab
  have hpar := parallelogram_law_with_norm ℝ a b
  rw [ha,hb] at hpar
  have hdist : ‖a-b‖/2≤1/54 := hab ▸ hd
  have hs := pow_le_pow_left₀ (by positivity : 0≤‖a-b‖/2) hdist 2
  have hlo : 4999/5000≤‖a+b‖/2 := by
    by_contra! h
    have h' := sq_lt_sq' (by linarith only [norm_nonneg (a+b)] : -(4999/5000:ℝ)<‖a+b‖/2) h
    nlinarith only [hpar,hs,h']
  have hhi : ‖a+b‖/2≤1 := by linarith only [norm_add_le a b,ha,hb]
  have hcert : (21/20 : ℚ) ≤ ChordTaylorBounds.energy (1/6) (4999/5000) 9 := by decide +kernel
  have h := ChordTaylorBounds.energy_le (1/6) (4999/5000) (by norm_num) (by norm_num)
    (‖a+b‖/2) (by simpa using hlo) hhi 9
  have h' := (Rat.cast_le (K:=ℝ)).mpr hcert
  push_cast at h h'
  exact (ENNReal.ofReal_le_ofReal (h'.trans h)).trans
    (by simpa only [Nat.cast_ofNat,one_div] using
      mobius_pair_chord_taylor_lower a b ha hb (1/6) (by norm_num) 9 (by linarith only [hlo]))

end EHP
