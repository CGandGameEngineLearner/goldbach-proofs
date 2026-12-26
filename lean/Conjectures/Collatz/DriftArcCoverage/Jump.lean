import Conjectures.Collatz.DriftArcCoverage.Base

/-! The integer part of the translated logarithm gives a potential on
the finite invariant set. Each odd step contributes two adjacent arcs,
while each even step decreases the potential difference by one. -/
noncomputable section
namespace DAC
open Finset DWB CollatzDriftPairs

private theorem phase_halve {n : ℕ} (hn : 0 < n) (he : n % 2 = 0) :
    phase (n/2) = phase n - 1 := by
  have h : 0 < n/2 := by omega
  have e : phase (2*(n/2)) = 1 + phase (n/2) := by
    unfold phase
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity),add_div,
      div_self log_two_pos.ne']
  rw [show 2*(n/2) = n by omega] at e
  linarith

private theorem phase_width : 0 ≤ phase 3 - 1 ∧ phase 3 - 1 ≤ 1 := by
  unfold phase
  norm_num only [Nat.cast_ofNat]
  have h := log_two_pos
  have e := Real.log_le_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≤ 2^2)
  rw [Real.log_pow] at e
  norm_num at e
  constructor
  · apply sub_nonneg.mpr
    rw [le_div_iff₀ h,one_mul]
    exact Real.log_le_log (by norm_num) (by norm_num)
  · apply sub_le_iff_le_add.mpr
    rw [div_le_iff₀ h]
    linarith

def height (a : ℝ) (x : ℕ) : ℝ := ⌊a - phase x⌋

theorem jump
    (formula : ∀ l w a : ℝ, 0 ≤ w → w ≤ 1 →
      arc l w a = (⌊a-l⌋:ℝ) - (⌊a-l-w⌋:ℝ))
    (a : ℝ) {x : ℕ} (hx : 0 < x) :
    height a x - height a (T x) + 1 =
      if x % 2 = 1 then arc (phase x) (phase 3 - 1) a + light x a + 1 else 0 := by
  have hi := phase_width
  by_cases he : x % 2 = 0
  · have hn : x % 2 ≠ 1 := by omega
    rw [ite_eq_right hn,T,ite_eq_left he,height,height,phase_halve hx he,
      show a - (phase x - 1) = a - phase x + 1 by ring,Int.floor_add_one]
    push_cast
    ring
  have ho : x % 2 = 1 := by omega
  have h3 : phase (3*x) = phase 3 + phase x := by
    unfold phase
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_div]
  have h1 : 0 ≤ slope x ∧ slope x ≤ 1 := by
    simpa using slope_bounds (Y:=1) (y:=x) le_rfl hx
  rw [ite_eq_left ho,light,formula _ _ _ hi.1 hi.2,formula _ _ _ h1.1 h1.2,
    T,ite_eq_right he,height,height,phase_halve (by omega) (by omega),
    show a - phase x - (phase 3 - 1) = a - phase (3*x) + 1 by rw [h3];ring,
    show a - phase (3*x) - slope x = a - phase (3*x+1) by unfold CollatzDriftPairs.slope;ring,
    show a - (phase (3*x+1) - 1) = a - phase (3*x+1) + 1 by ring,
    Int.floor_add_one,Int.floor_add_one]
  push_cast
  ring

def visits (O : Finset ℕ) (a : ℝ) : ℝ :=
  ((O.filter (fun x => Int.fract (a - phase x) < phase 3 - 1)).card : ℝ)

theorem telescope
    (formula : ∀ l w a : ℝ, 0 ≤ w → w ≤ 1 →
      arc l w a = (⌊a-l⌋:ℝ) - (⌊a-l-w⌋:ℝ))
    {S : Finset ℕ} (hs : Good S) (a : ℝ) :
    visits (odds S) a + read (odds S) a = (S.card:ℝ) - ((odds S).card:ℝ) := by
  have inj : Set.InjOn T (↑S : Set ℕ) := card_image_iff.mp (by rw [hs.2])
  have tot : ∑ x ∈ S, height a (T x) = ∑ x ∈ S, height a x := by
    rw [←sum_image inj,hs.2]
  have eq : (∑ x ∈ S, (height a x - height a (T x) + 1)) =
      ∑ x ∈ odds S, (arc (phase x) (phase 3 - 1) a + light x a + 1) := by
    rw [odds,sum_filter]
    exact sum_congr rfl (fun x hx => jump formula a (hs.1 x hx))
  have hv : ∑ x ∈ odds S, arc (phase x) (phase 3 - 1) a = visits (odds S) a := by
    simp only [arc,←sum_filter,sum_const,nsmul_eq_mul,mul_one,visits]
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,tot,sub_self,zero_add,
    sum_add_distrib,hv] at eq
  simp only [sum_const,nsmul_eq_mul,mul_one] at eq
  exact eq_sub_of_add_eq eq.symm
end DAC
end
