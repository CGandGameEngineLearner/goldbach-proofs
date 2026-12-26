import Conjectures.Goldbach.SurplusAffineHingeMove.HIntegrated
import Conjectures.Goldbach.SurplusAffineHingeMove.HHarmonicOuter
import Conjectures.Goldbach.SurplusAffineHingeMove.HSampleCore
import Conjectures.Goldbach.SurplusAffineHingeMove.HBundleDefs
namespace NianAffineMove
noncomputable section
open Finset Filter
open scoped Classical

namespace Middle

lemma u_nn (N w : ℕ) : 0 ≤ u N w :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

lemma u_le {N w : ℕ} (hl : 0 < Real.log N) (hw : 1 ≤ w) (hu : w ≤ N) : u N w ≤ 1 :=
  (div_le_one hl).mpr (Real.log_le_log (Nat.cast_pos.mpr hw) (Nat.cast_le.mpr hu))

lemma harmonic_eq (N s : ℕ) {w : ℕ} (hw : 1 ≤ w) :
    harmonic N s w = oddEuler w / (w:ℝ) * Real.exp ((s:ℝ)*u N w) := by
  have h0 : (0:ℝ) < w := Nat.cast_pos.mpr hw
  unfold harmonic u
  rw [Real.rpow_sub_one h0.ne', Real.rpow_def_of_pos h0,
    show Real.log w * ((s:ℝ)/Real.log N) = s * (Real.log w / Real.log N) by ring]
  ring

lemma amp_nn (w : ℕ) : 0 ≤ oddEuler w / (w:ℝ) :=
  div_nonneg (oddEuler_pos _).le (Nat.cast_nonneg _)

lemma tilted {N s w : ℕ} {δ : ℝ} (hs : 1 ≤ s) (hw : w ∈ smoothAt N s δ) :
    oddEuler w / (w:ℝ) ≤ Real.exp (1-δ*s/2) * harmonic N s w := by
  obtain ⟨h,_,ht⟩ := mem_filter.mp hw
  have hp : (0:ℝ) < s := Nat.cast_pos.mpr hs
  have he : 0 ≤ 1 - δ*s/2 + (s:ℝ)*u N w := by
    have hh := mul_le_mul_of_nonneg_left ht hp.le
    rw [mul_add,mul_one_div,div_self hp.ne'] at hh
    linarith only [hh]
  rw [harmonic_eq N s (mem_Icc.mp h).1, mul_left_comm, ← Real.exp_add]
  exact le_mul_of_one_le_right (amp_nn _) (Real.one_le_exp he)

lemma G_zero {N w : ℕ} (hl : 0 < Real.log N) (hwN : w ≤ N) {z : ℝ} (hz : 1 ≤ z) :
    G N w z = 0 := by
  refine Finset.sum_eq_zero fun d hd => ?_
  have hdw := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd)
  have h := u_le hl (Nat.pos_of_mem_divisors hd) (hdw.trans hwN)
  rw [max_eq_left (sub_nonpos.mpr (h.trans hz)),mul_zero]

lemma swing_zero {N w : ℕ} (hl : 0 < Real.log N) (hwN : w ≤ N) {z h : ℝ} (hz : 2 ≤ z)
    (hh : |h| ≤ 1) (b : Bool) : swing b h (G N w) z = 0 := by
  have hs : 1 ≤ z+h := by linarith [(abs_le.mp hh).1]
  simp [swing,G_zero hl hwN (by linarith : 1 ≤ z),G_zero hl hwN hs]

lemma charge_eq {N v w p : ℕ} {h a : ℝ} (hl : 0 < Real.log N) (hwN : w ≤ N)
    (hh : |h| ≤ 1) (b : Bool) :
    pairCharge N v w p b h a =
      swing b h (G N w) (a+(-1)*u N p) +
      swing b (-h) (G N w) (min 2 (u N (rad v)+u N (rad w)-a) + 1*u N p) := by
  unfold pairCharge
  rw [neg_one_mul,← sub_eq_add_neg,one_mul]
  let x := u N (rad v)+u N (rad w)-a
  rcases le_total x 2 with ht|ht
  · rw [min_eq_right ht]
  · rw [min_eq_left ht]
    have hp := u_nn N p
    have hh' : |-h| ≤ 1 := by rwa [abs_neg]
    rw [swing_zero hl hwN (show 2 ≤ x+u N p by linarith) hh',
      swing_zero hl hwN (show 2 ≤ 2+u N p by linarith) hh']

def I (N w : ℕ) (b : Bool) (h : ℝ) : ℝ := ∫ t in (-4:ℝ)..4, swing b h (G N w) t
lemma I_nn (N w : ℕ) (b : Bool) (h : ℝ) : 0 ≤ I N w b h :=
  intervalIntegral.integral_nonneg (by norm_num) (fun x _ => swing_nonneg _ _ _ x)

def SampleAt (N : ℕ) (C : ℝ) :=
    ∀ (s w : ℕ) (P : Finset ℕ) (b : Bool) (h A k : ℝ),
      1≤s → (s:ℝ)^2 ≤ Real.log N → 1≤w → w≤N → |h|≤1 → |A|≤2 → (k=1 ∨ k= -1) →
      (∀ p∈P, p.Prime ∧ p≤N ∧ 1≤2*(s:ℝ)*u N p) →
      (∑ p∈P, oddEuler p / (p:ℝ) * swing b h (G N w) (A+k*u N p)) ≤
        C*s*(I N w b h + (2:ℝ)^w.primeFactors.card / (Real.log N)^8)

lemma sample_pair {N s w : ℕ} {C : ℝ} (hS : SampleAt N C) (hl : 0 < Real.log N)
    (hs : 1 ≤ s) (hs' : (s:ℝ)^2 ≤ Real.log N) (hw : 1 ≤ w) (hwN : w ≤ N)
    (v : ℕ) (b : Bool) {h a : ℝ} (hh : |h| ≤ 1) (ha : |a| ≤ 1) :
    (∑ p ∈ primesAt N s, oddEuler p/(p:ℝ) * pairCharge N v w p b h a) ≤
      C*s*(I N w b h + I N w b (-h) + 2*((2:ℝ)^w.primeFactors.card / (Real.log N)^8)) := by
  have hp : ∀ p∈primesAt N s, p.Prime ∧ p≤N ∧ 1≤2*(s:ℝ)*u N p := by
    intro p hp
    obtain ⟨hm,hp,hv⟩ := mem_filter.mp hp
    exact ⟨hp,(mem_Icc.mp hm).2,hv⟩
  have hd := hS s w (primesAt N s) b h a (-1) hs hs' hw hwN hh (by linarith)
    (Or.inr rfl) hp
  have hm : |min 2 (u N (rad v)+u N (rad w)-a)| ≤ 2 := by
    refine abs_le.mpr ⟨le_min (by norm_num) ?_,min_le_left _ _⟩
    linarith [(abs_le.mp ha).2,u_nn N (rad v),u_nn N (rad w)]
  have hu := hS s w (primesAt N s) b (-h) _ 1 hs hs' hw hwN (by rwa [abs_neg]) hm
    (Or.inl rfl) hp
  simp_rw [charge_eq hl hwN hh b,mul_add,sum_add_distrib]
  linarith only [hd,hu]

end Middle

theorem firstBound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ (b : Bool) (h : ℝ),
      firstBundle N b h ≤ C * gain b h := by
  obtain ⟨C,hC,ht⟩ := harmonic_third
  refine ⟨4*C,by positivity,?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht,hlog.eventually_ge_atTop 1] with N he hL
  change 1 ≤ Real.log N at hL
  have hl := zero_lt_one.trans_le hL
  intro b h
  have hb : ∀ w ∈ Icc 1 N, 1 ≤ w ∧ w ≤ N ∧ smooth N 1 w := by
    intro w hw
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hw
    refine ⟨h₁,h₂,fun p hp => ?_⟩
    rw [Nat.cast_one,one_mul]
    exact Middle.u_le hl (Nat.prime_of_mem_primeFactors hp).one_le
      ((Nat.le_of_dvd h₁ (Nat.dvd_of_mem_primeFactors hp)).trans h₂)
  have hf := he 1 (Icc 1 N) le_rfl (by simpa using hL) hb
  have hg := Peel.gain_nn b h
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left hf
    (show 0 ≤ 4*gain b h by positivity)) (le_of_eq (by ring)))
  rw [Finset.mul_sum]
  unfold firstBundle
  refine sum_le_sum fun w hw => ?_
  rw [firstCharge,mul_left_comm (oddEuler w/(w:ℝ)),mul_assoc (4:ℝ) (gain b h)]
  have he' : oddEuler w/(w:ℝ) ≤ harmonic N 1 w := by
    rw [Middle.harmonic_eq N 1 (mem_Icc.mp hw).1]
    exact le_mul_of_one_le_right (Middle.amp_nn _)
      (Real.one_le_exp (mul_nonneg (by positivity) (Middle.u_nn N w)))
  have ht' : 0 ≤ ∏ p ∈ w.primeFactors, (u N p)^(1/3:ℝ) :=
    prod_nonneg fun p _ => Real.rpow_nonneg (Middle.u_nn N p) _
  linarith only [mul_le_mul_of_nonneg_right he' (mul_nonneg (show 0 ≤ 4 * gain b h by positivity) ht')]

end
end NianAffineMove
