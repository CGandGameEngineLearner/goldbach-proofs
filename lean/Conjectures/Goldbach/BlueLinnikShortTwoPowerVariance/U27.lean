import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U26
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RLocalSieve
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger027 for the common LinnikFiveUnconditional environment.

/- StepMinor -/
section
/-! Minor arcs and the Fourier energy on multiples of one divisor. -/
namespace Linnik2.Step
open Finset LinnikK3Outside.SteppedVariance MeasureTheory
open scoped Interval
noncomputable section

def Interior (X : ℕ) (Q : ℝ) (A : Set ℝ) : Prop :=
  A ⊆ Set.Ioc (0:ℝ) 1 ∧ MeasurableSet A ∧ ∀ x ∈ A, ∀ h : ℕ, 0 < h → (h:ℝ) ≤ Q →
    (h:ℝ) * Q / X ≤ ‖phase ((h:ℝ)*x) - 1‖

variable {X h : ℕ} {Q : ℝ} {A : Set ℝ} {w : ℕ → ℝ}

theorem sq_int (v : ℕ → ℝ) (N : ℕ) (a : A ⊆ Set.Ioc (0:ℝ) 1) :
    IntegrableOn (fun t => ‖sharpSum N v t‖ ^ 2) A :=
  ((continuous_sharpSum N v).norm.pow 2).integrableOn_Icc.mono_set
    (a.trans Set.Ioc_subset_Icc_self)

theorem sq_sum (v : ℕ → ℝ) (N : ℕ) (a : A ⊆ Set.Ioc (0:ℝ) 1) :
    (∫ x in A, ‖sharpSum N v x‖ ^ 2) ≤ ∑ n ∈ Icc 1 N, v n ^ 2 := by
  rw [← parseval]
  exact setIntegral_mono_set (sq_int v N (Set.Subset.refl _))
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ a)

theorem mult_mass (a : A ⊆ Set.Ioc (0:ℝ) 1) (hw : Taper X w) (h : ℕ) :
    (∫ x in A, ‖sharpSum (2*X) (mult w h) x‖ ^ 2) ≤ (2*(X:ℝ)) / h := by
  refine (sq_sum _ _ a).trans ?_
  have e : (Icc 1 (2*X)).filter (fun n => h ∣ n) =
      (range (2*X).succ).filter (fun n => n ≠ 0 ∧ h ∣ n) := by
    ext n
    simp only [mem_filter,mem_Icc,mem_range]
    omega
  calc
    _ ≤ ∑ n ∈ Icc 1 (2*X), if h ∣ n then (1:ℝ) else 0 := by
      refine sum_le_sum fun n _ => ?_
      rw [mult]
      split
      · simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hw.1 n) 2
      · norm_num
    _ = ((2*X/h:ℕ):ℝ) := by rw [← sum_filter,e,sum_const,Nat.card_multiples',nsmul_eq_mul,mul_one]
    _ ≤ _ := by simpa only [Nat.cast_mul,Nat.cast_ofNat] using
        (Nat.cast_div_le (α:=ℝ) (m:=2*X) (n:=h))

theorem diff_point (p : 0 < X) (hw : Taper X w) (n h : ℕ) :
    diff w h n ^ 2 ≤ (100*(h:ℝ)/X)^2 := by
  have e : h ∣ n+h ↔ h ∣ n := Nat.dvd_add_left dvd_rfl
  simp only [diff,mult,e]
  split
  · have l := hw.2.2 n (n+h) (Nat.le_add_right _ _)
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [abs_sub_comm,le_div_iff₀ (by positivity)]
    simpa only [Nat.cast_add,add_sub_cancel_left] using l
  · simp [sq_nonneg]

theorem small_mass (p : 0 < X) (q : 1 ≤ Q) (v : Q < X)
    (a : Interior X Q A) (hw : Taper X w) (hp : 0 < h) (b : (h:ℝ) ≤ Q) :
    (∫ x in A, ‖sharpSum (2*X) (mult w h) x‖ ^ 2) ≤ 20000 * X / Q := by
  have t : 0 < Q := lt_of_lt_of_le zero_lt_one q
  have l : h < X := by exact_mod_cast b.trans_lt v
  let c := (h:ℝ)*Q/X
  have cp : 0 < c := by unfold c; positivity
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos cp)
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ x in A, ‖sharpSum (2*X) (diff w h) x‖ ^ 2 := by
      refine setIntegral_mono_on ((sq_int _ _ a.1).const_mul _)
        (sq_int _ _ a.1) a.2.1 (fun x hx => ?_)
      rw [diff_id l hw,mul_pow,mul_comm]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ cp.le (a.2.2 x hx h hp b) 2) (sq_nonneg _)
    _ ≤ ∑ n ∈ Icc 1 (2*X), diff w h n ^ 2 := sq_sum _ _ a.1
    _ ≤ ∑ _n ∈ Icc 1 (2*X), (100*(h:ℝ)/X)^2 := sum_le_sum fun n _ => diff_point p hw n h
    _ = c^2 * (20000*X/Q^2) := by
      rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
      unfold c
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) t
      (by nlinarith)) (sq_nonneg _)

theorem minor_mult (p : 0 < X) (q : 1 ≤ Q) (v : Q < X)
    (a : Interior X Q A) (hw : Taper X w) (hp : 0 < h) :
    (∫ x in A, ‖sharpSum (2*X) (mult w h) x‖ ^ 2) ≤ 20000 * X / Q := by
  rcases le_or_gt (h:ℝ) Q with b|b
  · exact small_mass p q v a hw hp b
  have u : 0 < Q := by linarith only [q]
  exact (mult_mass a.1 hw _).trans
    ((div_le_div_of_nonneg_left (by positivity) u b.le).trans
      (div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) X]) u.le))

end
end Linnik2.Step

end

/- StepModel -/
section
/-!
The ratio, Möbius expansion and quadratic majorization adapt
LinnikDoublePowerTwoThirdsSupport.TwoMinorKernel to tapered sums.
-/
namespace Linnik2.Step
open Finset LinnikK3Outside.SteppedVariance MeasureTheory
open scoped Interval
noncomputable section

private lemma ratio_le_card {n : ℕ} (hn : 0 < n) :
    (n:ℝ) / n.totient ≤ (n.divisors.card:ℝ) := by
  have ht := Nat.totient_pos.mpr hn
  rw [div_le_iff₀ (by positivity)]
  have h : n ≤ n.divisors.card * n.totient := calc
    _ = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
    _ ≤ ∑ _d ∈ n.divisors, n.totient := by
      exact sum_le_sum fun d hd =>
        Nat.le_of_dvd ht (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = _ := by rw [sum_const, smul_eq_mul]
  exact_mod_cast h

private lemma model_divisors {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (model d n : ℂ) = ((d:ℂ) / d.totient) *
      ∑ h ∈ d.divisors, if h ∣ n then (ArithmeticFunction.moebius h : ℂ) else 0 := by
  have hg := Nat.gcd_pos_of_pos_right n hd
  have hs : d.divisors.filter (· ∣ n) = (n.gcd d).divisors := by
    ext h
    simp [Nat.mem_divisors, hd.ne', hg.ne', Nat.dvd_gcd_iff, and_comm]
  have hm := congrArg (fun f : ArithmeticFunction ℤ => f (n.gcd d))
    ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hm
  rw [← sum_filter, hs, ← Int.cast_sum, hm]
  by_cases he : n.gcd d = 1 <;> simp [model, Nat.coprime_iff_gcd_eq_one, he]

theorem model_split (N : ℕ) {d : ℕ} (hd : 0 < d) (w : ℕ → ℝ) (x : ℝ) :
    sharpSum N (w*model d) x = ((d:ℂ)/d.totient) *
      ∑ h ∈ d.divisors, (ArithmeticFunction.moebius h:ℂ) * sharpSum N (mult w h) x := by
  unfold sharpSum
  simp only [Pi.mul_apply,Complex.ofReal_mul,model_divisors hd,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => sum_congr rfl fun n _ => ?_
  by_cases g : h ∣ n
  · simp only [mult,g,ite_true]
    ring
  simp [mult,g]

theorem model_point (N : ℕ) {d : ℕ} (hd : 0 < d) (w : ℕ → ℝ) (x : ℝ) :
    ‖sharpSum N (w*model d) x‖^2 ≤ (d.divisors.card:ℝ)^3 *
      ∑ h ∈ d.divisors, ‖sharpSum N (mult w h) x‖^2 := by
  let f (h : ℕ) := ‖sharpSum N (mult w h) x‖
  have cs : (∑ h ∈ d.divisors, f h)^2 ≤
      (d.divisors.card:ℝ) * ∑ h ∈ d.divisors, f h^2 := sq_sum_le_card_mul_sum_sq
  have a : ‖sharpSum N (w*model d) x‖ ≤ (d.divisors.card:ℝ) * ∑ h ∈ d.divisors, f h := by
    rw [model_split _ hd,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
    refine mul_le_mul (ratio_le_card hd) ((norm_sum_le _ _).trans ?_) (norm_nonneg _) (by positivity)
    refine sum_le_sum fun h _ => ?_
    rw [norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  refine (pow_le_pow_left₀ (norm_nonneg _) a 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left cs (sq_nonneg _)).trans_eq ?_
  unfold f
  ring

theorem minor_model {X d : ℕ} {Q : ℝ} {A : Set ℝ} {w : ℕ → ℝ}
    (p : 0 < X) (q : 1 ≤ Q) (v : Q < X)
    (a : Interior X Q A) (hw : Taper X w) (hd : 0 < d) :
    (∫ x in A, ‖sharpSum (2*X) (w*model d) x‖^2) ≤
      (d.divisors.card:ℝ)^4 * (20000*X/Q) := by
  let F (h : ℕ) (x : ℝ) := ‖sharpSum (2*X) (mult w h) x‖^2
  have t (h : ℕ) (_ : h ∈ d.divisors) : IntegrableOn (F h) A := sq_int _ _ a.1
  calc
    _ ≤ ∫ x in A, (d.divisors.card:ℝ)^3 * ∑ h ∈ d.divisors, F h x :=
      setIntegral_mono_on (sq_int _ _ a.1) ((integrable_finsetSum _ t).const_mul _)
        a.2.1 (fun x _ => model_point _ hd w x)
    _ ≤ (d.divisors.card:ℝ)^3 * ∑ _h ∈ d.divisors, (20000*X/Q) := by
      rw [integral_const_mul,integral_finsetSum _ t]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun h hh => ?_) (by positivity)
      exact minor_mult p q v a hw (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hh) hd)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

end
end Linnik2.Step

end

/- OrbitMultiple -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp ArithmeticFunction

def multiple (h : ℕ) (X : ℕ) (t : ℝ) : ℂ :=
  sharpSum X (Step.mult (fun _ => 1) h) t

lemma multi_formula (hh : 0 < h) (X : ℕ) (θ : ℝ) :
    multiple h X θ = phase (h*θ) * B (X/h) (h*θ) := by
  rw [multiple,sharpSum,B_eq_sum,mul_sum]
  simp only [Step.mult,apply_ite Complex.ofReal,Complex.ofReal_zero,Complex.ofReal_one,
    ite_mul,one_mul,zero_mul,←sum_filter]
  symm
  refine sum_bij (fun i _ => h*(i+1)) ?_ ?_ ?_ ?_
  · intro i hi
    have hu := (Nat.le_div_iff_mul_le hh).mp (mem_range.mp hi)
    exact mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.mul_pos hh (Nat.succ_pos _),by rwa [mul_comm]⟩,dvd_mul_right ..⟩
  · intro i _ j _ e
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hh e)
  · intro n hn
    obtain ⟨hn',⟨k,rfl⟩⟩ := mem_filter.mp hn
    obtain ⟨hp,hx⟩ := mem_Icc.mp hn'
    cases k with
    | zero => simp at hp
    | succ k =>
      refine ⟨k,mem_range.mpr ((Nat.le_div_iff_mul_le hh).mpr ?_),rfl⟩
      rwa [Nat.mul_comm]
  intro i _
  rw [←phase_add]
  push_cast
  congr 1
  ring

lemma multiple_bound (hh : 0 < h) (X : ℕ) :
    ‖multiple h X θ‖ * ‖phase (h*θ)-1‖ ≤ 2 := by
  rw [multi_formula hh,norm_mul,norm_phase,one_mul,←norm_mul,B,geom_sum_mul]
  refine (norm_sub_le ..).trans ?_
  simp only [norm_pow,norm_phase,one_pow,norm_one]
  norm_num

lemma away (hh : 0 < h) (X : ℕ)
    (hz : 1 ≤ C * ‖phase (h*θ)-1‖) :
    ‖multiple h X θ‖ ≤ 2*C := by
  have hp : 0 < ‖phase (h*θ)-1‖ := lt_of_le_of_ne (norm_nonneg _) (by
    intro e; rw [←e,mul_zero] at hz; norm_num at hz)
  exact le_of_mul_le_mul_right ((multiple_bound hh X).trans
    (by rw [mul_assoc];linarith only [hz])) hp


end
end Linnik2.Orbit

end

/- OrbitBase -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp ArithmeticFunction

def bead (d : ℕ) (z : ℤ) : ℝ :=
  (moebius d:ℝ) / d.totient * ramSum d z.natAbs
def column (d : ℕ) (n : ℕ) := bead d n

lemma bead_terms (hd : 0 < d) (n : ℕ) :
    (column d n:ℂ) = ∑ h ∈ d.divisors,
      ((moebius d:ℂ)/(d.totient:ℂ) * ((moebius (d/h):ℂ)*h)) *
      (Step.mult (fun _ => 1) h n:ℂ) := by
  have hg := Nat.gcd_pos_of_pos_left n hd
  have he : d.divisors.filter (· ∣ n) = (d.gcd n).divisors := by
    ext h
    simp [Nat.mem_divisors,hd.ne',hg.ne',Nat.dvd_gcd_iff]
  simp only [Step.mult,apply_ite Complex.ofReal,Complex.ofReal_zero,Complex.ofReal_one,
    mul_ite,mul_one,mul_zero,←sum_filter,he,←mul_sum]
  unfold column bead ramSum
  push_cast
  simp

lemma bead_sharp (hd : 0 < d) (X : ℕ) (θ : ℝ) :
    sharpSum X (column d) θ = ∑ h ∈ d.divisors,
      ((moebius d:ℂ)/(d.totient:ℂ) * ((moebius (d/h):ℂ)*h)) * multiple h X θ := by
  simp only [sharpSum,multiple,bead_terms hd,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

def remCoeff (d h : ℕ) : ℂ :=
  (d:ℂ)/d.totient * moebius h - (moebius d:ℂ)/(d.totient:ℂ) * ((moebius (d/h):ℂ)*h)

lemma compare (hd : 0 < d) (X : ℕ) (θ : ℝ) :
    sharpSum X (model d) θ - sharpSum X (column d) θ =
    ∑ h ∈ d.divisors, remCoeff d h * multiple h X θ := by
  have ht : (fun _ : ℕ => (1:ℝ))*model d=model d := by ext; simp
  have hy := Step.model_split X hd (fun _ => 1) θ
  rw [ht] at hy
  rw [hy,bead_sharp hd,mul_sum,←sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [remCoeff,sub_mul,←mul_assoc];rfl


end
end Linnik2.Orbit

end

/- OrbitRem -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp ArithmeticFunction

lemma mob_small (h : ℕ) : ‖(moebius h:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast abs_moebius_le_one

lemma rem_bound (hd : 0 < d) (hh : h ≤ d) :
    ‖remCoeff d h‖ ≤ 2 * d := by
  have hp := Nat.totient_pos.mpr hd
  have hu : (1:ℝ) ≤ d.totient := by exact_mod_cast hp
  refine (norm_sub_le ..).trans ?_
  simp only [norm_div,norm_mul,Complex.norm_natCast]
  calc
    _ ≤ (d:ℝ)/1*1+1/1*(1*d) := by gcongr <;> exact mob_small _
    _ = _ := by ring

lemma rem_self (hd : 0 < d) : remCoeff d d = 0 := by
  unfold remCoeff
  rw [Nat.div_self hd]
  simp
  ring

def First (d H : ℕ) (θ : ℝ) :=
  ∀ h : ℕ, 0 < h → h < d → 1 ≤ 8*H*‖phase (h*θ)-1‖

lemma model_bound (hd : 0 < d) (h : First d H θ) (X : ℕ) :
    ‖sharpSum X (model d) θ - sharpSum X (column d) θ‖ ≤ 32*H*(d:ℝ)^2 := by
  rw [compare hd]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _h ∈ d.divisors, (2*(d:ℝ))*(2*(8*H)) := by
      refine sum_le_sum fun i hi => ?_
      have hm := Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hi)
      have hp := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hi) hd
      rcases hm.eq_or_lt with rfl|hl
      · rw [rem_self hd,zero_mul,norm_zero];positivity
      rw [norm_mul]
      exact mul_le_mul (rem_bound hd hm) (away hp _ (h i hp hl)) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      have hb : d.divisors ⊆ Icc 1 d := by
        intro i hi
        exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hi) hd,
          Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hi)⟩
      have hc : d.divisors.card ≤ d := by simpa using card_le_card hb
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hc)
        (by positivity : (0:ℝ) ≤ 2*d*(2*(8*H)))).trans_eq (by ring)


end
end Linnik2.Orbit

end

/- OrbitChoice -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}


def tight (H : ℕ) (x θ : ℝ) := 2048*(H:ℝ)^2*|θ-x| ≤ 1

lemma drift {x : ℝ} (hx : tight H x θ) (hi : i ≤ 32*H) :
    |8*H*‖phase (i*θ)-1‖ - 8*H*‖phase (i*x)-1‖| ≤ 1 := by
  rw [←mul_sub,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 8*H)]
  refine (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity)).trans ?_
  rw [sub_sub_sub_cancel_right,show (i:ℝ)*θ=i*x+i*(θ-x) by ring,phase_add,
    ←mul_sub_one,norm_mul,norm_phase,one_mul]
  have h := Block.phase_dist ((i:ℝ)*(θ-x)) 0
  rw [Int.cast_zero,sub_zero,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  have ht : (i:ℝ) ≤ 32*H := by exact_mod_cast hi
  calc
    _ ≤ 8*H*(8*(32*H*|θ-x|)) := by gcongr
    _ = 2048*(H:ℝ)^2*|θ-x| := by ring
    _ ≤ 1 := hx

lemma promising (hh : 0 < H) (x : ℝ) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 32*H ∧ ∀ θ, tight H x θ →
      (H:ℝ)*‖phase (d*θ)-1‖ ≤ 1/2 ∧ First d H θ := by
  let P (i : ℕ) := 0 < i ∧ i ≤ 32*H ∧ 8*H*‖phase (i*x)-1‖ ≤ 2
  have ex : ∃ d, P d := by
    obtain ⟨d,h₀,h₁,h₂⟩ := Block.choose_step (show 0 < 32*H by omega) x
    have ha := h₂ 1
    rw [Nat.mul_one,Nat.cast_one,mul_one,Nat.cast_mul,Nat.cast_ofNat] at ha
    exact ⟨d,h₀,h₁,by linarith only [(le_div_iff₀ (by positivity)).mp ha]⟩
  classical
  obtain ⟨hp,hl,ha⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,hp,hl,fun θ hx => ⟨?_,?_⟩⟩
  · linarith only [(abs_le.mp (drift hx hl)).2,ha]
  intro i hi hs
  have e := hs.le.trans hl
  have ha : ¬8*H*‖phase (i*x)-1‖ ≤ 2 :=
    fun g => Nat.find_min ex hs ⟨hi,e,g⟩
  linarith only [(abs_le.mp (drift hx e)).1,ha]


end
end Linnik2.Orbit

end

/- OrbitPrice -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp ArithmeticFunction

def toll (X H : ℕ) := (32:ℝ)*H*(32*H)^2 / X
def tariff (C : ℝ) (X H : ℕ) := 2*(C*logScale X^5/H + X*toll X H^2)

lemma split_norm (a b : ℂ) : ‖a+b‖^2 ≤ 2*(‖a‖^2+‖b‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  linarith only [sq_nonneg (‖a‖-‖b‖)]

lemma bill [NeZero X] {y : ZMod X} (hd : 0 < d) (he : d ≤ 32*H)
    (ha : First d H (ang y)) :
    ‖freq vonMangoldt y - freq (column d) y‖^2 ≤
      2*(‖freq (errorCoeff d) y‖^2+toll X H^2) := by
  have hb : freq vonMangoldt y - freq (column d) y =
      freq (errorCoeff d) y + (sharpSum X (model d) (ang y) -
        sharpSum X (column d) (ang y))/X := by
    simp only [freq,sharpSum,errorCoeff,Complex.ofReal_sub,sub_mul,sum_sub_distrib]
    ring
  have hx : (d:ℝ) ≤ 32*H := by exact_mod_cast he
  have hl := model_bound hd ha X
  rw [hb]
  refine (split_norm ..).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num))
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  rw [norm_div,Complex.norm_natCast,toll]
  exact div_le_div_of_nonneg_right (hl.trans (by gcongr)) (Nat.cast_nonneg _)

theorem assign :
    ∃ C : ℝ, 0 < C ∧ ∀ X H : ℕ, ∀ [NeZero X], 0 < H → 32*H*H ≤ X →
      ∀ x : ℝ, ∃ d : ℕ, d ∈ Icc 1 (32*H) ∧
      ∀ A : Finset (ZMod X), (∀ y ∈ A, tight H x (ang y)) →
      ∑ y ∈ A, ‖freq vonMangoldt y - freq (column d) y‖^2 ≤ tariff C X H := by
  obtain ⟨C,hC,h⟩ := cell_bound
  refine ⟨C,hC,?_⟩
  intro X H _ hp hh x
  obtain ⟨d,hd,he,hr⟩ := promising hp x
  refine ⟨d,mem_Icc.mpr ⟨hd,he⟩,?_⟩
  intro A ha
  have hs := h X d H hd hp ((Nat.mul_le_mul_right H he).trans hh) A
    (fun y hy => (hr _ (ha y hy)).1)
  have hc : A.card ≤ X := (card_le_univ A).trans_eq (ZMod.card X)
  refine (sum_le_sum (fun y hy => bill hd he (hr _ (ha y hy)).2)).trans ?_
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,tariff]
  exact mul_le_mul_of_nonneg_left (add_le_add hs
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (sq_nonneg _))) (by norm_num)


end
end Linnik2.Orbit

end

/- OrbitCover -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp ArithmeticFunction

def Covered [NeZero X] (H : ℕ) (T : Finset (ZMod X)) (S : Finset ℝ) :=
  ∀ y ∈ T, ∃ θ ∈ S, tight H θ (ang y)

theorem cover :
    ∃ C : ℝ, 0 < C ∧ ∀ X H : ℕ, ∀ [NeZero X], 0 < H → 32*H*H ≤ X →
      ∀ T : Finset (ZMod X), ∀ S : Finset ℝ, Covered H T S →
      ∃ d : ZMod X → ℕ, (∀ y ∈ T, d y ∈ Icc 1 (32*H)) ∧
        ∑ y ∈ T, ‖freq vonMangoldt y - freq (column (d y)) y‖^2 ≤
          (S.card:ℝ) * tariff C X H := by
  classical
  obtain ⟨C,hC,h⟩ := assign
  refine ⟨C,hC,?_⟩
  intro X H _ hp hh T S hc
  choose d hd hb using h X H hp hh
  choose! f hf hg using hc
  refine ⟨fun y => d (f y),fun _ _ => hd _,?_⟩
  have hm : ∀ y ∈ T, f y ∈ S := hf
  rw [←sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ _i ∈ S, tariff C X H := by
      refine sum_le_sum fun θ _ => ?_
      have u : ∀ y ∈ T.filter (fun y => f y = θ), tight H θ (ang y) := by
        intro y hy
        obtain ⟨hy,e⟩ := mem_filter.mp hy
        exact e ▸ hg _ hy
      refine le_trans (le_of_eq ?_) (hb θ _ u)
      refine sum_congr rfl ?_
      intro y hy
      simp only [(mem_filter.mp hy).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul]


end
end Linnik2.Orbit

end

/- OrbitReplica -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp ArithmeticFunction

def rep [NeZero X] (x : ZMod X) := (x-1).val+1
def replica (X : ℕ) [NeZero X] (f : ℕ → ℝ) (x : ZMod X) := f (rep x)

lemma rep_one [NeZero X] {j : ℕ} (hj : j < X) : rep ((j:ZMod X)+1) = j+1 := by
  rw [rep,add_sub_cancel_right,ZMod.val_natCast_of_lt hj]

lemma rep_cast [NeZero X] (x : ZMod X) : (rep x:ZMod X) = x := by
  rw [rep,Nat.cast_add,Nat.cast_one,natCast_zmod_val,sub_add_cancel]

lemma rep_full [NeZero X] {R : Type*} [AddCommMonoid R] (f : ZMod X → R) :
    ∑ x, f x = ∑ j ∈ range X, f (j+1) := by
  refine sum_bij (fun x _ => (x-1).val) (fun x _ => mem_range.mpr (ZMod.val_lt _)) ?_ ?_ ?_
  · exact fun _ _ _ _ he => sub_left_inj.mp (ZMod.val_injective _ he)
  · intro j hj
    refine ⟨(j:ZMod X)+1,mem_univ _,?_⟩
    rw [add_sub_cancel_right,ZMod.val_natCast_of_lt (mem_range.mp hj)]
  · intro x _
    rw [natCast_zmod_val,sub_add_cancel]

lemma replica_freq [NeZero X] (f : ℕ → ℝ) (y : ZMod X) :
    coeff (replica X f) y = freq f y := by
  simp only [coeff,replica,freq,sharpSum]
  congr 1
  refine sum_bij (fun x _ => rep x) ?_ ?_ ?_ ?_
  · exact fun x _ => mem_Icc.mpr ⟨Nat.succ_pos _,ZMod.val_lt _⟩
  · intro i _ j _ he
    rw [← rep_cast i,he,rep_cast]
  · intro i hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    refine ⟨((i-1:ℕ):ZMod X)+1,mem_univ _,?_⟩
    rw [rep_one (by omega)]
    omega
  intro x _
  rw [←char_mul,rep_cast,mul_comm x]


end
end Linnik2.Orbit

end

/- OrbitPeriod -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp ArithmeticFunction
open Skew.Band.Mean

lemma bead_perm (hd : 0 < d) : Function.Periodic (bead d) d := by
  intro x
  have h : d ∈ Icc 1 d := mem_Icc.mpr ⟨hd,le_rfl⟩
  rw [bead,bead,div_ram h,div_ram h,GBLin.ShiftSel.series,GBLin.ShiftSel.series]
  refine congrArg (_*·) (sum_congr rfl fun i _ => ?_)
  by_cases hi : i ∣ d
  · simp only [dvd_add_left (Int.natCast_dvd_natCast.mpr hi)]
  simp [Skew.Band.Mean.coeff,hi]

lemma bead_congr (hd : 0 < d) {a b : ℤ} (e : (a:ZMod d)=b) :
    bead d a = bead d b := by
  obtain ⟨m,hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b d).mp e
  rw [show b=a+m*(d:ℤ) by linarith only [hm] ]
  symm
  simpa using (bead_perm hd).zsmul m a

lemma vanish [NeZero X] (F : ZMod X → ℝ) {y : ZMod X} (w : ZMod X)
    (hy : w*y ≠ 0) (hf : ∀ z, F (z+w)=F z) :
    Spectral.coeff F y = 0 := by
  have h : stdAddChar (w*y) * Spectral.coeff F y = Spectral.coeff F y := by
    rw [Spectral.coeff,←mul_div_assoc,mul_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.addRight w) _ _ fun z => ?_
    simp only [Equiv.coe_addRight,hf]
    rw [mul_left_comm,←AddChar.map_add_eq_mul,mul_add,mul_comm w,add_comm (y*w)]
  by_contra he
  have hg : stdAddChar (w*y)=1 := mul_right_cancel₀ he (h.trans (one_mul _).symm)
  exact hy (ZMod.injective_stdAddChar (hg.trans stdAddChar.map_zero_eq_one.symm))

lemma column_off [NeZero X] (hd : 0 < d) (hw : d ∣ W) (hx : W ∣ X)
    {y : ZMod X} (hy : (W:ZMod X)*y ≠ 0) : freq (column d) y = 0 := by
  rw [←replica_freq]
  refine vanish _ _ hy fun z => bead_congr hd ?_
  have e : (rep (z+(W:ZMod X)):ZMod X) = (rep z:ZMod X) + (W:ZMod X) := by simp only [rep_cast]
  have g := (ZMod.natCast_eq_natCast_iff _ _ _).mp
    (show (rep (z+(W:ZMod X)):ZMod X) = ↑(rep z+W) by rw [Nat.cast_add,e])
  rw [Int.cast_natCast,Int.cast_natCast,(ZMod.natCast_eq_natCast_iff _ _ _).mpr
    (g.of_dvd (hw.trans hx)),Nat.cast_add,(ZMod.natCast_eq_zero_iff _ _).mpr hw,add_zero]


end
end Linnik2.Orbit

end

/- OrbitBound -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp ArithmeticFunction
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type*} [Fintype ι] {V : ι → ℕ}

lemma bead_zero (hd : ¬Squarefree d) (x : ℤ) : bead d x=0 := by
  simp [bead,moebius_eq_zero_of_not_squarefree hd]

lemma bead_le (d : ℕ) (x : ℤ) : |bead d x| ≤ 1 := by
  by_cases hd : Squarefree d
  · rw [bead,div_mul_eq_mul_div,Row.ramAll d _ hd,Finset.abs_prod]
    refine prod_le_one₀ (fun _ _ => abs_nonneg _) ?_
    intro p hp
    have ht : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    unfold aloc
    split
    · norm_num
    have hm : (1:ℝ) ≤ p-1 := by linarith
    rw [abs_of_nonneg (div_nonneg zero_le_one (zero_le_one.trans hm))]
    exact (div_le_one (by linarith)).mpr hm
  simpa only [bead_zero hd,abs_zero] using (zero_le_one : (0:ℝ) ≤ 1)

lemma bead_corr (hd : 0 < d) (a b : ℤ) :
    (1/(d:ℝ))*(∑ j ∈ range d, bead d (j+a) * bead d (j+b)) =
    ((moebius d:ℝ)/d.totient)^2 * (ramSum d (a-b).natAbs:ℝ) := by
  have h := Row.ram_pair_dvd hd (dvd_refl d) (dvd_refl d) a b
  rw [ite_eq_left rfl] at h
  rw [← h,mul_left_comm (((moebius d:ℝ)/d.totient)^2)]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  unfold bead
  ring

lemma bead_rate (hd : Squarefree d) (z : ℤ) :
    ((moebius d:ℝ)/d.totient)^2 * (ramSum d z.natAbs:ℝ) ≤ Skew.Band.mu d := by
  rw [sq,mul_assoc,←bead,Skew.Band.mu,ite_eq_left hd]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d.totient)]
  have h : |(moebius d:ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
  exact (mul_le_of_le_one_right (by positivity) (bead_le _ _)).trans
    (div_le_div_of_nonneg_right h (by positivity))


end
end Linnik2.Orbit

end

/- OrbitPeak -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp ArithmeticFunction
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type*} [Fintype ι] {V : ι → ℕ}

def peak (d : ℕ) (V : ι → ℕ) :=
  𝔼 i, 𝔼 j, ((moebius d:ℝ)/d.totient)^2 * (ramSum d ((V i:ℤ)-V j).natAbs:ℝ)

def sampleCost (d : ℕ) (V : ι → ℕ) (n : ℕ) :=
  (𝔼 i, column d (n+1+V i))^2

lemma cost_period (hd : 0 < d) (V : ι → ℕ) :
    Function.Periodic (sampleCost d V) d := by
  intro n
  have e (i : ι) : column d (n+d+1+V i) = column d (n+1+V i) := by
    unfold column
    rw [show n+d+1+V i = (n+1+V i)+d by omega,Nat.cast_add]
    exact bead_perm hd _
  simp only [sampleCost,e]

lemma average_cost (hd : 0 < d) (V : ι → ℕ) :
    (1/(d:ℝ)) * (∑ n ∈ range d, sampleCost d V n) = peak d V := by
  simp only [sampleCost,sq,expect_mul_expect]
  simp only [←expect_sum_comm,mul_expect,peak]
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
  have h := bead_corr hd (1+(V i:ℤ)) (1+V j)
  rw [add_sub_add_left_eq_sub] at h
  simpa only [column,Nat.cast_add,Nat.cast_one,add_assoc] using h

lemma peak_pos (hd : 0 < d) (V : ι → ℕ) : 0 ≤ peak d V := by
  rw [←average_cost hd]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)


end
end Linnik2.Orbit

end

/- OrbitFull -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp ArithmeticFunction
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type*} [Fintype ι] {V : ι → ℕ}

lemma many_periods {f : ℕ → ℝ} (hp : Function.Periodic f d) (m : ℕ) :
    ∑ j ∈ range (m*d), f j = m * ∑ j ∈ range d, f j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul,add_right_inj]
    refine sum_congr rfl fun i _ => ?_
    simpa only [smul_eq_mul,add_comm] using hp.nsmul m i

lemma full_mean (hd : 0 < d) (hx : d ≤ X) (V : ι → ℕ) :
    ∑ n ∈ range X, sampleCost d V n ≤ 2*(X:ℝ)*peak d V := by
  let m := X/d+1
  have h : X ≤ m*d ∧ m*d ≤ 2*X := by
    change X ≤ (X/d+1)*d ∧ (X/d+1)*d ≤ 2*X
    rw [add_mul,one_mul,Nat.mul_comm (X/d) d]
    have := Nat.mod_add_div X d
    have := Nat.mod_lt X hd
    omega
  have he : ∑ n ∈ range d, sampleCost d V n = d*peak d V := by
    rw [←average_cost hd]
    have : 0 < (d:ℝ) := by positivity
    field_simp
  refine (sum_le_sum_of_subset_of_nonneg (f:=sampleCost d V) (range_mono h.1) (fun _ _ _ => sq_nonneg _)).trans ?_
  rw [many_periods (cost_period hd V),he,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.2) (peak_pos hd V)


end
end Linnik2.Orbit

end

/- OrbitAction -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp ArithmeticFunction
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type*} [Fintype ι] {V : ι → ℕ}

def action (X d : ℕ) [NeZero X] (V : ι → ℕ) :=
  shift (fun i => (V i:ZMod X)) (replica X (column d))

lemma action_eq [NeZero X] (d : ℕ) (hv : ∀ i, V i ≤ D) {n : ℕ} (hn : n+D < X) :
    (action X d V (n+1))^2 = sampleCost d V n := by
  rw [action,shift_at,sampleCost]
  congr 1
  refine expect_congr rfl fun i _ => ?_
  rw [replica,show (n:ZMod X)+1+(V i:ZMod X) = ↑(n+V i)+1 by rw [Nat.cast_add];abel,
    rep_one (by have := hv i;omega),add_right_comm]

lemma action_le [Nonempty ι] [NeZero X] (d : ℕ) (V : ι → ℕ) (x : ZMod X) :
    (action X d V x)^2 ≤ 1 := by
  have t : |action X d V x| ≤ 1 := by
    rw [action,shift_at,←Real.norm_eq_abs]
    exact (RCLike.norm_expect_le (K:=ℝ)).trans ((expect_le univ_nonempty)
      (fun i _ => by rw [Real.norm_eq_abs];exact bead_le ..))
  rw [←sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) t 2).trans_eq (one_pow _)


end
end Linnik2.Orbit

end

/- OrbitWrapped -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp ArithmeticFunction
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type*} [Fintype ι] {V : ι → ℕ}

lemma sum_cost [NeZero X] [Nonempty ι] (hd : 0 < d) (hx : d ≤ X)
    (hv : ∀ i, V i ≤ D) :
    ∑ x, action X d V x ^ 2 ≤ 2*(X:ℝ)*peak d V + D := by
  let f (i : ℕ) := (action X d V (i+1))^2
  rw [rep_full]
  change (∑ n ∈ range X, f n) ≤ _
  rw [←sum_range_add_sum_Ico f (Nat.sub_le X D)]
  apply add_le_add
  · refine (sum_congr rfl (fun i hi => action_eq d hv
      (by have := mem_range.mp hi;omega : i+D < X))).le.trans ?_
    exact (sum_le_sum_of_subset_of_nonneg (f:=sampleCost d V)
      (range_mono (Nat.sub_le X D)) (fun _ _ _ => sq_nonneg _)).trans (full_mean hd hx V)
  · refine (sum_le_sum (s:=Ico (X-D) X) (f:=f) (fun _ _ => action_le d V _)).trans ?_
    rw [sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (by omega)

def mask (V : ι → ℕ) [NeZero X] (y : ZMod X) :=
  ‖symb (fun i => (V i:ZMod X)) y‖^2

lemma mask_le [NeZero X] (V : ι → ℕ) (y : ZMod X) : mask V y ≤ 1 :=
  (pow_le_pow_left₀ (norm_nonneg _) (symb_bound _ y) 2).trans_eq (one_pow _)

lemma weighted_cost [NeZero X] [Nonempty ι] (hd : 0 < d) (hx : d ≤ X)
    (hv : ∀ i, V i ≤ D) :
    ∑ y : ZMod X, mask V y * ‖freq (column d) y‖^2 ≤ 2*peak d V + (D:ℝ)/X := by
  have he := parseval_size (action X d V)
  simp only [action,coeff_shift,replica_freq,norm_mul,mul_pow] at he
  change size (action X d V) = ∑ y, mask V y * ‖freq (column d) y‖^2 at he
  rw [←he,size,expect_eq_sum_div_card,card_univ,ZMod.card]
  refine (div_le_div_of_nonneg_right (sum_cost hd hx hv) (Nat.cast_nonneg _)).trans_eq ?_
  have hp : 0 < (X:ℝ) := Nat.cast_pos.mpr (NeZero.pos X)
  field_simp


end
end Linnik2.Orbit

end

/- OrbitRate -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp ArithmeticFunction
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

def orders (R Y : ℕ) := (Icc 1 R).filter (fun q => Squarefree q ∧ Y < q)

lemma rate_sum (hr : R ≤ X) (Y : ℕ) (a b : ℤ) :
    ∑ q ∈ orders R Y, ((moebius q:ℝ)/q.totient)^2 * (ramSum q (a-b).natAbs:ℝ) ≤
      Skew.Band.mass X * (if a=b then 1 else 0) + tail R Y (a-b) := by
  unfold orders tail
  by_cases e : a=b
  · rw [ite_eq_left e,ite_eq_left (sub_eq_zero.mpr e),mul_one,add_zero,Skew.Band.mass,
      Nat.floor_natCast]
    refine (sum_le_sum (fun q hq => bead_rate (mem_filter.mp hq).2.1 _)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg
      ((filter_subset ..).trans (Icc_subset_Icc_right hr)) (fun _ _ _ => Skew.Band.mu_nonneg _)
  rw [ite_eq_right e,ite_eq_right (sub_ne_zero.mpr e),mul_zero,zero_add]
  refine sum_le_sum fun q _ => ?_
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [div_pow]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hm : |(moebius q:ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
  rw [←sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hm 2).trans
    ((one_pow _).le.trans (one_le_pow₀ (by norm_num)))

def tower (R Y : ℕ) (V : ι → ℕ) := ∑ q ∈ orders R Y, peak q V

lemma tower_le (hr : R ≤ X) (Y : ℕ) (V : ι → ℕ) :
    tower R Y V ≤ Skew.Band.mass X * atom (fun i => (V i:ℤ)) +
      leakage R Y (fun i => (V i:ℤ)) := by
  simp only [tower,peak,←expect_sum_comm,atom,leakage,mul_expect,←expect_add_distrib]
  exact expect_le_expect fun i _ => expect_le_expect fun j _ =>
    rate_sum hr Y (V i) (V j)


end
end Linnik2.Orbit

end

/- OrbitTowers -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp ArithmeticFunction
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

def Encloses (W Y : ℕ) := ∀ q ∈ Icc 1 Y, Squarefree q → q ∣ W

def Outside [NeZero X] (T : Finset (ZMod X)) (W : ℕ) := ∀ y ∈ T, (W:ZMod X) * y ≠ 0

lemma drop_column [NeZero X] (hw : Encloses W Y) (hx : W ∣ X)
    {y : ZMod X} (hy : (W:ZMod X)*y ≠ 0) (hq : q ∈ Icc 1 R)
    (he : q ∉ orders R Y) : freq (column q) y=0 := by
  by_cases h : Squarefree q
  · have hqY : q ≤ Y := le_of_not_gt fun hn => he (mem_filter.mpr ⟨hq,h,hn⟩)
    exact column_off (mem_Icc.mp hq).1 (hw q (mem_Icc.mpr ⟨(mem_Icc.mp hq).1,hqY⟩) h) hx hy
  simp [freq,column,bead_zero h,sharpSum]

lemma towers [NeZero X] [Nonempty ι] {T : Finset (ZMod X)}
    (hw : Encloses W Y) (hx : W ∣ X) (ht : Outside T W)
    (hr : R ≤ X) (hv : ∀ i, V i ≤ D)
    {f : ZMod X → ℕ} (hf : ∀ y ∈ T, f y ∈ Icc 1 R) :
    ∑ y ∈ T, mask V y * ‖freq (column (f y)) y‖^2 ≤
      2*tower R Y V + (R:ℝ)*(D/X) := by
  have hp : ∀ (y : ZMod X) q, 0 ≤ mask V y * ‖freq (column q) y‖^2 :=
    fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    _ ≤ ∑ y ∈ T, ∑ q ∈ orders R Y, mask V y * ‖freq (column q) y‖^2 := by
      refine sum_le_sum fun y hy => ?_
      by_cases h : f y ∈ orders R Y
      · exact single_le_sum (fun q _ => hp y q) h
      rw [drop_column hw hx (ht _ hy) (hf _ hy) h,norm_zero,zero_pow (by decide:2≠0),mul_zero]
      exact sum_nonneg fun q _ => hp y q
    _ = ∑ q ∈ orders R Y, ∑ y ∈ T, mask V y * ‖freq (column q) y‖^2 := sum_comm
    _ ≤ ∑ q ∈ orders R Y, (2*peak q V + (D:ℝ)/X) := by
      refine sum_le_sum fun q hq => ?_
      have e := mem_Icc.mp (mem_filter.mp hq).1
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun y _ _ => hp y q)).trans (weighted_cost e.1 (e.2.trans hr) hv)
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have ht₁ : (orders R Y).card ≤ R := (card_filter_le ..).trans (by simp)
      exact_mod_cast ht₁


end
end Linnik2.Orbit

end

/- OrbitPay -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp ArithmeticFunction
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

def masked [NeZero X] (T : Finset (ZMod X)) (g : ℕ → ℝ) (V : ι → ℕ) :=
  ∑ y ∈ T, mask V y * ‖freq g y‖^2

lemma weighed [NeZero X] (g : ℕ → ℝ) (f : ZMod X → ℂ) (T : Finset (ZMod X))
    (V : ι → ℕ) :
    masked T g V ≤ 2*((∑ y ∈ T, ‖freq g y - f y‖^2) +
      ∑ y ∈ T, mask V y * ‖f y‖^2) := by
  rw [←sum_add_distrib,mul_sum]
  refine sum_le_sum fun y _ => ?_
  have e := split_norm (freq g y - f y) (f y)
  rw [sub_add_cancel] at e
  refine (mul_le_mul_of_nonneg_left e (sq_nonneg _ : 0 ≤ mask V y)).trans ?_
  rw [mul_left_comm,mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_of_le_one_left (sq_nonneg _) (mask_le _ _)) le_rfl) (by norm_num)

def payment (C : ℝ) (X H n D : ℕ) (a : ℝ) :=
  2*((n:ℝ)*tariff C X H + (2*a + (32*(H:ℝ))*((D:ℝ)/X)))

theorem pay :
    ∃ C : ℝ, 0 < C ∧ ∀ X H : ℕ, ∀ [NeZero X], 0 < H → 32*H*H ≤ X →
      ∀ T : Finset (ZMod X), ∀ S : Finset ℝ, Covered H T S →
      ∀ W Y : ℕ, Encloses W Y → W ∣ X → Outside T W →
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (V : ι → ℕ) D, (∀ i, V i ≤ D) →
      masked T vonMangoldt V ≤ payment C X H S.card D (tower (32*H) Y V) := by
  obtain ⟨C,hC,h⟩ := cover
  refine ⟨C,hC,?_⟩
  intro X H _ hh hx T S hc W Y hw hwx ht ι _ _ V D hv
  obtain ⟨f,hf,he⟩ := h X H hh hx T S hc
  have hr := (Nat.le_mul_of_pos_right (32*H) hh).trans hx
  have hg := towers hw hwx ht hr hv hf
  rw [Nat.cast_mul,Nat.cast_ofNat] at hg
  exact (weighed _ (fun y => freq (column (f y)) y) _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add he hg) (by norm_num))


end
end Linnik2.Orbit

end

/- OrbitTour -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp ArithmeticFunction
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

def tour (d h X : ℕ) (v : Walker d X) := 2*h*bits (2^d) v

lemma tour_cast (d h X : ℕ) :
    (fun i => (tour d h X i:ℤ)) = march d (2*h) 0 := by
  ext i
  simp [tour,march]

theorem tour_tail (hd : 0 < d) (hh : 0 < h) (he : 0 < ε) :
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ᶠ X : ℕ in atTop, ∀ R ≤ X, tower R Y (tour d h X) ≤ ε := by
  have hc : (2*(h:ℤ)) ≠ 0 := by positivity
  obtain ⟨Y,hY,hy⟩ := diffuse hd hc (half_pos he)
  refine ⟨Y,hY,?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [cheap,hl.eventually_ge_atTop 1,hy,
    repeated hd hc (show (0:ℝ)<2 by norm_num) (half_pos he),
    (span_grows hd).eventually_ge_atTop 1] with X hx hx' ht hu hn
  change 1 ≤ Real.log X at hx'
  let : NeZero (span d X) := ⟨Nat.ne_of_gt hn⟩
  intro R hr
  refine (tower_le hr Y _).trans ?_
  rw [tour_cast]
  refine (add_le_add ?_ (ht R)).trans_eq (add_halves ε)
  refine le_trans ?_ hu
  apply mul_le_mul_of_nonneg_right
  · exact hx.trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ hx' (by decide:18≠0)) (by norm_num))
  · exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => by split <;> norm_num

def reach (X : ℕ) := ⌊(X:ℝ)^(0.0627:ℝ)⌋₊

theorem tour_length (hd : 0 < d) (h : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ i, tour d h X i ≤ reach X := by
  filter_upwards [span_size hd (2*h) 20] with X hx
  intro i
  specialize hx i
  rw [←tour_cast d h X, Int.natAbs_natCast] at hx
  exact Nat.le_floor (hx.trans (half_le_self (by positivity)))


end
end Linnik2.Orbit

end

/- OrbitWord -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp ArithmeticFunction
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full.Half
variable [NeZero X]

lemma char_total (f : Fin k → ZMod X) (s : Finset (Fin k)) :
    stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, stdAddChar (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [sum_insert h,prod_insert h,AddChar.map_add_eq_mul,ih]

lemma symb_word (k : ℕ) (a : ι → ZMod X) (y : ZMod X) :
    symb (fun v : Fin k → ι => ∑ i, a (v i)) y = (symb a y)^k := by
  have he : ((∑ i, stdAddChar (-(y*a i))) : ℂ)^k =
      ∏ _ : Fin k, ∑ i, stdAddChar (-(y*a i)) := by simp
  unfold symb
  rw [div_pow,he,Fintype.prod_sum,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum,←sum_neg_distrib,char_total]

omit [NeZero X] in
lemma tour_sum (d h : ℕ) (v : Walker d X) :
    (tour d h X v : ZMod X) = ∑ i, ray X d h (v i) := by
  simp only [tour,bits,ray,mul_sum, Nat.cast_sum]
  refine sum_congr rfl fun i _ => congrArg Nat.cast ?_
  rw [pow_succ,←pow_mul]
  ring

lemma mask_word (d h : ℕ) (y : ZMod X) :
    mask (tour d h X) y = ‖symb (ray X d h) y‖^40 := by
  simp only [mask,tour_sum,symb_word,norm_pow,←pow_mul]


end
end Linnik2.Orbit

end

/- OrbitBill -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp ArithmeticFunction
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

def fee (C : ℝ) := 4*(C + (32768:ℝ)^2)+68

lemma fee_pos (hc : 0 < C) : 0 < fee C := by unfold fee; positivity

lemma tame (hc : 0 < C) (hx : 0 < X) (hh : 0 < H) (hb : H^7 ≤ X)
    (he : 0 < ε) (hn : (n:ℝ)*logScale X^5 ≤ ε*H)
    (hd : (H:ℝ)*D ≤ ε*X) (ha : A ≤ ε) :
    payment C X H n D A ≤ fee C * ε := by
  have hb' : (H:ℝ)^7 ≤ X := by exact_mod_cast hb
  have hh' : (0:ℝ) < H := by positivity
  have hx' : (0:ℝ) < X := by positivity
  have h₁ : n*(C*logScale X^5/(H:ℝ)) ≤ C*ε := by
    rw [←mul_div_assoc,div_le_iff₀ hh']
    linarith only [mul_le_mul_of_nonneg_left hn hc.le]
  have h₂ : n*(X*toll X H^2) ≤ 32768^2*ε := by
    have hn' := (le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ n)
      (one_le_pow₀ (n:=5) (one_le_logScale hx))).trans hn
    have hu : (n:ℝ)*H^6 ≤ ε*X := calc
      _ ≤ ε*H*H^6 := mul_le_mul_of_nonneg_right hn' (by positivity)
      _ = ε*H^7 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb' he.le
    unfold toll
    field_simp
    linarith only [hu]
  have h₃ : 32*(H:ℝ)*(D/(X:ℝ)) ≤ 32*ε := by
    rw [←mul_div_assoc,div_le_iff₀ hx']
    linarith only [hd]
  unfold payment tariff fee
  linarith only [h₁,h₂,h₃,ha]


end
end Linnik2.Orbit

end

/- OrbitSparse -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp ArithmeticFunction
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full.Half

lemma wrap_small (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, 32*H*H ≤ X → (H:ℝ)*reach X ≤ ε*X := by
  have hl := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.4373)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,hl.eventually (ge_mem_nhds he)] with X hx hz H hh
  have hp : 0 < (X:ℝ) := by positivity
  have hu : (H:ℝ) ≤ √X := by
    apply Real.le_sqrt (by positivity) hp.le |>.mpr
    exact_mod_cast (show H^2 ≤ X by nlinarith)
  have hv : (reach X:ℝ) ≤ (X:ℝ)^(0.0627:ℝ) := Nat.floor_le (by positivity)
  refine (mul_le_mul hu hv (by positivity) (by positivity)).trans ?_
  rw [sqrt_eq_rpow,←rpow_add hp,show (1/2:ℝ)+0.0627 = -0.4373+1 by norm_num,
    rpow_add hp,rpow_one]
  exact mul_le_mul_of_nonneg_right hz hp.le

structure Thin (X H : ℕ) (S : Finset ℝ) (δ : ℝ) : Prop where
  pos : 0 < H
  fit : 32*H*H ≤ X
  size : H^7 ≤ X
  sparse : (S.card:ℝ)*logScale X^5 ≤ δ*H

def score [NeZero X] (d h : ℕ) (T : Finset (ZMod X)) (f : ZMod X → ℝ) :=
  ∑ y ∈ T, ‖symb (ray X d h) y‖^40 * ‖coeff f y‖^2

def Mangoldt (X : ℕ) [NeZero X] := replica X vonMangoldt

lemma score_eq [NeZero X] (d h : ℕ) (T : Finset (ZMod X)) :
    score d h T (Mangoldt X) = masked T vonMangoldt (tour d h X) := by
  simp only [score,masked,Mangoldt,mask_word,replica_freq]


end
end Linnik2.Orbit

end

/- OrbitControl -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp ArithmeticFunction
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full.Half

def Restricted (d h : ℕ) (ε : ℝ) (F : ∀ X : ℕ, [NeZero X] → ZMod X → ℝ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ Y : ℕ, 1 ≤ Y ∧
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ H W : ℕ, ∀ T : Finset (ZMod X), ∀ S : Finset ℝ,
      Thin X H S δ → Covered H T S → Encloses W Y → W ∣ X → Outside T W →
      score d h T (F X) ≤ ε

theorem thin_mangoldt (hd : 0 < d) (hh : 0 < h) (he : 0 < ε) :
    Restricted d h ε Mangoldt := by
  obtain ⟨C,hC,hp⟩ := pay
  have hf := fee_pos hC
  let δ := ε / fee C
  have hδ : 0 < δ := div_pos he hf
  obtain ⟨Y,hY,hy⟩ := tour_tail hd hh hδ
  refine ⟨δ,hδ,Y,hY,?_⟩
  filter_upwards [hy,wrap_small hδ,tour_length hd h,
    (span_grows hd).eventually_ge_atTop 1] with X hx hu hv ht
  intro _ H W T S hs hg hw hwx hT
  let : NeZero (span d X) := ⟨Nat.ne_of_gt ht⟩
  have hb := (Nat.le_mul_of_pos_right (32*H) hs.pos).trans hs.fit
  rw [score_eq]
  refine (hp X H hs.pos hs.fit T S hg W Y hw hwx hT (tour d h X) _ hv).trans ?_
  refine (tame hC (NeZero.pos X) hs.pos hs.size hδ hs.sparse (hu _ hs.fit)
    (hx _ hb)).trans_eq ?_
  exact mul_div_cancel₀ ε hf.ne'


end
end Linnik2.Orbit

end

/- OrbitPrimes -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

variable [NeZero X]

lemma rep_ne_zero (x : ZMod X) (hx : 0 < x.val) : rep x = x.val := by
  have he : ((x.val-1:ℕ):ZMod X)+1 = x := by
    rw [←Nat.cast_succ,show (x.val-1).succ = x.val by omega,natCast_zmod_val]
  exact (congrArg rep he.symm).trans ((rep_one ((Nat.sub_lt hx Nat.one_pos).trans
    (ZMod.val_lt x))).trans (Nat.sub_add_cancel hx))

lemma P_le (x : ZMod X) : 0 ≤ P X x ∧ P X x ≤ Mangoldt X x := by
  unfold P prime Mangoldt replica
  split
  next e => rw [rep_ne_zero x e.1.pos,vonMangoldt_apply_prime e.1];exact ⟨log_natCast_nonneg _,le_rfl⟩
  exact ⟨le_rfl,vonMangoldt_nonneg⟩

lemma Mangoldt_le (x : ZMod X) : Mangoldt X x ≤ log X :=
  vonMangoldt_le_log.trans (log_le_log (by unfold rep; positivity) (Nat.cast_le.mpr (ZMod.val_lt _)))

lemma sum_P (X : ℕ) [NeZero X] : ∑ x, P X x = clipped X 1 0 := by
  refine sum_bij (fun x _ => x.val) (fun x _ => mem_range.mpr (ZMod.val_lt x))
    (fun _ _ _ _ e => ZMod.val_injective X e) ?_ ?_
  · exact fun i hi => ⟨i,mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hi)⟩
  intro i _
  simp [P,prime,Nat.ModEq,Nat.mod_one]

lemma sum_Mangoldt (X : ℕ) [NeZero X] : ∑ x, Mangoldt X x = Chebyshev.psi X := by
  rw [Chebyshev.psi,Nat.floor_natCast]
  refine sum_bij (fun x _ => rep x) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun _ _ => mem_Ioc.mpr ⟨Nat.succ_pos _,ZMod.val_lt _⟩
  · intro i _ j _ he
    rw [← rep_cast i,he,rep_cast]
  intro i hi
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  refine ⟨((i-1:ℕ):ZMod X)+1,mem_univ _,?_⟩
  rw [rep_one (by omega)]
  omega


end
end Linnik2.Orbit

end

/- OrbitCliff -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

lemma loss_P [NeZero X] (hx : Large X) :
    ∑ x, (Mangoldt X x-P X x) ≤ 5*√X*log X := by
  have hp : (1:ℝ) ≤ X := by exact_mod_cast hx.pos
  have hu := (abs_le.mp (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hp)).2
  have hv := (abs_le.mp (clip_delta X 1 0)).2
  have het : sumClass X 1 0 = Chebyshev.theta X := by
    simp [sumClass,Chebyshev.theta,Nat.ModEq,Nat.mod_one]
  have hs : (limit X:ℝ) ≤ √X :=
    (le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast (limit_levels hx).2)
  have hs' : (1:ℝ) ≤ √X := Real.one_le_sqrt.mpr hp
  have hd : (limit X:ℝ)+2 ≤ 3*√X := by linarith only [hs,hs']
  rw [het] at hv
  rw [sum_sub_distrib,sum_P,sum_Mangoldt]
  linarith only [hu,hv,mul_le_mul_of_nonneg_right hd (log_natCast_nonneg X)]

lemma size_loss [NeZero X] (hx : Large X) :
    size (Mangoldt X-P X) ≤ 5*(log X^2/√X) := by
  have hp : (0:ℝ) < X := by exact_mod_cast hx.pos
  have he : 0 < √X := sqrt_pos_of_pos hp
  rw [size,expect_eq_sum_div_card,card_univ,ZMod.card]
  calc
    _ ≤ (∑ x, (Mangoldt X x-P X x)*log X)/X := by
      refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) hp.le
      rw [Pi.sub_apply,sq]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (P_le _).1 |>.trans (Mangoldt_le _))
        (sub_nonneg.mpr (P_le _).2)
    _ ≤ (5*√X*log X*log X)/X := by
      rw [←sum_mul]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (loss_P hx) (log_natCast_nonneg _)) hp.le
    _ = _ := by
      field_simp
      rw [Real.sq_sqrt hp.le,mul_comm]


end
end Linnik2.Orbit

end

/- OrbitTransfer -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

theorem small_loss (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], size (Mangoldt X-P X) ≤ ε := by
  have hl := (isLittleO_log_rpow_rpow_atTop ((2:ℕ):ℝ)
    (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  simp only [Function.comp_def,Real.rpow_natCast,←Real.sqrt_eq_rpow] at hl
  have hu := hl.const_mul 5
  rw [mul_zero] at hu
  filter_upwards [large,hu.eventually (ge_mem_nhds he)] with X hx hv
  intro _
  exact (size_loss hx).trans hv

lemma score_le [NeZero X] (d h : ℕ) (T : Finset (ZMod X)) (f g : ZMod X → ℝ) :
    score d h T g ≤ 2*(score d h T f + size (f-g)) := by
  rw [parseval_size]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (subset_univ T)
      (fun _ _ _ => sq_nonneg _))) (by norm_num : (0:ℝ) ≤ 2))
  rw [score,score,←sum_add_distrib,mul_sum]
  refine sum_le_sum fun y _ => ?_
  have hu := split_norm (coeff f y) (-(coeff (f-g) y))
  rw [norm_neg,←sub_eq_add_neg,coeff_sub,sub_sub_cancel] at hu
  rw [coeff_sub]
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
  rw [mul_left_comm,mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_of_le_one_left (sq_nonneg _) (by rw [←mask_word];exact mask_le _ _))) (by norm_num)

theorem thin_prime (hd : 0 < d) (hh : 0 < h) (he : 0 < ε) :
    Restricted d h ε (fun X [_] => P X) := by
  have he' : 0 < ε/4 := by positivity
  obtain ⟨δ,hδ,Y,hY,hu⟩ := thin_mangoldt hd hh he'
  refine ⟨δ,hδ,Y,hY,?_⟩
  filter_upwards [hu,small_loss he'] with X hx hv
  intro _ H W T S hs hg hw hwx hT
  refine (score_le d h T (Mangoldt X) (P X)).trans ?_
  have e : size (Mangoldt X-P X) ≤ ε/4 := hv
  linarith only [hx H W T S hs hg hw hwx hT,e]


end
end Linnik2.Orbit

end

/- OrbitBlocks -/
section


end

/- OrbitDecay -/
section


end

/- OrbitScale -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

open GBLin.LongArc GBLin.Pressure.Minor

def steps (d X : ℕ) := d*span d X

lemma steps_grow (hd : 0 < d) : Tendsto (steps d) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ hd) (span_grows hd)

lemma steps_log (hd : 0 < d) :
    ∀ᶠ X : ℕ in atTop, logScale X ≤ 6 * (steps d X:ℝ)^2 := by
  filter_upwards [eventually_ge_atTop 1,(span_grows hd).eventually_ge_atTop 1,
    (steps_grow hd).eventually_ge_atTop 1000000] with X hx hm hu
  have e : log X ≤ 2000000 * (steps d X:ℝ) := by
    rw [steps,Nat.cast_mul,←mul_assoc]
    exact span_lower d X hd hm
  have hl : (1000000:ℝ) ≤ steps d X := by exact_mod_cast hu
  rw [logScale,Real.log_mul (by positivity) (by positivity),Real.log_pow]
  push_cast
  nlinarith [Real.log_two_lt_d9]

lemma grid_le (L : ℕ) : (gridJ L:ℝ) ≤ 2^L := by
  have hr : gridRoot L ≤ (2:ℝ)^L := by
    rw [gridRoot]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)⟩
  linarith only [gridJ_bound L,hr,Nat.cast_nonneg (α:=ℝ) (gridJ L)]

lemma steps_size (hd : 0 < d) (hx : 1 ≤ X) :
    gridJ (steps d X) ^ 7 ≤ X := by
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (by positivity) ((grid_le _).trans (span_level hd hx)) _).trans ?_
  rw [←rpow_mul_natCast (by positivity)]
  exact rpow_le_self_of_one_le hx' (by norm_num)

lemma steps_fit (hx : 32 ≤ X) {H : ℕ} (hs : H^7 ≤ X) :
    32*H*H ≤ X := by
  by_cases ht : 2 ≤ H
  · rw [mul_assoc,←sq]
    refine le_trans ?_ hs
    have hb : 32 ≤ H^5 := (by norm_num : 32 ≤ (2:ℕ)^5).trans (Nat.pow_le_pow_left ht _)
    exact (Nat.mul_le_mul_right _ hb).trans_eq (pow_add H 5 2).symm
  interval_cases H <;> omega


end
end Linnik2.Orbit

end

/- OrbitBudget -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

open GBLin.LongArc GBLin.Pressure.Minor

lemma steps_thin (hd : 0 < d) (ha : 0 < A) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℝ,
      (S.card:ℝ) ≤ A * cells (steps d X) * exp (-(3467/10000)*(steps d X:ℝ)) →
      Thin X (gridJ (steps d X)) S ε := by
  filter_upwards [steps_log hd,(steps_grow hd).eventually_ge_atTop 10,
    eventually_ge_atTop 32,(steps_grow hd).eventually (grid_saving A 1 ε ha one_pos he)]
    with X hl hv hx hu S hS
  have hp := steps_size hd (show 1 ≤ X by omega)
  refine ⟨(gridJ_lower hv).1,steps_fit hx hp,hp,?_⟩
  rw [mul_one] at hu
  exact (mul_le_mul hS (pow_le_pow_left₀
    (zero_le_one.trans (one_le_logScale (by omega))) hl 5)
    (pow_nonneg (zero_le_one.trans (one_le_logScale (by omega))) _) (by positivity)).trans hu

lemma cells_tight {L j : ℕ} (hl : 2 ≤ L) (ht : θ ∈ cell L j) :
    tight (gridJ L) (j / (cells L:ℝ)) θ := by
  have hc : (0:ℝ) < cells L := by exact_mod_cast cells_pos (by omega:0<L)
  have hg := gridJ_bound L
  have hu := pow_le_pow_left₀ (show 0 ≤ 32*(gridJ L:ℝ) by positivity) hg 2
  rw [gridRoot_sq] at hu
  have hr : 2048 * (gridJ L:ℝ)^2 ≤ cells L := by
    rw [cells_cast]
    have h₂ : 2 ≤ 1000*(L:ℝ)^2 := by
      have : (2:ℝ) ≤ L := by exact_mod_cast hl
      nlinarith
    linarith only [hu,mul_le_mul_of_nonneg_right h₂ (by positivity : (0:ℝ) ≤ 2^L)]
  rw [cell,Set.mem_Ioc,add_div] at ht
  have hl' : |θ - j/(cells L:ℝ)| ≤ 1/cells L := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
    linarith only [ht.2]
  unfold tight
  exact (mul_le_mul hr hl' (abs_nonneg _) hc.le).trans_eq (mul_one_div_cancel hc.ne')


end
end Linnik2.Orbit

end

/- OrbitNetBase -/
section


end

/- OrbitAngular -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

open GBLin.LongArc GBLin.Pressure.Minor

open GBLin.Pressure

variable [NeZero X] [NeZero d] [NeZero (span d X)]

omit [NeZero d] [NeZero (span d X)] in
lemma step_phase (a : Fin d) (b : ℕ) (i : Fin (span d X)) (y : ZMod X) :
    stdAddChar (y*ray X d (b*2^a.val) i) =
      GBLin.ph (((2^(a.val+1+d*i.val) : ℕ):ℝ)*ang ((b:ZMod X)*y)) := by
  rw [←show phase = GBLin.ph from rfl, ←char_mul]
  congr 1
  unfold ray
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add,pow_one]
  ring

lemma ray_zz (a : Fin d) (b : ℕ) (y : ZMod X) :
    symb (ray X d (b*2^a.val)) y = conj (zz d (span d X) a (ang ((b:ZMod X)*y))) := by
  simp only [symb,zz,expect_eq_sum_div_card,card_univ,map_div₀,map_natCast,map_sum,
    Spectral.char_neg,step_phase]

def intensity (X d b : ℕ) [NeZero X] (y : ZMod X) :=
  𝔼 a : Fin d, ‖symb (ray X d (b*2^a.val)) y‖^2

lemma intensity_xx (b : ℕ) (y : ZMod X) :
    intensity X d b y = xx d (span d X) (ang ((b:ZMod X)*y)) := by
  simp only [intensity,xx,ray_zz,Complex.norm_conj]


end
end Linnik2.Orbit

end

/- OrbitBranches -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

open GBLin.LongArc GBLin.Pressure.Minor

open GBLin.Pressure

lemma ang_split [NeZero X] (hb : 0 < b) (y : ZMod X) :
    ∃ j ∈ range b, (b:ℝ)*ang y = ang ((b:ZMod X)*y) + j := by
  let j := b*y.val/X
  refine ⟨j,mem_range.mpr ((Nat.div_lt_iff_lt_mul (NeZero.pos X)).mpr
    (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hb)),?_⟩
  have hv : ((b:ZMod X)*y).val = b*y.val % X := by
    rw [←ZMod.val_natCast, Nat.cast_mul,natCast_zmod_val]
  have e : ((b*y.val % X:ℕ):ℝ)+X*(j:ℝ)=b*(y.val:ℝ) := by
    exact_mod_cast Nat.mod_add_div (b*y.val) X
  unfold ang
  rw [hv]
  have hp : (0:ℝ) < X := Nat.cast_pos.mpr (NeZero.pos X)
  field_simp
  linarith only [e]

def centres (b L : ℕ) (M : Finset ℕ) :=
  ((range b) ×ˢ M).image (fun j => (j.2 / (cells L:ℝ) + j.1)/b)

lemma centres_card (b L : ℕ) (M : Finset ℕ) : (centres b L M).card ≤ b*M.card :=
  card_image_le.trans_eq (by rw [card_product,card_range])

lemma centres_cover [NeZero X] {L : ℕ} (hb : 0 < b)
    {T : Finset (ZMod X)} {M : Finset ℕ}
    (hc : ∀ y ∈ T, ∃ i ∈ M, tight (gridJ L) (i/(cells L:ℝ)) (ang ((b:ZMod X)*y))) :
    Covered (gridJ L) T (centres b L M) := by
  intro y hy
  obtain ⟨i,hi,hm⟩ := hc _ hy
  obtain ⟨j,hj,he⟩ := ang_split hb y
  refine ⟨_,mem_image_of_mem (a:=(j,i)) _ (mem_product.mpr ⟨hj,hi⟩),?_⟩
  have hp : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hp' : (0:ℝ) < b := by positivity
  have hu := hm
  change tight _ ((i / (cells L:ℝ) + j)/b) _
  have ht : ang y - (i/(cells L:ℝ)+j)/b = (ang ((b:ZMod X)*y) - i/(cells L:ℝ))/b := by
    field_simp
    linarith only [he]
  unfold tight
  rw [ht,abs_div,abs_of_pos hp']
  exact (mul_le_mul_of_nonneg_left (div_le_self (abs_nonneg _) hp) (by positivity)).trans hu


end
end Linnik2.Orbit

end

/- OrbitHot -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

open GBLin.LongArc GBLin.Pressure.Minor

open GBLin.Pressure

def bright (X d b : ℕ) [NeZero X] :=
  univ.filter fun y : ZMod X => (52205:ℝ)/100000 < intensity X d b y

def focus (d m b : ℕ) [NeZero d] [NeZero m] :=
  centres b (d*m) (insert 0 (hot d m))

lemma hot_covering [NeZero X] [NeZero d] [NeZero (span d X)]
    (hb : 0 < b) (hl : 2 ≤ steps d X) :
    Covered (gridJ (steps d X)) (bright X d b) (focus d (span d X) b) := by
  apply centres_cover hb
  intro y hy
  have he := (mem_filter.mp hy).2
  rw [intensity_xx] at he
  let t := ang ((b:ZMod X)*y)
  by_cases ht : t = 0
  · refine ⟨0,mem_insert_self ..,?_⟩
    change tight _ _ t
    simp [tight,ht]
  have h₁ : 0 < t := lt_of_le_of_ne (by unfold t ang; positivity) (Ne.symm ht)
  have h₂ : t ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (ZMod.val_lt _).le) (by positivity)
  have hu := hot_cover d (span d X) (show t ∈ _ from ⟨⟨h₁,h₂⟩,he⟩)
  obtain ⟨i,hi,hg⟩ := Set.mem_iUnion₂.mp hu
  exact ⟨i,mem_insert_of_mem hi,cells_tight hl hg⟩

lemma extra_slot {L : ℕ} (hl : 1 ≤ L) :
    (1:ℝ) ≤ cells L * exp (-(3467/10000)*(L:ℝ)) := by
  rw [neg_mul,Real.exp_neg,←div_eq_mul_inv,one_le_div (exp_pos _),cells_cast]
  calc
    _ ≤ exp ((L:ℝ)*log 2) := by
      rw [mul_comm]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (by positivity))
    _ = 2^L := by rw [←log_pow,exp_log (by positivity)]
    _ ≤ _ := le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by exact_mod_cast hl)))


end
end Linnik2.Orbit

end

/- OrbitHigh -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

open GBLin.LongArc GBLin.Pressure.Minor

open GBLin.Pressure

def HotLaw (d : ℕ) [NeZero d] :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ [NeZero m],
      ((hot d m).card : ℝ) ≤ C * cells (d*m) *
        Real.exp (-(3467/10000)*((d*m:ℕ):ℝ))

lemma focus_bound [NeZero d] [NeZero m] (b : ℕ) (hl : 1 ≤ d*m)
    (hu : ((hot d m).card:ℝ) ≤ C*cells (d*m) * exp (-(3467/10000)*((d*m:ℕ):ℝ))) :
    ((focus d m b).card:ℝ) ≤ b*(C+1)*cells (d*m) * exp (-(3467/10000)*((d*m:ℕ):ℝ)) := by
  have hn := (centres_card b (d*m) (insert 0 (hot d m))).trans
    (Nat.mul_le_mul_left b (card_insert_le ..))
  refine le_trans (Nat.cast_le (α:=ℝ) |>.mpr hn) ?_
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [hu,extra_slot hl]) (Nat.cast_nonneg _)

lemma focus_thin [NeZero d] (h : HotLaw d) (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero (span d X)],
      Thin X (gridJ (steps d X)) (focus d (span d X) b) ε := by
  obtain ⟨C,hC,hu⟩ := h
  have hd := NeZero.pos d
  filter_upwards [steps_thin hd (show 0 < b*(C+1) by positivity) he,
    (span_grows hd).eventually hu] with X hv hs
  intro _
  exact hv _ (focus_bound b (Nat.mul_pos hd (NeZero.pos _)) hs)

def Excluded (d h b k : ℕ) (ε : ℝ) :=
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ W : ℕ, Encloses W Y → W ∣ X →
      ∀ T : Finset (ZMod X), T ⊆ bright X d b → Outside T W →
        score k h T (P X) ≤ ε

theorem exclude [NeZero d] (ha : HotLaw d) (hk : 0 < k) (hh : 0 < h)
    (hb : 0 < b) (he : 0 < ε) : Excluded d h b k ε := by
  obtain ⟨δ,hδ,Y,hY,hu⟩ := thin_prime hk hh he
  refine ⟨Y,hY,?_⟩
  have hd := NeZero.pos d
  filter_upwards [hu,focus_thin ha hb hδ,(steps_grow hd).eventually_ge_atTop 2,
    (span_grows hd).eventually_ge_atTop 1] with X hx ht hm hn
  intro _ W hw hwx T hT ho
  let : NeZero (span d X) := ⟨Nat.ne_of_gt hn⟩
  exact hx _ W T _ ht (fun y hy => hot_covering hb hm y (hT hy)) hw hwx ho


end
end Linnik2.Orbit

end

/- OrbitOuter -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

open GBLin.LongArc GBLin.Pressure.Minor

open GBLin.Pressure

open Cubes.AP

lemma wheel_encloses (hy : Y ≤ n) : Encloses (wheel n.factorial) Y := by
  intro q hq hs
  have hq' := mem_Icc.mp hq
  have hw := (wheel_pos (Nat.factorial_pos n)).ne'
  rw [←Nat.prod_primeFactors_of_squarefree hs, Nat.prod_primeFactors_dvd_iff hw]
  intro p hp
  have ht := Nat.prime_of_mem_primeFactors hp
  have hl := Nat.le_of_dvd hq'.1 (Nat.dvd_of_mem_primeFactors hp)
  exact Nat.mem_primeFactors.mpr ⟨ht, wheel_dvd ht ((hl.trans hq'.2).trans hy),hw⟩

def outer [NeZero X] (W : ℕ) (S : Finset (ZMod X)) :=
  S.filter fun y => (W:ZMod X)*y ≠ 0

theorem wheel_excluded (hE : Excluded d h b k ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], wheel n.factorial ∣ X →
      score k h (outer (wheel n.factorial) (bright X d b)) (P X) ≤ ε := by
  obtain ⟨Y,_,hu⟩ := hE
  filter_upwards [eventually_ge_atTop Y] with n hn
  filter_upwards [hu] with X hx
  intro _ hw
  exact hx _ (wheel_encloses hn) hw _ (filter_subset ..) (fun y hy => (mem_filter.mp hy).2)


end
end Linnik2.Orbit

end

/- OrbitUnweight -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

open GBLin.LongArc GBLin.Pressure.Minor

open GBLin.Pressure

def energy [NeZero X] (T : Finset (ZMod X)) (f : ZMod X → ℝ) :=
  ∑ y ∈ T, ‖coeff f y‖^2

lemma big_ray [NeZero X] [NeZero d] {y : ZMod X} (hy : y ∈ bright X d b) :
    ∃ a : Fin d, (1:ℝ) ≤ 2^20 * ‖symb (ray X d (b * 2^a.val)) y‖^40 := by
  have he := (mem_filter.mp hy).2
  unfold intensity at he
  obtain ⟨a,_,ha⟩ := exists_lt_of_lt_expect univ_nonempty he
  have hp : (1:ℝ) ≤ 2*‖symb (ray X d (b*2^a.val)) y‖^2 := by linarith only [ha]
  refine ⟨a,?_⟩
  simpa only [mul_pow,←pow_mul] using (one_le_pow₀ hp (n:=20))

lemma unweight [NeZero X] [NeZero d] {T : Finset (ZMod X)} (ht : T ⊆ bright X d b)
    (f : ZMod X → ℝ) :
    energy T f ≤ 2^20 * ∑ a : Fin d, score d (b*2^a.val) T f := by
  unfold energy score
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨a,ha⟩ := big_ray (ht hy)
  let F : Fin d → ℝ := fun j => ‖symb (ray X d (b*2^j.val)) y‖^40 * ‖coeff f y‖^2
  have hu : F a ≤ ∑ i, F i := single_le_sum (fun j _ => by unfold F; positivity) (mem_univ a)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 2^20 by positivity))
  unfold F
  rw [←mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) ha


end
end Linnik2.Orbit

end

/- OrbitPressure -/
section


end

/- OrbitPrimeMass -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

open GBLin.LongArc GBLin.Pressure.Minor

open GBLin.Pressure

open Cubes.AP

def spotlight (X n d b : ℕ) [NeZero X] :=
  outer (wheel n.factorial) (bright X d b)

lemma mass_fuse [NeZero X] [NeZero d]
    (h : ∀ a : Fin d, score d (b*2^a.val) (spotlight X n d b) (P X) ≤ ε/(2^20*d)) :
    energy (spotlight X n d b) (P X) ≤ ε := by
  refine (unweight (b:=b) (d:=d) (show spotlight X n d b ⊆ _ from filter_subset ..) _).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun a _ => h a)) (by positivity : (0:ℝ) ≤ 2^20)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
  exact mul_div_cancel₀ _ (by have := NeZero.pos d; positivity)

theorem prime_mass (hd : 0 < d) (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], wheel n.factorial ∣ X →
      energy (spotlight X n d b) (P X) ≤ ε := by
  let : NeZero d := ⟨hd.ne'⟩
  have ha : HotLaw d := eventually_hot_bound d
  have hδ : 0 < ε/(2^20*d) := by positivity
  have hu (a : Fin d) := wheel_excluded (exclude ha hd
    (by positivity : 0 < b*2^a.val) hb hδ)
  filter_upwards [eventually_all.mpr hu] with n hn
  filter_upwards [eventually_all.mpr hn] with X hx
  intro _ hw
  exact mass_fuse fun a => hx a hw


end
end Linnik2.Orbit

end

/- ChipScore -/
section
namespace Linnik2.Orbit.Binary
open Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ} {f g : ℕ → ℝ → ℝ}

/-- An arbitrary real log-likelihood with a valid binary averaging bound. -/
structure Predictor (f : ℕ → ℝ → ℝ) : Prop where
  period : ∀ j, Periodic (f j) 1
  budget : ∀ j t, exp (f j t) + exp (f j (t+1/2)) ≤ 2

def reward (f : ℕ → ℝ → ℝ) (L : ℕ) (t : ℝ) := ∑ j ∈ range L, f j (2^j * t)

lemma Predictor.tail (hf : Predictor f) : Predictor (fun j => f (j+1)) :=
  ⟨fun j => hf.period (j+1),fun j => hf.budget (j+1)⟩

lemma Predictor.cycle (hf : Predictor f) (L : ℕ) (t : ℝ) :
    reward f L (t+1) = reward f L t := by
  unfold reward
  refine sum_congr rfl fun j _ => ?_
  rw [mul_add]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    (hf.period j).nat_mul (2^j) (2^j*t)

lemma step_score (f : ℕ → ℝ → ℝ) (L : ℕ) (t : ℝ) :
    reward f (L+1) t = f 0 t + reward (fun j => f (j+1)) L (2*t) := by
  rw [reward,sum_range_succ',add_comm,pow_zero,one_mul,reward]
  congr 1
  exact sum_congr rfl fun j _ => by rw [pow_succ,mul_assoc]

lemma Predictor.pair (hf : Predictor f) (L : ℕ) (t : ℝ) :
    exp (reward f (L+1) t) + exp (reward f (L+1) (t+1/2)) ≤
      2 * exp (reward (fun j => f (j+1)) L (2*t)) := by
  rw [step_score,step_score,show 2*(t+1/2) = 2*t+1 by ring,
    hf.tail.cycle,exp_add,exp_add,←add_mul]
  exact mul_le_mul_of_nonneg_right (hf.budget _ _) (exp_pos _).le


end
end Linnik2.Orbit.Binary

end

/- ChipGrid -/
section
namespace Linnik2.Orbit.Binary
open Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ} {f g : ℕ → ℝ → ℝ}

def partition (f : ℕ → ℝ → ℝ) (L K : ℕ) :=
  ∑ j ∈ range K, exp (reward f L (j/(K:ℝ)))

lemma Predictor.fold (hf : Predictor f) (hK : 0 < K) :
    partition f (L+1) (K*2) ≤ 2 * partition (fun j => f (j+1)) L K := by
  unfold partition
  rw [Nat.mul_two K,sum_range_add,←sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hp : 0 < (K:ℝ) := by positivity
  have h : (↑(K+i:ℕ):ℝ) / ↑(K+K:ℕ) = (i:ℝ)/↑(K+K:ℕ)+1/2 := by
    push_cast
    field_simp
    ring
  have h' : 2 * ((i:ℝ) / ↑(K+K:ℕ)) = (i:ℝ)/K := by
    push_cast
    field_simp
    ring
  rw [h,←h']
  exact hf.pair _ _

theorem Predictor.mass (hf : Predictor f) (L : ℕ) (hK : 0 < K) :
    partition f L (K*2^L) ≤ (K*2^L:ℕ) := by
  induction L generalizing f with
  | zero => simp [partition,reward]
  | succ L ih =>
    rw [pow_succ,←mul_assoc]
    refine (hf.fold (by positivity)).trans ?_
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm _ (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (ih hf.tail) zero_le_two

theorem Predictor.cell_mass (hf : Predictor f) (hL : 0 < L) :
    partition f L (cells L) ≤ (cells L:ℝ) :=
  hf.mass _ (K := 1000*L^2) (by positivity)


end
end Linnik2.Orbit.Binary

end

/- ChipCount -/
section
namespace Linnik2.Orbit.Binary
open Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ} {f g : ℕ → ℝ → ℝ}

def premium : ℝ := 3467/10000

def winners (f : ℕ → ℝ → ℝ) (L : ℕ) : Finset ℕ :=
  (range (cells L)).filter fun j : ℕ => premium*L ≤ reward f L ((j:ℝ)/(cells L:ℝ))

theorem Predictor.winner_count (hf : Predictor f) (hL : 0 < L) :
    ((winners f L).card:ℝ) ≤ (cells L:ℝ) * exp (-premium*L) := by
  rw [neg_mul,exp_neg,←div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  calc
    _ = ∑ _j ∈ winners f L, exp (premium * L) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ j ∈ winners f L, exp (reward f L ((j:ℝ)/(cells L:ℝ))) :=
      sum_le_sum fun _ h => exp_le_exp.mpr (mem_filter.mp h).2
    _ ≤ partition f L (cells L) := by
      unfold partition winners
      apply sum_le_sum_of_subset_of_nonneg
      · exact filter_subset ..
      exact fun _ _ _ => (exp_pos _).le
    _ ≤ _ := hf.cell_mass hL

def Controlled (f : ℕ → ℝ → ℝ) (C : ℝ) :=
  0 ≤ C ∧ ∀ j x y, |f j x - f j y| ≤ C*|x-y|

theorem Controlled.price (h : Controlled f C) (hL : 0 < L)
    (ht : |t-u| ≤ 1/(cells L:ℝ)) : |reward f L t - reward f L u| ≤ C := by
  have hc := h.1
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  unfold reward
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range L, C*((2:ℝ)^L * (1/cells L)) := by
      refine sum_le_sum fun j hj => (h.2 j _ _).trans ?_
      rw [←mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^j)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        (pow_le_pow_right₀ (by norm_num) (mem_range.mp hj).le) ht (abs_nonneg _) (by positivity)) hc
    _ ≤ C := by
      rw [sum_const,card_range,nsmul_eq_mul,cells_cast]
      have hp : (0:ℝ) < L := by positivity
      field_simp
      nlinarith [mul_nonneg hc (sub_nonneg.mpr hl)]


end
end Linnik2.Orbit.Binary

end

/- ChipCover -/
section
namespace Linnik2.Orbit.Binary
open Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ} {f g : ℕ → ℝ → ℝ}

lemma choose_cell (hL : 0 < L) (hx : 0 < t) (hx' : t ≤ 1) :
    ∃ i ∈ range (cells L), t ∈ cell L i := by
  have h : (0 : ℝ) < cells L := by exact_mod_cast cells_pos hL
  have hx0 := mul_pos hx h
  have hu : ⌈t * cells L⌉₊ ≤ cells L :=
    Nat.ceil_le.mpr (mul_le_of_le_one_left h.le hx')
  have hp : 0 < ⌈t * cells L⌉₊ := Nat.ceil_pos.mpr hx0
  let i := ⌈t * cells L⌉₊ - 1
  have he : (i:ℝ) + 1 = ⌈t * cells L⌉₊ := by
    exact_mod_cast (show i+1 = ⌈t * cells L⌉₊ by unfold i; omega)
  refine ⟨i,mem_range.mpr (by unfold i;omega),?_⟩
  rw [cell, Set.mem_Ioc, div_lt_iff₀ h, le_div_iff₀ h, he]
  exact ⟨by linarith [Nat.ceil_lt_add_one hx0.le], Nat.le_ceil _⟩

lemma Controlled.wins (hf : Controlled f C) (hL : 0 < L)
    (ht : t ∈ cell L i) (hi : i ∈ range (cells L)) (hh : premium*L + C ≤ reward f L t) :
    i ∈ winners f L := by
  have hu : |t-i/(cells L:ℝ)| ≤ 1/(cells L:ℝ) := by
    rw [cell,Set.mem_Ioc,add_div] at ht
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
    linarith only [ht.2]
  exact mem_filter.mpr ⟨hi,by linarith only [hh,(abs_le.mp (hf.price hL hu)).2]⟩

def lot (f : ℕ → ℝ → ℝ) (L b : ℕ) := centres b L (insert 0 (winners f L))

def rare (X L b : ℕ) [NeZero X] (f : ℕ → ℝ → ℝ) (C : ℝ) :=
  univ.filter fun y : ZMod X => premium*L+C ≤ reward f L (ang ((b:ZMod X)*y))

lemma Controlled.cover [NeZero X] (hf : Controlled f C) (hL : 2 ≤ L) (hb : 0 < b) :
    Covered (gridJ L) (rare X L b f C) (lot f L b) := by
  apply centres_cover hb
  intro y hy
  let t := ang ((b:ZMod X)*y)
  by_cases ht : t = 0
  · refine ⟨0,mem_insert_self ..,?_⟩
    change tight _ _ t
    simp [tight,ht]
  have h₁ : 0 < t := lt_of_le_of_ne (by unfold t ang; positivity) (Ne.symm ht)
  have h₂ : t ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (ZMod.val_lt _).le) (by positivity)
  have hL' : 0 < L := by omega
  obtain ⟨i,hi,hg⟩ := choose_cell hL' h₁ h₂
  exact ⟨i,mem_insert_of_mem (hf.wins hL' hg hi (mem_filter.mp hy).2),cells_tight hL hg⟩


end
end Linnik2.Orbit.Binary

end

/- ChipPrime -/
section
namespace Linnik2.Orbit.Binary
open Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half Cubes.AP
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ} {f g : ℕ → ℝ → ℝ}

lemma Predictor.lot_bound (hf : Predictor f) (b : ℕ) (hl : 0 < L) :
    ((lot f L b).card:ℝ) ≤ (b*(1+1):ℝ)*cells L * exp (-premium*L) := by
  have hn := (centres_card b L (insert 0 (winners f L))).trans
    (Nat.mul_le_mul_left b (card_insert_le ..))
  refine le_trans (Nat.cast_le (α:=ℝ) |>.mpr hn) ?_
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have h : 1 ≤ cells L * exp (-premium*L) := extra_slot hl
  linarith only [hf.winner_count hl,h]

/-- A binary test that beats the entropy threshold can capture only
arbitrarily small weighted prime Fourier mass outside the large fixed wheel.
The test and its Lipschitz constant may be selected after X. -/
theorem rare_score (hd : 0 < d) (hk : 0 < k) (hh : 0 < h)
    (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], wheel n.factorial ∣ X →
    ∀ f C, Predictor f → Controlled f C →
    score k h (outer (wheel n.factorial) (rare X (steps d X) b f C)) (P X) ≤ ε := by
  obtain ⟨δ,hδ,Y,hY,hu⟩ := thin_prime hk hh he
  filter_upwards [eventually_ge_atTop Y] with n hn
  filter_upwards [hu,steps_thin hd (show 0 < (b*(1+1):ℝ) by positivity) hδ,
    (steps_grow hd).eventually_ge_atTop 2] with X hx ht hv
  intro _ hw f C hf hc
  refine hx _ _ _ _ (ht _ (hf.lot_bound b (by omega))) ?_ (wheel_encloses hn) hw
    (fun y hy => (mem_filter.mp hy).2)
  exact fun y hy => hc.cover hv hb y (mem_filter.mp hy).1


end
end Linnik2.Orbit.Binary

end

/- AuraGroup -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

open GBLin.LongArc GBLin.Pressure.Minor

open GBLin.Pressure

open Cubes.AP

variable [NeZero X]

def ann (X W : ℕ) [NeZero X] := univ.filter fun y : ZMod X => (W:ZMod X)*y=0

lemma mem_ann {y : ZMod X} : y ∈ ann X W ↔ (W:ZMod X)*y=0 := by simp [ann]

lemma ann_card (hw : 0 < W) : (ann X W).card ≤ W := by
  have he (y : ZMod X) (hy : y ∈ ann X W) : X ∣ W*y.val := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_mul,natCast_zmod_val]
    exact mem_ann.mp hy
  refine le_trans ?_ (card_range W).le
  refine card_le_card_of_injOn (fun y => W*y.val/X) ?_ ?_
  · exact fun y _ => mem_range.mpr ((Nat.div_lt_iff_lt_mul (NeZero.pos X)).mpr
      (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hw))
  · intro y hy z hz h
    have hu := congrArg (fun n => X*n) h
    change X*(W*y.val/X)=X*(W*z.val/X) at hu
    rw [Nat.mul_div_cancel' (he _ hy),Nat.mul_div_cancel' (he _ hz)] at hu
    exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hw hu)

lemma coeff_mul (f g : ZMod X → ℝ) (y : ZMod X) :
    coeff (f*g) y = ∑ z, coeff g z * coeff f (y-z) := by
  conv_rhs =>
    arg 2
    ext z
    arg 2
    unfold Spectral.coeff
  simp_rw [←mul_div_assoc,mul_sum]
  rw [←sum_div,sum_comm,Spectral.coeff]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [Pi.mul_apply,Complex.ofReal_mul,←inverse g x,mul_sum,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul]
  ring


end
end Linnik2.Orbit

end

/- AuraCost -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

open GBLin.LongArc GBLin.Pressure.Minor

open GBLin.Pressure

open Cubes.AP

variable [NeZero X] {S : Finset (ZMod X)} {f g : ZMod X → ℝ}

def Locked (W : ℕ) (S : Finset (ZMod X)) :=
  ∀ y ∈ S, ∀ z ∈ ann X W, y-z ∈ S

lemma coeff_cost (f : ZMod X → ℝ) (hg : Invariant W g) (y : ZMod X) :
    ‖coeff (f*g) y‖^2 ≤ size g * ∑ z ∈ ann X W, ‖coeff f (y-z)‖^2 := by
  have hh : coeff (f*g) y = ∑ z ∈ ann X W, coeff g z * coeff f (y-z) := by
    rw [coeff_mul]
    symm
    refine sum_subset (subset_univ _) fun z _ hz => ?_
    have hu := mt mem_ann.mpr hz
    rw [vanish g W hu (fun x => by simpa using hg x 1),zero_mul]
  rw [hh]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp_rw [norm_mul]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [parseval_size]
  exact mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _)

lemma shift_ann (h : Locked W S) (f : ZMod X → ℝ) {z : ZMod X} (hz : z ∈ ann X W) :
    ∑ y ∈ S, ‖coeff f (y-z)‖^2 ≤ energy S f := by
  rw [←sum_image (f:=fun y => ‖coeff f y‖^2) (g:=fun y => y-z)
    (fun _ _ _ _ hu => sub_left_inj.mp hu)]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  exact image_subset_iff.mpr (fun y hy => h y hy z hz)

lemma energy_mask (h : Locked W S) (hw : 0 < W) (f : ZMod X → ℝ)
    (hg : Invariant W g) :
    energy S (f*g) ≤ size g * (W * energy S f) := by
  refine (sum_le_sum (fun y _ => coeff_cost f hg y) (s:=S)).trans ?_
  rw [←mul_sum,sum_comm]
  have hp : 0 ≤ size g := expect_nonneg fun _ _ => sq_nonneg _
  refine mul_le_mul_of_nonneg_left ((sum_le_sum (fun z hz => shift_ann h f hz)).trans ?_) hp
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ann_card hw))
    (sum_nonneg fun _ _ => sq_nonneg _)


end
end Linnik2.Orbit

end

/- AuraTwist -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

open GBLin.LongArc GBLin.Pressure.Minor

open GBLin.Pressure

open Cubes.AP

variable [NeZero X] {S : Finset (ZMod X)} {f g : ZMod X → ℝ}

lemma ray_ann {z : ZMod X} (hw : W ∣ wheel d) (hz : z ∈ ann X W)
    (h : ℕ) (i : Fin (span d X)) :
    z * ray X d h i = z * ((h*2:ℕ):ZMod X) := by
  have he : (wheel d:ZMod X)*z = 0 := by
    obtain ⟨a,ha⟩ := hw
    rw [ha,Nat.cast_mul,mul_comm (W:ZMod X),mul_assoc,mem_ann.mp hz,mul_zero]
  have ht := atom_eq d (dvd_mul_left 2 h) i.val
  rw [ray,show h*2^(d*i.val+1) = h*2 * 2^(d*i.val) by rw [pow_succ];ring,←ht,
    Nat.cast_add,Nat.cast_mul,mul_add,←mul_assoc,mul_comm z,he,zero_mul,zero_add]

lemma symb_twist {z : ZMod X} (hw : W ∣ wheel d) (hz : z ∈ ann X W)
    (h : ℕ) (y : ZMod X) :
    ‖symb (ray X d h) (y-z)‖ = ‖symb (ray X d h) y‖ := by
  have he : symb (ray X d h) (y-z) =
      stdAddChar (z*((h*2:ℕ):ZMod X)) * symb (ray X d h) y := by
    simp only [symb,sub_mul,neg_sub,ray_ann hw hz]
    simp only [sub_eq_add_neg,AddChar.map_add_eq_mul,
      ←mul_sum,mul_div_assoc]
  rw [he,norm_mul]
  simp [stdAddChar_apply]

lemma spot_locked (hw : W ∣ wheel d) (hn : W ∣ wheel n.factorial) (b : ℕ) :
    Locked W (spotlight X n d b) := by
  intro y hy z hz
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨?_,?_⟩
  · have he : intensity X d b (y-z) = intensity X d b y := by
      simp only [intensity,symb_twist hw hz]
    exact mem_filter.mpr ⟨mem_univ _,he.symm ▸ (mem_filter.mp h₁).2⟩
  · have he : (wheel n.factorial:ZMod X)*z = 0 := by
      obtain ⟨a,ha⟩ := hn
      rw [ha,Nat.cast_mul,mul_comm (W:ZMod X),mul_assoc,mem_ann.mp hz,mul_zero]
    rw [mul_sub,he,sub_zero]
    exact h₂


end
end Linnik2.Orbit

end

/- AuraColor -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

open GBLin.LongArc GBLin.Pressure.Minor

open GBLin.Pressure

open Cubes.AP hiding P

variable [NeZero X] {S : Finset (ZMod X)} {f g : ZMod X → ℝ}

variable [NeZero W]

omit [NeZero W] in
lemma color_bound (l : (ZMod W)ˣ) :
    size (color l (X:=X)) ≤ (W:ℝ)^2 := by
  refine expect_le univ_nonempty fun i _ => ?_
  exact pow_le_pow_left₀ (color_nn _ _) ((color_le l i).trans
    (Nat.cast_le.mpr (Nat.totient_le _))) 2

lemma color_mass (l : (ZMod W)ˣ) (hd : 0 < d) (hb : 0 < b)
    (hw : W ∣ wheel d) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], wheel n.factorial ∣ X →
      energy (spotlight X n d b) (P X * color l) ≤ ε := by
  have hp := NeZero.pos W
  have hδ : 0 < ε/((W:ℝ)^2*W) := by positivity
  filter_upwards [prime_mass hd hb hδ,eventually_ge_atTop d] with n hn hs
  have hw' : W ∣ wheel n.factorial := hw.trans
    (Nat.mul_dvd_mul_left _ (Nat.pow_sub_one_dvd_pow_sub_one 2 (Nat.dvd_factorial hd hs)))
  filter_upwards [hn] with X hx
  intro _ hwx
  have hu := energy_mask (spot_locked hw hw' b) hp (P X) (color_inv l (hw'.trans hwx))
  have hv := (le_div_iff₀ (by positivity : (0:ℝ)<(W:ℝ)^2*W)).mp (hx hwx)
  rw [mul_comm,mul_assoc] at hv
  exact hu.trans ((mul_le_mul_of_nonneg_right (color_bound l)
    (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))).trans hv)


end
end Linnik2.Orbit

end

/- AuraFollow -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

open GBLin.LongArc GBLin.Pressure.Minor

open GBLin.Pressure

open Cubes.AP hiding P

variable [NeZero X] {S : Finset (ZMod X)} {f g : ZMod X → ℝ}

variable {w : ℕ} {l : (ZMod w)ˣ} {o : Run s (k+1) l η} {Y₀ Y₁ : FieldAt}
variable {α : Origin} {T₀ : Envelope}

def follow (u : ZMod X) (f : ZMod X → ℝ) : ZMod X → ℝ := fun x => f (x+u)

lemma follow_test {f : ZMod X → ℝ} (u : ZMod X) {d h : ℕ} (he : LinearImage X d h T₀ f ε) :
    LinearImage X d h T₀ (follow u f) ε := by
  obtain ⟨v,hv,χ,hχ,hi,hg⟩ := he
  refine ⟨follow u v,cube.mpr fun x => cube.mp hv _,follow u χ,cube.mpr fun x => cube.mp hχ _,
    ?_,?_⟩
  · intro x y
    unfold follow
    rw [add_right_comm]
    exact hi _ _
  have ht (z : ZMod X) : shift (-ray X d h) (follow u v) z = shift (-ray X d h) v (z+u) := by
    simp only [shift_at,follow,add_right_comm _ _ u]
  unfold size at hg ⊢
  simp only [Pi.sub_apply,Pi.mul_apply,ht] at hg ⊢
  exact (mean_shift u (fun x => (χ x * shift (-ray X d h) v x - f x)^2)).le.trans hg

abbrev flow (α : Origin) (Y₀ : FieldAt) : FieldAt := fun x => follow (α x) (Y₀ x)

lemma smooth_flow (hy : RaySmooth o d h Y₀) (α : Origin) :
    RaySmooth o d h (flow α Y₀) := by
  intro ε he
  obtain ⟨T₀,ht⟩ := hy ε he
  exact ⟨T₀,ht.mono fun x hx => follow_test _ hx⟩

def Follows (o : Run s m l η) (U Y : FieldAt) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x in o.models, ∀ u : x.Space,
    |pair (U x - Y x) (follow u (Y x))| ≤ ε

theorem test_flow (hy : Profile o d h Y₀) (hd : 0 < d) (hh : 0 < h) :
    Follows o (rawPrime d h l) Y₀ := by
  let B (x : Sample) (u : x.Space) := |pair (rawPrime d h l x-Y₀ x) (follow u (Y₀ x))|
  have hex (x : Sample) := exists_max_image univ (B x) univ_nonempty
  choose α _ hmax using hex
  intro ε he
  filter_upwards [hy.test hd hh hd hh ((smooth_flow hy.smooth α).deep hd) ε he] with x hx u
  exact (hmax x u (mem_univ _)).trans hx


end
end Linnik2.Orbit

end

/- AuraRealize -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

open GBLin.LongArc GBLin.Pressure.Minor

open GBLin.Pressure

open Cubes.AP hiding P

variable [NeZero X] {S : Finset (ZMod X)} {f g : ZMod X → ℝ}

variable {w : ℕ} {l : (ZMod w)ˣ} {o : Run s (k+1) l η} {Y₀ Y₁ : FieldAt}
variable {α : Origin} {T₀ : Envelope}

def Realizes (X : ℕ) [NeZero X] (F : ZMod X → ℝ) :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (a : ι → ZMod X),
    ∀ y, symb a y = (F y:ℂ)

lemma symb_mean (a : ι → ZMod X) (y : ZMod X) :
    symb a y = 𝔼 i, stdAddChar (-(y*a i)) := by
  rw [symb,expect_eq_sum_div_card,card_univ]

lemma Realizes.one (X : ℕ) [NeZero X] : Realizes X (fun _ => 1) := by
  refine ⟨Unit,inferInstance,inferInstance,fun _ => 0,fun y => ?_⟩
  simp [symb]

lemma Realizes.mul (hf : Realizes X f) (hg : Realizes X g) :
    Realizes X (fun y => f y*g y) := by
  obtain ⟨I,hI,_,a,ha⟩ := hf
  obtain ⟨J,hJ,_,b,hb⟩ := hg
  refine ⟨I × J,inferInstance,inferInstance,fun z => a z.1 + b z.2,fun y => ?_⟩
  rw [Complex.ofReal_mul,←ha,←hb]
  simp only [symb_mean,mul_add,neg_add,AddChar.map_add_eq_mul]
  rw [←univ_product_univ,expect_product]
  simp only [←mul_expect,←expect_mul]

lemma Realizes.pow (hf : Realizes X f) (m : ℕ) : Realizes X (fun y => f y^m) := by
  induction m with
  | zero => simpa only [pow_zero] using Realizes.one X
  | succ m ih => simp only [pow_succ];exact ih.mul hf


end
end Linnik2.Orbit

end

/- AuraMean -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

open GBLin.LongArc GBLin.Pressure.Minor

open GBLin.Pressure

open Cubes.AP hiding P

variable [NeZero X] {S : Finset (ZMod X)} {f g : ZMod X → ℝ}

variable {w : ℕ} {l : (ZMod w)ˣ} {o : Run s (k+1) l η} {Y₀ Y₁ : FieldAt}
variable {α : Origin} {T₀ : Envelope}

lemma intensity_realizes [NeZero d] [NeZero (span d X)] (b : ℕ) :
    Realizes X (intensity X d b) := by
  let a (i : Fin d) := ray X d (b*2^i.val)
  let v (i : Fin d) (p : Fin (span d X) × Fin (span d X)) := a i p.1 + (-a i) p.2
  have he (i : Fin d) (y : ZMod X) :
      symb (v i) y = ((‖symb (a i) y‖^2:ℝ):ℂ) := by
    rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj,←symb_neg]
    simp only [v,symb_mean,mul_add,neg_add,AddChar.map_add_eq_mul]
    rw [←univ_product_univ,expect_product]
    simp only [←mul_expect,←expect_mul]
  refine ⟨Fin d × Fin (span d X) × Fin (span d X),inferInstance,inferInstance,
    fun z => v z.1 z.2,fun y => ?_⟩
  rw [symb_mean,←univ_product_univ,expect_product]
  simp only [←symb_mean,he]
  simp only [intensity,a,expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_natCast]


end
end Linnik2.Orbit

end

/- AuraEnergy -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

open GBLin.LongArc GBLin.Pressure.Minor

open GBLin.Pressure

open Cubes.AP hiding P

variable [NeZero X] {S : Finset (ZMod X)} {f g : ZMod X → ℝ}

variable {w : ℕ} {l : (ZMod w)ˣ} {o : Run s (k+1) l η} {Y₀ Y₁ : FieldAt}
variable {α : Origin} {T₀ : Envelope}

def level (A f : ZMod X → ℝ) := ∑ y, A y*‖coeff f y‖^2

def cross (A f g : ZMod X → ℝ) :=
  ∑ y, A y*((coeff f y)*conj (coeff g y)).re

lemma cross_real {a : ι → ZMod X} {A : ZMod X → ℝ} (ha : ∀ y, symb a y = (A y:ℂ))
    (f g : ZMod X → ℝ) : cross A f g = pair f (shift a g) := by
  have he := congrArg Complex.re (parseval f (shift a g))
  rw [Complex.ofReal_re,Complex.re_sum] at he
  refine Eq.trans ?_ he.symm
  refine sum_congr rfl fun y _ => ?_
  rw [coeff_shift,ha,map_mul,Complex.conj_ofReal,mul_left_comm,Complex.re_ofReal_mul]

lemma cross_sq (A f g : ZMod X → ℝ) :
    level A f = level A g + 2*cross A (f-g) g + level A (f-g) := by
  simp only [level,cross,coeff_sub,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.mul_re,
    Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im]
  ring

lemma cross_test {A : ZMod X → ℝ} (ha : Realizes X A)
    (ht : ∀ z, |pair (f-g) (follow z g)| ≤ ε) :
    |cross A (f-g) g| ≤ ε := by
  obtain ⟨ι,_,_,a,ha⟩ := ha
  rw [cross_real ha]
  have he : pair (f-g) (shift a g) = 𝔼 i, pair (f-g) (follow (a i) g) := by
    simp only [pair,shift_at,mul_expect,follow]
    rw [expect_comm]
  rw [he]
  exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun i _ => ht _)


end
end Linnik2.Orbit

end

/- AuraShell -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

open GBLin.LongArc GBLin.Pressure.Minor

open GBLin.Pressure

open Cubes.AP hiding P

variable [NeZero X] {S : Finset (ZMod X)} {f g : ZMod X → ℝ}

variable {w : ℕ} {l : (ZMod w)ˣ} {o : Run s (k+1) l η} {Y₀ Y₁ : FieldAt}
variable {α : Origin} {T₀ : Envelope}

def cap (W : ℕ) (y : ZMod X) : ℝ := if (W:ZMod X)*y = 0 then 1 else 0

lemma cap_realizes (W : ℕ) : Realizes X (cap W) := by
  refine ⟨ZMod X,inferInstance,inferInstance,fun u => -((W:ZMod X)*u),fun y => ?_⟩
  simp only [symb,mul_neg,neg_neg,←mul_assoc,mul_comm y (W:ZMod X)]
  simp only [mul_comm ((W:ZMod X)*y),AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar X),ZMod.card,cap]
  have hp : (X:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne X
  split <;> simp_all

def shell (W : ℕ) (A : ZMod X → ℝ) := fun y =>
  if (W:ZMod X)*y = 0 then 0 else A y

lemma cross_shell (W : ℕ) (A f g : ZMod X → ℝ) :
    cross (shell W A) f g = cross A f g - cross (fun y => A y * cap W y) f g := by
  rw [cross,cross,cross,←sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  unfold cap shell
  split <;> simp

lemma shell_bound (W : ℕ) {A : ZMod X → ℝ} (ha : Realizes X A) (hp : ∀ y, 0 ≤ A y)
    (ht : ∀ z, |pair (f-g) (follow z g)| ≤ ε) :
    level (shell W A) g ≤ level (shell W A) f + 4*ε := by
  have he := cross_sq (shell W A) f g
  have hu : 0 ≤ level (shell W A) (f-g) :=
    sum_nonneg fun y _ => mul_nonneg (by unfold shell;split;exact le_rfl;exact hp _) (sq_nonneg _)
  rw [cross_shell] at he
  linarith only [he,hu,(abs_le.mp (cross_test ha ht)).1,
    (abs_le.mp (cross_test (ha.mul (cap_realizes W)) ht)).2]


end
end Linnik2.Orbit

end

/- AuraCompare -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

open GBLin.LongArc GBLin.Pressure.Minor

open GBLin.Pressure

open Cubes.AP hiding P

variable [NeZero X] {S : Finset (ZMod X)} {f g : ZMod X → ℝ}

variable {w : ℕ} {l : (ZMod w)ˣ} {o : Run s (k+1) l η} {Y₀ Y₁ : FieldAt}
variable {α : Origin} {T₀ : Envelope}

def cut (X W : ℕ) [NeZero X] (F : ZMod X → ℝ) (A : ℝ) :=
  (univ.filter fun y => (W:ZMod X)*y ≠ 0 ∧ A < F y)

lemma lower_power (W m : ℕ) {F : ZMod X → ℝ} (hp : ∀ y, 0 ≤ F y) (ha : 0 ≤ A)
    (g : ZMod X → ℝ) :
    A^m * energy (cut X W F A) g ≤ level (shell W (fun y => F y^m)) g := by
  rw [energy,cut,mul_sum,sum_filter]
  refine sum_le_sum fun y _ => ?_
  split
  next h =>
    rw [shell,ite_eq_right h.1]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h.2.le _) (sq_nonneg _)
  exact mul_nonneg (by unfold shell;split;exact le_rfl;exact pow_nonneg (hp _) _) (sq_nonneg _)

lemma upper_power (W m : ℕ) {F : ZMod X → ℝ} (hp : ∀ y, 0 ≤ F y)
    (hu : ∀ y, F y ≤ 1) (ha : 0 ≤ A) (g : ZMod X → ℝ) :
    level (shell W (fun y => F y^m)) g ≤ A^m * size g + energy (cut X W F A) g := by
  rw [parseval_size,energy,cut,mul_sum,sum_filter,←sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  unfold shell
  by_cases he : (W:ZMod X)*y=0
  · rw [ite_eq_left he,zero_mul]
    split <;> positivity
  rw [ite_eq_right he]
  by_cases hv : A < F y
  · rw [ite_eq_left (And.intro he hv)]
    exact le_add_of_nonneg_of_le (by positivity)
      (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hp _) (hu _)))
  rw [ite_eq_right (fun hx => hv hx.2),add_zero]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hp _) (le_of_not_gt hv) _) (sq_nonneg _)


end
end Linnik2.Orbit

end

/- AuraSlope -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

open GBLin.LongArc GBLin.Pressure.Minor

open GBLin.Pressure

open Cubes.AP hiding P

variable [NeZero X] {S : Finset (ZMod X)} {f g : ZMod X → ℝ}

variable {w : ℕ} {l : (ZMod w)ˣ} {o : Run s (k+1) l η} {Y₀ Y₁ : FieldAt}
variable {α : Origin} {T₀ : Envelope}

theorem slide {F : ZMod X → ℝ} (hf : Realizes X F) (hp : ∀ y, 0 ≤ F y)
    (hu : ∀ y, F y ≤ 1) (W m : ℕ) (ha : 0 ≤ A) (hc : 0 < C)
    (ht : ∀ z, |pair (f-g) (follow z g)| ≤ ε) :
    energy (cut X W F C) g ≤ (A/C)^m * size f + (energy (cut X W F A) f + 4*ε)/C^m := by
  rw [div_pow,div_mul_eq_mul_div,←add_div,le_div_iff₀ (by positivity),mul_comm _ (C^m)]
  refine (lower_power W m hp hc.le g).trans ((shell_bound W (hf.pow m)
    (fun y => pow_nonneg (hp y) _) ht).trans ?_)
  rw [←add_assoc]
  exact add_le_add_left (upper_power W m hp hu ha f) _

lemma slope (ha : 0 ≤ A) (hc : A < C) (hu : 0 < c) (he : 0 < ε) :
    ∃ m : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ (x y : ℝ), x ≤ c → y ≤ δ → (A/C)^m * x + (y+4*δ)/C^m ≤ ε := by
  have hc' := ha.trans_lt hc
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha hc'.le)
    ((div_lt_one hc').mpr hc)
  obtain ⟨m,hm⟩ := (hl.eventually (ge_mem_nhds (show 0 < ε/(2*c) by positivity))).exists
  refine ⟨m,ε*C^m/10,by positivity,?_⟩
  intro x y hx hy
  have h₁ : (A/C)^m*x ≤ ε/2 := by
    refine (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (A/C)^m)).trans ?_
    linarith only [(le_div_iff₀ (by positivity : 0<2*c)).mp hm]
  have h₂ : (y+4*(ε*C^m/10))/C^m ≤ ε/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hy]
  exact (add_le_add h₁ h₂).trans_eq (add_halves ε)


end
end Linnik2.Orbit

end

/- AuraRaw -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

open GBLin.LongArc GBLin.Pressure.Minor

open GBLin.Pressure

open Cubes.AP hiding P

variable [NeZero X] {S : Finset (ZMod X)} {f g : ZMod X → ℝ}

variable {w : ℕ} {l : (ZMod w)ˣ} {o : Run s (k+1) l η} {Y₀ Y₁ : FieldAt}
variable {α : Origin} {T₀ : Envelope}

lemma shifted_energy (a : ι → ZMod X) (S : Finset (ZMod X)) (f : ZMod X → ℝ) :
    energy S (shift a f) ≤ energy S f := by
  refine sum_le_sum fun y _ => ?_
  rw [coeff_shift,norm_mul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (symb_bound _ _)) 2

lemma spot_cut (X n d b : ℕ) [NeZero X] :
    cut X (wheel n.factorial) (intensity X d b) ((52205:ℝ)/100000) = spotlight X n d b := by
  ext
  simp [spotlight,outer,bright,cut,and_comm]

def Low (o : Run s m l η) (d b : ℕ) (Y₀ : FieldAt) (A : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ᶠ x in o.models,
    energy (cut x.modulus (wheel n.factorial) (intensity x.modulus d b) A) (Y₀ x) ≤ ε

theorem raw_low [NeZero w] (o : Run s (k+1) l η) (hd : 0 < d) (hb : 0 < b)
    (hw : w ∣ wheel d) (j h : ℕ) :
    Low o d b (rawPrime j h l) ((52205:ℝ)/100000) := by
  intro ε he
  filter_upwards [color_mass l hd hb hw he] with n hn
  filter_upwards [o.space_tends.eventually hn,o.tends.eventually_ge_atTop n] with x hx hx'
  have hdvd : wheel n.factorial ∣ x.modulus :=
    (wheel_chain hx').trans (dvd_mul_right _ _)
  rw [spot_cut]
  exact (shifted_energy ..).trans (hx hdvd)


end
end Linnik2.Orbit

end

/- AuraModel -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

open GBLin.LongArc GBLin.Pressure.Minor

open GBLin.Pressure

open Cubes.AP hiding P

variable [NeZero X] {S : Finset (ZMod X)} {f g : ZMod X → ℝ}

variable {w : ℕ} {l : (ZMod w)ˣ} {o : Run s (k+1) l η} {Y₀ Y₁ : FieldAt}
variable {α : Origin} {T₀ : Envelope}

lemma intensity_unit [NeZero d] (b : ℕ) (y : ZMod X) :
    0 ≤ intensity X d b y ∧ intensity X d b y ≤ 1 := by
  exact ⟨expect_nonneg fun _ _ => sq_nonneg _,expect_le univ_nonempty fun _ _ =>
    pow_le_one₀ (norm_nonneg _) (symb_bound _ _)⟩

theorem lift_low (hL : Low o d b Y₀ A) (hm : HasMoment o Y₀ 2)
    (ht : Follows o Y₀ Y₁) (hd : 0 < d) (ha : 0 ≤ A) (hc : A < C) :
    Low o d b Y₁ C := by
  obtain ⟨D,hD,h₀⟩ := hm
  intro ε he
  obtain ⟨m,δ,hδ,hs⟩ := slope ha hc hD he
  let : NeZero d := ⟨hd.ne'⟩
  filter_upwards [hL δ hδ] with n hn
  filter_upwards [hn,h₀,ht δ hδ,o.span hd] with x hx hu ht' hv
  let : NeZero (span d x.modulus) := ⟨hv.ne'⟩
  exact (slide (intensity_realizes b) (fun y => (intensity_unit b y).1)
    (fun y => (intensity_unit b y).2) (wheel n.factorial) m ha (ha.trans_lt hc) ht').trans
    (hs _ _ hu hx)

theorem profile_low [NeZero w] (hy : Profile o j h Y₀) (hj : 0 < j) (hh : 0 < h)
    (hd : 0 < d) (hb : 0 < b) (hw : w ∣ wheel d) (hc : (52205:ℝ)/100000 < C) :
    Low o d b Y₀ C :=
  lift_low (raw_low o hd hb hw j h) (o.raw_moment hj hh (by decide))
    (test_flow hy hj hh) hd (by norm_num) hc


end
end Linnik2.Orbit

end

/- JetTwist -/
section
namespace Linnik2.Orbit.Binary
open Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
open Cubes.AP hiding P
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ} {f g : ℕ → ℝ → ℝ}

def phaseShift (f : ℕ → ℝ → ℝ) (u : ℝ) (j : ℕ) (t : ℝ) :=
  f j (t+2^j*u)

lemma Predictor.offset (hf : Predictor f) (u : ℝ) : Predictor (phaseShift f u) := by
  refine ⟨fun j t => ?_,fun j t => ?_⟩ <;> unfold phaseShift
  · rw [add_right_comm, hf.period j]
  rw [add_right_comm t (1/2)]
  exact hf.budget _ _

lemma Controlled.offset (hf : Controlled f C) (u : ℝ) : Controlled (phaseShift f u) C := by
  refine ⟨hf.1,fun j x y => ?_⟩
  simpa only [phaseShift,add_sub_add_right_eq_sub] using hf.2 j (x+2^j*u) (y+2^j*u)

lemma shift_reward (f : ℕ → ℝ → ℝ) (t u : ℝ) (L : ℕ) :
    reward (phaseShift f u) L t = reward f L (t+u) := by
  simp only [reward,mul_add,phaseShift]

variable [NeZero X]

lemma angle_sum (y z : ZMod X) :
    ang y + ang z = ang (y+z) + (((y.val+z.val)/X:ℕ):ℝ) := by
  have h : (((y.val+z.val) % X:ℕ):ℝ) + X * (((y.val+z.val)/X:ℕ):ℝ) =
      (y.val:ℝ) + z.val := by exact_mod_cast Nat.mod_add_div (y.val+z.val) X
  rw [ang,ang,ang,ZMod.val_add,←add_div]
  rw [←h,add_div,mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne X : (X:ℝ) ≠ 0)]

lemma Predictor.ang_shift (hf : Predictor f) (z y : ZMod X) (b L : ℕ) :
    reward (phaseShift f (ang ((b:ZMod X)*z))) L (ang ((b:ZMod X)*(y-z))) =
      reward f L (ang ((b:ZMod X)*y)) := by
  have hu : Periodic (reward f L) 1 := hf.cycle L
  rw [shift_reward,angle_sum,←mul_add,sub_add_cancel]
  simpa only [nsmul_eq_mul,mul_one] using
    hu.nsmul (((b*(y-z):ZMod X).val + ((b:ZMod X)*z).val)/X) (ang ((b:ZMod X)*y))


end
end Linnik2.Orbit.Binary

end

/- JetMask -/
section
namespace Linnik2.Orbit.Binary
open Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
open Cubes.AP hiding P
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ} {f g : ℕ → ℝ → ℝ}

variable [NeZero X] {z : ZMod X} {S T : Finset (ZMod X)}
variable {F G : ZMod X → ℝ}

lemma move_rare (hw : W ∣ wheel n.factorial) (hz : z ∈ ann X W) (hf : Predictor f)
    (y : ZMod X) (hy : y ∈ outer (wheel n.factorial) (rare X L b f C)) :
    y-z ∈ outer (wheel n.factorial) (rare X L b (phaseShift f (ang ((b:ZMod X)*z))) C) := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · rw [hf.ang_shift]
    exact (mem_filter.mp h₁).2
  have he : (wheel n.factorial:ZMod X)*z = 0 := by
    obtain ⟨a,ha⟩ := hw
    rw [ha,Nat.cast_mul,mul_comm (W:ZMod X),mul_assoc,mem_ann.mp hz,mul_zero]
  rw [mul_sub,he,sub_zero]
  exact h₂

lemma moving_score (hw : W ∣ wheel k) (hz : z ∈ ann X W) (hp : ∀ y ∈ S, y-z ∈ T)
    (h : ℕ) (F : ZMod X → ℝ) :
    ∑ y ∈ S, ‖symb (ray X k h) y‖^40 * ‖coeff F (y-z)‖^2 ≤ score k h T F := by
  let v := fun y => ‖symb (ray X k h) y‖^40 * ‖coeff F y‖^2
  have he : ∑ y ∈ S, v (y-z) =
      ∑ y ∈ S, ‖symb (ray X k h) y‖^40 * ‖coeff F (y-z)‖^2 := by
    simp only [v,symb_twist hw hz]
  rw [←he,←sum_image (f:=v) (g:=fun y => y-z) (fun _ _ _ _ hu => sub_left_inj.mp hu)]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hp)
    (fun _ _ _ => mul_nonneg (by positivity) (sq_nonneg _))

lemma mask_score (hg : Invariant W G) (hw : 0 < W) (he : 0 ≤ ε)
    (hu : ∀ z ∈ ann X W, ∑ y ∈ S,
      ‖symb (ray X k h) y‖^40 * ‖coeff F (y-z)‖^2 ≤ ε) :
    score k h S (F*G) ≤ size G * (W * ε) := by
  refine le_trans (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (coeff_cost F hg y) (by positivity : 0 ≤ ‖symb (ray X k h) y‖^40)) ?_
  simp only [mul_left_comm _ (size G),←mul_sum]
  have hp : 0 ≤ size G := expect_nonneg fun _ _ => sq_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ hp
  simp only [mul_sum]
  rw [sum_comm]
  refine (sum_le_sum hu).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ann_card hw)) he


end
end Linnik2.Orbit.Binary

end

/- JetColor -/
section
namespace Linnik2.Orbit.Binary
open Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
open Cubes.AP hiding P
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ} {f g : ℕ → ℝ → ℝ}

variable [NeZero W]

theorem color_rare (l : (ZMod W)ˣ) (hd : 0 < d) (hk : 0 < k) (hh : 0 < h)
    (hb : 0 < b) (hw : W ∣ wheel k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], wheel n.factorial ∣ X →
    ∀ f C, Predictor f → Controlled f C →
    score k h (outer (wheel n.factorial) (rare X (steps d X) b f C)) (P X * color l) ≤ ε := by
  have hp := NeZero.pos W
  let δ := ε/((W:ℝ)^2*W)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [rare_score hd hk hh hb hδ,eventually_ge_atTop k] with n hn hs
  have hw' : W ∣ wheel n.factorial := hw.trans
    (Nat.mul_dvd_mul_left _ (Nat.pow_sub_one_dvd_pow_sub_one 2 (Nat.dvd_factorial hk hs)))
  filter_upwards [hn] with X hx
  intro _ hwx f C hf hc
  have hv : (W:ℝ)^2 * (W * δ) ≤ ε := by
    rw [←mul_assoc,mul_div_cancel₀ _ (by positivity : (W:ℝ)^2*W ≠ 0)]
  refine le_trans (mask_score (color_inv l (hw'.trans hwx)) hp hδ.le ?_)
    ((mul_le_mul_of_nonneg_right (color_bound l) (by positivity)).trans hv)
  intro z hz
  exact (moving_score hw hz (move_rare (C:=C) (L:=steps d X) (b:=b) hw' hz hf) h (P X)).trans
    (hx hwx _ _ (hf.offset _) (hc.offset _))

omit [NeZero W] in
lemma shift_score [NeZero X] {ι : Type} [Fintype ι] (a : ι → ZMod X)
    (S : Finset (ZMod X)) (F : ZMod X → ℝ) :
    score k h S (shift a F) ≤ score k h S F := by
  refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [coeff_shift,norm_mul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (symb_bound _ _)) 2


end
end Linnik2.Orbit.Binary

end

/- JetPeak -/
section
namespace Linnik2.Orbit.Binary
open ZMod Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
open Cubes.AP hiding P
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ} {f g : ℕ → ℝ → ℝ}
variable [NeZero X] {M Q : ZMod X → ℂ} {F G : ZMod X → ℝ}

def Level (Q : ZMod X → ℂ) (R : ℝ) :=
  ∀ z, ‖∑ y, Q y * stdAddChar (y*z)‖ ≤ R

structure Price (M : ZMod X → ℂ) (C : ℝ) : Prop where
  pos : 0 ≤ C
  act : ∀ {Q R}, 0 ≤ R → Level Q R → Level (fun y => M y * Q y) (C * R)

lemma Level.conj (hq : Level Q R) : Level (fun y => starRingEnd ℂ (Q y)) R := by
  intro z
  have h := hq (-z)
  rw [←Complex.norm_conj,map_sum] at h
  simpa only [mul_neg,map_mul,char_neg,starRingEnd_self_apply] using h

lemma Price.relax (hm : Price M C) (hc : C ≤ D) : Price M D :=
  ⟨hm.pos.trans hc,fun hr hq z => (hm.act hr hq z).trans (mul_le_mul_of_nonneg_right hc hr)⟩

lemma Price.constant (a : ℂ) : Price (fun _ : ZMod X => a) ‖a‖ := by
  refine ⟨norm_nonneg _,?_⟩
  intro q R _ hq z
  simp only [mul_assoc,←mul_sum,norm_mul]
  exact mul_le_mul_of_nonneg_left (hq z) (norm_nonneg _)

lemma Price.add (hm : Price M C) (hq : Price Q D) :
    Price (fun y => M y+Q y) (C+D) := by
  refine ⟨add_nonneg hm.pos hq.pos,?_⟩
  intro v R hr hv z
  simp only [add_mul,sum_add_distrib]
  exact (norm_add_le _ _).trans (add_le_add (hm.act hr hv z) (hq.act hr hv z))

lemma Price.mul (hm : Price M C) (hq : Price Q D) :
    Price (fun y => M y*Q y) (C*D) := by
  refine ⟨mul_nonneg hm.pos hq.pos,?_⟩
  intro v R hr hv
  simp only [mul_assoc]
  exact hm.act (mul_nonneg hq.pos hr) (hq.act hr hv)

lemma Price.conjugate (hm : Price M C) :
    Price (fun y => conj (M y)) C := by
  refine ⟨hm.pos,?_⟩
  intro v R hr hv
  simpa only [map_mul,starRingEnd_self_apply] using (hm.act hr hv.conj).conj

lemma Price.power (hm : Price M C) (m : ℕ) : Price (fun y => M y^m) (C^m) := by
  induction m with
  | zero => simpa using (Price.constant (X:=X) 1)
  | succ m ih => simp only [pow_succ]; exact ih.mul hm


end
end Linnik2.Orbit.Binary

end

/- JetFourier -/
section
namespace Linnik2.Orbit.Binary
open ZMod Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
open Cubes.AP hiding P
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ} {f g : ℕ → ℝ → ℝ}
variable [NeZero X] {M Q : ZMod X → ℂ} {F G : ZMod X → ℝ}

variable {ι : Type} [Fintype ι]

lemma Price.finite (a : ι → ZMod X → ℂ) (c : ι → ℝ)
    (ha : ∀ i, Price (a i) (c i)) :
    Price (fun y => ∑ i, a i y) (∑ i, c i) := by
  refine ⟨sum_nonneg fun i _ => (ha i).pos,?_⟩
  intro q R hr hq z
  simp only [sum_mul]
  rw [sum_comm]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => (ha i).act hr hq z)

lemma Price.atom (z : ZMod X) : Price (fun y => stdAddChar (y*z)) 1 := by
  refine ⟨by norm_num,?_⟩
  intro q R hr hq w
  simp only [one_mul,mul_comm _ (q _),mul_assoc,←AddChar.map_add_eq_mul,←mul_add]
  exact hq _

lemma Price.symbol (a : ι → ZMod X) : Price (symb a) 1 := by
  have h := Price.finite (fun i y => stdAddChar (y * (-a i))) (fun _ => (1:ℝ))
    (fun i => Price.atom _)
  have h' := h.mul (Price.constant ((Fintype.card ι:ℂ)⁻¹))
  simp only [mul_neg,←div_eq_mul_inv,sum_const,card_univ,nsmul_eq_mul,mul_one] at h'
  refine h'.relax ?_
  rw [norm_inv,Complex.norm_natCast]
  exact mul_inv_le_one

lemma Price.real (hm : Price M C) :
    Price (fun y => ((M y).re:ℂ)) C := by
  have h (z : ℂ) : (z.re:ℂ) = (z + conj z) * (1/2) := by
    rw [mul_one_div]
    apply (eq_div_iff (by norm_num : (2:ℂ) ≠ 0)).mpr
    apply Complex.ext <;> simp
    ring
  simp only [h]
  have hh := (hm.add hm.conjugate).mul (Price.constant (1/2))
  norm_num at hh
  convert hh using 1
  ring

lemma Price.of_realizes (hm : Realizes X F) :
    Price (fun y => (F y:ℂ)) 1 := by
  obtain ⟨I,hI,_,a,ha⟩ := hm
  simp only [←ha]
  exact Price.symbol a


end
end Linnik2.Orbit.Binary

end

/- JetCross -/
section
namespace Linnik2.Orbit.Binary
open ZMod Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
open Cubes.AP hiding P
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ} {f g : ℕ → ℝ → ℝ}
variable [NeZero X] {M Q : ZMod X → ℂ} {F G : ZMod X → ℝ}

variable {A : ZMod X → ℝ}

lemma follow_level (ht : ∀ z, |pair F (follow z G)| ≤ ε) :
    Level (fun y => coeff F y * conj (coeff G y)) ε := by
  intro z
  have he : follow z G = shift (fun _ : Unit => z) G := by
    ext
    simp [follow,shift_at]
  have hv := ht z
  rw [he,←Real.norm_eq_abs,←Complex.norm_real,parseval] at hv
  simpa only [coeff_shift,symb,map_mul,Fintype.sum_unique,Fintype.card_unique,Nat.cast_one,
    div_one,char_neg,starRingEnd_self_apply,mul_assoc,mul_comm (stdAddChar _)] using hv

lemma cross_price (ha : Price (fun y => (A y:ℂ)) C) (he : 0 ≤ ε)
    (ht : ∀ z, |pair F (follow z G)| ≤ ε) :
    |cross A F G| ≤ C*ε := by
  have hv := ha.act he (follow_level ht) 0
  simp at hv
  refine (Complex.abs_re_le_norm _).trans hv |>.trans' ?_
  rw [Complex.re_sum,cross]
  simp only [Complex.re_ofReal_mul,le_refl]

lemma shell_price (W : ℕ) (ha : Price (fun y => (A y:ℂ)) C) (hp : ∀ y, 0 ≤ A y)
    (he : 0 ≤ ε) (ht : ∀ z, |pair (F-G) (follow z G)| ≤ ε) :
    level (shell W A) G ≤ level (shell W A) F + 4*C*ε := by
  have heq := cross_sq (shell W A) F G
  have hu : 0 ≤ level (shell W A) (F-G) :=
    sum_nonneg fun y _ => mul_nonneg (by unfold shell;split;exact le_rfl;exact hp _) (sq_nonneg _)
  have hk : Price (fun y => ((A y * cap W y:ℝ):ℂ)) C := by
    simpa only [Complex.ofReal_mul,mul_one] using ha.mul (Price.of_realizes (cap_realizes W))
  rw [cross_shell] at heq
  linarith only [heq,hu,(abs_le.mp (cross_price ha he ht)).1,
    (abs_le.mp (cross_price hk he ht)).2]


end
end Linnik2.Orbit.Binary

end
