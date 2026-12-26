import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U19
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger020 for the common LinnikFiveUnconditional environment.

/- RibbonGrid -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}

def pin (N i : ℕ) : Tor := ↑((i:ℝ)/N)
def circleAt (L i : ℕ) := tone (pin (2^L) i) 1

lemma pin_twice (L i : ℕ) :
    pin (2^(L+1)) i + pin (2^(L+1)) i = pin (2^L) i := by
  rw [pin,pin,←AddCircle.coe_add]
  congr 1
  push_cast
  rw [pow_succ]
  ring

lemma pin_shift (L i : ℕ) :
    pin (2^(L+1)) (2^L + i) = pin (2^(L+1)) i + (↑(1/2:ℝ) : Tor) := by
  rw [pin,pin,←AddCircle.coe_add]
  congr 1
  push_cast
  rw [pow_succ]
  field_simp
  exact add_comm _ _

lemma at_sq (L i : ℕ) :
    circleAt (L+1) i ^ 2 = circleAt L i := by
  rw [circleAt,circleAt,sq,←tone_add,pin_twice]

lemma at_neg (L i : ℕ) :
    circleAt (L+1) (2^L+i) = -circleAt (L+1) i := by
  rw [circleAt,circleAt,pin_shift]
  simpa only [tone,Int.cast_one,div_one] using
    fourier_add_half_inv_index (n:=1) one_ne_zero zero_lt_one (pin (2^(L+1)) i)

def partition (L : ℕ) (u v : ℂ) := ∑ i ∈ range (2^L), heat L u v (circleAt L i)

theorem partition_step (L : ℕ) (u v : ℂ) :
    partition (L+1) u v ≤
    2 * (Real.exp (‖v+u‖^2/4) * partition L u (next (v+u))) := by
  rw [partition,partition,pow_succ,Nat.mul_two,sum_range_add,
    ←sum_add_distrib,mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := heat_sum L u v (circleAt (L+1) i) (tone_norm ..)
  rw [at_sq] at h
  rw [at_neg]
  exact (div_le_iff₀' (by norm_num : (0:ℝ)<2)).mp h



end
end Linnik2.Ribbon

end

/- RibbonPressure -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}

theorem next_bound (hc : ‖u‖+θ^2/4 ≤ θ) (hv : ‖v‖ ≤ θ^2/4) :
    ‖v+u‖^2/4 ≤ θ^2/4 := by
  have hs : ‖v+u‖ ≤ θ := by linarith [norm_add_le v u]
  gcongr

lemma split_heat (L : ℕ) (u v : ℂ) : 0 ≤ partition L u v :=
  sum_nonneg fun _ _ => (Real.exp_pos _).le

theorem partition_bound (hc : ‖u‖+θ^2/4 ≤ θ) (hv : ‖v‖ ≤ θ^2/4) (L : ℕ) :
    partition L u v ≤ (2:ℝ)^L * Real.exp (((L:ℝ)+1)*(θ^2/4)) := by
  induction L generalizing v with
  | zero =>
    simp only [partition,pow_zero,sum_range_one,heat,chain,range_zero,sum_empty,
      mul_zero,add_zero,Nat.cast_zero,zero_add,one_mul]
    apply Real.exp_le_exp.mpr
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,circleAt,tone_norm,mul_one]
    exact hv
  | succ L ih =>
    have hh := next_bound hc hv
    have hp : ‖next (v+u)‖ ≤ θ^2/4 := by
      unfold next
      rw [norm_div,norm_pow]
      norm_num
      exact hh
    refine (partition_step L u v).trans ?_
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.mpr hh)
      (ih hp) (split_heat ..) (Real.exp_pos _).le) (by norm_num : (0:ℝ) ≤ 2)) ?_
    rw [Nat.cast_succ,pow_succ (2:ℝ) L,show ((L:ℝ)+1+1)*(θ^2/4) =
      θ^2/4 + ((L:ℝ)+1)*(θ^2/4) by ring,Real.exp_add]
    exact le_of_eq (by ring)



end
end Linnik2.Ribbon

end

/- RibbonCompass -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}

def compass (s η : ℝ) (T : Finset ℂ) :=
  (∀ u ∈ T, ‖u‖ ≤ s) ∧ ∀ z : ℂ, ∃ u ∈ T, (s-η)*‖z‖ ≤ (u*z).re

lemma aim (hs : 0 ≤ s) (z : ℂ) :
    ∃ u : ℂ, ‖u‖ ≤ s ∧ (u*z).re = s * ‖z‖ := by
  by_cases h : z = 0
  · exact ⟨0,by simpa,by simp [h]⟩
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr h
  refine ⟨↑s / ↑‖z‖ * conj z,?_,?_⟩
  · rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,RCLike.norm_conj,div_mul_cancel₀ _ hn.ne']
  · rw [mul_assoc,Complex.conj_mul',←Complex.ofReal_pow,←Complex.ofReal_div,
      ←Complex.ofReal_mul,Complex.ofReal_re,sq,←mul_assoc,div_mul_cancel₀ _ hn.ne']

lemma compass_exists (hs : 0 ≤ s) (he : 0 < η) :
    ∃ T : Finset ℂ, compass s η T := by
  obtain ⟨U,hU,hf,hu⟩ := (isCompact_closedBall (0:ℂ) s).finite_cover_balls he
  refine ⟨hf.toFinset,fun u h => ?_,fun z => ?_⟩
  · simpa using hU (hf.mem_toFinset.mp h)
  obtain ⟨w,hw,ha⟩ := aim hs z
  obtain ⟨u,hu',hb⟩ := Set.mem_iUnion₂.mp (hu (show w ∈ Metric.closedBall (0:ℂ) s by simpa))
  refine ⟨u,hf.mem_toFinset.mpr hu',?_⟩
  have h : ‖w-u‖ ≤ η := (by simpa only [←dist_eq_norm] using (Metric.mem_ball.mp hb).le)
  have ha' := Complex.re_le_norm ((w-u)*z)
  rw [norm_mul,sub_mul,Complex.sub_re,ha] at ha'
  linarith [mul_le_mul_of_nonneg_right h (norm_nonneg z)]



end
end Linnik2.Ribbon

end

/- RibbonExponential -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

lemma pow_exp {t c : ℝ} (ht : 0 ≤ t) (hr : 0 < ρ) (hi : (n:ℝ) ≤ c*ρ) :
    t^n ≤ (ρ^n * Real.exp (-(n:ℝ))) * Real.exp (c*t) := by
  have he : t/ρ ≤ Real.exp (t/ρ - 1) := by linarith [Real.add_one_le_exp (t/ρ-1)]
  rw [mul_assoc,←Real.exp_add,mul_comm,←div_le_iff₀ (by positivity),←div_pow]
  refine (pow_le_pow_left₀ (by positivity) he n).trans ?_
  rw [←Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hc := mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mpr hi) ht
  linarith [show (n:ℝ)*(t/ρ) = (n:ℝ)/ρ*t by ring]

lemma compass_point (hT : compass s η T) (hr : 0 < ρ) (hi : (n:ℝ) ≤ (s-η)*ρ)
    (L : ℕ) (w : ℂ) :
    ‖chain L w‖^n ≤ (ρ^n * Real.exp (-(n:ℝ))) * ∑ u ∈ T, heat L u 0 w := by
  obtain ⟨u,hu,hl⟩ := hT.2 (chain L w)
  refine (pow_exp (norm_nonneg _) hr hi).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine le_trans ?_ (single_le_sum (f:=fun r => heat L r 0 w)
    (fun _ _ => (Real.exp_pos _).le) hu)
  simpa only [heat,zero_mul,zero_add] using Real.exp_le_exp.mpr hl

lemma compass_average (hT : compass s η T) (hr : 0 < ρ)
    (hi : (n:ℝ) ≤ (s-η)*ρ) (ht : s+θ^2/4 ≤ θ) (L : ℕ) :
    (∑ i ∈ range (2^L), ‖chain L (circleAt L i)‖^n) ≤
    (ρ^n * Real.exp (-(n:ℝ))) * (T.card *
      ((2:ℝ)^L * Real.exp (((L:ℝ)+1)*(θ^2/4)))) := by
  refine le_trans (sum_le_sum fun i _ => compass_point hT hr hi L (circleAt L i)) ?_
  rw [←mul_sum,sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [←nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun z hz => partition_bound ?_ ?_ L
  · linarith [hT.1 z hz]
  · rw [norm_zero]
    positivity



end
end Linnik2.Ribbon

end

/- RibbonRoots -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

lemma tone_times (i : ℕ) (x : Tor) (z : ℤ) : tone (i • x) z = tone x z ^ i := by
  induction i with
  | zero => simp [tone]
  | succ i ih => rw [succ_nsmul,tone_add,ih,pow_succ]

lemma tone_pin (R i : ℕ) (z : ℤ) : tone (pin R i) z = (tone (pin R 1) z)^i := by
  rw [←tone_times]
  congr 1
  rw [pin,pin,←AddCircle.coe_nsmul,nsmul_eq_mul,Nat.cast_one,mul_one_div]

lemma pin_end (hR : 0 < R) : pin R R = 0 := by
  rw [pin,div_self (by positivity),AddCircle.coe_period]

def bump (R : ℕ) (z : ℤ) := ∑ i ∈ range R, tone (pin R i) z

lemma bump_zero (R : ℕ) : bump R 0 = R := by simp [bump,tone]

lemma bump_either (hR : 0 < R) (z : ℤ) : bump R z = 0 ∨ bump R z = R := by
  have h : (tone (pin R 1) z)^R = 1 := by
    rw [←tone_pin,pin_end hR]
    simp [tone]
  unfold bump
  rw [sum_congr (rfl : range R = range R) (fun i _ => tone_pin R i z)]
  by_cases hh : tone (pin R 1) z = 1
  · right
    simp [hh]
  · left
    exact (mul_eq_zero.mp (show (∑ i ∈ range R, (tone (pin R 1) z)^i) *
      (tone (pin R 1) z - 1) = 0 from by rw [geom_sum_mul,h,sub_self])).resolve_right
        (sub_ne_zero.mpr hh)



end
end Linnik2.Ribbon

end

/- RibbonTies -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

def ties (a : I → ℕ) := 𝔼 i, 𝔼 j, if a i = a j then (1:ℝ) else 0

lemma atom_sq (a : I → ℕ) (n : ℕ) :
    ‖atom a n‖^2 = 𝔼 i, 𝔼 j, (if a i = n then (1:ℝ) else 0) *
      (if a j = n then (1:ℝ) else 0) := by
  have h : atom a n = (↑(𝔼 i, if a i = n then (1:ℝ) else 0):ℂ) := by
    rw [real_average,atom]
    exact expect_congr rfl fun i _ => by split_ifs <;> simp
  rw [h,Complex.norm_real,Real.norm_eq_abs,sq_abs,sq,expect_mul_expect]

lemma spend_ties (N : ℕ) (a : I → ℕ) : spend N (atom a) ≤ ties a := by
  simp only [spend,atom_sq,←expect_sum_comm,ties]
  refine expect_le_expect fun i _ => expect_le_expect fun j _ => ?_
  simp only [ite_mul,one_mul,zero_mul,sum_ite_eq]
  by_cases h : a i = a j
  · simp [h]
    split <;> norm_num
  · simp [h,Ne.symm h]

lemma ties_bound (hR : 0 < R) (a : I → ℕ) :
    R * ties a ≤ (𝔼 i, 𝔼 j, (bump R (a i - (a j:ℤ))).re) := by
  simp only [ties,mul_expect]
  refine expect_le_expect fun i _ => expect_le_expect fun j _ => ?_
  split_ifs with h
  · simp [h,bump_zero]
  · rcases bump_either hR ((a i:ℤ)-a j) with h|h <;> simp [h]



end
end Linnik2.Ribbon

end

/- RibbonGridBound -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

lemma average_real (f : I → ℂ) :
    (𝔼 i, f i).re = 𝔼 i, (f i).re := by
  simp only [expect_eq_sum_div_card]
  rw [←Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.re_sum]

lemma intensity_eq (a : I → ℕ) (x : Tor) :
    intensity a x = 𝔼 i, 𝔼 j, (tone x ((a i:ℤ) - a j)).re := by
  have h : intensity a x = (symbol a x * conj (symbol a x)).re := by
    rw [Complex.mul_conj',←Complex.ofReal_pow,Complex.ofReal_re]
    rfl
  simp only [h,symbol,conj_average,expect_mul_expect,average_real,sub_eq_add_neg,
    tone_sum,tone_neg]

theorem grid_ties (hR : 0 < R) (a : I → ℕ) :
    R * ties a ≤ ∑ i ∈ range R, intensity a (pin R i) := by
  simp only [intensity_eq,←expect_sum_comm]
  simpa only [bump,Complex.re_sum] using ties_bound hR a



end
end Linnik2.Ribbon

end

/- RibbonDigit -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

def digit (d L : ℕ) (i : Fin L) := d * 2^i.val

lemma digit_steps (d L k : ℕ) (v : Fin k → Fin L) :
    steps (digit d L) k v = d * steps (digit 1 L) k v := by
  simp only [steps,digit,one_mul,mul_sum]

lemma digit_ties (hd : 0 < d) (L k : ℕ) :
    ties (steps (digit d L) k) = ties (steps (digit 1 L) k) := by
  unfold ties
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
  rw [digit_steps d,digit_steps d]
  simp only [mul_right_inj' hd.ne']

lemma digit_symbol (L i : ℕ) :
    symbol (digit 1 L) (pin (2^L) i) = chain L (circleAt L i) / L := by
  rw [symbol,expect_eq_sum_div_card,card_univ,Fintype.card_fin]
  simp only [digit,one_mul,tone_scale,chain,circleAt]
  rw [Fin.sum_univ_eq_sum_range (fun j => tone (pin (2^L) i) 1 ^ (2^j:ℕ))]

lemma digit_intensity (L k i : ℕ) :
    intensity (steps (digit 1 L) k) (pin (2^L) i) =
      ‖chain L (circleAt L i)‖^(2*k) / (L:ℝ)^(2*k) := by
  rw [intensity,symbol_pow,digit_symbol,norm_pow,norm_div,Complex.norm_natCast,
    ←pow_mul,mul_comm k 2,div_pow]

theorem digit_grid (hd : 0 < d) (N k L : ℕ) :
    (2:ℝ)^L * spend N (atom (steps (digit d L) k)) ≤
      (∑ i ∈ range (2^L), ‖chain L (circleAt L i)‖^(2*k)) / (L:ℝ)^(2*k) := by
  refine (mul_le_mul_of_nonneg_left (spend_ties N _) (by positivity : 0 ≤ (2:ℝ)^L)).trans ?_
  rw [digit_ties hd]
  have h := grid_ties (R:=2^L) (by positivity) (steps (digit 1 L) k)
  simpa only [digit_intensity,Nat.cast_pow,Nat.cast_ofNat,←sum_div] using h



end
end Linnik2.Ribbon

end

/- RibbonMoment -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

def fluct (T : Finset ℂ) (θ ρ : ℝ) (L k : ℕ) :=
  T.card * ρ^(2*k) * Real.exp (((L:ℝ)+1)*(θ^2/4)-↑(2*k:ℕ))

theorem dyadic_spend (hd : 0 < d) (hL : 0 < L)
    (hT : compass s η T) (hr : 0 < ρ)
    (hi : ((2*k:ℕ):ℝ) ≤ (s-η)*(ρ*L)) (ht : s+θ^2/4 ≤ θ) (N : ℕ) :
    spend N (atom (steps (digit d L) k)) ≤ fluct T θ ρ L k := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^L)
  refine (digit_grid hd _ _ _).trans ?_
  refine (div_le_div_of_nonneg_right (compass_average hT (by positivity : 0 < ρ*L)
    hi ht L) (by positivity)).trans_eq ?_
  rw [mul_pow,fluct,sub_eq_add_neg,Real.exp_add]
  field_simp



end
end Linnik2.Ribbon

end

/- RibbonTorsion -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}

lemma pin_origin (hR : 0 < R) : addOrderOf (pin R 1) = R := by
  simpa only [pin,mul_one] using AddCircle.addOrderOf_div_of_gcd_eq_one
    (p:=(1:ℝ)) hR (Nat.gcd_one_left R)

lemma tone_origin (hR : 0 < R) (z : ℤ) :
    tone (pin R 1) z = 1 ↔ (R:ℤ) ∣ z := by
  rw [←show ((addOrderOf (pin R 1)):ℤ) = R by rw [pin_origin hR],
    addOrderOf_dvd_iff_zsmul_eq_zero,tone,fourier_apply]
  exact ⟨fun h => AddCircle.injective_toCircle one_ne_zero (Subtype.ext (by simpa using h)),
    fun h => by simp [h]⟩

lemma bump_exact (hR : 0 < R) (z : ℤ) :
    bump R z = if (R:ℤ) ∣ z then (R:ℂ) else 0 := by
  unfold bump
  rw [sum_congr (rfl : range R = range R) (fun i _ => tone_pin R i z)]
  by_cases h : (R:ℤ) ∣ z
  · simp [h,(tone_origin hR z).mpr h]
  · rw [ite_eq_right h]
    have hz := (tone_origin hR z).not.mpr h
    apply (mul_eq_zero.mp (show (∑ i ∈ range R, (tone (pin R 1) z)^i) *
      (tone (pin R 1) z - 1) = 0 from ?_)).resolve_right (sub_ne_zero.mpr hz)
    rw [geom_sum_mul,←tone_pin,pin_end hR]
    simp [tone]

def nodes (R : ℕ) := (range R).image (pin R)

lemma pin_mul (R i : ℕ) : pin R i = i • (pin R 1) := by
  rw [pin,pin,←AddCircle.coe_nsmul,nsmul_eq_mul,Nat.cast_one,mul_one_div]

lemma pin_inj (hR : 0 < R) : Set.InjOn (pin R) ↑(range R) := by
  intro i hi j hj hh
  rw [mem_coe,mem_range] at hi hj
  rw [pin_mul,pin_mul R j] at hh
  have aux (a b : ℕ) (ha : a < R) (hab : b ≤ a)
      (he : a • pin R 1 = b • pin R 1) : a = b := by
    have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      (show (a-b) • pin R 1 = 0 by exact add_left_cancel (a:=b • pin R 1) (by
        rw [←add_smul,Nat.add_sub_of_le hab,he,add_zero]))
    rw [pin_origin hR] at hd
    by_contra h
    have := Nat.le_of_dvd (show 0 < a-b by omega) hd
    omega
  rcases le_total i j with h|h
  · exact (aux j i hj h hh.symm).symm
  · exact aux i j hi h hh

lemma mem_nodes (hR : 0 < R) : x ∈ nodes R ↔ addOrderOf x ∣ R := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero,AddCircle.nsmul_eq_zero_iff hR]
  simp only [nodes,mem_image,mem_range,pin,mul_one]

lemma nodes_sum (hR : 0 < R) (z : ℤ) :
    (∑ x ∈ nodes R, tone x z) = if (R:ℤ) ∣ z then (R:ℂ) else 0 := by
  rw [nodes,sum_image (pin_inj hR)]
  exact bump_exact hR z


end
end Linnik2.Ribbon

end

/- RibbonDivisor -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}

def labels (F : Finset ℕ) := F.biUnion nodes

def divCoeff (F : Finset ℕ) (A : ℕ → ℝ) (x : Tor) : ℂ :=
  ∑ d ∈ F, if addOrderOf x ∣ d then ((A d:ℝ):ℂ) / d else 0

def divPoly (F : Finset ℕ) (A : ℕ → ℝ) (z : ℤ) : ℝ :=
  ∑ d ∈ F, if (d:ℤ) ∣ z then A d else 0

lemma mem_labels (hF : ∀ d ∈ F, 0 < d) : x ∈ labels F ↔ ∃ d ∈ F, addOrderOf x ∣ d := by
  rw [labels,mem_biUnion]
  exact exists_congr fun d => and_congr_right fun hd => mem_nodes (hF d hd)

lemma piece_sum (hF : ∀ d ∈ F, 0 < d) {d : ℕ} (hd : d ∈ F) (z : ℤ) (u : ℂ) :
    (∑ x ∈ labels F, (if addOrderOf x ∣ d then u / d else 0) * tone x z) =
      if (d:ℤ) ∣ z then u else 0 := by
  have hp := hF d hd
  have he : (labels F).filter (fun x => addOrderOf x ∣ d) = nodes d := by
    ext x
    rw [mem_filter,mem_nodes hp]
    exact ⟨And.right,fun h => ⟨(mem_labels hF).mpr ⟨d,hd,h⟩,h⟩⟩
  simp only [ite_mul,zero_mul,←sum_filter,he,←mul_sum,nodes_sum hp]
  split_ifs with h
  · exact div_mul_cancel₀ u (by exact_mod_cast hp.ne' : (d:ℂ) ≠ 0)
  · exact mul_zero _

theorem div_expands (hF : ∀ d ∈ F, 0 < d) (A : ℕ → ℝ) :
    expands (labels F) (divCoeff F A) (divPoly F A) := by
  intro z
  simp only [divCoeff,divPoly,Complex.ofReal_sum,apply_ite (Complex.ofReal),
    Complex.ofReal_zero,sum_mul]
  rw [sum_comm (s:=labels F)]
  exact sum_congr rfl fun d hd => (piece_sum hF hd z (A d)).symm

lemma div_real (F : Finset ℕ) (A : ℕ → ℝ) (x : Tor) :
    conj (divCoeff F A x) = divCoeff F A (-x) := by
  simp [divCoeff,addOrderOf_neg,apply_ite (starRingEnd ℂ)]


end
end Linnik2.Ribbon

end

/- RibbonCut -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}

def segment (F : Finset ℕ) (Q R : ℕ) :=
  (labels F).filter (fun x => Q ≤ addOrderOf x ∧ addOrderOf x < R)

def cutPoly (F : Finset ℕ) (A : ℕ → ℝ) (Q R : ℕ) (z : ℤ) :=
  (∑ x ∈ segment F Q R, divCoeff F A x * tone x z).re

lemma mem_segment (hF : ∀ d ∈ F, 0 < d) :
    x ∈ segment F Q R ↔ (∃ d ∈ F, addOrderOf x ∣ d) ∧
      Q ≤ addOrderOf x ∧ addOrderOf x < R := by
  rw [segment,mem_filter,mem_labels hF]

theorem cut_expands (hF : ∀ d ∈ F, 0 < d) (A : ℕ → ℝ) (Q R : ℕ) :
    expands (segment F Q R) (divCoeff F A) (cutPoly F A Q R) := by
  intro z
  have he : ∀ x ∈ segment F Q R, -x ∈ segment F Q R := by
    intro x hx
    rwa [mem_segment hF,addOrderOf_neg,←mem_segment hF]
  apply Complex.conj_eq_iff_re.mp
  rw [map_sum]
  exact sum_nbij' (fun x => -x) (fun x => -x) he he
    (fun x _ => neg_neg x) (fun x _ => neg_neg x)
    (fun x _ => by rw [map_mul,div_real,tone_mirror])

lemma cut_join (h : Q ≤ H) (h' : H ≤ R) (z : ℤ) :
    cutPoly F A Q R z = cutPoly F A Q H z + cutPoly F A H R z := by
  have hd : Disjoint (segment F Q H) (segment F H R) :=
    disjoint_left.mpr fun x hx hy =>
      ((mem_filter.mp hx).2.2).not_ge ((mem_filter.mp hy).2.1)
  have hu : segment F Q R = segment F Q H ∪ segment F H R := by
    ext x
    simp only [segment,mem_union,mem_filter]
    by_cases hh : H ≤ addOrderOf x
    · grind
    · grind
  rw [cutPoly,hu,sum_union hd,Complex.add_re]
  rfl

theorem cut_all (hF : F ⊆ Icc 1 L) :
    cutPoly F A 1 (L+1) = divPoly F A := by
  have hp : ∀ d ∈ F, 0 < d := fun d hd => (mem_Icc.mp (hF hd)).1
  have he : segment F 1 (L+1) = labels F := by
    ext x
    rw [segment,mem_filter,and_iff_left_iff_imp]
    intro h
    obtain ⟨d,hd,h⟩ := (mem_labels hp).mp h
    exact ⟨Nat.pos_of_dvd_of_pos h (hp d hd),Nat.lt_succ_of_le
      ((Nat.le_of_dvd (hp d hd) h).trans (mem_Icc.mp (hF hd)).2)⟩
  ext z
  rw [cutPoly,he,←div_expands hp A z,Complex.ofReal_re]


end
end Linnik2.Ribbon

end

/- RibbonSize -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}

def cap (L : ℕ) (C : ℝ) (Q : ℕ) := C / (Q:ℝ) * (1 + Real.log L)

theorem divCoeff_le (hF : F ⊆ Icc 1 L) (hC : 0 ≤ C)
    (hA : ∀ d ∈ F, |A d| ≤ C) (hq : 0 < Q) (hx : Q ≤ addOrderOf x) :
    ‖divCoeff F A x‖ ≤ cap L C Q := by
  let B := F.filter (fun d => addOrderOf x ∣ d)
  let t := fun d => d / addOrderOf x
  have hm : ∀ d ∈ B, t d ∈ Icc 1 L := by
    intro d hd
    obtain ⟨h,h'⟩ := mem_filter.mp hd
    obtain ⟨hp,hl⟩ := mem_Icc.mp (hF h)
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp h') (hq.trans_le hx),
      (Nat.div_le_self _ _).trans hl⟩
  have he : ∀ d ∈ B, addOrderOf x * t d = d :=
    fun d hd => Nat.mul_div_cancel' (mem_filter.mp hd).2
  have hi : Set.InjOn t ↑B := fun d hd d' hd' h => (he d hd).symm.trans
    ((congrArg (addOrderOf x * ·) h).trans (he d' hd'))
  have hh := harmonic_le_one_add_log L
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at hh
  simp only [Rat.cast_inv,Rat.cast_natCast] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ C / (Q:ℝ)))
  rw [divCoeff,←sum_filter,mul_sum]
  have hs := sum_le_sum_of_subset_of_nonneg
    (image_subset_iff.mpr hm : B.image t ⊆ Icc 1 L)
    (f:=fun d : ℕ => C / Q * ((d:ℝ)⁻¹)) (fun _ _ _ => by positivity)
  rw [sum_image hi] at hs
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans hs)
  intro d hd
  obtain ⟨h,_⟩ := mem_filter.mp hd
  have hu : 0 < t d := (mem_Icc.mp (hm d hd)).1
  have hd' : (Q:ℝ) * (t d:ℝ) ≤ d := by
    exact_mod_cast (Nat.mul_le_mul_right (t d) hx).trans_eq (he d hd)
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast,←div_eq_mul_inv,div_div]
  exact div_le_div₀ hC (hA d h) (by positivity) hd'


end
end Linnik2.Ribbon

end

/- RibbonBand -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}

theorem div_band [Nonempty I] [Nonempty J]
    (hF : F ⊆ Icc 1 L) (hC : 0 ≤ C) (hA : ∀ d ∈ F, |A d| ≤ C)
    (hq : 0 < Q) (hR : R ≤ 2*Q) (hK : cutDiv Q K)
    (hd : 0 < δ) (hδ : (H:ℝ)^2 * ((2*Q:ℕ):ℝ)^2 * δ < 1)
    (ha : ∀ i, a i ≤ D) (hb : ∀ j, b j ≤ D)
    (ht : (k+l)*D < N) (hN : N ≤ (H^2)^2)
    (hh : inside X h) (hg : inside X g)
    (hp : 0 < P) (hm : 0 < M) (hx : X + (k+l)*D + r*P ≤ M) :
    pointSum ((k+l)*D) X (steps a k) (steps b l) (cutPoly F A Q R) h g ^4 ≤
      mass X h 2 ^ 2 * mass X g 4 *
      ((cap L C Q)^4 * priceAll a b Q K H N k l δ ((1/(2*P*δ))^r)) * M := by
  have h₁ : ∀ d ∈ F, 0 < d := fun _ hd => (mem_Icc.mp (hF hd)).1
  have hs : ∀ x ∈ segment F Q R, bands Q x := by
    intro x hx
    obtain ⟨_,hl,hu⟩ := (mem_segment h₁).mp hx
    exact ⟨hl,hu.le.trans hR⟩
  exact interval_bound hq hs hK hd hδ ha hb ht hN
    (fun x hx => divCoeff_le hF hC hA hq (hs x hx).1)
    (cut_expands h₁ A Q R) hh hg hp hm hx


end
end Linnik2.Ribbon

end

/- RibbonSquare -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Mean Linnik2.Skew
open GBLin GBLin.ShiftDisp GBLin.ShiftSel Filter
variable {Y : ℤ → ℝ} {B : ℝ}

theorem square_coeff (hR : 2 ≤ R) (hr : R*R ≤ X) (hb : Budget X B)
    (hY : Controlled R Y) :
    ∃ A : ℕ → ℝ, (fun z => Y z ^ 2) = divPoly (Icc 1 (R*R)) A ∧
      ∀ d ∈ Icc 1 (R*R), |A d| ≤ B^8 := by
  have ht : R ≤ X := (Nat.le_mul_of_pos_right R (by omega : 0 < R)).trans hr
  obtain ⟨α,rfl,hα⟩ := hY.short (hb.smaller ht) hR
  refine ⟨prodCoef R R α α,?_,fun d hd =>
    prod_cost (j:=3) (k:=3) hb (Icc_subset_Icc le_rfl hr hd) hα hα⟩
  funext z
  rw [sq,←prod_series]
  rfl

theorem square_bound (hε : 0 < ε) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ X ≥ 2, ∀ {R : ℕ}, 2 ≤ R → R*R ≤ X →
      ∀ {Y : ℤ → ℝ}, Controlled R Y →
      ∃ A : ℕ → ℝ, (fun z => Y z ^ 2) = divPoly (Icc 1 (R*R)) A ∧
        ∀ d ∈ Icc 1 (R*R), |A d| ≤ c*(X:ℝ)^ε := by
  obtain ⟨D,hD,hd⟩ := budget_exists (ε/8) (by positivity)
  refine ⟨D^8,one_le_pow₀ hD,fun X hx R hR hr Y hY => ?_⟩
  have e := square_coeff hR hr (hd X hx) hY
  rw [mul_pow,←Real.rpow_mul_natCast (by positivity),
    show (ε/8:ℝ)*(↑(8:ℕ):ℝ) = ε by push_cast;ring] at e
  exact e


end
end Linnik2.Ribbon

end

/- RibbonRates -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}

lemma rho_left : Real.log (0.182:ℝ) ≤ -0.3 - 2*Real.log 2 := by
  have he := Real.log_le_log (by norm_num : (0:ℝ) < 0.182*2^2)
    (by norm_num : (0.182:ℝ)*2^2 ≤ 0.9^3)
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow,Real.log_pow] at he
  push_cast at he
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 0.9)]

lemma rho_right : Real.log (0.271:ℝ) ≤ 0.084 - 2*Real.log 2 := by
  have he := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 0.271*2^2)
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow] at he
  push_cast at he
  linarith

lemma rate_small :
    ((2497:ℝ)*(0.308^2/4) + 2*64*(Real.log 0.182 - 1)) +
      410*Real.log 2 ≤ 0 := by
  linarith only [rho_left,Real.log_two_lt_d9]

lemma rate_large :
    ((2497:ℝ)*(0.4265^2/4) + 2*128*(Real.log 0.271 - 1)) +
      686*Real.log 2 ≤ 0 := by
  linarith only [rho_right,Real.log_two_lt_d9]

lemma fluct_rate (hr : 0 < ρ) (hn : 1 ≤ n)
    (he : 2497*(θ^2/4) + 2*k*(Real.log ρ - 1) + q*Real.log 2 ≤ 0)
    (T : Finset ℂ) :
    fluct T θ ρ (2496*n) (k*n) * ((2:ℝ)^n)^q ≤ T.card := by
  have ht : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : ((2:ℝ)^n)^q = Real.exp (q*(n*Real.log 2)) := by
    rw [Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  rw [fluct,h₀,show ρ^(2*(k*n)) =
      Real.exp ((↑(2*(k*n):ℕ):ℝ)*Real.log ρ) by rw [Real.exp_nat_mul,Real.exp_log hr],
      mul_assoc,mul_assoc,←Real.exp_add,←Real.exp_add]
  apply mul_le_of_le_one_right (by positivity)
  rw [Real.exp_le_one_iff]
  push_cast
  linarith only [mul_nonpos_of_nonpos_of_nonneg he (Nat.cast_nonneg n),
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sq_nonneg θ)]


end
end Linnik2.Ribbon

end

/- RibbonScale -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}
variable {B U₀ V₀ : ℝ} {i j : ℤ}

def At (B : ℝ) (i : ℤ) (U₀ : ℝ) : Prop := 0 ≤ U₀ ∧ U₀ ≤ B^i

namespace At

lemma mono (hu : At B i U₀) (h : i ≤ j) (hb : 1 ≤ B) : At B j U₀ :=
  ⟨hu.1,hu.2.trans (zpow_le_zpow_right₀ hb h)⟩

lemma nat (hn : (n:ℝ) ≤ B^k) : At B k (n:ℝ) :=
  ⟨by positivity,by simpa only [zpow_natCast]⟩

lemma num (h : 0 ≤ U₀) (hb : U₀ ≤ B) : At B 1 U₀ := ⟨h,by rwa [zpow_one]⟩

lemma unit (B : ℝ) : At B 0 1 := ⟨zero_le_one,by rw [zpow_zero]⟩

lemma nil (i : ℤ) (hb : 0 < B) : At B i 0 := ⟨le_rfl,by positivity⟩

lemma mul (hu : At B i U₀) (hv : At B j V₀) (hb : 0 < B) :
    At B (i+j) (U₀*V₀) :=
  ⟨mul_nonneg hu.1 hv.1,by rw [zpow_add₀ hb.ne'];exact mul_le_mul hu.2 hv.2 hv.1 (by positivity)⟩

lemma pow (hu : At B i U₀) (k : ℕ) : At B (i*k) (U₀^k) :=
  ⟨pow_nonneg hu.1 _,by rw [zpow_mul,zpow_natCast];exact pow_le_pow_left₀ hu.1 hu.2 _⟩

lemma add (hu : At B i U₀) (hv : At B i V₀) (hb : 2 ≤ B) :
    At B (i+1) (U₀+V₀) := by
  have hp : 0 < B := by linarith
  refine ⟨add_nonneg hu.1 hv.1,(add_le_add hu.2 hv.2).trans ?_⟩
  rw [←mul_two,zpow_add₀ hp.ne',zpow_one]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

lemma inv_nat (h : B^k ≤ U₀) (hb : 0 < B) : At B (-↑k) U₀⁻¹ := by
  have he : 0 < U₀ := (by positivity : 0 < B^k).trans_le h
  exact ⟨by positivity,by rw [zpow_neg,zpow_natCast];exact inv_anti₀ (by positivity) h⟩

lemma neg_of_mul (h₀ : 0 ≤ U₀) (h : U₀ * B^k ≤ B) (hb : 0 < B) :
    At B (1-↑k) U₀ := by
  refine ⟨h₀,?_⟩
  rw [zpow_sub₀ hb.ne',zpow_one,zpow_natCast,le_div_iff₀ (by positivity)]
  exact h

end At


end
end Linnik2.Ribbon

end

/- RibbonDrop -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}
variable {B U₀ V₀ : ℝ} {i j : ℤ}

open Filter

def Drop (B : ℝ) (a : I → ℕ) (N k : ℕ) : Prop :=
  At B (-409) (spend N (atom (steps a k))) ∧
  At B (-685) (spend N (atom (steps a (k+k))))

theorem rate_drop (hn : 1 ≤ n) (hd : 0 < d) (hT : compass s η T)
    (hC : (T.card:ℝ) ≤ (2:ℝ)^n) (hr : 0 < ρ)
    (ht : s+θ^2/4 ≤ θ) (hk : 2*(k:ℝ) ≤ (s-η)*(ρ*2496))
    (he : 2497*(θ^2/4) + 2*k*(Real.log ρ - 1) + q*Real.log 2 ≤ 0) (N : ℕ) :
    At ((2:ℝ)^n) (1-↑q) (spend N (atom (steps (digit d (2496*n)) (k*n)))) := by
  apply At.neg_of_mul (by unfold spend;positivity) _ (by positivity)
  have hi : (↑(2*(k*n):ℕ):ℝ) ≤ (s-η)*(ρ*(↑(2496*n:ℕ):ℝ)) := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg n)]
  exact (mul_le_mul_of_nonneg_right (dyadic_spend hd (by omega) hT hr hi ht N)
    (by positivity)).trans ((fluct_rate hr hn he T).trans hC)

theorem digit_drop :
    ∀ᶠ n : ℕ in atTop, ∀ d N, 0 < d →
      Drop ((2:ℝ)^n) (digit d (2496*n)) N (64*n) := by
  obtain ⟨T,hT⟩ := compass_exists (by norm_num : (0:ℝ) ≤ 0.2842)
    (by norm_num : (0:ℝ) < 0.0001)
  obtain ⟨U,hU⟩ := compass_exists (by norm_num : (0:ℝ) ≤ 0.381)
    (by norm_num : (0:ℝ) < 0.0001)
  have hm := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_ge_atTop 1, hm.eventually (eventually_ge_atTop (T.card:ℝ)),
    hm.eventually (eventually_ge_atTop (U.card:ℝ))] with n hn ht hu
  intro d N hd
  constructor
  · exact rate_drop (k:=64) (q:=410) hn hd hT ht (by norm_num : (0:ℝ) < 0.182)
      (θ:=0.308) (by norm_num) (by norm_num) (by exact_mod_cast rate_small) N
  · rw [show 64*n+64*n=128*n by omega]
    exact rate_drop (k:=128) (q:=686) hn hd hU hu (by norm_num : (0:ℝ) < 0.271)
      (θ:=0.4265) (by norm_num) (by norm_num) (by exact_mod_cast rate_large) N


end
end Linnik2.Ribbon

end

/- RibbonBudget -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}
variable {B U₀ V₀ : ℝ} {i j : ℤ}

structure Scale (B C : ℝ) (Q K L : ℕ) : Prop where
  large : 64 ≤ B
  Csize : At B 1 C
  qpos : 0 < Q
  qlow : B^2320 ≤ (Q:ℝ)
  qtop : At B 2567 Q
  Ksize : At B 1 K
  lsize : At B 1 (1+Real.log L)
  short : At B 1 (1+Real.log (((2*Q)^2:ℕ):ℝ))
  long : At B 1 (1+Real.log ((2*(2*Q)^2:ℕ):ℝ))

namespace Scale

variable (p : Scale B C Q K L)
include p

lemma big : 2 ≤ B := le_trans (by norm_num) p.large

lemma one : 1 ≤ B := le_trans (by norm_num) p.large

lemma pos : 0 < B := lt_of_lt_of_le (by norm_num) p.large

lemma cap_charge :
    At B 8 ((cap L C Q)^2 * charge Q K) := by
  have h : (cap L C Q)^2 * charge Q K =
      4 * C^2 * (1+Real.log L)^2 * (K:ℝ)^2 * (1+Real.log (((2*Q)^2:ℕ):ℝ)) := by
    have ht : (Q:ℝ) ≠ 0 := by exact_mod_cast p.qpos.ne'
    rw [cap,charge,Nat.cast_mul (α:=ℝ) 2 Q,Nat.cast_ofNat]
    field_simp
    ring
  rw [h]
  have hc := At.num (by norm_num : (0:ℝ) ≤ 4) (le_trans (by norm_num) p.large)
  exact ((((hc.mul (p.Csize.pow 2) p.pos).mul (p.lsize.pow 2) p.pos).mul
    (p.Ksize.pow 2) p.pos).mul p.short p.pos)

lemma count (hd : At B (-9999) δ) :
    At B 271 ((⌊((((2*Q)^2:ℕ):ℝ))^2*(2*δ)⌋₊+1:ℕ):ℝ) := by
  let v := ((((2*Q)^2:ℕ):ℝ))^2*(2*δ)
  have hv : At B 270 v := by
    have he : v = 32*(Q:ℝ)^4*δ := by unfold v;push_cast;ring
    rw [he]
    have h := At.num (by norm_num : (0:ℝ) ≤ 32) (le_trans (by norm_num) p.large)
    convert (h.mul (p.qtop.pow 4) p.pos).mul hd p.pos using 1
    norm_num
  have hc : At B 270 (⌊v⌋₊:ℝ) := ⟨by positivity,(Nat.floor_le hv.1).trans hv.2⟩
  simpa only [Nat.cast_add,Nat.cast_one,show (270:ℤ)+1=271 by norm_num,v] using
    hc.add ((At.unit B).mono (by decide : (0:ℤ) ≤ 270) p.one) p.big

end Scale


end
end Linnik2.Ribbon

end

/- RibbonEntry -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}
variable {B U₀ V₀ : ℝ} {i j : ℤ}
namespace Scale
variable (p : Scale B C Q K L)
include p

lemma pay (hf : At B i ((⌊((((2*Q)^2:ℕ):ℝ))^2*(2*δ)⌋₊+1:ℕ):ℝ))
    (ht : At B j U₀) :
    At B (i+(1+8*2+j+1)) ((cap L C Q)^4 * expense Q K δ U₀) := by
  have h := At.num (by norm_num : (0:ℝ) ≤ 8) (le_trans (by norm_num) p.large)
  have he := hf.mul (((h.mul (p.cap_charge.pow 2) p.pos).mul ht p.pos).mul p.long p.pos) p.pos
  rw [expense,fee]
  refine ⟨?_,?_⟩
  · exact mul_nonneg (by positivity) (mul_nonneg hf.1
      (mul_nonneg (mul_nonneg (by positivity) ht.1) p.long.1))
  · refine le_trans (le_of_eq ?_) he.2
    ring

omit p in
lemma time_zero :
    At B 0 ((⌊((((2*Q)^2:ℕ):ℝ))^2*(2*(0:ℝ))⌋₊+1:ℕ):ℝ) := by
  simp only [mul_zero,Nat.floor_zero,zero_add,Nat.cast_one]
  exact At.unit _

lemma tab_bound (hp : At B i (spend N (atom (steps a k))))
    (hn : At B 2500 N) (hd : At B (-9999) δ) (hi : -7499 ≤ i) :
    At B (1+i+1) (tab N a k δ) := by
  have hc := At.num (by positivity : 0 ≤ Real.pi+1) (by linarith [p.large,Real.pi_lt_four] : Real.pi+1 ≤ B)
  have hs := At.num (by norm_num : (0:ℝ) ≤ 16) (le_trans (by norm_num) p.large)
  exact (hc.mul hp p.pos).add (((hs.mul hn p.pos).mul hd p.pos).mono
    (by omega) p.one) p.big

lemma pay_pair (hf : Drop B a N k)
    (hn : At B 2500 N) (hd : At B (-9999) δ) :
    At B (-388) ((cap L C Q)^4 * expense Q K δ (tab N a (k+k) δ) +
      (cap L C Q)^4 * expense Q K 0 (tab N a k 0)) := by
  have ht := p.pay (p.count hd) (p.tab_bound hf.2 hn hd (by norm_num))
  have hu := p.pay time_zero (p.tab_bound hf.1 hn (At.nil _ p.pos) (by norm_num))
  have h : At B (-389) _ := ht.mono (by norm_num) p.one
  have h' : At B (-389) _ := hu.mono (by norm_num) p.one
  convert h.add h' p.big using 1
  norm_num

end Scale


end
end Linnik2.Ribbon

end

/- RibbonResidue -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}
variable {B U₀ V₀ : ℝ} {i j : ℤ}
namespace Scale
variable (p : Scale B C Q K L)
include p

lemma small_bound (hH : At B 625 H) : At B 1878 (smallCost K H : ℝ) := by
  have hr := At.num (by norm_num : (0:ℝ) ≤ 2) p.big
  have hd := (hr.mul hH p.pos).add ((At.unit B).mono (by norm_num) p.one) p.big
  rw [smallCost]
  push_cast
  convert (p.Ksize.mul hd p.pos).mul (hH.pow 2) p.pos using 1
  norm_num

lemma low_bound (hH : At B 625 H) :
    At B (-387) ((cap L C Q)^4 * (((2*Q)^2 * smallCost K H ^2:ℕ):ℝ)) := by
  have he : (cap L C Q)^4 * (((2*Q)^2 * smallCost K H ^2:ℕ):ℝ) =
      4 * ((Q:ℝ)⁻¹)^2 * (C * (1+Real.log L))^4 * (smallCost K H:ℝ)^2 := by
    have hq : (Q:ℝ) ≠ 0 := by exact_mod_cast p.qpos.ne'
    rw [cap]
    push_cast
    field_simp
    ring
  rw [he]
  have h := At.num (by norm_num : (0:ℝ) ≤ 4) (le_trans (by norm_num) p.large)
  have hi := At.inv_nat p.qlow p.pos
  exact (((h.mul (hi.pow 2) p.pos).mul ((p.Csize.mul p.lsize p.pos).pow 4) p.pos).mul
    ((p.small_bound hH).pow 2) p.pos).mono (by norm_num) p.one

lemma high_bound (he : At B (-11000) ε) :
    At B (-386) ((cap L C Q)^4 * (((2*Q:ℕ):ℝ)^8 * ε)) := by
  have hu : (cap L C Q)^4 * (((2*Q:ℕ):ℝ)^8 * ε) =
      16^2 * (C * (1+Real.log L))^4 * (Q:ℝ)^4 * ε := by
    have hq : (Q:ℝ) ≠ 0 := by exact_mod_cast p.qpos.ne'
    rw [cap]
    push_cast
    field_simp
    ring
  rw [hu]
  have h := At.num (by norm_num : (0:ℝ) ≤ 16) (le_trans (by norm_num) p.large)
  exact ((((h.pow 2).mul ((p.Csize.mul p.lsize p.pos).pow 4) p.pos).mul
    (p.qtop.pow 4) p.pos).mul he p.pos).mono (by norm_num) p.one

end Scale


end
end Linnik2.Ribbon

end

/- RibbonLoss -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}
variable {B U₀ V₀ : ℝ} {i j : ℤ}
namespace Scale
variable (p : Scale B C Q K L)
include p

theorem drop_price (hH : At B 625 H) (hn : At B 2500 N)
    (hd : At B (-9999) δ) (he : At B (-11000) ε)
    (hf : Drop B a N k) (hg : Drop B b N k) :
    At B (-385) ((cap L C Q)^4 * priceAll a b Q K H N k k δ ε) := by
  rw [priceAll,invoice,prices,mul_add,mul_add,mul_add,mul_add,mul_add]
  have h : At B (-387) _ := ((p.pay_pair hf hn hd).add
    (p.pay_pair hg hn hd) p.big).mono (by norm_num) p.one
  have h' : At B (-386) _ := (h.add (p.low_bound hH) p.big).mono (by norm_num) p.one
  exact (h'.add (p.high_bound he) p.big).mono (by norm_num) p.one

lemma small_delta (hH : At B 625 H) (hd : At B (-9999) δ) :
    (H:ℝ)^2 * ((2*Q:ℕ):ℝ)^2 * δ < 1 := by
  have hr := At.num (by norm_num : (0:ℝ) ≤ 2) p.big
  have ht := ((hH.pow 2).mul ((hr.mul p.qtop p.pos).pow 2) p.pos).mul hd p.pos
  have hb : 1 < B := lt_of_lt_of_le (by norm_num) p.big
  rw [Nat.cast_mul,Nat.cast_ofNat]
  refine lt_of_le_of_lt ht.2 ?_
  calc
    _ < B^(0:ℤ) := (zpow_right_strictMono₀ hb) (by norm_num)
    _ = 1 := zpow_zero B

theorem saving [Nonempty I] [Nonempty J]
    (hF : F ⊆ Icc 1 L) (hA : ∀ d ∈ F, |A d| ≤ C)
    (hR : R ≤ 2*Q) (hK : cutDiv Q K)
    (hH : At B 625 H) (hn : At B 2500 N)
    (hd : 0 < δ) (hd' : At B (-9999) δ)
    (he : At B (-11000) ((1/(2*P*δ))^r))
    (hf : Drop B a N k) (hg : Drop B b N k)
    (ha : ∀ i, a i ≤ D) (hb : ∀ j, b j ≤ D)
    (ht : (k+k)*D < N) (hN : N ≤ (H^2)^2)
    (hh : inside X h) (hv : inside X g)
    (hp : 0 < P) (hm : 0 < M) (hx : X + (k+k)*D + r*P ≤ M) :
    pointSum ((k+k)*D) X (steps a k) (steps b k) (cutPoly F A Q R) h g ^4 ≤
      mass X h 2 ^ 2 * mass X g 4 * B^(-385:ℤ) * M := by
  have hw : 0 ≤ mass X g 4 := sum_nonneg fun _ _ => by positivity
  exact (div_band hF p.Csize.1 hA p.qpos hR hK hd (p.small_delta hH hd') ha hb
    ht hN hh hv hp hm hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (p.drop_price hH hn hd' he hf hg).2 (by positivity))
        (by positivity))

end Scale


end
end Linnik2.Ribbon

end

/- RibbonSpan -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}
variable {B U₀ V₀ : ℝ} {i j : ℤ}

def Window (z : ℕ) := 64 ≤ z ∧ 1+6000*Real.log z ≤ (z:ℝ)

namespace Window

variable (hz : Window z)
include hz

lemma pos : 0 < z := lt_of_lt_of_le (by decide) hz.1
lemma two : 2 ≤ z := le_trans (by decide) hz.1

lemma size (hl : 0 < L) (hL : L ≤ z^6000) :
    At (z:ℝ) 1 (1+Real.log L) := by
  have hp : (1:ℝ) ≤ L := by exact_mod_cast hl
  have he := Real.log_le_log (by positivity : (0:ℝ) < L)
    (by exact_mod_cast hL : (L:ℝ) ≤ (z:ℝ)^6000)
  rw [Real.log_pow] at he
  push_cast at he
  exact At.num (add_nonneg zero_le_one (Real.log_nonneg hp))
    ((add_le_add_right he 1).trans hz.2)

lemma span (ht : Q ≤ z^2567) : 2*(2*Q)^2 ≤ z^6000 := by
  have he : 2*Q ≤ z^2568 := by
    rw [show (2568:ℕ) = 2567+1 from rfl,pow_succ']
    exact Nat.mul_le_mul hz.two ht
  have h := Nat.mul_le_mul hz.two (Nat.pow_le_pow_left he 2)
  refine h.trans ?_
  rw [←pow_mul,←pow_succ']
  exact pow_le_pow_right₀ (show 1 ≤ z from hz.pos) (by decide)

lemma scale (hl : z^2320 ≤ Q) (ht : Q ≤ z^2567) (hL : L ≤ z^6000) (hp : 0 < L) :
    Scale z z Q z L := by
  have hu : 0 < Q := (Nat.pow_pos hz.pos).trans_le hl
  have hb := hz.span ht
  have hc := At.num (Nat.cast_nonneg z) le_rfl
  exact ⟨by exact_mod_cast hz.1,hc,hu,by exact_mod_cast hl,
    At.nat (by exact_mod_cast ht : (Q:ℝ) ≤ (z:ℝ)^2567),hc,hz.size hp hL,
    hz.size (by positivity) ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hb),
    hz.size (by positivity) hb⟩

end Window


end
end Linnik2.Ribbon

end

/- RibbonRamp -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}
variable {B U₀ V₀ : ℝ} {i j : ℤ}

open Filter
lemma power_quad (n : ℕ) (hn : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n h ih => rw [pow_succ 2 n];nlinarith

lemma tall : ∀ᶠ n : ℕ in atTop, Window (2^n) ∧ 128*n < 2^n := by
  filter_upwards [eventually_ge_atTop 6001] with n hn
  have hu := power_quad n (by omega)
  have h : 1+6000*n ≤ 2^n := le_trans (by nlinarith : 1+6000*n ≤ n^2) hu
  refine ⟨⟨by omega,?_⟩,by omega⟩
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  refine le_trans ?_ (by exact_mod_cast h : 1 + 6000*(n:ℝ) ≤ (2:ℝ)^n)
  have hh : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (Nat.cast_nonneg n) hh) (by norm_num))

lemma base_space (hz : Window z) (hx : z^10000 ≤ X) :
    At (z:ℝ) (-11000) ((1/(2*X*((z:ℝ)^9999)⁻¹))^11000) := by
  have hp : 0 < (z:ℝ) := by exact_mod_cast hz.pos
  have ht : (z:ℝ)^1 ≤ 2*X*((z:ℝ)^9999)⁻¹ := by
    rw [←div_eq_mul_inv,le_div_iff₀ (by positivity),←pow_add]
    have he := Nat.cast_le (α:=ℝ) |>.mpr hx
    rw [Nat.cast_pow] at he
    exact le_trans he
      (le_mul_of_one_le_left (Nat.cast_nonneg X) (by norm_num))
  rw [one_div]
  exact ((At.inv_nat ht hp).pow 11000).mono (by norm_num)
    (by exact_mod_cast hz.pos : (1:ℝ) ≤ z)

lemma ramp (hd : d ≤ 2^n) (i : Fin (2496*n)) :
    digit d (2496*n) i ≤ (2^n)^2497 := by
  have hu : 2^i.val ≤ (2:ℕ)^(2496*n) :=
    pow_le_pow_right₀ (by decide) i.isLt.le
  exact (Nat.mul_le_mul hd hu).trans_eq (by rw [←pow_add,←pow_mul];congr 1;omega)

lemma ramp_size (hz : Window z) (hn : 128*n < z) :
    (64*n+64*n)*z^2497 < z^2500 := by
  have h₁ : 64*n+64*n < z := by omega
  refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h₁ (pow_pos hz.pos 2497)) ?_
  rw [←pow_succ']
  exact pow_le_pow_right₀ (show 1 ≤ z from hz.pos) (by decide)


end
end Linnik2.Ribbon

end

/- RibbonSlice -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}
variable {B U₀ V₀ : ℝ} {i j : ℤ}

open Filter

lemma same_base (k : ℕ) (z : ℕ) : At (z:ℝ) k ((z^k:ℕ):ℝ) := by
  apply At.nat
  rw [Nat.cast_pow]

def dyad (n d : ℕ) := steps (digit d (2496*n)) (64*n)
def reach (n : ℕ) := (64*n+64*n)*(2^n)^2497
def bigSum (n d q X : ℕ) := pointSum (reach n) X (dyad n d) (dyad n q)

lemma slice_save (hz : Window z) (hx : z^10000 ≤ X)
    (hF : F ⊆ Icc 1 L) (hL : 0 < L) (hU : L ≤ z^6000) (hA : ∀ d ∈ F, |A d| ≤ z)
    (hl : z^2320 ≤ Q) (hu : Q ≤ z^2567) (ht : R ≤ 2*Q) (hK : cutDiv Q z)
    [Nonempty I] [Nonempty J]
    (hf : Drop z a (z^2500) k) (hg : Drop z b (z^2500) k)
    (ha : ∀ i, a i ≤ D) (hb : ∀ j, b j ≤ D) (hD : (k+k)*D < z^2500)
    (hh : inside X h) (hv : inside X g) :
    pointSum ((k+k)*D) X (steps a k) (steps b k) (cutPoly F A Q R) h g ^4 ≤
      mass X h 2 ^ 2 * mass X g 4 * (z:ℝ)^(-385:ℤ) * (↑(11002*X:ℕ):ℝ) := by
  have hb₀ : 1 ≤ z := hz.pos
  have hz' : 0 < (z:ℝ) := by exact_mod_cast hz.pos
  have hx' : 0 < X := (pow_pos hz.pos 10000).trans_le hx
  have hu' : (k+k)*D < X :=
    hD.trans_le ((pow_le_pow_right₀ hb₀ (by decide : (2500:ℕ) ≤ 10000)).trans hx)
  have hd : At (z:ℝ) (-9999) (((z:ℝ)^9999)⁻¹) :=
    (At.inv_nat (le_refl ((z:ℝ)^9999)) hz').mono (by norm_num) (by exact_mod_cast hb₀)
  exact (hz.scale hl hu hU hL).saving hF hA ht hK (same_base 625 z) (same_base 2500 z)
    (by positivity) hd (base_space hz hx) hf hg ha hb hD
    (by rw [←pow_mul,←pow_mul]) hh hv hx' (by positivity) (by omega)


end
end Linnik2.Ribbon

end

/- RibbonStock -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Mean Linnik2.Skew
open GBLin GBLin.ShiftDisp GBLin.ShiftSel Filter
variable {Y : ℤ → ℝ} {B : ℝ}
variable {u₀ : ℝ}

lemma short_factor (hz : 0 < z) :
    (((z^6000:ℕ):ℝ)^(1/96000:ℝ))^16 = (z:ℝ) := by
  rw [Nat.cast_pow,←Real.rpow_natCast_mul (by positivity),←Real.rpow_mul_natCast (by positivity),
    show (↑(6000:ℕ):ℝ)*(1/96000)*(↑(16:ℕ):ℝ) = 1 by push_cast;ring,Real.rpow_one]

theorem stock :
    ∀ᶠ n : ℕ in atTop, ∃ B : ℝ, Budget ((2^n)^6000) B ∧ B^8 ≤ (2:ℝ)^n := by
  obtain ⟨D,hD,hd⟩ := budget_exists (1/96000) (by positivity)
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  filter_upwards [ht.eventually (eventually_ge_atTop (D^16)),tall] with n hn hh
  have hp := hh.1.pos
  have hv : 2 ≤ ((2^n:ℕ)^6000) :=
    hh.1.two.trans (le_self_pow₀ (show 1 ≤ (2:ℕ)^n from hp) (by decide))
  refine ⟨_,hd _ hv,?_⟩
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  rw [←pow_mul,mul_pow,show (8:ℕ)*2=16 from rfl,short_factor hp,Nat.cast_pow,Nat.cast_ofNat,sq]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

lemma cut_stock (hz : Window z) (hB : Budget (z^6000) B) (hu : B^8 ≤ (z:ℝ))
    (ht : Q ≤ z^2567) : cutDiv Q z := by
  intro d hd
  by_cases hp : 0 < d
  · have he : d ∈ Icc 1 (z^6000) :=
      mem_Icc.mpr ⟨hp,hd.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
        (hz.span ht))⟩
    exact Nat.cast_le (α:=ℝ) |>.mp ((hB.short he).trans
      ((le_self_pow₀ hB.one (by decide : 8 ≠ 0)).trans hu))
  · simp [show d=0 by omega]


end
end Linnik2.Ribbon

end

/- RibbonChain -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}
variable {B U₀ V₀ : ℝ} {i j : ℤ}

lemma abs_four (hw : 0 ≤ U₀) (hu : V₀ ^ 4 ≤ U₀) : |V₀| ≤ √(√U₀) := by
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity)
    (by decide : (4:ℕ) ≠ 0)).mp
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul,pow_mul,sq_abs,Real.sq_sqrt (by positivity),
    Real.sq_sqrt hw]
  exact hu.trans' (by rw [←pow_mul])

lemma segments (hf : ℕ → ℕ → ℝ)
    (he : ∀ i j k : ℕ, i ≤ j → j ≤ k → hf i k = hf i j + hf j k)
    (hw : 0 ≤ U₀) (hs : ∀ i j : ℕ, Q ≤ i → i < R → j ≤ 2*i → hf i j ^4 ≤ U₀)
    (hl : Q ≤ R) (hu : R ≤ 2^n * Q) :
    |hf Q R| ≤ n*√(√U₀) := by
  induction n generalizing Q with
  | zero =>
    have h : R = Q := le_antisymm (by simpa using hu) hl
    subst R
    have heq := he Q Q Q le_rfl le_rfl
    simpa using (show |hf Q Q| ≤ 0 by rw [show hf Q Q=0 by linarith,abs_zero])
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    by_cases h : 2*Q < R
    · have hu' : R ≤ 2^n*(2*Q) := by rwa [pow_succ,mul_assoc] at hu
      rw [he Q (2*Q) R (by omega) h.le,add_comm ((n:ℝ) * _)]
      exact (abs_add_le _ _).trans (add_le_add (abs_four hw (hs Q _ le_rfl
        (by omega) le_rfl)) (ih (fun i j hi => hs i j (by omega)) h.le hu'))
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      by_cases hq : Q < R
      · exact abs_four hw (hs _ _ le_rfl hq (by omega))
      · have h : R = Q := by omega
        subst R
        have heq := he Q Q Q le_rfl le_rfl
        rw [show hf Q Q=0 by linarith,abs_zero]
        positivity

lemma point_join (a : I → ℕ) (b : J → ℕ)
    (h₀ : Q ≤ H) (h₁ : H ≤ R) :
    pointSum D X a b (cutPoly F A Q R) h g =
      pointSum D X a b (cutPoly F A Q H) h g +
      pointSum D X a b (cutPoly F A H R) h g := by
  simp only [pointSum,cut_join h₀ h₁,add_mul,sum_add_distrib]


end
end Linnik2.Ribbon

end

/- RibbonSweep -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}
variable {B U₀ V₀ : ℝ} {i j : ℤ}

lemma band_sweep (hf : ℕ → ℕ → ℝ)
    (he : ∀ i j k : ℕ, i ≤ j → j ≤ k → hf i k = hf i j + hf j k)
    (hz : z = 2^n) (hn : 256 ≤ n)
    (hw : 0 ≤ U₀) (hp : 0 ≤ V₀)
    (hs : ∀ i j : ℕ, z^2320 ≤ i → i < R → j ≤ 2*i →
      hf i j ^4 ≤ U₀*(z:ℝ)^(-385:ℤ)*V₀)
    (hl : z^2320 ≤ R) (hu : R ≤ z^2567) :
    hf (z^2320) R ^4 ≤ U₀*(z:ℝ)^(-381:ℤ)*V₀ := by
  have hc : 0 < z := by rw [hz];positivity
  have hz' : 0 < (z:ℝ) := by positivity
  have hi : 256*n ≤ z := by
    rw [hz]
    exact le_trans (by nlinarith : 256*n ≤ n^2) (power_quad _ (by omega))
  have hr : R ≤ 2^(256*n)*z^2320 := by
    rw [mul_comm 256 n,pow_mul,←hz,←pow_add]
    exact hu.trans (pow_le_pow_right₀ (show 1 ≤ z from hc) (by decide))
  have ht : 0 ≤ U₀*(z:ℝ)^(-385:ℤ)*V₀ := by positivity
  have hv := (segments hf he ht hs hl hr).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (by positivity))
  refine le_trans (le_of_eq (Even.pow_abs (show Even 4 by decide) _).symm) ?_
  refine (pow_le_pow_left₀ (abs_nonneg _) hv 4).trans_eq ?_
  rw [mul_pow,show (4:ℕ) = 2*2 from rfl,pow_mul (√(√_)),Real.sq_sqrt (by positivity),
    Real.sq_sqrt ht]
  rw [show (-381:ℤ) = (↑(2*2:ℕ):ℤ) + (-385) by norm_num,zpow_add₀ hz'.ne',zpow_natCast]
  ring


end
end Linnik2.Ribbon

end

/- RibbonUpper -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Mean Linnik2.Skew
open GBLin GBLin.ShiftDisp GBLin.ShiftSel Filter
variable {Y : ℤ → ℝ} {B : ℝ}
variable {u₀ : ℝ}
def savingBound (z X : ℕ) (h g : ℤ → ℝ) : ℝ :=
  mass X h 2 ^ 2 * mass X g 4 * (z:ℝ)^(-381:ℤ) * (↑(11002*X:ℕ):ℝ)

def QuietUpper (n X : ℕ) (e : ℤ → ℝ) : Prop :=
  ∀ d q, 0 < d → d ≤ 2^n → 0 < q → q ≤ 2^n →
    ∀ h g, inside X h → inside X g →
    bigSum n d q X e h g ^4 ≤ savingBound (2^n) X h g

theorem upper :
    ∀ᶠ n : ℕ in atTop, ∀ X ≥ (2^n)^10000, ∀ R : ℕ, (2^n)^2320 ≤ R → R ≤ (2^n)^2567 →
      ∀ L : ℕ, 0 < L → L ≤ (2^n)^6000 → ∀ {F : Finset ℕ}, F ⊆ Icc 1 L →
        ∀ {A : ℕ → ℝ}, (∀ d ∈ F, |A d| ≤ (2:ℝ)^n) →
        QuietUpper n X (cutPoly F A ((2^n)^2320) R) := by
  filter_upwards [tall,stock,digit_drop,eventually_ge_atTop 256] with n ht hs hd hn
  intro X hx R hr hR L hl hL F hF A hA d q h₁ h₂ h₃ h₄ h g hh hg
  obtain ⟨B,hb,hB⟩ := hs
  have hp : 0 < 2496*n := by omega
  have : Nonempty (Fin (2496*n)) := ⟨⟨0,hp⟩⟩
  have hw : 0 ≤ mass X g 4 := sum_nonneg fun _ _ => by positivity
  have hz : ((2^n:ℕ):ℝ) = (2:ℝ)^n := by push_cast;rfl
  rw [←hz] at hB
  simp_rw [←hz] at hA
  unfold savingBound
  refine band_sweep (fun i j => bigSum n d q X (cutPoly F A i j) h g)
    (fun _ _ _ h₀ h₁ => point_join _ _ h₀ h₁) rfl hn (by positivity)
    (by positivity) (fun i j hi hj hij => ?_) hr hR
  have hu := hj.le.trans hR
  have hd' := hd d ((2^n)^2500) h₁
  have hq' := hd q ((2^n)^2500) h₃
  rw [←hz] at hd' hq'
  exact slice_save ht.1 hx hF hl hL hA hi hu hij (cut_stock ht.1 hb hB hu)
    hd' hq' (ramp h₂) (ramp h₄) (ramp_size ht.1 ht.2) hh hg


end
end Linnik2.Ribbon

end

/- RibbonFront -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Mean Linnik2.Skew
open GBLin GBLin.ShiftDisp GBLin.ShiftSel Filter
variable {Y : ℤ → ℝ} {B : ℝ}
variable {u₀ : ℝ}

def residual (Y : ℤ → ℝ) (F : Finset ℕ) (A : ℕ → ℝ) (z : ℕ) :=
  fun t => Y t ^2 - cutPoly F A 1 (z^2320) t

lemma residual_eq (hF : F ⊆ Icc 1 L) (hY : (fun z => Y z ^ 2) = divPoly F A)
    (hz : 0 < z) (ht : z^2320 ≤ L+1) :
    residual Y F A z = cutPoly F A (z^2320) (L+1) := by
  funext t
  have he := congrFun hY t
  change Y t^2 = divPoly F A t at he
  rw [residual,he,←cut_all hF,cut_join (show 1 ≤ z^2320 from pow_pos hz 2320) ht, add_sub_cancel_left]

theorem square_tail :
    ∀ᶠ n : ℕ in atTop, ∀ X ≥ (2^n)^10000, ∀ R : ℕ, 2 ≤ R →
      (2^n)^2320 ≤ R*R+1 → R*R+1 ≤ (2^n)^2567 →
      ∀ Y : ℤ → ℝ, Controlled R Y →
        ∃ A : ℕ → ℝ, (fun t => Y t ^ 2) = divPoly (Icc 1 (R*R)) A ∧
          (∀ d ∈ Icc 1 (R*R), |A d| ≤ (2:ℝ)^n) ∧
          QuietUpper n X (residual Y (Icc 1 (R*R)) A (2^n)) := by
  filter_upwards [upper,tall,stock] with n hu ht hs
  intro X hx R hr hl hR Y hY
  have h₁ : R*R ≤ ((2:ℕ)^n)^6000 := by
    have hu := pow_le_pow_right₀ (show 1 ≤ (2:ℕ)^n from ht.1.pos)
      (by decide : (2567:ℕ) ≤ 6000)
    exact le_trans (le_trans (Nat.le_succ _) hR) hu
  obtain ⟨B,hb,hB⟩ := hs
  obtain ⟨A,hA,hA'⟩ := square_coeff hr h₁ hb hY
  have h : ∀ d ∈ Icc 1 (R*R), |A d| ≤ (2:ℝ)^n := fun _ hd => (hA' _ hd).trans hB
  refine ⟨A,hA,h,?_⟩
  rw [residual_eq (Subset.refl _) hA ht.1.pos hl]
  exact hu X hx _ hl hR _ (by positivity) h₁ (Subset.refl _) h


end
end Linnik2.Ribbon

end

/- RibbonError -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Mean Linnik2.Skew
open GBLin GBLin.ShiftDisp GBLin.ShiftSel Filter
variable {Y : ℤ → ℝ} {B : ℝ}
variable {u₀ : ℝ}

lemma scale_mass {U₀ : ℝ} (hz : 11002 ≤ z) (X : ℕ)
    (hsize : U₀ ≤ (X:ℝ)^3 * (z:ℝ)^376) :
    U₀ * (z:ℝ)^(-381:ℤ) * (↑(11002*X:ℕ):ℝ) ≤ ((X:ℝ)/z)^4 := by
  have hp : 0 < (z:ℝ) := by exact_mod_cast (by omega : 0 < z)
  have he : (z:ℝ)^(-381:ℤ) = ((z:ℝ)^381)⁻¹ := by
    rw [show (-381:ℤ) = -↑(381:ℕ) by norm_num,zpow_neg,zpow_natCast]
  rw [he,Nat.cast_mul,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsize (by positivity)) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (show (11002:ℝ) ≤ z by exact_mod_cast hz) (Nat.cast_nonneg X)) (by positivity)).trans_eq ?_
  rw [show (381:ℕ) = 376+(1+4) from rfl,pow_add,pow_add,pow_one]
  field_simp

theorem QuietUpper.small (he : QuietUpper n X e) (hz : 11002 ≤ (2:ℕ)^n)
    (hd : 0 < d) (hd' : d ≤ 2^n) (hq : 0 < q) (hq' : q ≤ 2^n)
    (hh : inside X h) (hg : inside X g)
    (hs : mass X h 2 ^ 2 * mass X g 4 ≤ (X:ℝ)^3*((2:ℝ)^n)^376) :
    |bigSum n d q X e h g| ≤ (X:ℝ)/(2:ℝ)^n := by
  have he' : ((2^n:ℕ):ℝ) = (2:ℝ)^n := by push_cast;rfl
  rw [←he'] at hs ⊢
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  rw [Even.pow_abs (by decide : Even 4)]
  exact (he d q hd hd' hq hq' h g hh hg).trans (scale_mass hz X hs)


end
end Linnik2.Ribbon

end

/- RibbonBridge -/
section
namespace Linnik2.Ribbon
open Finset
open scoped BigOperators
noncomputable section

variable {Q D H K W R q r d z m n N : ℕ} {x y : Tor}
variable {S U : Finset Tor} {w v r₀ : Tor → ℝ} {δ C : ℝ}

open scoped Classical

open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ} {k l : ℕ}
variable {Z : Type*} [Fintype Z] {κ : Z → ℤ} {e h g : ℤ → ℝ} {c : Tor → ℂ} {ε : ℝ}
variable {M P X : ℕ} {t : ℤ} {V : Finset ℤ}
variable {s θ η : ℝ} {u v w₀ α β : ℂ} {L : ℕ}
variable {ρ : ℝ} {T : Finset ℂ}

variable {A : ℕ → ℝ} {F : Finset ℕ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Mean Linnik2.Skew
open GBLin GBLin.ShiftDisp GBLin.ShiftSel Filter
variable {Y : ℤ → ℝ} {B : ℝ}
variable {u₀ : ℝ}

/-- For a Ramanujan polynomial with coefficients bounded by one, the square
can be truncated to reduced denominators below the CRT cutoff against the
specified long averages. The bounds are uniform in the chosen polynomial. -/
theorem truncate_square :
    ∀ᶠ n : ℕ in atTop, ∀ X ≥ (2^n)^10000, ∀ R : ℕ, 2 ≤ R →
      (2^n)^2320 ≤ R*R+1 → R*R+1 ≤ (2^n)^2567 →
      ∀ Y : ℤ → ℝ, Controlled R Y →
        ∃ A : ℕ → ℝ, (fun t => Y t ^ 2) = divPoly (Icc 1 (R*R)) A ∧
          (∀ d ∈ Icc 1 (R*R), |A d| ≤ (2:ℝ)^n) ∧
          ∀ d q, 0 < d → d ≤ 2^n → 0 < q → q ≤ 2^n →
          ∀ h g, inside X h → inside X g →
          mass X h 2 ^ 2 * mass X g 4 ≤ (X:ℝ)^3*((2:ℝ)^n)^376 →
          |bigSum n d q X (residual Y (Icc 1 (R*R)) A (2^n)) h g| ≤ (X:ℝ)/(2:ℝ)^n := by
  filter_upwards [square_tail,tall,eventually_ge_atTop 11002] with n hh ht hn
  intro X hx R hr hl hR Y hY
  obtain ⟨A,hA,hB,h⟩ := hh X hx R hr hl hR Y hY
  exact ⟨A,hA,hB,fun _ _ hd hd' hq hq' _ _ hi hi' hs =>
    h.small (by omega) hd hd' hq hq' hi hi' hs⟩


end
end Linnik2.Ribbon

end

/- HarpBands -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}

def carrier (T : Set Tor) := Submodule.span ℂ (tone '' T)

def lift (f : ℤ → ℝ) (z : ℤ) := (f z:ℂ)

def mon (x : Tor) : Multiplicative ℤ →* ℂ where
  toFun z := tone x z.toAdd
  map_one' := by simp [tone]
  map_mul' _ _ := tone_sum _ _ _

lemma mon_inj : Function.Injective mon := by
  intro x y he
  have h := DFunLike.congr_fun he (Multiplicative.ofAdd (1:ℤ))
  change tone x 1 = tone y 1 at h
  apply AddCircle.injective_toCircle one_ne_zero
  exact Subtype.ext (by simpa only [tone,fourier_one] using h)

lemma tones_independent : LinearIndependent ℂ tone := by
  exact (linearIndependent_monoidHom (Multiplicative ℤ) ℂ).comp mon mon_inj

lemma in_carrier (hx : x ∈ T) : tone x ∈ carrier T :=
  Submodule.subset_span ⟨x,hx,rfl⟩

lemma unique (h : u ∈ carrier T) (h' : v ∈ carrier T)
    (hu : w-u ∈ carrier (Tᶜ)) (hv : w-v ∈ carrier (Tᶜ)) : u = v := by
  have hd : Disjoint (carrier T) (carrier (Tᶜ)) :=
    tones_independent.disjoint_span_image disjoint_compl_right
  have he := (carrier (Tᶜ)).sub_mem hv hu
  rw [sub_sub_sub_cancel_left] at he
  exact sub_eq_zero.mp (Submodule.disjoint_def.mp hd _ ((carrier T).sub_mem h h') he)

lemma lift_inj : Function.Injective lift := by
  intro f g h
  funext z
  exact Complex.ofReal_injective (congrFun h z)


end
end Linnik2.Harp

end

/- HarpOrder -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}

def Pure (k : ℕ) (u : ℤ → ℂ) := u ∈ carrier {x | addOrderOf x = k}

lemma Pure.sub (h : Pure k u) (he : ∀ x : Tor, addOrderOf x = k → x ∈ T) :
    u ∈ carrier T :=
  (Submodule.span_mono (Set.image_mono (show {x : Tor | addOrderOf x = k} ⊆ T
    from fun x => he x))) h

lemma pure_base : Pure 1 (1 : ℤ → ℂ) := by
  have h : (1:ℤ → ℂ) = tone 0 := by ext z; simp [tone]
  rw [h]
  exact in_carrier (T:={x : Tor | addOrderOf x = 1}) (by simp)

lemma pure_tone (hc : k.Coprime (addOrderOf y)) (h : Pure k u) :
    Pure (k*addOrderOf y) (u*tone y) := by
  unfold Pure carrier at h ⊢
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x,hx,rfl⟩ := hv
    change addOrderOf x = k at hx
    subst k
    rw [show tone x * tone y = tone (x+y) by ext z; exact (tone_add x y z).symm]
    exact Submodule.subset_span ⟨x+y,
      (AddCommute.all x y).addOrderOf_add_eq_mul_addOrderOf_of_coprime hc,rfl⟩
  | zero => rw [zero_mul];exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [add_mul];exact Submodule.add_mem _ h₁ h₂
  | smul _ _ _ h => rw [smul_mul_assoc];exact Submodule.smul_mem _ _ h

lemma Pure.mul (h : Pure k u) (h' : Pure n v) (hc : k.Coprime n) :
    Pure (k*n) (u*v) := by
  unfold Pure carrier at h' ⊢
  induction h' using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨y,hy,rfl⟩ := hv
    change addOrderOf y = n at hy
    subst n
    exact pure_tone hc h
  | zero => rw [mul_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [mul_add];exact Submodule.add_mem _ h₁ h₂
  | smul _ _ _ h => rw [mul_smul_comm];exact Submodule.smul_mem _ _ h


end
end Linnik2.Harp

end

/- HarpAtom -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}

lemma prime_cut (hp : p.Prime) (z : ℤ) :
    Ram.c p z = (if (p:ℤ) ∣ z then -1 else 1/((p:ℝ)-1)) := by
  simp only [Ram.c_val hp,ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma prime_freq (hp : p.Prime) :
    lift (Ram.c p) =
      (-1/((p:ℂ)-1)) • (∑ x ∈ (nodes p).erase 0, tone x) := by
  have hz : (0:Tor) ∈ nodes p := (mem_nodes hp.pos).mpr (by simp)
  have he : (p:ℂ)-1 ≠ 0 := sub_ne_zero.mpr
    (by exact_mod_cast hp.ne_one : (p:ℂ) ≠ 1)
  funext z
  have hs := sum_erase_add (nodes p) (fun x => tone x z) hz
  rw [nodes_sum hp.pos,show tone 0 z = 1 by simp [tone] ] at hs
  simp only [lift,prime_cut hp,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,eq_sub_of_add_eq hs]
  split_ifs
  · push_cast
    rw [div_mul_cancel₀ _ he]
  · push_cast
    ring

theorem pure_prime (hp : p.Prime) : Pure p (lift (Ram.c p)) := by
  rw [prime_freq hp]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x hx => ?_)
  obtain ⟨hx,h⟩ := mem_erase.mp hx
  have he := (Nat.dvd_prime hp).mp ((mem_nodes hp.pos).mp h)
  have hq : addOrderOf x ≠ 1 := fun he => hx (by
    have hw := addOrderOf_nsmul_eq_zero x
    rwa [he,one_smul] at hw)
  exact Submodule.subset_span ⟨x,he.resolve_left hq,rfl⟩

theorem pure_chi (hP : Ram.Good P) : Pure (Ram.mass P) (lift (Ram.chi P)) := by
  induction P using Finset.induction_on with
  | empty => rw [show lift (Ram.chi ∅) = 1 by funext z; simp [lift,Ram.chi],Ram.mass,prod_empty]
             exact pure_base
  | @insert p P hp ih =>
    have h := hP.sub (subset_insert p P)
    have hq := hP p (mem_insert_self _ _)
    rw [Ram.mass,prod_insert hp]
    have he : lift (Ram.chi (insert p P)) = lift (Ram.c p) * lift (Ram.chi P) := by
      funext z
      simp only [lift,Pi.mul_apply,Ram.chi,prod_insert hp,Complex.ofReal_mul]
    rw [he]
    exact (pure_prime hq).mul (ih h) (h.coprime hp hq)


end
end Linnik2.Harp

end

/- HarpSelect -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}
variable {α β γ : Finset ℕ → ℝ} {t s : ℝ}

def ensemble (P : Finset ℕ) (α : Finset ℕ → ℝ) (z : ℤ) :=
  ∑ A ∈ P.powerset, α A * Ram.chi A z

def select (Q : ℕ) (α : Finset ℕ → ℝ) (A : Finset ℕ) :=
  if Ram.mass A < Q then α A else 0

lemma spectrum (hp : Ram.Good P) (h : ∀ A ⊆ P, α A ≠ 0 →
    ∀ x : Tor, addOrderOf x = Ram.mass A → x ∈ T) :
    lift (ensemble P α) ∈ carrier T := by
  have he : lift (ensemble P α) =
      ∑ A ∈ P.powerset, (α A:ℂ) • lift (Ram.chi A) := by
    funext z
    simp only [lift,ensemble,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul]
  rw [he]
  refine Submodule.sum_mem _ fun A hA => ?_
  have hv := mem_powerset.mp hA
  by_cases ha : α A = 0
  · simp only [ha,Complex.ofReal_zero,zero_smul]
    exact Submodule.zero_mem _
  exact Submodule.smul_mem _ _ ((pure_chi (hp.sub hv)).sub (h A hv ha))

lemma below (hp : Ram.Good P) (Q : ℕ) (α : Finset ℕ → ℝ) :
    lift (ensemble P (select Q α)) ∈ carrier {x | addOrderOf x < Q} := by
  refine spectrum hp fun A _ h x hx => ?_
  have hl : Ram.mass A < Q := by by_contra hn; simp [select,hn] at h
  exact hx.trans_lt hl

lemma above (hp : Ram.Good P) (Q : ℕ) (α : Finset ℕ → ℝ) :
    lift (ensemble P α) - lift (ensemble P (select Q α)) ∈
      carrier {x | addOrderOf x < Q}ᶜ := by
  have he : lift (ensemble P α) - lift (ensemble P (select Q α)) =
      lift (ensemble P (α - select Q α)) := by
    funext z
    simp only [lift,Pi.sub_apply,ensemble,sub_mul,sum_sub_distrib,Complex.ofReal_sub]
  rw [he]
  refine spectrum hp fun A _ h x hx => ?_
  have hl : ¬ Ram.mass A < Q := by intro hn; simp [select,hn] at h
  exact fun hh => hl (hx ▸ (show addOrderOf x < Q from hh))


end
end Linnik2.Harp

end

/- HarpMatch -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}
variable {α β γ : Finset ℕ → ℝ} {t s : ℝ}

lemma segment_mem (h : ∀ d ∈ A, 0 < d)
    (hh : ∀ x : Tor, S ≤ addOrderOf x → addOrderOf x < R → x ∈ T) :
    lift (cutPoly A a S R) ∈ carrier T := by
  have he : lift (cutPoly A a S R) =
      ∑ x ∈ segment A S R, divCoeff A a x • tone x := by
    funext z
    rw [lift,cut_expands h]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [he]
  refine Submodule.sum_mem _ fun x hx => ?_
  obtain ⟨_,hl,hu⟩ := (mem_segment h).mp hx
  exact Submodule.smul_mem _ _ (in_carrier (hh x hl hu))

theorem cut_eq (hP : Ram.Good P) (hA : A ⊆ Icc 1 n)
    (h₁ : 1 ≤ Q) (h₂ : Q ≤ n+1)
    (he : divPoly A a = ensemble P α) :
    cutPoly A a 1 Q = ensemble P (select Q α) := by
  have hp : ∀ d ∈ A, 0 < d := fun _ hd => (mem_Icc.mp (hA hd)).1
  have h : lift (cutPoly A a 1 Q) ∈ carrier {x | addOrderOf x < Q} :=
    segment_mem hp (fun _ _ hu => hu)
  apply lift_inj
  apply unique h (below hP Q α) _ (above hP Q α)
  have hf : lift (ensemble P α) - lift (cutPoly A a 1 Q) =
      lift (cutPoly A a Q (n+1)) := by
    funext z
    rw [←he,←cut_all hA,Pi.sub_apply,lift,lift,lift,cut_join h₁ h₂,
      Complex.ofReal_add,add_sub_cancel_left]
  rw [hf]
  exact segment_mem hp (fun _ hl _ => hl.not_gt)


end
end Linnik2.Harp

end

/- HarpCut -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}
variable {α β γ : Finset ℕ → ℝ} {t s : ℝ}
variable {ω α₀ β₀ α₁ β₁ γ₀ γ₁ γ₂ γ₃ : Finset ℕ → ℝ} {z : ℤ}

def take (p : ℕ) (α : Finset ℕ → ℝ) (A : Finset ℕ) := α (insert p A)

def gram (P : Finset ℕ) (α β : Finset ℕ → ℝ) :=
  ∑ A ∈ P.powerset, α A * β A * Ram.wt 0 A

def fall (p : ℕ) := 1/((p:ℝ)-1)

lemma fall_size (hp : p.Prime) : 0 ≤ fall p ∧ fall p ≤ 1 := by
  have hl : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  exact ⟨div_nonneg zero_le_one (by linarith),div_le_one_of_le₀ (by linarith) (by linarith)⟩

lemma sq_c (hp : p.Prime) (z : ℤ) :
    Ram.c p z ^2 = fall p + (fall p - 1) * Ram.c p z := by
  rw [prime_cut hp,fall]
  split <;> ring

lemma split_ensemble (hp : p ∉ P) (α : Finset ℕ → ℝ) (z : ℤ) :
    ensemble (insert p P) α z =
      ensemble P α z + Ram.c p z * ensemble P (take p α) z := by
  rw [ensemble,sum_powerset_insert hp,ensemble,ensemble,mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun A hA => ?_)
  have h : p ∉ A := fun h => hp (mem_powerset.mp hA h)
  rw [take,Ram.chi,Ram.chi,prod_insert h,mul_left_comm]

lemma split_gram (hp : p ∉ P) (α β : Finset ℕ → ℝ) :
    gram (insert p P) α β =
      gram P α β + fall p * gram P (take p α) (take p β) := by
  rw [gram,sum_powerset_insert hp,gram,gram,mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun A hA => ?_)
  have h : p ∉ A := fun h => hp (mem_powerset.mp hA h)
  rw [take,take,Ram.wt,Ram.wt,prod_insert h,mul_left_comm]
  simp only [Ram.factor,dvd_zero,ite_true,fall]

lemma gram_nn (hP : Ram.Good P) (α : Finset ℕ → ℝ) : 0 ≤ gram P α α := by
  refine sum_nonneg fun A hA => mul_nonneg (mul_self_nonneg _) (prod_nonneg fun p hp => ?_)
  simpa only [Ram.factor,dvd_zero,ite_true,fall] using
    (fall_size (hP p (mem_powerset.mp hA hp))).1


end
end Linnik2.Harp

end

/- HarpCombine -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}
variable {α β γ : Finset ℕ → ℝ} {t s : ℝ}
variable {ω α₀ β₀ α₁ β₁ γ₀ γ₁ γ₂ γ₃ : Finset ℕ → ℝ} {z : ℤ}

def weave (p : ℕ) (γ₀ γ₁ γ₂ γ₃ : Finset ℕ → ℝ) (A : Finset ℕ) :=
  if p ∈ A then γ₁ (A.erase p) + γ₂ (A.erase p) + (fall p-1)*γ₃ (A.erase p)
  else γ₀ A + fall p*γ₃ A

lemma ensemble_congr (h : ∀ A ⊆ P, α A = β A) :
    ensemble P α = ensemble P β := by
  funext z
  exact sum_congr rfl fun A hA => by rw [h A (mem_powerset.mp hA)]

lemma weave_0 (hp : p ∉ P) (z : ℤ) :
    ensemble P (weave p γ₀ γ₁ γ₂ γ₃) z =
      ensemble P γ₀ z + fall p * ensemble P γ₃ z := by
  simp only [ensemble,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun A hA => ?_
  rw [weave,ite_eq_right (fun ha => hp (mem_powerset.mp hA ha)),add_mul,mul_assoc]

lemma weave_1 (hp : p ∉ P) (z : ℤ) :
    ensemble P (take p (weave p γ₀ γ₁ γ₂ γ₃)) z =
      ensemble P γ₁ z + ensemble P γ₂ z + (fall p-1) * ensemble P γ₃ z := by
  simp only [ensemble,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun A hA => ?_
  have hh : p ∉ A := fun ha => hp (mem_powerset.mp hA ha)
  rw [take,weave,ite_eq_left (mem_insert_self _ _),erase_insert hh,add_mul,add_mul,mul_assoc]

lemma weave_eq (hp : p ∉ P) (h : p.Prime)
    (e₀ : ensemble P γ₀ = ensemble P α * ensemble P β)
    (e₁ : ensemble P γ₁ = ensemble P (take p α) * ensemble P β)
    (e₂ : ensemble P γ₂ = ensemble P α * ensemble P (take p β))
    (e₃ : ensemble P γ₃ = ensemble P (take p α) * ensemble P (take p β)) :
    ensemble (insert p P) (weave p γ₀ γ₁ γ₂ γ₃) =
      ensemble (insert p P) α * ensemble (insert p P) β := by
  funext z
  rw [Pi.mul_apply,split_ensemble hp,split_ensemble hp,split_ensemble hp,
    weave_0 hp,weave_1 hp,e₀,e₁,e₂,e₃]
  simp only [Pi.mul_apply]
  linear_combination -(ensemble P (take p α) z * ensemble P (take p β) z) * sq_c h z


end
end Linnik2.Harp

end

/- HarpHeight -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}
variable {α β γ : Finset ℕ → ℝ} {t s : ℝ}
variable {ω α₀ β₀ α₁ β₁ γ₀ γ₁ γ₂ γ₃ : Finset ℕ → ℝ} {z : ℤ}

def Height (P : Finset ℕ) (t : ℝ) (γ : Finset ℕ → ℝ) :=
  ∀ A ⊆ P, |γ A| ≤ 3^A.card * t

lemma Height.relax (h : Height P t γ) (he : t ≤ s) : Height P s γ :=
  fun A hA => (h A hA).trans (mul_le_mul_of_nonneg_left he (by positivity))

lemma Height.initial (h : Height P t γ₀) (h' : Height P s γ₃) (hp : p.Prime)
    (ha : A ⊆ P) (hx : p ∉ A) :
    |weave p γ₀ γ₁ γ₂ γ₃ A| ≤ 3^A.card * (t+fall p*s) := by
  rw [weave,ite_eq_right hx,mul_add,mul_left_comm _ (fall p)]
  refine (abs_add_le _ _).trans (add_le_add (h A ha) ?_)
  rw [abs_mul,abs_of_nonneg (fall_size hp).1]
  exact mul_le_mul_of_nonneg_left (h' A ha) (fall_size hp).1

lemma Height.outer (h : Height P t γ₁) (h' : Height P t γ₂) (h'' : Height P t γ₃)
    (hp : p.Prime) (ha : A.erase p ⊆ P) (hx : p ∈ A) :
    |weave p γ₀ γ₁ γ₂ γ₃ A| ≤ 3^A.card * t := by
  rw [weave,ite_eq_left hx,←card_erase_add_one hx,pow_succ]
  have hu : |fall p - 1| ≤ 1 := by
    obtain ⟨a,b⟩ := fall_size hp
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have he := (abs_add_le _ _).trans (add_le_add (h _ ha) (h' _ ha))
  exact (add_le_add he ((mul_le_of_le_one_left (abs_nonneg _) hu).trans
    (h'' _ ha))).trans_eq (by ring)

theorem weave_height (h : Height P t γ₀) (h' : Height P t γ₁)
    (h'' : Height P t γ₂) (h₃ : Height P s γ₃) (hs : 0 ≤ s) (hst : s ≤ t) (hp : p.Prime) :
    Height (insert p P) (t+fall p*s) (weave p γ₀ γ₁ γ₂ γ₃) := by
  intro A hA
  by_cases hh : p ∈ A
  · have he : A.erase p ⊆ P :=
      fun _ ha => (mem_insert.mp (hA (mem_erase.mp ha).2)).resolve_left (mem_erase.mp ha).1
    refine (h'.outer (γ₀:=γ₀) h'' (h₃.relax hst) hp he hh).trans ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (fall_size hp).1 hs)) (by positivity)
  · exact h.initial h₃ hp (fun i hi => (mem_insert.mp (hA hi)).resolve_left
      (fun h => hh (h ▸ hi))) hh


end
end Linnik2.Harp

end

/- HarpSlope -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}
variable {α β γ : Finset ℕ → ℝ} {t s : ℝ}
variable {ω α₀ β₀ α₁ β₁ γ₀ γ₁ γ₂ γ₃ : Finset ℕ → ℝ} {z : ℤ}

def Envelope (ω α : Finset ℕ → ℝ) := ∀ A, |α A| ≤ ω A

lemma Envelope.descend (h : Envelope ω α) (p : ℕ) :
    Envelope (take p ω) (take p α) := fun A => h (insert p A)

lemma Envelope.lower (h : Envelope ω α) (hw : Antitone ω) (p : ℕ) :
    Envelope ω (take p α) :=
  fun A => (h (insert p A)).trans (hw (subset_insert _ _))

lemma take_anti (hw : Antitone ω) (p : ℕ) : Antitone (take p ω) :=
  fun _ _ he => hw (insert_subset_insert p he)

lemma gram_take (hP : Ram.Good P) (hw : Antitone ω) (ha : Envelope ω α) (p : ℕ) :
    gram P (take p ω) (take p ω) ≤ gram P ω ω := by
  refine sum_le_sum fun A hA => mul_le_mul_of_nonneg_right ?_
    (prod_nonneg fun q hq => ?_)
  · have he : take p ω A ≤ ω A := hw (subset_insert p A)
    have hn : 0 ≤ take p ω A := (abs_nonneg _).trans (ha (insert p A))
    exact mul_le_mul he he hn (hn.trans he)
  · simpa only [Ram.factor,dvd_zero,ite_true,fall] using
      (fall_size (hP q (mem_powerset.mp hA hq))).1


end
end Linnik2.Harp

end

/- HarpClosure -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}
variable {α β γ : Finset ℕ → ℝ} {t s : ℝ}
variable {ω α₀ β₀ α₁ β₁ γ₀ γ₁ γ₂ γ₃ : Finset ℕ → ℝ} {z : ℤ}

theorem product (hP : Ram.Good P) (hw : Antitone ω)
    (ha : Envelope ω α) (hb : Envelope ω β) :
    ∃ γ, ensemble P γ = ensemble P α * ensemble P β ∧
      γ ∅ = gram P α β ∧ Height P (gram P ω ω) γ := by
  induction P using Finset.induction_on generalizing ω α β with
  | empty =>
    refine ⟨fun _ => α ∅ * β ∅,?_,?_,?_⟩
    · funext z
      simp [ensemble,Ram.chi]
    · simp [gram,Ram.wt]
    · intro A hA
      have he := Subset.antisymm hA (empty_subset _)
      have hn : 0 ≤ ω ∅ := (abs_nonneg _).trans (ha ∅)
      simpa [gram,Ram.wt,he,abs_mul] using
        mul_le_mul (ha ∅) (hb ∅) (abs_nonneg _) hn
  | @insert p P hp ih =>
    have hg := hP.sub (subset_insert p P)
    have h := hP p (mem_insert_self _ _)
    obtain ⟨γ₀,e₀,d₀,h₀⟩ := ih hg hw ha hb
    obtain ⟨γ₁,e₁,_,h₁⟩ := ih hg hw (ha.lower hw p) hb
    obtain ⟨γ₂,e₂,_,h₂⟩ := ih hg hw ha (hb.lower hw p)
    obtain ⟨γ₃,e₃,d₃,h₃⟩ := ih hg (take_anti hw p) (ha.descend p) (hb.descend p)
    refine ⟨weave p γ₀ γ₁ γ₂ γ₃,weave_eq hp h e₀ e₁ e₂ e₃,?_,?_⟩
    · simp only [weave,notMem_empty,ite_false,d₀,d₃,split_gram hp]
    · rw [split_gram hp]
      exact weave_height h₀ h₁ h₂ h₃ (gram_nn hg _) (gram_take hg hw ha p) h

theorem square (hP : Ram.Good P) (hw : Antitone ω) (hn : ∀ A, 0 ≤ ω A) :
    ∃ γ, ensemble P γ = (fun z => ensemble P ω z ^2) ∧
      γ ∅ = gram P ω ω ∧ Height P (gram P ω ω) γ := by
  have h : Envelope ω ω := fun A => (abs_of_nonneg (hn A)).le
  obtain ⟨γ,e,g,t⟩ := product hP hw h h
  exact ⟨γ,by rw [e];funext z;rw [Pi.mul_apply,sq],g,t⟩


end
end Linnik2.Harp

end

/- HarpSupport -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}
variable {α β γ : Finset ℕ → ℝ} {t s : ℝ}
variable {ω α₀ β₀ α₁ β₁ γ₀ γ₁ γ₂ γ₃ : Finset ℕ → ℝ} {z : ℤ}
open Skew.UnitHeight
open Skew.Band.Mean (Controlled clean_chi)
open Filter

lemma wave_mass (hA : Ram.Good A) (z : ℤ) :
    Skew.UnitHeight.wave (Ram.mass A) z = Ram.chi A z := by
  have he : (Ram.mass A).primeFactors = A := Nat.primeFactors_prod hA
  have h := Nat.squarefree_prod_primeFactors (Ram.mass A)
  rw [he] at h
  change Squarefree (Ram.mass A) at h
  rw [clean_chi h,he]

structure Short (P : Finset ℕ) (R : ℕ) (ω : Finset ℕ → ℝ) : Prop where
  anti : Antitone ω
  nn : ∀ A, 0 ≤ ω A
  top : ∀ A, ω A ≤ 1
  small : ∀ A ⊆ P, ω A ≠ 0 → Ram.mass A < R

theorem Short.control (h : Short P R ω) (hp : Ram.Good P) :
    Controlled R (ensemble P ω) := by
  let D := P.powerset.filter (fun A => ω A ≠ 0)
  have hv : ∀ A ∈ D, Ram.Good A := fun _ hA =>
    hp.sub (mem_powerset.mp (mem_filter.mp hA).1)
  have hi : Set.InjOn Ram.mass ↑D := fun _ hx _ hy => Ram.good_inj (hv _ hx) (hv _ hy)
  refine ⟨D.image Ram.mass,fun q => ω q.primeFactors,?_,?_,?_⟩
  · intro q hq
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hq
    obtain ⟨hx,hy⟩ := mem_filter.mp hA
    exact mem_Ico.mpr ⟨(hv A hA).pos,h.small A (mem_powerset.mp hx) hy⟩
  · exact fun q _ => (abs_of_nonneg (h.nn _)).trans_le (h.top _)
  · funext z
    rw [pulse,sum_image hi,ensemble]
    refine Eq.trans (sum_congr rfl fun A hA => ?_) (sum_subset
      (filter_subset (fun A => ω A ≠ 0) P.powerset) (fun A hA hn => ?_))
    · rw [wave_mass (hv A hA) z,show (Ram.mass A).primeFactors=A from
        Nat.primeFactors_prod (hv A hA)]
    · have h0 : ω A = 0 := by by_contra he;exact hn (mem_filter.mpr ⟨hA,he⟩)
      exact mul_eq_zero_of_left h0 _


end
end Linnik2.Harp

end

/- HarpSplit -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}
variable {α β γ : Finset ℕ → ℝ} {t s : ℝ}
variable {ω α₀ β₀ α₁ β₁ γ₀ γ₁ γ₂ γ₃ : Finset ℕ → ℝ} {z : ℤ}
open Skew.UnitHeight
open Skew.Band.Mean (Controlled clean_chi)
open Filter

def clean (Q : ℕ) (γ : Finset ℕ → ℝ) (A : Finset ℕ) :=
  if A = ∅ then 0 else select Q γ A

lemma clean_sum (hQ : 1 < Q) (P : Finset ℕ) (γ : Finset ℕ → ℝ) (z : ℤ) :
    ensemble P (select Q γ) z = γ ∅ + ensemble P (clean Q γ) z := by
  have he (A : Finset ℕ) :
      select Q γ A * Ram.chi A z =
      (if A = ∅ then γ ∅ else 0) + clean Q γ A * Ram.chi A z := by
    by_cases h : A = ∅
    · simp [h,clean,select,Ram.mass,hQ,Ram.chi]
    · simp [clean,h]
  simp only [ensemble,he,sum_add_distrib,sum_ite_eq',mem_powerset,empty_subset,ite_true]

structure Low (P : Finset ℕ) (Q : ℕ) (t : ℝ) (β : Finset ℕ → ℝ) : Prop where
  height : Height P t β
  centered : β ∅ = 0
  cutoff : ∀ A, β A ≠ 0 → Ram.mass A < Q

lemma Height.clean_low (h : Height P t γ) (ht : 0 ≤ t) (Q : ℕ) :
    Low P Q t (clean Q γ) := by
  refine ⟨?_,by simp [clean],?_⟩
  · intro A hA
    simp only [clean,select]
    split_ifs
    · rw [abs_zero];positivity
    · exact h A hA
    · rw [abs_zero];positivity
  · intro A ha
    by_contra hn
    simp [clean,select,hn] at ha

def remainder (P : Finset ℕ) (ω β : Finset ℕ → ℝ) (z : ℤ) :=
  ensemble P ω z ^2 - (gram P ω ω + ensemble P β z)


end
end Linnik2.Harp

end

/- HarpBridge -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}
variable {α β γ : Finset ℕ → ℝ} {t s : ℝ}
variable {ω α₀ β₀ α₁ β₁ γ₀ γ₁ γ₂ γ₃ : Finset ℕ → ℝ} {z : ℤ}
open Skew.UnitHeight
open Skew.Band.Mean (Controlled clean_chi)
open Filter

theorem bridge :
    ∀ᶠ n : ℕ in atTop, ∀ X ≥ (2^n)^10000, ∀ R : ℕ, 2 ≤ R →
      (2^n)^2320 ≤ R*R+1 → R*R+1 ≤ (2^n)^2567 →
      ∀ {P : Finset ℕ}, Ram.Good P → ∀ {ω}, Short P R ω →
      ∃ β, Low P ((2^n)^2320) (gram P ω ω) β ∧
        QuietUpper n X (remainder P ω β) := by
  filter_upwards [square_tail,tall] with n hs ht
  intro X hx R hr hl hR P hp ω hw
  obtain ⟨γ,hg,h₀,hh⟩ := square hp hw.anti hw.nn
  obtain ⟨A,hA,_,h⟩ := hs X hx R hr hl hR _ (hw.control hp)
  have hq : 1 < ((2:ℕ)^n)^2320 :=
    lt_of_lt_of_le (by decide : 1 < 2) (ht.1.two.trans
      (le_self_pow₀ (show 1 ≤ (2:ℕ)^n from ht.1.pos) (by decide)))
  refine ⟨_,hh.clean_low (gram_nn hp ω) ((2^n)^2320),?_⟩
  have he := cut_eq hp (Subset.refl _) hq.le hl (hA.symm.trans hg.symm)
  have he' : Ribbon.residual (ensemble P ω) (Icc 1 (R*R)) A (2^n) =
      remainder P ω (clean ((2^n)^2320) γ) := by
    funext z
    rw [Ribbon.residual,he,clean_sum hq,h₀,remainder]
  rwa [he'] at h


end
end Linnik2.Harp

end

/- HarpPrime -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}
variable {α β γ : Finset ℕ → ℝ} {t s : ℝ}
variable {ω α₀ β₀ α₁ β₁ γ₀ γ₁ γ₂ γ₃ : Finset ℕ → ℝ} {z : ℤ}
open Skew.UnitHeight
open Skew.Band.Mean (Controlled clean_chi)
open Filter
open Ram (avg Cycle)
variable {W : ℤ} {I : Type*} [Fintype I] [DecidableEq I]
variable {U V : Finset I} {l : I → ℤ} {δ : ℕ → ℝ} {η : I → Finset ℕ → ℝ}

def UnitOn (P : Finset ℕ) (W : ℤ) := ∀ p ∈ P, IsUnit (W : ZMod p)

def tax (p : ℕ) (d : ℝ) : ℝ := 8/(p:ℝ)^2 + (2/(p:ℝ))*d

omit [Fintype I] [DecidableEq I] in
def Counts (l : I → ℤ) (p : ℕ) (d : ℝ) :=
  0 ≤ d ∧ ∀ i j, i ≠ j → (p:ℤ) ∣ l i - l j → 1 ≤ d

lemma tax_nn (h : 0 ≤ t) : 0 ≤ tax p t := by unfold tax; positivity

lemma c_le (hp : p.Prime) (z : ℤ) : |Ram.c p z| ≤ 1 := by
  rw [prime_cut hp]
  split
  · norm_num
  · exact (abs_of_nonneg (fall_size hp).1).trans_le (fall_size hp).2

lemma c_small (hp : p.Prime) (h : ¬ (p:ℤ) ∣ z) :
    |Ram.c p z| ≤ 2/(p:ℝ) := by
  rw [prime_cut hp,ite_eq_right h,←fall,abs_of_nonneg (fall_size hp).1]
  have hl : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [fall]
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  linarith

lemma c_pair (hp : p.Prime) {i j : ℤ} (h : ¬ (p:ℤ) ∣ i-j) :
    |Ram.c p i * Ram.c p j| ≤ 2/(p:ℝ) * (|Ram.c p i| + |Ram.c p j|) := by
  rw [abs_mul,mul_add]
  by_cases hi : (p:ℤ) ∣ i
  · have hj : ¬ (p:ℤ) ∣ j := fun hj => h (dvd_sub hi hj)
    rw [mul_comm |Ram.c p i|]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
      (c_small hp hj) (abs_nonneg _)) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (c_small hp hi) (abs_nonneg _))

lemma c_mean (hp : p.Prime) (hw : IsUnit (W : ZMod p)) (s : ℤ) :
    avg p (fun i => |Ram.c p (s+W*i)|) = 2/(p:ℝ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact (Ram.avg_pre (Ram.cycle_c p).abs s W hw).trans (Ram.c_abs hp)


end
end Linnik2.Harp

end

/- HarpPairs -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}
variable {α β γ : Finset ℕ → ℝ} {t s : ℝ}
variable {ω α₀ β₀ α₁ β₁ γ₀ γ₁ γ₂ γ₃ : Finset ℕ → ℝ} {z : ℤ}
open Skew.UnitHeight
open Skew.Band.Mean (Controlled clean_chi)
open Filter
open Ram (avg Cycle)
variable {W : ℤ} {I : Type*} [DecidableEq I]
variable {U V : Finset I} {l : I → ℤ} {δ : ℕ → ℝ} {η : I → Finset ℕ → ℝ}

def row (l : I → ℤ) (W : ℤ) (p : ℕ) (U : Finset I) (z : ℤ) :=
  ∏ i ∈ U, Ram.c p (l i+W*z)

omit [DecidableEq I] in
lemma row_le (hp : p.Prime) (l : I → ℤ) (W : ℤ) (U : Finset I) (z : ℤ) :
    |row l W p U z| ≤ 1 := by
  rw [row,Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => c_le hp _

lemma row_extract {i : I} (hi : i ∈ U) (l : I → ℤ) (W : ℤ) (p : ℕ) (z : ℤ) :
    row l W p U z = Ram.c p (l i+W*z) * row l W p (U.erase i) z :=
  (mul_prod_erase _ _ hi).symm

lemma row_short {i : I} (hp : p.Prime) (hi : i ∈ U) (l : I → ℤ) (W : ℤ) (z : ℤ) :
    |row l W p U z| ≤ |Ram.c p (l i+W*z)| := by
  rw [row_extract hi,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (row_le hp _ _ _ _)

lemma row_pair {i j : I} (hp : p.Prime) (hi : i ∈ U) (hj : j ∈ U.erase i)
    (he : ¬ (p:ℤ) ∣ l i-l j) (W : ℤ) (z : ℤ) :
    |row l W p U z| ≤ 2/(p:ℝ) * (|Ram.c p (l i+W*z)| + |Ram.c p (l j+W*z)|) := by
  rw [row_extract hi,row_extract hj,←mul_assoc,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (row_le hp _ _ _ _)).trans
    (c_pair hp (by rwa [add_sub_add_right_eq_sub]))

lemma c_average (hp : p.Prime) (hw : IsUnit (W : ZMod p)) (i j : ℤ) :
    avg p (fun z => 2/(p:ℝ) * (|Ram.c p (i+W*z)| + |Ram.c p (j+W*z)|)) = 8/(p:ℝ)^2 := by
  rw [show avg p (fun z => 2/(p:ℝ) * (|Ram.c p (i+W*z)| + |Ram.c p (j+W*z)|)) =
    2/(p:ℝ) * (avg p (fun z => |Ram.c p (i+W*z)|) + avg p (fun z => |Ram.c p (j+W*z)|)) by
      simp only [avg,←mul_sum,sum_add_distrib];ring,c_mean hp hw,c_mean hp hw]
  ring


end
end Linnik2.Harp

end

/- HarpTax -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}
variable {α β γ : Finset ℕ → ℝ} {t s : ℝ}
variable {ω α₀ β₀ α₁ β₁ γ₀ γ₁ γ₂ γ₃ : Finset ℕ → ℝ} {z : ℤ}
open Skew.UnitHeight
open Skew.Band.Mean (Controlled clean_chi)
open Filter
open Ram (avg Cycle)
variable {W : ℤ} {I : Type*} [DecidableEq I]
variable {U V : Finset I} {l : I → ℤ} {δ : ℕ → ℝ} {η : I → Finset ℕ → ℝ}

lemma row_tax (hp : p.Prime) (hw : IsUnit (W : ZMod p))
    (hc : Counts l p t) (hu : U.Nonempty) :
    |avg p (row l W p U)| ≤ tax p t := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨i,hi⟩ := hu
  rcases (U.erase i).eq_empty_or_nonempty with he|⟨j,hj⟩
  · have hr : row l W p U = fun z => Ram.c p (l i+W*z) := by
      funext z
      rw [row_extract hi,he,row,prod_empty,mul_one]
    rw [hr,Ram.avg_pre (Ram.cycle_c p) _ _ hw,Ram.c_mean hp,abs_zero]
    exact tax_nn hc.1
  refine (Ram.abs_mean _ _).trans ?_
  by_cases h : (p:ℤ) ∣ l i - l j
  · have hu := hc.2 i j (Ne.symm (mem_erase.mp hj).1) (by exact h)
    refine (Ram.avg_mono _ (row_short hp hi l W)).trans ?_
    rw [c_mean hp hw,tax]
    exact le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_right (by positivity) hu)
  · refine (Ram.avg_mono _ (row_pair hp hi hj h W)).trans ?_
    rw [c_average hp hw,tax]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) hc.1)

omit [DecidableEq I] in
lemma row_cycle (l : I → ℤ) (W : ℤ) (p : ℕ) (U : Finset I) :
    Cycle p (row l W p U) := by
  intro z z' he
  exact prod_congr rfl fun i _ => (Ram.cycle_c p).pre (l i) W he

lemma ensemble_cycle (P : Finset ℕ) (α : Finset ℕ → ℝ) :
    Cycle (Ram.mass P) (ensemble P α) := by
  intro z z' he
  exact sum_congr rfl fun A hA => congrArg (α A * ·)
    ((Ram.chi_cycle A).extend (Ram.mass_dvd (mem_powerset.mp hA)) he)


end
end Linnik2.Harp

end

/- HarpBranch -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}
variable {α β γ : Finset ℕ → ℝ} {t s : ℝ}
variable {ω α₀ β₀ α₁ β₁ γ₀ γ₁ γ₂ γ₃ : Finset ℕ → ℝ} {z : ℤ}
open Skew.UnitHeight
open Skew.Band.Mean (Controlled clean_chi)
open Filter
open Ram (avg Cycle)
variable {W : ℤ} {I : Type*} [Fintype I] [DecidableEq I]
variable {U V : Finset I} {l : I → ℤ} {δ : ℕ → ℝ} {η : I → Finset ℕ → ℝ}

def sectionAt (p : ℕ) (U : Finset I) (η : I → Finset ℕ → ℝ) (i : I) :=
  if i ∈ U then take p (η i) else η i

def region (P : Finset ℕ) (η : I → Finset ℕ → ℝ) (l : I → ℤ) (W z : ℤ) :=
  ∏ i, ensemble P (η i) (l i+W*z)

def full (P : Finset ℕ) (η : I → Finset ℕ → ℝ) (l : I → ℤ) (W : ℤ) :=
  avg (Ram.mass P) (region P η l W)

omit [DecidableEq I] in
lemma region_cycle (P : Finset ℕ) (η : I → Finset ℕ → ℝ) (l : I → ℤ) (W : ℤ) :
    Cycle (Ram.mass P) (region P η l W) := by
  intro z z' he
  exact prod_congr rfl fun i _ => (ensemble_cycle P (η i)).pre (l i) W he

lemma section_region (P : Finset ℕ) (p : ℕ) (U : Finset I) (η : I → Finset ℕ → ℝ)
    (l : I → ℤ) (W z : ℤ) :
    region P (sectionAt p U η) l W z =
      (∏ i ∈ U, ensemble P (take p (η i)) (l i+W*z)) *
       ∏ i ∈ Uᶜ, ensemble P (η i) (l i+W*z) := by
  rw [region,←prod_mul_prod_compl U]
  apply congrArg₂ (·*·)
  · exact prod_congr rfl fun i hi => by rw [sectionAt,ite_eq_left hi]
  · exact prod_congr rfl fun i hi => by rw [sectionAt,ite_eq_right (mem_compl.mp hi)]

theorem split_region (hp : p ∉ P) (η : I → Finset ℕ → ℝ)
    (l : I → ℤ) (W z : ℤ) :
    region (insert p P) η l W z =
      ∑ U : Finset I, row l W p U z * region P (sectionAt p U η) l W z := by
  have he (i : I) :
      ensemble (insert p P) (η i) (l i+W*z) =
      Ram.c p (l i+W*z) * ensemble P (take p (η i)) (l i+W*z) +
      ensemble P (η i) (l i+W*z) := by rw [split_ensemble hp,add_comm]
  rw [region]
  simp only [he,Fintype.prod_add,prod_mul_distrib,
    section_region,row,mul_assoc]


end
end Linnik2.Harp

end

/- HarpRecur -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}
variable {α β γ : Finset ℕ → ℝ} {t s : ℝ}
variable {ω α₀ β₀ α₁ β₁ γ₀ γ₁ γ₂ γ₃ : Finset ℕ → ℝ} {z : ℤ}
open Skew.UnitHeight
open Skew.Band.Mean (Controlled clean_chi)
open Filter
open Ram (avg Cycle)
variable {W : ℤ} {I : Type*} [Fintype I] [DecidableEq I]
variable {U V : Finset I} {l : I → ℤ} {δ : ℕ → ℝ} {η : I → Finset ℕ → ℝ}

def costAt (P : Finset ℕ) (p : ℕ) (η : I → Finset ℕ → ℝ)
    (l : I → ℤ) (W : ℤ) (U : Finset I) :=
  avg p (row l W p U) * full P (sectionAt p U η) l W

theorem full_succ (hp : p ∉ P) (hc : p.Prime) (hg : Ram.Good P) (η : I → Finset ℕ → ℝ)
    (l : I → ℤ) (W : ℤ) :
    full (insert p P) η l W =
      full P η l W + ∑ U ∈ (univ : Finset (Finset I)).erase ∅, costAt P p η l W U := by
  have : NeZero p := ⟨hc.ne_zero⟩
  have : NeZero (Ram.mass P) := ⟨hg.pos.ne'⟩
  have hh : full (insert p P) η l W = ∑ U : Finset I, costAt P p η l W U := by
    rw [full,show Ram.mass (insert p P) = p * Ram.mass P by rw [Ram.mass,prod_insert hp];rfl]
    rw [avg]
    simp only [split_region hp]
    rw [sum_comm,sum_div]
    exact sum_congr rfl fun U _ => Ram.average_crt
      (row_cycle l W p U) (region_cycle P _ _ _) (hg.coprime hp hc)
  have he : costAt P p η l W ∅ = full P η l W := by
    have he₀ : sectionAt p ∅ η = η := by funext i; simp [sectionAt]
    rw [costAt,he₀,show row l W p (∅:Finset I) = fun _ => 1 by
      funext z; simp [row],Ram.avg_one,one_mul]
  rw [hh,←add_sum_erase _ _ (mem_univ (∅:Finset I)),he]

omit [Fintype I] in
lemma height_section (hp : p ∉ P) (ht : 0 ≤ t)
    (h : ∀ i, Height (insert p P) t (η i)) (U : Finset I) (i : I) :
    Height P (3*t) (sectionAt p U η i) := by
  intro A hA
  rw [sectionAt]
  split
  · rw [take]
    have h' : p ∉ A := fun ha => hp (hA ha)
    refine (h i _ (insert_subset_insert p hA)).trans_eq ?_
    rw [card_insert_of_notMem h',pow_succ,mul_assoc]
  · exact (h i A (hA.trans (subset_insert _ _))).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))


end
end Linnik2.Harp

end

/- HarpDamp -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}
variable {α β γ : Finset ℕ → ℝ} {t s : ℝ}
variable {ω α₀ β₀ α₁ β₁ γ₀ γ₁ γ₂ γ₃ : Finset ℕ → ℝ} {z : ℤ}
open Skew.UnitHeight
open Skew.Band.Mean (Controlled clean_chi)
open Filter
open Ram (avg Cycle)
variable {W : ℤ} {I : Type*} [Fintype I] [DecidableEq I]
variable {U V : Finset I} {l : I → ℤ} {δ : ℕ → ℝ} {η : I → Finset ℕ → ℝ}

def coeff (U : Finset I) (i : I) : ℝ := if i ∈ U then 3 else 1

def damp (p : ℕ) (U : Finset I) (η : I → Finset ℕ → ℝ) (i : I) (A : Finset ℕ) :=
  sectionAt p U η i A / coeff U i

omit [Fintype I] in
lemma coeff_pos (U : Finset I) (i : I) : 0 < coeff U i := by
  unfold coeff
  split <;> norm_num

omit [Fintype I] in
lemma height_damp (hp : p ∉ P) (h : ∀ i, Height (insert p P) t (η i))
    (U : Finset I) (i : I) : Height P t (damp p U η i) := by
  intro A ha
  rw [damp,abs_div,abs_of_pos (coeff_pos U i),div_le_iff₀ (coeff_pos U i)]
  rw [sectionAt,coeff]
  split
  · rw [take]
    refine (h i _ (insert_subset_insert p ha)).trans_eq ?_
    have hx : p ∉ A := fun hx => hp (ha hx)
    rw [card_insert_of_notMem hx,pow_succ,mul_right_comm]
  · rw [mul_one]
    exact h i _ (ha.trans (subset_insert _ _))

lemma full_scale (P : Finset ℕ) (p : ℕ) (l : I → ℤ) (W : ℤ)
    (U : Finset I) (η : I → Finset ℕ → ℝ) :
    full P (sectionAt p U η) l W = 3^U.card * full P (damp p U η) l W := by
  have hc : (∏ i, coeff U i) = 3^U.card := by
    simp only [coeff,←prod_filter,filter_mem_eq_inter,univ_inter,prod_const]
  have he (i : I) (z : ℤ) :
      ensemble P (sectionAt p U η i) z = coeff U i * ensemble P (damp p U η i) z := by
    rw [ensemble,ensemble,mul_sum]
    exact sum_congr rfl fun A _ => by
      rw [damp,←mul_assoc,mul_div_cancel₀ _ (coeff_pos U i).ne']
  simp only [full,avg,region,he,prod_mul_distrib,hc,←mul_sum,mul_div_assoc]


end
end Linnik2.Harp

end

/- HarpPrice -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}
variable {α β γ : Finset ℕ → ℝ} {t s : ℝ}
variable {ω α₀ β₀ α₁ β₁ γ₀ γ₁ γ₂ γ₃ : Finset ℕ → ℝ} {z : ℤ}
open Skew.UnitHeight
open Skew.Band.Mean (Controlled clean_chi)
open Filter
open Ram (avg Cycle)
variable {W : ℤ} {I : Type*} [Fintype I] [DecidableEq I]
variable {U V : Finset I} {l : I → ℤ} {δ : ℕ → ℝ} {η : I → Finset ℕ → ℝ}

def multiplier (I : Type*) [Fintype I] (P : Finset ℕ) (δ : ℕ → ℝ) :=
  ∏ p ∈ P, (1+4^Fintype.card I * tax p (δ p))

def middle (η : I → Finset ℕ → ℝ) := ∏ i, η i ∅

omit [DecidableEq I] in
lemma middle_le (h : ∀ i, Height P t (η i)) :
    |middle η| ≤ t^Fintype.card I := by
  rw [middle,Finset.abs_prod,←Finset.card_univ,←prod_const]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _)
    fun i _ => by simpa using h i ∅ (empty_subset _)

omit [DecidableEq I] in
lemma pay_full (h : ∀ i, Height P t (η i))
    (hh : |full P η l W - middle η| ≤ t^Fintype.card I * (s-1)) :
    |full P η l W| ≤ t^Fintype.card I * s := by
  have ha := abs_add_le (full P η l W - middle η) (middle η)
  rw [sub_add_cancel] at ha
  exact ha.trans ((add_le_add hh (middle_le h)).trans_eq (by ring))

lemma fan {v₀ : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ s) (hv : 0 ≤ v₀)
    (he : ∀ U : Finset I, U.Nonempty →
      |costAt P p η l W U| ≤ v₀ * (3^U.card * (t^Fintype.card I * s))) :
    |∑ U ∈ (univ : Finset (Finset I)).erase ∅, costAt P p η l W U| ≤
      t^Fintype.card I * (4^Fintype.card I * v₀) * s := by
  have hh : ∑ U : Finset I, (3:ℝ)^U.card = 4^Fintype.card I := by
    have he := prod_one_add (univ : Finset I) (f:=fun _ => (3:ℝ))
    simpa only [prod_const,card_univ,powerset_univ,show (1:ℝ)+3=4 by norm_num] using he.symm
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun U hU =>
    he U (nonempty_iff_ne_empty.mpr (mem_erase.mp hU).1)).trans ?_)
  refine (sum_le_sum_of_subset_of_nonneg (erase_subset ∅ (univ : Finset (Finset I)))
    (fun _ _ _ => by positivity)).trans_eq ?_
  rw [←mul_sum,←sum_mul,hh]
  ring


end
end Linnik2.Harp

end

/- HarpPeriod -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}
variable {α β γ : Finset ℕ → ℝ} {t s : ℝ}
variable {ω α₀ β₀ α₁ β₁ γ₀ γ₁ γ₂ γ₃ : Finset ℕ → ℝ} {z : ℤ}
open Skew.UnitHeight
open Skew.Band.Mean (Controlled clean_chi)
open Filter
open Ram (avg Cycle)
variable {W : ℤ} {I : Type*} [Fintype I] [DecidableEq I]
variable {U V : Finset I} {l : I → ℤ} {δ : ℕ → ℝ} {η : I → Finset ℕ → ℝ}

omit [DecidableEq I] in
lemma multiplier_one (hc : ∀ p ∈ P, Counts l p (δ p)) : 1 ≤ multiplier I P δ := by
  exact one_le_prod₀ (fun p hp =>
    le_add_of_nonneg_right (mul_nonneg (by positivity) (tax_nn (hc p hp).1)))

theorem comparison (hp : Ram.Good P) (hu : UnitOn P W)
    (hc : ∀ p ∈ P, Counts l p (δ p)) (ht : 0 ≤ t) (h : ∀ i, Height P t (η i)) :
    |full P η l W - middle η| ≤ t^Fintype.card I * (multiplier I P δ-1) := by
  induction P using Finset.induction_on generalizing η t with
  | empty => simp [full,avg,region,middle,Ram.mass,ensemble,Ram.chi,multiplier]
  | @insert p P hn ih =>
    have hg := hp.sub (subset_insert p P)
    have hp' := hp p (mem_insert_self _ _)
    have hc' (q : ℕ) (hq : q ∈ P) := hc q (mem_insert_of_mem hq)
    have hc₀ := hc p (mem_insert_self _ _)
    have hu' : UnitOn P W := fun q hq => hu q (mem_insert_of_mem hq)
    have hh := ih hg hu' hc' ht (η:=η) (fun i A hA => h i A (hA.trans (subset_insert p P)))
    have hb := zero_le_one.trans (multiplier_one hc')
    have hrest := fan (η:=η) (P:=P) (p:=p) (l:=l) (W:=W) ht hb (tax_nn hc₀.1)
      (fun U hU => by
        have ha := height_damp hn h U
        rw [costAt,full_scale,abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 3^U.card)]
        exact mul_le_mul (row_tax hp' (hu _ (mem_insert_self _ _)) hc₀ hU)
          (mul_le_mul_of_nonneg_left (pay_full ha (ih hg hu' hc' ht ha)) (by positivity)) (by positivity) (tax_nn hc₀.1))
    rw [full_succ hn hp' hg,add_sub_right_comm]
    refine (abs_add_le _ _).trans ((add_le_add hh hrest).trans_eq ?_)
    unfold multiplier
    rw [prod_insert hn]
    ring


end
end Linnik2.Harp

end

/- HarpShape -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}
variable {α β γ : Finset ℕ → ℝ} {t s : ℝ}
variable {ω α₀ β₀ α₁ β₁ γ₀ γ₁ γ₂ γ₃ : Finset ℕ → ℝ} {z : ℤ}
open Skew.UnitHeight
open Skew.Band.Mean (Controlled clean_chi)
open Filter
open Ram (avg Cycle)
variable {W : ℤ} {I : Type*} [Fintype I] [DecidableEq I]
variable {U V : Finset I} {l : I → ℤ} {δ : ℕ → ℝ} {η : I → Finset ℕ → ℝ}
variable {M : I → Finset ℕ}

def support (M : I → Finset ℕ) := univ.biUnion M

def bundle (M : I → Finset ℕ) (l : I → ℤ) (W z : ℤ) :=
  ∏ i, Ram.chi (M i) (l i+W*z)

def indices (M : I → Finset ℕ) (p : ℕ) := univ.filter (fun i => p ∈ M i)

omit [DecidableEq I] in
lemma support_le (M : I → Finset ℕ) (i : I) : M i ⊆ support M :=
  subset_biUnion_of_mem M (mem_univ i)

omit [DecidableEq I] in
lemma support_subset (h : ∀ i, M i ⊆ P) : support M ⊆ P :=
  biUnion_subset.mpr fun i _ => h i

omit [DecidableEq I] in
lemma indices_nonempty (h : p ∈ support M) : (indices M p).Nonempty := by
  obtain ⟨i,hu,hi⟩ := mem_biUnion.mp h
  exact ⟨i,mem_filter.mpr ⟨hu,hi⟩⟩

omit [DecidableEq I] in
lemma bundle_eq (M : I → Finset ℕ) (l : I → ℤ) (W z : ℤ) :
    bundle M l W z = ∏ p ∈ support M, row l W p (indices M p) z := by
  simp only [bundle,Ram.chi,row,indices,prod_filter]
  rw [prod_comm (s:=support M)]
  refine prod_congr rfl fun i _ => ?_
  rw [←prod_filter,show (support M).filter (fun p => p ∈ M i) = M i by
    ext p;rw [mem_filter];exact and_iff_right_of_imp (fun h => support_le M i h)]

omit [DecidableEq I] in
lemma bundle_cycle (M : I → Finset ℕ) (l : I → ℤ) (W : ℤ) :
    Cycle (Ram.mass (support M)) (bundle M l W) := by
  intro z z' h
  exact prod_congr rfl fun i _ =>
    (((Ram.chi_cycle _).extend (Ram.mass_dvd (support_le M i))).pre (l i) W) h


end
end Linnik2.Harp

end

/- HarpResidue -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}
variable {α β γ : Finset ℕ → ℝ} {t s : ℝ}
variable {ω α₀ β₀ α₁ β₁ γ₀ γ₁ γ₂ γ₃ : Finset ℕ → ℝ} {z : ℤ}
open Skew.UnitHeight
open Skew.Band.Mean (Controlled clean_chi)
open Filter
open Ram (avg Cycle)
variable {W : ℤ} {I : Type*} [Fintype I]
variable {U V : Finset I} {l : I → ℤ} {δ : ℕ → ℝ} {η : I → Finset ℕ → ℝ}
variable {M : I → Finset ℕ}

lemma bundle_abs (hg : Ram.Good (support M)) (hw : UnitOn (support M) W)
    (l : I → ℤ) :
    avg (Ram.mass (support M)) (fun z => |bundle M l W z|) ≤
      2^(support M).card / (Ram.mass (support M) : ℝ) := by
  let φ := fun p z => |row l W p (indices M p) z|
  have he : ∀ p ∈ support M, Cycle p (φ p) := fun _ _ => (row_cycle ..).abs
  simp only [bundle_eq,Finset.abs_prod]
  rw [show avg _ _ = _ from Ram.product_mean φ hg he]
  have h (p : ℕ) (hp : p ∈ support M) : avg p (φ p) ≤ 2 / (p:ℝ) := by
    obtain ⟨i,hi⟩ := indices_nonempty hp
    exact (Ram.avg_mono _ (row_short (hg p hp) hi l W)).trans_eq
      (c_mean (hg p hp) (hw p hp) _)
  refine (prod_le_prod₀ (fun _ _ => Ram.avg_nonneg _ (g:=φ _) (fun _ => abs_nonneg _)) h).trans_eq ?_
  rw [prod_div_distrib,prod_const,←Nat.cast_prod]
  rfl

lemma bundle_cost (hp : Ram.Good P) (hw : UnitOn P W) (hs : ∀ i, M i ⊆ P)
    (l : I → ℤ) (a : ℤ) (n : ℕ) :
    |(∑ i ∈ range n, bundle M l W (a+i))-n*avg (Ram.mass P) (bundle M l W)| ≤
      2 * 2^(support M).card := by
  have hg := hp.sub (support_subset hs)
  have hu : UnitOn (support M) W := fun _ h => hw _ (support_subset hs h)
  have : NeZero (Ram.mass P) := ⟨hp.pos.ne'⟩
  have : NeZero (Ram.mass (support M)) := ⟨hg.pos.ne'⟩
  have hh : 0 < (Ram.mass (support M):ℝ) := by exact_mod_cast hg.pos
  have hc := bundle_cycle M l W
  rw [Ram.avg_dvd hg.pos hc (Ram.mass_dvd (support_subset hs))]
  refine (Ram.interval_error hc n a).trans ?_
  refine (mul_le_mul_of_nonneg_left (bundle_abs hg hu l) (by positivity)).trans_eq ?_
  field_simp


end
end Linnik2.Harp

end

/- HarpExpand -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}
variable {α β γ : Finset ℕ → ℝ} {t s : ℝ}
variable {ω α₀ β₀ α₁ β₁ γ₀ γ₁ γ₂ γ₃ : Finset ℕ → ℝ} {z : ℤ}
open Skew.UnitHeight
open Skew.Band.Mean (Controlled clean_chi)
open Filter
open Ram (avg Cycle)
variable {W : ℤ} {I : Type*} [Fintype I]
variable {U V : Finset I} {l : I → ℤ} {δ : ℕ → ℝ} {η : I → Finset ℕ → ℝ}
variable {M : I → Finset ℕ}

def mesh (I : Type*) [Fintype I] (P : Finset ℕ) :=
  Fintype.piFinset (fun _ : I => P.powerset)

def rate (η : I → Finset ℕ → ℝ) (M : I → Finset ℕ) := ∏ i, η i (M i)

lemma on_mesh (hm : M ∈ mesh I P) : ∀ i, M i ⊆ P :=
  fun i => mem_powerset.mp (Fintype.mem_piFinset.mp hm i)

theorem expansion (P : Finset ℕ) (η : I → Finset ℕ → ℝ) (l : I → ℤ) (W z : ℤ) :
    region P η l W z = ∑ M ∈ mesh I P, rate η M * bundle M l W z := by
  simp only [region,ensemble,rate,bundle,←prod_mul_distrib]
  exact (prod_univ_sum (fun _ : I => P.powerset)
    (fun i A => η i A * Ram.chi A (l i+W*z)))

lemma bundle_gap (P : Finset ℕ) (η : I → Finset ℕ → ℝ) (l : I → ℤ)
    (W a : ℤ) (n : ℕ) :
    (∑ i ∈ range n, region P η l W (a+i))-n*full P η l W =
      ∑ M ∈ mesh I P, rate η M *
        ((∑ i ∈ range n, bundle M l W (a+i))-n*avg (Ram.mass P) (bundle M l W)) := by
  simp only [full,avg,expansion]
  rw [sum_comm,sum_comm (s:=range (Ram.mass P)),sum_div,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun M _ => ?_
  rw [←mul_sum,←mul_sum]
  ring


end
end Linnik2.Harp

end

/- HarpInteger -/
section
namespace Linnik2.Harp
open Finset
open scoped BigOperators
noncomputable section

open Ribbon
open scoped Classical
variable {A B C D E P : Finset ℕ} {X R S K d p q m n k Q : ℕ} {x y : Tor}
variable {f g : ℤ → ℝ} {u v w : ℤ → ℂ} {T : Set Tor} {a b : ℕ → ℝ}
variable {α β γ : Finset ℕ → ℝ} {t s : ℝ}
variable {ω α₀ β₀ α₁ β₁ γ₀ γ₁ γ₂ γ₃ : Finset ℕ → ℝ} {z : ℤ}
open Skew.UnitHeight
open Skew.Band.Mean (Controlled clean_chi)
open Filter
open Ram (avg Cycle)
variable {W : ℤ} {I : Type*} [Fintype I]
variable {U V : Finset I} {l : I → ℤ} {δ : ℕ → ℝ} {η : I → Finset ℕ → ℝ}
variable {M : I → Finset ℕ}

def total (P : Finset ℕ) (α : Finset ℕ → ℝ) :=
  ∑ A ∈ P.powerset, |α A| * 2^A.card

lemma total_nn (P : Finset ℕ) (α : Finset ℕ → ℝ) : 0 ≤ total P α :=
  sum_nonneg fun _ _ => by positivity

lemma rate_sum (P : Finset ℕ) (η : I → Finset ℕ → ℝ) :
    (∑ M ∈ mesh I P, |rate η M| * 2^(support M).card) ≤ ∏ i, total P (η i) := by
  simp only [total,prod_univ_sum]
  refine sum_le_sum fun M _ => ?_
  rw [rate,Finset.abs_prod,prod_mul_distrib,prod_pow_eq_pow_sum]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) card_biUnion_le) (prod_nonneg fun _ _ => abs_nonneg _)

theorem integer_gap (hp : Ram.Good P) (hw : UnitOn P W) (η : I → Finset ℕ → ℝ)
    (l : I → ℤ) (a : ℤ) (n : ℕ) :
    |(∑ i ∈ range n, region P η l W (a+i))-n*full P η l W| ≤
      2 * ∏ i, total P (η i) := by
  rw [bundle_gap]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (rate_sum P η) (by norm_num)))
  rw [mul_sum]
  refine sum_le_sum fun M hm => ?_
  rw [abs_mul,mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (bundle_cost hp hw (on_mesh hm) _ _ _) (abs_nonneg _)


end
end Linnik2.Harp

end
