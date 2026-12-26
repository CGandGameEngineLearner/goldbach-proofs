import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U39
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger040 for the common LinnikFiveUnconditional environment.

/- SedgeCarrier -/
section
/- SiftCarrier -/
section
namespace Linnik2.Cubes.Full.Willow.Rect
open Half (raw_mass den_eq box_point box den tail_eq power_fit dilation depth blockMean stepMean block_add block_zero block_succ block_bound)
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Willow.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic)
open Linnik2.Skew.Band.Willow (smoothLength size a)
open GBLin.ShiftDisp Linnik2.Skew
variable {u : ℝ → ℝ} {t : ℝ} {X q : ℕ}
variable {ε : ℝ} {l : ℕ}

def V (X : ℕ) (x : ZMod X) := Skew.Band.Sedge.carrier 124 X x.val
def capital (X : ℕ) := worth (Skew.Band.Sedge.pack 124 X) (fun _ => 1)
def price (X : ℕ) := gram (Skew.Band.Sedge.pack 124 X) (fun _ => 1)
lemma V_on_prime (H : Large X) (x : ZMod X) :
    V X x * P X x = capital X * P X x := by
  unfold V Skew.Band.Sedge.carrier capital
  exact P_apply x (Skew.Band.Sedge.pack_small H) (fun _ => 1)

lemma small_mask (H : Large X) : Skew.Band.Sedge.pack 124 X ⊆ Icc 1 X :=
  (Skew.Band.Sedge.pack_small H).trans (Icc_subset_Icc le_rfl (H.lengths.2.1.trans H.length_le))

lemma cap_bounds :
    ∀ᶠ X : ℕ in atTop, |capital X| ≤ 10*log X ∧ price X ≤ 50*log X := by
  filter_upwards [large,cheap] with X H h
  rw [Skew.Band.mass,Nat.floor_natCast] at h
  have hh := (sum_le_sum_of_subset_of_nonneg (f:=mu) (small_mask H)
    (fun q _ _ => mu_nonneg q)).trans h
  have he : 0 ≤ ∑ q ∈ Skew.Band.Sedge.pack 124 X, mu q := sum_nonneg fun q _ => mu_nonneg q
  simp only [capital,price,gram,worth,one_pow,mul_one,abs_of_nonneg he]
  constructor <;> linarith only [hh,H.log]

end
end Linnik2.Cubes.Full.Willow.Rect
end

/- SiftResidual -/
section
namespace Linnik2.Cubes.Full.Willow.Rect
open Half (raw_mass den_eq box_point box den tail_eq power_fit dilation depth blockMean stepMean block_add block_zero block_succ block_bound)
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Willow.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic)
open Linnik2.Skew.Band.Willow (smoothLength size a)
open GBLin.ShiftDisp Linnik2.Skew
variable {u : ℝ → ℝ} {t : ℝ} {X q : ℕ}
variable {ε : ℝ} {l : ℕ}

def residual (X : ℕ) := P X - V X

private lemma tiny_change {u v t : ℝ} (h : |u-v| ≤ 1) (hv : v ≤ 50*t) (ht : 200000 ≤ t) :
    u ≤ v+1 ∧ u ≤ 51*t := by
  constructor <;> linarith only [(abs_le.mp h).2,hv,ht]

lemma estimate_V :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
    (𝔼 x : ZMod X, V X x^2) ≤ price X + 1 ∧ (𝔼 x : ZMod X, V X x^2) ≤ 51 * log X := by
  filter_upwards [large,cap_bounds,eval_pulse 5 (by norm_num) zero_lt_one] with X H h hu
  intro _
  apply tiny_change _ h.2 H.log
  unfold price V Skew.Band.Sedge.carrier
  exact hu (f:=fun _ => 1) (Skew.Band.Sedge.pack_small H) (fun _ _ => by norm_num)

lemma residual_sq [NeZero X] (H : Large X) :
    (𝔼 x : ZMod X, residual X x ^ 2) ≤
      (log X - 2*capital X)*(𝔼 x : ZMod X, P X x) + 𝔼 x : ZMod X, V X x ^ 2 := by
  rw [mul_expect,←expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  rw [residual,Pi.sub_apply]
  linarith only [P_square x,V_on_prime H x]

lemma gain_at :
    ∀ᶠ X : ℕ in atTop, 0.48195 * log X ≤ 2*capital X - price X := by
  filter_upwards [large,Skew.Band.Sedge.pack_profit] with X H h
  exact (le_div_iff₀ (by linarith [H.log] : 0 < log X)).mp h

theorem residual_bound :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], (𝔼 x : ZMod X, residual X x^2) ≤ 0.5180505 * log X := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [large,gain_at,estimate_V,cap_bounds,
    PNT (by norm_num : (0:ℝ)<0.00000001),ht.eventually_ge_atTop 10000000] with X H hg hV hC hp hx
  change 10000000 ≤ log X at hx
  intro _
  have ht : |log X - 2*capital X| ≤ 21*log X := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hC.1,H.log]
  have he := mul_le_mul ht hp (abs_nonneg _) (by linarith [H.log])
  rw [←abs_mul] at he
  refine (residual_sq H).trans ?_
  linarith only [(abs_le.mp he).2,hg,hx,hV.1]

end
end Linnik2.Cubes.Full.Willow.Rect
end

/- SiftBudget -/
section
namespace Linnik2.Cubes.Full.Willow.Rect
open Half (raw_mass den_eq box_point box den tail_eq power_fit dilation depth blockMean stepMean block_add block_zero block_succ block_bound)
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Willow.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic)
open Linnik2.Skew.Band.Willow (smoothLength size a)
open GBLin.ShiftDisp Linnik2.Skew
variable {u : ℝ → ℝ} {t : ℝ} {X q : ℕ}
variable {ε : ℝ} {l : ℕ}

lemma base_lower (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop, 0.1264299 * log X ≤ base B X := by
  obtain ⟨C,_,h⟩ := den_cost hb
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [large,ht.eventually_ge_atTop (10000000*C)] with X H hX
  have he := (abs_le.mp (h H)).1
  rw [show size a = 0.12643 by norm_num [size,a] ] at he
  change 10000000*C ≤ log X at hX
  unfold base
  linarith only [he,hX]

def charge (B X : ℕ) (x : ZMod X) := L B X x * V X x / base B X

lemma budget [NeZero X] (hb : 0 < base B X)
    (hP : ∀ x : ZMod X, L B X x * P X x = base B X * P X x)
    (hg : (𝔼 x : ZMod X, residual X x^2) ≤ 4.09754 * base B X)
    (f : ZMod X → ℝ) :
    (𝔼 x : ZMod X, (P X x - charge B X x)*f x)^2 ≤
      4.09754 * (𝔼 x : ZMod X, rootCost B X x * f x ^ 2) := by
  have he (x : ZMod X) : (P X x - charge B X x)*f x =
      residual X x * (L B X x * f x / base B X) := by
    rw [charge,residual,Pi.sub_apply]
    field_simp
    linear_combination -f x * hP x
  simp only [he]
  refine (expect_mul_sq_le_sq_mul_sq univ (residual X) (fun x => L B X x * f x / base B X)).trans
    ((mul_le_mul_of_nonneg_right hg (expect_nonneg fun _ _ => sq_nonneg _)).trans_eq ?_)
  rw [mul_expect,mul_expect]
  refine expect_congr rfl fun x _ => ?_
  rw [rootCost]
  field_simp

theorem projected (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ f : ZMod X → ℝ,
    (𝔼 x : ZMod X, (P X x - charge B X x)*f x)^2 ≤
      4.09754 * (𝔼 x : ZMod X, rootCost B X x * f x ^ 2) := by
  filter_upwards [large,residual_bound,L_on_prime hb,base_lower hb] with X H h hP h₀
  intro _
  have hp : 0 < base B X := by linarith [H.log]
  exact budget hp hP (h.trans (by linarith only [h₀,H.log]))

end
end Linnik2.Cubes.Full.Willow.Rect
end

end

/- SedgeLinear -/
section
/- SiftApprox -/
section
namespace Linnik2.Cubes.Full.Willow.Rect
open Linnik2.Skew.Band.Mean (high)
open Half (raw_mass den_eq box_point box den tail_eq power_fit dilation depth blockMean stepMean block_add block_zero block_succ block_bound)
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Willow.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic)
open Linnik2.Skew.Band.Willow (smoothLength size a)
open GBLin.ShiftDisp Linnik2.Skew
variable {u : ℝ → ℝ} {t : ℝ} {X q : ℕ}
variable {ε : ℝ} {l : ℕ}

lemma rate_bound {T D : ℝ} (ht : 0 < T) (hd : 0.1264299*T ≤ D) : 0 ≤ T/D ∧ T/D ≤ 9 :=
  ⟨div_nonneg ht.le (by linarith),(div_le_iff₀ (by linarith)).mpr (by linarith)⟩

lemma approx_price [NeZero X] (H : Large X) (h₀ : 0.1264299*log X ≤ base B X)
    (hu : (𝔼 x : ZMod X, high u B X x.val ^ 2) ≤ (ε*0.1264299)^2/51 * log X)
    (hv : (𝔼 x : ZMod X, V X x ^ 2) ≤ 51*log X) (he : 0 < ε) :
    (𝔼 x : ZMod X, |charge B X x - rateX B X * Skew.Band.Sedge.blend 124 X u x.val|) ≤ ε := by
  have ht : 0 < log X := by linarith [H.log]
  have hd : 0 < base B X := by linarith
  have hh (x : ZMod X) :
      |charge B X x - rateX B X * Skew.Band.Sedge.blend 124 X u x.val| =
        |high u B X x.val| * |V X x| / base B X := by
    rw [←abs_mul,← abs_of_pos hd,←abs_div]
    congr 1
    simp only [charge,rateX,Skew.Band.Sedge.blend,Skew.Band.Willow.Mean.normalize,tagged,high,V,L,Int.natAbs_natCast]
    field_simp
  simp only [hh,←expect_div]
  rw [div_le_iff₀ hd]
  apply le_of_sq_le_sq _ (by positivity)
  refine (expect_mul_sq_le_sq_mul_sq univ _ _).trans ?_
  simp only [sq_abs]
  refine (mul_le_mul hu hv (expect_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
  calc
    _ = (ε*(0.1264299*log X))^2 := by ring
    _ ≤ _ := by gcongr

theorem approx_charge (he : 0 < ε) :
    ∃ u : ℝ → ℝ, Shape u ∧ ∀ B : ℕ, 0 < B → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      0 ≤ rateX B X ∧ rateX B X ≤ 9 ∧
      (𝔼 x : ZMod X, |charge B X x - rateX B X * Skew.Band.Sedge.blend 124 X u x.val|) ≤ ε := by
  obtain ⟨u,hu,h⟩ := approximation (show 0 < (ε*0.1264299)^2/51 by positivity)
  refine ⟨u,hu,?_⟩
  intro B hb
  filter_upwards [large,base_lower hb,h B hb,estimate_V] with X H h₀ ha hv
  intro _
  have hx := rate_bound (by linarith [H.log] : 0 < log X) h₀
  exact ⟨hx.1,hx.2,approx_price H h₀ ha hv.2 he⟩

end
end Linnik2.Cubes.Full.Willow.Rect
end

/- SiftJump -/
section
namespace Linnik2.Cubes.Full.Willow.Rect
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (raw_mass den_eq box_point box den tail_eq power_fit dilation depth blockMean stepMean block_add block_zero block_succ block_bound)
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Willow.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic)
open Linnik2.Skew.Band.Willow (smoothLength size a)
open GBLin.ShiftDisp Linnik2.Skew
variable {u : ℝ → ℝ} {t : ℝ} {X q : ℕ}
variable {ε : ℝ} {l : ℕ}
variable {d K T : ℕ} {c : ℤ}

theorem jump_test (hd : 0 < d) (hc : c ≠ 0) (he : 0 < ε) :
    ∃ K : ℕ, ∀ B : ℕ, 0 < B → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {T : ℕ}
      {g : ZMod X → ℝ} {R : ℝ}, T ∣ X → covers K T → Centered T g →
      0 ≤ R → (∀ x, |g x| ≤ R) →
      |𝔼 x : ZMod X, charge B X x * jumpMean (jump d c X) g x| ≤ ε*R := by
  have hh : 0 < ε/10 := by positivity
  obtain ⟨u,hu,h⟩ := approx_charge hh
  obtain ⟨K,hk⟩ := Skew.Band.Sedge.blend_test hu hd hc hh
  refine ⟨K,?_⟩
  intro B hb
  filter_upwards [h B hb,hk,(span_grows hd).eventually_ge_atTop 1] with X hX h₀ h₁
  intro _ T g R ht hK h₂ hR hg
  let : NeZero (span d X) := ⟨by omega⟩
  refine (mean_error hR (jump_bound (d:=d) c hg) hX.2.2).trans ?_
  simp only [mul_assoc (rateX B X),←mul_expect,abs_mul,abs_of_nonneg hX.1]
  exact (add_le_add le_rfl (mul_le_mul hX.2.1 (h₀ ht hK h₂ hR hg) (abs_nonneg _)
    (by norm_num))).trans_eq (by ring)

end
end Linnik2.Cubes.Full.Willow.Rect
end

/- SiftConsecutive -/
section
namespace Linnik2.Cubes.Full.Willow.Rect
open Linnik2.Skew.Band.Mean (bits march span span_grows)
open Half (raw_mass den_eq box_point box den tail_eq power_fit dilation depth blockMean stepMean block_add block_zero block_succ block_bound)
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Willow.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}

theorem consecutive (hm : 20 ≤ m) (hh : 0 < h) (he : 0 < ε) :
    ∃ K : ℕ, ∀ B : ℕ, 0 < B → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {T : ℕ}
      {g : ZMod X → ℝ} {R : ℝ}, T ∣ X → covers K T → Centered T g →
      0 ≤ R → (∀ x, |g x| ≤ R) →
      |𝔼 x : ZMod X, charge B X x * blockMean (span 1 X) m h g x| ≤ ε*R := by
  have h₀ : -(h:ℤ)*2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by positivity)) (by decide)
  obtain ⟨K,hK⟩ := jump_test (d:=1) zero_lt_one h₀ he
  refine ⟨K,?_⟩
  intro B hB
  filter_upwards [hK B hB,(span_grows zero_lt_one).eventually_ge_atTop 1] with X hX h₁
  intro _ T g R ht hc h₂ hR hg
  let : NeZero (span 1 X) := ⟨by omega⟩
  rw [block_twenty hm]
  exact hX ht hc (center_block _ _ _ h₂) hR (block_bound _ _ hg)

end
end Linnik2.Cubes.Full.Willow.Rect
end

end

/- SedgePrice -/
section
namespace Linnik2.Cubes.Full.Willow.Rect
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R ε : ℝ}

open Half (blockMean block_bound test train test_bound close_block changed_pair pair_close)
variable {j T : ℕ} {a : J → ℕ} {f g : Dom n N → ℝ}

open Half (mixed_eval line_sum mixed_square combine_price)
theorem priced_linear (hk : 20 ≤ k) (ha : ∀ i, 0 < a i) (he : 0 < ε) :
    ∃ K : ℕ, ∀ B : ℕ, 0 < B → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {T : ℕ},
      T ∣ X → covers K T →
      ∀ u : J → ZMod X → ℝ, (∀ i, Centered T (u i)) → (∀ i x, |u i x| ≤ 1) →
      |𝔼 x : ZMod X, charge B X x * train k a u x| ≤ (Fintype.card J:ℝ)*ε := by
  choose t h using fun i => consecutive hk (ha i) he
  refine ⟨∑ i, t i,?_⟩
  intro B hb
  filter_upwards [eventually_all.mpr (fun i => h i B hb)] with X hX
  intro _ T ht hT u hu h₁
  refine mixed_eval (f:=fun i => test X k (a i) (u i)) ?_
  intro i
  have h₂ : covers (t i) T := fun q hq => hT q (Icc_subset_Icc le_rfl (line_sum t i) hq)
  exact (hX i ht h₂ (hu i) zero_le_one (h₁ i)).trans_eq (mul_one ε)

end
end Linnik2.Cubes.Full.Willow.Rect

end

/- SedgeRelease -/
section
namespace Linnik2.Cubes.Full.Willow.Rect
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

open Linnik2.Skew.Band.Willow Linnik2.Skew.Band.Willow.Mean
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R ε : ℝ}

open Half (Invariant center_cancel delta_center center_energy duplicate modulus
  wheelWeight omega_eq half_ok modulus_all double_train average_inv class_le train_bound
  weight_inv train)
variable {T : ℕ} {f : ZMod X → ℝ} {a : J → ℕ}

lemma release [NeZero X] {p w : ZMod X → ℝ} (hw : Invariant T w) (h₀ : ∀ x, 0 ≤ w x)
    (hf : |𝔼 x, (p x-w x)*Skew.Band.Mean.avgClass T f x| ≤ ε)
    (hc : 2 * (𝔼 x, p x*Half.delta T f x) ≤ 4.09754 + (𝔼 x, w x*Half.delta T f x^2) + ε) :
    2 * (𝔼 x, (p x-w x)*f x) ≤ 4.09754 + (𝔼 x, w x*f x^2) + 3*ε := by
  have hh : (𝔼 x, (p x-w x)*f x) =
      (𝔼 x, (p x-w x)*Skew.Band.Mean.avgClass T f x) +
      (𝔼 x, p x * Half.delta T f x) - (𝔼 x, w x * Half.delta T f x) := by
    rw [←expect_add_distrib,←expect_sub_distrib]
    exact expect_congr rfl fun x _ => by rw [Half.delta];ring
  rw [hh,center_cancel hw (delta_center _ _)]
  linarith only [(abs_le.mp hf).2,hc,center_energy hw h₀ f]

end
end Linnik2.Cubes.Full.Willow.Rect

end

/- SpateLabel -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

variable {t : ZMod q}

def line (t : ZMod q) (h u : ℕ) := probe ((h:ZMod q)*t) u

lemma line_mul (t : ZMod q) (h : ℕ) {u : ℕ} (hu : u ∈ unitsUp M q) :
    line t h u * u = (h:ZMod q)*t := by
  rw [line,probe,mul_assoc,mul_comm _ (u:ZMod q),ZMod.coe_mul_inv_eq_one u (mem_filter.mp hu).2,mul_one]

lemma small_inj (ht : M*H < addOrderOf t) {a b : ℕ} (ha : a ≤ M*H)
    (hb : b ≤ M*H) (hh : (a:ZMod q)*t = (b:ZMod q)*t) : a = b := by
  have imp (u v : ℕ) (h : u ≤ M*H) (e : (u:ZMod q)*t = (v:ZMod q)*t) : u ≤ v := by
    by_contra! he
    have hd : addOrderOf t ∣ u-v := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero,nsmul_eq_mul,Nat.cast_sub he.le,sub_mul,e,sub_self]
    exact ht.not_ge ((Nat.le_of_dvd (Nat.sub_pos_of_lt he) hd).trans ((Nat.sub_le _ _).trans h))
  exact le_antisymm (imp a b ha hh) (imp b a hb hh.symm)

lemma collide (ht : M*H < addOrderOf t) {j l i r : ℕ}
    (hj : j ∈ Icc 1 H) (hl : l ∈ Icc 1 H)
    (hi : i ∈ unitsUp M q) (hr : r ∈ unitsUp M q)
    (he : line t j i = line t l r) : r*j = i*l := by
  have ha := Nat.mul_le_mul (mem_Icc.mp (mem_filter.mp hr).1).2 (mem_Icc.mp hj).2
  have hb := Nat.mul_le_mul (mem_Icc.mp (mem_filter.mp hi).1).2 (mem_Icc.mp hl).2
  refine small_inj ht ha hb ?_
  rw [Nat.cast_mul,Nat.cast_mul,mul_assoc,mul_assoc,←line_mul t j hi,←line_mul t l hr,he]
  ring

end
end Linnik2.Rill.Spate

end

/- SpateCross -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

variable {t : ZMod q}

def patch (H : ℕ) (P : Finset ℕ) := Icc 1 H ×ˢ P

def tag (t : ZMod q) (w : ℕ × ℕ) := line t w.1 w.2

def pairs (H : ℕ) (P : Finset ℕ) (t : ZMod q) :=
  (patch H P ×ˢ patch H P).filter fun w => tag t w.1 = tag t w.2

def ends (w : (ℕ × ℕ) × (ℕ × ℕ)) := (w.1.1,w.2.2)

lemma ends_in : Set.MapsTo ends (pairs H P t) (patch H P) := by
  rintro ⟨⟨j,i⟩,l,r⟩ hw
  simp only [pairs,patch,mem_filter,mem_product,SetLike.mem_coe] at hw
  exact mem_product.mpr ⟨hw.1.1.1,hw.1.2.2⟩

lemma cross_eq (hp : P ⊆ unitsUp M q) (ht : M*H < addOrderOf t)
    {w : (ℕ × ℕ) × (ℕ × ℕ)} (hw : w ∈ pairs H P t) :
    (ends w).2*(ends w).1 = w.1.2*w.2.1 := by
  simp only [pairs,patch,mem_filter,mem_product] at hw
  exact collide ht hw.1.1.1 hw.1.2.1 (hp hw.1.1.2) (hp hw.1.2.2) hw.2

lemma cross_le (hp : P ⊆ unitsUp M q) (ht : M*H < addOrderOf t)
    (e : ℕ × ℕ) :
    ((pairs H P t).filter fun w => ends w = e).card ≤ (e.2*e.1).divisors.card := by
  apply card_le_card_of_injOn (fun w => w.1.2)
  · intro w hw
    obtain ⟨ha,hb⟩ := mem_filter.mp hw
    rw [←hb,cross_eq hp ht ha]
    simp only [pairs,patch,mem_filter,mem_product] at ha
    exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,(Nat.mul_pos
      (mem_Icc.mp (mem_filter.mp (hp ha.1.1.2)).1).1 (mem_Icc.mp ha.1.2.1).1).ne'⟩
  intro a ha b hb he
  obtain ⟨ha,ha'⟩ := mem_filter.mp ha
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  have hd := ha'.trans hb'.symm
  have hc := (cross_eq hp ht ha).symm.trans ((congrArg (fun f : ℕ × ℕ => f.2*f.1)
    hd).trans (cross_eq hp ht hb))
  simp only [pairs,patch,mem_filter,mem_product] at ha
  change a.1.2 = b.1.2 at he
  rw [←he] at hc
  have h₁ := congrArg Prod.fst hd
  have h₂ := congrArg Prod.snd hd
  exact Prod.ext (Prod.ext h₁ he)
    (Prod.ext (Nat.eq_of_mul_eq_mul_left
      (mem_Icc.mp (mem_filter.mp (hp ha.1.1.2)).1).1 hc) h₂)

end
end Linnik2.Rill.Spate

end

/- SpatePair -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

variable {t : ZMod q}

lemma pairs_bound (hp : P ⊆ unitsUp M q) (ht : M*H < addOrderOf t)
    (hd : ∀ d ∈ Icc 1 (M*H), (d.divisors.card : ℝ) ≤ D) :
    ((pairs H P t).card : ℝ) ≤ (patch H P).card * D := by
  have he := sum_fiberwise_of_maps_to (ends_in (t:=t) (H:=H) (P:=P)) (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  rw [← he]
  refine (sum_le_sum fun e (h : e ∈ patch H P) => ?_).trans_eq
    (show ∑ _e ∈ patch H P, D = (patch H P).card * D by simp)
  obtain ⟨hj,hi⟩ := mem_product.mp h
  obtain ⟨hi1,hi2⟩ := mem_Icc.mp (mem_filter.mp (hp hi)).1
  obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
  exact le_trans (Nat.cast_le.mpr (cross_le hp ht e))
    (hd _ (mem_Icc.mpr ⟨Nat.mul_pos hi1 hj1,Nat.mul_le_mul hi2 hj2⟩))

variable {I J : Type*} [Fintype J] [DecidableEq J]

def freq (E : Finset I) (z : I → J) (j : J) := ((E.filter fun i => z i = j).card : ℝ)

lemma collect (E : Finset I) (z : I → J) (f : J → ℝ) :
    ∑ i ∈ E, f (z i) = ∑ j, freq E z j * f j := by
  have hm : Set.MapsTo z E (univ : Finset J) := fun i _ => mem_univ _
  rw [←sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun j _ => ?_
  rw [show (∑ i ∈ E.filter (fun i => z i = j), f (z i)) =
    ∑ _i ∈ E.filter (fun i => z i = j), f j from
    sum_congr rfl fun _ hi => congrArg _ (mem_filter.mp hi).2]
  rw [sum_const,nsmul_eq_mul]
  rfl

lemma pairs_eq (E : Finset I) (z : I → J) :
    ∑ j, freq E z j ^ 2 =
    (((E ×ˢ E).filter fun w => z w.1 = z w.2).card : ℝ) := by
  simp_rw [sq]
  rw [←collect E z (freq E z),natCast_card_filter,sum_product]
  refine sum_congr rfl fun i _ => ?_
  simp [freq,eq_comm]

end
end Linnik2.Rill.Spate

end

/- SpateMoment -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

variable [NeZero q] {t : ZMod q}

lemma lifted (hp : P ⊆ unitsUp M q) (ht : M*H < addOrderOf t)
    (hd : ∀ d ∈ Icc 1 (M*H), (d.divisors.card : ℝ) ≤ D)
    (f : ZMod q → ℝ) (hf : ∀ j, 0 ≤ f j) :
    (∑ i ∈ patch H P, f (tag t i))^12 ≤
      ((patch H P).card : ℝ)^11 * D * ∑ j, f j ^ 12 := by
  let W := patch H P
  have hh := holder W (fun i => f (tag t i)) (fun i _ => hf _) (by decide : 1 ≤ 6)
  have cs := sum_mul_sq_le_sq_mul_sq univ (freq W (tag t)) (fun j => (f j)^6)
  rw [pairs_eq,←collect W (tag t)] at cs
  simp only [←pow_mul,show 6*2=12 by decide] at cs
  rw [show 12 = 6*2 by decide,pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg (sum_nonneg fun i _ => hf _) _) hh 2).trans ?_
  rw [mul_pow]
  have hc : ((pairs H P t).card : ℝ) ≤ W.card*D := pairs_bound hp ht hd
  refine (mul_le_mul_of_nonneg_left (cs.trans (mul_le_mul_of_nonneg_right hc
    (by positivity))) (by positivity)).trans_eq ?_
  change ((W.card:ℝ)^(6-1))^2 * (W.card*D*∑ j, f j^12) = _
  simp only [W]
  norm_num
  ring

def score (P S : Finset ℕ) (H : ℕ) (t : ZMod q) :=
  ∑ j ∈ Icc 1 H, batch P S (grid q ((j:ZMod q)*t))

theorem scored (hp : P ⊆ unitsUp M q) (hs : S ⊆ unitsUp M q)
    (ht : M*H < addOrderOf t)
    (hd : ∀ d ∈ Icc 1 (M*H), (d.divisors.card : ℝ) ≤ D) (hD : 0 ≤ D) :
    score P S H t ^ 12 ≤ ((H:ℝ)*P.card)^11 * D * (q * mass M q 6) := by
  let b := fun v : ℕ => if v ∈ S then (1:ℂ) else 0
  have hb : Small M q b := by
    refine ⟨fun i _ => ?_,fun i _ h => ?_⟩
    · unfold b
      split <;> simp
    · exact (mem_filter.mp (hs (show i ∈ S from by simpa [b] using h))).2
  let F := fun z : ZMod q => ‖word M b z‖
  have he : score P S H t = ∑ i ∈ patch H P, F (tag t i) := by
    have ha : S ⊆ Icc 1 M := hs.trans (filter_subset _ _)
    simp only [score,batch,patch,sum_product,F,tag,line,word,b,ite_mul,one_mul,
      zero_mul,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ha,grid]
  rw [he]
  refine (lifted hp ht hd F (fun _ => norm_nonneg _)).trans ?_
  simp only [patch,card_product,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (hb.moment 6) (by positivity)

end
end Linnik2.Rill.Spate

end

/- SpateChord -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

lemma tone_add (x y : ℝ) : unitExp (x+y) = unitExp x * unitExp y :=
  Dwork.Tau.Mean.Geom.expo_add _ _

lemma norm_tone (x : ℝ) : ‖unitExp x‖ = 1 :=
  Dwork.Tau.Mean.Geom.norm_expo _

lemma tone_zero : unitExp 0 = 1 := by simp [unitExp]

lemma tone_nat (j : ℕ) (x : ℝ) :
    unitExp (j*x) = unitExp x ^ j := by
  induction j with
  | zero => simp [tone_zero]
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,tone_add,ih,pow_succ]

lemma tone_int (a : ℤ) : unitExp a = 1 := by
  rw [unitExp,Complex.ofReal_intCast]
  convert Complex.exp_int_mul_two_pi_mul_I a using 2
  ring

lemma tone_gap (x : ℝ) : ∃ a : ℤ, 4 * |x-a| ≤ ‖unitExp x - 1‖ := by
  let a := ⌊x+1/2⌋
  have ha : |x-a| ≤ 1/2 := abs_le.mpr ⟨by
    linarith [show (a:ℝ) ≤ x+1/2 by exact Int.floor_le _],
    by linarith [show x+1/2 < (a:ℝ)+1 by exact Int.lt_floor_add_one _]⟩
  have he : unitExp x = unitExp (x-a) := by
    conv => lhs; rw [←sub_add_cancel x (a:ℝ),tone_add,tone_int,mul_one]
  refine ⟨a,?_⟩
  have hx := Skew.Prefix.arc_chord ha
  rw [he,unitExp]
  convert hx using 4
  push_cast
  ring

def drum (H : ℕ) (x : ℝ) := ∑ j ∈ Icc 1 H, unitExp (j*x)

lemma drum_mul (H : ℕ) (x : ℝ) : drum H x * (unitExp x-1) = unitExp (H*x+x)-unitExp x := by
  rw [drum,show Icc 1 H = (range H).image (· + 1) by
    ext i
    simp only [mem_Icc,mem_image,mem_range]
    constructor
    · intro hh; exact ⟨i-1, by omega⟩
    rintro ⟨j,hj,he⟩
    omega,sum_image (by exact (add_left_injective 1).injOn)]
  simp only [tone_nat,pow_succ]
  rw [←sum_mul,mul_right_comm,geom_sum_mul,tone_add,tone_nat,sub_mul,one_mul]

end
end Linnik2.Rill.Spate

end

/- SpateGram -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

variable {I : Type*}

def ray (E : Finset I) (f : I → ℝ) (h : ℕ) := ∑ j ∈ E, unitExp (h * f j)

def wave (N : ℕ) (c : ℕ → ℝ) (x : ℝ) := ∑ j ∈ range N, (c j:ℂ) * unitExp (j*x)

def gain (N : ℕ) (c : ℕ → ℝ) := ∑ j ∈ range N, (c j)^2

lemma u_sub (x y : ℝ) : unitExp x * conj (unitExp y) = unitExp (x-y) := by
  rw [unitExp,unitExp,unitExp,←Complex.exp_conj,←Complex.exp_add]
  congr 1
  simp [map_ofNat]
  ring

lemma wave_sq (N : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    ‖wave N c x‖^2 =
      ∑ i ∈ range N, ∑ j ∈ range N, c i*c j*(unitExp (i*x - j*x)).re := by
  have he : (↑(‖wave N c x‖^2):ℂ) =
      ∑ i ∈ range N, ∑ j ∈ range N,
        ((c i*c j:ℝ):ℂ)*unitExp (i*x - j*x) := by
    rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj,wave,map_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul,Complex.conj_ofReal,Complex.ofReal_mul,←u_sub]
    ring
  simpa only [Complex.ofReal_re,Complex.re_sum,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero] using congrArg Complex.re he

lemma waves (E : Finset I) (f : I → ℝ) (N : ℕ) (c : ℕ → ℝ) :
    ∑ z ∈ E, ‖wave N c (f z)‖^2 =
      ∑ i ∈ range N, ∑ j ∈ range N, c i*c j*(ray E f (i-j+(j-i))).re := by
  simp_rw [wave_sq]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [ray,Complex.re_sum,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rcases le_total j i with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.add_zero,Nat.cast_sub h,sub_mul]
  rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,sub_mul,
    show unitExp (j*f z-i*f z)=conj (unitExp (i*f z-j*f z)) by
      rw [unitExp,unitExp,←Complex.exp_conj]
      congr 1
      simp [map_ofNat]
      ring,Complex.conj_re]

end
end Linnik2.Rill.Spate

end

/- SpateRow -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

lemma row (z : ℕ → ℝ) (hz : z 0 = 0) (hi : a ∈ range (N+1)) :
    ∑ b ∈ range (N+1), |z (a-b+(b-a))| ≤ 2 * ∑ h ∈ Icc 1 N, |z h| := by
  let W := fun b => a-b+(b-a)
  have h : ∀ E ⊆ range (N+1), Set.InjOn W E →
      ∑ b ∈ E, |z (W b)| ≤ ∑ h ∈ Icc 1 N, |z h| := by
    intro E he hj
    have hd : Icc 0 N = insert 0 (Icc 1 N) := by
      ext n
      simp only [mem_insert,mem_Icc]
      omega
    refine le_trans (b:=∑ v ∈ Icc 0 N, |z v|) ?_ (by rw [hd,sum_insert (by simp),hz,abs_zero,zero_add])
    refine sum_le_sum_of_injOn W hj ?_ (fun _ _ => le_rfl) (fun _ _ _ => abs_nonneg _)
    intro k hk
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hk
    have := mem_range.mp hi
    have := mem_range.mp (he hb)
    apply mem_Icc.mpr
    unfold W
    omega
  rw [←sum_filter_add_sum_filter_not _ (fun b => a < b),two_mul]
  refine add_le_add (h _ (filter_subset _ _) ?_) (h _ (filter_subset _ _) ?_)
  · intro b hb d hd he
    have := (mem_filter.mp hb).2
    have := (mem_filter.mp hd).2
    unfold W at he
    omega
  · intro b hb d hd he
    have := (mem_filter.mp hb).2
    have := (mem_filter.mp hd).2
    unfold W at he
    omega

lemma schur (N : ℕ) (c : ℕ → ℝ) (z : ℕ → ℝ) (hz : z 0 = 0) :
    |∑ i ∈ range (N+1), ∑ j ∈ range (N+1), c i*c j*z (i-j+(j-i))| ≤
      gain (N+1) c * (2 * ∑ h ∈ Icc 1 N, |z h|) := by
  let F := fun i j => (c i)^2 * |z (i-j+(j-i))|
  let E := range (N+1)
  have ht : (∑ i ∈ E, ∑ j ∈ E, F i j) ≤ gain (N+1) c * (2 * ∑ h ∈ Icc 1 N, |z h|) := by
    rw [gain,sum_mul]
    refine sum_le_sum fun i hi => ?_
    unfold F
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (row z hz hi) (sq_nonneg _)
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  refine le_trans (b:=∑ i ∈ E, ∑ j ∈ E, (F i j + F j i)/2) (sum_le_sum fun i _ => ?_) ?_
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    simp only [F,abs_mul]
    rw [add_comm (j-i) (i-j),←add_mul,mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (by
      nlinarith [sq_nonneg (|c i|-|c j|),sq_abs (c i),sq_abs (c j)]) (abs_nonneg _)
  simp only [←sum_div,sum_add_distrib]
  rw [sum_comm (f:=fun i j => F j i)]
  linarith

end
end Linnik2.Rill.Spate

end

/- SpateEnergy -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

variable {I : Type*}

def noise (E : Finset I) (f : I → ℝ) (N : ℕ) :=
  ∑ h ∈ Icc 1 N, ‖ray E f h‖

theorem energy (E : Finset I) (f : I → ℝ) (N : ℕ) (c : ℕ → ℝ) :
    |(∑ i ∈ E, ‖wave (N+1) c (f i)‖^2) - E.card * gain (N+1) c| ≤
      gain (N+1) c * (2 * noise E f N) := by
  let z := fun i => (ray E f i).re - if i=0 then (E.card:ℝ) else 0
  have he : z 0 = 0 := by simp [z,ray,unitExp]
  have hd (i j : ℕ) :
      c i*c j*z (i-j+(j-i)) =
      c i*c j*(ray E f (i-j+(j-i))).re - if j=i then E.card*(c i)^2 else 0 := by
    simp only [z,mul_sub,show i-j+(j-i)=0 ↔ j=i by omega]
    by_cases h : j=i
    · simp [h]
      ring
    simp [h]
  rw [waves]
  have hs := schur N c z he
  simp only [hd,sum_sub_distrib,sum_ite_eq'] at hs
  have hu : ∑ i ∈ range (N+1), (if i ∈ range (N+1) then (E.card:ℝ)*(c i)^2 else 0) =
      E.card * gain (N+1) c := by
    rw [gain,mul_sum]
    exact sum_congr rfl fun _ hi => ite_eq_left hi
  rw [hu] at hs
  refine hs.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (by unfold gain; positivity))
  refine sum_le_sum fun i hi => ?_
  unfold z
  rw [ite_eq_right (show i ≠ 0 by have := (mem_Icc.mp hi).1; omega),sub_zero]
  exact Complex.abs_re_le_norm _

end
end Linnik2.Rill.Spate

end

/- SpateBeam -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

def chord (k H : ℕ) (j : ℕ) := freq (box (Fin k) H) (fun w => ∑ i, w i) j

lemma in_band (k H : ℕ) :
    Set.MapsTo (fun w : Fin k → ℕ => ∑ i, w i) (box (Fin k) H)
      (range (k*H+1)) := by
  intro w hw
  exact mem_range.mpr (Nat.lt_succ_of_le (by
    simpa using sum_le_sum (s:=univ) (f:=w) (g:=fun _ => H)
      (fun i _ => (box_mem.mp hw i).2)))

lemma total (k H : ℕ) :
    ∑ i ∈ range (k*H+1), chord k H i = (H:ℝ)^k := by
  have he := sum_fiberwise_of_maps_to (in_band k H) (fun _ => (1:ℝ))
  simpa only [sum_const,nsmul_eq_mul,mul_one,box_card,Fintype.card_fin,
    Nat.cast_pow,chord,freq] using he

lemma prod_tone {I : Type*} (w : I → ℕ) (E : Finset I) (x : ℝ) :
    unitExp ((↑(∑ i ∈ E, w i):ℝ)*x) = ∏ i ∈ E, unitExp (w i * x) := by
  induction E using Finset.induction_on with
  | empty => simp [tone_zero]
  | @insert a E ha ih =>
    rw [sum_insert ha,prod_insert ha,Nat.cast_add,add_mul,tone_add,ih]

lemma beam (k H : ℕ) (x : ℝ) :
    wave (k*H+1) (chord k H) x = drum H x ^ k := by
  have ha := box_sum (M:=H) (fun (_ : Fin k) j => unitExp (j*x))
  simp only [prod_const,card_univ,Fintype.card_fin,←prod_tone] at ha
  unfold drum
  rw [←ha,←sum_fiberwise_of_maps_to (in_band k H)]
  refine sum_congr rfl fun j _ => ?_
  rw [show (∑ w ∈ (box (Fin k) H).filter (fun w => (∑ i, w i) = j),
      unitExp (↑(∑ i, w i)*x)) =
    ∑ _w ∈ (box (Fin k) H).filter (fun w => (∑ i, w i) = j), unitExp (j*x)
    from sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2] ]
  simp [chord,freq]

lemma strength (k H : ℕ) :
    (H:ℝ)^(2*k) ≤ (↑(k*H+1):ℝ) * gain (k*H+1) (chord k H) := by
  rw [mul_comm 2,pow_mul,←total]
  simpa [gain] using sq_sum_le_card_mul_sum_sq (s:=range (k*H+1)) (f:=chord k H)

end
end Linnik2.Rill.Spate

end

/- SpateCancel -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

variable {I : Type*}

lemma no_alias {x : ℝ} (ha : 0 < x) (hb : x < 1) : unitExp x ≠ 1 := by
  intro he
  obtain ⟨j,hj⟩ := tone_gap x
  rw [he,sub_self,norm_zero] at hj
  have hz : x = j := sub_eq_zero.mp (abs_eq_zero.mp (by linarith [abs_nonneg (x-j)]))
  have h₀ : (0:ℝ) < j := hz ▸ ha
  have h₁ : (j:ℝ) < 1 := hz ▸ hb
  have h₂ : 0 < j := by exact_mod_cast h₀
  have h₃ : j < 1 := by exact_mod_cast h₁
  omega

lemma ray_shift (E : Finset I) (f : I → ℝ) (h : ℕ) (x : ℝ) :
    ray E (fun j => f j + x) h = ray E f h * unitExp (h*x) := by
  unfold ray
  simp only [mul_add,tone_add,sum_mul]

lemma pure {h N : ℕ} (hh : h ∈ Icc 1 N) :
    ray (range (N+1)) (fun j : ℕ => (j:ℝ)/(↑(N+1):ℝ)) h = 0 := by
  let M := N+1
  let x := (h:ℝ)/M
  have hm : (0:ℝ) < M := by unfold M; positivity
  have ha : 0 < x := div_pos (Nat.cast_pos.mpr (mem_Icc.mp hh).1) hm
  have hb : x < 1 := (div_lt_one hm).mpr
    (Nat.cast_lt.mpr (Nat.lt_succ_of_le (mem_Icc.mp hh).2))
  have he : unitExp x ^ M = 1 := by
    rw [←tone_nat,show (M:ℝ)*x = (↑(h:ℤ):ℝ) by
      rw [Int.cast_natCast]
      exact mul_div_cancel₀ _ hm.ne']
    exact tone_int _
  have hi (j : ℕ) : (h:ℝ)*(j/(M:ℝ)) = j*x := by unfold x; ring
  change ∑ j ∈ range M, unitExp ((h:ℝ)*(j/(M:ℝ))) = 0
  simp_rw [hi,tone_nat]
  exact (mul_eq_zero.mp ((geom_sum_mul (unitExp x) M).trans (sub_eq_zero.mpr he))).resolve_right
    (sub_ne_zero.mpr (no_alias ha hb))

lemma quiet (N : ℕ) (x : ℝ) :
    noise (range (N+1)) (fun j : ℕ => (j:ℝ)/(↑(N+1):ℝ)+x) N = 0 := by
  refine sum_eq_zero fun h hh => ?_
  rw [ray_shift,pure hh,zero_mul,norm_zero]

end
end Linnik2.Rill.Spate

end

/- SpateKernel -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

def period (k H : ℕ) := k*H+1
def pitch (k H j : ℕ) := (j:ℝ)/period k H
def base (k H : ℕ) := gain (period k H) (chord k H)
def ker (k H : ℕ) (x : ℝ) := ‖drum H x‖^(2*k) / base k H

lemma per_pos (k H : ℕ) : (0:ℝ) < period k H := by unfold period; positivity

lemma base_pos (k : ℕ) (hh : 1 ≤ H) : 0 < base k H := by
  have h : (0:ℝ) < H := Nat.cast_pos.mpr hh
  exact pos_of_mul_pos_right (lt_of_lt_of_le (pow_pos h _) (strength k H)) (by positivity)

lemma ker_nn (k H : ℕ) (x : ℝ) : 0 ≤ ker k H x := by
  unfold ker base gain
  positivity

theorem sound {I : Type*} (E : Finset I) (f : I → ℝ) (k : ℕ) (hh : 1 ≤ H) :
    |(∑ i ∈ E, ker k H (f i)) - E.card| ≤ 2 * noise E f (k*H) := by
  have hb := base_pos k hh
  have he := energy E f (k*H) (chord k H)
  simp only [beam,norm_pow,←pow_mul,mul_comm k 2] at he
  unfold ker
  rw [←sum_div,div_sub' hb.ne',abs_div,abs_of_pos hb,div_le_iff₀ hb,mul_comm _ (base k H)]
  rw [mul_comm (base k H) (E.card:ℝ)]
  exact he

lemma tune (k : ℕ) (hh : 1 ≤ H) (x : ℝ) :
    ∑ j ∈ range (period k H), ker k H (x + pitch k H j) = period k H := by
  have h := sound (range (period k H)) (fun j => pitch k H j + x) k hh
  unfold pitch period at h
  rw [quiet,mul_zero,card_range] at h
  simpa only [add_comm x,pitch,period] using (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _))))

lemma drift {I : Type*} (E : Finset I) (f : I → ℝ) (k : ℕ) (hh : 1 ≤ H) (x : ℝ) :
    |(∑ i ∈ E, ker k H (f i+x)) - E.card| ≤ 2 * noise E f (k*H) := by
  refine (sound E (fun i => f i+x) k hh).trans ?_
  simp only [noise,ray_shift,norm_mul,norm_tone,mul_one,le_refl]

end
end Linnik2.Rill.Spate

end

/- SpateTail -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

lemma drum_small (hh : 1 ≤ H) (ht : 0 < T) {x : ℝ}
    (hd : ¬∃ j : ℤ, |x-j| ≤ T/H) : ‖drum H x‖ ≤ H/T := by
  obtain ⟨j,hj⟩ := tone_gap x
  have hp : 0 < (H:ℝ) := Nat.cast_pos.mpr hh
  have he := lt_of_not_ge (fun h => hd ⟨j,h⟩)
  have ht' := (div_lt_iff₀ hp).mp he
  have hc : ‖drum H x‖ * ‖unitExp x - 1‖ ≤ 2 := by
    rw [←norm_mul,drum_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_tone,norm_tone]
    norm_num
  rw [le_div_iff₀ ht]
  have hr : ‖drum H x‖*|x-j| ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hj (norm_nonneg (drum H x))]
  exact (mul_le_mul_of_nonneg_left ht'.le (norm_nonneg _)).trans (by
    rw [←mul_assoc]
    exact mul_le_of_le_one_left hp.le hr)

lemma tail (k : ℕ) (hh : 1 ≤ H) (ht : 0 < T) {x : ℝ}
    (hd : ¬∃ j : ℤ, |x-j| ≤ T/H) : ker k H x ≤ period k H / T^(2*k) := by
  rw [ker,div_le_iff₀ (base_pos k hh),div_mul_eq_mul_div]
  refine (pow_le_pow_left₀ (norm_nonneg _) (drum_small hh ht hd) _).trans ?_
  rw [div_pow]
  exact div_le_div_of_nonneg_right (strength k H) (by positivity)

end
end Linnik2.Rill.Spate

end

/- SpateFloor -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

def arc (a b z : ℝ) := (↑⌊z+b⌋:ℝ) - ↑⌊z+a⌋

lemma arc_zero (a b z : ℝ) :
    arc a b z = (b-a) + saw (z+a)-saw (z+b) := by
  simp only [arc,saw,Int.fract]
  ring

lemma arc_le (a b z : ℝ) : arc a b z ≤ b-a+1 := by
  unfold arc
  linarith [Int.floor_le (z+b),Int.lt_floor_add_one (z+a)]

lemma arc_rev (a b z : ℝ) : arc b a z = -arc a b z := by unfold arc; ring

lemma arc_near {a b c d z y l : ℝ} (h : ∃ j : ℤ, |z-y-j| ≤ l)
    (ha : c+l ≤ a) (hb : b+l ≤ d) : arc a b z ≤ arc c d y := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨h₁,h₂⟩ := abs_le.mp hj
  have he := Int.floor_mono (show z+b ≤ y+d+(j:ℝ) by linarith)
  have hf := Int.floor_mono (show y+c+(j:ℝ) ≤ z+a by linarith)
  rw [Int.floor_add_intCast] at he hf
  unfold arc
  exact_mod_cast (show ⌊z+b⌋-⌊z+a⌋ ≤ ⌊y+d⌋-⌊y+c⌋ by omega)

lemma back {x y : ℝ} (hy : 0 ≤ y) (hy' : y < 1) :
    (↑⌊-y+x⌋:ℝ) = (↑⌊x⌋:ℝ) - 1 + if y ≤ Int.fract x then 1 else 0 := by
  have hl := Int.floor_le x
  have hr := Int.lt_floor_add_one x
  unfold Int.fract
  split
  · rw [Int.floor_eq_iff.mpr (show (⌊x⌋:ℝ) ≤ -y+x ∧ -y+x < (⌊x⌋:ℝ)+1 from
      ⟨by linarith,by linarith⟩)]
    ring
  · have he : ⌊-y+x⌋ = ⌊x⌋ - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [he]
    push_cast
    ring

end
end Linnik2.Rill.Spate

end

/- SpateArc -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

lemma floor_mass (hn : 1 ≤ N) (x : ℝ) :
    |(∑ j ∈ range N, (↑⌊-((j:ℝ)/N)+x⌋:ℝ)) - N*(x-1)| ≤ 1 := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have he (j : ℕ) (hj : j ∈ range N) :=
    back (x:=x) (show 0 ≤ (j:ℝ)/N by positivity)
      ((div_lt_one hp).mpr (Nat.cast_lt.mpr (mem_range.mp hj)))
  rw [sum_congr rfl he,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,edge hn]
  have hz := Nat.floor_le (show 0 ≤ Int.fract x * N from
    mul_nonneg (Int.fract_nonneg x) hp.le)
  have hy := Nat.lt_floor_add_one (Int.fract x * N)
  unfold Int.fract at hz hy ⊢
  rw [abs_le]
  constructor <;> linarith

lemma arc_mass (hn : 1 ≤ N) (a b : ℝ) :
    |(∑ j ∈ range N, arc a b (-((j:ℝ)/N))) - N*(b-a)| ≤ 2 := by
  obtain ⟨ha,ha'⟩ := abs_le.mp (floor_mass hn a)
  obtain ⟨hb,hb'⟩ := abs_le.mp (floor_mass hn b)
  unfold arc
  rw [sum_sub_distrib,abs_le]
  constructor <;> linarith

lemma arc_good {a b : ℝ} (hab : a ≤ b) (z : ℝ) : 0 ≤ arc a b z := by
  exact sub_nonneg.mpr (Int.cast_le.mpr (Int.floor_mono (by linarith : z+a ≤ z+b)))

lemma arc_size (hn : 1 ≤ N) (a b : ℝ) :
    (∑ j ∈ range N, |arc a b (-((j:ℝ)/N))|) ≤ N*|b-a| + 2 := by
  rcases le_total a b with h|h
  · simp_rw [abs_of_nonneg (arc_good h _),abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [(abs_le.mp (arc_mass hn a b)).2]
  simp_rw [arc_rev b a,abs_neg,abs_sub_comm b a,abs_of_nonneg (arc_good h _),
    abs_of_nonneg (sub_nonneg.mpr h)]
  linarith [(abs_le.mp (arc_mass hn b a)).2]

end
end Linnik2.Rill.Spate

end

/- SpateBracket -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

structure Window (k H : ℕ) (T : ℝ) : Prop where
  live : 1 ≤ H
  unit : 1 ≤ k
  pos : 1 ≤ T
  space : (period k H:ℝ)*H ≤ T^(2*k)

variable {r s c d z y : ℝ}

lemma Window.step (w : Window k H T)
    (hr : c+T/H ≤ r) (hs : s+T/H ≤ d) (z y : ℝ) :
    ker k H (z-y) * arc r s z ≤ ker k H (z-y)*arc c d y + 2/H := by
  have ht : 0 < T := by linarith [w.pos]
  have hh : 0 < (H:ℝ) := Nat.cast_pos.mpr w.live
  by_cases h : ∃ j : ℤ, |z-y-j| ≤ T/H
  · exact (mul_le_mul_of_nonneg_left (arc_near h hr hs) (ker_nn _ _ _)).trans
      (le_add_of_nonneg_right (by positivity))
  have hz : ker k H (z-y) ≤ 1/H := (tail k w.live ht h).trans (by
    rw [div_le_div_iff₀ (by positivity) hh,one_mul]; exact w.space)
  have hd := arc_le r s z
  have he := arc_le d c y
  rw [arc_rev c d] at he
  rw [←sub_le_iff_le_add',←mul_sub]
  have hd' : arc r s z - arc c d y ≤ 2 := by linarith [div_pos ht hh]
  exact (mul_le_mul_of_nonneg_left hd' (ker_nn _ _ _)).trans
    ((mul_le_mul_of_nonneg_right hz (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

lemma Window.bracket (w : Window k H T)
    (hr : c+T/H ≤ r) (hs : s+T/H ≤ d) (z : ℝ) :
    period k H * arc r s z ≤
      (∑ j ∈ range (period k H), ker k H (z+pitch k H j)*arc c d (-pitch k H j)) +
      period k H * (2/H) := by
  have he := sum_le_sum (s:=range (period k H))
    (fun j _ => w.step hr hs z (-pitch k H j))
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←sum_mul] at he
  simp only [sub_neg_eq_add,tune k w.live z] at he
  exact he

end
end Linnik2.Rill.Spate

end

/- SpateEnvelope -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

variable {I : Type*}
variable {c d : ℝ}

lemma noisy (E : Finset I) (f : I → ℝ) (N : ℕ) : 0 ≤ noise E f N :=
  sum_nonneg fun _ _ => norm_nonneg _

lemma Window.envelope (w : Window k H T) (E : Finset I) (f : I → ℝ) (c d : ℝ) :
    (∑ i ∈ E, ∑ j ∈ range (period k H), ker k H (f i+pitch k H j)*arc c d (-pitch k H j)) ≤
      E.card * (period k H * (d-c) + 2) +
        2 * noise E f (k*H) * (period k H * |d-c| + 2) := by
  let A := fun j => arc c d (-pitch k H j)
  let V := fun j => ∑ i ∈ E, ker k H (f i+pitch k H j)
  let m := 2*noise E f (k*H)
  have hm : 0 ≤ m := mul_nonneg (by norm_num) (noisy _ _ _)
  have he (j : ℕ) : V j*A j ≤ E.card*A j + m*|A j| := by
    rw [←sub_le_iff_le_add',←sub_mul]
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right
      (drift E f k w.live _) (abs_nonneg _)))
  have hn : 1 ≤ period k H := Nat.succ_pos _
  have ha : ∑ j ∈ range (period k H), A j ≤ period k H*(d-c)+2 := by
    have hh := (abs_le.mp (arc_mass hn c d)).2
    exact sub_le_iff_le_add'.mp hh
  rw [sum_comm]
  simp only [←sum_mul]
  refine (sum_le_sum (fun j _ => he j)).trans ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (arc_size hn c d) hm)

lemma Window.ear (w : Window k H T) : (H:ℝ) ≤ period k H := by
  exact_mod_cast ((Nat.le_mul_of_pos_left H w.unit).trans (Nat.le_succ _))

end
end Linnik2.Rill.Spate

end

/- SpateSide -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

variable {I : Type*}
variable {c d : ℝ}

lemma Window.side (w : Window k H T) (E : Finset I) (f r s : I → ℝ)
    (hr : ∀ i ∈ E, c+T/H ≤ r i) (hs : ∀ i ∈ E, s i+T/H ≤ d) :
    (∑ i ∈ E, arc (r i) (s i) (f i)) ≤
    E.card * ((d-c) + 4/H) + 2 * noise E f (k*H) * (|d-c| + 2/H) := by
  have hm := noisy E f (k*H)
  have he := sum_le_sum (s:=E) fun i hi => w.bracket (hr i hi) (hs i hi) (f i)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum] at he
  apply le_of_mul_le_mul_left _ (per_pos k H)
  refine he.trans ((add_le_add_left (w.envelope E f c d) _).trans ?_)
  have hh : 0 < (H:ℝ) := Nat.cast_pos.mpr w.live
  have ht : (2:ℝ) ≤ period k H * (2/H) := by
    rw [←mul_div_assoc,le_div_iff₀ hh]
    linarith [w.ear]
  have b := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) E.card)
  have a := mul_le_mul_of_nonneg_left ht hm
  rw [show (4:ℝ)/H = 2*(2/H) by ring]
  linarith only [a,b]

def Near (E : Finset I) (r : I → ℝ) (H : ℕ) (R c : ℝ) :=
  |c| ≤ R/H ∧ ∀ i ∈ E, |r i-c| ≤ 1/H

lemma Near.lo {E : Finset I} {r : I → ℝ} (hr : Near E r H R c)
    (i : I) (hi : i ∈ E) : c-(T+1)/H+T/H ≤ r i := by
  rw [add_div]
  linarith [(abs_le.mp (hr.2 i hi)).1]

lemma Near.hi {E : Finset I} {r : I → ℝ} (hr : Near E r H R c)
    (i : I) (hi : i ∈ E) : r i+T/H ≤ c+(T+1)/H := by
  rw [add_div]
  linarith [(abs_le.mp (hr.2 i hi)).2]

end
end Linnik2.Rill.Spate

end

/- SpateKnot -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

variable {I : Type*} {E : Finset I} {c d : ℝ} {r s : I → ℝ}

lemma Window.width (w : Window k H T) (hR : T ≤ R)
    (hr : Near E r H R c) (hs : Near E s H R d) :
    |d+(T+1)/H-(c-(T+1)/H)| + 2/H ≤ 8*R/H := by
  have ht := w.pos
  have hn : (0:ℝ) ≤ (T+1)/H := by
    have : 0 < T := by linarith
    positivity
  have he : |d+(T+1)/H-(c-(T+1)/H)| ≤ (R/H+(T+1)/H)+(R/H+(T+1)/H) := by
    have ha := abs_le.mp hr.1
    have hb := abs_le.mp hs.1
    rw [abs_le]; constructor <;> linarith
  refine (add_le_add_left he _).trans ?_
  rw [←add_div,←add_div,←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

lemma Window.upper (w : Window k H T) (hR : T ≤ R)
    (hr : Near E r H R c) (hs : Near E s H R d) (f : I → ℝ) :
    (∑ i ∈ E, (saw (f i+r i) - saw (f i+s i))) ≤
    E.card * (10*T/H) + 16 * (R/H) * noise E f (k*H) := by
  have hw := w.side E f r s hr.lo hs.hi
  let W := (d+(T+1)/H-(c-(T+1)/H))
  have ht := w.pos
  have hn : (W + 4/H) - 10*T/H ≤ (d-1/H)-(c+1/H) := by
    have hp : (0:ℝ) < H := Nat.cast_pos.mpr w.live
    unfold W
    field_simp
    linarith
  have hk := w.width hR hr hs
  have ha : (E.card : ℝ) * (W + 4/H - 10*T/H) ≤ ∑ i ∈ E, (s i-r i) := by
    rw [←nsmul_eq_mul,←sum_const]
    refine sum_le_sum fun i hi => hn.trans ?_
    linarith [(abs_le.mp (hr.2 i hi)).2,(abs_le.mp (hs.2 i hi)).1]
  simp_rw [arc_zero,add_sub_assoc _ (saw _) (saw _),sum_add_distrib] at hw
  change (∑ i ∈ E, (s i-r i)) + _ ≤ (E.card : ℝ) * (W + 4/H) +
    2 * noise E f (k*H) * (|W| + 2/H) at hw
  change |W| + 2/H ≤ 8*R/H at hk
  rw [mul_div_assoc] at hk
  linarith only [hw,ha,mul_le_mul_of_nonneg_left hk (noisy E f (k*H))]

end
end Linnik2.Rill.Spate

end

/- SpateWindow -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

variable {I : Type*} {E : Finset I} {c d : ℝ} {r s : I → ℝ}

theorem Window.both (w : Window k H T) (hR : T ≤ R)
    (hr : Near E r H R c) (hs : Near E s H R d) (f : I → ℝ) :
    |∑ i ∈ E, (saw (f i+r i) - saw (f i+s i))| ≤
    E.card * (10*T/H) + 16 * (R/H) * noise E f (k*H) := by
  refine abs_le.mpr ⟨neg_le.mp ?_,w.upper hR hr hs f⟩
  rw [←sum_neg_distrib]
  simp only [neg_sub]
  exact w.upper hR hs hr f

variable [NeZero q] {t : ZMod q}

def center (t : ZMod q) (p : ℕ × ℕ) :=
  ((probe t p.1 * (p.2:ZMod q)⁻¹).val:ℝ)/q

def level (X : ℝ) (p : ℕ × ℕ) := X/p.1/p.2

lemma beam_le (P S : Finset ℕ) (t : ZMod q) (H : ℕ) :
    noise (P ×ˢ S) (center t) H ≤ score P S H t := by
  refine sum_le_sum fun h _ => ?_
  have he (u v : ℕ) : unitExp (h * center t (u,v)) = grid q ((h:ZMod q)*t) u v := by
    have hh := factor_path t 0 h u v
    simpa [path,center,tone_zero] using hh
  rw [ray,sum_product]
  simp_rw [he]
  exact norm_sum_le _ _

def sting (t : ZMod q) (X Y : ℝ) (u v : ℕ) := saw (path t X u v)-saw (path t Y u v)

theorem Window.sting (w : Window k H T) (hR : T ≤ R)
    (hr : Near (P ×ˢ S) (level X) H R c) (hs : Near (P ×ˢ S) (level Y) H R d)
    (t : ZMod q) :
    |∑ u ∈ P, ∑ v ∈ S, Spate.sting t X Y u v| ≤
    (P.card:ℝ)*S.card * (10*T/H) + 16*(R/H)*score P S (k*H) t := by
  have hb := w.both hR hr hs (center t)
  rw [sum_product,card_product,Nat.cast_mul] at hb
  have h : 0 < R := by linarith [w.pos]
  exact hb.trans (add_le_add_right (mul_le_mul_of_nonneg_left (beam_le _ _ _ _)
    (by positivity)) _)

end
end Linnik2.Rill.Spate

end

/- SpateIndex -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

variable {n i j u v : ℕ}

def Index (n U i : ℕ) (P : Finset ℕ) : Prop :=
  ∀ u ∈ P, (i:ℝ)/n ≤ U/(u:ℝ) ∧ U/(u:ℝ) ≤ (i:ℝ)/n + 1/n

lemma split (hn : 1 ≤ n) (p : Place M q U P) (f : ℕ → ℝ)
    (h : ∀ {i P'}, i ≤ n → P' ⊆ P → Index n U i P' → |∑ u ∈ P', f u| ≤ B) :
    |∑ u ∈ P, f u| ≤ (↑(n+1):ℝ)*B := by
  let phi := fun u : ℕ => ⌊(U/(u:ℝ))*n⌋₊
  have ht : Set.MapsTo phi P (range (n+1)) := by
    intro u hu
    have ht := (mem_Icc.mp (p.span hu)).1
    have hh := div_le_one_of_le₀ (Nat.cast_le.mpr ht : (U:ℝ) ≤ u) (by positivity)
    refine mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_of_le ?_))
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) hh
  rw [←sum_fiberwise_of_maps_to ht]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => B) ?_).trans_eq
    (by rw [sum_const,card_range,nsmul_eq_mul]))
  intro i hi
  refine h (Nat.le_of_lt_succ (mem_range.mp hi)) (filter_subset _ _) ?_
  intro u hu
  have he : ⌊(U/(u:ℝ))*n⌋₊ = i := (mem_filter.mp hu).2
  rw [←he]
  have ha : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ ha,←add_div,le_div_iff₀ ha]
  exact ⟨Nat.floor_le (by positivity),(Nat.lt_floor_add_one _).le⟩

lemma blend {a b x y t : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (e : x ≤ a) (f : y ≤ b) (g : a ≤ x+t) (h : b ≤ y+t) (ht : 0 ≤ t) :
    |a*b-x*y| ≤ 2*t := by
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left f hx,mul_le_mul_of_nonneg_right e
      (hy.trans f)]
  nlinarith [mul_le_mul_of_nonneg_right g (show 0 ≤ b by linarith),
    mul_le_mul_of_nonneg_left h hx,mul_le_mul_of_nonneg_left hb ht,
    mul_le_mul_of_nonneg_left (e.trans ha) ht]

end
end Linnik2.Rill.Spate

end

/- SpateNarrow -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

variable {n i j : ℕ}

lemma narrow (p : Place M q U P) (s : Place M q V S)
    (hi : i ≤ n) (hj : j ≤ n) (hp : Index n U i P) (hs : Index n V j S)
    (hR : 0 < R) (hn : 2*R ≤ n) (hH : 1 ≤ H) (hx : H*|X| ≤ R*U*V) :
    Near (P ×ˢ S) (level X) H R (X/U/V*((i:ℝ)/n*(j/(n:ℝ)))) := by
  have hu : (0:ℝ) < U := Nat.cast_pos.mpr p.one
  have hv : (0:ℝ) < V := Nat.cast_pos.mpr s.one
  have ha : (0:ℝ) < H := Nat.cast_pos.mpr hH
  have hb : (0:ℝ) < n := by linarith
  have he : |X/U/V| ≤ R/H := by
    rw [abs_div,abs_div,Nat.abs_cast,Nat.abs_cast]
    field_simp
    linarith
  rw [Near,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ i/(n:ℝ)*(j/(n:ℝ)))]
  refine ⟨(mul_le_of_le_one_right (abs_nonneg _) ((mul_le_of_le_one_left (by positivity)
    ((div_le_one hb).mpr (Nat.cast_le.mpr hi))).trans ((div_le_one hb).mpr (Nat.cast_le.mpr hj)))).trans he,?_⟩
  rintro ⟨u,v⟩ hz
  obtain ⟨hu',hv'⟩ := mem_product.mp hz
  have hu'1 : (U:ℝ) ≤ u := Nat.cast_le.mpr (mem_Icc.mp (p.span hu')).1
  have hv'1 : (V:ℝ) ≤ v := Nat.cast_le.mpr (mem_Icc.mp (s.span hv')).1
  have h₁ := (div_le_one (hu.trans_le hu'1)).mpr hu'1
  have h₂ := (div_le_one (hv.trans_le hv'1)).mpr hv'1
  have ha' := blend h₁ h₂ (by positivity) (by positivity) (hp _ hu').1 (hs _ hv').1
    (hp _ hu').2 (hs _ hv').2 (by positivity)
  have hz' : level X (u,v) = X/U/V * ((U:ℝ)/u*(V/(v:ℝ))) := by
    unfold level
    have := hu.trans_le hu'1
    have := hv.trans_le hv'1
    field_simp
  rw [hz',←mul_sub,abs_mul]
  refine (mul_le_mul he ha' (abs_nonneg _) (by positivity)).trans ?_
  field_simp
  linarith

end
end Linnik2.Rill.Spate

end

/- SpateRent -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

variable {n : ℕ}

lemma each (C : ℝ) (hn : 1 ≤ n) (p : Place M q U P) (f : ℕ → ℝ)
    (h : ∀ {i P'}, i ≤ n → P' ⊆ P → Index n U i P' → |∑ u ∈ P', f u| ≤ P'.card*C+B) :
    |∑ u ∈ P, f u| ≤ P.card*C+(↑(n+1):ℝ)*B := by
  let phi := fun u : ℕ => ⌊(U/(u:ℝ))*n⌋₊
  have ht : Set.MapsTo phi P (range (n+1)) := by
    intro u hu
    have ht := (mem_Icc.mp (p.span hu)).1
    have hh := div_le_one_of_le₀ (Nat.cast_le.mpr ht : (U:ℝ) ≤ u) (by positivity)
    refine mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_of_le ?_))
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) hh
  have he := sum_fiberwise_of_maps_to ht (fun _ => C)
  simp only [sum_const,nsmul_eq_mul] at he
  rw [←sum_fiberwise_of_maps_to ht]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (g:=fun i => ((P.filter fun u => phi u = i).card:ℝ)*C+B) ?_).trans_eq ?_)
  swap
  · rw [sum_add_distrib,he,sum_const,card_range,nsmul_eq_mul]
  intro i hi
  refine h (Nat.le_of_lt_succ (mem_range.mp hi)) (filter_subset _ _) ?_
  intro u hu
  have he : ⌊(U/(u:ℝ))*n⌋₊ = i := (mem_filter.mp hu).2
  rw [←he]
  have ha : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ ha,←add_div,le_div_iff₀ ha]
  exact ⟨Nat.floor_le (by positivity),(Nat.lt_floor_add_one _).le⟩

lemma each_two (C : ℝ) (hn : 1 ≤ n) (p : Place M q U P) (s : Place M q V S)
    (f : ℕ → ℕ → ℝ)
    (h : ∀ {i j P' S'}, i ≤ n → j ≤ n → P' ⊆ P → S' ⊆ S →
       Index n U i P' → Index n V j S' →
       |∑ u ∈ P', ∑ v ∈ S', f u v| ≤ (P'.card:ℝ)*S'.card*C+B) :
    |∑ u ∈ P, ∑ v ∈ S, f u v| ≤
      (P.card:ℝ)*S.card*C+(↑(n+1):ℝ)*((↑(n+1):ℝ)*B) := by
  rw [mul_assoc (P.card:ℝ)]
  apply each _ hn p
  intro i P' hi hp hi'
  rw [sum_comm,show (P'.card:ℝ)*(S.card*C) = S.card*(P'.card*C) by ring]
  apply each _ hn s
  intro j S' hj hs hj'
  rw [sum_comm,mul_left_comm (S'.card:ℝ),←mul_assoc]
  exact h hi hj hp hs hi' hj'

end
end Linnik2.Rill.Spate

end

/- SpateCharge -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

def dues (M q : ℕ) (L : ℝ) :=
  ((M:ℝ)^9 * L * mass M q 6) ^ ((12:ℝ)⁻¹)

lemma dues_pos (M q : ℕ) (hL : 0 < L) : 0 ≤ dues M q L := by
  have h : 0 ≤ mass M q 6 := cost_nn _ _ _
  unfold dues
  positivity

lemma dues_pow (M q : ℕ) (hL : 0 < L) :
    dues M q L ^ 12 = (M:ℝ)^9 * L * mass M q 6 := by
  have h : 0 ≤ mass M q 6 := cost_nn _ _ _
  unfold dues
  rw [←Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma charge {h p u v m q k : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (hm : u ≤ m)
    (hh : 0 ≤ h) (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ k)
    (ht : (1:ℝ) ≤ T) (hkp : k*p ≤ T*u)
    (hL : 0 < L) (hw : q*u*v ≤ 2*h*L) :
    (k*h*p)^11 * T * q ≤ (2*T*h)^12 * m^9 * L := by
  have hT := zero_le_one.trans ht
  calc
    _ ≤ (T*u*h)^11 * T * q := by rw [mul_right_comm k h p]; gcongr
    _ = (T^12*h^11*u^9)*(q*u*u) := by ring
    _ ≤ (T^12*h^11*u^9)*(2*h*L) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ q*u)).trans hw
    _ ≤ (T^12*h^11*m^9)*(2*h*L) := by
      apply mul_le_mul_of_nonneg_right _ (le_trans (by have := hu.trans hv; positivity) hw)
      gcongr
    _ = 2*T^12*h^12*m^9*L := by ring
    _ ≤ _ := by
      have := hu.trans hm
      rw [mul_pow,mul_pow]
      gcongr
      norm_num

end
end Linnik2.Rill.Spate

end

/- SpatePulse -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

variable [NeZero q] {t : ZMod q}

theorem joint (w : Window k H T) (hL : 0 < L) (hk : 2*(k:ℝ) ≤ T)
    (p : Place M q U P) (hs : S ⊆ unitsUp M q) (ho : M*(k*H) < addOrderOf t)
    (hd : ∀ d ∈ Icc 1 (M*(k*H)), (d.divisors.card:ℝ) ≤ T)
    (hu : U ≤ M) (hv : U ≤ V) (hw : (q:ℝ)*U*V ≤ 2*H*L) :
    score P S (k*H) t ≤ 2 * T * H * dues M q L := by
  have h₀ := w.pos
  have hh := dues_pos M q hL
  have hp : (k:ℝ)*P.card ≤ T*U := calc
    _ ≤ k*(2*(U:ℝ)) := mul_le_mul_of_nonneg_left p.card (by positivity)
    _ = 2*k*(U:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hk (by positivity)
  apply le_of_pow_le_pow_left₀ (n:=12) (by decide) (by positivity)
  refine (scored p.ok hs ho hd (zero_le_one.trans h₀)).trans ?_
  rw [Nat.cast_mul,mul_pow _ (dues M q L),dues_pow M q hL,←mul_assoc _ (q:ℝ),
    ←mul_assoc _ _ (mass M q 6)]
  refine mul_le_mul_of_nonneg_right ?_ (cost_nn _ _ _)
  have h := charge (h:=H) (q:=q) (u:=U) (m:=M) (v:=V) (p:=P.card) (k:=k) (by positivity) (Nat.cast_le.mpr hv) (Nat.cast_le.mpr hu) (by positivity)
    (by positivity) (by positivity) (by positivity) h₀ hp hL hw
  simpa only [mul_assoc] using h

end
end Linnik2.Rill.Spate

end

/- SpatePiece -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

variable [NeZero q] {t : ZMod q} {n : ℕ}

lemma Window.piece (w : Window k H T) (hL : 0 < L) (hk : 2*(k:ℝ) ≤ T)
    (p : Place M q U P) (s : Place M q V S) (ho : M*(k*H) < addOrderOf t)
    (hd : ∀ d ∈ Icc 1 (M*(k*H)), (d.divisors.card:ℝ) ≤ T)
    (hu : U ≤ M) (hv : U ≤ V) (hw : (q:ℝ)*U*V ≤ 2*H*L)
    (hR : T ≤ R) (hn : 2*R ≤ n)
    (hx : H*|X| ≤ R*U*V) (hy : H*|Y| ≤ R*U*V) :
    |∑ u ∈ P, ∑ v ∈ S, Spate.sting t X Y u v| ≤
      (P.card:ℝ)*S.card * (10*T/H) +
        (↑(n+1):ℝ)*((↑(n+1):ℝ)*(32*R*T*dues M q L)) := by
  have hr : 0 < R := by linarith [w.pos]
  have hh : 0 < (H:ℝ) := Nat.cast_pos.mpr w.live
  have hm : 1 ≤ n := Nat.cast_pos (α:=ℝ) |>.mp (by linarith)
  refine each_two _ hm p s _ ?_
  intro i j P' S' hi hj hP hS hp hs
  have ex := narrow (p.sub hP) (s.sub hS) hi hj hp hs hr hn w.live hx
  have ey := narrow (p.sub hP) (s.sub hS) hi hj hp hs hr hn w.live hy
  refine (w.sting hR ex ey t).trans (add_le_add_right ?_ _)
  refine (mul_le_mul_of_nonneg_left (joint w hL hk (p.sub hP) (hS.trans s.ok)
    ho hd hu hv hw) (by positivity : 0 ≤ 16*(R/H))).trans_eq ?_
  field_simp
  ring

end
end Linnik2.Rill.Spate

end

/- SpatePlan -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ n : ℕ}

structure Plan (k J₀ : ℕ) (T R : ℝ) : Prop where
  unit : 1 ≤ k
  large : 1 ≤ T
  size : T ≤ R
  core : 2*(k:ℝ) ≤ T
  space : (↑(J₀+1):ℝ)*J₀ ≤ T^(2*k)

lemma Plan.window (p : Plan k J₀ T R) (hH : 1 ≤ H) (hh : k*H ≤ J₀) : Window k H T := by
  refine ⟨hH,p.unit,p.large,le_trans ?_ p.space⟩
  unfold period
  have he := (Nat.le_mul_of_pos_left H p.unit).trans hh
  gcongr

def extra (T R : ℝ) := (↑(⌈2*R⌉₊+1):ℝ) * ((↑(⌈2*R⌉₊+1):ℝ) * (32*R*T))

def tariff (M q : ℕ) (T L R : ℝ) := 80*T*L/q + extra T R * dues M q L

def bill (M _J₀ n : ℕ) (T L R : ℝ) (q : ℕ) := n*((n:ℝ)*tariff M q T L R)

def bind (M J₀ n : ℕ) (T L R : ℝ) (q : ℕ) :=
  ∑ g ∈ Icc 1 M, bill (M/g) J₀ n T (L/g) R q

lemma height (p : Plan k J₀ T R) (hH : 1 ≤ H)
    (u : Place M q U P) (v : Place M q V S) [NeZero q]
    (hw : (q:ℝ)*U*V ≤ 2*H*L) :
    (P.card:ℝ)*S.card * (10*T/H) ≤ 80*T*L/q := by
  have ht := p.large
  have hh : 0 < (H:ℝ) := Nat.cast_pos.mpr hH
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul u.card v.card (Nat.cast_nonneg _) (by positivity))
    (by positivity : 0 ≤ 10*T/H)).trans ?_
  field_simp
  linarith only [hw]

end
end Linnik2.Rill.Spate

end

/- SpateControl -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ : ℕ}

lemma Plan.nonneg (p : Plan k J₀ T R) (hL : 0 < L) (M q : ℕ) :
    80*T*L/q ≤ tariff M q T L R := by
  have h := p.large
  have h₁ := h.trans p.size
  exact le_add_of_nonneg_right (mul_nonneg (by unfold extra; positivity) (dues_pos M q hL))

lemma Plan.budget (p : Plan k J₀ T R) (hL : 0 < L) (M q : ℕ) : 0 ≤ tariff M q T L R :=
  (show 0 ≤ 80*T*L/q by have := p.large; positivity).trans (p.nonneg hL _ _)

lemma choose (hL : 0 < L) (hq : (k:ℝ)*q*U*V ≤ L*J₀) :
    ∃ H : ℕ, k*H ≤ J₀ ∧ H*L ≤ (q:ℝ)*U*V ∧ (q:ℝ)*U*V ≤ ((H:ℝ)+1)*L := by
  let W : ℝ := q*(U:ℝ)*V
  have hw : 0 ≤ W := by unfold W; positivity
  let H := ⌊W/L⌋₊
  have he : H*L ≤ W := (le_div_iff₀ hL).mp (Nat.floor_le (div_nonneg hw hL.le))
  refine ⟨H,?_,he,(div_le_iff₀ hL).mp (Nat.lt_floor_add_one (W/L)).le⟩
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul]
  apply le_of_mul_le_mul_right _ hL
  unfold W at he
  linarith only [hq,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) k)]

lemma ordinary [NeZero q] (hL : 0 < L)
    (hw : H*L ≤ (q:ℝ)*U*V) (hx : |X| * q ≤ R * L) :
    H*|X| ≤ R*U*V := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  apply le_of_mul_le_mul_right _ (mul_pos hq hL)
  linarith only [mul_le_mul hw hx (by positivity) (by positivity)]

end
end Linnik2.Rill.Spate

end

/- SpatePost -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ : ℕ}

lemma Plan.small (p : Plan k J₀ T R) (hL : 0 < L) [NeZero q] (t : ZMod q)
    (u : Place M q U P) (v : Place M q V S) (hw : (q:ℝ)*U*V ≤ L) (X Y : ℝ) :
    |∑ i ∈ P, ∑ j ∈ S, sting t X Y i j| ≤ tariff M q T L R := by
  have he := abs_sub (∑ i ∈ P, ∑ j ∈ S, saw (path t X i j))
    (∑ i ∈ P, ∑ j ∈ S, saw (path t Y i j))
  have hz (z : ℝ) : |∑ i ∈ P, ∑ j ∈ S, saw (path t z i j)| ≤ 4*U*V :=
    (abs_sum_le_sum_abs _ _).trans (u.crude v _)
  simp only [sting,sum_sub_distrib]
  refine he.trans ((add_le_add (hz X) (hz Y)).trans (le_trans ?_ (p.nonneg hL M q)))
  rw [le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos q))]
  linarith only [hw,mul_le_mul_of_nonneg_right p.large hL.le,hL]

lemma Plan.whole (p : Plan k J₀ T R) (hL : 0 < L)
    (u : Place M q U P) (v : Place M q V S) [NeZero q] {t : ZMod q}
    (ho : M*J₀ < addOrderOf t)
    (hd : ∀ d ∈ Icc 1 (M*J₀), (d.divisors.card:ℝ) ≤ T)
    (hu : U ≤ M) (hv : U ≤ V) (hq : (k:ℝ)*q*U*V ≤ L*J₀)
    (hx : |X| * q ≤ R * L) (hy : |Y| * q ≤ R * L) :
    |∑ i ∈ P, ∑ j ∈ S, sting t X Y i j| ≤ tariff M q T L R := by
  obtain ⟨H,hH,h₁,h₂⟩ := choose hL hq
  by_cases h : H = 0
  · subst H
    simp only [Nat.cast_zero,zero_add,one_mul] at h₂
    exact p.small hL t u v h₂ X Y
  have hh : 1 ≤ H := Nat.pos_of_ne_zero h
  have hw : (q:ℝ)*U*V ≤ 2*H*L := h₂.trans (mul_le_mul_of_nonneg_right
    (by linarith [show (1:ℝ) ≤ H by exact_mod_cast hh]) hL.le)
  have ht := Nat.mul_le_mul_left M hH
  have hf := (p.window hh hH).piece hL p.core u v (ht.trans_lt ho)
    (fun d h => hd d (Icc_subset_Icc_right ht h)) hu hv hw p.size
    (Nat.le_ceil (2*R)) (ordinary hL h₁ hx) (ordinary hL h₁ hy)
  refine hf.trans (add_le_add (height p hh u v hw) ?_)
  unfold extra
  exact le_of_eq (by ring)

end
end Linnik2.Rill.Spate

end

/- SpateTwist -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ n : ℕ} [NeZero q] {t : ZMod q}

lemma drift_flip (t : ZMod q) (u v : ℕ) (X Y : ℝ) :
    sting t X Y u v = sting t X Y v u := by
  have hh (Z : ℝ) : path t Z u v = path t Z v u := by
    rw [path,path,probe,probe,mul_right_comm t,div_right_comm Z]
  rw [sting,sting,hh X,hh Y]

lemma Plan.patch (p : Plan k J₀ T R) (hL : 0 < L)
    (u : Place M q U P) (v : Place M q V S)
    (ho : M*J₀ < addOrderOf t)
    (hd : ∀ d ∈ Icc 1 (M*J₀), (d.divisors.card:ℝ) ≤ T)
    (hq : (k:ℝ)*q*M*M ≤ L*J₀)
    (hx : |X| * q ≤ R * L) (hy : |Y| * q ≤ R * L) :
    |∑ i ∈ P, ∑ j ∈ S, sting t X Y i j| ≤ tariff M q T L R := by
  rcases P.eq_empty_or_nonempty with rfl|hp
  · simpa using p.budget hL M q
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simpa using p.budget hL M q
  have h₁ := u.width hp
  have h₂ := v.width hs
  rcases le_total U V with h|h
  · exact p.whole hL u v ho hd h₁ h ((by gcongr : (k:ℝ)*q*U*V ≤ k*q*M*(M:ℝ)).trans hq) hx hy
  rw [sum_comm]
  conv =>
    lhs
    arg 1
    arg 2
    ext j
    arg 2
    ext i
    rw [drift_flip]
  exact p.whole hL v u ho hd h₂ h ((by gcongr : (k:ℝ)*q*V*U ≤ k*q*M*(M:ℝ)).trans hq) hx hy

theorem Plan.full (p : Plan k J₀ T R) (hL : 0 < L)
    (hP : P ⊆ unitsUp M q) (hS : S ⊆ unitsUp M q) (hn : M < 2^n)
    (ho : M*J₀ < addOrderOf t)
    (hd : ∀ d ∈ Icc 1 (M*J₀), (d.divisors.card:ℝ) ≤ T)
    (hq : (k:ℝ)*q*M*M ≤ L*J₀)
    (hx : |X| * q ≤ R * L) (hy : |Y| * q ≤ R * L) :
    |∑ i ∈ P, ∑ j ∈ S, sting t X Y i j| ≤ bill M J₀ n T L R q := by
  refine bins n hP (tophat hn hP) _ ?_
  intro P' U _ u
  rw [sum_comm]
  refine bins n hS (tophat hn hS) _ ?_
  intro S' V _ v
  rw [sum_comm]
  exact p.patch hL u v ho hd hq hx hy

end
end Linnik2.Rill.Spate

end

/- SpateBatch -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ n A g : ℕ}

structure Batch (M J₀ n A : ℕ) (T L R : ℝ) : Prop where
  plan : ∃ k, Plan k J₀ T R ∧ (k:ℝ)*M^8 ≤ L*J₀
  live : 0 < L
  binary : M < 2^n
  pos : 0 < A
  period : ∀ d ∈ Icc 1 (M^8), d ∣ A
  div : ∀ d ∈ Icc 1 (M*J₀), (d.divisors.card:ℝ) ≤ T

theorem Batch.bill_nn (b : Batch M J₀ n A T L R) (q : ℕ) (hg : 0 < g) :
    0 ≤ bill (M/g) J₀ n T (L/g) R q := by
  obtain ⟨k,p,_⟩ := b.plan
  have ho := p.budget (div_pos b.live (Nat.cast_pos.mpr hg)) (M/g) q
  unfold bill
  positivity

theorem Batch.bind_nn (b : Batch M J₀ n A T L R) (q : ℕ) :
    0 ≤ bind M J₀ n T L R q := sum_nonneg fun _ hg => b.bill_nn q (mem_Icc.mp hg).1

lemma room (hg : 0 < g) (hq : q ≤ M^6)
    (h : (k:ℝ)*M^8 ≤ L*J₀) :
    (k:ℝ)*q*(M/g:ℕ)*(M/g:ℕ) ≤ L/g*J₀ := by
  have hp : 0 < (g:ℝ) := Nat.cast_pos.mpr hg
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  refine le_trans ?_ h
  have he : q*(M/g)*(M/g)*g ≤ M^8 := by
    rw [mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul hq (Nat.div_le_self M g))
      (Nat.div_mul_le_self M g)).trans_eq (by ring)
  exact_mod_cast ((show k*q*(M/g)*(M/g)*g=k*(q*(M/g)*(M/g)*g) by ring).le.trans
    (Nat.mul_le_mul_left k he))

end
end Linnik2.Rill.Spate

end

/- SpateCell -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ n A g : ℕ}
variable {x r₀ a₀ : ℤ}

theorem Batch.rectangle [NeZero q] (h : Batch M J₀ n A B L R)
    (e : Cell M J₀ q N x r₀ a₀ L R)
    (hg : 0 < g) (hc : g.Coprime q)
    (hp : P ⊆ unitsUp (M/g) q) (hs : S ⊆ unitsUp (M/g) q) :
    |∑ u ∈ P, ∑ v ∈ S, loss q x r₀ a₀ N A (g*u*v)| ≤
      2 * bill (M/g) J₀ n B (L/g) R q := by
  have he : ∀ u ∈ P, ∀ v ∈ S, loss q x r₀ a₀ N A (g*u*v) =
      saw (path (key q a₀ r₀ g) (slide q g x a₀) u v) -
      saw (path (key q a₀ r₀ g) (slide q g (x+N) a₀) u v) :=
    fun u hu v hv => residue g u v (hp hu) (hs hv) hg hc h.pos
      (h.period _ (fit hg e.size (hp hu) (hs hv)))
  rw [sum_congr rfl (fun u hu => sum_congr rfl (he _ hu))]
  obtain ⟨k,p,hk⟩ := h.plan
  have ht := Nat.mul_le_mul_right J₀ (Nat.div_le_self M g)
  refine le_trans ?_ (le_mul_of_one_le_left (h.bill_nn q hg) (by norm_num : (1:ℝ)≤2))
  exact p.full (div_pos h.live (Nat.cast_pos.mpr hg)) hp hs
    ((Nat.div_le_self M g).trans_lt h.binary)
    (ht.trans_lt (key_order hc e.order))
    (fun d hd => h.div _ (Icc_subset_Icc_right ht hd)) (room hg e.size hk)
    (slide_bound hg e.first) (slide_bound hg e.last)

end
end Linnik2.Rill.Spate

end

/- FloodLoop -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

variable {f h : ℕ → ℝ} {F : ℕ → ℕ → ℝ}

lemma Batch.loop [NeZero q] (b : Batch M J₀ n A B L R)
    (e : Cell M J₀ q N x r₀ a₀ L R) (r : Reservoir M 6 D) (hz : 0 ≤ Z)
    (hf : ∀ u ∈ unitsUp M q, |f u| ≤ Z) (hh : ∀ u ∈ unitsUp M q, |h u| ≤ Z)
    (hg : g ∈ unitsUp M q) :
    |∑ u ∈ unitsUp (M/g) q, ∑ v ∈ unitsUp (M/g) q, if u.Coprime v then
      f (g*u)*(h (g*v)*loss q x r₀ a₀ N A (g*u*v)) else 0| ≤
      8*(Z*D)^2 * bill (M/g) J₀ n B (L/g) R q := by
  obtain ⟨hp,_,hc⟩ := units_mem.mp hg
  have ha : unitsUp (M/g) q ⊆ Icc 1 M := (filter_subset _ _).trans
    (Icc_subset_Icc_right (Nat.div_le_self _ _))
  refine (sieve_cut ha ha (f := fun u => f (g*u)) (h := fun v => h (g*v))
    (F := fun u v => loss q x r₀ a₀ N A (g*u*v)) (fun i hi =>
      hf _ ((units_factor hp).mpr ⟨hc,hi⟩)) (fun j hj =>
      hh _ ((units_factor hp).mpr ⟨hc,hj⟩)) hz (fun _ hd => r.coeff hd)
      (zero_le_one.trans r.one) (fun _ hu _ hv => b.rectangle e hp hc hu hv)).trans_eq ?_
  ring

end
end Linnik2.Rill.Spate

end

/- FloodPrimitive -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

variable {f h : ℕ → ℝ} {F : ℕ → ℕ → ℝ}

theorem Batch.primitive [NeZero q] (b : Batch M J₀ n A B L R)
    (e : Cell M J₀ q N x r₀ a₀ L R) (r : Reservoir M 6 D) (hz : 0 ≤ Z)
    (hf : ∀ u ∈ unitsUp M q, |f u| ≤ Z) (hh : ∀ u ∈ unitsUp M q, |h u| ≤ Z) :
    |∑ i ∈ unitsUp M q, ∑ j ∈ unitsUp M q, f i * (h j * loss q x r₀ a₀ N A (i.lcm j))| ≤
      8*(Z*D)^2 * bind M J₀ n B L R q := by
  rw [lcm_pair]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun g hg =>
    b.loop e r hz hf hh hg)).trans ?_)
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ hg _ => b.bill_nn _ (mem_Icc.mp hg).1)) (by positivity)

theorem Batch.subunit [NeZero q] (b : Batch M J₀ n A B L R)
    (e : Cell M J₀ q N x r₀ a₀ L R) (r : Reservoir M 6 D) (hz : 0 ≤ Z)
    (hp : P ⊆ unitsUp M q) (hs : S ⊆ unitsUp M q)
    (hf : ∀ u ∈ P, |f u| ≤ Z) (hh : ∀ u ∈ S, |h u| ≤ Z) :
    |∑ i ∈ P, ∑ j ∈ S, f i * (h j * loss q x r₀ a₀ N A (i.lcm j))| ≤
      8*(Z*D)^2 * bind M J₀ n B L R q := by
  have h' := b.primitive e r hz (f := fun i => if i ∈ P then f i else 0)
    (h := fun j => if j ∈ S then h j else 0)
    (by intro i _; split; exact hf _ ‹_›; simpa using hz)
    (by intro j _; split; exact hh _ ‹_›; simpa using hz)
  simp only [←mul_sum] at h' ⊢
  simp only [ite_mul,zero_mul,←sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr hp,inter_eq_right.mpr hs] at h'
  exact h'

end
end Linnik2.Rill.Spate

end

/- FloodPanel -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

variable {f h : ℕ → ℝ} {F : ℕ → ℕ → ℝ}

theorem Batch.panel [NeZero q] (b : Batch M J₀ n A B L R)
    (e : Cell M J₀ q N x r₀ a₀ L R) (r : Reservoir M 6 D) (hz : 0 ≤ Z)
    (hp : Clean P M) (hs : Clean S M) (hf : ∀ u ∈ P, |f u| ≤ Z) (hh : ∀ v ∈ S, |h v| ≤ Z)
    (hd : d ∈ q.divisors) (hl : l ∈ q.divisors) :
    |∑ u ∈ pocket P q d, ∑ v ∈ pocket S q l, f (d*u) *
      (h (l*v) * loss q x r₀ a₀ N A ((d*u).lcm (l*v)))| ≤
      8*(Z*D)^2 * bind M J₀ n B L R q := by
  have h1 : ∀ u ∈ pocket P q d, d*u ∈ P := fun _ hu =>
    (mem_filter.mp (pocket_mem hu)).1
  have h2 : ∀ v ∈ pocket S q l, l*v ∈ S := fun _ hv =>
    (mem_filter.mp (pocket_mem hv)).1
  have hb := b.subunit e r hz (hp.ok q d) (hs.ok q l)
    (f := fun u => f (d*u)) (h := fun v => h (l*v))
    (fun _ hu => hf _ (h1 _ hu)) (fun _ hv => hh _ (h2 _ hv))
  let p (i : ℕ) : ℝ := if (i:ℤ) ∣ r₀-a₀ then 1 else 0
  have hn : ∀ i, |p i| ≤ 1 := fun i => by unfold p;split <;> norm_num
  refine le_trans (b := |p d * p l *
    (∑ u ∈ pocket P q d, ∑ v ∈ pocket S q l,
      f (d*u) * (h (l*v) * loss q x r₀ a₀ N A (u.lcm v)))|) ?_ ?_
  · apply le_of_eq
    congr 1
    simp only [mul_sum]
    refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
    rw [loss_factor (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors hl)
      (hp.2 _ (h1 u hu)) (hs.2 _ (h2 v hv))]
    unfold p
    ring
  rw [abs_mul,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left (abs_nonneg _) (hn d)).trans (hn l))).trans hb

end
end Linnik2.Rill.Spate

end

/- FloodWidth -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

variable {f h : ℕ → ℝ} {F : ℕ → ℕ → ℝ}

theorem Batch.shelf [NeZero q] (b : Batch M J₀ n A B L R)
    (e : Cell M J₀ q N x r₀ a₀ L R) (r : Reservoir M 6 D) (hz : 0 ≤ Z)
    (hp : Clean P M) (hs : Clean S M) (hf : ∀ u ∈ P, |f u| ≤ Z) (hh : ∀ v ∈ S, |h v| ≤ Z) :
    |∑ u ∈ P, ∑ v ∈ S, f u * (h v * loss q x r₀ a₀ N A (u.lcm v))| ≤
      8*Z^2*D^4 * bind M J₀ n B L R q := by
  rw [distribute (q:=q) P]
  simp_rw [distribute (q:=q) S]
  let K := 8*(Z*D)^2*bind M J₀ n B L R q
  have he (d : ℕ) (hd : d ∈ q.divisors) :
      |∑ u ∈ pocket P q d, ∑ l ∈ q.divisors, ∑ v ∈ pocket S q l,
        f (d*u) * (h (l*v) * loss q x r₀ a₀ N A ((d*u).lcm (l*v)))| ≤
        ∑ _l ∈ q.divisors, K := by
    rw [sum_comm]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ hl =>
      b.panel e r hz hp hs hf hh hd hl)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum he).trans ?_)
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have hq := r.modulus e.size
  have hk : 0 ≤ K := mul_nonneg (by positivity) (b.bind_nn q)
  refine le_trans (b := D*(D*K)) ?_ (le_of_eq (by unfold K;ring))
  exact mul_le_mul hq (mul_le_mul_of_nonneg_right hq hk) (by positivity)
    (zero_le_one.trans r.one)

end
end Linnik2.Rill.Spate

end

/- FloodSmall -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

variable {f h : ℕ → ℝ} {F : ℕ → ℕ → ℝ}

variable {W : ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

theorem Batch.short [NeZero q] (b : Batch M J₀ n A B L R) (hq : q ≤ M^6)
    (hM : m ∈ Icc 1 (M^2)) : |loss q x r₀ a₀ N A m| ≤ 2 := by
  by_cases he : ∃ y, (q:ℤ) ∣ y-r₀ ∧ (m:ℤ) ∣ y-a₀
  · obtain ⟨y,hy,hz⟩ := he
    have he' : ap q r₀ * ap m a₀ = ap (q.lcm m) y := by
      rw [ap_congr hy,ap_congr hz]
      exact funext fun t => (ap_lcm _ _ _ t).symm
    obtain ⟨hm,ht⟩ := mem_Icc.mp hM
    have hl := Nat.lcm_pos (NeZero.pos q) (show 0 < m from hm)
    have hi : q.lcm m ∈ Icc 1 (M^8) := mem_Icc.mpr ⟨hl,(Nat.lcm_le_mul (NeZero.pos q) hm).trans
      ((Nat.mul_le_mul hq ht).trans_eq (pow_add M 6 2).symm)⟩
    rw [loss,he',delta_saw hl (b.period _ hi) _ _ _ b.pos]
    exact (abs_sub _ _).trans ((add_le_add (saw_small _) (saw_small _)).trans_eq (by norm_num))
  have he' : ap q r₀ * ap m a₀ = 0 := by
    funext y
    simp only [Pi.mul_apply,ap,ite_mul,one_mul,zero_mul,←ite_and,Pi.zero_apply]
    exact ite_eq_right (fun h => he ⟨y,h⟩)
  rw [loss,he',delta_zero,abs_zero]
  norm_num

theorem Batch.crude [NeZero q] (b : Batch M J₀ n A B L R) (hq : q ≤ M^6)
    (hp : Clean P M) (hs : Clean S M)
    (hf : ∀ u ∈ P, |f u| ≤ Z) (hh : ∀ v ∈ S, |h v| ≤ Z) (hz : 0 ≤ Z) :
    |∑ u ∈ P, ∑ v ∈ S, f u * (h v * loss q x r₀ a₀ N A (u.lcm v))| ≤
      2 * Z^2 * M^2 := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans
    (b := ∑ _u ∈ P, ∑ _v ∈ S, Z*(Z*2)) (sum_le_sum ?_) ?_)
  · intro u hu
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv => ?_)
    obtain ⟨hu₁,hu₂⟩ := mem_Icc.mp (hp.1 hu)
    obtain ⟨hv₁,hv₂⟩ := mem_Icc.mp (hs.1 hv)
    have ha : u.lcm v ∈ Icc 1 (M^2) :=
      mem_Icc.mpr ⟨Nat.lcm_pos hu₁ hv₁, (Nat.lcm_le_mul hu₁ hv₁).trans
        ((Nat.mul_le_mul hu₂ hv₂).trans_eq (sq M).symm)⟩
    rw [abs_mul,abs_mul]
    exact mul_le_mul (hf _ hu) (mul_le_mul (hh _ hv) (b.short hq ha)
      (abs_nonneg _) hz) (by positivity) hz
  rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul]
  have ha := hp.length
  have hb := hs.length
  refine le_trans (b := (M:ℝ)*(M*(Z*(Z*2)))) (by gcongr) ?_
  exact le_of_eq (by ring)

end
end Linnik2.Rill.Spate

end

/- SpatePool -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

variable {m : ℕ}

theorem thin (h : Reservoir M 6 D) (hm : m ≤ M) :
    (∑ q ∈ Icc 1 (M^6), mass m q 6) ≤ 2 * (M:ℝ)^10 * (m:ℝ)^2 * D^12 := by
  have hc := h.less hm
  have hp := h.one
  refine (average (lanes 6) Prod.snd hc.div hc.one (M^6)).trans ?_
  rw [Nat.cast_pow]
  have h1 : (M:ℝ)^6*((m:ℝ)^6 * D^(2*6)) ≤ (M:ℝ)^10*m^2*D^12 := by
    rw [show (m:ℝ)^6 = m^4 * (m:ℝ)^2 from pow_add _ 4 2]
    calc
      _ ≤ (M:ℝ)^6*(M^4*(m:ℝ)^2*D^(2*6)) := by gcongr
      _ = _ := by ring
  have h2 : (m:ℝ)^(2*6)*D ≤ (M:ℝ)^10*(m:ℝ)^2*D^12 := by
    rw [show (m:ℝ)^(2*6) = m^10 * (m:ℝ)^2 from pow_add _ 10 2]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (by positivity) (Nat.cast_le.mpr hm) _) (by positivity)) (le_self_pow₀ hp
      (by decide : 12 ≠ 0)) (by positivity) (by positivity)
  linarith

theorem pool (h : Reservoir M 6 D) (hm : m ≤ M) (hL : 0 < L) :
    (∑ q ∈ Icc 1 (M^6), dues m q L)^12 ≤
      2 * D^12 * (M:ℝ)^76 * m^11 * L := by
  refine (holder _ _ (fun q _ => dues_pos m q hL) (by decide : 1 ≤ 12)).trans ?_
  simp_rw [dues_pow _ _ hL,←mul_sum]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (thin h hm) (by positivity)) (by positivity)).trans_eq ?_
  rw [Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_pow]
  ring

end
end Linnik2.Rill.Spate

end

/- SpateShare -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

def rate (M : ℕ) (L : ℝ) := ((M:ℝ)^87 * L) ^ ((12:ℝ)⁻¹)

lemma rate_nn (M : ℕ) (hL : 0 < L) : 0 ≤ rate M L := by
  unfold rate
  positivity

lemma rate_pow (M : ℕ) (hL : 0 < L) :
    rate M L ^ 12 = (M:ℝ)^87 * L := by
  unfold rate
  rw [←Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem share (h : Reservoir M 6 D) (hL : 0 < L) (hd : 1 ≤ d) :
    (∑ q ∈ Icc 1 (M^6), dues (M/d) q (L/d)) ≤ 2 * D * rate M L * (1/d:ℝ) := by
  have hp := h.one
  have ha : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hr := rate_nn M hL
  apply le_of_pow_le_pow_left₀ (n:=12) (by decide) (by positivity)
  refine (pool h (Nat.div_le_self M d) (div_pos hL ha)).trans ?_
  have hx : ((M/d:ℕ):ℝ) ≤ M * (1/d:ℝ) := by
    rw [←mul_div_assoc,mul_one,le_div_iff₀ ha]
    exact_mod_cast Nat.div_mul_le_self _ _
  rw [mul_pow _ (1/d:ℝ),mul_pow _ (rate M L),mul_pow 2 D,rate_pow M hL]
  refine le_trans (b := 2*D^12*(M:ℝ)^76*(M*(1/d:ℝ))^11*(L/d)) (by gcongr) ?_
  calc
    _ = 2*D^12*(M^87*L)*(1/d:ℝ)^12 := by ring
    _ ≤ _ := by gcongr; norm_num

theorem volume (h : Reservoir M 6 D) (hL : 0 < L) :
    (∑ g ∈ Icc 1 M, ∑ q ∈ Icc 1 (M^6), dues (M/g) q (L/g)) ≤
      2 * D * rate M L * largo M := by
  have hp := h.one
  have hr := rate_nn M hL
  refine (sum_le_sum fun g hg => share h hL (mem_Icc.mp hg).1).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (Rill.charge M) (by positivity)

end
end Linnik2.Rill.Spate

end

/- SpateTotal -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ n A : ℕ}

def cap (M _J₀ n : ℕ) (T D L R : ℝ) :=
  n*((n:ℝ)*(80*T*L*largo M*largo (M^6) + extra T R * (2*D*rate M L*largo M)))

lemma repeat_sum (M : ℕ) (h : 0 < L) (ht : 1 ≤ T) :
    (∑ g ∈ Icc 1 M, ∑ q ∈ Icc 1 (M^6), 80*T*(L/g)/q) ≤
      80*T*L*largo M*largo (M^6) := by
  have he (g q : ℕ) : 80*T*(L/g)/q=80*T*L*(1/(g:ℝ))*(1/(q:ℝ)) := by ring
  simp only [he,←mul_sum,←sum_mul]
  refine mul_le_mul (mul_le_mul_of_nonneg_left (Rill.charge _) (by positivity))
    (Rill.charge _) (by positivity) ?_
  exact mul_nonneg (by positivity) ((sum_nonneg fun _ _ => by positivity).trans (Rill.charge _))

theorem Batch.cap (h : Batch M J₀ n A T L R) (r : Reservoir M 6 D) :
    (∑ q ∈ Icc 1 (M^6), bind M J₀ n T L R q) ≤ Spate.cap M J₀ n T D L R := by
  obtain ⟨k,p,_⟩ := h.plan
  have ht := p.large
  have hr := p.large.trans p.size
  have hx : 0 ≤ extra T R := by unfold extra; positivity
  unfold bind bill tariff Spate.cap
  rw [sum_comm]
  simp only [←mul_sum,sum_add_distrib]
  gcongr
  · exact repeat_sum M h.live ht
  · exact volume r h.live

end
end Linnik2.Rill.Spate

end

/- FloodCounts -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

variable {f h : ℕ → ℝ} {F : ℕ → ℕ → ℝ}

variable {W : ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

variable {E : Finset (I → ℕ)}

theorem Batch.accumulate (b : Batch M J₀ n A B L R) (r : Reservoir M 6 D)
    (hn : Fintype.card I = 6) (hp : ∀ v ∈ E, site W v ∈ Icc 1 (M^6)) :
    (∑ v ∈ E, bind M J₀ n B L R (site W v)) ≤ D^6*Spate.cap M J₀ n B D L R := by
  rw [←sum_fiberwise_of_maps_to hp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (b.cap r) (by
    have := r.one; positivity))
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  simp_rw [show (∑ v ∈ E.filter (fun v => site W v = q), bind M J₀ n B L R (site W v)) =
    ∑ _v ∈ E.filter (fun v => site W v = q), bind M J₀ n B L R q from
    sum_congr rfl fun _ hv => congrArg _ (mem_filter.mp hv).2]
  rw [sum_const,nsmul_eq_mul]
  obtain ⟨h,hu⟩ := mem_Icc.mp hq
  exact mul_le_mul_of_nonneg_right (spread hn h r (fun _ hv => (mem_filter.mp hv).2) hu)
    (b.bind_nn q)

def blockCost (M J₀ n : ℕ) (B D L R Z : ℝ) :=
  Z^6 * ((8*Z^2*D^4)*(D^6*cap M J₀ n B D L R) +
    M^5 * (J₀:ℝ) * D^2 * (2*Z^2*M^2))

theorem Batch.piles (b : Batch M J₀ n A B L R) (r : Reservoir M 6 D)
    (hn : Fintype.card I = 6) (hp : ∀ v ∈ E, site W v ∈ Icc 1 (M^6))
    {δ : ℕ} (hnz : i₁ ≠ i₂) (hd : ∀ d ∈ Icc 1 (M*J₀), ((d*δ).divisors.card : ℝ) ≤ D)
    (Z : ℝ) :
    (∑ v ∈ E, Z^6 * (8*Z^2*D^4 * bind M J₀ n B L R (site W v) +
      if v ∈ danger M J₀ δ i₁ i₂ then 2*Z^2*M^2 else 0)) ≤ blockCost M J₀ n B D L R Z := by
  rw [←mul_sum,sum_add_distrib,←mul_sum,←sum_filter,sum_const,nsmul_eq_mul,blockCost]
  have ha : 0 ≤ Z^2 := sq_nonneg _
  refine mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (b.accumulate r hn hp) (by positivity))
    (mul_le_mul_of_nonneg_right ?_ (by positivity))) (Even.pow_nonneg (by decide) _)
  exact le_trans (Nat.cast_le.mpr (card_le_card fun _ hv => (mem_filter.mp hv).2))
    (danger_bound hn hnz hd)

end
end Linnik2.Rill.Spate

end

/- FloodHinge -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

variable {f h : ℕ → ℝ} {F : ℕ → ℕ → ℝ}

variable {W : ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

structure Board (M J₀ n A N : ℕ) (x : ℤ) (B D L R Z : ℝ)
    (a₁ : I → ℤ) (a₀ : ℤ) (i₁ i₂ : I) : Prop where
  b : Batch M J₀ n A B L R
  r : Reservoir M 6 D
  first : |(x:ℝ)-a₀| ≤ R*L
  last : |(↑(x+N:ℤ):ℝ)-a₀| ≤ R*L
  six : Fintype.card I = 6
  apart : i₁ ≠ i₂
  same : a₁ i₁ = a₁ i₂
  diff : a₀ ≠ a₁ i₁
  pay : ∀ d ∈ Icc 1 (M*J₀), ((d*(a₀-a₁ i₁).natAbs).divisors.card:ℝ) ≤ D
  bound : 0 ≤ Z

variable (b : Board M J₀ n A N x B D L R Z a₁ a₀ i₁ i₂)
include b in
theorem Board.hinge (w : ℤ) (hw : site W v ∈ Icc 1 (M^6)) (hv : v ∈ box I M)
    (hp : Clean P M) (hs : Clean S M)
    (hf : ∀ u ∈ P, |f u| ≤ Z) (hh : ∀ u ∈ S, |h u| ≤ Z) :
    |delta x N A (Rill.line W w a₁ v * (net P f a₀ * net S h a₀))| ≤
      8*Z^2*D^4 * bind M J₀ n B L R (site W v) +
      if v ∈ danger M J₀ (a₀-a₁ i₁).natAbs i₁ i₂ then 2*Z^2*M^2 else 0 := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hw
  have : NeZero (site W v) := ⟨Nat.ne_of_gt hl⟩
  have ht := b.b.bind_nn (site W v)
  have hz : 0 ≤ 8*Z^2*D^4 * bind M J₀ n B L R (site W v) :=
    mul_nonneg (by positivity) ht
  by_cases he : ∃ r₀, Meets W w a₁ v r₀
  · obtain ⟨r₀,hr⟩ := he
    rw [line_bill hr]
    split
    · exact le_add_of_nonneg_of_le hz (b.b.crude hu hp hs hf hh b.bound)
    · next hk =>
      rw [add_zero]
      exact b.b.shelf ⟨hu,hr.order hv b.same b.diff hk,b.first,b.last⟩ b.r b.bound hp hs hf hh
  rw [missing he,zero_mul,delta_zero,abs_zero]
  exact add_nonneg hz (by split <;> positivity)

end
end Linnik2.Rill.Spate

end

/- FloodResult -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

variable {f h : ℕ → ℝ} {F : ℕ → ℕ → ℝ}

variable {W : ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

theorem Board.eight (b : Board M J₀ n A N x B D L R Z a₁ a₀ i₁ i₂)
    {Y₀ : Finset ℕ} {F₀ : I → ℕ → ℝ}
    (hw : 0 < W) (hm : m ≤ M) (hM : W*m^6 ≤ M^6) (w : ℤ)
    (hy : Y₀ ⊆ Icc 1 m) (hp : Clean P M) (hs : Clean S M)
    (hc : ∀ i, ∀ d ∈ Y₀, |F₀ i d| ≤ Z)
    (hf : ∀ u ∈ P, |f u| ≤ Z) (hh : ∀ u ∈ S, |h u| ≤ Z) :
    |delta x N A (run W w a₁ Y₀ F₀ * (net P f a₀ * net S h a₀))| ≤
      blockCost M J₀ n B D L R Z := by
  have hsit : ∀ v ∈ cells I Y₀, site W v ∈ Icc 1 (M^6) :=
    fun _ hv => site_ok b.six hw hM (cell_maps hy hv)
  rw [expand_delta]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (b.b.piles b.r b.six hsit b.apart b.pay Z))
  refine sum_le_sum fun v hv => ?_
  rw [abs_mul]
  exact mul_le_mul (tag_price b.six hv hc)
    (b.hinge w (hsit v hv) (cell_maps (hy.trans (Icc_subset_Icc_right hm)) hv)
      hp hs hf hh) (abs_nonneg _) (by have := b.bound; positivity)

end
end Linnik2.Rill.Spate

end

/- HavenFee -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {M N k q d a H U V : ℕ} {D B R T : ℝ}
variable {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ n : ℕ}

structure Slope (M J₀ n : ℕ) (B T : ℝ) : Prop where
  tall : 16 ≤ T
  huge : 300000 ≤ T
  top : 1 ≤ M
  close : (M:ℝ) ≤ T^1264302
  one : 1 ≤ J₀
  small : (J₀:ℝ) ≤ T^116000
  cuts : 0 ≤ B
  above : B+1 ≤ T
  width : (n:ℝ) ≤ T
  costs : largo (M^6) ≤ T
  costs' : largo M ≤ T
  ratio : largo J₀ ≤ T

lemma Slope.cut (s : Slope M J₀ n B T) :
    rate M (T^9999900) ≤ T^9999520 := by
  have ht : 1 ≤ T := (show (1:ℝ) ≤ 16 by norm_num).trans s.tall
  have h0 := zero_lt_one.trans_le ht
  apply le_of_pow_le_pow_left₀ (n:=12) (by decide) (by positivity)
  rw [rate_pow M (by positivity)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) s.close 87)
    (pow_nonneg h0.le _)).trans ?_
  rw [←pow_mul,←pow_add,←pow_mul]
  exact pow_le_pow_right₀ ht (by decide)

lemma ceiling_two {u v : ℝ} (h : 1 ≤ u) (hv : 300000 ≤ v) :
    (↑(⌈2*u⌉₊+1):ℝ) ≤ u*v := by
  push_cast
  have hc : (⌈2*u⌉₊:ℝ) < 2*u+1 := Nat.ceil_lt_add_one (by linarith)
  linarith [mul_le_mul_of_nonneg_left hv (zero_le_one.trans h)]

lemma extra_le (hp : 300000 ≤ T) : extra T (T^102) ≤ T^310 := by
  have ht : 1 ≤ T := by linarith
  have h0 := zero_lt_one.trans_le ht
  have h1 := (one_le_pow₀ ht : 1 ≤ T^102)
  have h2 : (↑(⌈2*T^102⌉₊+1):ℝ) ≤ T^103 := by
    rw [show (103:ℕ)=102+1 by decide,pow_succ T 102]
    exact ceiling_two h1 hp
  unfold extra
  refine le_trans (b:= T^103*(T^103*(T*T^102*T))) ?_ (le_of_eq ?_)
  · gcongr
    linarith
  rw [←pow_succ',←pow_succ,←pow_add,←pow_add]

lemma Slope.ratioCost (s : Slope M J₀ n B T) :
    extra T (T^102) * (2*T*rate M (T^9999900)*largo M) ≤ T^9999904 := by
  have hp := s.tall
  have ht : 1 ≤ T := by linarith
  have h₁ := extra_le s.huge
  have h₂ : 2*T ≤ T^2 := by nlinarith
  have h3 : 0 ≤ largo M := zero_le_one.trans (largo_one s.top)
  have h4 := s.cut
  have h5 := s.costs'
  have h6 := rate_nn M (pow_pos (zero_lt_one.trans_le ht) 9999900)
  refine le_trans (b:= T^310*(T^2*T^9999520*T)) ?_ ?_
  · gcongr
  rw [←pow_add,←pow_succ,←pow_add]
  exact pow_le_pow_right₀ ht (by decide)

end
end Linnik2.Rill.Spate

end

/- HavenPrice -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {M : ℕ} {B T : ℝ}
variable {J₀ n : ℕ}

lemma Slope.upper (s : Slope M J₀ n B T) :
    cap M J₀ n T T (T^9999900) (T^102) ≤ T^9999907 := by
  have hp := s.huge
  have ht : 1 ≤ T := by linarith
  have h4 : 80*T*T^9999900*largo M*largo (M^6) ≤ T^9999904 := by
    have hv : 0 ≤ largo (M^6) := zero_le_one.trans (largo_one (Nat.one_le_pow _ _ s.top))
    have hu : 0 ≤ largo M := zero_le_one.trans (largo_one s.top)
    have h₁ := s.costs
    have h₂ := s.costs'
    refine le_trans (b:=T*T*T^9999900*T*T) ?_ (le_of_eq ?_)
    · gcongr
      linarith
    rw [mul_assoc T T,←pow_succ',←pow_succ',←pow_succ,←pow_succ]
  have hn := tSum (by linarith : 2 ≤ T) h4 s.ratioCost
  have hw := s.width
  unfold cap
  refine le_trans (b:=T*(T*T^(9999904+1))) ?_ (le_of_eq ?_)
  · have h₀ := zero_le_one.trans ht
    have h₁ := pow_nonneg h₀ (9999904+1)
    have hi := (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg n : (0:ℝ) ≤ n)).trans
      (mul_le_mul_of_nonneg_right hw h₁)
    exact (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg n : (0:ℝ) ≤ n)).trans
      (mul_le_mul_of_nonneg_right hw (mul_nonneg h₀ h₁))
  rw [←pow_succ',←pow_succ']

end
end Linnik2.Rill.Spate

end

/- HavenTotal -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

lemma Slope.good (s : Slope M J₀ n B T) :
    (T^3)^6*((8*(T^3)^2*T^4)*(T^6*cap M J₀ n T T (T^9999900) (T^102))) ≤ T^9999942 := by
  have hp := s.tall
  have ht : 1 ≤ T := by linarith
  have hv := mul_le_mul_of_nonneg_left s.upper (pow_nonneg (zero_le_one.trans ht) 6)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv
    (by positivity : 0 ≤ 8*(T^3)^2*T^4)) (by positivity : 0 ≤ (T^3)^6)).trans ?_
  have he : (8:ℝ) ≤ T := by linarith
  refine le_trans (b:=(T^3)^6*((T*(T^3)^2*T^4)*(T^6*T^9999907))) ?_ (le_of_eq ?_)
  · gcongr
  rw [←pow_mul,←pow_mul,←pow_succ',←pow_add,←pow_add,←pow_add,←pow_add]

lemma Slope.bad (s : Slope M J₀ n B T) :
    (T^3)^6*((M:ℝ)^5*J₀*T^2*(2*(T^3)^2*M^2)) ≤ T^9999942 := by
  have hp := s.tall
  have ht : 1 ≤ T := by linarith
  have hm := s.close
  have hj := s.small
  refine le_trans (b:=(T^3)^6*((T^1264302)^5*T^116000*T^2*(T*(T^3)^2*(T^1264302)^2))) ?_ ?_
  · gcongr
    linarith
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_mul,←pow_succ',←pow_add,←pow_add,
    ←pow_add,←pow_add,←pow_add]
  exact pow_le_pow_right₀ ht (by decide)

lemma Slope.total (s : Slope M J₀ n B T) :
    blockCost M J₀ n T T (T^9999900) (T^102) (T^3) ≤ T^9999943 := by
  rw [blockCost,mul_add]
  exact tSum ((show (2:ℝ) ≤ 16 by norm_num).trans s.tall) s.good s.bad

end
end Linnik2.Rill.Spate

end

/- HavenEpoch -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

variable {X : ℕ}
structure Epoch (X : ℕ) (T B : ℝ) : Prop where
  start : 2 ≤ X
  wall : T^10000000 = X
  tall : 16 ≤ T
  huge : 300000 ≤ T
  tur : Turan B
  above : B+1 ≤ T
  logcap : log X ≤ T/8
  budget : Skew.Budget X T

lemma epoch (B : ℝ) (hb : Turan B) :
    ∀ᶠ X : ℕ in atTop, Epoch X ((X:ℝ)^(0.0000001:ℝ)) B := by
  obtain ⟨C,hC,h⟩ := Skew.budget_exists 0.00000005 (by norm_num)
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.0000001)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hv := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.00000005)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hl := (isLittleO_log_rpow_atTop (r:=0.0000001) (by norm_num)).bound
    (by norm_num : (0:ℝ) < 1/8)
  filter_upwards [eventually_ge_atTop 2, ht.eventually (eventually_ge_atTop 16),
    ht.eventually (eventually_ge_atTop 300000),
    ht.eventually (eventually_ge_atTop (B+1)),hv.eventually (eventually_ge_atTop C),
    tendsto_natCast_atTop_atTop.eventually hl] with X hx ha hhg hu hv hl
  have h0 : 0 < (X:ℝ) := by positivity
  have hk := h X hx
  have hh : C*(X:ℝ)^(0.00000005:ℝ) ≤ (X:ℝ)^(0.0000001:ℝ) :=
    (mul_le_mul_of_nonneg_right (show C ≤ (X:ℝ)^(0.00000005:ℝ) from hv)
      (by positivity : 0 ≤ (X:ℝ)^(0.00000005:ℝ))).trans_eq
        (by rw [←rpow_add h0, show (0.00000005:ℝ)+0.00000005=0.0000001 by norm_num])
  refine ⟨hx,?_,ha,hhg,hb,hu,?_,hk.one.trans hh,fun n hn => (hk.div n hn).trans hh,
    hk.harmonic.trans hh⟩
  · rw [←rpow_mul_natCast h0.le,
      show (0.0000001:ℝ)*(↑(10000000:ℕ):ℝ) = 1 by norm_num,rpow_one]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg h0.le _)] at hl
  exact (le_abs_self _).trans (hl.trans_eq (by ring))

end
end Linnik2.Rill.Spate

end

/- HavenBounds -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

variable {X : ℕ}
variable (e : Epoch X T B)
include e

lemma Epoch.large : 1 ≤ T := (by norm_num : (1:ℝ) ≤ 16).trans e.tall

lemma Epoch.tiny {d i : ℕ} (hd : (d:ℝ) ≤ T^i) (hi : i ≤ 10000000) :
    d ≤ X := Nat.cast_le (α:=ℝ) |>.mp (hd.trans ((pow_le_pow_right₀ e.large hi).trans_eq e.wall))

lemma Epoch.logarithm (hd : 1 ≤ d) (hl : d ≤ X) : largo d ≤ T := by
  have h := log_le_log (by positivity : (0:ℝ)<d) (Nat.cast_le (α:=ℝ) |>.mpr hl)
  unfold largo
  linarith [e.tall,e.logcap]

lemma Epoch.binary : ((Nat.log 2 X+1:ℕ):ℝ) ≤ T := by
  have hx := e.start
  have hx' := Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  have h := log_le_log (by positivity : (0:ℝ) < 2^(Nat.log 2 X))
    (show (2:ℝ)^(Nat.log 2 X) ≤ X by exact_mod_cast hx')
  rw [Real.log_pow] at h
  push_cast
  linarith [e.tall,e.logcap,mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 X))]

lemma Epoch.ceiling :
    T^115999 ≤ (⌊T^116000⌋₊:ℝ) := by
  have ht : 1 ≤ T^115999 := one_le_pow₀ e.large
  have h (u v : ℝ) (ha : 1 ≤ u) (hb : u*16 ≤ v) : u ≤ (⌊v⌋₊:ℝ) := by
    linarith [Nat.lt_floor_add_one v]
  have hs : T^115999*16 ≤ T^116000 := (mul_le_mul_of_nonneg_left e.tall
    (zero_le_one.trans ht)).trans_eq (pow_succ T 115999).symm
  exact h _ _ ht hs

lemma Epoch.small : (⌊T^116000⌋₊:ℝ) ≤ T^116000 :=
  Nat.floor_le (pow_nonneg (zero_le_one.trans e.large) _)

lemma Epoch.slope (hm : 1 ≤ M) (ha : (M:ℝ) ≤ T^1264302) :
    Slope M ⌊T^116000⌋₊ (Nat.log 2 X+1) B T := by
  have hz := (one_le_pow₀ e.large).trans e.ceiling
  have hj : 1 ≤ ⌊T^116000⌋₊ := by exact_mod_cast hz
  refine ⟨e.tall,e.huge,hm,ha,hj,e.small,zero_le_one.trans e.tur.1,e.above,e.binary,
    e.logarithm (Nat.one_le_pow _ _ hm) ?_,e.logarithm hm (e.tiny ha (by decide)),
    e.logarithm hj (e.tiny e.small (by decide))⟩
  apply e.tiny (i:=1264302*6) _ (by decide)
  rw [Nat.cast_pow,pow_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) ha _

end
end Linnik2.Rill.Spate

end

/- HavenReservoir -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

variable {X : ℕ}
variable (e : Epoch X T B)
include e

lemma Epoch.boxed (hd : (d:ℝ) ≤ T^20000000) (hp : 1 ≤ d) :
    (d.divisors.card:ℝ) ≤ T := by
  apply e.budget.div
  refine mem_Icc.mpr ⟨hp,?_⟩
  have he : T^20000000 = (X:ℝ)^2 := by rw [←e.wall,←pow_mul]
  exact_mod_cast hd.trans_eq he

lemma Epoch.reservoir (ha : (M:ℝ) ≤ T^1264302) : Reservoir M 6 T := by
  refine ⟨e.large,?_⟩
  intro d hd
  apply e.boxed _ (mem_Icc.mp hd).1
  have h0 := zero_le_one.trans e.large
  have h₁ : (M:ℝ)^6 ≤ T^15171625 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) ha 6).trans
      ((pow_mul T 1264302 6).symm.le.trans (pow_le_pow_right₀ e.large (by decide)))
  have h₂ : (12:ℝ)*M^12 ≤ T^15171625 := by
    have ht : (12:ℝ) ≤ T := (by norm_num : (12:ℝ) ≤ 16).trans e.tall
    refine (mul_le_mul ht (pow_le_pow_left₀ (Nat.cast_nonneg _) ha 12) (by positivity) h0).trans_eq ?_
    rw [←pow_mul,←pow_succ']
  refine le_trans (Nat.cast_le (α:=ℝ) |>.mpr (mem_Icc.mp hd).2) ?_
  norm_num only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.reduceMul]
  exact (tSum (show 2 ≤ T from (by norm_num : (2:ℝ) ≤ 16).trans e.tall)
    h₁ h₂).trans (pow_le_pow_right₀ e.large (by decide))

lemma Epoch.paid (ha : (M:ℝ) ≤ T^1264302)
    {s : ℤ} (hs : s ≠ 0) (hl : |(s:ℝ)| ≤ T^10000010)
    (hd : d ∈ Icc 1 (M*⌊T^116000⌋₊)) :
    ((d*s.natAbs).divisors.card:ℝ) ≤ T := by
  apply e.boxed _ (Nat.mul_pos (mem_Icc.mp hd).1 (Int.natAbs_pos.mpr hs))
  rw [Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs]
  have h₁ : (d:ℝ) ≤ T^1264302*T^116000 := by
    refine le_trans (Nat.cast_le (α:=ℝ) |>.mpr (mem_Icc.mp hd).2) ?_
    rw [Nat.cast_mul]
    exact mul_le_mul ha e.small (by positivity) (pow_nonneg (zero_le_one.trans e.large) _)
  refine (mul_le_mul h₁ hl (abs_nonneg _) ((Nat.cast_nonneg d).trans h₁)).trans ?_
  rw [←pow_add,←pow_add]
  exact pow_le_pow_right₀ e.large (by decide)

end
end Linnik2.Rill.Spate

end

/- HavenBatch -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

variable {X : ℕ}
variable (e : Epoch X T B)
include e

lemma Epoch.batch (hm : 1 ≤ M) (ha : (M:ℝ) ≤ T^1264302)
    (hA : 0 < A) (hper : ∀ d ∈ Icc 1 (M^8), d ∣ A) :
    Batch M ⌊T^116000⌋₊ (Nat.log 2 X+1) A T (T^9999900) (T^102) := by
  have ht := e.large
  have hg := e.huge
  have hu : (120000:ℝ) ≤ T := by linarith
  refine ⟨⟨120000,⟨by decide,ht,?_,?_,?_⟩,?_⟩,by positivity,
    (e.tiny ha (by decide)).trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X),
    hA,hper,?_⟩
  · exact le_self_pow₀ ht (by decide)
  · norm_num
    linarith
  · rw [Nat.cast_add,Nat.cast_one]
    have h' := tSum (by linarith : 2 ≤ T) (e.slope hm ha).small (one_le_pow₀ ht)
    refine (mul_le_mul h' e.small (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans ht) _)).trans ?_
    rw [←pow_add]
    exact pow_le_pow_right₀ ht (by decide)
  · rw [Nat.cast_ofNat]
    refine (mul_le_mul hu (pow_le_pow_left₀ (Nat.cast_nonneg _) ha 8)
      (by positivity) (zero_le_one.trans ht)).trans
        (le_trans ?_ (mul_le_mul_of_nonneg_left e.ceiling (by positivity : 0 ≤ T^9999900)))
    rw [←pow_mul,←pow_succ',←pow_add]
    exact pow_le_pow_right₀ ht (by decide)
  intro d hd
  refine e.boxed ?_ (mem_Icc.mp hd).1
  refine le_trans (Nat.cast_le (α:=ℝ) |>.mpr (mem_Icc.mp hd).2) ?_
  rw [Nat.cast_mul]
  refine (mul_le_mul ha e.small (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans ht) _)).trans ?_
  rw [←pow_add]
  exact pow_le_pow_right₀ ht (by decide)

lemma Epoch.board (hm : 1 ≤ M) (ha : (M:ℝ) ≤ T^1264302)
    (hA : 0 < A) (hper : ∀ d ∈ Icc 1 (M^8), d ∣ A)
    (hx : |(x:ℝ)-a₀| ≤ T^10000002) (hy : |(↑(x+N:ℤ):ℝ)-a₀| ≤ T^10000002)
    (hI : Fintype.card I = 6) (hij : i₁ ≠ i₂)
    (hs : a₁ i₁ = a₁ i₂) (hd : a₀ ≠ a₁ i₁)
    (hl : |((a₀-a₁ i₁:ℤ):ℝ)| ≤ T^10000010) :
    Board M ⌊T^116000⌋₊ (Nat.log 2 X+1) A N x T T (T^9999900) (T^102) (T^3)
      a₁ a₀ i₁ i₂ := by
  have ht := e.large
  refine ⟨e.batch hm ha hA hper,e.reservoir ha,?_,?_,hI,hij,hs,hd,
    fun _ hu => e.paid ha (sub_ne_zero.mpr hd) hl hu,by positivity⟩
  · rw [←pow_add]
    exact hx
  rw [←pow_add]
  exact hy

end
end Linnik2.Rill.Spate

end

/- HavenTwins -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

variable {X : ℕ}
structure Area (N W : ℕ) (T : ℝ) (x : ℤ) (a₁ : I → ℤ) : Prop where
  wheel : 0 < W
  few : (W:ℝ) ≤ T
  four : Fintype.card I = 4
  apart : ∃ i j, a₁ i ≠ a₁ j
  start : ∀ i, |(x:ℝ)-a₁ i| ≤ T^10000002
  finish : ∀ i, |(↑(x+N:ℤ):ℝ)-a₁ i| ≤ T^10000002
  span : ∀ i j, |((a₁ i-a₁ j:ℤ):ℝ)| ≤ T^10000010

theorem Epoch.four (e : Epoch X T B) (r : Area N W T x a₁)
    (hm : 1 ≤ m) (hl : (m:ℝ) ≤ T^1264301)
    (hA : 0 < A) (hper : ∀ d ∈ Icc 1 ((W*m)^8), d ∣ A)
    (w : ℤ) (hp : Clean P m) {F₀ : I → ℕ → ℝ}
    (hc : ∀ i, ∀ d ∈ P, |F₀ i d| ≤ T^3) :
    |delta x N A (pairField W w a₁ P F₀)| ≤ T^9999943 := by
  have ht := e.large
  have hw := r.wheel
  have he : m ≤ W*m := Nat.le_mul_of_pos_left m hw
  have hM := hm.trans he
  have hu : (↑(W*m):ℝ) ≤ T^1264302 := by
    rw [Nat.cast_mul]
    exact (mul_le_mul r.few hl (Nat.cast_nonneg _) (zero_le_one.trans ht)).trans_eq
      (pow_succ' T 1264301).symm
  have hq : Clean P (W*m) := ⟨hp.1.trans (Icc_subset_Icc_right he),hp.2⟩
  have hw' : W*m^6 ≤ (W*m)^6 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 6 ≠ 0) W)
  obtain ⟨i,j,hij⟩ := r.apart
  let u : ↥(univ.erase i) := ⟨j,mem_erase.mpr
    ⟨fun h => hij (congrArg a₁ h.symm),mem_univ _⟩⟩
  let c (p : ↥(univ.erase i) × Bool) := a₁ p.1.val
  have b := e.board (a₁:=c) (i₁:=(u,true)) (i₂:=(u,false)) hM hu hA hper
    (r.start i) (r.finish i) (duplicates i r.four) (by simp) rfl hij (r.span i j)
  rw [splitField i]
  exact (b.eight hw he hw' w hp.1 hq hq (fun p => hc p.1.val)
    (hc i) (hc i)).trans (e.slope hM hu).total

end
end Linnik2.Rill.Spate

end

/- HavenField -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

variable {X : ℕ}
theorem Epoch.center (e : Epoch X T B) (r : Area N W T x a₁)
    (hm : 1 ≤ m) (hl : (m:ℝ) ≤ T^1264301) (hy : m+1 ≤ X)
    (hA : 0 < A) (hper : ∀ d ∈ Icc 1 ((W*m)^8), d ∣ A)
    (w : ℤ) (hp : P ⊆ Icc 1 m) {C : ℝ} (hc : 1 ≤ C) :
    |delta x N A (field W w a₁ P C)| ≤ T^9999944 := by
  rw [unfold_field hm hp,linear]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _u : I → Bool, T^9999943 := by
      refine sum_le_sum fun u _ => ?_
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (pick_small hc u)).trans ?_
      exact e.four r hm hl hA hper w (clean_sheet m) (fun i _ hd =>
        flip_price e.budget hy P (u i) hd)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,r.four,Fintype.card_bool]
      have ht := e.tall
      exact (mul_le_mul_of_nonneg_right (by norm_num; exact ht : ((2:ℕ)^4:ℕ) ≤ T)
        (pow_nonneg (zero_le_one.trans e.large) _)).trans_eq (pow_succ' T 9999943).symm

end
end Linnik2.Rill.Spate

end

/- ArcAxis -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

variable {X : ℕ}
open Sieve Sieve.Shell Cubes Cubes.AP Wheel
variable {b H₀ V u r₁ : ℕ} {Y : I → ZMod X} {k₁ : I → Bool}
variable [NeZero X]

omit [NeZero X] in
lemma Epoch.horizon (e : Epoch X T B) (hu : (W:ℝ) ≤ T) :
    (W*(X:ℝ)+1)+W*(X:ℝ) ≤ T^10000002 := by
  have h : W*(X:ℝ) ≤ T^10000001 :=
    (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)).trans_eq
      (by rw [←e.wall,←pow_succ'])
  have ht : 1 ≤ T^10000001 := one_le_pow₀ e.large
  have hs : T^10000001 * 16 ≤ T^10000002 := (mul_le_mul_of_nonneg_left e.tall
    (zero_le_one.trans ht)).trans_eq (pow_succ T 10000001).symm
  linarith only [h,ht,hs]

end
end Linnik2.Rill.Spate

end

/- ArcArea -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

variable {X : ℕ}
open Sieve Sieve.Shell Cubes Cubes.AP Wheel
variable {b H₀ V u r₁ : ℕ} {Y : I → ZMod X} {k₁ : I → Bool}
variable [NeZero X]

lemma Epoch.area (e : Epoch X T B) (hw : 0 < W) (hu : (W:ℝ) ≤ T)
    (hi : Fintype.card I = 4) (hh : ∃ i j, Y i ≠ Y j) (k₁ : I → Bool)
    (ha : a ≤ b) (hb : b ≤ X) :
    Area (W*(b-a)) W T ((W:ℤ)*a-1) (affineOffset W Y k₁) := by
  have hn := e.horizon hu
  refine ⟨hw,hu,hi,?_,?_,?_,?_⟩
  · obtain ⟨i,j,hij⟩ := hh
    exact ⟨i,j,affine_distinct hw hij k₁⟩
  · exact fun i => (abs_sub _ _).trans
      ((add_le_add (physical_end (ha.trans hb)) (affine_max i)).trans hn)
  · have he : (W:ℤ)*a-1+↑(W*(b-a):ℕ) = (W:ℤ)*b-1 := by
      rw [Nat.cast_mul,Nat.cast_sub ha]
      ring
    rw [he]
    exact fun i => (abs_sub _ _).trans ((add_le_add (physical_end hb) (affine_max i)).trans hn)
  intro i j
  rw [Int.cast_sub]
  exact (abs_sub _ _).trans ((add_le_add ((affine_max i).trans
    (le_add_of_nonneg_right zero_le_one)) (affine_max j)).trans (hn.trans
      (pow_le_pow_right₀ e.large (by decide))))

omit [NeZero X] in
lemma Epoch.room (e : Epoch X T B) (hl : (m:ℝ) ≤ T^1264301) : m+1 ≤ X := by
  apply e.tiny (i:=1264301+1) _ (by decide)
  rw [Nat.cast_add,Nat.cast_one]
  exact tSum ((by norm_num : (2:ℝ) ≤ 16).trans e.tall) hl (one_le_pow₀ e.large)

end
end Linnik2.Rill.Spate

end

/- ArcDelta -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

variable {X : ℕ}
open Sieve Sieve.Shell Cubes Cubes.AP Wheel
variable {b H₀ V u r₁ : ℕ} {Y : I → ZMod X} {k₁ : I → Bool}
variable [NeZero X]

theorem Epoch.shifted (e : Epoch X T B) (hW : (wheel n:ℝ) ≤ T)
    (hi : Fintype.card I = 4) (hh : ∃ i j, Y i ≠ Y j) (k₁ : I → Bool)
    (hm : 1 < m) (hl : (m:ℝ) ≤ T^1264301) (hr : r < wheel n)
    (ha : a ≤ b) (hb : b ≤ X) :
    |(𝔼 j : ZMod X, segment a b j * onSites n m r Y k₁ (sample (band n m).num j)) -
       (↑(b-a:ℕ):ℝ)/X*(𝔼 v, onSites n m r Y k₁ v)| ≤ T^9999944 / X := by
  have hw : 0 < wheel n := by omega
  have h₀ : 1 ≤ TZPS.sqfHarmonic (wheel n) m := by
    rw [←mass_id]
    exact mass_lower (band n m).law ((band n m).prepare hm).zero
  have hsub : cleanSet n m ⊆ Icc 1 m := filter_subset _ _
  have hseg := to_segment (X:=X) hr (onWheel n m Y k₁) a hb (fullPeriod n m)
  rw [complete_wheel] at hseg
  have he (j : ZMod X) : onWheel n m Y k₁ (r+(wheel n:ℤ)*j.val) =
      onSites n m r Y k₁ (sample (band n m).num j) := by
    simp only [compare_integrand,Int.cast_natCast]
    rfl
  simp_rw [he] at hseg
  rw [hseg,abs_div,Nat.abs_cast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact e.center (e.area hw hW hi hh k₁ ha hb) hm.le hl (e.room hl)
    (Nat.mul_pos hw (full_pos _ _)) (fun _ hd => full_div hd) r hsub h₀

end
end Linnik2.Rill.Spate

end

/- ArcZone -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

variable {X : ℕ}
open Sieve Sieve.Shell Cubes Cubes.AP Wheel
variable {b H₀ V u r₁ : ℕ} {Y : I → ZMod X} {k₁ : I → Bool}
variable [NeZero X] [DecidableEq I]

theorem Epoch.zone_bound [Nonempty I] (e : Epoch X T B) (hW : (wheel n:ℝ) ≤ T)
    (hi : Fintype.card I = 4) (hh : ∃ i j, Y i ≠ Y j) (k₁ : I → Bool)
    (hm : 1 < m) (hl : (m:ℝ) ≤ T^1264301) (hr : r < wheel n)
    (hprod : (∏ p, (band n m).muler p) ≤ uniformK *
      Shell.mass (Rings (band n m).num) (band n m).muler (divisors (band n m).num m)) :
    |𝔼 j : ZMod X, Sieve.zone (fun i => (Y i).val) k₁ j *
      onSites n m r Y k₁ (sample (band n m).num j)| ≤
      T^9999944 / X + uniformK^Fintype.card I *
        finePenalty I (Rings (band n m).num) ((band n m).flags (Shell.diff Y k₁)) := by
  obtain ⟨a,b,ha,hb,h⟩ := neatZone (X:=X) (fun i => (Y i).val) k₁
  rw [h]
  have ht := e.shifted hW hi hh k₁ hm hl hr ha hb
  have hf := model_bound k₁ Y r hm hprod
  have hw : (↑(b-a:ℕ):ℝ)/X ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (Nat.sub_le b a).trans hb)
    (Nat.cast_nonneg _)
  exact join_errors ht hf (by positivity) hw

end
end Linnik2.Rill.Spate

end

/- ArcApart -/
section
namespace Linnik2.Rill.Spate
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

variable {X : ℕ}
open Sieve Sieve.Shell Cubes Cubes.AP Wheel
variable {b H₀ V u r₁ : ℕ} {Y : I → ZMod X} {k₁ : I → Bool}
variable [NeZero X] [DecidableEq I] [Nonempty I]

theorem Epoch.separated (e : Epoch X T B) (hW : (wheel n:ℝ) ≤ T)
    (hi : Fintype.card I = 4) (hh : ∃ i j, Y i ≠ Y j)
    (hm : 1 < m) (hl : (m:ℝ) ≤ T^1264301) (hr : r < wheel n)
    (hprod : (∏ p, (band n m).muler p) ≤ uniformK *
      Shell.mass (Rings (band n m).num) (band n m).muler (divisors (band n m).num m)) :
    |Sieve.centered Y (Words.steep n m r)| ≤ ∑ k, (T^9999944/X + feeAt n m Y k) := by
  let w (i : I) := (Y i).val
  have j (x : ZMod X) : (∏ i, (Words.steep n m r (x-Y i)-1)) =
      ∑ k, Sieve.zone w k x * onSites n m r Y k (sample (band n m).num x) := by
    simp only [Sieve.zone,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]
    exact prod_congr rfl fun i _ => (band n m).at_site (target n m r) m x Y (wrap w x) rfl i
  unfold Sieve.centered
  simp_rw [j,partial_sum]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun k _ => e.zone_bound hW hi hh k hm hl hr hprod)

end
end Linnik2.Rill.Spate

end

/- BasinBound -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter AP
open scoped BigOperators Topology Classical
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I] {M m n N B z y r X : ℕ}
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable {ε : ℝ}
open Linnik2.Skew.Band.Mean
variable {T E : ℝ} [NeZero N]
structure AtBasin (B N y : ℕ) (T E : ℝ) : Prop where
  age : Rill.Spate.Epoch N T E
  wheel_small : (wheel B:ℝ) ≤ T
  length : 1 < y
  limit : (y:ℝ) ≤ T^1264301
  mass_bound : (∏ p, (band B y).muler p) ≤ uniformK *
    Shell.mass (Rings (band B y).num) (band B y).muler (divisors (band B y).num y)
  denom : Skew.Band.mass (↑(wheel B*N:ℕ):ℝ) ≤ 2*log (↑(wheel B*N:ℕ):ℝ)

theorem AtBasin.compare [Nonempty I] (h : AtBasin B N y T E)
    (hr : 0 < r) (hr' : r < wheel B) (hi : Fintype.card I = 4)
    {p q : I} (hp : p ≠ q) (Y : I → ZMod N) :
    Sieve.centered Y (steep B y r) ≤ (∑ k, (T^9999944/N + Rill.feeAt B y Y k)) +
      chargePoint p q Y (spike B N) := by
  by_cases hh : ∃ i j, Y i ≠ Y j
  · exact le_add_of_le_of_nonneg (le_of_abs_le
      (h.age.separated h.wheel_small hi hh h.length h.limit hr' h.mass_bound))
        (charge_nn p q Y (spike_nn _ _))
  rw [charge_eq hp hh]
  have he : y ≤ wheel B*N :=
    (h.age.tiny h.limit (by decide)).trans (Nat.le_mul_of_pos_left _ (by omega))
  exact le_add_of_nonneg_of_le (sum_nonneg (fun k _ => add_nonneg (by positivity) (fee_nonneg _ _ _ _))) (le_of_abs_le
      (flat Y hi hh hr hr' h.length he h.denom))

end
end Linnik2.Cubes.Words

end

/- BasinVolume -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter AP
open scoped BigOperators Topology Classical
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I] {M m n N B z y r X : ℕ}
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable {ε : ℝ}
open Linnik2.Skew.Band.Mean
variable {T E : ℝ} [NeZero N]
variable [NeZero M]

theorem Frame.volume_basin (h : Frame (band n.factorial y) n.factorial N A)
    (e : AtBasin n.factorial N y T E) (he : 0 ≤ ε)
    (hb : Safe n.factorial M m (exponent (Vertex I)) (band n.factorial y).support ε)
    (hn : 0 < n) (hd : drift (Vertex I) n ≤ 1) (hd' : drift (Vertex I) n ≤ ε)
    (hi : Fintype.card (Vertex I) = 4) (hr : 0 < r) (hr' : r < wheel n.factorial)
    (ha : T^9999944/N ≤ ε)
    (ht : (m.factorial:ℝ)^2 * spike n.factorial N ≤ (M:ℝ)^m * ε) :
    volume (shifts N A) (steep n.factorial y r-1) ≤
      (uniformK^Fintype.card (Vertex I) * budget (Vertex I) + 1) * ε := by
  let : Nonempty (Vertex I) := ⟨⟨∅,by simp⟩⟩
  have : Nontrivial (Vertex I) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨p,q,hp⟩ := exists_pair_ne (Vertex I)
  rw [GridCS.expansion,add_mul,one_mul]
  apply le_trans _ (expect_const (univ_nonempty (α:=I → WordSpace M m)) _).le
  refine expect_le_expect fun v _ => ?_
  apply (expect_le_expect (s:=univ) fun u _ =>
    e.compare hr hr' hi hp (vertex (shifts N A) u v)).trans
  rw [expect_add_distrib]
  refine add_le_add ?_ (h.charge (Nat.factorial_pos _) v hp (spike_nn _ _) ht)
  let F := uniformK^Fintype.card (Vertex I)
  have hF : 1 ≤ F := one_le_pow₀ K_one
  rw [partial_sum,budget,mul_left_comm,mul_assoc,←card_univ (α:=Vertex I → Bool),
    ←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun k _ => ?_
  simp only [Rill.feeAt]
  rw [expect_add_distrib,expect_const univ_nonempty,←mul_expect]
  rw [mul_assoc (uniformK^_),add_mul,one_mul,mul_add]
  refine add_le_add (ha.trans (le_mul_of_one_le_left he hF))
    (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hF))
  apply (expect_le_expect (s:=univ) fun u _ =>
    (band n.factorial y).tariff hn (band_out _ _) hd (delta N A v u k)).trans
  rw [←mul_expect,expect_add_distrib,expect_const univ_nonempty]
  rw [mul_assoc (bulk _),add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hd' (h.loss_avg he hb v k))
    (by unfold bulk; positivity)

end
end Linnik2.Cubes.Words

end

/- BasinBudget -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter AP
open scoped BigOperators Topology Classical
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I] {M m n N B z y r X : ℕ}
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable {ε : ℝ}
open Linnik2.Skew.Band.Mean
variable {T E : ℝ} [NeZero N]
lemma basin_rounding (e : Rill.Spate.Epoch N T E) (he : 0 < ε) (ht : 1/ε ≤ T) :
    T^9999944/N ≤ ε := by
  have hn := NeZero.pos N
  have hl := e.large
  rw [div_le_iff₀ (by positivity),←e.wall]
  have hv := (div_le_iff₀ he).mp ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hl (by decide : 9999944+1 ≤ 10000000)) he.le)
  rw [pow_succ T 9999944,mul_comm ε, mul_assoc]
  exact le_mul_of_one_le_right (by positivity) hv

end
end Linnik2.Cubes.Words

end
