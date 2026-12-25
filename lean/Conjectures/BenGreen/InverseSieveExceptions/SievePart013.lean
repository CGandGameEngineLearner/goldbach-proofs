import Conjectures.BenGreen.InverseSieveExceptions.SievePart012

-- SPDX-License-Identifier: Apache-2.0
/-
The inverse large sieve, after Severin Everglaise, On the inverse large sieve
(18 December 2026), https://hexagonmath.org/abs/2612.04483v1.
Formalization for the Ben Green desk. We use the registered Ostmann
quadratic sieve, character sum and abc libraries.
-/

-- NumericStep
/-!
Two scalar inequalities that suffice uniformly for the entire iteration. The terminal cost uses the gain from matching whole leaves, while the diagonal uses the large size ratio.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C P : Finset ℕ}
    {x y u v w z p q r s : ℝ}

namespace Rates

lemma goal_sq (n : ℕ) (z : ℝ) :
    goal n z ^ 2 = Real.exp (10*z - 120*arch n z) := by
  rw [goal,sq,←Real.exp_add];congr 1;ring

lemma arch_succ (n : ℕ) (z : ℝ) : arch (n+1) z = 2*arch n z := by
  unfold arch;ring

lemma four : 4 ≤ Real.exp 2 := by
  have h := power two (by norm_num) 2
  norm_num at h;exact h

lemma finish (h : FrequencyRoom d k z) (hb : 0 ≤ x) (hx : x ≤ Real.exp z)
    (hs : 1000*arch k z ≤ debt k m) :
    (S.card:ℝ)*(x*4*x)*moment k m z ≤ goal k z ^ 2 := by
  have hz := h.unit
  have ha := h.arch_one k
  rw [goal_sq]
  have hm : 0 < moment k m z := Real.exp_pos _
  refine up (times (times h.width (times (times hx four (by norm_num)) hx hb)
    (by positivity)) (le_refl _) hm.le) ?_
  linarith

lemma step (hz : 1 ≤ z) (ht : x ≤ Real.exp z)
    (hp : 0 ≤ y) (hy : y ≤ Real.exp (debt n m - 420*arch n z)) :
    x*(y*moment n m z + goal (n+1) z) ≤ goal n z ^ 2 := by
  have ha := arch_ge n (zero_le_one.trans hz)
  have hm : 0 < moment n m z := Real.exp_pos _
  have hg : 0 < goal (n+1) z := Real.exp_pos _
  have hh : y*moment n m z ≤ Real.exp (5*z-120*arch n z) :=
    up (times hy (le_refl _) hm.le) (by linarith)
  have hi : goal (n+1) z ≤ Real.exp (5*z-120*arch n z) := by
    rw [goal,arch_succ];exact le_of_eq (by congr 1;ring)
  rw [goal_sq]
  exact up (times ht (plus hh hi) (by positivity)) (by linarith)

lemma debt_large (hk : 1000*Real.log k ≤ Real.log ((2:ℝ)^k)) (m : ℕ) :
    1000*arch k (m*Real.log k) ≤ debt k m := by
  unfold arch debt
  linear_combination (2:ℝ)^k * (m:ℝ) * hk

end Rates

end
end Inverse47

-- Calibration
/-!
Quantitative choices of depth and slot counts. Only the spectator count and the bulk count grow with the ambient variable.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C P : Finset ℕ}
    {x y u v w z p q r s : ℝ}

namespace Rates

def scarcity (k t : ℕ) := 3*Real.log k - Real.log t
def cap (k t n q : ℕ) := Real.exp (q * scarcity k t + 20*(2:ℝ)^n*k*t)
def regularPrice (t : ℕ) := Real.exp (5*t)

/-- Conditions on the constant height and the two numbers of primes. -/
structure Calibration (k t m : ℕ) (z : ℝ) : Prop where
  pos : 1 ≤ (k:ℝ)
  log : 1 ≤ Real.log k
  deep : 1000*Real.log k ≤ Real.log ((2:ℝ)^k)
  long : 4*(2:ℝ)^k*k ≤ (t:ℝ)
  ample : 500*(k:ℝ)^2*t ≤ m
  count : (m:ℝ) = (k:ℝ)^4*t
  base : z = m*Real.log k

namespace Calibration
variable (h : Calibration k t m z)
include h

lemma log_pos : 0 ≤ Real.log k := zero_le_one.trans h.log
lemma kpos : 0 < (k:ℝ) := zero_lt_one.trans_le h.pos
lemma large (hn : n ≤ k) : 4*(2:ℝ)^n*k ≤ (t:ℝ) :=
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn) (by norm_num)) (by positivity)).trans h.long

lemma kl : (k:ℝ) ≤ t := by
  have hv := h.large (Nat.zero_le k)
  rw [pow_zero] at hv
  linarith [h.pos]

lemma t_one : 1 ≤ (t:ℝ) := h.pos.trans h.kl
lemma tpos : 0 < (t:ℝ) := zero_lt_one.trans_le h.t_one

lemma ample' : 500*(k:ℝ)*t ≤ m := by
  refine le_trans ?_ h.ample
  gcongr
  rw [sq];exact le_mul_of_one_le_right (by positivity) h.pos

lemma ample'' : 500*(t:ℝ) ≤ m := by
  refine le_trans ?_ h.ample'
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h.pos) (by positivity)

lemma mil : (m:ℝ) ≤ z := by
  rw [h.base];exact le_mul_of_one_le_right (by positivity) h.log

lemma unit : 1 ≤ z := by linarith [h.t_one,h.ample'',h.mil]
lemma arch_one (n : ℕ) : 1 ≤ arch n z :=
  h.unit.trans (arch_ge n (zero_le_one.trans h.unit))

lemma arch_m (n : ℕ) : (2:ℝ)^n*m ≤ arch n z :=
  mul_le_mul_of_nonneg_left h.mil (by positivity)

lemma arch_t (n : ℕ) : 500*(2:ℝ)^n*k*t ≤ arch n z := by
  have hh := (mul_le_mul_of_nonneg_left h.ample' (show 0 ≤ (2:ℝ)^n by positivity))
  linarith only [hh,h.arch_m n]

lemma arch_log (n : ℕ) : arch n z = (2:ℝ)^n*m*Real.log k := by
  rw [arch,h.base,mul_assoc]

omit h in
lemma depth_log (hn : n ≤ k) : Real.log ((2:ℝ)^n) ≤ k := by
  rw [Real.log_pow]
  exact (mul_le_of_le_one_right (by positivity) (Real.log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < 2) |>.trans (by norm_num))).trans (Nat.cast_le.mpr hn)

end Calibration
end Rates

end
end Inverse47

-- LabelRate
/-!
Ordering all labels costs a logarithmic factor per prime and a leaf permutation factor, with the latter charged exactly once.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C P : Finset ℕ}
    {x y u v w z p q r s : ℝ}

namespace Rates

open Sweep
namespace Calibration
variable {j : ℕ} (h : Calibration k t m z)
include h

lemma arch_kt (n : ℕ) : 1 ≤ (2:ℝ)^n*k*t :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (r_one n) h.pos) h.t_one

lemma label_range (hj : (j:ℝ) ≤ 4*(2:ℝ)^n*k*t) :
    (labelNumber j n m:ℝ) ≤ 2*((2:ℝ)^n*m) := by
  have ht := mul_le_mul_of_nonneg_left h.ample' (show 0 ≤ (2:ℝ)^n by positivity)
  unfold labelNumber;push_cast
  linarith only [ht,hj,h.arch_kt n]

lemma log_labels (hj : (j:ℝ) ≤ 4*(2:ℝ)^n*k*t) :
    Real.log (labelNumber j n m) ≤ Real.log ((2:ℝ)^n) + 5*Real.log k + Real.log t := by
  have hu := h.label_range hj
  rw [h.count] at hu
  have hp := h.kpos
  have ht := h.tpos
  have hx : (0:ℝ) < labelNumber j n m := by unfold labelNumber;positivity
  refine (Real.log_le_log hx hu).trans ?_
  rw [Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow (k:ℝ) 4]
  push_cast
  linarith only [h.log,Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

lemma log_extra (hn : n ≤ k) (hj : (j:ℝ) ≤ 4*(2:ℝ)^n*k*t) :
    (j+2:ℝ)*Real.log ((2:ℝ)^n) ≤ arch n z := by
  have hv : (j+2:ℝ) ≤ 6*(2:ℝ)^n*k*t := by linarith only [hj,h.arch_kt n]
  refine (mul_le_mul hv (depth_log hn) (Real.log_nonneg (r_one n)) (by positivity)).trans ?_
  have hs := mul_le_mul_of_nonneg_left h.ample (show 0 ≤ (2:ℝ)^n by positivity)
  linarith only [hs,h.arch_m n,show 0 ≤ (2:ℝ)^n*k^2*t by positivity]

lemma label_power (hn : n ≤ k) (hj : (j:ℝ) ≤ 4*(2:ℝ)^n*k*t) :
    (labelNumber j n m:ℝ)^labelNumber j n m ≤
    Real.exp (debt n m + 12*arch n z + ((j:ℝ)+(2:ℝ)^n*m)*Real.log t) := by
  have hx : (0:ℝ) < labelNumber j n m := by unfold labelNumber;positivity
  have h₁ := mul_le_mul_of_nonneg_right (h.label_range hj) h.log_pos
  have h₂ : 2*Real.log t ≤ arch n z := by
    have hv := arch_ge n (zero_le_one.trans h.unit)
    linarith only [h.ample'',h.mil,hv,h.t_one,Real.log_le_self h.tpos.le]
  have h₃ := h.log_extra hn hj
  refine up (power (from_log hx (h.log_labels hj)) hx.le _) ?_
  unfold debt
  unfold labelNumber at h₁ ⊢
  push_cast at h₁ ⊢
  linarith only [h₁,h₂,h₃,h.arch_log n]

end Calibration
end Rates

end
end Inverse47

-- LossRate
/-!
The bulk and spectator priors absorb the logarithm per slot. Keep the permutation cost until multiplication by the matched moment.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C P : Finset ℕ}
    {x y u v w z p q r s : ℝ}

namespace Rates

open Sweep
namespace Calibration
variable {j : ℕ} (h : Calibration k t m z)
include h

lemma label_fees (hn : n ≤ k) (hj : (j:ℝ) ≤ 4*(2:ℝ)^n*k*t)
    (ha : BulkRange a b) (hh : (harmonic (primeBand a b))⁻¹ ≤ Real.exp (scarcity k t)) :
    (labelNumber j n m:ℝ)^labelNumber j n m *
      (cap k t n j * (regularPrice t * bulkRate a b n m)) ≤
    Real.exp (debt n m + 30*arch n z) := by
  have h₀ : bulkRate a b n m ≤ Real.exp (((2:ℝ)^n*m)*scarcity k t) := by
    unfold bulkRate
    rw [card_slots]
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      power hh (inv_nonneg.mpr ha.pos.le) (2^n*m)
  have ha₀ : 0 ≤ bulkRate a b n m := bulkRate_nn ha n m
  have h₁ := mul_le_mul_of_nonneg_right
    (show (j:ℝ) ≤ (2:ℝ)^n*m by
      have hv := mul_le_mul_of_nonneg_left h.ample' (show 0 ≤ (2:ℝ)^n by positivity)
      linarith only [hv,hj,h.arch_kt n]) h.log_pos
  have h₂ : 5*(t:ℝ) ≤ arch n z := by
    linarith only [h.ample'',h.mil,arch_ge n (zero_le_one.trans h.unit),h.t_one]
  unfold cap regularPrice
  refine up (times (h.label_power hn hj) (times (le_refl _) (times (le_refl _) h₀ ha₀)
    (by positivity)) (by positivity)) ?_
  unfold scarcity
  linarith only [h₁,h₂,h.arch_t n,h.arch_log n,h.arch_one n]

lemma loss_bound (hn : n ≤ k) (hj : (j:ℝ) ≤ 4*(2:ℝ)^n*k*t)
    (ha : BulkRange a b) (hh : (harmonic (primeBand a b))⁻¹ ≤ Real.exp (scarcity k t))
    (hx : Real.exp (498*arch n z) ≤ x/8) :
    loss a b n m j (cap k t n j) (regularPrice t) (x/8) ≤
    Real.exp (debt n m - 420*arch n z) := by
  dsimp only [loss]
  rw [←mul_div_assoc]
  exact up (quotient (h.label_fees hn hj ha hh) hx) (by linarith [h.arch_one n])

end Calibration

lemma loss_nn (k t n m j : ℕ) (ha : BulkRange a b) (hx : 0 ≤ x) :
    0 ≤ loss a b n m j (cap k t n j) (regularPrice t) (x/8) := by
  have := bulkRate_nn ha n m
  unfold loss cap regularPrice;positivity

end Rates

end
end Inverse47

-- Payment
/-!
The internal histories, the small nonbulk prime factors and the prior on the giant choices fit in the remaining budget.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C P : Finset ℕ}
    {x y u v w z p q r s : ℝ}

namespace Rates

open Sweep
namespace Calibration
variable {j : ℕ} (h : Calibration k t m z)
include h

lemma price_le : regularPrice t ≤ Real.exp z :=
  Real.exp_le_exp.mpr (by linarith [h.ample'',h.t_one,h.mil])

lemma tax_le {g : RoundBox} (hn : n ≤ k) (hj : (g.U.count:ℝ) ≤ 2*(2:ℝ)^n) :
    tax g (regularPrice t) ≤ Real.exp z := by
  have hr : (2:ℝ)^n ≤ t := by
    have hh := le_mul_of_one_le_right (show 0 ≤ 4*(2:ℝ)^n by positivity) h.pos
    linarith [h.large hn,r_one n]
  refine up (times (times four (power two (by norm_num) g.U.count) (by positivity))
    (le_refl _) (Real.exp_pos _).le) ?_
  linarith [h.ample'',h.t_one,h.mil]

lemma bill_le (hn : n ≤ k) (hj : (j:ℝ) ≤ 2*(2:ℝ)^n*k) :
    Recipe.primeBill j (regularPrice t) ≤ Real.exp (5*arch n z) := by
  have hj' : ((j+j:ℕ):ℝ) ≤ t := by push_cast;linarith only [hj,h.large hn]
  have he : ((j+j:ℕ):ℝ) ≤ Real.exp t := small (by linarith)
  have hz : 1 ≤ Real.exp ((t:ℝ)+5*t) := one (by positivity)
  have hp := plus hz (times he (le_refl (Real.exp (5*t))) (Real.exp_pos _).le)
  refine up (power hp (by positivity) (j+j)) ?_
  have hh : ((j+j:ℕ):ℝ)*((t:ℝ)+5*t+1) ≤ (4*(2:ℝ)^n*k)*(7*t) := by
    gcongr
    · push_cast;linarith
    · linarith [h.t_one]
  linarith only [hh,h.arch_t n,h.arch_one n]

lemma rates_le (hd : d.R = 1) (hc : (C.card:ℝ) ≤ 4*(2:ℝ)^n*k*t)
    (hp : (P.card:ℝ) ≤ 4*(2:ℝ)^n*k*t) : d.rates C P ≤ Real.exp (5*arch n z) := by
  rw [Survey.rates,hd,mul_one]
  refine up (times (times four (power (small (u:=3) (by norm_num : (3:ℝ) ≤ 3+1))
    (by norm_num) C.card) (by positivity)) (power (small (u:=32) (by norm_num))
    (by norm_num) P.card) (by positivity)) ?_
  linarith only [hc,hp,h.arch_t n,h.arch_one n]

end Calibration
end Rates

end
end Inverse47

-- Centres
/-!
The nominal centres encode all future log gaps at once. Doubling the remaining boxes doubles every remaining gap.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C D : Finset ℕ}
    {x y u v w z p q r s : ℝ}

open RoundBox Rates
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {c : Scale}

def Spaced (A G : ℝ) : List RoundBox → Prop
  | [] => True
  | g::gs => 0 ≤ g.e ∧ A + target gs - g.u = G ∧ Spaced (A+g.d/2) G gs

lemma Spaced.swell {A G : ℝ} (h : Spaced A G gs) :
    Spaced (A+A) (G+G) (RoundBox.swell gs) := by
  induction gs generalizing A with
  | nil => trivial
  | cons g gs ih =>
    obtain ⟨he,hg,ht⟩ := h
    change Spaced (A+A) (G+G) (g.twice::RoundBox.swell gs)
    rw [Spaced,target_swell]
    refine ⟨add_nonneg he he,?_,?_⟩
    · change A+A + (target gs+target gs) - (g.u+g.u) = G+G
      linarith
    · rw [show A+A + g.twice.d/2 = (A+g.d/2)+(A+g.d/2) by
        change A+A+(g.d+g.d)/2 = _;ring]
      exact ih ht

def Vcap (n : ℕ) (z : ℝ) := Real.exp (501*arch n z - 400*z)
def Kcap (k n : ℕ) (z : ℝ) := Real.exp (10000*((n:ℝ)+1)*arch k z)

structure LocatedScale (k n : ℕ) (z : ℝ) (c : Scale) (gs : List RoundBox) : Prop where
  gaps : Spaced c.A (500*arch n z) gs
  small : c.E + RoundBox.spread gs ≤ arch n z / 2
  freq : c.V ≤ Vcap n z
  slope : c.K ≤ Kcap k n z
  pos : 0 ≤ c.K

namespace LocatedScale

lemma gap_at (h : LocatedScale k n z c (g::gs)) : c.gap g gs = 500*arch n z := h.gaps.2.1

lemma slack_at (h : LocatedScale k n z c (g::gs)) : c.slack g gs ≤ arch n z/2 := by
  have hh := h.small
  rw [RoundBox.spread] at hh
  unfold Scale.slack;linarith [h.gaps.1]

lemma lower (h : LocatedScale k n z c (g::gs)) (hz : 64 ≤ z) :
    Real.exp (498*arch n z) ≤ c.lower g gs / 8 := by
  have ha := arch_ge n (show 0 ≤ z by linarith)
  rw [le_div_iff₀ (by norm_num),Scale.lower,h.gap_at]
  exact up (times (le_refl _) (Rates.small (u:=8) (by norm_num)) (by norm_num))
    (by linarith [h.slack_at])

lemma upper (h : LocatedScale k n z c (g::gs)) :
    c.upper g gs ≤ Real.exp (500*arch n z + arch n z/2) := by
  rw [Scale.upper,h.gap_at];exact Real.exp_le_exp.mpr (by linarith [h.slack_at])

lemma freq_next (h : LocatedScale k n z c (g::gs)) (hz : 64 ≤ z) :
    32*c.V*c.upper g gs ≤ Vcap (n+1) z := by
  have ha := arch_ge n (show 0 ≤ z by linarith)
  have h₁ := h.freq
  unfold Vcap at h₁ ⊢
  rw [arch_succ]
  rw [mul_comm (32:ℝ)]
  exact up (times (times h₁ (Rates.small (u:=32) (by norm_num)) (by norm_num)) h.upper
    (c.upper_pos g gs).le) (by linarith)

end LocatedScale

end
end Inverse47

-- Slopes
/-!
An explicit slope envelope, uniform over all rounds, and preservation of the nominal centres and frequency interval.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C D : Finset ℕ}
    {x y u v w z p q r s : ℝ}

open RoundBox Rates
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {c : Scale}

lemma arch_mono (hn : n ≤ k) (hz : 0 ≤ z) : arch n z ≤ arch k z :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hz

lemma calibrated_z (h : Calibration k t m z) : 64 ≤ z :=
  by linarith [h.ample'',h.t_one,h.mil]

lemma stretches_le {U : ℝ} (hu : 1 ≤ u)
    (hc : (Fintype.card (Slots n m):ℝ) ≤ u)
    (hN : (N:ℝ) ≤ Real.exp (510*u)) (hp : 0 ≤ U) (hr : U ≤ Real.exp (501*u)) :
    stretches n m N U ≤ Real.exp (1200*u) := by
  have h₁ := Rates.small (show (1:ℝ)+4*(Fintype.card (Slots n m):ℝ) ≤ 4*u+1 by linarith)
  have h₂ := Rates.small (show (1:ℝ)+(Fintype.card (Slots n m):ℝ) ≤ u+1 by linarith)
  have h₃ : motionCost n m N U ≤ Real.exp (1100*u) :=
    up (times (times (times two hN (by positivity)) h₁ (by positivity)) hr hp) (by linarith)
  exact up (Rates.plus (up h₂ (by linarith)) h₃) (by linarith)

lemma Kcap_ge (k n : ℕ) (hz : 64 ≤ z) : 16 ≤ Kcap k n z := by
  have hu := arch_ge k (show 0 ≤ z by linarith)
  apply Rates.small
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]

lemma Kcap_next (hz : 64 ≤ z) (hs : x ≤ Kcap k n z)
    (hp : 0 ≤ y) (hy : y ≤ Real.exp (1200*arch k z)) :
    (16+2*x)*y ≤ Kcap k (n+1) z := by
  have h₁ := Kcap_ge k n hz
  have h₂ : 16+2*x ≤ Kcap k n z * 3 := by linarith
  have h₃ := arch_ge k (show 0 ≤ z by linarith)
  unfold Kcap at h₂ ⊢
  refine up (times (h₂.trans (times (le_refl _) (Rates.small (u:=3) (by norm_num))
    (by norm_num))) hy hp) ?_
  push_cast
  linarith

namespace LocatedScale
lemma rise (h : LocatedScale k n z c (g::gs))
    (hh : Calibration k t m z) (hn : n ≤ k) (hN : (N:ℝ) ≤ Real.exp (510*arch k z)) :
    LocatedScale k (n+1) z (c.rise g gs n m N) (swell gs) := by
  have hz := calibrated_z hh
  have hr := zero_le_one.trans (stretches_ge n m N (c.upper_pos g gs).le)
  have hp := h.pos
  refine ⟨?_,?_,h.freq_next hz,Kcap_next hz h.slope hr ?_,?_⟩
  · have he := h.gaps.2.2.swell
    rw [arch_succ]
    dsimp only [Scale.rise]
    convert he using 1 <;> ring
  · have he := h.small
    rw [RoundBox.spread] at he
    dsimp only [Scale.rise]
    rw [spread_swell,arch_succ]
    linarith [h.gaps.1]
  · have hle := arch_mono hn (zero_le_one.trans hh.unit)
    refine stretches_le (hh.arch_one k) ?_ hN (c.upper_pos g gs).le
      (up h.upper (by linarith [hh.arch_one n]))
    rw [card_slots];push_cast
    exact (hh.arch_m n).trans hle
  · dsimp only [Scale.rise];positivity

end LocatedScale

end
end Inverse47

-- BoxRange
/-!
Coordinatewise bounds for spectator and compensation samples, including priors with different normalization costs.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C D : Finset ℕ}
    {x y u v w z p q r s : ℝ}

open RoundBox Rates
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {c : Scale}
variable {σ υ : ℝ}

namespace PrimeBox

def All (X : PrimeBox) (f : ℕ → Prop) := ∀ x, ∀ p ∈ X.values x, f p

def Away (X Y : PrimeBox) := ∀ x y, Disjoint (X.values x) (Y.values y)

lemma All.add {f : ℕ → Prop} (hx : X.All f) (hy : Y.All f) : (X.add Y).All f := by
  rintro ⟨x,y⟩ p hp
  rw [values_add] at hp
  exact (mem_union.mp hp).elim (hx x p) (hy y p)

lemma All.mono {f g : ℕ → Prop} (h : X.All f) (i : ∀ p, f p → g p) : X.All g :=
  fun x p hp => i p (h x p hp)

lemma all_nil (f : ℕ → Prop) : nil.All f := by simp [All,nil_values]

lemma Away.add (hx : X.Away T) (hy : Y.Away T) : (X.add Y).Away T := by
  rintro ⟨x,y⟩ z
  rw [values_add,disjoint_union_left];exact ⟨hx x z,hy y z⟩

lemma Away.tail (hx : X.Away (Y.add T)) : X.Away T := by
  intro x z
  obtain ⟨y⟩ := Y.prior.toNonempty
  have hv := hx x (y,z)
  rw [values_add] at hv
  exact hv.mono_right subset_union_right

lemma Away.swell (hx : X.Away (pool gs)) : X.Away (pool (RoundBox.swell gs)) := by
  intro x y
  rw [values_unzip,disjoint_union_right];exact ⟨hx _ _,hx _ _⟩

lemma away_nil (X : PrimeBox) : nil.Away X := by simp [Away,nil_values]

lemma Cap.exp_add (hx : X.Cap (Real.exp x)) (hy : Y.Cap (Real.exp y)) :
    (X.add Y).Cap (Real.exp (x+y)) := by rw [Real.exp_add];exact hx.add hy

lemma Cap.mono (hx : X.Cap x) (he : x ≤ y) : X.Cap y := fun z => (hx z).trans he

end PrimeBox

def SmallPrime (d : Survey S Γ a b m) (σ : ℝ) (p : ℕ) :=
  Calm d.A d.c p ∧ d.N < p ∧ p < a ∧ (p:ℝ) ≤ σ
def HighPrime (b : ℕ) (υ : ℝ) (p : ℕ) := b < p ∧ (p:ℝ) ≤ υ

structure Spectators (d : Survey S Γ a b m) (k t : ℕ) (σ : ℝ) (X : PrimeBox) : Prop where
  range : X.All (SmallPrime d σ)
  rate : X.Cap (Real.exp (X.count * scarcity k t))

structure Compensation (b t : ℕ) (υ : ℝ) (X : PrimeBox) : Prop where
  range : X.All (HighPrime b υ)
  sparse : X.Sparse (regularPrice t)
  rate : X.Cap (Real.exp (X.count * (5*t)))

lemma Spectators.add (hx : Spectators d k t σ X) (hy : Spectators d k t σ Y) :
    Spectators d k t σ (X.add Y) := by
  refine ⟨hx.range.add hy.range,?_⟩
  rw [PrimeBox.count_add,Nat.cast_add,add_mul];exact hx.rate.exp_add hy.rate

lemma Compensation.add (hx : Compensation b t υ X) (hy : Compensation b t υ Y) :
    Compensation b t υ (X.add Y) := by
  refine ⟨hx.range.add hy.range,hx.sparse.add hy.sparse (Real.exp_pos _).le,?_⟩
  rw [PrimeBox.count_add,Nat.cast_add,add_mul];exact hx.rate.exp_add hy.rate

lemma Compensation.apart (hx : Compensation b t υ X) (hy : Spectators d k t σ Y) :
    X.Away Y := by
  intro x y
  exact disjoint_left.mpr fun p hp hq =>
    (hx.range x p hp).1.not_ge ((hy.range y p hq).2.2.1.le.trans d.band.2.1)

lemma no_spectators (d : Survey S Γ a b m) (k t : ℕ) (σ : ℝ) :
    Spectators d k t σ PrimeBox.nil := by
  refine ⟨PrimeBox.all_nil _,?_⟩
  simpa only [PrimeBox.nil_count,Nat.cast_zero,zero_mul,Real.exp_zero] using PrimeBox.nil_cap

lemma no_compensation (b t : ℕ) (υ : ℝ) :
    Compensation b t υ PrimeBox.nil := by
  refine ⟨PrimeBox.all_nil _,PrimeBox.sparse_nil _,?_⟩
  simpa only [PrimeBox.nil_count,Nat.cast_zero,zero_mul,Real.exp_zero] using PrimeBox.nil_cap

end
end Inverse47

-- BoxLayout
/-!
Arithmetic and probabilistic invariants for the list of unspent groups, the spent spectators and the compensation histories.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C D : Finset ℕ}
    {x y u v w z p q r s : ℝ}

open RoundBox Rates
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {c : Scale}
variable {σ υ : ℝ}

structure Batch (d : Survey S Γ a b m) (k t n : ℕ) (σ υ : ℝ) (g : RoundBox) : Prop where
  spec : Spectators d k t σ g.D
  comp : Compensation b t υ g.U
  dnum : (g.D.count:ℝ) = (2:ℝ)^n*t
  unum : (g.U.count:ℝ) = 2*(2:ℝ)^n

def Roster (d : Survey S Γ a b m) (k t n : ℕ) (σ υ : ℝ) : List RoundBox → Prop
  | [] => True
  | g::gs => Batch d k t n σ υ g ∧ g.U.Away (pool gs) ∧ Roster d k t n σ υ gs

lemma Batch.twice (h : Batch d k t n σ υ g) : Batch d k t (n+1) σ υ g.twice := by
  refine ⟨h.spec.add h.spec,h.comp.add h.comp,?_,?_⟩
  · dsimp only [RoundBox.twice]
    rw [PrimeBox.count_add,Nat.cast_add,h.dnum];ring
  · dsimp only [RoundBox.twice]
    rw [PrimeBox.count_add,Nat.cast_add,h.unum];ring

lemma Roster.swell (h : Roster d k t n σ υ gs) :
    Roster d k t (n+1) σ υ (RoundBox.swell gs) := by
  induction gs with
  | nil => trivial
  | cons g gs ih =>
    obtain ⟨hb,ha,ht⟩ := h
    exact ⟨hb.twice,ha.swell.add ha.swell,ih ht⟩

structure Layout (d : Survey S Γ a b m) (k t n : ℕ) (σ υ : ℝ)
    (P X : PrimeBox) (gs : List RoundBox) : Prop where
  past : Spectators d k t σ P
  pastU : Compensation b t υ X
  pnum : (P.count:ℝ) ≤ n*(2:ℝ)^n*t
  xnum : (X.count:ℝ) ≤ 2*n*(2:ℝ)^n
  away : X.Away (pool gs)
  more : Roster d k t n σ υ gs
  depth : n+gs.length = k

lemma Layout.init (h : Roster d k t 0 σ υ gs) (hk : gs.length = k) :
    Layout d k t 0 σ υ PrimeBox.nil PrimeBox.nil gs := by
  exact ⟨no_spectators ..,no_compensation ..,by simp [PrimeBox.nil_count],
    by simp [PrimeBox.nil_count],PrimeBox.away_nil _,h,by simpa⟩

lemma Layout.advance (h : Layout d k t n σ υ P X (g::gs)) :
    Layout d k t (n+1) σ υ (spent g P) (history g X) (swell gs) := by
  obtain ⟨hg,ha,ht⟩ := h.more
  have h₁ := PrimeBox.Away.tail (Y:=g.box) (T:=pool gs) h.away
  refine ⟨hg.spec.add (h.past.add h.past),hg.comp.add (h.pastU.add h.pastU),?_,?_,
    ha.swell.add (h₁.swell.add h₁.swell),ht.swell,?_⟩
  · rw [spent,PrimeBox.count_add,PrimeBox.count_add]
    push_cast
    rw [hg.dnum,pow_succ]
    linarith only [h.pnum,show 0 ≤ (2:ℝ)^n*t by positivity]
  · rw [history,PrimeBox.count_add,PrimeBox.count_add]
    push_cast
    rw [hg.unum,pow_succ]
    linarith only [h.xnum,show 0 ≤ (2:ℝ)^n by positivity]
  · have hh := h.depth
    simp only [RoundBox.swell,List.length_map,List.length_cons] at hh ⊢
    omega

lemma Layout.separate (h : Layout d k t n σ υ P X gs) :
    Stage.Separate P X (pool gs) := by
  intro p x y
  exact disjoint_union_right.mpr ⟨h.pastU.apart h.past x p,h.away x y⟩

end
end Inverse47

-- RosterCost
/-!
A uniform label cost for the remaining groups. Only compensation positions have their additional normalization fee.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C D : Finset ℕ}
    {x y u v w z p q r s : ℝ}

open RoundBox Rates
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {c : Scale}
variable {σ υ : ℝ}

def IsExternal (d : Survey S Γ a b m) (σ υ : ℝ) (p : ℕ) :=
  SmallPrime d σ p ∨ HighPrime b υ p

structure ExternalBox (d : Survey S Γ a b m) (k t : ℕ) (σ υ j : ℝ) (X : PrimeBox) : Prop where
  range : X.All (IsExternal d σ υ)
  rate : X.Cap (Real.exp (X.count * scarcity k t + 6*j*t))

lemma ExternalBox.add (hx : ExternalBox d k t σ υ x X) (hy : ExternalBox d k t σ υ y Y) :
    ExternalBox d k t σ υ (x+y) (X.add Y) := by
  refine ⟨hx.range.add hy.range,?_⟩
  rw [PrimeBox.count_add,Nat.cast_add]
  exact (hx.rate.exp_add hy.rate).mono (Real.exp_le_exp.mpr (le_of_eq (by ring)))

lemma Spectators.outer (hx : Spectators d k t σ X) (υ : ℝ) :
    ExternalBox d k t σ υ 0 X := by
  refine ⟨hx.range.mono (fun _ hp => Or.inl hp),?_⟩
  simpa only [mul_zero,zero_mul,add_zero] using hx.rate

lemma Compensation.outer (hx : Compensation b t υ X) (h : Calibration k t m z) :
    ExternalBox d k t σ υ X.count X := by
  refine ⟨hx.range.mono (fun _ hp => Or.inr hp),hx.rate.mono (Real.exp_le_exp.mpr ?_)⟩
  have he : 0 ≤ scarcity k t + t := by
    unfold scarcity;linarith [h.log_pos,Real.log_le_self h.tpos.le]
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) X.count) he]

lemma Roster.outers (h : Roster d k t n σ υ gs) (hh : Calibration k t m z) :
    ExternalBox d k t σ υ (2*(2:ℝ)^n*gs.length) (pool gs) := by
  induction gs with
  | nil =>
    simpa only [List.length_nil,Nat.cast_zero,mul_zero,pool] using
      (no_spectators d k t σ).outer υ
  | cons g gs ih =>
    obtain ⟨hg,_,ht⟩ := h
    have he := ((hg.spec.outer υ).add (hg.comp.outer hh)).add (ih ht)
    rw [hg.unum,zero_add] at he
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm]
    exact he

lemma Roster.labels (h : Roster d k t n σ υ gs) :
    ((pool gs).count:ℝ) = (2:ℝ)^n*(t+2)*gs.length := by
  induction gs with
  | nil => simp [pool,PrimeBox.nil_count]
  | cons g gs ih =>
    obtain ⟨hg,_,ht⟩ := h
    rw [count_cons,Nat.cast_add,Nat.cast_add,hg.dnum,hg.unum,ih ht,List.length_cons]
    push_cast;ring

end
end Inverse47

-- LayoutBounds
/-!
Slot counts and priors for retained, free and internal choices, uniform in the current level.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C D : Finset ℕ}
    {x y u v w z p q r s : ℝ}

open RoundBox Rates
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {c : Scale}
variable {σ υ : ℝ}

lemma ExternalBox.avoid {j : ℝ} (hx : ExternalBox d k t σ υ j X)
    (x : X.Ω) : Disjoint (X.values x) (primeBand a b) := by
  refine disjoint_left.mpr fun p hp hr => ?_
  obtain ⟨hl,hu,_⟩ := primeBand_mem.mp hr
  rcases hx.range x p hp with h|h
  · exact h.2.2.1.not_ge hl
  · exact h.1.not_ge hu

namespace Layout
variable (h : Layout d k t n σ υ P X gs)
include h

lemma level : n ≤ k := by have := h.depth;omega
lemma length : gs.length ≤ k := by have := h.depth;omega

lemma internal : (X.count:ℝ) ≤ 2*(2:ℝ)^n*k := by
  refine h.xnum.trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.level) (by positivity)

lemma labels : (P.count:ℝ) ≤ (2:ℝ)^n*k*t := by
  refine h.pnum.trans ?_
  rw [mul_comm (n:ℝ)]
  gcongr;exact h.level

lemma outer (hh : Calibration k t m z) :
    (P.count:ℝ)+(pool gs).count ≤ 4*(2:ℝ)^n*k*t := by
  rw [h.more.labels]
  have hh' := (Nat.cast_le (α:=ℝ)).mpr h.length
  have he := mul_le_mul_of_nonneg_left hh' (show 0 ≤ (2:ℝ)^n*(t+2) by positivity)
  have hv := le_mul_of_one_le_right (show 0 ≤ (2:ℝ)^n*k by positivity) hh.t_one
  linarith only [h.labels,he,hv]

lemma quiet (p : P.Ω) (y : (pool gs).Ω) :
    d.admissible (P.values p) (Stage.live a b P (pool gs) p y) := by
  refine ⟨disjoint_left.mpr fun _ hp hy => (mem_sdiff.mp hy).2 hp,?_⟩
  exact fun q hq => (h.past.range p q hq).1

end Layout

namespace Layout
variable (h : Layout d k t n σ υ P X (g::gs))
include h

lemma free_count (hh : Calibration k t m z) :
    ((P.add (pool gs)).count:ℝ) ≤ 4*(2:ℝ)^n*k*t := by
  rw [PrimeBox.count_add,Nat.cast_add]
  have he := h.outer hh
  rw [count_cons,Nat.cast_add] at he
  linarith only [he,Nat.cast_nonneg (α:=ℝ) (g.D.count+g.U.count)]

lemma free_box (hh : Calibration k t m z) :
    ExternalBox d k t σ υ (2*(2:ℝ)^n*gs.length) (P.add (pool gs)) := by
  simpa only [zero_add] using (h.past.outer υ).add (h.more.2.2.outers hh)

lemma free_cost (hh : Calibration k t m z) :
    (P.add (pool gs)).Cap (cap k t n (P.add (pool gs)).count) := by
  have he : (gs.length:ℝ) ≤ k := Nat.cast_le.mpr (by have := h.depth;simp at this;omega)
  refine (h.free_box hh).rate.mono (Real.exp_le_exp.mpr ?_)
  have hh' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (show 0 ≤ (2:ℝ)^n by positivity)) (Nat.cast_nonneg (α:=ℝ) t)
  linarith only [hh',hh.arch_kt n]

end Layout

end
end Inverse47

-- StageSettings
/-!
The local comparison can be supplied uniformly using only cardinalities and upper bounds for individual primes. This isolates the analytic errors from the particular prime samples.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C D : Finset ℕ}
    {x y u v w z p q r s : ℝ}

open RoundBox Rates
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {c : Scale}
variable {σ υ : ℝ}

structure Limited (d : Survey S Γ a b m) (k t : ℕ) (σ υ : ℝ)
    (C D : Finset ℕ) (u v : Assignment S n m) : Prop where
  level : n ≤ k
  valid : Compatible d.N d.t C D u v
  size : (C.card:ℝ) ≤ 4*(2:ℝ)^n*k*t
  cost : (D.card:ℝ) ≤ 4*(2:ℝ)^n*k*t
  piv : ((pivotSet u v).card:ℝ) ≤ 4*(2:ℝ)^n*k
  outside : ∀ p ∈ C, IsExternal d σ υ p
  inside : ∀ p ∈ D, SmallPrime d σ p
  above : ∀ p ∈ pivotSet u v, HighPrime b υ p

structure Settings (d : Survey S Γ a b m) (k t : ℕ) (z σ υ : ℝ) : Prop where
  scalar : Calibration k t m z
  freq : FrequencyRoom d k z
  price : Platform d (regularPrice t)
  time : d.t = t
  one : d.R = 1
  bulk : (harmonic (primeBand a b))⁻¹ ≤ Real.exp (scarcity k t)
  inside : Stage.Inside S (Real.exp (502*arch k z))
  smooth : ∀ K, 0 ≤ K → K ≤ Kcap k k z → SmoothRoom d K
  compare : ∀ {n C D} (u v : Assignment S n m),
    Limited d k t σ υ C D u v → d.comparisonOK C D u v

namespace Layout
open Stage
variable (h : Layout d k t n σ υ P X gs)
include h

lemma price_counts (hh : Calibration k t m z) (p : P.Ω) (y : (pool gs).Ω) :
    ((base P (pool gs) p y).card:ℝ) ≤ 4*(2:ℝ)^n*k*t ∧
      ((P.values p).card:ℝ) ≤ 4*(2:ℝ)^n*k*t := by
  have hc : (base P (pool gs) p y).card ≤ P.count+(pool gs).count :=
    (card_union_le _ _).trans (Nat.add_le_add (P.count_le p) ((pool gs).count_le y))
  have hl : ((base P (pool gs) p y).card:ℝ) ≤ 4*(2:ℝ)^n*k*t :=
    (Nat.cast_le.mpr hc).trans (by rw [Nat.cast_add];exact h.outer hh)
  exact ⟨hl,(Nat.cast_le.mpr (card_le_card subset_union_left)).trans hl⟩

lemma limited (hh : Calibration k t m z) (p : P.Ω) (y : (pool gs).Ω)
    {u v : Assignment S n m}
    (hv : Compatible d.N d.t (base P (pool gs) p y) (P.values p) u v)
    (hx : ∃ x, pivots n u.parts = X.values x) (hx' : ∃ x, pivots n v.parts = X.values x) :
    Limited d k t σ υ (base P (pool gs) p y) (P.values p) u v := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hx'
  obtain ⟨hc,hp⟩ := h.price_counts hh p y
  refine ⟨h.level,hv,hc,hp,?_,?_,h.past.range p,?_⟩
  · rw [pivotSet,hi,hj]
    have hl := (card_union_le _ _).trans (Nat.add_le_add (X.count_le i) (X.count_le j))
    refine (Nat.cast_le.mpr hl).trans ?_
    rw [Nat.cast_add];linarith only [h.internal]
  · intro q hq
    exact (mem_union.mp hq).elim ((h.past.outer υ).range p q)
      ((h.more.outers hh).range y q)
  · rw [pivotSet,hi,hj]
    intro q hq
    exact (mem_union.mp hq).elim (h.pastU.range i q) (h.pastU.range j q)

end Layout

end
end Inverse47

-- FrameBuild
/-!
Build a comparison frame and the numerical packet for a passage using the same settings at every level.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C D : Finset ℕ}
    {x y u v w z p q r s : ℝ}

open RoundBox Rates
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {c : Scale}
variable {σ υ : ℝ}

namespace Settings
variable (h : Settings d k t z σ υ)
include h

lemma frame (hl : Layout d k t n σ υ P X gs) (hs : LocatedScale k n z c gs) :
    Frame d c n P X (pool gs) (regularPrice t) (moment n m z) := by
  refine ⟨hl.quiet,fun p y u v hv hx hx' => h.compare u v (hl.limited h.scalar p y hv hx hx'),
    h.smooth c.K hs.pos (hs.slope.trans ?_), (Real.exp_pos _).le,hl.pastU.sparse,?_⟩
  · unfold Kcap
    have hp := zero_le_one.trans (h.scalar.arch_one k)
    apply Real.exp_le_exp.mpr
    gcongr
    exact hl.level
  · intro p y
    obtain ⟨h₁,h₂⟩ := hl.price_counts h.scalar p y
    exact h.freq.paid hl.level (h.scalar.rates_le h.one h₁ h₂)
      (h.scalar.bill_le hl.level hl.internal)

lemma pass (hl : Layout d k t n σ υ P X (g::gs)) (hs : LocatedScale k n z c (g::gs)) :
    Passage d c g gs P X (cap k t n (P.add (pool gs)).count) := by
  refine ⟨?_,hl.advance.separate,?_,(hl.free_box h.scalar).avoid,hl.free_cost h.scalar,
    (Real.exp_pos _).le⟩
  · rw [h.time]
    exact Nat.cast_le (α:=ℝ) |>.mp (hl.more.1.dnum.symm ▸
      le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) t) (r_one n))
  · intro j hj hq
    apply h.inside j hj
    refine hq.trans ((hs.freq_next (calibrated_z h.scalar)).trans ?_)
    have hz := zero_le_one.trans h.scalar.unit
    have he := arch_mono hl.advance.level hz
    unfold Vcap
    exact Real.exp_le_exp.mpr (by linarith [h.scalar.arch_one k])

lemma cost (hl : Layout d k t n σ υ P X (g::gs)) (hs : LocatedScale k n z c (g::gs)) :
    tax g (regularPrice t) *
      (Stage.freeLoss c g gs P a b n m (cap k t n (P.add (pool gs)).count)
        (regularPrice t) * moment n m z + goal (n+1) z) ≤ goal n z ^ 2 := by
  have hx := hs.lower (calibrated_z h.scalar)
  exact Rates.step h.scalar.unit (h.scalar.tax_le hl.level hl.more.1.unum.le)
    (loss_nn _ _ _ _ _ d.band (c.lower_pos g gs).le)
    (h.scalar.loss_bound hl.level (hl.free_count h.scalar) d.band h.bulk hx)

lemma terminal (hl : Layout d k t n σ υ P X []) :
    (S.card:ℝ)*(regularPrice t*4*regularPrice t)*moment n m z ≤ goal n z ^ 2 := by
  have hn : n = k := by simpa using hl.depth
  subst n
  exact finish h.freq (Real.exp_pos _).le h.scalar.price_le
    (by rw [h.scalar.base];exact debt_large h.scalar.deep m)

end Settings

end
end Inverse47

-- Course
/-!
Quantitative iteration with initial data alone. Every intermediate weight, frame, prior and scalar estimate is constructed inside the proof.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C D : Finset ℕ}
    {x y u v w z p q r s : ℝ}

open RoundBox Rates
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {c : Scale}
variable {σ υ : ℝ}

namespace Settings
variable (h : Settings d k t z σ υ)
include h

theorem itinerary (hl : Layout d k t n σ υ P X gs) (hs : LocatedScale k n z c gs) :
    Itinerary d (regularPrice t) (regularPrice t) c n gs P X (goal n z) := by
  generalize he : gs.length = j
  induction j generalizing n P X gs c with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp he
    exact .finish (h.frame hl hs) (Real.exp_pos _).le (h.terminal hl)
  | succ j ih =>
    cases gs with
    | nil => simp at he
    | cons g gs =>
      refine .step (h.frame hl hs) (h.pass hl hs) (Real.exp_pos _).le (h.cost hl hs) ?_
      exact ih hl.advance (hs.rise h.scalar hl.level h.freq.size) (by simpa [swell] using he)

theorem estimate (hg : gs.length = k) (hr : Roster d k t 0 σ υ gs)
    (hs : LocatedScale k 0 z c gs)
    {F : Stage S a b 0 m PrimeBox.nil PrimeBox.nil (pool gs)}
    (hf : Checked d c gs F) :
    ‖F.value d‖ ≤ Real.exp (-(55*z)) := by
  have hh := ((h.itinerary (Layout.init hr hg) hs).control h.price hf).2
  refine hh.trans_eq ?_
  rw [goal,arch,pow_zero,one_mul];congr 1;ring

end Settings

end
end Inverse47

-- PivotFees
/-!
Errors at the compensation primes are uniform over all possible histories under the given bounds on the number of slots.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C D : Finset ℕ}
    {x y u v w z p q r s : ℝ}

open RoundBox Rates
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {c : Scale}
variable {f g' : Assignment S n m}

namespace Rates

lemma exp_ge (h : x ≤ u) : x ≤ Real.exp u := small (by linarith)

lemma inv_le (h : Real.exp u ≤ x) : x⁻¹ ≤ Real.exp (-u) := by
  rw [Real.exp_neg]
  simpa only [one_div] using one_div_le_one_div_of_le (Real.exp_pos _) h

lemma pivot_fee {i j q : ℕ} (hu : 1 ≤ u)
    (hi : (i:ℝ) ≤ u) (hj : (j:ℝ) ≤ u)
    (hq : Real.exp (300*u) ≤ q) (ha : Real.exp (300*u) ≤ a) :
    pivotBudget q i j j a ≤ Real.exp (-280*u) := by
  have h₁ : (i:ℝ)+i*i ≤ Real.exp (3*u) := by
    refine up (Rates.plus (u:=2*u) (exp_ge (by linarith)) ?_) (by linarith)
    exact up (times (exp_ge hi) (exp_ge hi) (by positivity)) (by linarith)
  have h₂ : (j:ℝ)*(2*j) ≤ Real.exp (3*u) :=
    up (times (exp_ge hj) (times two (exp_ge hj) (by positivity)) (by positivity)) (by linarith)
  unfold pivotBudget failBudget
  refine up (Rates.plus (u:=-290*u) ?_ ?_) (by linarith)
  · exact up (quotient (exp_ge hi) hq) (by linarith)
  · exact up (times h₁ (quotient h₂ ha) (by positivity)) (by linarith)

lemma fixed_change {j : ℕ} (hu : 1 ≤ u)
    (hj : (j:ℝ) ≤ u) (ha : Real.exp (300*u) ≤ a) :
    (4:ℝ)^j * (4/a) + (j:ℝ)^2 * (a:ℝ)⁻¹ ≤ Real.exp (-280*u) := by
  refine up (Rates.plus (u:=-290*u) ?_ ?_) (by linarith)
  · exact up (times (power four (by norm_num) j) (quotient four ha) (by positivity))
      (by linarith)
  · exact up (times (power (exp_ge hj) (by positivity) 2) (inv_le ha)
      (by positivity)) (by push_cast;linarith)

lemma change (hu : 1 ≤ u) (ha : Real.exp (300*u) ≤ a)
    (hj : (Fintype.card (Slots n m):ℝ) ≤ u) (hi : 2*(2:ℝ)^n ≤ u)
    (hq : ∀ q ∈ pivotSet f g', a ≤ q)
    (hc : ((pivotSet f g').card:ℝ) ≤ u) :
    changeCost f g' a ≤ Real.exp (-270*u) := by
  have hp (q : ℕ) (hh : q ∈ pivotSet f g') :
      allowance f g' a q ≤ Real.exp (-280*u) := by
    have hx : (Fintype.card (Occurrence f g' q):ℝ) ≤ u := by
      refine (Nat.cast_le.mpr (occurrence_card f g' q)).trans ?_
      push_cast;exact hi
    unfold allowance
    rw [←card_slots]
    exact pivot_fee hu hx hj (ha.trans (Nat.cast_le.mpr (hq q hh))) ha
  unfold changeCost
  refine up (Rates.plus (u:=-275*u) (up (fixed_change hu hj ha) (by linarith)) ?_)
    (by linarith)
  refine (sum_le_sum hp).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact up (times (exp_ge hc) (le_refl _) (Real.exp_pos _).le) (by linarith)

end Rates

end
end Inverse47

-- CellFees
/-!
Upper bounds for the prime residue replacement and mixed progression terms.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C D : Finset ℕ}
    {x y u v w z p q r s : ℝ}

open RoundBox Rates
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {c : Scale}
variable {f g' : Assignment S n m}

namespace Rates

lemma cell {q : ℕ} (hu : 1 ≤ u)
    (ha : Real.exp (300*u) ≤ a) (hb : Real.log b ≤ Real.exp u)
    (hq : (q:ℝ) ≤ Real.exp (2*u)) (hK : 0 ≤ x) (hx : x ≤ Real.exp u) :
    cellCost a b q x (Real.exp (64*u)) ≤ Real.exp (-75*u) := by
  have hh := Real.log_natCast_nonneg b
  have h₁ : Real.exp (64*u)*Real.log b+1 ≤ Real.exp (66*u) := by
    refine up (Rates.plus (u:=65*u) ?_ (one (by linarith))) (by linarith)
    exact up (times (le_refl _) hb hh) (by linarith)
  have hr : Real.exp (150*u) ≤ Real.sqrt a := by
    rw [Real.le_sqrt (Real.exp_pos _).le (by positivity),sq,←Real.exp_add]
    convert ha using 2;ring
  unfold cellCost
  exact up (times (times h₁ hq (by positivity))
    (quotient (times hx (power hb hh 3) (by positivity)) hr) (by positivity))
    (by push_cast;linarith)

lemma expected {X L H : ℕ} (hu : 1 ≤ u)
    (hv : 4*u ≤ Real.log X/1000000)
    (hh : (H:ℝ) ≤ Real.exp (Real.log X/1000000))
    (hl : Real.exp (20*(Real.log X/1000000)) ≤ L) :
    expectedCost X L H (Real.exp u) ≤ Real.exp (-10*u) := by
  have hm : mixMargin X+4/L ≤ Real.exp (-12*(Real.log X/1000000)) := by
    refine up (Rates.plus (u:=-13*(Real.log X/1000000)) ?_ ?_) (by linarith)
    · unfold mixMargin
      exact Real.exp_le_exp.mpr (by linarith)
    · exact up (quotient four hl) (by linarith)
  have hc : 0 ≤ mixMargin X+4/L := by unfold mixMargin;positivity
  unfold expectedCost
  exact up (times (times (times two (power hh (by positivity) 5) (by positivity))
    (le_refl _) (Real.exp_pos _).le) hm hc) (by push_cast;linarith)

lemma oneSup_cap (hD : (D.card:ℝ) ≤ u) (hm : (massOf D:ℝ) ≤ Real.exp u) :
    oneSup D ≤ Real.exp (2*u) :=
  up (times (power two (by norm_num) D.card) hm (by positivity)) (by linarith)

end Rates

end
end Inverse47

-- JointFees
/-!
After all small-prime errors have been multiplied by the spectator bound, a uniform exponential saving still remains.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C D : Finset ℕ}
    {x y u v w z p q r s : ℝ}

open RoundBox Rates
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {c : Scale}
variable {f g' : Assignment S n m}

namespace Rates

lemma joint {Q : ℕ} (hu : 1 ≤ u)
    (hc : cellCost a b (bulkQ Q D) x (Real.exp (64*u)) ≤ Real.exp (-75*u))
    (hx : 0 ≤ x)
    (hg : changeCost f g' a ≤ Real.exp (-270*u))
    (hj : (Fintype.card (Slots n m):ℝ) ≤ u)
    (hs : oneSup D ≤ Real.exp (2*u)) :
    jointCost f g' a b Q D x (Real.exp (64*u)) (Real.exp (-48*u)) 1 ≤
      Real.exp (-40*u) := by
  have hp : 0 ≤ cellCost a b (bulkQ Q D) x (Real.exp (64*u)) := by
    have := Real.log_natCast_nonneg b
    unfold cellCost;positivity
  have h₁ := up (times (exp_ge hj) hc hp) (v:=-48*u) (by linarith)
  have h₂ := up (Rates.plus (le_refl _) h₁) (v:=-47*u) (by linarith)
  have h₃ := Rates.plus h₂ (up hg (by linarith))
  rw [jointCost,mul_one,mul_one]
  exact up (times h₃ (power hs (oneSup_nn _) 2) (sq_nonneg _)) (by push_cast;linarith)

lemma all_costs (hu : 1 ≤ u)
    (hc : (C.card:ℝ) ≤ u) (hx : x ≤ Real.exp (-10*u)) (hy : y ≤ Real.exp (-40*u)) :
    x + 4*3^C.card*y ≤ Real.exp (-u) := by
  have h₁ := times four (power (Rates.small (u:=3) (by norm_num : (3:ℝ) ≤ 3+1))
    (by norm_num) C.card) (by positivity)
  refine up (Rates.plus hx ?_) (by linarith)
  rw [mul_comm]
  exact up (times hy h₁ (by positivity)) (by linarith)

end Rates

end
end Inverse47

-- Geometry
/-!
The exponents for the ambient height, the inactive modulus and the bulk range can be chosen before the particular prime samples.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C D : Finset ℕ}
    {x y u v w z p q r s : ℝ}

open RoundBox Rates
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {c : Scale}
variable {f g' : Assignment S n m}

variable {σ υ : ℝ}

structure Geometry (k t m : ℕ) (z σ υ u w : ℝ) : Prop where
  scalar : Calibration k t m z
  tiny : 100000*((k:ℝ)+1)*horizon k z ≤ u
  ordered : u ≤ w
  low : 1 ≤ σ
  high : σ ≤ υ
  cost : arch k z*σ ≤ u
  total : arch k z*υ ≤ w

structure Dimensions (d : Survey S Γ a b m) (k t : ℕ) (z σ υ u w : ℝ) : Prop where
  geo : Geometry k t m z σ υ u w
  Nlo : 2 ≤ d.N
  Nhi : (d.N:ℝ) ≤ Real.exp (510*arch k z)
  band : Real.exp (300*u) ≤ a
  endpt : (b:ℝ) ≤ Real.exp υ
  logb : Real.log b ≤ Real.exp u
  Hlo : Real.exp (5*w) ≤ d.H
  Hhi : (d.H:ℝ) ≤ Real.exp (Real.log d.X/1000000)
  win : Real.exp (20*(Real.log d.X/1000000)) ≤ d.L
  space : 4*u ≤ Real.log d.X/1000000
  cls : d.K ≤ Real.exp u
  T : d.T = Real.exp (64*u)
  η : d.η = Real.exp (-48*u)
  R : d.R = 1
  J : d.J = Real.exp u
  err : d.err = Real.exp (-u)

namespace Geometry
variable (h : Geometry k t m z σ υ u w)
include h

lemma budget : arch k z ≤ u :=
  (le_mul_of_one_le_right (zero_le_one.trans (h.scalar.arch_one _)) h.low).trans h.cost

lemma unit : 1 ≤ u := (h.scalar.arch_one _).trans h.budget
lemma nonneg : 0 ≤ u := zero_le_one.trans h.unit

lemma signed : 100000*horizon k z ≤ u := by
  have hg := (h.scalar.arch_one k).trans
    (arch_le (le_refl k) (zero_le_one.trans h.scalar.unit))
  apply le_trans _ h.tiny
  gcongr
  linarith [Nat.cast_nonneg (α:=ℝ) k]

lemma level (hn : n ≤ k) : arch n z ≤ arch k z :=
  arch_mono hn (zero_le_one.trans h.scalar.unit)

lemma slots (hn : n ≤ k) : (Fintype.card (Slots n m):ℝ) ≤ arch k z := by
  rw [card_slots];push_cast
  exact (h.scalar.arch_m n).trans (h.level hn)

lemma labels (hn : n ≤ k) : 4*(2:ℝ)^n*k*t ≤ arch k z := by
  exact le_trans (by linarith only [h.scalar.arch_t n,h.scalar.arch_kt n]) (h.level hn)

lemma pivots (hn : n ≤ k) : 4*(2:ℝ)^n*k ≤ arch k z :=
  (le_mul_of_one_le_right (by positivity) h.scalar.t_one).trans (h.labels hn)

lemma occurrences (hn : n ≤ k) : 2*(2:ℝ)^n ≤ u := by
  refine le_trans ?_ ((h.pivots hn).trans h.budget)
  linarith [le_mul_of_one_le_right (show 0 ≤ 4*(2:ℝ)^n by positivity) h.scalar.pos,
    r_one n]

lemma mass {A : Finset ℕ} (hc : (A.card:ℝ) ≤ arch k z)
    (ha : ∀ p ∈ A, (p:ℝ) ≤ Real.exp υ) : (massOf A:ℝ) ≤ Real.exp w := by
  rw [massOf,Nat.cast_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg (α:=ℝ) _) ha).trans ?_
  rw [prod_const,←Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hc
    ((zero_le_one.trans h.low).trans h.high)).trans h.total)

end Geometry

end
end Inverse47

-- ModulusRates
/-!
Height of the frequency modulus and of the combined inactive residue modulus.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C D : Finset ℕ}
    {x y u v w z p q r s : ℝ}

open RoundBox Rates
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {c : Scale}
variable {f g' : Assignment S n m}

variable {σ υ : ℝ}

namespace Dimensions
variable (h : Dimensions d k t z σ υ u w)
include h

lemma Nsmall : (d.N:ℝ) ≤ Real.exp u := by
  have hg := arch_le (le_refl k) (zero_le_one.trans h.geo.scalar.unit)
  exact up h.Nhi (by linarith [h.geo.signed,h.geo.scalar.arch_one k])

lemma freq : d.N < a := by
  exact Nat.cast_lt (α:=ℝ) |>.mp (h.Nsmall.trans_lt
    ((Real.exp_lt_exp.mpr (show u < 300*u by linarith [h.geo.unit])).trans_le h.band))

lemma pair (hn : n ≤ k) (f g : Assignment S n m) : (pairQ f g:ℝ) ≤ Real.exp u := by
  have hh := treeModulus_le d.freq f.freq g.freq
  have hz := zero_le_one.trans h.geo.scalar.unit
  have ha := h.geo.scalar.arch_one k
  refine (Nat.cast_le.mpr hh).trans ?_
  rw [Nat.cast_pow]
  refine up (power h.Nhi (by positivity) _) ?_
  have hv : (((2^(n+1)-1)*2*(n+1):ℕ):ℝ) ≤ (2:ℝ)^(k+1)*2*(k+1) := by
    have h₀ := (Nat.cast_le (α:=ℝ)).mpr
      (show 2^(n+1)-1 ≤ 2^(k+1) from (Nat.sub_le _ _).trans
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
    push_cast at h₀ ⊢
    gcongr
  refine (mul_le_mul_of_nonneg_right hv (show 0 ≤ 510*arch k z by linarith)).trans ?_
  apply le_trans _ h.geo.tiny
  rw [pow_succ,arch,horizon]
  have h₁ : 0 ≤ ((k:ℝ)+1)*((2:ℝ)^k)^2*z := by positivity
  linarith only [h₁]

variable (hc : Limited d k t (Real.exp σ) (Real.exp υ) C D f g')
include hc

lemma massD : (massOf D:ℝ) ≤ Real.exp u := by
  have h₁ := hc.cost.trans (h.geo.labels hc.level)
  rw [massOf,Nat.cast_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg (α:=ℝ) _)
    (fun p hp => (hc.inside p hp).2.2.2)).trans ?_
  rw [prod_const,←Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right h₁
    (zero_le_one.trans h.geo.low)).trans h.geo.cost)

lemma bulk : (bulkQ (pairQ f g') D:ℝ) ≤ Real.exp (2*u) := by
  rw [bulkQ_eq,Nat.cast_mul]
  exact up (times (h.pair hc.level f g') (h.massD hc) (by positivity)) (by linarith)

lemma small : bulkQ (pairQ f g') D < a :=
  (Nat.cast_lt (α:=ℝ)).mp ((h.bulk hc).trans_lt
    ((Real.exp_lt_exp.mpr (show 2*u < 300*u by linarith [h.geo.unit])).trans_le h.band))

lemma massC : (massOf C:ℝ) ≤ Real.exp w := by
  refine h.geo.mass (hc.size.trans (h.geo.labels hc.level)) (fun q hq => ?_)
  rcases hc.outside q hq with hl|hl
  · exact hl.2.2.2.trans (Real.exp_le_exp.mpr h.geo.high)
  · exact hl.2

lemma massPivots : (massOf (pivotSet f g'):ℝ) ≤ Real.exp w :=
  h.geo.mass (hc.piv.trans (h.geo.pivots hc.level)) (fun q hq => (hc.above q hq).2)

end Dimensions

end
end Inverse47

-- DimCompare
/-!
Uniform verification of the arithmetic comparison, including all actual bulk, congruence and progression errors.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C D : Finset ℕ}
    {x y u v w z p q r s : ℝ}

open RoundBox Rates
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {c : Scale}
variable {f g' : Assignment S n m}

variable {σ υ : ℝ}

namespace Dimensions
variable (h : Dimensions d k t z σ υ u w)
include h

variable (hc : Limited d k t (Real.exp σ) (Real.exp υ) C D f g')
include hc

lemma height : pairQ f g' * massOf (pivotSet f g')^2 *
    (massOf C * b^Fintype.card (Slots n m)) ≤ d.H := by
  have h₁ : (b:ℝ)^Fintype.card (Slots n m) ≤ Real.exp w :=
    up (power h.endpt (by positivity) _) ((mul_le_mul_of_nonneg_right (h.geo.slots hc.level)
      ((zero_le_one.trans h.geo.low).trans h.geo.high)).trans h.geo.total)
  apply (Nat.cast_le (α:=ℝ)).mp
  push_cast
  refine le_trans ?_ h.Hlo
  exact up (times (times (h.pair hc.level f g') (power (h.massPivots hc) (by positivity) 2)
    (by positivity)) (times (h.massC hc) h₁ (by positivity)) (by positivity))
    (by push_cast;linarith [h.geo.ordered])

lemma top : TopSetup d.D d.N d.t a b d.H C D f g' := by
  refine ⟨d.freq,hc.valid,d.band,h.Nlo,h.freq,?_,fun q hq => (hc.above q hq).1,
    h.small hc,h.height hc,?_⟩
  · refine disjoint_left.mpr fun q hq ha => ?_
    obtain ⟨hl,hr,_⟩ := primeBand_mem.mp ha
    rcases hc.outside q hq with hg|hg
    · exact hg.2.2.1.not_ge hl
    · exact hg.1.not_ge hr
  · exact (Nat.cast_le (α:=ℝ)).mp ((up h.Nsmall
      (by linarith [h.geo.ordered,h.geo.unit] : u ≤ 5*w)).trans h.Hlo)

lemma joint_bound :
    jointCost f g' a b (pairQ f g') D d.K d.T d.η d.R ≤ Real.exp (-40*u) := by
  have hi := (h.geo.slots hc.level).trans h.geo.budget
  have hp := (hc.piv.trans (h.geo.pivots hc.level)).trans h.geo.budget
  have hb := (hc.cost.trans (h.geo.labels hc.level)).trans h.geo.budget
  have hh := Rates.change (f:=f) (g':=g') h.geo.unit h.band hi (h.geo.occurrences hc.level)
    (fun q hq => d.band.2.1.trans (hc.above q hq).1.le) hp
  have he := Rates.cell h.geo.unit h.band h.logb (h.bulk hc) d.Kpos.le h.cls
  rw [h.T,h.η,h.R]
  exact Rates.joint h.geo.unit he d.Kpos.le hh hi (oneSup_cap hb (h.massD hc))

theorem compare : d.comparisonOK C D f g' := by
  refine ⟨h.top hc,?_⟩
  rw [h.err,h.J]
  exact all_costs h.geo.unit ((hc.size.trans (h.geo.labels hc.level)).trans h.geo.budget)
    (Rates.expected h.geo.unit h.space h.Hhi h.win) (h.joint_bound hc)

end Dimensions

end
end Inverse47

-- DimFinish
/-!
Uniform smoothness, the signed error and the frequency cutoffs complete the settings for the quantitative iteration.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C D : Finset ℕ}
    {x y u v w z p q r s : ℝ}

open RoundBox Rates
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {c : Scale}
variable {f g' : Assignment S n m}

variable {σ υ : ℝ}

namespace Dimensions
variable (h : Dimensions d k t z σ υ u w)
include h

lemma large : 64 ≤ u := (calibrated_z h.geo.scalar).trans
  ((arch_ge k (zero_le_one.trans h.geo.scalar.unit)).trans h.geo.budget)

lemma slope_cap : Kcap k k z ≤ Real.exp (u/10) := by
  have h₀ := (arch_le (le_refl k) (zero_le_one.trans h.geo.scalar.unit))
  unfold Kcap
  have he := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ ((k:ℝ)+1) by positivity)
  exact Real.exp_le_exp.mpr (by linarith only [h.geo.tiny,he])

lemma smooth (x : ℝ) (hx : x ≤ Kcap k k z) : SmoothRoom d x := by
  have hu := h.large
  have h₁ : 1+(16+2*x) ≤ Real.exp u := by
    have he := hx.trans h.slope_cap
    have hw : 4*Real.exp (u/10) ≤ Real.exp u :=
      up (times four (le_refl _) (Real.exp_pos _).le) (by linarith)
    have hg : 16 ≤ Real.exp (u/10) := (Kcap_ge k k (calibrated_z h.geo.scalar)).trans h.slope_cap
    linarith
  rw [SmoothRoom,h.R,h.T,h.J,h.η]
  refine ⟨le_rfl,Real.exp_pos _,?_,h₁⟩
  rw [←Real.exp_neg]
  exact up (times (show 16+2*x ≤ Real.exp u by linarith) (le_refl _) (Real.exp_pos _).le)
    (by linarith)

lemma inside (he : S = freqSet d.N) (hN : d.N = cut (510*arch k z)) :
    Stage.Inside S (Real.exp (502*arch k z)) := by
  intro j hj hv
  rw [he,freqSet_mem,hN]
  refine ⟨hj,Nat.le_floor ?_⟩
  rw [Nat.cast_natAbs,Int.cast_abs]
  exact up hv (by linarith [h.geo.scalar.arch_one k])

theorem settings (he : S = freqSet d.N) (hN : d.N = cut (510*arch k z))
    (hV : d.V = cut (101*z)) (ht : d.t = t)
    (hr : 8*d.D^4*(1+Real.log d.N)^3 ≤ Real.exp z)
    (hc : (40*d.c)^d.t ≤ Real.exp (-100000*horizon k z))
    (hb : (harmonic (primeBand a b))⁻¹ ≤ Real.exp (scarcity k t))
    (hp : Platform d (regularPrice t)) :
    Settings d k t z (Real.exp σ) (Real.exp υ) := by
  have h₁ : Real.log ((2:ℝ)^k) ≤ z :=
    (Calibration.depth_log (le_refl k)).trans (h.geo.scalar.kl.trans
      (by linarith [h.geo.scalar.ample'',h.geo.scalar.mil,h.geo.scalar.t_one]))
  refine ⟨h.geo.scalar,⟨h.geo.scalar.unit,h.geo.scalar.mil,h₁,he,h.Nhi,?_,hr,?_,hc⟩,hp,ht,
    h.R,hb,h.inside he hN,fun x _ hx => h.smooth x hx,fun _ _ hh => h.compare hh⟩
  · rw [hV];exact cut_upper _
  · rw [h.err];exact Real.exp_le_exp.mpr (by linarith [h.geo.signed])

end Dimensions

end
end Inverse47

-- ChooseDepth
/-!
Choose the fixed depth before the ambient bound. The small Fourier moment parameter is then independent of the ambient variable.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C D : Finset ℕ}
    {x y u v w z p q r s : ℝ}

open RoundBox Rates
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {c : Scale}

variable {L : ℝ}

structure Deep (k : ℕ) : Prop where
  size : 10000 ≤ (k:ℝ)
  log : 1 ≤ Real.log k
  depth : 1000*Real.log k ≤ Real.log ((2:ℝ)^k)

lemma deep_exists : ∃ k : ℕ, Deep k := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k,hs,hl,hk⟩ := ((hn.eventually (eventually_ge_atTop (10000:ℝ))).and
    (((Real.tendsto_log_atTop.comp hn).eventually (eventually_ge_atTop (1:ℝ))).and
      (hn.eventually (exp_log_wins (1000 / Real.log 2) 1 zero_lt_one)))).exists
  refine ⟨k,hs,hl,?_⟩
  rw [Real.log_pow]
  rw [Real.rpow_one,div_mul_eq_mul_div,div_le_iff₀ h₂] at hk
  exact hk

def smallMoment (k : ℕ) :=
  Real.exp (-(100000*((2:ℝ)^k)^2*(k:ℝ)^4*Real.log k)) / 40

lemma smallMoment_pos (k : ℕ) : 0 < smallMoment k := by unfold smallMoment;positivity

lemma smallMoment_le (hk : Deep k) : 40*smallMoment k ≤ 1 := by
  unfold smallMoment
  rw [mul_div_cancel₀ _ (by norm_num),Real.exp_le_one_iff]
  have := zero_le_one.trans hk.log
  exact neg_nonpos.mpr (by positivity)

lemma smallMoment_power (h : Calibration k t m z) :
    (40*smallMoment k)^t ≤ Real.exp (-100000*horizon k z) := by
  unfold smallMoment
  rw [mul_div_cancel₀ _ (by norm_num),←Real.exp_nat_mul,horizon,h.base,h.count]
  exact le_of_eq (by congr 1;ring)

def rounds (L : ℝ) := 2*⌊Real.log L⌋₊
def slotsAt (k : ℕ) (L : ℝ) := k^4*rounds L
def scaleAt (k : ℕ) (L : ℝ) := (slotsAt k L:ℝ)*Real.log k
def rootLog (L : ℝ) := L^(1/100:ℝ)

lemma rootLog_pow (hl : 0 ≤ L) (n : ℕ) : rootLog L ^ n = L^((n:ℝ)/100) := by
  rw [rootLog,← Real.rpow_mul_natCast hl]
  congr 1;ring

lemma rootLog_full (hl : 0 ≤ L) : rootLog L ^ 100 = L := by
  rw [rootLog_pow hl];norm_num

lemma rounds_range (h : 2 ≤ Real.log L) :
    Real.log L ≤ rounds L ∧ (rounds L:ℝ) ≤ 2*Real.log L := by
  unfold rounds
  push_cast
  constructor
  · linarith only [Nat.lt_floor_add_one (Real.log L),h]
  · linarith only [Nat.floor_le (show 0 ≤ Real.log L by linarith)]

end
end Inverse47

-- NarrowCells
/-!
Lower harmonic mass on fixed-width prime cells in log coordinates, from the registered ordinary log-interval estimate.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C D : Finset ℕ}
    {x y u v w z p q r s : ℝ}

open RoundBox Rates
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {c : Scale}

variable {L : ℝ}

def narrow (x : ℝ) := (Ioc (cut x) (cut (x+1/32))).filter Nat.Prime

lemma narrow_mem {p : ℕ} : p ∈ narrow x ↔ p.Prime ∧ x < Real.log p ∧ Real.log p ≤ x+1/32 := by
  rw [narrow,mem_filter,mem_Ioc,cut,cut,Nat.floor_lt (Real.exp_pos _).le,Nat.le_floor_iff
    (Real.exp_pos _).le]
  constructor
  · rintro ⟨⟨hl,hu⟩,hp⟩
    exact ⟨hp,(Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hp.pos)).mpr hl,
      (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hp.pos)).mpr hu⟩
  · rintro ⟨hp,hl,hu⟩
    exact ⟨⟨(Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hp.pos)).mp hl,
      (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hp.pos)).mp hu⟩,hp⟩

lemma narrow_primes (x : ℝ) : primeList (narrow x) := fun _ hp => (narrow_mem.mp hp).1

lemma narrow_sum (x : ℝ) :
    harmonic (narrow x) = reciprocalPrimeInterval 1 0 (Real.exp x) (Real.exp (x+1/32)) := by
  simp only [harmonic,narrow,sum_filter,reciprocalPrimeInterval,Nat.ModEq,Nat.mod_one,
    and_true,cut]

lemma narrow_ratio (hx : 1 ≤ x) :
    1 / (32*(x+1)) ≤ Real.log ((x+1/32)/x) := by
  have hp : 0 < x := by linarith
  have hq := Real.one_sub_inv_le_log_of_pos (show 0 < (x+1/32)/x by positivity)
  have he : 1 - ((x+1/32)/x)⁻¹ = 1 / (32*(x+1/32)) := by field_simp;ring
  rw [he] at hq
  exact le_trans (by gcongr;norm_num) hq

theorem narrow_mass :
    ∀ᶠ x : ℝ in atTop, 1 / (64*(x+1)) ≤ harmonic (narrow x) := by
  let P := actualProgressionInput
  filter_upwards [eventually_ge_atTop (1:ℝ),
    theta_log_error_small (32*P.errorConstant) P.decay P.decay_pos] with x hx he
  have hg := P.ordinary_log_interval hx
    (show x ≤ x+1/32 by linarith) (show x+1/32 ≤ x+1 by linarith)
  have h₁ := (abs_le.mp hg).1
  rw [narrow_sum]
  have hp : 0 < x := by linarith
  have h₂ : 1/(2*(x+1)) = 32*(1/(64*(x+1))) := by field_simp;ring
  have h₃ : 1/(32*(x+1)) = 2*(1/(64*(x+1))) := by field_simp;ring
  linarith only [h₁,he,h₂,h₃,narrow_ratio hx]

end
end Inverse47

-- Ambient
/-!
An ambient scale satisfying all count constraints and a uniform supply of narrow prime intervals, for every sufficiently large bound.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C D : Finset ℕ}
    {x y u v w z p q r s : ℝ}

open RoundBox Rates
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {c : Scale}

variable {L : ℝ}

lemma Deep.calibration (h : Deep k) (hl : 2 ≤ Real.log L)
    (ht : 4*(2:ℝ)^k*k ≤ Real.log L) :
    Calibration k (rounds L) (slotsAt k L) (scaleAt k L) := by
  have hm : (slotsAt k L:ℝ) = (k:ℝ)^4*rounds L := by rw [slotsAt];push_cast;rfl
  refine ⟨by linarith [h.size],h.log,h.depth,ht.trans (rounds_range hl).1,?_,hm,rfl⟩
  rw [hm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hh : 500 ≤ (k:ℝ)^2 := by nlinarith [h.size]
  exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by ring)

theorem Deep.room (h : Deep k) :
    ∀ᶠ L : ℝ in atTop, 100000*((k:ℝ)+1)*horizon k (scaleAt k L) ≤ rootLog L := by
  let B := 100000*((k:ℝ)+1)*((2:ℝ)^k)^2*(k:ℝ)^4*Real.log k
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2:ℝ)),
    exp_log_wins (2*B) (1/100) (by norm_num)] with L hl he
  have hb : 0 ≤ B := by have := zero_le_one.trans h.log;unfold B;positivity
  have hh := mul_le_mul_of_nonneg_left (rounds_range hl).2 hb
  refine le_trans (b:=B*(2*Real.log L)) ?_ (le_trans (le_of_eq (by ring)) he)
  refine le_trans (le_of_eq ?_) hh
  unfold B horizon scaleAt slotsAt
  push_cast;ring

structure Ambient (k t m : ℕ) (z s L : ℝ) : Prop where
  deep : Deep k
  big : 10^12 ≤ s
  id : s^100 = L
  ell : 1000 ≤ Real.log L
  round : Real.log L ≤ t ∧ (t:ℝ) ≤ 2*Real.log L
  data : Calibration k t m z
  room : 100000*((k:ℝ)+1)*horizon k z ≤ s
  short : ∀ x : ℝ, s ≤ x → 1 / (64*(x+1)) ≤ harmonic (narrow x)
  mertens : ∃ C : ℝ, MertensEstimate C ∧ C ≤ s
  harmonic : ∃ H : ℝ, MertensHarmonicEstimate H ∧ 400*(1+H) ≤ Real.log L

theorem choose_ambient (h : Deep k) :
    ∀ᶠ L : ℝ in atTop, Ambient k (rounds L) (slotsAt k L) (scaleAt k L) (rootLog L) L := by
  obtain ⟨C,H,hC,hH⟩ := primeEstimates
  have hs : Tendsto rootLog atTop atTop := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)
  obtain ⟨B,hB⟩ := eventually_atTop.1 narrow_mass
  filter_upwards [h.room,Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1000:ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4*(2:ℝ)^k*k)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (400*(1+H))),
    hs.eventually (eventually_ge_atTop (10^12:ℝ)),hs.eventually (eventually_ge_atTop C),
    hs.eventually (eventually_ge_atTop B),eventually_ge_atTop (0:ℝ)] with L hr hl ht hh hx hc hb h₀
  exact ⟨h,hx,rootLog_full h₀,hl,rounds_range (by linarith),
    h.calibration (by linarith) ht,hr,fun x he => hB x (hb.trans he),⟨C,hC,hc⟩,⟨H,hH,hh⟩⟩

end
end Inverse47

-- ScaleRoom
/-!
Coarse integer-power comparisons that imply all geometric growth requirements.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C D : Finset ℕ}
    {x y u v w z p q r s : ℝ}

open RoundBox Rates
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {c : Scale}

variable {L : ℝ}

namespace Ambient
variable (h : Ambient k t m z s L)
include h

lemma one : 1 ≤ s := by linarith [h.big]
lemma pos : 0 < s := zero_lt_one.trans_le h.one
lemma power_positive (n : ℕ) : 0 < s^n := pow_pos h.pos n
lemma pow_mono {i j : ℕ} (he : i ≤ j) : s^i ≤ s^j := pow_le_pow_right₀ h.one he

lemma pow_ge {i : ℕ} (hi : 1 ≤ i) : s ≤ s^i := by simpa only [pow_one] using h.pow_mono hi

lemma absorb {i j : ℕ} (hx : x ≤ s) (hi : i < j) : x*s^i ≤ s^j :=
  (mul_le_mul_of_nonneg_right hx (h.power_positive i).le).trans
    ((pow_succ' s i).symm.trans_le (h.pow_mono hi))

lemma absorb_num {i j : ℕ} (hx : x ≤ 10^12) (hi : i < j) : x*s^i ≤ s^j :=
  h.absorb (hx.trans h.big) hi

lemma logL : Real.log L = 100 * Real.log s := by
  rw [←h.id,Real.log_pow];norm_num

lemma s_le : s ≤ L := by rw [←h.id];exact h.pow_ge (by decide)
lemma Lpos : 0 < L := h.pos.trans_le h.s_le

lemma tiny : 100000*horizon k z ≤ s := by
  have ha := (h.data.arch_one k).trans (arch_le (le_refl k) (zero_le_one.trans h.data.unit))
  refine le_trans ?_ h.room
  exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (by linarith)

lemma reach : 100000*arch k z ≤ s :=
  (mul_le_mul_of_nonneg_left (arch_le (le_refl k) (zero_le_one.trans h.data.unit))
    (by norm_num)).trans h.tiny

lemma zbound : z ≤ s := by
  linarith [h.reach,arch_ge k (zero_le_one.trans h.data.unit),h.data.unit]

lemma mbound : (m:ℝ) ≤ s := h.data.mil.trans h.zbound
lemma tbound : (t:ℝ) ≤ s := by linarith [h.mbound,h.data.ample'',h.data.t_one]
lemma kbound : (k:ℝ) ≤ s := h.data.kl.trans h.tbound
lemma ell_le : Real.log L ≤ s := h.round.1.trans h.tbound

lemma rbound : (2:ℝ)^k ≤ s := by
  have hp := le_mul_of_one_le_right (show 0 ≤ (2:ℝ)^k by positivity) h.data.unit
  change (2:ℝ)^k ≤ arch k z at hp
  linarith [hp,h.reach,h.data.arch_one k]

lemma geometry : Geometry k t m z (s^66) (s^89) (s^72) (s^90) := by
  have hv : arch k z ≤ s := by linarith [h.reach,h.data.arch_one k]
  exact ⟨h.data,h.room.trans (h.pow_ge (by decide)),h.pow_mono (by decide),
    h.one.trans (h.pow_ge (by decide)),h.pow_mono (by decide),
    h.absorb hv (by decide),h.absorb hv (by decide)⟩

end Ambient

end
end Inverse47

-- BulkSupply
/-!
The bulk band has logarithmically growing reciprocal mass. A fixed upper portion has bounded positive mass as well.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C D : Finset ℕ}
    {x y u v w z p q r s : ℝ}

open RoundBox Rates
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {c : Scale}

variable {L : ℝ}

def bulkLo (s : ℝ) := cut (s^80)
def bulkHi (s : ℝ) := cut (s^85)
def netHeight (s : ℝ) := cut (6*s^90)

lemma log_power_lower {q : ℕ} (hs : 0 < s) (he : s^q ≤ x) :
    q*Real.log s ≤ Real.log x := by
  rw [←Real.log_pow]
  exact Real.log_le_log (pow_pos hs q) he

lemma power_exp_upper {q : ℕ} (hs : 0 < s) (he : q*Real.log s ≤ x) :
    s^q ≤ Real.exp x := by
  apply (Real.log_le_iff_le_exp (pow_pos hs q)).mp
  rw [Real.log_pow];exact he

namespace Ambient
variable (h : Ambient k t m z s L)
include h

lemma bulk_first : 3 ≤ bulkLo s := cut_large (by linarith [h.big,h.pow_ge (i:=80) (by decide)])
lemma bulk_order : bulkLo s ≤ bulkHi s := cut_mono (h.pow_mono (by decide))

lemma log_first : s^80-1 ≤ Real.log (bulkLo s) ∧ Real.log (bulkLo s) ≤ s^80 :=
  cut_log (h.one.trans (h.pow_ge (by decide)))
lemma log_last : s^85-1 ≤ Real.log (bulkHi s) ∧ Real.log (bulkHi s) ≤ s^85 :=
  cut_log (h.one.trans (h.pow_ge (by decide)))
lemma first_min : 300*s^72 ≤ Real.log (bulkLo s) := by
  have he := h.absorb_num (x:=301) (i:=72) (j:=80) (by norm_num) (by decide)
  linarith only [h.log_first.1,he,h.one,h.pow_ge (i:=72) (by decide)]

lemma band_mass : Real.log L/100 ≤ Inverse47.harmonic (primeBand (bulkLo s) (bulkHi s)) := by
  obtain ⟨H,hh,he⟩ := h.harmonic
  have hs := h.one.trans (h.pow_ge (i:=72) (by decide))
  have hf : Real.log (Real.log (bulkLo s)) ≤ 80*Real.log s := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using
      Real.log_le_log (show 0 < Real.log (bulkLo s) by linarith [h.first_min]) h.log_first.2
  have hb : 84*Real.log s ≤ Real.log (Real.log (bulkHi s)) := by
    have hd := h.absorb_num (x:=2) (i:=84) (j:=85) (by norm_num) (by decide)
    have hx : s^84 ≤ Real.log (bulkHi s) :=
      by linarith only [h.one,h.pow_ge (i:=84) (by decide),hd,h.log_last.1]
    simpa only [Nat.cast_ofNat] using log_power_lower h.pos hx
  refine le_trans ?_ (band_long hh ((by decide : 2 ≤ 3).trans h.bulk_first) h.bulk_order)
  linarith only [he,h.logL,h.ell,hf,hb]

lemma band : BulkRange (bulkLo s) (bulkHi s) :=
  ⟨h.bulk_first,h.bulk_order,
    by linarith [h.first_min,h.one,h.pow_ge (i:=72) (by decide)],
    by linarith [h.ell,h.band_mass]⟩

lemma large_band : Real.exp (300*s^72) ≤ bulkLo s :=
  (Real.le_log_iff_exp_le (Nat.cast_pos.mpr
    ((by decide : 0 < 3).trans_le h.bulk_first))).mp h.first_min

lemma log_band : Real.log (bulkHi s) ≤ Real.exp (s^72) := by
  refine h.log_last.2.trans ?_
  refine power_exp_upper h.pos ?_
  push_cast
  linarith only [h.ell_le,h.logL,h.ell,h.pow_ge (i:=72) (by decide)]

end Ambient

end
end Inverse47

-- BulkTop
/-!
The original bulk prior gives enough probability to the upper part of the range to select a large product by averaging.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C D : Finset ℕ}
    {x y u v w z p q r s : ℝ}

open RoundBox Rates
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {c : Scale}

variable {L : ℝ}

def highSlice (s : ℝ) := primeBand (cut (9/10*s^85)) (bulkHi s)

namespace Ambient
variable (h : Ambient k t m z s L)
include h

lemma slice_order :
    bulkLo s ≤ cut (9/10*s^85) ∧ cut (9/10*s^85) ≤ bulkHi s := by
  have he := h.absorb_num (x:=2) (i:=80) (j:=85) (by norm_num) (by decide)
  have hp := h.one.trans (h.pow_ge (i:=80) (by decide))
  exact ⟨cut_mono (by linarith),cut_mono (by linarith)⟩

lemma slice_sub : highSlice s ⊆ primeBand (bulkLo s) (bulkHi s) := by
  intro q hq
  obtain ⟨hl,hr,hp⟩ := primeBand_mem.mp hq
  exact primeBand_mem.mpr ⟨h.slice_order.1.trans hl,hr,hp⟩

lemma slice_log {q : ℕ} (hq : q ∈ highSlice s) : 4/5*s^85 ≤ Real.log q := by
  have he : 10 ≤ s^85 := by linarith [h.big,h.pow_ge (i:=85) (by decide)]
  refine le_trans ?_ (Real.log_le_log (Nat.cast_pos.mpr
    (show 0 < cut (9/10*s^85) from lt_of_lt_of_le (by decide) (h.bulk_first.trans h.slice_order.1)))
    (Nat.cast_le.mpr (primeBand_mem.mp hq).1))
  linarith only [he,(cut_log (show 1 ≤ 9/10*s^85 by linarith)).1]

lemma slice_mass : 1/20 ≤ Inverse47.harmonic (highSlice s) := by
  obtain ⟨C,hC,hc⟩ := h.mertens
  obtain ⟨hl,hr⟩ := h.slice_order
  have hq := band_short hC (((by decide : 1 ≤ 3).trans h.bulk_first).trans hl) hr
  have he := h.absorb_num (x:=100) (i:=1) (j:=85) (by norm_num) (by decide)
  rw [pow_one] at he
  have hp : 0 < Real.log (bulkHi s) := by linarith only [he,h.big,h.log_last.1]
  apply le_of_mul_le_mul_left _ hp
  unfold highSlice
  have hv := (cut_log (show 1 ≤ 9/10*s^85 by linarith [h.big])).2
  linarith only [he,h.big,hq,hc,hv,h.log_last.1]

lemma band_cap : Inverse47.harmonic (primeBand (bulkLo s) (bulkHi s)) ≤ L := by
  obtain ⟨C,hC,hc⟩ := h.mertens
  have hl : 1 ≤ bulkHi s := ((by decide : 1 ≤ 3).trans h.bulk_first).trans h.bulk_order
  have hh := band_upper hC hl (bulkLo s)
  refine le_trans ?_ (hh.trans ?_)
  · refine sum_le_sum fun p hp => ?_
    have hx := (h.band.2.2.1.trans (Real.log_le_log
      (Nat.cast_pos.mpr ((by decide : 0 < 3).trans_le h.bulk_first))
      (Nat.cast_le.mpr (primeBand_mem.mp hp).1)))
    rw [←one_div]
    exact div_le_div_of_nonneg_right hx (by positivity)
  · rw [←h.id]
    linarith only [h.log_last.2,hc,h.pow_ge (i:=85) (by decide),
      h.absorb_num (x:=2) (i:=85) (j:=100) (by norm_num) (by decide)]

end Ambient

end
end Inverse47

-- PriorPrice
/-!
Uniform normalizing constants for all three kinds of prime prior.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C D : Finset ℕ}
    {x y u v w z p q r s : ℝ}

open RoundBox Rates
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {c : Scale}

variable {L : ℝ}

namespace Ambient
variable (h : Ambient k t m z s L)
include h

lemma narrow_lower (hx : s ≤ x) (hu : x ≤ L) :
    Real.exp (-(2*t)) ≤ Inverse47.harmonic (narrow x) := by
  refine le_trans ?_ (h.short x hx)
  have hp : 0 < x := h.pos.trans_le hx
  rw [Real.exp_neg,←one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have hv : L ≤ Real.exp t := (Real.log_le_iff_le_exp h.Lpos).mp h.round.1
  have hh : 128 ≤ L := by linarith [h.s_le,h.big]
  rw [two_mul,Real.exp_add]
  refine le_trans ?_ (mul_le_mul hv hv h.Lpos.le (Real.exp_pos _).le)
  nlinarith

lemma price_narrow (hx : s ≤ x) (hu : x ≤ L) :
    0 < Inverse47.harmonic (narrow x) ∧
      (Inverse47.harmonic (narrow x))⁻¹ ≤ Real.exp (2*t) := by
  have he := h.narrow_lower hx hu
  exact ⟨(Real.exp_pos _).trans_le he,by simpa only [neg_neg] using Rates.inv_le he⟩

lemma scarcity_bound : Real.exp (-scarcity k t) ≤ Real.log L/(800*k) := by
  have hk := h.data.kpos
  rw [scarcity,neg_sub,Real.exp_sub,Real.exp_log h.data.tpos,
    show 3*Real.log k = ((3:ℕ):ℝ)*Real.log k by norm_num,
    Real.exp_nat_mul,Real.exp_log hk]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hh : 1600 ≤ (k:ℝ)^2 := by nlinarith [h.deep.size]
  calc
    _ ≤ (2*Real.log L)*(800*k) :=
      mul_le_mul_of_nonneg_right h.round.2 (by positivity)
    _ = Real.log L * (k*1600) := by ring
    _ ≤ Real.log L * (k*(k:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hk.le) (by linarith [h.ell])
    _ = _ := by ring

lemma bulk_scarce :
    (Inverse47.harmonic (primeBand (bulkLo s) (bulkHi s)))⁻¹ ≤ Real.exp (scarcity k t) := by
  have he : Real.exp (-scarcity k t) ≤ Real.log L/100 :=
    h.scarcity_bound.trans (div_le_div_of_nonneg_left (by linarith [h.ell])
      (by norm_num) (by linarith [h.deep.size]))
  simpa only [neg_neg] using Rates.inv_le (he.trans h.band_mass)

lemma supply_cost {A : MasksFamily} {p : Fin k → Finset ℕ} (hp : Supply k L A x p)
    (i : Fin k) : 0 < Inverse47.harmonic (p i) ∧
      (Inverse47.harmonic (p i))⁻¹ ≤ Real.exp (scarcity k t) := by
  have h₀ := h.scarcity_bound.trans (hp.large i)
  exact ⟨(Real.exp_pos _).trans_le h₀,by simpa only [neg_neg] using Rates.inv_le h₀⟩

end Ambient

end
end Inverse47

-- NetHeight
/-!
A common height for all progression tests and frequency ranges. Fixed constants are absorbed by the gap between successive powers of s.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m k t N : ℕ}
    {d : Survey S Γ a b m} {C D : Finset ℕ}
    {x y u v w z p q r s : ℝ}

open RoundBox Rates
variable {P X Y T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {c : Scale}

variable {L : ℝ}

namespace Ambient
variable (h : Ambient k t m z s L)
include h

lemma height_upper : (netHeight s:ℝ) ≤ Real.exp (L/1000000) := by
  refine up (cut_upper _) ?_
  rw [←h.id]
  linarith only [h.absorb_num (x:=6000000) (i:=90) (j:=100) (by norm_num) (by decide)]

lemma height_lower : Real.exp (5*s^90) ≤ netHeight s := by
  have hp := h.one.trans (h.pow_ge (i:=90) (by decide))
  have he := cut_log (show 1 ≤ 6*s^90 by linarith)
  have hn := Nat.cast_pos (α:=ℝ) |>.mpr
    ((by decide : 0 < 3).trans_le (cut_large (show 2 ≤ 6*s^90 by linarith)))
  exact (Real.le_log_iff_exp_le hn).mp (by linarith [he.1])

lemma height_pos : 1 ≤ netHeight s := by
  refine (Nat.cast_le (α:=ℝ)).mp ?_
  rw [Nat.cast_one]
  exact (Rates.one (by linarith [h.pow_ge (i:=90) (by decide),h.one])).trans h.height_lower

lemma height_space : 4*s^72 ≤ L/1000000 := by
  rw [←h.id]
  linarith only [h.absorb_num (x:=4000000) (i:=72) (j:=100) (by norm_num) (by decide)]

lemma bulk_last_cap : (bulkHi s:ℝ) ≤ Real.exp (s^89) :=
  up (cut_upper _) (h.pow_mono (by decide))

lemma rare : 510*arch k z < s := by
  linarith only [h.reach,h.data.arch_one k]

lemma small_range {A : MasksFamily} {p : Fin k → Finset ℕ} (hp : Supply k L A x p)
    (i : Fin k) {q : ℕ} (hq : q ∈ p i) :
    cut (510*arch k z) < q ∧ q < bulkLo s ∧ (q:ℝ) ≤ Real.exp (s^66) := by
  obtain ⟨hc,hl,hu⟩ := hp.ok i q hq
  have hs : s = rootLog L := by
    have ht : (s^100) = rootLog L^100 := h.id.trans (rootLog_full h.Lpos.le).symm
    exact (pow_left_inj₀ h.pos.le (by have := h.Lpos;unfold rootLog;positivity)
      (by decide : (100:ℕ) ≠ 0)).mp ht
  have h₁ : s ≤ L^(63/100:ℝ) := by
    rw [hs,rootLog]
    exact Real.rpow_le_rpow_of_exponent_le (h.one.trans h.s_le) (by norm_num)
  have h₂ : Real.log q ≤ s^66 := by rw [hs,rootLog_pow h.Lpos.le];norm_num at hu ⊢;exact hu
  have hn := Nat.cast_pos (α:=ℝ) |>.mpr hc.prime.pos
  refine ⟨?_,?_,(Real.log_le_iff_le_exp hn).mp h₂⟩
  · exact (Nat.cast_lt (α:=ℝ)).mp ((cut_upper _).trans_lt
      ((Real.lt_log_iff_exp_lt hn).mp (h.rare.trans (h₁.trans_lt hl))))
  · apply (Nat.cast_lt (α:=ℝ)).mp
    apply lt_of_not_ge
    intro he
    have hv := Real.log_le_log (Nat.cast_pos.mpr
      ((by decide : 0 < 3).trans_le h.bulk_first)) he
    linarith only [hv,h₂,h.first_min,h.pow_mono (show 66 ≤ 72 by decide),
      h.one,h.pow_ge (i:=72) (by decide)]

end Ambient

end
end Inverse47

