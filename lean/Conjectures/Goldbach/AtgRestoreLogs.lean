import Mathlib
import Conjectures.Goldbach.AtgResidueMatching
import Conjectures.Goldbach.AtgWheelAssembly
import Conjectures.Goldbach.SingleNMajorMainAndSieveL2
import Conjectures.Goldbach.DeepThreeQuartersFromFareyError
import Conjectures.Goldbach.AnalyticLargeSieve
import Conjectures.Goldbach.MajorArcAbelApproximation
-- SPDX-License-Identifier: Apache-2.0

noncomputable section
namespace RestoreArc
open Real Finset Filter MeasureTheory AtgWheel
open Conjectures.Goldbach

def W (n : ℕ) := Icc 3 (n-3)
def L (n : ℕ) := Real.log n
def R (n : ℕ) := Real.log (L n)
def Q (n : ℕ) := ⌊(L n)^2⌋₊
def rad (n : ℕ) := (L n)^2 / n
def major (n : ℕ) := {t : ℝ | ∃ q ∈ Icc 1 (Q n), ∃ a ∈ range (q+1),
  |q*t - (a:ℝ)| ≤ rad n}
def raw (x : ℕ) := err x / Real.log x
def flatW (n x : ℕ) := L n * raw x
def delta (n x : ℕ) := flatW n x - err x
def early (n x : ℕ) : ℝ := if (x:ℝ) ≤ n/(L n)^4 then 1 else 0

structure Ready (n : ℕ) : Prop where
  big : 10000 ≤ n
  log : 10 ≤ L n
  loglog : 1 ≤ R n
  small : 8 * R n ≤ L n
  log_sq : (L n)^2 ≤ (n:ℝ)

theorem eventually_ready : ∀ᶠ n : ℕ in atTop, Ready n := by
  have hnat := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have hl : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hnat
  have hr : Tendsto R atTop atTop := Real.tendsto_log_atTop.comp hl
  filter_upwards [eventually_ge_atTop 10000,hl.eventually_ge_atTop 10,hr.eventually_ge_atTop 1,
    hl.eventually (FifthAP.log_small 8 1),hnat.eventually (FifthAP.log_small 1 2)]
    with n hn hL hR hs ht
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  simp only [pow_one] at hs
  simp only [one_mul] at ht
  refine ⟨hn,hL,hR,hs.trans ?_,ht.trans ?_⟩
  · exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  · exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

variable {n x : ℕ}

theorem Ready.pos (h : Ready n) : 0 < n := lt_of_lt_of_le (by decide) h.big
theorem Ready.posR (h : Ready n) : (0:ℝ) < n := by exact_mod_cast h.pos
theorem Ready.lpos (h : Ready n) : 0 < L n := by linarith [h.log]
theorem Ready.rpos (h : Ready n) : 0 < R n := by linarith [h.loglog]
theorem Ready.qpos (h : Ready n) : 1 ≤ Q n := Nat.le_floor (by rw [Nat.cast_one]; exact one_le_pow₀ (by linarith [h.log]))
theorem qle (n : ℕ) : (Q n:ℝ) ≤ (L n)^2 := Nat.floor_le (sq_nonneg _)
theorem rad_nonneg (n : ℕ) : 0 ≤ rad n := div_nonneg (sq_nonneg _) (by positivity)

theorem W_card (n : ℕ) : ((W n).card:ℝ) ≤ n := by
  rw [W,Nat.card_Icc]
  exact_mod_cast (show n-3+1-3 ≤ n by omega)

theorem W_bounds (hx : x ∈ W n) : 3 ≤ x ∧ x ≤ n := by
  obtain ⟨a,b⟩ := mem_Icc.mp hx
  exact ⟨a,b.trans (Nat.sub_le _ _)⟩

theorem W_sub (hx : x ∈ W n) : n-x ∈ W n := by
  simp only [W,mem_Icc] at hx ⊢
  omega

theorem reflect_sum (n : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ W n, f (n-x)) = ∑ x ∈ W n, f x := by
  refine sum_bij' (fun x _ => n-x) (fun x _ => n-x) (fun _ hx => W_sub hx)
    (fun _ hx => W_sub hx) ?_ ?_ (fun _ _ => rfl)
  · exact fun _ hx => Nat.sub_sub_self (W_bounds hx).2
  · exact fun _ hx => Nat.sub_sub_self (W_bounds hx).2

theorem model_abs (x : ℕ) : |model x| ≤ 4 := by unfold model; split <;> norm_num

theorem log_bounds (hx : x ∈ W n) : 1 ≤ Real.log x ∧ Real.log x ≤ L n := by
  obtain ⟨hx3,hxn⟩ := W_bounds hx
  have hx0 : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 3) (show (3:ℝ) ≤ x by exact_mod_cast hx3)
  exact ⟨by linarith [Real.log_three_gt_d9],Real.log_le_log hx0 (by exact_mod_cast hxn)⟩

theorem pr_le {k : ℕ} (hk : k ≤ n) : pr k ≤ L n := by
  unfold pr L
  split
  · rename_i hp
    exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hk)
  · exact Real.log_natCast_nonneg _

theorem pr_total (n : ℕ) : (∑ x ∈ W n, pr x) ≤ 2*(n:ℝ) := by
  have ht := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) n)
  rw [Chebyshev.theta_eq_sum_primesLE_log] at ht
  refine le_trans ?_ (ht.trans (mul_le_mul_of_nonneg_right FifthAP.log_four.2.le (by positivity)))
  unfold pr
  rw [← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Real.log_natCast_nonneg _)
  intro p hp
  exact Nat.mem_primesLE.mpr ⟨(W_bounds (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩

theorem err_bound (x : ℕ) : |err x| ≤ pr x + 4 := by
  unfold err
  exact (abs_sub _ _).trans (add_le_add (abs_of_nonneg (AtgWheel.nn x)).le (model_abs x))

theorem err_total (n : ℕ) : (∑ x ∈ W n, |err x|) ≤ 6*(n:ℝ) := by
  refine (sum_le_sum fun x _ => err_bound x).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  linarith only [pr_total n, W_card n]

theorem err_le (h : Ready n) (hx : x ∈ W n) : |err x| ≤ 2*L n := by
  linarith [err_bound x,pr_le (W_bounds hx).2,h.log]

theorem err_sq (h : Ready n) : (∑ x ∈ W n, (err x)^2) ≤ 12*n*L n := by
  calc
    _ ≤ ∑ x ∈ W n, 2*L n*|err x| := by
      refine sum_le_sum fun x hx => ?_
      rw [← sq_abs,sq]
      exact mul_le_mul_of_nonneg_right (err_le h hx) (abs_nonneg _)
    _ ≤ 2*L n*(6*n) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (err_total n) (by linarith [h.log])
    _ = _ := by ring

theorem raw_bound (hx : x ∈ W n) : |raw x| ≤ 5 := by
  have hl := (log_bounds hx).1
  have hp : pr x ≤ Real.log x := pr_le (le_refl x)
  rw [raw,abs_div,abs_of_pos (by linarith : 0 < Real.log x),div_le_iff₀ (by linarith)]
  linarith [err_bound x]

theorem flat_bound (h : Ready n) (hx : x ∈ W n) : |flatW n x| ≤ 5*L n := by
  rw [flatW,abs_mul,abs_of_pos h.lpos,mul_comm]
  exact mul_le_mul_of_nonneg_right (raw_bound hx) h.lpos.le

theorem early_nn (n x : ℕ) : 0 ≤ early n x := by unfold early; split <;> norm_num

theorem early_total (n : ℕ) : (∑ x ∈ W n, early n x) ≤ n/(L n)^4 := by
  unfold early
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hs : (W n).filter (fun x : ℕ => (x:ℝ) ≤ n/(L n)^4) ⊆ Icc 1 ⌊n/(L n)^4⌋₊ := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    exact mem_Icc.mpr ⟨by have := (W_bounds h1).1; omega,Nat.le_floor h2⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.floor_le (by positivity)

theorem late_delta (h : Ready n) (hx : x ∈ W n) (hlate : ¬ (x:ℝ) ≤ n/(L n)^4) :
    |delta n x| ≤ (8*R n / L n)*|err x| := by
  have hl := h.lpos
  have hn := h.posR
  have hr := h.rpos
  have ht := Real.log_le_log (by positivity) (le_of_not_ge hlate)
  rw [Real.log_div hn.ne' (by positivity),Real.log_pow,Nat.cast_ofNat] at ht
  change L n - 4*R n ≤ Real.log x at ht
  obtain ⟨hx1,hxl⟩ := log_bounds hx
  have hx0 : 0 < Real.log x := by linarith
  have hid : delta n x = ((L n - Real.log x)/Real.log x)*err x := by
    unfold delta flatW raw
    field_simp
  rw [hid,abs_mul,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hxl) hx0.le)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [div_le_div_iff₀ hx0 hl]
  nlinarith only [mul_le_mul_of_nonneg_right ht hl.le,
    mul_le_mul_of_nonneg_left (show L n ≤ 2*Real.log x by linarith [h.small]) hr.le]

theorem delta_sq (h : Ready n) :
    (∑ x ∈ W n, (delta n x)^2) ≤ 1000*(n:ℝ)*(R n)^2 / L n := by
  have hl := h.lpos
  have hr := h.rpos
  have hn := h.posR
  have hstep (x : ℕ) (hx : x ∈ W n) : (delta n x)^2 ≤
      (8*R n/L n)^2 * (err x)^2 + (7*L n)^2 * early n x := by
    by_cases hb : (x:ℝ) ≤ n/(L n)^4
    · have hd : |delta n x| ≤ 7*L n :=
        (abs_sub _ _).trans (by linarith [flat_bound h hx,err_le h hx])
      rw [early,ite_eq_left hb,mul_one]
      exact (sq_le_sq.mpr (by rwa [abs_of_pos (by positivity : 0 < 7*L n)])).trans
        (le_add_of_nonneg_left (by positivity))
    · refine (le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (early_nn n x))))
      have hi := pow_le_pow_left₀ (abs_nonneg _) (late_delta h hx hb) 2
      simpa only [mul_pow,sq_abs] using hi
  refine (sum_le_sum hstep).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (err_sq h) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (early_total n) (sq_nonneg _))).trans ?_
  have hrl : 1 ≤ R n ^ 2 * L n :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ h.loglog) (by linarith [h.log])
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hrl hn.le]

end RestoreArc
end

noncomputable section
namespace RestoreArc
open Real Finset Filter AtgWheel
open Conjectures.Goldbach.SingleNMajorMainAndSieveL2Aux
open OAI.Problem337.PrimePairSieve

theorem singular_le {n : ℕ} (h : Ready n) :
    CentralSelberg.singular n ≤ Real.exp 24 * R n ^ 6 := by
  let k := ⌊L n⌋₊
  let S := n.primeFactors.filter (2 < ·)
  let f (p : ℕ) := 1 + 1 / ((p:ℝ)-2)
  have hk : 4 ≤ k := Nat.le_floor (by rw [Nat.cast_ofNat]; linarith [h.log])
  have hkr : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hpos (p : ℕ) (hp : p ∈ S) : 1 ≤ f p := by
    have h2 : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    unfold f
    exact le_add_of_nonneg_right (by positivity)
  have hlarge : (∏ p ∈ S.filter (fun p => ¬p ≤ k), f p) ≤ Real.exp 6 := by
    have he : S.filter (fun p => ¬p ≤ k) = n.primeFactors.filter (k < ·) := by
      ext p
      simp only [S,mem_filter]
      exact ⟨fun h => ⟨h.1.1,lt_of_not_ge h.2⟩,fun h => ⟨⟨h.1,by omega⟩,not_le.mpr h.2⟩⟩
    have hsq := zone3_prod_bound n n h.big h.pos le_rfl
    change (∏ p ∈ n.primeFactors.filter (k < ·), (f p)^2) ≤ Real.exp 6 at hsq
    rw [← he] at hsq
    refine le_trans ?_ hsq
    refine Finset.prod_le_prod₀ (fun p hp => zero_le_one.trans (hpos p (mem_filter.mp hp).1)) ?_
    exact fun p hp => le_self_pow₀ (hpos p (mem_filter.mp hp).1) (by decide)
  have hsmall : (∏ p ∈ S.filter (· ≤ k), f p) ≤ Real.exp 18 * R n ^ 6 := by
    have hm : S.filter (· ≤ k) ⊆ (Icc 2 k).filter Nat.Prime := by
      intro p hp
      obtain ⟨hp',hp2⟩ := mem_filter.mp hp
      obtain ⟨hp'',hp3⟩ := mem_filter.mp hp'
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp3.le,hp2⟩, Nat.prime_of_mem_primeFactors hp''⟩
    have hsum : (∑ p ∈ S.filter (· ≤ k), 1/(p:ℝ)) ≤ 2*Real.log (R n) + 6 := by
      refine (sum_le_sum_of_subset_of_nonneg hm (fun _ _ _ => by positivity)).trans
        ((sum_prime_inv_le k hk).trans ?_)
      have hl : Real.log (k:ℝ) ≤ R n :=
        Real.log_le_log hk0 (Nat.floor_le h.lpos.le)
      gcongr
      exact Real.log_pos (by linarith)
    calc
      _ ≤ ∏ p ∈ S.filter (· ≤ k), Real.exp (3 * (1/(p:ℝ))) := by
        refine Finset.prod_le_prod₀ (fun p hp => zero_le_one.trans (hpos p (mem_filter.mp hp).1)) ?_
        intro p hp
        have h3 : (3:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2
        have h2 : (2:ℝ) < p := by linarith
        have h' : 1 / ((p:ℝ)-2) ≤ 3 * (1/(p:ℝ)) := by
          rw [mul_one_div,div_le_div_iff₀ (by linarith) (by linarith)]
          linarith
        unfold f
        linarith [Real.add_one_le_exp (3 * (1/(p:ℝ)))]
      _ = Real.exp (3 * ∑ p ∈ S.filter (· ≤ k), 1/(p:ℝ)) := by rw [mul_sum, Real.exp_sum]
      _ ≤ Real.exp (18 + (↑(6:ℕ):ℝ)*Real.log (R n)) :=
        Real.exp_le_exp.mpr (by rw [Nat.cast_ofNat]; linarith only [hsum])
      _ = _ := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log h.rpos]
  change ∏ p ∈ S, f p ≤ _
  rw [← prod_filter_mul_prod_filter_not S (· ≤ k)]
  refine (mul_le_mul hsmall hlarge
    (prod_nonneg (fun p hp => zero_le_one.trans (hpos p (mem_filter.mp hp).1))) (by positivity)).trans ?_
  rw [show (24:ℝ) = 18 + 6 by norm_num,Real.exp_add]
  exact le_of_eq (by ring)

def pairC := 4114 * Real.exp 24 + 32
theorem pairC_pos : 0 < pairC := by unfold pairC; positivity

def PairBound (n : ℕ) := ((primePairs n).card:ℝ) * L n ^ 2 ≤ 4114*n*CentralSelberg.singular n

theorem pair_ready : ∀ᶠ n : ℕ in atTop, Even n → PairBound n := by
  obtain ⟨X,_,hX⟩ := primePairs_mul_log_sq_le
  exact eventually_atTop.mpr ⟨X,hX⟩

theorem pr_pair (n : ℕ) :
    (∑ x ∈ W n, pr x * pr (n-x)) ≤ ((primePairs n).card:ℝ)*L n ^ 2 := by
  calc
    _ ≤ ∑ x ∈ W n, if x ∈ primePairs n then L n ^ 2 else 0 := by
      refine sum_le_sum fun x hx => ?_
      by_cases h1 : x.Prime
      · by_cases h2 : (n-x).Prime
        · have hp : x ∈ primePairs n := by
            have hw := mem_Icc.mp hx
            exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h1,h2⟩
          rw [ite_eq_left hp,sq]
          exact mul_le_mul (pr_le (W_bounds hx).2) (pr_le (Nat.sub_le _ _))
            (AtgWheel.nn _) (Real.log_natCast_nonneg _)
        · simp [pr,h2]; split <;> positivity
      · simp [pr,h1]; split <;> positivity
    _ ≤ _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
        (fun _ hx => (mem_filter.mp hx).2))) (sq_nonneg _)

theorem err_pair {n : ℕ} (h : Ready n) (hp : PairBound n) :
    (∑ x ∈ W n, |err x| * |err (n-x)|) ≤ pairC * n * R n ^ 6 := by
  calc
    _ ≤ ∑ x ∈ W n, (pr x * pr (n-x) + 4*pr x + 4*pr (n-x) + 16) := by
      refine sum_le_sum fun x _ => ?_
      exact (mul_le_mul (err_bound x) (err_bound (n-x)) (abs_nonneg _)
        ((abs_nonneg _).trans (err_bound x))).trans_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,reflect_sum,
        sum_const,nsmul_eq_mul]
      have hh := (pr_pair n).trans (hp.trans (mul_le_mul_of_nonneg_left (singular_le h)
        (by positivity : 0 ≤ (4114:ℝ)*n)))
      have ht := mul_le_mul_of_nonneg_left (one_le_pow₀ h.loglog (n := 6))
        (Nat.cast_nonneg (α := ℝ) n)
      unfold pairC
      linarith only [hh, ht, pr_total n, W_card n]

end RestoreArc
end

noncomputable section
namespace RestoreArc
open Real Finset Filter AtgWheel intervalIntegral

def oddSupport (n : ℕ) (f : ℕ → ℝ) := ∀ x ∈ W n, f x ≠ 0 → x % 2 = 1

theorem err_odd (n : ℕ) : oddSupport n err := by
  intro x hx he
  by_cases hp : x.Prime
  · have hx3 := (W_bounds hx).1
    obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega)
    omega
  have hc : x.Coprime 30 := by by_contra h; simp [err,model,pr,hp,h] at he
  by_contra hf
  have h2 : 2 ∣ Nat.gcd x 30 := Nat.dvd_gcd (by omega) (by decide)
  rw [hc.gcd_eq_one] at h2
  omega

theorem flat_odd (n : ℕ) : oddSupport n (flatW n) := by
  intro x hx he
  apply err_odd n x hx
  intro h
  simp [flatW,raw,h] at he

theorem quarter_diag {n : ℕ} (hn : Even n) (f : ℕ → ℝ) (hf : oddSupport n f) :
    (∫ t in (0:ℝ)..1/4, J n f f t) =
      (∑ x ∈ W n, f x * f (n-x)) * (1/4) := by
  simp_rw [AtgWheel.expand]
  have ht (x y : ℕ) : Continuous (fun t => f x * f y * Real.cos (freq n x y*t)) := by fun_prop
  rw [integral_finsetSum (fun x _ =>
    (continuous_finsetSum _ (fun y _ => ht x y)).intervalIntegrable _ _), sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [integral_finsetSum (fun y _ => (ht x y).intervalIntegrable _ _),sum_eq_single (n-x)]
  · have hx' := (W_bounds hx).2
    simp [freq,Nat.cast_sub hx',integral_const,smul_eq_mul] <;> ring
  · intro y hy hneq
    by_cases h1 : f x = 0
    · simp [h1]
    by_cases h2 : f y = 0
    · simp [h2]
    have hxx := hf x hx h1
    have hyy := hf y hy h2
    have hx' := (W_bounds hx).2
    obtain ⟨j,hj⟩ := hn
    let k : ℤ := ((x:ℤ)+y-n)/2
    have hk : (x:ℤ)+y-n = 2*k := by unfold k; omega
    have hd : (x:ℝ)+y-n = 2*k := by exact_mod_cast hk
    have nz : (x:ℝ)+y-n ≠ 0 := by
      intro h
      have h' : x+y=n := by exact_mod_cast sub_eq_zero.mp h
      omega
    have hne : freq n x y ≠ 0 := mul_ne_zero (by positivity) nz
    have hval : freq n x y * (1/4) = (k:ℝ)*π := by rw [freq,hd]; ring
    rw [integral_const_mul, integral_comp_mul_left Real.cos hne,
      integral_cos,hval,Real.sin_int_mul_pi,mul_zero,Real.sin_zero,sub_zero,smul_zero,mul_zero]
  · intro h
    exact (h (W_sub hx)).elim

def changeJ (n : ℕ) (t : ℝ) := J n err err t - J n (flatW n) (flatW n) t

theorem change_continuous (n : ℕ) : Continuous (changeJ n) :=
  (AtgWheel.cont n err err).sub (AtgWheel.cont n _ _)

theorem change_full {n : ℕ} (he : Even n) :
    (∫ t in (0:ℝ)..1/4, changeJ n t) =
      (∑ x ∈ W n, (err x * err (n-x) - flatW n x * flatW n (n-x))) * (1/4) := by
  unfold changeJ
  rw [integral_sub ((AtgWheel.cont n _ _).intervalIntegrable _ _)
    ((AtgWheel.cont n _ _).intervalIntegrable _ _),quarter_diag he _ (err_odd n),
    quarter_diag he _ (flat_odd n), sum_sub_distrib,sub_mul]

end RestoreArc
end

noncomputable section
namespace RestoreArc
open Real Finset Filter MeasureTheory AtgWheel

theorem prod_change {u v x y b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hu : |u-x| ≤ b*|x|) (hv : |v-y| ≤ b*|y|) :
    |x*y-u*v| ≤ 3*b*(|x| * |y|) := by
  have hyy : |v| ≤ 2*|y| := by
    have hle := mul_le_mul_of_nonneg_right hb1 (abs_nonneg y)
    linarith [abs_add_le (v-y) y,show v-y+y=v by ring,
      (show |v| ≤ |v-y|+|y| by simpa using abs_add_le (v-y) y)]
  rw [show x*y-u*v = x*(y-v)+(x-u)*v by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_sub_comm y v,abs_sub_comm x u]
  exact (add_le_add (mul_le_mul_of_nonneg_left hv (abs_nonneg _))
    (mul_le_mul hu hyy (abs_nonneg _) (by positivity))).trans_eq (by ring)

theorem product_error {n x y : ℕ} (h : Ready n) (hx : x ∈ W n) (hy : y ∈ W n) :
    |err x * err y - flatW n x * flatW n y| ≤
      (3 * (8*R n / L n)) * (|err x| * |err y|) +
      (30*L n^2) * (early n x + early n y) := by
  have hl := h.lpos
  have hr := h.rpos
  by_cases hs : (x:ℝ) ≤ n/(L n)^4 ∨ (y:ℝ) ≤ n/(L n)^4
  · have h1 : 1 ≤ early n x + early n y := by
      rcases hs with hx'|hy'
      · rw [show early n x = 1 from ite_eq_left hx']
        exact le_add_of_nonneg_right (early_nn _ _)
      · rw [show early n y = 1 from ite_eq_left hy']
        exact le_add_of_nonneg_left (early_nn _ _)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul (err_le h hx) (err_le h hy) (abs_nonneg _) (by positivity))
      (mul_le_mul (flat_bound h hx) (flat_bound h hy) (abs_nonneg _) (by positivity))).trans ?_
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    nlinarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg (L n)),sq_nonneg (L n)]
  · refine le_trans (prod_change (by positivity : 0 ≤ 8*R n/L n)
      ((div_le_one hl).mpr h.small) (late_delta h hx (not_or.mp hs).1)
      (late_delta h hy (not_or.mp hs).2)) ?_
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (add_nonneg (early_nn _ _) (early_nn _ _)))

theorem log_saving (C : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * R n ^ k ≤ √(L n) :=
  (show Tendsto L atTop atTop from Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually (FifthAP.log_small C k)

theorem full_budget {n : ℕ} (h : Ready n) (he : Even n) (hp : PairBound n)
    (hs : (10000 * pairC)*R n ^ 7 ≤ √(L n)) (hl' : 1000 ≤ L n) :
    |∫ t in (0:ℝ)..1/4, changeJ n t| ≤ (n:ℝ)/100 := by
  have hl := h.lpos
  have hr := h.rpos
  have hn := h.posR
  have hs' : (10000 * pairC)*R n ^ 7 ≤ L n :=
    hs.trans (Real.sqrt_le_iff.mpr ⟨hl.le,by nlinarith⟩)
  rw [change_full he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 1/4)).trans ?_
  have hs1 := sum_le_sum (s := W n) (fun x hx => product_error h hx (W_sub hx))
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,reflect_sum] at hs1
  have hs2 := hs1.trans (add_le_add
    (mul_le_mul_of_nonneg_left (err_pair h hp) (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add (early_total n) (early_total n)) (by positivity)))
  refine (mul_le_mul_of_nonneg_right hs2 (by norm_num : (0:ℝ) ≤ 1/4)).trans ?_
  have a : (3 * (8*R n / L n)) * (pairC*n*R n^6) ≤ (n:ℝ)/100 := by
    field_simp
    linarith only [hs',hl]
  have b : 30*L n^2 * (n / L n ^ 4 + n / L n ^ 4) ≤ (n:ℝ)/100 := by
    field_simp
    nlinarith
  linarith only [a,b,hn]

end RestoreArc
end

noncomputable section
namespace RestoreArc
open Real Finset Filter AtgWheel ArithmeticFunction
open Conjectures.Goldbach

def primeSum (n : ℕ) (t : ℝ) := ∑ k ∈ range (n+1), (pr k:ℂ) * abelE (k*t)
def ap (q r m : ℕ) := ∑ k ∈ (range (m+1)).filter (fun k => k % q = r), pr k
def ApBound (n : ℕ) :=
  ∀ q ∈ Icc 1 (Q n), ∀ m : ℕ, 1 ≤ m → m ≤ n → ∀ r < q, Nat.Coprime r q →
    |ap q r m - (m:ℝ) / q.totient| ≤ (n:ℝ) / L n^10

theorem ap_eq {m q r : ℕ} (hr : r < q) :
    ap q r m = FifthAP.weight (FifthAP.pre m q r) := by
  unfold ap pr FifthAP.weight FifthAP.pre
  rw [Nat.floor_natCast,Nat.mod_eq_of_lt hr,sum_filter Nat.Prime]

theorem eventually_ap : ∀ᶠ n : ℕ in atTop, ApBound n := by
  obtain ⟨C,hC,hAP⟩ := GrhProgressionError LFunction_eq_zero_re
  have ht := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [eventually_ready,ht.eventually (FifthAP.log_small (9*C+3) 12)]
    with n h hs q hq m hm hmn r hr hc
  obtain ⟨hq1,hqq⟩ := mem_Icc.mp hq
  have hl := h.lpos
  have hl1 : 1 ≤ L n := by linarith [h.log]
  have hn := h.posR
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by linarith [h.big])
  have hq1' : (1:ℝ) ≤ q := by exact_mod_cast hq1
  have hq0 : (0:ℝ) < q := by linarith
  have hqle : (q:ℝ) ≤ n := (Nat.cast_le.mpr hqq).trans ((qle n).trans h.log_sq)
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hmle : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have hsn : 1 ≤ √(n:ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ n by linarith)
  have hu : |ap q r m - (m:ℝ)/q.totient| ≤ (9*C+3)*√n*L n^2 := by
    rcases eq_or_lt_of_le hm with h1|h2
    · subst m
      have hzero : ap q r 1 = 0 := by
        apply sum_eq_zero
        intro i hi
        have hle := mem_range.mp (mem_filter.mp hi).1
        have hnp : ¬i.Prime := fun hp => by have := hp.two_le; omega
        simp [pr,hnp]
      rw [hzero,Nat.cast_one,zero_sub,abs_neg,abs_of_nonneg (by positivity)]
      have ht := (div_le_one (FifthAP.phi_pos hq1)).mpr (FifthAP.phi_ge hq1)
      exact ht.trans (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith) hsn) (one_le_pow₀ hl1))
    have h1 : Real.log (2 * (q:ℝ) * m) ≤ 3 * L n := by
      have hv : 2 * (q:ℝ) * m ≤ (n:ℝ)^3 := by rw [pow_succ,sq]; gcongr
      have h' := Real.log_le_log (by positivity) hv
      rwa [Real.log_pow,Nat.cast_ofNat] at h'
    have h2' : 0 ≤ Real.log (2 * (q:ℝ) * m) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) hq1') hm1)
    have h3 : Real.log m ≤ L n^2 :=
      (Real.log_le_log hm0 hmle).trans (le_self_pow₀ hl1 (by decide))
    have hd := FifthAP.pre_diff m hm1 q r
    rw [Nat.floor_natCast] at hd
    rw [ap_eq hr]
    have h4 : 2 * √m * Real.log m ≤ 2*√n * L n^2 := by
      have := Real.log_nonneg hm1
      gcongr
    have h5 : C * √m * (Real.log (2 * (q:ℝ) * m))^2 ≤ C * √n * (3*L n)^2 := by gcongr
    refine (abs_sub_le _ _ _).trans ((add_le_add (hd.trans h4)
      ((hAP q r m hq1 hc h2).trans h5)).trans ?_)
    linarith only [show 0 ≤ √n * L n^2 by positivity]
  refine hu.trans ?_
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = ((9*C+3) * L n ^ 12) * √n := by ring
    _ ≤ √n * √n := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt hn.le

theorem phase_eq (x : ℕ) (t : ℝ) :
    Complex.exp (2*Real.pi*Complex.I*x*t) = abelE (x*t) := by
  unfold abelE
  congr 1
  push_cast
  ring

theorem remove_ends {n : ℕ} (h : Ready n) (t : ℝ) :
    ‖primeSum n t - wave n pr t‖ ≤ 6 * L n := by
  have hn := h.big
  have hsub : W n ⊆ range (n+1) := fun x hx => mem_range.mpr (by have := W_bounds hx; omega)
  have hc : ((range (n+1) \ W n).card : ℝ) ≤ 6 := by
    rw [card_sdiff_of_subset hsub,card_range,W,Nat.card_Icc]
    exact_mod_cast (show n+1-(n-3+1-3) ≤ 6 by omega)
  unfold primeSum wave
  simp_rw [phase_eq]
  unfold W at hsub
  rw [← sum_sdiff_eq_sub hsub]
  apply (norm_sum_le _ _).trans
  refine (sum_le_card_nsmul _ _ (L n) ?_).trans ?_
  · intro k hk
    rw [norm_mul,class_split_aux_norm_abelE,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (AtgWheel.nn _)]
    exact pr_le (Nat.lt_succ_iff.mp (mem_range.mp (Finset.mem_sdiff.mp hk).1))
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc h.lpos.le

theorem reduce_fraction {n : ℕ} {t : ℝ} (ht : t ∈ major n) :
    ∃ q ∈ Icc 1 (Q n), ∃ a ∈ range (q+1), a.Coprime q ∧ |t - (a:ℝ)/q| ≤ rad n := by
  obtain ⟨q,hq,a,ha,hb⟩ := ht
  obtain ⟨hq1,hqQ⟩ := mem_Icc.mp hq
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq1
  have hg := Nat.gcd_pos_of_pos_right a hq1
  let d := a.gcd q
  have hd : (0:ℝ) < d := by exact_mod_cast hg
  have hqd := Nat.div_gcd_pos_of_pos_right a hq1
  refine ⟨q/d,mem_Icc.mpr ⟨hqd,(Nat.div_le_self _ _).trans hqQ⟩,a/d,
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.lt_succ_iff.mp (mem_range.mp ha)))),
    Nat.coprime_div_gcd_div_gcd hg,?_⟩
  have had : (↑(a / d):ℝ)*d = a := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left a q)
  have hqdr : (↑(q / d):ℝ)*d = q := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right a q)
  have he : (↑(a / d):ℝ) / (↑(q / d):ℝ) = (a:ℝ)/q := by
    rw [← mul_div_mul_right _ _ hd.ne',had,hqdr]
  rw [he,show t - (a:ℝ)/q = (q*t-a)/q by field_simp,abs_div,abs_of_pos hq0]
  exact (div_le_self (abs_nonneg _) (by exact_mod_cast hq1 : 1 ≤ (q:ℝ))).trans hb

end RestoreArc
end

noncomputable section
namespace RestoreArc
open Real Finset Filter AtgWheel MeasureTheory
open Conjectures.Goldbach

def box (n : ℕ) (c : ℝ) := (Set.Icc (c - rad n) (c + rad n)).indicator
  (fun _ => ((n:ℝ)/L n)^2)
def envelope (n q a : ℕ) (t : ℝ) :=
  ((q.totient:ℝ)⁻¹)^2 * (‖abelK n (t - (a:ℝ)/q)‖^2 + box n ((a:ℝ)/q) t)
def totalEnv (n : ℕ) (t : ℝ) :=
  ∑ q ∈ Icc 1 (Q n), ∑ a ∈ range (q+1), envelope n q a t

theorem box_nonneg (n : ℕ) (c t : ℝ) : 0 ≤ box n c t := by
  unfold box
  exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
theorem env_nonneg (n q a : ℕ) (t : ℝ) : 0 ≤ envelope n q a t :=
  mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (box_nonneg _ _ _))
theorem total_nonneg (n : ℕ) (t : ℝ) : 0 ≤ totalEnv n t :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => env_nonneg _ _ _ _

theorem abel_budget {n q : ℕ} (h : Ready n) (hs : 20*L n^4 ≤ (n:ℝ))
    (hq : q ∈ Icc 1 (Q n)) {β : ℝ} (hβ : |β| ≤ rad n) :
    6 * L n + (Real.log q + (q.totient:ℝ) * ((n:ℝ) / L n^10) *
      (1 + 2*π*n*|β|)) ≤ (q.totient:ℝ)⁻¹ * ((n:ℝ) / L n) := by
  have hl := h.lpos
  have hn := h.posR
  have hq1 := (mem_Icc.mp hq).1
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq1
  have hφ := FifthAP.phi_pos hq1
  have hq2 := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (qle n)
  have hφ2 := (Nat.cast_le.mpr (Nat.totient_le q)).trans hq2
  have hlog : Real.log q ≤ L n := Real.log_le_log hq0 (hq2.trans h.log_sq)
  have hβ' : (n:ℝ) * |β| ≤ L n^2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hn).mp hβ
  have hshift : 1 + 2*π*n*|β| ≤ 9 * L n^2 := by
    have hv := mul_le_mul Real.pi_lt_four.le hβ' (mul_nonneg hn.le (abs_nonneg _)) (by norm_num)
    nlinarith only [hv,show 1 ≤ L n^2 from one_le_pow₀ (by linarith [h.log])]
  rw [inv_mul_eq_div,le_div_iff₀ hφ,le_div_iff₀ hl]
  calc
    _ ≤ (6*L n + (L n + L n ^ 2 * ((n:ℝ)/L n^10)*(9*L n^2))) * L n ^ 2 * L n := by
      have hlog0 := Real.log_natCast_nonneg q
      gcongr
    _ = 7*L n^4 + 9*(n:ℝ)/L n^3 := by field_simp; ring
    _ ≤ (n:ℝ) := by
      have hcube : 20 ≤ L n^3 := by
        have := pow_le_pow_left₀ (by norm_num) h.log 3
        norm_num at this
        linarith
      have he := div_le_div_of_nonneg_left (by positivity : 0 ≤ 9*(n:ℝ))
        (by norm_num : (0:ℝ) < 20) hcube
      linarith

theorem near_prime {n q a : ℕ} (h : Ready n) (hs : 20*L n^4 ≤ (n:ℝ))
    (hap : ApBound n) (hq : q ∈ Icc 1 (Q n)) (ha : a.Coprime q)
    {t : ℝ} (ht : |t - (a:ℝ)/q| ≤ rad n) :
    ‖wave n pr t‖ ≤ (q.totient:ℝ)⁻¹ * (‖abelK n (t - (a:ℝ)/q)‖ + (n:ℝ)/L n) := by
  let β := t - (a:ℝ)/q
  let m := (ArithmeticFunction.moebius q : ℂ) / (q.totient:ℂ) * abelK n β
  have hq1 := (mem_Icc.mp hq).1
  have hφ := FifthAP.phi_pos hq1
  have hh := MajorArcAbelApproximation n q a β ((n:ℝ)/L n^10)
    hq1 ha (by positivity) (hap q hq)
  change ‖primeSum n ((a:ℝ)/q + β) - m‖ ≤
    Real.log q + (q.totient:ℝ) * ((n:ℝ)/L n^10) * (1 + 2*π*n*|β|) at hh
  rw [show (a:ℝ)/q + β = t by unfold β; ring] at hh
  have hm : ‖m‖ ≤ (q.totient:ℝ)⁻¹ * ‖abelK n β‖ := by
    unfold m
    rw [norm_mul,norm_div,Complex.norm_intCast,Complex.norm_natCast]
    rw [← one_div]
    gcongr
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
  have hw := remove_ends h t
  rw [norm_sub_rev] at hw
  rw [mul_add]
  have hu := norm_le_norm_sub_add (wave n pr t) (primeSum n t)
  have hv := norm_le_norm_sub_add (primeSum n t) m
  change ‖wave n pr t‖ ≤ (q.totient:ℝ)⁻¹ * ‖abelK n β‖ + _
  have hβ : |β| ≤ rad n := ht
  linarith only [hh,hw,hu,hv,hm,abel_budget h hs hq hβ]

theorem prime_envelope {n : ℕ} (h : Ready n) (hs : 20*L n^4 ≤ (n:ℝ))
    (hap : ApBound n) {t : ℝ} (ht : t ∈ major n) :
    ‖wave n pr t‖^2 ≤ 2 * totalEnv n t := by
  obtain ⟨q,hq,a,ha,hc,hβ⟩ := reduce_fraction ht
  have henv : envelope n q a t ≤ totalEnv n t := by
    refine le_trans (single_le_sum (f := fun b => envelope n q b t)
      (fun _ _ => env_nonneg _ _ _ _) ha) ?_
    exact single_le_sum (f := fun k => ∑ b ∈ range (k+1), envelope n k b t)
      (fun _ _ => sum_nonneg fun _ _ => env_nonneg _ _ _ _) hq
  refine le_trans ?_ (mul_le_mul_of_nonneg_left henv (by norm_num))
  have hm : t ∈ Set.Icc ((a:ℝ)/q - rad n) ((a:ℝ)/q + rad n) := by
    rw [abs_le] at hβ
    constructor <;> linarith
  rw [envelope,box,Set.indicator_of_mem hm]
  refine (pow_le_pow_left₀ (norm_nonneg _) (near_prime h hs hap hq hc hβ) 2).trans ?_
  rw [mul_pow,mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖abelK n (t - (a:ℝ)/q)‖ - (n:ℝ)/L n)]) (sq_nonneg _)

theorem err_envelope {n : ℕ} (h : Ready n) (hs : 20*L n^4 ≤ (n:ℝ))
    (hap : ApBound n) {t : ℝ} (ht : t ∈ major n) :
    ‖wave n err t‖^2 ≤ 4 * totalEnv n t + 2 * ‖wave n model t‖^2 := by
  have he : wave n err t = wave n pr t - wave n model t := by
    unfold wave err
    simp only [Complex.ofReal_sub,sub_mul,sum_sub_distrib]
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  nlinarith only [prime_envelope h hs hap ht,sq_nonneg (‖wave n pr t‖ - ‖wave n model t‖)]

end RestoreArc
end

noncomputable section
namespace RestoreArc
open Real Finset Filter AtgWheel MeasureTheory
open Conjectures.Goldbach

theorem ind_ii {f : ℝ → ℝ} {s : Set ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (hs : MeasurableSet s) :
    IntervalIntegrable (s.indicator f) volume a b :=
  intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp hf).indicator hs)

theorem sum_ii {ι : Type} (s : Finset ι) {f : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume 0 1 := by
  simpa only [← Finset.sum_apply] using IntervalIntegrable.sum s h

theorem wave_ii (n : ℕ) (f : ℕ → ℝ) :
    IntervalIntegrable (fun t => ‖wave n f t‖^2) volume 0 1 := by
  apply Continuous.intervalIntegrable
  unfold wave
  fun_prop

theorem wave_int (n : ℕ) (f : ℕ → ℝ) :
    (∫ t in (0:ℝ)..1, ‖wave n f t‖^2) = ∑ x ∈ W n, f x ^ 2 := by
  simp_rw [AtgWheel.wave,phase_eq]
  have hp := AnalyticLargeSieve_aux.parseval (W n) (fun x => (f x:ℂ)) 0
  simp only [zero_add,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hp
  exact hp

theorem model_int (n : ℕ) :
    (∫ t in (0:ℝ)..1, ‖wave n model t‖^2) ≤ 16*n := by
  rw [wave_int]
  refine (sum_le_sum (s := W n) (g := fun _ => (16:ℝ)) (fun i _ => ?_)).trans ?_
  · exact (sq_le_sq.mpr (show |model i| ≤ |(4:ℝ)| by simpa using model_abs i)).trans (by norm_num)
  · rw [sum_const,nsmul_eq_mul]
    linarith [W_card n]

theorem kernel_ii (n : ℕ) (c : ℝ) :
    IntervalIntegrable (fun t => ‖abelK n (t-c)‖^2) volume 0 1 := by
  apply Continuous.intervalIntegrable
  unfold abelK abelE
  fun_prop

theorem kernel_int (n : ℕ) (c : ℝ) :
    (∫ t in (0:ℝ)..1, ‖abelK n (t-c)‖^2) = (n:ℝ) := by
  rw [intervalIntegral.integral_comp_sub_right (fun t => ‖abelK n t‖^2) c,
    show (1:ℝ)-c=0-c+1 by ring]
  have hp := AnalyticLargeSieve_aux.parseval (Icc 1 n) (fun _ => (1:ℂ)) (0-c)
  simp only [one_mul,norm_one,one_pow,sum_const,nsmul_eq_mul,Nat.card_Icc,
    Nat.add_sub_cancel,mul_one] at hp
  exact hp

theorem box_ii (n : ℕ) (c : ℝ) : IntervalIntegrable (box n c) volume 0 1 :=
  ind_ii (continuous_const.intervalIntegrable _ _) measurableSet_Icc

theorem box_int {n : ℕ} (h : Ready n) (c : ℝ) :
    (∫ t in (0:ℝ)..1, box n c t) ≤ 2*n := by
  have hn := h.posR
  have hl := h.lpos
  rw [intervalIntegral.integral_of_le zero_le_one]
  unfold box
  rw [setIntegral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (measureReal_mono Set.inter_subset_right measure_Icc_lt_top.ne)
    (sq_nonneg _)).trans ?_
  rw [Real.volume_real_Icc,max_eq_left (by linarith [rad_nonneg n])]
  unfold rad
  field_simp
  linarith

theorem env_ii (n q a : ℕ) : IntervalIntegrable (envelope n q a) volume 0 1 :=
  ((kernel_ii n _).add (box_ii n _)).const_mul _

theorem env_int {n : ℕ} (h : Ready n) (q a : ℕ) :
    (∫ t in (0:ℝ)..1, envelope n q a t) ≤ ((q.totient:ℝ)⁻¹)^2 * (3*n) := by
  unfold envelope
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (kernel_ii n _) (box_ii n _),kernel_int]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith [box_int h ((a:ℝ)/q)]

end RestoreArc
end

noncomputable section
namespace RestoreArc
open Real Finset Filter AtgWheel MeasureTheory
open Conjectures.Goldbach

theorem log_q {n q : ℕ} (hq : q ∈ Icc 1 (Q n)) : Real.log q ≤ 2*R n := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast (mem_Icc.mp hq).1
  have hu := Real.log_le_log hq0 ((Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (qle n))
  rw [Real.log_pow,Nat.cast_ofNat] at hu
  exact hu

theorem ratio_q {n q : ℕ} (h : Ready n) (hq : q ∈ Icc 1 (Q n)) :
    (q:ℝ)/q.totient ≤ 5*R n := by
  refine (DeepThreeQuartersFromFareyError_aux.totient_ratio_le q (mem_Icc.mp hq).1).trans ?_
  have hl : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hr := h.rpos
  have hh := div_le_div₀ (by positivity : 0 ≤ 2 * R n) (log_q hq) (by norm_num) hl
  linarith [h.loglog]

theorem num_ii (n q : ℕ) :
    IntervalIntegrable (fun t => ∑ a ∈ range (q+1), envelope n q a t) volume 0 1 :=
  sum_ii _ (fun a _ => env_ii n q a)

theorem num_int {n q : ℕ} (h : Ready n) (hq : q ∈ Icc 1 (Q n)) :
    (∫ t in (0:ℝ)..1, ∑ a ∈ range (q+1), envelope n q a t) ≤
      150*n*R n^2 * (1/(q:ℝ)) := by
  rw [intervalIntegral.integral_finsetSum (fun a _ => env_ii n q a)]
  refine (sum_le_sum (fun a _ => env_int h q a)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (mem_Icc.mp hq).1
  have hq0 : (0:ℝ) < q := by linarith
  have hφ := FifthAP.phi_pos (mem_Icc.mp hq).1
  calc
    _ ≤ 2*(q:ℝ) * (((q.totient:ℝ)⁻¹)^2 * (3*n)) := by gcongr; linarith
    _ = 6*n * ((q:ℝ)/q.totient)^2 * (1/(q:ℝ)) := by field_simp; ring
    _ ≤ 6*n * (5*R n)^2 * (1/(q:ℝ)) := by gcongr; exact ratio_q h hq
    _ = _ := by ring

theorem total_ii (n : ℕ) : IntervalIntegrable (totalEnv n) volume 0 1 :=
  sum_ii _ (fun q _ => num_ii n q)

theorem total_int {n : ℕ} (h : Ready n) :
    (∫ t in (0:ℝ)..1, totalEnv n t) ≤ 450*n*R n^3 := by
  unfold totalEnv
  rw [intervalIntegral.integral_finsetSum (fun q _ => num_ii n q)]
  refine (sum_le_sum (fun q hq => num_int h hq)).trans ?_
  rw [← mul_sum]
  have hp := SingleNMajorMainAndSieveL2Aux.harmonic_sum_le_log_add_one (Q n) h.qpos
  have hl := log_q (n := n) (mem_Icc.mpr ⟨h.qpos,le_rfl⟩)
  have ht := hp.trans (show Real.log (Q n) + 1 ≤ 3*R n by linarith [h.loglog])
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by ring)

end RestoreArc
end

noncomputable section
namespace RestoreArc
open Real Finset Filter AtgWheel MeasureTheory

theorem major_meas (n : ℕ) : MeasurableSet (major n) := by
  have h : major n = ⋃ q ∈ Icc 1 (Q n), ⋃ a ∈ range (q+1),
      {t : ℝ | |q*t - (a:ℝ)| ≤ rad n} := by
    ext t
    simp only [major,Set.mem_ofPred_eq,Set.mem_iUnion,exists_prop]
  rw [h]
  apply Finset.measurableSet_biUnion
  intro q _
  apply Finset.measurableSet_biUnion
  intro a _
  exact measurableSet_le (by fun_prop) measurable_const

theorem wave_add_delta (n : ℕ) (t : ℝ) :
    wave n (flatW n) t = wave n err t + wave n (delta n) t := by
  unfold wave delta
  simp only [Complex.ofReal_sub,sub_mul,sum_sub_distrib,add_sub_cancel]

theorem complex_change (z d u : ℂ) (hu : ‖u‖ = 1) :
    |(z*z*u).re - ((z+d)*(z+d)*u).re| ≤ 2 * ‖z‖ * ‖d‖ + ‖d‖^2 := by
  rw [← Complex.sub_re,← sub_mul,show z*z-(z+d)*(z+d) = -(2*z*d+d*d) by ring]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,hu,mul_one,norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_ofNat,sq]

theorem change_abs (n : ℕ) (t : ℝ) :
    |changeJ n t| ≤ 2*‖wave n err t‖*‖wave n (delta n) t‖+‖wave n (delta n) t‖^2 := by
  unfold changeJ J
  rw [wave_add_delta]
  apply complex_change
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

def cost (n : ℕ) (t : ℝ) := 4*totalEnv n t + 2*‖wave n model t‖^2 +
  2*L n*‖wave n (delta n) t‖^2

theorem cost_nonneg {n : ℕ} (h : Ready n) (t : ℝ) : 0 ≤ cost n t := by
  have hl := h.lpos
  have ht := total_nonneg n t
  unfold cost
  positivity

theorem young_bound {x y B : ℝ} (hB : 1 ≤ B) :
    B * (2*x*y+y^2) ≤ x^2 + 2*B^2*y^2 := by
  have hb : B ≤ B^2 := by nlinarith
  nlinarith only [sq_nonneg (x-B*y),mul_le_mul_of_nonneg_right hb (sq_nonneg y)]

theorem cost_dom {n : ℕ} (h : Ready n) (hs : 20*L n^4 ≤ (n:ℝ)) (hap : ApBound n)
    (t : ℝ) : ‖√(L n) * (major n).indicator (changeJ n) t‖ ≤ cost n t := by
  by_cases ht : t ∈ major n
  · rw [Set.indicator_of_mem ht,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    have hb : 1 ≤ √(L n) := Real.one_le_sqrt.mpr (by linarith [h.log])
    refine (mul_le_mul_of_nonneg_left (change_abs n t) (Real.sqrt_nonneg _)).trans
      ((young_bound hb).trans ?_)
    rw [Real.sq_sqrt h.lpos.le]
    exact add_le_add_left (err_envelope h hs hap ht) _
  · rw [Set.indicator_of_notMem ht,mul_zero,norm_zero]
    exact cost_nonneg h t

theorem cost_ii (n : ℕ) : IntervalIntegrable (cost n) volume 0 1 :=
  (((total_ii n).const_mul 4).add ((wave_ii n model).const_mul 2)).add
    ((wave_ii n (delta n)).const_mul _)

theorem cost_int {n : ℕ} (h : Ready n) :
    (∫ t in (0:ℝ)..1, cost n t) ≤ 4000*n*R n^3 := by
  have hl := h.lpos
  have hr := h.rpos
  unfold cost
  rw [intervalIntegral.integral_add (((total_ii n).const_mul 4).add
      ((wave_ii n model).const_mul 2)) ((wave_ii n (delta n)).const_mul _),
    intervalIntegral.integral_add ((total_ii n).const_mul 4) ((wave_ii n model).const_mul 2),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,wave_int n (delta n)]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (total_int h) (by norm_num))
    (mul_le_mul_of_nonneg_left (model_int n) (by norm_num)))
    (mul_le_mul_of_nonneg_left (delta_sq h) (by positivity))).trans ?_
  rw [show 2*L n*(1000*(n:ℝ)*R n^2/L n) = 2000*n*R n^2 by field_simp; ring]
  have ha : 1 ≤ R n ^ 3 := one_le_pow₀ h.loglog
  have hb : R n ^ 2 ≤ R n ^ 3 := pow_le_pow_right₀ h.loglog (by decide)
  nlinarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n), Nat.cast_nonneg (α := ℝ) n]

theorem major_budget {n : ℕ} (h : Ready n) (hs : 20*L n^4 ≤ (n:ℝ)) (hap : ApBound n)
    (hc : 1000000*R n ^ 3 ≤ √(L n)) :
    |∫ t in (0:ℝ)..1/4, (major n).indicator (changeJ n) t| ≤ (n:ℝ)/100 := by
  have ha : (0:ℝ) ≤ 1/4 := by norm_num
  have hb : (1:ℝ)/4 ≤ 1 := by norm_num
  have hi : IntervalIntegrable (cost n) volume 0 (1/4) := by
    refine (cost_ii n).mono_set ?_
    rw [Set.uIcc_of_le ha,Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc le_rfl hb
  have hp := Real.sqrt_pos.mpr h.lpos
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,← Real.norm_eq_abs,← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.norm_integral_le_of_norm_le ha
    (Eventually.of_forall fun t _ => cost_dom h hs hap t) hi).trans ?_
  refine (intervalIntegral.integral_mono_interval le_rfl ha hb
    (Eventually.of_forall (cost_nonneg h)) (cost_ii n)).trans ((cost_int h).trans ?_)
  rw [abs_of_pos hp]
  nlinarith only [mul_le_mul_of_nonneg_right hc h.posR.le,
    show 0 ≤ (n:ℝ)*R n^3 from mul_nonneg h.posR.le (pow_nonneg h.rpos.le 3)]

end RestoreArc
end

noncomputable section
namespace RestoreArc
open Real Finset Filter AtgWheel MeasureTheory

theorem flat_wave (n : ℕ) (t : ℝ) :
    wave n (flatW n) t = (L n:ℂ) * wave n raw t := by
  unfold wave flatW
  simp only [Complex.ofReal_mul,mul_sum,mul_assoc]

theorem flat_J (n : ℕ) (t : ℝ) :
    J n (flatW n) (flatW n) t = L n^2 * J n raw raw t := by
  unfold J
  rw [flat_wave,← Complex.re_ofReal_mul,Complex.ofReal_pow]
  congr 1
  ring

theorem start_major {n : ℕ} (h : Ready n) {t : ℝ} (ht : t ∈ Set.uIcc 0 (r₀ n)) :
    t ∈ major n := by
  have hn := h.posR
  rw [Set.uIcc_of_le (show 0 ≤ r₀ n by unfold r₀; positivity)] at ht
  refine ⟨1,mem_Icc.mpr ⟨le_rfl,h.qpos⟩,0,by simp,?_⟩
  simp only [Nat.cast_one,one_mul,Nat.cast_zero,sub_zero,abs_of_nonneg ht.1]
  refine ht.2.trans ?_
  unfold r₀ rad
  field_simp
  nlinarith [h.log]

theorem minor_split {n : ℕ} (h : Ready n) :
    (∫ t in r₀ n..(1/4:ℝ), (major n)ᶜ.indicator (changeJ n) t) =
    (∫ t in (0:ℝ)..1/4, changeJ n t) -
    (∫ t in (0:ℝ)..1/4, (major n).indicator (changeJ n) t) := by
  have hi (a b : ℝ) := ind_ii ((change_continuous n).intervalIntegrable a b) (major_meas n).compl
  have hz : (∫ t in (0:ℝ)..r₀ n, (major n)ᶜ.indicator (changeJ n) t) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans (by simp)
    exact fun t ht => Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (start_major h ht)) _
  have had := intervalIntegral.integral_add_adjacent_intervals (hi 0 (r₀ n)) (hi (r₀ n) (1/4))
  rw [hz,zero_add] at had
  rw [had,Set.indicator_compl,← intervalIntegral.integral_sub
      ((change_continuous n).intervalIntegrable _ _)
      (ind_ii ((change_continuous n).intervalIntegrable _ _) (major_meas n))] <;> rfl

open scoped Classical in
def minorJ (n : ℕ) (f : ℕ → ℝ) (t : ℝ) := if t ∈ major n then 0 else J n f f t

theorem minorJ_eq (n : ℕ) (f : ℕ → ℝ) :
    minorJ n f = (major n)ᶜ.indicator (J n f f) := by
  ext t
  by_cases ht : t ∈ major n <;> simp [minorJ,ht]

theorem minor_diff (n : ℕ) :
    (∫ t in r₀ n..(1/4:ℝ), minorJ n err t) -
      L n ^ 2 * (∫ t in r₀ n..(1/4:ℝ), minorJ n raw t) =
    (∫ t in r₀ n..(1/4:ℝ), (major n)ᶜ.indicator (changeJ n) t) := by
  rw [minorJ_eq,minorJ_eq,← intervalIntegral.integral_const_mul]
  have hi (f : ℕ → ℝ) := ind_ii ((AtgWheel.cont n f f).intervalIntegrable (r₀ n) (1/4)) (major_meas n).compl
  rw [← intervalIntegral.integral_sub (hi err) ((hi raw).const_mul _)]
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht : t ∈ major n <;> simp [ht,changeJ,flat_J]

theorem restored : ∀ᶠ n : ℕ in atTop, Even n →
    |(∫ t in r₀ n..(1/4:ℝ), minorJ n err t) -
      L n ^ 2 * (∫ t in r₀ n..(1/4:ℝ), minorJ n raw t)| ≤ (n:ℝ)/40 := by
  have ht := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have hl : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp ht
  filter_upwards [eventually_ready,pair_ready,eventually_ap,log_saving (10000*pairC) 7,
    log_saving 1000000 3,hl.eventually_ge_atTop 1000,ht.eventually (FifthAP.log_small 20 4)]
    with n h hp hap hs hc hl' hs' he
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h.pos
  have hb : 20*L n^4 ≤ (n:ℝ) := hs'.trans
    (Real.sqrt_le_iff.mpr ⟨h.posR.le,by nlinarith⟩)
  rw [minor_diff,minor_split h]
  refine (abs_sub _ _).trans ((add_le_add (full_budget h he (hp he) hs hl')
    (major_budget h hb hap hc)).trans ?_)
  linarith

end RestoreArc

open RestoreArc Filter in
theorem Conjectures.Goldbach.AtgRestoreLogs : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let l (n : ℕ) := Real.log n
  let pr (x : ℕ) := if x.Prime then l x else 0
  let model (x : ℕ) : ℝ := if Nat.Coprime x 30 then 15/4 else 0
  let err (x : ℕ) := pr x - model x
  let wave (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
    ∑ x ∈ Finset.Icc 3 (n-3), (f x:ℂ) * Complex.exp (2*Real.pi*Complex.I*x*t)
  let J (n : ℕ) (f g : ℕ → ℝ) (t : ℝ) :=
    (wave n f t * wave n g t * Complex.exp (-2*Real.pi*Complex.I*n*t)).re
  let r₀ (n : ℕ) : ℝ := 1/(6*(n:ℝ))
  let major (n : ℕ) (t : ℝ) := ∃ q ∈ Finset.Icc 1 (⌊l n ^ 2⌋₊), ∃ b ∈ Finset.range (q+1),
    |q*t - (b:ℝ)| ≤ l n ^ 2 / n
  let minor (n : ℕ) (t : ℝ) := @ite ℝ (major n t) (Classical.propDecidable _) 0 (J n err err t)
  let cutArc (n : ℕ) := ∫ t in r₀ n..(1/4:ℝ), minor n t
  let raw (x : ℕ) := err x / l x
  let flat (n : ℕ) := l n ^ 2 * ∫ t in r₀ n..(1/4:ℝ),
    @ite ℝ (major n t) (Classical.propDecidable _) 0 (J n raw raw t)
  exact Ev fun n => |cutArc n - flat n| ≤ (n:ℝ)/40) := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp restored
  refine ⟨max 40003 N,le_max_left _ _,?_⟩
  intro n hn he
  exact hN n ((le_max_right _ _).trans hn) he
end
