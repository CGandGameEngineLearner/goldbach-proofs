import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z39Batch

section PartTranspose
noncomputable section
namespace Shape
open Finset BH04
open scoped Classical

variable {E : Type} [Fintype E] {d : ℕ}

def flipTuple (E : Type) [Fintype E] (d : ℕ) :
    (Fin d → Finset E) ≃ (E → Finset (Fin d)) where
  toFun f e := univ.filter (fun i => e ∈ f i)
  invFun g i := univ.filter (fun e => i ∈ g e)
  left_inv := by intro f;ext;simp
  right_inv := by intro g;ext;simp

lemma flip_prod (f : Fin d → Finset E) (x : E → ℝ) :
    (∏ i, ∏ e ∈ f i, x e) = ∏ e, x e ^ (flipTuple E d f e).card := by
  trans ∏ i, ∏ e, if e ∈ f i then x e else 1
  · refine prod_congr rfl fun i _ => ?_
    rw [←prod_filter]
    congr 1;ext;simp
  rw [prod_comm]
  refine prod_congr rfl fun e _ => ?_
  rw [←prod_filter,prod_const]
  rfl

def massAt (q w : ℝ) (J : Finset (Fin d)) := if J = ∅ then 1 else q*w^2

lemma massAt_nn {q w : ℝ} (hq : 0 ≤ q) (J : Finset (Fin d)) : 0 ≤ massAt q w J := by
  unfold massAt;split <;> positivity
lemma massAt_sum {q w : ℝ} (hq : 0 ≤ q) (d : ℕ) :
    (∑ J : Finset (Fin d), massAt q w J) ≤ Real.exp (2^d * (q*w^2)) := by
  have hh (J : Finset (Fin d)) : massAt q w J ≤ (if J = ∅ then 1 else 0) + q*w^2 := by
    unfold massAt;split <;> linarith [mul_nonneg hq (sq_nonneg w)]
  apply (sum_le_sum (s:=univ) fun j _ => hh j).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_finset,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat]
  simp only [sum_ite_eq',mem_univ,↓reduceIte]
  rw [add_comm]
  exact Real.add_one_le_exp _

lemma product_moment {q w : E → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    (hw : ∀ e, 0 ≤ w e ∧ w e ≤ 1) (f : Fin d → Finset E) :
    (∏ i, ∏ e ∈ f i, w e) * |probE q (fun ω => ∏ i, ∏ e ∈ f i, etaE q e ω)| ≤
      ∏ e, massAt (q e) (w e) (flipTuple E d f e) := by
  let J := flipTuple E d f
  have hh (ω : E → Bool) : (∏ i, ∏ e ∈ f i, etaE q e ω) = ∏ e, etaE q e ω ^ (J e).card :=
    flip_prod f (fun e => etaE q e ω)
  simp_rw [hh]
  rw [flip_prod]
  apply (mul_le_mul_of_nonneg_left (probE_eta_pow_bound hq fun e => (J e).card)
    (prod_nonneg fun e _ => pow_nonneg (hw e).1 _)).trans
  split
  · rw [mul_zero];exact prod_nonneg fun e _ => massAt_nn (hq e).1 _
  · rename_i hn
    rw [prod_filter,←prod_mul_distrib]
    refine prod_le_prod₀ (fun e _ => mul_nonneg (pow_nonneg (hw e).1 _) (by
      split;exact (hq _).1;exact zero_le_one)) fun e _ => ?_
    change w e ^ (J e).card * (if 2 ≤ (J e).card then q e else 1) ≤ massAt (q e) (w e) (J e)
    by_cases he : J e = ∅
    · simp [he,massAt]
    have h2 : 2 ≤ (J e).card := by
      have hh := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
      have h1 : (J e).card ≠ 1 := fun h => hn ⟨e,h⟩
      omega
    rw [massAt,ite_eq_right he,ite_eq_left h2,mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (hw e).1 (hw e).2 h2) (hq e).1

lemma patterns {q w : E → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    (hc : ∑ e, q e * (w e)^2 ≤ dust) (d : ℕ) :
    (∑ f : Fin d → Finset E, ∏ e, massAt (q e) (w e) (flipTuple E d f e)) ≤
      Real.exp (2^d * dust) := by
  rw [(flipTuple E d).sum_comp (fun g => ∏ e, massAt (q e) (w e) (g e)),
    ←Fintype.prod_sum (fun e => massAt (q e) (w e))]
  apply (prod_le_prod₀ (fun e _ => sum_nonneg fun _ _ => massAt_nn (hq e).1 _)
    (fun e _ => massAt_sum (w:=w e) (hq e).1 d)).trans
  rw [←Real.exp_sum,←mul_sum,Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

end Shape
end
end PartTranspose

section PartWide
noncomputable section
namespace Shape
open Finset BH04 Quarter
open scoped Classical

def momentFee (d : ℕ) := Real.exp (2^d*dust)
lemma momentFee_one (d : ℕ) : 1 ≤ momentFee d :=
  Real.one_le_exp_iff.mpr (by have := dust_pos;positivity)
lemma momentFee_pos (d : ℕ) : 0 < momentFee d := Real.exp_pos _

namespace Batch
variable (a : Batch) {A t : ℝ}
def wide (c : Finset a.key → ℝ) (ω : a.key → Bool) :=
  ∑ J, c J * ∏ i ∈ J, etaE a.q i ω
def wideC (c : Finset a.key → ℂ) (ω : a.key → Bool) :=
  ∑ J, ((∏ i ∈ J, etaE a.q i ω:ℝ):ℂ) * c J

lemma wide_moment (c : Finset a.key → ℝ) (hA : 0 ≤ A)
    (h : ∀ J, |c J| ≤ (∏ i ∈ J, a.w i)*A) (d : ℕ) :
    probE a.q (fun ω => (a.wide c ω)^d) ≤ A^d * momentFee d := by
  have he (ω) : (a.wide c ω)^d = ∑ f : Fin d → Finset a.key,
      (∏ j, c (f j)) * ∏ j, ∏ i ∈ f j, etaE a.q i ω := by
    rw [wide,Fintype.sum_pow]
    exact sum_congr rfl fun f _ => prod_mul_distrib
  simp only [he,probE_sum,probE_const_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left (patterns a.prob a.cheap d) (pow_nonneg hA _))
  rw [mul_sum]
  refine sum_le_sum fun f _ => ?_
  apply (le_abs_self _).trans
  rw [abs_mul,abs_prod]
  apply (mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => h (f j)))
    (abs_nonneg _)).trans
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_comm _ (A^d),mul_assoc]
  exact mul_le_mul_of_nonneg_left (product_moment a.prob a.weight f) (pow_nonneg hA _)

lemma wide_markov (c : Finset a.key → ℝ) (hA : 0 ≤ A)
    (h : ∀ J, |c J| ≤ (∏ i ∈ J, a.w i)*A) {p : ℕ} (hp : 1 ≤ p) (ht : 0 < t) :
    High a.q ((A*momentFee (2*p)/t)^(2*p)) (fun ω => |a.wide c ω| ≤ t) := by
  apply high_tail a.prob
  apply even_tail a.prob ht p
  rw [mul_pow]
  exact (a.wide_moment c hA h _).trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (momentFee_one _) (by omega)) (by positivity))

lemma wideC_markov (c : Finset a.key → ℂ) (hA : 0 ≤ A)
    (h : ∀ J, ‖c J‖ ≤ (∏ i ∈ J, a.w i)*A) {p : ℕ} (hp : 1 ≤ p) (ht : 0 < t) :
    High a.q (2*(A*momentFee (2*p)/t)^(2*p)) (fun ω => ‖a.wideC c ω‖ ≤ 2*t) := by
  have hr := a.wide_markov (fun J => (c J).re) hA
    (fun J => (Complex.abs_re_le_norm _).trans (h J)) hp ht
  have hi := a.wide_markov (fun J => (c J).im) hA
    (fun J => (Complex.abs_im_le_norm _).trans (h J)) hp ht
  rw [two_mul]
  refine (hr.both hi).map ?_
  intro ω hω
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [two_mul]
  have he : (a.wideC c ω).re = a.wide (fun J => (c J).re) ω := by
    rw [wideC,Complex.re_sum,wide]
    exact sum_congr rfl fun J _ => by rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_comm]
  have he' : (a.wideC c ω).im = a.wide (fun J => (c J).im) ω := by
    rw [wideC,Complex.im_sum,wide]
    exact sum_congr rfl fun J _ => by rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,mul_comm]
  rw [he,he']
  exact add_le_add hω.1 hω.2
end Batch
end Shape
end
end PartWide

section PartMomentTest
noncomputable section
namespace Shape
open Finset PowerSeries MeasureTheory
open scoped Classical

lemma clip_scalar (M : ℕ) (x : ℝ) (P : PS) :
    clip M (scalar x * P) = val x * clip M P := by
  simpa only [mon,pow_zero,mul_one,Nat.sub_zero,scalar] using clip_mon_mul (Nat.zero_le M) (val x) P

lemma probePS_sum {E : Type} (s : Finset E) (P : E → PS) (h : ∀ i ∈ s, Covered (P i))
    (M : ℕ) {ψ : Wave} (hp : Integrable ψ) :
    probePS M (∑ i ∈ s, P i) ψ = ∑ i ∈ s, probePS M (P i) ψ := by
  have he : clip M (∑ i ∈ s, P i) = ∑ i ∈ s, clip M (P i) := by
    simp only [clip,map_sum];rw [sum_comm]
  rw [probePS,he]; exact act_sum s _ (fun i hi => ⟨_,_,(h i hi).clip M⟩) hp

namespace Batch
variable (a : Batch) {P : PS} {A S y t : ℝ} {ψ : Wave} {b : Bool}

lemma probe_random (h : Accurate A P) (ω : a.key → Bool) (M : ℕ) (hp : Integrable ψ) :
    probePS M (a.randomP ω * P) ψ =
      a.wideC (fun J => probePS M (a.partialP P J) ψ) ω := by
  rw [a.expansion ω P,probePS_sum _ _ (fun J _ =>
    (Limited.scalar thetaA _).covered.mul (a.partial_cost h J).covered) M hp,wideC]
  exact sum_congr rfl fun J _ => by rw [probePS,clip_scalar,act_val];rfl

theorem probe_high (h : Accurate A P) (M : ℕ)
    (hr : Reads b (veil S) y 0 ψ) (hs : 0 ≤ S) {p : ℕ} (hp : 1 ≤ p) (ht : 0 < t) :
    High a.q (2*(A * unitCost y S * momentFee (2*p)/t)^(2*p))
      (fun ω => ‖probePS M (a.randomP ω * P) ψ‖ ≤ 2*t) := by
  simp_rw [a.probe_random h _ M hr.int]
  exact a.wideC_markov _ (mul_nonneg h.nn (unitCost_pos ..).le) (fun J =>
    ((a.partial_cost h J).bound hr hs M).trans_eq (mul_assoc ..)) hp ht
end Batch
end Shape
end
end PartMomentTest

section PartScreen
noncomputable section
namespace Shape
open Quarter Finset
open scoped Classical

def screenY (m : ℕ) := Real.log ((m:ℝ)+1/2)
def screenS (m : ℕ) := screenY m + 2
def screen (b : Bool) (m : ℕ) :=
  sampleFreq b 0 (screenY m) (veil (screenS m)) (screenY m)
def thetaB := thetaA + feeExp + chip
def scaleB := 3*(3*firstCost)
def riskSum := ∑' i, summand i
def safety := 100*(riskSum+1)
def margin (m : ℕ) := Real.exp (chip*Real.log m)
def stake (p m : ℕ) :=
  scaleB * unitCost (screenY m) (screenS m) * momentFee (2*p) * (safety * margin m)
def finalCost (p : ℕ) := 2*scaleB * Real.exp 4 * momentFee (2*p) * safety

lemma thetaB_pos : 0 < thetaB := add_pos (add_pos thetaA_pos fee_pos) chip_pos
lemma thetaB_lt : thetaB < 1/4 := by norm_num [thetaB,thetaA,chip,feeExp,dust]
lemma scaleB_pos : 0 < scaleB := by have := firstCost_pos;unfold scaleB;positivity
lemma riskSum_pos : 0 < riskSum :=
  summand_sum.tsum_pos (fun i => (summand_pos i).le) 0 (summand_pos 0)
lemma safety_one : 1 ≤ safety := by unfold safety;linarith [riskSum_pos]
lemma safety_pos : 0 < safety := zero_lt_one.trans_le safety_one
lemma margin_pos (m : ℕ) : 0 < margin m := Real.exp_pos _
lemma stake_pos (p m : ℕ) : 0 < stake p m :=
  mul_pos (mul_pos (mul_pos scaleB_pos (unitCost_pos ..)) (momentFee_pos _))
    (mul_pos safety_pos (margin_pos _))
lemma finalCost_pos (p : ℕ) : 0 < finalCost p := by
  have := scaleB_pos;have := safety_pos;have := momentFee_pos (2*p)
  unfold finalCost;positivity

variable {m n p : ℕ}
lemma screenY_nonneg (hm : 1 ≤ m) : 0 ≤ screenY m :=
  Real.log_nonneg (by have : (1:ℝ) ≤ m := by exact_mod_cast hm
                      linarith)
lemma screenS_nonneg (hm : 1 ≤ m) : 0 ≤ screenS m := by
  unfold screenS;linarith [screenY_nonneg hm]
lemma screen_reads (b : Bool) (hm : 1 ≤ m) :
    Reads b (veil (screenS m)) (screenY m) 0 (screen b m) :=
  sample_reads _ (veil_pos _) (veil_one (screenS_nonneg hm)) (by linarith)
lemma screenY_le (hm : 1 ≤ m) : screenY m ≤ Real.log m + 1 := by
  have hu : (1:ℝ) ≤ m := by exact_mod_cast hm
  rw [screenY,Real.log_le_iff_le_exp (by positivity),Real.exp_add,Real.exp_log (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Nat.cast_nonneg (α:=ℝ) m)]
lemma unit_screen (hm : 1 ≤ m) :
    unitCost (screenY m) (screenS m) * margin m ≤ Real.exp 4 * (m:ℝ)^thetaB := by
  rw [unitCost,margin,←Real.exp_add,Real.rpow_def_of_pos (by positivity),
    ←Real.exp_add,Real.exp_le_exp,thetaB,screenS]
  have hh := mul_le_mul_of_nonneg_left (screenY_le hm) (add_nonneg thetaA_pos.le fee_pos.le)
  linarith [fee_le,thetaA_pos,show thetaA ≤ 1 by norm_num [thetaA,chip]]

lemma stake_upper (p : ℕ) (hm : 1 ≤ m) : 2 * stake p m ≤ finalCost p * (m:ℝ)^thetaB := by
  have hp := scaleB_pos;have hq := safety_pos;have hr := momentFee_pos (2*p)
  have he := mul_le_mul_of_nonneg_left (unit_screen hm)
    (show 0 ≤ 2*scaleB*momentFee (2*p)*safety by positivity)
  unfold stake finalCost;linarith only [he]

lemma p_exists : ∃ p : ℕ, 1 ≤ p ∧ 1 ≤ (p:ℝ)*chip := by
  obtain ⟨p,hp⟩ := exists_nat_gt (1/chip)
  exact ⟨p,by exact_mod_cast (show (0:ℝ)<p from lt_trans (one_div_pos.mpr chip_pos) hp),
    ((div_lt_iff₀ chip_pos).mp hp).le⟩

lemma margin_lb (hp : 1 ≤ (p:ℝ)*chip) (hm : 1 ≤ m) :
    (m:ℝ)^2 ≤ margin m ^ (2*p) := by
  rw [margin,←Real.exp_nat_mul]
  have hu : (0:ℝ) < m := by positivity
  conv_lhs => rw [←Real.exp_log hu,←Real.exp_nat_mul]
  rw [Real.exp_le_exp,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_right hp (Real.log_natCast_nonneg m)]

lemma stake_tail (hp : 1 ≤ p) (hc : 1 ≤ (p:ℝ)*chip) (n : ℕ) :
    2*(scaleB * unitCost (screenY (n+1)) (screenS (n+1)) * momentFee (2*p) /
      stake p (n+1))^(2*p) ≤ 2/safety * summand n := by
  have ha := scaleB_pos;have hb := unitCost_pos (screenY (n+1)) (screenS (n+1))
  have hd := momentFee_pos (2*p)
  have he {A B : ℝ} (hA : 0 < A) : A/(A*B)=1/B := by
    simpa only [mul_one] using (mul_div_mul_left 1 B hA.ne')
  have hs := safety_pos
  have hm := margin_pos (n+1)
  rw [stake,he (by positivity),div_pow,one_pow,mul_pow,summand,
    ←mul_div_assoc,div_mul_div_comm,mul_one]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  have h1 := margin_lb hc (Nat.succ_pos n)
  rw [Nat.cast_succ] at h1
  exact mul_le_mul (le_self_pow₀ safety_one (by omega)) h1 (sq_nonneg _) (by positivity)
end Shape
end
end PartScreen
