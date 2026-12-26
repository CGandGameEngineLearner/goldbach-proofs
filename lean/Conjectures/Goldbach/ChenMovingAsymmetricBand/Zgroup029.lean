import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup028
import Mathlib
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup003
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup027

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SwDepth
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Sw
open ChenMoving.AP

def pivot (D : ℕ) := ⌈(D:ℝ)^(2/3:ℝ)⌉₊

theorem exp_log {D : ℕ} (hd : 2≤D) {s : ℝ} (hs : 0<s) :
    let a := ⌈(D:ℝ)^s⌉₊
    s*Real.log D ≤ Real.log a ∧ Real.log a ≤ s*Real.log D + Real.log 2 := by
  intro a
  have h₀ : 0<(D:ℝ) := by positivity
  have h₁ : 1≤(D:ℝ)^s := Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) hs.le
  have h₂ : (D:ℝ)^s≤a := Nat.le_ceil _
  have h₃ : (a:ℝ)≤(D:ℝ)^s*2 :=
    (Nat.ceil_lt_add_one (by positivity : 0≤(D:ℝ)^s)).le.trans (by linarith only [h₁])
  have he := Real.log_le_log (Real.rpow_pos_of_pos h₀ _) h₂
  have he' := Real.log_le_log ((Real.rpow_pos_of_pos h₀ _).trans_le h₂) h₃
  rw [Real.log_mul (by positivity) (by norm_num)] at he'
  rw [Real.log_rpow h₀] at he he'
  exact ⟨he,he'⟩

theorem tag_log {D p : ℕ} (hd : 2≤D) (hp : p∈tags D) :
    (p≤D ∧ 0<D/p) ∧ Real.log p ≤ 692/1000 * Real.log D ∧
      Real.log D - Real.log p - Real.log 2 ≤ Real.log (D/p:ℕ) := by
  have hp' := (tag hp).1.pos
  have h₁ : (p:ℝ)<(D:ℝ)^(692/1000:ℝ) := Nat.lt_ceil.mp (tag hp).2.2
  have h₂ := Real.log_le_log (by positivity) h₁.le
  rw [Real.log_rpow (by positivity)] at h₂
  have h₃ : p≤D := Nat.cast_le.mp (h₁.le.trans
    ((Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega : 1≤D))
    (by norm_num : (692:ℝ)/1000≤1)).trans_eq (Real.rpow_one _)))
  have ht := Nat.div_pos h₃ hp'
  have h₄ : D ≤ p*((D/p)*2) := (Nat.lt_mul_div_succ D hp').le.trans
    (Nat.mul_le_mul_left p (by omega))
  have h₅ := Real.log_le_log (by positivity) (Nat.cast_le.mpr h₄ : (D:ℝ)≤_)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by norm_num)] at h₅
  exact ⟨⟨h₃,ht⟩,h₂,by linarith only [h₅]⟩

theorem tag_depth {D p : ℕ} (hd : 2≤D) (hl : 1000000 ≤ Real.log D) (hp : p∈tags D) :
    307/1000 * Real.log D ≤ Real.log (D/p:ℕ) ∧
      (1/2-1/100000)*Real.log (D^2:ℕ) - Real.log p ≤ Real.log (D/p:ℕ) := by
  obtain ⟨_,h₁,h₂⟩ := tag_log hd hp
  rw [Nat.cast_pow,Real.log_pow]
  norm_num
  constructor <;> linarith only [h₁,h₂,hl,Real.log_two_lt_d9]

theorem parameters {D z : ℕ} (hz : 2≤z) (hd : 2≤D) (hl : 1000000 ≤ Real.log D)
    (hc : 3*Real.log (z+1:ℕ) ≤ Real.log D / 100) : Params D z := by
  constructor
  · exact hz
  · apply Nat.cast_le (α:=ℝ) |>.mp
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Nat.cast_pow,Real.log_pow]
    norm_num at hc ⊢
    linarith only [hc,hl]
  · intro p hp
    have ht := (tag_log hd hp).1.2
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Nat.cast_pow,Real.log_pow]
    norm_num at hc ⊢
    linarith only [hc,hl,(tag_depth hd hl hp).1]
end ChenMoving.Sw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SwCore
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Sw
open ChenMoving.AP

open Taske724d7d203de1af512de02c5_chen_A2_upper_aux

def early (D : ℕ) := (tags D).filter (· < pivot D)
def late (D : ℕ) := (tags D).filter (fun p => ¬p<pivot D)
def ticket (D z p : ℕ) := (row (D/p)).mean true z / ((p:ℝ)-1)

theorem early_box (D : ℕ) :
    early D ⊆ (Icc (A2B.z (D^2)) (A2B.root (D^2))).filter Nat.Prime := by
  intro p hp
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  obtain ⟨hr,ha,_⟩ := tag hp
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨?_,?_⟩,hr⟩
  · change ⌈((D^2:ℕ):ℝ)^(1/8:ℝ)⌉₊≤p
    rw [Nat.cast_pow,←Real.rpow_natCast_mul (by positivity)]
    norm_num
    exact Nat.ceil_le.mp ha
  · change p≤⌊((D^2:ℕ):ℝ)^(1/3:ℝ)⌋₊
    rw [Nat.cast_pow,←Real.rpow_natCast_mul (by positivity)]
    norm_num
    exact Nat.le_floor (Nat.lt_ceil.mp he).le

theorem log_six : Real.log 6 ≤ 17918/10000 := by
  rw [show (6:ℝ)=2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  linarith only [Real.log_two_lt_d9,Real.log_three_lt_d9]

theorem early_sum : ∀ᶠ D : ℕ in atTop, ∀ z : ℕ, Params D z → Sharp z →
    1000000 ≤ Real.log D → ∑ p∈early D,ticket D z p ≤ 1794/1000 * unitCost D z := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (ChenIntegral.forced_band_sum
    (by norm_num : (0:ℝ)<1/100000))
  filter_upwards [eventually_ge_atTop K] with D hD z h hs hl
  let f := fun p => (row (D/p)).mean true z
  let A := amplitude * Real.log (z+1:ℕ)
  have ha : 0≤A := mul_nonneg amplitude_pos.le (Real.log_natCast_nonneg _)
  have hm (p) (hp : p∈early D) : f p * Real.log (D/p:ℕ) ≤ 1001/1000 * A := by
    have ht := h.forced _ (mem_filter.mp hp).1
    have hd := row_two h.pos ht
    have hx := hs.regular _ ht
    rw [unitCost,←mul_div_assoc] at hx
    exact (le_div_iff₀ (Real.log_pos (by exact_mod_cast (show 1<D/p by omega)))).mp hx
  have hh := hK (D^2) (hD.trans (Nat.le_self_pow (by decide : 2≠0) _)) (early D)
    (fun p => D/p) f (1001/1000 * A) (1/100000) (early_box D)
    (by positivity) (by norm_num) (by norm_num)
    (fun p hp => (tag_depth h.two hl (mem_filter.mp hp).1).2) hm
  have hl' : 0<Real.log D := by linarith only [hl]
  rw [Nat.cast_pow,Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  change (∑ p ∈ early D,f p/((p:ℝ)-1)) ≤ 1794/1000 * (A/Real.log D)
  rw [←mul_div_assoc,le_div_iff₀ hl']
  linarith only [hh,ha,mul_le_mul_of_nonneg_left log_six ha]
end ChenMoving.Sw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TwMix
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

def mix (D z d : ℕ) : ℝ := coefficients (base D) false z d -
  ∑ p∈early D, 1/2 * marked D z p d

theorem mix_bounded {D z : ℕ} (h : Params D z) : bounded z D (mix D z) 2 := by
  refine ⟨by norm_num,fun d hd => ?_⟩
  obtain ⟨hl,hs⟩ := (coeff_bounded (base D) false z (le_refl 1)).2 d hd
  unfold mix
  by_cases he : ∃ p∈early D, marked D z p d≠0
  · obtain ⟨p,hp,hm⟩ := he
    have HH := tag_bounded h (mem_filter.mp hp).1 d
    rw [sum_eq_single_of_mem p hp (fun q hq hne => by
      have he : marked D z q d=0 := by
        by_contra hc
        exact hne (tag_inj (mem_filter.mp hp).1 (mem_filter.mp hq).1 hm hc).symm
      rw [he,mul_zero])]
    refine ⟨(abs_sub ..).trans ?_,fun _ => HH.2 hm⟩
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    linarith only [hl,HH.1]
  · push Not at he
    rw [sum_eq_zero (fun p hp => by rw [he p hp,mul_zero]),sub_zero]
    exact ⟨hl.trans (by norm_num),hs⟩

theorem mix_shift (D z n : ℕ) :
    realShift D (mix D z) n = (base D).shift false z n -
      ∑ p ∈ early D, 1/2 * realShift D (marked D z p) n := by
  unfold realShift mix
  rw [sum_sub_distrib,sum_comm]
  simp_rw [mul_sum]
  rfl

theorem mix_mean {D z : ℕ} (h : Params D z) :
    realMean D (mix D z) = (base D).mean false z -
      1/2 * ∑ p ∈ early D, ((row (D/p)).mean true z / ((p:ℝ)-1)) := by
  unfold realMean mix
  simp_rw [sub_mul,sum_mul,mul_assoc]
  rw [sum_sub_distrib,sum_comm,mul_sum]
  refine congrArg₂ (·-·) (coeff_mean (base D) false h.pos) (sum_congr rfl ?_)
  intro p hp
  rw [←mul_sum]
  exact congrArg (1/2 * ·) (tag_mean h (mem_filter.mp hp).1)

def score (D z n : ℕ) : ℝ := if ((base D).modulus z).Coprime (n+2)
    then max (1 - 1/2 * (((early D).filter (·∣n+2)).card:ℝ)) 0 else 0

theorem score_nonneg (D z n) : 0 ≤ score D z n := by unfold score;split;exact le_max_right ..;exact le_rfl

theorem score_le (D z n) : score D z n ≤ ind (((base D).modulus z).Coprime (n+2)) := by
  unfold score ind
  split_ifs
  · exact max_le (sub_le_self _ (by positivity)) zero_le_one
  · exact le_rfl

theorem score_cap (D z n) : score D z n ≤ 1 := by
  apply (score_le ..).trans
  unfold ind
  split <;> norm_num

theorem score_bounds {D z : ℕ} (h : Params D z) (n : ℕ) :
    0 ≤ score D z n ∧ realShift D (mix D z) n ≤ score D z n ∧
      score D z n ≤ realShift D (coefficients (base D) true z) n := by
  obtain ⟨hl,hu⟩ := (base D).shift_bounds h.pos h.two h.size n
  refine ⟨score_nonneg ..,?_,(score_le ..).trans hu⟩
  rw [mix_shift]
  by_cases hc : ((base D).modulus z).Coprime (n+2)
  · have ha := hl.trans (ite_eq_left hc).le
    have hx : 1/2 * (((early D).filter (·∣n+2)).card:ℝ) ≤
        ∑ p ∈ early D, 1/2 * realShift D (marked D z p) n := by
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [←sum_boole (s:=early D) (p:=fun p => p∣n+2)]
      apply sum_le_sum
      intro p hp
      split
      · exact (tag_bound h (mem_filter.mp hp).1 n).2 hc (by assumption)
      · exact (tag_bound h (mem_filter.mp hp).1 n).1
    rw [score,ite_eq_left hc]
    exact (sub_le_sub ha hx).trans (le_max_left _ _)
  have h₀ : 0 ≤ ∑ p ∈ early D, 1/2 * realShift D (marked D z p) n :=
    sum_nonneg (fun p hp => mul_nonneg (by norm_num) (tag_bound h (mem_filter.mp hp).1 n).1)
  exact ((sub_le_self _ h₀).trans (hl.trans (ite_eq_right hc).le)).trans (score_nonneg ..)

end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.APReciprocal
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.AP

theorem product_log {a b : ℕ} (ha : 3≤a) :
    ∑ p∈(bandModulus a b).primeFactors, 1/((p:ℝ)-1) ≤ -Real.log (localProduct (bandModulus a b)) := by
  have h (p : ℕ) (hp : p∈(bandModulus a b).primeFactors) : 0<1-1/((p:ℝ)-1) := by
    rw [band_factors] at hp
    have hh : (3:ℝ)≤p := Nat.cast_le.mpr (ha.trans (mem_Icc.mp (mem_filter.mp hp).1).1)
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  rw [localProduct,Real.log_prod (fun p hp => (h p hp).ne'),←sum_neg_distrib]
  apply sum_le_sum
  intro p hp
  linarith only [Real.log_le_sub_one_of_pos (h p hp)]

def product_ok (z : ℕ) := ∀ a : ℕ, z+1≤a → ∀ b : ℕ,a≤b →
  Real.log a / (1+1/1000) ≤ localProduct (bandModulus a b) * Real.log b

theorem product_ok_eventually : ∀ᶠ z : ℕ in atTop,product_ok z := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (band_log_ratio (by norm_num : (0:ℝ)<1/1000))
  filter_upwards [eventually_ge_atTop K] with z hz a ha b hb
  exact (hK a (by omega) b hb).1

theorem reciprocal {z D : ℕ} (hz : 2≤z) (ha : (z+1)^3≤D) (hr : product_ok z) :
    ∑ p∈marks D z, 1/((p:ℝ)-1) ≤ (112/100:ℝ) := by
  let a := (row D).stop
  have h₁ : z+1≤a := row_min ha
  have h₂ : 3≤a := by omega
  have hd := row_two hz ha
  have hp : (0:ℝ)<D := by positivity
  have hl := Real.log_pos (show (1:ℝ)<D by exact_mod_cast (show 1<D by omega))
  have ha' : a≤D := row_size D (by omega)
  have hb : (D:ℝ)^(1/3:ℝ)≤a := Nat.le_ceil _
  have hm := Real.log_le_log (Real.rpow_pos_of_pos hp _) hb
  rw [Real.log_rpow hp] at hm
  have hh : 1/(3*(1+1/1000)) ≤ localProduct (bandModulus a D) := by
    apply le_of_mul_le_mul_right _ hl
    have hj := hr a h₁ D ha'
    norm_num at hj ⊢
    linarith only [hm,hj]
  have hg := Real.log_le_log (by norm_num) hh
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,
    Real.log_mul (by norm_num) (by norm_num)] at hg
  apply le_trans _ ((product_log (b:=D) h₂).trans (show -Real.log (localProduct (bandModulus a D)) ≤ 112/100 by
    linarith only [hg,Real.log_three_lt_d9,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1+1/1000)]))
  apply sum_le_sum_of_subset_of_nonneg
  · rw [band_factors]
    exact filter_subset .. 
  · intro p hpp _
    exact div_nonneg zero_le_one (sub_nonneg.mpr (Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hpp).pos))

end ChenMoving.AP
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SwLate
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Sw
open ChenMoving.AP

theorem late_reciprocal {D z : ℕ} (h : Params D z) (hl : 1000000≤Real.log D)
    (hr : product_ok z) :
    ∑ p∈late D, 1/((p:ℝ)-1) ≤ 4/100 := by
  have hd := h.two
  have hz := h.pos
  have hs := h.floor
  have ht : 1≤(D:ℝ) := Nat.one_le_cast.mpr (by omega)
  have ha : z+1≤pivot D := hs.trans (Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le ht
    (by norm_num : (1:ℝ)/4≤2/3)))
  have hb : pivot D≤cap D := Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le ht
    (by norm_num : (2:ℝ)/3≤692/1000))
  have hm : (2:ℝ)/3 * Real.log D ≤ Real.log (pivot D) :=
    (exp_log hd (by norm_num : (0:ℝ)<2/3)).1
  have hn : Real.log (cap D) ≤ (692:ℝ)/1000 * Real.log D + Real.log 2 :=
    (exp_log hd (by norm_num : (0:ℝ)<692/1000)).2
  have hh : 1/(1+4/100) ≤ localProduct (bandModulus (pivot D) (cap D)) := by
    apply le_of_mul_le_mul_right _ (Real.log_pos (show (1:ℝ)<cap D by exact_mod_cast (show 1<cap D by omega)))
    have hj := hr _ ha _ hb
    norm_num at hj ⊢
    linarith only [hm,hn,hj,hl,Real.log_two_lt_d9]
  have hg := Real.log_le_log (by norm_num) hh
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at hg
  apply le_trans _ ((product_log (b:=cap D) (by omega : 3≤pivot D)).trans
    (show -Real.log (localProduct (bandModulus (pivot D) (cap D))) ≤ 4/100 by
      linarith only [hg,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1+4/100)]))
  apply sum_le_sum_of_subset_of_nonneg
  · rw [band_factors]
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    obtain ⟨hpr,_,hc⟩ := tag hp
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),hpr⟩
  · intro p hpp _
    exact div_nonneg zero_le_one (sub_nonneg.mpr (Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hpp).pos))

theorem late_sum {D z : ℕ} (h : Params D z) (hs : Sharp z) (hl : 1000000≤Real.log D)
    (hr : product_ok z) : ∑ p∈late D,ticket D z p ≤ 131/1000 * unitCost D z := by
  have hu := unitCost_pos h.pos h.cube
  have hc (p) (hp : p∈late D) :
      ticket D z p ≤ (1001/307 * unitCost D z) * (1/((p:ℝ)-1)) := by
    have hp := (mem_filter.mp hp).1
    have he := (tag_depth h.two hl hp).1
    have hd := h.forced p hp
    have h₁ := hs.regular _ hd
    have h₂ : 0<Real.log (D/p:ℕ) := by linarith only [hl,he]
    have h₃ : 0<Real.log D := by linarith only [hl]
    have h₄ : 0<(p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (tag hp).1.one_lt)
    rw [ticket,mul_one_div]
    apply div_le_div_of_nonneg_right _ h₄.le
    apply h₁.trans
    rw [unitCost,unitCost,←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ h₂ h₃]
    have hpos := mul_nonneg amplitude_pos.le (Real.log_natCast_nonneg (z+1))
    linarith only [mul_le_mul_of_nonneg_left he hpos]
  have ha := sum_le_sum hc
  rw [←mul_sum] at ha
  apply ha.trans
  exact (mul_le_mul_of_nonneg_left (late_reciprocal h hl hr) (by positivity)).trans
    (by linarith only [hu])
end ChenMoving.Sw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.APMargin
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.AP

theorem mark_main {z D p : ℕ} (hz : 2≤z) (ha : (z+1)^3≤D)
    (hb : band_ok z) (hp : p∈marks D z) :
    price D p * ((row (D/p)).mean true z / ((p:ℝ)-1)) ≤
      (5/9 * (102/100) * unitCost D z) * (1/((p:ℝ)-1)) := by
  have he := (mark_spec hp).2.2.2
  have hd := row_two hz he
  have hx := row_two hz ha
  have hp' : 0<(p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (mark_spec hp).1.one_lt)
  have hl := Real.log_pos (show (1:ℝ)<(D/p:ℕ) by exact_mod_cast (show 1<D/p by omega))
  have hL := Real.log_pos (show (1:ℝ)<D by exact_mod_cast (show 1<D by omega))
  apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (hb _ he).2 hp'.le) (price_bounds hz ha hp).1)
  unfold price unitCost
  apply le_of_eq
  field_simp

theorem blend_margin {z D : ℕ} (hz : 2≤z) (ha : (z+1)^3≤D) (hb : band_ok z)
    (hr : product_ok z) :
    unitCost D z/50 ≤ realMean D (blend D z) - (102/100 * unitCost D z)/128 := by
  have hp := unitCost_pos hz ha
  have hsum := sum_le_sum (s:=marks D z) (fun p hm => mark_main hz ha hb hm)
  rw [←mul_sum] at hsum
  have hh := hsum.trans (mul_le_mul_of_nonneg_left (reciprocal hz ha hr) (by positivity))
  rw [blend_mean hz ha]
  linarith only [hh,(hb _ ha).1,hp]

open ArithmeticFunction FareyBrun
def sift (z D y H T : ℕ) :=
  ((interval y H).filter (clean z (omitted T))).filter (passes D z)

def expense (z Q y H : ℕ) :=
  (3+2*(blockCount z:ℝ)) * unrollError 2 (bank z) Q y H

theorem sieve {z D Q T : ℕ} (hz : 2≤z) (ha : (z+1)^3≤D) (hb : band_ok z)
    (hr : product_ok z) (hq : bank z*D≤Q) (hT : T % 6=4) (y H : ℕ) :
    H * (unitCost D z/50) * volume z (omitted T) - expense z Q y H ≤
      ∑ n ∈ sift z D y H T, vonMangoldt n := by
  have hp := unitCost_pos hz ha
  have h₁ := blend_margin hz ha hb hr
  have hl : 0≤realMean D (blend D z) := by linarith only [h₁,hp]
  have hu : realMean D (coefficients (row D) true z) ≤ 102/100 * unitCost D z := by
    rw [show realMean D (coefficients (row D) true z) = (row D).mean true z from coeff_mean _ _ hz]
    exact (hb D ha).2
  have hv := vector_lower hz (omitted_ok hT z) (blend_bounded hz ha)
    (coeff_bounded (row D) true z (by norm_num)) hq y H (fun n => ind (passes D z n))
    (fun n _ => test_bounds hz ha n) hl (by positivity) hu
  refine le_trans ?_ (hv.trans_eq ?_)
  · exact sub_le_sub (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg H))
      (model hz (omitted_ok hT z)).1) le_rfl
  
  simp only [sift,sum_filter,ind,mul_ite,mul_one,mul_zero]

end ChenMoving.AP
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SwMargin
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Sw
open ChenMoving.AP

open ArithmeticFunction

def margin (D z : ℕ) : Prop :=
  12/100 * unitCost D z ≤ realMean D (recipe D z) - (135/100 * unitCost D z)/128

theorem margins : ∀ᶠ D : ℕ in atTop, ∀ z : ℕ, Params D z → Sharp z →
    1000000 ≤ Real.log D → product_ok z → margin D z := by
  filter_upwards [early_sum] with D he z h hs hl hr
  have hh := add_le_add (he z h hs hl) (late_sum h hs hl hr)
  have hsum : ∑ p∈early D,ticket D z p + ∑ p∈late D,ticket D z p =
      ∑ p∈tags D,ticket D z p := sum_filter_add_sum_filter_not _ _ _
  rw [hsum] at hh
  unfold margin
  rw [recipe_mean h]
  unfold ticket at hh
  linarith only [hh,hs.lower _ h,unitCost_pos h.pos h.cube]

def candidates (z y H T : ℕ) := (interval y H).filter (clean z (omitted T))

theorem lower {D z Q T : ℕ} (h : Params D z) (hs : Sharp z) (hm : margin D z)
    (hq : bank z*D≤Q) (hT : T % 6=4) (y H : ℕ) :
    H * (12/100 * unitCost D z) * volume z (omitted T) - expense z Q y H ≤
      ∑ n ∈ candidates z y H T, vonMangoldt n * fee D z n := by
  have hp := unitCost_pos h.pos h.cube
  unfold margin at hm
  have hl : 0≤realMean D (recipe D z) := by linarith only [hm,hp]
  have hu : realMean D (coefficients (base D) true z) ≤ 135/100 * unitCost D z := by
    rw [show realMean D (coefficients (base D) true z) = (base D).mean true z from coeff_mean _ _ h.pos]
    exact hs.upper _ h
  have hv := vector_lower h.pos (omitted_ok hT z) (recipe_bounded h)
    (coeff_bounded (base D) true z (by norm_num)) hq y H (fee D z)
    (fun n _ => fee_bounds h n) hl (by positivity) hu
  exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg H))
    (model h.pos (omitted_ok hT z)).1) le_rfl) hv
end ChenMoving.Sw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TwLower
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

open ArithmeticFunction

def slack (D z : ℕ) : Prop :=
  1904/10000 * unitCost D z ≤ realMean D (mix D z) - (135/100 * unitCost D z)/128

theorem slack_eventually : ∀ᶠ D : ℕ in atTop, ∀ z : ℕ, Params D z → Sharp z →
    1000000 ≤ Real.log D → slack D z := by
  filter_upwards [early_sum] with D he z h hs hl
  have hh := he z h hs hl
  unfold slack
  rw [mix_mean h]
  unfold ticket at hh
  linarith only [hh,hs.lower _ h,unitCost_pos h.pos h.cube]

theorem lower_sieve {D z Q T : ℕ} (h : Params D z) (hs : Sharp z) (hm : slack D z)
    (hq : bank z*D≤Q) (hT : T % 6=4) (y H : ℕ) :
    H * (1904/10000 * unitCost D z) * volume z (omitted T) - expense z Q y H ≤
      ∑ n ∈ Sw.candidates z y H T, vonMangoldt n * score D z n := by
  have hp := unitCost_pos h.pos h.cube
  unfold slack at hm
  have hl : 0≤realMean D (mix D z) := by linarith only [hm,hp]
  have hu : realMean D (coefficients (base D) true z) ≤ 135/100 * unitCost D z := by
    rw [show realMean D (coefficients (base D) true z) = (base D).mean true z from coeff_mean _ _ h.pos]
    exact hs.upper _ h
  have hv := vector_lower h.pos (omitted_ok hT z) (mix_bounded h)
    (coeff_bounded (base D) true z (by norm_num)) hq y H (score D z)
    (fun n _ => score_bounds h n) hl (by positivity) hu
  exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg H))
    (model h.pos (omitted_ok hT z)).1) le_rfl) hv

end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SwSimplex
section
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace ChenMoving.Sw

theorem integral_slice (k : ℕ) (a R M : ℝ) (hR : 0≤R) :
    (∫ t in Set.Icc a (a+R), M*(a+R-t)^k/(k.factorial:ℝ)) =
      M * R^(k+1) / ((k+1).factorial:ℝ) := by
  rw [integral_div,integral_const_mul,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (by linarith : a≤a+R),
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^k),
    sub_self,add_sub_cancel_left,integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem simplex_cap {k : ℕ} (a : Fin k → ℝ) {R M : ℝ} (hR : 0≤R) (hM : 0≤M)
    (f : (Fin k → ℝ) → ℝ)
    (h : ∀ x, f x ≠ 0 → (∀ i, a i ≤ x i) ∧
      (∑ i, (x i - a i)) ≤ R ∧ f x ≤ M) :
    (∫ x, f x) ≤ M * R^k / (k.factorial:ℝ) := by
  induction k generalizing R with
  | zero =>
    have hv : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
      have he : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => (Set.univ : Set ℝ)) := by ext; simp
      rw [he,volume_pi,Measure.pi_pi]
      simp
    let x : Fin 0 → ℝ := fun _ => 0
    have he : f = fun _ => f x := funext (fun y => congrArg f (Subsingleton.elim y x))
    have hx : f x ≤ M := by
      by_cases he : f x=0
      · exact he.le.trans hM
      exact (h x he).2.2
    conv_lhs => rw [he,integral_const]
    simpa [measureReal_def,hv] using hx
  | succ k ih =>
    let F := fun p : ℝ × (Fin k → ℝ) => f (Fin.cons p.1 p.2)
    have hi : (∫ x, f x) = ∫ p, F p ∂(volume.prod volume) := by
      rw [←(volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).symm.integral_comp']
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero,
        Equiv.coe_fn_mk,Fin.zero_succAbove,F]
      rfl
    rw [hi]
    by_cases hint : Integrable F (volume.prod volume)
    · rw [integral_prod F hint]
      have spec (t : ℝ) (x : Fin k → ℝ) (hh : F (t,x)≠0) :
          (∀ i, a i.succ ≤ x i) ∧ (∑ i,(x i - a i.succ)) ≤ a 0+R-t ∧
            F (t,x) ≤ M ∧ t∈Set.Icc (a 0) (a 0+R) := by
        obtain ⟨h₁,h₂,h₃⟩ := h (Fin.cons t x) hh
        have hb : ∀ i : Fin k, a i.succ ≤ x i := fun i => by simpa using h₁ i.succ
        have hc : a 0≤t := by simpa using h₁ 0
        rw [Fin.sum_univ_succ] at h₂
        simp only [Fin.cons_zero,Fin.cons_succ] at h₂
        have h₀ : 0 ≤ ∑ i,(x i - a i.succ) := sum_nonneg (fun i _ => sub_nonneg.mpr (hb i))
        exact ⟨hb,by linarith,h₃,hc,by linarith⟩
      rw [←setIntegral_eq_integral_of_forall_compl_eq_zero
        (s:=Set.Icc (a 0) (a 0+R)) (fun t ht => by
          have hx : (fun x => F (t,x)) = fun _ => 0 :=
            funext fun x => not_not.mp (fun hh => ht (spec t x hh).2.2.2)
          rw [hx,integral_zero])]
      apply le_trans _ (integral_slice k (a 0) R M hR).le
      apply setIntegral_mono_on hint.integral_prod_left.integrableOn
        ((show Continuous (fun t => M*(a 0+R-t)^k/(k.factorial:ℝ)) by fun_prop).integrableOn_Icc)
        measurableSet_Icc
      intro t ht
      apply ih (fun i => a i.succ) (sub_nonneg.mpr ht.2)
      intro x hx
      obtain ⟨ha,hb,hc,_⟩ := spec t x hx
      exact ⟨ha,hb,hc⟩
    · rw [integral_undef hint]
      positivity

end ChenMoving.Sw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SwWeight
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Sw
open ChenMoving.AP

structure Weight where
  coeff : ℕ → ℝ
  model : ℕ → ℝ

variable (v : Weight)

def sumValue (S : Finset ℕ) := ∑ n ∈ S, v.coeff n
def delta {q : ℕ} (χ : DirichletCharacter ℂ q) (y H : ℕ) :=
  (∑ n ∈ interval y H, χ (n:ZMod q) * (v.coeff n:ℂ)) - if χ=1 then (v.model y:ℂ) else 0

def error (q y H : ℕ) :=
  if h : q=0 then (0:ℝ) else
    letI : NeZero q := ⟨h⟩
    (∑ χ : DirichletCharacter ℂ q, ‖delta v χ y H‖) / q.totient

theorem error_eq {q : ℕ} [NeZero q] (y H : ℕ) :
    error v q y H = (∑ χ : DirichletCharacter ℂ q, ‖delta v χ y H‖) / q.totient := by
  rw [error,dite_eq_right (NeZero.ne q)]

theorem error_nonneg (q y H : ℕ) : 0 ≤ error v q y H := by
  unfold error
  split
  · exact le_rfl
  · positivity

theorem projection {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) (y H : ℕ) :
    (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * delta v χ y H) =
      (q.totient:ℂ) * sumValue v ((interval y H).filter (fun n => (n:ZMod q)=a)) - v.model y := by
  have hai : IsUnit a⁻¹ := isUnit_of_dvd_one ⟨a,(ZMod.inv_mul_of_unit _ ha).symm⟩
  simp only [delta,mul_sub,sum_sub_distrib]
  congr 1
  · simp only [mul_sum]
    rw [sum_comm]
    simp only [sumValue,sum_filter,Complex.ofReal_sum,mul_sum]
    apply sum_congr rfl
    intro n _
    simp_rw [←mul_assoc,←sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]
    by_cases h : (n:ZMod q)=a
    · simp [h]
    · simp [h,Ne.symm h]
  · simp [mul_ite, MulChar.one_apply hai]

theorem unit_class {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) (y H : ℕ) :
    |sumValue v ((interval y H).filter (fun n => (n:ZMod q)=a)) - v.model y/(q.totient:ℝ)| ≤
      error v q y H := by
  have hq : 0<(q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  rw [error_eq,le_div_iff₀ hq,←abs_of_pos hq,←abs_mul]
  rw [abs_of_pos hq,mul_comm, mul_sub, mul_div_cancel₀ _ hq.ne',
    ←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_natCast,←projection v ha]
  exact (norm_sum_le _ _).trans (sum_le_sum (fun χ _ => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)))

def budget (Q y H : ℕ) := ∑ q ∈ Icc 1 Q, error v q y H

theorem budget_nonneg (Q y H) : 0 ≤ budget v Q y H :=
  sum_nonneg fun _ _ => error_nonneg v ..


end ChenMoving.Sw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SwBudget
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Sw
open ChenMoving.AP

variable (v : Weight)

theorem avg_error {q : ℕ} [NeZero q] (H : ℕ) (S : Finset ℕ) {A B : ℝ}
    (h : ∀ χ : DirichletCharacter ℂ q,(∑ y∈S,‖delta v χ y H‖) ≤
      A + if χ=1 then B else 0) :
    (∑ y∈S,error v q y H) ≤ A+1/(q.totient:ℝ)*B := by
  have hq : 0<(q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  simp_rw [error_eq]
  rw [←sum_div,sum_comm,div_le_iff₀ hq]
  apply (sum_le_sum (fun χ _ => h χ)).trans_eq
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,character_count]
  simp only [sum_ite_eq',mem_univ,ite_true]
  field_simp

open OAI.LargePrimeGaps in
theorem avg_budget (Q H : ℕ) (S : Finset ℕ) {A B : ℝ} (hb : 0≤B)
    (h : ∀ (q : ℕ) [NeZero q], q≤Q → ∀ χ : DirichletCharacter ℂ q,
      (∑ y∈S,‖delta v χ y H‖) ≤ A + if χ=1 then B else 0) :
    (∑ y∈S,budget v Q y H) ≤ Q*A+(harmonic Q:ℝ)^2*B := by
  unfold budget
  rw [sum_comm]
  have he (q : ℕ) (hq : q∈Icc 1 Q) :
      (∑ y∈S,error v q y H) ≤ A + 1/(q.totient:ℝ)*B := by
    have : NeZero q := ⟨Nat.ne_of_gt (mem_Icc.mp hq).1⟩
    exact avg_error v H S (h q (mem_Icc.mp hq).2)
  apply (sum_le_sum he).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_mul,Nat.card_Icc,Nat.add_sub_cancel]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (sum_totient_reciprocal_le Q) hb)

theorem large_budget {Q H : ℕ} (S : Finset ℕ) {A K : ℝ} (ha : 0<A)
    (h : (∑ y∈S,budget v Q y H) ≤ A*K) :
    ((S.filter fun y => A<budget v Q y H).card:ℝ) ≤ K := by
  apply le_of_mul_le_mul_left _ ha
  rw [mul_comm A,←nsmul_eq_mul,←sum_const]
  apply le_trans _ h
  exact (sum_le_sum (fun _ hy => (mem_filter.mp hy).2.le)).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => budget_nonneg ..))

end ChenMoving.Sw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.APScale
section
noncomputable section
open Finset Filter
open scoped Classical
namespace ChenMoving.AP

def start (t H : ℕ) := t-2*H-1

def sizes (X H : ℕ) : Prop :=
  1≤H ∧ 60000000000000*H≤X ∧ (X:ℝ)^(2/3:ℝ) ≤ 4*H ∧ 2*(H:ℝ) ≤ (X:ℝ)^(2/3:ℝ)

theorem scale_sizes : ∀ᶠ X : ℕ in atTop, sizes X (scale X) := by
  filter_upwards [eventually_ge_atTop (60000000000000^3:ℕ)] with X hx
  let H := scale X
  obtain ⟨hl,hu⟩ := scale_allowed (by omega : 32768≤X)
  change 2*X ≤ H^2 at hl
  change (2*H)^3 ≤ X^2 at hu
  have hh : 1≤H := Nat.pos_of_ne_zero (by rintro h; rw [h] at hl;norm_num at hl;omega)
  have hbig : 60000000000000*H≤X := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
    rw [mul_pow]
    apply le_trans (Nat.mul_le_mul hx ((Nat.pow_le_pow_left (show H≤2*H by omega) 3).trans hu))
    exact le_of_eq (by ring)
  have hf : ¬ (2*(H+1))^3≤X^2 := Nat.findGreatest_is_greatest
    (P:=fun n => (2*n)^3≤X^2) (n:=X) (k:=H+1) (Nat.lt_succ_self H) (by omega)
  have hc : X^2≤(4*H)^3 := (le_of_not_ge hf).trans (Nat.pow_le_pow_left (by omega) _)
  have hr : ((X:ℝ)^(2/3:ℝ))^3 = (X:ℝ)^2 := by
    rw [←Real.rpow_mul_natCast (Nat.cast_nonneg X)]
    norm_num
  refine ⟨hh,hbig,?_,?_⟩
  · apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) (by positivity)
    rw [hr]
    exact_mod_cast hc
  · apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) (by positivity)
    rw [hr]
    exact_mod_cast hu

theorem small_ratio {X Y H : ℕ} (h : sizes X H) (hy : X≤2*Y) :
    3*(H:ℝ)/Y ≤ 1/10000000000000 := by
  have h₀ := h.1
  have h₁ := h.2.1
  rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0<Y))]
  have hh : 30000000000000*(H:ℝ) ≤ Y := by exact_mod_cast (show 30000000000000*H≤Y by omega)
  linarith

theorem pullback {X H : ℕ} (h : sizes X H) (P : ℕ → Prop) :
    ((Icc X (2*X)).filter fun t => P (start t H)).card ≤
      ((Ico (start X H) (2*start X H)).filter P).card + ((Ico X (2*X)).filter P).card := by
  have h₀ := h.1
  have h₁ := h.2.1
  apply le_trans _ (card_union_le _ _)
  apply card_le_card_of_injOn (fun t => start t H)
  · intro t ht
    obtain ⟨ht,hp⟩ := mem_filter.mp ht
    rw [mem_Icc] at ht
    by_cases hg : X ≤ start t H
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_Ico.mpr ⟨hg,by simp only [start];omega⟩,hp⟩))
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_Ico.mpr (by simp only [start] at *;omega),hp⟩))
  · intro a ha b hb he
    have ha' := (mem_Icc.mp (mem_filter.mp ha).1).1
    have hb' := (mem_Icc.mp (mem_filter.mp hb).1).1
    change start a H=start b H at he
    unfold start at he
    omega

theorem budget_power {X H Q : ℕ} {u C : ℝ} (hx : 1≤X) (h : sizes X H) (hc : 0≤C)
    (hq : (Q:ℝ)≤(X:ℝ)^(1/3-4*u)) :
    (Q:ℝ)^2 * (C * (X:ℝ) * H * (X:ℝ)^u) / ((H:ℝ)*(X:ℝ)^(-u))^2 ≤
      4*C*(X:ℝ)^(1-5*u) := by
  have h₀ : 0<(X:ℝ) := Nat.cast_pos.mpr hx
  have hh : 0<(H:ℝ) := Nat.cast_pos.mpr h.1
  rw [div_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg Q) hq 2)
    (by positivity : 0≤C * (X:ℝ) * H * (X:ℝ)^u)).trans
  have he : ((X:ℝ)^(1/3-4*u))^2 * (C * (X:ℝ) * H * (X:ℝ)^u) =
      C * H * (X:ℝ)^(1-5*u) * ((X:ℝ)^(-u))^2 * (X:ℝ)^(2/3:ℝ) := by
    rw [show ((X:ℝ)^(1/3-4*u))^2 * (C * (X:ℝ) * H * (X:ℝ)^u) =
      C * H * (((X:ℝ)^(1/3-4*u))^2 * (X:ℝ)^u * (X:ℝ)) by ring]
    simp only [mul_assoc,←Real.rpow_mul_natCast h₀.le,←Real.rpow_add h₀]
    rw [show ∀ v : ℝ, (X:ℝ)^v * (X:ℝ) = (X:ℝ)^(v+1) by intro v; rw [Real.rpow_add h₀,Real.rpow_one]]
    push_cast
    ring_nf
  rw [he]
  apply (mul_le_mul_of_nonneg_left h.2.2.1 (by positivity :
    0≤ C * H * (X:ℝ)^(1-5*u) * ((X:ℝ)^(-u))^2)).trans_eq
  ring
end ChenMoving.AP
end
end
