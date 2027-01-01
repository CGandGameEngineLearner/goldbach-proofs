import Conjectures.TriangleLogSaving.Mv04.InnerScale

noncomputable section
namespace MVFour.Inn
open Finset Filter Mv01Sum1
open scoped Classical

variable {X j p : ℕ}

def bin (X j : ℕ) := (Pall X).filter fun p => Nat.log 2 p = j
def bins (X : ℕ) := (Pall X).image (Nat.log 2)
def mside (j : ℕ) := (2:ℕ)^(j+1)
def nside (X j : ℕ) := X / (2:ℕ)^j + 1

lemma bin_prop (hp : p ∈ bin X j) :
    p ∈ Pall X ∧ 2^j ≤ p ∧ p < mside j ∧ upf X p < nside X j := by
  obtain ⟨hpl, rfl⟩ := mem_filter.mp hp
  have h := Nat.pow_log_le_self 2 (mem_filter.mp hpl).2.ne_zero
  refine ⟨hpl,h,Nat.lt_pow_succ_log_self (by decide) p,?_⟩
  exact Nat.lt_succ_of_le (Nat.div_le_div_left (by omega : 2 ^ Nat.log 2 p ≤ 2*p)
    (by positivity : 0 < 2 ^ Nat.log 2 p))

lemma pall_le (hp : p ∈ Pall X) : p ≤ X :=
  (mem_Ioc.mp (mem_filter.mp hp).1).2.trans
    ((Nat.sqrt_le_self _).trans (Nat.div_le_self _ _))

lemma bins_card (h : Scale X) :
    ((bins X).card:ℝ) ≤ 3 * Real.log (X:ℝ) := by
  have hx : 0 < X := lt_of_lt_of_le (by decide) h.hx
  have hsub : bins X ⊆ range (Nat.log 2 X + 1) := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (pall_le hp)))
  have hb : (2:ℝ)^(Nat.log 2 X) ≤ (X:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hx.ne'
  have hc := Real.log_le_log (by positivity) hb
  rw [Real.log_pow] at hc
  have hh : (1:ℝ)/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have he := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 X))
  apply le_trans (Nat.cast_le.mpr (card_le_card hsub))
  rw [card_range,Nat.cast_add,Nat.cast_one]
  linarith only [hc,he,h.hl]

lemma bin_size (h : Scale X) (hj : j ∈ bins X) :
    Size (mside j) (nside X j) X := by
  obtain ⟨p,hp,hj⟩ := mem_image.mp hj
  obtain ⟨_,hjlo,hjhi,_⟩ := bin_prop (X:=X) (j:=j) (p:=p) (mem_filter.mpr ⟨hp,hj⟩)
  have hx1 : 1 ≤ X := le_trans (by decide) h.hx
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hx1
  have hx0 := zero_lt_one.trans_le hx
  have hbound : mside j * nside X j ≤ 4 * X := by
    have h1 := hjlo.trans (pall_le hp)
    have h2 := Nat.div_mul_le_self X (2^j)
    rw [mside,pow_succ,nside,show 2^j*2*(X/2^j+1) = 2*(X/2^j*2^j) + 2*2^j by ring]
    omega
  constructor
  · omega
  · have hp2 : p^2 ≤ X :=
      (Nat.le_sqrt'.mp (mem_Ioc.mp (mem_filter.mp hp).1).2).trans (Nat.div_le_self _ _)
    have hpr : (p:ℝ) ≤ (X:ℝ)^(1/2:ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by positivity) (by positivity)]
      exact_mod_cast hp2
    have hq : 2 ≤ (X:ℝ)^(1/4:ℝ) :=
      (show (2:ℝ) ≤ 4 by norm_num).trans (h.h12.trans
        (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)))
    calc
      _ ≤ (p:ℝ)*2 := by rw [mside,pow_succ]; exact_mod_cast Nat.mul_le_mul_right 2 hjlo
      _ ≤ (X:ℝ)^(1/2:ℝ) * (X:ℝ)^(1/4:ℝ) := mul_le_mul hpr hq (by norm_num) (by positivity)
      _ = _ := by rw [← Real.rpow_add hx0]; norm_num
  · have hr : (X:ℝ)^(1/3:ℝ) < (p:ℝ) :=
      (Nat.floor_lt (by positivity)).mp (mem_Ioc.mp (mem_filter.mp hp).1).1
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (X:ℝ)^(1/3:ℝ))).mp
    calc
      _ ≤ (mside j:ℝ) * nside X j :=
        mul_le_mul_of_nonneg_right (hr.le.trans (Nat.cast_le.mpr hjhi.le)) (by positivity)
      _ ≤ 4 * (X:ℝ) := by exact_mod_cast hbound
      _ ≤ (X:ℝ)^(1/12:ℝ) * (X:ℝ) := mul_le_mul_of_nonneg_right h.h12 hx0.le
      _ = _ := by rw [← Real.rpow_add_one hx0.ne',← Real.rpow_add hx0]; norm_num
end MVFour.Inn
