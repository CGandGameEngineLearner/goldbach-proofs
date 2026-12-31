import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.First.Elementary
-- SPDX-License-Identifier: Apache-2.0

/-! ### Original03 -/

/- Adapted and regrouped from the MovingKloosterman proofs in the shared
   Goldbach development gb_gwx_bfi_kloosterman_acct1. -/

/-! ### ColumnRational -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type} {I : Finset ι} {z : ι → ℝ} {f : ι → ℂ}

variable {b b' : ℕ × ℕ}

lemma pairs_mem (hb : b ∈ pairs C D k u v r s) :
    b.1 ∈ active k u C ∧ b.2 ∈ residue k v D ∧ (r*b.2).Coprime (s*b.1) := by
  obtain ⟨h,h'⟩ := mem_filter.mp hb
  rw [mul_assoc] at h'
  exact ⟨(mem_product.mp h).1,(mem_product.mp h).2,(Nat.coprime_mul_iff_left.mp h').2⟩

lemma pairs_pos (hb : b ∈ pairs C D k u v r s) : 0 < b.1 :=
  (mem_Icc.mp (active_sub k u C (pairs_mem hb).1)).1

def numerator (a : ℤ) (r s : ℕ) (b : ℕ × ℕ) : ℤ :=
  a*invVal (r*b.2) (s*b.1) - (s:ℤ)*b.1*⌊argument a r s b⌋

lemma freq_num (hb : 0 < b.1) (hs : 0 < s) (a : ℤ) (r : ℕ) :
    freq a r s b * (s*b.1) = (numerator a r s b : ℝ) := by
  unfold freq Int.fract numerator argument
  push_cast
  field_simp

lemma freq_cong (hb : b ∈ pairs C D k u v r s) (hs : 0 < s) (a : ℤ) :
    ∃ z : ℤ, numerator a r s b * r * b.2 = a + ↑s*b.1*z := by
  have h := Int.natCast_modEq_iff.mpr
    (invVal_mul_modEq (Nat.mul_pos hs (pairs_pos hb)) (pairs_mem hb).2.2)
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp h.symm
  push_cast at hz
  refine ⟨a*z-⌊argument a r s b⌋*r*b.2,?_⟩
  unfold numerator
  linear_combination a*hz

lemma freq_cross (hb : b ∈ pairs C D k u v r s) (hb' : b' ∈ pairs C D k u v r s)
    (hs : 0 < s) (he : freq a r s b' = freq a r s b) :
    ∃ z : ℤ, numerator a r s b * r * b'.2 * b'.1 = a*b.1 + ↑s*b.1*z*b'.1 := by
  have h : numerator a r s b * (b'.1:ℤ) = numerator a r s b' * (b.1:ℤ) := by
    have ht : (numerator a r s b:ℝ) * b'.1 = (numerator a r s b':ℝ) * b.1 := by
      rw [←freq_num (pairs_pos hb) hs,←freq_num (pairs_pos hb') hs,he]
      ring
    exact_mod_cast ht
  obtain ⟨z,hz⟩ := freq_cong hb' hs a
  exact ⟨z,by linear_combination (r:ℤ)*b'.2*h + (b.1:ℤ)*hz⟩


end
end MovingKloosterman

/-! ### ColumnSpace -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type} {I : Finset ι} {z : ι → ℝ} {f : ι → ℂ}

variable {b b' : ℕ × ℕ}

lemma freq_near (hn : freq a r s b ≠ freq a r s b') (m : ℤ) :
    freq a r s b - freq a r s b' - (m:ℝ) ≠ 0 := by
  intro h
  have ht : |(m:ℝ)| < 1 := by
    unfold freq at h
    rw [abs_lt]
    constructor <;> linarith [Int.fract_nonneg (argument a r s b), Int.fract_lt_one (argument a r s b), Int.fract_nonneg (argument a r s b'), Int.fract_lt_one (argument a r s b')]
  have hm : m = 0 := by
    by_contra he
    have hs : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs he
    exact (not_lt.mpr hs) ht
  exact hn (by simpa [hm,sub_eq_zero] using h)

lemma freq_dist (hb : 0 < b.1) (hb' : 0 < b'.1) (hs : 0 < s)
    (hn : freq a r s b ≠ freq a r s b') (m : ℤ) :
    1 ≤ |freq a r s b - freq a r s b' - m| * ((s:ℝ)*b.1*b'.1) := by
  let Z : ℤ := numerator a r s b * b'.1 - numerator a r s b' * b.1 - m * s * b.1 * b'.1
  have he : (freq a r s b - freq a r s b' - m) * ((s:ℝ)*b.1*b'.1) = Z := by
    unfold Z
    push_cast
    rw [←freq_num hb hs,←freq_num hb' hs]
    ring
  have hz : Z ≠ 0 := by
    have h : (Z:ℝ) ≠ 0 := he ▸ mul_ne_zero (freq_near hn m) (by positivity)
    exact_mod_cast h
  have hu : (1:ℝ) ≤ |(Z:ℝ)| := by exact_mod_cast Int.one_le_abs hz
  rwa [←he,abs_mul,abs_of_pos (show (0:ℝ)<s*b.1*b'.1 by positivity)] at hu

lemma pairs_upper (hb : b ∈ pairs C D k u v r s) (hc : 0 < C) :
    (b.1:ℝ) ≤ 2*C :=
  (Nat.cast_le.mpr (mem_Icc.mp (active_sub k u C (pairs_mem hb).1)).2).trans
    (Nat.floor_le (by positivity))

theorem freq_separated (hc : 0 < C) (hs : 0 < S) (hsm : s ∈ band S)
    (a : ℤ) (k u v r : ℕ) :
    separated (pairs C D k u v r s) (freq a r s) (1/(8*C^2*S)) := by
  intro b hb b' hb' hn m
  have h₁ := pairs_upper hb hc
  have h₂ := pairs_upper hb' hc
  have h₃ := band_range hs hsm
  have ht : (s:ℝ)*b.1*b'.1 ≤ 8*C^2*S :=
    (mul_le_mul (mul_le_mul h₃.2 h₁ (by positivity) (by positivity)) h₂
      (by positivity) (by positivity)).trans_eq (by ring)
  apply (div_le_iff₀ (by positivity : 0 < 8*C^2*S)).mpr
  exact (freq_dist (pairs_pos hb) (pairs_pos hb') (Nat.cast_pos.mp (hs.trans h₃.1)) hn m).trans
     (mul_le_mul_of_nonneg_left ht (abs_nonneg _))


end
end MovingKloosterman

/-! ### ColumnEqual -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type} {I : Finset ι} {z : ι → ℝ} {f : ι → ℂ}

variable {b y y' : ℕ × ℕ}

lemma match_div (hb : b ∈ pairs C D k u v r s) (hy : y ∈ pairs C D k u v r s)
    (hs : 0 < s) (he : freq a r s y = freq a r s b) :
    y.1 ∣ a.natAbs*b.1 := by
  obtain ⟨z,hz⟩ := freq_cross hb hy hs he
  have h : (y.1:ℤ) ∣ a*b.1 := by
    refine ⟨numerator a r s b * r * y.2 - ↑s*b.1*z,?_⟩
    linear_combination -hz
  simpa only [Int.natAbs_mul,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h

lemma match_sub (hb : b ∈ pairs C D k u v r s) (hy : y ∈ pairs C D k u v r s)
    (hy' : y' ∈ pairs C D k u v r s) (hs : 0 < s)
    (he : freq a r s y = freq a r s b) (he' : freq a r s y' = freq a r s b)
    (hey : y.1 = y'.1) :
    (↑(s*b.1):ℤ) ∣ a * ((y'.2:ℤ) - y.2) := by
  obtain ⟨z,hz⟩ := freq_cross hb hy hs he
  obtain ⟨z',hz'⟩ := freq_cross hb hy' hs he'
  obtain ⟨w,hw⟩ := freq_cong hb hs a
  rw [←hey] at hz'
  have hq : numerator a r s b * r * (↑y'.2 - ↑y.2) = ↑s*(b.1:ℤ)*(z'-z) := by
    apply mul_right_cancel₀ (show (y.1:ℤ) ≠ 0 by exact_mod_cast (pairs_pos hy).ne')
    linear_combination hz' - hz
  refine ⟨(z'-z)*b.2 - w*(↑y'.2 - ↑y.2),?_⟩
  rw [Nat.cast_mul]
  linear_combination (b.2:ℤ)*hq - ((y'.2:ℤ)-y.2)*hw

def per (h m : ℕ) := m / Nat.gcd m h

lemma congr_per (hm : 0 < m) (h : (m:ℤ) ∣ a*((j:ℤ)-i)) :
    i ≡ j [MOD per a.natAbs m] := by
  apply Nat.ModEq.cancel_left_div_gcd hm
  apply Nat.modEq_iff_dvd.mpr
  rw [Nat.cast_mul,Nat.cast_mul,←mul_sub,←Int.natAbs_dvd_natAbs]
  have h' := Int.natAbs_dvd_natAbs.mpr h
  simpa only [Int.natAbs_mul,Int.natAbs_natCast] using h'

lemma per_eq (h : i ≡ j [MOD m]) (he : i / m = j / m) : i = j := by
  rw [←Nat.div_add_mod i m,he,show i % m=j % m from h,Nat.div_add_mod]


end
end MovingKloosterman

/-! ### ColumnCrowd -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type} {I : Finset ι} {z : ι → ℝ} {f : ι → ℂ}

variable {b y y' : ℕ × ℕ}

def rank (h m : ℕ) (y : ℕ × ℕ) := (y.1, y.2/per h m)

lemma crowd_le (hb : b ∈ pairs C D k u v r s) (hs : 0 < s) (ha : a ≠ 0) :
    (crowd (pairs C D k u v r s) (freq a r s) (freq a r s b)).card ≤
    (a.natAbs*b.1).divisors.card * (⌊2*D⌋₊/per a.natAbs (s*b.1) + 1) := by
  rw [←card_range (⌊2*D⌋₊/per a.natAbs (s*b.1) + 1),←card_product]
  refine card_le_card_of_injOn (rank a.natAbs (s*b.1)) ?_ ?_
  · intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    have hu := (mem_Icc.mp (mem_filter.mp (pairs_mem hy).2.1).1).2
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr
      ⟨match_div (y:=y) hb hy hs he,(Nat.mul_pos (Int.natAbs_pos.mpr ha) (pairs_pos hb)).ne'⟩,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hu))⟩
  · intro y hy y' hy' h
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    obtain ⟨hy',he'⟩ := mem_filter.mp hy'
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Prod.ext h₁ (per_eq (congr_per (Nat.mul_pos hs (pairs_pos hb))
      (match_sub hb hy hy' hs he he' h₁)) h₂)

lemma per_bound (hm : 0 < m) (hd : 0 < D) (h : ℕ) :
    ((⌊2*D⌋₊/per h m:ℕ):ℝ) ≤ 2*D*gfac h m/m := by
  have hg := Nat.gcd_pos_of_pos_left h hm
  have hp : 0 < per h m := Nat.div_pos (Nat.gcd_le_left h hm) hg
  have he : (per h m:ℝ) * gfac h m = m := by
    unfold gfac per
    rw [Nat.gcd_comm h]
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left m h)
  have hg' : 0 < gfac h m := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_right h hm)
  refine Nat.cast_div_le.trans ((div_le_div_of_nonneg_right
    (Nat.floor_le (by positivity : 0 ≤ 2*D)) (Nat.cast_nonneg _)).trans_eq ?_)
  rw [div_eq_div_iff (by positivity) (by positivity)]
  rw [←he]
  ring

theorem crowd_bound (hb : b ∈ pairs C D k u v r s) (hs : 0 < s)
    (ha : a ≠ 0) (hd : 0 < D) (ht : tau (a.natAbs*b.1) ≤ T) :
    ((crowd (pairs C D k u v r s) (freq a r s) (freq a r s b)).card:ℝ) ≤
    T * (2*D*gfac a.natAbs (s*b.1)/(↑(s*b.1):ℝ) + 1) := by
  refine (Nat.cast_le.mpr (crowd_le hb hs ha)).trans ?_
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul ht (add_le_add_left (per_bound (Nat.mul_pos hs (pairs_pos hb)) hd _) _)
    (by positivity) ((Nat.cast_nonneg _).trans ht)


end
end MovingKloosterman

/-! ### ColumnLoad -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type} {I : Finset ι} {z : ι → ℝ} {f : ι → ℂ}

variable {b : ℕ × ℕ}

lemma tau_mul_active (ht : Allowance X T) (hc : 0 < C)
    (ha : 1 ≤ h) (hh : (h:ℝ) * (2*C) ≤ X) (hb : b ∈ pairs C D k u v r s) :
    tau (h*b.1) ≤ T := by
  apply ht.divisors _ (Nat.mul_pos ha (pairs_pos hb))
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left (pairs_upper hb hc) (Nat.cast_nonneg _)).trans hh

def outlay (C D S T : ℝ) (h s c : ℕ) :=
  T * ((2*D/(S*C))*gfac h s*gfac h c + 1)

lemma crowd_outlay (ht : Allowance X T) (hc : 0 < C) (hd : 0 < D) (hs : 0 < S)
    (ha : a ≠ 0) (hh : (a.natAbs:ℝ) * (2*C) ≤ X) (hsm : s ∈ band S)
    (hb : b ∈ pairs C D k u v r s) :
    ((crowd (pairs C D k u v r s) (freq a r s) (freq a r s b)).card:ℝ) ≤
    outlay C D S T a.natAbs s b.1 := by
  have hs' := Nat.cast_pos.mp (hs.trans (band_range hs hsm).1)
  have ha' := Int.natAbs_pos.mpr ha
  have hsc := (sc_range hc hs hsm (pairs_mem hb).1).1
  refine (crowd_bound hb hs' ha hd (tau_mul_active ht hc ha' hh hb)).trans ?_
  apply mul_le_mul_of_nonneg_left _ ht.pos.le
  apply add_le_add_left
  refine (div_le_div_of_nonneg_left (show 0 ≤ 2*D*gfac a.natAbs (s*b.1) by unfold gfac;positivity) (by positivity : 0 < S*C) hsc).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (gcd_prod ha' s b.1) (by positivity : 0 ≤ 2*D)) (by positivity : 0 ≤ S*C)).trans_eq ?_
  ring

lemma load_one (ht : Allowance X T) (hc : 0 < C) (hd : 0 < D) (hs : 0 < S)
    (ha : a ≠ 0) (hh : (a.natAbs:ℝ) * (2*C) ≤ X) (hsm : s ∈ band S)
    (k u v r : ℕ) :
    load (pairs C D k u v r s) (freq a r s) ≤
      ∑ c ∈ active k u C, ∑ _ ∈ residue k v D, outlay C D S T a.natAbs s c := by
  have h := ht.pos
  refine (sum_le_sum (fun b hb => crowd_outlay ht hc hd hs ha hh hsm
    (k:=k) (u:=u) (v:=v) (r:=r) hb)).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_).trans_eq (sum_product ..)
  intro i _ _
  unfold outlay gfac
  positivity


end
end MovingKloosterman

/-! ### ColumnSum -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type} {I : Finset ι} {z : ι → ℝ} {f : ι → ℂ}

lemma outlay_sum (h k u v : ℕ) (C D S T : ℝ) :
    (∑ s ∈ band S, ∑ c ∈ active k u C, ∑ _ ∈ residue k v D, outlay C D S T h s c) =
    ((residue k v D).card:ℝ) * (T * ((2*D/(S*C)) *
      (∑ s ∈ band S, gfac h s) * (∑ c ∈ active k u C, gfac h c) +
        (band S).card * ((active k u C).card:ℝ))) := by
  simp_rw [outlay,sum_const,nsmul_eq_mul,←mul_sum,sum_add_distrib]
  simp_rw [←mul_sum]
  rw [←sum_mul,←mul_sum]
  simp only [sum_const,nsmul_eq_mul,mul_one]

lemma outlay_bound (hc : 0 < C) (hd : 0 < D) (hs : 0 < S) (h₁ : 1 ≤ T)
    (ha : 1 ≤ h) (ht : tau h ≤ T) (k u v : ℕ) :
    (∑ s ∈ band S, ∑ c ∈ active k u C, ∑ _ ∈ residue k v D, outlay C D S T h s c) ≤
      16 * T^3 * (C*D*S + D^2) := by
  rw [outlay_sum]
  have ht' := zero_le_one.trans h₁
  have hcost : 0 ≤ ∑ s ∈ band S, gfac h s := sum_nonneg fun _ _ => gcd_nn ..
  have hcost' : 0 ≤ ∑ c ∈ active k u C, gfac h c := sum_nonneg fun _ _ => gcd_nn ..
  have hd' : ((residue k v D).card:ℝ) ≤ 2*D := range_card (by positivity) (filter_subset _ _)
  have hh := mul_le_mul hd' (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left (gcd_sum ha ht hs.le (band_sub S))
      (by positivity : 0 ≤ 2*D/(S*C))) (gcd_sum ha ht hc.le (active_sub k u C))
        hcost' (by positivity))
    (mul_le_mul (range_card (by positivity : 0 ≤ 2*S) (band_sub S))
      (range_card (by positivity : 0 ≤ 2*C) (active_sub k u C))
      (Nat.cast_nonneg _) (by positivity))) ht') (by positivity) (by positivity)
  refine hh.trans ?_
  have hl : T ≤ T^3 := by simpa using pow_le_pow_right₀ h₁ (show 1 ≤ 3 by norm_num)
  have hr := mul_le_mul_of_nonneg_right (show 8*T ≤ 16*T^3 by linarith) (show 0 ≤ C*D*S by positivity)
  rw [show 2*D/(S*C)*(T*(2*S))*(T*(2*C)) = 8*D*T^2 by field_simp; ring]
  linarith

theorem load_sum (ht : Allowance X T) (hc : 1 ≤ C) (hd : 0 < D) (hs : 0 < S)
    (ha : a ≠ 0) (hh : (a.natAbs:ℝ) * (2*C) ≤ X) (k u v r : ℕ) :
    (∑ s ∈ band S, load (pairs C D k u v r s) (freq a r s)) ≤
      16 * T^3 * (C*D*S + D^2) := by
  have hu := (le_mul_of_one_le_right (Nat.cast_nonneg a.natAbs)
    (by linarith : 1 ≤ 2*C)).trans hh
  have ha' := Int.natAbs_pos.mpr ha
  have hc' := one_pos.trans_le hc
  exact (sum_le_sum (fun s h => load_one ht hc' hd hs ha hh h k u v r)).trans
    (outlay_bound hc' hd hs ht.one ha' (ht.divisors _ ha' hu) k u v)


end
end MovingKloosterman

/-! ### ColumnPer -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type} {I : Finset ι} {z : ι → ℝ} {f : ι → ℂ}

lemma scale_l (e : Params C D N R S a k) (hl : l ∈ small N) :
    ((a*l:ℤ).natAbs:ℝ) * (2*C) ≤ 4*scale C D N R S a k := by
  obtain ⟨hc,hd,hn,hr,hs,ha,hk⟩ := e.basic
  have hD := e.hd
  have hR := e.hr
  have hS := e.hs
  have hh := (Nat.cast_le.mpr (mem_Icc.mp hl).2).trans (Nat.floor_le hn.le)
  rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul,scale]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
    (Nat.cast_nonneg a.natAbs)) (by positivity : 0 ≤ 2*C)).trans ?_
  rw [show 4*((a.natAbs:ℝ)*k*C*D*N*R*S) =
    (a.natAbs:ℝ)*N*(2*C)*(2*k*D*R*S) by ring]
  refine le_mul_of_one_le_right (by positivity) ?_
  repeat' first | assumption | apply one_le_mul_of_one_le_of_one_le
  norm_num

def indexed (l : ℕ) (b : Coef) : Coef := fun n r s => b (n*l) r s

theorem column_at (e : Params C D N R S a k)
    (hg : Smooth C D N R S W g) (hbox : OnBox C D N R S g)
    (hl : l ∈ small N) (hsm : s ∈ band S) (u v r : ℕ) :
    ∑ n ∈ small (N/l), ‖indexed l (kernel C D a k u v g) n r s‖^2 ≤
      (N/l+1+8*C^2*S) * ((W 1)^2 * load (pairs C D k u v r s) (freq (a*l) r s)) := by
  obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
  have hl' : 0 < l := (mem_Icc.mp hl).1
  have hh : ∀ i ∈ pairs C D k u v r s, entry g r s l 0 i = 0 := by
    intro i _
    simp only [entry,zero_mul,Nat.cast_zero]
    apply hbox
    exact .inr (.inr (.inr (.inr (.inl (by norm_num)))))
  have hu := column_move (by positivity) (freq_separated (D:=D) hc hs hsm (a*l) k u v r)
    hh (N:=N/l) (B:=W 1) (fun n i _ => hg.stepN i.1 i.2 r s n l) (by positivity)
  rw [one_div,one_div,inv_inv] at hu
  simp only [indexed,kernel_pairs hbox]
  exact hu

theorem column_line (e : Params C D N R S a k)
    (ht : Allowance (4*scale C D N R S a k) T)
    (hg : Smooth C D N R S W g) (hbox : OnBox C D N R S g)
    (hl : l ∈ small N) (u v r : ℕ) :
    ∑ s ∈ band S, ∑ n ∈ small (N/l), ‖indexed l (kernel C D a k u v g) n r s‖^2 ≤
      (N/l+1+8*C^2*S) * ((W 1)^2 * (16 * T^3 * (C*D*S + D^2))) := by
  obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
  have ht' := load_sum ht e.hc hd hs (e.numerator hl).1 (scale_l e hl) k u v r
  refine (sum_le_sum (fun s h => column_at e hg hbox hl h u v r)).trans ?_
  simp_rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht' (sq_nonneg _)) (by positivity)


end
end MovingKloosterman

/-! ### ColumnEnergy -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type} {I : Finset ι} {z : ι → ℝ} {f : ι → ℂ}

def columnCost (C D N R S : ℝ) := (N+C^2*S)*R*(C*D*S+D^2)

lemma column_n (e : Params C D N R S a k) (hl : l ∈ small N) :
    N/l+1+8*C^2*S ≤ 8*(N/l+C^2*S) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hl
  have hl' : (0:ℝ) < l := Nat.cast_pos.mpr hl
  have hh : (l:ℝ) ≤ N := (Nat.cast_le.mpr hu).trans (Nat.floor_le (zero_le_one.trans e.hn))
  linarith [ (one_le_div hl').mpr hh ]

lemma column_w (ht : 1 ≤ T) (hw : ∀ j, 0 < W j) :
    256 * (W 1)^2 * T^3 ≤ (48 * lineCost W * T^4)^2 := by
  have h := hw 1
  rw [mul_pow _ (T^4),←pow_mul]
  refine mul_le_mul ?_ (pow_le_pow_right₀ ht (by norm_num)) (by positivity) (sq_nonneg _)
  rw [show (256:ℝ)=16^2 by norm_num,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by unfold lineCost;linarith [hw 0]) 2

theorem column_energy (e : Params C D N R S a k)
    (ht : Allowance (4*scale C D N R S a k) T)
    (hg : Smooth C D N R S W g) (hbox : OnBox C D N R S g) (hw : ∀ j, 0 < W j)
    (hl : l ∈ small N) (u v : ℕ) :
    energy (N/l) R S (indexed l (kernel C D a k u v g)) ≤
      (48 * lineCost W * T^4)^2 * columnCost C D (N/l) R S := by
  obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
  have ht' := ht.pos
  have hw' := hw 1
  have h' := range_card (by positivity : 0 ≤ 2*R) (band_sub R)
  have h (r : ℕ) := (column_line e ht hg hbox hl u v r).trans
    (mul_le_mul_of_nonneg_right (column_n e hl) (by positivity))
  unfold energy
  rw [sum_comm]
  refine (upper_sum h' (by positivity :
      0 ≤ 8*(N/l+C^2*S) * ((W 1)^2 * (16*T^3*(C*D*S+D^2))))
    (fun r _ => (sum_comm ..).le.trans (h r))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (column_w ht.one hw)
    (show 0 ≤ columnCost C D (N/l) R S by unfold columnCost;positivity))
  unfold columnCost
  ring

theorem plain_energy (e : Params C D N R S a k)
    (ht : Allowance (4*scale C D N R S a k) T)
    (hg : Smooth C D N R S W g) (hbox : OnBox C D N R S g) (hw : ∀ j, 0 < W j)
    (u v : ℕ) :
    energy N R S (kernel C D a k u v g) ≤
      (48 * lineCost W * T^4)^2 * columnCost C D N R S := by
  have h : 1 ∈ small N := mem_Icc.mpr ⟨le_rfl,Nat.le_floor (by simpa only [Nat.cast_one] using e.hn)⟩
  have he (b : Coef) : indexed 1 b = b := by funext i r s; simp only [indexed,mul_one]
  have H := column_energy e ht hg hbox hw h u v
  rw [Nat.cast_one,div_one,he] at H
  exact H


end
end MovingKloosterman

/-! ### PartMass -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {b z : Coef} {δ : ℝ}

def mass (N R S : ℝ) (h d : ℕ) (b : Coef) :=
  ∑ m ∈ partB N h d, slice R S b (m*d)

def prize (C D N R S : ℝ) (a : ℤ) (k d : ℕ) :=
  (k:ℝ)^5 * (a.natAbs:ℝ)^theta * partTerm C D N R S a.natAbs d +
    (k:ℝ)^4 * diagonal C D N R S

def rootSize (C D N R S : ℝ) (a : ℤ) (k : ℕ) (b : Coef) :=
  (k:ℝ)^((3:ℝ)/2) * Real.sqrt (size C D N R S a k b)

lemma rootSize_nn : 0 ≤ rootSize C D N R S a k b := by unfold rootSize; positivity

lemma prize_nn (e : Params C D N R S a k) (d : ℕ) : 0 ≤ prize C D N R S a k d := by
  obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
  unfold prize partTerm diagonal
  positivity

lemma mass_nn : 0 ≤ mass N R S h d b :=
  sum_nonneg fun _ _ => slice_nn ..

lemma mass_le (N R S : ℝ) (h d : ℕ) (b : Coef) :
    mass N R S h d b ≤ energy (N/d) R S (indexed d b) :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => slice_nn ..)

lemma mass_sum (hn : 0 < N) (h : ℕ) (R S : ℝ) (b : Coef) :
    energy N R S b = ∑ d ∈ partA N h, mass N R S h d b :=
  sum_parts hn h (slice R S b)

lemma prize_sum (e : Params C D N R S a k) (b : Coef) :
    (rootSize C D N R S a k b)^2 =
    ∑ d ∈ partA N a.natAbs, prize C D N R S a k d * mass N R S a.natAbs d b := by
  rw [rootSize,mul_pow,Real.sq_sqrt (size_nn e b),←Real.rpow_mul_natCast (Nat.cast_nonneg k),
    show (3:ℝ)/2 * (↑(2:ℕ):ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast,size,
    mass_sum (zero_lt_one.trans_le e.hn) a.natAbs]
  change (k:ℝ)^3 * ((a.natAbs:ℝ)^theta * (k:ℝ)^2 *
    (∑ d ∈ partA N a.natAbs, partTerm C D N R S a.natAbs d * mass N R S a.natAbs d b) + _) = _
  simp only [mul_sum,mul_add,←sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  unfold prize
  ring

lemma prize_le (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs) (b : Coef) :
    prize C D N R S a k d * mass N R S a.natAbs d b ≤ (rootSize C D N R S a k b)^2 := by
  rw [prize_sum e]
  exact single_le_sum (f:=fun i => prize C D N R S a k i * mass N R S a.natAbs i b)
    (fun i _ => mul_nonneg (prize_nn e i) mass_nn) hd


end
end MovingKloosterman

/-! ### PartPair -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {b z : Coef} {δ : ℝ}

def pairSum (N R S : ℝ) (h d : ℕ) (b z : Coef) :=
  ∑ m ∈ partB N h d, ∑ r ∈ band R, ∑ s ∈ band S, b (m*d) r s * z (m*d) r s

lemma pair_cauchy (N R S : ℝ) (h d : ℕ) (b z : Coef) :
    ‖pairSum N R S h d b z‖^2 ≤ mass N R S h d b * mass N R S h d z := by
  have hc := norm_sq_le ((partB N h d) ×ˢ (band R) ×ˢ (band S))
    (fun i => b (i.1*d) i.2.1 i.2.2) (fun i => z (i.1*d) i.2.1 i.2.2)
  simpa only [sum_product,pairSum,mass,slice] using hc

lemma raw_parts (hn : 0 < N) (C D R S : ℝ) (a : ℤ) (k u v : ℕ) (b : Coef) (g : Weight) :
    raw C D N R S a k u v b g =
    ∑ d ∈ partA N a.natAbs, pairSum N R S a.natAbs d b (kernel C D a k u v g) := by
  rw [raw_eq]
  exact sum_parts hn a.natAbs _

lemma pair_control (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs)
    (ht : 0 ≤ T) (hz : mass N R S a.natAbs d z ≤ T^2 * prize C D N R S a k d)
    (b : Coef) :
    ‖pairSum N R S a.natAbs d b z‖ ≤ T * rootSize C D N R S a k b := by
  apply le_of_sq_le_sq _ (mul_nonneg ht rootSize_nn)
  rw [mul_pow]
  exact (pair_cauchy ..).trans ((mul_le_mul_of_nonneg_left hz mass_nn).trans
    ((le_of_eq (by ring : mass N R S a.natAbs d b * (T^2 * prize C D N R S a k d) =
      T^2 * (prize C D N R S a k d * mass N R S a.natAbs d b))).trans
      (mul_le_mul_of_nonneg_left (prize_le e hd b) (sq_nonneg _))))

lemma all_control (e : Params C D N R S a k) (ht : 0 ≤ T)
    (hz : ∀ d ∈ partA N a.natAbs, mass N R S a.natAbs d (kernel C D a k u v g) ≤
      T^2 * prize C D N R S a k d) (b : Coef) :
    ‖raw C D N R S a k u v b g‖ ≤ (partA N a.natAbs).card * T * rootSize C D N R S a k b := by
  rw [raw_parts (zero_lt_one.trans_le e.hn)]
  refine (norm_sum_le ..).trans ((sum_le_sum (fun d hd => pair_control e hd ht
    (hz d hd) b)).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,mul_assoc]


end
end MovingKloosterman

/-! ### Sector -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

variable {W : ℕ → ℝ} {g : Weight} {u : ℕ}

def Sector (C D N R S : ℝ) (a : ℤ) (k : ℕ) : Prop :=
  envelope C D N R S k ≤ 4 * budget C D N R S a k

lemma diagonal_le_budget (e : Params C D N R S a k) :
    (k:ℝ)^4 * diagonal C D N R S ≤ budget C D N R S a k := by
  unfold budget
  exact le_add_of_nonneg_left (mul_nonneg (by positivity) (floor_nn e))

lemma budget_ge (e : Params C D N R S a k) :
    D^2*N*R ≤ budget C D N R S a k := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast e.hk
  exact (diagonal_lower e).1.trans ((le_mul_of_one_le_left (diagonal_lower e).2
    (one_le_pow₀ h)).trans (diagonal_le_budget e))

lemma sector_of_bound (e : Params C D N R S a k)
    (h : N*R*(C^3*S^2) ≤ 3 * budget C D N R S a k) :
    Sector C D N R S a k := by
  unfold Sector envelope expense
  exact (min_le_left _ _).trans (by linarith [budget_ge e])

lemma long_d (e : Params C D N R S a k) (h : C^3*S^2 ≤ D^2) :
    Sector C D N R S a k := by
  obtain ⟨hc,hd,hn,hr,_⟩ := e.basic
  apply sector_of_bound e
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ N*R)).trans ?_
  linarith [budget_ge e,show 0 ≤ D^2*N*R by positivity]

lemma sector_of_sparse (e : Params C D N R S a k)
    (h : S * (width C k * width D k)^2 ≤ 4 * (k:ℝ)^4 * D^2) :
    Sector C D N R S a k := by
  obtain ⟨hc,hd,hn,hr,_⟩ := e.basic
  unfold Sector envelope sparseCost
  refine (min_le_right _ _).trans ?_
  rw [mul_assoc (N*R)]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ N*R)).trans ?_
  have h1 := mul_le_mul_of_nonneg_left (diagonal_lower e).1 (by positivity : 0 ≤ (k:ℝ)^4)
  linarith [diagonal_le_budget e]

lemma sector_of_level (e : Params C D N R S a k)
    (h : N*R*(C^3*S^2) ≤ 3 * ((k:ℝ)^5 * (a.natAbs:ℝ)^theta * floorTerm C D N R S a.natAbs)) :
    Sector C D N R S a k := by
  apply sector_of_bound e
  have h1 := mul_nonneg (show 0 ≤ (k:ℝ)^4 by positivity) (diagonal_lower e).2
  unfold budget
  linarith

end
end MovingKloosterman

/-! ### FirstBound -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

variable {W : ℕ → ℝ} {g : Weight} {u : ℕ}

theorem sector_point (e : Params C D N R S a k) (hsec : Sector C D N R S a k)
    (ht : Allowance (4*scale C D N R S a k) T)
    (hg : Smooth C D N R S W g) (hbox : OnBox C D N R S g) (hw : ∀ j, 0 < W j)
    (u v : ℕ) (b : Coef) :
    ‖raw C D N R S a k u v b g‖ ≤ 96 * lineCost W * T^4 * (k:ℝ)^((3:ℝ)/2) *
      Real.sqrt (size C D N R S a k b) := by
  have ht0 := ht.pos
  have hw0 := lineCost_pos hw
  have he := energy_nn N R S b
  have hh := minimum_energy e ht hg hbox hw u v
  have hm := mul_le_mul_of_nonneg_left (show envelope C D N R S k ≤ 4 * budget C D N R S a k from hsec)
    (sq_nonneg (48 * lineCost W * T^4))
  rw [raw_eq]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  refine (scalar_le ..).trans ((mul_le_mul_of_nonneg_left (hh.trans hm) he).trans ?_)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (budget_le e b)
    (sq_nonneg (96 * lineCost W * T^4))).trans_eq ?_)
  · ring
  · ring

theorem sector_uniform (he : 0 < ε) (hw : ∀ j, 0 < W j) :
    ∃ K : ℝ, 0 < K ∧ ∀ {C D N R S : ℝ} {a : ℤ} {k u v : ℕ} {b : Coef} {g : Weight},
      Params C D N R S a k → Sector C D N R S a k →
      OnBox C D N R S g → Smooth C D N R S W g →
      ‖raw C D N R S a k u v b g‖ ≤ K * (scale C D N R S a k)^ε *
        (k:ℝ)^((3:ℝ)/2) * Real.sqrt (size C D N R S a k b) := by
  obtain ⟨H,hH,h⟩ := allowance_exists he
  have hw0 := lineCost_pos hw
  refine ⟨96 * lineCost W * H,by positivity,?_⟩
  intro C D N R S a k u v b g e hsec hbox hg
  obtain ⟨T,ht,he'⟩ := h _ e.scale_lower.1
  rw [mul_assoc (96 * lineCost W) H,←he']
  exact sector_point e hsec ht hg hbox hw u v b

end
end MovingKloosterman

/-! ### Original04 -/

/- Adapted and regrouped from the MovingKloosterman proofs in the shared
   Goldbach development gb_gwx_bfi_kloosterman_acct1. -/

/-! ### Printed -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

def printed (C D N R S : ℝ) (a : ℤ) (q₀ c₀ d₀ : ℕ) (b : Coef) (g : Weight) :=
  letI := Classical.propDecidable
  ∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c : ℕ => c % q₀ = c₀ % q₀),
          ∑ d ∈ (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d : ℕ => d % q₀ = d₀ % q₀),
            ∑ r ∈ Finset.Ioc ⌊R⌋₊ ⌊2 * R⌋₊,
              ∑ s ∈ (Finset.Ioc ⌊S⌋₊ ⌊2 * S⌋₊).filter
                (fun s : ℕ => Nat.Coprime (q₀ * r * d) (s * c)),
                (let m_sc : ℕ := s * c;
                 let rd_val : ℕ := r * d;
                 let inv_rd : ℤ := (ZMod.val ((rd_val : ZMod m_sc)⁻¹) : ℕ);
                 ∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
                   b n r s * g (c : ℝ) (d : ℝ) (n : ℝ) (r : ℝ) (s : ℝ) *
                     Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                       (((a * (n : ℤ) * inv_rd : ℤ) : ℂ) / (m_sc : ℂ))))

def printedExceptional (C D N R S : ℝ) (a : ℤ) (q₀ : ℕ) (b : Coef) :=
  letI := Classical.propDecidable
  (((Int.natAbs a : ℝ) ^ ((7 : ℝ) / 32)) * ((q₀ : ℝ) ^ 2) *
              ∑ npp ∈ (Finset.Icc 1 ⌊N⌋₊).filter
                (fun npp : ℕ => ∀ p : ℕ, p.Prime → p ∣ npp → p ∣ Int.natAbs a),
                ((npp : ℝ) ^ ((7 : ℝ) / 32)) *
                  (C * S * (R * S + N / (npp : ℝ)) * (C + R * D) +
                    (Int.natAbs a : ℝ) * S * N * R) *
                  ∑ np ∈ (Finset.Icc 1 ⌊N / (npp : ℝ)⌋₊).filter
                    (fun np : ℕ => Nat.Coprime np (Int.natAbs a)),
                    ∑ r ∈ Finset.Ioc ⌊R⌋₊ ⌊2 * R⌋₊,
                      ∑ s ∈ Finset.Ioc ⌊S⌋₊ ⌊2 * S⌋₊,
                        ‖b (np * npp) r s‖ ^ 2)

lemma printed_eq (C D N R S : ℝ) (a : ℤ) (k u v : ℕ) (b : Coef) (g : Weight) :
    printed C D N R S a k u v b g = raw C D N R S a k u v b g := by
  refine sum_congr (filter_congr_decidable _ _ _) fun c _ =>
    sum_congr (filter_congr_decidable _ _ _) fun d _ =>
    sum_congr rfl fun r _ => sum_congr (filter_congr_decidable _ _ _) fun s _ => ?_
  rfl

lemma printedExceptional_eq (C D N R S : ℝ) (a : ℤ) (k : ℕ) (b : Coef) :
    printedExceptional C D N R S a k b = exceptional C D N R S a k b := by
  unfold printedExceptional exceptional
  refine congrArg₂ (· * ·) rfl ?_
  refine sum_congr (filter_congr_decidable _ _ _) fun d _ => ?_
  refine congrArg₂ (· * ·) rfl ?_
  exact sum_congr (filter_congr_decidable _ _ _) fun _ _ => rfl

def printedSize (C D N R S : ℝ) (a : ℤ) (k : ℕ) (b : Coef) :=
  printedExceptional C D N R S a k b + k * diagonal C D N R S * energy N R S b

lemma printedSize_eq (C D N R S : ℝ) (a : ℤ) (k : ℕ) (b : Coef) :
    printedSize C D N R S a k b = size C D N R S a k b := by
  rw [printedSize,size,printedExceptional_eq]

end
end MovingKloosterman

/-! ### Claim -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

abbrev Region := ℝ → ℝ → ℝ → ℝ → ℝ → ℤ → ℕ → Prop

def Claim (P : Region) : Prop :=
  letI := Classical.propDecidable;
  (∀ (ε : ℝ), 0 < ε →
    ∀ (B : ℕ → ℝ), (∀ j : ℕ, 0 < B j) →
    ∃ C_abl : ℝ, 0 < C_abl ∧
      ∀ (C D N R S : ℝ) (a : ℤ) (q₀ c₀ d₀ : ℕ),
        1 ≤ C → 1 ≤ D → 1 ≤ N → 1 ≤ R → 1 ≤ S →
        a ≠ 0 → 1 ≤ q₀ → Nat.Coprime (c₀ * d₀) q₀ →
        P C D N R S a q₀ →
        ∀ (b : ℕ → ℕ → ℕ → ℂ) (g : ℝ → ℝ → ℝ → ℝ → ℝ → ℂ),
          (∀ n r s : ℕ,
            (¬(1 ≤ n ∧ (n : ℝ) ≤ N ∧ R < (r : ℝ) ∧ (r : ℝ) ≤ 2 * R ∧
               S < (s : ℝ) ∧ (s : ℝ) ≤ 2 * S)) → b n r s = 0) →
          (∀ c d n r s : ℝ,
            (c ≤ C ∨ 2 * C < c ∨ d ≤ D ∨ 2 * D < d ∨
             n < (1 : ℝ) / 2 ∨ 2 * N + 1 < n ∨
             r < R / 2 ∨ 3 * R < r ∨ s < S / 2 ∨ 3 * S < s) → g c d n r s = 0) →
          (let g₅ : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℂ :=
             fun j₅ c d n r s => iteratedDeriv j₅ (fun s' => g c d n r s') s;
           let g₄ : ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℂ :=
             fun j₄ j₅ c d n r s => iteratedDeriv j₄ (fun r' => g₅ j₅ c d n r' s) r;
           let g₃ : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℂ :=
             fun j₃ j₄ j₅ c d n r s => iteratedDeriv j₃ (fun n' => g₄ j₄ j₅ c d n' r s) n;
           let g₂ : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℂ :=
             fun j₂ j₃ j₄ j₅ c d n r s => iteratedDeriv j₂ (fun d' => g₃ j₃ j₄ j₅ c d' n r s) d;
           let g₁ : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℂ :=
             fun j₁ j₂ j₃ j₄ j₅ c d n r s => iteratedDeriv j₁ (fun c' => g₂ j₂ j₃ j₄ j₅ c' d n r s) c;
           (∀ j₅ c d n r, Differentiable ℝ (fun s => g₅ j₅ c d n r s)) ∧
           (∀ j₄ j₅ c d n s, Differentiable ℝ (fun r => g₄ j₄ j₅ c d n r s)) ∧
           (∀ j₃ j₄ j₅ c d r s, Differentiable ℝ (fun n => g₃ j₃ j₄ j₅ c d n r s)) ∧
           (∀ j₂ j₃ j₄ j₅ c n r s, Differentiable ℝ (fun d => g₂ j₂ j₃ j₄ j₅ c d n r s)) ∧
           (∀ j₁ j₂ j₃ j₄ j₅ d n r s, Differentiable ℝ (fun c => g₁ j₁ j₂ j₃ j₄ j₅ c d n r s)) ∧
           (∀ j₁ j₂ j₃ j₄ j₅,
             Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
               g₁ j₁ j₂ j₃ j₄ j₅ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) ∧
             ∀ c d n r s : ℝ,
               ‖g₁ j₁ j₂ j₃ j₄ j₅ c d n r s‖ ≤
                 B (j₁ + j₂ + j₃ + j₄ + j₅) *
                   (C ^ (-(j₁ : ℝ))) * (D ^ (-(j₂ : ℝ))) *
                   (N ^ (-(j₃ : ℝ))) * (R ^ (-(j₄ : ℝ))) * (S ^ (-(j₅ : ℝ))))) →
          ‖∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c : ℕ => c % q₀ = c₀ % q₀),
            ∑ d ∈ (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d : ℕ => d % q₀ = d₀ % q₀),
              ∑ r ∈ Finset.Ioc ⌊R⌋₊ ⌊2 * R⌋₊,
                ∑ s ∈ (Finset.Ioc ⌊S⌋₊ ⌊2 * S⌋₊).filter
                  (fun s : ℕ => Nat.Coprime (q₀ * r * d) (s * c)),
                  (let m_sc : ℕ := s * c;
                   let rd_val : ℕ := r * d;
                   let inv_rd : ℤ := (ZMod.val ((rd_val : ZMod m_sc)⁻¹) : ℕ);
                   ∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
                     b n r s * g (c : ℝ) (d : ℝ) (n : ℝ) (r : ℝ) (s : ℝ) *
                       Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                         (((a * (n : ℤ) * inv_rd : ℤ) : ℂ) / (m_sc : ℂ))))‖ ≤
          C_abl * ((((Int.natAbs a : ℝ) * (q₀ : ℝ) * C * D * N * R * S)) ^ ε) *
            ((q₀ : ℝ) ^ ((3 : ℝ) / 2)) *
            Real.sqrt (
              (((Int.natAbs a : ℝ) ^ ((7 : ℝ) / 32)) * ((q₀ : ℝ) ^ 2) *
                ∑ npp ∈ (Finset.Icc 1 ⌊N⌋₊).filter
                  (fun npp : ℕ => ∀ p : ℕ, p.Prime → p ∣ npp → p ∣ Int.natAbs a),
                  ((npp : ℝ) ^ ((7 : ℝ) / 32)) *
                    (C * S * (R * S + N / (npp : ℝ)) * (C + R * D) +
                      (Int.natAbs a : ℝ) * S * N * R) *
                    ∑ np ∈ (Finset.Icc 1 ⌊N / (npp : ℝ)⌋₊).filter
                      (fun np : ℕ => Nat.Coprime np (Int.natAbs a)),
                      ∑ r ∈ Finset.Ioc ⌊R⌋₊ ⌊2 * R⌋₊,
                        ∑ s ∈ Finset.Ioc ⌊S⌋₊ ⌊2 * S⌋₊,
                          ‖b (np * npp) r s‖ ^ 2) +
              ((q₀ : ℝ) * (C ^ 2 * D * S * Real.sqrt (R * (R * S + N)) + D ^ 2 * N * R) *
                ∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
                  ∑ r ∈ Finset.Ioc ⌊R⌋₊ ⌊2 * R⌋₊,
                    ∑ s ∈ Finset.Ioc ⌊S⌋₊ ⌊2 * S⌋₊,
                      ‖b n r s‖ ^ 2)))

theorem checked_sector : Claim Sector := by
  intro ε he W hw
  obtain ⟨K,hK,h⟩ := sector_uniform he hw
  refine ⟨K,hK,?_⟩
  intro C D N R S a k u v hc hd hn hr hs ha hk _ hp b g _ hbox hg
  change ‖printed C D N R S a k u v b g‖ ≤ K * (scale C D N R S a k)^ε *
    (k:ℝ)^((3:ℝ)/2) * Real.sqrt (printedSize C D N R S a k b)
  rw [printed_eq,printedSize_eq]
  exact @h C D N R S a k u v b g ⟨hc,hd,hn,hr,hs,ha,hk⟩ hp hbox hg

theorem long_D_case : Claim (fun C D _ _ S _ _ => C^3*S^2 ≤ D^2) := by
  intro ε he W hw
  obtain ⟨K,hK,h⟩ := checked_sector ε he W hw
  refine ⟨K,hK,?_⟩
  intro C D N R S a k u v hc hd hn hr hs ha hk hcop hp
  exact h C D N R S a k u v hc hd hn hr hs ha hk hcop
    (long_d ⟨hc,hd,hn,hr,hs,ha,hk⟩ hp)

end
end MovingKloosterman

/-! ### First -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

def First : Prop :=
  letI := Classical.propDecidable;
  (∀ (ε : ℝ), 0 < ε →
    ∀ (B : ℕ → ℝ), (∀ j : ℕ, 0 < B j) →
    ∃ C_abl : ℝ, 0 < C_abl ∧
      ∀ (C D N R S : ℝ) (a : ℤ) (q₀ c₀ d₀ : ℕ),
        1 ≤ C → 1 ≤ D → 1 ≤ N → 1 ≤ R → 1 ≤ S →
        a ≠ 0 → 1 ≤ q₀ → Nat.Coprime (c₀ * d₀) q₀ →
        ∀ (b : ℕ → ℕ → ℕ → ℂ) (g : ℝ → ℝ → ℝ → ℝ → ℝ → ℂ),
          (∀ n r s : ℕ,
            (¬(1 ≤ n ∧ (n : ℝ) ≤ N ∧ R < (r : ℝ) ∧ (r : ℝ) ≤ 2 * R ∧
               S < (s : ℝ) ∧ (s : ℝ) ≤ 2 * S)) → b n r s = 0) →
          (∀ c d n r s : ℝ,
            (c ≤ C ∨ 2 * C < c ∨ d ≤ D ∨ 2 * D < d ∨
             n < (1 : ℝ) / 2 ∨ 2 * N + 1 < n ∨
             r < R / 2 ∨ 3 * R < r ∨ s < S / 2 ∨ 3 * S < s) → g c d n r s = 0) →
          (let g₅ : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℂ :=
             fun j₅ c d n r s => iteratedDeriv j₅ (fun s' => g c d n r s') s;
           let g₄ : ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℂ :=
             fun j₄ j₅ c d n r s => iteratedDeriv j₄ (fun r' => g₅ j₅ c d n r' s) r;
           let g₃ : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℂ :=
             fun j₃ j₄ j₅ c d n r s => iteratedDeriv j₃ (fun n' => g₄ j₄ j₅ c d n' r s) n;
           let g₂ : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℂ :=
             fun j₂ j₃ j₄ j₅ c d n r s => iteratedDeriv j₂ (fun d' => g₃ j₃ j₄ j₅ c d' n r s) d;
           let g₁ : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℂ :=
             fun j₁ j₂ j₃ j₄ j₅ c d n r s => iteratedDeriv j₁ (fun c' => g₂ j₂ j₃ j₄ j₅ c' d n r s) c;
           (∀ j₅ c d n r, Differentiable ℝ (fun s => g₅ j₅ c d n r s)) ∧
           (∀ j₄ j₅ c d n s, Differentiable ℝ (fun r => g₄ j₄ j₅ c d n r s)) ∧
           (∀ j₃ j₄ j₅ c d r s, Differentiable ℝ (fun n => g₃ j₃ j₄ j₅ c d n r s)) ∧
           (∀ j₂ j₃ j₄ j₅ c n r s, Differentiable ℝ (fun d => g₂ j₂ j₃ j₄ j₅ c d n r s)) ∧
           (∀ j₁ j₂ j₃ j₄ j₅ d n r s, Differentiable ℝ (fun c => g₁ j₁ j₂ j₃ j₄ j₅ c d n r s)) ∧
           (∀ j₁ j₂ j₃ j₄ j₅,
             Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
               g₁ j₁ j₂ j₃ j₄ j₅ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) ∧
             ∀ c d n r s : ℝ,
               ‖g₁ j₁ j₂ j₃ j₄ j₅ c d n r s‖ ≤
                 B (j₁ + j₂ + j₃ + j₄ + j₅) *
                   (C ^ (-(j₁ : ℝ))) * (D ^ (-(j₂ : ℝ))) *
                   (N ^ (-(j₃ : ℝ))) * (R ^ (-(j₄ : ℝ))) * (S ^ (-(j₅ : ℝ))))) →
          ‖∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c : ℕ => c % q₀ = c₀ % q₀),
            ∑ d ∈ (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d : ℕ => d % q₀ = d₀ % q₀),
              ∑ r ∈ Finset.Ioc ⌊R⌋₊ ⌊2 * R⌋₊,
                ∑ s ∈ (Finset.Ioc ⌊S⌋₊ ⌊2 * S⌋₊).filter
                  (fun s : ℕ => Nat.Coprime (q₀ * r * d) (s * c)),
                  (let m_sc : ℕ := s * c;
                   let rd_val : ℕ := r * d;
                   let inv_rd : ℤ := (ZMod.val ((rd_val : ZMod m_sc)⁻¹) : ℕ);
                   ∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
                     b n r s * g (c : ℝ) (d : ℝ) (n : ℝ) (r : ℝ) (s : ℝ) *
                       Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                         (((a * (n : ℤ) * inv_rd : ℤ) : ℂ) / (m_sc : ℂ))))‖ ≤
          C_abl * ((((Int.natAbs a : ℝ) * (q₀ : ℝ) * C * D * N * R * S)) ^ ε) *
            ((q₀ : ℝ) ^ ((3 : ℝ) / 2)) *
            Real.sqrt (
              (((Int.natAbs a : ℝ) ^ ((7 : ℝ) / 32)) * ((q₀ : ℝ) ^ 2) *
                ∑ npp ∈ (Finset.Icc 1 ⌊N⌋₊).filter
                  (fun npp : ℕ => ∀ p : ℕ, p.Prime → p ∣ npp → p ∣ Int.natAbs a),
                  ((npp : ℝ) ^ ((7 : ℝ) / 32)) *
                    (C * S * (R * S + N / (npp : ℝ)) * (C + R * D) +
                      (Int.natAbs a : ℝ) * S * N * R) *
                    ∑ np ∈ (Finset.Icc 1 ⌊N / (npp : ℝ)⌋₊).filter
                      (fun np : ℕ => Nat.Coprime np (Int.natAbs a)),
                      ∑ r ∈ Finset.Ioc ⌊R⌋₊ ⌊2 * R⌋₊,
                        ∑ s ∈ Finset.Ioc ⌊S⌋₊ ⌊2 * S⌋₊,
                          ‖b (np * npp) r s‖ ^ 2) +
              ((q₀ : ℝ) * (C ^ 2 * D * S * Real.sqrt (R * (R * S + N)) + D ^ 2 * N * R) *
                ∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
                  ∑ r ∈ Finset.Ioc ⌊R⌋₊ ⌊2 * R⌋₊,
                    ∑ s ∈ Finset.Ioc ⌊S⌋₊ ⌊2 * S⌋₊,
                      ‖b n r s‖ ^ 2)))

def Outside (C D N R S : ℝ) (a : ℤ) (k : ℕ) : Prop :=
  4 * budget C D N R S a k < envelope C D N R S k

lemma raise_const {H : ℝ} (h : H ≤ K)
    (C D N R S : ℝ) (a : ℤ) (k : ℕ) (b : Coef) (ε : ℝ)
    (e : Params C D N R S a k) :
    H * (scale C D N R S a k)^ε * (k:ℝ)^((3:ℝ)/2) * Real.sqrt (printedSize C D N R S a k b)
    ≤ K * (scale C D N R S a k)^ε * (k:ℝ)^((3:ℝ)/2) * Real.sqrt (printedSize C D N R S a k b) := by
  have hz := e.scale_lower.1
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)) (Real.sqrt_nonneg _)

theorem outside_iff : First ↔ Claim Outside := by
  constructor
  · intro h ε he W hw
    obtain ⟨K,hK,h⟩ := h ε he W hw
    exact ⟨K,hK,fun C D N R S a k u v hc hd hn hr hs ha hk hcop _ =>
      h C D N R S a k u v hc hd hn hr hs ha hk hcop⟩
  · intro h ε he W hw
    obtain ⟨H,hH,h⟩ := h ε he W hw
    obtain ⟨K,hK,h'⟩ := checked_sector ε he W hw
    refine ⟨max K H,hK.trans_le (le_max_left ..),?_⟩
    intro C D N R S a k u v hc hd hn hr hs ha hk hcop b g hb hbox hg
    have e : Params C D N R S a k := ⟨hc,hd,hn,hr,hs,ha,hk⟩
    rcases le_or_gt (envelope C D N R S k) (4 * budget C D N R S a k) with hp|hp
    · exact (h' C D N R S a k u v hc hd hn hr hs ha hk hcop hp b g hb hbox hg).trans
        (raise_const (le_max_left ..) C D N R S a k b ε e)
    · exact (h C D N R S a k u v hc hd hn hr hs ha hk hcop hp b g hb hbox hg).trans
        (raise_const (le_max_right ..) C D N R S a k b ε e)

end
end MovingKloosterman

/-! ### PartClaim -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {b z : Coef} {δ : ℝ}

abbrev BlockRegion := ℝ → ℝ → ℝ → ℝ → ℝ → ℤ → ℕ → ℕ → Prop

def Blocks (P : BlockRegion) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ W : ℕ → ℝ, (∀ j, 0 < W j) →
  ∃ K : ℝ, 0 < K ∧ ∀ {C D N R S : ℝ} {a : ℤ} {k u v d : ℕ} {g : Weight},
    Params C D N R S a k → (u*v).Coprime k → d ∈ partA N a.natAbs →
    P C D N R S a k d → OnBox C D N R S g → Smooth C D N R S W g →
    mass N R S a.natAbs d (kernel C D a k u v g) ≤
      (K * (scale C D N R S a k)^ε)^2 * prize C D N R S a k d

def allParts (P : Region) : BlockRegion := fun C D N R S a k _ => P C D N R S a k

lemma part_scale (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {C D N R S : ℝ} {a : ℤ} {k : ℕ},
     Params C D N R S a k →
     ((partA N a.natAbs).card:ℝ) ≤ K * (scale C D N R S a k)^ε := by
  obtain ⟨L,hL,hb⟩ := part_tiny he
  refine ⟨L*4^ε,by positivity,?_⟩
  intro C D N R S a k e
  have ha := Int.natAbs_pos.mpr e.ha
  have hn := zero_le_one.trans e.hn
  have hz := zero_le_one.trans e.scale_lower.1
  rw [mul_assoc,←Real.mul_rpow (by norm_num) hz]
  exact (hb _ ha N e.hn).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) e.scale_lower.2.2 he.le) hL.le)

theorem claim_of_blocks {P : Region} (hp : Blocks (allParts P)) : Claim P := by
  intro ε he W hw
  obtain ⟨K,hK,h⟩ := hp _ (half_pos he) W hw
  obtain ⟨L,hL,h'⟩ := part_scale (half_pos he)
  refine ⟨L*K,by positivity,?_⟩
  intro C D N R S a k u v hc hd hn hr hs ha hk hcop hh b g _ hbox hg
  change ‖printed C D N R S a k u v b g‖ ≤ L*K * (scale C D N R S a k)^ε *
    (k:ℝ)^((3:ℝ)/2) * Real.sqrt (printedSize C D N R S a k b)
  rw [printed_eq,printedSize_eq,mul_assoc _ ((k:ℝ)^((3:ℝ)/2))]
  have e : Params C D N R S a k := ⟨hc,hd,hn,hr,hs,ha,hk⟩
  have hz := zero_lt_one.trans_le e.scale_lower.1
  refine (all_control (u:=u) (v:=v) (g:=g) e
    (by positivity : 0 ≤ K * (scale C D N R S a k)^(ε/2))
    (fun d hd' => h e hcop hd' hh hbox hg) b).trans ?_
  apply mul_le_mul_of_nonneg_right _ rootSize_nn
  refine (mul_le_mul_of_nonneg_right (h' e) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,←Real.rpow_add hz,add_halves]


end
end MovingKloosterman

/-! ### PartProbe -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {b z : Coef} {δ : ℝ}

def probe (N R S : ℝ) (h d : ℕ) (z : Coef) : Coef := fun n r s =>
  if (∃ m ∈ partB N h d, m*d=n) ∧ r ∈ band R ∧ s ∈ band S
  then (starRingEnd ℂ) (z n r s) else 0

lemma probe_box (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs) (z : Coef) :
    ∀ n r s : ℕ,
    (¬(1 ≤ n ∧ (n:ℝ) ≤ N ∧ R < (r:ℝ) ∧ (r:ℝ) ≤ 2*R ∧ S < (s:ℝ) ∧ (s:ℝ) ≤ 2*S)) →
    probe N R S a.natAbs d z n r s = 0 := by
  intro n r s h
  apply ite_eq_right
  rintro ⟨⟨i,hi,rfl⟩,hr,hs⟩
  obtain ⟨_,_,hN,hR,hS,_⟩ := e.basic
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (part_product hN hd hi)
  have h₃ := band_range hR hr
  exact h ⟨h₁,(Nat.cast_le.mpr h₂).trans (Nat.floor_le hN.le),h₃.1,h₃.2,band_range hS hs⟩

lemma probe_hit (hi : i ∈ partB N h d) (hr : r ∈ band R) (hs : s ∈ band S)
    (z : Coef) :
    probe N R S h d z (i*d) r s = (starRingEnd ℂ) (z (i*d) r s) :=
  ite_eq_left ⟨⟨i,hi,rfl⟩,hr,hs⟩

lemma probe_miss (hd : d ∈ partA N h) (hl : l ∈ partA N h)
    (hi : i ∈ partB N h l) (hne : l ≠ d) (z : Coef) (r s : ℕ) :
    probe N R S h d z (i*l) r s = 0 := by
  apply ite_eq_right
  rintro ⟨⟨m,hm,he⟩,_⟩
  exact hne (part_unique hl hi hd hm he.symm).1

lemma probe_mass (N R S : ℝ) (h d : ℕ) (z : Coef) :
    mass N R S h d (probe N R S h d z) = mass N R S h d z := by
  refine sum_congr rfl fun i hi => sum_congr rfl fun r hr => sum_congr rfl fun s hs => ?_
  rw [probe_hit hi hr hs,Complex.norm_conj]

lemma probe_scalar (N R S : ℝ) (h d : ℕ) (z : Coef) :
    pairSum N R S h d (probe N R S h d z) z = ↑(mass N R S h d z) := by
  simp only [mass,slice,Complex.ofReal_sum,Complex.ofReal_pow]
  refine sum_congr rfl fun i hi => sum_congr rfl fun r hr => sum_congr rfl fun s hs => ?_
  rw [probe_hit hi hr hs,Complex.conj_mul']


end
end MovingKloosterman

/-! ### PartDual -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {b z : Coef} {δ : ℝ}

lemma probe_square (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs) (z : Coef) :
    (rootSize C D N R S a k (probe N R S a.natAbs d z))^2 =
    prize C D N R S a k d * mass N R S a.natAbs d z := by
  rw [prize_sum e,sum_eq_single_of_mem d hd]
  · rw [probe_mass]
  intro l hl hne
  rw [show mass N R S a.natAbs l (probe N R S a.natAbs d z) = 0 from ?_,mul_zero]
  exact sum_eq_zero fun i hi => sum_eq_zero fun r _ => sum_eq_zero fun s _ =>
    by rw [probe_miss hd hl hi hne,norm_zero,zero_pow (by decide : 2 ≠ 0)]

lemma probe_raw (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs) (u v : ℕ) (g : Weight) :
    ‖raw C D N R S a k u v (probe N R S a.natAbs d (kernel C D a k u v g)) g‖ =
    mass N R S a.natAbs d (kernel C D a k u v g) := by
  rw [raw_parts (zero_lt_one.trans_le e.hn),sum_eq_single_of_mem d hd]
  · rw [probe_scalar, Complex.norm_real,Real.norm_of_nonneg mass_nn]
  intro l hl hne
  exact sum_eq_zero fun i hi => sum_eq_zero fun r _ => sum_eq_zero fun s _ =>
    by rw [probe_miss hd hl hi hne,zero_mul]

lemma infer_mass (hp : 0 ≤ B) (hx : 0 ≤ X) (hb : X ≤ T*Y) (hy : Y^2 = B*X) :
    X ≤ T^2 * B := by
  have hh := pow_le_pow_left₀ hx hb 2
  rw [mul_pow,hy,←mul_assoc,sq X] at hh
  rcases hx.eq_or_lt with hx|hx
  · subst X
    positivity
  exact le_of_mul_le_mul_right hh hx



end
end MovingKloosterman

/-! ### Original05 -/

/- Adapted and regrouped from the MovingKloosterman proofs in the shared
   Goldbach development gb_gwx_bfi_kloosterman_acct1. -/

/-! ### PartIff -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {b z : Coef} {δ : ℝ}

variable {P : Region} {U₀ V : BlockRegion}

theorem blocks_of_claim (hp : Claim P) : Blocks (allParts P) := by
  intro ε he W hw
  obtain ⟨K,hK,h⟩ := hp ε he W hw
  refine ⟨K,hK,?_⟩
  intro C D N R S a k u v d g e hcop hd hh hbox hg
  let b := probe N R S a.natAbs d (kernel C D a k u v g)
  have hu := h C D N R S a k u v e.hc e.hd e.hn e.hr e.hs e.ha e.hk hcop hh b g
    (probe_box e hd _) hbox hg
  change ‖printed C D N R S a k u v b g‖ ≤ K * (scale C D N R S a k)^ε *
    (k:ℝ)^((3:ℝ)/2) * Real.sqrt (printedSize C D N R S a k b) at hu
  rw [printed_eq,printedSize_eq,mul_assoc _ ((k:ℝ)^((3:ℝ)/2))] at hu
  unfold b at hu
  rw [probe_raw e hd] at hu
  exact infer_mass (prize_nn e d) mass_nn hu (probe_square e hd _)

theorem claim_iff_blocks (P : Region) : Claim P ↔ Blocks (allParts P) :=
  ⟨blocks_of_claim,claim_of_blocks⟩

lemma Blocks.restrict (h : Blocks U₀) (imp : ∀ {C D N R S a k d},
    Params C D N R S a k → d ∈ partA N a.natAbs → V C D N R S a k d → U₀ C D N R S a k d) :
    Blocks V := by
  intro ε he W hw
  obtain ⟨K,hK,hh⟩ := h ε he W hw
  exact ⟨K,hK,fun e hc hd hp => hh e hc hd (imp e hd hp)⟩

lemma Blocks.join (h : Blocks U₀) (h' : Blocks V) :
    Blocks (fun C D N R S a k d => U₀ C D N R S a k d ∨ V C D N R S a k d) := by
  intro ε he W hw
  obtain ⟨K,hK,hh⟩ := h ε he W hw
  obtain ⟨L,hL,hh'⟩ := h' ε he W hw
  refine ⟨max K L,hK.trans_le (le_max_left ..),?_⟩
  intro C D N R S a k u v d g e hcop hd hs hbox hg
  have hz := zero_lt_one.trans_le e.scale_lower.1
  rcases hs with hp | hp
  · exact (hh e hcop hd hp hbox hg).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)) 2) (prize_nn e d))
  · exact (hh' e hcop hd hp hbox hg).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) 2) (prize_nn e d))


end
end MovingKloosterman

/-! ### ReversePhase -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


variable {b : ℕ × ℕ}

def tilted (C : ℝ) (a : ℤ) (r s : ℕ) (b : ℕ × ℕ) :=
  if C < (b.2:ℝ) then (a:ℝ)/((↑(r*b.1):ℝ)*↑(s*b.2)) else 0

def flipped (C D : ℝ) (k u v r s l : ℕ) (g : Weight) (n : ℕ) (b : ℕ × ℕ) :=
  if b.swap ∈ pairs C D k u v r s then entry g r s l n b.swap else 0

lemma rev_mem (hb : b ∈ pairs C D k u v r s) (hd : D < b.2) :
    b.swap ∈ pairs D C 1 0 0 s r := by
  obtain ⟨hc,hb',hcop⟩ := pairs_mem hb
  have hd' : b.2 ∈ residue 1 0 D := mem_filter.mpr ⟨(mem_filter.mp hb').1,by omega⟩
  have hc' : b.1 ∈ residue 1 0 C := mem_filter.mpr ⟨active_sub k u C hc,by omega⟩
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hd',hd⟩,hc'⟩,
    by simpa using hcop.symm⟩

lemma rev_phase (hb : b ∈ pairs C D k u v r s)
    (hr : 0 < r) (hs : 0 < s) (a : ℤ) (l n : ℕ) :
    eC (n*freq (a*l) r s b) =
      eC (n*(freq (-a*l) s r b.swap + tilted C (a*l) r s b.swap)) := by
  have hd : 1 ≤ b.2 := (mem_Icc.mp (mem_filter.mp (pairs_mem hb).2.1).1).1
  have hc := (mem_filter.mp (pairs_mem hb).1).2
  rw [mul_add,eC_add,←osc_freq a,←osc_freq (-a)]
  unfold osc
  rw [eC_reciprocity_two _ (Nat.mul_pos hr hd) (Nat.mul_pos hs (pairs_pos hb))
    (pairs_mem hb).2.2]
  rw [tilted,ite_eq_left (show C < (b.swap.2:ℝ) from hc)]
  simp only [neg_mul,Prod.fst_swap,Prod.snd_swap]
  congr 1
  push_cast
  ring_nf

end
end MovingKloosterman

/-! ### ReverseStep -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


lemma increment_sq (z : ι → ℝ) (F : ℕ → ι → ℂ) (I : Finset ι) (U : ℕ) :
    (∑ n ∈ range (U+1), ‖∑ i ∈ I, F n i * eC (n*z i)‖^2) ≤
    2 * (∑ n ∈ range (U+1), ‖∑ i ∈ I, F 0 i * eC (n*z i)‖^2) +
    2 * ((U:ℝ) * ∑ u ∈ range U, ∑ n ∈ range (U+1),
      ‖∑ i ∈ I, (F (u+1) i - F u i) * eC (n*z i)‖^2) := by
  rw [sum_comm (s:=range U),mul_sum (s:=range (U+1)),mul_sum (s:=range (U+1))]
  rw [mul_sum,←sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  let x := ∑ i ∈ I, F 0 i * eC (n*z i)
  let y (u : ℕ) := ∑ i ∈ I, (F (u+1) i - F u i) * eC (n*z i)
  have hy := partial_sq y (show n ≤ U from Nat.le_of_lt_succ (mem_range.mp hn))
  have he : (∑ i ∈ I, F n i * eC (n*z i)) = x + ∑ u ∈ range n, y u := by
    dsimp only [x,y]
    rw [sum_comm (s:=range n),←sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [←sum_mul,sum_range_sub (fun j => F j i),←add_mul,add_sub_cancel]
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  change (‖x‖ + ‖∑ u ∈ range n, y u‖)^2 ≤ 2 * ‖x‖^2 + 2 * ((U:ℝ) * ∑ u ∈ range U, ‖y u‖^2)
  nlinarith [sq_nonneg (‖x‖ - ‖∑ u ∈ range n, y u‖)]

lemma ce_step (w : ℝ) (n : ℕ) :
    ‖eC ((↑(n+1):ℝ)*w) - eC (n*w)‖ ≤ 8 * |w| := by
  refine (norm_eC_sub_le ..).trans ?_
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_sub_cancel_left]
  gcongr
  linarith [Real.pi_lt_four]

end
end MovingKloosterman

/-! ### ReverseBlock -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


lemma near_short (hδ : 0 < δ) (hs : separated I z δ)
    (hw : ∀ i ∈ I, |w i| ≤ K) (hf : ∀ i ∈ I, ‖f i‖ ≤ B)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hU : U*K ≤ 1) :
    (∑ n ∈ range (U+1), ‖∑ i ∈ I, f i * eC (n*(z i + w i))‖^2) ≤
      130 * (((U:ℝ)+1+1/δ) * (B^2 * load I z)) := by
  let G (n : ℕ) (i : ι) := f i * eC (n*w i)
  have he (n : ℕ) (i : ι) : f i * eC (n*(z i+w i)) = G n i * eC (n*z i) := by
    rw [mul_add,eC_add]; unfold G;ring
  have hh (i : ι) (hi : i ∈ I) : ‖G 0 i‖ ≤ B := by
    simp only [G,norm_mul,norm_eC,mul_one];exact hf i hi
  have hd (u : ℕ) (i : ι) (hi : i ∈ I) : ‖G (u+1) i-G u i‖ ≤ B*(8*K) := by
    rw [show G (u+1) i-G u i = f i *
      (eC ((↑(u+1):ℝ)*w i)-eC (u*w i)) by unfold G;ring,norm_mul]
    exact mul_le_mul (hf i hi) ((ce_step ..).trans (by gcongr;exact hw i hi)) (norm_nonneg _) hB
  simp_rw [he]
  refine (increment_sq z G I U).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (column_fixed hδ hs hh _) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sum_le_sum (fun i _ => column_fixed hδ hs (hd i) (U+1))) (Nat.cast_nonneg _))
      (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have hL : 0 ≤ load I z := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h := pow_le_pow_left₀ (by positivity) hU 2
  have ha := mul_le_mul_of_nonneg_right h (show 0 ≤ 128 * (((U:ℝ)+1+1/δ) * (B^2 * load I z)) by positivity)
  linarith only [ha]

lemma near_shift (hδ : 0 < δ) (hs : separated I z δ)
    (hw : ∀ i ∈ I, |w i| ≤ K) (hf : ∀ i ∈ I, ‖f i‖ ≤ B)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hU : U*K ≤ 1) (j : ℕ) :
    (∑ n ∈ range (U+1), ‖∑ i ∈ I, f i * eC (↑(j+n)*(z i + w i))‖^2) ≤
      130 * (((U:ℝ)+1+1/δ) * (B^2 * load I z)) := by
  conv_lhs => simp only [Nat.cast_add,add_mul,eC_add,←mul_assoc]
  apply near_short hδ hs hw _ hB hK hU
  intro i hi
  simpa only [norm_mul,norm_eC,mul_one] using hf i hi

end
end MovingKloosterman

/-! ### ReverseChunks -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


lemma chunk_cover (G : ℕ → ℝ) (hg : ∀ n, 0 ≤ G n) (hm : m ≤ h*(U+1))
    (hc : ∀ j, ∑ n ∈ range (U+1), G (j+n) ≤ X) :
    ∑ n ∈ range m, G n ≤ (↑h:ℝ)*X := by
  refine (sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun i _ _ => hg i)).trans ?_
  clear hm
  induction h with
  | zero => simp
  | succ v ih =>
    rw [Nat.succ_mul,sum_range_add,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih (hc _)

lemma chunk_sizes (hX : 0 < X) (hK : 0 ≤ K) (hδ : 0 < δ) (hR : 1+K*X ≤ R) :
    ∃ H U : ℕ, ⌊X⌋₊ + 1 ≤ H*(U+1) ∧ (U:ℝ)*K ≤ 1 ∧
        (H:ℝ)*(U+1+1/δ) ≤ 2*(X+R*(1+1/δ)) := by
  have hR' : 1 ≤ R := (le_add_of_nonneg_right (by positivity)).trans hR
  have hr := one_pos.trans_le hR'
  let U := ⌊X/R⌋₊
  let H := ⌈R⌉₊
  have hu : (U:ℝ)*R ≤ X := (le_div_iff₀ hr).mp (Nat.floor_le (by positivity))
  have ht : X < (U+1:ℝ)*R := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)
  have hh : R ≤ (H:ℝ) := Nat.le_ceil _
  have hb : (H:ℝ) ≤ 2*R := by unfold H; linarith [Nat.ceil_lt_add_one hr.le]
  refine ⟨H,U,?_,?_,?_⟩
  · have h := (Nat.floor_le hX.le).trans_lt (ht.trans_le (mul_le_mul_of_nonneg_left hh (by positivity)))
    rw [mul_comm] at h
    apply Nat.succ_le_of_lt
    exact_mod_cast h
  · apply le_of_mul_le_mul_right _ hX
    rw [mul_assoc,one_mul]
    exact (mul_le_mul_of_nonneg_left (show K*X ≤ R by linarith) (Nat.cast_nonneg _)).trans hu
  · refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (U:ℝ)+1+1/δ)).trans ?_
    linarith only [hu]

end
end MovingKloosterman

/-! ### ReverseSieve -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


theorem near_fixed (hδ : 0 < δ) (hs : separated I z δ)
    (hw : ∀ i ∈ I, |w i| ≤ K) (hf : ∀ i ∈ I, ‖f i‖ ≤ B)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hX : 0 < X) (hR : 1+K*X ≤ R) :
    (∑ n ∈ range (⌊X⌋₊+1), ‖∑ i ∈ I, f i * eC (n*(z i+w i))‖^2) ≤
      260 * (X+R*(1+1/δ)) * (B^2 * load I z) := by
  obtain ⟨H,U,hm,hu,hc⟩ := chunk_sizes hX hK hδ hR
  have hL : 0 ≤ load I z := sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine (chunk_cover (fun n : ℕ => ‖∑ i ∈ I, f i * eC (n*(z i+w i))‖^2) (fun _ => sq_nonneg _) hm
    (near_shift hδ hs hw hf hB hK hu)).trans ?_
  have h := mul_le_mul_of_nonneg_right hc (show 0 ≤ 130 * (B^2 * load I z) by positivity)
  convert h using 1 <;> ring

theorem near_move (hδ : 0 < δ) (hs : separated I z δ)
    (hw : ∀ i ∈ I, |w i| ≤ K) (hf : ∀ i ∈ I, F 0 i = 0)
    (hb : ∀ u i, i ∈ I → ‖F (u+1) i - F u i‖ ≤ B/X)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hX : 0 < X) (hR : 1+K*X ≤ R) :
    (∑ n ∈ small X, ‖∑ i ∈ I, F n i * eC (n*(z i+w i))‖^2) ≤
      260 * (X+R*(1+1/δ)) * (B^2 * load I z) := by
  have hu := Nat.floor_le hX.le
  have hr := (show 0 ≤ 1 + K*X by positivity).trans hR
  have hl : 0 ≤ load I z := sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine (column_telescope_sq hf (fun i => z i + w i) ⌊X⌋₊).trans ?_
  have h (u : ℕ) := near_fixed hδ hs hw (f:=fun i => F (u+1) i - F u i)
    (hb u) (by positivity) hK hX hR
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun u _ => h u)) (Nat.cast_nonneg _)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  refine (mul_le_mul hu (mul_le_mul_of_nonneg_right hu (by positivity))
    (by positivity) hX.le).trans_eq ?_
  field_simp

end
end MovingKloosterman

/-! ### ReverseKernel -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


theorem rev_kernel (hr : 0 < r) (hs : 0 < s) (hbox : OnBox C D N R S g)
    (a : ℤ) (k u v n l : ℕ) :
    indexed l (kernel C D a k u v g) n r s =
    ∑ b ∈ pairs D C 1 0 0 s r, flipped C D k u v r s l g n b *
      eC (n*(freq (-a*l) s r b + tilted C (a*l) r s b)) := by
  rw [indexed,kernel_pairs hbox]
  let P := pairs C D k u v r s
  let Q := pairs D C 1 0 0 s r
  rw [←sum_subset (filter_subset (fun b => D < (b.2:ℝ)) P)
    (f:=fun b => entry g r s l n b * eC (n*freq (a*l) r s b)) (by
      intro b hb hh
      have h : (b.2:ℝ) ≤ D := le_of_not_gt (fun h => hh (mem_filter.mpr ⟨hb,h⟩))
      rw [entry,hbox _ _ _ _ _ (.inr (.inr (.inl h))),zero_mul])]
  have hh : (P.filter (fun b => D < (b.2:ℝ))).image Prod.swap =
      Q.filter (fun b => b.swap ∈ P) := by
    ext b
    constructor
    · intro h
      obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      obtain ⟨hb,hd⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨rev_mem hb hd,by simpa using hb⟩
    · intro h
      obtain ⟨hb,h⟩ := mem_filter.mp h
      exact mem_image.mpr ⟨b.swap,mem_filter.mpr ⟨h,(mem_filter.mp (pairs_mem hb).1).2⟩,rfl⟩
  conv_rhs =>
    simp only [flipped,ite_mul,zero_mul,←sum_filter]
    rw [←hh,sum_image (fun i _ j _ he => Prod.swap_injective he)]
  refine sum_congr rfl fun b hb => ?_
  rw [rev_phase (mem_filter.mp hb).1 hr hs]
  rfl

end
end MovingKloosterman

/-! ### ReverseTilt -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type}
  {I : Finset ι} {z w : ι → ℝ} {f : ι → ℂ} {F : ℕ → ι → ℂ}


def turn (C D N R S : ℝ) (a : ℤ) := 1 + (a.natAbs:ℝ)*N/(C*D*R*S)

lemma rev_tilt (e : Params C D N R S a k) (hm : r ∈ band R) (hs : s ∈ band S)
    (l : ℕ) (b : ℕ × ℕ) (hb : b ∈ pairs D C 1 0 0 s r) :
    |tilted C (a*l) r s b| ≤ ((a.natAbs:ℝ)*l)/(C*D*R*S) := by
  obtain ⟨hc,hd,hn,hr,hS,_⟩ := e.basic
  rw [tilted]
  split_ifs with h
  · have h1 := (sc_range hd hr hm (pairs_mem hb).1).1
    have h2 : S*C ≤ (↑(s*b.2):ℝ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul (band_range hS hs).1.le h.le hc.le (by positivity)
    rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ (↑(r*b.1):ℝ)*↑(s*b.2)),
      ←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast,Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact (le_of_eq (by ring)).trans (mul_le_mul h1 h2 (by positivity) (by positivity))
  · rw [abs_zero]; positivity

lemma rev_turn (e : Params C D N R S a k) (hl : l ∈ small N) :
    1 + ((a.natAbs:ℝ)*l)/(C*D*R*S)*(N/l) = turn C D N R S a := by
  have hl' : 0 < l := (mem_Icc.mp hl).1
  obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
  unfold turn
  field_simp

lemma flipped_step (hg : Smooth C D N R S W g) (hw : ∀ j, 0 < W j)
    (k u v r s l n : ℕ) (b : ℕ × ℕ) (hn : 0 < N) :
    ‖flipped C D k u v r s l g (n+1) b - flipped C D k u v r s l g n b‖ ≤ W 1 / (N/l) := by
  unfold flipped
  split_ifs
  · exact hg.stepN .. 
  · rw [sub_zero,norm_zero];have := hw 1;positivity

end
end MovingKloosterman
