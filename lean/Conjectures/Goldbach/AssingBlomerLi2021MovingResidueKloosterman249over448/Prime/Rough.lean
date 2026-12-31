import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1ArchPrep
-- SPDX-License-Identifier: Apache-2.0

/-! ### ShiftSplit -/

/-! Recursive divisor splitting. The successive moduli remain short enough for an elementary progression count. -/

noncomputable section
namespace Bfi47

open Finset MeasureTheory Filter Goldbach.Dyadic2k.HighModulus
open scoped Classical FourierTransform SchwartzMap ContDiff


namespace Shift
open Finset

def low (d n : ℕ) : Prop := d ∣ n ∧ d^2 ≤ n

lemma low_count {H n : ℕ} (hn : 0 < n) (h : n ≤ H^2) :
    n.divisors.card ≤ 2 * ((Icc 1 H).filter (fun d => low d n)).card := by
  let S := (Icc 1 H).filter fun d => low d n
  have hsmall (b c : ℕ) (hb : n = b*c) (hbc : b ≤ c) : b ∈ S := by
    have hp : 0 < b := Nat.pos_of_mul_pos_right (hb ▸ hn : 0 < b*c)
    have hsq : b^2 ≤ n := by rw [hb,sq]; exact Nat.mul_le_mul_left b hbc
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp, by nlinarith⟩,⟨c,hb⟩,hsq⟩
  have hs : n.divisors ⊆ S ∪ S.image (n / ·) := by
    intro d hd
    obtain ⟨t,he⟩ := Nat.dvd_of_mem_divisors hd
    rcases le_total d t with hdt|htd
    · exact mem_union_left _ (hsmall d t he hdt)
    · have ht : 0 < t := Nat.pos_of_mul_pos_left (he ▸ hn : 0 < d*t)
      exact mem_union_right _ (mem_image.mpr
        ⟨t,hsmall t d (he.trans (mul_comm ..)) htd,by rw [he,Nat.mul_div_cancel _ ht]⟩)
  exact (card_le_card hs).trans ((card_union_le ..).trans
    ((add_le_add le_rfl card_image_le).trans_eq (two_mul _).symm))

lemma hyperbola {H n : ℕ} (p : ℕ) (hn : 0 < n) (h : n ≤ H^2) :
    (n.divisors.card:ℝ)^(p+1) ≤
      2 * ∑ d ∈ Icc 1 H, if low d n then
        (d.divisors.card:ℝ)^p * ((n/d).divisors.card:ℝ)^p else 0 := by
  have hc : (n.divisors.card:ℝ) ≤ 2 * (((Icc 1 H).filter (fun d => low d n)).card:ℝ) :=
    by exact_mod_cast low_count hn h
  rw [pow_succ',←sum_filter]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [←nsmul_eq_mul, ←sum_const]
  refine sum_le_sum fun d hd => ?_
  have he := Nat.mul_div_cancel' (mem_filter.mp hd).2.1
  rw [←mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have hl := card_divisors_mul_le d (n/d)
  rw [he] at hl
  exact_mod_cast hl

lemma transmission {N n d H r : ℕ} (h : N^(2*r) ≤ n * H^(2*r)) (hd : low d n) :
    N^r ≤ (n/d)*H^r := by
  have ht := Nat.mul_div_cancel' hd.1
  have hn : n ≤ (n/d)^2 := by
    have hs : d*d ≤ d*(n/d) := by rw [ht,←sq]; exact hd.2
    rcases Nat.eq_zero_or_pos d with h0|hp
    · rw [h0,zero_mul] at ht; omega
    calc n = d*(n/d) := ht.symm
      _ ≤ n/d*(n/d) := Nat.mul_le_mul_right _ (Nat.le_of_mul_le_mul_left hs hp)
      _ = (n/d)^2 := (sq _).symm
  rw [mul_comm 2, pow_mul, pow_mul] at h
  have hs : (N^r)^2 ≤ (n/d*H^r)^2 := by
    rw [mul_pow]; exact h.trans (Nat.mul_le_mul_right _ hn)
  exact (pow_le_pow_iff_left₀ (by simp) (by simp) (by decide : 2 ≠ 0)).mp hs

lemma within {m n N H r : ℕ} (hr : 1 ≤ r) (hn : 0 < n) (hN : m*n=N)
    (h : N^r ≤ n * H^r) : m ≤ H := by
  rw [←hN,mul_pow] at h
  have hh : m^r ≤ H^r := by
    apply Nat.le_of_mul_le_mul_right _ hn
    exact (Nat.mul_le_mul_left _ (Nat.le_self_pow (show r ≠ 0 by omega) _)).trans
      (h.trans_eq (mul_comm ..))
  exact (pow_le_pow_iff_left₀ (by simp) (by simp) (show r ≠ 0 by omega)).mp hh
end Shift
end Bfi47
end

/-! ### ShiftHyperbola -/

/-! A uniform shifted divisor moment via repeated splitting and summation over divisibility classes. -/

noncomputable section
namespace Bfi47

open Finset MeasureTheory Filter Goldbach.Dyadic2k.HighModulus
open scoped Classical FourierTransform SchwartzMap ContDiff


namespace Shift
open Finset

lemma progressions {S : Finset ℕ} {H m : ℕ} {a : ℤ} (hm : 1 ≤ m)
    (h : m ≤ H) (hs : S ⊆ Icc 1 H) (hg : ∀ i ∈ S, m ∣ ((i:ℤ)-a).natAbs) :
    (S.card:ℝ) ≤ 2*H/(m:ℝ) := by
  have hi : S ⊆ (Icc 1 H).filter (fun n : ℕ => ((m:ℤ) ∣ (n:ℤ) - a)) := by
    intro i hi
    exact mem_filter.mpr ⟨hs hi, Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (hg i hi))⟩
  have hb := (card_le_card hi).trans (card_Icc_filter_int_dvd_le _ _ _ _ hm)
  rw [le_div_iff₀ (by positivity : 0 < (m:ℝ))]
  suffices S.card * m ≤ 2*H by exact_mod_cast this
  refine (Nat.mul_le_mul_right _ hb).trans ?_
  rw [Nat.add_mul,one_mul]
  have := Nat.div_mul_le_self (H-1) m
  omega

set_option maxHeartbeats 650000 in
lemma moments (p : ℕ) {H m : ℕ} {a : ℤ} {S : Finset ℕ} {f : ℕ → ℕ}
    (hh : 1 ≤ H) (hm : 1 ≤ m) (hs : S ⊆ Icc 1 H)
    (hf : ∀ i ∈ S, 0 < f i ∧ f i ≤ H^2 ∧ m*f i = ((i:ℤ)-a).natAbs ∧
      ((i:ℤ)-a).natAbs^(2^p) ≤ f i * H^(2^p)) :
    (∑ i ∈ S, ((f i).divisors.card:ℝ)^p) ≤
      2^p * (2*H/(m:ℝ)) * (1+Real.log H)^(2^p-1) := by
  have hn : 0 ≤ Real.log (H:ℝ) := Real.log_nonneg (by exact_mod_cast hh)
  have hl : 0 < 1+Real.log H := by linarith
  induction p generalizing S f m with
  | zero =>
    simp only [pow_zero,Finset.sum_const,nsmul_eq_mul,mul_one,one_mul,tsub_self]
    by_cases h : S.Nonempty
    · obtain ⟨i,hi⟩ := h
      obtain ⟨hfi,_,hi',he⟩ := hf i hi
      exact progressions (a:=a) hm (within (by simp) hfi hi' he) hs
        (fun j hj => ⟨f j,(hf j hj).2.2.1.symm⟩)
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    positivity
  | succ p ih =>
    let L := (1+Real.log H)^(2^p-1)
    have hL : 0 < L := by unfold L; positivity
    let C := 2^p * (2*H/(m:ℝ)) * L
    have hC : 0 < C := by unfold C; positivity
    have he (d : ℕ) (hd : d ∈ Icc 1 H) :
        (∑ i ∈ S, if low d (f i) then (d.divisors.card:ℝ)^p *
          ((f i/d).divisors.card:ℝ)^p else 0) ≤
        C * ((d.divisors.card:ℝ)^p / d) := by
      have hd1 := (mem_Icc.mp hd).1
      rw [←sum_filter, ←Finset.mul_sum]
      let T := S.filter fun i => low d (f i)
      have ht : T ⊆ Icc 1 H := (filter_subset ..).trans hs
      have hi := ih (m:=m*d) (f:=fun i => f i / d) (Nat.mul_pos hm hd1) ht
      have hf' : ∀ i ∈ T, 0 < f i/d ∧ f i/d ≤ H^2 ∧ m*d*(f i/d) = ((i:ℤ)-a).natAbs ∧
          ((i:ℤ)-a).natAbs^(2^p) ≤ f i/d * H^(2^p) := by
        intro i hit
        obtain ⟨his,hlow⟩ := mem_filter.mp hit
        obtain ⟨hfi,hfi',hmg,hp⟩ := hf i his
        rw [pow_succ'] at hp
        exact ⟨Nat.div_pos (Nat.le_of_dvd hfi hlow.1) hd1,
           (Nat.div_le_self ..).trans hfi',
           by rw [mul_assoc,Nat.mul_div_cancel' hlow.1,hmg],
           transmission hp hlow⟩
      refine (mul_le_mul_of_nonneg_left (hi hf') (by positivity : 0 ≤ (d.divisors.card:ℝ)^p)).trans_eq ?_
      simp only [C,L,Nat.cast_mul]
      ring
    calc
      _ ≤ ∑ i ∈ S, 2 * ∑ d ∈ Icc 1 H, if low d (f i) then
            (d.divisors.card:ℝ)^p * ((f i/d).divisors.card:ℝ)^p else 0 :=
          sum_le_sum (fun i hi => hyperbola p (hf i hi).1 (hf i hi).2.1)
      _ ≤ 2 * (C * ∑ d ∈ Icc 1 H, (d.divisors.card:ℝ)^p / d) := by
          rw [←Finset.mul_sum,Finset.sum_comm,Finset.mul_sum (s:=Icc 1 H) (a:=C)]
          exact mul_le_mul_of_nonneg_left (sum_le_sum he) (by norm_num)
      _ ≤ 2 * (C * (1+Real.log H)^(2^p)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (sum_divisors_pow_div_le p H hh) hC.le) (by norm_num)
      _ = _ := by
          have hp : ((2:ℕ)^(p+1)-1) = (2^p-1) + 2^p := by
            have : (0:ℕ) < 2^p := by positivity
            rw [pow_succ]; omega
          rw [hp,pow_add,pow_succ (2:ℝ)]
          dsimp only [C,L]
          ring
end Shift
end Bfi47
end

/-! ### ShiftMoment -/

/-! Uniform short-interval divisor moments through order fourteen, with the same logarithmic exponents. -/

noncomputable section
namespace Bfi47

open Finset MeasureTheory Filter Goldbach.Dyadic2k.HighModulus
open scoped Classical FourierTransform SchwartzMap ContDiff


namespace Shift

lemma overhead {X : ℝ} (hx : Real.exp 1000000 ≤ X) :
    8 ≤ X^((9:ℝ)/1000000) := by
  have hl : 1000000 ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at this
  rw [Real.rpow_def_of_pos ((Real.exp_pos _).trans_le hx)]
  exact le_trans (by linarith only [hl] : (8:ℝ) ≤ Real.log X*(9/1000000)+1)
    (Real.add_one_le_exp _)

lemma shift_window {X H i r : ℕ} {a : ℤ} {ε : ℝ} (hx : Real.exp 1000000 ≤ (X:ℝ))
    (he : ε ≤ 1/100) (ha : (a.natAbs:ℝ) ≤ (X:ℝ)^(1+ε/10000))
    (hh : (X:ℝ)^(1-ε/10000) ≤ H) (hH : H ≤ 7*X)
    (hi : i ≤ H) (hr : 1 ≤ r) (hr' : r ≤ 16384) :
    ((i:ℤ)-a).natAbs ≤ H^2 ∧ ((i:ℤ)-a).natAbs^r ≤ ((i:ℤ)-a).natAbs * H^r := by
  have hx1 : (1:ℝ) ≤ X := by linarith only [hx,Real.add_one_le_exp (1000000:ℝ)]
  have hx' := one_pos.trans_le hx1
  let n := ((i:ℤ)-a).natAbs
  have hn : (n:ℝ) ≤ (X:ℝ)^(1+(1:ℝ)/100000) := by
    have hi' : (i:ℝ) ≤ 7*(X:ℝ) := by exact_mod_cast hi.trans hH
    have hb : (n:ℝ) ≤ (i:ℝ)+(a.natAbs:ℝ) := by exact_mod_cast (show n ≤ i+a.natAbs by unfold n; omega)
    have hc := ha.trans (Real.rpow_le_rpow_of_exponent_le hx1
      (show 1+ε/10000 ≤ 1+(1:ℝ)/1000000 by linarith))
    have hc' := Real.self_le_rpow_of_one_le hx1 (show 1 ≤ 1+(1:ℝ)/1000000 by norm_num)
    refine le_trans (by linarith only [hi',hb,hc,hc'] :
      (n:ℝ) ≤ 8 * (X:ℝ)^(1+(1:ℝ)/1000000)) ?_
    refine (mul_le_mul_of_nonneg_right (overhead hx) (by positivity)).trans_eq ?_
    rw [←Real.rpow_add hx']; norm_num
  have hh' : (X:ℝ)^(1-(1:ℝ)/1000000) ≤ H :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans hh
  have hb : (n:ℝ) ≤ (H:ℝ)^2 := by
    refine hn.trans (le_trans ?_ (pow_le_pow_left₀ (by positivity) hh' 2))
    rw [←Real.rpow_mul_natCast hx'.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hc : (n:ℝ)^(r-1) ≤ (H:ℝ)^r := by
    refine (pow_le_pow_left₀ (by positivity) hn _).trans (le_trans ?_ (pow_le_pow_left₀ (by positivity) hh' _))
    rw [←Real.rpow_mul_natCast hx'.le,←Real.rpow_mul_natCast hx'.le, Nat.cast_sub hr,Nat.cast_one]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [show (r:ℝ) ≤ 16384 by exact_mod_cast hr'])
  refine ⟨by exact_mod_cast hb,?_⟩
  have hm : n * n^(r-1) ≤ n * H^r := Nat.mul_le_mul_left _ (by exact_mod_cast hc)
  rw [←pow_succ',Nat.sub_add_cancel hr] at hm
  exact hm

lemma upper {X H p : ℕ} {a : ℤ} {ε Y : ℝ} {S : Finset ℕ} (hx : Real.exp 1000000 ≤ (X:ℝ))
    (he : ε ≤ 1/100) (ha : (a.natAbs:ℝ) ≤ (X:ℝ)^(1+ε/10000))
    (hh : (X:ℝ)^(1-ε/10000) ≤ H) (hH : H ≤ 7*X)
    (hxy : (X:ℝ) ≤ Y) (hhy : (H:ℝ) ≤ Y)
    (hp : 1 ≤ p) (hp' : p ≤ 14) (hs : S ⊆ Icc 1 H) :
    ∑ n ∈ S, ((((n:ℤ)-a).natAbs).divisors.card:ℝ)^p ≤ (H:ℝ)*(1+Real.log Y)^(2^p) := by
  have hx' := (Real.exp_pos _).trans_le hx
  have hhr : (0:ℝ) < H := (Real.rpow_pos_of_pos hx' _).trans_le hh
  have hh1 : 1 ≤ H := Nat.cast_pos.mp hhr
  have hlog : 1000000 ≤ Real.log Y := by
    have := Real.log_le_log (Real.exp_pos _) (hx.trans hxy)
    rwa [Real.log_exp] at this
  have hc : (2:ℝ)^p * 2 ≤ 1+Real.log Y := by
    have : (2:ℝ)^p ≤ 2^14 := pow_le_pow_right₀ (by norm_num) hp'
    linarith only [this,hlog]
  let f (i : ℕ) := ((i:ℤ)-a).natAbs
  let T := S.filter fun i => 0 < f i
  have heq : ∑ i ∈ S, ((f i).divisors.card:ℝ)^p = ∑ i ∈ T, ((f i).divisors.card:ℝ)^p := by
    symm
    refine sum_subset (filter_subset ..) ?_
    intro i hi ht
    have hz : f i = 0 := Nat.eq_zero_of_not_pos (fun hi' => ht (mem_filter.mpr ⟨hi,hi'⟩))
    simp [hz,zero_pow (show p ≠ 0 by omega)]
  have hT : T ⊆ Icc 1 H := (filter_subset ..).trans hs
  have hi := moments p (a:=a) (f:=f) hh1 (le_refl 1) hT (by
    intro i hi
    have ht := shift_window (r:=2^p) hx he ha hh hH (mem_Icc.mp (hT hi)).2
      (Nat.one_le_iff_ne_zero.mpr (by positivity)) ((Nat.pow_le_pow_right (by decide : 0 < 2) hp').trans (by decide))
    exact ⟨(mem_filter.mp hi).2,ht.1,one_mul _,ht.2⟩)
  refine heq.le.trans (hi.trans ?_)
  have hl : 0 ≤ Real.log H := Real.log_nonneg (by exact_mod_cast hh1)
  rw [Nat.cast_one,div_one,←mul_assoc ((2:ℝ)^p) 2 (H:ℝ)]
  calc
    _ ≤ (1+Real.log Y)*(H:ℝ)*(1+Real.log Y)^(2^p-1) := by
      gcongr
    _ = _ := by
      rw [mul_comm _ (H:ℝ),mul_assoc,←pow_succ',Nat.sub_add_cancel (show 1 ≤ (2:ℕ)^p from Nat.one_le_iff_ne_zero.mpr (by positivity))]
end Shift
end Bfi47
end

/-! ### MovingRoughCore -/

/- Adapted from BfiS1RoughDiagCore in the BFI 1986 formalization
   of the Goldbach-Proofs contributors (Apache-2.0). -/

namespace Bfi47

open Finset ArithmeticFunction Filter Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap Classical

noncomputable section

lemma abs_ne_zero_of_mask {a : ℤ} {k : ℕ} {β : ℕ → ℂ}
    (hβ₀ : ∀ b, b ∣ a.natAbs → β b = 0) (hk : β k ≠ 0) (m : ℕ) :
    (((m*k:ℕ):ℤ) - a).natAbs ≠ 0 := by
  intro h
  have he := sub_eq_zero.mp (Int.natAbs_eq_zero.mp h)
  exact hk (hβ₀ k (by rw [←he,Int.natAbs_natCast]; exact dvd_mul_left ..))

/-- Helper: count of `k₂ ∈ Icc K₁ K₂` with `k₂ ≠ k₁` and `k₂ % d = k₁ % d` is `≤ 2 * K₁ / d`
whenever `1 ≤ d ≤ K₁` and `K₂ ≤ 2 * K₁`. -/
private theorem motion_card_k2_mod_eq_le {K₁ K₂ d : ℕ} (hK₂ : K₂ ≤ 2 * K₁) (hd1 : 1 ≤ d) (hdK : d ≤ K₁) (k₁ : ℕ) :
    ((Finset.Icc K₁ K₂).filter (fun k₂ => k₁ ≠ k₂ ∧ k₁ % d = k₂ % d)).card ≤ 2 * K₁ / d := by
  set S := (Finset.Icc K₁ K₂).filter (fun k₂ => k₁ ≠ k₂ ∧ k₁ % d = k₂ % d)
  by_cases hne : S.Nonempty
  · obtain ⟨m₀, hm₀, hmin⟩ := S.exists_min_image id hne
    have hsub : S ⊆ (Finset.range (K₁ / d + 1)).image (fun j => m₀ + j * d) := by
      intro m hm
      have hle0 : m₀ ≤ m := hmin m hm
      have hmod : m % d = m₀ % d := (Finset.mem_filter.mp hm).2.2.symm.trans (Finset.mem_filter.mp hm₀).2.2
      obtain ⟨j, hj⟩ : d ∣ m - m₀ := (Nat.modEq_iff_dvd' hle0).mp hmod.symm
      have hm_eq : m = m₀ + j * d := by rw [mul_comm] at hj; omega
      have hm_hi : m ≤ 2 * K₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2.trans hK₂
      have hm0_lo : K₁ ≤ m₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₀).1).1
      have hj_le : j ≤ K₁ / d := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by omega)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le), hm_eq.symm⟩
    have h1 : S.card ≤ K₁ / d + 1 := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have h2 : 1 ≤ K₁ / d := Nat.div_pos hdK (by omega)
    have h3 : K₁ / d + K₁ / d ≤ 2 * K₁ / d := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < d), add_mul]
      have := Nat.div_mul_le_self K₁ d; omega
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

set_option maxHeartbeats 1350000 in
/-- Zero-`X^η` bound on the `P₀ ≤ gcd(k₁, k₂)` (`k₁ ≠ k₂`) part of `stage1S1Bfi` for `‖β k‖ ≤ τ(k)^2`:
`≤ 128 * (M₁ K₁² / D₁) * (1 + log (7 X))^8192 / √P₀`! -/
theorem motion_badCk_rough_bound {a : ℤ} {M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ P₀ X : ℕ}
    (hM₁ : 1 ≤ M₁) (hM : M₁ ≤ M₂)
    (hK₁ : 1 ≤ K₁) (hK₂ : K₂ ≤ 2 * K₁)
    (hMK_hi : M₂ * K₂ ≤ X)
    (hD₁ : 1 ≤ D₁) (hD : D₁ ≤ D₂) (hD₂ : D₂ ≤ 2 * D₁)
    (hD₂_le_K₁ : D₂ ≤ K₁) (hD₂_le_3M₁ : D₂ ≤ 3 * M₁)
    {ε : ℝ} (hx : Real.exp 1000000 ≤ (X:ℝ)) (he : ε ≤ 1/100)
    (ha : (a.natAbs:ℝ) ≤ (X:ℝ)^(1+ε/10000))
    (hmk : (X:ℝ)^(1-ε/10000) ≤ ((M₁*K₁:ℕ):ℝ))
    (hP₀ : 1 ≤ P₀) (hX1 : 1 ≤ X)
    {β : ℕ → ℂ} {γr : ℕ → ℝ}
    (hβ_tau : ∀ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ≤ (k.divisors.card : ℝ) ^ 2)
    (hβ₀ : ∀ k, k ∣ a.natAbs → β k = 0)
    (hγr : ∀ r, |γr r| ≤ 1)
    (Dset Rset : Finset ℕ)
    (hDsub : Dset ⊆ (Finset.Icc D₁ D₂).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs)) :
    ‖∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ((γr r₁ * γr r₂ : ℝ) : ℂ) *
      ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
        ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
          if k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d then
            β k₁ * starRingEnd ℂ (β k₂) *
              ∑ m ∈ Finset.Icc 1 (3 * M₁),
                if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                   (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then
                  dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0
          else 0‖ ≤
      128 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (1 + Real.log (7 * (X : ℝ))) ^ (2 ^ 13) / Real.sqrt (P₀ : ℝ) := by
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by positivity
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by positivity
  have hK₁_pos : (0 : ℝ) < (K₁ : ℝ) := by positivity
  have hP₀_pos : (0 : ℝ) < (P₀ : ℝ) := by positivity
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlog7X_nn : 0 ≤ Real.log (7 * (X : ℝ)) := by
    have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
    exact Real.log_nonneg (by linarith only [hX1R])
  by_cases hK : K₁ ≤ K₂
  swap
  · have hemp : Finset.Icc K₁ K₂ = ∅ := Finset.Icc_eq_empty hK
    have h0 : (∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ((γr r₁ * γr r₂ : ℝ) : ℂ) *
      ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
        ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
          if k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d then
            β k₁ * starRingEnd ℂ (β k₂) *
              ∑ m ∈ Finset.Icc 1 (3 * M₁),
                if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                   (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then
                  dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0
          else 0) = 0 := by simp [hemp]
    rw [h0, norm_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity))
      (pow_nonneg (by linarith only [hlog7X_nn]) _)) (Real.sqrt_nonneg _)
  have hphi1 : ∀ m : ℕ, ‖dispPhiS ((m : ℝ) / (M₁ : ℝ))‖ ≤ 1 := fun m => by
    change ‖(dispPhi ((m : ℝ) / (M₁ : ℝ)) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dispPhi_nonneg _)]
    exact dispPhi_le_one _
  -- Build the finite index set `Ω` of active 4-tuples `(d, k₁, k₂, m)`!
  let Ω : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    ((Dset ×ˢ Finset.Icc K₁ K₂) ×ˢ (Finset.Icc K₁ K₂ ×ˢ Finset.Icc 1 (3 * M₁))).filter fun q =>
      q.1.2.Coprime q.1.1 ∧ q.2.1.Coprime q.1.1 ∧
      q.1.2 ≠ q.2.1 ∧ P₀ ≤ Nat.gcd q.1.2 q.2.1 ∧ q.1.2 % q.1.1 = q.2.1 % q.1.1 ∧
      ((q.1.1 : ℤ) ∣ (((q.2.2 * q.1.2 : ℕ) : ℤ) - a))
  let w : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ := fun q =>
    (q.1.2.divisors.card : ℝ) ^ 2 * (q.2.1.divisors.card : ℝ) ^ 2 *
      ((((q.2.2 * q.1.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) *
      ((((q.2.2 * q.2.1 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ)
  -- Step 1: Bound the norm by `∑ q ∈ Ω, w q`!
  have hnorm_le_Ω :
      ‖∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ((γr r₁ * γr r₂ : ℝ) : ℂ) *
        ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
          ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
            if k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d then
              β k₁ * starRingEnd ℂ (β k₂) *
                ∑ m ∈ Finset.Icc 1 (3 * M₁),
                  if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                     (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then
                    dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0
            else 0‖ ≤ ∑ q ∈ Ω, w q := by
    have hper_d (d : ℕ) (hd : d ∈ Dset) :
        ‖∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ((γr r₁ * γr r₂ : ℝ) : ℂ) *
          ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
              if k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d then
                β k₁ * starRingEnd ℂ (β k₂) *
                  ∑ m ∈ Finset.Icc 1 (3 * M₁),
                    if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                       (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then
                      dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0
              else 0‖ ≤
        ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁),
          if k₁.Coprime d ∧ k₂.Coprime d ∧ k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d ∧
             ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) then w ((d, k₁), (k₂, m)) else 0 := by
      refine le_trans (b := ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
          ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
              if k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d then
                ‖β k₁‖ * ‖β k₂‖ *
                  ∑ m ∈ Finset.Icc 1 (3 * M₁),
                    if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                       (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then (1 : ℝ) else 0
              else 0) ?_ ?_
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁ _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₂ _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        have hγ1 : |γr r₁| * |γr r₂| ≤ 1 := (mul_le_mul (hγr r₁) (hγr r₂) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
        refine (mul_le_of_le_one_left (norm_nonneg _) hγ1).trans ?_
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ hk₁ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₂ hk₂ => ?_)
        split_ifs
        · rw [norm_mul, norm_mul, RCLike.norm_conj]
          refine mul_le_mul
            (le_refl _)
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => by
              split_ifs
              · exact hphi1 m
              · rw [norm_zero]))
            (norm_nonneg _) (by positivity)
        · rw [norm_zero]
      -- Move `r₁, r₂` inside `(k₁, k₂, m)` and bound `∑ r₁, r₂ 1_{d r₁ ∣ m k₁ - a ∧ d r₂ ∣ m k₂ - a}` by `τ(|m k₁ - a|) τ(|m k₂ - a|)`!
      have hswap :
          (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
            ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
              ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
                if k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d then
                  ‖β k₁‖ * ‖β k₂‖ *
                    ∑ m ∈ Finset.Icc 1 (3 * M₁),
                      if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                         (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then (1 : ℝ) else 0
                else 0) =
          ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁),
            if k₁.Coprime d ∧ k₂.Coprime d ∧ k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d then
              ‖β k₁‖ * ‖β k₂‖ *
                ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
                  if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                     (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then (1 : ℝ) else 0
            else 0 := by
        have hflt : ∀ r₁ r₂,
            (∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
              ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
                if k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d then
                  ‖β k₁‖ * ‖β k₂‖ *
                    ∑ m ∈ Finset.Icc 1 (3 * M₁),
                      if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                         (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then (1 : ℝ) else 0
                else 0) =
            ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁),
              if k₁.Coprime d ∧ k₂.Coprime d ∧ k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d then
                ‖β k₁‖ * ‖β k₂‖ *
                  (if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                      (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then (1 : ℝ) else 0)
              else 0 := fun r₁ r₂ => by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          by_cases hk1 : k₁.Coprime d
          · rw [ite_eq_left hk1, Finset.sum_filter]
            refine Finset.sum_congr rfl fun k₂ _ => ?_
            by_cases hk2 : k₂.Coprime d
            · rw [ite_eq_left hk2]
              by_cases hc : k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d
              · rw [ite_eq_left hc, Finset.mul_sum]
                refine Finset.sum_congr rfl fun m _ => (ite_eq_left ⟨hk1, hk2, hc⟩).symm
              · rw [ite_eq_right hc]; symm
                exact Finset.sum_eq_zero fun m _ => ite_eq_right fun h => hc h.2.2
            · rw [ite_eq_right hk2]; symm
              exact Finset.sum_eq_zero fun m _ => ite_eq_right fun h => hk2 h.2.1
          · rw [ite_eq_right hk1]; symm
            exact Finset.sum_eq_zero fun k₂ _ => Finset.sum_eq_zero fun m _ => ite_eq_right fun h => hk1 h.1
        simp_rw [hflt]
        have s2 (r₁ : ℕ) :
            (∑ r₂ ∈ Rset, ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁),
              if k₁.Coprime d ∧ k₂.Coprime d ∧ k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d then
                ‖β k₁‖ * ‖β k₂‖ *
                  (if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                      (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then (1 : ℝ) else 0)
              else 0) =
            ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁),
              ∑ r₂ ∈ Rset,
                if k₁.Coprime d ∧ k₂.Coprime d ∧ k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d then
                  ‖β k₁‖ * ‖β k₂‖ *
                    (if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                        (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then (1 : ℝ) else 0)
                else 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        simp_rw [s2]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₂ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hc : k₁.Coprime d ∧ k₂.Coprime d ∧ k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d
        · rw [ite_eq_left hc]; simp_rw [ite_eq_left hc, ← Finset.mul_sum]
        · rw [ite_eq_right hc]; simp_rw [ite_eq_right hc, Finset.sum_const_zero]
      rw [hswap]
      refine Finset.sum_le_sum fun k₁ hk₁ => Finset.sum_le_sum fun k₂ hk₂ => Finset.sum_le_sum fun m hm => ?_
      by_cases hc : k₁.Coprime d ∧ k₂.Coprime d ∧ k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d
      · rw [ite_eq_left hc]
        by_cases hdvd : (d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)
        · rw [ite_eq_left ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, hdvd⟩]
          dsimp only [w]
          rw [mul_assoc ((k₁.divisors.card : ℝ) ^ 2 * (k₂.divisors.card : ℝ) ^ 2)]
          by_cases hk1 : β k₁ = 0
          · rw [hk1,norm_zero,zero_mul,zero_mul]; positivity
          by_cases hk2 : β k₂ = 0
          · rw [hk2,norm_zero,mul_zero,zero_mul]; positivity
          refine mul_le_mul (mul_le_mul (hβ_tau k₁ hk₁) (hβ_tau k₂ hk₂)
            (norm_nonneg _) (by positivity)) ?_ (by positivity) (by positivity)
          have hne1 := abs_ne_zero_of_mask hβ₀ hk1 m
          have hne2 := abs_ne_zero_of_mask hβ₀ hk2 m
          set N₁ := (((m * k₁ : ℕ) : ℤ) - a).natAbs
          set N₂ := (((m * k₂ : ℕ) : ℤ) - a).natAbs
          calc (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
                if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                   (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then (1 : ℝ) else 0)
              ≤ ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
                  (if r₁ ∈ N₁.divisors then (1 : ℝ) else 0) * (if r₂ ∈ N₂.divisors then (1 : ℝ) else 0) := by
                refine Finset.sum_le_sum fun r₁ _ => Finset.sum_le_sum fun r₂ _ => ?_
                by_cases h12 : (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                    (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a))
                · have h1 : r₁ ∈ N₁.divisors := Nat.mem_divisors.mpr
                    ⟨Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left r₁ d)) h12.1)), hne1⟩
                  have h2 : r₂ ∈ N₂.divisors := Nat.mem_divisors.mpr
                    ⟨Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left r₂ d)) h12.2)), hne2⟩
                  rw [ite_eq_left h12, ite_eq_left h1, ite_eq_left h2, mul_one]
                · rw [ite_eq_right h12]; positivity
            _ = (∑ r₁ ∈ Rset, if r₁ ∈ N₁.divisors then (1 : ℝ) else 0) *
                (∑ r₂ ∈ Rset, if r₂ ∈ N₂.divisors then (1 : ℝ) else 0) := by
                simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
            _ ≤ (N₁.divisors.card : ℝ) * (N₂.divisors.card : ℝ) := by
                have hleS : ∀ N : ℕ, (∑ r ∈ Rset, if r ∈ N.divisors then (1 : ℝ) else 0) ≤ (N.divisors.card : ℝ) := fun N => by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                  exact_mod_cast Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)
                exact mul_le_mul (hleS N₁) (hleS N₂) (Finset.sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _)
        · rw [ite_eq_right (fun h => hdvd h.2.2.2.2.2)]
          have h0 : ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
              (if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                  (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun r₁ _ => Finset.sum_eq_zero fun r₂ _ => ite_eq_right fun h =>
              hdvd (dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_right d r₁)) h.1)
          rw [h0, mul_zero]
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)]
    calc _ ≤ ∑ d ∈ Dset, ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁),
            if k₁.Coprime d ∧ k₂.Coprime d ∧ k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d ∧
               ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) then w ((d, k₁), (k₂, m)) else 0 :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hper_d)
      _ = ∑ q ∈ Ω, w q := by
          dsimp only [Ω]; rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.sum_product]
  -- Step 2: Factor 1 — `#Ω ≤ 384 * (M₁ K₁² / D₁) / P₀`!
  have hΩ_card : (Ω.card : ℝ) ≤ 384 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (P₀ : ℝ) := by
    have hD_card : (Dset.card : ℝ) ≤ 2 * (D₁ : ℝ) := by
      have h1 : Dset.card ≤ (Finset.Icc D₁ D₂).card :=
        Finset.card_le_card (hDsub.trans (Finset.filter_subset _ _))
      rw [Nat.card_Icc] at h1; exact_mod_cast h1.trans (by omega : D₂ + 1 - D₁ ≤ 2 * D₁)
    have hcard_eq : (Ω.card : ℝ) = ∑ d ∈ Dset,
        ∑ p ∈ (((Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d)) ×ˢ
                ((Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d))).filter
                (fun p => p.1 ≠ p.2 ∧ P₀ ≤ Nat.gcd p.1 p.2 ∧ p.1 % d = p.2 % d),
          (((Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (d : ℤ) ∣ (((m * p.1 : ℕ) : ℤ) - a))).card : ℝ) := by
      have h1 : (Ω.card : ℝ) = ∑ q ∈ Ω, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h1]; dsimp only [Ω]
      rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_filter, Finset.sum_product, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.sum_product]
      by_cases hk1 : k₁.Coprime d
      · rw [ite_eq_left hk1, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        by_cases hk2 : k₂.Coprime d
        · rw [ite_eq_left hk2]
          by_cases hc : k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d
          · rw [ite_eq_left hc, ← Finset.sum_filter]
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 2; ext m; simp only [Finset.mem_filter]; tauto
          · rw [ite_eq_right hc]
            exact Finset.sum_eq_zero fun m _ => ite_eq_right fun h => hc ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
        · rw [ite_eq_right hk2]
          exact Finset.sum_eq_zero fun m _ => ite_eq_right fun h => hk2 h.2.1
      · rw [ite_eq_right hk1]
        exact Finset.sum_eq_zero fun k₂ _ => Finset.sum_eq_zero fun m _ => ite_eq_right fun h => hk1 h.1
    rw [hcard_eq]
    have hper_d (d : ℕ) (hd : d ∈ Dset) :
        (∑ p ∈ (((Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d)) ×ˢ
                ((Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d))).filter
                (fun p => p.1 ≠ p.2 ∧ P₀ ≤ Nat.gcd p.1 p.2 ∧ p.1 % d = p.2 % d),
          (((Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (d : ℤ) ∣ (((m * p.1 : ℕ) : ℤ) - a))).card : ℝ)) ≤
        (32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (P₀ : ℝ))) * (6 * (M₁ : ℝ) / (D₁ : ℝ)) := by
      have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp (hDsub hd)).1
      have hd1 : 1 ≤ d := hD₁.trans hdI.1
      have hbad := card_badK_le_bfi hK₁ hK₂ hD₁ hdI.1 hP₀
      have hm_bd : ∀ p ∈ (((Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d)) ×ˢ
          ((Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d))).filter
          (fun p => p.1 ≠ p.2 ∧ P₀ ≤ Nat.gcd p.1 p.2 ∧ p.1 % d = p.2 % d),
          (((Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (d : ℤ) ∣ (((m * p.1 : ℕ) : ℤ) - a))).card : ℝ) ≤
            6 * (M₁ : ℝ) / (D₁ : ℝ) := by
        intro p hp
        have hp1_cop : p.1.Coprime d := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
        have h1 : ((Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (d : ℤ) ∣ (((m * p.1 : ℕ) : ℤ) - a))).card ≤ 3 * M₁ / d + 1 :=
          card_Icc_mul_dvd_sub_le hd1 hp1_cop
        have h1R : (((Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (d : ℤ) ∣ (((m * p.1 : ℕ) : ℤ) - a))).card : ℝ) ≤
            ((3 * M₁ / d : ℕ) : ℝ) + 1 := by exact_mod_cast h1
        have hdiv : ((3 * M₁ / d : ℕ) : ℝ) ≤ 3 * (M₁ : ℝ) / (D₁ : ℝ) := by
          have hc : ((3 * M₁ / d : ℕ) : ℝ) ≤ (3 * (M₁ : ℝ)) / (d : ℝ) := by
            simpa [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_div_le (α := ℝ) (m := 3 * M₁) (n := d))
          exact hc.trans (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 3 * (M₁ : ℝ)) hD₁_pos
            (by exact_mod_cast hdI.1 : (D₁ : ℝ) ≤ (d : ℝ)))
        have hone : (1 : ℝ) ≤ 3 * (M₁ : ℝ) / (D₁ : ℝ) := by
          rw [one_le_div hD₁_pos]; exact_mod_cast hD.trans hD₂_le_3M₁
        linarith only [h1R, hdiv, hone, show 3 * (M₁ : ℝ) / (D₁ : ℝ) + 3 * (M₁ : ℝ) / (D₁ : ℝ) = 6 * (M₁ : ℝ) / (D₁ : ℝ) by ring]
      calc _ ≤ ∑ _p ∈ (((Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d)) ×ˢ
                ((Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d))).filter
                (fun p => p.1 ≠ p.2 ∧ P₀ ≤ Nat.gcd p.1 p.2 ∧ p.1 % d = p.2 % d),
              (6 * (M₁ : ℝ) / (D₁ : ℝ)) := Finset.sum_le_sum hm_bd
        _ = (((((Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d)) ×ˢ
                ((Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d))).filter
                (fun p => p.1 ≠ p.2 ∧ P₀ ≤ Nat.gcd p.1 p.2 ∧ p.1 % d = p.2 % d)).card : ℝ) *
              (6 * (M₁ : ℝ) / (D₁ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (P₀ : ℝ))) * (6 * (M₁ : ℝ) / (D₁ : ℝ)) :=
            mul_le_mul_of_nonneg_right hbad (by positivity)
    calc _ ≤ ∑ _d ∈ Dset, (32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (P₀ : ℝ))) * (6 * (M₁ : ℝ) / (D₁ : ℝ)) :=
          Finset.sum_le_sum hper_d
      _ = (Dset.card : ℝ) * ((32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (P₀ : ℝ))) * (6 * (M₁ : ℝ) / (D₁ : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (D₁ : ℝ)) * ((32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (P₀ : ℝ))) * (6 * (M₁ : ℝ) / (D₁ : ℝ))) :=
          mul_le_mul_of_nonneg_right hD_card (by positivity)
      _ = 384 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (P₀ : ℝ) := by
          field_simp [hD₁_pos.ne', hP₀_pos.ne']; ring
  -- Step 3: Factor 2 — `∑ q ∈ Ω, (w q)^2 ≤ 26 * (M₁ K₁² / D₁) * (1 + log (7 X))^(2^14)`!
  have hΩ_sq : ∑ q ∈ Ω, (w q) ^ 2 ≤
      26 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (1 + Real.log (7 * (X : ℝ))) ^ (2 ^ 14) := by
    let F₁ : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ := fun q =>
      (q.1.2.divisors.card : ℝ) ^ 8 * ((((q.2.2 * q.1.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4
    let F₂ : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ := fun q =>
      (q.2.1.divisors.card : ℝ) ^ 8 * ((((q.2.2 * q.2.1 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4
    have hamgm : ∀ q ∈ Ω, (w q) ^ 2 ≤ (F₁ q + F₂ q) / 2 := fun q _ => by
      dsimp only [w, F₁, F₂]
      set x := (q.1.2.divisors.card : ℝ) ^ 4 * ((((q.2.2 * q.1.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2
      set y := (q.2.1.divisors.card : ℝ) ^ 4 * ((((q.2.2 * q.2.1 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2
      have hsq : 0 ≤ (x - y) ^ 2 := sq_nonneg _
      have heq1 : ((q.1.2.divisors.card : ℝ) ^ 2 * (q.2.1.divisors.card : ℝ) ^ 2 *
          ((((q.2.2 * q.1.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) *
          ((((q.2.2 * q.2.1 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ)) ^ 2 = x * y := by dsimp only [x, y]; ring
      have heq2 : (q.1.2.divisors.card : ℝ) ^ 8 * ((((q.2.2 * q.1.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4 = x ^ 2 := by
        dsimp only [x]; ring
      have heq3 : (q.2.1.divisors.card : ℝ) ^ 8 * ((((q.2.2 * q.2.1 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4 = y ^ 2 := by
        dsimp only [y]; ring
      rw [heq1, heq2, heq3]; nlinarith only [hsq]
    have hsym : ∑ q ∈ Ω, F₂ q = ∑ q ∈ Ω, F₁ q := by
      refine Finset.sum_bij (fun q _ => ((q.1.1, q.2.1), (q.1.2, q.2.2))) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro q hq
        obtain ⟨hP, hcop1, hcop2, hne, hgcd, hmod, hdvd1⟩ := Finset.mem_filter.mp hq
        obtain ⟨hP1, hP2⟩ := Finset.mem_product.mp hP
        obtain ⟨hd, hk1⟩ := Finset.mem_product.mp hP1
        obtain ⟨hk2, hm⟩ := Finset.mem_product.mp hP2
        have hdvd2 : (q.1.1 : ℤ) ∣ (((q.2.2 * q.2.1 : ℕ) : ℤ) - a) := by
          have h1 : ((q.1.2 : ℤ) ≡ (q.2.1 : ℤ) [ZMOD (q.1.1 : ℤ)]) := Int.natCast_modEq_iff.mpr hmod
          have h2 : (q.1.1 : ℤ) ∣ (q.2.1 : ℤ) - (q.1.2 : ℤ) := Int.modEq_iff_dvd.mp h1
          have h3 : (q.1.1 : ℤ) ∣ (q.2.2 : ℤ) * ((q.2.1 : ℤ) - (q.1.2 : ℤ)) := dvd_mul_of_dvd_right h2 _
          have heq : (((q.2.2 * q.2.1 : ℕ) : ℤ) - a) = (((q.2.2 * q.1.2 : ℕ) : ℤ) - a) + (q.2.2 : ℤ) * ((q.2.1 : ℤ) - (q.1.2 : ℤ)) := by
            push_cast; ring
          rw [heq]; exact dvd_add hdvd1 h3
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hd, hk2⟩, Finset.mem_product.mpr ⟨hk1, hm⟩⟩,
          hcop2, hcop1, hne.symm, by rwa [Nat.gcd_comm], hmod.symm, hdvd2⟩
      · intro q₁ _ q₂ _ h
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
        obtain ⟨hd, hk2⟩ := Prod.ext_iff.mp h1
        obtain ⟨hk1, hm⟩ := Prod.ext_iff.mp h2
        exact Prod.ext (Prod.ext hd hk1) (Prod.ext hk2 hm)
      · intro r hr
        obtain ⟨hP, hcop1, hcop2, hne, hgcd, hmod, hdvd1⟩ := Finset.mem_filter.mp hr
        obtain ⟨hP1, hP2⟩ := Finset.mem_product.mp hP
        obtain ⟨hd, hk1⟩ := Finset.mem_product.mp hP1
        obtain ⟨hk2, hm⟩ := Finset.mem_product.mp hP2
        have hdvd2 : (r.1.1 : ℤ) ∣ (((r.2.2 * r.2.1 : ℕ) : ℤ) - a) := by
          have h1 : ((r.1.2 : ℤ) ≡ (r.2.1 : ℤ) [ZMOD (r.1.1 : ℤ)]) := Int.natCast_modEq_iff.mpr hmod
          have h2 : (r.1.1 : ℤ) ∣ (r.2.1 : ℤ) - (r.1.2 : ℤ) := Int.modEq_iff_dvd.mp h1
          have h3 : (r.1.1 : ℤ) ∣ (r.2.2 : ℤ) * ((r.2.1 : ℤ) - (r.1.2 : ℤ)) := dvd_mul_of_dvd_right h2 _
          have heq : (((r.2.2 * r.2.1 : ℕ) : ℤ) - a) = (((r.2.2 * r.1.2 : ℕ) : ℤ) - a) + (r.2.2 : ℤ) * ((r.2.1 : ℤ) - (r.1.2 : ℤ)) := by
            push_cast; ring
          rw [heq]; exact dvd_add hdvd1 h3
        refine ⟨((r.1.1, r.2.1), (r.1.2, r.2.2)),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hd, hk2⟩, Finset.mem_product.mpr ⟨hk1, hm⟩⟩,
            hcop2, hcop1, hne.symm, by rwa [Nat.gcd_comm], hmod.symm, hdvd2⟩, rfl⟩
    have hF1_le : ∑ q ∈ Ω, F₁ q ≤
        (2 * (K₁ : ℝ) / (D₁ : ℝ)) *
          ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁),
            (k₁.divisors.card : ℝ) ^ 8 * ((((m * k₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 5 := by
      have hdrop : ∑ q ∈ Ω, F₁ q ≤
          ∑ d ∈ Dset, ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁),
            if ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) then
              (2 * (K₁ : ℝ) / (D₁ : ℝ)) *
                ((k₁.divisors.card : ℝ) ^ 8 * ((((m * k₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4)
            else 0 := by
        dsimp only [Ω]
        rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
        refine Finset.sum_le_sum fun d hd => ?_
        have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp (hDsub hd)).1
        have hd1 : 1 ≤ d := hD₁.trans hdI.1
        have hdK : d ≤ K₁ := hdI.2.trans hD₂_le_K₁
        refine Finset.sum_le_sum fun k₁ _ => ?_
        rw [Finset.sum_product, Finset.sum_comm]
        refine Finset.sum_le_sum fun m _ => ?_
        by_cases hdvd : (d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)
        · rw [ite_eq_left hdvd]
          have hpt : ∀ k₂ ∈ Finset.Icc K₁ K₂,
              (if k₁.Coprime d ∧ k₂.Coprime d ∧ k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d ∧
                  ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) then F₁ ((d, k₁), (k₂, m)) else 0) ≤
              if k₁ ≠ k₂ ∧ k₁ % d = k₂ % d then
                (k₁.divisors.card : ℝ) ^ 8 * ((((m * k₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4
              else 0 := fun k₂ _ => by
            dsimp only [F₁]; split_ifs with h1 h2
            · exact le_rfl
            · exact absurd ⟨h1.2.2.1, h1.2.2.2.2.1⟩ h2
            · positivity
            · exact le_rfl
          calc _ ≤ ∑ k₂ ∈ Finset.Icc K₁ K₂, if k₁ ≠ k₂ ∧ k₁ % d = k₂ % d then
                  (k₁.divisors.card : ℝ) ^ 8 * ((((m * k₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4 else 0 :=
                Finset.sum_le_sum hpt
            _ = (((Finset.Icc K₁ K₂).filter (fun k₂ => k₁ ≠ k₂ ∧ k₁ % d = k₂ % d)).card : ℝ) *
                  ((k₁.divisors.card : ℝ) ^ 8 * ((((m * k₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4) := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 * (K₁ : ℝ) / (D₁ : ℝ)) *
                  ((k₁.divisors.card : ℝ) ^ 8 * ((((m * k₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hc : (((Finset.Icc K₁ K₂).filter (fun k₂ => k₁ ≠ k₂ ∧ k₁ % d = k₂ % d)).card : ℝ) ≤
                    ((2 * K₁ / d : ℕ) : ℝ) := by exact_mod_cast motion_card_k2_mod_eq_le hK₂ hd1 hdK k₁
                exact hc.trans ((Nat.cast_div_le (α := ℝ)).trans
                  (by push_cast; exact div_le_div_of_nonneg_left (by positivity) hD₁_pos (by exact_mod_cast hdI.1)))
        · rw [ite_eq_right hdvd]
          have h0 : ∑ k₂ ∈ Finset.Icc K₁ K₂,
              (if k₁.Coprime d ∧ k₂.Coprime d ∧ k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d ∧
                  ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) then F₁ ((d, k₁), (k₂, m)) else 0) = 0 :=
            Finset.sum_eq_zero fun k₂ _ => ite_eq_right fun h => hdvd h.2.2.2.2.2
          rw [h0]
      refine hdrop.trans ?_
      -- Swap `d` inside `(k₁, m)`!
      have hsw : (∑ d ∈ Dset, ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁),
            if ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) then
              (2 * (K₁ : ℝ) / (D₁ : ℝ)) *
                ((k₁.divisors.card : ℝ) ^ 8 * ((((m * k₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4)
            else 0) =
          (2 * (K₁ : ℝ) / (D₁ : ℝ)) *
            ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁),
              ((Dset.filter (fun d : ℕ => (d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a))).card : ℝ) *
                ((k₁.divisors.card : ℝ) ^ 8 * ((((m * k₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hsw]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k₁ hk₁ => Finset.sum_le_sum fun m hm => ?_) (by positivity)
      set N := (((m * k₁ : ℕ) : ℤ) - a).natAbs
      by_cases hne0 : N = 0
      · simp [hne0]
      have hsubD : Dset.filter (fun d : ℕ => (d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ⊆ N.divisors := fun d hd =>
        Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Finset.mem_filter.mp hd).2), hne0⟩
      have hcD : ((Dset.filter (fun d : ℕ => (d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a))).card : ℝ) ≤ (N.divisors.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsubD
      calc ((Dset.filter (fun d : ℕ => (d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a))).card : ℝ) *
              ((k₁.divisors.card : ℝ) ^ 8 * (N.divisors.card : ℝ) ^ 4)
          ≤ (N.divisors.card : ℝ) * ((k₁.divisors.card : ℝ) ^ 8 * (N.divisors.card : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_right hcD (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 8) (pow_nonneg (Nat.cast_nonneg _) 4))
        _ = (k₁.divisors.card : ℝ) ^ 8 * (N.divisors.card : ℝ) ^ 5 := by ring
    -- Group `(k₁, m)` by `n = m * k₁ ∈ Icc K₁ (6 * M₁ * K₁)`!
    have hkm_sum :
        ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁),
          (k₁.divisors.card : ℝ) ^ 8 * ((((m * k₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 5 ≤
        13 * (M₁ : ℝ) * (K₁ : ℝ) * (1 + Real.log (7 * (X : ℝ))) ^ (2 ^ 14) := by
      rw [← Finset.sum_product']
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc K₁ (6 * M₁ * K₁))
        (g := fun p : ℕ × ℕ => p.2 * p.1)
        (fun p hp => by
          obtain ⟨hk, hm⟩ := Finset.mem_product.mp hp
          have hkI := Finset.mem_Icc.mp hk; have hmI := Finset.mem_Icc.mp hm
          refine Finset.mem_Icc.mpr ⟨hkI.1.trans (Nat.le_mul_of_pos_left p.1 hmI.1), ?_⟩
          calc p.2 * p.1 ≤ (3 * M₁) * (2 * K₁) := Nat.mul_le_mul hmI.2 (hkI.2.trans hK₂)
            _ = 6 * M₁ * K₁ := by ring)]
      have hfib : ∀ n ∈ Finset.Icc K₁ (6 * M₁ * K₁),
          ∑ p ∈ (Finset.Icc K₁ K₂ ×ˢ Finset.Icc 1 (3 * M₁)).filter (fun p => p.2 * p.1 = n),
              (p.1.divisors.card : ℝ) ^ 8 * ((((p.2 * p.1 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 5 ≤
            (n.divisors.card : ℝ) ^ 14 + ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 14 := by
        intro n hn
        have hn1 : 1 ≤ n := hK₁.trans (Finset.mem_Icc.mp hn).1
        set Fn := (Finset.Icc K₁ K₂ ×ˢ Finset.Icc 1 (3 * M₁)).filter (fun p => p.2 * p.1 = n)
        have hFn_card : (Fn.card : ℝ) ≤ (n.divisors.card : ℝ) := by
          have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1) (Fn : Set (ℕ × ℕ)) := fun p₁ hp₁ p₂ hp₂ h1 => by
            have he1 := (Finset.mem_filter.mp hp₁).2; have he2 := (Finset.mem_filter.mp hp₂).2
            have hp1_pos : 0 < p₁.1 := hK₁.trans (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1).1
            dsimp only at h1
            rw [← h1] at he2
            exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_right hp1_pos (he1.trans he2.symm))
          have himg : Fn.image (fun p : ℕ × ℕ => p.1) ⊆ n.divisors := fun d hd => by
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
            exact Nat.mem_divisors.mpr ⟨⟨p.2, by linarith [(Finset.mem_filter.mp hp).2, mul_comm p.1 p.2]⟩, by omega⟩
          exact_mod_cast (by rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card himg : Fn.card ≤ n.divisors.card)
        have hterm : ∀ p ∈ Fn,
            (p.1.divisors.card : ℝ) ^ 8 * ((((p.2 * p.1 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 5 ≤
              (n.divisors.card : ℝ) ^ 8 * ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 5 := by
          intro p hp
          have heq := (Finset.mem_filter.mp hp).2
          rw [heq]
          refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 8) (by positivity)
          have hdvd : p.1 ∣ n := ⟨p.2, by linarith [mul_comm p.1 p.2]⟩
          exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hdvd)
        have h95 : (n.divisors.card : ℝ) ^ 9 * ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 5 ≤
            (n.divisors.card : ℝ) ^ 14 + ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 14 := by
          set x := (n.divisors.card : ℝ); set y := ((((n : ℤ) - a).natAbs).divisors.card : ℝ)
          have hx : 0 ≤ x := Nat.cast_nonneg _; have hy : 0 ≤ y := Nat.cast_nonneg _
          rcases le_total x y with hxy | hyx
          · have h1 : x ^ 9 * y ^ 5 ≤ y ^ 9 * y ^ 5 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxy 9) (by positivity)
            have h2 : y ^ 9 * y ^ 5 = y ^ 14 := by ring
            linarith [pow_nonneg hx 14]
          · have h1 : x ^ 9 * y ^ 5 ≤ x ^ 9 * x ^ 5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyx 5) (by positivity)
            have h2 : x ^ 9 * x ^ 5 = x ^ 14 := by ring
            linarith [pow_nonneg hy 14]
        calc ∑ p ∈ Fn, (p.1.divisors.card : ℝ) ^ 8 * ((((p.2 * p.1 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 5
            ≤ ∑ _p ∈ Fn, (n.divisors.card : ℝ) ^ 8 * ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 5 := Finset.sum_le_sum hterm
          _ = (Fn.card : ℝ) * ((n.divisors.card : ℝ) ^ 8 * ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 5) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n.divisors.card : ℝ) * ((n.divisors.card : ℝ) ^ 8 * ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 5) :=
              mul_le_mul_of_nonneg_right hFn_card
                (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 8) (pow_nonneg (Nat.cast_nonneg _) 5))
          _ = (n.divisors.card : ℝ) ^ 9 * ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 5 := by ring
          _ ≤ _ := h95
      have hMK_le_X : M₁ * K₁ ≤ X := (Nat.mul_le_mul hM hK).trans hMK_hi
      have h6_le : 6 * M₁ * K₁ ≤ 7 * X := by
        calc 6 * M₁ * K₁ = 6 * (M₁ * K₁) := by ring
          _ ≤ 7 * X := by omega
      have h7_le : 7 * M₁ * K₁ ≤ 7 * X := by
        calc 7 * M₁ * K₁ = 7 * (M₁ * K₁) := by ring
          _ ≤ 7 * X := by omega
      set L16 : ℝ := (1 + Real.log (7 * (X : ℝ))) ^ (2 ^ 14)
      have hS1 : ∑ n ∈ Finset.Icc K₁ (6 * M₁ * K₁), (n.divisors.card : ℝ) ^ 14 ≤
          6 * (M₁ : ℝ) * (K₁ : ℝ) * L16 := by
        have hsub : Finset.Icc K₁ (6 * M₁ * K₁) ⊆ Finset.Icc 1 (6 * M₁ * K₁) := Finset.Icc_subset_Icc_left hK₁
        have h6pos : 1 ≤ 6 * M₁ * K₁ := Nat.mul_pos (Nat.mul_pos (by decide) hM₁) hK₁
        have hlog : Real.log ((6 * M₁ * K₁ : ℕ) : ℝ) ≤ Real.log (7 * (X : ℝ)) :=
          Real.log_le_log (by exact_mod_cast h6pos) (by exact_mod_cast h6_le)
        calc ∑ n ∈ Finset.Icc K₁ (6 * M₁ * K₁), (n.divisors.card : ℝ) ^ 14
            ≤ ∑ n ∈ Finset.Icc 1 (6 * M₁ * K₁), (n.divisors.card : ℝ) ^ 14 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg (Nat.cast_nonneg _) 14
          _ ≤ ((6 * M₁ * K₁ : ℕ) : ℝ) * (1 + Real.log ((6 * M₁ * K₁ : ℕ) : ℝ)) ^ (2 ^ 14) :=
              sum_divisors_card_pow_le 14 (6 * M₁ * K₁) h6pos
          _ ≤ ((6 * M₁ * K₁ : ℕ) : ℝ) * L16 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by linarith [Real.log_nonneg (by exact_mod_cast h6pos : (1 : ℝ) ≤ ((6 * M₁ * K₁ : ℕ) : ℝ))])
                  (by linarith) (2 ^ 14))
                (Nat.cast_nonneg _)
          _ = 6 * (M₁ : ℝ) * (K₁ : ℝ) * L16 := by congr 1; push_cast; ring
      have hS2 : ∑ n ∈ Finset.Icc K₁ (6 * M₁ * K₁), ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 14 ≤
          7 * (M₁ : ℝ) * (K₁ : ℝ) * L16 := by
        have hv : (X:ℝ)^(1-ε/10000) ≤ ((6*M₁*K₁:ℕ):ℝ) := by
          refine hmk.trans (Nat.cast_le.mpr ?_)
          rw [mul_assoc]; omega
        have hy : (X:ℝ) ≤ 7*(X:ℝ) := by linarith only [hXpos]
        have hb := Shift.upper hx he ha hv h6_le hy (by exact_mod_cast h6_le)
          (p:=14) (by decide) (by decide) (Finset.Icc_subset_Icc_left hK₁)
        refine hb.trans ?_
        change ((6*M₁*K₁:ℕ):ℝ) * L16 ≤ _
        push_cast
        have hl : 0 ≤ L16 := pow_nonneg (by linarith only [hlog7X_nn]) _
        gcongr
        norm_num
      calc ∑ n ∈ Finset.Icc K₁ (6 * M₁ * K₁), _
          ≤ ∑ n ∈ Finset.Icc K₁ (6 * M₁ * K₁),
              ((n.divisors.card : ℝ) ^ 14 + ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 14) := Finset.sum_le_sum hfib
        _ = (∑ n ∈ Finset.Icc K₁ (6 * M₁ * K₁), (n.divisors.card : ℝ) ^ 14) +
            (∑ n ∈ Finset.Icc K₁ (6 * M₁ * K₁), ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 14) := Finset.sum_add_distrib
        _ ≤ 6 * (M₁ : ℝ) * (K₁ : ℝ) * L16 + 7 * (M₁ : ℝ) * (K₁ : ℝ) * L16 := add_le_add hS1 hS2
        _ = 13 * (M₁ : ℝ) * (K₁ : ℝ) * L16 := by rw [← add_mul]; congr 1; ring
    set L16 : ℝ := (1 + Real.log (7 * (X : ℝ))) ^ (2 ^ 14)
    calc ∑ q ∈ Ω, (w q) ^ 2
        ≤ ∑ q ∈ Ω, (F₁ q + F₂ q) / 2 := Finset.sum_le_sum hamgm
      _ = (∑ q ∈ Ω, F₁ q + ∑ q ∈ Ω, F₂ q) / 2 := by rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ = ∑ q ∈ Ω, F₁ q := by rw [hsym]; ring
      _ ≤ (2 * (K₁ : ℝ) / (D₁ : ℝ)) * (13 * (M₁ : ℝ) * (K₁ : ℝ) * L16) :=
          hF1_le.trans (mul_le_mul_of_nonneg_left hkm_sum (by positivity))
      _ = 26 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * L16 := by
          rw [← mul_assoc]; congr 1; ring
  -- Step 4: Cauchy–Schwarz on `Ω`!
  set L8 : ℝ := (1 + Real.log (7 * (X : ℝ))) ^ (2 ^ 13)
  have hL8_nn : 0 ≤ L8 := pow_nonneg (by linarith only [hlog7X_nn]) _
  have hL8_sq : L8 ^ 2 = (1 + Real.log (7 * (X : ℝ))) ^ (2 ^ 14) := by
    dsimp only [L8]; rw [← pow_mul, ← pow_succ]
  have hcs_sq : (∑ q ∈ Ω, w q) ^ 2 ≤
      (128 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * L8 / Real.sqrt (P₀ : ℝ)) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Ω (fun _ => (1 : ℝ)) w
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hprod := mul_le_mul hΩ_card hΩ_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have hsqP : (Real.sqrt (P₀ : ℝ)) ^ 2 = (P₀ : ℝ) := Real.sq_sqrt hP₀_pos.le
    have heq : (384 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (P₀ : ℝ)) *
        (26 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (1 + Real.log (7 * (X : ℝ))) ^ (2 ^ 14)) =
        9984 * ((((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * L8 / Real.sqrt (P₀ : ℝ)) ^ 2 := by
      rw [← hL8_sq, div_pow, hsqP]; generalize L8 = y; ring
    have hrhs : (128 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * L8 / Real.sqrt (P₀ : ℝ)) ^ 2 =
        16384 * ((((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * L8 / Real.sqrt (P₀ : ℝ)) ^ 2 := by
      generalize L8 = y; ring
    refine hcs.trans (hprod.trans ?_)
    rw [heq, hrhs]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  have hsum_le : ∑ q ∈ Ω, w q ≤
      128 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * L8 / Real.sqrt (P₀ : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hcs_sq
    have hrhs_nn : 0 ≤ 128 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * L8 / Real.sqrt (P₀ : ℝ) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hL8_nn) (Real.sqrt_nonneg _)
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => by dsimp only [w]; positivity),
        Real.sqrt_sq hrhs_nn] at h1
    exact h1
  exact hnorm_le_Ω.trans hsum_le

end
end Bfi47
