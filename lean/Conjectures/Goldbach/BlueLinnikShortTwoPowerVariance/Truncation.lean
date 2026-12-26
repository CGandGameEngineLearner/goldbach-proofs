import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.Diagonal
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RShiftAverage
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.SingularWheel
-- SPDX-License-Identifier: Apache-2.0

namespace Linnik2.Short
open Finset Real Filter
open scoped BigOperators Topology Classical
noncomputable section

def cut (l : ℕ) := (Nat.primesLE (l^3)).erase 2

def rem (Y l h : ℕ) : ℝ :=
  ∑ t ∈ (cut l).powerset.filter (fun t => Y < ∏ p ∈ t, p),
    GBLin.ShiftRamTail.wt t * (if (∏ p ∈ t, p) ∣ h then (1:ℝ) else 0)

def oddPart (Y : ℕ) := (Nat.primesLE Y).erase 2
def modulus (Y : ℕ) := ∏ p ∈ oddPart Y, p
def small (l h : ℕ) : ℝ :=
  ∏ p ∈ (cut l).filter (fun p => p ∣ h), ((p:ℝ)-1)/((p:ℝ)-2)
def mainProduct (Y h : ℕ) : ℝ :=
  ∏ p ∈ (oddPart Y).filter (fun p => p ∣ h), ((p:ℝ)-1)/((p:ℝ)-2)

end
end Linnik2.Short

/- A finite primorial contains all Euler factors with primes up to Y.
The missing twin-prime factors can only decrease the product. -/
namespace Linnik2.Short
open Finset Real Filter
open scoped BigOperators Topology Classical
open KcDev.SingularWheel (V Sq SV C2 C2_pos C2_le_one C2_tail_bound
  V_squarefree V_eq_prod_primesLE SV_even_euler)
noncomputable section

variable {Y l h : ℕ}

lemma two_modulus (hy : 2 ≤ Y) : 2 * modulus Y = V Y := by
  rw [V_eq_prod_primesLE]
  exact mul_prod_erase Y.primesLE id (Nat.mem_primesLE.mpr ⟨hy,Nat.prime_two⟩)

lemma modulus_good (hy : 2 ≤ Y) : Odd (modulus Y) ∧ Squarefree (modulus Y) := by
  have hs := V_squarefree Y
  rw [← two_modulus hy] at hs
  refine ⟨?_,hs.of_mul_right⟩
  rw [← Nat.not_even_iff_odd,even_iff_two_dvd]
  intro hd
  have hu := hs 2 (Nat.mul_dvd_mul_left 2 hd)
  norm_num at hu

lemma shifts_even {d : ℕ} (hd : d ∈ shifts l) : Even d := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
  rw [even_iff_two_dvd]
  exact dvd_sum fun i hi => dvd_pow_self 2 (ne_of_gt
    (show 0 < i from (mem_Icc.mp ((mem_powersetCard.mp ha).1 hi)).1))

lemma diff_ok {d : ℕ × ℕ} (hd : d ∈ pairs l) : Even (diff d) ∧ 0 < diff d := by
  obtain ⟨ht,hn⟩ := mem_filter.mp hd
  obtain ⟨ha,hb⟩ := mem_product.mp ht
  have hf := Nat.even_iff.mp (shifts_even ha)
  have hg := Nat.even_iff.mp (shifts_even hb)
  rw [Nat.even_iff,diff]
  omega

lemma main_nonneg (Y h : ℕ) : 0 ≤ mainProduct Y h := by
  apply prod_nonneg
  intro p hp
  have hp' := Nat.prime_of_mem_primesLE (mem_erase.mp (mem_filter.mp hp).1).2
  have h1 : (2:ℝ) ≤ p := by exact_mod_cast hp'.two_le
  exact div_nonneg (by linarith only [h1]) (by linarith only [h1])

lemma rem_nonneg (Y l h : ℕ) : 0 ≤ rem Y l h := by
  apply sum_nonneg
  intro t _
  exact mul_nonneg (GBLin.ShiftRamTail.wt_nonneg _) (by split <;> norm_num)

lemma small_wheel (hy : 2 ≤ Y) (he : Even h) (hh : 0 < h) :
    2 * C2 * mainProduct Y h ≤ Sq (2*modulus Y) h := by
  have ht : C2 ≤ ∏ p ∈ Y.primesLE.filter (fun p => 2 < p), KcDev.SingularWheel.twin p :=
    (one_le_div C2_pos).mp (C2_tail_bound hy).1
  have hm : (oddPart Y).filter (fun p => p ∣ h) =
      (h.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ≤ Y) := by
    ext p
    simp only [oddPart,mem_filter,mem_erase,Nat.mem_primesLE,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hn,hl,hp⟩,hd⟩
      exact ⟨⟨⟨hp,hd,hh.ne'⟩,lt_of_le_of_ne hp.two_le hn.symm⟩,hl⟩
    rintro ⟨⟨⟨hp,hd,_⟩,hn⟩,hl⟩
    exact ⟨⟨hn.ne',hl,hp⟩,hd⟩
  rw [two_modulus hy]
  change _ ≤ SV Y h
  rw [SV_even_euler hy he hh,←hm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num))
    (main_nonneg Y h)

end
end Linnik2.Short

/-!
For a nonzero difference of two shifts, at most l+1 primes divide the
difference. Above l³ each factor in the singular series costs at most
exp(1/(20000(l+1))) once l ≥ 200.
-/
namespace Linnik2.Short
open Finset Real Filter
open scoped BigOperators Topology Classical
noncomputable section

private lemma shift_ceiling {l n : ℕ} (hn : n ∈ shifts l) : n ≤ 2^(l+1) := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hn
  obtain ⟨ht,hc⟩ := mem_powersetCard.mp hs
  calc
    _ ≤ ∑ _i ∈ s, (2:ℕ)^l := sum_le_sum fun i hi =>
      Nat.pow_le_pow_right (by decide) (mem_Icc.mp (ht hi)).2
    _ = _ := by rw [sum_const,hc,smul_eq_mul,pow_succ,mul_comm]

private lemma count_large {l n : ℕ} (hn : n ≠ 0) (hb : n ≤ 2^(l+1)) :
    n.primeFactors.card ≤ l+1 := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ∏ _p ∈ n.primeFactors, (2:ℕ) := (prod_const _).symm
    _ ≤ ∏ p ∈ n.primeFactors, p :=
      prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ _ := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)).trans hb

private lemma twin_nn (p : ℕ) : 0 ≤ twin p := by
  unfold twin
  split_ifs with h
  · have hp : (2:ℝ) < p := by exact_mod_cast h.2
    have h1 : 1 ≤ ((p:ℝ)-1)^2 := by nlinarith
    exact sub_nonneg.mpr ((div_le_iff₀ (zero_lt_one.trans_le h1)).mpr (by simpa using h1))
  exact zero_le_one

private lemma exp_small : Real.exp (1/20000) ≤ 1.0001 := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(1/20000)))
    (Real.exp_pos (1/20000)).le
  rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  linarith only [h]

private lemma tail_small {l : ℕ} (hl : 200 ≤ l) (s : Finset ℕ) (hc : s.card ≤ l+1)
    (hs : ∀ p ∈ s, l^3 < p) :
    (∏ p ∈ s, ((p:ℝ)-1)/((p:ℝ)-2)) ≤ 1.0001 := by
  let x := (1:ℝ)/(20000*((l:ℝ)+1))
  have hx : 0 ≤ x := by unfold x; positivity
  have bound (p : ℕ) (hp : p ∈ s) : 20000*((l:ℝ)+1) ≤ (p:ℝ)-2 := by
    have h1 : (200:ℝ) ≤ l := by exact_mod_cast hl
    have h2 : (l:ℝ)^3 < p := by exact_mod_cast hs p hp
    have h3 : (200:ℝ)^2 ≤ (l:ℝ)^2 := by gcongr
    nlinarith only [h1,h2,mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg l)]
  have h0 (p : ℕ) (hp : p ∈ s) : 0 < (p:ℝ)-2 :=
    lt_of_lt_of_le (by positivity) (bound p hp)
  have he : (∑ _p ∈ s, x) ≤ 1/20000 := by
    rw [sum_const,nsmul_eq_mul]
    have hle : (s.card:ℝ) ≤ (l:ℝ)+1 := by exact_mod_cast hc
    refine (mul_le_mul_of_nonneg_right hle hx).trans_eq ?_
    unfold x
    field_simp
  refine le_trans ?_ ((Real.exp_le_exp.mpr he).trans exp_small)
  rw [Real.exp_sum]
  refine prod_le_prod₀ (fun p hp => div_nonneg (by linarith only [h0 p hp]) (h0 p hp).le)
    (fun p hp => le_trans ?_ (Real.add_one_le_exp x))
  rw [show ((p:ℝ)-1)/((p:ℝ)-2) = 1/((p:ℝ)-2) + 1 by
    have h := h0 p hp
    field_simp
    ring]
  exact add_le_add_left (div_le_div_of_nonneg_left zero_le_one (by positivity) (bound p hp)) _

private lemma large_point {l n : ℕ} (hl : 200 ≤ l) (hn : n ≠ 0) (hb : n ≤ 2^(l+1)) :
    singular n ≤ 1.0001 * (2 * (∏' p : ℕ, twin p) * small l n) := by
  let s := n.primeFactors.filter (fun p => 2 < p)
  have eq : s.filter (fun p => p ≤ l^3) = (cut l).filter (fun p => p ∣ n) := by
    ext p
    simp only [s,cut,mem_filter,mem_erase,Nat.mem_primesLE,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨⟨ha,hb',_⟩,hp⟩,ht⟩
      exact ⟨⟨ne_of_gt hp,ht,ha⟩,hb'⟩
    rintro ⟨⟨he,ht,ha⟩,hb'⟩
    exact ⟨⟨⟨ha,hb',hn⟩,lt_of_le_of_ne ha.two_le (Ne.symm he)⟩,ht⟩
  have hnn : 0 ≤ small l n := by
    rw [small,←eq]
    refine prod_nonneg fun p hp => ?_
    have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2
    exact div_nonneg (by linarith) (by linarith)
  have hT := tail_small hl (s.filter (fun p => ¬p ≤ l^3))
    ((card_filter_le _ _).trans ((card_filter_le _ _).trans (count_large hn hb)))
    (fun p hp => lt_of_not_ge (mem_filter.mp hp).2)
  rw [singular,←prod_filter_mul_prod_filter_not s (fun p => p ≤ l^3),eq,←small,
    ←mul_assoc,mul_comm (1.0001:ℝ)]
  exact mul_le_mul_of_nonneg_left hT (mul_nonneg (mul_nonneg (by norm_num)
    (tprod_nonneg twin_nn)) hnn)

theorem large_le : ∀ᶠ l : ℕ in atTop, ∀ d ∈ pairs l,
    singular (diff d) ≤ 1.0001 * (2 * (∏' p : ℕ, twin p) * small l (diff d)) := by
  filter_upwards [eventually_ge_atTop (200:ℕ)] with l hl
  intro d hd
  obtain ⟨hu,hne⟩ := mem_filter.mp hd
  obtain ⟨hx,hy⟩ := mem_product.mp hu
  have h1 := shift_ceiling hx
  have h2 := shift_ceiling hy
  exact large_point hl (by unfold diff; omega) (by unfold diff; omega)

end
end Linnik2.Short

namespace Linnik2.Short
open Finset
open GBLin.ShiftRamTail (wt wt_nonneg)
open scoped BigOperators Classical
noncomputable section

private lemma odd_prime {X p : ℕ} (hp : p ∈ oddPart X) : p.Prime ∧ 2 < p := by
  obtain ⟨hn,hm⟩ := mem_erase.mp hp
  have h := (Nat.mem_primesLE.mp hm).2
  exact ⟨h,lt_of_le_of_ne h.two_le hn.symm⟩

private def inc (p : ℕ) : ℝ := 1/((p:ℝ)-2)

private lemma inc_nonneg {X p : ℕ} (hp : p ∈ oddPart X) : 0 ≤ inc p :=
  div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (odd_prime hp).2.le))

private lemma inc_le {X p : ℕ} (hp : p ∈ oddPart X) : inc p ≤ 36/(p:ℝ) := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast (odd_prime hp).2
  rw [inc,div_le_div_iff₀ (by linarith : 0 < (p:ℝ)-2) (by linarith : 0 < (p:ℝ))]
  linarith

private lemma expand_product (X h : ℕ) :
    mainProduct X h =
      ∑ t ∈ ((oddPart X).filter (fun p => p ∣ h)).powerset, ∏ p ∈ t, inc p := by
  rw [mainProduct,←prod_one_add]
  refine prod_congr rfl fun p hp => ?_
  have hh : (2:ℝ) < p := by exact_mod_cast (odd_prime (mem_filter.mp hp).1).2
  unfold inc
  field_simp
  ring

/-- Separate the squarefree products at Y before charging the tail. -/
theorem small_le (Y l h : ℕ) : small l h ≤ mainProduct Y h + rem Y l h := by
  let s := (cut l).filter (fun p => p ∣ h)
  have hpr {t : Finset ℕ} (ht : t ∈ s.powerset) {p : ℕ} (hp : p ∈ t) :
      p ∈ oddPart (l^3) ∧ p ∣ h := mem_filter.mp (mem_powerset.mp ht hp)
  change mainProduct (l^3) h ≤ _
  rw [expand_product,expand_product]
  change (∑ t ∈ s.powerset, ∏ p ∈ t, inc p) ≤ _
  rw [←sum_filter_not_add_sum_filter s.powerset
    (fun t => Y < ∏ p ∈ t, p)]
  refine add_le_add ?_ ?_
  · refine sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro t ht
      obtain ⟨hs,hY⟩ := mem_filter.mp ht
      have hpos : 0 < ∏ p ∈ t, p :=
        prod_pos (fun _ hp => (odd_prime (hpr hs hp).1).1.pos)
      refine mem_powerset.mpr fun p hp => mem_filter.mpr ⟨?_,(hpr hs hp).2⟩
      have hle := Nat.le_of_dvd hpos (dvd_prod_of_mem (fun p : ℕ => p) hp)
      exact mem_erase.mpr ⟨(mem_erase.mp (hpr hs hp).1).1,
        Nat.mem_primesLE.mpr ⟨hle.trans (le_of_not_gt hY),(odd_prime (hpr hs hp).1).1⟩⟩
    intro t ht _
    exact prod_nonneg fun _ hp => inc_nonneg (mem_filter.mp (mem_powerset.mp ht hp)).1
  · unfold rem
    let f (t : Finset ℕ) := wt t * (if (∏ p ∈ t, p) ∣ h then (1:ℝ) else 0)
    refine le_trans (b := ∑ t ∈ s.powerset.filter (fun t => Y < ∏ p ∈ t, p), f t)
      (sum_le_sum fun t ht => ?_) (sum_le_sum_of_subset_of_nonneg ?_ ?_)
    · have hs := (mem_filter.mp ht).1
      have hd : (∏ p ∈ t, p) ∣ h := prod_primes_dvd h
        (fun _ hp => (odd_prime (hpr hs hp).1).1.prime) (fun _ hp => (hpr hs hp).2)
      unfold f
      rw [ite_eq_left hd,mul_one,wt]
      exact prod_le_prod₀ (fun _ hp => inc_nonneg (hpr hs hp).1)
        (fun _ hp => inc_le (hpr hs hp).1)
    · exact filter_subset_filter _ (powerset_mono.mpr (filter_subset _ _))
    · exact fun t _ _ => mul_nonneg (wt_nonneg t) (by split <;> norm_num)

end
end Linnik2.Short

namespace Linnik2.Short
open Finset Filter GBLin
open GBLin.FiberTail (oddMod ord oddMod_coprime)
open GBLin.ShiftRamTail (wt wt_nonneg)
open scoped BigOperators Classical
noncomputable section

private lemma nonneg_rem (Y l h : ℕ) : 0 ≤ rem Y l h :=
  sum_nonneg fun t _ => mul_nonneg (wt_nonneg t) (by split <;> norm_num)

private lemma tuple_rep {l x : ℕ} (hx : x ∈ shifts l) :
    ∃ i : Fin l × Fin l, tupleShift 1 1 1 i = (x : ℤ) := by
  obtain ⟨J,hJ,rfl⟩ := mem_image.mp hx
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hJ
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hcard
  have ha := mem_Icc.mp (hsub (by simp : a ∈ ({a,b} : Finset ℕ)))
  have hb := mem_Icc.mp (hsub (by simp : b ∈ ({a,b} : Finset ℕ)))
  refine ⟨(⟨a-1,by omega⟩,⟨b-1,by omega⟩),?_⟩
  rw [sum_pair hab]
  simp only [tupleShift,one_mul,show 1+(a-1)=a by omega,show 1+(b-1)=b by omega,
    Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]

private lemma row_le {l : ℕ} (hl : 0 < l) (Y x : ℕ) :
    (∑ y ∈ shifts l, rem Y l (diff (x,y))) ≤
      ∑ i : Fin l × Fin l, rem Y l (tupleShift 1 1 1 i - x).natAbs := by
  let : NeZero l := ⟨hl.ne'⟩
  choose! e he using (fun y (hy : y ∈ shifts l) => tuple_rep hy)
  apply sum_le_sum_of_injOn e _ (subset_univ _) _ (fun _ _ _ => nonneg_rem ..)
  · intro y hy z hz h
    exact Nat.cast_injective (R:=ℤ) ((he y hy).symm.trans ((congrArg _ h).trans (he z hz)))
  intro y hy
  rw [he y hy,diff]
  rcases le_total x y with h|h
  · rw [Int.natAbs_natCast_sub_natCast_of_ge h,Nat.sub_eq_zero_of_le h,zero_add]
  rw [Int.natAbs_natCast_sub_natCast_of_le h,Nat.sub_eq_zero_of_le h,add_zero]

private lemma cut_size {l : ℕ} (hl : 0 < l) : (cut l).card ≤ l^4 := by
  have hs : cut l ⊆ Icc 1 (l^3) := by
    intro p hp
    obtain ⟨h,hp'⟩ := Nat.mem_primesLE.mp (mem_erase.mp hp).2
    exact mem_Icc.mpr ⟨hp'.pos,h⟩
  refine (card_le_card hs).trans ?_
  rw [Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.pow_le_pow_right hl (by decide)

/-- The incomplete period in one exponent costs only the total Euler weight
divided by the length. This bound is uniform in the fixed translate. -/
private lemma row_mean {l : ℕ} (hl : 0 < l) (Y x : ℕ) :
    (𝔼 i : Fin l × Fin l, rem Y l (tupleShift 1 1 1 i - x).natAbs) ≤
      (∑ t ∈ (cut l).powerset.filter (fun t => Y < ∏ p ∈ t, p), wt t / (ord 1 t:ℝ)) +
        ∑ t ∈ (cut l).powerset, wt t / (l:ℝ) := by
  simp only [rem,expect_sum_comm]
  refine le_trans ?_ (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun t => Y < ∏ p ∈ t, p) (cut l).powerset)
    (fun t _ _ => div_nonneg (wt_nonneg t) (Nat.cast_nonneg _))))
  rw [←sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  have hs := mem_powerset.mp (mem_filter.mp ht).1
  have h₂ : 2 ∉ t := fun h => (mem_erase.mp (hs h)).1 rfl
  have hm : oddMod t = ∏ p ∈ t, p := by rw [oddMod,erase_eq_of_notMem h₂]
  obtain ⟨hq,hc⟩ := oddMod_coprime (t:=t) (fun p hp =>
    (Nat.mem_primesLE.mp (mem_erase.mp (hs hp)).2).2)
  rw [←hm,←mul_expect]
  refine (mul_le_mul_of_nonneg_left (TupleShift.divisibility hl hq hc 1 1 1 x)
    (wt_nonneg t)).trans_eq ?_
  rw [mul_add,mul_one_div,mul_one_div]
  rfl

theorem rem_small {ε : ℝ} (he : 0 < ε) :
    ∃ Y : ℕ, 3 ≤ Y ∧ ∀ᶠ l : ℕ in atTop,
      (∑ d ∈ pairs l, rem Y l (diff d)) ≤ ε*((shifts l).card:ℝ)^2 := by
  have hδ : 0 < ε/8 := by positivity
  obtain ⟨Y,_,hY⟩ := ShiftRamTail.order_tail (d:=1) (by decide) hδ
  refine ⟨max Y 3, le_max_right .., ?_⟩
  filter_upwards [eventually_ge_atTop 2,ShiftRamTail.endpoint hδ] with l hl hE
  have hl' : 0 < l := by omega
  have hp (p : ℕ) (h : p ∈ cut l) : Nat.Prime p :=
    (Nat.mem_primesLE.mp (mem_erase.mp h).2).2
  have hT : (∑ t ∈ (cut l).powerset.filter (fun t => max Y 3 < ∏ p ∈ t, p),
      wt t / (ord 1 t:ℝ)) ≤ ε/8 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ =>
      div_nonneg (wt_nonneg t) (Nat.cast_nonneg _))) (hY _ hp)
    intro t ht
    exact mem_filter.mpr ⟨(mem_filter.mp ht).1,
      lt_of_le_of_lt (le_max_left ..) (mem_filter.mp ht).2⟩
  have hrow (x : ℕ) : (∑ y ∈ shifts l, rem (max Y 3) l (diff (x,y))) ≤
      ε*((shifts l).card:ℝ) := by
    have h := (row_mean hl' (max Y 3) x).trans
      (add_le_add hT (hE _ hp (cut_size hl')))
    rw [Fintype.expect_eq_sum_div_card,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at h
    refine (row_le hl' _ _).trans ((div_le_iff₀ (by positivity)).mp h |>.trans ?_)
    rw [shift_count]
    have hlr : (2:ℝ) ≤ l := by exact_mod_cast hl
    nlinarith only [mul_nonneg (mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) l))
      (sub_nonneg.mpr hlr)]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
    (fun _ _ _ => nonneg_rem ..)) ?_
  change (∑ i ∈ shifts l ×ˢ shifts l, rem (max Y 3) l (diff i)) ≤ _
  rw [sum_product]
  refine (sum_le_sum (fun x _ => hrow x)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  ring

end
end Linnik2.Short
