import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger080
import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletMenu
import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletClock
-- SPDX-License-Identifier: Apache-2.0

/- Ytail -/
section
namespace Linnik2.Violet
open Finset Real Aster Juniper
open GBLin GBLin.Alias GBLin.AliasPack Arcade
def charge (q : ℕ) : ℕ := if q % 3=0 then 4 else 1
def support (H q : ℕ) :=
  if H.factorial % q ≠ 0 then charge q * Redwood.grain q else 0

theorem tail_bill : Sumac.test (support 127) = 678875054 := by decide +kernel

end Linnik2.Violet
end

/- Ysmall -/
section
namespace Linnik2.Violet
open Finset Real Aster Juniper
open GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Avenue
variable {S : Finset ℕ}

def part (q : ℕ) := (charge q : ℝ) * tailMoment q 2

lemma full127 (h : ∀ q ∈ S, Odd q ∧ Squarefree q ∧ q < 16384 ∧
    ¬q ∣ Nat.factorial 127) : (∑ q ∈ S, part q) ≤ 0.000678875054 := by
  have hg (q) (hq : q ∈ S) : good q = true :=
    (good_iff q).mpr ⟨(h q hq).2.2.1,(h q hq).1,(h q hq).2.1⟩
  have hs : S ⊆ oddSquarefreeDenominators 16383 := by
    rw [head_eq]
    exact fun q hq => mem_filter.mpr ⟨mem_range.mpr (h q hq).2.2.1,hg q hq⟩
  have hr (q) (hq : q ∈ S) : part q ≤ (support 127 q:ℝ)/1000000000000 := by
    have hn : (Nat.factorial 127) % q ≠ 0 :=
      fun e => (h q hq).2.2.2 (Nat.dvd_of_mod_eq_zero e)
    rw [support,ite_eq_left hn,Nat.cast_mul,part,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (Redwood.grain_bound (hg q hq)) (Nat.cast_nonneg _)
  refine (sum_le_sum hr).trans ?_
  have hc : ∑ q ∈ S, support 127 q ≤ Sumac.test (support 127) := by
    rw [Sumac.test_eq]
    exact sum_le_sum_of_subset_of_nonneg hs (by intros;omega)
  rw [←sum_div,←Nat.cast_sum]
  rw [tail_bill] at hc
  exact (div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hc) (by norm_num)).trans
    (by norm_num)

lemma tail127 (h : ∀ q ∈ S, Odd q ∧ Squarefree q ∧ ¬q ∣ Nat.factorial 127) :
    (∑ q ∈ S, part q) ≤ 0.0024518 := by
  rw [←sum_filter_add_sum_filter_not S (· < 16384)]
  have ha : (∑ q ∈ S.filter (· < 16384), part q) ≤ 0.000678875054 :=
    full127 fun q hq => by
      obtain ⟨hm,hl⟩ := mem_filter.mp hq
      obtain ⟨ho,hs,ht⟩ := h q hm
      exact ⟨ho,hs,hl,ht⟩
  let T := S.filter (¬ · < 16384)
  have hb := Redwood.large_fourth (S:=T)
    (fun q hq => ⟨(h q (mem_filter.mp hq).1).1,(h q (mem_filter.mp hq).1).2.1⟩)
    (fun q hq => Nat.le_of_not_lt (mem_filter.mp hq).2)
  have hc : ∑ q ∈ T, part q ≤ 4*(∑ q ∈ T, tailMoment q 2) := by
    rw [mul_sum]
    refine sum_le_sum fun q _ => mul_le_mul_of_nonneg_right ?_ (tailMoment_nonneg _ _)
    simp only [charge]
    split <;> norm_num
  exact (add_le_add ha (hc.trans (mul_le_mul_of_nonneg_left hb (by norm_num)))).trans (by norm_num)

end
end Linnik2.Violet
end

/- Yvolume -/
section
namespace Linnik2.Violet
open Finset Real Aster Juniper
open GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Caper (disp)
open Cinnamon (avg4)
open Redwood (corr subwide)
open scoped BigOperators Classical
noncomputable section
variable {n Q d : ℕ} [NeZero d] [NeZero Q]

lemma cut_three (b : (ZMod d)ˣ) (i j k l : Fin n) :
    window b i j k l + Caper.window b i j k l + Caper.window (-b) k l i j =
    3*baseWeight d (b.val+disp i j k l) := by
  have hq (m : ℕ) : disp (Q:=m) k l i j = -disp i j k l := by unfold disp; abel
  have h : ∀ x : ZMod 3,
      (x=0 ∧ x≠1 ∧ -x≠1) ∨ (x≠0 ∧ x=1 ∧ -x≠1) ∨ (x≠0 ∧ x≠1 ∧ -x=1) := by decide
  simp only [window,Caper.window,hq,Units.val_neg,←neg_add,Caper.weight_neg]
  rcases h (disp i j k l) with ⟨a,b',c⟩|⟨a,b',c⟩|⟨a,b',c⟩
  · rw [ite_eq_left a,ite_eq_right b',ite_eq_right c,add_zero,add_zero]
  · rw [ite_eq_right a,ite_eq_left b',ite_eq_right c,zero_add,add_zero]
  rw [ite_eq_right a,ite_eq_right b',ite_eq_left c,zero_add,zero_add]

lemma avg_three (n : ℕ) (b : (ZMod d)ˣ) :
    avg4 (window (n:=n) b) + avg4 (Caper.window (n:=n) b) + avg4 (Caper.window (n:=n) (-b)) =
      3*corr n b := by
  rw [←Caper.reflect_avg (Caper.window (n:=n) (-b))]
  simp only [avg4,corr,←expect_add_distrib,cut_three,←mul_expect]

theorem exact_volume [NeZero n] (h : Wide (3*d) n) :
    volume n d = 4*Redwood.energy (3*d) - 3*Redwood.energy d := by
  have he : (𝔼 b : (ZMod d)ˣ, avg4 (Caper.window (n:=n) (-b))) = Redwood.volume n d :=
    Fintype.expect_equiv (Equiv.neg _) _ _ (fun _ => rfl)
  have ha := expect_congr (s:=univ) (t:=univ) rfl (fun b _ => avg_three n (d:=d) b)
  rw [expect_add_distrib,expect_add_distrib,he,←mul_expect,
    Redwood.energy_formula (subwide h (dvd_mul_left d 3))] at ha
  change volume n d + Redwood.volume n d + Redwood.volume n d = 3*Redwood.energy d at ha
  linarith only [ha,Redwood.exact_volume h]

lemma sum_part (hd : Nat.Coprime 3 d) :
    ∑ q ∈ (3*d).divisors, part q = 4*Redwood.energy (3*d) - 3*Redwood.energy d := by
  have hd' : (3*d).divisors.filter (fun q => ¬3 ∣ q) = d.divisors := by
    ext q
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h,_⟩,hc⟩
      exact ⟨(Nat.prime_three.coprime_iff_not_dvd.mpr hc).symm.dvd_of_dvd_mul_left h,NeZero.ne _⟩
    · rintro ⟨h,_⟩
      exact ⟨⟨h.trans (dvd_mul_left d 3),NeZero.ne _⟩,
        fun hh => Nat.prime_three.coprime_iff_not_dvd.mp hd (hh.trans h)⟩
  have e (q : ℕ) : part q =
      4*tailMoment q 2 - (if ¬3 ∣ q then 3*tailMoment q 2 else 0) := by
    simp only [part,charge,←Nat.dvd_iff_mod_eq_zero]
    by_cases h : 3 ∣ q <;> simp [h]
    ring
  simp only [e,sum_sub_distrib,←sum_filter,hd',←mul_sum,Redwood.energy]

theorem series [NeZero n] (h : Wide (3*d) n) :
    volume n d = ∑ q ∈ (3*d).divisors, part q := by
  rw [exact_volume h,sum_part (Nat.coprime_of_squarefree_mul h.sq)]

theorem monotone [NeZero n] (h : Wide (3*Q) n) (hz : d ∣ Q) :
    volume n d ≤ volume n Q := by
  have hd := Nat.mul_dvd_mul_left 3 hz
  rw [series h,series (subwide h hd)]
  exact sum_le_sum_of_subset_of_nonneg (Nat.divisors_subset_of_dvd (NeZero.ne _) hd)
    fun q _ _ => mul_nonneg (Nat.cast_nonneg _) (tailMoment_nonneg q 2)

theorem shifted [NeZero n] (h : Wide (3*Q) n) (hd : Redwood.All127 d) (hz : d ∣ Q) :
    volume n Q - volume n d ≤ 0.0024518 := by
  have hh := Nat.mul_dvd_mul_left 3 hz
  rw [series h,series (subwide h hh),←sum_sdiff_eq_sub (Nat.divisors_subset_of_dvd (NeZero.ne _) hh)]
  apply tail127
  intro q hq
  obtain ⟨hu,hv⟩ := mem_sdiff.mp hq
  have hr := Nat.dvd_of_mem_divisors hu
  have hs := subwide h hr
  refine ⟨hs.odd,hs.sq,fun hf => hv (Nat.mem_divisors.mpr ⟨?_,NeZero.ne _⟩)⟩
  by_cases h3 : 3 ∣ q
  · obtain ⟨r,hr'⟩ := h3
    subst q
    exact Nat.mul_dvd_mul_left 3 (Redwood.divisor h hd (NeZero.ne _)
      (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hr) ((dvd_mul_left r 3).trans hf))
  exact (Redwood.divisor h hd (NeZero.ne _)
    ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.dvd_of_dvd_mul_left hr) hf).trans
      (dvd_mul_left _ _)

end
end Linnik2.Violet
end

/- Ystar -/
section
namespace Linnik2.Violet
open Finset Real Aster Juniper
open GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Cinnamon (avg4 time)
open Mint (Legal R105 expn)
open Mint.Violet (four yes score)
open Caper (clockKey valid35 disp lower star_total reflect_avg Shape)
open scoped BigOperators Classical
noncomputable section
variable {n d : ℕ} [NeZero d]

def gain : ℝ := 82944/96775

lemma gain_pos : 0 < gain := by norm_num [gain]

def cell (z : R105) (i j k l : Fin n) :=
  (four z (time 12 i) (time 12 j) (time 12 k) (time 12 l) : ℝ)

lemma cell_table : ∀ (b : ZMod 35) (r : R105), yes (clockKey b) r =
    if r.val % 3 = 0 ∧ (b+(r.val : ZMod 35)).val.Coprime 35 then 1 else 0 := by
  decide +kernel

lemma on_table (b : ZMod 35) (r : R105) :
    (if lower (by decide : 3 ∣ 105) r = 0 then
      3*baseWeight 35 (b+lower (by decide : 35 ∣ 105) r) else 0) =
    (105/24:ℝ)*yes (clockKey b) r := by
  have he {d : ℕ} (h : d ∣ 105) : lower h r = (↑r.val : ZMod d) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val r]
    exact map_natCast _ _
  have hu (z : ZMod 35) : IsUnit z ↔ z.val.Coprime 35 := by
    rw [←ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
  simp only [he,cell_table,baseWeight,hu,show Nat.totient 35 = 24 by decide,
    ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
  split_ifs <;> norm_num <;> tauto

lemma window35 (b : (ZMod 35)ˣ) (i j k l : Fin n) :
    window b i j k l = (105/24:ℝ)*cell (clockKey b.val) i j k l := by
  have lo {d : ℕ} (h : d ∣ 105) :
      lower h (disp i j k l) = disp i j k l := by
    simp only [lower,disp,spark,map_add,map_sub,map_pow,map_ofNat]
  have he := on_table b.val (disp i j k l)
  simp only [lo] at he
  rw [window,he]
  simp only [disp,Caper.small_spark,cell,four]

def diff (he : 35 ∣ d) (b : (ZMod d)ˣ) (i j k l : Fin n) :=
  window b i j k l - window (ZMod.unitsMap he b) i j k l
def frame (he : 35 ∣ d) (b : (ZMod d)ˣ) (i : Fin n) :=
  score (clockKey (ZMod.unitsMap he b).val) (time 12 i)

lemma window_left (b : (ZMod d)ˣ) (i j k l : Fin n) :
    window b j i k l = window b i j k l := by
  simp only [window,disp,add_comm (spark j) (spark i)]
  rfl

lemma window_right (b : (ZMod d)ˣ) (i j k l : Fin n) :
    window b i j l k = window b i j k l := by
  simp only [window,disp,sub_right_comm _ (spark l) (spark k)]
  rfl

lemma charge_window (g : Fin n → ℝ) (b : (ZMod d)ˣ) :
    Caper.charge g (window b) = 𝔼 i, g i * Caper.star (window b) i := by
  have h (D : Shape n) (he : ∀ i j k l, D j i k l = D i j k l) :
      avg4 (fun i j k l => g j*D i j k l) = avg4 (fun i j k l => g i*D i j k l) := by
    unfold avg4
    rw [expect_comm]
    exact expect_congr rfl fun i _ => expect_congr rfl fun j _ => expect_congr rfl fun k _ =>
      expect_congr rfl fun l _ => congrArg (g i * ·) (he i j k l)
  have a := h (window b) (window_left b)
  have c := h (fun i j k l => window b k l i j) (fun i j k l => window_right b k l i j)
  have u := reflect_avg (fun i j k l => g k * window b i j k l)
  have v := reflect_avg (fun i j k l => g l * window b i j k l)
  unfold avg4 at a c u v
  simp only [Caper.charge,avg4,Caper.star,add_mul,mul_add,expect_add_distrib,mul_expect,
    mul_left_comm (g _ ) (2:ℝ)]
  simp only [←mul_expect] at a c u v
  simp only [←mul_expect]
  linarith only [a,c,u,v]

lemma charge_diff (he : 35 ∣ d) (g : Fin n → ℝ) (b : (ZMod d)ˣ) :
    Caper.charge g (diff he b) = 𝔼 i, g i *
      (Caper.star (window b) i - Caper.star (window (ZMod.unitsMap he b)) i) := by
  have ht : Caper.charge g (diff he b) =
      Caper.charge g (window b) - Caper.charge g (window (ZMod.unitsMap he b)) := by
    simp only [Caper.charge,avg4,diff,mul_sub,expect_sub_distrib]
  rw [ht,charge_window,charge_window]
  simp only [mul_sub,expect_sub_distrib]

variable [NeZero n]

lemma cell_mean (hn : 12 ∣ n) (z : R105) (i : Fin n) :
    Caper.star (cell z) i = 2*Mint.Violet.counts z (time 12 i) / 12^3 := by
  let F (j k l : Fin 12) := ((four z (time 12 i) j k l:ℝ)+four z k l (time 12 i) j)
  change 2*(𝔼 j : Fin n, 𝔼 k : Fin n, 𝔼 l : Fin n, F (time 12 j) (time 12 k) (time 12 l)) = _
  have he (j k) := Cinnamon.time_mean hn (F j k)
  have ht (j) := Cinnamon.time_mean hn (fun k => 𝔼 l, F j k l)
  simp only [he,ht]
  rw [Cinnamon.time_mean hn (fun j => 𝔼 k, 𝔼 l, F j k l)]
  simp only [F,Mint.Violet.counts,expect_eq_sum_div_card,card_univ,Fintype.card_fin,Nat.cast_ofNat,←sum_div]
  ring

theorem star35 (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (i : Fin n) :
    gain*Caper.star (window b) i = score (clockKey b.val) (time 12 i) + 4 := by
  have hs : Caper.star (window b) i = 105/24 * Caper.star (cell (clockKey b.val)) i := by
    simp only [Caper.star,window35,←mul_add,←mul_expect]
    ring
  rw [hs,cell_mean hn,score,gain]
  ring

def total (n : ℕ) (b : (ZMod d)ˣ) := gain * avg4 (window (n:=n) b)
def firstMarginal (b : (ZMod d)ˣ) (i : Fin n) :=
  gain * Caper.star (window b) i - 4*total n b
def excess (he : 35 ∣ d) (b : (ZMod d)ˣ) (i : Fin n) :=
  firstMarginal b i - frame he b i

lemma first_zero (b : (ZMod d)ˣ) :
    (𝔼 i : Fin n, firstMarginal b i) = 0 := by
  simp only [firstMarginal,total,expect_sub_distrib,expect_const univ_nonempty,
    ←mul_expect,star_total]
  ring



lemma clock_zero (hn : 12 ∣ n) {z : R105} (hz : Legal z) :
    (𝔼 i : Fin n, score z (time 12 i)) = 0 := by
  obtain ⟨e,a,ha⟩ := Mint.Violet.score_exists hz.1 hz.2.1 hz.2.2
  rw [Cinnamon.time_mean hn (score z)]
  refine (Fintype.expect_equiv (Equiv.subRight a) _ (Mint.Violet.core e) ha).trans ?_
  simp only [Mint.Violet.core,expect_eq_sum_div_card,←sum_div,←Int.cast_sum,Mint.Violet.stem_zero,
    Int.cast_zero,zero_div]

theorem total35 (hn : 12 ∣ n) (b : (ZMod 35)ˣ) : total n b = 1 := by
  have h := first_zero (n:=n) b
  simp only [firstMarginal,star35 hn,expect_sub_distrib,expect_add_distrib,
    expect_const univ_nonempty,clock_zero hn (valid35 b)] at h
  linarith only [h]

omit [NeZero d] in
lemma frame_zero (hn : 12 ∣ n) (he : 35 ∣ d) (b : (ZMod d)ˣ) :
    (𝔼 i : Fin n, frame he b i) = 0 :=
  clock_zero hn (valid35 _)

omit [NeZero d] in
lemma frame_sq (hn : 12 ∣ n) (he : 35 ∣ d) (b : (ZMod d)ˣ) :
    (𝔼 i : Fin n, frame he b i ^ 2) = 2726592 / (12 * 2765^2) := by
  have hz := valid35 (ZMod.unitsMap he b)
  obtain ⟨e,a,ha⟩ := Mint.Violet.score_exists hz.1 hz.2.1 hz.2.2
  simp only [frame,ha]
  rw [Cinnamon.time_mean hn (fun i => Mint.Violet.core e (i-a)^2)]
  rw [Fintype.expect_equiv (Equiv.subRight a) (fun i => Mint.Violet.core e (i-a)^2) (fun i => Mint.Violet.core e i^2) (fun _ => rfl)]
  simp only [Mint.Violet.core,expect_eq_sum_div_card,card_univ,Fintype.card_fin,
    div_pow,←sum_div,←Int.cast_pow,←Int.cast_sum,Mint.Violet.square_stem]
  norm_num


lemma scaled_floor (h : Wide (3*d) n) (he : 35 ∣ d) (hn : 12 ∣ n) :
    1 ≤ gain * volume n d := by
  have ht : gain * volume n 35 = 1 := by
    rw [volume,mul_expect]
    exact (expect_congr rfl (fun b _ => total35 hn b)).trans (expect_const univ_nonempty _)
  exact ht.ge.trans (mul_le_mul_of_nonneg_left (monotone h he) gain_pos.le)

end
end Linnik2.Violet
end

/- Ysheet -/
section
namespace Linnik2.Violet
open Finset Real Aster Juniper
open GBLin GBLin.Alias GBLin.AliasPack Arcade
open Caper (disp)
open Cinnamon (avg4)
open Briar (Point)
open Redwood (modulus units natural_eq layer layer_mean diluted charge_mean apart ValidPrice down drift extras extras_eq)
open scoped BigOperators Classical
noncomputable section
variable {p n Q d m : ℕ} [NeZero Q] [NeZero d] [NeZero m] (w : Plot)

lemma split_window (hd : d ∣ Q) (hm : m ∣ Q) (hc : d.Coprime m) (he : Q = d*m)
    (b : (ZMod Q)ˣ) (i j k l : Fin n) :
    window b i j k l = window (ZMod.unitsMap hd b) i j k l *
      baseWeight m ((ZMod.unitsMap hm b).val+disp i j k l) := by
  subst Q
  simp only [window,WheelCRT.baseWeight_mul hc,down]
  split <;> ring

theorem sheet (hd : d ∣ Q) (hm : modulus w ∣ Q)
    (hc : d.Coprime (modulus w)) (he : Q = d*modulus w) (b : (ZMod Q)ˣ) :
    window (n:=n) b = layer w (window (ZMod.unitsMap hd b)) (drift w n)
      (natural w (units w (ZMod.unitsMap hm b))) := by
  funext i j k l
  rw [split_window hd hm hc he,layer,Redwood.drift,natural_eq]

def newWindow (n : ℕ) (a : (ZMod d)ˣ) (t : w.Space) :=
  layer w (window a) (drift w n) (diluted w t)

def error (n : ℕ) (a : (ZMod d)ˣ) (t : w.Space) :=
  Redwood.charge w (window a) (drift w n) t

variable (hd : d ∣ Q) (hm : modulus w ∣ Q) (hc : d.Coprime (modulus w))
variable (he : Q = d*modulus w)

lemma new_mass (n : ℕ) (d : ℕ) [NeZero d] :
    (𝔼 a : (ZMod d)ˣ, 𝔼 t, avg4 (newWindow w n a t)) = volume n d := by
  simp only [newWindow,layer_mean,volume]

include hd hm hc he in
lemma natural_mass (n : ℕ) :
    (𝔼 a : (ZMod d)ˣ, 𝔼 t, avg4 (layer w (window a) (drift w n) (natural w t))) =
      volume n Q := by
  rw [←apart w hd hm hc]
  exact expect_congr rfl fun b _ => congrArg avg4 (sheet w hd hm hc he b).symm

include hd hm hc he in
theorem mean_error (n : ℕ) :
    (𝔼 a : (ZMod d)ˣ, 𝔼 t, error w n a t) = volume n Q - center w*volume n d := by
  simp only [error,charge_mean,expect_sub_distrib,←mul_expect,natural_mass w hd hm hc he]
  rfl


variable {B ε z : ℝ}
theorem price (hd : d ∣ Q) (hm : modulus w ∣ Q)
    (hc : d.Coprime (modulus w)) (he : Q = d*modulus w)
    (F : (ZMod d)ˣ → w.Space → ℝ)
    (hf : ∀ a t, ValidPrice (newWindow w n a t) (F a t))
    (hb : (𝔼 a, 𝔼 t, F a t)+2.440955*(volume n Q - center w*volume n d) ≤ z) :
    PriceAt n Q z := by
  let X (a : (ZMod d)ˣ) (t : w.Space) := F a t+2.440955*error w n a t
  refine ⟨fun b => X (ZMod.unitsMap hd b) (units w (ZMod.unitsMap hm b)),?_,?_⟩
  · rw [apart w hd hm hc X]
    simpa only [X,expect_add_distrib,←mul_expect,mean_error w hd hm hc he] using hb
  intro b
  let a := ZMod.unitsMap hd b
  let t := units w (ZMod.unitsMap hm b)
  rw [sheet w hd hm hc he]
  exact Clip.compare w _ _ t (window_nn _) (hf a t)

def Reserve (w : Plot) (n d : ℕ) [NeZero d] (B ε : ℝ) :=
  ∃ F : (ZMod d)ˣ → w.Space → ℝ,
    (∀ a t, ValidPrice (newWindow w n a t) (F a t)) ∧
    (𝔼 a, 𝔼 t, F a t) ≤ B*volume n d + ε


theorem to_price (hz : d ∣ Q) (hs : Squarefree Q)
    (hv : 1 ≤ Clip.normFactor*volume n d) (hu : volume n Q - volume n d ≤ 0.0024518)
    (hc : 1-0.00134 ≤ center (extras Q d)) (h : Reserve (extras Q d) n d 0.868437 ε) :
    PriceAt n Q (0.874999*volume n Q+ε) := by
  obtain ⟨F,hf,hb⟩ := h
  have he := extras_eq hz hs
  have hx : d.Coprime (modulus (extras Q d)) :=
    Nat.coprime_of_squarefree_mul (he ▸ hs : Squarefree (d*modulus (extras Q d)))
  have hm : modulus (extras Q d) ∣ Q := (dvd_mul_left _ d).trans (dvd_of_eq he.symm)
  exact price _ hz hm hx he F hf (Clip.bound hv hb hu hc)

end
end Linnik2.Violet
end

/- Yfinish -/
section
namespace Linnik2.Violet
open Finset Real Aster Juniper
open Blue Kiln Blue.Lathe Arcade Filter
open Redwood (core core_std core_full All127 standard divides extras has_35 extras_high min_level)
open scoped BigOperators Classical
noncomputable section
variable {n Q d : ℕ} [NeZero d] [NeZero Q] {A ε : ℝ}

def Bound (d : ℕ) [NeZero d] (B : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℕ in atTop, ∀ (Q : ℕ) [NeZero Q], Shell (rack q) Q →
    Reserve (extras Q d) q.factorial d B ε

lemma Bound.ready (h : Bound d 0.868437) (hs : standard d) (hd : All127 d) :
    Criterion 0.874999 := by
  intro ε hε
  filter_upwards [eventually_ge_atTop d,eventually_ge_atTop 12,h ε hε] with q hq hn ht
  intro Q _ s
  have hw := Weave.wide s
  have hz := divides hs hq s
  have hi := shifted hw hd hz
  have hl := scaled_floor (Redwood.subwide hw (Nat.mul_dvd_mul_left 3 hz)) (has_35 hd)
    (Nat.dvd_factorial (by decide : 0 < 12) hn)
  exact to_price hz s.sq hl hi (min_level _ (extras_high hw hd hz)) (ht Q s)

theorem Bound.frozen (h : Bound core 0.868437) :
(
by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0
    let R := fun N h : ℕ => ∑ p ∈ Finset.Icc 1 (N-h), w p * w (p+h)
    let twin := fun p : ℕ =>
      if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1
    let singular := fun h : ℕ => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
    let h := fun d : ℕ × ℕ => (d.1-d.2)+(d.2-d.1)
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Nat.log 2 N / 20
      let D := ((Finset.Icc 1 L).powersetCard 2).image (fun J => ∑ j ∈ J, (2 : ℕ)^j)
      let H := (D.product D).filter (fun d => d.1 ≠ d.2 ∧ h d % 3 = 0)
      (∑ d ∈ H, R N (h d)) ≤ (15/8 : ℝ)*(N : ℝ)*(∑ d ∈ H, singular (h d))
) :=
  (h.ready core_std core_full).plan.mix.frozen (by norm_num) (by norm_num)

end
end Linnik2.Violet
end

/- Yread -/
section
/- LocustWindow -/
section
namespace Linnik2.Locust.Violet
open Finset Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped Classical BigOperators
noncomputable section
variable {Q d b r t n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero r] [NeZero t]
variable {I J : Type} [Fintype I] [Fintype J]
variable {hd : d ∣ Q} {F : ZMod Q → ℝ} {G : ZMod d → ℝ}
open Briar (Point)
open Caper (disp)
open Linnik2.Violet (window newWindow)
open Aster Juniper
open Redwood (modulus project full diluted erase)
variable (w : Plot)

def wideWindow (x : ZMod Q) : Point n :=
  fun i j k l => if disp (Q:=3) i j k l = 0 then 3*baseWeight Q (x+disp i j k l) else 0

lemma same (a : (ZMod Q)ˣ) : wideWindow (n:=n) a.val = window a := rfl

lemma lands_window (hd : d ∣ Q) (i j k l : Fin n) :
    Lands hd (fun x => wideWindow x i j k l) (fun y => wideWindow y i j k l) := by
  have h := (weighted hd).shift (disp i j k l)
  rw [down_disp] at h
  unfold wideWindow
  by_cases hc : disp (Q:=3) i j k l = 0
  · simp only [hc,ite_true]
    exact h.mul 3
  simp only [ite_eq_right hc]
  exact Lands.project hd (fun _ => 0)

def read (A : Point n) : Coherent where
  val _ _ x := Redwood.cost (wideWindow x) A
  map h := by
    unfold Redwood.cost Cinnamon.avg4
    apply averaged
    intro i
    apply averaged
    intro j
    apply averaged
    intro k
    apply averaged
    intro l
    exact (lands_window h i j k l).mul (A i j k l)

lemma over_a (h : b ∣ d) (A : Point n) (a : (ZMod d)ˣ) :
    (read A).drop h a.val = Redwood.cost (window a) A -
      Redwood.cost (window (ZMod.unitsMap h a)) A := rfl


end
end Linnik2.Locust.Violet
end
/- LocustJoin -/
section
namespace Linnik2.Locust.Violet
open Finset Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped Classical BigOperators
noncomputable section
variable {Q d b r t n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero r] [NeZero t]
variable {I J : Type} [Fintype I] [Fintype J]
variable {hd : d ∣ Q} {F : ZMod Q → ℝ} {G : ZMod d → ℝ}
open Briar (Point)
open Caper (disp)
open Linnik2.Violet (window newWindow)
open Aster Juniper
open Redwood (modulus project full diluted erase)
variable (w : Plot)

lemma joint_window (hd : d ∣ Q) (hr : r ∣ Q)
    (hc : d.Coprime r) (he : Q = d*r) (x : ZMod Q) (i j k l : Fin n) :
    wideWindow x i j k l = wideWindow (down hd x) i j k l *
      baseWeight r (down hr x + disp i j k l) := by
  subst Q
  have h := WheelCRT.baseWeight_mul hc (x + disp i j k l)
  change baseWeight _ _ = baseWeight d (down hd (x+disp i j k l)) *
    baseWeight r (down hr (x+disp i j k l)) at h
  rw [map_add,map_add,down_disp,down_disp] at h
  simp only [wideWindow,h]
  split <;> ring

lemma unpack_window (hc : d.Coprime (modulus w)) (a : ZMod d) (u : Juniper.Keys w)
    (i j k l : Fin n) :
    wideWindow (unpack w hc a u) i j k l =
      wideWindow a i j k l * full w (Redwood.drift w n i j k l) u := by
  rw [joint_window (left d (modulus w)) (right d (modulus w)) hc rfl,unpack,
    (joined _ _ _).1,(joined _ _ _).2,add_comm _ (disp i j k l),Redwood.split_weight,map_add]
  simp only [RingEquiv.apply_symm_apply,Pi.add_apply,Redwood.full,Redwood.drift]

end
end Linnik2.Locust.Violet
end
/- LocustTransfer -/
section
namespace Linnik2.Locust.Violet
open Finset Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped Classical BigOperators
noncomputable section
variable {Q d b r t n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero r] [NeZero t]
variable {I J : Type} [Fintype I] [Fintype J]
variable {hd : d ∣ Q} {F : ZMod Q → ℝ} {G : ZMod d → ℝ}
open Briar (Point)
open Caper (disp)
open Linnik2.Violet (window newWindow)
open Aster Juniper
open Redwood (modulus project full diluted erase)
variable (w : Plot)

lemma pointwise (hc : d.Coprime (modulus w)) (a : (ZMod d)ˣ) (t : w.Space) :
    newWindow w n a t = fun i j k l =>
      project w (fun x => wideWindow (unpack w hc a.val x) i j k l) t := by
  funext i j k l
  simp only [unpack_window, project_mul, same]
  rfl


end
end Linnik2.Locust.Violet
end
/- LocustCompare -/
section
namespace Linnik2.Locust.Violet
open Finset Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped Classical BigOperators
noncomputable section
variable {Q d b r t n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero r] [NeZero t]
variable {I J : Type} [Fintype I] [Fintype J]
variable {hd : d ∣ Q} {F : ZMod Q → ℝ} {G : ZMod d → ℝ}
open Briar (Point)
open Caper (disp)
open Linnik2.Violet (window newWindow)
open Aster Juniper
open Redwood (modulus project full diluted erase)
variable (w : Plot)

def bill (hb : b ∣ d) (A : Point n) (a : (ZMod d)ˣ) (t : w.Space) :=
  Redwood.cost (newWindow w n a t) A - Redwood.cost (window (ZMod.unitsMap hb a)) A

lemma project_drop (hc : d.Coprime (modulus w)) (hb : b ∣ d)
    (A : Point n) (a : (ZMod d)ˣ) (t : w.Space) :
    project w (fun x => (read A).drop (hb.trans (left d (modulus w))) (unpack w hc a.val x)) t =
      bill w hb A a t := by
  unfold Coherent.drop
  simp only [old_point w hb hc a.val,read]
  rw [subtract w (fun x => Redwood.cost (wideWindow (unpack w hc a.val x)) A),
    project_cost w (fun x => wideWindow (unpack w hc a.val x)),bill,pointwise w hc]
  rfl


end
end Linnik2.Locust.Violet
end
/- LocustSavings -/
section
namespace Linnik2.Locust.Violet
open Finset Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped Classical BigOperators
noncomputable section
variable {Q d b r t n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero r] [NeZero t]
variable {I J : Type} [Fintype I] [Fintype J]
variable {hd : d ∣ Q} {F : ZMod Q → ℝ} {G : ZMod d → ℝ}
open Briar (Point)
open Caper (disp)
open Linnik2.Violet (window newWindow)
open Aster Juniper
open Redwood (modulus project full diluted erase)
variable (w : Plot)

lemma reduces (hc : d.Coprime (modulus w)) (hb : b ∣ d) (A : Point n) :
    (𝔼 a, 𝔼 t, bill w hb A a t^2) ≤
      𝔼 z, baseWeight d (down (left d (modulus w)) z) *
        (read A).drop (hb.trans (left d (modulus w))) z^2 := by
  rw [←average_mix w hc (fun z => (read A).drop (hb.trans (left d (modulus w))) z^2)]
  refine expect_le_expect fun a _ => ?_
  simp_rw [←project_drop w hc hb A a]
  exact Redwood.contraction ..

theorem reduction (hd : d ∣ Q) (hb : b ∣ d) (hs : Squarefree Q)
    (R : J → ℕ) [∀ j, NeZero (R j)]
    (hR : ∀ j, b * R j ∣ d) (hc : ∀ j, b.Coprime (R j))
    (hp : Pairwise fun i j => (R i).Coprime (R j)) (A : Point n) :
    (𝔼 a, 𝔼 t, bill (Redwood.extras Q d) hb A a t^2) ≤
      Kiln.cost d * ((read A).residual (hb.trans hd) - ∑ j, (read A).removed b (R j)) := by
  suffices ∀ (v : Plot), Q = d*modulus v →
      (𝔼 a, 𝔼 t, bill v hb A a t^2) ≤
        Kiln.cost d * ((read A).residual (hb.trans hd) - ∑ j, (read A).removed b (R j)) from
      this _ (Redwood.extras_eq hd hs)
  intro v he
  subst Q
  exact (reduces v (Nat.coprime_of_squarefree_mul hs) hb A).trans
    ((read A).restrict hd hb R (fun i => (hR i).trans hd) hc hp)


end
end Linnik2.Locust.Violet
end
end

/- Yband -/
section
/- LocustStripe -/
section
namespace Linnik2.Locust.Violet
open Finset Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped Classical BigOperators
noncomputable section
variable {Q d b r t n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero r] [NeZero t]
variable {I J : Type} [Fintype I] [Fintype J]
variable {hd : d ∣ Q} {F : ZMod Q → ℝ} {G : ZMod d → ℝ}
open Briar (Point)
open Caper (disp)
open Linnik2.Violet (window newWindow)
open Aster Juniper
open Redwood (modulus project full diluted erase)
variable (w : Plot)
open scoped ComplexConjugate
variable {a : ℕ}

def flagged (A : Point n) : Point n := fun i j k l =>
  if disp (Q:=3) i j k l = 0 then A i j k l * 3 else 0

lemma read_eq (A : Point n) (x : ZMod Q) :
    (read A).val Q x =
    𝔼 i, 𝔼 j, 𝔼 k, 𝔼 l, flagged A i j k l * baseWeight Q (x+disp i j k l) := by
  simp only [read,Redwood.cost,Cinnamon.avg4,wideWindow,flagged,ite_mul,mul_ite,zero_mul,
    mul_zero,mul_assoc]

lemma band_point (A : Point n) (h : b ∣ Q) (x : ZMod Q) :
    (((read A).drop h x:ℝ):ℂ) =
      𝔼 i, 𝔼 j, 𝔼 k, 𝔼 l, (flagged A i j k l:ℂ) * (residual h (x+disp i j k l):ℂ) := by
  have he (i j k l : Fin n) : residual h (x+disp i j k l) =
      baseWeight Q (x+disp i j k l) - baseWeight b (down h x + disp i j k l) := by
    unfold Arcade.residual
    rw [map_add,down_disp]
  simp only [Coherent.drop,read_eq,he,Complex.ofReal_sub,Arcade.real_mean,Complex.ofReal_mul,
    mul_sub,expect_sub_distrib]

end
end Linnik2.Locust.Violet
end
/- LocustExpansion -/
section
namespace Linnik2.Locust.Violet
open Finset Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped Classical BigOperators
noncomputable section
variable {Q d b r t n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero r] [NeZero t]
variable {I J : Type} [Fintype I] [Fintype J]
variable {hd : d ∣ Q} {F : ZMod Q → ℝ} {G : ZMod d → ℝ}
open Briar (Point)
open Caper (disp)
open Linnik2.Violet (window newWindow)
open Aster Juniper
open Redwood (modulus project full diluted erase)
variable (w : Plot)
open scoped ComplexConjugate
variable {a : ℕ}

lemma band_rep (h : b ∣ Q) (hs : Squarefree Q) (A : Point n) (x : ZMod Q) :
    (((read A).drop h x:ℝ):ℂ) =
      compose Q (Q.divisors \ b.divisors) (band Q (flagged A)) x := by
  rw [band_point]
  have hd : Q.divisors \ b.divisors ⊆ Q.divisors := sdiff_subset
  simp only [residual_eq h hs,crop hd,mul_sum,expect_sum_comm]
  refine sum_congr rfl fun r hr => sum_congr rfl fun a _ => ?_
  simp only [Arcade.tone,pow_zero,mul_one,slotChar_add (Nat.dvd_of_mem_divisors (hd hr)),
    band,mul_expect,expect_mul]
  exact expect_congr rfl fun i _ => expect_congr rfl fun j _ =>
    expect_congr rfl fun k _ => expect_congr rfl fun l _ => by ring

theorem exact_sum (h : b ∣ Q) (hs : Squarefree Q) (A : Point n) :
    (read A).residual h = ∑ r ∈ Q.divisors \ b.divisors, energy (band Q (flagged A)) r := by
  have he := exact_energy (S:=Q.divisors \ b.divisors) hs sdiff_subset (band Q (flagged A))
  simp only [←band_rep h hs,Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
  exact he


end
end Linnik2.Locust.Violet
end

namespace Linnik2.Locust.Violet
lemma color_filter (x : ZMod 3) :
    (if x = 0 then (3:ℂ) else 0) =
      1 + ZMod.stdAddChar x + ZMod.stdAddChar ((2:ZMod 3)*x) := by
  rw [two_mul,show x+x = -x by fin_cases x <;> decide,add_inverse]
  by_cases he : x = 0
  · simp [he]
    norm_num
  rw [ite_eq_right he,cancel_color _ he]
end Linnik2.Locust.Violet
/- LocustBand -/
section
namespace Linnik2.Locust.Violet
open Finset Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped Classical BigOperators
noncomputable section
variable {Q d b r t n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero r] [NeZero t]
variable {I J : Type} [Fintype I] [Fintype J]
variable {hd : d ∣ Q} {F : ZMod Q → ℝ} {G : ZMod d → ℝ}
open Briar (Point)
open Caper (disp)
open Linnik2.Violet (window newWindow)
open Aster Juniper
open Redwood (modulus project full diluted erase)
variable (w : Plot)
open scoped ComplexConjugate
variable {a : ℕ}
omit [NeZero r] in
lemma flag_point (hr : r ∣ Q) (a : ℕ) (A : Point n) (i j k l : Fin n) :
    (flagged A i j k l:ℂ) * slotChar r a (disp (Q:=Q) i j k l) =
      (A i j k l:ℂ) * slotChar r a (disp (Q:=3*Q) i j k l) +
      ((A i j k l:ℂ) * slotChar (3*r) (Butternut.lift r a 1) (disp (Q:=3*Q) i j k l)) +
      ((A i j k l:ℂ) * slotChar (3*r) (Butternut.lift r a 2) (disp (Q:=3*Q) i j k l)) := by
  have hg := Nat.mul_dvd_mul_left 3 hr
  have hv : (flagged A i j k l:ℂ) = (A i j k l:ℂ) *
      (if disp (Q:=3) i j k l = 0 then (3:ℂ) else 0) := by
    unfold flagged
    split <;> simp
  have hc := slot_cast (right 3 Q) hr a (disp (Q:=3*Q) i j k l)
  change slotChar r a (down (right 3 Q) (disp i j k l)) = _ at hc
  rw [down_disp] at hc
  have he (s : ℕ) : slotChar 3 s (disp (Q:=3*Q) i j k l) =
      ZMod.stdAddChar ((s:ZMod 3)*disp i j k l) := by
    rw [slotChar_std (left 3 Q),←down_disp (left 3 Q)]
  rw [hv,color_filter,hc,Butternut.split hg,Butternut.split hg,he,he,Nat.cast_one,
    one_mul,Nat.cast_ofNat]
  ring

omit [NeZero r] in
lemma flag_band (hr : r ∣ Q) (a : ℕ) (A : Point n) :
    band Q (flagged A) r a = band (3*Q) A r a +
      band (3*Q) A (3*r) (Butternut.lift r a 1) +
      band (3*Q) A (3*r) (Butternut.lift r a 2) := by
  simp only [band,flag_point hr,expect_add_distrib]

end
end Linnik2.Locust.Violet
end
end
