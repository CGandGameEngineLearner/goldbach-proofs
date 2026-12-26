import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U70
import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.R06
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger071 for the common LinnikFiveUnconditional environment.

/- CaperSteer -/
section
namespace Linnik2.Caper
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r s : ℕ} {S : Finset ℕ}
open Hawthorn (outer)

open Cinnamon (pack time avg4 spike onPrime)
variable {p : ℕ} [NeZero Q]
open Mint (Legal R105 four expn yes score)

variable [NeZero n]

def steer : Form n := family (fun x => x / 0.27542)
def fixed : Form n := family (fun _ => 1 / 4)
def Filled (Q : ℕ) : Prop := ∀ p ∈ pack, p ∣ Q

lemma steer_cost (hn : 12 ∣ n) : (𝔼 i : Fin n, 𝔼 b, ‖extend steer i b‖^2) ≤ 1 := by
  rw [expect_comm]
  refine (expect_le_expect (g:=fun _ => (1:ℝ)) (fun b _ => ?_)).trans_eq
    (expect_const univ_nonempty _)
  have hz := legal b
  obtain ⟨e,a,ha⟩ := Mint.score_exists hz.1 hz.2.1 hz.2.2
  simp only [steer,extend,family,ha,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow]
  rw [Cinnamon.time_mean hn (fun i => Mint.core e (i-a)^2 / 0.27542^2)]
  have h := Fintype.expect_equiv (Equiv.subRight a)
    (fun i => Mint.core e (i-a)^2) (fun i => Mint.core e i^2) (fun _ => rfl)
  rw [←expect_div,h]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<0.27542^2)).mpr (by
    rw [one_mul]; exact Mint.core_cost e)

lemma fixed_cost : (𝔼 i : Fin n, 𝔼 b, ‖extend fixed i b‖^2) ≤ 1 := by
  norm_num [fixed,extend,family]

omit [NeZero Q] in
lemma special (w : Wide Q n) (he : Filled Q) (hn : 2520 ∣ n) (b : Small) :
    (∑ p ∈ pack, cost (n:=n) steer p b) ≤ -0.002428 ∧
    -0.000522 ≤ ∑ p ∈ pack, cost (n:=n) fixed p b := by
  have hz := legal b
  obtain ⟨e,a,ha⟩ := Mint.orbits _ hz.1 hz.2.1 hz.2.2
  have h (H : ℝ → ℝ) : (∑ p ∈ pack, cost (n:=n) (family H) p b) =
      ∑ p ∈ pack, record n p H e :=
    sum_congr rfl fun p hp => shifted (w.odd.of_dvd_nat (he p hp)) (w.cycle.of_dvd (he p hp))
      ((by decide : 12 ∣ 2520).trans hn) H b e a ha
  simp only [steer,fixed,h,pressure,neutral]
  exact Cinnamon.signs e hn

end
end Linnik2.Caper

end

/- CaperAlignment -/
section
namespace Linnik2.Caper
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r s : ℕ} {S : Finset ℕ}
open Hawthorn (outer)

open Cinnamon (pack time avg4 spike onPrime)
variable {p : ℕ} [NeZero Q]
open Mint (Legal R105 four expn yes score)

def remainder (Q : ℕ) [NeZero Q] (x : ZMod Q) := compose Q Q.divisors (twist 0 0) x - panel 1 x

lemma split_remainder (x : ZMod Q) :
    remainder Q x = (∑ p ∈ pack, panel p x) + compose Q (leftover Q) (twist 0 0) x := by
  rw [remainder,decomposition]
  abel

lemma full_cost (hs : Squarefree Q) (hd : 3*35 ∣ Q) (he : Filled Q) (f : Form n) :
    projection hd (extend f) (remainder Q) =
      (𝔼 b, ∑ p ∈ pack, cost f p b) +
      projection hd (extend f) (compose Q (leftover Q) (twist 0 0)) := by
  have hc : (𝔼 b, ∑ p ∈ pack, cost f p b) =
      ∑ p ∈ pack, projection hd (extend f) (panel p) := by
    rw [expect_sum_comm]
    exact sum_congr rfl fun p hp => (project_prime hs hd hp (he p hp) f).symm
  rw [hc]
  simp only [projection,rawScore,spread,split_remainder,mul_add,mul_sum,expect_add_distrib,
    expect_sum_comm,Complex.add_re,Complex.re_sum]

lemma scale_four (hd : 3*35 ∣ Q) (u : ZMod Q → ℂ) :
    projection (n:=n) hd (fun _ _ => 1) u = 4 * projection (n:=n) hd (extend fixed) u := by
  simp only [projection,rawScore,spread,extend,fixed,family,Complex.re_expect,mul_expect]
  refine expect_congr rfl fun b _ => expect_congr rfl fun i _ => expect_congr rfl fun j _ =>
    expect_congr rfl fun k _ => expect_congr rfl fun l _ => ?_
  norm_num [Complex.mul_re]
  ring

variable [NeZero n]

theorem alignment (w : Wide Q n) (hd : 3*35 ∣ Q) (he : Filled Q) (hn : 2520 ∣ n) :
    projection (n:=n) hd (extend steer) (remainder Q) ≤ 0.024195 := by
  have hc : (𝔼 b, ∑ p ∈ pack, cost (n:=n) steer p b) ≤ -0.002428 :=
    (expect_le_expect (fun b _ => (special w he hn b).1)).trans_eq
      (expect_const univ_nonempty _)
  rw [full_cost w.sq hd he]
  have ht := (abs_le.mp (bound w hd _ (steer_cost ((by decide : 12 ∣ 2520).trans hn)))).2
  linarith only [hc,ht]

theorem floor (w : Wide Q n) (hd : 3*35 ∣ Q) (he : Filled Q) (hn : 2520 ∣ n) :
    -0.007178 ≤ projection (n:=n) hd (extend fixed) (remainder Q) := by
  have hc : -0.000522 ≤ (𝔼 b, ∑ p ∈ pack, cost (n:=n) fixed p b) :=
    (expect_const univ_nonempty _).symm.trans_le
      (expect_le_expect (fun b _ => (special w he hn b).2))
  rw [full_cost w.sq hd he]
  have ht := (abs_le.mp (bound w hd (fun _ _ => 1) (by simp))).1
  rw [scale_four] at ht
  linarith only [hc,ht]

end
end Linnik2.Caper

end

/- CaperFace -/
section
namespace Linnik2.Caper
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r s : ℕ} {S : Finset ℕ}
open Hawthorn (outer)

open Cinnamon (pack time avg4 spike onPrime)
variable {p : ℕ} [NeZero Q]
open Mint (Legal R105 four expn yes score)
variable {d : ℕ} [NeZero d]

abbrev Mod3 := (ZMod 3)ˣ
def pole (a : Mod3) (b : (ZMod d)ˣ) := if a.val = -1 then b else (-1)*b
def face (hd : 3*d ∣ Q) (b : (ZMod Q)ˣ) :=
  pole (ZMod.unitsMap ((dvd_mul_right 3 d).trans hd) b) (ZMod.unitsMap ((dvd_mul_left d 3).trans hd) b)

lemma face_mean (hc : Nat.Coprime 3 d) (hd : 3*d ∣ Q) (F : (ZMod d)ˣ → ℝ) :
    (𝔼 b, F (face hd b)) = 𝔼 t, F t := by
  let G (t : Mod3 × (ZMod d)ˣ) := (F (pole t.1 t.2):ℂ)
  have he (a : Mod3) : (𝔼 b : (ZMod d)ˣ, G (a,b)) = 𝔼 b, (F b:ℂ) := by
    by_cases h : a.val = -1
    · simp only [G,pole,h,ite_true]
    simp only [G,pole,ite_eq_right h]
    exact Fintype.expect_equiv (Equiv.mulLeft (-1)) _ _ fun _ => rfl
  have hh := sum_fibres _ (branch_onto ((dvd_mul_right 3 d).trans hd)
    ((dvd_mul_left d 3).trans hd) hc) G
  rw [←univ_product_univ,expect_product] at hh
  simp only [he,expect_const univ_nonempty] at hh
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_expect]
  exact hh

omit [NeZero d] [NeZero Q] in
lemma pole_lower (hd : d ∣ Q) (a : Mod3) (b : (ZMod Q)ˣ) :
    ZMod.unitsMap hd (pole a b) = pole a (ZMod.unitsMap hd b) := by
  have he : ZMod.unitsMap hd (-1) = -1 := by
    apply Units.ext
    change ZMod.castHom hd (ZMod d) (-1) = -1
    rw [map_neg,map_one]
  simp only [pole,apply_ite (ZMod.unitsMap hd),map_mul,he]

lemma face_lower (he : 35 ∣ d) (hd : 3*d ∣ Q) (b : (ZMod Q)ˣ) :
    ZMod.unitsMap he (face hd b) = face ((Nat.mul_dvd_mul_left 3 he).trans hd) b := by
  rw [face,pole_lower,out_out,face]

def clockKey (v : ZMod 35) : R105 := 36*(v.val:ZMod 105)+70

lemma key_rule (b : Small) :
    key b.val = clockKey (face (dvd_refl (3*35)) b).val := by
  have hh : ∀ x : R105, x.val.Coprime 105 →
    key x = clockKey (if (↑x.val:ZMod 3) = -1 then ↑x.val else -(↑x.val:ZMod 35)) := by
    decide +kernel
  have hb : b.val.val.Coprime 105 := (ZMod.isUnit_iff_coprime _ _).mp (by
    rw [ZMod.natCast_zmod_val]; exact b.isUnit)
  rw [hh _ hb,face,pole,units_out]
  split <;> simp [units_out]

lemma key_lower (hd : 3*35 ∣ Q) (b : (ZMod Q)ˣ) :
    key (ZMod.unitsMap hd b).val = clockKey (face hd b).val := by
  rw [key_rule]
  simp only [face,out_out]

end
end Linnik2.Caper

end

/- CaperWindow -/
section
namespace Linnik2.Caper
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r s : ℕ} {S : Finset ℕ}
open Hawthorn (outer)

open Cinnamon (pack time avg4 spike onPrime)
variable {p : ℕ} [NeZero Q]
open Mint (Legal R105 four expn yes score)
variable {d : ℕ} [NeZero d]

def window (b : (ZMod d)ˣ) (i j k l : Fin n) : ℝ :=
  if disp (Q:=3) i j k l = 1 then 3*baseWeight d (b.val+disp i j k l) else 0

lemma weight_neg (x : ZMod d) : baseWeight d (-x) = baseWeight d x := by
  have h : IsUnit (-x) ↔ IsUnit x := ⟨fun hx => neg_neg x ▸ hx.neg,IsUnit.neg⟩
  simp only [baseWeight,h]

lemma poles (a : Mod3) : a.val ≠ -1 → a.val = 1 := by
  have h : ∀ x : ZMod 3, x ≠ 0 → x ≠ -1 → x = 1 := by decide
  exact h _ a.ne_zero

lemma oriented (a : Mod3) (b : (ZMod d)ˣ) (i j k l : Fin n) :
    (if a.val + disp (Q:=3) i j k l = 0 then 3*baseWeight d (b.val+disp i j k l) else 0) =
      if a.val = -1 then window (pole a b) i j k l else window (pole a b) k l i j := by
  by_cases ha : a.val = -1
  · simp only [ha,neg_add_eq_zero,eq_comm (a:=(1:ZMod 3)),ite_true,pole,window]
  have hq (m : ℕ) : disp (Q:=m) k l i j = -disp i j k l := by unfold disp; abel
  have he : a.val + disp (Q:=3) i j k l = 0 ↔ -disp i j k l = (1:ZMod 3) := by
    rw [poles a ha,add_eq_zero_iff_eq_neg,eq_comm]
  have hb : ((-1)*b).val = -b.val := by simp
  simp only [pole,ite_eq_right ha,window,hq,he,hb,←neg_add,weight_neg]

omit [NeZero Q] in
lemma as_window (hd : 3*d ∣ Q) (b : (ZMod Q)ˣ) (i j k l : Fin n) :
    select hd (b.val+disp i j k l) =
      if (ZMod.unitsMap ((dvd_mul_right 3 d).trans hd) b).val = -1 then
        window (face hd b) i j k l else window (face hd b) k l i j := by
  rw [select,lower_add_disp,lower_add_disp,oriented]
  rfl

end
end Linnik2.Caper

end

/- CaperReal -/
section
namespace Linnik2.Caper
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r s : ℕ} {S : Finset ℕ}
open Hawthorn (outer)

open Cinnamon (pack time avg4 spike onPrime)
variable {p : ℕ} [NeZero Q]
open Mint (Legal R105 four expn yes score)
variable {d : ℕ} [NeZero d]

abbrev Shape (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ
def diff (he : 35 ∣ d) (b : (ZMod d)ˣ) (i j k l : Fin n) :=
  window b i j k l - window (ZMod.unitsMap he b) i j k l
def frame (he : 35 ∣ d) (b : (ZMod d)ˣ) (i : Fin n) :=
  score (clockKey (ZMod.unitsMap he b).val) (time 12 i)
def charge (g : Fin n → ℝ) (D : Shape n) :=
  avg4 (fun i j k l => (g i+g j+g k+g l)*D i j k l)

lemma charge_swap (g : Fin n → ℝ) (D : Shape n) :
    charge g (fun i j k l => D k l i j) = charge g D := by
  unfold charge
  rw [←reflect_avg (fun i j k l => (g i+g j+g k+g l)*D i j k l)]
  congr 1
  funext i j k l
  rw [show g i+g j+g k+g l = g k+g l+g i+g j by abel]

lemma shifted_remainder (hs : Squarefree (3*d)) (he : 35 ∣ d) (b : (ZMod (3*d))ˣ)
    (i j k l : Fin n) :
    remainder (3*d) (b.val+disp i j k l) =
      (↑(if (ZMod.unitsMap (dvd_mul_right 3 d) b).val = -1 then
        diff he (face (dvd_refl _) b) i j k l else diff he (face (dvd_refl _) b) k l i j):ℂ) := by
  have hd := Nat.mul_dvd_mul_left 3 he
  rw [remainder,selected (dvd_refl _) hs,at_one hs hd,as_window,as_window,
    ←Complex.ofReal_sub,←face_lower he (dvd_refl _)]
  split <;> rfl

def fee (n : ℕ) (he : 35 ∣ d) (H : ℝ → ℝ) (b : (ZMod d)ˣ) :=
  charge (fun i : Fin n => H (frame he b i)) (diff he b)

lemma real_fee (hs : Squarefree (3*d)) (he : 35 ∣ d) (H : ℝ → ℝ) (b : (ZMod (3*d))ˣ) :
    (spread b.val (fun i : Fin n =>
      extend (family H) i (ZMod.unitsMap (Nat.mul_dvd_mul_left 3 he) b)) (remainder (3*d))).re =
      fee n he H (face (dvd_refl _) b) := by
  simp only [spread,extend,family,key_lower,←face_lower he (dvd_refl _),
    shifted_remainder hs he,←Complex.ofReal_add,←Complex.ofReal_mul,
    Complex.re_expect,Complex.ofReal_re]
  by_cases h : (ZMod.unitsMap (dvd_mul_right 3 d) b).val = -1
  · simp only [h,ite_true]
    rfl
  simp only [ite_eq_right h]
  exact charge_swap (fun i : Fin n => H (frame he (face (dvd_refl _) b) i))
    (diff he (face (dvd_refl _) b))

theorem as_fee (hs : Squarefree (3*d)) (he : 35 ∣ d) (H : ℝ → ℝ) :
    projection (n:=n) (Nat.mul_dvd_mul_left 3 he) (extend (family H)) (remainder (3*d)) =
      gain * 𝔼 b, fee n he H b := by
  simp only [projection,rawScore,Complex.re_expect,real_fee hs he H]
  rw [face_mean (Nat.coprime_of_squarefree_mul hs)]

end
end Linnik2.Caper

end

/- CaperStar -/
section
namespace Linnik2.Caper
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r s : ℕ} {S : Finset ℕ}
open Hawthorn (outer)

open Cinnamon (pack time avg4 spike onPrime)
variable {p : ℕ} [NeZero Q]
open Mint (Legal R105 four expn yes score)
variable {d : ℕ} [NeZero d]

def star (D : Shape n) (i : Fin n) := 2 *
  (𝔼 j, 𝔼 k, 𝔼 l, (D i j k l+D k l i j))

lemma point35 (b : (ZMod 35)ˣ) : ∃ t : Small,
    (ZMod.unitsMap (by decide : 3 ∣ 105) t).val = -1 ∧ face (dvd_refl (3*35)) t = b := by
  obtain ⟨t,ht⟩ := branch_onto (by decide : 3 ∣ 105) (by decide : 35 ∣ 105)
    (by decide) (-1,b)
  change (ZMod.unitsMap _ t,ZMod.unitsMap _ t) = (-1,b) at ht
  obtain ⟨ha,hb⟩ := Prod.mk.inj ht
  refine ⟨t,by rw [ha]; rfl,?_⟩
  rw [face,pole,ha,hb,ite_eq_left (show ((-1):Mod3).val = -1 by rfl)]

lemma valid35 (b : (ZMod 35)ˣ) : Legal (clockKey b.val) := by
  obtain ⟨t,_,ht⟩ := point35 b
  rw [←ht,←key_rule]
  exact legal t

lemma window35 (b : (ZMod 35)ˣ) (i j k l : Fin n) :
    window b i j k l = (105/24:ℝ)*cell (clockKey b.val) i j k l := by
  obtain ⟨t,ha,ht⟩ := point35 b
  have h : t.val.val % 3=2 := by
    rw [units_out] at ha
    have he : ∀ x : R105, (x.val:ZMod 3) = -1 → x.val % 3=2 := by decide +kernel
    exact he _ ha
  have he := as_window (dvd_refl (3*35)) t i j k l
  rw [ite_eq_left ha,ht] at he
  have hd : ZMod.unitsMap (dvd_refl (3*35)) t = t := by
    apply Units.ext
    rw [units_out,ZMod.natCast_zmod_val]
  rw [←he,select_stub,lower_add_disp,hd]
  change (105/24:ℝ)*delta t i j k l = _
  rw [delta_show,ite_eq_left h,key_rule,ht]

variable [NeZero n]

lemma cell_mean (hn : 12 ∣ n) (z : R105) (i : Fin n) :
    star (cell z) i = 2*Mint.counts z (time 12 i) / 12^3 := by
  let F (j k l : Fin 12) := ((four z (time 12 i) j k l:ℝ)+four z k l (time 12 i) j)
  change 2*(𝔼 j : Fin n, 𝔼 k : Fin n, 𝔼 l : Fin n, F (time 12 j) (time 12 k) (time 12 l)) = _
  have he (j k) := Cinnamon.time_mean hn (F j k)
  have ht (j) := Cinnamon.time_mean hn (fun k => 𝔼 l, F j k l)
  simp only [he,ht]
  rw [Cinnamon.time_mean hn (fun j => 𝔼 k, 𝔼 l, F j k l)]
  simp only [F,Mint.counts,expect_eq_sum_div_card,card_univ,Fintype.card_fin,Nat.cast_ofNat,←sum_div]
  ring

theorem star35 (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (i : Fin n) :
    gain*star (window b) i = score (clockKey b.val) (time 12 i) + 4 := by
  have hs : star (window b) i = 105/24 * star (cell (clockKey b.val)) i := by
    simp only [star,window35,←mul_add,←mul_expect]
    ring
  rw [hs,cell_mean hn,score,gain]
  ring

end
end Linnik2.Caper

end

/- CaperCharge -/
section
namespace Linnik2.Caper
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r s : ℕ} {S : Finset ℕ}
open Hawthorn (outer)

open Cinnamon (pack time avg4 spike onPrime)
variable {p : ℕ} [NeZero Q]
open Mint (Legal R105 four expn yes score)
variable {d : ℕ} [NeZero d]

lemma window_left (b : (ZMod d)ˣ) (i j k l : Fin n) :
    window b j i k l = window b i j k l := by
  simp only [window,disp,add_comm (spark j) (spark i)]
  rfl

lemma window_right (b : (ZMod d)ˣ) (i j k l : Fin n) :
    window b i j l k = window b i j k l := by
  simp only [window,disp,sub_right_comm _ (spark l) (spark k)]
  rfl

lemma charge_window (g : Fin n → ℝ) (b : (ZMod d)ˣ) :
    charge g (window b) = 𝔼 i, g i * star (window b) i := by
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
  simp only [charge,avg4,star,add_mul,mul_add,expect_add_distrib,mul_expect,
    mul_left_comm (g _ ) (2:ℝ)]
  simp only [←mul_expect] at a c u v
  simp only [←mul_expect]
  linarith only [a,c,u,v]

lemma charge_diff (he : 35 ∣ d) (g : Fin n → ℝ) (b : (ZMod d)ˣ) :
    charge g (diff he b) = 𝔼 i, g i *
      (star (window b) i - star (window (ZMod.unitsMap he b)) i) := by
  have ht : charge g (diff he b) =
      charge g (window b) - charge g (window (ZMod.unitsMap he b)) := by
    simp only [charge,avg4,diff,mul_sub,expect_sub_distrib]
  rw [ht,charge_window,charge_window]
  simp only [mul_sub,expect_sub_distrib]

lemma star_total (D : Shape n) : (𝔼 i, star D i) = 4*avg4 D := by
  have h := reflect_avg D
  unfold avg4 at h
  simp only [star,avg4,expect_add_distrib,←mul_expect,h]
  ring

end
end Linnik2.Caper

end

/- CaperLaws -/
section
namespace Linnik2.Caper
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r s : ℕ} {S : Finset ℕ}
open Hawthorn (outer)

open Cinnamon (pack time avg4 spike onPrime)
variable {p : ℕ} [NeZero Q]
open Mint (Legal R105 four expn yes score)
variable {d : ℕ} [NeZero d]

def total (n : ℕ) (b : (ZMod d)ˣ) := gain * avg4 (window (n:=n) b)
def firstMarginal (b : (ZMod d)ˣ) (i : Fin n) :=
  gain * star (window b) i - 4*total n b
def excess (he : 35 ∣ d) (b : (ZMod d)ˣ) (i : Fin n) :=
  firstMarginal b i - frame he b i

lemma first_zero (b : (ZMod d)ˣ) [NeZero n] :
    (𝔼 i : Fin n, firstMarginal b i) = 0 := by
  simp only [firstMarginal,total,expect_sub_distrib,expect_const univ_nonempty,
    ←mul_expect,star_total]
  ring

variable [NeZero n]

lemma clock_zero (hn : 12 ∣ n) {z : R105} (hz : Legal z) :
    (𝔼 i : Fin n, score z (time 12 i)) = 0 := by
  obtain ⟨e,a,ha⟩ := Mint.score_exists hz.1 hz.2.1 hz.2.2
  rw [Cinnamon.time_mean hn (score z)]
  refine (Fintype.expect_equiv (Equiv.subRight a) _ (Mint.core e) ha).trans ?_
  simp only [Mint.core,expect_eq_sum_div_card,←sum_div,←Int.cast_sum,Mint.stem_zero,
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
    (𝔼 i : Fin n, frame he b i ^ 2) = 491712 / (12 * 735^2) := by
  have hz := valid35 (ZMod.unitsMap he b)
  obtain ⟨e,a,ha⟩ := Mint.score_exists hz.1 hz.2.1 hz.2.2
  simp only [frame,ha]
  rw [Cinnamon.time_mean hn (fun i => Mint.core e (i-a)^2)]
  rw [Fintype.expect_equiv (Equiv.subRight a) (fun i => Mint.core e (i-a)^2) (fun i => Mint.core e i^2) (fun _ => rfl)]
  simp only [Mint.core,expect_eq_sum_div_card,card_univ,Fintype.card_fin,
    div_pow,←sum_div,←Int.cast_pow,←Int.cast_sum,Mint.square_stem]
  norm_num

end
end Linnik2.Caper

end

/- CaperBoard -/
section
namespace Linnik2.Caper
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r s : ℕ} {S : Finset ℕ}
open Hawthorn (outer)

open Cinnamon (pack time avg4 spike onPrime)
variable {p : ℕ} [NeZero Q]
open Mint (Legal R105 four expn yes score)
variable {d : ℕ} [NeZero d]

variable [NeZero n]

lemma equal_fee (hn : 12 ∣ n) (he : 35 ∣ d) (b : (ZMod d)ˣ) :
    gain * fee n he (fun _ => 1/4) b = total n b - 1 := by
  have hh : (1:ℝ)/4+1/4+1/4+1/4=1 := by norm_num
  simp only [fee,charge,hh,one_mul,avg4,diff,expect_sub_distrib,mul_sub]
  exact congrArg₂ (·-·) rfl (total35 hn (ZMod.unitsMap he b))

lemma tilted_fee (hn : 12 ∣ n) (he : 35 ∣ d) (b : (ZMod d)ˣ) :
    gain * fee n he (fun x => x/0.27542) b =
      (𝔼 i : Fin n, frame he b i * excess he b i) / 0.27542 := by
  let K := 4*total n b-4
  have h (i : Fin n) :
      gain * (frame he b i / 0.27542 *
        (star (window b) i - star (window (ZMod.unitsMap he b)) i)) =
      (frame he b i * excess he b i + frame he b i * K) / 0.27542 := by
    rw [excess,firstMarginal,←mul_assoc gain, mul_right_comm gain, mul_sub, star35 hn]
    unfold frame K
    ring
  rw [fee,charge_diff,mul_expect]
  simp only [h,←expect_div,expect_add_distrib,←expect_mul,frame_zero hn,zero_mul,add_zero]

theorem board (w : Wide (3*d) n) (he : 35 ∣ d) (hp : Filled (3*d)) (hn : 2520 ∣ n) :
    (0.992822 ≤ 𝔼 b : (ZMod d)ˣ, total n b) ∧
    (𝔼 b : (ZMod d)ˣ, 𝔼 i : Fin n, frame he b i * excess he b i) ≤ 0.27542*0.024195 := by
  have hm : 12 ∣ n := (by decide : 12 ∣ 2520).trans hn
  have hu := alignment w (Nat.mul_dvd_mul_left 3 he) hp hn
  have hl := floor w (Nat.mul_dvd_mul_left 3 he) hp hn
  rw [steer,as_fee w.sq he,mul_expect] at hu
  rw [fixed,as_fee w.sq he,mul_expect] at hl
  simp only [tilted_fee hm he,←expect_div] at hu
  simp only [equal_fee hm he,expect_sub_distrib,expect_const univ_nonempty] at hl
  refine ⟨by linarith only [hl],?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 0.27542)).mp hu

end
end Linnik2.Caper

end

/- MarjoramOrbit -/
section
namespace Linnik2.Marjoram
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix GBLin.Alias GBLin.AliasPack
open GBLin.Alias.Dyad Conjectures.Goldbach.AnalyticLargeSieve_aux
open scoped BigOperators Classical
noncomputable section
variable {n m j q Q : ℕ} {S : Finset ℕ}

/- The window averaging argument below follows the private auxiliary lemmas of
Goldbach.BlueLinnikSubpowerTripleVariance.TailOrbit. Retain only reduced fractions
under every doubling permutation, so that the additive large sieve applies. -/
private theorem rotate {t : ℕ} (f : ℕ → ℂ) (hf : ∀ i, f (t+i) = f i) (l : ℕ) :
    (∑ i ∈ range t, f (i+l)) = ∑ i ∈ range t, f i := by
  have h := sum_range_add f t l
  simp_rw [hf] at h
  rw [Nat.add_comm, sum_range_add, add_comm (∑ i ∈ range l, f i)] at h
  simpa only [Nat.add_comm l] using add_right_cancel h

private theorem win_mean {q : ℕ} [NeZero q] (ho : Odd q) (a n : ℕ) :
    (oddOrbitLimit q a) * (n:ℂ) =
      (∑ i ∈ range (tailOrder q), win n ((a:ZMod q) * 2^(i+1))) / (tailOrder q:ℂ) := by
  rw [GBLin.AliasPack.odd_eq_period ho (h:=tailOrder q) rfl,div_mul_eq_mul_div]
  congr 1
  let f (i : ℕ) := ZMod.stdAddChar ((a:ZMod q) * 2^(i+1))
  have hf (i : ℕ) : f (tailOrder q + i) = f i := by
    unfold f tailOrder
    rw [Nat.add_assoc, pow_add, pow_orderOf_eq_one, one_mul]
  unfold win
  rw [sum_comm]
  symm
  calc
    _ = ∑ _ : Fin n, ∑ i ∈ range (tailOrder q), f i := by
      refine sum_congr rfl fun j _ => ?_
      rw [← rotate f hf j.val]
      refine sum_congr rfl fun i _ => ?_
      unfold f
      rw [mul_assoc, ← pow_add, show i+1+j.val = i+j.val+1 by omega]
    _ = _ := by simp only [f, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm (n:ℂ)]

private lemma jensen {n : ℕ} (hn : 0 < n) (f : ℕ → ℂ) (j : ℕ) :
    ‖(∑ i ∈ range n, f i) / (n:ℂ)‖^j ≤ (∑ i ∈ range n, ‖f i‖^j) / n := by
  have h1 : (∑ _ ∈ range n, (n:ℝ)⁻¹) = 1 := by
    rw [sum_const,card_range,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
  have h2 := (convexOn_pow (𝕜:=ℝ) j).map_sum_le
    (p:=fun i => ‖f i‖) (fun _ _ => by positivity) h1 (fun i _ => norm_nonneg _)
  simp only [smul_eq_mul, ← mul_sum] at h2
  rw [norm_div,Complex.norm_natCast,div_eq_inv_mul,div_eq_inv_mul]
  exact le_trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) _) h2

lemma prim_window [NeZero q] (ho : Odd q) (n j : ℕ) :
    prim q j * (n:ℝ)^(2*j) ≤ ∑ a ∈ openNumerators q, ‖win n (a:ZMod q)‖^(2*j) := by
  unfold prim
  rw [sum_mul]
  calc
    _ ≤ ∑ a ∈ openNumerators q,
        (∑ i ∈ range (tailOrder q), ‖win n ((a:ZMod q)*2^(i+1))‖^(2*j)) / (tailOrder q:ℝ) := by
      refine sum_le_sum fun a _ => ?_
      rw [← Complex.norm_natCast n, ← mul_pow, ← norm_mul, win_mean ho]
      exact jensen (tailOrder_pos ho) (fun i => win n ((a:ZMod q)*2^(i+1))) (2*j)
    _ ≤ _ := by
      rw [← sum_div, sum_comm, div_le_iff₀ (by exact_mod_cast tailOrder_pos ho : 0 < (tailOrder q:ℝ))]
      let f (a : ℕ) := ‖win n (a:ZMod q)‖^(2*j)
      have he : (∑ a ∈ openNumerators q, f a) * tailOrder q =
          ∑ _ ∈ range (tailOrder q), ∑ a ∈ openNumerators q, f a := by
        rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
      rw [he]
      refine sum_le_sum fun i _ => ?_
      let u := (2:ZMod q)^(i+1)
      have hu : IsUnit u := by
        apply IsUnit.pow
        simpa only [Nat.cast_ofNat] using
          (ZMod.isUnit_iff_coprime 2 q).mpr (Nat.coprime_two_left.mpr ho)
      let g (a : ℕ) := ((a:ZMod q)*u).val
      have hinj : Set.InjOn g (openNumerators q) := by
        intro a ha b hb hab
        have he := congrArg (fun y : ℕ => (y : ZMod q)) hab
        simp only [g,ZMod.natCast_zmod_val] at he
        have hv := congrArg ZMod.val (hu.mul_right_cancel he)
        simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ha).1),
          Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hb).1)] using hv
      have hsub : (openNumerators q).image g ⊆ openNumerators q := by
        intro b hb
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
        refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), (ZMod.isUnit_iff_coprime _ q).mp ?_⟩
        unfold g
        rw [ZMod.natCast_zmod_val]
        exact ((ZMod.isUnit_iff_coprime a q).mpr (mem_filter.mp ha).2).mul hu
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=f) hsub (fun _ _ _ => by
        unfold f
        positivity))
      rw [sum_image hinj]
      simp only [f,g,ZMod.natCast_zmod_val,u,le_refl]

end
end Linnik2.Marjoram

end

/- MarjoramSieve -/
section
namespace Linnik2.Marjoram
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix GBLin.Alias GBLin.AliasPack
open GBLin.Alias.Dyad Conjectures.Goldbach.AnalyticLargeSieve_aux
open scoped BigOperators Classical
noncomputable section
variable {n m j q Q : ℕ} {S : Finset ℕ}

/- The elevenfold convolution uses the same short window and coincidence count
as Goldbach.BlueLinnikSubpowerTripleVariance.TailOrbit. -/
private def freq {n : ℕ} (a : Fin 11 → Fin n) : ℕ := ∑ i, 2^(a i).val

private theorem freq_bound {n : ℕ} (a : Fin 11 → Fin n) :
    freq a ≤ 11*2^(n-1) := by
  calc
    _ ≤ ∑ _ : Fin 11, 2^(n-1) := by
      exact sum_le_sum fun i _ => Nat.pow_le_pow_right (by decide) (by have := (a i).isLt; omega)
    _ = _ := by simp

private theorem char_sum {q : ℕ} [NeZero q] (f : Fin 11 → ZMod q) (s : Finset (Fin 11)) :
    ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]

private theorem win_pow {q : ℕ} [NeZero q] (n : ℕ) (x : ZMod q) :
    win n x ^ 11 = ∑ a : Fin 11 → Fin n, ZMod.stdAddChar (x * (freq a : ZMod q)) := by
  classical
  unfold win
  rw [Finset.sum_pow']
  simp only [Fintype.piFinset_univ]
  refine sum_congr rfl fun a _ => ?_
  rw [freq,Nat.cast_sum,Finset.mul_sum,char_sum]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

def span (n : ℕ) : ℕ := 11 * 2^(n-1) + 1

private def wt (n k : ℕ) : ℕ :=
  (univ.filter fun a : Fin 11 → Fin n => freq a = k).card

private lemma freq_mem (a : Fin 11 → Fin n) (_ : a ∈ univ) :
    freq a ∈ Ico 0 (span n) := mem_Ico.mpr ⟨Nat.zero_le _,Nat.lt_succ_of_le (freq_bound a)⟩

private lemma norm_sum (n : ℕ) :
    ∑ k ∈ Ico 0 (span n), ‖(wt n k:ℂ)‖ ^ 2 = (C n:ℝ) := by
  simp only [Complex.norm_natCast]
  have he : (C n:ℝ) = ∑ a : Fin 11 → Fin n, (wt n (freq a):ℝ) := by
    rw [C,←sum_boole, Fintype.sum_prod_type]
    exact sum_congr rfl fun a _ => by
      simp only [wt,←sum_boole,freq,eq_comm]
  rw [he,←sum_fiberwise_of_maps_to (freq_mem (n:=n))]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_congr (s₂:=_) (g:=fun _ => (wt n k:ℝ)) rfl (fun a ha => by
    rw [(mem_filter.mp ha).2]),sum_const,nsmul_eq_mul,sq]
  rfl

private lemma sample [NeZero q] (n a : ℕ) :
    win n (a:ZMod q)^11 = ∑ k ∈ Ico 0 (span n), (wt n k:ℂ)*Ex ((k:ℝ)*((a:ℝ)/q)) := by
  rw [win_pow,←sum_fiberwise_of_maps_to (freq_mem (n:=n))]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_congr (g:=fun _ => Ex ((k:ℝ)*((a:ℝ)/q))) rfl (fun b hb => ?_),
    sum_const,nsmul_eq_mul]
  · rfl
  rw [(mem_filter.mp hb).2, show (a:ZMod q) * (k:ZMod q) =
    (((a:ℤ) * k : ℤ):ZMod q) by push_cast; rfl, ZMod.stdAddChar_coe,Ex]
  push_cast
  congr 1
  ring

theorem sieve (n : ℕ) (h : ∀ q ∈ S, Odd q ∧ q ≤ Q) :
    (∑ q ∈ S, prim q 11) * (n:ℝ)^22 ≤
      (Real.pi * span n + (Q:ℝ)^2) * (C n:ℝ) := by
  have he := large_sieve 0 (span n) Q (fun k => (wt n k:ℂ))
  rw [zero_add,norm_sum] at he
  rw [sum_mul]
  refine le_trans ?_ he
  have hs : S ⊆ Icc 1 Q := fun q hq => mem_Icc.mpr ⟨(h q hq).1.pos,(h q hq).2⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun q _ _ => sum_nonneg fun a _ => sq_nonneg _))
  refine sum_le_sum fun q hq => ?_
  let : NeZero q := ⟨(h q hq).1.pos.ne'⟩
  refine (prim_window (h q hq).1 n 11).trans_eq (sum_congr rfl fun a _ => ?_)
  rw [Nat.mul_comm 2 11,pow_mul,←norm_pow,sample]

end
end Linnik2.Marjoram

end

/- MarjoramRatio -/
section
namespace Linnik2.Marjoram
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix GBLin.Alias GBLin.AliasPack
open GBLin.Alias.Dyad Conjectures.Goldbach.AnalyticLargeSieve_aux
open scoped BigOperators Classical
noncomputable section
variable {n m j q Q : ℕ} {S : Finset ℕ}

private def small : Finset ℕ := {3,5,7,11,13,17,19,23}
private def tax (p : ℕ) : ℝ := ((p:ℝ)/((p-1:ℕ):ℝ))^94 / p

private lemma tax_nonneg (p : ℕ) : 0 ≤ tax p := by unfold tax; positivity

private lemma tax_ceiling : (∏ p ∈ small, tax p) ≤ (2:ℝ)^125 := by
  norm_num [small,prod_insert,tax]

private lemma small_ge {p : ℕ} (h : p ∈ small) : 1 ≤ tax p := by
  simp only [small,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [tax]

private lemma tax_le {p : ℕ} (hp : 29 ≤ p) : tax p ≤ 1 := by
  have h : (29:ℝ) ≤ p := by exact_mod_cast hp
  have hl : 0 < (p:ℝ)-1 := by linarith
  have he : (p:ℝ)/((p:ℝ)-1) ≤ 29/28 := by
    rw [div_le_div_iff₀ hl (by norm_num)]
    linarith
  rw [tax,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one,
    div_le_one (by linarith : 0 < (p:ℝ))]
  exact (pow_le_pow_left₀ (by positivity) he _).trans ((by norm_num : ((29:ℝ)/28)^94 ≤ 29).trans h)

private lemma off {p : ℕ} (hp : Nat.Prime p) (ho : Odd p) (hn : p ∉ small) : 29 ≤ p := by
  by_contra! hh
  have h : ∀ p : Fin 29, Nat.Prime p.val → Odd p.val → p.val ∈ small := by
    simp only [Nat.odd_iff]
    decide
  exact hn (h ⟨p,hh⟩ hp ho)

private lemma product (ho : Odd q) : (∏ p ∈ q.primeFactors, tax p) ≤ (2:ℝ)^125 := by
  let T := q.primeFactors.filter (· ∈ small)
  have hs : T ⊆ small := fun p hp => (mem_filter.mp hp).2
  refine le_trans ?_ ((prod_le_prod_of_subset_of_one_le₀ hs (fun p _ => tax_nonneg p)
    (fun _ hp _ => small_ge hp)).trans tax_ceiling)
  have h : ∀ p ∈ q.primeFactors, tax p ≤ if p ∈ small then tax p else 1 := by
    intro p hp
    split
    · exact le_rfl
    next hn => exact tax_le (off (Nat.prime_of_mem_primeFactors hp)
      (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)) hn)
  rw [show T = _ from rfl,prod_filter]
  exact prod_le_prod₀ (fun _ _ => tax_nonneg _) h

theorem power (ho : Odd q) (hs : Squarefree q) :
    ((q:ℝ)/(q.totient:ℝ))^94 ≤ (2:ℝ)^125 * q := by
  have he : ((q:ℝ) / (q.totient:ℝ)) =
      ∏ p ∈ q.primeFactors, (p:ℝ) / ((p-1:ℕ):ℝ) := by
    rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod]
    have hp : 0 < ∏ p ∈ q.primeFactors, (p-1) := prod_pos fun p h =>
      Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors h).one_lt
    have ht := Nat.totient_pos.mpr ho.pos
    rw [div_eq_div_iff (by positivity) (by positivity),mul_comm _ (q.totient:ℝ)]
    exact_mod_cast (Nat.totient_mul_prod_primeFactors q).symm
  have h := product ho
  unfold tax at h
  rw [prod_div_distrib,← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hs,prod_pow,←he] at h
  exact (div_le_iff₀ (by exact_mod_cast ho.pos : 0 < (q:ℝ))).mp h

end
end Linnik2.Marjoram

end

/- MarjoramScale -/
section
namespace Linnik2.Marjoram
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix GBLin.Alias GBLin.AliasPack
open GBLin.Alias.Dyad Conjectures.Goldbach.AnalyticLargeSieve_aux
open scoped BigOperators Classical
noncomputable section
variable {n m j q Q : ℕ} {S : Finset ℕ}

/-- A uniform bound for the square of the totient ratio in a binary block. -/
def scale (m : ℕ) : ℕ :=
  if m < 31 then 10 else if m < 37 then 11 else if m < 43 then 12 else if m < 62 then 16
  else if m < 93 then 25 else if m < 124 then 40 else 100

lemma scale_check : ∀ i : Fin 183, 2^(125+(i.val+1)) ≤ scale i.val ^ 47 := by decide +kernel

lemma sq_ratio (hm : m < 183) (ho : Odd q) (hs : Squarefree q) (hi : q < 2^(m+1)) :
    ((q:ℝ)/(q.totient:ℝ))^2 ≤ scale m := by
  have hh : (2:ℝ)^(125+(m+1)) ≤ (scale m:ℝ) ^ 47 := by
    exact_mod_cast scale_check ⟨m,hm⟩
  rw [pow_add] at hh
  refine le_of_pow_le_pow_left₀ (by decide : (47:ℕ) ≠ 0) (by positivity) ?_
  rw [← pow_mul,show 2*47 = (94:ℕ) by rfl]
  exact (power ho hs).trans ((mul_le_mul_of_nonneg_left
    (by exact_mod_cast hi.le : (q:ℝ) ≤ 2^(m+1)) (by positivity)).trans hh)

lemma weighted (hm : m < 183) (ho : Odd q) (hs : Squarefree q)
    (hl : 2^m ≤ q) (hi : q < 2^(m+1)) :
    tailMoment q 11 * ((2:ℝ)^m)^2 ≤ (scale m:ℝ) * prim q 11 := by
  have h := mul_le_mul_of_nonneg_right (sq_ratio hm ho hs hi) (prim_nonneg q 11)
  refine le_trans ?_ h
  rw [div_pow,mul_comm _ (prim q 11),←mul_div_assoc]
  unfold tailMoment
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hl : (2:ℝ)^m ≤ q) _) (prim_nonneg q 11))
    (sq_nonneg _)

lemma sample_block (hm : m < 183) (hn : 0 < n)
    (h : ∀ q ∈ S, Odd q ∧ Squarefree q ∧ 2^m ≤ q ∧ q < 2^(m+1)) :
    ∑ q ∈ S, tailMoment q 11 ≤ (scale m:ℝ) *
      (Real.pi * span n + ((2:ℝ)^(m+1))^2) * (C n:ℝ) / (((2:ℝ)^m)^2 * (n:ℝ)^22) := by
  rw [le_div_iff₀ (by positivity), ←mul_assoc, sum_mul]
  have hw := sum_le_sum (s:=S) fun q hq => weighted hm (h q hq).1 (h q hq).2.1
    (h q hq).2.2.1 (h q hq).2.2.2
  rw [←mul_sum] at hw
  refine (mul_le_mul_of_nonneg_right hw (by positivity)).trans ?_
  have he := sieve (S:=S) (Q:=2^(m+1)) n (fun q hq => ⟨(h q hq).1,(h q hq).2.2.2.le⟩)
  push_cast at he
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end
end Linnik2.Marjoram

end

/- MarjoramFee -/
section
namespace Linnik2.Marjoram
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix GBLin.Alias GBLin.AliasPack
open GBLin.Alias.Dyad Conjectures.Goldbach.AnalyticLargeSieve_aux
open scoped BigOperators Classical
noncomputable section
variable {n m j q Q : ℕ} {S : Finset ℕ}

def width (m : ℕ) : ℕ :=
  min 180 (2*m - (if m < 21 then 2 else if m < 33 then 3 else 4))

lemma width_le (m : ℕ) : width m ≤ 180 := min_le_left ..

lemma width_pos (hm : 4 ≤ m) : 0 < width m := by
  unfold width
  split_ifs <;> omega

def cost (m n : ℕ) : ℕ :=
  Nat.add 1 (Nat.div
    (Nat.mul (Nat.mul (Nat.mul 1000000000000000000 (Carry.val n)) (scale m))
      (Nat.add (Nat.mul 3142 (span n)) (Nat.mul 1000 (Nat.pow (Nat.pow 2 (Nat.add m 1)) 2))))
    (Nat.mul (Nat.mul 1000 (Nat.pow (Nat.pow 2 m) 2)) (Nat.pow n 22)))

def fee (m : ℕ) : ℕ := cost m (width m)

private lemma fee_upper (hn : 0 < n) (hn' : n ≤ 180) (m : ℕ) :
    (scale m:ℝ) * (Real.pi * span n + ((2:ℝ)^(m+1))^2) * (C n:ℝ) /
        (((2:ℝ)^m)^2 * (n:ℝ)^22) ≤ (cost m n:ℝ) / 1000000000000000000 := by
  have h : 1000000000000000000 * C n * scale m * (3142 * span n + 1000 * (2^(m+1))^2)
      ≤ cost m n * (1000 * (2^m)^2 * n^22) := by
    rw [←Carry.val_eq hn']
    unfold cost
    change _ ≤ (1+_ / _) * _
    rw [add_comm 1,mul_comm _ (1000 * (2^m)^2 * n^22)]
    exact (Nat.lt_mul_div_succ _ (by positivity)).le
  have hc : (1000000000000000000:ℝ) * C n * scale m *
      (3142 * span n + 1000 * (2^(m+1))^2)
      ≤ cost m n * (1000 * (2^m)^2 * (n:ℝ)^22) := by exact_mod_cast h
  have hp : Real.pi ≤ 3142/1000 := by linarith only [Real.pi_lt_d4]
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)) _)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (by positivity)) ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [hc]

lemma block (hm : 4 ≤ m) (hm' : m < 183)
    (h : ∀ q ∈ S, Odd q ∧ Squarefree q ∧ 2^m ≤ q ∧ q < 2^(m+1)) :
    ∑ q ∈ S, tailMoment q 11 ≤ (fee m:ℝ) / 1000000000000000000 :=
  (sample_block hm' (width_pos hm) h).trans (fee_upper (width_pos hm) (width_le m) m)

def subtotal (a : ℕ) : ℕ := Carry.many (fun i => fee (Nat.add a i)) (Nat.sub 183 a)

theorem tally (hl : 4 ≤ j)
    (h : ∀ q ∈ S, Odd q ∧ Squarefree q ∧ 2^j ≤ q ∧ q < 2^183) :
    ∑ q ∈ S, tailMoment q 11 ≤ (subtotal j:ℝ) / 1000000000000000000 := by
  have hm : ∀ q ∈ S, Nat.log 2 q ∈ Ico j 183 := by
    intro q hq
    refine mem_Ico.mpr ⟨?_,Nat.log_lt_of_lt_pow (h q hq).1.pos.ne' (h q hq).2.2.2⟩
    simpa only [Nat.log_pow (by decide : 1 < 2)] using Nat.log_mono_right (b:=2) (h q hq).2.2.1
  have he : subtotal j = ∑ m ∈ Ico j 183, fee m := by
    rw [subtotal,Carry.many_eq,sum_Ico_eq_sum_range]
    rfl
  rw [he, Nat.cast_sum, sum_div, ←sum_fiberwise_of_maps_to hm]
  refine sum_le_sum fun m hI => block (hl.trans (mem_Ico.mp hI).1) (mem_Ico.mp hI).2 ?_
  intro q hq
  obtain ⟨h₁,rfl⟩ := mem_filter.mp hq
  exact ⟨(h q h₁).1,(h q h₁).2.1,Nat.pow_log_le_self 2 (h q h₁).1.pos.ne',
    Nat.lt_pow_succ_log_self (by decide) _⟩

end
end Linnik2.Marjoram

end

/- MarjoramRemote -/
section
namespace Linnik2.Marjoram
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix GBLin.Alias GBLin.AliasPack
open GBLin.Alias.Dyad Conjectures.Goldbach.AnalyticLargeSieve_aux
open scoped BigOperators Classical
noncomputable section
variable {n m j q Q : ℕ} {S : Finset ℕ}

/- Telescoping majorant, as in Goldbach.BlueLinnikSubpowerTripleVariance.TailOrbit. -/
private lemma count_step {n : ℕ} (hn : 0 < n) :
    (C (n+1):ℝ)/((n+1:ℕ):ℝ)^22 ≤ (10:ℝ)^14/(n:ℝ)^10 - (10:ℝ)^14/((n+1:ℕ):ℝ)^10 := by
  refine (count_upper (n:=n+1) (by omega)).trans ?_
  have hn' : 0 < (n:ℝ) := by positivity
  have h0 : 0 ≤ 1/(n:ℝ) := by positivity
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/n by linarith only [h0]) 10
  rw [show (1:ℝ)+1/n = ((n:ℝ)+1)/n by field_simp, div_pow] at h
  norm_num at h
  rw [← div_eq_mul_inv] at h
  have hl : 1 + 10 / ((n:ℝ)+1) ≤ ((n:ℝ)+1)^10/n^10 := by
    refine le_trans ?_ h
    gcongr
    linarith
  push_cast
  calc
    _ = ((1 + 10/((n:ℝ)+1)) - 1) * ((10:ℝ)^14 / ((n:ℝ)+1)^10) := by field_simp; ring
    _ ≤ (((n:ℝ)+1)^10/(n:ℝ)^10 - 1) * ((10:ℝ)^14/((n:ℝ)+1)^10) :=
      mul_le_mul_of_nonneg_right (sub_le_sub hl le_rfl) (by positivity)
    _ = _ := by field_simp

theorem remote (h : ∀ q ∈ S, Odd q ∧ 2^1024 ≤ q) :
    ∑ q ∈ S, tailMoment q 11 ≤ 0.000000000000001 := by
  let N := 1021 + S.sup id
  let d (q : ℕ) := Nat.log 2 q - 4
  have h₀ (q : ℕ) (hq : q ∈ S) : 1024 ≤ Nat.log 2 q := by
    simpa only [Nat.log_pow (by decide : 1 < 2)] using Nat.log_mono_right (b:=2) (h q hq).2
  have hmap (q : ℕ) (hq : q ∈ S) : d q ∈ Ico 1020 N := by
    have hN : q ≤ S.sup id := le_sup (f:=id) hq
    have hh := h₀ q hq
    have h' := Nat.log_le_self 2 q
    unfold d N
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  let f (n : ℕ) := (10:ℝ)^14 / (n:ℝ)^10
  calc
    _ ≤ 9/4 * ∑ n ∈ Ico 1020 N, (f n - f (n+1)) := by
      rw [←sum_fiberwise_of_maps_to hmap,mul_sum]
      refine sum_le_sum fun n hn => le_trans ?_ (mul_le_mul_of_nonneg_left
        (count_step (n:=n) (by have := (mem_Ico.mp hn).1; omega)) (by norm_num : (0:ℝ) ≤ 9/4))
      refine moment_block _ (by omega) ?_
      intro q hq
      obtain ⟨hq,he⟩ := mem_filter.mp hq
      have hl := h₀ q hq
      have ho := (h q hq).1
      unfold d at he
      rw [show n+1+3 = Nat.log 2 q by omega]
      exact ⟨ho,Nat.pow_log_le_self 2 ho.pos.ne',Nat.lt_pow_succ_log_self (by decide) q⟩
    _ ≤ 9/4 * f 1020 := by
      simp_rw [←neg_sub (f (_+1))]
      rw [sum_neg_distrib,sum_Ico_sub f (by unfold N; omega : 1020 ≤ N),neg_sub]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by unfold f; positivity)) (by norm_num)
    _ ≤ _ := by norm_num [f]

end
end Linnik2.Marjoram

end

/- MarjoramDigits -/
section
namespace Linnik2.Marjoram
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix GBLin.Alias GBLin.AliasPack
open GBLin.Alias.Dyad Conjectures.Goldbach.AnalyticLargeSieve_aux
open scoped BigOperators Classical
noncomputable section
variable {n m j q Q : ℕ} {S : Finset ℕ}

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem subtotalsVerified :
(((1000000000000000000 * Carry.val 180 ≤ 15 * 180^22) ∧
(subtotal 33 = 791200375)) ∧
((subtotal 25 = 17613150952) ∧
((subtotal 32 = 1118971695) ∧
(subtotal 24 = 28256702762)))) :=
⟨⟨(by decide +kernel),
(by decide +kernel)⟩,
⟨(by decide +kernel),
⟨(by decide +kernel),
(by decide +kernel)⟩⟩⟩

theorem big : 1000000000000000000 * Carry.val 180 ≤ 15 * 180^22 := subtotalsVerified.1.1
theorem score33 : subtotal 33 = 791200375 := subtotalsVerified.1.2
theorem score25 : subtotal 25 = 17613150952 := subtotalsVerified.2.1
theorem score32 : subtotal 32 = 1118971695 := subtotalsVerified.2.2.1
theorem score24 : subtotal 24 = 28256702762 := subtotalsVerified.2.2.2


end
end Linnik2.Marjoram

end

/- MarjoramTail -/
section
namespace Linnik2.Marjoram
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix GBLin.Alias GBLin.AliasPack
open GBLin.Alias.Dyad Conjectures.Goldbach.AnalyticLargeSieve_aux
open scoped BigOperators Classical
noncomputable section
variable {n m j q Q : ℕ} {S : Finset ℕ}

lemma fixed (hm : 183 ≤ m)
    (h : ∀ q ∈ S, Odd q ∧ 2^m ≤ q ∧ q < 2^(m+1)) :
    ∑ q ∈ S, tailMoment q 11 ≤ 9/4 * (15/1000000000000000000) := by
  have hh : (C 180:ℝ)/(180:ℝ)^22 ≤ 15/1000000000000000000 := by
    have hi := big
    rw [Carry.val_eq (by decide),mul_comm 1000000000000000000] at hi
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast hi
  refine le_trans ?_ (mul_le_mul (dyad_weight_sharp S m h) hh (by positivity) (by norm_num))
  rw [sum_mul]
  refine sum_le_sum fun q hq => tailMoment_le (n:=180) (h q hq).1 (by decide) ?_
  exact lt_of_lt_of_le (by decide : 11*2^(180-1) < 2^183)
    ((Nat.pow_le_pow_right (by decide : 0 < 2) hm).trans (h q hq).2.1)

lemma ultra (h : ∀ q ∈ S, Odd q ∧ 2^183 ≤ q) :
    ∑ q ∈ S, tailMoment q 11 ≤ 0.00000000000003 := by
  let m : ℕ := 1024
  let T := S.filter (fun q => q < 2^m)
  have hm : ∀ q ∈ T, Nat.log 2 q ∈ Ico 183 m := by
    intro q hq
    change q ∈ S.filter (fun a => a < 2^m) at hq
    obtain ⟨hq,he⟩ := mem_filter.mp hq
    refine mem_Ico.mpr ⟨?_,Nat.log_lt_of_lt_pow (b:=2) (x:=m) (h q hq).1.pos.ne' he⟩
    simpa only [Nat.log_pow (by decide : 1 < 2)] using Nat.log_mono_right (b:=2) (h q hq).2
  have hh : ∑ q ∈ T, tailMoment q 11 ≤
      ∑ _ ∈ Ico (183:ℕ) 1024, (9:ℝ)/4 * (15/1000000000000000000) := by
    rw [←sum_fiberwise_of_maps_to hm]
    refine sum_le_sum fun m hI => fixed (mem_Ico.mp hI).1 ?_
    intro q hq
    obtain ⟨h₁,rfl⟩ := mem_filter.mp hq
    have ho := (h q (mem_filter.mp h₁).1).1
    exact ⟨ho,Nat.pow_log_le_self 2 ho.pos.ne',Nat.lt_pow_succ_log_self (by decide) _⟩
  rw [←sum_filter_add_sum_filter_not _ (fun q => q < 2^m)]
  have hR : ∀ q ∈ S.filter (fun q => ¬q < 2^m), Odd q ∧ 2^m ≤ q := fun q hq =>
    ⟨(h q (mem_filter.mp hq).1).1,le_of_not_gt (mem_filter.mp hq).2⟩
  unfold m at hR
  have hc := remote hR
  unfold T m at hh
  unfold m
  refine (add_le_add hh hc).trans ?_
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul]
  norm_num

theorem tail (hj : 4 ≤ j) (h : ∀ q ∈ S, Odd q ∧ Squarefree q) (hl : ∀ q ∈ S, 2^j ≤ q) :
    ∑ q ∈ S, tailMoment q 11 ≤ (subtotal j:ℝ) / 1000000000000000000 + 0.00000000000003 := by
  rw [←sum_filter_add_sum_filter_not _ (fun q => q < 2^183)]
  exact add_le_add (tally hj (fun q hq =>
    ⟨(h q (mem_filter.mp hq).1).1,(h q (mem_filter.mp hq).1).2,hl q (mem_filter.mp hq).1,
      (mem_filter.mp hq).2⟩)) (ultra (fun q hq =>
    ⟨(h q (mem_filter.mp hq).1).1,le_of_not_gt (mem_filter.mp hq).2⟩))

theorem tail33 (h : ∀ q ∈ S, Odd q ∧ Squarefree q) (hl : ∀ q ∈ S, 2^33 ≤ q) :
    ∑ q ∈ S, tailMoment q 11 ≤ 0.000000000792 := by
  refine (tail (j:=33) (by decide) h hl).trans ?_
  rw [score33]
  norm_num

end
end Linnik2.Marjoram

end

/- MarjoramTangent -/
section
namespace Linnik2.Marjoram
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix GBLin.Alias GBLin.AliasPack
open GBLin.Alias.Dyad Conjectures.Goldbach.AnalyticLargeSieve_aux
open scoped BigOperators Classical
noncomputable section
variable {n m j q Q : ℕ} {S : Finset ℕ}

variable {x t U V : ℝ}

lemma linear (hx : 0 ≤ x) (ht : 0 < t) : 10 * x ≤ 9*t + x^10 / t^9 := by
  have h := one_add_mul_le_pow (by linarith only [div_nonneg hx ht.le] : -2 ≤ x/t-1) 10
  rw [add_sub_cancel,div_pow] at h
  norm_num at h
  field_simp at h ⊢
  linarith only [h]

lemma quad (_hx : 0 ≤ x) (ht : 0 < t) : 5 * x^2 ≤ 4*t^2 + x^10 / t^8 := by
  have h := one_add_mul_le_pow (by linarith only [div_nonneg (sq_nonneg x) (sq_nonneg t)] : -2 ≤ x^2/t^2-1) 5
  rw [add_sub_cancel,div_pow,←pow_mul,←pow_mul] at h
  norm_num at h
  field_simp at h ⊢
  linarith only [h]

lemma cubic (hx : 0 ≤ x) (ht : 0 < t) : 9 * x^3 ≤ 8*t*x^2 + x^11 / t^8 := by
  have h := one_add_mul_le_pow (by linarith only [div_nonneg hx ht.le] : -2 ≤ x/t-1) 9
  rw [add_sub_cancel,div_pow] at h
  norm_num at h
  field_simp at h ⊢
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg x)]

def slope (t : ℝ) := 0.00035 + 0.2115 * t + 3.6*t^2
def penalty (t : ℝ) := 0.0235/t^9 + 0.9/t^8
lemma majorize (hx : 0 ≤ x) (ht : 0 < t) :
    (7*x+4700*x^2+90000*x^3)/20000 ≤ slope t*x + penalty t*x^11 := by
  have h := mul_le_mul_of_nonneg_right (linear hx ht) hx
  have g := mul_le_mul_of_nonneg_right (quad hx ht) hx
  unfold slope penalty
  simp only [div_eq_mul_inv] at h g ⊢
  linarith only [h,g]

lemma below (hx : 0 ≤ x) (ht : 0 < t) (h : x ≤ 0.89*t) :
    (7*x+4700*x^2+90000*x^3)/20000 ≤ slope t*x := by
  have hz : 0.00035 + 0.235*x + 4.5*x^2 ≤ slope t := by
    unfold slope
    linarith only [h,pow_le_pow_left₀ hx h 2,ht,sq_nonneg t]
  linarith only [mul_le_mul_of_nonneg_right hz hx]

end
end Linnik2.Marjoram

end

/- MarjoramPoint -/
section
namespace Linnik2.Marjoram
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix GBLin.Alias GBLin.AliasPack
open GBLin.Alias.Dyad Conjectures.Goldbach.AnalyticLargeSieve_aux
open scoped BigOperators Classical
noncomputable section
variable {n m j q Q : ℕ} {S : Finset ℕ}

variable {x t : ℝ}

lemma line (ho : Odd q) (ht : 0 < t) (hu : Q ≤ (0.89:ℝ)*t*(tailOrder q:ℝ)^2) :
    g q ≤ slope t * (tailWeight q / tailOrder q) +
      penalty t * (if Q ≤ q then tailMoment q 11 else 0) := by
  have h₀ : 0 ≤ slope t := by unfold slope; positivity
  have hp (a : ℕ) (ha : a ∈ openNumerators q) :
      (7*‖oddOrbitLimit q a‖^2+4700*(‖oddOrbitLimit q a‖^2)^2+
        90000*(‖oddOrbitLimit q a‖^2)^3)/20000 ≤ slope t*‖oddOrbitLimit q a‖^2 +
        penalty t*(if Q ≤ q then (‖oddOrbitLimit q a‖^2)^11 else 0) := by
    split_ifs with h
    · exact majorize (sq_nonneg _) ht
    rw [mul_zero,add_zero]
    refine below (sq_nonneg _) ht ((point_bound ho (h:=tailOrder q) rfl ha).trans ?_)
    have htq : 0 < (tailOrder q:ℝ) := by exact_mod_cast tailOrder_pos ho
    rw [div_le_iff₀ (by positivity)]
    exact (by exact_mod_cast (lt_of_not_ge h).le : (q:ℝ) ≤ Q).trans hu
  have he := sum_le_sum hp
  simp only [sum_add_distrib, ←mul_sum, ←sum_div, sum_ite_irrel, sum_const_zero] at he
  have hh : (7*prim q 1 + 4700*prim q 2 + 90000*prim q 3)/20000 ≤
      slope t * prim q 1 + penalty t*(if Q ≤ q then prim q 11 else 0) := by
    unfold prim
    simpa only [pow_mul, mul_one] using he
  refine le_trans ?_ (add_le_add_left
      (mul_le_mul_of_nonneg_left (tailMoment_first ho) h₀) _)
  refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right hh
    (sq_nonneg (q.totient:ℝ))).trans_eq ?_)
  · unfold g
    ring
  · unfold tailMoment
    split_ifs <;> ring

lemma sum_line {M J : ℝ} (h : ∀ q ∈ S, Odd q ∧ Squarefree q) (ht : 0 < t)
    (hu : ∀ q ∈ S, Q ≤ (0.89:ℝ)*t*(tailOrder q:ℝ)^2)
    (hw : (∑ q ∈ S, tailWeight q / tailOrder q) ≤ M)
    (hj : ∀ T : Finset ℕ, (∀ q ∈ T, Odd q ∧ Squarefree q) → (∀ q ∈ T, Q ≤ q) →
      ∑ q ∈ T, tailMoment q 11 ≤ J) :
    (∑ q ∈ S, g q) ≤ slope t*M+penalty t*J := by
  have he := hj (S.filter fun q => Q ≤ q)
    (fun q hq => h q (mem_filter.mp hq).1) (fun _ hq => (mem_filter.mp hq).2)
  rw [sum_filter] at he
  refine (sum_le_sum (s:=S) fun q hq => line (h q hq).1 ht (hu q hq)).trans ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hw (by unfold slope; positivity))
    (mul_le_mul_of_nonneg_left he (by unfold penalty; positivity))

end
end Linnik2.Marjoram

end

/- MarjoramScores -/
section
namespace Linnik2.Marjoram
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix GBLin.Alias GBLin.AliasPack
open GBLin.Alias.Dyad Conjectures.Goldbach.AnalyticLargeSieve_aux
open scoped BigOperators Classical
noncomputable section
variable {n m j q Q : ℕ} {S : Finset ℕ}


theorem tail25 (h : ∀ q ∈ S, Odd q ∧ Squarefree q) (hl : ∀ q ∈ S, 2^25 ≤ q) :
    ∑ q ∈ S, tailMoment q 11 ≤ 0.000000017614 := by
  refine (tail (j:=25) (by decide) h hl).trans ?_
  rw [score25]
  norm_num

theorem tail32 (h : ∀ q ∈ S, Odd q ∧ Squarefree q) (hl : ∀ q ∈ S, 2^32 ≤ q) :
    ∑ q ∈ S, tailMoment q 11 ≤ 0.000000001120 := by
  refine (tail (j:=32) (by decide) h hl).trans ?_
  rw [score32]
  norm_num

end
end Linnik2.Marjoram

end

/- MarjoramShort -/
section
namespace Linnik2.Marjoram
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix GBLin.Alias GBLin.AliasPack
open GBLin.Alias.Dyad Conjectures.Goldbach.AnalyticLargeSieve_aux
open scoped BigOperators Classical
noncomputable section
variable {n m j q Q : ℕ} {S : Finset ℕ}

theorem tail24 (h : ∀ q ∈ S, Odd q ∧ Squarefree q) (hl : ∀ q ∈ S, 2^24 ≤ q) :
    ∑ q ∈ S, tailMoment q 11 ≤ 0.000000028257 := by
  refine (tail (j:=24) (by decide) h hl).trans ?_
  rw [score24]
  norm_num

end
end Linnik2.Marjoram

end

/- MarjoramRates -/
section
namespace Linnik2.Marjoram
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix GBLin.Alias GBLin.AliasPack
open GBLin.Alias.Dyad Conjectures.Goldbach.AnalyticLargeSieve_aux
open scoped BigOperators Classical
noncomputable section
variable {n m j q Q : ℕ} {S : Finset ℕ}

theorem high (h : ∀ q ∈ S, Odd q ∧ Squarefree q) (ht : ∀ q ∈ S, 150000 < tailOrder q) :
    ∑ q ∈ S, g q ≤ 0.00007536 := by
  have hc (q : ℕ) (hq : q ∈ S) :
      ((2^32:ℕ):ℝ) ≤ 0.89*0.307*(tailOrder q:ℝ)^2 := by
    have hi : (150000:ℝ) ≤ tailOrder q := by exact_mod_cast (ht q hq).le
    norm_num
    linarith only [pow_le_pow_left₀ (by norm_num) hi 2]
  refine (sum_line h (t:=0.307) (by norm_num) hc (tail_unweighted S h ht)
    (fun _ => tail32)).trans ?_
  norm_num [slope,penalty]

/- The order mass is from FullRange.k11_middle_strong, grouped as in TailOrbit. -/
theorem middle (hS : ∀ q ∈ S, Odd q ∧ Squarefree q)
    (hl : ∀ q ∈ S, 10000 < tailOrder q) (ht : ∀ q ∈ S, tailOrder q ≤ 150000)
    (hk : ∀ q ∈ S, tailKnown q) :
    ∑ q ∈ S, g q ≤ 0.00007342 := by
  have hmap (q : ℕ) (hq : q ∈ S) : tailOrder q ∈ Icc 10001 150000 :=
    mem_Icc.mpr ⟨hl q hq, ht q hq⟩
  have hsum : (∑ q ∈ S, tailWeight q / tailOrder q) ≤ 0.000078 := by
    refine le_trans ?_ k11_middle_strong
    rw [← sum_fiberwise_of_maps_to hmap]
    refine sum_le_sum fun n _ => ?_
    unfold A
    rw [sum_div]
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (s :=
      S.filter (fun q => tailOrder q = n)) ?_ ?_)
    · exact sum_congr rfl fun q hq => by rw [(mem_filter.mp hq).2]
    · intro q hq
      obtain ⟨hQ,hN⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_knownQ.mpr ⟨(hS q hQ).1,(hS q hQ).2,hk q hQ⟩,hN⟩
    · exact fun _ _ _ => div_nonneg (tailWeight_nonneg _) (by positivity)

  have hc (q : ℕ) (hq : q ∈ S) :
      ((2^25:ℕ):ℝ) ≤ 0.89*0.432*(tailOrder q:ℝ)^2 := by
    have hi : (10000:ℝ) ≤ tailOrder q := by exact_mod_cast (hl q hq).le
    norm_num
    linarith only [pow_le_pow_left₀ (by norm_num) hi 2]
  refine (sum_line hS (t:=0.432) (by norm_num) hc hsum (fun _ => tail25)).trans ?_
  norm_num [slope,penalty]

end
end Linnik2.Marjoram

end

/- MarjoramCap -/
section
namespace Linnik2.Marjoram
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix GBLin.Alias GBLin.AliasPack
open GBLin.Alias.Dyad Conjectures.Goldbach.AnalyticLargeSieve_aux
open scoped BigOperators Classical
noncomputable section
variable {n m j q Q : ℕ} {S : Finset ℕ}

def cap (q : ℕ) := 0.00035 * tailMoment q 1 + 4.735 * tailMoment q 2

theorem cap_gain {u p : ℕ} (ho : Odd (p*u)) (hp : p.Prime) (hc : p.Coprime u) :
    cap (p*u) ≤ tailCost u p := by
  have h1 := tailMoment_first ho
  have h2 := tailMoment_gain ho hp (dvd_mul_right p u)
  calc
    _ ≤ tailWeight (p*u) / tailOrder (p*u) * (0.00035 + 4.735 * tailGain (tailOrder p) p) := by
      unfold cap
      linarith only [h1,h2]
    _ = _ := by
      rw [tailOrder_mul hc, tailWeight_mul hc, tailCost]
      ring

/- Same prime selection as Goldbach.BlueLinnikSubpowerTripleVariance.TailOrbit,
but save the fourth moment separately for interpolation. -/
theorem cap_of_aux
    (haux : ∀ S : Finset ℕ, (∀ q ∈ S, Odd q ∧ Squarefree q) →
      (∀ q ∈ S, tailOrder q ≤ 150000) →
      (∑ q ∈ S, tailWeight q / tailOrder q *
        (∑ r ∈ (tailOrder q).divisors, (r.totient:ℝ) / r)) ≤ 2.65)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Odd q ∧ Squarefree q)
    (ht : ∀ q ∈ S, tailOrder q ≤ 150000) (hk : ∀ q ∈ S, ¬ tailKnown q) :
    (∑ q ∈ S, cap q) ≤ 0.000174 := by
  classical
  have hex (q : ℕ) : ∃ p : ℕ, q ∈ S → p.Prime ∧ 30000000 < p ∧ p ∣ q := by
    by_cases hq : q ∈ S
    · have h := hk q hq
      unfold tailKnown at h
      push Not at h
      obtain ⟨p,hp,htp⟩ := h
      exact ⟨p, fun _ => ⟨Nat.prime_of_mem_primeFactors hp,htp,Nat.dvd_of_mem_primeFactors hp⟩⟩
    · exact ⟨0, fun h => (hq h).elim⟩
  choose pick hp using hex
  let remn := fun q => q / pick q
  let tap := fun q => (remn q, pick q)
  let U := S.image remn
  let P := S.image pick
  have he (q : ℕ) (hq : q ∈ S) : pick q * remn q = q := Nat.mul_div_cancel' (hp q hq).2.2
  have hd (q : ℕ) (hq : q ∈ S) : remn q ∣ q := ⟨pick q, by rw [mul_comm, he q hq]⟩
  have hord (d q : ℕ) (hq : q ∈ S) (hdq : d ∣ q) : tailOrder d ≤ 150000 :=
    (Nat.le_of_dvd (tailOrder_pos (hS q hq).1) (tailOrder_dvd hdq)).trans (ht q hq)
  have hU (u : ℕ) (hu : u ∈ U) : Odd u ∧ Squarefree u := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
    exact ⟨(hS q hq).1.of_dvd_nat (hd q hq), (hS q hq).2.squarefree_of_dvd (hd q hq)⟩
  have hoU (u : ℕ) (hu : u ∈ U) : tailOrder u ≤ 150000 := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
    exact hord _ _ hq (hd q hq)
  have hP (p : ℕ) (h : p ∈ P) : Nat.Prime p ∧ 30000000 < p ∧ tailOrder p ≤ 150000 := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact ⟨(hp q hq).1,(hp q hq).2.1,hord _ _ hq (hp q hq).2.2⟩
  have hi : Set.InjOn tap (S : Set ℕ) := by
    intro x hx y hy hxy
    have hm := congrArg (fun t : ℕ × ℕ => t.2 * t.1) hxy
    exact (he x hx).symm.trans (hm.trans (he y hy))
  have hs : S.image tap ⊆ U ×ˢ P := by
    intro t h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact mem_product.mpr ⟨mem_image_of_mem remn hq,mem_image_of_mem pick hq⟩
  calc
    _ ≤ ∑ t ∈ S.image tap, tailCost t.1 t.2 := by
      rw [sum_image hi]
      refine sum_le_sum fun q hq => ?_
      have hs' : Squarefree (pick q * remn q) := by rw [he q hq]; exact (hS q hq).2
      have ho : Odd (pick q * remn q) := by rw [he q hq]; exact (hS q hq).1
      exact le_trans (le_of_eq (congrArg cap (he q hq).symm))
        (cap_gain ho (hp q hq).1 (Nat.coprime_of_squarefree_mul hs'))
    _ ≤ ∑ t ∈ U ×ˢ P, tailCost t.1 t.2 :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => tailCost_nonneg _ _)
    _ ≤ (0.04041 / 30000000 * 48500) *
        (∑ u ∈ U, tailWeight u / tailOrder u *
          (∑ r ∈ (tailOrder u).divisors, (r.totient:ℝ) / r)) := by
      rw [sum_product, mul_sum]
      exact sum_le_sum fun u hu => tail_cost_sum (hU u hu).1 P hP
    _ ≤ _ := by linarith only [haux U hU hoU]

end
end Linnik2.Marjoram

end

/- MarjoramUnknown -/
section
namespace Linnik2.Marjoram
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix GBLin.Alias GBLin.AliasPack
open GBLin.Alias.Dyad Conjectures.Goldbach.AnalyticLargeSieve_aux
open scoped BigOperators Classical
noncomputable section
variable {n m j q Q : ℕ} {S : Finset ℕ}

lemma third (q : ℕ) :
    9 * tailMoment q 3 ≤ 8*0.451 * tailMoment q 2 + tailMoment q 11 / 0.451^8 := by
  have h := sum_le_sum (s:=openNumerators q) (fun a _ =>
    cubic (sq_nonneg ‖oddOrbitLimit q a‖) (by norm_num : (0:ℝ) < 0.451))
  rw [sum_add_distrib,←mul_sum,←mul_sum,←sum_div] at h
  have h' : 9 * prim q 3 ≤ 8*0.451 * prim q 2 + prim q 11 / 0.451^8 := by
    unfold prim
    simpa only [pow_mul] using h
  have hh := div_le_div_of_nonneg_right h' (sq_nonneg (q.totient:ℝ))
  unfold tailMoment
  rwa [add_div, mul_div_assoc,mul_div_assoc,div_right_comm (prim q 11)] at hh

theorem unknown (h : ∀ q ∈ S, Odd q ∧ Squarefree q) (ht : ∀ q ∈ S, tailOrder q ≤ 150000)
    (hk : ∀ q ∈ S, ¬tailKnown q) :
    ∑ q ∈ S, g q ≤ 0.00008326 := by
  have hl (q : ℕ) (hq : q ∈ S) : 2^24 ≤ q := by
    have hn := hk q hq
    unfold tailKnown at hn
    push Not at hn
    obtain ⟨p,hp,he⟩ := hn
    have h₂ := Nat.le_of_dvd (h q hq).1.pos (Nat.dvd_of_mem_primeFactors hp)
    omega
  have h₁ := k11_unknown_of_J sum_J S h ht hk
  have hc := cap_of_aux tail_aux S h ht hk
  have h₃ := sum_le_sum (s:=S) fun q _ => third q
  have hj := tail24 h hl
  have he (q : ℕ) : g q =
      0.00035 * tailMoment q 1 + 0.235 * tailMoment q 2 + 4.5 * tailMoment q 3 := by
    unfold g tailMoment
    ring
  simp only [he,cap,sum_add_distrib,←mul_sum,←sum_div] at hc h₃ ⊢
  norm_num at h₃
  linarith only [h₁,hc,h₃,hj]

end
end Linnik2.Marjoram

end

/- MarjoramMain -/
section
namespace Linnik2.Marjoram
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix GBLin.Alias GBLin.AliasPack
open GBLin.Alias.Dyad Conjectures.Goldbach.AnalyticLargeSieve_aux
open scoped BigOperators Classical
noncomputable section
variable {n m j q Q : ℕ} {S : Finset ℕ}

theorem known (h : ∀ q ∈ S, Odd q ∧ Squarefree q) (ht : ∀ q ∈ S, 16384 ≤ q)
    (hb : ∀ q ∈ S, tailOrder q ≤ 150000) (hk : ∀ q ∈ S, tailKnown q) :
    ∑ q ∈ S, g q ≤ 0.00041142 := by
  rw [←sum_filter_add_sum_filter_not S (fun q => tailOrder q ≤ 10000)]
  refine (add_le_add (Mid.low_of_cert OrderData.verified Mid.cert _
    (fun q hq => h _ (mem_filter.mp hq).1) (fun q hq => ht _ (mem_filter.mp hq).1)
    (fun _ hq => (mem_filter.mp hq).2) (fun q hq => hk _ (mem_filter.mp hq).1))
    (middle (fun q hq => h _ (mem_filter.mp hq).1)
      (fun _ hq => not_le.mp (mem_filter.mp hq).2)
      (fun q hq => hb _ (mem_filter.mp hq).1) (fun q hq => hk _ (mem_filter.mp hq).1))).trans ?_
  norm_num

theorem main (h : ∀ q ∈ S, Odd q ∧ Squarefree q) (ht : ∀ q ∈ S, 16384 ≤ q) :
    ∑ q ∈ S, g q ≤ 0.00057004 := by
  have h₁ (R : Finset ℕ) (hr : R ⊆ S) (hb : ∀ q ∈ R, tailOrder q ≤ 150000) :
      ∑ q ∈ R, g q ≤ 0.00041142 + 0.00008326 := by
    rw [←sum_filter_add_sum_filter_not R tailKnown]
    exact add_le_add (known (fun q hq => h _ (hr (mem_filter.mp hq).1))
      (fun q hq => ht _ (hr (mem_filter.mp hq).1))
      (fun q hq => hb _ (mem_filter.mp hq).1) (fun _ hq => (mem_filter.mp hq).2))
      (unknown (fun q hq => h _ (hr (mem_filter.mp hq).1))
        (fun q hq => hb _ (mem_filter.mp hq).1) (fun _ hq => (mem_filter.mp hq).2))
  rw [←sum_filter_add_sum_filter_not S (fun q => tailOrder q ≤ 150000)]
  exact (add_le_add (h₁ _ (filter_subset _ _) (fun _ hq => (mem_filter.mp hq).2))
    (high (fun q hq => h _ (mem_filter.mp hq).1)
      (fun _ hq => not_le.mp (mem_filter.mp hq).2))).trans (by norm_num)

end
end Linnik2.Marjoram

end

/- DaphneGram -/
section
namespace Linnik2.Finch.Azalea.Daphne
open Finset Ash GBLin.Alias.Carry
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {x y n m a b k : ℕ}

lemma digit_lt (x i : ℕ) : digit x i < radix := Nat.mod_lt _ (by decide)

def vec (n x : ℕ) : Coeff :=
  List.ofFn (fun i : Fin n => ((digit x i:ℕ):ℤ) - (offset:ℤ))

def diag (n x y : ℕ) : ℕ := Nat.mod (Nat.shiftRight (Nat.mul (fwd n x) (rev n y))
  (Nat.mul 72 (Nat.sub n 1))) wide

lemma fwd_repr (n x : ℕ) : fwd n x = ∑ i ∈ range n, digit x i * wide ^ i := by
  rw [fwd,many_eq]
  refine sum_congr rfl fun i _ => ?_
  change digit x i <<< (72*i) = _
  rw [Nat.shiftLeft_eq,pow_mul]
  rfl

lemma rev_repr (n x : ℕ) : rev n x =
    ∑ i ∈ range n, digit x i * wide ^ (n-1-i) := by
  rw [rev,many_eq]
  refine sum_congr rfl fun i _ => ?_
  change digit x i <<< (72*(n-1-i)) = _
  rw [Nat.shiftLeft_eq,pow_mul]
  rfl

lemma diag_eq (hn : n < 256) (x y : ℕ) :
    diag n x y = ∑ i ∈ range n, digit x i * digit y i := by
  let f (p : ℕ × ℕ) := digit x p.1 * digit y p.2
  let e (p : ℕ × ℕ) := p.1 + (n-1-p.2)
  have hs : ∑ t ∈ range n ×ˢ range n, f t < wide := by
    refine lt_of_le_of_lt (sum_le_sum (s:=range n ×ˢ range n) fun p _ =>
      Nat.mul_le_mul (digit_lt x p.1).le (digit_lt y p.2).le) ?_
    rw [sum_const,card_product,card_range,smul_eq_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_of_lt_succ hn)
      (Nat.le_of_lt_succ hn))) (by decide)
  have hp : fwd n x * rev n y = ∑ t ∈ range n ×ˢ range n, f t * wide ^ e t := by
    rw [fwd_repr,rev_repr,sum_mul_sum,sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    dsimp only [f,e]
    rw [pow_add]
    ac_rfl
  change (fwd n x * rev n y) >>> (72 * (n-1)) % wide = _
  rw [Nat.shiftRight_eq_div_pow,pow_mul,hp,show (2:ℕ)^72 = wide from rfl,
    digit_sum _ f e hs (n-1),sum_product]
  refine sum_congr rfl fun i hi => ?_
  have he (j : ℕ) (hj : j ∈ range n) : e (i,j) = n-1 ↔ i = j := by
    have := mem_range.mp hj
    unfold e
    dsimp
    omega
  rw [sum_congr rfl (g:=fun j => if i=j then f (i,j) else 0) (fun j hj => by simp only [he j hj])]
  simp only [sum_ite_eq,hi,ite_true,f]

end
end Linnik2.Finch.Azalea.Daphne

end

/- DaphneDot -/
section
namespace Linnik2.Finch.Azalea.Daphne
open Finset Ash GBLin.Alias.Carry
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {x y n m a b k : ℕ}

lemma dot_eq (hn : n < 256) (x y : ℕ) :
    dot (vec n x) (vec n y) = (diag n x y:ℤ) + n*(offset:ℤ)^2 - (lin n x + (lin n y:ℤ)) := by
  rw [dot_formula _ _ (n:=n) (by simp [vec]),diag_eq hn,lin,lin,many_eq,many_eq]
  simp only [vec,List.getD_eq_getElem?_getD,List.getElem?_ofFn,Fin.isLt,↓reduceDIte,
    Option.getD_some]
  rw [← Fin.sum_univ_eq_sum_range (fun i => digit x i * digit y i) n]
  simp only [show Nat.mul = (· * ·) by rfl]
  push_cast
  have hx : (∑ i ∈ range n, (digit x i:ℤ)) = ∑ i : Fin n, (digit x i:ℤ) :=
    (Fin.sum_univ_eq_sum_range (fun i => (digit x i:ℤ)) n).symm
  have hy : (∑ i ∈ range n, (digit y i:ℤ)) = ∑ i : Fin n, (digit y i:ℤ) :=
    (Fin.sum_univ_eq_sum_range (fun i => (digit y i:ℤ)) n).symm
  have he : n*(offset:ℤ)^2 = ∑ _ : Fin n, (offset:ℤ)^2 := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [hx,hy,he,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib,←sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

def val (v : Pay) := (v.1:ℤ) - v.2

lemma cross_eq (hn : n < 256) (x y : ℕ) :
    val (cross n (encode n x) (encode n y)) = dot (vec n x) (vec n y) := by
  change ((diag n x y + n * 18014398509481984:ℕ):ℤ) - ((lin n x + lin n y:ℕ):ℤ) = _
  rw [dot_eq hn]
  push_cast
  rfl

end
end Linnik2.Finch.Azalea.Daphne

end

/- DaphneBag -/
section
namespace Linnik2.Finch.Azalea.Daphne
open Finset Ash GBLin.Alias.Carry
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {x y n m a b k : ℕ}

def value (F : ℕ → ℝ) (l : Bag) := (l.map fun z => (val z.2:ℝ) * F z.1).sum

lemma value_nil (F : ℕ → ℝ) : value F [] = 0 := rfl
lemma value_cons (F : ℕ → ℝ) (z : Cell) (l : Bag) :
    value F (z::l) = (val z.2:ℝ) * F z.1 + value F l := by simp [value]
lemma value_append (F : ℕ → ℝ) (l r : Bag) :
    value F (l++r) = value F l + value F r := by simp [value]

lemma val_add (u v : Pay) : val (add u v) = val u + val v := by
  change ((u.1 + v.1:ℕ):ℤ) - ((u.2 + v.2:ℕ):ℤ) = _
  simp only [val,Nat.cast_add]
  ring

lemma value_weave (F : ℕ → ℝ) (n : ℕ) (l r : Bag) :
    value F (weave n l r) = value F l + value F r := by
  induction n generalizing l r with
  | zero => rw [weave,value_append]
  | succ n ih =>
    cases l with
    | nil => rw [weave,value_nil,zero_add]
    | cons u l =>
      cases r with
      | nil => simp [weave,value_nil]
      | cons v r =>
        rw [weave,Bool.cond_eq_ite]
        split
        · rw [value_cons,ih,←add_assoc,value_cons F u]
        rw [value_cons,ih,add_left_comm,value_cons F v]

lemma value_pair (F : ℕ → ℝ) (n : ℕ) (A : List Bag) :
    value F (pairUp n A).flatten = value F A.flatten := by
  induction A using pairUp.induct with
  | case1 l r more ih =>
    rw [pairUp,List.flatten_cons,List.flatten_cons,List.flatten_cons,value_append,
      value_weave,ih,value_append,value_append,add_assoc]
  | case2 a h =>
    cases a with
    | nil => rfl
    | cons l a =>
      cases a with
      | nil => rfl
      | cons r t => exact (h l r t rfl).elim

lemma value_chain (F : ℕ → ℝ) (n : ℕ) (A : List Bag) :
    value F (chain n A).flatten = value F A.flatten := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chain,value_pair,ih]

lemma value_regroup (F : ℕ → ℝ) (k : ℕ) (u : Pay) (l : Bag) :
    value F (regroup k u l) = (val u:ℝ) * F k + value F l := by
  induction l generalizing k u with
  | nil => rw [regroup,value_cons]
  | cons a l ih =>
    simp only [regroup,Bool.cond_eq_ite,Nat.beq_eq]
    split
    · next he =>
        rw [ih,val_add,Int.cast_add,add_mul,add_assoc,he,value_cons F a]
    rw [value_cons,ih,value_cons F a]

end
end Linnik2.Finch.Azalea.Daphne

end

/- DaphneRestore -/
section
namespace Linnik2.Finch.Azalea.Daphne
open Finset Ash GBLin.Alias.Carry
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {x y n m a b k : ℕ}

def unpack (g : ℕ → Tag) (l : Bag) : Poly := l.map fun t => (g t.1,val t.2)
def restore (g : ℕ → Tag) (A : List Bag) : Poly :=
  unpack g (regroup 0 (0,0) (chain 15 A).flatten)

abbrev Plan := List (List Bag)
def recover (g : ℕ → Tag) (P : Plan) : Poly := P.flatMap (restore g)
def rate (P : Plan) : ℕ := (P.map total).sum

lemma cash_unpack (F : Tag → ℝ) (g : ℕ → Tag) (l : Bag) :
    cash F (unpack g l) = value (F ∘ g) l := by
  simp [unpack,cash,value,Function.comp_def]

lemma size_unpack (g : ℕ → Tag) (l : Bag) :
    size (unpack g l) = fee l := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [show unpack g (u::l) = (g u.1,val u.2)::unpack g l from rfl,size,ih,fee]
    change |(u.2.1:ℤ)-u.2.2| + (fee l:ℤ) =
      ((u.2.1 - u.2.2 + (u.2.2 - u.2.1) + fee l:ℕ):ℤ)
    rw [Nat.cast_add,abs_eq_max_neg]
    omega

lemma size_append (l r : Poly) : size (l++r) = size l + size r := by
  induction l with
  | nil => simp [size]
  | cons u l ih => rw [List.cons_append,size,ih,size,add_assoc]

lemma size_recover (g : ℕ → Tag) (P : Plan) : size (recover g P) = rate P := by
  induction P with
  | nil => rfl
  | cons A P ih =>
    change size (restore g A ++ recover g P) = ((total A + rate P : ℕ):ℤ)
    rw [size_append,ih,Nat.cast_add,restore,size_unpack,total]

lemma cash_recover (F : Tag → ℝ) (g : ℕ → Tag) (P : Plan) :
    cash F (recover g P) = value (F ∘ g) P.flatten.flatten := by
  induction P with
  | nil => rfl
  | cons A P ih =>
    rw [show recover g (A::P) = restore g A ++ recover g P from rfl,cash_append,ih,
      restore,cash_unpack,value_regroup,value_chain,List.flatten_cons,List.flatten_append,value_append]
    simp only [val,Nat.cast_zero,sub_zero,Int.cast_zero,zero_mul,zero_add]

end
end Linnik2.Finch.Azalea.Daphne

end

/- PyrusRestore -/
section
namespace Linnik2.Finch.Melia.Pyrus
open Ore
open Finset hiding val
open Azalea.Daphne (regroup)
open Azalea.Daphne (Cell Pay val val_add Packed encode vec cross Bag value
  value_nil value_cons value_append value_chain value_regroup fee Plan rate)
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {x y n m a b k : ℕ}

def unpack (g : ℕ → Tag) (l : Bag) : Poly := l.map fun t => (g t.1,val t.2)
def restore (g : ℕ → Tag) (A : List Bag) : Poly :=
  unpack g (regroup 0 (0,0) (Azalea.Daphne.chain 15 A).flatten)

def recover (g : ℕ → Tag) (P : Plan) : Poly := P.flatMap (restore g)

lemma cash_unpack (F : Tag → ℝ) (g : ℕ → Tag) (l : Bag) :
    cash F (unpack g l) = value (F ∘ g) l := by
  simp [unpack,cash,value,Function.comp_def]

lemma size_unpack (g : ℕ → Tag) (l : Bag) :
    size (unpack g l) = fee l := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [show unpack g (u::l) = (g u.1,val u.2)::unpack g l from rfl,size,ih,fee]
    change |(u.2.1:ℤ)-u.2.2| + (fee l:ℤ) =
      ((u.2.1 - u.2.2 + (u.2.2 - u.2.1) + fee l:ℕ):ℤ)
    rw [Nat.cast_add,abs_eq_max_neg]
    omega

lemma size_append (l r : Poly) : size (l++r) = size l + size r := by
  induction l with
  | nil => simp [size]
  | cons u l ih => rw [List.cons_append,size,ih,size,add_assoc]

lemma size_recover (g : ℕ → Tag) (P : Plan) : size (recover g P) = rate P := by
  induction P with
  | nil => rfl
  | cons A P ih =>
    change size (restore g A ++ recover g P) = ((Azalea.Daphne.total A + rate P : ℕ):ℤ)
    rw [size_append,ih,Nat.cast_add,restore,size_unpack,Azalea.Daphne.total]

lemma cash_recover (F : Tag → ℝ) (g : ℕ → Tag) (P : Plan) :
    cash F (recover g P) = value (F ∘ g) P.flatten.flatten := by
  induction P with
  | nil => rfl
  | cons A P ih =>
    rw [show recover g (A::P) = restore g A ++ recover g P from rfl,cash_append,ih,
      restore,cash_unpack,value_regroup,value_chain,List.flatten_cons,List.flatten_append,value_append]
    simp only [val,Nat.cast_zero,sub_zero,Int.cast_zero,zero_mul,zero_add]

end
end Linnik2.Finch.Melia.Pyrus

end

/- PyrusKey -/
section
namespace Linnik2.Finch.Melia.Pyrus
open Ore
open Finset hiding val
open Azalea.Daphne (Cell Pay val val_add Packed encode vec cross Bag value
  value_nil value_cons value_append value_chain value_regroup fee Plan rate)
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {x y n m a b k : ℕ}

def small (s : ℤ) (a : Chord) :=
  |a.a| ≤ s ∧ |a.b| ≤ s ∧ |a.c| ≤ s ∧ |a.d| ≤ s
def short (k : ℕ) (a : Amp) :=
  a.a ≤ k ∧ a.b ≤ k ∧ a.c ≤ k

def fits (u : Tag) := |u.y| ≤ 30 ∧ |u.z| ≤ 30 ∧ |u.p.e| ≤ 30 ∧
  small 6 u.p ∧ small 6 u.q ∧ |u.q.e| ≤ 6 ∧ short 2 u.b ∧ short 2 u.d

lemma key_neg (u : Tag) : key u.neg = -key u := by
  simp only [key,bits,Tag.neg,Chord.neg]
  ring

lemma fits_neg {u : Tag} (h : fits u) : fits u.neg := by
  simpa [fits,small,Tag.neg,Chord.neg] using h

private lemma extract16 {k l x y : ℤ} (hk : |k| ≤ 6) (hl : |l| ≤ 6)
    (h : k+16*x = l+16*y) : k = l ∧ x = y := by
  rw [abs_le] at hk hl
  omega

private lemma extract64 {k l x y : ℤ} (hk : |k| ≤ 30) (hl : |l| ≤ 30)
    (h : k+64*x = l+64*y) : k = l ∧ x = y := by
  rw [abs_le] at hk hl
  omega

lemma bits_inj {a b : Chord} {x y : ℤ} (ha : small 6 a) (hb : small 6 b)
    (h : bits a x = bits b y) :
    a.a = b.a ∧ a.b = b.b ∧ a.c = b.c ∧ a.d = b.d ∧ x = y := by
  obtain ⟨a₁,a₂,a₃,a₄⟩ := ha
  obtain ⟨b₁,b₂,b₃,b₄⟩ := hb
  obtain ⟨hu,h⟩ := extract16 a₁ b₁ h
  obtain ⟨hv,h⟩ := extract16 a₂ b₂ h
  obtain ⟨hw,h⟩ := extract16 a₃ b₃ h
  exact ⟨hu,hv,hw,extract16 a₄ b₄ h⟩

lemma ink_lt {a : Amp} (h : short 2 a) : ink a < 27 := by
  change a.a+3*(a.b+3*a.c) < 27
  unfold short at h
  omega

private lemma extract3 {x y i j : ℕ} (hx : x ≤ 2) (hy : y ≤ 2)
    (e : x+3*i = y+3*j) : x=y ∧ i=j := by omega

lemma ink_inj {a b : Amp} (ha : short 2 a) (hb : short 2 b)
    (e : ink a = ink b) : a = b := by
  change a.a+3*(a.b+3*a.c) = b.a+3*(b.b+3*b.c) at e
  obtain ⟨h,k⟩ := extract3 ha.1 hb.1 e
  obtain ⟨l,m⟩ := extract3 ha.2.1 hb.2.1 k
  change Amp.mk a.a a.b a.c = b
  rw [h,l,m]

lemma key_inj {u v : Tag} (hu : fits u) (hv : fits v) (h : key u = key v)
    (hw : tint u = tint v) : u = v := by
  obtain ⟨a,b,c,d,e,_,f,g⟩ := hu
  obtain ⟨j,k,l,m,n,_,p,q⟩ := hv
  obtain ⟨hy,h⟩ := extract64 a j h
  obtain ⟨hz,h⟩ := extract64 b k h
  obtain ⟨hp,h⟩ := extract64 c l h
  obtain ⟨pa,pb,pc,pd,h⟩ := bits_inj d m h
  obtain ⟨qa,qb,qc,qd,qe⟩ := bits_inj e n h
  have hc {a b c d : ℕ} (ha : a < 27) (hb : c < 27)
      (h : a+27*b = c+27*d) : a=c ∧ b=d := by omega
  obtain ⟨t₁,t₂⟩ := hc (ink_lt f) (ink_lt p) hw
  change Tag.mk u.y u.z ⟨u.p.a,u.p.b,u.p.c,u.p.d,u.p.e⟩ ⟨u.q.a,u.q.b,u.q.c,u.q.d,u.q.e⟩ u.b u.d = v
  rw [hy,hz,pa,pb,pc,pd,hp,qa,qb,qc,qd,qe,ink_inj f p t₁,ink_inj g q t₂]

lemma tint_lt {u : Tag} (h : fits u) : tint u < 729 := by
  obtain ⟨_,_,_,_,_,_,a,b⟩ := h
  have := ink_lt a
  have := ink_lt b
  change ink u.b + 27*ink u.d < 729
  omega

def symmetric (k : ℕ) : Tag :=
  if h : ∃ u, fits u ∧ serial u = k then h.choose else Tag.neutral

lemma symmetric_key {F : Tag → ℝ} (hF : ∀ v, F v.neg = F v) {u : Tag} (hu : fits u) :
    F (symmetric (serial u)) = F u := by
  have h : ∃ v, fits v ∧ serial v = serial u := ⟨u,hu,rfl⟩
  rw [symmetric,dite_eq_left h]
  obtain ⟨hv,he⟩ := h.choose_spec
  let v := h.choose
  have hh := tint_lt hu
  have hi := tint_lt hv
  change tint v + 729*(key v).natAbs = tint u + 729*(key u).natAbs at he
  have he₁ : tint v = tint u := by change tint v < 729 at hi; omega
  have he₂ : key v = key u ∨ key v = -key u := by omega
  rcases he₂ with h₁|h₁
  · rw [key_inj hv hu h₁ he₁]
  rw [key_inj hv (fits_neg hu) (by rw [key_neg];exact h₁) he₁,hF]

end
end Linnik2.Finch.Melia.Pyrus

end

/- PyrusBounds -/
section
namespace Linnik2.Finch.Melia.Pyrus
open Ore
open Finset hiding val
open Azalea.Daphne (Cell Pay val val_add Packed encode vec cross Bag value
  value_nil value_cons value_append value_chain value_regroup fee Plan rate)
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {x y n m a b k : ℕ}

def close (u : Tag) := |u.y| ≤ 15 ∧ |u.z| ≤ 15 ∧ small 3 u.p ∧ small 3 u.q ∧ u.q.e = 0 ∧ short 1 u.b ∧ short 1 u.d

lemma small_minus {a b : Chord} (ha : small 3 a) (hb : small 3 b) : small 6 (a.minus b) := by
  simp only [small,Chord.minus,abs_le] at *
  omega

lemma fits_pair {u v : Tag} (hu : close u) (hv : close v) : fits (pairTag v u) := by
  obtain ⟨hu₁,hu₂,hu₃,hu₄,hu₅,hu₆,hu₇⟩ := hu
  obtain ⟨hv₁,hv₂,hv₃,hv₄,hv₅,hv₆,hv₇⟩ := hv
  refine ⟨?_,?_,?_,small_minus hu₃ hv₃,small_minus hu₄ hv₄,?_,?_,?_⟩ <;>
    simp only [pairTag,slot,Tag.minus,Chord.minus,short,Amp.add,abs_le] at * <;> omega

lemma fits_rot {u v : Tag} (hu : close u) (hv : close v) : fits (rotate (pairTag v u)) := by
  obtain ⟨hu₁,hu₂,hu₃,hu₄,hu₅,hu₆,hu₇⟩ := hu
  obtain ⟨hv₁,hv₂,hv₃,hv₄,hv₅,hv₆,hv₇⟩ := hv
  refine ⟨?_,?_,?_,small_minus hu₃ hv₃,small_minus hu₄ hv₄,?_,?_,?_⟩ <;>
    simp only [rotate,pairTag,slot,Tag.minus,Chord.minus,short,Amp.add,abs_le] at * <;> omega

def light (u : Tag) := fits u ∧ u.p.e = 0

lemma light_strip {u : Tag} (hu : fits u) : light (strip u) := by
  obtain ⟨a,b,_,c,d,e,f,g⟩ := hu
  exact ⟨⟨a,b,by change |(0:ℤ)| ≤ 30;norm_num,c,d,e,f,g⟩,rfl⟩

lemma light_half {u : Tag} (hu : light u) : light u.half := by
  obtain ⟨⟨a,b,_,⟨_,p,q,r⟩,⟨_,s,t,v⟩,e,⟨_,g,h'⟩,⟨_,i,j⟩⟩,f⟩ := hu
  have h (x : ℤ) (hx : |x| ≤ 30) : |x/2| ≤ 30 := by rw [abs_le] at *;omega
  have h₀ : |(0:ℤ)| ≤ 30 := by norm_num
  have h₁ : |(0:ℤ)| ≤ 6 := by norm_num
  exact ⟨⟨h _ a,h _ b,h₀,⟨p,q,r,by change |u.p.e| ≤ 6;rw [f];exact h₁⟩,⟨s,t,v,e⟩,h₁,⟨g,h',Nat.zero_le _⟩,⟨i,j,Nat.zero_le _⟩⟩,rfl⟩

lemma light_roll (n : ℕ) {u : Tag} (hu : light u) : light (u.roll n) := by
  induction n generalizing u with
  | zero => exact hu
  | succ n ih =>
    rw [Tag.roll]
    apply ih
    unfold Tag.step
    split
    · exact light_half hu
    exact hu

lemma fits_canon {u : Tag} (hu : light u) : fits u.canon := by
  have h := (light_roll 4 hu).1
  rw [Tag.canon,Tag.face]
  split
  · exact fits_neg h
  exact h

lemma trim_close (p : Chord) : small 3 (trim p) := by
  simp only [small,trim,lim,abs_le]
  omega

lemma arg_close (a : ℕ) : |arg a| ≤ 15 := by
  have h : wrap a < 31 := Nat.mod_lt _ (by decide)
  rw [arg,abs_le]
  omega

lemma dab_short (x : Amp) : short 1 (dab x) :=
  ⟨min_le_right ..,min_le_right ..,min_le_right ..⟩

lemma stamp_close (z : ℕ) (t : Seed) : close (stamp z t) :=
  ⟨arg_close _,arg_close _,trim_close _,trim_close _,rfl,dab_short _,dab_short _⟩

end
end Linnik2.Finch.Melia.Pyrus

end

/- SandalDial -/
section
namespace Linnik2.Finch.Melia.Pyrus
open Finset Real ZMod Cairn Ore Metre
open Azalea (Curve Bid upgrade)
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I : Type} [Fintype I] {r s t a δ : ℝ} {k l : ℤ}
variable {N : ℕ} [NeZero N] {S T : Set (ZMod N)}
open Skew.Band.Mean Inlet Model Cubes.Full.Half Spectral
open Dahlia (Pattern)
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}

def dial (p : Fin D → Note) (i : Fin D) :=
  ((p i).1,(p ((finRotate D).symm i)).2)

omit [NeZero D] in
lemma dial_ok (hp : ∀ i, OK (p i)) : ∀ i, OK (dial p i) :=
  fun i => ⟨(hp i).1,(hp _).2⟩

lemma rep_one (p : Fin D → Note) (i : Fin D) :
    repeatAt p (i.val+1) = p (finRotate D i) := by
  unfold repeatAt
  refine congrArg p (Fin.ext ?_)
  rw [finRotate_apply,Fin.val_add,Fin.val_one',Nat.add_mod_mod]

lemma rep_two (p : Fin D → Note) (i : Fin D) :
    repeatAt p (i.val+2) = p (finRotate D (finRotate D i)) := by
  unfold repeatAt
  refine congrArg p (Fin.ext ?_)
  rw [finRotate_apply,finRotate_apply,Fin.val_add,Fin.val_add,Fin.val_one',Nat.add_mod_mod,
    Nat.add_mod_mod,Nat.mod_add_mod]

end
end Linnik2.Finch.Melia.Pyrus

end

/- SandalField -/
section
namespace Linnik2.Finch.Melia.Pyrus
open Finset Real ZMod Cairn Ore Metre
open Azalea (Curve Bid upgrade)
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I : Type} [Fintype I] {r s t a δ : ℝ} {k l : ℤ}
variable {N : ℕ} [NeZero N] {S T : Set (ZMod N)}
open Skew.Band.Mean Inlet Model Cubes.Full.Half Spectral
open Dahlia (Pattern)
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}
lemma field_yMid (hp : ∀ i, OK (p i)) (q' : Fin D → Note) (x y : ZMod N) :
    Metre.field N p q' yMid x y = 𝔼 i, (p (finRotate D i)).2 * tip (p i) (pulse N D y i) := by
  have he (i : Fin D) : tag (repeatAt p) (repeatAt q') i.val yMid =
      conj (p i).1 * (p (finRotate D i)).2 := by
    simp [tag,play,level,yMid,Tag.py,Chord.nil,Amp.nil,repeat_self,rep_one,
      Complex.inv_eq_conj (hp i).1]
  have ht (j : ℕ) : Metre.key j x y yMid = y * (↑(1:ℕ):ZMod N) * 2^(j+1) := by
    simp [Metre.key,yMid,Tag.py]
  rw [unfold_field,real_avg]
  refine expect_congr rfl fun i _ => ?_
  simp only [tune,repeat_tag,he,ht,←mul_expect,pos_equiv,pulse,tip]
  rw [mul_right_comm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm]

lemma field_yNext (hp : ∀ i, OK (p i)) (q' : Fin D → Note) (x y : ZMod N) :
    Metre.field N p q' yNext x y = 𝔼 i, (p (finRotate D (finRotate D i))).2 * tip (p i) (pulse N D y i) := by
  have he (i : Fin D) : tag (repeatAt p) (repeatAt q') i.val yNext =
      conj (p i).1 * (p (finRotate D (finRotate D i))).2 := by
    simp [tag,play,level,yNext,Tag.py,Chord.nil,Amp.nil,repeat_self,rep_two,
      Complex.inv_eq_conj (hp i).1]
  have ht (j : ℕ) : Metre.key j x y yNext = y * (↑(1:ℕ):ZMod N) * 2^(j+1) := by
    simp [Metre.key,yNext,Tag.py]
  rw [unfold_field,real_avg]
  refine expect_congr rfl fun i _ => ?_
  simp only [tune,repeat_tag,he,ht,←mul_expect,pos_equiv,pulse,tip]
  rw [mul_right_comm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm]

lemma field_yTimes [NeZero (span D N)] (p q' : Fin D → Note) (x y : ZMod N) :
    Metre.field N p q' yTimes x y = 𝔼 i, (p i).2 * (p (finRotate D i)).2 := by
  have he (i : Fin D) : tag (repeatAt p) (repeatAt q') i.val yTimes =
      Complex.ofReal ((p i).2 * (p (finRotate D i)).2) := by
    simp [tag,play,level,yTimes,Tag.neutral,Chord.nil,Amp.nil,repeat_self,rep_one]
  have ht (j : ℕ) : Metre.key j x y yTimes = 0 := by simp [Metre.key,yTimes,Tag.neutral]
  rw [unfold_field,real_avg]
  refine expect_congr rfl fun i _ => ?_
  simp [tune,repeat_tag,he,ht,expect_const univ_nonempty]

lemma field_zMid (p : Fin D → Note) (hq : ∀ i, OK (q' i)) (x y : ZMod N) :
    Metre.field N p q' zMid x y = 𝔼 i, (q' (finRotate D i)).2 * tip (q' i) (pulse N D (x-y) i) := by
  have he (i : Fin D) : tag (repeatAt p) (repeatAt q') i.val zMid =
      conj (q' i).1 * (q' (finRotate D i)).2 := by
    simp [tag,play,level,zMid,Tag.qz,Chord.nil,Amp.nil,repeat_self,rep_one,
      Complex.inv_eq_conj (hq i).1]
  have ht (j : ℕ) : Metre.key j x y zMid = (x-y) * (↑(1:ℕ):ZMod N) * 2^(j+1) := by
    simp [Metre.key,zMid,Tag.qz]
  rw [unfold_field,real_avg]
  refine expect_congr rfl fun i _ => ?_
  simp only [tune,repeat_tag,he,ht,←mul_expect,pos_equiv,pulse,tip]
  rw [mul_right_comm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm]

lemma field_zNext (p : Fin D → Note) (hq : ∀ i, OK (q' i)) (x y : ZMod N) :
    Metre.field N p q' zNext x y = 𝔼 i, (q' (finRotate D (finRotate D i))).2 * tip (q' i) (pulse N D (x-y) i) := by
  have he (i : Fin D) : tag (repeatAt p) (repeatAt q') i.val zNext =
      conj (q' i).1 * (q' (finRotate D (finRotate D i))).2 := by
    simp [tag,play,level,zNext,Tag.qz,Chord.nil,Amp.nil,repeat_self,rep_two,
      Complex.inv_eq_conj (hq i).1]
  have ht (j : ℕ) : Metre.key j x y zNext = (x-y) * (↑(1:ℕ):ZMod N) * 2^(j+1) := by
    simp [Metre.key,zNext,Tag.qz]
  rw [unfold_field,real_avg]
  refine expect_congr rfl fun i _ => ?_
  simp only [tune,repeat_tag,he,ht,←mul_expect,pos_equiv,pulse,tip]
  rw [mul_right_comm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm]

lemma field_zTimes [NeZero (span D N)] (p q' : Fin D → Note) (x y : ZMod N) :
    Metre.field N p q' zTimes x y = 𝔼 i, (q' i).2 * (q' (finRotate D i)).2 := by
  have he (i : Fin D) : tag (repeatAt p) (repeatAt q') i.val zTimes =
      Complex.ofReal ((q' i).2 * (q' (finRotate D i)).2) := by
    simp [tag,play,level,zTimes,Tag.neutral,Chord.nil,Amp.nil,repeat_self,rep_one]
  have ht (j : ℕ) : Metre.key j x y zTimes = 0 := by simp [Metre.key,zTimes,Tag.neutral]
  rw [unfold_field,real_avg]
  refine expect_congr rfl fun i _ => ?_
  simp [tune,repeat_tag,he,ht,expect_const univ_nonempty]

end
end Linnik2.Finch.Melia.Pyrus

end

/- SandalRotation -/
section
namespace Linnik2.Finch.Melia.Pyrus
open Finset Real ZMod Cairn Ore Metre
open Azalea (Curve Bid upgrade)
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I : Type} [Fintype I] {r s t a δ : ℝ} {k l : ℤ}
variable {N : ℕ} [NeZero N] {S T : Set (ZMod N)}
open Skew.Band.Mean Inlet Model Cubes.Full.Half Spectral
open Dahlia (Pattern)
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}

open Dahlia.Pattern (jump move tangent)

def before (v : Fin D → ℝ) (i : Fin D) := v ((finRotate D).symm i)
def after (v : Fin D → ℝ) (i : Fin D) := v (finRotate D i)

omit [NeZero D] in
lemma rotate_move (v : Fin D → ℝ) :
    Pattern.move v = 2*(𝔼 i, before v i^2)-2*(𝔼 i, before v i*v i) := by
  have hu := Pattern.rot (fun i => (before v i)^2)
  have hv := Pattern.rot (fun i => before v i * v i)
  simp only [before,Equiv.symm_apply_apply] at hu hv
  have hw := Pattern.rot (fun i => v i^2)
  have he : Pattern.move v = 𝔼 i, (v i^2-2*(v i*v (finRotate D i))+v (finRotate D i)^2) :=
    expect_congr rfl fun _ _ => by unfold Pattern.jump; ring
  simp only [before,he,expect_add_distrib,expect_sub_distrib,←mul_expect,hw,hv,hu]
  ring

omit [NeZero D] in
lemma rotate_tangent (v x : Fin D → ℝ) :
    tangent v x = 4*(𝔼 i, v i*x i)-2*(𝔼 i, before v i*x i)-2*(𝔼 i, after v i*x i) -
      2*(𝔼 i, before v i^2)+2*(𝔼 i, before v i*v i) := by
  rw [Pattern.tangent_eq,rotate_move]
  simp only [Pattern.lap,Pattern.jump,Equiv.apply_symm_apply,sub_mul,expect_sub_distrib,before,after]
  ring

omit [NeZero D] in
lemma dial_mid (p : Fin D → Note) (i : Fin D) :
    (dial p (finRotate D i)).2 = (p i).2 := by simp only [dial,Equiv.symm_apply_apply]

omit [NeZero D] in
lemma dial_tip (p : Fin D → Note) (i : Fin D) (x : ℂ) : tip (dial p i) x = tip (p i) x := rfl

end
end Linnik2.Finch.Melia.Pyrus

end

/- SandalAxis -/
section
namespace Linnik2.Finch.Melia.Pyrus
open Finset Real ZMod Cairn Ore Metre
open Azalea (Curve Bid upgrade)
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I : Type} [Fintype I] {r s t a δ : ℝ} {k l : ℤ}
variable {N : ℕ} [NeZero N] {S T : Set (ZMod N)}
open Skew.Band.Mean Inlet Model Cubes.Full.Half Spectral
open Dahlia (Pattern)
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}

def target (k l : ℤ) : Poly :=
  let j : ℤ := edgeUnit
  [(Tag.py,k),(Tag.py1,-2*j),(yMid,2*l+4*j),(yNext,-2*j),(Tag.py2,-(l+2*j)),(yTimes,2*j),
   (Tag.qz,k),(Tag.qz1,-2*j),(zMid,2*l+4*j),(zNext,-2*j),(Tag.qz2,-(l+2*j)),(zTimes,2*j)]

def motion : Pattern where
  u := 5/9
  hu := by norm_num
  w := fun D _ => (1-5/9)/(D:ℝ)
  nn D _ := div_nonneg (by norm_num) (Nat.cast_nonneg _)
  total D _ := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ (NeZero.ne _)]
    norm_num
  edge := 1/12
  safe := by
    refine Or.inr ⟨by norm_num,by norm_num,?_⟩
    intro D i
    have := i.neZero
    rw [mul_div_cancel₀ _ (NeZero.ne _)]
    norm_num

def tally (k l j : ℝ) (v x : Fin D → ℝ) :=
  k*(𝔼 i, x i) - 2*j*(𝔼 i, before v i*x i) + (2*l+4*j)*(𝔼 i, v i*x i) -
   2*j*(𝔼 i, after v i*x i) - (l+2*j)*(𝔼 i, before v i^2) +
   2*j*(𝔼 i, before v i*v i)

lemma motion_score {k l j : ℝ} (h : 5/9 = k/(k+2*l))
    (hj : 1/12 = j/(k+2*l)) (hk : 0 < k+2*l) (p : Fin D → Note) (x : ZMod N) :
    motion.test p x = (k+2*l)⁻¹ *
     (tally k l j (fun i => (p i).2) (fun i => tip (p i) (pulse N D x i)) + l) := by
  have ht : (5/9:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  have he : motion.test p x = (Pattern.spread ht).test p x + 1/12 *
    Pattern.tangent (fun i => (p i).2) (fun i => tip (p i) (pulse N D x i)) := by
    simp only [motion,Pattern.test,Pattern.value,Pattern.spread,zero_mul,add_zero]
    rfl
  rw [he,spread_score,rotate_tangent,tally]
  have hu := Pattern.rot (fun i => before (fun i => (p i).2) i^2)
  simp only [before,Equiv.symm_apply_apply] at hu
  simp only [before,hu,h,hj]
  field_simp
  ring

end
end Linnik2.Finch.Melia.Pyrus

end

/- SandalMatch -/
section
namespace Linnik2.Finch.Melia.Pyrus
open Finset Real ZMod Cairn Ore Metre
open Azalea (Curve Bid upgrade)
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I : Type} [Fintype I] {r s t a δ : ℝ} {k l : ℤ}
variable {N : ℕ} [NeZero N] {S T : Set (ZMod N)}
open Skew.Band.Mean Inlet Model Cubes.Full.Half Spectral
open Dahlia (Pattern)
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}

lemma dial_value [NeZero (span D N)] (k l : ℤ)
    (hp : ∀ i, OK (p i)) (hq : ∀ i, OK (q' i)) (x y : ZMod N) :
    pay (Metre.field N (dial p) (dial q')) (target k l) x y =
      Complex.ofReal (tally k l edgeUnit (fun i => (p i).2) (fun i => tip (p i) (pulse N D y i)) +
        tally k l edgeUnit (fun i => (q' i).2) (fun i => tip (q' i) (pulse N D (x-y) i))) := by
  have h1 := dial_ok hp
  have h2 := dial_ok hq
  simp only [pay,target,cash_cons,cash_nil,field_py h1,field_qz _ h2,field_py1 h1,field_qz1 _ h2,
    field_py2,field_qz2,field_yMid h1,field_yNext h1,field_yTimes,field_zMid _ h2,
    field_zNext _ h2,field_zTimes,dial_tip,dial_mid]
  congr 1
  simp only [tally,before,after,dial]
  push_cast
  ring

lemma fixture [NeZero (span D N)] (h : 5/9 = (k:ℝ)/(k+2*l))
    (hj : 1/12 = (edgeUnit:ℝ)/(k+2*(l:ℝ))) (hk : 0 < (k:ℝ)+2*l)
    (hp : ∀ i, OK (p i)) (hq : ∀ i, OK (q' i)) :
    motion.dual (N:=N) p q' =
      (((k:ℝ)+2*l)⁻¹:ℝ) • (pay (Metre.field N (dial p) (dial q')) (target k l) +
        ((2*(l:ℝ):ℝ):ℂ) • 1) := by
  funext x y
  simp only [Pattern.dual,motion_score h hj hk,Pi.smul_apply,Pi.add_apply,dial_value k l hp hq,
    Pi.one_apply,Complex.real_smul,smul_eq_mul,mul_one,←Complex.ofReal_add,←Complex.ofReal_mul]
  congr 1
  ring

end
end Linnik2.Finch.Melia.Pyrus

end

/- PyrusBook -/
section
namespace Linnik2.Finch.Melia.Pyrus
open Ore
open Finset hiding val
open Azalea.Daphne (Cell Pay val val_add Packed encode vec cross Bag value
  value_nil value_cons value_append value_chain value_regroup fee Plan rate)
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {x y n m a b k : ℕ}

open ZMod Oar Metre Cairn
open Azalea (Shade Trial Bid Curve upgrade)
open Skew.Band.Mean Inlet Model Cubes.Full.Half Spectral
open Dahlia (Pattern)
variable {I : Type} [Fintype I] {N : ℕ} [NeZero N]
variable {p q : ℕ → Note} {r : ℝ}

def Same (l d : Poly) := ∀ F : Tag → ℝ, (∀ v, F v.neg = F v) → cash F l = cash F d

lemma shade_same (hp : ∀ i, OK (p i)) (hq : ∀ i, OK (q i)) (j : ℕ)
    {l d : Poly} (h : Same l d) : Shade (stone (N:=N) p q j d) (size l) := by
  have he : stone (N:=N) p q j l = stone (N:=N) p q j d := by
    funext x y t
    rw [stone,stone,h _ (by intro v;simp only [arc,ray_neg hp hq,Complex.conj_re])]
  rw [←he]
  exact stone_cover hp hq _ _

lemma face_le (l : Poly) : (l.map faceValue).sum ≤ size l := by
  induction l with
  | nil => exact le_rfl
  | cons u l ih =>
    rw [List.map_cons,List.sum_cons,size]
    exact add_le_add (by rw [faceValue];split;exact le_abs_self _;exact le_rfl) ih

lemma gate_price {S T : Set (ZMod N)} {F : Measure N} {δ : ℝ} (h : Gate S T F m δ)
    {l d : Poly} (hd : Same d (l.map fixed)) (hl : need l ≤ m) :
    Mark S T (pay F l) ((size d:ℝ)+budget l*(4*δ)) (2*(tolls d+0)) := by
  have he : pay F d = pay F (l.map fixed) := by
    funext x y
    rw [pay,pay,hd _ (by intro v;rw [h.neg])]
  have h₀ := (good d h.bound h.one).relax (show ((d.map faceValue).sum:ℝ) ≤ (size d:ℝ)
    by exact_mod_cast face_le d) le_rfl
  rw [he] at h₀
  have hs := h₀.add (Mark.base (h.errors l hl))
  rw [add_sub_cancel] at hs
  exact hs

structure Result (d : Chalk) (k l : ℤ) where
  z : Poly
  m : Poly
  f : Poly
  hz : Same z d.Z
  hm : Same m (swing (core d.packet))
  hf : Same f ((target k l ++ deck d.Y).map fixed)

namespace Result
variable {d : Chalk} {k l : ℤ}
def price (h : Result d k l) := size h.z + size h.m
def bill (h : Result d k l) := h.price + size h.f

lemma enter (h : Result d k l) (hp : ∀ i, OK (p i)) (hq : ∀ i, OK (q i)) (j : ℕ) :
    ∃ D, Trial (face p q j d.X) (-face p q j d.Y) (stone (N:=N) p q j (tiles d.m)) D
      ((h.price:ℝ)/2) := by
  rw [price,Int.cast_add]
  have hs := shade_same (N:=N) hp hq j h.hm
  rw [stone_swing] at hs
  have hn (l : Poly) : 0 ≤ (size l:ℝ) := by exact_mod_cast size_nonneg l
  exact (d.board hp hq _).trial (hn _) (hn _) (shade_same hp hq _ h.hz) hs

lemma bid (h : Result d k l) (hp : ∀ i, OK (p i)) (hq : ∀ i, OK (q i))
    (j : ℕ) (T : Set (ZMod N)) :
    Bid T (-face p q j d.Y) ((h.price:ℝ)/2) (2*weight d.X+cost d.Y) := by
  obtain ⟨_,hc⟩ := h.enter (N:=N) hp hq j
  exact hc.close (weight_nn _) (cost_nn _) (weight_paid hp hq _ _) (cost_paid hp hq _ _) _

lemma tender [Nonempty I] (h : Result d k l) {P R : I → ℕ → Note}
    (hp : ∀ i j, OK (P i j)) (hr : ∀ i j, OK (R i j))
    (j : I → ℕ) (S T : Set (ZMod N)) :
    Curve S T (-pay (series P R j) (deck d.Y)) h.price (loss d) := by
  have h₁ := Bid.mean (fun i => h.bid (hp i) (hr i) (j i) T)
  have he := (h₁.curve S).scale (by norm_num : (0:ℝ) ≤ 2)
  convert he using 1
  · funext x y
    simp only [series,pay_mix,face,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,
      expect_neg_distrib,Complex.real_smul,←mul_expect]
    push_cast
    ring
  · ring
  unfold loss
  ring

theorem book (H : Result d k l) (hj : 1/12 = (edgeUnit:ℝ)/(k+2*(l:ℝ)))
    (h : 5/9 = (k:ℝ)/(k+2*l)) (hk : 0 < (k:ℝ)+2*l) (hl : 0 ≤ (l:ℝ))
    (hb : (H.bill:ℝ) < (k+2*(l:ℝ))*r-2*l) :
    motion.Permit r := by
  let a := target k l ++ deck d.Y
  obtain ⟨δ,hδ,hg⟩ := allowance (budget a) hb
  let w := ((k:ℝ)+2*l)⁻¹
  refine ⟨need a,δ,hδ,(w+w^2)*(2*(2*(loss d+2*(tolls H.f+0))+
    ((2*(l:ℝ))+(2*(l:ℝ))^2)*0)),?_⟩
  intro D N _ _ _ S T p q' hp hq hm hs
  have hg' := field_gate (T:=T) (dial_ok hp) (dial_ok hq) hδ.le hm hs
  have ht' := H.tender (fun _ => repeat_unit (dial_ok hp)) (fun _ => repeat_unit (dial_ok hq))
    (fun i : Fin (span D N*D) => i.val) S T
  change Curve S T (-pay (Metre.field N (dial p) (dial q')) (deck d.Y)) H.price (loss d) at ht'
  have hm' := ht'.add (upgrade (gate_price hg' H.hf le_rfl))
  rw [pay_add,add_comm (pay _ (target _ _)),neg_add_cancel_left] at hm'
  have h₁ := upgrade ((Mark.base (Finch.unit S T)).scale
    (show (0:ℝ) ≤ 2*l by positivity))
  have hu := (hm'.add h₁).scale (inv_nonneg.mpr hk.le)
  rw [fixture h hj hk hp hq]
  refine hu.relax ?_ le_rfl
  rw [inv_mul_le_iff₀ hk]
  rw [bill,Int.cast_add] at hg
  linarith only [hg]

end Result

end
end Linnik2.Finch.Melia.Pyrus

end

/- PyrusCost -/
section
namespace Linnik2.Finch.Melia.Pyrus
open Ore
open Finset hiding val
open Azalea.Daphne (Cell Pay val val_add Packed encode vec cross Bag value
  value_nil value_cons value_append value_chain value_regroup fee Plan rate)
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {x y n m a b k : ℕ}

abbrev Price := Tag → ℝ
def level (F : Price) (u : Tag) := if u.hush then 0 else F (u.roll 4)
def yieldF (F : Price) (u : Tag) := level F (strip u)
def floatZ (F : Price) (u : Tag) := if u.z = 0 then 0 else if edge u then 0 else F u
def fixedF (F : Price) (u : Tag) := if u.z = 0 then yieldF F u else 0
def baseM (F : Price) (u : Tag) := if edge u then 0 else F (rotate u)
def baseF (F : Price) (u : Tag) := if edge u then yieldF F u else 0
def extra (F : Price) (u : Tag) := if u.z = 0 then 0 else if edge u then F (rotate u) else 0
def turnB (F : Price) (u : Tag) := F (rotate u) + extra F u
def turnC (F : Price) (u : Tag) := -F (rotate u) + extra F u

def price : Aim → Side → Price → Price
  | .z,.m,_ => fun _ => 0
  | .z,.b,F => floatZ F
  | .z,.c,F => floatZ F
  | .m,.m,F => baseM F
  | .m,.b,F => turnB (baseM F)
  | .m,.c,F => turnC (baseM F)
  | .f,.m,F => baseF F
  | .f,.b,F => fun u => fixedF F u + turnB (baseF F) u
  | .f,.c,F => fun u => fixedF F u + turnC (baseF F) u

lemma cash_zero (l : Poly) : cash (fun _ => 0) l = 0 := by simp [cash]
lemma cash_plus (F G : Price) (l : Poly) :
    cash (fun u => F u + G u) l = cash F l + cash G l := by
  induction l with
  | nil => simp [cash_nil]
  | cons u l ih => rw [cash_cons,cash_cons,cash_cons,ih,mul_add,add_add_add_comm]

lemma cash_turn (F : Price) (l : Poly) : cash F (swing l) = cash (fun u => F (rotate u)) l := by
  simp [swing,cash,Function.comp_def]

lemma cash_flip (F : Price) (l : Poly) : cash F (reverse l) = cash (fun u => -F u) l := by
  simp [reverse,cash,Function.comp_def]

lemma cash_guard (F : Price) (R : Tag → Prop) [DecidablePred R] (l : Poly) :
    cash F (l.filter fun t => R t.1) = cash (fun u => if R u then F u else 0) l := by
  induction l with
  | nil => simp [cash_nil]
  | cons u l ih => by_cases h : R u.1 <;> simp [h,cash_cons,ih]

lemma cash_rim (F : Price) (l : Poly) :
    cash F (rim l) = cash (fun u => if edge u then F u else 0) l := cash_guard F edge l
lemma cash_drift (F : Price) (l : Poly) :
    cash F (drift l) = cash (fun u => if u.z = 0 then 0 else F u) l := by
  simpa [drift,ite_not] using cash_guard F (fun u => u.z ≠ 0) l
lemma cash_still (F : Price) (l : Poly) :
    cash F (still l) = cash (fun u => if u.z = 0 then F u else 0) l :=
  cash_guard F (fun u => u.z = 0) l
lemma cash_core (F : Price) (l : Poly) :
    cash F (core l) = cash (fun u => if edge u then 0 else F u) l := by
  simpa [core,ite_not] using cash_guard F (fun u => ¬edge u) l

lemma cash_fix {F : Price} (hF : ∀ v, F v.neg = F v) (l : Poly) :
    cash F (l.map fixed) = cash (level F) l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.map_cons,cash_cons,ih,cash_cons,level,fixed]
    split
    · simp
    simp only [Tag.canon,Tag.face]
    split <;> simp only [hF]

lemma cash_deck (F : Price) (l : Poly) : cash (level F) (deck l) = cash (yieldF F) l := by
  simp [yieldF,deck,cash,Function.comp_def]

lemma cash_packet (F : Price) (d : Chalk) :
    cash F d.packet = cash F (tiles d.m) + cash (turnB F) (tiles d.b) +
      cash (turnC F) (tiles d.c) := by
  unfold turnB turnC extra
  simp only [Chalk.packet,Chalk.W,cash_append,cash_turn,cash_flip,cash_rim,cash_drift,cash_plus]
  ring

def destination (d : Chalk) (k l : ℕ) : Aim → Poly
  | .z => d.Z
  | .m => swing (core d.packet)
  | .f => (target k l ++ deck d.Y).map fixed

def initial (k l : ℕ) : Aim → Poly
  | .f => (target k l).map fixed
  | .m => []
  | .z => []

lemma cash_goal {F : Price} (hF : ∀ v, F v.neg = F v) (d : Chalk) (k l : ℕ) (r : Aim) :
    cash F (destination d k l r) = cash F (initial k l r) + (cash (price r .m F) (tiles d.m) +
      cash (price r .b F) (tiles d.b) + cash (price r .c F) (tiles d.c)) := by
  cases r with
  | z => simp only [destination,initial,cash_nil,price,cash_zero,zero_add,
      Chalk.Z,Chalk.W,cash_core,cash_drift,cash_append];rfl
  | m =>
    rw [destination,initial,cash_nil,zero_add,cash_turn,cash_core,cash_packet]
    rfl
  | f =>
    rw [destination,List.map_append,cash_append,cash_fix hF (deck _),cash_deck,Chalk.Y,
      cash_append,cash_rim,cash_packet,Chalk.W,cash_still,cash_append]
    simp only [initial,price,fixedF,cash_plus]
    unfold baseF
    ring

end
end Linnik2.Finch.Melia.Pyrus

end

/- PyrusFrame -/
section
namespace Linnik2.Finch.Melia.Pyrus
open Ore
open Finset hiding val
open Azalea.Daphne (Cell Pay val val_add Packed encode vec cross Bag value
  value_nil value_cons value_append value_chain value_regroup fee Plan rate)
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {x y n m a b k : ℕ}

lemma color_eq (x y : Tag) : tint (pairTag y x) = Nat.add (tint x) (tint y) := by
  simp only [tint,ink,pairTag,slot,Tag.minus,Amp.add]
  change (x.b.a+y.b.a+3*(x.b.b+y.b.b+3*(x.b.c+y.b.c)))+
      27*(x.d.a+y.d.a+3*(x.d.b+y.d.b+3*(x.d.c+y.d.c))) =
    (x.b.a+3*(x.b.b+3*x.b.c)+27*(x.d.a+3*(x.d.b+3*x.d.c)))+
      (y.b.a+3*(y.b.b+3*y.b.c)+27*(y.d.a+3*(y.d.b+3*y.d.c)))
  omega

lemma addr_eq {u : Tag} (h : fits u) : (addr u:ℤ) = key u + 36028797018963968 := by
  rw [addr,Int.toNat_of_nonneg]
  simp only [key,bits,fits,small,short,abs_le] at *
  omega

lemma gap_eq {u v : Tag} (hu : fits u) (hv : fits v) :
    gap (addr u) (addr v) = (key u - key v).natAbs := by
  have ha := addr_eq hu
  have hb := addr_eq hv
  change addr u - addr v + (addr v - addr u) = _
  omega

lemma close_slot {u : Tag} {e : ℤ} (h : close u) (he : |e| ≤ 30) : fits (slot u e) := by
  simp only [close,slot,fits,small,short,abs_le] at *
  omega

lemma close_skew {u : Tag} {e : ℤ} (h : close u) (he : |e| ≤ 30) : fits (skew u e) := by
  simp only [close,skew,slot,fits,small,short,abs_le] at *
  omega

lemma straight_eq (n a b : ℕ) (s t : Seed) :
    straight (frame n a s) (frame n b t) = serial (pairTag (stamp b t) (stamp a s)) := by
  have h := stamp_close a s
  have h₁ : |(stamp a s).y - (stamp a s).z| ≤ 30 := by
    simp only [close,abs_le] at h
    rw [abs_le];omega
  simp only [straight,frame,strip]
  rw [gap_eq (close_slot h h₁) (close_slot (stamp_close b t) (by norm_num))]
  rw [combo,serial,color_eq]
  congr 3
  simp only [key,bits,pairTag,slot,Tag.minus,Chord.minus]
  ring

lemma twist_eq (n a b : ℕ) (s t : Seed) :
    twist (frame n a s) (frame n b t) =
      serial (rotate (pairTag (stamp b t) (stamp a s))) := by
  have h := stamp_close a s
  have i := stamp_close b t
  simp only [twist,frame]
  rw [gap_eq (close_skew h (h.1.trans (by decide))) (close_skew i (i.2.1.trans (by decide)))]
  rw [combo,serial,show ∀ u, tint (rotate u) = tint u from fun _ => rfl,color_eq]
  congr 3
  simp only [key,bits,skew,pairTag,rotate,slot,Tag.minus,Chord.minus]
  ring

lemma same_eq (n a b : ℕ) (s t : Seed) :
    same (frame n a s) (frame n b t) = true ↔ (pairTag (stamp b t) (stamp a s)).z = 0 := by
  simp only [same,frame,Nat.beq_eq,pairTag,stamp,slot,Tag.minus,arg]
  omega

lemma outer_eq (n a b : ℕ) (s t : Seed) :
    outer (frame n a s) (frame n b t) = true ↔ edge (pairTag (stamp b t) (stamp a s)) := by
  simp only [outer,frame,Bool.or_eq_true,Nat.beq_eq,edge,pairTag,stamp,slot,Tag.minus,arg]
  omega

lemma inner_eq (n a b : ℕ) (s t : Seed) :
    inner (frame n a s) (frame n b t) = true ↔ edge (rotate (pairTag (stamp b t) (stamp a s))) := by
  simp only [inner,frame,Bool.or_eq_true,Nat.beq_eq,edge,rotate,pairTag,stamp,slot,Tag.minus,arg]
  omega

lemma rotate_rotate (u : Tag) : rotate (rotate u) = u := by
  simp [rotate,slot]

end
end Linnik2.Finch.Melia.Pyrus

end

/- PyrusCoin -/
section
namespace Linnik2.Finch.Melia.Pyrus
open Ore
open Finset hiding val
open Azalea.Daphne (Cell Pay val val_add Packed encode vec cross Bag value
  value_nil value_cons value_append value_chain value_regroup fee Plan rate)
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {x y n m a b k : ℕ}

variable {F : Price}
def worth (F : Price) := value (F ∘ symmetric)

lemma worth_nil (F : Price) : worth F [] = 0 := rfl
lemma worth_add (F : Price) (l r : Bag) :
    worth F (l++r) = worth F l + worth F r := value_append _ _ _
lemma worth_one (hF : ∀ v, F v.neg = F v) {u : Tag} (hu : fits u) (v : Pay) :
    worth F [(serial u,v)] = (val v:ℝ) * F u := by
  rw [worth,value_cons,value_nil,add_zero,Function.comp_apply,symmetric_key hF hu]

lemma worth_stash (hF : ∀ v, F v.neg = F v) {u : Tag} (hu : light u) (v : Pay) :
    worth F (stash u v) = (val v:ℝ) * level F u := by
  rw [stash,level]
  split
  · rw [worth_nil,mul_zero]
  exact worth_one hF (light_roll 4 hu).1 v

lemma worth_put (hF : ∀ v, F v.neg = F v) {w : Tag} (h : fits w) (v : Pay) :
    worth F (put w v) = (val v:ℝ)*yieldF F w := worth_stash hF (light_strip h) v

lemma worth_tail (hF : ∀ v, F v.neg = F v) (n l : ℕ) (r : Aim) :
    worth F (tailFee n l r) = cash F (initial n l r) := by
  cases r with
  | z => rfl
  | m => rfl
  | f =>
    have hh : light Tag.py ∧ light Tag.py1 ∧ light Tag.py2 ∧ light Tag.qz ∧
        light Tag.qz1 ∧ light Tag.qz2 ∧
        light yMid ∧ light yNext ∧ light yTimes ∧ light zMid ∧ light zNext ∧ light zTimes := by
      norm_num [yMid,yNext,yTimes,zMid,zNext,zTimes,light,fits,short,small,Chord.nil,Amp.nil,Tag.py1,Tag.qz1,
        Tag.py2,Tag.qz2,Tag.neutral,Tag.py,Tag.qz]
    obtain ⟨hpy,hpy1,hpy2,hqz,hqz1,hqz2,hyMid,hyNext,hyTimes,hzMid,hzNext,hzTimes⟩ := hh
    simp only [tailFee,worth_add,worth_stash hF hpy,worth_stash hF hpy1,worth_stash hF hpy2,worth_stash hF hqz,worth_stash hF hqz1,worth_stash hF hqz2,initial,cash_fix hF,
      worth_stash hF hyMid,worth_stash hF hyNext,worth_stash hF hyTimes,worth_stash hF hzMid,worth_stash hF hzNext,worth_stash hF hzTimes,
      target,cash_cons,cash_nil,add_zero,val]
    push_cast
    ring

lemma val_flip (v : Pay) : val (flip v) = -val v := by simp [val,flip]

def boost (rev bump : Bool) (t : ℝ) :=
  (bif rev then -t else t) + (bif bump then t else 0)

lemma worth_factor {f : Pay → Bag} {t : ℝ} (h : ∀ v, worth F (f v) = (val v:ℝ)*t)
    (rev bump : Bool) (v : Pay) : worth F (factor rev bump v f) =
    (val v:ℝ)*boost rev bump t := by
  cases rev <;> cases bump <;> simp [factor,h,worth_nil,boost,val_add,val_flip]
  ring

end
end Linnik2.Finch.Melia.Pyrus

end

/- PyrusWorth -/
section
namespace Linnik2.Finch.Melia.Pyrus
open Ore
open Finset hiding val
open Azalea.Daphne (Cell Pay val val_add Packed encode vec cross Bag value
  value_nil value_cons value_append value_chain value_regroup fee Plan rate)
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {x y n m a b k : ℕ}

variable {F : Price}

lemma boost_false (F : Price) (n a b : ℕ) (s t : Seed) :
    boost false (extraBit (frame n a s) (frame n b t))
      (F (rotate (pairTag (stamp b t) (stamp a s)))) =
      turnB F (pairTag (stamp b t) (stamp a s)) := by
  simp only [turnB,extra,← same_eq n a b s t,← outer_eq n a b s t,boost,extraBit]
  cases same (frame n a s) (frame n b t) <;>
    cases outer (frame n a s) (frame n b t) <;> simp

lemma boost_true (F : Price) (n a b : ℕ) (s t : Seed) :
    boost true (extraBit (frame n a s) (frame n b t))
      (F (rotate (pairTag (stamp b t) (stamp a s)))) =
      turnC F (pairTag (stamp b t) (stamp a s)) := by
  simp only [turnC,extra,← same_eq n a b s t,← outer_eq n a b s t,boost,extraBit]
  cases same (frame n a s) (frame n b t) <;>
    cases outer (frame n a s) (frame n b t) <;> simp

lemma piece_eq (hF : ∀ v, F v.neg = F v) (n a b : ℕ) (s t : Seed) (v : Pay) (r : Aim) (d : Side) :
    worth F (piece (frame n a s) (frame n b t) v r d) =
      (val v:ℝ) * price r d F (pairTag (stamp b t) (stamp a s)) := by
  have hp := fits_pair (stamp_close a s) (stamp_close b t)
  have hq := fits_rot (stamp_close a s) (stamp_close b t)
  have hz : worth F (lost (frame n a s) (frame n b t) v) =
      (val v:ℝ) * floatZ F (pairTag (stamp b t) (stamp a s)) := by
    simp only [lost,Bool.cond_eq_ite,Bool.or_eq_true,same_eq,outer_eq,straight_eq,floatZ]
    by_cases hx : (pairTag (stamp b t) (stamp a s)).z = 0
    · simp [hx,worth_nil]
    by_cases hy : edge (pairTag (stamp b t) (stamp a s))
    · simp [hx,hy,worth_nil]
    simpa only [hx,hy,false_or,↓reduceIte] using worth_one hF hp v
  have hm (w : Pay) : worth F (rowM (frame n a s) (frame n b t) w) =
      (val w:ℝ) * baseM F (rotate (pairTag (stamp b t) (stamp a s))) := by
    simp only [rowM,Bool.cond_eq_ite,inner_eq,straight_eq,baseM,rotate_rotate]
    split
    · rw [worth_nil,mul_zero]
    exact worth_one hF hp w
  have hf (w : Pay) : worth F (rowF (frame n a s) (frame n b t) w) =
      (val w:ℝ) * baseF F (rotate (pairTag (stamp b t) (stamp a s))) := by
    simp only [rowF,Bool.cond_eq_ite,inner_eq,baseF]
    split
    · exact worth_put hF hq w
    rw [worth_nil,mul_zero]
  have ht : worth F (bif same (frame n a s) (frame n b t) then
      put (pairTag (frame n b t).u (frame n a s).u) v else []) =
      (val v:ℝ) * fixedF F (pairTag (stamp b t) (stamp a s)) := by
    simp only [Bool.cond_eq_ite,same_eq,fixedF]
    split
    · exact worth_put hF hp v
    rw [worth_nil,mul_zero]
  cases r <;> cases d
  · rw [piece,price,worth_nil,mul_zero]
  · exact hz
  · exact hz
  · simp only [piece,price,mainM,Bool.cond_eq_ite,outer_eq,twist_eq,baseM]
    split
    · rw [worth_nil,mul_zero]
    exact worth_one hF hq v
  · rw [piece,price,worth_factor hm,boost_false]
  · rw [piece,price,worth_factor hm,boost_true]
  · simp only [piece,price,mainF,Bool.cond_eq_ite,outer_eq,baseF]
    split
    · exact worth_put hF hp v
    rw [worth_nil,mul_zero]
  · rw [piece,price,lineF,worth_add,ht,worth_factor hf,boost_false,mul_add]
  · rw [piece,price,lineF,worth_add,ht,worth_factor hf,boost_true,mul_add]

lemma dot_eq (x y : Coeff) : Ash.dot x y = dot x y := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons u x ih => cases y <;> simp [Ash.dot,dot,ih]

lemma worth_coin (hF : ∀ v, F v.neg = F v) (hn : n < 256)
    (a b : ℕ) (s t : Seed) (r : Aim) (d : Side) :
    worth F (coin r d n (frame n a s) (frame n b t)) =
      (dot (vec n s.data) (vec n t.data):ℝ) * price r d F (pairTag (stamp b t) (stamp a s)) := by
  rw [coin,piece_eq hF,show (frame n a s).v = encode n s.data from rfl,
    show (frame n b t).v = encode n t.data from rfl,Azalea.Daphne.cross_eq hn,dot_eq]

end
end Linnik2.Finch.Melia.Pyrus

end

/- PyrusRun -/
section
namespace Linnik2.Finch.Melia.Pyrus
open Ore
open Finset hiding val
open Azalea.Daphne (Cell Pay val val_add Packed encode vec cross Bag value
  value_nil value_cons value_append value_chain value_regroup fee Plan rate)
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {x y n m a b k : ℕ}

lemma worth_fork (F : Price) (r : Aim) (d : Side) (n : ℕ) (u : Frame) (t : List Frame) (l : Bag) :
    worth F (fork r d n u t l).flatten = worth F l + worth F (t.flatMap (coin r d n u)) := by
  induction t generalizing l with
  | nil => simp [fork,worth_nil]
  | cons v t ih =>
    rw [fork,Bool.cond_eq_ite]
    split
    · rw [ih,worth_add,List.flatMap_cons,worth_add]
      ring
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil,worth_add]

lemma worth_runs (F : Price) (r : Aim) (d : Side) (n : ℕ) (u : Frame) (t : List Frame) :
    worth F (runs r d n u t).flatten = worth F (t.flatMap (coin r d n u)) := by
  cases r with
  | f =>
    have h (l : Bag) : (l.map fun a => [a]).flatten = l := by induction l <;> simp_all
    rw [runs,h]
  | z => simp [runs,worth_fork,worth_nil]
  | m => simp [runs,worth_fork,worth_nil]

def Stripe.plain (n : ℕ) (l : Stripe) : Panel :=
  l.data.map fun t => (stamp l.z t,vec n t.data)

def pairRow (u : Tag × Coeff) (l : Panel) : Poly :=
  l.map fun v => (pairTag v.1 u.1,dot u.2 v.2)
def span (A B : Panel) : Poly := A.flatMap fun u => pairRow u B

lemma worth_line {F : Price} (hF : ∀ v, F v.neg = F v) (hn : n < 256)
    (r : Aim) (d : Side) (a b : ℕ) (s : Seed) (l : List Seed) :
    worth F (runs r d n (frame n a s) (Stripe.fr n ⟨b,l⟩)).flatten =
      cash (price r d F) (pairRow (stamp a s,vec n s.data) (Stripe.plain n ⟨b,l⟩)) := by
  rw [worth_runs]
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp only [Stripe.fr,List.map_cons,List.flatMap_cons,worth_add,worth_coin hF hn,
      pairRow,Stripe.plain,cash_cons] at *
    rw [ih]

lemma worth_area {F : Price} (hF : ∀ v, F v.neg = F v) (hn : n < 256)
    (r : Aim) (d : Side) (l h : Stripe) :
    worth F (area r d n l h).flatten = cash (price r d F) (span (l.plain n) (h.plain n)) := by
  obtain ⟨a,l⟩ := l
  obtain ⟨b,h⟩ := h
  induction l with
  | nil => rfl
  | cons t l ih =>
    have hh := worth_line hF hn r d a b t h
    simp only [area,span,Stripe.fr,Stripe.plain,List.map_cons,List.flatMap_cons,List.flatten_append,
      worth_add,cash_append] at *
    rw [hh,ih]

end
end Linnik2.Finch.Melia.Pyrus

end

/- PyrusBatch -/
section
namespace Linnik2.Finch.Melia.Pyrus
open Ore
open Finset hiding val
open Azalea.Daphne (Cell Pay val val_add Packed encode vec cross Bag value
  value_nil value_cons value_append value_chain value_regroup fee Plan rate)
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {x y n m a b k : ℕ}

def plan (n : ℕ) (L : List Job) := ((List.range n).map fun i => batch i L) ++ [rest n L]

def income (F : Price) (L : List Job) := worth F (L.flatMap Prod.snd).flatten

lemma income_cons (F : Price) (j : Job) (L : List Job) :
    income F (j::L) = worth F j.2.flatten + income F L := by
  rw [income,income,List.flatMap_cons,List.flatten_append,worth_add]

lemma income_add (F : Price) (L R : List Job) :
    income F (L++R) = income F L + income F R := by
  simp only [income,List.flatMap_append,List.flatten_append,worth_add]

lemma rest_zero (L : List Job) : rest 0 L = L.flatMap Prod.snd := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    have h : Nat.ble 0 j.1 = true := Nat.ble_eq.mpr (Nat.zero_le _)
    simp only [rest,portion,List.flatMap_cons,h,Bool.cond_true] at *
    rw [ih]

lemma rest_step (F : Price) (n : ℕ) (L : List Job) :
    worth F (rest n L).flatten = worth F (batch n L).flatten + worth F (rest (n+1) L).flatten := by
  induction L with
  | nil => simp [batch,portion,rest,worth_nil]
  | cons j L ih =>
    simp only [rest,batch,portion,List.flatMap_cons,List.flatten_append,worth_add,
      Bool.cond_eq_ite,Nat.ble_eq,Nat.beq_eq] at *
    rcases lt_trichotomy n j.1 with h|h|h
    · rw [ite_eq_left h.le,ite_eq_right h.ne,ite_eq_left (Nat.succ_le_of_lt h),ih]
      simp only [List.flatten_nil,worth_nil,zero_add]
      ring
    · rw [ite_eq_left h.le,ite_eq_left h,ite_eq_right (by omega : ¬n+1 ≤ j.1),ih]
      simp only [List.flatten_nil,worth_nil,zero_add,add_assoc]
    rw [ite_eq_right (not_le_of_gt h),ite_eq_right h.ne',ite_eq_right (by omega : ¬n+1 ≤ j.1),ih]
    simp only [List.flatten_nil,worth_nil,zero_add]

lemma cash_plan (F : Price) (n : ℕ) (L : List Job) :
    cash F (recover symmetric (plan n L)) = income F L := by
  rw [cash_recover]
  change worth F (plan n L).flatten.flatten = _
  induction n with
  | zero => simp [plan,rest_zero,income]
  | succ n ih =>
    rw [←ih]
    simp only [plan,List.range_succ,List.map_append,List.map_cons,List.map_nil,
      List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,worth_add]
    rw [rest_step F n,add_assoc]

end
end Linnik2.Finch.Melia.Pyrus

end

/- PyrusBlock -/
section
namespace Linnik2.Finch.Melia.Pyrus
open Ore
open Finset hiding val
open Azalea.Daphne (Cell Pay val val_add Packed encode vec cross Bag value
  value_nil value_cons value_append value_chain value_regroup fee Plan rate)
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {x y n m a b k : ℕ}

def panelOf (n : ℕ) (l : List Stripe) := l.flatMap (Stripe.plain n)
def Block.eval (l : Block) := panelOf l.dim l.data

def Book.chalk (D : Book) : Chalk := ⟨D.m.map Block.eval,D.b.map Block.eval,D.c.map Block.eval⟩

lemma cash_span_add (F : Price) (A B C : Panel) :
    cash F (span A (B++C)) = cash F (span A B) + cash F (span A C) := by
  induction A with
  | nil => simp [span,cash_nil]
  | cons u A ih =>
    simp only [span,List.flatMap_cons,pairRow,List.map_append,cash_append] at *
    rw [ih]
    ring

lemma income_sections {F : Price} (hF : ∀ v, F v.neg = F v) (hn : n < 256)
    (s : Classify) (r : Aim) (d : Side) (l : Stripe) (H : List Stripe) :
    income F (sections s r d n l H) = cash (price r d F) (span (l.plain n) (panelOf n H)) := by
  induction H with
  | nil =>
    have he (A : Panel) : span A [] = [] := by simp [span,pairRow]
    rw [show panelOf n [] = [] from rfl,he]
    rfl
  | cons h H ih =>
    rw [show sections s r d n l (h::H) =
      (s (classifyGap r l h),area r d n l h)::sections s r d n l H from rfl,
      income_cons,ih,worth_area hF hn,show panelOf n (h::H) = h.plain n ++ panelOf n H from rfl,
      cash_span_add]

lemma income_groups {F : Price} (hF : ∀ v, F v.neg = F v) (hn : n < 256)
    (s : Classify) (r : Aim) (d : Side) (L H : List Stripe) :
    income F (groups s r d n L H) = cash (price r d F) (span (panelOf n L) (panelOf n H)) := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    rw [show groups s r d n (l::L) H = sections s r d n l H ++ groups s r d n L H from rfl,
      income_add,income_sections hF hn,ih,show panelOf n (l::L) = l.plain n ++ panelOf n L from rfl]
    simp only [span,List.flatMap_append,cash_append]

lemma income_blocks {F : Price} (hF : ∀ v, F v.neg = F v)
    (s : Classify) (r : Aim) (d : Side) (L : List Block) :
    income F (blocks s r d L) = cash (price r d F) (tiles (L.map Block.eval)) := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    have hn : l.dim < 256 := Nat.mod_lt _ (by decide)
    rw [show blocks s r d (l::L) = groups s r d l.dim l.data l.data ++ blocks s r d L from rfl,
      income_add,income_groups hF hn,ih,List.map_cons]
    simp only [tiles,List.flatMap_cons,cash_append,span,sheet,pairRow,Block.eval]

lemma same_jobs (D : Book) (k l : ℕ) (s : Classify) (r : Aim) (n : ℕ) :
    Same (recover symmetric (plan n (jobs D k l s r))) (destination D.chalk k l r) := by
  intro F hF
  rw [cash_plan,jobs,income_cons,income_cons,income_add,income_add,income_blocks hF,
    income_blocks hF,income_blocks hF,cash_goal hF]
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,Book.chalk]
  rw [←add_assoc,←worth_add,List.take_append_drop,worth_tail hF]

end
end Linnik2.Finch.Melia.Pyrus

end

/- PyrusFinal -/
section
namespace Linnik2.Finch.Melia.Pyrus
open Ore
open Finset hiding val
open Azalea.Daphne (Cell Pay val val_add Packed encode vec cross Bag value
  value_nil value_cons value_append value_chain value_regroup fee Plan rate)
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {x y n m a b k : ℕ}

def sheets (D : Book) (k l : ℕ) (r : Aim) (s : Slots) :=
  plan s.count (jobs D k l s.get r)

def ticket (D : Book) (k l : ℕ) (s t u : Slots) : Result D.chalk k l where
  z := recover symmetric (sheets D k l .z s)
  m := recover symmetric (sheets D k l .m t)
  f := recover symmetric (sheets D k l .f u)
  hz := same_jobs D k l s.get .z s.count
  hm := same_jobs D k l t.get .m t.count
  hf := same_jobs D k l u.get .f u.count

def due (D : Book) (k l : ℕ) (r : Aim) (s : Slots) := rate (sheets D k l r s)

def invoice (D : Book) (k l : ℕ) (s t u : Slots) := due D k l .z s + due D k l .m t + due D k l .f u

lemma due_sum (D : Book) (k l : ℕ) (r : Aim) (s : Slots) :
    due D k l r s = ((List.range s.count).map (dueAt D k l r s)).sum + dueLast D k l r s := by
  unfold dueAt
  simp [due,sheets,rate,plan,List.map_map,dueLast,Function.comp_def]

lemma invoice_eq (D : Book) (k l : ℕ) (s t u : Slots) :
    (ticket D k l s t u).bill = invoice D k l s t u := by
  rw [Result.bill,Result.price,ticket,invoice,Nat.cast_add,Nat.cast_add]
  simp only [size_recover,due]

open Dahlia (Pattern)

theorem settle (D : Book) {k l : ℕ} (s t u : Slots) {r : ℝ}
    (hc : 1/12 = (edgeUnit:ℝ)/(k+2*(l:ℝ))) (h : 5/9 = (k:ℝ)/(k+2*l)) (hk : 0 < k)
    (hb : (invoice D k l s t u : ℝ) < (k+2*(l:ℝ))*r-2*l) :
    motion.Permit r := by
  apply (ticket D k l s t u).book
  · push_cast;exact hc
  · push_cast;exact h
  · push_cast;positivity
  · push_cast;positivity
  rw [invoice_eq]
  push_cast
  exact hb

def zBins : Slots := ⟨fun i => Nat.sub i 1,4⟩

end
end Linnik2.Finch.Melia.Pyrus

end

/- PyrusCaps -/
section
namespace Linnik2.Finch.Melia.Pyrus
open Ore
open Finset hiding val
open Azalea.Daphne (Cell Pay val val_add Packed encode vec cross Bag value
  value_nil value_cons value_append value_chain value_regroup fee Plan rate)
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {x y n m a b k : ℕ}

lemma z_cost (D : Book) (k l : ℕ) : due D k l .z zBins =
    dueAt D k l .z zBins 0 + (dueAt D k l .z zBins 1 + (dueAt D k l .z zBins 2 + (dueAt D k l .z zBins 3 + dueLast D k l .z zBins))) := by
  rw [due_sum,show List.range zBins.count = [0,1,2,3] by decide]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc]

lemma m_cost (D : Book) (k l : ℕ) : due D k l .m mBins =
    dueAt D k l .m mBins 0 + (dueAt D k l .m mBins 1 + (dueAt D k l .m mBins 2 + (dueAt D k l .m mBins 3 + (dueAt D k l .m mBins 4 + dueLast D k l .m mBins)))) := by
  rw [due_sum,show List.range mBins.count = [0,1,2,3,4] by decide]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc]

lemma f_cost (D : Book) (k l : ℕ) : due D k l .f fBins =
    dueAt D k l .f fBins 0 + (dueAt D k l .f fBins 1 + (dueAt D k l .f fBins 2 + dueLast D k l .f fBins)) := by
  rw [due_sum,show List.range fBins.count = [0,1,2] by decide]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc]

end
end Linnik2.Finch.Melia.Pyrus

end

/- CanopyTeam -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Spectral Chicory Fennel
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {r s t q a b c d δ ε η u v w l h μ ν : ℝ}
variable {N : ℕ} [NeZero N]
open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open ScreenOp hiding act
open Cardoon (Sym act act_sub scaled small)
variable {D i j k d₀ b₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {p q' : ℕ → ZMod N → ℝ}

open Yarrow (Level Review Family Near Budget Report)

open Lilac
variable {L K : Lane} {p₁ p₂ q₁ q₂ : ℕ → ZMod N → ℝ}

open Landing Wheel.Mixed GridCS
open Sieve.Shell (exponent)
open Yarrow
variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {R : ℝ}
open Pine (wave wave_unit pair_mix)
variable (ρ : Pine.Law)
variable {M : I → Lane} {A B : I → ℝ} {r' t' : ℝ}

/-- Finite high and low rules. Each clause is a conjunction of cuts.
Every high clause shares a test with every low clause. -/
structure Gates (I : Type) where
  high : Finset (Finset I)
  low : Finset (Finset I)
  meet : ∀ S ∈ high, ∀ T ∈ low, ∃ j, j ∈ S ∧ j ∈ T

def opens (W : Finset (Finset I)) (a X : I → ℝ) :=
  ∃ S ∈ W, ∀ j ∈ S, a j ≤ X j

def upwards (W : Finset (Finset I)) :=
  univ.filter fun T : Finset I => ∃ S ∈ W, S ⊆ T

lemma into {p a X : I → ℝ} {W : Finset (Finset I)}
    (h : ∀ j, p j ∈ Set.Icc (0:ℝ) 1) (hμ : 0 ≤ μ)
    (hp : ∀ j, a j ≤ X j → 1-p j ≤ μ)
    (hr : opens W a X) :
    1-chanceOf p (upwards W) ≤ (Fintype.card I:ℝ)*μ := by
  obtain ⟨S,hs,he⟩ := hr
  exact nearly (S:=S) h hμ (fun _ hT => mem_filter.mpr ⟨mem_univ _,S,hs,hT⟩)
    (fun j hj => hp _ (he _ hj))

variable (P₁ : FilterPair L r t μ) (U : Team M A B μ)

lemma shared (h : Gates I) (x : ↥(upwards h.high)) (y : ↥(upwards h.low)) :
    ∃ j, j ∈ x.val ∧ j ∈ y.val := by
  obtain ⟨S,hs,he⟩ := (mem_filter.mp x.property).2
  obtain ⟨T,ht,hf⟩ := (mem_filter.mp y.property).2
  obtain ⟨j,hu,hv⟩ := h.meet S hs T ht
  exact ⟨j,he hu,hf hv⟩

def seat (h : Gates I) (x : ↥(upwards h.high)) (y : ↥(upwards h.low)) :=
  (shared h x y).choose

def layout (h : Gates I) : Booth L (fun x y => M (seat h x y)) :=
  (Gannet.split (H₀:=upwards h.high) (H₁:=upwards h.low) (j:=seat h)
    (fun x y => (shared h x y).choose_spec)
    P₁.soft P₁.smooth P₁.dim P₁.faint U.strong U.weak U.cross).work

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyAward -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Spectral Chicory Fennel
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {r s t q a b c d δ ε η u v w l h μ ν : ℝ}
variable {N : ℕ} [NeZero N]
open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open ScreenOp hiding act
open Cardoon (Sym act act_sub scaled small)
variable {D i j k d₀ b₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {p q' : ℕ → ZMod N → ℝ}

open Yarrow (Level Review Family Near Budget Report)

open Lilac
variable {L K : Lane} {p₁ p₂ q₁ q₂ : ℕ → ZMod N → ℝ}

open Landing Wheel.Mixed GridCS
open Sieve.Shell (exponent)
open Yarrow
variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {R : ℝ}
open Pine (wave wave_unit pair_mix)
variable (ρ : Pine.Law)
variable {M : I → Lane} {A B : I → ℝ} {r' t' : ℝ}
variable  (P₁ : FilterPair L r t μ) (U : Team M A B μ)
variable [NeZero D]

def award (ρ : Pine.Law) (L : Lane) (M : I → Lane) (A B : I → ℝ)
    (r t : ℝ) (h : Gates I) (D : ℕ) (x : ZMod N) :=
  (1-wave ρ D N x)*(if r ≤ L.glow D x ∧ opens h.high A (fun j => (M j).glow D x)
    then (1:ℝ) else 0) +
  wave ρ D N x*(if t ≤ L.glow D x ∨ opens h.low B (fun j => (M j).glow D x)
    then (1:ℝ) else 0)

lemma top_earned (h : Gates I) (hμ : 0 ≤ μ)
    (he : ((Fintype.card I:ℝ)+1)*μ ≤ ε) (hi : lowFee i ≤ μ/2) (x : ZMod N) :
    (1-ε)*(if r ≤ L.glow D x ∧ opens h.high A (fun j => (M j).glow D x)
    then (1:ℝ) else 0) ≤
    2*(layout P₁ U h).top D N i x - ((layout P₁ U h).top D N i x)^2 := by
  let H := P₁.high
  let K := cut U.up (upwards h.high)
  change _ ≤ 2*(H D N i x * K D N i x) - (H D N i x * K D N i x)^2
  have hh := P₁.soft.unit D N i x
  have hk := (cut_soft U.strong (upwards h.high)).unit D N i x
  apply back_gate (prod_mem hh hk)
  rintro ⟨h₁,h₂⟩
  have hv : 1-K D N i x ≤ (Fintype.card I:ℝ)*μ := by
    unfold K
    rw [cut_at]
    exact into (fun j => (U.strong j).unit D N i x) hμ
      (fun j => U.front j D N i x hi) h₂
  have ha : 1-H D N i x ≤ μ := P₁.lit D N i x hi h₁
  have hb : 0 ≤ (1-H D N i x)*(1-K D N i x) :=
    mul_nonneg (sub_nonneg.mpr hh.2) (sub_nonneg.mpr hk.2)
  linarith only [ha,hb,hv,he]

end
end Linnik2.Finch.Gannet.Canopy

end
