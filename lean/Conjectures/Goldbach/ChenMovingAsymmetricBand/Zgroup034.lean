import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup033
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup019
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup031
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup030

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TwRich
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

open RoughModel

def insured (q X H T : ℕ) : Prop :=
  let z := smallCut (3*H) q
  penalty (3*X) (height X) z T H ≤
    rate (rankAlpha q)/40 * area T H z * Real.log (3*X:ℕ)

def unpaid (q X H : ℕ) := (Icc X (2*X)).filter fun T => T % 6=4 ∧ ¬insured q X H T

theorem regions {P : ℕ → Prop} (h : ∀ᶠ H : ℕ in atTop, P H) :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, region X H → P H := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (M^2)] with X hx H hr
  exact hM H ((Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (hx.trans (region_left hr)))

theorem region_cut {q : ℕ} (hq : suitable q) :
    Tendsto (fun H : ℕ => smallCut (3*H) q) atTop atTop := by
  have hh : Tendsto (fun H : ℕ => 3*H) atTop atTop :=
    tendsto_atTop.mpr fun M => (eventually_ge_atTop M).mono fun H h => show M≤3*H by omega
  exact tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (mul_pos (by norm_num) hq.1)).comp
    (tendsto_natCast_atTop_atTop.comp hh))

theorem insured_rich {q : ℕ} {c : ℝ} (hq : suitable q) (hc : c≤amplitude/400) :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, region X H → ∀ T∈Icc X (2*X), T % 6=4 →
      insured q X H T → rich c q H T := by
  let r := rankAlpha q
  let ρ := rate r / 40
  have hρ : 0<ρ := div_pos (rate_pos hq.1) (by norm_num)
  have hw := region_cut hq
  filter_upwards [levels,regions (hw.eventually_ge_atTop 2),
    regions (hw.eventually sharp_eventually),regions (short_square_density hρ),
    height_top.eventually slack_eventually] with X hl hz hs hsq hm H hr T ht hT he
  let z := smallCut (3*H) q
  let D := height X
  have hcut := cut_bounds hq hr hl.1 (hz H hr)
  have hp := parameters hcut.pos hl.1.size hl.2.1 hcut.cost
  have hm := hm z hp (hs H hr) hl.2.1
  have h₁ := after_switch hl hp hr ht hT (hs H hr) hm hcut.size
  have h₂ := sieve_main hq.1 hT hl.1 hcut
  have hlog := zero_lt_one.trans_le (log_bounds hl.1.big).1
  have hd := hr.2.1
  have hy := hsq H hr T z (3*X) ((base D).stop-1) hT hcut.size (by omega) hr.2.2 (shape hl hp).square
  have h₃ : 15 * ρ * area T H z ≤ (ChenMoving.candidates H T z).card +
      5*((H/((base D).stop-1)+(3*X).sqrt:ℕ):ℝ) := by
    apply le_of_mul_le_mul_right _ hlog
    unfold insured at he
    dsimp only at he
    unfold ρ r
    linarith only [h₁,h₂,he]
  have h₄ : 10 * ρ * area T H z ≤ ((ChenMoving.candidates H T z).card:ℝ) := by
    unfold area at h₃ ⊢
    linarith only [h₃,hy]
  apply le_trans _ h₄
  have h₅ := mul_nonneg (sq_nonneg r) (area_nonneg hT H z)
  change c*r^2 / 64 * (3*H:ℕ) * density (forbidden T) z ≤ _
  have ha := amplitude_pos
  have h₆ := mul_le_mul_of_nonneg_right hc h₅
  have h₇ := mul_nonneg ha.le h₅
  rw [Nat.cast_mul,Nat.cast_ofNat]
  unfold ρ rate
  unfold area at h₆ h₇ ⊢
  linarith only [h₆,h₇]
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TwReduction
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

def few (q : ℕ) (len : ℕ → ℕ) := ∃ d C : ℝ,0<d ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop,
  ((unpaid q X (len X)).card:ℝ) ≤ C*(X:ℝ)^(1-d)

def excess (q X H : ℕ) := ∑ T∈Icc X (2*X) with T % 6=4,
  max (penalty (3*X) (height X) (smallCut (3*H) q) T H) 0

def cancellation (q : ℕ) (len : ℕ → ℕ) := ∃ d C : ℝ,0<d ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop,
  excess q X (len X) ≤ C*(X:ℝ)^(1-d)*(len X:ℝ)

theorem few_of_cancellation {q : ℕ} {len : ℕ → ℕ} (hq : suitable q)
    (hreg : ∀ᶠ X : ℕ in atTop,region X (len X)) (h : cancellation q len) : few q len := by
  obtain ⟨d,C,hd,hC,h⟩ := h
  have hρ : 0<rate (rankAlpha q)/40 := div_pos (rate_pos hq.1) (by norm_num)
  refine ⟨d/2,C,half_pos hd,hC,?_⟩
  filter_upwards [h,hreg,levels,regions ((region_cut hq).eventually_ge_atTop 2),
    rel_floor (half_pos hd) hρ] with X hx hr hl hz hlow
  let H := len X
  let z := smallCut (3*H) q
  let f := fun T => max (penalty (3*X) (height X) z T H) 0
  have hw := (cut_bounds hq hr hl.1 (hz _ hr)).size
  have hp : (0:ℝ)<X := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hl.1.big)
  have hh : (0:ℝ)<H := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hr.1)
  have h₁ : ((unpaid q X H).card:ℝ) * ((X:ℝ)^(-(d/2)) * H) ≤ excess q X H := by
    rw [←nsmul_eq_mul,←sum_const]
    apply le_trans (b:=∑ T∈unpaid q X H,f T)
    · apply sum_le_sum
      intro T hT
      obtain ⟨_,hT,hn⟩ := mem_filter.mp hT
      apply le_trans _ (le_max_left ..)
      apply le_trans _ (le_of_not_ge hn)
      have he := mul_le_mul_of_nonneg_right (hlow T z hT (hw.trans (by have := hr.2.1;omega))) hh.le
      apply le_trans _ (le_mul_of_one_le_right (mul_nonneg hρ.le (area_nonneg hT H z)) (log_bounds hl.1.big).1)
      unfold area
      linarith only [he]
    · exact sum_le_sum_of_subset_of_nonneg (fun T ht =>
        mem_filter.mpr ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2.1⟩) (fun _ _ _ => le_max_right ..)
  apply le_of_mul_le_mul_right _ (show 0<(X:ℝ)^(-(d/2))*H by positivity)
  apply (h₁.trans hx).trans_eq
  rw [←mul_assoc,mul_assoc C _ ((X:ℝ)^(-(d/2))),←Real.rpow_add hp,show 1-d/2+ -(d/2) = 1-d by ring]

theorem supply_of_few {q : ℕ} {c : ℝ} (hq : suitable q) (hc : c≤amplitude/400)
    (h : few q scale) : supply c q := by
  obtain ⟨d,C,hd,hC,h⟩ := h
  refine ⟨d,C,hd,hC,?_⟩
  filter_upwards [h,insured_rich hq hc,scale_region,eventually_ge_atTop (32768:ℕ)] with X hx hh hr hX
  refine ⟨scale X,scale_allowed hX,le_trans ?_ hx⟩
  apply Nat.cast_le.mpr
  apply card_le_card
  intro T ht
  obtain ⟨ht,hT,hn⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨ht,hT,fun he => hn (hh _ hr T ht hT he)⟩

theorem criterion : ∀ᶠ q : ℕ in atTop, few q scale → ChenMoving.claim := by
  obtain ⟨c,hc,h⟩ := small_side
  let a := min c (amplitude/400)
  have ha : 0<a := lt_min hc (div_pos amplitude_pos (by norm_num))
  filter_upwards [h a ha (min_le_left _ _),eventually_suitable] with q hb hq hf
  exact of_supply hb (supply_of_few hq (min_le_right _ _) hf)

theorem signed_criterion : ∀ᶠ q : ℕ in atTop, cancellation q scale → ChenMoving.claim := by
  filter_upwards [criterion,eventually_suitable] with q h hq he
  exact h (few_of_cancellation hq scale_region he)
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalCRT
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun

theorem small_crt (R : (p : ℕ) → Finset (ZMod p)) (s : Finset ℕ)
    (hs : ∀ p ∈ s,p.Prime) (hu : ∀ p ∈ s,∀ a ∈ R p,IsUnit a) :
    ∃ V : Finset (ZMod (∏ p∈s,p)), (∀ a ∈ V, IsUnit a) ∧
      (∏ p∈s,mass R p) = (V.card:ℝ)/(∏ p∈s,p).totient ∧
      ∀ n : ℕ, (n:ZMod (∏ p∈s,p)) ∈ V ↔ ∀ p ∈ s,(n:ZMod p) ∈ R p := by
  let r := ∏ i : s,i.val
  have hr : r = ∏ p ∈ s, p := s.prod_attach id
  rw [←hr]
  have hp : Pairwise (fun i j : s => Nat.Coprime i.val j.val) :=
    fun i j h => (Nat.coprime_primes (hs _ i.property) (hs _ j.property)).mpr
      (fun e => h (Subtype.ext e))
  let e := ZMod.prodEquivPi (fun i : s => i.val) hp
  let b := Fintype.piFinset fun i : s => R i.val
  refine ⟨b.map e.symm.toEquiv.toEmbedding,?_,?_,?_⟩
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
    exact IsUnit.map e.symm (Pi.isUnit_iff.mpr fun i => hu _ i.property _ (Fintype.mem_piFinset.mp hv i))
  · have et : (∏ i : s,(R i.val).card) = ∏ p∈s,(R p).card := s.prod_attach (fun p => (R p).card)
    rw [card_map,Fintype.card_piFinset,et,
      hr,AP.totient_primes s hs,Nat.cast_prod,Nat.cast_prod,←prod_div_distrib]
    rfl
  · intro n
    have he : (n:ZMod r) ∈ b.map e.symm.toEquiv.toEmbedding ↔ e (n:ZMod r)∈b := by
      constructor
      · intro h
        obtain ⟨x,hx,he'⟩ := mem_map.mp h
        change e.symm x=(n:ZMod r) at he'
        rwa [←he',e.apply_symm_apply]
      · exact fun h => mem_map.mpr ⟨_,h,e.symm_apply_apply _⟩
    rw [he,map_natCast,Fintype.mem_piFinset]
    change (∀ i : s,(n:ZMod i.val) ∈ R i.val) ↔ _
    rw [Subtype.forall]
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalTrial
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun

structure Trial where
  f : ℕ → ℝ
  mean : ℕ → ℝ

def eligibleMod (z r : ℕ) :=
  0<r ∧ r≤bank z ∧ ∀ d : ℕ,(∀ p,p.Prime → p≤z → p.Coprime d) → r.Coprime d

def diff (g : Trial) (y H r : ℕ) (a : ZMod r) :=
  (∑ n∈(interval y H).filter (fun n : ℕ => (n:ZMod r)=a),g.f n) -
    g.mean y/(r.totient:ℝ)

def paid (g : Trial) (z y H : ℕ) (E : ℝ) :=
  0≤E ∧ ∀ r : ℕ,eligibleMod z r → ∀ a : ZMod r,IsUnit a → |diff g y H r a|≤E

variable {g : Trial} {z H X D q r y : ℕ} {E : ℝ} {R : (p : ℕ) → Finset (ZMod p)}

theorem small_mod {s : Finset ℕ} (hs : ∀ p∈s,p.Prime ∧ p≤z) (hr : ∏ p∈s,p ≤ bank z) :
    eligibleMod z (∏ p∈s,p) :=
  ⟨prod_pos (fun p h => (hs p h).1.pos),hr,fun d h =>
    Nat.coprime_prod_left_iff.mpr (fun p hp => h _ (hs p hp).1 (hs p hp).2)⟩

theorem uniform_class (hg : paid g z y H E) (hr : eligibleMod z r)
    {V : Finset (ZMod r)} (hv : ∀ a∈V,IsUnit a) :
    |(∑ n∈(interval y H).filter (fun n : ℕ => (n:ZMod r)∈V),g.f n) -
      g.mean y*((V.card:ℝ)/r.totient)| ≤ bank z * E := by
  let I := (interval y H).filter fun n : ℕ => (n:ZMod r)∈V
  have h (n : ℕ) (hn : n∈I) : (n:ZMod r)∈V := (mem_filter.mp hn).2
  have he : (∑ n∈I,g.f n) - g.mean y*((V.card:ℝ)/r.totient) = ∑ a∈V,diff g y H r a := by
    rw [←sum_fiberwise_of_maps_to h]
    simp only [diff,sum_sub_distrib,sum_const,nsmul_eq_mul]
    congr 1
    · apply sum_congr rfl
      intro a ha
      apply sum_congr _ (fun _ _ => rfl)
      ext n
      simp only [I,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ ha⟩,h.2⟩⟩
    · ring
  have : NeZero r := ⟨hr.1.ne'⟩
  have hc : V.card≤r := by simpa [ZMod.card] using card_le_univ V
  rw [he]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (s:=V) (fun a ha => hg.2 _ hr a (hv a ha))).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc.trans hr.2.1)) hg.1

theorem pick (hg : paid g z y H E)
    (hu : ∀ p,p.Prime → p≤z → ∀ a∈R p,IsUnit a)
    {s : Finset ℕ} (hs : ∀ p∈s,p.Prime ∧ p≤z) (hr : ∏ p∈s,p ≤ bank z) :
    |(∑ n∈(interval y H).filter (fun n : ℕ => ∀ p∈s,(n:ZMod p)∈R p),g.f n) -
      g.mean y*(∏ p∈s,mass R p)| ≤ bank z * E := by
  obtain ⟨V,hv,hc,he⟩ := small_crt R s (fun p h => (hs p h).1)
    (fun p h => hu p (hs p h).1 (hs p h).2)
  rw [hc]
  simpa only [he] using uniform_class hg (small_mod hs hr) hv
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalBox
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun

open ErdosStraus.BrunHooley
variable {g : Trial} {z H X D q r y : ℕ} {E : ℝ} {R : (p : ℕ) → Finset (ZMod p)}

def charge (z : ℕ) (E : ℝ) := (bank z:ℝ) * (bank z * E)

theorem packed (hz : 2≤z) (hr : AP.admissible z R) (hg : paid g z y H E)
    (k : Cells z → ℕ) (hk : ∀ j,k j ≤ evenCut z j+1) :
    |(∑ n∈interval y H,g.f n * box (parts z) (indicator R n) k) -
      g.mean y * box (parts z) (mass R) k| ≤ charge z E := by
  have h := bank_support hz k hk
  have hd := parts_disjoint hz
  have hp := parts_prime z
  have hc := choices_card_le_of_product_le (parts z) (fun j p h => (hp j p h).1) hd k (bank z) h
  rw [box_sums,FareyBrun.box,prod_truncation_eq_sum_choices,mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ _f∈choices (parts z) k,(bank z:ℝ)*E)
  · apply sum_le_sum
    intro f hf
    have hs (p) (h : p∈selected f) : p.Prime ∧ p≤z := by
      obtain ⟨j,_,h⟩ := mem_biUnion.mp h
      exact hp j p ((mem_choices.mp hf j).1 h)
    have he := pick hg hr.1 hs (h f hf)
    have hprod : (∏ p∈selected f,mass R p) = ∏ j,∏ p∈f j,mass R p := by
      apply prod_biUnion
      intro i _ j _ hij
      exact (hd hij).mono (mem_choices.mp hf i).1 (mem_choices.mp hf j).1
    rw [hprod] at he
    rw [mul_left_comm (g.mean y) (sign f),←mul_sub,abs_mul,abs_sign,one_mul]
    exact he
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
      (mul_nonneg (Nat.cast_nonneg _) hg.1)

theorem vector (hz : 2≤z) (hr : AP.admissible z R) (hg : paid g z y H E) :
    let B := charge z E
    let X := g.mean y
    |(∑ n∈interval y H,g.f n * hi z (indicator R n)) - X * hi z (mass R)| ≤ B ∧
    X * lo z (mass R) - (1+2*(blockCount z:ℝ))*B ≤
      ∑ n∈interval y H,g.f n * lo z (indicator R n) := by
  intro B X
  let k := evenCut z
  let v := fun j => Function.update k j (k j+1)
  let emp := fun l : Cells z → ℕ =>
    ∑ n ∈ interval y H, g.f n * box (parts z) (indicator R n) l
  let modl := fun l => X * box (parts z) (mass R) l
  have hbox (l) (hl : ∀ j, l j ≤ k j+1) : |emp l-modl l| ≤ B :=
    packed hz hr hg l hl
  have h₀ := hbox k (fun j => Nat.le_succ _)
  refine ⟨h₀,?_⟩
  have h₁ (j : Cells z) : |emp (v j)-modl (v j)| ≤ B := by
    apply hbox
    intro i
    by_cases hi : i=j
    · subst i;simp [v]
    · simp [v,Function.update_of_ne hi]
  have hh (j : Cells z) : emp k - emp (v j) ≤ (modl k - modl (v j)) + 2*B := by
    linarith only [(abs_le.mp h₀).2,(abs_le.mp (h₁ j)).1]
  have hs := sum_le_sum (s:=univ) (fun j _ => hh j)
  rw [sum_add_distrib] at hs
  simp only [sum_const,card_univ,nsmul_eq_mul,Cells,Fintype.card_fin] at hs
  unfold lo FareyBrun.lower
  dsimp only
  conv_rhs =>
    simp only [mul_sub,mul_sum]
    rw [sum_sub_distrib,sum_comm]
  simp_rw [sum_sub_distrib (s:=interval y H)]
  rw [mul_sub,mul_sum]
  simp_rw [mul_sub]
  change modl k - (∑ j, (modl k - modl (v j))) - _ ≤
    emp k - (∑ j, (emp k - emp (v j)))
  linarith only [hs,(abs_le.mp h₀).1]


end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalPrice
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun

variable {g : Trial} {z H X D q r y : ℕ} {E : ℝ} {R : (p : ℕ) → Finset (ZMod p)}

def whole (H D : ℕ) (w : ℕ → ℝ) : Trial := ⟨profile D w,fun _ => H * realMean D w⟩

def prod (v : Weight) (D : ℕ) (w : ℕ → ℝ) : Trial :=
  ⟨curve v D w,fun y => v.model y * realMean D w⟩

def one (H D z : ℕ) := whole H D (mix D z)
def two (H D z : ℕ) := whole H D (cushion D z)
def three (B H D z : ℕ) := prod (triples B D H) D (coefficients (row D) true z)

def price (B z : ℕ) := 3+2*(blockCount z:ℝ)+Real.log B

theorem direct_bound {T : ℕ} {U : ℝ} (hz : 2≤z) (ht : T % 6=4)
    (h₁ : paid (one H D z) z (start T H) H E) (h₂ : paid (two H D z) z (start T H) H U) :
    primeError D z T H ≤ charge z E + (2+2*(blockCount z:ℝ))*charge z U := by
  have hx := vector hz (omitted_ok ht z) h₁
  have hy := vector hz (omitted_ok ht z) h₂
  simp only [one,two,whole] at hx hy
  simp only [primeError,center,direct,sum_add_distrib,sum_sub_distrib]
  linarith only [(abs_le.mp hx.1).1,(abs_le.mp hy.1).2,hy.2]

theorem prod_bound {T B : ℕ} (hz : 2≤z) (ht : T % 6=4)
    (h₃ : paid (three B H D z) z y H E) :
    productError (triples B D H) D z T y H ≤ charge z E := by
  have hx := vector hz (shifted_ok ht z) h₃
  have hm : realMean D (coefficients (row D) true z) = (row D).mean true z :=
    coeff_mean (row D) true hz
  simp only [three,prod,shifted_mass,hm] at hx
  exact (abs_le.mp hx.1).2

theorem charge_nonneg (z : ℕ) {E : ℝ} (h : 0≤E) : 0≤charge z E := by unfold charge;positivity

theorem estimate {T B : ℕ} {U V : ℝ} (hz : 2≤z) (ht : T % 6=4) (hb : 1≤B)
    (h₁ : paid (one H D z) z (start T H) H E) (h₂ : paid (two H D z) z (start T H) H U)
    (h₃ : paid (three B H D z) z (start T H+2) H V) :
    max (penalty B D z T H) 0 ≤ price B z * (charge z E + charge z U + charge z V) := by
  have hl := Real.log_nonneg (Nat.one_le_cast.mpr hb)
  have h₄ := charge_nonneg z h₁.1
  have h₅ := charge_nonneg z h₂.1
  have h₆ := charge_nonneg z h₃.1
  have hx := mul_le_mul_of_nonneg_right (prod_bound hz ht h₃) hl
  have hy := direct_bound hz ht h₁ h₂
  unfold price penalty
  apply max_le _ (by positivity)
  nlinarith [Nat.cast_nonneg (α:=ℝ) (blockCount z)]
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalCheck
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun

variable {g : Trial} {z H X D q r y : ℕ} {E : ℝ} {R : (p : ℕ) → Finset (ZMod p)}

def subdebit (g : Trial) (z y H r : ℕ) :=
  if hr : eligibleMod z r then
    letI : NeZero r := ⟨hr.1.ne'⟩
    ∑ a : ZMod r with IsUnit a,|diff g y H r a|
  else 0

def debit (g : Trial) (z y H : ℕ) :=
  ∑ r∈Icc 1 (bank z),subdebit g z y H r

theorem subdebit_pos (g : Trial) (z y H r : ℕ) : 0≤ subdebit g z y H r := by
  unfold subdebit
  split
  · exact sum_nonneg (fun _ _ => abs_nonneg _)
  · exact le_rfl

theorem debit_paid (g : Trial) (z y H : ℕ) : paid g z y H (debit g z y H) := by
  refine ⟨sum_nonneg (fun r _ => subdebit_pos ..),?_⟩
  intro r hr a ha
  apply le_trans _ (single_le_sum (f:=subdebit g z y H) (fun _ _ => subdebit_pos ..)
    (mem_Icc.mpr (And.intro hr.1 hr.2.1)))
  rw [subdebit,dite_eq_left hr]
  let : NeZero r := ⟨hr.1.ne'⟩
  exact single_le_sum (f:=fun x : ZMod r => |diff g y H r x|) (fun _ _ => abs_nonneg _)
    (mem_filter.mpr ⟨mem_univ a,ha⟩)

def held (U : Finset ℕ) (g : Trial) (z H : ℕ) (Y : ℕ → ℕ) (E : ℝ) :=
  ∀ r : ℕ,eligibleMod z r → ∀ a : ZMod r,IsUnit a →
    ∑ T∈U,|diff g (Y T) H r a|≤E

variable {U : Finset ℕ} {Y : ℕ → ℕ}

theorem subdebit_le (hh : held U g z H Y E) (he : 0≤E) (r : ℕ) :
    ∑ T∈U,subdebit g z (Y T) H r ≤ bank z * E := by
  by_cases hr : eligibleMod z r
  · let : NeZero r := ⟨hr.1.ne'⟩
    let V := univ.filter (fun a : ZMod r => IsUnit a)
    have hc : V.card≤r := by simpa [ZMod.card] using card_le_univ V
    simp only [subdebit,dite_eq_left hr]
    rw [sum_comm]
    apply (sum_le_sum (s:=V) (g:=fun _ => E) (fun a ha => hh _ hr a (mem_filter.mp ha).2)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc.trans hr.2.1)) he
  · simp only [subdebit,dite_eq_right hr,sum_const_zero]
    positivity

theorem debit_le (hh : held U g z H Y E) (he : 0≤E) :
    ∑ T∈U,debit g z (Y T) H ≤ (bank z:ℝ)*(bank z * E) := by
  unfold debit
  rw [sum_comm]
  apply (sum_le_sum (s:=Icc 1 (bank z)) (fun r _ => subdebit_le hh he r)).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalTotal
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun

variable {g : Trial} {z H X D q r y : ℕ} {E : ℝ} {R : (p : ℕ) → Finset (ZMod p)}

def targets (X : ℕ) := (Icc X (2*X)).filter fun T => T % 6=4
def offset (H a T : ℕ) := start T H + a

structure Ready (X H z D : ℕ) (E : ℝ) : Prop where
  left : held (targets X) (one H D z) z H (offset H 0) E
  center : held (targets X) (two H D z) z H (offset H 0) E
  right : held (targets X) (three (3*X) H D z) z H (offset H 2) E

theorem sum_charges {g : Trial} {Y : ℕ → ℕ}
    (hh : held (targets X) g z H Y E) (he : 0≤E) :
    ∑ T∈targets X,charge z (debit g z (Y T) H) ≤ charge z (charge z E) := by
  unfold charge
  rw [←mul_sum,←mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (debit_le hh he)
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

def premium (B z : ℕ) := price B z * (3*(bank z:ℝ)^4)

theorem total (hx : 1≤X) (hz : 2≤ smallCut (3*H) q) (he : 0≤E)
    (hr : Ready X H (smallCut (3*H) q) (height X) E) :
    excess q X H ≤ premium (3*X) (smallCut (3*H) q)*E := by
  let z := smallCut (3*H) q
  let D := height X
  let F := fun T => charge z (debit (one H D z) z (offset H 0 T) H) +
    charge z (debit (two H D z) z (offset H 0 T) H) +
    charge z (debit (three (3*X) H D z) z (offset H 2 T) H)
  have hp : 0≤price (3*X) z := by
    have := Real.log_nonneg (Nat.one_le_cast.mpr (show 1≤3*X by omega))
    unfold price;positivity
  apply le_trans (b:=∑ T∈targets X,price (3*X) z * F T)
  · apply sum_le_sum
    intro T ht
    exact estimate hz (mem_filter.mp ht).2 (by omega) (debit_paid ..) (debit_paid ..) (debit_paid ..)
  · rw [←mul_sum,premium,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp
    unfold F
    rw [sum_add_distrib,sum_add_distrib]
    exact (add_le_add (add_le_add (sum_charges hr.left he) (sum_charges hr.center he))
      (sum_charges hr.right he)).trans_eq (by unfold charge;ring)
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalGrowth
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun

open Mellin Real Topology
variable {ι : Type*} {s : Scale ι} {X H D Z q : ι → ℕ}
  {A R L B : ι → ℝ} {b d u : ℝ}

theorem small_length (hx : Count s X 1) (hs : ∀ᶠ i in s.l,sizes (X i) (H i)) :
    Count s H (2/3) := by
  have ht := (hx.rate.real (2/3)).adjust (mul_one _)
  apply ((ht.div (s.fixed (by norm_num : (0:ℝ)<4))).adjust (sub_zero _)).squeeze ht
  · filter_upwards [hs] with i hi using (div_le_iff₀' (by norm_num : (0:ℝ)<4)).mpr hi.2.2.1
  · filter_upwards [hs] with i hi using by
      linarith only [hi.2.2.2,Nat.cast_nonneg (α:=ℝ) (H i)]

theorem height_rate (hx : Count s X 1) :
    Count s (fun i => height (X i)) (1249/2500) := by
  refine ((hx.rate.real _).adjust (mul_one _)).floor ?_
  filter_upwards [hx.pos] with i hi
  exact one_le_rpow (Nat.one_le_cast.mpr hi) (by norm_num)

theorem bank_rate (hz : Count s Z 0) : Count s (fun i => bank (Z i)) 0 :=
  (hz.pow _).adjust (mul_zero _)

theorem cost_rate (hx : Count s X 1) (hz : Count s Z 0) (hz' : ∀ᶠ i in s.l,2≤Z i) :
    Rate s (fun i => premium (3*X i) (Z i)) 0 := by
  have ha := ((s.c 3).mul hx).rate
  have hb := ha.log_base (by
    filter_upwards [hx.pos] with i hi
    exact_mod_cast (show 2≤3*X i by omega))
  have h₁ : Rate s (fun i => price (3*X i) (Z i)) 0 := by
    have ht := ((hz.rate.smul (show (0:ℝ)<10 by norm_num)).add hb).adjust (max_self _)
    apply hb.squeeze ht
    · exact Eventually.of_forall fun i => le_add_of_nonneg_left (by positivity)
    · filter_upwards [hz'] with i hi using add_le_add_left (cell_cost hi) _
  exact (h₁.mul (((bank_rate hz).rate.pow 4).smul (by norm_num : (0:ℝ)<3))).adjust (by ring)

def Aim : Prop :=
  ∀ {s : Scale ℕ} {X H Z : ℕ → ℕ} {L : ℕ → ℝ},
    s.l=atTop → (∀ i,s.X i=X i) →
    Count s H (2/3) → Count s Z 0 → Rate s L 1 →
    (∀ᶠ i in s.l,2≤Z i ∧ sizes (X i) (H i)) →
    ∀ᶠ i in s.l,Ready (X i) (H i) (Z i) (height (X i)) (H i * L i)
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalFailure
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun

open Mellin Real Topology
variable {ι : Type*} {s : Scale ι} {X H D Z q : ι → ℕ}
  {A R L B : ι → ℝ} {b d u : ℝ}

def loss (i : ℕ) : ℝ := 1 / ((i:ℝ)+1)
theorem loss_pos (i : ℕ) : 0<loss i := by unfold loss;positivity

theorem loss_tendsto : Tendsto loss atTop (𝓝 0) :=
  (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_div_atTop _

theorem failure (h : ¬ChenMoving.claim) (i : ℕ) :
    ∃ X z : ℕ,i+1≤X ∧ 2≤z ∧ (z:ℝ)≤(X:ℝ)^(loss i) ∧ sizes X (scale X) ∧
      ¬ Ready X (scale X) z (height X)
        (scale X * ((X:ℝ)^(1-loss i) / premium (3*X) z)) := by
  obtain ⟨q,hq,hc,hq'⟩ :=
    (eventually_suitable.and (signed_criterion.and (eventually_ge_atTop (2*(i+1))))).exists
  have hu : 2*rankAlpha q ≤ loss i := by
    have h₁ : 2*((i:ℝ)+1)≤q := by exact_mod_cast hq'
    have h₂ : 1≤(q:ℝ) := Nat.one_le_cast.mpr (by omega)
    have h₃ := pow_le_pow_right₀ h₂ (by decide : 1≤3)
    rw [pow_one] at h₃
    unfold rankAlpha loss
    field_simp
    linarith
  have hd : ∃ᶠ X : ℕ in atTop,(X:ℝ)^(1-loss i)*scale X < excess q X (scale X) := by
    by_contra hh
    push Not at hh
    exact h (hc ⟨loss i,1,loss_pos _,zero_lt_one,by simpa using hh⟩)
  obtain ⟨X,h₀,hx,hz,hs⟩ :=
    (hd.and_eventually ((eventually_ge_atTop (i+1)).and
      (((cut_top hq).eventually_ge_atTop 2).and scale_sizes))).exists
  let z := smallCut (3*scale X) q
  have hp : 1≤X := by omega
  have hm : (z:ℝ)≤(X:ℝ)^loss i := by
    have ht : ((3*scale X:ℕ):ℝ)≤X := Nat.cast_le.mpr (by have := hs.2.1;omega)
    refine (Nat.floor_le (by positivity :
      0≤((3*scale X:ℕ):ℝ)^(2*rankAlpha q))).trans ?_
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) ht (by have := hq.1;positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hp) hu)
  refine ⟨X,z,hx,hz,hm,hs,?_⟩
  have hl := Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1≤3*X))
  have hw : 0<premium (3*X) z := by
    have hpos : 0<z := Nat.lt_of_lt_of_le (by decide) hz
    unfold premium price bank
    positivity
  intro hr
  have hv := total hp hz (by positivity) hr
  apply h₀.not_ge
  exact hv.trans_eq (by change premium (3*X) z * _ = _;field_simp)
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalGoal
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun

open Mellin Real Topology

theorem solution (ha : Aim) : ChenMoving.claim := by
  by_contra h
  choose X Z hx hz hz' hσ hf using failure h
  have hx' : Tendsto X atTop atTop := tendsto_atTop_mono
    (fun i => (Nat.le_succ _).trans (hx i)) tendsto_id
  let s : Scale ℕ := ⟨atTop,fun i => X i,tendsto_natCast_atTop_atTop.comp hx'⟩
  let H := scale ∘ X
  let L := fun i => s.X i^(1-loss i) / premium (3*X i) (Z i)
  have hX : Count s X 1 := s.rate
  have hH : Count s H (2/3) := small_length hX (Eventually.of_forall hσ)
  have hZ : Count s Z 0 := by
    apply (s.c 1).rate.squeeze (Van.variablePow (s:=s) loss_tendsto) _ (Eventually.of_forall hz')
    exact Eventually.of_forall fun i => Nat.cast_le.mpr (le_trans (by decide : 1≤2) (hz i))
  have ht : Rate s (fun i => s.X i^(1-loss i)) 1 :=
    Van.variablePow (by simpa using loss_tendsto.const_sub (1:ℝ))
  have hl : Rate s L 1 :=
    (ht.div (cost_rate hX hZ (Eventually.of_forall hz))).adjust (sub_zero _)
  obtain ⟨i,hi⟩ := (ha (X:=X) rfl (fun i => rfl) hH hZ hl
    (Eventually.of_forall (fun i => ⟨hz i,hσ i⟩))).exists
  exact hf i hi
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SwScales
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Sw
open ChenMoving.AP

theorem log_pay {a : ℝ} (ha : 0<a) (C : ℝ) (hC : 0<C) (k : ℕ) :
    ∀ᶠ X : ℕ in atTop,C * (1+Real.log (6*(X:ℝ)))^k ≤ (X:ℝ)^a := by
  let b := a/(2*((k:ℝ)+1))
  have hb : 0<b := by unfold b; positivity
  let K := 1+Real.log 6+1/b
  have h₆ := Real.log_pos (by norm_num : (1:ℝ)<6)
  have hK : 0<K := by unfold K; positivity
  have ht := (tendsto_rpow_atTop (half_pos ha)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [ht.eventually_ge_atTop (C*K^k),eventually_ge_atTop (1:ℕ)] with X hX hx
  change C*K^k ≤ (X:ℝ)^(a/2) at hX
  have hx₁ : (1:ℝ) ≤ X := Nat.one_le_cast.mpr hx
  have hp := zero_lt_one.trans_le hx₁
  have hl : 1+Real.log (6*(X:ℝ))≤K*(X:ℝ)^b := by
    rw [Real.log_mul (by norm_num) hp.ne',←add_assoc,show K = 1+Real.log 6+1/b from rfl,add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx₁ hb.le))
      ((Real.log_le_rpow_div hp.le hb).trans_eq (by ring))
  have hla := Real.log_nonneg (show 1≤6*(X:ℝ) by linarith only [hx₁])
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl k) hC.le)
  rw [mul_pow,←mul_assoc,←Real.rpow_mul_natCast hp.le]
  apply le_trans (mul_le_mul_of_nonneg_right hX (by positivity))
  rw [←Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le hx₁
  unfold b
  field_simp
  linarith

theorem harmonic_pay {a : ℝ} (ha : 0<a) :
    ∀ᶠ X : ℕ in atTop,∀ Q : ℕ,Q≤X → (harmonic Q:ℝ)^2 ≤ (X:ℝ)^a := by
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [log_pay ha 4 (by norm_num) 2,hlog.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with X hs hx hX Q hq
  apply le_trans _ hs
  have h := OAI.LargePrimeGaps.harmonic_le_twice_log hq hx
  have hh := Real.log_le_log (show (0:ℝ)<X by positivity)
    (show (X:ℝ)≤6*X by linarith only [Nat.cast_nonneg (α:=ℝ) X])
  apply le_trans (pow_le_pow_left₀ (OAI.LargePrimeGaps.harmonic_real_nonneg Q)
    (show (harmonic Q:ℝ)≤2*(1+Real.log (6*X)) by linarith only [h,hh]) 2)
  exact le_of_eq (by ring)

theorem root_len {X H : ℕ} (hs : sizes X H) :
    (X:ℝ)^(1/3:ℝ) ≤ 2*Real.sqrt H := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),←Real.rpow_mul_natCast (Nat.cast_nonneg X)]
  norm_num
  exact hs.2.2.1

theorem l1_l2 {s : Finset ℕ} {X : ℕ} (f : ℕ → ℝ)
    (hx : s.card≤X) {A B : ℝ} (ha : 0≤A) (hb : 0≤B) (h : ∑ x∈s,f x^2 ≤ (X:ℝ)*(A^2+B^2)) :
    ∑ x∈s,f x ≤ X*(A+B) := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
  apply (sq_sum_le_card_mul_sum_sq ..).trans
  apply (mul_le_mul (Nat.cast_le.mpr hx) h (sum_nonneg (fun _ _ => sq_nonneg _))
    (Nat.cast_nonneg X)).trans
  nlinarith only [mul_nonneg (sq_nonneg (X:ℝ)) (mul_nonneg ha hb)]

end ChenMoving.Sw
end
end
