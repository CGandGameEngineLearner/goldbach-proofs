import Mathlib

-- Grid
noncomputable section
/-!
Shifted Riemann sums on the integer plane, with a real scaling parameter.
-/

namespace DM.Grid
open MeasureTheory Filter Topology

abbrev Pt := ℝ × ℝ
abbrev Ix := ℤ × ℤ

def cell (R : ℝ) (n : ℤ) : Set ℝ := Set.Ico (n / R) ((n + 1) / R)
def box (R : ℝ) (p : Ix) := cell R p.1 ×ˢ cell R p.2
def index (R : ℝ) (x : Pt) : Ix := (⌊x.1 * R⌋, ⌊x.2 * R⌋)
def tag (R : ℝ) (a : Pt) (p : Ix) : Pt :=
  ((p.1 + a.1) / R, (p.2 + a.2) / R)

lemma mem_cell {R : ℝ} (h : 0 < R) (n : ℤ) (x : ℝ) :
    x ∈ cell R n ↔ ⌊x * R⌋ = n := by
  simp only [cell, Set.mem_Ico, Int.floor_eq_iff, div_le_iff₀ h, lt_div_iff₀ h]

lemma mem_box {R : ℝ} (h : 0 < R) (p : Ix) (x : Pt) :
    x ∈ box R p ↔ index R x = p := by
  simp only [box,Set.mem_prod,mem_cell h,index, Prod.ext_iff]

lemma box_meas (R : ℝ) (p : Ix) : MeasurableSet (box R p) :=
  measurableSet_Ico.prod measurableSet_Ico

lemma vol_cell {R : ℝ} (_h : 0 < R) (n : ℤ) : volume (cell R n) = ENNReal.ofReal (1 / R) := by
  rw [cell, Real.volume_Ico]
  congr 1
  ring

lemma vol_box {R : ℝ} (h : 0 < R) (p : Ix) : volume.real (box R p) = (R ^ 2)⁻¹ := by
  rw [measureReal_def, box,Measure.volume_eq_prod, Measure.prod_prod,vol_cell h,vol_cell h,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  simp [pow_two]

lemma has_sum {R : ℝ} (h : 0 < R) (G : Ix → ℂ) (hi : Integrable (fun x => G (index R x))) :
    HasSum (fun p => ((R^2)⁻¹ : ℝ) • G p) (∫ x, G (index R x)) := by
  have hu : (⋃ p, box R p) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, mem_box h, Set.mem_univ, iff_true]; exact ⟨_,rfl⟩
  have hd : Pairwise (Function.onFun Disjoint (box R)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hx hy =>
      hij (((mem_box h i x).mp hx).symm.trans ((mem_box h j x).mp hy))
  have hs := hasSum_integral_iUnion (box_meas R) hd
    (hi.integrableOn (s := ⋃ p, box R p))
  rw [hu, setIntegral_univ] at hs
  refine hs.congr_fun fun p => ?_
  symm
  calc
    _ = ∫ _x in box R p, G p :=
      setIntegral_congr_fun (box_meas R p) fun x hx => congrArg G ((mem_box h p x).mp hx)
    _ = _ := by rw [setIntegral_const, vol_box h]

lemma round_error (a x : ℝ) {R : ℝ} (h : 0 < R) :
    |((⌊x*R⌋:ℝ)+a)/R-x| ≤ (1+|a|)/R := by
  rw [div_sub' h.ne', abs_div,abs_of_pos h, div_le_div_iff_of_pos_right h]
  have h1 := Int.floor_le (x*R)
  have h2 := Int.lt_floor_add_one (x*R)
  rw [abs_le]
  constructor <;> linarith [le_abs_self a, neg_le_abs a]

lemma round_tendsto (a x : ℝ) :
    Tendsto (fun R : ℝ => ((⌊x*R⌋:ℝ)+a)/R) atTop (𝓝 x) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
    norm_nonneg _) ?_ (tendsto_id.const_div_atTop (1+|a|)))
  filter_upwards [eventually_gt_atTop 0] with R h
  exact round_error a x h

lemma tag_tendsto (a x : Pt) :
    Tendsto (fun R : ℝ => tag R a (index R x)) atTop (𝓝 x) :=
  (Prod.tendsto_iff _ _).mpr ⟨round_tendsto _ _,round_tendsto _ _⟩

lemma measurable_sampling (a : Pt) (K : Pt → ℂ) (R : ℝ) :
    Measurable (fun x => K (tag R a (index R x))) := by
  have h : Measurable (index R) := by unfold index; fun_prop
  exact (measurable_of_countable (fun p => K (tag R a p))).comp h



lemma tag_bound {a x R B : ℝ} (h : 1 ≤ R) (hB : |((⌊x*R⌋:ℝ)+a)/R| ≤ B) :
    |x| ≤ B+(1+|a|) := by
  let y := ((⌊x*R⌋:ℝ)+a)/R
  have h' := (round_error a x (zero_lt_one.trans_le h)).trans
    (div_le_self (by positivity) h)
  calc
    |x| = |y - (y - x)| := by ring_nf
    _ ≤ |y| + |y - x| := abs_sub _ _
    _ ≤ _ := add_le_add hB h'

def point (R : ℝ) (p : Ix) : Pt := (p.1 / R, p.2 / R)
abbrev Rem (n : ℕ) := Fin n × Fin n
def join (n : ℕ) [NeZero n] : Rem n × Ix ≃ Ix :=
  ((Equiv.prodComm _ _).trans (Equiv.prodProdProdComm ℤ ℤ (Fin n) (Fin n))).trans
    (Equiv.prodCongr (Int.divModEquiv n).symm (Int.divModEquiv n).symm)

lemma join_eq (n : ℕ) [NeZero n] (q : Rem n) (p : Ix) :
    join n (q,p) = (p.1 * (n:ℤ) + q.1.val, p.2 * (n:ℤ) + q.2.val) := by
  change ((Int.divModEquiv n).symm (p.1,q.1),(Int.divModEquiv n).symm (p.2,q.2)) = _
  rw [Int.divModEquiv_symm_apply, Int.divModEquiv_symm_apply]

def red (n : ℕ) (p : Ix) : ZMod n × ZMod n := (p.1,p.2)
def val {n : ℕ} (q : Rem n) : Ix := (q.1.val,q.2.val)

lemma red_join (n : ℕ) [NeZero n] (q : Rem n) (p : Ix) :
    red n (join n (q,p)) = red n (val q) := by
  simp [join_eq, red, val]

def shift {n : ℕ} (q : Rem n) : Pt := (q.1.val/(n:ℝ),q.2.val/(n:ℝ))

lemma point_join (n : ℕ) [NeZero n] (q : Rem n) (p : Ix) (R : ℝ) :
    point R (join n (q,p)) = tag (R/n) (shift q) p := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  by_cases h : R = 0
  · simp [point, tag, h]
  simp only [point,join_eq,tag,shift,Int.cast_add,Int.cast_mul,Int.cast_natCast,Prod.mk.injEq]
  constructor <;> field_simp

open Finset ArithmeticFunction


def factor (p : Ix) : ℕ := Int.gcd p.1 p.2
def dilate (d : ℕ) (p : Ix) : Ix := ((d:ℤ)*p.1,(d:ℤ)*p.2)

lemma inject {d : ℕ} (h : d ≠ 0) : Function.Injective (dilate d) := by
  intro p q hp
  have hd : (d:ℤ) ≠ 0 := by exact_mod_cast h
  exact Prod.ext (mul_left_cancel₀ hd (congrArg Prod.fst hp))
    (mul_left_cancel₀ hd (congrArg Prod.snd hp))

lemma in_range (p : Ix) (d : ℕ) :
    d ∣ factor p ↔ p ∈ Set.range (dilate d) := by
  constructor
  · intro h
    have ht := Int.natCast_dvd_natCast.mpr h
    obtain ⟨a,ha⟩ := dvd_trans ht (Int.gcd_dvd_left p.1 p.2)
    obtain ⟨b,hb⟩ := dvd_trans ht (Int.gcd_dvd_right p.1 p.2)
    exact ⟨(a,b), Prod.ext ha.symm hb.symm⟩
  · rintro ⟨q,rfl⟩
    exact Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd (dvd_mul_right _ _) (dvd_mul_right _ _))

lemma factor_eq_zero (p : Ix) : factor p = 0 ↔ p = 0 := by
  rw [factor,Int.gcd_eq_zero_iff,Prod.ext_iff]
  rfl

lemma zero_factor {K : Pt → ℂ} (hk : K 0 = 0) (R : ℝ) :
    K (point R 0) = 0 := by rw [show point R 0 = 0 by ext <;> simp [point], hk]

lemma multiples {d : ℕ} (hd : d ≠ 0) (g : Ix → ℂ) (hg : g 0 = 0) :
    (∑' p, if d ∈ (factor p).divisors then g p else 0) =
    ∑' q, g (dilate d q) := by
  apply tsum_eq_tsum_of_ne_zero_bij (fun q => dilate d q.val)
  · exact (inject hd).comp Subtype.val_injective
  · intro p hp
    simp only [Function.mem_support] at hp
    by_cases e : d ∈ (factor p).divisors
    case neg => exact (hp (ite_eq_right e)).elim
    rw [ite_eq_left e] at hp
    obtain ⟨q,rfl⟩ := (in_range p d).mp (Nat.mem_divisors.mp e).1
    exact ⟨⟨q,hp⟩,rfl⟩
  · rintro ⟨q,hq⟩
    change (if d ∈ (factor (dilate d q)).divisors then g (dilate d q) else 0) = _
    rw [ite_eq_left (Nat.mem_divisors.mpr ⟨(in_range _ _).mpr ⟨q,rfl⟩,?_⟩)]
    · intro e
      exact hq (show g (dilate d q) = 0 by rw [(factor_eq_zero _).mp e,hg])

def mob (d : ℕ) : ℂ := moebius d

lemma select (r : ℕ) :
    (∑ d ∈ r.divisors, mob d) = if r = 1 then 1 else 0 := by
  have hm := congrArg (fun f : ArithmeticFunction ℂ => f r) (coe_moebius_mul_coe_zeta (R := ℂ))
  simpa only [mob,coe_mul_zeta_apply,intCoe_apply,ArithmeticFunction.one_apply] using hm

lemma rearrange (F : Ix → ℂ) (hf : (Function.support F).Finite) :
    (∑' p : Ix, F p * (if factor p = 1 then 1 else 0)) =
      ∑' d, mob d * ∑' p, if d ∈ (factor p).divisors then F p else 0 := by
  let G (d : ℕ) (p : Ix) := mob d * (if d ∈ (factor p).divisors then F p else 0)
  have hs : Summable (Function.uncurry G) := by
    let s := hf.toFinset
    let u := s.biUnion fun p => (factor p).divisors
    apply summable_of_ne_finset_zero (s := u ×ˢ s)
    rintro ⟨d,p⟩ hp
    simp only [Function.uncurry,G]
    by_cases h : d ∈ (factor p).divisors
    · have e : F p = 0 := by
        by_contra hne
        have t : p ∈ s := hf.mem_toFinset.mpr hne
        exact hp (mem_product.mpr ⟨mem_biUnion.mpr ⟨p,t,h⟩, t⟩)
      rw [e,ite_self, mul_zero]
    · rw [ite_eq_right h,mul_zero]
  simp_rw [← tsum_mul_left]
  refine Eq.trans ?_ hs.tsum_comm
  refine tsum_congr fun p => ?_
  rw [← select, mul_sum, tsum_eq_sum (s := (factor p).divisors)]
  · exact sum_congr rfl fun d hd => by simp only [G,ite_eq_left hd,mul_comm]
  · exact fun d hd => by simp only [G,ite_eq_right hd,mul_zero]

end DM.Grid
end

-- Sample
noncomputable section
namespace DM.Grid
open Filter MeasureTheory

structure Test (B : ℝ) (K : Pt → ℂ) : Prop where
  one : 1 ≤ B
  cont : Continuous K
  zero : K 0 = 0
  bd : ∀ x, ‖K x‖ ≤ B
  support : ∀ x, K x ≠ 0 → |x.1| ≤ B ∧ |x.2| ≤ B
  variation : ∀ x y : Pt, ∀ δ : ℝ, |x.1-y.1| ≤ δ → |x.2-y.2| ≤ δ →
    ‖K x - K y‖ ≤ B * δ

def patch (B : ℝ) : Set Pt :=
  Set.Icc (-(3*B)) (3*B) ×ˢ Set.Icc (-(3*B)) (3*B)

lemma patch_mem {x : Pt} {B : ℝ} : x ∈ patch B ↔ |x.1| ≤ 3*B ∧ |x.2| ≤ 3*B :=
  by simp only [patch,Set.mem_prod,Set.mem_Icc,abs_le]

lemma patch_meas (B : ℝ) : MeasurableSet (patch B) :=
  measurableSet_Icc.prod measurableSet_Icc

lemma patch_vol {B : ℝ} (hb : 1 ≤ B) : volume.real (patch B) = (6*B)^2 := by
  rw [measureReal_def, patch,Measure.volume_eq_prod,Measure.prod_prod,ENNReal.toReal_mul,
    ← measureReal_def,Real.volume_real_Icc,max_eq_left (by linarith)]
  ring

def cap (B D : ℝ) : Pt → ℝ := (patch B).indicator fun _ => D

lemma cap_int (B D : ℝ) : Integrable (cap B D) := by
  rw [cap,integrable_indicator_iff (patch_meas B)]
  exact continuous_const.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

lemma cap_value {B : ℝ} (hb : 1 ≤ B) (D : ℝ) : (∫ x, cap B D x) = (6*B)^2 * D := by
  rw [cap,integral_indicator_const D (patch_meas B),patch_vol hb,smul_eq_mul]

lemma cap_bd {B D : ℝ} {x : Pt} {c : ℂ} (h : ‖c‖ ≤ D) (hs : c ≠ 0 → x ∈ patch B) :
    ‖c‖ ≤ cap B D x := by
  by_cases he : c = 0
  · rw [he,norm_zero]
    exact Set.indicator_nonneg (fun _ _ => (norm_nonneg _).trans h) _
  rw [cap,Set.indicator_of_mem (hs he)]
  exact h

variable {B R : ℝ} {a : Pt} {K : Pt → ℂ} (h : Test B K)
include h

lemma Test.int : Integrable K := by
  refine (cap_int B B).mono' h.cont.aestronglyMeasurable (Eventually.of_forall fun x =>
    cap_bd (h.bd x) fun hx => ?_)
  obtain ⟨h1,h2⟩ := h.support x hx
  rw [patch_mem]
  constructor <;> linarith [h.one]

lemma Test.mem {x : Pt} (hs : K x ≠ 0) : x ∈ patch B := by
  obtain ⟨h1,h2⟩ := h.support x hs
  rw [patch_mem]
  constructor <;> linarith [h.one]

lemma Test.shift_mem (ha : |a.1| ≤ 1 ∧ |a.2| ≤ 1) (hr : 1 ≤ R) {x : Pt}
    (hs : K (tag R a (index R x)) ≠ 0) : x ∈ patch B := by
  obtain ⟨h1,h2⟩ := h.support _ hs
  rw [patch_mem]
  exact ⟨(tag_bound (a := a.1) (x := x.1) hr h1).trans (by linarith [ha.1,h.one]),
    (tag_bound (a := a.2) (x := x.2) hr h2).trans (by linarith [ha.2,h.one])⟩

def riemann (K : Pt → ℂ) (R : ℝ) (a : Pt) :=
  ∑' p : Ix, ((R^2)⁻¹ : ℝ) • K (tag R a p)

theorem Test.approx (ha : |a.1| ≤ 1 ∧ |a.2| ≤ 1) (hr : 1 ≤ R) :
    ‖riemann K R a - ∫ x, K x‖ ≤ 72 * B^3 / R := by
  let F x := K (tag R a (index R x))
  have hp := zero_lt_one.trans_le hr
  have hi : Integrable F := (cap_int B B).mono' (measurable_sampling a K R).aestronglyMeasurable
    (Eventually.of_forall (fun x => cap_bd (h.bd _) (h.shift_mem ha hr)))
  rw [riemann,(has_sum hp (fun p => K (tag R a p)) hi).tsum_eq,← integral_sub hi h.int]
  refine le_trans (norm_integral_le_of_norm_le (cap_int B (B * (2/R))) ?_) ?_
  swap
  · rw [cap_value h.one]
    apply le_of_eq
    ring
  refine Eventually.of_forall fun x => cap_bd (h.variation (tag R a (index R x)) x (2/R) ?_ ?_) ?_
  · exact (round_error a.1 x.1 hp).trans (div_le_div_of_nonneg_right (by linarith [ha.1]) hp.le)
  · exact (round_error a.2 x.2 hp).trans (div_le_div_of_nonneg_right (by linarith [ha.2]) hp.le)
  · intro hx
    by_cases he : K x = 0
    · apply h.shift_mem ha hr
      exact fun e => hx (by unfold F; rw [e,he,sub_zero])
    exact h.mem he

end DM.Grid
end

-- Mass
noncomputable section
namespace DM.Grid
open Finset

def square (t : ℝ) := Icc (-⌊t⌋) ⌊t⌋ ×ˢ Icc (-⌊t⌋) ⌊t⌋

lemma square_mem (x : Ix) (t : ℝ) :
    x ∈ square t ↔ |(x.1:ℝ)| ≤ t ∧ |(x.2:ℝ)| ≤ t := by
  simp only [square,mem_product,mem_Icc,neg_le,Int.le_floor,Int.cast_neg,abs_le]

lemma square_count {t : ℝ} (ht : 1 ≤ t) : ((square t).card:ℝ) ≤ 9*t^2 := by
  have h : (1:ℤ) ≤ ⌊t⌋ := Int.le_floor.mpr (by simpa)
  have he : ((square t).card:ℤ) = (2*⌊t⌋+1)^2 := by
    simp only [square,card_product,Nat.cast_mul,Int.card_Icc,Int.toNat_of_nonneg (by omega :
      0 ≤ ⌊t⌋+1- -⌊t⌋)]
    ring
  have e : ((square t).card:ℝ) = (2*(⌊t⌋:ℝ)+1)^2 := by exact_mod_cast he
  rw [e, show 9*t^2 = (3*t)^2 by ring]
  exact pow_le_pow_left₀ (by have : 1 ≤ (⌊t⌋:ℝ) := by exact_mod_cast h
                             linarith) (by linarith [Int.floor_le t]) _

lemma point_ne {p : Ix} (h : p ≠ 0) :
    1 ≤ |(p.1:ℝ)| ∨ 1 ≤ |(p.2:ℝ)| := by
  have hh : 1 ≤ |p.1| ∨ 1 ≤ |p.2| := by
    simp only [ne_eq,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero] at h
    by_contra! he
    have h₁ := abs_le.mp (show |p.1| ≤ 0 by omega)
    have h₂ := abs_le.mp (show |p.2| ≤ 0 by omega)
    omega
  exact_mod_cast hh

def count (K : Pt → ℂ) (R : ℝ) (f : Ix → Prop) [DecidablePred f] :=
  ∑' p, if f p then ((R^2)⁻¹ : ℝ) • K (point R p) else 0

variable {B R : ℝ} {K : Pt → ℂ} (h : Test B K)
include h

lemma Test.mem_square (hr : 0 < R) (p : Ix) (hp : K (point R p) ≠ 0) : p ∈ square (B*R) := by
  obtain ⟨he,hf⟩ := h.support _ hp
  rw [square_mem,← div_le_iff₀ hr,← div_le_iff₀ hr,← abs_of_pos hr,← abs_div,← abs_div]
  exact ⟨he,hf⟩

lemma Test.finite (hr : 0 < R) :
    (Function.support fun p => K (point R p)).Finite :=
  (square (B*R)).finite_toSet.subset fun p hp => h.mem_square hr p hp

lemma Test.total (hr : 0 < R) (f : Ix → Prop) [DecidablePred f] :
    ‖count K R f‖ ≤ 9 * B^3 := by
  have hb := zero_lt_one.trans_le h.one
  unfold count
  rw [tsum_eq_sum (s := square (B*R))]
  · by_cases hc : 1 ≤ B*R
    · refine (norm_sum_le ..).trans ?_
      calc
        _ ≤ ∑ _p ∈ square (B*R), (R^2)⁻¹ * B := by
          refine sum_le_sum fun p _ => ?_
          split
          · rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (R^2)⁻¹)]
            exact mul_le_mul_of_nonneg_left (h.bd _) (by positivity)
          · rw [norm_zero]; positivity
        _ = ((square (B*R)).card:ℝ) * ((R^2)⁻¹ * B) := by rw [sum_const,nsmul_eq_mul]
        _ ≤ 9*(B*R)^2 * ((R^2)⁻¹ * B) := mul_le_mul_of_nonneg_right (square_count hc) (by positivity)
        _ = 9 * B^3 := by field_simp
    · have e : square (B*R) ⊆ {0} := by
        intro p hp
        rw [square_mem] at hp
        rw [mem_singleton]
        by_contra he
        exact hc ((point_ne he).elim (fun t => t.trans hp.1) (fun t => t.trans hp.2))
      rw [sum_eq_zero]
      · rw [norm_zero]; positivity
      · intro p hp
        rw [mem_singleton.mp (e hp),zero_factor h.zero]
        simp
  intro p hp
  rw [not_not.mp (mt (h.mem_square hr p) hp)]
  simp

end DM.Grid
end
