import Conjectures.TriangleLogSaving.Br01.Z11Unity
import Conjectures.TriangleLogSaving.Br01.Z07Unit
import Conjectures.TriangleLogSaving.Br01.Z09Lp
import Conjectures.TriangleLogSaving.Br01.Z10Coef
import Conjectures.TriangleLogSaving.Br01.Z02Absorb

section PartGrid
noncomputable section
namespace Osc
open Finset

structure Grid (K : ℕ) where
  m : ℕ
  n : ℕ
  start : 1 ≤ m
  ordered : m ≤ n
  stop : oddAt n ≤ K
  room : Real.log K ≤ oddAt m
  log : 1 ≤ Real.log K

namespace Grid
variable {K : ℕ} (g : Grid K)
def body := (Ico g.m g.n).image oddAt
def left := (axes K).filter (fun r => r < oddAt g.m)
def right := (axes K).filter (fun r => oddAt g.n ≤ r)
def debt := 4 + Real.log (oddAt g.m) + (Real.log K - Real.log (oddAt g.n))

lemma size : oddAt g.m ≤ oddAt g.n := oddAt_strict.monotone g.ordered
include g in
lemma logpos : 0 < Real.log K := zero_lt_one.trans_le g.log
lemma ln_nonneg (i : ℕ) : 0 ≤ Real.log (oddAt i) :=
  Real.log_nonneg (by exact_mod_cast (show 1 ≤ oddAt i from oddAt_pos i))
lemma ln_top : Real.log (oddAt g.n) ≤ Real.log K :=
  Real.log_le_log (Nat.cast_pos.mpr (oddAt_pos _)) (Nat.cast_le.mpr g.stop)
lemma debt_large : 4 ≤ g.debt := by
  unfold debt
  linarith [ln_nonneg g.m,g.ln_top]

lemma body_mem {r : ℕ} : r ∈ g.body ↔ oddAt g.m ≤ r ∧ r < oddAt g.n ∧ Odd r := by
  constructor
  · intro hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact ⟨oddAt_strict.monotone (mem_Ico.mp hi).1,oddAt_strict (mem_Ico.mp hi).2,oddAt_odd i⟩
  rintro ⟨hm,hn,⟨i,rfl⟩⟩
  exact mem_image.mpr ⟨i,mem_Ico.mpr ⟨oddAt_strict.le_iff_le.mp hm,oddAt_strict.lt_iff_lt.mp hn⟩,rfl⟩

lemma body_sub : g.body ⊆ axes K := by
  intro r hr
  obtain ⟨hm,hn,ho⟩ := g.body_mem.mp hr
  refine axes_mem.mpr ⟨?_,hn.le.trans g.stop,ho⟩
  have := g.start
  unfold oddAt at hm;omega

lemma left_sub : g.left ⊆ axes K := filter_subset _ _
lemma right_sub : g.right ⊆ axes K := filter_subset _ _

lemma split {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    (∑ r ∈ axes K, f r) =
    (∑ r ∈ g.left, f r)+(∑ r ∈ g.right, f r)+(∑ r ∈ g.body, f r) := by
  rw [← sum_union,← sum_union]
  · refine sum_congr ?_ (fun _ _ => rfl)
    ext1 r
    rw [mem_union,mem_union,body_mem,left,right,mem_filter,mem_filter]
    constructor
    · intro hr
      have := (axes_mem.mp hr).2.2
      by_cases hm : r < oddAt g.m
      · exact Or.inl (Or.inl ⟨hr,hm⟩)
      by_cases hn : oddAt g.n ≤ r
      · exact Or.inl (Or.inr ⟨hr,hn⟩)
      exact Or.inr ⟨le_of_not_gt hm,lt_of_not_ge hn,this⟩
    rintro ((h|h)|h)
    · exact h.1
    · exact h.1
    exact g.body_sub (g.body_mem.mpr h)
  · rw [disjoint_left]
    intro i hi hb
    obtain ⟨h₁,h₂,_⟩ := g.body_mem.mp hb
    rcases mem_union.mp hi with h|h
    · exact not_lt_of_ge h₁ (mem_filter.mp h).2
    exact not_le_of_gt h₂ (mem_filter.mp h).2
  rw [disjoint_left]
  exact fun i hl hr => not_lt_of_ge (g.size.trans (mem_filter.mp hr).2) (mem_filter.mp hl).2
end Grid
end Osc
end
end PartGrid

section PartQuad
noncomputable section
namespace Osc
open Finset MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {h B x y : ℝ}

structure Tame (h B : ℝ) (f : ℝ → E) : Prop where
  nn : 0 ≤ B
  ct : Continuous f
  val : ∀ x ∈ interval, ‖f x‖ ≤ B
  lip : ∀ x ∈ interval, ∀ y ∈ interval, ‖f x-f y‖ ≤ h*B*|x-y|

lemma Tame.reflect (hf : Tame h B f) : Tame h B (fun t => f (1-t)) := by
  have he : ∀ t ∈ interval, 1-t ∈ interval := fun t ht =>
    ⟨by linarith [ht.2],by linarith [ht.1]⟩
  refine ⟨hf.nn,hf.ct.comp (by fun_prop),fun t ht => hf.val _ (he t ht),fun t ht v hv => ?_⟩
  simpa only [sub_sub_sub_cancel_left,abs_sub_comm v t] using hf.lip _ (he t ht) _ (he v hv)

lemma Tame.side (hf : Tame h B f) (hx : 0 ≤ x) (hy : y ≤ 1) (he : x ≤ y) :
    ‖∫ t in x..y, f t‖ ≤ B * (y-x) := by
  rw [← abs_of_nonneg (sub_nonneg.mpr he)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [Set.uIoc_of_le he]
  exact fun t ht => hf.val t ⟨hx.trans ht.1.le,ht.2.trans hy⟩

lemma Tame.cell (hf : Tame h B f) (hx : 0 ≤ x) (hy : y ≤ 1) (he : x ≤ y)
    (hh : 0 < h) :
    ‖(y-x) • f x - ∫ t in x..y, f t‖ ≤ h*B*(y-x)*(y-x) := by
  rw [← intervalIntegral.integral_const,
    ← intervalIntegral.integral_sub intervalIntegrable_const (hf.ct.intervalIntegrable _ _)]
  have hn := hf.nn
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := h*B*(y-x)) ?_).trans_eq
  · rw [abs_of_nonneg (sub_nonneg.mpr he)]
  rw [Set.uIoc_of_le he]
  intro t ht
  have hb := hf.lip x ⟨hx,he.trans hy⟩ t ⟨hx.trans ht.1.le,ht.2.trans hy⟩
  exact hb.trans (mul_le_mul_of_nonneg_left (abs_le.mpr
    ⟨by linarith [ht.2],by linarith [ht.1]⟩) (by positivity))

lemma Tame.knot (hf : Tame h B f) (i : ℕ) (hx : 0 ≤ Osc.knot h i)
    (hy : Osc.knot h (i+1) ≤ 1) (hh : 0 < h) (hi : h ≤ oddAt i) :
    ‖(2/(oddAt i:ℝ)/h) • f (Osc.knot h i) - ∫ t in Osc.knot h i..Osc.knot h (i+1), f t‖ ≤
    (4*B/h)*(Osc.knot h (i+1)-Osc.knot h i) := by
  let x := Osc.knot h i
  let y := Osc.knot h (i+1)
  obtain ⟨hn,ha,hb⟩ := knot_weight hh i hi
  have ht : x ≤ y := sub_nonneg.mp hn
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((y-x) • f x) _).trans
  rw [← sub_smul,norm_smul,Real.norm_eq_abs]
  apply (add_le_add (mul_le_mul hb (hf.val x ⟨hx,ht.trans hy⟩) (norm_nonneg _) (by positivity))
    (hf.cell hx hy ht hh)).trans
  have hc := mul_le_mul_of_nonneg_right ha (mul_nonneg hf.nn hn)
  dsimp [x,y] at *
  simp only [div_eq_mul_inv] at hc ⊢
  linarith only [hc]
end Osc
end
end PartQuad

section PartRiemann
noncomputable section
namespace Osc.Grid
open Finset MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {K : ℕ} (g : Grid K) {f : ℝ → E} {B : ℝ}

lemma lower : 0 ≤ knot (Real.log K) g.m := div_nonneg (ln_nonneg _) g.logpos.le
lemma upper : knot (Real.log K) g.n ≤ 1 := (div_le_iff₀ g.logpos).mpr (by
  rw [one_mul];exact g.ln_top)

lemma segment (hf : Tame (Real.log K) B f) :
    ‖(∑ r ∈ g.body, (2/(r:ℝ)/Real.log K) • f (loc (Real.log K) r)) -
      ∫ t in knot (Real.log K) g.m..knot (Real.log K) g.n, f t‖ ≤ 4*B/Real.log K := by
  let a := knot (Real.log K)
  have hq := intervalIntegral.sum_integral_adjacent_intervals_Ico (a := a) (μ := volume)
    g.ordered (fun i _ => hf.ct.intervalIntegrable _ _)
  rw [body,sum_image oddAt_strict.injective.injOn,← hq, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have he : (∑ i ∈ Ico g.m g.n, (a (i+1)-a i)) = a g.n-a g.m := by
    rw [sum_Ico_eq_sub _ g.ordered,sum_range_sub,sum_range_sub]
    abel
  have hm := knot_mono g.logpos
  calc
    _ ≤ ∑ i ∈ Ico g.m g.n, 4*B/Real.log K*(a (i+1)-a i) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hl,hu⟩ := mem_Ico.mp hi
      exact hf.knot i (g.lower.trans (hm hl)) ((hm hu).trans g.upper) g.logpos
        (g.room.trans (Nat.cast_le.mpr (oddAt_strict.monotone hl)))
    _ ≤ _ := by
      rw [← mul_sum,he]
      have hi : a g.n - a g.m ≤ 1 := by unfold a;linarith [g.lower,g.upper]
      exact mul_le_of_le_one_right (by have := hf.nn;have := g.logpos;positivity) hi

lemma debt_eq :
    g.debt / Real.log K = 4 / Real.log K + knot (Real.log K) g.m + (1-knot (Real.log K) g.n) := by
  rw [debt,add_div,add_div,sub_div,div_self g.logpos.ne'];rfl

lemma tariff (hf : Tame (Real.log K) B f) :
    ‖(∑ r ∈ g.body, (2/(r:ℝ)/Real.log K) • f (loc (Real.log K) r)) -
      ∫ t in (0:ℝ)..1, f t‖ ≤ g.debt / Real.log K * B := by
  let a := knot (Real.log K) g.m
  let b := knot (Real.log K) g.n
  have hh : a ≤ b := knot_mono g.logpos g.ordered
  have ht : (∫ t in (0:ℝ)..1, f t) =
      ((∫ t in 0..a, f t)+(∫ t in a..b, f t))+(∫ t in b..1, f t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hf.ct.intervalIntegrable _ _)
      (hf.ct.intervalIntegrable _ _),intervalIntegral.integral_add_adjacent_intervals
      (hf.ct.intervalIntegrable _ _) (hf.ct.intervalIntegrable _ _)]
  have hs := hf.side le_rfl (hh.trans g.upper) g.lower
  have hu := hf.side (g.lower.trans hh) le_rfl g.upper
  rw [ht,g.debt_eq]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (∫ t in a..b, f t) _).trans
  have he : ∀ x y z : E, ‖y-(x+y+z)‖ ≤ ‖x‖+‖z‖ := fun x y z => by
    rw [show y-(x+y+z)=-(x+z) by abel,norm_neg];exact norm_add_le _ _
  exact (add_le_add (g.segment hf) ((he _ _ _).trans (add_le_add hs hu))).trans_eq (by ring)

lemma quadrature (hf : Tame (Real.log K) B f) :
    ‖(∑ r ∈ g.body, ((r*Real.log K:ℝ)⁻¹) • f (freq (Real.log K) r)) -
      (1/2:ℝ) • ∫ t in interval, f t‖ ≤ g.debt / Real.log K * B := by
  have ht := g.tariff hf.reflect
  simp only [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero] at ht
  have he := mul_le_mul_of_nonneg_left ht (norm_nonneg (1/2:ℝ))
  rw [← norm_smul,smul_sub,smul_sum] at he
  rw [interval,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  have hh (r : ℕ) (z : E) : (1/2:ℝ) • ((2/(r:ℝ)/Real.log K) • z) =
      (r*Real.log K:ℝ)⁻¹ • z := by rw [smul_smul];congr 1;ring
  simp only [hh] at he
  exact he.trans (mul_le_of_le_one_left ((norm_nonneg _).trans ht) (by norm_num))
end Osc.Grid
end
end PartRiemann

section PartEdges
noncomputable section
namespace Osc.Grid
open Finset
variable {K r : ℕ} (g : Grid K)

lemma left_cost : ∑ r ∈ g.left, (r:ℝ)⁻¹ ≤ g.debt := by
  have hs : g.left ⊆ Icc 1 (oddAt g.m) := by
    intro r hr
    exact mem_Icc.mpr ⟨(axes_mem.mp (g.left_sub hr)).1.le,(mem_filter.mp hr).2.le⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (by intros;positivity)).trans
  exact (harmonic_upper _).trans (by unfold debt;linarith [g.ln_top])

lemma right_cost : ∑ r ∈ g.right, (r:ℝ)⁻¹ ≤ g.debt := by
  let s := Icc 1 (2*g.n)
  have hd : Disjoint s g.right := by
    rw [disjoint_left]
    intro i hi hr
    exact not_lt_of_ge (mem_filter.mp hr).2 (Nat.lt_succ_iff.mpr (mem_Icc.mp hi).2)
  have hs : s ∪ g.right ⊆ Icc 1 K := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact mem_Icc.mpr ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2.trans ((Nat.le_succ _).trans g.stop)⟩
    exact mem_Icc.mpr ⟨(axes_mem.mp (g.right_sub h)).1.le,(axes_mem.mp (g.right_sub h)).2.1⟩
  have he := (sum_le_sum_of_subset_of_nonneg hs (f := fun r : ℕ => (r:ℝ)⁻¹)
    (fun r _ _ => inv_nonneg.mpr (Nat.cast_nonneg r))).trans (harmonic_upper K)
  rw [sum_union hd] at he
  have hh : Real.log (oddAt g.n) ≤ ∑ r ∈ s, (r:ℝ)⁻¹ := by
    simpa only [s,oddAt,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
      log_add_one_le_harmonic (2*g.n)
  unfold debt;linarith [ln_nonneg g.m]

lemma body_cost : ∑ r ∈ g.body, (r:ℝ)⁻¹ ≤ 2*Real.log K := by
  have hs : g.body ⊆ Icc 1 K := g.body_sub.trans (axes_sub.trans (filter_subset _ _))
  apply (sum_le_sum_of_subset_of_nonneg hs (by intros;positivity)).trans
  exact (harmonic_upper K).trans (by linarith [g.log])

include g in
lemma freq_mem (hr : 1 ≤ r) (hu : r ≤ K) : freq (Real.log K) r ∈ interval := by
  have hk := g.logpos
  have hn : (1:ℝ) ≤ r := by exact_mod_cast hr
  have ha := Real.log_le_log (by linarith : (0:ℝ) < r) (Nat.cast_le.mpr hu)
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ hk).mpr (by simpa)),
    sub_le_self _ (div_nonneg (Real.log_nonneg hn) hk.le)⟩

lemma right_freq (hr : r ∈ g.right) : freq (Real.log K) r ≤ g.debt/Real.log K := by
  have ha := Real.log_le_log (Nat.cast_pos.mpr (oddAt_pos _)) (Nat.cast_le.mpr (mem_filter.mp hr).2)
  unfold freq loc debt
  rw [← div_self g.logpos.ne',← sub_div]
  apply div_le_div_of_nonneg_right _ g.logpos.le
  linarith [ln_nonneg g.m]

lemma shift {a : ℕ} (hr : 0 < r) :
    freq (Real.log K) (r*2^a) = freq (Real.log K) r - a*Real.log 2/Real.log K := by
  unfold freq loc
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.log_mul (by positivity) (by positivity),
    Real.log_pow,add_div,sub_add_eq_sub_sub]
end Osc.Grid
end
end PartEdges

section PartDyad
noncomputable section
namespace Osc
open Complex Finset

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K r : ℕ} {u d B : ℝ} {F : ℝ → E}

def spread (K r : ℕ) (u d : ℝ) (F : ℝ → E) :=
  ∑ a ∈ powers K r, mix u d a • F (freq (Real.log K) (r*2^a))

lemma Tame.spread_shift (g : Grid K) (u d : ℝ) (hr : 0 < r) (ht : r ≤ K)
    (hf : Tame 1 B F) :
    ‖spread K r u d F - (∑ a ∈ powers K r, mix u d a) • F (freq (Real.log K) r)‖ ≤
      16*B/Real.log K := by
  have hl := g.logpos
  have hb := hf.nn
  rw [spread,sum_smul,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ a ∈ powers K r, (a:ℝ)*(Real.sqrt 2)⁻¹^a * (B/Real.log K) := by
      refine sum_le_sum fun a ha => ?_
      rw [← smul_sub,norm_smul,mix_size]
      have he := hf.lip _ (g.freq_mem (show 1 ≤ r*2^a by change 0 < _;positivity)
        ((powers_mem hr).mp ha)) _ (g.freq_mem hr ht)
      rw [Grid.shift hr,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg
        (by have : 0 ≤ Real.log 2 := by linarith [log2_lo]
            positivity),one_mul] at he
      have hh : (a:ℝ)*Real.log 2/Real.log K ≤ a/Real.log K :=
        div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) log2_hi) hl.le
      rw [Grid.shift hr]
      apply (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hh hb))
        (by positivity : 0 ≤ (Real.sqrt 2)⁻¹^a)).trans_eq
      ring
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (sum_depth _) (by positivity : 0 ≤ B/Real.log K)).trans_eq
        (by ring)

lemma Tame.spread (g : Grid K) (u d : ℝ) (hr : 0 < r) (ht : r*4 ≤ K)
    (hf : Tame 1 B F) :
    ‖Osc.spread K r u d F - coef u d • F (freq (Real.log K) r)‖ ≤
      16*B/Real.log K + 4*(Real.sqrt (K/r:ℝ))⁻¹ * B := by
  have hh : r ≤ K := by omega
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
  refine add_le_add (hf.spread_shift g u d hr hh) ?_
  rw [← sub_smul,norm_smul]
  exact mul_le_mul (mix_tail u d hr ht) (hf.val _ (g.freq_mem hr hh)) (norm_nonneg _) (by positivity)


lemma spread_bound (u d : ℝ) (hB : 0 ≤ B)
    (hf : ∀ a ∈ powers K r, ‖F (freq (Real.log K) (r*2^a))‖ ≤ B) :
    ‖spread K r u d F‖ ≤ 4*B := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ a ∈ powers K r, (Real.sqrt 2)⁻¹ ^ a * B := by
      refine sum_le_sum fun a ha => ?_
      rw [norm_smul,mix_size]; exact mul_le_mul_of_nonneg_left (hf _ ha) (by positivity)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (sum_dyadic _) hB

lemma Tame.top (g : Grid K) (u d : ℝ) (hr : r ∈ g.right) (hf : Tame 1 B F) :
    ‖Osc.spread K r u d F - (∑ a ∈ powers K r, mix u d a) • F 0‖ ≤
      4*(B*(g.debt/Real.log K)) := by
  have hh := g.logpos;have hb := hf.nn; have ht : 0 ≤ g.debt := by linarith [g.debt_large]
  rw [Osc.spread,sum_smul,← sum_sub_distrib]
  simp only [← smul_sub]
  apply spread_bound (F := fun v => F v-F 0) u d (by positivity)
  intro a ha
  have hp : 0 < r := (axes_mem.mp (g.right_sub hr)).1.le
  have h₁ : r*2^a ≤ K := (powers_mem hp).mp ha
  have h₂ := g.freq_mem (show 1 ≤ r*2^a by change 0 < _;positivity) h₁
  have h₃ := hf.lip _ h₂ 0 ⟨le_rfl,zero_le_one⟩
  rw [sub_zero,abs_of_nonneg h₂.1,one_mul] at h₃
  apply h₃.trans
  apply mul_le_mul_of_nonneg_left _ hb
  rw [Grid.shift hp]
  exact (sub_le_self _ (by have : 0 ≤ Real.log 2 := by linarith [log2_lo]
                           positivity)).trans (g.right_freq hr)
end Osc
end
end PartDyad

section PartPlaneG
noncomputable section
namespace Osc
open MeasureTheory Complex
open scoped ComplexConjugate

def gau2 := gau.prod gau
instance gau2_prob : IsProbabilityMeasure gau2 := by unfold gau2;infer_instance

def proj (u : ℝ × ℝ) (z : ℂ) := u.1*z.re + u.2*z.im
def spear (u : ℝ × ℝ) := -I * (u.1:ℂ) - (u.2:ℂ)

lemma proj_le (u : ℝ × ℝ) (z : ℂ) : |proj u z| ≤ 2*‖u‖*‖z‖ := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,two_mul,add_mul]
  exact add_le_add (mul_le_mul (norm_fst_le u) (abs_re_le_norm z) (abs_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le u) (abs_im_le_norm z) (abs_nonneg _) (norm_nonneg _))

lemma spear_le (u : ℝ × ℝ) : ‖spear u‖ ≤ 2*‖u‖ := by
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_neg,norm_I,one_mul,norm_real,norm_real,two_mul]
  exact add_le_add (norm_fst_le u) (norm_snd_le u)

lemma gau2_mom (p : ℕ) : Integrable (fun t => ‖t‖^p) gau2 := by
  refine ((gau_mom p).comp_fst (ν := gau) |>.add ((gau_mom p).comp_snd (μ := gau))).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) p)]
  change (max ‖t.1‖ ‖t.2‖)^p ≤ ‖t.1‖^p + ‖t.2‖^p
  rcases le_total ‖t.1‖ ‖t.2‖ with h|h
  · rw [max_eq_right h];exact le_add_of_nonneg_left (by positivity)
  rw [max_eq_left h];exact le_add_of_nonneg_right (by positivity)

lemma gau2_first (z : ℂ) :
    (∫ u, spear u * cis (proj u z) ∂gau2) = 2*conj z*(Real.exp (-(‖z‖^2)):ℂ) := by
  have hc : Integrable (fun u => ‖u‖) gau2 := by simpa using gau2_mom 1
  let f (u : ℝ × ℝ) := ((u.1:ℂ)*cis (z.re*u.1)) * cis (z.im*u.2)
  let g (u : ℝ × ℝ) := cis (z.re*u.1) * ((u.2:ℂ)*cis (z.im*u.2))
  have hf : Integrable f gau2 := hc.mono' (by unfold f cis;fun_prop)
    (Filter.Eventually.of_forall fun u => by simpa [f,cis_norm] using norm_fst_le u)
  have hg : Integrable g gau2 := hc.mono' (by unfold g cis;fun_prop)
    (Filter.Eventually.of_forall fun u => by simpa [g,cis_norm] using norm_snd_le u)
  have he : (fun u => spear u * cis (proj u z)) = (fun u => -I*f u - g u) := by
    ext1 u
    rw [spear,proj,cis_add,mul_comm u.1,mul_comm u.2]
    unfold f g;ring
  rw [he,integral_sub (hf.const_mul (-I)) hg,integral_const_mul]
  have ea : (∫ u, f u ∂gau2) = (2*z.re*I*(Real.exp (-(z.re^2)):ℂ)) * Real.exp (-(z.im^2)) := by
    rw [← gau_first,← gau_exp]
    exact integral_prod_mul (μ := gau) (ν := gau) (fun a : ℝ => (a:ℂ)*cis (z.re*a)) (fun b => cis (z.im*b))
  have eb : (∫ u, g u ∂gau2) = (Real.exp (-(z.re^2)):ℂ) * (2*z.im*I*(Real.exp (-(z.im^2)):ℂ)) := by
    rw [← gau_first,← gau_exp]
    exact integral_prod_mul (μ := gau) (ν := gau) (fun a => cis (z.re*a)) (fun b : ℝ => (b:ℂ)*cis (z.im*b))
  rw [ea,eb,← normSq_eq_norm_sq,normSq_apply,← sq,← sq,neg_add,Real.exp_add,ofReal_mul,
    show conj z = (z.re:ℂ) - z.im*I by apply Complex.ext <;> simp]
  ring_nf
  simp
end Osc
end
end PartPlaneG
