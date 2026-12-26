import Conjectures.TriangleLogSaving.Am15.Z01Digits

section PartGrid
noncomputable section
namespace Many
open Finset

structure Grid (K : ℕ) where
  Q : ℕ
  lo : 2 ≤ Q
  m : ℕ
  n : ℕ
  start : 1 ≤ m
  ordered : m ≤ n
  stop : point Q n ≤ K
  room : step Q * Real.log K ≤ point Q m
  log : 1 ≤ Real.log K
  full : 4 ≤ Real.log K

namespace Grid
variable {K : ℕ} (g : Grid K)
def body := (axes g.Q K).filter fun r => point g.Q g.m ≤ r ∧ r < point g.Q g.n
def left := (axes g.Q K).filter (fun r => r < point g.Q g.m)
def right := (axes g.Q K).filter (fun r => point g.Q g.n ≤ r)
def debt := 4 + Real.log (point g.Q g.m) + (Real.log K - Real.log (point g.Q g.n))

lemma size : point g.Q g.m ≤ point g.Q g.n := (point_strict g.Q).monotone g.ordered
include g in
lemma logpos : 0 < Real.log K := zero_lt_one.trans_le g.log
lemma ln_nonneg (i : ℕ) : 0 ≤ Real.log (point g.Q i) :=
  Real.log_nonneg (by exact_mod_cast (show 1 ≤ point g.Q i from point_pos g.Q i))
lemma ln_top : Real.log (point g.Q g.n) ≤ Real.log K :=
  Real.log_le_log (Nat.cast_pos.mpr (point_pos _ _)) (Nat.cast_le.mpr g.stop)
lemma debt_large : 4 ≤ g.debt := by
  unfold debt
  linarith [g.ln_nonneg g.m,g.ln_top]

lemma body_mem {r : ℕ} : r ∈ g.body ↔ point g.Q g.m ≤ r ∧ r < point g.Q g.n ∧ PrimeRows.free g.Q r := by
  rw [body,mem_filter,axes_mem]
  have he : 1 < point g.Q g.m := point_strict g.Q g.start
  have hs := g.stop
  refine ⟨fun h => ⟨h.2.1,h.2.2,h.1.2.2⟩,fun h => ⟨⟨he.trans_le h.1,h.2.1.le.trans hs,h.2.2⟩,h.1,h.2.1⟩⟩

lemma body_sub : g.body ⊆ axes g.Q K := filter_subset _ _

lemma left_sub : g.left ⊆ axes g.Q K := filter_subset _ _
lemma right_sub : g.right ⊆ axes g.Q K := filter_subset _ _

lemma split {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    (∑ r ∈ axes g.Q K, f r) =
    (∑ r ∈ g.left, f r)+(∑ r ∈ g.right, f r)+(∑ r ∈ g.body, f r) := by
  rw [← sum_union,← sum_union]
  · refine sum_congr ?_ (fun _ _ => rfl)
    ext1 r
    rw [mem_union,mem_union,body_mem,left,right,mem_filter,mem_filter]
    constructor
    · intro hr
      have := (axes_mem.mp hr).2.2
      by_cases hm : r < point g.Q g.m
      · exact Or.inl (Or.inl ⟨hr,hm⟩)
      by_cases hn : point g.Q g.n ≤ r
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
end Many
end
end PartGrid

section PartBlocks
noncomputable section
namespace Many.Grid
open Finset
variable {K : ℕ} (g : Grid K)

lemma body_sum {E : Type} [AddCommMonoid E] (f : ℕ → E) :
    ∑ r ∈ g.body, f r = ∑ a ∈ block g.Q, ∑ i ∈ Ico g.m g.n, f (step g.Q*i+a) := by
  let q := g.Q
  let h := fun r => (r-1)/step q
  let F := fun p : ℕ × ℕ => f (step q*p.2+p.1)
  rw [← sum_product']
  symm
  refine sum_bij (fun p _ => step q*p.2+p.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨a,i⟩ hp
    obtain ⟨ha,hi⟩ := mem_product.mp hp
    obtain ⟨hm,hn⟩ := mem_Ico.mp hi
    obtain ⟨hh,hu⟩ := locate (i := i) ha
    exact (body_mem g).mpr ⟨((point_strict _).monotone hm).trans hh,
      hu.trans_le ((point_strict _).monotone hn),(free_iff _ _ _).mpr (block_mem ha).2.2⟩
  · rintro ⟨a,i⟩ ha ⟨b,j⟩ hb he
    obtain ⟨hl,hu⟩ := locate (i := i) (mem_product.mp ha).1
    obtain ⟨hl',hu'⟩ := locate (i := j) (mem_product.mp hb).1
    change step g.Q*i+a = step g.Q*j+b at he
    rw [he] at hl hu
    have hi := (unique_locate hl hu).symm.trans (unique_locate hl' hu')
    exact Prod.ext (by simpa [hi] using he) hi
  intro r hr
  obtain ⟨hm,hn,hf⟩ := g.body_mem.mp hr
  let i := h r
  let a := r-step q*i
  have hh : 0 < r := (point_pos _ _).trans_le hm
  have hl : step q*i ≤ r-1 := Nat.mul_div_le _ _
  have hu : r-1 < step q*(i+1) := Nat.lt_mul_div_succ _ (step_pos q)
  have ha : step q*i+a = r := Nat.add_sub_of_le (by omega)
  have hm' : point g.Q g.m < point g.Q (i+1) := by
    refine lt_of_le_of_lt hm ?_;change r < point q (i+1);unfold point;omega
  have hn' : point g.Q i < point g.Q g.n := by
    refine lt_of_le_of_lt ?_ hn;change point q i ≤ r;unfold point;omega
  refine ⟨(a,i),mem_product.mpr ⟨roughs_mem.mpr ⟨?_,?_,(free_iff q i a).mp ?_⟩,
    mem_Ico.mpr ⟨Nat.lt_succ_iff.mp ((point_strict _).lt_iff_lt.mp hm'),
      (point_strict _).lt_iff_lt.mp hn'⟩⟩,ha⟩
  · change 1 ≤ a;omega
  · rw [Nat.mul_add,Nat.mul_one] at hu
    change a ≤ step q;omega
  change PrimeRows.free q (step q*i+a);rwa [ha]
end Many.Grid
end
end PartBlocks

section PartSpacing
noncomputable section
namespace Many
open Osc (loc interval Tame)
variable {x y d H z : ℝ} {Q i : ℕ}

lemma spacing (hh : 0 < H) (hx : 0 < x) (hd : 0 < d) (hy : y = x+d) :
    d/y/H ≤ Real.log y/H-Real.log x/H ∧ Real.log y/H-Real.log x/H ≤ d/x/H := by
  have hp : 0 < y := by linarith
  rw [← sub_div]
  constructor
  · apply div_le_div_of_nonneg_right _ hh.le
    have he := Real.log_le_sub_one_of_pos (div_pos hx hp)
    rw [Real.log_div hx.ne' hp.ne',show x/y - 1 = -(d/y) by field_simp;linarith] at he
    linarith
  apply div_le_div_of_nonneg_right _ hh.le
  have he := Real.log_le_sub_one_of_pos (div_pos hp hx)
  rw [Real.log_div hp.ne' hx.ne',show y/x-1=d/x by field_simp;linarith] at he
  exact he

lemma spacing_est (hh : 0 < H) (hx : 0 < x) (hd : 0 < d) (hy : y = x+d)
    (hxz : x ≤ z) (hzy : z ≤ y) (hs : d*H ≤ x) :
    let w := Real.log y/H-Real.log x/H
    0 ≤ w ∧ H*w ≤ 1/H ∧ |d/z/H-w| ≤ 1/H*w := by
  have hp : 0 < y := by linarith
  have hz := hx.trans_le hxz
  obtain ⟨hl,hu⟩ := spacing hh hx hd hy
  have hk : d/x ≤ 1/H := by rw [div_le_div_iff₀ hx hh,one_mul];exact hs
  have h₁ := div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hd.le hx hxz) hh.le
  have h₂ := div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hd.le hz hzy) hh.le
  have he : (1+d/x)*(d/y/H) = d/x/H := by field_simp;linarith
  have ha := mul_le_mul_of_nonneg_right (add_le_add le_rfl hk : 1+d/x ≤ 1+1/H) (by positivity : 0 ≤ d/y/H)
  rw [he,add_mul,one_mul] at ha
  refine ⟨by linarith [show 0 ≤ d/y/H by positivity],?_,?_⟩
  · apply (mul_le_mul_of_nonneg_left hu hh.le).trans
    rwa [mul_div_cancel₀ _ hh.ne']
  rw [abs_le]
  have he := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 1/H)
  constructor <;> linarith

def nodeAt (Q : ℕ) (H : ℝ) (i : ℕ) := loc H (point Q i)
lemma loc_mono (hh : 0 < H) {r s : ℕ} (hr : 1 ≤ r) (hs : r ≤ s) : loc H r ≤ loc H s :=
  div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr hr) (Nat.cast_le.mpr hs)) hh.le
lemma node_mono (Q : ℕ) (hh : 0 < H) : Monotone (nodeAt Q H) :=
  fun i j h => loc_mono hh (point_pos _ _) ((point_strict Q).monotone h)
end Many
end
end PartSpacing

section PartKnot
noncomputable section
namespace Many
open Osc (loc interval Tame)
open MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {x y z H B : ℝ} {Q a : ℕ}

lemma sample (hf : Tame H B f) (hx : 0 ≤ x) (hy : y ≤ 1)
    (hxz : x ≤ z) (hzy : z ≤ y) (hh : 0 < H) :
    ‖(y-x) • f z - ∫ t in x..y, f t‖ ≤ H*B*(y-x)*(y-x) := by
  have he := hxz.trans hzy
  rw [← intervalIntegral.integral_const,
    ← intervalIntegral.integral_sub intervalIntegrable_const (hf.ct.intervalIntegrable _ _)]
  have hn := hf.nn
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := H*B*(y-x)) ?_).trans_eq
  · rw [abs_of_nonneg (sub_nonneg.mpr he)]
  rw [Set.uIoc_of_le he]
  intro t ht
  have hb := hf.lip z ⟨hx.trans hxz,hzy.trans hy⟩ t ⟨hx.trans ht.1.le,ht.2.trans hy⟩
  exact hb.trans (mul_le_mul_of_nonneg_left (abs_le.mpr
    ⟨by linarith [ht.2],by linarith [ht.1]⟩) (by positivity))

lemma sample_block (hf : Tame H B f) (ha : a ∈ block Q) (i : ℕ)
    (hx : 0 ≤ nodeAt Q H i) (hy : nodeAt Q H (i+1) ≤ 1)
    (hh : 0 < H) (hi : step Q*H ≤ point Q i) :
    let r := step Q*i+a
    let x := nodeAt Q H i
    let y := nodeAt Q H (i+1)
    ‖(step Q/(r:ℝ)/H) • f (loc H r) - ∫ t in x..y, f t‖ ≤
      (4*B/H)*(y-x) := by
  let x := nodeAt Q H i
  let y := nodeAt Q H (i+1)
  let r := step Q*i+a
  obtain ⟨hl,hu⟩ := locate (i := i) ha
  have hz : x ≤ loc H r := loc_mono hh (point_pos _ _) hl
  have hw : loc H r ≤ y := loc_mono hh ((point_pos _ _).trans_le hl) hu.le
  have hn : 0 ≤ y-x ∧ H*(y-x) ≤ 1/H ∧ |step Q/(r:ℝ)/H-(y-x)| ≤ 1/H*(y-x) :=
    spacing_est hh (Nat.cast_pos.mpr (point_pos Q i)) (step_pos' _) (point_cast _ _)
      (Nat.cast_le.mpr hl) (Nat.cast_le.mpr hu.le) hi
  obtain ⟨hn,hs,ht⟩ := hn
  dsimp only
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((y-x) • f (loc H r)) _).trans
  rw [← sub_smul,norm_smul,Real.norm_eq_abs]
  apply (add_le_add (mul_le_mul ht (hf.val _ ⟨hx.trans hz,hw.trans hy⟩) (norm_nonneg _) (by positivity))
    (sample hf hx hy hz hw hh)).trans
  have hc := mul_le_mul_of_nonneg_right hs (mul_nonneg hf.nn hn)
  have hd := mul_nonneg (one_div_nonneg.mpr hh.le) (mul_nonneg hf.nn hn)
  change _ ≤ 4*B/H*(y-x)
  simp only [div_eq_mul_inv] at hc hd ⊢
  linarith only [hc,hd]
end Many
end
end PartKnot

section PartSegment
noncomputable section
namespace Many.Grid
open Osc (loc Tame)
open Finset MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {K : ℕ} (g : Grid K) {f : ℝ → E} {B : ℝ}

lemma lower : 0 ≤ nodeAt g.Q (Real.log K) g.m := div_nonneg (g.ln_nonneg _) g.logpos.le
lemma upper : nodeAt g.Q (Real.log K) g.n ≤ 1 := (div_le_iff₀ g.logpos).mpr (by
  rw [one_mul];exact g.ln_top)

lemma segment {u : ℕ} (hu : u ∈ block g.Q) (hf : Tame (Real.log K) B f) :
    ‖(∑ i ∈ Ico g.m g.n, (step g.Q/((step g.Q*i+u:ℕ):ℝ)/Real.log K) • f (loc (Real.log K) (step g.Q*i+u))) -
      ∫ t in nodeAt g.Q (Real.log K) g.m..nodeAt g.Q (Real.log K) g.n, f t‖ ≤ 4*B/Real.log K := by
  let a := nodeAt g.Q (Real.log K)
  have hq := intervalIntegral.sum_integral_adjacent_intervals_Ico (a := a) (μ := volume)
    g.ordered (fun i _ => hf.ct.intervalIntegrable _ _)
  rw [← hq, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have he : (∑ i ∈ Ico g.m g.n, (a (i+1)-a i)) = a g.n-a g.m := by
    rw [sum_Ico_eq_sub _ g.ordered,sum_range_sub,sum_range_sub]
    abel
  have hm := node_mono g.Q g.logpos
  calc
    _ ≤ ∑ i ∈ Ico g.m g.n, 4*B/Real.log K*(a (i+1)-a i) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hl,hi'⟩ := mem_Ico.mp hi
      exact sample_block hf hu i (g.lower.trans (hm hl)) ((hm hi').trans g.upper) g.logpos
        (g.room.trans (Nat.cast_le.mpr ((point_strict g.Q).monotone hl)))
    _ ≤ _ := by
      rw [← mul_sum,he]
      have hi : a g.n - a g.m ≤ 1 := by unfold a;linarith [g.lower,g.upper]
      exact mul_le_of_le_one_right (by have := hf.nn;have := g.logpos;positivity) hi

lemma debt_eq :
    g.debt / Real.log K = 4 / Real.log K + nodeAt g.Q (Real.log K) g.m + (1-nodeAt g.Q (Real.log K) g.n) := by
  rw [debt,add_div,add_div,sub_div,div_self g.logpos.ne'];rfl

lemma tariff {u : ℕ} (hu : u ∈ block g.Q) (hf : Tame (Real.log K) B f) :
    ‖(∑ i ∈ Ico g.m g.n, (step g.Q/((step g.Q*i+u:ℕ):ℝ)/Real.log K) • f (loc (Real.log K) (step g.Q*i+u))) -
      ∫ t in (0:ℝ)..1, f t‖ ≤ g.debt / Real.log K * B := by
  let a := nodeAt g.Q (Real.log K) g.m
  let b := nodeAt g.Q (Real.log K) g.n
  have hh : a ≤ b := node_mono g.Q g.logpos g.ordered
  have ht : (∫ t in (0:ℝ)..1, f t) =
      ((∫ t in 0..a, f t)+(∫ t in a..b, f t))+(∫ t in b..1, f t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hf.ct.intervalIntegrable _ _)
      (hf.ct.intervalIntegrable _ _),intervalIntegral.integral_add_adjacent_intervals
      (hf.ct.intervalIntegrable _ _) (hf.ct.intervalIntegrable _ _)]
  have hs := hf.side le_rfl (hh.trans g.upper) g.lower
  have hupper := hf.side (g.lower.trans hh) le_rfl g.upper
  rw [ht,g.debt_eq]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (∫ t in a..b, f t) _).trans
  have he : ∀ x y z : E, ‖y-(x+y+z)‖ ≤ ‖x‖+‖z‖ := fun x y z => by
    rw [show y-(x+y+z)=-(x+z) by abel,norm_neg];exact norm_add_le _ _
  exact (add_le_add (g.segment hu hf) ((he _ _ _).trans (add_le_add hs hupper))).trans_eq (by ring)
end Many.Grid
end
end PartSegment

section PartDensity
noncomputable section
namespace Many.Grid
open MeasureTheory Finset
open Osc (loc freq interval Tame)
variable {K : ℕ} (g : Grid K)

def factor := (step g.Q:ℝ)/(2*(block g.Q).card)
def scale := Real.sqrt g.factor
def mass (r : ℕ) := g.factor*(r*Real.log K:ℝ)⁻¹

lemma factor_pos : 0 < g.factor := div_pos (step_pos' _) (by have := block_pos g.Q;positivity)
lemma factor_le : g.factor ≤ step g.Q := by
  have hu : (1:ℝ) ≤ (block g.Q).card := by exact_mod_cast card_pos.mpr (block_nonempty g.Q)
  exact div_le_self (by positivity) (by linarith)
lemma scale_pos : 0 < g.scale := Real.sqrt_pos_of_pos g.factor_pos
lemma scale_sq : g.scale^2 = g.factor := Real.sq_sqrt g.factor_pos.le
lemma scale_le : g.scale ≤ step g.Q := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, g.factor_le.trans (by nlinarith [step_real g.Q])⟩
lemma mass_nn (r : ℕ) : 0 ≤ g.mass r :=
  mul_nonneg g.factor_pos.le (by have := g.logpos;positivity)
lemma mass_small (r : ℕ) : g.mass r ≤ g.factor*(r:ℝ)⁻¹ := by
  rw [mass,mul_inv,mul_comm (r:ℝ)⁻¹]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ g.log)) g.factor_pos.le

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def stripe (f : ℕ → E) (u : ℕ) :=
  ∑ i ∈ Ico g.m g.n, (step g.Q/((step g.Q*i+u:ℕ):ℝ)/Real.log K) • f (step g.Q*i+u)
def comb (f : ℕ → E) := ∑ r ∈ g.body, g.mass r • f r

lemma combine_stripes (f : ℕ → E) (v : E) {B : ℝ}
    (hf : ∀ a ∈ block g.Q, ‖g.stripe f a - v‖ ≤ B) :
    ‖g.comb f - (1/2:ℝ) • v‖ ≤ B/2 := by
  let M := ((block g.Q).card:ℝ)
  let D := 1/(2*M)
  have hp : 0 < M := block_pos _
  have h₁ : g.comb f = D • ∑ a ∈ block g.Q, g.stripe f a := by
    rw [comb,g.body_sum,smul_sum]
    apply sum_congr rfl
    intro u _
    rw [stripe,smul_sum]
    apply sum_congr rfl
    intro i _
    rw [smul_smul]
    congr 1
    unfold mass factor D M
    ring
  have h₂ : (1/2:ℝ) • v = D • ∑ _ ∈ block g.Q, v := by
    rw [sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    change _ = (D*M) • v
    rw [show D*M = 1/2 by unfold D;field_simp]
  rw [h₁,h₂,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ D by unfold D;positivity),
    ← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum hf))
    (by unfold D;positivity : 0 ≤ D)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  change D*(M*B) = _
  unfold D;field_simp
end Many.Grid
end
end PartDensity

section PartQuad
noncomputable section
namespace Many.Grid
open Finset MeasureTheory
open Osc (loc freq interval Tame)
variable {K : ℕ} (g : Grid K)

lemma mass_sum : ∑ r ∈ g.body, g.mass r ≤ 2 := by
  have ht : Tame (Real.log K) 1 (fun _ => (1:ℝ)) := by
    refine ⟨by norm_num,continuous_const,fun _ _ => by simp,fun _ _ _ _ => ?_⟩
    rw [sub_self,norm_zero];have := g.logpos;positivity
  have he : ‖g.comb (fun _ => (1:ℝ)) - (1/2:ℝ) • 0‖ ≤ 2/2 := by
    refine g.combine_stripes _ _ (fun a ha => ?_)
    rw [sub_zero]
    apply (norm_le_norm_sub_add _ _).trans
    have hm := node_mono g.Q g.logpos g.ordered
    have hu := ht.side g.lower g.upper hm
    have hx := g.segment ha ht
    apply (add_le_add hx hu).trans
    have hb : 4*1/Real.log K ≤ 1 := (div_le_iff₀ g.logpos).mpr (by linarith [g.full])
    linarith [g.lower,g.upper]
  simp only [comb,smul_eq_mul,mul_one,mul_zero,sub_zero,Real.norm_eq_abs] at he
  linarith only [he,le_abs_self (∑ r ∈ g.body, g.mass r)]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {B : ℝ} {f : ℝ → E}

lemma quadrature (hf : Tame (Real.log K) B f) :
    ‖g.comb (fun r => f (freq (Real.log K) r)) - (1/2:ℝ) • ∫ t in interval, f t‖ ≤
      g.debt/Real.log K * B := by
  rw [interval,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  have hn : 0 ≤ g.debt/Real.log K*B :=
    mul_nonneg (div_nonneg (by linarith [g.debt_large]) g.logpos.le) hf.nn
  apply le_trans _ (half_le_self hn)
  refine g.combine_stripes _ _ (fun a ha => ?_)
  have ht := g.tariff ha hf.reflect
  simp only [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero] at ht
  exact ht
end Many.Grid
end
end PartQuad
