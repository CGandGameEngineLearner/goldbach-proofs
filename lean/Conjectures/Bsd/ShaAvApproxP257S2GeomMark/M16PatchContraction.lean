import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M15PktProof

-- Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
-- Ultrametric Hensel lemma for near-diagonal systems (S2_GeomMark Layer 4/5).

noncomputable section
namespace Conjectures.Bsd.ShaAvApproxP257S2GeomMark

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvApproxBaseV1

namespace PatchC

private lemma ultra_eq_of_sub_lt {w : World} [Ultra w.v] {a b : ℂ} (h : w.v (a - b) < w.v b) :
    w.v a = w.v b := by
  apply le_antisymm
  · have : w.v a = w.v ((a - b) + b) := by congr 1; ring
    rw [this]; exact (PktWorld.ultra_add (a - b) b).trans (max_le h.le le_rfl)
  · by_contra hc
    have h2 : w.v b < w.v b := by
      calc w.v b = w.v (a - (a - b)) := by congr 1; ring
        _ ≤ max (w.v a) (w.v (a - b)) := PktWorld.ultra_sub a (a - b)
        _ < w.v b := max_lt (lt_of_not_ge hc) h
    exact h2.false

private lemma ultra_eq_one_of_sub_lt_one {w : World} [Ultra w.v] {a : ℂ} (h : w.v (a - 1) < 1) :
    w.v a = 1 := by
  simpa using ultra_eq_of_sub_lt (w := w) (b := 1) (by simpa using h)

private lemma ultra_add_le_one {w : World} [Ultra w.v] {a b : ℂ} (ha : w.v a ≤ 1) (hb : w.v b ≤ 1) :
    w.v (a + b) ≤ 1 := (PktWorld.ultra_add a b).trans (max_le ha hb)

private lemma ultra_sub_lt_one {w : World} [Ultra w.v] {a b : ℂ} (ha : w.v a < 1) (hb : w.v b < 1) :
    w.v (a + b) < 1 := (PktWorld.ultra_add a b).trans_lt (max_lt ha hb)

section Root
open Polynomial
variable {w : World} [Ultra w.v] {n : ℕ}

private theorem grid_card (hn : 0 < n) {c : ℂ} (hc : c ≠ 0) :
    (nthRootsFinset n c).card = n := by
  have hd := nodup_roots (separable_X_pow_sub_C c (Nat.cast_ne_zero.mpr hn.ne') hc)
  rw [nthRootsFinset_def, nthRoots, Multiset.toFinset_card_of_nodup hd,
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_X_pow_sub_C]

private def branch (w : World) (n : ℕ) (x : ℂ) : ℂ :=
  Classical.epsilon fun y => y ^ n = x ∧ w.v (y - 1) < 1

private theorem branch_spec (hn : 0 < n) {x : ℂ} (hx : w.v (x - 1) < 1) :
    branch w n x ^ n = x ∧ w.v (branch w n x - 1) < 1 := by
  suffices ∃ y : ℂ, y ^ n = x ∧ w.v (y - 1) < 1 from Classical.epsilon_spec this
  by_contra! H
  apply ((w.v.map_sub _ _).trans_lt hx).not_ge
  have h := (IsAlgClosed.splits (X ^ n - C x)).eval_eq_prod_roots 1
  rw [eval_sub, eval_pow, eval_X, one_pow, eval_C,
    (monic_X_pow_sub_C x hn.ne').leadingCoeff, one_mul,
    Finset.prod_multiset_map_count] at h
  rw [h, map_prod]
  refine Finset.one_le_prod₀ fun y hy => ?_
  have := H y ((mem_nthRoots hn).mp (Multiset.mem_toFinset.mp hy))
  rw [map_pow, w.v.map_sub]
  exact one_le_pow₀ this

private theorem pow_distance (hn : 0 < n) (hu : w.v (n : ℂ) = 1)
    {x y : ℂ} (hx : w.v (x - 1) < 1) (hy : w.v (y - 1) < 1) :
    w.v (x ^ n - y ^ n) = w.v (x - y) := by
  have mul {a b : ℂ} (ha : w.v (a - 1) < 1) (hb : w.v (b - 1) < 1) :
      w.v (a * b - 1) < 1 := by
    rw [show a * b - 1 = (a - 1) * b + (b - 1) by ring]
    have hb1 : w.v b = 1 := ultra_eq_one_of_sub_lt_one hb
    refine ultra_sub_lt_one ?_ hb
    rw [map_mul, hb1, mul_one]; exact ha
  have pow {a : ℂ} (ha : w.v (a - 1) < 1) (k : ℕ) : w.v (a ^ k - 1) < 1 := by
    induction k with
    | zero => simp
    | succ _ ih => rw [pow_succ]; exact mul ih ha
  let f i := x ^ i * y ^ (n - 1 - i)
  have h : w.v (∑ i ∈ Finset.range n, (f i - 1)) < 1 :=
    (Ultra.na (v := w.v)).apply_sum_le_sup (Finset.nonempty_range_iff.mpr hn.ne') |>.trans_lt
      ((Finset.sup'_lt_iff ..).mpr fun _ _ => mul (pow hx _) (pow hy _))
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one] at h
  have hsum : w.v (∑ i ∈ Finset.range n, f i) = 1 := by
    have : w.v ((∑ i ∈ Finset.range n, f i) - (n : ℂ)) < w.v (n : ℂ) := by rwa [hu]
    rw [ultra_eq_of_sub_lt this, hu]
  rw [← geom_sum₂_mul, map_mul, hsum, one_mul]

end Root

private theorem fixed_padic {ι : Type*} [Fintype ι] (q : ℕ) [Fact q.Prime] (e : ℂ ≃+* PadicComplex q)
    (v : AbsoluteValue ℂ ℝ) (hv : ∀ z, v z = ‖e z‖)
    (f : (ι → ℂ) → ι → ℂ) (hmap : ∀ x, (∀ i, v (x i) ≤ 1) → ∀ i, v (f x i) ≤ 1)
    {K : ℝ} (hK : 0 ≤ K) (hK' : K < 1)
    (hlip : ∀ x y, (∀ i, v (x i) ≤ 1) → (∀ i, v (y i) ≤ 1) →
      ∀ d, 0 ≤ d → (∀ i, v (x i - y i) ≤ d) → ∀ i, v (f x i - f y i) ≤ K * d) :
    ∃! x, (∀ i, v (x i) ≤ 1) ∧ f x = x := by
  let B := Metric.closedBall (0 : ι → PadicComplex q) 1
  letI : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  letI : Nonempty B := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  let E : (ι → ℂ) ≃ (ι → PadicComplex q) := Equiv.piCongrRight (fun _ => e.toEquiv)
  have mem x : E x ∈ B ↔ ∀ i, v (x i) ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    exact forall_congr' fun i => by rw [hv]; rfl
  have inv (x : B) := (mem (E.symm x.val)).mp (by simp)
  have edist x y {d : ℝ} (hd : 0 ≤ d) : dist (E x) (E y) ≤ d ↔ ∀ i, v (x i - y i) ≤ d := by
    rw [dist_pi_le_iff hd]
    exact forall_congr' fun i => by rw [dist_eq_norm, hv, map_sub]; rfl
  let g (x : B) : B := ⟨E (f (E.symm x.val)), (mem _).mpr (hmap _ (inv x))⟩
  have hg : ContractingWith ⟨K, hK⟩ g := by
    refine ⟨hK', LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    apply (edist _ _ (mul_nonneg hK dist_nonneg)).mpr
    exact hlip _ _ (inv x) (inv y) _ dist_nonneg ((edist _ _ dist_nonneg).mp
      (by rw [E.apply_symm_apply, E.apply_symm_apply]; exact le_rfl))
  let t := ContractingWith.fixedPoint g hg
  refine ⟨E.symm t.val, ⟨inv t, E.injective ?_⟩, ?_⟩
  · rw [E.apply_symm_apply]
    exact congrArg Subtype.val hg.fixedPoint_isFixedPt
  · rintro x ⟨hx, hfx⟩
    apply E.injective
    rw [E.apply_symm_apply]
    let z : B := ⟨E x, (mem _).mpr hx⟩
    have : g z = z := Subtype.ext (by change E (f (E.symm (E x))) = E x; rw [E.symm_apply_apply, hfx])
    exact congrArg Subtype.val (hg.fixedPoint_unique this)

private theorem fixed {ι : Type*} [Fintype ι] (w : World) [Ultra w.v]
    (f : (ι → ℂ) → ι → ℂ) (hmap : ∀ x, (∀ i, w.v (x i) ≤ 1) → ∀ i, w.v (f x i) ≤ 1)
    {K : ℝ} (hK : 0 ≤ K) (hK' : K < 1)
    (hlip : ∀ x y, (∀ i, w.v (x i) ≤ 1) → (∀ i, w.v (y i) ≤ 1) →
      ∀ d, 0 ≤ d → (∀ i, w.v (x i - y i) ≤ d) → ∀ i, w.v (f x i - f y i) ≤ K * d) :
    ∃! x, (∀ i, w.v (x i) ≤ 1) ∧ f x = x := by
  cases w with
  | inf g => exact (PktWorld.not_ultra_inf g inferInstance).elim
  | @fin p e => exact @fixed_padic ι _ p.val ⟨p.property⟩ e (World.fin e).v (fun _ => rfl) f hmap K hK hK' hlip

def error {ι : Type*} (n : ι → ℕ) (c : ℂ) (f : ι → (ι → ℂ) → ℂ) (i : ι) (x : ι → ℂ) :=
  f i x - ((x i) ^ n i - c)

structure NearDiagonal {ι : Type*} (w : World) (n : ι → ℕ) (c : ℂ)
    (ρ : ι → ℝ) (f : ι → (ι → ℂ) → ℂ) (B : ℝ) : Prop where
  positive (i) : 0 < n i
  unit (i) : w.v (n i : ℂ) = 1
  small : B < w.v c
  nonneg : 0 ≤ B
  pos (i) : 0 < ρ i
  scale (i) : ρ i ^ n i = w.v c
  bound {x} (hx : ∀ i, w.v (x i) ≤ ρ i) (i) : w.v (error n c f i x) ≤ B
  lip {x y} (hx : ∀ i, w.v (x i) ≤ ρ i) (hy : ∀ i, w.v (y i) ≤ ρ i)
    {d : ℝ} (hd : 0 ≤ d) (h : ∀ i, w.v (x i - y i) ≤ ρ i * d) (i) :
    w.v (error n c f i x - error n c f i y) ≤ B * d

namespace NearDiagonal
variable {ι : Type*} [Fintype ι] {w : World} [Ultra w.v] {n : ι → ℕ} {c : ℂ}
  {ρ : ι → ℝ} {f : ι → (ι → ℂ) → ℂ} {B : ℝ}
  (H : NearDiagonal w n c ρ f B) {x y : ι → ℂ}
include H

theorem cpos : 0 < w.v c := H.nonneg.trans_lt H.small

theorem radius (hx : ∀ i, w.v (x i) ≤ ρ i) (hz : ∀ i, f i x = 0) (i) :
    w.v (x i) = ρ i := by
  have he := (H.bound hx i).trans_lt H.small
  rw [error, hz, zero_sub, w.v.map_neg] at he
  apply (pow_left_inj₀ (w.v.nonneg _) (H.pos i).le (H.positive i).ne').mp
  rw [H.scale, ← map_pow]
  exact ultra_eq_of_sub_lt (a := x i ^ n i) (b := c) he

theorem lower (hx : ∀ i, w.v (x i) ≤ ρ i) (hz : ∀ i, f i x = 0)
    (hy : ∀ i, w.v (y i - x i) < ρ i) (j) :
    ∃ i, w.v c * w.v (y j - x j) ≤ ρ j * w.v (f i y) := by
  have hr := H.radius hx hz
  have hy' i : w.v (y i) ≤ ρ i := by
    have h1 : w.v (y i) = w.v ((y i - x i) + x i) := by congr 1; ring
    rw [h1]; exact (PktWorld.ultra_add _ _).trans (max_le (hy i).le (hr i).le)
  obtain ⟨i, -, hmax⟩ := Finset.univ.exists_max_image
    (fun i => w.v (y i - x i) / ρ i) ⟨j, Finset.mem_univ _⟩
  let d := w.v (y i - x i) / ρ i
  have hd : 0 ≤ d := div_nonneg (w.v.nonneg _) (H.pos i).le
  have h k : w.v (y k - x k) ≤ ρ k * d :=
    (div_le_iff₀' (H.pos k)).mp (hmax k (Finset.mem_univ _))
  have he := H.lip hy' hx hd h i
  have hlead : w.v (y i ^ n i - x i ^ n i) = w.v c * d := by
    have hi : x i ≠ 0 := fun hi =>
      (H.pos i).ne (((w.v.eq_zero.mpr hi).symm).trans (hr i))
    have ha : w.v (y i / x i - 1) < 1 := by
      rw [div_sub_one hi, map_div₀, hr i]
      exact (div_lt_one (H.pos i)).mpr (hy i)
    have hd' := pow_distance (H.positive i) (H.unit i) ha (y := 1) (by simp)
    rw [div_pow, one_pow, div_sub_one (pow_ne_zero _ hi), div_sub_one hi,
      map_div₀, map_div₀, map_pow, hr, H.scale] at hd'
    exact ((div_eq_iff H.cpos.ne').mp hd').trans (mul_comm ..)
  rw [show error n c f i y - error n c f i x = f i y - (y i ^ n i - x i ^ n i) by
    rw [error, error, hz]; ring] at he
  refine ⟨i, ?_⟩
  by_cases hd0 : d = 0
  · have h0 : w.v (y j - x j) = 0 := le_antisymm (by have := h j; rw [hd0, mul_zero] at this; exact this) (w.v.nonneg _)
    rw [h0, mul_zero]; exact mul_nonneg (H.pos j).le (w.v.nonneg _)
  · have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
    have hfy' : w.v (f i y) = w.v c * d := by
      rw [← hlead]
      exact ultra_eq_of_sub_lt (by rw [hlead]; exact he.trans_lt (mul_lt_mul_of_pos_right H.small hdpos))
    rw [hfy', mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h j) H.cpos.le

omit H in
private theorem change_variables
    (U : (ι → ℂ) → ι → ℂ)
    (hU : ∀ x, (∀ i, w.v (x i) ≤ ρ i) → ∀ i, w.v (U x i) = 1)
    {K : ℝ} (hK : 0 ≤ K) (hK' : K < 1)
    (hlip : ∀ x y, (∀ i, w.v (x i) ≤ ρ i) → (∀ i, w.v (y i) ≤ ρ i) →
      ∀ d, 0 ≤ d → (∀ i, w.v (x i - y i) ≤ ρ i * d) → ∀ i, w.v (U x i - U y i) ≤ K * d) :
    Set.BijOn (fun x i => x i / U x i)
      {x | ∀ i, w.v (x i) ≤ ρ i} {x | ∀ i, w.v (x i) ≤ ρ i} := by
  let D : Set (ι → ℂ) := {x | ∀ i, w.v (x i) ≤ ρ i}
  let g (x : ι → ℂ) i := x i / U x i
  have maps : Set.MapsTo g D D := fun x hx i => by
    change w.v (x i / U x i) ≤ ρ i
    rw [map_div₀, hU x hx i, div_one]; exact hx i
  suffices lift : ∀ y ∈ D, ∃! x, x ∈ D ∧ g x = y from
    ⟨maps, fun _ hx _ hx' he => (lift _ (maps hx')).unique ⟨hx, he⟩ ⟨hx', rfl⟩,
      fun y hy => (lift y hy).exists⟩
  intro y hy
  have inD {t} (ht : ∀ i, w.v (t i) ≤ 1) : y * t ∈ D := fun i => by
    rw [Pi.mul_apply, map_mul]
    calc w.v (y i) * w.v (t i) ≤ w.v (y i) * 1 := mul_le_mul_of_nonneg_left (ht i) (w.v.nonneg _)
      _ = w.v (y i) := mul_one _
      _ ≤ ρ i := hy i
  have iff_eq {x} (hx : x ∈ D) : g x = y ↔ x = y * U x := by
    rw [funext_iff, funext_iff]
    exact forall_congr' fun i => div_eq_iff (fun h => by
      have := hU _ hx i; rw [h, map_zero] at this; exact zero_ne_one this)
  obtain ⟨t, ⟨ht, he⟩, uniq⟩ := fixed w (fun t => U (y * t))
    (fun _ ht i => (hU _ (inD ht) i).le) hK hK'
    (fun t s ht hs d hd h => hlip _ _ (inD ht) (inD hs) d hd fun i => by
      rw [Pi.mul_apply, Pi.mul_apply, ← mul_sub, map_mul]
      exact mul_le_mul (hy i) (h i) (w.v.nonneg _) (le_trans (w.v.nonneg _) (hy i)))
  refine ⟨y * t, ⟨inD ht, (iff_eq (inD ht)).mpr (by rw [he])⟩, ?_⟩
  rintro x ⟨hx, he'⟩
  rw [iff_eq hx] at he'
  rw [← uniq (U x) ⟨fun i => (hU _ hx i).le, congrArg U he'.symm⟩]
  exact he'

open Polynomial in
theorem count : {x : ι → ℂ | (∀ i, w.v (x i) ≤ ρ i) ∧ ∀ i, f i x = 0}.ncard = ∏ i, n i := by
  classical
  let D : Set (ι → ℂ) := {x | ∀ i, w.v (x i) ≤ ρ i}
  let U x i := branch w (n i) (1 - error n c f i x / c)
  let g (x : ι → ℂ) i := x i / U x i
  have hc : c ≠ 0 := fun h => H.cpos.ne (w.v.eq_zero.mpr h).symm
  have spec {x} (hx : x ∈ D) (i) :
      U x i ^ n i = 1 - error n c f i x / c ∧ w.v (U x i - 1) < 1 := by
    apply branch_spec (H.positive i)
    rw [sub_sub_cancel_left, w.v.map_neg, map_div₀]
    exact (div_lt_one H.cpos).mpr ((H.bound hx i).trans_lt H.small)
  have unit {x} (hx : x ∈ D) (i) : w.v (U x i) = 1 := ultra_eq_one_of_sub_lt_one (spec hx i).2
  have bij : Set.BijOn g D D := by
    apply change_variables U (fun _ => unit) (div_nonneg H.nonneg H.cpos.le)
      ((div_lt_one H.cpos).mpr H.small)
    intro x y hx hy d hd h i
    rw [← pow_distance (H.positive i) (H.unit i) (spec hx i).2 (spec hy i).2,
      (spec hx i).1, (spec hy i).1, sub_sub_sub_cancel_left, ← sub_div, map_div₀, w.v.map_sub]
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (H.lip hx hy hd h i) H.cpos.le
  let S := Fintype.piFinset (fun i => nthRootsFinset (n i) c)
  have mem y : y ∈ S ↔ ∀ i, y i ^ n i = c :=
    Fintype.mem_piFinset.trans (forall_congr' fun i => mem_nthRootsFinset (H.positive i) c)
  have equiv {x} (hx : x ∈ D) : g x ∈ S ↔ ∀ i, f i x = 0 := by
    rw [mem]
    apply forall_congr'
    intro i
    have hU : U x i ≠ 0 := fun h => zero_ne_one ((w.v.eq_zero.mpr h).symm.trans (unit hx i))
    unfold g
    rw [div_pow, div_eq_iff (pow_ne_zero _ hU), (spec hx i).1, mul_sub, mul_one,
      mul_div_cancel₀ _ hc, error]
    constructor <;> intro h <;> linear_combination h
  have restricted : Set.BijOn g {x | x ∈ D ∧ ∀ i, f i x = 0} (S : Set (ι → ℂ)) := by
    refine ⟨fun x hx => (equiv hx.1).mpr hx.2, bij.injOn.mono fun x hx => hx.1, ?_⟩
    intro y hy
    have hy' : y ∈ D := fun i =>
      le_of_eq ((pow_left_inj₀ (w.v.nonneg _) (H.pos i).le (H.positive i).ne').mp
        (by rw [H.scale, ← map_pow, (mem y).mp hy i]))
    obtain ⟨x, hx, rfl⟩ := bij.surjOn hy'
    exact ⟨x, ⟨hx, (equiv hx).mp hy⟩, rfl⟩
  refine restricted.ncard_eq.trans ((Set.ncard_coe_finset S).trans ?_)
  exact (Fintype.card_piFinset _).trans
    (Finset.prod_congr rfl fun i _ => grid_card (H.positive i) hc)

end NearDiagonal
end PatchC
end Conjectures.Bsd.ShaAvApproxP257S2GeomMark
