import Conjectures.Erdos.P388.Part000
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.ExtremaBasic
section FileExtremaBasic
section
namespace Consecutive.Extrema

open Polynomial Finset

noncomputable section

def poly (a k : ℕ) : ℚ[X] := C (a:ℚ) * ∏ i ∈ Icc 1 k, (X + C (i:ℚ))

def unmatched (f g B : ℚ[X]) : Set ℝ :=
  {u ∈ f.derivative.rootSet ℝ | ∀ v ∈ B.rootSet ℝ, aeval u f ≠ aeval v g}

structure Slope (f g B : ℚ[X]) : Prop where
  ne : B ≠ 0
  dvd : B ∣ g.derivative
  split : (B.map (algebraMap ℚ ℝ)).Splits
  sep : B.Separable
  split_left : (f.derivative.map (algebraMap ℚ ℝ)).Splits
  sep_left : f.derivative.Separable
  slope : f.natDegree * g.natDegree <
    g.natDegree * (unmatched f g B).ncard + f.natDegree * B.natDegree

variable {a k : ℕ}

theorem poly_natDegree (ha : 0 < a) (k : ℕ) : (poly a k).natDegree = k := by
  rw [poly, natDegree_C_mul (by positivity : (a:ℚ) ≠ 0),
    natDegree_prod _ _ (by intro i _; exact X_add_C_ne_zero _)]
  simp only [natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
  omega

theorem aeval_poly_real (a k : ℕ) (x : ℝ) :
    aeval x (poly a k) = (a:ℝ) * ∏ i ∈ Icc 1 k, (x + (i:ℝ)) := by
  simp [poly]

end

end Consecutive.Extrema
end
end FileExtremaBasic

-- Runs.ExtremaNodes
section FileExtremaNodes
section
noncomputable section

namespace Consecutive.Extrema

open Polynomial Finset

variable {a b k l i j : ℕ}

theorem scale (a k : ℕ) (x : ℝ) : aeval x (poly a k) = (a : ℝ) * aeval x (poly 1 k) := by
  simp [aeval_poly_real]

theorem eval_end (a : ℕ) (hi : i ∈ Icc 1 k) : aeval (-(i:ℝ)) (poly a k) = 0 := by
  rw [aeval_poly_real, prod_eq_zero hi (by simp), mul_zero]

theorem eval_gap (ha : 0 < a) (k i : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-(i:ℝ)-1) (-i)) : aeval x (poly a k) ≠ 0 := by
  rw [aeval_poly_real]
  refine mul_ne_zero (by positivity) (prod_ne_zero_iff.mpr ?_)
  intro j _
  rcases le_or_gt j i with hj | hj
  · have : (j:ℝ) ≤ i := by exact_mod_cast hj
    exact ne_of_lt (by linarith [hx.2])
  · have : (i:ℝ)+1 ≤ j := by exact_mod_cast hj
    exact ne_of_gt (by linarith [hx.1])

def Peak (k i : ℕ) (x : ℝ) : Prop :=
  x ∈ Set.Ioo (-(i:ℝ) - 1) (-i) ∧
  IsMaxOn (fun y : ℝ => |aeval y (poly 1 k)|) (Set.Icc (-(i:ℝ)-1) (-i)) x

theorem peak_exists (hi : i ∈ Ico 1 k) : ∃ x : ℝ, Peak k i x := by
  rw [mem_Ico] at hi
  let f : ℝ → ℝ := fun y => |aeval y (poly 1 k)|
  have hf : Continuous f := (poly 1 k).differentiable_aeval.continuous.abs
  have he₁ : f (-(i:ℝ)-1) = 0 := by
    rw [show -(i:ℝ)-1 = -((i+1:ℕ):ℝ) by push_cast; ring]
    exact (congrArg abs <| eval_end 1 (mem_Icc.mpr (by omega : 1 ≤ i+1 ∧ i+1 ≤ k))).trans abs_zero
  have he₂ : f (-i) = 0 := by
    exact (congrArg abs <| eval_end 1 (mem_Icc.mpr (by omega : 1 ≤ i ∧ i ≤ k))).trans abs_zero
  let y : ℝ := -i-1/2
  have hy : y ∈ Set.Ioo (-(i:ℝ)-1) (-i) := by
    dsimp [y]; constructor <;> linarith
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (-(i:ℝ)-1) (-i)).Nonempty from ⟨y, Set.Ioo_subset_Icc_self hy⟩)
    hf.continuousOn
  have hn : 0 < f x := (abs_pos.mpr (eval_gap (by decide : 0 < 1) k i hy)).trans_le
    (hm (Set.Ioo_subset_Icc_self hy))
  refine ⟨x, ⟨hx.1.lt_of_ne ?_, hx.2.lt_of_ne ?_⟩, hm⟩
  · rintro rfl
    exact hn.ne' he₁
  · rintro rfl
    exact hn.ne' he₂

def node (k i : ℕ) : ℝ := if h : i ∈ Ico 1 k then (peak_exists h).choose else 0

theorem peak_node (hi : i ∈ Ico 1 k) : Peak k i (node k i) := by
  rw [node, dite_eq_left hi]
  exact (peak_exists hi).choose_spec

theorem node_bounds (hi : i ∈ Ico 1 k) :
    -(i:ℝ) - 1 < node k i ∧ node k i < -i :=
  (peak_node hi).1

theorem peak_critical (ha : 0 < a) (hi : i ∈ Ico 1 k) {x : ℝ} (peak : Peak k i x) :
    x ∈ (poly a k).derivative.rootSet ℝ := by
  have he : (poly a k).derivative ≠ 0 := by
    rw [Ne, derivative_eq_zero, poly_natDegree ha]
    exact Nat.ne_of_gt (lt_trans (by decide : 0 < 1) ((mem_Ico.mp hi).1.trans_lt (mem_Ico.mp hi).2))
  rw [mem_rootSet_of_ne he, ← Polynomial.deriv_aeval]
  let I := Set.Icc (-(i:ℝ)-1) (-i)
  have hi' : I ∈ nhds (x) := Icc_mem_nhds peak.1.1 peak.1.2
  have h : IsMaxOn (fun y : ℝ => |aeval y (poly a k)|) I (x) := by
    intro y hy
    dsimp
    rw [scale a, scale a, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (peak.2 hy) (abs_nonneg _)
  rcases le_total 0 (aeval (x) (poly a k)) with hpos | hneg
  · have hm : IsMaxOn (fun y : ℝ => aeval y (poly a k)) I (x) := by
      intro y hy
      exact (le_abs_self _).trans ((h hy).trans_eq <| abs_of_nonneg hpos)
    exact (hm.isLocalMax hi').deriv_eq_zero
  · have hm : IsMinOn (fun y : ℝ => aeval y (poly a k)) I (x) := by
      intro y hy
      have := (neg_le_abs _).trans ((h hy).trans_eq <| abs_of_nonpos hneg)
      exact neg_le_neg_iff.mp this
    exact (hm.isLocalMin hi').deriv_eq_zero

theorem node_critical (ha : 0 < a) (hi : i ∈ Ico 1 k) :
    node k i ∈ (poly a k).derivative.rootSet ℝ  := peak_critical ha hi (peak_node hi)

theorem deriv_nonzero (ha : 0 < a) (hk : 0 < k) : (poly a k).derivative ≠ 0 := by
  rw [derivative_ne_zero, poly_natDegree ha]
  exact hk.ne'

theorem deriv_degree (ha : 0 < a) (k : ℕ) : (poly a k).derivative.natDegree = k - 1 := by
  rw [natDegree_derivative, poly_natDegree ha]

theorem node_gap_unique (hi : i ∈ Ico 1 k) {j : ℕ}
    (h : node k i ∈ Set.Ioo (-(j:ℝ)-1) (-j)) : i = j := by
  rcases lt_trichotomy i j with e | e | e
  · have : (i:ℝ)+1 ≤ j := by exact_mod_cast e
    linarith [(node_bounds hi).1, h.2]
  · exact e
  · have : (j:ℝ)+1 ≤ i := by exact_mod_cast e
    linarith [(node_bounds hi).2, h.1]

theorem node_injective (k : ℕ) : Set.InjOn (node k) ↑(Ico 1 k) := by
  intro i hi j hj e
  exact node_gap_unique hi (by rw [e]; exact (peak_node hj).1)

theorem critical_eq (ha : 0 < a) (k : ℕ) :
    (poly a k).derivative.rootSet ℝ = node k '' ↑(Ico 1 k) := by
  symm
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (rootSet_finite ..)
  · rintro x ⟨i, hi, rfl⟩
    exact node_critical ha hi
  · rw [(node_injective k).ncard_image, Set.ncard_coe_finset, Nat.card_Ico, ← deriv_degree ha]
    exact ncard_rootSet_le ..

theorem critical_card (ha : 0 < a) (k : ℕ) :
    ((poly a k).derivative.rootSet ℝ).ncard = k - 1 := by
  rw [critical_eq ha, (node_injective k).ncard_image, Set.ncard_coe_finset, Nat.card_Ico]

theorem critical_split (ha : 0 < a) (k : ℕ) :
    ((poly a k).derivative.map (algebraMap ℚ ℝ)).Splits := by
  refine splits_iff_card_roots.mpr (le_antisymm (card_roots' _) ?_)
  rw [natDegree_map, deriv_degree ha, ← critical_card ha, rootSet, Set.ncard_coe_finset]
  exact Multiset.toFinset_card_le _

theorem critical_sep (ha : 0 < a) (hk : 0 < k) : (poly a k).derivative.Separable := by
  refine (card_rootSet_eq_natDegree_iff_of_splits (deriv_nonzero ha hk)
    (critical_split ha k)).mp ?_
  rw [deriv_degree ha, ← critical_card ha]
  simp [Set.ncard]

theorem critical_unique (ha : 0 < a) {x : ℝ} (h : x ∈ (poly a k).derivative.rootSet ℝ)
    (hx : x ∈ Set.Ioo (-(j:ℝ)-1) (-j)) : x = node k j := by
  rw [critical_eq ha] at h
  obtain ⟨i, hi, rfl⟩ := h
  rw [node_gap_unique hi hx]

end Consecutive.Extrema

end
end
end FileExtremaNodes

-- Runs.ExtremaSymmetry
section FileExtremaSymmetry
section
noncomputable section

namespace Consecutive.Extrema

open Polynomial Finset

variable {a b k l i j : ℕ}

def reflection (k : ℕ) (x : ℝ) : ℝ := -(k:ℝ)-1-x

theorem reflected (a k : ℕ) (x : ℝ) :
    aeval (reflection k x) (poly a k) = (-1) ^ k * aeval x (poly a k) := by
  have he : ∏ i ∈ Icc 1 k, (reflection k x + (i:ℝ)) =
      ∏ i ∈ Icc 1 k, -(x + (i:ℝ)) := by
    refine prod_bij' (fun i _ => k+1-i) (fun i _ => k+1-i) ?_ ?_ ?_ ?_ ?_
    · simp only [mem_Icc]; intros; omega
    · simp only [mem_Icc]; intros; omega
    · simp only [mem_Icc]; intros; omega
    · simp only [mem_Icc]; intros; omega
    · intro i hi
      rw [Nat.cast_sub (by exact (mem_Icc.mp hi).2.trans (Nat.le_succ _))]
      unfold reflection
      push_cast
      ring
  rw [aeval_poly_real, aeval_poly_real, he, prod_neg, Nat.card_Icc,
    Nat.add_sub_cancel]
  ring

theorem reflected_abs (a k : ℕ) (x : ℝ) :
    |aeval (reflection k x) (poly a k)| = |aeval x (poly a k)| := by
  simp [reflected, abs_mul, abs_pow]

theorem reflected_index (hi : i ∈ Ico 1 k) : k-i ∈ Ico 1 k := by
  rw [mem_Ico] at *
  omega

theorem node_reflect (hi : i ∈ Ico 1 k) : node k (k-i) = reflection k (node k i) := by
  have hk : i ≤ k := (mem_Ico.mp hi).2.le
  have h : Peak k (k-i) (reflection k (node k i)) := by
    constructor
    · rw [Nat.cast_sub hk]
      unfold reflection
      constructor <;> linarith [(node_bounds hi).1, (node_bounds hi).2]
    · intro y hy
      simp only [Set.mem_Icc, Nat.cast_sub hk] at hy
      have hy' : reflection k y ∈ Set.Icc (- (i:ℝ) - 1) (-i) := by
        unfold reflection
        constructor <;> linarith [hy.1, hy.2]
      have e := (peak_node hi).2 hy'
      dsimp at e ⊢
      rw [reflected_abs] at e ⊢
      exact e
  exact (critical_unique (by decide : 0 < 1)
    (peak_critical (by decide : 0 < 1) (reflected_index hi) h) h.1).symm

theorem even_center {k : ℕ} (hk : 2 ≤ k) (he : k % 2 = 0) :
    node k (k/2) = (-(k:ℝ)-1)/2 := by
  have h : k/2 ∈ Ico 1 k := mem_Ico.mpr (by omega)
  have e := node_reflect h
  rw [show k-k/2 = k/2 by omega] at e
  unfold reflection at e
  linarith

theorem eval_succ (a k : ℕ) (x : ℝ) :
    aeval x (poly a (k+1)) = aeval x (poly a k) * (x+k+1) := by
  rw [aeval_poly_real, aeval_poly_real, prod_Icc_succ_top (by omega)]
  push_cast
  ring

theorem shift (a k : ℕ) (x : ℝ) :
    (x+1) * aeval (x+1) (poly a k) = aeval x (poly a k) * (x+k+1) := by
  induction k with
  | zero => simp [aeval_poly_real, mul_comm]
  | succ k ih =>
    rw [eval_succ, eval_succ, ← mul_assoc, ih]
    push_cast
    ring

def value (a k i : ℕ) := aeval (node k i) (poly a k)

theorem value_ne (ha : 0 < a) (hi : i ∈ Ico 1 k) : value a k i ≠ 0 :=
  eval_gap ha k i (peak_node hi).1

theorem value_reflect (a : ℕ) (hi : i ∈ Ico 1 k) :
    value a k (k-i) = (-1) ^ k * value a k i := by
  rw [value, node_reflect hi, reflected, value]

theorem abs_reflect (a : ℕ) (hi : i ∈ Ico 1 k) :
    |value a k (k-i)| = |value a k i| := by
  rw [value, node_reflect hi, reflected_abs, value]

theorem even_reflect (a : ℕ) (he : k % 2 = 0) (hi : i ∈ Ico 1 k) :
    value a k (k-i) = value a k i := by
  have hk : Even k := Nat.even_iff.mpr he
  rw [value_reflect a hi, hk.neg_one_pow, one_mul]

theorem odd_reflect (a : ℕ) (ho : k % 2 = 1) (hi : i ∈ Ico 1 k) :
    value a k (k-i) = -value a k i := by
  have hk : Odd k := Nat.odd_iff.mpr ho
  rw [value_reflect a hi, hk.neg_one_pow, neg_one_mul]

theorem value_scale (a k i : ℕ) :
    value a k i = (a : ℝ) * value 1 k i := scale a k _

theorem peak_bound (a : ℕ) (hi : i ∈ Ico 1 k) {x : ℝ}
    (hx : x ∈ Set.Icc (-(i:ℝ)-1) (-i)) :
    |aeval x (poly a k)| ≤ |value a k i| := by
  rw [scale a, value_scale a, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left ((peak_node hi).2 hx) (abs_nonneg _)

theorem abs_succ_lt (ha : 0 < a) (hi : 1 ≤ i) (h : i + 1 ≤ k / 2) :
    |value a k (i+1)| < |value a k i| := by
  have hi₀ : i ∈ Ico 1 k := mem_Ico.mpr (by omega)
  have hi₁ : i+1 ∈ Ico 1 k := mem_Ico.mpr (by omega)
  let x := node k (i+1)
  have hx : -(i:ℝ) - 2 < x ∧ x < -(i:ℝ) - 1 := by
    have hv := node_bounds hi₁
    push_cast at hv
    dsimp [x]
    constructor <;> linarith [hv.1, hv.2]
  have h₁ : (1:ℝ) ≤ i := by exact_mod_cast hi
  have h₂ : 2*((i:ℝ)+1) ≤ k := by
    exact_mod_cast (by omega : 2*(i+1) ≤ k)
  have hx₁ : x+1 < 0 := by linarith [hx.2]
  have hx₂ : 0 < x+k+1 := by linarith [hx.1]
  have e := congrArg abs (shift a k x)
  rw [abs_mul, abs_mul, abs_of_neg hx₁, abs_of_pos hx₂, mul_comm _ (x + k + 1)] at e
  have hv : 0 < |aeval x (poly a k)| := abs_pos.mpr (value_ne ha hi₁)
  have hm : -(x+1) * |aeval x (poly a k)| < -(x+1) * |aeval (x+1) (poly a k)| := by
    rw [e]
    exact mul_lt_mul_of_pos_right (by linarith [hx.1]) hv
  exact (lt_of_mul_lt_mul_left hm (by linarith : 0 ≤ -(x+1))).trans_le
    (peak_bound a hi₀ (by constructor <;> linarith [hx.1, hx.2]))

theorem abs_lt (ha : 0 < a) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ k/2) :
    |value a k j| < |value a k i| := by
  induction j, hij using Nat.le_induction with
  | base => exact abs_succ_lt ha hi hj
  | succ j hij ih =>
    exact (abs_succ_lt ha (by omega) hj).trans (ih (by omega))

def fold (k i : ℕ) := min i (k-i)

theorem fold_mem (hi : i ∈ Ico 1 k) : fold k i ∈ Icc 1 (k/2) := by
  rw [mem_Ico] at hi
  rw [mem_Icc, fold]
  omega

theorem abs_fold (a : ℕ) (hi : i ∈ Ico 1 k) :
    |value a k (fold k i)| = |value a k i| := by
  rcases le_total i (k-i) with h | h
  · rw [fold, min_eq_left h]
  · rw [fold, min_eq_right h, abs_reflect a hi]

theorem abs_equal (ha : 0 < a) (hi : i ∈ Ico 1 k) (hj : j ∈ Ico 1 k)
    (h : |value a k i| = |value a k j|) : i = j ∨ i = k-j := by
  have hf : fold k i = fold k j := by
    rw [← abs_fold a hi, ← abs_fold a hj] at h
    obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp (fold_mem hi)
    obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp (fold_mem hj)
    rcases lt_trichotomy (fold k i) (fold k j) with e | e | e
    · exact False.elim ((abs_lt ha hi₁ e hj₂).ne h.symm)
    · exact e
    · exact False.elim ((abs_lt ha hj₁ e hi₂).ne h)
  rw [mem_Ico] at hi hj
  unfold fold at hf
  omega

theorem odd_injective (ha : 0 < a) (ho : k % 2 = 1) :
    Set.InjOn (value a k) ↑(Ico 1 k) := by
  intro i hi j hj e
  rcases abs_equal ha hi hj (congrArg abs e) with h | h
  · exact h
  rw [h, odd_reflect a ho hj] at e
  exact False.elim (value_ne ha hj (by linarith))

theorem even_no_opposite (ha : 0 < a) (he : k % 2 = 0) (hi : i ∈ Ico 1 k)
    (hj : j ∈ Ico 1 k) : value a k i ≠ -value a k j := by
  intro e
  have h := abs_equal ha hi hj (by rw [e, abs_neg])
  rcases h with h | h
  · rw [h] at e
    exact value_ne ha hj (by linarith)
  · rw [h, even_reflect a he hj] at e
    exact value_ne ha hj (by linarith)

theorem max_abs (ha : 0 < a) (hi : i ∈ Ico 1 k) :
    |value a k i| ≤ |value a k 1| := by
  rw [← abs_fold a hi]
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (fold_mem hi)
  rcases h₁.eq_or_lt with h | h
  · rw [h]
  · exact (abs_lt ha (le_refl _) h h₂).le

end Consecutive.Extrema

end
end
end FileExtremaSymmetry

-- Runs.ExtremaCounting
section FileExtremaCounting
section
noncomputable section

namespace Consecutive.Extrema

open Polynomial Finset

variable {a b k l i j : ℕ}

def values (g B : ℚ[X]) : Set ℝ := (fun u : ℝ => aeval u g) '' (B.rootSet ℝ)

theorem values_finite (g B : ℚ[X]) : (values g B).Finite :=
  (B.rootSet_finite ℝ).image _

theorem values_le (g B : ℚ[X]) : (values g B).ncard ≤ B.natDegree :=
  (Set.ncard_image_le (B.rootSet_finite ℝ)).trans (B.ncard_rootSet_le ℝ)

def hits (a k : ℕ) (S : Set ℝ) : Set ℕ :=
  {i ∈ (↑(Ico 1 k) : Set ℕ) | value a k i ∈ S}

theorem hits_bound (ha : 0 < a) (k : ℕ) (g B : ℚ[X]) :
    k-1 ≤ (unmatched (poly a k) g B).ncard + (hits a k (values g B)).ncard := by
  let H := hits a k (values g B)
  have hs : H ⊆ (↑(Ico 1 k) : Set ℕ) := fun _ hi => hi.1
  have hc := Set.ncard_sdiff_add_ncard_of_subset hs
  rw [Set.ncard_coe_finset, Nat.card_Ico] at hc
  rw [← hc]
  apply Nat.add_le_add_right
  have hi := (node_injective k).mono (Set.sdiff_subset (t := H))
  rw [← hi.ncard_image]
  refine Set.ncard_le_ncard ?_ ((rootSet_finite ..).sep _)
  rintro _ ⟨i, ⟨him, him'⟩, rfl⟩
  exact ⟨node_critical ha him, fun v hv e => him' ⟨him, v, hv, e.symm⟩⟩

theorem hits_le_odd (ha : 0 < a) (ho : k % 2 = 1) {S : Set ℝ} (hs : S.Finite) :
    (hits a k S).ncard ≤ S.ncard := by
  have h : Set.InjOn (value a k) (hits a k S) :=
    (odd_injective ha ho).mono (fun _ hi => hi.1)
  rw [← h.ncard_image]
  exact Set.ncard_le_ncard (by rintro _ ⟨i, hi, rfl⟩; exact hi.2) hs

theorem hits_le_twice (ha : 0 < a) (k : ℕ) {S : Set ℝ} (hs : S.Finite) :
    (hits a k S).ncard ≤ 2 * S.ncard := by
  let mark : ℕ → Bool × ℝ := fun i => (decide (2*i ≤ k), value a k i)
  have hi : Set.InjOn mark (hits a k S) := by
    intro i hi j hj e
    simp [mark] at e
    have h₁ : i ∈ Ico 1 k := hi.1
    have h₂ : j ∈ Ico 1 k := hj.1
    have h := abs_equal ha h₁ h₂ (congrArg abs e.2)
    rw [mem_Ico] at h₁ h₂
    omega
  have hs' : mark '' hits a k S ⊆ Set.univ ×ˢ S := by
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨Set.mem_univ _, hi.2⟩
  rw [← hi.ncard_image]
  refine (Set.ncard_le_ncard hs' (Set.finite_univ.prod hs)).trans ?_
  rw [Set.ncard_prod, Set.ncard_univ]
  simp

theorem values_odd_avoid (a : ℕ) (ho : k % 2 = 1) (hb : 0 < b)
    (he : l % 2 = 0) :
    (hits a k (values (poly b l) (poly b l).derivative)).ncard ≤ k/2 := by
  let H := hits a k (values (poly b l) (poly b l).derivative)
  have hv : ∀ i ∈ H, ∃ j ∈ Ico 1 l, value b l j = value a k i := by
    rintro i ⟨_, v, hv, h⟩
    rw [critical_eq hb l] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    exact ⟨j, hj, h⟩
  have hi : Set.InjOn (fold k) H := by
    intro i hi j hj e
    have h₁ : i ∈ Ico 1 k := hi.1
    have h₂ : j ∈ Ico 1 k := hj.1
    have h : i = j ∨ i = k-j := by
      rw [mem_Ico] at h₁ h₂
      unfold fold at e
      omega
    rcases h with h | h
    · exact h
    obtain ⟨u, hu, eu⟩ := hv i hi
    obtain ⟨v, hv', ev⟩ := hv j hj
    exact False.elim (even_no_opposite hb he hu hv'
      (by rw [eu, ev, h, odd_reflect a ho h₂]))
  have hs : fold k '' H ⊆ (↑(Icc 1 (k/2)) : Set ℕ) := by
    rintro _ ⟨i, hi, rfl⟩
    exact fold_mem hi.1
  rw [← hi.ncard_image]
  refine (Set.ncard_le_ncard hs).trans ?_
  rw [Set.ncard_coe_finset, Nat.card_Icc]
  omega

theorem values_even_le (hb : 0 < b) (he : l % 2 = 0) :
    (values (poly b l) (poly b l).derivative).ncard ≤ l/2 := by
  have hs : values (poly b l) (poly b l).derivative ⊆
      value b l '' (↑(Icc 1 (l/2)) : Set ℕ) := by
    rintro _ ⟨v, hv, rfl⟩
    rw [critical_eq hb] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    refine ⟨fold l j, fold_mem hj, ?_⟩
    change value b l (fold l j) = value b l j
    rcases le_total j (l-j) with h | h
    · rw [fold, min_eq_left h]
    · rw [fold, min_eq_right h, even_reflect b he hj]
  refine (Set.ncard_le_ncard hs).trans ((Set.ncard_image_le (Finset.finite_toSet _)).trans ?_)
  rw [Set.ncard_coe_finset, Nat.card_Icc]
  omega

theorem equal_length_two (hb : 0 < b) (hab : b < a) (hk : 3 ≤ k) :
    2 ≤ (unmatched (poly a k) (poly b k) (poly b k).derivative).ncard := by
  have h₁ : 1 ∈ Ico 1 k := mem_Ico.mpr (by omega)
  have h₂ := reflected_index h₁
  have hn : node k 1 ≠ node k (k-1) := fun e => by
    have := node_injective k h₁ h₂ e
    omega
  have hw : |value b k 1| < |value a k 1| := by
    rw [value_scale b, value_scale a, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (b:ℝ) by positivity),
      abs_of_nonneg (show 0 ≤ (a:ℝ) by positivity)]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hab)
      (abs_pos.mpr (value_ne (by decide : 0 < 1) h₁))
  have hu : ∀ i ∈ Ico 1 k, |value a k i| = |value a k 1| →
      node k i ∈ unmatched (poly a k) (poly b k) (poly b k).derivative := by
    intro i hi e
    refine ⟨node_critical (hb.trans hab) hi, fun v hv he => ?_⟩
    rw [critical_eq hb] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    have h : value a k i = value b k j := he
    exact (hw.trans_le e.ge).not_ge (h ▸ max_abs hb hj)
  have hs : {node k 1, node k (k-1)} ⊆
      unmatched (poly a k) (poly b k) (poly b k).derivative := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hu 1 h₁ rfl
    · rw [Set.mem_singleton_iff.mp hx]
      exact hu _ h₂ (abs_reflect a h₁)
  rw [← Set.ncard_pair hn]
  exact Set.ncard_le_ncard hs ((rootSet_finite ..).sep _)

end Consecutive.Extrema

end
end
end FileExtremaCounting

-- Runs.ExtremaCentre
section FileExtremaCentre
section
noncomputable section

namespace Consecutive.Extrema

open Polynomial Finset

variable {a b k l i j : ℕ}

theorem omit_centre (hb : 0 < b) (hl : 2 ≤ l) (he : l % 2 = 0) :
    ∃ B : ℚ[X], B ∣ (poly b l).derivative ∧ B.natDegree = l-2 ∧
      (values (poly b l) B).ncard ≤ l/2-1 := by
  let m : ℚ := (-(l:ℚ)-1)/2
  have hc : node l (l/2) = algebraMap ℚ ℝ m := by
    rw [even_center hl he]
    simp [m]
  have hm : (X-C m) ∣ (poly b l).derivative := by
    have hn := node_critical hb (mem_Ico.mpr (by omega : 1 ≤ l/2 ∧ l/2 < l))
    rw [hc, mem_rootSet, aeval_def, eval₂_at_apply] at hn
    rw [dvd_iff_isRoot, IsRoot]
    exact (algebraMap ℚ ℝ).injective (hn.2.trans (map_zero _).symm)
  obtain ⟨B, eq⟩ := hm
  have hd := deriv_nonzero hb (by omega : 0 < l)
  have hn : B ≠ 0 := by
    intro e
    rw [e, mul_zero] at eq
    exact hd eq
  have hn' : ∀ v ∈ B.rootSet ℝ, v ≠ node l (l/2) := by
    intro v hv hv'
    have hp := (separable_def _).mp (critical_sep hb (by omega : 0 < l))
    have hor := (hp.map (aeval v).toRingHom).ne_zero_or_ne_zero
    have heB := (mem_rootSet.mp hv).2
    have heC : aeval v (X-C m) = 0 := by simp [hv', hc]
    change aeval v _ ≠ 0 ∨ aeval v _ ≠ 0 at hor
    rw [eq, derivative_mul, map_add, map_mul, map_mul, map_mul, heB, heC] at hor
    simp at hor
  refine ⟨B, ⟨_, eq.trans (mul_comm ..)⟩, ?_, ?_⟩
  · have hd' := deriv_degree hb l
    rw [eq, natDegree_mul (X_sub_C_ne_zero m) hn, natDegree_X_sub_C] at hd'
    omega
  · have hs : values (poly b l) B ⊆ value b l '' (↑(Ico 1 (l/2)) : Set ℕ) := by
      rintro _ ⟨v, hv, rfl⟩
      have hcrit : v ∈ (poly b l).derivative.rootSet ℝ := by
        rw [mem_rootSet_of_ne hd, eq, map_mul, (mem_rootSet.mp hv).2, mul_zero]
      rw [critical_eq hb] at hcrit
      obtain ⟨j, hj, rfl⟩ := hcrit
      have hne : j ≠ l/2 := by
        intro e
        exact hn' _ hv (by rw [e])
      have hj₁ : j ∈ Ico 1 l := hj
      rw [mem_Ico] at hj₁
      have hm : fold l j ∈ Ico 1 (l/2) := by
        rw [fold, mem_Ico]
        omega
      refine ⟨fold l j, hm, ?_⟩
      change value b l (fold l j) = value b l j
      rcases le_total j (l-j) with h | h
      · rw [fold, min_eq_left h]
      · rw [fold, min_eq_right h, even_reflect b he hj]
    refine (Set.ncard_le_ncard hs).trans
      ((Set.ncard_image_le (Finset.finite_toSet _)).trans ?_)
    rw [Set.ncard_coe_finset, Nat.card_Ico]

end Consecutive.Extrema

end
end
end FileExtremaCentre

-- Runs.ExtremaSixFour
section FileExtremaSixFour
section
noncomputable section

namespace Consecutive.Extrema

open Polynomial Finset

variable {a b k l i j : ℕ}

theorem der_eval_succ (a k : ℕ) (x : ℝ) :
    aeval x (poly a (k+1)).derivative =
    aeval x (poly a k).derivative * (x+k+1) + aeval x (poly a k) := by
  have h : poly a (k+1) = poly a k * (X + C (((k+1:ℕ):ℚ))) := by
    rw [poly, poly, prod_Icc_succ_top (by omega), mul_assoc]
  rw [h, derivative_mul, derivative_X_add_C, mul_one, map_add, map_mul, map_add, aeval_X, aeval_C]
  simp [add_assoc]

theorem eval_zero (a : ℕ) (x : ℝ) : aeval x (poly a 0) = (a:ℝ) := by
  simp [aeval_poly_real]

theorem der_eval_zero (a : ℕ) (x : ℝ) : aeval x (poly a 0).derivative = 0 := by
  simp [poly]

theorem eval_four (a : ℕ) (x : ℝ) :
    16 * aeval x (poly a 4) = a * (((2*x+5)^2-1)*((2*x+5)^2-9)) := by
  rw [eval_succ a 3, eval_succ a 2, eval_succ a 1, eval_succ a 0, eval_zero]
  push_cast
  ring

theorem derivative_four (a : ℕ) (x : ℝ) :
    2 * aeval x (poly a 4).derivative = a * (2*x+5) * ((2*x+5)^2-5) := by
  rw [der_eval_succ a 3, der_eval_succ a 2, der_eval_succ a 1,
    der_eval_succ a 0, der_eval_zero]
  simp only [eval_succ a 2, eval_succ a 1, eval_succ a 0, eval_zero]
  push_cast
  ring

theorem eval_six (a : ℕ) (x : ℝ) :
    64 * aeval x (poly a 6) =
      a * (((2*x+7)^2-1)*((2*x+7)^2-9)*((2*x+7)^2-25)) := by
  rw [eval_succ a 5, eval_succ a 4, eval_succ a 3, eval_succ a 2,
    eval_succ a 1, eval_succ a 0, eval_zero]
  push_cast
  ring

theorem derivative_six (a : ℕ) (x : ℝ) :
    16 * aeval x (poly a 6).derivative =
      a * (2*x+7) * (3*((2*x+7)^2)^2-70*(2*x+7)^2+259) := by
  rw [der_eval_succ a 5, der_eval_succ a 4, der_eval_succ a 3, der_eval_succ a 2,
    der_eval_succ a 1, der_eval_succ a 0, der_eval_zero]
  simp only [eval_succ a 4, eval_succ a 3, eval_succ a 2,
    eval_succ a 1, eval_succ a 0, eval_zero]
  push_cast
  ring

theorem four_rational (hb : 0 < b) {y : ℝ} (hy : y ∈ (poly b 4).derivative.rootSet ℝ) :
    ∃ q : ℚ, aeval y (poly b 4) = q := by
  have h := derivative_four b y
  rw [(mem_rootSet.mp hy).2, mul_zero, eq_comm, mul_eq_zero, mul_eq_zero] at h
  have h' := eval_four b y
  rcases h with (h|h)|h
  · exact False.elim ((by positivity : (b:ℝ) ≠ 0) h)
  · rw [h] at h'
    refine ⟨9 * (b:ℚ) / 16, ?_⟩
    push_cast; linarith
  · rw [show (2*y+5)^2 = 5 by linarith] at h'
    refine ⟨-(b:ℚ), ?_⟩
    push_cast; linarith

private theorem no_rational_quadratic (q : ℚ) :
    3 * (q:ℝ)^2 - 70 * q + 259 ≠ 0 := by
  intro h
  have hq : IsSquare ((7:ℕ) : ℚ) := by
    refine ⟨(3*q-35)/8, Rat.cast_injective (α := ℝ) ?_⟩
    push_cast
    linear_combination -3/64 * h
  obtain ⟨n, hn⟩ := Rat.isSquare_natCast_iff.mp hq
  rcases le_or_gt n 2 with h' | h'
  · nlinarith
  · nlinarith

theorem six_rational_centre (ha : 0 < a) {x : ℝ}
    (hx : x ∈ (poly a 6).derivative.rootSet ℝ) {q : ℚ}
    (h : aeval x (poly a 6) = q) : x = node 6 3 := by
  have hd := derivative_six a x
  rw [(mem_rootSet.mp hx).2, mul_zero, eq_comm, mul_eq_zero, mul_eq_zero] at hd
  rcases hd with (hd|hd)|hd
  · exact False.elim ((by positivity : (a:ℝ) ≠ 0) hd)
  · have he := even_center (by decide : 2 ≤ 6) (by decide)
    norm_num at he
    linarith
  let t : ℝ := (2*x+7)^2
  change 3*t^2-70*t+259 = 0 at hd
  have h' := eval_six a x
  rw [h] at h'
  change 64 * (q:ℝ) = a * ((t-1)*(t-9)*(t-25)) at h'
  have hq : t = (( (7040 * (a:ℚ) - 576 * q) / (896 * a) : ℚ) : ℝ) := by
    push_cast
    have ha' : (a:ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination 9 * h' + a * (3*t-35) * hd
  rw [hq] at hd
  exact False.elim (no_rational_quadratic _ hd)

theorem six_four (ha : 0 < a) (hb : 0 < b) :
    4 ≤ (unmatched (poly a 6) (poly b 4) (poly b 4).derivative).ncard := by
  have hs : hits a 6 (values (poly b 4) (poly b 4).derivative) ⊆ {3} := by
    rintro i ⟨hi, v, hv, he⟩
    obtain ⟨q, hq⟩ := four_rational hb hv
    have hc := six_rational_centre ha (node_critical ha hi) (he.symm.trans hq)
    exact node_injective 6 hi (show 3 ∈ Ico 1 6 by decide) hc
  have hu := hits_bound ha 6 (poly b 4) (poly b 4).derivative
  have hle := Set.ncard_le_ncard hs
  rw [Set.ncard_singleton] at hle
  omega

end Consecutive.Extrema

end
end
end FileExtremaSixFour

-- Runs.ExtremaSlopes
section FileExtremaSlopes
section
noncomputable section

namespace Consecutive.Extrema

open Polynomial Finset

variable {a b k l i j : ℕ}

theorem slope_of (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hl : 0 < l)
    {B : ℚ[X]} (hd : B ∣ (poly b l).derivative)
    (h : k*l < l * (unmatched (poly a k) (poly b l) B).ncard + k * B.natDegree) :
    Slope (poly a k) (poly b l) B := by
  have hne := deriv_nonzero hb hl
  refine ⟨ne_zero_of_dvd_ne_zero hne hd, hd,
    (critical_split hb l).of_dvd (Polynomial.map_ne_zero hne)
      (Polynomial.map_dvd (algebraMap ℚ ℝ) hd),
    (critical_sep hb hl).of_dvd hd, critical_split ha k, critical_sep ha hk, ?_⟩
  simpa only [poly_natDegree ha, poly_natDegree hb] using h

theorem full_slope (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hl : 0 < l)
    (h : k < l * (unmatched (poly a k) (poly b l) (poly b l).derivative).ncard) :
    Slope (poly a k) (poly b l) (poly b l).derivative := by
  apply slope_of ha hb hk hl (dvd_refl _)
  rw [deriv_degree hb]
  have e := congrArg (k * ·) (Nat.sub_add_cancel (show 1 ≤ l from hl))
  rw [mul_add, mul_one] at e
  omega

theorem slope_equal (hb : 0 < b) (hab : b < a) (hk : 3 ≤ k) :
    ∃ B, Slope (poly a k) (poly b k) B := by
  refine ⟨_, full_slope (hb.trans hab) hb (by omega) (by omega) ?_⟩
  exact lt_of_lt_of_le (by omega : k < k * 2)
    (Nat.mul_le_mul_left _ (equal_length_two hb hab hk))

theorem slope_both_odd (ha : 0 < a) (hb : 0 < b) (hl : 3 ≤ l) (hkl : l < k)
    (hk' : k % 2 = 1) (hl' : l % 2 = 1) :
    ∃ B, Slope (poly a k) (poly b l) B := by
  refine ⟨_, full_slope ha hb (by omega) (by omega) ?_⟩
  have hm := hits_le_odd ha hk' (values_finite (poly b l) (poly b l).derivative)
  have ht := values_le (poly b l) (poly b l).derivative
  rw [deriv_degree hb] at ht
  have h := hits_bound ha k (poly b l) (poly b l).derivative
  have h₀ : k-l ≤ (unmatched (poly a k) (poly b l) (poly b l).derivative).ncard := by
    omega
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left l h₀)
  have he : 2 ≤ k-l := by omega
  nlinarith [Nat.sub_add_cancel hkl.le, Nat.mul_le_mul_left (k-l) hl]

theorem slope_odd_even (ha : 0 < a) (hb : 0 < b) (hl : 3 ≤ l) (hkl : l < k)
    (hk' : k % 2 = 1) (hl' : l % 2 = 0) :
    ∃ B, Slope (poly a k) (poly b l) B := by
  refine ⟨_, full_slope ha hb (by omega) (by omega) ?_⟩
  have hm := (hits_le_odd ha hk' (values_finite (poly b l) (poly b l).derivative)).trans
    (values_even_le hb hl')
  have h := hits_bound ha k (poly b l) (poly b l).derivative
  have h₀ : k-l+1 ≤ (unmatched (poly a k) (poly b l) (poly b l).derivative).ncard := by
    omega
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left l h₀)
  nlinarith [Nat.sub_add_cancel hkl.le, Nat.mul_le_mul_left (k-l) hl]

theorem slope_even_odd (ha : 0 < a) (hb : 0 < b) (hl : 3 ≤ l) (hkl : l < k)
    (hk' : k % 2 = 0) (hl' : l % 2 = 1) :
    ∃ B, Slope (poly b l) (poly a k) B := by
  refine ⟨_, full_slope hb ha (by omega) (by omega) ?_⟩
  have hm := values_odd_avoid b hl' ha hk'
  have h := hits_bound hb l (poly a k) (poly a k).derivative
  have h₀ : 1 ≤ (unmatched (poly b l) (poly a k) (poly a k).derivative).ncard := by
    omega
  exact lt_of_lt_of_le (by omega : l < k*1) (Nat.mul_le_mul_left k h₀)

theorem slope_both_even (ha : 0 < a) (hb : 0 < b) (hl : 3 ≤ l) (hkl : l < k)
    (hk' : k % 2 = 0) (hl' : l % 2 = 0) :
    ∃ B, Slope (poly a k) (poly b l) B := by
  by_cases h : k = 6 ∧ l = 4
  · obtain ⟨rfl, rfl⟩ := h
    refine ⟨_, full_slope ha hb (by decide) (by decide) ?_⟩
    exact lt_of_lt_of_le (by decide : 6 < 4*4) (Nat.mul_le_mul_left _ (six_four ha hb))
  obtain ⟨B, hd, hn, hv⟩ := omit_centre hb (by omega) hl'
  refine ⟨B, slope_of ha hb (by omega) (by omega) hd ?_⟩
  rw [hn]
  have hm := hits_le_twice ha k (values_finite (poly b l) B)
  have hc := hits_bound ha k (poly b l) B
  have h₀ : k-l+1 ≤ (unmatched (poly a k) (poly b l) B).ncard := by omega
  have he := congrArg (k * ·) (Nat.sub_add_cancel (by omega : 2 ≤ l))
  rw [mul_add] at he
  have ht : 2*k < l*(k-l+1) := by
    have e : 2 ≤ k-l := by omega
    by_cases h₄ : l = 4
    · subst l; omega
    · have h₆ : 6 ≤ l := by omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le e
      rw [hd]
      have hkd : k = l + (2 + d) := by omega
      nlinarith [Nat.mul_le_mul_right d h₆]
  have hm' := Nat.mul_le_mul_left l h₀
  omega

end Consecutive.Extrema

end
end
end FileExtremaSlopes

-- Runs.ExtremaRatio
section FileExtremaRatio
section
namespace Consecutive.Extrema

open Polynomial

theorem aeval_poly_nat (a k x : ℕ) : aeval (x:ℚ) (poly a k) = (↑(a * Ratio.P x k) : ℚ) := by
  simp [poly, Ratio.P, eval_prod]

end Consecutive.Extrema
end
end FileExtremaRatio

-- Runs.Extrema
section FileExtrema
section
noncomputable section

namespace Consecutive.Extrema

open Polynomial Finset

variable {a b k l i j : ℕ}

theorem slope_longer (ha : 0 < a) (hb : 0 < b) (hl : 3 ≤ l) (hkl : l < k) :
    (∃ B, Slope (poly a k) (poly b l) B) ∨ (∃ B, Slope (poly b l) (poly a k) B) := by
  rcases Nat.mod_two_eq_zero_or_one k with he | ho
  · rcases Nat.mod_two_eq_zero_or_one l with he' | ho'
    · exact Or.inl (slope_both_even ha hb hl hkl he he')
    · exact Or.inr (slope_even_odd ha hb hl hkl he ho')
  · rcases Nat.mod_two_eq_zero_or_one l with he' | ho'
    · exact Or.inl (slope_odd_even ha hb hl hkl ho he')
    · exact Or.inl (slope_both_odd ha hb hl hkl ho ho')

theorem slope_or_rev (ha : 0 < a) (hb : 0 < b) (hk : 3 ≤ k) (hl : 3 ≤ l)
    (hd : k ≠ l ∨ a ≠ b) :
    (∃ B, Slope (poly a k) (poly b l) B) ∨ (∃ B, Slope (poly b l) (poly a k) B) := by
  rcases lt_trichotomy l k with h | h | h
  · exact slope_longer ha hb hl h
  · subst l
    rcases lt_or_gt_of_ne (hd.resolve_left (by simp)) with h | h
    · exact Or.inr (slope_equal ha h hk)
    · exact Or.inl (slope_equal hb h hk)
  · exact (slope_longer hb ha hk h).symm

end Consecutive.Extrema

end
end
end FileExtrema
