import Mathlib

/-!
# Hoffman Circulation Weights, Majority Rounding, Smooth Cutoff, and Fixed-Point Restoration

This module formalizes four analytic and combinatorial building blocks from Sections 4 and 5
of Wang and Yu (arXiv:2612.05410v1) for Erdos Problem 585:

1. **Hoffman Bipartite Weight Existence (`hoffman_bipartite_weights`, External E9, Sec 4)**:
   Exact equivalence between existence of edge weights in `[1 - γ, 1 + γ]` with uniform
   weighted degree `D` and the cut condition `|eLR - eRL - D (|S_L| - |S_R|)| ≤ γ (eLR + eRL)`,
   proved via geometric Hahn-Banach separation and discrete layer-cake summation.
2. **Lemma 5.1 (Majority Rounding and Vertex Deletion Energy Bounds, Sec 5)**:
   Elementary bound `min p (1 - p) ≤ 2 p (1 - p)`, weighted majority rounding variance factor 2,
   and the graph edge-discrepancy bounds (5.1) and (5.2).
3. **Lemma 5.2 (Smooth Cubic Cutoff and Linear-Operator Telescoping, Sec 5)**:
   The clamped cubic `smoothStep`, its quadratic proximity to `{0, 1}`, its refined Lipschitz
   estimate, the exact operator telescoping identity `P z = (y - P y) + P^[j] z`, and the
   Cauchy-Schwarz Laplacian pairing bound.
4. **Lemma 5.3 (Fixed-Point Restoration, Sec 5)**:
   1D intermediate-value fixed-point restoration (`fixed_point_restoration`) and the
   coordinatewise monotone box iteration (`monotone_box_fixed_point_restoration`).
-/

open scoped BigOperators

namespace Conjectures.Erdos.P585

/-! ## Section 1: Hoffman's Bipartite Weight Existence Theorem (External E9) -/

/-- Number of edges from `S_L` to `R \ S_R`. -/
def eLR {L R : Type*} [Fintype R] [DecidableEq R]
    (E : L → R → Prop) [DecidableRel E] (S_L : Finset L) (S_R : Finset R) : ℕ :=
  ((S_L ×ˢ (Finset.univ \ S_R)).filter (fun p => E p.1 p.2)).card

/-- Number of edges from `L \ S_L` to `S_R`. -/
def eRL {L R : Type*} [Fintype L] [DecidableEq L]
    (E : L → R → Prop) [DecidableRel E] (S_L : Finset L) (S_R : Finset R) : ℕ :=
  (((Finset.univ \ S_L) ×ˢ S_R).filter (fun p => E p.1 p.2)).card

private lemma layer_cake_value {n : ℕ} (hn : 0 < n) (e : Fin n ↪o ℝ) (m : Fin n) :
    let val : ℕ → ℝ := fun i => if h : i < n then e ⟨i, h⟩ else 0
    ∑ i ∈ Finset.range (n - 1),
      (if val (i + 1) ≤ e m then val (i + 1) - val i else 0) =
      e m - e ⟨0, hn⟩ := by
  intro val
  have hsub : Finset.range m.1 ⊆ Finset.range (n - 1) := by
    intro i hi
    rw [Finset.mem_range] at hi ⊢
    omega
  have hfilter :
      (Finset.range (n - 1)).filter (fun i => val (i + 1) ≤ e m) = Finset.range m.1 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, hle⟩
      have hi1 : i + 1 < n := by omega
      have hval : val (i + 1) = e ⟨i + 1, hi1⟩ := by simp only [val, hi1, ↓reduceDIte]
      rw [hval, e.le_iff_le] at hle
      exact Nat.lt_of_succ_le hle
    · intro hi
      have hi' : i < n - 1 := by omega
      have hi1 : i + 1 < n := by omega
      refine ⟨hi', ?_⟩
      have hval : val (i + 1) = e ⟨i + 1, hi1⟩ := by simp only [val, hi1, ↓reduceDIte]
      rw [hval, e.le_iff_le]
      exact Nat.succ_le_of_lt hi
  rw [← Finset.sum_filter, hfilter, Finset.sum_range_sub val m.1]
  simp only [val, m.isLt, hn, ↓reduceDIte]

private lemma layer_cake_pos_part {n : ℕ} (e : Fin n ↪o ℝ) (m p : Fin n) :
    let val : ℕ → ℝ := fun i => if h : i < n then e ⟨i, h⟩ else 0
    ∑ i ∈ Finset.range (n - 1),
      (if val (i + 1) ≤ e m ∧ ¬ val (i + 1) ≤ e p then val (i + 1) - val i else 0) =
      max (e m - e p) 0 := by
  intro val
  have hfilter :
      (Finset.range (n - 1)).filter (fun i => val (i + 1) ≤ e m ∧ ¬ val (i + 1) ≤ e p) =
      Finset.Ico p.1 m.1 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hi, hle, hnle⟩
      have hi1 : i + 1 < n := by omega
      have hval : val (i + 1) = e ⟨i + 1, hi1⟩ := by simp only [val, hi1, ↓reduceDIte]
      rw [hval, e.le_iff_le] at hle hnle
      change i + 1 ≤ m.1 at hle
      change ¬ (i + 1 ≤ p.1) at hnle
      omega
    · rintro ⟨hpi, him⟩
      have hi' : i < n - 1 := by omega
      have hi1 : i + 1 < n := by omega
      refine ⟨hi', ?_, ?_⟩
      · have hval : val (i + 1) = e ⟨i + 1, hi1⟩ := by simp only [val, hi1, ↓reduceDIte]
        rw [hval, e.le_iff_le]
        exact Nat.succ_le_of_lt him
      · have hval : val (i + 1) = e ⟨i + 1, hi1⟩ := by simp only [val, hi1, ↓reduceDIte]
        rw [hval, e.le_iff_le]
        change ¬ (i + 1 ≤ p.1)
        omega
  rw [← Finset.sum_filter, hfilter]
  by_cases hpm : p.1 ≤ m.1
  · have hsum : ∑ i ∈ Finset.Ico p.1 m.1, (val (i + 1) - val i) = val m.1 - val p.1 := by
      have hsplit := Finset.sum_range_add_sum_Ico (fun i => val (i + 1) - val i) hpm
      rw [Finset.sum_range_sub val p.1, Finset.sum_range_sub val m.1] at hsplit
      linarith
    rw [hsum]
    have hvm : val m.1 = e m := by simp only [val, m.isLt, ↓reduceDIte]
    have hvp : val p.1 = e p := by simp only [val, p.isLt, ↓reduceDIte]
    rw [hvm, hvp]
    have hle : e p ≤ e m := e.monotone hpm
    rw [max_eq_left (sub_nonneg.mpr hle)]
  · have hmp : m.1 ≤ p.1 := Nat.le_of_not_ge hpm
    have hempty : Finset.Ico p.1 m.1 = ∅ := Finset.Ico_eq_empty_of_le hmp
    rw [hempty, Finset.sum_empty]
    have hle : e m ≤ e p := e.monotone hmp
    rw [max_eq_right (sub_nonpos.mpr hle)]

private lemma strongDual_prod_pi_eval
    {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (f : StrongDual ℝ ((L → ℝ) × (R → ℝ))) (a : L → ℝ) (b : R → ℝ) :
    f (a, b) =
      ∑ x, a x * f (Pi.single x (1 : ℝ), 0) +
      ∑ y, b y * f (0, Pi.single y (1 : ℝ)) := by
  have ha : a = ∑ x : L, a x • Pi.single x (1 : ℝ) := by
    ext x
    simp [Finset.sum_apply, Pi.single_apply]
  have hb : b = ∑ y : R, b y • Pi.single y (1 : ℝ) := by
    ext y
    simp [Finset.sum_apply, Pi.single_apply]
  have hab :
      (a, b) =
        ∑ x : L, a x • (Pi.single x (1 : ℝ), (0 : R → ℝ)) +
        ∑ y : R, b y • ((0 : L → ℝ), Pi.single y (1 : ℝ)) := by
    ext x
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        AddZeroClass.add_zero]
      conv_lhs => rw [ha]
      simp [Finset.sum_apply, Pi.single_apply]
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        zero_add]
      conv_lhs => rw [hb]
      simp [Finset.sum_apply, Pi.single_apply]
  rw [hab, map_add, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, smul_eq_mul]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul, smul_eq_mul]

/-- **Hoffman's Bipartite Weight Existence Theorem (External E9, Sec 4)**:
Edge weights in `[1 - γ, 1 + γ]` supported on `E` with uniform weighted degree `D`
exist if and only if every cut `(S_L, S_R)` satisfies the balanced cut inequality. -/
theorem hoffman_bipartite_weights
    {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (E : L → R → Prop) [DecidableRel E] (D γ : ℝ) (hγ : 0 ≤ γ) :
    (∃ w : L → R → ℝ,
      (∀ x y, ¬ E x y → w x y = 0) ∧
      (∀ x y, E x y → 1 - γ ≤ w x y ∧ w x y ≤ 1 + γ) ∧
      (∀ x, ∑ y, w x y = D) ∧
      (∀ y, ∑ x, w x y = D))
    ↔
    (∀ (S_L : Finset L) (S_R : Finset R),
      |(eLR E S_L S_R : ℝ) - (eRL E S_L S_R : ℝ) - D * ((S_L.card : ℝ) - (S_R.card : ℝ))|
        ≤ γ * ((eLR E S_L S_R : ℝ) + (eRL E S_L S_R : ℝ))) := by
  constructor
  · rintro ⟨w, hw0, hwb, hwL, hwR⟩ S_L S_R
    have hL : D * (S_L.card : ℝ) = ∑ x ∈ S_L, ∑ y : R, w x y := by
      simp_rw [hwL, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hR : D * (S_R.card : ℝ) = ∑ y ∈ S_R, ∑ x : L, w x y := by
      simp_rw [hwR, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hL_split :
        ∑ x ∈ S_L, ∑ y : R, w x y =
          (∑ x ∈ S_L, ∑ y ∈ S_R, w x y) + ∑ x ∈ S_L, ∑ y ∈ Finset.univ \ S_R, w x y := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset
        (Finset.subset_univ S_R)]
    have hR_split :
        ∑ y ∈ S_R, ∑ x : L, w x y =
          (∑ y ∈ S_R, ∑ x ∈ S_L, w x y) + ∑ y ∈ S_R, ∑ x ∈ Finset.univ \ S_L, w x y := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset
        (Finset.subset_univ S_L)]
    have hswap : ∑ x ∈ S_L, ∑ y ∈ S_R, w x y = ∑ y ∈ S_R, ∑ x ∈ S_L, w x y :=
      Finset.sum_comm
    set A := (S_L ×ˢ (Finset.univ \ S_R)).filter (fun p => E p.1 p.2) with hA_def
    set B := ((Finset.univ \ S_L) ×ˢ S_R).filter (fun p => E p.1 p.2) with hB_def
    have hsumA : ∑ x ∈ S_L, ∑ y ∈ Finset.univ \ S_R, w x y = ∑ p ∈ A, w p.1 p.2 := by
      rw [← Finset.sum_product', hA_def, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hE : E p.1 p.2
      · simp [hE]
      · simp [hE, hw0 p.1 p.2 hE]
    have hsumB : ∑ y ∈ S_R, ∑ x ∈ Finset.univ \ S_L, w x y = ∑ p ∈ B, w p.1 p.2 := by
      rw [Finset.sum_comm, ← Finset.sum_product', hB_def, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hE : E p.1 p.2
      · simp [hE]
      · simp [hE, hw0 p.1 p.2 hE]
    have hdiff :
        D * ((S_L.card : ℝ) - (S_R.card : ℝ)) =
          (∑ p ∈ A, w p.1 p.2) - ∑ p ∈ B, w p.1 p.2 := by
      rw [mul_sub, hL, hR, hL_split, hR_split, hswap, hsumA, hsumB]
      ring
    have hcardA : (eLR E S_L S_R : ℝ) = ∑ _p ∈ A, (1 : ℝ) := by
      simp [eLR, hA_def]
    have hcardB : (eRL E S_L S_R : ℝ) = ∑ _p ∈ B, (1 : ℝ) := by
      simp [eRL, hB_def]
    have hrewrite :
        (eLR E S_L S_R : ℝ) - (eRL E S_L S_R : ℝ) - D * ((S_L.card : ℝ) - (S_R.card : ℝ)) =
          (∑ p ∈ A, (1 - w p.1 p.2)) - ∑ p ∈ B, (1 - w p.1 p.2) := by
      rw [hdiff, hcardA, hcardB, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      ring
    rw [hrewrite]
    have hA_bound : |∑ p ∈ A, (1 - w p.1 p.2)| ≤ γ * (eLR E S_L S_R : ℝ) := by
      calc |∑ p ∈ A, (1 - w p.1 p.2)|
          ≤ ∑ p ∈ A, |1 - w p.1 p.2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ A, γ := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hE : E p.1 p.2 := (Finset.mem_filter.mp hp).2
            rcases hwb p.1 p.2 hE with ⟨h1, h2⟩
            rw [abs_le]
            constructor <;> linarith
        _ = γ * (eLR E S_L S_R : ℝ) := by
            simp [eLR, hA_def, mul_comm]
    have hB_bound : |∑ p ∈ B, (1 - w p.1 p.2)| ≤ γ * (eRL E S_L S_R : ℝ) := by
      calc |∑ p ∈ B, (1 - w p.1 p.2)|
          ≤ ∑ p ∈ B, |1 - w p.1 p.2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ B, γ := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hE : E p.1 p.2 := (Finset.mem_filter.mp hp).2
            rcases hwb p.1 p.2 hE with ⟨h1, h2⟩
            rw [abs_le]
            constructor <;> linarith
        _ = γ * (eRL E S_L S_R : ℝ) := by
            simp [eRL, hB_def, mul_comm]
    calc |(∑ p ∈ A, (1 - w p.1 p.2)) - ∑ p ∈ B, (1 - w p.1 p.2)|
        ≤ |∑ p ∈ A, (1 - w p.1 p.2)| + |∑ p ∈ B, (1 - w p.1 p.2)| := abs_sub _ _
      _ ≤ γ * (eLR E S_L S_R : ℝ) + γ * (eRL E S_L S_R : ℝ) := by linarith
      _ = γ * ((eLR E S_L S_R : ℝ) + (eRL E S_L S_R : ℝ)) := by ring
  · intro hcut
    -- First deduce D * (|L| - |R|) = 0 by taking S_L = univ, S_R = univ.
    have hLR_bal : D * ((Fintype.card L : ℝ) - (Fintype.card R : ℝ)) = 0 := by
      have h0 := hcut Finset.univ Finset.univ
      have heLR0 : eLR E (Finset.univ : Finset L) (Finset.univ : Finset R) = 0 := by
        simp [eLR]
      have heRL0 : eRL E (Finset.univ : Finset L) (Finset.univ : Finset R) = 0 := by
        simp [eRL]
      rw [heLR0, heRL0] at h0
      simp only [Nat.cast_zero, sub_zero, zero_sub, zero_add, mul_zero, abs_neg,
        Finset.card_univ] at h0
      exact abs_nonpos_iff.mp h0
    -- Define the box B ⊆ (L → R → ℝ) and the degree linear map T.
    let box : Set (L → R → ℝ) :=
      Set.pi Set.univ fun x => Set.pi Set.univ fun y =>
        if E x y then Set.Icc (1 - γ) (1 + γ) else {0}
    let T : (L → R → ℝ) →ₗ[ℝ] (L → ℝ) × (R → ℝ) :=
      { toFun := fun w => (fun x => ∑ y, w x y, fun y => ∑ x, w x y)
        map_add' := fun w₁ w₂ => by
          ext x
          · simp [Finset.sum_add_distrib]
          · simp [Finset.sum_add_distrib]
        map_smul' := fun c w => by
          ext x
          · simp [Finset.mul_sum]
          · simp [Finset.mul_sum] }
    let d : (L → ℝ) × (R → ℝ) := (fun _ => D, fun _ => D)
    -- Suffices to show d ∈ T '' box.
    suffices hd : d ∈ T '' box by
      rcases hd with ⟨w, hw_box, hw_eq⟩
      refine ⟨w, ?_, ?_, ?_, ?_⟩
      · intro x y hE
        have hmem := hw_box x (Set.mem_univ x) y (Set.mem_univ y)
        simp only [hE, ↓reduceIte, Set.mem_singleton_iff] at hmem
        exact hmem
      · intro x y hE
        have hmem := hw_box x (Set.mem_univ x) y (Set.mem_univ y)
        simp only [hE, ↓reduceIte, Set.mem_Icc] at hmem
        exact hmem
      · intro x
        exact congrFun (congrArg Prod.fst hw_eq) x
      · intro y
        exact congrFun (congrArg Prod.snd hw_eq) y
    -- Prove d ∈ T '' box by contradiction using geometric Hahn-Banach.
    by_contra hd_not
    have hbox_compact : IsCompact box := by
      refine isCompact_univ_pi fun x => isCompact_univ_pi fun y => ?_
      split_ifs
      · exact isCompact_Icc
      · exact isCompact_singleton
    have hbox_convex : Convex ℝ box := by
      refine convex_pi fun x _ => convex_pi fun y _ => ?_
      split_ifs
      · exact convex_Icc (1 - γ) (1 + γ)
      · exact convex_singleton 0
    have hT_cont : Continuous T := T.continuous_of_finiteDimensional
    have hK_closed : IsClosed (T '' box) := (hbox_compact.image hT_cont).isClosed
    have hK_convex : Convex ℝ (T '' box) := hbox_convex.linear_image T
    obtain ⟨f, sep, hfd, hfb⟩ := geometric_hahn_banach_point_closed hK_convex hK_closed hd_not
    -- Extract dual potentials u : L → ℝ, v : R → ℝ with -f(a,b) = ∑ u a - ∑ v b.
    let u : L → ℝ := fun x => - f (Pi.single x (1 : ℝ), 0)
    let v : R → ℝ := fun y => f (0, Pi.single y (1 : ℝ))
    have hneg_f : ∀ (a : L → ℝ) (b : R → ℝ), - f (a, b) = ∑ x, u x * a x - ∑ y, v y * b y := by
      intro a b
      rw [strongDual_prod_pi_eval f a b]
      simp only [u, v, neg_mul, Finset.sum_neg_distrib]
      simp_rw [mul_comm]
      ring
    -- Define the maximizing weight wStar ∈ box.
    let wStar : L → R → ℝ := fun x y =>
      if E x y then (if v y ≤ u x then 1 + γ else 1 - γ) else 0
    have hwStar_box : wStar ∈ box := by
      intro x _ y _
      simp only [wStar]
      by_cases hE : E x y
      · simp only [hE, ↓reduceIte, Set.mem_Icc]
        split_ifs <;> constructor <;> linarith
      · simp only [hE, ↓reduceIte, Set.mem_singleton_iff]
    have hstrict : - f (T wStar) < - f d := by
      have h1 : sep < f (T wStar) := hfb (T wStar) ⟨wStar, hwStar_box, rfl⟩
      linarith
    -- Rewrite -f d and -f (T wStar) in terms of u and v.
    have hfd_eq : - f d = D * (∑ x, u x - ∑ y, v y) := by
      rw [hneg_f]
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      ring
    have hfw_eq :
        - f (T wStar) =
          (1 + γ) * (∑ x : L, ∑ y : R, if E x y then max (u x - v y) 0 else 0) -
          (1 - γ) * (∑ x : L, ∑ y : R, if E x y then max (v y - u x) 0 else 0) := by
      have h1 : - f (T wStar) = ∑ x : L, ∑ y : R, wStar x y * (u x - v y) := by
        rw [hneg_f]
        simp only [T, LinearMap.coe_mk, AddHom.coe_mk]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun y x => v y * wStar x y)]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
      rw [h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [wStar]
      by_cases hE : E x y
      · simp only [hE, ↓reduceIte]
        by_cases hvu : v y ≤ u x
        · simp only [hvu, ↓reduceIte]
          rw [max_eq_left (sub_nonneg.mpr hvu), max_eq_right (sub_nonpos.mpr hvu)]
          ring
        · simp only [hvu, ↓reduceIte]
          have huv : u x ≤ v y := le_of_not_ge hvu
          rw [max_eq_right (sub_nonpos.mpr huv), max_eq_left (sub_nonneg.mpr huv)]
          ring
      · simp [hE]
    -- Layer-cake decomposition over the sorted finite set of all values of u, v, and 0.
    let vals : Finset ℝ := insert (0 : ℝ) (Finset.univ.image u ∪ Finset.univ.image v)
    have hn : 0 < vals.card := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self 0 _⟩
    let emb : Fin vals.card ↪o ℝ := vals.orderEmbOfFin rfl
    let val : ℕ → ℝ := fun i => if h : i < vals.card then emb ⟨i, h⟩ else 0
    have hrange : Set.range emb = (vals : Set ℝ) := Finset.range_orderEmbOfFin vals rfl
    have hu_mem : ∀ x : L, ∃ m : Fin vals.card, emb m = u x := by
      intro x
      have hx : u x ∈ (vals : Set ℝ) := by
        simp [vals]
      rw [← hrange] at hx
      exact hx
    have hv_mem : ∀ y : R, ∃ p : Fin vals.card, emb p = v y := by
      intro y
      have hy : v y ∈ (vals : Set ℝ) := by
        simp [vals]
      rw [← hrange] at hy
      exact hy
    let SL : ℕ → Finset L := fun i => Finset.univ.filter (fun x => val (i + 1) ≤ u x)
    let SR : ℕ → Finset R := fun i => Finset.univ.filter (fun y => val (i + 1) ≤ v y)
    let Δ : ℕ → ℝ := fun i => val (i + 1) - val i
    -- Layer-cake identity for ∑ u - ∑ v.
    have hsum_uv :
        D * (∑ x, u x - ∑ y, v y) =
          ∑ i ∈ Finset.range (vals.card - 1),
            Δ i * (D * (((SL i).card : ℝ) - ((SR i).card : ℝ))) := by
      have hu_lc : ∑ x : L, (u x - emb ⟨0, hn⟩) =
          ∑ i ∈ Finset.range (vals.card - 1), Δ i * ((SL i).card : ℝ) := by
        have hpt : ∀ x : L, u x - emb ⟨0, hn⟩ =
            ∑ i ∈ Finset.range (vals.card - 1),
              if val (i + 1) ≤ u x then Δ i else 0 := by
          intro x
          rcases hu_mem x with ⟨m, hm⟩
          rw [← hm]
          exact (layer_cake_value hn emb m).symm
        simp_rw [hpt]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hv_lc : ∑ y : R, (v y - emb ⟨0, hn⟩) =
          ∑ i ∈ Finset.range (vals.card - 1), Δ i * ((SR i).card : ℝ) := by
        have hpt : ∀ y : R, v y - emb ⟨0, hn⟩ =
            ∑ i ∈ Finset.range (vals.card - 1),
              if val (i + 1) ≤ v y then Δ i else 0 := by
          intro y
          rcases hv_mem y with ⟨p, hp⟩
          rw [← hp]
          exact (layer_cake_value hn emb p).symm
        simp_rw [hpt]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hshift :
          D * (∑ x, u x - ∑ y, v y) =
            D * (∑ x, (u x - emb ⟨0, hn⟩) - ∑ y, (v y - emb ⟨0, hn⟩)) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcalc :
            D * ((∑ x : L, u x - (Fintype.card L : ℝ) * emb ⟨0, hn⟩) -
              (∑ y : R, v y - (Fintype.card R : ℝ) * emb ⟨0, hn⟩)) =
            D * (∑ x : L, u x - ∑ y : R, v y) -
              emb ⟨0, hn⟩ * (D * ((Fintype.card L : ℝ) - (Fintype.card R : ℝ))) := by
          ring
        rw [hcalc, hLR_bal, mul_zero, sub_zero]
      rw [hshift, hu_lc, hv_lc, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    -- Layer-cake identity for the positive edges (u x - v y)_+.
    have hpos_LR :
        (∑ x : L, ∑ y : R, if E x y then max (u x - v y) 0 else 0) =
          ∑ i ∈ Finset.range (vals.card - 1), Δ i * (eLR E (SL i) (SR i) : ℝ) := by
      have hpt : ∀ x : L, ∀ y : R,
          (if E x y then max (u x - v y) 0 else 0) =
            ∑ i ∈ Finset.range (vals.card - 1),
              if E x y ∧ val (i + 1) ≤ u x ∧ ¬ val (i + 1) ≤ v y then Δ i else 0 := by
        intro x y
        by_cases hE : E x y
        · simp only [hE, true_and, ↓reduceIte]
          rcases hu_mem x with ⟨m, hm⟩
          rcases hv_mem y with ⟨p, hp⟩
          rw [← hm, ← hp]
          exact (layer_cake_pos_part emb m p).symm
        · simp [hE]
      simp_rw [hpt]
      rw [← Finset.sum_product' (s := (Finset.univ : Finset L)) (t := (Finset.univ : Finset R))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 2
      unfold eLR
      congr 1
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_sdiff,
        true_and, SL, SR]
      tauto
    -- Layer-cake identity for the reverse positive edges (v y - u x)_+.
    have hpos_RL :
        (∑ x : L, ∑ y : R, if E x y then max (v y - u x) 0 else 0) =
          ∑ i ∈ Finset.range (vals.card - 1), Δ i * (eRL E (SL i) (SR i) : ℝ) := by
      have hpt : ∀ x : L, ∀ y : R,
          (if E x y then max (v y - u x) 0 else 0) =
            ∑ i ∈ Finset.range (vals.card - 1),
              if E x y ∧ val (i + 1) ≤ v y ∧ ¬ val (i + 1) ≤ u x then Δ i else 0 := by
        intro x y
        by_cases hE : E x y
        · simp only [hE, true_and, ↓reduceIte]
          rcases hu_mem x with ⟨m, hm⟩
          rcases hv_mem y with ⟨p, hp⟩
          rw [← hm, ← hp]
          exact (layer_cake_pos_part emb p m).symm
        · simp [hE]
      simp_rw [hpt]
      rw [← Finset.sum_product' (s := (Finset.univ : Finset L)) (t := (Finset.univ : Finset R))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 2
      unfold eRL
      congr 1
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_sdiff,
        true_and, SL, SR]
      tauto
    -- Combine layer-cake identities with the cut hypothesis at each threshold (SL i, SR i).
    have hge : - f d ≤ - f (T wStar) := by
      rw [hfd_eq, hfw_eq, hsum_uv, hpos_LR, hpos_RL,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hΔ : 0 ≤ Δ i := by
        have hi0 : i < vals.card := by omega
        have hi1 : i + 1 < vals.card := by omega
        have hv0 : val i = emb ⟨i, hi0⟩ := by simp only [val, hi0, ↓reduceDIte]
        have hv1 : val (i + 1) = emb ⟨i + 1, hi1⟩ := by simp only [val, hi1, ↓reduceDIte]
        dsimp only [Δ]
        rw [hv0, hv1]
        exact sub_nonneg.mpr (emb.monotone (Nat.le_succ i))
      have hci := hcut (SL i) (SR i)
      rw [abs_le] at hci
      have hlevel :
          D * (((SL i).card : ℝ) - ((SR i).card : ℝ)) ≤
            (1 + γ) * (eLR E (SL i) (SR i) : ℝ) - (1 - γ) * (eRL E (SL i) (SR i) : ℝ) := by
        linarith [hci.1]
      have hrhs :
          (1 + γ) * (Δ i * (eLR E (SL i) (SR i) : ℝ)) -
            (1 - γ) * (Δ i * (eRL E (SL i) (SR i) : ℝ)) =
          Δ i * ((1 + γ) * (eLR E (SL i) (SR i) : ℝ) -
            (1 - γ) * (eRL E (SL i) (SR i) : ℝ)) := by
        ring
      rw [hrhs]
      exact mul_le_mul_of_nonneg_left hlevel hΔ
    linarith

/-! ## Section 2: Lemma 5.1 (Majority Rounding and Vertex Deletion Energy Bounds) -/

/-- Elementary majority-rounding inequality: `min p (1 - p) ≤ 2 p (1 - p)` on `[0, 1]`. -/
theorem min_le_two_mul_mul_one_sub {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    min p (1 - p) ≤ 2 * p * (1 - p) := by
  rcases hp with ⟨hp0, hp1⟩
  rw [min_def]
  split_ifs <;> nlinarith

/-- Variance decomposition for any normalized weighted sum: shifting from the mean `p` to
an arbitrary scalar `c` adds `(c - p)^2`. -/
theorem weighted_sq_error_eq_variance {ι : Type*} (s : Finset ι) (α f : ι → ℝ)
    (hsum : ∑ i ∈ s, α i = 1) (c : ℝ) :
    let p := ∑ i ∈ s, α i * f i
    ∑ i ∈ s, α i * (c - f i) ^ 2 = (c - p) ^ 2 + ∑ i ∈ s, α i * (p - f i) ^ 2 := by
  intro p
  have hexpand : ∀ i : ι,
      α i * (c - f i) ^ 2 =
        α i * (c - p) ^ 2 + 2 * (c - p) * (α i * (p - f i)) + α i * (p - f i) ^ 2 := by
    intro i
    ring
  simp_rw [hexpand, Finset.sum_add_distrib]
  have h1 : ∑ i ∈ s, α i * (c - p) ^ 2 = (c - p) ^ 2 := by
    rw [← Finset.sum_mul, hsum, one_mul]
  have h2 : ∑ i ∈ s, 2 * (c - p) * (α i * (p - f i)) = 0 := by
    rw [← Finset.mul_sum]
    have hzero : ∑ i ∈ s, α i * (p - f i) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
      exact sub_self p
    rw [hzero, mul_zero]
  rw [h1, h2, AddZeroClass.add_zero]

/-- For `{0, 1}`-valued functions, the weighted variance equals `p (1 - p)`. -/
theorem weighted_indicator_variance {ι : Type*} (s : Finset ι) (α f : ι → ℝ)
    (hsum : ∑ i ∈ s, α i = 1) (hf : ∀ i ∈ s, f i = 0 ∨ f i = 1) :
    let p := ∑ i ∈ s, α i * f i
    ∑ i ∈ s, α i * (p - f i) ^ 2 = p * (1 - p) := by
  intro p
  have hsq : ∀ i ∈ s, α i * (p - f i) ^ 2 = α i * p ^ 2 + (1 - 2 * p) * (α i * f i) := by
    intro i hi
    rcases hf i hi with h | h <;> rw [h] <;> ring
  rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul,
    ← Finset.mul_sum]
  change p ^ 2 + (1 - 2 * p) * p = p * (1 - p)
  ring

/-- Exact expected squared discrepancy of majority rounding `g = 1_{p ≥ 1/2}` for `{0, 1}`-valued
functions equals `min p (1 - p)`. -/
theorem weighted_majority_sq_error_eq_min {ι : Type*} (s : Finset ι) (α f : ι → ℝ)
    (hsum : ∑ i ∈ s, α i = 1) (hf : ∀ i ∈ s, f i = 0 ∨ f i = 1) :
    let p := ∑ i ∈ s, α i * f i
    let g : ℝ := if (1 / 2 : ℝ) ≤ p then 1 else 0
    ∑ i ∈ s, α i * (g - f i) ^ 2 = min p (1 - p) := by
  intro p g
  by_cases hp : (1 / 2 : ℝ) ≤ p
  · have hg : g = 1 := by simp only [g, hp, ↓reduceIte]
    rw [hg, min_eq_right (by linarith)]
    have hpt : ∀ i ∈ s, α i * (1 - f i) ^ 2 = α i - α i * f i := by
      intro i hi
      rcases hf i hi with h | h <;> rw [h] <;> ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, hsum]
  · have hg : g = 0 := by simp only [g, hp, ↓reduceIte]
    rw [hg, min_eq_left (by linarith)]
    have hpt : ∀ i ∈ s, α i * (0 - f i) ^ 2 = α i * f i := by
      intro i hi
      rcases hf i hi with h | h <;> rw [h] <;> ring
    exact Finset.sum_congr rfl hpt

/-- **Majority Rounding Discrepancy Bound (Lemma 5.1)**:
For a finite convex combination `p = ∑_i α_i f_i` of `{0, 1}`-valued functions, rounding to
`g = if p ≥ 1/2 then 1 else 0` increases expected squared discrepancy by at most a factor of `2`
relative to `p` (and hence relative to any scalar `c`). -/
theorem weighted_majority_sq_error_le_two_mul {ι : Type*} (s : Finset ι) (α f : ι → ℝ)
    (hα : ∀ i ∈ s, 0 ≤ α i) (hsum : ∑ i ∈ s, α i = 1)
    (hf : ∀ i ∈ s, f i = 0 ∨ f i = 1) (c : ℝ) :
    let p := ∑ i ∈ s, α i * f i
    let g : ℝ := if (1 / 2 : ℝ) ≤ p then 1 else 0
    ∑ i ∈ s, α i * (g - f i) ^ 2 ≤ 2 * ∑ i ∈ s, α i * (p - f i) ^ 2 ∧
    ∑ i ∈ s, α i * (g - f i) ^ 2 ≤ 2 * ∑ i ∈ s, α i * (c - f i) ^ 2 := by
  intro p g
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · refine Finset.sum_nonneg fun i hi => mul_nonneg (hα i hi) ?_
      rcases hf i hi with h0 | h1 <;> linarith
    · calc p = ∑ i ∈ s, α i * f i := rfl
        _ ≤ ∑ i ∈ s, α i * 1 := by
            refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hα i hi)
            rcases hf i hi with h0 | h1 <;> linarith
        _ = 1 := by simp [hsum]
  have h1 : ∑ i ∈ s, α i * (g - f i) ^ 2 ≤ 2 * ∑ i ∈ s, α i * (p - f i) ^ 2 := by
    rw [weighted_majority_sq_error_eq_min s α f hsum hf,
      weighted_indicator_variance s α f hsum hf]
    have hmin := min_le_two_mul_mul_one_sub hp_mem
    linarith
  refine ⟨h1, ?_⟩
  have hvar := weighted_sq_error_eq_variance s α f hsum c
  have hsq : 0 ≤ (c - p) ^ 2 := sq_nonneg _
  linarith

/-- Unnormalized uniform-average version of majority rounding over a nonempty finite set `A`:
squared discrepancy of majority rounding is at most twice that of any scalar `c`. -/
theorem unif_majority_sq_error_le {V : Type*} (A : Finset V) (hA : A.Nonempty) (f : V → ℝ)
    (hf : ∀ y ∈ A, f y = 0 ∨ f y = 1) (c : ℝ) :
    let p := (∑ y ∈ A, f y) / (A.card : ℝ)
    let m : ℝ := if (1 / 2 : ℝ) ≤ p then 1 else 0
    ∑ y ∈ A, (m - f y) ^ 2 ≤ 2 * ∑ y ∈ A, (c - f y) ^ 2 := by
  intro p m
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hcard_ne : (A.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  let α : V → ℝ := fun _ => (A.card : ℝ)⁻¹
  have hα : ∀ y ∈ A, 0 ≤ α y := fun _ _ => inv_nonneg.mpr (le_of_lt hcard_pos)
  have hsum : ∑ y ∈ A, α y = 1 := by
    simp [α, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_ne]
  have hp_eq : ∑ y ∈ A, α y * f y = p := by
    simp only [α, p, ← Finset.mul_sum, div_eq_inv_mul]
  have hbound := (weighted_majority_sq_error_le_two_mul A α f hα hsum hf c).2
  rw [hp_eq] at hbound
  change ∑ y ∈ A, (A.card : ℝ)⁻¹ * (m - f y) ^ 2 ≤ 2 * ∑ y ∈ A, (A.card : ℝ)⁻¹ * (c - f y) ^ 2
    at hbound
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hbound
  have hmul := mul_le_mul_of_nonneg_left hbound (le_of_lt hcard_pos)
  have hL : (A.card : ℝ) * ((A.card : ℝ)⁻¹ * ∑ y ∈ A, (m - f y) ^ 2) =
      ∑ y ∈ A, (m - f y) ^ 2 := by
    field_simp [hcard_ne]
  have hR : (A.card : ℝ) * (2 * ((A.card : ℝ)⁻¹ * ∑ y ∈ A, (c - f y) ^ 2)) =
      2 * ∑ y ∈ A, (c - f y) ^ 2 := by
    field_simp [hcard_ne]
  linarith

/-- Unnormalized uniform-average version for arbitrary real-valued functions:
the mean minimizes the sum of squared discrepancies. -/
theorem unif_avg_sq_error_le {V : Type*} (A : Finset V) (hA : A.Nonempty) (f : V → ℝ) (c : ℝ) :
    let p := (∑ y ∈ A, f y) / (A.card : ℝ)
    ∑ y ∈ A, (p - f y) ^ 2 ≤ ∑ y ∈ A, (c - f y) ^ 2 := by
  intro p
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hcard_ne : (A.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  let α : V → ℝ := fun _ => (A.card : ℝ)⁻¹
  have hsum : ∑ y ∈ A, α y = 1 := by
    simp [α, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_ne]
  have hp_eq : ∑ y ∈ A, α y * f y = p := by
    simp only [α, p, ← Finset.mul_sum, div_eq_inv_mul]
  have hvar := weighted_sq_error_eq_variance A α f hsum c
  dsimp only at hvar
  rw [hp_eq] at hvar
  change ∑ y ∈ A, (A.card : ℝ)⁻¹ * (c - f y) ^ 2 =
      (c - p) ^ 2 + ∑ y ∈ A, (A.card : ℝ)⁻¹ * (p - f y) ^ 2 at hvar
  have hle : (A.card : ℝ)⁻¹ * ∑ y ∈ A, (p - f y) ^ 2 ≤
      (A.card : ℝ)⁻¹ * ∑ y ∈ A, (c - f y) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, hvar]
    linarith [sq_nonneg (c - p)]
  have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hcard_pos)
  have hL : (A.card : ℝ) * ((A.card : ℝ)⁻¹ * ∑ y ∈ A, (p - f y) ^ 2) =
      ∑ y ∈ A, (p - f y) ^ 2 := by
    field_simp [hcard_ne]
  have hR : (A.card : ℝ) * ((A.card : ℝ)⁻¹ * ∑ y ∈ A, (c - f y) ^ 2) =
      ∑ y ∈ A, (c - f y) ^ 2 := by
    field_simp [hcard_ne]
  linarith

/-- Local Dirichlet energy at a vertex `x`: `E_x(f) = ∑_{y ~ x} (f x - f y)^2`. -/
def localEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) (x : V) : ℝ :=
  ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2

/-- Total Dirichlet energy of a graph: `E(f) = (1/2) ∑_x E_x(f)`. -/
noncomputable def totalEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : V, localEnergy G f x

/-- Degree-weighted `L^2` squared norm: `‖h‖_d^2 = ∑_x d_x h_x^2`. -/
def degreeNormSq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : V → ℝ) : ℝ :=
  ∑ x : V, (G.degree x : ℝ) * (h x) ^ 2

private lemma sum_neighbor_Z_weight_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Z : Finset V) (η : ℝ)
    (hZ_deg : ∀ x : V, ((G.neighborFinset x ∩ Z).card : ℝ) ≤ η * (G.degree x : ℝ))
    (w : V → ℝ) (hw : ∀ y, 0 ≤ w y) :
    ∑ x ∈ Z, ∑ y ∈ G.neighborFinset x, w y ≤ η * ∑ y : V, (G.degree y : ℝ) * w y := by
  have hswap :
      ∑ x ∈ Z, ∑ y ∈ G.neighborFinset x, w y =
        ∑ y : V, ((G.neighborFinset y ∩ Z).card : ℝ) * w y := by
    have h1 : ∀ x : V, ∑ y ∈ G.neighborFinset x, w y =
        ∑ y : V, if G.Adj x y then w y else 0 := by
      intro x
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y
      simp [SimpleGraph.mem_neighborFinset]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h2 : ∑ x ∈ Z, (if G.Adj x y then w y else 0) =
        ∑ _x ∈ G.neighborFinset y ∩ Z, w y := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x
      simp [SimpleGraph.mem_neighborFinset, G.adj_comm, and_comm]
    rw [h2, Finset.sum_const, nsmul_eq_mul]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  calc ((G.neighborFinset y ∩ Z).card : ℝ) * w y
      ≤ (η * (G.degree y : ℝ)) * w y := mul_le_mul_of_nonneg_right (hZ_deg y) (hw y)
    _ = η * ((G.degree y : ℝ) * w y) := by ring

/-- **Vertex Deletion Energy Decomposition (Lemma 5.1, core of (5.1))**:
If every vertex has at most an `η`-fraction (`η ≤ 1/4`) of neighbors in `Z`, and `f = g + h`
satisfies the factor-2 surviving-neighbor extension property on `Z` (which holds both for
averaging and for majority rounding of indicators), then
`∑_{x ∈ Z} (E_x(f) + d_x h_x^2) ≤ 22 ∑_{x ∈ Z} E_x(g) + 28 η ‖h‖_d^2`. -/
theorem vertex_deletion_energy_decomp
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Z : Finset V) (η : ℝ)
    (hη_le : η ≤ 1 / 4)
    (hZ_deg : ∀ x : V, ((G.neighborFinset x ∩ Z).card : ℝ) ≤ η * (G.degree x : ℝ))
    (f g h : V → ℝ) (hdecomp : ∀ x, f x = g x + h x)
    (hext : ∀ x ∈ Z, ∀ c : ℝ,
      ∑ y ∈ G.neighborFinset x \ Z, (f x - f y) ^ 2 ≤
        2 * ∑ y ∈ G.neighborFinset x \ Z, (c - f y) ^ 2) :
    ∑ x ∈ Z, (localEnergy G f x + (G.degree x : ℝ) * (h x) ^ 2) ≤
      22 * ∑ x ∈ Z, localEnergy G g x + 28 * η * degreeNormSq G h := by
  -- Step 1: bound ∑_{x ∈ Z} ∑_{y ∈ N(x) \ Z} (g x - f y)^2.
  have hgf_surv : ∀ x ∈ Z,
      ∑ y ∈ G.neighborFinset x \ Z, (g x - f y) ^ 2 ≤
        2 * localEnergy G g x + 2 * ∑ y ∈ G.neighborFinset x, (h y) ^ 2 := by
    intro x _
    calc ∑ y ∈ G.neighborFinset x \ Z, (g x - f y) ^ 2
        ≤ ∑ y ∈ G.neighborFinset x, (g x - f y) ^ 2 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => ?_
            exact sq_nonneg _
      _ ≤ ∑ y ∈ G.neighborFinset x, (2 * (g x - g y) ^ 2 + 2 * (h y) ^ 2) := by
            refine Finset.sum_le_sum fun y _ => ?_
            have h1 : g x - f y = (g x - g y) - h y := by linarith [hdecomp y]
            rw [h1]
            nlinarith [sq_nonneg ((g x - g y) + h y)]
      _ = 2 * localEnergy G g x + 2 * ∑ y ∈ G.neighborFinset x, (h y) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            rfl
  have hZ_h_sum :
      ∑ x ∈ Z, ∑ y ∈ G.neighborFinset x, (h y) ^ 2 ≤ η * degreeNormSq G h :=
    sum_neighbor_Z_weight_le G Z η hZ_deg (fun y => (h y) ^ 2) (fun y => sq_nonneg _)
  have hgf_sum :
      ∑ x ∈ Z, ∑ y ∈ G.neighborFinset x \ Z, (g x - f y) ^ 2 ≤
        2 * ∑ x ∈ Z, localEnergy G g x + 2 * η * degreeNormSq G h := by
    calc ∑ x ∈ Z, ∑ y ∈ G.neighborFinset x \ Z, (g x - f y) ^ 2
        ≤ ∑ x ∈ Z, (2 * localEnergy G g x + 2 * ∑ y ∈ G.neighborFinset x, (h y) ^ 2) :=
            Finset.sum_le_sum hgf_surv
      _ = 2 * ∑ x ∈ Z, localEnergy G g x + 2 * ∑ x ∈ Z, ∑ y ∈ G.neighborFinset x, (h y) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * ∑ x ∈ Z, localEnergy G g x + 2 * (η * degreeNormSq G h) := by linarith
      _ = 2 * ∑ x ∈ Z, localEnergy G g x + 2 * η * degreeNormSq G h := by ring
  -- Step 2: surviving-neighbor energy on Z.
  have hsurv_energy :
      ∑ x ∈ Z, ∑ y ∈ G.neighborFinset x \ Z, (f x - f y) ^ 2 ≤
        4 * ∑ x ∈ Z, localEnergy G g x + 4 * η * degreeNormSq G h := by
    calc ∑ x ∈ Z, ∑ y ∈ G.neighborFinset x \ Z, (f x - f y) ^ 2
        ≤ ∑ x ∈ Z, (2 * ∑ y ∈ G.neighborFinset x \ Z, (g x - f y) ^ 2) :=
            Finset.sum_le_sum fun x hx => hext x hx (g x)
      _ = 2 * ∑ x ∈ Z, ∑ y ∈ G.neighborFinset x \ Z, (g x - f y) ^ 2 := by
            rw [← Finset.mul_sum]
      _ ≤ 4 * ∑ x ∈ Z, localEnergy G g x + 4 * η * degreeNormSq G h := by linarith
  -- Step 3: degree-weighted h^2 on Z using |N(x) \ Z| ≥ (3/4) d_x.
  have hh_Z :
      ∑ x ∈ Z, (G.degree x : ℝ) * (h x) ^ 2 ≤
        16 * ∑ x ∈ Z, localEnergy G g x + 16 * η * degreeNormSq G h := by
    have hpt : ∀ x ∈ Z,
        (G.degree x : ℝ) * (h x) ^ 2 ≤
          8 * ∑ y ∈ G.neighborFinset x \ Z, (g x - f y) ^ 2 := by
      intro x hx
      have hcard_split :
          ((G.neighborFinset x \ Z).card : ℝ) + ((G.neighborFinset x ∩ Z).card : ℝ) =
            (G.degree x : ℝ) := by
        have hnat := Finset.card_sdiff_add_card_inter (G.neighborFinset x) Z
        have hdeg : (G.neighborFinset x).card = G.degree x := G.card_neighborFinset_eq_degree x
        rw [hdeg] at hnat
        exact_mod_cast hnat
      have hsurv_card : (3 / 4 : ℝ) * (G.degree x : ℝ) ≤ ((G.neighborFinset x \ Z).card : ℝ) := by
        have hd0 : (0 : ℝ) ≤ (G.degree x : ℝ) := Nat.cast_nonneg _
        nlinarith [hZ_deg x]
      have htri :
          ((G.neighborFinset x \ Z).card : ℝ) * (h x) ^ 2 ≤
            6 * ∑ y ∈ G.neighborFinset x \ Z, (g x - f y) ^ 2 := by
        calc ((G.neighborFinset x \ Z).card : ℝ) * (h x) ^ 2
            = ∑ _y ∈ G.neighborFinset x \ Z, (h x) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ y ∈ G.neighborFinset x \ Z, (2 * (f x - f y) ^ 2 + 2 * (g x - f y) ^ 2) := by
                refine Finset.sum_le_sum fun y _ => ?_
                have h1 : h x = (f x - f y) - (g x - f y) := by linarith [hdecomp x]
                rw [h1]
                nlinarith [sq_nonneg ((f x - f y) + (g x - f y))]
          _ = 2 * ∑ y ∈ G.neighborFinset x \ Z, (f x - f y) ^ 2 +
              2 * ∑ y ∈ G.neighborFinset x \ Z, (g x - f y) ^ 2 := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ 2 * (2 * ∑ y ∈ G.neighborFinset x \ Z, (g x - f y) ^ 2) +
              2 * ∑ y ∈ G.neighborFinset x \ Z, (g x - f y) ^ 2 := by
                linarith [hext x hx (g x)]
          _ = 6 * ∑ y ∈ G.neighborFinset x \ Z, (g x - f y) ^ 2 := by ring
      have hsq : 0 ≤ (h x) ^ 2 := sq_nonneg _
      nlinarith
    calc ∑ x ∈ Z, (G.degree x : ℝ) * (h x) ^ 2
        ≤ ∑ x ∈ Z, (8 * ∑ y ∈ G.neighborFinset x \ Z, (g x - f y) ^ 2) := Finset.sum_le_sum hpt
      _ = 8 * ∑ x ∈ Z, ∑ y ∈ G.neighborFinset x \ Z, (g x - f y) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ 16 * ∑ x ∈ Z, localEnergy G g x + 16 * η * degreeNormSq G h := by linarith
  -- Step 4: edges inside Z.
  have hZ_internal :
      ∑ x ∈ Z, ∑ y ∈ G.neighborFinset x ∩ Z, (f x - f y) ^ 2 ≤
        2 * ∑ x ∈ Z, localEnergy G g x + 8 * η * degreeNormSq G h := by
    have hpt : ∀ x ∈ Z,
        ∑ y ∈ G.neighborFinset x ∩ Z, (f x - f y) ^ 2 ≤
          2 * localEnergy G g x +
          4 * ((G.neighborFinset x ∩ Z).card : ℝ) * (h x) ^ 2 +
          4 * ∑ y ∈ G.neighborFinset x, (h y) ^ 2 := by
      intro x _
      have h1 :
          ∑ y ∈ G.neighborFinset x ∩ Z, (f x - f y) ^ 2 ≤
            ∑ y ∈ G.neighborFinset x ∩ Z,
              (2 * (g x - g y) ^ 2 + 4 * (h x) ^ 2 + 4 * (h y) ^ 2) := by
        refine Finset.sum_le_sum fun y _ => ?_
        have hfg : f x - f y = (g x - g y) + (h x - h y) := by
          linarith [hdecomp x, hdecomp y]
        rw [hfg]
        nlinarith [sq_nonneg ((g x - g y) - (h x - h y)), sq_nonneg (h x + h y)]
      have hsub1 :
          ∑ y ∈ G.neighborFinset x ∩ Z, (g x - g y) ^ 2 ≤ localEnergy G g x := by
        refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun _ _ _ => ?_
        exact sq_nonneg _
      have hsub2 :
          ∑ y ∈ G.neighborFinset x ∩ Z, (h y) ^ 2 ≤ ∑ y ∈ G.neighborFinset x, (h y) ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun _ _ _ => ?_
        exact sq_nonneg _
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h1
      linarith
    have hdiag :
        ∑ x ∈ Z, ((G.neighborFinset x ∩ Z).card : ℝ) * (h x) ^ 2 ≤ η * degreeNormSq G h := by
      calc ∑ x ∈ Z, ((G.neighborFinset x ∩ Z).card : ℝ) * (h x) ^ 2
          ≤ ∑ x ∈ Z, (η * (G.degree x : ℝ)) * (h x) ^ 2 :=
              Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hZ_deg x) (sq_nonneg _)
        _ = η * ∑ x ∈ Z, (G.degree x : ℝ) * (h x) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => by ring
        _ ≤ η * degreeNormSq G h := by
              by_cases hne : ∃ x : V, 0 < G.degree x
              · have hη0 : 0 ≤ η := by
                  rcases hne with ⟨x, hx⟩
                  have hpos : (0 : ℝ) < (G.degree x : ℝ) := Nat.cast_pos.mpr hx
                  have h0 : (0 : ℝ) ≤ ((G.neighborFinset x ∩ Z).card : ℝ) := Nat.cast_nonneg _
                  nlinarith [hZ_deg x]
                refine mul_le_mul_of_nonneg_left ?_ hη0
                refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Z) fun x _ _ => ?_
                exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
              · push Not at hne
                have hzero : degreeNormSq G h = 0 := by
                  unfold degreeNormSq
                  refine Finset.sum_eq_zero fun x _ => ?_
                  have hx0 : G.degree x = 0 := Nat.eq_zero_of_le_zero (hne x)
                  simp [hx0]
                have hzeroZ : ∑ x ∈ Z, (G.degree x : ℝ) * (h x) ^ 2 = 0 := by
                  refine Finset.sum_eq_zero fun x _ => ?_
                  have hx0 : G.degree x = 0 := Nat.eq_zero_of_le_zero (hne x)
                  simp [hx0]
                rw [hzero, hzeroZ]
    calc ∑ x ∈ Z, ∑ y ∈ G.neighborFinset x ∩ Z, (f x - f y) ^ 2
        ≤ ∑ x ∈ Z, (2 * localEnergy G g x +
            4 * ((G.neighborFinset x ∩ Z).card : ℝ) * (h x) ^ 2 +
            4 * ∑ y ∈ G.neighborFinset x, (h y) ^ 2) := Finset.sum_le_sum hpt
      _ = 2 * ∑ x ∈ Z, localEnergy G g x +
          4 * ∑ x ∈ Z, ((G.neighborFinset x ∩ Z).card : ℝ) * (h x) ^ 2 +
          4 * ∑ x ∈ Z, ∑ y ∈ G.neighborFinset x, (h y) ^ 2 := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
      _ ≤ 2 * ∑ x ∈ Z, localEnergy G g x + 4 * (η * degreeNormSq G h) +
          4 * (η * degreeNormSq G h) := by linarith
      _ = 2 * ∑ x ∈ Z, localEnergy G g x + 8 * η * degreeNormSq G h := by ring
  -- Step 5: split localEnergy on Z into surviving + internal neighbors and sum.
  have hlocal_split : ∀ x : V,
      localEnergy G f x =
        (∑ y ∈ G.neighborFinset x \ Z, (f x - f y) ^ 2) +
        (∑ y ∈ G.neighborFinset x ∩ Z, (f x - f y) ^ 2) := by
    intro x
    unfold localEnergy
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter (G.neighborFinset x) Z),
      Finset.sdiff_union_inter]
  simp_rw [Finset.sum_add_distrib, hlocal_split, Finset.sum_add_distrib]
  linarith

/-- **Lemma 5.1, Equation (5.1)**:
Combining `vertex_deletion_energy_decomp` with the low-frequency energy localization
`∑_{x ∈ Z} E_x(g) ≤ η E(f)` and high-frequency norm bound `‖h‖_d^2 ≤ 2 E(f)` yields
`∑_{x ∈ Z} (E_x(f) + d_x h_x^2) ≤ 78 η E(f)`. -/
theorem lemma51_energy_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Z : Finset V) (η : ℝ)
    (hη_nn : 0 ≤ η) (hη_le : η ≤ 1 / 4)
    (hZ_deg : ∀ x : V, ((G.neighborFinset x ∩ Z).card : ℝ) ≤ η * (G.degree x : ℝ))
    (f g h : V → ℝ) (hdecomp : ∀ x, f x = g x + h x)
    (hext : ∀ x ∈ Z, ∀ c : ℝ,
      ∑ y ∈ G.neighborFinset x \ Z, (f x - f y) ^ 2 ≤
        2 * ∑ y ∈ G.neighborFinset x \ Z, (c - f y) ^ 2)
    (hg_loc : ∑ x ∈ Z, localEnergy G g x ≤ η * totalEnergy G f)
    (hh_norm : degreeNormSq G h ≤ 2 * totalEnergy G f) :
    ∑ x ∈ Z, (localEnergy G f x + (G.degree x : ℝ) * (h x) ^ 2) ≤
      78 * η * totalEnergy G f := by
  have hcore := vertex_deletion_energy_decomp G Z η hη_le hZ_deg f g h hdecomp hext
  nlinarith

/-- Degree-volume bound for majority extension on deleted vertices (Lemma 5.1, Sec 5):
if `S*` extends `S ⊆ V \ Z` to `Z` by majority on surviving neighbors, then
`vol(S*) ≤ (1 + 2 η / (1 - η)) vol(S)`. -/
theorem lemma51_majority_volume_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Z S S_star : Finset V) (η : ℝ)
    (hη_lt : η < 1)
    (hZ_deg : ∀ x : V, ((G.neighborFinset x ∩ Z).card : ℝ) ≤ η * (G.degree x : ℝ))
    (hagree : S_star \ Z = S)
    (hmaj : ∀ x ∈ S_star ∩ Z,
      ((G.neighborFinset x \ Z).card : ℝ) ≤ 2 * ((G.neighborFinset x ∩ S).card : ℝ)) :
    ∑ x ∈ S_star, (G.degree x : ℝ) ≤
      (1 + 2 * η / (1 - η)) * ∑ y ∈ S, (G.degree y : ℝ) := by
  have h1mη_pos : 0 < 1 - η := sub_pos.mpr hη_lt
  have hleft :
      (1 - η) * ∑ x ∈ S_star ∩ Z, (G.degree x : ℝ) ≤
        2 * ∑ x ∈ S_star ∩ Z, ((G.neighborFinset x ∩ S).card : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have hcard_split :
        ((G.neighborFinset x \ Z).card : ℝ) + ((G.neighborFinset x ∩ Z).card : ℝ) =
          (G.degree x : ℝ) := by
      have hnat := Finset.card_sdiff_add_card_inter (G.neighborFinset x) Z
      have hdeg : (G.neighborFinset x).card = G.degree x := G.card_neighborFinset_eq_degree x
      rw [hdeg] at hnat
      exact_mod_cast hnat
    linarith [hZ_deg x, hmaj x hx]
  have hdouble :
      ∑ x ∈ S_star ∩ Z, ((G.neighborFinset x ∩ S).card : ℝ) =
        ∑ y ∈ S, ((G.neighborFinset y ∩ (S_star ∩ Z)).card : ℝ) := by
    have h1 : ∀ x : V, ((G.neighborFinset x ∩ S).card : ℝ) =
        ∑ y ∈ S, if G.Adj x y then (1 : ℝ) else 0 := by
      intro x
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext y
      simp [SimpleGraph.mem_neighborFinset, and_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext x
    simp [SimpleGraph.mem_neighborFinset, G.adj_comm, and_comm]
  have hright :
      ∑ y ∈ S, ((G.neighborFinset y ∩ (S_star ∩ Z)).card : ℝ) ≤
        η * ∑ y ∈ S, (G.degree y : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have hsub : G.neighborFinset y ∩ (S_star ∩ Z) ⊆ G.neighborFinset y ∩ Z := by
      intro x hx
      simp only [Finset.mem_inter] at hx ⊢
      exact ⟨hx.1, hx.2.2⟩
    have hcard : ((G.neighborFinset y ∩ (S_star ∩ Z)).card : ℝ) ≤
        ((G.neighborFinset y ∩ Z).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hcard.trans (hZ_deg y)
  have hSZ_bound :
      ∑ x ∈ S_star ∩ Z, (G.degree x : ℝ) ≤
        (2 * η / (1 - η)) * ∑ y ∈ S, (G.degree y : ℝ) := by
    have hcomb : (1 - η) * ∑ x ∈ S_star ∩ Z, (G.degree x : ℝ) ≤
        2 * η * ∑ y ∈ S, (G.degree y : ℝ) := by
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ h1mη_pos]
    linarith
  have hsplit :
      ∑ x ∈ S_star, (G.degree x : ℝ) =
        (∑ x ∈ S, (G.degree x : ℝ)) + ∑ x ∈ S_star ∩ Z, (G.degree x : ℝ) := by
    rw [← hagree, ← Finset.sum_union (Finset.disjoint_sdiff_inter S_star Z),
      Finset.sdiff_union_inter]
  rw [hsplit]
  linarith

/-- **Lemma 5.1, Equation (5.2)**:
For `B ⊆ Z` and an indicator `f = g + h` with minimum degree `c_deg * D` on `B`,
walk-localization `∑_{x ∈ B} d_x g_x^2 ≤ β ‖g‖_d^2`, Poincare bound `‖g‖_d^2 ≤ C_P T^2 E(f)`,
and (5.1) bound `∑_{x ∈ Z} d_x h_x^2 ≤ C_h η E(f)`, we have
`c_deg * D * |B ∩ {f = 1}| ≤ (2 β C_P T^2 + 2 C_h η) E(f)`. -/
theorem lemma51_small_set_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Z B : Finset V) (hBZ : B ⊆ Z)
    (f g h : V → ℝ) (hdecomp : ∀ x, f x = g x + h x)
    (D c_deg β C_P T C_h η : ℝ) (hβ : 0 ≤ β)
    (hdegB : ∀ x ∈ B, c_deg * D ≤ (G.degree x : ℝ))
    (hlocB : ∑ x ∈ B, (G.degree x : ℝ) * (g x) ^ 2 ≤ β * degreeNormSq G g)
    (hpoinc : degreeNormSq G g ≤ C_P * T ^ 2 * totalEnergy G f)
    (hhZ : ∑ x ∈ Z, (G.degree x : ℝ) * (h x) ^ 2 ≤ C_h * η * totalEnergy G f) :
    c_deg * D * ((B.filter (fun x => f x = 1)).card : ℝ) ≤
      (2 * β * C_P * T ^ 2 + 2 * C_h * η) * totalEnergy G f := by
  let BS := B.filter (fun x => f x = 1)
  have h1 : c_deg * D * (BS.card : ℝ) ≤ ∑ x ∈ BS, (G.degree x : ℝ) := by
    calc c_deg * D * (BS.card : ℝ)
        = ∑ _x ∈ BS, (c_deg * D) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ BS, (G.degree x : ℝ) :=
          Finset.sum_le_sum fun x hx => hdegB x (Finset.mem_filter.mp hx).1
  have h2 :
      ∑ x ∈ BS, (G.degree x : ℝ) ≤
        2 * ∑ x ∈ B, (G.degree x : ℝ) * (g x) ^ 2 +
        2 * ∑ x ∈ Z, (G.degree x : ℝ) * (h x) ^ 2 := by
    have hpt : ∀ x ∈ BS,
        (G.degree x : ℝ) ≤
          2 * ((G.degree x : ℝ) * (g x) ^ 2) + 2 * ((G.degree x : ℝ) * (h x) ^ 2) := by
      intro x hx
      have hfx : f x = 1 := (Finset.mem_filter.mp hx).2
      have hgh : g x + h x = 1 := by linarith [hdecomp x]
      have hsq : (1 : ℝ) ≤ 2 * (g x) ^ 2 + 2 * (h x) ^ 2 := by
        nlinarith [sq_nonneg (g x - h x)]
      have hd : (0 : ℝ) ≤ (G.degree x : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hBS_le :
        ∑ x ∈ BS, (G.degree x : ℝ) ≤
          2 * ∑ x ∈ BS, (G.degree x : ℝ) * (g x) ^ 2 +
          2 * ∑ x ∈ BS, (G.degree x : ℝ) * (h x) ^ 2 := by
      calc ∑ x ∈ BS, (G.degree x : ℝ)
          ≤ ∑ x ∈ BS, (2 * ((G.degree x : ℝ) * (g x) ^ 2) +
              2 * ((G.degree x : ℝ) * (h x) ^ 2)) := Finset.sum_le_sum hpt
        _ = 2 * ∑ x ∈ BS, (G.degree x : ℝ) * (g x) ^ 2 +
            2 * ∑ x ∈ BS, (G.degree x : ℝ) * (h x) ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hg_sub : ∑ x ∈ BS, (G.degree x : ℝ) * (g x) ^ 2 ≤
        ∑ x ∈ B, (G.degree x : ℝ) * (g x) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ B) fun x _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hh_sub : ∑ x ∈ BS, (G.degree x : ℝ) * (h x) ^ 2 ≤
        ∑ x ∈ Z, (G.degree x : ℝ) * (h x) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ B).trans hBZ) fun x _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    linarith
  have h3 : β * degreeNormSq G g ≤ β * (C_P * T ^ 2 * totalEnergy G f) :=
    mul_le_mul_of_nonneg_left hpoinc hβ
  linarith

/-! ## Section 3: Lemma 5.2 (Smooth Cubic Cutoff and Linear-Operator Telescoping) -/

/-- The `C^1` clamped cubic step function `φ(t) = 3 t^2 - 2 t^3` on `[0, 1]`,
extended constantly by `0` on `(-∞, 0]` and by `1` on `[1, ∞)`. -/
noncomputable def smoothStep (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else 3 * t ^ 2 - 2 * t ^ 3

/-- Clamping characterization of `smoothStep`. -/
theorem smoothStep_eq_clamp (t : ℝ) :
    smoothStep t = 3 * (max 0 (min 1 t)) ^ 2 - 2 * (max 0 (min 1 t)) ^ 3 := by
  unfold smoothStep
  split_ifs with h0 h1
  · have hmin : min (1 : ℝ) t = t := min_eq_right (by linarith)
    rw [hmin, max_eq_left h0]
    norm_num
  · have hmin : min (1 : ℝ) t = 1 := min_eq_left h1
    rw [hmin, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  · have hmin : min (1 : ℝ) t = t := min_eq_right (le_of_not_ge h1)
    rw [hmin, max_eq_right (le_of_not_ge h0)]

/-- Reflection symmetry `φ(1 - t) = 1 - φ(t)`. -/
theorem smoothStep_one_sub (t : ℝ) : smoothStep (1 - t) = 1 - smoothStep t := by
  unfold smoothStep
  split_ifs <;> linarith

/-- `smoothStep t` always lies in `[0, 1]`. -/
theorem smoothStep_mem_Icc (t : ℝ) : 0 ≤ smoothStep t ∧ smoothStep t ≤ 1 := by
  rw [smoothStep_eq_clamp]
  set s := max (0 : ℝ) (min 1 t)
  have hs0 : 0 ≤ s := le_max_left 0 _
  have hs1 : s ≤ 1 := max_le (by norm_num) (min_le_left 1 t)
  constructor
  · have hfact : 3 * s ^ 2 - 2 * s ^ 3 = s ^ 2 * (3 - 2 * s) := by ring
    rw [hfact]
    exact mul_nonneg (sq_nonneg s) (by linarith)
  · have hfact : 1 - (3 * s ^ 2 - 2 * s ^ 3) = (1 - s) ^ 2 * (1 + 2 * s) := by ring
    have hnn : 0 ≤ (1 - s) ^ 2 * (1 + 2 * s) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith

/-- Quadratic proximity of `smoothStep` at `0`: `|φ(g) - 0| ≤ 3 g^2`. -/
theorem smoothStep_approx_zero (g : ℝ) : |smoothStep g - 0| ≤ 3 * g ^ 2 := by
  rw [sub_zero, abs_of_nonneg (smoothStep_mem_Icc g).1]
  unfold smoothStep
  split_ifs with h0 h1
  · nlinarith [sq_nonneg g]
  · nlinarith
  · have hg0 : 0 ≤ g := le_of_not_ge h0
    nlinarith [sq_nonneg g]

/-- Quadratic proximity of `smoothStep` at `1`: `|φ(g) - 1| ≤ 3 (g - 1)^2`. -/
theorem smoothStep_approx_one (g : ℝ) : |smoothStep g - 1| ≤ 3 * (g - 1) ^ 2 := by
  have h1 : |smoothStep g - 1| = |smoothStep (1 - g) - 0| := by
    rw [smoothStep_one_sub, sub_zero, ← abs_neg]
    congr 1
    ring
  rw [h1]
  have h2 := smoothStep_approx_zero (1 - g)
  have hsq : (1 - g) ^ 2 = (g - 1) ^ 2 := by ring
  rw [hsq] at h2
  exact h2

/-- Unified quadratic proximity to either indicator value `f ∈ {0, 1}`. -/
theorem smoothStep_approx_indicator {f : ℝ} (hf : f ∈ ({0, 1} : Set ℝ)) (g : ℝ) :
    |smoothStep g - f| ≤ 3 * (g - f) ^ 2 := by
  rcases hf with rfl | rfl
  · simpa using smoothStep_approx_zero g
  · exact smoothStep_approx_one g

private lemma smoothStep_lip_zero (a b : ℝ) :
    |smoothStep a - smoothStep b| ≤ 6 * |a - b| * (|a| + |a - b|) := by
  rw [smoothStep_eq_clamp a, smoothStep_eq_clamp b]
  set ta := max (0 : ℝ) (min 1 a)
  set tb := max (0 : ℝ) (min 1 b)
  have hta0 : 0 ≤ ta := le_max_left 0 _
  have hta1 : ta ≤ 1 := max_le (by norm_num) (min_le_left 1 a)
  have htb0 : 0 ≤ tb := le_max_left 0 _
  have htb1 : tb ≤ 1 := max_le (by norm_num) (min_le_left 1 b)
  have hfactor :
      (3 * ta ^ 2 - 2 * ta ^ 3) - (3 * tb ^ 2 - 2 * tb ^ 3) =
        (ta - tb) * (3 * (ta + tb) - 2 * (ta ^ 2 + ta * tb + tb ^ 2)) := by
    ring
  rw [hfactor, abs_mul]
  have hcoeff_nn : 0 ≤ 3 * (ta + tb) - 2 * (ta ^ 2 + ta * tb + tb ^ 2) := by
    have hid :
        3 * (ta + tb) - 2 * (ta ^ 2 + ta * tb + tb ^ 2) =
          2 * ta * (1 - ta) + 2 * tb * (1 - tb) + ta * (1 - tb) + tb * (1 - ta) := by
      ring
    rw [hid]
    nlinarith
  have hcoeff_le : 3 * (ta + tb) - 2 * (ta ^ 2 + ta * tb + tb ^ 2) ≤ 3 * (ta + tb) := by
    nlinarith
  rw [abs_of_nonneg hcoeff_nn]
  -- Clamping is 1-Lipschitz: |ta - tb| ≤ |a - b|.
  have hclamp_lip : |ta - tb| ≤ |a - b| := by
    have h1 : |min (1 : ℝ) a - min 1 b| ≤ |a - b| := by
      rw [min_def, min_def]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
    have h2 : |max (0 : ℝ) (min 1 a) - max 0 (min 1 b)| ≤ |min 1 a - min 1 b| := by
      rw [max_def, max_def]
      split_ifs <;> rw [abs_le] <;> constructor <;>
        linarith [le_abs_self (min 1 a - min 1 b), neg_le_abs (min 1 a - min 1 b)]
    exact h2.trans h1
  -- Clamping shrinks absolute value: ta ≤ |a| and tb ≤ |b| ≤ |a| + |a - b|.
  have hta_abs : ta ≤ |a| := by
    refine max_le (abs_nonneg a) ?_
    exact (min_le_right 1 a).trans (le_abs_self a)
  have htb_abs : tb ≤ |b| := by
    refine max_le (abs_nonneg b) ?_
    exact (min_le_right 1 b).trans (le_abs_self b)
  have hb_tri : |b| ≤ |a| + |a - b| := by
    have h := abs_sub a (a - b)
    rwa [sub_sub_cancel] at h
  have hsum_le : 3 * (ta + tb) ≤ 6 * (|a| + |a - b|) := by
    have h0 : 0 ≤ |a - b| := abs_nonneg _
    linarith
  calc |ta - tb| * (3 * (ta + tb) - 2 * (ta ^ 2 + ta * tb + tb ^ 2))
      ≤ |a - b| * (3 * (ta + tb)) :=
        mul_le_mul hclamp_lip hcoeff_le hcoeff_nn (abs_nonneg _)
    _ ≤ |a - b| * (6 * (|a| + |a - b|)) :=
        mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
    _ = 6 * |a - b| * (|a| + |a - b|) := by ring

/-- **Refined Lipschitz Estimate for `smoothStep` (Lemma 5.2, Sec 5)**:
For any `f ∈ {0, 1}` and any `g_x, g_u : ℝ`,
`|φ(g_x) - φ(g_u)| ≤ 6 |g_x - g_u| (|g_x - f| + |g_x - g_u|)`. -/
theorem smoothStep_lip_refined {f : ℝ} (hf : f ∈ ({0, 1} : Set ℝ)) (g_x g_u : ℝ) :
    |smoothStep g_x - smoothStep g_u| ≤ 6 * |g_x - g_u| * (|g_x - f| + |g_x - g_u|) := by
  rcases hf with rfl | rfl
  · simpa using smoothStep_lip_zero g_x g_u
  · have hsym :
        |smoothStep g_x - smoothStep g_u| =
          |smoothStep (1 - g_x) - smoothStep (1 - g_u)| := by
      rw [smoothStep_one_sub g_x, smoothStep_one_sub g_u, ← abs_neg]
      congr 1
      ring
    rw [hsym]
    have h0 := smoothStep_lip_zero (1 - g_x) (1 - g_u)
    have hd1 : |(1 - g_x) - (1 - g_u)| = |g_x - g_u| := by
      rw [← abs_neg]
      congr 1
      ring
    have hd2 : |1 - g_x| = |g_x - 1| := by
      rw [← abs_neg]
      congr 1
      ring
    rw [hd1, hd2] at h0
    exact h0

/-- **Linear-Operator Telescoping Identity (Lemma 5.2, Sec 5)**:
For any linear operator `P : (V → ℝ) →ₗ[ℝ] (V → ℝ)`, any `j ≥ 1`, and
`y := ∑ i ∈ Finset.Ico 1 j, (P^[i]) z`, we have `P z = (y - P y) + (P^[j]) z`. -/
theorem linear_operator_telescoping {V : Type*}
    (P : (V → ℝ) →ₗ[ℝ] (V → ℝ)) (z : V → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    let y := ∑ i ∈ Finset.Ico 1 j, (P^[i]) z
    P z = (y - P y) + (P^[j]) z := by
  induction j, hj using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    intro y
    have hy_split :
        y = (∑ i ∈ Finset.Ico 1 k, (P^[i]) z) + (P^[k]) z :=
      Finset.sum_Ico_succ_top hk (fun i => (P^[i]) z)
    rw [hy_split, map_add]
    have hiter : P ((P^[k]) z) = (P^[k + 1]) z :=
      (Function.iterate_succ_apply' P k z).symm
    rw [hiter]
    dsimp only at ih
    ext x
    have ihx := congrFun ih x
    simp only [Pi.add_apply, Pi.sub_apply] at ihx ⊢
    linarith

/-- **Lemma 5.2 Cauchy-Schwarz Laplacian Pairing Bound (Sec 5, p. 7)**:
For any finite simple graph `G`, indicator `f = g + h`, and vector `y : V → ℝ`,
`|∑_x φ(g_x) ∑_{u ~ x} (y_x - y_u)| ≤ 12 (∑_x y_x^2 E_x(g))^{1/2} (‖h‖_d^2 + E(g))^{1/2}`. -/
theorem lemma52_smoothStep_laplacian_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f g h y : V → ℝ)
    (hf : ∀ x, f x ∈ ({0, 1} : Set ℝ))
    (hdecomp : ∀ x, f x = g x + h x) :
    |∑ x : V, smoothStep (g x) * ∑ u ∈ G.neighborFinset x, (y x - y u)| ≤
      12 * Real.sqrt (∑ x : V, (y x) ^ 2 * localEnergy G g x) *
        Real.sqrt (degreeNormSq G h + totalEnergy G g) := by
  -- Step 1: symmetrize the edge sum to ∑_x ∑_{u ~ x} (φ(g_x) - φ(g_u)) y_x.
  have hsym :
      ∑ x : V, smoothStep (g x) * ∑ u ∈ G.neighborFinset x, (y x - y u) =
        ∑ x : V, ∑ u ∈ G.neighborFinset x, (smoothStep (g x) - smoothStep (g u)) * y x := by
    have h1 : ∀ x : V,
        smoothStep (g x) * ∑ u ∈ G.neighborFinset x, (y x - y u) =
          (∑ u ∈ G.neighborFinset x, smoothStep (g x) * y x) -
          (∑ u ∈ G.neighborFinset x, smoothStep (g x) * y u) := by
      intro x
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => by ring
    simp_rw [h1, Finset.sum_sub_distrib]
    have hswap :
        ∑ x : V, ∑ u ∈ G.neighborFinset x, smoothStep (g x) * y u =
          ∑ x : V, ∑ u ∈ G.neighborFinset x, smoothStep (g u) * y x := by
      have hconv : ∀ a : V → V → ℝ,
          ∑ x : V, ∑ u ∈ G.neighborFinset x, a x u =
            ∑ x : V, ∑ u : V, if G.Adj x u then a x u else 0 := by
        intro a
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext u
        simp [SimpleGraph.mem_neighborFinset]
      rw [hconv, hconv, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
      by_cases hadj : G.Adj u x
      · have hadj' : G.Adj x u := (G.adj_comm u x).mp hadj
        simp [hadj, hadj']
      · have hadj' : ¬ G.Adj x u := fun h => hadj ((G.adj_comm x u).mp h)
        simp [hadj, hadj']
    rw [hswap, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => by ring
  rw [hsym]
  -- Step 2: apply smoothStep_lip_refined pointwise and fold into directed edges.
  let edges : Finset (V × V) := Finset.univ.filter (fun p => G.Adj p.1 p.2)
  have hsum_edges : ∀ F : V → V → ℝ,
      ∑ x : V, ∑ u ∈ G.neighborFinset x, F x u = ∑ p ∈ edges, F p.1 p.2 := by
    intro F
    have h1 : ∀ x : V, ∑ u ∈ G.neighborFinset x, F x u =
        ∑ u : V, if G.Adj x u then F x u else 0 := by
      intro x
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u
      simp [SimpleGraph.mem_neighborFinset]
    simp_rw [h1]
    rw [← Finset.sum_product' (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset V))]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ⟨x, u⟩
    simp [edges]
  rw [hsum_edges]
  have hlip :
      |∑ p ∈ edges, (smoothStep (g p.1) - smoothStep (g p.2)) * y p.1| ≤
        6 * ∑ p ∈ edges, (|y p.1| * |g p.1 - g p.2|) * (|h p.1| + |g p.1 - g p.2|) := by
    calc |∑ p ∈ edges, (smoothStep (g p.1) - smoothStep (g p.2)) * y p.1|
        ≤ ∑ p ∈ edges, |(smoothStep (g p.1) - smoothStep (g p.2)) * y p.1| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ edges, 6 * ((|y p.1| * |g p.1 - g p.2|) * (|h p.1| + |g p.1 - g p.2|)) := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [abs_mul]
            have hpt := smoothStep_lip_refined (hf p.1) (g p.1) (g p.2)
            have hgf : |g p.1 - f p.1| = |h p.1| := by
              have h1 : g p.1 - f p.1 = - h p.1 := by linarith [hdecomp p.1]
              rw [h1, abs_neg]
            rw [hgf] at hpt
            have hmul := mul_le_mul_of_nonneg_right hpt (abs_nonneg (y p.1))
            linarith
      _ = 6 * ∑ p ∈ edges, (|y p.1| * |g p.1 - g p.2|) * (|h p.1| + |g p.1 - g p.2|) := by
            rw [← Finset.mul_sum]
  -- Step 3: Cauchy-Schwarz on the directed edge set.
  let A : V × V → ℝ := fun p => |y p.1| * |g p.1 - g p.2|
  let B : V × V → ℝ := fun p => |h p.1| + |g p.1 - g p.2|
  have hCS_sq :
      (∑ p ∈ edges, A p * B p) ^ 2 ≤ (∑ p ∈ edges, (A p) ^ 2) * (∑ p ∈ edges, (B p) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq edges A B
  have hA_eq : ∑ p ∈ edges, (A p) ^ 2 = ∑ x : V, (y x) ^ 2 * localEnergy G g x := by
    have hpt : ∑ p ∈ edges, (A p) ^ 2 = ∑ p ∈ edges, (y p.1) ^ 2 * (g p.1 - g p.2) ^ 2 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [A]
      rw [mul_pow, sq_abs, sq_abs]
    rw [hpt, ← hsum_edges (fun x u => (y x) ^ 2 * (g x - g u) ^ 2)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum]
    rfl
  have hB_le : ∑ p ∈ edges, (B p) ^ 2 ≤ 4 * (degreeNormSq G h + totalEnergy G g) := by
    have h1 :
        ∑ p ∈ edges, (B p) ^ 2 ≤
          ∑ p ∈ edges, (2 * (h p.1) ^ 2 + 2 * (g p.1 - g p.2) ^ 2) := by
      refine Finset.sum_le_sum fun p _ => ?_
      dsimp only [B]
      have hsq1 : |h p.1| ^ 2 = (h p.1) ^ 2 := sq_abs _
      have hsq2 : |g p.1 - g p.2| ^ 2 = (g p.1 - g p.2) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|h p.1| - |g p.1 - g p.2|)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have hH_eq : ∑ p ∈ edges, (h p.1) ^ 2 = degreeNormSq G h := by
      rw [← hsum_edges (fun x _ => (h x) ^ 2)]
      unfold degreeNormSq
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree x]
    have hE_eq : ∑ p ∈ edges, (g p.1 - g p.2) ^ 2 = 2 * totalEnergy G g := by
      rw [← hsum_edges (fun x u => (g x - g u) ^ 2)]
      unfold totalEnergy localEnergy
      ring
    rw [hH_eq, hE_eq] at h1
    have hH_nn : 0 ≤ degreeNormSq G h :=
      Finset.sum_nonneg fun x _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    linarith
  have hA_nn : 0 ≤ ∑ x : V, (y x) ^ 2 * localEnergy G g x := by
    refine Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) ?_
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hHE_nn : 0 ≤ degreeNormSq G h + totalEnergy G g := by
    have h1 : 0 ≤ degreeNormSq G h :=
      Finset.sum_nonneg fun x _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have h2 : 0 ≤ totalEnergy G g := by
      unfold totalEnergy localEnergy
      exact mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  have hCS :
      ∑ p ∈ edges, A p * B p ≤
        2 * Real.sqrt (∑ x : V, (y x) ^ 2 * localEnergy G g x) *
          Real.sqrt (degreeNormSq G h + totalEnergy G g) := by
    have hprod :
        (∑ p ∈ edges, A p * B p) ^ 2 ≤
          (2 * Real.sqrt (∑ x : V, (y x) ^ 2 * localEnergy G g x) *
            Real.sqrt (degreeNormSq G h + totalEnergy G g)) ^ 2 := by
      have hsq :
          (2 * Real.sqrt (∑ x : V, (y x) ^ 2 * localEnergy G g x) *
            Real.sqrt (degreeNormSq G h + totalEnergy G g)) ^ 2 =
            (∑ x : V, (y x) ^ 2 * localEnergy G g x) *
              (4 * (degreeNormSq G h + totalEnergy G g)) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hA_nn, Real.sq_sqrt hHE_nn]
        ring
      rw [hsq]
      rw [hA_eq] at hCS_sq
      exact hCS_sq.trans (mul_le_mul_of_nonneg_left hB_le hA_nn)
    have hrhs_nn :
        0 ≤ 2 * Real.sqrt (∑ x : V, (y x) ^ 2 * localEnergy G g x) *
          Real.sqrt (degreeNormSq G h + totalEnergy G g) := by
      positivity
    exact le_of_sq_le_sq hprod hrhs_nn
  calc |∑ p ∈ edges, (smoothStep (g p.1) - smoothStep (g p.2)) * y p.1|
      ≤ 6 * ∑ p ∈ edges, A p * B p := hlip
    _ ≤ 6 * (2 * Real.sqrt (∑ x : V, (y x) ^ 2 * localEnergy G g x) *
          Real.sqrt (degreeNormSq G h + totalEnergy G g)) := by linarith
    _ = 12 * Real.sqrt (∑ x : V, (y x) ^ 2 * localEnergy G g x) *
          Real.sqrt (degreeNormSq G h + totalEnergy G g) := by ring

/-! ## Section 4: Lemma 5.3 (Monotone Fixed-Point Restoration) -/

/-- **1D Fixed-Point Restoration (Lemma 5.3, Sec 5)**:
If `r : ℝ → ℝ` is continuous on `[p - ξ, p]` (`0 ≤ ξ`) with `0 ≤ r q ≤ ξ` for all
`q ∈ [p - ξ, p]`, then there exists `q ∈ [p - ξ, p]` with `q + r q = p`. -/
theorem fixed_point_restoration (p ξ : ℝ) (hξ : 0 ≤ ξ) (r : ℝ → ℝ)
    (hr_cont : ContinuousOn r (Set.Icc (p - ξ) p))
    (hr_bounds : ∀ q ∈ Set.Icc (p - ξ) p, 0 ≤ r q ∧ r q ≤ ξ) :
    ∃ q ∈ Set.Icc (p - ξ) p, q + r q = p := by
  let F : ℝ → ℝ := fun q => q + r q
  have hab : p - ξ ≤ p := by linarith
  have hF_cont : ContinuousOn F (Set.Icc (p - ξ) p) := continuousOn_id.add hr_cont
  have hleft : F (p - ξ) ≤ p := by
    have hmem : p - ξ ∈ Set.Icc (p - ξ) p := ⟨le_rfl, hab⟩
    have hle := (hr_bounds (p - ξ) hmem).2
    dsimp only [F]
    linarith
  have hright : p ≤ F p := by
    have hmem : p ∈ Set.Icc (p - ξ) p := ⟨hab, le_rfl⟩
    have hge := (hr_bounds p hmem).1
    dsimp only [F]
    linarith
  have hp_mem : p ∈ Set.Icc (F (p - ξ)) (F p) := ⟨hleft, hright⟩
  exact intermediate_value_Icc hab hF_cont hp_mem

/-- **Multidimensional Monotone Box Fixed-Point Restoration (Lemma 5.3, Sec 5, p. 8)**:
If `r` is continuous and coordinatewise antitone on the box `{q | ∀ x, p x - ξ ≤ q x ≤ p x}`
with `0 ≤ r q x ≤ ξ`, then iterating `q ↦ p - r q` from `p` converges monotonically to a
fixed point `q*` in the box satisfying `∀ x, q* x + r q* x = p x`. -/
theorem monotone_box_fixed_point_restoration {V : Type*}
    (p : V → ℝ) (ξ : ℝ) (hξ : 0 ≤ ξ)
    (r : (V → ℝ) → (V → ℝ))
    (hr_cont : ContinuousOn r {q : V → ℝ | ∀ x, p x - ξ ≤ q x ∧ q x ≤ p x})
    (hr_bounds : ∀ q, (∀ x, p x - ξ ≤ q x ∧ q x ≤ p x) → ∀ x, 0 ≤ r q x ∧ r q x ≤ ξ)
    (hr_anti : ∀ q₁ q₂,
      (∀ x, p x - ξ ≤ q₁ x ∧ q₁ x ≤ p x) →
      (∀ x, p x - ξ ≤ q₂ x ∧ q₂ x ≤ p x) →
      (∀ x, q₁ x ≤ q₂ x) → ∀ x, r q₂ x ≤ r q₁ x) :
    ∃ q : V → ℝ, (∀ x, p x - ξ ≤ q x ∧ q x ≤ p x) ∧ ∀ x, q x + r q x = p x := by
  let Box : Set (V → ℝ) := {q : V → ℝ | ∀ x, p x - ξ ≤ q x ∧ q x ≤ p x}
  let T : (V → ℝ) → (V → ℝ) := fun q x => p x - r q x
  have hp_box : p ∈ Box := fun x => ⟨by linarith, le_rfl⟩
  have hT_box : ∀ q ∈ Box, T q ∈ Box := by
    intro q hq x
    rcases hr_bounds q hq x with ⟨h0, hle⟩
    dsimp only [T]
    constructor <;> linarith
  have hT_mono : ∀ q₁ ∈ Box, ∀ q₂ ∈ Box, (∀ x, q₁ x ≤ q₂ x) → ∀ x, T q₁ x ≤ T q₂ x := by
    intro q₁ hq₁ q₂ hq₂ hle x
    dsimp only [T]
    linarith [hr_anti q₁ q₂ hq₁ hq₂ hle x]
  let seq : ℕ → (V → ℝ) := fun n => (T^[n]) p
  have hseq_box : ∀ n, seq n ∈ Box := by
    intro n
    induction n with
    | zero => exact hp_box
    | succ k ih =>
      show (T^[k + 1]) p ∈ Box
      rw [Function.iterate_succ_apply']
      exact hT_box (seq k) ih
  have hseq_succ : ∀ n x, seq (n + 1) x ≤ seq n x := by
    intro n
    induction n with
    | zero =>
      intro x
      change p x - r p x ≤ p x
      linarith [(hr_bounds p hp_box x).1]
    | succ k ih =>
      intro x
      calc seq (k + 2) x = T (seq (k + 1)) x := congrFun (Function.iterate_succ_apply' T (k + 1) p) x
        _ ≤ T (seq k) x := hT_mono (seq (k + 1)) (hseq_box (k + 1)) (seq k) (hseq_box k) ih x
        _ = seq (k + 1) x := (congrFun (Function.iterate_succ_apply' T k p) x).symm
  have hseq_anti : ∀ x, Antitone (fun n => seq n x) := fun x =>
    antitone_nat_of_succ_le (fun n => hseq_succ n x)
  have hseq_bdd : ∀ x, BddBelow (Set.range (fun n => seq n x)) := by
    intro x
    refine ⟨p x - ξ, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hseq_box n x).1
  let qStar : V → ℝ := fun x => ⨅ n : ℕ, seq n x
  have htend_coord : ∀ x, Filter.Tendsto (fun n => seq n x) Filter.atTop (nhds (qStar x)) :=
    fun x => tendsto_atTop_ciInf (hseq_anti x) (hseq_bdd x)
  have htend : Filter.Tendsto seq Filter.atTop (nhds qStar) :=
    tendsto_pi_nhds.mpr htend_coord
  have hqStar_box : qStar ∈ Box := by
    intro x
    constructor
    · exact le_ciInf fun n => (hseq_box n x).1
    · exact (ciInf_le (hseq_bdd x) 0).trans (hseq_box 0 x).2
  have hT_cont : ContinuousOn T Box := by
    have hp_cont : ContinuousOn (fun _ : V → ℝ => p) Box := continuousOn_const
    exact hp_cont.sub hr_cont
  have htend_T : Filter.Tendsto (fun n => T (seq n)) Filter.atTop (nhds (T qStar)) :=
    (hT_cont qStar hqStar_box).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq htend
        (Filter.Eventually.of_forall hseq_box))
  have htend_shift : Filter.Tendsto (fun n => T (seq n)) Filter.atTop (nhds qStar) := by
    have hshift : (fun n => T (seq n)) = (fun n => seq (n + 1)) := by
      ext n x
      exact (congrFun (Function.iterate_succ_apply' T n p) x).symm
    rw [hshift]
    exact (Filter.tendsto_add_atTop_iff_nat 1).mpr htend
  have hfix : T qStar = qStar := tendsto_nhds_unique htend_T htend_shift
  refine ⟨qStar, hqStar_box, fun x => ?_⟩
  have hx := congrFun hfix x
  dsimp only [T] at hx
  linarith

end Conjectures.Erdos.P585
