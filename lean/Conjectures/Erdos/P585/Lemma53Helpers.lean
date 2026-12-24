import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.ProbFoundations
import Conjectures.Erdos.P585.HoffmanRounding
import Conjectures.Erdos.P585.SpectralBridge
import Conjectures.Erdos.P585.Lemma51
import Conjectures.Erdos.P585.Lemma52

/-!
# Helpers for Section 5 Lemma 5.3 (Balancing) in Erdos Problem 585 (`2612.05410v1`)

This module provides three self-contained building blocks for `Lemma53.lean`:
1. **Monotone Bernoulli Product Space & Restoration Fixed Point (`restoration_fixed_point`)**:
   wires `HoffmanRounding.monotone_box_fixed_point_restoration` and `ProbFoundations.hoeffding_ineq_unit`
   to obtain exact vertex survival marginals `E[X_x] = p_x = (1 - ρ) d_x / D` under row restoration.
2. **Greedy `dist_rad`-Separated Equalizing Set (`exists_separated_subset`, `rwMass_le_of_separated`)**:
   selects a separated subset `B ⊆ Side` avoiding row collisions and bounding `Spec.rwMass H j x B`.
3. **Bipartite Balancing Cut Algebra (`dirichletEnergy_indicator_eq_cut_sum`,
   `sum_partSign_deg_eq_cut_sub`, `abs_degInner_indicator_sub_rwOp_le`, `conditionB_compl_symm`)**:
   exact identities reducing Condition (B) on `H[W]` to Lemma 5.1 and Lemma 5.2 estimates.
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators

/-! ## Section 1: Monotone Bernoulli Product Space & Restoration Fixed Point -/

/-- Product Bernoulli weight of an assignment `ω : V → Bool` at probabilities `q : V → ℝ`. -/
def bernoulliPiWeight {V : Type*} [Fintype V] (q : V → ℝ) (ω : V → Bool) : ℝ :=
  ∏ y : V, if ω y then q y else 1 - q y

lemma bernoulliPiWeight_eq_pi {V : Type*} [Fintype V] [DecidableEq V]
    (q : V → ℝ) (hq0 : ∀ y, 0 ≤ q y) (hq1 : ∀ y, q y ≤ 1) (ω : V → Bool) :
    bernoulliPiWeight q ω =
      (FinProbSpace.pi (fun y => FinProbSpace.bernoulli (q y) (hq0 y) (hq1 y))).w ω := by
  rfl

/-- Increasing a single coordinate `q u` from `a` to `b` can only decrease the weight of a
decreasing Boolean event `E` (one closed under flipping `true` to `false`). -/
lemma bernoulli_pi_single_coord_antitone {V : Type*} [Fintype V] [DecidableEq V]
    (q : V → ℝ) (hq0 : ∀ y, 0 ≤ q y) (hq1 : ∀ y, q y ≤ 1)
    (u : V) {a b : ℝ} (hab : a ≤ b)
    (E : Finset (V → Bool))
    (hE : ∀ ω₁ ω₂ : V → Bool, (∀ y, ω₁ y = true → ω₂ y = true) → ω₂ ∈ E → ω₁ ∈ E) :
    ∑ ω ∈ E, bernoulliPiWeight (Function.update q u b) ω ≤
      ∑ ω ∈ E, bernoulliPiWeight (Function.update q u a) ω := by
  let F : Finset (V → Bool) := Finset.univ.filter (fun ω => ω u = false)
  let T : Finset (V → Bool) := Finset.univ.filter (fun ω => ω u = true)
  have hsum_split : ∀ g : (V → Bool) → ℝ,
      ∑ ω : V → Bool, g ω = ∑ ω ∈ F, (g ω + g (Function.update ω u true)) := by
    intro g
    have hdisj : Disjoint F T := by
      rw [Finset.disjoint_left]
      intro ω h1 h2
      have hF : ω u = false := (Finset.mem_filter.mp h1).2
      have hT : ω u = true := (Finset.mem_filter.mp h2).2
      rw [hF] at hT
      exact Bool.false_ne_true hT
    have hunion : F ∪ T = Finset.univ := by
      ext ω
      simp only [F, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases ω u <;> simp
    have hT_eq : ∑ ω ∈ T, g ω = ∑ ω ∈ F, g (Function.update ω u true) := by
      symm
      refine Finset.sum_nbij (fun ω => Function.update ω u true) ?_ ?_ ?_ ?_
      · intro ω _
        simp [T]
      · intro ω₁ h₁ ω₂ h₂ heq
        ext y
        by_cases hy : y = u
        · subst hy
          rw [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
        · have h := congrFun heq y
          simpa [Function.update, hy] using h
      · intro ω hω
        refine ⟨Function.update ω u false, ?_, ?_⟩
        · simp [F]
        · ext y
          by_cases hy : y = u
          · subst hy
            simp [(Finset.mem_filter.mp hω).2]
          · simp [Function.update, hy]
      · intro _ _; rfl
    rw [← hunion, Finset.sum_union hdisj, hT_eq, Finset.sum_add_distrib]
  have hrew : ∀ t : ℝ,
      ∑ ω ∈ E, bernoulliPiWeight (Function.update q u t) ω =
        ∑ ω : V → Bool, if ω ∈ E then bernoulliPiWeight (Function.update q u t) ω else 0 := by
    intro t
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ω; simp
  rw [hrew b, hrew a, hsum_split, hsum_split]
  refine Finset.sum_le_sum fun ω hω => ?_
  have hωu : ω u = false := (Finset.mem_filter.mp hω).2
  let ω' : V → Bool := Function.update ω u true
  let c : ℝ := ∏ y ∈ Finset.univ.erase u, (if ω y then q y else 1 - q y)
  have hc_nn : 0 ≤ c := Finset.prod_nonneg fun y _ => by
    cases ω y <;> [exact sub_nonneg.mpr (hq1 y); exact hq0 y]
  have hw_f : ∀ t : ℝ, bernoulliPiWeight (Function.update q u t) ω = (1 - t) * c := by
    intro t
    unfold bernoulliPiWeight
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]
    simp only [hωu, Bool.false_eq_true, ↓reduceIte, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun y hy => ?_
    have hyu : y ≠ u := (Finset.mem_erase.mp hy).1
    simp [Function.update, hyu]
  have hw_t : ∀ t : ℝ, bernoulliPiWeight (Function.update q u t) ω' = t * c := by
    intro t
    unfold bernoulliPiWeight
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]
    simp only [ω', Function.update_self, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun y hy => ?_
    have hyu : y ≠ u := (Finset.mem_erase.mp hy).1
    simp [Function.update, hyu]
  have hle_ω : ∀ y : V, ω y = true → ω' y = true := by
    intro y hy
    by_cases hyu : y = u
    · subst hyu; simp [ω']
    · simpa [ω', Function.update, hyu] using hy
  change (if ω ∈ E then bernoulliPiWeight (Function.update q u b) ω else 0) +
      (if ω' ∈ E then bernoulliPiWeight (Function.update q u b) ω' else 0) ≤
    (if ω ∈ E then bernoulliPiWeight (Function.update q u a) ω else 0) +
      (if ω' ∈ E then bernoulliPiWeight (Function.update q u a) ω' else 0)
  by_cases h1 : ω' ∈ E
  · have h0 : ω ∈ E := hE ω ω' hle_ω h1
    simp only [h0, h1, ↓reduceIte, hw_f, hw_t]
    linarith
  · by_cases h0 : ω ∈ E
    · simp only [h0, h1, ↓reduceIte, hw_f, add_zero]
      nlinarith only [hab, hc_nn]
    · simp only [h0, h1, ↓reduceIte, add_zero, le_refl]

/-- Coordinatewise monotonicity for decreasing Boolean events on a product of Bernoullis. -/
lemma bernoulli_pi_weight_antitone {V : Type*} [Fintype V] [DecidableEq V]
    (q₁ q₂ : V → ℝ)
    (hq₁0 : ∀ y, 0 ≤ q₁ y) (hq₁1 : ∀ y, q₁ y ≤ 1)
    (hq₂0 : ∀ y, 0 ≤ q₂ y) (hq₂1 : ∀ y, q₂ y ≤ 1)
    (hle : ∀ y, q₁ y ≤ q₂ y)
    (E : Finset (V → Bool))
    (hE : ∀ ω₁ ω₂ : V → Bool, (∀ y, ω₁ y = true → ω₂ y = true) → ω₂ ∈ E → ω₁ ∈ E) :
    ∑ ω ∈ E, bernoulliPiWeight q₂ ω ≤ ∑ ω ∈ E, bernoulliPiWeight q₁ ω := by
  have hind : ∀ S : Finset V,
      ∑ ω ∈ E, bernoulliPiWeight (fun y => if y ∈ S then q₂ y else q₁ y) ω ≤
        ∑ ω ∈ E, bernoulliPiWeight q₁ ω := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp
    | insert u s hu ih =>
      let qS : V → ℝ := fun y => if y ∈ s then q₂ y else q₁ y
      have hqS0 : ∀ y, 0 ≤ qS y := fun y => by
        dsimp only [qS]; split_ifs <;> [exact hq₂0 y; exact hq₁0 y]
      have hqS1 : ∀ y, qS y ≤ 1 := fun y => by
        dsimp only [qS]; split_ifs <;> [exact hq₂1 y; exact hq₁1 y]
      have hupd1 : (fun y => if y ∈ insert u s then q₂ y else q₁ y) = Function.update qS u (q₂ u) := by
        ext y
        by_cases hy : y = u
        · subst hy; simp
        · simp [qS, Function.update, hy]
      have hupd0 : qS = Function.update qS u (q₁ u) := by
        ext y
        by_cases hy : y = u
        · subst hy; simp [qS, hu]
        · simp [Function.update, hy]
      have hstep := bernoulli_pi_single_coord_antitone qS hqS0 hqS1 u (hle u) E hE
      rw [← hupd1, ← hupd0] at hstep
      exact le_trans hstep ih
  have huniv : (fun y => if y ∈ (Finset.univ : Finset V) then q₂ y else q₁ y) = q₂ := by
    ext y; simp
  simpa only [huniv] using hind Finset.univ

/-- **Row-Restoration Monotone Box Fixed Point** (Section 5, Lemma 5.3, p. 8):
there exists a product Bernoulli distribution `q : V → [0, 1]` whose restored vertex indicator
`X x ω = 1[ω x ∨ ∃ A ∈ allRows, x ∈ A ∧ |{y ∈ A | !ω y}| > 3ρ|A|]` has exact marginals `E[X_x] = p_x`. -/
theorem restoration_fixed_point {V : Type*} [Fintype V] [DecidableEq V]
    (allRows : Finset (Finset V)) (p : V → ℝ) {ρ ξ : ℝ}
    (hρ0 : 0 < ρ) (hρ_le : ρ ≤ 1 / 10) (hξ0 : 0 ≤ ξ) (hξ_le : ξ ≤ ρ / 4)
    (hp_lo : ∀ x : V, 1 - 3 * ρ / 2 ≤ p x) (hp_hi : ∀ x : V, p x ≤ 1 - ρ / 2)
    (hrow_pos : ∀ A ∈ allRows, 0 < A.card)
    (hrow_tail : ∀ x : V,
      ∑ A ∈ allRows.filter (fun A => x ∈ A), Real.exp (-2 * ρ ^ 2 * (A.card : ℝ)) ≤ ξ) :
    ∃ (q : V → ℝ) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1),
      let P := FinProbSpace.pi (fun y => FinProbSpace.bernoulli (q y) (hq0 y) (hq1 y))
      let X : V → (V → Bool) → ℝ := fun x ω =>
        if ω x = true ∨ ∃ A ∈ allRows, x ∈ A ∧
            3 * ρ * (A.card : ℝ) < ((A.filter (fun y => !ω y)).card : ℝ)
        then 1 else 0
      ∀ x : V, P.expect (X x) = p x := by
  let Ev : V → Finset (V → Bool) := fun x =>
    Finset.univ.filter (fun ω =>
      ω x = false ∧ ∃ A ∈ allRows, x ∈ A ∧
        3 * ρ * (A.card : ℝ) < ((A.filter (fun y => !ω y)).card : ℝ))
  let r : (V → ℝ) → (V → ℝ) := fun q x => ∑ ω ∈ Ev x, bernoulliPiWeight q ω
  have hbox_01 : ∀ q : V → ℝ, (∀ x, p x - ξ ≤ q x ∧ q x ≤ p x) →
      ∀ x, 0 ≤ q x ∧ q x ≤ 1 := fun q hq x => by
    constructor <;> linarith [(hq x).1, (hq x).2, hp_lo x, hp_hi x, hρ0, hρ_le, hξ_le]
  have hr_cont : ContinuousOn r {q : V → ℝ | ∀ x, p x - ξ ≤ q x ∧ q x ≤ p x} := by
    have hprod_cont : ∀ (S : Finset V) (ω : V → Bool),
        Continuous (fun q : V → ℝ => ∏ y ∈ S, if ω y then q y else 1 - q y) := by
      intro S ω
      induction S using Finset.induction_on with
      | empty => simpa using (continuous_const : Continuous fun _ : V → ℝ => (1 : ℝ))
      | insert u s hu ih =>
        simp_rw [Finset.prod_insert hu]
        have hfactor : Continuous (fun q : V → ℝ => if ω u then q u else 1 - q u) := by
          by_cases h : ω u = true
          · simpa [h] using (continuous_apply u : Continuous fun q : V → ℝ => q u)
          · have hsub : Continuous (fun q : V → ℝ => (1 : ℝ) - q u) :=
              continuous_const.sub (continuous_apply u)
            simpa [h] using hsub
        exact hfactor.mul ih
    have hsum_cont : ∀ (S : Finset (V → Bool)),
        Continuous (fun q : V → ℝ => ∑ ω ∈ S, bernoulliPiWeight q ω) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using (continuous_const : Continuous fun _ : V → ℝ => (0 : ℝ))
      | insert ω s hω ih =>
        simp_rw [Finset.sum_insert hω]
        exact (hprod_cont Finset.univ ω).add ih
    exact (continuous_pi fun x => hsum_cont (Ev x)).continuousOn
  have hEv_dec : ∀ x : V, ∀ ω₁ ω₂ : V → Bool,
      (∀ y, ω₁ y = true → ω₂ y = true) → ω₂ ∈ Ev x → ω₁ ∈ Ev x := by
    intro x ω₁ ω₂ hle hω₂
    simp only [Ev, Finset.mem_filter, Finset.mem_univ, true_and] at hω₂ ⊢
    rcases hω₂ with ⟨hx2, A, hA, hxA, hcard2⟩
    refine ⟨?_, A, hA, hxA, ?_⟩
    · cases h1 : ω₁ x
      · rfl
      · have := hle x h1; rw [hx2] at this; exact absurd this Bool.false_ne_true
    · have hsub : A.filter (fun y => !ω₂ y) ⊆ A.filter (fun y => !ω₁ y) := by
        intro y hy
        simp only [Finset.mem_filter, Bool.not_eq_true'] at hy ⊢
        refine ⟨hy.1, ?_⟩
        cases h1 : ω₁ y
        · rfl
        · have := hle y h1; rw [hy.2] at this; exact absurd this Bool.false_ne_true
      have hcard_le : ((A.filter (fun y => !ω₂ y)).card : ℝ) ≤
          ((A.filter (fun y => !ω₁ y)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      linarith only [hcard2, hcard_le]
  have hr_bounds : ∀ q : V → ℝ, (∀ x, p x - ξ ≤ q x ∧ q x ≤ p x) →
      ∀ x : V, 0 ≤ r q x ∧ r q x ≤ ξ := by
    intro q hq x
    have hq0 : ∀ y, 0 ≤ q y := fun y => (hbox_01 q hq y).1
    have hq1 : ∀ y, q y ≤ 1 := fun y => (hbox_01 q hq y).2
    let Pq := FinProbSpace.pi (fun y => FinProbSpace.bernoulli (q y) (hq0 y) (hq1 y))
    have hr_eq_prob : r q x = Pq.prob (Ev x) := rfl
    rw [hr_eq_prob]
    refine ⟨Pq.prob_nonneg _, ?_⟩
    let EvA : Finset V → Finset (V → Bool) := fun A =>
      Finset.univ.filter (fun ω => 3 * ρ * (A.card : ℝ) < ((A.filter (fun y => !ω y)).card : ℝ))
    have hEv_sub : Ev x ⊆ (allRows.filter (fun A => x ∈ A)).biUnion EvA := by
      intro ω hω
      obtain ⟨_, A, hA, hxA, hgt⟩ := (Finset.mem_filter.mp hω).2
      exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hxA⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hgt⟩⟩
    have hperA : ∀ A ∈ allRows.filter (fun A => x ∈ A),
        Pq.prob (EvA A) ≤ Real.exp (-2 * ρ ^ 2 * (A.card : ℝ)) := by
      intro A hA_filt
      have hA : A ∈ allRows := (Finset.mem_filter.mp hA_filt).1
      let I : A → (V → Bool) → ℝ := fun y ω => if !ω y.1 then 1 else 0
      have hI_indep : Pq.MutuallyIndep I := by
        refine pi_mutuallyIndep_of_disjoint_support _ (fun y : A => {y.1}) I ?_ ?_
        · intro u v huv
          exact Finset.disjoint_singleton.mpr fun h => huv (Subtype.ext h)
        · intro y ω₁ ω₂ heq
          simp only [I, heq y.1 (Finset.mem_singleton_self y.1)]
      have hI_mean : ∀ y : A, Pq.expect (I y) = 1 - q y.1 := by
        intro y
        have hcoord := FinProbSpace.pi_expect_coord
          (fun v => FinProbSpace.bernoulli (q v) (hq0 v) (hq1 v)) y.1 (fun b => if !b then (1 : ℝ) else 0)
        simpa [Pq, I, FinProbSpace.expect, FinProbSpace.bernoulli] using hcoord
      have hI_mean_le : ∀ y : A, Pq.expect (I y) ≤ 2 * ρ := fun y => by
        rw [hI_mean y]
        linarith [(hq y.1).1, hp_lo y.1, hξ_le]
      have hsub_hoeff : EvA A ⊆
          Finset.univ.filter (fun ω => ρ * (A.card : ℝ) ≤ ∑ y : A, (I y ω - Pq.expect (I y))) := by
        intro ω hω
        have hgt := (Finset.mem_filter.mp hω).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hsum_I : ∑ y : A, I y ω = ((A.filter (fun y => !ω y)).card : ℝ) := by
          rw [Finset.sum_coe_sort A (fun y => if !ω y then (1 : ℝ) else 0),
            ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsum_E : ∑ y : A, Pq.expect (I y) ≤ 2 * ρ * (A.card : ℝ) := by
          calc ∑ y : A, Pq.expect (I y) ≤ ∑ _y : A, (2 * ρ) :=
                Finset.sum_le_sum fun y _ => hI_mean_le y
            _ = 2 * ρ * (A.card : ℝ) := by simp [mul_comm]
        rw [Finset.sum_sub_distrib, hsum_I]
        linarith only [hgt, hsum_E]
      have hhoeff := hoeffding_ineq_unit Pq I
        (fun y ω => by dsimp only [I]; split_ifs <;> norm_num)
        (fun y ω => by dsimp only [I]; split_ifs <;> norm_num)
        hI_indep (by positivity : 0 ≤ ρ * (A.card : ℝ))
      have hcard_ne : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hrow_pos A hA).ne'
      have hexp_eq :
          -2 * (ρ * (A.card : ℝ)) ^ 2 / (Fintype.card A : ℝ) = -2 * ρ ^ 2 * (A.card : ℝ) := by
        rw [Fintype.card_coe]
        field_simp [hcard_ne]
      rw [hexp_eq] at hhoeff
      exact le_trans (Pq.prob_mono hsub_hoeff) hhoeff
    calc Pq.prob (Ev x)
        ≤ Pq.prob ((allRows.filter (fun A => x ∈ A)).biUnion EvA) := Pq.prob_mono hEv_sub
      _ ≤ ∑ A ∈ allRows.filter (fun A => x ∈ A), Pq.prob (EvA A) := Pq.prob_biUnion_le _ _
      _ ≤ ∑ A ∈ allRows.filter (fun A => x ∈ A), Real.exp (-2 * ρ ^ 2 * (A.card : ℝ)) :=
          Finset.sum_le_sum hperA
      _ ≤ ξ := hrow_tail x
  have hr_anti : ∀ q₁ q₂ : V → ℝ,
      (∀ x, p x - ξ ≤ q₁ x ∧ q₁ x ≤ p x) →
      (∀ x, p x - ξ ≤ q₂ x ∧ q₂ x ≤ p x) →
      (∀ x, q₁ x ≤ q₂ x) → ∀ x, r q₂ x ≤ r q₁ x := by
    intro q₁ q₂ hq₁ hq₂ hle x
    exact bernoulli_pi_weight_antitone q₁ q₂
      (fun y => (hbox_01 q₁ hq₁ y).1) (fun y => (hbox_01 q₁ hq₁ y).2)
      (fun y => (hbox_01 q₂ hq₂ y).1) (fun y => (hbox_01 q₂ hq₂ y).2)
      hle (Ev x) (hEv_dec x)
  obtain ⟨q, hq_box, hq_fix⟩ := monotone_box_fixed_point_restoration p ξ hξ0 r hr_cont hr_bounds hr_anti
  have hq0 : ∀ x, 0 ≤ q x := fun x => (hbox_01 q hq_box x).1
  have hq1 : ∀ x, q x ≤ 1 := fun x => (hbox_01 q hq_box x).2
  refine ⟨q, hq0, hq1, ?_⟩
  intro P X x
  have hsplit : ∀ ω : V → Bool,
      X x ω = (if ω x = true then (1 : ℝ) else 0) + (if ω ∈ Ev x then (1 : ℝ) else 0) := by
    intro ω
    dsimp only [X, Ev]
    cases hx : ω x
    · simp [Finset.mem_filter, hx]
    · simp [Finset.mem_filter, hx]
  have hE1 : P.expect (fun ω => if ω x = true then (1 : ℝ) else 0) = q x := by
    have hcoord := FinProbSpace.pi_expect_coord
      (fun y => FinProbSpace.bernoulli (q y) (hq0 y) (hq1 y)) x (fun b => if b = true then (1 : ℝ) else 0)
    simpa [P, FinProbSpace.expect, FinProbSpace.bernoulli] using hcoord
  have hE2 : P.expect (fun ω => if ω ∈ Ev x then (1 : ℝ) else 0) = r q x := by
    rw [P.expect_indicator]
    rfl
  calc P.expect (X x)
      = P.expect (fun ω => (if ω x = true then (1 : ℝ) else 0) + (if ω ∈ Ev x then (1 : ℝ) else 0)) := by
        change P.expect (fun ω => X x ω) = _
        simp_rw [hsplit]
    _ = P.expect (fun ω => if ω x = true then (1 : ℝ) else 0) +
          P.expect (fun ω => if ω ∈ Ev x then (1 : ℝ) else 0) := P.expect_add _ _
    _ = q x + r q x := by rw [hE1, hE2]
    _ = p x := hq_fix x

/-! ## Section 2: Greedy `dist_rad`-Separated Equalizing Set -/

/-- Greedily select a subset `B ⊆ Side` of size `k` whose vertices are pairwise at graph
distance `> dist_rad` and never share any row `A ∈ extraRows`. -/
theorem exists_separated_subset {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (extraRows : Finset (Finset V)) (Side : Finset V)
    (k dist_rad Δ_H K_ext : ℕ)
    (hΔ : ∀ v : V, H.degree v ≤ Δ_H)
    (hK : ∀ x : V, ((extraRows.filter (fun A => x ∈ A)).biUnion id).card ≤ K_ext)
    (hSide : k * ((Δ_H + 1) ^ dist_rad + K_ext) < Side.card) :
    ∃ B : Finset V,
      B ⊆ Side ∧ B.card = k ∧
      (∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → b₂ ∉ Spec.ballFinset H b₁ dist_rad) ∧
      (∀ A ∈ extraRows, (A ∩ B).card ≤ 1) := by
  classical
  induction k with
  | zero =>
    exact ⟨∅, Finset.empty_subset _, Finset.card_empty, by simp, by simp⟩
  | succ k ih =>
    have hSide_prev : k * ((Δ_H + 1) ^ dist_rad + K_ext) < Side.card :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ k)) hSide
    obtain ⟨B, hB_sub, hB_card, hB_sep, hB_row⟩ := ih hSide_prev
    let Forb : Finset V := B.biUnion (fun b =>
      Spec.ballFinset H b dist_rad ∪ (extraRows.filter (fun A => b ∈ A)).biUnion id)
    have hForb_card : Forb.card ≤ k * ((Δ_H + 1) ^ dist_rad + K_ext) := by
      calc Forb.card
          ≤ ∑ b ∈ B, (Spec.ballFinset H b dist_rad ∪
              (extraRows.filter (fun A => b ∈ A)).biUnion id).card := Finset.card_biUnion_le
        _ ≤ ∑ b ∈ B, ((Spec.ballFinset H b dist_rad).card +
              ((extraRows.filter (fun A => b ∈ A)).biUnion id).card) :=
            Finset.sum_le_sum fun b _ => Finset.card_union_le _ _
        _ ≤ ∑ _b ∈ B, ((Δ_H + 1) ^ dist_rad + K_ext) :=
            Finset.sum_le_sum fun b _ => Nat.add_le_add (ballFinset_card_le H hΔ b dist_rad) (hK b)
        _ = k * ((Δ_H + 1) ^ dist_rad + K_ext) := by rw [Finset.sum_const, hB_card, smul_eq_mul]
    have hrem_pos : 0 < (Side \ Forb).card := by
      have h1 : Side.card ≤ (Side \ Forb).card + Forb.card := by
        have := Finset.card_sdiff_add_card_inter Side Forb
        have h2 : (Side ∩ Forb).card ≤ Forb.card := Finset.card_le_card Finset.inter_subset_right
        omega
      omega
    obtain ⟨b₀, hb₀_mem⟩ := Finset.card_pos.mp hrem_pos
    have hb₀_Side : b₀ ∈ Side := (Finset.mem_sdiff.mp hb₀_mem).1
    have hb₀_not_Forb : b₀ ∉ Forb := (Finset.mem_sdiff.mp hb₀_mem).2
    have hb₀_not_B : b₀ ∉ B := fun hb₀B => by
      apply hb₀_not_Forb
      refine Finset.mem_biUnion.mpr ⟨b₀, hb₀B, Finset.mem_union_left _ ?_⟩
      simp [Spec.ballFinset]
    refine ⟨insert b₀ B, Finset.insert_subset hb₀_Side hB_sub, by rw [Finset.card_insert_of_notMem hb₀_not_B, hB_card], ?_, ?_⟩
    · intro b₁ hb₁ b₂ hb₂ hne
      rcases Finset.mem_insert.mp hb₁ with rfl | hb₁B
      · rcases Finset.mem_insert.mp hb₂ with rfl | hb₂B
        · exact absurd rfl hne
        · intro hmem
          apply hb₀_not_Forb
          refine Finset.mem_biUnion.mpr ⟨b₂, hb₂B, Finset.mem_union_left _ ?_⟩
          simp only [Spec.ballFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
          exact ⟨hmem.1.symm, by rw [SimpleGraph.dist_comm]; exact hmem.2⟩
      · rcases Finset.mem_insert.mp hb₂ with rfl | hb₂B
        · intro hmem
          exact hb₀_not_Forb (Finset.mem_biUnion.mpr ⟨b₁, hb₁B, Finset.mem_union_left _ hmem⟩)
        · exact hB_sep b₁ hb₁B b₂ hb₂B hne
    · intro A hA
      by_cases hb₀A : b₀ ∈ A
      · have hdisj : A ∩ B = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro b hb
          obtain ⟨hbA, hbB⟩ := Finset.mem_inter.mp hb
          apply hb₀_not_Forb
          refine Finset.mem_biUnion.mpr ⟨b, hbB, Finset.mem_union_right _ ?_⟩
          exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hbA⟩, hb₀A⟩
        have heq : A ∩ insert b₀ B = {b₀} := by
          ext v
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hvA, rfl | hvB⟩
            · rfl
            · have : v ∈ A ∩ B := Finset.mem_inter.mpr ⟨hvA, hvB⟩
              rw [hdisj] at this
              exact absurd this (Finset.notMem_empty v)
          · rintro rfl
            exact ⟨hb₀A, Or.inl rfl⟩
        rw [heq, Finset.card_singleton]
      · have heq : A ∩ insert b₀ B = A ∩ B := by
          ext v
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hvA, rfl | hvB⟩
            · exact absurd hvA hb₀A
            · exact ⟨hvA, hvB⟩
          · rintro ⟨hvA, hvB⟩
            exact ⟨hvA, Or.inr hvB⟩
        rw [heq]
        exact hB_row A hA

/-- If `B` is `2 * j`-separated, then every `j`-ball meets `B` in at most 1 vertex, so
`Spec.rwMass H j x B` is bounded by the single-vertex walk maximum `M_max`. -/
lemma rwMass_le_of_separated {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (B : Finset V) (j : ℕ) {M_max : ℝ} (hM : 0 ≤ M_max)
    (hsep : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → b₂ ∉ Spec.ballFinset H b₁ (2 * j))
    (hpt : ∀ x y : V, Spec.rwPow H j x y ≤ M_max) :
    Spec.rwMassLe H j B M_max := by
  intro x
  unfold Spec.rwMass
  have hcard : (Spec.ballFinset H x j ∩ B).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro b₁ hb₁ b₂ hb₂
    by_contra hne
    have h1 := Finset.mem_inter.mp hb₁
    have h2 := Finset.mem_inter.mp hb₂
    have hb₁_ball := h1.1
    have hb₂_ball := h2.1
    simp only [Spec.ballFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hb₁_ball hb₂_ball
    apply hsep b₁ h1.2 b₂ h2.2 hne
    simp only [Spec.ballFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hb₁_ball.1.symm.trans hb₂_ball.1, ?_⟩
    obtain ⟨p1, hp1⟩ := hb₁_ball.1.symm.exists_walk_length_eq_dist
    obtain ⟨p2, hp2⟩ := hb₂_ball.1.exists_walk_length_eq_dist
    have htri : H.dist b₁ b₂ ≤ H.dist b₁ x + H.dist x b₂ := by
      calc H.dist b₁ b₂ ≤ (p1.append p2).length := H.dist_le (p1.append p2)
        _ = H.dist b₁ x + H.dist x b₂ := by rw [SimpleGraph.Walk.length_append, hp1, hp2]
    have hcomm : H.dist b₁ x = H.dist x b₁ := SimpleGraph.dist_comm
    rw [hcomm] at htri
    have := hb₁_ball.2
    have := hb₂_ball.2
    omega
  have hsum_eq : ∑ b ∈ B, Spec.rwPow H j x b =
      ∑ b ∈ Spec.ballFinset H x j ∩ B, Spec.rwPow H j x b := by
    symm
    refine Finset.sum_subset Finset.inter_subset_right fun b hb hnot => ?_
    have hb_not_ball : b ∉ Spec.ballFinset H x j := fun hmem =>
      hnot (Finset.mem_inter.mpr ⟨hmem, hb⟩)
    exact rwPow_eq_zero_of_notMem_ball H j x b hb_not_ball
  rw [hsum_eq]
  calc ∑ b ∈ Spec.ballFinset H x j ∩ B, Spec.rwPow H j x b
      ≤ ∑ _b ∈ Spec.ballFinset H x j ∩ B, M_max := Finset.sum_le_sum fun b _ => hpt x b
    _ = ((Spec.ballFinset H x j ∩ B).card : ℝ) * M_max := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 * M_max := by
        have h1 : ((Spec.ballFinset H x j ∩ B).card : ℝ) ≤ 1 := by exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right h1 hM
    _ = M_max := one_mul M_max

/-! ## Section 3: Bipartite Balancing Cut Algebra for Condition (B) -/

/-- For an indicator `f = 1_S` on a bipartite graph `H`,
`dirichletEnergy H f = cutLeftCount H L S + cutRightCount H R S`. -/
lemma dirichletEnergy_indicator_eq_cut_sum {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts H L R) (S : Finset V) :
    dirichletEnergy H (fun v => if v ∈ S then 1 else 0) =
      (cutLeftCount H L S : ℝ) + (cutRightCount H R S : ℝ) := by
  let f : V → ℝ := fun v => if v ∈ S then 1 else 0
  have hsum_in : ∀ x ∈ S, localDirichlet H x f = ((H.neighborFinset x \ S).card : ℝ) := by
    intro x hx
    unfold localDirichlet
    have hpt : ∀ y ∈ H.neighborFinset x, (f x - f y) ^ 2 = if y ∉ S then (1 : ℝ) else 0 := by
      intro y _
      simp only [f, hx, ↓reduceIte]
      by_cases hy : y ∈ S <;> simp [hy]
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    exact_mod_cast congrArg Finset.card (by ext y; simp [Finset.mem_sdiff])
  have hsum_out : ∀ x ∈ Finset.univ \ S, localDirichlet H x f = ((H.neighborFinset x ∩ S).card : ℝ) := by
    intro x hx
    have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
    unfold localDirichlet
    have hpt : ∀ y ∈ H.neighborFinset x, (f x - f y) ^ 2 = if y ∈ S then (1 : ℝ) else 0 := by
      intro y _
      simp only [f, hxS, ↓reduceIte]
      by_cases hy : y ∈ S <;> simp [hy]
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
  have hsym :
      ∑ x ∈ Finset.univ \ S, ((H.neighborFinset x ∩ S).card : ℝ) =
        ∑ x ∈ S, ((H.neighborFinset x \ S).card : ℝ) := by
    have h1 : ∀ x : V, ((H.neighborFinset x ∩ S).card : ℝ) =
        ∑ y ∈ S, if H.Adj x y then (1 : ℝ) else 0 := by
      intro x
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      exact_mod_cast congrArg Finset.card (by ext y; simp [SimpleGraph.mem_neighborFinset, and_comm])
    have h2 : ∀ y : V, ((H.neighborFinset y \ S).card : ℝ) =
        ∑ x ∈ Finset.univ \ S, if H.Adj x y then (1 : ℝ) else 0 := by
      intro y
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      exact_mod_cast congrArg Finset.card
        (by ext x; simp [SimpleGraph.mem_neighborFinset, H.adj_comm, Finset.mem_sdiff, and_comm])
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => (h2 y).symm
  have hE : dirichletEnergy H f = ∑ x ∈ S, ((H.neighborFinset x \ S).card : ℝ) := by
    unfold dirichletEnergy
    have hpart := (Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (f := fun x => localDirichlet H x f)
      (Finset.subset_univ S)).symm
    rw [hpart, Finset.sum_congr rfl hsum_out, Finset.sum_congr rfl hsum_in, hsym]
    ring
  rw [hE]
  have hdisj : Disjoint (S.filter (· ∈ L)) (S.filter (· ∈ R)) := by
    rw [Finset.disjoint_left]
    intro x hL hR
    exact hbip.not_mem_right_of_mem_left (Finset.mem_filter.mp hL).2 (Finset.mem_filter.mp hR).2
  have hunion : S.filter (· ∈ L) ∪ S.filter (· ∈ R) = S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hx
      rcases hbip.mem_left_or_right x with hL | hR
      · exact Or.inl ⟨hx, hL⟩
      · exact Or.inr ⟨hx, hR⟩
  rw [Finset.sum_congr hunion.symm (fun _ _ => rfl), Finset.sum_union hdisj]
  unfold cutLeftCount cutRightCount
  push_cast
  rfl

/-- Bipartite signed degree sum identity:
`∑ x ∈ S, partSign L x * d_x = cutLeftCount H L S - cutRightCount H R S`. -/
lemma sum_partSign_deg_eq_cut_sub {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts H L R) (S : Finset V) :
    ∑ x ∈ S, partSign L x * (H.degree x : ℝ) =
      (cutLeftCount H L S : ℝ) - (cutRightCount H R S : ℝ) := by
  have hsplit : ∀ x ∈ S,
      partSign L x * (H.degree x : ℝ) =
        partSign L x * ((H.neighborFinset x ∩ S).card : ℝ) +
        partSign L x * ((H.neighborFinset x \ S).card : ℝ) := fun x _ => by
    have hnat : (H.neighborFinset x \ S).card + (H.neighborFinset x ∩ S).card = H.degree x := by
      rw [Finset.card_sdiff_add_card_inter, H.card_neighborFinset_eq_degree]
    have hreal : ((H.neighborFinset x \ S).card : ℝ) + ((H.neighborFinset x ∩ S).card : ℝ) =
        (H.degree x : ℝ) := by exact_mod_cast hnat
    rw [← hreal]
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hcancel : ∑ x ∈ S, partSign L x * ((H.neighborFinset x ∩ S).card : ℝ) = 0 := by
    have hrew : ∑ x ∈ S, partSign L x * ((H.neighborFinset x ∩ S).card : ℝ) =
        ∑ x ∈ S, ∑ y ∈ S, if H.Adj x y then partSign L x else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      exact_mod_cast congrArg Finset.card (by ext y; simp [SimpleGraph.mem_neighborFinset, and_comm])
    rw [hrew]
    have hneg :
        (∑ x ∈ S, ∑ y ∈ S, if H.Adj x y then partSign L x else 0) =
          -(∑ x ∈ S, ∑ y ∈ S, if H.Adj x y then partSign L x else 0) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : H.Adj x y
      · have hyx : H.Adj y x := hxy.symm
        have hsign : partSign L y = -partSign L x := by
          rcases hbip.edges_between hxy with ⟨hxL, hyR⟩ | ⟨hxR, hyL⟩
          · simp [partSign, hxL, hbip.not_mem_left_of_mem_right hyR]
          · simp [partSign, hyL, hbip.not_mem_left_of_mem_right hxR]
        simp [hxy, hyx, hsign]
      · have hyx : ¬ H.Adj y x := fun h => hxy h.symm
        simp [hxy, hyx]
    linarith
  rw [hcancel, zero_add]
  have hdisj : Disjoint (S.filter (· ∈ L)) (S.filter (· ∈ R)) := by
    rw [Finset.disjoint_left]
    intro x hL hR
    exact hbip.not_mem_right_of_mem_left (Finset.mem_filter.mp hL).2 (Finset.mem_filter.mp hR).2
  have hunion : S.filter (· ∈ L) ∪ S.filter (· ∈ R) = S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hx
      rcases hbip.mem_left_or_right x with hL | hR
      · exact Or.inl ⟨hx, hL⟩
      · exact Or.inr ⟨hx, hR⟩
  rw [Finset.sum_congr hunion.symm (fun _ _ => rfl), Finset.sum_union hdisj]
  have hL : ∑ x ∈ S.filter (· ∈ L), partSign L x * ((H.neighborFinset x \ S).card : ℝ) =
      (cutLeftCount H L S : ℝ) := by
    unfold cutLeftCount
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun x hx => by simp [partSign, (Finset.mem_filter.mp hx).2]
  have hR : ∑ x ∈ S.filter (· ∈ R), partSign L x * ((H.neighborFinset x \ S).card : ℝ) =
      -(cutRightCount H R S : ℝ) := by
    unfold cutRightCount
    rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx => by
      have hxL : x ∉ L := hbip.not_mem_left_of_mem_right (Finset.mem_filter.mp hx).2
      simp [partSign, hxL]
  rw [hL, hR]
  ring

/-- Global signed degree sum vanishes on any bipartite graph: `∑ x, partSign L x * d_x = 0`. -/
lemma sum_partSign_deg_univ {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts H L R) :
    ∑ x : V, partSign L x * (H.degree x : ℝ) = 0 := by
  have h := sum_partSign_deg_eq_cut_sub H hbip Finset.univ
  have hL : cutLeftCount H L Finset.univ = 0 := by
    unfold cutLeftCount; simp
  have hR : cutRightCount H R Finset.univ = 0 := by
    unfold cutRightCount; simp
  rw [hL, hR] at h
  simpa using h

/-- Monotonicity of left and right cuts when passing from induced subgraph `H[W]` to extension `S*`. -/
lemma cut_induce_le {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (W : Finset V) (S : Finset W) (Sstar : Finset V)
    (hagree : ∀ w : W, w.1 ∈ Sstar ↔ w ∈ S) :
    cutLeftCount (Spec.induceFinset H W) (Spec.induceLeft L W) S ≤ cutLeftCount H L Sstar ∧
    cutRightCount (Spec.induceFinset H W) (Spec.induceRight R W) S ≤ cutRightCount H R Sstar := by
  have hgen : ∀ (P : Set V) [DecidablePred (· ∈ P)],
      ∑ w ∈ S.filter (fun w : W => w.1 ∈ P), ((Spec.induceFinset H W).neighborFinset w \ S).card ≤
        ∑ x ∈ Sstar.filter (· ∈ P), (H.neighborFinset x \ Sstar).card := by
    intro P _
    have himg_eq :
        ∑ w ∈ S.filter (fun w : W => w.1 ∈ P), ((Spec.induceFinset H W).neighborFinset w \ S).card ≤
          ∑ w ∈ S.filter (fun w : W => w.1 ∈ P), (H.neighborFinset w.1 \ Sstar).card := by
      refine Finset.sum_le_sum fun w _ => ?_
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      refine Finset.card_le_card fun y hy => ?_
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hu ⊢
      exact ⟨hu.1, fun hmem => hu.2 ((hagree u).mp hmem)⟩
    have hsum_img :
        ∑ w ∈ S.filter (fun w : W => w.1 ∈ P), (H.neighborFinset w.1 \ Sstar).card =
          ∑ x ∈ (S.filter (fun w : W => w.1 ∈ P)).image Subtype.val, (H.neighborFinset x \ Sstar).card :=
      (Finset.sum_image (f := fun x => (H.neighborFinset x \ Sstar).card)
        (fun _ _ _ _ h => Subtype.ext h)).symm
    have hsub : (S.filter (fun w : W => w.1 ∈ P)).image Subtype.val ⊆ Sstar.filter (· ∈ P) := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨(hagree w).mpr hw.1, hw.2⟩
    exact le_trans himg_eq (by rw [hsum_img]; exact Finset.sum_le_sum_of_subset hsub)
  exact ⟨hgen L, hgen R⟩

/-- Complement symmetry of Condition (B) when `partImbalance L Finset.univ = 0`. -/
lemma conditionB_of_compl {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts G L R) (hbal : partImbalance L Finset.univ = 0)
    {D γ : ℝ} (S : Finset V)
    (hcompl :
      |(cutLeftCount G L (Finset.univ \ S) : ℝ) - (cutRightCount G R (Finset.univ \ S) : ℝ) -
        D * partImbalance L (Finset.univ \ S)| ≤
      γ * ((cutLeftCount G L (Finset.univ \ S) : ℝ) + (cutRightCount G R (Finset.univ \ S) : ℝ))) :
    |(cutLeftCount G L S : ℝ) - (cutRightCount G R S : ℝ) - D * partImbalance L S| ≤
      γ * ((cutLeftCount G L S : ℝ) + (cutRightCount G R S : ℝ)) := by
  have hL_eq : cutLeftCount G L (Finset.univ \ S) = cutRightCount G R S := by
    unfold cutLeftCount cutRightCount
    -- Direct double sum over `u ∈ (univ \ S) ∩ L` and `v ∈ S ∩ R`:
    have hLHS :
        ∑ u ∈ (Finset.univ \ S).filter (· ∈ L), (G.neighborFinset u \ (Finset.univ \ S)).card =
          ∑ u ∈ (Finset.univ \ S).filter (· ∈ L), ∑ v ∈ S.filter (· ∈ R), if G.Adj u v then 1 else 0 := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have huL : u ∈ L := (Finset.mem_filter.mp hu).2
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1
      ext v
      simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_univ, true_and,
        Finset.mem_filter, not_not]
      exact ⟨fun ⟨huv, hvS⟩ => ⟨⟨hvS, hbip.adj_mem_right_of_mem_left huv huL⟩, huv⟩,
        fun ⟨⟨hvS, _⟩, huv⟩ => ⟨huv, hvS⟩⟩
    have hRHS :
        ∑ v ∈ S.filter (· ∈ R), (G.neighborFinset v \ S).card =
          ∑ v ∈ S.filter (· ∈ R), ∑ u ∈ (Finset.univ \ S).filter (· ∈ L), if G.Adj u v then 1 else 0 := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvR : v ∈ R := (Finset.mem_filter.mp hv).2
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1
      ext u
      simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_univ, true_and,
        Finset.mem_filter]
      exact ⟨fun ⟨hvu, huS⟩ => ⟨⟨huS, hbip.adj_mem_left_of_mem_right hvu hvR⟩, hvu.symm⟩,
        fun ⟨⟨huS, _⟩, huv⟩ => ⟨huv.symm, huS⟩⟩
    rw [hLHS, Finset.sum_comm, ← hRHS]
  have hR_eq : cutRightCount G R (Finset.univ \ S) = cutLeftCount G L S := by
    unfold cutRightCount cutLeftCount
    have hLHS :
        ∑ u ∈ (Finset.univ \ S).filter (· ∈ R), (G.neighborFinset u \ (Finset.univ \ S)).card =
          ∑ u ∈ (Finset.univ \ S).filter (· ∈ R), ∑ v ∈ S.filter (· ∈ L), if G.Adj u v then 1 else 0 := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have huR : u ∈ R := (Finset.mem_filter.mp hu).2
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1
      ext v
      simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_univ, true_and,
        Finset.mem_filter, not_not]
      exact ⟨fun ⟨huv, hvS⟩ => ⟨⟨hvS, hbip.adj_mem_left_of_mem_right huv huR⟩, huv⟩,
        fun ⟨⟨hvS, _⟩, huv⟩ => ⟨huv, hvS⟩⟩
    have hRHS :
        ∑ v ∈ S.filter (· ∈ L), (G.neighborFinset v \ S).card =
          ∑ v ∈ S.filter (· ∈ L), ∑ u ∈ (Finset.univ \ S).filter (· ∈ R), if G.Adj u v then 1 else 0 := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvL : v ∈ L := (Finset.mem_filter.mp hv).2
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1
      ext u
      simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_univ, true_and,
        Finset.mem_filter]
      exact ⟨fun ⟨hvu, huS⟩ => ⟨⟨huS, hbip.adj_mem_right_of_mem_left hvu hvL⟩, hvu.symm⟩,
        fun ⟨⟨huS, _⟩, huv⟩ => ⟨huv.symm, huS⟩⟩
    rw [hLHS, Finset.sum_comm, ← hRHS]
  have himb_eq : partImbalance L (Finset.univ \ S) = -partImbalance L S := by
    unfold partImbalance at hbal ⊢
    have hsplit := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (f := partSign L) (Finset.subset_univ S)
    linarith only [hbal, hsplit]
  rw [hL_eq, hR_eq, himb_eq] at hcompl
  have hrew :
      |(cutRightCount G R S : ℝ) - (cutLeftCount G L S : ℝ) - D * -partImbalance L S| =
        |(cutLeftCount G L S : ℝ) - (cutRightCount G R S : ℝ) - D * partImbalance L S| := by
    rw [← abs_neg]
    congr 1
    ring
  rw [hrew, add_comm (cutRightCount G R S : ℝ) (cutLeftCount G L S : ℝ)] at hcompl
  exact hcompl

/-- Laplacian pairing bound for `⟨1_{S*}, (I - P) z⟩_d` when `|z| ≤ 4ρ` outside `Z_rand ⊆ Z_tot`
and `|z| ≤ 2` everywhere. -/
lemma abs_degInner_indicator_sub_rwOp_le {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hdeg : ∀ x : V, 0 < H.degree x)
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts H L R)
    (Sstar Z_rand Z_tot : Finset V) (hsub : Z_rand ⊆ Z_tot)
    (z : V → ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hz_all : ∀ x : V, |z x| ≤ 2)
    (hz_out : ∀ x : V, x ∉ Z_rand → |z x| ≤ 4 * ρ) :
    let f : V → ℝ := fun v => if v ∈ Sstar then 1 else 0
    |degInner H f (fun x => z x - rwOp H z x)| ≤
      8 * ρ * dirichletEnergy H f + 8 * ∑ x ∈ Z_tot, localDirichlet H x f := by
  intro f
  rw [degInner_sub_rwOp_eq_laplacian H hdeg f z]
  have hsum_S :
      ∑ x : V, f x * ∑ u ∈ H.neighborFinset x, (z x - z u) =
        ∑ x ∈ Sstar, ∑ u ∈ H.neighborFinset x, (z x - z u) := by
    have hpt : ∀ x : V, f x * ∑ u ∈ H.neighborFinset x, (z x - z u) =
        if x ∈ Sstar then ∑ u ∈ H.neighborFinset x, (z x - z u) else 0 := fun x => by
      simp only [f]; split_ifs <;> ring
    simp_rw [hpt, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x; simp
  rw [hsum_S]
  have hsplit_nb : ∀ x ∈ Sstar,
      ∑ u ∈ H.neighborFinset x, (z x - z u) =
        (∑ u ∈ H.neighborFinset x ∩ Sstar, (z x - z u)) +
        (∑ u ∈ H.neighborFinset x \ Sstar, (z x - z u)) := fun x _ => by
    have hdisj : Disjoint (H.neighborFinset x ∩ Sstar) (H.neighborFinset x \ Sstar) := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hunion : H.neighborFinset x ∩ Sstar ∪ H.neighborFinset x \ Sstar = H.neighborFinset x := by
      ext u; by_cases hu : u ∈ Sstar <;> simp
    rw [← Finset.sum_union hdisj, hunion]
  rw [Finset.sum_congr rfl hsplit_nb, Finset.sum_add_distrib]
  have hcancel : ∑ x ∈ Sstar, ∑ u ∈ H.neighborFinset x ∩ Sstar, (z x - z u) = 0 := by
    have hrew :
        ∑ x ∈ Sstar, ∑ u ∈ H.neighborFinset x ∩ Sstar, (z x - z u) =
          ∑ x ∈ Sstar, ∑ u ∈ Sstar, if H.Adj x u then z x - z u else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u; simp [SimpleGraph.mem_neighborFinset, and_comm]
    rw [hrew]
    have hneg :
        (∑ x ∈ Sstar, ∑ u ∈ Sstar, if H.Adj x u then z x - z u else 0) =
          -(∑ x ∈ Sstar, ∑ u ∈ Sstar, if H.Adj x u then z x - z u else 0) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hxu : H.Adj x u
      · have hux : H.Adj u x := hxu.symm
        simp [hxu, hux]
      · have hux : ¬ H.Adj u x := fun h => hxu h.symm
        simp [hxu, hux]
    linarith
  rw [hcancel, zero_add]
  have hpt_bound : ∀ x ∈ Sstar, ∀ u ∈ H.neighborFinset x \ Sstar,
      |z x - z u| ≤ 8 * ρ + (if x ∈ Z_tot then (4 : ℝ) else 0) + (if u ∈ Z_tot then (4 : ℝ) else 0) := by
    intro x _ u _
    have htri : |z x - z u| ≤ |z x| + |z u| := by
      simpa [sub_eq_add_neg, abs_neg] using abs_add_le (z x) (-z u)
    by_cases hxZ : x ∈ Z_rand
    · have hxT : x ∈ Z_tot := hsub hxZ
      have hu_nn : 0 ≤ if u ∈ Z_tot then (4 : ℝ) else 0 := by split_ifs <;> norm_num
      simp only [hxT, ↓reduceIte]
      linarith only [htri, hz_all x, hz_all u, hρ0, hu_nn]
    · by_cases huZ : u ∈ Z_rand
      · have huT : u ∈ Z_tot := hsub huZ
        have hx_nn : 0 ≤ if x ∈ Z_tot then (4 : ℝ) else 0 := by split_ifs <;> norm_num
        simp only [huT, ↓reduceIte]
        linarith only [htri, hz_all x, hz_all u, hρ0, hx_nn]
      · have hx_nn : 0 ≤ if x ∈ Z_tot then (4 : ℝ) else 0 := by split_ifs <;> norm_num
        have hu_nn : 0 ≤ if u ∈ Z_tot then (4 : ℝ) else 0 := by split_ifs <;> norm_num
        linarith only [htri, hz_out x hxZ, hz_out u huZ, hx_nn, hu_nn]
  have hsum_cut :
      ∑ x ∈ Sstar, ((H.neighborFinset x \ Sstar).card : ℝ) = dirichletEnergy H f := by
    rw [dirichletEnergy_indicator_eq_cut_sum H hbip Sstar]
    have hdisj : Disjoint (Sstar.filter (· ∈ L)) (Sstar.filter (· ∈ R)) := by
      rw [Finset.disjoint_left]
      intro x hL hR
      exact hbip.not_mem_right_of_mem_left (Finset.mem_filter.mp hL).2 (Finset.mem_filter.mp hR).2
    have hunion : Sstar.filter (· ∈ L) ∪ Sstar.filter (· ∈ R) = Sstar := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hx
        rcases hbip.mem_left_or_right x with hL | hR
        · exact Or.inl ⟨hx, hL⟩
        · exact Or.inr ⟨hx, hR⟩
    rw [Finset.sum_congr hunion.symm (fun _ _ => rfl), Finset.sum_union hdisj]
    unfold cutLeftCount cutRightCount
    push_cast
    rfl
  have hterm_x :
      ∑ x ∈ Sstar, ∑ _u ∈ H.neighborFinset x \ Sstar, (if x ∈ Z_tot then (4 : ℝ) else 0) ≤
        4 * ∑ x ∈ Z_tot, localDirichlet H x f := by
    have h1 : ∀ x ∈ Sstar,
        ∑ _u ∈ H.neighborFinset x \ Sstar, (if x ∈ Z_tot then (4 : ℝ) else 0) =
          if x ∈ Z_tot then 4 * ((H.neighborFinset x \ Sstar).card : ℝ) else 0 := fun x _ => by
      rw [Finset.sum_const, nsmul_eq_mul]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    have hsub_Z : Sstar.filter (· ∈ Z_tot) ⊆ Z_tot := fun x hx => (Finset.mem_filter.mp hx).2
    calc ∑ x ∈ Sstar.filter (· ∈ Z_tot), 4 * ((H.neighborFinset x \ Sstar).card : ℝ)
        ≤ ∑ x ∈ Sstar.filter (· ∈ Z_tot), 4 * localDirichlet H x f := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxS : x ∈ Sstar := (Finset.mem_filter.mp hx).1
          have hloc : ((H.neighborFinset x \ Sstar).card : ℝ) ≤ localDirichlet H x f := by
            unfold localDirichlet
            have hle : ∑ u ∈ H.neighborFinset x \ Sstar, (f x - f u) ^ 2 ≤
                ∑ u ∈ H.neighborFinset x, (f x - f u) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => sq_nonneg _
            have heq : ∑ u ∈ H.neighborFinset x \ Sstar, (f x - f u) ^ 2 =
                ((H.neighborFinset x \ Sstar).card : ℝ) := by
              have hpt : ∀ u ∈ H.neighborFinset x \ Sstar, (f x - f u) ^ 2 = 1 := fun u hu => by
                simp [f, hxS, (Finset.mem_sdiff.mp hu).2]
              rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_one]
            linarith only [hle, heq]
          linarith only [hloc]
      _ ≤ ∑ x ∈ Z_tot, 4 * localDirichlet H x f :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_Z fun x _ _ =>
            mul_nonneg (by norm_num) (localDirichlet_nonneg H x f)
      _ = 4 * ∑ x ∈ Z_tot, localDirichlet H x f := (Finset.mul_sum _ _ _).symm
  have hterm_u :
      ∑ x ∈ Sstar, ∑ u ∈ H.neighborFinset x \ Sstar, (if u ∈ Z_tot then (4 : ℝ) else 0) ≤
        4 * ∑ u ∈ Z_tot, localDirichlet H u f := by
    have hrew :
        ∑ x ∈ Sstar, ∑ u ∈ H.neighborFinset x \ Sstar, (if u ∈ Z_tot then (4 : ℝ) else 0) =
          ∑ u ∈ Finset.univ \ Sstar,
            if u ∈ Z_tot then 4 * ((H.neighborFinset u ∩ Sstar).card : ℝ) else 0 := by
      have h1 : ∀ x : V,
          ∑ u ∈ H.neighborFinset x \ Sstar, (if u ∈ Z_tot then (4 : ℝ) else 0) =
            ∑ u ∈ Finset.univ \ Sstar, if H.Adj x u then (if u ∈ Z_tot then (4 : ℝ) else 0) else 0 := by
        intro x
        symm
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext u
        simp [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_comm]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases huZ : u ∈ Z_tot
      · simp only [huZ, ↓reduceIte]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        congr 1
        exact_mod_cast congrArg Finset.card
          (by ext x; simp [SimpleGraph.mem_neighborFinset, H.adj_comm, and_comm])
      · simp [huZ]
    rw [hrew, ← Finset.sum_filter]
    have hsub_Z : (Finset.univ \ Sstar).filter (· ∈ Z_tot) ⊆ Z_tot :=
      fun u hu => (Finset.mem_filter.mp hu).2
    calc ∑ u ∈ (Finset.univ \ Sstar).filter (· ∈ Z_tot), 4 * ((H.neighborFinset u ∩ Sstar).card : ℝ)
        ≤ ∑ u ∈ (Finset.univ \ Sstar).filter (· ∈ Z_tot), 4 * localDirichlet H u f := by
          refine Finset.sum_le_sum fun u hu => ?_
          have huS : u ∉ Sstar := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2
          have hloc : ((H.neighborFinset u ∩ Sstar).card : ℝ) ≤ localDirichlet H u f := by
            unfold localDirichlet
            have hle : ∑ x ∈ H.neighborFinset u ∩ Sstar, (f u - f x) ^ 2 ≤
                ∑ x ∈ H.neighborFinset u, (f u - f x) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun _ _ _ => sq_nonneg _
            have heq : ∑ x ∈ H.neighborFinset u ∩ Sstar, (f u - f x) ^ 2 =
                ((H.neighborFinset u ∩ Sstar).card : ℝ) := by
              have hpt : ∀ x ∈ H.neighborFinset u ∩ Sstar, (f u - f x) ^ 2 = 1 := fun x hx => by
                simp [f, huS, (Finset.mem_inter.mp hx).2]
              rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_one]
            linarith only [hle, heq]
          linarith only [hloc]
      _ ≤ ∑ u ∈ Z_tot, 4 * localDirichlet H u f :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_Z fun u _ _ =>
            mul_nonneg (by norm_num) (localDirichlet_nonneg H u f)
      _ = 4 * ∑ u ∈ Z_tot, localDirichlet H u f := (Finset.mul_sum _ _ _).symm
  calc |∑ x ∈ Sstar, ∑ u ∈ H.neighborFinset x \ Sstar, (z x - z u)|
      ≤ ∑ x ∈ Sstar, |∑ u ∈ H.neighborFinset x \ Sstar, (z x - z u)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ Sstar, ∑ u ∈ H.neighborFinset x \ Sstar, |z x - z u| :=
        Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ Sstar, ∑ u ∈ H.neighborFinset x \ Sstar,
          (8 * ρ + (if x ∈ Z_tot then (4 : ℝ) else 0) + (if u ∈ Z_tot then (4 : ℝ) else 0)) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun u hu => hpt_bound x hx u hu
    _ = (∑ x ∈ Sstar, ∑ _u ∈ H.neighborFinset x \ Sstar, (8 * ρ)) +
        (∑ x ∈ Sstar, ∑ _u ∈ H.neighborFinset x \ Sstar, (if x ∈ Z_tot then (4 : ℝ) else 0)) +
        (∑ x ∈ Sstar, ∑ u ∈ H.neighborFinset x \ Sstar, (if u ∈ Z_tot then (4 : ℝ) else 0)) := by
        simp_rw [Finset.sum_add_distrib]
    _ = 8 * ρ * dirichletEnergy H f +
        (∑ x ∈ Sstar, ∑ _u ∈ H.neighborFinset x \ Sstar, (if x ∈ Z_tot then (4 : ℝ) else 0)) +
        (∑ x ∈ Sstar, ∑ u ∈ H.neighborFinset x \ Sstar, (if u ∈ Z_tot then (4 : ℝ) else 0)) := by
        congr 2
        have hconst : ∑ x ∈ Sstar, ∑ _u ∈ H.neighborFinset x \ Sstar, (8 * ρ) =
            8 * ρ * ∑ x ∈ Sstar, ((H.neighborFinset x \ Sstar).card : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [hconst, hsum_cut]
    _ ≤ 8 * ρ * dirichletEnergy H f + 8 * ∑ x ∈ Z_tot, localDirichlet H x f := by
        linarith only [hterm_x, hterm_u]

/-! ## Section 4: Analytic Tail Bound for Row Restoration -/

/-- Elementary quadratic lower bound `x² / 4 ≤ Real.exp x` for `0 ≤ x`. -/
private lemma sq_div_four_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 4 ≤ Real.exp x := by
  have h1 : 1 + x / 2 ≤ Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
  have h2 : (1 + x / 2) ^ 2 ≤ (Real.exp (x / 2)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) h1 2
  have h3 : (Real.exp (x / 2)) ^ 2 = Real.exp x := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  nlinarith only [h2, h3, hx]

/-- Row-restoration tail estimate: for sufficiently large `D` (depending only on `c_all, K_row`),
`((2 + K_row) * D) * exp(-2 ρ² c_all D) ≤ exp(-D^(7/10)) ≤ ρ / 4`. -/
lemma lemma53_row_tail_bound {c_all K_row D ρ : ℝ}
    (hc : 0 < c_all) (hK : 0 ≤ K_row)
    (hD64 : 64 ≤ D)
    (hD_c : (1 / c_all + 1) ^ 5 ≤ D)
    (hD_K : (4 * max (2 + K_row) 4) ^ 3 ≤ D)
    (hρ_lo : D ^ (-(1 / 20 : ℝ)) ≤ ρ) :
    let ξ : ℝ := Real.exp (-D ^ (7 / 10 : ℝ))
    0 ≤ ξ ∧ ξ ≤ ρ / 4 ∧
      (2 + K_row) * D * Real.exp (-2 * ρ ^ 2 * (c_all * D)) ≤ ξ := by
  intro ξ
  have hD_pos : 0 < D := by linarith
  have hD1 : 1 ≤ D := by linarith
  have hD7_nn : 0 ≤ D ^ (7 / 10 : ℝ) := Real.rpow_nonneg hD_pos.le _
  have hstep_c : 1 ≤ c_all * D ^ (2 / 10 : ℝ) := by
    have hbase : 0 ≤ 1 / c_all + 1 := by positivity
    have h1 : ((1 / c_all + 1) ^ 5) ^ (2 / 10 : ℝ) ≤ D ^ (2 / 10 : ℝ) :=
      Real.rpow_le_rpow (pow_nonneg hbase 5) hD_c (by norm_num)
    have h2 : ((1 / c_all + 1) ^ 5) ^ (2 / 10 : ℝ) = 1 / c_all + 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase]
      norm_num
    rw [h2] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hc.le
    have hsimp : c_all * (1 / c_all + 1) = 1 + c_all := by field_simp [ne_of_gt hc]
    linarith only [hmul, hsimp, hc]
  have hstep_K : max (2 + K_row) 4 * D ≤ Real.exp (D ^ (7 / 10 : ℝ)) := by
    let M : ℝ := max (2 + K_row) 4
    have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (le_max_right _ _)
    have h1 : ((4 * M) ^ 3) ^ (4 / 10 : ℝ) ≤ D ^ (4 / 10 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hD_K (by norm_num)
    have h2 : 4 * M ≤ ((4 * M) ^ 3) ^ (4 / 10 : ℝ) := by
      have h4M1 : 1 ≤ 4 * M := by
        have : (4 : ℝ) ≤ M := le_max_right _ _
        linarith
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hexp : (1 : ℝ) ≤ (3 : ℕ) * (4 / 10 : ℝ) := by norm_num
      have hpow := Real.rpow_le_rpow_of_exponent_le h4M1 hexp
      simpa using hpow
    have h3 : 4 * M ≤ D ^ (4 / 10 : ℝ) := le_trans h2 h1
    have hsq_eq : (D ^ (7 / 10 : ℝ)) ^ 2 / 4 = (D ^ (4 / 10 : ℝ) / 4) * D := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]
      have h14 : (7 / 10 : ℝ) * (2 : ℕ) = (4 / 10 : ℝ) + 1 := by norm_num
      rw [h14, Real.rpow_add hD_pos, Real.rpow_one]
      ring
    have h4 : M * D ≤ (D ^ (7 / 10 : ℝ)) ^ 2 / 4 := by
      rw [hsq_eq]
      nlinarith only [h3, hD_pos]
    exact le_trans h4 (sq_div_four_le_exp hD7_nn)
  have hξ_pos : 0 < ξ := Real.exp_pos _
  have hξ_le_inv : ξ ≤ (max (2 + K_row) 4 * D)⁻¹ := by
    dsimp only [ξ]
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) hstep_K
  have hξ_le_rho : ξ ≤ ρ / 4 := by
    have h1 : (max (2 + K_row) 4 * D)⁻¹ ≤ (4 * D)⁻¹ :=
      inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right (le_max_right _ _) hD_pos.le)
    have h2 : D⁻¹ ≤ D ^ (-(1 / 20 : ℝ)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    have h3 : (4 * D)⁻¹ = D⁻¹ / 4 := by ring
    linarith only [hξ_le_inv, h1, h2, h3, hρ_lo]
  have h2rho : 2 * D ^ (7 / 10 : ℝ) ≤ 2 * ρ ^ 2 * (c_all * D) := by
    have hρ2 : D ^ (-(1 / 10 : ℝ)) ≤ ρ ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hD_pos.le _) hρ_lo 2
      have h2 : (D ^ (-(1 / 20 : ℝ))) ^ 2 = D ^ (-(1 / 10 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]
        congr 1; norm_num
      rwa [h2] at h1
    have hmul : c_all * D ^ (9 / 10 : ℝ) ≤ ρ ^ 2 * (c_all * D) := by
      have h1 := mul_le_mul_of_nonneg_right hρ2 (mul_nonneg hc.le hD_pos.le)
      have h2 : D ^ (-(1 / 10 : ℝ)) * (c_all * D) = c_all * D ^ (9 / 10 : ℝ) := by
        have h9 : -(1 / 10 : ℝ) + 1 = 9 / 10 := by norm_num
        calc D ^ (-(1 / 10 : ℝ)) * (c_all * D)
            = c_all * (D ^ (-(1 / 10 : ℝ)) * D ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = c_all * D ^ (-(1 / 10 : ℝ) + 1) := by rw [← Real.rpow_add hD_pos]
          _ = c_all * D ^ (9 / 10 : ℝ) := by rw [h9]
      rwa [h2] at h1
    have h9_eq : D ^ (9 / 10 : ℝ) = D ^ (2 / 10 : ℝ) * D ^ (7 / 10 : ℝ) := by
      rw [← Real.rpow_add hD_pos]
      congr 1; norm_num
    have hstep2 : D ^ (7 / 10 : ℝ) ≤ c_all * D ^ (9 / 10 : ℝ) := by
      rw [h9_eq, ← mul_assoc]
      exact le_mul_of_one_le_left hD7_nn hstep_c
    linarith only [hmul, hstep2]
  have htail : (2 + K_row) * D * Real.exp (-2 * ρ ^ 2 * (c_all * D)) ≤ ξ := by
    have hexp_le : Real.exp (-2 * ρ ^ 2 * (c_all * D)) ≤ ξ * ξ := by
      dsimp only [ξ]
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      linarith only [h2rho]
    have hprod1 : (2 + K_row) * D * ξ ≤ 1 := by
      have h1 : (2 + K_row) * D ≤ max (2 + K_row) 4 * D :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hD_pos.le
      have h2 : (2 + K_row) * D * ξ ≤ (max (2 + K_row) 4 * D) * (max (2 + K_row) 4 * D)⁻¹ :=
        mul_le_mul h1 hξ_le_inv hξ_pos.le (by positivity)
      rwa [mul_inv_cancel₀ (by positivity)] at h2
    calc (2 + K_row) * D * Real.exp (-2 * ρ ^ 2 * (c_all * D))
        ≤ (2 + K_row) * D * (ξ * ξ) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = ((2 + K_row) * D * ξ) * ξ := by ring
      _ ≤ 1 * ξ := mul_le_mul_of_nonneg_right hprod1 hξ_pos.le
      _ = ξ := one_mul ξ
  exact ⟨hξ_pos.le, hξ_le_rho, htail⟩

/-! ## Section 5: Deterministic Condition (B) Assembly -/

/-- Deterministic assembly of `ConditionB` on `H[W]` from Lemma 5.1 majority extensions and
Lemma 5.2 signed-sum bounds. -/
lemma lemma53_conditionB_assemble {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts H L R)
    {D ρ T C_P C_ext C_52 : ℝ}
    (hD_pos : 0 < D) (hlogD_ge1 : 1 ≤ Real.log D)
    (hρ0 : 0 < ρ) (hρ_le : ρ ≤ 1 / 10)
    (hT_pos : 0 < T) (_hCP : 0 < C_P) (hCext : 0 < C_ext) (hC52 : 0 < C_52)
    (hdeg_lo : ∀ x : V, (1 / 2 : ℝ) * D ≤ (H.degree x : ℝ))
    (hdeg_hi : ∀ x : V, (H.degree x : ℝ) ≤ 2 * D)
    (hdeg_rho : ∀ x : V, |(H.degree x : ℝ) / D - 1| ≤ ρ / 2)
    (hP : ConditionP H C_P T)
    (Z_rand B : Finset V) (hdisj : Disjoint Z_rand B)
    (hZ_deg : ∀ x : V, ((H.neighborFinset x ∩ (Z_rand ∪ B)).card : ℝ) ≤ 8 * ρ * (H.degree x : ℝ))
    (hbal_W : partImbalance (Spec.induceLeft L (Finset.univ \ (Z_rand ∪ B))) Finset.univ = 0)
    (hCext_small : 8 * C_ext * ρ ≤ 1 / 2)
    (h8ρ_half : 8 * ρ ≤ 1 / 2)
    (hT8_small : 16 * C_P * T ^ (-8 : ℤ) ≤ ρ)
    (hT2_small : T ^ (-2 : ℤ) ≤ ρ)
    (h51_ext : ∀ (S : Finset (↑(Finset.univ \ (Z_rand ∪ B) : Finset V))),
      2 * S.card ≤ (Finset.univ \ (Z_rand ∪ B) : Finset V).card →
      ∃ Sstar : Finset V,
        (∀ w : (↑(Finset.univ \ (Z_rand ∪ B) : Finset V)), w.1 ∈ Sstar ↔ w ∈ S) ∧
        let f : V → ℝ := fun v => if v ∈ Sstar then 1 else 0
        (∑ x ∈ Z_rand ∪ B, localDirichlet H x f) ≤ C_ext * (8 * ρ) * dirichletEnergy H f ∧
        D * ((B ∩ Sstar).card : ℝ) ≤ C_ext * (8 * ρ + T ^ (-2 : ℤ)) * dirichletEnergy H f)
    (h52_signed : ∀ Sstar : Finset V,
      let f : V → ℝ := fun v => if v ∈ Sstar then 1 else 0
      let z : V → ℝ := fun x =>
        partSign L x * D * ((if x ∈ Z_rand then (0 : ℝ) else 1) - (1 - ρ) * (H.degree x : ℝ) / D) /
          (H.degree x : ℝ)
      |degInner H f (rwOp H z)| ≤
        C_52 * (6 * ρ) * Real.log D * dirichletEnergy H f + T ^ (-10 : ℤ) * degNormSq H f) :
    let W : Finset V := Finset.univ \ (Z_rand ∪ B)
    ConditionB (Spec.induceFinset H W) (Spec.induceLeft L W) (Spec.induceRight R W)
      D (2 * (81 * C_ext + 6 * C_52 + 10) * ρ * Real.log D) := by
  intro W
  let Z_tot : Finset V := Z_rand ∪ B
  let z : V → ℝ := fun x =>
    partSign L x * D * ((if x ∈ Z_rand then (0 : ℝ) else 1) - (1 - ρ) * (H.degree x : ℝ) / D) /
      (H.degree x : ℝ)
  have hdeg_pos : ∀ x : V, 0 < H.degree x := fun x =>
    Nat.cast_pos.mp (lt_of_lt_of_le (by linarith : (0 : ℝ) < (1 / 2 : ℝ) * D) (hdeg_lo x))
  have hbipW : BipartiteParts (Spec.induceFinset H W) (Spec.induceLeft L W) (Spec.induceRight R W) :=
    hbip.induce (W : Set V)
  have hz_all : ∀ x : V, |z x| ≤ 2 := by
    intro x
    have hd_pos : (0 : ℝ) < (H.degree x : ℝ) := Nat.cast_pos.mpr (hdeg_pos x)
    have hp_lo : 1 - 3 * ρ / 2 ≤ (1 - ρ) * (H.degree x : ℝ) / D := by
      have h1 := (abs_le.mp (hdeg_rho x)).1
      have h2 : (1 - ρ) * ((H.degree x : ℝ) / D) = (1 - ρ) * (H.degree x : ℝ) / D := by ring
      rw [← h2]
      nlinarith only [h1, hρ0, hρ_le]
    have hp_hi : (1 - ρ) * (H.degree x : ℝ) / D ≤ 1 - ρ / 2 := by
      have h1 := (abs_le.mp (hdeg_rho x)).2
      have h2 : (1 - ρ) * ((H.degree x : ℝ) / D) = (1 - ρ) * (H.degree x : ℝ) / D := by ring
      rw [← h2]
      nlinarith only [h1, hρ0, hρ_le]
    have hsign : |partSign L x| = 1 := by unfold partSign; split_ifs <;> norm_num
    have hD_div : D / (H.degree x : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hd_pos]
      linarith only [hdeg_lo x]
    have hdiff_le : |(if x ∈ Z_rand then (0 : ℝ) else 1) - (1 - ρ) * (H.degree x : ℝ) / D| ≤ 1 := by
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith only [hp_lo, hp_hi, hρ0, hρ_le]
    have hrew : z x = partSign L x * (D / (H.degree x : ℝ)) *
        ((if x ∈ Z_rand then (0 : ℝ) else 1) - (1 - ρ) * (H.degree x : ℝ) / D) := by
      simp only [z]; ring
    rw [hrew, abs_mul, abs_mul, hsign, one_mul, abs_of_nonneg (div_nonneg hD_pos.le hd_pos.le)]
    have hnn1 : 0 ≤ D / (H.degree x : ℝ) := div_nonneg hD_pos.le hd_pos.le
    have hnn2 : 0 ≤ |(if x ∈ Z_rand then (0 : ℝ) else 1) - (1 - ρ) * (H.degree x : ℝ) / D| :=
      abs_nonneg _
    nlinarith only [hD_div, hdiff_le, hnn1, hnn2]
  have hz_out : ∀ x : V, x ∉ Z_rand → |z x| ≤ 4 * ρ := by
    intro x hx
    have hd_pos : (0 : ℝ) < (H.degree x : ℝ) := Nat.cast_pos.mpr (hdeg_pos x)
    have hp_lo : 1 - 3 * ρ / 2 ≤ (1 - ρ) * (H.degree x : ℝ) / D := by
      have h1 := (abs_le.mp (hdeg_rho x)).1
      have h2 : (1 - ρ) * ((H.degree x : ℝ) / D) = (1 - ρ) * (H.degree x : ℝ) / D := by ring
      rw [← h2]
      nlinarith only [h1, hρ0, hρ_le]
    have hp_hi : (1 - ρ) * (H.degree x : ℝ) / D ≤ 1 - ρ / 2 := by
      have h1 := (abs_le.mp (hdeg_rho x)).2
      have h2 : (1 - ρ) * ((H.degree x : ℝ) / D) = (1 - ρ) * (H.degree x : ℝ) / D := by ring
      rw [← h2]
      nlinarith only [h1, hρ0, hρ_le]
    have hsign : |partSign L x| = 1 := by unfold partSign; split_ifs <;> norm_num
    have hD_div : D / (H.degree x : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hd_pos]
      linarith only [hdeg_lo x]
    have hdiff_le : |1 - (1 - ρ) * (H.degree x : ℝ) / D| ≤ 3 * ρ / 2 := by
      rw [abs_le]; constructor <;> linarith only [hp_lo, hp_hi, hρ0]
    have hrew : z x = partSign L x * (D / (H.degree x : ℝ)) * (1 - (1 - ρ) * (H.degree x : ℝ) / D) := by
      simp only [z, hx, ↓reduceIte]; ring
    rw [hrew, abs_mul, abs_mul, hsign, one_mul, abs_of_nonneg (div_nonneg hD_pos.le hd_pos.le)]
    have hnn : 0 ≤ D / (H.degree x : ℝ) := div_nonneg hD_pos.le hd_pos.le
    nlinarith only [hD_div, hdiff_le, hnn, hρ0]
  -- Prove Condition (B) for any small subset `2 * S.card ≤ W.card`.
  have hsmall : ∀ S : Finset W, 2 * S.card ≤ W.card →
      |(cutLeftCount (Spec.induceFinset H W) (Spec.induceLeft L W) S : ℝ) -
        (cutRightCount (Spec.induceFinset H W) (Spec.induceRight R W) S : ℝ) -
        D * partImbalance (Spec.induceLeft L W) S| ≤
      2 * (81 * C_ext + 6 * C_52 + 10) * ρ * Real.log D *
        ((cutLeftCount (Spec.induceFinset H W) (Spec.induceLeft L W) S : ℝ) +
          (cutRightCount (Spec.induceFinset H W) (Spec.induceRight R W) S : ℝ)) := by
    intro S hS_small
    obtain ⟨Sstar, hagree, hZ_en, hB_card⟩ := h51_ext S hS_small
    let f : V → ℝ := fun v => if v ∈ Sstar then 1 else 0
    have hE_eq : dirichletEnergy H f =
        (cutLeftCount H L Sstar : ℝ) + (cutRightCount H R Sstar : ℝ) :=
      dirichletEnergy_indicator_eq_cut_sum H hbip Sstar
    have hEW_eq : dirichletEnergy (Spec.induceFinset H W) (fun w => f w.1) =
        (cutLeftCount (Spec.induceFinset H W) (Spec.induceLeft L W) S : ℝ) +
        (cutRightCount (Spec.induceFinset H W) (Spec.induceRight R W) S : ℝ) := by
      have hfeq : (fun w : W => f w.1) = (fun w : W => if w ∈ S then (1 : ℝ) else 0) := by
        ext w; simp only [f, hagree w]
      rw [hfeq]
      exact dirichletEnergy_indicator_eq_cut_sum (Spec.induceFinset H W) hbipW S
    set aW : ℝ := (cutLeftCount (Spec.induceFinset H W) (Spec.induceLeft L W) S : ℝ)
    set bW : ℝ := (cutRightCount (Spec.induceFinset H W) (Spec.induceRight R W) S : ℝ)
    set aS : ℝ := (cutLeftCount H L Sstar : ℝ)
    set bS : ℝ := (cutRightCount H R Sstar : ℝ)
    have hcuts_le := cut_induce_le (L := L) (R := R) H W S Sstar hagree
    have ha_le : aW ≤ aS := Nat.cast_le.mpr hcuts_le.1
    have hb_le : bW ≤ bS := Nat.cast_le.mpr hcuts_le.2
    have hdiff_sum : (aS - aW) + (bS - bW) ≤ ∑ x ∈ Z_tot, localDirichlet H x f := by
      have hcomp := dirichletEnergy_le_induce_add_Z H Z_tot f
      dsimp only at hcomp
      change dirichletEnergy H f ≤
        dirichletEnergy (Spec.induceFinset H W) (fun w => f w.1) +
          ∑ x ∈ Z_tot, localDirichlet H x f at hcomp
      linarith only [hcomp, hE_eq, hEW_eq]
    have hdiff_abs : |(aW - bW) - (aS - bS)| ≤ 8 * C_ext * ρ * dirichletEnergy H f := by
      have h1 : |(aW - bW) - (aS - bS)| ≤ (aS - aW) + (bS - bW) := by
        rw [abs_le]; constructor <;> linarith only [ha_le, hb_le]
      linarith only [h1, hdiff_sum, hZ_en]
    have hEW_ge_half : dirichletEnergy H f ≤ 2 * (aW + bW) := by
      have hE_nn := dirichletEnergy_nonneg H f
      have h1 : 8 * C_ext * ρ * dirichletEnergy H f ≤ (1 / 2 : ℝ) * dirichletEnergy H f :=
        mul_le_mul_of_nonneg_right hCext_small hE_nn
      linarith only [hE_eq, hdiff_sum, hZ_en, h1]
    -- Exact balancing identity:
    -- `degInner H f z = D * (partImbalance W S + ∑_{B ∩ S*} partSign L x) - (1 - ρ) * (a* - b*)`.
    have hid :
        degInner H f z =
          D * partImbalance (Spec.induceLeft L W) S +
          D * (∑ x ∈ B ∩ Sstar, partSign L x) -
          (1 - ρ) * (aS - bS) := by
      have h1 : degInner H f z =
          ∑ x ∈ Sstar, partSign L x * D *
            ((if x ∈ Z_rand then (0 : ℝ) else 1) - (1 - ρ) * (H.degree x : ℝ) / D) := by
        unfold degInner
        have hpt : ∀ x : V, (H.degree x : ℝ) * f x * z x =
            if x ∈ Sstar then partSign L x * D *
              ((if x ∈ Z_rand then (0 : ℝ) else 1) - (1 - ρ) * (H.degree x : ℝ) / D)
            else 0 := fun x => by
          have hd_ne : (H.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg_pos x).ne'
          simp only [f, z]
          by_cases hxS : x ∈ Sstar
          · simp only [hxS, ↓reduceIte]
            field_simp [hd_ne]
          · simp [hxS]
        simp_rw [hpt, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext x; simp
      have h2 :
          ∑ x ∈ Sstar, partSign L x * D *
            ((if x ∈ Z_rand then (0 : ℝ) else 1) - (1 - ρ) * (H.degree x : ℝ) / D) =
          D * (∑ x ∈ Sstar \ Z_rand, partSign L x) -
          (1 - ρ) * (∑ x ∈ Sstar, partSign L x * (H.degree x : ℝ)) := by
        have hsplit_pt : ∀ x ∈ Sstar,
            partSign L x * D *
              ((if x ∈ Z_rand then (0 : ℝ) else 1) - (1 - ρ) * (H.degree x : ℝ) / D) =
            (if x ∉ Z_rand then D * partSign L x else 0) -
            (1 - ρ) * (partSign L x * (H.degree x : ℝ)) := fun x _ => by
          by_cases hx : x ∈ Z_rand
          · simp only [hx, ↓reduceIte, not_true_eq_false]
            field_simp [ne_of_gt hD_pos]
            ring
          · simp only [hx, ↓reduceIte, not_false_eq_true]
            field_simp [ne_of_gt hD_pos]
        rw [Finset.sum_congr rfl hsplit_pt, Finset.sum_sub_distrib, ← Finset.sum_filter,
          ← Finset.mul_sum, ← Finset.mul_sum]
        congr 2
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext x; simp [Finset.mem_sdiff]
      have hpart_S : Sstar \ Z_rand = (Sstar ∩ W) ∪ (B ∩ Sstar) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, W,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hxS, hxZ⟩
          by_cases hxB : x ∈ B
          · exact Or.inr ⟨hxB, hxS⟩
          · exact Or.inl ⟨hxS, by tauto⟩
        · rintro (⟨hxS, hnot⟩ | ⟨hxB, hxS⟩)
          · exact ⟨hxS, fun h => hnot (Or.inl h)⟩
          · exact ⟨hxS, fun hxZ => Finset.disjoint_left.mp hdisj hxZ hxB⟩
      have hdisj_WB : Disjoint (Sstar ∩ W) (B ∩ Sstar) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        have hxW := (Finset.mem_inter.mp h1).2
        have hxB := (Finset.mem_inter.mp h2).1
        exact (Finset.mem_sdiff.mp hxW).2 (Finset.mem_union_right _ hxB)
      have hSW_imb : ∑ x ∈ Sstar ∩ W, partSign L x = partImbalance (Spec.induceLeft L W) S := by
        unfold partImbalance
        have himg : S.image Subtype.val = Sstar ∩ W := by
          ext x
          simp only [Finset.mem_image, Finset.mem_inter]
          constructor
          · rintro ⟨w, hw, rfl⟩; exact ⟨(hagree w).mpr hw, w.2⟩
          · rintro ⟨hxS, hxW⟩; exact ⟨⟨x, hxW⟩, (hagree ⟨x, hxW⟩).mp hxS, rfl⟩
        rw [← himg, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
        refine Finset.sum_congr rfl fun w _ => by
          unfold partSign Spec.induceLeft; rfl
      rw [h1, h2, hpart_S, Finset.sum_union hdisj_WB, hSW_imb,
        sum_partSign_deg_eq_cut_sub H hbip Sstar]
      ring
    -- Poincare bound `degNormSq H f ≤ 16 * C_P * T² * dirichletEnergy H f` (since `2 * S.card ≤ W.card`).
    have hf_poinc : degNormSq H f ≤ 16 * C_P * T ^ 2 * dirichletEnergy H f := by
      have hf01 : ∀ x : V, f x = 0 ∨ f x = 1 := fun x => by simp only [f]; split_ifs <;> simp
      have hvol_Z : ∑ x ∈ Z_tot, (H.degree x : ℝ) ≤ (8 * ρ) * ∑ x : V, (H.degree x : ℝ) := by
        have hswap : ∑ x ∈ Z_tot, (H.degree x : ℝ) =
            ∑ y : V, ((H.neighborFinset y ∩ Z_tot).card : ℝ) := by
          have h1 : ∀ x : V, (H.degree x : ℝ) = ∑ y : V, if H.Adj x y then (1 : ℝ) else 0 := by
            intro x
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 1
            rw [← H.card_neighborFinset_eq_degree x]
            exact_mod_cast congrArg Finset.card (by ext y; simp [SimpleGraph.mem_neighborFinset])
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 1
          exact_mod_cast congrArg Finset.card
            (by ext x; simp [SimpleGraph.mem_neighborFinset, H.adj_comm, and_comm])
        rw [hswap, Finset.mul_sum]
        exact Finset.sum_le_sum fun y _ => hZ_deg y
      let SV : Finset V := S.image Subtype.val
      have hSV_sub : SV ⊆ W := fun x hx => by
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx; exact w.2
      have hWSV_card : (W.card : ℝ) ≤ 2 * ((W \ SV).card : ℝ) := by
        have h1 : (W \ SV).card + SV.card = W.card := Finset.card_sdiff_add_card_eq_card hSV_sub
        have h2 : SV.card = S.card := Finset.card_image_of_injective S Subtype.val_injective
        have h3 : W.card ≤ 2 * (W \ SV).card := by omega
        exact_mod_cast h3
      have hWSV_sub : W \ SV ⊆ Finset.univ \ Sstar := by
        intro x hx
        have hxW : x ∈ W := (Finset.mem_sdiff.mp hx).1
        have hxSV : x ∉ SV := (Finset.mem_sdiff.mp hx).2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxStar => hxSV ?_⟩
        exact Finset.mem_image.mpr ⟨⟨x, hxW⟩, (hagree ⟨x, hxW⟩).mp hxStar, rfl⟩
      have h1m_mean : (1 / 16 : ℝ) ≤ 1 - degMean H f := by
        let Dtot : ℝ := ∑ x : V, (H.degree x : ℝ)
        have hDpos : 0 < Dtot :=
          Finset.sum_pos (fun x _ => Nat.cast_pos.mpr (hdeg_pos x)) Finset.univ_nonempty
        have h1 : (1 / 2 : ℝ) * D * ((W \ SV).card : ℝ) ≤ ∑ x ∈ Finset.univ \ Sstar, (H.degree x : ℝ) := by
          calc (1 / 2 : ℝ) * D * ((W \ SV).card : ℝ)
              = ∑ _x ∈ W \ SV, ((1 / 2 : ℝ) * D) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
            _ ≤ ∑ x ∈ W \ SV, (H.degree x : ℝ) := Finset.sum_le_sum fun x _ => hdeg_lo x
            _ ≤ ∑ x ∈ Finset.univ \ Sstar, (H.degree x : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hWSV_sub fun _ _ _ => Nat.cast_nonneg _
        have h2 : ∑ x ∈ W, (H.degree x : ℝ) ≤ 2 * D * (W.card : ℝ) := by
          calc ∑ x ∈ W, (H.degree x : ℝ)
              ≤ ∑ _x ∈ W, (2 * D) := Finset.sum_le_sum fun x _ => hdeg_hi x
            _ = 2 * D * (W.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        have hnum : ∑ x : V, (H.degree x : ℝ) * f x = ∑ x ∈ Sstar, (H.degree x : ℝ) := by
          simp only [f, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext x; simp
        have hdiff : Dtot - ∑ x ∈ Sstar, (H.degree x : ℝ) =
            ∑ x ∈ Finset.univ \ Sstar, (H.degree x : ℝ) := by
          have h := Finset.sum_sdiff (s₁ := Sstar) (s₂ := Finset.univ)
            (f := fun x => (H.degree x : ℝ)) (Finset.subset_univ Sstar)
          linarith only [h]
        unfold degMean
        rw [hnum, one_sub_div (ne_of_gt hDpos), hdiff, le_div_iff₀ hDpos]
        have hvol_W2 : (1 / 2 : ℝ) * Dtot ≤ ∑ x ∈ W, (H.degree x : ℝ) := by
          have hsplit := Finset.sum_sdiff (s₁ := Z_tot) (s₂ := Finset.univ)
            (f := fun x => (H.degree x : ℝ)) (Finset.subset_univ Z_tot)
          nlinarith only [hvol_Z, hsplit, hDpos, h8ρ_half]
        nlinarith only [h1, h2, hWSV_card, hvol_W2, hD_pos]
      have hvar := degNormSq_sub_degMean_indicator H hdeg_pos f hf01
      have hPf := (conditionP_iff_degMean H C_P T).mp hP f
      have hN_nn := degNormSq_nonneg H f
      nlinarith only [h1m_mean, hvar, hPf, hN_nn]
    -- Combine all 5 error bounds!
    have hE_nn := dirichletEnergy_nonneg H f
    have hLap := abs_degInner_indicator_sub_rwOp_le H hdeg_pos hbip Sstar Z_rand Z_tot
      Finset.subset_union_left z hρ0.le hz_all hz_out
    dsimp only at hLap
    have hSigned := h52_signed Sstar
    dsimp only at hSigned
    have hT10_norm : T ^ (-10 : ℤ) * degNormSq H f ≤ ρ * dirichletEnergy H f := by
      have h1 : T ^ (-10 : ℤ) * degNormSq H f ≤ T ^ (-10 : ℤ) * (16 * C_P * T ^ 2 * dirichletEnergy H f) :=
        mul_le_mul_of_nonneg_left hf_poinc (by positivity)
      have h2 : T ^ (-10 : ℤ) * (16 * C_P * T ^ 2 * dirichletEnergy H f) =
          (16 * C_P * T ^ (-8 : ℤ)) * dirichletEnergy H f := by
        have hTne : T ≠ 0 := ne_of_gt hT_pos
        have hpow : T ^ (-10 : ℤ) * T ^ 2 = T ^ (-8 : ℤ) := by
          rw [← zpow_natCast T 2, ← zpow_add₀ hTne]; norm_num
        calc T ^ (-10 : ℤ) * (16 * C_P * T ^ 2 * dirichletEnergy H f)
            = 16 * C_P * (T ^ (-10 : ℤ) * T ^ 2) * dirichletEnergy H f := by ring
          _ = (16 * C_P * T ^ (-8 : ℤ)) * dirichletEnergy H f := by rw [hpow]
      have h3 : (16 * C_P * T ^ (-8 : ℤ)) * dirichletEnergy H f ≤ ρ * dirichletEnergy H f :=
        mul_le_mul_of_nonneg_right hT8_small hE_nn
      linarith only [h1, h2, h3]
    have hB_term : |D * ∑ x ∈ B ∩ Sstar, partSign L x| ≤ 9 * C_ext * ρ * dirichletEnergy H f := by
      have h1 : |∑ x ∈ B ∩ Sstar, partSign L x| ≤ ((B ∩ Sstar).card : ℝ) := by
        calc |∑ x ∈ B ∩ Sstar, partSign L x|
            ≤ ∑ x ∈ B ∩ Sstar, |partSign L x| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ _x ∈ B ∩ Sstar, (1 : ℝ) :=
              Finset.sum_congr rfl fun x _ => by unfold partSign; split_ifs <;> norm_num
          _ = ((B ∩ Sstar).card : ℝ) := by simp
      have h2 : |D * ∑ x ∈ B ∩ Sstar, partSign L x| ≤ D * ((B ∩ Sstar).card : ℝ) := by
        rw [abs_mul, abs_of_nonneg hD_pos.le]
        exact mul_le_mul_of_nonneg_left h1 hD_pos.le
      have h3 : C_ext * (8 * ρ + T ^ (-2 : ℤ)) ≤ 9 * C_ext * ρ := by
        nlinarith only [hT2_small, hCext]
      have h4 := mul_le_mul_of_nonneg_right h3 hE_nn
      linarith only [h2, hB_card, h4]
    have hsplit_main :
        aW - bW - D * partImbalance (Spec.induceLeft L W) S =
          ((aW - bW) - (aS - bS)) + ρ * (aS - bS) -
          degInner H f (fun x => z x - rwOp H z x) -
          degInner H f (rwOp H z) +
          D * ∑ x ∈ B ∩ Sstar, partSign L x := by
      have hdeg_split : degInner H f z =
          degInner H f (fun x => z x - rwOp H z x) + degInner H f (rwOp H z) := by
        unfold degInner
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      linarith only [hid, hdeg_split]
    have hrho_cut : |ρ * (aS - bS)| ≤ ρ * dirichletEnergy H f := by
      have haS_nn : 0 ≤ aS := Nat.cast_nonneg _
      have hbS_nn : 0 ≤ bS := Nat.cast_nonneg _
      have h1 : |aS - bS| ≤ aS + bS := by rw [abs_le]; constructor <;> linarith only [haS_nn, hbS_nn]
      rw [abs_mul, abs_of_nonneg hρ0.le, hE_eq]
      exact mul_le_mul_of_nonneg_left h1 hρ0.le
    have htri :
        |aW - bW - D * partImbalance (Spec.induceLeft L W) S| ≤
          |(aW - bW) - (aS - bS)| + |ρ * (aS - bS)| +
          |degInner H f (fun x => z x - rwOp H z x)| + |degInner H f (rwOp H z)| +
          |D * ∑ x ∈ B ∩ Sstar, partSign L x| := by
      rw [hsplit_main]
      have h1 := abs_add_le
        (((aW - bW) - (aS - bS)) + ρ * (aS - bS) -
          degInner H f (fun x => z x - rwOp H z x) - degInner H f (rwOp H z))
        (D * ∑ x ∈ B ∩ Sstar, partSign L x)
      have h2 := abs_sub
        (((aW - bW) - (aS - bS)) + ρ * (aS - bS) - degInner H f (fun x => z x - rwOp H z x))
        (degInner H f (rwOp H z))
      have h3 := abs_sub
        (((aW - bW) - (aS - bS)) + ρ * (aS - bS))
        (degInner H f (fun x => z x - rwOp H z x))
      have h4 := abs_add_le ((aW - bW) - (aS - bS)) (ρ * (aS - bS))
      linarith only [h1, h2, h3, h4]
    have hcomb_E :
        |aW - bW - D * partImbalance (Spec.induceLeft L W) S| ≤
          (81 * C_ext + 6 * C_52 + 10) * ρ * Real.log D * dirichletEnergy H f := by
      have hnonlog :
          (81 * C_ext + 10) * ρ * dirichletEnergy H f ≤
            (81 * C_ext + 10) * ρ * Real.log D * dirichletEnergy H f := by
        have hpos_c : 0 ≤ (81 * C_ext + 10) * ρ := by positivity
        have h1 : (81 * C_ext + 10) * ρ ≤ (81 * C_ext + 10) * ρ * Real.log D :=
          le_mul_of_one_le_right hpos_c hlogD_ge1
        exact mul_le_mul_of_nonneg_right h1 hE_nn
      linarith only [htri, hdiff_abs, hrho_cut, hLap, hZ_en, hSigned, hT10_norm, hB_term, hnonlog]
    have hcoef_nn : 0 ≤ (81 * C_ext + 6 * C_52 + 10) * ρ * Real.log D := by positivity
    have hmul_W := mul_le_mul_of_nonneg_left hEW_ge_half hcoef_nn
    linarith only [hcomb_E, hmul_W]
  -- Extend from `2 * S.card ≤ W.card` to all `S : Finset W` via complement symmetry.
  intro S
  by_cases hS : 2 * S.card ≤ W.card
  · exact hsmall S hS
  · have hcompl_small : 2 * (Finset.univ \ S).card ≤ W.card := by
      have h1 : (Finset.univ \ S).card + S.card = W.card := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
        simpa using this
      omega
    exact conditionB_of_compl (Spec.induceFinset H W) hbipW hbal_W S
      (hsmall (Finset.univ \ S) hcompl_small)


end Conjectures.Erdos.P585
