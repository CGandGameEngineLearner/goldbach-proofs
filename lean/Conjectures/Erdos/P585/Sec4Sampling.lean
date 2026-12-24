import Mathlib
import Conjectures.Erdos.P585.HoffmanRounding

/-!
# Section 4 Sampling, Coupled Redraw, Two-Bisection Contraction, and Section 9 Transfer

This module formalizes four core quantitative components from Sections 4, 5, and 9 of
Wang and Yu (arXiv:2612.05410v1) for Erdos Problem 585:

1. **Section 4 Lemma 4.1 Spectral Projection Recovery of Condition `(P)`**:
   Degree-weighted inner product orthogonality cancellation `⟨w, (I - P) g⟩_d = 0`,
   redraw residual transfer bound `∑ d_x (Δ R_x(g))^2 ≤ p_0^{-2} ∑_{y ∈ B} E_y(g)`,
   and full algebraic closure recovering the Poincare inequality `(P)` on `H[S]`
   (`spectral_projection_recovers_P`).
2. **Section 4 Lemma 4.1 Coupled LLL Redraw Mean-Shift Arithmetic**:
   Exact properties of `q_y = max 0 (1 - δ * s_y / 40)` and the unmarked-row conditional
   mean-shift bound `≤ (δ / 4 + (δ / 20) * (2 + δ / 4)) * |A| < (δ / 2) * |A|`
   (`coupled_redraw_mean_shift`).
3. **Section 5 Proposition 2.1 `k = 2` Two-Bisection Parameter Contraction**:
   Exact contraction `0.999 * 2^(1/40) > 1`, two-step block halving from `≤ 3` to `1`,
   preservation of `D / r ≥ A / 16` (`prop21_two_bisections_params`), and the abstract
   2-bisection induction producing two edge-disjoint spanning subgraphs on the exact same
   vertex set with singleton blocks (`prop21_two_bisections_oracle`).
4. **Section 9 `q`-Cancellation Transfer of Condition `(B)`**:
   Bipartite degree-sign balancing `2 * j(B) + j(P_0) = 0 → j(P_0) = 0 → j(B) = 0` and
   the `q`-cancellation inequality transferring Condition `(B)` to `W = V \ (U ∪ B)`
   (`sec9_q_cancellation_transfer`).
-/

open scoped BigOperators

namespace Conjectures.Erdos.P585

/-! ## Section 1: Lemma 4.1 Spectral Projection Recovery of Condition (P) -/

/-- Degree-weighted inner product `⟨u, v⟩_d = ∑_x d_x u_x v_x`. -/
def s4DegInner {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V → ℝ) : ℝ :=
  ∑ x : V, (G.degree x : ℝ) * u x * v x

/-- Random-walk operator `(P u)_x = d_x⁻¹ ∑_{y ~ x} u_y` (zero at isolated vertices). -/
noncomputable def s4RwOp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → ℝ) (x : V) : ℝ :=
  (G.degree x : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset x, u y

/-- Weighted sampled Dirichlet energy `F(f)` on `S` with inclusion probabilities `p`. -/
noncomputable def sampleEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ) (S : Finset V) (f : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ G.neighborFinset x,
    ((if x ∈ S then (1 : ℝ) else 0) * (if y ∈ S then (1 : ℝ) else 0) / (p x * p y)) *
      (f x - f y) ^ 2

/-- Weighted sampled Dirichlet bilinear form `F(u, v)` on `S`. -/
noncomputable def sampleBilin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ) (S : Finset V) (u v : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ G.neighborFinset x,
    ((if x ∈ S then (1 : ℝ) else 0) * (if y ∈ S then (1 : ℝ) else 0) / (p x * p y)) *
      (u x - u y) * (v x - v y)

/-- Induced Dirichlet energy `E_{H[S]}(f)` on the induced subgraph `H[S]`. -/
noncomputable def inducedEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (f : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x ∈ S, ∑ y ∈ G.neighborFinset x ∩ S, (f x - f y) ^ 2

/-- Sampled gradient residual `R_x(g) = d_x⁻¹ ∑_{y ~ x} (X_y / p_y - 1) (g_x - g_y)`. -/
noncomputable def sampleResidual {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ) (X : V → ℝ) (g : V → ℝ) (x : V) : ℝ :=
  (G.degree x : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset x, (X y / p y - 1) * (g x - g y)

private lemma sum_adj_swap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : V → V → ℝ) :
    ∑ x : V, ∑ y ∈ G.neighborFinset x, F x y =
      ∑ x : V, ∑ y ∈ G.neighborFinset x, F y x := by
  have hconv : ∀ a : V → V → ℝ,
      ∑ x : V, ∑ y ∈ G.neighborFinset x, a x y =
        ∑ x : V, ∑ y : V, if G.Adj x y then a x y else 0 := by
    intro a
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y
    simp [SimpleGraph.mem_neighborFinset]
  rw [hconv, hconv, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hadj : G.Adj y x
  · have hadj' : G.Adj x y := (G.adj_comm y x).mp hadj
    simp [hadj, hadj']
  · have hadj' : ¬ G.Adj x y := fun h => hadj ((G.adj_comm x y).mp h)
    simp [hadj, hadj']

/-- **Orthogonality cancellation (Lemma 4.1, p. 6)**:
If `L` is a `P`-invariant subspace (`∀ u ∈ L, s4RwOp G u ∈ L`), `g ∈ L`, and `w ⊥_d L`,
then `⟨w, (I - P) g⟩_d = 0`. -/
theorem degInner_orth_laplacian_eq_zero
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Submodule ℝ (V → ℝ))
    (hL_inv : ∀ u ∈ L, s4RwOp G u ∈ L)
    (g w : V → ℝ) (hg : g ∈ L)
    (hw_orth : ∀ u ∈ L, s4DegInner G w u = 0) :
    s4DegInner G w (fun x => g x - s4RwOp G g x) = 0 := by
  have hsub : (fun x => g x - s4RwOp G g x) ∈ L := L.sub_mem hg (hL_inv g hg)
  exact hw_orth _ hsub

/-- **Mixed-term identity (Lemma 4.1, p. 6)**:
For `h` supported on `S`, `w x = h x / p x`, and `X = 1_S`, we have
`F(g, h) = ⟨w, (I - P) g⟩_d + ⟨w, R(g)⟩_d`. -/
theorem sampleBilin_eq_degInner_laplacian_add_residual
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpos_deg : ∀ x : V, 0 < G.degree x)
    (p : V → ℝ) (S : Finset V) (g h : V → ℝ)
    (hh_supp : ∀ x, x ∉ S → h x = 0) :
    let X : V → ℝ := fun x => if x ∈ S then 1 else 0
    let w : V → ℝ := fun x => h x / p x
    sampleBilin G p S g h =
      s4DegInner G w (fun x => g x - s4RwOp G g x) + s4DegInner G w (sampleResidual G p X g) := by
  intro X w
  -- Split (h x - h y) and symmetrize the two halves.
  have hsplit :
      sampleBilin G p S g h =
        ∑ x : V, ∑ y ∈ G.neighborFinset x,
          (X x * X y / (p x * p y)) * (g x - g y) * h x := by
    unfold sampleBilin
    have h1 :
        ∑ x : V, ∑ y ∈ G.neighborFinset x,
          (X x * X y / (p x * p y)) * (g x - g y) * (h x - h y) =
        (∑ x : V, ∑ y ∈ G.neighborFinset x, (X x * X y / (p x * p y)) * (g x - g y) * h x) -
        (∑ x : V, ∑ y ∈ G.neighborFinset x, (X x * X y / (p x * p y)) * (g x - g y) * h y) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h2 :
        ∑ x : V, ∑ y ∈ G.neighborFinset x, (X x * X y / (p x * p y)) * (g x - g y) * h y =
          - ∑ x : V, ∑ y ∈ G.neighborFinset x, (X x * X y / (p x * p y)) * (g x - g y) * h x := by
      rw [sum_adj_swap G (fun x y => (X x * X y / (p x * p y)) * (g x - g y) * h y)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    change (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ G.neighborFinset x,
      (X x * X y / (p x * p y)) * (g x - g y) * (h x - h y) = _
    rw [h1, h2]
    ring
  rw [hsplit]
  -- Simplify X x * h x / p x = w x using hh_supp.
  have hXw : ∀ x : V, X x * (h x / p x) = w x := by
    intro x
    by_cases hx : x ∈ S
    · simp [X, w, hx]
    · simp [X, w, hx, hh_supp x hx]
  have hrewrite :
      ∑ x : V, ∑ y ∈ G.neighborFinset x, (X x * X y / (p x * p y)) * (g x - g y) * h x =
        ∑ x : V, w x * ∑ y ∈ G.neighborFinset x, (X y / p y) * (g x - g y) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hmul : (X x * X y / (p x * p y)) * (g x - g y) * h x =
        (X x * (h x / p x)) * ((X y / p y) * (g x - g y)) := by ring
    rw [hmul, hXw x]
  rw [hrewrite]
  -- Evaluate the RHS term by term.
  unfold s4DegInner s4RwOp sampleResidual
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hd_ne : (G.degree x : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hpos_deg x))
  have hlap :
      (G.degree x : ℝ) * w x * (g x - (G.degree x : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset x, g y) =
        w x * ∑ y ∈ G.neighborFinset x, (g x - g y) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree x]
    have hinv : (G.degree x : ℝ) * ((G.degree x : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset x, g y) =
        ∑ y ∈ G.neighborFinset x, g y := by
      field_simp [hd_ne]
    calc (G.degree x : ℝ) * w x * (g x - (G.degree x : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset x, g y)
        = w x * ((G.degree x : ℝ) * g x -
            (G.degree x : ℝ) * ((G.degree x : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset x, g y)) := by ring
      _ = w x * ((G.degree x : ℝ) * g x - ∑ y ∈ G.neighborFinset x, g y) := by rw [hinv]
  have hres :
      (G.degree x : ℝ) * w x *
          ((G.degree x : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset x, (X y / p y - 1) * (g x - g y)) =
        w x * ∑ y ∈ G.neighborFinset x, (X y / p y - 1) * (g x - g y) := by
    have hinv : (G.degree x : ℝ) * ((G.degree x : ℝ)⁻¹ *
        ∑ y ∈ G.neighborFinset x, (X y / p y - 1) * (g x - g y)) =
        ∑ y ∈ G.neighborFinset x, (X y / p y - 1) * (g x - g y) := by
      field_simp [hd_ne]
    calc (G.degree x : ℝ) * w x *
          ((G.degree x : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset x, (X y / p y - 1) * (g x - g y))
        = w x * ((G.degree x : ℝ) * ((G.degree x : ℝ)⁻¹ *
            ∑ y ∈ G.neighborFinset x, (X y / p y - 1) * (g x - g y))) := by ring
      _ = w x * ∑ y ∈ G.neighborFinset x, (X y / p y - 1) * (g x - g y) := by rw [hinv]
  rw [hlap, hres, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun y _ => by ring

/-- **Redraw Residual Energy Transfer Bound (Lemma 4.1, p. 6)**:
If two `{0, 1}`-valued indicators `X₁, X₂` agree outside the eligible redraw set `B` and
`p y ≥ p₀ > 0` for all `y`, then the change `Δ R_x(g) = R_x^(X₂)(g) - R_x^(X₁)(g)` satisfies
`∑_x d_x (Δ R_x(g))^2 ≤ p₀⁻² ∑_{y ∈ B} E_y(g)`. -/
theorem redraw_residual_energy_transfer
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (p X₁ X₂ g : V → ℝ) (B : Finset V) (p₀ : ℝ) (hp₀ : 0 < p₀)
    (hp : ∀ y : V, p₀ ≤ p y)
    (hX₁ : ∀ y : V, 0 ≤ X₁ y ∧ X₁ y ≤ 1)
    (hX₂ : ∀ y : V, 0 ≤ X₂ y ∧ X₂ y ≤ 1)
    (hagree : ∀ y : V, y ∉ B → X₁ y = X₂ y) :
    ∑ x : V, (G.degree x : ℝ) *
        (sampleResidual G p X₂ g x - sampleResidual G p X₁ g x) ^ 2 ≤
      p₀⁻¹ ^ 2 * ∑ y ∈ B, localEnergy G g y := by
  have hpt : ∀ x : V,
      (G.degree x : ℝ) * (sampleResidual G p X₂ g x - sampleResidual G p X₁ g x) ^ 2 ≤
        p₀⁻¹ ^ 2 * ∑ y ∈ G.neighborFinset x ∩ B, (g x - g y) ^ 2 := by
    intro x
    by_cases hdx : G.degree x = 0
    · rw [hdx]
      simp only [Nat.cast_zero, zero_mul]
      exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · have hd_pos : (0 : ℝ) < (G.degree x : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdx)
      have hd_ne : (G.degree x : ℝ) ≠ 0 := ne_of_gt hd_pos
      have hdiff :
          sampleResidual G p X₂ g x - sampleResidual G p X₁ g x =
            (G.degree x : ℝ)⁻¹ *
              ∑ y ∈ G.neighborFinset x ∩ B, ((X₂ y - X₁ y) / p y) * (g x - g y) := by
        unfold sampleResidual
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        have hterm : ∀ y : V,
            (X₂ y / p y - 1) * (g x - g y) - (X₁ y / p y - 1) * (g x - g y) =
              ((X₂ y - X₁ y) / p y) * (g x - g y) := fun y => by ring
        simp_rw [hterm]
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun y _ hy => ?_
        have hyB : y ∉ B := by
          intro hmem
          exact hy (Finset.mem_inter.mpr ⟨‹_›, hmem⟩)
        rw [hagree y hyB, sub_self, zero_div, zero_mul]
      rw [hdiff, mul_pow]
      have hCS :
          (∑ y ∈ G.neighborFinset x ∩ B, ((X₂ y - X₁ y) / p y) * (g x - g y)) ^ 2 ≤
            ((G.neighborFinset x ∩ B).card : ℝ) *
              ∑ y ∈ G.neighborFinset x ∩ B, (((X₂ y - X₁ y) / p y) * (g x - g y)) ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (G.neighborFinset x ∩ B)
          (fun _ => (1 : ℝ)) (fun y => ((X₂ y - X₁ y) / p y) * (g x - g y))
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
        exact h
      have hcard_le : ((G.neighborFinset x ∩ B).card : ℝ) ≤ (G.degree x : ℝ) := by
        rw [← G.card_neighborFinset_eq_degree x]
        exact_mod_cast Finset.card_le_card Finset.inter_subset_left
      have hterm_le :
          ∑ y ∈ G.neighborFinset x ∩ B, (((X₂ y - X₁ y) / p y) * (g x - g y)) ^ 2 ≤
            p₀⁻¹ ^ 2 * ∑ y ∈ G.neighborFinset x ∩ B, (g x - g y) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hpy_pos : 0 < p y := lt_of_lt_of_le hp₀ (hp y)
        have habs : |(X₂ y - X₁ y) / p y| ≤ p₀⁻¹ := by
          rw [abs_div, abs_of_pos hpy_pos]
          have hnum : |X₂ y - X₁ y| ≤ 1 := by
            rw [abs_le]
            rcases hX₁ y with ⟨h10, h11⟩
            rcases hX₂ y with ⟨h20, h21⟩
            constructor <;> linarith
          calc |X₂ y - X₁ y| / p y ≤ 1 / p y :=
                div_le_div_of_nonneg_right hnum (le_of_lt hpy_pos)
            _ = (p y)⁻¹ := one_div (p y)
            _ ≤ p₀⁻¹ := inv_anti₀ hp₀ (hp y)
        have hsq : ((X₂ y - X₁ y) / p y) ^ 2 = |(X₂ y - X₁ y) / p y| ^ 2 := (sq_abs _).symm
        rw [hsq]
        exact sq_le_sq' (by linarith [abs_nonneg ((X₂ y - X₁ y) / p y), inv_nonneg.mpr (le_of_lt hp₀)]) habs
      have hsq_nn : 0 ≤ ∑ y ∈ G.neighborFinset x ∩ B, (((X₂ y - X₁ y) / p y) * (g x - g y)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hcomb :
          (∑ y ∈ G.neighborFinset x ∩ B, ((X₂ y - X₁ y) / p y) * (g x - g y)) ^ 2 ≤
            (G.degree x : ℝ) * (p₀⁻¹ ^ 2 * ∑ y ∈ G.neighborFinset x ∩ B, (g x - g y) ^ 2) := by
        calc (∑ y ∈ G.neighborFinset x ∩ B, ((X₂ y - X₁ y) / p y) * (g x - g y)) ^ 2
            ≤ ((G.neighborFinset x ∩ B).card : ℝ) *
                ∑ y ∈ G.neighborFinset x ∩ B, (((X₂ y - X₁ y) / p y) * (g x - g y)) ^ 2 := hCS
          _ ≤ (G.degree x : ℝ) *
                ∑ y ∈ G.neighborFinset x ∩ B, (((X₂ y - X₁ y) / p y) * (g x - g y)) ^ 2 :=
              mul_le_mul_of_nonneg_right hcard_le hsq_nn
          _ ≤ (G.degree x : ℝ) * (p₀⁻¹ ^ 2 * ∑ y ∈ G.neighborFinset x ∩ B, (g x - g y) ^ 2) :=
              mul_le_mul_of_nonneg_left hterm_le (le_of_lt hd_pos)
      have hfac_nn : 0 ≤ (G.degree x : ℝ) * (G.degree x : ℝ)⁻¹ ^ 2 :=
        mul_nonneg (le_of_lt hd_pos) (sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left hcomb hfac_nn
      have hsimp :
          (G.degree x : ℝ) * (G.degree x : ℝ)⁻¹ ^ 2 *
            ((G.degree x : ℝ) * (p₀⁻¹ ^ 2 * ∑ y ∈ G.neighborFinset x ∩ B, (g x - g y) ^ 2)) =
          p₀⁻¹ ^ 2 * ∑ y ∈ G.neighborFinset x ∩ B, (g x - g y) ^ 2 := by
        field_simp [hd_ne]
      linarith
  calc ∑ x : V, (G.degree x : ℝ) * (sampleResidual G p X₂ g x - sampleResidual G p X₁ g x) ^ 2
      ≤ ∑ x : V, p₀⁻¹ ^ 2 * ∑ y ∈ G.neighborFinset x ∩ B, (g x - g y) ^ 2 :=
          Finset.sum_le_sum fun x _ => hpt x
    _ = p₀⁻¹ ^ 2 * ∑ x : V, ∑ y ∈ G.neighborFinset x ∩ B, (g x - g y) ^ 2 := by
          rw [← Finset.mul_sum]
    _ = p₀⁻¹ ^ 2 * ∑ y ∈ B, localEnergy G g y := by
          congr 1
          have h1 : ∀ x : V,
              ∑ y ∈ G.neighborFinset x ∩ B, (g x - g y) ^ 2 =
                ∑ y ∈ G.neighborFinset x, if y ∈ B then (g x - g y) ^ 2 else 0 := by
            intro x
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext y
            simp
          simp_rw [h1]
          rw [sum_adj_swap G (fun x y => if y ∈ B then (g x - g y) ^ 2 else 0)]
          have h2 :
              ∑ x : V, ∑ y ∈ G.neighborFinset x, (if x ∈ B then (g y - g x) ^ 2 else 0) =
                ∑ x : V, if x ∈ B then localEnergy G g x else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hx : x ∈ B
            · simp only [hx, ↓reduceIte]
              unfold localEnergy
              refine Finset.sum_congr rfl fun y _ => by ring
            · simp [hx]
          rw [h2, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext y
          simp

/-- **Lemma 4.1 Spectral Projection Recovery of Condition `(P)` (Sec 4, p. 6)**:
Under the sample degree concentration `(4.4)`, low-frequency concentration `(4.3)` on `L`,
high-frequency spectral gap `|⟨w, P w⟩_d| ≤ ν ‖w‖_d^2`, and the Poincare inequality `(P)` on `H`,
any function `f = g|_S + h` with `w = h / p ⊥_d L` satisfies both the coercive lower bound
`E_{H[S]}(f) ≥ p₀² ((1/4) E(g) + (α/2) N)` and the induced Poincare inequality `(P)` on `H[S]`. -/
theorem spectral_projection_recovers_P
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpos_deg : ∀ x : V, 0 < G.degree x)
    (L : Submodule ℝ (V → ℝ))
    (hL_inv : ∀ u ∈ L, s4RwOp G u ∈ L)
    (S : Finset V) (p : V → ℝ) (p₀ δ ν C_R D C_P T : ℝ)
    (hp₀ : 0 < p₀) (hp_bounds : ∀ x : V, p₀ ≤ p x ∧ p x ≤ 1)
    (hδ : 0 ≤ δ) (hν : 0 ≤ ν)
    (hα_pos : 0 < 1 - δ - ν / p₀)
    (hD_pos : 0 < D)
    (hsmall : 4 * C_R / (p₀ * D) ≤ (1 - δ - ν / p₀) / 2)
    -- Degree concentration (4.4) on S:
    (hdeg_lo : ∀ x ∈ S,
      (1 - δ) * (G.degree x : ℝ) ≤ ∑ y ∈ G.neighborFinset x ∩ S, (p y)⁻¹)
    (hdeg_hi : ∀ x ∈ S,
      ∑ y ∈ G.neighborFinset x ∩ S, (p y)⁻¹ ≤ (1 + δ) * (G.degree x : ℝ))
    -- Function decomposition f = g + h on S, with h supported on S and w = h / p ⊥ L:
    (f g h : V → ℝ) (hg_mem : g ∈ L)
    (hf_eq : ∀ x ∈ S, f x = g x + h x)
    (hh_supp : ∀ x, x ∉ S → h x = 0)
    (hw_orth : ∀ u ∈ L, s4DegInner G (fun x => h x / p x) u = 0)
    -- Spectral gap on L^⊥:
    (hgap : s4DegInner G (fun x => h x / p x) (s4RwOp G (fun x => h x / p x)) ≤
      ν * degreeNormSq G (fun x => h x / p x))
    -- Concentration hypotheses (4.3) on L:
    (hFg : (1 / 2 : ℝ) * totalEnergy G g ≤ sampleEnergy G p S g)
    (hRg : degreeNormSq G (sampleResidual G p (fun x => if x ∈ S then 1 else 0) g) ≤
      C_R * D⁻¹ * totalEnergy G g)
    -- Poincare inequality (P) on H for g around scalar μ:
    (μ : ℝ) (hP_H : ∑ x : V, (G.degree x : ℝ) * (g x - μ) ^ 2 ≤ C_P * T ^ 2 * totalEnergy G g)
    (hCPT_ge : 1 ≤ C_P * T ^ 2) :
    let α := 1 - δ - ν / p₀
    let N := ∑ x ∈ S, (G.degree x : ℝ) * (h x) ^ 2 / p x
    let c₀ := min (1 / 4 : ℝ) (α / 2)
    p₀ ^ 2 * ((1 / 4 : ℝ) * totalEnergy G g + (α / 2) * N) ≤ inducedEnergy G S f ∧
    ∑ x ∈ S, ((G.neighborFinset x ∩ S).card : ℝ) * (f x - μ) ^ 2 ≤
      (2 * (1 + δ) / (p₀ ^ 2 * c₀)) * (C_P * T ^ 2) * inducedEnergy G S f := by
  intro α N c₀
  let X : V → ℝ := fun x => if x ∈ S then 1 else 0
  let w : V → ℝ := fun x => h x / p x
  have hEg_nn : 0 ≤ totalEnergy G g := by
    unfold totalEnergy localEnergy
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hN_nn : 0 ≤ N := by
    refine Finset.sum_nonneg fun x _ => div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (le_of_lt (lt_of_lt_of_le hp₀ (hp_bounds x).1))
  -- Step 1: p₀² F(g + h) ≤ E_{H[S]}(f).
  have hE_ge_F : p₀ ^ 2 * sampleEnergy G p S (fun x => g x + h x) ≤ inducedEnergy G S f := by
    unfold sampleEnergy inducedEnergy
    have hrew :
        ∑ x : V, ∑ y ∈ G.neighborFinset x,
          (X x * X y / (p x * p y)) * ((g x + h x) - (g y + h y)) ^ 2 =
        ∑ x ∈ S, ∑ y ∈ G.neighborFinset x ∩ S,
          (1 / (p x * p y)) * (f x - f y) ^ 2 := by
      have h1 : ∀ x : V,
          ∑ y ∈ G.neighborFinset x,
            (X x * X y / (p x * p y)) * ((g x + h x) - (g y + h y)) ^ 2 =
          if x ∈ S then
            ∑ y ∈ G.neighborFinset x ∩ S, (1 / (p x * p y)) * (f x - f y) ^ 2
          else 0 := by
        intro x
        by_cases hx : x ∈ S
        · simp only [hx, ↓reduceIte]
          have h2 : ∀ y ∈ G.neighborFinset x,
              (X x * X y / (p x * p y)) * ((g x + h x) - (g y + h y)) ^ 2 =
                if y ∈ S then (1 / (p x * p y)) * (f x - f y) ^ 2 else 0 := by
            intro y _
            by_cases hy : y ∈ S
            · simp only [X, hx, hy, ↓reduceIte, mul_one, hf_eq x hx, hf_eq y hy]
            · simp [X, hx, hy]
          rw [Finset.sum_congr rfl h2, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext y
          simp
        · simp [X, hx]
      simp_rw [h1]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x
      simp
    change p₀ ^ 2 * ((1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ G.neighborFinset x,
      (X x * X y / (p x * p y)) * ((g x + h x) - (g y + h y)) ^ 2) ≤ _
    rw [hrew]
    have hmul :
        p₀ ^ 2 * ((1 / 2 : ℝ) * ∑ x ∈ S, ∑ y ∈ G.neighborFinset x ∩ S,
          (1 / (p x * p y)) * (f x - f y) ^ 2) =
        (1 / 2 : ℝ) * ∑ x ∈ S, ∑ y ∈ G.neighborFinset x ∩ S,
          (p₀ ^ 2 / (p x * p y)) * (f x - f y) ^ 2 := by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hmul]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have hpx : 0 < p x := lt_of_lt_of_le hp₀ (hp_bounds x).1
    have hpy : 0 < p y := lt_of_lt_of_le hp₀ (hp_bounds y).1
    have hle1 : p₀ ^ 2 / (p x * p y) ≤ 1 := by
      rw [div_le_one (mul_pos hpx hpy)]
      have h1 : p₀ ≤ p x := (hp_bounds x).1
      have h2 : p₀ ≤ p y := (hp_bounds y).1
      nlinarith
    calc (p₀ ^ 2 / (p x * p y)) * (f x - f y) ^ 2
        ≤ 1 * (f x - f y) ^ 2 := mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)
      _ = (f x - f y) ^ 2 := one_mul _
  -- Step 2: expand F(g + h) = F(g) + 2 F(g, h) + F(h).
  have hF_expand :
      sampleEnergy G p S (fun x => g x + h x) =
        sampleEnergy G p S g + 2 * sampleBilin G p S g h + sampleEnergy G p S h := by
    unfold sampleEnergy sampleBilin
    have hpt : ∀ x y : V,
        ((X x * X y) / (p x * p y)) * ((g x + h x) - (g y + h y)) ^ 2 =
          ((X x * X y) / (p x * p y)) * (g x - g y) ^ 2 +
          2 * (((X x * X y) / (p x * p y)) * (g x - g y) * (h x - h y)) +
          ((X x * X y) / (p x * p y)) * (h x - h y) ^ 2 := fun x y => by ring
    change (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ G.neighborFinset x,
      ((X x * X y) / (p x * p y)) * ((g x + h x) - (g y + h y)) ^ 2 = _
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  -- Step 3: lower bound F(h) ≥ α N.
  have hw_norm_le : degreeNormSq G w ≤ N / p₀ := by
    unfold degreeNormSq
    have hsupp : ∑ x : V, (G.degree x : ℝ) * (w x) ^ 2 =
        ∑ x ∈ S, (G.degree x : ℝ) * (w x) ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_
      simp [w, hh_supp x hx]
    rw [hsupp, div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hpx_pos : 0 < p x := lt_of_lt_of_le hp₀ (hp_bounds x).1
    have hinv : (p x)⁻¹ ≤ p₀⁻¹ := inv_anti₀ hp₀ (hp_bounds x).1
    have hrew : (G.degree x : ℝ) * (w x) ^ 2 =
        (p x)⁻¹ * ((G.degree x : ℝ) * (h x) ^ 2 / p x) := by
      dsimp only [w]
      ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hinv
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (le_of_lt hpx_pos))
  have hFh_eq :
      sampleEnergy G p S h =
        (∑ x ∈ S, ((h x) ^ 2 / p x) * ∑ y ∈ G.neighborFinset x ∩ S, (p y)⁻¹) -
        s4DegInner G w (s4RwOp G w) := by
    unfold sampleEnergy s4DegInner s4RwOp
    have h1 :
        (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ G.neighborFinset x,
          (X x * X y / (p x * p y)) * (h x - h y) ^ 2 =
        (∑ x : V, ∑ y ∈ G.neighborFinset x, (X x * X y / (p x * p y)) * (h x) ^ 2) -
        (∑ x : V, ∑ y ∈ G.neighborFinset x, (X x * X y / (p x * p y)) * h x * h y) := by
      have hexp : ∀ x y : V,
          (X x * X y / (p x * p y)) * (h x - h y) ^ 2 =
            (X x * X y / (p x * p y)) * (h x) ^ 2 +
            (X x * X y / (p x * p y)) * (h y) ^ 2 -
            2 * ((X x * X y / (p x * p y)) * h x * h y) := fun x y => by ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsym :
          ∑ x : V, ∑ y ∈ G.neighborFinset x, (X x * X y / (p x * p y)) * (h y) ^ 2 =
            ∑ x : V, ∑ y ∈ G.neighborFinset x, (X x * X y / (p x * p y)) * (h x) ^ 2 := by
        rw [sum_adj_swap G (fun x y => (X x * X y / (p x * p y)) * (h y) ^ 2)]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      rw [hsym]
      ring
    change (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ G.neighborFinset x,
      (X x * X y / (p x * p y)) * (h x - h y) ^ 2 = _
    rw [h1]
    congr 1
    · have h2 : ∀ x : V,
          ∑ y ∈ G.neighborFinset x, (X x * X y / (p x * p y)) * (h x) ^ 2 =
            if x ∈ S then ((h x) ^ 2 / p x) * ∑ y ∈ G.neighborFinset x ∩ S, (p y)⁻¹ else 0 := by
        intro x
        by_cases hx : x ∈ S
        · simp only [hx, ↓reduceIte, Finset.mul_sum]
          have h3 : ∀ y ∈ G.neighborFinset x,
              (X x * X y / (p x * p y)) * (h x) ^ 2 =
                if y ∈ S then (h x) ^ 2 / p x * (p y)⁻¹ else 0 := by
            intro y _
            by_cases hy : y ∈ S
            · simp only [X, hx, hy, ↓reduceIte]
              ring
            · simp [X, hx, hy]
          rw [Finset.sum_congr rfl h3, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext y
          simp
        · simp [X, hx]
      simp_rw [h2]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x
      simp
    · refine Finset.sum_congr rfl fun x _ => ?_
      have hd_ne : (G.degree x : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hpos_deg x))
      have hinv :
          (G.degree x : ℝ) * w x * ((G.degree x : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset x, w y) =
            ∑ y ∈ G.neighborFinset x, w x * w y := by
        rw [← Finset.mul_sum]
        field_simp [hd_ne]
      rw [hinv]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hXwx : X x * (h x / p x) = w x := by
        by_cases hx : x ∈ S <;> simp [X, w, hx, hh_supp]
      have hXwy : X y * (h y / p y) = w y := by
        by_cases hy : y ∈ S <;> simp [X, w, hy, hh_supp]
      calc (X x * X y / (p x * p y)) * h x * h y
          = (X x * (h x / p x)) * (X y * (h y / p y)) := by ring
        _ = w x * w y := by rw [hXwx, hXwy]
  have hFh_ge : α * N ≤ sampleEnergy G p S h := by
    rw [hFh_eq]
    have hdiag :
        (1 - δ) * N ≤
          ∑ x ∈ S, ((h x) ^ 2 / p x) * ∑ y ∈ G.neighborFinset x ∩ S, (p y)⁻¹ := by
      dsimp only [N]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      have hpx_pos : 0 < p x := lt_of_lt_of_le hp₀ (hp_bounds x).1
      have hnn : 0 ≤ (h x) ^ 2 / p x := div_nonneg (sq_nonneg _) (le_of_lt hpx_pos)
      calc (1 - δ) * ((G.degree x : ℝ) * (h x) ^ 2 / p x)
          = ((h x) ^ 2 / p x) * ((1 - δ) * (G.degree x : ℝ)) := by ring
        _ ≤ ((h x) ^ 2 / p x) * ∑ y ∈ G.neighborFinset x ∩ S, (p y)⁻¹ :=
            mul_le_mul_of_nonneg_left (hdeg_lo x hx) hnn
    have hoff : s4DegInner G w (s4RwOp G w) ≤ (ν / p₀) * N := by
      calc s4DegInner G w (s4RwOp G w)
          ≤ ν * degreeNormSq G w := hgap
        _ ≤ ν * (N / p₀) := mul_le_mul_of_nonneg_left hw_norm_le hν
        _ = (ν / p₀) * N := by ring
    dsimp only [α]
    linarith
  -- Step 4: bound mixed term 2 |F(g, h)| ≤ (1/4) E(g) + (α/2) N.
  have hmixed : 2 * |sampleBilin G p S g h| ≤ (1 / 4 : ℝ) * totalEnergy G g + (α / 2) * N := by
    have hFgh_eq : sampleBilin G p S g h = s4DegInner G w (sampleResidual G p X g) := by
      rw [sampleBilin_eq_degInner_laplacian_add_residual G hpos_deg p S g h hh_supp]
      have horth := degInner_orth_laplacian_eq_zero G L hL_inv g w hg_mem hw_orth
      rw [horth, zero_add]
    rw [hFgh_eq]
    -- Cauchy-Schwarz in s4DegInner: ⟨w, R(g)⟩_d^2 ≤ ‖w‖_d^2 * ‖R(g)‖_d^2.
    have hCS_sq :
        (s4DegInner G w (sampleResidual G p X g)) ^ 2 ≤
          degreeNormSq G w * degreeNormSq G (sampleResidual G p X g) := by
      unfold s4DegInner degreeNormSq
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
        (fun x => Real.sqrt (G.degree x : ℝ) * w x)
        (fun x => Real.sqrt (G.degree x : ℝ) * sampleResidual G p X g x)
      have hL :
          ∑ x : V, (Real.sqrt (G.degree x : ℝ) * w x) *
              (Real.sqrt (G.degree x : ℝ) * sampleResidual G p X g x) =
            ∑ x : V, (G.degree x : ℝ) * w x * sampleResidual G p X g x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hd : 0 ≤ (G.degree x : ℝ) := Nat.cast_nonneg _
        calc (Real.sqrt (G.degree x : ℝ) * w x) *
              (Real.sqrt (G.degree x : ℝ) * sampleResidual G p X g x)
            = (Real.sqrt (G.degree x : ℝ) * Real.sqrt (G.degree x : ℝ)) *
                w x * sampleResidual G p X g x := by ring
          _ = (G.degree x : ℝ) * w x * sampleResidual G p X g x := by
                rw [Real.mul_self_sqrt hd]
      have hR1 :
          ∑ x : V, (Real.sqrt (G.degree x : ℝ) * w x) ^ 2 =
            ∑ x : V, (G.degree x : ℝ) * (w x) ^ 2 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have hR2 :
          ∑ x : V, (Real.sqrt (G.degree x : ℝ) * sampleResidual G p X g x) ^ 2 =
            ∑ x : V, (G.degree x : ℝ) * (sampleResidual G p X g x) ^ 2 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [hL, hR1, hR2] at h
      exact h
    have h4sq :
        (2 * |s4DegInner G w (sampleResidual G p X g)|) ^ 2 ≤
          ((1 / 4 : ℝ) * totalEnergy G g + (α / 2) * N) ^ 2 := by
      have h1 : degreeNormSq G w * degreeNormSq G (sampleResidual G p X g) ≤
          (N / p₀) * (C_R * D⁻¹ * totalEnergy G g) :=
        mul_le_mul hw_norm_le hRg
          (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
          (div_nonneg hN_nn (le_of_lt hp₀))
      have h2 : (N / p₀) * (C_R * D⁻¹ * totalEnergy G g) =
          (C_R / (p₀ * D)) * (totalEnergy G g * N) := by
        field_simp [ne_of_gt hp₀, ne_of_gt hD_pos]
      have h3 : C_R / (p₀ * D) ≤ α / 8 := by
        have h4eq : 4 * C_R / (p₀ * D) = 4 * (C_R / (p₀ * D)) := mul_div_assoc 4 C_R (p₀ * D)
        dsimp only [α]
        linarith
      have h4 : (s4DegInner G w (sampleResidual G p X g)) ^ 2 ≤
          (α / 8) * (totalEnergy G g * N) := by
        calc (s4DegInner G w (sampleResidual G p X g)) ^ 2
            ≤ (C_R / (p₀ * D)) * (totalEnergy G g * N) := by linarith
          _ ≤ (α / 8) * (totalEnergy G g * N) :=
              mul_le_mul_of_nonneg_right h3 (mul_nonneg hEg_nn hN_nn)
      have hsq_abs : (2 * |s4DegInner G w (sampleResidual G p X g)|) ^ 2 =
          4 * (s4DegInner G w (sampleResidual G p X g)) ^ 2 := by
        rw [mul_pow, sq_abs]
        ring
      rw [hsq_abs]
      have hsq_nn := sq_nonneg ((1 / 4 : ℝ) * totalEnergy G g - (α / 2) * N)
      have hexp :
          ((1 / 4 : ℝ) * totalEnergy G g + (α / 2) * N) ^ 2 =
            ((1 / 4 : ℝ) * totalEnergy G g - (α / 2) * N) ^ 2 +
            4 * ((α / 8) * (totalEnergy G g * N)) := by ring
      linarith only [h4, hsq_nn, hexp]
    have hrhs_nn : 0 ≤ (1 / 4 : ℝ) * totalEnergy G g + (α / 2) * N := by
      exact add_nonneg (mul_nonneg (by norm_num) hEg_nn)
        (mul_nonneg (div_nonneg (le_of_lt hα_pos) (by norm_num)) hN_nn)
    exact le_of_sq_le_sq h4sq hrhs_nn
  -- Step 5: conclude the coercive energy lower bound.
  have hcoercive :
      p₀ ^ 2 * ((1 / 4 : ℝ) * totalEnergy G g + (α / 2) * N) ≤ inducedEnergy G S f := by
    have hF_lo : (1 / 4 : ℝ) * totalEnergy G g + (α / 2) * N ≤
        sampleEnergy G p S (fun x => g x + h x) := by
      rw [hF_expand]
      have habs : - |sampleBilin G p S g h| ≤ sampleBilin G p S g h := neg_abs_le _
      linarith
    calc p₀ ^ 2 * ((1 / 4 : ℝ) * totalEnergy G g + (α / 2) * N)
        ≤ p₀ ^ 2 * sampleEnergy G p S (fun x => g x + h x) :=
          mul_le_mul_of_nonneg_left hF_lo (sq_nonneg p₀)
      _ ≤ inducedEnergy G S f := hE_ge_F
  refine ⟨hcoercive, ?_⟩
  -- Step 6: compare f with μ on H[S] to obtain (P).
  have hvar_bound :
      ∑ x ∈ S, ((G.neighborFinset x ∩ S).card : ℝ) * (f x - μ) ^ 2 ≤
        2 * (1 + δ) * (C_P * T ^ 2) * (totalEnergy G g + N) := by
    have hdegS_le : ∀ x ∈ S,
        ((G.neighborFinset x ∩ S).card : ℝ) ≤ (1 + δ) * (G.degree x : ℝ) := by
      intro x hx
      have h1 : ((G.neighborFinset x ∩ S).card : ℝ) ≤
          ∑ y ∈ G.neighborFinset x ∩ S, (p y)⁻¹ := by
        calc ((G.neighborFinset x ∩ S).card : ℝ)
            = ∑ _y ∈ G.neighborFinset x ∩ S, (1 : ℝ) := by simp
          _ ≤ ∑ y ∈ G.neighborFinset x ∩ S, (p y)⁻¹ := by
              refine Finset.sum_le_sum fun y _ => ?_
              have hpy_pos : 0 < p y := lt_of_lt_of_le hp₀ (hp_bounds y).1
              exact one_le_inv₀ hpy_pos |>.mpr (hp_bounds y).2
      exact h1.trans (hdeg_hi x hx)
    have hstep1 :
        ∑ x ∈ S, ((G.neighborFinset x ∩ S).card : ℝ) * (f x - μ) ^ 2 ≤
          2 * (1 + δ) * ∑ x ∈ S, (G.degree x : ℝ) * (g x - μ) ^ 2 +
          2 * (1 + δ) * ∑ x ∈ S, (G.degree x : ℝ) * (h x) ^ 2 := by
      calc ∑ x ∈ S, ((G.neighborFinset x ∩ S).card : ℝ) * (f x - μ) ^ 2
          ≤ ∑ x ∈ S, ((1 + δ) * (G.degree x : ℝ)) * (f x - μ) ^ 2 :=
            Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hdegS_le x hx) (sq_nonneg _)
        _ ≤ ∑ x ∈ S, ((1 + δ) * (G.degree x : ℝ)) * (2 * (g x - μ) ^ 2 + 2 * (h x) ^ 2) := by
            refine Finset.sum_le_sum fun x hx =>
              mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by linarith) (Nat.cast_nonneg _))
            rw [hf_eq x hx]
            have hrew : g x + h x - μ = (g x - μ) + h x := by ring
            rw [hrew]
            nlinarith [sq_nonneg ((g x - μ) - h x)]
        _ = 2 * (1 + δ) * ∑ x ∈ S, (G.degree x : ℝ) * (g x - μ) ^ 2 +
            2 * (1 + δ) * ∑ x ∈ S, (G.degree x : ℝ) * (h x) ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring
    have hg_le : ∑ x ∈ S, (G.degree x : ℝ) * (g x - μ) ^ 2 ≤ C_P * T ^ 2 * totalEnergy G g := by
      calc ∑ x ∈ S, (G.degree x : ℝ) * (g x - μ) ^ 2
          ≤ ∑ x : V, (G.degree x : ℝ) * (g x - μ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ =>
              mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
        _ ≤ C_P * T ^ 2 * totalEnergy G g := hP_H
    have hh_le : ∑ x ∈ S, (G.degree x : ℝ) * (h x) ^ 2 ≤ N := by
      refine Finset.sum_le_sum fun x _ => ?_
      have hpx_pos : 0 < p x := lt_of_lt_of_le hp₀ (hp_bounds x).1
      rw [le_div_iff₀ hpx_pos]
      calc (G.degree x : ℝ) * (h x) ^ 2 * p x
          ≤ (G.degree x : ℝ) * (h x) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (hp_bounds x).2
              (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        _ = (G.degree x : ℝ) * (h x) ^ 2 := mul_one _
    have hN_scale : N ≤ C_P * T ^ 2 * N := by
      calc N = 1 * N := (one_mul N).symm
        _ ≤ (C_P * T ^ 2) * N := mul_le_mul_of_nonneg_right hCPT_ge hN_nn
    have h2d_nn : 0 ≤ 2 * (1 + δ) := by linarith
    have h1 := mul_le_mul_of_nonneg_left hg_le h2d_nn
    have h2 := mul_le_mul_of_nonneg_left (hh_le.trans hN_scale) h2d_nn
    have hrhs_eq :
        2 * (1 + δ) * (C_P * T ^ 2 * totalEnergy G g) + 2 * (1 + δ) * (C_P * T ^ 2 * N) =
          2 * (1 + δ) * (C_P * T ^ 2) * (totalEnergy G g + N) := by ring
    linarith [hstep1, h1, h2, hrhs_eq]
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (by linarith)
  have hden_pos : 0 < p₀ ^ 2 * c₀ := mul_pos (sq_pos_of_pos hp₀) hc₀_pos
  have hc₀_le1 : c₀ ≤ 1 / 4 := min_le_left _ _
  have hc₀_le2 : c₀ ≤ α / 2 := min_le_right _ _
  have hsum_le_E : p₀ ^ 2 * c₀ * (totalEnergy G g + N) ≤ inducedEnergy G S f := by
    have h1 : c₀ * (totalEnergy G g + N) ≤ (1 / 4 : ℝ) * totalEnergy G g + (α / 2) * N := by
      have h1a := mul_le_mul_of_nonneg_right hc₀_le1 hEg_nn
      have h1b := mul_le_mul_of_nonneg_right hc₀_le2 hN_nn
      linarith only [h1a, h1b]
    calc p₀ ^ 2 * c₀ * (totalEnergy G g + N)
        = p₀ ^ 2 * (c₀ * (totalEnergy G g + N)) := by ring
      _ ≤ p₀ ^ 2 * ((1 / 4 : ℝ) * totalEnergy G g + (α / 2) * N) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg p₀)
      _ ≤ inducedEnergy G S f := hcoercive
  have hdiv : totalEnergy G g + N ≤ inducedEnergy G S f / (p₀ ^ 2 * c₀) := by
    rw [le_div_iff₀ hden_pos]
    have hcomm : (totalEnergy G g + N) * (p₀ ^ 2 * c₀) = p₀ ^ 2 * c₀ * (totalEnergy G g + N) := by
      ring
    linarith only [hcomm, hsum_le_E]
  have hfac_nn : 0 ≤ 2 * (1 + δ) * (C_P * T ^ 2) :=
    mul_nonneg (by linarith only [hδ]) (by linarith only [hCPT_ge])
  calc ∑ x ∈ S, ((G.neighborFinset x ∩ S).card : ℝ) * (f x - μ) ^ 2
      ≤ 2 * (1 + δ) * (C_P * T ^ 2) * (totalEnergy G g + N) := hvar_bound
    _ ≤ 2 * (1 + δ) * (C_P * T ^ 2) * (inducedEnergy G S f / (p₀ ^ 2 * c₀)) :=
        mul_le_mul_of_nonneg_left hdiv hfac_nn
    _ = (2 * (1 + δ) / (p₀ ^ 2 * c₀)) * (C_P * T ^ 2) * inducedEnergy G S f := by ring

/-! ## Section 2: Lemma 4.1 Coupled LLL Redraw Mean-Shift Arithmetic -/

/-- Redraw probability `q(δ, s) = max 0 (1 - δ * s / 40)` from Lemma 4.1 (p. 6). -/
noncomputable def redrawProb (δ s : ℝ) : ℝ :=
  max 0 (1 - δ * s / 40)

/-- **Lemma 4.1 Coupled LLL Redraw Mean-Shift Arithmetic (Sec 4, p. 6)**:
For `0 < δ ≤ 1`:
1. `q_y ∈ [0, 1]` for all `s_y ≥ 0`, with `q_y = 0` whenever `s_y ≥ 40 / δ` and `q_y = 1` at `s_y = 0`.
2. Lipschitz continuity: `|s_y - s_z| ≤ 2 → |q_y - q_z| ≤ δ / 20`.
3. For any nonempty unmarked row `A` with nonnegative values `v_y ≥ 0` and old relative error
   `|∑_{y ∈ A} (v_y - 1)| ≤ (δ / 4) |A|`, if redraw probabilities on `A` lie within `δ / 20`
   of a common `q₀ ∈ [0, 1]`, then the conditional mean shift satisfies
   `|∑_{y ∈ A} ((1 - q_y) v_y + q_y - 1)| ≤ (δ / 4 + (δ / 20) * (2 + δ / 4)) * |A| < (δ / 2) * |A|`. -/
theorem coupled_redraw_mean_shift
    {V : Type*} (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (∀ s : ℝ, 0 ≤ s → 0 ≤ redrawProb δ s ∧ redrawProb δ s ≤ 1) ∧
    (∀ s : ℝ, 40 / δ ≤ s → redrawProb δ s = 0) ∧
    (redrawProb δ 0 = 1) ∧
    (∀ s₁ s₂ : ℝ, |s₁ - s₂| ≤ 2 → |redrawProb δ s₁ - redrawProb δ s₂| ≤ δ / 20) ∧
    (∀ (A : Finset V), A.Nonempty → ∀ (v q : V → ℝ) (q₀ : ℝ),
      (∀ y ∈ A, 0 ≤ v y) →
      (0 ≤ q₀ ∧ q₀ ≤ 1) →
      (∀ y ∈ A, |q y - q₀| ≤ δ / 20) →
      |∑ y ∈ A, (v y - 1)| ≤ (δ / 4) * (A.card : ℝ) →
      |∑ y ∈ A, ((1 - q y) * v y + q y - 1)| ≤
        (δ / 4 + (δ / 20) * (2 + δ / 4)) * (A.card : ℝ) ∧
      (δ / 4 + (δ / 20) * (2 + δ / 4)) * (A.card : ℝ) < (δ / 2) * (A.card : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Bounds 0 ≤ q_y ≤ 1 for s ≥ 0.
    intro s hs
    unfold redrawProb
    constructor
    · exact le_max_left 0 _
    · exact max_le (by norm_num) (by nlinarith)
  · -- s ≥ 40 / δ → q_y = 0.
    intro s hs
    unfold redrawProb
    have hmul : 40 ≤ δ * s := by
      have h := mul_le_mul_of_nonneg_left hs (le_of_lt hδ0)
      have hcancel : δ * (40 / δ) = 40 := mul_div_cancel₀ 40 (ne_of_gt hδ0)
      linarith
    exact max_eq_left (by linarith)
  · -- s = 0 → q_y = 1.
    unfold redrawProb
    norm_num
  · -- |s₁ - s₂| ≤ 2 → |q₁ - q₂| ≤ δ / 20.
    intro s₁ s₂ hs
    unfold redrawProb
    have hmax_lip : ∀ a b : ℝ, |max (0 : ℝ) a - max 0 b| ≤ |a - b| := by
      intro a b
      rw [max_def, max_def]
      split_ifs <;> rw [abs_le] <;> constructor <;>
        linarith [le_abs_self (a - b), neg_le_abs (a - b)]
    have h1 := hmax_lip (1 - δ * s₁ / 40) (1 - δ * s₂ / 40)
    have h2 : |(1 - δ * s₁ / 40) - (1 - δ * s₂ / 40)| = (δ / 40) * |s₁ - s₂| := by
      have hrew : (1 - δ * s₁ / 40) - (1 - δ * s₂ / 40) = -(δ / 40) * (s₁ - s₂) := by ring
      rw [hrew, abs_mul, abs_neg, abs_of_pos (by linarith)]
    calc |max (0 : ℝ) (1 - δ * s₁ / 40) - max 0 (1 - δ * s₂ / 40)|
        ≤ |(1 - δ * s₁ / 40) - (1 - δ * s₂ / 40)| := h1
      _ = (δ / 40) * |s₁ - s₂| := h2
      _ ≤ (δ / 40) * 2 := mul_le_mul_of_nonneg_left hs (by linarith)
      _ = δ / 20 := by ring
  · -- Unmarked row conditional mean-shift bound.
    intro A hA v q q₀ hv hq₀ hq_diff hold
    have hcard_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    -- Bound ∑_{y ∈ A} |v y - 1| ≤ (2 + δ / 4) |A|.
    have hl1 : ∑ y ∈ A, |v y - 1| ≤ (2 + δ / 4) * (A.card : ℝ) := by
      have hpt : ∀ y ∈ A, |v y - 1| ≤ v y + 1 := by
        intro y hy
        rw [abs_le]
        constructor <;> linarith [hv y hy]
      calc ∑ y ∈ A, |v y - 1|
          ≤ ∑ y ∈ A, (v y + 1) := Finset.sum_le_sum hpt
        _ = (∑ y ∈ A, (v y - 1)) + 2 * (A.card : ℝ) := by
            have hrew : ∀ y : V, v y + 1 = (v y - 1) + 2 := fun y => by ring
            simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            ring
        _ ≤ |∑ y ∈ A, (v y - 1)| + 2 * (A.card : ℝ) := by linarith [le_abs_self (∑ y ∈ A, (v y - 1))]
        _ ≤ (δ / 4) * (A.card : ℝ) + 2 * (A.card : ℝ) := by linarith
        _ = (2 + δ / 4) * (A.card : ℝ) := by ring
    -- Split ∑ ((1 - q y) v y + q y - 1) around the common probability q₀.
    have hdecomp :
        ∑ y ∈ A, ((1 - q y) * v y + q y - 1) =
          (1 - q₀) * (∑ y ∈ A, (v y - 1)) + ∑ y ∈ A, (q₀ - q y) * (v y - 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    have hmain :
        |∑ y ∈ A, ((1 - q y) * v y + q y - 1)| ≤
          (δ / 4 + (δ / 20) * (2 + δ / 4)) * (A.card : ℝ) := by
      rw [hdecomp]
      have hterm1 : |(1 - q₀) * ∑ y ∈ A, (v y - 1)| ≤ (δ / 4) * (A.card : ℝ) := by
        rw [abs_mul, abs_of_nonneg (by linarith)]
        calc (1 - q₀) * |∑ y ∈ A, (v y - 1)|
            ≤ 1 * |∑ y ∈ A, (v y - 1)| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ = |∑ y ∈ A, (v y - 1)| := one_mul _
          _ ≤ (δ / 4) * (A.card : ℝ) := hold
      have hterm2 : |∑ y ∈ A, (q₀ - q y) * (v y - 1)| ≤
          (δ / 20) * (2 + δ / 4) * (A.card : ℝ) := by
        calc |∑ y ∈ A, (q₀ - q y) * (v y - 1)|
            ≤ ∑ y ∈ A, |(q₀ - q y) * (v y - 1)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ y ∈ A, (δ / 20) * |v y - 1| := by
              refine Finset.sum_le_sum fun y hy => ?_
              rw [abs_mul]
              have hqsym : |q₀ - q y| = |q y - q₀| := by
                rw [← abs_neg]
                congr 1
                ring
              rw [hqsym]
              exact mul_le_mul_of_nonneg_right (hq_diff y hy) (abs_nonneg _)
          _ = (δ / 20) * ∑ y ∈ A, |v y - 1| := by rw [← Finset.mul_sum]
          _ ≤ (δ / 20) * ((2 + δ / 4) * (A.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hl1 (by linarith)
          _ = (δ / 20) * (2 + δ / 4) * (A.card : ℝ) := by ring
      calc |(1 - q₀) * ∑ y ∈ A, (v y - 1) + ∑ y ∈ A, (q₀ - q y) * (v y - 1)|
          ≤ |(1 - q₀) * ∑ y ∈ A, (v y - 1)| + |∑ y ∈ A, (q₀ - q y) * (v y - 1)| := abs_add_le _ _
        _ ≤ (δ / 4) * (A.card : ℝ) + (δ / 20) * (2 + δ / 4) * (A.card : ℝ) := by linarith
        _ = (δ / 4 + (δ / 20) * (2 + δ / 4)) * (A.card : ℝ) := by ring
    refine ⟨hmain, ?_⟩
    have hcoeff : δ / 4 + (δ / 20) * (2 + δ / 4) < δ / 2 := by nlinarith
    exact mul_lt_mul_of_pos_right hcoeff hcard_pos

/-! ## Section 3: Proposition 2.1 `k = 2` Two-Bisection Parameter Contraction -/

/-- Exact numerical contraction `0.999 * 2^(1/40) > 1` from Proposition 2.1 (p. 9). -/
theorem prop21_contraction_const : (1 : ℝ) < (999 / 1000 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 40) := by
  have hpow : ((1000 / 999 : ℝ)) ^ (40 : ℕ) < 2 := by
    have h1 : ((1000 / 999 : ℝ)) ^ (5 : ℕ) < (101 / 100 : ℝ) := by norm_num
    have h2 : ((101 / 100 : ℝ)) ^ (8 : ℕ) < (2 : ℝ) := by norm_num
    have h3 : ((1000 / 999 : ℝ)) ^ (40 : ℕ) = (((1000 / 999 : ℝ)) ^ (5 : ℕ)) ^ (8 : ℕ) := by ring
    rw [h3]
    calc (((1000 / 999 : ℝ)) ^ (5 : ℕ)) ^ (8 : ℕ)
        < ((101 / 100 : ℝ)) ^ (8 : ℕ) := by
          gcongr
      _ < 2 := h2
  have hbase_nn : (0 : ℝ) ≤ (1000 / 999 : ℝ) := by norm_num
  have hpow_r : ((1000 / 999 : ℝ)) ^ (40 : ℝ) < (2 : ℝ) := by
    rw [show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hpow
  have hrpow :
      (((1000 / 999 : ℝ)) ^ (40 : ℝ)) ^ ((1 : ℝ) / 40) < (2 : ℝ) ^ ((1 : ℝ) / 40) :=
    Real.rpow_lt_rpow (by positivity) hpow_r (by norm_num)
  have hcancel : (((1000 / 999 : ℝ)) ^ (40 : ℝ)) ^ ((1 : ℝ) / 40) = 1000 / 999 := by
    rw [← Real.rpow_mul hbase_nn]
    norm_num
  rw [hcancel] at hrpow
  linarith

/-- Exact error contraction step in Proposition 2.1 (p. 9):
if `γ ≤ D^(-1/40)` and `err ≤ (0.999 * 2^(1/40) - 1) * D^(-1/40)`, then
`(γ + err) / 0.999 ≤ (D / 2)^(-1/40)`. -/
theorem prop21_bisection_error_contraction
    (D γ err : ℝ) (hD : 0 < D)
    (hγ : γ ≤ D ^ (-(1 / 40 : ℝ)))
    (herr : err ≤ ((999 / 1000 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 40) - 1) * D ^ (-(1 / 40 : ℝ))) :
    (γ + err) / (999 / 1000 : ℝ) ≤ (D / 2) ^ (-(1 / 40 : ℝ)) := by
  have hrhs : (D / 2) ^ (-(1 / 40 : ℝ)) = D ^ (-(1 / 40 : ℝ)) * (2 : ℝ) ^ ((1 : ℝ) / 40) := by
    rw [Real.div_rpow (le_of_lt hD) (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg]
  rw [hrhs, div_le_iff₀ (by norm_num : (0 : ℝ) < 999 / 1000)]
  linarith

/-- **Proposition 2.1 `k = 2` Two-Bisection Parameter Contraction (Sec 5, p. 9)**:
1. `0.999 * 2^(1/40) > 1`.
2. Two halvings `r ↦ (r + 1) / 2` reduce any block size `r ≤ 3` (`2^2 - 1`) to `≤ 1`
   (and any `1 ≤ r ≤ 3` to exactly `1`, i.e., singletons).
3. Across the two bisections starting at `D₀ = A / 4` and `1 ≤ r₀ ≤ 4`, the degree-to-block
   ratio satisfies `D_i / r_i ≥ A / 16` at every stage `i = 0, 1, 2`. -/
theorem prop21_two_bisections_params :
    (1 : ℝ) < (999 / 1000 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 40) ∧
    (∀ r : ℕ, r ≤ 3 → ((r + 1) / 2 + 1) / 2 ≤ 1) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ 3 → ((r + 1) / 2 + 1) / 2 = 1) ∧
    (∀ (A : ℝ) (r₀ r₁ r₂ : ℕ), 0 ≤ A →
      1 ≤ r₀ → r₀ ≤ 4 →
      1 ≤ r₁ → r₁ ≤ 2 →
      1 ≤ r₂ → r₂ ≤ 1 →
      A / 16 ≤ (A / 4) / (r₀ : ℝ) ∧
      A / 16 ≤ (A / 8) / (r₁ : ℝ) ∧
      A / 16 ≤ (A / 16) / (r₂ : ℝ)) := by
  refine ⟨prop21_contraction_const, ?_, ?_, ?_⟩
  · intro r hr
    omega
  · intro r hr1 hr3
    omega
  · intro A r₀ r₁ r₂ hA hr₀1 hr₀4 hr₁1 hr₁2 hr₂1 hr₂1'
    have hr0_pos : (0 : ℝ) < (r₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr1_pos : (0 : ℝ) < (r₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr2_pos : (0 : ℝ) < (r₂ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr0_le : (r₀ : ℝ) ≤ 4 := by exact_mod_cast hr₀4
    have hr1_le : (r₁ : ℝ) ≤ 2 := by exact_mod_cast hr₁2
    have hr2_le : (r₂ : ℝ) ≤ 1 := by exact_mod_cast hr₂1'
    refine ⟨?_, ?_, ?_⟩
    · rw [le_div_iff₀ hr0_pos]
      nlinarith
    · rw [le_div_iff₀ hr1_pos]
      nlinarith
    · rw [le_div_iff₀ hr2_pos]
      nlinarith

/-- Abstract bisection oracle encapsulating Lemma 5.4 + Lemma 5.3 for Proposition 2.1:
splits a spanning graph `H` into two edge-disjoint spanning subgraphs `H₁, H₂ ≤ H`
halving the reference degree `D ↦ D / 2` and block size `r ↦ (r + 1) / 2` while preserving
`(P)` and `(B)`. -/
structure BisectionOracle (V : Type*)
    (P_cond : SimpleGraph V → Prop)
    (B_cond : SimpleGraph V → ℝ → ℝ → Prop)
    (BlockBound : SimpleGraph V → ℕ → Prop)
    (D_min : ℝ) : Prop where
  bisect :
    ∀ (H : SimpleGraph V) (D γ : ℝ) (r : ℕ),
      D_min ≤ D →
      γ ≤ D ^ (-(1 / 40 : ℝ)) →
      P_cond H →
      B_cond H D γ →
      BlockBound H r →
      ∃ H₁ H₂ : SimpleGraph V,
        H₁ ≤ H ∧ H₂ ≤ H ∧ Disjoint H₁ H₂ ∧
        P_cond H₁ ∧ B_cond H₁ (D / 2) ((D / 2) ^ (-(1 / 40 : ℝ))) ∧ BlockBound H₁ ((r + 1) / 2) ∧
        P_cond H₂ ∧ B_cond H₂ (D / 2) ((D / 2) ^ (-(1 / 40 : ℝ))) ∧ BlockBound H₂ ((r + 1) / 2)

/-- **Proposition 2.1 `k = 2` Two-Bisection Induction (Sec 5, p. 9)**:
Iterating `BisectionOracle` twice (`a = 2`) starting from `H₀` with `D₀ = A / 4`,
`γ₀ ≤ (A / 4)^(-1/40)`, and `BlockBound H₀ r` (`1 ≤ r ≤ 3`) yields two edge-disjoint
spanning subgraphs `G₁, G₂ ≤ H₀` on the exact same vertex set `V`, both satisfying `(P)`,
`(B)` at degree `A / 16` with error `(A / 16)^(-1/40)`, and singleton blocks (`r = 1`). -/
theorem prop21_two_bisections_oracle
    {V : Type*}
    {P_cond : SimpleGraph V → Prop}
    {B_cond : SimpleGraph V → ℝ → ℝ → Prop}
    {BlockBound : SimpleGraph V → ℕ → Prop}
    {D_min : ℝ}
    (oracle : BisectionOracle V P_cond B_cond BlockBound D_min)
    (H₀ : SimpleGraph V) (A γ₀ : ℝ) (r : ℕ)
    (hA_min : D_min ≤ A / 8)
    (hA_nn : 0 ≤ A)
    (hγ₀ : γ₀ ≤ (A / 4) ^ (-(1 / 40 : ℝ)))
    (hr1 : 1 ≤ r) (hr3 : r ≤ 3)
    (hP₀ : P_cond H₀) (hB₀ : B_cond H₀ (A / 4) γ₀) (hBlk₀ : BlockBound H₀ r) :
    ∃ G₁ G₂ : SimpleGraph V,
      G₁ ≤ H₀ ∧ G₂ ≤ H₀ ∧ Disjoint G₁ G₂ ∧
      P_cond G₁ ∧ B_cond G₁ (A / 16) ((A / 16) ^ (-(1 / 40 : ℝ))) ∧ BlockBound G₁ 1 ∧
      P_cond G₂ ∧ B_cond G₂ (A / 16) ((A / 16) ^ (-(1 / 40 : ℝ))) ∧ BlockBound G₂ 1 := by
  have hD₀_min : D_min ≤ A / 4 := by linarith
  -- First bisection: H₀ → M₁, M₂ at degree A / 8.
  obtain ⟨M₁, _M₂, hM₁_le, _hM₂_le, _hdisjM,
    hPM₁, hBM₁, hBlkM₁, _hPM₂, _hBM₂, _hBlkM₂⟩ :=
    oracle.bisect H₀ (A / 4) γ₀ r hD₀_min hγ₀ hP₀ hB₀ hBlk₀
  have hD₁ : (A / 4) / 2 = A / 8 := by ring
  rw [hD₁] at hBM₁
  -- Second bisection: M₁ → G₁, G₂ at degree A / 16 with singleton blocks.
  obtain ⟨G₁, G₂, hG₁_le, hG₂_le, hdisjG,
    hPG₁, hBG₁, hBlkG₁, hPG₂, hBG₂, hBlkG₂⟩ :=
    oracle.bisect M₁ (A / 8) ((A / 8) ^ (-(1 / 40 : ℝ))) ((r + 1) / 2)
      hA_min le_rfl hPM₁ hBM₁ hBlkM₁
  have hD₂ : (A / 8) / 2 = A / 16 := by ring
  have hr_singleton : ((r + 1) / 2 + 1) / 2 = 1 := by omega
  rw [hD₂] at hBG₁ hBG₂
  rw [hr_singleton] at hBlkG₁ hBlkG₂
  exact ⟨G₁, G₂, hG₁_le.trans hM₁_le, hG₂_le.trans hM₁_le, hdisjG,
    hPG₁, hBG₁, hBlkG₁, hPG₂, hBG₂, hBlkG₂⟩

/-! ## Section 4: Section 9 `q`-Cancellation Transfer of Condition (B) -/

/-- Signed size `j(S) = ∑_{x ∈ S} ε(x)` for a bipartition sign `ε`. -/
def signedCard {V : Type*} (ε : V → ℝ) (S : Finset V) : ℝ :=
  ∑ x ∈ S, ε x

/-- Integer signed size `j_ℤ(S) = ∑_{x ∈ S} ε(x)` for an integer bipartition sign `ε : V → ℤ`. -/
def signedCardInt {V : Type*} (ε : V → ℤ) (S : Finset V) : ℤ :=
  ∑ x ∈ S, ε x

/-- Bipartite degree-sign conservation: in any bipartite graph `K` (`K.Adj x y → ε x + ε y = 0`),
`∑_x ε(x) * deg_K(x) = 0`. -/
theorem sec9_bipartite_deg_sign_sum_eq_zero
    {V : Type*} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj] (ε : V → ℤ)
    (hbip : ∀ x y : V, K.Adj x y → ε x + ε y = 0) :
    ∑ x : V, ε x * (K.degree x : ℤ) = 0 := by
  have h1 : ∀ x : V, ε x * (K.degree x : ℤ) = ∑ _y ∈ K.neighborFinset x, ε x := by
    intro x
    rw [Finset.sum_const, nsmul_eq_mul, K.card_neighborFinset_eq_degree x, mul_comm]
  have h2 : ∀ a : V → V → ℤ,
      ∑ x : V, ∑ y ∈ K.neighborFinset x, a x y =
        ∑ x : V, ∑ y ∈ K.neighborFinset x, a y x := by
    intro a
    have hconv : ∀ b : V → V → ℤ,
        ∑ x : V, ∑ y ∈ K.neighborFinset x, b x y =
          ∑ x : V, ∑ y : V, if K.Adj x y then b x y else 0 := by
      intro b
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y
      simp [SimpleGraph.mem_neighborFinset]
    rw [hconv, hconv, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hadj : K.Adj y x
    · have hadj' : K.Adj x y := (K.adj_comm y x).mp hadj
      simp [hadj, hadj']
    · have hadj' : ¬ K.Adj x y := fun h => hadj ((K.adj_comm x y).mp h)
      simp [hadj, hadj']
  have hdouble :
      2 * ∑ x : V, ε x * (K.degree x : ℤ) = 0 := by
    calc 2 * ∑ x : V, ε x * (K.degree x : ℤ)
        = (∑ x : V, ∑ _y ∈ K.neighborFinset x, ε x) +
          (∑ x : V, ∑ _y ∈ K.neighborFinset x, ε x) := by
            simp_rw [h1]
            ring
      _ = (∑ x : V, ∑ _y ∈ K.neighborFinset x, ε x) +
          (∑ x : V, ∑ y ∈ K.neighborFinset x, ε y) := by
            congr 1
            exact h2 (fun x _ => ε x)
      _ = ∑ x : V, ∑ y ∈ K.neighborFinset x, (ε x + ε y) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => (Finset.sum_add_distrib).symm
      _ = ∑ x : V, ∑ _y ∈ K.neighborFinset x, (0 : ℤ) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y hy => ?_
            exact hbip x y ((K.mem_neighborFinset x y).mp hy)
      _ = 0 := by simp
  omega

/-- **Section 9 Balancing Identity (p. 17)**:
1. Pure algebra: `2 * j(B) + j(P₀) = 0 → j(P₀) = 0 → j(B) = 0`.
2. Graph-theoretic derivation: if a bipartite switch-and-path subgraph `K` has degree `1` on `P₀`,
   degree `2` on `B` (`Disjoint B P₀`), and degree `0` elsewhere, then `2 * j(B) + j(P₀) = 0`,
   so `j(P₀) = 0 → j(B) = 0`. -/
theorem sec9_balancing_identity
    {V : Type*} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj] (ε : V → ℤ)
    (hbip : ∀ x y : V, K.Adj x y → ε x + ε y = 0)
    (B P₀ : Finset V) (hdisj : Disjoint B P₀)
    (hdegB : ∀ x ∈ B, K.degree x = 2)
    (hdegP : ∀ x ∈ P₀, K.degree x = 1)
    (hdeg0 : ∀ x : V, x ∉ B → x ∉ P₀ → K.degree x = 0) :
    2 * signedCardInt ε B + signedCardInt ε P₀ = 0 ∧
    (signedCardInt ε P₀ = 0 → signedCardInt ε B = 0) := by
  have hsum0 := sec9_bipartite_deg_sign_sum_eq_zero K ε hbip
  have hsplit :
      ∑ x : V, ε x * (K.degree x : ℤ) = 2 * signedCardInt ε B + signedCardInt ε P₀ := by
    have hsub : ∑ x : V, ε x * (K.degree x : ℤ) =
        ∑ x ∈ B ∪ P₀, ε x * (K.degree x : ℤ) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      have hxB : x ∉ B := fun h => hx (Finset.mem_union_left P₀ h)
      have hxP : x ∉ P₀ := fun h => hx (Finset.mem_union_right B h)
      simp [hdeg0 x hxB hxP]
    rw [hsub, Finset.sum_union hdisj]
    have hB : ∑ x ∈ B, ε x * (K.degree x : ℤ) = 2 * signedCardInt ε B := by
      unfold signedCardInt
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hdegB x hx]
      ring
    have hP : ∑ x ∈ P₀, ε x * (K.degree x : ℤ) = signedCardInt ε P₀ := by
      unfold signedCardInt
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hdegP x hx]
      ring
    rw [hB, hP]
  have heq : 2 * signedCardInt ε B + signedCardInt ε P₀ = 0 := by linarith
  exact ⟨heq, fun hP0 => by omega⟩

/-- Directed positive cut count `a` of `S` inside an induced subgraph `H[U]` (edges from
`S ∩ U` with `ε = 1` to `U \ S`). -/
def inducedCutPos {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (ε : V → ℝ) [DecidablePred (fun x => ε x = 1)]
    (U S : Finset V) : ℕ :=
  ((U ×ˢ U).filter (fun p => H.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S ∧ ε p.1 = 1)).card

/-- Directed negative cut count `b` of `S` inside an induced subgraph `H[U]` (edges from
`S ∩ U` with `ε = -1` to `U \ S`). -/
def inducedCutNeg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (ε : V → ℝ) [DecidablePred (fun x => ε x = -1)]
    (U S : Finset V) : ℕ :=
  ((U ×ˢ U).filter (fun p => H.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S ∧ ε p.1 = -1)).card

private lemma inducedCut_add_eq_inducedEnergy
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (ε : V → ℝ)
    [DecidablePred (fun x => ε x = 1)] [DecidablePred (fun x => ε x = -1)]
    (hε : ∀ x : V, ε x = 1 ∨ ε x = -1)
    (U S : Finset V) :
    (inducedCutPos H ε U S : ℝ) + (inducedCutNeg H ε U S : ℝ) =
      inducedEnergy H U (fun x => if x ∈ S then (1 : ℝ) else 0) := by
  let cutAll := (U ×ˢ U).filter (fun p => H.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S)
  let cutPos := (U ×ˢ U).filter (fun p => H.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S ∧ ε p.1 = 1)
  let cutNeg := (U ×ˢ U).filter (fun p => H.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S ∧ ε p.1 = -1)
  have hdisj : Disjoint cutPos cutNeg := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 : ε p.1 = 1 := (Finset.mem_filter.mp hp1).2.2.2.2
    have h2 : ε p.1 = -1 := (Finset.mem_filter.mp hp2).2.2.2.2
    linarith
  have hunion : cutPos ∪ cutNeg = cutAll := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, cutPos, cutNeg, cutAll]
    constructor
    · rintro (⟨h1, h2, h3, h4, _⟩ | ⟨h1, h2, h3, h4, _⟩) <;> exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      rcases hε p.1 with hp1 | hp1
      · exact Or.inl ⟨h1, h2, h3, h4, hp1⟩
      · exact Or.inr ⟨h1, h2, h3, h4, hp1⟩
  have hcard_sum : (inducedCutPos H ε U S : ℝ) + (inducedCutNeg H ε U S : ℝ) = (cutAll.card : ℝ) := by
    unfold inducedCutPos inducedCutNeg
    have hnat : cutPos.card + cutNeg.card = cutAll.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    rw [← Nat.cast_add]
    exact congrArg (Nat.cast : ℕ → ℝ) hnat
  rw [hcard_sum]
  -- Evaluate inducedEnergy H U 1_S as (1/2) * (cutAll.card + cutAll.card) = cutAll.card.
  unfold inducedEnergy
  let f : V → ℝ := fun x => if x ∈ S then 1 else 0
  have hconv :
      ∑ x ∈ U, ∑ y ∈ H.neighborFinset x ∩ U, (f x - f y) ^ 2 =
        ∑ p ∈ U ×ˢ U,
          (if H.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S then (1 : ℝ) else 0) +
        ∑ p ∈ U ×ˢ U,
          (if H.Adj p.1 p.2 ∧ p.1 ∉ S ∧ p.2 ∈ S then (1 : ℝ) else 0) := by
    have h1 : ∀ x ∈ U,
        ∑ y ∈ H.neighborFinset x ∩ U, (f x - f y) ^ 2 =
          ∑ y ∈ U, if H.Adj x y then (f x - f y) ^ 2 else 0 := by
      intro x _
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y
      simp [SimpleGraph.mem_neighborFinset, and_comm]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_product', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hadj : H.Adj p.1 p.2
    · by_cases h1S : p.1 ∈ S <;> by_cases h2S : p.2 ∈ S <;> simp [f, hadj, h1S, h2S]
    · simp [hadj]
  have hsym :
      ∑ p ∈ U ×ˢ U, (if H.Adj p.1 p.2 ∧ p.1 ∉ S ∧ p.2 ∈ S then (1 : ℝ) else 0) =
        ∑ p ∈ U ×ˢ U, (if H.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S then (1 : ℝ) else 0) := by
    rw [Finset.sum_product, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hadj : H.Adj y x
    · have hadj' : H.Adj x y := (H.adj_comm y x).mp hadj
      simp [hadj, hadj', and_comm]
    · have hadj' : ¬ H.Adj x y := fun h => hadj ((H.adj_comm x y).mp h)
      simp [hadj, hadj']
  have hcut_sum :
      ∑ p ∈ U ×ˢ U, (if H.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S then (1 : ℝ) else 0) =
        (cutAll.card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  change (cutAll.card : ℝ) = (1 / 2 : ℝ) * ∑ x ∈ U, ∑ y ∈ H.neighborFinset x ∩ U, (f x - f y) ^ 2
  rw [hconv, hsym, hcut_sum]
  ring

/-- **Section 9 `q`-Cancellation and Cut-Transfer of Condition `(B)` (Sec 9, p. 17)**:
Suppose `U, B ⊆ V` are disjoint, `W = univ \ (U ∪ B)`, `S ⊆ W` is extended to `S*` (`S* ∩ W = S`),
and `f = 1_{S*} = g + h`. Under:
- Condition `(B)` on `H[U]` at degree `q * d` with error `γ_U ≤ 1`,
- Maximum induced degree `Δ(H[U]) ≤ 2 * q * d`,
- `(9.1)` energy localization `E_{H[U]}(g) ≤ 2 * q^2 * E(f)`,
- `(5.1)` & `(5.2)` bounds `∑_{x ∈ U ∪ B} E_x(f) ≤ C_E * (q + δ) * E(f)`,
  `d * ∑_{x ∈ U} h_x^2 ≤ C_1 * (q + δ) * E(f)`, and `d * |B ∩ S*| ≤ C_B * (q + δ) * E(f)`,
- Condition `(B)` on `H` at degree `d` with error `γ_H`,

we obtain BOTH:
1. The exact `q`-cancellation bound:
   `q * d * |j(U ∩ S*)| ≤ (8 + 16 * C_1) * q * (q + δ) * E(f)` and hence
   `d * |j(U ∩ S*)| ≤ (8 + 16 * C_1) * (q + δ) * E(f)`;
2. The cut-transfer inequality for Condition `(B)` on `H[W]`:
   `|a_W - b_W - d * j(S)| ≤ (γ_H + (C_E + 8 + 16 * C_1 + C_B) * (q + δ)) * E(f)`
   with `a_W + b_W ≥ (1 - C_E * (q + δ)) * E(f)`. -/
theorem sec9_q_cancellation_transfer
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (ε : V → ℝ)
    [DecidablePred (fun x => ε x = 1)] [DecidablePred (fun x => ε x = -1)]
    (hε : ∀ x : V, ε x = 1 ∨ ε x = -1)
    (U B S S_star : Finset V)
    (hUB_disj : Disjoint U B)
    (hagree : S_star \ (U ∪ B) = S)
    (g h : V → ℝ)
    (hdecomp : ∀ x : V, (if x ∈ S_star then (1 : ℝ) else 0) = g x + h x)
    (q δ d γ_U γ_H C_E C_1 C_B : ℝ)
    (hq : 0 < q) (hδ : 0 ≤ δ) (hd : 0 < d) (hγ_U : γ_U ≤ 1)
    -- Condition (B) inside H[U] at degree q * d with error γ_U:
    (hB_U :
      |(inducedCutPos H ε U S_star : ℝ) - (inducedCutNeg H ε U S_star : ℝ) -
        (q * d) * signedCard ε (U ∩ S_star)| ≤
      γ_U * ((inducedCutPos H ε U S_star : ℝ) + (inducedCutNeg H ε U S_star : ℝ)))
    -- Δ(H[U]) ≤ 2 q d:
    (hDelta_U : ∀ x ∈ U, ((H.neighborFinset x ∩ U).card : ℝ) ≤ 2 * q * d)
    -- (9.1), (5.1), (5.2) hypotheses:
    (hE_U_g : inducedEnergy H U g ≤
      2 * q ^ 2 * totalEnergy H (fun x => if x ∈ S_star then (1 : ℝ) else 0))
    (hh_U : d * ∑ x ∈ U, (h x) ^ 2 ≤
      C_1 * (q + δ) * totalEnergy H (fun x => if x ∈ S_star then (1 : ℝ) else 0))
    (hEx_UB : ∑ x ∈ U ∪ B, localEnergy H (fun x => if x ∈ S_star then (1 : ℝ) else 0) x ≤
      C_E * (q + δ) * totalEnergy H (fun x => if x ∈ S_star then (1 : ℝ) else 0))
    (hB_small : d * ((B ∩ S_star).card : ℝ) ≤
      C_B * (q + δ) * totalEnergy H (fun x => if x ∈ S_star then (1 : ℝ) else 0))
    -- Condition (B) on the ambient graph H at degree d with error γ_H:
    (hB_H :
      |(inducedCutPos H ε Finset.univ S_star : ℝ) - (inducedCutNeg H ε Finset.univ S_star : ℝ) -
        d * signedCard ε S_star| ≤
      γ_H * ((inducedCutPos H ε Finset.univ S_star : ℝ) +
        (inducedCutNeg H ε Finset.univ S_star : ℝ))) :
    let f : V → ℝ := fun x => if x ∈ S_star then 1 else 0
    let W := Finset.univ \ (U ∪ B)
    q * d * |signedCard ε (U ∩ S_star)| ≤ (8 + 16 * C_1) * q * (q + δ) * totalEnergy H f ∧
    d * |signedCard ε (U ∩ S_star)| ≤ (8 + 16 * C_1) * (q + δ) * totalEnergy H f ∧
    |(inducedCutPos H ε W S : ℝ) - (inducedCutNeg H ε W S : ℝ) - d * signedCard ε S| ≤
      (γ_H + (C_E + 8 + 16 * C_1 + C_B) * (q + δ)) * totalEnergy H f ∧
    (1 - C_E * (q + δ)) * totalEnergy H f ≤
      (inducedCutPos H ε W S : ℝ) + (inducedCutNeg H ε W S : ℝ) := by
  intro f W
  have hEf_nn : 0 ≤ totalEnergy H f := by
    unfold totalEnergy localEnergy
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  -- Step 1: q d |j(U ∩ S*)| ≤ 2 E_{H[U]}(f).
  have hqd_le_2E : q * d * |signedCard ε (U ∩ S_star)| ≤ 2 * inducedEnergy H U f := by
    have hsum_U := inducedCut_add_eq_inducedEnergy H ε hε U S_star
    have ha_nn : (0 : ℝ) ≤ (inducedCutPos H ε U S_star : ℝ) := Nat.cast_nonneg _
    have hb_nn : (0 : ℝ) ≤ (inducedCutNeg H ε U S_star : ℝ) := Nat.cast_nonneg _
    have hab_le :
        |(inducedCutPos H ε U S_star : ℝ) - (inducedCutNeg H ε U S_star : ℝ)| ≤
          (inducedCutPos H ε U S_star : ℝ) + (inducedCutNeg H ε U S_star : ℝ) := by
      rw [abs_le]
      constructor <;> linarith
    have htri :
        |(q * d) * signedCard ε (U ∩ S_star)| ≤
          |(inducedCutPos H ε U S_star : ℝ) - (inducedCutNeg H ε U S_star : ℝ)| +
          |(inducedCutPos H ε U S_star : ℝ) - (inducedCutNeg H ε U S_star : ℝ) -
            (q * d) * signedCard ε (U ∩ S_star)| := by
      have hsub := abs_sub
        ((inducedCutPos H ε U S_star : ℝ) - (inducedCutNeg H ε U S_star : ℝ))
        ((inducedCutPos H ε U S_star : ℝ) - (inducedCutNeg H ε U S_star : ℝ) -
          (q * d) * signedCard ε (U ∩ S_star))
      have hcancel :
          ((inducedCutPos H ε U S_star : ℝ) - (inducedCutNeg H ε U S_star : ℝ)) -
            ((inducedCutPos H ε U S_star : ℝ) - (inducedCutNeg H ε U S_star : ℝ) -
              (q * d) * signedCard ε (U ∩ S_star)) =
            (q * d) * signedCard ε (U ∩ S_star) := by ring
      rw [hcancel] at hsub
      exact hsub
    have habs_qd : |(q * d) * signedCard ε (U ∩ S_star)| =
        q * d * |signedCard ε (U ∩ S_star)| := by
      rw [abs_mul, abs_of_pos (mul_pos hq hd)]
    rw [habs_qd] at htri
    have hγ_le := mul_le_mul_of_nonneg_right hγ_U (add_nonneg ha_nn hb_nn)
    linarith only [htri, hab_le, hB_U, hγ_le, hsum_U]
  -- Step 2: 2 E_{H[U]}(f) ≤ 4 E_{H[U]}(g) + 8 (2 q d) ∑_{x ∈ U} h_x^2.
  have h2E_le :
      2 * inducedEnergy H U f ≤ 4 * inducedEnergy H U g + 16 * q * (d * ∑ x ∈ U, (h x) ^ 2) := by
    unfold inducedEnergy
    have hpt :
        ∑ x ∈ U, ∑ y ∈ H.neighborFinset x ∩ U, (f x - f y) ^ 2 ≤
          2 * ∑ x ∈ U, ∑ y ∈ H.neighborFinset x ∩ U, (g x - g y) ^ 2 +
          4 * ∑ x ∈ U, ∑ y ∈ H.neighborFinset x ∩ U, (h x) ^ 2 +
          4 * ∑ x ∈ U, ∑ y ∈ H.neighborFinset x ∩ U, (h y) ^ 2 := by
      have h1 :
          ∑ x ∈ U, ∑ y ∈ H.neighborFinset x ∩ U, (f x - f y) ^ 2 ≤
            ∑ x ∈ U, ∑ y ∈ H.neighborFinset x ∩ U,
              (2 * (g x - g y) ^ 2 + 4 * (h x) ^ 2 + 4 * (h y) ^ 2) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        have hfg : f x - f y = (g x - g y) + (h x - h y) := by
          dsimp only [f]
          linarith [hdecomp x, hdecomp y]
        rw [hfg]
        nlinarith [sq_nonneg ((g x - g y) - (h x - h y)), sq_nonneg (h x + h y)]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
      exact h1
    have hswapU :
        ∑ x ∈ U, ∑ y ∈ H.neighborFinset x ∩ U, (h y) ^ 2 =
          ∑ x ∈ U, ∑ y ∈ H.neighborFinset x ∩ U, (h x) ^ 2 := by
      have hconv : ∀ a : V → V → ℝ,
          ∑ x ∈ U, ∑ y ∈ H.neighborFinset x ∩ U, a x y =
            ∑ x ∈ U, ∑ y ∈ U, if H.Adj x y then a x y else 0 := by
        intro a
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext y
        simp [SimpleGraph.mem_neighborFinset, and_comm]
      rw [hconv, hconv, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hadj : H.Adj y x
      · have hadj' : H.Adj x y := (H.adj_comm y x).mp hadj
        simp [hadj, hadj']
      · have hadj' : ¬ H.Adj x y := fun h => hadj ((H.adj_comm x y).mp h)
        simp [hadj, hadj']
    have hdiagU :
        ∑ x ∈ U, ∑ _y ∈ H.neighborFinset x ∩ U, (h x) ^ 2 ≤
          2 * q * (d * ∑ x ∈ U, (h x) ^ 2) := by
      calc ∑ x ∈ U, ∑ _y ∈ H.neighborFinset x ∩ U, (h x) ^ 2
          = ∑ x ∈ U, ((H.neighborFinset x ∩ U).card : ℝ) * (h x) ^ 2 := by
            refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ U, (2 * q * d) * (h x) ^ 2 :=
            Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hDelta_U x hx) (sq_nonneg _)
        _ = 2 * q * (d * ∑ x ∈ U, (h x) ^ 2) := by
            rw [← Finset.mul_sum]
            ring
    linarith
  -- Step 3: combine to get the q-cancellation bounds.
  have hq_bound :
      q * d * |signedCard ε (U ∩ S_star)| ≤ (8 + 16 * C_1) * q * (q + δ) * totalEnergy H f := by
    have hq2 : q ^ 2 * totalEnergy H f ≤ q * (q + δ) * totalEnergy H f := by
      have h1 : q ^ 2 ≤ q * (q + δ) := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 hEf_nn
    have h16 : 16 * q * (d * ∑ x ∈ U, (h x) ^ 2) ≤
        16 * q * (C_1 * (q + δ) * totalEnergy H f) :=
      mul_le_mul_of_nonneg_left hh_U (by linarith only [hq])
    have hrhs_eq :
        8 * (q * (q + δ) * totalEnergy H f) + 16 * q * (C_1 * (q + δ) * totalEnergy H f) =
          (8 + 16 * C_1) * q * (q + δ) * totalEnergy H f := by ring
    linarith only [hqd_le_2E, h2E_le, hE_U_g, hq2, h16, hrhs_eq]
  have hq_cancel :
      d * |signedCard ε (U ∩ S_star)| ≤ (8 + 16 * C_1) * (q + δ) * totalEnergy H f := by
    have hrew1 : q * d * |signedCard ε (U ∩ S_star)| = q * (d * |signedCard ε (U ∩ S_star)|) := by
      ring
    have hrew2 : (8 + 16 * C_1) * q * (q + δ) * totalEnergy H f =
        q * ((8 + 16 * C_1) * (q + δ) * totalEnergy H f) := by ring
    rw [hrew1, hrew2] at hq_bound
    exact le_of_mul_le_mul_left hq_bound hq
  -- Step 4: bound d * |j(S*) - j(S)|.
  have hj_diff :
      d * |signedCard ε S_star - signedCard ε S| ≤
        (8 + 16 * C_1 + C_B) * (q + δ) * totalEnergy H f := by
    have hsplit_S : signedCard ε S_star - signedCard ε S =
        signedCard ε (U ∩ S_star) + signedCard ε (B ∩ S_star) := by
      unfold signedCard
      have h1 : ∑ x ∈ S_star, ε x =
          (∑ x ∈ S_star \ (U ∪ B), ε x) + ∑ x ∈ S_star ∩ (U ∪ B), ε x := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S_star (U ∪ B)),
          Finset.sdiff_union_inter]
      have h2 : S_star ∩ (U ∪ B) = (U ∩ S_star) ∪ (B ∩ S_star) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        tauto
      have h3 : Disjoint (U ∩ S_star) (B ∩ S_star) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact Finset.disjoint_left.mp hUB_disj (Finset.mem_inter.mp hx1).1
          (Finset.mem_inter.mp hx2).1
      rw [h1, hagree, h2, Finset.sum_union h3]
      ring
    have hjB_le : |signedCard ε (B ∩ S_star)| ≤ ((B ∩ S_star).card : ℝ) := by
      unfold signedCard
      calc |∑ x ∈ B ∩ S_star, ε x|
          ≤ ∑ x ∈ B ∩ S_star, |ε x| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ _x ∈ B ∩ S_star, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rcases hε x with hx | hx <;> rw [hx] <;> norm_num
        _ = ((B ∩ S_star).card : ℝ) := by simp
    rw [hsplit_S]
    have htri : |signedCard ε (U ∩ S_star) + signedCard ε (B ∩ S_star)| ≤
        |signedCard ε (U ∩ S_star)| + ((B ∩ S_star).card : ℝ) :=
      (abs_add_le _ _).trans (by linarith)
    have hmul := mul_le_mul_of_nonneg_left htri (le_of_lt hd)
    have hrhs_eq :
        (8 + 16 * C_1) * (q + δ) * totalEnergy H f + C_B * (q + δ) * totalEnergy H f =
          (8 + 16 * C_1 + C_B) * (q + δ) * totalEnergy H f := by ring
    linarith only [hmul, hq_cancel, hB_small, hrhs_eq]
  -- Step 5: compare directed cut counts on H and H[W].
  have hcut_total_H :
      (inducedCutPos H ε Finset.univ S_star : ℝ) + (inducedCutNeg H ε Finset.univ S_star : ℝ) =
        totalEnergy H f := by
    rw [inducedCut_add_eq_inducedEnergy H ε hε Finset.univ S_star]
    unfold inducedEnergy totalEnergy localEnergy
    dsimp only [f]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    simp
  have hW_sub_pos :
      inducedCutPos H ε W S ≤ inducedCutPos H ε Finset.univ S_star := by
    unfold inducedCutPos
    refine Finset.card_le_card fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
    rcases hp with ⟨⟨hp1W, hp2W⟩, hadj, hp1S, hp2nS, hε1⟩
    have hp1Sstar : p.1 ∈ S_star := by
      rw [← hagree] at hp1S
      exact (Finset.mem_sdiff.mp hp1S).1
    have hp2nSstar : p.2 ∉ S_star := by
      intro hp2Sstar
      apply hp2nS
      rw [← hagree]
      exact Finset.mem_sdiff.mpr ⟨hp2Sstar, (Finset.mem_sdiff.mp hp2W).2⟩
    exact ⟨hadj, hp1Sstar, hp2nSstar, hε1⟩
  have hW_sub_neg :
      inducedCutNeg H ε W S ≤ inducedCutNeg H ε Finset.univ S_star := by
    unfold inducedCutNeg
    refine Finset.card_le_card fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
    rcases hp with ⟨⟨hp1W, hp2W⟩, hadj, hp1S, hp2nS, hε1⟩
    have hp1Sstar : p.1 ∈ S_star := by
      rw [← hagree] at hp1S
      exact (Finset.mem_sdiff.mp hp1S).1
    have hp2nSstar : p.2 ∉ S_star := by
      intro hp2Sstar
      apply hp2nS
      rw [← hagree]
      exact Finset.mem_sdiff.mpr ⟨hp2Sstar, (Finset.mem_sdiff.mp hp2W).2⟩
    exact ⟨hadj, hp1Sstar, hp2nSstar, hε1⟩
  have hcut_loss :
      ((inducedCutPos H ε Finset.univ S_star : ℝ) - (inducedCutPos H ε W S : ℝ)) +
      ((inducedCutNeg H ε Finset.univ S_star : ℝ) - (inducedCutNeg H ε W S : ℝ)) ≤
        C_E * (q + δ) * totalEnergy H f := by
    have hloss_eq :
        ((inducedCutPos H ε Finset.univ S_star : ℝ) - (inducedCutPos H ε W S : ℝ)) +
        ((inducedCutNeg H ε Finset.univ S_star : ℝ) - (inducedCutNeg H ε W S : ℝ)) =
          totalEnergy H f - inducedEnergy H W f := by
      have hW_eq : (inducedCutPos H ε W S : ℝ) + (inducedCutNeg H ε W S : ℝ) =
          inducedEnergy H W f := by
        rw [inducedCut_add_eq_inducedEnergy H ε hε W S]
        unfold inducedEnergy
        congr 1
        refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
        have hyW : y ∈ W := (Finset.mem_inter.mp hy).2
        have hxiff : x ∈ S ↔ x ∈ S_star := by
          rw [← hagree, Finset.mem_sdiff]
          exact ⟨fun h => h.1, fun h => ⟨h, (Finset.mem_sdiff.mp hx).2⟩⟩
        have hyiff : y ∈ S ↔ y ∈ S_star := by
          rw [← hagree, Finset.mem_sdiff]
          exact ⟨fun h => h.1, fun h => ⟨h, (Finset.mem_sdiff.mp hyW).2⟩⟩
        simp only [f, hxiff, hyiff]
      linarith [hcut_total_H, hW_eq]
    rw [hloss_eq]
    -- Every ordered edge not in W × W has at least one endpoint in U ∪ B.
    have hdiff_le : totalEnergy H f - inducedEnergy H W f ≤ ∑ x ∈ U ∪ B, localEnergy H f x := by
      unfold totalEnergy inducedEnergy
      have h1 :
          ∑ x : V, localEnergy H f x =
            (∑ x ∈ W, localEnergy H f x) + ∑ x ∈ U ∪ B, localEnergy H f x := by
        have hdisj : Disjoint W (U ∪ B) := disjoint_sdiff_self_left
        have hunion : W ∪ (U ∪ B) = Finset.univ :=
          Finset.sdiff_union_of_subset (Finset.subset_univ (U ∪ B))
        rw [← Finset.sum_union hdisj, hunion]
      have h2 :
          ∑ x ∈ W, localEnergy H f x =
            (∑ x ∈ W, ∑ y ∈ H.neighborFinset x ∩ W, (f x - f y) ^ 2) +
            (∑ x ∈ W, ∑ y ∈ H.neighborFinset x ∩ (U ∪ B), (f x - f y) ^ 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        unfold localEnergy
        have hdisj : Disjoint (H.neighborFinset x ∩ W) (H.neighborFinset x ∩ (U ∪ B)) := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy1).2).2 (Finset.mem_inter.mp hy2).2
        have hunion : (H.neighborFinset x ∩ W) ∪ (H.neighborFinset x ∩ (U ∪ B)) =
            H.neighborFinset x := by
          ext y
          simp only [Finset.mem_union, Finset.mem_inter, W, Finset.mem_sdiff, Finset.mem_univ,
            true_and]
          tauto
        rw [← Finset.sum_union hdisj, hunion]
      have hcross_le :
          ∑ x ∈ W, ∑ y ∈ H.neighborFinset x ∩ (U ∪ B), (f x - f y) ^ 2 ≤
            ∑ x ∈ U ∪ B, localEnergy H f x := by
        have h3 :
            ∑ x ∈ W, ∑ y ∈ H.neighborFinset x ∩ (U ∪ B), (f x - f y) ^ 2 ≤
              ∑ x : V, ∑ y ∈ H.neighborFinset x ∩ (U ∪ B), (f x - f y) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W) fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h4 :
            ∑ x : V, ∑ y ∈ H.neighborFinset x ∩ (U ∪ B), (f x - f y) ^ 2 =
              ∑ y ∈ U ∪ B, localEnergy H f y := by
          have ha : ∀ x : V,
              ∑ y ∈ H.neighborFinset x ∩ (U ∪ B), (f x - f y) ^ 2 =
                ∑ y ∈ H.neighborFinset x, if y ∈ U ∪ B then (f x - f y) ^ 2 else 0 := by
            intro x
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext y
            simp
          simp_rw [ha]
          rw [sum_adj_swap H (fun x y => if y ∈ U ∪ B then (f x - f y) ^ 2 else 0)]
          have hb :
              ∑ x : V, ∑ y ∈ H.neighborFinset x, (if x ∈ U ∪ B then (f y - f x) ^ 2 else 0) =
                ∑ x : V, if x ∈ U ∪ B then localEnergy H f x else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hx : x ∈ U ∪ B
            · simp only [hx, ↓reduceIte]
              unfold localEnergy
              refine Finset.sum_congr rfl fun y _ => by ring
            · simp [hx]
          rw [hb, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext x
          simp
        linarith
      linarith
    exact hdiff_le.trans hEx_UB
  -- Step 6: conclude both (B) transfer inequalities on H[W].
  refine ⟨hq_bound, hq_cancel, ?_, ?_⟩
  · have hpos_nn : (0 : ℝ) ≤ (inducedCutPos H ε Finset.univ S_star : ℝ) -
        (inducedCutPos H ε W S : ℝ) := by
      have h : (inducedCutPos H ε W S : ℝ) ≤ (inducedCutPos H ε Finset.univ S_star : ℝ) := by
        exact_mod_cast hW_sub_pos
      linarith
    have hneg_nn : (0 : ℝ) ≤ (inducedCutNeg H ε Finset.univ S_star : ℝ) -
        (inducedCutNeg H ε W S : ℝ) := by
      have h : (inducedCutNeg H ε W S : ℝ) ≤ (inducedCutNeg H ε Finset.univ S_star : ℝ) := by
        exact_mod_cast hW_sub_neg
      linarith
    have htri :
        |(inducedCutPos H ε W S : ℝ) - (inducedCutNeg H ε W S : ℝ) - d * signedCard ε S| ≤
          |(inducedCutPos H ε Finset.univ S_star : ℝ) -
              (inducedCutNeg H ε Finset.univ S_star : ℝ) - d * signedCard ε S_star| +
          |((inducedCutPos H ε Finset.univ S_star : ℝ) - (inducedCutPos H ε W S : ℝ)) -
              ((inducedCutNeg H ε Finset.univ S_star : ℝ) - (inducedCutNeg H ε W S : ℝ))| +
          |d * (signedCard ε S_star - signedCard ε S)| := by
      have hrew :
          (inducedCutPos H ε W S : ℝ) - (inducedCutNeg H ε W S : ℝ) - d * signedCard ε S =
            ((inducedCutPos H ε Finset.univ S_star : ℝ) -
              (inducedCutNeg H ε Finset.univ S_star : ℝ) - d * signedCard ε S_star) -
            (((inducedCutPos H ε Finset.univ S_star : ℝ) - (inducedCutPos H ε W S : ℝ)) -
              ((inducedCutNeg H ε Finset.univ S_star : ℝ) - (inducedCutNeg H ε W S : ℝ))) +
            d * (signedCard ε S_star - signedCard ε S) := by ring
      have habs1 := abs_sub
        ((inducedCutPos H ε Finset.univ S_star : ℝ) -
          (inducedCutNeg H ε Finset.univ S_star : ℝ) - d * signedCard ε S_star)
        (((inducedCutPos H ε Finset.univ S_star : ℝ) - (inducedCutPos H ε W S : ℝ)) -
          ((inducedCutNeg H ε Finset.univ S_star : ℝ) - (inducedCutNeg H ε W S : ℝ)))
      rw [hrew]
      calc |_ - _ + _|
          ≤ |_ - _| + |d * (signedCard ε S_star - signedCard ε S)| := abs_add_le _ _
        _ ≤ _ := by linarith [habs1]
    have hloss_abs :
        |((inducedCutPos H ε Finset.univ S_star : ℝ) - (inducedCutPos H ε W S : ℝ)) -
            ((inducedCutNeg H ε Finset.univ S_star : ℝ) - (inducedCutNeg H ε W S : ℝ))| ≤
          ((inducedCutPos H ε Finset.univ S_star : ℝ) - (inducedCutPos H ε W S : ℝ)) +
          ((inducedCutNeg H ε Finset.univ S_star : ℝ) - (inducedCutNeg H ε W S : ℝ)) := by
      rw [abs_le]
      constructor <;> linarith
    have habs_d : |d * (signedCard ε S_star - signedCard ε S)| =
        d * |signedCard ε S_star - signedCard ε S| := by
      rw [abs_mul, abs_of_pos hd]
    rw [habs_d] at htri
    rw [hcut_total_H] at hB_H
    have hsum_rhs :
        γ_H * totalEnergy H f + C_E * (q + δ) * totalEnergy H f +
            (8 + 16 * C_1 + C_B) * (q + δ) * totalEnergy H f =
          (γ_H + (C_E + 8 + 16 * C_1 + C_B) * (q + δ)) * totalEnergy H f := by ring
    linarith only [htri, hB_H, hloss_abs, hcut_loss, hj_diff, hsum_rhs]
  · have hrew : (1 - C_E * (q + δ)) * totalEnergy H f =
        totalEnergy H f - C_E * (q + δ) * totalEnergy H f := by ring
    linarith only [hcut_total_H, hcut_loss, hrew]

end Conjectures.Erdos.P585
