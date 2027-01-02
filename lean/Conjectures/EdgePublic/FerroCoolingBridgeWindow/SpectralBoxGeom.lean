import Mathlib
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.BridgeDefs
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.SpectralProdRep

/-
Graph Laplacian group-algebra elements, open-box resistance bounds, real
top-vector tail bounds on arbitrary open boxes, and elementary contingency-table
and weight-counting bounds (Fn2)-(Fn3) for FerroCoolingBridgeWindow.
-/

noncomputable section

namespace FerroBridge

open Finset BigOperators Matrix
open scoped Classical ComplexOrder

/-! ### Graph Laplacian in the group algebra -/

/-- Real symmetric group-algebra element `(1/2) ∑_e (1 - swap x_e y_e)`. -/
def graphLapAlg {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι]
    (edge : ι → X × X) : Equiv.Perm X → ℝ :=
  fun g => ∑ e : ι, (1 / 2 : ℝ) *
    ((if g = 1 then (1 : ℝ) else 0) - (if g = Equiv.swap (edge e).1 (edge e).2 then 1 else 0))

lemma graphLapAlg_symm {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι]
    (edge : ι → X × X) (g : Equiv.Perm X) :
    graphLapAlg edge g⁻¹ = graphLapAlg edge g := by
  unfold graphLapAlg
  refine Finset.sum_congr rfl fun e _ => ?_
  have h1 : (g⁻¹ = 1) ↔ (g = 1) := inv_eq_one
  have h2 : (g⁻¹ = Equiv.swap (edge e).1 (edge e).2) ↔ (g = Equiv.swap (edge e).1 (edge e).2) := by
    constructor <;> intro h
    · rw [← inv_inv g, h, Equiv.swap_inv]
    · rw [h, Equiv.swap_inv]
  simp only [h1, h2]

lemma evalAlg_graphLapAlg {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι]
    (ρ : URep (Equiv.Perm X)) (edge : ι → X × X) :
    URep.evalAlg ρ (graphLapAlg edge) =
      ∑ e : ι, ((1 / 2 : ℝ) : ℂ) • (1 - ρ.mat (Equiv.swap (edge e).1 (edge e).2)) := by
  unfold URep.evalAlg graphLapAlg
  simp only [Complex.ofReal_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hterm : ∀ g : Equiv.Perm X,
      (((1 / 2 : ℝ) * ((if g = 1 then (1 : ℝ) else 0) -
        (if g = Equiv.swap (edge e).1 (edge e).2 then 1 else 0)) : ℝ) : ℂ) • ρ.mat g =
      ((1 / 2 : ℝ) : ℂ) • ((if g = 1 then ρ.mat g else 0) -
        (if g = Equiv.swap (edge e).1 (edge e).2 then ρ.mat g else 0)) := by
    intro g
    rw [Complex.ofReal_mul, mul_smul, Complex.ofReal_sub, sub_smul]
    congr 1
    by_cases h1 : g = 1 <;> by_cases h2 : g = Equiv.swap (edge e).1 (edge e).2 <;>
      simp [h1, h2]
  simp_rw [hterm, ← Finset.smul_sum, Finset.sum_sub_distrib]
  congr 1
  have hs1 : ∑ g : Equiv.Perm X, (if g = 1 then ρ.mat g else 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm X)]
    · simp [ρ.map_one]
    · intro g _ hg; simp [hg]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hs2 : ∑ g : Equiv.Perm X, (if g = Equiv.swap (edge e).1 (edge e).2 then ρ.mat g else 0) =
      ρ.mat (Equiv.swap (edge e).1 (edge e).2) := by
    rw [Finset.sum_eq_single (Equiv.swap (edge e).1 (edge e).2)]
    · simp
    · intro g _ hg; simp [hg]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hs1, hs2]

lemma evalAlg_graphLapAlg_quad {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι]
    (ρ : URep (Equiv.Perm X)) (edge : ι → X × X)
    (v : EuclideanSpace ℂ (Fin ρ.dim)) :
    (star v.ofLp ⬝ᵥ (URep.evalAlg ρ (graphLapAlg edge) *ᵥ v.ofLp)).re =
      (1 / 4 : ℝ) * ∑ e : ι, ‖ρ.actLin (Equiv.swap (edge e).1 (edge e).2) v - v‖ ^ 2 := by
  rw [evalAlg_graphLapAlg, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  set s : Equiv.Perm X := Equiv.swap (edge e).1 (edge e).2
  set w : EuclideanSpace ℂ (Fin ρ.dim) := ρ.actLin s v
  have hw_norm : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
    have h1 : (‖w‖ ^ 2 : ℂ) = inner ℂ w w := (inner_self_eq_norm_sq_to_K w).symm
    have h2 : (‖v‖ ^ 2 : ℂ) = inner ℂ v v := (inner_self_eq_norm_sq_to_K v).symm
    have h3 : inner ℂ w w = inner ℂ v v := ρ.actLin_inner s v v
    have h4 : ((‖w‖ ^ 2 : ℝ) : ℂ) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      simpa [Complex.ofReal_pow] using h1.trans (h3.trans h2.symm)
    exact Complex.ofReal_injective h4
  have hsub_norm : ‖w - v‖ ^ 2 = 2 * ‖v‖ ^ 2 - 2 * (inner ℂ v w).re := by
    rw [@norm_sub_sq ℂ, RCLike.re_to_complex, hw_norm]
    have hsym : (inner ℂ w v).re = (inner ℂ v w).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    linarith
  have hquad : (star v.ofLp ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • (1 - ρ.mat s)) *ᵥ v.ofLp)).re =
      (1 / 2 : ℝ) * (‖v‖ ^ 2 - (inner ℂ v w).re) := by
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_smul,
      dotProduct_sub, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.sub_re]
    have hv_dot : (star v.ofLp ⬝ᵥ v.ofLp).re = ‖v‖ ^ 2 := by
      have h1 : inner ℂ v v = star v.ofLp ⬝ᵥ v.ofLp := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rw [← h1, inner_self_eq_norm_sq_to_K]
      change ((‖v‖ : ℂ) ^ 2).re = ‖v‖ ^ 2
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have hvw_dot : star v.ofLp ⬝ᵥ (ρ.mat s *ᵥ v.ofLp) = inner ℂ v w := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
    rw [hv_dot, hvw_dot]
  linarith

lemma evalAlg_graphLapAlg_quad_nonneg {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι]
    (ρ : URep (Equiv.Perm X)) (edge : ι → X × X)
    (v : EuclideanSpace ℂ (Fin ρ.dim)) :
    0 ≤ (star v.ofLp ⬝ᵥ (URep.evalAlg ρ (graphLapAlg edge) *ᵥ v.ofLp)).re := by
  rw [evalAlg_graphLapAlg_quad]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-! ### Open-box geometry and complete-graph resistance bound -/

/-- Side length `max(s0, s1, s2)` of an open box `BoxPt s0 s1 s2`. -/
def boxSide (s0 s1 s2 : ℕ) : ℕ := max s0 (max s1 s2)

/-- Internal directed positive-axis edges of the open box `BoxPt s0 s1 s2`. -/
abbrev BoxEdge (s0 s1 s2 : ℕ) :=
  { p : FerroPermCmp.BoxPt s0 s1 s2 × Fin 3 //
      (p.2 = 0 → p.1.1.1 + 1 < s0) ∧
      (p.2 = 1 → p.1.2.1.1 + 1 < s1) ∧
      (p.2 = 2 → p.1.2.2.1 + 1 < s2) }

instance (s0 s1 s2 : ℕ) : Fintype (BoxEdge s0 s1 s2) := Subtype.fintype _

/-- Endpoints `(x, y)` of an open-box edge. -/
def boxEdgeEnds {s0 s1 s2 : ℕ} (e : BoxEdge s0 s1 s2) :
    FerroPermCmp.BoxPt s0 s1 s2 × FerroPermCmp.BoxPt s0 s1 s2 :=
  let p := e.1.1
  if h0 : e.1.2 = 0 then (p, (⟨p.1.1 + 1, e.2.1 h0⟩, p.2.1, p.2.2))
  else if h1 : e.1.2 = 1 then (p, (p.1, ⟨p.2.1.1 + 1, e.2.2.1 h1⟩, p.2.2))
  else (p, (p.1, p.2.1, ⟨p.2.2.1 + 1, e.2.2.2 (by
    match hd : e.1.2 with
    | ⟨0, _⟩ => exact absurd hd h0
    | ⟨1, _⟩ => exact absurd hd h1
    | ⟨2, _⟩ => rfl)⟩))

/-- Open-box graph Laplacian in the group algebra of `Perm (BoxPt s0 s1 s2)`. -/
def openBoxLapAlg (s0 s1 s2 : ℕ) : Equiv.Perm (FerroPermCmp.BoxPt s0 s1 s2) → ℝ :=
  graphLapAlg (boxEdgeEnds (s0 := s0) (s1 := s1) (s2 := s2))

lemma openBoxLapAlg_symm (s0 s1 s2 : ℕ) (g : Equiv.Perm (FerroPermCmp.BoxPt s0 s1 s2)) :
    openBoxLapAlg s0 s1 s2 g⁻¹ = openBoxLapAlg s0 s1 s2 g :=
  graphLapAlg_symm _ g

/-- Open-box Dirichlet energy for any `PermAction (BoxPt s0 s1 s2) α`. -/
def openBoxEnergy {s0 s1 s2 : ℕ} {α : Type*} [Fintype α]
    (A : FerroPermCmp.PermAction (FerroPermCmp.BoxPt s0 s1 s2) α) (v : α → ℝ) : ℝ :=
  ∑ e : BoxEdge s0 s1 s2, FerroPermCmp.hForm A (boxEdgeEnds e).1 (boxEdgeEnds e).2 v

lemma openBoxEnergy_nonneg {s0 s1 s2 : ℕ} {α : Type*} [Fintype α]
    (A : FerroPermCmp.PermAction (FerroPermCmp.BoxPt s0 s1 s2) α) (v : α → ℝ) :
    0 ≤ openBoxEnergy A v :=
  Finset.sum_nonneg fun _ _ => FerroPermCmp.hForm_nonneg _ _ _ _

lemma openBoxEnergy_eq_three_sums {s0 s1 s2 : ℕ} {α : Type*} [Fintype α]
    (A : FerroPermCmp.PermAction (FerroPermCmp.BoxPt s0 s1 s2) α) (v : α → ℝ) :
    openBoxEnergy A v =
      (∑ a : Fin s0, ∑ b : Fin s1, ∑ c : Fin s2,
        if h : a.1 + 1 < s0 then FerroPermCmp.hForm A (a, b, c) (⟨a.1 + 1, h⟩, b, c) v else 0) +
      (∑ a : Fin s0, ∑ b : Fin s1, ∑ c : Fin s2,
        if h : b.1 + 1 < s1 then FerroPermCmp.hForm A (a, b, c) (a, ⟨b.1 + 1, h⟩, c) v else 0) +
      (∑ a : Fin s0, ∑ b : Fin s1, ∑ c : Fin s2,
        if h : c.1 + 1 < s2 then FerroPermCmp.hForm A (a, b, c) (a, b, ⟨c.1 + 1, h⟩) v else 0) := by
  unfold openBoxEnergy
  let P : FerroPermCmp.BoxPt s0 s1 s2 × Fin 3 → Prop := fun q =>
    (q.2 = 0 → q.1.1.1 + 1 < s0) ∧
    (q.2 = 1 → q.1.2.1.1 + 1 < s1) ∧
    (q.2 = 2 → q.1.2.2.1 + 1 < s2)
  have h1 : ∑ e : BoxEdge s0 s1 s2, FerroPermCmp.hForm A (boxEdgeEnds e).1 (boxEdgeEnds e).2 v =
      ∑ q : FerroPermCmp.BoxPt s0 s1 s2 × Fin 3,
        if hq : P q then FerroPermCmp.hForm A (boxEdgeEnds ⟨q, hq⟩).1 (boxEdgeEnds ⟨q, hq⟩).2 v else 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter P))]
    · refine Finset.sum_bij (fun e _ => e.1) (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
        (fun e₁ _ e₂ _ h => Subtype.ext h)
        (fun q hq => ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩)
        (fun e _ => by have hp : P e.1 := e.2; simp [hp])
    · intro q _ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      simp [hnot]
  rw [h1, Fintype.sum_prod_type_right, Fin.sum_univ_three]
  congr 1
  · congr 1
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      by_cases h : a.1 + 1 < s0
      · have hp : P ((a, b, c), 0) := ⟨fun _ => h, by simp, by simp⟩
        simp [hp, h, boxEdgeEnds]
      · have hp : ¬ P ((a, b, c), 0) := fun hP => h (hP.1 rfl)
        simp [hp, h]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      by_cases h : b.1 + 1 < s1
      · have hp : P ((a, b, c), 1) := ⟨by simp, fun _ => h, by simp⟩
        simp [hp, h, boxEdgeEnds]
      · have hp : ¬ P ((a, b, c), 1) := fun hP => h (hP.2.1 rfl)
        simp [hp, h]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    by_cases h : c.1 + 1 < s2
    · have hp : P ((a, b, c), 2) := ⟨by simp, by simp, fun _ => h⟩
      simp [hp, h, boxEdgeEnds]
    · have hp : ¬ P ((a, b, c), 2) := fun hP => h (hP.2.2 rfl)
      simp [hp, h]

/-- Complete-graph resistance bound on an arbitrary open box `BoxPt s0 s1 s2`. -/
theorem openBox_complete_bound {s0 s1 s2 L : ℕ} {α : Type*} [Fintype α]
    (A : FerroPermCmp.PermAction (FerroPermCmp.BoxPt s0 s1 s2) α)
    (hs0 : s0 ≤ L) (hs1 : s1 ≤ L) (hs2 : s2 ≤ L) (v : α → ℝ) :
    ∑ p₁ : FerroPermCmp.BoxPt s0 s1 s2, ∑ p₂ : FerroPermCmp.BoxPt s0 s1 s2,
      FerroPermCmp.hForm A p₁ p₂ v ≤
      3 * (L : ℝ) ^ 2 * ((s0 * s1 * s2 : ℕ) : ℝ) * openBoxEnergy A v := by
  let E0 := ∑ a : Fin s0, ∑ b : Fin s1, ∑ c : Fin s2,
    if h : a.1 + 1 < s0 then FerroPermCmp.hForm A (a, b, c) (⟨a.1 + 1, h⟩, b, c) v else 0
  let E1 := ∑ a : Fin s0, ∑ b : Fin s1, ∑ c : Fin s2,
    if h : b.1 + 1 < s1 then FerroPermCmp.hForm A (a, b, c) (a, ⟨b.1 + 1, h⟩, c) v else 0
  let E2 := ∑ a : Fin s0, ∑ b : Fin s1, ∑ c : Fin s2,
    if h : c.1 + 1 < s2 then FerroPermCmp.hForm A (a, b, c) (a, b, ⟨c.1 + 1, h⟩) v else 0
  have hE0_nn : 0 ≤ E0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact FerroPermCmp.hForm_nonneg _ _ _ _; exact le_rfl]
  have hE1_nn : 0 ≤ E1 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact FerroPermCmp.hForm_nonneg _ _ _ _; exact le_rfl]
  have hE2_nn : 0 ≤ E2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact FerroPermCmp.hForm_nonneg _ _ _ _; exact le_rfl]
  have hpair : ∀ (a1 a2 : Fin s0) (b1 b2 : Fin s1) (c1 c2 : Fin s2),
      FerroPermCmp.hForm A (a1, b1, c1) (a2, b2, c2) v ≤
        3 * ((s0 : ℝ) * (∑ t : Fin s0,
              if h : t.1 + 1 < s0 then FerroPermCmp.hForm A (t, b1, c1) (⟨t.1 + 1, h⟩, b1, c1) v else 0) +
             (s1 : ℝ) * (∑ t : Fin s1,
              if h : t.1 + 1 < s1 then FerroPermCmp.hForm A (a2, t, c1) (a2, ⟨t.1 + 1, h⟩, c1) v else 0) +
             (s2 : ℝ) * (∑ t : Fin s2,
              if h : t.1 + 1 < s2 then FerroPermCmp.hForm A (a2, b2, t) (a2, b2, ⟨t.1 + 1, h⟩) v else 0)) := by
    intro a1 a2 b1 b2 c1 c2
    let γ : Fin 4 → FerroPermCmp.BoxPt s0 s1 s2 := fun k => match k with
      | 0 => (a1, b1, c1)
      | 1 => (a2, b1, c1)
      | 2 => (a2, b2, c1)
      | 3 => (a2, b2, c2)
    have h3 := FerroPermCmp.path_hForm_le A (m := 3) (by norm_num) γ v
    rw [Fin.sum_univ_three] at h3
    have hseg0 := FerroPermCmp.line_hForm_le A (fun t : Fin s0 => (t, b1, c1)) a1 a2 v
    have hseg1 := FerroPermCmp.line_hForm_le A (fun t : Fin s1 => (a2, t, c1)) b1 b2 v
    have hseg2 := FerroPermCmp.line_hForm_le A (fun t : Fin s2 => (a2, b2, t)) c1 c2 v
    dsimp [γ] at h3
    linarith
  have hsum_all :
      ∑ p₁ : FerroPermCmp.BoxPt s0 s1 s2, ∑ p₂ : FerroPermCmp.BoxPt s0 s1 s2,
        FerroPermCmp.hForm A p₁ p₂ v ≤
      3 * ((s0 : ℝ) ^ 2 * ((s0 * s1 * s2 : ℕ) : ℝ) * E0 +
           (s1 : ℝ) ^ 2 * ((s0 * s1 * s2 : ℕ) : ℝ) * E1 +
           (s2 : ℝ) ^ 2 * ((s0 * s1 * s2 : ℕ) : ℝ) * E2) := by
    simp only [Fintype.sum_prod_type]
    have hle := Finset.sum_le_sum fun a1 (_ : a1 ∈ Finset.univ) =>
      Finset.sum_le_sum fun b1 (_ : b1 ∈ Finset.univ) =>
      Finset.sum_le_sum fun c1 (_ : c1 ∈ Finset.univ) =>
      Finset.sum_le_sum fun a2 (_ : a2 ∈ Finset.univ) =>
      Finset.sum_le_sum fun b2 (_ : b2 ∈ Finset.univ) =>
      Finset.sum_le_sum fun c2 (_ : c2 ∈ Finset.univ) =>
        hpair a1 a2 b1 b2 c1 c2
    refine hle.trans (le_of_eq ?_)
    simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    have hs0_eval :
        (s0 : ℝ) * ∑ _a1 : Fin s0, ∑ b1 : Fin s1, ∑ c1 : Fin s2,
          ∑ _a2 : Fin s0, ∑ _b2 : Fin s1, ∑ _c2 : Fin s2,
            ∑ t : Fin s0,
              (if h : t.1 + 1 < s0 then FerroPermCmp.hForm A (t, b1, c1) (⟨t.1 + 1, h⟩, b1, c1) v else 0) =
        (s0 : ℝ) ^ 2 * ((s0 * s1 * s2 : ℕ) : ℝ) * E0 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      have hswap : ∑ b1 : Fin s1, ∑ c1 : Fin s2, ∑ t : Fin s0,
          (if h : t.1 + 1 < s0 then FerroPermCmp.hForm A (t, b1, c1) (⟨t.1 + 1, h⟩, b1, c1) v else 0) = E0 := by
        dsimp [E0]
        calc _ = ∑ b1 : Fin s1, ∑ t : Fin s0, ∑ c1 : Fin s2,
              (if h : t.1 + 1 < s0 then FerroPermCmp.hForm A (t, b1, c1) (⟨t.1 + 1, h⟩, b1, c1) v else 0) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hswap]; push_cast; ring
    have hs1_eval :
        (s1 : ℝ) * ∑ _a1 : Fin s0, ∑ _b1 : Fin s1, ∑ c1 : Fin s2,
          ∑ a2 : Fin s0, ∑ _b2 : Fin s1, ∑ _c2 : Fin s2,
            ∑ t : Fin s1,
              (if h : t.1 + 1 < s1 then FerroPermCmp.hForm A (a2, t, c1) (a2, ⟨t.1 + 1, h⟩, c1) v else 0) =
        (s1 : ℝ) ^ 2 * ((s0 * s1 * s2 : ℕ) : ℝ) * E1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      have hswap : ∑ c1 : Fin s2, ∑ a2 : Fin s0, ∑ t : Fin s1,
          (if h : t.1 + 1 < s1 then FerroPermCmp.hForm A (a2, t, c1) (a2, ⟨t.1 + 1, h⟩, c1) v else 0) = E1 := by
        dsimp [E1]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap]; push_cast; ring
    have hs2_eval :
        (s2 : ℝ) * ∑ _a1 : Fin s0, ∑ _b1 : Fin s1, ∑ _c1 : Fin s2,
          ∑ a2 : Fin s0, ∑ b2 : Fin s1, ∑ _c2 : Fin s2,
            ∑ t : Fin s2,
              (if h : t.1 + 1 < s2 then FerroPermCmp.hForm A (a2, b2, t) (a2, b2, ⟨t.1 + 1, h⟩) v else 0) =
        (s2 : ℝ) ^ 2 * ((s0 * s1 * s2 : ℕ) : ℝ) * E2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      dsimp [E2]; push_cast; ring
    rw [hs0_eval, hs1_eval, hs2_eval]
  have hs0R : (s0 : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 := by
    have : (s0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hs0
    nlinarith [Nat.cast_nonneg (α := ℝ) s0]
  have hs1R : (s1 : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 := by
    have : (s1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hs1
    nlinarith [Nat.cast_nonneg (α := ℝ) s1]
  have hs2R : (s2 : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 := by
    have : (s2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hs2
    nlinarith [Nat.cast_nonneg (α := ℝ) s2]
  have hV_nn : (0 : ℝ) ≤ ((s0 * s1 * s2 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [openBoxEnergy_eq_three_sums]
  have hc0 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs0R hV_nn) hE0_nn
  have hc1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs1R hV_nn) hE1_nn
  have hc2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs2R hV_nn) hE2_nn
  linarith

/-! ### Open-box real top-vector tail bounds -/

private def bSegLen (R q : ℕ) (t : Fin q) : ℕ :=
  if t.1 < R % q then R / q + 1 else R / q

private def bSegStart (R q : ℕ) (t : Fin q) : ℕ :=
  t.1 * (R / q) + min t.1 (R % q)

private lemma bSegLen_pos {R q : ℕ} (hq1 : 1 ≤ q) (hqR : q ≤ R) (t : Fin q) :
    1 ≤ bSegLen R q t := by
  have hd : 1 ≤ R / q := Nat.div_pos hqR (by omega)
  unfold bSegLen; split_ifs <;> omega

private lemma bSegLen_le {R q : ℕ} (hq1 : 1 ≤ q) (t : Fin q) :
    bSegLen R q t ≤ (R + q - 1) / q := by
  unfold bSegLen
  have hdiv : R = q * (R / q) + R % q := (Nat.div_add_mod R q).symm
  have hmod : R % q < q := Nat.mod_lt R (by omega)
  split_ifs with hlt
  · have hge : q * (R / q + 1) ≤ R + q - 1 := by
      have : 1 ≤ R % q := by omega
      rw [mul_add, mul_one]; omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  · exact Nat.div_le_div_right (by omega)

private lemma bSegStart_add_len {R q : ℕ} (t : Fin q) :
    bSegStart R q t + bSegLen R q t = (t.1 + 1) * (R / q) + min (t.1 + 1) (R % q) := by
  unfold bSegStart bSegLen
  split_ifs with hlt
  · rw [min_eq_left (by omega), min_eq_left (by omega)]; ring
  · rw [min_eq_right (by omega), min_eq_right (by omega)]; ring

private lemma bSegStart_add_len_le {R q : ℕ} (_hq1 : 1 ≤ q) (t : Fin q) :
    bSegStart R q t + bSegLen R q t ≤ R := by
  rw [bSegStart_add_len]
  have hdiv : q * (R / q) + R % q = R := Nat.div_add_mod R q
  have h1 : (t.1 + 1) * (R / q) ≤ q * (R / q) := Nat.mul_le_mul_right _ t.2
  have h2 : min (t.1 + 1) (R % q) ≤ R % q := min_le_right _ _
  omega

private lemma bSeg_disjoint {R q : ℕ} {t₁ t₂ : Fin q} (hne : t₁ ≠ t₂)
    (a₁ : Fin (bSegLen R q t₁)) (a₂ : Fin (bSegLen R q t₂)) :
    bSegStart R q t₁ + a₁.1 ≠ bSegStart R q t₂ + a₂.1 := by
  have hmono : ∀ {u v : Fin q}, u.1 < v.1 → bSegStart R q u + bSegLen R q u ≤ bSegStart R q v := by
    intro u v huv
    rw [bSegStart_add_len]; unfold bSegStart
    have h1 : (u.1 + 1) * (R / q) ≤ v.1 * (R / q) := Nat.mul_le_mul_right _ (by omega)
    have h2 : min (u.1 + 1) (R % q) ≤ min v.1 (R % q) := min_le_min_right _ (by omega)
    omega
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · have := hmono hlt; have := a₁.2; omega
  · have := hmono hgt; have := a₂.2; omega

private lemma bSeg_cover {R q : ℕ} (hq1 : 1 ≤ q) (_hqR : q ≤ R) (y : ℕ) (hy : y < R) :
    ∃ (t : Fin q) (a : Fin (bSegLen R q t)), bSegStart R q t + a.1 = y := by
  let S := Finset.univ.filter fun t : Fin q => bSegStart R q t ≤ y
  have hSne : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [bSegStart]⟩⟩
  let t := S.max' hSne
  have ht_le : bSegStart R q t ≤ y := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hy_lt : y < bSegStart R q t + bSegLen R q t := by
    by_cases hlast : t.1 + 1 < q
    · let t' : Fin q := ⟨t.1 + 1, hlast⟩
      have ht'_not : t' ∉ S := fun h => by
        have hle := Finset.le_max' S t' h
        have : t'.1 ≤ t.1 := hle
        dsimp [t'] at this; omega
      have hgt : y < bSegStart R q t' := by
        by_contra hle; push Not at hle
        exact ht'_not (Finset.mem_filter.mpr ⟨Finset.mem_univ t', hle⟩)
      rw [bSegStart_add_len]; exact hgt
    · have htq : t.1 + 1 = q := by have := t.2; omega
      rw [bSegStart_add_len, htq, min_eq_right (le_of_lt (Nat.mod_lt R (by omega))),
        Nat.div_add_mod R q]
      exact hy
  exact ⟨t, ⟨y - bSegStart R q t, by omega⟩, by dsimp only; omega⟩

/-- Push forward a permutation along any injection `f : X' ↪ X` (fixing points outside `range f`). -/
private def embPermGen {X X' : Type*} [DecidableEq X] [DecidableEq X']
    (f : X' ↪ X) (σ : Equiv.Perm X') : Equiv.Perm X where
  toFun z := if h : ∃ u : X', f u = z then f (σ (Classical.choose h)) else z
  invFun z := if h : ∃ u : X', f u = z then f (σ⁻¹ (Classical.choose h)) else z
  left_inv z := by
    by_cases h : ∃ u : X', f u = z
    · simp only [h, ↓reduceDIte]
      have h2 : ∃ v : X', f v = f (σ (Classical.choose h)) := ⟨σ (Classical.choose h), rfl⟩
      simp only [h2, ↓reduceDIte]
      have hc : Classical.choose h2 = σ (Classical.choose h) := f.injective (Classical.choose_spec h2)
      rw [hc, Equiv.Perm.inv_def, Equiv.symm_apply_apply, Classical.choose_spec h]
    · simp [h]
  right_inv z := by
    by_cases h : ∃ u : X', f u = z
    · simp only [h, ↓reduceDIte]
      have h2 : ∃ v : X', f v = f (σ⁻¹ (Classical.choose h)) := ⟨σ⁻¹ (Classical.choose h), rfl⟩
      simp only [h2, ↓reduceDIte]
      have hc : Classical.choose h2 = σ⁻¹ (Classical.choose h) := f.injective (Classical.choose_spec h2)
      rw [hc, Equiv.Perm.inv_def, Equiv.apply_symm_apply, Classical.choose_spec h]
    · simp [h]

private lemma embPermGen_apply_mem {X X' : Type*} [DecidableEq X] [DecidableEq X']
    (f : X' ↪ X) (σ : Equiv.Perm X') (u : X') :
    embPermGen f σ (f u) = f (σ u) := by
  have h : ∃ v : X', f v = f u := ⟨u, rfl⟩
  simp only [embPermGen, Equiv.coe_fn_mk, h, ↓reduceDIte]
  rw [f.injective (Classical.choose_spec h)]

private lemma embPermGen_apply_not_mem {X X' : Type*} [DecidableEq X] [DecidableEq X']
    (f : X' ↪ X) (σ : Equiv.Perm X') {z : X} (hz : ∀ u : X', f u ≠ z) :
    embPermGen f σ z = z := by
  have h : ¬ ∃ u : X', f u = z := fun ⟨u, hu⟩ => hz u hu
  simp [embPermGen, h]

/-- Pull back a `PermAction` along an embedding `f : X' ↪ X`. -/
private def restrictPermAction {X X' α : Type*} [DecidableEq X] [DecidableEq X']
    (f : X' ↪ X) (A : FerroPermCmp.PermAction X α) : FerroPermCmp.PermAction X' α where
  act σ w := A.act (embPermGen f σ) w
  act_one w := by
    have h1 : embPermGen f 1 = 1 := by
      ext z
      by_cases h : ∃ u : X', f u = z
      · obtain ⟨u, rfl⟩ := h; rw [embPermGen_apply_mem]; rfl
      · rw [embPermGen_apply_not_mem f 1 (fun u hu => h ⟨u, hu⟩)]; rfl
    rw [h1, A.act_one]
  act_mul σ₁ σ₂ w := by
    have hm : embPermGen f (σ₁ * σ₂) = embPermGen f σ₁ * embPermGen f σ₂ := by
      ext z
      by_cases h : ∃ u : X', f u = z
      · obtain ⟨u, rfl⟩ := h
        rw [Equiv.Perm.mul_apply, embPermGen_apply_mem, embPermGen_apply_mem, embPermGen_apply_mem]
        rfl
      · have hnot : ∀ u : X', f u ≠ z := fun u hu => h ⟨u, hu⟩
        rw [Equiv.Perm.mul_apply, embPermGen_apply_not_mem f _ hnot,
          embPermGen_apply_not_mem f _ hnot, embPermGen_apply_not_mem f _ hnot]
    rw [hm, A.act_mul]

private lemma hForm_restrictPermAction {X X' α : Type*} [DecidableEq X] [DecidableEq X'] [Fintype α]
    (f : X' ↪ X) (A : FerroPermCmp.PermAction X α) (x y : X') (v : α → ℝ) :
    FerroPermCmp.hForm (restrictPermAction f A) x y v = FerroPermCmp.hForm A (f x) (f y) v := by
  unfold FerroPermCmp.hForm restrictPermAction
  have hsw : embPermGen f (Equiv.swap x y) = Equiv.swap (f x) (f y) := by
    ext z
    by_cases hz : ∃ u : X', f u = z
    · obtain ⟨u, rfl⟩ := hz
      rw [embPermGen_apply_mem]
      by_cases hx : u = x
      · subst hx; simp
      · by_cases hy : u = y
        · subst hy; simp
        · have hfx : f u ≠ f x := fun h => hx (f.injective h)
          have hfy : f u ≠ f y := fun h => hy (f.injective h)
          rw [Equiv.swap_apply_of_ne_of_ne hx hy, Equiv.swap_apply_of_ne_of_ne hfx hfy]
    · have hnot : ∀ u : X', f u ≠ z := fun u h => hz ⟨u, h⟩
      rw [embPermGen_apply_not_mem f _ hnot,
        Equiv.swap_apply_of_ne_of_ne (hnot x).symm (hnot y).symm]
  simp only [hsw]

/-- Tail bound for a real top vector on ANY open box `BoxPt s0 s1 s2` at resolution `q`. -/
theorem openBox_topVec_tail_q {s0 s1 s2 q : ℕ}
    (hs0 : 1 ≤ s0) (hs1 : 1 ≤ s1) (hs2 : 1 ≤ s2)
    (hq1 : 1 ≤ q) (hqr : q ≤ boxSide s0 s1 s2)
    {v : FerroPermCmp.ESpace (FerroPermCmp.Word (FerroPermCmp.BoxPt s0 s1 s2) (s0 * s1 * s2))}
    {nu : Fin (s0 * s1 * s2) → ℕ}
    (hv_top : FerroPermCmp.IsTopVec (FerroPermCmp.BoxPt s0 s1 s2) (s0 * s1 * s2) v nu)
    (hv_ne : v ≠ 0) :
    ((∑ a ∈ Finset.univ.filter (fun a : Fin (s0 * s1 * s2) => q ^ 3 ≤ a.1), nu a : ℕ) : ℝ) * ‖v‖ ^ 2 ≤
      12 * (((boxSide s0 s1 s2 + q - 1) / q : ℕ) : ℝ) ^ 2 *
        openBoxEnergy (FerroPermCmp.wordAction (FerroPermCmp.BoxPt s0 s1 s2) (s0 * s1 * s2)) v.ofLp := by
  let R := boxSide s0 s1 s2
  let N := s0 * s1 * s2
  let L := (R + q - 1) / q
  have hL1 : 1 ≤ L := by
    have hR1 : 1 ≤ R := le_trans hs0 (le_max_left _ _)
    exact Nat.div_pos (by omega) (by omega)
  let q0 := min q s0
  let q1 := min q s1
  let q2 := min q s2
  have hq0_1 : 1 ≤ q0 := le_min hq1 hs0
  have hq1_1 : 1 ≤ q1 := le_min hq1 hs1
  have hq2_1 : 1 ≤ q2 := le_min hq1 hs2
  have hq0_s : q0 ≤ s0 := min_le_right _ _
  have hq1_s : q1 ≤ s1 := min_le_right _ _
  have hq2_s : q2 ≤ s2 := min_le_right _ _
  let m := q0 * q1 * q2
  have hm_le : m ≤ q ^ 3 := by
    have h0 : q0 ≤ q := min_le_left _ _
    have h1 : q1 ≤ q := min_le_left _ _
    have h2 : q2 ≤ q := min_le_left _ _
    calc q0 * q1 * q2 ≤ q * q * q := Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2
      _ = q ^ 3 := by ring
  let eIdx : Fin m ≃ Fin q0 × Fin q1 × Fin q2 :=
    Fintype.equivOfCardEq (by simp [m, mul_assoc])
  let l0 : Fin m → ℕ := fun r => bSegLen s0 q0 (eIdx r).1
  let l1 : Fin m → ℕ := fun r => bSegLen s1 q1 (eIdx r).2.1
  let l2 : Fin m → ℕ := fun r => bSegLen s2 q2 (eIdx r).2.2
  have hl0_le : ∀ r, l0 r ≤ L := fun r => by
    by_cases h : q ≤ s0
    · have hq0eq : q0 = q := min_eq_left h
      have h1 : l0 r ≤ (s0 + q0 - 1) / q0 := bSegLen_le (R := s0) hq0_1 (eIdx r).1
      rw [hq0eq] at h1
      exact h1.trans (Nat.div_le_div_right (by have : s0 ≤ R := le_max_left _ _; omega))
    · have hq0eq : q0 = s0 := min_eq_right (by omega)
      have h1 : l0 r ≤ (s0 + q0 - 1) / q0 := bSegLen_le (R := s0) hq0_1 (eIdx r).1
      rw [hq0eq] at h1
      have hdiv : (s0 + s0 - 1) / s0 = 1 := by
        have hlt : s0 + s0 - 1 < 2 * s0 := by omega
        have hge : 1 * s0 ≤ s0 + s0 - 1 := by omega
        have hlt2 : (s0 + s0 - 1) / s0 < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
        have hge1 : 1 ≤ (s0 + s0 - 1) / s0 := Nat.div_pos (by omega) (by omega)
        omega
      rw [hdiv] at h1; exact h1.trans hL1
  have hl1_le : ∀ r, l1 r ≤ L := fun r => by
    by_cases h : q ≤ s1
    · have hq1eq : q1 = q := min_eq_left h
      have h1 : l1 r ≤ (s1 + q1 - 1) / q1 := bSegLen_le (R := s1) hq1_1 (eIdx r).2.1
      rw [hq1eq] at h1
      exact h1.trans (Nat.div_le_div_right (by have : s1 ≤ R := le_trans (le_max_left _ _) (le_max_right _ _); omega))
    · have hq1eq : q1 = s1 := min_eq_right (by omega)
      have h1 : l1 r ≤ (s1 + q1 - 1) / q1 := bSegLen_le (R := s1) hq1_1 (eIdx r).2.1
      rw [hq1eq] at h1
      have hdiv : (s1 + s1 - 1) / s1 = 1 := by
        have hlt2 : (s1 + s1 - 1) / s1 < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
        have hge1 : 1 ≤ (s1 + s1 - 1) / s1 := Nat.div_pos (by omega) (by omega)
        omega
      rw [hdiv] at h1; exact h1.trans hL1
  have hl2_le : ∀ r, l2 r ≤ L := fun r => by
    by_cases h : q ≤ s2
    · have hq2eq : q2 = q := min_eq_left h
      have h1 : l2 r ≤ (s2 + q2 - 1) / q2 := bSegLen_le (R := s2) hq2_1 (eIdx r).2.2
      rw [hq2eq] at h1
      exact h1.trans (Nat.div_le_div_right (by have : s2 ≤ R := le_trans (le_max_right _ _) (le_max_right _ _); omega))
    · have hq2eq : q2 = s2 := min_eq_right (by omega)
      have h1 : l2 r ≤ (s2 + q2 - 1) / q2 := bSegLen_le (R := s2) hq2_1 (eIdx r).2.2
      rw [hq2eq] at h1
      have hdiv : (s2 + s2 - 1) / s2 = 1 := by
        have hlt2 : (s2 + s2 - 1) / s2 < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
        have hge1 : 1 ≤ (s2 + s2 - 1) / s2 := Nat.div_pos (by omega) (by omega)
        omega
      rw [hdiv] at h1; exact h1.trans hL1
  let n : Fin m → ℕ := fun r => l0 r * l1 r * l2 r
  have hn : ∀ r : Fin m, 1 ≤ n r := fun r =>
    Nat.mul_pos (Nat.mul_pos (bSegLen_pos hq0_1 hq0_s _) (bSegLen_pos hq1_1 hq1_s _))
      (bSegLen_pos hq2_1 hq2_s _)
  let eBox : ∀ r : Fin m, Fin (n r) ≃ FerroPermCmp.BoxPt (l0 r) (l1 r) (l2 r) := fun r =>
    Fintype.equivOfCardEq (by simp [n, FerroPermCmp.BoxPt, mul_assoc])
  let embPt : ∀ r : Fin m, FerroPermCmp.BoxPt (l0 r) (l1 r) (l2 r) ↪ FerroPermCmp.BoxPt s0 s1 s2 :=
    fun r =>
      { toFun := fun p =>
          (⟨bSegStart s0 q0 (eIdx r).1 + p.1.1,
            lt_of_lt_of_le (Nat.add_lt_add_left p.1.2 _) (bSegStart_add_len_le hq0_1 (eIdx r).1)⟩,
           ⟨bSegStart s1 q1 (eIdx r).2.1 + p.2.1.1,
            lt_of_lt_of_le (Nat.add_lt_add_left p.2.1.2 _) (bSegStart_add_len_le hq1_1 (eIdx r).2.1)⟩,
           ⟨bSegStart s2 q2 (eIdx r).2.2 + p.2.2.1,
            lt_of_lt_of_le (Nat.add_lt_add_left p.2.2.2 _) (bSegStart_add_len_le hq2_1 (eIdx r).2.2)⟩)
        inj' := fun ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h => by
          have h0 : a1.1 = a2.1 := by have := congr_arg (fun p => p.1.1) h; dsimp at this; omega
          have h1 : b1.1 = b2.1 := by have := congr_arg (fun p => p.2.1.1) h; dsimp at this; omega
          have h2 : c1.1 = c2.1 := by have := congr_arg (fun p => p.2.2.1) h; dsimp at this; omega
          exact Prod.ext (Fin.ext h0) (Prod.ext (Fin.ext h1) (Fin.ext h2)) }
  let B : ∀ r : Fin m, Fin (n r) ↪ FerroPermCmp.BoxPt s0 s1 s2 := fun r =>
    ⟨fun i => embPt r (eBox r i), (embPt r).injective.comp (eBox r).injective⟩
  have hdisj : ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ → ∀ i j, B r₁ i ≠ B r₂ j := by
    intro r₁ r₂ hne i j heq
    have hne_idx : eIdx r₁ ≠ eIdx r₂ := fun h => hne (eIdx.injective h)
    have hc0 : bSegStart s0 q0 (eIdx r₁).1 + (eBox r₁ i).1.1 = bSegStart s0 q0 (eIdx r₂).1 + (eBox r₂ j).1.1 :=
      congr_arg (fun p => p.1.1) heq
    have hc1 : bSegStart s1 q1 (eIdx r₁).2.1 + (eBox r₁ i).2.1.1 = bSegStart s1 q1 (eIdx r₂).2.1 + (eBox r₂ j).2.1.1 :=
      congr_arg (fun p => p.2.1.1) heq
    have hc2 : bSegStart s2 q2 (eIdx r₁).2.2 + (eBox r₁ i).2.2.1 = bSegStart s2 q2 (eIdx r₂).2.2 + (eBox r₂ j).2.2.1 :=
      congr_arg (fun p => p.2.2.1) heq
    have he0 : (eIdx r₁).1 = (eIdx r₂).1 := by by_contra h; exact bSeg_disjoint h _ _ hc0
    have he1 : (eIdx r₁).2.1 = (eIdx r₂).2.1 := by by_contra h; exact bSeg_disjoint h _ _ hc1
    have he2 : (eIdx r₁).2.2 = (eIdx r₂).2.2 := by by_contra h; exact bSeg_disjoint h _ _ hc2
    exact hne_idx (Prod.ext he0 (Prod.ext he1 he2))
  have hcov : ∀ x : FerroPermCmp.BoxPt s0 s1 s2, ∃ r : Fin m, ∃ i : Fin (n r), B r i = x := by
    intro ⟨x0, x1, x2⟩
    obtain ⟨t0, a0, ha0⟩ := bSeg_cover hq0_1 hq0_s x0.1 x0.2
    obtain ⟨t1, a1, ha1⟩ := bSeg_cover hq1_1 hq1_s x1.1 x1.2
    obtain ⟨t2, a2, ha2⟩ := bSeg_cover hq2_1 hq2_s x2.1 x2.2
    let r : Fin m := eIdx.symm (t0, t1, t2)
    have hr : eIdx r = (t0, t1, t2) := eIdx.apply_symm_apply _
    let p : FerroPermCmp.BoxPt (l0 r) (l1 r) (l2 r) :=
      (⟨a0.1, by simpa [l0, hr] using a0.2⟩,
       ⟨a1.1, by simpa [l1, hr] using a1.2⟩,
       ⟨a2.1, by simpa [l2, hr] using a2.2⟩)
    refine ⟨r, (eBox r).symm p, ?_⟩
    dsimp only [B, Function.Embedding.coeFn_mk]
    rw [(eBox r).apply_symm_apply p]
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · simpa [embPt, p, hr] using ha0
    · simpa [embPt, p, hr] using ha1
    · simpa [embPt, p, hr] using ha2
  let A_full := FerroPermCmp.wordAction (FerroPermCmp.BoxPt s0 s1 s2) N
  let E_box : Fin m → ℝ := fun r => openBoxEnergy (restrictPermAction (embPt r) A_full) v.ofLp
  have hE_box : ∀ r : Fin m,
      ∑ i : Fin (n r), ∑ j : Fin (n r), FerroPermCmp.hForm A_full (B r i) (B r j) v.ofLp ≤
        (3 * (L : ℝ) ^ 2) * (n r : ℝ) * E_box r := by
    intro r
    have hrew : ∑ i : Fin (n r), ∑ j : Fin (n r), FerroPermCmp.hForm A_full (B r i) (B r j) v.ofLp =
        ∑ p₁ : FerroPermCmp.BoxPt (l0 r) (l1 r) (l2 r),
        ∑ p₂ : FerroPermCmp.BoxPt (l0 r) (l1 r) (l2 r),
          FerroPermCmp.hForm (restrictPermAction (embPt r) A_full) p₁ p₂ v.ofLp := by
      refine Fintype.sum_equiv (eBox r) _ _ fun i => ?_
      refine Fintype.sum_equiv (eBox r) _ _ fun j => ?_
      exact (hForm_restrictPermAction (embPt r) A_full _ _ v.ofLp).symm
    rw [hrew]
    exact openBox_complete_bound (restrictPermAction (embPt r) A_full) (hl0_le r) (hl1_le r) (hl2_le r) v.ofLp
  have hsum_E : ∑ r : Fin m, E_box r ≤ openBoxEnergy A_full v.ofLp := by
    let mapEdge : (Σ r : Fin m, BoxEdge (l0 r) (l1 r) (l2 r)) → BoxEdge s0 s1 s2 :=
      fun ⟨r, e⟩ =>
        ⟨(embPt r e.1.1, e.1.2),
         ⟨fun h0 => by
            have := e.2.1 h0
            have hle := bSegStart_add_len_le (R := s0) hq0_1 (eIdx r).1
            change bSegStart s0 q0 (eIdx r).1 + e.1.1.1.1 + 1 < s0
            dsimp [l0] at this; omega,
          fun h1 => by
            have := e.2.2.1 h1
            have hle := bSegStart_add_len_le (R := s1) hq1_1 (eIdx r).2.1
            change bSegStart s1 q1 (eIdx r).2.1 + e.1.1.2.1.1 + 1 < s1
            dsimp [l1] at this; omega,
          fun h2 => by
            have := e.2.2.2 h2
            have hle := bSegStart_add_len_le (R := s2) hq2_1 (eIdx r).2.2
            change bSegStart s2 q2 (eIdx r).2.2 + e.1.1.2.2.1 + 1 < s2
            dsimp [l2] at this; omega⟩⟩
    have hmap_inj : Function.Injective mapEdge := by
      rintro ⟨r₁, e₁⟩ ⟨r₂, e₂⟩ h
      have hp : embPt r₁ e₁.1.1 = embPt r₂ e₂.1.1 := congr_arg (fun x : BoxEdge s0 s1 s2 => x.1.1) h
      have hd : e₁.1.2 = e₂.1.2 := congr_arg (fun x : BoxEdge s0 s1 s2 => x.1.2) h
      have hr : r₁ = r₂ := by
        by_contra hne
        have h1 : B r₁ ((eBox r₁).symm e₁.1.1) = embPt r₁ e₁.1.1 := by
          simp [B, (eBox r₁).apply_symm_apply]
        have h2 : B r₂ ((eBox r₂).symm e₂.1.1) = embPt r₂ e₂.1.1 := by
          simp [B, (eBox r₂).apply_symm_apply]
        exact hdisj r₁ r₂ hne _ _ (h1.trans (hp.trans h2.symm))
      subst hr
      have hp' : e₁.1.1 = e₂.1.1 := (embPt r₁).injective hp
      have he : e₁ = e₂ := Subtype.ext (Prod.ext hp' hd)
      subst he; rfl
    have hmap_val : ∀ (r : Fin m) (e : BoxEdge (l0 r) (l1 r) (l2 r)),
        FerroPermCmp.hForm (restrictPermAction (embPt r) A_full) (boxEdgeEnds e).1 (boxEdgeEnds e).2 v.ofLp =
        FerroPermCmp.hForm A_full (boxEdgeEnds (mapEdge ⟨r, e⟩)).1 (boxEdgeEnds (mapEdge ⟨r, e⟩)).2 v.ofLp := by
      intro r e
      rw [hForm_restrictPermAction]
      congr 1
      · dsimp only [boxEdgeEnds, mapEdge]; split_ifs <;> rfl
      · dsimp only [boxEdgeEnds, mapEdge]
        by_cases h0 : e.1.2 = 0
        · simp only [h0, ↓reduceDIte]
          exact Prod.ext (Fin.ext (Nat.add_assoc _ _ _).symm) (Prod.ext rfl rfl)
        · by_cases h1 : e.1.2 = 1
          · simp only [h0, h1, ↓reduceDIte]
            exact Prod.ext rfl (Prod.ext (Fin.ext (Nat.add_assoc _ _ _).symm) rfl)
          · simp only [h0, h1, ↓reduceDIte]
            exact Prod.ext rfl (Prod.ext rfl (Fin.ext (Nat.add_assoc _ _ _).symm))
    have hlhs : ∑ r : Fin m, E_box r =
        ∑ p : (Σ r : Fin m, BoxEdge (l0 r) (l1 r) (l2 r)),
          FerroPermCmp.hForm A_full (boxEdgeEnds (mapEdge p)).1 (boxEdgeEnds (mapEdge p)).2 v.ofLp := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun e _ => hmap_val r e
    rw [hlhs, ← Finset.sum_image (f := fun e : BoxEdge s0 s1 s2 =>
      FerroPermCmp.hForm A_full (boxEdgeEnds e).1 (boxEdgeEnds e).2 v.ofLp) (fun p₁ _ p₂ _ h => hmap_inj h)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => FerroPermCmp.hForm_nonneg _ _ _ _
  obtain ⟨S, w, hw_ne, hw_top, hw_sym, hS_bd⟩ :=
    FerroPermCmp.block_sym_decomp N n hn B hdisj hv_top hv_ne (3 * (L : ℝ) ^ 2) E_box hE_box
  have htail_m := FerroPermCmp.topVec_tail_le_exceptional n B hdisj hcov S hw_ne hw_top hw_sym
  have hsub : Finset.univ.filter (fun a : Fin N => q ^ 3 ≤ a.1) ⊆
      Finset.univ.filter (fun a : Fin N => m ≤ a.1) := by
    intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; omega
  have htail_q : (∑ a ∈ Finset.univ.filter (fun a : Fin N => q ^ 3 ≤ a.1), nu a) ≤
      ∑ r : Fin m, (S r).card :=
    (Finset.sum_le_sum_of_subset hsub).trans htail_m
  have htail_qR : ((∑ a ∈ Finset.univ.filter (fun a : Fin N => q ^ 3 ≤ a.1), nu a : ℕ) : ℝ) * ‖v‖ ^ 2 ≤
      ((∑ r : Fin m, (S r).card : ℕ) : ℝ) * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast htail_q) (sq_nonneg _)
  have hE_comb : 4 * (3 * (L : ℝ) ^ 2) * ∑ r : Fin m, E_box r ≤
      12 * (L : ℝ) ^ 2 * openBoxEnergy A_full v.ofLp := by
    have h1 := mul_le_mul_of_nonneg_left hsum_E (by positivity : (0 : ℝ) ≤ 12 * (L : ℝ) ^ 2)
    linarith
  exact (htail_qR.trans hS_bd).trans hE_comb

/-- Weight tail regularity predicate `GoodWeight s nu`. -/
def GoodWeight {n : ℕ} (s : ℝ) (nu : Fin n → ℕ) : Prop :=
  (∑ a : Fin n, nu a = n) ∧
  Antitone nu ∧
  (∀ hn : 0 < n, ((n - nu ⟨0, hn⟩ : ℕ) : ℝ) ≤ 12 * s) ∧
  (∀ b : ℕ, 1 ≤ b →
    ((∑ a ∈ Finset.univ.filter (fun a : Fin n => b ≤ a.1), nu a : ℕ) : ℝ) ≤
      192 * s * (b : ℝ) ^ (-(2 : ℝ) / 3))

/-- Any nonzero real top vector on `BoxPt s0 s1 s2` with energy `≤ (s / r^2) * ‖v‖^2`
and antitone weight `nu` satisfies `GoodWeight s nu`. -/
theorem openBox_topVec_goodWeight {s0 s1 s2 : ℕ}
    (hs0 : 1 ≤ s0) (hs1 : 1 ≤ s1) (hs2 : 1 ≤ s2)
    {v : FerroPermCmp.ESpace (FerroPermCmp.Word (FerroPermCmp.BoxPt s0 s1 s2) (s0 * s1 * s2))}
    {nu : Fin (s0 * s1 * s2) → ℕ}
    (hv_top : FerroPermCmp.IsTopVec (FerroPermCmp.BoxPt s0 s1 s2) (s0 * s1 * s2) v nu)
    (hv_ne : v ≠ 0) (hanti : Antitone nu) {s : ℝ} (hs : 0 ≤ s)
    (hE : openBoxEnergy (FerroPermCmp.wordAction (FerroPermCmp.BoxPt s0 s1 s2) (s0 * s1 * s2)) v.ofLp ≤
      (s / ((boxSide s0 s1 s2 : ℝ) ^ 2)) * ‖v‖ ^ 2) :
    GoodWeight s nu := by
  let R := boxSide s0 s1 s2
  let N := s0 * s1 * s2
  have hR1 : 1 ≤ R := le_trans hs0 (le_max_left _ _)
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  have hsum_nu : ∑ a : Fin N, nu a = N := by
    have hex : ∃ w : FerroPermCmp.Word (FerroPermCmp.BoxPt s0 s1 s2) N, v.ofLp w ≠ 0 := by
      by_contra h; push Not at h; exact hv_ne (by ext w; exact h w)
    obtain ⟨w, hw⟩ := hex
    have hcc : FerroPermCmp.colorCount w = nu := by by_contra h; exact hw (hv_top.1 w h)
    have h1 := FerroPermCmp.sum_colorCount w
    rw [hcc] at h1
    simpa [FerroPermCmp.BoxPt, N, mul_assoc] using h1
  have hR2E : (R : ℝ) ^ 2 * openBoxEnergy (FerroPermCmp.wordAction (FerroPermCmp.BoxPt s0 s1 s2) N) v.ofLp ≤
      s * ‖v‖ ^ 2 := by
    have hmul : (R : ℝ) ^ 2 * openBoxEnergy (FerroPermCmp.wordAction (FerroPermCmp.BoxPt s0 s1 s2) N) v.ofLp ≤
        (R : ℝ) ^ 2 * (s / (R : ℝ) ^ 2 * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hE (sq_nonneg (R : ℝ))
    have hne : (R : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hRpos.ne'
    rw [← mul_assoc, mul_div_cancel₀ _ hne] at hmul
    exact hmul
  refine ⟨hsum_nu, hanti, ?_, ?_⟩
  · intro hN
    have h1 := openBox_topVec_tail_q hs0 hs1 hs2 (q := 1) le_rfl hR1 hv_top hv_ne
    have hfilt : (Finset.univ.filter (fun a : Fin N => 1 ^ 3 ≤ a.1)) = Finset.univ.erase ⟨0, hN⟩ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase, ne_eq,
        Fin.ext_iff, one_pow]
      omega
    have hsub_sum : ∑ a ∈ Finset.univ.erase ⟨0, hN⟩, nu a = N - nu ⟨0, hN⟩ := by
      have htot := Finset.add_sum_erase Finset.univ nu (Finset.mem_univ ⟨0, hN⟩)
      rw [hsum_nu] at htot
      omega
    rw [hfilt, hsub_sum] at h1
    have hdiv1 : (R + 1 - 1) / 1 = R := by omega
    rw [show ((boxSide s0 s1 s2 + 1 - 1) / 1 : ℕ) = R from hdiv1] at h1
    nlinarith
  · intro b hb1
    by_cases hbN : b < N
    · let S := (Finset.Icc 1 R).filter fun t => t ^ 3 ≤ b
      have hSne : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR1⟩, by simpa using hb1⟩⟩
      let q := S.max' hSne
      have hq_mem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq_mem.1).1
      have hqR : q ≤ R := (Finset.mem_Icc.mp hq_mem.1).2
      have hq3_le : q ^ 3 ≤ b := hq_mem.2
      have hb_le_8q3 : b ≤ 8 * q ^ 3 := by
        by_cases hq_lt : q < R
        · have hnot : q + 1 ∉ S := fun h => by have := Finset.le_max' S (q + 1) h; omega
          have hgt : b < (q + 1) ^ 3 := by
            by_contra hle; push Not at hle
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩)
          have hcub : (q + 1) ^ 3 ≤ 8 * q ^ 3 := by
            have hq2 : q + 1 ≤ 2 * q := by omega
            calc (q + 1) ^ 3 ≤ (2 * q) ^ 3 := Nat.pow_le_pow_left hq2 3
              _ = 8 * q ^ 3 := by ring
          omega
        · have hqeq : q = R := by omega
          have hNR3 : N ≤ R ^ 3 := by
            have h0 : s0 ≤ R := le_max_left _ _
            have h1 : s1 ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
            have h2 : s2 ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
            calc s0 * s1 * s2 ≤ R * R * R := Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2
              _ = R ^ 3 := by ring
          rw [hqeq]; omega
      have hsub : Finset.univ.filter (fun a : Fin N => b ≤ a.1) ⊆
          Finset.univ.filter (fun a : Fin N => q ^ 3 ≤ a.1) := fun a ha => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; omega
      have hmono : ((∑ a ∈ Finset.univ.filter (fun a : Fin N => b ≤ a.1), nu a : ℕ) : ℝ) ≤
          ((∑ a ∈ Finset.univ.filter (fun a : Fin N => q ^ 3 ≤ a.1), nu a : ℕ) : ℝ) := by
        exact_mod_cast Finset.sum_le_sum_of_subset hsub
      have hq_bd := openBox_topVec_tail_q hs0 hs1 hs2 hq1 hqR hv_top hv_ne
      have hconst : 12 * (((R + q - 1) / q : ℕ) : ℝ) ^ 2 ≤
          192 * (R : ℝ) ^ 2 * (b : ℝ) ^ (-(2 : ℝ) / 3) := by
        have hL_le : (((R + q - 1) / q : ℕ) : ℝ) * (q : ℝ) ≤ 2 * (R : ℝ) := by
          have hnat : ((R + q - 1) / q) * q ≤ 2 * R := by
            have h1 := Nat.div_mul_le_self (R + q - 1) q; omega
          exact_mod_cast hnat
        have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
        have hL_sq : (((R + q - 1) / q : ℕ) : ℝ) ^ 2 * (q : ℝ) ^ 2 ≤ 4 * (R : ℝ) ^ 2 := by
          have hsq : (((R + q - 1) / q : ℕ) : ℝ) ^ 2 * (q : ℝ) ^ 2 =
              ((((R + q - 1) / q : ℕ) : ℝ) * (q : ℝ)) ^ 2 := by ring
          rw [hsq]
          have hnn : 0 ≤ (((R + q - 1) / q : ℕ) : ℝ) * (q : ℝ) := by positivity
          nlinarith [Nat.cast_nonneg (α := ℝ) R]
        have hb23_le : (b : ℝ) ^ ((2 : ℝ) / 3) ≤ 4 * (q : ℝ) ^ 2 := by
          have h8 : (b : ℝ) ≤ 8 * (q : ℝ) ^ 3 := by exact_mod_cast hb_le_8q3
          have h1 := Real.rpow_le_rpow hb_pos.le h8 (by norm_num : (0 : ℝ) ≤ 2 / 3)
          have h8_eq : (8 * (q : ℝ) ^ 3) ^ ((2 : ℝ) / 3) = 4 * (q : ℝ) ^ 2 := by
            have h8p : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
            rw [h8p, ← mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num; ring
          linarith
        have hmul : 12 * (((R + q - 1) / q : ℕ) : ℝ) ^ 2 * (b : ℝ) ^ ((2 : ℝ) / 3) ≤
            192 * (R : ℝ) ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hb23_le (by positivity : 0 ≤ 12 * (((R + q - 1) / q : ℕ) : ℝ) ^ 2)
          nlinarith
        have hb23_pos : 0 < (b : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hb_pos _
        have hneg : (b : ℝ) ^ (-(2 : ℝ) / 3) = ((b : ℝ) ^ ((2 : ℝ) / 3))⁻¹ := by
          rw [← Real.rpow_neg hb_pos.le]; congr 1; ring
        rw [hneg, ← div_eq_mul_inv, le_div_iff₀ hb23_pos]
        linarith
      have hE_nn := openBoxEnergy_nonneg (FerroPermCmp.wordAction (FerroPermCmp.BoxPt s0 s1 s2) N) v.ofLp
      have hstep1 : ((∑ a ∈ Finset.univ.filter (fun a : Fin N => b ≤ a.1), nu a : ℕ) : ℝ) * ‖v‖ ^ 2 ≤
          192 * (R : ℝ) ^ 2 * (b : ℝ) ^ (-(2 : ℝ) / 3) *
            openBoxEnergy (FerroPermCmp.wordAction (FerroPermCmp.BoxPt s0 s1 s2) N) v.ofLp :=
        (mul_le_mul_of_nonneg_right hmono (sq_nonneg _)).trans
          (hq_bd.trans (mul_le_mul_of_nonneg_right hconst hE_nn))
      have hstep2 : 192 * (R : ℝ) ^ 2 * (b : ℝ) ^ (-(2 : ℝ) / 3) *
          openBoxEnergy (FerroPermCmp.wordAction (FerroPermCmp.BoxPt s0 s1 s2) N) v.ofLp ≤
          (192 * s * (b : ℝ) ^ (-(2 : ℝ) / 3)) * ‖v‖ ^ 2 := by
        have hfac : 192 * (R : ℝ) ^ 2 * (b : ℝ) ^ (-(2 : ℝ) / 3) *
            openBoxEnergy (FerroPermCmp.wordAction (FerroPermCmp.BoxPt s0 s1 s2) N) v.ofLp =
            (192 * (b : ℝ) ^ (-(2 : ℝ) / 3)) *
              ((R : ℝ) ^ 2 * openBoxEnergy (FerroPermCmp.wordAction (FerroPermCmp.BoxPt s0 s1 s2) N) v.ofLp) := by ring
        rw [hfac]
        have hbnn : 0 ≤ 192 * (b : ℝ) ^ (-(2 : ℝ) / 3) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hR2E hbnn]
      exact le_of_mul_le_mul_right (hstep1.trans hstep2) hv_pos
    · have hemp : Finset.univ.filter (fun a : Fin N => b ≤ a.1) = ∅ := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        have := a.2; omega
      rw [hemp, Finset.sum_empty, Nat.cast_zero]
      positivity

/-- Support size bound: any `GoodWeight s nu` (with `s ≥ 0`) has at most `49 * (1 + s)^(3/5)` nonzero entries. -/
lemma goodWeight_support_le {n : ℕ} {s : ℝ} (hs : 0 ≤ s) {nu : Fin n → ℕ} (hnu : GoodWeight s nu) :
    ((Finset.univ.filter fun a : Fin n => 0 < nu a).card : ℝ) ≤ 49 * (1 + s) ^ ((3 : ℝ) / 5) := by
  set h := (Finset.univ.filter fun a : Fin n => 0 < nu a).card
  have h1s : (1 : ℝ) ≤ 1 + s := by linarith
  have hrp_ge1 : (1 : ℝ) ≤ (1 + s) ^ ((3 : ℝ) / 5) := Real.one_le_rpow h1s (by norm_num)
  by_cases hh : h ≤ 1
  · have hhR : (h : ℝ) ≤ 1 := by exact_mod_cast hh
    linarith
  · have hh2 : 2 ≤ h := by omega
    have hlt_h : ∀ a : Fin n, a.1 < h → 0 < nu a := by
      intro a ha
      by_contra h0
      have hnu0 : nu a = 0 := by omega
      have hsub : (Finset.univ.filter fun c : Fin n => 0 < nu c) ⊆
          Finset.univ.filter (fun c : Fin n => c.1 < a.1) := by
        intro c hc
        have hcpos : 0 < nu c := (Finset.mem_filter.mp hc).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hge
        have hle := hnu.2.1 (show a ≤ c from by exact Fin.le_def.mpr (by omega))
        omega
      have hcard_le := Finset.card_le_card hsub
      have hlt_card : (Finset.univ.filter (fun c : Fin n => c.1 < a.1)).card ≤ a.1 := by
        calc _ = ((Finset.range a.1).filter (fun k => k < n)).card := by
              refine Finset.card_bij (fun c _ => c.1)
                (fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_filter.mp hc).2, c.2⟩)
                (fun _ _ _ _ h => Fin.ext h)
                (fun k hk => ⟨⟨k, (Finset.mem_filter.mp hk).2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩, rfl⟩)
          _ ≤ (Finset.range a.1).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = a.1 := Finset.card_range _
      omega
    let b := h / 2
    have hb1 : 1 ≤ b := by dsimp [b]; omega
    have hhn : h ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have hb_le_tail : b ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin n => b ≤ a.1), nu a := by
      let S := Finset.univ.filter fun a : Fin n => b ≤ a.1 ∧ a.1 < h
      have hS_sub : S ⊆ Finset.univ.filter (fun a : Fin n => b ≤ a.1) := fun a ha =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.1⟩
      have hS_card : S.card = h - b := by
        have hbij : S.card = (Finset.Ico b h).card := by
          refine Finset.card_bij (fun a _ => a.1)
            (fun a ha => Finset.mem_Ico.mpr (Finset.mem_filter.mp ha).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun k hk => ⟨⟨k, by have := (Finset.mem_Ico.mp hk).2; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hk⟩, rfl⟩)
        rw [hbij, Nat.card_Ico]
      calc b ≤ h - b := by dsimp [b]; omega
        _ = ∑ _a ∈ S, (1 : ℕ) := by rw [Finset.sum_const, smul_eq_mul, mul_one, hS_card]
        _ ≤ ∑ a ∈ S, nu a := Finset.sum_le_sum fun a ha => hlt_h a (Finset.mem_filter.mp ha).2.2
        _ ≤ _ := Finset.sum_le_sum_of_subset hS_sub
    have htail := hnu.2.2.2 b hb1
    have hbR : (b : ℝ) ≤ 192 * s * (b : ℝ) ^ (-(2 : ℝ) / 3) :=
      le_trans (by exact_mod_cast hb_le_tail) htail
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
    have hb53 : (b : ℝ) ^ ((5 : ℝ) / 3) ≤ 192 * (1 + s) := by
      have hmul := mul_le_mul_of_nonneg_right hbR (Real.rpow_pos_of_pos hb_pos ((2 : ℝ) / 3)).le
      have hl : (b : ℝ) * (b : ℝ) ^ ((2 : ℝ) / 3) = (b : ℝ) ^ ((5 : ℝ) / 3) := by
        nth_rw 1 [← Real.rpow_one (b : ℝ)]
        rw [← Real.rpow_add hb_pos]; congr 1; norm_num
      have hr : 192 * s * (b : ℝ) ^ (-(2 : ℝ) / 3) * (b : ℝ) ^ ((2 : ℝ) / 3) = 192 * s := by
        rw [mul_assoc, ← Real.rpow_add hb_pos]; norm_num
      rw [hl, hr] at hmul; linarith
    have hb_bd : (b : ℝ) ≤ 24 * (1 + s) ^ ((3 : ℝ) / 5) := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hb_pos.le _) hb53 (by norm_num : (0 : ℝ) ≤ 3 / 5)
      rw [← Real.rpow_mul hb_pos.le, show ((5 : ℝ) / 3) * ((3 : ℝ) / 5) = 1 by norm_num,
        Real.rpow_one, Real.mul_rpow (by norm_num) (by linarith)] at hpow
      have h192 : (192 : ℝ) ^ ((3 : ℝ) / 5) ≤ 24 := by
        have h1 : ((192 : ℝ) ^ ((3 : ℝ) / 5)) ^ (5 : ℕ) ≤ (24 : ℝ) ^ (5 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h1
      exact hpow.trans (mul_le_mul_of_nonneg_right h192 (by positivity))
    have hh_le : (h : ℝ) ≤ 2 * (b : ℝ) + 1 := by exact_mod_cast (by dsimp [b]; omega : h ≤ 2 * b + 1)
    linarith

lemma goodWeight_eq_zero_of_ge_support {n : ℕ} {s : ℝ} {nu : Fin n → ℕ}
    (hnu : GoodWeight s nu) {a : Fin n}
    (ha : (Finset.univ.filter fun c : Fin n => 0 < nu c).card ≤ a.1) :
    nu a = 0 := by
  by_contra hne
  have hpos : 0 < nu a := Nat.pos_of_ne_zero hne
  have hsub : Finset.univ.filter (fun c : Fin n => c.1 ≤ a.1) ⊆
      Finset.univ.filter (fun c : Fin n => 0 < nu c) := by
    intro c hc
    have hle := hnu.2.1 (Fin.le_def.mpr (Finset.mem_filter.mp hc).2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hpos hle⟩
  have hcard1 : (Finset.univ.filter (fun c : Fin n => c.1 ≤ a.1)).card = a.1 + 1 := by
    have hbij : (Finset.univ.filter (fun c : Fin n => c.1 ≤ a.1)).card = (Finset.range (a.1 + 1)).card := by
      refine Finset.card_bij (fun c _ => c.1)
        (fun c hc => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hc).2))
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, by have := Finset.mem_range.mp hk; have := a.2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ (Finset.mem_range.mp hk)⟩, rfl⟩)
    rw [hbij, Finset.card_range]
  have := Finset.card_le_card hsub
  omega

/-! ### Elementary composition counting and (Fn2)-(Fn3) bounds -/

/-- Number of nonnegative integer vectors `x : Fin K → Fin (M + 1)` with `∑ i, x i ≤ M`
is at most `(K + 1) ^ M`. -/
lemma card_sum_le_bound (K M : ℕ) :
    (Finset.univ.filter fun x : Fin K → Fin (M + 1) => ∑ i : Fin K, (x i).1 ≤ M).card ≤
      (K + 1) ^ M := by
  let S := Finset.univ.filter fun x : Fin K → Fin (M + 1) => ∑ i : Fin K, (x i).1 ≤ M
  let toCount : (Fin M → Option (Fin K)) → (Fin K → Fin (M + 1)) := fun f i =>
    ⟨(Finset.univ.filter fun j : Fin M => f j = some i).card,
      Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin M))⟩
  have hsurj : ∀ x ∈ S, ∃ f : Fin M → Option (Fin K), toCount f = x := by
    intro x hx
    have hsum : ∑ i : Fin K, (x i).1 ≤ M := (Finset.mem_filter.mp hx).2
    let pref : ℕ → ℕ := fun r => ∑ i ∈ Finset.univ.filter (fun i : Fin K => i.1 < r), (x i).1
    have hpref_step : ∀ i : Fin K, pref (i.1 + 1) = pref i.1 + (x i).1 := fun i => by
      dsimp only [pref]
      have hfilt : Finset.univ.filter (fun c : Fin K => c.1 < i.1 + 1) =
          insert i (Finset.univ.filter fun c : Fin K => c.1 < i.1) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : i ∉ Finset.univ.filter (fun c : Fin K => c.1 < i.1) := by simp
      rw [hfilt, Finset.sum_insert hnot, add_comm]
    have hpref_mono : ∀ r₁ r₂ : ℕ, r₁ ≤ r₂ → pref r₁ ≤ pref r₂ := fun r₁ r₂ h =>
      Finset.sum_le_sum_of_subset fun c hc => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hc).2 h⟩
    have hpref_K : pref K = ∑ i : Fin K, (x i).1 := by
      dsimp only [pref]
      have hfilt : Finset.univ.filter (fun i : Fin K => i.1 < K) = Finset.univ := by
        ext i; simp [i.2]
      rw [hfilt]
    let f : Fin M → Option (Fin K) := fun j =>
      if h : ∃ i : Fin K, pref i.1 ≤ j.1 ∧ j.1 < pref (i.1 + 1) then some (Classical.choose h) else none
    have hf_iff : ∀ (j : Fin M) (i : Fin K), f j = some i ↔ pref i.1 ≤ j.1 ∧ j.1 < pref (i.1 + 1) := by
      intro j i
      constructor
      · intro hf
        dsimp only [f] at hf
        by_cases h : ∃ i : Fin K, pref i.1 ≤ j.1 ∧ j.1 < pref (i.1 + 1)
        · rw [dif_pos h] at hf
          have heq : Classical.choose h = i := Option.some.inj hf
          rw [← heq]; exact Classical.choose_spec h
        · rw [dif_neg h] at hf; cases hf
      · intro hi
        have h : ∃ c : Fin K, pref c.1 ≤ j.1 ∧ j.1 < pref (c.1 + 1) := ⟨i, hi⟩
        dsimp only [f]; rw [dif_pos h]
        congr 1
        set c := Classical.choose h
        have hc : pref c.1 ≤ j.1 ∧ j.1 < pref (c.1 + 1) := Classical.choose_spec h
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have := hpref_mono (c.1 + 1) i.1 hlt; omega
        · have := hpref_mono (i.1 + 1) c.1 hgt; omega
    refine ⟨f, funext fun i => Fin.ext ?_⟩
    change (Finset.univ.filter fun j : Fin M => f j = some i).card = (x i).1
    have hbij : (Finset.univ.filter fun j : Fin M => f j = some i).card =
        (Finset.Ico (pref i.1) (pref (i.1 + 1))).card := by
      refine Finset.card_bij (fun j _ => j.1)
        (fun j hj => Finset.mem_Ico.mpr ((hf_iff j i).mp (Finset.mem_filter.mp hj).2))
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ?_)
      have hk_lt : k < M := by
        have h1 := (Finset.mem_Ico.mp hk).2
        have h2 := hpref_mono (i.1 + 1) K i.2
        omega
      refine ⟨⟨k, hk_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf_iff ⟨k, hk_lt⟩ i).mpr (Finset.mem_Ico.mp hk)⟩, rfl⟩
    rw [hbij, Nat.card_Ico, hpref_step i]; omega
  have hsub : S ⊆ Finset.univ.image toCount := fun x hx => by
    obtain ⟨f, hf⟩ := hsurj x hx
    exact Finset.mem_image.mpr ⟨f, Finset.mem_univ f, hf⟩
  calc S.card ≤ (Finset.univ.image toCount).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin M → Option (Fin K))).card := Finset.card_image_le
    _ = (K + 1) ^ M := by simp [Fintype.card_option]

private lemma one_le_two_mul_log_two : (1 : ℝ) ≤ 2 * Real.log 2 := by
  have h1 : Real.exp 1 < 4 := by
    have := Real.exp_one_lt_d9
    linarith
  have h2 : (1 : ℝ) ≤ Real.log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]; exact h1.le
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  linarith

/-- Block contingency table of a pair of words `(w₁, w₂)` under a partition `P : X → Fin q`. -/
def wordTab {X : Type*} [Fintype X] {q n : ℕ} (P : X → Fin q)
    (w₁ w₂ : FerroPermCmp.Word X n) : Fin q × Fin n × Fin n → ℕ :=
  fun t => (Finset.univ.filter fun x : X => P x = t.1 ∧ w₁ x = t.2.1 ∧ w₂ x = t.2.2).card

/-- Finite set of all contingency tables attained by pairs of `nu`-words under partition `P`. -/
def tabSet {X : Type*} [Fintype X] {q n : ℕ} (P : X → Fin q) (nu : Fin n → ℕ) :
    Finset (Fin q × Fin n × Fin n → ℕ) :=
  (Finset.univ.filter fun p : FerroPermCmp.Word X n × FerroPermCmp.Word X n =>
    FerroPermCmp.colorCount p.1 = nu ∧ FerroPermCmp.colorCount p.2 = nu).image
      (fun p => wordTab P p.1 p.2)

set_option maxHeartbeats 800000 in
/-- `(Fn2)` contingency-table cardinality bound for any partition into `q ≥ 1` blocks. -/
theorem fn2_tabCard_bound {X : Type*} [Fintype X] {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n)
    (hcard : Fintype.card X = n) (P : X → Fin q) {s : ℝ} (hs : 0 ≤ s)
    {nu : Fin n → ℕ} (hnu : GoodWeight s nu) :
    ((tabSet P nu).card : ℝ) ≤
      Real.exp ((20 * (q : ℝ) + 768 * (Real.log (2402 * (q : ℝ)) + 1)) *
        (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s)) := by
  have hn0 : 0 < n := hn
  set z0 : Fin n := ⟨0, hn0⟩
  set p := n - nu z0
  have hp_le : (p : ℝ) ≤ 12 * s := hnu.2.2.1 hn0
  set h := (Finset.univ.filter fun a : Fin n => 0 < nu a).card
  have hh_le : (h : ℝ) ≤ 49 * (1 + s) ^ ((3 : ℝ) / 5) := goodWeight_support_le hs hnu
  set b := Nat.floor ((1 + s) ^ ((3 : ℝ) / 8)) + 1
  have hb1 : 1 ≤ b := Nat.succ_pos _
  have hb_gt : (1 + s) ^ ((3 : ℝ) / 8) < (b : ℝ) := by
    dsimp [b]; push_cast; exact Nat.lt_floor_add_one _
  have hb_le : (b : ℝ) ≤ 2 * (1 + s) ^ ((3 : ℝ) / 8) := by
    have hfl : (Nat.floor ((1 + s) ^ ((3 : ℝ) / 8)) : ℝ) ≤ (1 + s) ^ ((3 : ℝ) / 8) :=
      Nat.floor_le (by positivity)
    have hge1 : (1 : ℝ) ≤ (1 + s) ^ ((3 : ℝ) / 8) := Real.one_le_rpow (by linarith) (by norm_num)
    dsimp [b]; push_cast; linarith
  -- Properties of any `t ∈ tabSet P nu`
  have htab_props : ∀ t ∈ tabSet P nu,
      (∀ r : Fin q, ∑ a : Fin n, ∑ c : Fin n, t (r, a, c) = (Finset.univ.filter fun x : X => P x = r).card) ∧
      (∀ a : Fin n, ∑ r : Fin q, ∑ c : Fin n, t (r, a, c) = nu a) ∧
      (∀ c : Fin n, ∑ r : Fin q, ∑ a : Fin n, t (r, a, c) = nu c) ∧
      (∀ (r : Fin q) (a c : Fin n), h ≤ a.1 ∨ h ≤ c.1 → t (r, a, c) = 0) ∧
      (∀ (r : Fin q) (a c : Fin n), (a ≠ z0 ∨ c ≠ z0) → t (r, a, c) ≤ p) := by
    intro t ht
    obtain ⟨⟨w₁, w₂⟩, hw_mem, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hw₁, hw₂⟩ := (Finset.mem_filter.mp hw_mem).2
    have hrow : ∀ r : Fin q, ∑ a : Fin n, ∑ c : Fin n, wordTab P w₁ w₂ (r, a, c) =
        (Finset.univ.filter fun x : X => P x = r).card := by
      intro r
      rw [← Fintype.sum_prod_type (fun p : Fin n × Fin n => wordTab P w₁ w₂ (r, p.1, p.2))]
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter fun x : X => P x = r)
        (t := (Finset.univ : Finset (Fin n × Fin n)))
        (f := fun x : X => (w₁ x, w₂ x)) (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      refine Finset.sum_congr rfl fun ⟨a, c⟩ _ => ?_
      unfold wordTab
      congr 1; ext x; simp [and_assoc]
    have hm1 : ∀ a : Fin n, ∑ r : Fin q, ∑ c : Fin n, wordTab P w₁ w₂ (r, a, c) = nu a := by
      intro a
      rw [← Fintype.sum_prod_type (fun p : Fin q × Fin n => wordTab P w₁ w₂ (p.1, a, p.2)),
        ← congr_fun hw₁ a]
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter fun x : X => w₁ x = a)
        (t := (Finset.univ : Finset (Fin q × Fin n)))
        (f := fun x : X => (P x, w₂ x)) (fun _ _ => Finset.mem_univ _)
      rw [FerroPermCmp.colorCount, hfib]
      refine Finset.sum_congr rfl fun ⟨r, c⟩ _ => ?_
      unfold wordTab
      congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]; tauto
    have hm2 : ∀ c : Fin n, ∑ r : Fin q, ∑ a : Fin n, wordTab P w₁ w₂ (r, a, c) = nu c := by
      intro c
      rw [← Fintype.sum_prod_type (fun p : Fin q × Fin n => wordTab P w₁ w₂ (p.1, p.2, c)),
        ← congr_fun hw₂ c]
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter fun x : X => w₂ x = c)
        (t := (Finset.univ : Finset (Fin q × Fin n)))
        (f := fun x : X => (P x, w₁ x)) (fun _ _ => Finset.mem_univ _)
      rw [FerroPermCmp.colorCount, hfib]
      refine Finset.sum_congr rfl fun ⟨r, a⟩ _ => ?_
      unfold wordTab
      congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]; tauto
    have hzero : ∀ (r : Fin q) (a c : Fin n), h ≤ a.1 ∨ h ≤ c.1 → wordTab P w₁ w₂ (r, a, c) = 0 := by
      intro r a c hor
      rcases hor with ha | hc
      · have hle : wordTab P w₁ w₂ (r, a, c) ≤ nu a := by
          rw [← hm1 a]
          exact le_trans
            (Finset.single_le_sum (f := fun c' => wordTab P w₁ w₂ (r, a, c'))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ c))
            (Finset.single_le_sum (f := fun r' => ∑ c', wordTab P w₁ w₂ (r', a, c'))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
        have h0 := goodWeight_eq_zero_of_ge_support hnu ha; omega
      · have hle : wordTab P w₁ w₂ (r, a, c) ≤ nu c := by
          rw [← hm2 c]
          exact le_trans
            (Finset.single_le_sum (f := fun a' => wordTab P w₁ w₂ (r, a', c))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
            (Finset.single_le_sum (f := fun r' => ∑ a', wordTab P w₁ w₂ (r', a', c))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
        have h0 := goodWeight_eq_zero_of_ge_support hnu hc; omega
    have hlep : ∀ (r : Fin q) (a c : Fin n), (a ≠ z0 ∨ c ≠ z0) → wordTab P w₁ w₂ (r, a, c) ≤ p := by
      intro r a c hor
      have hnu_le_p : ∀ d : Fin n, d ≠ z0 → nu d ≤ p := fun d hd => by
        have h1 := Finset.add_sum_erase Finset.univ nu (Finset.mem_univ z0)
        have h2 : nu d ≤ ∑ e ∈ Finset.univ.erase z0, nu e :=
          Finset.single_le_sum (f := nu) (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hd, Finset.mem_univ _⟩)
        have h3 := hnu.1
        omega
      rcases hor with ha | hc
      · have h1 : wordTab P w₁ w₂ (r, a, c) ≤ nu a := by
          rw [← hm1 a]
          exact le_trans
            (Finset.single_le_sum (f := fun c' => wordTab P w₁ w₂ (r, a, c'))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ c))
            (Finset.single_le_sum (f := fun r' => ∑ c', wordTab P w₁ w₂ (r', a, c'))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
        exact h1.trans (hnu_le_p a ha)
      · have h1 : wordTab P w₁ w₂ (r, a, c) ≤ nu c := by
          rw [← hm2 c]
          exact le_trans
            (Finset.single_le_sum (f := fun a' => wordTab P w₁ w₂ (r, a', c))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
            (Finset.single_le_sum (f := fun r' => ∑ a', wordTab P w₁ w₂ (r', a', c))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
        exact h1.trans (hnu_le_p c hc)
    exact ⟨hrow, hm1, hm2, hzero, hlep⟩
  -- Split active indices `(r, a, c)` into Core (`a < b ∧ c < b ∧ (a, c) ≠ (0, 0)`)
  -- and Tail (`a < h ∧ c < h ∧ (b ≤ a ∨ b ≤ c)`)
  let CoreIdx := Finset.univ.filter fun u : Fin q × Fin n × Fin n =>
    u.2.1.1 < b ∧ u.2.2.1 < b ∧ (u.2.1 ≠ z0 ∨ u.2.2 ≠ z0)
  let TailIdx := Finset.univ.filter fun u : Fin q × Fin n × Fin n =>
    u.2.1.1 < h ∧ u.2.2.1 < h ∧ (b ≤ u.2.1.1 ∨ b ≤ u.2.2.1)
  let M : ℕ := Nat.floor (384 * (1 + s) ^ ((3 : ℝ) / 4))
  have htail_sum : ∀ t ∈ tabSet P nu, ∑ u ∈ TailIdx, t u ≤ M := by
    intro t ht
    have hp := htab_props t ht
    have hle1 : ∑ u ∈ TailIdx, t u ≤
        (∑ a ∈ Finset.univ.filter (fun a : Fin n => b ≤ a.1), nu a) +
        (∑ c ∈ Finset.univ.filter (fun c : Fin n => b ≤ c.1), nu c) := by
      have hsub1 : ∑ u ∈ TailIdx, t u ≤
          ∑ u ∈ Finset.univ.filter (fun u : Fin q × Fin n × Fin n => b ≤ u.2.1.1), t u +
          ∑ u ∈ Finset.univ.filter (fun u : Fin q × Fin n × Fin n => b ≤ u.2.2.1), t u := by
        calc ∑ u ∈ TailIdx, t u
            ≤ ∑ u ∈ (Finset.univ.filter (fun u : Fin q × Fin n × Fin n => b ≤ u.2.1.1)) ∪
                (Finset.univ.filter (fun u : Fin q × Fin n × Fin n => b ≤ u.2.2.1)), t u := by
              refine Finset.sum_le_sum_of_subset fun u hu => ?_
              have := (Finset.mem_filter.mp hu).2.2.2
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              exact this
          _ ≤ _ := by
              have hui := Finset.sum_union_inter
                (s₁ := Finset.univ.filter (fun u : Fin q × Fin n × Fin n => b ≤ u.2.1.1))
                (s₂ := Finset.univ.filter (fun u : Fin q × Fin n × Fin n => b ≤ u.2.2.1)) (f := t)
              omega
      have hs1 : ∑ u ∈ Finset.univ.filter (fun u : Fin q × Fin n × Fin n => b ≤ u.2.1.1), t u =
          ∑ a ∈ Finset.univ.filter (fun a : Fin n => b ≤ a.1), nu a := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        have hswap : ∀ a : Fin n, ∑ r : Fin q, ∑ c : Fin n, (if b ≤ a.1 then t (r, a, c) else 0) =
            if b ≤ a.1 then nu a else 0 := fun a => by
          by_cases ha : b ≤ a.1
          · simp only [ha, ite_true]; exact hp.2.1 a
          · simp [ha]
        simp_rw [hswap, ← Finset.sum_filter]
      have hs2 : ∑ u ∈ Finset.univ.filter (fun u : Fin q × Fin n × Fin n => b ≤ u.2.2.1), t u =
          ∑ c ∈ Finset.univ.filter (fun c : Fin n => b ≤ c.1), nu c := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        have hswap : (∑ r : Fin q, ∑ a : Fin n, ∑ c : Fin n, if b ≤ c.1 then t (r, a, c) else 0) =
            ∑ c : Fin n, ∑ r : Fin q, ∑ a : Fin n, if b ≤ c.1 then t (r, a, c) else 0 := by
          calc _ = ∑ r : Fin q, ∑ c : Fin n, ∑ a : Fin n, if b ≤ c.1 then t (r, a, c) else 0 :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
        rw [hswap]
        have hinner : ∀ c : Fin n, ∑ r : Fin q, ∑ a : Fin n, (if b ≤ c.1 then t (r, a, c) else 0) =
            if b ≤ c.1 then nu c else 0 := fun c => by
          by_cases hc : b ≤ c.1
          · simp only [hc, ite_true]; exact hp.2.2.1 c
          · simp [hc]
        simp_rw [hinner, ← Finset.sum_filter]
      rw [hs1, hs2] at hsub1
      exact hsub1
    have htail_bd := hnu.2.2.2 b hb1
    have hb23 : (b : ℝ) ^ (-(2 : ℝ) / 3) ≤ (1 + s) ^ (-(1 : ℝ) / 4) := by
      have h1 : ((1 + s) ^ ((3 : ℝ) / 8)) ^ ((2 : ℝ) / 3) ≤ (b : ℝ) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) hb_gt.le (by norm_num)
      rw [← Real.rpow_mul (by linarith), show ((3 : ℝ) / 8) * ((2 : ℝ) / 3) = (1 : ℝ) / 4 by norm_num] at h1
      have hpos1 : 0 < (1 + s) ^ ((1 : ℝ) / 4) := by positivity
      have hinv := inv_anti₀ hpos1 h1
      rw [← Real.rpow_neg (Nat.cast_nonneg b), ← Real.rpow_neg (by linarith)] at hinv
      simpa [neg_div] using hinv
    have hsum_R : ((∑ u ∈ TailIdx, t u : ℕ) : ℝ) ≤ 384 * (1 + s) ^ ((3 : ℝ) / 4) := by
      have h1 : ((∑ u ∈ TailIdx, t u : ℕ) : ℝ) ≤
          2 * ((∑ a ∈ Finset.univ.filter (fun a : Fin n => b ≤ a.1), nu a : ℕ) : ℝ) := by
        have hcast : ((∑ u ∈ TailIdx, t u : ℕ) : ℝ) ≤
            (((∑ a ∈ Finset.univ.filter (fun a : Fin n => b ≤ a.1), nu a) +
              (∑ c ∈ Finset.univ.filter (fun c : Fin n => b ≤ c.1), nu c) : ℕ) : ℝ) := by
          exact_mod_cast hle1
        rw [Nat.cast_add] at hcast; linarith
      have h2 : 2 * (192 * s * (b : ℝ) ^ (-(2 : ℝ) / 3)) ≤ 384 * (1 + s) ^ ((3 : ℝ) / 4) := by
        have hstep1 : 2 * (192 * s * (b : ℝ) ^ (-(2 : ℝ) / 3)) ≤
            384 * (1 + s) * (1 + s) ^ (-(1 : ℝ) / 4) := by
          have hs_le : s ≤ 1 + s := by linarith
          have hb_nn : 0 ≤ (b : ℝ) ^ (-(2 : ℝ) / 3) := by positivity
          calc 2 * (192 * s * (b : ℝ) ^ (-(2 : ℝ) / 3))
              = 384 * s * (b : ℝ) ^ (-(2 : ℝ) / 3) := by ring
            _ ≤ 384 * (1 + s) * (b : ℝ) ^ (-(2 : ℝ) / 3) := by nlinarith
            _ ≤ 384 * (1 + s) * (1 + s) ^ (-(1 : ℝ) / 4) :=
                mul_le_mul_of_nonneg_left hb23 (by positivity)
        have hcomb : (1 + s) * (1 + s) ^ (-(1 : ℝ) / 4) = (1 + s) ^ ((3 : ℝ) / 4) := by
          nth_rw 1 [← Real.rpow_one (1 + s)]
          rw [← Real.rpow_add (by linarith)]; congr 1; norm_num
        rw [mul_assoc (384 : ℝ), hcomb] at hstep1
        exact hstep1
      linarith [h1, h2, htail_bd]
    exact Nat.le_floor hsum_R
  -- Encode each t in tabSet P nu injectively by its CoreIdx and TailIdx restrictions
  let eT : Fin TailIdx.card ≃ {u // u ∈ TailIdx} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe TailIdx)).symm
  let TailSet := Finset.univ.filter fun x : Fin TailIdx.card → Fin (M + 1) =>
    ∑ i : Fin TailIdx.card, (x i).1 ≤ M
  let CoreSet := (Finset.univ : Finset ({u // u ∈ CoreIdx} → Fin (p + 1)))
  let enc : (Fin q × Fin n × Fin n → ℕ) →
      ({u // u ∈ CoreIdx} → Fin (p + 1)) × (Fin TailIdx.card → Fin (M + 1)) := fun t =>
    (fun u => if hle : t u.1 ≤ p then ⟨t u.1, Nat.lt_succ_of_le hle⟩ else ⟨0, Nat.succ_pos _⟩,
     fun i => if hle : t (eT i).1 ≤ M then ⟨t (eT i).1, Nat.lt_succ_of_le hle⟩ else ⟨0, Nat.succ_pos _⟩)
  have henc_mem : ∀ t ∈ tabSet P nu, enc t ∈ CoreSet ×ˢ TailSet := by
    intro t ht
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hts := htail_sum t ht
    have hterm : ∀ i : Fin TailIdx.card, ((enc t).2 i).1 = t (eT i).1 := fun i => by
      have hle : t (eT i).1 ≤ M := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (eT i).2).trans hts
      simp [enc, hle]
    simp_rw [hterm]
    rw [Fintype.sum_equiv eT _ (fun u : {u // u ∈ TailIdx} => t u.1) (fun _ => rfl),
      Finset.univ_eq_attach, Finset.sum_attach TailIdx t]
    exact hts
  have henc_inj : Set.InjOn enc (tabSet P nu : Set _) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hp₁ := htab_props t₁ ht₁
    have hp₂ := htab_props t₂ ht₂
    have hts₁ := htail_sum t₁ ht₁
    have hts₂ := htail_sum t₂ ht₂
    have hne00 : ∀ (r : Fin q) (a c : Fin n), (a ≠ z0 ∨ c ≠ z0) → t₁ (r, a, c) = t₂ (r, a, c) := by
      intro r a c hor
      by_cases hhh : a.1 < h ∧ c.1 < h
      · by_cases hbb : a.1 < b ∧ c.1 < b
        · have hmem : (r, a, c) ∈ CoreIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbb.1, hbb.2, hor⟩
          have h1 := congr_arg (fun z => (z.1 ⟨(r, a, c), hmem⟩).1) heq
          have hl1 := hp₁.2.2.2.2 r a c hor
          have hl2 := hp₂.2.2.2.2 r a c hor
          simpa [enc, hl1, hl2] using h1
        · have horb : b ≤ a.1 ∨ b ≤ c.1 := by
            rcases not_and_or.mp hbb with ha | hc
            · left; omega
            · right; omega
          have hmem : (r, a, c) ∈ TailIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhh.1, hhh.2, horb⟩
          have h1 := congr_arg (fun z => (z.2 (eT.symm ⟨(r, a, c), hmem⟩)).1) heq
          have hl1 : t₁ (r, a, c) ≤ M := (Finset.single_le_sum (f := t₁) (fun _ _ => Nat.zero_le _) hmem).trans hts₁
          have hl2 : t₂ (r, a, c) ≤ M := (Finset.single_le_sum (f := t₂) (fun _ _ => Nat.zero_le _) hmem).trans hts₂
          simpa [enc, eT.apply_symm_apply, hl1, hl2] using h1
      · have horh : h ≤ a.1 ∨ h ≤ c.1 := by
          rcases not_and_or.mp hhh with ha | hc
          · left; omega
          · right; omega
        rw [hp₁.2.2.2.1 r a c horh, hp₂.2.2.2.1 r a c horh]
    funext ⟨r, a, c⟩
    by_cases h00 : a = z0 ∧ c = z0
    · rcases h00 with ⟨rfl, rfl⟩
      have hs1 := hp₁.1 r
      have hs2 := hp₂.1 r
      have hsplit : ∀ t : Fin q × Fin n × Fin n → ℕ,
          ∑ a : Fin n, ∑ c : Fin n, t (r, a, c) =
          t (r, z0, z0) + ∑ p ∈ Finset.univ.erase (z0, z0), t (r, p.1, p.2) := fun t => by
        rw [← Fintype.sum_prod_type (fun p : Fin n × Fin n => t (r, p.1, p.2)),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ (z0, z0))]
      rw [hsplit t₁] at hs1
      rw [hsplit t₂] at hs2
      have hrest : ∑ p ∈ Finset.univ.erase (z0, z0), t₁ (r, p.1, p.2) =
          ∑ p ∈ Finset.univ.erase (z0, z0), t₂ (r, p.1, p.2) := by
        refine Finset.sum_congr rfl fun ⟨a', c'⟩ hp' => ?_
        have hne : (a', c') ≠ (z0, z0) := (Finset.mem_erase.mp hp').1
        have hor : a' ≠ z0 ∨ c' ≠ z0 := by
          by_contra hall; push Not at hall; exact hne (Prod.ext hall.1 hall.2)
        exact hne00 r a' c' hor
      omega
    · have hor : a ≠ z0 ∨ c ≠ z0 := by
        by_contra hall; push Not at hall; exact h00 hall
      exact hne00 r a c hor
  have hcard_le : (tabSet P nu).card ≤ (p + 1) ^ CoreIdx.card * (TailIdx.card + 1) ^ M := by
    have h1 : (tabSet P nu).card ≤ (CoreSet ×ˢ TailSet).card :=
      Finset.card_le_card_of_injOn enc (fun t ht => henc_mem t ht) henc_inj
    rw [Finset.card_product] at h1
    have hC : CoreSet.card = (p + 1) ^ CoreIdx.card := by simp [CoreSet]
    have hT : TailSet.card ≤ (TailIdx.card + 1) ^ M := card_sum_le_bound TailIdx.card M
    rw [hC] at h1
    exact h1.trans (Nat.mul_le_mul_left _ hT)
  -- Bound `CoreIdx.card ≤ q * b ^ 2` and `TailIdx.card ≤ q * h ^ 2`
  have hCore_card : CoreIdx.card ≤ q * b ^ 2 := by
    let emb : {u // u ∈ CoreIdx} ↪ Fin q × Fin b × Fin b :=
      ⟨fun u => (u.1.1, ⟨u.1.2.1.1, (Finset.mem_filter.mp u.2).2.1⟩,
        ⟨u.1.2.2.1, (Finset.mem_filter.mp u.2).2.2.1⟩),
       fun u₁ u₂ heq => by
         dsimp only at heq
         have h1 := (Prod.mk.inj heq).1
         have h23 := (Prod.mk.inj heq).2
         have h2 := Fin.mk.inj (Prod.mk.inj h23).1
         have h3 := Fin.mk.inj (Prod.mk.inj h23).2
         exact Subtype.ext (Prod.ext h1 (Prod.ext (Fin.ext h2) (Fin.ext h3)))⟩
    have h1 := Fintype.card_le_of_injective emb emb.injective
    simpa [Fintype.card_coe, sq, mul_assoc] using h1
  have hTail_card : TailIdx.card ≤ q * h ^ 2 := by
    let emb : {u // u ∈ TailIdx} ↪ Fin q × Fin h × Fin h :=
      ⟨fun u => (u.1.1, ⟨u.1.2.1.1, (Finset.mem_filter.mp u.2).2.1⟩,
        ⟨u.1.2.2.1, (Finset.mem_filter.mp u.2).2.2.1⟩),
       fun u₁ u₂ heq => by
         dsimp only at heq
         have h1 := (Prod.mk.inj heq).1
         have h23 := (Prod.mk.inj heq).2
         have h2 := Fin.mk.inj (Prod.mk.inj h23).1
         have h3 := Fin.mk.inj (Prod.mk.inj h23).2
         exact Subtype.ext (Prod.ext h1 (Prod.ext (Fin.ext h2) (Fin.ext h3)))⟩
    have h1 := Fintype.card_le_of_injective emb emb.injective
    simpa [Fintype.card_coe, sq, mul_assoc] using h1
  -- Convert to real exponential bound
  have hcard_R : ((tabSet P nu).card : ℝ) ≤
      (12 * (1 + s)) ^ (CoreIdx.card : ℕ) * (2402 * (q : ℝ) * (1 + s) ^ 2) ^ M := by
    have h1 : ((tabSet P nu).card : ℝ) ≤ ((p + 1 : ℕ) : ℝ) ^ CoreIdx.card * ((TailIdx.card + 1 : ℕ) : ℝ) ^ M := by
      exact_mod_cast hcard_le
    have hp1 : ((p + 1 : ℕ) : ℝ) ≤ 12 * (1 + s) := by push_cast; linarith
    have hT1 : ((TailIdx.card + 1 : ℕ) : ℝ) ≤ 2402 * (q : ℝ) * (1 + s) ^ 2 := by
      have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have h1s : (1 : ℝ) ≤ 1 + s := by linarith
      have hTc : (TailIdx.card : ℝ) ≤ (q : ℝ) * (h : ℝ) ^ 2 := by exact_mod_cast hTail_card
      have hh2 : (h : ℝ) ^ 2 ≤ 2401 * (1 + s) ^ 2 := by
        have hsq : (h : ℝ) ^ 2 ≤ (49 * (1 + s) ^ ((3 : ℝ) / 5)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hh_le 2
        have hrp : ((1 + s) ^ ((3 : ℝ) / 5)) ^ 2 ≤ (1 + s) ^ 2 := by
          rw [← Real.rpow_natCast ((1 + s) ^ ((3 : ℝ) / 5)), ← Real.rpow_mul (by linarith),
            ← Real.rpow_natCast (1 + s)]
          exact Real.rpow_le_rpow_of_exponent_le h1s (by norm_num)
        nlinarith
      have h1le : (1 : ℝ) ≤ (q : ℝ) * (1 + s) ^ 2 := by nlinarith
      push_cast
      nlinarith
    exact h1.trans (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hp1 _)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hT1 _) (by positivity) (by positivity))
  have hlog2 : Real.log 2 ≤ Real.log (2 + s) := Real.log_le_log (by norm_num) (by linarith)
  have h1_le_2log : (1 : ℝ) ≤ 2 * Real.log (2 + s) := by linarith [one_le_two_mul_log_two]
  have hlog_core : Real.log (12 * (1 + s)) ≤ 5 * Real.log (2 + s) := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have h12 : Real.log 12 ≤ 4 * Real.log 2 := by
      have : (12 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
      have := Real.log_le_log (by norm_num) this
      rwa [Real.log_pow] at this
    have h1s : Real.log (1 + s) ≤ Real.log (2 + s) := Real.log_le_log (by linarith) (by linarith)
    linarith
  have hlog_tail : Real.log (2402 * (q : ℝ) * (1 + s) ^ 2) ≤
      2 * (Real.log (2402 * (q : ℝ)) + 1) * Real.log (2 + s) := by
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    have h1s : Real.log (1 + s) ≤ Real.log (2 + s) := Real.log_le_log (by linarith) (by linarith)
    have hqlog_nn : 0 ≤ Real.log (2402 * (q : ℝ)) := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      exact Real.log_nonneg (by linarith)
    nlinarith [h1_le_2log, h1s, hqlog_nn]
  have hCore_R : (CoreIdx.card : ℝ) ≤ 4 * (q : ℝ) * (1 + s) ^ ((3 : ℝ) / 4) := by
    have h1 : (CoreIdx.card : ℝ) ≤ (q : ℝ) * (b : ℝ) ^ 2 := by exact_mod_cast hCore_card
    have hb2 : (b : ℝ) ^ 2 ≤ 4 * (1 + s) ^ ((3 : ℝ) / 4) := by
      have hsq : (b : ℝ) ^ 2 ≤ (2 * (1 + s) ^ ((3 : ℝ) / 8)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hb_le 2
      have heq : (2 * (1 + s) ^ ((3 : ℝ) / 8)) ^ 2 = 4 * (1 + s) ^ ((3 : ℝ) / 4) := by
        rw [mul_pow, ← Real.rpow_natCast ((1 + s) ^ ((3 : ℝ) / 8)), ← Real.rpow_mul (by linarith)]
        norm_num
      linarith
    have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hM_R : (M : ℝ) ≤ 384 * (1 + s) ^ ((3 : ℝ) / 4) := Nat.floor_le (by positivity)
  have hpos_rhs : 0 < (12 * (1 + s)) ^ CoreIdx.card * (2402 * (q : ℝ) * (1 + s) ^ 2) ^ M := by
    have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    positivity
  refine hcard_R.trans ?_
  rw [← Real.exp_log hpos_rhs]
  refine Real.exp_le_exp.mpr ?_
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h1 : (CoreIdx.card : ℝ) * Real.log (12 * (1 + s)) ≤
      20 * (q : ℝ) * (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s) := by
    have hlog_nn : 0 ≤ Real.log (12 * (1 + s)) := Real.log_nonneg (by linarith)
    calc (CoreIdx.card : ℝ) * Real.log (12 * (1 + s))
        ≤ (4 * (q : ℝ) * (1 + s) ^ ((3 : ℝ) / 4)) * (5 * Real.log (2 + s)) :=
          mul_le_mul hCore_R hlog_core hlog_nn (by positivity)
      _ = _ := by ring
  have h2 : (M : ℝ) * Real.log (2402 * (q : ℝ) * (1 + s) ^ 2) ≤
      768 * (Real.log (2402 * (q : ℝ)) + 1) * (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s) := by
    have hlog_nn : 0 ≤ Real.log (2402 * (q : ℝ) * (1 + s) ^ 2) := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      exact Real.log_nonneg (by nlinarith)
    calc (M : ℝ) * Real.log (2402 * (q : ℝ) * (1 + s) ^ 2)
        ≤ (384 * (1 + s) ^ ((3 : ℝ) / 4)) * (2 * (Real.log (2402 * (q : ℝ)) + 1) * Real.log (2 + s)) :=
          mul_le_mul hM_R hlog_tail hlog_nn (by positivity)
      _ = _ := by ring
  linarith [h1, h2]

/-- `(Fn3)` weight-counting bound: number of `GoodWeight s` weights on `Fin n` is at most
`exp(3000 * (1 + s)^(3/4) * log(2 + s))`. -/
theorem fn3_weight_count_bound {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 ≤ s) :
    ((Finset.univ.filter fun f : Fin n → Fin (n + 1) => GoodWeight s (fun a => (f a).1)).card : ℝ) ≤
      Real.exp (3000 * (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s)) := by
  let WSet := Finset.univ.filter fun f : Fin n → Fin (n + 1) => GoodWeight s (fun a => (f a).1)
  set z0 : Fin n := ⟨0, hn⟩
  set Pmax : ℕ := Nat.floor (12 * s)
  set Hmax : ℕ := Nat.floor (49 * (1 + s) ^ ((3 : ℝ) / 5))
  set b : ℕ := Nat.floor ((1 + s) ^ ((3 : ℝ) / 8)) + 1
  set M : ℕ := Nat.floor (192 * (1 + s) ^ ((3 : ℝ) / 4))
  have hb1 : 1 ≤ b := Nat.succ_pos _
  have hb_gt : (1 + s) ^ ((3 : ℝ) / 8) < (b : ℝ) := by
    dsimp [b]; push_cast; exact Nat.lt_floor_add_one _
  have hb_le : (b : ℝ) ≤ 2 * (1 + s) ^ ((3 : ℝ) / 8) := by
    have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ (1 + s) ^ ((3 : ℝ) / 8))
    have hge1 : (1 : ℝ) ≤ (1 + s) ^ ((3 : ℝ) / 8) := Real.one_le_rpow (by linarith) (by norm_num)
    dsimp [b]; push_cast; linarith
  have hTail_sum : ∀ f ∈ WSet, ∑ a ∈ Finset.univ.filter (fun a : Fin n => b ≤ a.1), (f a).1 ≤ M := by
    intro f hf
    have hnu := (Finset.mem_filter.mp hf).2
    have htail := hnu.2.2.2 b hb1
    have hb23 : (b : ℝ) ^ (-(2 : ℝ) / 3) ≤ (1 + s) ^ (-(1 : ℝ) / 4) := by
      have h1 := Real.rpow_le_rpow (by positivity) hb_gt.le (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rw [← Real.rpow_mul (by linarith), show ((3 : ℝ) / 8) * ((2 : ℝ) / 3) = (1 : ℝ) / 4 by norm_num] at h1
      have hinv := inv_anti₀ (by positivity : 0 < (1 + s) ^ ((1 : ℝ) / 4)) h1
      rw [← Real.rpow_neg (Nat.cast_nonneg b), ← Real.rpow_neg (by linarith)] at hinv
      simpa [neg_div] using hinv
    have hbd : ((∑ a ∈ Finset.univ.filter (fun a : Fin n => b ≤ a.1), (f a).1 : ℕ) : ℝ) ≤
        192 * (1 + s) ^ ((3 : ℝ) / 4) := by
      have hcomb : (1 + s) * (1 + s) ^ (-(1 : ℝ) / 4) = (1 + s) ^ ((3 : ℝ) / 4) := by
        nth_rw 1 [← Real.rpow_one (1 + s)]
        rw [← Real.rpow_add (by linarith)]; congr 1; norm_num
      have h1 : 192 * s * (b : ℝ) ^ (-(2 : ℝ) / 3) ≤ 192 * (1 + s) * (1 + s) ^ (-(1 : ℝ) / 4) := by
        have hb_nn : 0 ≤ (b : ℝ) ^ (-(2 : ℝ) / 3) := by positivity
        calc 192 * s * (b : ℝ) ^ (-(2 : ℝ) / 3)
            ≤ 192 * (1 + s) * (b : ℝ) ^ (-(2 : ℝ) / 3) := by nlinarith
          _ ≤ 192 * (1 + s) * (1 + s) ^ (-(1 : ℝ) / 4) :=
              mul_le_mul_of_nonneg_left hb23 (by positivity)
      rw [mul_assoc (192 : ℝ) (1 + s), hcomb] at h1
      linarith [htail, h1]
    exact Nat.le_floor hbd
  -- Encode each `f ∈ WSet` by its values on `[1, b)` (each `≤ Pmax`) and on `[b, Hmax)` (sum `≤ M`)
  let CoreA := Finset.univ.filter fun a : Fin n => 1 ≤ a.1 ∧ a.1 < b
  let TailA := Finset.univ.filter fun a : Fin n => b ≤ a.1 ∧ a.1 < Hmax
  let eT : Fin TailA.card ≃ {a // a ∈ TailA} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe TailA)).symm
  let CoreS := (Finset.univ : Finset ({a // a ∈ CoreA} → Fin (Pmax + 1)))
  let TailS := Finset.univ.filter fun x : Fin TailA.card → Fin (M + 1) =>
    ∑ i : Fin TailA.card, (x i).1 ≤ M
  let enc : (Fin n → Fin (n + 1)) →
      ({a // a ∈ CoreA} → Fin (Pmax + 1)) × (Fin TailA.card → Fin (M + 1)) := fun f =>
    (fun a => if hle : (f a.1).1 ≤ Pmax then ⟨(f a.1).1, Nat.lt_succ_of_le hle⟩ else ⟨0, Nat.succ_pos _⟩,
     fun i => if hle : (f (eT i).1).1 ≤ M then ⟨(f (eT i).1).1, Nat.lt_succ_of_le hle⟩ else ⟨0, Nat.succ_pos _⟩)
  have hle_Pmax : ∀ f ∈ WSet, ∀ a : Fin n, a ≠ z0 → (f a).1 ≤ Pmax := by
    intro f hf a ha
    have hnu := (Finset.mem_filter.mp hf).2
    have h1 := Finset.add_sum_erase Finset.univ (fun c : Fin n => (f c).1) (Finset.mem_univ z0)
    have h2 : (f a).1 ≤ ∑ c ∈ Finset.univ.erase z0, (f c).1 :=
      Finset.single_le_sum (f := fun c : Fin n => (f c).1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩)
    have h3 : (f a).1 ≤ n - (f z0).1 := by
      have hsum : ∑ c : Fin n, (f c).1 = n := hnu.1
      rw [hsum] at h1
      omega
    exact Nat.le_floor (le_trans (by exact_mod_cast h3) (hnu.2.2.1 hn))
  have hzero_Hmax : ∀ f ∈ WSet, ∀ a : Fin n, Hmax ≤ a.1 → (f a).1 = 0 := by
    intro f hf a ha
    have hnu := (Finset.mem_filter.mp hf).2
    have hh : (Finset.univ.filter fun c : Fin n => 0 < (f c).1).card ≤ Hmax :=
      Nat.le_floor (goodWeight_support_le hs hnu)
    exact goodWeight_eq_zero_of_ge_support hnu (hh.trans ha)
  have henc_mem : ∀ f ∈ WSet, enc f ∈ CoreS ×ˢ TailS := by
    intro f hf
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hts := hTail_sum f hf
    have hsub : TailA ⊆ Finset.univ.filter (fun a : Fin n => b ≤ a.1) := fun a ha =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.1⟩
    have hts' : ∑ a ∈ TailA, (f a).1 ≤ M := (Finset.sum_le_sum_of_subset hsub).trans hts
    have hterm : ∀ i : Fin TailA.card, ((enc f).2 i).1 = (f (eT i).1).1 := fun i => by
      have hle : (f (eT i).1).1 ≤ M := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (eT i).2).trans hts'
      simp [enc, hle]
    simp_rw [hterm]
    rw [Fintype.sum_equiv eT _ (fun a : {a // a ∈ TailA} => (f a.1).1) (fun _ => rfl),
      Finset.univ_eq_attach, Finset.sum_attach TailA (fun a => (f a).1)]
    exact hts'
  have henc_inj : Set.InjOn enc (WSet : Set _) := by
    intro f₁ hf₁ f₂ hf₂ heq
    have hnu₁ := (Finset.mem_filter.mp hf₁).2
    have hnu₂ := (Finset.mem_filter.mp hf₂).2
    have hts₁ := hTail_sum f₁ hf₁
    have hts₂ := hTail_sum f₂ hf₂
    have hne0 : ∀ a : Fin n, a ≠ z0 → (f₁ a).1 = (f₂ a).1 := by
      intro a ha
      have ha1 : 1 ≤ a.1 := by
        by_contra h0; exact ha (Fin.ext (by simp only [z0, Fin.val_mk]; omega))
      by_cases hab : a.1 < b
      · have hmem : a ∈ CoreA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1, hab⟩
        have h1 := congr_arg (fun z => (z.1 ⟨a, hmem⟩).1) heq
        simpa [enc, hle_Pmax f₁ hf₁ a ha, hle_Pmax f₂ hf₂ a ha] using h1
      · by_cases hah : a.1 < Hmax
        · have hmem : a ∈ TailA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hah⟩
          have h1 := congr_arg (fun z => (z.2 (eT.symm ⟨a, hmem⟩)).1) heq
          have hl1 : (f₁ a).1 ≤ M :=
            (Finset.single_le_sum (f := fun c : Fin n => (f₁ c).1) (fun _ _ => Nat.zero_le _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)).trans hts₁
          have hl2 : (f₂ a).1 ≤ M :=
            (Finset.single_le_sum (f := fun c : Fin n => (f₂ c).1) (fun _ _ => Nat.zero_le _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)).trans hts₂
          simpa [enc, eT.apply_symm_apply, hl1, hl2] using h1
        · rw [hzero_Hmax f₁ hf₁ a (by omega), hzero_Hmax f₂ hf₂ a (by omega)]
    funext a
    apply Fin.ext
    by_cases ha : a = z0
    · subst ha
      have hs1 := Finset.add_sum_erase Finset.univ (fun c : Fin n => (f₁ c).1) (Finset.mem_univ z0)
      have hs2 := Finset.add_sum_erase Finset.univ (fun c : Fin n => (f₂ c).1) (Finset.mem_univ z0)
      have hrest : ∑ c ∈ Finset.univ.erase z0, (f₁ c).1 = ∑ c ∈ Finset.univ.erase z0, (f₂ c).1 :=
        Finset.sum_congr rfl fun c hc => hne0 c (Finset.mem_erase.mp hc).1
      rw [hnu₁.1] at hs1; rw [hnu₂.1] at hs2; omega
    · exact hne0 a ha
  have hcard_le : WSet.card ≤ (Pmax + 1) ^ CoreA.card * (TailA.card + 1) ^ M := by
    have h1 := Finset.card_le_card_of_injOn enc (fun f hf => henc_mem f hf) henc_inj
    rw [Finset.card_product] at h1
    have hC : CoreS.card = (Pmax + 1) ^ CoreA.card := by simp [CoreS]
    have hT : TailS.card ≤ (TailA.card + 1) ^ M := card_sum_le_bound TailA.card M
    rw [hC] at h1
    exact h1.trans (Nat.mul_le_mul_left _ hT)
  have hCoreA_le : CoreA.card ≤ b := by
    let emb : {a // a ∈ CoreA} ↪ Fin b :=
      ⟨fun a => ⟨a.1.1, (Finset.mem_filter.mp a.2).2.2⟩,
       fun a₁ a₂ h => by dsimp only at h; exact Subtype.ext (Fin.ext (Fin.mk.inj h))⟩
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective emb emb.injective
  have hTailA_le : TailA.card ≤ Hmax := by
    let emb : {a // a ∈ TailA} ↪ Fin Hmax :=
      ⟨fun a => ⟨a.1.1, (Finset.mem_filter.mp a.2).2.2⟩,
       fun a₁ a₂ h => by dsimp only at h; exact Subtype.ext (Fin.ext (Fin.mk.inj h))⟩
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective emb emb.injective
  have hcard_R : (WSet.card : ℝ) ≤ (12 * (1 + s)) ^ CoreA.card * (50 * (1 + s)) ^ M := by
    have h1 : (WSet.card : ℝ) ≤ ((Pmax + 1 : ℕ) : ℝ) ^ CoreA.card * ((TailA.card + 1 : ℕ) : ℝ) ^ M := by
      exact_mod_cast hcard_le
    have hP1 : ((Pmax + 1 : ℕ) : ℝ) ≤ 12 * (1 + s) := by
      have := Nat.floor_le (by positivity : (0 : ℝ) ≤ 12 * s)
      push_cast; linarith
    have hT1 : ((TailA.card + 1 : ℕ) : ℝ) ≤ 50 * (1 + s) := by
      have hH : (Hmax : ℝ) ≤ 49 * (1 + s) ^ ((3 : ℝ) / 5) := Nat.floor_le (by positivity)
      have hTA : (TailA.card : ℝ) ≤ (Hmax : ℝ) := by exact_mod_cast hTailA_le
      have hrp : (1 + s) ^ ((3 : ℝ) / 5) ≤ 1 + s := by
        conv_rhs => rw [← Real.rpow_one (1 + s)]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      push_cast; linarith
    exact h1.trans (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hP1 _)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hT1 _) (by positivity) (by positivity))
  have hlog2 : Real.log 2 ≤ Real.log (2 + s) := Real.log_le_log (by norm_num) (by linarith)
  have hlog_12 : Real.log (12 * (1 + s)) ≤ 5 * Real.log (2 + s) := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have h12 : Real.log 12 ≤ 4 * Real.log 2 := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 12) (by norm_num : (12 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ))
      rwa [Real.log_pow] at this
    have h1s : Real.log (1 + s) ≤ Real.log (2 + s) := Real.log_le_log (by linarith) (by linarith)
    linarith
  have hlog_50 : Real.log (50 * (1 + s)) ≤ 7 * Real.log (2 + s) := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have h50 : Real.log 50 ≤ 6 * Real.log 2 := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 50) (by norm_num : (50 : ℝ) ≤ (2 : ℝ) ^ (6 : ℕ))
      rwa [Real.log_pow] at this
    have h1s : Real.log (1 + s) ≤ Real.log (2 + s) := Real.log_le_log (by linarith) (by linarith)
    linarith
  have hCore_R : (CoreA.card : ℝ) ≤ 2 * (1 + s) ^ ((3 : ℝ) / 4) := by
    have h1 : (CoreA.card : ℝ) ≤ (b : ℝ) := by exact_mod_cast hCoreA_le
    have h2 : (1 + s) ^ ((3 : ℝ) / 8) ≤ (1 + s) ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  have hM_R : (M : ℝ) ≤ 192 * (1 + s) ^ ((3 : ℝ) / 4) := Nat.floor_le (by positivity)
  have hpos_rhs : 0 < (12 * (1 + s)) ^ CoreA.card * (50 * (1 + s)) ^ M := by positivity
  refine hcard_R.trans ?_
  rw [← Real.exp_log hpos_rhs]
  refine Real.exp_le_exp.mpr ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h1 : (CoreA.card : ℝ) * Real.log (12 * (1 + s)) ≤
      10 * (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s) := by
    have hnn : 0 ≤ Real.log (12 * (1 + s)) := Real.log_nonneg (by linarith)
    calc (CoreA.card : ℝ) * Real.log (12 * (1 + s))
        ≤ (2 * (1 + s) ^ ((3 : ℝ) / 4)) * (5 * Real.log (2 + s)) :=
          mul_le_mul hCore_R hlog_12 hnn (by positivity)
      _ = _ := by ring
  have h2 : (M : ℝ) * Real.log (50 * (1 + s)) ≤
      1344 * (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s) := by
    have hnn : 0 ≤ Real.log (50 * (1 + s)) := Real.log_nonneg (by linarith)
    calc (M : ℝ) * Real.log (50 * (1 + s))
        ≤ (192 * (1 + s) ^ ((3 : ℝ) / 4)) * (7 * Real.log (2 + s)) :=
          mul_le_mul hM_R hlog_50 hnn (by positivity)
      _ = _ := by ring
  have hnn_tot : 0 ≤ (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  linarith [h1, h2, hnn_tot]

end FerroBridge
