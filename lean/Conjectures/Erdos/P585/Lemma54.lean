import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.ProbFoundations
import Conjectures.Erdos.P585.SpectralFoundations
import Conjectures.Erdos.P585.SpectralProjections
import Conjectures.Erdos.P585.Conc43
import Conjectures.Erdos.P585.SpectralBridge
import Conjectures.Erdos.P585.Sec45Blocks
import Conjectures.Erdos.P585.Sec45Trails
import Conjectures.Erdos.P585.Lemma54Trails
import Conjectures.Erdos.P585.Lemma54Spectral
import Conjectures.Erdos.P585.Lemma54Conc

/-!
# Section 5 Lemma 5.4: Signing Any Edge Subset `F <= E(H)`

Complete formalization of Lemma 5.4 (pp. 8-9 of Wang and Yu, arXiv:2612.05410v1), assembling:
- Trail decomposition, BFS small-set discrepancy, tree-traversal counts, and `(4.1)/(4.2)`
  local Dirichlet bounds (`Lemma54Trails`);
- Event 1 signed adjacency spectral norm via Hoeffding + Bilu-Linial (`Lemma54Spectral`);
- `Conc43Hyp54`, `conc43Hyp54_proved`, and Events 2 & 3 on `Spec.spectralSubspace H (1/8)`
  (`Lemma54Conc`);
- Interface `Lemma52Hyp54`, deterministic algebraic closures `(5.3)` and `(5.4)`, and the main
  theorems `lemma54_of_conc43_52` and `lemma54_of_52`.
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators
open SimpleGraph

/-! ## Section 1: Interface `Lemma52Hyp54` -/

/-- Exact Section 5 Lemma 5.2 signed-sum tail bound (p. 7 of `2612.05410v1`, directly
discharged from `Lemma51_52_53.lean`): for centred functions `z_x` of independent `Bool`
trials with `|z_x| <= 4`, dependency degree at most `D^30`, and `‖P z‖_infty <= b`
(`D^(-1/10) <= b <= 1`), with failure probability `< delta` every cut indicator `1_S`
satisfies `|⟨1_S, P z⟩_d| <= C_52 * b * log D * E(1_S) + T^(-10) * ‖1_S‖_d^2`. -/
def Lemma52Hyp54 : Prop :=
  ∃ (C_52 : ℝ), 0 < C_52 ∧
    ∀ (C_P δ : ℝ), 0 < C_P → 0 < δ →
      ∃ (R_Dr : ℝ), 16 ≤ R_Dr ∧
        ∀ (D : ℝ) (r : ℕ), 1 ≤ r → R_Dr * (r : ℝ) ≤ D →
          ∃ (M_g T₀ : ℝ), 0 < M_g ∧ 2 ≤ T₀ ∧
            ∀ (T b : ℝ), T₀ ≤ T → D ^ (-(1 / 10 : ℝ)) ≤ b → b ≤ 1 →
              ∀ {V κ : Type} [Fintype V] [DecidableEq V] [Nonempty V]
                [Fintype κ] [DecidableEq κ]
                (H : SimpleGraph V) [DecidableRel H.Adj]
                (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
                (bp : BlockPartition H L R r)
                (Q : κ → FinProbSpace Bool)
                (z : V → (κ → Bool) → ℝ) (supp : V → Finset κ),
                (Fintype.card V : ℝ) ≤ Real.exp T →
                bp.SatisfiesCycleCond (Nat.ceil (M_g * Real.log T)) →
                ConditionP H C_P T →
                (∀ x : V, D / 4 ≤ (H.degree x : ℝ) ∧ (H.degree x : ℝ) ≤ 4 * D) →
                (∀ x : V, (FinProbSpace.pi Q).expect (z x) = 0) →
                (∀ x : V, ∀ ω : κ → Bool, |z x ω| ≤ 4) →
                (∀ x : V, ∀ ω₁ ω₂ : κ → Bool,
                  (∀ i ∈ supp x, ω₁ i = ω₂ i) → z x ω₁ = z x ω₂) →
                (∀ x : V, ((Finset.univ.filter (fun y : V =>
                  y ≠ x ∧ ¬ Disjoint (supp x) (supp y))).card : ℝ) ≤ D ^ (30 : ℕ)) →
                (∀ ω : κ → Bool, ∀ x : V, |rwOp H (fun v => z v ω) x| ≤ b) →
                (FinProbSpace.pi Q).prob (Finset.univ.filter (fun ω : κ → Bool =>
                  ∃ S : Finset V,
                    let f : V → ℝ := fun v => if v ∈ S then 1 else 0
                    C_52 * b * Real.log D * dirichletEnergy H f +
                      T ^ (-10 : ℤ) * degNormSq H f <
                      |degInner H f (rwOp H (fun v => z v ω))|)) < δ


/-! ## Section 5: Deterministic Algebraic Closures `(5.3)` and `(5.4)` -/

/-- Deterministic algebraic closure for `(5.3)`: combines spectral decomposition `f = g + h`,
the signed adjacency norm `<= xi * D`, and the two `(4.3)` bounds on `L = Spec.spectralSubspace H (1/8)`. -/
private lemma energy_closure_53 {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {D β ξ ε : ℝ} (hD : 0 < D) (hβ : 0 ≤ β) (hξ : 0 ≤ ξ)
    (hdeg : ∀ x : V, D / 4 ≤ (H.degree x : ℝ))
    (hcomb : 4 * β + 8 * ξ ≤ ε)
    (σ : V → V → ℝ) (hσ_symm : ∀ u v, σ u v = σ v u)
    (hσ_supp : ∀ u v, ¬ H.Adj u v → σ u v = 0)
    (hdeg_bal : ∀ x : V, |∑ y ∈ H.neighborFinset x, σ x y| ≤ β * (H.degree x : ℝ))
    (hnorm : ∀ u v : V → ℝ,
      |∑ x : V, ∑ y : V, u x * σ x y * v y| ≤
        ξ * D * Real.sqrt (∑ x : V, (u x) ^ 2) * Real.sqrt (∑ y : V, (v y) ^ 2))
    (hE_L : ∀ g ∈ Spec.spectralSubspace H (1 / 8),
      |(1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x, σ x y * (g x - g y) ^ 2| ≤
        β * dirichletEnergy H g)
    (hG_L : ∀ g ∈ Spec.spectralSubspace H (1 / 8),
      ∑ x : V, (1 / (H.degree x : ℝ)) *
        (∑ y ∈ H.neighborFinset x, σ x y * (g x - g y)) ^ 2 ≤
        β ^ 2 * dirichletEnergy H g)
    (f : V → ℝ) :
    |(1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x, σ x y * (f x - f y) ^ 2| ≤
      ε * dirichletEnergy H f := by
  have hdeg_pos : ∀ x : V, 0 < H.degree x := fun x => by
    have h1 : (0 : ℝ) < (H.degree x : ℝ) := by linarith [hdeg x]
    exact_mod_cast h1
  obtain ⟨g, h, hf_eq, hgL, hhorth⟩ := spectral_decomp_exists H hdeg_pos (1 / 8) f
  have hE_add : dirichletEnergy H f = dirichletEnergy H g + dirichletEnergy H h := by
    have hfeq' : f = fun x => g x + h x := funext hf_eq
    rw [hfeq']
    exact spectral_decomp_energy_add H hdeg_pos hgL hhorth
  have hh_norm : degNormSq H h ≤ 2 * dirichletEnergy H h :=
    (spectral_orth_norm_le_two_energy H hdeg_pos (by norm_num) (by norm_num) hhorth).2
  -- Expand `(1/2) ∑_x ∑_{y ~ x} σ_{xy} (f_x - f_y)^2 = E_σ(g) + E_σ(h) + 2 B_σ(g, h)`.
  set Eg : ℝ := (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x, σ x y * (g x - g y) ^ 2
  set Eh : ℝ := (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x, σ x y * (h x - h y) ^ 2
  set Mgh : ℝ := ∑ x : V, ∑ y ∈ H.neighborFinset x, σ x y * (g x - g y) * (h x - h y)
  have hsplit : (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x, σ x y * (f x - f y) ^ 2 =
      Eg + Eh + Mgh := by
    simp only [Eg, Eh, Mgh]
    have hinner : ∑ x : V, ∑ y ∈ H.neighborFinset x, σ x y * (f x - f y) ^ 2 =
        (∑ x : V, ∑ y ∈ H.neighborFinset x, σ x y * (g x - g y) ^ 2) +
        (∑ x : V, ∑ y ∈ H.neighborFinset x, σ x y * (h x - h y) ^ 2) +
        2 * ∑ x : V, ∑ y ∈ H.neighborFinset x, σ x y * (g x - g y) * (h x - h y) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by rw [hf_eq x, hf_eq y]; ring
    rw [hinner]; ring
  -- Helper: swapping `x ↔ y` in neighbor sums.
  have hswap : ∀ φ : V → V → ℝ,
      ∑ x : V, ∑ y ∈ H.neighborFinset x, φ x y = ∑ x : V, ∑ y ∈ H.neighborFinset x, φ y x := by
    intro φ
    have h1 : ∀ a : V → V → ℝ, ∑ x : V, ∑ y ∈ H.neighborFinset x, a x y =
        ∑ x : V, ∑ y : V, if H.Adj x y then a x y else 0 := fun a =>
      Finset.sum_congr rfl fun x _ => by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext y; simp [SimpleGraph.mem_neighborFinset]
    rw [h1, h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hadj : H.Adj y x
    · simp [hadj, hadj.symm]
    · have h' : ¬ H.Adj x y := fun h => hadj h.symm
      simp [hadj, h']
  -- Term 1: `|Eg| <= β * E(g)`.
  have h1 : |Eg| ≤ β * dirichletEnergy H g := hE_L g hgL
  -- Term 2: `|Eh| <= (β + 4 * ξ) * ‖h‖_d^2`.
  have h2 : |Eh| ≤ (β + 4 * ξ) * degNormSq H h := by
    have hEh_eq : Eh =
        (∑ x : V, (∑ y ∈ H.neighborFinset x, σ x y) * (h x) ^ 2) -
        (∑ x : V, ∑ y : V, h x * σ x y * h y) := by
      have hsq : ∑ x : V, ∑ y ∈ H.neighborFinset x, σ x y * (h x - h y) ^ 2 =
          (∑ x : V, ∑ y ∈ H.neighborFinset x, σ x y * (h x) ^ 2) +
          (∑ x : V, ∑ y ∈ H.neighborFinset x, σ x y * (h y) ^ 2) -
          2 * ∑ x : V, ∑ y ∈ H.neighborFinset x, h x * σ x y * h y := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      have hsy : ∑ x : V, ∑ y ∈ H.neighborFinset x, σ x y * (h y) ^ 2 =
          ∑ x : V, ∑ y ∈ H.neighborFinset x, σ x y * (h x) ^ 2 := by
        rw [hswap (fun x y => σ x y * (h y) ^ 2)]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          rw [hσ_symm y x]
      have hadj_full : ∑ x : V, ∑ y ∈ H.neighborFinset x, h x * σ x y * h y =
          ∑ x : V, ∑ y : V, h x * σ x y * h y := by
        refine Finset.sum_congr rfl fun x _ => ?_
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
        have hna : ¬ H.Adj x y := fun ha => hy ((SimpleGraph.mem_neighborFinset H x y).mpr ha)
        rw [hσ_supp x y hna]; ring
      have hfac : ∑ x : V, ∑ y ∈ H.neighborFinset x, σ x y * (h x) ^ 2 =
          ∑ x : V, (∑ y ∈ H.neighborFinset x, σ x y) * (h x) ^ 2 :=
        Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
      simp only [Eh, hsq, hsy, hadj_full, hfac]; ring
    have hdiag : |∑ x : V, (∑ y ∈ H.neighborFinset x, σ x y) * (h x) ^ 2| ≤ β * degNormSq H h := by
      calc |∑ x : V, (∑ y ∈ H.neighborFinset x, σ x y) * (h x) ^ 2|
          ≤ ∑ x : V, |(∑ y ∈ H.neighborFinset x, σ x y) * (h x) ^ 2| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x : V, |∑ y ∈ H.neighborFinset x, σ x y| * (h x) ^ 2 :=
            Finset.sum_congr rfl fun x _ => by rw [abs_mul, abs_of_nonneg (sq_nonneg (h x))]
        _ ≤ ∑ x : V, (β * (H.degree x : ℝ)) * (h x) ^ 2 :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hdeg_bal x) (sq_nonneg _)
        _ = β * degNormSq H h := by
            rw [degNormSq_eq_sum_sq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
    have hadj_b : |∑ x : V, ∑ y : V, h x * σ x y * h y| ≤ 4 * ξ * degNormSq H h := by
      have hn := hnorm h h
      rw [mul_assoc (ξ * D), Real.mul_self_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _)] at hn
      have hl2 : D * ∑ x : V, (h x) ^ 2 ≤ 4 * degNormSq H h := by
        rw [degNormSq_eq_sum_sq, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => by nlinarith [hdeg x, sq_nonneg (h x)]
      calc |∑ x : V, ∑ y : V, h x * σ x y * h y|
          ≤ ξ * (D * ∑ x : V, (h x) ^ 2) := by linarith only [hn]
        _ ≤ ξ * (4 * degNormSq H h) := mul_le_mul_of_nonneg_left hl2 hξ
        _ = 4 * ξ * degNormSq H h := by ring
    rw [hEh_eq]
    have htri := abs_sub (∑ x : V, (∑ y ∈ H.neighborFinset x, σ x y) * (h x) ^ 2)
      (∑ x : V, ∑ y : V, h x * σ x y * h y)
    linarith
  -- Term 3: `|Mgh| <= 2 * β * √(‖h‖_d^2) * √(E(g)) <= β * (‖h‖_d^2 + E(g))`.
  have h3 : |Mgh| ≤ β * (degNormSq H h + dirichletEnergy H g) := by
    have hM_eq : Mgh = 2 * ∑ x : V, h x * (∑ y ∈ H.neighborFinset x, σ x y * (g x - g y)) := by
      have h1 : Mgh =
          (∑ x : V, ∑ y ∈ H.neighborFinset x, σ x y * (g x - g y) * h x) -
          (∑ x : V, ∑ y ∈ H.neighborFinset x, σ x y * (g x - g y) * h y) := by
        simp only [Mgh, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        refine Finset.sum_congr rfl fun y _ => by ring
      have h2 : ∑ x : V, ∑ y ∈ H.neighborFinset x, σ x y * (g x - g y) * h y =
          -(∑ x : V, ∑ y ∈ H.neighborFinset x, σ x y * (g x - g y) * h x) := by
        rw [hswap (fun x y => σ x y * (g x - g y) * h y), ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ => by rw [hσ_symm y x]; ring
      have h3' : ∑ x : V, ∑ y ∈ H.neighborFinset x, σ x y * (g x - g y) * h x =
          ∑ x : V, h x * (∑ y ∈ H.neighborFinset x, σ x y * (g x - g y)) :=
        Finset.sum_congr rfl fun x _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
      rw [h1, h2, h3']; ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
      (fun x => Real.sqrt (H.degree x : ℝ) * h x)
      (fun x => (1 / Real.sqrt (H.degree x : ℝ)) * ∑ y ∈ H.neighborFinset x, σ x y * (g x - g y))
    have hcs_l : ∑ x : V, (Real.sqrt (H.degree x : ℝ) * h x) *
        ((1 / Real.sqrt (H.degree x : ℝ)) * ∑ y ∈ H.neighborFinset x, σ x y * (g x - g y)) =
        ∑ x : V, h x * ∑ y ∈ H.neighborFinset x, σ x y * (g x - g y) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsx : Real.sqrt (H.degree x : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg_pos x))).ne'
      field_simp [hsx]
    have hcs_r1 : ∑ x : V, (Real.sqrt (H.degree x : ℝ) * h x) ^ 2 = degNormSq H h := by
      rw [degNormSq_eq_sum_sq]
      refine Finset.sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hcs_r2 : ∑ x : V, ((1 / Real.sqrt (H.degree x : ℝ)) *
        ∑ y ∈ H.neighborFinset x, σ x y * (g x - g y)) ^ 2 =
        ∑ x : V, (1 / (H.degree x : ℝ)) * (∑ y ∈ H.neighborFinset x, σ x y * (g x - g y)) ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => by
        rw [mul_pow, one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← one_div]
    rw [hcs_l, hcs_r1, hcs_r2] at hcs
    have hsq_b : (∑ x : V, h x * ∑ y ∈ H.neighborFinset x, σ x y * (g x - g y)) ^ 2 ≤
        degNormSq H h * (β ^ 2 * dirichletEnergy H g) :=
      le_trans hcs (mul_le_mul_of_nonneg_left (hG_L g hgL) (degNormSq_nonneg H h))
    have habs_b : 2 * |∑ x : V, h x * ∑ y ∈ H.neighborFinset x, σ x y * (g x - g y)| ≤
        β * (degNormSq H h + dirichletEnergy H g) := by
      have hsq2 : (2 * |∑ x : V, h x * ∑ y ∈ H.neighborFinset x, σ x y * (g x - g y)|) ^ 2 ≤
          (β * (degNormSq H h + dirichletEnergy H g)) ^ 2 := by
        rw [mul_pow, sq_abs]
        have hamgm : 4 * (degNormSq H h * dirichletEnergy H g) ≤
            (degNormSq H h + dirichletEnergy H g) ^ 2 := by
          nlinarith [sq_nonneg (degNormSq H h - dirichletEnergy H g)]
        nlinarith [sq_nonneg β]
      have hrhs_nn : 0 ≤ β * (degNormSq H h + dirichletEnergy H g) :=
        mul_nonneg hβ (by linarith [degNormSq_nonneg H h, dirichletEnergy_nonneg H g])
      nlinarith [abs_nonneg (∑ x : V, h x * ∑ y ∈ H.neighborFinset x, σ x y * (g x - g y))]
    rw [hM_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact habs_b
  -- Assemble all three terms.
  have hEg_nn : 0 ≤ dirichletEnergy H g := dirichletEnergy_nonneg H g
  have hEh_nn : 0 ≤ dirichletEnergy H h := dirichletEnergy_nonneg H h
  have htri : |Eg + Eh + Mgh| ≤ |Eg| + |Eh| + |Mgh| := by
    linarith [abs_add_le (Eg + Eh) Mgh, abs_add_le Eg Eh]
  rw [hsplit, hE_add]
  nlinarith

/-- Deterministic algebraic closure for `(5.4)`: transfers the Lemma 5.2 bound on `P z` to
all vertex subsets `S` via `⟨f, z⟩_d = ⟨f, (I - P) z⟩_d + ⟨f, P z⟩_d`, `(P)`, and
bipartiteness `⟨1, z⟩_d = 0`. -/
private lemma cut_closure_54 {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts H L R)
    {C_P T D β C_52 : ℝ} (hD : 0 < D) (hlogD : 1 ≤ Real.log D) (hβ : 0 < β)
    (hP : ConditionP H C_P T) (hdeg : ∀ x : V, D / 4 ≤ (H.degree x : ℝ))
    (hT_cut : 2 * C_P * T ^ (-8 : ℤ) ≤ β * Real.log D)
    (σ : V → V → ℝ) (hσ_symm : ∀ u v, σ u v = σ v u)
    (hdeg_bal : ∀ x : V, |∑ y ∈ H.neighborFinset x, σ x y| ≤ β * (H.degree x : ℝ))
    (h52_good : ∀ S : Finset V,
      let f : V → ℝ := fun v => if v ∈ S then 1 else 0
      let z : V → ℝ := fun x => partSign L x * (∑ y ∈ H.neighborFinset x, σ x y) / (H.degree x : ℝ)
      |degInner H f (rwOp H z)| ≤
        C_52 * β * Real.log D * dirichletEnergy H f + T ^ (-10 : ℤ) * degNormSq H f)
    (S : Finset V) :
    |∑ x ∈ S, partSign L x * ∑ y ∈ H.neighborFinset x, σ x y| ≤
      (C_52 + 4) * β * Real.log D * ((cutLeftCount H L S : ℝ) + (cutRightCount H R S : ℝ)) := by
  have hdeg_pos : ∀ x : V, (0 : ℝ) < (H.degree x : ℝ) := fun x => by linarith [hdeg x]
  let z : V → ℝ := fun x => partSign L x * (∑ y ∈ H.neighborFinset x, σ x y) / (H.degree x : ℝ)
  have hz_le : ∀ x : V, |z x| ≤ β := fun x => by
    have hps : |partSign L x| = 1 := by unfold partSign; split_ifs <;> norm_num
    simp only [z, abs_div, abs_mul, hps, one_mul, abs_of_pos (hdeg_pos x)]
    exact (div_le_iff₀ (hdeg_pos x)).mpr (hdeg_bal x)
  -- For any `U : Finset V`, `dirichletEnergy H 1_U = cutLeftCount H L U + cutRightCount H R U`.
  have hE_ind : ∀ U : Finset V,
      dirichletEnergy H (fun v => if v ∈ U then (1 : ℝ) else 0) =
        (cutLeftCount H L U : ℝ) + (cutRightCount H R U : ℝ) := by
    intro U
    let f : V → ℝ := fun v => if v ∈ U then 1 else 0
    have hsplit : ∑ x : V, localDirichlet H x f =
        (∑ x ∈ U, localDirichlet H x f) + (∑ x ∈ Finset.univ \ U, localDirichlet H x f) := by
      have h := Finset.sum_sdiff (s₁ := U) (s₂ := Finset.univ) (f := fun x => localDirichlet H x f)
        (Finset.subset_univ U)
      linarith
    have hU_eq : ∑ x ∈ U, localDirichlet H x f =
        (cutLeftCount H L U : ℝ) + (cutRightCount H R U : ℝ) := by
      have hterm : ∀ x ∈ U, localDirichlet H x f = ((H.neighborFinset x \ U).card : ℝ) := by
        intro x hx
        unfold localDirichlet
        have h1 : ∀ y ∈ H.neighborFinset x, (f x - f y) ^ 2 = if y ∈ U then (0 : ℝ) else 1 := by
          intro y _; by_cases hy : y ∈ U <;> simp [f, hx, hy]
        rw [Finset.sum_congr rfl h1, ← Finset.sum_filter_not_add_sum_filter (H.neighborFinset x) (· ∈ U)]
        have hfilt : (H.neighborFinset x).filter (fun y => y ∉ U) = H.neighborFinset x \ U := by
          ext y; simp [Finset.mem_sdiff]
        have hsum1 : ∑ y ∈ H.neighborFinset x \ U, (if y ∈ U then (0 : ℝ) else 1) =
            ((H.neighborFinset x \ U).card : ℝ) := by
          have hc : ∀ y ∈ H.neighborFinset x \ U, (if y ∈ U then (0 : ℝ) else 1) = 1 :=
            fun y hy => by simp [(Finset.mem_sdiff.mp hy).2]
          rw [Finset.sum_congr rfl hc]
          simp
        have hsum2 : ∑ y ∈ (H.neighborFinset x).filter (· ∈ U), (if y ∈ U then (0 : ℝ) else 1) = 0 := by
          have hc : ∀ y ∈ (H.neighborFinset x).filter (· ∈ U), (if y ∈ U then (0 : ℝ) else 1) = 0 :=
            fun y hy => by simp [(Finset.mem_filter.mp hy).2]
          rw [Finset.sum_congr rfl hc]
          simp
        rw [hfilt, hsum1, hsum2, add_zero]
      rw [Finset.sum_congr rfl hterm]
      have hnotL : U.filter (fun u => u ∉ L) = U.filter (· ∈ R) := by
        ext u; simp [hbip.mem_right_iff_not_mem_left]
      rw [← Finset.sum_filter_add_sum_filter_not U (· ∈ L), hnotL]
      unfold cutLeftCount cutRightCount
      push_cast; rfl
    have hUc_eq : ∑ x ∈ Finset.univ \ U, localDirichlet H x f =
        ∑ x ∈ U, localDirichlet H x f := by
      have hrew1 : ∑ x ∈ U, localDirichlet H x f =
          ∑ x ∈ U, ∑ y ∈ Finset.univ \ U, if H.Adj x y then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun x hx => ?_
        unfold localDirichlet
        have h1 : ∀ y ∈ H.neighborFinset x, (f x - f y) ^ 2 = if y ∈ Finset.univ \ U then (1 : ℝ) else 0 := by
          intro y _; by_cases hy : y ∈ U <;> simp [f, hx, hy]
        rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
        have h2 : ∑ y ∈ Finset.univ \ U, (if H.Adj x y then (1 : ℝ) else 0) =
            ∑ y ∈ (Finset.univ \ U).filter (fun y => H.Adj x y), (1 : ℝ) := by
          rw [Finset.sum_filter]
        rw [h2]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext y; simp [SimpleGraph.mem_neighborFinset, and_comm]
      have hrew2 : ∑ x ∈ Finset.univ \ U, localDirichlet H x f =
          ∑ x ∈ Finset.univ \ U, ∑ y ∈ U, if H.Adj x y then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxU : x ∉ U := (Finset.mem_sdiff.mp hx).2
        unfold localDirichlet
        have h1 : ∀ y ∈ H.neighborFinset x, (f x - f y) ^ 2 = if y ∈ U then (1 : ℝ) else 0 := by
          intro y _; by_cases hy : y ∈ U <;> simp [f, hxU, hy]
        rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
        have h2 : ∑ y ∈ U, (if H.Adj x y then (1 : ℝ) else 0) =
            ∑ y ∈ U.filter (fun y => H.Adj x y), (1 : ℝ) := by
          rw [Finset.sum_filter]
        rw [h2]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext y; simp [SimpleGraph.mem_neighborFinset, and_comm]
      rw [hrew1, hrew2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        by_cases h : H.Adj y x
        · simp [h, h.symm]
        · have h' : ¬ H.Adj x y := fun ha => h ha.symm
          simp [h, h']
    unfold dirichletEnergy
    rw [hsplit, hUc_eq, hU_eq]; ring
  -- Bipartite total cancellation: `∑ x : V, partSign L x * ∑ y ∈ H.neighborFinset x, σ x y = 0`.
  have htot_zero : ∑ x : V, partSign L x * ∑ y ∈ H.neighborFinset x, σ x y = 0 := by
    have h1 : ∑ x : V, partSign L x * ∑ y ∈ H.neighborFinset x, σ x y =
        ∑ x : V, ∑ y : V, if H.Adj x y then partSign L x * σ x y else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y; simp [SimpleGraph.mem_neighborFinset]
    rw [h1]
    have hneg : (∑ x : V, ∑ y : V, if H.Adj x y then partSign L x * σ x y else 0) =
        -(∑ x : V, ∑ y : V, if H.Adj x y then partSign L x * σ x y else 0) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : H.Adj x y
      · have hsign : partSign L y = -partSign L x := by
          rcases hbip.edges_between hxy with ⟨hxL, hyR⟩ | ⟨hxR, hyL⟩
          · simp [partSign, hxL, hbip.not_mem_left_of_mem_right hyR]
          · simp [partSign, hyL, hbip.not_mem_left_of_mem_right hxR]
        simp [hxy, hxy.symm, hsign, hσ_symm y x]
      · have hyx : ¬ H.Adj y x := fun h => hxy h.symm
        simp [hxy, hyx]
    linarith
  -- Core bound for any smaller-volume set `U` (`2 * vol(U) <= vol(V)`).
  have hsmall_bound : ∀ U : Finset V,
      2 * ∑ x ∈ U, (H.degree x : ℝ) ≤ ∑ x : V, (H.degree x : ℝ) →
      |∑ x ∈ U, partSign L x * ∑ y ∈ H.neighborFinset x, σ x y| ≤
        (C_52 + 4) * β * Real.log D *
          dirichletEnergy H (fun v => if v ∈ U then (1 : ℝ) else 0) := by
    intro U hvolU
    let f : V → ℝ := fun v => if v ∈ U then 1 else 0
    have hsum_eq : ∑ x ∈ U, partSign L x * ∑ y ∈ H.neighborFinset x, σ x y = degInner H f z := by
      unfold degInner
      have h1 : ∀ x : V, (H.degree x : ℝ) * f x * z x =
          if x ∈ U then partSign L x * ∑ y ∈ H.neighborFinset x, σ x y else 0 := fun x => by
        by_cases hx : x ∈ U
        · simp only [f, z, hx, ↓reduceIte, mul_one]
          have hd : (H.degree x : ℝ) ≠ 0 := (hdeg_pos x).ne'
          field_simp [hd]
        · simp [f, hx]
      simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hdecomp : degInner H f z =
        degInner H f (fun x => z x - rwOp H z x) + degInner H f (rwOp H z) := by
      unfold degInner
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    -- Term 1: `|⟨f, (I - P) z⟩_d| <= 2 * β * E(f)`.
    have hterm1 : |degInner H f (fun x => z x - rwOp H z x)| ≤ 2 * β * dirichletEnergy H f := by
      have hbilin : degInner H f (fun x => z x - rwOp H z x) =
          (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x, (f x - f y) * (z x - z y) := by
        have h1 : degInner H f (fun x => z x - rwOp H z x) =
            ∑ x : V, ∑ y ∈ H.neighborFinset x, f x * (z x - z y) := by
          unfold degInner rwOp
          refine Finset.sum_congr rfl fun x _ => ?_
          have hd : (H.degree x : ℝ) ≠ 0 := (hdeg_pos x).ne'
          have hcard : ((H.neighborFinset x).card : ℝ) = (H.degree x : ℝ) := by
            exact_mod_cast SimpleGraph.card_neighborFinset_eq_degree H x
          have hsub : ∑ y ∈ H.neighborFinset x, f x * (z x - z y) =
              f x * z x * ((H.neighborFinset x).card : ℝ) -
                f x * ∑ y ∈ H.neighborFinset x, z y := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
              ← Finset.mul_sum]
            ring
          dsimp only
          rw [hsub, hcard]
          field_simp [hd]
        have hswap_z : ∑ x : V, ∑ y ∈ H.neighborFinset x, f y * (z x - z y) =
            -(∑ x : V, ∑ y ∈ H.neighborFinset x, f x * (z x - z y)) := by
          have hconv : ∀ a : V → V → ℝ, ∑ x : V, ∑ y ∈ H.neighborFinset x, a x y =
              ∑ x : V, ∑ y : V, if H.Adj x y then a x y else 0 := fun a =>
            Finset.sum_congr rfl fun x _ => by
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext y; simp [SimpleGraph.mem_neighborFinset]
          rw [hconv, hconv, Finset.sum_comm, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hxy : H.Adj x y
          · simp [hxy, hxy.symm]; ring
          · have hyx : ¬ H.Adj y x := fun h => hxy h.symm
            simp [hxy, hyx]
        have hdiff : ∑ x : V, ∑ y ∈ H.neighborFinset x, (f x - f y) * (z x - z y) =
            (∑ x : V, ∑ y ∈ H.neighborFinset x, f x * (z x - z y)) -
            (∑ x : V, ∑ y ∈ H.neighborFinset x, f y * (z x - z y)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [h1, hdiff, hswap_z]; ring
      rw [hbilin, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      unfold dirichletEnergy localDirichlet
      have hinner : |∑ x : V, ∑ y ∈ H.neighborFinset x, (f x - f y) * (z x - z y)| ≤
          2 * β * ∑ x : V, ∑ y ∈ H.neighborFinset x, (f x - f y) ^ 2 := by
        calc |∑ x : V, ∑ y ∈ H.neighborFinset x, (f x - f y) * (z x - z y)|
            ≤ ∑ x : V, |∑ y ∈ H.neighborFinset x, (f x - f y) * (z x - z y)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ x : V, ∑ y ∈ H.neighborFinset x, |(f x - f y) * (z x - z y)| :=
              Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ x : V, ∑ y ∈ H.neighborFinset x, (2 * β) * (f x - f y) ^ 2 := by
              refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
              rw [abs_mul]
              have hzdiff : |z x - z y| ≤ 2 * β := by
                linarith [abs_sub (z x) (z y), hz_le x, hz_le y]
              have hf_abs : |f x - f y| = (f x - f y) ^ 2 := by
                by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp [f, hx, hy]
              rw [hf_abs, mul_comm]
              exact mul_le_mul_of_nonneg_right hzdiff (sq_nonneg _)
          _ = 2 * β * ∑ x : V, ∑ y ∈ H.neighborFinset x, (f x - f y) ^ 2 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      linarith
    -- Norm bound `‖f‖_d^2 <= 2 * C_P * T^2 * E(f)` from `(P)` and `2 * vol(U) <= vol(V)`.
    have hnorm_le : degNormSq H f ≤ 2 * C_P * T ^ 2 * dirichletEnergy H f := by
      set vU : ℝ := ∑ x ∈ U, (H.degree x : ℝ)
      set vV : ℝ := ∑ x : V, (H.degree x : ℝ)
      have hvU_nn : 0 ≤ vU := Finset.sum_nonneg fun x _ => Nat.cast_nonneg _
      have hNf : degNormSq H f = vU := by
        rw [degNormSq_eq_sum_sq]
        have h1 : ∀ x : V, (H.degree x : ℝ) * (f x) ^ 2 = if x ∈ U then (H.degree x : ℝ) else 0 :=
          fun x => by by_cases hx : x ∈ U <;> simp [f, hx]
        simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rfl
      rcases eq_or_lt_of_le hvU_nn with hv0 | hvU_pos
      · rw [hNf, ← hv0]
        have hP0 := (conditionP_iff_degMean H C_P T).mp hP f
        have h0 : 0 ≤ C_P * T ^ 2 * dirichletEnergy H f := le_trans (degNormSq_nonneg H _) hP0
        linarith
      · have hvV_pos : 0 < vV := by linarith
        have hμ_eq : degMean H f = vU / vV := by
          unfold degMean
          congr 1
          have h1 : ∀ x : V, (H.degree x : ℝ) * f x = if x ∈ U then (H.degree x : ℝ) else 0 :=
            fun x => by by_cases hx : x ∈ U <;> simp [f, hx]
          simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          rfl
        have hvar : degNormSq H (fun x => f x - degMean H f) = vU * (1 - vU / vV) := by
          rw [degNormSq_eq_sum_sq, hμ_eq]
          have h1 : ∑ x : V, (H.degree x : ℝ) * (f x - vU / vV) ^ 2 =
              (∑ x ∈ U, (H.degree x : ℝ) * (1 - vU / vV) ^ 2) +
              (∑ x ∈ Finset.univ \ U, (H.degree x : ℝ) * (0 - vU / vV) ^ 2) := by
            have hs := Finset.sum_sdiff (s₁ := U) (s₂ := Finset.univ)
              (f := fun x => (H.degree x : ℝ) * (f x - vU / vV) ^ 2) (Finset.subset_univ U)
            have ha : ∑ x ∈ U, (H.degree x : ℝ) * (f x - vU / vV) ^ 2 =
                ∑ x ∈ U, (H.degree x : ℝ) * (1 - vU / vV) ^ 2 :=
              Finset.sum_congr rfl fun x hx => by simp [f, hx]
            have hb : ∑ x ∈ Finset.univ \ U, (H.degree x : ℝ) * (f x - vU / vV) ^ 2 =
                ∑ x ∈ Finset.univ \ U, (H.degree x : ℝ) * (0 - vU / vV) ^ 2 :=
              Finset.sum_congr rfl fun x hx => by simp [f, (Finset.mem_sdiff.mp hx).2]
            linarith
          have hcomp : ∑ x ∈ Finset.univ \ U, (H.degree x : ℝ) = vV - vU := by
            have hs := Finset.sum_sdiff (s₁ := U) (s₂ := Finset.univ)
              (f := fun x : V => (H.degree x : ℝ)) (Finset.subset_univ U)
            linarith
          rw [h1, ← Finset.sum_mul, ← Finset.sum_mul, hcomp]
          field_simp [hvV_pos.ne']
          ring
        have hhalf : 1 / 2 ≤ 1 - vU / vV := by
          have : vU / vV ≤ 1 / 2 := by rw [div_le_iff₀ hvV_pos]; linarith
          linarith
        have hPf := (conditionP_iff_degMean H C_P T).mp hP f
        rw [hvar] at hPf
        rw [hNf]
        nlinarith
    -- Combine Term 1 + Term 2 (from `h52_good U`).
    have hterm2 := h52_good U
    have htail : T ^ (-10 : ℤ) * degNormSq H f ≤ β * Real.log D * dirichletEnergy H f := by
      have hT10_nn : 0 ≤ T ^ (-10 : ℤ) := by
        have hsq : T ^ (-10 : ℤ) = (T ^ (-5 : ℤ)) ^ 2 := by
          rw [← zpow_natCast, ← zpow_mul]; norm_num
        rw [hsq]; exact sq_nonneg _
      have hmul : T ^ (-10 : ℤ) * degNormSq H f ≤
          T ^ (-10 : ℤ) * (2 * C_P * T ^ 2 * dirichletEnergy H f) :=
        mul_le_mul_of_nonneg_left hnorm_le hT10_nn
      have hpow_comb : T ^ (-10 : ℤ) * (2 * C_P * T ^ 2 * dirichletEnergy H f) =
          (2 * C_P * T ^ (-8 : ℤ)) * dirichletEnergy H f := by
        by_cases hT0 : T = 0
        · simp [hT0]
        · have hz : T ^ (-10 : ℤ) * T ^ (2 : ℤ) = T ^ (-8 : ℤ) := by
            rw [← zpow_add₀ hT0]; norm_num
          have hz' : T ^ (-10 : ℤ) * T ^ 2 = T ^ (-8 : ℤ) := by simpa using hz
          calc T ^ (-10 : ℤ) * (2 * C_P * T ^ 2 * dirichletEnergy H f)
              = 2 * C_P * (T ^ (-10 : ℤ) * T ^ 2) * dirichletEnergy H f := by ring
            _ = (2 * C_P * T ^ (-8 : ℤ)) * dirichletEnergy H f := by rw [hz']
      rw [hpow_comb] at hmul
      exact le_trans hmul (mul_le_mul_of_nonneg_right hT_cut (dirichletEnergy_nonneg H f))
    rw [hsum_eq, hdecomp]
    have htri := abs_add_le (degInner H f (fun x => z x - rwOp H z x)) (degInner H f (rwOp H z))
    have h2β : 2 * β * dirichletEnergy H f ≤ 2 * β * Real.log D * dirichletEnergy H f :=
      mul_le_mul_of_nonneg_right (by nlinarith) (dirichletEnergy_nonneg H f)
    have h1β : 0 ≤ β * Real.log D * dirichletEnergy H f :=
      mul_nonneg (mul_nonneg hβ.le (by linarith)) (dirichletEnergy_nonneg H f)
    linarith
  -- Apply `hsmall_bound` to `S` or its complement `Finset.univ \ S`.
  by_cases hvol : 2 * ∑ x ∈ S, (H.degree x : ℝ) ≤ ∑ x : V, (H.degree x : ℝ)
  · rw [← hE_ind S]
    exact hsmall_bound S hvol
  · let Sc : Finset V := Finset.univ \ S
    have hvol_c : 2 * ∑ x ∈ Sc, (H.degree x : ℝ) ≤ ∑ x : V, (H.degree x : ℝ) := by
      have hs := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ)
        (f := fun x : V => (H.degree x : ℝ)) (Finset.subset_univ S)
      linarith
    have hsum_neg : ∑ x ∈ S, partSign L x * ∑ y ∈ H.neighborFinset x, σ x y =
        -(∑ x ∈ Sc, partSign L x * ∑ y ∈ H.neighborFinset x, σ x y) := by
      have hs := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ)
        (f := fun x : V => partSign L x * ∑ y ∈ H.neighborFinset x, σ x y) (Finset.subset_univ S)
      linarith
    have hE_eq : dirichletEnergy H (fun v => if v ∈ Sc then (1 : ℝ) else 0) =
        dirichletEnergy H (fun v => if v ∈ S then (1 : ℝ) else 0) := by
      unfold dirichletEnergy localDirichlet
      congr 1
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [Sc, hx, hy]
    rw [hsum_neg, abs_neg, ← hE_ind S, ← hE_eq]
    exact hsmall_bound Sc hvol_c

/-! ## Section 6: Main Theorems `lemma54_of_conc43_52` and `lemma54_of_52` -/

/-- Pure real-analysis helper for the local Dirichlet bound coefficient in Lemma 5.4. -/
private lemma lemma54_loc_coeff_le {C_P D T : ℝ} {r : ℕ}
    (hC_P : 0 < C_P) (hD_pos : 0 < D) (hDr_big : (30000 : ℝ) ^ 4 * (r : ℝ) ≤ D)
    (hT_ge4 : 4 ≤ T) (hT_ge64CP : 64 * C_P ≤ T) :
    let i_walk : ℕ := Nat.ceil (15 * Real.log T)
    64 * C_P * T ^ 2 * (16 * Real.sqrt ((r : ℝ) / D) / (1 / 8 : ℝ) ^ 2) ^ i_walk ≤ T ^ (-12 : ℤ) := by
  intro i_walk
  have hT_pos : 0 < T := by linarith
  have hbase_le : 16 * Real.sqrt ((r : ℝ) / D) / (1 / 8 : ℝ) ^ 2 ≤ Real.exp (-1) := by
    have hsq : (1024 * Real.sqrt ((r : ℝ) / D)) ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hdiv : (r : ℝ) / D ≤ 1 / (30000 : ℝ) ^ 4 := by
        rw [div_le_div_iff₀ hD_pos (by norm_num)]; linarith
      nlinarith
    have h1024 : 16 * Real.sqrt ((r : ℝ) / D) / (1 / 8 : ℝ) ^ 2 = 1024 * Real.sqrt ((r : ℝ) / D) := by ring
    have h13 : 1024 * Real.sqrt ((r : ℝ) / D) ≤ 1 / 3 := by
      nlinarith [Real.sqrt_nonneg ((r : ℝ) / D)]
    have he13 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
    linarith
  have hpow_le : (16 * Real.sqrt ((r : ℝ) / D) / (1 / 8 : ℝ) ^ 2) ^ i_walk ≤ T ^ (-15 : ℤ) := by
    calc (16 * Real.sqrt ((r : ℝ) / D) / (1 / 8 : ℝ) ^ 2) ^ i_walk
        ≤ (Real.exp (-1)) ^ i_walk := pow_le_pow_left₀ (by positivity) hbase_le i_walk
      _ = Real.exp (-(i_walk : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-(15 * Real.log T)) :=
          Real.exp_le_exp.mpr (neg_le_neg (Nat.le_ceil _))
      _ = T ^ (-15 : ℤ) := by
          rw [show -(15 * Real.log T) = Real.log T * ((-15 : ℤ) : ℝ) by push_cast; ring,
            ← Real.rpow_def_of_pos hT_pos, Real.rpow_intCast]
  have hcoeff_le : 64 * C_P * T ^ 2 * T ^ (-15 : ℤ) ≤ T ^ (-12 : ℤ) := by
    have hrew1 : T ^ 2 * T ^ (-15 : ℤ) = T ^ (-13 : ℤ) := by
      have h := zpow_add₀ hT_pos.ne' (2 : ℤ) (-15 : ℤ)
      norm_num at h
      simpa [zpow_natCast] using h.symm
    have hrew2 : T * T ^ (-13 : ℤ) = T ^ (-12 : ℤ) := by
      have h := zpow_add₀ hT_pos.ne' (1 : ℤ) (-13 : ℤ)
      norm_num at h
      simpa using h.symm
    rw [mul_assoc (64 * C_P), hrew1, ← hrew2]
    exact mul_le_mul_of_nonneg_right hT_ge64CP (zpow_nonneg hT_pos.le _)
  exact le_trans (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hcoeff_le

/-- Pure real-analysis helper for the `β = D^(-1/20)` degree, Event-3 mean, and dependency bounds. -/
private lemma lemma54_beta_bounds {D : ℝ} {L_tr : ℕ}
    (hD_big : (30000 : ℝ) ^ 4 ≤ D) (hL_le : (L_tr : ℝ) ≤ 11 * D ^ ((1 : ℝ) / 20)) :
    let β : ℝ := D ^ (-(1 / 20 : ℝ))
    16 ≤ β * D ∧ 80 * (L_tr : ℝ) / D ≤ β ^ 2 / 2 ∧ 80 * D * (L_tr : ℝ) ≤ D ^ (30 : ℕ) := by
  intro β
  have hD_pos : 0 < D := by linarith [show (16 : ℝ) ≤ (30000 : ℝ) ^ 4 by norm_num]
  have hD1 : 1 ≤ D := by linarith [show (16 : ℝ) ≤ (30000 : ℝ) ^ 4 by norm_num]
  have hD16 : 16 ≤ D := by linarith [show (16 : ℝ) ≤ (30000 : ℝ) ^ 4 by norm_num]
  have hD_half : (30000 : ℝ) ^ 2 ≤ D ^ ((1 : ℝ) / 2) := by
    have h1 : ((30000 : ℝ) ^ 4) ^ ((1 : ℝ) / 2) ≤ D ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (by norm_num) hD_big (by norm_num)
    have h2 : ((30000 : ℝ) ^ 4) ^ ((1 : ℝ) / 2) = (30000 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have hrew : β * D = D ^ ((19 : ℝ) / 20) := by
      simp only [β]
      rw [← Real.rpow_add_one hD_pos.ne']; norm_num
    rw [hrew]
    have hge : D ^ ((1 : ℝ) / 2) ≤ D ^ ((19 : ℝ) / 20) :=
      Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    nlinarith
  · have h880 : 80 * (L_tr : ℝ) ≤ 880 * D ^ ((1 : ℝ) / 20) := by linarith
    have hβ2 : β ^ 2 = D ^ (-(1 / 10 : ℝ)) := by
      simp only [β, ← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]; norm_num
    rw [hβ2, div_le_div_iff₀ hD_pos (by norm_num : (0 : ℝ) < 2)]
    have hprod : D ^ (-(1 / 10 : ℝ)) * D = D ^ ((9 : ℝ) / 10) := by
      rw [← Real.rpow_add_one hD_pos.ne']; norm_num
    rw [hprod]
    have hsplit : D ^ ((9 : ℝ) / 10) = D ^ ((17 : ℝ) / 20) * D ^ ((1 : ℝ) / 20) := by
      rw [← Real.rpow_add hD_pos]; norm_num
    have h17 : (1760 : ℝ) ≤ D ^ ((17 : ℝ) / 20) := by
      have hge : D ^ ((1 : ℝ) / 2) ≤ D ^ ((17 : ℝ) / 20) :=
        Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      nlinarith
    rw [hsplit]
    have hD20 : 0 ≤ D ^ ((1 : ℝ) / 20) := by positivity
    nlinarith
  · have hD20_le : D ^ ((1 : ℝ) / 20) ≤ D := by
      calc D ^ ((1 : ℝ) / 20) ≤ D ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
        _ = D := Real.rpow_one D
    have h880 : 80 * D * (L_tr : ℝ) ≤ 880 * D ^ 2 := by nlinarith
    have hD28 : (880 : ℝ) ≤ D ^ 28 := by
      calc (880 : ℝ) ≤ 16 ^ 28 := by norm_num
        _ ≤ D ^ 28 := pow_le_pow_left₀ (by norm_num) hD16 28
    have hmul := mul_le_mul_of_nonneg_right hD28 (sq_nonneg D)
    have h30 : D ^ 28 * D ^ 2 = D ^ (30 : ℕ) := by rw [← pow_add]
    linarith

/-- Pure real-analysis helper for `2 * C_P * T^(-8) <= β * log D`. -/
private lemma lemma54_T_cut {C_P T D β : ℝ} (hT_ge4 : 4 ≤ T) (hβ_pos : 0 < β)
    (hlogD_ge1 : 1 ≤ Real.log D) (hT_cut_raw : 2 * C_P / (β * Real.log D) + 1 ≤ T) :
    2 * C_P * T ^ (-8 : ℤ) ≤ β * Real.log D := by
  have hT_pos : 0 < T := by linarith
  have hT8 : T ≤ T ^ 8 := by
    have hT2 : 16 ≤ T ^ 2 := by nlinarith
    have hT4 : 256 ≤ T ^ 4 := by nlinarith
    nlinarith
  have hpos : 0 < β * Real.log D := mul_pos hβ_pos (by linarith)
  have h1 : 2 * C_P ≤ β * Real.log D * T := by
    have := (div_le_iff₀ hpos).mp (by linarith : 2 * C_P / (β * Real.log D) ≤ T)
    linarith
  have h2 : 2 * C_P ≤ β * Real.log D * T ^ 8 := by nlinarith
  have hz : T ^ (-8 : ℤ) = (T ^ 8)⁻¹ := by
    rw [zpow_neg, show (8 : ℤ) = ((8 : ℕ) : ℤ) from rfl, zpow_natCast]
  rw [hz, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hT_pos 8)]
  linarith

/-- **Section 5 Lemma 5.4 (Signing any edge subset `F <= E(H)`)**:
conditional on `Conc43Hyp54` and `Lemma52Hyp54`, proves `Spec.Prop_Lemma54`. -/
theorem lemma54_of_conc43_52 (h43 : Conc43Hyp54) (h52 : Lemma52Hyp54) : Spec.Prop_Lemma54 := by
  classical
  obtain ⟨C_52, hC52_pos, h52_body⟩ := h52
  refine ⟨C_52 + 4, by linarith, ?_⟩
  intro ε C_P hε hC_P
  let ξ : ℝ := min (ε / 16) (1 / 16)
  have hξ_pos : 0 < ξ := lt_min (by linarith) (by norm_num)
  have hξ_le_ε : 8 * ξ ≤ ε / 2 := by have := min_le_left (ε / 16) (1 / 16); linarith
  have hξ_le_1 : ξ ≤ 1 / 16 := min_le_right _ _
  obtain ⟨R_Dr52, hR52_ge, h52_Dr⟩ := h52_body C_P (1 / 4) hC_P (by norm_num)
  let R_Dr : ℝ :=
    max (max (max R_Dr52 ((10 * 256 ^ 2 / ξ ^ 2) ^ 2))
             (max ((256 / ξ) ^ 8) ((8 / ε) ^ 20)))
        ((30000 : ℝ) ^ 4)
  have hR_ge16 : 16 ≤ R_Dr := le_trans hR52_ge
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨R_Dr, hR_ge16, ?_⟩
  intro D r hr hDr
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hR_le_D : R_Dr ≤ D := by nlinarith
  have hR52_Dr : R_Dr52 * (r : ℝ) ≤ D := by
    have h1 : R_Dr52 ≤ R_Dr :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    nlinarith
  have hDr_xi : (10 * 256 ^ 2 / ξ ^ 2) ^ 2 * (r : ℝ) ≤ D := by
    have h1 : (10 * 256 ^ 2 / ξ ^ 2) ^ 2 ≤ R_Dr :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    nlinarith
  have hD_xi : (256 / ξ) ^ 8 ≤ D := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hR_le_D))
  have hD_ε : (8 / ε) ^ 20 ≤ D := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hR_le_D))
  have hD_big : (30000 : ℝ) ^ 4 ≤ D := le_trans (le_max_right _ _) hR_le_D
  have hDr_big : (30000 : ℝ) ^ 4 * (r : ℝ) ≤ D := by
    have h1 : (30000 : ℝ) ^ 4 ≤ R_Dr := le_max_right _ _
    nlinarith
  have hD_pos : 0 < D := by linarith [show (16 : ℝ) ≤ (30000 : ℝ) ^ 4 by norm_num]
  have hD1 : 1 ≤ D := by linarith [show (16 : ℝ) ≤ (30000 : ℝ) ^ 4 by norm_num]
  have hD16 : 16 ≤ D := by linarith [show (16 : ℝ) ≤ (30000 : ℝ) ^ 4 by norm_num]
  have hlogD_ge1 : 1 ≤ Real.log D := by
    have he : Real.exp 1 ≤ D := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  obtain ⟨M_g52, T₀52, hMg52_pos, hT₀52_ge, h52_T⟩ := h52_Dr D r hr hR52_Dr
  let β : ℝ := D ^ (-(1 / 20 : ℝ))
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos hD_pos _
  have hβ_le1 : β ≤ 1 := by
    calc β = D ^ (-(1 / 20 : ℝ)) := rfl
      _ ≤ D ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      _ = 1 := Real.rpow_zero D
  have hβ_ge_10 : D ^ (-(1 / 10 : ℝ)) ≤ β :=
    Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
  have h4β_le : 4 * β ≤ ε / 2 := by
    have h1 : ((8 / ε) ^ 20) ^ ((1 : ℝ) / 20) ≤ D ^ ((1 : ℝ) / 20) :=
      Real.rpow_le_rpow (by positivity) hD_ε (by norm_num)
    have h2 : ((8 / ε) ^ 20) ^ ((1 : ℝ) / 20) = 8 / ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [h2] at h1
    have hinv : β = (D ^ ((1 : ℝ) / 20))⁻¹ := Real.rpow_neg hD_pos.le (1 / 20)
    have h3 : β ≤ ε / 8 := by
      rw [hinv]
      have h4 := inv_anti₀ (by positivity : (0 : ℝ) < 8 / ε) h1
      rwa [inv_div] at h4
    linarith
  let L_tr : ℕ := Nat.ceil (10 / β)
  have hL_ge1 : 1 ≤ L_tr := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle : 10 / β ≤ 0 := by simpa [L_tr, h0] using Nat.le_ceil (10 / β)
    linarith [div_pos (by norm_num : (0 : ℝ) < 10) hβ_pos])
  have hL_ge : 10 / β ≤ (L_tr : ℝ) := Nat.le_ceil _
  have hL_le : (L_tr : ℝ) ≤ 11 * D ^ ((1 : ℝ) / 20) := by
    have h1 : (L_tr : ℝ) < 10 / β + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 10 / β = 10 * D ^ ((1 : ℝ) / 20) := by
      simp only [β, Real.rpow_neg hD_pos.le, div_inv_eq_mul]
    have h3 : 1 ≤ D ^ ((1 : ℝ) / 20) := Real.one_le_rpow hD1 (by norm_num)
    linarith
  let C_cls2 : ℕ := 80 * Nat.ceil D * L_tr + 1
  let M_g : ℝ := max M_g52 40
  let T₀ : ℝ := max (max (max T₀52 4) (max (64 * C_P) (C_cls2 : ℝ)))
    (max (max (40 * (L_tr : ℝ) / (β / 2) ^ 2 + 10)
              (4 / ((β ^ 2 / 2) / (C_cls2 : ℝ)) ^ 2 + 10))
         (2 * C_P / (β * Real.log D) + 1))
  refine ⟨M_g, T₀, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 40) (le_max_right _ _),
    le_trans (by norm_num : (2 : ℝ) ≤ 4)
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), ?_⟩
  intro T hT V _ _ _ H _ L R _ _ bp F _ hFH hV_card hcyc hP hdeg
  have hT_ge4 : 4 ≤ T := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hT))
  have hT_ge52 : T₀52 ≤ T := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hT))
  have hT_ge64CP : 64 * C_P ≤ T := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hT))
  have hT_cls : (C_cls2 : ℝ) ≤ T := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hT))
  have hT_ev2 : 40 * (L_tr : ℝ) / (β / 2) ^ 2 + 10 ≤ T :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hT))
  have hT_ev3 : 4 / ((β ^ 2 / 2) / (C_cls2 : ℝ)) ^ 2 + 10 ≤ T :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hT))
  have hT_cut_raw : 2 * C_P / (β * Real.log D) + 1 ≤ T :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT)
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have he : Real.exp 1 ≤ T := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hdeg_pos : ∀ x : V, 0 < H.degree x := fun x => by
    have h1 : (0 : ℝ) < (H.degree x : ℝ) := by linarith [(hdeg x).1]
    exact_mod_cast h1
  -- Cycle condition monotonicity for `M_g52`, `R₀ = ⌈3 ln T⌉`, and `i_walk = ⌈15 ln T⌉`.
  have hcyc_mono : ∀ g₁ g₂ : ℕ, g₁ ≤ g₂ → bp.SatisfiesCycleCond g₂ → bp.SatisfiesCycleCond g₁ :=
    fun _ _ hle hc u p hp hlen => hc u p hp (le_trans hlen hle)
  have hcyc52 : bp.SatisfiesCycleCond (Nat.ceil (M_g52 * Real.log T)) :=
    hcyc_mono _ _ (Nat.ceil_mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))) hcyc
  have hg₀_R₀ : 2 * Nat.ceil (3 * Real.log T) + 1 ≤ Nat.ceil (M_g * Real.log T) := by
    have h1 : (Nat.ceil (3 * Real.log T) : ℝ) < 3 * Real.log T + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have h2 : ((2 * Nat.ceil (3 * Real.log T) + 1 : ℕ) : ℝ) ≤ 40 * Real.log T := by
      push_cast; linarith
    have h3 : 40 * Real.log T ≤ M_g * Real.log T :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
    exact Nat.le_ceil _ |> fun h4 => by
      exact_mod_cast le_trans (le_trans h2 h3) h4
  let i_walk : ℕ := Nat.ceil (15 * Real.log T)
  have hg₀_walk : 2 * i_walk + 1 ≤ Nat.ceil (M_g * Real.log T) := by
    have h1 : (i_walk : ℝ) < 15 * Real.log T + 1 := Nat.ceil_lt_add_one (by linarith)
    have h2 : ((2 * i_walk + 1 : ℕ) : ℝ) ≤ 40 * Real.log T := by
      push_cast; linarith
    have h3 : 40 * Real.log T ≤ M_g * Real.log T :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
    exact_mod_cast le_trans (le_trans h2 h3) (Nat.le_ceil _)
  -- Local Dirichlet energy bound `localDirichlet H x g <= T^(-12) * dirichletEnergy H g` on `L`.
  have hloc : ∀ g ∈ Spec.spectralSubspace H (1 / 8), ∀ x : V,
      localDirichlet H x g ≤ T ^ (-12 : ℤ) * dirichletEnergy H g := by
    intro g hg x
    have h42 := local_dirichlet_bound_42 H L R bp hcyc hg₀_walk hC_P hD_pos (by norm_num) hP hdeg g hg x
    have hstep := lemma54_loc_coeff_le hC_P hD_pos hDr_big hT_ge4 hT_ge64CP
    exact le_trans h42 (mul_le_mul_of_nonneg_right hstep (dirichletEnergy_nonneg H g))
  -- Precomputed `β` bounds (`16 <= β * D`, Event-3 mean, dependency degree).
  obtain ⟨hβD, hmean_ok, hdep_D30⟩ := lemma54_beta_bounds hD_big hL_le
  -- Construct the trail-signing probability space.
  obtain ⟨ts⟩ := exists_trail_signing54 H L R bp F hFH L_tr hL_ge1
  let Q : Fin ts.k → FinProbSpace Bool := fun _ => fairCoin54
  let P : FinProbSpace (Fin ts.k → Bool) := FinProbSpace.pi Q
  -- Deterministic degree balance `|∑ y ∈ H.neighborFinset x, ts.σ ω x y| <= β * d_x` for ALL `ω, x`.
  have hdeg_bal_all : ∀ ω : Fin ts.k → Bool, ∀ x : V,
      |∑ y ∈ H.neighborFinset x, ts.σ ω x y| ≤ β * (H.degree x : ℝ) := by
    have h4_le : ∀ x : V, 4 ≤ β * (H.degree x : ℝ) := fun x => by
      have h1 := mul_le_mul_of_nonneg_left (hdeg x).1 hβ_pos.le
      linarith
    intro ω x
    rcases bp.bipartite.mem_left_or_right x with hxL | hxR
    · exact le_trans (ts.left_bal ω x hxL)
        (block_preserving_signing_beta_bound hβ_pos hL_ge1 hL_ge (h4_le x))
    · exact le_trans (ts.right_bal ω x hxR) (by linarith [h4_le x])
  -- Event 1: spectral norm `<= ξ * D`.
  obtain ⟨bad1, hbad1_prob, hbad1_good⟩ :=
    event1_spectral_norm_prob_lt H L R hr bp hcyc F hFH hξ_pos (by linarith) hT_ge4 hD_big hDr_xi hD_xi
      hV_card hg₀_R₀ (fun x => (hdeg x).2) hL_ge1 hL_le ts
  -- Event 2: `(4.3)` signed energy on `L`.
  obtain ⟨bad2, hbad2_prob, hbad2_good⟩ :=
    event2_energy_on_L_prob_lt h43 H L R bp F hFH hβ_pos hβ_le1 hT_ge4 hV_card hP hdeg_pos
      hloc hL_ge1 hT_ev2 ts
  -- Event 3: `(4.3)` squared signed gradient on `L`.
  obtain ⟨bad3, hbad3_prob, hbad3_good⟩ :=
    event3_grad_sq_on_L_prob_lt h43 H L R bp F hFH hD_pos hβ_pos hβ_le1 hT_ge4 hV_card hP hdeg
      hloc hL_ge1 hmean_ok hT_cls hT_ev3 ts
  -- Event 4: Lemma 5.2 signed-sum bound on `z x ω = partSign L x * (∑ y ~ x, σ ω x y) / d_x`.
  let z : V → (Fin ts.k → Bool) → ℝ := fun x ω =>
    partSign L x * (∑ y ∈ H.neighborFinset x, ts.σ ω x y) / (H.degree x : ℝ)
  have hz_mean : ∀ x : V, P.expect (z x) = 0 := by
    intro x
    have hlin : z x =
        fun ω => (partSign L x / (H.degree x : ℝ)) * ∑ y ∈ H.neighborFinset x, ts.σ ω x y := by
      ext ω; simp only [z]; ring
    rw [hlin, P.expect_smul, P.expect_sum]
    have h0 : ∀ y ∈ H.neighborFinset x, P.expect (fun ω => ts.σ ω x y) = 0 := by
      intro y _
      by_cases hF : F.Adj x y
      · rcases bp.bipartite.edges_between (hFH hF) with ⟨hxL, hyR⟩ | ⟨hxR, hyL⟩
        · let e : BipEdge F (Finset.univ.filter (· ∈ L)) (Finset.univ.filter (· ∈ R)) :=
            ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxL⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyR⟩, hF⟩
          have hrew : (fun ω => ts.σ ω x y) =
              fun ω => ts.baseSign e * (if ω (ts.trailId e) then (1 : ℝ) else -1) := by
            ext ω; rw [ts.σ_edge_eq ω e]; ring
          rw [hrew, P.expect_smul]
          change ts.baseSign e * (FinProbSpace.pi Q).expect _ = 0
          rw [FinProbSpace.pi_expect_coord Q (ts.trailId e) (fun b : Bool => if b then (1 : ℝ) else -1),
            fairCoin54_expect_sign, mul_zero]
        · let e : BipEdge F (Finset.univ.filter (· ∈ L)) (Finset.univ.filter (· ∈ R)) :=
            ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyL⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxR⟩, hF.symm⟩
          have hrew : (fun ω => ts.σ ω x y) =
              fun ω => ts.baseSign e * (if ω (ts.trailId e) then (1 : ℝ) else -1) := by
            ext ω; rw [ts.σ_symm ω x y, ts.σ_edge_eq ω e]; ring
          rw [hrew, P.expect_smul]
          change ts.baseSign e * (FinProbSpace.pi Q).expect _ = 0
          rw [FinProbSpace.pi_expect_coord Q (ts.trailId e) (fun b : Bool => if b then (1 : ℝ) else -1),
            fairCoin54_expect_sign, mul_zero]
      · simp_rw [ts.σ_off_F _ x y hF, P.expect_const]
    rw [Finset.sum_eq_zero h0, mul_zero]
  have hz_le_β : ∀ x : V, ∀ ω : Fin ts.k → Bool, |z x ω| ≤ β := fun x ω => by
    have hps : |partSign L x| = 1 := by unfold partSign; split_ifs <;> norm_num
    have hdx_pos : (0 : ℝ) < (H.degree x : ℝ) := Nat.cast_pos.mpr (hdeg_pos x)
    simp only [z, abs_div, abs_mul, hps, one_mul, abs_of_pos hdx_pos]
    exact (div_le_iff₀ hdx_pos).mpr (hdeg_bal_all ω x)
  have hz_supp : ∀ x : V, ∀ ω₁ ω₂ : Fin ts.k → Bool,
      (∀ t ∈ trailSupp54 ts x, ω₁ t = ω₂ t) → z x ω₁ = z x ω₂ := by
    intro x ω₁ ω₂ hagree
    simp only [z]
    congr 2
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hF : F.Adj x y
    · rcases bp.bipartite.edges_between (hFH hF) with ⟨hxL, hyR⟩ | ⟨hxR, hyL⟩
      · let e : BipEdge F (Finset.univ.filter (· ∈ L)) (Finset.univ.filter (· ∈ R)) :=
          ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxL⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyR⟩, hF⟩
        have ht : ts.trailId e ∈ trailSupp54 ts x :=
          Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, rfl⟩
        rw [ts.σ_edge_eq ω₁ e, ts.σ_edge_eq ω₂ e, hagree (ts.trailId e) ht]
      · let e : BipEdge F (Finset.univ.filter (· ∈ L)) (Finset.univ.filter (· ∈ R)) :=
          ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyL⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxR⟩, hF.symm⟩
        have ht : ts.trailId e ∈ trailSupp54 ts x :=
          Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩, rfl⟩
        rw [ts.σ_symm ω₁ x y, ts.σ_symm ω₂ x y, ts.σ_edge_eq ω₁ e, ts.σ_edge_eq ω₂ e,
          hagree (ts.trailId e) ht]
    · rw [ts.σ_off_F ω₁ x y hF, ts.σ_off_F ω₂ x y hF]
  have hz_dep : ∀ x : V, ((Finset.univ.filter (fun y : V =>
      y ≠ x ∧ ¬ Disjoint (trailSupp54 ts x) (trailSupp54 ts y))).card : ℝ) ≤ D ^ (30 : ℕ) := by
    intro x
    have hsub : Finset.univ.filter (fun y : V =>
        y ≠ x ∧ ¬ Disjoint (trailSupp54 ts x) (trailSupp54 ts y)) ⊆
        Finset.univ.filter (fun y : V => ¬ Disjoint (trailSupp54 ts x) (trailSupp54 ts y)) :=
      fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.2⟩
    have h1 := le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
      (trailSupp54_dep_card_le hFH (fun u => (hdeg u).2) ts x)
    exact le_trans h1 hdep_D30
  have hPz_le : ∀ ω : Fin ts.k → Bool, ∀ x : V, |rwOp H (fun v => z v ω) x| ≤ β := by
    intro ω x
    have hdx_pos : (0 : ℝ) < (H.degree x : ℝ) := Nat.cast_pos.mpr (hdeg_pos x)
    unfold rwOp
    rw [abs_div, abs_of_pos hdx_pos, div_le_iff₀ hdx_pos]
    calc |∑ y ∈ H.neighborFinset x, z y ω|
        ≤ ∑ y ∈ H.neighborFinset x, |z y ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _y ∈ H.neighborFinset x, β := Finset.sum_le_sum fun y _ => hz_le_β y ω
      _ = β * (H.degree x : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, mul_comm]
  let bad4 : Finset (Fin ts.k → Bool) := Finset.univ.filter (fun ω : Fin ts.k → Bool =>
    ∃ S : Finset V,
      let f : V → ℝ := fun v => if v ∈ S then 1 else 0
      C_52 * β * Real.log D * dirichletEnergy H f + T ^ (-10 : ℤ) * degNormSq H f <
        |degInner H f (rwOp H (fun v => z v ω))|)
  have hbad4_prob : P.prob bad4 < 1 / 4 :=
    h52_T T β hT_ge52 hβ_ge_10 hβ_le1 H L R bp Q z (trailSupp54 ts)
      hV_card hcyc52 hP hdeg hz_mean (fun x ω => le_trans (hz_le_β x ω) (by linarith))
      hz_supp hz_dep hPz_le
  -- Union bound over `bad1 ∪ bad2 ∪ bad3 ∪ bad4` gives a single outcome `ω` avoiding all four.
  let badAll : Finset (Fin ts.k → Bool) := bad1 ∪ bad2 ∪ bad3 ∪ bad4
  have hbadAll_lt : P.prob badAll < 1 := by
    have h1 := P.prob_union_le (bad1 ∪ bad2 ∪ bad3) bad4
    have h2 := P.prob_union_le (bad1 ∪ bad2) bad3
    have h3 := P.prob_union_le bad1 bad2
    linarith
  have hgood_pos : 0 < P.prob (Finset.univ \ badAll) := by
    rw [P.prob_compl]; linarith
  obtain ⟨ω, hω_mem, _⟩ := P.exists_pos_of_prob_pos hgood_pos
  have hω_not : ω ∉ badAll := (Finset.mem_sdiff.mp hω_mem).2
  have hω1 : ω ∉ bad1 := fun h => hω_not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  have hω2 : ω ∉ bad2 := fun h => hω_not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  have hω3 : ω ∉ bad3 := fun h => hω_not (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hω4 : ω ∉ bad4 := fun h => hω_not (Finset.mem_union_right _ h)
  -- Verify all 7 properties of `Spec.Prop_Lemma54` for `ts.σ ω`.
  have hσ_supp : ∀ u v : V, ¬ H.Adj u v → ts.σ ω u v = 0 := fun u v hna =>
    ts.σ_off_F ω u v (fun hF => hna (hFH hF))
  have hT_cut : 2 * C_P * T ^ (-8 : ℤ) ≤ β * Real.log D :=
    lemma54_T_cut hT_ge4 hβ_pos hlogD_ge1 hT_cut_raw
  refine ⟨ts.σ ω, ts.σ_symm ω, ts.σ_on_F ω, ts.σ_off_F ω, ts.block_bal ω, hdeg_bal_all ω, ?_, ?_⟩
  · -- `(5.3)`: Dirichlet energy bound.
    intro f
    exact energy_closure_53 H hD_pos hβ_pos.le hξ_pos.le (fun x => (hdeg x).1) (ε := ε)
      (by linarith) (ts.σ ω) (ts.σ_symm ω) hσ_supp (hdeg_bal_all ω) (hbad1_good ω hω1)
      (hbad2_good ω hω2) (hbad3_good ω hω3) f
  · -- `(5.4)`: Cut discrepancy bound.
    refine cut_closure_54 H L R bp.bipartite hD_pos hlogD_ge1 hβ_pos hP (fun x => (hdeg x).1)
      hT_cut (ts.σ ω) (ts.σ_symm ω) (hdeg_bal_all ω) ?_
    intro S
    dsimp only
    by_contra hgt
    push Not at hgt
    exact hω4 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, S, hgt⟩)

/-- **Section 5 Lemma 5.4** conditional solely on `Lemma52Hyp54` (with `(4.3)` discharged
directly from `Conc43`). -/
theorem lemma54_of_52 (h52 : Lemma52Hyp54) : Spec.Prop_Lemma54 :=
  lemma54_of_conc43_52 conc43Hyp54_proved h52

end Conjectures.Erdos.P585
