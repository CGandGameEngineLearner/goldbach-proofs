import Mathlib
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothLowerA4

open scoped BigOperators Real Matrix Classical
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy
open FerroPermCmp

/-!
Window lower bound Case A, Part 5: top-sector projection (`projTopC`),
perpendicular bound (`proj_perp_le`), Jensen-Bessel bound (`top_proj_W_lower`),
and `window_lower_A`.
-/

namespace FerroHelix

section LowerA

/-! ### 4. Top-sector projection lower bound and `W_p` Jensen-Bessel bound -/

/-- Projection onto `ker LpC` in sector `p` via the orthonormal eigenbasis `kBasis (torus l) p`. -/
noncomputable def projTopC (l p : ℕ) (ψ : CState l) : CState l :=
  fun A => ∑ i : Fin (kDim (torus l) p),
    (∑ B : HSec (torus l) p, ((kBasis (torus l) p i).1.ofLp B : ℂ) * ψ B.1) *
    (if h : A.card = p then ((kBasis (torus l) p i).1.ofLp ⟨A, h⟩ : ℂ) else 0)

lemma projTopC_supp {l p : ℕ} (ψ : CState l) (A : Config (torus l)) (hA : A.card ≠ p) :
    projTopC l p ψ A = 0 := by
  unfold projTopC; exact Finset.sum_eq_zero fun i _ => by simp [hA]

private lemma kBasis_dot {l p : ℕ} (i j : Fin (kDim (torus l) p)) :
    ∑ A : HSec (torus l) p, (kBasis (torus l) p i).1.ofLp A * (kBasis (torus l) p j).1.ofLp A =
    if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; rw [ite_eq_left rfl]
    have h1 := (kBasis (torus l) p).orthonormal.1 i
    have h2 := euc_norm_sq_eq_dot (kBasis (torus l) p i).1
    change ‖kBasis (torus l) p i‖ ^ 2 = _ at h2
    rw [h1, one_pow] at h2
    exact h2.symm
  · rw [ite_eq_right h]
    have h1 := (kBasis (torus l) p).orthonormal.2 h
    change inner ℝ (kBasis (torus l) p i).1 (kBasis (torus l) p j).1 = 0 at h1
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h1

private lemma kBasis_real_repr {l p : ℕ} (w : HSec (torus l) p → ℝ) (hw : w ∈ KSub (torus l) p) (A : HSec (torus l) p) :
    ∑ i : Fin (kDim (torus l) p), (∑ B, (kBasis (torus l) p i).1.ofLp B * w B) * (kBasis (torus l) p i).1.ofLp A = w A := by
  have hwk : toEuc (torus l) p w ∈ KEuc (torus l) p := ⟨w, hw, rfl⟩
  have hre := (kBasis (torus l) p).sum_repr' ⟨toEuc (torus l) p w, hwk⟩
  have hx := congr_fun (congrArg (fun z : KEuc (torus l) p => z.1.ofLp) hre) A
  have hinner : ∀ i : Fin (kDim (torus l) p),
      inner ℝ (kBasis (torus l) p i) ⟨toEuc (torus l) p w, hwk⟩ =
      ∑ B, (kBasis (torus l) p i).1.ofLp B * w B := fun i => by
    change inner ℝ (kBasis (torus l) p i).1 (toEuc (torus l) p w) = _
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; unfold dotProduct
    exact Finset.sum_congr rfl fun B _ => mul_comm _ _
  have hsum : (∑ i : Fin (kDim (torus l) p),
      inner ℝ (kBasis (torus l) p i) ⟨toEuc (torus l) p w, hwk⟩ • kBasis (torus l) p i).1.ofLp A =
      ∑ i : Fin (kDim (torus l) p), (∑ B, (kBasis (torus l) p i).1.ofLp B * w B) * (kBasis (torus l) p i).1.ofLp A := by
    have h1 : (∑ i, inner ℝ (kBasis (torus l) p i) ⟨toEuc (torus l) p w, hwk⟩ • kBasis (torus l) p i).1.ofLp =
        ∑ i, inner ℝ (kBasis (torus l) p i) ⟨toEuc (torus l) p w, hwk⟩ • (kBasis (torus l) p i).1.ofLp := by
      simp [SetLike.val_smul]
    rw [h1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, hinner i]
  exact hsum.symm.trans hx

private lemma kBasis_proj_energy_le_real {l p : ℕ} (u : HSec (torus l) p → ℝ) :
    ∑ i : Fin (kDim (torus l) p), kEval (torus l) p i *
      (∑ B : HSec (torus l) p, (kBasis (torus l) p i).1.ofLp B * u B) ^ 2 ≤
    dotProduct u (HMat (torus l) p *ᵥ u) := by
  let b : Fin (kDim (torus l) p) → HSec (torus l) p → ℝ := fun i => (kBasis (torus l) p i).1.ofLp
  let P_u : HSec (torus l) p → ℝ := fun A =>
    ∑ i : Fin (kDim (torus l) p), (∑ B, b i B * u B) * b i A
  have hHP_eq : HMat (torus l) p *ᵥ P_u = ∑ i : Fin (kDim (torus l) p),
      (kEval (torus l) p i * ∑ B, b i B * u B) • b i := by
    have hP_sm : P_u = ∑ i, (∑ B, b i B * u B) • b i := by
      funext A; simp [P_u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hP_sm, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, show HMat (torus l) p *ᵥ b i = kEval (torus l) p i • b i from HK_kBasis _ _ _, smul_smul, mul_comm]
  have hP_dot_b : ∀ i, dotProduct P_u (b i) = ∑ B, b i B * u B := fun i => by
    calc dotProduct P_u (b i)
        = ∑ A, ∑ j, (∑ B, b j B * u B) * (b j A * b i A) := by
            unfold dotProduct; refine Finset.sum_congr rfl fun A _ => ?_
            dsimp [P_u]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
      _ = ∑ j, (∑ B, b j B * u B) * ∑ A, b j A * b i A := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ j, (∑ B, b j B * u B) * (if j = i then 1 else 0) :=
            Finset.sum_congr rfl fun j _ => by rw [show ∑ A, b j A * b i A = if j = i then 1 else 0 from kBasis_dot j i]
      _ = ∑ B, b i B * u B := by simp
  have hst : (HMat (torus l) p)ᵀ = HMat (torus l) p := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact (HMat_isHermitian (torus l) p).eq
  have hdiff_orth : dotProduct P_u (HMat (torus l) p *ᵥ (u - P_u)) = 0 := by
    have h1 : dotProduct P_u (HMat (torus l) p *ᵥ (u - P_u)) = dotProduct (HMat (torus l) p *ᵥ P_u) (u - P_u) := by
      calc dotProduct P_u (HMat (torus l) p *ᵥ (u - P_u))
          = dotProduct (u - P_u) ((HMat (torus l) p)ᵀ *ᵥ P_u) := by
              rw [dotProduct_comm, ← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec]
        _ = dotProduct (HMat (torus l) p *ᵥ P_u) (u - P_u) := by rw [hst, dotProduct_comm]
    rw [h1, hHP_eq, dotProduct_comm, dotProduct_sum]; refine Finset.sum_eq_zero fun i _ => ?_
    rw [dotProduct_smul, smul_eq_mul, sub_dotProduct, dotProduct_comm u (b i), hP_dot_b i]
    have h2 : dotProduct (b i) u = ∑ B, b i B * u B := rfl
    rw [h2, sub_self, mul_zero]
  have hsplit : dotProduct u (HMat (torus l) p *ᵥ u) =
      dotProduct P_u (HMat (torus l) p *ᵥ P_u) +
      dotProduct (u - P_u) (HMat (torus l) p *ᵥ (u - P_u)) := by
    have hu : u = P_u + (u - P_u) := by abel
    conv_lhs => rw [hu, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    have hsym : dotProduct (u - P_u) (HMat (torus l) p *ᵥ P_u) =
        dotProduct P_u (HMat (torus l) p *ᵥ (u - P_u)) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hst, dotProduct_comm]
    linarith only [hdiff_orth, hsym]
  have hP_en : dotProduct P_u (HMat (torus l) p *ᵥ P_u) =
      ∑ i, kEval (torus l) p i * (∑ B, b i B * u B) ^ 2 := by
    rw [hHP_eq, dotProduct_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_smul, smul_eq_mul, hP_dot_b i]; ring
  linarith only [hsplit, hP_en, quad_HMat_nonneg (u - P_u)]

lemma projTopC_energy_le {l p : ℕ} (_hp : 2 * p ≤ V (torus l)) {ψ : CState l}
    (hsupp : ∀ A, A.card ≠ p → ψ A = 0) :
    let e := fun i : Fin (kDim (torus l) p) =>
      ∑ B : HSec (torus l) p, ((kBasis (torus l) p i).1.ofLp B : ℂ) * ψ B.1
    (∑ i : Fin (kDim (torus l) p), kEval (torus l) p i * ‖e i‖ ^ 2) ≤ hFormC ψ ∧
    cnormSq (projTopC l p ψ) = ∑ i : Fin (kDim (torus l) p), ‖e i‖ ^ 2 := by
  intro e
  constructor
  · have hre_im : ∀ i, ‖e i‖ ^ 2 =
        (∑ B : HSec (torus l) p, (kBasis (torus l) p i).1.ofLp B * (ψ B.1).re) ^ 2 +
        (∑ B : HSec (torus l) p, (kBasis (torus l) p i).1.ofLp B * (ψ B.1).im) ^ 2 := fun i => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (e i).re = ∑ B, (kBasis (torus l) p i).1.ofLp B * (ψ B.1).re := by
        dsimp [e]; rw [Complex.re_sum]; exact Finset.sum_congr rfl fun _ _ => by simp
      have him : (e i).im = ∑ B, (kBasis (torus l) p i).1.ofLp B * (ψ B.1).im := by
        dsimp [e]; rw [Complex.im_sum]; exact Finset.sum_congr rfl fun _ _ => by simp
      rw [hre, him]; ring
    simp_rw [hre_im, mul_add, Finset.sum_add_distrib]
    have hre_l := kBasis_proj_energy_le_real (fun B : HSec (torus l) p => (ψ B.1).re)
    have him_l := kBasis_proj_energy_le_real (fun B : HSec (torus l) p => (ψ B.1).im)
    refine (show (∑ i, kEval (torus l) p i * (∑ B, (kBasis (torus l) p i).1.ofLp B * (ψ B.1).re) ^ 2) +
        (∑ i, kEval (torus l) p i * (∑ B, (kBasis (torus l) p i).1.ofLp B * (ψ B.1).im) ^ 2) ≤
        dotProduct (fun B : HSec (torus l) p => (ψ B.1).re) (HMat (torus l) p *ᵥ fun B => (ψ B.1).re) +
        dotProduct (fun B : HSec (torus l) p => (ψ B.1).im) (HMat (torus l) p *ᵥ fun B => (ψ B.1).im)
      by linarith only [hre_l, him_l]).trans_eq ?_
    rw [quad_HMat, quad_HMat]; unfold hFormC
    have hq_eq : ∀ (r : Config (torus l) → ℝ), (∀ A, A.card ≠ p → r A = 0) →
        ∑ e : E (torus l), ∑ A : HSec (torus l) p, (r (permAction (Equiv.swap e.1 (tip e)) A).1 - r A.1) ^ 2 =
        ∑ e : E (torus l), ∑ A : Config (torus l), (r (exchange e A) - r A) ^ 2 := fun r hr =>
      Finset.sum_congr rfl fun e _ => by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun A : Config (torus l) => A.card = p))
          (fun A _ hna => by
            have hc : A.card ≠ p := fun h => hna (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hc' : (exchange e A).card ≠ p := by
              have : (exchange e A).card = A.card := Finset.card_image_of_injective A (Equiv.injective _)
              rwa [this]
            simp [hr _ hc, hr _ hc'])]
        exact Finset.sum_bij (fun A _ => A.1)
          (fun A _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun A hA => ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
    have hcr : ∀ (e : E (torus l)) (A : Config (torus l)),
        ((ψ (exchange e A)).re - (ψ A).re) ^ 2 + ((ψ (exchange e A)).im - (ψ A).im) ^ 2 =
        ‖ψ (exchange e A) - ψ A‖ ^ 2 := fun e A => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
    rw [← mul_add, hq_eq (fun A => (ψ A).re) (fun A hA => by rw [hsupp A hA]; rfl),
      hq_eq (fun A => (ψ A).im) (fun A hA => by rw [hsupp A hA]; rfl), ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun A _ => hcr e A
  · unfold cnormSq projTopC
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun A : Config (torus l) => A.card = p))
      (fun A _ hna => by
        have hc : A.card ≠ p := fun h => hna (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [hc])]
    have heq : ∑ A ∈ Finset.univ.filter (fun A : Config (torus l) => A.card = p),
          ‖∑ i, e i * (if h : A.card = p then ((kBasis (torus l) p i).1.ofLp ⟨A, h⟩ : ℂ) else 0)‖ ^ 2 =
        ∑ A : HSec (torus l) p, ‖∑ i, e i * ((kBasis (torus l) p i).1.ofLp A : ℂ)‖ ^ 2 :=
      (Finset.sum_bij (fun A _ => A.1)
        (fun A _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun A hA => ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
        (fun A _ => by simp [A.2])).symm
    rw [heq]
    have hC : (∑ A : HSec (torus l) p, ((‖∑ i, e i * ((kBasis (torus l) p i).1.ofLp A : ℂ)‖ ^ 2 : ℝ) : ℂ)) =
        ∑ i, (‖e i‖ ^ 2 : ℂ) := by
      have hn : ∀ u : ℂ, ((‖u‖ ^ 2 : ℝ) : ℂ) = star u * u := fun u => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hC' : (∑ A : HSec (torus l) p, ((‖∑ i, e i * ((kBasis (torus l) p i).1.ofLp A : ℂ)‖ ^ 2 : ℝ) : ℂ)) =
          ∑ i, ((‖e i‖ ^ 2 : ℝ) : ℂ) := by
        simp_rw [hn, star_sum, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm, Finset.sum_eq_single i]
        · have hor : ∑ A : HSec (torus l) p,
              ((kBasis (torus l) p i).1.ofLp A : ℂ) * ((kBasis (torus l) p i).1.ofLp A : ℂ) = 1 := by
            have := kBasis_dot i i; rw [ite_eq_left rfl] at this; exact_mod_cast this
          calc ∑ A, star (e i * ((kBasis (torus l) p i).1.ofLp A : ℂ)) * (e i * ((kBasis (torus l) p i).1.ofLp A : ℂ))
              = (star (e i) * e i) * ∑ A, ((kBasis (torus l) p i).1.ofLp A : ℂ) * ((kBasis (torus l) p i).1.ofLp A : ℂ) := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [star_mul]; ring
            _ = star (e i) * e i := by rw [hor, mul_one]
        · intro j _ hne
          have ho : ∑ A : HSec (torus l) p,
              ((kBasis (torus l) p i).1.ofLp A : ℂ) * ((kBasis (torus l) p j).1.ofLp A : ℂ) = 0 := by
            have := kBasis_dot i j; rw [ite_eq_right (Ne.symm hne)] at this; exact_mod_cast this
          calc ∑ A, star (e i * ((kBasis (torus l) p i).1.ofLp A : ℂ)) * (e j * ((kBasis (torus l) p j).1.ofLp A : ℂ))
              = (star (e i) * e j) * ∑ A, ((kBasis (torus l) p i).1.ofLp A : ℂ) * ((kBasis (torus l) p j).1.ofLp A : ℂ) := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [star_mul]; ring
            _ = 0 := by rw [ho, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      simpa only [Complex.ofReal_pow] using hC'
    have hre := congrArg Complex.re hC
    simp only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
    exact hre

private lemma sp_mass_lower {l q : ℕ} (hp : 2 * (q + 1) ≤ V (torus l))
    (y : HSec (torus l) q → ℝ) :
    ((V (torus l) : ℝ) - 2 * q) * mass (Sm (torus l) q y) ≤
    mass (Sp (torus l) q (Sm (torus l) q y)) := by
  set r : HSec (torus l) (q + 1) → ℝ := Sm (torus l) q y
  cases q with
  | zero =>
    have h0 : Sp (torus l) 0 r = (V (torus l) : ℝ) • y := FerroSpinGap.Sp_Sm_comm_zero l y
    have heq : mass r = (V (torus l) : ℝ) * mass y := by
      unfold mass; rw [show dotProduct r r = dotProduct (Sp (torus l) 0 r) y from by
        dsimp [r]; rw [Sp_Sm_adjoint], h0, smul_dotProduct, smul_eq_mul]
    have hsr : mass (Sp (torus l) 0 r) = (V (torus l) : ℝ) ^ 2 * mass y := by
      unfold mass; rw [h0, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    rw [heq, hsr]; simp only [Nat.cast_zero, mul_zero, sub_zero]
    nlinarith only [Nat.cast_nonneg (α := ℝ) (V (torus l)), mass_nn y]
  | succ q' =>
    let C : ℝ := (V (torus l) : ℝ) - 2 * (q' + 1)
    have hC_pos : 0 < C := by
      have : 2 * ((q' : ℝ) + 2) ≤ (V (torus l) : ℝ) := by exact_mod_cast hp
      dsimp [C]; linarith
    have hlo_y : C * mass y ≤ mass r := by
      have h : Sp (torus l) (q' + 1) r = Sm (torus l) q' (Sp (torus l) q' y) + C • y :=
        FerroSpinGap.Sp_Sm_comm_succ l q' y
      have hdot := congrArg (dotProduct y) h
      have hlhs : dotProduct y (Sp (torus l) (q' + 1) r) = mass r := by
        unfold mass; rw [dotProduct_comm, Sp_Sm_adjoint]
      have hterm1 : dotProduct y (Sm (torus l) q' (Sp (torus l) q' y)) = mass (Sp (torus l) q' y) := by
        unfold mass; rw [← Sp_Sm_adjoint]
      have hterm2 : dotProduct y (C • y) = C * mass y := by
        unfold mass; rw [dotProduct_smul, smul_eq_mul]
      rw [dotProduct_add, hterm1, hterm2] at hdot
      linarith only [hdot, hlhs, mass_nn (Sp (torus l) q' y)]
    have hcs_gen : ∀ {α : Type} [Fintype α] (a c : α → ℝ), (dotProduct a c) ^ 2 ≤ mass a * mass c :=
      fun a c => by
        unfold mass dotProduct
        simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a c
    have he1 : dotProduct (Sp (torus l) (q' + 1) r) y = mass r := by unfold mass; exact Sp_Sm_adjoint (torus l) (q' + 1) r y
    have hsq : (mass r) ^ 2 ≤ mass (Sp (torus l) (q' + 1) r) * mass y := by
      have := hcs_gen (Sp (torus l) (q' + 1) r) y; rwa [he1] at this
    have hCeq : (V (torus l) : ℝ) - 2 * ↑(q' + 1) = C := by push_cast; rfl
    rw [hCeq]
    by_cases hr0 : mass r = 0
    · rw [hr0, mul_zero]; exact mass_nn _
    · have hrp : 0 < mass r := lt_of_le_of_ne (mass_nn r) (Ne.symm hr0)
      have hmul : C * (mass r) ^ 2 ≤ mass (Sp (torus l) (q' + 1) r) * (C * mass y) := by
        have := mul_le_mul_of_nonneg_left hsq hC_pos.le; linarith only [this]
      have hmul2 : mass (Sp (torus l) (q' + 1) r) * (C * mass y) ≤ mass (Sp (torus l) (q' + 1) r) * mass r :=
        mul_le_mul_of_nonneg_left hlo_y (mass_nn _)
      nlinarith only [hmul, hmul2, hrp]

private lemma proj_perp_real_le_succ {l q : ℕ} (hp : 2 * (q + 1) ≤ V (torus l))
    (u : HSec (torus l) (q + 1) → ℝ) :
    let Pu : HSec (torus l) (q + 1) → ℝ := fun A =>
      ∑ i, (∑ B, (kBasis (torus l) (q + 1) i).1.ofLp B * u B) * (kBasis (torus l) (q + 1) i).1.ofLp A
    mass u - mass Pu ≤ mass (Sp (torus l) q u) / ((V (torus l) : ℝ) - 2 * (q + 1) + 2) := by
  intro Pu
  let b : Fin (kDim (torus l) (q + 1)) → HSec (torus l) (q + 1) → ℝ := fun i => (kBasis (torus l) (q + 1) i).1.ofLp
  let r : HSec (torus l) (q + 1) → ℝ := u - Pu
  have hr_orth : ∀ w ∈ KSub (torus l) (q + 1), dotProduct r w = 0 := by
    intro w hw
    have hw_exp : ∀ A, w A = ∑ i, (∑ B, b i B * w B) * b i A := fun A => (kBasis_real_repr w hw A).symm
    have hr_b : ∀ i, dotProduct r (b i) = 0 := fun i => by
      dsimp [r]; rw [sub_dotProduct, sub_eq_zero]
      have hP : dotProduct Pu (b i) = ∑ B, b i B * u B := by
        calc dotProduct Pu (b i)
            = ∑ A, ∑ j, (∑ B, b j B * u B) * (b j A * b i A) := by
                unfold dotProduct; refine Finset.sum_congr rfl fun A _ => ?_
                dsimp [Pu, b]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
          _ = ∑ j, (∑ B, b j B * u B) * ∑ A, b j A * b i A := by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ j, (∑ B, b j B * u B) * (if j = i then 1 else 0) :=
                Finset.sum_congr rfl fun j _ => by rw [show ∑ A, b j A * b i A = if j = i then 1 else 0 from kBasis_dot j i]
          _ = ∑ B, b i B * u B := by simp
      rw [hP]; exact dotProduct_comm u (b i)
    have : dotProduct r w = ∑ i, (∑ B, b i B * w B) * dotProduct r (b i) := by
      unfold dotProduct; conv_lhs => arg 2; ext A; rw [hw_exp A, Finset.mul_sum]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this]; exact Finset.sum_eq_zero fun i _ => by rw [hr_b i, mul_zero]
  have hr_mem : r ∈ LinearMap.range (Sm (torus l) q) := by
    let eE := (WithLp.linearEquiv 2 ℝ (HSec (torus l) (q + 1) → ℝ)).symm
    let rE : EuclideanSpace ℝ (HSec (torus l) (q + 1)) := eE r
    let R_sub : Submodule ℝ (EuclideanSpace ℝ (HSec (torus l) (q + 1))) :=
      Submodule.map eE.toLinearMap (LinearMap.range (Sm (torus l) q))
    have hK_orth : R_subᗮ = KEuc (torus l) (q + 1) := by
      ext v; simp only [Submodule.mem_orthogonal, R_sub, Submodule.mem_map, KEuc]
      constructor
      · intro hv; refine ⟨v.ofLp, ?_, rfl⟩
        change Sp (torus l) q v.ofLp = 0; funext B
        have h0 : dotProduct (Sp (torus l) q v.ofLp) (Pi.single B 1) = 0 := by
          rw [Sp_Sm_adjoint]
          have := hv (eE (Sm (torus l) q (Pi.single B 1)))
            ⟨Sm (torus l) q (Pi.single B 1), ⟨Pi.single B 1, rfl⟩, rfl⟩
          simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm, eE] using this
        simpa [dotProduct, Pi.single_apply] using h0
      · rintro ⟨w, hw, rfl⟩ u ⟨_, ⟨y, rfl⟩, rfl⟩
        have h0 : dotProduct (Sm (torus l) q y) w = 0 := by
          rw [dotProduct_comm, ← Sp_Sm_adjoint, show Sp (torus l) q w = 0 from hw]; simp
        simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm, eE, toEuc] using h0
    have hr_in : rE ∈ R_sub := by
      rw [← Submodule.orthogonal_orthogonal R_sub, hK_orth]; intro v hv
      obtain ⟨w, hw, rfl⟩ := hv
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm, rE, eE, toEuc] using hr_orth w hw
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hr_in
    exact ⟨y, congrArg WithLp.ofLp hy⟩
  obtain ⟨y, hy⟩ := hr_mem
  have hsp_eq : Sp (torus l) q r = Sp (torus l) q u := by
    have hPu0 : Sp (torus l) q Pu = 0 := by
      have hP_sm : Pu = ∑ i, (∑ B, b i B * u B) • b i := by
        funext A; simp [Pu, b, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hP_sm, map_sum]; exact Finset.sum_eq_zero fun i _ => by
        rw [map_smul]
        obtain ⟨w, hw, he⟩ := (kBasis (torus l) (q + 1) i).2
        rw [show b i = w from (congrArg WithLp.ofLp he).symm,
          show Sp (torus l) q w = 0 from hw, smul_zero]
    dsimp [r]; rw [map_sub, hPu0, sub_zero]
  have hlb : ((V (torus l) : ℝ) - 2 * q) * mass r ≤ mass (Sp (torus l) q r) := by
    rw [← hy]; exact sp_mass_lower hp y
  have hpy : mass u = mass Pu + mass r := by
    have hpr : dotProduct Pu r = 0 := by
      have : toEuc (torus l) (q + 1) Pu ∈ KEuc (torus l) (q + 1) := by
        have he : toEuc (torus l) (q + 1) Pu = ∑ i, (∑ B, b i B * u B) • (kBasis (torus l) (q + 1) i).1 := by
          ext A; simp [toEuc, Pu, b, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [he]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (kBasis (torus l) (q + 1) i).2
      obtain ⟨w, hw, he⟩ := this
      rw [dotProduct_comm, show Pu = w from (congrArg WithLp.ofLp he).symm]; exact hr_orth w hw
    unfold mass; conv_lhs => rw [show u = Pu + r by dsimp [r]; abel]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hpr, dotProduct_comm r Pu, hpr]; ring
  have hden_pos : (0 : ℝ) < (V (torus l) : ℝ) - 2 * (q + 1) + 2 := by
    have hq' : 2 * ((q : ℝ) + 1) ≤ (V (torus l) : ℝ) := by exact_mod_cast hp
    linarith
  have hsub_eq : mass u - mass Pu = mass r := by linarith only [hpy]
  rw [hsub_eq, le_div_iff₀ hden_pos, ← hsp_eq]
  have : (V (torus l) : ℝ) - 2 * (q + 1) + 2 = (V (torus l) : ℝ) - 2 * q := by push_cast; ring
  rw [this]; linarith only [hlb]

/-- Perpendicular weight bound: `‖ψ‖² - ‖projTopC ψ‖² ≤ ‖LpC ψ‖² / (V - 2p + 2)`. -/
lemma proj_perp_le {l p : ℕ} (hp : 2 * p ≤ V (torus l)) {ψ : CState l}
    (hsupp : ∀ A, A.card ≠ p → ψ A = 0) :
    cnormSq ψ - cnormSq (projTopC l p ψ) ≤
      cnormSq (LpC ψ) / ((V (torus l) : ℝ) - 2 * p + 2) := by
  have hden_pos : (0 : ℝ) < (V (torus l) : ℝ) - 2 * p + 2 := by
    have hp' : 2 * (p : ℝ) ≤ (V (torus l) : ℝ) := by exact_mod_cast hp
    linarith
  have hcnorm_ψ : cnormSq ψ = mass (fun B : HSec (torus l) p => (ψ B.1).re) +
      mass (fun B : HSec (torus l) p => (ψ B.1).im) := by
    unfold cnormSq mass dotProduct
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun A : Config (torus l) => A.card = p))
      (fun A _ hna => by rw [hsupp A (fun h => hna (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))]; simp)]
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_bij (fun B _ => B.1) (fun B _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.2⟩)
      (fun _ _ _ _ h => Subtype.ext h) (fun A hA => ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
      (fun B _ => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply])).symm
  have hcnorm_P : cnormSq (projTopC l p ψ) =
      mass (fun A : HSec (torus l) p => ∑ i, (∑ B, (kBasis (torus l) p i).1.ofLp B * (ψ B.1).re) * (kBasis (torus l) p i).1.ofLp A) +
      mass (fun A : HSec (torus l) p => ∑ i, (∑ B, (kBasis (torus l) p i).1.ofLp B * (ψ B.1).im) * (kBasis (torus l) p i).1.ofLp A) := by
    unfold cnormSq projTopC mass dotProduct
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun A : Config (torus l) => A.card = p))
      (fun A _ hna => by simp [show A.card ≠ p from fun h => hna (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)])]
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_bij (fun A _ => A.1) (fun A _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2⟩)
      (fun _ _ _ _ h => Subtype.ext h) (fun A hA => ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
      (fun A _ => by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
        have hre : ∀ i : Fin (kDim (torus l) p),
            ((∑ B : HSec (torus l) p, ((kBasis (torus l) p i).1.ofLp B : ℂ) * ψ B.1) *
              (if h : A.1.card = p then ((kBasis (torus l) p i).1.ofLp ⟨A.1, h⟩ : ℂ) else 0)).re =
            (∑ B, (kBasis (torus l) p i).1.ofLp B * (ψ B.1).re) * (kBasis (torus l) p i).1.ofLp A := fun i => by
          rw [dite_eq_left A.2]; simp [Complex.mul_re, Complex.re_sum]
        have him : ∀ i : Fin (kDim (torus l) p),
            ((∑ B : HSec (torus l) p, ((kBasis (torus l) p i).1.ofLp B : ℂ) * ψ B.1) *
              (if h : A.1.card = p then ((kBasis (torus l) p i).1.ofLp ⟨A.1, h⟩ : ℂ) else 0)).im =
            (∑ B, (kBasis (torus l) p i).1.ofLp B * (ψ B.1).im) * (kBasis (torus l) p i).1.ofLp A := fun i => by
          rw [dite_eq_left A.2]; simp [Complex.mul_im, Complex.im_sum]
        simp_rw [hre, him])).symm
  rw [hcnorm_ψ, hcnorm_P]
  cases p with
  | zero =>
    have hre_eq : (fun A : HSec (torus l) 0 => ∑ i, (∑ B, (kBasis (torus l) 0 i).1.ofLp B * (ψ B.1).re) * (kBasis (torus l) 0 i).1.ofLp A) =
        fun B => (ψ B.1).re := funext fun A => kBasis_real_repr _ Submodule.mem_top A
    have him_eq : (fun A : HSec (torus l) 0 => ∑ i, (∑ B, (kBasis (torus l) 0 i).1.ofLp B * (ψ B.1).im) * (kBasis (torus l) 0 i).1.ofLp A) =
        fun B => (ψ B.1).im := funext fun A => kBasis_real_repr _ Submodule.mem_top A
    rw [hre_eq, him_eq, sub_self]; exact div_nonneg (cnormSq_nonneg (LpC ψ)) hden_pos.le
  | succ q =>
    have hr1 := proj_perp_real_le_succ hp (fun B : HSec (torus l) (q + 1) => (ψ B.1).re)
    have hi1 := proj_perp_real_le_succ hp (fun B : HSec (torus l) (q + 1) => (ψ B.1).im)
    dsimp only at hr1 hi1
    have hsum : (mass (fun B : HSec (torus l) (q + 1) => (ψ B.1).re) + mass (fun B : HSec (torus l) (q + 1) => (ψ B.1).im)) -
        (mass (fun A => ∑ i, (∑ B, (kBasis (torus l) (q + 1) i).1.ofLp B * (ψ B.1).re) * (kBasis (torus l) (q + 1) i).1.ofLp A) +
         mass (fun A => ∑ i, (∑ B, (kBasis (torus l) (q + 1) i).1.ofLp B * (ψ B.1).im) * (kBasis (torus l) (q + 1) i).1.ofLp A)) ≤
        (mass (Sp (torus l) q (fun B => (ψ B.1).re)) + mass (Sp (torus l) q (fun B => (ψ B.1).im))) /
          ((V (torus l) : ℝ) - 2 * (q + 1) + 2) := by
      rw [add_div]; linarith only [hr1, hi1]
    have hLp_eq : mass (Sp (torus l) q (fun B => (ψ B.1).re)) +
        mass (Sp (torus l) q (fun B => (ψ B.1).im)) = cnormSq (LpC ψ) := by
      unfold cnormSq LpC mass dotProduct
      have hsuppL : ∀ A : Config (torus l), A.card ≠ q →
          ∑ x : X (torus l), (if x ∈ A then (0 : ℂ) else ψ (insert x A)) = 0 := fun A hA =>
        Finset.sum_eq_zero fun x _ => by
          by_cases hx : x ∈ A
          · simp [hx]
          · simp only [hx, ite_false]; exact hsupp _ (by rw [Finset.card_insert_of_notMem hx]; omega)
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun A : Config (torus l) => A.card = q))
        (fun A _ hna => by rw [hsuppL A (fun h => hna (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))]; simp)]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_bij (fun A _ => A.1) (fun A _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun A hA => ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
        (fun A _ => by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
          have hSp_eq : ∀ (r : Config (torus l) → ℝ),
              Sp (torus l) q (fun B => r B.1) A = ∑ x : X (torus l), if x ∈ A.1 then (0 : ℝ) else r (insert x A.1) := fun r => by
            unfold Sp; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
            rw [show (∑ x : X (torus l), if x ∈ A.1 then (0 : ℝ) else r (insert x A.1)) =
                ∑ x ∈ Finset.univ.filter (· ∉ A.1), r (insert x A.1) by
              rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ A.1 <;> simp [hx]]
            exact Finset.sum_bij (fun x _ => x.1) (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
              (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)
          rw [hSp_eq (fun B => (ψ B).re), hSp_eq (fun B => (ψ B).im)]
          have hre_e : (∑ x : X (torus l), if x ∈ A.1 then (0 : ℝ) else (ψ (insert x A.1)).re) =
              ∑ x : X (torus l), (if x ∈ A.1 then (0 : ℂ) else ψ (insert x A.1)).re :=
            Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl
          have him_e : (∑ x : X (torus l), if x ∈ A.1 then (0 : ℝ) else (ψ (insert x A.1)).im) =
              ∑ x : X (torus l), (if x ∈ A.1 then (0 : ℂ) else ψ (insert x A.1)).im :=
            Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl
          rw [hre_e, him_e])
    rw [hLp_eq] at hsum; rwa [Nat.cast_add, Nat.cast_one]

/-- Master Jensen–Bessel lower bound on `W (torus l) β p` from any top-sector Bessel family. -/
lemma top_proj_W_lower {l p : ℕ} (hp : 2 * p ≤ V (torus l)) {t : ℝ} (ht : 0 ≤ t)
    {I : Type} [Fintype I] (ψ : I → CState l)
    (hsupp : ∀ i A, A.card ≠ p → ψ i A = 0)
    (hbess : ∀ w : CState l, ∑ i : I, ‖cdot w (ψ i)‖ ^ 2 ≤ cnormSq w) :
    ∑ i : I, (if cnormSq (projTopC l p (ψ i)) = 0 then (0 : ℝ) else
      cnormSq (projTopC l p (ψ i)) * Real.exp (-t * (hFormC (ψ i) / cnormSq (projTopC l p (ψ i))))) ≤
    W (torus l) t p := by
  rw [W_eq_sum_kEval (torus l) p hp t]
  let e : I → Fin (kDim (torus l) p) → ℂ := fun i j =>
    ∑ B : HSec (torus l) p, ((kBasis (torus l) p j).1.ofLp B : ℂ) * ψ i B.1
  have hterm : ∀ i : I,
      (if cnormSq (projTopC l p (ψ i)) = 0 then (0 : ℝ) else
        cnormSq (projTopC l p (ψ i)) * Real.exp (-t * (hFormC (ψ i) / cnormSq (projTopC l p (ψ i))))) ≤
      ∑ j : Fin (kDim (torus l) p), ‖e i j‖ ^ 2 * Real.exp (-t * kEval (torus l) p j) := fun i => by
    by_cases hz : cnormSq (projTopC l p (ψ i)) = 0
    · rw [ite_eq_left hz]; exact Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    · rw [ite_eq_right hz]
      obtain ⟨he_le, hm_eq⟩ := projTopC_energy_le hp (hsupp i)
      have hmp : 0 < cnormSq (projTopC l p (ψ i)) := lt_of_le_of_ne (cnormSq_nonneg _) (Ne.symm hz)
      have hsum_w : ∑ j, ‖e i j‖ ^ 2 / cnormSq (projTopC l p (ψ i)) = 1 := by
        rw [← Finset.sum_div, ← hm_eq, div_self hmp.ne']
      have hjens := convexOn_exp.map_sum_le
        (t := Finset.univ)
        (w := fun j => ‖e i j‖ ^ 2 / cnormSq (projTopC l p (ψ i)))
        (p := fun j => -t * kEval (torus l) p j)
        (fun j _ => div_nonneg (sq_nonneg _) hmp.le) hsum_w (fun _ _ => Set.mem_univ _)
      have havg : ∑ j, (‖e i j‖ ^ 2 / cnormSq (projTopC l p (ψ i))) * (-t * kEval (torus l) p j) =
          -t * ((∑ j, kEval (torus l) p j * ‖e i j‖ ^ 2) / cnormSq (projTopC l p (ψ i))) := by
        rw [Finset.sum_div, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [smul_eq_mul] at hjens
      rw [havg] at hjens
      have hmul := mul_le_mul_of_nonneg_left hjens hmp.le
      rw [Finset.mul_sum] at hmul
      refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hmp.le).trans (hmul.trans_eq ?_)
      · exact mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right he_le hmp.le) (by linarith)
      · exact Finset.sum_congr rfl fun j _ => by field_simp [hmp.ne']
  have hbess_j : ∀ j : Fin (kDim (torus l) p), ∑ i : I, ‖e i j‖ ^ 2 ≤ 1 := fun j => by
    let wj : CState l := fun A => if h : A.card = p then ((kBasis (torus l) p j).1.ofLp ⟨A, h⟩ : ℂ) else 0
    have hdot : ∀ i, cdot wj (ψ i) = e i j := fun i => by
      unfold cdot; dsimp [wj, e]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun A : Config (torus l) => A.card = p))
        (fun A _ hna => by simp [show A.card ≠ p from fun h => hna (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)])]
      exact (Finset.sum_bij (fun B _ => B.1) (fun B _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun A hA => ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
        (fun B _ => by simp [B.2])).symm
    have hwn : cnormSq wj = 1 := by
      unfold cnormSq; dsimp [wj]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun A : Config (torus l) => A.card = p))
        (fun A _ hna => by simp [show A.card ≠ p from fun h => hna (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)])]
      have h1 : ∑ A ∈ Finset.univ.filter (fun A : Config (torus l) => A.card = p),
            ‖if h : A.card = p then ((kBasis (torus l) p j).1.ofLp ⟨A, h⟩ : ℂ) else 0‖ ^ 2 =
          ∑ B : HSec (torus l) p, ((kBasis (torus l) p j).1.ofLp B) ^ 2 :=
        (Finset.sum_bij (fun B _ => B.1) (fun B _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun A hA => ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
          (fun B _ => by simp [B.2, Complex.norm_real, Real.norm_eq_abs, sq_abs])).symm
      rw [h1]
      have hns := (kBasis (torus l) p).orthonormal.1 j
      have h2 := euc_norm_sq_eq_dot (kBasis (torus l) p j).1
      change ‖kBasis (torus l) p j‖ ^ 2 = _ at h2
      rw [hns, one_pow] at h2
      simpa [dotProduct, sq] using h2.symm
    simpa only [hdot, hwn] using hbess wj
  calc _ ≤ ∑ i, ∑ j, ‖e i j‖ ^ 2 * Real.exp (-t * kEval (torus l) p j) := Finset.sum_le_sum fun i _ => hterm i
    _ = ∑ j, (∑ i, ‖e i j‖ ^ 2) * Real.exp (-t * kEval (torus l) p j) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ j, 1 * Real.exp (-t * kEval (torus l) p j) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hbess_j j) (Real.exp_pos _).le
    _ = _ := by simp

end LowerA

end FerroHelix
