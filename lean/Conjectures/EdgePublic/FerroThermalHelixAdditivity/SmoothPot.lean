import Mathlib
import Conjectures.EdgePublic.FerroSingleDeficitEntropy.TreeMerge
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothBox

open scoped BigOperators Real Matrix Classical
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy

/-!
General pair-kernel Heisenberg operators, Peierls-Bogoliubov/Jensen inequalities,
grand-canonical box splitting, and dyadic coarse-scale tree bounds for the residual
operator `(1 - δ) H - α V^τ`, following Chapter 30 §§3-4 of
LUOLINGc325/EDGE-Public papers/quantum-ferromagnets-cycles-diffusion/V08/paper.md.
-/

namespace FerroHelix

open FerroPermCmp

section PairKernel

/-- General site-swap projector `(1/2)(1 - P_{xy})` on `HSec G p`. -/
noncomputable def hSwapMatGen (G : Board) (p : ℕ) (x y : X G) :
    Matrix (HSec G p) (HSec G p) ℝ :=
  (1 / 2 : ℝ) • ((1 : Matrix (HSec G p) (HSec G p) ℝ) - permMat (Equiv.swap x y))

lemma hSwapMatGen_eq_hSwapMat (l p : ℕ) (x y : Torus l) :
    hSwapMatGen (torus l) p x y = hSwapMat l p x y := rfl

lemma hSwapMatGen_isHermitian (G : Board) (p : ℕ) (x y : X G) :
    (hSwapMatGen G p x y).IsHermitian := by
  unfold hSwapMatGen
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
  congr 2
  exact (permMat_swap_isHermitian x y).eq

lemma hSwapMatGen_quad (G : Board) (p : ℕ) (x y : X G) (v : HSec G p → ℝ) :
    dotProduct v (hSwapMatGen G p x y *ᵥ v) =
      (1 / 4 : ℝ) * ∑ A : HSec G p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 := by
  have h1 : dotProduct v (hSwapMatGen G p x y *ᵥ v) =
      (1 / 2 : ℝ) * ∑ A : HSec G p, v A * (v A - v (permAction (Equiv.swap x y) A)) := by
    unfold hSwapMatGen
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sub_mulVec,
      Matrix.one_mulVec, dotProduct_sub, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun A _ => ?_
    rw [permMat_swap_mulVec]; ring
  have hswap : ∑ A : HSec G p, v (permAction (Equiv.swap x y) A) ^ 2 = ∑ A : HSec G p, v A ^ 2 :=
    Fintype.sum_equiv (permAction (Equiv.swap x y)) _ _ fun _ => rfl
  rw [h1]
  have h2 : ∑ A : HSec G p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 =
      2 * ∑ A : HSec G p, v A * (v A - v (permAction (Equiv.swap x y) A)) := by
    have ha : ∑ A : HSec G p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 =
        ∑ A : HSec G p, v (permAction (Equiv.swap x y) A) ^ 2 -
        2 * ∑ A : HSec G p, v A * v (permAction (Equiv.swap x y) A) +
        ∑ A : HSec G p, v A ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hb : ∑ A : HSec G p, v A * (v A - v (permAction (Equiv.swap x y) A)) =
        ∑ A : HSec G p, v A ^ 2 -
        ∑ A : HSec G p, v A * v (permAction (Equiv.swap x y) A) := by
      simp_rw [mul_sub, ← sq, Finset.sum_sub_distrib]
    rw [ha, hswap, hb]; ring
  linarith only [h2]

lemma hSwapMatGen_quad_nonneg (G : Board) (p : ℕ) (x y : X G) (v : HSec G p → ℝ) :
    0 ≤ dotProduct v (hSwapMatGen G p x y *ᵥ v) := by
  rw [hSwapMatGen_quad]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- General pair-kernel spin operator `∑_{x,y} K x y • hSwapMatGen G p x y`. -/
noncomputable def opMat (G : Board) (K : X G → X G → ℝ) (p : ℕ) :
    Matrix (HSec G p) (HSec G p) ℝ :=
  ∑ x : X G, ∑ y : X G, K x y • hSwapMatGen G p x y

lemma opMat_quad (G : Board) (K : X G → X G → ℝ) (p : ℕ) (v : HSec G p → ℝ) :
    dotProduct v (opMat G K p *ᵥ v) =
      (1 / 4 : ℝ) * ∑ x : X G, ∑ y : X G, K x y *
        ∑ A : HSec G p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 := by
  unfold opMat
  simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    hSwapMatGen_quad]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring

lemma opMat_quad_mono (G : Board) {K₁ K₂ : X G → X G → ℝ}
    (hle : ∀ x y : X G, K₁ x y ≤ K₂ x y) (p : ℕ) (v : HSec G p → ℝ) :
    dotProduct v (opMat G K₁ p *ᵥ v) ≤ dotProduct v (opMat G K₂ p *ᵥ v) := by
  rw [opMat_quad, opMat_quad]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
    Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right (hle x y) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (by norm_num)

lemma opMat_isHermitian (G : Board) (K : X G → X G → ℝ) (p : ℕ) :
    (opMat G K p).IsHermitian := by
  unfold opMat
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.conjTranspose_smul, star_trivial, (hSwapMatGen_isHermitian G p x y).eq]

lemma opMat_add (G : Board) (K₁ K₂ : X G → X G → ℝ) (p : ℕ) :
    opMat G (fun x y => K₁ x y + K₂ x y) p = opMat G K₁ p + opMat G K₂ p := by
  unfold opMat
  simp_rw [add_smul, Finset.sum_add_distrib]

lemma opMat_sub (G : Board) (K₁ K₂ : X G → X G → ℝ) (p : ℕ) :
    opMat G (fun x y => K₁ x y - K₂ x y) p = opMat G K₁ p - opMat G K₂ p := by
  unfold opMat
  simp_rw [sub_smul, Finset.sum_sub_distrib]

lemma opMat_smul (G : Board) (c : ℝ) (K : X G → X G → ℝ) (p : ℕ) :
    opMat G (fun x y => c * K x y) p = c • opMat G K p := by
  unfold opMat
  simp_rw [mul_smul, ← Finset.smul_sum]

lemma opMat_comm_Sm (G : Board) (K : X G → X G → ℝ) (p : ℕ) (φ : HSec G p → ℝ) :
    opMat G K (p + 1) *ᵥ Sm G p φ = Sm G p (opMat G K p *ᵥ φ) := by
  unfold opMat hSwapMatGen
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    map_sum, map_smul, map_sub, Sm_permMat]

lemma opMat_comm_Sp (G : Board) (K : X G → X G → ℝ) (p : ℕ) (ψ : HSec G (p + 1) → ℝ) :
    Sp G p (opMat G K (p + 1) *ᵥ ψ) = opMat G K p *ᵥ Sp G p ψ := by
  unfold opMat hSwapMatGen
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    map_sum, map_smul, map_sub, Sp_permMat]

/-- Adjacency kernel of a board `G` whose quadratic form equals `HMat G p`. -/
noncomputable def boardKernel (G : Board) (x y : X G) : ℝ :=
  ∑ i : Fin 3, if tip (l := G) (x, i) = y then (1 : ℝ) else 0

lemma opMat_boardKernel (G : Board) (p : ℕ) :
    opMat G (boardKernel G) p = HMat G p := by
  ext A B
  have hq : ∀ v : HSec G p → ℝ, dotProduct v (opMat G (boardKernel G) p *ᵥ v) =
      dotProduct v (HMat G p *ᵥ v) := fun v => by
    rw [opMat_quad, quad_HMat, Fintype.sum_prod_type]
    congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    unfold boardKernel
    have hinner : ∀ y : X G,
        (∑ i : Fin 3, if tip (l := G) (x, i) = y then (1 : ℝ) else 0) *
          (∑ A : HSec G p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2) =
        ∑ i : Fin 3, if tip (l := G) (x, i) = y then
          ∑ A : HSec G p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 else 0 := fun y => by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (tip (l := G) (x, i))]
    · rw [ite_eq_left rfl]
    · intro y _ hne; exact ite_eq_right (Ne.symm hne)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsym := (opMat_isHermitian G (boardKernel G) p).sub (HMat_isHermitian G p)
  set D := opMat G (boardKernel G) p - HMat G p
  have hzero : ∀ v : HSec G p → ℝ, dotProduct v (D *ᵥ v) = 0 := fun v => by
    dsimp [D]; rw [Matrix.sub_mulVec, dotProduct_sub, hq v, sub_self]
  have hpol : ∀ u w : HSec G p → ℝ, dotProduct u (D *ᵥ w) = 0 := fun u w => by
    have h1 := hzero (u + w)
    have h2 := hzero u
    have h3 := hzero w
    have hsym_uw : dotProduct w (D *ᵥ u) = dotProduct u (D *ᵥ w) := by
      have hDt : Dᵀ = D := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hsym
      rw [dotProduct_comm w, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hDt, dotProduct_comm]
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h2, h3, hsym_uw] at h1
    linarith only [h1]
  have h := hpol (Pi.single A 1) (Pi.single B 1)
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, single_dotProduct, one_mul] at h
  exact sub_eq_zero.mp h

lemma opMat_boardKernel_quad (G : Board) (p : ℕ) (v : HSec G p → ℝ) :
    dotProduct v (opMat G (boardKernel G) p *ᵥ v) = dotProduct v (HMat G p *ᵥ v) := by
  rw [opMat_boardKernel]

lemma boardKernel_symm_quad (G : Board) (x y : X G) :
    0 ≤ boardKernel G x y :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- Smoothed kernel on the torus `torus l` corresponding to `VMat l l0 n p`. -/
noncomputable def vTorusKernel (l l0 n : ℕ) (x y : Torus l) : ℝ :=
  (stepVar n)⁻¹ * ∑ i : Fin 3, ∑ z ∈ stepSupp n, stepProb n z *
    muKernel l l0 (y - x - z • unitVec l i)

lemma vTorusKernel_nonneg (l l0 n : ℕ) (x y : Torus l) : 0 ≤ vTorusKernel l l0 n x y :=
  mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (stepProb_nonneg n _) (sq_nonneg _)))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (stepProb_nonneg n _) (muKernel_nonneg l l0 _))

lemma opMat_vTorusKernel_quad (l l0 n p : ℕ) (v : HSec (torus l) p → ℝ) :
    dotProduct v (opMat (torus l) (vTorusKernel l l0 n) p *ᵥ v) =
      dotProduct v (VMat l l0 n p *ᵥ v) := by
  rw [opMat_quad (torus l) (vTorusKernel l l0 n) p v]
  unfold VMat
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
  have hsq_eq : ∀ x y : Torus l, dotProduct v (hSwapMat l p x y *ᵥ v) =
      (1 / 4 : ℝ) * ∑ A : HSec (torus l) p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 :=
    fun x y => hSwapMatGen_quad (torus l) p x y v
  simp_rw [hsq_eq]
  have h1 : ∀ (x y : Torus l), vTorusKernel l l0 n x y *
        ∑ A : HSec (torus l) p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 =
      (stepVar n)⁻¹ * ∑ i : Fin 3, ∑ z ∈ stepSupp n, stepProb n z *
        (muKernel l l0 (y - x - z • unitVec l i) *
          ∑ A : HSec (torus l) p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2) := fun x y => by
    unfold vTorusKernel
    rw [mul_assoc, Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ => by ring
  change (1 / 4 : ℝ) * ∑ x : Torus l, ∑ y : Torus l, vTorusKernel l l0 n x y *
        ∑ A : HSec (torus l) p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 = _
  simp_rw [h1, ← Finset.mul_sum]; rw [← mul_assoc, mul_comm (1 / 4 : ℝ), mul_assoc]; congr 1
  rw [Finset.sum_comm]
  have hsc1 : ∑ y : Torus l, ∑ x : Torus l, ∑ i : Fin 3, ∑ z ∈ stepSupp n, stepProb n z *
        (muKernel l l0 (y - x - z • unitVec l i) * ∑ A : HSec (torus l) p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2) =
      ∑ i : Fin 3, ∑ z ∈ stepSupp n, stepProb n z * ∑ x : Torus l, ∑ y : Torus l,
        muKernel l l0 (y - x - z • unitVec l i) * ∑ A : HSec (torus l) p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 := by
    rw [Finset.sum_comm]
    have hinner : ∀ x : Torus l, ∑ y : Torus l, ∑ i : Fin 3, ∑ z ∈ stepSupp n, stepProb n z *
          (muKernel l l0 (y - x - z • unitVec l i) * ∑ A : HSec (torus l) p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2) =
        ∑ i : Fin 3, ∑ z ∈ stepSupp n, stepProb n z * ∑ y : Torus l,
          muKernel l l0 (y - x - z • unitVec l i) * ∑ A : HSec (torus l) p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 := fun x => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hinner]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Torus l))) (t := (Finset.univ : Finset (Fin 3)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsw : ∑ x : Torus l, ∑ z ∈ stepSupp n, stepProb n z *
          ∑ y : Torus l, muKernel l l0 (y - x - z • unitVec l i) *
            ∑ A : HSec (torus l) p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 =
        ∑ z ∈ stepSupp n, ∑ x : Torus l, stepProb n z *
          ∑ y : Torus l, muKernel l l0 (y - x - z • unitVec l i) *
            ∑ A : HSec (torus l) p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 := Finset.sum_comm
    rw [hsw]; refine Finset.sum_congr rfl fun z _ => ?_
    exact (Finset.mul_sum Finset.univ
      (fun x : Torus l => ∑ y : Torus l, muKernel l l0 (y - x - z • unitVec l i) *
        ∑ A : HSec (torus l) p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2)
      (stepProb n z)).symm
  rw [hsc1, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
  rw [← mul_assoc, mul_comm (1 / 4 : ℝ), mul_assoc]; congr 1
  have hreindex : ∀ x : Torus l, ∑ y : Torus l, muKernel l l0 (y - x - z • unitVec l i) *
        ∑ A : HSec (torus l) p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 =
      ∑ u : Torus l, muKernel l l0 u *
        ∑ A : HSec (torus l) p, (v (permAction (Equiv.swap x (x + z • unitVec l i + u)) A) - v A) ^ 2 :=
    fun x => Fintype.sum_equiv (Equiv.subRight (x + z • unitVec l i)) _ _ fun y => by
      have he1 : y - x - z • unitVec l i = y - (x + z • unitVec l i) := by abel
      have he2 : x + z • unitVec l i + (Equiv.subRight (x + z • unitVec l i)) y = y := by
        change x + z • unitVec l i + (y - (x + z • unitVec l i)) = y; abel
      change muKernel l l0 (y - x - z • unitVec l i) * _ =
        muKernel l l0 (y - (x + z • unitVec l i)) * _
      rw [he1, he2]
  simp_rw [hreindex]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Grid-restricted smoothed kernel corresponding to `VGridMat τ`. -/
noncomputable def vGridKernel {l l0 n m q : ℕ} (hq : 0 < q) (hl : q * m ≤ l + 3)
    (hu : l + 3 ≤ q * (m + 1)) (τ : Torus l) (x y : Torus l) : ℝ :=
  if sameShiftBox hq hl hu τ x y then vTorusKernel l l0 n x y else 0

lemma vGridKernel_nonneg {l l0 n m q : ℕ} (hq : 0 < q) (hl : q * m ≤ l + 3)
    (hu : l + 3 ≤ q * (m + 1)) (τ : Torus l) (x y : Torus l) :
    0 ≤ vGridKernel (l0 := l0) (n := n) hq hl hu τ x y := by
  unfold vGridKernel; split_ifs
  · exact vTorusKernel_nonneg l l0 n x y
  · exact le_rfl

lemma opMat_vGridKernel_quad {l l0 n m q p : ℕ} (hq : 0 < q) (hl : q * m ≤ l + 3)
    (hu : l + 3 ≤ q * (m + 1)) (τ : Torus l) (v : HSec (torus l) p → ℝ) :
    dotProduct v (opMat (torus l) (vGridKernel (l0 := l0) (n := n) hq hl hu τ) p *ᵥ v) =
      dotProduct v (VGridMat (l0 := l0) (n := n) (p := p) hq hl hu τ *ᵥ v) := by
  rw [opMat_quad (torus l) (vGridKernel (l0 := l0) (n := n) hq hl hu τ) p v]
  have hsq_eq : ∀ x y : Torus l, dotProduct v (hSwapMat l p x y *ᵥ v) =
      (1 / 4 : ℝ) * ∑ A : HSec (torus l) p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 :=
    fun x y => hSwapMatGen_quad (torus l) p x y v
  have hgrid : dotProduct v (VGridMat (l0 := l0) (n := n) (p := p) hq hl hu τ *ᵥ v) =
      (stepVar n)⁻¹ * ∑ i : Fin 3, ∑ z ∈ stepSupp n, stepProb n z *
        ∑ u : Torus l, muKernel l l0 u * ∑ x : Torus l,
          if sameShiftBox hq hl hu τ x (x + z • unitVec l i + u) then
            (1 / 4 : ℝ) * ∑ A : HSec (torus l) p,
              (v (permAction (Equiv.swap x (x + z • unitVec l i + u)) A) - v A) ^ 2
          else 0 := by
    unfold VGridMat VBoxMat
    simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    simp_rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
    simp_rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
    simp_rw [← Finset.mul_sum]; congr 1
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hs : sameShiftBox hq hl hu τ x (x + z • unitVec l i + u)
    · rw [ite_eq_left hs, Finset.sum_eq_single (fun j => blockOf hq hl hu (x j - τ j))]
      · rw [ite_eq_left ⟨fun _ => rfl, fun j => (hs j).symm⟩, hsq_eq]
      · intro b _ hne; rw [ite_eq_right]; rintro ⟨h1, _⟩; exact hne (funext fun j => (h1 j).symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hs]; refine Finset.sum_eq_zero fun b _ => ?_
      rw [ite_eq_right]; rintro ⟨h1, h2⟩; exact hs fun j => (h1 j).trans (h2 j).symm
  rw [hgrid]
  have h1 : ∀ x y : Torus l, vGridKernel (l0 := l0) (n := n) hq hl hu τ x y *
        ∑ A : HSec (torus l) p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 =
      (stepVar n)⁻¹ * ∑ i : Fin 3, ∑ z ∈ stepSupp n, stepProb n z *
        (muKernel l l0 (y - x - z • unitVec l i) *
          if sameShiftBox hq hl hu τ x y then
            ∑ A : HSec (torus l) p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2
          else 0) := fun x y => by
    unfold vGridKernel vTorusKernel
    by_cases hs : sameShiftBox hq hl hu τ x y
    · simp only [hs, ite_true]
      rw [mul_assoc, Finset.sum_mul]; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ => by ring
    · simp only [hs, ite_false, zero_mul, mul_zero, Finset.sum_const_zero]
  change (1 / 4 : ℝ) * ∑ x : Torus l, ∑ y : Torus l, vGridKernel (l0 := l0) (n := n) hq hl hu τ x y *
        ∑ A : HSec (torus l) p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 = _
  simp_rw [h1, ← Finset.mul_sum]; rw [← mul_assoc, mul_comm (1 / 4 : ℝ), mul_assoc]; congr 1
  rw [Finset.sum_comm]
  have hsc1 : ∑ y : Torus l, ∑ x : Torus l, ∑ i : Fin 3, ∑ z ∈ stepSupp n, stepProb n z *
        (muKernel l l0 (y - x - z • unitVec l i) *
          if sameShiftBox hq hl hu τ x y then ∑ A : HSec (torus l) p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 else 0) =
      ∑ i : Fin 3, ∑ z ∈ stepSupp n, stepProb n z * ∑ x : Torus l, ∑ y : Torus l,
        muKernel l l0 (y - x - z • unitVec l i) *
          if sameShiftBox hq hl hu τ x y then ∑ A : HSec (torus l) p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 else 0 := by
    rw [Finset.sum_comm]
    have hinner : ∀ x : Torus l, ∑ y : Torus l, ∑ i : Fin 3, ∑ z ∈ stepSupp n, stepProb n z *
          (muKernel l l0 (y - x - z • unitVec l i) *
            if sameShiftBox hq hl hu τ x y then ∑ A : HSec (torus l) p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 else 0) =
        ∑ i : Fin 3, ∑ z ∈ stepSupp n, stepProb n z * ∑ y : Torus l,
          muKernel l l0 (y - x - z • unitVec l i) *
            if sameShiftBox hq hl hu τ x y then ∑ A : HSec (torus l) p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 else 0 := fun x => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hinner]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Torus l))) (t := (Finset.univ : Finset (Fin 3)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsw : ∑ x : Torus l, ∑ z ∈ stepSupp n, stepProb n z *
          ∑ y : Torus l, muKernel l l0 (y - x - z • unitVec l i) *
            (if sameShiftBox hq hl hu τ x y then ∑ A : HSec (torus l) p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 else 0) =
        ∑ z ∈ stepSupp n, ∑ x : Torus l, stepProb n z *
          ∑ y : Torus l, muKernel l l0 (y - x - z • unitVec l i) *
            (if sameShiftBox hq hl hu τ x y then ∑ A : HSec (torus l) p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 else 0) := Finset.sum_comm
    rw [hsw]; refine Finset.sum_congr rfl fun z _ => ?_
    exact (Finset.mul_sum Finset.univ
      (fun x : Torus l => ∑ y : Torus l, muKernel l l0 (y - x - z • unitVec l i) *
        (if sameShiftBox hq hl hu τ x y then ∑ A : HSec (torus l) p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 else 0))
      (stepProb n z)).symm
  rw [hsc1, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
  rw [← mul_assoc, mul_comm (1 / 4 : ℝ), mul_assoc]; congr 1
  have hreindex : ∀ x : Torus l, ∑ y : Torus l, muKernel l l0 (y - x - z • unitVec l i) *
        (if sameShiftBox hq hl hu τ x y then
          ∑ A : HSec (torus l) p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2
         else 0) =
      ∑ u : Torus l, muKernel l l0 u *
        (if sameShiftBox hq hl hu τ x (x + z • unitVec l i + u) then
          ∑ A : HSec (torus l) p, (v (permAction (Equiv.swap x (x + z • unitVec l i + u)) A) - v A) ^ 2
         else 0) :=
    fun x => Fintype.sum_equiv (Equiv.subRight (x + z • unitVec l i)) _ _ fun y => by
      have he1 : y - x - z • unitVec l i = y - (x + z • unitVec l i) := by abel
      have he2 : x + z • unitVec l i + (Equiv.subRight (x + z • unitVec l i)) y = y := by
        change x + z • unitVec l i + (y - (x + z • unitVec l i)) = y; abel
      change muKernel l l0 (y - x - z • unitVec l i) * _ =
        muKernel l l0 (y - (x + z • unitVec l i)) * _
      rw [he1, he2]
  simp_rw [hreindex]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hs : sameShiftBox hq hl hu τ x (x + z • unitVec l i + u)
  · simp only [hs, ite_true]; ring
  · simp only [hs, ite_false, mul_zero]

end PairKernel

section SpectralTrace

/-- Restriction of `opMat G K p` to the highest-weight subspace `KEuc G p`. -/
noncomputable def opKEuc (G : Board) (K : X G → X G → ℝ) (p : ℕ) :
    KEuc G p →ₗ[ℝ] KEuc G p where
  toFun w := ⟨toEuc G p (opMat G K p *ᵥ w.1.ofLp), by
    rcases w.2 with ⟨ψ, hψ, hEq⟩
    refine ⟨opMat G K p *ᵥ ψ, ?_, by rw [← hEq]; rfl⟩
    cases p with
    | zero => exact Submodule.mem_top
    | succ q =>
      change Sp G q (opMat G K (q + 1) *ᵥ ψ) = 0
      rw [opMat_comm_Sp]
      have h0 : Sp G q ψ = 0 := hψ
      rw [h0, Matrix.mulVec_zero]⟩
  map_add' u v := by ext A; simp [Matrix.mulVec_add]
  map_smul' c u := by ext A; simp [Matrix.mulVec_smul]

lemma opKEuc_isSymmetric (G : Board) (K : X G → X G → ℝ) (p : ℕ) :
    (opKEuc G K p).IsSymmetric := by
  intro u v
  change inner ℝ (toEuc G p (opMat G K p *ᵥ u.1.ofLp)) v.1 =
    inner ℝ u.1 (toEuc G p (opMat G K p *ᵥ v.1.ofLp))
  have hinner : ∀ a b : HSec G p → ℝ, inner ℝ (toEuc G p a) (toEuc G p b) = dotProduct a b :=
    fun a b => by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  change inner ℝ (toEuc G p (opMat G K p *ᵥ u.1.ofLp)) (toEuc G p v.1.ofLp) =
    inner ℝ (toEuc G p u.1.ofLp) (toEuc G p (opMat G K p *ᵥ v.1.ofLp))
  rw [hinner, hinner, dotProduct_comm (opMat G K p *ᵥ u.1.ofLp), Matrix.dotProduct_mulVec]
  have hT : (opMat G K p)ᵀ = opMat G K p := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using opMat_isHermitian G K p
  rw [← Matrix.mulVec_transpose, hT, dotProduct_comm]

/-- Orthonormal eigenbasis of `opMat G K p` on `ker Sp`. -/
noncomputable def kerBasisK (G : Board) (K : X G → X G → ℝ) (p : ℕ) :
    OrthonormalBasis (Fin (kDim G p)) ℝ (KEuc G p) :=
  (opKEuc_isSymmetric G K p).eigenvectorBasis rfl

/-- Eigenvalues of `opMat G K p` on `ker Sp`. -/
noncomputable def kerEvalK (G : Board) (K : X G → X G → ℝ) (p : ℕ) : Fin (kDim G p) → ℝ :=
  (opKEuc_isSymmetric G K p).eigenvalues rfl

lemma kerBasisK_eig (G : Board) (K : X G → X G → ℝ) (p : ℕ) (i : Fin (kDim G p)) :
    opMat G K p *ᵥ (kerBasisK G K p i).1.ofLp = kerEvalK G K p i • (kerBasisK G K p i).1.ofLp := by
  exact congrArg (fun w : KEuc G p => w.1.ofLp) ((opKEuc_isSymmetric G K p).apply_eigenvectorBasis rfl i)

lemma kerBasisK_mem (G : Board) (K : X G → X G → ℝ) (p : ℕ) (i : Fin (kDim G p)) :
    (kerBasisK G K p i).1.ofLp ∈ KSub G p := by
  rcases (kerBasisK G K p i).2 with ⟨ψ, hψ, hEq⟩
  have : (kerBasisK G K p i).1.ofLp = ψ := congrArg WithLp.ofLp hEq.symm
  rwa [this]

lemma kerBasisK_norm (G : Board) (K : X G → X G → ℝ) (p : ℕ) (i : Fin (kDim G p)) :
    dotProduct (kerBasisK G K p i).1.ofLp (kerBasisK G K p i).1.ofLp = 1 := by
  rw [← euc_norm_sq_eq_dot, show ‖(kerBasisK G K p i).1‖ = ‖kerBasisK G K p i‖ from rfl,
    (kerBasisK G K p).orthonormal.1 i]; norm_num

/-- Trace of `exp(-opMat G K p)` restricted to `ker Sp`. -/
noncomputable def kerSpTrace (G : Board) (K : X G → X G → ℝ) (p : ℕ) : ℝ :=
  ∑ i : Fin (kDim G p), Real.exp (-kerEvalK G K p i)

lemma kerSpTrace_pos (G : Board) (K : X G → X G → ℝ) {p : ℕ} (hp : 2 * p ≤ V G) :
    0 < kerSpTrace G K p := by
  unfold kerSpTrace
  have hpos : 0 < kDim G p := by
    rw [kDim_eq_choose hp]
    cases p with
    | zero => simp
    | succ q =>
      have := card_HSec_lt_succ hp; rw [card_HSec, card_HSec] at this; exact Nat.sub_pos_of_lt this
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hpos⟩, Finset.mem_univ _⟩

private lemma k_inner_smul {G : Board} {p : ℕ} (x y : KEuc G p) (r : ℝ) :
    inner ℝ x (r • y) = r * inner ℝ x y := by
  change inner ℝ x.1 (r • y.1) = r * inner ℝ x.1 y.1
  exact real_inner_smul_right x.1 y.1 r

lemma kerSpTrace_eq_sum_of_basis (G : Board) (K : X G → X G → ℝ) (p : ℕ)
    {I : Type} [Fintype I] (u : I → HSec G p → ℝ) (μ : I → ℝ)
    (horth : ∀ i j, dotProduct (u i) (u j) = if i = j then 1 else 0)
    (hmem : ∀ i, u i ∈ KSub G p)
    (hcard : Fintype.card I = kDim G p)
    (heig : ∀ i, opMat G K p *ᵥ u i = μ i • u i) :
    kerSpTrace G K p = ∑ i : I, Real.exp (-μ i) := by
  let uE : I → KEuc G p := fun i => ⟨toEuc G p (u i), ⟨u i, hmem i, rfl⟩⟩
  have hu_on : Orthonormal ℝ uE := by
    rw [orthonormal_iff_ite]; intro i j
    change inner ℝ (toEuc G p (u i)) (toEuc G p (u j)) = if i = j then 1 else 0
    have hinner : inner ℝ (toEuc G p (u i)) (toEuc G p (u j)) = dotProduct (u i) (u j) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hinner, horth]
  let bu : OrthonormalBasis I ℝ (KEuc G p) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hu_on (by
      have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range uE)) =
          Module.finrank ℝ (KEuc G p) := by
        rw [finrank_span_eq_card hu_on.linearIndependent, hcard]
        exact (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := kDim G p)).symm.trans
          (LinearEquiv.finrank_eq (kerBasisK G K p).repr.toLinearEquiv).symm
      rw [Submodule.eq_top_of_finrank_eq hdim, Submodule.top_orthogonal_eq_bot])
  have hdot : ∀ (x y : KEuc G p), inner ℝ x y = dotProduct x.1.ofLp y.1.ofLp := fun x y => by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have h1 : kerSpTrace G K p ≤ ∑ i : I, Real.exp (-μ i) := by
    let p_mat : Fin (kDim G p) → I → ℝ := fun a i => (inner ℝ (kerBasisK G K p a) (uE i)) ^ 2
    have hI : ∀ i, ∑ a, p_mat a i = 1 := fun i => by
      have := (kerBasisK G K p).sum_sq_inner_right (uE i)
      simpa only [p_mat, real_inner_comm (uE i), hu_on.1 i, one_pow] using this
    have hJ : ∀ a, ∑ i, p_mat a i = 1 := fun a => by
      have := bu.sum_sq_inner_right (kerBasisK G K p a)
      have hb : ‖kerBasisK G K p a‖ ^ 2 = 1 := by rw [(kerBasisK G K p).orthonormal.1 a, one_pow]
      simpa only [p_mat, bu, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk,
        real_inner_comm (kerBasisK G K p a), hb] using this
    refine scalar_trace_le (kerEvalK G K p) μ p_mat (fun _ _ => sq_nonneg _) hI hJ ?_
    intro a
    have hexp : ∑ i, inner ℝ (kerBasisK G K p a) (uE i) • uE i = kerBasisK G K p a := by
      simpa only [bu, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk, real_inner_comm] using
        bu.sum_repr' (kerBasisK G K p a)
    have h := congrArg (fun w : KEuc G p => inner ℝ (kerBasisK G K p a) (opKEuc G K p w)) hexp
    simp only [map_sum, map_smul, inner_sum] at h
    have hr : inner ℝ (kerBasisK G K p a) (opKEuc G K p (kerBasisK G K p a)) = kerEvalK G K p a := by
      rw [hdot]; change dotProduct _ (opMat G K p *ᵥ _) = _
      rw [kerBasisK_eig, dotProduct_smul, smul_eq_mul, kerBasisK_norm, mul_one]
    have hl : ∀ i, inner ℝ (kerBasisK G K p a) (opKEuc G K p (uE i)) = μ i * inner ℝ (kerBasisK G K p a) (uE i) := by
      intro i; rw [hdot, hdot]; change dotProduct _ (opMat G K p *ᵥ u i) = μ i * dotProduct _ (u i)
      rw [heig, dotProduct_smul, smul_eq_mul]
    rw [hr] at h
    have hsum_eq : ∑ i, inner ℝ (kerBasisK G K p a) (uE i) * inner ℝ (kerBasisK G K p a) (opKEuc G K p (uE i)) =
        ∑ i, μ i * p_mat a i :=
      Finset.sum_congr rfl fun i _ => by rw [hl i]; dsimp [p_mat]; ring
    have hpull : ∑ i, inner ℝ (kerBasisK G K p a) (inner ℝ (kerBasisK G K p a) (uE i) • opKEuc G K p (uE i)) =
        ∑ i, inner ℝ (kerBasisK G K p a) (uE i) * inner ℝ (kerBasisK G K p a) (opKEuc G K p (uE i)) :=
      Finset.sum_congr rfl fun i _ => k_inner_smul _ _ _
    rw [hpull, hsum_eq] at h; exact h.le
  have h2 : ∑ i : I, Real.exp (-μ i) ≤ kerSpTrace G K p := by
    let p_mat : I → Fin (kDim G p) → ℝ := fun i a => (inner ℝ (uE i) (kerBasisK G K p a)) ^ 2
    have hI : ∀ a, ∑ i, p_mat i a = 1 := fun a => by
      have := bu.sum_sq_inner_right (kerBasisK G K p a)
      have hb : ‖kerBasisK G K p a‖ ^ 2 = 1 := by rw [(kerBasisK G K p).orthonormal.1 a, one_pow]
      simpa only [p_mat, bu, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk,
        real_inner_comm (kerBasisK G K p a), hb] using this
    have hJ : ∀ i, ∑ a, p_mat i a = 1 := fun i => by
      have := (kerBasisK G K p).sum_sq_inner_right (uE i)
      simpa only [p_mat, real_inner_comm (uE i), hu_on.1 i, one_pow] using this
    refine scalar_trace_le μ (kerEvalK G K p) p_mat (fun _ _ => sq_nonneg _) hI hJ ?_
    intro i
    have hexp := (kerBasisK G K p).sum_repr' (uE i)
    have h := congrArg (fun w : KEuc G p => inner ℝ (uE i) (opKEuc G K p w)) hexp
    simp only [map_sum, map_smul, inner_sum] at h
    have hr : inner ℝ (uE i) (opKEuc G K p (uE i)) = μ i := by
      rw [hdot]; change dotProduct (u i) (opMat G K p *ᵥ u i) = _
      rw [heig, dotProduct_smul, smul_eq_mul, horth, ite_eq_left rfl, mul_one]
    have hl : ∀ a, inner ℝ (uE i) (opKEuc G K p (kerBasisK G K p a)) =
        kerEvalK G K p a * inner ℝ (uE i) (kerBasisK G K p a) := by
      intro a; rw [hdot, hdot]; change dotProduct (u i) (opMat G K p *ᵥ _) = kerEvalK G K p a * dotProduct (u i) _
      rw [kerBasisK_eig, dotProduct_smul, smul_eq_mul]
    rw [hr] at h
    have hpull : ∑ a, inner ℝ (uE i) (inner ℝ (kerBasisK G K p a) (uE i) • opKEuc G K p (kerBasisK G K p a)) =
        ∑ a, inner ℝ (kerBasisK G K p a) (uE i) * inner ℝ (uE i) (opKEuc G K p (kerBasisK G K p a)) :=
      Finset.sum_congr rfl fun a _ => k_inner_smul _ _ _
    have hsum_eq : ∑ a, inner ℝ (kerBasisK G K p a) (uE i) * inner ℝ (uE i) (opKEuc G K p (kerBasisK G K p a)) =
        ∑ a, kerEvalK G K p a * p_mat i a :=
      Finset.sum_congr rfl fun a _ => by
        rw [hl a]; dsimp [p_mat]
        have hc : inner ℝ (kerBasisK G K p a).1 (uE i).1 = inner ℝ (uE i).1 (kerBasisK G K p a).1 := real_inner_comm _ _
        rw [hc]; ring
    rw [hpull, hsum_eq] at h; exact h.le
  exact le_antisymm h1 h2

lemma kerSpTrace_mono {G : Board} {K₁ K₂ : X G → X G → ℝ} {p : ℕ}
    (hle : ∀ v : HSec G p → ℝ, v ∈ KSub G p →
      dotProduct v (opMat G K₁ p *ᵥ v) ≤ dotProduct v (opMat G K₂ p *ᵥ v)) :
    kerSpTrace G K₂ p ≤ kerSpTrace G K₁ p := by
  let b1 := kerBasisK G K₁ p
  let b2 := kerBasisK G K₂ p
  let p_mat : Fin (kDim G p) → Fin (kDim G p) → ℝ := fun i j => (inner ℝ (b2 i) (b1 j)) ^ 2
  have hI : ∀ j, ∑ i, p_mat i j = 1 := fun j => by
    have := b2.sum_sq_inner_right (b1 j)
    simpa only [p_mat, real_inner_comm (b1 j), b2.orthonormal.1 j, b1.orthonormal.1 j, one_pow] using this
  have hJ : ∀ i, ∑ j, p_mat i j = 1 := fun i => by
    have := b1.sum_sq_inner_right (b2 i)
    simpa only [p_mat, real_inner_comm (b2 i), b1.orthonormal.1 i, b2.orthonormal.1 i, one_pow] using this
  have hdot : ∀ (x y : KEuc G p), inner ℝ x y = dotProduct x.1.ofLp y.1.ofLp := fun x y => by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  refine scalar_trace_le (kerEvalK G K₂ p) (kerEvalK G K₁ p) p_mat (fun _ _ => sq_nonneg _) hI hJ ?_
  intro i
  have hquad : ∑ j, kerEvalK G K₁ p j * p_mat i j =
      dotProduct (b2 i).1.ofLp (opMat G K₁ p *ᵥ (b2 i).1.ofLp) := by
    have hexp := b1.sum_repr' (b2 i)
    have h := congrArg (fun w : KEuc G p => inner ℝ (b2 i) (opKEuc G K₁ p w)) hexp
    simp only [map_sum, map_smul, inner_sum] at h
    have hl : ∀ j, inner ℝ (b2 i) (opKEuc G K₁ p (b1 j)) = kerEvalK G K₁ p j * inner ℝ (b2 i) (b1 j) := by
      intro j; rw [hdot, hdot]; change dotProduct _ (opMat G K₁ p *ᵥ _) = kerEvalK G K₁ p j * dotProduct _ _
      rw [kerBasisK_eig, dotProduct_smul, smul_eq_mul]
    have hpull : ∑ j, inner ℝ (b2 i) (inner ℝ (b1 j) (b2 i) • opKEuc G K₁ p (b1 j)) =
        ∑ j, inner ℝ (b1 j) (b2 i) * inner ℝ (b2 i) (opKEuc G K₁ p (b1 j)) :=
      Finset.sum_congr rfl fun j _ => k_inner_smul _ _ _
    rw [hpull] at h; rw [hdot] at h; change _ = dotProduct (b2 i).1.ofLp (opMat G K₁ p *ᵥ (b2 i).1.ofLp) at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hl j]; dsimp [p_mat]
    have hc : inner ℝ (b1 j).1 (b2 i).1 = inner ℝ (b2 i).1 (b1 j).1 := real_inner_comm _ _
    rw [hc]; ring
  have hquad2 : kerEvalK G K₂ p i = dotProduct (b2 i).1.ofLp (opMat G K₂ p *ᵥ (b2 i).1.ofLp) := by
    rw [kerBasisK_eig, dotProduct_smul, smul_eq_mul, kerBasisK_norm, mul_one]
  rw [hquad, hquad2]
  exact hle (b2 i).1.ofLp (kerBasisK_mem G K₂ p i)

lemma kerSpTrace_add_const {G : Board} {K : X G → X G → ℝ} {p : ℕ} {c : ℝ}
    {K' : X G → X G → ℝ}
    (hle : ∀ v : HSec G p → ℝ, v ∈ KSub G p →
      dotProduct v (opMat G K p *ᵥ v) + c * dotProduct v v ≤ dotProduct v (opMat G K' p *ᵥ v)) :
    kerSpTrace G K' p ≤ Real.exp (-c) * kerSpTrace G K p := by
  let b1 := kerBasisK G K p
  let b2 := kerBasisK G K' p
  let p_mat : Fin (kDim G p) → Fin (kDim G p) → ℝ := fun i j => (inner ℝ (b2 i) (b1 j)) ^ 2
  have hI : ∀ j, ∑ i, p_mat i j = 1 := fun j => by
    have := b2.sum_sq_inner_right (b1 j)
    simpa only [p_mat, real_inner_comm (b1 j), b1.orthonormal.1 j, one_pow] using this
  have hJ : ∀ i, ∑ j, p_mat i j = 1 := fun i => by
    have := b1.sum_sq_inner_right (b2 i)
    simpa only [p_mat, real_inner_comm (b2 i), b2.orthonormal.1 i, one_pow] using this
  have hdot : ∀ (x y : KEuc G p), inner ℝ x y = dotProduct x.1.ofLp y.1.ofLp := fun x y => by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have h := scalar_trace_le (kerEvalK G K' p) (fun j => kerEvalK G K p j + c) p_mat
    (fun _ _ => sq_nonneg _) hI hJ (fun i => by
      have hexp := b1.sum_repr' (b2 i)
      have he := congrArg (fun w : KEuc G p => inner ℝ (b2 i) (opKEuc G K p w)) hexp
      simp only [map_sum, map_smul, inner_sum] at he
      have hl : ∀ j, inner ℝ (b2 i) (opKEuc G K p (b1 j)) = kerEvalK G K p j * inner ℝ (b2 i) (b1 j) := by
        intro j; rw [hdot, hdot]; change dotProduct _ (opMat G K p *ᵥ _) = kerEvalK G K p j * dotProduct _ _
        rw [kerBasisK_eig, dotProduct_smul, smul_eq_mul]
      have hpull : ∑ j, inner ℝ (b2 i) (inner ℝ (b1 j) (b2 i) • opKEuc G K p (b1 j)) =
          ∑ j, inner ℝ (b1 j) (b2 i) * inner ℝ (b2 i) (opKEuc G K p (b1 j)) :=
        Finset.sum_congr rfl fun j _ => k_inner_smul _ _ _
      rw [hpull] at he; rw [hdot] at he
      change _ = dotProduct (b2 i).1.ofLp (opMat G K p *ᵥ (b2 i).1.ofLp) at he
      have hquad : ∑ j, (kerEvalK G K p j + c) * p_mat i j =
          dotProduct (b2 i).1.ofLp (opMat G K p *ᵥ (b2 i).1.ofLp) + c * dotProduct (b2 i).1.ofLp (b2 i).1.ofLp := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        rw [← Finset.mul_sum, hJ i, mul_one, kerBasisK_norm, mul_one]
        congr 1; rw [← he]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [hl j]; dsimp [p_mat]
        have hc : inner ℝ (b1 j).1 (b2 i).1 = inner ℝ (b2 i).1 (b1 j).1 := real_inner_comm _ _
        rw [hc]; ring
      have hquad2 : kerEvalK G K' p i = dotProduct (b2 i).1.ofLp (opMat G K' p *ᵥ (b2 i).1.ofLp) := by
        rw [kerBasisK_eig, dotProduct_smul, smul_eq_mul, kerBasisK_norm, mul_one]
      rw [hquad, hquad2]; exact hle (b2 i).1.ofLp (kerBasisK_mem G K' p i))
  refine h.trans_eq ?_
  unfold kerSpTrace; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← Real.exp_add]; congr 1; ring

/-- Trace-exp Jensen inequality for a convex combination `K ≥ ∑_τ w_τ K_τ` on `ker Sp`. -/
lemma kerSpTrace_jensen {G : Board} {T : Type} [Fintype T] {p : ℕ}
    (w : T → ℝ) (hw : ∀ τ, 0 ≤ w τ) (hws : ∑ τ, w τ = 1)
    (K : X G → X G → ℝ) (Ks : T → X G → X G → ℝ)
    (hle : ∀ v : HSec G p → ℝ, v ∈ KSub G p →
      ∑ τ, w τ * dotProduct v (opMat G (Ks τ) p *ᵥ v) ≤ dotProduct v (opMat G K p *ᵥ v)) :
    kerSpTrace G K p ≤ ∑ τ, w τ * kerSpTrace G (Ks τ) p := by
  let b := kerBasisK G K p
  let bs : T → OrthonormalBasis (Fin (kDim G p)) ℝ (KEuc G p) := fun τ => kerBasisK G (Ks τ) p
  have hdot : ∀ (x y : KEuc G p), inner ℝ x y = dotProduct x.1.ofLp y.1.ofLp := fun x y => by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hstep : ∀ i : Fin (kDim G p),
      Real.exp (-kerEvalK G K p i) ≤
        ∑ τ : T, w τ * ∑ j : Fin (kDim G p), (inner ℝ (b i) (bs τ j)) ^ 2 * Real.exp (-kerEvalK G (Ks τ) p j) := by
    intro i
    let p_ij : T × Fin (kDim G p) → ℝ := fun q => w q.1 * (inner ℝ (b i) (bs q.1 q.2)) ^ 2
    have hnn : ∀ q ∈ (Finset.univ : Finset (T × Fin (kDim G p))), 0 ≤ p_ij q :=
      fun q _ => mul_nonneg (hw q.1) (sq_nonneg _)
    have hsum1 : ∑ q ∈ (Finset.univ : Finset (T × Fin (kDim G p))), p_ij q = 1 := by
      rw [Fintype.sum_prod_type]
      have hτ : ∀ τ : T, ∑ j : Fin (kDim G p), p_ij (τ, j) = w τ := fun τ => by
        dsimp [p_ij]; rw [← Finset.mul_sum]
        have hsq : ∑ j : Fin (kDim G p), inner ℝ (b i) (bs τ j) ^ 2 = 1 := by
          have := (bs τ).sum_sq_inner_right (b i)
          have hb1 : ‖b i‖ ^ 2 = 1 := by rw [b.orthonormal.1 i, one_pow]
          simpa only [real_inner_comm (b i), hb1] using this
        have hsq' : ∑ j : Fin (kDim G p), inner ℝ (b i).1 (bs τ j).1 ^ 2 = 1 := hsq
        rw [hsq', mul_one]
      simp_rw [hτ, hws]
    have havg : -kerEvalK G K p i ≤ ∑ q : T × Fin (kDim G p), p_ij q * (-kerEvalK G (Ks q.1) p q.2) := by
      rw [Fintype.sum_prod_type]
      have hτ : ∀ τ : T, ∑ j : Fin (kDim G p), p_ij (τ, j) * kerEvalK G (Ks τ) p j =
          w τ * dotProduct (b i).1.ofLp (opMat G (Ks τ) p *ᵥ (b i).1.ofLp) := fun τ => by
        have hexp := (bs τ).sum_repr' (b i)
        have he := congrArg (fun u : KEuc G p => inner ℝ (b i) (opKEuc G (Ks τ) p u)) hexp
        simp only [map_sum, map_smul, inner_sum] at he
        have hl : ∀ j, inner ℝ (b i) (opKEuc G (Ks τ) p (bs τ j)) =
            kerEvalK G (Ks τ) p j * inner ℝ (b i) (bs τ j) := fun j => by
          rw [hdot, hdot]; change dotProduct _ (opMat G (Ks τ) p *ᵥ _) = kerEvalK G (Ks τ) p j * dotProduct _ _
          rw [kerBasisK_eig, dotProduct_smul, smul_eq_mul]
        have he' : ∑ j, inner ℝ (bs τ j) (b i) * inner ℝ (b i) (opKEuc G (Ks τ) p (bs τ j)) =
            dotProduct (b i).1.ofLp (opMat G (Ks τ) p *ᵥ (b i).1.ofLp) := by
          have hpull : ∑ j, inner ℝ (b i) (inner ℝ (bs τ j) (b i) • opKEuc G (Ks τ) p (bs τ j)) =
              ∑ j, inner ℝ (bs τ j) (b i) * inner ℝ (b i) (opKEuc G (Ks τ) p (bs τ j)) :=
            Finset.sum_congr rfl fun j _ => k_inner_smul _ _ _
          rw [← hpull, he, hdot]; rfl
        dsimp [p_ij]; rw [← he', Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hl j]
        have hsym : inner ℝ (bs τ j).1 (b i).1 = inner ℝ (b i).1 (bs τ j).1 := real_inner_comm _ _
        change w τ * inner ℝ (b i).1 (bs τ j).1 ^ 2 * kerEvalK G (Ks τ) p j =
          w τ * (inner ℝ (bs τ j).1 (b i).1 * (kerEvalK G (Ks τ) p j * inner ℝ (b i).1 (bs τ j).1))
        rw [hsym]; ring
      have hbound := hle (b i).1.ofLp (kerBasisK_mem G K p i)
      have h2 : kerEvalK G K p i = dotProduct (b i).1.ofLp (opMat G K p *ᵥ (b i).1.ofLp) := by
        rw [kerBasisK_eig, dotProduct_smul, smul_eq_mul, kerBasisK_norm, mul_one]
      have hsum : ∑ τ : T, ∑ j : Fin (kDim G p), p_ij (τ, j) * (-kerEvalK G (Ks τ) p j) =
          -(∑ τ : T, w τ * dotProduct (b i).1.ofLp (opMat G (Ks τ) p *ᵥ (b i).1.ofLp)) := by
        simp_rw [mul_neg, Finset.sum_neg_distrib, hτ]
      rw [hsum, h2]; linarith only [hbound]
    have hcvx := convexOn_exp.map_sum_le (t := Finset.univ) (w := p_ij)
      (p := fun q => -kerEvalK G (Ks q.1) p q.2) hnn hsum1 (fun _ _ => Set.mem_univ _)
    refine (Real.exp_le_exp.mpr havg).trans ?_
    simpa only [p_ij, smul_eq_mul, Fintype.sum_prod_type, mul_assoc, Finset.mul_sum] using hcvx
  calc kerSpTrace G K p
      ≤ ∑ i : Fin (kDim G p), ∑ τ : T, w τ *
          ∑ j : Fin (kDim G p), (inner ℝ (b i) (bs τ j)) ^ 2 * Real.exp (-kerEvalK G (Ks τ) p j) :=
        Finset.sum_le_sum fun i _ => hstep i
    _ = ∑ τ : T, w τ * ∑ j : Fin (kDim G p),
          (∑ i : Fin (kDim G p), (inner ℝ (b i) (bs τ j)) ^ 2) * Real.exp (-kerEvalK G (Ks τ) p j) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun τ _ => ?_
        rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul]
    _ = ∑ τ : T, w τ * kerSpTrace G (Ks τ) p := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        congr 1; unfold kerSpTrace; refine Finset.sum_congr rfl fun j _ => ?_
        have := b.sum_sq_inner_right (bs τ j)
        have hbs1 : ‖bs τ j‖ ^ 2 = 1 := by rw [(bs τ).orthonormal.1 j, one_pow]
        rw [hbs1] at this
        have heq : ∑ i : Fin (kDim G p), (inner ℝ (b i) (bs τ j)) ^ 2 = 1 :=
          (Finset.sum_congr rfl fun i _ => rfl).trans this
        rw [heq, one_mul]

lemma kerSpTrace_scale_HMat (G : Board) (p : ℕ) (hp : 2 * p ≤ V G) (t : ℝ) :
    kerSpTrace G (fun x y => t * boardKernel G x y) p = W G t p := by
  rw [W_eq_sum_kEval G p hp t]
  let K' : X G → X G → ℝ := fun x y => t * boardKernel G x y
  let u : Fin (kDim G p) → HSec G p → ℝ := fun i => (kBasis G p i).1.ofLp
  have hu_on : ∀ i j, dotProduct (u i) (u j) =
      @ite ℝ (i = j) (Classical.propDecidable (i = j)) 1 0 := fun i j => by
    have h2 : inner ℝ (kBasis G p i).1 (kBasis G p j).1 = dotProduct (u i) (u j) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [← h2]
    by_cases h : i = j
    · subst h; rw [ite_eq_left rfl]
      change inner ℝ (kBasis G p i) (kBasis G p i) = 1
      rw [real_inner_self_eq_norm_sq, (kBasis G p).orthonormal.1 i, one_pow]
    · rw [ite_eq_right h]
      change inner ℝ (kBasis G p i) (kBasis G p j) = 0
      exact (kBasis G p).orthonormal.2 h
  have hu_mem : ∀ i, u i ∈ KSub G p := fun i => by
    rcases (kBasis G p i).2 with ⟨ψ, hψ, hEq⟩
    have : u i = ψ := congrArg WithLp.ofLp hEq.symm
    rwa [this]
  have hOp : opMat G K' p = t • HMat G p := by dsimp [K']; rw [opMat_smul, opMat_boardKernel]
  have hu_eig : ∀ i, opMat G K' p *ᵥ u i = (t * kEval G p i) • u i := fun i => by
    rw [hOp, Matrix.smul_mulVec, HK_kBasis, smul_smul]
  exact (kerSpTrace_eq_sum_of_basis G K' p u (fun i => t * kEval G p i)
    hu_on hu_mem (Fintype.card_fin _) hu_eig).trans
    (Finset.sum_congr rfl fun i _ => by rw [neg_mul])

lemma kerSpTrace_nonneg_of_eq_W (G : Board) (K : X G → X G → ℝ) (p : ℕ) :
    0 ≤ kerSpTrace G K p := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

/-- Top-sector partition function for a general pair kernel `K`. -/
noncomputable def topZMat (G : Board) (K : X G → X G → ℝ) (b : ℝ) : ℝ :=
  ∑ p ∈ Finset.range (V G / 2 + 1), Real.exp (-b * p) * kerSpTrace G K p

lemma topZMat_pos (G : Board) (K : X G → X G → ℝ) (b : ℝ) : 0 < topZMat G K b := by
  unfold topZMat
  exact Finset.sum_pos (fun p hp =>
    mul_pos (Real.exp_pos _) (kerSpTrace_pos G K (by rw [Finset.mem_range] at hp; omega)))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩

lemma topZMat_boardKernel (G : Board) (t b : ℝ) :
    topZMat G (fun x y => t * boardKernel G x y) b = topZ G t b := by
  unfold topZMat topZ
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_range] at hp
  rw [kerSpTrace_scale_HMat G p (by omega) t]

lemma topZMat_mono_kernel (G : Board) {K₁ K₂ : X G → X G → ℝ} (b : ℝ)
    (hle : ∀ x y : X G, K₁ x y ≤ K₂ x y) :
    topZMat G K₂ b ≤ topZMat G K₁ b :=
  Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
    (kerSpTrace_mono fun v _ => opMat_quad_mono G hle p v) (Real.exp_pos _).le

lemma topZMat_shift (G : Board) {K : X G → X G → ℝ} {C : ℝ}
    (hc : Comparison G C) (hC : 0 < C) {s t a b : ℝ} (ha : 0 ≤ a) (hst : s + C * a ≤ t) :
    topZMat G (fun x y => K x y + t * boardKernel G x y) b ≤
      topZMat G (fun x y => K x y + s * boardKernel G x y) (b + a) := by
  refine Finset.sum_le_sum fun p hp => ?_
  rw [Finset.mem_range] at hp
  have h2p : 2 * p ≤ V G := by omega
  have hstep := kerSpTrace_add_const (G := G)
    (K := fun x y => K x y + s * boardKernel G x y)
    (K' := fun x y => K x y + t * boardKernel G x y) (p := p) (c := a * p) (fun v hv => by
      rw [opMat_add, opMat_add, opMat_smul, opMat_smul, opMat_boardKernel,
        Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
        Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]
      have hH_lb : (p : ℝ) / C * dotProduct v v ≤ dotProduct v (HMat G p *ᵥ v) := by
        cases p with
        | zero =>
          simp only [Nat.cast_zero, zero_div, zero_mul]
          exact quad_HMat_nonneg v
        | succ q =>
          simp only [KSub, LinearMap.mem_ker] at hv
          have hs := hc _ v
          rw [sum_swap_complete_eq, hv, dotProduct_zero, sub_zero] at hs
          have hsize : 2 * ((q : ℝ) + 1) ≤ V G := by exact_mod_cast h2p
          have hVpos : (0 : ℝ) < V G := by exact_mod_cast (by omega : 0 < V G)
          have hqnn : 0 ≤ dotProduct v v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
          have h1 : (V G : ℝ) * (((q + 1 : ℕ) : ℝ) / C * dotProduct v v) ≤ (V G : ℝ) * dotProduct v (HMat G (q + 1) *ᵥ v) := by
            push_cast at hs ⊢
            have hmul := mul_le_mul_of_nonneg_left (show 2 * ((q : ℝ) + 1) ≤ V G from hsize)
              (show 0 ≤ ((q : ℝ) + 1) * dotProduct v v by positivity)
            have hgap : (V G : ℝ) / 2 ≤ (V G : ℝ) - ((q : ℝ) + 1) + 1 := by linarith only [hsize]
            have h4 : 2 * ((q : ℝ) + 1) * (V G : ℝ) * dotProduct v v ≤
                4 * ((q : ℝ) + 1) * ((V G : ℝ) - ((q : ℝ) + 1) + 1) * dotProduct v v := by
              nlinarith [mul_nonneg (show 0 ≤ (q : ℝ) + 1 by positivity) hqnn]
            have hs' : 4 * ((q : ℝ) + 1) * ((V G : ℝ) - ((q : ℝ) + 1) + 1) * dotProduct v v ≤
                2 * C * (V G : ℝ) * dotProduct v (HMat G (q + 1) *ᵥ v) := by linarith only [hs]
            have hfin : 2 * ((q : ℝ) + 1) * (V G : ℝ) * dotProduct v v ≤
                2 * C * (V G : ℝ) * dotProduct v (HMat G (q + 1) *ᵥ v) := h4.trans hs'
            have hdiv : ((q : ℝ) + 1) / C * dotProduct v v ≤ dotProduct v (HMat G (q + 1) *ᵥ v) := by
              have hpos2 : 0 < 2 * (V G : ℝ) * C := by positivity
              rw [div_mul_eq_mul_div, div_le_iff₀ hC]
              nlinarith [hfin, hVpos]
            exact mul_le_mul_of_nonneg_left hdiv hVpos.le
          exact le_of_mul_le_mul_left h1 hVpos
      have h1 : a * (p : ℝ) * dotProduct v v ≤ (C * a) * dotProduct v (HMat G p *ᵥ v) := by
        have := mul_le_mul_of_nonneg_left hH_lb (mul_nonneg hC.le ha)
        have he : C * a * ((p : ℝ) / C * dotProduct v v) = a * (p : ℝ) * dotProduct v v := by field_simp
        rwa [he] at this
      have h2 := mul_le_mul_of_nonneg_right (show C * a ≤ t - s by linarith only [hst]) (quad_HMat_nonneg v)
      linarith only [h1, h2])
  calc Real.exp (-b * p) * kerSpTrace G (fun x y => K x y + t * boardKernel G x y) p
      ≤ Real.exp (-b * p) * (Real.exp (-(a * p)) * kerSpTrace G (fun x y => K x y + s * boardKernel G x y) p) :=
        mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le
    _ = Real.exp (-(b + a) * p) * kerSpTrace G (fun x y => K x y + s * boardKernel G x y) p := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

end SpectralTrace


end FerroHelix
