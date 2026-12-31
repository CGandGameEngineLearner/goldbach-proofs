import Mathlib
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothLowerB1b
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothLowerA

open scoped BigOperators Real Matrix Classical
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy
open FerroSpinGap

/-!
Window lower bound Case B1, Part 3a:
rotation matrices `rotMat`, Pauli Fierz identity, `swap_eq_pauli`,
`projS` idempotence and energy/norm Hopf-integral identities,
and the general block-partition product state energy + Bessel bounds
(`block_proj_W_lower`), following Chapter 31 of
LUOLINGc325/EDGE-Public papers/quantum-ferromagnets-cycles-diffusion/V08/paper.md.
-/

namespace FerroHelix

section LowerB1c

private abbrev Ed (l : ℕ) := Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l)
private abbrev tp {l : ℕ} (e : Ed l) : Conjectures.EdgePublic.FerroSingleDeficitEntropy.X (torus l) :=
  Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e

private lemma cont_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι) {f : ι → α → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma cont_prod {α ι : Type*} [TopologicalSpace α] (s : Finset ι) {f : ι → α → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact continuous_const
  | @insert a t ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma int_sum {ι : Type*} (s : Finset ι) (a b : ℝ) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add ((hf i (Finset.mem_insert_self _ _)).intervalIntegrable a b)
      ((cont_sum t fun j hj => hf j (Finset.mem_insert_of_mem hj)).intervalIntegrable a b),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-! ### 1. Rotation matrix `rotMat` and Pauli Fierz identities -/

/-- `SU(2)` rotation sending `e_0` to `(√(1 - x), √x * ω)^T`. -/
noncomputable def rotMat (x : ℝ) (ω : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.sqrt (1 - x) : ℂ), -(Real.sqrt x : ℂ) * starRingEnd ℂ ω;
     (Real.sqrt x : ℂ) * ω, (Real.sqrt (1 - x) : ℂ)]

lemma rotMat_unitary {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {ω : ℂ} (hω : ‖ω‖ = 1) :
    (rotMat x ω)ᴴ * rotMat x ω = 1 := by
  have h1 : (Real.sqrt (1 - x) : ℂ) ^ 2 = ((1 - x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
  have h2 : (Real.sqrt x : ℂ) ^ 2 = (x : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hx0]
  have hωs : starRingEnd ℂ ω * ω = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω]; simp
  have hωs' : ω * starRingEnd ℂ ω = 1 := by rw [mul_comm]; exact hωs
  ext i j; fin_cases i <;> fin_cases j
  · change ((rotMat x ω)ᴴ * rotMat x ω) 0 0 = 1
    simp only [rotMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
      map_mul, Complex.conj_ofReal]
    calc (Real.sqrt (1 - x) : ℂ) * (Real.sqrt (1 - x) : ℂ) +
          (Real.sqrt x : ℂ) * starRingEnd ℂ ω * ((Real.sqrt x : ℂ) * ω)
        = (Real.sqrt (1 - x) : ℂ) ^ 2 + (Real.sqrt x : ℂ) ^ 2 * (starRingEnd ℂ ω * ω) := by ring
      _ = ((1 - x : ℝ) : ℂ) + (x : ℂ) * 1 := by rw [h1, h2, hωs]
      _ = 1 := by push_cast; ring
  · change ((rotMat x ω)ᴴ * rotMat x ω) 0 1 = 0
    simp only [rotMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
      map_mul, Complex.conj_ofReal]
    ring
  · change ((rotMat x ω)ᴴ * rotMat x ω) 1 0 = 0
    simp only [rotMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
      map_mul, map_neg, Complex.conj_ofReal, starRingEnd_self_apply]
    ring
  · change ((rotMat x ω)ᴴ * rotMat x ω) 1 1 = 1
    simp only [rotMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
      map_mul, map_neg, Complex.conj_ofReal, starRingEnd_self_apply]
    calc -(Real.sqrt x : ℂ) * ω * (-(Real.sqrt x : ℂ) * starRingEnd ℂ ω) +
          (Real.sqrt (1 - x) : ℂ) * (Real.sqrt (1 - x) : ℂ)
        = (Real.sqrt (1 - x) : ℂ) ^ 2 + (Real.sqrt x : ℂ) ^ 2 * (ω * starRingEnd ℂ ω) := by ring
      _ = ((1 - x : ℝ) : ℂ) + (x : ℂ) * 1 := by rw [h1, h2, hωs']
      _ = 1 := by push_cast; ring

lemma rotMat_det {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {ω : ℂ} (hω : ‖ω‖ = 1) :
    rotMat x ω 0 0 * rotMat x ω 1 1 - rotMat x ω 0 1 * rotMat x ω 1 0 = 1 := by
  have h1 : (Real.sqrt (1 - x) : ℂ) ^ 2 = ((1 - x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
  have h2 : (Real.sqrt x : ℂ) ^ 2 = (x : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hx0]
  have hωs : starRingEnd ℂ ω * ω = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω]; simp
  simp only [rotMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc (Real.sqrt (1 - x) : ℂ) * (Real.sqrt (1 - x) : ℂ) -
        (-(Real.sqrt x : ℂ) * starRingEnd ℂ ω) * ((Real.sqrt x : ℂ) * ω)
      = (Real.sqrt (1 - x) : ℂ) ^ 2 + (Real.sqrt x : ℂ) ^ 2 * (starRingEnd ℂ ω * ω) := by ring
    _ = ((1 - x : ℝ) : ℂ) + (x : ℂ) * 1 := by rw [h1, h2, hωs]
    _ = 1 := by push_cast; ring

lemma rotMat_quad_eq_polyF (x : ℝ) (ω : ℂ) (α β γ : ℝ) :
    (∑ i : Fin 2, ∑ j : Fin 2,
      star (rotMat x ω i 0) * su2 α β γ i j * rotMat x ω j 0) = polyF x ω α β γ := by
  unfold polyF; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  fin_cases i <;> fin_cases j <;> simp [rotMat]

/-- Standard Pauli matrices `σ_x, σ_y, σ_z`. -/
noncomputable def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![0, 1; 1, 0]
  | 1 => !![0, -Complex.I; Complex.I, 0]
  | 2 => !![1, 0; 0, -1]

lemma pauli_traceless (a : Fin 3) : pauli a 0 0 + pauli a 1 1 = 0 := by
  fin_cases a <;> simp [pauli]

lemma pauli_fierz (g : Matrix (Fin 2) (Fin 2) ℂ) (v1 v2 : Fin 2 → ℂ) :
    (∑ a : Fin 3,
      (∑ i : Fin 2, ∑ j : Fin 2, star (v1 i) * (g * pauli a) i j * v1 j) *
      (∑ i : Fin 2, ∑ j : Fin 2, star (v2 i) * (g * pauli a) i j * v2 j)) =
    (∑ i : Fin 2, ∑ j : Fin 2, star (v1 i) * g i j * v1 j) *
    (∑ i : Fin 2, ∑ j : Fin 2, star (v2 i) * g i j * v2 j) -
    2 * (star (v1 0) * star (v2 1) - star (v1 1) * star (v2 0)) *
        (v1 0 * v2 1 - v1 1 * v2 0) * (g 0 0 * g 1 1 - g 0 1 * g 1 0) := by
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, pauli, Matrix.mul_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma detV_rotMat {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ω1 ω2 : ℂ) :
    (star (rotMat x ω1 0 0) * star (rotMat x ω2 1 0) -
      star (rotMat x ω1 1 0) * star (rotMat x ω2 0 0)) *
    (rotMat x ω1 0 0 * rotMat x ω2 1 0 - rotMat x ω1 1 0 * rotMat x ω2 0 0) =
    ((x * (1 - x) * ‖ω2 - ω1‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : (Real.sqrt (1 - x) : ℂ) ^ 2 = ((1 - x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
  have h2 : (Real.sqrt x : ℂ) ^ 2 = (x : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hx0]
  have hdet : rotMat x ω1 0 0 * rotMat x ω2 1 0 - rotMat x ω1 1 0 * rotMat x ω2 0 0 =
      (Real.sqrt (1 - x) : ℂ) * (Real.sqrt x : ℂ) * (ω2 - ω1) := by
    simp [rotMat]; ring
  have hsd : star (rotMat x ω1 0 0) * star (rotMat x ω2 1 0) -
      star (rotMat x ω1 1 0) * star (rotMat x ω2 0 0) =
      star (rotMat x ω1 0 0 * rotMat x ω2 1 0 - rotMat x ω1 1 0 * rotMat x ω2 0 0) := by
    simp [star_sub, star_mul']
  rw [hsd, hdet, star_mul', star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
  calc (Real.sqrt (1 - x) : ℂ) * (Real.sqrt x : ℂ) * (starRingEnd ℂ (ω2 - ω1)) *
        ((Real.sqrt (1 - x) : ℂ) * (Real.sqrt x : ℂ) * (ω2 - ω1))
      = (Real.sqrt x : ℂ) ^ 2 * (Real.sqrt (1 - x) : ℂ) ^ 2 * ((ω2 - ω1) * starRingEnd ℂ (ω2 - ω1)) := by ring
    _ = (x : ℂ) * ((1 - x : ℝ) : ℂ) * (Complex.normSq (ω2 - ω1) : ℂ) := by
        rw [h1, h2, Complex.mul_conj]
    _ = ((x * (1 - x) * ‖ω2 - ω1‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.normSq_eq_norm_sq]; push_cast; ring

lemma pauli_swap_coeff (i j i' j' : Fin 2) :
    (if i = j' ∧ j = i' then (1 : ℂ) else 0) =
    (1 / 2 : ℂ) * ((if i = i' ∧ j = j' then 1 else 0) + ∑ a : Fin 3, pauli a i i' * pauli a j j') := by
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
    simp [pauli, Fin.sum_univ_three] <;> norm_num

/-! ### 2. `projS` idempotence and Hopf-integral energy/norm identities -/

lemma projS_idem {l p : ℕ} (hp : 2 * p ≤ V (torus l)) (ψ : State l) :
    projS l p (projS l p ψ) = projS l p ψ :=
  projS_self_on_K hp (projS l p ψ) (projS_supp hp ψ) (fun q hq C hC => by
    subst hq; exact projS_ker hp ψ C hC)

lemma projS_cnormSq_le {l p : ℕ} (hp : 2 * p ≤ V (torus l)) (ψ : State l) :
    cnormSq (projS l p ψ) ≤ cnormSq ψ := by
  have h1 : cinner (projS l p ψ) (projS l p ψ) = cinner ψ (projS l p ψ) := by
    rw [projS_isHermitian, projS_idem hp]
  let w : CState l := fun A => ψ A - projS l p ψ A
  have hsub : 0 ≤ cnormSq w := cnormSq_nonneg _
  have hself : ∀ u : CState l, (cinner u u).re = cnormSq u := fun u => by
    unfold cinner cnormSq; rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun A _ => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hpyth : cnormSq w = cnormSq ψ - cnormSq (projS l p ψ) := by
    rw [← hself w, ← hself ψ, ← hself (projS l p ψ)]
    have hexp : cinner w w =
        cinner ψ ψ - cinner ψ (projS l p ψ) - cinner (projS l p ψ) ψ +
        cinner (projS l p ψ) (projS l p ψ) := by
      unfold cinner; dsimp [w]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [map_sub, sub_mul, mul_sub, mul_sub]; ring
    have h2 : cinner (projS l p ψ) ψ = cinner (projS l p ψ) (projS l p ψ) :=
      (projS_isHermitian l p ψ ψ).trans h1.symm
    have h3 : cinner w w = cinner ψ ψ - cinner (projS l p ψ) (projS l p ψ) := by
      rw [hexp, h2, h1]; ring
    rw [h3, h1, Complex.sub_re]
  linarith only [hsub, hpyth]

lemma hFormC_eq_cinner_HState {l : ℕ} (ψ : CState l) :
    hFormC ψ = (cinner ψ (HState l ψ)).re := by
  unfold hFormC cinner HState
  have h1 : ∀ e : Ed l,
      ∑ A : Config (torus l), ‖ψ (exchange e A) - ψ A‖ ^ 2 =
      2 * ∑ A : Config (torus l), (star (ψ A) * (ψ A - swapState e.1 (tp e) ψ A)).re := fun e => by
    have hsw : ∑ A : Config (torus l), (star (ψ (exchange e A)) * (ψ (exchange e A) - ψ A)).re =
        ∑ A : Config (torus l), (star (ψ A) * (ψ A - ψ (exchange e A))).re :=
      Fintype.sum_equiv
        { toFun := exchange e, invFun := exchange e
          left_inv := exchange_inv e, right_inv := exchange_inv e } _ _ fun A => by
        change (star (ψ (exchange e A)) * (ψ (exchange e A) - ψ A)).re =
          (star (ψ (exchange e A)) * (ψ (exchange e A) - ψ (exchange e (exchange e A)))).re
        rw [exchange_inv]
    have hadd : ∑ A : Config (torus l), ‖ψ (exchange e A) - ψ A‖ ^ 2 =
        ∑ A : Config (torus l), (star (ψ A) * (ψ A - ψ (exchange e A))).re +
        ∑ A : Config (torus l), (star (ψ (exchange e A)) * (ψ (exchange e A) - ψ A)).re := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun A _ => ?_
      rw [← Complex.add_re, ← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
        Complex.normSq_eq_conj_mul_self]
      congr 1; simp only [Complex.star_def, map_sub]; ring
    have heq : ∀ A, ψ (exchange e A) = swapState e.1 (tp e) ψ A := fun _ => rfl
    have hsum_eq : ∑ A : Config (torus l), (star (ψ A) * (ψ A - ψ (exchange e A))).re =
        ∑ A : Config (torus l), (star (ψ A) * (ψ A - swapState e.1 (tp e) ψ A)).re := rfl
    linarith only [hadd, hsw, hsum_eq]
  simp_rw [h1, ← Finset.mul_sum]
  have hre : (∑ A : Config (torus l), star (ψ A) *
        ((1 / 2 : ℂ) * ∑ e : Ed l, (ψ A - swapState e.1 (tp e) ψ A))).re =
      (1 / 2 : ℝ) * ∑ e : Ed l, ∑ A : Config (torus l),
        (star (ψ A) * (ψ A - swapState e.1 (tp e) ψ A)).re := by
    have hpull : (∑ A : Config (torus l), star (ψ A) *
          ((1 / 2 : ℂ) * ∑ e : Ed l, (ψ A - swapState e.1 (tp e) ψ A))) =
        ((1 / 2 : ℝ) : ℂ) * ∑ e : Ed l, ∑ A : Config (torus l),
          star (ψ A) * (ψ A - swapState e.1 (tp e) ψ A) := by
      calc _ = ∑ A, (1 / 2 : ℂ) * ∑ e : Ed l, star (ψ A) * (ψ A - swapState e.1 (tp e) ψ A) :=
              Finset.sum_congr rfl fun A _ => by
                rw [← mul_assoc, mul_comm (star (ψ A)) (1 / 2 : ℂ), mul_assoc, Finset.mul_sum]
        _ = (1 / 2 : ℂ) * ∑ A, ∑ e : Ed l, star (ψ A) * (ψ A - swapState e.1 (tp e) ψ A) := (Finset.mul_sum _ _ _).symm
        _ = _ := by rw [Finset.sum_comm]; push_cast; rfl
    rw [hpull, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ => Complex.re_sum _ _
  have hrhs : (∑ A : Config (torus l), star (ψ A) *
        ((1 / 2 : ℂ) * ∑ e : Ed l, (ψ A - swapState e.1 (FerroSpinGap.tip e) ψ A))).re =
      (∑ A : Config (torus l), star (ψ A) *
        ((1 / 2 : ℂ) * ∑ e : Ed l, (ψ A - swapState e.1 (tp e) ψ A))).re := rfl
  change _ = (∑ A : Config (torus l), star (ψ A) *
        ((1 / 2 : ℂ) * ∑ e : Ed l, (ψ A - swapState e.1 (FerroSpinGap.tip e) ψ A))).re
  rw [hrhs, hre]; ring

private lemma cont_int_param {α : Type*} [TopologicalSpace α] {f : α → ℝ → ℂ}
    (hf : Continuous (Function.uncurry f)) (a b : ℝ) :
    Continuous (fun x => ∫ t in a..b, f x t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf a b

lemma hopfInt_zero : hopfInt (fun _ _ _ => (0 : ℂ)) = 0 := by
  unfold hopfInt; simp

lemma hopfInt_const_mul' (k : ℂ) (F : ℝ → ℝ → ℝ → ℂ) :
    hopfInt (fun α β γ => k * F α β γ) = k * hopfInt F := by
  unfold hopfInt
  have h1 : ∀ α β, (∫ γ in (0 : ℝ)..(2 * Real.pi), k * F α β γ) = k * ∫ γ in (0 : ℝ)..(2 * Real.pi), F α β γ :=
    fun α β => intervalIntegral.integral_const_mul k _
  have h2 : ∀ α, (∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), k * F α β γ) =
      k * ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), F α β γ :=
    fun α => by
      simp_rw [h1 α]
      exact intervalIntegral.integral_const_mul k _
  have h3 : (∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α) : ℂ) *
        ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), k * F α β γ) =
      k * ∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α) : ℂ) *
        ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), F α β γ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun α _ => by rw [h2 α]; ring
  dsimp only; rw [h3]; ring

lemma hopfInt_add (F G : ℝ → ℝ → ℝ → ℂ)
    (hF : Continuous (fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2))
    (hG : Continuous (fun q : ℝ × ℝ × ℝ => G q.1 q.2.1 q.2.2)) :
    hopfInt (fun α β γ => F α β γ + G α β γ) = hopfInt F + hopfInt G := by
  unfold hopfInt
  have hsin : Continuous (fun α : ℝ => (Real.sin (2 * α) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hcF_g : ∀ α β, Continuous (fun γ : ℝ => F α β γ) := fun α β =>
    hF.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hcG_g : ∀ α β, Continuous (fun γ : ℝ => G α β γ) := fun α β =>
    hG.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hcF_b2 : Continuous (Function.uncurry fun α β => ∫ γ in (0 : ℝ)..(2 * Real.pi), F α β γ) :=
    cont_int_param (f := fun (p : ℝ × ℝ) (γ : ℝ) => F p.1 p.2 γ)
      (hF.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))) 0 (2 * Real.pi)
  have hcG_b2 : Continuous (Function.uncurry fun α β => ∫ γ in (0 : ℝ)..(2 * Real.pi), G α β γ) :=
    cont_int_param (f := fun (p : ℝ × ℝ) (γ : ℝ) => G p.1 p.2 γ)
      (hG.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))) 0 (2 * Real.pi)
  have h1 : ∀ α β, (∫ γ in (0 : ℝ)..(2 * Real.pi), F α β γ + G α β γ) =
      (∫ γ in (0 : ℝ)..(2 * Real.pi), F α β γ) + (∫ γ in (0 : ℝ)..(2 * Real.pi), G α β γ) :=
    fun α β => intervalIntegral.integral_add ((hcF_g α β).intervalIntegrable _ _) ((hcG_g α β).intervalIntegrable _ _)
  have h2 : ∀ α, (∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), F α β γ + G α β γ) =
      (∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), F α β γ) +
      (∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), G α β γ) := fun α => by
    rw [show (fun β => ∫ γ in (0 : ℝ)..(2 * Real.pi), F α β γ + G α β γ) =
        fun β => (∫ γ in (0 : ℝ)..(2 * Real.pi), F α β γ) + (∫ γ in (0 : ℝ)..(2 * Real.pi), G α β γ) from
      funext (h1 α)]
    exact intervalIntegral.integral_add
      ((hcF_b2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((hcG_b2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  have h3 : (∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α) : ℂ) *
        ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), F α β γ + G α β γ) =
      (∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α) : ℂ) *
        ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), F α β γ) +
      (∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * α) : ℂ) *
        ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), G α β γ) := by
    rw [show (fun α => (Real.sin (2 * α) : ℂ) * ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), F α β γ + G α β γ) =
        fun α => (Real.sin (2 * α) : ℂ) * (∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), F α β γ) +
          (Real.sin (2 * α) : ℂ) * (∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), G α β γ) from
      funext fun α => by rw [h2 α, mul_add]]
    exact intervalIntegral.integral_add
      ((hsin.mul (cont_int_param hcF_b2 0 (2 * Real.pi))).intervalIntegrable _ _)
      ((hsin.mul (cont_int_param hcG_b2 0 (2 * Real.pi))).intervalIntegrable _ _)
  dsimp only; rw [h3, mul_add]

lemma hopfInt_lin_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (F : ι → ℝ → ℝ → ℝ → ℂ)
    (hcont : ∀ i ∈ s, Continuous (fun q : ℝ × ℝ × ℝ => F i q.1 q.2.1 q.2.2)) :
    hopfInt (fun α β γ => ∑ i ∈ s, c i * F i α β γ) = ∑ i ∈ s, c i * hopfInt (F i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact hopfInt_zero
  | @insert a t ha ih =>
    have hca : Continuous (fun q : ℝ × ℝ × ℝ => c a * F a q.1 q.2.1 q.2.2) :=
      continuous_const.mul (hcont a (Finset.mem_insert_self _ _))
    have hct : Continuous (fun q : ℝ × ℝ × ℝ => ∑ i ∈ t, c i * F i q.1 q.2.1 q.2.2) :=
      cont_sum t fun i hi => continuous_const.mul (hcont i (Finset.mem_insert_of_mem hi))
    have hrew : (fun α β γ => ∑ i ∈ insert a t, c i * F i α β γ) =
        fun α β γ => c a * F a α β γ + ∑ i ∈ t, c i * F i α β γ :=
      funext fun α => funext fun β => funext fun γ => Finset.sum_insert ha
    rw [hrew, hopfInt_add _ _ hca hct, hopfInt_const_mul', Finset.sum_insert ha,
      ih (fun i hi => hcont i (Finset.mem_insert_of_mem hi))]

private lemma cinner_hopf_pull {l p : ℕ} (ψ φ : State l) :
    cinner ψ (projS l p φ) =
      ((V (torus l) - 2 * p + 1 : ℕ) : ℂ) *
      hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) * cinner ψ (actAll (su2 α β γ) φ)) := by
  unfold cinner projS
  have h1 : ∑ A : Config (torus l), star (ψ A) * (((V (torus l) - 2 * p + 1 : ℕ) : ℂ) *
        hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) * actAll (su2 α β γ) φ A)) =
      ((V (torus l) - 2 * p + 1 : ℕ) : ℂ) *
        ∑ A : Config (torus l), star (ψ A) *
          hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) * actAll (su2 α β γ) φ A) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  change ∑ A : Config (torus l), star (ψ A) * (((V (torus l) - 2 * p + 1 : ℕ) : ℂ) *
        hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) * actAll (su2 α β γ) φ A)) = _
  have hlin_eq : (∑ A : Config (torus l), star (ψ A) *
        hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) * actAll (su2 α β γ) φ A)) =
      hopfInt (fun α β γ => ∑ A : Config (torus l), star (ψ A) *
        ((star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) * actAll (su2 α β γ) φ A)) :=
    (hopfInt_lin_sum (Finset.univ : Finset (Config (torus l))) (fun A => star (ψ A))
      (fun A α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) * actAll (su2 α β γ) φ A)
      (fun A _ => projS_continuous_integrand φ A)).symm
  rw [h1, hlin_eq]
  refine congrArg (((V (torus l) - 2 * p + 1 : ℕ) : ℂ) * ·) (congrArg hopfInt ?_)
  funext α β γ
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma cnormSq_projS_eq {l p : ℕ} (hp : 2 * p ≤ V (torus l)) (ψ : State l) :
    cnormSq (projS l p ψ) =
      ((V (torus l) - 2 * p + 1 : ℕ) : ℝ) *
      (hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
        cinner ψ (actAll (su2 α β γ) ψ))).re := by
  have h1 : cinner (projS l p ψ) (projS l p ψ) = cinner ψ (projS l p ψ) := by
    rw [projS_isHermitian, projS_idem hp]
  have hr : (cinner (projS l p ψ) (projS l p ψ)).re = cnormSq (projS l p ψ) := by
    unfold cinner cnormSq; rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun A _ => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [← hr, h1, cinner_hopf_pull, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]

lemma hFormC_projS_eq {l p : ℕ} (hp : 2 * p ≤ V (torus l)) (ψ : State l) :
    hFormC (projS l p ψ) =
      ((V (torus l) - 2 * p + 1 : ℕ) : ℝ) *
      (hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
        cinner ψ (actAll (su2 α β γ) (HState l ψ)))).re := by
  have hci_h : ∀ (a : State l), hFormC a = (cinner a (HState l a)).re := hFormC_eq_cinner_HState
  rw [hci_h (projS l p ψ), ← projS_HState, projS_isHermitian, projS_idem hp,
    projS_HState, ← projS_HState, cinner_hopf_pull, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]

/-- A state in the image of `projS l p` is fixed by `projTopC l p`. -/
lemma projTopC_projS {l p : ℕ} (hp : 2 * p ≤ V (torus l)) (ψ : State l) :
    projTopC l p (projS l p ψ) = projS l p ψ := by
  let φ : State l := projS l p ψ
  have hsupp : ∀ A, A.card ≠ p → φ A = 0 := projS_supp hp ψ
  have hker : ∀ q, p = q + 1 → ∀ C : Config (torus l), C.card = q →
      ∑ x ∈ Cᶜ, φ (insert x C) = 0 := fun q hq C hC => by
    subst hq; exact projS_ker hp ψ C hC
  have hmem : ∀ (u : HSec (torus l) p → ℝ),
      (∀ q (hq : p = q + 1) (C : Config (torus l)) (hC : C.card = q),
        ∑ x : X (torus l), (if hx : x ∈ C then (0 : ℝ) else u ⟨insert x C, by
          rw [Finset.card_insert_of_notMem hx, hC, hq]⟩) = 0) →
      toEuc (torus l) p u ∈ KEuc (torus l) p := fun u hu => by
    refine ⟨u, ?_, rfl⟩
    cases p with
    | zero => exact Submodule.mem_top
    | succ q =>
      change Conjectures.EdgePublic.FerroSingleDeficitEntropy.Sp (torus l) q u = 0
      funext C
      have h := hu q rfl C.1 C.2
      have hsp : Conjectures.EdgePublic.FerroSingleDeficitEntropy.Sp (torus l) q u C =
          ∑ x : X (torus l), if hx : x ∈ C.1 then (0 : ℝ) else u ⟨insert x C.1, by
            rw [Finset.card_insert_of_notMem hx, C.2]⟩ := by
        change (∑ x : { x : X (torus l) // x ∉ C.1 }, u ⟨insert x.1 C.1, by
          rw [Finset.card_insert_of_notMem x.2, C.2]⟩) = _
        rw [Finset.sum_dite]; simp only [Finset.sum_const_zero, zero_add]
        exact Finset.sum_bij (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ he => Subtype.ext (congrArg (fun z => z.1) he))
          (fun y _ => ⟨⟨y.1, (Finset.mem_filter.mp y.2).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      exact hsp.trans h
  have hre_in : toEuc (torus l) p (fun A => (φ A.1).re) ∈ KEuc (torus l) p :=
    hmem _ fun q hq C hC => by
      have h := congrArg Complex.re (hker q hq C hC)
      rw [Complex.re_sum, Complex.zero_re] at h
      calc ∑ x : X (torus l), (if hx : x ∈ C then (0 : ℝ) else (φ (insert x C)).re)
          = ∑ x ∈ Finset.univ.filter (fun x : X (torus l) => x ∉ C), (φ (insert x C)).re := by
              rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun x _ => by
                by_cases hx : x ∈ C <;> simp [hx]
        _ = ∑ x ∈ Cᶜ, (φ (insert x C)).re := by
              congr 1; ext x; simp
        _ = 0 := h
  have him_in : toEuc (torus l) p (fun A => (φ A.1).im) ∈ KEuc (torus l) p :=
    hmem _ fun q hq C hC => by
      have h := congrArg Complex.im (hker q hq C hC)
      rw [Complex.im_sum, Complex.zero_im] at h
      calc ∑ x : X (torus l), (if hx : x ∈ C then (0 : ℝ) else (φ (insert x C)).im)
          = ∑ x ∈ Finset.univ.filter (fun x : X (torus l) => x ∉ C), (φ (insert x C)).im := by
              rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun x _ => by
                by_cases hx : x ∈ C <;> simp [hx]
        _ = ∑ x ∈ Cᶜ, (φ (insert x C)).im := by
              congr 1; ext x; simp
        _ = 0 := h
  have hexp_r : ∀ (u : HSec (torus l) p → ℝ), toEuc (torus l) p u ∈ KEuc (torus l) p →
      ∀ A : HSec (torus l) p,
        ∑ i : Fin (kDim (torus l) p),
          (∑ B : HSec (torus l) p, (kBasis (torus l) p i).1.ofLp B * u B) *
          (kBasis (torus l) p i).1.ofLp A = u A := fun u hu A => by
    let su : KEuc (torus l) p := ⟨toEuc (torus l) p u, hu⟩
    have hr := (kBasis (torus l) p).sum_repr su
    have hval := congrArg (fun x : KEuc (torus l) p => x.1.ofLp A) hr
    dsimp [su] at hval; rw [← hval]; simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower,
      WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hin : (kBasis (torus l) p).repr su i =
        ∑ B : HSec (torus l) p, (kBasis (torus l) p i).1.ofLp B * u B := by
      rw [(kBasis (torus l) p).repr_apply_apply]
      change inner ℝ (kBasis (torus l) p i).1 (toEuc (torus l) p u) = _
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
    rw [hin]
  funext A; unfold projTopC
  by_cases hA : A.card = p
  · simp only [hA, dite_true]
    have hre := hexp_r (fun B => (φ B.1).re) hre_in ⟨A, hA⟩
    have him := hexp_r (fun B => (φ B.1).im) him_in ⟨A, hA⟩
    apply Complex.ext
    · rw [Complex.re_sum, ← hre]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.re_sum]
      congr 1; exact Finset.sum_congr rfl fun B _ => by rw [Complex.re_ofReal_mul]
    · rw [Complex.im_sum, ← him]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, Complex.im_sum]
      congr 1; exact Finset.sum_congr rfl fun B _ => by rw [Complex.im_ofReal_mul]
  · simp only [hA, dite_false, mul_zero, Finset.sum_const_zero]; exact (hsupp A hA).symm

/-- `top_proj_W_lower` applied directly to `projS l p (ψ α)`! -/
lemma projS_W_lower {l p : ℕ} (hp : 2 * p ≤ V (torus l)) {t : ℝ} (ht : 0 ≤ t)
    {I : Type} [Fintype I] (ψ : I → CState l)
    (hbess : ∀ w : CState l, ∑ i : I, ‖cdot w (ψ i)‖ ^ 2 ≤ cnormSq w) :
    ∑ i : I, (if cnormSq (projS l p (ψ i)) = 0 then (0 : ℝ) else
      cnormSq (projS l p (ψ i)) * Real.exp (-t * (hFormC (projS l p (ψ i)) / cnormSq (projS l p (ψ i))))) ≤
    W (torus l) t p := by
  have hbess' : ∀ w : CState l, ∑ i : I, ‖cdot w (projS l p (ψ i))‖ ^ 2 ≤ cnormSq w := fun w => by
    have heq : ∀ i, cdot w (projS l p (ψ i)) = cdot (projS l p w) (ψ i) := fun i =>
      (projS_isHermitian l p w (ψ i)).symm
    simp_rw [heq]; exact (hbess (projS l p w)).trans (projS_cnormSq_le hp w)
  have h := top_proj_W_lower hp ht (fun i => projS l p (ψ i))
    (fun i => projS_supp hp (ψ i)) hbess'
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h
  rw [projTopC_projS hp (ψ i)]

/-! ### 3. Polarized `actAllB_highest_weight` and `swapStateB` on finite blocks -/

noncomputable def swapStateB {B : Type*} [Fintype B] [DecidableEq B]
    (x y : B) (ψ : Finset B → ℂ) : Finset B → ℂ :=
  fun A => ψ (A.image (Equiv.swap x y))

lemma swapStateB_eq_pauli {B : Type*} [Fintype B] [DecidableEq B]
    (x y : B) (hxy : x ≠ y) (ψ : Finset B → ℂ) :
    swapStateB x y ψ = (1 / 2 : ℂ) • (ψ + ∑ a : Fin 3, actSiteB (pauli a) x (actSiteB (pauli a) y ψ)) := by
  funext A; unfold swapStateB actSiteB
  simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul]
  let setXY : Fin 2 → Fin 2 → Finset B := fun i j =>
    (if i = 1 then insert x (if j = 1 then insert y A else A.erase y)
     else (if j = 1 then insert y A else A.erase y).erase x)
  have hsum : ∑ a : Fin 3, ∑ i : Fin 2, pauli a (indB A x) i *
        ∑ j : Fin 2, pauli a (indB (if i = 1 then insert x A else A.erase x) y) j *
          ψ (if j = 1 then insert y (if i = 1 then insert x A else A.erase x)
             else (if i = 1 then insert x A else A.erase x).erase y) =
      ∑ i : Fin 2, ∑ j : Fin 2, (∑ a : Fin 3, pauli a (indB A x) i * pauli a (indB A y) j) *
        ψ (setXY i j) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
    have hy : indB (if i = 1 then insert x A else A.erase x) y = indB A y := by
      fin_cases i <;> simp [indB, hxy.symm]
    have hset : (if j = 1 then insert y (if i = 1 then insert x A else A.erase x)
        else (if i = 1 then insert x A else A.erase x).erase y) = setXY i j := by
      ext z; dsimp [setXY]; fin_cases i <;> fin_cases j <;>
        by_cases hzx : z = x <;> by_cases hzy : z = y <;> simp_all [hxy.symm]
    rw [hy, hset]; ring
  rw [hsum]
  have hmem_set : ∀ (i j : Fin 2) (z : B),
      z ∈ setXY i j ↔ if z = x then i = 1 else if z = y then j = 1 else z ∈ A := fun i j z => by
    dsimp [setXY]; fin_cases i <;> fin_cases j <;>
      by_cases hzx : z = x <;> by_cases hzy : z = y <;>
      simp [hzx, hzy, hxy, hxy.symm]
  have hind_eq : ∀ (u : B), (indB A u = 1) ↔ u ∈ A := fun u => by
    unfold indB; by_cases h : u ∈ A <;> simp [h]
  have hset_id : setXY (indB A x) (indB A y) = A := by
    ext z; rw [hmem_set]; by_cases hzx : z = x
    · subst hzx; simp [hind_eq]
    · by_cases hzy : z = y
      · subst hzy; simp [hzx, hind_eq]
      · simp [hzx, hzy]
  have hset_sw : setXY (indB A y) (indB A x) = A.image (Equiv.swap x y) := by
    ext z; rw [hmem_set, Finset.mem_image]
    have hiff : (∃ a ∈ A, Equiv.swap x y a = z) ↔ Equiv.swap x y z ∈ A :=
      ⟨fun ⟨a, ha, he⟩ => by
        have := congrArg (Equiv.swap x y) he; rw [Equiv.swap_apply_self] at this; exact this ▸ ha,
       fun hz => ⟨Equiv.swap x y z, hz, Equiv.swap_apply_self x y z⟩⟩
    rw [hiff]
    by_cases hzx : z = x
    · subst hzx; simp [Equiv.swap_apply_left, hind_eq]
    · by_cases hzy : z = y
      · subst hzy; simp [hzx, Equiv.swap_apply_right, hind_eq]
      · simp [hzx, hzy, Equiv.swap_apply_of_ne_of_ne hzx hzy]
  have h1 : ψ A + ∑ i : Fin 2, ∑ j : Fin 2, (∑ a : Fin 3, pauli a (indB A x) i * pauli a (indB A y) j) *
        ψ (setXY i j) =
      ∑ i : Fin 2, ∑ j : Fin 2, ((if indB A x = i ∧ indB A y = j then (1 : ℂ) else 0) +
        ∑ a : Fin 3, pauli a (indB A x) i * pauli a (indB A y) j) * ψ (setXY i j) := by
    have hdiag : ∑ i : Fin 2, ∑ j : Fin 2, (if indB A x = i ∧ indB A y = j then (1 : ℂ) else 0) * ψ (setXY i j) =
        ψ A := by
      rw [Finset.sum_eq_single (indB A x)]
      · rw [Finset.sum_eq_single (indB A y)]
        · simp [hset_id]
        · intro j _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hne; exact Finset.sum_eq_zero fun j _ => by simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, Finset.mul_sum]; simp_rw [Finset.mul_sum, ← mul_assoc, ← pauli_swap_coeff]
  rw [Finset.sum_eq_single (indB A y)]
  · rw [Finset.sum_eq_single (indB A x)]
    · simp [hset_sw]
    · intro j _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hne; exact Finset.sum_eq_zero fun j _ => by simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma LpB_swapStateB {B : Type*} [Fintype B] [DecidableEq B]
    (x y : B) (φ : Finset B → ℂ) : LpB (swapStateB x y φ) = swapStateB x y (LpB φ) := by
  funext A; unfold LpB swapStateB
  refine (Equiv.sum_comp (Equiv.swap x y) _).symm.trans (Finset.sum_congr rfl fun z _ => ?_)
  have hmem : Equiv.swap x y z ∈ A ↔ z ∈ A.image (Equiv.swap x y) := by
    simp only [Finset.mem_image]
    exact ⟨fun h => ⟨Equiv.swap x y z, h, Equiv.swap_apply_self x y z⟩,
           fun ⟨w, hw, he⟩ => by have := congrArg (Equiv.swap x y) he; rw [Equiv.swap_apply_self] at this; exact this ▸ hw⟩
  by_cases h : z ∈ A.image (Equiv.swap x y)
  · simp [h, hmem.mpr h]
  · simp only [h, mt hmem.mp h, ite_false]
    congr 1; ext w; simp only [Finset.mem_image, Finset.mem_insert]
    constructor
    · rintro ⟨u, (rfl | hu), rfl⟩
      · left; exact Equiv.swap_apply_self x y z
      · right; exact ⟨u, hu, rfl⟩
    · rintro (rfl | ⟨u, hu, rfl⟩)
      · exact ⟨Equiv.swap x y w, Or.inl rfl, Equiv.swap_apply_self x y w⟩
      · exact ⟨u, Or.inr hu, rfl⟩

lemma actAllB_highest_weight_pol {B : Type*} [Fintype B] [DecidableEq B]
    (g : Matrix (Fin 2) (Fin 2) ℂ) (hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1)
    {k : ℕ} (hk : 2 * k ≤ Fintype.card B)
    {φ χ : Finset B → ℂ}
    (hφs : ∀ A : Finset B, A.card ≠ k → φ A = 0) (hφt : LpB φ = 0)
    (hχs : ∀ A : Finset B, A.card ≠ k → χ A = 0) (hχt : LpB χ = 0) :
    cinnerB φ (actAllB g χ) = (g 0 0) ^ (Fintype.card B - 2 * k) * cinnerB φ χ := by
  have hL_lin : ∀ (a b : ℂ), LpB (a • φ + b • χ) = 0 := fun a b => by
    funext A; unfold LpB; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    calc ∑ x, (if x ∈ A then 0 else a * φ (insert x A) + b * χ (insert x A))
        = a * (∑ x, if x ∈ A then 0 else φ (insert x A)) +
          b * (∑ x, if x ∈ A then 0 else χ (insert x A)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      _ = 0 := by
            change a * LpB φ A + b * LpB χ A = 0; rw [hφt, hχt]; simp
  have hS_lin : ∀ (a b : ℂ) (A : Finset B), A.card ≠ k → (a • φ + b • χ) A = 0 :=
    fun a b A hA => by simp [hφs A hA, hχs A hA]
  have hpol : ∀ (T : (Finset B → ℂ) → (Finset B → ℂ)),
      (∀ u v, T (u + v) = T u + T v) → (∀ c u, T (c • u) = c • T u) →
      4 * cinnerB φ (T χ) =
        cinnerB ((1 : ℂ) • φ + (1 : ℂ) • χ) (T ((1 : ℂ) • φ + (1 : ℂ) • χ)) -
        cinnerB ((1 : ℂ) • φ + (-1 : ℂ) • χ) (T ((1 : ℂ) • φ + (-1 : ℂ) • χ)) -
        Complex.I * cinnerB ((1 : ℂ) • φ + Complex.I • χ) (T ((1 : ℂ) • φ + Complex.I • χ)) +
        Complex.I * cinnerB ((1 : ℂ) • φ + (-Complex.I) • χ) (T ((1 : ℂ) • φ + (-Complex.I) • χ)) :=
    fun T hadd hsm => by
      have hexp : ∀ b : ℂ, cinnerB ((1 : ℂ) • φ + b • χ) (T ((1 : ℂ) • φ + b • χ)) =
          cinnerB φ (T φ) + b * cinnerB φ (T χ) + star b * cinnerB χ (T φ) + (star b * b) * cinnerB χ (T χ) :=
        fun b => by
          rw [hadd, hsm, hsm]; unfold cinnerB
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul', one_mul]
          calc ∑ A, (star (φ A) + star b * star (χ A)) * (T φ A + b * T χ A)
              = ∑ A, (star (φ A) * T φ A + b * (star (φ A) * T χ A) +
                  star b * (star (χ A) * T φ A) + star b * b * (star (χ A) * T χ A)) :=
                Finset.sum_congr rfl fun _ _ => by ring
            _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hexp 1, hexp (-1), hexp Complex.I, hexp (-Complex.I)]
      simp only [star_one, star_neg, Complex.star_def, Complex.conj_I]
      ring_nf; rw [Complex.I_sq]; ring
  have h1 := hpol (actAllB g)
    (fun u v => funext fun A => by unfold actAllB; simp [mul_add, Finset.sum_add_distrib])
    (fun c u => funext fun A => by unfold actAllB; simp [Finset.mul_sum, mul_left_comm])
  have h2 := hpol id (fun _ _ => rfl) (fun _ _ => rfl)
  have hq : ∀ b : ℂ, cinnerB ((1 : ℂ) • φ + b • χ) (actAllB g ((1 : ℂ) • φ + b • χ)) =
      (g 0 0) ^ (Fintype.card B - 2 * k) * cinnerB ((1 : ℂ) • φ + b • χ) ((1 : ℂ) • φ + b • χ) :=
    fun b => actAllB_highest_weight g hdet hk (hS_lin 1 b) (hL_lin 1 b)
  rw [hq 1, hq (-1), hq Complex.I, hq (-Complex.I)] at h1
  dsimp only [id_eq] at h2
  linear_combination (1 / 4 : ℂ) * (h1 - (g 0 0) ^ (Fintype.card B - 2 * k) * h2)

lemma actAllB_rot_swap {B : Type*} [Fintype B] [DecidableEq B]
    (R g : Matrix (Fin 2) (Fin 2) ℂ)
    (hRu : Rᴴ * R = 1) (hRdet : R 0 0 * R 1 1 - R 0 1 * R 1 0 = 1)
    (hgdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1)
    {k : ℕ} (hk : 2 * k ≤ Fintype.card B)
    {φ : Finset B → ℂ} (hsupp : ∀ A : Finset B, A.card ≠ k → φ A = 0) (htop : LpB φ = 0)
    (x y : B) :
    let q : ℂ := ∑ i : Fin 2, ∑ j : Fin 2, star (R i 0) * g i j * R j 0
    cinnerB (actAllB R φ) (actAllB g (swapStateB x y (actAllB R φ))) =
      q ^ (Fintype.card B - 2 * k) * cinnerB φ (swapStateB x y φ) := by
  intro q
  have hRRh : R * Rᴴ = 1 := by
    have hmul : R * !![R 1 1, -R 0 1; -R 1 0, R 0 0] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | linear_combination hRdet | ring
    have hinv : Rᴴ = !![R 1 1, -R 0 1; -R 1 0, R 0 0] := by
      calc Rᴴ = Rᴴ * (R * !![R 1 1, -R 0 1; -R 1 0, R 0 0]) := by rw [hmul, Matrix.mul_one]
        _ = (Rᴴ * R) * _ := by rw [Matrix.mul_assoc]
        _ = _ := by rw [hRu, Matrix.one_mul]
    rw [hinv]; exact hmul
  have hcomm : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (ψ : Finset B → ℂ),
      actAllB M (swapStateB x y ψ) = swapStateB x y (actAllB M ψ) := fun M ψ => by
    funext A; unfold actAllB swapStateB
    exact (Equiv.sum_comp (Equiv.swap x y).finsetCongr _).symm.trans (Finset.sum_congr rfl fun C _ => by
      have hC_im : (Equiv.swap x y).finsetCongr C = C.image (Equiv.swap x y) := by
        ext w; simp only [Equiv.finsetCongr_apply, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_image]
      have hinv_im : (C.image (Equiv.swap x y)).image (Equiv.swap x y) = C := by
        rw [Finset.image_image]
        have hid : ((Equiv.swap x y : B → B) ∘ (Equiv.swap x y : B → B)) = id := funext (Equiv.swap_apply_self x y)
        rw [hid, Finset.image_id]
      rw [hC_im, hinv_im]; congr 1
      refine (Equiv.prod_comp (Equiv.swap x y) _).symm.trans (Finset.prod_congr rfl fun z _ => ?_)
      have hm : ∀ (S : Finset B), indB (S.image (Equiv.swap x y)) (Equiv.swap x y z) = indB S z := fun S => by
        unfold indB
        have : Equiv.swap x y z ∈ S.image (Equiv.swap x y) ↔ z ∈ S := by
          simp only [Finset.mem_image]
          exact ⟨fun ⟨w, hw, he⟩ => (Equiv.swap x y).injective he ▸ hw, fun hz => ⟨z, hz, rfl⟩⟩
        simp [this]
      have hA_im : indB A (Equiv.swap x y z) = indB (A.image (Equiv.swap x y)) z := by
        have h := hm (A.image (Equiv.swap x y))
        rw [Finset.image_image] at h
        have hid : ((Equiv.swap x y : B → B) ∘ (Equiv.swap x y : B → B)) = id := funext (Equiv.swap_apply_self x y)
        rw [hid, Finset.image_id] at h; exact h
      rw [hA_im, hm C])
  have hLHS : cinnerB (actAllB R φ) (actAllB g (swapStateB x y (actAllB R φ))) =
      cinnerB φ (actAllB (Rᴴ * g * R) (swapStateB x y φ)) := by
    rw [← hcomm R φ]
    have h2 : cinnerB (actAllB R φ) (actAllB g (actAllB R (swapStateB x y φ))) =
        cinnerB φ (actAllB Rᴴ (actAllB g (actAllB R (swapStateB x y φ)))) := by
      have := cinnerB_actAllB Rᴴ φ (actAllB g (actAllB R (swapStateB x y φ)))
      simpa [Matrix.conjTranspose_conjTranspose] using this.symm
    rw [h2, actAllB_mul, actAllB_mul]
  let g' := Rᴴ * g * R
  have hg'_det : g' 0 0 * g' 1 1 - g' 0 1 * g' 1 0 = 1 := by
    have hd : ∀ (M N : Matrix (Fin 2) (Fin 2) ℂ),
        (M * N) 0 0 * (M * N) 1 1 - (M * N) 0 1 * (M * N) 1 0 =
        (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (N 0 0 * N 1 1 - N 0 1 * N 1 0) := fun M N => by
      simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hRh : Rᴴ 0 0 * Rᴴ 1 1 - Rᴴ 0 1 * Rᴴ 1 0 = 1 := by
      have h1 := hd Rᴴ R; rw [hRu] at h1
      simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, sub_zero] at h1
      rw [hRdet, mul_one] at h1; exact h1.symm
    dsimp [g']; rw [hd, hd, hRh, hgdet, hRdet]; ring
  have hg'_00 : g' 0 0 = q := by
    dsimp [g', q]; simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]; ring
  have hχs : ∀ A : Finset B, A.card ≠ k → swapStateB x y φ A = 0 := fun A hA =>
    hsupp _ (by rwa [Finset.card_image_of_injective _ (Equiv.swap x y).injective])
  have hχt : LpB (swapStateB x y φ) = 0 := by rw [LpB_swapStateB, htop]; rfl
  rw [hLHS, actAllB_highest_weight_pol g' hg'_det hk hsupp htop hχs hχt, hg'_00]

/-! ### 4. General block-partition state on `torus l` -/

/-- A partition of `X (torus l)` into disjoint blocks `site i`, assigned to slabs `slab i : Fin z`. -/
structure BlockPart (l z : ℕ) where
  Idx : Type
  fintypeIdx : Fintype Idx
  decEqIdx : DecidableEq Idx
  site : Idx → Type
  fintypeSite : ∀ i, Fintype (site i)
  decEqSite : ∀ i, DecidableEq (site i)
  equiv : (Σ i : Idx, site i) ≃ X (torus l)
  slab : Idx → Fin z
  deg : Idx → ℕ
  hk : ∀ i, 2 * deg i + 1 ≤ @Fintype.card (site i) (fintypeSite i)

instance {l z : ℕ} (P : BlockPart l z) : Fintype P.Idx := P.fintypeIdx
instance {l z : ℕ} (P : BlockPart l z) : DecidableEq P.Idx := P.decEqIdx
instance {l z : ℕ} (P : BlockPart l z) (i : P.Idx) : Fintype (P.site i) := P.fintypeSite i
instance {l z : ℕ} (P : BlockPart l z) (i : P.Idx) : DecidableEq (P.site i) := P.decEqSite i

namespace BlockPart

variable {l z : ℕ} (P : BlockPart l z)

def blkSize (i : P.Idx) : ℕ := Fintype.card (P.site i) - 2 * P.deg i

def slabM (s : Fin z) : ℕ := ∑ i ∈ Finset.univ.filter (fun i => P.slab i = s), P.blkSize i

def totalD : ℕ := ∑ i : P.Idx, P.deg i

def totalM : ℕ := ∑ s : Fin z, P.slabM s

lemma totalM_eq : P.totalM = V (torus l) - 2 * P.totalD := by
  have hcard : V (torus l) = ∑ i : P.Idx, Fintype.card (P.site i) := by
    rw [← card_X (torus l), ← Fintype.card_congr P.equiv, Fintype.card_sigma]
  have hm : P.totalM = ∑ i : P.Idx, P.blkSize i := by
    unfold totalM slabM
    exact (Finset.sum_fiberwise_of_maps_to (g := P.slab) (fun _ _ => Finset.mem_univ _) P.blkSize)
  rw [hm, hcard, totalD, Finset.mul_sum]
  have hadd : (∑ i : P.Idx, P.blkSize i) + ∑ i : P.Idx, 2 * P.deg i = ∑ i : P.Idx, Fintype.card (P.site i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold blkSize; have := P.hk i; omega
  omega

/-- Canonical equivalence between product of block configs and `Config (torus l)`. -/
def cfgEquiv : (∀ i : P.Idx, Finset (P.site i)) ≃ Config (torus l) where
  toFun C := Finset.univ.filter fun x => (P.equiv.symm x).2 ∈ C (P.equiv.symm x).1
  invFun A i := Finset.univ.filter fun a => P.equiv ⟨i, a⟩ ∈ A
  left_inv C := funext fun i => by ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [P.equiv.symm_apply_apply]
  right_inv A := by ext x; simp [Equiv.apply_symm_apply]

lemma mem_cfgEquiv_iff (C : ∀ i : P.Idx, Finset (P.site i)) (i : P.Idx) (a : P.site i) :
    P.equiv ⟨i, a⟩ ∈ P.cfgEquiv C ↔ a ∈ C i := by
  simp only [cfgEquiv, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [P.equiv.symm_apply_apply]

lemma ind_cfgEquiv (C : ∀ i : P.Idx, Finset (P.site i)) (i : P.Idx) (a : P.site i) :
    indB (P.cfgEquiv C) (P.equiv ⟨i, a⟩) = indB (C i) a := by
  unfold indB; exact if_congr (P.mem_cfgEquiv_iff C i a) rfl rfl

/-- Tensor product state over the blocks of `P`. -/
noncomputable def prodState (φ : ∀ i : P.Idx, Finset (P.site i) → ℂ) : CState l :=
  fun A => ∏ i : P.Idx, φ i (P.cfgEquiv.symm A i)

lemma cinner_prodState_eq (φ ψ : ∀ i : P.Idx, Finset (P.site i) → ℂ) :
    cinner (P.prodState φ) (P.prodState ψ) = ∏ i : P.Idx, cinnerB (φ i) (ψ i) := by
  unfold cinner prodState
  calc ∑ A : Config (torus l), star (∏ i : P.Idx, φ i (P.cfgEquiv.symm A i)) * ∏ i : P.Idx, ψ i (P.cfgEquiv.symm A i)
      = ∑ C : (∀ i : P.Idx, Finset (P.site i)), star (∏ i : P.Idx, φ i (C i)) * ∏ i : P.Idx, ψ i (C i) := by
          rw [← Equiv.sum_comp P.cfgEquiv]; exact Finset.sum_congr rfl fun C _ => by simp only [Equiv.symm_apply_apply]
    _ = ∑ C : (∀ i : P.Idx, Finset (P.site i)), ∏ i : P.Idx, (star (φ i (C i)) * ψ i (C i)) :=
          Finset.sum_congr rfl fun C _ => by rw [star_prod, ← Finset.prod_mul_distrib]
    _ = ∏ i : P.Idx, cinnerB (φ i) (ψ i) := (Fintype.prod_sum fun i S => star (φ i S) * ψ i S).symm

lemma actAll_prodState_eq (g : Matrix (Fin 2) (Fin 2) ℂ) (φ : ∀ i : P.Idx, Finset (P.site i) → ℂ) :
    actAll g (P.prodState φ) = P.prodState (fun i => actAllB g (φ i)) := by
  funext A; unfold actAll prodState actAllB
  calc ∑ B : Config (torus l), (∏ x : X (torus l), g (indB A x) (indB B x)) * ∏ i : P.Idx, φ i (P.cfgEquiv.symm B i)
      = ∑ C : (∀ i : P.Idx, Finset (P.site i)), (∏ x : X (torus l), g (indB A x) (indB (P.cfgEquiv C) x)) * ∏ i : P.Idx, φ i (C i) := by
          rw [← Equiv.sum_comp P.cfgEquiv]; exact Finset.sum_congr rfl fun C _ => by simp only [Equiv.symm_apply_apply]
    _ = ∑ C : (∀ i : P.Idx, Finset (P.site i)), ∏ i : P.Idx, ((∏ a : P.site i, g (indB (P.cfgEquiv.symm A i) a) (indB (C i) a)) * φ i (C i)) :=
          Finset.sum_congr rfl fun C _ => by
            rw [Finset.prod_mul_distrib]; congr 1
            rw [← Equiv.prod_comp P.equiv, Fintype.prod_sigma]
            refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun a _ => ?_
            have hC : indB (P.cfgEquiv C) (P.equiv ⟨i, a⟩) = indB (C i) a := P.ind_cfgEquiv C i a
            have hA : indB A (P.equiv ⟨i, a⟩) = indB (P.cfgEquiv.symm A i) a := by
              have h1 := P.ind_cfgEquiv (P.cfgEquiv.symm A) i a
              have h2 : P.cfgEquiv (P.cfgEquiv.symm A) = A := Equiv.apply_symm_apply _ _
              rwa [h2] at h1
            change g (indB A (P.equiv ⟨i, a⟩)) (indB (P.cfgEquiv C) (P.equiv ⟨i, a⟩)) = _
            rw [hA, hC]
    _ = ∏ i : P.Idx, ∑ S : Finset (P.site i), (∏ a : P.site i, g (indB (P.cfgEquiv.symm A i) a) (indB S a)) * φ i S :=
          (Fintype.prod_sum fun i S => (∏ a, g (indB (P.cfgEquiv.symm A i) a) (indB S a)) * φ i S).symm

lemma actSite_prodState_eq (M : Matrix (Fin 2) (Fin 2) ℂ) (i0 : P.Idx) (a0 : P.site i0)
    (φ : ∀ i : P.Idx, Finset (P.site i) → ℂ) :
    (fun A : Config (torus l) => ∑ r : Fin 2, M (indB A (P.equiv ⟨i0, a0⟩)) r *
      P.prodState φ (if r = 1 then insert (P.equiv ⟨i0, a0⟩) A else A.erase (P.equiv ⟨i0, a0⟩))) =
    P.prodState (fun i => if h : i = i0 then h ▸ actSiteB M a0 (h.symm ▸ φ i0) else φ i) := by
  funext A; unfold prodState actSiteB
  have hind : indB A (P.equiv ⟨i0, a0⟩) = indB (P.cfgEquiv.symm A i0) a0 := by
    have := P.ind_cfgEquiv (P.cfgEquiv.symm A) i0 a0
    rwa [Equiv.apply_symm_apply] at this
  have hupd : ∀ (r : Fin 2) (i : P.Idx),
      P.cfgEquiv.symm (if r = 1 then insert (P.equiv ⟨i0, a0⟩) A else A.erase (P.equiv ⟨i0, a0⟩)) i =
      if h : i = i0 then (if r = 1 then insert (h.symm ▸ a0) (P.cfgEquiv.symm A i) else (P.cfgEquiv.symm A i).erase (h.symm ▸ a0))
      else P.cfgEquiv.symm A i := fun r i => by
    ext a; simp only [cfgEquiv, Equiv.coe_fn_symm_mk, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : i = i0
    · subst h; fin_cases r <;> simp [P.equiv.injective.eq_iff]
    · fin_cases r <;> simp [h, P.equiv.injective.eq_iff]
  conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
  simp only [dite_true]
  have hrest : ∀ r : Fin 2,
      ∏ i ∈ Finset.univ.erase i0, φ i (P.cfgEquiv.symm (if r = 1 then insert (P.equiv ⟨i0, a0⟩) A else A.erase (P.equiv ⟨i0, a0⟩)) i) =
      ∏ i ∈ Finset.univ.erase i0, φ i (P.cfgEquiv.symm A i) := fun r =>
    Finset.prod_congr rfl fun i hi => by rw [hupd r i, dite_eq_right (Finset.mem_erase.mp hi).1]
  have hrhs_rest : ∏ i ∈ Finset.univ.erase i0,
        (if h : i = i0 then h ▸ actSiteB M a0 (h.symm ▸ φ i0) else φ i) (P.cfgEquiv.symm A i) =
      ∏ i ∈ Finset.univ.erase i0, φ i (P.cfgEquiv.symm A i) :=
    Finset.prod_congr rfl fun i hi => by rw [dite_eq_right (Finset.mem_erase.mp hi).1]
  have hRHS_eq : actSiteB M a0 (φ i0) (P.cfgEquiv.symm A i0) =
      ∑ r : Fin 2, M (indB (P.cfgEquiv.symm A i0) a0) r *
        φ i0 (if r = 1 then insert a0 (P.cfgEquiv.symm A i0) else (P.cfgEquiv.symm A i0).erase a0) := rfl
  refine Eq.trans ?_ (congrArg₂ (· * ·) hRHS_eq.symm hrhs_rest.symm)
  have hind' : ∀ r : Fin 2, M (indB A (P.equiv ⟨i0, a0⟩)) r = M (indB (P.cfgEquiv.symm A i0) a0) r :=
    fun r => congrArg (fun k => M k r) hind
  have hpull : ∀ r : Fin 2,
      M (indB A (P.equiv ⟨i0, a0⟩)) r *
        ∏ i : P.Idx, φ i (P.cfgEquiv.symm (if r = 1 then insert (P.equiv ⟨i0, a0⟩) A else A.erase (P.equiv ⟨i0, a0⟩)) i) =
      (M (indB (P.cfgEquiv.symm A i0) a0) r *
        φ i0 (if r = 1 then insert a0 (P.cfgEquiv.symm A i0) else (P.cfgEquiv.symm A i0).erase a0)) *
      ∏ i ∈ Finset.univ.erase i0, φ i (P.cfgEquiv.symm A i) := fun r => by
    rw [hind' r, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0), hupd r i0, dite_eq_left rfl, hrest r]
    ring
  simp_rw [hpull, ← Finset.sum_mul]

lemma swapState_same_prodState (i0 : P.Idx) (a1 a2 : P.site i0)
    (φ : ∀ i : P.Idx, Finset (P.site i) → ℂ) :
    swapState (P.equiv ⟨i0, a1⟩) (P.equiv ⟨i0, a2⟩) (P.prodState φ) =
    P.prodState (fun i => if h : i = i0 then h ▸ swapStateB a1 a2 (h.symm ▸ φ i0) else φ i) := by
  funext A; unfold swapState prodState swapStateB
  have hmem_im : ∀ (u : Conjectures.EdgePublic.FerroSingleDeficitEntropy.X (torus l)),
      u ∈ A.image (Equiv.swap (P.equiv ⟨i0, a1⟩) (P.equiv ⟨i0, a2⟩)) ↔
      Equiv.swap (P.equiv ⟨i0, a1⟩) (P.equiv ⟨i0, a2⟩) u ∈ A := fun u => by
    constructor
    · intro h
      have ⟨w, hw, he⟩ := Finset.mem_image.mp h
      have hsw := congrArg (Equiv.swap (P.equiv ⟨i0, a1⟩) (P.equiv ⟨i0, a2⟩)) he
      rw [Equiv.swap_apply_self] at hsw; exact hsw ▸ hw
    · intro h; exact Finset.mem_image.mpr ⟨_, h, Equiv.swap_apply_self _ _ _⟩
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i = i0
  · subst h; simp only [dite_true]; congr 1; ext a
    simp only [cfgEquiv, Equiv.coe_fn_symm_mk, Finset.mem_filter, Finset.mem_univ, true_and]
    change P.equiv ⟨i, a⟩ ∈ A.image (Equiv.swap (P.equiv ⟨i, a1⟩) (P.equiv ⟨i, a2⟩)) ↔ _
    rw [hmem_im, Finset.mem_image]
    have hsw_eq : Equiv.swap (P.equiv ⟨i, a1⟩) (P.equiv ⟨i, a2⟩) (P.equiv ⟨i, a⟩) =
        P.equiv ⟨i, Equiv.swap a1 a2 a⟩ := by
      by_cases ha1 : a = a1
      · subst ha1; simp [Equiv.swap_apply_left]
      · by_cases ha2 : a = a2
        · subst ha2; simp [Equiv.swap_apply_right]
        · have hn1 : P.equiv ⟨i, a⟩ ≠ P.equiv ⟨i, a1⟩ := fun e => ha1 (eq_of_heq (Sigma.mk.inj (P.equiv.injective e)).2)
          have hn2 : P.equiv ⟨i, a⟩ ≠ P.equiv ⟨i, a2⟩ := fun e => ha2 (eq_of_heq (Sigma.mk.inj (P.equiv.injective e)).2)
          rw [Equiv.swap_apply_of_ne_of_ne hn1 hn2, Equiv.swap_apply_of_ne_of_ne ha1 ha2]
    rw [hsw_eq]
    refine ⟨fun hw => ⟨Equiv.swap a1 a2 a, ?_, Equiv.swap_apply_self a1 a2 a⟩,
      fun ⟨b, hb, he⟩ => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hw
    · have hba : b = Equiv.swap a1 a2 a := by
        have := congrArg (Equiv.swap a1 a2) he; rwa [Equiv.swap_apply_self] at this
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      change P.equiv ⟨i, Equiv.swap a1 a2 a⟩ ∈ A
      rwa [← hba]
  · simp only [dite_eq_right h]; congr 1; ext a
    simp only [cfgEquiv, Equiv.coe_fn_symm_mk, Finset.mem_filter, Finset.mem_univ, true_and]
    change P.equiv ⟨i, a⟩ ∈ A.image (Equiv.swap (P.equiv ⟨i0, a1⟩) (P.equiv ⟨i0, a2⟩)) ↔ P.equiv ⟨i, a⟩ ∈ A
    rw [hmem_im]
    have hn1 : P.equiv ⟨i, a⟩ ≠ P.equiv ⟨i0, a1⟩ := fun e => h (Sigma.mk.inj (P.equiv.injective e)).1
    have hn2 : P.equiv ⟨i, a⟩ ≠ P.equiv ⟨i0, a2⟩ := fun e => h (Sigma.mk.inj (P.equiv.injective e)).1
    rw [Equiv.swap_apply_of_ne_of_ne hn1 hn2]

lemma prodState_bessel {J : P.Idx → Type} [∀ i, Fintype (J i)]
    (φ : ∀ i : P.Idx, J i → Finset (P.site i) → ℂ)
    (hb : ∀ i (v : Finset (P.site i) → ℂ), ∑ j : J i, ‖cinnerB v (φ i j)‖ ^ 2 ≤ (cinnerB v v).re)
    (w : CState l) :
    ∑ α : (∀ i : P.Idx, J i), ‖cdot w (P.prodState (fun i => φ i (α i)))‖ ^ 2 ≤ cnormSq w := by
  have hind : ∀ (T : Finset P.Idx)
      (u : (∀ i : P.Idx, Finset (P.site i)) → ℂ),
      ∑ α : (∀ i : T, J i.1), ‖∑ C : (∀ i : T, Finset (P.site i.1)),
        star (u (fun i => if h : i ∈ T then C ⟨i, h⟩ else ∅)) * ∏ i : T, φ i.1 (α i) (C i)‖ ^ 2 ≤
      ∑ C : (∀ i : T, Finset (P.site i.1)), ‖u (fun i => if h : i ∈ T then C ⟨i, h⟩ else ∅)‖ ^ 2 := by
    intro T; induction T using Finset.induction_on with
    | empty =>
      intro u
      have hu : ∀ (α : ∀ i : (∅ : Finset P.Idx), J i.1),
          (∑ C : (∀ i : (∅ : Finset P.Idx), Finset (P.site i.1)),
            star (u (fun i => if h : i ∈ (∅ : Finset P.Idx) then C ⟨i, h⟩ else ∅)) * ∏ i : (∅ : Finset P.Idx), φ i.1 (α i) (C i)) =
          star (u (fun _ => ∅)) := fun α => by
        rw [Fintype.sum_unique]; simp
      have hsub1 : ∀ (T : Type) [Fintype T] [Unique T] (g : T → ℝ), ∑ x : T, g x = g default :=
        fun _ _ _ g => Fintype.sum_unique g
      rw [hsub1, hsub1]; simp [hu]
    | @insert i0 T' hi0 ih =>
      intro u
      let eα : (J i0 × (∀ i : T', J i.1)) ≃ (∀ i : (insert i0 T' : Finset P.Idx), J i.1) :=
        { toFun := fun ⟨a, r⟩ ⟨i, hi⟩ => if h : i = i0 then h.symm ▸ a else r ⟨i, (Finset.mem_insert.mp hi).resolve_left h⟩
          invFun := fun α => (α ⟨i0, Finset.mem_insert_self _ _⟩, fun ⟨i, hi⟩ => α ⟨i, Finset.mem_insert_of_mem hi⟩)
          left_inv := fun ⟨a, r⟩ => Prod.ext (dite_eq_left rfl) (funext fun ⟨i, hi⟩ =>
            dite_eq_right (show i ≠ i0 from fun e => hi0 (e ▸ hi)))
          right_inv := fun α => funext fun ⟨i, hi⟩ => by
            by_cases h : i = i0
            · subst h; simp only [dite_true]
            · simp only [dite_eq_right h] }
      let eC : (Finset (P.site i0) × (∀ i : T', Finset (P.site i.1))) ≃ (∀ i : (insert i0 T' : Finset P.Idx), Finset (P.site i.1)) :=
        { toFun := fun ⟨s, r⟩ ⟨i, hi⟩ => if h : i = i0 then h.symm ▸ s else r ⟨i, (Finset.mem_insert.mp hi).resolve_left h⟩
          invFun := fun C => (C ⟨i0, Finset.mem_insert_self _ _⟩, fun ⟨i, hi⟩ => C ⟨i, Finset.mem_insert_of_mem hi⟩)
          left_inv := fun ⟨s, r⟩ => Prod.ext (dite_eq_left rfl) (funext fun ⟨i, hi⟩ =>
            dite_eq_right (show i ≠ i0 from fun e => hi0 (e ▸ hi)))
          right_inv := fun C => funext fun ⟨i, hi⟩ => by
            by_cases h : i = i0
            · subst h; simp only [dite_true]
            · simp only [dite_eq_right h] }
      rw [← Equiv.sum_comp eα, Fintype.sum_prod_type]
      let g : (∀ i : T', J i.1) → Finset (P.site i0) → ℂ := fun α' s =>
        ∑ C' : (∀ i : T', Finset (P.site i.1)),
          u (fun i => if h : i ∈ insert i0 T' then eC (s, C') ⟨i, h⟩ else ∅) *
          star (∏ i : T', φ i.1 (α' i) (C' i))
      have hstep : ∀ (a : J i0) (α' : ∀ i : T', J i.1),
          ∑ C : (∀ i : (insert i0 T' : Finset P.Idx), Finset (P.site i.1)),
            star (u (fun i => if h : i ∈ insert i0 T' then C ⟨i, h⟩ else ∅)) * ∏ i : (insert i0 T' : Finset P.Idx), φ i.1 (eα (a, α') i) (C i) =
          cinnerB (g α') (φ i0 a) := fun a α' => by
        rw [← Equiv.sum_comp eC, Fintype.sum_prod_type]; unfold cinnerB
        refine Finset.sum_congr rfl fun s _ => ?_
        dsimp [g]; rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun C' _ => ?_
        have hpr : (∏ i ∈ (Finset.univ : Finset (insert i0 T' : Finset P.Idx)), φ i.1 (eα (a, α') i) (eC (s, C') i)) =
            φ i0 a s * ∏ i : T', φ i.1 (α' i) (C' i) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨i0, Finset.mem_insert_self _ _⟩)]
          congr 1
          · simp [eα, eC]
          · exact Finset.prod_bij (fun x hx => ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left (fun e => (Finset.mem_erase.mp hx).1 (Subtype.ext e))⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ e => Subtype.ext (congrArg (Subtype.val : ↥T' → P.Idx) e))
              (fun y _ => ⟨⟨y.1, Finset.mem_insert_of_mem y.2⟩,
                Finset.mem_erase.mpr ⟨fun e => by
                  have he' : y.1 = i0 := congrArg Subtype.val e
                  exact hi0 (he' ▸ y.2), Finset.mem_univ _⟩, rfl⟩)
              (fun x hx => by
                have hne : x.1 ≠ i0 := fun e => (Finset.mem_erase.mp hx).1 (Subtype.ext e)
                simp [eα, eC, hne])
        change _ * (∏ i ∈ (Finset.univ : Finset (insert i0 T' : Finset P.Idx)), φ i.1 (eα (a, α') i) (eC (s, C') i)) = _
        rw [hpr]; simp only [map_mul, Complex.conj_conj]
        have hpa : (∏ i : T', φ i.1 (α' i) (C' i)) = ∏ i ∈ T'.attach, φ i.1 (α' i) (C' i) :=
          Finset.prod_congr (by ext x; simp) fun _ _ => rfl
        rw [hpa]; ring
      simp_rw [hstep]; rw [Finset.sum_comm]
      calc ∑ α' : (∀ i : T', J i.1), ∑ a : J i0, ‖cinnerB (g α') (φ i0 a)‖ ^ 2
          ≤ ∑ α' : (∀ i : T', J i.1), (cinnerB (g α') (g α')).re :=
              Finset.sum_le_sum fun α' _ => hb i0 (g α')
        _ = ∑ s : Finset (P.site i0), ∑ α' : (∀ i : T', J i.1), ‖g α' s‖ ^ 2 := by
              have hre : ∀ α', (cinnerB (g α') (g α')).re = ∑ s, ‖g α' s‖ ^ 2 := fun α' => by
                unfold cinnerB; rw [Complex.re_sum]; exact Finset.sum_congr rfl fun s _ => by
                  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
              simp_rw [hre]; exact Finset.sum_comm
        _ ≤ ∑ s : Finset (P.site i0), ∑ C' : (∀ i : T', Finset (P.site i.1)),
              ‖u (fun i => if h : i ∈ insert i0 T' then eC (s, C') ⟨i, h⟩ else ∅)‖ ^ 2 :=
              Finset.sum_le_sum fun s _ => by
                let us : (∀ i : P.Idx, Finset (P.site i)) → ℂ := fun C =>
                  u (fun i => if h0 : i = i0 then h0.symm ▸ s else C i)
                have hih := ih us
                refine le_trans (le_of_eq (Finset.sum_congr rfl fun α' _ => ?_))
                  (hih.trans_eq (Finset.sum_congr rfl fun C' _ => ?_))
                · have hstar : ‖g α' s‖ = ‖star (g α' s)‖ := (norm_star _).symm
                  rw [hstar]; congr 2; dsimp [g, us]
                  simp only [map_sum, map_mul, Complex.conj_conj]
                  refine Finset.sum_congr rfl fun C' _ => ?_
                  congr 1; congr 1
                  exact congrArg u (funext fun i => by
                    by_cases h0 : i = i0
                    · subst h0; simp [eC]
                    · by_cases hT : i ∈ T'
                      · simp [eC, h0, hT, Finset.mem_insert_of_mem hT]
                      · simp [h0, hT])
                · refine congrArg (fun z : ℂ => ‖z‖ ^ 2) (congrArg u (funext fun i => ?_))
                  by_cases h0 : i = i0
                  · subst h0; simp [eC]
                  · by_cases hT : i ∈ T'
                    · simp [eC, h0, hT, Finset.mem_insert_of_mem hT]
                    · simp [h0, hT]
        _ = ∑ C : (∀ i : (insert i0 T' : Finset P.Idx), Finset (P.site i.1)),
              ‖u (fun i => if h : i ∈ insert i0 T' then C ⟨i, h⟩ else ∅)‖ ^ 2 :=
              (Fintype.sum_prod_type (fun p : Finset (P.site i0) × (∀ i : T', Finset (P.site i.1)) =>
                ‖u (fun i => if h : i ∈ insert i0 T' then eC p ⟨i, h⟩ else ∅)‖ ^ 2)).symm.trans
                (Equiv.sum_comp eC (fun C => ‖u (fun i => if h : i ∈ insert i0 T' then C ⟨i, h⟩ else ∅)‖ ^ 2))
  let eAll : (∀ i : (Finset.univ : Finset P.Idx), Finset (P.site i.1)) ≃ (∀ i : P.Idx, Finset (P.site i)) :=
    { toFun := fun C i => C ⟨i, Finset.mem_univ i⟩
      invFun := fun C ⟨i, _⟩ => C i
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eJ : (∀ i : (Finset.univ : Finset P.Idx), J i.1) ≃ (∀ i : P.Idx, J i) :=
    { toFun := fun α i => α ⟨i, Finset.mem_univ i⟩
      invFun := fun α ⟨i, _⟩ => α i
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := hind Finset.univ (fun C => w (P.cfgEquiv C))
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · rw [← Equiv.sum_comp eJ]; refine Finset.sum_congr rfl fun α _ => ?_
    congr 2; unfold cdot prodState; rw [← Equiv.sum_comp P.cfgEquiv, ← Equiv.sum_comp eAll]
    refine Finset.sum_congr rfl fun C _ => ?_
    simp [eAll, eJ, Equiv.symm_apply_apply]
  · unfold cnormSq; rw [← Equiv.sum_comp P.cfgEquiv, ← Equiv.sum_comp eAll]
    exact Finset.sum_congr rfl fun C _ => by simp [eAll]

/-- Intra-block swap energy on block `i` for edge `e` (zero if `e` is not internal to `i`). -/
noncomputable def edgeIntEnergy (φ : ∀ i : P.Idx, Finset (P.site i) → ℝ) (i : P.Idx) (e : Ed l) : ℝ :=
  match P.equiv.symm e.1, P.equiv.symm (tp e) with
  | ⟨i1, a1⟩, ⟨i2, a2⟩ =>
    if h1 : i1 = i then if h2 : i2 = i then
      ∑ S : Finset (P.site i), (φ i (S.image (Equiv.swap (h1 ▸ a1) (h2 ▸ a2))) - φ i S) ^ 2
    else 0 else 0

lemma edgeIntEnergy_eq (φ : ∀ i : P.Idx, Finset (P.site i) → ℝ) (i : P.Idx) (e : Ed l)
    (a1 a2 : P.site i) (he1 : P.equiv.symm e.1 = ⟨i, a1⟩) (he2 : P.equiv.symm (tp e) = ⟨i, a2⟩) :
    P.edgeIntEnergy φ i e = ∑ S : Finset (P.site i), (φ i (S.image (Equiv.swap a1 a2)) - φ i S) ^ 2 := by
  unfold edgeIntEnergy; rw [he1, he2]; simp

lemma edgeIntEnergy_ne (φ : ∀ i : P.Idx, Finset (P.site i) → ℝ) (i : P.Idx) (e : Ed l)
    (h : ¬((P.equiv.symm e.1).1 = i ∧ (P.equiv.symm (tp e)).1 = i)) :
    P.edgeIntEnergy φ i e = 0 := by
  unfold edgeIntEnergy
  cases h1 : P.equiv.symm e.1 with | mk i1 a1 =>
  cases h2 : P.equiv.symm (tp e) with | mk i2 a2 =>
  by_cases hi1 : i1 = i
  · have hi2 : i2 ≠ i := fun hi2 => h ⟨by simp [h1, hi1], by simp [h2, hi2]⟩
    simp [hi1, hi2]
  · simp [hi1]

lemma hopfInt_lin_finset {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (F : ι → ℝ → ℝ → ℝ → ℂ)
    (hcont : ∀ i ∈ s, Continuous (fun q : ℝ × ℝ × ℝ => F i q.1 q.2.1 q.2.2)) :
    hopfInt (fun α β γ => ∑ i ∈ s, c i * F i α β γ) = ∑ i ∈ s, c i * hopfInt (F i) :=
  hopfInt_lin_sum s c F hcont

lemma continuous_su2_entry (i j : Fin 2) :
    Continuous (fun q : ℝ × ℝ × ℝ => su2 q.1 q.2.1 q.2.2 i j) := by
  have hcβ : Continuous (fun q : ℝ × ℝ × ℝ => (q.2.1 : ℂ)) := Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)
  have hcγ : Continuous (fun q : ℝ × ℝ × ℝ => (q.2.2 : ℂ)) := Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)
  have hcos : Continuous (fun q : ℝ × ℝ × ℝ => (Real.cos q.1 : ℂ)) := Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_fst)
  have hsin : Continuous (fun q : ℝ × ℝ × ℝ => (Real.sin q.1 : ℂ)) := Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_fst)
  fin_cases i <;> fin_cases j <;> simp only [su2, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact hcos.mul (Complex.continuous_exp.comp (continuous_const.mul hcβ))
  · exact hsin.neg.mul (Complex.continuous_exp.comp (continuous_const.mul hcγ))
  · exact hsin.mul (Complex.continuous_exp.comp (continuous_const.mul hcγ))
  · exact hcos.mul (Complex.continuous_exp.comp (continuous_const.mul hcβ))

lemma continuous_polyF (x : ℝ) (ω : ℂ) :
    Continuous (fun q : ℝ × ℝ × ℝ => polyF x ω q.1 q.2.1 q.2.2) := by
  unfold polyF
  refine cont_sum _ fun i _ => cont_sum _ fun j _ => ?_
  exact (continuous_const.mul (continuous_su2_entry i j)).mul continuous_const

lemma continuous_su2_00_star :
    Continuous (fun q : ℝ × ℝ × ℝ => star (su2 q.1 q.2.1 q.2.2 0 0)) := by
  simp only [su2, Matrix.of_apply, Matrix.cons_val_zero]
  exact continuous_star.comp ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_fst)).mul
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd.fst))))

lemma continuous_prod_pow_polyF (x : ℝ) (ω : Fin z → ℂ) (k : ℕ) (e : Fin z → ℕ) :
    Continuous (fun q : ℝ × ℝ × ℝ =>
      (star (su2 q.1 q.2.1 q.2.2 0 0)) ^ k * ∏ s : Fin z, (polyF x (ω s) q.1 q.2.1 q.2.2) ^ e s) :=
  (continuous_su2_00_star.pow k).mul (cont_prod _ fun s _ => (continuous_polyF x (ω s)).pow (e s))

end BlockPart

end LowerB1c

end FerroHelix
