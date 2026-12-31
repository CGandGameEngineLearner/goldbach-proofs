import Conjectures.EdgePublic.FerroOrderedDistinctCycleMoments.ColorUnif

/-
SO(3) rotation invariance of torState via explicit 2x2 unitaries,
convergence of the random ±1 cycle-coloring magnetization W to Unif[-2m, 2m],
and positive-mass / infinite-cycle lower bounds.
Adapted from EDGE-Public (quantum-ferromagnets-cycles-diffusion V01, commit
966754083afb10833d85582cd4d2590ecd8db476).
-/

noncomputable section
namespace FerroODCM

open Equiv Equiv.Perm Finset Function Matrix Filter Topology MeasureTheory intervalIntegral
open scoped Classical BigOperators Matrix

section RotationAndColor

def rotU (z θ : ℝ) : Matrix Bool Bool ℂ :=
  let u0 : ℂ := ((Real.sqrt ((1 + z) / 2) : ℝ) : ℂ)
  let u1 : ℂ := ((Real.sqrt ((1 - z) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  fun w v => match w, v with
    | true, true => u0
    | true, false => -(star u1)
    | false, true => u1
    | false, false => u0

lemma rotU_unitary {z θ : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    (rotU z θ)ᴴ * rotU z θ = 1 ∧ rotU z θ * (rotU z θ)ᴴ = 1 := by
  have h1 : Real.sqrt ((1 + z) / 2) ^ 2 = (1 + z) / 2 := Real.sq_sqrt (by linarith [hz.1])
  have h2 : Real.sqrt ((1 - z) / 2) ^ 2 = (1 - z) / 2 := Real.sq_sqrt (by linarith [hz.2])
  have he : Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have he' : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) = 1 := by
    rw [mul_comm, he]
  have hhc : star (Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (-Complex.I * (θ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp
  have hhc' : star (Complex.exp (-(Complex.I * (θ : ℂ)))) = Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp
  have hhc_r : (starRingEnd ℂ) (Complex.exp (-(Complex.I * (θ : ℂ)))) = Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [← Complex.exp_conj]; congr 1; simp
  have h0c : star ((Real.sqrt ((1 + z) / 2) : ℝ) : ℂ) = ((Real.sqrt ((1 + z) / 2) : ℝ) : ℂ) := by simp
  have h1s : star ((Real.sqrt ((1 - z) / 2) : ℝ) : ℂ) = ((Real.sqrt ((1 - z) / 2) : ℝ) : ℂ) := by simp
  have h1c : ((Real.sqrt ((1 + z) / 2) : ℝ) : ℂ) ^ 2 = (((1 + z) / 2 : ℝ) : ℂ) := by exact_mod_cast h1
  have h2c : ((Real.sqrt ((1 - z) / 2) : ℝ) : ℂ) ^ 2 = (((1 - z) / 2 : ℝ) : ℂ) := by exact_mod_cast h2
  have hsum : (((1 + z) / 2 : ℝ) : ℂ) + (((1 - z) / 2 : ℝ) : ℂ) = 1 := by push_cast; ring
  have hre1 : (1 / 2 + z * (1 / 2) : ℝ) = (1 + z) / 2 := by ring
  have hre2 : (1 / 2 + z * (-1 / 2) : ℝ) = (1 - z) / 2 := by ring
  have hneg : -(Complex.I * (θ : ℂ)) = -Complex.I * (θ : ℂ) := by ring
  have hexp_s : ∀ (a : ℂ), star (Complex.exp a) = Complex.exp (star a) := fun a => by
    rw [Complex.star_def, ← Complex.exp_conj]
  constructor
  · ext w v
    rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply]
    cases w <;> cases v <;>
      simp only [ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true,
        rotU, star_neg, star_star, star_mul', hexp_s, h0c, h1s, hhc, hhc', hhc_r,
        Complex.star_def, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_neg,
        hre1, hre2, hneg]
    · calc _ = ((Real.sqrt ((1 + z) / 2) : ℝ) : ℂ) ^ 2 +
              ((Real.sqrt ((1 - z) / 2) : ℝ) : ℂ) ^ 2 *
                (Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) := by ring
        _ = 1 := by rw [h1c, h2c, he, mul_one, hsum]
    · ring
    · ring
    · calc _ = ((Real.sqrt ((1 + z) / 2) : ℝ) : ℂ) ^ 2 +
              ((Real.sqrt ((1 - z) / 2) : ℝ) : ℂ) ^ 2 *
                (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ))) := by ring
        _ = 1 := by rw [h1c, h2c, he', mul_one, hsum]
  · ext w v
    rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply]
    cases w <;> cases v <;>
      simp only [ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true,
        rotU, star_neg, star_star, star_mul', hexp_s, h0c, h1s, hhc, hhc', hhc_r,
        Complex.star_def, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_neg,
        hre1, hre2, hneg]
    · calc _ = ((Real.sqrt ((1 + z) / 2) : ℝ) : ℂ) ^ 2 +
              ((Real.sqrt ((1 - z) / 2) : ℝ) : ℂ) ^ 2 *
                (Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) := by ring
        _ = 1 := by rw [h1c, h2c, he, mul_one, hsum]
    · ring
    · ring
    · calc _ = ((Real.sqrt ((1 + z) / 2) : ℝ) : ℂ) ^ 2 +
              ((Real.sqrt ((1 - z) / 2) : ℝ) : ℂ) ^ 2 *
                (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ))) := by ring
        _ = 1 := by rw [h1c, h2c, he', mul_one, hsum]

lemma rotU_conj_pauli2 {z θ : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    rotU z θ * pauli 2 * (rotU z θ)ᴴ = ∑ a : Fin 3, (nVec z θ a : ℂ) • pauli a := by
  have h1 : Real.sqrt ((1 + z) / 2) ^ 2 = (1 + z) / 2 := Real.sq_sqrt (by linarith [hz.1])
  have h2 : Real.sqrt ((1 - z) / 2) ^ 2 = (1 - z) / 2 := Real.sq_sqrt (by linarith [hz.2])
  have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hprod : Real.sqrt ((1 + z) / 2) * Real.sqrt ((1 - z) / 2) = Real.sqrt (1 - z ^ 2) / 2 := by
    rw [← Real.sqrt_mul (by linarith [hz.1]),
      show ((1 + z) / 2) * ((1 - z) / 2) = (1 - z ^ 2) / 4 by ring,
      Real.sqrt_div (by nlinarith [hz.1, hz.2]), h4]
  have h0c : star ((Real.sqrt ((1 + z) / 2) : ℝ) : ℂ) = ((Real.sqrt ((1 + z) / 2) : ℝ) : ℂ) := by simp
  have h1s : star ((Real.sqrt ((1 - z) / 2) : ℝ) : ℂ) = ((Real.sqrt ((1 - z) / 2) : ℝ) : ℂ) := by simp
  have h1c : ((Real.sqrt ((1 + z) / 2) : ℝ) : ℂ) ^ 2 = (((1 + z) / 2 : ℝ) : ℂ) := by exact_mod_cast h1
  have h2c : ((Real.sqrt ((1 - z) / 2) : ℝ) : ℂ) ^ 2 = (((1 - z) / 2 : ℝ) : ℂ) := by exact_mod_cast h2
  have hpc : ((Real.sqrt ((1 + z) / 2) : ℝ) : ℂ) * ((Real.sqrt ((1 - z) / 2) : ℝ) : ℂ) =
      ((Real.sqrt (1 - z ^ 2) / 2 : ℝ) : ℂ) := by exact_mod_cast hprod
  have hhc : star (Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (-Complex.I * (θ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp
  have hhc' : star (Complex.exp (-(Complex.I * (θ : ℂ)))) = Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp
  have he : Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have he' : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) = 1 := by
    rw [mul_comm, he]
  have hexp_p : Complex.exp (Complex.I * (θ : ℂ)) = Real.cos θ + Real.sin θ * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp_m : Complex.exp (-Complex.I * (θ : ℂ)) = Real.cos θ - Real.sin θ * Complex.I := by
    rw [show -Complex.I * (θ : ℂ) = (-(θ : ℂ)) * Complex.I by ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hre1 : (1 / 2 + z * (1 / 2) : ℝ) = (1 + z) / 2 := by ring
  have hre2 : (1 / 2 + z * (-1 / 2) : ℝ) = (1 - z) / 2 := by ring
  have hneg : -(Complex.I * (θ : ℂ)) = -Complex.I * (θ : ℂ) := by ring
  have hexp_s : ∀ (a : ℂ), star (Complex.exp a) = Complex.exp (star a) := fun a => by
    rw [Complex.star_def, ← Complex.exp_conj]
  ext w v
  rw [Matrix.mul_apply, Fintype.sum_bool]
  simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.conjTranspose_apply,
    Matrix.sum_apply, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul]
  cases w <;> cases v <;>
    simp only [rotU, pauli, nVec,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true,
      star_neg, star_mul', hexp_s, h0c, h1s, hhc, hhc',
      Complex.star_def, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_neg,
      mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, hre1, hre2, hneg]
  · calc _ = ((Real.sqrt ((1 - z) / 2) : ℝ) : ℂ) ^ 2 *
              (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ))) -
            ((Real.sqrt ((1 + z) / 2) : ℝ) : ℂ) ^ 2 := by ring
      _ = -(z : ℂ) := by rw [h1c, h2c, he']; push_cast; ring
      _ = _ := by
          change -(z : ℂ) = (z : ℂ) * (-1)
          ring
  · calc _ = 2 * (((Real.sqrt ((1 + z) / 2) : ℝ) : ℂ) * ((Real.sqrt ((1 - z) / 2) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (θ : ℂ)) := by ring
      _ = _ := by rw [hpc, hexp_p]; push_cast; ring
  · calc _ = 2 * (((Real.sqrt ((1 + z) / 2) : ℝ) : ℂ) * ((Real.sqrt ((1 - z) / 2) : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (θ : ℂ)) := by ring
      _ = _ := by rw [hpc, hexp_m]; push_cast; ring
  · calc _ = ((Real.sqrt ((1 + z) / 2) : ℝ) : ℂ) ^ 2 -
            ((Real.sqrt ((1 - z) / 2) : ℝ) : ℂ) ^ 2 *
              (Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) := by ring
      _ = (z : ℂ) := by rw [h1c, h2c, he]; push_cast; ring

def rotAll (X : Type*) [Fintype X] (z θ : ℝ) : Matrix (X → Bool) (X → Bool) ℂ :=
  fun w v => ∏ x : X, rotU z θ (w x) (v x)

lemma rotAll_unitary {X : Type*} [Fintype X] {z θ : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    (rotAll X z θ)ᴴ * rotAll X z θ = 1 ∧ rotAll X z θ * (rotAll X z θ)ᴴ = 1 := by
  obtain ⟨hu1, hu2⟩ := rotU_unitary (θ := θ) hz
  constructor
  · ext w v; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rotAll, Matrix.one_apply]
    have : ∀ u : X → Bool, star (∏ x : X, rotU z θ (u x) (w x)) * (∏ x : X, rotU z θ (u x) (v x)) =
        ∏ x : X, (star (rotU z θ (u x) (w x)) * rotU z θ (u x) (v x)) := fun u => by
      rw [star_prod, Finset.prod_mul_distrib]
    simp_rw [this]
    rw [← Fintype.prod_sum (fun (x : X) (b : Bool) => star (rotU z θ b (w x)) * rotU z θ b (v x))]
    have hpt : ∀ x : X, (∑ b : Bool, star (rotU z θ b (w x)) * rotU z θ b (v x)) =
        if w x = v x then 1 else 0 := fun x => by
      have := congrFun (congrFun hu1 (w x)) (v x)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
    simp_rw [hpt]
    by_cases h : w = v
    · subst h; simp
    · rw [ite_eq_right h]; obtain ⟨x, hx⟩ : ∃ x, w x ≠ v x := by
        by_contra hn; push Not at hn; exact h (funext hn)
      exact Finset.prod_eq_zero (mem_univ x) (by simp [hx])
  · ext w v; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rotAll, Matrix.one_apply]
    have : ∀ u : X → Bool, (∏ x : X, rotU z θ (w x) (u x)) * star (∏ x : X, rotU z θ (v x) (u x)) =
        ∏ x : X, (rotU z θ (w x) (u x) * star (rotU z θ (v x) (u x))) := fun u => by
      rw [star_prod, Finset.prod_mul_distrib]
    simp_rw [this]
    rw [← Fintype.prod_sum (fun (x : X) (b : Bool) => rotU z θ (w x) b * star (rotU z θ (v x) b))]
    have hpt : ∀ x : X, (∑ b : Bool, rotU z θ (w x) b * star (rotU z θ (v x) b)) =
        if w x = v x then 1 else 0 := fun x => by
      have := congrFun (congrFun hu2 (w x)) (v x)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
    simp_rw [hpt]
    by_cases h : w = v
    · subst h; simp
    · rw [ite_eq_right h]; obtain ⟨x, hx⟩ : ∃ x, w x ≠ v x := by
        by_contra hn; push Not at hn; exact h (funext hn)
      exact Finset.prod_eq_zero (mem_univ x) (by simp [hx])

lemma rotAll_comm_permMat {X : Type*} [Fintype X] [DecidableEq X] (z θ : ℝ) (σ : Perm X) :
    rotAll X z θ * (permMat σ).map Complex.ofReal = (permMat σ).map Complex.ofReal * rotAll X z θ := by
  ext w v; simp only [Matrix.mul_apply, Matrix.map_apply, permMat, rotAll]
  rw [Finset.sum_eq_single (v ∘ σ.symm)
    (fun u _ hne => by
      have : u ∘ σ ≠ v := fun h => hne (by rw [← h]; funext x; simp)
      simp [this])
    (fun hn => (hn (mem_univ _)).elim)]
  rw [Finset.sum_eq_single (w ∘ σ)
    (fun u _ hne => by simp [hne.symm])
    (fun hn => (hn (mem_univ _)).elim)]
  have h1 : (v ∘ σ.symm) ∘ σ = v := funext fun x => by simp
  simp only [h1, ite_true, Complex.ofReal_one, one_mul, mul_one]
  exact Fintype.prod_equiv σ.symm (fun x => rotU z θ (w x) (v (σ.symm x)))
    (fun x => rotU z θ (w (σ x)) (v x)) fun x => by
      change rotU z θ (w x) (v (σ.symm x)) = rotU z θ (w (σ (σ.symm x))) (v (σ.symm x))
      rw [Equiv.apply_symm_apply]

lemma rotAll_conj_pauliSite2 {X : Type*} [Fintype X] [DecidableEq X] {z θ : ℝ}
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) (x : X) :
    rotAll X z θ * pauliSite x 2 * (rotAll X z θ)ᴴ =
    ∑ a : Fin 3, (nVec z θ a : ℂ) • pauliSite x a := by
  obtain ⟨hu1, hu2⟩ := rotU_unitary (θ := θ) hz
  ext w v
  have hL : (rotAll X z θ * pauliSite x 2 * (rotAll X z θ)ᴴ) w v =
      (if ∀ y, y ≠ x → w y = v y then (rotU z θ * pauli 2 * (rotU z θ)ᴴ) (w x) (v x) else 0) := by
    let e : (X → Bool) ≃ Bool × ({y : X // y ≠ x} → Bool) := {
      toFun := fun u => (u x, fun y => u y.1)
      invFun := fun ⟨b, r⟩ y => if h : y = x then b else r ⟨y, h⟩
      left_inv := fun u => funext fun y => by by_cases h : y = x <;> simp [h]
      right_inv := fun ⟨b, r⟩ => Prod.ext (by simp) (funext fun ⟨y, h⟩ => by simp [h])
    }
    have hsplit : ∀ a b : X → Bool, rotAll X z θ a b =
        rotU z θ (a x) (b x) * ∏ y : {y : X // y ≠ x}, rotU z θ (a y.1) (b y.1) := fun a b => by
      unfold rotAll
      rw [← Finset.mul_prod_erase univ _ (mem_univ x)]
      congr 1; symm
      exact Finset.prod_bij (fun y _ => y.1) (fun y _ => mem_erase.mpr ⟨y.2, mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun y hy => ⟨⟨y, (mem_erase.mp hy).1⟩, mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pauliSite]
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    conv_lhs =>
      arg 2; ext b2; arg 2; ext r2; rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    have hmid : ∑ b2 : Bool, ∑ r2 : {y : X // y ≠ x} → Bool, ∑ b1 : Bool, ∑ r1 : {y : X // y ≠ x} → Bool,
        rotAll X z θ w (e.symm (b1, r1)) *
        (if ∀ y, y ≠ x → e.symm (b1, r1) y = e.symm (b2, r2) y then pauli 2 b1 b2 else 0) *
        star (rotAll X z θ v (e.symm (b2, r2))) =
        (∑ b2 : Bool, ∑ b1 : Bool, rotU z θ (w x) b1 * pauli 2 b1 b2 * star (rotU z θ (v x) b2)) *
        (∑ r : {y : X // y ≠ x} → Bool,
          (∏ y : {y : X // y ≠ x}, rotU z θ (w y.1) (r y)) *
          star (∏ y : {y : X // y ≠ x}, rotU z θ (v y.1) (r y))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b2 _ => ?_
      rw [Finset.sum_comm]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b1 _ => ?_
      rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r2 _ => ?_
      rw [Finset.sum_eq_single r2]
      · rw [ite_eq_left (fun y hy => by dsimp only [e]; simp [hy])]
        simp only [hsplit, e, Equiv.coe_fn_symm_mk, ↓reduceDIte, Complex.star_def, map_mul, map_prod,
          show ∀ y : {y : X // y ≠ x}, (if h : y.1 = x then b1 else r2 ⟨y.1, h⟩) = r2 y from
            fun y => dite_eq_right y.2,
          show ∀ y : {y : X // y ≠ x}, (if h : y.1 = x then b2 else r2 ⟨y.1, h⟩) = r2 y from
            fun y => dite_eq_right y.2]
        ring
      · intro r1 _ hne
        have : ¬∀ y, y ≠ x → e.symm (b1, r2) y = e.symm (b2, r1) y := fun h =>
          hne (funext fun ⟨y, hy⟩ => by simpa [e, hy] using (h y hy).symm)
        rw [ite_eq_right this]; ring
      · intro hn; exact (hn (mem_univ r2)).elim
    trans (∑ b2 : Bool, ∑ r2 : {y : X // y ≠ x} → Bool, ∑ b1 : Bool, ∑ r1 : {y : X // y ≠ x} → Bool,
        rotAll X z θ w (e.symm (b1, r1)) *
        (if ∀ y, y ≠ x → e.symm (b1, r1) y = e.symm (b2, r2) y then pauli 2 b1 b2 else 0) *
        star (rotAll X z θ v (e.symm (b2, r2))))
    · simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun r2 _ => ?_
      refine Finset.sum_congr rfl fun (b1 : Bool) _ =>
        Finset.sum_congr rfl fun (r1 : {y : X // y ≠ x} → Bool) _ => ?_
      have hx1 : e.symm (b1, r1) x = b1 := by simp [e]
      have hx2 : e.symm (b2, r2) x = b2 := by simp [e]
      rw [hx1, hx2]; convert rfl
    · rw [hmid]
      have hrest : (∑ r : {y : X // y ≠ x} → Bool,
          (∏ y : {y : X // y ≠ x}, rotU z θ (w y.1) (r y)) *
          star (∏ y : {y : X // y ≠ x}, rotU z θ (v y.1) (r y))) =
          if ∀ y, y ≠ x → w y = v y then 1 else 0 := by
        simp_rw [star_prod, ← Finset.prod_mul_distrib]
        rw [← Fintype.prod_sum (fun (y : {y : X // y ≠ x}) (c : Bool) =>
          rotU z θ (w y.1) c * star (rotU z θ (v y.1) c))]
        have hpt : ∀ y : {y : X // y ≠ x}, (∑ c : Bool, rotU z θ (w y.1) c * star (rotU z θ (v y.1) c)) =
            if w y.1 = v y.1 then 1 else 0 := fun y => by
          have := congrFun (congrFun hu2 (w y.1)) (v y.1)
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
        simp_rw [hpt]
        by_cases hc : ∀ y, y ≠ x → w y = v y
        · rw [ite_eq_left hc]; exact Finset.prod_eq_one fun y _ => by simp [hc y.1 y.2]
        · rw [ite_eq_right hc]; push Not at hc; obtain ⟨y, hy, hne⟩ := hc
          exact Finset.prod_eq_zero (mem_univ ⟨y, hy⟩) (by simp [hne])
      rw [hrest]
      by_cases hc : ∀ y, y ≠ x → w y = v y
      · rw [ite_eq_left hc, ite_eq_left hc, mul_one]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      · rw [ite_eq_right hc, ite_eq_right hc, mul_zero]
  rw [hL, rotU_conj_pauli2 hz]
  by_cases hc : ∀ y, y ≠ x → w y = v y
  · simp [hc, pauliSite]
  · simp [hc, pauliSite]

private lemma torState_siteA2_rot_eq {l : ℕ} {β : ℝ} (hβ : 0 ≤ β) (t : ℕ)
    {z θ : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    ((torState l β).map Complex.ofReal *
      ((∑ a : Fin 3, (nVec z θ a : ℂ) • siteA (univ : Finset (Tor l)) a) ^ (2 * t))).trace =
    ((torState l β).map Complex.ofReal * (siteA (univ : Finset (Tor l)) 2 ^ (2 * t))).trace := by
  obtain ⟨hu1', hu2'⟩ := rotAll_unitary (X := Tor l) (θ := θ) hz
  have hu1 : (rotAll (Tor l) z θ)ᴴ * rotAll (Tor l) z θ = 1 := by convert hu1'
  have hu2 : rotAll (Tor l) z θ * (rotAll (Tor l) z θ)ᴴ = 1 := by convert hu2'
  have hconj_A : rotAll (Tor l) z θ * siteA (univ : Finset (Tor l)) 2 * (rotAll (Tor l) z θ)ᴴ =
      ∑ a : Fin 3, (nVec z θ a : ℂ) • siteA (univ : Finset (Tor l)) a := by
    unfold siteA
    rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
    simp_rw [rotAll_conj_pauliSite2 hz]
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.smul_sum, smul_comm]
  have hconj_pow : ∀ n : ℕ,
      (rotAll (Tor l) z θ * siteA (univ : Finset (Tor l)) 2 * (rotAll (Tor l) z θ)ᴴ) ^ n =
      rotAll (Tor l) z θ * (siteA (univ : Finset (Tor l)) 2 ^ n) * (rotAll (Tor l) z θ)ᴴ := by
    intro n; induction n with
    | zero => simp only [pow_zero, Matrix.mul_one]; exact hu2.symm
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      calc rotAll (Tor l) z θ * siteA univ 2 ^ n * (rotAll (Tor l) z θ)ᴴ *
            (rotAll (Tor l) z θ * siteA univ 2 * (rotAll (Tor l) z θ)ᴴ)
          = rotAll (Tor l) z θ * siteA univ 2 ^ n * ((rotAll (Tor l) z θ)ᴴ * rotAll (Tor l) z θ) *
            siteA univ 2 * (rotAll (Tor l) z θ)ᴴ := by simp only [Matrix.mul_assoc]
        _ = rotAll (Tor l) z θ * (siteA univ 2 ^ n * siteA univ 2) * (rotAll (Tor l) z θ)ᴴ := by
            rw [hu1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hcomm_ρ : (rotAll (Tor l) z θ)ᴴ * (torState l β).map Complex.ofReal * rotAll (Tor l) z θ =
      (torState l β).map Complex.ofReal := by
    have hc : rotAll (Tor l) z θ * (torState l β).map Complex.ofReal =
        (torState l β).map Complex.ofReal * rotAll (Tor l) z θ := by
      have he : (torState l β).map Complex.ofReal =
          ∑ σ : Perm (Tor l), ((ww l β σ / tot l β (wt 0) : ℝ) : ℂ) • (permMat σ).map Complex.ofReal := by
        ext w v; simp [torState_eq_sum_prob l hβ]
      rw [he, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun σ _ => by
        rw [Matrix.mul_smul, Matrix.smul_mul, rotAll_comm_permMat]
    calc (rotAll (Tor l) z θ)ᴴ * (torState l β).map Complex.ofReal * rotAll (Tor l) z θ
        = (rotAll (Tor l) z θ)ᴴ * ((torState l β).map Complex.ofReal * rotAll (Tor l) z θ) :=
          Matrix.mul_assoc _ _ _
      _ = (rotAll (Tor l) z θ)ᴴ * (rotAll (Tor l) z θ * (torState l β).map Complex.ofReal) := by
          rw [← hc]
      _ = ((rotAll (Tor l) z θ)ᴴ * rotAll (Tor l) z θ) * (torState l β).map Complex.ofReal :=
          (Matrix.mul_assoc _ _ _).symm
      _ = (torState l β).map Complex.ofReal := by rw [hu1, Matrix.one_mul]
  rw [← hconj_A, hconj_pow]
  have hcyc := Matrix.trace_mul_comm
    ((torState l β).map Complex.ofReal * (rotAll (Tor l) z θ * siteA univ 2 ^ (2 * t)))
    (rotAll (Tor l) z θ)ᴴ
  calc ((torState l β).map Complex.ofReal *
          (rotAll (Tor l) z θ * siteA univ 2 ^ (2 * t) * (rotAll (Tor l) z θ)ᴴ)).trace
      = (((torState l β).map Complex.ofReal *
          (rotAll (Tor l) z θ * siteA univ 2 ^ (2 * t))) * (rotAll (Tor l) z θ)ᴴ).trace :=
        congrArg Matrix.trace (Matrix.mul_assoc _ _ _).symm
    _ = ((rotAll (Tor l) z θ)ᴴ *
          ((torState l β).map Complex.ofReal *
            (rotAll (Tor l) z θ * siteA univ 2 ^ (2 * t)))).trace := hcyc
    _ = (((rotAll (Tor l) z θ)ᴴ * (torState l β).map Complex.ofReal * rotAll (Tor l) z θ) *
          siteA univ 2 ^ (2 * t)).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hcomm_ρ]

private lemma ii_sum_sum_swap {α : Type*} [Fintype α] (a b : ℝ)
    (f : α → α → ℝ → ℂ) (hf : ∀ w v, Continuous (f w v)) :
    ∫ t in a..b, ∑ w : α, ∑ v : α, f w v t =
    ∑ w : α, ∑ v : α, ∫ t in a..b, f w v t := by
  rw [ii_finset_sum fun w _ => (cont_sum _ _ fun v _ => hf w v).intervalIntegrable _ _]
  exact Finset.sum_congr rfl fun w _ =>
    ii_finset_sum fun v _ => (hf w v).intervalIntegrable _ _

private lemma ii_sum_sum_double_swap {α : Type*} [Fintype α] (a b c d : ℝ)
    (g : α → α → ℝ → ℝ → ℂ) (hg : ∀ w v, Continuous fun p : ℝ × ℝ => g w v p.1 p.2) :
    ∫ z in a..b, ∫ θ in c..d, ∑ w : α, ∑ v : α, g w v z θ =
    ∑ w : α, ∑ v : α, ∫ z in a..b, ∫ θ in c..d, g w v z θ := by
  have h1 : (fun z => ∫ θ in c..d, ∑ w : α, ∑ v : α, g w v z θ) =
      fun z => ∑ w : α, ∑ v : α, ∫ θ in c..d, g w v z θ :=
    funext fun z => ii_sum_sum_swap c d (fun w v θ => g w v z θ)
      (fun w v => (hg w v).comp (continuous_const.prodMk continuous_id))
  rw [h1]
  exact ii_sum_sum_swap a b (fun w v z => ∫ θ in c..d, g w v z θ)
    (fun w v => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hg w v) c d)

private lemma torState_siteA2_sphAvg {l : ℕ} {β : ℝ} (hβ : 0 ≤ β) (t : ℕ) :
    ((torState l β).map Complex.ofReal * (siteA (univ : Finset (Tor l)) 2 ^ (2 * t))).trace =
    ((torState l β).map Complex.ofReal *
      (Matrix.of fun w v => sphAvgC fun z θ =>
        ((∑ a : Fin 3, (nVec z θ a : ℂ) • siteA (univ : Finset (Tor l)) a) ^ (2 * t)) w v)).trace := by
  have hconst : ((torState l β).map Complex.ofReal * (siteA (univ : Finset (Tor l)) 2 ^ (2 * t))).trace =
      sphAvgC fun z θ => ((torState l β).map Complex.ofReal *
        ((∑ a : Fin 3, (nVec z θ a : ℂ) • siteA (univ : Finset (Tor l)) a) ^ (2 * t))).trace := by
    unfold sphAvgC
    have hin : ∀ z ∈ Set.uIcc (-1 : ℝ) 1,
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ((torState l β).map Complex.ofReal *
          ((∑ a : Fin 3, (nVec z θ a : ℂ) • siteA (univ : Finset (Tor l)) a) ^ (2 * t))).trace =
        ((2 * Real.pi : ℝ) : ℂ) * ((torState l β).map Complex.ofReal * (siteA (univ : Finset (Tor l)) 2 ^ (2 * t))).trace := by
      intro z hz
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
      rw [intervalIntegral.integral_congr fun θ _ => torState_siteA2_rot_eq hβ t hz,
        intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    rw [intervalIntegral.integral_congr hin, intervalIntegral.integral_const,
      sub_neg_eq_add, Complex.real_smul]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast; field_simp; ring
  rw [hconst]; unfold sphAvgC
  have hc_m : Continuous (fun p : ℝ × ℝ =>
      (∑ a : Fin 3, (nVec p.1 p.2 a : ℂ) • siteA (univ : Finset (Tor l)) a) ^ (2 * t)) :=
    (cont_sum _ _ fun a _ => (Complex.continuous_ofReal.comp (by
      fin_cases a <;> simp only [nVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      · exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))).mul
          (Real.continuous_cos.comp continuous_snd)
      · exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))).mul
          (Real.continuous_sin.comp continuous_snd)
      · exact continuous_fst)).smul continuous_const).pow (2 * t)
  have hcwv : ∀ w v : Tor l → Bool, Continuous (fun p : ℝ × ℝ =>
      ((torState l β w v : ℝ) : ℂ) *
        ((∑ a : Fin 3, (nVec p.1 p.2 a : ℂ) • siteA (univ : Finset (Tor l)) a) ^ (2 * t)) v w) :=
    fun w v => continuous_const.mul ((continuous_apply w).comp ((continuous_apply v).comp hc_m))
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply]
  have hpull : ∀ w v : Tor l → Bool,
      ((torState l β w v : ℝ) : ℂ) * ((4 * Real.pi : ℂ)⁻¹ *
        ∫ z in (-1 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((∑ a : Fin 3, (nVec z θ a : ℂ) • siteA univ a) ^ (2 * t)) v w) =
      (4 * Real.pi : ℂ)⁻¹ * ∫ z in (-1 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((torState l β w v : ℝ) : ℂ) *
          ((∑ a : Fin 3, (nVec z θ a : ℂ) • siteA univ a) ^ (2 * t)) v w := fun w v => by
    simp_rw [intervalIntegral.integral_const_mul]; ring
  simp_rw [hpull, ← Finset.mul_sum]
  congr 1
  exact ii_sum_sum_double_swap (-1) 1 0 (2 * Real.pi)
    (fun w v z θ => ((torState l β w v : ℝ) : ℂ) *
      ((∑ a : Fin 3, (nVec z θ a : ℂ) • siteA univ a) ^ (2 * t)) v w) hcwv

lemma torState_siteA2_pow_eq_Lsq {l : ℕ} {β : ℝ} (hβ : 0 ≤ β) (t : ℕ) :
    ((torState l β).map Complex.ofReal * (siteA (univ : Finset (Tor l)) 2 ^ (2 * t))).trace =
    (((1 / ((2 * t + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
      ((torState l β * (((4 / (Vol l : ℝ) ^ 2 : ℝ) • Lsq (Tor l)) ^ t)).trace : ℂ) +
    ((torState l β).map Complex.ofReal *
      ((Matrix.of fun w v => sphAvgC fun z θ =>
        ((∑ a : Fin 3, (nVec z θ a : ℂ) • siteA (univ : Finset (Tor l)) a) ^ (2 * t)) w v) -
       (((1 / ((2 * t + 1 : ℕ) : ℝ)) : ℝ) : ℂ) •
         ((∑ a : Fin 3, siteA (univ : Finset (Tor l)) a * siteA (univ : Finset (Tor l)) a) ^ t))).trace := by
  have hmain : (((torState l β).map Complex.ofReal) *
      ((((1 / ((2 * t + 1 : ℕ) : ℝ)) : ℝ) : ℂ) •
        ((∑ a : Fin 3, siteA (univ : Finset (Tor l)) a * siteA (univ : Finset (Tor l)) a) ^ t))).trace =
      (((1 / ((2 * t + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
        ((torState l β * (((4 / (Vol l : ℝ) ^ 2 : ℝ) • Lsq (Tor l)) ^ t)).trace : ℂ) := by
    rw [siteA_sq_sum_eq_Lsq, card_tor, smul_pow, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    congr 1
    have hmp : (Lsq (Tor l)).map Complex.ofReal ^ t = (Lsq (Tor l) ^ t).map Complex.ofReal := by
      induction t with
      | zero => ext i j; simp only [pow_zero, Matrix.one_apply, Matrix.map_apply]; split_ifs <;> simp
      | succ s ih =>
        rw [pow_succ, ih, pow_succ]; ext i j
        simp [Matrix.mul_apply, Matrix.map_apply]
    rw [hmp]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply,
      Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_pow, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow]; ring
  rw [mul_sub, Matrix.trace_sub, hmain, torState_siteA2_sphAvg hβ t]; ring

/-- Random ±1 coloring magnetization of a permutation `σ` on `Tor l`. -/
def colorMag {l : ℕ} (σ : Perm (Tor l)) (s : cycRep σ → Bool) : ℝ :=
  (Vol l : ℝ)⁻¹ * ∑ x : Tor l, if s ⟨cycSet σ x, mem_image_of_mem _ (mem_univ x)⟩ then (1 : ℝ) else -1

lemma colorMag_mem_Icc {l : ℕ} (σ : Perm (Tor l)) (s : cycRep σ → Bool) :
    colorMag σ s ∈ Set.Icc (-1 : ℝ) 1 := by
  have hV : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  constructor
  · unfold colorMag
    calc (-1 : ℝ) = (Vol l : ℝ)⁻¹ * ∑ _x : Tor l, (-1 : ℝ) := by
          rw [Finset.sum_const, card_univ, card_tor, nsmul_eq_mul]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num) (by positivity)
  · unfold colorMag
    calc _ ≤ (Vol l : ℝ)⁻¹ * ∑ _x : Tor l, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num) (by positivity)
      _ = 1 := by rw [Finset.sum_const, card_univ, card_tor, nsmul_eq_mul]; field_simp

lemma colorMag_avg_pow_eq_trace {l : ℕ} {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    av l β 0 (fun σ => (2 : ℝ) ^ (-(numCyc σ : ℤ)) * ∑ s : cycRep σ → Bool, colorMag σ s ^ n) =
    (((torState l β).map Complex.ofReal * (siteA (univ : Finset (Tor l)) 2 ^ n)).trace).re := by
  have hA2 : siteA (univ : Finset (Tor l)) 2 =
      Matrix.diagonal (fun w : Tor l → Bool => ((2 / (Vol l : ℝ) * magZ w : ℝ) : ℂ)) := by
    ext w v; simp only [siteA, card_univ, card_tor, Matrix.smul_apply, smul_eq_mul,
      Matrix.sum_apply, pauliSite, Matrix.diagonal_apply]
    by_cases hw : w = v
    · subst hw; simp only [implies_true, ite_true, pauli, magZ, Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      cases w x <;> simp <;> ring
    · simp only [hw, ite_false]
      rw [Finset.sum_eq_zero fun x _ => by
        by_cases hc : ∀ y, y ≠ x → w y = v y
        · have hx : w x ≠ v x := fun h => hw (funext fun y => by
            by_cases hy : y = x
            · subst hy; exact h
            · exact hc y hy)
          rw [ite_eq_left hc]
          cases h1 : w x <;> cases h2 : v x
          · exact (hx (h1.trans h2.symm)).elim
          · simp [pauli]
          · simp [pauli]
          · exact (hx (h1.trans h2.symm)).elim
        · simp [hc], mul_zero]
  rw [hA2, Matrix.diagonal_pow, av_eq_sum_prob, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_diagonal, Matrix.map_apply, Pi.pow_apply]
  have hdiag : ∀ w : Tor l → Bool,
      ((torState l β) w w : ℂ) * (((2 / (Vol l : ℝ) * magZ w : ℝ) : ℂ) ^ n) =
      ((∑ σ : Perm (Tor l), (ww l β σ / tot l β (wt 0)) *
        (permMat σ w w * (2 / (Vol l : ℝ) * magZ w) ^ n) : ℝ) : ℂ) := by
    intro w
    have htw : (torState l β) w w = ∑ σ : Perm (Tor l), (ww l β σ / tot l β (wt 0)) * permMat σ w w := by
      rw [torState_eq_sum_prob l hβ]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [htw]; push_cast; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun σ _ => by ring
  have hsum_w : ∀ σ : Perm (Tor l), ∑ w : Tor l → Bool, permMat σ w w * (2 / (Vol l : ℝ) * magZ w) ^ n =
      ∑ s : cycRep σ → Bool, colorMag σ s ^ n := by
    intro σ
    let e : (cycRep σ → Bool) ≃ {w : Tor l → Bool // w ∘ σ = w} := {
      toFun := fun s =>
        ⟨fun x => s ⟨cycSet σ x, mem_image_of_mem _ (mem_univ x)⟩,
         funext fun x => by
           change s ⟨cycSet σ (σ x), _⟩ = s ⟨cycSet σ x, _⟩
           congr 1; apply Subtype.ext; ext y; simp only [mem_cycSet]
           have hsc : σ.SameCycle x (σ x) := ⟨1, by simp⟩
           exact ⟨fun h => hsc.trans h, fun h => hsc.symm.trans h⟩⟩
      invFun := fun ⟨w, hw⟩ C => w (mem_image.mp C.2).choose
      left_inv := fun s => funext fun C => by
        have hspec := (mem_image.mp C.2).choose_spec.2
        change s ⟨cycSet σ (mem_image.mp C.2).choose, _⟩ = s C
        congr 1; exact Subtype.ext hspec
      right_inv := fun ⟨w, hw⟩ => Subtype.ext (funext fun x => by
        have hspec := (mem_image.mp (mem_image_of_mem (cycSet σ) (mem_univ x))).choose_spec.2
        have hx : x ∈ cycSet σ (mem_image.mp (mem_image_of_mem (cycSet σ) (mem_univ x))).choose := by
          rw [hspec]; exact (mem_cycSet _ _ _).mpr SameCycle.rfl
        obtain ⟨j, hj⟩ := (mem_cycSet _ _ _).mp hx
        have hstep : ∀ u, w (σ u) = w u := fun u => congrFun hw u
        have hsym : ∀ u, w (σ.symm u) = w u := fun u => by
          have := hstep (σ.symm u); rw [Equiv.apply_symm_apply] at this; exact this.symm
        have hinv : ∀ k : ℤ, ∀ u, w ((σ ^ k) u) = w u := fun k => by
          induction k using Int.induction_on with
          | zero => intro u; simp
          | succ i ih => intro u; rw [g_zpow_add_one, Perm.mul_apply, ih, hstep]
          | pred i ih => intro u; rw [g_zpow_sub_one, Perm.mul_apply, ih]; exact hsym u
        exact (hinv j _).symm.trans (congrArg w hj))
    }
    calc ∑ w : Tor l → Bool, permMat σ w w * (2 / (Vol l : ℝ) * magZ w) ^ n
        = ∑ w ∈ univ.filter (fun w : Tor l → Bool => w ∘ σ = w), (2 / (Vol l : ℝ) * magZ w) ^ n := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun w _ => by
            change (if w ∘ σ = w then (1 : ℝ) else 0) * _ = _
            split_ifs <;> simp
      _ = ∑ w : {w : Tor l → Bool // w ∘ σ = w}, (2 / (Vol l : ℝ) * magZ w.1) ^ n :=
          Finset.sum_subtype (univ.filter fun w : Tor l → Bool => w ∘ σ = w)
            (fun _ => by simp) (fun w => (2 / (Vol l : ℝ) * magZ w) ^ n)
      _ = ∑ s : cycRep σ → Bool, (2 / (Vol l : ℝ) * magZ (e s).1) ^ n := (e.sum_comp _).symm
      _ = ∑ s : cycRep σ → Bool, colorMag σ s ^ n := Finset.sum_congr rfl fun s _ => by
          congr 1; unfold colorMag magZ
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by
            cases h : s ⟨cycSet σ x, mem_image_of_mem _ (mem_univ x)⟩ <;> simp [e, h] <;> ring
  symm
  calc (∑ w : Tor l → Bool, ((torState l β) w w : ℂ) * (((2 / (Vol l : ℝ) * magZ w : ℝ) : ℂ) ^ n)).re
      = (∑ w : Tor l → Bool, ((∑ σ : Perm (Tor l), (ww l β σ / tot l β (wt 0)) *
          (permMat σ w w * (2 / (Vol l : ℝ) * magZ w) ^ n) : ℝ) : ℂ)).re := by
        congr 1; exact Finset.sum_congr rfl fun w _ => hdiag w
    _ = ∑ σ : Perm (Tor l), (ww l β σ / tot l β (wt 0)) *
          ∑ w : Tor l → Bool, permMat σ w w * (2 / (Vol l : ℝ) * magZ w) ^ n := by
        rw [Complex.re_sum]
        simp_rw [Complex.ofReal_re]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun σ _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ σ : Perm (Tor l), prob l β σ * ((2 : ℝ) ^ (-(numCyc σ : ℤ)) * ∑ s : cycRep σ → Bool, colorMag σ s ^ n) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [hsum_w σ]; unfold prob; rw [wt_zero_eq_pow]
        have hpow : (2 : ℝ) ^ (-(numCyc σ : ℤ)) = ((2 : ℝ) ^ numCyc σ)⁻¹ := by
          rw [r_zpow_neg, zpow_natCast]
        rw [hpow]; field_simp

private lemma colorMag_odd_moment_zero {l : ℕ} {β : ℝ} (hβ : 0 ≤ β) (t : ℕ) :
    av l β 0 (fun σ => (2 : ℝ) ^ (-(numCyc σ : ℤ)) * ∑ s : cycRep σ → Bool, colorMag σ s ^ (2 * t + 1)) = 0 := by
  rw [av_eq_sum_prob]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hs0 : ∑ s : cycRep σ → Bool, colorMag σ s ^ (2 * t + 1) = 0 := by
    let flip : (cycRep σ → Bool) ≃ (cycRep σ → Bool) :=
      { toFun := fun s C => !s C, invFun := fun s C => !s C
        left_inv := fun s => funext fun C => by simp
        right_inv := fun s => funext fun C => by simp }
    have h1 : ∑ s : cycRep σ → Bool, colorMag σ (flip s) ^ (2 * t + 1) =
        ∑ s : cycRep σ → Bool, colorMag σ s ^ (2 * t + 1) :=
      Equiv.sum_comp flip (fun s => colorMag σ s ^ (2 * t + 1))
    have h2 : ∀ s, colorMag σ (flip s) = -colorMag σ s := fun s => by
      unfold colorMag; rw [← mul_neg, ← Finset.sum_neg_distrib]
      congr 1; exact Finset.sum_congr rfl fun x _ => by
        dsimp only [flip]
        cases h : s ⟨cycSet σ x, mem_image_of_mem _ (mem_univ x)⟩ <;> simp [h]
    have hodd : Odd (2 * t + 1) := ⟨t, by ring⟩
    simp_rw [h2, hodd.neg_pow, Finset.sum_neg_distrib] at h1
    linarith
  rw [hs0, mul_zero, mul_zero]

private lemma colorMag_even_err_le {β : ℝ} (hβ : 0 < β) (t j : ℕ) :
    let l := 2 * j + 1
    let Ct : ℝ := (2 : ℝ) * (3 : ℝ) ^ (2 * t) * ((2 * t : ℕ) : ℝ) ^ 2 * 2
    |(((torState l β).map Complex.ofReal *
      ((Matrix.of fun w v => sphAvgC fun z θ =>
        ((∑ a : Fin 3, (nVec z θ a : ℂ) • siteA (univ : Finset (Tor l)) a) ^ (2 * t)) w v) -
       (((1 / ((2 * t + 1 : ℕ) : ℝ)) : ℝ) : ℂ) •
         ((∑ a : Fin 3, siteA (univ : Finset (Tor l)) a *
           siteA (univ : Finset (Tor l)) a) ^ t))).trace).re| ≤
    Ct / (Vol l : ℝ) := by
  intro l Ct
  have hVpos : 0 < Vol l := vol_pos l
  have hcard : (univ : Finset (Tor l)).card = Vol l := by rw [card_univ, card_tor]
  have hpos : 0 < (univ : Finset (Tor l)).card := hcard ▸ hVpos
  have hap := sphAvg_dot_pow_approx (siteA (univ : Finset (Tor l)))
    (fun a => siteA_opLe univ hpos a)
    (δ := 2 / ((univ : Finset (Tor l)).card : ℝ)) (by positivity)
    (fun a b => siteA_comm_opLe univ hpos a b) t
  rw [hcard] at hap
  set E : Matrix (Tor l → Bool) (Tor l → Bool) ℂ :=
    (Matrix.of fun w v => sphAvgC fun z θ =>
      ((∑ a : Fin 3, (nVec z θ a : ℂ) • siteA (univ : Finset (Tor l)) a) ^ (2 * t)) w v) -
    (((1 / ((2 * t + 1 : ℕ) : ℝ)) : ℝ) : ℂ) •
      ((∑ a : Fin 3, siteA (univ : Finset (Tor l)) a * siteA (univ : Finset (Tor l)) a) ^ t)
  have hρ := torState_isHermitian l β
  have hnn := torState_pos l β
  have htr := torState_trace l hβ.le
  have hρ_eq : ∀ u v, (torState l β) u v = ∑ k, hρ.eigenvalues k *
      hρ.eigenvectorBasis k u * hρ.eigenvectorBasis k v := fun u v => by
    have hsp := congrFun (congrFun hρ.spectral_theorem u) v
    simp only [Matrix.mul_apply, Unitary.conjStarAlgAut_apply, Matrix.diagonal_apply,
      Matrix.star_apply, star_trivial] at hsp
    rw [hsp]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k (fun j' _ hne => by simp [hne.symm]) (fun hn => (hn (mem_univ k)).elim)]
    simp only [ite_true, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq,
      Matrix.IsHermitian.eigenvectorUnitary_apply]
    ring
  have htr_eq : ((torState l β).map Complex.ofReal * E).trace =
      ∑ k, (hρ.eigenvalues k : ℂ) *
        (star (fun u => ((hρ.eigenvectorBasis k u : ℝ) : ℂ)) ⬝ᵥ
          E.mulVec (fun u => ((hρ.eigenvectorBasis k u : ℝ) : ℂ))) := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply, hρ_eq,
      dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext v; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun u _ => by ring
  calc |((torState l β).map Complex.ofReal * E).trace.re|
      ≤ ‖((torState l β).map Complex.ofReal * E).trace‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ k, hρ.eigenvalues k *
          ‖star (fun u => ((hρ.eigenvectorBasis k u : ℝ) : ℂ)) ⬝ᵥ
            E.mulVec (fun u => ((hρ.eigenvectorBasis k u : ℝ) : ℂ))‖ := by
        rw [htr_eq]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnn k)])
    _ ≤ ∑ k, hρ.eigenvalues k * (Ct / (Vol l : ℝ)) := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hnn k)
        let vc : (Tor l → Bool) → ℂ := fun u => ((hρ.eigenvectorBasis k u : ℝ) : ℂ)
        have hv1 : ∑ u, ‖vc u‖ ^ 2 = 1 := by
          have hn : ‖hρ.eigenvectorBasis k‖ ^ 2 = 1 := by
            rw [hρ.eigenvectorBasis.orthonormal.1 k]; norm_num
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hn
          simpa [vc, Complex.norm_real] using hn
        have hcs : ‖star vc ⬝ᵥ E.mulVec vc‖ ≤
            Real.sqrt (∑ u, ‖vc u‖ ^ 2) * Real.sqrt (∑ u, ‖E.mulVec vc u‖ ^ 2) := by
          refine (norm_sum_le _ _).trans ?_
          have hnm : ∑ u, ‖star vc u * E.mulVec vc u‖ = ∑ u, ‖vc u‖ * ‖E.mulVec vc u‖ :=
            Finset.sum_congr rfl fun u _ => by simp only [Pi.star_apply, norm_mul, norm_star]
          rw [hnm]
          have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun u => ‖vc u‖) (fun u => ‖E.mulVec vc u‖)
          exact le_of_sq_le_sq (by rwa [mul_pow,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]) (by positivity)
        have hEb : ∑ u, ‖E.mulVec vc u‖ ^ 2 ≤ (Ct / (Vol l : ℝ)) ^ 2 := by
          have h1 := hap.2 vc
          rw [hv1, mul_one] at h1
          have hCt_eq : (2 : ℝ) * (3 : ℝ) ^ (2 * t) * ((2 * t : ℕ) : ℝ) ^ 2 * (2 / (Vol l : ℝ)) =
              Ct / (Vol l : ℝ) := by dsimp only [Ct]; ring
          rwa [hCt_eq] at h1
        rw [hv1, Real.sqrt_one, one_mul] at hcs
        exact hcs.trans (Real.sqrt_le_iff.mpr ⟨by positivity, hEb⟩)
    _ = Ct / (Vol l : ℝ) := by
        rw [← Finset.sum_mul]
        have htr1 := matFun_trace (torState l β) hρ id
        rw [matFun_id, htr] at htr1
        simp only [id_eq] at htr1
        rw [← htr1, one_mul]

lemma colorMag_moments_tendsto {β m : ℝ} (hβ : 0 < β) (hm : mag β m) (hm_pos : 0 < m)
    (hsat : Tendsto (fun j : ℕ => av (2 * j + 1) β 0
      (fun σ => (∑ x : Tor (2 * j + 1), (len σ x : ℝ)) / (Vol (2 * j + 1) : ℝ) ^ 2))
      atTop (nhds ((2 * m) ^ 2 / 3)))
    (n : ℕ) :
    Tendsto (fun j : ℕ =>
      av (2 * j + 1) β 0 (fun σ => (2 : ℝ) ^ (-(numCyc σ : ℤ)) * ∑ s : cycRep σ → Bool, colorMag σ s ^ n))
      atTop (nhds ((2 * (2 * m))⁻¹ * ∫ w in (-(2 * m))..(2 * m), w ^ n)) := by
  have hη_pos : 0 < 2 * m := by positivity
  rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [show t + t = 2 * t by ring]
    have hrhs : (2 * (2 * m))⁻¹ * ∫ w in (-(2 * m))..(2 * m), w ^ (2 * t) =
        (1 / ((2 * t + 1 : ℕ) : ℝ)) * (2 * m) ^ (2 * t) := by
      rw [integral_pow]
      have ho : Odd (2 * t + 1) := ⟨t, by ring⟩
      rw [neg_pow, ho.neg_one_pow, pow_succ (2 * m) (2 * t)]
      have hη : (2 * m : ℝ) ≠ 0 := hη_pos.ne'
      have ht1 : ((2 * t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp; ring
    rw [hrhs]
    have hLsq := (global_spin_conc hβ hm hm_pos hsat).2 t
    set Ct : ℝ := (2 : ℝ) * (3 : ℝ) ^ (2 * t) * ((2 * t : ℕ) : ℝ) ^ 2 * 2
    have herr : Tendsto (fun j : ℕ =>
        let l := 2 * j + 1
        (((torState l β).map Complex.ofReal *
          ((Matrix.of fun w v => sphAvgC fun z θ =>
            ((∑ a : Fin 3, (nVec z θ a : ℂ) • siteA (univ : Finset (Tor l)) a) ^ (2 * t)) w v) -
           (((1 / ((2 * t + 1 : ℕ) : ℝ)) : ℝ) : ℂ) •
             ((∑ a : Fin 3, siteA (univ : Finset (Tor l)) a * siteA (univ : Finset (Tor l)) a) ^ t))).trace).re)
        atTop (nhds 0) := by
      refine squeeze_zero_norm (fun j => colorMag_even_err_le hβ t j) ?_
      have hV : Tendsto (fun j : ℕ => (Vol (2 * j + 1) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (StrictMono.tendsto_atTop fun a b hab => by
          unfold Vol; exact Nat.pow_lt_pow_left (by omega) (by norm_num))
      simpa using tendsto_const_nhds.div_atTop hV
    have heq : ∀ j : ℕ,
        av (2 * j + 1) β 0 (fun σ => (2 : ℝ) ^ (-(numCyc σ : ℤ)) * ∑ s : cycRep σ → Bool, colorMag σ s ^ (2 * t)) =
        (1 / ((2 * t + 1 : ℕ) : ℝ)) *
          (torState (2 * j + 1) β * (((4 / (Vol (2 * j + 1) : ℝ) ^ 2 : ℝ) • Lsq (Tor (2 * j + 1))) ^ t)).trace +
        (((torState (2 * j + 1) β).map Complex.ofReal *
          ((Matrix.of fun w v => sphAvgC fun z θ =>
            ((∑ a : Fin 3, (nVec z θ a : ℂ) • siteA (univ : Finset (Tor (2 * j + 1))) a) ^ (2 * t)) w v) -
           (((1 / ((2 * t + 1 : ℕ) : ℝ)) : ℝ) : ℂ) •
             ((∑ a : Fin 3, siteA (univ : Finset (Tor (2 * j + 1))) a *
               siteA (univ : Finset (Tor (2 * j + 1))) a) ^ t))).trace).re := fun j => by
      rw [colorMag_avg_pow_eq_trace hβ.le, torState_siteA2_pow_eq_Lsq hβ.le]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    simp_rw [heq]
    simpa using (hLsq.const_mul (1 / ((2 * t + 1 : ℕ) : ℝ))).add herr
  · have hrhs0 : (2 * (2 * m))⁻¹ * ∫ w in (-(2 * m))..(2 * m), w ^ (2 * t + 1) = 0 := by
      rw [integral_pow]
      have he : Even (2 * t + 2) := ⟨t + 1, by ring⟩
      rw [he.neg_pow]; ring
    simp_rw [colorMag_odd_moment_zero hβ.le t, hrhs0]; exact tendsto_const_nhds

lemma colorMag_continuous_tendsto {β m : ℝ} (hβ : 0 < β) (hm : mag β m) (hm_pos : 0 < m)
    (hsat : Tendsto (fun j : ℕ => av (2 * j + 1) β 0
      (fun σ => (∑ x : Tor (2 * j + 1), (len σ x : ℝ)) / (Vol (2 * j + 1) : ℝ) ^ 2))
      atTop (nhds ((2 * m) ^ 2 / 3)))
    (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) :
    Tendsto (fun j : ℕ =>
      av (2 * j + 1) β 0 (fun σ => (2 : ℝ) ^ (-(numCyc σ : ℤ)) * ∑ s : cycRep σ → Bool, g (colorMag σ s)))
      atTop (nhds ((2 * (2 * m))⁻¹ * ∫ w in (-(2 * m))..(2 * m), g w)) := by
  have hη_pos : 0 < 2 * m := by positivity
  have hη_le1 : 2 * m ≤ 1 := eta_le_one hβ hm
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-1) 1 g hg (ε / 4) (by linarith)
  have hP_tend : Tendsto (fun j : ℕ =>
      av (2 * j + 1) β 0 (fun σ => (2 : ℝ) ^ (-(numCyc σ : ℤ)) * ∑ s : cycRep σ → Bool, P.eval (colorMag σ s)))
      atTop (nhds ((2 * (2 * m))⁻¹ * ∫ w in (-(2 * m))..(2 * m), P.eval w)) := by
    have hL : ∀ j : ℕ, av (2 * j + 1) β 0
        (fun σ => (2 : ℝ) ^ (-(numCyc σ : ℤ)) * ∑ s : cycRep σ → Bool, P.eval (colorMag σ s)) =
        ∑ n ∈ P.support, P.coeff n * av (2 * j + 1) β 0
          (fun σ => (2 : ℝ) ^ (-(numCyc σ : ℤ)) * ∑ s : cycRep σ → Bool, colorMag σ s ^ n) := fun j => by
      simp_rw [Polynomial.eval_eq_sum, Polynomial.sum_def, av_eq_sum_prob, Finset.mul_sum]
      conv_lhs => arg 2; ext σ; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun σ _ => ?_
      conv_rhs => simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    have hR : (2 * (2 * m))⁻¹ * ∫ w in (-(2 * m))..(2 * m), P.eval w =
        ∑ n ∈ P.support, P.coeff n * ((2 * (2 * m))⁻¹ * ∫ w in (-(2 * m))..(2 * m), w ^ n) := by
      simp_rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
      rw [ii_finset_sum fun n _ =>
        ((continuous_pow n).const_mul _).intervalIntegrable _ _, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by rw [intervalIntegral.integral_const_mul]; ring
    simp_rw [hL, hR]
    have hsum_t : ∀ s : Finset ℕ,
        Tendsto (fun j : ℕ => ∑ n ∈ s, P.coeff n * av (2 * j + 1) β 0
            (fun σ => (2 : ℝ) ^ (-(numCyc σ : ℤ)) * ∑ c : cycRep σ → Bool, colorMag σ c ^ n))
          atTop (nhds (∑ n ∈ s, P.coeff n * ((2 * (2 * m))⁻¹ * ∫ w in (-(2 * m))..(2 * m), w ^ n))) := by
      intro s; induction s using Finset.induction with
      | empty => simpa only [Finset.sum_empty] using (tendsto_const_nhds (x := (0 : ℝ)))
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((colorMag_moments_tendsto hβ hm hm_pos hsat a).const_mul _).add ih
    exact hsum_t P.support
  obtain ⟨j₀, hj₀⟩ := Metric.tendsto_atTop.mp hP_tend (ε / 2) (by linarith)
  refine ⟨j₀, fun j hj => ?_⟩
  rw [Real.dist_eq]
  have h1 : |av (2 * j + 1) β 0 (fun σ => (2 : ℝ) ^ (-(numCyc σ : ℤ)) * ∑ s : cycRep σ → Bool, g (colorMag σ s)) -
      av (2 * j + 1) β 0 (fun σ => (2 : ℝ) ^ (-(numCyc σ : ℤ)) * ∑ s : cycRep σ → Bool, P.eval (colorMag σ s))| ≤
      ε / 4 := by
    rw [av_eq_sum_prob, av_eq_sum_prob, ← Finset.sum_sub_distrib]
    calc |∑ σ, _| ≤ ∑ σ, prob (2 * j + 1) β σ *
          ((2 : ℝ) ^ (-(numCyc σ : ℤ)) * ∑ s : cycRep σ → Bool, |P.eval (colorMag σ s) - g (colorMag σ s)|) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => by
            rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_mul,
              abs_of_nonneg (prob_nonneg hβ.le σ), abs_of_nonneg (by positivity)]
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (prob_nonneg hβ.le σ)
            exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => by rw [abs_sub_comm]))
      _ ≤ ∑ σ, prob (2 * j + 1) β σ * (ε / 4) := Finset.sum_le_sum fun σ _ =>
          mul_le_mul_of_nonneg_left (by
            have hc : (Fintype.card (cycRep σ → Bool) : ℝ) = (2 : ℝ) ^ numCyc σ := by
              rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
              unfold numCyc; push_cast; congr 1
            calc (2 : ℝ) ^ (-(numCyc σ : ℤ)) * ∑ s, |P.eval (colorMag σ s) - g (colorMag σ s)|
                ≤ (2 : ℝ) ^ (-(numCyc σ : ℤ)) * ∑ _s : cycRep σ → Bool, (ε / 4) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => (hP _ (colorMag_mem_Icc σ s)).le) (by positivity)
              _ = ε / 4 := by
                  rw [Finset.sum_const, card_univ, nsmul_eq_mul, hc, r_zpow_neg, zpow_natCast]
                  field_simp) (prob_nonneg hβ.le σ)
      _ = ε / 4 := by rw [← Finset.sum_mul, prob_sum_one hβ.le, one_mul]
  have h2 : |((2 * (2 * m))⁻¹ * ∫ w in (-(2 * m))..(2 * m), P.eval w) -
      ((2 * (2 * m))⁻¹ * ∫ w in (-(2 * m))..(2 * m), g w)| ≤ ε / 4 := by
    rw [← mul_sub, ← intervalIntegral.integral_sub (P.continuous.intervalIntegrable _ _)
      ((hg.mono (Set.Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable_of_Icc (by linarith)),
      abs_mul, abs_of_nonneg (by positivity)]
    calc (2 * (2 * m))⁻¹ * |∫ w in (-(2 * m))..(2 * m), (P.eval w - g w)|
        ≤ (2 * (2 * m))⁻¹ * ∫ w in (-(2 * m))..(2 * m), |P.eval w - g w| :=
          mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs (by linarith)) (by positivity)
      _ ≤ (2 * (2 * m))⁻¹ * ∫ _w in (-(2 * m))..(2 * m), (ε / 4) :=
          mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by linarith)
            (((P.continuous.continuousOn.sub hg).abs.mono (Set.Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable_of_Icc (by linarith))
            intervalIntegrable_const fun w hw => (hP w ⟨by linarith [hw.1], by linarith [hw.2]⟩).le) (by positivity)
      _ = ε / 4 := by simp [smul_eq_mul]; field_simp; ring
  have h3 := hj₀ j hj; rw [Real.dist_eq] at h3
  set A := av (2 * j + 1) β 0 (fun σ => (2 : ℝ) ^ (-(numCyc σ : ℤ)) * ∑ s, g (colorMag σ s))
  set B := av (2 * j + 1) β 0 (fun σ => (2 : ℝ) ^ (-(numCyc σ : ℤ)) * ∑ s, P.eval (colorMag σ s))
  set D := (2 * (2 * m))⁻¹ * ∫ w in (-(2 * m))..(2 * m), P.eval w
  set C := (2 * (2 * m))⁻¹ * ∫ w in (-(2 * m))..(2 * m), g w
  have htri1 := abs_add_le (A - B) (B - C)
  have htri2 := abs_add_le (B - D) (D - C)
  rw [show (A - B) + (B - C) = A - C by ring] at htri1
  rw [show (B - D) + (D - C) = B - C by ring] at htri2
  linarith [h1, h2, h3, htri1, htri2]

end RotationAndColor

end FerroODCM
end

