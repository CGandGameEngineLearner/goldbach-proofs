import Conjectures.EdgePublic.FerroOrderedDistinctCycleMoments.SymProj
import Conjectures.EdgePublic.FerroOrderedDistinctCycleMoments.BlockSpin6

/-
Complex Pauli coherent states, Beta-integral identity for the k-site
symmetrizer, operator-norm approximation by a polynomial in Lsq, and
L^2 concentration of one- and two-block symmetrizers.
Adapted from EDGE-Public (quantum-ferromagnets-cycles-diffusion V01, commit
966754083afb10833d85582cd4d2590ecd8db476).
-/

noncomputable section
namespace FerroODCM

open Equiv Equiv.Perm Finset Function Matrix Filter Topology MeasureTheory intervalIntegral
open scoped Classical BigOperators Matrix

section OpNorm

/-- Elementary L2 operator-norm bound `‖A‖_op ≤ C` on complex matrices. -/
def opLe {m : Type*} [Fintype m] (A : Matrix m m ℂ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ v : m → ℂ, ∑ i, ‖A.mulVec v i‖ ^ 2 ≤ C ^ 2 * ∑ i, ‖v i‖ ^ 2

lemma opLe_mono {m : Type*} [Fintype m] {A : Matrix m m ℂ} {C D : ℝ}
    (h : opLe A C) (hCD : C ≤ D) : opLe A D :=
  ⟨h.1.trans hCD, fun v => (h.2 v).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h.1 hCD 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩

lemma opLe_zero {m : Type*} [Fintype m] : opLe (0 : Matrix m m ℂ) 0 :=
  ⟨le_rfl, fun v => by simp⟩

lemma opLe_one {m : Type*} [Fintype m] [DecidableEq m] : opLe (1 : Matrix m m ℂ) 1 :=
  ⟨by norm_num, fun v => by simp⟩

lemma opLe_smul {m : Type*} [Fintype m] {A : Matrix m m ℂ} {C : ℝ} (c : ℂ) (h : opLe A C) :
    opLe (c • A) (‖c‖ * C) := by
  refine ⟨mul_nonneg (norm_nonneg c) h.1, fun v => ?_⟩
  have he : ∀ i, (c • A).mulVec v i = c * A.mulVec v i := fun i => by
    simp [Matrix.smul_mulVec]
  simp_rw [he, norm_mul, mul_pow, ← Finset.mul_sum]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.2 v) (sq_nonneg _)

lemma opLe_mul {m : Type*} [Fintype m] {A B : Matrix m m ℂ} {C D : ℝ}
    (hA : opLe A C) (hB : opLe B D) : opLe (A * B) (C * D) := by
  refine ⟨mul_nonneg hA.1 hB.1, fun v => ?_⟩
  rw [← Matrix.mulVec_mulVec]
  calc ∑ i, ‖A.mulVec (B.mulVec v) i‖ ^ 2
      ≤ C ^ 2 * ∑ i, ‖B.mulVec v i‖ ^ 2 := hA.2 (B.mulVec v)
    _ ≤ C ^ 2 * (D ^ 2 * ∑ i, ‖v i‖ ^ 2) := mul_le_mul_of_nonneg_left (hB.2 v) (sq_nonneg _)
    _ = (C * D) ^ 2 * ∑ i, ‖v i‖ ^ 2 := by ring

lemma opLe_add {m : Type*} [Fintype m] {A B : Matrix m m ℂ} {C D : ℝ}
    (hA : opLe A C) (hB : opLe B D) : opLe (A + B) (C + D) := by
  refine ⟨add_nonneg hA.1 hB.1, fun v => ?_⟩
  set x := fun i => ‖A.mulVec v i‖
  set y := fun i => ‖B.mulVec v i‖
  have htri : ∑ i, ‖(A + B).mulVec v i‖ ^ 2 ≤ ∑ i, (x i + y i) ^ 2 :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (by
      rw [Matrix.add_mulVec, Pi.add_apply]; exact norm_add_le _ _) 2
  have hcs : (∑ i, x i * y i) ^ 2 ≤ (∑ i, x i ^ 2) * (∑ i, y i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq univ x y
  have hxy : ∑ i, x i * y i ≤ Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ i, y i ^ 2) := by
    have hx : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hy : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact le_of_sq_le_sq (by rwa [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy]) (by positivity)
  set S := ∑ i, ‖v i‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : Real.sqrt (∑ i, x i ^ 2) ≤ C * Real.sqrt S :=
    Real.sqrt_le_iff.mpr ⟨mul_nonneg hA.1 (Real.sqrt_nonneg _), by
      rw [mul_pow, Real.sq_sqrt hS]; exact hA.2 v⟩
  have h2 : Real.sqrt (∑ i, y i ^ 2) ≤ D * Real.sqrt S :=
    Real.sqrt_le_iff.mpr ⟨mul_nonneg hB.1 (Real.sqrt_nonneg _), by
      rw [mul_pow, Real.sq_sqrt hS]; exact hB.2 v⟩
  have hexp : ∑ i, (x i + y i) ^ 2 = (∑ i, x i ^ 2) + 2 * (∑ i, x i * y i) + (∑ i, y i ^ 2) := by
    have hpt : ∀ i, (x i + y i) ^ 2 = x i ^ 2 + 2 * (x i * y i) + y i ^ 2 := fun i => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc ∑ i, ‖(A + B).mulVec v i‖ ^ 2
      ≤ (∑ i, x i ^ 2) + 2 * (∑ i, x i * y i) + (∑ i, y i ^ 2) := htri.trans_eq hexp
    _ ≤ C ^ 2 * S + 2 * ((C * Real.sqrt S) * (D * Real.sqrt S)) + D ^ 2 * S := by
        have hm := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (mul_nonneg hA.1 (Real.sqrt_nonneg _))
        linarith [hA.2 v, hB.2 v, hxy.trans hm]
    _ = (C + D) ^ 2 * S := by
        have : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS
        nlinarith

lemma opLe_sub {m : Type*} [Fintype m] {A B : Matrix m m ℂ} {C D : ℝ}
    (hA : opLe A C) (hB : opLe B D) : opLe (A - B) (C + D) := by
  rw [sub_eq_add_neg, show -B = (-1 : ℂ) • B by simp]
  exact opLe_add hA (by simpa using opLe_smul (-1 : ℂ) hB)

lemma opLe_sum {m ι : Type*} [Fintype m] (s : Finset ι) (f : ι → Matrix m m ℂ) (C : ι → ℝ)
    (h : ∀ i ∈ s, opLe (f i) (C i)) : opLe (∑ i ∈ s, f i) (∑ i ∈ s, C i) := by
  induction s using Finset.induction_on with
  | empty => simpa using opLe_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact opLe_add (h a (mem_insert_self a s)) (ih fun i hi => h i (mem_insert_of_mem hi))

lemma opLe_pow {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ} {C : ℝ}
    (h : opLe A C) (k : ℕ) : opLe (A ^ k) (C ^ k) := by
  induction k with
  | zero => simpa using opLe_one
  | succ k ih => rw [pow_succ, pow_succ]; exact opLe_mul ih h

lemma opLe_list_prod {m : Type*} [Fintype m] [DecidableEq m] (xs : List (Matrix m m ℂ))
    (h : ∀ A ∈ xs, opLe A 1) : opLe xs.prod 1 := by
  induction xs with
  | nil => simpa using opLe_one
  | cons A xs ih =>
    simp only [List.prod_cons]
    simpa using opLe_mul (h A List.mem_cons_self) (ih fun B hB => h B (List.mem_cons_of_mem _ hB))

lemma opLe_real_permMat {X : Type*} [Fintype X] [DecidableEq X] (σ : Perm X) :
    opLe ((permMat σ).map Complex.ofReal) 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  let e : (X → Bool) ≃ (X → Bool) :=
    { toFun := fun w => w ∘ σ.symm, invFun := fun w => w ∘ σ
      left_inv := fun w => funext fun x => by simp
      right_inv := fun w => funext fun x => by simp }
  have hm : ∀ w, ((permMat σ).map Complex.ofReal).mulVec v w = v (w ∘ σ) := fun w => by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, permMat]
    rw [Finset.sum_eq_single (w ∘ σ)]
    · simp
    · intro u _ hne; simp [hne.symm]
    · intro hn; exact (hn (mem_univ _)).elim
  simp_rw [hm]
  exact (e.symm.sum_comp (fun w => ‖v w‖ ^ 2)).le.trans_eq (by ring)

lemma opLe_of_proj_herm {m : Type*} [Fintype m] (P : Matrix m m ℂ)
    (hH : Pᴴ = P) (hP : P * P = P) : opLe P 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  have h1 : (∑ i, ‖P.mulVec v i‖ ^ 2 : ℝ) = (star v ⬝ᵥ P.mulVec v).re := by
    have hEq : star (P.mulVec v) ⬝ᵥ P.mulVec v = star v ⬝ᵥ P.mulVec v := by
      rw [Matrix.star_mulVec, hH, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hP]
      simp [Matrix.dotProduct_mulVec]
    have hL : (star (P.mulVec v) ⬝ᵥ P.mulVec v).re = ∑ i, ‖P.mulVec v i‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [← hL, hEq]
  have hcs : (star v ⬝ᵥ P.mulVec v).re ≤
      Real.sqrt (∑ i, ‖v i‖ ^ 2) * Real.sqrt (∑ i, ‖P.mulVec v i‖ ^ 2) := by
    calc (star v ⬝ᵥ P.mulVec v).re
        ≤ ‖star v ⬝ᵥ P.mulVec v‖ := Complex.re_le_norm _
      _ ≤ ∑ i, ‖star (v i) * P.mulVec v i‖ := norm_sum_le _ _
      _ = ∑ i, ‖v i‖ * ‖P.mulVec v i‖ := Finset.sum_congr rfl fun i _ => by simp
      _ ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) * Real.sqrt (∑ i, ‖P.mulVec v i‖ ^ 2) := by
          have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => ‖v i‖) (fun i => ‖P.mulVec v i‖)
          exact le_of_sq_le_sq (by rwa [mul_pow,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]) (by positivity)
  set a := Real.sqrt (∑ i, ‖P.mulVec v i‖ ^ 2)
  set b := Real.sqrt (∑ i, ‖v i‖ ^ 2)
  have ha : a ^ 2 = ∑ i, ‖P.mulVec v i‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hb : b ^ 2 = ∑ i, ‖v i‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hab : a ^ 2 ≤ b * a := by rw [ha, h1]; exact hcs
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hle : a ≤ b := by by_contra h; push Not at h; nlinarith
  rw [one_pow, one_mul, ← ha, ← hb]
  nlinarith

lemma cont_sum {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (h : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma opLe_integral {m : Type*} [Fintype m] {a b C : ℝ} (hab : a ≤ b)
    (f : ℝ → Matrix m m ℂ) (hf : Continuous f) (hbd : ∀ x ∈ Set.Icc a b, opLe (f x) C) :
    opLe (Matrix.of fun i j => ∫ x in a..b, f x i j) ((b - a) * C) := by
  have hC : 0 ≤ C := (hbd a ⟨le_rfl, hab⟩).1
  refine ⟨mul_nonneg (by linarith) hC, fun v => ?_⟩
  have hvec : ∀ i, (Matrix.of fun i j => ∫ x in a..b, f x i j).mulVec v i =
      ∫ x in a..b, (f x).mulVec v i := fun i => by
    change ∑ j, (∫ x in a..b, f x i j) * v j = ∫ x in a..b, ∑ j, f x i j * v j
    simp_rw [← intervalIntegral.integral_mul_const]
    exact (ii_finset_sum fun j _ =>
      ((continuous_apply j).comp ((continuous_apply i).comp hf) |>.mul_const _).intervalIntegrable _ _).symm
  have hnorm_le : ∑ i, ‖∫ x in a..b, (f x).mulVec v i‖ ^ 2 ≤
      (b - a) * ∫ x in a..b, ∑ i, ‖(f x).mulVec v i‖ ^ 2 := by
    have hpt : ∀ i, ‖∫ x in a..b, (f x).mulVec v i‖ ^ 2 ≤
        (b - a) * ∫ x in a..b, ‖(f x).mulVec v i‖ ^ 2 := fun i => by
      have hc : Continuous (fun x => ‖(f x).mulVec v i‖) :=
        (cont_sum _ _ fun j _ =>
          ((continuous_apply j).comp ((continuous_apply i).comp hf)).mul_const _).norm
      have h1 : ‖∫ x in a..b, (f x).mulVec v i‖ ≤ ∫ x in a..b, ‖(f x).mulVec v i‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
      have h2 : (∫ x in a..b, ‖(f x).mulVec v i‖) ^ 2 ≤
          (b - a) * ∫ x in a..b, ‖(f x).mulVec v i‖ ^ 2 := by
        have hba : 0 ≤ b - a := by linarith
        by_cases h0 : b - a = 0
        · have hab' : a = b := by linarith
          subst hab'; simp
        · have hbp : 0 < b - a := lt_of_le_of_ne hba (Ne.symm h0)
          set μ := (b - a)⁻¹ * ∫ x in a..b, ‖(f x).mulVec v i‖
          have hnn : 0 ≤ ∫ x in a..b, (‖(f x).mulVec v i‖ - μ) ^ 2 :=
            intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg _
          have hexp : ∫ x in a..b, (‖(f x).mulVec v i‖ - μ) ^ 2 =
              (∫ x in a..b, ‖(f x).mulVec v i‖ ^ 2) - 2 * μ * (∫ x in a..b, ‖(f x).mulVec v i‖) +
              μ ^ 2 * (b - a) := by
            have hfn : (fun x => (‖(f x).mulVec v i‖ - μ) ^ 2) =
                fun x => (‖(f x).mulVec v i‖ ^ 2 - 2 * μ * ‖(f x).mulVec v i‖) + μ ^ 2 := by
              funext x; ring
            have hia : IntervalIntegrable (fun x => ‖(f x).mulVec v i‖ ^ 2) volume a b :=
              (hc.pow 2).intervalIntegrable a b
            have hib : IntervalIntegrable (fun x => 2 * μ * ‖(f x).mulVec v i‖) volume a b :=
              (hc.const_mul (2 * μ)).intervalIntegrable a b
            rw [hfn, intervalIntegral.integral_add (hia.sub hib) intervalIntegrable_const,
              intervalIntegral.integral_sub hia hib,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
            ring
          rw [hexp] at hnn
          dsimp only [μ] at hnn
          have := mul_le_mul_of_nonneg_left hnn hbp.le
          field_simp at this; nlinarith
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    calc ∑ i, ‖∫ x in a..b, (f x).mulVec v i‖ ^ 2
        ≤ ∑ i, (b - a) * ∫ x in a..b, ‖(f x).mulVec v i‖ ^ 2 := Finset.sum_le_sum fun i _ => hpt i
      _ = (b - a) * ∫ x in a..b, ∑ i, ‖(f x).mulVec v i‖ ^ 2 := by
          rw [← Finset.mul_sum]; congr 1
          exact (ii_finset_sum fun i _ =>
            ((cont_sum _ _ fun j _ =>
              ((continuous_apply j).comp ((continuous_apply i).comp hf)).mul_const _).norm.pow 2).intervalIntegrable a b).symm
  have hint_le : ∫ x in a..b, ∑ i, ‖(f x).mulVec v i‖ ^ 2 ≤
      (b - a) * (C ^ 2 * ∑ i, ‖v i‖ ^ 2) := by
    calc ∫ x in a..b, ∑ i, ‖(f x).mulVec v i‖ ^ 2
        ≤ ∫ _x in a..b, (C ^ 2 * ∑ i, ‖v i‖ ^ 2) :=
          intervalIntegral.integral_mono_on hab
            ((cont_sum _ _ fun i _ =>
              (cont_sum _ _ fun j _ =>
                ((continuous_apply j).comp ((continuous_apply i).comp hf)).mul_const _).norm.pow 2).intervalIntegrable a b)
            intervalIntegrable_const (fun x hx => (hbd x hx).2 v)
      _ = (b - a) * (C ^ 2 * ∑ i, ‖v i‖ ^ 2) := by rw [intervalIntegral.integral_const, smul_eq_mul]
  simp_rw [hvec]
  calc ∑ i, ‖∫ x in a..b, (f x).mulVec v i‖ ^ 2
      ≤ (b - a) * ∫ x in a..b, ∑ i, ‖(f x).mulVec v i‖ ^ 2 := hnorm_le
    _ ≤ (b - a) * ((b - a) * (C ^ 2 * ∑ i, ‖v i‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hint_le (by linarith)
    _ = ((b - a) * C) ^ 2 * ∑ i, ‖v i‖ ^ 2 := by ring

lemma opLe_trace_rho_le {m : Type*} [Fintype m] [DecidableEq m]
    (ρ : Matrix m m ℝ) (hρ : ρ.IsHermitian) (hnn : ∀ i, 0 ≤ hρ.eigenvalues i) (htr : ρ.trace = 1)
    {A : Matrix m m ℝ} {C : ℝ} (hA : opLe (A.map Complex.ofReal) C) :
    (ρ * (Aᵀ * A)).trace ≤ C ^ 2 := by
  have hρ_eq : ∀ u v : m, ρ u v = ∑ k : m, hρ.eigenvalues k *
      (hρ.eigenvectorBasis k u) * (hρ.eigenvectorBasis k v) := by
    intro u v
    have hsp := hρ.spectral_theorem
    have := congrFun (congrFun hsp u) v
    simp only [Matrix.mul_apply, Unitary.conjStarAlgAut_apply, Matrix.diagonal_apply,
      Matrix.star_apply, star_trivial] at this
    rw [this]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k (fun j _ hne => by simp [hne.symm]) (fun hn => (hn (mem_univ k)).elim)]
    simp only [ite_true]
    have h1 : (hρ.eigenvectorUnitary : Matrix m m ℝ) u k = hρ.eigenvectorBasis k u := rfl
    have h2 : (hρ.eigenvectorUnitary : Matrix m m ℝ) v k = hρ.eigenvectorBasis k v := rfl
    rw [h1, h2]; change (hρ.eigenvectorBasis k u) * (hρ.eigenvalues k) * (hρ.eigenvectorBasis k v) = _; ring
  have htr_eq : (ρ * (Aᵀ * A)).trace =
      ∑ k : m, hρ.eigenvalues k * ∑ i : m, (A.mulVec (⇑(hρ.eigenvectorBasis k)) i) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, hρ_eq,
      Matrix.mulVec, dotProduct]
    calc ∑ u, ∑ v, (∑ k, hρ.eigenvalues k * hρ.eigenvectorBasis k u * hρ.eigenvectorBasis k v) *
          (∑ i, A i v * A i u)
        = ∑ k, hρ.eigenvalues k * ∑ i, (∑ u, A i u * hρ.eigenvectorBasis k u) *
            (∑ v, A i v * hρ.eigenvectorBasis k v) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]; conv_lhs => arg 2; ext v; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext v; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      _ = _ := by refine Finset.sum_congr rfl fun k _ => congrArg _ (Finset.sum_congr rfl fun i _ => ?_); rw [sq]
  rw [htr_eq]
  calc ∑ k : m, hρ.eigenvalues k * ∑ i : m, (A.mulVec (⇑(hρ.eigenvectorBasis k)) i) ^ 2
      ≤ ∑ k : m, hρ.eigenvalues k * C ^ 2 := Finset.sum_le_sum fun k _ => by
        refine mul_le_mul_of_nonneg_left ?_ (hnn k)
        let vc : m → ℂ := fun j => ((hρ.eigenvectorBasis k j : ℝ) : ℂ)
        have hv1 : ∑ j : m, ‖vc j‖ ^ 2 = 1 := by
          have hnorm : ‖hρ.eigenvectorBasis k‖ ^ 2 = 1 := by
            rw [hρ.eigenvectorBasis.orthonormal.1 k]; norm_num
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hnorm
          simpa [vc, Complex.norm_real] using hnorm
        have hbd := hA.2 vc
        rw [hv1, mul_one] at hbd
        have hL : ∑ i : m, ‖(A.map Complex.ofReal).mulVec vc i‖ ^ 2 =
            ∑ i : m, (A.mulVec (⇑(hρ.eigenvectorBasis k)) i) ^ 2 :=
          Finset.sum_congr rfl fun i _ => by
            have : (A.map Complex.ofReal).mulVec vc i = ((A.mulVec (⇑(hρ.eigenvectorBasis k)) i : ℝ) : ℂ) := by
              simp [Matrix.mulVec, dotProduct, vc]
            rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        linarith
    _ = C ^ 2 := by
        rw [← Finset.sum_mul]
        have := matFun_trace ρ hρ id; rw [matFun_id, htr] at this
        change (∑ i, id (hρ.eigenvalues i)) * C ^ 2 = C ^ 2
        rw [← this, one_mul]

end OpNorm

section PauliCoherent

def pauli : Fin 3 → Matrix Bool Bool ℂ
  | 0 => fun w v => if w = v then 0 else 1
  | 1 => fun w v => if w = v then 0 else if w then -Complex.I else Complex.I
  | 2 => fun w v => if w = v then (if w then 1 else -1) else 0

lemma pauli_herm (a : Fin 3) : (pauli a)ᴴ = pauli a := by
  ext w v; rw [Matrix.conjTranspose_apply]
  fin_cases a <;> cases w <;> cases v <;> simp [pauli]

lemma pauli_sq (a : Fin 3) : pauli a * pauli a = 1 := by
  ext w v; rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_bool]
  fin_cases a <;> cases w <;> cases v <;> simp [pauli]

lemma pauli_opLe (a : Fin 3) : opLe (pauli a) 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  fin_cases a <;> simp [Matrix.mulVec, dotProduct, pauli] <;> ring_nf <;> linarith

lemma pauli_comm_opLe (a b : Fin 3) : opLe (pauli a * pauli b - pauli b * pauli a) 2 := by
  have h := opLe_sub (by simpa using opLe_mul (pauli_opLe a) (pauli_opLe b))
    (by simpa using opLe_mul (pauli_opLe b) (pauli_opLe a))
  norm_num at h; exact h

def pauliSite {X : Type*} [DecidableEq X] (x : X) (a : Fin 3) : Matrix (X → Bool) (X → Bool) ℂ :=
  fun w v => if ∀ y, y ≠ x → w y = v y then pauli a (w x) (v x) else 0

lemma pauliSite_opLe {X : Type*} [Fintype X] [DecidableEq X] (x : X) (a : Fin 3) :
    opLe (pauliSite x a) 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  let e : (X → Bool) ≃ Bool × ({y : X // y ≠ x} → Bool) := {
    toFun := fun w => (w x, fun y => w y.1)
    invFun := fun ⟨b, r⟩ y => if h : y = x then b else r ⟨y, h⟩
    left_inv := fun w => by funext y; by_cases h : y = x <;> simp [h]
    right_inv := fun ⟨b, r⟩ => Prod.ext (by simp) (funext fun ⟨y, h⟩ => by simp [h])
  }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  conv_rhs => rw [one_pow, one_mul, ← e.symm.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun r _ => ?_
  have hm : ∀ b : Bool, (pauliSite x a).mulVec v (e.symm (b, r)) =
      (pauli a).mulVec (fun c => v (e.symm (c, r))) b := fun b => by
    simp only [Matrix.mulVec, dotProduct]
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single r]
    · have hc : ∀ y, y ≠ x → e.symm (b, r) y = e.symm (c, r) y := fun y hy => by
        simp [e, hy]
      dsimp only [pauliSite]
      rw [ite_eq_left hc]
      simp only [e, Equiv.coe_fn_symm_mk, dite_true]
    · intro r' _ hne
      have : ¬∀ y, y ≠ x → e.symm (b, r) y = e.symm (c, r') y := fun h =>
        hne (funext fun ⟨y, hy⟩ => by simpa [e, hy] using (h y hy).symm)
      simp [pauliSite, this]
    · intro hn; exact (hn (mem_univ r)).elim
  simp_rw [hm]
  simpa using (pauli_opLe a).2 (fun c => v (e.symm (c, r)))

lemma pauliSite_comm_of_ne {X : Type*} [Fintype X] [DecidableEq X] {x y : X} (hne : x ≠ y)
    (a b : Fin 3) :
    pauliSite x a * pauliSite y b = pauliSite y b * pauliSite x a := by
  ext w v; simp only [Matrix.mul_apply, pauliSite]
  have h1 : ∑ u : X → Bool,
      (if ∀ z, z ≠ x → w z = u z then pauli a (w x) (u x) else 0) *
      (if ∀ z, z ≠ y → u z = v z then pauli b (u y) (v y) else 0) =
      if ∀ z, z ≠ x → z ≠ y → w z = v z then pauli a (w x) (v x) * pauli b (w y) (v y) else 0 := by
    let u0 : X → Bool := fun z => if z = x then v x else w z
    rw [Finset.sum_eq_single u0]
    · have hu0_eq : ∀ z, z ≠ x → w z = u0 z := fun z hz => by simp [u0, hz]
      have hu0_x : u0 x = v x := by simp [u0]
      have hu0_y : u0 y = w y := by simp [u0, hne.symm]
      rw [ite_eq_left hu0_eq, hu0_x, hu0_y]
      have hcond : (∀ z, z ≠ y → u0 z = v z) ↔ (∀ z, z ≠ x → z ≠ y → w z = v z) := by
        constructor
        · intro h z hzx hzy; simpa [u0, hzx] using h z hzy
        · intro h z hzy; by_cases hzx : z = x
          · subst hzx; simp [u0]
          · simpa [u0, hzx] using h z hzx hzy
      by_cases hc : ∀ z, z ≠ x → z ≠ y → w z = v z
      · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
      · rw [ite_eq_right (fun h => hc (hcond.mp h)), ite_eq_right hc, mul_zero]
    · intro u _ hne_u
      by_cases hL : ∀ z, z ≠ x → w z = u z
      · by_cases hR : ∀ z, z ≠ y → u z = v z
        · exfalso; apply hne_u; funext z
          by_cases hzx : z = x
          · subst hzx; simpa [u0] using hR _ hne
          · simpa [u0, hzx] using (hL z hzx).symm
        · simp [hR]
      · simp [hL]
    · intro hn; exact (hn (mem_univ u0)).elim
  have h2 : ∑ u : X → Bool,
      (if ∀ z, z ≠ y → w z = u z then pauli b (w y) (u y) else 0) *
      (if ∀ z, z ≠ x → u z = v z then pauli a (u x) (v x) else 0) =
      if ∀ z, z ≠ y → z ≠ x → w z = v z then pauli b (w y) (v y) * pauli a (w x) (v x) else 0 := by
    let u0 : X → Bool := fun z => if z = y then v y else w z
    rw [Finset.sum_eq_single u0]
    · have hu0_eq : ∀ z, z ≠ y → w z = u0 z := fun z hz => by simp [u0, hz]
      have hu0_y : u0 y = v y := by simp [u0]
      have hu0_x : u0 x = w x := by simp [u0, hne]
      rw [ite_eq_left hu0_eq, hu0_y, hu0_x]
      have hcond : (∀ z, z ≠ x → u0 z = v z) ↔ (∀ z, z ≠ y → z ≠ x → w z = v z) := by
        constructor
        · intro h z hzy hzx; simpa [u0, hzy] using h z hzx
        · intro h z hzx; by_cases hzy : z = y
          · subst hzy; simp [u0]
          · simpa [u0, hzy] using h z hzy hzx
      by_cases hc : ∀ z, z ≠ y → z ≠ x → w z = v z
      · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
      · rw [ite_eq_right (fun h => hc (hcond.mp h)), ite_eq_right hc, mul_zero]
    · intro u _ hne_u
      by_cases hL : ∀ z, z ≠ y → w z = u z
      · by_cases hR : ∀ z, z ≠ x → u z = v z
        · exfalso; apply hne_u; funext z
          by_cases hzy : z = y
          · subst hzy; simpa [u0] using hR _ hne.symm
          · simpa [u0, hzy] using (hL z hzy).symm
        · simp [hR]
      · simp [hL]
    · intro hn; exact (hn (mem_univ u0)).elim
  trans (if ∀ z, z ≠ x → z ≠ y → w z = v z then pauli a (w x) (v x) * pauli b (w y) (v y) else 0)
  · convert h1
  · trans (if ∀ z, z ≠ y → z ≠ x → w z = v z then pauli b (w y) (v y) * pauli a (w x) (v x) else 0)
    · by_cases hc : ∀ z, z ≠ x → z ≠ y → w z = v z
      · have hc' : ∀ z, z ≠ y → z ≠ x → w z = v z := fun z hy hx => hc z hx hy
        rw [ite_eq_left hc, ite_eq_left hc', mul_comm]
      · have hc' : ¬∀ z, z ≠ y → z ≠ x → w z = v z := fun h => hc fun z hx hy => h z hy hx
        rw [ite_eq_right hc, ite_eq_right hc']
    · convert h2.symm

lemma pauliSite_mul_same {X : Type*} [Fintype X] [DecidableEq X] (x : X) (a b : Fin 3) :
    pauliSite x a * pauliSite x b =
    fun w v => if ∀ z, z ≠ x → w z = v z then (pauli a * pauli b) (w x) (v x) else 0 := by
  ext w v; simp only [Matrix.mul_apply, pauliSite]
  by_cases hc : ∀ z, z ≠ x → w z = v z
  · rw [ite_eq_left hc]
    let e : (X → Bool) ≃ Bool × ({z : X // z ≠ x} → Bool) :=
      { toFun := fun u => (u x, fun z => u z.1)
        invFun := fun ⟨c, r⟩ z => if hz : z = x then c else r ⟨z, hz⟩
        left_inv := fun u => funext fun z => by by_cases hz : z = x <;> simp [hz]
        right_inv := fun ⟨c, r⟩ => Prod.ext (by simp) (funext fun ⟨z, hz⟩ => by simp [hz]) }
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    change ∑ c : Bool, ∑ r : {z : X // z ≠ x} → Bool, _ = ∑ c : Bool, pauli a (w x) c * pauli b c (v x)
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single (fun z : {z : X // z ≠ x} => w z.1)]
    · have h1 : ∀ z, z ≠ x → w z = e.symm (c, fun z => w z.1) z := fun z hz => by simp [e, hz]
      have h2 : ∀ z, z ≠ x → e.symm (c, fun z => w z.1) z = v z := fun z hz => by
        simp [e, hz, hc z hz]
      rw [ite_eq_left h1, ite_eq_left h2]
      have hxc : e.symm (c, fun z => w z.1) x = c := by simp [e]
      rw [hxc]
    · intro r _ hne
      have : ¬∀ z, z ≠ x → w z = e.symm (c, r) z := fun h =>
        hne (funext fun ⟨z, hz⟩ => by simpa [e, hz] using (h z hz).symm)
      simp [this]
    · intro hn; exact (hn (mem_univ _)).elim
  · rw [ite_eq_right hc]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases h1 : ∀ z, z ≠ x → w z = u z
    · have h2 : ¬∀ z, z ≠ x → u z = v z := fun h2 => hc fun z hz => (h1 z hz).trans (h2 z hz)
      simp [h2]
    · simp [h1]

lemma pauliSite_dot_self_eq_swap {X : Type*} [Fintype X] [DecidableEq X] (x y : X) :
    ∑ a : Fin 3, pauliSite x a * pauliSite y a =
    (2 : ℂ) • (permMat (Equiv.swap x y)).map Complex.ofReal - 1 +
      if x = y then (2 : ℂ) • 1 else 0 := by
  by_cases hxy : x = y
  · subst hxy
    simp_rw [pauliSite_mul_same, pauli_sq]
    ext w v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.map_apply, permMat, Equiv.swap_self, Matrix.one_apply, ite_true,
      Equiv.coe_refl, Function.comp_id]
    have hL : (∑ _a : Fin 3, (if ∀ z, z ≠ x → w z = v z then (if w x = v x then (1 : ℂ) else 0) else 0)) =
        3 * (if ∀ z, z ≠ x → w z = v z then (if w x = v x then (1 : ℂ) else 0) else 0) := by
      rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    change (∑ _a : Fin 3, (if ∀ z, z ≠ x → w z = v z then (if w x = v x then (1 : ℂ) else 0) else 0)) = _
    rw [hL]
    by_cases hw : w = v
    · subst hw; simp; norm_num
    · have hne_x : (∀ z, z ≠ x → w z = v z) → w x ≠ v x := fun h hx =>
        hw (funext fun z => by by_cases hz : z = x <;> simp [hz, h, hx])
      by_cases hc : ∀ z, z ≠ x → w z = v z
      · rw [ite_eq_left hc, ite_eq_right (hne_x hc), ite_eq_right hw]; simp_all
      · rw [ite_eq_right hc, ite_eq_right hw]; simp_all
  · simp only [hxy, ite_false, add_zero]
    ext w v
    simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.map_apply, permMat, Matrix.one_apply]
    have hterm : ∀ a : Fin 3, (pauliSite x a * pauliSite y a) w v =
        if ∀ z, z ≠ x → z ≠ y → w z = v z then pauli a (w x) (v x) * pauli a (w y) (v y) else 0 := by
      intro a; simp only [Matrix.mul_apply, pauliSite]
      let u0 : X → Bool := fun z => if z = x then v x else w z
      rw [Finset.sum_eq_single u0]
      · have h1 : ∀ z, z ≠ x → w z = u0 z := fun z hz => by simp [u0, hz]
        have hux : u0 x = v x := by simp [u0]
        have huy : u0 y = w y := by simp [u0, Ne.symm hxy]
        have hcond : (∀ z, z ≠ y → u0 z = v z) ↔ (∀ z, z ≠ x → z ≠ y → w z = v z) :=
          ⟨fun h z hx hy => by simpa [u0, hx] using h z hy,
           fun h z hy => by
             by_cases hx : z = x
             · subst hx; simp [u0]
             · simpa [u0, hx] using h z hx hy⟩
        rw [ite_eq_left h1, hux, huy]
        by_cases hc : ∀ z, z ≠ x → z ≠ y → w z = v z
        · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
        · rw [ite_eq_right (fun h => hc (hcond.mp h)), ite_eq_right hc, mul_zero]
      · intro u _ hne_u
        by_cases h1 : ∀ z, z ≠ x → w z = u z
        · by_cases h2 : ∀ z, z ≠ y → u z = v z
          · exfalso; apply hne_u; funext z
            by_cases hx : z = x
            · subst hx; simpa [u0] using h2 _ hxy
            · simpa [u0, hx] using (h1 z hx).symm
          · simp [h2]
        · simp [h1]
      · intro hn; exact (hn (mem_univ u0)).elim
    simp_rw [hterm]
    by_cases hc : ∀ z, z ≠ x → z ≠ y → w z = v z
    · simp only [Fin.sum_univ_three, ite_eq_left hc]
      have hsw : w ∘ Equiv.swap x y = v ↔ w x = v y ∧ w y = v x := by
        constructor
        · intro h; exact ⟨by simpa using congrFun h y, by simpa using congrFun h x⟩
        · rintro ⟨h1, h2⟩; funext z
          by_cases hx : z = x
          · subst hx; simpa using h2
          · by_cases hy : z = y
            · subst hy; simpa using h1
            · simpa [Equiv.swap_apply_of_ne_of_ne hx hy] using hc z hx hy
      have heq : w = v ↔ w x = v x ∧ w y = v y := by
        constructor
        · intro h; subst h; exact ⟨rfl, rfl⟩
        · rintro ⟨h1, h2⟩; funext z
          by_cases hx : z = x
          · subst hx; exact h1
          · by_cases hy : z = y
            · subst hy; exact h2
            · exact hc z hx hy
      simp only [hsw, heq]
      cases hwx : w x <;> cases hvx : v x <;> cases hwy : w y <;> cases hvy : v y <;>
        simp [pauli] <;> norm_num
    · have hsw : w ∘ Equiv.swap x y ≠ v := fun h => hc fun z hx hy => by
        simpa [Equiv.swap_apply_of_ne_of_ne hx hy] using congrFun h z
      have heq : w ≠ v := fun h => hc fun z _ _ => by rw [h]
      simp [hc, hsw, heq]

def siteA {X : Type*} [Fintype X] [DecidableEq X] (B : Finset X) (a : Fin 3) :
    Matrix (X → Bool) (X → Bool) ℂ :=
  ((B.card : ℝ) : ℂ)⁻¹ • ∑ x ∈ B, pauliSite x a

lemma siteA_opLe {X : Type*} [Fintype X] [DecidableEq X] (B : Finset X) (hB : 0 < B.card) (a : Fin 3) :
    opLe (siteA B a) 1 := by
  have hs := opLe_sum B (fun x => pauliSite x a) (fun _ => 1) (fun x _ => pauliSite_opLe x a)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  have h := opLe_smul (((B.card : ℝ) : ℂ)⁻¹) hs
  have hc : ‖((B.card : ℝ) : ℂ)⁻¹‖ * (B.card : ℝ) = 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact inv_mul_cancel₀ (by exact_mod_cast hB.ne')
  rwa [hc] at h

lemma siteA_comm_opLe {X : Type*} [Fintype X] [DecidableEq X] (B : Finset X) (hB : 0 < B.card)
    (a b : Fin 3) :
    opLe (siteA B a * siteA B b - siteA B b * siteA B a) (2 / (B.card : ℝ)) := by
  have heq : siteA B a * siteA B b - siteA B b * siteA B a =
      (((B.card : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ •
        ∑ x ∈ B, (pauliSite x a * pauliSite x b - pauliSite x b * pauliSite x a) := by
    unfold siteA
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      ← smul_sub, Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := B) (t := B) (f := fun x y => pauliSite x b * pauliSite y a)]
    rw [← Finset.sum_sub_distrib]
    congr 1
    · push_cast; ring
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single x]
      · intro y _ hne; rw [pauliSite_comm_of_ne hne.symm a b, sub_self]
      · intro hn; exact (hn hx).elim
  rw [heq]
  have hterm : ∀ x ∈ B, opLe (pauliSite x a * pauliSite x b - pauliSite x b * pauliSite x a) 2 := by
    intro x _
    have h := opLe_sub (by simpa using opLe_mul (pauliSite_opLe x a) (pauliSite_opLe x b))
      (by simpa using opLe_mul (pauliSite_opLe x b) (pauliSite_opLe x a))
    norm_num at h; exact h
  have hs := opLe_sum B _ (fun _ => 2) hterm
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  have h := opLe_smul (((B.card : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ hs
  have hval : ‖(((B.card : ℝ) ^ 2 : ℝ) : ℂ)⁻¹‖ * ((B.card : ℝ) * 2) = 2 / (B.card : ℝ) := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
    field_simp
  rwa [hval] at h

lemma siteA_sq_sum_eq_Lsq {X : Type*} [Fintype X] [DecidableEq X] :
    (∑ a : Fin 3, siteA (univ : Finset X) a * siteA (univ : Finset X) a) =
    (((4 / (Fintype.card X : ℝ) ^ 2 : ℝ) : ℂ)) • (Lsq X).map Complex.ofReal := by
  have he : ∑ a : Fin 3, siteA (univ : Finset X) a * siteA (univ : Finset X) a =
      (((Fintype.card X : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ •
        ∑ x : X, ∑ y : X, ∑ a : Fin 3, pauliSite x a * pauliSite y a := by
    unfold siteA
    simp_rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, card_univ, Finset.sum_mul, Finset.mul_sum,
      ← Finset.smul_sum]
    congr 1
    · push_cast; ring
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [he]
  simp_rw [pauliSite_dot_self_eq_swap, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, card_univ, nsmul_eq_mul, ← Finset.smul_sum, Finset.sum_ite_eq,
    mem_univ, ite_true, Finset.sum_const, card_univ, nsmul_eq_mul]
  rw [Lsq_eq_casimir]
  ext w v
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.natCast_apply, Matrix.one_apply, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_sum]
  by_cases h0 : (Fintype.card X : ℂ) = 0
  · simp [h0]
  · by_cases hwv : w = v <;> simp [hwv] <;> field_simp <;> ring

def M_single (n : Fin 3 → ℝ) : Matrix Bool Bool ℂ :=
  (1 / 2 : ℂ) • (1 + ∑ a : Fin 3, (n a : ℂ) • pauli a)

lemma M_single_entries (z θ : ℝ) :
    let M := M_single (nVec z θ)
    M true true = ((1 + z) / 2 : ℝ) ∧
    M false false = ((1 - z) / 2 : ℝ) ∧
    M true false = ((Real.sqrt (1 - z ^ 2) / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) ∧
    M false true = ((Real.sqrt (1 - z ^ 2) / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
  intro M
  have hexp_p : Complex.exp (Complex.I * (θ : ℂ)) = Real.cos θ + Real.sin θ * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hexp_m : Complex.exp (-Complex.I * (θ : ℂ)) = Real.cos θ - Real.sin θ * Complex.I := by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]; push_cast; ring
  have heval : ∀ w v : Bool, M w v = (1 / 2 : ℂ) * ((if w = v then 1 else 0) +
      ((Real.sqrt (1 - z ^ 2) * Real.cos θ : ℝ) : ℂ) * pauli 0 w v +
      ((Real.sqrt (1 - z ^ 2) * Real.sin θ : ℝ) : ℂ) * pauli 1 w v +
      (z : ℂ) * pauli 2 w v) := fun w v => by
    dsimp only [M, M_single]
    change (1 / 2 : ℂ) * ((1 : Matrix Bool Bool ℂ) w v +
      ∑ a : Fin 3, (nVec z θ a : ℂ) * pauli a w v) = _
    rw [Matrix.one_apply, Fin.sum_univ_three]
    dsimp only [nVec]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heval]; simp only [pauli, ite_true]; push_cast; ring
  · rw [heval]; simp only [pauli, ite_true]; push_cast; ring
  · rw [heval, hexp_m]; simp only [pauli, ite_false, Bool.true_eq_false]; push_cast; ring
  · rw [heval, hexp_p]; simp only [pauli, ite_false, Bool.false_eq_true]; push_cast; ring

lemma M_single_opLe {z θ : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) : opLe (M_single (nVec z θ)) 1 := by
  refine opLe_of_proj_herm _ ?_ ?_
  · ext w v
    obtain ⟨h1, h2, h3, h4⟩ := M_single_entries z θ
    cases w <;> cases v <;> simp [Matrix.conjTranspose_apply, h1, h2, h3, h4,
      ← Complex.exp_conj] <;> ring_nf
  · ext w v
    obtain ⟨h1, h2, h3, h4⟩ := M_single_entries z θ
    have hsq : Real.sqrt (1 - z ^ 2) * Real.sqrt (1 - z ^ 2) = 1 - z ^ 2 :=
      Real.mul_self_sqrt (by nlinarith [hz.1, hz.2])
    have he1 : Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    have he2 : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) = 1 := by
      rw [mul_comm, he1]
    have hsqC : ((Real.sqrt (1 - z ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (z : ℂ) ^ 2 := by
      rw [sq]; exact_mod_cast hsq
    cases w <;> cases v <;> simp [Matrix.mul_apply, h1, h2, h3, h4]
    · calc ((Real.sqrt (1 - z ^ 2) : ℝ) : ℂ) / 2 * Complex.exp (Complex.I * (θ : ℂ)) *
              (((Real.sqrt (1 - z ^ 2) : ℝ) : ℂ) / 2 * Complex.exp (-(Complex.I * (θ : ℂ)))) +
            (1 - (z : ℂ)) / 2 * ((1 - (z : ℂ)) / 2)
          = (1 - (z : ℂ)) ^ 2 / 4 + (((Real.sqrt (1 - z ^ 2) : ℝ) : ℂ) ^ 2 / 4) *
              (Complex.exp (-(Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ))) := by ring
        _ = (1 - (z : ℂ)) ^ 2 / 4 + (1 - (z : ℂ) ^ 2) / 4 * 1 := by
            rw [hsqC, show -(Complex.I * (θ : ℂ)) = -Complex.I * (θ : ℂ) by ring, he1]
        _ = (1 - (z : ℂ)) / 2 := by ring
    · ring
    · ring
    · calc (1 + (z : ℂ)) / 2 * ((1 + (z : ℂ)) / 2) +
            ((Real.sqrt (1 - z ^ 2) : ℝ) : ℂ) / 2 * Complex.exp (-(Complex.I * (θ : ℂ))) *
              (((Real.sqrt (1 - z ^ 2) : ℝ) : ℂ) / 2 * Complex.exp (Complex.I * (θ : ℂ)))
          = (1 + (z : ℂ)) ^ 2 / 4 + (((Real.sqrt (1 - z ^ 2) : ℝ) : ℂ) ^ 2 / 4) *
              (Complex.exp (-(Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ))) := by ring
        _ = (1 + (z : ℂ)) ^ 2 / 4 + (1 - (z : ℂ) ^ 2) / 4 * 1 := by
            rw [hsqC, show -(Complex.I * (θ : ℂ)) = -Complex.I * (θ : ℂ) by ring, he1]
        _ = (1 + (z : ℂ)) / 2 := by ring

def M_site {X : Type*} [DecidableEq X] (x : X) (n : Fin 3 → ℝ) : Matrix (X → Bool) (X → Bool) ℂ :=
  fun w v => if ∀ y, y ≠ x → w y = v y then M_single n (w x) (v x) else 0

lemma M_site_eq_avg {X : Type*} [DecidableEq X] (x : X) (n : Fin 3 → ℝ) :
    M_site x n = (1 / 2 : ℂ) • (1 + ∑ a : Fin 3, (n a : ℂ) • pauliSite x a) := by
  ext w v; simp only [M_site, M_single, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.one_apply, Matrix.sum_apply, pauliSite]
  by_cases hc : ∀ y, y ≠ x → w y = v y
  · have heq : w = v ↔ w x = v x := ⟨fun h => by rw [h], fun h => funext fun y => by
      by_cases hy : y = x
      · subst hy; exact h
      · exact hc y hy⟩
    rw [ite_eq_left hc, if_congr heq rfl rfl]
    simp_rw [ite_eq_left hc]
  · have : w ≠ v := fun h => hc fun y _ => by rw [h]
    simp [hc, this]

lemma M_site_opLe {X : Type*} [Fintype X] [DecidableEq X] (x : X) {z θ : ℝ}
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) : opLe (M_site x (nVec z θ)) 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  let e : (X → Bool) ≃ Bool × ({y : X // y ≠ x} → Bool) := {
    toFun := fun w => (w x, fun y => w y.1)
    invFun := fun ⟨b, r⟩ y => if h : y = x then b else r ⟨y, h⟩
    left_inv := fun w => by funext y; by_cases h : y = x <;> simp [h]
    right_inv := fun ⟨b, r⟩ => Prod.ext (by simp) (funext fun ⟨y, h⟩ => by simp [h])
  }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  conv_rhs => rw [one_pow, one_mul, ← e.symm.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun r _ => ?_
  have hm : ∀ b : Bool, (M_site x (nVec z θ)).mulVec v (e.symm (b, r)) =
      (M_single (nVec z θ)).mulVec (fun c => v (e.symm (c, r))) b := fun b => by
    simp only [Matrix.mulVec, dotProduct]
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single r]
    · have hc : ∀ y, y ≠ x → e.symm (b, r) y = e.symm (c, r) y := fun y hy => by
        simp [e, hy]
      dsimp only [M_site]
      rw [ite_eq_left hc]
      simp only [e, Equiv.coe_fn_symm_mk, dite_true]
    · intro r' _ hne
      have : ¬∀ y, y ≠ x → e.symm (b, r) y = e.symm (c, r') y := fun h =>
        hne (funext fun ⟨y, hy⟩ => by simpa [e, hy] using (h y hy).symm)
      simp [M_site, this]
    · intro hn; exact (hn (mem_univ r)).elim
  simp_rw [hm]
  simpa using (M_single_opLe hz).2 (fun c => v (e.symm (c, r)))

/- Injectively embedded permutation on `Fin k → X`. -/
def embPerm {X : Type*} [DecidableEq X] {k : ℕ} (f : Fin k → X) (hf : Function.Injective f)
    (τ : Perm (Fin k)) : Perm X := {
  toFun := fun x => if h : ∃ i : Fin k, f i = x then f (τ h.choose) else x
  invFun := fun x => if h : ∃ i : Fin k, f i = x then f (τ.symm h.choose) else x
  left_inv := fun x => by
    by_cases h : ∃ i : Fin k, f i = x
    · have h' : ∃ j : Fin k, f j = f (τ h.choose) := ⟨τ h.choose, rfl⟩
      have hc : h'.choose = τ h.choose := hf h'.choose_spec
      simp [h, h', hc, h.choose_spec]
    · simp [h]
  right_inv := fun x => by
    by_cases h : ∃ i : Fin k, f i = x
    · have h' : ∃ j : Fin k, f j = f (τ.symm h.choose) := ⟨τ.symm h.choose, rfl⟩
      have hc : h'.choose = τ.symm h.choose := hf h'.choose_spec
      simp [h, h', hc, h.choose_spec]
    · simp [h]
}

lemma embPerm_apply_mem {X : Type*} [DecidableEq X] {k : ℕ} {f : Fin k → X}
    (hf : Function.Injective f) (τ : Perm (Fin k)) (i : Fin k) :
    embPerm f hf τ (f i) = f (τ i) := by
  have h : ∃ j : Fin k, f j = f i := ⟨i, rfl⟩
  simp only [embPerm, Equiv.coe_fn_mk, dite_eq_left h]
  exact congrArg f (congrArg τ (hf h.choose_spec))

lemma embPerm_apply_notMem {X : Type*} [DecidableEq X] {k : ℕ} {f : Fin k → X}
    (hf : Function.Injective f) (τ : Perm (Fin k)) {x : X} (hx : ∀ i, f i ≠ x) :
    embPerm f hf τ x = x := by
  have h : ¬∃ j : Fin k, f j = x := fun ⟨j, hj⟩ => hx j hj
  simp [embPerm, h]

def symWord {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ} (f : Fin k → X)
    (hf : Function.Injective f) : Matrix (X → Bool) (X → Bool) ℝ :=
  (k.factorial : ℝ)⁻¹ • ∑ τ : Perm (Fin k), permMat (embPerm f hf τ)

lemma symWord_opLe {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ} (f : Fin k → X)
    (hf : Function.Injective f) : opLe ((symWord f hf).map Complex.ofReal) 1 := by
  have he : (symWord f hf).map Complex.ofReal =
      (((k.factorial : ℝ)⁻¹ : ℝ) : ℂ) • ∑ τ : Perm (Fin k), (permMat (embPerm f hf τ)).map Complex.ofReal := by
    ext w v; simp [symWord]
  rw [he]
  have hs := opLe_sum univ (fun τ : Perm (Fin k) => (permMat (embPerm f hf τ)).map Complex.ofReal)
    (fun _ => 1) (fun τ _ => opLe_real_permMat _)
  simp only [Finset.sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
  have h := opLe_smul (((k.factorial : ℝ)⁻¹ : ℝ) : ℂ) hs
  have hc : ‖(((k.factorial : ℝ)⁻¹ : ℝ) : ℂ)‖ * (k.factorial : ℝ) = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (by positivity)
  rwa [hc] at h

/-- Exact Beta-integral identity for `k` distinct sites:
    `((k+1) / (4π)) ∫_{-1}^1 ∫_0^{2π} ∏_i M_site (f i) n dθ dz = symWord f`. -/
lemma beta_integral_symWord {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (f : Fin k → X) (hf : Function.Injective f) (w v : X → Bool) :
    ((k + 1 : ℕ) : ℂ) * (4 * Real.pi : ℂ)⁻¹ *
      ∫ z in (-1 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((List.finRange k).map (fun i => M_site (f i) (nVec z θ))).prod w v =
    (symWord f hf w v : ℂ) := by
  have hprod_ent : ∀ z θ : ℝ,
      ((List.finRange k).map (fun i => M_site (f i) (nVec z θ))).prod w v =
      if ∀ y, (∀ i, f i ≠ y) → w y = v y then
        ∏ i : Fin k, M_single (nVec z θ) (w (f i)) (v (f i))
      else 0 := by
    intro z θ
    have hgen : ∀ (l : List (Fin k)), l.Nodup →
        (l.map (fun i => M_site (f i) (nVec z θ))).prod w v =
        if ∀ y, (∀ i ∈ l, f i ≠ y) → w y = v y then
          (l.map (fun i => M_single (nVec z θ) (w (f i)) (v (f i)))).prod
        else 0 := by
      intro l; induction l generalizing w with
      | nil =>
        intro _; simp [Matrix.one_apply, funext_iff]
      | cons a l ih =>
        intro hnd; rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, M_site]
        let u0 : X → Bool := fun y => if y = f a then v (f a) else w y
        rw [Finset.sum_eq_single u0]
        · have h1 : ∀ y, y ≠ f a → w y = u0 y := fun y hy => by simp [u0, hy]
          have hux : u0 (f a) = v (f a) := by simp [u0]
          have hih := ih hnd.2 (w := u0)
          rw [ite_eq_left h1, hux, hih]
          have hcond : (∀ y, (∀ i ∈ l, f i ≠ y) → u0 y = v y) ↔
              (∀ y, (∀ i ∈ a :: l, f i ≠ y) → w y = v y) := by
            constructor
            · intro h y hy; simpa [u0, (hy a List.mem_cons_self).symm] using
                h y (fun i hi => hy i (List.mem_cons_of_mem _ hi))
            · intro h y hy; by_cases hya : y = f a
              · subst hya; simp [u0]
              · simpa [u0, hya] using h y (fun i hi => by
                  rcases List.mem_cons.mp hi with rfl | hi'
                  · exact Ne.symm hya
                  · exact hy i hi')
          have hrest : l.map (fun i => M_single (nVec z θ) (u0 (f i)) (v (f i))) =
              l.map (fun i => M_single (nVec z θ) (w (f i)) (v (f i))) :=
            List.map_congr_left fun i hi => by
              have hne : f i ≠ f a := fun he => hnd.1 (hf he ▸ hi)
              simp [u0, hne]
          rw [hrest]
          by_cases hc : ∀ y, (∀ i ∈ a :: l, f i ≠ y) → w y = v y
          · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
          · rw [ite_eq_right (fun h => hc (hcond.mp h)), ite_eq_right hc, mul_zero]
        · intro u _ hne
          by_cases h1 : ∀ y, y ≠ f a → w y = u y
          · by_cases h2 : ∀ y, (∀ i ∈ l, f i ≠ y) → u y = v y
            · exfalso; apply hne; funext y
              by_cases hya : y = f a
              · subst hya; simpa [u0] using h2 (f a) (fun i hi he => hnd.1 (hf he ▸ hi))
              · simpa [u0, hya] using (h1 y hya).symm
            · have hih := ih hnd.2 (w := u)
              rw [hih, ite_eq_right h2, mul_zero]
          · simp [h1]
        · intro hn; exact (hn (mem_univ u0)).elim
    have h := hgen (List.finRange k) (List.nodup_finRange k)
    have hp : ((List.finRange k).map (fun i => M_single (nVec z θ) (w (f i)) (v (f i)))).prod =
        ∏ i : Fin k, M_single (nVec z θ) (w (f i)) (v (f i)) := by
      rw [← Fin.prod_univ_def]
    have hiff : (∀ y, (∀ i ∈ List.finRange k, f i ≠ y) → w y = v y) ↔
        (∀ y, (∀ i : Fin k, f i ≠ y) → w y = v y) :=
      ⟨fun hh y hy => hh y fun i _ => hy i, fun hh y hy => hh y fun i => hy i (List.mem_finRange i)⟩
    rw [if_congr hiff rfl rfl, hp] at h
    exact h
  simp_rw [hprod_ent]
  by_cases hout : ∀ y, (∀ i, f i ≠ y) → w y = v y
  · simp_rw [ite_eq_left hout]
    set cw : ℕ := (univ.filter fun i : Fin k => w (f i) = true).card
    set cv : ℕ := (univ.filter fun i : Fin k => v (f i) = true).card
    set a_cnt : ℕ := (univ.filter fun i : Fin k => w (f i) = true ∧ v (f i) = true).card
    set b_cnt : ℕ := (univ.filter fun i : Fin k => w (f i) = false ∧ v (f i) = false).card
    set c_cnt : ℕ := (univ.filter fun i : Fin k => w (f i) = true ∧ v (f i) = false).card
    set d_cnt : ℕ := (univ.filter fun i : Fin k => w (f i) = false ∧ v (f i) = true).card
    have hθ_prod : ∀ z θ : ℝ, ∏ i : Fin k, M_single (nVec z θ) (w (f i)) (v (f i)) =
        (((1 + z) / 2 : ℝ) ^ a_cnt * ((1 - z) / 2 : ℝ) ^ b_cnt *
          (Real.sqrt (1 - z ^ 2) / 2 : ℝ) ^ (c_cnt + d_cnt) : ℝ) *
        Complex.exp (Complex.I * (((d_cnt : ℤ) - (c_cnt : ℤ)) : ℂ) * (θ : ℂ)) := by
      intro z θ
      obtain ⟨h1, h2, h3, h4⟩ := M_single_entries z θ
      have hfac : ∀ i : Fin k, M_single (nVec z θ) (w (f i)) (v (f i)) =
          (if w (f i) = true ∧ v (f i) = true then (((1 + z) / 2 : ℝ) : ℂ)
           else if w (f i) = false ∧ v (f i) = false then (((1 - z) / 2 : ℝ) : ℂ)
           else if w (f i) = true ∧ v (f i) = false then ((Real.sqrt (1 - z ^ 2) / 2 : ℝ) : ℂ)
           else ((Real.sqrt (1 - z ^ 2) / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (if w (f i) = true ∧ v (f i) = false then (-1 : ℂ)
            else if w (f i) = false ∧ v (f i) = true then (1 : ℂ) else 0) * (θ : ℂ)) := by
        intro i; cases hw : w (f i) <;> cases hv : v (f i) <;> simp [h1, h2, h3, h4]
      simp_rw [hfac, Finset.prod_mul_distrib, ← Complex.exp_sum]
      congr 1
      · push_cast
        have hpart : ∀ (g : Fin k → ℂ),
            ∏ i : Fin k, g i =
            (∏ i ∈ univ.filter (fun i : Fin k => w (f i) = true ∧ v (f i) = true), g i) *
            (∏ i ∈ univ.filter (fun i : Fin k => w (f i) = false ∧ v (f i) = false), g i) *
            (∏ i ∈ univ.filter (fun i : Fin k => w (f i) = true ∧ v (f i) = false), g i) *
            (∏ i ∈ univ.filter (fun i : Fin k => w (f i) = false ∧ v (f i) = true), g i) := by
          intro g
          have hs1 : univ = (univ.filter fun i : Fin k => w (f i) = true ∧ v (f i) = true) ∪
              (univ.filter fun i : Fin k => w (f i) = false ∧ v (f i) = false) ∪
              (univ.filter fun i : Fin k => w (f i) = true ∧ v (f i) = false) ∪
              (univ.filter fun i : Fin k => w (f i) = false ∧ v (f i) = true) := by
            ext i; cases hw : w (f i) <;> cases hv : v (f i) <;> simp [hw, hv]
          conv_lhs => rw [hs1]
          rw [Finset.prod_union, Finset.prod_union, Finset.prod_union]
          all_goals (rw [Finset.disjoint_left]; intro i h1 h2; cases hw : w (f i) <;> cases hv : v (f i) <;> simp [hw, hv] at h1 h2)
        rw [hpart]
        let g : Fin k → ℂ := fun i =>
          if w (f i) = true ∧ v (f i) = true then (1 + (z : ℂ)) / 2
          else if w (f i) = false ∧ v (f i) = false then (1 - (z : ℂ)) / 2
          else if w (f i) = true ∧ v (f i) = false then ((Real.sqrt (1 - z ^ 2) : ℝ) : ℂ) / 2
          else ((Real.sqrt (1 - z ^ 2) : ℝ) : ℂ) / 2
        have p1 : ∏ i ∈ univ.filter (fun i : Fin k => w (f i) = true ∧ v (f i) = true), g i =
            ((1 + (z : ℂ)) / 2) ^ a_cnt := by
          trans ∏ _i ∈ univ.filter (fun i : Fin k => w (f i) = true ∧ v (f i) = true), (1 + (z : ℂ)) / 2
          · exact Finset.prod_congr rfl fun i hi => by have h := (mem_filter.mp hi).2; simp [g, h.1, h.2]
          · exact Finset.prod_const _
        have p2 : ∏ i ∈ univ.filter (fun i : Fin k => w (f i) = false ∧ v (f i) = false), g i =
            ((1 - (z : ℂ)) / 2) ^ b_cnt := by
          trans ∏ _i ∈ univ.filter (fun i : Fin k => w (f i) = false ∧ v (f i) = false), (1 - (z : ℂ)) / 2
          · exact Finset.prod_congr rfl fun i hi => by have h := (mem_filter.mp hi).2; simp [g, h.1, h.2]
          · exact Finset.prod_const _
        have p3 : ∏ i ∈ univ.filter (fun i : Fin k => w (f i) = true ∧ v (f i) = false), g i =
            (((Real.sqrt (1 - z ^ 2) : ℝ) : ℂ) / 2) ^ c_cnt := by
          trans ∏ _i ∈ univ.filter (fun i : Fin k => w (f i) = true ∧ v (f i) = false), ((Real.sqrt (1 - z ^ 2) : ℝ) : ℂ) / 2
          · exact Finset.prod_congr rfl fun i hi => by have h := (mem_filter.mp hi).2; simp [g, h.1, h.2]
          · exact Finset.prod_const _
        have p4 : ∏ i ∈ univ.filter (fun i : Fin k => w (f i) = false ∧ v (f i) = true), g i =
            (((Real.sqrt (1 - z ^ 2) : ℝ) : ℂ) / 2) ^ d_cnt := by
          trans ∏ _i ∈ univ.filter (fun i : Fin k => w (f i) = false ∧ v (f i) = true), ((Real.sqrt (1 - z ^ 2) : ℝ) : ℂ) / 2
          · exact Finset.prod_congr rfl fun i hi => by have h := (mem_filter.mp hi).2; simp [g, h.1, h.2]
          · exact Finset.prod_const _
        change (∏ i ∈ univ.filter (fun i : Fin k => w (f i) = true ∧ v (f i) = true), g i) *
          (∏ i ∈ univ.filter (fun i : Fin k => w (f i) = false ∧ v (f i) = false), g i) *
          (∏ i ∈ univ.filter (fun i : Fin k => w (f i) = true ∧ v (f i) = false), g i) *
          (∏ i ∈ univ.filter (fun i : Fin k => w (f i) = false ∧ v (f i) = true), g i) = _
        rw [p1, p2, p3, p4, pow_add]; ring
      · congr 1
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        congr 1; congr 1
        have hs : ∑ i : Fin k, (if w (f i) = true ∧ v (f i) = false then (-1 : ℂ)
            else if w (f i) = false ∧ v (f i) = true then (1 : ℂ) else 0) =
            (d_cnt : ℂ) - (c_cnt : ℂ) := by
          have : ∀ i : Fin k, (if w (f i) = true ∧ v (f i) = false then (-1 : ℂ)
              else if w (f i) = false ∧ v (f i) = true then (1 : ℂ) else 0) =
              (if w (f i) = false ∧ v (f i) = true then (1 : ℂ) else 0) -
              (if w (f i) = true ∧ v (f i) = false then (1 : ℂ) else 0) := fun i => by
            cases w (f i) <;> cases v (f i) <;> simp
          simp_rw [this]; rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
        rw [hs]; push_cast; ring
    simp_rw [hθ_prod, intervalIntegral.integral_const_mul]
    have hIθ : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (((d_cnt : ℤ) - (c_cnt : ℤ)) : ℂ) * (θ : ℂ)) =
        if (d_cnt : ℤ) - (c_cnt : ℤ) = 0 then (2 * Real.pi : ℂ) else 0 := by
      simpa using integral_exp_int_mul_I ((d_cnt : ℤ) - (c_cnt : ℤ))
    simp_rw [hIθ]
    have hcw : cw = a_cnt + c_cnt := by
      have : univ.filter (fun i : Fin k => w (f i) = true) =
          (univ.filter fun i : Fin k => w (f i) = true ∧ v (f i) = true) ∪
          (univ.filter fun i : Fin k => w (f i) = true ∧ v (f i) = false) := by
        ext i; cases hw : w (f i) <;> cases hv : v (f i) <;> simp [hw, hv]
      dsimp only [cw, a_cnt, c_cnt]; rw [this, Finset.card_union_of_disjoint]
      rw [Finset.disjoint_left]; intro i h1 h2; simp only [mem_filter, mem_univ, true_and] at h1 h2
      rw [h1.2] at h2; cases h2.2
    have hcv : cv = a_cnt + d_cnt := by
      have : univ.filter (fun i : Fin k => v (f i) = true) =
          (univ.filter fun i : Fin k => w (f i) = true ∧ v (f i) = true) ∪
          (univ.filter fun i : Fin k => w (f i) = false ∧ v (f i) = true) := by
        ext i; cases hw : w (f i) <;> cases hv : v (f i) <;> simp [hw, hv]
      dsimp only [cv, a_cnt, d_cnt]; rw [this, Finset.card_union_of_disjoint]
      rw [Finset.disjoint_left]; intro i h1 h2; simp only [mem_filter, mem_univ, true_and] at h1 h2
      rw [h1.1] at h2; cases h2.1
    have hsum_abcd : a_cnt + b_cnt + c_cnt + d_cnt = k := by
      have h1 : cw + (univ.filter fun i : Fin k => w (f i) = false).card = k := by
        have := Finset.card_filter_add_card_filter_not (s := univ) (p := fun i : Fin k => w (f i) = true)
        have hnot : (univ.filter fun i : Fin k => ¬w (f i) = true) =
            univ.filter fun i : Fin k => w (f i) = false := by ext i; cases w (f i) <;> simp
        rw [hnot] at this; simpa [Fintype.card_fin, cw] using this
      have h2 : (univ.filter fun i : Fin k => w (f i) = false).card = b_cnt + d_cnt := by
        have : univ.filter (fun i : Fin k => w (f i) = false) =
            (univ.filter fun i : Fin k => w (f i) = false ∧ v (f i) = false) ∪
            (univ.filter fun i : Fin k => w (f i) = false ∧ v (f i) = true) := by
          ext i; cases hw : w (f i) <;> cases hv : v (f i) <;> simp [hw, hv]
        dsimp only [b_cnt, d_cnt]; rw [this, Finset.card_union_of_disjoint]
        rw [Finset.disjoint_left]; intro i h1 h2; simp only [mem_filter, mem_univ, true_and] at h1 h2
        rw [h1.2] at h2; cases h2.2
      omega
    have hrhs_card : symWord f hf w v =
        if cw = cv then (cw.factorial : ℝ) * ((k - cw).factorial : ℝ) / (k.factorial : ℝ) else 0 := by
      unfold symWord
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, permMat]
      have heq_perm : ∀ τ : Perm (Fin k), w ∘ embPerm f hf τ = v ↔
          ∀ i : Fin k, w (f (τ i)) = v (f i) := fun τ => by
        constructor
        · intro h i; simpa [embPerm_apply_mem hf τ i] using congrFun h (f i)
        · intro h; funext y
          by_cases hy : ∃ i, f i = y
          · obtain ⟨i, rfl⟩ := hy; simpa [embPerm_apply_mem hf τ i] using h i
          · push Not at hy; simpa [embPerm_apply_notMem hf τ hy] using hout y hy
      simp_rw [heq_perm, Finset.sum_boole]
      set Sw := univ.filter fun i : Fin k => w (f i) = true
      set Sv := univ.filter fun i : Fin k => v (f i) = true
      by_cases hcvw : cw = cv
      · rw [ite_eq_left hcvw]
        have hcount : (univ.filter fun τ : Perm (Fin k) => ∀ i : Fin k, w (f (τ i)) = v (f i)).card =
            cw.factorial * (k - cw).factorial := by
          have hbij : (univ.filter fun τ : Perm (Fin k) => ∀ i : Fin k, w (f (τ i)) = v (f i)) =
              univ.filter fun τ : Perm (Fin k) => ∀ i : Fin k, τ i ∈ Sw ↔ i ∈ Sv := by
            ext τ; simp [Sw, Sv]
          rw [hbij]
          let eT : {τ : Perm (Fin k) // ∀ i, τ i ∈ Sw ↔ i ∈ Sv} ≃
              (Sv ≃ Sw) × ({i : Fin k // i ∉ Sv} ≃ {i : Fin k // i ∉ Sw}) := {
            toFun := fun ⟨τ, hτ⟩ =>
              ({ toFun := fun i => ⟨τ i.1, (hτ i.1).mpr i.2⟩
                 invFun := fun j => ⟨τ.symm j.1, (hτ (τ.symm j.1)).mp (by simpa using j.2)⟩
                 left_inv := fun i => Subtype.ext (τ.symm_apply_apply i.1)
                 right_inv := fun j => Subtype.ext (τ.apply_symm_apply j.1) },
               { toFun := fun i => ⟨τ i.1, fun hm => i.2 ((hτ i.1).mp hm)⟩
                 invFun := fun j => ⟨τ.symm j.1, fun hm => j.2 (by simpa using (hτ (τ.symm j.1)).mpr hm)⟩
                 left_inv := fun i => Subtype.ext (τ.symm_apply_apply i.1)
                 right_inv := fun j => Subtype.ext (τ.apply_symm_apply j.1) })
            invFun := fun ⟨e1, e2⟩ =>
              ⟨{ toFun := fun i => if h : i ∈ Sv then (e1 ⟨i, h⟩).1 else (e2 ⟨i, h⟩).1
                 invFun := fun j => if h : j ∈ Sw then (e1.symm ⟨j, h⟩).1 else (e2.symm ⟨j, h⟩).1
                 left_inv := fun i => by
                   by_cases h : i ∈ Sv
                   · simp [h, (e1 ⟨i, h⟩).2]
                   · simp [h, (e2 ⟨i, h⟩).2]
                 right_inv := fun j => by
                   by_cases h : j ∈ Sw
                   · simp [h, (e1.symm ⟨j, h⟩).2]
                   · simp [h, (e2.symm ⟨j, h⟩).2] },
               fun i => by
                 by_cases h : i ∈ Sv
                 · simp [h, (e1 ⟨i, h⟩).2]
                 · simp [h, (e2 ⟨i, h⟩).2]⟩
            left_inv := fun ⟨τ, hτ⟩ => Subtype.ext (Perm.ext fun i => by by_cases h : i ∈ Sv <;> simp [h])
            right_inv := fun ⟨e1, e2⟩ => Prod.ext
              (Equiv.ext fun ⟨i, h⟩ => Subtype.ext (by simp [h]))
              (Equiv.ext fun ⟨i, h⟩ => Subtype.ext (by simp [h]))
          }
          rw [← Fintype.card_subtype, Fintype.card_congr eT, Fintype.card_prod]
          have hc1 : Fintype.card (Sv ≃ Sw) = cw.factorial := by
            have e0 : Sv ≃ Sw := Fintype.equivOfCardEq (by simp [Fintype.card_coe]; exact hcvw.symm)
            rw [Fintype.card_congr (Equiv.equivCongr e0 (Equiv.refl Sw)), Fintype.card_perm,
              Fintype.card_coe]
          have hc2 : Fintype.card ({i : Fin k // i ∉ Sv} ≃ {i : Fin k // i ∉ Sw}) = (k - cw).factorial := by
            have hcw_le : cw ≤ k := (Finset.card_le_univ Sw).trans_eq (Fintype.card_fin k)
            have hcs1 : Fintype.card {i : Fin k // i ∉ Sw} = k - cw := by
              rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
            have hcs2 : Fintype.card {i : Fin k // i ∉ Sv} = k - cw := by
              rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
              change k - cv = k - cw; rw [hcvw]
            have e0 := Fintype.equivOfCardEq (hcs2.trans hcs1.symm)
            rw [Fintype.card_congr (Equiv.equivCongr e0 (Equiv.refl _)), Fintype.card_perm, hcs1]
          rw [hc1, hc2]
        rw [hcount]; push_cast; ring
      · rw [ite_eq_right hcvw]
        have h0 : (univ.filter fun τ : Perm (Fin k) => ∀ i : Fin k, w (f (τ i)) = v (f i)) = ∅ := by
          ext τ; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro h; apply hcvw
          symm
          exact Finset.card_bij (s := Sv) (t := Sw) (fun i _ => τ i)
            (fun i hi => mem_filter.mpr ⟨mem_univ _, by rw [h i]; exact (mem_filter.mp hi).2⟩)
            (fun _ _ _ _ he => τ.injective he)
            (fun j hj => ⟨τ.symm j, mem_filter.mpr ⟨mem_univ _, by
              rw [← h (τ.symm j), τ.apply_symm_apply]; exact (mem_filter.mp hj).2⟩, τ.apply_symm_apply j⟩)
        rw [h0]; simp
    rw [hrhs_card]
    by_cases hcd : (d_cnt : ℤ) - (c_cnt : ℤ) = 0
    · have hdeq : d_cnt = c_cnt := by omega
      have hcwv : cw = cv := by omega
      simp only [hcd, hcwv, ite_true]
      have hreal : ∫ z in (-1 : ℝ)..1,
          (((1 + z) / 2 : ℝ) ^ a_cnt * ((1 - z) / 2 : ℝ) ^ b_cnt *
            (Real.sqrt (1 - z ^ 2) / 2 : ℝ) ^ (c_cnt + d_cnt) : ℝ) * (2 * Real.pi : ℂ) =
          (2 * Real.pi : ℂ) * ((∫ z in (-1 : ℝ)..1,
            ((1 + z) / 2 : ℝ) ^ cw * ((1 - z) / 2 : ℝ) ^ (k - cw)) : ℝ) := by
        rw [intervalIntegral.integral_mul_const, mul_comm,
          ← intervalIntegral.integral_ofReal]
        congr 1; exact intervalIntegral.integral_congr fun z hz => by
          rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
          congr 1
          have hsq_half : (Real.sqrt (1 - z ^ 2) / 2 : ℝ) ^ 2 = ((1 + z) / 2) * ((1 - z) / 2) := by
            rw [div_pow, Real.sq_sqrt (by nlinarith [hz.1, hz.2])]; ring
          rw [hdeq, show c_cnt + c_cnt = 2 * c_cnt by ring, pow_mul, hsq_half,
            mul_pow, show cw = a_cnt + c_cnt by omega,
            show k - (a_cnt + c_cnt) = b_cnt + c_cnt by omega, pow_add, pow_add]
          ring
      have hbi := beta_integral_sym cw (k - cw)
      rw [show cw + (k - cw) = k by omega] at hbi
      have hbi' : ∫ z in (-1 : ℝ)..1, ((1 + z) / 2 : ℝ) ^ cw * ((1 - z) / 2 : ℝ) ^ (k - cw) =
          2 * ((cw.factorial : ℝ) * ((k - cw).factorial : ℝ) / ((k + 1).factorial : ℝ)) := by linarith
      rw [hreal, hbi']
      push_cast
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hkf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      rw [Nat.factorial_succ k, ← hcwv]; push_cast; field_simp; ring
    · have hcwv : cw ≠ cv := by omega
      simp [hcd, hcwv]
  · simp_rw [ite_eq_right hout, intervalIntegral.integral_zero, mul_zero]
    have h0 : symWord f hf w v = 0 := by
      unfold symWord
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, permMat]
      have : ∑ τ : Perm (Fin k), (if w ∘ embPerm f hf τ = v then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun τ _ => ite_eq_right fun h => hout fun y hy => by
          simpa [embPerm_apply_notMem hf τ hy] using congrFun h y
      rw [this, mul_zero]
    rw [h0]; simp

end PauliCoherent

end FerroODCM
end
