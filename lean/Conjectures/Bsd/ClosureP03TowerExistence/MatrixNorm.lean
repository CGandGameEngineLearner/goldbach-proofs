import Mathlib
import Conjectures.Bsd.ClosureP03TowerExistence.Matrices

/- Port of OpenAI math, RADCOM, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Adapted for the verified SeedEcTower declarations and version 4.36.0.
-/
noncomputable section


/- Adapted from QMat/Analysis.lean -/

section

noncomputable section

private theorem scalarOneMul (a : ℝ) : 1 * a = a := one_mul a
open scoped Quaternion

namespace Conjectures.Bsd.SeedEcTower.QMat

variable {ι κ γ δ : Type}

open scoped RealInnerProductSpace

section InnerProductSpace

instance : Inner ℝ (QMat ι κ) := ⟨fun A B => (A * B.adj).tr⟩

theorem inner_def (A B : QMat ι κ) : ⟪A, B⟫ = (A * B.adj).tr := rfl

variable {A : QMat ι κ} {s : Finset ι} {t : Finset κ}

theorem inner_eq_sum (hs : A.Rows s) (ht : A.Cols t) (B : QMat ι κ) :
    ⟪A, B⟫ = ∑ i ∈ s, ∑ j ∈ t, ⟪A i j, B i j⟫ := by
  rw [inner_def, tr_of_rows (hs.mul _)]
  simp only [mul_apply_of_cols ht, adj_apply, re_sum, Quaternion.inner_def]

theorem inner_self_eq_sum (hs : A.Rows s) (ht : A.Cols t) :
    ⟪A, A⟫ = ∑ i ∈ s, ∑ j ∈ t, ‖A i j‖ ^ 2 := by
  rw [inner_eq_sum hs ht]
  simp only [real_inner_self_eq_norm_sq]

theorem inner_self_nonneg' (A : QMat ι κ) : 0 ≤ ⟪A, A⟫ := by
  obtain ⟨s, hs⟩ := A.exists_rows
  obtain ⟨t, ht⟩ := A.exists_cols
  rw [inner_self_eq_sum hs ht]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem entry_le' (A : QMat ι κ) (i j) : ‖A i j‖ ^ 2 ≤ ⟪A, A⟫ := by
  by_cases hp : A i j = 0
  · simpa [hp] using inner_self_nonneg' A
  obtain ⟨s, hs⟩ := A.exists_rows
  obtain ⟨t, ht⟩ := A.exists_cols
  rw [inner_self_eq_sum hs ht]
  calc
    _ ≤ ∑ j ∈ t, ‖A i j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ‖A i j‖ ^ 2) (fun _ _ => sq_nonneg _) (ht hp)
    _ ≤ _ := by
      exact Finset.single_le_sum (f := fun i => ∑ j ∈ t, ‖A i j‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (hs hp)

abbrev innerCore : InnerProductSpace.Core ℝ (QMat ι κ) := by
  refine { conj_inner_symm := ?_, add_left := ?_, smul_left := ?_, re_inner_nonneg := inner_self_nonneg', definite := ?_ }
  · intro A B
    change ⟪B, A⟫ = ⟪A, B⟫
    rw [inner_def, inner_def, ← tr_adj, adj_mul, adj_adj]
  · intros; simp only [inner_def, add_mul, tr_add]
  · intros; simp only [inner_def, smul_mul, tr_smul]; rfl
  · intro A h
    refine QMat.ext fun i j => ?_
    have hs := (entry_le' A i j).trans_eq h
    have : ‖A i j‖ ^ 2 = 0 := hs.antisymm (sq_nonneg _)
    simpa using this

instance : NormedAddCommGroup (QMat ι κ) :=
  innerCore.toNormedAddCommGroup

instance : InnerProductSpace ℝ (QMat ι κ) :=
  .ofCore innerCore.toCore

theorem norm_sq_eq_sum (hs : A.Rows s) (ht : A.Cols t) :
    ‖A‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ t, ‖A i j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_self_eq_sum hs ht]

theorem norm_entry_le (A : QMat ι κ) (i j) : ‖A i j‖ ≤ ‖A‖ := by
  have h := entry_le' A i j
  rw [real_inner_self_eq_norm_sq] at h
  exact le_of_sq_le_sq h (norm_nonneg _)

end InnerProductSpace

section Norm

theorem inner_eq_tr (A B : QMat ι κ) : ⟪A, B⟫ = (A.adj * B).tr := by
  rw [real_inner_comm, inner_def, tr_mul_comm]

@[simp] theorem tr_mul_self_adj (A : QMat ι κ) :
    (A * A.adj).tr = ‖A‖ ^ 2 :=
  real_inner_self_eq_norm_sq A

@[simp] theorem tr_adj_mul_self (A : QMat ι κ) :
    (A.adj * A).tr = ‖A‖ ^ 2 := by
  rw [tr_mul_comm, tr_mul_self_adj]

theorem inner_mul_left (A : QMat ι κ) (B : QMat κ γ) (C : QMat ι γ) :
    ⟪A * B, C⟫ = ⟪B, A.adj * C⟫ := by
  rw [inner_eq_tr, inner_eq_tr, adj_mul, mul_assoc]

theorem inner_mul_right (A : QMat ι κ) (B : QMat κ γ) (C : QMat ι γ) :
    ⟪A * B, C⟫ = ⟪A, C * B.adj⟫ := by
  rw [inner_def, inner_def, adj_mul, adj_adj, mul_assoc]

@[simp] theorem inner_adj_adj (A B : QMat ι κ) : ⟪A.adj, B.adj⟫ = ⟪A, B⟫ := by
  rw [inner_def, inner_eq_tr A, adj_adj]

@[simp] theorem norm_adj (A : QMat ι κ) : ‖A.adj‖ = ‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, inner_adj_adj, real_inner_self_eq_norm_sq]

@[simp] theorem adj_mul_self_eq_zero (A : QMat ι κ) :
    A.adj * A = 0 ↔ A = 0 := by
  constructor
  · intro h
    simpa using congrArg tr h
  · rintro rfl; simp

@[simp] theorem mul_self_adj_eq_zero (A : QMat ι κ) :
    A * A.adj = 0 ↔ A = 0 := by
  constructor
  · intro h
    simpa using congrArg tr h
  · rintro rfl; simp

theorem abs_tr_mul_le (A : QMat ι κ) (B : QMat κ ι) :
    |(A * B).tr| ≤ ‖A‖ * ‖B‖ := by
  simpa only [inner_def, adj_adj, norm_adj] using abs_real_inner_le_norm A B.adj

@[simp] theorem norm_single (i : ι) (j : κ) (q : ℍ) : ‖single i j q‖ = ‖q‖ := by
  classical
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_sum (rows_single (Finset.mem_singleton_self i) _ _)
    (cols_single _ (Finset.mem_singleton_self j) _)]
  simp [single_apply]

@[simp] theorem norm_unitRow (i : ι) : ‖unitRow i‖ = 1 := by simp [unitRow]

@[simp] theorem norm_unitCol (i : ι) : ‖unitCol i‖ = 1 := by simp [unitCol]

@[simp] theorem norm_scalar (q : ℍ) : ‖scalar q‖ = ‖q‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_sum (rows_univ _) (cols_univ _)]
  simp

theorem norm_sq_diagId (s : Finset ι) : ‖diagId s‖ ^ 2 = s.card := by
  rw [← tr_adj_mul_self, adj_diagId, diagId_self, tr_diagId]

theorem norm_diagId (s : Finset ι) : ‖diagId s‖ = Real.sqrt s.card := by
  rw [← norm_sq_diagId, Real.sqrt_sq (norm_nonneg _)]

theorem norm_sq_one [Finite ι] : ‖(1 : QMat ι ι)‖ ^ 2 = Nat.card ι := by
  rw [← tr_adj_mul_self, adj_one, one_mul, tr_one]

theorem norm_one [Finite ι] : ‖(1 : QMat ι ι)‖ = Real.sqrt (Nat.card ι) := by
  rw [← norm_sq_one, Real.sqrt_sq (norm_nonneg _)]

theorem Rows.abs_tr_le {A : QMat ι ι} {s} (h : A.Rows s) :
    |A.tr| ≤ Real.sqrt s.card * ‖A‖ := by
  simpa only [h.diagId_mul, norm_diagId] using abs_tr_mul_le (diagId s) A

theorem Cols.abs_tr_le {A : QMat ι ι} {s} (h : A.Cols s) :
    |A.tr| ≤ Real.sqrt s.card * ‖A‖ := by
  simpa using h.adj.abs_tr_le

theorem abs_tr_le [Finite ι] (A : QMat ι ι) :
    |A.tr| ≤ Real.sqrt (Nat.card ι) * ‖A‖ := by
  simpa only [one_mul, norm_one] using abs_tr_mul_le (1 : QMat ι ι) A

theorem hermitian_unit {A : QMat Unit Unit} (h : A.adj = A) :
    A = A.tr • 1 := by
  have h₂ := self_add_adj_unit A
  rw [h, two_mul, add_smul] at h₂
  have he : (2 : ℝ) • A = (2 : ℝ) • A.tr • (1 : QMat Unit Unit) := by
    simpa only [two_smul] using h₂
  exact smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) he

theorem row_mul_adj (v : QRow ι) : v * v.adj = ‖v‖ ^ 2 • 1 := by
  rw [← tr_mul_self_adj]
  exact hermitian_unit (by simp)

theorem adj_mul_col (v : QCol ι) : v.adj * v = ‖v‖ ^ 2 • 1 := by
  rw [← tr_adj_mul_self]
  exact hermitian_unit (by simp)

theorem norm_col_mul_row (v : QCol ι) (w : QRow κ) :
    ‖v * w‖ = ‖v‖ * ‖w‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [← tr_adj_mul_self, adj_mul, mul_assoc, ← mul_assoc v.adj, adj_mul_col,
    smul_mul, one_mul, mul_smul, tr_smul, tr_adj_mul_self, mul_pow]

@[simp] theorem norm_scalar_mul (q : ℍ) (v : QRow ι) :
    ‖scalar q * v‖ = ‖q‖ * ‖v‖ := by rw [norm_col_mul_row, norm_scalar]

@[simp] theorem norm_mul_scalar (v : QCol ι) (q : ℍ) :
    ‖v * scalar q‖ = ‖v‖ * ‖q‖ := by rw [norm_col_mul_row, norm_scalar]

theorem norm_sq_eq_sum_row {A : QMat ι κ} {s} (h : A.Rows s) :
    ‖A‖ ^ 2 = ∑ i ∈ s, ‖unitRow i * A‖ ^ 2 := by
  obtain ⟨t, ht⟩ := A.exists_cols
  rw [norm_sq_eq_sum h ht]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_sq_eq_sum (rows_univ _) (ht.mul _)]
  simp only [unitRow_mul_apply, Fintype.sum_unique]

theorem norm_sq_eq_sum_col {A : QMat ι κ} {t} (h : A.Cols t) :
    ‖A‖ ^ 2 = ∑ j ∈ t, ‖A * unitCol j‖ ^ 2 := by
  rw [← norm_adj A, norm_sq_eq_sum_row h.adj]
  exact Finset.sum_congr rfl fun j _ => by
    rw [← norm_adj (_ * _), adj_mul, adj_adj, adj_unitRow]

private theorem norm_row_mul_le (v : QRow ι) (B : QMat ι κ) :
    ‖v * B‖ ≤ ‖v‖ * ‖B‖ := by
  rcases (norm_nonneg (v * B)).eq_or_lt with h|h
  · rw [← h]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  apply le_of_mul_le_mul_right _ h
  calc
    ‖v * B‖ * ‖v * B‖ = ⟪v * B, v * B⟫ := by rw [real_inner_self_eq_norm_sq, pow_two]
    _ = ⟪B, v.adj * (v * B)⟫ := inner_mul_left ..
    _ ≤ _ := by
      apply (le_abs_self _).trans
      apply (abs_real_inner_le_norm _ _).trans_eq
      rw [norm_col_mul_row, norm_adj]
      ring

theorem norm_mul_le (A : QMat ι κ) (B : QMat κ γ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  obtain ⟨s, h⟩ := A.exists_rows
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [mul_pow, norm_sq_eq_sum_row (h.mul _), norm_sq_eq_sum_row h, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow, ← mul_assoc]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_row_mul_le _ _) _

instance : NonUnitalNormedRing (QMat ι ι) where
  dist_eq := SeminormedAddGroup.dist_eq
  norm_mul_le := norm_mul_le

instance [Finite ι] : NormedRing (QMat ι ι) where
  dist_eq := SeminormedAddGroup.dist_eq
  norm_mul_le := norm_mul_le

instance [Finite ι] : NormedAlgebra ℝ (QMat ι ι) where
  norm_smul_le := norm_smul_le

instance : NormedStarGroup (QMat ι ι) where
  norm_star_le A := (norm_adj A).le

end Norm

section Continuity

def mulL : QMat ι κ →L[ℝ] QMat κ γ →L[ℝ] QMat ι γ :=
  mulLinear.mkContinuous₂ 1 fun A B => by
    rw [scalarOneMul]; exact norm_mul_le A B

@[simp] theorem mulL_apply (A : QMat ι κ) (B : QMat κ γ) :
    mulL A B = A * B := rfl

def entryL (i : ι) (j : κ) : QMat ι κ →L[ℝ] ℍ :=
  (entry i j).mkContinuous 1 fun A => by
    rw [scalarOneMul]; exact norm_entry_le A i j

@[simp] theorem entryL_apply (i : ι) (j : κ) (A : QMat ι κ) :
    entryL i j A = A i j := rfl

def trL [Finite ι] : QMat ι ι →L[ℝ] ℝ :=
  trLinear.mkContinuous _ abs_tr_le

@[simp] theorem trL_apply [Finite ι] (A : QMat ι ι) :
    trL A = A.tr := rfl

def adjₗᵢ : QMat ι κ ≃ₗᵢ[ℝ] QMat κ ι :=
  ⟨adjLinearEquiv, norm_adj⟩

@[simp] theorem adjₗᵢ_apply (A : QMat ι κ) : adjₗᵢ A = A.adj := rfl

@[simp] theorem adjₗᵢ_symm :
    (adjₗᵢ : QMat ι κ ≃ₗᵢ[ℝ] QMat κ ι).symm = adjₗᵢ := rfl

def scalarₗᵢ : ℍ ≃ₗᵢ[ℝ] QMat Unit Unit where
  toFun := scalar
  invFun A := A () ()
  left_inv _ := rfl
  right_inv := scalar_entry_self
  map_add' := scalar_add
  map_smul' := scalar_smul
  norm_map' := norm_scalar

@[simp] theorem scalarₗᵢ_apply (q : ℍ) : scalarₗᵢ q = scalar q := rfl

@[simp] theorem scalarₗᵢ_symm_apply (A : QMat Unit Unit) :
    scalarₗᵢ.symm A = A () () := rfl

theorem continuous_mul :
    Continuous (fun p : QMat ι κ × QMat κ γ => p.1 * p.2) :=
  mulL.continuous₂

theorem continuous_entry (i : ι) (j : κ) :
    Continuous (fun A : QMat ι κ => A i j) :=
  (entryL i j).continuous

theorem continuous_adj : Continuous (fun A : QMat ι κ => A.adj) :=
  adjₗᵢ.continuous

theorem continuous_tr [Finite ι] : Continuous (fun A : QMat ι ι => A.tr) :=
  trL.continuous

theorem continuous_scalar : Continuous scalar :=
  scalarₗᵢ.continuous

theorem continuous_tr_mul :
    Continuous (fun p : QMat ι κ × QMat κ ι => (p.1 * p.2).tr) := by
  have h : Continuous (fun p : QMat ι κ × QMat κ ι => ⟪p.1, p.2.adj⟫) :=
    continuous_fst.inner (continuous_adj.comp continuous_snd)
  simpa only [inner_def, adj_adj] using h

end Continuity
end Conjectures.Bsd.SeedEcTower.QMat
section
open Conjectures.Bsd.SeedEcTower Conjectures.Bsd.SeedEcTower.QMat
variable {ι κ γ δ : Type}
open scoped Topology

section

variable {X : Type*} {l : Filter X}

theorem Filter.Tendsto.qmat_entry {f : X → QMat ι κ} {f₀ : QMat ι κ}
    (hf : Filter.Tendsto f l (𝓝 f₀)) (i : ι) (j : κ) :
    Filter.Tendsto (fun x => f x i j) l (𝓝 (f₀ i j)) :=
  ((continuous_entry i j).continuousAt.tendsto.comp hf :)

theorem Filter.Tendsto.qmat_adj {f : X → QMat ι κ} {f₀ : QMat ι κ}
    (hf : Filter.Tendsto f l (𝓝 f₀)) :
    Filter.Tendsto (fun x => (f x).adj) l (𝓝 ((f₀).adj)) :=
  (continuous_adj.continuousAt.tendsto.comp hf :)

theorem Filter.Tendsto.qmat_mul {f : X → QMat ι κ} {f₀ : QMat ι κ} {g : X → QMat κ γ} {g₀ : QMat κ γ}
    (hf : Filter.Tendsto f l (𝓝 f₀)) (hg : Filter.Tendsto g l (𝓝 g₀)) :
    Filter.Tendsto (fun x => f x * g x) l (𝓝 (f₀ * g₀)) :=
  (continuous_mul.continuousAt.tendsto.comp (hf.prodMk_nhds hg) :)

theorem Filter.Tendsto.qmat_tr [Finite ι] {f : X → QMat ι ι} {f₀ : QMat ι ι}
    (hf : Filter.Tendsto f l (𝓝 f₀)) :
    Filter.Tendsto (fun x => (f x).tr) l (𝓝 ((f₀).tr)) :=
  (continuous_tr.continuousAt.tendsto.comp hf :)

theorem Filter.Tendsto.qmat_tr_mul {f : X → QMat ι κ} {f₀ : QMat ι κ} {g : X → QMat κ ι} {g₀ : QMat κ ι}
    (hf : Filter.Tendsto f l (𝓝 f₀)) (hg : Filter.Tendsto g l (𝓝 g₀)) :
    Filter.Tendsto (fun x => (f x * g x).tr) l (𝓝 ((f₀ * g₀).tr)) :=
  (continuous_tr_mul.continuousAt.tendsto.comp (hf.prodMk_nhds hg) :)

end

section

variable {X : Type*} [TopologicalSpace X]

theorem Continuous.qmat_entry {f : X → QMat ι κ}
    (hf : Continuous f) (i : ι) (j : κ) :
    Continuous (fun x => f x i j) :=
  ((continuous_entry i j).comp hf :)

theorem Continuous.qmat_adj {f : X → QMat ι κ}
    (hf : Continuous f) :
    Continuous (fun x => (f x).adj) :=
  (continuous_adj.comp hf :)

theorem Continuous.qmat_mul {f : X → QMat ι κ} {g : X → QMat κ γ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x * g x) :=
  (continuous_mul.comp (hf.prodMk hg) :)

theorem Continuous.qmat_tr [Finite ι] {f : X → QMat ι ι}
    (hf : Continuous f) :
    Continuous (fun x => (f x).tr) :=
  (continuous_tr.comp hf :)

theorem Continuous.qmat_tr_mul {f : X → QMat ι κ} {g : X → QMat κ ι}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => (f x * g x).tr) :=
  (continuous_tr_mul.comp (hf.prodMk hg) :)

end

section

variable {X : Type*} [TopologicalSpace X] {x₀ : X}

theorem ContinuousAt.qmat_entry {f : X → QMat ι κ}
    (hf : ContinuousAt f x₀) (i : ι) (j : κ) :
    ContinuousAt (fun x => f x i j) x₀ :=
  ((continuous_entry i j).continuousAt.comp hf :)

theorem ContinuousAt.qmat_adj {f : X → QMat ι κ}
    (hf : ContinuousAt f x₀) :
    ContinuousAt (fun x => (f x).adj) x₀ :=
  (continuous_adj.continuousAt.comp hf :)

theorem ContinuousAt.qmat_mul {f : X → QMat ι κ} {g : X → QMat κ γ}
    (hf : ContinuousAt f x₀) (hg : ContinuousAt g x₀) :
    ContinuousAt (fun x => f x * g x) x₀ :=
  (continuous_mul.continuousAt.comp (hf.prodMk hg) :)

theorem ContinuousAt.qmat_tr [Finite ι] {f : X → QMat ι ι}
    (hf : ContinuousAt f x₀) :
    ContinuousAt (fun x => (f x).tr) x₀ :=
  (continuous_tr.continuousAt.comp hf :)

theorem ContinuousAt.qmat_tr_mul {f : X → QMat ι κ} {g : X → QMat κ ι}
    (hf : ContinuousAt f x₀) (hg : ContinuousAt g x₀) :
    ContinuousAt (fun x => (f x * g x).tr) x₀ :=
  (continuous_tr_mul.continuousAt.comp (hf.prodMk hg) :)

end

section

variable {X : Type*} [TopologicalSpace X] {s : Set X} {x₀ : X}

theorem ContinuousWithinAt.qmat_entry {f : X → QMat ι κ}
    (hf : ContinuousWithinAt f s x₀) (i : ι) (j : κ) :
    ContinuousWithinAt (fun x => f x i j) s x₀ :=
  ((continuous_entry i j).continuousAt.comp_continuousWithinAt hf :)

theorem ContinuousWithinAt.qmat_adj {f : X → QMat ι κ}
    (hf : ContinuousWithinAt f s x₀) :
    ContinuousWithinAt (fun x => (f x).adj) s x₀ :=
  (continuous_adj.continuousAt.comp_continuousWithinAt hf :)

theorem ContinuousWithinAt.qmat_mul {f : X → QMat ι κ} {g : X → QMat κ γ}
    (hf : ContinuousWithinAt f s x₀) (hg : ContinuousWithinAt g s x₀) :
    ContinuousWithinAt (fun x => f x * g x) s x₀ :=
  (continuous_mul.continuousAt.comp_continuousWithinAt (hf.prodMk hg) :)

theorem ContinuousWithinAt.qmat_tr [Finite ι] {f : X → QMat ι ι}
    (hf : ContinuousWithinAt f s x₀) :
    ContinuousWithinAt (fun x => (f x).tr) s x₀ :=
  (continuous_tr.continuousAt.comp_continuousWithinAt hf :)

theorem ContinuousWithinAt.qmat_tr_mul {f : X → QMat ι κ} {g : X → QMat κ ι}
    (hf : ContinuousWithinAt f s x₀) (hg : ContinuousWithinAt g s x₀) :
    ContinuousWithinAt (fun x => (f x * g x).tr) s x₀ :=
  (continuous_tr_mul.continuousAt.comp_continuousWithinAt (hf.prodMk hg) :)

end

section

variable {X : Type*} [TopologicalSpace X] {s : Set X}

theorem ContinuousOn.qmat_entry {f : X → QMat ι κ}
    (hf : ContinuousOn f s) (i : ι) (j : κ) :
    ContinuousOn (fun x => f x i j) s :=
  ((continuous_entry i j).comp_continuousOn hf :)

theorem ContinuousOn.qmat_adj {f : X → QMat ι κ}
    (hf : ContinuousOn f s) :
    ContinuousOn (fun x => (f x).adj) s :=
  (continuous_adj.comp_continuousOn hf :)

theorem ContinuousOn.qmat_mul {f : X → QMat ι κ} {g : X → QMat κ γ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => f x * g x) s :=
  (continuous_mul.comp_continuousOn (hf.prodMk hg) :)

theorem ContinuousOn.qmat_tr [Finite ι] {f : X → QMat ι ι}
    (hf : ContinuousOn f s) :
    ContinuousOn (fun x => (f x).tr) s :=
  (continuous_tr.comp_continuousOn hf :)

theorem ContinuousOn.qmat_tr_mul {f : X → QMat ι κ} {g : X → QMat κ ι}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => (f x * g x).tr) s :=
  (continuous_tr_mul.comp_continuousOn (hf.prodMk hg) :)

end

end
namespace Conjectures.Bsd.SeedEcTower.QMat
variable {ι κ γ δ : Type}
open scoped RealInnerProductSpace
section Continuity
open scoped Topology
theorem continuous_single (i : ι) (j : κ) :
    Continuous (single i j) := by
  simp_rw [show single i j = _ from funext (single_eq i j)]
  exact (continuous_const.qmat_mul continuous_scalar).qmat_mul continuous_const

theorem isClosed_rows (s : Finset ι) : IsClosed {A : QMat ι κ | A.Rows s} := by
  simp_rw [← diagId_mul_eq_self]
  exact isClosed_eq (continuous_const.qmat_mul continuous_id) continuous_id

theorem isClosed_cols (t : Finset κ) : IsClosed {A : QMat ι κ | A.Cols t} := by
  simp_rw [← mul_diagId_eq_self]
  exact isClosed_eq (continuous_id.qmat_mul continuous_const) continuous_id

theorem isClosed_on (s : Finset ι) : IsClosed {A : QMat ι ι | A.On s} :=
  (isClosed_rows s).inter (isClosed_cols s)

theorem continuousOn_tr_rows (s : Finset ι) :
    ContinuousOn tr {A : QMat ι ι | A.Rows s} := by
  have h := (continuous_const (y := diagId s)).qmat_tr_mul continuous_id
  refine h.continuousOn.congr ?_
  intro A hA
  simp only [id_eq, Rows.diagId_mul hA]

theorem continuousOn_tr_cols (s : Finset ι) :
    ContinuousOn tr {A : QMat ι ι | A.Cols s} := by
  have h := continuous_id.qmat_tr_mul (continuous_const (y := diagId s))
  refine h.continuousOn.congr ?_
  intro A hA
  simp only [id_eq, Cols.mul_diagId hA]

theorem continuousOn_tr_on (s : Finset ι) :
    ContinuousOn tr {A : QMat ι ι | A.On s} :=
  (continuousOn_tr_rows s).mono fun _ h => h.1

end Continuity

section Finite

variable [Finite ι] [Finite κ]

instance : ProperSpace (QMat ι κ) := FiniteDimensional.proper ℝ _

end Finite

section Supported

theorem norm_adj_pick_mul (s : Finset ι) (A : QMat (↑s) κ) :
    ‖(pick s).adj * A‖ = ‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← tr_adj_mul_self, adj_mul, adj_adj, mul_assoc, ← mul_assoc (pick s),
    pick_mul_adj, one_mul, tr_adj_mul_self]

theorem norm_mul_pick (t : Finset κ) (A : QMat ι (↑t)) :
    ‖A * pick t‖ = ‖A‖ := by
  rw [← norm_adj, adj_mul, norm_adj_pick_mul, norm_adj]

def supported (s : Finset ι) (t : Finset κ) : Submodule ℝ (QMat ι κ) :=
  { carrier := {A | A.Rows s ∧ A.Cols t},
    zero_mem' := ⟨rows_zero _, cols_zero _⟩, add_mem' h k := ⟨h.1.add k.1, h.2.add k.2⟩
    smul_mem' _ _ h := ⟨h.1.smul _, h.2.smul _⟩ }

@[simp] theorem mem_supported {A : QMat ι κ} {s t} :
    A ∈ supported s t ↔ A.Rows s ∧ A.Cols t := Iff.rfl

variable (s : Finset ι) (t : Finset κ)

def supportedEquiv : QMat (↑s) (↑t) ≃ₗᵢ[ℝ] supported s t where
  toFun A := ⟨(pick s).adj * A * pick t,
    ((cols_pick s).adj.mul _).mul _, (cols_pick t).mul _⟩
  invFun A := pick s * A.val * (pick t).adj
  left_inv A := by
    change pick s * ((pick s).adj * A * pick t) * (pick t).adj = A
    rw [← mul_assoc (pick s), ← mul_assoc (pick s), pick_mul_adj, one_mul,
      mul_assoc, pick_mul_adj, mul_one]
  right_inv A := by
    apply Subtype.ext
    change (pick s).adj * (pick s * A.val * (pick t).adj) * pick t = A.val
    obtain ⟨h, k⟩ := mem_supported.mp A.prop
    rw [← mul_assoc (pick s).adj, ← mul_assoc (pick s).adj, adj_mul_pick, h.diagId_mul,
      mul_assoc, adj_mul_pick, k.mul_diagId]
  map_add' A B := by
    apply Subtype.ext
    change (pick s).adj * (A+B) * pick t = (pick s).adj * A * pick t + (pick s).adj * B * pick t
    rw [mul_add, add_mul]
  map_smul' r A := by
    apply Subtype.ext
    change (pick s).adj * (r • A) * pick t = r • ((pick s).adj * A * pick t)
    rw [mul_smul, smul_mul]
  norm_map' A := by
    change ‖(pick s).adj * A * pick t‖ = ‖A‖
    rw [norm_mul_pick, norm_adj_pick_mul]

@[simp] theorem supportedEquiv_apply_val (A : QMat (↑s) (↑t)) :
    (supportedEquiv s t A).val = (pick s).adj * A * pick t := rfl

@[simp] theorem supportedEquiv_symm_apply (A : supported s t) :
    (supportedEquiv s t).symm A = pick s * A.val * (pick t).adj := rfl

instance : FiniteDimensional ℝ (supported s t) :=
  (supportedEquiv s t).toLinearEquiv.finiteDimensional

theorem finrank_supported :
    Module.finrank ℝ (supported s t) = 4 * s.card * t.card := by
  rw [← (supportedEquiv s t).toLinearEquiv.finrank_eq, finrank]
  simp

end Supported

end Conjectures.Bsd.SeedEcTower.QMat

end

end


/- Adapted from HMat/Analysis.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

open scoped Quaternion

open Filter Topology

open scoped RealInnerProductSpace

namespace HMat

variable {ι κ : Type}

instance : NormedAddCommGroup (HMat ι) :=
  NormedAddCommGroup.induced _ _ matLinear mat_injective

instance : InnerProductSpace ℝ (HMat ι) :=
  InnerProductSpace.induced matLinear

instance [Finite ι] : FiniteDimensional ℝ (HMat ι) :=
  FiniteDimensional.of_injective matLinear mat_injective

instance [Finite ι] : ProperSpace (HMat ι) :=
  FiniteDimensional.proper ℝ _

@[simp] theorem norm_mat (A : HMat ι) : ‖A.mat‖ = ‖A‖ := rfl

@[simp] theorem inner_mat (A B : HMat ι) : ⟪A.mat, B.mat⟫ = ⟪A, B⟫ := rfl

theorem inner_eq_tr (A B : HMat ι) : ⟪A, B⟫ = (A.mat * B.mat).tr := by
  rw [← inner_mat, QMat.inner_def, adj_mat]

theorem norm_entry_le (A : HMat ι) (i j) : ‖A i j‖ ≤ ‖A‖ :=
  A.mat.norm_entry_le i j

theorem mat_isometry : Isometry (mat : HMat ι → QMat ι ι) := fun _ _ => rfl

def matL : HMat ι →L[ℝ] QMat ι ι :=
  ⟨matLinear, mat_isometry.continuous⟩

@[simp] theorem matL_apply (A : HMat ι) : matL A = A.mat := rfl

section Continuity

variable {X : Type*}

theorem tendsto_iff_mat {f : X → HMat ι} {l : Filter X} {A : HMat ι} :
    Tendsto f l (𝓝 A) ↔ Tendsto (fun x => (f x).mat) l (𝓝 A.mat) :=
  mat_isometry.tendsto_nhds_iff

theorem continuous_iff_mat [TopologicalSpace X] {f : X → HMat ι} :
    Continuous f ↔ Continuous (fun x => (f x).mat) :=
  mat_isometry.isEmbedding.isInducing.continuous_iff

theorem continuous_mat : Continuous (mat : HMat ι → QMat ι ι) :=
  matL.continuous

theorem continuous_diagonal (i : ι) :
    Continuous (fun A : HMat ι => A.diagonal i) :=
  Quaternion.continuous_re.comp ((QMat.continuous_entry i i).comp continuous_mat)

theorem continuous_tr [Finite ι] : Continuous (tr : HMat ι → ℝ) :=
  QMat.continuous_tr.comp continuous_mat

theorem continuous_quad :
    Continuous (fun p : HMat ι × QCol ι => p.1.quad p.2) := by
  unfold quad
  exact (continuous_snd.qmat_adj.qmat_mul (continuous_mat.comp continuous_fst)).qmat_tr_mul continuous_snd

theorem continuous_pull :
    Continuous (fun p : HMat ι × QMat ι κ => p.1.pull p.2) := by
  rw [continuous_iff_mat]
  simp only [mat_pull]
  exact (continuous_snd.qmat_adj.qmat_mul (continuous_mat.comp continuous_fst)).qmat_mul continuous_snd

theorem continuous_push :
    Continuous (fun p : HMat ι × QMat κ ι => p.1.push p.2) := by
  rw [continuous_iff_mat]
  simp only [mat_push]
  exact (continuous_snd.qmat_mul (continuous_mat.comp continuous_fst)).qmat_mul continuous_snd.qmat_adj

theorem continuous_select [Finite κ] (f : κ → ι) :
    Continuous (fun A : HMat ι => A.select f) := by
  unfold select
  have h := (continuous_push (ι := ι) (κ := κ)).comp ((continuous_id (X := HMat ι)).prodMk (continuous_const (y := QMat.select f)))
  exact h

theorem continuous_restr (s : Finset ι) :
    Continuous (fun A : HMat ι => A.restr s) :=
  continuous_select _

theorem continuous_scalar : Continuous scalar := by
  rw [continuous_iff_mat]
  simp only [mat_scalar, QMat.scalar_real]
  fun_prop



end Continuity

end HMat

variable {ι κ : Type} {X : Type*}

namespace QMat

theorem continuous_sq : Continuous (sq : QMat ι κ → HMat κ) := by
  rw [HMat.continuous_iff_mat]
  simp only [HMat.mat_sq]
  exact continuous_id.qmat_adj.qmat_mul continuous_id

theorem continuous_cov : Continuous (cov : QMat ι κ → HMat ι) := by
  rw [HMat.continuous_iff_mat]
  simp only [HMat.mat_cov]
  exact continuous_id.qmat_mul continuous_id.qmat_adj

theorem continuous_herm : Continuous (herm : QMat ι ι → HMat ι) := by
  rw [HMat.continuous_iff_mat]
  simp only [HMat.mat_herm]
  exact (continuous_const (y := (2:ℝ)⁻¹)).smul ((continuous_id (X := QMat ι ι)).add (continuous_adj (ι := ι) (κ := ι)))

theorem tendsto_iff_apply [Finite ι] [Finite κ] {f : X → QMat ι κ} {l : Filter X} {A} :
    Tendsto f l (𝓝 A) ↔ ∀ i j, Tendsto (fun x => f x i j) l (𝓝 (A i j)) := by
  constructor
  · exact fun h i j => h.qmat_entry i j
  · intro h
    let := Fintype.ofFinite ι
    let := Fintype.ofFinite κ
    have H (B : QMat ι κ) : ∑ i, ∑ j, single i j (B i j) = B :=
      sum_single (rows_univ _) (cols_univ _)
    have t : Tendsto (fun x => ∑ i, ∑ j, single i j (f x i j)) l
        (𝓝 (∑ i, ∑ j, single i j (A i j))) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        ((continuous_single i j).continuousAt.tendsto.comp (h i j) :)
    simpa only [H] using t

theorem continuous_iff_apply [Finite ι] [Finite κ] [TopologicalSpace X] {f : X → QMat ι κ} :
    Continuous f ↔ ∀ i j, Continuous (fun x => f x i j) := by
  constructor
  · exact fun h i j => (continuous_entry i j).comp h
  · exact fun h => continuous_iff_continuousAt.mpr fun _ =>
      tendsto_iff_apply.mpr fun i j => (h i j).continuousAt

theorem continuous_diag [Finite ι] : Continuous (diag : (ι → ℍ) → QMat ι ι) := by
  classical
  refine continuous_iff_apply.mpr fun i j => ?_
  simp only [diag_apply]
  by_cases h : i = j
  · simp only [ite_eq_left h]
    fun_prop
  · simp only [ite_eq_right h]
    fun_prop

end QMat

namespace HMat

theorem tendsto_iff_apply [Finite ι] {f : X → HMat ι} {l : Filter X} {A} :
    Tendsto f l (𝓝 A) ↔ ∀ i j, Tendsto (fun x => f x i j) l (𝓝 (A i j)) :=
  tendsto_iff_mat.trans QMat.tendsto_iff_apply

theorem continuous_iff_apply [Finite ι] [TopologicalSpace X] {f : X → HMat ι} :
    Continuous f ↔ ∀ i j, Continuous (fun x => f x i j) :=
  continuous_iff_mat.trans QMat.continuous_iff_apply

theorem continuous_diag [Finite ι] : Continuous (diag : (ι → ℝ) → HMat ι) := by
  rw [continuous_iff_mat]
  simp only [mat_diag]
  exact QMat.continuous_diag.comp
    (continuous_pi fun i => Quaternion.continuous_coe.comp (continuous_apply i))

def supported (s : Finset ι) : Submodule ℝ (HMat ι) :=
  (QMat.supported s s).comap matLinear

@[simp] theorem mem_supported {s : Finset ι} {A} :
    A ∈ supported s ↔ A.On s := Iff.rfl

instance (s : Finset ι) : FiniteDimensional ℝ (supported s) :=
  FiniteDimensional.of_injective
    ((matLinear.comp (supported s).subtype).codRestrict
      (QMat.supported s s) (fun x => x.property))
    (fun _ _ h => Subtype.ext (mat_injective (congrArg Subtype.val h)))

theorem isClosed_on (s : Finset ι) : IsClosed {A : HMat ι | A.On s} :=
  (QMat.isClosed_on s).preimage continuous_mat

theorem quad_eq_inner (A : HMat ι) (x : QCol ι) :
    A.quad x = ⟪x, A.mat * x⟫ := by
  rw [quad, QMat.inner_eq_tr, QMat.mul_assoc]

theorem inner_mul_comm (A : HMat ι) (x y : QCol ι) :
    ⟪x, A.mat * y⟫ = ⟪y, A.mat * x⟫ := by
  rw [real_inner_comm, QMat.inner_mul_left, adj_mat]

theorem quad_add (A : HMat ι) (x y : QCol ι) :
    A.quad (x+y) = A.quad x + 2 * ⟪x, A.mat * y⟫ + A.quad y := by
  simp only [quad_eq_inner, QMat.mul_add, inner_add_left, inner_add_right]
  rw [A.inner_mul_comm y x]
  ring

@[simp] theorem quad_smul (A : HMat ι) (t : ℝ) (x : QCol ι) :
    A.quad (t • x) = t ^ 2 * A.quad x := by
  rw [quad_eq_inner, quad_eq_inner, QMat.mul_smul,
    real_inner_smul_left, real_inner_smul_right, pow_two, mul_assoc]

variable {A : HMat ι}

theorem inner_mul_sq_le (h : 0 ≤ A) (x y : QCol ι) :
    ⟪x, A.mat * y⟫ ^ 2 ≤ A.quad x * A.quad y := by
  have d : discrim (A.quad x) (2 * ⟪x, A.mat * y⟫) (A.quad y) ≤ 0 := by
    refine discrim_le_zero fun t => (quad_nonneg h (t • x + y)).trans_eq ?_
    rw [quad_add, quad_smul, real_inner_smul_left]
    ring
  unfold discrim at d
  linarith only [d]

theorem quad_eq_zero (h : 0 ≤ A) {x : QCol ι} :
    A.quad x = 0 ↔ A.mat * x = 0 := by
  constructor
  · intro hx
    have h' := inner_mul_sq_le h (A.mat * x) x
    rw [hx, mul_zero] at h'
    exact inner_self_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h' (sq_nonneg _)))
  · intro hx
    rw [quad_eq_inner, hx, inner_zero_right]

theorem eq_zero_of_quad (h : ∀ x, A.quad x = 0) : A = 0 := by
  have ha : 0 ≤ A := nonneg_iff.mpr fun x => (h x).ge
  apply ext
  apply QMat.ext_col
  intro j
  rw [mat_zero, QMat.zero_mul]
  exact (quad_eq_zero ha).mp (h _)

theorem eq_of_quad {B : HMat ι} (h : ∀ x, A.quad x = B.quad x) : A = B :=
  sub_eq_zero.mp (eq_zero_of_quad fun x => by rw [sub_quad, h, sub_self])

instance : PartialOrder (HMat ι) where
  le_antisymm _ _ h h' := eq_of_quad fun x => (h x).antisymm (h' x)

instance : OrderClosedTopology (HMat ι) where
  isClosed_le' := by
    simp_rw [le_iff, Set.ofPred_forall]
    have hc (x : QCol ι) : Continuous (fun A : HMat ι => A.quad x) :=
      by
        have h := (continuous_quad (ι := ι)).comp ((continuous_id (X := HMat ι)).prodMk (continuous_const (y := x)))
        exact h
    exact isClosed_iInter fun x => isClosed_le ((hc x).comp continuous_fst) ((hc x).comp continuous_snd)

instance : PosSMulMono ℚ (HMat ι) where
  smul_le_smul_of_nonneg_left q h A B h' := by
    rw [← Rat.cast_smul_eq_qsmul ℝ, ← Rat.cast_smul_eq_qsmul ℝ q B]
    exact smul_le_smul_of_nonneg_left h' (by exact_mod_cast h)

instance : PosSMulStrictMono ℝ (HMat ι) := PosSMulMono.toPosSMulStrictMono

instance : PosSMulStrictMono ℚ (HMat ι) := PosSMulMono.toPosSMulStrictMono

instance : IsStrictOrderedModule ℝ (HMat ι) where

instance : IsStrictOrderedModule ℚ (HMat ι) where

end HMat

end Conjectures.Bsd.SeedEcTower

end

end


section
open Conjectures.Bsd.SeedEcTower Conjectures.Bsd.SeedEcTower.HMat Filter
open scoped Topology
variable {ι : Type} {X : Type*}
theorem Filter.Tendsto.hmat_mat {f : X → HMat ι} {l : Filter X} {A}
    (hf : Tendsto f l (𝓝 A)) :
    Tendsto (fun x => (f x).mat) l (𝓝 A.mat) :=
  tendsto_iff_mat.mp hf
end
/- Adapted from HMat/Basic.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

open scoped Quaternion

open scoped RealInnerProductSpace

variable {ι κ γ : Type}

namespace HMat

section

def trLinear : HMat ι →ₗ[ℝ] ℝ := QMat.trLinear.comp matLinear

@[simp] theorem trLinear_apply (A : HMat ι) :
    trLinear A = tr A := rfl

@[simp] theorem tr_zero :
    tr (0 : HMat ι) = 0 := map_zero trLinear

@[simp] theorem tr_add (A B : HMat ι) :
    tr (A+B) = tr A + tr B := map_add trLinear A B

@[simp] theorem tr_neg (A : HMat ι) :
    tr (-A) = -tr A := map_neg trLinear A

@[simp] theorem tr_sub (A B : HMat ι) :
    tr (A-B) = tr A - tr B := map_sub trLinear A B

@[simp] theorem tr_smul (t : ℝ) (A : HMat ι) :
    tr (t • A) = t * tr A := map_smul trLinear t A

theorem tr_sum {α : Type*} (s : Finset α) (a : α → HMat ι) :
    tr (∑ i ∈ s, a i) = ∑ i ∈ s, tr (a i) := map_sum trLinear _ _

end

section

variable (i : ι)

def diagonalL : HMat ι →L[ℝ] ℝ where
  toFun A := A.diagonal i
  map_add' _ _ := by simp [diagonal]
  map_smul' _ _ := by simp [diagonal]
  cont := continuous_diagonal i

@[simp] theorem diagonalL_apply (A : HMat ι) :
    diagonalL i A = diagonal A i := rfl

@[simp] theorem diagonal_zero :
    diagonal (0 : HMat ι) i = 0 := map_zero (diagonalL i)

@[simp] theorem diagonal_add (A B : HMat ι) :
    diagonal (A+B) i = diagonal A i + diagonal B i := map_add (diagonalL i) A B

@[simp] theorem diagonal_neg (A : HMat ι) :
    diagonal (-A) i = -diagonal A i := map_neg (diagonalL i) A

@[simp] theorem diagonal_sub (A B : HMat ι) :
    diagonal (A-B) i = diagonal A i - diagonal B i := map_sub (diagonalL i) A B

@[simp] theorem diagonal_smul (t : ℝ) (A : HMat ι) :
    diagonal (t • A) i = t * diagonal A i := map_smul (diagonalL i) t A

theorem diagonal_sum {α : Type*} (s : Finset α) (a : α → HMat ι) :
    diagonal (∑ j ∈ s, a j) i = ∑ j ∈ s, diagonal (a j) i := map_sum (diagonalL i) _ _

end

section

variable (M : QMat ι κ)

def pullL : HMat ι →L[ℝ] HMat κ where
  toFun A := A.pull M
  map_add' _ _ := ext (by simp only [mat_pull, mat_add, QMat.mul_add, QMat.add_mul])
  map_smul' _ _ := ext (by simp)
  cont := by
    have h := (continuous_pull (ι := ι) (κ := κ)).comp ((continuous_id (X := HMat ι)).prodMk (continuous_const (y := M)))
    exact h

@[simp] theorem pullL_apply (A : HMat ι) :
    pullL M A = pull A M := rfl

@[simp] theorem zero_pull :
    pull (0 : HMat ι) M = 0 := map_zero (pullL M)

@[simp] theorem add_pull (A B : HMat ι) :
    pull (A+B) M = pull A M + pull B M := map_add (pullL M) A B

@[simp] theorem neg_pull (A : HMat ι) :
    pull (-A) M = -pull A M := map_neg (pullL M) A

@[simp] theorem sub_pull (A B : HMat ι) :
    pull (A-B) M = pull A M - pull B M := map_sub (pullL M) A B

@[simp] theorem smul_pull (t : ℝ) (A : HMat ι) :
    pull (t • A) M = t • pull A M := map_smul (pullL M) t A

theorem sum_pull {α : Type*} (s : Finset α) (a : α → HMat ι) :
    pull (∑ i ∈ s, a i) M = ∑ i ∈ s, pull (a i) M := map_sum (pullL M) _ _

end

section

variable (M : QMat κ ι)

def pushL : HMat ι →L[ℝ] HMat κ where
  toFun A := A.push M
  map_add' _ _ := ext (by simp only [mat_push, mat_add, QMat.mul_add, QMat.add_mul])
  map_smul' _ _ := ext (by simp)
  cont := by
    have h := (continuous_push (ι := ι) (κ := κ)).comp ((continuous_id (X := HMat ι)).prodMk (continuous_const (y := M)))
    exact h

@[simp] theorem pushL_apply (A : HMat ι) :
    pushL M A = push A M := rfl

@[simp] theorem zero_push :
    push (0 : HMat ι) M = 0 := map_zero (pushL M)

@[simp] theorem add_push (A B : HMat ι) :
    push (A+B) M = push A M + push B M := map_add (pushL M) A B

@[simp] theorem neg_push (A : HMat ι) :
    push (-A) M = -push A M := map_neg (pushL M) A

@[simp] theorem sub_push (A B : HMat ι) :
    push (A-B) M = push A M - push B M := map_sub (pushL M) A B

@[simp] theorem smul_push (t : ℝ) (A : HMat ι) :
    push (t • A) M = t • push A M := map_smul (pushL M) t A

theorem sum_push {α : Type*} (s : Finset α) (a : α → HMat ι) :
    push (∑ i ∈ s, a i) M = ∑ i ∈ s, push (a i) M := map_sum (pushL M) _ _

end

section

variable [Finite κ] (f : κ → ι)

def selectL : HMat ι →L[ℝ] HMat κ := pushL (QMat.select f)

@[simp] theorem selectL_apply (A : HMat ι) :
    selectL f A = select A f := rfl

@[simp] theorem zero_select :
    select (0 : HMat ι) f = 0 := map_zero (selectL f)

@[simp] theorem add_select (A B : HMat ι) :
    select (A+B) f = select A f + select B f := map_add (selectL f) A B

@[simp] theorem neg_select (A : HMat ι) :
    select (-A) f = -select A f := map_neg (selectL f) A

@[simp] theorem sub_select (A B : HMat ι) :
    select (A-B) f = select A f - select B f := map_sub (selectL f) A B

@[simp] theorem smul_select (t : ℝ) (A : HMat ι) :
    select (t • A) f = t • select A f := map_smul (selectL f) t A

theorem sum_select {α : Type*} (s : Finset α) (a : α → HMat ι) :
    select (∑ i ∈ s, a i) f = ∑ i ∈ s, select (a i) f := map_sum (selectL f) _ _

end

@[simp] theorem pull_adj (A : HMat ι) (M : QMat κ ι) :
    A.pull M.adj = A.push M := ext (by simp)

@[simp] theorem push_adj (A : HMat ι) (M : QMat ι κ) :
    A.push M.adj = A.pull M := ext (by simp)

@[simp] theorem pull_zero (A : HMat ι) : A.pull (0 : QMat ι κ) = 0 := ext (by simp)

@[simp] theorem push_zero (A : HMat ι) : A.push (0 : QMat κ ι) = 0 := ext (by simp)

@[simp] theorem pull_one [Finite ι] (A : HMat ι) :
    A.pull (1 : QMat ι ι) = A := ext (by simp)

@[simp] theorem push_one [Finite ι] (A : HMat ι) :
    A.push (1 : QMat ι ι) = A := ext (by simp)

theorem pull_mul (A : HMat ι) (M : QMat ι κ) (N : QMat κ γ) :
    A.pull (M * N) = (A.pull M).pull N :=
  ext (by simp [QMat.mul_assoc])

theorem push_mul (A : HMat ι) (M : QMat γ κ) (N : QMat κ ι) :
    A.push (M * N) = (A.push N).push M :=
  ext (by simp [QMat.mul_assoc])

@[simp] theorem pull_quad (A : HMat ι) (M : QMat ι κ) (x : QCol κ) :
    (A.pull M).quad x = A.quad (M * x) := by simp [quad, QMat.mul_assoc]

@[simp] theorem push_quad (A : HMat ι) (M : QMat κ ι) (x : QCol κ) :
    (A.push M).quad x = A.quad (M.adj * x) := by rw [← pull_adj, pull_quad]

theorem inner_pull (A : HMat ι) (M : QMat ι κ) (B : HMat κ) :
    ⟪A.pull M, B⟫ = ⟪A, B.push M⟫ := by
  rw [inner_eq_tr, inner_eq_tr, mat_pull, mat_push, QMat.mul_assoc, QMat.mul_assoc,
    QMat.tr_mul_comm]
  simp only [QMat.mul_assoc]

theorem select_apply (A : HMat ι) [Finite κ] (f : κ → ι) (i j) :
    A.select f i j = A (f i) (f j) := by simp

@[simp] theorem diagonal_select (A : HMat ι) [Finite κ] (f : κ → ι) (i) :
    (A.select f).diagonal i = A.diagonal (f i) := by simp [diagonal]

@[simp] theorem select_id (A : HMat ι) [Finite ι] : A.select id = A := ext (by simp)

theorem select_select (A : HMat ι) [Finite κ] [Finite γ] (f : κ → ι) (g : γ → κ) :
    (A.select f).select g = A.select (f ∘ g) :=
  ext_apply fun i j => by rw [select_apply, select_apply, select_apply]; rfl

theorem pull_mono (M : QMat ι κ) : Monotone (fun A => pull A M) := by
  intro A B h x
  rw [pull_quad, pull_quad]
  exact h _

theorem push_mono (M : QMat κ ι) : Monotone (fun A => push A M) := by
  intro A B h x
  rw [push_quad, push_quad]
  exact h _

theorem select_mono [Finite κ] (f : κ → ι) :
    Monotone (fun A => select A f) := push_mono _

variable {A B : HMat ι}

theorem pull_nonneg (h : 0 ≤ A) (M : QMat ι κ) : 0 ≤ A.pull M :=
  (zero_pull M).symm.le.trans (pull_mono M h)

theorem push_nonneg (h : 0 ≤ A) (M : QMat κ ι) : 0 ≤ A.push M :=
  (zero_push M).symm.le.trans (push_mono M h)

theorem select_nonneg (h : 0 ≤ A) [Finite κ] (f : κ → ι) : 0 ≤ A.select f :=
  push_nonneg h _

@[simp] theorem quad_unitCol (A : HMat ι) (i) :
    A.quad (QMat.unitCol i) = A.diagonal i := by
  rw [quad, QMat.tr_fintype]
  simp [diagonal]

theorem diagonal_mono (h : A ≤ B) (i) : A.diagonal i ≤ B.diagonal i := by
  simpa only [quad_unitCol] using h (QMat.unitCol i)

theorem diagonal_nonneg (h : 0 ≤ A) (i) : 0 ≤ A.diagonal i := by
  simpa using diagonal_mono h i

theorem tr_nonneg (h : 0 ≤ A) : 0 ≤ A.tr := by
  obtain ⟨s, hs⟩ := A.mat.exists_rows
  rw [tr, QMat.tr_of_rows hs]
  exact Finset.sum_nonneg fun i _ => diagonal_nonneg h i

theorem tr_mono (h : A ≤ B) : A.tr ≤ B.tr := by
  rw [← sub_nonneg, ← tr_sub]
  exact tr_nonneg (sub_nonneg.mpr h)

theorem tr_fintype [Fintype ι] (A : HMat ι) :
    A.tr = ∑ i, A.diagonal i := A.mat.tr_fintype

@[simp] theorem inner_one [Finite ι] (A : HMat ι) : ⟪A, 1⟫ = A.tr := by
  rw [inner_eq_tr, mat_one, QMat.mul_one]; rfl

@[simp] theorem tr_one [Finite ι] : (1 : HMat ι).tr = Nat.card ι := QMat.tr_one

theorem norm_one [Finite ι] : ‖(1 : HMat ι)‖ = √(Nat.card ι) := QMat.norm_one

@[simp] theorem diagonal_one [Finite ι] (i : ι) : (1 : HMat ι).diagonal i = 1 := by
  classical
  simp [diagonal, QMat.one_apply]

@[simp] theorem one_quad [Finite ι] (x : QCol ι) :
    (1 : HMat ι).quad x = ‖x‖ ^ 2 := by simp [quad]

theorem posDef_one [Finite ι] : (1 : HMat ι).PosDef := by
  intro x hx
  rw [one_quad]
  exact pow_pos (norm_pos_iff.mpr hx) _

instance [Finite ι] : ZeroLEOneClass (HMat ι) := ⟨posDef_one.nonneg⟩

theorem PosDef.of_le (h : A.PosDef) (h' : A ≤ B) : B.PosDef :=
  fun _ hx => lt_of_lt_of_le (h hx) (h' _)

theorem PosDef.smul (h : A.PosDef) {t : ℝ} (ht : 0 < t) : (t • A).PosDef := by
  intro x hx
  rw [smul_quad]
  exact mul_pos ht (h hx)

end HMat

namespace QMat

@[simp] theorem sq_zero : (0 : QMat ι κ).sq = 0 := HMat.ext (by simp)

@[simp] theorem cov_zero : (0 : QMat ι κ).cov = 0 := HMat.ext (by simp)

@[simp] theorem sq_adj (M : QMat ι κ) : M.adj.sq = M.cov := HMat.ext (by simp)

@[simp] theorem cov_adj (M : QMat ι κ) : M.adj.cov = M.sq := HMat.ext (by simp)

@[simp] theorem sq_neg (M : QMat ι κ) : (-M).sq = M.sq := HMat.ext (by simp)

@[simp] theorem cov_neg (M : QMat ι κ) : (-M).cov = M.cov := HMat.ext (by simp)

@[simp] theorem sq_smul (t : ℝ) (M : QMat ι κ) :
    (t • M).sq = t^2 • M.sq := HMat.ext (by simp [pow_two, smul_smul])

@[simp] theorem cov_smul (t : ℝ) (M : QMat ι κ) :
    (t • M).cov = t^2 • M.cov := HMat.ext (by simp [pow_two, smul_smul])

@[simp] theorem sq_quad (M : QMat ι κ) (x) : M.sq.quad x = ‖M * x‖ ^ 2 := by
  rw [HMat.quad, HMat.mat_sq, ← tr_adj_mul_self]
  simp [mul_assoc]

@[simp] theorem cov_quad (M : QMat ι κ) (x) :
    M.cov.quad x = ‖M.adj * x‖ ^ 2 := by rw [← sq_adj, sq_quad]

theorem sq_nonneg (M : QMat ι κ) : 0 ≤ M.sq := by
  rw [HMat.nonneg_iff]
  intro x
  rw [sq_quad]
  positivity

theorem cov_nonneg (M : QMat ι κ) : 0 ≤ M.cov := by
  rw [← sq_adj]
  exact sq_nonneg _

theorem sq_mul (M : QMat ι κ) (N : QMat κ γ) : (M * N).sq = M.sq.pull N :=
  HMat.ext (by simp [mul_assoc])

theorem cov_mul (M : QMat ι κ) (N : QMat κ γ) : (M * N).cov = N.cov.push M :=
  HMat.ext (by simp [mul_assoc])

@[simp] theorem sq_eq_zero (M : QMat ι κ) : M.sq = 0 ↔ M = 0 := by
  rw [← HMat.mat_inj, HMat.mat_sq, HMat.mat_zero, adj_mul_self_eq_zero]

@[simp] theorem cov_eq_zero (M : QMat ι κ) : M.cov = 0 ↔ M = 0 := by
  rw [← HMat.mat_inj, HMat.mat_cov, HMat.mat_zero, mul_self_adj_eq_zero]

end QMat

namespace HMat

@[simp] theorem tr_sq (M : QMat ι κ) : M.sq.tr = ‖M‖ ^ 2 := by simp [tr]

@[simp] theorem tr_cov (M : QMat ι κ) : M.cov.tr = ‖M‖ ^ 2 := by simp [tr]

theorem inner_cov (A : HMat ι) (x : QCol ι) : ⟪A, x.cov⟫ = A.quad x := by
  rw [inner_eq_tr, mat_cov, quad, ← QMat.mul_assoc, QMat.tr_mul_comm, QMat.mul_assoc]

@[simp] theorem norm_cov (x : QCol ι) : ‖x.cov‖ = ‖x‖ ^ 2 := by
  rw [← norm_mat, mat_cov, QMat.norm_col_mul_row, QMat.norm_adj, pow_two]

@[simp] theorem norm_sq (x : QRow ι) : ‖x.sq‖ = ‖x‖ ^ 2 := by
  rw [← QMat.cov_adj, norm_cov, QMat.norm_adj]

theorem abs_quad_le (A : HMat ι) (x) :
    |A.quad x| ≤ ‖A‖ * ‖x‖ ^ 2 := by
  rw [← inner_cov, ← norm_cov]
  exact abs_real_inner_le_norm _ _

theorem le_norm_smul_one [Finite ι] (A : HMat ι) : A ≤ ‖A‖ • (1 : HMat ι) := by
  intro x
  rw [smul_quad, one_quad]
  exact (le_abs_self _).trans (abs_quad_le ..)

theorem le_add_norm [Finite ι] (A B : HMat ι) : A ≤ B + ‖A-B‖ • (1 : HMat ι) := by
  rw [add_comm, ← sub_le_iff_le_add]
  exact le_norm_smul_one _

theorem one_pull [Finite ι] (M : QMat ι κ) :
    (1 : HMat ι).pull M = M.sq := ext (by simp)

theorem one_push [Finite ι] (M : QMat κ ι) :
    (1 : HMat ι).push M = M.cov := ext (by simp)

theorem scalar_eq_smul (x : ℝ) : scalar x = x • (1 : HMat Unit) :=
  ext (by simp)

section

def scalarL : ℝ →L[ℝ] HMat Unit where
  toFun := scalar
  map_add' _ _ := by simp only [scalar_eq_smul, add_smul]
  map_smul' _ _ := by simp [scalar_eq_smul, mul_smul]
  cont := continuous_scalar

@[simp] theorem scalarL_apply (A : ℝ) :
    scalarL A = scalar A := rfl

@[simp] theorem scalar_zero :
    scalar (0 : ℝ) = 0 := map_zero scalarL

@[simp] theorem scalar_add (A B : ℝ) :
    scalar (A+B) = scalar A + scalar B := map_add scalarL A B

@[simp] theorem scalar_neg (A : ℝ) :
    scalar (-A) = -scalar A := map_neg scalarL A

@[simp] theorem scalar_sub (A B : ℝ) :
    scalar (A-B) = scalar A - scalar B := map_sub scalarL A B

theorem scalar_mul (t A : ℝ) :
    scalar (t * A) = t • scalar A := map_smul scalarL t A

theorem scalar_sum {α : Type*} (s : Finset α) (a : α → ℝ) :
    scalar (∑ i ∈ s, a i) = ∑ i ∈ s, scalar (a i) := map_sum scalarL _ _

end

@[simp] theorem scalar_one : scalar 1 = 1 := by rw [scalar_eq_smul, one_smul]

@[simp] theorem diagonal_scalar (x : ℝ) (i) : (scalar x).diagonal i = x := rfl

@[simp] theorem tr_scalar (x : ℝ) : (scalar x).tr = x := by simp [tr_fintype]

@[simp] theorem scalar_diagonal (A : HMat Unit) (i) :
    scalar (A.diagonal i) = A :=
  ext_apply fun _ _ => A.coe_diagonal i

@[simp] theorem scalar_tr (A : HMat Unit) : scalar A.tr = A := by
  simp [tr_fintype]

theorem pull_col (A : HMat ι) (x : QCol ι) : A.pull x = scalar (A.quad x) :=
  (scalar_tr _).symm

@[simp] theorem scalar_le {x y : ℝ} : scalar x ≤ scalar y ↔ x ≤ y := by
  constructor
  · intro h
    simpa using diagonal_mono h ()
  · intro h
    rw [scalar_eq_smul, scalar_eq_smul]
    exact smul_le_smul_of_nonneg_right h zero_le_one

@[simp] theorem scalar_nonneg {x : ℝ} : 0 ≤ scalar x ↔ 0 ≤ x := by
  rw [← scalar_zero, scalar_le]

theorem PosDef.diagonal_pos {A : HMat ι} (h : A.PosDef) (i) :
    0 < A.diagonal i := by
  rw [← quad_unitCol]
  exact h (norm_ne_zero_iff.mp (by simp))

@[simp] theorem posDef_scalar {x : ℝ} : (scalar x).PosDef ↔ 0 < x := by
  constructor
  · intro h
    simpa using h.diagonal_pos ()
  · intro h
    rw [scalar_eq_smul]
    exact posDef_one.smul h

theorem scalar_pull (x : ℝ) (M : QRow ι) :
    (scalar x).pull M = x • M.sq := by rw [scalar_eq_smul, smul_pull, one_pull]

theorem scalar_push (x : ℝ) (M : QCol ι) :
    (scalar x).push M = x • M.cov := by rw [scalar_eq_smul, smul_push, one_push]

end HMat

end Conjectures.Bsd.SeedEcTower

end

end
