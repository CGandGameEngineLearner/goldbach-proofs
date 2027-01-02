import Conjectures.Bsd.S3P761CommonSupply.M08EPolySubstHomog

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/C06/EPoly/Weight.lean (block scaling & operator/polynomial weight). -/

noncomputable section

open scoped RealInnerProductSpace Quaternion
open Conjectures.Bsd.SeedC03 (Color HMat QMat QRow)

namespace Conjectures.Bsd.RadcomMegaC04C06.Eul

/-! ## Block scaling on `QRow ℕ` and `HMat ℕ` -/

/-- Scale columns in `t` of a row vector by `r : ℚ`. -/
def qrowScale (x : QRow ℕ) (t : Finset ℕ) (r : ℚ) : QRow ℕ where
  toMatrix u j := if j ∈ t then (r : ℝ) • x u j else x u j
  isFinite := by
    obtain ⟨s, t', hst⟩ := x.isFinite
    refine ⟨s, t', fun {u j} h => ?_⟩
    by_cases hj : j ∈ t
    · simp only [hj, ↓reduceIte] at h
      exact hst (fun hz => h (by rw [hz, smul_zero]))
    · simp only [hj, ↓reduceIte] at h
      exact hst h

@[simp] lemma qrowScale_apply (x : QRow ℕ) (t : Finset ℕ) (r : ℚ) (u : Unit) (j : ℕ) :
    qrowScale x t r u j = if j ∈ t then (r : ℝ) • x u j else x u j := rfl

/-- Scale rows and columns in `t` of a Hermitian matrix by `r : ℚ`. -/
def hmatScale (W : HMat ℕ) (t : Finset ℕ) (r : ℚ) : HMat ℕ where
  mat :=
    { toMatrix := fun i j =>
        ((if i ∈ t then (r : ℝ) else 1) * (if j ∈ t then (r : ℝ) else 1)) • W.mat i j
      isFinite := by
        obtain ⟨s, t', hst⟩ := W.mat.isFinite
        refine ⟨s, t', fun {i j} h => ?_⟩
        exact hst (fun hz => h (by rw [hz, smul_zero])) }
  adj_mat := by
    apply QMat.ext; intro i j
    change star (((if j ∈ t then (r : ℝ) else 1) * (if i ∈ t then (r : ℝ) else 1)) • W.mat j i) =
      ((if i ∈ t then (r : ℝ) else 1) * (if j ∈ t then (r : ℝ) else 1)) • W.mat i j
    have h := congrArg (fun M : QMat ℕ ℕ => M i j) W.adj_mat
    change star (W.mat j i) = W.mat i j at h
    rw [star_smul, star_trivial, mul_comm, h]

@[simp] lemma hmatScale_apply (W : HMat ℕ) (t : Finset ℕ) (r : ℚ) (i j : ℕ) :
    (hmatScale W t r).mat i j =
      ((if i ∈ t then (r : ℝ) else 1) * (if j ∈ t then (r : ℝ) else 1)) • W.mat i j := rfl

lemma hmatScale_sq (x : QRow ℕ) (t : Finset ℕ) (r : ℚ) :
    (qrowScale x t r).sq = hmatScale x.sq t r := by
  apply HMat.ext; apply QMat.ext; intro i j
  rw [hmatScale_apply]
  change ((qrowScale x t r).adj * qrowScale x t r) i j =
    ((if i ∈ t then (r : ℝ) else 1) * (if j ∈ t then (r : ℝ) else 1)) • (x.adj * x) i j
  rw [QMat.mul_apply, QMat.mul_apply]
  rw [finsum_eq_single _ () (fun k hk => by cases k; exact (hk rfl).elim)]
  rw [finsum_eq_single _ () (fun k hk => by cases k; exact (hk rfl).elim)]
  change star (qrowScale x t r () i) * qrowScale x t r () j =
    ((if i ∈ t then (r : ℝ) else 1) * (if j ∈ t then (r : ℝ) else 1)) • (star (x () i) * x () j)
  rw [qrowScale_apply, qrowScale_apply]
  by_cases hi : i ∈ t <;> by_cases hj : j ∈ t <;>
    simp [hi, hj, star_smul, smul_smul]

lemma qrowScale_sub (x y : QRow ℕ) (t : Finset ℕ) (r : ℚ) :
    qrowScale (x - y) t r = qrowScale x t r - qrowScale y t r := by
  apply QMat.ext; intro u j
  change qrowScale (x - y) t r u j = qrowScale x t r u j - qrowScale y t r u j
  rw [qrowScale_apply, qrowScale_apply, qrowScale_apply]
  by_cases hj : j ∈ t
  · simp [hj, smul_sub]
  · simp [hj]

lemma qrowScale_self {x : QRow ℕ} {t : Finset ℕ} (h : x.Cols t) (r : ℚ) :
    qrowScale x t r = (r : ℝ) • x := by
  apply QMat.ext; intro u j
  rw [qrowScale_apply]
  by_cases hj : j ∈ t
  · simp [hj]
  · have hz : x u j = 0 := by by_contra hne; exact hj (h hne)
    change (if j ∈ t then (r : ℝ) • x u j else x u j) = (r : ℝ) • x u j
    simp [hj, hz]

lemma qrowScale_disjoint {x : QRow ℕ} {s t : Finset ℕ} (h : x.Cols s) (hd : Disjoint s t) (r : ℚ) :
    qrowScale x t r = x := by
  apply QMat.ext; intro u j
  rw [qrowScale_apply]
  by_cases hj : j ∈ t
  · have hns : j ∉ s := Finset.disjoint_right.mp hd hj
    have hz : x u j = 0 := by by_contra hne; exact hns (h hne)
    simp [hj, hz]
  · simp [hj]

lemma hmatScale_self {W : HMat ℕ} {t : Finset ℕ} (h : W.On t) (r : ℚ) :
    hmatScale W t r = ((r : ℝ) ^ 2) • W := by
  apply HMat.ext; apply QMat.ext; intro i j
  rw [hmatScale_apply]
  change ((if i ∈ t then (r : ℝ) else 1) * (if j ∈ t then (r : ℝ) else 1)) • W.mat i j =
    ((r : ℝ) ^ 2) • W.mat i j
  by_cases hi : i ∈ t
  · by_cases hj : j ∈ t
    · simp [hi, hj, pow_two]
    · have hz : W.mat i j = 0 := by by_contra hne; exact hj (h.2 hne)
      simp [hz]
  · have hz : W.mat i j = 0 := by by_contra hne; exact hi (h.1 hne)
    simp [hz]

lemma hmatScale_disjoint {W : HMat ℕ} {s t : Finset ℕ} (h : W.On s) (hd : Disjoint s t) (r : ℚ) :
    hmatScale W t r = W := by
  apply HMat.ext; apply QMat.ext; intro i j
  rw [hmatScale_apply]
  by_cases hi : i ∈ t
  · have hns : i ∉ s := Finset.disjoint_right.mp hd hi
    have hz : W.mat i j = 0 := by by_contra hne; exact hns (h.1 hne)
    simp [hz]
  · by_cases hj : j ∈ t
    · have hns : j ∉ s := Finset.disjoint_right.mp hd hj
      have hz : W.mat i j = 0 := by by_contra hne; exact hns (h.2 hne)
      simp [hz]
    · simp [hi, hj]

lemma hmatScale_union (W : HMat ℕ) {s t : Finset ℕ} (hd : Disjoint s t) (r : ℚ) :
    hmatScale W (s ∪ t) r = hmatScale (hmatScale W s r) t r := by
  apply HMat.ext; apply QMat.ext; intro i j
  rw [hmatScale_apply, hmatScale_apply, hmatScale_apply, smul_smul]
  have hf : ∀ k : ℕ, (if k ∈ s ∪ t then (r : ℝ) else 1) =
      (if k ∈ t then (r : ℝ) else 1) * (if k ∈ s then (r : ℝ) else 1) := fun k => by
    by_cases hk : k ∈ s
    · have hnt : k ∉ t := Finset.disjoint_left.mp hd hk
      simp [hk, hnt]
    · simp [hk]
  rw [hf i, hf j]
  congr 1; ring

private lemma hmatScale_norm_le (t : Finset ℕ) (r : ℚ) (W : HMat ℕ) :
    ‖hmatScale W t r‖ ≤ (max |(r : ℝ)| 1) ^ 2 * ‖W‖ := by
  obtain ⟨s, t', hst⟩ := W.mat.isFinite
  let u := s ∪ t'
  have huR : W.mat.Rows u := fun _ _ h => Finset.mem_union_left _ (hst h).1
  have huC : W.mat.Cols u := fun _ _ h => Finset.mem_union_right _ (hst h).2
  have hsR : (hmatScale W t r).mat.Rows u := fun i j h => by
    rw [hmatScale_apply] at h; exact huR (fun hz => h (by rw [hz, smul_zero]))
  have hsC : (hmatScale W t r).mat.Cols u := fun i j h => by
    rw [hmatScale_apply] at h; exact huC (fun hz => h (by rw [hz, smul_zero]))
  have hnorm_sq : ∀ A : HMat ℕ, A.mat.Rows u → A.mat.Cols u →
      ‖A‖ ^ 2 = ∑ i ∈ u, ∑ j ∈ u, ‖A.mat i j‖ ^ 2 := by
    intro A hR hC
    change ‖A.mat‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq]
    change (A.mat * A.mat.adj).tr = _
    have htr : (A.mat * A.mat.adj).tr = ∑ i ∈ u, ((A.mat * A.mat.adj) i i).re := by
      unfold QMat.tr
      rw [finsum_eq_sum_of_support_subset _ (s := u)]
      intro i hi; by_contra hni; apply hi
      have h0 : (A.mat * A.mat.adj) i i = 0 := by
        rw [QMat.mul_apply, finsum_eq_zero_of_forall_eq_zero]; intro k
        have hk : A.mat i k = 0 := by by_contra hne; exact hni (hR hne)
        simp [hk]
      change ((A.mat * A.mat.adj) i i).re = 0; rw [h0]; rfl
    rw [htr]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [QMat.mul_apply, finsum_eq_sum_of_support_subset _ (s := u)]
    · have hre : ∀ (z : Finset ℕ) (f : ℕ → ℍ), (∑ j ∈ z, f j).re = ∑ j ∈ z, (f j).re := by
        intro z f; classical
        induction z using Finset.induction_on with
        | empty => simp
        | insert a z ha ih => simp [Finset.sum_insert ha, ih]
      rw [hre]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (A.mat i j * star (A.mat i j)).re = ‖A.mat i j‖ ^ 2
      rw [← Quaternion.inner_def, real_inner_self_eq_norm_sq]
    · intro j hj; by_contra hnj; apply hj
      have h0 : A.mat i j = 0 := by by_contra hne; exact hnj (hC hne)
      simp [h0]
  let M := max |(r : ℝ)| 1
  have hM0 : 0 ≤ M := le_trans zero_le_one (le_max_right _ _)
  have hsq : ‖hmatScale W t r‖ ^ 2 ≤ (M ^ 2 * ‖W‖) ^ 2 := by
    rw [mul_pow, hnorm_sq (hmatScale W t r) hsR hsC, hnorm_sq W huR huC, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hmatScale_apply, norm_smul, Real.norm_eq_abs, mul_pow]
    have hcoeff : |(if i ∈ t then (r : ℝ) else 1) * (if j ∈ t then (r : ℝ) else 1)| ≤ M ^ 2 := by
      rw [abs_mul, pow_two]
      have ha : ∀ k : ℕ, |if k ∈ t then (r : ℝ) else 1| ≤ M := fun k => by
        by_cases hk : k ∈ t
        · simp [hk, M]
        · simp [hk, M]
      exact mul_le_mul (ha i) (ha j) (abs_nonneg _) hM0
    have hcoeff_sq : |(if i ∈ t then (r : ℝ) else 1) * (if j ∈ t then (r : ℝ) else 1)| ^ 2 ≤ (M ^ 2) ^ 2 := by
      gcongr
    exact mul_le_mul_of_nonneg_right hcoeff_sq (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg (sq_nonneg _) (norm_nonneg _))

/-- Continuous linear block-scaling map on `HMat ℕ`. -/
def hmatScaleL (t : Finset ℕ) (r : ℚ) : HMat ℕ →L[ℝ] HMat ℕ :=
  LinearMap.mkContinuous
    { toFun := fun W => hmatScale W t r
      map_add' := fun W V => by
        apply HMat.ext; apply QMat.ext; intro i j
        change _ = (hmatScale W t r).mat i j + (hmatScale V t r).mat i j
        rw [hmatScale_apply, hmatScale_apply, hmatScale_apply, ← smul_add]; rfl
      map_smul' := fun c W => by
        apply HMat.ext; apply QMat.ext; intro i j
        change ((if i ∈ t then (r : ℝ) else 1) * (if j ∈ t then (r : ℝ) else 1)) • (c • W.mat i j) =
          c • (((if i ∈ t then (r : ℝ) else 1) * (if j ∈ t then (r : ℝ) else 1)) • W.mat i j)
        rw [smul_comm] }
    ((max |(r : ℝ)| 1) ^ 2) (hmatScale_norm_le t r)

@[simp] lemma hmatScaleL_apply (t : Finset ℕ) (r : ℚ) (W : HMat ℕ) :
    hmatScaleL t r W = hmatScale W t r := rfl

/-! ## `DiffOp.Weight` and `Poly.Weight` -/

namespace DiffOp

lemma push_scaleL_ux (t : Finset ℕ) (r : ℚ) (x : QRow ℕ) :
    push (hmatScaleL t r) (ux x) = ux (qrowScale x t r) := by
  rw [ux, push_d, hmatScaleL_apply, ← hmatScale_sq, ux]

lemma push_scaleL_bra (t : Finset ℕ) (r : ℚ) (x y : QRow ℕ) :
    push (hmatScaleL t r) (bra x y) = bra (qrowScale x t r) (qrowScale y t r) := by
  simp only [bra, map_sub, push_scaleL_ux, qrowScale_sub]

/-- Weight `k` under scaling rows/columns indexed by `t`. -/
def Weight (A : DiffOp (HMat ℕ)) (t : Finset ℕ) (k : ℕ) : Prop :=
  ∀ r : ℚ, push (hmatScaleL t r) A = (r : ℝ) ^ k • A

namespace Weight
variable {s t : Finset ℕ} {k l : ℕ} {A B : DiffOp (HMat ℕ)}

lemma zero : (0 : DiffOp (HMat ℕ)).Weight t k := fun _ => by simp
lemma one : (1 : DiffOp (HMat ℕ)).Weight t 0 := fun _ => by simp
lemma add (ha : A.Weight t k) (hb : B.Weight t k) : (A + B).Weight t k :=
  fun _ => by rw [map_add, ha, hb, smul_add]
lemma neg (ha : A.Weight t k) : (-A).Weight t k := fun _ => by rw [map_neg, ha, smul_neg]
lemma sub (ha : A.Weight t k) (hb : B.Weight t k) : (A - B).Weight t k :=
  fun _ => by rw [map_sub, ha, hb, smul_sub]
lemma smul (ha : A.Weight t k) (a : ℝ) : (a • A).Weight t k :=
  fun _ => by rw [map_smul, ha, smul_comm]
lemma mul (ha : A.Weight t k) (hb : B.Weight t l) : (A * B).Weight t (k + l) :=
  fun _ => by rw [map_mul, ha, hb, smul_mul_smul_comm, pow_add]

lemma d_in {X : HMat ℕ} (hx : X.On t) : (d X).Weight t 2 := by
  intro r
  rw [push_d, hmatScaleL_apply, hmatScale_self hx r, map_smul]

lemma ux_in {x : QRow ℕ} (hx : x.Cols t) : (ux x).Weight t 2 := d_in hx.sq'

lemma bra_left {x y : QRow ℕ} (hx : x.Cols t) (hy : y.Cols s) (hd : Disjoint s t) :
    (bra x y).Weight t 1 := fun r => by
  rw [push_scaleL_bra, qrowScale_self hx, qrowScale_disjoint hy hd, bra_smul_left, pow_one]

lemma bra_right {x y : QRow ℕ} (hx : x.Cols s) (hy : y.Cols t) (hd : Disjoint s t) :
    (bra x y).Weight t 1 := by
  rw [bra_comm]; exact bra_left hy hx hd

end Weight

lemma On.weight {s t : Finset ℕ} {A : DiffOp (HMat ℕ)} (ha : A.On s) (hd : Disjoint s t) :
    A.Weight t 0 := fun r => by
  rw [pow_zero, one_smul]
  exact ha fun X hx => by rw [hmatScaleL_apply, hmatScale_disjoint hx hd]

end DiffOp

namespace Poly

def scaleBlk (t : Finset ℕ) (r : ℚ) : Poly (HMat ℕ) →ₐ[ℝ] Poly (HMat ℕ) :=
  comp (hmatScaleL t r)

@[simp] lemma scaleBlk_apply (t : Finset ℕ) (r : ℚ) (p : Poly (HMat ℕ)) (W : HMat ℕ) :
    scaleBlk t r p W = p (hmatScale W t r) := by rw [scaleBlk, comp_apply, hmatScaleL_apply]

lemma smul_scaleBlk {t : Finset ℕ} {k : ℕ} {A : DiffOp (HMat ℕ)} (ha : A.Weight t k)
    (p : Poly (HMat ℕ)) (r : ℚ) :
    A • scaleBlk t r p = (r : ℝ) ^ k • scaleBlk t r (A • p) := by
  rw [scaleBlk, smul_comp, ha r, smul_assoc, map_smul]

/-- Polynomial weight `k` under scaling rows/columns indexed by `t`. -/
def Weight (p : Poly (HMat ℕ)) (t : Finset ℕ) (k : ℕ) : Prop :=
  ∀ (r : ℚ) W, p (hmatScale W t r) = (r : ℝ) ^ k * p W

namespace Weight
variable {s t : Finset ℕ} {k l : ℕ} {p : Poly (HMat ℕ)} {A : DiffOp (HMat ℕ)}

lemma zero : (0 : Poly (HMat ℕ)).Weight t k := fun _ _ => by simp
lemma one : (1 : Poly (HMat ℕ)).Weight t 0 := fun _ _ => by simp

lemma union (hs : p.Weight s k) (ht : p.Weight t l) (hd : Disjoint s t) :
    p.Weight (s ∪ t) (k + l) := fun r W => by
  rw [hmatScale_union W hd, ht, hs, pow_add, mul_comm _ ((r : ℝ) ^ l), mul_assoc]

lemma apply_zero (hp : p.Weight t k) (hk : k ≠ 0) {W : HMat ℕ}
    (hw : W.On s) (hd : Disjoint s t) : p W = 0 := by
  have h := hp 0 W
  rwa [hmatScale_disjoint hw hd, Rat.cast_zero, zero_pow hk, zero_mul] at h

lemma scaleBlk_eq (hp : p.Weight t k) (r : ℚ) : scaleBlk t r p = (r : ℝ) ^ k • p := by
  ext W; rw [scaleBlk_apply, smul_apply, hp]

lemma op_scale (hp : p.Weight t k) (ha : A.Weight t l) (r : ℚ) (W : HMat ℕ) :
    (r : ℝ) ^ l * (A • p) (hmatScale W t r) = (r : ℝ) ^ k * (A • p) W := by
  rw [← scaleBlk_apply, ← smul_apply, ← smul_scaleBlk ha, hp.scaleBlk_eq, smul_comm, smul_apply]

lemma op_at_zero (hp : p.Weight t k) (ha : A.Weight t l) (hk : k ≠ l) :
    (A • p) 0 = 0 := by
  have h0 : hmatScale (0 : HMat ℕ) t 2 = 0 := by
    apply HMat.ext; apply QMat.ext; intro i j
    rw [hmatScale_apply]; change _ • (0 : ℍ) = (0 : ℍ); rw [smul_zero]
  have he := hp.op_scale ha 2 0
  rw [h0] at he
  have hne : ((2 : ℚ) : ℝ) ^ l ≠ ((2 : ℚ) : ℝ) ^ k := by
    intro heq
    have hlt : ∀ a b : ℕ, a < b → (2 : ℝ) ^ a < (2 : ℝ) ^ b := fun a b hab => by
      gcongr; norm_num
    rcases hk.lt_or_gt with h | h
    · exact (hlt k l h).ne' (by simpa using heq)
    · exact (hlt l k h).ne (by simpa using heq)
  by_contra hz
  have hsub : (((2 : ℚ) : ℝ) ^ l - ((2 : ℚ) : ℝ) ^ k) * (A • p) 0 = 0 := by linarith
  rcases mul_eq_zero.mp hsub with h | h
  · exact hne (sub_eq_zero.mp h)
  · exact hz h

end Weight
end Poly
end Conjectures.Bsd.RadcomMegaC04C06.Eul
