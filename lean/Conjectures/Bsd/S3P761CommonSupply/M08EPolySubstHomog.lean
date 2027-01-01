import Conjectures.Bsd.S3P761CommonSupply.M07EPolyShellBracket
import Mathlib.Analysis.Polynomial.Basic

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/C06/EPoly/{Subst,Homog}.lean. -/

noncomputable section

open scoped RealInnerProductSpace Quaternion
open Conjectures.Bsd.SeedC03 (Color HMat QMat QRow)

/-! ## Continuous linear pullback `HMat.pullL` -/

namespace Conjectures.Bsd.RadcomMegaC04C06.Eul

private lemma quat_re_sum {α : Type*} (s : Finset α) (f : α → ℍ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma qmat_norm_sq_eq_sum (A : QMat ℕ ℕ) {s t : Finset ℕ}
    (hs : A.Rows s) (ht : A.Cols t) :
    ‖A‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ t, ‖A i j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  change (A * A.adj).tr = _
  have htr : (A * A.adj).tr = ∑ i ∈ s, ((A * A.adj) i i).re := by
    unfold QMat.tr
    rw [finsum_eq_sum_of_support_subset _ (s := s)]
    intro i hi
    by_contra hni
    apply hi
    have h0 : (A * A.adj) i i = 0 := by
      rw [QMat.mul_apply, finsum_eq_zero_of_forall_eq_zero]; intro k
      have hk : A i k = 0 := by by_contra hne; exact hni (hs hne)
      simp [hk]
    simp [h0]
  rw [htr]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [QMat.mul_apply, finsum_eq_sum_of_support_subset _ (s := t)]
  · rw [quat_re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (A i j * star (A i j)).re = ‖A i j‖ ^ 2
    rw [← Quaternion.inner_def, real_inner_self_eq_norm_sq]
  · intro j hj
    by_contra hnj
    apply hj
    have h0 : A i j = 0 := by by_contra hne; exact hnj (ht hne)
    simp [h0]

private lemma qmat_norm_mul_le (A B : QMat ℕ ℕ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  obtain ⟨sA, tA, hA⟩ := A.isFinite
  have hsA : A.Rows sA := fun _ _ hz => (hA hz).1
  have htA : A.Cols tA := fun _ _ hz => (hA hz).2
  obtain ⟨sB, tB, hB⟩ := B.isFinite
  have hsB : B.Rows sB := fun _ _ hz => (hB hz).1
  have htB : B.Cols tB := fun _ _ hz => (hB hz).2
  let u := tA ∪ sB
  have huA : A.Cols u := fun _ _ h => Finset.mem_union_left _ (htA h)
  have huB : B.Rows u := fun _ _ h => Finset.mem_union_right _ (hsB h)
  have hAB_r : (A * B).Rows sA := fun i j h => by
    by_contra hi; apply h; rw [QMat.mul_apply, finsum_eq_zero_of_forall_eq_zero]; intro k
    have hk : A i k = 0 := by by_contra hne; exact hi (hsA hne)
    simp [hk]
  have hAB_c : (A * B).Cols tB := fun i j h => by
    by_contra hj; apply h; rw [QMat.mul_apply, finsum_eq_zero_of_forall_eq_zero]; intro k
    have hk : B k j = 0 := by by_contra hne; exact hj (htB hne)
    simp [hk]
  have hsq : ‖A * B‖ ^ 2 ≤ (‖A‖ * ‖B‖) ^ 2 := by
    rw [qmat_norm_sq_eq_sum (A * B) hAB_r hAB_c, mul_pow,
      qmat_norm_sq_eq_sum A hsA huA, qmat_norm_sq_eq_sum B huB htB]
    have hstep : ∀ i ∈ sA, ∀ j ∈ tB,
        ‖(A * B) i j‖ ^ 2 ≤ (∑ k ∈ u, ‖A i k‖ ^ 2) * (∑ k ∈ u, ‖B k j‖ ^ 2) := by
      intro i _ j _
      have heq : (A * B) i j = ∑ k ∈ u, A i k * B k j := by
        rw [QMat.mul_apply, finsum_eq_sum_of_support_subset _ (s := u)]
        intro k hk; by_contra hnu; apply hk
        have h0 : A i k = 0 := by by_contra hne; exact hnu (huA hne)
        simp [h0]
      rw [heq]
      have h1 : ‖∑ k ∈ u, A i k * B k j‖ ≤ ∑ k ∈ u, ‖A i k‖ * ‖B k j‖ := by
        calc ‖∑ k ∈ u, A i k * B k j‖
            ≤ ∑ k ∈ u, ‖A i k * B k j‖ := norm_sum_le _ _
          _ = ∑ k ∈ u, ‖A i k‖ * ‖B k j‖ := Finset.sum_congr rfl fun k _ => norm_mul _ _
      calc ‖∑ k ∈ u, A i k * B k j‖ ^ 2
          ≤ (∑ k ∈ u, ‖A i k‖ * ‖B k j‖) ^ 2 := by
            gcongr
        _ ≤ (∑ k ∈ u, ‖A i k‖ ^ 2) * (∑ k ∈ u, ‖B k j‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq u (fun k => ‖A i k‖) (fun k => ‖B k j‖)
    calc ∑ i ∈ sA, ∑ j ∈ tB, ‖(A * B) i j‖ ^ 2
        ≤ ∑ i ∈ sA, ∑ j ∈ tB, (∑ k ∈ u, ‖A i k‖ ^ 2) * (∑ k ∈ u, ‖B k j‖ ^ 2) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hstep i hi j hj
      _ = (∑ i ∈ sA, ∑ k ∈ u, ‖A i k‖ ^ 2) * (∑ j ∈ tB, ∑ k ∈ u, ‖B k j‖ ^ 2) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∑ i ∈ sA, ∑ k ∈ u, ‖A i k‖ ^ 2) * (∑ k ∈ u, ∑ j ∈ tB, ‖B k j‖ ^ 2) := by
          congr 1; exact Finset.sum_comm
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Continuous linear pullback `W ↦ W.pull P` on `HMat ℕ`. -/
def hmatPullL (P : QMat ℕ ℕ) : HMat ℕ →L[ℝ] HMat ℕ :=
  LinearMap.mkContinuous
    { toFun := fun W => W.pull P
      map_add' := fun W V => by
        apply HMat.ext
        change P.adj * (W.mat + V.mat) * P = P.adj * W.mat * P + P.adj * V.mat * P
        rw [QMat.mul_add, QMat.add_mul]
      map_smul' := fun r W => by
        apply HMat.ext
        change P.adj * (r • W.mat) * P = r • (P.adj * W.mat * P)
        rw [QMat.mul_smul, QMat.smul_mul] }
    (‖P.adj‖ * ‖P‖)
    (fun W => by
      change ‖P.adj * W.mat * P‖ ≤ ‖P.adj‖ * ‖P‖ * ‖W.mat‖
      calc ‖P.adj * W.mat * P‖
          ≤ ‖P.adj * W.mat‖ * ‖P‖ := qmat_norm_mul_le _ _
        _ ≤ (‖P.adj‖ * ‖W.mat‖) * ‖P‖ := mul_le_mul_of_nonneg_right (qmat_norm_mul_le _ _) (norm_nonneg _)
        _ = ‖P.adj‖ * ‖P‖ * ‖W.mat‖ := by ring)

@[simp] lemma hmatPullL_apply (P : QMat ℕ ℕ) (W : HMat ℕ) : hmatPullL P W = W.pull P := rfl

lemma hmat_pull_mul (W : HMat ℕ) (P R : QMat ℕ ℕ) :
    W.pull (P * R) = (W.pull P).pull R := by
  apply HMat.ext
  change (P * R).adj * W.mat * (P * R) = R.adj * (P.adj * W.mat * P) * R
  simp only [QMat.adj_mul, QMat.mul_assoc]

lemma hmat_on_pull_diagId (W : HMat ℕ) (s : Finset ℕ) : (W.pull (QMat.diagId s)).On s := by
  have hdiag : (QMat.diagId s).On s := by
    refine ⟨fun i j h => ?_, fun i j h => ?_⟩
    · by_contra hi; apply h; simp [QMat.diagId, hi]
    · by_contra hj; apply h
      by_cases hij : i = j
      · subst hij; simp [QMat.diagId, hj]
      · simp [QMat.diagId, hij]
  refine ⟨fun i j h => ?_, fun i j h => ?_⟩
  · by_contra hi; apply h
    change ((QMat.diagId s).adj * W.mat * QMat.diagId s) i j = 0
    rw [QMat.mul_apply, finsum_eq_zero_of_forall_eq_zero]; intro k
    have h1 : ((QMat.diagId s).adj * W.mat) i k = 0 := by
      rw [QMat.mul_apply, finsum_eq_zero_of_forall_eq_zero]; intro l
      have h0 : (QMat.diagId s) l i = 0 := by by_contra hne; exact hi (hdiag.2 hne)
      simp [h0]
    simp [h1]
  · by_contra hj; apply h
    change ((QMat.diagId s).adj * W.mat * QMat.diagId s) i j = 0
    rw [QMat.mul_apply, finsum_eq_zero_of_forall_eq_zero]; intro k
    have h0 : (QMat.diagId s) k j = 0 := by by_contra hne; exact hj (hdiag.2 hne)
    simp [h0]

lemma hmat_on_pull_diagId_eq {W : HMat ℕ} {s : Finset ℕ} (hw : W.On s) :
    W.pull (QMat.diagId s) = W := by
  apply HMat.ext
  apply QMat.ext; intro i j
  change ((QMat.diagId s).adj * W.mat * QMat.diagId s) i j = W.mat i j
  rw [QMat.mul_apply]
  have hstep1 :
      (∑ᶠ k : ℕ, ((QMat.diagId s).adj * W.mat) i k * (QMat.diagId s) k j) =
      ((QMat.diagId s).adj * W.mat) i j * (QMat.diagId s) j j := by
    apply finsum_eq_single _ j
    intro k hkj
    have h0 : (QMat.diagId s) k j = 0 := by simp [QMat.diagId, hkj]
    simp [h0]
  rw [hstep1, QMat.mul_apply]
  have hstep2 :
      (∑ᶠ k : ℕ, (QMat.diagId s).adj i k * W.mat k j) =
      (QMat.diagId s).adj i i * W.mat i j := by
    apply finsum_eq_single _ i
    intro k hki
    have h0 : (QMat.diagId s) k i = 0 := by simp [QMat.diagId, hki]
    simp [h0]
  rw [hstep2]
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · simp [QMat.adj_apply, QMat.diagId, hi, hj]
    · have hw0 : W.mat i j = 0 := by by_contra hne; exact hj (hw.2 hne)
      simp [QMat.diagId, hj, hw0]
  · have hw0 : W.mat i j = 0 := by by_contra hne; exact hi (hw.1 hne)
    simp [QMat.adj_apply, QMat.diagId, hi, hw0]

lemma qmat_sq_mul (x : QRow ℕ) (P : QMat ℕ ℕ) : (x * P).sq = x.sq.pull P := by
  apply HMat.ext
  change (x * P).adj * (x * P) = P.adj * (x.adj * x) * P
  simp only [QMat.adj_mul, QMat.mul_assoc]

/-! ## Substitution (`RADCOM/C06/EPoly/Subst.lean`) -/

namespace DiffOp

variable (P R : QMat ℕ ℕ)

def via : DiffOp (HMat ℕ) →ₐ[ℝ] DiffOp (HMat ℕ) := push (hmatPullL P)

lemma via_mul (A : DiffOp (HMat ℕ)) : via (P * R) A = via R (via P A) := by
  have e : hmatPullL (P * R) = (hmatPullL R).comp (hmatPullL P) :=
    ContinuousLinearMap.ext fun W => hmat_pull_mul W P R
  rw [via, e, push_comp]
  rfl

@[simp] lemma via_d (W : HMat ℕ) : via P (d W) = d (W.pull P) := push_d ..

@[simp] lemma via_ux (x : QRow ℕ) : via P (ux x) = ux (x * P) := by
  rw [ux, ux, via_d, qmat_sq_mul]

@[simp] lemma via_bra (x y : QRow ℕ) : via P (bra x y) = bra (x * P) (y * P) := by
  simp [bra, QMat.sub_mul]

lemma On.via_diagId {s : Finset ℕ} {A : DiffOp (HMat ℕ)} (h : A.On s) :
    via (QMat.diagId s) A = A :=
  h fun _ hw => hmat_on_pull_diagId_eq hw

lemma On.push_eq {s : Finset ℕ} {A : DiffOp (HMat ℕ)} (ha : A.On s)
    {f g : HMat ℕ →L[ℝ] HMat ℕ} (h : ∀ W, W.On s → f W = g W) :
    push f A = push g A := by
  rw [← ha.via_diagId, via, ← push_comp, ← push_comp]
  congr 2
  exact ContinuousLinearMap.ext fun W => h _ (hmat_on_pull_diagId W s)

end DiffOp

namespace Poly

variable (P R : QMat ℕ ℕ)

def pull : Poly (HMat ℕ) →ₐ[ℝ] Poly (HMat ℕ) := comp (hmatPullL P)

@[simp] lemma pull_apply (p : Poly (HMat ℕ)) (W : HMat ℕ) :
    pull P p W = p (W.pull P) := comp_apply ..

lemma pull_mul (p : Poly (HMat ℕ)) : pull (P * R) p = pull P (pull R p) := by
  ext; simp [hmat_pull_mul]

lemma smul_pull (p : Poly (HMat ℕ)) (A : DiffOp (HMat ℕ)) :
    A • pull P p = pull P (DiffOp.via P A • p) := smul_comp ..

variable {s t : Finset ℕ} {p q : Poly (HMat ℕ)} {A B : DiffOp (HMat ℕ)} {W U : HMat ℕ}

lemma op_eq_on (h : ∀ W, W.On s → p W = q W) (ha : A.On s) (hw : W.On s) :
    (A • p) W = (A • q) W := by
  have hh : pull (QMat.diagId s) p = pull (QMat.diagId s) q := by
    ext X
    rw [pull_apply, pull_apply]
    exact h _ (hmat_on_pull_diagId X s)
  rw [← hmat_on_pull_diagId_eq hw, ← pull_apply, ← pull_apply, ← ha.via_diagId,
    ← smul_pull, ← smul_pull, hh]

lemma op_eq_shift_on (b : HMat ℕ) (h : ∀ W, W.On s → p W = q (W + b))
    (ha : A.On s) (hw : W.On s) :
    (A • p) W = (A • q) (W + b) := by
  simpa [smul_shift] using
    op_eq_on (p := p) (q := shift b q) (by simpa) ha hw

lemma split_sum_on {ι : Type*} (I : Finset ι) (l r : ι → Poly (HMat ℕ))
    (h : ∀ W U : HMat ℕ, W.On s → U.On t → p (W + U) = ∑ i ∈ I, l i W * r i U)
    (ha : A.On s) (hb : B.On t) (hw : W.On s) (hu : U.On t) :
    ((A * B) • p) (W + U) = ∑ i ∈ I, (A • l i) W * (B • r i) U := by
  have k := split_sum (p := p)
    (hmatPullL (QMat.diagId s)) (hmatPullL (QMat.diagId t)) 0 I
    (fun i => pull (QMat.diagId s) (l i)) (fun i => pull (QMat.diagId t) (r i))
    (by
      intro W U
      simp only [hmatPullL_apply, zero_add, pull_apply]
      exact h _ _ (hmat_on_pull_diagId W s) (hmat_on_pull_diagId U t)) A B W U
  rw [← DiffOp.via, ← DiffOp.via] at k
  simpa only [smul_pull, ha.via_diagId, hb.via_diagId,
    hmatPullL_apply, pull_apply, hmat_on_pull_diagId_eq hw, hmat_on_pull_diagId_eq hu,
    zero_add] using k

lemma split_on {l r : Poly (HMat ℕ)}
    (h : ∀ W U : HMat ℕ, W.On s → U.On t → p (W + U) = l W * r U)
    (ha : A.On s) (hb : B.On t) (hw : W.On s) (hu : U.On t) :
    ((A * B) • p) (W + U) = (A • l) W * (B • r) U := by
  simpa using split_sum_on (p := p) {()} (fun _ => l) (fun _ => r) (by simpa) ha hb hw hu

lemma split_left {l r : Poly (HMat ℕ)}
    (h : ∀ W U : HMat ℕ, W.On s → U.On t → p (W + U) = l W * r U)
    (ha : A.On s) (hw : W.On s) (hu : U.On t) :
    (A • p) (W + U) = (A • l) W * r U := by
  simpa using split_on h ha .one hw hu

lemma split_right {l r : Poly (HMat ℕ)}
    (h : ∀ W U : HMat ℕ, W.On s → U.On t → p (W + U) = l W * r U)
    (hb : B.On t) (hw : W.On s) (hu : U.On t) :
    (B • p) (W + U) = l W * (B • r) U := by
  simpa using split_on h .one hb hw hu

/-! ## Homogeneity (`RADCOM/C06/EPoly/Homog.lean`) -/

section Homog
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def tangent (p : Poly E) (x : E) : E →L[ℝ] ℝ where
  toFun v := (DiffOp.d v • p) x
  map_add' v w := by rw [map_add, add_smul, add_apply]
  map_smul' r v := by rw [map_smul, smul_assoc, smul_apply]; rfl
  cont := (p.isPoly_d (fun _ => .const _) IsPoly.lin).continuous

@[simp] lemma tangent_apply (p : Poly E) (x v : E) :
    p.tangent x v = (DiffOp.d v • p) x := rfl

def Homog (p : Poly E) (k : ℕ) : Prop :=
  ∀ (r : ℝ) (x : E), p (r • x) = r ^ k * p x

open Polynomial

lemma homog_iff_line {p : Poly E} {k : ℕ} :
    p.Homog k ↔ ∀ x, line 0 x p = Polynomial.X ^ k * C (p x) := by
  constructor
  · intro h x
    exact Polynomial.funext fun t => by
      rw [eval_line, zero_add, h t x, eval_mul, eval_pow, eval_X, eval_C]
  · intro h r x
    simpa only [eval_line, zero_add, eval_mul, eval_pow, eval_X, eval_C] using
      congrArg (eval r) (h x)

lemma homog_of_infinite {p : Poly E} {k : ℕ} {s : Set ℝ} (hs : s.Infinite)
    (h : ∀ r ∈ s, ∀ x, p (r • x) = r ^ k * p x) : p.Homog k :=
  homog_iff_line.mpr fun x => Polynomial.eq_of_infinite_eval_eq _ _ (hs.mono fun r hr => by
    rw [Set.mem_ofPred_eq, eval_line, zero_add, h r hr, eval_mul, eval_pow, eval_X, eval_C])

namespace Homog
variable {p : Poly E} {k : ℕ}

lemma zero : (0 : Poly E).Homog k := fun _ _ => by simp
lemma line_zero (hp : p.Homog k) (x : E) : line 0 x p = Polynomial.X ^ k * C (p x) :=
  homog_iff_line.mp hp x
lemma const (hp : p.Homog 0) (x : E) : p x = p 0 := by simpa using (hp 0 x).symm
lemma eq_algebraMap (hp : p.Homog 0) : p = algebraMap ℝ _ (p 0) := by
  ext x; rw [algebraMap_apply]; exact hp.const x
lemma eq_tangent (hp : p.Homog 1) (x : E) : p x = p.tangent 0 x := by
  rw [tangent_apply, ← coeff_one_line, hp.line_zero, coeff_mul_C]; simp
lemma d_eq_zero (hp : p.Homog 0) (v : E) : DiffOp.d v • p = 0 := by
  rw [hp.eq_algebraMap, d_const]
lemma d (hp : p.Homog (k + 1)) (v : E) : (DiffOp.d v • p).Homog k := by
  apply homog_of_infinite (Set.Ioi_infinite (0 : ℝ))
  intro r hr x
  let L : E →L[ℝ] E := r • ContinuousLinearMap.id _ _
  have he : Poly.comp L p = r ^ (k + 1) • p := by
    ext y; simpa [L] using hp r y
  apply mul_left_cancel₀ (show 0 < r from hr).ne'
  have he' := congrArg (fun q : Poly _ => (DiffOp.d v • q) x) he
  rw [smul_comp, DiffOp.push_d, comp_apply, smul_comm, smul_apply, show L v = r • v from rfl,
    map_smul, smul_assoc, smul_apply, pow_succ', mul_assoc] at he'
  exact he'
lemma d_self (hp : p.Homog k) (x : E) : (DiffOp.d x • p) x = k * p x := by
  have : (DiffOp.d x • p) x = (line 0 x (DiffOp.d x • p)).eval 1 := by simp
  rw [this, ← derivative_line, hp.line_zero, derivative_mul, derivative_X_pow]
  simp
lemma d₂_quadratic (hp : p.Homog 2) (x y : E) :
    (DiffOp.d x ^ 2 • p) y = 2 * p x := by
  have h : (DiffOp.d x • p).Homog 1 := hp.d _
  rw [pow_two, mul_smul, (h.d x).const]
  simpa [tangent_apply, hp.d_self] using (h.eq_tangent x).symm

end Homog
end Homog
end Poly
end Conjectures.Bsd.RadcomMegaC04C06.Eul
