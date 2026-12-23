import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.PartAFFacetChart
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/- AFDegenerate -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/Degenerate.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section

namespace AFEquality

open MeasureTheory
open scoped NNReal

variable {k : ℕ} {C : Fin k → Body (k+2)}

theorem afVolume_add_of_measure {L : Body (k+2)} {μ : Measure (Sphere (k+2))}
    (hμ : IsMixedAreaMeasure (Fin.cons L C) μ) (P Q : Body (k+2)) :
    afVolume (P+Q) L C = afVolume P L C + afVolume Q L C := by
  simpa using afVolume_perturb hμ P Q (t := 1) zero_le_one

theorem zero_area_of_ball_pairing {L : Body (k+2)} {μ : Measure (Sphere (k+2))}
    (hμ : IsMixedAreaMeasure (Fin.cons L C) μ) (he : afVolume (ballBody _) L C = 0) :
    μ = 0 := by
  letI := hμ.1
  have hh := hμ.2 (ballBody _)
  have hB (u : Sphere (k+2)) : sphereSupport (ballBody _) u = 1 := h_unitBall u
  simp_rw [hB] at hh
  change _ = ((k+2 : ℕ) : ℝ) * afVolume (ballBody _) L C at hh
  rw [he,mul_zero,integral_const] at hh
  apply Measure.measure_univ_eq_zero.mp
  have hz : (μ Set.univ).toReal = 0 := by simpa [measureReal_def] using hh
  exact ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top μ Set.univ)

theorem degeneratePair_equal_measures (μ : Body (k+2) → Measure (Sphere (k+2)))
    (area : ∀ P, IsMixedAreaMeasure (Fin.cons P C) (μ P))
    (af : ∀ P Q, afVolume P P C * afVolume Q Q C ≤ afVolume P Q C ^ 2)
    {M N : Body (k+2)} (hd : DegeneratePair C M N) : μ M = μ N := by
  let B := ballBody (k+2)
  let V := fun P Q => afVolume P Q C
  have comm (P Q) : V P Q = V Q P := afVolume_comm ..
  have add₁ (P Q T) : V (P+Q) T = V P T + V Q T :=
    afVolume_add_of_measure (area T) P Q
  have add₂ (P Q T) : V P (Q+T) = V P Q + V P T := by
    rw [comm, add₁, comm Q, comm T]
  have nn (P Q) : 0 ≤ V P Q := afVolume_nonneg_of_measure (area Q) P
  have hmn : V M N = 0 := hd.2.1
  have hc : V M B = V N B := hd.2.2
  have hb : V B M = V B N := (comm B M).trans (hc.trans (comm N B))
  rcases (nn B M).eq_or_lt with hz | hp
  · rw [zero_area_of_ball_pairing (area M) hz.symm,
      zero_area_of_ball_pairing (area N) (hz.trans hb).symm]
  let s := V B B + 2*V B M
  have hs : 0 < s := by dsimp [s]; linarith [nn B B]
  have cross : V (B+M) (B+N) = s := by
    rw [add₁, add₂, add₂, hmn, comm M B, ← hb]
    dsimp [s]
    ring
  have left : V (B+M) (B+M) = s+V M M := by
    rw [add₁, add₂, add₂, comm M B]
    dsimp [s]
    ring
  have right : V (B+N) (B+N) = s+V N N := by
    rw [add₁, add₂, add₂, comm N B, ← hb]
    dsimp [s]
    ring
  have haf : V (B+M) (B+M) * V (B+N) (B+N) ≤ V (B+M) (B+N)^2 := af _ _
  rw [cross,left,right] at haf
  have zeroSum : V M M + V N N ≤ 0 := by
    apply le_of_mul_le_mul_left (a := s) _ hs
    nlinarith only [haf, mul_nonneg (nn M M) (nn N N)]
  have hm : V M M = 0 := by linarith [nn M M, nn N N]
  have hn : V N N = 0 := by linarith [nn M M, nn N N]
  have e : AFEqualityCase (B+M) (B+N) C := by
    change V (B+M) (B+N)^2 = V (B+M) (B+M) * V (B+N) (B+N)
    rw [cross,left,right,hm,hn]
    ring
  obtain ⟨a,-,ha⟩ := (equality_iff_proportional_measure μ area af (B+M) (B+N)
    (show 0 < V (B+M) (B+N) by rwa [cross])).mp e
  have pair (T) : V T (B+M) = (a:ℝ) * V T (B+N) := by
    have he := (area (B+M)).2 T
    rw [ha, integral_smul_nnreal_measure, (area (B+N)).2] at he
    apply mul_left_cancel₀ (show ((k+2 : ℕ) : ℝ) ≠ 0 by positivity)
    change (a:ℝ)*(((k+2 : ℕ) : ℝ)*V T (B+N)) = ((k+2 : ℕ) : ℝ)*V T (B+M) at he
    linear_combination -he
  have sb := pair B
  rw [add₂,add₂,← hb] at sb
  have ha1 : (a:ℝ) = 1 := by
    apply mul_right_cancel₀ (show V B B + V B M ≠ 0 by linarith [nn B B])
    simpa only [one_mul] using sb.symm
  letI := (area M).1
  letI := (area N).1
  apply measure_ext_support
  intro T
  rw [(area M).2, (area N).2]
  have hh := pair T
  rw [ha1,one_mul,add₂,add₂] at hh
  exact congrArg (fun z : ℝ => ((k+2 : ℕ) : ℝ)*z) (add_left_cancel hh)

end AFEquality
end
end

/- AFPolytopalInequality -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/PolytopalInequality.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section

namespace AFEquality
namespace FacetMatrix

open Matrix WithLp
open scoped Matrix BigOperators RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def ridgeMatrix (w cosine : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j => w i j - if i = j then ∑ k, w i k * cosine i k else 0

theorem ridgeMatrix_mulVec (w cosine : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    (ridgeMatrix w cosine *ᵥ x) i = ∑ j, w i j * (x j - cosine i j * x i) := by
  change (∑ j, (w i j - if i = j then ∑ k, w i k * cosine i k else 0) * x j) = _
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, zero_mul]
  congr 1
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intros
  ring

theorem ridgeMatrix_isSymm {w : Matrix ι ι ℝ} (hs : w.IsSymm) (cosine : Matrix ι ι ℝ) :
    (ridgeMatrix w cosine).IsSymm := by
  apply IsSymm.ext
  intro i j
  by_cases hij : i = j
  · subst j; rfl
  · simp [ridgeMatrix, hij, Ne.symm hij, hs.apply i j]

theorem ridgeMatrix_offdiag {w : Matrix ι ι ℝ} (hw : ∀ i j, i ≠ j → 0 ≤ w i j)
    (cosine : Matrix ι ι ℝ) {i j : ι} (hij : i ≠ j) : 0 ≤ ridgeMatrix w cosine i j := by
  simpa only [ridgeMatrix, if_neg hij, sub_zero] using hw i j hij

theorem ridgeMatrix_connected {w : Matrix ι ι ℝ}
    (hc : ∀ i j, Relation.ReflTransGen (fun i j => i ≠ j ∧ 0 < w i j) i j)
    (cosine : Matrix ι ι ℝ) (i j : ι) :
    Relation.ReflTransGen (fun i j => 0 < ridgeMatrix w cosine i j) i j := by
  induction hc i j with
  | refl => exact .refl
  | tail _ hj ih => exact ih.tail (by simpa only [ridgeMatrix, if_neg hj.1, sub_zero] using hj.2)

omit [DecidableEq ι] in
private theorem form_comm {A : Matrix ι ι ℝ} (hs : A.IsSymm) (x y : ι → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  simpa only [hs.eq] using dotProduct_transpose_mulVec A x y

omit [DecidableEq ι] in

theorem reverse_cauchy_schwarz {A : Matrix ι ι ℝ} (hs : A.IsSymm) (p : ι → ℝ)
    (hneg : ∀ z, p ⬝ᵥ z = 0 → z ⬝ᵥ (A *ᵥ z) ≤ 0) (x y : ι → ℝ)
    (hy : 0 ≤ y ⬝ᵥ (A *ᵥ y)) :
    (x ⬝ᵥ (A *ᵥ x)) * (y ⬝ᵥ (A *ᵥ y)) ≤ (x ⬝ᵥ (A *ᵥ y)) ^ 2 := by
  rcases hy.eq_or_lt with he | hp
  · rw [← he, mul_zero]; positivity
  have ha : p ⬝ᵥ y ≠ 0 := fun h => hp.not_ge (hneg y h)
  let a := p ⬝ᵥ y
  let b := p ⬝ᵥ x
  let z := a • x - b • y
  have hz : p ⬝ᵥ z = 0 := by simp only [z, dotProduct_sub, dotProduct_smul, smul_eq_mul, a, b]; ring
  have hQ := hneg z hz
  simp only [z, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, form_comm hs y x] at hQ
  have hscaled : a ^ 2 * ((x ⬝ᵥ (A *ᵥ x)) * (y ⬝ᵥ (A *ᵥ y)) - (x ⬝ᵥ (A *ᵥ y)) ^ 2) ≤ 0 := by
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg hQ hy,
      sq_nonneg (b * (y ⬝ᵥ (A *ᵥ y)) - a * (x ⬝ᵥ (A *ᵥ y)))]
  by_contra! hbad
  exact (mul_pos (sq_pos_of_ne_zero ha) (sub_pos.mpr hbad)).not_ge hscaled

omit [DecidableEq ι] in

theorem dirichlet_identity {A : Matrix ι ι ℝ} (hs : A.IsSymm) (p t : ι → ℝ)
    (hp : A *ᵥ p = p) :
    ∑ i, ∑ j, A i j * p i * p j * (t i - t j)^2 =
      2 * ((p * t) ⬝ᵥ (p * t) - (p * t) ⬝ᵥ (A *ᵥ (p * t))) := by
  have row (i : ι) : ∑ j, A i j * p j = p i := congrFun hp i
  have hdiag : ∑ i, ∑ j, A i j * p i * p j * t i ^ 2 = (p * t) ⬝ᵥ (p * t) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = (p i * t i) * (p i * t i)
    calc
      _ = (p i * t i ^ 2) * ∑ j, A i j * p j := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
      _ = _ := by rw [row]; ring
  have hcol : ∑ i, ∑ j, A i j * p i * p j * t j ^ 2 = (p * t) ⬝ᵥ (p * t) := by
    rw [Finset.sum_comm, ← hdiag]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs.apply]; ring
  have hcross : ∑ i, ∑ j, A i j * p i * p j * t i * t j = (p * t) ⬝ᵥ (A *ᵥ (p * t)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = (p i * t i) * ∑ j, A i j * (p j * t j)
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  calc
    _ = (∑ i, ∑ j, A i j * p i * p j * t i ^ 2) + (∑ i, ∑ j, A i j * p i * p j * t j ^ 2) - 2 * (∑ i, ∑ j, A i j * p i * p j * t i * t j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by rw [hdiag, hcol, hcross]; ring

theorem perron_bound_and_rigidity [Nonempty ι] {A : Matrix ι ι ℝ} (hs : A.IsSymm)
    (hoff : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => 0 < A i j) i j)
    (p : ι → ℝ) (hpos : ∀ i, 0 < p i) (hp : A *ᵥ p = p) (x : ι → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ x ∧ (x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ x → ∃ c : ℝ, x = c • p) := by
  classical
  let t := fun i => x i / p i
  have he : p * t = x := by ext i; exact mul_div_cancel₀ _ (hpos i).ne'
  have h := dirichlet_identity hs p t hp
  rw [he] at h
  let W := fun i j => A i j * p i * p j * (t i - t j)^2
  have hW (i j : ι) : 0 ≤ W i j := by
    by_cases hij : i = j
    · simp [W, hij]
    · exact mul_nonneg (mul_nonneg (mul_nonneg (hoff i j hij) (hpos i).le) (hpos j).le) (sq_nonneg _)
  have hw : 0 ≤ ∑ i, ∑ j, W i j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hW i j
  change ∑ i, ∑ j, W i j = _ at h
  constructor
  · linarith
  intro heq
  have hz : ∑ i, ∑ j, W i j = 0 := by rw [h, heq]; ring
  have edge (i j : ι) (hij : 0 < A i j) : t i = t j := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hW i j)).mp hz i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hW i j)).mp hi j (Finset.mem_univ j)
    change A i j * p i * p j * (t i - t j)^2 = 0 at hj
    have hd := (mul_eq_zero.mp hj).resolve_left (mul_pos (mul_pos hij (hpos i)) (hpos j)).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hd)
  let o : ι := Classical.choice inferInstance
  have constant (i : ι) : t o = t i := by
    induction hconn o i with
    | refl => rfl
    | tail _ hi ih => exact ih.trans (edge _ _ hi)
  refine ⟨t o, funext fun i => ?_⟩
  change x i = t o * p i
  rw [constant i]
  exact (div_mul_cancel₀ _ (hpos i).ne').symm

omit [DecidableEq ι] in

theorem sum_local_inequalities (weight diagonal mixed lower : ι → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hd : ∀ i, 0 < diagonal i)
    (hlocal : ∀ i, lower i * diagonal i ≤ mixed i ^ 2) :
    (∑ i, weight i * lower i) ≤ ∑ i, weight i / diagonal i * mixed i ^ 2 := by
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ weight i * (mixed i ^ 2 / diagonal i) := mul_le_mul_of_nonneg_left ((le_div_iff₀ (hd i)).2 (hlocal i)) (hw i)
    _ = _ := by ring

omit [DecidableEq ι] in
private theorem real_inner_dot (u v : EuclideanSpace ℝ ι) :
    ⟪u, v⟫ = (⇑u ⬝ᵥ ⇑v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

theorem nonpos_on_perron_orthogonal [Nonempty ι] {A : Matrix ι ι ℝ} (hs : A.IsSymm)
    (hoff : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => 0 < A i j) i j)
    (p : ι → ℝ) (hpos : ∀ i, 0 < p i) (hp : A *ᵥ p = p)
    (hbochner : ∀ v, v ⬝ᵥ (A *ᵥ v) ≤ (A *ᵥ v) ⬝ᵥ (A *ᵥ v))
    (x : ι → ℝ) (hx : p ⬝ᵥ x = 0) : x ⬝ᵥ (A *ᵥ x) ≤ 0 := by
  classical
  let hA : A.IsHermitian := isHermitian_iff_isSymm.mpr hs
  let b := hA.eigenvectorBasis
  have hspectral := b.sum_inner_mul_inner (toLp 2 x) (toLp 2 (A *ᵥ x))
  simp only [real_inner_dot] at hspectral
  change (∑ i, (x ⬝ᵥ ⇑(b i)) * (⇑(b i) ⬝ᵥ (A *ᵥ x))) = x ⬝ᵥ (A *ᵥ x) at hspectral
  rw [← hspectral]
  apply Finset.sum_nonpos
  intro i _
  let e : ι → ℝ := b i
  let l := hA.eigenvalues i
  have he : A *ᵥ e = l • e := hA.mulVec_eigenvectorBasis i
  have hunit : e ⬝ᵥ e = 1 := by
    change ⇑(b i) ⬝ᵥ ⇑(b i) = 1
    rw [← real_inner_dot, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  have term : e ⬝ᵥ (A *ᵥ x) = l * (x ⬝ᵥ e) := by
    rw [form_comm hs e x, he, dotProduct_smul, smul_eq_mul]
  change (x ⬝ᵥ e) * (e ⬝ᵥ (A *ᵥ x)) ≤ 0
  rw [term]
  by_cases hl : l ≤ 0
  · nlinarith only [mul_nonpos_of_nonpos_of_nonneg hl (sq_nonneg (x ⬝ᵥ e))]
  have hpf := perron_bound_and_rigidity hs hoff hconn p hpos hp e
  have hupper := hpf.1
  have hlower := hbochner e
  simp only [he, dotProduct_smul, smul_dotProduct, smul_eq_mul, hunit, mul_one] at hupper hlower
  have hlone : l = 1 := by
    by_contra hn
    have ht := mul_pos (lt_of_not_ge hl) (sub_pos.mpr (lt_of_le_of_ne hupper hn))
    nlinarith only [ht, hlower]
  have heq : e ⬝ᵥ (A *ᵥ e) = e ⬝ᵥ e := by rw [he, hlone, one_smul]
  obtain ⟨c, hc⟩ := hpf.2 heq
  have hz : x ⬝ᵥ e = 0 := by rw [hc, dotProduct_smul, dotProduct_comm x p, hx, smul_zero]
  rw [hz, zero_mul]

theorem alexandrov_fenchel [Nonempty ι] {A : Matrix ι ι ℝ} (hs : A.IsSymm)
    (hoff : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => 0 < A i j) i j)
    (p : ι → ℝ) (hpos : ∀ i, 0 < p i) (hp : A *ᵥ p = p)
    (hbochner : ∀ v, v ⬝ᵥ (A *ᵥ v) ≤ (A *ᵥ v) ⬝ᵥ (A *ᵥ v))
    (x y : ι → ℝ) (hy : 0 ≤ y ⬝ᵥ (A *ᵥ y)) :
    (x ⬝ᵥ (A *ᵥ x)) * (y ⬝ᵥ (A *ᵥ y)) ≤ (x ⬝ᵥ (A *ᵥ y)) ^ 2 :=
  reverse_cauchy_schwarz hs p (nonpos_on_perron_orthogonal hs hoff hconn p hpos hp hbochner) x y hy

theorem alexandrov_fenchel_of_facet_induction [Nonempty ι] {M : Matrix ι ι ℝ}
    (hs : M.IsSymm) (hoff : ∀ i j, i ≠ j → 0 ≤ M i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => 0 < M i j) i j)
    (h : ι → ℝ) (hh : ∀ i, 0 < h i) (hfacet : ∀ i, 0 < (M *ᵥ h) i)
    (localDiagonal : (ι → ℝ) → ι → ℝ)
    (hdecomp : ∀ v, v ⬝ᵥ (M *ᵥ v) = ∑ i, h i * localDiagonal v i)
    (hlower : ∀ v i, localDiagonal v i * (M *ᵥ h) i ≤ ((M *ᵥ v) i)^2)
    (x y : ι → ℝ) (hy : 0 ≤ y ⬝ᵥ (M *ᵥ y)) :
    (x ⬝ᵥ (M *ᵥ x)) * (y ⬝ᵥ (M *ᵥ y)) ≤ (x ⬝ᵥ (M *ᵥ y))^2 := by
  classical
  let d := fun i => Real.sqrt (h i / (M *ᵥ h) i)
  have hd (i) : 0 < d i := Real.sqrt_pos.2 (div_pos (hh i) (hfacet i))
  have hd2 (i) : d i ^ 2 = h i / (M *ᵥ h) i := Real.sq_sqrt (div_pos (hh i) (hfacet i)).le
  let A : Matrix ι ι ℝ := fun i j => d i * M i j * d j
  have hAs : A.IsSymm := by
    apply IsSymm.ext
    intro i j
    change d j * M j i * d i = d i * M i j * d j
    rw [hs.apply]; ring
  have hAo (i j) (hij : i ≠ j) : 0 ≤ A i j :=
    mul_nonneg (mul_nonneg (hd i).le (hoff i j hij)) (hd j).le
  have hAc (i j) : Relation.ReflTransGen (fun i j => 0 < A i j) i j := by
    induction hconn i j with
    | refl => exact .refl
    | tail _ hj ih => exact ih.tail (mul_pos (mul_pos (hd _) hj) (hd _))
  have hAact (v : ι → ℝ) (i) : (A *ᵥ v) i = d i * (M *ᵥ (d * v)) i := by
    change (∑ j, d i * M i j * d j * v j) = d i * ∑ j, M i j * (d j * v j)
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  have hform (v w : ι → ℝ) : v ⬝ᵥ (A *ᵥ w) = (d * v) ⬝ᵥ (M *ᵥ (d * w)) := by
    apply Finset.sum_congr rfl
    intro i _
    change v i * (A *ᵥ w) i = (d i * v i) * (M *ᵥ (d * w)) i
    rw [hAact]; ring
  have hcancel (v : ι → ℝ) : d * (v / d) = v := by ext i; exact mul_div_cancel₀ _ (hd i).ne'
  have hp : A *ᵥ (h / d) = h / d := by
    ext i
    rw [hAact, hcancel]
    change d i * (M *ᵥ h) i = h i / d i
    apply (eq_div_iff (hd i).ne').2
    calc
      _ = d i ^ 2 * (M *ᵥ h) i := by ring
      _ = _ := by rw [hd2, div_mul_cancel₀ _ (hfacet i).ne']
  have hboch (v : ι → ℝ) : v ⬝ᵥ (A *ᵥ v) ≤ (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
    rw [hform, hdecomp]
    refine (sum_local_inequalities h (M *ᵥ h) (M *ᵥ (d * v)) (localDiagonal (d * v))
      (fun i => (hh i).le) hfacet (hlower (d * v))).trans_eq ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [← hd2, hAact]; ring
  have hresult := alexandrov_fenchel hAs hAo hAc (h / d) (fun i => div_pos (hh i) (hd i)) hp hboch
    (x / d) (y / d) (by rw [hform, hcancel]; exact hy)
  simpa only [hform, hcancel] using hresult

end FacetMatrix
end AFEquality
end
end

/- AFSignedFacetMatrix -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/SignedFacetMatrix.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section
namespace AFEquality.FacetMatrix
open Matrix
open scoped Matrix
variable {ι X : Type*} [Fintype ι] [DecidableEq ι]

theorem isSymm_of_signed_support (M : Matrix ι ι ℝ) (s : X → ι → ℝ) (H : X)
    (realize : ∀ v : ι → ℝ, ∃ P : X, ∃ t : ℝ, v = s P - t • s H)
    (comm : ∀ P Q, s P ⬝ᵥ (M *ᵥ s Q) = s Q ⬝ᵥ (M *ᵥ s P)) : M.IsSymm := by
  classical
  have symmetric (v w : ι → ℝ) : v ⬝ᵥ (M *ᵥ w) = w ⬝ᵥ (M *ᵥ v) := by
    obtain ⟨P,t,rfl⟩ := realize v
    obtain ⟨Q,r,rfl⟩ := realize w
    simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    rw [comm P Q,comm H Q,comm P H]
    ring
  apply IsSymm.ext
  intro i j
  simpa only [Matrix.mulVec_single_one, single_dotProduct, one_mul,Matrix.col_apply] using
    symmetric (Pi.single j 1) (Pi.single i 1)

theorem quadratic_of_signed_chart (M : Matrix ι ι ℝ) (s : X → ι → ℝ) (H : X)
    (F : ι → X → X → ℝ) (h : ι → ℝ)
    (comm : ∀ P Q, s P ⬝ᵥ (M *ᵥ s Q) = s Q ⬝ᵥ (M *ᵥ s P))
    (expand : ∀ P Q, s P ⬝ᵥ (M *ᵥ s Q) = ∑ i, h i * F i P Q)
    (v : ι → ℝ) (P : X) (t : ℝ) (signed : v = s P - t • s H) :
    v ⬝ᵥ (M *ᵥ v) = ∑ i, h i * (F i P P - 2*t*F i P H + t^2*F i H H) := by
  subst v
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul,smul_eq_mul]
  rw [comm H P]
  simp only [expand,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end AFEquality.FacetMatrix
end
end

/- AFFacetMatrixRows -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/FacetMatrixRows.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section
namespace AFEquality.FacetMatrix
open Matrix Set
open scoped Matrix RealInnerProductSpace NNReal
variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

def facetRow (H : Body (m+3)) (D : Fin m → Body (m+3)) (u : Sphere (m+3))
    (P : Body (m+3)) : ℝ :=
  afVolume (projectedFace P u) (projectedFace H u) (fun i => projectedFace (D i) u) / (m+3 : ℝ)

theorem facetRow_add (H : Body (m+3)) (D : Fin m → Body (m+3)) (u : Sphere (m+3))
    (P Q : Body (m+3)) : facetRow H D u (P+Q) = facetRow H D u P + facetRow H D u Q := by
  unfold facetRow
  rw [projectedFace_add,afVolume_add_of_measure (mixedAreaMeasure_represents _) _ _,add_div]

theorem facetRow_zero (H : Body (m+3)) (D : Fin m → Body (m+3)) (u : Sphere (m+3)) :
    facetRow H D u 0 = 0 := by
  have eq := facetRow_add H D u 0 0
  rw [zero_add] at eq
  linarith

theorem facetRow_smul (H : Body (m+3)) (D : Fin m → Body (m+3)) (u : Sphere (m+3))
    (c : ℝ) (hc : 0 ≤ c) (P : Body (m+3)) : facetRow H D u (c • P) = c * facetRow H D u P := by
  rcases hc.eq_or_lt with h|h
  · subst c
    rw [show (0 : ℝ) • P = 0 from SetLike.ext' (Set.zero_smul_set P.nonempty),facetRow_zero,zero_mul]
  let C := fun i => projectedFace (D i) u
  let V := fun P => afVolume P (projectedFace H u) C
  have val : V 0 = 0 := by
    have H' := afVolume_add_of_measure (mixedAreaMeasure_represents (Fin.cons (projectedFace H u) C)) 0 0
    rw [zero_add] at H'
    change V 0 = V 0 + V 0 at H'
    linarith
  have eq := afVolume_perturb (mixedAreaMeasure_represents (Fin.cons (projectedFace H u) C)) 0 (projectedFace P u) h.le
  rw [zero_add] at eq
  change V (c • projectedFace P u) = V 0 + c * V (projectedFace P u) at eq
  rw [val,zero_add] at eq
  unfold facetRow
  rw [projectedFace_smul P u h]
  change V (c • projectedFace P u) / _ = c * (V (projectedFace P u) / _)
  rw [eq,mul_div_assoc]

theorem mixed_pairing_from_rows (K H : Body (m+3)) (D : Fin m → Body (m+3))
    (u : ι → Sphere (m+3)) (b : ι → ℝ) (he : (K : Set _) = supportRegion (fun i => (u i).val) b)
    (h0 : (0 : Space (m+3)) ∈ interior (K : Set _)) (hu : Function.Injective u)
    (simple : ∀ x ∈ (K : Set (Space (m+3))).extremePoints ℝ,
      Function.Injective (fun y : Space (m+3) => fun i : activeSet (fun i => (u i).val) b x => ⟪(u i).val,y⟫))
    (polyH : IsPolytope H) (polyD : ∀ i, IsPolytope (D i)) (refH : faceRefines K H)
    (refD : ∀ i, faceRefines K (D i)) (P Q : Body (m+3)) (polyQ : IsPolytope Q) (refQ : faceRefines K Q) :
    ∑ i, h P (u i).val * facetRow H D (u i) Q = afVolume P Q (Fin.cons H D) := by
  let C : Fin (m+2) → Body (m+3) := Fin.cons Q (Fin.cons H D)
  have hc (j) : IsPolytope (C j) := Fin.cases polyQ (fun k => Fin.cases polyH polyD k) j
  have hr (j) : faceRefines K (C j) := Fin.cases refQ (fun k => Fin.cases refH refD k) j
  have hC := mixedVolume_on_support_chart K u b he h0 hu simple C hc hr P
  have cv (i) : mixedVolume (fun j => projectedFace (C j) (u i)) =
      afVolume (projectedFace Q (u i)) (projectedFace H (u i)) (fun j => projectedFace (D j) (u i)) := by
    apply congrArg mixedVolume
    funext j
    exact Fin.cases rfl (fun k => Fin.cases rfl (fun _ => rfl) k) j
  simp_rw [cv] at hC
  unfold facetRow
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div,hC]
  push_cast
  field_simp [afVolume,C,show (m+3 : ℝ) ≠ 0 by positivity]
  change (_ : ℝ) * mixedVolume (Fin.cons P C) = _ * mixedVolume (Fin.cons P C)
  ring

def supportMatrix (K H : Body (m+3)) (D : Fin m → Body (m+3)) (u : ι → Sphere (m+3))
    (X : ι → Body (m+3)) (a : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => facetRow H D (u i) (X j) - a j * facetRow H D (u i) K

theorem supportMatrix_mulVec (K H : Body (m+3)) (D : Fin m → Body (m+3))
    (u : ι → Sphere (m+3)) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion (fun i => (u i).val) b)
    (simple : ∀ x ∈ (K : Set (Space (m+3))).extremePoints ℝ,
      Function.Injective (fun y : Space (m+3) => fun i : activeSet (fun i => (u i).val) b x => ⟪(u i).val,y⟫))
    (X : ι → Body (m+3)) (a : ι → ℝ) (ha : ∀ j, 0 ≤ a j) (refX : ∀ i, faceRefines K (X i))
    (coord : ∀ j i, h K (u i).val = b i → h (X j) (u i).val = (if i=j then 1 else 0) + a j * b i)
    (Q : Body (m+3)) (refQ : faceRefines K Q) (i : ι) :
    ((supportMatrix K H D u X a) *ᵥ (fun i => h Q (u i).val)) i = facetRow H D (u i) Q := by
  have eq := value_from_support_basis K (fun i => (u i).val) b he simple X a ha refX coord
    (facetRow H D (u i)) (facetRow_zero H D (u i)) (facetRow_add H D (u i)) (facetRow_smul H D (u i)) Q refQ
  simpa only [supportMatrix,Matrix.mulVec,dotProduct,mul_comm] using eq.symm

end AFEquality.FacetMatrix
end
end

/- AFFacetInterior -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/FacetInterior.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section
namespace AFEquality.FacetMatrix
open Set Filter
open scoped Topology RealInnerProductSpace

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_relative_interior_point (K : Body m) (u : ι → Space m) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion u b)
    (simple : ∀ x ∈ (K : Set (Space m)).extremePoints ℝ,
      Function.Surjective (fun y : Space m => fun i : activeSet u b x => ⟪u i,y⟫))
    (i : ι) (tight : h K (u i) = b i) :
    ∃ y : Space m, ⟪u i,y⟫ = b i ∧ ∀ j, j ≠ i → ⟪u j,y⟫ < b j := by
  classical
  have F := isExposed_exposedFace K (u i)
  obtain ⟨x,hx⟩ := (F.isCompact K.isCompact).extremePoints_nonempty (exposedFace_nonempty K (u i))
  let I := activeSet u b x
  have xi := hx.1.2.trans tight
  obtain ⟨d,hd⟩ := simple x (F.isExtreme.extremePoints_subset_extremePoints hx)
    (fun j : I => if j.val=i then 0 else -1)
  have active (j : ι) (hj : ⟪u j,x⟫ = b j) :
      ⟪u j,d⟫ = (if j=i then 0 else -1) :=
    congrFun hd ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  have ev (j : ι) : ∀ᶠ t : ℝ in 𝓝[>] 0, j ≠ i → ⟪u j,x+t • d⟫ < b j := by
    by_cases hj : ⟪u j,x⟫ = b j
    · filter_upwards [self_mem_nhdsWithin] with t ht hji
      rw [inner_add_right,real_inner_smul_right,hj,active j hj,if_neg hji]
      change 0 < t at ht
      linarith
    · have lt : ⟪u j,x⟫ < b j := lt_of_le_of_ne ((he ▸ hx.1.1 : x ∈ supportRegion u b) j) hj
      have eh : ∀ᶠ t : ℝ in 𝓝 0, ⟪u j,x+t • d⟫ < b j :=
        (isOpen_lt (show Continuous (fun t : ℝ => ⟪u j,x+t • d⟫) by fun_prop) continuous_const).mem_nhds
          (show (0:ℝ) ∈ _ by simpa using lt)
      have eh' : ∀ᶠ t : ℝ in 𝓝[>] 0, ⟪u j,x+t • d⟫ < b j := nhdsWithin_le_nhds eh
      exact eh'.mono fun _ ht _ => ht
  obtain ⟨t,ht⟩ := (eventually_all.2 ev).exists
  exact ⟨x+t • d, by rw [inner_add_right,real_inner_smul_right,xi,active i xi,if_pos rfl,mul_zero,add_zero],ht⟩

theorem projectedFace_interior_of_simple (K : Body (m+1)) (u : ι → Sphere (m+1)) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion (fun j => (u j).val) b)
    (simple : ∀ x ∈ (K : Set (Space (m+1))).extremePoints ℝ,
      Function.Surjective (fun y : Space (m+1) => fun i : activeSet (fun j => (u j).val) b x => ⟪(u i).val,y⟫))
    (i : ι) (tight : h K (u i).val = b i) :
    (interior (projectedFace K (u i) : Set (Space m))).Nonempty := by
  obtain ⟨x,xi,strict⟩ := exists_relative_interior_point K _ b he simple i tight
  let J : Space m →ₗ[ℝ] Space (m+1) :=
    { toFun := fun z => WithLp.toLp 2 (Fin.cons 0 (fun k => z k))
      map_add' := fun z w => by ext k; refine Fin.cases ?_ (fun j => ?_) k <;> simp
      map_smul' := fun c z => by ext k; refine Fin.cases ?_ (fun j => ?_) k <;> simp }
  let L := (rotateNormal (u i)).symm.toLinearEquiv.toLinearMap.comp J
  have first (z : Space m) : ⟪(u i).val,L z⟫ = 0 := by
    rw [← normalCoordinates_fst]
    change ((rotateNormal (u i)) ((rotateNormal (u i)).symm (J z))) 0 = 0
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  have last (z : Space m) : tangentCoordinates (u i) (L z) = z := by
    change WithLp.toLp 2 (fun k => ((rotateNormal (u i)) ((rotateNormal (u i)).symm (J z))) (Fin.succAbove 0 k)) = z
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext k
    simp [J,Fin.zero_succAbove]
  let z := tangentCoordinates (u i) x
  let Y := fun w : Space m => x + L (w-z)
  have cY : Continuous Y := continuous_const.add (L.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
  have base : Y z = x := by simp [Y]
  have ev (j : ι) : ∀ᶠ w in 𝓝 z, ⟪(u j).val,Y w⟫ ≤ b j := by
    by_cases hj : j=i
    · subst j
      exact Eventually.of_forall fun w => by dsimp [Y]; rw [inner_add_right, first,add_zero,xi]
    · have start : ⟪(u j).val,Y z⟫ < b j := base ▸ strict j hj
      have eh : ∀ᶠ w in 𝓝 z, ⟪(u j).val,Y w⟫ < b j :=
        (isOpen_lt (show Continuous (fun w => ⟪(u j).val,Y w⟫) from continuous_const.inner cY) continuous_const).mem_nhds start
      exact eh.mono fun _ hw => le_of_lt hw
  refine ⟨z,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [eventually_all.2 ev] with w hw
  rw [coe_projectedFace_eq_image_tangentCoordinates]
  have mem : Y w ∈ (K : Set _) := by rw [he]; exact hw
  refine ⟨Y w,⟨mem,?_⟩,?_⟩
  · dsimp only [Y]
    rw [inner_add_right,first,add_zero,xi,tight]
  · dsimp only [Y]
    rw [map_add,last]
    change z+(w-z)=w
    abel

end AFEquality.FacetMatrix
end
end
