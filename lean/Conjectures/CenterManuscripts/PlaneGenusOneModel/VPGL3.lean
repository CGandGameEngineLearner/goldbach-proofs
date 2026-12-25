import Mathlib
import Conjectures.CenterManuscripts.PlaneGenusOneModel.VCore

/- SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (lean/Conjectures/CenterManuscripts/ModelPaddedExistence/PGL3.lean) at d712b11971
with namespace renamed to avoid duplicate declaration collision with ModelMarkedDegrees. -/

noncomputable section

namespace Conjectures.CenterManuscripts.MpePGL3V1

open Conjectures.CenterManuscripts.MpeCoreV1

-- Section 1: Homogenization of degree <= 3 polynomials and GL_3(Q) projective transforms.

def homog3 {F : Type*} [CommRing F] (f : MvPolynomial (Fin 2) F) : MvPolynomial (Fin 3) F :=
  ∑ m ∈ f.support,
    MvPolynomial.C (f.coeff m) * MvPolynomial.X 0 ^ (m 0) *
      MvPolynomial.X 1 ^ (m 1) * MvPolynomial.X 2 ^ (3 - (m 0 + m 1))

lemma fin3_finsupp_weight_one (d : Fin 3 →₀ ℕ) : Finsupp.weight 1 d = d 0 + d 1 + d 2 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype]
  · rw [Fin.sum_univ_three]; simp [add_assoc]
  · intro _; simp

lemma homog3_isHomogeneous {F : Type*} [CommRing F] (f : MvPolynomial (Fin 2) F)
    (hf : f.totalDegree ≤ 3) : (homog3 f).IsHomogeneous 3 := by
  unfold homog3
  apply MvPolynomial.IsHomogeneous.sum
  intro m hm
  have hle : m 0 + m 1 ≤ 3 := by
    have := MvPolynomial.le_totalDegree hm
    rw [fin2_finsupp_sum] at this
    omega
  have h0 : (MvPolynomial.C (f.coeff m) : MvPolynomial (Fin 3) F).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  have h1 : ((MvPolynomial.X 0 : MvPolynomial (Fin 3) F) ^ m 0).IsHomogeneous (m 0) := by
    simpa using (MvPolynomial.isHomogeneous_X F (0 : Fin 3)).pow (m 0)
  have h2 : ((MvPolynomial.X 1 : MvPolynomial (Fin 3) F) ^ m 1).IsHomogeneous (m 1) := by
    simpa using (MvPolynomial.isHomogeneous_X F (1 : Fin 3)).pow (m 1)
  have h3 : ((MvPolynomial.X 2 : MvPolynomial (Fin 3) F) ^ (3 - (m 0 + m 1))).IsHomogeneous
      (3 - (m 0 + m 1)) := by
    simpa using (MvPolynomial.isHomogeneous_X F (2 : Fin 3)).pow (3 - (m 0 + m 1))
  have hmul := ((h0.mul h1).mul h2).mul h3
  have hdeg : 0 + m 0 + m 1 + (3 - (m 0 + m 1)) = 3 := by omega
  rwa [hdeg] at hmul

lemma eval_isHomogeneous_smul {F : Type*} [CommRing F] {n k : ℕ}
    {P : MvPolynomial (Fin n) F} (hP : P.IsHomogeneous k) (c : F) (v : Fin n → F) :
    MvPolynomial.eval (c • v) P = c ^ k * MvPolynomial.eval v P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hsum : ∑ i : Fin n, m i = k := by
    have hw := hP (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype] at hw
    · simpa using hw
    · intro _; simp
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => by simp)]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hsum]
  ring

lemma aeval_homog3_one {F : Type*} [CommRing F] (f : MvPolynomial (Fin 2) F) :
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : MvPolynomial (Fin 2) F)]
      (homog3 f) = f := by
  unfold homog3
  rw [map_sum]
  conv_rhs => rw [f.as_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one, MvPolynomial.algebraMap_eq]
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one,
    ← fin2_finsupp_eq m]

lemma eval_homog3_one {F : Type*} [CommRing F] (f : MvPolynomial (Fin 2) F) (x y : F) :
    MvPolynomial.eval ![x, y, 1] (homog3 f) = MvPolynomial.eval ![x, y] f := by
  have h := congrArg (MvPolynomial.eval ![x, y]) (aeval_homog3_one f)
  rw [← h]
  have hcomp : ∀ P : MvPolynomial (Fin 3) F,
      MvPolynomial.eval ![x, y]
        (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : MvPolynomial (Fin 2) F)] P) =
      MvPolynomial.eval ![x, y, 1] P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C r => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a i ha =>
      simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, ha]
      fin_cases i <;> simp
  exact (hcomp (homog3 f)).symm

lemma map_homog3 {F G : Type*} [CommRing F] [CommRing G] (φ : F →+* G)
    (hφ : Function.Injective φ) (f : MvPolynomial (Fin 2) F) :
    MvPolynomial.map φ (homog3 f) = homog3 (MvPolynomial.map φ f) := by
  have hsupp : (MvPolynomial.map φ f).support = f.support := by
    ext d
    simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map,
      map_eq_zero_iff φ hφ]
  unfold homog3
  rw [map_sum, hsupp]
  apply Finset.sum_congr rfl
  intro m _
  simp [MvPolynomial.coeff_map]

lemma eval_homog3_zero_rat (l : L) (hdeg : (poly l).totalDegree = 3) (x y : ℚ) :
    MvPolynomial.eval ![x, y, 0] (homog3 (rat l)) =
      ((l.filter (fun t => t.2.1 + t.2.2 == 3)).map
        (fun t => (t.1 : ℚ) * x ^ t.2.1 * y ^ t.2.2)).sum := by
  have hrat_deg : (rat l).totalDegree = 3 := by rw [rat_totalDegree, hdeg]
  have h1 : MvPolynomial.eval ![x, y, 0] (homog3 (rat l)) =
      ∑ k ∈ Finset.range 4, ((rat l).coeff (Finsupp.single 0 (3 - k) + Finsupp.single 1 k)) *
        x ^ (3 - k) * y ^ k := by
    unfold homog3
    rw [map_sum]
    have hsplit : ∀ m ∈ (rat l).support,
        MvPolynomial.eval ![x, y, 0]
          (MvPolynomial.C ((rat l).coeff m) * MvPolynomial.X 0 ^ m 0 *
            MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ (3 - (m 0 + m 1))) =
        if m 0 + m 1 = 3 then (rat l).coeff m * x ^ m 0 * y ^ m 1 else 0 := by
      intro m hm
      have hle : m 0 + m 1 ≤ 3 := by
        have := MvPolynomial.le_totalDegree hm
        rw [fin2_finsupp_sum, hrat_deg] at this
        exact this
      simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      by_cases h3 : m 0 + m 1 = 3
      · simp [h3]
      · have hne : 3 - (m 0 + m 1) ≠ 0 := by omega
        simp [h3, zero_pow hne]
    rw [Finset.sum_congr rfl hsplit]
    let S3 : Finset (Fin 2 →₀ ℕ) := (Finset.range 4).image
      (fun k => Finsupp.single (0 : Fin 2) (3 - k) + Finsupp.single 1 k)
    have hsub : ((rat l).support.filter (fun m => m 0 + m 1 = 3)) ⊆ S3 := by
      intro m hm
      have h3 := (Finset.mem_filter.mp hm).2
      rw [Finset.mem_image]
      refine ⟨m 1, Finset.mem_range.mpr (by omega), ?_⟩
      ext j; fin_cases j <;> simp <;> omega
    rw [← Finset.sum_filter]
    have hext : ∑ m ∈ (rat l).support.filter (fun m => m 0 + m 1 = 3),
        (rat l).coeff m * x ^ m 0 * y ^ m 1 =
      ∑ m ∈ S3, (rat l).coeff m * x ^ m 0 * y ^ m 1 := by
      apply Finset.sum_subset hsub
      intro m hm hnot
      have h3 : m 0 + m 1 = 3 := by
        rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
        have hk4 := Finset.mem_range.mp hk
        simp; omega
      have hns : m ∉ (rat l).support := fun hs => hnot (Finset.mem_filter.mpr ⟨hs, h3⟩)
      have h0 : (rat l).coeff m = 0 := by
        by_contra hne; exact hns (MvPolynomial.mem_support_iff.mpr hne)
      simp [h0]
    rw [hext, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro k hk
      have hk4 := Finset.mem_range.mp hk
      simp
    · intro k1 _ k2 _ heq
      have := DFunLike.congr_fun heq 1
      simpa using this
  have h2 : ∀ ls : L,
      ((ls.filter (fun t => t.2.1 + t.2.2 == 3)).map
        (fun t => (t.1 : ℚ) * x ^ t.2.1 * y ^ t.2.2)).sum =
      ∑ k ∈ Finset.range 4, ((rat ls).coeff (Finsupp.single 0 (3 - k) + Finsupp.single 1 k)) *
        x ^ (3 - k) * y ^ k := by
    intro ls
    induction ls with
    | nil => simp [rat, poly]
    | cons t ts ih =>
      have hterm : ∀ k ∈ Finset.range 4,
          (MvPolynomial.C (t.1 : ℚ) * (MvPolynomial.X 0 : QP) ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2).coeff
            (Finsupp.single 0 (3 - k) + Finsupp.single 1 k) =
          if t.2.1 + t.2.2 = 3 ∧ k = t.2.2 then (t.1 : ℚ) else 0 := by
        intro k hk
        have hk4 := Finset.mem_range.mp hk
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one,
          MvPolynomial.coeff_monomial]
        by_cases hcond : t.2.1 + t.2.2 = 3 ∧ k = t.2.2
        · have heq : Finsupp.single (0 : Fin 2) t.2.1 + Finsupp.single 1 t.2.2 =
              Finsupp.single 0 (3 - k) + Finsupp.single 1 k := by
            ext j; fin_cases j <;> simp <;> omega
          rw [if_pos heq, if_pos hcond]
        · have hne : Finsupp.single (0 : Fin 2) t.2.1 + Finsupp.single 1 t.2.2 ≠
              Finsupp.single 0 (3 - k) + Finsupp.single 1 k := by
            intro heq
            have h0 := DFunLike.congr_fun heq 0
            have h1 := DFunLike.congr_fun heq 1
            simp at h0 h1
            exact hcond ⟨by omega, h1.symm⟩
          rw [if_neg hne, if_neg hcond]
      have hrat_cons : rat (t :: ts) =
          MvPolynomial.C (t.1 : ℚ) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 + rat ts := by
        simp [rat, poly]
      have hsum_cons :
          ∑ k ∈ Finset.range 4, (rat (t :: ts)).coeff (Finsupp.single 0 (3 - k) + Finsupp.single 1 k) *
            x ^ (3 - k) * y ^ k =
          (∑ k ∈ Finset.range 4,
            (if t.2.1 + t.2.2 = 3 ∧ k = t.2.2 then (t.1 : ℚ) else 0) * x ^ (3 - k) * y ^ k) +
          ∑ k ∈ Finset.range 4, (rat ts).coeff (Finsupp.single 0 (3 - k) + Finsupp.single 1 k) *
            x ^ (3 - k) * y ^ k := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k hk
        rw [hrat_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hterm k hk]
        ring
      rw [hsum_cons, ← ih]
      by_cases ht : (t.2.1 + t.2.2 == 3) = true
      · have h3 : t.2.1 + t.2.2 = 3 := beq_iff_eq.mp ht
        rw [List.filter_cons, ht]
        simp only [↓reduceIte, List.map_cons, List.sum_cons]
        congr 1
        have hmem : t.2.2 ∈ Finset.range 4 := Finset.mem_range.mpr (by omega)
        have hsingle : ∀ k ∈ Finset.range 4,
            (if t.2.1 + t.2.2 = 3 ∧ k = t.2.2 then (t.1 : ℚ) else 0) * x ^ (3 - k) * y ^ k =
            if k = t.2.2 then (t.1 : ℚ) * x ^ t.2.1 * y ^ t.2.2 else 0 := by
          intro k _
          by_cases hk : k = t.2.2
          · subst hk
            have h3k : 3 - t.2.2 = t.2.1 := by omega
            simp [h3, h3k]
          · simp [hk]
        rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq' (Finset.range 4) t.2.2]
        simp [hmem]
      · have h3 : t.2.1 + t.2.2 ≠ 3 := fun heq => ht (beq_iff_eq.mpr heq)
        have hpt : (t.2.1 + t.2.2 == 3) = false := Bool.eq_false_iff.mpr ht
        rw [List.filter_cons, hpt]
        simp [h3]
  rw [h1, h2 l]

lemma Dset_iff_homog3 {l : L} (hdeg : (poly l).totalDegree = 3) :
    (∀ s : ℚ, some s ∈ Dset l ↔ MvPolynomial.eval ![1, s, 0] (homog3 (rat l)) = 0) ∧
    (none ∈ Dset l ↔ MvPolynomial.eval ![0, 1, 0] (homog3 (rat l)) = 0) := by
  constructor
  · intro s
    simp only [Dset, Set.mem_ofPred_eq, Option.isSome_some, ↓reduceIte, Option.getD_some]
    rw [eval_homog3_zero_rat l hdeg 1 s]
  · simp only [Dset, Set.mem_ofPred_eq, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      Option.getD_none]
    rw [eval_homog3_zero_rat l hdeg 0 1]

lemma Dset_finite {l : L} (hdeg : (poly l).totalDegree = 3) : (Dset l).Finite := by
  have hrat_deg : (rat l).totalDegree = 3 := by rw [rat_totalDegree, hdeg]
  let Q3 : Polynomial ℚ := ∑ k ∈ Finset.range 4,
    Polynomial.C ((rat l).coeff (Finsupp.single 0 (3 - k) + Finsupp.single 1 k)) * Polynomial.X ^ k
  have hQ3_eval : ∀ s : ℚ, Q3.eval s = MvPolynomial.eval ![1, s, 0] (homog3 (rat l)) := by
    intro s
    unfold homog3
    rw [map_sum]
    have hsplit : ∀ m ∈ (rat l).support,
        MvPolynomial.eval ![(1 : ℚ), s, 0]
          (MvPolynomial.C ((rat l).coeff m) * MvPolynomial.X 0 ^ m 0 *
            MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ (3 - (m 0 + m 1))) =
        if m 0 + m 1 = 3 then (rat l).coeff m * s ^ m 1 else 0 := by
      intro m hm
      have hle : m 0 + m 1 ≤ 3 := by
        have := MvPolynomial.le_totalDegree hm
        rw [fin2_finsupp_sum, hrat_deg] at this
        exact this
      simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, one_pow, mul_one]
      by_cases h3 : m 0 + m 1 = 3
      · simp [h3]
      · have hne : 3 - (m 0 + m 1) ≠ 0 := by omega
        simp [h3, zero_pow hne]
    rw [Finset.sum_congr rfl hsplit, ← Finset.sum_filter]
    let S3 : Finset (Fin 2 →₀ ℕ) := (Finset.range 4).image
      (fun k => Finsupp.single (0 : Fin 2) (3 - k) + Finsupp.single 1 k)
    have hsub : ((rat l).support.filter (fun m => m 0 + m 1 = 3)) ⊆ S3 := by
      intro m hm
      have h3 := (Finset.mem_filter.mp hm).2
      rw [Finset.mem_image]
      refine ⟨m 1, Finset.mem_range.mpr (by omega), ?_⟩
      ext j; fin_cases j <;> simp <;> omega
    have hext : ∑ m ∈ (rat l).support.filter (fun m => m 0 + m 1 = 3),
        (rat l).coeff m * s ^ m 1 =
      ∑ m ∈ S3, (rat l).coeff m * s ^ m 1 := by
      apply Finset.sum_subset hsub
      intro m hm hnot
      have h3 : m 0 + m 1 = 3 := by
        rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
        have hk4 := Finset.mem_range.mp hk
        simp; omega
      have hns : m ∉ (rat l).support := fun hs => hnot (Finset.mem_filter.mpr ⟨hs, h3⟩)
      have h0 : (rat l).coeff m = 0 := by
        by_contra hne; exact hns (MvPolynomial.mem_support_iff.mpr hne)
      simp [h0]
    rw [hext, Finset.sum_image]
    · change (Polynomial.evalRingHom s) Q3 = _
      unfold Q3
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp
    · intro k1 _ k2 _ heq
      have := DFunLike.congr_fun heq 1
      simpa using this
  have hQ3_ne : Q3 ≠ 0 := by
    have hne : (rat l).support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have : (rat l).totalDegree = 0 := by unfold MvPolynomial.totalDegree; rw [hempty]; simp
      omega
    obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup (rat l).support hne (fun s => s.sum fun _ e => e)
    have hsum3 : m 0 + m 1 = 3 := by rw [← fin2_finsupp_sum]; exact hmax.symm.trans hrat_deg
    intro h0
    have hsum_coeff : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℚ),
        (∑ i ∈ s, f i).coeff (m 1) = ∑ i ∈ s, (f i).coeff (m 1) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
    have hcoeff : Q3.coeff (m 1) = (rat l).coeff m := by
      simp only [Q3, hsum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq (Finset.range 4) (m 1)]
      have hmem : m 1 ∈ Finset.range 4 := Finset.mem_range.mpr (by omega)
      simp only [hmem, ↓reduceIte]
      congr 1
      ext j; fin_cases j <;> simp <;> omega
    rw [h0, Polynomial.coeff_zero] at hcoeff
    exact MvPolynomial.mem_support_iff.mp hm hcoeff.symm
  have hsub : Dset l ⊆ {none} ∪ some '' {s : ℚ | Q3.eval s = 0} := by
    intro o ho
    cases o with
    | none => exact Or.inl rfl
    | some s =>
      right
      refine ⟨s, ?_, rfl⟩
      change Q3.eval s = 0
      rw [hQ3_eval]
      exact (Dset_iff_homog3 hdeg).1 s |>.mp ho
  exact ((Set.finite_singleton none).union ((Polynomial.finite_setOfPred_isRoot hQ3_ne).image some)).subset hsub

def linForm {F : Type*} [CommRing F] (A : Matrix (Fin 3) (Fin 3) F) (i : Fin 3) :
    MvPolynomial (Fin 3) F :=
  ∑ j : Fin 3, MvPolynomial.C (A i j) * MvPolynomial.X j

def actMat {F : Type*} [CommRing F] (A : Matrix (Fin 3) (Fin 3) F) :
    MvPolynomial (Fin 3) F →ₐ[F] MvPolynomial (Fin 3) F :=
  MvPolynomial.aeval (linForm A)

lemma actMat_comp {F : Type*} [CommRing F] (A B : Matrix (Fin 3) (Fin 3) F)
    (P : MvPolynomial (Fin 3) F) :
    actMat B (actMat A P) = actMat (A * B) P := by
  have h : (actMat B).comp (actMat A) = actMat (A * B) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, actMat, MvPolynomial.aeval_X, linForm, Matrix.mul_apply,
      Fin.sum_univ_three, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    ring
  exact AlgHom.congr_fun h P

lemma actMat_one {F : Type*} [CommRing F] (P : MvPolynomial (Fin 3) F) :
    actMat (1 : Matrix (Fin 3) (Fin 3) F) P = P := by
  change actMat (1 : Matrix (Fin 3) (Fin 3) F) P = AlgHom.id F _ P
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  simp [actMat, linForm, Matrix.one_apply]

lemma eval_actMat {F : Type*} [CommRing F] (A : Matrix (Fin 3) (Fin 3) F)
    (P : MvPolynomial (Fin 3) F) (v : Fin 3 → F) :
    MvPolynomial.eval v (actMat A P) = MvPolynomial.eval (A.mulVec v) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [actMat]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a i ha =>
    rw [map_mul, map_mul, map_mul, ha]
    simp [actMat, linForm, Matrix.mulVec, dotProduct]

lemma actMat_isHomogeneous {F : Type*} [CommRing F] (A : Matrix (Fin 3) (Fin 3) F) {k : ℕ}
    {P : MvPolynomial (Fin 3) F} (hP : P.IsHomogeneous k) :
    (actMat A P).IsHomogeneous k := by
  have hlin : ∀ i : Fin 3, (linForm A i).IsHomogeneous 1 := by
    intro i
    unfold linForm
    apply MvPolynomial.IsHomogeneous.sum
    intro j _
    simpa using (MvPolynomial.isHomogeneous_C _ (A i j)).mul (MvPolynomial.isHomogeneous_X F j)
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  apply MvPolynomial.IsHomogeneous.sum
  intro m hm
  have hsum : m 0 + m 1 + m 2 = k := by
    rw [← fin3_finsupp_weight_one]
    exact hP (MvPolynomial.mem_support_iff.mp hm)
  rw [actMat, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three]
  have h0 : (MvPolynomial.C (P.coeff m) : MvPolynomial (Fin 3) F).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  have h1 := (hlin 0).pow (m 0)
  have h2 := (hlin 1).pow (m 1)
  have h3 := (hlin 2).pow (m 2)
  have hmul := h0.mul (h1.mul (h2.mul h3))
  have hdeg : 0 + (1 * m 0 + (1 * m 1 + 1 * m 2)) = k := by omega
  rw [hdeg] at hmul
  simpa [MvPolynomial.algebraMap_eq, mul_assoc] using hmul

lemma map_actMat {F G : Type*} [CommRing F] [CommRing G] (φ : F →+* G)
    (A : Matrix (Fin 3) (Fin 3) F) (P : MvPolynomial (Fin 3) F) :
    MvPolynomial.map φ (actMat A P) = actMat (A.map φ) (MvPolynomial.map φ P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [actMat]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a i ha =>
    rw [map_mul, map_mul, map_mul, map_mul, ha]
    simp [actMat, linForm]

def homogDeg (P : R) (d : ℕ) : MvPolynomial (Fin 3) K :=
  ∑ m ∈ P.support,
    MvPolynomial.C (P.coeff m) * MvPolynomial.X 0 ^ (m 0) *
      MvPolynomial.X 1 ^ (m 1) * MvPolynomial.X 2 ^ (d - (m 0 + m 1))

lemma homogDeg_isHomogeneous (P : R) {d : ℕ} (hd : P.totalDegree ≤ d) :
    (homogDeg P d).IsHomogeneous d := by
  unfold homogDeg
  apply MvPolynomial.IsHomogeneous.sum
  intro m hm
  have hle : m 0 + m 1 ≤ d := by
    have := MvPolynomial.le_totalDegree hm
    rw [fin2_finsupp_sum] at this
    omega
  have hmul := (((MvPolynomial.isHomogeneous_C _ (P.coeff m)).mul
    ((MvPolynomial.isHomogeneous_X K (0 : Fin 3)).pow (m 0))).mul
    ((MvPolynomial.isHomogeneous_X K (1 : Fin 3)).pow (m 1))).mul
    ((MvPolynomial.isHomogeneous_X K (2 : Fin 3)).pow (d - (m 0 + m 1)))
  have hdeg : 0 + 1 * m 0 + 1 * m 1 + 1 * (d - (m 0 + m 1)) = d := by omega
  rwa [hdeg] at hmul

lemma aeval_homogDeg_one (P : R) (d : ℕ) :
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : R)] (homogDeg P d) = P := by
  unfold homogDeg
  rw [map_sum]
  conv_rhs => rw [P.as_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one, MvPolynomial.algebraMap_eq]
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one,
    ← fin2_finsupp_eq m]

lemma eq_of_isHomogeneous_aeval_one {H1 H2 : MvPolynomial (Fin 3) K} {d : ℕ}
    (h1 : H1.IsHomogeneous d) (h2 : H2.IsHomogeneous d)
    (heq : MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : R)] H1 =
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : R)] H2) :
    H1 = H2 := by
  have hsub : (H1 - H2).IsHomogeneous d := h1.sub h2
  have hzero : MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : R)] (H1 - H2) = 0 := by
    rw [map_sub, heq, sub_self]
  suffices H1 - H2 = 0 by exact sub_eq_zero.mp this
  ext m
  rw [MvPolynomial.coeff_zero]
  by_contra hne
  have hm_sum : m 0 + m 1 + m 2 = d := by
    rw [← fin3_finsupp_weight_one]; exact hsub hne
  let m2 : Fin 2 →₀ ℕ := Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1)
  have hcoeff : (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : R)] (H1 - H2)).coeff m2 =
      (H1 - H2).coeff m := by
    conv_lhs => rw [(H1 - H2).as_sum]
    rw [map_sum, MvPolynomial.coeff_sum]
    have hterm : ∀ n ∈ (H1 - H2).support,
        (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : R)]
          (MvPolynomial.monomial n ((H1 - H2).coeff n))).coeff m2 =
        if n = m then (H1 - H2).coeff m else 0 := by
      intro n hn
      have hn_sum : n 0 + n 1 + n 2 = d := by
        rw [← fin3_finsupp_weight_one]; exact hsub (MvPolynomial.mem_support_iff.mp hn)
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, one_pow, mul_one, MvPolynomial.algebraMap_eq]
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial]
      by_cases hnm : n = m
      · subst hnm; simp [m2]
      · have hne2 : Finsupp.single (0 : Fin 2) (n 0) + Finsupp.single 1 (n 1) ≠ m2 := by
          intro h2eq
          apply hnm
          have h0 := DFunLike.congr_fun h2eq 0
          have h1 := DFunLike.congr_fun h2eq 1
          simp [m2] at h0 h1
          ext j; fin_cases j <;> dsimp <;> omega
        rw [if_neg hne2, if_neg hnm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (H1 - H2).support m]
    simp [MvPolynomial.mem_support_iff.mpr hne]
  rw [hzero, MvPolynomial.coeff_zero] at hcoeff
  exact hne hcoeff.symm

lemma pgl3_transform {l : L} (hl : one l) (hdeg : (poly l).totalDegree = 3)
    (A B : Matrix (Fin 3) (Fin 3) ℚ) (hAB : A * B = 1) (hBA : B * A = 1) :
    ∃ (l' : L) (c_pos : ℚ) (p q : M),
      0 < c_pos ∧
      rat l' = MvPolynomial.C c_pos *
        MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : QP)]
          (actMat A (homog3 (rat l))) ∧
      one l' ∧ (poly l').totalDegree = 3 ∧
      iso l l' p q ∧
      (X l p).ncard + (Dset l).ncard = (X l' q).ncard + (Dset l').ncard := by
  classical
  let gQ : QP := MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : QP)]
    (actMat A (homog3 (rat l)))
  obtain ⟨l', c_pos, hc_pos, hrat_l', hdeg_l'⟩ := integral_rep gQ
  have hc_ne : c_pos ≠ 0 := hc_pos.ne'
  let AK : Matrix (Fin 3) (Fin 3) K := A.map (algebraMap ℚ K)
  let BK : Matrix (Fin 3) (Fin 3) K := B.map (algebraMap ℚ K)
  have hAKBK : AK * BK = 1 := by
    rw [← Matrix.map_mul, hAB, Matrix.map_one _ (map_zero _) (map_one _)]
  have hBKAK : BK * AK = 1 := by
    rw [← Matrix.map_mul, hBA, Matrix.map_one _ (map_zero _) (map_one _)]
  let Fh : MvPolynomial (Fin 3) K := homog3 (extK l)
  let Gh : MvPolynomial (Fin 3) K := actMat AK Fh
  have hFh_hom : Fh.IsHomogeneous 3 :=
    homog3_isHomogeneous (extK l) (by rw [totalDegree_extK, hdeg])
  have hGh_hom : Gh.IsHomogeneous 3 := actMat_isHomogeneous AK hFh_hom
  have hGh_back : actMat BK Gh = Fh := by rw [actMat_comp, hAKBK, actMat_one]
  have hFh_ne_zero_at0 : MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (0 : R)] Fh ≠ 0 := by
    intro h0
    have hdeg_ext : (extK l).totalDegree = 3 := by rw [totalDegree_extK, hdeg]
    have hne : (extK l).support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have : (extK l).totalDegree = 0 := by unfold MvPolynomial.totalDegree; rw [hempty]; simp
      omega
    obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup (extK l).support hne (fun s => s.sum fun _ e => e)
    have hsum3 : m 0 + m 1 = 3 := by rw [← fin2_finsupp_sum]; exact hmax.symm.trans hdeg_ext
    have hcoeff : (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (0 : R)] Fh).coeff m =
        (extK l).coeff m := by
      unfold Fh homog3
      rw [map_sum, MvPolynomial.coeff_sum]
      have hterm : ∀ n ∈ (extK l).support,
          (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (0 : R)]
            (MvPolynomial.C ((extK l).coeff n) * MvPolynomial.X 0 ^ n 0 *
              MvPolynomial.X 1 ^ n 1 * MvPolynomial.X 2 ^ (3 - (n 0 + n 1)))).coeff m =
          if n = m then (extK l).coeff m else 0 := by
        intro n hn
        have hn_le : n 0 + n 1 ≤ 3 := by
          have := MvPolynomial.le_totalDegree hn
          rw [fin2_finsupp_sum, hdeg_ext] at this
          exact this
        simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, MvPolynomial.algebraMap_eq]
        by_cases h3 : n 0 + n 1 = 3
        · rw [show 3 - (n 0 + n 1) = 0 by omega, pow_zero, mul_one,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one,
            ← fin2_finsupp_eq n, MvPolynomial.coeff_monomial]
          by_cases hnm : n = m
          · subst hnm; simp
          · simp [hnm]
        · have hne0 : 3 - (n 0 + n 1) ≠ 0 := by omega
          have hnm : n ≠ m := fun heq => h3 (heq ▸ hsum3)
          rw [zero_pow hne0, mul_zero, MvPolynomial.coeff_zero]
          simp [hnm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (extK l).support m]
      simp [hm]
    rw [h0, MvPolynomial.coeff_zero] at hcoeff
    exact MvPolynomial.mem_support_iff.mp hm hcoeff.symm
  let gK : R := MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : R)] Gh
  have hext_l' : extK l' = MvPolynomial.C (algebraMap ℚ K c_pos) * gK := by
    have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K :=
      Subsingleton.elim _ _
    have hmap_rat : MvPolynomial.map (algebraMap ℚ K) (rat l) = extK l := by
      unfold extK rat; rw [MvPolynomial.map_map, hcomp]
    have hmap_l' : MvPolynomial.map (algebraMap ℚ K) (rat l') = extK l' := by
      unfold extK rat; rw [MvPolynomial.map_map, hcomp]
    rw [← hmap_l', hrat_l', map_mul, MvPolynomial.map_C]
    congr 1
    have hcomm : ∀ P : MvPolynomial (Fin 3) ℚ,
        MvPolynomial.map (algebraMap ℚ K)
          (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : QP)] P) =
        MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : R)]
          (MvPolynomial.map (algebraMap ℚ K) P) := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C r => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | mul_X a i ha =>
        simp only [map_mul, ha, MvPolynomial.aeval_X, MvPolynomial.map_X]
        fin_cases i <;> simp
    rw [hcomm, map_actMat, map_homog3 _ (algebraMap ℚ K).injective, hmap_rat]
  have hgK_deg_le : gK.totalDegree ≤ 3 := by
    unfold gK
    conv_lhs => rw [Gh.as_sum]
    rw [map_sum]
    apply (totalDegree_finset_sum_le _ _).trans
    apply Finset.sup_le
    intro m hm
    have hsum3 : m 0 + m 1 + m 2 = 3 := by
      rw [← fin3_finsupp_weight_one]; exact hGh_hom (MvPolynomial.mem_support_iff.mp hm)
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, one_pow, mul_one, MvPolynomial.algebraMap_eq]
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.C_mul_monomial, mul_one]
    by_cases h0 : Gh.coeff m = 0
    · simp [h0]
    · rw [MvPolynomial.totalDegree_monomial _ h0, fin2_finsupp_sum]
      simp
      omega
  have hgK_deg : gK.totalDegree = 3 := by
    by_contra hlt
    have hle2 : gK.totalDegree ≤ 2 := by omega
    have hGh_eq : Gh = MvPolynomial.X 2 * homogDeg gK 2 := by
      apply eq_of_isHomogeneous_aeval_one hGh_hom
      · have h1 := (MvPolynomial.isHomogeneous_X K (2 : Fin 3)).mul (homogDeg_isHomogeneous gK hle2)
        simpa using h1
      · simp only [map_mul, MvPolynomial.aeval_X, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, one_mul, aeval_homogDeg_one]
        rfl
    have hFh_fac : Fh = linForm BK 2 * actMat BK (homogDeg gK 2) := by
      rw [← hGh_back, hGh_eq, map_mul]
      simp [actMat]
    have hF_fac : extK l =
        MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : R)] (linForm BK 2) *
        MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : R)] (actMat BK (homogDeg gK 2)) := by
      rw [← aeval_homog3_one (extK l)]
      change _ = _
      rw [← map_mul, ← hFh_fac]
    let L2 : R := MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : R)] (linForm BK 2)
    let Q2 : R := MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : R)] (actMat BK (homogDeg gK 2))
    have hL2_eq : L2 = MvPolynomial.C (BK 2 0) * MvPolynomial.X 0 +
        MvPolynomial.C (BK 2 1) * MvPolynomial.X 1 + MvPolynomial.C (BK 2 2) := by
      simp [L2, linForm, Fin.sum_univ_three]
    by_cases h01 : BK 2 0 = 0 ∧ BK 2 1 = 0
    · have hlin2 : linForm BK 2 = MvPolynomial.C (BK 2 2) * MvPolynomial.X 2 := by
        simp [linForm, Fin.sum_univ_three, h01.1, h01.2]
      apply hFh_ne_zero_at0
      rw [hFh_fac, hlin2, map_mul, map_mul]
      simp
    · have hL2_deg : L2.totalDegree = 1 := by
        have hle1 : L2.totalDegree ≤ 1 := by
          rw [hL2_eq]
          apply (MvPolynomial.totalDegree_add _ _).trans (max_le _ (by simp))
          apply (MvPolynomial.totalDegree_add _ _).trans (max_le _ _)
          · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
          · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
        have hge1 : 1 ≤ L2.totalDegree := by
          by_cases hb0 : BK 2 0 ≠ 0
          · have hc0 : L2.coeff (Finsupp.single 0 1) = BK 2 0 := by
              rw [hL2_eq]
              have hne1 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := by
                intro h; have := DFunLike.congr_fun h 0; simp at this
              have hne2 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
                intro h; have := DFunLike.congr_fun h 0; simp at this
              simp [MvPolynomial.coeff_X', hne1, hne2]
            have := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr (by rw [hc0]; exact hb0))
            rw [fin2_finsupp_sum] at this; simpa using this
          · push Not at hb0
            have hb1 : BK 2 1 ≠ 0 := fun h => h01 ⟨hb0, h⟩
            have hc1 : L2.coeff (Finsupp.single 1 1) = BK 2 1 := by
              rw [hL2_eq]
              have hne0 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
                intro h; have := DFunLike.congr_fun h 1; simp at this
              have hne2 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
                intro h; have := DFunLike.congr_fun h 1; simp at this
              simp [MvPolynomial.coeff_X', hne0, hne2]
            have := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr (by rw [hc1]; exact hb1))
            rw [fin2_finsupp_sum] at this; simpa using this
        omega
      have hF_fac' : extK l = L2 * Q2 := hF_fac
      have hL2_ne : L2 ≠ 0 := fun h0 => by rw [h0, MvPolynomial.totalDegree_zero] at hL2_deg; omega
      have hQ2_ne : Q2 ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hF_fac'
        exact hl.1.ne_zero hF_fac'
      have hQ2_deg : Q2.totalDegree = 2 := by
        have := MvPolynomial.totalDegree_mul_of_isDomain hL2_ne hQ2_ne
        rw [← hF_fac', totalDegree_extK, hdeg, hL2_deg] at this
        omega
      rcases hl.1.isUnit_or_isUnit hF_fac' with hU | hU
      · have := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hU).2; omega
      · have := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hU).2; omega
  have hgK_irr : Irreducible gK := by
    have hgK_ne : gK ≠ 0 := fun h0 => by rw [h0, MvPolynomial.totalDegree_zero] at hgK_deg; omega
    refine ⟨fun hU => by
        have := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hU).2; omega,
      fun P Q hPQ => ?_⟩
    by_contra hneither
    push Not at hneither
    have hPne : P ≠ 0 := fun h0 => hgK_ne (by rw [hPQ, h0, zero_mul])
    have hQne : Q ≠ 0 := fun h0 => hgK_ne (by rw [hPQ, h0, mul_zero])
    have hPpos : 0 < P.totalDegree := by
      by_contra h0
      have h0' : P.totalDegree = 0 := by omega
      have hPc : P = MvPolynomial.C (P.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0'
      have hc0 : P.coeff 0 ≠ 0 := fun hc => hPne (by rw [hPc, hc, map_zero])
      exact hneither.1 (by rw [hPc]; exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
    have hQpos : 0 < Q.totalDegree := by
      by_contra h0
      have h0' : Q.totalDegree = 0 := by omega
      have hQc : Q = MvPolynomial.C (Q.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0'
      have hc0 : Q.coeff 0 ≠ 0 := fun hc => hQne (by rw [hQc, hc, map_zero])
      exact hneither.2 (by rw [hQc]; exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
    have hdeg_sum : P.totalDegree + Q.totalDegree = 3 := by
      rw [← MvPolynomial.totalDegree_mul_of_isDomain hPne hQne, ← hPQ, hgK_deg]
    let Ph := homogDeg P P.totalDegree
    let Qh := homogDeg Q Q.totalDegree
    have hGh_eq : Gh = Ph * Qh := by
      apply eq_of_isHomogeneous_aeval_one hGh_hom
      · have hmul := (homogDeg_isHomogeneous P le_rfl).mul (homogDeg_isHomogeneous Q le_rfl)
        rwa [hdeg_sum] at hmul
      · simp only [map_mul, Ph, Qh, aeval_homogDeg_one]
        exact hPQ
    have hFh_eq : Fh = actMat BK Ph * actMat BK Qh := by
      rw [← hGh_back, hGh_eq, map_mul]
    let P' : R := MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : R)] (actMat BK Ph)
    let Q' : R := MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : R)] (actMat BK Qh)
    have hF_eq : extK l = P' * Q' := by
      rw [← aeval_homog3_one (extK l)]
      change MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : R)] Fh = _
      rw [hFh_eq, map_mul]
    have hconst_contra : ∀ (H : MvPolynomial (Fin 3) K) (d : ℕ),
        H.IsHomogeneous d → 0 < d → H ∣ Fh →
        IsUnit (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : R)] H) → False := by
      intro H d hH hd hHdvd hHu
      have hdeg0 := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hHu).2
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
      let c := (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : R)] H).coeff 0
      have hHeq : H = MvPolynomial.C c * MvPolynomial.X 2 ^ d := by
        apply eq_of_isHomogeneous_aeval_one hH
        · simpa using (MvPolynomial.isHomogeneous_C _ c).mul
            ((MvPolynomial.isHomogeneous_X K (2 : Fin 3)).pow d)
        · rw [hC]; simp [c]
      rcases hHdvd with ⟨T, hT⟩
      apply hFh_ne_zero_at0
      rw [hT, hHeq, map_mul, map_mul, map_pow]
      simp [zero_pow hd.ne']
    rcases hl.1.isUnit_or_isUnit hF_eq with hU | hU
    · exact hconst_contra (actMat BK Ph) P.totalDegree
        (actMat_isHomogeneous BK (homogDeg_isHomogeneous P le_rfl)) hPpos ⟨actMat BK Qh, hFh_eq⟩ hU
    · exact hconst_contra (actMat BK Qh) Q.totalDegree
        (actMat_isHomogeneous BK (homogDeg_isHomogeneous Q le_rfl)) hQpos
        ⟨actMat BK Ph, by rw [hFh_eq, mul_comm]⟩ hU
  have hl'_absq : absq l' := by
    change Irreducible (extK l')
    rw [hext_l']
    exact (associated_unit_mul_left gK _ ((isUnit_iff_ne_zero.mpr ((map_ne_zero _).mpr hc_ne)).map
      MvPolynomial.C)).irreducible_iff.mpr hgK_irr
  have hl'_deg : (poly l').totalDegree = 3 := by
    rw [← totalDegree_extK, hext_l',
      MvPolynomial.totalDegree_mul_of_isDomain
        (MvPolynomial.C_ne_zero.mpr ((map_ne_zero _).mpr hc_ne))
        (fun h0 => by rw [h0, MvPolynomial.totalDegree_zero] at hgK_deg; omega),
      MvPolynomial.totalDegree_C, zero_add, hgK_deg]
  -- Construct rational maps p (from B) and q (from A) by clearing matrix denominators.
  let mkMap (M0 : Matrix (Fin 3) (Fin 3) ℚ) :
      Σ' (N : ℕ) (m : M), 0 < N ∧ (poly m.1).totalDegree ≤ 1 ∧
        (∀ i : Fin 3, ∀ x y : ℚ,
          let f : L := if i = 2 then m.1 else if i = 0 then m.2.1 else m.2.2
          evQ f (x, y) = (N : ℚ) * (M0.mulVec ![x, y, 1]) i) ∧
        (∀ i : Fin 3, ∀ x y : K,
          let f : L := if i = 2 then m.1 else if i = 0 then m.2.1 else m.2.2
          ev f (x, y) = algebraMap ℚ K (N : ℚ) * ((M0.map (algebraMap ℚ K)).mulVec ![x, y, 1]) i) := by
    let N : ℕ := ∏ i : Fin 3, ∏ j : Fin 3, (M0 i j).den
    have hNpos : 0 < N := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (M0 i j).pos
    let ent (i j : Fin 3) : ℤ := (M0 i j).num * ((N / (M0 i j).den : ℕ) : ℤ)
    have hentQ : ∀ i j : Fin 3, (ent i j : ℚ) = (N : ℚ) * M0 i j := by
      intro i j
      have hdvd : (M0 i j).den ∣ N :=
        dvd_trans (Finset.dvd_prod_of_mem (fun k => (M0 i k).den) (Finset.mem_univ j))
          (Finset.dvd_prod_of_mem (fun r => ∏ k : Fin 3, (M0 r k).den) (Finset.mem_univ i))
      have hden_ne : ((M0 i j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (M0 i j).pos.ne'
      have hmul : ((N / (M0 i j).den : ℕ) : ℚ) * ((M0 i j).den : ℚ) = (N : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hdiv : ((N / (M0 i j).den : ℕ) : ℚ) = (N : ℚ) / ((M0 i j).den : ℚ) :=
        (eq_div_iff hden_ne).mpr hmul
      simp only [ent, Int.cast_mul, Int.cast_natCast]
      rw [hdiv]
      calc
        ((M0 i j).num : ℚ) * ((N : ℚ) / ((M0 i j).den : ℚ))
            = (N : ℚ) * (((M0 i j).num : ℚ) / ((M0 i j).den : ℚ)) := by ring
        _ = (N : ℚ) * M0 i j := by rw [Rat.num_div_den]
    let row (i : Fin 3) : L := [(ent i 0, 1, 0), (ent i 1, 0, 1), (ent i 2, 0, 0)]
    have hrow_deg : (poly (row 2)).totalDegree ≤ 1 := by
      simp only [row, poly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        pow_one, pow_zero, mul_one]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
      · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; omega))
        exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
    refine ⟨N, (row 2, row 0, row 1), hNpos, hrow_deg, ?_, ?_⟩
    · intro i x y
      have hrow : ∀ r : Fin 3, evQ (row r) (x, y) = (N : ℚ) * (M0.mulVec ![x, y, 1]) r := by
        intro r
        simp only [evQ, row, poly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          map_add, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, pow_one, pow_zero, mul_one, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
        have hcast : ∀ j : Fin 3, algebraMap ℤ ℚ (ent r j) = (N : ℚ) * M0 r j := fun j => hentQ r j
        rw [hcast 0, hcast 1, hcast 2]
        ring
      fin_cases i
      · simpa using hrow 0
      · simpa using hrow 1
      · simpa using hrow 2
    · intro i x y
      have hrow : ∀ r : Fin 3, ev (row r) (x, y) =
          algebraMap ℚ K (N : ℚ) * ((M0.map (algebraMap ℚ K)).mulVec ![x, y, 1]) r := by
        intro r
        simp only [ev, row, poly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          map_add, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, pow_one, pow_zero, mul_one,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply]
        have hcast : ∀ j : Fin 3, algebraMap ℤ K (ent r j) =
            algebraMap ℚ K (N : ℚ) * algebraMap ℚ K (M0 r j) := by
          intro j
          rw [← map_mul, ← hentQ r j]
          exact (map_intCast (algebraMap ℚ K) (ent r j)).symm
        rw [hcast 0, hcast 1, hcast 2]
        ring
      fin_cases i
      · simpa using hrow 0
      · simpa using hrow 1
      · simpa using hrow 2
  obtain ⟨NB, p, hNB_pos, hp1_deg_le, hpQ, hpK⟩ := mkMap B
  obtain ⟨NA, q, hNA_pos, _, hqQ, hqK⟩ := mkMap A
  have hNB_K : algebraMap ℚ K (NB : ℚ) ≠ 0 :=
    (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hNB_pos.ne')
  have hNA_K : algebraMap ℚ K (NA : ℚ) ≠ 0 :=
    (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hNA_pos.ne')
  have hp1_iff : ∀ u : K × K, ev p.1 u = 0 ↔ (BK.mulVec ![u.1, u.2, 1]) 2 = 0 := by
    intro u
    have h := hpK 2 u.1 u.2
    simp only [↓reduceIte] at h
    rw [h, mul_eq_zero, or_iff_right hNB_K]
  have hq1_iff : ∀ v : K × K, ev q.1 v = 0 ↔ (AK.mulVec ![v.1, v.2, 1]) 2 = 0 := by
    intro v
    have h := hqK 2 v.1 v.2
    simp only [↓reduceIte] at h
    rw [h, mul_eq_zero, or_iff_right hNA_K]
  have hact_p : ∀ u : K × K,
      let w := BK.mulVec ![u.1, u.2, 1]
      act p u = (w 0 / w 2, w 1 / w 2) := by
    intro u
    have h0 := hpK 0 u.1 u.2
    have h1 := hpK 1 u.1 u.2
    have h2 := hpK 2 u.1 u.2
    simp only [Fin.reduceEq, ↓reduceIte] at h0 h1 h2
    unfold act
    rw [h0, h1, h2]
    ext <;> exact mul_div_mul_left _ _ hNB_K
  have hact_q : ∀ v : K × K,
      let w := AK.mulVec ![v.1, v.2, 1]
      act q v = (w 0 / w 2, w 1 / w 2) := by
    intro v
    have h0 := hqK 0 v.1 v.2
    have h1 := hqK 1 v.1 v.2
    have h2 := hqK 2 v.1 v.2
    simp only [Fin.reduceEq, ↓reduceIte] at h0 h1 h2
    unfold act
    rw [h0, h1, h2]
    ext <;> exact mul_div_mul_left _ _ hNA_K
  have hev_l'_eq : ∀ v : K × K, ev l' v =
      algebraMap ℚ K c_pos * MvPolynomial.eval ![v.1, v.2, 1] Gh := by
    intro v
    rw [ev_eq_eval_extK, hext_l', map_mul, MvPolynomial.eval_C]
    congr 1
    have hcomp : ∀ P : MvPolynomial (Fin 3) K,
        MvPolynomial.eval ![v.1, v.2]
          (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : R)] P) =
        MvPolynomial.eval ![v.1, v.2, 1] P := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C r => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | mul_X a i ha =>
        simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, ha]
        fin_cases i <;> simp
    exact hcomp Gh
  have hlr : ∀ u ∈ U l p, act p u ∈ U l' q ∧ act q (act p u) = u := by
    intro u ⟨hu0, hup1⟩
    let w := BK.mulVec ![u.1, u.2, 1]
    have hw2 : w 2 ≠ 0 := fun h => hup1 ((hp1_iff u).mpr h)
    have hvec : ![(act p u).1, (act p u).2, 1] = (w 2)⁻¹ • w := by
      rw [hact_p u]
      ext i
      fin_cases i
      · change w 0 / w 2 = (w 2)⁻¹ * w 0; exact div_eq_inv_mul _ _
      · change w 1 / w 2 = (w 2)⁻¹ * w 1; exact div_eq_inv_mul _ _
      · change (1 : K) = (w 2)⁻¹ * w 2; exact (inv_mul_cancel₀ hw2).symm
    have hAw : AK.mulVec ![(act p u).1, (act p u).2, 1] = (w 2)⁻¹ • ![u.1, u.2, 1] := by
      rw [hvec, Matrix.mulVec_smul, show AK.mulVec w = ![u.1, u.2, 1] by
        simp [w, Matrix.mulVec_mulVec, hAKBK]]
    have hv0 : ev l' (act p u) = 0 := by
      rw [hev_l'_eq, eval_actMat, hAw, eval_isHomogeneous_smul hFh_hom, eval_homog3_one,
        ← ev_eq_eval_extK, hu0, mul_zero, mul_zero]
    have hvq1 : ev q.1 (act p u) ≠ 0 := by
      rw [ne_eq, hq1_iff, hAw]
      simp [hw2]
    refine ⟨⟨hv0, hvq1⟩, ?_⟩
    rw [hact_q, hAw]
    ext <;> simp [mul_div_cancel_left₀ _ (inv_ne_zero hw2)]
  have hrl : ∀ v ∈ U l' q, act q v ∈ U l p ∧ act p (act q v) = v := by
    intro v ⟨hv0, hvq1⟩
    let w := AK.mulVec ![v.1, v.2, 1]
    have hw2 : w 2 ≠ 0 := fun h => hvq1 ((hq1_iff v).mpr h)
    have hvec : ![(act q v).1, (act q v).2, 1] = (w 2)⁻¹ • w := by
      rw [hact_q v]
      ext i
      fin_cases i
      · change w 0 / w 2 = (w 2)⁻¹ * w 0; exact div_eq_inv_mul _ _
      · change w 1 / w 2 = (w 2)⁻¹ * w 1; exact div_eq_inv_mul _ _
      · change (1 : K) = (w 2)⁻¹ * w 2; exact (inv_mul_cancel₀ hw2).symm
    have hBw : BK.mulVec ![(act q v).1, (act q v).2, 1] = (w 2)⁻¹ • ![v.1, v.2, 1] := by
      rw [hvec, Matrix.mulVec_smul, show BK.mulVec w = ![v.1, v.2, 1] by
        simp [w, Matrix.mulVec_mulVec, hBKAK]]
    have hu0 : ev l (act q v) = 0 := by
      rw [ev_eq_eval_extK, ← eval_homog3_one]
      change MvPolynomial.eval ![(act q v).1, (act q v).2, 1] Fh = 0
      rw [hvec, eval_isHomogeneous_smul hFh_hom, ← eval_actMat]
      have hG0 : MvPolynomial.eval ![v.1, v.2, 1] Gh = 0 := by
        rw [hev_l'_eq] at hv0
        exact (mul_eq_zero.mp hv0).resolve_left ((map_ne_zero _).mpr hc_ne)
      rw [hG0, mul_zero]
    have hup1 : ev p.1 (act q v) ≠ 0 := by
      rw [ne_eq, hp1_iff, hBw]
      simp [hw2]
    refine ⟨⟨hu0, hup1⟩, ?_⟩
    rw [hact_p, hBw]
    ext <;> simp [mul_div_cancel_left₀ _ (inv_ne_zero hw2)]
  have hU_nonempty : (U l p).Nonempty := by
    have hnd : ¬ extK l ∣ extK p.1 := by
      intro hdvd
      have hp1_deg : (extK p.1).totalDegree ≤ 1 := by
        rw [totalDegree_extK]
        exact hp1_deg_le
      have hp1_ne : extK p.1 ≠ 0 := by
        intro h0
        have hev0 : ∀ x y : K, (BK.mulVec ![x, y, 1]) 2 = 0 := by
          intro x y
          have h := hpK 2 x y
          simp only [↓reduceIte] at h
          have hz : ev p.1 (x, y) = 0 := by rw [ev_eq_eval_extK, h0, map_zero]
          rw [hz] at h
          exact (mul_eq_zero.mp h.symm).resolve_left hNB_K
        have hb2 : BK 2 2 = 0 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hev0 0 0
        have hb0 : BK 2 0 = 0 := by
          have := hev0 1 0
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hb2] at this
          exact this
        have hb1 : BK 2 1 = 0 := by
          have := hev0 0 1
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hb2] at this
          exact this
        have h1 : (BK * AK) 2 2 = 1 := by rw [hBKAK]; simp
        rw [Matrix.mul_apply, Fin.sum_univ_three, hb0, hb1, hb2] at h1
        simp at h1
      rcases hdvd with ⟨r, hr⟩
      have hr_ne : r ≠ 0 := fun h0 => hp1_ne (by rw [hr, h0, mul_zero])
      have hl_ne : extK l ≠ 0 := hl.1.ne_zero
      have h3 : 3 ≤ (extK p.1).totalDegree := by
        rw [hr, MvPolynomial.totalDegree_mul_of_isDomain hl_ne hr_ne, totalDegree_extK, hdeg]
        omega
      omega
    obtain ⟨a, b, ha, hb⟩ := exists_K_point_avoiding hl.1 hnd
    exact ⟨(a, b), by rwa [ev_eq_eval_extK], by rwa [ev_eq_eval_extK]⟩
  have hU'_nonempty : (U l' q).Nonempty := by
    rcases hU_nonempty with ⟨u, hu⟩
    exact ⟨act p u, (hlr u hu).1⟩
  have hiso : iso l l' p q := ⟨hU_nonempty, hU'_nonempty, hlr, hrl⟩
  have hl'_one : one l' := iso_preserves_one hl hl'_absq hiso
  refine ⟨l', c_pos, p, q, hc_pos, hrat_l', hl'_one, hl'_deg, hiso, ?_⟩
  -- Exact bijection between (X l p ⊕ Dset l) and (X l' q ⊕ Dset l').
  have hhom_l' : homog3 (rat l') = MvPolynomial.C c_pos * actMat A (homog3 (rat l)) := by
    apply MvPolynomial.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
    have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K :=
      Subsingleton.elim _ _
    have hmap_l : MvPolynomial.map (algebraMap ℚ K) (rat l) = extK l := by
      unfold extK rat; rw [MvPolynomial.map_map, hcomp]
    have hmap_l' : MvPolynomial.map (algebraMap ℚ K) (rat l') = extK l' := by
      unfold extK rat; rw [MvPolynomial.map_map, hcomp]
    rw [map_homog3 _ (algebraMap ℚ K).injective, hmap_l', map_mul, MvPolynomial.map_C,
      map_actMat, map_homog3 _ (algebraMap ℚ K).injective, hmap_l]
    apply eq_of_isHomogeneous_aeval_one
    · exact homog3_isHomogeneous (extK l') (by rw [totalDegree_extK, hl'_deg])
    · simpa using (MvPolynomial.isHomogeneous_C _ (algebraMap ℚ K c_pos)).mul hGh_hom
    · rw [aeval_homog3_one, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      exact hext_l'
  have hhom_l'_inv : actMat B (homog3 (rat l')) = MvPolynomial.C c_pos * homog3 (rat l) := by
    rw [hhom_l', map_mul, actMat_comp, hAB, actMat_one]
    simp [actMat]
  let toProj : (ℚ × ℚ) ⊕ Option ℚ → (Fin 3 → ℚ) := fun P =>
    match P with
    | Sum.inl u => ![u.1, u.2, 1]
    | Sum.inr (some s) => ![1, s, 0]
    | Sum.inr none => ![0, 1, 0]
  let fromProj : (Fin 3 → ℚ) → (ℚ × ℚ) ⊕ Option ℚ := fun v =>
    if v 2 ≠ 0 then Sum.inl (v 0 / v 2, v 1 / v 2)
    else if v 0 ≠ 0 then Sum.inr (some (v 1 / v 0))
    else Sum.inr none
  have htoProj_ne : ∀ P, toProj P ≠ 0 := by
    intro P h0
    cases P with
    | inl u => have := congrFun h0 2; simp [toProj] at this
    | inr o =>
      cases o with
      | none => have := congrFun h0 1; simp [toProj] at this
      | some s => have := congrFun h0 0; simp [toProj] at this
  have hfromProj_scale : ∀ v : Fin 3 → ℚ, v ≠ 0 →
      ∃ lam : ℚ, lam ≠ 0 ∧ toProj (fromProj v) = lam • v := by
    intro v hv
    by_cases h2 : v 2 ≠ 0
    · refine ⟨(v 2)⁻¹, inv_ne_zero h2, ?_⟩
      simp only [fromProj, h2, ne_eq, not_false_eq_true, ↓reduceIte, toProj]
      ext i; fin_cases i <;> simp [div_eq_inv_mul, inv_mul_cancel₀ h2]
    · push Not at h2
      by_cases h0 : v 0 ≠ 0
      · refine ⟨(v 0)⁻¹, inv_ne_zero h0, ?_⟩
        simp only [fromProj, h2, ne_eq, not_true_eq_false, ↓reduceIte, h0, not_false_eq_true, toProj]
        ext i; fin_cases i <;> simp [div_eq_inv_mul, inv_mul_cancel₀ h0, h2]
      · push Not at h0
        have h1 : v 1 ≠ 0 := by
          intro h1
          apply hv; ext i; fin_cases i <;> simp [h0, h1, h2]
        refine ⟨(v 1)⁻¹, inv_ne_zero h1, ?_⟩
        simp only [fromProj, h2, h0, ne_eq, not_true_eq_false, ↓reduceIte, toProj]
        ext i; fin_cases i <;> simp [h0, h2, inv_mul_cancel₀ h1]
  have hfromProj_smul : ∀ (lam : ℚ) (v : Fin 3 → ℚ), lam ≠ 0 →
      fromProj (lam • v) = fromProj v := by
    intro lam v hlam
    unfold fromProj
    simp only [Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, hlam, false_or]
    by_cases h2 : v 2 = 0
    · simp only [h2, not_true_eq_false, ↓reduceIte]
      by_cases h0 : v 0 = 0
      · simp [h0]
      · simp [h0, mul_div_mul_left _ _ hlam]
    · simp [h2, mul_div_mul_left _ _ hlam]
  have hfrom_to : ∀ P, fromProj (toProj P) = P := by
    intro P
    cases P with
    | inl u => simp [toProj, fromProj]
    | inr o =>
      cases o with
      | none => simp [toProj, fromProj]
      | some s => simp [toProj, fromProj]
  have heval_toProj : ∀ (r : L) (hr : (poly r).totalDegree = 3) (P : (ℚ × ℚ) ⊕ Option ℚ),
      MvPolynomial.eval (toProj P) (homog3 (rat r)) = 0 ↔
        match P with
        | Sum.inl u => u ∈ Z r
        | Sum.inr t => t ∈ Dset r := by
    intro r hr P
    cases P with
    | inl u =>
      simp only [toProj, eval_homog3_one]
      have hev : MvPolynomial.eval ![u.1, u.2] (rat r) = evQ r u := by
        rw [evQ, ← rat_eval]
        rfl
      rw [hev]
      rfl
    | inr o =>
      cases o with
      | none => exact ((Dset_iff_homog3 hr).2).symm
      | some s => exact ((Dset_iff_homog3 hr).1 s).symm
  have hp1Q_iff : ∀ u : ℚ × ℚ, evQ p.1 u = 0 ↔ (B.mulVec ![u.1, u.2, 1]) 2 = 0 := by
    intro u
    have h := hpQ 2 u.1 u.2
    simp only [↓reduceIte] at h
    rw [h, mul_eq_zero, or_iff_right (Nat.cast_ne_zero.mpr hNB_pos.ne')]
  have hq1Q_iff : ∀ v : ℚ × ℚ, evQ q.1 v = 0 ↔ (A.mulVec ![v.1, v.2, 1]) 2 = 0 := by
    intro v
    have h := hqQ 2 v.1 v.2
    simp only [↓reduceIte] at h
    rw [h, mul_eq_zero, or_iff_right (Nat.cast_ne_zero.mpr hNA_pos.ne')]
  let SL : Set ((ℚ × ℚ) ⊕ Option ℚ) :=
    {P | match P with | Sum.inl u => u ∈ X l p | Sum.inr t => t ∈ Dset l}
  let SR : Set ((ℚ × ℚ) ⊕ Option ℚ) :=
    {Q | match Q with | Sum.inl v => v ∈ X l' q | Sum.inr t => t ∈ Dset l'}
  let fwd : (ℚ × ℚ) ⊕ Option ℚ → (ℚ × ℚ) ⊕ Option ℚ := fun P => fromProj (B.mulVec (toProj P))
  let bwd : (ℚ × ℚ) ⊕ Option ℚ → (ℚ × ℚ) ⊕ Option ℚ := fun Q => fromProj (A.mulVec (toProj Q))
  have hhomQ_l : (homog3 (rat l)).IsHomogeneous 3 :=
    homog3_isHomogeneous (rat l) (by rw [rat_totalDegree, hdeg])
  have hhomQ_l' : (homog3 (rat l')).IsHomogeneous 3 :=
    homog3_isHomogeneous (rat l') (by rw [rat_totalDegree, hl'_deg])
  have hSL_iff : ∀ P, P ∈ SL ↔ MvPolynomial.eval (toProj P) (homog3 (rat l)) = 0 ∧
      ((toProj P) 2 = 0 ∨ (B.mulVec (toProj P)) 2 = 0) := by
    intro P
    cases P with
    | inl u =>
      simp only [SL, Set.mem_ofPred_eq, X, Set.mem_inter_iff, heval_toProj l hdeg (Sum.inl u),
        toProj, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_ne_zero, false_or]
      exact and_congr_right fun _ => hp1Q_iff u
    | inr o =>
      cases o with
      | none =>
        simp only [SL, Set.mem_ofPred_eq, heval_toProj l hdeg (Sum.inr none), toProj,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_or, and_true]
      | some s =>
        simp only [SL, Set.mem_ofPred_eq, heval_toProj l hdeg (Sum.inr (some s)), toProj,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_or, and_true]
  have hSR_iff : ∀ Q, Q ∈ SR ↔ MvPolynomial.eval (toProj Q) (homog3 (rat l')) = 0 ∧
      ((toProj Q) 2 = 0 ∨ (A.mulVec (toProj Q)) 2 = 0) := by
    intro Q
    cases Q with
    | inl v =>
      simp only [SR, Set.mem_ofPred_eq, X, Set.mem_inter_iff, heval_toProj l' hl'_deg (Sum.inl v),
        toProj, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_ne_zero, false_or]
      exact and_congr_right fun _ => hq1Q_iff v
    | inr o =>
      cases o with
      | none =>
        simp only [SR, Set.mem_ofPred_eq, heval_toProj l' hl'_deg (Sum.inr none), toProj,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_or, and_true]
      | some s =>
        simp only [SR, Set.mem_ofPred_eq, heval_toProj l' hl'_deg (Sum.inr (some s)), toProj,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_or, and_true]
  have hbij : Set.BijOn fwd SL SR := by
    have hinv_lr : ∀ P, bwd (fwd P) = P := by
      intro P
      have hne : B.mulVec (toProj P) ≠ 0 := by
        intro h0
        have := congrArg (A.mulVec) h0
        rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact htoProj_ne P this
      obtain ⟨lam, hlam, hsc⟩ := hfromProj_scale (B.mulVec (toProj P)) hne
      simp only [bwd, fwd, hsc, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec,
        hfromProj_smul lam _ hlam, hfrom_to]
    have hinv_rl : ∀ Q, fwd (bwd Q) = Q := by
      intro Q
      have hne : A.mulVec (toProj Q) ≠ 0 := by
        intro h0
        have := congrArg (B.mulVec) h0
        rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact htoProj_ne Q this
      obtain ⟨lam, hlam, hsc⟩ := hfromProj_scale (A.mulVec (toProj Q)) hne
      simp only [fwd, bwd, hsc, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec,
        hfromProj_smul lam _ hlam, hfrom_to]
    refine ⟨?_, fun P1 _ P2 _ heq => by rw [← hinv_lr P1, ← hinv_lr P2, heq], ?_⟩
    · intro P hP
      obtain ⟨hP0, hP2⟩ := (hSL_iff P).mp hP
      have hne : B.mulVec (toProj P) ≠ 0 := by
        intro h0
        have := congrArg (A.mulVec) h0
        rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact htoProj_ne P this
      obtain ⟨lam, hlam, hsc⟩ := hfromProj_scale (B.mulVec (toProj P)) hne
      rw [hSR_iff]
      refine ⟨?_, ?_⟩
      · change MvPolynomial.eval (toProj (fromProj (B.mulVec (toProj P)))) (homog3 (rat l')) = 0
        rw [hsc, eval_isHomogeneous_smul hhomQ_l', hhom_l', map_mul, MvPolynomial.eval_C,
          eval_actMat, Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec, hP0, mul_zero, mul_zero]
      · change (toProj (fromProj (B.mulVec (toProj P)))) 2 = 0 ∨
            (A.mulVec (toProj (fromProj (B.mulVec (toProj P))))) 2 = 0
        rw [hsc, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
        simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero, hlam, false_or]
        exact hP2.symm
    · intro Q hQ
      refine ⟨bwd Q, ?_, hinv_rl Q⟩
      obtain ⟨hQ0, hQ2⟩ := (hSR_iff Q).mp hQ
      have hne : A.mulVec (toProj Q) ≠ 0 := by
        intro h0
        have := congrArg (B.mulVec) h0
        rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact htoProj_ne Q this
      obtain ⟨lam, hlam, hsc⟩ := hfromProj_scale (A.mulVec (toProj Q)) hne
      rw [hSL_iff]
      refine ⟨?_, ?_⟩
      · change MvPolynomial.eval (toProj (fromProj (A.mulVec (toProj Q)))) (homog3 (rat l)) = 0
        rw [hsc, eval_isHomogeneous_smul hhomQ_l]
        have hmul0 : c_pos * MvPolynomial.eval (A.mulVec (toProj Q)) (homog3 (rat l)) = 0 := by
          have := congrArg (MvPolynomial.eval (A.mulVec (toProj Q))) hhom_l'_inv
          rw [eval_actMat, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec] at this
          simp only [map_mul, MvPolynomial.eval_C] at this
          rw [← this, hQ0]
        rw [(mul_eq_zero.mp hmul0).resolve_left hc_ne, mul_zero]
      · change (toProj (fromProj (A.mulVec (toProj Q)))) 2 = 0 ∨
            (B.mulVec (toProj (fromProj (A.mulVec (toProj Q))))) 2 = 0
        rw [hsc, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
        simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero, hlam, false_or]
        exact hQ2.symm
  have hfin_Xl : (X l p).Finite := exc_fin hl.1 hiso.1
  have hfin_Dl : (Dset l).Finite := Dset_finite hdeg
  have hfin_Xl' : (X l' q).Finite := exc_fin hl'_absq hiso.2.1
  have hfin_Dl' : (Dset l').Finite := Dset_finite hl'_deg
  have hSL_eq : SL = Sum.inl '' X l p ∪ Sum.inr '' Dset l := by
    ext P; cases P <;> simp [SL]
  have hSR_eq : SR = Sum.inl '' X l' q ∪ Sum.inr '' Dset l' := by
    ext Q; cases Q <;> simp [SR]
  have hSL_fin : SL.Finite := by
    rw [hSL_eq]; exact (hfin_Xl.image Sum.inl).union (hfin_Dl.image Sum.inr)
  have hSR_fin : SR.Finite := by
    rw [hSR_eq]; exact (hfin_Xl'.image Sum.inl).union (hfin_Dl'.image Sum.inr)
  have hSL_card : SL.ncard = (X l p).ncard + (Dset l).ncard := by
    rw [hSL_eq, Set.ncard_union_eq (Set.disjoint_left.mpr fun _ h1 h2 => by
          rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h)
        (hfin_Xl.image Sum.inl) (hfin_Dl.image Sum.inr),
      ncard_eq_of_bijOn (f := @Sum.inl (ℚ × ℚ) (Option ℚ)) hfin_Xl (hfin_Xl.image Sum.inl)
        ⟨fun _ h => ⟨_, h, rfl⟩, fun _ _ _ _ h => Sum.inl.inj h, fun _ h => h⟩,
      ncard_eq_of_bijOn (f := @Sum.inr (ℚ × ℚ) (Option ℚ)) hfin_Dl (hfin_Dl.image Sum.inr)
        ⟨fun _ h => ⟨_, h, rfl⟩, fun _ _ _ _ h => Sum.inr.inj h, fun _ h => h⟩]
  have hSR_card : SR.ncard = (X l' q).ncard + (Dset l').ncard := by
    rw [hSR_eq, Set.ncard_union_eq (Set.disjoint_left.mpr fun _ h1 h2 => by
          rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h)
        (hfin_Xl'.image Sum.inl) (hfin_Dl'.image Sum.inr),
      ncard_eq_of_bijOn (f := @Sum.inl (ℚ × ℚ) (Option ℚ)) hfin_Xl' (hfin_Xl'.image Sum.inl)
        ⟨fun _ h => ⟨_, h, rfl⟩, fun _ _ _ _ h => Sum.inl.inj h, fun _ h => h⟩,
      ncard_eq_of_bijOn (f := @Sum.inr (ℚ × ℚ) (Option ℚ)) hfin_Dl' (hfin_Dl'.image Sum.inr)
        ⟨fun _ h => ⟨_, h, rfl⟩, fun _ _ _ _ h => Sum.inr.inj h, fun _ h => h⟩]
  rw [← hSL_card, ← hSR_card]
  exact ncard_eq_of_bijOn hSL_fin hSR_fin hbij

-- Section 2: Expand any degree <= 3 polynomial in Q[X, Y] and move a rational point to (0, 0) with tangent Y = 0.

lemma deg_le_three_expand (f : QP) (hf : f.totalDegree ≤ 3) :
    f = MvPolynomial.C (f.coeff 0) +
      MvPolynomial.C (f.coeff (Finsupp.single 0 1)) * MvPolynomial.X 0 +
      MvPolynomial.C (f.coeff (Finsupp.single 1 1)) * MvPolynomial.X 1 +
      MvPolynomial.C (f.coeff (Finsupp.single 0 2)) * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C (f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C (f.coeff (Finsupp.single 1 2)) * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C (f.coeff (Finsupp.single 0 3)) * MvPolynomial.X 0 ^ 3 +
      MvPolynomial.C (f.coeff (Finsupp.single 0 2 + Finsupp.single 1 1)) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
      MvPolynomial.C (f.coeff (Finsupp.single 0 1 + Finsupp.single 1 2)) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C (f.coeff (Finsupp.single 1 3)) * MvPolynomial.X 1 ^ 3 := by
  let S : Finset (Fin 2 →₀ ℕ) :=
    {0, Finsupp.single 0 1, Finsupp.single 1 1,
     Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 1 2,
     Finsupp.single 0 3, Finsupp.single 0 2 + Finsupp.single 1 1,
     Finsupp.single 0 1 + Finsupp.single 1 2, Finsupp.single 1 3}
  have hsub : f.support ⊆ S := by
    intro m hm
    have hle : m 0 + m 1 ≤ 3 := by
      have := MvPolynomial.le_totalDegree hm
      rw [fin2_finsupp_sum] at this
      omega
    have hm0 : m 0 ≤ 3 := by omega
    have hm1 : m 1 ≤ 3 := by omega
    have hmeq : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := fin2_finsupp_eq m
    interval_cases h0 : m 0 <;> interval_cases h1 : m 1 <;>
      try omega
    all_goals
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      rw [hmeq]
      simp
  have hsum : f = ∑ m ∈ S, MvPolynomial.monomial m (f.coeff m) := by
    conv_lhs => rw [f.as_sum]
    apply Finset.sum_subset hsub
    intro m _ hnm
    have hc0 : f.coeff m = 0 := by
      by_contra hne; exact hnm (MvPolynomial.mem_support_iff.mpr hne)
    simp [hc0]
  conv_lhs => rw [hsum]
  have hmon : ∀ (a b : ℕ) (r : ℚ),
      MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) r =
        MvPolynomial.C r * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b := by
    intro a b r
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one]
  have hnodup : ∀ (a b : Fin 2 →₀ ℕ), a 0 ≠ b 0 ∨ a 1 ≠ b 1 → a ≠ b := by
    intro a b h heq
    rcases h with h | h
    · exact h (congrArg (fun x : Fin 2 →₀ ℕ => x 0) heq)
    · exact h (congrArg (fun x : Fin 2 →₀ ℕ => x 1) heq)
  have hS_eval : ∀ (g : (Fin 2 →₀ ℕ) → QP),
      ∑ m ∈ S, g m =
        g 0 + g (Finsupp.single 0 1) + g (Finsupp.single 1 1) +
        g (Finsupp.single 0 2) + g (Finsupp.single 0 1 + Finsupp.single 1 1) +
        g (Finsupp.single 1 2) + g (Finsupp.single 0 3) +
        g (Finsupp.single 0 2 + Finsupp.single 1 1) +
        g (Finsupp.single 0 1 + Finsupp.single 1 2) + g (Finsupp.single 1 3) := by
    intro g
    have hdisj : ∀ (x : Fin 2 →₀ ℕ) (t : Finset (Fin 2 →₀ ℕ)),
        (∀ y ∈ t, x 0 ≠ y 0 ∨ x 1 ≠ y 1) → x ∉ t := by
      intro x t h hx; exact (hnodup x x (h x hx)) rfl
    simp only [S]
    repeat rw [Finset.sum_insert (by
      apply hdisj; intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)]
    rw [Finset.sum_singleton]
    ring
  rw [hS_eval]
  have h00 : MvPolynomial.monomial (0 : Fin 2 →₀ ℕ) (f.coeff 0) = MvPolynomial.C (f.coeff 0) := by
    rw [MvPolynomial.C_apply]
  have h10 : MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) (f.coeff (Finsupp.single 0 1)) =
      MvPolynomial.C (f.coeff (Finsupp.single 0 1)) * MvPolynomial.X 0 := by
    simpa using hmon 1 0 (f.coeff (Finsupp.single 0 1))
  have h01 : MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) (f.coeff (Finsupp.single 1 1)) =
      MvPolynomial.C (f.coeff (Finsupp.single 1 1)) * MvPolynomial.X 1 := by
    simpa using hmon 0 1 (f.coeff (Finsupp.single 1 1))
  have h20 : MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 2) (f.coeff (Finsupp.single 0 2)) =
      MvPolynomial.C (f.coeff (Finsupp.single 0 2)) * MvPolynomial.X 0 ^ 2 := by
    simpa using hmon 2 0 (f.coeff (Finsupp.single 0 2))
  have h11 : MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1)
      (f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) =
      MvPolynomial.C (f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) * MvPolynomial.X 0 * MvPolynomial.X 1 := by
    simpa using hmon 1 1 (f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1))
  have h02 : MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 2) (f.coeff (Finsupp.single 1 2)) =
      MvPolynomial.C (f.coeff (Finsupp.single 1 2)) * MvPolynomial.X 1 ^ 2 := by
    simpa using hmon 0 2 (f.coeff (Finsupp.single 1 2))
  have h30 : MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 3) (f.coeff (Finsupp.single 0 3)) =
      MvPolynomial.C (f.coeff (Finsupp.single 0 3)) * MvPolynomial.X 0 ^ 3 := by
    simpa using hmon 3 0 (f.coeff (Finsupp.single 0 3))
  have h21 : MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1)
      (f.coeff (Finsupp.single 0 2 + Finsupp.single 1 1)) =
      MvPolynomial.C (f.coeff (Finsupp.single 0 2 + Finsupp.single 1 1)) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 := by
    simpa using hmon 2 1 (f.coeff (Finsupp.single 0 2 + Finsupp.single 1 1))
  have h12 : MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 2)
      (f.coeff (Finsupp.single 0 1 + Finsupp.single 1 2)) =
      MvPolynomial.C (f.coeff (Finsupp.single 0 1 + Finsupp.single 1 2)) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 := by
    simpa using hmon 1 2 (f.coeff (Finsupp.single 0 1 + Finsupp.single 1 2))
  have h03 : MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 3) (f.coeff (Finsupp.single 1 3)) =
      MvPolynomial.C (f.coeff (Finsupp.single 1 3)) * MvPolynomial.X 1 ^ 3 := by
    simpa using hmon 0 3 (f.coeff (Finsupp.single 1 3))
  rw [h00, h10, h01, h20, h11, h02, h30, h21, h12, h03]

lemma pgl3_move_point_tangent {l : L} (hl : one l) (hdeg : (poly l).totalDegree = 3)
    (hpt : (Z l).Nonempty ∨ (Dset l).Nonempty) :
    ∃ (l1 : L) (p1 q1 : M) (c_pos q0 q1' q2 c0 c1 c2 c3 : ℚ),
      0 < c_pos ∧ one l1 ∧ (poly l1).totalDegree = 3 ∧
      iso l l1 p1 q1 ∧
      (X l p1).ncard + (Dset l).ncard = (X l1 q1).ncard + (Dset l1).ncard ∧
      rat l1 = MvPolynomial.C c_pos *
        (MvPolynomial.X 1 +
          MvPolynomial.C q0 * MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C q1' * MvPolynomial.X 0 * MvPolynomial.X 1 +
          MvPolynomial.C q2 * MvPolynomial.X 1 ^ 2 +
          MvPolynomial.C c0 * MvPolynomial.X 0 ^ 3 +
          MvPolynomial.C c1 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
          MvPolynomial.C c2 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
          MvPolynomial.C c3 * MvPolynomial.X 1 ^ 3) := by
  -- Step 1: Move a rational point in Z l or Dset l to (0, 0).
  have hstep1 : ∃ (l0 : L) (p0 q0 : M),
      one l0 ∧ (poly l0).totalDegree = 3 ∧ (0, 0) ∈ Z l0 ∧
      iso l l0 p0 q0 ∧
      (X l p0).ncard + (Dset l).ncard = (X l0 q0).ncard + (Dset l0).ncard := by
    have hrun : ∀ (A B : Matrix (Fin 3) (Fin 3) ℚ), A * B = 1 → B * A = 1 →
        MvPolynomial.eval (A.mulVec ![0, 0, 1]) (homog3 (rat l)) = 0 →
        ∃ (l0 : L) (p0 q0 : M),
          one l0 ∧ (poly l0).totalDegree = 3 ∧ (0, 0) ∈ Z l0 ∧
          iso l l0 p0 q0 ∧
          (X l p0).ncard + (Dset l).ncard = (X l0 q0).ncard + (Dset l0).ncard := by
      intro A B hAB hBA h0
      obtain ⟨l0, c0, p0, q0, hc0, hrat0, hl0_one, hl0_deg, hiso0, hcard0⟩ :=
        pgl3_transform hl hdeg A B hAB hBA
      refine ⟨l0, p0, q0, hl0_one, hl0_deg, ?_, hiso0, hcard0⟩
      change evQ l0 (0, 0) = 0
      rw [evQ, ← rat_eval, hrat0, map_mul, MvPolynomial.aeval_C]
      have hcomp : ∀ P : MvPolynomial (Fin 3) ℚ,
          MvPolynomial.aeval ![(0 : ℚ), 0]
            (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : QP)] P) =
          MvPolynomial.eval ![0, 0, 1] P := by
        intro P
        induction P using MvPolynomial.induction_on with
        | C r => simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | mul_X a i ha =>
          simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, ha]
          fin_cases i <;> simp
      rw [hcomp, eval_actMat, h0, mul_zero]
    rcases hpt with ⟨⟨x0, y0⟩, hmem⟩ | ⟨o, hmem⟩
    · let A : Matrix (Fin 3) (Fin 3) ℚ := ![![1, 0, x0], ![0, 1, y0], ![0, 0, 1]]
      let B : Matrix (Fin 3) (Fin 3) ℚ := ![![1, 0, -x0], ![0, 1, -y0], ![0, 0, 1]]
      apply hrun A B
      · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp [A, B]
      · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp [A, B]
      · have hv : A.mulVec ![0, 0, 1] = ![x0, y0, 1] := by
          ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        rw [hv, eval_homog3_one]
        have hev : MvPolynomial.eval ![x0, y0] (rat l) = evQ l (x0, y0) := by
          rw [evQ, ← rat_eval]; rfl
        rw [hev]
        exact hmem
    · cases o with
      | some s =>
        let A : Matrix (Fin 3) (Fin 3) ℚ := ![![0, 0, 1], ![0, 1, s], ![1, 0, 0]]
        let B : Matrix (Fin 3) (Fin 3) ℚ := ![![0, 0, 1], ![-s, 1, 0], ![1, 0, 0]]
        apply hrun A B
        · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp [A, B]
        · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp [A, B]
        · have hv : A.mulVec ![0, 0, 1] = ![1, s, 0] := by
            ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          rw [hv]
          exact (Dset_iff_homog3 hdeg).1 s |>.mp hmem
      | none =>
        let A : Matrix (Fin 3) (Fin 3) ℚ := ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
        apply hrun A A
        · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp [A]
        · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp [A]
        · have hv : A.mulVec ![0, 0, 1] = ![0, 1, 0] := by
            ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          rw [hv]
          exact (Dset_iff_homog3 hdeg).2.mp hmem
  obtain ⟨l0, p0, q0, hl0_one, hl0_deg, h00_mem, hiso0, hcard0⟩ := hstep1
  -- Step 2: Apply a GL_2(Q) linear change of variables so the linear part at (0, 0) is Y.
  have heval0 : ∀ P : QP, MvPolynomial.eval ![(0 : ℚ), 0] P = P.coeff 0 := by
    intro P
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    have hterm : ∀ m ∈ P.support,
        MvPolynomial.eval ![(0 : ℚ), 0] (MvPolynomial.monomial m (P.coeff m)) =
          if m = 0 then P.coeff 0 else 0 := by
      intro m _
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      by_cases hm : m = 0
      · subst hm; simp
      · have hne : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hm
          ext j; fin_cases j <;> simp [hall]
        rcases hne with h | h <;> simp [hm, zero_pow h]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' P.support 0]
    split_ifs with hmem
    · rfl
    · by_contra hne; exact hmem (MvPolynomial.mem_support_iff.mpr (Ne.symm hne))
  have hc00 : (rat l0).coeff 0 = 0 := by
    rw [← heval0]
    have : MvPolynomial.eval ![(0 : ℚ), 0] (rat l0) = evQ l0 (0, 0) := by
      rw [evQ, ← rat_eval]; rfl
    rw [this]
    exact h00_mem
  let α : ℚ := (rat l0).coeff (Finsupp.single 0 1)
  let β : ℚ := (rat l0).coeff (Finsupp.single 1 1)
  have hgrad_ne : α ≠ 0 ∨ β ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply not_bad_of_one_deg3 hl0_one hl0_deg (0, 0)
    refine ⟨h00_mem, fun i => ?_⟩
    have hpd : MvPolynomial.aeval ![(0 : ℚ), 0] (MvPolynomial.pderiv i (poly l0)) =
        (rat l0).coeff (Finsupp.single i 1) := by
      have h1 : MvPolynomial.aeval ![(0 : ℚ), 0] (MvPolynomial.pderiv i (poly l0)) =
          MvPolynomial.eval ![(0 : ℚ), 0] (MvPolynomial.pderiv i (rat l0)) := by
        rw [rat, MvPolynomial.pderiv_map, MvPolynomial.eval_map, MvPolynomial.aeval_def]
        rfl
      rw [h1, heval0, MvPolynomial.coeff_pderiv]
      simp
    rw [hpd]
    fin_cases i
    · exact hboth.1
    · exact hboth.2
  have haff_act : ∀ (a00 a01 a10 a11 : ℚ) (f : QP), f.totalDegree ≤ 3 →
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : QP)]
        (actMat ![![a00, a01, 0], ![a10, a11, 0], ![0, 0, 1]] (homog3 f)) =
      MvPolynomial.aeval
        ![MvPolynomial.C a00 * MvPolynomial.X 0 + MvPolynomial.C a01 * MvPolynomial.X 1,
          MvPolynomial.C a10 * MvPolynomial.X 0 + MvPolynomial.C a11 * MvPolynomial.X 1] f := by
    intro a00 a01 a10 a11 f _
    let A2 : Matrix (Fin 3) (Fin 3) ℚ := ![![a00, a01, 0], ![a10, a11, 0], ![0, 0, 1]]
    let φ : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] QP :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : QP)]
    let ψ : QP →ₐ[ℚ] QP :=
      MvPolynomial.aeval
        ![MvPolynomial.C a00 * MvPolynomial.X 0 + MvPolynomial.C a01 * MvPolynomial.X 1,
          MvPolynomial.C a10 * MvPolynomial.X 0 + MvPolynomial.C a11 * MvPolynomial.X 1]
    have hcomp : φ.comp (actMat A2) = ψ.comp φ := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [φ, ψ, actMat, linForm, A2, Fin.sum_univ_three]
    have := congrArg (fun g : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] QP => g (homog3 f)) hcomp
    rw [AlgHom.comp_apply, AlgHom.comp_apply] at this
    dsimp only [φ, ψ, A2] at this
    rwa [aeval_homog3_one] at this
  let u20 := (rat l0).coeff (Finsupp.single 0 2)
  let u11 := (rat l0).coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
  let u02 := (rat l0).coeff (Finsupp.single 1 2)
  let u30 := (rat l0).coeff (Finsupp.single 0 3)
  let u21 := (rat l0).coeff (Finsupp.single 0 2 + Finsupp.single 1 1)
  let u12 := (rat l0).coeff (Finsupp.single 0 1 + Finsupp.single 1 2)
  let u03 := (rat l0).coeff (Finsupp.single 1 3)
  have hexp0 : rat l0 =
      MvPolynomial.C α * MvPolynomial.X 0 + MvPolynomial.C β * MvPolynomial.X 1 +
      MvPolynomial.C u20 * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C u11 * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C u02 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C u30 * MvPolynomial.X 0 ^ 3 +
      MvPolynomial.C u21 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
      MvPolynomial.C u12 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C u03 * MvPolynomial.X 1 ^ 3 := by
    have h := deg_le_three_expand (rat l0) (by rw [rat_totalDegree, hl0_deg])
    rw [hc00, map_zero, zero_add] at h
    exact h
  have hstep2 : ∃ (l1 : L) (p2 q2 : M) (c_pos q0' q1' q2' c0' c1' c2' c3' : ℚ),
      0 < c_pos ∧ one l1 ∧ (poly l1).totalDegree = 3 ∧
      iso l0 l1 p2 q2 ∧
      (X l0 p2).ncard + (Dset l0).ncard = (X l1 q2).ncard + (Dset l1).ncard ∧
      rat l1 = MvPolynomial.C c_pos *
        (MvPolynomial.X 1 +
          MvPolynomial.C q0' * MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C q1' * MvPolynomial.X 0 * MvPolynomial.X 1 +
          MvPolynomial.C q2' * MvPolynomial.X 1 ^ 2 +
          MvPolynomial.C c0' * MvPolynomial.X 0 ^ 3 +
          MvPolynomial.C c1' * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
          MvPolynomial.C c2' * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
          MvPolynomial.C c3' * MvPolynomial.X 1 ^ 3) := by
    by_cases hβ : β ≠ 0
    · let A2 : Matrix (Fin 3) (Fin 3) ℚ := ![![1, 0, 0], ![-α / β, 1 / β, 0], ![0, 0, 1]]
      let B2 : Matrix (Fin 3) (Fin 3) ℚ := ![![1, 0, 0], ![α, β, 0], ![0, 0, 1]]
      have hAB2 : A2 * B2 = 1 := by
        ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;>
          simp [A2, B2] <;> field_simp [hβ] <;> ring
      have hBA2 : B2 * A2 = 1 := by
        ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;>
          simp [A2, B2] <;> field_simp [hβ] <;> ring
      obtain ⟨l1, c_pos, p2, q2, hc_pos, hrat1, hl1_one, hl1_deg, hiso2, hcard2⟩ :=
        pgl3_transform hl0_one hl0_deg A2 B2 hAB2 hBA2
      have hsub := haff_act 1 0 (-α / β) (1 / β) (rat l0) (by rw [rat_totalDegree, hl0_deg])
      rw [hsub, hexp0] at hrat1
      let r : ℚ := -α / β
      let s : ℚ := 1 / β
      refine ⟨l1, p2, q2, c_pos,
        u20 + u11 * r + u02 * r ^ 2,
        u11 * s + 2 * u02 * r * s,
        u02 * s ^ 2,
        u30 + u21 * r + u12 * r ^ 2 + u03 * r ^ 3,
        u21 * s + 2 * u12 * r * s + 3 * u03 * r ^ 2 * s,
        u12 * s ^ 2 + 3 * u03 * r * s ^ 2,
        u03 * s ^ 3,
        hc_pos, hl1_one, hl1_deg, hiso2, hcard2, ?_⟩
      rw [hrat1]
      congr 1
      have hβr : α + β * r = 0 := by dsimp [r]; field_simp [hβ]; ring
      have hβs : β * s = 1 := by dsimp [s]; field_simp [hβ]
      simp only [map_add, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.algebraMap_eq,
        map_one, one_mul, map_zero, zero_mul, add_zero]
      change MvPolynomial.C α * MvPolynomial.X 0 +
          MvPolynomial.C β * (MvPolynomial.C r * MvPolynomial.X 0 + MvPolynomial.C s * MvPolynomial.X 1) +
          MvPolynomial.C u20 * MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C u11 * MvPolynomial.X 0 * (MvPolynomial.C r * MvPolynomial.X 0 + MvPolynomial.C s * MvPolynomial.X 1) +
          MvPolynomial.C u02 * (MvPolynomial.C r * MvPolynomial.X 0 + MvPolynomial.C s * MvPolynomial.X 1) ^ 2 +
          MvPolynomial.C u30 * MvPolynomial.X 0 ^ 3 +
          MvPolynomial.C u21 * MvPolynomial.X 0 ^ 2 * (MvPolynomial.C r * MvPolynomial.X 0 + MvPolynomial.C s * MvPolynomial.X 1) +
          MvPolynomial.C u12 * MvPolynomial.X 0 * (MvPolynomial.C r * MvPolynomial.X 0 + MvPolynomial.C s * MvPolynomial.X 1) ^ 2 +
          MvPolynomial.C u03 * (MvPolynomial.C r * MvPolynomial.X 0 + MvPolynomial.C s * MvPolynomial.X 1) ^ 3 = _
      have hlin : MvPolynomial.C α * (MvPolynomial.X 0 : QP) +
          MvPolynomial.C β * (MvPolynomial.C r * MvPolynomial.X 0 + MvPolynomial.C s * MvPolynomial.X 1) =
          MvPolynomial.X 1 := by
        calc
          MvPolynomial.C α * (MvPolynomial.X 0 : QP) +
              MvPolynomial.C β * (MvPolynomial.C r * MvPolynomial.X 0 + MvPolynomial.C s * MvPolynomial.X 1)
              = MvPolynomial.C (α + β * r) * MvPolynomial.X 0 + MvPolynomial.C (β * s) * MvPolynomial.X 1 := by
                simp only [map_add, map_mul]; ring
          _ = MvPolynomial.X 1 := by rw [hβr, hβs]; simp
      simp only [map_add, map_mul, map_pow, map_ofNat]
      linear_combination hlin
    · push Not at hβ
      have hα : α ≠ 0 := hgrad_ne.resolve_right (not_not.mpr hβ)
      let A2 : Matrix (Fin 3) (Fin 3) ℚ := ![![0, 1 / α, 0], ![1, 0, 0], ![0, 0, 1]]
      let B2 : Matrix (Fin 3) (Fin 3) ℚ := ![![0, 1, 0], ![α, 0, 0], ![0, 0, 1]]
      have hAB2 : A2 * B2 = 1 := by
        ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;>
          simp [A2, B2] <;> field_simp [hα]
      have hBA2 : B2 * A2 = 1 := by
        ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;>
          simp [A2, B2] <;> field_simp [hα]
      obtain ⟨l1, c_pos, p2, q2, hc_pos, hrat1, hl1_one, hl1_deg, hiso2, hcard2⟩ :=
        pgl3_transform hl0_one hl0_deg A2 B2 hAB2 hBA2
      have hsub := haff_act 0 (1 / α) 1 0 (rat l0) (by rw [rat_totalDegree, hl0_deg])
      rw [hsub, hexp0] at hrat1
      let s : ℚ := 1 / α
      refine ⟨l1, p2, q2, c_pos,
        u02, u11 * s, u20 * s ^ 2,
        u03, u12 * s, u21 * s ^ 2, u30 * s ^ 3,
        hc_pos, hl1_one, hl1_deg, hiso2, hcard2, ?_⟩
      rw [hrat1]
      congr 1
      have hαs : α * s = 1 := by dsimp [s]; field_simp [hα]
      simp only [hβ, map_zero, zero_mul, add_zero, map_add, map_mul, map_pow,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        MvPolynomial.algebraMap_eq, map_one, one_mul, zero_add]
      have hlin : MvPolynomial.C α * (MvPolynomial.C s * (MvPolynomial.X 1 : QP)) = MvPolynomial.X 1 := by
        rw [← mul_assoc, ← map_mul, hαs, map_one, one_mul]
      linear_combination hlin
  obtain ⟨l1, p2, q2, c_pos, q0', q1', q2', c0', c1', c2', c3',
    hc_pos, hl1_one, hl1_deg, hiso2, hcard2, hrat1⟩ := hstep2
  obtain ⟨hiso_c, hcard_c⟩ := iso_comp hl.1 hl0_one.1 hl1_one.1 hiso0 hiso2
  refine ⟨l1, compMap p2 p0, compMap q0 q2, c_pos, q0', q1', q2', c0', c1', c2', c3',
    hc_pos, hl1_one, hl1_deg, hiso_c, ?_, hrat1⟩
  omega

end Conjectures.CenterManuscripts.MpePGL3V1
