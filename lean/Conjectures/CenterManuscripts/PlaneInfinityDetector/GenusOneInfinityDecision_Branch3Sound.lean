import Mathlib
import Conjectures.CenterManuscripts.PlaneInfinityDetector.CosetEnumeration
import Conjectures.CenterManuscripts.PlaneInfinityDetector.GenusOneInfinityDecision_AddLaw
import Conjectures.CenterManuscripts.PlaneInfinityDetector.GenusOneInfinityDecision_Branches12
import Conjectures.CenterManuscripts.PlaneInfinityDetector.GenusOneInfinityDecision_Branch3Base
import Conjectures.CenterManuscripts.FieldTorsorWitness
import Conjectures.CenterManuscripts.FieldMordellWeil
import Conjectures.CenterManuscripts.MordellWeilIndex

namespace Conjectures.CenterManuscripts.PlaneInfinityDetector.GenusOneInfinityDecision

open Polynomial MvPolynomial WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.CenterManuscripts.PlaneInfinityDetector.CosetEnumeration
open HilbertExactEvaluation HilbertRationalCodec

private def extVec {F : Type*} [Zero F] (N : ℕ) (z : Fin N → F) : ℕ → F :=
  fun i => if h : i < N then z ⟨i, h⟩ else 0

private lemma extVec_lt {F : Type*} [Zero F] {N : ℕ} (z : Fin N → F) (i : Fin N) :
    extVec N z i.1 = z i := by
  simp [extVec, i.2]

private lemma aeval_extVec_K_of_Q {N : ℕ} (z : Fin N → ℚ) {g : Poly} (hg : ∃ g0, g = restrictN N g0) :
    MvPolynomial.aeval (extVec N (fun i => algebraMap ℚ K (z i))) (SystemOps.P g) =
      algebraMap ℚ K (MvPolynomial.aeval (extVec N z) (SystemOps.P g)) := by
  rcases hg with ⟨g0, rfl⟩
  rw [aeval_restrictN_fin, aeval_restrictN_fin]
  have h1 : (fun i : Fin N => extVec N (fun j => algebraMap ℚ K (z j)) i.1) =
      fun i : Fin N => algebraMap ℚ K (z i) :=
    funext fun i => extVec_lt (fun j => algebraMap ℚ K (z j)) i
  have h2 : (fun i : Fin N => extVec N z i.1) = z := funext fun i => extVec_lt z i
  rw [h1, h2]
  exact aeval_map_fin_K z (toFinN N g0)

private lemma sound_eq_dep {N : ℕ} {eqs : List Poly}
    (hEqFin : ∀ g ∈ eqs, ∃ g0, g = restrictN N g0)
    {g : Poly} (hg : g ∈ eqs) {x y : ℕ → K} (hxy : ∀ i < N, x i = y i) :
    MvPolynomial.aeval x (SystemOps.P g) = MvPolynomial.aeval y (SystemOps.P g) := by
  obtain ⟨g0, rfl⟩ := hEqFin g hg
  rw [aeval_restrictN_fin, aeval_restrictN_fin]
  exact congrArg (fun v => MvPolynomial.aeval v (toFinN N g0)) (funext fun i => hxy i.1 i.2)

private lemma sound_scale_K {fSys : List Poly → Bool}
    (hfSys : ∀ s, fSys s = true ↔ ∃ x : ℕ → K, ∀ p ∈ s, MvPolynomial.aeval x (SystemOps.P p) = 0)
    {N : ℕ} {eqs : List Poly}
    (hEqFin : ∀ g ∈ eqs, ∃ g0, g = restrictN N g0)
    (hscale : ∀ g ∈ eqs, fSys (sysScaleEq N eqs g) = false)
    {t : K} {z : Fin N → K} (ht : t ≠ 0) (hz : ∃ i, z i ≠ 0)
    (hze : ∀ g ∈ eqs, MvPolynomial.aeval (extVec N z) (SystemOps.P g) = 0)
    {g : Poly} (hg : g ∈ eqs) :
    MvPolynomial.aeval (extVec N (t • z)) (SystemOps.P g) = 0 := by
  by_contra hne
  have hf_false : fSys (sysScaleEq N eqs g) = false := hscale g hg
  let x0 : ℕ → K := fun i =>
    if h : i < N then z ⟨i, h⟩
    else if i = N then t
    else if i = N + 1 then t⁻¹
    else 0
  have hx0_lt : ∀ i < N, x0 i = extVec N z i := fun i hi => by simp [x0, extVec, hi]
  obtain ⟨x1, hx1_lt, _, hx1_nz⟩ := varList_nonzero_ext (N + 2) 0 N (by omega) x0
    (by obtain ⟨i, hi⟩ := hz; exact ⟨i, by simpa [x0, i.2] using hi⟩)
  have hsc_val : MvPolynomial.aeval x1 (SystemOps.P (scaleVars N N g)) =
      MvPolynomial.aeval (extVec N (t • z)) (SystemOps.P g) := by
    obtain ⟨g0, rfl⟩ := hEqFin g hg
    rw [aeval_scaleVars, aeval_restrictN_fin, aeval_restrictN_fin]
    refine congrArg (fun v => MvPolynomial.aeval v (toFinN N g0)) (funext fun i => ?_)
    simp only [extVec_lt, i.2, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    have hx1N : x1 N = t := (hx1_lt N (by omega)).trans (by simp [x0])
    have hx1i : x1 i.1 = z i := (hx1_lt i.1 (by omega)).trans (by simp [x0, i.2])
    rw [hx1N, hx1i]
  let x2 : ℕ → K := fun i =>
    if i = 2 * N + 2 then (MvPolynomial.aeval (extVec N (t • z)) (SystemOps.P g))⁻¹ else x1 i
  have hx2_lt : ∀ i < 2 * N + 2, x2 i = x1 i := fun i hi => by
    dsimp only [x2]
    rw [ite_eq_right (by omega)]
  have hsol : fSys (sysScaleEq N eqs g) = true := by
    refine (hfSys _).mpr ⟨x2, fun e he => ?_⟩
    rcases List.mem_append.mp he with he1 | he2
    · rw [sound_eq_dep hEqFin he1 fun i hi => (hx2_lt i (by omega)).trans
        ((hx1_lt i (by omega)).trans (hx0_lt i hi))]
      exact hze e he1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he2
      rcases he2 with rfl | rfl | rfl
      · simp only [P_subP, P_mulP, P_varP, SystemOps.oneP, map_sub, map_mul, map_one,
          MvPolynomial.aeval_X, sub_eq_zero]
        have hN0 : x2 N = t := (hx2_lt N (by omega)).trans ((hx1_lt N (by omega)).trans (by simp [x0]))
        have hN1 : x2 (N + 1) = t⁻¹ := (hx2_lt (N + 1) (by omega)).trans
          ((hx1_lt (N + 1) (by omega)).trans (by simp [x0]))
        rw [hN0, hN1, mul_inv_cancel₀ ht]
      · rw [← hx1_nz, aeval_nonzeroEq, aeval_nonzeroEq]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hiN : i.1 < N := by simpa [varList] using i.2
        rw [hx2_lt (N + 2 + i.1) (by omega)]
        congr 1
        simp only [varList, List.getElem_map, List.getElem_range, P_varP, MvPolynomial.aeval_X]
        exact hx2_lt (0 + i.1) (by omega)
      · simp only [P_subP, P_mulP, P_varP, SystemOps.oneP, map_sub, map_mul, map_one,
          MvPolynomial.aeval_X, sub_eq_zero]
        have hsc2 : MvPolynomial.aeval x2 (SystemOps.P (scaleVars N N g)) =
            MvPolynomial.aeval (extVec N (t • z)) (SystemOps.P g) := by
          rw [← hsc_val, aeval_scaleVars, aeval_scaleVars]
          refine congrArg (fun v => MvPolynomial.aeval v (SystemOps.P g)) (funext fun i => ?_)
          split_ifs with hi
          · rw [hx2_lt N (by omega), hx2_lt i (by omega)]
          · rfl
        have hxr : x2 (2 * N + 2) = (MvPolynomial.aeval (extVec N (t • z)) (SystemOps.P g))⁻¹ := by
          simp [x2]
        rw [hxr, hsc2, inv_mul_cancel₀ hne]
  rw [hsol] at hf_false
  cases hf_false

private lemma sound_phi_cov_K {fSys : List Poly → Bool}
    (hfSys : ∀ s, fSys s = true ↔ ∃ x : ℕ → K, ∀ p ∈ s, MvPolynomial.aeval x (SystemOps.P p) = 0)
    {N : ℕ} {eqs : List Poly} {phiPatches : List TriplePoly}
    (hEqFin : ∀ g ∈ eqs, ∃ g0, g = restrictN N g0)
    (hPhiFin : ∀ p ∈ phiPatches, ∃ p0 : TriplePoly,
      p = (restrictN N p0.1, restrictN N p0.2.1, restrictN N p0.2.2))
    (hphiCov : fSys (sysPhiCover N eqs phiPatches) = false)
    {z : Fin N → K} (hz : ∃ i, z i ≠ 0)
    (hze : ∀ g ∈ eqs, MvPolynomial.aeval (extVec N z) (SystemOps.P g) = 0) :
    ∃ p ∈ phiPatches,
      evalTriple (extVec N z) p 0 ≠ 0 ∨ evalTriple (extVec N z) p 1 ≠ 0 ∨ evalTriple (extVec N z) p 2 ≠ 0 := by
  by_contra hnone
  push Not at hnone
  obtain ⟨x1, hx1_lt, _, hx1_nz⟩ := varList_nonzero_ext N 0 N (by omega) (extVec N z)
    (by obtain ⟨i, hi⟩ := hz; exact ⟨i, by simpa [extVec, i.2] using hi⟩)
  have hsol : fSys (sysPhiCover N eqs phiPatches) = true := by
    refine (hfSys _).mpr ⟨x1, fun e he => ?_⟩
    rcases List.mem_append.mp he with he1 | he2
    · rcases List.mem_append.mp he1 with he11 | he12
      · rw [sound_eq_dep hEqFin he11 fun i hi => hx1_lt i hi]
        exact hze e he11
      · rw [List.mem_singleton.mp he12]
        exact hx1_nz
    · obtain ⟨p, hp, hep⟩ := List.mem_flatMap.mp he2
      obtain ⟨p0, rfl⟩ := hPhiFin p hp
      have hpz := hnone _ hp
      have h1 : (fun i : Fin N => x1 i.1) = z :=
        funext fun i => (hx1_lt i.1 i.2).trans (extVec_lt z i)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hep
      rcases hep with rfl | rfl | rfl
      · rw [aeval_restrictN_fin, h1]
        simpa [evalTriple, aeval_restrictN_fin, extVec_lt] using hpz.1
      · rw [aeval_restrictN_fin, h1]
        simpa [evalTriple, aeval_restrictN_fin, extVec_lt] using hpz.2.1
      · rw [aeval_restrictN_fin, h1]
        simpa [evalTriple, aeval_restrictN_fin, extVec_lt] using hpz.2.2
  rw [hsol] at hphiCov
  cases hphiCov

private lemma sound_phi_tgt_K {fSys : List Poly → Bool}
    (hfSys : ∀ s, fSys s = true ↔ ∃ x : ℕ → K, ∀ p ∈ s, MvPolynomial.aeval x (SystemOps.P p) = 0)
    {A B : ℚ} {N : ℕ} {eqs : List Poly} {phiPatches : List TriplePoly}
    (hEqFin : ∀ g ∈ eqs, ∃ g0, g = restrictN N g0)
    (hPhiFin : ∀ p ∈ phiPatches, ∃ p0 : TriplePoly,
      p = (restrictN N p0.1, restrictN N p0.2.1, restrictN N p0.2.2))
    (hphiTgt : ∀ p ∈ phiPatches, fSys (sysPhiTarget (fromRatF A) (fromRatF B) N eqs p) = false)
    {z : Fin N → K} (hz : ∃ i, z i ≠ 0)
    (hze : ∀ g ∈ eqs, MvPolynomial.aeval (extVec N z) (SystemOps.P g) = 0)
    {p : TriplePoly} (hp : p ∈ phiPatches) :
    (evalTriple (extVec N z) p 1) ^ 2 * evalTriple (extVec N z) p 2 =
      (evalTriple (extVec N z) p 0) ^ 3 +
      algebraMap ℚ K A * evalTriple (extVec N z) p 0 * (evalTriple (extVec N z) p 2) ^ 2 +
      algebraMap ℚ K B * (evalTriple (extVec N z) p 2) ^ 3 := by
  have hA := fromRatF_den_ne_zero A
  have hB := fromRatF_den_ne_zero B
  by_contra hne
  have hwp_ne : MvPolynomial.aeval (extVec N z) (SystemOps.P (weierProjEq (fromRatF A) (fromRatF B) p)) ≠ 0 := by
    rw [aeval_weierProjEq hA hB, value_fromRatF, value_fromRatF]
    exact sub_ne_zero.mpr hne
  have hf_false := hphiTgt p hp
  obtain ⟨x1, hx1_lt, _, hx1_nz⟩ := varList_nonzero_ext N 0 N (by omega) (extVec N z)
    (by obtain ⟨i, hi⟩ := hz; exact ⟨i, by simpa [extVec, i.2] using hi⟩)
  let x2 : ℕ → K := fun i =>
    if i = 2 * N then (MvPolynomial.aeval (extVec N z)
      (SystemOps.P (weierProjEq (fromRatF A) (fromRatF B) p)))⁻¹ else x1 i
  have hx2_lt : ∀ i < 2 * N, x2 i = x1 i := fun i hi => by
    dsimp only [x2]; rw [ite_eq_right (by omega)]
  have htr_eq : evalTriple x2 p = evalTriple (extVec N z) p := by
    obtain ⟨p0, rfl⟩ := hPhiFin p hp
    ext j
    fin_cases j <;> simp only [evalTriple, aeval_restrictN_fin, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] <;>
      exact congrArg (fun v => MvPolynomial.aeval v _)
        (funext fun i => (hx2_lt i.1 (by omega)).trans (hx1_lt i.1 i.2))
  have hsol : fSys (sysPhiTarget (fromRatF A) (fromRatF B) N eqs p) = true := by
    refine (hfSys _).mpr ⟨x2, fun e he => ?_⟩
    rcases List.mem_append.mp he with he1 | he2
    · rw [sound_eq_dep hEqFin he1 fun i hi => (hx2_lt i (by omega)).trans (hx1_lt i hi)]
      exact hze e he1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he2
      rcases he2 with rfl | rfl
      · rw [← hx1_nz, aeval_nonzeroEq, aeval_nonzeroEq]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hiN : i.1 < N := by simpa [varList] using i.2
        rw [hx2_lt (N + i.1) (by omega)]
        congr 1
        simp only [varList, List.getElem_map, List.getElem_range, P_varP, MvPolynomial.aeval_X]
        exact hx2_lt (0 + i.1) (by omega)
      · simp only [P_subP, P_mulP, P_varP, SystemOps.oneP, map_sub, map_mul, map_one,
          MvPolynomial.aeval_X, sub_eq_zero]
        have hwp2 : MvPolynomial.aeval x2 (SystemOps.P (weierProjEq (fromRatF A) (fromRatF B) p)) =
            MvPolynomial.aeval (extVec N z) (SystemOps.P (weierProjEq (fromRatF A) (fromRatF B) p)) := by
          rw [aeval_weierProjEq hA hB, aeval_weierProjEq hA hB, htr_eq]
        have hxr : x2 (2 * N) = (MvPolynomial.aeval (extVec N z)
            (SystemOps.P (weierProjEq (fromRatF A) (fromRatF B) p)))⁻¹ := by simp [x2]
        rw [hxr, hwp2, inv_mul_cancel₀ hwp_ne]
  rw [hsol] at hf_false
  cases hf_false

private lemma sound_phi_cmp_K {fSys : List Poly → Bool}
    (hfSys : ∀ s, fSys s = true ↔ ∃ x : ℕ → K, ∀ p ∈ s, MvPolynomial.aeval x (SystemOps.P p) = 0)
    {N : ℕ} {eqs : List Poly} {phiPatches : List TriplePoly}
    (hEqFin : ∀ g ∈ eqs, ∃ g0, g = restrictN N g0)
    (hPhiFin : ∀ p ∈ phiPatches, ∃ p0 : TriplePoly,
      p = (restrictN N p0.1, restrictN N p0.2.1, restrictN N p0.2.2))
    (hphiCmp : checkPhiCompatAll fSys N eqs phiPatches = true)
    {t : K} {z : Fin N → K} (ht : t ≠ 0) (hz : ∃ i, z i ≠ 0)
    (hze : ∀ g ∈ eqs, MvPolynomial.aeval (extVec N z) (SystemOps.P g) = 0)
    {p₁ p₂ : TriplePoly} (hp₁ : p₁ ∈ phiPatches) (hp₂ : p₂ ∈ phiPatches) :
    SameProj3 (evalTriple (extVec N z) p₁) (evalTriple (extVec N (t • z)) p₂) := by
  have hmem_false : ∀ mPoly ∈ phiCompatMinors N p₁ p₂,
      fSys (sysPhiCompat N eqs mPoly) = false := fun mPoly hmP => by
    unfold checkPhiCompatAll at hphiCmp
    have h1 := List.all_eq_true.mp hphiCmp p₁ hp₁
    have h2 := List.all_eq_true.mp h1 p₂ hp₂
    have h3 := List.all_eq_true.mp h2 mPoly hmP
    simpa using h3
  let x0 : ℕ → K := fun i =>
    if h : i < N then z ⟨i, h⟩
    else if i = N then t
    else if i = N + 1 then t⁻¹
    else 0
  have hx0_lt : ∀ i < N, x0 i = extVec N z i := fun i hi => by simp [x0, extVec, hi]
  obtain ⟨x1, hx1_lt, _, hx1_nz⟩ := varList_nonzero_ext (N + 2) 0 N (by omega) x0
    (by obtain ⟨i, hi⟩ := hz; exact ⟨i, by simpa [x0, i.2] using hi⟩)
  have htr1 : evalTriple x1 p₁ = evalTriple (extVec N z) p₁ := by
    obtain ⟨p0, rfl⟩ := hPhiFin p₁ hp₁
    ext j
    fin_cases j <;> simp only [evalTriple, aeval_restrictN_fin, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] <;>
      exact congrArg (fun v => MvPolynomial.aeval v _)
        (funext fun i => (hx1_lt i.1 (by omega)).trans (hx0_lt i.1 i.2))
  have htr2 : evalTriple x1 (scaleVars N N p₂.1, scaleVars N N p₂.2.1, scaleVars N N p₂.2.2) =
      evalTriple (extVec N (t • z)) p₂ := by
    obtain ⟨p0, rfl⟩ := hPhiFin p₂ hp₂
    have hx1N : x1 N = t := (hx1_lt N (by omega)).trans (by simp [x0])
    ext j
    fin_cases j <;> simp only [evalTriple, aeval_scaleVars, aeval_restrictN_fin, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] <;>
      exact congrArg (fun v => MvPolynomial.aeval v _) (funext fun i => by
        simp only [extVec_lt, i.2, ↓reduceIte, Pi.smul_apply, smul_eq_mul, hx1N]
        have hx1i : x1 i.1 = z i := (hx1_lt i.1 (by omega)).trans (by simp [x0, i.2])
        rw [hx1i])
  rw [← htr1, ← htr2, ← all_sameProj3Polys_iff]
  intro mPoly hmP
  by_contra hne
  have hf_false := hmem_false mPoly hmP
  let x2 : ℕ → K := fun i =>
    if i = 2 * N + 2 then (MvPolynomial.aeval x1 (SystemOps.P mPoly))⁻¹ else x1 i
  have hx2_lt : ∀ i < 2 * N + 2, x2 i = x1 i := fun i hi => by
    dsimp only [x2]; rw [ite_eq_right (by omega)]
  have htr1_2 : evalTriple x2 p₁ = evalTriple x1 p₁ := by
    obtain ⟨p0, rfl⟩ := hPhiFin p₁ hp₁
    ext j
    fin_cases j <;> simp only [evalTriple, aeval_restrictN_fin, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] <;>
      exact congrArg (fun v => MvPolynomial.aeval v _) (funext fun i => hx2_lt i.1 (by omega))
  have htr2_2 : evalTriple x2 (scaleVars N N p₂.1, scaleVars N N p₂.2.1, scaleVars N N p₂.2.2) =
      evalTriple x1 (scaleVars N N p₂.1, scaleVars N N p₂.2.1, scaleVars N N p₂.2.2) := by
    ext j
    fin_cases j <;> simp only [evalTriple, aeval_scaleVars, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] <;>
      exact congrArg (fun v => MvPolynomial.aeval v _) (funext fun i => by
        split_ifs with hi
        · rw [hx2_lt N (by omega), hx2_lt i (by omega)]
        · rfl)
  have hm_eq : MvPolynomial.aeval x2 (SystemOps.P mPoly) = MvPolynomial.aeval x1 (SystemOps.P mPoly) := by
    have a0 := congrFun htr1_2 0
    have a1 := congrFun htr1_2 1
    have a2 := congrFun htr1_2 2
    have b0 := congrFun htr2_2 0
    have b1 := congrFun htr2_2 1
    have b2 := congrFun htr2_2 2
    rw [evalTriple_0, evalTriple_0] at a0 b0
    rw [evalTriple_1, evalTriple_1] at a1 b1
    rw [evalTriple_2, evalTriple_2] at a2 b2
    simp only [sameProj3Polys, List.mem_cons, List.not_mem_nil, or_false] at hmP
    rcases hmP with rfl | rfl | rfl <;>
      simp only [P_subP, P_mulP, map_sub, map_mul, a0, a1, a2, b0, b1, b2]
  have hsol : fSys (sysPhiCompat N eqs mPoly) = true := by
    refine (hfSys _).mpr ⟨x2, fun e he => ?_⟩
    rcases List.mem_append.mp he with he1 | he2
    · rw [sound_eq_dep hEqFin he1 fun i hi => (hx2_lt i (by omega)).trans
        ((hx1_lt i (by omega)).trans (hx0_lt i hi))]
      exact hze e he1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he2
      rcases he2 with rfl | rfl | rfl
      · simp only [P_subP, P_mulP, P_varP, SystemOps.oneP, map_sub, map_mul, map_one,
          MvPolynomial.aeval_X, sub_eq_zero]
        have hN0 : x2 N = t := (hx2_lt N (by omega)).trans ((hx1_lt N (by omega)).trans (by simp [x0]))
        have hN1 : x2 (N + 1) = t⁻¹ := (hx2_lt (N + 1) (by omega)).trans
          ((hx1_lt (N + 1) (by omega)).trans (by simp [x0]))
        rw [hN0, hN1, mul_inv_cancel₀ ht]
      · rw [← hx1_nz, aeval_nonzeroEq, aeval_nonzeroEq]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hiN : i.1 < N := by simpa [varList] using i.2
        rw [hx2_lt (N + 2 + i.1) (by omega)]
        congr 1
        simp only [varList, List.getElem_map, List.getElem_range, P_varP, MvPolynomial.aeval_X]
        exact hx2_lt (0 + i.1) (by omega)
      · simp only [P_subP, P_mulP, P_varP, SystemOps.oneP, map_sub, map_mul, map_one,
          MvPolynomial.aeval_X, sub_eq_zero, hm_eq]
        have hxr : x2 (2 * N + 2) = (MvPolynomial.aeval x1 (SystemOps.P mPoly))⁻¹ := by simp [x2]
        rw [hxr, inv_mul_cancel₀ hne]
  rw [hsol] at hf_false
  cases hf_false

private lemma sound_act_base_ext {A B : ℚ} {N : ℕ} {eqs : List Poly}
    {e : Fin 3 → K} {z : Fin N → K}
    (he : OnE A B e) (hz : ∃ i, z i ≠ 0)
    (hze : ∀ g ∈ eqs, MvPolynomial.aeval (extVec N z) (SystemOps.P g) = 0) :
    ∃ x : ℕ → K,
      (∀ j : Fin 3, x j.1 = e j) ∧
      (∀ i : Fin N, x (3 + i.1) = z i) ∧
      (∀ f ∈ actBaseEqs (fromRatF A) (fromRatF B) N eqs, MvPolynomial.aeval x (SystemOps.P f) = 0) := by
  have hA := fromRatF_den_ne_zero A
  have hB := fromRatF_den_ne_zero B
  let x0 : ℕ → K := fun i =>
    if h : i < 3 then e ⟨i, h⟩
    else if h2 : i < 3 + N then z ⟨i - 3, by omega⟩
    else 0
  have hdepE : ∀ p ∈ ([varP 0, varP 1, varP 2] : List Poly), ∀ y : ℕ → K,
      (∀ i < 3 + N, y i = x0 i) →
      MvPolynomial.aeval y (SystemOps.P p) = MvPolynomial.aeval x0 (SystemOps.P p) := by
    intro p hp y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp only [P_varP, MvPolynomial.aeval_X]
    · exact hy 0 (by omega)
    · exact hy 1 (by omega)
    · exact hy 2 (by omega)
  have hexE : ∃ i : Fin ([varP 0, varP 1, varP 2] : List Poly).length,
      MvPolynomial.aeval x0 (SystemOps.P ([varP 0, varP 1, varP 2] : List Poly)[i.1]) ≠ 0 := by
    rcases he.1 with h | h | h
    · exact ⟨⟨0, by simp⟩, by simpa [P_varP, x0] using h⟩
    · exact ⟨⟨1, by simp⟩, by simpa [P_varP, x0] using h⟩
    · exact ⟨⟨2, by simp⟩, by simpa [P_varP, x0] using h⟩
  obtain ⟨x1, hx1_lt, _, hx1_nzE⟩ := nonzeroEq_exists_ext (3 + N) [varP 0, varP 1, varP 2] x0 hdepE hexE
  obtain ⟨x2, hx2_lt, _, hx2_nzZ⟩ := varList_nonzero_ext (6 + N) 3 N (by omega) x1
    (by
      obtain ⟨i, hi⟩ := hz
      refine ⟨i, ?_⟩
      rw [hx1_lt (3 + i.1) (by omega)]
      simpa [x0, show ¬ (3 + i.1 < 3) by omega, show 3 + i.1 < 3 + N by omega] using hi)
  have hx2_e : ∀ j : Fin 3, x2 j.1 = e j := fun j =>
    (hx2_lt j.1 (by omega)).trans ((hx1_lt j.1 (by omega)).trans (by simp [x0, j.2]))
  have hx2_z : ∀ i : Fin N, x2 (3 + i.1) = z i := fun i =>
    (hx2_lt (3 + i.1) (by omega)).trans ((hx1_lt (3 + i.1) (by omega)).trans
      (by simp [x0, show ¬ (3 + i.1 < 3) by omega, show 3 + i.1 < 3 + N by omega]))
  refine ⟨x2, hx2_e, hx2_z, fun f hf => ?_⟩
  rcases List.mem_append.mp hf with hf1 | hf2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf1
    rcases hf1 with rfl | rfl | rfl
    · rw [aeval_weierProjEq hA hB, value_fromRatF, value_fromRatF]
      have htr : evalTriple x2 (varP 0, varP 1, varP 2) = e := by
        ext j
        fin_cases j <;> simp only [evalTriple, P_varP, MvPolynomial.aeval_X, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        · exact hx2_e 0
        · exact hx2_e 1
        · exact hx2_e 2
      rw [htr, sub_eq_zero]
      exact he.2
    · rw [← hx1_nzE, aeval_nonzeroEq, aeval_nonzeroEq]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi3 : i.1 < 3 := i.2
      rw [hx2_lt (3 + N + i.1) (by omega)]
      congr 1
      fin_cases i <;> simp only [P_varP, MvPolynomial.aeval_X, List.getElem_cons_zero,
        List.getElem_cons_succ]
      · exact hx2_lt 0 (by omega)
      · exact hx2_lt 1 (by omega)
      · exact hx2_lt 2 (by omega)
    · exact hx2_nzZ
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf2
    rw [aeval_shiftN]
    have h1 : (fun i => if i < N then x2 (3 + i) else 0) = extVec N z := by
      funext i
      dsimp only [extVec]
      split_ifs with hi
      · exact hx2_z ⟨i, hi⟩
      · rfl
    rw [h1]
    exact hze g hg

private def extEZ {F : Type*} [Zero F] (N : ℕ) (e : Fin 3 → F) (z : Fin N → F) : ℕ → F :=
  fun k => if h1 : k < 3 then e ⟨k, h1⟩ else if h2 : k < 3 + N then z ⟨k - 3, by omega⟩ else 0

private lemma sound_act_base_congr {A B : ℚ} {N : ℕ} {eqs : List Poly}
    {x y : ℕ → K} (hxy : ∀ i < 6 + 2 * N, y i = x i)
    (hx : ∀ f ∈ actBaseEqs (fromRatF A) (fromRatF B) N eqs, MvPolynomial.aeval x (SystemOps.P f) = 0) :
    ∀ f ∈ actBaseEqs (fromRatF A) (fromRatF B) N eqs, MvPolynomial.aeval y (SystemOps.P f) = 0 := by
  have hA := fromRatF_den_ne_zero A
  have hB := fromRatF_den_ne_zero B
  intro f hf
  rcases List.mem_append.mp hf with hf1 | hf2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf1
    rcases hf1 with rfl | rfl | rfl
    · have h0 := hx _ (List.mem_append_left _ List.mem_cons_self)
      rw [← h0, aeval_weierProjEq hA hB, aeval_weierProjEq hA hB]
      have htr : evalTriple y (varP 0, varP 1, varP 2) = evalTriple x (varP 0, varP 1, varP 2) := by
        ext j; fin_cases j <;> simp only [evalTriple, P_varP, MvPolynomial.aeval_X, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        · exact hxy 0 (by omega)
        · exact hxy 1 (by omega)
        · exact hxy 2 (by omega)
      rw [htr]
    · have h0 := hx _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
      rw [← h0, aeval_nonzeroEq, aeval_nonzeroEq]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi3 : i.1 < 3 := i.2
      rw [hxy (3 + N + i.1) (by omega)]
      congr 1
      fin_cases i <;> simp only [P_varP, MvPolynomial.aeval_X, List.getElem_cons_zero,
        List.getElem_cons_succ]
      · exact hxy 0 (by omega)
      · exact hxy 1 (by omega)
      · exact hxy 2 (by omega)
    · have h0 := hx _ (List.mem_append_left _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      rw [← h0, aeval_nonzeroEq, aeval_nonzeroEq]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hiN : i.1 < N := by simpa [varList] using i.2
      rw [hxy (6 + N + i.1) (by omega)]
      congr 1
      simp only [varList, List.getElem_map, List.getElem_range, P_varP, MvPolynomial.aeval_X]
      exact hxy (3 + i.1) (by omega)
  · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hf2
    have h0 := hx _ (List.mem_append_right _ (List.mem_map.mpr ⟨g', hg', rfl⟩))
    rw [← h0, aeval_shiftN, aeval_shiftN]
    refine congrArg (fun v => MvPolynomial.aeval v (SystemOps.P g')) (funext fun i => ?_)
    split_ifs with hi
    · exact hxy (3 + i) (by omega)
    · rfl

private lemma sound_act_cov_K {fSys : List Poly → Bool}
    (hfSys : ∀ s, fSys s = true ↔ ∃ x : ℕ → K, ∀ p ∈ s, MvPolynomial.aeval x (SystemOps.P p) = 0)
    {A B : ℚ} {N : ℕ} {eqs : List Poly} {actPatches : List (List Poly)}
    (hactLen : ∀ h ∈ actPatches, h.length = N)
    (hActFin : ∀ h ∈ actPatches, ∀ p ∈ h, ∃ p0, p = restrictN (3 + N) p0)
    (hactCov : fSys (sysActCover (fromRatF A) (fromRatF B) N eqs actPatches) = false)
    {e : Fin 3 → K} {z : Fin N → K}
    (he : OnE A B e) (hz : ∃ i, z i ≠ 0)
    (hze : ∀ g ∈ eqs, MvPolynomial.aeval (extVec N z) (SystemOps.P g) = 0) :
    ∃ h ∈ actPatches, ∃ i : Fin N,
      MvPolynomial.aeval (extEZ N e z) (SystemOps.P (h.getD i.1 [])) ≠ 0 := by
  obtain ⟨x, hxe, hxz, hxbase⟩ := sound_act_base_ext he hz hze
  have hxeq : ∀ k < 3 + N, x k = extEZ N e z k := fun k hk => by
    dsimp only [extEZ]
    by_cases h1 : k < 3
    · rw [dite_eq_left h1]; exact hxe ⟨k, h1⟩
    · rw [dite_eq_right h1, dite_eq_left hk]
      have h3 := hxz ⟨k - 3, by omega⟩
      rwa [show 3 + (k - 3) = k by omega] at h3
  by_contra hnone
  push Not at hnone
  have hsol : fSys (sysActCover (fromRatF A) (fromRatF B) N eqs actPatches) = true := by
    refine (hfSys _).mpr ⟨x, fun f hf => ?_⟩
    rcases List.mem_append.mp hf with hf1 | hf2
    · exact hxbase f hf1
    · obtain ⟨h, hh, hfh⟩ := List.mem_flatMap.mp hf2
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hfh
      have hiN : i < N := hactLen h hh ▸ hi
      obtain ⟨p0, hp0⟩ := hActFin h hh h[i] (List.getElem_mem hi)
      have hval : MvPolynomial.aeval x (SystemOps.P h[i]) =
          MvPolynomial.aeval (extEZ N e z) (SystemOps.P h[i]) := by
        rw [hp0, aeval_restrictN_fin, aeval_restrictN_fin]
        exact congrArg (fun v => MvPolynomial.aeval v (toFinN (3 + N) p0)) (funext fun k => hxeq k.1 k.2)
      change MvPolynomial.aeval x (SystemOps.P h[i]) = 0
      rw [hval]
      have hi' : i < h.length := hi
      have hz0 := hnone h hh ⟨i, hiN⟩
      dsimp only at hz0
      rwa [List.getD_eq_getElem _ _ hi'] at hz0
  rw [hsol] at hactCov
  cases hactCov

private lemma sound_act_tgt_K {fSys : List Poly → Bool}
    (hfSys : ∀ s, fSys s = true ↔ ∃ x : ℕ → K, ∀ p ∈ s, MvPolynomial.aeval x (SystemOps.P p) = 0)
    {A B : ℚ} {N : ℕ} {eqs : List Poly} {actPatches : List (List Poly)}
    (hEqFin : ∀ g ∈ eqs, ∃ g0, g = restrictN N g0)
    (hactLen : ∀ h ∈ actPatches, h.length = N)
    (hActFin : ∀ h ∈ actPatches, ∀ p ∈ h, ∃ p0, p = restrictN (3 + N) p0)
    (hactTgt : checkActTargetAll fSys (fromRatF A) (fromRatF B) N eqs actPatches = true)
    {e : Fin 3 → K} {z : Fin N → K}
    (he : OnE A B e) (hz : ∃ i, z i ≠ 0)
    (hze : ∀ g ∈ eqs, MvPolynomial.aeval (extVec N z) (SystemOps.P g) = 0)
    {h : List Poly} (hh : h ∈ actPatches) {g : Poly} (hg : g ∈ eqs) :
    MvPolynomial.aeval
      (extVec N (fun i : Fin N => MvPolynomial.aeval (extEZ N e z) (SystemOps.P (h.getD i.1 []))))
      (SystemOps.P g) = 0 := by
  by_contra hne
  have hf_false : fSys (sysActTarget (fromRatF A) (fromRatF B) N eqs h g) = false := by
    unfold checkActTargetAll at hactTgt
    have h1 := List.all_eq_true.mp hactTgt h hh
    have h2 := List.all_eq_true.mp h1 g hg
    simpa using h2
  obtain ⟨x, hxe, hxz, hxbase⟩ := sound_act_base_ext he hz hze
  have hxeq : ∀ k < 3 + N, x k = extEZ N e z k := fun k hk => by
    dsimp only [extEZ]
    by_cases h1 : k < 3
    · rw [dite_eq_left h1]; exact hxe ⟨k, h1⟩
    · rw [dite_eq_right h1, dite_eq_left hk]
      have h3 := hxz ⟨k - 3, by omega⟩
      rwa [show 3 + (k - 3) = k by omega] at h3
  let x2 : ℕ → K := fun i =>
    if i = 6 + 2 * N then (MvPolynomial.aeval
      (extVec N (fun i : Fin N => MvPolynomial.aeval (extEZ N e z) (SystemOps.P (h.getD i.1 []))))
      (SystemOps.P g))⁻¹
    else x i
  have hx2_lt : ∀ i < 6 + 2 * N, x2 i = x i := fun i hi => by
    dsimp only [x2]; rw [ite_eq_right (by omega)]
  have hsub_val : MvPolynomial.aeval x2 (SystemOps.P (SystemOps.subAll h g)) =
      MvPolynomial.aeval
        (extVec N (fun i : Fin N => MvPolynomial.aeval (extEZ N e z) (SystemOps.P (h.getD i.1 []))))
        (SystemOps.P g) := by
    obtain ⟨g0, rfl⟩ := hEqFin g hg
    rw [SystemOps.substEq, MvPolynomial.comp_aeval_apply, aeval_restrictN_fin, aeval_restrictN_fin]
    refine congrArg (fun v => MvPolynomial.aeval v (toFinN N g0)) (funext fun i => ?_)
    rw [extVec_lt]
    have hiL : i.1 < h.length := by rw [hactLen h hh]; exact i.2
    rw [List.getD_eq_getElem _ _ hiL]
    obtain ⟨p0, hp0⟩ := hActFin h hh h[i.1] (List.getElem_mem hiL)
    rw [hp0, aeval_restrictN_fin, aeval_restrictN_fin]
    exact congrArg (fun v => MvPolynomial.aeval v (toFinN (3 + N) p0))
      (funext fun k => (hx2_lt k.1 (by omega)).trans (hxeq k.1 k.2))
  have hsol : fSys (sysActTarget (fromRatF A) (fromRatF B) N eqs h g) = true := by
    refine (hfSys _).mpr ⟨x2, fun f hf => ?_⟩
    rcases List.mem_append.mp hf with hf1 | hf2
    · exact sound_act_base_congr hx2_lt hxbase f hf1
    · rw [List.mem_singleton.mp hf2]
      simp only [P_subP, P_mulP, P_varP, SystemOps.oneP, map_sub, map_mul, map_one,
        MvPolynomial.aeval_X, sub_eq_zero, hsub_val]
      have hxr : x2 (6 + 2 * N) = (MvPolynomial.aeval
          (extVec N (fun i : Fin N => MvPolynomial.aeval (extEZ N e z) (SystemOps.P (h.getD i.1 []))))
          (SystemOps.P g))⁻¹ := by simp [x2]
      rw [hxr, inv_mul_cancel₀ hne]
  rw [hsol] at hf_false
  cases hf_false

private lemma aeval_nonzeroEq_congr {F : Type*} [CommRing F] [Algebra ℚ F]
    {x y : ℕ → F} {startVar : ℕ} {ps : List Poly}
    (h1 : ∀ i < ps.length, y (startVar + i) = x (startVar + i))
    (h2 : ∀ p ∈ ps, MvPolynomial.aeval y (SystemOps.P p) = MvPolynomial.aeval x (SystemOps.P p))
    (hx : MvPolynomial.aeval x (SystemOps.P (nonzeroEq startVar ps)) = 0) :
    MvPolynomial.aeval y (SystemOps.P (nonzeroEq startVar ps)) = 0 := by
  rw [← hx, aeval_nonzeroEq, aeval_nonzeroEq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h1 i.1 i.2, h2 _ (List.getElem_mem i.2)]

set_option maxHeartbeats 600000 in
private lemma sound_act_equiv_K {fSys : List Poly → Bool}
    (hfSys : ∀ s, fSys s = true ↔ ∃ x : ℕ → K, ∀ p ∈ s, MvPolynomial.aeval x (SystemOps.P p) = 0)
    [DecidableEq K] {A B : ℚ} (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    [(shortEF K A B).IsElliptic] {m N : ℕ} (hm : 1 ≤ m)
    {eqs : List Poly} {phiPatches : List TriplePoly} {actPatches : List (List Poly)}
    (hPhiFin : ∀ p ∈ phiPatches, ∃ p0 : TriplePoly,
      p = (restrictN N p0.1, restrictN N p0.2.1, restrictN N p0.2.2))
    (hactLen : ∀ h ∈ actPatches, h.length = N)
    (hActFin : ∀ h ∈ actPatches, ∀ p ∈ h, ∃ p0, p = restrictN (3 + N) p0)
    (hactEq : checkActEquivAll fSys (fromRatF A) (fromRatF B) m N eqs phiPatches actPatches = true)
    {p₁ : TriplePoly} (hp₁ : p₁ ∈ phiPatches)
    {h : List Poly} (hh : h ∈ actPatches)
    {p₂ : TriplePoly} (hp₂ : p₂ ∈ phiPatches)
    {e : Fin 3 → K} {z : Fin N → K}
    (he : OnE A B e) (hz : ∃ i, z i ≠ 0)
    (hze : ∀ g ∈ eqs, MvPolynomial.aeval (extVec N z) (SystemOps.P g) = 0)
    (hp₁_on : OnE A B (evalTriple (extVec N z) p₁))
    (hhz_nz : ∃ i : Fin N, MvPolynomial.aeval (extEZ N e z) (SystemOps.P (h.getD i.1 [])) ≠ 0)
    (hp₂_on : OnE A B (evalTriple (extVec N (fun i : Fin N =>
      MvPolynomial.aeval (extEZ N e z) (SystemOps.P (h.getD i.1 [])))) p₂)) :
    ofProjE (evalTriple (extVec N (fun i : Fin N =>
        MvPolynomial.aeval (extEZ N e z) (SystemOps.P (h.getD i.1 [])))) p₂) hp₂_on =
      ofProjE (evalTriple (extVec N z) p₁) hp₁_on + m • ofProjE e he := by
  have hA := fromRatF_den_ne_zero A
  have hB := fromRatF_den_ne_zero B
  let fA := fromRatF A
  let fB := fromRatF B
  let hz_vec : Fin N → K := fun i => MvPolynomial.aeval (extEZ N e z) (SystemOps.P (h.getD i.1 []))
  obtain ⟨x0, hx0_e, hx0_z, hx0_base⟩ := sound_act_base_ext he hz hze
  have hx0_eq : ∀ k < 3 + N, x0 k = extEZ N e z k := fun k hk => by
    dsimp only [extEZ]
    by_cases h1 : k < 3
    · rw [dite_eq_left h1]; exact hx0_e ⟨k, h1⟩
    · rw [dite_eq_right h1, dite_eq_left hk]
      have h3 := hx0_z ⟨k - 3, by omega⟩
      rwa [show 3 + (k - 3) = k by omega] at h3
  set p₁z : TriplePoly := (shiftN 3 N p₁.1, shiftN 3 N p₁.2.1, shiftN 3 N p₁.2.2)
  set p₂h : TriplePoly := (SystemOps.subAll h p₂.1, SystemOps.subAll h p₂.2.1, SystemOps.subAll h p₂.2.2)
  have hdep_p₁z : ∀ q ∈ ([p₁z.1, p₁z.2.1, p₁z.2.2] : List Poly), ∀ x y : ℕ → K,
      (∀ i < 3 + N, x i = y i) →
      MvPolynomial.aeval x (SystemOps.P q) = MvPolynomial.aeval y (SystemOps.P q) := by
    intro q hq x y hxy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      (simp only [p₁z, aeval_shiftN]
       refine congrArg (fun v => MvPolynomial.aeval v _) (funext fun i => ?_)
       split_ifs with hi
       · exact hxy (3 + i) (by omega)
       · rfl)
  have hdep_h : ∀ q ∈ h, ∀ x y : ℕ → K, (∀ i < 3 + N, x i = y i) →
      MvPolynomial.aeval x (SystemOps.P q) = MvPolynomial.aeval y (SystemOps.P q) := by
    intro q hq x y hxy
    obtain ⟨q0, rfl⟩ := hActFin h hh q hq
    rw [aeval_restrictN_fin, aeval_restrictN_fin]
    exact congrArg (fun v => MvPolynomial.aeval v (toFinN (3 + N) q0)) (funext fun k => hxy k.1 k.2)
  have hdep_p₂h : ∀ q ∈ ([p₂h.1, p₂h.2.1, p₂h.2.2] : List Poly), ∀ x y : ℕ → K,
      (∀ i < 3 + N, x i = y i) →
      MvPolynomial.aeval x (SystemOps.P q) = MvPolynomial.aeval y (SystemOps.P q) := by
    intro q hq x y hxy
    obtain ⟨p0, hp0⟩ := hPhiFin p₂ hp₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      (simp only [p₂h, hp0, SystemOps.substEq, MvPolynomial.comp_aeval_apply, aeval_restrictN_fin]
       refine congrArg (fun v => MvPolynomial.aeval v _) (funext fun i => ?_)
       have hiL : i.1 < h.length := by rw [hactLen h hh]; exact i.2
       rw [List.getD_eq_getElem _ _ hiL]
       exact hdep_h _ (List.getElem_mem hiL) x y hxy)
  have hp₁z_val : ∀ y : ℕ → K, (∀ i < 3 + N, y i = extEZ N e z i) →
      evalTriple y p₁z = evalTriple (extVec N z) p₁ := by
    intro y hy
    ext j
    fin_cases j <;> simp only [evalTriple, p₁z, aeval_shiftN, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] <;>
      exact congrArg (fun v => MvPolynomial.aeval v _) (funext fun i => by
        dsimp only [extVec]
        split_ifs with hi
        · rw [hy (3 + i) (by omega)]
          simp [extEZ, show ¬ (3 + i < 3) by omega, show 3 + i < 3 + N by omega]
        · rfl)
  have hp₂h_val : ∀ y : ℕ → K, (∀ i < 3 + N, y i = extEZ N e z i) →
      evalTriple y p₂h = evalTriple (extVec N hz_vec) p₂ := by
    intro y hy
    obtain ⟨p0, hp0⟩ := hPhiFin p₂ hp₂
    ext j
    fin_cases j <;>
      (simp only [evalTriple, p₂h, hp0, SystemOps.substEq, MvPolynomial.comp_aeval_apply,
        aeval_restrictN_fin, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
       refine congrArg (fun v => MvPolynomial.aeval v _) (funext fun i => ?_)
       rw [extVec_lt]
       dsimp only [hz_vec]
       have hiL : i.1 < h.length := by rw [hactLen h hh]; exact i.2
       rw [List.getD_eq_getElem _ _ hiL]
       exact hdep_h _ (List.getElem_mem hiL) y (extEZ N e z) hy)
  have hex1 : ∃ i : Fin ([p₁z.1, p₁z.2.1, p₁z.2.2] : List Poly).length,
      MvPolynomial.aeval x0 (SystemOps.P ([p₁z.1, p₁z.2.1, p₁z.2.2] : List Poly)[i.1]) ≠ 0 := by
    have htr := hp₁z_val x0 hx0_eq
    rcases hp₁_on.1 with h0 | h1 | h2
    · exact ⟨⟨0, by simp⟩, by simpa [← evalTriple_0, htr] using h0⟩
    · exact ⟨⟨1, by simp⟩, by simpa [← evalTriple_1, htr] using h1⟩
    · exact ⟨⟨2, by simp⟩, by simpa [← evalTriple_2, htr] using h2⟩
  obtain ⟨x1, hx1_lt, _, hx1_nz⟩ := nonzeroEq_exists_ext (6 + 2 * N) [p₁z.1, p₁z.2.1, p₁z.2.2] x0
    (fun q hq y hy => hdep_p₁z q hq y x0 fun i hi => hy i (by omega)) hex1
  have hex2 : ∃ i : Fin h.length, MvPolynomial.aeval x1 (SystemOps.P h[i.1]) ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := hhz_nz
    have hiL : i₀.1 < h.length := by rw [hactLen h hh]; exact i₀.2
    refine ⟨⟨i₀.1, hiL⟩, ?_⟩
    rw [hdep_h _ (List.getElem_mem hiL) x1 (extEZ N e z) fun k hk =>
      (hx1_lt k (by omega)).trans (hx0_eq k hk)]
    rw [← List.getD_eq_getElem _ [] hiL]
    exact hi₀
  obtain ⟨x2, hx2_lt, _, hx2_nz⟩ := nonzeroEq_exists_ext (9 + 2 * N) h x1
    (fun q hq y hy => hdep_h q hq y x1 fun i hi => hy i (by omega)) hex2
  have hex3 : ∃ i : Fin ([p₂h.1, p₂h.2.1, p₂h.2.2] : List Poly).length,
      MvPolynomial.aeval x2 (SystemOps.P ([p₂h.1, p₂h.2.1, p₂h.2.2] : List Poly)[i.1]) ≠ 0 := by
    have htr := hp₂h_val x2 fun k hk => (hx2_lt k (by omega)).trans ((hx1_lt k (by omega)).trans (hx0_eq k hk))
    dsimp only [hz_vec] at htr
    rcases hp₂_on.1 with h0 | h1 | h2
    · exact ⟨⟨0, by simp⟩, by simpa [← evalTriple_0, htr] using h0⟩
    · exact ⟨⟨1, by simp⟩, by simpa [← evalTriple_1, htr] using h1⟩
    · exact ⟨⟨2, by simp⟩, by simpa [← evalTriple_2, htr] using h2⟩
  obtain ⟨x3, hx3_lt, _, hx3_nz⟩ := nonzeroEq_exists_ext (9 + 3 * N) [p₂h.1, p₂h.2.1, p₂h.2.2] x2
    (fun q hq y hy => hdep_p₂h q hq y x2 fun i hi => hy i (by omega)) hex3
  have hx3_0 : ∀ k < 6 + 2 * N, x3 k = x0 k := fun k hk =>
    (hx3_lt k (by omega)).trans ((hx2_lt k (by omega)).trans (hx1_lt k hk))
  have hx3_g : evalTriple x3 (varP 0, varP 1, varP 2) = e := by
    ext j
    fin_cases j <;> simp only [evalTriple, P_varP, MvPolynomial.aeval_X, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    · exact (hx3_0 0 (by omega)).trans (hx0_e 0)
    · exact (hx3_0 1 (by omega)).trans (hx0_e 1)
    · exact (hx3_0 2 (by omega)).trans (hx0_e 2)
  have hdepG : ∀ y : ℕ → K, (∀ i < 12 + 3 * N, y i = x3 i) →
      evalTriple y (varP 0, varP 1, varP 2) = evalTriple x3 (varP 0, varP 1, varP 2) := by
    intro y hy
    ext j; fin_cases j <;> simp only [evalTriple, P_varP, MvPolynomial.aeval_X, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    · exact hy 0 (by omega)
    · exact hy 1 (by omega)
    · exact hy 2 (by omega)
  have hdiscF : 4 * value fA ^ 3 + 27 * value fB ^ 2 ≠ 0 := by
    simpa only [fA, fB, value_fromRatF] using hdisc
  have hEllF : (shortEF K (value fA) (value fB)).IsElliptic := by
    simpa only [fA, fB, value_fromRatF] using ‹(shortEF K A B).IsElliptic›
  have hg_on : OnE (value fA) (value fB) (evalTriple x3 (varP 0, varP 1, varP 2)) := by
    rw [show value fA = A from value_fromRatF A, show value fB = B from value_fromRatF B, hx3_g]
    exact he
  obtain ⟨y, hy_lt, hy_chain, hGm_on, hGm_eq⟩ :=
    mulChainSys_complete (F := K) hA hB hdiscF hm (12 + 3 * N) (varP 0, varP 1, varP 2) x3 hdepG hg_on
  set chain := mulChainSys fA fB m (12 + 3 * N) (varP 0, varP 1, varP 2)
  have hnext_ge : 12 + 3 * N ≤ chain.2.2 := by
    rw [mulChainSys_nextVar]; omega
  have hy_0 : ∀ k < 6 + 2 * N, y k = x0 k := fun k hk =>
    (hy_lt k (by omega)).trans (hx3_0 k hk)
  have hy_ez : ∀ k < 3 + N, y k = extEZ N e z k := fun k hk =>
    (hy_0 k (by omega)).trans (hx0_eq k hk)
  have hy_p₁z : evalTriple y p₁z = evalTriple (extVec N z) p₁ := hp₁z_val y hy_ez
  have hy_p₂h : evalTriple y p₂h = evalTriple (extVec N hz_vec) p₂ := hp₂h_val y hy_ez
  have hall_minors : ∀ mPoly ∈ sameProj3Polys (addLaw1Poly fA fB p₁z chain.2.1) p₂h ++
      sameProj3Polys (addLaw2Poly fA fB p₁z chain.2.1) p₂h,
      MvPolynomial.aeval y (SystemOps.P mPoly) = 0 := by
    intro mPoly hmP
    by_contra hne
    have hf_false : fSys (actBaseEqs fA fB N eqs ++
        [nonzeroEq (6 + 2 * N) [p₁z.1, p₁z.2.1, p₁z.2.2],
         nonzeroEq (9 + 2 * N) h,
         nonzeroEq (9 + 3 * N) [p₂h.1, p₂h.2.1, p₂h.2.2]] ++
        chain.1 ++
        [subP (mulP (varP chain.2.2) mPoly) SystemOps.one]) = false := by
      unfold checkActEquivAll at hactEq
      have h1 := List.all_eq_true.mp hactEq p₁ hp₁
      have h2 := List.all_eq_true.mp h1 h hh
      have h3 := List.all_eq_true.mp h2 p₂ hp₂
      have h4 := List.all_eq_true.mp h3 _ (List.mem_map.mpr ⟨mPoly, hmP, rfl⟩)
      simpa using h4
    let y' : ℕ → K := fun i =>
      if i = chain.2.2 then (MvPolynomial.aeval y (SystemOps.P mPoly))⁻¹ else y i
    have hy'_lt : ∀ i < chain.2.2, y' i = y i := fun i hi => by
      dsimp only [y']; rw [ite_eq_right (by omega)]
    have hy'_12 : ∀ k < 12 + 3 * N, y' k = y k := fun k hk =>
      hy'_lt k (lt_of_lt_of_le hk hnext_ge)
    have hy'_ez : ∀ k < 3 + N, y' k = extEZ N e z k := fun k hk =>
      (hy'_12 k (by omega)).trans (hy_ez k hk)
    have hchain_lt := mulChainSys_vars_lt fA fB m (12 + 3 * N) (varP 0, varP 1, varP 2) y y'
      (by
        ext j; fin_cases j <;> simp only [evalTriple, P_varP, MvPolynomial.aeval_X, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        · exact hy'_12 0 (by omega)
        · exact hy'_12 1 (by omega)
        · exact hy'_12 2 (by omega))
      (fun i hi => hy'_lt i (by rw [mulChainSys_nextVar]; exact hi))
    have hm_eq : MvPolynomial.aeval y' (SystemOps.P mPoly) = MvPolynomial.aeval y (SystemOps.P mPoly) := by
      have hp1_eq : evalTriple y' p₁z = evalTriple y p₁z := (hp₁z_val y' hy'_ez).trans hy_p₁z.symm
      have hp2_eq : evalTriple y' p₂h = evalTriple y p₂h := (hp₂h_val y' hy'_ez).trans hy_p₂h.symm
      have hGm_eq' : evalTriple y' chain.2.1 = evalTriple y chain.2.1 := hchain_lt.2
      have hL1 : evalTriple y' (addLaw1Poly fA fB p₁z chain.2.1) =
          evalTriple y (addLaw1Poly fA fB p₁z chain.2.1) := by
        rw [evalTriple_addLaw1Poly hA hB, evalTriple_addLaw1Poly hA hB, hp1_eq, hGm_eq']
      have hL2 : evalTriple y' (addLaw2Poly fA fB p₁z chain.2.1) =
          evalTriple y (addLaw2Poly fA fB p₁z chain.2.1) := by
        rw [evalTriple_addLaw2Poly hA hB, evalTriple_addLaw2Poly hA hB, hp1_eq, hGm_eq']
      have hsp_eq : ∀ (P Q : TriplePoly), evalTriple y' P = evalTriple y P →
          evalTriple y' Q = evalTriple y Q →
          ∀ q ∈ sameProj3Polys P Q, MvPolynomial.aeval y' (SystemOps.P q) = MvPolynomial.aeval y (SystemOps.P q) := by
        intro P Q hP hQ q hq
        have a0 := congrFun hP 0; have a1 := congrFun hP 1; have a2 := congrFun hP 2
        have b0 := congrFun hQ 0; have b1 := congrFun hQ 1; have b2 := congrFun hQ 2
        rw [evalTriple_0, evalTriple_0] at a0 b0
        rw [evalTriple_1, evalTriple_1] at a1 b1
        rw [evalTriple_2, evalTriple_2] at a2 b2
        simp only [sameProj3Polys, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;>
          simp only [P_subP, P_mulP, map_sub, map_mul, a0, a1, a2, b0, b1, b2]
      rcases List.mem_append.mp hmP with hm1 | hm2
      · exact hsp_eq _ _ hL1 hp2_eq mPoly hm1
      · exact hsp_eq _ _ hL2 hp2_eq mPoly hm2
    have hsol : fSys (actBaseEqs fA fB N eqs ++
        [nonzeroEq (6 + 2 * N) [p₁z.1, p₁z.2.1, p₁z.2.2],
         nonzeroEq (9 + 2 * N) h,
         nonzeroEq (9 + 3 * N) [p₂h.1, p₂h.2.1, p₂h.2.2]] ++
        chain.1 ++
        [subP (mulP (varP chain.2.2) mPoly) SystemOps.one]) = true := by
      refine (hfSys _).mpr ⟨y', fun f hf => ?_⟩
      rcases List.mem_append.mp hf with hf1 | hf2
      · rcases List.mem_append.mp hf1 with hf11 | hf12
        · rcases List.mem_append.mp hf11 with hfb | hfnz
          · exact sound_act_base_congr (fun i hi => (hy'_12 i (by omega)).trans (hy_0 i hi)) hx0_base f hfb
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfnz
            rcases hfnz with rfl | rfl | rfl
            · refine aeval_nonzeroEq_congr (fun i hi => ?_)
                (fun q hq => hdep_p₁z q hq y' x1 fun k hk =>
                  (hy'_12 k (by omega)).trans ((hy_lt k (by omega)).trans
                    ((hx3_lt k (by omega)).trans (hx2_lt k (by omega))))) hx1_nz
              have hi3 : i < 3 := hi
              exact (hy'_12 (6 + 2 * N + i) (by omega)).trans ((hy_lt (6 + 2 * N + i) (by omega)).trans
                ((hx3_lt (6 + 2 * N + i) (by omega)).trans (hx2_lt (6 + 2 * N + i) (by omega))))
            · refine aeval_nonzeroEq_congr (fun i hi => ?_)
                (fun q hq => hdep_h q hq y' x2 fun k hk =>
                  (hy'_12 k (by omega)).trans ((hy_lt k (by omega)).trans (hx3_lt k (by omega)))) hx2_nz
              have hiN : i < N := hactLen h hh ▸ hi
              exact (hy'_12 (9 + 2 * N + i) (by omega)).trans ((hy_lt (9 + 2 * N + i) (by omega)).trans
                (hx3_lt (9 + 2 * N + i) (by omega)))
            · refine aeval_nonzeroEq_congr (fun i hi => ?_)
                (fun q hq => hdep_p₂h q hq y' x3 fun k hk =>
                  (hy'_12 k (by omega)).trans (hy_lt k (by omega))) hx3_nz
              have hi3 : i < 3 := hi
              exact (hy'_12 (9 + 3 * N + i) (by omega)).trans (hy_lt (9 + 3 * N + i) (by omega))
        · rw [hchain_lt.1 f hf12]
          exact hy_chain f hf12
      · rw [List.mem_singleton.mp hf2]
        simp only [P_subP, P_mulP, P_varP, SystemOps.oneP, map_sub, map_mul, map_one,
          MvPolynomial.aeval_X, sub_eq_zero, hm_eq]
        have hxr : y' chain.2.2 = (MvPolynomial.aeval y (SystemOps.P mPoly))⁻¹ := by simp [y']
        rw [hxr, inv_mul_cancel₀ hne]
    rw [hsol] at hf_false
    cases hf_false
  have hsp1 : SameProj3 (AddLaw1 (value fA) (value fB) (evalTriple y p₁z) (evalTriple y chain.2.1))
      (evalTriple y p₂h) := by
    rw [← evalTriple_addLaw1Poly hA hB]
    exact (all_sameProj3Polys_iff y _ _).mp fun q hq => hall_minors q (List.mem_append_left _ hq)
  have hsp2 : SameProj3 (AddLaw2 (value fA) (value fB) (evalTriple y p₁z) (evalTriple y chain.2.1))
      (evalTriple y p₂h) := by
    rw [← evalTriple_addLaw2Poly hA hB]
    exact (all_sameProj3Polys_iff y _ _).mp fun q hq => hall_minors q (List.mem_append_right _ hq)
  have hp₁z_on : OnE (value fA) (value fB) (evalTriple y p₁z) := by
    rw [show value fA = A from value_fromRatF A, show value fB = B from value_fromRatF B, hy_p₁z]
    exact hp₁_on
  have hp₂h_on : OnE (value fA) (value fB) (evalTriple y p₂h) := by
    rw [show value fA = A from value_fromRatF A, show value fB = B from value_fromRatF B, hy_p₂h]
    exact hp₂_on
  have hadd := (addLaw_complete hdiscF hp₁z_on hGm_on hp₂h_on).mp ⟨hsp1, hsp2⟩
  rw [hGm_eq] at hadd
  have hfin : ofProjE (F := K) (A := value fA) (B := value fB) (evalTriple y p₂h) hp₂h_on =
      ofProjE (F := K) (A := value fA) (B := value fB) (evalTriple y p₁z) hp₁z_on +
        m • ofProjE (F := K) (A := value fA) (B := value fB) (evalTriple x3 (varP 0, varP 1, varP 2)) hg_on :=
    hadd.symm
  have hA_val : value fA = A := value_fromRatF A
  have hB_val : value fB = B := value_fromRatF B
  clear hGm_eq hadd
  revert hfin hp₁z_on hp₂h_on hg_on hEllF
  rw [hA_val, hB_val]
  intro hEllF' hg_on' hp₁z_on' hp₂h_on' hfin'
  rw [ofProjE_congr hy_p₂h hp₂h_on' hp₂_on, ofProjE_congr hy_p₁z hp₁z_on' hp₁_on,
    ofProjE_congr hx3_g hg_on' he] at hfin'
  exact hfin'

lemma checkNoB_sound {r : (ℚ × ℚ × ℚ × ℚ × ℚ) → ℕ} {fSys : List Poly → Bool}
    (hr : ∀ a, ∀ [(W a).IsElliptic], r a = Module.finrank ℤ (W a).toAffine.Point)
    (hfSys : ∀ s, fSys s = true ↔ ∃ x : ℕ → K, ∀ p ∈ s, MvPolynomial.aeval x (SystemOps.P p) = 0)
    {l : T} (ha : absq l) {c : NoBCert} (hc : checkNoB r fSys l c = true) :
    (Z l).Finite := by
  classical
  rcases c with ⟨⟨⟨A, B⟩, ⟨m, N⟩⟩, ⟨⟨eqsRaw, mapRaw⟩, ⟨phiRaw, actRaw⟩⟩, cosetReps⟩
  set fA := fromRatF A
  set fB := fromRatF B
  set pl := tToSys l
  set eqs := eqsRaw.map (restrictN N)
  set mapToC := mapRaw.map (restrictN 2)
  set phiPatches := phiRaw.map (fun p => (restrictN N p.1, restrictN N p.2.1, restrictN N p.2.2))
  set actPatches := actRaw.map (fun h => h.map (restrictN (3 + N)))
  unfold checkNoB at hc
  dsimp only at hc
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  rcases hc with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdiscB, hmB⟩, hNB⟩, hmapLenB⟩, hactLenB⟩, hscaleB⟩, hmapLandB⟩, hmapNEB⟩,
      hphiCovB⟩, hphiTgtB⟩, hphiCmpB⟩, hactCovB⟩, hactTgtB⟩, hactEqB⟩, hcosOnB⟩, hcosPairB⟩,
      hcosLenB⟩, hcosFibB⟩
  have hA : fA.2 ≠ 0 := fromRatF_den_ne_zero A
  have hB : fB.2 ≠ 0 := fromRatF_den_ne_zero B
  have hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    have h := (discNZBool_iff hA hB).mp hdiscB
    rwa [value_fromRatF, value_fromRatF] at h
  have hEllQ : (shortE A B).IsElliptic := (isElliptic_shortE_iff A B).mpr hdisc
  have hEllK : (shortEF K A B).IsElliptic := isElliptic_shortEF A B hdisc
  have hEllQF : (shortEF ℚ A B).IsElliptic := isElliptic_shortEF_rat
  have hm : 1 ≤ m := of_decide_eq_true hmB
  have hmapLen : mapToC.length = N := of_decide_eq_true hmapLenB
  have hactLen : ∀ h ∈ actPatches, h.length = N := fun h hh =>
    of_decide_eq_true (List.all_eq_true.mp hactLenB h hh)
  have hEqFin : ∀ g ∈ eqs, ∃ g0, g = restrictN N g0 := by
    intro g hg; obtain ⟨g0, _, rfl⟩ := List.mem_map.mp hg; exact ⟨g0, rfl⟩
  have hPhiFin : ∀ p ∈ phiPatches, ∃ p0 : TriplePoly,
      p = (restrictN N p0.1, restrictN N p0.2.1, restrictN N p0.2.2) := by
    intro p hp; obtain ⟨p0, _, rfl⟩ := List.mem_map.mp hp; exact ⟨p0, rfl⟩
  have hActFin : ∀ h ∈ actPatches, ∀ p ∈ h, ∃ p0, p = restrictN (3 + N) p0 := by
    intro h hh p hp
    obtain ⟨h0, _, rfl⟩ := List.mem_map.mp hh
    obtain ⟨p0, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨p0, rfl⟩
  have hscale_all : ∀ g ∈ eqs, fSys (sysScaleEq N eqs g) = false := fun g hg => by
    simpa using List.all_eq_true.mp hscaleB g hg
  have hphiTgt_all : ∀ p ∈ phiPatches, fSys (sysPhiTarget fA fB N eqs p) = false := fun p hp => by
    simpa using List.all_eq_true.mp hphiTgtB p hp
  let G := (shortE A B).toAffine.Point
  let X := {z : Fin N → ℚ // (∃ i, z i ≠ 0) ∧ ∀ g ∈ eqs, MvPolynomial.aeval (extVec N z) (SystemOps.P g) = 0}
  have hX_toK : ∀ z : X, (∃ i, algebraMap ℚ K (z.1 i) ≠ 0) ∧
      ∀ g ∈ eqs, MvPolynomial.aeval (extVec N (fun i => algebraMap ℚ K (z.1 i))) (SystemOps.P g) = 0 := by
    intro z
    refine ⟨?_, fun g hg => ?_⟩
    · obtain ⟨i, hi⟩ := z.2.1
      exact ⟨i, (map_ne_zero (algebraMap ℚ K)).mpr hi⟩
    · rw [aeval_extVec_K_of_Q z.1 (hEqFin g hg), z.2.2 g hg, map_zero]
  have htr_map : ∀ (w : Fin N → ℚ) (q : TriplePoly), q ∈ phiPatches →
      evalTriple (extVec N (fun i => algebraMap ℚ K (w i))) q =
        fun j => algebraMap ℚ K (evalTriple (extVec N w) q j) := by
    intro w q hq
    obtain ⟨q0, rfl⟩ := hPhiFin q hq
    ext j; fin_cases j <;> simp only [evalTriple, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    · exact aeval_extVec_K_of_Q w ⟨q0.1, rfl⟩
    · exact aeval_extVec_K_of_Q w ⟨q0.2.1, rfl⟩
    · exact aeval_extVec_K_of_Q w ⟨q0.2.2, rfl⟩
  have hphi_ex : ∀ z : X, ∃ p ∈ phiPatches, OnE (F := ℚ) A B (evalTriple (extVec N z.1) p) := by
    intro z
    obtain ⟨hzK, hzeK⟩ := hX_toK z
    obtain ⟨p, hp, hnzK⟩ := sound_phi_cov_K hfSys hEqFin hPhiFin hphiCovB hzK hzeK
    have htgtK := sound_phi_tgt_K hfSys hEqFin hPhiFin hphiTgt_all hzK hzeK hp
    rw [htr_map z.1 p hp] at hnzK htgtK
    dsimp only at hnzK htgtK
    refine ⟨p, hp, ?_, ?_⟩
    · rcases hnzK with h | h | h
      · exact Or.inl fun hz0 => h (by rw [hz0, map_zero])
      · exact Or.inr (Or.inl fun hz0 => h (by rw [hz0, map_zero]))
      · exact Or.inr (Or.inr fun hz0 => h (by rw [hz0, map_zero]))
    · apply (algebraMap ℚ K).injective
      simpa only [map_mul, map_pow, map_add, Algebra.algebraMap_self, RingHom.id_apply] using htgtK
  let phi : X → G := fun z =>
    ofProjE (F := ℚ) (evalTriple (extVec N z.1) (Classical.choose (hphi_ex z)))
      (Classical.choose_spec (hphi_ex z)).2
  have hact_ex : ∀ (g : G) (z : X), ∃ h ∈ actPatches,
      let w : Fin N → ℚ := fun i =>
        MvPolynomial.aeval (extEZ N (toProjE (F := ℚ) g) z.1) (SystemOps.P (h.getD i.1 []))
      (∃ i, w i ≠ 0) ∧ ∀ f ∈ eqs, MvPolynomial.aeval (extVec N w) (SystemOps.P f) = 0 := by
    intro g z
    obtain ⟨hzK, hzeK⟩ := hX_toK z
    let eK : Fin 3 → K := fun j => algebraMap ℚ K (toProjE (F := ℚ) g j)
    have heK : OnE A B eK := onE_map_K (onE_toProjE (F := ℚ) g)
    obtain ⟨h, hh, i₀, hi₀⟩ := sound_act_cov_K hfSys hactLen hActFin hactCovB heK hzK hzeK
    have hez_map : ∀ (i : Fin N),
        MvPolynomial.aeval (extEZ N eK (fun j => algebraMap ℚ K (z.1 j))) (SystemOps.P (h.getD i.1 [])) =
          algebraMap ℚ K (MvPolynomial.aeval (extEZ N (toProjE (F := ℚ) g) z.1) (SystemOps.P (h.getD i.1 []))) := by
      intro i
      have hiL : i.1 < h.length := by rw [hactLen h hh]; exact i.2
      rw [List.getD_eq_getElem _ _ hiL]
      obtain ⟨p0, hp0⟩ := hActFin h hh h[i.1] (List.getElem_mem hiL)
      rw [hp0, aeval_restrictN_fin, aeval_restrictN_fin]
      have h1 : (fun k : Fin (3 + N) => extEZ N eK (fun j => algebraMap ℚ K (z.1 j)) k.1) =
          fun k : Fin (3 + N) => algebraMap ℚ K (extEZ N (toProjE (F := ℚ) g) z.1 k.1) := by
        funext k; dsimp only [extEZ, eK]; split_ifs <;> simp
      rw [h1]
      exact aeval_map_fin_K (fun k : Fin (3 + N) => extEZ N (toProjE (F := ℚ) g) z.1 k.1)
        (toFinN (3 + N) p0)
    refine ⟨h, hh, ?_, ?_⟩
    · refine ⟨i₀, ?_⟩
      intro hz0
      dsimp only at hz0
      apply hi₀
      rw [hez_map i₀, hz0, map_zero]
    · intro f hf
      have h0 := sound_act_tgt_K hfSys hEqFin hactLen hActFin hactTgtB heK hzK hzeK hh hf
      have h1 : (fun i : Fin N =>
          MvPolynomial.aeval (extEZ N eK (fun j => algebraMap ℚ K (z.1 j))) (SystemOps.P (h.getD i.1 []))) =
          fun i : Fin N => algebraMap ℚ K
            (MvPolynomial.aeval (extEZ N (toProjE (F := ℚ) g) z.1) (SystemOps.P (h.getD i.1 []))) :=
        funext hez_map
      rw [h1, aeval_extVec_K_of_Q
        (fun i : Fin N => MvPolynomial.aeval (extEZ N (toProjE (F := ℚ) g) z.1) (SystemOps.P (h.getD i.1 [])))
        (hEqFin f hf)] at h0
      exact (algebraMap ℚ K).injective (by simpa using h0)
  let act : G → X → X := fun g z =>
    let h := Classical.choose (hact_ex g z)
    ⟨fun i => MvPolynomial.aeval (extEZ N (toProjE (F := ℚ) g) z.1) (SystemOps.P (h.getD i.1 [])),
      (Classical.choose_spec (hact_ex g z)).2⟩
  have hact_equiv : ∀ (g : G) (z : X), phi (act g z) = phi z + m • g := by
    intro g z
    apply mapPt_injective
    rw [mapPt_add hdisc, mapPt_nsmul hdisc]
    set p₁ := Classical.choose (hphi_ex z)
    have hp₁_mem : p₁ ∈ phiPatches := (Classical.choose_spec (hphi_ex z)).1
    have hp₁_on : OnE (F := ℚ) A B (evalTriple (extVec N z.1) p₁) := (Classical.choose_spec (hphi_ex z)).2
    set h := Classical.choose (hact_ex g z)
    have hh_mem : h ∈ actPatches := (Classical.choose_spec (hact_ex g z)).1
    set p₂ := Classical.choose (hphi_ex (act g z))
    have hp₂_mem : p₂ ∈ phiPatches := (Classical.choose_spec (hphi_ex (act g z))).1
    have hp₂_on : OnE (F := ℚ) A B (evalTriple (extVec N (act g z).1) p₂) :=
      (Classical.choose_spec (hphi_ex (act g z))).2
    obtain ⟨hzK, hzeK⟩ := hX_toK z
    let eK : Fin 3 → K := fun j => algebraMap ℚ K (toProjE (F := ℚ) g j)
    have heK : OnE A B eK := onE_map_K (onE_toProjE (F := ℚ) g)
    have hact_map : (fun i : Fin N =>
        MvPolynomial.aeval (extEZ N eK (fun j => algebraMap ℚ K (z.1 j))) (SystemOps.P (h.getD i.1 []))) =
        fun i : Fin N => algebraMap ℚ K ((act g z).1 i) := by
      funext i
      have hiL : i.1 < h.length := by rw [hactLen h hh_mem]; exact i.2
      rw [List.getD_eq_getElem _ _ hiL]
      obtain ⟨q0, hq0⟩ := hActFin h hh_mem h[i.1] (List.getElem_mem hiL)
      change MvPolynomial.aeval _ (SystemOps.P h[i.1]) =
        algebraMap ℚ K (MvPolynomial.aeval _ (SystemOps.P (h.getD i.1 [])))
      rw [List.getD_eq_getElem _ _ hiL, hq0, aeval_restrictN_fin, aeval_restrictN_fin]
      have h1 : (fun k : Fin (3 + N) => extEZ N eK (fun j => algebraMap ℚ K (z.1 j)) k.1) =
          fun k : Fin (3 + N) => algebraMap ℚ K (extEZ N (toProjE (F := ℚ) g) z.1 k.1) := by
        funext k; dsimp only [extEZ, eK]; split_ifs <;> simp
      rw [h1]
      exact aeval_map_fin_K _ (toFinN (3 + N) q0)
    have hp₁_K : evalTriple (extVec N (fun i => algebraMap ℚ K (z.1 i))) p₁ =
        fun j => algebraMap ℚ K (evalTriple (extVec N z.1) p₁ j) := htr_map z.1 p₁ hp₁_mem
    have hp₂_K : evalTriple (extVec N (fun i : Fin N =>
        MvPolynomial.aeval (extEZ N eK (fun j => algebraMap ℚ K (z.1 j))) (SystemOps.P (h.getD i.1 [])))) p₂ =
        fun j => algebraMap ℚ K (evalTriple (extVec N (act g z).1) p₂ j) := by
      rw [hact_map]
      exact htr_map (act g z).1 p₂ hp₂_mem
    have hp₁_onK : OnE A B (evalTriple (extVec N (fun i => algebraMap ℚ K (z.1 i))) p₁) :=
      hp₁_K.symm ▸ onE_map_K hp₁_on
    have hp₂_onK : OnE A B (evalTriple (extVec N (fun i : Fin N =>
        MvPolynomial.aeval (extEZ N eK (fun j => algebraMap ℚ K (z.1 j))) (SystemOps.P (h.getD i.1 [])))) p₂) :=
      hp₂_K.symm ▸ onE_map_K hp₂_on
    have hhz_nzK : ∃ i : Fin N,
        MvPolynomial.aeval (extEZ N eK (fun j => algebraMap ℚ K (z.1 j))) (SystemOps.P (h.getD i.1 [])) ≠ 0 := by
      obtain ⟨i, hi⟩ := (act g z).2.1
      refine ⟨i, ?_⟩
      have hmi := congrFun hact_map i
      rw [hmi]
      exact (map_ne_zero (algebraMap ℚ K)).mpr hi
    have heqK := sound_act_equiv_K hfSys hdisc hm hPhiFin hactLen hActFin hactEqB
      hp₁_mem hh_mem hp₂_mem heK hzK hzeK hp₁_onK hhz_nzK hp₂_onK
    change mapPt (ofProjE (evalTriple (extVec N (act g z).1) p₂) hp₂_on) =
      mapPt (ofProjE (evalTriple (extVec N z.1) p₁) hp₁_on) + m • mapPt g
    rw [mapPt_ofProjE hp₂_on, mapPt_ofProjE hp₁_on]
    rw [ofProjE_congr hp₂_K hp₂_onK (onE_map_K hp₂_on),
      ofProjE_congr hp₁_K hp₁_onK (onE_map_K hp₁_on)] at heqK
    exact heqK
  have hm_fin : Module.Finite ℤ G := fieldMordellWeil_rat (shortE A B)
  let mh := nsmulAddMonoidHom (α := G) m
  obtain ⟨hfinQ, hcardQ⟩ := Conjectures.CenterManuscripts.MordellWeilIndex G m (by omega)
  let _ : Fintype (G ⧸ mh.range) := Fintype.ofFinite (G ⧸ mh.range)
  have hcosOn : ∀ pc ∈ cosetReps, onCurve A B pc.1 = true := fun pc hpc =>
    List.all_eq_true.mp hcosOnB pc hpc
  let toPt : Option (ℚ × ℚ) → G := fun p => if h : onCurve A B p = true then ofOpt A B p h else 0
  have htoOpt_toPt : ∀ p, onCurve A B p = true → toOpt (toPt p) = p := fun p hp => by
    simp only [toPt, dite_eq_left hp]
    exact toOpt_ofOpt A B p hp
  let Lpts : List G := (cosetReps.map Prod.fst).map toPt
  let S : Finset G := Lpts.toFinset
  have hLpair : (cosetReps.map Prod.fst).Pairwise (fun p q => sameCosetBool A B m p q = false) := by
    have h := (pairwiseBool_eq_true_iff _ _).mp hcosPairB
    exact h.imp fun {a b} hab => by simpa using hab
  have hQnodup : (Lpts.map (QuotientAddGroup.mk : G → G ⧸ mh.range)).Nodup := by
    rw [List.Nodup, List.map_map, List.map_map, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp hLpair)
    intro a b ha hb hsc hq
    have hoa : onCurve A B a.1 = true := hcosOn a ha
    have hob : onCurve A B b.1 = true := hcosOn b hb
    have hrel : -(toPt a.1) + toPt b.1 ∈ mh.range := QuotientAddGroup.eq.mp hq
    obtain ⟨w, hw⟩ := AddMonoidHom.mem_range.mp hrel
    have hdiff : m • (-w) = toPt a.1 - toPt b.1 := by
      have hneg : m • (-w) = -(m • w) := map_neg (nsmulAddMonoidHom (α := G) m) w
      simp only [mh, nsmulAddMonoidHom_apply] at hw
      rw [hneg, hw]; abel
    have htrue : sameCosetBool A B m a.1 b.1 = true := by
      rw [← htoOpt_toPt a.1 hoa, ← htoOpt_toPt b.1 hob]
      exact (sameCosetBool_iff A B hm (toPt a.1) (toPt b.1)).mpr ⟨-w, hdiff⟩
    rw [htrue] at hsc
    cases hsc
  have hQuniv : (Lpts.map (QuotientAddGroup.mk : G → G ⧸ mh.range)).toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hQnodup, List.length_map, List.length_map, List.length_map]
    have hr_eq : r (0, 0, 0, A, B) = Module.finrank ℤ G := @hr (0, 0, 0, A, B) hEllQ
    rw [of_decide_eq_true hcosLenB, hr_eq, ← card_mTorsion_eq_length A B hm, ← hcardQ,
      Nat.card_eq_fintype_card]
  have hcovS : ∀ y : G, ∃ t ∈ S, ∃ w : G, y - t = m • w := by
    intro y
    have hmem : (QuotientAddGroup.mk y : G ⧸ mh.range) ∈
        (Lpts.map (QuotientAddGroup.mk : G → G ⧸ mh.range)).toFinset := by
      rw [hQuniv]; exact Finset.mem_univ _
    rw [List.mem_toFinset, List.mem_map] at hmem
    obtain ⟨t, ht, hqt⟩ := hmem
    have hrel : -t + y ∈ mh.range := QuotientAddGroup.eq.mp hqt
    obtain ⟨w, hw⟩ := AddMonoidHom.mem_range.mp hrel
    refine ⟨t, List.mem_toFinset.mpr ht, w, ?_⟩
    simp only [mh, nsmulAddMonoidHom_apply] at hw
    rw [hw]; abel
  have hno_fiber : ∀ t ∈ S, ¬ ∃ z : X, phi z = t := by
    rintro t ht ⟨z, hzt⟩
    have htL : t ∈ Lpts := List.mem_toFinset.mp ht
    obtain ⟨p, hpL, rfl⟩ := List.mem_map.mp htL
    obtain ⟨pc, hpc, rfl⟩ := List.mem_map.mp hpL
    have hpc_on : onCurve A B pc.1 = true := hcosOn pc hpc
    have htoOpt_t : toOpt (toPt pc.1) = pc.1 := htoOpt_toPt pc.1 hpc_on
    obtain ⟨k, hk⟩ := z.2.1
    let z' : Fin N → ℚ := (z.1 k)⁻¹ • z.1
    have hz'_k : z' k = 1 := by simp [z', inv_mul_cancel₀ hk]
    have hz'_eqs : ∀ g ∈ eqs, MvPolynomial.aeval (extVec N z') (SystemOps.P g) = 0 := by
      intro g hg
      obtain ⟨hzK, hzeK⟩ := hX_toK z
      have h0 := sound_scale_K hfSys hEqFin hscale_all
        ((map_ne_zero (algebraMap ℚ K)).mpr (inv_ne_zero hk)) hzK hzeK hg
      have hsm : (algebraMap ℚ K (z.1 k)⁻¹ • fun i => algebraMap ℚ K (z.1 i)) =
          fun i => algebraMap ℚ K (z' i) := by
        funext i; simp [z', map_mul]
      rw [hsm, aeval_extVec_K_of_Q z' (hEqFin g hg)] at h0
      exact (algebraMap ℚ K).injective (by simpa using h0)
    have hz'_phi : ∀ α ∈ phiPatches,
        SameProj3 (evalTriple (extVec N z') α) (evalTriple (extVec N z') (optToTripleF pc.1)) := by
      intro α hα
      obtain ⟨hzK, hzeK⟩ := hX_toK z
      set p₁ := Classical.choose (hphi_ex z)
      have hp₁_mem : p₁ ∈ phiPatches := (Classical.choose_spec (hphi_ex z)).1
      have hp₁_on : OnE (F := ℚ) A B (evalTriple (extVec N z.1) p₁) := (Classical.choose_spec (hphi_ex z)).2
      have hspK := sound_phi_cmp_K hfSys hEqFin hPhiFin hphiCmpB
        ((map_ne_zero (algebraMap ℚ K)).mpr (inv_ne_zero hk)) hzK hzeK hp₁_mem hα
      have hsm : (algebraMap ℚ K (z.1 k)⁻¹ • fun i => algebraMap ℚ K (z.1 i)) =
          fun i => algebraMap ℚ K (z' i) := by
        funext i; simp [z', map_mul]
      rw [hsm] at hspK
      rw [htr_map z.1 p₁ hp₁_mem, htr_map z' α hα, sameProj3_map_K_iff] at hspK
      have htp : SameProj3 (evalTriple (extVec N z.1) p₁) (toProjE (F := ℚ) (toPt pc.1)) := by
        have h1 : toProjE (F := ℚ) (toPt pc.1) = toProjE (F := ℚ) (phi z) := by rw [hzt]
        rw [h1]
        exact sameProj3_symm (sameProj3_toProjE_ofProjE hp₁_on)
      have hopt : evalTriple (extVec N z') (optToTripleF pc.1) = toProjE (F := ℚ) (toPt pc.1) := by
        conv_lhs => rw [← htoOpt_t]
        exact evalTriple_optToTripleF_rat (extVec N z') (toPt pc.1)
      rw [hopt]
      exact sameProj3_trans_left hp₁_on.1 hspK htp
    have hz'_sysFib : ∀ e ∈ sysFiber eqs phiPatches pc.1 k.1,
        MvPolynomial.aeval (extVec N z') (SystemOps.P e) = 0 := by
      intro e he
      rcases List.mem_append.mp he with he1 | he2
      · rcases List.mem_append.mp he1 with he11 | he12
        · exact hz'_eqs e he11
        · rw [List.mem_singleton.mp he12]
          simp [P_subP, P_varP, SystemOps.oneP, extVec_lt, hz'_k]
      · obtain ⟨α, hα, heα⟩ := List.mem_flatMap.mp he2
        exact (all_sameProj3Polys_iff (extVec N z') α (optToTripleF pc.1)).mpr (hz'_phi α hα) e heα
    unfold checkCosetFibersAll at hcosFibB
    have hfib_ok := List.all_eq_true.mp hcosFibB pc hpc
    rw [Bool.and_eq_true] at hfib_ok
    have hchk := List.all_eq_true.mp hfib_ok.2 k.1 (List.mem_range.mpr k.2)
    set hs := pc.2.getD k.1 []
    set sysFib := sysFiber eqs phiPatches pc.1 k.1
    unfold checkFiberEmpty at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨hhsLenB, hhsNZB⟩, hhsBoxB⟩, hhsRatB⟩
    have hhsLen : hs.length = N := of_decide_eq_true hhsLenB
    have hz'_in_roots : ∀ j : Fin N,
        rawCode (z' j) ∈ xRootCodesF (denseToFracList (hs.getD j.1 [])) := by
      intro j
      have hjL : j.1 < hs.length := hhsLen.symm ▸ j.2
      have hdnz : denseNonZero (hs.getD j.1 []) = true := by
        rw [List.getD_eq_getElem _ _ hjL]
        exact List.all_eq_true.mp hhsNZB _ (List.getElem_mem hjL)
      have hpne : toPolyF (denseToFracList (hs.getD j.1 [])) ≠ 0 := (denseNonZero_iff _).mp hdnz
      refine (mem_xRootCodesF_iff (allDenNZ_denseToFracList _) hpne (rawCode (z' j))).mpr
        ⟨rawCode_valid (z' j), ?_⟩
      rw [outcomeQ_rawCode]
      by_contra hne
      have hf_false : fSys (sysFib ++
          [subP (mulP (varP N) (denseToSys j.1 (hs.getD j.1 []))) SystemOps.one]) = false := by
        have h := List.all_eq_true.mp hhsBoxB j.1 (List.mem_range.mpr j.2)
        simpa using h
      let xK : ℕ → K := fun i =>
        if h1 : i < N then algebraMap ℚ K (z' ⟨i, h1⟩)
        else if i = N then algebraMap ℚ K ((toPolyF (denseToFracList (hs.getD j.1 []))).eval (z' j))⁻¹
        else 0
      have hsol : fSys (sysFib ++
          [subP (mulP (varP N) (denseToSys j.1 (hs.getD j.1 []))) SystemOps.one]) = true := by
        refine (hfSys _).mpr ⟨xK, fun e he => ?_⟩
        rcases List.mem_append.mp he with he1 | he2
        · have he_dep : ∀ y : ℕ → K, (∀ i < N, y i = algebraMap ℚ K (extVec N z' i)) →
              MvPolynomial.aeval y (SystemOps.P e) =
                algebraMap ℚ K (MvPolynomial.aeval (extVec N z') (SystemOps.P e)) := by
            intro y hy
            have hy_ext : ∀ (q : Poly), (∃ q0, q = restrictN N q0) →
                MvPolynomial.aeval y (SystemOps.P q) =
                  algebraMap ℚ K (MvPolynomial.aeval (extVec N z') (SystemOps.P q)) := by
              rintro q ⟨q0, rfl⟩
              rw [aeval_restrictN_fin, aeval_restrictN_fin]
              have h1 : (fun i : Fin N => y i.1) = fun i : Fin N => algebraMap ℚ K (z' i) := by
                funext i; rw [hy i.1 i.2, extVec_lt]
              have h2 : (fun i : Fin N => extVec N z' i.1) = z' := funext fun i => extVec_lt z' i
              rw [h1, h2]
              exact aeval_map_fin_K z' (toFinN N q0)
            rcases List.mem_append.mp he1 with he11 | he12
            · rcases List.mem_append.mp he11 with he111 | he112
              · exact hy_ext e (hEqFin e he111)
              · rw [List.mem_singleton.mp he112]
                simp only [P_subP, P_varP, SystemOps.oneP, map_sub, map_one, MvPolynomial.aeval_X]
                rw [hy k.1 k.2]
            · obtain ⟨α, hα, heα⟩ := List.mem_flatMap.mp he12
              obtain ⟨α0, rfl⟩ := hPhiFin α hα
              have ha0 := hy_ext _ ⟨α0.1, rfl⟩
              have ha1 := hy_ext _ ⟨α0.2.1, rfl⟩
              have ha2 := hy_ext _ ⟨α0.2.2, rfl⟩
              have ho_eq : evalTriple y (optToTripleF pc.1) =
                  fun r => algebraMap ℚ K (evalTriple (extVec N z') (optToTripleF pc.1) r) := by
                rw [evalTriple_optToTripleF, ← htoOpt_t, optToProjK_toOpt,
                  evalTriple_optToTripleF_rat]
              have hb0 := congrFun ho_eq 0
              have hb1 := congrFun ho_eq 1
              have hb2 := congrFun ho_eq 2
              simp only [evalTriple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.tail_cons, Matrix.head_cons] at hb0 hb1 hb2
              simp only [sameProj3Polys, List.mem_cons, List.not_mem_nil, or_false] at heα
              rcases heα with rfl | rfl | rfl <;>
                simp only [P_subP, P_mulP, map_sub, map_mul, ha0, ha1, ha2, hb0, hb1, hb2]
          rw [he_dep xK (fun i hi => by simp [xK, extVec, hi]), hz'_sysFib e he1, map_zero]
        · rw [List.mem_singleton.mp he2]
          simp only [P_subP, P_mulP, P_varP, SystemOps.oneP, map_sub, map_mul, map_one,
            MvPolynomial.aeval_X, aeval_denseToSys, sub_eq_zero]
          have hxN : xK N = algebraMap ℚ K ((toPolyF (denseToFracList (hs.getD j.1 []))).eval (z' j))⁻¹ := by
            simp [xK]
          have hxj : xK j.1 = algebraMap ℚ K (z' j) := by simp [xK, j.2]
          rw [hxN, hxj, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def,
            show algebraMap ℚ ℚ = RingHom.id ℚ from rfl, Polynomial.eval₂_id, ← map_mul,
            inv_mul_cancel₀ hne, map_one]
      rw [hsol] at hf_false
      cases hf_false
    let v : List ℕ := List.ofFn (fun j : Fin N => rawCode (z' j))
    have hv_mem : v ∈ listProd (hs.map (fun h => xRootCodesF (denseToFracList h))) := by
      refine (mem_listProd_iff _ v).mpr ⟨by simp [v, hhsLen], fun i hi => ?_⟩
      have hiN : i < N := by simpa [hhsLen] using hi
      simp only [v, List.getElem_ofFn, List.getElem_map]
      have h1 := hz'_in_roots ⟨i, hiN⟩
      rwa [List.getD_eq_getElem _ _ (hhsLen.symm ▸ hiN)] at h1
    have hany := List.all_eq_true.mp hhsRatB v hv_mem
    obtain ⟨e, he_mem, he_nz⟩ := List.any_eq_true.mp hany
    have hvf_den : AllDenNZ (v.map fromCode) := by
      intro f hf
      obtain ⟨k0, hk0, rfl⟩ := List.mem_map.mp hf
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hk0
      exact fromCode_den_ne_zero (rawCode_valid (z' j))
    obtain ⟨hev_den, hev_val⟩ := evalSysF_spec hvf_den e
    have hv_ext : (fun i : ℕ => value ((v.map fromCode).getD i zero)) = extVec N z' := by
      funext i
      dsimp only [extVec]
      by_cases hi : i < N
      · rw [dite_eq_left hi, List.getD_eq_getElem _ _ (by simp [v, hi]), List.getElem_map,
          List.getElem_ofFn, value_fromCode_rawCode]
      · rw [dite_eq_right hi, List.getD_eq_default _ _ (by simp [v]; omega), value_zero]
    rw [hv_ext, hz'_sysFib e he_mem] at hev_val
    have hfz : fracZero (evalSysF (v.map fromCode) e) := (fracZero_iff _ hev_den).mpr hev_val
    simp [hfz] at he_nz
  have hX_empty : ¬ Nonempty X := by
    have hft := (Conjectures.CenterManuscripts.FieldTorsorWitness G X m act phi S
      hact_equiv hcovS (fun _ => none) (fun t ht => ⟨⟨fun _ => hno_fiber t ht, fun _ => rfl⟩,
        fun _ h => by cases h⟩)).1
    intro hne
    obtain ⟨t, _, ht⟩ := hft.mp hne
    simp at ht
  obtain ⟨xDom, hxDom⟩ := (hfSys _).mp hmapNEB
  have hDomQ : MvPolynomial.aeval ![xDom 0, xDom 1] (q l) = 0 := by
    have h := hxDom _ List.mem_cons_self
    rwa [aeval_tToSys_q] at h
  obtain ⟨i₀, hi₀⟩ := nonzeroEq_imp_exists_ne_zero
    (hxDom _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hi₀N : i₀.1 < N := hmapLen ▸ i₀.2
  have hmap_fin : ∀ j : Fin N, ∃ p0, mapToC[j.1]'(hmapLen.symm ▸ j.2) = restrictN 2 p0 := by
    intro j
    have hmem : mapToC[j.1]'(hmapLen.symm ▸ j.2) ∈ mapToC := List.getElem_mem _
    obtain ⟨p0, _, hp0⟩ := List.mem_map.mp hmem
    exact ⟨p0, hp0.symm⟩
  obtain ⟨p0, hp0⟩ := hmap_fin ⟨i₀.1, hi₀N⟩
  have hnd : ¬ q l ∣ toPlane2 p0 := by
    rintro ⟨r0, hr0⟩
    apply hi₀
    rw [hp0, aeval_restrictN_two, hr0, map_mul, hDomQ, zero_mul]
  have hfin_bad : {u : ℚ × ℚ | MvPolynomial.eval ![u.1, u.2] (q l) = 0 ∧
      MvPolynomial.eval ![u.1, u.2] (toPlane2 p0) = 0}.Finite :=
    finite_of_irred_not_dvd (rational_irred ha) hnd
  refine hfin_bad.subset ?_
  rintro ⟨u, v⟩ huv
  have hql : MvPolynomial.eval ![u, v] (q l) = 0 := by
    rw [q, MvPolynomial.eval_map]
    exact huv
  refine ⟨hql, ?_⟩
  by_contra hne0
  let zQ : Fin N → ℚ := fun j =>
    MvPolynomial.aeval (fun k => if k = 0 then u else if k = 1 then v else 0)
      (SystemOps.P (mapToC.getD j.1 []))
  have hzQ_ne : zQ ⟨i₀.1, hi₀N⟩ ≠ 0 := by
    dsimp only [zQ]
    rw [List.getD_eq_getElem _ _ (hmapLen.symm ▸ hi₀N), hp0, aeval_restrictN_two]
    simpa [MvPolynomial.aeval_eq_eval] using hne0
  have hzQ_eqs : ∀ g ∈ eqs, MvPolynomial.aeval (extVec N zQ) (SystemOps.P g) = 0 := by
    intro g hg
    by_contra hgne
    have hf_false : fSys (sysMapLands pl mapToC g) = false := by
      have h := List.all_eq_true.mp hmapLandB g hg
      simpa using h
    let xK : ℕ → K := fun k =>
      if k = 0 then algebraMap ℚ K u
      else if k = 1 then algebraMap ℚ K v
      else if k = 2 then algebraMap ℚ K (MvPolynomial.aeval (extVec N zQ) (SystemOps.P g))⁻¹
      else 0
    have hsol : fSys (sysMapLands pl mapToC g) = true := by
      refine (hfSys _).mpr ⟨xK, fun e he => ?_⟩
      simp only [sysMapLands, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · rw [aeval_tToSys_q]
        simp only [xK, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
        rw [aeval_map_rat_K, hql, map_zero]
      · simp only [P_subP, P_mulP, P_varP, SystemOps.oneP, map_sub, map_mul, map_one,
          MvPolynomial.aeval_X, sub_eq_zero]
        have hsubK : MvPolynomial.aeval xK (SystemOps.P (SystemOps.subAll mapToC g)) =
            algebraMap ℚ K (MvPolynomial.aeval (extVec N zQ) (SystemOps.P g)) := by
          obtain ⟨g0, rfl⟩ := hEqFin g hg
          rw [SystemOps.substEq, MvPolynomial.comp_aeval_apply, aeval_restrictN_fin, aeval_restrictN_fin]
          have hfn : (fun j : Fin N => MvPolynomial.aeval xK (SystemOps.P (mapToC.getD j.1 []))) =
              fun j : Fin N => algebraMap ℚ K (extVec N zQ j.1) := by
            funext j
            rw [extVec_lt]
            obtain ⟨q0, hq0⟩ := hmap_fin j
            dsimp only [zQ]
            rw [List.getD_eq_getElem _ _ (hmapLen.symm ▸ j.2), hq0, aeval_restrictN_two,
              aeval_restrictN_two]
            simp only [xK, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, MvPolynomial.aeval_eq_eval]
            exact aeval_map_rat_K u v (toPlane2 q0)
          rw [hfn]
          exact aeval_map_fin_K (fun j : Fin N => extVec N zQ j.1) (toFinN N g0)
        have hx2 : xK 2 = algebraMap ℚ K (MvPolynomial.aeval (extVec N zQ) (SystemOps.P g))⁻¹ := by
          simp [xK]
        rw [hx2, hsubK, ← map_mul, inv_mul_cancel₀ hgne, map_one]
    rw [hsol] at hf_false
    cases hf_false
  exact hX_empty ⟨⟨zQ, ⟨⟨i₀.1, hi₀N⟩, hzQ_ne⟩, hzQ_eqs⟩⟩

end Conjectures.CenterManuscripts.PlaneInfinityDetector.GenusOneInfinityDecision
