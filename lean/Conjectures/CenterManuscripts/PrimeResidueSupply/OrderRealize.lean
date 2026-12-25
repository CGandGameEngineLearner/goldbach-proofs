import Mathlib
import Conjectures.CenterManuscripts.PrimeResidueSupply.OrderEncoding

/-!
# OrderRealize

Bridge between the flat integer encoding `Req` (from `OrderEncoding`) and
genuine number field orders `(K, O, m, a)`:
- `detFlat_eq_matrix_det`: `detFlat n M` equals `Matrix.det`.
- `req_realize`: every valid `Req` comes from a genuine `(K, O, m, a)`.
- `exists_req_of_order`: every `(K, O, m, a)` has a valid `Req`.
-/

namespace PrimeResidueSupply

open Polynomial

noncomputable section

/-! ## Section 1: Basic Combinatorial & Determinant Bridges -/

lemma sumRangeZ_eq_fin_sum (n : ℕ) (f : ℕ → ℤ) :
    sumRangeZ n f = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRangeZ, List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    exact congrArg (· + f k) ih

lemma allRangeB_eq_true_iff (n : ℕ) (f : ℕ → Bool) :
    allRangeB n f = true ↔ ∀ i < n, f i = true := by
  simp [allRangeB, List.all_eq_true, List.mem_range]

private lemma finsupp_finset_sum_apply {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → β →₀ M) (b : β) :
    (∑ i ∈ s, f i) b = ∑ i ∈ s, f i b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma poly_finset_sum_coeff {α R : Type*} [Semiring R]
    (s : Finset α) (f : α → Polynomial R) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma neg_one_pow_eq_bodd (j : ℕ) :
    (-1 : ℤ) ^ j = if Nat.bodd j then (-1 : ℤ) else 1 := by
  induction j with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ih, Nat.bodd_succ]
    cases Nat.bodd k <;> decide

lemma detFlat_eq_matrix_det (n : ℕ) (M : List ℤ) :
    detFlat n M = Matrix.det (Matrix.of fun i j : Fin n => flatMat n M i.val j.val) := by
  induction n generalizing M with
  | zero =>
    simp [detFlat]
  | succ k ih =>
    rw [Matrix.det_succ_row_zero, detFlat, sumRangeZ_eq_fin_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h0 : Matrix.of (fun i c : Fin (k + 1) => flatMat (k + 1) M i.val c.val) 0 j =
        listGetZ M j.val := by
      simp [flatMat]
    have hsub : (Matrix.of fun i c : Fin (k + 1) => flatMat (k + 1) M i.val c.val).submatrix
        Fin.succ j.succAbove =
        Matrix.of (fun i c : Fin k => flatMat k (minorFlat k M j.val) i.val c.val) := by
      ext i c
      simp only [Matrix.submatrix_apply, Matrix.of_apply, flatMat, minorFlat, listGetZ]
      have hk_pos : 0 < k := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 i)
      have hidx_lt : i.val * k + c.val < k * k := by
        calc i.val * k + c.val < i.val * k + k := Nat.add_lt_add_left c.isLt _
          _ = (i.val + 1) * k := by ring
          _ ≤ k * k := Nat.mul_le_mul_right k i.isLt
      conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hidx_lt)]
      simp only [Option.getD_some, List.getElem_map, List.getElem_range]
      have hdiv : (i.val * k + c.val) / k = i.val := by
        rw [Nat.add_div_of_dvd_right (dvd_mul_left k i.val), Nat.mul_div_cancel _ hk_pos,
          Nat.div_eq_of_lt c.isLt, add_zero]
      have hmod : HMod.hMod (i.val * k + c.val) k = c.val := by
        rw [show HMod.hMod (i.val * k + c.val) k = HMod.hMod c.val k from Nat.mul_add_mod_self_right ..]
        exact Nat.mod_eq_of_lt c.isLt
      rw [hdiv, hmod]
      congr 1
      have hcol : (j.succAbove c).val = if c.val < j.val then c.val else c.val + 1 := by
        unfold Fin.succAbove
        by_cases h : c.val < j.val
        · have h' : c.castSucc < j := h
          simp [h, h']
        · have h' : ¬ c.castSucc < j := h
          simp [h, h']
      rw [hcol]
      simp [Fin.succ]
    rw [h0, hsub, ← ih (minorFlat k M j.val), neg_one_pow_eq_bodd]

private lemma list_getLastD_eq_getD (l : List ℤ) :
    l.getLastD 0 = l.getD (l.length - 1) 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      have h1 : (a :: b :: t').getLastD 0 = (b :: t').getLastD 0 := by
        simp [List.getLastD]
      rw [h1, ih]
      simp [List.getD_eq_getElem?_getD]

private lemma qp_natDegree_of_getLastD (l : List ℤ) (hl : l.getLastD 0 ≠ 0) :
    (IntegralTest.qp l).natDegree = l.length - 1 := by
  have hne : l ≠ [] := fun h => hl (by simp [h])
  have hdegZ : (IntegralTest.zp l).natDegree = l.length - 1 := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro d hd
      rw [IntegralTest.coeffZ, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega)]
      rfl
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [IntegralTest.coeffZ, ← list_getLastD_eq_getD l]
      exact hl
  unfold IntegralTest.qp
  rw [Polynomial.natDegree_map_eq_of_injective (show Function.Injective (algebraMap ℤ ℚ) from Int.cast_injective)]
  exact hdegZ

private lemma coeff_zp_mul_eq (p q : List ℤ) (d : ℕ) :
    ((IntegralTest.zp p * IntegralTest.zp q).coeff d) =
      sumRangeZ (d + 1) (fun t => listGetZ p t * listGetZ q (d - t)) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (IntegralTest.zp p).coeff i * (IntegralTest.zp q).coeff j) d]
  rw [← Fin.sum_univ_eq_sum_range, sumRangeZ_eq_fin_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [IntegralTest.coeffZ, IntegralTest.coeffZ]
  rfl

private lemma norm_eq_reqNorm_of_basis {K : Type} [Field K] [NumberField K]
    (n : ℕ) (e : Module.Basis (Fin n) ℚ K)
    (T : List ℤ) (hmul : ∀ i j : Fin n, e i * e j = ∑ k : Fin n, (flatTen n T i.val j.val k.val : ℚ) • e k)
    (v : List ℤ) :
    Algebra.norm ℚ (∑ i : Fin n, (listGetZ v i.val : ℚ) • e i) =
      (detFlat n (leftMulFlat n T v) : ℚ) := by
  rw [Algebra.norm_apply, ← LinearMap.det_toMatrix e]
  have hmat : LinearMap.toMatrix e e (Algebra.lmul ℚ K (∑ i : Fin n, (listGetZ v i.val : ℚ) • e i)) =
      (Matrix.of fun k j : Fin n => flatMat n (leftMulFlat n T v) k.val j.val).map (Int.castRingHom ℚ) := by
    ext k j
    simp only [LinearMap.toMatrix_apply, Matrix.map_apply, Matrix.of_apply, Int.coe_castRingHom]
    change e.repr ((∑ i : Fin n, (listGetZ v i.val : ℚ) • e i) * e j) k = _
    rw [Finset.sum_mul]
    have hsum : (∑ i : Fin n, ((listGetZ v i.val : ℚ) • e i) * e j) =
        ∑ r : Fin n, (∑ i : Fin n, (listGetZ v i.val : ℚ) * (flatTen n T i.val j.val r.val : ℚ)) • e r := by
      calc ∑ i : Fin n, ((listGetZ v i.val : ℚ) • e i) * e j
          = ∑ i : Fin n, (listGetZ v i.val : ℚ) • (e i * e j) := by
            refine Finset.sum_congr rfl fun i _ => ?_; rw [smul_mul_assoc]
        _ = ∑ i : Fin n, (listGetZ v i.val : ℚ) • ∑ r : Fin n, (flatTen n T i.val j.val r.val : ℚ) • e r := by
            refine Finset.sum_congr rfl fun i _ => by rw [hmul]
        _ = ∑ i : Fin n, ∑ r : Fin n, ((listGetZ v i.val : ℚ) * (flatTen n T i.val j.val r.val : ℚ)) • e r := by
            refine Finset.sum_congr rfl fun i _ => by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun r _ => by rw [smul_smul]
        _ = ∑ r : Fin n, (∑ i : Fin n, (listGetZ v i.val : ℚ) * (flatTen n T i.val j.val r.val : ℚ)) • e r := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_smul]
    rw [hsum, map_sum, finsupp_finset_sum_apply]
    simp only [map_smul, e.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 k)
    have hidx : k.val * n + j.val < n * n := by
      calc k.val * n + j.val < k.val * n + n := Nat.add_lt_add_left j.isLt _
        _ = (k.val + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n k.isLt
    unfold flatMat leftMulFlat listGetZ
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hidx)]
    simp only [Option.getD_some, List.getElem_map, List.getElem_range]
    have hdiv : (k.val * n + j.val) / n = k.val := by
      rw [Nat.add_div_of_dvd_right (dvd_mul_left n k.val), Nat.mul_div_cancel _ hn_pos,
        Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : HMod.hMod (k.val * n + j.val) n = j.val := by
      rw [show HMod.hMod (k.val * n + j.val) n = HMod.hMod j.val n from Nat.mul_add_mod_self_right ..]
      exact Nat.mod_eq_of_lt j.isLt
    rw [hdiv, hmod, sumRangeZ_eq_fin_sum]
    push_cast
    rfl
  rw [hmat, detFlat_eq_matrix_det]
  exact (RingHom.map_det (Int.castRingHom ℚ) _).symm

/-! ## Section 2: Soundness (`req_realize`) -/

theorem req_realize (r : Req) (hr : validReq r) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (O : Subalgebra ℤ K) (a : K),
      Module.Finite ℤ O ∧
      (∀ x : K, ∃ d : ℕ, 0 < d ∧ (d : K) * x ∈ O) ∧
      0 < reqM r ∧
      a ∈ O ∧
      (∃ u ∈ O, ∃ z ∈ O, a * u = 1 + (reqM r : K) * z) ∧
      Algebra.norm ℚ a = (reqNorm r [] : ℚ) ∧
      (∀ z ∈ O, ∃ zVec : List ℤ, Algebra.norm ℚ (a + (reqM r : K) * z) = (reqNorm r zVec : ℚ)) := by
  obtain ⟨hirr, hchk⟩ := hr
  simp only [checkArith, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn_pos, hlast⟩, hD_pos⟩, hDinv_pos⟩, hC_pos⟩, hm_pos⟩, hBBinv⟩, honeB⟩, hmulQ⟩, hau⟩
  set fCoeffs := reqFCoeffs r
  set n := reqDeg r
  set f : Polynomial ℚ := IntegralTest.qp fCoeffs
  have hf_deg : f.natDegree = n := qp_natDegree_of_getLastD fCoeffs hlast
  haveI : Fact (Irreducible f) := ⟨hirr⟩
  let K := AdjoinRoot f
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  haveI : FiniteDimensional ℚ K := Module.Finite.of_basis pb.basis
  haveI : NumberField K := NumberField.of_module_finite ℚ K
  have hpb_dim : pb.dim = n := by simpa [pb, AdjoinRoot.powerBasis_dim] using hf_deg
  let pBasis : Module.Basis (Fin n) ℚ K := pb.basis.reindex (finCongr hpb_dim)
  have hpBasis_apply : ∀ k : Fin n, pBasis k = (AdjoinRoot.root f) ^ k.val := fun k => by
    simp [pBasis, pb]
  let D : ℚ := (reqD r : ℚ)
  have hD_ne : D ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hD_pos)
  let Dinv : ℚ := (reqDinv r : ℚ)
  have hDinv_ne : Dinv ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hDinv_pos)
  let Bmat : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i k => (flatMat n (reqB r) i.val k.val : ℚ)
  let BinvMat : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun k j => (flatMat n (reqBinv r) k.val j.val : ℚ)
  have hB_mul : Bmat * BinvMat = Dinv • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    ext i j
    simp only [Matrix.mul_apply, Bmat, BinvMat, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    have hij := (allRangeB_eq_true_iff n _).mp ((allRangeB_eq_true_iff n _).mp hBBinv i.val i.isLt) j.val j.isLt
    simp only [decide_eq_true_eq] at hij
    rw [sumRangeZ_eq_fin_sum] at hij
    have hq : (∑ k : Fin n, (flatMat n (reqB r) i.val k.val : ℚ) * (flatMat n (reqBinv r) k.val j.val : ℚ)) =
        if i.val = j.val then Dinv else 0 := by
      have h1 := congrArg (Int.cast (R := ℚ)) hij
      push_cast at h1
      simpa [Dinv] using h1
    rw [hq]
    by_cases h : i = j
    · subst h; simp
    · have hv : i.val ≠ j.val := fun heq => h (Fin.ext heq)
      simp [h, hv]
  let Pmat : Matrix (Fin n) (Fin n) ℚ := D⁻¹ • Bmat
  let Pinv : Matrix (Fin n) (Fin n) ℚ := (D * Dinv⁻¹) • BinvMat
  have hP_mul : Pmat * Pinv = 1 := by
    dsimp only [Pmat, Pinv]
    rw [smul_mul_assoc, mul_smul_comm, hB_mul, smul_smul, smul_smul,
      show D⁻¹ * (D * Dinv⁻¹) * Dinv = 1 by field_simp [hD_ne, hDinv_ne], one_smul]
  have hP_inv_mul : Pinv * Pmat = 1 := mul_eq_one_comm.mp hP_mul
  let eEquiv : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ) :=
    LinearEquiv.ofLinear (Matrix.toLin' Pmat.transpose) (Matrix.toLin' Pinv.transpose)
      (by ext v i; simp [← Matrix.toLin'_mul, ← Matrix.transpose_mul, hP_inv_mul])
      (by ext v i; simp [← Matrix.toLin'_mul, ← Matrix.transpose_mul, hP_mul])
  let e : Module.Basis (Fin n) ℚ K := pBasis.map (pBasis.equivFun.trans (eEquiv.trans pBasis.equivFun.symm))
  have he_apply : ∀ i : Fin n, e i = D⁻¹ • ∑ k : Fin n, (flatMat n (reqB r) i.val k.val : ℚ) • (AdjoinRoot.root f) ^ k.val := by
    intro i
    simp only [e, Module.Basis.map_apply, LinearEquiv.trans_apply, Module.Basis.equivFun_self,
      eEquiv, LinearEquiv.ofLinear_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Pmat, Matrix.smul_apply, Bmat, Matrix.of_apply, smul_eq_mul,
      Module.Basis.equivFun_symm_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hpBasis_apply, smul_smul]
    congr 1
    simp [Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ]
  have he_one : ∑ i : Fin n, (listGetZ (reqOne r) i.val : ℚ) • e i = 1 := by
    simp_rw [he_apply]
    have hcoef : ∀ k : Fin n, ∑ i : Fin n, (listGetZ (reqOne r) i.val : ℚ) * (flatMat n (reqB r) i.val k.val : ℚ) =
        if k.val = 0 then D else 0 := fun k => by
      have hk := (allRangeB_eq_true_iff n _).mp honeB k.val k.isLt
      simp only [decide_eq_true_eq, sumRangeZ_eq_fin_sum] at hk
      have h1 := congrArg (Int.cast (R := ℚ)) hk
      push_cast at h1
      simpa [D] using h1
    calc ∑ i : Fin n, (listGetZ (reqOne r) i.val : ℚ) • (D⁻¹ • ∑ k : Fin n, (flatMat n (reqB r) i.val k.val : ℚ) • (AdjoinRoot.root f) ^ k.val)
        = ∑ i : Fin n, ∑ k : Fin n, (listGetZ (reqOne r) i.val : ℚ) • (D⁻¹ • (flatMat n (reqB r) i.val k.val : ℚ) • (AdjoinRoot.root f) ^ k.val) := by
          refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.smul_sum, Finset.smul_sum]
      _ = ∑ k : Fin n, ∑ i : Fin n, (listGetZ (reqOne r) i.val : ℚ) • (D⁻¹ • (flatMat n (reqB r) i.val k.val : ℚ) • (AdjoinRoot.root f) ^ k.val) :=
          Finset.sum_comm
      _ = D⁻¹ • ∑ k : Fin n, (∑ i : Fin n, (listGetZ (reqOne r) i.val : ℚ) * (flatMat n (reqB r) i.val k.val : ℚ)) • (AdjoinRoot.root f) ^ k.val := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_smul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, smul_smul, smul_smul]; ring_nf
      _ = D⁻¹ • ∑ k : Fin n, (if k.val = 0 then D else 0) • (AdjoinRoot.root f) ^ k.val := by
          congr 1; refine Finset.sum_congr rfl fun k _ => by rw [hcoef k]
      _ = D⁻¹ • (D • (AdjoinRoot.root f) ^ 0) := by
          congr 1
          rw [Finset.sum_eq_single ⟨0, hn_pos⟩]
          · simp
          · intro k _ hk; have : k.val ≠ 0 := fun h => hk (Fin.ext h); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = 1 := by rw [pow_zero, smul_smul, inv_mul_cancel₀ hD_ne, one_smul]
  have he_mul : ∀ i j : Fin n, e i * e j = ∑ k : Fin n, (flatTen n (reqT r) i.val j.val k.val : ℚ) • e k := by
    intro i j
    let bPoly : Fin n → Polynomial ℚ := fun t =>
      ∑ k : Fin n, Polynomial.C (flatMat n (reqB r) t.val k.val : ℚ) * Polynomial.X ^ k.val
    have hb_eval : ∀ t : Fin n, Polynomial.aeval (AdjoinRoot.root f) (bPoly t) = D • e t := fun t => by
      rw [he_apply, smul_smul, mul_inv_cancel₀ hD_ne, one_smul]
      simp [bPoly, map_sum, map_mul, map_pow, Algebra.smul_def]
    let qPoly : Polynomial ℚ :=
      ∑ d : Fin (n + 1), Polynomial.C (flatQ n (reqQ r) i.val j.val d.val : ℚ) * Polynomial.X ^ d.val
    have hpoly_eq : Polynomial.C (reqC r : ℚ) *
        (bPoly i * bPoly j - Polynomial.C D * ∑ k : Fin n, Polynomial.C (flatTen n (reqT r) i.val j.val k.val : ℚ) * bPoly k) =
        f * qPoly := by
      ext d
      have hb_coeff : ∀ t : Fin n, ∀ m : ℕ, (bPoly t).coeff m =
          if m < n then (flatMat n (reqB r) t.val m : ℚ) else 0 := fun t m => by
        dsimp only [bPoly]
        rw [poly_finset_sum_coeff]
        simp only [Polynomial.coeff_C_mul_X_pow]
        by_cases hm : m < n
        · rw [if_pos hm, Finset.sum_eq_single ⟨m, hm⟩]
          · simp
          · intro k _ hk; have hne : m ≠ k.val := fun h => hk (Fin.ext h.symm); simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hm]
          exact Finset.sum_eq_zero fun k _ => by simp [show m ≠ k.val by omega]
      have hq_coeff : ∀ m : ℕ, qPoly.coeff m = (flatQ n (reqQ r) i.val j.val m : ℚ) := fun m => by
        dsimp only [qPoly]
        rw [poly_finset_sum_coeff]
        simp only [Polynomial.coeff_C_mul_X_pow]
        by_cases hm : m ≤ n
        · rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_of_le hm⟩]
          · simp
          · intro k _ hk; have hne : m ≠ k.val := fun h => hk (Fin.ext h.symm); simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero fun k _ => by simp [show m ≠ k.val by omega]]
          simp [flatQ, hm]
      by_cases hd : d < 2 * n + 2
      · have hcd := (allRangeB_eq_true_iff (2 * n + 2) _).mp
          ((allRangeB_eq_true_iff n _).mp ((allRangeB_eq_true_iff n _).mp hmulQ i.val i.isLt) j.val j.isLt) d hd
        simp only [decide_eq_true_eq] at hcd
        have hcdQ := congrArg (Int.cast (R := ℚ)) hcd
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_mul,
          Polynomial.coeff_C_mul, poly_finset_sum_coeff, Polynomial.coeff_mul]
        simp_rw [Polynomial.coeff_C_mul, hb_coeff, hq_coeff]
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b => (if a < n then (flatMat n (reqB r) i.val a : ℚ) else 0) *
              (if b < n then (flatMat n (reqB r) j.val b : ℚ) else 0)) d,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b => f.coeff a * (flatQ n (reqQ r) i.val j.val b : ℚ)) d,
          ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
        have hf_coeff : ∀ m : ℕ, f.coeff m = (listGetZ fCoeffs m : ℚ) := fun m => by
          simp [f, IntegralTest.qp, IntegralTest.coeffZ, listGetZ]
        simp_rw [hf_coeff]
        rw [sumRangeZ_eq_fin_sum, sumRangeZ_eq_fin_sum, sumRangeZ_eq_fin_sum] at hcdQ
        push_cast at hcdQ
        simpa [D] using hcdQ
      · have hLHS0 : (Polynomial.C (reqC r : ℚ) *
            (bPoly i * bPoly j - Polynomial.C D * ∑ k : Fin n, Polynomial.C (flatTen n (reqT r) i.val j.val k.val : ℚ) * bPoly k)).coeff d = 0 := by
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub,
            Polynomial.coeff_C_mul, poly_finset_sum_coeff]
          have hsum2 : (∑ k : Fin n, (Polynomial.C (flatTen n (reqT r) i.val j.val k.val : ℚ) * bPoly k).coeff d) = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            rw [Polynomial.coeff_C_mul, hb_coeff, if_neg (by omega), mul_zero]
          have hsum1 : (bPoly i * bPoly j).coeff d = 0 := by
            rw [Polynomial.coeff_mul,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (bPoly i).coeff a * (bPoly j).coeff b) d]
            refine Finset.sum_eq_zero fun t _ => ?_
            rw [hb_coeff, hb_coeff]
            by_cases h1 : t < n
            · rw [if_pos h1, if_neg (by omega), mul_zero]
            · rw [if_neg h1, zero_mul]
          rw [hsum1, hsum2, mul_zero, sub_zero, mul_zero]
        have hRHS0 : (f * qPoly).coeff d = 0 := by
          rw [Polynomial.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => f.coeff a * qPoly.coeff b) d]
          refine Finset.sum_eq_zero fun t ht => ?_
          by_cases h1 : t ≤ n
          · have h2 : ¬ d - t ≤ n := by omega
            rw [hq_coeff]; simp [flatQ, h2]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < t), zero_mul]
        rw [hLHS0, hRHS0]
    have hev := congrArg (Polynomial.aeval (AdjoinRoot.root f)) hpoly_eq
    simp only [map_mul, map_sub, map_sum, Polynomial.aeval_C, hb_eval] at hev
    have hroot : Polynomial.aeval (AdjoinRoot.root f) f = 0 := by
      rw [Polynomial.aeval_def]
      exact AdjoinRoot.eval₂_root f
    rw [hroot, zero_mul] at hev
    have hC_ne : (algebraMap ℚ K) (reqC r : ℚ) ≠ 0 := by
      have : (reqC r : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hC_pos)
      exact (map_ne_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mpr this
    have hsub0 : (D • e i) * (D • e j) - algebraMap ℚ K D * ∑ k : Fin n, algebraMap ℚ K (flatTen n (reqT r) i.val j.val k.val : ℚ) * (D • e k) = 0 :=
      (mul_eq_zero.mp hev).resolve_left hC_ne
    have hD2 : (D * D) • (e i * e j) = (D * D) • ∑ k : Fin n, (flatTen n (reqT r) i.val j.val k.val : ℚ) • e k := by
      have h1 := sub_eq_zero.mp hsub0
      rw [smul_mul_smul_comm] at h1
      rw [h1, Finset.smul_sum, ← Algebra.smul_def, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Algebra.smul_def, smul_smul, smul_smul, smul_smul]; ring_nf
    have hD2_ne : (D * D : ℚ) ≠ 0 := mul_ne_zero hD_ne hD_ne
    have hinv := congrArg (fun x : K => (D * D)⁻¹ • x) hD2
    rw [smul_smul, inv_mul_cancel₀ hD2_ne, one_smul, smul_smul, inv_mul_cancel₀ hD2_ne, one_smul] at hinv
    exact hinv
  -- Define the order `O := Submodule.span ℤ (Set.range e)` as a `Subalgebra ℤ K`.
  let Omod : Submodule ℤ K := Submodule.span ℤ (Set.range e)
  have hO_one : (1 : K) ∈ Omod := by
    rw [← he_one]
    refine Omod.sum_mem fun i _ => ?_
    have : (listGetZ (reqOne r) i.val : ℚ) • e i = (listGetZ (reqOne r) i.val : ℤ) • e i := by
      rw [Algebra.smul_def, zsmul_eq_mul]; simp
    rw [this]
    exact Omod.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  have hO_mul : ∀ x ∈ Omod, ∀ y ∈ Omod, x * y ∈ Omod := by
    intro x hx y hy
    refine Submodule.span_induction (p := fun x _ => x * y ∈ Omod) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      refine Submodule.span_induction (p := fun y _ => e i * y ∈ Omod) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨j, rfl⟩
        rw [he_mul]
        refine Omod.sum_mem fun k _ => ?_
        have : (flatTen n (reqT r) i.val j.val k.val : ℚ) • e k =
            (flatTen n (reqT r) i.val j.val k.val : ℤ) • e k := by
          rw [Algebra.smul_def, zsmul_eq_mul]; simp
        rw [this]
        exact Omod.smul_mem _ (Submodule.subset_span (Set.mem_range_self k))
      · simp [Omod.zero_mem]
      · intro a b _ _ ha hb; rw [mul_add]; exact Omod.add_mem ha hb
      · intro c a _ ha; rw [mul_smul_comm]; exact Omod.smul_mem c ha
    · simp [Omod.zero_mem]
    · intro a b _ _ ha hb; rw [add_mul]; exact Omod.add_mem ha hb
    · intro c a _ ha; rw [smul_mul_assoc]; exact Omod.smul_mem c ha
  let O : Subalgebra ℤ K :=
    ⟨⟨⟨⟨Omod, fun hx hy => hO_mul _ hx _ hy⟩, hO_one⟩,
      fun hx hy => Omod.add_mem hx hy, Omod.zero_mem⟩,
      fun r => by simpa [Algebra.algebraMap_eq_smul_one] using Omod.smul_mem r hO_one⟩
  have hO_fin : Module.Finite ℤ O := by
    refine Module.Finite.of_fg_top ?_
    refine ⟨Finset.univ.image (fun i : Fin n => (⟨e i, Submodule.subset_span (Set.mem_range_self i)⟩ : O)), ?_⟩
    apply top_unique
    intro x _
    have hx : (x : K) ∈ Omod := x.2
    refine Submodule.span_induction (p := fun y hy => (⟨y, hy⟩ : O) ∈ Submodule.span ℤ _) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · exact Submodule.zero_mem _
    · intro a b ha hb h1 h2; exact Submodule.add_mem _ h1 h2
    · intro c a ha h1; exact Submodule.smul_mem _ c h1
  have hO_full : ∀ x : K, ∃ d : ℕ, 0 < d ∧ (d : K) * x ∈ O := by
    intro x
    let d : ℕ := ∏ i : Fin n, (e.repr x i).den
    have hd_pos : 0 < d := Finset.prod_pos fun i _ => (e.repr x i).pos
    refine ⟨d, hd_pos, ?_⟩
    have hx : x = ∑ i : Fin n, (e.repr x i) • e i := (e.sum_repr x).symm
    rw [hx, Finset.mul_sum]
    refine O.sum_mem fun i _ => ?_
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun j : Fin n => (e.repr x j).den) (Finset.mem_univ i)
    have hcoeff : (d : K) * ((e.repr x i) • e i) = ((c : ℤ) * (e.repr x i).num) • e i := by
      rw [Algebra.smul_def, ← mul_assoc, zsmul_eq_mul]
      congr 1
      have hq : (d : ℚ) * (e.repr x i) = ((c : ℤ) * (e.repr x i).num : ℚ) := by
        have hden : ((e.repr x i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (e.repr x i).den_nz
        have hnum : (((e.repr x i).num : ℚ) / ((e.repr x i).den : ℚ)) = e.repr x i := Rat.num_div_den _
        have hc' : (d : ℚ) = ((e.repr x i).den : ℚ) * (c : ℚ) := by exact_mod_cast hc
        rw [hc']
        conv_lhs => rhs; rw [← hnum]
        push_cast
        field_simp [hden]
      have := congrArg (algebraMap ℚ K) hq
      simpa using this
    rw [hcoeff]
    exact Omod.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  have hm_nat_pos : 0 < reqM r := by unfold reqM; omega
  have hm_cast : (reqM r : ℤ) = reqMInt r := Int.toNat_of_nonneg hm_pos.le
  let toK : List ℤ → K := fun v => ∑ i : Fin n, (listGetZ v i.val : ℚ) • e i
  have htoK_mem : ∀ v : List ℤ, toK v ∈ O := fun v => by
    refine O.sum_mem fun i _ => ?_
    have : (listGetZ v i.val : ℚ) • e i = (listGetZ v i.val : ℤ) • e i := by
      rw [Algebra.smul_def, zsmul_eq_mul]; simp
    rw [this]
    exact Omod.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  let a : K := toK (reqA r)
  let u : K := toK (reqU r)
  let z₀ : K := toK (reqZ0 r)
  have hau_eq : a * u = 1 + (reqM r : K) * z₀ := by
    have hprod : a * u = ∑ k : Fin n, (∑ i : Fin n, ∑ j : Fin n,
        (listGetZ (reqA r) i.val : ℚ) * (listGetZ (reqU r) j.val : ℚ) *
          (flatTen n (reqT r) i.val j.val k.val : ℚ)) • e k := by
      dsimp only [a, u, toK]
      rw [Finset.sum_mul]
      calc ∑ i : Fin n, ((listGetZ (reqA r) i.val : ℚ) • e i) * ∑ j : Fin n, (listGetZ (reqU r) j.val : ℚ) • e j
          = ∑ i : Fin n, ∑ j : Fin n, ((listGetZ (reqA r) i.val : ℚ) * (listGetZ (reqU r) j.val : ℚ)) • (e i * e j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by rw [smul_mul_smul_comm]
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
              ((listGetZ (reqA r) i.val : ℚ) * (listGetZ (reqU r) j.val : ℚ) *
                (flatTen n (reqT r) i.val j.val k.val : ℚ)) • e k := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [he_mul, Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ => by rw [smul_smul]
        _ = ∑ k : Fin n, (∑ i : Fin n, ∑ j : Fin n,
              (listGetZ (reqA r) i.val : ℚ) * (listGetZ (reqU r) j.val : ℚ) *
                (flatTen n (reqT r) i.val j.val k.val : ℚ)) • e k := by
            rw [Finset.sum_comm]
            trans ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n,
              ((listGetZ (reqA r) i.val : ℚ) * (listGetZ (reqU r) j.val : ℚ) *
                (flatTen n (reqT r) i.val j.val k.val : ℚ)) • e k
            · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_smul]
              trans ∑ i : Fin n, ∑ j : Fin n,
                ((listGetZ (reqA r) i.val : ℚ) * (listGetZ (reqU r) j.val : ℚ) *
                  (flatTen n (reqT r) i.val j.val k.val : ℚ)) • e k
              · exact Finset.sum_comm
              · refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_smul]
    rw [hprod, ← he_one]
    have hrhs : (∑ k : Fin n, (listGetZ (reqOne r) k.val : ℚ) • e k) + (reqM r : K) * z₀ =
        ∑ k : Fin n, ((listGetZ (reqOne r) k.val : ℚ) + (reqMInt r : ℚ) * (listGetZ (reqZ0 r) k.val : ℚ)) • e k := by
      dsimp only [z₀, toK]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      have hmK : (reqM r : K) = (reqMInt r : K) := by exact_mod_cast hm_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [add_smul, hmK]
      congr 1
      rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc]; simp
    rw [hrhs]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have hk := (allRangeB_eq_true_iff n _).mp hau k.val k.isLt
    simp only [decide_eq_true_eq, sumRangeZ_eq_fin_sum] at hk
    have hkQ := congrArg (Int.cast (R := ℚ)) hk
    push_cast at hkQ
    exact hkQ
  have hnorm_vec : ∀ zVec : List ℤ, Algebra.norm ℚ (a + (reqM r : K) * toK zVec) = (reqNorm r zVec : ℚ) := fun zVec => by
    have hsum : a + (reqM r : K) * toK zVec =
        ∑ i : Fin n, (listGetZ (vecAddScale n (reqA r) (reqMInt r) zVec) i.val : ℚ) • e i := by
      dsimp only [a, toK]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      have hmK : (reqM r : K) = (reqMInt r : K) := by exact_mod_cast hm_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      have hget : listGetZ (vecAddScale n (reqA r) (reqMInt r) zVec) i.val =
          listGetZ (reqA r) i.val + reqMInt r * listGetZ zVec i.val := by
        unfold vecAddScale listGetZ
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [i.isLt])]
        simp
      rw [hget, Int.cast_add, Int.cast_mul, add_smul, hmK]
      congr 1
      rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc]; simp
    rw [hsum]
    exact norm_eq_reqNorm_of_basis n e (reqT r) he_mul _
  have hnorm_a : Algebra.norm ℚ a = (reqNorm r [] : ℚ) := by
    have h0 : toK [] = 0 := by simp [toK, listGetZ]
    have h := hnorm_vec []
    rw [h0, mul_zero, add_zero] at h
    exact h
  have hsurj : ∀ z ∈ O, ∃ zVec : List ℤ, toK zVec = z := by
    intro z hz
    have hspan : z ∈ Submodule.span ℤ (Set.range e) := hz
    have hex : ∃ c : Fin n → ℤ, ∑ i : Fin n, (c i : ℚ) • e i = z := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
      · rintro _ ⟨i, rfl⟩
        refine ⟨fun j => if j = i then 1 else 0, ?_⟩
        simp
      · exact ⟨0, by simp⟩
      · rintro x y _ _ ⟨cx, rfl⟩ ⟨cy, rfl⟩
        refine ⟨cx + cy, ?_⟩
        simp [add_smul, Finset.sum_add_distrib]
      · rintro r0 x _ ⟨cx, rfl⟩
        refine ⟨fun i => r0 * cx i, ?_⟩
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Int.cast_mul, mul_smul]
        simp [zsmul_eq_mul, Algebra.smul_def, mul_assoc]
    obtain ⟨c, hc⟩ := hex
    refine ⟨(List.range n).map (fun i => if h : i < n then c ⟨i, h⟩ else 0), ?_⟩
    rw [← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    unfold listGetZ
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [i.isLt])]
    simp [i.isLt]
  refine ⟨K, inferInstance, inferInstance, O, a, hO_fin, hO_full, hm_nat_pos,
    htoK_mem _, ⟨u, htoK_mem _, z₀, htoK_mem _, hau_eq⟩, hnorm_a, fun z hz => ?_⟩
  obtain ⟨zVec, rfl⟩ := hsurj z hz
  exact ⟨zVec, hnorm_vec zVec⟩

/-! ## Section 3: Completeness (`exists_req_of_order`) -/

private lemma clear_rat_denoms {ι : Type} [Fintype ι] (f : ι → ℚ) :
    ∃ (D : ℕ) (g : ι → ℤ), 0 < D ∧ ∀ i, (g i : ℚ) = (D : ℚ) * f i := by
  let D : ℕ := ∏ i : ι, (f i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (f i).pos
  refine ⟨D, fun i => ((D : ℚ) * f i).num, hD_pos, fun i => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun j : ι => (f j).den) (Finset.mem_univ i)
  have hden : ((f i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f i).den_nz
  have hnum : (((f i).num : ℚ) / ((f i).den : ℚ)) = f i := Rat.num_div_den (f i)
  have heq : (D : ℚ) * f i = (((c : ℤ) * (f i).num : ℤ) : ℚ) := by
    have hc' : (D : ℚ) = ((f i).den : ℚ) * (c : ℚ) := by exact_mod_cast hc
    rw [hc']
    conv_lhs => rhs; rw [← hnum]
    push_cast
    field_simp [hden]
  dsimp only
  rw [heq, Rat.num_intCast]

theorem exists_req_of_order {K : Type} [Field K] [NumberField K]
    (O : Subalgebra ℤ K) (hO_fin : Module.Finite ℤ O)
    (hO_full : ∀ x : K, ∃ d : ℕ, 0 < d ∧ (d : K) * x ∈ O)
    (m : ℕ) (hm : 0 < m) (a : K) (ha : a ∈ O)
    (ha_cop : ∃ u ∈ O, ∃ z ∈ O, a * u = 1 + (m : K) * z) :
    ∃ r : Req, validReq r ∧ reqM r = m ∧
      Algebra.norm ℚ a = (reqNorm r [] : ℚ) ∧
      ∀ zVec : List ℤ, ∃ z ∈ O, Algebra.norm ℚ (a + (m : K) * z) = (reqNorm r zVec : ℚ) := by
  -- 1. Primitive element `θ : K` and integral minimal polynomial `fCoeffs`.
  obtain ⟨θ, hθ_gen⟩ := Field.exists_primitive_element ℚ K
  let fQ : Polynomial ℚ := minpoly ℚ θ
  have hfQ_irr : Irreducible fQ := minpoly.irreducible (Algebra.IsIntegral.isIntegral θ)
  have hfQ_monic : fQ.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral θ)
  set n := fQ.natDegree
  have hn_pos : 0 < n := hfQ_irr.natDegree_pos
  have hfinrank : Module.finrank ℚ K = n := by
    have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℚ) θ)
    rw [hθ_gen] at h1
    simpa [fQ, n] using h1
  obtain ⟨cF, fZ_coeffs, hcF_pos, hfZ_eq⟩ := clear_rat_denoms (fun d : Fin (n + 1) => fQ.coeff d.val)
  let fCoeffs : List ℤ := (List.range (n + 1)).map fun d => if h : d < n + 1 then fZ_coeffs ⟨d, h⟩ else 0
  have hfCoeffs_len : fCoeffs.length = n + 1 := by simp [fCoeffs]
  have hfCoeffs_get : ∀ d, listGetZ fCoeffs d = if h : d < n + 1 then fZ_coeffs ⟨d, h⟩ else 0 := fun d => by
    unfold fCoeffs listGetZ
    rw [List.getD_eq_getElem?_getD]
    by_cases h : d < n + 1
    · rw [List.getElem?_eq_getElem (by simp [h])]
      simp only [Option.getD_some, List.getElem_map, List.getElem_range, dif_pos h]
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp only [Option.getD_none, dif_neg h]
  have hfCoeffs_last : fCoeffs.getLastD 0 ≠ 0 := by
    have hlast : fCoeffs.getLastD 0 = listGetZ fCoeffs n := by
      rw [list_getLastD_eq_getD fCoeffs, hfCoeffs_len]
      simp [listGetZ]
    rw [hlast, hfCoeffs_get n, dif_pos (Nat.lt_succ_self n)]
    intro h0
    have hq := hfZ_eq ⟨n, Nat.lt_succ_self n⟩
    rw [h0, Int.cast_zero, hfQ_monic.coeff_natDegree, mul_one] at hq
    exact (Nat.cast_ne_zero.mpr hcF_pos.ne') hq.symm
  have hqp_eq : IntegralTest.qp fCoeffs = Polynomial.C (cF : ℚ) * fQ := by
    ext d
    rw [Polynomial.coeff_C_mul]
    have hcoeff_qp : (IntegralTest.qp fCoeffs).coeff d = (listGetZ fCoeffs d : ℚ) := by
      simp [IntegralTest.qp, IntegralTest.coeffZ, listGetZ]
    rw [hcoeff_qp, hfCoeffs_get d]
    by_cases hd : d < n + 1
    · rw [dite_eq_left hd]; exact hfZ_eq ⟨d, hd⟩
    · rw [dite_eq_right (fun h => absurd h hd), Int.cast_zero,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : fQ.natDegree < d), mul_zero]
  have hqp_irr : Irreducible (IntegralTest.qp fCoeffs) := by
    rw [hqp_eq]
    have hu : IsUnit (Polynomial.C (cF : ℚ)) :=
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hcF_pos.ne')).map Polynomial.C
    exact (associated_unit_mul_left _ _ hu).irreducible_iff.mpr hfQ_irr
  -- 2. Free `ℤ`-basis of `O` of rank `n`, lifting to a `ℚ`-basis `e` of `K`.
  haveI : Module.IsTorsionFree ℤ O :=
    Module.IsTorsionFree.of_smul_eq_zero fun {r x} h => by
      have hK : (r : K) * (x : K) = 0 := by
        have := congrArg Subtype.val h
        simpa [zsmul_eq_mul] using this
      rcases mul_eq_zero.mp hK with hr | hx
      · exact Or.inl (Int.cast_eq_zero.mp hr)
      · exact Or.inr (Subtype.ext hx)
  haveI : Module.Free ℤ O := Module.free_of_finite_type_torsion_free'
  let bO0 := Module.Free.chooseBasis ℤ O
  let ι := Module.Free.ChooseBasisIndex ℤ O
  haveI : Fintype ι := Fintype.ofFinite ι
  have hLI_Q : LinearIndependent ℚ (fun i : ι => (bO0 i : K)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    obtain ⟨d, gZ, hd_pos, hgZ⟩ := clear_rat_denoms g
    have hsumZ : ∑ i : ι, gZ i • bO0 i = 0 := by
      apply Subtype.ext
      change O.val (∑ i : ι, gZ i • bO0 i) = 0
      rw [map_sum]
      have h1 : ∑ i : ι, O.val (gZ i • bO0 i) = (d : K) * ∑ i : ι, g i • (bO0 i : K) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Subalgebra.coe_val, Algebra.smul_def, ← mul_assoc]
        have hqK : (gZ i : K) = (d : K) * (algebraMap ℚ K (g i)) := by
          simpa using congrArg (algebraMap ℚ K) (hgZ i)
        change (gZ i : K) * (bO0 i : K) = (d : K) * (algebraMap ℚ K (g i)) * (bO0 i : K)
        rw [hqK]
      rw [h1, hg, mul_zero]
    have hgZ0 : ∀ i : ι, gZ i = 0 := (Fintype.linearIndependent_iff.mp bO0.linearIndependent) gZ hsumZ
    intro i
    have hq := hgZ i
    rw [hgZ0 i, Int.cast_zero] at hq
    exact (mul_eq_zero.mp hq.symm).resolve_left (Nat.cast_ne_zero.mpr hd_pos.ne')
  have hspan_Q : ⊤ ≤ Submodule.span ℚ (Set.range fun i : ι => (bO0 i : K)) := by
    intro x _
    obtain ⟨d, hd_pos, hdx⟩ := hO_full x
    have hrepr : (⟨(d : K) * x, hdx⟩ : O) = ∑ i : ι, (bO0.repr ⟨(d : K) * x, hdx⟩ i) • bO0 i :=
      (bO0.sum_repr _).symm
    have hdx_eq : (d : K) * x = ∑ i : ι, (bO0.repr ⟨(d : K) * x, hdx⟩ i : ℚ) • (bO0 i : K) := by
      have hval := congrArg Subtype.val hrepr
      simpa [zsmul_eq_mul, Algebra.smul_def] using hval
    have hx_eq : x = ∑ i : ι, ((d : ℚ)⁻¹ * (bO0.repr ⟨(d : K) * x, hdx⟩ i : ℚ)) • (bO0 i : K) := by
      have hd_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      apply mul_left_cancel₀ hd_ne
      conv_lhs => rw [hdx_eq]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc]
      congr 1
      have hq : (d : ℚ) * ((d : ℚ)⁻¹ * (bO0.repr ⟨(d : K) * x, hdx⟩ i : ℚ)) =
          (bO0.repr ⟨(d : K) * x, hdx⟩ i : ℚ) := by
        rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd_pos.ne'), one_mul]
      have := congrArg (algebraMap ℚ K) hq
      simpa using this.symm
    rw [hx_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  let e0 : Module.Basis ι ℚ K := Module.Basis.mk hLI_Q hspan_Q
  have hcard_ι : Fintype.card ι = n := by
    rw [← Module.finrank_eq_card_basis e0, hfinrank]
  let equivIdx : ι ≃ Fin n := Fintype.equivFinOfCardEq hcard_ι
  let bO : Module.Basis (Fin n) ℤ O := bO0.reindex equivIdx
  let e : Module.Basis (Fin n) ℚ K := e0.reindex equivIdx
  have he_eq : ∀ i : Fin n, e i = (bO i : K) := fun i => by
    simp [e, bO, e0]
  -- 3. Power basis `pBasis` of `K = ℚ(θ)` and change-of-basis matrices `B`, `Binv`.
  have hθ_int : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  have hadj_top : Algebra.adjoin ℚ ({θ} : Set K) = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic θ), hθ_gen]
    rfl
  let pb : PowerBasis ℚ K :=
    (Algebra.adjoin.powerBasis' hθ_int).map ((Subalgebra.equivOfEq _ _ hadj_top).trans Subalgebra.topEquiv)
  have hpb_dim : pb.dim = n := by
    have h1 := Module.finrank_eq_card_basis pb.basis
    rw [Fintype.card_fin, hfinrank] at h1
    exact h1.symm
  let pBasis : Module.Basis (Fin n) ℚ K := pb.basis.reindex (finCongr hpb_dim)
  have hpBasis_apply : ∀ k : Fin n, pBasis k = θ ^ k.val := fun k => by
    simp only [pBasis, Module.Basis.reindex_apply, finCongr_symm, finCongr_apply,
      PowerBasis.coe_basis]
    have hgen : pb.gen = θ := by simp [pb]
    rw [hgen]
    rfl
  obtain ⟨D, Bfn, hD_pos, hB_eq⟩ := clear_rat_denoms (fun p : Fin n × Fin n => pBasis.repr (e p.1) p.2)
  obtain ⟨D', BinvFn, hD'_pos, hBinv_eq⟩ := clear_rat_denoms (fun p : Fin n × Fin n => e.repr (pBasis p.1) p.2)
  let Dinv : ℕ := D * D'
  have hDinv_pos : 0 < Dinv := Nat.mul_pos hD_pos hD'_pos
  -- 4. Multiplication table `T` and quotients `Q`.
  let Tfn : Fin n → Fin n → Fin n → ℤ := fun i j k => bO.repr (bO i * bO j) k
  have he_mul : ∀ i j : Fin n, e i * e j = ∑ k : Fin n, (Tfn i j k : ℚ) • e k := fun i j => by
    rw [he_eq i, he_eq j]
    have h1 := (bO.sum_repr (bO i * bO j)).symm
    have h2 := congrArg Subtype.val h1
    simpa [Tfn, he_eq, zsmul_eq_mul, Algebra.smul_def] using h2
  let bPoly : Fin n → Polynomial ℚ := fun i =>
    ∑ k : Fin n, Polynomial.C (Bfn (i, k) : ℚ) * Polynomial.X ^ k.val
  have hbPoly_eval : ∀ i : Fin n, Polynomial.aeval θ (bPoly i) = (D : ℚ) • e i := fun i => by
    simp only [bPoly, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    have hrepr := (pBasis.sum_repr (e i)).symm
    rw [hrepr, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hpBasis_apply, smul_smul, ← hB_eq (i, k), Algebra.smul_def]
  have hex_q : ∀ p : Fin n × Fin n, ∃ q : Polynomial ℚ, q.natDegree ≤ n ∧
      bPoly p.1 * bPoly p.2 - Polynomial.C (D : ℚ) * ∑ k : Fin n, Polynomial.C (Tfn p.1 p.2 k : ℚ) * bPoly k =
        IntegralTest.qp fCoeffs * q := by
    intro ⟨i, j⟩
    let lhs := bPoly i * bPoly j - Polynomial.C (D : ℚ) * ∑ k : Fin n, Polynomial.C (Tfn i j k : ℚ) * bPoly k
    have hlhs_eval : Polynomial.aeval θ lhs = 0 := by
      simp only [lhs, map_sub, map_mul, map_sum, Polynomial.aeval_C, hbPoly_eval]
      rw [smul_mul_smul_comm, he_mul i j, Finset.smul_sum, Finset.mul_sum]
      rw [sub_eq_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Algebra.smul_def, ← Algebra.smul_def, smul_smul, smul_smul, smul_smul]
      ring_nf
    obtain ⟨q0, hq0⟩ := minpoly.dvd ℚ θ hlhs_eval
    let q := Polynomial.C ((cF : ℚ)⁻¹) * q0
    have hq_eq : lhs = IntegralTest.qp fCoeffs * q := by
      rw [hqp_eq, hq0]
      dsimp only [q]
      have hcF_ne : (cF : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hcF_pos.ne'
      calc fQ * q0 = (Polynomial.C (cF : ℚ) * Polynomial.C (cF : ℚ)⁻¹) * (fQ * q0) := by
              rw [← map_mul, mul_inv_cancel₀ hcF_ne, map_one, one_mul]
        _ = (Polynomial.C (cF : ℚ) * fQ) * (Polynomial.C (cF : ℚ)⁻¹ * q0) := by ring
    have hq_deg : q.natDegree ≤ n := by
      by_cases hqzero : q = 0
      · simp [hqzero]
      · have hqp_deg : (IntegralTest.qp fCoeffs).natDegree = n := by
          have := qp_natDegree_of_getLastD fCoeffs hfCoeffs_last
          rw [hfCoeffs_len] at this; simpa using this
        have hqp_ne : IntegralTest.qp fCoeffs ≠ 0 := hqp_irr.ne_zero
        have hmul_deg : lhs.natDegree = n + q.natDegree := by
          rw [hq_eq, Polynomial.natDegree_mul hqp_ne hqzero, hqp_deg]
        have hb_deg : ∀ t : Fin n, (bPoly t).natDegree ≤ n - 1 := fun t => by
          refine (Polynomial.natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le _, fun k _ => ?_⟩
          calc (Polynomial.C (Bfn (t, k) : ℚ) * Polynomial.X ^ k.val).natDegree
              ≤ (Polynomial.C (Bfn (t, k) : ℚ)).natDegree + (Polynomial.X ^ k.val).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ 0 + k.val := add_le_add (by simp) (by simp)
            _ ≤ n - 1 := by omega
        have hlhs_deg : lhs.natDegree ≤ 2 * n := by
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
          · calc (bPoly i * bPoly j).natDegree
                ≤ (bPoly i).natDegree + (bPoly j).natDegree := Polynomial.natDegree_mul_le
              _ ≤ (n - 1) + (n - 1) := add_le_add (hb_deg i) (hb_deg j)
              _ ≤ 2 * n := by omega
          · calc (Polynomial.C (D : ℚ) * ∑ k : Fin n, Polynomial.C (Tfn i j k : ℚ) * bPoly k).natDegree
                ≤ (Polynomial.C (D : ℚ)).natDegree + (∑ k : Fin n, Polynomial.C (Tfn i j k : ℚ) * bPoly k).natDegree :=
                  Polynomial.natDegree_mul_le
              _ ≤ 0 + (n - 1) := add_le_add (by simp) ((Polynomial.natDegree_sum_le _ _).trans
                  (by
                    rw [Finset.fold_max_le]
                    exact ⟨Nat.zero_le _, fun k _ => (Polynomial.natDegree_mul_le).trans (by
                      have := hb_deg k; simp; omega)⟩))
              _ ≤ 2 * n := by omega
        omega
    exact ⟨q, hq_deg, hq_eq⟩
  choose qPoly hqPoly_deg hqPoly_eq using hex_q
  obtain ⟨Cscale, Qfn, hC_pos, hQ_eq⟩ :=
    clear_rat_denoms (fun p : (Fin n × Fin n) × Fin (n + 1) => (qPoly p.1).coeff p.2.val)
  -- 5. Vectors `oneVec`, `aVec`, `uVec`, `z0Vec` and flat lists `B`, `Binv`, `T`, `Q`.
  obtain ⟨u, huO, z₀, hz₀O, hau_eq⟩ := ha_cop
  let oneVec : List ℤ := (List.range n).map fun i => if h : i < n then bO.repr 1 ⟨i, h⟩ else 0
  let aVec : List ℤ := (List.range n).map fun i => if h : i < n then bO.repr ⟨a, ha⟩ ⟨i, h⟩ else 0
  let uVec : List ℤ := (List.range n).map fun i => if h : i < n then bO.repr ⟨u, huO⟩ ⟨i, h⟩ else 0
  let z0Vec : List ℤ := (List.range n).map fun i => if h : i < n then bO.repr ⟨z₀, hz₀O⟩ ⟨i, h⟩ else 0
  let Blist : List ℤ := (List.range (n * n)).map fun idx =>
    if h : idx / n < n ∧ HMod.hMod idx n < n then Bfn (⟨idx / n, h.1⟩, ⟨HMod.hMod idx n, h.2⟩) else 0
  let BinvList : List ℤ := (List.range (n * n)).map fun idx =>
    if h : idx / n < n ∧ HMod.hMod idx n < n then BinvFn (⟨idx / n, h.1⟩, ⟨HMod.hMod idx n, h.2⟩) else 0
  let Tlist : List ℤ := (List.range (n * n * n)).map fun idx =>
    let k := HMod.hMod idx n
    let ij := idx / n
    let j := HMod.hMod ij n
    let i := ij / n
    if h : i < n ∧ j < n ∧ k < n then Tfn ⟨i, h.1⟩ ⟨j, h.2.1⟩ ⟨k, h.2.2⟩ else 0
  let Qlist : List ℤ := (List.range (n * n * (n + 1))).map fun idx =>
    let d := HMod.hMod idx (n + 1)
    let ij := idx / (n + 1)
    let j := HMod.hMod ij n
    let i := ij / n
    if h : i < n ∧ j < n ∧ d < n + 1 then Qfn ((⟨i, h.1⟩, ⟨j, h.2.1⟩), ⟨d, h.2.2⟩) else 0
  let r : Req := [fCoeffs, [(D : ℤ), (Dinv : ℤ), (Cscale : ℤ), (m : ℤ)],
    oneVec, aVec, uVec, z0Vec, Blist, BinvList, Tlist, Qlist]
  have hr_deg : reqDeg r = n := by simp [reqDeg, reqFCoeffs, rowGet, r, hfCoeffs_len]
  have hB_get : ∀ i j : Fin n, flatMat n Blist i.val j.val = Bfn (i, j) := fun i j => by
    have hidx : i.val * n + j.val < n * n := by
      calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n i.isLt
    unfold flatMat Blist listGetZ
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hidx)]
    simp only [Option.getD_some, List.getElem_map, List.getElem_range]
    have hdiv : (i.val * n + j.val) / n = i.val := by
      rw [Nat.add_div_of_dvd_right (dvd_mul_left n i.val), Nat.mul_div_cancel _ hn_pos,
        Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : HMod.hMod (i.val * n + j.val) n = j.val := by
      rw [show HMod.hMod (i.val * n + j.val) n = HMod.hMod j.val n from Nat.mul_add_mod_self_right ..]
      exact Nat.mod_eq_of_lt j.isLt
    simp [hdiv, hmod, i.isLt, j.isLt]
  have hBinv_get : ∀ i j : Fin n, flatMat n BinvList i.val j.val = BinvFn (i, j) := fun i j => by
    have hidx : i.val * n + j.val < n * n := by
      calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n i.isLt
    unfold flatMat BinvList listGetZ
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hidx)]
    simp only [Option.getD_some, List.getElem_map, List.getElem_range]
    have hdiv : (i.val * n + j.val) / n = i.val := by
      rw [Nat.add_div_of_dvd_right (dvd_mul_left n i.val), Nat.mul_div_cancel _ hn_pos,
        Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : HMod.hMod (i.val * n + j.val) n = j.val := by
      rw [show HMod.hMod (i.val * n + j.val) n = HMod.hMod j.val n from Nat.mul_add_mod_self_right ..]
      exact Nat.mod_eq_of_lt j.isLt
    simp [hdiv, hmod, i.isLt, j.isLt]
  have hT_get : ∀ i j k : Fin n, flatTen n Tlist i.val j.val k.val = Tfn i j k := fun i j k => by
    have hij : i.val * n + j.val < n * n := by
      calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n i.isLt
    have hidx : (i.val * n + j.val) * n + k.val < n * n * n := by
      calc (i.val * n + j.val) * n + k.val < (i.val * n + j.val) * n + n := Nat.add_lt_add_left k.isLt _
        _ = (i.val * n + j.val + 1) * n := by ring
        _ ≤ (n * n) * n := Nat.mul_le_mul_right n hij
    unfold flatTen Tlist listGetZ
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hidx)]
    simp only [Option.getD_some, List.getElem_map, List.getElem_range]
    have hmod1 : HMod.hMod ((i.val * n + j.val) * n + k.val) n = k.val := by
      rw [show HMod.hMod ((i.val * n + j.val) * n + k.val) n = HMod.hMod k.val n from Nat.mul_add_mod_self_right ..]
      exact Nat.mod_eq_of_lt k.isLt
    have hdiv1 : ((i.val * n + j.val) * n + k.val) / n = i.val * n + j.val := by
      rw [Nat.add_div_of_dvd_right (dvd_mul_left n _), Nat.mul_div_cancel _ hn_pos,
        Nat.div_eq_of_lt k.isLt, add_zero]
    have hmod2 : HMod.hMod (i.val * n + j.val) n = j.val := by
      rw [show HMod.hMod (i.val * n + j.val) n = HMod.hMod j.val n from Nat.mul_add_mod_self_right ..]
      exact Nat.mod_eq_of_lt j.isLt
    have hdiv2 : (i.val * n + j.val) / n = i.val := by
      rw [Nat.add_div_of_dvd_right (dvd_mul_left n _), Nat.mul_div_cancel _ hn_pos,
        Nat.div_eq_of_lt j.isLt, add_zero]
    simp [hmod1, hdiv1, hmod2, hdiv2, i.isLt, j.isLt, k.isLt]
  have hQ_get : ∀ i j : Fin n, ∀ d : ℕ, flatQ n Qlist i.val j.val d =
      if hd : d ≤ n then Qfn ((i, j), ⟨d, Nat.lt_succ_of_le hd⟩) else 0 := fun i j d => by
    unfold flatQ
    by_cases hd : d ≤ n
    · rw [if_pos hd, dite_eq_left hd]
      have hij : i.val * n + j.val < n * n := by
        calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
          _ = (i.val + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right n i.isLt
      have hdlt : d < n + 1 := Nat.lt_succ_of_le hd
      have hidx : (i.val * n + j.val) * (n + 1) + d < n * n * (n + 1) := by
        calc (i.val * n + j.val) * (n + 1) + d < (i.val * n + j.val) * (n + 1) + (n + 1) := Nat.add_lt_add_left hdlt _
          _ = (i.val * n + j.val + 1) * (n + 1) := by ring
          _ ≤ (n * n) * (n + 1) := Nat.mul_le_mul_right (n + 1) hij
      unfold Qlist listGetZ
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hidx)]
      simp only [Option.getD_some, List.getElem_map, List.getElem_range]
      have hmod1 : HMod.hMod ((i.val * n + j.val) * (n + 1) + d) (n + 1) = d := by
        rw [show HMod.hMod ((i.val * n + j.val) * (n + 1) + d) (n + 1) = HMod.hMod d (n + 1) from Nat.mul_add_mod_self_right ..]
        exact Nat.mod_eq_of_lt hdlt
      have hdiv1 : ((i.val * n + j.val) * (n + 1) + d) / (n + 1) = i.val * n + j.val := by
        rw [Nat.add_div_of_dvd_right (dvd_mul_left (n + 1) _), Nat.mul_div_cancel _ (Nat.succ_pos n),
          Nat.div_eq_of_lt hdlt, add_zero]
      have hmod2 : HMod.hMod (i.val * n + j.val) n = j.val := by
        rw [show HMod.hMod (i.val * n + j.val) n = HMod.hMod j.val n from Nat.mul_add_mod_self_right ..]
        exact Nat.mod_eq_of_lt j.isLt
      have hdiv2 : (i.val * n + j.val) / n = i.val := by
        rw [Nat.add_div_of_dvd_right (dvd_mul_left n _), Nat.mul_div_cancel _ hn_pos,
          Nat.div_eq_of_lt j.isLt, add_zero]
      simp [hmod1, hdiv1, hmod2, hdiv2, i.isLt, j.isLt, hdlt]
    · rw [if_neg hd, dite_eq_right (fun h => absurd h hd)]
  have hvec_get : ∀ (x : O) (i : Fin n),
      listGetZ ((List.range n).map fun k => if h : k < n then bO.repr x ⟨k, h⟩ else 0) i.val = bO.repr x i := fun x i => by
    unfold listGetZ
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [i.isLt])]
    simp [i.isLt]
  -- 6. Verify `validReq r`.
  have hvalid : validReq r := by
    refine ⟨hqp_irr, ?_⟩
    simp only [checkArith, hr_deg, reqFCoeffs, reqD, reqDinv, reqC, reqMInt, reqOne, reqA, reqU,
      reqZ0, reqB, reqBinv, reqT, reqQ, rowGet, listGetZ, r, List.getD_cons_zero, List.getD_cons_succ,
      Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn_pos, hfCoeffs_last⟩, Int.natCast_pos.mpr hD_pos⟩,
      Int.natCast_pos.mpr hDinv_pos⟩, Int.natCast_pos.mpr hC_pos⟩,
      Int.natCast_pos.mpr hm⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · -- B * Binv = Dinv * I_n
      rw [allRangeB_eq_true_iff]; intro i hi
      rw [allRangeB_eq_true_iff]; intro j hj
      rw [decide_eq_true_eq, sumRangeZ_eq_fin_sum]
      apply Int.cast_injective (α := ℚ)
      push_cast
      have hsum : ∑ k : Fin n, (flatMat n Blist i k.val : ℚ) * (flatMat n BinvList k.val j : ℚ) =
          (D : ℚ) * (D' : ℚ) * ∑ k : Fin n, pBasis.repr (e ⟨i, hi⟩) k * e.repr (pBasis k) ⟨j, hj⟩ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hB_get ⟨i, hi⟩ k, hBinv_get k ⟨j, hj⟩, hB_eq, hBinv_eq]
        ring
      rw [hsum]
      have hid : ∑ k : Fin n, pBasis.repr (e ⟨i, hi⟩) k * e.repr (pBasis k) ⟨j, hj⟩ =
          if (⟨i, hi⟩ : Fin n) = ⟨j, hj⟩ then 1 else 0 := by
        have h1 : e ⟨i, hi⟩ = ∑ k : Fin n, pBasis.repr (e ⟨i, hi⟩) k • pBasis k := (pBasis.sum_repr _).symm
        have h2 := congrArg (fun x => e.repr x ⟨j, hj⟩) h1
        rw [map_sum, finsupp_finset_sum_apply] at h2
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, e.repr_self, Finsupp.single_apply] at h2
        rw [← h2]
      rw [hid]
      by_cases hij : i = j
      · subst hij; simp [Dinv]
      · have hne : (⟨i, hi⟩ : Fin n) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Fin.val h)
        simp [hij, hne]
    · -- oneVec * B = (D, 0, ..., 0)
      rw [allRangeB_eq_true_iff]; intro k hk
      rw [decide_eq_true_eq, sumRangeZ_eq_fin_sum]
      apply Int.cast_injective (α := ℚ)
      push_cast
      have h1 : (1 : K) = ∑ i : Fin n, (bO.repr 1 i : ℚ) • e i := by
        have := congrArg Subtype.val (bO.sum_repr 1).symm
        simpa [he_eq, zsmul_eq_mul, Algebra.smul_def] using this
      have h2 := congrArg (fun x => pBasis.repr x ⟨k, hk⟩) h1
      have h3 : pBasis.repr (1 : K) ⟨k, hk⟩ = if k = 0 then 1 else 0 := by
        have hp0 : pBasis ⟨0, hn_pos⟩ = (1 : K) := by rw [hpBasis_apply]; simp
        rw [← hp0, pBasis.repr_self, Finsupp.single_apply]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have hne : (⟨0, hn_pos⟩ : Fin n) ≠ ⟨k, hk⟩ := fun h => hk0 (congrArg Fin.val h).symm
          simp [hk0, hne]
      rw [h3, map_sum, finsupp_finset_sum_apply] at h2
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
      calc ∑ i : Fin n, (listGetZ oneVec i.val : ℚ) * (flatMat n Blist i.val k : ℚ)
          = (D : ℚ) * ∑ i : Fin n, (bO.repr 1 i : ℚ) * pBasis.repr (e i) ⟨k, hk⟩ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hvec_get 1 i, hB_get i ⟨k, hk⟩, hB_eq]
            ring
        _ = (D : ℚ) * (if k = 0 then 1 else 0) := by rw [← h2]
        _ = if k = 0 then (D : ℚ) else 0 := by split_ifs <;> ring
    · -- C * (b_i * b_j - D * ∑_k T_{i,j,k} b_k) = f * Q_{i,j}
      rw [allRangeB_eq_true_iff]; intro i hi
      rw [allRangeB_eq_true_iff]; intro j hj
      rw [allRangeB_eq_true_iff]; intro d hd
      rw [decide_eq_true_eq]
      apply Int.cast_injective (α := ℚ)
      have hq := congrArg (fun P => (Polynomial.C (Cscale : ℚ) * P).coeff d) (hqPoly_eq (⟨i, hi⟩, ⟨j, hj⟩))
      have hb_coeff : ∀ t : Fin n, ∀ s : ℕ, (bPoly t).coeff s =
          if s < n then (flatMat n Blist t.val s : ℚ) else 0 := fun t s => by
        dsimp only [bPoly]
        rw [poly_finset_sum_coeff]
        simp only [Polynomial.coeff_C_mul_X_pow]
        by_cases hs : s < n
        · rw [if_pos hs, Finset.sum_eq_single ⟨s, hs⟩]
          · simp [hB_get t ⟨s, hs⟩]
          · intro k _ hk; have hne : s ≠ k.val := fun h => hk (Fin.ext h.symm); simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hs]
          exact Finset.sum_eq_zero fun k _ => by simp [show s ≠ k.val by omega]
      have hq_coeff : ∀ s : ℕ, (Polynomial.C (Cscale : ℚ) * qPoly (⟨i, hi⟩, ⟨j, hj⟩)).coeff s =
          (flatQ n Qlist i j s : ℚ) := fun s => by
        rw [Polynomial.coeff_C_mul, hQ_get ⟨i, hi⟩ ⟨j, hj⟩ s]
        by_cases hs : s ≤ n
        · rw [dif_pos hs, hQ_eq ((⟨i, hi⟩, ⟨j, hj⟩), ⟨s, Nat.lt_succ_of_le hs⟩)]
        · rw [dif_neg hs, Int.cast_zero,
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hqPoly_deg (⟨i, hi⟩, ⟨j, hj⟩)) (by omega)),
            mul_zero]
      have hf_coeff : ∀ s : ℕ, (IntegralTest.qp fCoeffs).coeff s = (listGetZ fCoeffs s : ℚ) := fun s => by
        simp [IntegralTest.qp, IntegralTest.coeffZ, listGetZ]
      rw [mul_left_comm] at hq
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_mul,
        Polynomial.coeff_C_mul, poly_finset_sum_coeff, Polynomial.coeff_mul] at hq
      simp_rw [hq_coeff, Polynomial.coeff_C_mul, hb_coeff, hf_coeff] at hq
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => (if a < n then (flatMat n Blist i a : ℚ) else 0) *
            (if b < n then (flatMat n Blist j b : ℚ) else 0)) d,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => (listGetZ fCoeffs a : ℚ) * (flatQ n Qlist i j b : ℚ)) d,
        ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hq
      push_cast
      rw [sumRangeZ_eq_fin_sum, sumRangeZ_eq_fin_sum, sumRangeZ_eq_fin_sum]
      push_cast
      simpa [hT_get ⟨i, hi⟩ ⟨j, hj⟩, listGetZ, List.getD_eq_getElem?_getD] using hq
    · -- a * u = 1 + m * z0
      rw [allRangeB_eq_true_iff]; intro k hk
      rw [decide_eq_true_eq, sumRangeZ_eq_fin_sum]
      have hO_eq : (⟨a, ha⟩ : O) * ⟨u, huO⟩ = 1 + (m : ℤ) • (⟨z₀, hz₀O⟩ : O) := by
        apply Subtype.ext
        simpa [zsmul_eq_mul] using hau_eq
      have hrepr := congrArg (fun x => bO.repr x ⟨k, hk⟩) hO_eq
      have hLHS : bO.repr ((⟨a, ha⟩ : O) * ⟨u, huO⟩) ⟨k, hk⟩ =
          ∑ i : Fin n, ∑ j : Fin n, bO.repr ⟨a, ha⟩ i * bO.repr ⟨u, huO⟩ j * Tfn i j ⟨k, hk⟩ := by
        conv_lhs => rw [← bO.sum_repr ⟨a, ha⟩, ← bO.sum_repr ⟨u, huO⟩]
        rw [Finset.sum_mul, map_sum, finsupp_finset_sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, map_sum, finsupp_finset_sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul]
      rw [hLHS, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hrepr
      rw [show oneVec.getD k 0 = bO.repr 1 ⟨k, hk⟩ from hvec_get 1 ⟨k, hk⟩,
        show z0Vec.getD k 0 = bO.repr ⟨z₀, hz₀O⟩ ⟨k, hk⟩ from hvec_get ⟨z₀, hz₀O⟩ ⟨k, hk⟩,
        ← hrepr]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sumRangeZ_eq_fin_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show aVec.getD i.val 0 = bO.repr ⟨a, ha⟩ i from hvec_get ⟨a, ha⟩ i,
        show uVec.getD j.val 0 = bO.repr ⟨u, huO⟩ j from hvec_get ⟨u, huO⟩ j,
        hT_get i j ⟨k, hk⟩]
  -- 7. Norm agreement for `a` and all `zVec`.
  have he_mul_flat : ∀ i j : Fin n, e i * e j = ∑ k : Fin n, (flatTen n Tlist i.val j.val k.val : ℚ) • e k :=
    fun i j => by simpa [hT_get i j] using he_mul i j
  have hnorm_z : ∀ zVec : List ℤ,
      Algebra.norm ℚ (a + (m : K) * ∑ i : Fin n, (listGetZ zVec i.val : ℚ) • e i) = (reqNorm r zVec : ℚ) := by
    intro zVec
    have ha_eq : a = ∑ i : Fin n, (listGetZ aVec i.val : ℚ) • e i := by
      have h1 : a = ∑ i : Fin n, O.val ((bO.repr ⟨a, ha⟩ i) • bO i) := by
        have h0 := congrArg (O.val : O →+* K) (bO.sum_repr ⟨a, ha⟩).symm
        rw [map_sum] at h0
        exact h0
      rw [h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [he_eq, hvec_get ⟨a, ha⟩ i]
      simp [Algebra.smul_def, zsmul_eq_mul]
    have hsum : a + (m : K) * ∑ i : Fin n, (listGetZ zVec i.val : ℚ) • e i =
        ∑ i : Fin n, (listGetZ (vecAddScale n aVec (m : ℤ) zVec) i.val : ℚ) • e i := by
      rw [ha_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hget : listGetZ (vecAddScale n aVec (m : ℤ) zVec) i.val =
          listGetZ aVec i.val + (m : ℤ) * listGetZ zVec i.val := by
        unfold vecAddScale listGetZ
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [i.isLt])]
        simp
      rw [hget, Int.cast_add, Int.cast_mul, add_smul]
      congr 1
      rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc]; simp
    rw [hsum]
    simpa [reqNorm, hr_deg, reqT, reqA, reqMInt, rowGet, listGetZ, r] using
      norm_eq_reqNorm_of_basis n e Tlist he_mul_flat (vecAddScale n aVec (m : ℤ) zVec)
  refine ⟨r, hvalid, ?_, ?_, fun zVec => ?_⟩
  · simp [reqM, reqMInt, rowGet, listGetZ, r]
  · have h := hnorm_z []
    have h0 : ∑ i : Fin n, (listGetZ [] i.val : ℚ) • e i = 0 := by simp [listGetZ]
    rw [h0, mul_zero, add_zero] at h
    exact h
  · refine ⟨∑ i : Fin n, (listGetZ zVec i.val : ℚ) • e i, ?_, hnorm_z zVec⟩
    refine O.sum_mem fun i _ => ?_
    have : (listGetZ zVec i.val : ℚ) • e i = (listGetZ zVec i.val : ℤ) • (bO i : K) := by
      rw [he_eq, Algebra.smul_def, zsmul_eq_mul]; simp
    rw [this]
    exact O.smul_mem (bO i).2 _

end

end PrimeResidueSupply

