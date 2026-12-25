import Mathlib
import Conjectures.CenterManuscripts.SexticCompleteFamily.NormalParam
import Conjectures.CenterManuscripts.SexticCompleteFamily.Jets

/-! Standard points, finitely generated two-place subalgebra Asub = Rsub ⊓ Ap,
    and bidirectional equivalence with any quadratic system Qs with z 0 = e. -/

open Polynomial

namespace SCF
noncomputable section

/-! ## Sextic resultant predicate -/

def qPolyG {R : Type} [CommRing R] (P : Cfg) (e : ℕ) (x : R) : R[X] :=
  ((X - 1) * (X - 2)) ^ 2 * (X ^ 2 + C ((P.d : R) * (e : R)) * X + 1) -
    C ((P.a : R) + (P.d : R) * x) * X

def qPolyF {R : Type} [CommRing R] (P : Cfg) (y : R) : R[X] :=
  ((X - 1) * (X - 2)) ^ 3 - C ((P.b : R) + (P.d : R) * y) * X

def qq (P : Cfg) (e : ℕ) (x y : RatFunc ℚ) : Prop :=
  (qPolyG P e x).resultant (qPolyF P y) = 0

theorem qPolyG_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (P : Cfg) (e : ℕ) (x : R) :
    (qPolyG P e x).map φ = qPolyG P e (φ x) := by
  simp [qPolyG]

theorem qPolyF_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (P : Cfg) (y : R) :
    (qPolyF P y).map φ = qPolyF P (φ y) := by
  simp [qPolyF]

theorem qPolyG_natDeg {R : Type} [CommRing R] [IsDomain R] (P : Cfg) (e : ℕ) (x : R) :
    (qPolyG P e x).natDegree = 6 := by
  unfold qPolyG
  have hm1 : (X - 1 : R[X]).Monic := by rw [← C_1]; exact monic_X_sub_C (1 : R)
  have hm2 : (X - 2 : R[X]).Monic := by rw [← C_ofNat]; exact monic_X_sub_C (2 : R)
  have hmV : ((X - 1 : R[X]) * (X - 2)).Monic := hm1.mul hm2
  have d1 : (X - 1 : R[X]).natDegree = 1 := by rw [← C_1]; exact natDegree_X_sub_C (1 : R)
  have d2 : (X - 2 : R[X]).natDegree = 1 := by rw [← C_ofNat]; exact natDegree_X_sub_C (2 : R)
  have dV : ((X - 1 : R[X]) * (X - 2)).natDegree = 2 := by
    rw [hm1.natDegree_mul' hm2.ne_zero, d1, d2]
  have dQ : (X ^ 2 + C ((P.d : R) * (e : R)) * X + 1 : R[X]).natDegree = 2 := by
    have hnd : (X ^ 2 + C ((P.d : R) * (e : R)) * X : R[X]).natDegree = 2 := by
      rw [natDegree_add_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow 2
      · rw [natDegree_X_pow]
        refine lt_of_le_of_lt natDegree_mul_le ?_
        rw [natDegree_C, natDegree_X]; decide
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_one, hnd]; decide), hnd]
  have hQne : (X ^ 2 + C ((P.d : R) * (e : R)) * X + 1 : R[X]) ≠ 0 := by
    intro h; rw [h, natDegree_zero] at dQ; omega
  have h1 : (((X - 1 : R[X]) * (X - 2)) ^ 2 *
      (X ^ 2 + C ((P.d : R) * (e : R)) * X + 1)).natDegree = 6 := by
    rw [(hmV.pow 2).natDegree_mul' hQne, natDegree_pow, dV, dQ]
  have h2 : (C ((P.a : R) + (P.d : R) * x) * X).natDegree ≤ 1 := by
    refine le_trans natDegree_mul_le ?_; rw [natDegree_C, natDegree_X]
  rw [natDegree_sub_eq_left_of_natDegree_lt (by omega), h1]

theorem qq_res (P : Cfg) (k : ℕ) (e : ℕ) (xb yb : BB P k) (h : qq P e (io P k xb) (io P k yb)) :
    (qPolyG P e xb).resultant (qPolyF P yb) = 0 := by
  have := isDomainBB P k
  have := charZeroBB P k
  apply io_inj P k
  rw [map_zero, ← resultant_map_map, ← natDegree_map_eq_of_injective (io_inj P k),
    ← natDegree_map_eq_of_injective (io_inj P k), qPolyG_map, qPolyF_map]
  exact h

theorem qq_of_common_root (P : Cfg) (e : ℕ) (x y r : RatFunc ℚ)
    (hg : eval r (qPolyG P e x) = 0) (hf : eval r (qPolyF P y) = 0) : qq P e x y := by
  unfold qq
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant (qPolyG P e x) (qPolyF P y)
    le_rfl le_rfl (Or.inl (by rw [qPolyG_natDeg]; decide))
  have hev := congrArg (eval r) hpq
  simp only [eval_add, eval_mul, hg, hf, zero_mul, add_zero, eval_C] at hev
  exact hev.symm

/-! ## Subalgebra Rsub P k and standard points Un, Xn, Yn -/

def Cfg.q0 (P : Cfg) : ℤ := -(Classical.choose P.c0_mod_d)

theorem Cfg.q0_spec (P : Cfg) : P.d * P.q0 = 2 - 7 * P.c0 := by
  have h := Classical.choose_spec P.c0_mod_d
  unfold Cfg.q0; linarith

def Xb (P : Cfg) (k : ℕ) : BB P k := algebraMap ℤ[X] (BB P k) X

def wGPoly (P : Cfg) (k : ℕ) : ℤ[X] := C P.q0 - C (7 * P.d ^ (dd k - 1)) * X ^ dd k

def wG (P : Cfg) (k : ℕ) : BB P k :=
  algebraMap ℤ[X] (BB P k) (wGPoly P k) * (((gU P k)⁻¹ : (BB P k)ˣ) : BB P k)

theorem wG_spec (P : Cfg) (k : ℕ) :
    (P.d : BB P k) * wG P k + 7 = 2 * (((gU P k)⁻¹ : (BB P k)ˣ) : BB P k) := by
  have hd : dd k - 1 + 1 = dd k := Nat.sub_add_cancel (dd_pos k)
  have hpoly : C P.d * wGPoly P k = C 2 - C 7 * GG P k := by
    unfold wGPoly GG
    rw [TT_pow]
    have hdpow : P.d * (7 * P.d ^ (dd k - 1)) = 7 * P.d ^ dd k := by
      calc P.d * (7 * P.d ^ (dd k - 1)) = 7 * (P.d ^ (dd k - 1) * P.d) := by ring
        _ = 7 * P.d ^ (dd k - 1 + 1) := by rw [pow_succ]
        _ = 7 * P.d ^ dd k := by rw [hd]
    calc C P.d * (C P.q0 - C (7 * P.d ^ (dd k - 1)) * X ^ dd k)
        = C (P.d * P.q0) - C (P.d * (7 * P.d ^ (dd k - 1))) * X ^ dd k := by
          rw [mul_sub, ← mul_assoc, ← C_mul, ← C_mul]
      _ = C (2 - 7 * P.c0) - C (7 * P.d ^ dd k) * X ^ dd k := by rw [P.q0_spec, hdpow]
      _ = C 2 - C 7 * (C P.c0 + C (P.d ^ dd k) * X ^ dd k) := by
          rw [C_sub, C_mul, C_mul]; ring
  have hmul : (P.d : BB P k) * algebraMap ℤ[X] (BB P k) (wGPoly P k) = 2 - 7 * (gU P k : BB P k) := by
    have := congrArg (algebraMap ℤ[X] (BB P k)) hpoly
    simp only [map_mul, map_sub, map_ofNat] at this
    have hcd : algebraMap ℤ[X] (BB P k) (C P.d) = (P.d : BB P k) := by
      rw [show (C P.d : ℤ[X]) = (P.d : ℤ[X]) by simp, map_intCast]
    rw [hcd] at this
    rw [gU_val]
    exact this
  have hgi : (gU P k : BB P k) * (((gU P k)⁻¹ : (BB P k)ˣ) : BB P k) = 1 := Units.mul_inv (gU P k)
  unfold wG
  calc (P.d : BB P k) * (algebraMap ℤ[X] (BB P k) (wGPoly P k) * (((gU P k)⁻¹ : (BB P k)ˣ) : BB P k)) + 7
      = ((P.d : BB P k) * algebraMap ℤ[X] (BB P k) (wGPoly P k)) * (((gU P k)⁻¹ : (BB P k)ˣ) : BB P k) + 7 := by ring
    _ = (2 - 7 * (gU P k : BB P k)) * (((gU P k)⁻¹ : (BB P k)ˣ) : BB P k) + 7 := by rw [hmul]
    _ = 2 * (((gU P k)⁻¹ : (BB P k)ˣ) : BB P k) -
          7 * ((gU P k : BB P k) * (((gU P k)⁻¹ : (BB P k)ˣ) : BB P k)) + 7 := by ring
    _ = 2 * (((gU P k)⁻¹ : (BB P k)ˣ) : BB P k) := by rw [hgi]; ring

def Rgens (P : Cfg) (k : ℕ) : Finset (BB P k) := by
  classical
  exact {Xb P k, wG P k} ∪ Finset.univ.image (fun i : Fin k => (((fU P k i)⁻¹ : (BB P k)ˣ) : BB P k))

def Rsub (P : Cfg) (k : ℕ) : Subalgebra ℤ (BB P k) := Algebra.adjoin ℤ (Rgens P k : Set (BB P k))

theorem Xb_mem_Rsub (P : Cfg) (k : ℕ) : Xb P k ∈ Rsub P k :=
  Algebra.subset_adjoin (by simp [Rgens])

theorem wG_mem_Rsub (P : Cfg) (k : ℕ) : wG P k ∈ Rsub P k :=
  Algebra.subset_adjoin (by simp [Rgens])

theorem fU_inv_mem_Rsub (P : Cfg) (k : ℕ) (i : Fin k) :
    (((fU P k i)⁻¹ : (BB P k)ˣ) : BB P k) ∈ Rsub P k :=
  Algebra.subset_adjoin (by simp [Rgens])

theorem intCast_mem_Rsub (P : Cfg) (k : ℕ) (z : ℤ) : (z : BB P k) ∈ Rsub P k := by
  have hz := (Rsub P k).algebraMap_mem z
  rwa [eq_intCast] at hz

theorem alg_mem_Rsub (P : Cfg) (k : ℕ) (p : ℤ[X]) : algebraMap ℤ[X] (BB P k) p ∈ Rsub P k := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 h1 h2 => rw [map_add]; exact (Rsub P k).add_mem h1 h2
  | monomial e c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    have hc : algebraMap ℤ[X] (BB P k) (C c) = (c : BB P k) := by
      rw [show (C c : ℤ[X]) = (c : ℤ[X]) by simp, map_intCast]
    rw [hc]
    exact (Rsub P k).mul_mem (intCast_mem_Rsub P k c) ((Rsub P k).pow_mem (Xb_mem_Rsub P k) e)

theorem fU_mem_Rsub (P : Cfg) (k : ℕ) (i : Fin k) : (fU P k i : BB P k) ∈ Rsub P k := by
  rw [fU_val]; exact alg_mem_Rsub P k (FF P k i)

theorem gU_mem_Rsub (P : Cfg) (k : ℕ) : (gU P k : BB P k) ∈ Rsub P k := by
  rw [gU_val]; exact alg_mem_Rsub P k (GG P k)

theorem fU_zpow_mem_Rsub (P : Cfg) (k : ℕ) (i : Fin k) (z : ℤ) :
    ((fU P k i ^ z : (BB P k)ˣ) : BB P k) ∈ Rsub P k := by
  cases z with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    exact (Rsub P k).pow_mem (fU_mem_Rsub P k i) m
  | negSucc m =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    exact (Rsub P k).pow_mem (fU_inv_mem_Rsub P k i) (m + 1)

/-! ## Congruence modulo d in Rsub P k -/

def CongD (P : Cfg) (k : ℕ) (x y : BB P k) : Prop :=
  ∃ r ∈ Rsub P k, x - y = (P.d : BB P k) * r

theorem CongD.refl (P : Cfg) (k : ℕ) (x : BB P k) : CongD P k x x :=
  ⟨0, (Rsub P k).zero_mem, by simp⟩

theorem CongD.trans {P : Cfg} {k : ℕ} {x y z : BB P k}
    (h1 : CongD P k x y) (h2 : CongD P k y z) : CongD P k x z := by
  obtain ⟨r1, hr1, e1⟩ := h1
  obtain ⟨r2, hr2, e2⟩ := h2
  exact ⟨r1 + r2, (Rsub P k).add_mem hr1 hr2, by linear_combination e1 + e2⟩

theorem CongD.add {P : Cfg} {k : ℕ} {a b c e : BB P k}
    (h1 : CongD P k a c) (h2 : CongD P k b e) : CongD P k (a + b) (c + e) := by
  obtain ⟨r1, hr1, e1⟩ := h1
  obtain ⟨r2, hr2, e2⟩ := h2
  exact ⟨r1 + r2, (Rsub P k).add_mem hr1 hr2, by linear_combination e1 + e2⟩

theorem CongD.sub {P : Cfg} {k : ℕ} {a b c e : BB P k}
    (h1 : CongD P k a c) (h2 : CongD P k b e) : CongD P k (a - b) (c - e) := by
  obtain ⟨r1, hr1, e1⟩ := h1
  obtain ⟨r2, hr2, e2⟩ := h2
  exact ⟨r1 - r2, (Rsub P k).sub_mem hr1 hr2, by linear_combination e1 - e2⟩

theorem CongD.mul {P : Cfg} {k : ℕ} {a b c e : BB P k}
    (hb : b ∈ Rsub P k) (hc : c ∈ Rsub P k)
    (h1 : CongD P k a c) (h2 : CongD P k b e) : CongD P k (a * b) (c * e) := by
  obtain ⟨r1, hr1, e1⟩ := h1
  obtain ⟨r2, hr2, e2⟩ := h2
  refine ⟨r1 * b + c * r2, (Rsub P k).add_mem ((Rsub P k).mul_mem hr1 hb) ((Rsub P k).mul_mem hc hr2), ?_⟩
  linear_combination b * e1 + c * e2

theorem CongD.pow {P : Cfg} {k : ℕ} {a c : BB P k}
    (ha : a ∈ Rsub P k) (hc : c ∈ Rsub P k) (h : CongD P k a c) (m : ℕ) :
    CongD P k (a ^ m) (c ^ m) := by
  induction m with
  | zero => simp only [pow_zero]; exact CongD.refl P k 1
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul ha ((Rsub P k).pow_mem hc m) h

theorem CongD.of_int_dvd (P : Cfg) (k : ℕ) (x y : ℤ) (h : P.d ∣ x - y) :
    CongD P k (x : BB P k) (y : BB P k) := by
  obtain ⟨q, hq⟩ := h
  refine ⟨(q : BB P k), intCast_mem_Rsub P k q, ?_⟩
  have h1 := congrArg (Int.cast (R := BB P k)) hq
  simpa only [Int.cast_sub, Int.cast_mul] using h1

theorem fU_cong_one (P : Cfg) (k : ℕ) (i : Fin k) : CongD P k (fU P k i : BB P k) 1 := by
  have hp : 3 ^ (i : ℕ) - 1 + 1 = 3 ^ (i : ℕ) := Nat.sub_add_cancel (pow3_pos i)
  let q : ℤ[X] := C 2 * C (P.d ^ (3 ^ (i : ℕ) - 1)) * X ^ (3 ^ (i : ℕ)) * J1 P k * J2 P k
  have hpoly : FF P k i - 1 = C P.d * q := by
    unfold FF q
    rw [TT_pow]
    have hd : P.d * P.d ^ (3 ^ (i : ℕ) - 1) = P.d ^ (3 ^ (i : ℕ)) := by
      rw [mul_comm, ← pow_succ, hp]
    calc 1 + C 2 * (C (P.d ^ (3 ^ (i : ℕ))) * X ^ (3 ^ (i : ℕ))) * J1 P k * J2 P k - 1
        = C 2 * C (P.d ^ (3 ^ (i : ℕ))) * X ^ (3 ^ (i : ℕ)) * J1 P k * J2 P k := by ring
      _ = C P.d * (C 2 * C (P.d ^ (3 ^ (i : ℕ) - 1)) * X ^ (3 ^ (i : ℕ)) * J1 P k * J2 P k) := by
          rw [← hd, C_mul]; ring
  refine ⟨algebraMap ℤ[X] (BB P k) q, alg_mem_Rsub P k q, ?_⟩
  rw [fU_val]
  have := congrArg (algebraMap ℤ[X] (BB P k)) hpoly
  have hcd : algebraMap ℤ[X] (BB P k) (C P.d) = (P.d : BB P k) := by
    rw [show (C P.d : ℤ[X]) = (P.d : ℤ[X]) by simp, map_intCast]
  simpa only [map_sub, map_one, map_mul, hcd] using this

theorem fU_zpow_cong_one (P : Cfg) (k : ℕ) (i : Fin k) (z : ℤ) :
    CongD P k ((fU P k i ^ z : (BB P k)ˣ) : BB P k) 1 := by
  cases z with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    simpa only [one_pow] using (fU_cong_one P k i).pow (fU_mem_Rsub P k i) (Rsub P k).one_mem m
  | negSucc m =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    obtain ⟨r, hr, er⟩ := fU_cong_one P k i
    have hinv : CongD P k (((fU P k i)⁻¹ : (BB P k)ˣ) : BB P k) 1 := by
      refine ⟨-((((fU P k i)⁻¹ : (BB P k)ˣ) : BB P k) * r),
        (Rsub P k).neg_mem ((Rsub P k).mul_mem (fU_inv_mem_Rsub P k i) hr), ?_⟩
      have hmul : (((fU P k i)⁻¹ : (BB P k)ˣ) : BB P k) * (fU P k i : BB P k) = 1 :=
        Units.inv_mul (fU P k i)
      linear_combination -((((fU P k i)⁻¹ : (BB P k)ˣ) : BB P k)) * er + hmul
    simpa only [one_pow] using hinv.pow (fU_inv_mem_Rsub P k i) (Rsub P k).one_mem (m + 1)

theorem prod_fU_mem_Rsub (P : Cfg) (k : ℕ) (n : Fin k → ℤ) :
    (((∏ i : Fin k, fU P k i ^ n i : (BB P k)ˣ) : BB P k)) ∈ Rsub P k := by
  rw [Units.coe_prod]
  exact (Rsub P k).prod_mem fun i _ => fU_zpow_mem_Rsub P k i (n i)

theorem prod_fU_cong_one (P : Cfg) (k : ℕ) (n : Fin k → ℤ) :
    CongD P k (((∏ i : Fin k, fU P k i ^ n i : (BB P k)ˣ) : BB P k)) 1 := by
  classical
  rw [Units.coe_prod]
  have hgen : ∀ s : Finset (Fin k),
      CongD P k (∏ i ∈ s, ((fU P k i ^ n i : (BB P k)ˣ) : BB P k)) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact CongD.refl P k 1
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, ← one_mul (1 : BB P k)]
      exact (fU_zpow_cong_one P k a (n a)).mul
        ((Rsub P k).prod_mem fun i _ => fU_zpow_mem_Rsub P k i (n i))
        (Rsub P k).one_mem ih
  exact hgen Finset.univ

theorem gU_cong_c0 (P : Cfg) (k : ℕ) : CongD P k (gU P k : BB P k) (P.c0 : BB P k) := by
  have hd : dd k - 1 + 1 = dd k := Nat.sub_add_cancel (dd_pos k)
  let q : ℤ[X] := C (P.d ^ (dd k - 1)) * X ^ dd k
  have hpoly : GG P k - C P.c0 = C P.d * q := by
    unfold GG q
    rw [TT_pow]
    have hdp : P.d * P.d ^ (dd k - 1) = P.d ^ dd k := by rw [mul_comm, ← pow_succ, hd]
    calc C P.c0 + C (P.d ^ dd k) * X ^ dd k - C P.c0
        = C (P.d ^ dd k) * X ^ dd k := by ring
      _ = C P.d * (C (P.d ^ (dd k - 1)) * X ^ dd k) := by rw [← hdp, C_mul, mul_assoc]
  refine ⟨algebraMap ℤ[X] (BB P k) q, alg_mem_Rsub P k q, ?_⟩
  rw [gU_val]
  have := congrArg (algebraMap ℤ[X] (BB P k)) hpoly
  have hcd : algebraMap ℤ[X] (BB P k) (C P.d) = (P.d : BB P k) := by
    rw [show (C P.d : ℤ[X]) = (P.d : ℤ[X]) by simp, map_intCast]
  have hcc : algebraMap ℤ[X] (BB P k) (C P.c0) = (P.c0 : BB P k) := by
    rw [show (C P.c0 : ℤ[X]) = (P.c0 : ℤ[X]) by simp, map_intCast]
  simpa only [map_sub, map_mul, hcd, hcc] using this

def Un (P : Cfg) (k : ℕ) (n : Fin k → ℤ) : BB P k :=
  2 * (((gU P k)⁻¹ * ∏ i : Fin k, fU P k i ^ n i : (BB P k)ˣ) : BB P k)

def invUn2 (P : Cfg) (k : ℕ) (n : Fin k → ℤ) : BB P k :=
  ((gU P k * ∏ i : Fin k, fU P k i ^ (-n i) : (BB P k)ˣ) : BB P k)

theorem Un_mul_invUn2 (P : Cfg) (k : ℕ) (n : Fin k → ℤ) : Un P k n * invUn2 P k n = 2 := by
  unfold Un invUn2
  rw [mul_assoc, ← Units.val_mul]
  have h1 : ((gU P k)⁻¹ * ∏ i : Fin k, fU P k i ^ n i) *
      (gU P k * ∏ i : Fin k, fU P k i ^ (-n i)) = 1 := by
    rw [mul_mul_mul_comm, inv_mul_cancel, one_mul, ← Finset.prod_mul_distrib]
    simp
  rw [h1, Units.val_one, mul_one]

theorem Un_ne_zero (P : Cfg) (k : ℕ) (n : Fin k → ℤ) : Un P k n ≠ 0 := by
  have := charZeroBB P k
  intro h
  have := Un_mul_invUn2 P k n
  rw [h, zero_mul] at this
  exact (show (2 : BB P k) ≠ 0 by exact_mod_cast (by decide : (2 : ℕ) ≠ 0)) this.symm

theorem Un_mem_Rsub (P : Cfg) (k : ℕ) (n : Fin k → ℤ) : Un P k n ∈ Rsub P k := by
  unfold Un
  rw [Units.val_mul, ← mul_assoc, ← wG_spec]
  exact (Rsub P k).mul_mem ((Rsub P k).add_mem
    ((Rsub P k).mul_mem (intCast_mem_Rsub P k P.d) (wG_mem_Rsub P k))
    (ofNat_mem (Rsub P k) 7)) (prod_fU_mem_Rsub P k n)

theorem invUn2_mem_Rsub (P : Cfg) (k : ℕ) (n : Fin k → ℤ) : invUn2 P k n ∈ Rsub P k := by
  unfold invUn2
  rw [Units.val_mul]
  exact (Rsub P k).mul_mem (gU_mem_Rsub P k) (prod_fU_mem_Rsub P k (fun i => -n i))

theorem Un_cong_7 (P : Cfg) (k : ℕ) (n : Fin k → ℤ) : CongD P k (Un P k n) 7 := by
  unfold Un
  rw [Units.val_mul, ← mul_assoc, ← wG_spec]
  have h1 : CongD P k ((P.d : BB P k) * wG P k + 7) 7 := ⟨wG P k, wG_mem_Rsub P k, by ring⟩
  simpa only [mul_one] using h1.mul (prod_fU_mem_Rsub P k n) (ofNat_mem (Rsub P k) 7) (prod_fU_cong_one P k n)

theorem invUn2_cong_c0 (P : Cfg) (k : ℕ) (n : Fin k → ℤ) :
    CongD P k (invUn2 P k n) (P.c0 : BB P k) := by
  unfold invUn2
  rw [Units.val_mul, ← mul_one (P.c0 : BB P k)]
  exact (gU_cong_c0 P k).mul (prod_fU_mem_Rsub P k (fun i => -n i)) (intCast_mem_Rsub P k P.c0)
    (prod_fU_cong_one P k (fun i => -n i))

theorem dvd_y_const (P : Cfg) : P.d ∣ 5400 * (1 - P.c0) - P.b := by
  obtain ⟨qc, hqc⟩ := P.c0_mod_d
  obtain ⟨qb, hqb⟩ := P.hb_d
  have h7 : P.d ∣ 7 * (5400 * (1 - P.c0) - P.b) := by
    refine ⟨-5400 * qc - qb, ?_⟩
    have hc : 7 * P.c0 = 2 + P.d * qc := by linarith
    have hb : 7 * P.b = 27000 + P.d * qb := by linarith
    calc 7 * (5400 * (1 - P.c0) - P.b) = 37800 - 5400 * (7 * P.c0) - 7 * P.b := by ring
      _ = 37800 - 5400 * (2 + P.d * qc) - (27000 + P.d * qb) := by rw [hc, hb]
      _ = P.d * (-5400 * qc - qb) := by ring
  exact P.cop_7_d.symm.dvd_of_dvd_mul_left h7

theorem dvd_x_const (P : Cfg) : P.d ∣ 9000 * (1 - P.c0) - P.a := by
  obtain ⟨qc, hqc⟩ := P.c0_mod_d
  obtain ⟨qa, hqa⟩ := P.ha_d
  have h7 : P.d ∣ 7 * (9000 * (1 - P.c0) - P.a) := by
    refine ⟨-9000 * qc - qa, ?_⟩
    have hc : 7 * P.c0 = 2 + P.d * qc := by linarith
    have ha : 7 * P.a = 45000 + P.d * qa := by linarith
    calc 7 * (9000 * (1 - P.c0) - P.a) = 63000 - 9000 * (7 * P.c0) - 7 * P.a := by ring
      _ = 63000 - 9000 * (2 + P.d * qc) - (45000 + P.d * qa) := by rw [hc, ha]
      _ = P.d * (-9000 * qc - qa) := by ring
  exact P.cop_7_d.symm.dvd_of_dvd_mul_left h7

theorem exists_Yn (P : Cfg) (k : ℕ) (n : Fin k → ℤ) :
    ∃ y ∈ Rsub P k,
      ((Un P k n - 1) * (Un P k n - 2)) ^ 2 * (Un P k n - 1) * (1 - invUn2 P k n) -
        (P.b : BB P k) = (P.d : BB P k) * y := by
  have huR := Un_mem_Rsub P k n
  have hvR := invUn2_mem_Rsub P k n
  have hu1 : CongD P k (Un P k n - 1) 6 := by
    simpa [show (7 : BB P k) - 1 = 6 by norm_num] using (Un_cong_7 P k n).sub (CongD.refl P k 1)
  have hu2 : CongD P k (Un P k n - 2) 5 := by
    simpa [show (7 : BB P k) - 2 = 5 by norm_num] using (Un_cong_7 P k n).sub (CongD.refl P k 2)
  have hv1 : CongD P k (1 - invUn2 P k n) (1 - (P.c0 : BB P k)) :=
    (CongD.refl P k 1).sub (invUn2_cong_c0 P k n)
  have hV : CongD P k ((Un P k n - 1) * (Un P k n - 2)) 30 := by
    simpa [show (6 : BB P k) * 5 = 30 by norm_num] using
      hu1.mul ((Rsub P k).sub_mem huR (ofNat_mem _ 2)) (ofNat_mem _ 6) hu2
  have hV2 : CongD P k (((Un P k n - 1) * (Un P k n - 2)) ^ 2) 900 := by
    simpa [show (30 : BB P k) ^ 2 = 900 by norm_num] using
      hV.pow ((Rsub P k).mul_mem ((Rsub P k).sub_mem huR (Rsub P k).one_mem)
        ((Rsub P k).sub_mem huR (ofNat_mem _ 2))) (ofNat_mem _ 30) 2
  have hV21 : CongD P k (((Un P k n - 1) * (Un P k n - 2)) ^ 2 * (Un P k n - 1)) 5400 := by
    simpa [show (900 : BB P k) * 6 = 5400 by norm_num] using
      hV2.mul ((Rsub P k).sub_mem huR (Rsub P k).one_mem) (ofNat_mem _ 900) hu1
  have hprod : CongD P k
      (((Un P k n - 1) * (Un P k n - 2)) ^ 2 * (Un P k n - 1) * (1 - invUn2 P k n))
      ((5400 * (1 - P.c0) : ℤ) : BB P k) := by
    have h1 := hV21.mul ((Rsub P k).sub_mem (Rsub P k).one_mem hvR) (ofNat_mem _ 5400) hv1
    simpa only [Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_ofNat] using h1
  exact hprod.trans (CongD.of_int_dvd P k _ _ (dvd_y_const P))

def Yn (P : Cfg) (k : ℕ) (n : Fin k → ℤ) : BB P k := Classical.choose (exists_Yn P k n)

theorem Yn_mem_Rsub (P : Cfg) (k : ℕ) (n : Fin k → ℤ) : Yn P k n ∈ Rsub P k :=
  (Classical.choose_spec (exists_Yn P k n)).1

theorem Yn_raw (P : Cfg) (k : ℕ) (n : Fin k → ℤ) :
    ((Un P k n - 1) * (Un P k n - 2)) ^ 2 * (Un P k n - 1) * (1 - invUn2 P k n) -
      (P.b : BB P k) = (P.d : BB P k) * Yn P k n :=
  (Classical.choose_spec (exists_Yn P k n)).2

theorem Un_y (P : Cfg) (k : ℕ) (n : Fin k → ℤ) :
    Un P k n * ((P.b : BB P k) + (P.d : BB P k) * Yn P k n) =
      ((Un P k n - 1) * (Un P k n - 2)) ^ 3 := by
  have h1 := Yn_raw P k n
  have h2 := Un_mul_invUn2 P k n
  linear_combination Un P k n * (-h1) -
    ((Un P k n - 1) * (Un P k n - 2)) ^ 2 * (Un P k n - 1) * h2

theorem exists_Xn (P : Cfg) (k : ℕ) (e : ℕ) (n : Fin k → ℤ) :
    ∃ x ∈ Rsub P k,
      (Un P k n - 1) ^ 2 * (Un P k n - 2) * (1 - invUn2 P k n) *
        (Un P k n ^ 2 + ((P.d : BB P k) * (e : BB P k)) * Un P k n + 1) - (P.a : BB P k) =
        (P.d : BB P k) * x := by
  have huR := Un_mem_Rsub P k n
  have hvR := invUn2_mem_Rsub P k n
  have hu1 : CongD P k (Un P k n - 1) 6 := by
    simpa [show (7 : BB P k) - 1 = 6 by norm_num] using (Un_cong_7 P k n).sub (CongD.refl P k 1)
  have hu2 : CongD P k (Un P k n - 2) 5 := by
    simpa [show (7 : BB P k) - 2 = 5 by norm_num] using (Un_cong_7 P k n).sub (CongD.refl P k 2)
  have hv1 : CongD P k (1 - invUn2 P k n) (1 - (P.c0 : BB P k)) :=
    (CongD.refl P k 1).sub (invUn2_cong_c0 P k n)
  have hsq : CongD P k ((Un P k n - 1) ^ 2) 36 := by
    simpa [show (6 : BB P k) ^ 2 = 36 by norm_num] using
      hu1.pow ((Rsub P k).sub_mem huR (Rsub P k).one_mem) (ofNat_mem _ 6) 2
  have h36 : CongD P k ((Un P k n - 1) ^ 2 * (Un P k n - 2)) 180 := by
    simpa [show (36 : BB P k) * 5 = 180 by norm_num] using
      hsq.mul ((Rsub P k).sub_mem huR (ofNat_mem _ 2)) (ofNat_mem _ 36) hu2
  have h180 : CongD P k ((Un P k n - 1) ^ 2 * (Un P k n - 2) * (1 - invUn2 P k n))
      (180 * (1 - (P.c0 : BB P k))) :=
    h36.mul ((Rsub P k).sub_mem (Rsub P k).one_mem hvR) (ofNat_mem _ 180) hv1
  have hQ : CongD P k (Un P k n ^ 2 + ((P.d : BB P k) * (e : BB P k)) * Un P k n + 1) 50 := by
    have hu2' : CongD P k (Un P k n ^ 2) 49 := by
      simpa [show (7 : BB P k) ^ 2 = 49 by norm_num] using
        (Un_cong_7 P k n).pow huR (ofNat_mem _ 7) 2
    have hde : CongD P k (((P.d : BB P k) * (e : BB P k)) * Un P k n) 0 :=
      ⟨(e : BB P k) * Un P k n, (Rsub P k).mul_mem (natCast_mem (Rsub P k) e) huR, by ring⟩
    have h1 := (hu2'.add hde).add (CongD.refl P k 1)
    have h50 : (49 : BB P k) + 0 + 1 = 50 := by norm_num
    rwa [h50] at h1
  have hQR : Un P k n ^ 2 + ((P.d : BB P k) * (e : BB P k)) * Un P k n + 1 ∈ Rsub P k :=
    (Rsub P k).add_mem ((Rsub P k).add_mem ((Rsub P k).pow_mem huR 2)
      ((Rsub P k).mul_mem ((Rsub P k).mul_mem (intCast_mem_Rsub P k P.d)
        (natCast_mem (Rsub P k) e)) huR)) (Rsub P k).one_mem
  have h180R : 180 * (1 - (P.c0 : BB P k)) ∈ Rsub P k :=
    (Rsub P k).mul_mem (ofNat_mem _ 180) ((Rsub P k).sub_mem (Rsub P k).one_mem (intCast_mem_Rsub P k P.c0))
  have hprod : CongD P k
      ((Un P k n - 1) ^ 2 * (Un P k n - 2) * (1 - invUn2 P k n) *
        (Un P k n ^ 2 + ((P.d : BB P k) * (e : BB P k)) * Un P k n + 1))
      ((9000 * (1 - P.c0) : ℤ) : BB P k) := by
    have h1 := h180.mul hQR h180R hQ
    have h9 : (180 * (1 - (P.c0 : BB P k))) * 50 = ((9000 * (1 - P.c0) : ℤ) : BB P k) := by
      push_cast; ring
    rwa [h9] at h1
  exact hprod.trans (CongD.of_int_dvd P k _ _ (dvd_x_const P))

def Xn (P : Cfg) (k : ℕ) (e : ℕ) (n : Fin k → ℤ) : BB P k := Classical.choose (exists_Xn P k e n)

theorem Xn_mem_Rsub (P : Cfg) (k : ℕ) (e : ℕ) (n : Fin k → ℤ) : Xn P k e n ∈ Rsub P k :=
  (Classical.choose_spec (exists_Xn P k e n)).1

theorem Xn_raw (P : Cfg) (k : ℕ) (e : ℕ) (n : Fin k → ℤ) :
    (Un P k n - 1) ^ 2 * (Un P k n - 2) * (1 - invUn2 P k n) *
      (Un P k n ^ 2 + ((P.d : BB P k) * (e : BB P k)) * Un P k n + 1) - (P.a : BB P k) =
      (P.d : BB P k) * Xn P k e n :=
  (Classical.choose_spec (exists_Xn P k e n)).2

theorem Un_x (P : Cfg) (k : ℕ) (e : ℕ) (n : Fin k → ℤ) :
    Un P k n * ((P.a : BB P k) + (P.d : BB P k) * Xn P k e n) =
      ((Un P k n - 1) * (Un P k n - 2)) ^ 2 *
        (Un P k n ^ 2 + ((P.d : BB P k) * (e : BB P k)) * Un P k n + 1) := by
  have h1 := Xn_raw P k e n
  have h2 := Un_mul_invUn2 P k n
  linear_combination Un P k n * (-h1) -
    (Un P k n - 1) ^ 2 * (Un P k n - 2) *
      (Un P k n ^ 2 + ((P.d : BB P k) * (e : BB P k)) * Un P k n + 1) * h2

theorem Un_form (P : Cfg) (k : ℕ) (n : Fin k → ℤ) :
    ((1 : ℤ) : BB P k) * 2 ^ 1 *
      ((gU P k ^ (-1 : ℤ) * ∏ i, fU P k i ^ n i : (BB P k)ˣ) : BB P k) = Un P k n := by
  unfold Un; simp

theorem rho1_2_Un (P : Cfg) (k : ℕ) (n : Fin k → ℤ) :
    rho1 P k 2 (Un P k n) = mk1 P k 2 (1 + J1q P k * Lp1 k (-1) n) := by
  rw [← Un_form, rho1_2_unit]
  unfold ev1
  have h1 : ((1 : ℤ) : ℚ) * 2 ^ 1 * 2 ^ (-1 : ℤ) = 1 := by norm_num
  rw [h1, C_1, one_mul]

theorem rho2_2_Un (P : Cfg) (k : ℕ) (n : Fin k → ℤ) :
    rho2 P k 2 (Un P k n) = mk2 P k 2 (C 2 * (1 + J2q P k * Lp2 k n)) :=
  rho2_2_unit_Un P k n

theorem mk1_d_inv (P : Cfg) (k N : ℕ) :
    mk1 P k N (C (1 / (P.d : ℚ))) * (P.d : EN1 P k N) = 1 := by
  have hd : (P.d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr P.d_ne_zero
  rw [show (P.d : EN1 P k N) = mk1 P k N (C (P.d : ℚ)) by simp, ← map_mul, ← C_mul,
    one_div_mul_cancel hd, C_1, map_one]

theorem mk2_d_inv (P : Cfg) (k N : ℕ) :
    mk2 P k N (C (1 / (P.d : ℚ))) * (P.d : EN2 P k N) = 1 := by
  have hd : (P.d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr P.d_ne_zero
  rw [show (P.d : EN2 P k N) = mk2 P k N (C (P.d : ℚ)) by simp, ← map_mul, ← C_mul,
    one_div_mul_cancel hd, C_1, map_one]

theorem rho1_3_Yn (P : Cfg) (k : ℕ) (n : Fin k → ℤ) :
    rho1 P k 3 (Yn P k n) = mk1 P k 3 (C (-(P.b : ℚ) / (P.d : ℚ))) := by
  obtain ⟨M, hM⟩ := lift2_1 P k (rho1 P k 3 (Un P k n)) (Lp1 k (-1) n)
    (by rw [pr32_rho1, rho1_2_Un])
  have hy := jety1 P k (Un P k n) (Yn P k n) (Lp1 k (-1) n) M hM (Un_y P k n)
  rw [map_add, map_mul, map_intCast, map_intCast] at hy
  have hdi := mk1_d_inv P k 3
  calc rho1 P k 3 (Yn P k n)
      = mk1 P k 3 (C (1 / (P.d : ℚ))) * ((P.d : EN1 P k 3) * rho1 P k 3 (Yn P k n)) := by
          linear_combination -rho1 P k 3 (Yn P k n) * hdi
    _ = mk1 P k 3 (C (1 / (P.d : ℚ))) * (-(P.b : EN1 P k 3)) := by
          rw [show (P.d : EN1 P k 3) * rho1 P k 3 (Yn P k n) = -(P.b : EN1 P k 3) by
            linear_combination hy]
    _ = mk1 P k 3 (C (-(P.b : ℚ) / (P.d : ℚ))) := by
          rw [show -(P.b : EN1 P k 3) = mk1 P k 3 (C (-(P.b : ℚ))) by simp, ← map_mul, ← C_mul]
          congr 2; ring

theorem rho1_3_Xn (P : Cfg) (k : ℕ) (e : ℕ) (n : Fin k → ℤ) :
    rho1 P k 3 (Xn P k e n) = mk1 P k 3 (C (-(P.a : ℚ) / (P.d : ℚ)) +
      J1q P k ^ 2 * (C ((2 + (P.d : ℚ) * (e : ℚ)) / (P.d : ℚ)) * (Lp1 k (-1) n) ^ 2)) := by
  obtain ⟨M, hM⟩ := lift2_1 P k (rho1 P k 3 (Un P k n)) (Lp1 k (-1) n)
    (by rw [pr32_rho1, rho1_2_Un])
  have hx := jetx1 P k e (Un P k n) (Xn P k e n) (Lp1 k (-1) n) M hM (Un_x P k e n)
  rw [map_add, map_mul, map_intCast, map_intCast] at hx
  have hdi := mk1_d_inv P k 3
  calc rho1 P k 3 (Xn P k e n)
      = mk1 P k 3 (C (1 / (P.d : ℚ))) * ((P.d : EN1 P k 3) * rho1 P k 3 (Xn P k e n)) := by
          linear_combination -rho1 P k 3 (Xn P k e n) * hdi
    _ = mk1 P k 3 (C (1 / (P.d : ℚ))) *
          (mk1 P k 3 (J1q P k ^ 2 * (C (2 + (P.d : ℚ) * (e : ℚ)) * (Lp1 k (-1) n) ^ 2)) -
            (P.a : EN1 P k 3)) := by
          rw [show (P.d : EN1 P k 3) * rho1 P k 3 (Xn P k e n) =
              mk1 P k 3 (J1q P k ^ 2 * (C (2 + (P.d : ℚ) * (e : ℚ)) * (Lp1 k (-1) n) ^ 2)) -
                (P.a : EN1 P k 3) by linear_combination hx]
    _ = mk1 P k 3 (C (-(P.a : ℚ) / (P.d : ℚ)) +
          J1q P k ^ 2 * (C ((2 + (P.d : ℚ) * (e : ℚ)) / (P.d : ℚ)) * (Lp1 k (-1) n) ^ 2)) := by
          rw [show (P.a : EN1 P k 3) = mk1 P k 3 (C (P.a : ℚ)) by simp, ← map_sub, ← map_mul]
          congr 1
          have h1 : C (-(P.a : ℚ) / (P.d : ℚ)) = -(C (1 / (P.d : ℚ)) * C (P.a : ℚ)) := by
            rw [← C_mul, ← C_neg]; congr 1; ring
          have h2 : C ((2 + (P.d : ℚ) * (e : ℚ)) / (P.d : ℚ)) =
              C (1 / (P.d : ℚ)) * C (2 + (P.d : ℚ) * (e : ℚ)) := by
            rw [← C_mul]; congr 1; ring
          rw [h1, h2]; ring

theorem rho2_3_Yn (P : Cfg) (k : ℕ) (n : Fin k → ℤ) :
    rho2 P k 3 (Yn P k n) = mk2 P k 3 (C (-(P.b : ℚ) / (P.d : ℚ))) := by
  obtain ⟨M, hM⟩ := lift2_2 P k (rho2 P k 3 (Un P k n)) (Lp2 k n)
    (by rw [pr32_2_rho2, rho2_2_Un])
  have hy := jety2 P k (Un P k n) (Yn P k n) (Lp2 k n) M hM (Un_y P k n)
  rw [map_add, map_mul, map_intCast, map_intCast] at hy
  have hdi := mk2_d_inv P k 3
  calc rho2 P k 3 (Yn P k n)
      = mk2 P k 3 (C (1 / (P.d : ℚ))) * ((P.d : EN2 P k 3) * rho2 P k 3 (Yn P k n)) := by
          linear_combination -rho2 P k 3 (Yn P k n) * hdi
    _ = mk2 P k 3 (C (1 / (P.d : ℚ))) * (-(P.b : EN2 P k 3)) := by
          rw [show (P.d : EN2 P k 3) * rho2 P k 3 (Yn P k n) = -(P.b : EN2 P k 3) by
            linear_combination hy]
    _ = mk2 P k 3 (C (-(P.b : ℚ) / (P.d : ℚ))) := by
          rw [show -(P.b : EN2 P k 3) = mk2 P k 3 (C (-(P.b : ℚ))) by simp, ← map_mul, ← C_mul]
          congr 2; ring

theorem rho2_3_Xn (P : Cfg) (k : ℕ) (e : ℕ) (n : Fin k → ℤ) :
    rho2 P k 3 (Xn P k e n) = mk2 P k 3 (C (-(P.a : ℚ) / (P.d : ℚ)) +
      J2q P k ^ 2 * (C (2 * (5 + 2 * (P.d : ℚ) * (e : ℚ)) / (P.d : ℚ)) * (Lp2 k n) ^ 2)) := by
  obtain ⟨M, hM⟩ := lift2_2 P k (rho2 P k 3 (Un P k n)) (Lp2 k n)
    (by rw [pr32_2_rho2, rho2_2_Un])
  have hx := jetx2 P k e (Un P k n) (Xn P k e n) (Lp2 k n) M hM (Un_x P k e n)
  rw [map_add, map_mul, map_intCast, map_intCast] at hx
  have hdi := mk2_d_inv P k 3
  calc rho2 P k 3 (Xn P k e n)
      = mk2 P k 3 (C (1 / (P.d : ℚ))) * ((P.d : EN2 P k 3) * rho2 P k 3 (Xn P k e n)) := by
          linear_combination -rho2 P k 3 (Xn P k e n) * hdi
    _ = mk2 P k 3 (C (1 / (P.d : ℚ))) *
          (mk2 P k 3 (J2q P k ^ 2 * (C (2 * (5 + 2 * (P.d : ℚ) * (e : ℚ))) * (Lp2 k n) ^ 2)) -
            (P.a : EN2 P k 3)) := by
          rw [show (P.d : EN2 P k 3) * rho2 P k 3 (Xn P k e n) =
              mk2 P k 3 (J2q P k ^ 2 * (C (2 * (5 + 2 * (P.d : ℚ) * (e : ℚ))) * (Lp2 k n) ^ 2)) -
                (P.a : EN2 P k 3) by linear_combination hx]
    _ = mk2 P k 3 (C (-(P.a : ℚ) / (P.d : ℚ)) +
          J2q P k ^ 2 * (C (2 * (5 + 2 * (P.d : ℚ) * (e : ℚ)) / (P.d : ℚ)) * (Lp2 k n) ^ 2)) := by
          rw [show (P.a : EN2 P k 3) = mk2 P k 3 (C (P.a : ℚ)) by simp, ← map_sub, ← map_mul]
          congr 1
          have h1 : C (-(P.a : ℚ) / (P.d : ℚ)) = -(C (1 / (P.d : ℚ)) * C (P.a : ℚ)) := by
            rw [← C_mul, ← C_neg]; congr 1; ring
          have h2 : C (2 * (5 + 2 * (P.d : ℚ) * (e : ℚ)) / (P.d : ℚ)) =
              C (1 / (P.d : ℚ)) * C (2 * (5 + 2 * (P.d : ℚ) * (e : ℚ))) := by
            rw [← C_mul]; congr 1; ring
          rw [h1, h2]; ring

/-! ## Quadratic polynomial evaluation decomposition -/

theorem eval_quad_decomp {k : ℕ} (g : MvPolynomial (Fin k) ℤ) (hg : g.totalDegree ≤ 2)
    (n : Fin k → ℤ) :
    MvPolynomial.eval n g =
      g.coeff 0 +
      (∑ i : Fin k, g.coeff (Finsupp.single i 1) * n i) +
      (∑ i : Fin k, g.coeff (Finsupp.single i 2) * (n i) ^ 2) +
      (∑ i : Fin k, ∑ j : Fin k, if i < j then
        g.coeff (Finsupp.single i 1 + Finsupp.single j 1) * (n i * n j) else 0) := by
  classical
  let s0 : Finset (Fin k →₀ ℕ) := {0}
  let s1 : Finset (Fin k →₀ ℕ) := Finset.univ.image fun i : Fin k => Finsupp.single i 1
  let s2 : Finset (Fin k →₀ ℕ) := Finset.univ.image fun i : Fin k => Finsupp.single i 2
  let s11 : Finset (Fin k →₀ ℕ) :=
    (Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2).image
      fun p => Finsupp.single p.1 1 + Finsupp.single p.2 1
  have hdeg_sum : ∀ d : Fin k →₀ ℕ, d.sum (fun _ e => e) = ∑ i : Fin k, d i := fun d =>
    Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)
  have hsub : g.support ⊆ s0 ∪ s1 ∪ s2 ∪ s11 := by
    intro d hd
    have hle : ∑ i : Fin k, d i ≤ 2 := by
      have h1 : d.sum (fun _ e => e) ≤ g.totalDegree :=
        Finset.le_sup (f := fun t : Fin k →₀ ℕ => t.sum fun _ e => e) hd
      rw [hdeg_sum] at h1; exact h1.trans hg
    have h012 : ∑ i : Fin k, d i = 0 ∨ ∑ i : Fin k, d i = 1 ∨ ∑ i : Fin k, d i = 2 := by omega
    simp only [Finset.mem_union]
    rcases h012 with h0 | h1 | h2
    · left; left; left
      rw [Finset.mem_singleton]
      ext i
      have hle_i := Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
    · left; left; right
      have hex : ∃ i : Fin k, d i ≠ 0 := by
        by_contra hall; push Not at hall
        have := Finset.sum_eq_zero (s := Finset.univ) fun i _ => hall i; omega
      obtain ⟨i, hi⟩ := hex
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
      ext j
      have hsplit := Finset.add_sum_erase (s := Finset.univ) (f := fun l => d l) (Finset.mem_univ i)
      by_cases hji : j = i
      · subst hji; simp only [Finsupp.single_eq_same]; omega
      · have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        have hle_j := Finset.single_le_sum (f := fun l => d l) (fun _ _ => Nat.zero_le _) hj_mem
        rw [Finsupp.single_eq_of_ne hji]; omega
    · by_cases hex2 : ∃ i : Fin k, d i = 2
      · left; right
        obtain ⟨i, hi⟩ := hex2
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
        ext j
        have hsplit := Finset.add_sum_erase (s := Finset.univ) (f := fun l => d l) (Finset.mem_univ i)
        by_cases hji : j = i
        · subst hji; simp only [Finsupp.single_eq_same]; exact hi.symm
        · have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
          have hle_j := Finset.single_le_sum (f := fun l => d l) (fun _ _ => Nat.zero_le _) hj_mem
          rw [Finsupp.single_eq_of_ne hji]; omega
      · right
        push Not at hex2
        have hle1 : ∀ i : Fin k, d i ≤ 1 := fun i => by
          have hli := Finset.single_le_sum (f := fun l => d l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          have hne := hex2 i; omega
        have hex1 : ∃ i : Fin k, d i = 1 := by
          by_contra hall; push Not at hall
          have h0 : ∑ i : Fin k, d i = 0 := Finset.sum_eq_zero fun i _ => by have := hle1 i; have := hall i; omega
          omega
        obtain ⟨a, ha⟩ := hex1
        have hsum_erase : ∑ l ∈ Finset.univ.erase a, d l = 1 := by
          have hsplit := Finset.add_sum_erase (s := Finset.univ) (f := fun l => d l) (Finset.mem_univ a)
          omega
        have hex2' : ∃ b ∈ Finset.univ.erase a, d b = 1 := by
          by_contra hall; push Not at hall
          have h0 : ∑ l ∈ Finset.univ.erase a, d l = 0 :=
            Finset.sum_eq_zero fun l hl => by have := hle1 l; have := hall l hl; omega
          omega
        obtain ⟨b, hb_mem, hb⟩ := hex2'
        have hab_ne : b ≠ a := Finset.ne_of_mem_erase hb_mem
        have hrest : ∀ l : Fin k, l ≠ a → l ≠ b → d l = 0 := by
          intro l hla hlb
          have hl1 : l ∈ (Finset.univ.erase a).erase b :=
            Finset.mem_erase.mpr ⟨hlb, Finset.mem_erase.mpr ⟨hla, Finset.mem_univ l⟩⟩
          have hsplit := Finset.add_sum_erase (s := Finset.univ.erase a) (f := fun t => d t) hb_mem
          have hle_l := Finset.single_le_sum (f := fun t => d t) (fun _ _ => Nat.zero_le _) hl1
          omega
        have heq_ab : d = Finsupp.single a 1 + Finsupp.single b 1 := by
          ext l
          rw [Finsupp.add_apply]
          by_cases hla : l = a
          · subst hla; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hab_ne), add_zero, ha]
          · by_cases hlb : l = b
            · subst hlb; rw [Finsupp.single_eq_of_ne hab_ne, Finsupp.single_eq_same, zero_add, hb]
            · rw [Finsupp.single_eq_of_ne hla, Finsupp.single_eq_of_ne hlb, add_zero, hrest l hla hlb]
        rcases lt_or_gt_of_ne hab_ne with hba | hab
        · refine Finset.mem_image.mpr ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩, ?_⟩
          rw [heq_ab, add_comm]
        · refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, ?_⟩
          exact heq_ab.symm
  have hwt : ∀ d : Fin k →₀ ℕ,
      (d ∈ s0 → ∑ i, d i = 0) ∧
      (d ∈ s1 → ∑ i, d i = 1) ∧
      (d ∈ s2 → ∑ i, d i = 2 ∧ ∃ i, d i = 2) ∧
      (d ∈ s11 → ∑ i, d i = 2 ∧ ∀ i, d i ≤ 1) := by
    intro d
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hd; rw [Finset.mem_singleton] at hd; subst hd; simp
    · intro hd; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hd
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; rw [Finsupp.single_eq_of_ne hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro hd; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hd
      refine ⟨?_, i, by simp⟩
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; rw [Finsupp.single_eq_of_ne hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro hd; obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp hd
      dsimp only
      have hab : a < b := (Finset.mem_filter.mp hp).2
      have hne : a ≠ b := ne_of_lt hab
      refine ⟨?_, fun l => ?_⟩
      · simp only [Finsupp.add_apply, Finset.sum_add_distrib]
        have ha1 : ∑ l : Fin k, Finsupp.single a (1 : ℕ) l = 1 := by
          rw [Finset.sum_eq_single a] <;> simp (config := { contextual := true }) [Finsupp.single_eq_of_ne, eq_comm]
        have hb1 : ∑ l : Fin k, Finsupp.single b (1 : ℕ) l = 1 := by
          rw [Finset.sum_eq_single b] <;> simp (config := { contextual := true }) [Finsupp.single_eq_of_ne, eq_comm]
        omega
      · rw [Finsupp.add_apply]
        by_cases hla : l = a
        · subst hla; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne]; decide
        · by_cases hlb : l = b
          · subst hlb; rw [Finsupp.single_eq_of_ne (Ne.symm hne), Finsupp.single_eq_same]
          · rw [Finsupp.single_eq_of_ne hla, Finsupp.single_eq_of_ne hlb]; decide
  have hd01 : Disjoint s0 s1 := Finset.disjoint_left.mpr fun d h0 h1 => by
    have := (hwt d).1 h0; have := (hwt d).2.1 h1; omega
  have hd01_2 : Disjoint (s0 ∪ s1) s2 := Finset.disjoint_left.mpr fun d h01 h2 => by
    have := (hwt d).2.2.1 h2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have := (hwt d).1 h0; omega
    · have := (hwt d).2.1 h1; omega
  have hd012_11 : Disjoint (s0 ∪ s1 ∪ s2) s11 := Finset.disjoint_left.mpr fun d h012 h11 => by
    have ⟨hsum11, hle11⟩ := (hwt d).2.2.2 h11
    rcases Finset.mem_union.mp h012 with h01 | h2
    · rcases Finset.mem_union.mp h01 with h0 | h1
      · have := (hwt d).1 h0; omega
      · have := (hwt d).2.1 h1; omega
    · obtain ⟨_, i, hi⟩ := (hwt d).2.2.1 h2
      have := hle11 i; omega
  rw [MvPolynomial.eval_eq']
  rw [Finset.sum_subset hsub (fun d _ hd => by rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul])]
  rw [Finset.sum_union hd012_11, Finset.sum_union hd01_2, Finset.sum_union hd01]
  have hev0 : ∑ d ∈ s0, g.coeff d * ∏ i : Fin k, n i ^ d i = g.coeff 0 := by simp [s0]
  have hev1 : ∑ d ∈ s1, g.coeff d * ∏ i : Fin k, n i ^ d i =
      ∑ i : Fin k, g.coeff (Finsupp.single i 1) * n i := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hji; rw [Finsupp.single_eq_of_ne hji, pow_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro a _ b _ h
      have := DFunLike.congr_fun h a
      dsimp only at this
      by_contra hne
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at this
      omega
  have hev2 : ∑ d ∈ s2, g.coeff d * ∏ i : Fin k, n i ^ d i =
      ∑ i : Fin k, g.coeff (Finsupp.single i 2) * (n i) ^ 2 := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hji; rw [Finsupp.single_eq_of_ne hji, pow_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro a _ b _ h
      have := DFunLike.congr_fun h a
      dsimp only at this
      by_contra hne
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at this
      omega
  have hev11 : ∑ d ∈ s11, g.coeff d * ∏ i : Fin k, n i ^ d i =
      ∑ i : Fin k, ∑ j : Fin k, if i < j then
        g.coeff (Finsupp.single i 1 + Finsupp.single j 1) * (n i * n j) else 0 := by
    rw [Finset.sum_image]
    · rw [Finset.sum_filter, ← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hlt
      · congr 1
        have hne : p.1 ≠ p.2 := ne_of_lt hlt
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p.1)]
        have hp2 : p.2 ∈ Finset.univ.erase p.1 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p.2⟩
        rw [← Finset.mul_prod_erase _ _ hp2]
        have hrest : ∏ l ∈ (Finset.univ.erase p.1).erase p.2,
            n l ^ ((Finsupp.single p.1 1 + Finsupp.single p.2 1 : Fin k →₀ ℕ) l) = 1 :=
          Finset.prod_eq_one fun l hl => by
            have hl2 : l ≠ p.2 := Finset.ne_of_mem_erase hl
            have hl1 : l ≠ p.1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hl1,
              Finsupp.single_eq_of_ne hl2, add_zero, pow_zero]
        rw [hrest, mul_one, Finsupp.add_apply, Finsupp.add_apply,
          Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, add_zero, pow_one,
          Finsupp.single_eq_of_ne (Ne.symm hne), Finsupp.single_eq_same, zero_add, pow_one]
      · rfl
    · intro p hp q hq heq
      have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hq' : q.1 < q.2 := (Finset.mem_filter.mp hq).2
      have hp1 : p.1 = q.1 ∨ p.1 = q.2 := by
        have hv := DFunLike.congr_fun heq p.1
        dsimp only at hv
        rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (ne_of_lt hp'), add_zero] at hv
        by_contra hno; push Not at hno
        rw [Finsupp.single_eq_of_ne hno.1, Finsupp.single_eq_of_ne hno.2, add_zero] at hv
        omega
      have hp2 : p.2 = q.1 ∨ p.2 = q.2 := by
        have hv := DFunLike.congr_fun heq p.2
        dsimp only at hv
        rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne (ne_of_gt hp'),
          Finsupp.single_eq_same, zero_add] at hv
        by_contra hno; push Not at hno
        rw [Finsupp.single_eq_of_ne hno.1, Finsupp.single_eq_of_ne hno.2, add_zero] at hv
        omega
      rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
      · exfalso; rw [h1, h2] at hp'; exact lt_irrefl _ hp'
      · exact Prod.ext h1 h2
      · exfalso; rw [h1, h2] at hp'; exact lt_asymm hp' hq'
      · exfalso; rw [h1, h2] at hp'; exact lt_irrefl _ hp'
  rw [hev0, hev1, hev2, hev11]

/-! ## Two-place jet subalgebra Ap P k Qs -/

def polyCond (k : ℕ) (g : MvPolynomial (Fin k) ℤ) (v1 : ℚ[X]) : Prop :=
  4 * (g.coeff 0 : ℚ) * v1.coeff 0 -
  (∑ i : Fin k, (1 / 2 : ℚ) * (g.coeff (Finsupp.single i 1) : ℚ) * v1.coeff (3 ^ (i : ℕ))) +
  (∑ i : Fin k, (1 / 4 : ℚ) * (g.coeff (Finsupp.single i 2) : ℚ) * v1.coeff (2 * 3 ^ (i : ℕ))) +
  (∑ i : Fin k, ∑ j : Fin k, if i < j then
    (1 / 8 : ℚ) * (g.coeff (Finsupp.single i 1 + Finsupp.single j 1) : ℚ) *
      v1.coeff (3 ^ (i : ℕ) + 3 ^ (j : ℕ)) else 0) = 0

def eCond (P : Cfg) (v1 v2 : ℚ[X]) : Prop :=
  20 * v1.coeff 0 - v2.coeff 0 - (P.d : ℚ) * v1.coeff 1 - ((P.d : ℚ) / 8) * v2.coeff 1 = 0

def Pcond (P : Cfg) (k : ℕ) (Qs : List (MvPolynomial (Fin k) ℤ)) (v1 v2 : ℚ[X]) : Prop :=
  eCond P v1 v2 ∧ ∀ g ∈ Qs, polyCond k g v1

theorem Pcond_zero (P : Cfg) (k : ℕ) (Qs : List (MvPolynomial (Fin k) ℤ)) : Pcond P k Qs 0 0 := by
  refine ⟨by unfold eCond; simp, fun g _ => ?_⟩
  unfold polyCond; simp

theorem Pcond_add (P : Cfg) (k : ℕ) (Qs : List (MvPolynomial (Fin k) ℤ))
    {v1 v1' v2 v2' : ℚ[X]}
    (h1 : Pcond P k Qs v1 v2) (h2 : Pcond P k Qs v1' v2') :
    Pcond P k Qs (v1 + v1') (v2 + v2') := by
  refine ⟨?_, fun g hg => ?_⟩
  · have e1 := h1.1; have e2 := h2.1
    unfold eCond at e1 e2 ⊢
    simp only [coeff_add]; linear_combination e1 + e2
  · have p1 := h1.2 g hg; have p2 := h2.2 g hg
    unfold polyCond at p1 p2 ⊢
    have hs1 : (∑ i : Fin k, (1 / 2 : ℚ) * (g.coeff (Finsupp.single i 1) : ℚ) * (v1 + v1').coeff (3 ^ (i : ℕ))) =
        (∑ i : Fin k, (1 / 2 : ℚ) * (g.coeff (Finsupp.single i 1) : ℚ) * v1.coeff (3 ^ (i : ℕ))) +
        (∑ i : Fin k, (1 / 2 : ℚ) * (g.coeff (Finsupp.single i 1) : ℚ) * v1'.coeff (3 ^ (i : ℕ))) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => by rw [coeff_add]; ring
    have hs2 : (∑ i : Fin k, (1 / 4 : ℚ) * (g.coeff (Finsupp.single i 2) : ℚ) * (v1 + v1').coeff (2 * 3 ^ (i : ℕ))) =
        (∑ i : Fin k, (1 / 4 : ℚ) * (g.coeff (Finsupp.single i 2) : ℚ) * v1.coeff (2 * 3 ^ (i : ℕ))) +
        (∑ i : Fin k, (1 / 4 : ℚ) * (g.coeff (Finsupp.single i 2) : ℚ) * v1'.coeff (2 * 3 ^ (i : ℕ))) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => by rw [coeff_add]; ring
    have hs3 : (∑ i : Fin k, ∑ j : Fin k, if i < j then
          (1 / 8 : ℚ) * (g.coeff (Finsupp.single i 1 + Finsupp.single j 1) : ℚ) *
            (v1 + v1').coeff (3 ^ (i : ℕ) + 3 ^ (j : ℕ)) else 0) =
        (∑ i : Fin k, ∑ j : Fin k, if i < j then
          (1 / 8 : ℚ) * (g.coeff (Finsupp.single i 1 + Finsupp.single j 1) : ℚ) *
            v1.coeff (3 ^ (i : ℕ) + 3 ^ (j : ℕ)) else 0) +
        (∑ i : Fin k, ∑ j : Fin k, if i < j then
          (1 / 8 : ℚ) * (g.coeff (Finsupp.single i 1 + Finsupp.single j 1) : ℚ) *
            v1'.coeff (3 ^ (i : ℕ) + 3 ^ (j : ℕ)) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [coeff_add]; ring
      · ring
    rw [coeff_add, hs1, hs2, hs3]
    linear_combination p1 + p2

theorem Pcond_smul (P : Cfg) (k : ℕ) (Qs : List (MvPolynomial (Fin k) ℤ)) (c : ℚ)
    {v1 v2 : ℚ[X]} (h : Pcond P k Qs v1 v2) : Pcond P k Qs (C c * v1) (C c * v2) := by
  refine ⟨?_, fun g hg => ?_⟩
  · have e1 := h.1
    unfold eCond at e1 ⊢
    simp only [coeff_C_mul]; linear_combination c * e1
  · have p1 := h.2 g hg
    unfold polyCond at p1 ⊢
    have hs1 : (∑ i : Fin k, (1 / 2 : ℚ) * (g.coeff (Finsupp.single i 1) : ℚ) * (C c * v1).coeff (3 ^ (i : ℕ))) =
        c * ∑ i : Fin k, (1 / 2 : ℚ) * (g.coeff (Finsupp.single i 1) : ℚ) * v1.coeff (3 ^ (i : ℕ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by rw [coeff_C_mul]; ring
    have hs2 : (∑ i : Fin k, (1 / 4 : ℚ) * (g.coeff (Finsupp.single i 2) : ℚ) * (C c * v1).coeff (2 * 3 ^ (i : ℕ))) =
        c * ∑ i : Fin k, (1 / 4 : ℚ) * (g.coeff (Finsupp.single i 2) : ℚ) * v1.coeff (2 * 3 ^ (i : ℕ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by rw [coeff_C_mul]; ring
    have hs3 : (∑ i : Fin k, ∑ j : Fin k, if i < j then
          (1 / 8 : ℚ) * (g.coeff (Finsupp.single i 1 + Finsupp.single j 1) : ℚ) *
            (C c * v1).coeff (3 ^ (i : ℕ) + 3 ^ (j : ℕ)) else 0) =
        c * ∑ i : Fin k, ∑ j : Fin k, if i < j then
          (1 / 8 : ℚ) * (g.coeff (Finsupp.single i 1 + Finsupp.single j 1) : ℚ) *
            v1.coeff (3 ^ (i : ℕ) + 3 ^ (j : ℕ)) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [coeff_C_mul]; ring
      · ring
    rw [coeff_C_mul, hs1, hs2, hs3]
    linear_combination c * p1

def goodP (P : Cfg) (k : ℕ) (Qs : List (MvPolynomial (Fin k) ℤ))
    (z1 : EN1 P k 3) (z2 : EN2 P k 3) : Prop :=
  ∃ (γ : ℚ) (v1 v2 : ℚ[X]),
    v1.natDegree < dd k ∧ v2.natDegree < dd k ∧ Pcond P k Qs v1 v2 ∧
    z1 = mk1 P k 3 (C γ + J1q P k ^ 2 * v1) ∧ z2 = mk2 P k 3 (C γ + J2q P k ^ 2 * v2)

theorem goodP_C (P : Cfg) (k : ℕ) (Qs : List (MvPolynomial (Fin k) ℤ)) (γ : ℚ) :
    goodP P k Qs (mk1 P k 3 (C γ)) (mk2 P k 3 (C γ)) :=
  ⟨γ, 0, 0, by rw [natDegree_zero]; exact dd_pos k, by rw [natDegree_zero]; exact dd_pos k,
    Pcond_zero P k Qs, by simp, by simp⟩

theorem goodP_add (P : Cfg) (k : ℕ) (Qs : List (MvPolynomial (Fin k) ℤ))
    {a1 b1 : EN1 P k 3} {a2 b2 : EN2 P k 3}
    (ha : goodP P k Qs a1 a2) (hb : goodP P k Qs b1 b2) :
    goodP P k Qs (a1 + b1) (a2 + b2) := by
  obtain ⟨g1, v1, w1, d1, e1, p1, rfl, rfl⟩ := ha
  obtain ⟨g2, v2, w2, d2, e2, p2, rfl, rfl⟩ := hb
  refine ⟨g1 + g2, v1 + v2, w1 + w2,
    lt_of_le_of_lt (natDegree_add_le _ _) (max_lt d1 d2),
    lt_of_le_of_lt (natDegree_add_le _ _) (max_lt e1 e2),
    Pcond_add P k Qs p1 p2, ?_, ?_⟩
  · rw [← map_add, C_add]; congr 1; ring
  · rw [← map_add, C_add]; congr 1; ring

theorem goodP_mul (P : Cfg) (k : ℕ) (Qs : List (MvPolynomial (Fin k) ℤ))
    {a1 b1 : EN1 P k 3} {a2 b2 : EN2 P k 3}
    (ha : goodP P k Qs a1 a2) (hb : goodP P k Qs b1 b2) :
    goodP P k Qs (a1 * b1) (a2 * b2) := by
  obtain ⟨g1, v1, w1, d1, e1, p1, rfl, rfl⟩ := ha
  obtain ⟨g2, v2, w2, d2, e2, p2, rfl, rfl⟩ := hb
  refine ⟨g1 * g2, C g1 * v2 + C g2 * v1, C g1 * w2 + C g2 * w1,
    lt_of_le_of_lt (natDegree_add_le _ _)
      (max_lt (lt_of_le_of_lt (natDegree_C_mul_le _ _) d2)
        (lt_of_le_of_lt (natDegree_C_mul_le _ _) d1)),
    lt_of_le_of_lt (natDegree_add_le _ _)
      (max_lt (lt_of_le_of_lt (natDegree_C_mul_le _ _) e2)
        (lt_of_le_of_lt (natDegree_C_mul_le _ _) e1)),
    Pcond_add P k Qs (Pcond_smul P k Qs g1 p2) (Pcond_smul P k Qs g2 p1), ?_, ?_⟩
  · rw [← map_mul, mk1_eq_iff]
    exact ⟨J1q P k * v1 * v2, by rw [C_mul]; ring⟩
  · rw [← map_mul, mk2_eq_iff]
    exact ⟨J2q P k * w1 * w2, by rw [C_mul]; ring⟩

def Ap (P : Cfg) (k : ℕ) (Qs : List (MvPolynomial (Fin k) ℤ)) : Subalgebra ℤ (BB P k) :=
  { carrier := {b | goodP P k Qs (rho1 P k 3 b) (rho2 P k 3 b)}
    mul_mem' := fun ha hb => by
      change goodP P k Qs (rho1 P k 3 _) (rho2 P k 3 _)
      rw [map_mul, map_mul]
      exact goodP_mul P k Qs ha hb, add_mem' := fun ha hb => by
      change goodP P k Qs (rho1 P k 3 _) (rho2 P k 3 _)
      rw [map_add, map_add]
      exact goodP_add P k Qs ha hb
    algebraMap_mem' := fun r => by
      change goodP P k Qs (rho1 P k 3 (algebraMap ℤ (BB P k) r)) (rho2 P k 3 (algebraMap ℤ (BB P k) r))
      rw [eq_intCast, map_intCast, map_intCast]
      have h1 : (r : EN1 P k 3) = mk1 P k 3 (C (r : ℚ)) := by simp
      have h2 : (r : EN2 P k 3) = mk2 P k 3 (C (r : ℚ)) := by simp
      rw [h1, h2]
      exact goodP_C P k Qs r }

def Asub (P : Cfg) (k : ℕ) (Qs : List (MvPolynomial (Fin k) ℤ)) : Subalgebra ℤ (BB P k) :=
  Rsub P k ⊓ Ap P k Qs

/-! ## Finite generation of Asub via integral closure over A1_sub -/

private def Cfg.ub (P : Cfg) : ℤ := Classical.choose P.cop_b_d
private def Cfg.vb (P : Cfg) : ℤ := Classical.choose (Classical.choose_spec P.cop_b_d)

private lemma Cfg.ub_vb_spec (P : Cfg) : P.ub * P.b + P.vb * P.d = 1 :=
  Classical.choose_spec (Classical.choose_spec P.cop_b_d)

private def A1_y0 (P : Cfg) (k : ℕ) : BB P k := Yn P k 0
private def A1_lam (P : Cfg) (k : ℕ) : BB P k := (-P.ub : BB P k) * A1_y0 P k + (P.vb : BB P k)
private def A1_aX (P : Cfg) (k : ℕ) : BB P k :=
  ((Xb P k ^ dd k + ((P.c0 - 2 : ℤ) : BB P k) * A1_lam P k ^ dd k) *
    (Xb P k ^ dd k + ((P.c0 - 1 : ℤ) : BB P k) * A1_lam P k ^ dd k)) ^ 3
private def A1_aW (P : Cfg) (k : ℕ) : BB P k :=
  (wG P k + 6 * A1_lam P k) ^ 3 * (wG P k + 5 * A1_lam P k) ^ 3
private def A1_aF (P : Cfg) (k : ℕ) (i : Fin k) : BB P k :=
  ((((fU P k i)⁻¹ : (BB P k)ˣ) : BB P k) - 1) ^ 3

private def A1_gens (P : Cfg) (k : ℕ) : Finset (BB P k) := by
  classical
  exact {A1_y0 P k, A1_aX P k, A1_aW P k} ∪ Finset.univ.image (A1_aF P k)

private def A1_sub (P : Cfg) (k : ℕ) : Subalgebra ℤ (BB P k) :=
  Algebra.adjoin ℤ (A1_gens P k : Set (BB P k))

private lemma A1_sub_le_Rsub (P : Cfg) (k : ℕ) : A1_sub P k ≤ Rsub P k := by
  classical
  have hy0 : A1_y0 P k ∈ Rsub P k := Yn_mem_Rsub P k 0
  have hlam : A1_lam P k ∈ Rsub P k :=
    (Rsub P k).add_mem ((Rsub P k).mul_mem ((Rsub P k).neg_mem (intCast_mem_Rsub P k P.ub)) hy0)
      (intCast_mem_Rsub P k P.vb)
  rw [A1_sub, Algebra.adjoin_le_iff]
  intro b hb
  simp only [A1_gens, Finset.mem_coe, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and] at hb
  rcases hb with (rfl | rfl | rfl) | ⟨i, rfl⟩
  · exact hy0
  · refine (Rsub P k).pow_mem ((Rsub P k).mul_mem ?_ ?_) 3
    · exact (Rsub P k).add_mem ((Rsub P k).pow_mem (Xb_mem_Rsub P k) _)
        ((Rsub P k).mul_mem (intCast_mem_Rsub P k (P.c0 - 2)) ((Rsub P k).pow_mem hlam _))
    · exact (Rsub P k).add_mem ((Rsub P k).pow_mem (Xb_mem_Rsub P k) _)
        ((Rsub P k).mul_mem (intCast_mem_Rsub P k (P.c0 - 1)) ((Rsub P k).pow_mem hlam _))
  · exact (Rsub P k).mul_mem
      ((Rsub P k).pow_mem ((Rsub P k).add_mem (wG_mem_Rsub P k) ((Rsub P k).mul_mem (ofNat_mem _ 6) hlam)) 3)
      ((Rsub P k).pow_mem ((Rsub P k).add_mem (wG_mem_Rsub P k) ((Rsub P k).mul_mem (ofNat_mem _ 5) hlam)) 3)
  · exact (Rsub P k).pow_mem ((Rsub P k).sub_mem (fU_inv_mem_Rsub P k i) (Rsub P k).one_mem) 3

private lemma A1_sub_le_Ap (P : Cfg) (k : ℕ) (Qs : List (MvPolynomial (Fin k) ℤ)) :
    A1_sub P k ≤ Ap P k Qs := by
  classical
  have hd : (P.d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr P.d_ne_zero
  have huvq : (P.ub : ℚ) * (P.b : ℚ) + (P.vb : ℚ) * (P.d : ℚ) = 1 := by
    exact_mod_cast P.ub_vb_spec
  have hlam_val : -(P.ub : ℚ) * (-(P.b : ℚ) / (P.d : ℚ)) + (P.vb : ℚ) = 1 / (P.d : ℚ) := by
    field_simp [hd]; linarith
  have hy1 : rho1 P k 3 (A1_y0 P k) = mk1 P k 3 (C (-(P.b : ℚ) / (P.d : ℚ))) := rho1_3_Yn P k 0
  have hy2 : rho2 P k 3 (A1_y0 P k) = mk2 P k 3 (C (-(P.b : ℚ) / (P.d : ℚ))) := rho2_3_Yn P k 0
  have hlam1 : rho1 P k 3 (A1_lam P k) = mk1 P k 3 (C (1 / (P.d : ℚ))) := by
    simp only [A1_lam, map_add, map_mul, map_neg, map_intCast, hy1]
    rw [show -(P.ub : EN1 P k 3) = mk1 P k 3 (C (-(P.ub : ℚ))) by simp,
      show (P.vb : EN1 P k 3) = mk1 P k 3 (C (P.vb : ℚ)) by simp,
      ← map_mul, ← map_add, ← C_mul, ← C_add, hlam_val]
  have hlam2 : rho2 P k 3 (A1_lam P k) = mk2 P k 3 (C (1 / (P.d : ℚ))) := by
    simp only [A1_lam, map_add, map_mul, map_neg, map_intCast, hy2]
    rw [show -(P.ub : EN2 P k 3) = mk2 P k 3 (C (-(P.ub : ℚ))) by simp,
      show (P.vb : EN2 P k 3) = mk2 P k 3 (C (P.vb : ℚ)) by simp,
      ← map_mul, ← map_add, ← C_mul, ← C_add, hlam_val]
  have haX1 : rho1 P k 3 (A1_aX P k) = 0 := by
    have hfac : rho1 P k 3 (Xb P k ^ dd k + ((P.c0 - 2 : ℤ) : BB P k) * A1_lam P k ^ dd k) =
        mk1 P k 3 (C ((1 / (P.d : ℚ)) ^ dd k)) * mk1 P k 3 (J1q P k) := by
      simp only [Xb, map_add, map_mul, map_pow, map_intCast, rho1_X, hlam1]
      rw [show ((P.c0 - 2 : ℤ) : EN1 P k 3) = mk1 P k 3 (C ((P.c0 : ℚ) - 2)) by simp [map_ofNat],
        ← map_mul (mk1 P k 3), ← map_pow (mk1 P k 3), ← map_pow (mk1 P k 3),
        ← map_mul (mk1 P k 3), ← map_add (mk1 P k 3), ← map_mul (mk1 P k 3)]
      congr 1
      rw [J1q_eq_add, mul_pow, ← C_pow]; ring
    unfold A1_aX
    rw [map_pow, map_mul, hfac, mul_pow, mul_pow, mk1_J_pow, mul_zero, zero_mul]
  have haX2 : rho2 P k 3 (A1_aX P k) = 0 := by
    have hfac : rho2 P k 3 (Xb P k ^ dd k + ((P.c0 - 1 : ℤ) : BB P k) * A1_lam P k ^ dd k) =
        mk2 P k 3 (C ((1 / (P.d : ℚ)) ^ dd k)) * mk2 P k 3 (J2q P k) := by
      simp only [Xb, map_add, map_mul, map_pow, map_intCast, rho2_X, hlam2]
      rw [show ((P.c0 - 1 : ℤ) : EN2 P k 3) = mk2 P k 3 (C ((P.c0 : ℚ) - 1)) by simp,
        ← map_mul (mk2 P k 3), ← map_pow (mk2 P k 3), ← map_pow (mk2 P k 3),
        ← map_mul (mk2 P k 3), ← map_add (mk2 P k 3), ← map_mul (mk2 P k 3)]
      congr 1
      rw [J2q_eq_add, mul_pow, ← C_pow]; ring
    unfold A1_aX
    rw [map_pow, map_mul, hfac, mul_pow, mul_pow, mk2_J_pow, mul_zero, mul_zero]
  have hdi1 := mk1_d_inv P k 3
  have hdi2 := mk2_d_inv P k 3
  have haW1 : rho1 P k 3 (A1_aW P k) = 0 := by
    have hgi : (gU P k : BB P k) * (((gU P k)⁻¹ : (BB P k)ˣ) : BB P k) = 1 := Units.mul_inv (gU P k)
    have hdiff : (P.d : BB P k) * (wG P k + 6 * A1_lam P k) =
        2 * (((gU P k)⁻¹ : (BB P k)ˣ) : BB P k) - 7 + 6 * ((P.d : BB P k) * A1_lam P k) := by
      linear_combination wG_spec P k
    have hg1 : rho1 P k 3 (gU P k) * rho1 P k 3 (((gU P k)⁻¹ : (BB P k)ˣ) : BB P k) = 1 := by
      rw [← map_mul, hgi, map_one]
    rw [rho1_gU] at hg1
    have h2ginv : 2 * rho1 P k 3 (((gU P k)⁻¹ : (BB P k)ˣ) : BB P k) - 1 =
        -(mk1 P k 3 (J1q P k) * rho1 P k 3 (((gU P k)⁻¹ : (BB P k)ˣ) : BB P k)) := by
      have h2 : mk1 P k 3 (C 2 + J1q P k) = 2 + mk1 P k 3 (J1q P k) := by
        rw [map_add]; simp [map_ofNat]
      rw [h2] at hg1; linear_combination hg1
    have hr1 : (P.d : EN1 P k 3) * rho1 P k 3 (wG P k + 6 * A1_lam P k) =
        -(mk1 P k 3 (J1q P k) * rho1 P k 3 (((gU P k)⁻¹ : (BB P k)ˣ) : BB P k)) := by
      have hc := congrArg (rho1 P k 3) hdiff
      simp only [map_mul, map_add, map_sub, map_intCast, map_ofNat, hlam1] at hc
      have hdl : (P.d : EN1 P k 3) * mk1 P k 3 (C (1 / (P.d : ℚ))) = 1 := by
        rw [mul_comm]; exact hdi1
      rw [hdl] at hc
      rw [map_add, map_mul, map_ofNat, hlam1]
      linear_combination hc + h2ginv
    have hbase : rho1 P k 3 (wG P k + 6 * A1_lam P k) =
        (-mk1 P k 3 (C (1 / (P.d : ℚ))) * rho1 P k 3 (((gU P k)⁻¹ : (BB P k)ˣ) : BB P k)) *
          mk1 P k 3 (J1q P k) := by
      calc rho1 P k 3 (wG P k + 6 * A1_lam P k)
          = mk1 P k 3 (C (1 / (P.d : ℚ))) *
              ((P.d : EN1 P k 3) * rho1 P k 3 (wG P k + 6 * A1_lam P k)) := by
              linear_combination -rho1 P k 3 (wG P k + 6 * A1_lam P k) * hdi1
        _ = (-mk1 P k 3 (C (1 / (P.d : ℚ))) * rho1 P k 3 (((gU P k)⁻¹ : (BB P k)ˣ) : BB P k)) *
              mk1 P k 3 (J1q P k) := by rw [hr1]; ring
    unfold A1_aW
    rw [map_mul, map_pow, hbase, mul_pow, mk1_J_pow, mul_zero, zero_mul]
  have haW2 : rho2 P k 3 (A1_aW P k) = 0 := by
    have hgi : (gU P k : BB P k) * (((gU P k)⁻¹ : (BB P k)ˣ) : BB P k) = 1 := Units.mul_inv (gU P k)
    have hdiff : (P.d : BB P k) * (wG P k + 5 * A1_lam P k) =
        2 * (((gU P k)⁻¹ : (BB P k)ˣ) : BB P k) - 7 + 5 * ((P.d : BB P k) * A1_lam P k) := by
      linear_combination wG_spec P k
    have hg2 : rho2 P k 3 (gU P k) * rho2 P k 3 (((gU P k)⁻¹ : (BB P k)ˣ) : BB P k) = 1 := by
      rw [← map_mul, hgi, map_one]
    rw [rho2_gU] at hg2
    have h2ginv : 2 * rho2 P k 3 (((gU P k)⁻¹ : (BB P k)ˣ) : BB P k) - 2 =
        -(2 * mk2 P k 3 (J2q P k) * rho2 P k 3 (((gU P k)⁻¹ : (BB P k)ˣ) : BB P k)) := by
      have h2 : mk2 P k 3 (1 + J2q P k) = 1 + mk2 P k 3 (J2q P k) := by rw [map_add, map_one]
      rw [h2] at hg2; linear_combination 2 * hg2
    have hr2 : (P.d : EN2 P k 3) * rho2 P k 3 (wG P k + 5 * A1_lam P k) =
        -(2 * mk2 P k 3 (J2q P k) * rho2 P k 3 (((gU P k)⁻¹ : (BB P k)ˣ) : BB P k)) := by
      have hc := congrArg (rho2 P k 3) hdiff
      simp only [map_mul, map_add, map_sub, map_intCast, map_ofNat, hlam2] at hc
      have hdl : (P.d : EN2 P k 3) * mk2 P k 3 (C (1 / (P.d : ℚ))) = 1 := by
        rw [mul_comm]; exact hdi2
      rw [hdl] at hc
      rw [map_add, map_mul, map_ofNat, hlam2]
      linear_combination hc + h2ginv
    have hbase : rho2 P k 3 (wG P k + 5 * A1_lam P k) =
        (-2 * mk2 P k 3 (C (1 / (P.d : ℚ))) * rho2 P k 3 (((gU P k)⁻¹ : (BB P k)ˣ) : BB P k)) *
          mk2 P k 3 (J2q P k) := by
      calc rho2 P k 3 (wG P k + 5 * A1_lam P k)
          = mk2 P k 3 (C (1 / (P.d : ℚ))) *
              ((P.d : EN2 P k 3) * rho2 P k 3 (wG P k + 5 * A1_lam P k)) := by
              linear_combination -rho2 P k 3 (wG P k + 5 * A1_lam P k) * hdi2
        _ = (-2 * mk2 P k 3 (C (1 / (P.d : ℚ))) * rho2 P k 3 (((gU P k)⁻¹ : (BB P k)ˣ) : BB P k)) *
              mk2 P k 3 (J2q P k) := by rw [hr2]; ring
    unfold A1_aW
    rw [map_mul, map_pow, map_pow, hbase, mul_pow, mk2_J_pow, mul_zero, mul_zero]
  have haF1 : ∀ i : Fin k, rho1 P k 3 (A1_aF P k i) = 0 := fun i => by
    have hFi : (fU P k i : BB P k) * (((fU P k i)⁻¹ : (BB P k)ˣ) : BB P k) = 1 :=
      Units.mul_inv (fU P k i)
    have hdiff : (((fU P k i)⁻¹ : (BB P k)ˣ) : BB P k) - 1 =
        -(algebraMap ℤ[X] (BB P k) (C 2 * TT P ^ (3 ^ (i : ℕ)) * J2 P k) *
          (((fU P k i)⁻¹ : (BB P k)ˣ) : BB P k)) * algebraMap ℤ[X] (BB P k) (J1 P k) := by
      have hFF : (fU P k i : BB P k) = 1 +
          algebraMap ℤ[X] (BB P k) (C 2 * TT P ^ (3 ^ (i : ℕ)) * J2 P k) *
            algebraMap ℤ[X] (BB P k) (J1 P k) := by
        rw [fU_val, FF, map_add, map_one, ← map_mul]; congr 2; ring
      rw [hFF] at hFi; linear_combination hFi
    unfold A1_aF
    rw [map_pow, hdiff, map_mul, rho1_alg, rho0_J1, mul_pow, mk1_J_pow, mul_zero]
  have haF2 : ∀ i : Fin k, rho2 P k 3 (A1_aF P k i) = 0 := fun i => by
    have hFi : (fU P k i : BB P k) * (((fU P k i)⁻¹ : (BB P k)ˣ) : BB P k) = 1 :=
      Units.mul_inv (fU P k i)
    have hdiff : (((fU P k i)⁻¹ : (BB P k)ˣ) : BB P k) - 1 =
        -(algebraMap ℤ[X] (BB P k) (C 2 * TT P ^ (3 ^ (i : ℕ)) * J1 P k) *
          (((fU P k i)⁻¹ : (BB P k)ˣ) : BB P k)) * algebraMap ℤ[X] (BB P k) (J2 P k) := by
      have hFF : (fU P k i : BB P k) = 1 +
          algebraMap ℤ[X] (BB P k) (C 2 * TT P ^ (3 ^ (i : ℕ)) * J1 P k) *
            algebraMap ℤ[X] (BB P k) (J2 P k) := by
        rw [fU_val, FF, map_add, map_one, ← map_mul]
      rw [hFF] at hFi; linear_combination hFi
    unfold A1_aF
    rw [map_pow, hdiff, map_mul, rho2_alg, rho0_J2, mul_pow, mk2_J_pow, mul_zero]
  rw [A1_sub, Algebra.adjoin_le_iff]
  intro b hb
  simp only [A1_gens, Finset.mem_coe, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and] at hb
  rcases hb with (rfl | rfl | rfl) | ⟨i, rfl⟩
  · change goodP P k Qs (rho1 P k 3 (A1_y0 P k)) (rho2 P k 3 (A1_y0 P k))
    rw [hy1, hy2]; exact goodP_C P k Qs _
  · change goodP P k Qs (rho1 P k 3 (A1_aX P k)) (rho2 P k 3 (A1_aX P k))
    rw [haX1, haX2, show (0 : EN1 P k 3) = mk1 P k 3 (C 0) by simp,
      show (0 : EN2 P k 3) = mk2 P k 3 (C 0) by simp]
    exact goodP_C P k Qs 0
  · change goodP P k Qs (rho1 P k 3 (A1_aW P k)) (rho2 P k 3 (A1_aW P k))
    rw [haW1, haW2, show (0 : EN1 P k 3) = mk1 P k 3 (C 0) by simp,
      show (0 : EN2 P k 3) = mk2 P k 3 (C 0) by simp]
    exact goodP_C P k Qs 0
  · change goodP P k Qs (rho1 P k 3 (A1_aF P k i)) (rho2 P k 3 (A1_aF P k i))
    rw [haF1 i, haF2 i, show (0 : EN1 P k 3) = mk1 P k 3 (C 0) by simp,
      show (0 : EN2 P k 3) = mk2 P k 3 (C 0) by simp]
    exact goodP_C P k Qs 0

theorem Asub_fg (P : Cfg) (k : ℕ) (Qs : List (MvPolynomial (Fin k) ℤ)) : (Asub P k Qs).FG := by
  classical
  have := isDomainBB P k
  have hA1_le_R : A1_sub P k ≤ Rsub P k := A1_sub_le_Rsub P k
  have hA1_le_A : A1_sub P k ≤ Asub P k Qs := le_inf hA1_le_R (A1_sub_le_Ap P k Qs)
  have hFT_Z : Algebra.FiniteType ℤ (A1_sub P k) := by
    let S : Finset (A1_sub P k) :=
      (A1_gens P k).attach.image fun x => ⟨x.1, Algebra.subset_adjoin x.2⟩
    refine ⟨⟨S, ?_⟩⟩
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hle : A1_sub P k ≤ (Algebra.adjoin ℤ (S : Set (A1_sub P k))).map (A1_sub P k).val := by
      conv_lhs => unfold A1_sub
      rw [Algebra.adjoin_le_iff]
      intro y hy
      exact ⟨⟨y, Algebra.subset_adjoin hy⟩,
        Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩)), rfl⟩
    obtain ⟨y, hy, hyx⟩ := hle hx
    rwa [show (⟨x, hx⟩ : A1_sub P k) = y from Subtype.ext hyx.symm]
  have hNoeth : IsNoetherianRing (A1_sub P k) :=
    Algebra.FiniteType.isNoetherianRing ℤ (A1_sub P k)
  let inc : A1_sub P k →+* Rsub P k := Subalgebra.inclusion hA1_le_R
  let : Algebra (A1_sub P k) (Rsub P k) := inc.toAlgebra
  have hval_alg : ∀ (c : A1_sub P k), ((algebraMap (A1_sub P k) (Rsub P k) c : Rsub P k) : BB P k) = c.1 :=
    fun _ => rfl
  have hy0_A1 : A1_y0 P k ∈ A1_sub P k := Algebra.subset_adjoin (by simp [A1_gens])
  have int_A1 : ∀ z : ℤ, (z : BB P k) ∈ A1_sub P k := fun z => by
    have hz := (A1_sub P k).algebraMap_mem z; rwa [eq_intCast] at hz
  have hlam_A1 : A1_lam P k ∈ A1_sub P k :=
    (A1_sub P k).add_mem ((A1_sub P k).mul_mem ((A1_sub P k).neg_mem (int_A1 P.ub)) hy0_A1)
      (int_A1 P.vb)
  have haX_A1 : A1_aX P k ∈ A1_sub P k := Algebra.subset_adjoin (by simp [A1_gens])
  have haW_A1 : A1_aW P k ∈ A1_sub P k := Algebra.subset_adjoin (by simp [A1_gens])
  have haF_A1 : ∀ i : Fin k, A1_aF P k i ∈ A1_sub P k := fun i =>
    Algebra.subset_adjoin (by simp [A1_gens])
  have hX_int : IsIntegral (A1_sub P k) (⟨Xb P k, Xb_mem_Rsub P k⟩ : Rsub P k) := by
    let c1 : A1_sub P k := ⟨((P.c0 - 2 : ℤ) : BB P k) * A1_lam P k ^ dd k,
      (A1_sub P k).mul_mem (int_A1 (P.c0 - 2)) ((A1_sub P k).pow_mem hlam_A1 _)⟩
    let c2 : A1_sub P k := ⟨((P.c0 - 1 : ℤ) : BB P k) * A1_lam P k ^ dd k,
      (A1_sub P k).mul_mem (int_A1 (P.c0 - 1)) ((A1_sub P k).pow_mem hlam_A1 _)⟩
    let p1 : Polynomial (A1_sub P k) := X ^ dd k + C c1
    let p2 : Polynomial (A1_sub P k) := X ^ dd k + C c2
    have hm1 : p1.Monic :=
      (monic_X_pow (dd k)).add_of_left
        (by rw [degree_X_pow]; exact lt_of_le_of_lt degree_C_le (by exact_mod_cast dd_pos k))
    have hm2 : p2.Monic :=
      (monic_X_pow (dd k)).add_of_left
        (by rw [degree_X_pow]; exact lt_of_le_of_lt degree_C_le (by exact_mod_cast dd_pos k))
    have hm12 : (p1 * p2).Monic := hm1.mul hm2
    have hdeg2 : p2.natDegree = dd k := by
      unfold p2
      rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
      rw [natDegree_C, natDegree_X_pow]; exact dd_pos k
    have hdeg12 : 0 < (p1 * p2).natDegree := by
      rw [hm1.natDegree_mul' hm2.ne_zero, hdeg2]
      have := dd_pos k; omega
    refine ⟨(p1 * p2) ^ 3 - C ⟨A1_aX P k, haX_A1⟩, ?_, ?_⟩
    · apply (hm12.pow 3).sub_of_left
      rw [degree_pow, degree_eq_natDegree hm12.ne_zero, nsmul_eq_mul]
      exact lt_of_le_of_lt degree_C_le (by exact_mod_cast (by omega : 0 < 3 * (p1 * p2).natDegree))
    · simp only [eval₂_sub, eval₂_pow, eval₂_mul, eval₂_add, eval₂_C, eval₂_X, p1, p2]
      apply Subtype.ext
      simp only [Subalgebra.coe_sub, Subalgebra.coe_pow, Subalgebra.coe_mul, Subalgebra.coe_add,
        Subalgebra.coe_zero, hval_alg, c1, c2]
      exact sub_self (A1_aX P k)
  have hW_int : IsIntegral (A1_sub P k) (⟨wG P k, wG_mem_Rsub P k⟩ : Rsub P k) := by
    let c6 : A1_sub P k := ⟨6 * A1_lam P k, (A1_sub P k).mul_mem (ofNat_mem _ 6) hlam_A1⟩
    let c5 : A1_sub P k := ⟨5 * A1_lam P k, (A1_sub P k).mul_mem (ofNat_mem _ 5) hlam_A1⟩
    have hm1 : (X + C c6 : Polynomial (A1_sub P k)).Monic := monic_X_add_C c6
    have hm2 : (X + C c5 : Polynomial (A1_sub P k)).Monic := monic_X_add_C c5
    have hmp : ((X + C c6) ^ 3 * (X + C c5) ^ 3 : Polynomial (A1_sub P k)).Monic :=
      (hm1.pow 3).mul (hm2.pow 3)
    refine ⟨(X + C c6) ^ 3 * (X + C c5) ^ 3 - C ⟨A1_aW P k, haW_A1⟩, ?_, ?_⟩
    · apply hmp.sub_of_left
      have hdeg : ((X + C c6) ^ 3 * (X + C c5) ^ 3 : Polynomial (A1_sub P k)).degree = 6 := by
        rw [degree_mul, degree_pow, degree_pow, degree_X_add_C, degree_X_add_C]; rfl
      rw [hdeg]
      exact lt_of_le_of_lt degree_C_le (by decide)
    · simp only [eval₂_sub, eval₂_mul, eval₂_pow, eval₂_add, eval₂_X, eval₂_C]
      apply Subtype.ext
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_add,
        Subalgebra.coe_zero, hval_alg, c6, c5]
      exact sub_self (A1_aW P k)
  have hF_int : ∀ i : Fin k,
      IsIntegral (A1_sub P k) (⟨(((fU P k i)⁻¹ : (BB P k)ˣ) : BB P k), fU_inv_mem_Rsub P k i⟩ : Rsub P k) := by
    intro i
    refine ⟨(X - C (1 : A1_sub P k)) ^ 3 - C ⟨A1_aF P k i, haF_A1 i⟩, ?_, ?_⟩
    · apply ((monic_X_sub_C _).pow 3).sub_of_left
      rw [degree_pow, degree_X_sub_C, nsmul_eq_mul, mul_one]
      exact lt_of_le_of_lt degree_C_le (by decide)
    · simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
      apply Subtype.ext
      simp only [Subalgebra.coe_sub, Subalgebra.coe_pow, Subalgebra.coe_zero,
        hval_alg, OneMemClass.coe_one]
      exact sub_self (A1_aF P k i)
  let Tgen : Finset (Rsub P k) :=
    (Rgens P k).attach.image fun x => ⟨x.1, Algebra.subset_adjoin x.2⟩
  have htop : Algebra.adjoin (A1_sub P k) (Tgen : Set (Rsub P k)) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hmem : ∀ y ∈ Rsub P k, y ∈ (Algebra.adjoin (A1_sub P k) (Tgen : Set (Rsub P k))).toSubring.map
        (Rsub P k).val.toRingHom := by
      intro y hy
      refine Algebra.adjoin_induction
        (p := fun z _ => z ∈ (Algebra.adjoin (A1_sub P k) (Tgen : Set (Rsub P k))).toSubring.map
          (Rsub P k).val.toRingHom) ?_ ?_ ?_ ?_ hy
      · intro z hz
        exact ⟨⟨z, Algebra.subset_adjoin hz⟩,
          Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩)), rfl⟩
      · intro r
        refine ⟨algebraMap (A1_sub P k) (Rsub P k) (algebraMap ℤ (A1_sub P k) r),
          Subalgebra.algebraMap_mem _ _, ?_⟩
        simp [eq_intCast]
      · intro a b _ _ ha hb
        obtain ⟨a', ha', rfl⟩ := ha
        obtain ⟨b', hb', rfl⟩ := hb
        exact ⟨a' + b', Subalgebra.add_mem _ ha' hb', rfl⟩
      · intro a b _ _ ha hb
        obtain ⟨a', ha', rfl⟩ := ha
        obtain ⟨b', hb', rfl⟩ := hb
        exact ⟨a' * b', Subalgebra.mul_mem _ ha' hb', rfl⟩
    obtain ⟨y, hy, hyx⟩ := hmem x hx
    rwa [show (⟨x, hx⟩ : Rsub P k) = y from Subtype.ext hyx.symm]
  have hint : Algebra.IsIntegral (A1_sub P k) (Rsub P k) := by
    refine ⟨fun b => ?_⟩
    have hb : b ∈ Algebra.adjoin (A1_sub P k) (Tgen : Set (Rsub P k)) := htop.symm ▸ Algebra.mem_top
    refine Algebra.adjoin_induction (p := fun y _ => IsIntegral (A1_sub P k) y) ?_ ?_ ?_ ?_ hb
    · intro y hy
      simp only [Tgen, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      simp only [Rgens, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and] at hz
      rcases hz with (rfl | rfl) | ⟨i, rfl⟩
      · exact hX_int
      · exact hW_int
      · exact hF_int i
    · intro a; exact isIntegral_algebraMap
    · intro a b _ _ ha hb; exact ha.add hb
    · intro a b _ _ ha hb; exact ha.mul hb
  have hft : Algebra.FiniteType (A1_sub P k) (Rsub P k) := ⟨htop ▸ Subalgebra.fg_adjoin_finset Tgen⟩
  have hfin : Module.Finite (A1_sub P k) (Rsub P k) :=
    Algebra.finite_iff_isIntegral_and_finiteType.mpr ⟨hint, hft⟩
  have : IsNoetherian (A1_sub P k) (Rsub P k) :=
    isNoetherian_of_isNoetherianRing_of_finite (A1_sub P k) (Rsub P k)
  let Amod : Submodule (A1_sub P k) (Rsub P k) :=
    { carrier := {x : Rsub P k | x.1 ∈ Asub P k Qs}
      zero_mem' := (Asub P k Qs).zero_mem, add_mem' := fun ha hb => (Asub P k Qs).add_mem ha hb
      smul_mem' := fun c x hx => (Asub P k Qs).mul_mem (hA1_le_A c.2) hx }
  obtain ⟨G_mod, hG_mod⟩ := IsNoetherian.noetherian Amod
  let G_BB : Finset (BB P k) := A1_gens P k ∪ G_mod.image Subtype.val
  refine ⟨G_BB, le_antisymm ?_ ?_⟩
  · rw [Algebra.adjoin_le_iff]
    intro x hx
    simp only [G_BB, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe] at hx
    rcases hx with h1 | ⟨y, hy, rfl⟩
    · exact hA1_le_A (Algebra.subset_adjoin h1)
    · have : y ∈ Amod := hG_mod ▸ Submodule.subset_span hy
      exact this
  · intro x hx
    have hxR : x ∈ Rsub P k := hx.1
    have hxM : (⟨x, hxR⟩ : Rsub P k) ∈ Submodule.span (A1_sub P k) (G_mod : Set (Rsub P k)) :=
      hG_mod.symm ▸ hx
    have hmem : ∀ y : Rsub P k, y ∈ Submodule.span (A1_sub P k) (G_mod : Set (Rsub P k)) →
        y.1 ∈ Algebra.adjoin ℤ (G_BB : Set (BB P k)) := by
      intro y hy
      refine Submodule.span_induction
        (p := fun z _ => z.1 ∈ Algebra.adjoin ℤ (G_BB : Set (BB P k))) ?_ ?_ ?_ ?_ hy
      · intro z hz
        exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image_of_mem Subtype.val hz)))
      · exact Subalgebra.zero_mem _
      · intro a b _ _ ha hb; exact Subalgebra.add_mem _ ha hb
      · intro c z _ hz
        have hc : c.1 ∈ Algebra.adjoin ℤ (G_BB : Set (BB P k)) :=
          Algebra.adjoin_mono (by simp only [G_BB, Finset.coe_union]; exact Set.subset_union_left) c.2
        exact Subalgebra.mul_mem _ hc hz
    exact hmem ⟨x, hxR⟩ hxM

/-! ## Equivalence of Pcond with the quadratic system Qs + n 0 = e -/

theorem polyCond_iff {k : ℕ} (P : Cfg) (e : ℕ) (g : MvPolynomial (Fin k) ℤ)
    (hg : g.totalDegree ≤ 2) (n : Fin k → ℤ) :
    polyCond k g (C ((2 + (P.d : ℚ) * (e : ℚ)) / (P.d : ℚ)) * (Lp1 k (-1) n) ^ 2) ↔
      MvPolynomial.eval n g = 0 := by
  set c : ℚ := (2 + (P.d : ℚ) * (e : ℚ)) / (P.d : ℚ)
  have hc_pos : 0 < c := by
    have hd : (0 : ℚ) < (P.d : ℚ) := Int.cast_pos.mpr P.d_pos
    have he : (0 : ℚ) ≤ (e : ℚ) := Nat.cast_nonneg e
    dsimp only [c]
    exact div_pos (by nlinarith) hd
  unfold polyCond
  simp only [coeff_C_mul, L1sq_c0, L1sq_c1, L1sq_c2]
  have h0 : 4 * (g.coeff 0 : ℚ) * (c * (1 / 4)) = c * (g.coeff 0 : ℚ) := by ring
  have h1 : -(∑ i : Fin k, (1 / 2 : ℚ) * (g.coeff (Finsupp.single i 1) : ℚ) *
      (c * (-2 * (n i : ℚ)))) =
      c * ∑ i : Fin k, (g.coeff (Finsupp.single i 1) : ℚ) * (n i : ℚ) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : (∑ i : Fin k, (1 / 4 : ℚ) * (g.coeff (Finsupp.single i 2) : ℚ) *
      (c * (4 * (n i : ℚ) ^ 2))) =
      c * ∑ i : Fin k, (g.coeff (Finsupp.single i 2) : ℚ) * (n i : ℚ) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h11 : (∑ i : Fin k, ∑ j : Fin k, if i < j then
      (1 / 8 : ℚ) * (g.coeff (Finsupp.single i 1 + Finsupp.single j 1) : ℚ) *
        (c * ((Lp1 k (-1) n) ^ 2).coeff (3 ^ (i : ℕ) + 3 ^ (j : ℕ))) else 0) =
      c * ∑ i : Fin k, ∑ j : Fin k, if i < j then
        (g.coeff (Finsupp.single i 1 + Finsupp.single j 1) : ℚ) * ((n i : ℚ) * (n j : ℚ)) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · rw [L1sq_cross k n hij]; ring
    · ring
  have heq : 4 * (g.coeff 0 : ℚ) * (c * (1 / 4)) -
      (∑ i : Fin k, (1 / 2 : ℚ) * (g.coeff (Finsupp.single i 1) : ℚ) * (c * (-2 * (n i : ℚ)))) +
      (∑ i : Fin k, (1 / 4 : ℚ) * (g.coeff (Finsupp.single i 2) : ℚ) * (c * (4 * (n i : ℚ) ^ 2))) +
      (∑ i : Fin k, ∑ j : Fin k, if i < j then
        (1 / 8 : ℚ) * (g.coeff (Finsupp.single i 1 + Finsupp.single j 1) : ℚ) *
          (c * ((Lp1 k (-1) n) ^ 2).coeff (3 ^ (i : ℕ) + 3 ^ (j : ℕ))) else 0) =
      c * ((MvPolynomial.eval n g : ℤ) : ℚ) := by
    rw [eval_quad_decomp g hg n]
    push_cast
    have hsplit : 4 * (g.coeff 0 : ℚ) * (c * (1 / 4)) -
        (∑ i : Fin k, (1 / 2 : ℚ) * (g.coeff (Finsupp.single i 1) : ℚ) * (c * (-2 * (n i : ℚ)))) +
        (∑ i : Fin k, (1 / 4 : ℚ) * (g.coeff (Finsupp.single i 2) : ℚ) * (c * (4 * (n i : ℚ) ^ 2))) +
        (∑ i : Fin k, ∑ j : Fin k, if i < j then
          (1 / 8 : ℚ) * (g.coeff (Finsupp.single i 1 + Finsupp.single j 1) : ℚ) *
            (c * ((Lp1 k (-1) n) ^ 2).coeff (3 ^ (i : ℕ) + 3 ^ (j : ℕ))) else 0) =
        c * ((g.coeff 0 : ℚ) +
          (∑ i : Fin k, (g.coeff (Finsupp.single i 1) : ℚ) * (n i : ℚ)) +
          (∑ i : Fin k, (g.coeff (Finsupp.single i 2) : ℚ) * (n i : ℚ) ^ 2) +
          (∑ i : Fin k, ∑ j : Fin k, if i < j then
            (g.coeff (Finsupp.single i 1 + Finsupp.single j 1) : ℚ) * ((n i : ℚ) * (n j : ℚ)) else 0)) := by
      rw [h0, sub_eq_add_neg, h1, h2, h11]; ring
    rw [hsplit]
  rw [heq, mul_eq_zero, or_iff_right hc_pos.ne']
  exact Int.cast_eq_zero

theorem eCond_iff (P : Cfg) (m : ℕ) (e : ℕ) (n : Fin (m + 1) → ℤ) :
    eCond P (C ((2 + (P.d : ℚ) * (e : ℚ)) / (P.d : ℚ)) * (Lp1 (m + 1) (-1) n) ^ 2)
      (C (2 * (5 + 2 * (P.d : ℚ) * (e : ℚ)) / (P.d : ℚ)) * (Lp2 (m + 1) n) ^ 2) ↔
      n 0 = (e : ℤ) := by
  unfold eCond
  rw [coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul, L1sq_c0, L2sq_c0]
  have h1 : ((Lp1 (m + 1) (-1) n) ^ 2).coeff 1 = -2 * (n 0 : ℚ) := by
    simpa using L1sq_c1 (m + 1) n (0 : Fin (m + 1))
  have h2 : ((Lp2 (m + 1) n) ^ 2).coeff 1 = 4 * (n 0 : ℚ) := by
    simpa using L2sq_c1 (m + 1) n (0 : Fin (m + 1))
  rw [h1, h2]
  have hd : (P.d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr P.d_ne_zero
  have hsimp : 20 * ((2 + (P.d : ℚ) * (e : ℚ)) / (P.d : ℚ) * (1 / 4)) -
      2 * (5 + 2 * (P.d : ℚ) * (e : ℚ)) / (P.d : ℚ) * 1 -
      (P.d : ℚ) * ((2 + (P.d : ℚ) * (e : ℚ)) / (P.d : ℚ) * (-2 * (n 0 : ℚ))) -
      (P.d : ℚ) / 8 * (2 * (5 + 2 * (P.d : ℚ) * (e : ℚ)) / (P.d : ℚ) * (4 * (n 0 : ℚ))) =
      (e : ℚ) - (n 0 : ℚ) := by
    field_simp [hd]; ring
  rw [hsimp, sub_eq_zero]
  constructor
  · intro h; exact_mod_cast h.symm
  · intro h; exact_mod_cast h.symm

/-! ## Forward and backward theorems -/

theorem forward_sol (P : Cfg) (m : ℕ) (Qs : List (MvPolynomial (Fin (m + 1)) ℤ))
    (hQs : ∀ g ∈ Qs, g.totalDegree ≤ 2) (e : ℕ) (n : Fin (m + 1) → ℤ)
    (hn0 : n 0 = (e : ℤ)) (hn : ∀ g ∈ Qs, MvPolynomial.eval n g = 0) :
    Xn P (m + 1) e n ∈ Asub P (m + 1) Qs ∧ Yn P (m + 1) n ∈ Asub P (m + 1) Qs ∧
      qq P e (io P (m + 1) (Xn P (m + 1) e n)) (io P (m + 1) (Yn P (m + 1) n)) := by
  refine ⟨⟨Xn_mem_Rsub P _ _ _, ?_⟩, ⟨Yn_mem_Rsub P _ _, ?_⟩, ?_⟩
  · refine ⟨-(P.a : ℚ) / (P.d : ℚ),
      C ((2 + (P.d : ℚ) * (e : ℚ)) / (P.d : ℚ)) * (Lp1 (m + 1) (-1) n) ^ 2,
      C (2 * (5 + 2 * (P.d : ℚ) * (e : ℚ)) / (P.d : ℚ)) * (Lp2 (m + 1) n) ^ 2,
      lt_of_le_of_lt (natDegree_C_mul_le _ _) (L1sq_natDeg_lt _ _ _),
      lt_of_le_of_lt (natDegree_C_mul_le _ _) (L2sq_natDeg_lt _ _),
      ⟨(eCond_iff P m e n).mpr hn0, fun g hg => (polyCond_iff P e g (hQs g hg) n).mpr (hn g hg)⟩,
      rho1_3_Xn P _ _ _, rho2_3_Xn P _ _ _⟩
  · change goodP P (m + 1) Qs (rho1 P (m + 1) 3 (Yn P (m + 1) n)) (rho2 P (m + 1) 3 (Yn P (m + 1) n))
    rw [rho1_3_Yn, rho2_3_Yn]
    exact goodP_C P _ _ _
  · apply qq_of_common_root P e _ _ (io P (m + 1) (Un P (m + 1) n))
    · have hx := congrArg (io P (m + 1)) (Un_x P (m + 1) e n)
      simp only [qPolyG, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_add,
        eval_ofNat]
      simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_natCast,
        map_intCast] at hx
      linear_combination -hx
    · have hy := congrArg (io P (m + 1)) (Un_y P (m + 1) n)
      simp only [qPolyF, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat]
      simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_intCast] at hy
      linear_combination -hy

theorem backward_sol (P : Cfg) (m : ℕ) (Qs : List (MvPolynomial (Fin (m + 1)) ℤ))
    (hQs : ∀ g ∈ Qs, g.totalDegree ≤ 2) (e : ℕ) (xb yb : BB P (m + 1))
    (hx : xb ∈ Asub P (m + 1) Qs) (hy : yb ∈ Asub P (m + 1) Qs)
    (hq : qq P e (io P (m + 1) xb) (io P (m + 1) yb)) :
    ∃ n : Fin (m + 1) → ℤ, n 0 = (e : ℤ) ∧ ∀ g ∈ Qs, MvPolynomial.eval n g = 0 := by
  have := isDomainBB P (m + 1)
  have := charZeroBB P (m + 1)
  have := intClosedBB P (m + 1)
  have hres := qq_res P (m + 1) e xb yb hq
  obtain ⟨u, ⟨hf, hg, hdvd, hd⟩, -⟩ :=
    sexticNormalParameter (B := BB P (m + 1)) P.hN P.h5 P.h11 P.h53 P.ha P.hb
      (not_unit_d P (m + 1)) e xb yb hres
  have hux : u * ((P.a : BB P (m + 1)) + (P.d : BB P (m + 1)) * xb) =
      ((u - 1) * (u - 2)) ^ 2 * (u ^ 2 + ((P.d : BB P (m + 1)) * (e : BB P (m + 1))) * u + 1) := by
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_add, eval_ofNat] at hg
    unfold Cfg.d; linear_combination -hg
  have huy : u * ((P.b : BB P (m + 1)) + (P.d : BB P (m + 1)) * yb) = ((u - 1) * (u - 2)) ^ 3 := by
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat] at hf
    unfold Cfg.d; linear_combination -hf
  obtain ⟨v, hv⟩ := hdvd
  obtain ⟨s, hs, a, ha, kk, n, hu⟩ := divisor_eight P (m + 1) u v hv.symm
  have hc := cong17 P (m + 1) s a kk n (hu ▸ hd)
  obtain ⟨γy, vy1, vy2, -, -, -, hρy1, -⟩ := hy.2
  have hy2 : rho1 P (m + 1) 2 yb = mk1 P (m + 1) 2 (C γy) := by
    rw [← pr32_rho1, hρy1, pr32_mk, mk1_eq_iff]
    exact ⟨vy1, by ring⟩
  have hu2 : rho1 P (m + 1) 2 u =
      ev1 P (m + 1) ((s : ℚ) * 2 ^ a * 2 ^ kk) (Lp1 (m + 1) kk n) := by
    rw [hu, rho1_2_unit]
  by_cases hL : Lp1 (m + 1) kk n = 0
  · exfalso
    have h0 := congrArg (fun p : ℚ[X] => p.coeff 0) hL
    simp only [Lp1_coeff0, coeff_zero] at h0
    have hkk : kk = 0 := by
      have : (kk : ℚ) = 0 := by linarith
      exact_mod_cast this
    rw [hkk] at hc
    exact zmod_case0 s hs a ha hc
  have hw := crit_y P (m + 1) u yb _ (Lp1 (m + 1) kk n) hL (Lp1_natDeg_lt (m + 1) kk n) hu2 γy hy2 huy
  obtain ⟨rfl, rfl, rfl⟩ := w_one_of_one_or_two s hs a ha kk hw hc
  have hU : u = Un P (m + 1) n := by rw [hu, Un_form]
  subst hU
  have hd_ne : ((P.d : ℤ) : BB P (m + 1)) ≠ 0 := Int.cast_ne_zero.mpr P.d_ne_zero
  have ex : xb = Xn P (m + 1) e n := by
    have := mul_left_cancel₀ (Un_ne_zero P (m + 1) n) (hux.trans (Un_x P (m + 1) e n).symm)
    exact mul_left_cancel₀ hd_ne (add_left_cancel this)
  subst ex
  obtain ⟨γx, vx1, vx2, hvd1, hvd2, hP, hρx1, hρx2⟩ := hx.2
  rw [rho1_3_Xn, mk1_eq_iff] at hρx1
  have e1 : mk1 P (m + 1) 3 (C (-(P.a : ℚ) / (P.d : ℚ) - γx) + J1q P (m + 1) * 0 +
      J1q P (m + 1) ^ 2 *
        (C ((2 + (P.d : ℚ) * (e : ℚ)) / (P.d : ℚ)) * (Lp1 (m + 1) (-1) n) ^ 2 - vx1)) = 0 := by
    rw [mk1_eq_zero]
    convert hρx1 using 1
    rw [C_sub]; ring
  have hd10 : (C (-(P.a : ℚ) / (P.d : ℚ) - γx)).degree < (J1q P (m + 1)).degree :=
    deg_lt_J1q P _ _ (by rw [natDegree_C]; exact dd_pos _)
  have hd11 : (0 : ℚ[X]).degree < (J1q P (m + 1)).degree := by
    rw [degree_zero]; exact WithBot.bot_lt_iff_ne_bot.mpr (by rw [J1q_degree]; simp)
  have hd12 : (C ((2 + (P.d : ℚ) * (e : ℚ)) / (P.d : ℚ)) * (Lp1 (m + 1) (-1) n) ^ 2 - vx1).degree <
      (J1q P (m + 1)).degree :=
    deg_lt_J1q P _ _ (lt_of_le_of_lt (natDegree_sub_le _ _)
      (max_lt (lt_of_le_of_lt (natDegree_C_mul_le _ _) (L1sq_natDeg_lt _ _ _)) hvd1))
  obtain ⟨-, -, hv1_eq⟩ := digits3_1 P _ _ _ _ hd10 hd11 hd12 e1
  have hvx1 : vx1 = C ((2 + (P.d : ℚ) * (e : ℚ)) / (P.d : ℚ)) * (Lp1 (m + 1) (-1) n) ^ 2 :=
    (sub_eq_zero.mp hv1_eq).symm
  rw [rho2_3_Xn, mk2_eq_iff] at hρx2
  have e2 : mk2 P (m + 1) 3 (C (-(P.a : ℚ) / (P.d : ℚ) - γx) + J2q P (m + 1) * 0 +
      J2q P (m + 1) ^ 2 *
        (C (2 * (5 + 2 * (P.d : ℚ) * (e : ℚ)) / (P.d : ℚ)) * (Lp2 (m + 1) n) ^ 2 - vx2)) = 0 := by
    rw [mk2_eq_zero]
    convert hρx2 using 1
    rw [C_sub]; ring
  have hd20 : (C (-(P.a : ℚ) / (P.d : ℚ) - γx)).degree < (J2q P (m + 1)).degree :=
    deg_lt_J2q P _ _ (by rw [natDegree_C]; exact dd_pos _)
  have hd21 : (0 : ℚ[X]).degree < (J2q P (m + 1)).degree := by
    rw [degree_zero]; exact WithBot.bot_lt_iff_ne_bot.mpr (by rw [J2q_degree]; simp)
  have hd22 : (C (2 * (5 + 2 * (P.d : ℚ) * (e : ℚ)) / (P.d : ℚ)) * (Lp2 (m + 1) n) ^ 2 - vx2).degree <
      (J2q P (m + 1)).degree :=
    deg_lt_J2q P _ _ (lt_of_le_of_lt (natDegree_sub_le _ _)
      (max_lt (lt_of_le_of_lt (natDegree_C_mul_le _ _) (L2sq_natDeg_lt _ _)) hvd2))
  obtain ⟨-, -, hv2_eq⟩ := digits3_2 P _ _ _ _ hd20 hd21 hd22 e2
  have hvx2 : vx2 = C (2 * (5 + 2 * (P.d : ℚ) * (e : ℚ)) / (P.d : ℚ)) * (Lp2 (m + 1) n) ^ 2 :=
    (sub_eq_zero.mp hv2_eq).symm
  rw [hvx1, hvx2] at hP
  exact ⟨n, (eCond_iff P m e n).mp hP.1, fun g hg => (polyCond_iff P e g (hQs g hg) n).mp (hP.2 g hg)⟩

end
end SCF
