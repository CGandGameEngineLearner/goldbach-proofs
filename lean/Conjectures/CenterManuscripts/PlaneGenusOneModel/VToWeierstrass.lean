import Mathlib
import Conjectures.CenterManuscripts.PlaneGenusOneModel.VCore
import Conjectures.CenterManuscripts.PlaneGenusOneModel.VPGL3

/- SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (lean/Conjectures/CenterManuscripts/ModelPaddedExistence/ToWeierstrass.lean) at d712b11971
with namespace renamed to avoid duplicate declaration collision with ModelMarkedDegrees. -/

noncomputable section

namespace Conjectures.CenterManuscripts.MpeToWV1

open Conjectures.CenterManuscripts.MpeCoreV1
open Conjectures.CenterManuscripts.MpePGL3V1

-- Section 1: Irreducibility of Y^2 - f(X) over K when f is not a square in K[X].

lemma irreducible_Y_sq_sub {f : Polynomial K} (hnsq : ∀ g : Polynomial K, f ≠ g ^ 2) :
    Irreducible (bvK (Polynomial.X ^ 2 - Polynomial.C f)) := by
  let P : Polynomial (Polynomial K) := Polynomial.X ^ 2 - Polynomial.C f
  suffices hP : Irreducible P by exact hP.map bvK.toMulEquiv
  have hP_monic : P.Monic := by
    have hX2 : (Polynomial.X ^ 2 : Polynomial (Polynomial K)).Monic := Polynomial.monic_X_pow 2
    have hdegC : (Polynomial.C f : Polynomial (Polynomial K)).degree <
        (Polynomial.X ^ 2 : Polynomial (Polynomial K)).degree := by
      calc
        (Polynomial.C f : Polynomial (Polynomial K)).degree ≤ 0 := Polynomial.degree_C_le
        _ < (2 : WithBot ℕ) := by decide
        _ = (Polynomial.X ^ 2 : Polynomial (Polynomial K)).degree := by simp
    exact hX2.sub_of_left hdegC
  have hP_deg : P.natDegree = 2 := by
    have hX2_deg : (Polynomial.X ^ 2 : Polynomial (Polynomial K)).natDegree = 2 := by simp
    have hdegC : (Polynomial.C f : Polynomial (Polynomial K)).degree <
        (Polynomial.X ^ 2 : Polynomial (Polynomial K)).degree := by
      calc
        (Polynomial.C f : Polynomial (Polynomial K)).degree ≤ 0 := Polynomial.degree_C_le
        _ < (2 : WithBot ℕ) := by decide
        _ = (Polynomial.X ^ 2 : Polynomial (Polynomial K)).degree := by simp
    rw [show P = Polynomial.X ^ 2 + (-Polynomial.C f) from sub_eq_add_neg _ _,
      Polynomial.natDegree_add_eq_left_of_degree_lt (by simpa using hdegC), hX2_deg]
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  refine ⟨fun hU => by
      rw [Polynomial.isUnit_iff] at hU
      rcases hU with ⟨c, _, hc⟩
      have := congrArg Polynomial.natDegree hc
      rw [Polynomial.natDegree_C, hP_deg] at this
      omega,
    fun u v huv => ?_⟩
  have hu_ne : u ≠ 0 := fun h0 => hP_ne (by rw [huv, h0, zero_mul])
  have hv_ne : v ≠ 0 := fun h0 => hP_ne (by rw [huv, h0, mul_zero])
  have hdeg_sum : u.natDegree + v.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul hu_ne hv_ne, ← huv, hP_deg]
  have hlc_prod : u.leadingCoeff * v.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← huv, hP_monic.leadingCoeff]
  by_cases hu0 : u.natDegree = 0
  · left
    have hueq : u = Polynomial.C u.leadingCoeff := by
      conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hu0]
      rw [Polynomial.leadingCoeff, hu0]
    rw [hueq]
    exact (isUnit_iff_exists_inv.mpr ⟨v.leadingCoeff, hlc_prod⟩).map Polynomial.C
  · by_cases hv0 : v.natDegree = 0
    · right
      have hveq : v = Polynomial.C v.leadingCoeff := by
        conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hv0]
        rw [Polynomial.leadingCoeff, hv0]
      rw [hveq]
      exact (isUnit_iff_exists_inv.mpr ⟨u.leadingCoeff, by rw [mul_comm, hlc_prod]⟩).map Polynomial.C
    · exfalso
      have hu1 : u.natDegree = 1 := by omega
      let a : Polynomial K := u.leadingCoeff
      let b : Polynomial K := u.coeff 0
      have ha_unit : IsUnit a := isUnit_iff_exists_inv.mpr ⟨v.leadingCoeff, hlc_prod⟩
      rcases ha_unit.exists_left_inv with ⟨ainv, hainv⟩
      have hu_eq : u = Polynomial.C a * Polynomial.X + Polynomial.C b := by
        ext n
        rcases n with _ | _ | n
        · simp [b]
        · simp [a, Polynomial.leadingCoeff, hu1]
        · have hgt : u.natDegree < n + 2 := by omega
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      let g : Polynomial K := -(ainv * b)
      have hev_u : u.eval g = 0 := by
        rw [hu_eq]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, g]
        calc
          a * -(ainv * b) + b = -(ainv * a) * b + b := by ring
          _ = 0 := by rw [hainv]; ring
      have hev_P : P.eval g = 0 := by rw [huv, Polynomial.eval_mul, hev_u, zero_mul]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C] at hev_P
      exact hnsq g (sub_eq_zero.mp hev_P).symm

lemma not_isSquare_of_natDegree_eq_three {f : Polynomial K} (hdeg : f.natDegree = 3) :
    ∀ g : Polynomial K, f ≠ g ^ 2 := by
  intro g hg
  have h2 : f.natDegree = 2 * g.natDegree := by
    rw [hg, Polynomial.natDegree_pow]
  omega

lemma not_isSquare_of_quartic_plus_lin {Q : Polynomial K} {γ δ : K}
    (hQ : Q.natDegree = 2) (hgd : γ ≠ 0 ∨ δ ≠ 0) :
    ∀ g : Polynomial K, Q ^ 2 + Polynomial.C γ * Polynomial.X + Polynomial.C δ ≠ g ^ 2 := by
  intro g hg
  let L : Polynomial K := Polynomial.C γ * Polynomial.X + Polynomial.C δ
  have hL_ne : L ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p : Polynomial K => p.coeff 1) h0
    have h0' := congrArg (fun p : Polynomial K => p.coeff 0) h0
    simp [L] at h1 h0'
    exact hgd.elim (fun h => h h1) (fun h => h h0')
  have hL_deg : L.natDegree ≤ 1 := by
    apply (Polynomial.natDegree_add_le _ _).trans (max_le _ (by simp))
    exact (Polynomial.natDegree_mul_le).trans (by simp)
  have hprod : (g - Q) * (g + Q) = L := by
    calc
      (g - Q) * (g + Q) = g ^ 2 - Q ^ 2 := by ring
      _ = L := by rw [← hg]; dsimp [L]; ring
  have hQne : Q ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hQ; omega
  have hQ2_deg : (Q ^ 2).natDegree = 4 := by rw [Polynomial.natDegree_pow, hQ]
  have hf_deg : (Q ^ 2 + L).natDegree = 4 := by
    have hlt : L.degree < (Q ^ 2).degree := by
      rw [Polynomial.degree_eq_natDegree hL_ne, Polynomial.degree_eq_natDegree (pow_ne_zero 2 hQne), hQ2_deg]
      exact_mod_cast (show L.natDegree < 4 by omega)
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hQ2_deg]
  have hg_deg : g.natDegree = 2 := by
    have h2 : 2 * g.natDegree = 4 := by
      rw [← Polynomial.natDegree_pow, ← hg]
      simpa [L, add_assoc] using hf_deg
    omega
  have hg_ne : g ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hg_deg; omega
  have hdiff_ne : g - Q ≠ 0 := fun h0 => hL_ne (by rw [← hprod, h0, zero_mul])
  have hsum_ne : g + Q ≠ 0 := fun h0 => hL_ne (by rw [← hprod, h0, mul_zero])
  have hlc_or : (g + Q).coeff 2 ≠ 0 ∨ (g - Q).coeff 2 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have hadd : (g + Q).coeff 2 - (g - Q).coeff 2 = 2 * Q.coeff 2 := by
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub]; ring
    rw [hboth.1, hboth.2, sub_self] at hadd
    have hQ2 : Q.coeff 2 = 0 := by
      have h2ne : (2 : K) ≠ 0 := two_ne_zero
      exact (mul_eq_zero.mp hadd.symm).resolve_left h2ne
    exact Polynomial.leadingCoeff_ne_zero.mpr hQne (by rw [Polynomial.leadingCoeff, hQ]; exact hQ2)
  have hge2 : 2 ≤ L.natDegree := by
    rw [← hprod, Polynomial.natDegree_mul hdiff_ne hsum_ne]
    rcases hlc_or with h | h
    · have := Polynomial.le_natDegree_of_ne_zero h; omega
    · have := Polynomial.le_natDegree_of_ne_zero h; omega
  omega

lemma bvK_C_cubic_eq (a3 a2 a1 a0 : K) :
    bvK (Polynomial.X ^ 2 - Polynomial.C (Polynomial.C a3 * Polynomial.X ^ 3 +
      Polynomial.C a2 * Polynomial.X ^ 2 + Polynomial.C a1 * Polynomial.X + Polynomial.C a0)) =
    MvPolynomial.X 1 ^ 2 - (MvPolynomial.C a3 * MvPolynomial.X 0 ^ 3 +
      MvPolynomial.C a2 * MvPolynomial.X 0 ^ 2 + MvPolynomial.C a1 * MvPolynomial.X 0 +
      MvPolynomial.C a0) := by
  simp only [map_sub, map_add, map_mul, map_pow,
    Polynomial.Bivariate.equivMvPolynomial_X,
    Polynomial.Bivariate.equivMvPolynomial_C_X,
    Polynomial.Bivariate.equivMvPolynomial_C_C]

lemma bvK_C_quartic_eq (a4 a3 a2 a1 a0 : K) :
    bvK (Polynomial.X ^ 2 - Polynomial.C (Polynomial.C a4 * Polynomial.X ^ 4 +
      Polynomial.C a3 * Polynomial.X ^ 3 + Polynomial.C a2 * Polynomial.X ^ 2 +
      Polynomial.C a1 * Polynomial.X + Polynomial.C a0)) =
    MvPolynomial.X 1 ^ 2 - (MvPolynomial.C a4 * MvPolynomial.X 0 ^ 4 +
      MvPolynomial.C a3 * MvPolynomial.X 0 ^ 3 + MvPolynomial.C a2 * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C a1 * MvPolynomial.X 0 + MvPolynomial.C a0) := by
  simp only [map_sub, map_add, map_mul, map_pow,
    Polynomial.Bivariate.equivMvPolynomial_X,
    Polynomial.Bivariate.equivMvPolynomial_C_X,
    Polynomial.Bivariate.equivMvPolynomial_C_C]

-- Helper to clear a common denominator for a triple of polynomials in Q[X, Y] to build a map M.
lemma mkMap_of_QP (f0 f1 f2 : QP) :
    ∃ (N : ℚ) (m : M), 0 < N ∧
      rat m.1 = MvPolynomial.C N * f0 ∧
      rat m.2.1 = MvPolynomial.C N * f1 ∧
      rat m.2.2 = MvPolynomial.C N * f2 := by
  obtain ⟨l0, n0, hn0, hr0, _⟩ := integral_rep f0
  obtain ⟨l1, n1, hn1, hr1, _⟩ := integral_rep f1
  obtain ⟨l2, n2, hn2, hr2, _⟩ := integral_rep f2
  obtain ⟨k0, g0, hk0, hg0⟩ := clear_denom_mv (MvPolynomial.C (n1 * n2) * rat l0)
  obtain ⟨k1, g1, hk1, hg1⟩ := clear_denom_mv (MvPolynomial.C (n0 * n2) * rat l1)
  obtain ⟨k2, g2, hk2, hg2⟩ := clear_denom_mv (MvPolynomial.C (n0 * n1) * rat l2)
  let N : ℚ := (k0 : ℚ) * (k1 : ℚ) * (k2 : ℚ) * n0 * n1 * n2
  have hNpos : 0 < N := by positivity
  let m0 : L := toList (MvPolynomial.C ((k1 * k2 : ℕ) : ℤ) * g0)
  let m1 : L := toList (MvPolynomial.C ((k0 * k2 : ℕ) : ℤ) * g1)
  let m2 : L := toList (MvPolynomial.C ((k0 * k1 : ℕ) : ℤ) * g2)
  refine ⟨N, (m0, m1, m2), hNpos, ?_, ?_, ?_⟩
  · dsimp only [m0, N]
    rw [rat, poly_toList, map_mul, MvPolynomial.map_C, hg0, hr0]
    simp only [Int.coe_castRingHom, Int.cast_natCast, Nat.cast_mul, map_mul]
    ring
  · dsimp only [m1, N]
    rw [rat, poly_toList, map_mul, MvPolynomial.map_C, hg1, hr1]
    simp only [Int.coe_castRingHom, Int.cast_natCast, Nat.cast_mul, map_mul]
    ring
  · dsimp only [m2, N]
    rw [rat, poly_toList, map_mul, MvPolynomial.map_C, hg2, hr2]
    simp only [Int.coe_castRingHom, Int.cast_natCast, Nat.cast_mul, map_mul]
    ring

lemma extK_of_rat_mul {l : L} {c : ℚ} {f : QP} (h : rat l = MvPolynomial.C c * f) :
    extK l = MvPolynomial.C (algebraMap ℚ K c) * MvPolynomial.map (algebraMap ℚ K) f := by
  have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K := Subsingleton.elim _ _
  calc
    extK l = MvPolynomial.map (algebraMap ℚ K) (rat l) := by
      unfold extK rat; rw [MvPolynomial.map_map, hcomp]
    _ = MvPolynomial.map (algebraMap ℚ K) (MvPolynomial.C c * f) := by rw [h]
    _ = MvPolynomial.C (algebraMap ℚ K c) * MvPolynomial.map (algebraMap ℚ K) f := by simp

lemma ev_of_rat_mul {l : L} {c : ℚ} {f : QP} (h : rat l = MvPolynomial.C c * f) (x y : K) :
    ev l (x, y) = algebraMap ℚ K c * MvPolynomial.aeval ![x, y] f := by
  rw [ev_eq_eval_extK, extK_of_rat_mul h, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_map,
    MvPolynomial.aeval_def]

lemma evQ_of_rat_mul {l : L} {c : ℚ} {f : QP} (h : rat l = MvPolynomial.C c * f) (x y : ℚ) :
    evQ l (x, y) = c * MvPolynomial.eval ![x, y] f := by
  unfold evQ
  dsimp only
  rw [← rat_eval, h, map_mul, MvPolynomial.aeval_C]
  rfl

-- Section 2: Normalize Y^2 = r3 X^3 + r2 X^2 + r1 X + r0 (r3 != 0) to Y^2 = X^3 + a X + b.

lemma weierstrass_normalize {lv : L} {cv r3 r2 r1 r0 : ℚ}
    (hcv : 0 < cv) (hr3 : r3 ≠ 0)
    (hrat_lv : rat lv = MvPolynomial.C cv *
      (MvPolynomial.X 1 ^ 2 - (MvPolynomial.C r3 * MvPolynomial.X 0 ^ 3 +
        MvPolynomial.C r2 * MvPolynomial.X 0 ^ 2 + MvPolynomial.C r1 * MvPolynomial.X 0 +
        MvPolynomial.C r0))) :
    ∃ (E : L) (ce a b : ℚ) (p q : M),
      0 < ce ∧
      rat E = MvPolynomial.C ce *
        (MvPolynomial.X 1 ^ 2 - (MvPolynomial.X 0 ^ 3 + MvPolynomial.C a * MvPolynomial.X 0 +
          MvPolynomial.C b)) ∧
      absq E ∧ (poly E).totalDegree = 3 ∧
      iso lv E p q ∧ X lv p = ∅ ∧ X E q = ∅ := by
  let a : ℚ := r3 * r1 - r2 ^ 2 / 3
  let b : ℚ := 2 * r2 ^ 3 / 27 - r2 * r3 * r1 / 3 + r3 ^ 2 * r0
  let fE : QP := MvPolynomial.X 1 ^ 2 -
    (MvPolynomial.X 0 ^ 3 + MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b)
  obtain ⟨E, ce, hce, hrat_E, hdeg_E⟩ := integral_rep fE
  have hfE_deg : fE.totalDegree = 3 := by
    have hle : fE.totalDegree ≤ 3 := by
      unfold fE
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · rw [pow_two]; exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
      · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · rw [pow_succ, pow_two]
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have h2 : ((MvPolynomial.X 0 : QP) * MvPolynomial.X 0).totalDegree ≤ 2 :=
            (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_X])
          rw [MvPolynomial.totalDegree_X]; omega
        · exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]; omega)
    have hcoeff : fE.coeff (Finsupp.single 0 3) = -1 := by
      have hne1 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single 0 3 := by
        intro h; have := DFunLike.congr_fun h 0; simp at this
      have hne2 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 0 3 := by
        intro h; have := DFunLike.congr_fun h 0; simp at this
      have hne3 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 3 := by
        intro h; have := DFunLike.congr_fun h 0; simp at this
      simp only [fE, MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_X, MvPolynomial.coeff_C]
      simp [hne1, hne2, hne3]
    have hge : 3 ≤ fE.totalDegree := by
      have := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; norm_num))
      rw [fin2_finsupp_sum] at this
      simpa using this
    omega
  have hE_deg : (poly E).totalDegree = 3 := by rw [hdeg_E, hfE_deg]
  have hE_absq : absq E := by
    change Irreducible (extK E)
    rw [extK_of_rat_mul hrat_E]
    have hmap : MvPolynomial.map (algebraMap ℚ K) fE =
        bvK (Polynomial.X ^ 2 - Polynomial.C
          (Polynomial.C (1 : K) * Polynomial.X ^ 3 + Polynomial.C (0 : K) * Polynomial.X ^ 2 +
            Polynomial.C (algebraMap ℚ K a) * Polynomial.X + Polynomial.C (algebraMap ℚ K b))) := by
      rw [bvK_C_cubic_eq]
      simp [fE]
    rw [hmap]
    have hdeg3 : (Polynomial.C (1 : K) * Polynomial.X ^ 3 + Polynomial.C (0 : K) * Polynomial.X ^ 2 +
        Polynomial.C (algebraMap ℚ K a) * Polynomial.X + Polynomial.C (algebraMap ℚ K b)).natDegree = 3 :=
      Polynomial.natDegree_cubic one_ne_zero
    have hirr := irreducible_Y_sq_sub (not_isSquare_of_natDegree_eq_three hdeg3)
    exact (associated_unit_mul_left _ _
      ((isUnit_iff_ne_zero.mpr ((map_ne_zero _).mpr hce.ne')).map MvPolynomial.C)).irreducible_iff.mpr hirr
  obtain ⟨Np, p, hNp, hp0, hp1, hp2⟩ := mkMap_of_QP (1 : QP)
    (MvPolynomial.C r3 * MvPolynomial.X 0 + MvPolynomial.C (r2 / 3))
    (MvPolynomial.C r3 * MvPolynomial.X 1)
  obtain ⟨Nq, q, hNq, hq0, hq1, hq2⟩ := mkMap_of_QP (1 : QP)
    (MvPolynomial.C (1 / r3) * MvPolynomial.X 0 - MvPolynomial.C (r2 / (3 * r3)))
    (MvPolynomial.C (1 / r3) * MvPolynomial.X 1)
  have hNpK : algebraMap ℚ K Np ≠ 0 := (map_ne_zero _).mpr hNp.ne'
  have hNqK : algebraMap ℚ K Nq ≠ 0 := (map_ne_zero _).mpr hNq.ne'
  have hr3K : algebraMap ℚ K r3 ≠ 0 := (map_ne_zero _).mpr hr3
  have hcvK : algebraMap ℚ K cv ≠ 0 := (map_ne_zero _).mpr hcv.ne'
  have hceK : algebraMap ℚ K ce ≠ 0 := (map_ne_zero _).mpr hce.ne'
  have hp_act : ∀ u : K × K, act p u =
      (algebraMap ℚ K r3 * u.1 + algebraMap ℚ K (r2 / 3), algebraMap ℚ K r3 * u.2) := by
    intro u
    unfold act
    rw [ev_of_rat_mul hp0, ev_of_rat_mul hp1, ev_of_rat_mul hp2]
    simp only [map_add, map_mul, map_one, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    ext <;> dsimp only <;> exact mul_div_cancel_left₀ _ hNpK
  have hq_act : ∀ v : K × K, act q v =
      (algebraMap ℚ K (1 / r3) * v.1 - algebraMap ℚ K (r2 / (3 * r3)),
        algebraMap ℚ K (1 / r3) * v.2) := by
    intro v
    unfold act
    rw [ev_of_rat_mul hq0, ev_of_rat_mul hq1, ev_of_rat_mul hq2]
    simp only [map_sub, map_mul, map_one, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    ext <;> dsimp only <;> exact mul_div_cancel_left₀ _ hNqK
  have hp1_ne : ∀ u : K × K, ev p.1 u ≠ 0 := by
    intro u; rw [ev_of_rat_mul hp0]; simpa using hNpK
  have hq1_ne : ∀ v : K × K, ev q.1 v ≠ 0 := by
    intro v; rw [ev_of_rat_mul hq0]; simpa using hNqK
  have hid : ∀ x y : K,
      (algebraMap ℚ K r3 * y) ^ 2 -
        ((algebraMap ℚ K r3 * x + algebraMap ℚ K (r2 / 3)) ^ 3 +
          algebraMap ℚ K a * (algebraMap ℚ K r3 * x + algebraMap ℚ K (r2 / 3)) +
          algebraMap ℚ K b) =
      (algebraMap ℚ K r3) ^ 2 *
        (y ^ 2 - (algebraMap ℚ K r3 * x ^ 3 + algebraMap ℚ K r2 * x ^ 2 +
          algebraMap ℚ K r1 * x + algebraMap ℚ K r0)) := by
    intro x y
    have hdiv3 : algebraMap ℚ K (r2 / 3) = algebraMap ℚ K r2 / 3 := by simp
    have haK : algebraMap ℚ K a = algebraMap ℚ K r3 * algebraMap ℚ K r1 - (algebraMap ℚ K r2) ^ 2 / 3 := by
      simp [a]
    have hbK : algebraMap ℚ K b = 2 * (algebraMap ℚ K r2) ^ 3 / 27 -
        algebraMap ℚ K r2 * algebraMap ℚ K r3 * algebraMap ℚ K r1 / 3 +
        (algebraMap ℚ K r3) ^ 2 * algebraMap ℚ K r0 := by
      simp [b]
    rw [hdiv3, haK, hbK]
    ring
  have hlr : ∀ u ∈ U lv p, act p u ∈ U E q ∧ act q (act p u) = u := by
    intro u ⟨hu0, _⟩
    have hlv0 : u.2 ^ 2 - (algebraMap ℚ K r3 * u.1 ^ 3 + algebraMap ℚ K r2 * u.1 ^ 2 +
        algebraMap ℚ K r1 * u.1 + algebraMap ℚ K r0) = 0 := by
      rw [ev_of_rat_mul hrat_lv] at hu0
      have := (mul_eq_zero.mp hu0).resolve_left hcvK
      simpa using this
    refine ⟨⟨?_, hq1_ne _⟩, ?_⟩
    · rw [hp_act, ev_of_rat_mul hrat_E]
      simp only [fE, map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hid u.1 u.2, hlv0, mul_zero, mul_zero]
    · rw [hp_act, hq_act]
      have h1 : algebraMap ℚ K (1 / r3) = (algebraMap ℚ K r3)⁻¹ := by simp
      have h2 : algebraMap ℚ K (r2 / (3 * r3)) = algebraMap ℚ K r2 / (3 * algebraMap ℚ K r3) := by simp
      have h3 : algebraMap ℚ K (r2 / 3) = algebraMap ℚ K r2 / 3 := by simp
      ext <;> dsimp only <;> rw [h1]
      · rw [h2, h3]; field_simp [hr3K]; ring
      · field_simp [hr3K]
  have hrl : ∀ v ∈ U E q, act q v ∈ U lv p ∧ act p (act q v) = v := by
    intro v ⟨hv0, _⟩
    have hinv : act p (act q v) = v := by
      rw [hq_act, hp_act]
      have h1 : algebraMap ℚ K (1 / r3) = (algebraMap ℚ K r3)⁻¹ := by simp
      have h2 : algebraMap ℚ K (r2 / (3 * r3)) = algebraMap ℚ K r2 / (3 * algebraMap ℚ K r3) := by simp
      have h3 : algebraMap ℚ K (r2 / 3) = algebraMap ℚ K r2 / 3 := by simp
      ext <;> dsimp only <;> rw [h1]
      · rw [h2, h3]; field_simp [hr3K]; ring
      · field_simp [hr3K]
    refine ⟨⟨?_, hp1_ne _⟩, hinv⟩
    have hE0 : v.2 ^ 2 - (v.1 ^ 3 + algebraMap ℚ K a * v.1 + algebraMap ℚ K b) = 0 := by
      rw [ev_of_rat_mul hrat_E] at hv0
      have := (mul_eq_zero.mp hv0).resolve_left hceK
      simpa [fE] using this
    let u := act q v
    have hp_eq : (algebraMap ℚ K r3 * u.1 + algebraMap ℚ K (r2 / 3), algebraMap ℚ K r3 * u.2) = v := by
      rw [← hp_act u]; exact hinv
    have h1 := congrArg Prod.fst hp_eq
    have h2 := congrArg Prod.snd hp_eq
    dsimp only at h1 h2
    have hmul0 := hid u.1 u.2
    rw [h1, h2, hE0] at hmul0
    have hu0 := (mul_eq_zero.mp hmul0.symm).resolve_left (pow_ne_zero 2 hr3K)
    rw [ev_of_rat_mul hrat_lv]
    simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hu0, mul_zero]
  have hUE_nonempty : (U E q).Nonempty := by
    obtain ⟨y0, hy0⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C (algebraMap ℚ K b)) (by
      have hdeg2 : (Polynomial.X ^ 2 - Polynomial.C (algebraMap ℚ K b) : Polynomial K).natDegree = 2 := by
        rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_degree_lt (by
          calc (-(Polynomial.C (algebraMap ℚ K b)) : Polynomial K).degree ≤ 0 := by simpa using Polynomial.degree_C_le
          _ < (2 : WithBot ℕ) := by decide
          _ = (Polynomial.X ^ 2 : Polynomial K).degree := by simp)]
        simp
      rw [Polynomial.degree_eq_natDegree (fun h0 => by rw [h0, Polynomial.natDegree_zero] at hdeg2; omega), hdeg2]
      decide)
    refine ⟨(0, y0), ?_, hq1_ne _⟩
    rw [ev_of_rat_mul hrat_E]
    simp only [fE, map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_pow three_ne_zero, mul_zero, zero_add]
    have hy0' : y0 ^ 2 - algebraMap ℚ K b = 0 := by simpa using hy0
    rw [hy0', mul_zero]
  have hUlv_nonempty : (U lv p).Nonempty := by
    rcases hUE_nonempty with ⟨v, hv⟩
    exact ⟨act q v, (hrl v hv).1⟩
  have hXp : X lv p = ∅ := by
    ext u
    simp only [X, Z, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _
    change evQ p.1 u ≠ 0
    rw [evQ_of_rat_mul hp0]
    simpa using hNp.ne'
  have hXq : X E q = ∅ := by
    ext v
    simp only [X, Z, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _
    change evQ q.1 v ≠ 0
    rw [evQ_of_rat_mul hq0]
    simpa using hNq.ne'
  exact ⟨E, ce, a, b, p, q, hce, hrat_E, hE_absq, hE_deg,
    ⟨hUlv_nonempty, hUE_nonempty, hlr, hrl⟩, hXp, hXq⟩

-- Section 3: Nagell algorithm from tangent-normalized cubic l1 to Weierstrass form E.

lemma disc_ne_zero_of_one_weierstrass {E : L} {ce a b : ℚ}
    (hE_one : one E) (hE_deg : (poly E).totalDegree = 3) (hce : 0 < ce)
    (hrat_E : rat E = MvPolynomial.C ce *
      (MvPolynomial.X 1 ^ 2 - (MvPolynomial.X 0 ^ 3 + MvPolynomial.C a * MvPolynomial.X 0 +
        MvPolynomial.C b))) :
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
  intro hdisc
  have hceK : algebraMap ℚ K ce ≠ 0 := (map_ne_zero _).mpr hce.ne'
  have hdiscK : 4 * (algebraMap ℚ K a) ^ 3 + 27 * (algebraMap ℚ K b) ^ 2 = 0 := by
    have := congrArg (algebraMap ℚ K) hdisc
    simpa using this
  have hext : extK E = MvPolynomial.C (algebraMap ℚ K ce) *
      (MvPolynomial.X 1 ^ 2 - (MvPolynomial.X 0 ^ 3 + MvPolynomial.C (algebraMap ℚ K a) * MvPolynomial.X 0 +
        MvPolynomial.C (algebraMap ℚ K b))) := by
    rw [extK_of_rat_mul hrat_E]
    simp
  have hp0 : MvPolynomial.pderiv 0 (extK E) = MvPolynomial.C (algebraMap ℚ K ce) *
      (-(3 * MvPolynomial.X 0 ^ 2 + MvPolynomial.C (algebraMap ℚ K a))) := by
    rw [hext]
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
      map_sub, map_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
    simp
  have hp1 : MvPolynomial.pderiv 1 (extK E) = MvPolynomial.C (algebraMap ℚ K ce) *
      (2 * MvPolynomial.X 1) := by
    rw [hext]
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
      map_sub, map_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
    simp
  let r : K := if a = 0 then 0 else -(3 * algebraMap ℚ K b) / (2 * algebraMap ℚ K a)
  have hr_root : r ^ 3 + algebraMap ℚ K a * r + algebraMap ℚ K b = 0 := by
    by_cases ha : a = 0
    · have hb : b = 0 := by
        rw [ha] at hdisc
        have : b ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp this
      simp [r, ha, hb]
    · have haK : algebraMap ℚ K a ≠ 0 := (map_ne_zero _).mpr ha
      simp only [r, ha, ↓reduceIte]
      field_simp [haK]
      linear_combination -algebraMap ℚ K b * hdiscK
  have hr_deriv : 3 * r ^ 2 + algebraMap ℚ K a = 0 := by
    by_cases ha : a = 0
    · simp [r, ha]
    · have haK : algebraMap ℚ K a ≠ 0 := (map_ne_zero _).mpr ha
      simp only [r, ha, ↓reduceIte]
      field_simp [haK]
      linear_combination hdiscK
  have hE_r0 : MvPolynomial.eval ![r, 0] (extK E) = 0 := by
    rw [hext]
    simp only [map_mul, map_sub, map_add, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_pow two_ne_zero, zero_sub, neg_eq_zero,
      mul_eq_zero, or_iff_right hceK]
    exact hr_root
  obtain ⟨i, hi⟩ := smooth_cubic_of_one hE_one hE_deg r 0 hE_r0
  apply hi
  fin_cases i
  · dsimp; rw [hp0]
    simp only [map_mul, map_neg, map_add, map_pow, map_ofNat, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero]
    rw [hr_deriv]; ring
  · dsimp; rw [hp1]
    simp

private lemma quartic_lin_ne_zero {l1 : L} {c_pos q0 q1 q2 c0 c1 c2 c3 al be ga de : ℚ}
    (hq0 : q0 ≠ 0) (hl1 : one l1)
    (hrat1 : rat l1 = MvPolynomial.C c_pos *
      (MvPolynomial.X 1 +
        MvPolynomial.C q0 * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C q1 * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C q2 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C c0 * MvPolynomial.X 0 ^ 3 +
        MvPolynomial.C c1 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
        MvPolynomial.C c2 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C c3 * MvPolynomial.X 1 ^ 3))
    (hr3_eq : 2 * q0 * q1 - 4 * c0 = 2 * q0 * al)
    (hr2_eq : q1 ^ 2 + 2 * q0 * q2 - 4 * c1 = al ^ 2 + 2 * q0 * be)
    (hr1_eq : 2 * q1 * q2 - 4 * c2 = 2 * al * be + ga)
    (hr0_eq : q2 ^ 2 - 4 * c3 = be ^ 2 + de) :
    ga ≠ 0 ∨ de ≠ 0 := by
  by_contra hboth
  push Not at hboth
  let tRF : RatFunc K := RatFunc.X
  let Q_poly : Polynomial K := Polynomial.C (algebraMap ℚ K q0) * Polynomial.X ^ 2 +
    Polynomial.C (algebraMap ℚ K al) * Polynomial.X + Polynomial.C (algebraMap ℚ K be)
  let B_poly : Polynomial K := Polynomial.C (algebraMap ℚ K q0) * Polynomial.X ^ 2 +
    Polynomial.C (algebraMap ℚ K q1) * Polynomial.X + Polynomial.C (algebraMap ℚ K q2)
  let iK : Polynomial K →+* RatFunc K := algebraMap (Polynomial K) (RatFunc K)
  have hiK_inj : Function.Injective iK := IsFractionRing.injective (Polynomial K) (RatFunc K)
  have hQ_plus_B_ne : Q_poly + B_poly ≠ 0 := by
    intro h0
    have hc2 : (Q_poly + B_poly).coeff 2 = 0 := by rw [h0]; rfl
    have hval : (Q_poly + B_poly).coeff 2 = (2 : K) * algebraMap ℚ K q0 := by
      simp only [Q_poly, B_poly, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
      ring
    rw [hval] at hc2
    exact mul_ne_zero two_ne_zero ((map_ne_zero (algebraMap ℚ K)).mpr hq0) hc2
  let wRF : RatFunc K := iK Q_poly
  let DRF : RatFunc K := iK (Q_poly + B_poly)
  have hDRF_ne : DRF ≠ 0 := (map_ne_zero_iff iK hiK_inj).mpr hQ_plus_B_ne
  let xRF : RatFunc K := -2 * tRF / DRF
  let yRF : RatFunc K := -2 / DRF
  let φRF : ℚ →+* RatFunc K := (algebraMap K (RatFunc K)).comp (algebraMap ℚ K)
  have hRF_eq : MvPolynomial.aeval ![xRF, yRF] (extK l1) = 0 := by
    rw [extK_of_rat_mul hrat1]
    have hiKC : ∀ c : ℚ, iK (Polynomial.C (algebraMap ℚ K c)) = φRF c := fun _ => rfl
    have hiKX : iK Polynomial.X = tRF := rfl
    have hQ_val : wRF = φRF q0 * tRF ^ 2 + φRF al * tRF + φRF be := by
      simp only [wRF, Q_poly, map_add, map_mul, map_pow, hiKC, hiKX]
    have hB_val : iK B_poly = φRF q0 * tRF ^ 2 + φRF q1 * tRF + φRF q2 := by
      simp only [B_poly, map_add, map_mul, map_pow, hiKC, hiKX]
    have hD_val : DRF = wRF + iK B_poly := map_add iK Q_poly B_poly
    simp only [map_mul, map_add, map_pow, MvPolynomial.map_C, MvPolynomial.map_X,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    change φRF c_pos * (yRF + φRF q0 * xRF ^ 2 + φRF q1 * xRF * yRF + φRF q2 * yRF ^ 2 +
      φRF c0 * xRF ^ 3 + φRF c1 * xRF ^ 2 * yRF + φRF c2 * xRF * yRF ^ 2 + φRF c3 * yRF ^ 3) = 0
    have hmul : DRF ^ 3 * (yRF + φRF q0 * xRF ^ 2 + φRF q1 * xRF * yRF + φRF q2 * yRF ^ 2 +
        φRF c0 * xRF ^ 3 + φRF c1 * xRF ^ 2 * yRF + φRF c2 * xRF * yRF ^ 2 + φRF c3 * yRF ^ 3) = 0 := by
      have h3 := congrArg φRF hr3_eq
      have h2 := congrArg φRF hr2_eq
      have h1 := congrArg φRF hr1_eq
      have h0 := congrArg φRF hr0_eq
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at h3 h2 h1 h0
      have hga0 : φRF ga = 0 := by rw [hboth.1, map_zero]
      have hde0 : φRF de = 0 := by rw [hboth.2, map_zero]
      have hsq0 : wRF ^ 2 - (iK B_poly) ^ 2 +
          4 * (φRF c0 * tRF ^ 3 + φRF c1 * tRF ^ 2 + φRF c2 * tRF + φRF c3) = 0 := by
        rw [hQ_val, hB_val]
        linear_combination -tRF ^ 3 * h3 - tRF ^ 2 * h2 - tRF * h1 - h0 - tRF * hga0 - hde0
      have hcalc : DRF ^ 3 * (yRF + φRF q0 * xRF ^ 2 + φRF q1 * xRF * yRF + φRF q2 * yRF ^ 2 +
          φRF c0 * xRF ^ 3 + φRF c1 * xRF ^ 2 * yRF + φRF c2 * xRF * yRF ^ 2 + φRF c3 * yRF ^ 3) =
          -2 * (wRF ^ 2 - (iK B_poly) ^ 2 +
            4 * (φRF c0 * tRF ^ 3 + φRF c1 * tRF ^ 2 + φRF c2 * tRF + φRF c3)) := by
        dsimp only [xRF, yRF]
        field_simp [hDRF_ne]
        rw [hD_val, hB_val]
        ring
      rw [hcalc, hsq0, mul_zero]
    rw [(mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hDRF_ne), mul_zero]
  have hRF_poly : MvPolynomial.aeval ![xRF, yRF] (poly l1) = 0 := by
    rw [aeval_eq_of_commSemiring_ops ![xRF, yRF] (poly l1) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)]
    change MvPolynomial.aeval ![xRF, yRF] (MvPolynomial.map (algebraMap ℤ K) (poly l1)) = 0 at hRF_eq
    rw [MvPolynomial.aeval_map_algebraMap] at hRF_eq
    rw [aeval_eq_of_commSemiring_ops ![xRF, yRF] (poly l1) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)] at hRF_eq
    exact hRF_eq
  apply hl1.2.2
  refine ⟨xRF, yRF, hRF_poly, ?_⟩
  rintro ⟨hx, hy⟩
  have ht_eq : (RatFunc.X : RatFunc K) = xRF * yRF⁻¹ := by
    dsimp only [xRF, yRF, tRF]; field_simp [hDRF_ne]
  exact ratFunc_X_not_isAlgebraic (by rw [ht_eq]; exact hx.mul hy.inv)

private lemma quartic_to_cubic {CR : L} {cR r4 r3 r2 r1 r0 q0 al be ga de : ℚ}
    (hcR_pos : 0 < cR) (hq0 : q0 ≠ 0) (hgd_ne : ga ≠ 0 ∨ de ≠ 0)
    (hr4_eq : r4 = q0 ^ 2) (hr3_eq : r3 = 2 * q0 * al)
    (hr2_eq : r2 = al ^ 2 + 2 * q0 * be) (hr1_eq : r1 = 2 * al * be + ga)
    (hr0_eq : r0 = be ^ 2 + de)
    (hrat_CR : rat CR = MvPolynomial.C cR *
      (MvPolynomial.X 1 ^ 2 -
        (MvPolynomial.C r4 * MvPolynomial.X 0 ^ 4 + MvPolynomial.C r3 * MvPolynomial.X 0 ^ 3 +
          MvPolynomial.C r2 * MvPolynomial.X 0 ^ 2 + MvPolynomial.C r1 * MvPolynomial.X 0 +
          MvPolynomial.C r0))) :
    ∃ (CV : L) (cV s3 s2 s1 s0 : ℚ) (p2 q2m : M),
      0 < cV ∧ s3 ≠ 0 ∧ absq CR ∧ absq CV ∧
      rat CV = MvPolynomial.C cV *
        (MvPolynomial.X 1 ^ 2 - (MvPolynomial.C s3 * MvPolynomial.X 0 ^ 3 +
          MvPolynomial.C s2 * MvPolynomial.X 0 ^ 2 + MvPolynomial.C s1 * MvPolynomial.X 0 +
          MvPolynomial.C s0)) ∧
      iso CR CV p2 q2m ∧
      (X CR p2).ncard + 1 = (X CV q2m).ncard := by
  classical
  let fR : QP := MvPolynomial.X 1 ^ 2 -
    (MvPolynomial.C r4 * MvPolynomial.X 0 ^ 4 + MvPolynomial.C r3 * MvPolynomial.X 0 ^ 3 +
      MvPolynomial.C r2 * MvPolynomial.X 0 ^ 2 + MvPolynomial.C r1 * MvPolynomial.X 0 +
      MvPolynomial.C r0)
  have hcRK : algebraMap ℚ K cR ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr hcR_pos.ne'
  have hR_sq : ∀ {F : Type} [CommRing F] (φ : ℚ →+* F) (t : F),
      φ r4 * t ^ 4 + φ r3 * t ^ 3 + φ r2 * t ^ 2 + φ r1 * t + φ r0 =
      (φ q0 * t ^ 2 + φ al * t + φ be) ^ 2 + φ ga * t + φ de := by
    intro F _ φ t
    rw [hr4_eq, hr3_eq, hr2_eq, hr1_eq, hr0_eq]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  have hCR_absq : absq CR := by
    change Irreducible (extK CR)
    rw [extK_of_rat_mul hrat_CR]
    let QK : Polynomial K := Polynomial.C (algebraMap ℚ K q0) * Polynomial.X ^ 2 +
      Polynomial.C (algebraMap ℚ K al) * Polynomial.X + Polynomial.C (algebraMap ℚ K be)
    have hQK_deg : QK.natDegree = 2 :=
      Polynomial.natDegree_quadratic ((map_ne_zero (algebraMap ℚ K)).mpr hq0)
    have hgdK : algebraMap ℚ K ga ≠ 0 ∨ algebraMap ℚ K de ≠ 0 :=
      hgd_ne.imp (map_ne_zero (algebraMap ℚ K)).mpr (map_ne_zero (algebraMap ℚ K)).mpr
    have hmap : MvPolynomial.map (algebraMap ℚ K) fR =
        bvK (Polynomial.X ^ 2 - Polynomial.C
          (QK ^ 2 + Polynomial.C (algebraMap ℚ K ga) * Polynomial.X +
            Polynomial.C (algebraMap ℚ K de))) := by
      have hpoly_eq : Polynomial.C (algebraMap ℚ K r4) * Polynomial.X ^ 4 +
          Polynomial.C (algebraMap ℚ K r3) * Polynomial.X ^ 3 +
          Polynomial.C (algebraMap ℚ K r2) * Polynomial.X ^ 2 +
          Polynomial.C (algebraMap ℚ K r1) * Polynomial.X +
          Polynomial.C (algebraMap ℚ K r0) =
          QK ^ 2 + Polynomial.C (algebraMap ℚ K ga) * Polynomial.X +
            Polynomial.C (algebraMap ℚ K de) := by
        rw [hr4_eq, hr3_eq, hr2_eq, hr1_eq, hr0_eq]
        simp only [QK, map_add, map_mul, map_pow, map_ofNat]
        ring
      rw [← hpoly_eq, bvK_C_quartic_eq]
      simp [fR]
    change Irreducible (MvPolynomial.C (algebraMap ℚ K cR) * MvPolynomial.map (algebraMap ℚ K) fR)
    rw [hmap]
    have hirr := irreducible_Y_sq_sub (not_isSquare_of_quartic_plus_lin hQK_deg hgdK)
    exact (associated_unit_mul_left _ _
      ((isUnit_iff_ne_zero.mpr hcRK).map MvPolynomial.C)).irreducible_iff.mpr hirr
  let s3 : ℚ := -8 * q0
  let s2 : ℚ := 4 * al ^ 2 - 16 * q0 * be
  let s1 : ℚ := 8 * q0 * de - 4 * al * ga
  let s0 : ℚ := ga ^ 2
  have hs3_ne : s3 ≠ 0 := mul_ne_zero (by norm_num) hq0
  let fV : QP := MvPolynomial.X 1 ^ 2 -
    (MvPolynomial.C s3 * MvPolynomial.X 0 ^ 3 + MvPolynomial.C s2 * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C s1 * MvPolynomial.X 0 + MvPolynomial.C s0)
  obtain ⟨CV, cV, hcV_pos, hrat_CV, _⟩ := integral_rep fV
  have hcVK : algebraMap ℚ K cV ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr hcV_pos.ne'
  have hq0K : algebraMap ℚ K q0 ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr hq0
  have hCV_absq : absq CV := by
    change Irreducible (extK CV)
    rw [extK_of_rat_mul hrat_CV]
    have hmap : MvPolynomial.map (algebraMap ℚ K) fV =
        bvK (Polynomial.X ^ 2 - Polynomial.C
          (Polynomial.C (algebraMap ℚ K s3) * Polynomial.X ^ 3 +
            Polynomial.C (algebraMap ℚ K s2) * Polynomial.X ^ 2 +
            Polynomial.C (algebraMap ℚ K s1) * Polynomial.X + Polynomial.C (algebraMap ℚ K s0))) := by
      rw [bvK_C_cubic_eq]; simp [fV]
    rw [hmap]
    have hdeg3 : (Polynomial.C (algebraMap ℚ K s3) * Polynomial.X ^ 3 +
        Polynomial.C (algebraMap ℚ K s2) * Polynomial.X ^ 2 +
        Polynomial.C (algebraMap ℚ K s1) * Polynomial.X +
        Polynomial.C (algebraMap ℚ K s0)).natDegree = 3 :=
      Polynomial.natDegree_cubic ((map_ne_zero (algebraMap ℚ K)).mpr hs3_ne)
    have hirr := irreducible_Y_sq_sub (not_isSquare_of_natDegree_eq_three hdeg3)
    exact (associated_unit_mul_left _ _
      ((isUnit_iff_ne_zero.mpr hcVK).map MvPolynomial.C)).irreducible_iff.mpr hirr
  let Q_t : QP := MvPolynomial.C q0 * MvPolynomial.X 0 ^ 2 +
    MvPolynomial.C al * MvPolynomial.X 0 + MvPolynomial.C be
  let z_poly : QP := MvPolynomial.X 1 - Q_t
  let V_poly : QP := MvPolynomial.C (4 * q0) * z_poly * MvPolynomial.X 0 +
    MvPolynomial.C (2 * al) * z_poly - MvPolynomial.C ga
  obtain ⟨Np2, p2, hNp2, hp20, hp21, hp22⟩ := mkMap_of_QP z_poly (z_poly * z_poly) (V_poly * z_poly)
  let U_lin : QP := MvPolynomial.X 1 - MvPolynomial.C (2 * al) * MvPolynomial.X 0 + MvPolynomial.C ga
  let D2 : QP := MvPolynomial.C (16 * q0 ^ 2) * MvPolynomial.X 0 ^ 2
  let t_num : QP := MvPolynomial.C (4 * q0) * MvPolynomial.X 0 * U_lin
  let w_num : QP := MvPolynomial.C (16 * q0 ^ 2) * MvPolynomial.X 0 ^ 3 +
    MvPolynomial.C q0 * U_lin ^ 2 + MvPolynomial.C (4 * q0 * al) * MvPolynomial.X 0 * U_lin +
    MvPolynomial.C (16 * q0 ^ 2 * be) * MvPolynomial.X 0 ^ 2
  obtain ⟨Nq2, q2m, hNq2, hq20, hq21, hq22⟩ := mkMap_of_QP D2 t_num w_num
  have hNp2K : algebraMap ℚ K Np2 ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr hNp2.ne'
  have hNq2K : algebraMap ℚ K Nq2 ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr hNq2.ne'
  let QK_fn (t : K) : K := algebraMap ℚ K q0 * t ^ 2 + algebraMap ℚ K al * t + algebraMap ℚ K be
  let SK_fn (z : K) : K :=
    algebraMap ℚ K s3 * z ^ 3 + algebraMap ℚ K s2 * z ^ 2 +
    algebraMap ℚ K s1 * z + algebraMap ℚ K s0
  have hev_CR_Q : ∀ t w : K, ev CR (t, w) =
      algebraMap ℚ K cR * (w ^ 2 - (QK_fn t ^ 2 + algebraMap ℚ K ga * t + algebraMap ℚ K de)) := by
    intro t w
    rw [ev_of_rat_mul hrat_CR]
    congr 1
    simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hR_sq (algebraMap ℚ K) t]
  have hev_CV : ∀ z V : K, ev CV (z, V) = algebraMap ℚ K cV * (V ^ 2 - SK_fn z) := by
    intro z V
    rw [ev_of_rat_mul hrat_CV]
    simp only [fV, SK_fn, map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hp21_iff : ∀ u : K × K, ev p2.1 u = 0 ↔ u.2 - QK_fn u.1 = 0 := by
    intro u
    rw [ev_of_rat_mul hp20, mul_eq_zero, or_iff_right hNp2K]
    simp only [z_poly, Q_t, QK_fn, map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h16q : (16 : ℚ) * q0 ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hq0)
  have h16K : algebraMap ℚ K (16 * q0 ^ 2) ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr h16q
  have hq21_iff : ∀ v : K × K, ev q2m.1 v = 0 ↔ v.1 = 0 := by
    intro v
    rw [ev_of_rat_mul hq20, mul_eq_zero, or_iff_right hNq2K]
    dsimp only [D2]
    rw [map_mul, MvPolynomial.aeval_C, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      mul_eq_zero, or_iff_right h16K, sq_eq_zero_iff]
  have hQ_eval : ∀ u : K × K, MvPolynomial.aeval ![u.1, u.2] Q_t = QK_fn u.1 := by
    intro u
    simp only [Q_t, QK_fn, map_add, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero]
  have hact_p2 : ∀ u : K × K, u.2 - QK_fn u.1 ≠ 0 →
      let z := u.2 - QK_fn u.1
      act p2 u = (z, 4 * algebraMap ℚ K q0 * z * u.1 + 2 * algebraMap ℚ K al * z - algebraMap ℚ K ga) := by
    intro u hz
    unfold act
    rw [ev_of_rat_mul hp20, ev_of_rat_mul hp21, ev_of_rat_mul hp22]
    have hz_ev : MvPolynomial.aeval ![u.1, u.2] z_poly = u.2 - QK_fn u.1 := by
      simp only [z_poly, map_sub, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, hQ_eval]
    have hV_ev : MvPolynomial.aeval ![u.1, u.2] V_poly =
        4 * algebraMap ℚ K q0 * (u.2 - QK_fn u.1) * u.1 +
        2 * algebraMap ℚ K al * (u.2 - QK_fn u.1) - algebraMap ℚ K ga := by
      simp only [V_poly, map_sub, map_add, map_mul, map_ofNat, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, Matrix.cons_val_zero, hz_ev]
    simp only [map_mul, hz_ev, hV_ev]
    ext <;> dsimp only
    · rw [mul_div_mul_left _ _ hNp2K, mul_div_cancel_left₀ _ hz]
    · rw [mul_div_mul_left _ _ hNp2K, mul_div_cancel_right₀ _ hz]
  have hact_q2 : ∀ v : K × K, v.1 ≠ 0 →
      let t := (v.2 - 2 * algebraMap ℚ K al * v.1 + algebraMap ℚ K ga) / (4 * algebraMap ℚ K q0 * v.1)
      act q2m v = (t, v.1 + QK_fn t) := by
    intro v hv1
    unfold act
    rw [ev_of_rat_mul hq20, ev_of_rat_mul hq21, ev_of_rat_mul hq22]
    simp only [D2, t_num, w_num, U_lin, map_sub, map_add, map_mul, map_pow, map_ofNat,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one, QK_fn]
    ext <;> dsimp only <;> field_simp [hNq2K, hq0K, hv1] <;> ring
  have hlr_2 : ∀ u ∈ U CR p2, act p2 u ∈ U CV q2m ∧ act q2m (act p2 u) = u := by
    intro u ⟨hu0, hup1⟩
    have hz_ne : u.2 - QK_fn u.1 ≠ 0 := fun h => hup1 ((hp21_iff u).mpr h)
    have hCR0 : u.2 ^ 2 - (QK_fn u.1 ^ 2 + algebraMap ℚ K ga * u.1 + algebraMap ℚ K de) = 0 := by
      rw [hev_CR_Q] at hu0; exact (mul_eq_zero.mp hu0).resolve_left hcRK
    rw [hact_p2 u hz_ne]
    let z := u.2 - QK_fn u.1
    have hz_ne' : z ≠ 0 := hz_ne
    let V := 4 * algebraMap ℚ K q0 * z * u.1 + 2 * algebraMap ℚ K al * z - algebraMap ℚ K ga
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hev_CV]
      have hV0 : V ^ 2 - SK_fn z = 0 := by
        have hid : V ^ 2 - SK_fn z =
            8 * algebraMap ℚ K q0 * z *
              (u.2 ^ 2 - (QK_fn u.1 ^ 2 + algebraMap ℚ K ga * u.1 + algebraMap ℚ K de)) := by
          dsimp only [V, SK_fn, z, QK_fn, s3, s2, s1, s0]
          simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat]
          ring
        rw [hid, hCR0, mul_zero]
      rw [hV0, mul_zero]
    · rw [ne_eq, hq21_iff]; exact hz_ne'
    · rw [hact_q2 (z, V) hz_ne']
      dsimp only
      have ht_rec : (V - 2 * algebraMap ℚ K al * z + algebraMap ℚ K ga) /
          (4 * algebraMap ℚ K q0 * z) = u.1 := by
        dsimp only [V]; field_simp [hq0K, hz_ne']; ring
      rw [ht_rec]
      ext <;> dsimp only [z] <;> ring
  have hrl_2 : ∀ v ∈ U CV q2m, act q2m v ∈ U CR p2 ∧ act p2 (act q2m v) = v := by
    intro v ⟨hv0, hvq1⟩
    have hv1 : v.1 ≠ 0 := fun h => hvq1 ((hq21_iff v).mpr h)
    have hCV0 : v.2 ^ 2 - SK_fn v.1 = 0 := by
      rw [hev_CV] at hv0; exact (mul_eq_zero.mp hv0).resolve_left hcVK
    rw [hact_q2 v hv1]
    let t := (v.2 - 2 * algebraMap ℚ K al * v.1 + algebraMap ℚ K ga) / (4 * algebraMap ℚ K q0 * v.1)
    let w := v.1 + QK_fn t
    have hw_sub : w - QK_fn t = v.1 := by dsimp only [w]; ring
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hev_CR_Q]
      have h8 : 8 * algebraMap ℚ K q0 * v.1 *
          (w ^ 2 - (QK_fn t ^ 2 + algebraMap ℚ K ga * t + algebraMap ℚ K de)) =
          v.2 ^ 2 - SK_fn v.1 := by
        dsimp only [w, t, QK_fn, SK_fn, s3, s2, s1, s0]
        simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat]
        field_simp [hq0K, hv1]
        ring
      rw [hCV0] at h8
      have h8ne : 8 * algebraMap ℚ K q0 * v.1 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hq0K) hv1
      rw [(mul_eq_zero.mp h8).resolve_left h8ne, mul_zero]
    · rw [ne_eq, hp21_iff, hw_sub]; exact hv1
    · rw [hact_p2 (t, w) (by rw [hw_sub]; exact hv1)]
      dsimp only
      rw [hw_sub]
      ext
      · rfl
      · dsimp only [t]; field_simp [hq0K, hv1]; ring
  have hUCV_nonempty : (U CV q2m).Nonempty := by
    have hnd : ¬ extK CV ∣ extK q2m.1 := by
      intro hdvd
      have hdeg_q21 : (extK q2m.1).totalDegree ≤ 2 := by
        rw [extK_of_rat_mul hq20]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        dsimp only [D2]
        have hX2 : (MvPolynomial.X (0 : Fin 2) ^ 2 : R).totalDegree ≤ 2 := by
          rw [pow_two]; exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_X])
        rw [map_mul, MvPolynomial.map_C, map_pow, MvPolynomial.map_X]
        exact (MvPolynomial.totalDegree_mul _ _).trans
          (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hX2)
      have hq21_ne : extK q2m.1 ≠ 0 := by
        rw [extK_of_rat_mul hq20]
        refine mul_ne_zero (MvPolynomial.C_ne_zero.mpr hNq2K) ?_
        dsimp only [D2]
        rw [map_mul, MvPolynomial.map_C, map_pow, MvPolynomial.map_X]
        exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr h16K)
          (pow_ne_zero 2 (MvPolynomial.X_ne_zero 0))
      have hCV_deg : (extK CV).totalDegree = 3 := by
        have hcoeff : (MvPolynomial.map (algebraMap ℚ K) fV).coeff (Finsupp.single 0 3) =
            -algebraMap ℚ K s3 := by
          rw [MvPolynomial.coeff_map]
          have hq : fV.coeff (Finsupp.single 0 3) = -s3 := by
            have hne1 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single 0 3 := by
              intro h; have := DFunLike.congr_fun h 0; simp at this
            have hne2 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 0 3 := by
              intro h; have := DFunLike.congr_fun h 0; simp at this
            have hne3 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 0 3 := by
              intro h; have := DFunLike.congr_fun h 0; simp at this
            have hne4 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 3 := by
              intro h; have := DFunLike.congr_fun h 0; simp at this
            simp only [fV, MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
              MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
              MvPolynomial.coeff_X, MvPolynomial.coeff_C, hne1, hne2, hne3, hne4, ↓reduceIte,
              mul_zero, mul_one, add_zero, zero_sub]
          rw [hq, map_neg]
        have hfV_ne : MvPolynomial.map (algebraMap ℚ K) fV ≠ 0 := by
          intro h0
          have := congrArg (fun p : R => p.coeff (Finsupp.single 0 3)) h0
          rw [hcoeff, MvPolynomial.coeff_zero] at this
          exact neg_ne_zero.mpr ((map_ne_zero (algebraMap ℚ K)).mpr hs3_ne) this
        rw [extK_of_rat_mul hrat_CV,
          MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.C_ne_zero.mpr hcVK) hfV_ne,
          MvPolynomial.totalDegree_C, zero_add]
        have hle : (MvPolynomial.map (algebraMap ℚ K) fV).totalDegree ≤ 3 := by
          simp only [fV, map_sub, map_add, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X]
          refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
          · rw [pow_two]; exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_X]; omega)
          · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
            refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
            · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
              · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
                rw [MvPolynomial.totalDegree_C, zero_add, pow_succ, pow_two]
                refine (MvPolynomial.totalDegree_mul _ _).trans ?_
                have h2 : ((MvPolynomial.X 0 : R) * MvPolynomial.X 0).totalDegree ≤ 2 :=
                  (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_X])
                rw [MvPolynomial.totalDegree_X]; omega
              · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
                rw [MvPolynomial.totalDegree_C, zero_add, pow_two]
                exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_X]; omega)
            · exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]; omega)
        have hge : 3 ≤ (MvPolynomial.map (algebraMap ℚ K) fV).totalDegree := by
          have := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr
            (by rw [hcoeff]; exact neg_ne_zero.mpr ((map_ne_zero (algebraMap ℚ K)).mpr hs3_ne)))
          rw [fin2_finsupp_sum] at this
          simpa using this
        omega
      rcases hdvd with ⟨r, hr⟩
      have hr_ne : r ≠ 0 := fun h0 => hq21_ne (by rw [hr, h0, mul_zero])
      have hCV_ne : extK CV ≠ 0 := hCV_absq.ne_zero
      have h3 : 3 ≤ (extK q2m.1).totalDegree := by
        rw [hr, MvPolynomial.totalDegree_mul_of_isDomain hCV_ne hr_ne, hCV_deg]
        omega
      omega
    obtain ⟨a, b, ha, hb⟩ := exists_K_point_avoiding hCV_absq hnd
    exact ⟨(a, b), by rwa [ev_eq_eval_extK], by rwa [ev_eq_eval_extK]⟩
  have hUCR2_nonempty : (U CR p2).Nonempty := by
    rcases hUCV_nonempty with ⟨v, hv⟩
    exact ⟨act q2m v, (hrl_2 v hv).1⟩
  have hiso_2 : iso CR CV p2 q2m := ⟨hUCR2_nonempty, hUCV_nonempty, hlr_2, hrl_2⟩
  have hcard_2 : (X CR p2).ncard + 1 = (X CV q2m).ncard := by
    have hXp2_iff : ∀ u : ℚ × ℚ, u ∈ X CR p2 ↔
        u.2 = q0 * u.1 ^ 2 + al * u.1 + be ∧ ga * u.1 + de = 0 := by
      intro ⟨t, w⟩
      simp only [X, Z, Set.mem_inter_iff, Set.mem_ofPred_eq]
      change (evQ CR (t, w) = 0 ∧ evQ p2.1 (t, w) = 0) ↔ _
      rw [evQ_of_rat_mul hrat_CR, evQ_of_rat_mul hp20, mul_eq_zero, or_iff_right hcR_pos.ne',
        mul_eq_zero, or_iff_right hNp2.ne']
      simp only [z_poly, Q_t, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_X,
        MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hR := hR_sq (RingHom.id ℚ) t
      simp only [RingHom.id_apply] at hR
      rw [hR]
      constructor
      · rintro ⟨h1, h2⟩
        have hw : w = q0 * t ^ 2 + al * t + be := by linarith
        subst hw
        exact ⟨rfl, by linarith⟩
      · rintro ⟨hw, hlin⟩
        subst hw
        exact ⟨by linarith, by ring⟩
    have hXq2_iff : ∀ v : ℚ × ℚ, v ∈ X CV q2m ↔ v.1 = 0 ∧ v.2 ^ 2 = ga ^ 2 := by
      intro ⟨z, V⟩
      simp only [X, Z, Set.mem_inter_iff, Set.mem_ofPred_eq]
      change (evQ CV (z, V) = 0 ∧ evQ q2m.1 (z, V) = 0) ↔ _
      rw [evQ_of_rat_mul hrat_CV, evQ_of_rat_mul hq20, mul_eq_zero, or_iff_right hcV_pos.ne',
        mul_eq_zero, or_iff_right hNq2.ne']
      simp only [fV, D2, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_X,
        MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, s0]
      have h16 : (16 : ℚ) * q0 ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hq0)
      rw [mul_eq_zero, or_iff_right h16, sq_eq_zero_iff]
      constructor
      · rintro ⟨h1, rfl⟩
        refine ⟨rfl, ?_⟩
        simp only [zero_pow three_ne_zero, zero_pow two_ne_zero, mul_zero, zero_add] at h1
        linarith
      · rintro ⟨rfl, h2⟩
        refine ⟨?_, rfl⟩
        simp only [zero_pow three_ne_zero, zero_pow two_ne_zero, mul_zero, zero_add]
        linarith
    by_cases hga : ga = 0
    · have hde : de ≠ 0 := hgd_ne.resolve_left (not_not.mpr hga)
      have hXp2_emp : X CR p2 = ∅ := by
        ext u; rw [hXp2_iff]; simp only [hga, hde, zero_mul, zero_add, and_false, Set.mem_empty_iff_false]
      have hXq2_sing : X CV q2m = {(0, 0)} := by
        ext ⟨z, V⟩; rw [hXq2_iff]
        simp only [hga, zero_pow two_ne_zero, sq_eq_zero_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      rw [hXp2_emp, hXq2_sing, Set.ncard_empty, Set.ncard_singleton]
    · let t0 : ℚ := -de / ga
      let w0 : ℚ := q0 * t0 ^ 2 + al * t0 + be
      have hXp2_sing : X CR p2 = {(t0, w0)} := by
        ext ⟨t, w⟩
        rw [hXp2_iff]
        simp only [Set.mem_singleton_iff, Prod.mk.injEq]
        constructor
        · rintro ⟨hw, hlin⟩
          subst hw
          have ht : t = t0 := by dsimp [t0]; field_simp [hga]; linarith
          subst ht; exact ⟨rfl, rfl⟩
        · rintro ⟨rfl, rfl⟩
          refine ⟨rfl, ?_⟩
          dsimp [t0]; field_simp [hga]; ring
      have hXq2_pair : X CV q2m = {(0, ga), (0, -ga)} := by
        ext ⟨z, V⟩
        rw [hXq2_iff]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, sq_eq_sq_iff_eq_or_eq_neg]
        tauto
      have hne : ((0 : ℚ), ga) ≠ (0, -ga) := by
        intro h; have := congrArg Prod.snd h; exact hga (by linarith)
      rw [hXp2_sing, hXq2_pair, Set.ncard_singleton, Set.ncard_pair hne]
  exact ⟨CV, cV, s3, s2, s1, s0, p2, q2m, hcV_pos, hs3_ne, hCR_absq, hCV_absq, hrat_CV, hiso_2, hcard_2⟩

lemma cubic_to_weierstrass {l1 : L} {c_pos q0 q1 q2 c0 c1 c2 c3 : ℚ}
    (hc_pos : 0 < c_pos) (hl1 : one l1) (hdeg1 : (poly l1).totalDegree = 3)
    (hrat1 : rat l1 = MvPolynomial.C c_pos *
      (MvPolynomial.X 1 +
        MvPolynomial.C q0 * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C q1 * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C q2 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C c0 * MvPolynomial.X 0 ^ 3 +
        MvPolynomial.C c1 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
        MvPolynomial.C c2 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C c3 * MvPolynomial.X 1 ^ 3)) :
    ∃ (E : L) (ce a b : ℚ) (p q : M),
      0 < ce ∧
      rat E = MvPolynomial.C ce *
        (MvPolynomial.X 1 ^ 2 - (MvPolynomial.X 0 ^ 3 + MvPolynomial.C a * MvPolynomial.X 0 +
          MvPolynomial.C b)) ∧
      one E ∧ (poly E).totalDegree = 3 ∧ 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 ∧
      iso l1 E p q ∧
      (X l1 p).ncard + (Dset l1).ncard = (X E q).ncard + 1 := by
  classical
  let r4 : ℚ := q0 ^ 2
  let r3 : ℚ := 2 * q0 * q1 - 4 * c0
  let r2 : ℚ := q1 ^ 2 + 2 * q0 * q2 - 4 * c1
  let r1 : ℚ := 2 * q1 * q2 - 4 * c2
  let r0 : ℚ := q2 ^ 2 - 4 * c3
  let fR : QP := MvPolynomial.X 1 ^ 2 -
    (MvPolynomial.C r4 * MvPolynomial.X 0 ^ 4 + MvPolynomial.C r3 * MvPolynomial.X 0 ^ 3 +
      MvPolynomial.C r2 * MvPolynomial.X 0 ^ 2 + MvPolynomial.C r1 * MvPolynomial.X 0 +
      MvPolynomial.C r0)
  obtain ⟨CR, cR, hcR_pos, hrat_CR, _⟩ := integral_rep fR
  have hc_posK : algebraMap ℚ K c_pos ≠ 0 := (map_ne_zero _).mpr hc_pos.ne'
  have hcRK : algebraMap ℚ K cR ≠ 0 := (map_ne_zero _).mpr hcR_pos.ne'
  -- Forward map pR : l1 -> CR: t = x/y, w = (2 A_hom(x,y) + B_hom(x,y)) / y^2.
  let B_hom : QP := MvPolynomial.C q0 * MvPolynomial.X 0 ^ 2 +
    MvPolynomial.C q1 * MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.C q2 * MvPolynomial.X 1 ^ 2
  let A_hom : QP := MvPolynomial.C c0 * MvPolynomial.X 0 ^ 3 +
    MvPolynomial.C c1 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
    MvPolynomial.C c2 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
    MvPolynomial.C c3 * MvPolynomial.X 1 ^ 3
  obtain ⟨NpR, pR, hNpR, hpR0, hpR1, hpR2⟩ := mkMap_of_QP
    (MvPolynomial.X 1 ^ 2 : QP)
    (MvPolynomial.X 0 * MvPolynomial.X 1)
    (2 * A_hom + B_hom)
  -- Inverse map qR : CR -> l1: x = -2 t / (w + B(t)), y = -2 / (w + B(t)).
  let B_t : QP := MvPolynomial.C q0 * MvPolynomial.X 0 ^ 2 +
    MvPolynomial.C q1 * MvPolynomial.X 0 + MvPolynomial.C q2
  obtain ⟨NqR, qR, hNqR, hqR0, hqR1, hqR2⟩ := mkMap_of_QP
    (MvPolynomial.X 1 + B_t)
    (-(2 * MvPolynomial.X 0))
    (-2 : QP)
  have hNpRK : algebraMap ℚ K NpR ≠ 0 := (map_ne_zero _).mpr hNpR.ne'
  have hNqRK : algebraMap ℚ K NqR ≠ 0 := (map_ne_zero _).mpr hNqR.ne'
  -- Evaluation formulas over K.
  let FK (x y : K) : K :=
    y + algebraMap ℚ K q0 * x ^ 2 + algebraMap ℚ K q1 * x * y + algebraMap ℚ K q2 * y ^ 2 +
    algebraMap ℚ K c0 * x ^ 3 + algebraMap ℚ K c1 * x ^ 2 * y +
    algebraMap ℚ K c2 * x * y ^ 2 + algebraMap ℚ K c3 * y ^ 3
  let BK (t : K) : K := algebraMap ℚ K q0 * t ^ 2 + algebraMap ℚ K q1 * t + algebraMap ℚ K q2
  let AK (t : K) : K :=
    algebraMap ℚ K c0 * t ^ 3 + algebraMap ℚ K c1 * t ^ 2 + algebraMap ℚ K c2 * t + algebraMap ℚ K c3
  let RK (t : K) : K := BK t ^ 2 - 4 * AK t
  have hev_l1 : ∀ x y : K, ev l1 (x, y) = algebraMap ℚ K c_pos * FK x y := by
    intro x y; rw [ev_of_rat_mul hrat1]; simp [FK]
  have hev_CR : ∀ t w : K, ev CR (t, w) = algebraMap ℚ K cR * (w ^ 2 - RK t) := by
    intro t w
    rw [ev_of_rat_mul hrat_CR]
    congr 1
    simp only [fR, map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, RK, BK, AK, r4, r3, r2, r1, r0, map_ofNat]
    ring
  have hpR1_iff : ∀ u : K × K, ev pR.1 u = 0 ↔ u.2 = 0 := by
    intro u
    rw [ev_of_rat_mul hpR0, mul_eq_zero, or_iff_right hNpRK]
    simp
  have hqR1_iff : ∀ v : K × K, ev qR.1 v = 0 ↔ v.2 + BK v.1 = 0 := by
    intro v
    rw [ev_of_rat_mul hqR0, mul_eq_zero, or_iff_right hNqRK]
    simp [B_t, BK]
  have hact_pR : ∀ u : K × K, u.2 ≠ 0 →
      act pR u = (u.1 / u.2, 2 * AK (u.1 / u.2) * u.2 + BK (u.1 / u.2)) := by
    intro u hu2
    unfold act
    rw [ev_of_rat_mul hpR0, ev_of_rat_mul hpR1, ev_of_rat_mul hpR2]
    simp only [A_hom, B_hom, map_add, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one, AK, BK]
    ext <;> dsimp only
    · field_simp [hNpRK, hu2]
    · field_simp [hNpRK, hu2]
  have hact_qR : ∀ v : K × K,
      act qR v = (-2 * v.1 / (v.2 + BK v.1), -2 / (v.2 + BK v.1)) := by
    intro v
    unfold act
    rw [ev_of_rat_mul hqR0, ev_of_rat_mul hqR1, ev_of_rat_mul hqR2]
    simp only [B_t, map_add, map_mul, map_pow, map_neg, map_ofNat, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one, BK]
    ext <;> dsimp only <;> rw [mul_div_mul_left _ _ hNqRK] <;> ring
  have hlr_R : ∀ u ∈ U l1 pR, act pR u ∈ U CR qR ∧ act qR (act pR u) = u := by
    intro u ⟨hu0, hup1⟩
    have hu2 : u.2 ≠ 0 := fun h => hup1 ((hpR1_iff u).mpr h)
    have hF0 : FK u.1 u.2 = 0 := by
      rw [hev_l1] at hu0; exact (mul_eq_zero.mp hu0).resolve_left hc_posK
    let t := u.1 / u.2
    have hx_eq : u.1 = t * u.2 := (div_mul_cancel₀ u.1 hu2).symm
    have hquad : 1 + BK t * u.2 + AK t * u.2 ^ 2 = 0 := by
      have hmul : u.2 * (1 + BK t * u.2 + AK t * u.2 ^ 2) = FK u.1 u.2 := by
        dsimp only [FK, BK, AK]; rw [hx_eq]; ring
      rw [hF0] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left hu2
    rw [hact_pR u hu2]
    let w := 2 * AK t * u.2 + BK t
    have hw_plus : w + BK t = -2 / u.2 := by
      have h1 : u.2 * (w + BK t) = -2 := by
        dsimp only [w]; linear_combination 2 * hquad
      exact (eq_div_iff hu2).mpr (by rw [mul_comm]; exact h1)
    have hw_plus_ne : w + BK t ≠ 0 := by
      rw [hw_plus]; exact div_ne_zero (neg_ne_zero.mpr two_ne_zero) hu2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hev_CR]
      have hw2 : w ^ 2 - RK t = 0 := by
        dsimp only [w, RK]; linear_combination 4 * AK t * hquad
      rw [hw2, mul_zero]
    · rw [ne_eq, hqR1_iff]; exact hw_plus_ne
    · rw [hact_qR]
      change (-2 * t / (w + BK t), -2 / (w + BK t)) = u
      rw [hw_plus]
      ext <;> dsimp only
      · rw [hx_eq]; field_simp [hu2]
      · field_simp [hu2]
  have hrl_R : ∀ v ∈ U CR qR, act qR v ∈ U l1 pR ∧ act pR (act qR v) = v := by
    intro v ⟨hv0, hvq1⟩
    have hD_ne : v.2 + BK v.1 ≠ 0 := fun h => hvq1 ((hqR1_iff v).mpr h)
    have hCR0 : v.2 ^ 2 - RK v.1 = 0 := by
      rw [hev_CR] at hv0; exact (mul_eq_zero.mp hv0).resolve_left hcRK
    rw [hact_qR v]
    let D := v.2 + BK v.1
    have hD_ne' : D ≠ 0 := hD_ne
    let x := -2 * v.1 / D
    let y := -2 / D
    have hy_ne : y ≠ 0 := div_ne_zero (neg_ne_zero.mpr two_ne_zero) hD_ne'
    have hxy_rat : x / y = v.1 := by dsimp only [x, y]; field_simp [hD_ne']
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hev_l1]
      have hF : FK x y = 0 := by
        have h1 : D ^ 3 * FK x y = -2 * (v.2 ^ 2 - RK v.1) := by
          dsimp only [FK, x, y, RK]
          field_simp [hD_ne']
          dsimp only [D, BK, AK]
          ring
        rw [hCR0, mul_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 3 hD_ne')
      rw [hF, mul_zero]
    · rw [ne_eq, hpR1_iff]; exact hy_ne
    · rw [hact_pR (x, y) hy_ne]
      dsimp only
      rw [hxy_rat]
      ext
      · rfl
      · dsimp only [y, D]
        have h4A : -4 * AK v.1 = (v.2 - BK v.1) * (v.2 + BK v.1) := by
          dsimp only [RK] at hCR0; linear_combination -hCR0
        have hmul : (2 * AK v.1 * (-2 / (v.2 + BK v.1)) + BK v.1) * (v.2 + BK v.1) =
            v.2 * (v.2 + BK v.1) := by
          calc
            (2 * AK v.1 * (-2 / (v.2 + BK v.1)) + BK v.1) * (v.2 + BK v.1)
                = 2 * AK v.1 * ((-2 / (v.2 + BK v.1)) * (v.2 + BK v.1)) + BK v.1 * (v.2 + BK v.1) := by ring
            _ = -4 * AK v.1 + BK v.1 * (v.2 + BK v.1) := by rw [div_mul_cancel₀ _ hD_ne]; ring
            _ = (v.2 - BK v.1) * (v.2 + BK v.1) + BK v.1 * (v.2 + BK v.1) := by rw [h4A]
            _ = v.2 * (v.2 + BK v.1) := by ring
        exact mul_right_cancel₀ hD_ne hmul
  have hUl1_nonempty : (U l1 pR).Nonempty := by
    have hnd : ¬ extK l1 ∣ extK pR.1 := by
      intro hdvd
      have hdeg_pR1 : (extK pR.1).totalDegree ≤ 2 := by
        rw [extK_of_rat_mul hpR0]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add, map_pow, MvPolynomial.map_X, pow_two]
        exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
      have hpR1_ne : extK pR.1 ≠ 0 := by
        rw [extK_of_rat_mul hpR0]
        exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr hNpRK)
          (by rw [map_pow, MvPolynomial.map_X]; exact pow_ne_zero 2 (MvPolynomial.X_ne_zero 1))
      rcases hdvd with ⟨r, hr⟩
      have hr_ne : r ≠ 0 := fun h0 => hpR1_ne (by rw [hr, h0, mul_zero])
      have hl1_ne : extK l1 ≠ 0 := hl1.1.ne_zero
      have h3 : 3 ≤ (extK pR.1).totalDegree := by
        rw [hr, MvPolynomial.totalDegree_mul_of_isDomain hl1_ne hr_ne, totalDegree_extK, hdeg1]
        omega
      omega
    obtain ⟨a, b, ha, hb⟩ := exists_K_point_avoiding hl1.1 hnd
    exact ⟨(a, b), by rwa [ev_eq_eval_extK], by rwa [ev_eq_eval_extK]⟩
  have hUCR_nonempty : (U CR qR).Nonempty := by
    rcases hUl1_nonempty with ⟨u, hu⟩
    exact ⟨act pR u, (hlr_R u hu).1⟩
  have hiso_R : iso l1 CR pR qR := ⟨hUl1_nonempty, hUCR_nonempty, hlr_R, hrl_R⟩
  -- Compute |X l1 pR| and relate |Dset l1| to |X CR qR|.
  have hXpR_card : (X l1 pR).ncard = 1 + if q0 ≠ 0 ∧ c0 ≠ 0 then 1 else 0 := by
    have hX_iff : ∀ u : ℚ × ℚ, u ∈ X l1 pR ↔ u.2 = 0 ∧ u.1 ^ 2 * (q0 + c0 * u.1) = 0 := by
      intro u
      simp only [X, Z, Set.mem_inter_iff, Set.mem_ofPred_eq]
      change (evQ l1 u = 0 ∧ evQ pR.1 u = 0) ↔ _
      rw [evQ_of_rat_mul hrat1, evQ_of_rat_mul hpR0, mul_eq_zero, or_iff_right hc_pos.ne',
        mul_eq_zero, or_iff_right hNpR.ne']
      simp only [map_add, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one, sq_eq_zero_iff]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h2, ?_⟩
        rw [h2] at h1
        linear_combination h1
      · rintro ⟨h2, h1⟩
        refine ⟨?_, h2⟩
        rw [h2]
        linear_combination h1
    by_cases hqc : q0 ≠ 0 ∧ c0 ≠ 0
    · have hset : X l1 pR = {(0, 0), (-q0 / c0, 0)} := by
        ext ⟨x, y⟩
        rw [hX_iff]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, mul_eq_zero,
          sq_eq_zero_iff]
        constructor
        · rintro ⟨rfl, rfl | hlin⟩
          · left; exact ⟨rfl, rfl⟩
          · right; refine ⟨?_, rfl⟩; field_simp [hqc.2]; linear_combination hlin
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨rfl, Or.inl rfl⟩
          · refine ⟨rfl, Or.inr ?_⟩; field_simp [hqc.2]; ring
      have hne : ((0 : ℚ), (0 : ℚ)) ≠ (-q0 / c0, 0) := by
        intro h
        have hx := congrArg Prod.fst h
        have : q0 = 0 := by
          have := (div_eq_zero_iff.mp hx.symm).resolve_right hqc.2
          linarith
        exact hqc.1 this
      rw [hset, Set.ncard_pair hne, if_pos hqc]
    · have hset : X l1 pR = {(0, 0)} := by
        ext ⟨x, y⟩
        rw [hX_iff]
        simp only [Set.mem_singleton_iff, Prod.mk.injEq, mul_eq_zero, sq_eq_zero_iff]
        constructor
        · rintro ⟨rfl, rfl | hlin⟩
          · exact ⟨rfl, rfl⟩
          · by_cases hq0 : q0 = 0
            · subst hq0
              have hc0 : c0 ≠ 0 := by
                intro hc0_eq
                -- If q0 = 0 and c0 = 0, then Y divides extK l1, contradicting absq l1!
                have hy_dvd : MvPolynomial.X 1 ∣ extK l1 := by
                  rw [extK_of_rat_mul hrat1]
                  refine ⟨MvPolynomial.C (algebraMap ℚ K c_pos) *
                    (1 + MvPolynomial.C (algebraMap ℚ K q1) * MvPolynomial.X 0 +
                      MvPolynomial.C (algebraMap ℚ K q2) * MvPolynomial.X 1 +
                      MvPolynomial.C (algebraMap ℚ K c1) * MvPolynomial.X 0 ^ 2 +
                      MvPolynomial.C (algebraMap ℚ K c2) * MvPolynomial.X 0 * MvPolynomial.X 1 +
                      MvPolynomial.C (algebraMap ℚ K c3) * MvPolynomial.X 1 ^ 2), ?_⟩
                  simp only [hc0_eq, map_add, map_mul, map_pow, map_zero, MvPolynomial.map_C,
                    MvPolynomial.map_X, zero_mul, add_zero]
                  ring
                rcases hy_dvd with ⟨r, hr⟩
                have hl1_ne : extK l1 ≠ 0 := hl1.1.ne_zero
                have hr_ne : r ≠ 0 := fun h0 => hl1_ne (by rw [hr, h0, mul_zero])
                have hr_deg : r.totalDegree = 2 := by
                  have := MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero (1 : Fin 2)) hr_ne
                  rw [← hr, totalDegree_extK, hdeg1, MvPolynomial.totalDegree_X] at this
                  omega
                rcases hl1.1.isUnit_or_isUnit hr with hU | hU
                · have := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hU).2
                  rw [MvPolynomial.totalDegree_X] at this; omega
                · have := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hU).2; omega
              have hx0 : x = 0 := (mul_eq_zero.mp (by simpa using hlin)).resolve_left hc0
              exact ⟨hx0, rfl⟩
            · have hc0 : c0 = 0 := by by_contra h; exact hqc ⟨hq0, h⟩
              rw [hc0, zero_mul, add_zero] at hlin
              exact (hq0 hlin).elim
        · rintro ⟨rfl, rfl⟩; exact ⟨rfl, Or.inl rfl⟩
      rw [hset, Set.ncard_singleton, if_neg hqc]
  have hAQ_roots : ∀ t : ℚ, (t, -(q0 * t ^ 2 + q1 * t + q2)) ∈ X CR qR ↔
      c0 * t ^ 3 + c1 * t ^ 2 + c2 * t + c3 = 0 := by
    intro t
    simp only [X, Z, Set.mem_inter_iff, Set.mem_ofPred_eq]
    change (evQ CR (t, -(q0 * t ^ 2 + q1 * t + q2)) = 0 ∧
      evQ qR.1 (t, -(q0 * t ^ 2 + q1 * t + q2)) = 0) ↔ _
    rw [evQ_of_rat_mul hrat_CR, evQ_of_rat_mul hqR0, mul_eq_zero, or_iff_right hcR_pos.ne',
      mul_eq_zero, or_iff_right hNqR.ne']
    simp only [fR, B_t, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, r4, r3, r2, r1, r0]
    have h2 : -(q0 * t ^ 2 + q1 * t + q2) + (q0 * t ^ 2 + q1 * t + q2) = 0 := by ring
    have h1 : (-(q0 * t ^ 2 + q1 * t + q2)) ^ 2 -
        (q0 ^ 2 * t ^ 4 + (2 * q0 * q1 - 4 * c0) * t ^ 3 +
          (q1 ^ 2 + 2 * q0 * q2 - 4 * c1) * t ^ 2 +
          (2 * q1 * q2 - 4 * c2) * t + (q2 ^ 2 - 4 * c3)) =
        4 * (c0 * t ^ 3 + c1 * t ^ 2 + c2 * t + c3) := by ring
    rw [h1, h2]
    constructor
    · intro h; linarith [h.1]
    · intro h; exact ⟨by linarith, rfl⟩
  have hXqR_iff : ∀ v : ℚ × ℚ, v ∈ X CR qR ↔
      v.2 = -(q0 * v.1 ^ 2 + q1 * v.1 + q2) ∧ c0 * v.1 ^ 3 + c1 * v.1 ^ 2 + c2 * v.1 + c3 = 0 := by
    intro ⟨t, w⟩
    constructor
    · intro hv
      have hq0' : evQ qR.1 (t, w) = 0 := hv.2
      rw [evQ_of_rat_mul hqR0, mul_eq_zero, or_iff_right hNqR.ne'] at hq0'
      simp only [B_t, map_add, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hq0'
      have hw : w = -(q0 * t ^ 2 + q1 * t + q2) := by linarith
      subst hw
      exact ⟨rfl, (hAQ_roots t).mp hv⟩
    · rintro ⟨hw, hA⟩
      dsimp only at hw hA
      subst hw
      exact (hAQ_roots t).mpr hA
  have hDset_eval : ∀ x y : ℚ, MvPolynomial.eval ![x, y, 0] (homog3 (rat l1)) =
      c_pos * (c0 * x ^ 3 + c1 * x ^ 2 * y + c2 * x * y ^ 2 + c3 * y ^ 3) := by
    intro x y
    have hrat_hom : homog3 (rat l1) = MvPolynomial.C c_pos *
        (MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 +
          MvPolynomial.C q0 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 +
          MvPolynomial.C q1 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
          MvPolynomial.C q2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 +
          MvPolynomial.C c0 * MvPolynomial.X 0 ^ 3 +
          MvPolynomial.C c1 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
          MvPolynomial.C c2 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
          MvPolynomial.C c3 * MvPolynomial.X 1 ^ 3) := by
      apply MvPolynomial.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
      rw [map_homog3 _ (algebraMap ℚ K).injective]
      apply eq_of_isHomogeneous_aeval_one
      · exact homog3_isHomogeneous _ (by
          have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K :=
            Subsingleton.elim _ _
          have : MvPolynomial.map (algebraMap ℚ K) (rat l1) = extK l1 := by
            unfold extK rat; rw [MvPolynomial.map_map, hcomp]
          rw [this, totalDegree_extK, hdeg1])
      · have hX := fun i : Fin 3 => MvPolynomial.isHomogeneous_X K i
        have hC := fun r : K => MvPolynomial.isHomogeneous_C (Fin 3) r
        simp only [map_mul, map_add, map_pow, MvPolynomial.map_C, MvPolynomial.map_X]
        have hsum : (MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 +
            MvPolynomial.C (algebraMap ℚ K q0) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 +
            MvPolynomial.C (algebraMap ℚ K q1) * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
            MvPolynomial.C (algebraMap ℚ K q2) * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 +
            MvPolynomial.C (algebraMap ℚ K c0) * MvPolynomial.X 0 ^ 3 +
            MvPolynomial.C (algebraMap ℚ K c1) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
            MvPolynomial.C (algebraMap ℚ K c2) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
            MvPolynomial.C (algebraMap ℚ K c3) * MvPolynomial.X 1 ^ 3 : MvPolynomial (Fin 3) K).IsHomogeneous 3 := by
          repeat apply MvPolynomial.IsHomogeneous.add
          · simpa using (hX 1).mul ((hX 2).pow 2)
          · simpa using ((hC _).mul ((hX 0).pow 2)).mul (hX 2)
          · simpa using (((hC _).mul (hX 0)).mul (hX 1)).mul (hX 2)
          · simpa using ((hC _).mul ((hX 1).pow 2)).mul (hX 2)
          · simpa using (hC _).mul ((hX 0).pow 3)
          · simpa using ((hC _).mul ((hX 0).pow 2)).mul (hX 1)
          · simpa using ((hC _).mul (hX 0)).mul ((hX 1).pow 2)
          · simpa using (hC _).mul ((hX 1).pow 3)
        simpa using (hC _).mul hsum
      · rw [aeval_homog3_one, hrat1]
        simp
    rw [hrat_hom]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have hD_rel : (Dset l1).ncard = (X CR qR).ncard + if c0 = 0 then 1 else 0 := by
    let D0 : Set (Option ℚ) := {o ∈ Dset l1 | o ≠ some 0}
    let f_to_D : ℚ × ℚ → Option ℚ := fun v => if v.1 = 0 then none else some (1 / v.1)
    have hbij : Set.BijOn f_to_D (X CR qR) D0 := by
      refine ⟨?_, ?_, ?_⟩
      · intro ⟨t, w⟩ hmem
        obtain ⟨hw, hA⟩ := (hXqR_iff (t, w)).mp hmem
        dsimp only at hw hA
        subst hw
        by_cases ht : t = 0
        · subst ht
          simp only [f_to_D, ↓reduceIte, D0, Set.mem_ofPred_eq, ne_eq, reduceCtorEq,
            not_false_eq_true, and_true]
          rw [(Dset_iff_homog3 hdeg1).2, hDset_eval]
          simp only [zero_pow three_ne_zero, zero_pow two_ne_zero, mul_zero, one_pow,
            mul_one, zero_add] at hA ⊢
          rw [hA, mul_zero]
        · simp only [f_to_D, ht, ↓reduceIte, D0, Set.mem_ofPred_eq, ne_eq, Option.some.injEq,
            one_div, inv_eq_zero, not_false_eq_true, and_true]
          rw [(Dset_iff_homog3 hdeg1).1, hDset_eval]
          have : c0 * 1 ^ 3 + c1 * 1 ^ 2 * t⁻¹ + c2 * 1 * (t⁻¹) ^ 2 + c3 * (t⁻¹) ^ 3 =
              (c0 * t ^ 3 + c1 * t ^ 2 + c2 * t + c3) / t ^ 3 := by
            field_simp [ht]
          rw [this, hA, zero_div, mul_zero]
      · intro ⟨t1, w1⟩ h1 ⟨t2, w2⟩ h2 heq
        obtain ⟨hw1, _⟩ := (hXqR_iff (t1, w1)).mp h1
        obtain ⟨hw2, _⟩ := (hXqR_iff (t2, w2)).mp h2
        dsimp only at hw1 hw2
        subst hw1; subst hw2
        by_cases ht1 : t1 = 0 <;> by_cases ht2 : t2 = 0
        · subst ht1; subst ht2; rfl
        · simp [f_to_D, ht1, ht2] at heq
        · simp [f_to_D, ht1, ht2] at heq
        · simp only [f_to_D, ht1, ht2, ↓reduceIte, Option.some.injEq, one_div, inv_inj] at heq
          subst heq; rfl
      · intro o ho
        rcases ho with ⟨hoD, hone0⟩
        cases o with
        | none =>
          have hc3 : c3 = 0 := by
            have := (Dset_iff_homog3 hdeg1).2.mp hoD
            rw [hDset_eval] at this
            have := (mul_eq_zero.mp this).resolve_left hc_pos.ne'
            simpa using this
          refine ⟨(0, -q2), (hXqR_iff (0, -q2)).mpr ⟨by simp, by simpa using hc3⟩, ?_⟩
          simp [f_to_D]
        | some s =>
          have hs : s ≠ 0 := fun h => hone0 (by rw [h])
          have hAs : c0 * (1 / s) ^ 3 + c1 * (1 / s) ^ 2 + c2 * (1 / s) + c3 = 0 := by
            have := (Dset_iff_homog3 hdeg1).1 s |>.mp hoD
            rw [hDset_eval] at this
            have h0 := (mul_eq_zero.mp this).resolve_left hc_pos.ne'
            have hmul : s ^ 3 * (c0 * (1 / s) ^ 3 + c1 * (1 / s) ^ 2 + c2 * (1 / s) + c3) =
                c0 * 1 ^ 3 + c1 * 1 ^ 2 * s + c2 * 1 * s ^ 2 + c3 * s ^ 3 := by
              field_simp [hs]
            rw [h0] at hmul
            exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hs)
          let t := 1 / s
          let w := -(q0 * t ^ 2 + q1 * t + q2)
          refine ⟨(t, w), (hXqR_iff (t, w)).mpr ⟨rfl, hAs⟩, ?_⟩
          simp [f_to_D, t, hs]
    have hD_fin : (Dset l1).Finite := Dset_finite hdeg1
    have hD0_fin : D0.Finite := hD_fin.subset (fun _ h => h.1)
    have hXqR_fin : (X CR qR).Finite := Set.Finite.of_injOn hbij.mapsTo hbij.injOn hD0_fin
    have hD0_card : (X CR qR).ncard = D0.ncard := ncard_eq_of_bijOn hXqR_fin hD0_fin hbij
    have hsome0_iff : some 0 ∈ Dset l1 ↔ c0 = 0 := by
      rw [(Dset_iff_homog3 hdeg1).1 0, hDset_eval]
      simp [hc_pos.ne']
    by_cases hc0 : c0 = 0
    · have hD_eq : Dset l1 = D0 ∪ {some 0} := by
        ext o; simp only [D0, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        by_cases ho : o = some 0
        · subst ho; simp [hsome0_iff.mpr hc0]
        · simp [ho]
      have hdisj : Disjoint D0 {some 0} := Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2
      rw [hD_eq, Set.ncard_union_eq hdisj hD0_fin (Set.finite_singleton _), Set.ncard_singleton,
        hD0_card, if_pos hc0]
    · have hD_eq : Dset l1 = D0 := by
        ext o; simp only [D0, Set.mem_ofPred_eq]
        constructor
        · intro ho; refine ⟨ho, fun h => hc0 (hsome0_iff.mp (h ▸ ho))⟩
        · exact fun h => h.1
      rw [hD_eq, hD0_card, if_neg hc0, add_zero]
  -- Split on q0 = 0 (already cubic in t) vs q0 != 0 (quartic in t -> cubic in z).
  by_cases hq0 : q0 = 0
  · have hc0 : c0 ≠ 0 := by
      intro hc0_eq
      have hy_dvd : MvPolynomial.X 1 ∣ extK l1 := by
        rw [extK_of_rat_mul hrat1]
        refine ⟨MvPolynomial.C (algebraMap ℚ K c_pos) *
          (1 + MvPolynomial.C (algebraMap ℚ K q1) * MvPolynomial.X 0 +
            MvPolynomial.C (algebraMap ℚ K q2) * MvPolynomial.X 1 +
            MvPolynomial.C (algebraMap ℚ K c1) * MvPolynomial.X 0 ^ 2 +
            MvPolynomial.C (algebraMap ℚ K c2) * MvPolynomial.X 0 * MvPolynomial.X 1 +
            MvPolynomial.C (algebraMap ℚ K c3) * MvPolynomial.X 1 ^ 2), ?_⟩
        simp only [hq0, hc0_eq, map_add, map_mul, map_pow, map_zero, MvPolynomial.map_C,
          MvPolynomial.map_X, zero_mul, add_zero]
        ring
      rcases hy_dvd with ⟨r, hr⟩
      have hl1_ne : extK l1 ≠ 0 := hl1.1.ne_zero
      have hr_ne : r ≠ 0 := fun h0 => hl1_ne (by rw [hr, h0, mul_zero])
      have hr_deg : r.totalDegree = 2 := by
        have := MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero (1 : Fin 2)) hr_ne
        rw [← hr, totalDegree_extK, hdeg1, MvPolynomial.totalDegree_X] at this
        omega
      rcases hl1.1.isUnit_or_isUnit hr with hU | hU
      · have := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hU).2
        rw [MvPolynomial.totalDegree_X] at this; omega
      · have := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hU).2; omega
    have hr4_0 : r4 = 0 := by simp [r4, hq0]
    have hr3_ne : r3 ≠ 0 := by
      have : r3 = -4 * c0 := by dsimp [r3]; rw [hq0]; ring
      rw [this]; exact mul_ne_zero (by norm_num) hc0
    have hrat_CR_cub : rat CR = MvPolynomial.C cR *
        (MvPolynomial.X 1 ^ 2 - (MvPolynomial.C r3 * MvPolynomial.X 0 ^ 3 +
          MvPolynomial.C r2 * MvPolynomial.X 0 ^ 2 + MvPolynomial.C r1 * MvPolynomial.X 0 +
          MvPolynomial.C r0)) := by
      rw [hrat_CR]; simp [fR, hr4_0]
    have hCR_absq : absq CR := by
      change Irreducible (extK CR)
      rw [extK_of_rat_mul hrat_CR_cub]
      have hmap : MvPolynomial.map (algebraMap ℚ K)
          (MvPolynomial.X 1 ^ 2 - (MvPolynomial.C r3 * MvPolynomial.X 0 ^ 3 +
            MvPolynomial.C r2 * MvPolynomial.X 0 ^ 2 + MvPolynomial.C r1 * MvPolynomial.X 0 +
            MvPolynomial.C r0)) =
          bvK (Polynomial.X ^ 2 - Polynomial.C
            (Polynomial.C (algebraMap ℚ K r3) * Polynomial.X ^ 3 +
              Polynomial.C (algebraMap ℚ K r2) * Polynomial.X ^ 2 +
              Polynomial.C (algebraMap ℚ K r1) * Polynomial.X + Polynomial.C (algebraMap ℚ K r0))) := by
        rw [bvK_C_cubic_eq]; simp
      rw [hmap]
      have hdeg3 : (Polynomial.C (algebraMap ℚ K r3) * Polynomial.X ^ 3 +
          Polynomial.C (algebraMap ℚ K r2) * Polynomial.X ^ 2 +
          Polynomial.C (algebraMap ℚ K r1) * Polynomial.X +
          Polynomial.C (algebraMap ℚ K r0)).natDegree = 3 :=
        Polynomial.natDegree_cubic ((map_ne_zero (algebraMap ℚ K)).mpr hr3_ne)
      have hirr := irreducible_Y_sq_sub (not_isSquare_of_natDegree_eq_three hdeg3)
      exact (associated_unit_mul_left _ _
        ((isUnit_iff_ne_zero.mpr hcRK).map MvPolynomial.C)).irreducible_iff.mpr hirr
    obtain ⟨E, ce, a, b, pN, qN, hce, hrat_E, hE_absq, hE_deg, hiso_N, hXpN, hXqN⟩ :=
      weierstrass_normalize hcR_pos hr3_ne hrat_CR_cub
    obtain ⟨hiso_c, hcard_c⟩ := iso_comp hl1.1 hCR_absq hE_absq hiso_R hiso_N
    have hE_one : one E := iso_preserves_one hl1 hE_absq hiso_c
    have hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := disc_ne_zero_of_one_weierstrass hE_one hE_deg hce hrat_E
    refine ⟨E, ce, a, b, compMap pN pR, compMap qR qN, hce, hrat_E, hE_one, hE_deg, hdisc, hiso_c, ?_⟩
    rw [hXpN, hXqN, Set.ncard_empty] at hcard_c
    simp only [hq0, ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero] at hXpR_card
    simp only [hc0, ↓reduceIte, add_zero] at hD_rel
    omega
  · -- Case q0 != 0: complete quartic square R(t) = (q0 t^2 + al t + be)^2 + ga t + de.
    let al : ℚ := r3 / (2 * q0)
    let be : ℚ := (r2 - al ^ 2) / (2 * q0)
    let ga : ℚ := r1 - 2 * al * be
    let de : ℚ := r0 - be ^ 2
    have hr4_eq : r4 = q0 ^ 2 := rfl
    have hr3_eq : r3 = 2 * q0 * al := by dsimp [al]; field_simp [hq0]
    have hr2_eq : r2 = al ^ 2 + 2 * q0 * be := by dsimp [be]; field_simp [hq0]; ring
    have hr1_eq : r1 = 2 * al * be + ga := by dsimp [ga]; ring
    have hr0_eq : r0 = be ^ 2 + de := by dsimp [de]; ring
    have hgd_ne : ga ≠ 0 ∨ de ≠ 0 :=
      quartic_lin_ne_zero hq0 hl1 hrat1 hr3_eq hr2_eq hr1_eq hr0_eq
    obtain ⟨CV, cV, s3, s2, s1, s0, p2, q2m, hcV_pos, hs3_ne, hCR_absq, hCV_absq,
      hrat_CV, hiso_2, hcard_2⟩ :=
      quartic_to_cubic hcR_pos hq0 hgd_ne hr4_eq hr3_eq hr2_eq hr1_eq hr0_eq hrat_CR
    -- Normalize CV to E and compose l1 -> CR -> CV -> E.
    obtain ⟨E, ce, a, b, pN, qN, hce, hrat_E, hE_absq, hE_deg, hiso_N, hXpN, hXqN⟩ :=
      weierstrass_normalize hcV_pos hs3_ne hrat_CV
    obtain ⟨hiso_12, hcard_12⟩ := iso_comp hl1.1 hCR_absq hCV_absq hiso_R hiso_2
    obtain ⟨hiso_tot, hcard_tot⟩ := iso_comp hl1.1 hCV_absq hE_absq hiso_12 hiso_N
    have hE_one : one E := iso_preserves_one hl1 hE_absq hiso_tot
    have hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := disc_ne_zero_of_one_weierstrass hE_one hE_deg hce hrat_E
    refine ⟨E, ce, a, b, compMap pN (compMap p2 pR), compMap (compMap qR q2m) qN,
      hce, hrat_E, hE_one, hE_deg, hdisc, hiso_tot, ?_⟩
    rw [hXpN, hXqN, Set.ncard_empty] at hcard_tot
    by_cases hc0 : c0 = 0
    · simp only [hq0, hc0, ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero] at hXpR_card
      simp only [hc0, ↓reduceIte] at hD_rel
      omega
    · simp only [hq0, hc0, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hXpR_card
      simp only [hc0, ↓reduceIte, add_zero] at hD_rel
      omega

-- Section 4: Main exported theorem `to_weierstrass`.

theorem to_weierstrass {l : L} (hl : one l) (hdeg : (poly l).totalDegree = 3)
    {T : List (Option ℚ)} (hT_nodup : T.Nodup) (hT_iff : ∀ t, t ∈ T ↔ t ∈ Dset l)
    (hpt : (Z l).Nonempty ∨ (Dset l).Nonempty) :
    ∃ (E : L) (ce a b : ℚ) (p q : M),
      0 < ce ∧
      rat E = MvPolynomial.C ce *
        (MvPolynomial.X 1 ^ 2 - (MvPolynomial.X 0 ^ 3 + MvPolynomial.C a * MvPolynomial.X 0 +
          MvPolynomial.C b)) ∧
      one E ∧ (poly E).totalDegree = 3 ∧ 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 ∧
      iso l E p q ∧
      (X l p).ncard + T.length = (X E q).ncard + 1 := by
  obtain ⟨l1, p1, q1, c_pos, q0, q1', q2, c0, c1, c2, c3,
    hc_pos, hl1, hdeg1, hiso1, hcard1, hrat1⟩ := pgl3_move_point_tangent hl hdeg hpt
  obtain ⟨E, ce, a, b, p2, q2m, hce, hrat_E, hE_one, hE_deg, hdisc, hiso2, hcard2⟩ :=
    cubic_to_weierstrass hc_pos hl1 hdeg1 hrat1
  obtain ⟨hiso_c, hcard_c⟩ := iso_comp hl.1 hl1.1 hE_one.1 hiso1 hiso2
  have hT_card : (Dset l).ncard = T.length := by
    have hset : Dset l = (T.toFinset : Set (Option ℚ)) := by
      ext t; simp [hT_iff]
    rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hT_nodup]
  refine ⟨E, ce, a, b, compMap p2 p1, compMap q1 q2m,
    hce, hrat_E, hE_one, hE_deg, hdisc, hiso_c, ?_⟩
  omega

end Conjectures.CenterManuscripts.MpeToWV1
